module

public import PaperLib.Analysis.Microlocal.RuzhanskySugimoto.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
public import TauCeti.Analysis.Distribution.TestFunction.Lp

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.InnerProductSpace.CotlarStein
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# Cotlar–Stein Almost-Orthogonality and Ruzhansky–Sugimoto Global $L^2$-Boundedness

This module decomposes `Microlocal.fioOscillatoryOp` into unit-scale phase-space pieces
`Microlocal.fioPieceOp` with kernels `Microlocal.fioPieceKernel`, establishes off-diagonal
non-stationary phase decay for `T_ν† ∘ T_μ` and `T_ν ∘ T_μ†`, sums the series via the
Cotlar–Stein almost-orthogonality lemma, and proves the (under standard Lean axioms)
Ruzhansky–Sugimoto (2006)
global $L^2$-boundedness theorem `Microlocal.exists_fioOscillatoryOp_L2_bound`.

## Main declarations

* `Microlocal.fioPieceKernel`, `Microlocal.fioPieceOp`: unit-scale lattice-localized piece
  kernels and `L²(ℝⁿ)` integral operators.
* `Microlocal.norm_two_bump_oscillatory_integral_le`: two-bump oscillatory integral decay.
* `Microlocal.norm_adjoint_fioPieceOp_comp_le`, `Microlocal.norm_fioPieceOp_comp_adjoint_le`:
  Schur-test bounds for `T_ν† ∘ T_μ` and `T_ν ∘ T_μ†`.
* `Microlocal.exists_hasSum_fioPieceOp`: Cotlar–Stein convergence of `∑ ν, T_ν` and `∑ ν, T_ν†`.
* `Microlocal.exists_fioOscillatoryOp_L2_bound`: Ruzhansky–Sugimoto (2006) global $L^2$
  boundedness theorem.
-/

public section

open scoped RealInnerProductSpace InnerProductSpace ContDiff Gradient Distributions
  FourierTransform ENNReal NNReal
open MeasureTheory Real Finset ContinuousLinearMap Metric Filter TauCeti TopologicalSpace

noncomputable section

namespace Microlocal

/-! ### Lattice geometry, weights, and FIO pieces -/

section LatticePieces

/-- Volume of the closed unit-lattice ball `closedBall (0 : CoordinateSpace n) √n`. -/
def cellVolume (n : ℕ) : ℝ≥0 :=
  (volume (closedBall (0 : CoordinateSpace n) √n)).toNNReal

private lemma volume_closedBall_eq_cellVolume {n : ℕ} (c : CoordinateSpace n) :
    volume (closedBall c √n) = cellVolume n := by
  rw [cellVolume, Measure.addHaar_closedBall_center,
    ENNReal.coe_toNNReal measure_closedBall_lt_top.ne]

private lemma ae_lintegral_enorm_le_of_cell {n : ℕ} {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K : CoordinateSpace n → CoordinateSpace n → Y →L[ℂ] Z} {c : ℝ≥0} {j k : Fin n → ℤ}
    (hsupp : ∀ x y, K x y ≠ 0 →
      x ∈ closedBall (latticePoint j) √n ∧ y ∈ closedBall (latticePoint k) √n)
    (hc : ∀ x y, ‖K x y‖ ≤ c) :
    (∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ ↑(c * cellVolume n)) ∧
      ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ ↑(c * cellVolume n) := by
  have h (x y : CoordinateSpace n) : ‖K x y‖ₑ ≤ (closedBall (latticePoint j) √n).indicator
      (fun _ ↦ (closedBall (latticePoint k) √n).indicator (fun _ ↦ (c : ℝ≥0∞)) y) x := by
    by_cases hK : K x y = 0
    · rw [hK, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero]; exact zero_le
    obtain ⟨hx, hy⟩ := hsupp x y hK
    simpa [hx, hy, eNorm_le_coe, ← NNReal.coe_le_coe] using hc x y
  exact ⟨.of_forall fun x ↦ (lintegral_enorm_row_le_of_le_indicator measurableSet_closedBall h x)
      |>.trans_eq (by rw [volume_closedBall_eq_cellVolume, ENNReal.coe_mul]),
    .of_forall fun y ↦ (lintegral_enorm_column_le_of_le_indicator measurableSet_closedBall h y)
      |>.trans_eq (by rw [volume_closedBall_eq_cellVolume, ENNReal.coe_mul])⟩

private lemma norm_le_of_eq_integralOperatorLp {n : ℕ} {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K F : CoordinateSpace n → CoordinateSpace n → Y →L[ℂ] Z} {k k' : Fin n → ℤ}
    {hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)}
    (hKF : ∀ x y, K x y =
      ((latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') : ℝ) : ℂ) •
        F x y)
    {r : ℝ} (hKr : ∀ x y, ‖K x y‖ ≤ r) (hr : 0 ≤ r)
    {T : Lp Y 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp Z 2 (volume : Measure (CoordinateSpace n))}
    (hT : ∀ {A B : ℝ≥0} (hA : ∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ A)
      (hB : ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ B), T = integralOperatorLp K 2 hK hA hB) :
    ‖T‖ ≤ r * cellVolume n := by
  obtain ⟨hA, hB⟩ := ae_lintegral_enorm_le_of_cell (fun x y h ↦ by
    rw [hKF] at h; have h' := Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul h)
    exact ⟨mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h'),
      mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h')⟩)
    fun x y ↦ (hKr x y).trans (Real.le_coe_toNNReal _)
  rw [hT hA hB]
  exact norm_integralOperatorLp_le_max.trans
    (by rw [max_self, NNReal.coe_mul, Real.coe_toNNReal _ hr])

private def latticeHalfWeight (n : ℕ) (d : Fin n → ℤ) : ℝ :=
  (1 + ‖latticePoint d‖) ^ (-((2 * n + 1 : ℕ) : ℝ) / 2)

private lemma latticeHalfWeight_nonneg (n : ℕ) (d : Fin n → ℤ) : 0 ≤ latticeHalfWeight n d :=
  Real.rpow_nonneg (by linarith [norm_nonneg (latticePoint d)]) _

private lemma summable_one_add_abs_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable fun m : ℤ ↦ (1 + |(m : ℝ)|) ^ (-p) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ p)⁻¹ :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hp)
  have he (m : ℕ) : (((m + 1 : ℕ) : ℝ) ^ p)⁻¹ = (1 + |((m : ℤ) : ℝ)|) ^ (-p) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m), Nat.cast_succ, add_comm,
      ← Real.rpow_neg (by positivity)]
  exact ⟨hnat.congr he, hnat.congr fun m ↦ by rw [Int.cast_neg, abs_neg, ← he]⟩

private lemma summable_latticeHalfWeight (n : ℕ) : Summable (latticeHalfWeight n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hasSum_single (0 : Fin 0 → ℤ) fun x hx ↦ absurd (Subsingleton.elim x 0) hx).summable
  let p : ℝ := 1 + (2 * n : ℝ)⁻¹
  have hp1 : 1 < p := lt_add_of_pos_right 1 (inv_pos.2 (by positivity))
  have hprod : Summable fun d : Fin n → ℤ ↦ ∏ _i : Fin n, (1 + |(d _i : ℝ)|) ^ (-p) :=
    Summable.prod_pi_of_nonneg (ι := Fin n) (f := fun _ (m : ℤ) ↦ (1 + |(m : ℝ)|) ^ (-p))
      (fun _ ↦ summable_one_add_abs_rpow_neg hp1) fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  refine hprod.of_nonneg_of_le (latticeHalfWeight_nonneg n) fun d ↦ ?_
  have h1n : 0 < 1 + ‖latticePoint d‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hexp : -((2 * n + 1 : ℕ) : ℝ) / 2 = (-p) * (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'; dsimp [p]; push_cast; field_simp
  have hpow : (1 + ‖latticePoint d‖) ^ ((-p) * (n : ℝ)) =
      ∏ _i : Fin n, (1 + ‖latticePoint d‖) ^ (-p) := by
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast h1n.le]
  rw [latticeHalfWeight, hexp, hpow]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg h1n.le _) fun i _ ↦ ?_
  have hi : |(d i : ℝ)| ≤ ‖latticePoint d‖ :=
    (show |(d i : ℝ)| = ‖latticePoint d i‖ by simp).trans_le (PiLp.norm_apply_le (latticePoint d) i)
  exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))
    (add_le_add_right hi 1) (neg_nonpos.2 (zero_le_one.trans hp1.le))

/-- The unit-scale lattice-localized oscillatory integral kernel associated with phase `φ`,
amplitude `A`, and lattice index `ν = (k, l) ∈ ℤⁿ × ℤⁿ`. -/
@[expose] def fioPieceKernel {n : ℕ} (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) (ζ y : CoordinateSpace n) : ℂ →L[ℂ] ℂ :=
  (((latticeBump n (ζ - latticePoint ν.2) * latticeBump n (y - latticePoint ν.1) : ℝ) : ℂ) *
    Complex.exp (φ (y, (2 * π) • ζ) * Complex.I) * A (y, (2 * π) • ζ)) •
    ContinuousLinearMap.id ℂ ℂ

lemma fioPieceKernel_def {n : ℕ} (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) (ζ y : CoordinateSpace n) :
    fioPieceKernel φ A ν ζ y =
      (((latticeBump n (ζ - latticePoint ν.2) * latticeBump n (y - latticePoint ν.1) : ℝ) : ℂ) *
        Complex.exp (φ (y, (2 * π) • ζ) * Complex.I) * A (y, (2 * π) • ζ)) •
        ContinuousLinearMap.id ℂ ℂ := rfl

@[simp, grind =]
lemma fioPieceKernel_apply {n : ℕ} (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) (ζ y : CoordinateSpace n) (z : ℂ) :
    fioPieceKernel φ A ν ζ y z =
      (((latticeBump n (ζ - latticePoint ν.2) * latticeBump n (y - latticePoint ν.1) : ℝ) : ℂ) *
        Complex.exp (φ (y, (2 * π) • ζ) * Complex.I) * A (y, (2 * π) • ζ)) * z := rfl

private lemma continuous_fioPieceKernel {n : ℕ} {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {A : CoordinateSpace n × CoordinateSpace n → ℂ} (hφ : Continuous φ) (hA : Continuous A)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) :
    Continuous (Function.uncurry (fioPieceKernel φ A ν)) :=
  (((Complex.continuous_ofReal.comp
      (((contDiff_latticeBump (k := 0)).continuous.comp (continuous_fst.sub continuous_const)).mul
        ((contDiff_latticeBump (k := 0)).continuous.comp
          (continuous_snd.sub continuous_const)))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hφ.comp (continuous_snd.prodMk (continuous_fst.const_smul (2 * π))))).mul
        continuous_const))).mul
      (hA.comp (continuous_snd.prodMk (continuous_fst.const_smul (2 * π))))).smul continuous_const

/-- The bounded $L^2(\mathbb{R}^n)$ integral operator `fioPieceOp` associated with the unit-scale
lattice-localized kernel `fioPieceKernel φ A ν`. -/
def fioPieceOp {n : ℕ} (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (hφ : Continuous φ) (hA : Continuous A)
    {M_A : ℝ} (hMA : 0 ≤ M_A) (hM : ∀ y ξ, ‖A (y, ξ)‖ ≤ M_A)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  have hcell := ae_lintegral_enorm_le_of_cell (K := fioPieceKernel φ A ν)
    (c := (⟨M_A, hMA⟩ : ℝ≥0))
    (fun ζ y h ↦ by
      rw [fioPieceKernel_def] at h
      have hs := left_ne_zero_of_smul h
      have hb := Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
      exact ⟨mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hb),
        mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hb)⟩)
    fun ζ y ↦ by
      rw [fioPieceKernel_def, norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) norm_id_le).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (latticeBump_nonneg _) (latticeBump_nonneg _)),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (latticeBump_nonneg _)
        (latticeBump_le_one _)).trans (latticeBump_le_one _))).trans (hM y ((2 * π) • ζ))
  integralOperatorLp (fioPieceKernel φ A ν) 2
    (continuous_fioPieceKernel hφ hA ν).aestronglyMeasurable hcell.1 hcell.2

private lemma coeFn_fioPieceOp {n : ℕ} (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ) (hφ : Continuous φ) (hA : Continuous A)
    {M_A : ℝ} (hMA : 0 ≤ M_A) (hM : ∀ y ξ, ‖A (y, ξ)‖ ≤ M_A)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) (u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (fioPieceOp φ A hφ hA hMA hM ν (TestFunction.ambientToLp 2 volume u) :
      CoordinateSpace n → ℂ) =ᵐ[volume] fun ζ ↦ ∫ y, fioPieceKernel φ A ν ζ y (u y) := by
  filter_upwards [coeFn_integralOperatorLp (K := fioPieceKernel φ A ν) (p := 2)
    (hK := (continuous_fioPieceKernel hφ hA ν).aestronglyMeasurable)
    (TestFunction.ambientToLp 2 volume u)] with ζ hζ
  rw [fioPieceOp, hζ]
  exact integral_congr_ae (by
    filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) u] with y hy; rw [hy])

end LatticePieces

/-! ### Off-diagonal oscillatory piece bounds and Cotlar–Stein summation -/

section AlmostOrthogonality

private lemma latticePoint_dist_bounds {n : ℕ} {x₁ x₂ : CoordinateSpace n} {k₁ k₂ : Fin n → ℤ}
    (hx₁ : x₁ ∈ closedBall (latticePoint k₁) √n) (hx₂ : x₂ ∈ closedBall (latticePoint k₂) √n)
    (hr : 4 * √n < ‖latticePoint (k₁ - k₂)‖) :
    (1 / 2 : ℝ) * ‖latticePoint (k₁ - k₂)‖ ≤ ‖x₂ - x₁‖ ∧
      ‖x₂ - x₁‖ ≤ (3 / 2 : ℝ) * ‖latticePoint (k₁ - k₂)‖ := by
  rw [mem_closedBall, dist_eq_norm] at hx₁ hx₂
  have htri₁ := norm_add₃_le (a := -(x₂ - x₁)) (b := -(x₁ - latticePoint k₁))
    (c := x₂ - latticePoint k₂)
  rw [norm_neg, norm_neg, show -(x₂ - x₁) + -(x₁ - latticePoint k₁) + (x₂ - latticePoint k₂) =
    latticePoint (k₁ - k₂) by rw [latticePoint_sub]; abel] at htri₁
  have htri₂ := norm_add₃_le (a := x₂ - latticePoint k₂)
    (b := -latticePoint (k₁ - k₂)) (c := -(x₁ - latticePoint k₁))
  rw [norm_neg, norm_neg, show (x₂ - latticePoint k₂) + -latticePoint (k₁ - k₂) +
    -(x₁ - latticePoint k₁) = x₂ - x₁ by rw [latticePoint_sub]; abel] at htri₂
  exact ⟨by linarith, by linarith⟩

/-- Quantitative non-stationary phase IBP constant from `exists_norm_integral_cexp_phase_mul_le`. -/
def ibpBound (N n : ℕ) {c C₀ : ℝ} (hc : 0 < c) : ℝ :=
  (exists_norm_integral_cexp_phase_mul_le N n (C₀ := C₀) hc).choose

private lemma ibpBound_nonneg (N n : ℕ) {c C₀ : ℝ} (hc : 0 < c) :
    0 ≤ ibpBound N n (C₀ := C₀) hc :=
  (exists_norm_integral_cexp_phase_mul_le N n (C₀ := C₀) hc).choose_spec.1

/-- Two-bump oscillatory integral decay constant in `norm_two_bump_oscillatory_integral_le`. -/
def twoBumpConst (n : ℕ) (B_ibp C_A Cχ : ℝ) : ℝ :=
  max ((1 + 4 * √n) ^ (2 * n + 1) * cellVolume n) (2 ^ (2 * n + 1) * (B_ibp *
    (2 ^ (2 * n + 1) * (2 ^ (2 * n + 1) * (Cχ * Cχ) * (2 ^ (2 * n + 1) * C_A ^ 2))) *
      cellVolume n))

private lemma twoBumpConst_nonneg (n : ℕ) (B_ibp C_A Cχ : ℝ) :
    0 ≤ twoBumpConst n B_ibp C_A Cχ := le_trans (by positivity) (le_max_left _ _)

/-- Almost-orthogonality constant for unit-scale FIO pieces `fioPieceOp`. -/
def pieceOrthogConst (n : ℕ) {C : ℝ} (hC : 0 < C) (C_φ Cχ : ℝ) : ℝ :=
  twoBumpConst n (ibpBound (2 * n + 1) n (C₀ := (3 / 2 : ℝ) * (2 * π) ^ (2 * n + 2) *
      max 1 (n : ℝ) ^ (2 * n + 3) * C_φ) (by positivity : 0 < π * C))
    ((2 * π) ^ (2 * n + 1) * max 1 (n : ℝ) ^ (2 * n + 1)) Cχ

private lemma pieceOrthogConst_nonneg (n : ℕ) {C : ℝ} (hC : 0 < C) (C_φ Cχ : ℝ) :
    0 ≤ pieceOrthogConst n hC C_φ Cχ := twoBumpConst_nonneg n _ _ Cχ

/-- Non-stationary phase decay of the two-bump oscillatory integral
`∫ e^{i Φ(z)} χ(z - l₁) χ(z - l₂) f₁(z) f₂(z) dz` when `|∇ Φ| ≳ ‖k₁ - k₂‖`. -/
theorem norm_two_bump_oscillatory_integral_le {n : ℕ}
    {Φ : CoordinateSpace n → ℝ} {f₁ f₂ : CoordinateSpace n → ℂ}
    {C_low C_up C_A M_A Cχ : ℝ}
    (hClow : 0 < C_low) (hCA : 0 ≤ C_A) (hMA : 0 ≤ M_A) (hCχ : 0 ≤ Cχ)
    (hΦ : ContDiff ℝ ∞ Φ) (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hχ : ∀ p ≤ 2 * n + 1, ∀ z, ‖iteratedFDeriv ℝ p (latticeBump n) z‖ ≤ Cχ)
    (hf₀ : ∀ z, ‖f₁ z‖ ≤ M_A ∧ ‖f₂ z‖ ≤ M_A)
    (hf₁_bd : ∀ p ≤ 2 * n + 1, ∀ z, ‖iteratedFDeriv ℝ p f₁ z‖ ≤ C_A * M_A)
    (hf₂_bd : ∀ p ≤ 2 * n + 1, ∀ z, ‖iteratedFDeriv ℝ p f₂ z‖ ≤ C_A * M_A)
    (k₁ k₂ l₁ l₂ : Fin n → ℤ)
    (hgrad_low : 4 * √n < ‖latticePoint (k₁ - k₂)‖ →
      ∀ z, C_low * ‖latticePoint (k₁ - k₂)‖ ≤ ‖∇ Φ z‖)
    (hgrad_up : 4 * √n < ‖latticePoint (k₁ - k₂)‖ →
      ∀ p ≤ 2 * n + 1, ∀ z, ‖iteratedFDeriv ℝ p (∇ Φ) z‖ ≤ C_up * ‖latticePoint (k₁ - k₂)‖) :
    ‖∫ z, Complex.exp (Φ z * Complex.I) *
        (((latticeBump n (z - latticePoint l₁) * latticeBump n (z - latticePoint l₂) : ℝ) : ℂ) *
          (f₁ z * f₂ z))‖ ≤
      if ‖latticePoint (l₁ - l₂)‖ ≤ 2 * √n then
        twoBumpConst n (ibpBound (2 * n + 1) n (C₀ := C_up) hClow) C_A Cχ * M_A ^ 2 *
          (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-((2 * n + 1 : ℕ) : ℝ))
      else 0 := by
  let N : ℕ := 2 * n + 1
  split_ifs with hl
  · by_cases hk : ‖latticePoint (k₁ - k₂)‖ ≤ 4 * √n
    · let S : Set (CoordinateSpace n) := closedBall (latticePoint l₁) √n
      have h0_int : ‖∫ z, Complex.exp (Φ z * Complex.I) * (((latticeBump n (z - latticePoint l₁) *
            latticeBump n (z - latticePoint l₂) : ℝ) : ℂ) * (f₁ z * f₂ z))‖ ≤
          M_A ^ 2 * cellVolume n := by
        have hbound (z : CoordinateSpace n) : ‖Complex.exp (Φ z * Complex.I) *
            (((latticeBump n (z - latticePoint l₁) *
              latticeBump n (z - latticePoint l₂) : ℝ) : ℂ) * (f₁ z * f₂ z))‖ ≤
            S.indicator (fun _ ↦ M_A ^ 2) z := by
          by_cases hz : z ∈ S
          · rw [Set.indicator_of_mem hz, norm_mul, norm_mul, norm_mul,
              Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (latticeBump_nonneg _) (latticeBump_nonneg _))]
            exact (mul_le_mul ((mul_le_of_le_one_left (latticeBump_nonneg _)
                (latticeBump_le_one _)).trans (latticeBump_le_one _))
              (mul_le_mul (hf₀ z).1 (hf₀ z).2 (norm_nonneg _) hMA) (by positivity)
              zero_le_one).trans_eq (by ring)
          · have hb0 : latticeBump n (z - latticePoint l₁) = 0 := by
              by_contra hc; exact hz (mem_closedBall_of_latticeBump_sub_ne_zero hc)
            rw [Set.indicator_of_notMem hz, hb0]; simp
        refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const measure_closedBall_lt_top.ne)) (.of_forall hbound)).trans_eq ?_
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real,
          volume_closedBall_eq_cellVolume, ENNReal.coe_toReal, mul_comm]
      have h1le : (1 : ℝ) ≤ (1 + 4 * √n) ^ N * (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-(N : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
          one_le_div (by positivity)]; gcongr
      calc ‖∫ z, _‖ ≤ M_A ^ 2 * cellVolume n := h0_int
        _ ≤ (cellVolume n * ((1 + 4 * √n) ^ N * (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-(N : ℝ)))) *
              M_A ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left h1le
              (mul_nonneg (NNReal.coe_nonneg (cellVolume n)) (sq_nonneg M_A))]
        _ = ((1 + 4 * √n) ^ N * cellVolume n) *
              (M_A ^ 2 * (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-(N : ℝ))) := by ring
        _ ≤ twoBumpConst n (ibpBound (2 * n + 1) n (C₀ := C_up) hClow) C_A Cχ * M_A ^ 2 *
              (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-(N : ℝ)) :=
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_eq
              (by rw [twoBumpConst]; ring)
    · rw [not_le] at hk
      have hr_pos : 0 < ‖latticePoint (k₁ - k₂)‖ := lt_of_le_of_lt (by positivity) hk
      let χ₂ : CoordinateSpace n → ℂ := fun z ↦
        ((latticeBump n (z - latticePoint l₁) * latticeBump n (z - latticePoint l₂) : ℝ) : ℂ)
      let w : CoordinateSpace n → ℂ := fun z ↦ χ₂ z * (f₁ z * f₂ z)
      have hχ_sm : ContDiff ℝ ∞ χ₂ := Complex.ofRealCLM.contDiff.comp
        ((contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)).mul
          (contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)))
      have hw_sm : ContDiff ℝ ∞ w := hχ_sm.mul (hf₁.mul hf₂)
      have hw_supp : tsupport w ⊆ closedBall (latticePoint l₁) √n :=
        closure_minimal (fun z hz ↦ by
          have hne : latticeBump n (z - latticePoint l₁) ≠ 0 := by
            intro h0; apply hz; simp [w, χ₂, h0]
          exact mem_closedBall_of_latticeBump_sub_ne_zero hne) isClosed_closedBall
      have hw_cpt : HasCompactSupport w := HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall _ _) ((subset_tsupport w).trans hw_supp)
      have hχ₂_bd (p : ℕ) (hp : p ≤ N) (z : CoordinateSpace n) :
          ‖iteratedFDeriv ℝ p χ₂ z‖ ≤ 2 ^ N * (Cχ * Cχ) := by
        have hc1 (c : CoordinateSpace n) : ContDiff ℝ N fun x ↦ latticeBump n (x - c) :=
          (contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)).of_le
            (WithTop.coe_le_coe.2 le_top)
        have h1 := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
          (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) (hc1 (latticePoint l₁)) (hc1 (latticePoint l₂))
          (fun q hq _ ↦ by rw [iteratedFDeriv_comp_sub]; exact hχ q hq _)
          (fun q hq _ ↦ by rw [iteratedFDeriv_comp_sub]; exact hχ q hq _) hp z
        have hofR : ‖Complex.ofRealCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
        refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
          (((contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)).mul
            (contDiff_latticeBump.comp (contDiff_id.sub contDiff_const))).contDiffAt)
            (WithTop.coe_le_coe.2 le_top)).trans ((mul_le_of_le_one_left (norm_nonneg _) hofR).trans
              (h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp)
                (mul_self_nonneg Cχ))))
      have hff_bd (p : ℕ) (hp : p ≤ N) (z : CoordinateSpace n) :
          ‖iteratedFDeriv ℝ p (fun z ↦ f₁ z * f₂ z) z‖ ≤ 2 ^ N * C_A ^ 2 * M_A ^ 2 :=
        ((ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
          (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hf₁.of_le (WithTop.coe_le_coe.2 le_top))
          (hf₂.of_le (WithTop.coe_le_coe.2 le_top)) hf₁_bd hf₂_bd hp z).trans
          ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp) (by positivity)).trans_eq
            (by ring))
      have hw_bd (p : ℕ) (hp : p ≤ N) (z : CoordinateSpace n) : ‖iteratedFDeriv ℝ p w z‖ ≤
          2 ^ N * (2 ^ N * (Cχ * Cχ) * (2 ^ N * C_A ^ 2)) * M_A ^ 2 :=
        ((ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
          (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (hχ_sm.of_le (WithTop.coe_le_coe.2 le_top))
          ((hf₁.mul hf₂).of_le (WithTop.coe_le_coe.2 le_top)) hχ₂_bd hff_bd hp z).trans
          ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp) (by positivity)).trans_eq
            (by ring))
      have hibp := (exists_norm_integral_cexp_phase_mul_le N n (C₀ := C_up) hClow).choose_spec.2
        isOpen_univ measurableSet_closedBall measure_closedBall_lt_top.ne hΦ.contDiffOn
        hw_sm hw_cpt (Set.subset_univ _) hw_supp hr_pos
        (fun z _ ↦ hgrad_low hk z) (fun p hp z _ ↦ hgrad_up hk p hp z) hw_bd
      have hr_ge1 : 1 ≤ ‖latticePoint (k₁ - k₂)‖ := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hz : latticePoint (k₁ - k₂) = 0 := Subsingleton.elim _ _
          rw [hz, norm_zero] at hk; simp at hk
        · exact le_trans (by linarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ n by exact_mod_cast hn)])
            hk.le
      have hrinv : ‖latticePoint (k₁ - k₂)‖⁻¹ ^ N ≤
          2 ^ N * (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-(N : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ N
        rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hr_pos (by positivity)]; linarith
      rw [Measure.real, volume_closedBall_eq_cellVolume, ENNReal.coe_toReal] at hibp
      have hB0 : 0 ≤ ibpBound N n (C₀ := C_up) hClow := ibpBound_nonneg N n (C₀ := C_up) hClow
      have hC0 : 0 ≤ ibpBound N n (C₀ := C_up) hClow *
          (2 ^ N * (2 ^ N * (Cχ * Cχ) * (2 ^ N * C_A ^ 2)) * M_A ^ 2) * cellVolume n := by
        positivity
      have hmax : 2 ^ N * (ibpBound N n (C₀ := C_up) hClow *
          (2 ^ N * (2 ^ N * (Cχ * Cχ) * (2 ^ N * C_A ^ 2))) * cellVolume n) ≤
          twoBumpConst n (ibpBound N n (C₀ := C_up) hClow) C_A Cχ := by
        dsimp only [twoBumpConst, N]; exact le_max_right _ _
      calc ‖∫ z, _‖ ≤ (ibpBound N n (C₀ := C_up) hClow * (2 ^ N * (2 ^ N * (Cχ * Cχ) *
              (2 ^ N * C_A ^ 2)) * M_A ^ 2) * cellVolume n) * ‖latticePoint (k₁ - k₂)‖⁻¹ ^ N := by
            simpa only [ibpBound, w, χ₂, mul_assoc] using hibp
        _ ≤ (ibpBound N n (C₀ := C_up) hClow * (2 ^ N * (2 ^ N * (Cχ * Cχ) *
              (2 ^ N * C_A ^ 2)) * M_A ^ 2) * cellVolume n) *
              (2 ^ N * (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-(N : ℝ))) :=
            mul_le_mul_of_nonneg_left hrinv hC0
        _ = (2 ^ N * (ibpBound N n (C₀ := C_up) hClow *
              (2 ^ N * (2 ^ N * (Cχ * Cχ) * (2 ^ N * C_A ^ 2))) * cellVolume n)) *
              (M_A ^ 2 * (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-(N : ℝ))) := by ring
        _ ≤ twoBumpConst n (ibpBound N n (C₀ := C_up) hClow) C_A Cχ * M_A ^ 2 *
              (1 + ‖latticePoint (k₁ - k₂)‖) ^ (-(N : ℝ)) :=
            (mul_le_mul_of_nonneg_right hmax (by positivity)).trans_eq (by ring)
  · have hdisj (z : CoordinateSpace n) :
        latticeBump n (z - latticePoint l₁) * latticeBump n (z - latticePoint l₂) = 0 := by
      by_contra hne
      have h1 := mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hne)
      have h2 := mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hne)
      rw [mem_closedBall, dist_eq_norm] at h1 h2
      have htri := norm_sub_le (z - latticePoint l₂) (z - latticePoint l₁)
      rw [sub_sub_sub_cancel_left, ← latticePoint_sub] at htri
      linarith [not_le.1 hl]
    simp [hdisj]

private lemma starRingEnd_cexp_mul_I (x : ℝ) :
    starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I)) = (Complex.exp ((x : ℂ) * Complex.I))⁻¹ := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]

private lemma adjoint_fioPieceKernel_comp {n : ℕ}
    (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (y y' : CoordinateSpace n) :
    (∫ ζ, adjoint (fioPieceKernel φ A ν ζ y) ∘L fioPieceKernel φ A μ ζ y') =
      ((latticeBump n (y - latticePoint ν.1) * latticeBump n (y' - latticePoint μ.1) :
        ℝ) : ℂ) •
        ((∫ ζ, Complex.exp (((φ (y', (2 * π) • ζ) - φ (y, (2 * π) • ζ) : ℝ) : ℂ) * Complex.I) *
          (((latticeBump n (ζ - latticePoint ν.2) *
            latticeBump n (ζ - latticePoint μ.2) : ℝ) : ℂ) *
            (star (A (y, (2 * π) • ζ)) * A (y', (2 * π) • ζ)))) •
          ContinuousLinearMap.id ℂ ℂ) := by
  rw [← integral_smul_const, ← integral_smul]
  congr 1 with ζ
  simp only [fioPieceKernel_def, map_smulₛₗ, adjoint_id, comp_smul, smul_smul, comp_id,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, starRingEnd_cexp_mul_I, ← Complex.star_def]
  congr 1
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_mul_inv]
  ac_rfl

private lemma fioPieceKernel_comp_adjoint {n : ℕ}
    (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
    (A : CoordinateSpace n × CoordinateSpace n → ℂ)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (ζ ζ' : CoordinateSpace n) :
    (∫ y, fioPieceKernel φ A ν ζ y ∘L adjoint (fioPieceKernel φ A μ ζ' y)) =
      ((latticeBump n (ζ - latticePoint ν.2) * latticeBump n (ζ' - latticePoint μ.2) :
        ℝ) : ℂ) •
        ((∫ y, Complex.exp (((φ (y, (2 * π) • ζ) - φ (y, (2 * π) • ζ') : ℝ) : ℂ) * Complex.I) *
          (((latticeBump n (y - latticePoint ν.1) *
            latticeBump n (y - latticePoint μ.1) : ℝ) : ℂ) *
            (A (y, (2 * π) • ζ) * star (A (y, (2 * π) • ζ'))))) •
          ContinuousLinearMap.id ℂ ℂ) := by
  rw [← integral_smul_const, ← integral_smul]
  congr 1 with y
  simp only [fioPieceKernel_def, map_smulₛₗ, adjoint_id, comp_smul, smul_smul, comp_id,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, starRingEnd_cexp_mul_I, ← Complex.star_def]
  congr 1
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_mul_inv]
  ac_rfl

private lemma gradient_phaseDiff_snd {n : ℕ}
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (y y' ζ : CoordinateSpace n) :
    ∇ (fun ζ' ↦ φ (y', (2 * π) • ζ') - φ (y, (2 * π) • ζ')) ζ =
      (2 * π) • (∇ (fun η ↦ φ (y', η)) ((2 * π) • ζ) -
        ∇ (fun η ↦ φ (y, η)) ((2 * π) • ζ)) := by
  apply (InnerProductSpace.toDual ℝ (CoordinateSpace n)).injective
  simp only [map_smul, map_sub, toDual_gradient]
  have hsc (z : CoordinateSpace n) : fderiv ℝ (fun w ↦ φ (z, (2 * π) • w)) ζ =
      (2 * π) • fderiv ℝ (fun η ↦ φ (z, η)) ((2 * π) • ζ) := by
    ext v
    have hf : DifferentiableAt ℝ (fun η ↦ φ (z, η)) ((2 * π) • ζ) :=
      (hφ.comp ((contDiff_const (c := z)).prodMk contDiff_id)).differentiable (by simp) _
    rw [show (fun w ↦ φ (z, (2 * π) • w)) = (fun η ↦ φ (z, η)) ∘ ((2 * π) • ·) from rfl,
      (hf.hasFDerivAt.comp ζ ((hasFDerivAt_id ζ).const_smul (2 * π))).fderiv]
    simp
  rw [show fderiv ℝ (fun ζ' ↦ φ (y', (2 * π) • ζ') - φ (y, (2 * π) • ζ')) ζ =
      fderiv ℝ (fun w ↦ φ (y', (2 * π) • w)) ζ - fderiv ℝ (fun w ↦ φ (y, (2 * π) • w)) ζ from
    fderiv_sub ((hφ.comp (contDiff_const.prodMk (contDiff_const_smul (2 * π)))).differentiable
      (by simp) ζ) ((hφ.comp (contDiff_const.prodMk
        (contDiff_const_smul (2 * π)))).differentiable (by simp) ζ), hsc y', hsc y, smul_sub]

private lemma norm_iteratedFDeriv_phaseDiff_snd_le {n : ℕ}
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) {C_φ : ℝ}
    (hCφ : 0 ≤ C_φ)
    (hφ_bd2 : ∀ (β : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
      1 ≤ β.length → β.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv [j] β φ y ξ‖ ≤ C_φ)
    (y y' : CoordinateSpace n) {k : ℕ} (hk : k ≤ 2 * n + 1) (ζ : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k (∇ fun ζ' ↦ φ (y', (2 * π) • ζ') - φ (y, (2 * π) • ζ')) ζ‖ ≤
      ((3 / 2 : ℝ) * (2 * π) ^ (2 * n + 2) * max 1 (n : ℝ) ^ (2 * n + 3) * C_φ) *
        (2 / 3 : ℝ) * ‖y' - y‖ := by
  let N : ℕ := 2 * n + 1
  let ψ : CoordinateSpace n → ℝ := fun η ↦ φ (y', η) - φ (y, η)
  have hψ_sm : ContDiff ℝ ∞ ψ := (hφ.comp ((contDiff_const (c := y')).prodMk contDiff_id)).sub
    (hφ.comp ((contDiff_const (c := y)).prodMk contDiff_id))
  have hgeq' : (∇ fun ζ' ↦ φ (y', (2 * π) • ζ') - φ (y, (2 * π) • ζ')) =
      fun w ↦ (2 * π) • ∇ ψ ((2 * π) • w) := by
    ext1 w
    rw [gradient_phaseDiff_snd hφ]
    congr 1
    apply (InnerProductSpace.toDual ℝ (CoordinateSpace n)).injective
    simp only [map_sub, toDual_gradient]
    exact (fderiv_sub
      (((hφ.comp ((contDiff_const (c := y')).prodMk contDiff_id)).differentiable (by simp)) _)
      (((hφ.comp ((contDiff_const (c := y)).prodMk contDiff_id)).differentiable
        (by simp)) _)).symm
  have hgψ_sm : ContDiff ℝ ∞ (∇ ψ) := hψ_sm.gradient_right (by simp)
  have hgψ_comp : ContDiffAt ℝ k (fun w ↦ ∇ ψ ((2 * π) • w)) ζ :=
    (hgψ_sm.comp (contDiff_id.const_smul (2 * π))).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  rw [hgeq', iteratedFDeriv_const_smul_apply' hgψ_comp,
    congrFun (iteratedFDeriv_comp_const_smul (2 * π)
      (hgψ_sm.of_le (WithTop.coe_le_coe.2 le_top)) (i := k)) ζ,
    norm_smul, norm_smul, Real.norm_of_nonneg two_pi_pos.le, norm_pow,
    Real.norm_of_nonneg two_pi_pos.le]
  have hψ_k := norm_iteratedFDeriv_gradient_le hψ_sm N (M := (n : ℝ) * C_φ * ‖y' - y‖)
    (by positivity) (fun β j η hβ ↦ by
      simpa using norm_coordinateDeriv_phase_sub_fst_le hφ hφ_bd2
        (β ++ [j]) (by simp) (by simp; omega) y y' η) hk ((2 * π) • ζ)
  have hpow2π : (2 * π) * (2 * π) ^ k ≤ (2 * π) ^ (N + 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [two_le_pi]) (by omega)
  calc (2 * π) * ((2 * π) ^ k * ‖iteratedFDeriv ℝ k (∇ ψ) ((2 * π) • ζ)‖)
      = ((2 * π) * (2 * π) ^ k) * ‖iteratedFDeriv ℝ k (∇ ψ) ((2 * π) • ζ)‖ := by ring
    _ ≤ (2 * π) ^ (N + 1) * (max 1 (n : ℝ) ^ (N + 1) * ((n : ℝ) * C_φ * ‖y' - y‖)) :=
        mul_le_mul hpow2π hψ_k (norm_nonneg _) (by positivity)
    _ ≤ (2 * π) ^ (N + 1) * (max 1 (n : ℝ) ^ (N + 1) * (max 1 (n : ℝ) * C_φ * ‖y' - y‖)) := by
        gcongr; exact le_max_right _ _
    _ = ((3 / 2 : ℝ) * (2 * π) ^ (2 * n + 2) * max 1 (n : ℝ) ^ (2 * n + 3) * C_φ) *
          (2 / 3 : ℝ) * ‖y' - y‖ := by dsimp [N]; ring

/-- Schur-test operator-norm decay of `T_ν† ∘ T_μ` for the unit-scale FIO pieces `fioPieceOp`. -/
theorem norm_adjoint_fioPieceOp_comp_le {n : ℕ} {C C_φ Cχ M_A : ℝ}
    (hC : 0 < C) (hCφ : 0 ≤ C_φ) (hCχ : 0 ≤ Cχ) (hMA : 0 ≤ M_A)
    (hχ : ∀ p ≤ 2 * n + 1, ∀ z, ‖iteratedFDeriv ℝ p (latticeBump n) z‖ ≤ Cχ)
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {A : CoordinateSpace n × CoordinateSpace n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ A)
    (hnd1 : ∀ x y ξ, C * ‖x - y‖ ≤
      ‖fderiv ℝ (fun η ↦ φ (x, η)) ξ - fderiv ℝ (fun η ↦ φ (y, η)) ξ‖)
    (hA_bd : ∀ (β : List (Fin n)) (y ξ : CoordinateSpace n),
      β.length ≤ 2 * n + 1 → ‖TauCeti.mixedDeriv [] β A y ξ‖ ≤ M_A)
    (hφ_bd2 : ∀ (β : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
      1 ≤ β.length → β.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv [j] β φ y ξ‖ ≤ C_φ)
    (hM : ∀ y ξ, ‖A (y, ξ)‖ ≤ M_A) (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖adjoint (fioPieceOp φ A hφ.continuous hA.continuous hMA hM ν) ∘L
        fioPieceOp φ A hφ.continuous hA.continuous hMA hM μ‖ ≤
      if ‖latticePoint (ν.2 - μ.2)‖ ≤ 2 * √n then
        pieceOrthogConst n hC C_φ Cχ * M_A ^ 2 *
          (1 + ‖latticePoint (ν.1 - μ.1)‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) * cellVolume n
      else 0 := by
  let N : ℕ := 2 * n + 1
  let C_A : ℝ := (2 * π) ^ N * max 1 (n : ℝ) ^ N
  let C_up : ℝ := (3 / 2 : ℝ) * (2 * π) ^ (N + 1) * max 1 (n : ℝ) ^ (N + 2) * C_φ
  have h2π : 1 ≤ ‖(2 * π : ℝ)‖ := by rw [Real.norm_of_nonneg two_pi_pos.le]; linarith [two_le_pi]
  have hA_conj : ContDiff ℝ ∞ (fun p ↦ star (A p)) := Complex.conjCLE.contDiff.comp hA
  have hconj_norm : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  have hA_snd_bd (k : ℕ) (hk : k ≤ N) (y ζ : CoordinateSpace n) :
      ‖iteratedFDeriv ℝ k (fun z ↦ A (y, (2 * π) • z)) ζ‖ ≤ C_A * M_A := by
    have hsm : ContDiff ℝ N (fun η ↦ A (y, η)) :=
      (hA.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.2 le_top)
    have h1 := hsm.norm_iteratedFDeriv_comp_const_smul_le (c := 2 * π)
      (fun p hp η ↦ (norm_iteratedFDeriv_slice_snd_le hA N (fun β hβ z w ↦ hA_bd β z w hβ)
        hp y η).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg n)
          (le_max_right _ _) p).trans (pow_le_pow_right₀ (le_max_left _ _) hp)) hMA))
      h2π hk ζ
    simpa only [Real.norm_of_nonneg two_pi_pos.le, C_A, mul_assoc] using h1
  have hA_conj_snd (k : ℕ) (hk : k ≤ N) (y ζ : CoordinateSpace n) :
      ‖iteratedFDeriv ℝ k (fun z ↦ star (A (y, (2 * π) • z))) ζ‖ ≤ C_A * M_A :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).norm_iteratedFDeriv_comp_left
      ((hA.comp (contDiff_const.prodMk (contDiff_const_smul (2 * π)))).contDiffAt)
      (WithTop.coe_le_coe.2 le_top)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hconj_norm).trans (hA_snd_bd k hk y ζ))
  have hK_eq := adjoint_fioPieceKernel_comp φ A ν μ
  refine (norm_le_of_eq_integralOperatorLp (T := adjoint
        (fioPieceOp φ A hφ.continuous hA.continuous hMA hM ν) ∘L
        fioPieceOp φ A hφ.continuous hA.continuous hMA hM μ) hK_eq
      (r := if ‖latticePoint (ν.2 - μ.2)‖ ≤ 2 * √n then
        pieceOrthogConst n hC C_φ Cχ * M_A ^ 2 *
          (1 + ‖latticePoint (ν.1 - μ.1)‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) else 0)
      (fun y y' ↦ ?_) (by split_ifs <;> positivity [pieceOrthogConst_nonneg n hC C_φ Cχ])
      (fun hA' hB' ↦ by
        unfold fioPieceOp; exact adjoint_comp_integralOperatorLp _ _ _ _ _ _ hA' hB')).trans_eq
    (by split_ifs <;> ring)
  rw [hK_eq]
  by_cases hy : latticeBump n (y - latticePoint ν.1) * latticeBump n (y' - latticePoint μ.1) = 0
  · simp only [hy, Complex.ofReal_zero, zero_smul, norm_zero]
    split_ifs <;> positivity [pieceOrthogConst_nonneg n hC C_φ Cχ]
  have hy1 := mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hy)
  have hy2 := mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hy)
  rw [norm_smul, norm_smul]
  have hbump_le : ‖((latticeBump n (y - latticePoint ν.1) *
      latticeBump n (y' - latticePoint μ.1) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]; exact norm_latticeBump_mul_le _ _
  refine (mul_le_mul hbump_le (mul_le_of_le_one_right (norm_nonneg _) norm_id_le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans ?_
  rw [one_mul]
  let Φ : CoordinateSpace n → ℝ := fun ζ ↦ φ (y', (2 * π) • ζ) - φ (y, (2 * π) • ζ)
  have hΦ_sm : ContDiff ℝ ∞ Φ := (hφ.comp (contDiff_const.prodMk (contDiff_const_smul (2 * π)))).sub
    (hφ.comp (contDiff_const.prodMk (contDiff_const_smul (2 * π))))
  exact norm_two_bump_oscillatory_integral_le (C_low := π * C) (C_up := C_up) (C_A := C_A)
    (by positivity) (by positivity) hMA hCχ hΦ_sm
    (hA_conj.comp (contDiff_const.prodMk (contDiff_const_smul (2 * π))))
    (hA.comp (contDiff_const.prodMk (contDiff_const_smul (2 * π)))) hχ
    (fun ζ ↦ ⟨by simpa using hM y ((2 * π) • ζ), hM y' ((2 * π) • ζ)⟩)
    (fun k hk ζ ↦ hA_conj_snd k hk y ζ) (fun k hk ζ ↦ hA_snd_bd k hk y' ζ) ν.1 μ.1 ν.2 μ.2
    (fun hr ζ ↦ by
      have hd := (latticePoint_dist_bounds hy1 hy2 hr).1
      rw [gradient_phaseDiff_snd hφ, norm_smul, Real.norm_of_nonneg two_pi_pos.le,
        norm_gradient_sub_eq_norm_fderiv_sub]
      calc (π * C) * ‖latticePoint (ν.1 - μ.1)‖
          = (2 * π) * (C * ((1 / 2 : ℝ) * ‖latticePoint (ν.1 - μ.1)‖)) := by ring
        _ ≤ (2 * π) * (C * ‖y' - y‖) := by gcongr
        _ ≤ _ := by gcongr; exact hnd1 y' y _)
    (fun hr k hk ζ ↦ by
      have hu := (latticePoint_dist_bounds hy1 hy2 hr).2
      refine (norm_iteratedFDeriv_phaseDiff_snd_le hφ hCφ hφ_bd2 y y' hk ζ).trans ?_
      calc ((3 / 2 : ℝ) * (2 * π) ^ (2 * n + 2) * max 1 (n : ℝ) ^ (2 * n + 3) * C_φ) *
            (2 / 3 : ℝ) * ‖y' - y‖
          ≤ ((3 / 2 : ℝ) * (2 * π) ^ (2 * n + 2) * max 1 (n : ℝ) ^ (2 * n + 3) * C_φ) *
              (2 / 3 : ℝ) * ((3 / 2 : ℝ) * ‖latticePoint (ν.1 - μ.1)‖) := by gcongr
        _ = C_up * ‖latticePoint (ν.1 - μ.1)‖ := by dsimp [C_up, N]; ring)

/-- Schur-test operator-norm decay of `T_ν ∘ T_μ†` for the unit-scale FIO pieces `fioPieceOp`. -/
theorem norm_fioPieceOp_comp_adjoint_le {n : ℕ} {C C_φ Cχ M_A : ℝ}
    (hC : 0 < C) (hCφ : 0 ≤ C_φ) (hCχ : 0 ≤ Cχ) (hMA : 0 ≤ M_A)
    (hχ : ∀ p ≤ 2 * n + 1, ∀ z, ‖iteratedFDeriv ℝ p (latticeBump n) z‖ ≤ Cχ)
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {A : CoordinateSpace n × CoordinateSpace n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ A)
    (hnd2 : ∀ y ξ η, C * ‖ξ - η‖ ≤
      ‖fderiv ℝ (fun z ↦ φ (z, ξ)) y - fderiv ℝ (fun z ↦ φ (z, η)) y‖)
    (hA_bd : ∀ (α : List (Fin n)) (y ξ : CoordinateSpace n),
      α.length ≤ 2 * n + 1 → ‖TauCeti.mixedDeriv α [] A y ξ‖ ≤ M_A)
    (hφ_bd1 : ∀ (α : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
      1 ≤ α.length → α.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv α [j] φ y ξ‖ ≤ C_φ)
    (hM : ∀ y ξ, ‖A (y, ξ)‖ ≤ M_A) (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖fioPieceOp φ A hφ.continuous hA.continuous hMA hM ν ∘L
        adjoint (fioPieceOp φ A hφ.continuous hA.continuous hMA hM μ)‖ ≤
      if ‖latticePoint (ν.1 - μ.1)‖ ≤ 2 * √n then
        pieceOrthogConst n hC C_φ Cχ * M_A ^ 2 *
          (1 + ‖latticePoint (ν.2 - μ.2)‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) * cellVolume n
      else 0 := by
  let N : ℕ := 2 * n + 1
  let C_A : ℝ := (2 * π) ^ N * max 1 (n : ℝ) ^ N
  let C_up : ℝ := (3 / 2 : ℝ) * (2 * π) ^ (N + 1) * max 1 (n : ℝ) ^ (N + 2) * C_φ
  have hA_conj : ContDiff ℝ ∞ (fun p ↦ star (A p)) := Complex.conjCLE.contDiff.comp hA
  have hconj_norm : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  have hA_fst_bd (k : ℕ) (hk : k ≤ N) (y ζ : CoordinateSpace n) :
      ‖iteratedFDeriv ℝ k (fun z ↦ A (z, (2 * π) • ζ)) y‖ ≤ C_A * M_A := by
    have h1 := (norm_iteratedFDeriv_slice_fst_le hA N (fun α hα z w ↦ hA_bd α z w hα)
      hk y ((2 * π) • ζ)).trans
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)) hMA)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith [two_le_pi]))) hMA)
  have hA_conj_fst (k : ℕ) (hk : k ≤ N) (y ζ : CoordinateSpace n) :
      ‖iteratedFDeriv ℝ k (fun z ↦ star (A (z, (2 * π) • ζ))) y‖ ≤ C_A * M_A :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).norm_iteratedFDeriv_comp_left
      ((hA.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
      (WithTop.coe_le_coe.2 le_top)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hconj_norm).trans (hA_fst_bd k hk y ζ))
  have hK_eq := fioPieceKernel_comp_adjoint φ A ν μ
  refine (norm_le_of_eq_integralOperatorLp (T :=
        fioPieceOp φ A hφ.continuous hA.continuous hMA hM ν ∘L
        adjoint (fioPieceOp φ A hφ.continuous hA.continuous hMA hM μ)) hK_eq
      (r := if ‖latticePoint (ν.1 - μ.1)‖ ≤ 2 * √n then
        pieceOrthogConst n hC C_φ Cχ * M_A ^ 2 *
          (1 + ‖latticePoint (ν.2 - μ.2)‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) else 0)
      (fun ζ ζ' ↦ ?_) (by split_ifs <;> positivity [pieceOrthogConst_nonneg n hC C_φ Cχ])
      (fun hA' hB' ↦ by
        unfold fioPieceOp; exact integralOperatorLp_comp_adjoint _ _ _ _ _ _ hA' hB')).trans_eq
    (by split_ifs <;> ring)
  rw [hK_eq]
  by_cases hζ : latticeBump n (ζ - latticePoint ν.2) * latticeBump n (ζ' - latticePoint μ.2) = 0
  · simp only [hζ, Complex.ofReal_zero, zero_smul, norm_zero]
    split_ifs <;> positivity [pieceOrthogConst_nonneg n hC C_φ Cχ]
  have hζ1 := mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hζ)
  have hζ2 := mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hζ)
  rw [norm_smul, norm_smul]
  have hbump_le : ‖((latticeBump n (ζ - latticePoint ν.2) *
      latticeBump n (ζ' - latticePoint μ.2) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]; exact norm_latticeBump_mul_le _ _
  refine (mul_le_mul hbump_le (mul_le_of_le_one_right (norm_nonneg _) norm_id_le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans ?_
  rw [one_mul]
  let Φ : CoordinateSpace n → ℝ := fun y ↦ φ (y, (2 * π) • ζ) - φ (y, (2 * π) • ζ')
  have hΦ_sm : ContDiff ℝ ∞ Φ := (hφ.comp (contDiff_id.prodMk contDiff_const)).sub
    (hφ.comp (contDiff_id.prodMk contDiff_const))
  exact norm_two_bump_oscillatory_integral_le (C_low := π * C) (C_up := C_up) (C_A := C_A)
    (by positivity) (by positivity) hMA hCχ hΦ_sm
    (hA.comp (contDiff_id.prodMk contDiff_const))
    (hA_conj.comp (contDiff_id.prodMk contDiff_const)) hχ
    (fun y ↦ ⟨hM y ((2 * π) • ζ), by simpa using hM y ((2 * π) • ζ')⟩)
    (fun k hk y ↦ hA_fst_bd k hk y ζ) (fun k hk y ↦ hA_conj_fst k hk y ζ') ν.2 μ.2 ν.1 μ.1
    (fun hr y ↦ by
      have hd := (latticePoint_dist_bounds hζ1 hζ2 hr).1
      have hsub : ∇ Φ y = ∇ (fun z ↦ φ (z, (2 * π) • ζ)) y -
          ∇ (fun z ↦ φ (z, (2 * π) • ζ')) y := by
        apply (InnerProductSpace.toDual ℝ (CoordinateSpace n)).injective
        simp only [map_sub, toDual_gradient]
        exact fderiv_sub ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) y) ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) y)
      rw [hsub, norm_gradient_sub_eq_norm_fderiv_sub]
      have h1 := hnd2 y ((2 * π) • ζ) ((2 * π) • ζ')
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg two_pi_pos.le, norm_sub_rev] at h1
      calc (π * C) * ‖latticePoint (ν.2 - μ.2)‖
          = (2 * π) * (C * ((1 / 2 : ℝ) * ‖latticePoint (ν.2 - μ.2)‖)) := by ring
        _ ≤ (2 * π) * (C * ‖ζ' - ζ‖) := by gcongr
        _ ≤ _ := by linarith)
    (fun hr k hk y ↦ by
      have hu := (latticePoint_dist_bounds hζ1 hζ2 hr).2
      have hΦ_k := norm_iteratedFDeriv_gradient_le hΦ_sm N
        (M := (n : ℝ) * C_φ * ‖(2 * π) • ζ - (2 * π) • ζ'‖) (by positivity)
        (fun α j w _ ↦ by
          simpa [Φ] using norm_coordinateDeriv_phase_sub_snd_le hφ hφ_bd1
            (α ++ [j]) (by simp) (by simp; omega) w ((2 * π) • ζ) ((2 * π) • ζ')) hk y
      have h2πn : ‖(2 * π) • ζ - (2 * π) • ζ'‖ ≤
          (2 * π) ^ (N + 1) * ((3 / 2 : ℝ) * ‖latticePoint (ν.2 - μ.2)‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg two_pi_pos.le, norm_sub_rev]
        have h2πpow : (2 * π : ℝ) ≤ (2 * π) ^ (N + 1) :=
          le_self_pow₀ (by linarith [two_le_pi]) (by omega)
        exact (mul_le_mul_of_nonneg_left hu two_pi_pos.le).trans
          (mul_le_mul_of_nonneg_right h2πpow (by positivity))
      calc ‖iteratedFDeriv ℝ k (∇ Φ) y‖
          ≤ max 1 (n : ℝ) ^ (N + 1) * ((n : ℝ) * C_φ * ‖(2 * π) • ζ - (2 * π) • ζ'‖) := hΦ_k
        _ ≤ max 1 (n : ℝ) ^ (N + 1) * (max 1 (n : ℝ) * C_φ *
              ((2 * π) ^ (N + 1) * ((3 / 2 : ℝ) * ‖latticePoint (ν.2 - μ.2)‖))) := by
            gcongr; exact le_max_right _ _
        _ = C_up * ‖latticePoint (ν.2 - μ.2)‖ := by dsimp [C_up]; ring)

private def overlapFinset (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Icc (-⌈2 * √n⌉) ⌈2 * √n⌉

private lemma card_filter_latticePoint_le (n : ℕ) (c : Fin n → ℤ) (s : Finset (Fin n → ℤ)) :
    (s.filter fun m ↦ ‖latticePoint (c - m)‖ ≤ 2 * √n).card ≤ (overlapFinset n).card := by
  refine Finset.card_le_card_of_injOn (fun m ↦ c - m) (fun m hm ↦ ?_) (fun a _ b _ h ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hm
    simp only [overlapFinset, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : |((c - m) i : ℝ)| ≤ 2 * √n :=
      (show |((c - m) i : ℝ)| = ‖latticePoint (c - m) i‖ by simp).trans_le
        ((PiLp.norm_apply_le _ i).trans hm.2)
    rw [abs_le] at hi
    have hceil : (2 * √n : ℝ) ≤ (⌈2 * √n⌉ : ℤ) := Int.le_ceil _
    exact ⟨Int.cast_le.1 (show ((-⌈2 * √n⌉ : ℤ) : ℝ) ≤ ((c - m) i : ℤ) by push_cast; linarith),
      Int.cast_le.1 (show (((c - m) i : ℤ) : ℝ) ≤ (⌈2 * √n⌉ : ℤ) by linarith)⟩
  · simpa using congrArg (fun x ↦ c - x) h

private lemma sum_sqrt_le_of_pair_bound {n : ℕ} {B M_A : ℝ} (hB : 0 ≤ B) (hMA : 0 ≤ M_A)
    {P : (Fin n → ℤ) × (Fin n → ℤ) → ℝ} (c₁ c₂ : Fin n → ℤ)
    (hP : ∀ μ, P μ ≤ if ‖latticePoint (c₂ - μ.2)‖ ≤ 2 * √n then
      B * M_A ^ 2 * (1 + ‖latticePoint (c₁ - μ.1)‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) * cellVolume n
    else 0)
    (s : Finset ((Fin n → ℤ) × (Fin n → ℤ))) :
    ∑ μ ∈ s, √(P μ) ≤ ((overlapFinset n).card : ℝ) * √(B * cellVolume n) *
      (∑' d : Fin n → ℤ, latticeHalfWeight n d) * M_A := by
  have hsplit (μ : (Fin n → ℤ) × (Fin n → ℤ)) :
      √(P μ) ≤ if ‖latticePoint (c₂ - μ.2)‖ ≤ 2 * √n then
        √(B * cellVolume n) * M_A * latticeHalfWeight n (c₁ - μ.1) else 0 := by
    refine (Real.sqrt_le_sqrt (hP μ)).trans ?_
    split_ifs
    · have hsq : (latticeHalfWeight n (c₁ - μ.1)) ^ 2 =
          (1 + ‖latticePoint (c₁ - μ.1)‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) := by
        rw [latticeHalfWeight, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
      rw [show B * M_A ^ 2 * (1 + ‖latticePoint (c₁ - μ.1)‖) ^ (-((2 * n + 1 : ℕ) : ℝ)) *
          cellVolume n = (B * cellVolume n) * M_A ^ 2 * (latticeHalfWeight n (c₁ - μ.1)) ^ 2 by
          rw [hsq]; ring, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hMA, Real.sqrt_sq (latticeHalfWeight_nonneg n _)]
    · simp
  refine (sum_le_sum fun μ _ ↦ hsplit μ).trans ?_
  rw [← sum_filter]
  let s₁ := s.image Prod.fst
  let s₂ := s.image Prod.snd
  have hsub : (s.filter fun μ ↦ ‖latticePoint (c₂ - μ.2)‖ ≤ 2 * √n) ⊆
      s₁ ×ˢ (s₂.filter fun m ↦ ‖latticePoint (c₂ - m)‖ ≤ 2 * √n) := fun μ hμ ↦ by
    rw [mem_filter] at hμ
    exact mem_product.2 ⟨mem_image_of_mem _ hμ.1, mem_filter.2 ⟨mem_image_of_mem _ hμ.1, hμ.2⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hMA) (latticeHalfWeight_nonneg n _)).trans ?_
  simp only [sum_product, sum_const, nsmul_eq_mul]
  have hs₁ : ∑ x ∈ s₁, √(B * cellVolume n) * M_A * latticeHalfWeight n (c₁ - x) ≤
      √(B * cellVolume n) * M_A * ∑' d : Fin n → ℤ, latticeHalfWeight n d := by
    rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← (Equiv.subLeft c₁).tsum_eq]
    exact ((Equiv.subLeft c₁).summable_iff.2 (summable_latticeHalfWeight n)).sum_le_tsum s₁
      fun _ _ ↦ latticeHalfWeight_nonneg n _
  calc ∑ _x ∈ s₁, ((s₂.filter fun m ↦ ‖latticePoint (c₂ - m)‖ ≤ 2 * √n).card : ℝ) *
          (√(B * cellVolume n) * M_A * latticeHalfWeight n (c₁ - _x))
      = ((s₂.filter fun m ↦ ‖latticePoint (c₂ - m)‖ ≤ 2 * √n).card : ℝ) *
          ∑ x ∈ s₁, √(B * cellVolume n) * M_A * latticeHalfWeight n (c₁ - x) := by rw [← mul_sum]
    _ ≤ ((overlapFinset n).card : ℝ) * (√(B * cellVolume n) * M_A *
          ∑' d : Fin n → ℤ, latticeHalfWeight n d) :=
        mul_le_mul (Nat.cast_le.2 (card_filter_latticePoint_le n c₂ s₂)) hs₁
          (sum_nonneg fun _ _ ↦
            mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hMA) (latticeHalfWeight_nonneg n _))
          (Nat.cast_nonneg _)
    _ = ((overlapFinset n).card : ℝ) * √(B * cellVolume n) *
          (∑' d : Fin n → ℤ, latticeHalfWeight n d) * M_A := by ring

private lemma adjoint_exists_hasSum_of_hasSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*}
    (T : ι → H →L[ℂ] H) {A : ℝ} (hA : 0 ≤ A)
    (h₁ : ∀ i (s : Finset ι), ∑ j ∈ s, √‖adjoint (T i) ∘L T j‖ ≤ A)
    (h₂ : ∀ i (s : Finset ι), ∑ j ∈ s, √‖T i ∘L adjoint (T j)‖ ≤ A) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ A ∧ (∀ f, HasSum (fun i ↦ T i f) (S f)) ∧
      (∀ f, HasSum (fun i ↦ adjoint (T i) f) (adjoint S f)) := by
  obtain ⟨S, hSn, hS⟩ := exists_hasSum_apply_of_almost_orthogonal T hA h₁ h₂
  obtain ⟨S', -, hS'⟩ := exists_hasSum_apply_of_almost_orthogonal (fun i ↦ adjoint (T i)) hA
    (fun i s ↦ by simpa only [adjoint_adjoint] using h₂ i s)
    (fun i s ↦ by simpa only [adjoint_adjoint] using h₁ i s)
  have hS'_eq : S' = adjoint S := by
    refine (eq_adjoint_iff S' S).2 fun f g ↦ ?_
    have hs1 : HasSum (fun i ↦ ⟪g, adjoint (T i) f⟫_ℂ) ⟪g, S' f⟫_ℂ := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (hS' f).map (innerSL ℂ g) (innerSL ℂ g).continuous
    have hs2 : HasSum (fun i ↦ ⟪T i g, f⟫_ℂ) ⟪S g, f⟫_ℂ := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        innerSL_apply_apply, inner_conj_symm] using ((hS g).map (innerSL ℂ f)
          (innerSL ℂ f).continuous).map Complex.conjCLE Complex.conjCLE.continuous
    simp_rw [adjoint_inner_right (T _) g f] at hs1
    rw [← inner_conj_symm (S' f) g, ← inner_conj_symm f (S g), hs1.unique hs2]
  exact ⟨S, hSn, hS, hS'_eq ▸ hS'⟩

/-- Cotlar–Stein strong-operator convergence of the unit-scale FIO piece series `∑ ν, T_ν` and
its adjoint series `∑ ν, T_ν†` on `L²(ℝⁿ)`. -/
theorem exists_hasSum_fioPieceOp (n : ℕ) {C C_φ : ℝ} (hC : 0 < C) (hCφ : 0 ≤ C_φ) :
    ∃ C_cs : ℝ, 0 ≤ C_cs ∧
      ∀ (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
        (A : CoordinateSpace n × CoordinateSpace n → ℂ) (M_A : ℝ) (hMA : 0 ≤ M_A)
        (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ A),
        (∀ x y ξ, C * ‖x - y‖ ≤
          ‖fderiv ℝ (fun η ↦ φ (x, η)) ξ - fderiv ℝ (fun η ↦ φ (y, η)) ξ‖) →
        (∀ y ξ η, C * ‖ξ - η‖ ≤
          ‖fderiv ℝ (fun z ↦ φ (z, ξ)) y - fderiv ℝ (fun z ↦ φ (z, η)) y‖) →
        (∀ (α β : List (Fin n)) (y ξ : CoordinateSpace n), α.length ≤ 2 * n + 1 →
          β.length ≤ 2 * n + 1 → ‖TauCeti.mixedDeriv α β A y ξ‖ ≤ M_A) →
        ∀ (hM : ∀ y ξ, ‖A (y, ξ)‖ ≤ M_A),
        (∀ (α : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
          1 ≤ α.length → α.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv α [j] φ y ξ‖ ≤ C_φ) →
        (∀ (β : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
          1 ≤ β.length → β.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv [j] β φ y ξ‖ ≤ C_φ) →
        ∃ S : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
            Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
          ‖S‖ ≤ C_cs * M_A ∧
          (∀ f, HasSum (fun ν ↦ fioPieceOp φ A hφ.continuous hA.continuous hMA hM ν f) (S f)) ∧
          (∀ f, HasSum (fun ν ↦ adjoint (fioPieceOp φ A hφ.continuous hA.continuous hMA hM ν) f)
            (adjoint S f)) := by
  obtain ⟨Cχ, hCχ0, hχ⟩ := hasCompactSupport_latticeBump.exists_bound_iteratedFDeriv
    (contDiff_latticeBump (n := n)) (2 * n + 1)
  let B : ℝ := pieceOrthogConst n hC C_φ Cχ
  have hB0 : 0 ≤ B := pieceOrthogConst_nonneg n hC C_φ Cχ
  let C_cs : ℝ := ((overlapFinset n).card : ℝ) * √(B * cellVolume n) *
    ∑' d : Fin n → ℤ, latticeHalfWeight n d
  have hCcs0 : 0 ≤ C_cs := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    (tsum_nonneg (latticeHalfWeight_nonneg n))
  refine ⟨C_cs, hCcs0, fun φ A M_A hMA hφ hA hnd1 hnd2 hA_bd hM hφ_bd1 hφ_bd2 ↦ ?_⟩
  let T : (Fin n → ℤ) × (Fin n → ℤ) → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fioPieceOp φ A hφ.continuous hA.continuous hMA hM
  have h₁ (ν s) : ∑ μ ∈ s, √‖adjoint (T ν) ∘L T μ‖ ≤ C_cs * M_A :=
    sum_sqrt_le_of_pair_bound hB0 hMA ν.1 ν.2 (fun μ ↦
      norm_adjoint_fioPieceOp_comp_le hC hCφ hCχ0 hMA hχ hφ hA hnd1
        (fun β y ξ hβ ↦ hA_bd [] β y ξ (by simp) hβ) hφ_bd2 hM ν μ) s
  have h₂ (ν s) : ∑ μ ∈ s, √‖T ν ∘L adjoint (T μ)‖ ≤ C_cs * M_A := by
    rw [show ∑ μ ∈ s, √‖T ν ∘L adjoint (T μ)‖ =
        ∑ μ ∈ s.image Prod.swap, √‖T ν ∘L adjoint (T μ.swap)‖ by
      rw [Finset.sum_image fun a _ b _ h ↦ Prod.swap_injective h]; simp only [Prod.swap_swap]]
    exact sum_sqrt_le_of_pair_bound hB0 hMA ν.2 ν.1 (fun μ ↦
      norm_fioPieceOp_comp_adjoint_le hC hCφ hCχ0 hMA hχ hφ hA hnd2
        (fun α y ξ hα ↦ hA_bd α [] y ξ hα (by simp)) hφ_bd1 hM ν μ.swap) (s.image Prod.swap)
  exact adjoint_exists_hasSum_of_hasSum T (mul_nonneg hCcs0 hMA) h₁ h₂

end AlmostOrthogonality

/-! ### Ruzhansky–Sugimoto (2006) Global $L^2$-Boundedness Theorem -/

section MainTheorem

/-- **Ruzhansky–Sugimoto (2006) global $L^2$-boundedness theorem** (proved in Lean with standard
axioms).
If `φ, A ∈ C^∞(ℝⁿ × ℝⁿ)` with real-valued `φ` satisfying global non-degeneracy
`C ‖x - y‖ ≤ ‖∂_ξ φ(x, ξ) - ∂_ξ φ(y, ξ)‖` and `C ‖ξ - η‖ ≤ ‖∂_y φ(y, ξ) - ∂_y φ(y, η)‖`,
uniform bounds `‖∂_y^α ∂_ξ^β A‖ ≤ M_A` for `|α|, |β| ≤ 2n + 1`, and uniform bounds
`‖∂_y^α ∂_ξ φ‖ ≤ C_φ` (`1 ≤ |α| ≤ 2n + 2`) and `‖∂_y ∂_ξ^β φ‖ ≤ C_φ` (`1 ≤ |β| ≤ 2n + 2`),
then there exists `C' ≥ 0` depending only on `n, C, C_φ` (not on `A` or `M_A`) and a bounded
linear operator `T : L²(ℝⁿ) →L[ℂ] L²(ℝⁿ)` with `‖T‖ ≤ C' * M_A` agreeing with
`fioOscillatoryOp φ A u` almost everywhere for every test function `u ∈ 𝓓(ℝⁿ; ℂ)`. -/
theorem exists_fioOscillatoryOp_L2_bound (n : ℕ) {C C_φ : ℝ} (hC : 0 < C) (hCφ : 0 ≤ C_φ) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ (φ : CoordinateSpace n × CoordinateSpace n → ℝ)
        (A : CoordinateSpace n × CoordinateSpace n → ℂ) (M_A : ℝ),
        0 ≤ M_A → ContDiff ℝ ∞ φ → ContDiff ℝ ∞ A →
        (∀ x y ξ, C * ‖x - y‖ ≤
          ‖fderiv ℝ (fun η ↦ φ (x, η)) ξ - fderiv ℝ (fun η ↦ φ (y, η)) ξ‖) →
        (∀ y ξ η, C * ‖ξ - η‖ ≤
          ‖fderiv ℝ (fun z ↦ φ (z, ξ)) y - fderiv ℝ (fun z ↦ φ (z, η)) y‖) →
        (∀ (α β : List (Fin n)) (y ξ : CoordinateSpace n), α.length ≤ 2 * n + 1 →
          β.length ≤ 2 * n + 1 → ‖TauCeti.mixedDeriv α β A y ξ‖ ≤ M_A) →
        (∀ (α : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
          1 ≤ α.length → α.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv α [j] φ y ξ‖ ≤ C_φ) →
        (∀ (β : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
          1 ≤ β.length → β.length ≤ 2 * n + 2 → ‖TauCeti.mixedDeriv [j] β φ y ξ‖ ≤ C_φ) →
        ∃ T : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
            Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
          ‖T‖ ≤ C' * M_A ∧
          ∀ u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ),
            T (TestFunction.ambientToLp 2 volume u) =ᵐ[volume] fioOscillatoryOp φ A u := by
  obtain ⟨C', hC'0, hcs⟩ := exists_hasSum_fioPieceOp n hC hCφ
  refine ⟨C', hC'0, fun φ A M_A hMA hφ hA hnd1 hnd2 hA_bd hφ_bd1 hφ_bd2 ↦ ?_⟩
  let hM : ∀ y ξ, ‖A (y, ξ)‖ ≤ M_A := fun y ξ ↦ by simpa using hA_bd [] [] y ξ (by simp) (by simp)
  obtain ⟨S, hSn, hS, _⟩ := hcs φ A M_A hMA hφ hA hnd1 hnd2 hA_bd hM hφ_bd1 hφ_bd2
  let Finv : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] Lp ℂ 2 volume :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] Lp ℂ 2 volume := Finv ∘L S
  refine ⟨T, ContinuousLinearMap.opNorm_le_bound T (mul_nonneg hC'0 hMA) fun f ↦ ?_, fun u ↦ ?_⟩
  · simp only [T, Finv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
    exact (S.le_opNorm f).trans (mul_le_mul_of_nonneg_right hSn (norm_nonneg f))
  · have hS_eq : S (TestFunction.ambientToLp 2 volume u) =ᵐ[volume]
        fun ζ ↦ fioFourierSlice φ A u ((2 * π) • ζ) := by
      refine Lp.ae_eq_of_hasSum_of_ae_hasSum (hS _) ?_
      filter_upwards [ae_all_iff.2 fun ν ↦
        coeFn_fioPieceOp φ A hφ.continuous hA.continuous hMA hM ν u] with ζ hζ
      simp_rw [hζ]
      let g : CoordinateSpace n → ℂ := fun y ↦
        Complex.exp (φ (y, (2 * π) • ζ) * Complex.I) * A (y, (2 * π) • ζ) * u y
      have hg_int : Integrable g :=
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hφ.continuous.comp
          (continuous_id.prodMk continuous_const))).mul continuous_const)).mul
          (hA.continuous.comp (continuous_id.prodMk continuous_const))).mul
          u.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_left
      have hsum_bump (y : CoordinateSpace n) :
          HasSum (fun ν : (Fin n → ℤ) × (Fin n → ℤ) ↦
            latticeBump n (ζ - latticePoint ν.2) * latticeBump n (y - latticePoint ν.1)) 1 := by
        simpa [mul_one, mul_comm (latticeBump n (ζ - _))] using
          (hasSum_latticeBump_sub y).mul (hasSum_latticeBump_sub ζ)
            ((hasSum_latticeBump_sub y).summable.mul_of_nonneg (hasSum_latticeBump_sub ζ).summable
              (fun _ ↦ latticeBump_nonneg _) fun _ ↦ latticeBump_nonneg _)
      rw [fioFourierSlice_def]
      simp_rw [show ∀ ν y, fioPieceKernel φ A ν ζ y (u y) =
          (latticeBump n (ζ - latticePoint ν.2) * latticeBump n (y - latticePoint ν.1)) • g y from
        fun ν y ↦ by simp only [fioPieceKernel_def, g, FunLike.coe_smul, id_apply, Pi.smul_apply,
          Complex.real_smul]; ring]
      exact hasSum_integral_of_dominated_convergence
        (fun ν y ↦ latticeBump n (ζ - latticePoint ν.2) * latticeBump n (y - latticePoint ν.1) *
          ‖g y‖)
        (fun _ ↦ (continuous_const.mul ((contDiff_latticeBump (k := 0)).continuous.comp
          (continuous_id.sub continuous_const))).aestronglyMeasurable.smul hg_int.1)
        (fun _ ↦ .of_forall fun _ ↦ by simp [abs_of_nonneg (latticeBump_nonneg _)])
        (.of_forall fun y ↦ ((hsum_bump y).mul_right _).summable)
        (by simpa [((hsum_bump _).mul_right _).tsum_eq] using hg_int.norm)
        (.of_forall fun y ↦ by simpa using (hsum_bump y).smul_const (g y))
    have hg_int : Integrable (fun ζ ↦ fioFourierSlice φ A u ((2 * π) • ζ)) :=
      (integrable_fioFourierSlice hC hCφ hMA hφ hA hnd2
        (fun α y ξ hα ↦ hA_bd α [] y ξ hα (by simp)) hφ_bd1 u).comp_smul two_pi_pos.ne'
    have hT_ae : T (TestFunction.ambientToLp 2 volume u) =ᵐ[volume]
        𝓕⁻ (fun ζ ↦ fioFourierSlice φ A u ((2 * π) • ζ)) := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
        hg_int.continuous_fourierInv.locallyIntegrable fun ψ ↦ ?_
      change (Lp.toTemperedDistribution (𝓕⁻ (S (TestFunction.ambientToLp 2 volume u)))) ψ = _
      rw [← Lp.fourierInv_toTemperedDistribution_eq]
      exact Lp.fourierInv_toTemperedDistribution_apply _ hg_int hS_eq ψ
    filter_upwards [hT_ae] with x hx
    rw [hx, Real.fourierInv_eq, fioOscillatoryOp_def]
    have hfun : (fun ζ ↦ 𝐞 ⟪ζ, x⟫_ℝ • fioFourierSlice φ A u ((2 * π) • ζ)) = fun ζ ↦
        Complex.exp (⟪x, (2 * π) • ζ⟫_ℝ * Complex.I) * fioFourierSlice φ A u ((2 * π) • ζ) := by
      ext ζ; rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]; congr 2
      simp only [inner_smul_right, real_inner_comm]
    have hsc := Measure.integral_comp_smul volume
      (fun ξ : CoordinateSpace n ↦ Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * fioFourierSlice φ A u ξ)
      (2 * π)
    simp only [finrank_euclideanSpace_fin] at hsc
    rw [hfun, hsc, abs_of_nonneg (by positivity)]

end MainTheorem

end Microlocal

end
