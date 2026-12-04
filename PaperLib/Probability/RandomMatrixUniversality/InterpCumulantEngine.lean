module

public import PaperLib.Probability.RandomMatrixUniversality.ResolventCumulantEngine
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Interpolated Wigner--GUE Cumulant Expansion Engine

Shared (under standard Lean axioms) analytical and probabilistic engine for interpolated complex
Hermitian
Wigner--GUE matrices `M(θ) = cos θ • A + sin θ • G`, used both for the local semicircle law and
for the Green function comparison along the interpolation path.

1. **Core definitions, Hermitian projection, `G^2` Ward bounds, Leibniz & Young inequalities**:
   `hermPart`, `normTrace`, `entryResidual`, `avgResidual`,
   `sum_norm_sq_resolvent_mul_resolvent_row_le`, `sum_norm_sq_resolvent_mul_resolvent_col_le`,
   `iteratedDeriv_star`, `iteratedDeriv_finset_prod`, `pow_sub_mul_pow_le`.
2. **Master Stein--Cumulant expansion**:
   `IsInterpolatedWigner`, `cumulantRemConst`, coordinate cumulant scaling bounds, and master
   off-diagonal / diagonal expansions for arbitrary linear combinations `α • A + β • G` multiplying
   `f (M(θ))`, specialized both to `M(θ)` (`α = cos θ, β = sin θ`) and to `∂_θ M(θ)`
   (`α = -sin θ, β = cos θ`, where the off-diagonal Gaussian/variance terms cancel identically).
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexICE (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Core Definitions, Hermitian Projection, Ward Bounds, and Leibniz Formula -/
section CoreDefs

variable {N : ℕ}

/-- Hermitian projection `(1 / 2) • (Y + Yᴴ)`, always Hermitian and equal to `Y` on Hermitian
matrices. -/
def hermPart (Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (Y + Yᴴ)

theorem hermPart_def (Y : Matrix (Fin N) (Fin N) ℂ) :
    hermPart Y = ((1 / 2 : ℝ) : ℂ) • (Y + Yᴴ) := by rfl

/-- `hermPart Y` is always Hermitian. -/
theorem isHermitian_hermPart (Y : Matrix (Fin N) (Fin N) ℂ) : (hermPart Y).IsHermitian := by
  rw [hermPart_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]

/-- `hermPart` fixes Hermitian matrices. -/
@[simp]
theorem hermPart_eq_self {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) :
    hermPart Y = Y := by
  rw [hermPart_def, hY.eq]; ext i j; simp; ring

/-- `hermPart` is continuous on `Matrix (Fin N) (Fin N) ℂ`. -/
theorem continuous_hermPart : Continuous (hermPart (N := N)) := by
  have heq : (hermPart (N := N)) = fun Y ↦ ((1 / 2 : ℝ) : ℂ) • (Y + Yᴴ) :=
    funext hermPart_def
  rw [heq]
  have h1 : Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ Yᴴ) := by
    change Continuous (fun (Y : Fin N → Fin N → ℂ) (i j : Fin N) ↦ star (Y j i))
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
  exact (continuous_const (y := ((1 / 2 : ℝ) : ℂ))).smul (continuous_id.add h1)

/-- Normalized resolvent trace `m_N(M, z) = N⁻¹ Tr (M - z • 1)⁻¹`. -/
def normTrace (M : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : ℂ :=
  ((N : ℂ)⁻¹) * (M - z • 1)⁻¹.trace

theorem normTrace_def (M : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    normTrace M z = ((N : ℂ)⁻¹) * (M - z • 1)⁻¹.trace := by rfl

/-- Entrywise self-consistent resolvent residual `R_{ab} = (z + m_N) G_{ab} + δ_{ab}`. -/
def entryResidual (M : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (a b : Fin N) : ℂ :=
  (z + normTrace M z) * (M - z • 1)⁻¹ a b + (1 : Matrix (Fin N) (Fin N) ℂ) a b

theorem entryResidual_def (M : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (a b : Fin N) :
    entryResidual M z a b =
      (z + normTrace M z) * (M - z • 1)⁻¹ a b + (1 : Matrix (Fin N) (Fin N) ℂ) a b := by rfl

/-- Averaged semicircle residual `R̄ = m_N^2 + z m_N + 1`. -/
def avgResidual (M : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : ℂ :=
  normTrace M z * normTrace M z + z * normTrace M z + 1

theorem avgResidual_def (M : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    avgResidual M z = normTrace M z * normTrace M z + z * normTrace M z + 1 := by rfl

@[simp]
theorem avgResidual_eq_semicircleResidual (M : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    avgResidual M z = semicircleResidual 0 1 z (normTrace M z) := by
  simp [avgResidual_def, semicircleResidual_def]

/-- Fundamental identity `R_{ab} = (M G)_{ab} + m_N G_{ab}` for Hermitian `M` and `z.im ≠ 0`. -/
theorem entryResidual_eq_sum {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) (a b : Fin N) :
    entryResidual M z a b =
      (∑ k : Fin N, M a k * (M - z • 1)⁻¹ k b) + normTrace M z * (M - z • 1)⁻¹ a b := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hM.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hinv : (M - z • 1) * (M - z • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hMG : (M * (M - z • 1)⁻¹) a b =
      z * (M - z • 1)⁻¹ a b + (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
    have h1 : M * (M - z • 1)⁻¹ - z • (M - z • 1)⁻¹ = 1 := by
      simpa [Matrix.sub_mul, Matrix.smul_mul] using hinv
    have h2 := congrFun (congrFun h1 a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h2
    linear_combination h2
  rw [entryResidual_def, ← Matrix.mul_apply, hMG]; ring

/-- Average identity `R̄ = N⁻¹ ∑ a, R_{aa}` for `1 ≤ N`. -/
theorem avgResidual_eq_avg_entryResidual {M : Matrix (Fin N) (Fin N) ℂ} (hN : 1 ≤ N) (z : ℂ) :
    avgResidual M z = ((N : ℂ)⁻¹) * ∑ a : Fin N, entryResidual M z a a := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [entryResidual_def, Matrix.one_apply_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [avgResidual_def, normTrace_def]
  have htr : ∑ a : Fin N, (M - z • 1)⁻¹ a a = (M - z • 1)⁻¹.trace := rfl
  rw [htr]; field_simp [hN0]; ring

/-- Expanded sum identity for `avgResidual`. -/
theorem avgResidual_eq_sum {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) (hN : 1 ≤ N)
    {z : ℂ} (hz : z.im ≠ 0) :
    avgResidual M z =
      ((N : ℂ)⁻¹) * (∑ a : Fin N, ∑ k : Fin N, M a k * (M - z • 1)⁻¹ k a) +
        normTrace M z * normTrace M z := by
  rw [avgResidual_eq_avg_entryResidual hN z]
  simp_rw [entryResidual_eq_sum hM hz, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr : ∑ a : Fin N, (M - z • 1)⁻¹ a a = (M - z • 1)⁻¹.trace := rfl
  rw [mul_add, htr, normTrace_def]; ring

/-- Continuity of `Y ↦ (hermPart Y - z • 1)⁻¹` off the real axis. -/
theorem continuous_resolvent_hermPart {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦ (hermPart Y - z • 1)⁻¹) := by
  rw [continuous_iff_continuousAt]; intro X; rw [Metric.continuousAt_iff]; intro ε hε
  have hcont := continuous_hermPart (N := N).continuousAt (x := X)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (|z.im| ^ 2 * ε)
    (mul_pos (sq_pos_of_ne_zero (abs_ne_zero.mpr hz)) hε)
  refine ⟨δ, hδ, fun {Y} hY ↦ ?_⟩
  have hXY := hball hY; rw [dist_eq_norm] at hXY ⊢
  have hstab := (isHermitian_hermPart Y).norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_matrix
    (isHermitian_hermPart X) hz
  have hipos : 0 < |z.im|⁻¹ * |z.im|⁻¹ :=
    mul_pos (inv_pos.mpr (abs_pos.mpr hz)) (inv_pos.mpr (abs_pos.mpr hz))
  calc ‖(hermPart Y - z • 1)⁻¹ - (hermPart X - z • 1)⁻¹‖
      ≤ |z.im|⁻¹ * ‖hermPart X - hermPart Y‖ * |z.im|⁻¹ := by simpa using hstab
    _ = (|z.im|⁻¹ * |z.im|⁻¹) * ‖hermPart Y - hermPart X‖ := by
        rw [norm_sub_rev (hermPart X)]; ring
    _ < (|z.im|⁻¹ * |z.im|⁻¹) * (|z.im| ^ 2 * ε) := mul_lt_mul_of_pos_left hXY hipos
    _ = ε := by have hne : |z.im| ≠ 0 := abs_ne_zero.mpr hz; field_simp [hne]

/-- **Row Ward bound for `G * G`**: `∑ k, ‖(G * G) a k‖ ^ 2 ≤ (G a a).im / z.im ^ 3`. -/
theorem sum_norm_sq_resolvent_mul_resolvent_row_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (a : n) :
    ∑ k, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ^ 2 ≤ ((A - z • 1)⁻¹ a a).im / z.im ^ 3 := by
  let d : n → ℂ := fun j ↦ ((hA.eigenvalues j : ℂ) - z)⁻¹
  let G := (A - z • 1)⁻¹
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hG_diag : G = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal d) :=
    hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      (hA.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne'))
  have hG2_diag : G * G =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal fun j ↦ d j ^ 2) := by
    rw [hG_diag, ← map_mul, Matrix.diagonal_mul_diagonal]; congr 1; ext j; simp [sq]
  have hstar_eq (f : n → ℂ) :
      (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal f))ᴴ =
        Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal fun j ↦ star (f j)) := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]; rfl
  have hdiag_apply (f : n → ℂ) :
      ((Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal f)) *
        (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal f))ᴴ) a a =
        ∑ j, ((‖U a j‖ ^ 2 * ‖f j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hstar_eq, ← map_mul, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show U a j * (f j * star (f j)) * star (U a j) =
        (U a j * star (U a j)) * (f j * star (f j)) by ring,
      Complex.star_def, Complex.mul_conj', Complex.mul_conj', Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_pow]
  have hrow_eq (X : Matrix n n ℂ) : ((∑ k, ‖X a k‖ ^ 2 : ℝ) : ℂ) = (X * Xᴴ) a a := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have h1 : ∑ k, ‖(G * G) a k‖ ^ 2 = ∑ j, ‖U a j‖ ^ 2 * ‖d j‖ ^ 4 :=
    Complex.ofReal_injective (by
      rw [hrow_eq (G * G), hG2_diag, hdiag_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_pow, ← pow_mul])
  have h2 : ∑ k, ‖G a k‖ ^ 2 = ∑ j, ‖U a j‖ ^ 2 * ‖d j‖ ^ 2 :=
    Complex.ofReal_injective (by rw [hrow_eq G, hG_diag, hdiag_apply, Complex.ofReal_sum])
  have hd_le (j : n) : ‖d j‖ ≤ z.im⁻¹ := by
    rw [norm_inv]
    have him := Complex.abs_im_le_norm ((hA.eigenvalues j : ℂ) - z)
    exact inv_anti₀ hz (by simpa [abs_of_pos hz] using him)
  have hle : ∑ j, ‖U a j‖ ^ 2 * ‖d j‖ ^ 4 ≤ (z.im⁻¹) ^ 2 * ∑ j, ‖U a j‖ ^ 2 * ‖d j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdj2 : ‖d j‖ ^ 2 ≤ (z.im⁻¹) ^ 2 := by have := hd_le j; gcongr
    calc ‖U a j‖ ^ 2 * ‖d j‖ ^ 4
        = (‖U a j‖ ^ 2 * ‖d j‖ ^ 2) * ‖d j‖ ^ 2 := by ring
      _ ≤ (‖U a j‖ ^ 2 * ‖d j‖ ^ 2) * (z.im⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hdj2 (by positivity)
      _ = (z.im⁻¹) ^ 2 * (‖U a j‖ ^ 2 * ‖d j‖ ^ 2) := by ring
  calc ∑ k, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ^ 2
      = ∑ j, ‖U a j‖ ^ 2 * ‖d j‖ ^ 4 := h1
    _ ≤ (z.im⁻¹) ^ 2 * ∑ j, ‖U a j‖ ^ 2 * ‖d j‖ ^ 2 := hle
    _ = (z.im⁻¹) ^ 2 * (((A - z • 1)⁻¹ a a).im / z.im) := by
        rw [← h2, sum_norm_sq_resolvent_apply_eq hA hz a]
    _ = ((A - z • 1)⁻¹ a a).im / z.im ^ 3 := by field_simp [hz.ne']

/-- **Column Ward bound for `G * G`**: `∑ k, ‖(G * G) k a‖ ^ 2 ≤ (G a a).im / z.im ^ 3`. -/
theorem sum_norm_sq_resolvent_mul_resolvent_col_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (a : n) :
    ∑ k, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ ^ 2 ≤ ((A - z • 1)⁻¹ a a).im / z.im ^ 3 := by
  let G := (A - z • 1)⁻¹
  have hnorm : G * G * (G * G)ᴴ = (G * G)ᴴ * (G * G) := by
    have hG_diag : G = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ ((hA.eigenvalues j : ℂ) - z)⁻¹) :=
      hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
        (hA.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne'))
    have hG2 : G * G = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ ((hA.eigenvalues j : ℂ) - z)⁻¹ ^ 2) := by
      rw [hG_diag, ← map_mul, Matrix.diagonal_mul_diagonal]; congr 1; ext j; simp [sq]
    have hG2H : (G * G)ᴴ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ star (((hA.eigenvalues j : ℂ) - z)⁻¹ ^ 2)) := by
      rw [hG2, ← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose]; rfl
    rw [hG2H, hG2, ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2; funext j; exact mul_comm _ _
  have hcol_eq : ∑ k, ‖(G * G) k a‖ ^ 2 = ∑ k, ‖(G * G) a k‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hL : ((∑ k, ‖(G * G) k a‖ ^ 2 : ℝ) : ℂ) = ((G * G)ᴴ * (G * G)) a a := by
      rw [Matrix.mul_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hR : ((∑ k, ‖(G * G) a k‖ ^ 2 : ℝ) : ℂ) = ((G * G) * (G * G)ᴴ) a a := by
      rw [Matrix.mul_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hL, hR, hnorm]
  rw [hcol_eq]
  exact sum_norm_sq_resolvent_mul_resolvent_row_le hA hz a

/-- `iteratedDeriv` commutes with complex conjugation `star`. -/
theorem iteratedDeriv_star {f : ℝ → ℂ} {k : ℕ} {t : ℝ} (hf : ContDiff ℝ (k : ℕ∞) f) :
    iteratedDeriv k (fun s ↦ star (f s)) t = star (iteratedDeriv k f t) := by
  let cj : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  have hc := cj.iteratedDeriv_comp_left (hf.contDiffAt (x := t)) (i := k) le_rfl
  simpa [cj, Function.comp_def, Complex.star_def] using hc

/-- **Multinomial Leibniz formula** for `iteratedDeriv` of a finite product of `C^ℓ` functions. -/
theorem iteratedDeriv_finset_prod {m : ℕ} {h : Fin m → ℝ → ℂ} :
    ∀ ℓ : ℕ, (∀ i, ContDiff ℝ (ℓ : ℕ∞) (h i)) → ∀ t : ℝ,
      iteratedDeriv ℓ (fun s ↦ ∏ i : Fin m, h i s) t =
        ∑ σ : Fin ℓ → Fin m,
          ∏ i : Fin m, iteratedDeriv (Finset.univ.filter fun j ↦ σ j = i).card (h i) t
  | 0, _, t => by
    rw [iteratedDeriv_zero]
    have huniv : (Finset.univ : Finset (Fin 0 → Fin m)) = {Fin.elim0} := by
      ext σ; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [iteratedDeriv_zero]
  | ℓ + 1, hh, t => by
    have hhℓ : ∀ i, ContDiff ℝ (ℓ : ℕ∞) (h i) := fun i ↦
      (hh i).of_le (by exact_mod_cast Nat.le_succ ℓ)
    have hfun : iteratedDeriv ℓ (fun s ↦ ∏ i : Fin m, h i s) =
        fun s ↦ ∑ σ : Fin ℓ → Fin m,
          ∏ i : Fin m, iteratedDeriv (Finset.univ.filter fun j ↦ σ j = i).card (h i) s :=
      funext fun s ↦ iteratedDeriv_finset_prod ℓ hhℓ s
    rw [iteratedDeriv_succ, hfun]
    have hdiff_factor (σ : Fin ℓ → Fin m) (i : Fin m) :
        DifferentiableAt ℝ
          (iteratedDeriv (Finset.univ.filter fun j ↦ σ j = i).card (h i)) t := by
      have hcard : (Finset.univ.filter fun j ↦ σ j = i).card ≤ ℓ :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ)
      have hcd : ContDiff ℝ ((Finset.univ.filter fun j ↦ σ j = i).card + 1 : ℕ∞) (h i) :=
        (hh i).of_le (by exact_mod_cast Nat.add_le_add_right hcard 1)
      exact (hcd.differentiable_iteratedDeriv _
        (by exact_mod_cast Nat.lt_succ_self _)).differentiableAt
    rw [deriv_fun_sum fun σ _ ↦ DifferentiableAt.fun_finsetProd fun i _ ↦ hdiff_factor σ i]
    have hstep (σ : Fin ℓ → Fin m) :
        deriv (fun s ↦ ∏ i : Fin m,
          iteratedDeriv (Finset.univ.filter fun j ↦ σ j = i).card (h i) s) t =
        ∑ k : Fin m, ∏ i : Fin m,
          iteratedDeriv
            (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ Fin.cons (α := fun _ ↦ Fin m) k σ j = i).card
            (h i) t := by
      rw [deriv_fun_finsetProd fun i _ ↦ hdiff_factor σ i]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k),
        ← iteratedDeriv_succ]
      have hcard_eq (i : Fin m) :
          (Finset.univ.filter fun j : Fin (ℓ + 1) ↦
              Fin.cons (α := fun _ ↦ Fin m) k σ j = i).card =
            (Finset.univ.filter fun j : Fin ℓ ↦ σ j = i).card + (if k = i then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter, add_comm]
        simp [Fin.cons_zero, Fin.cons_succ]
      rw [hcard_eq k]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : k ≠ i := (Finset.ne_of_mem_erase hi).symm
      simp [hcard_eq i, hne]
    simp_rw [hstep]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (p : (Fin ℓ → Fin m) × Fin m) _ ↦
        Fin.cons (α := fun _ ↦ Fin m) p.2 p.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (funext fun j ↦ by
        simpa [Fin.cons_succ] using congrFun h j.succ)
        (by simpa [Fin.cons_zero] using congrFun h 0))
      (fun τ _ ↦ ⟨(Fin.tail τ, τ 0), Finset.mem_univ _, Fin.cons_self_tail (α := fun _ ↦ Fin m) τ⟩)
      (fun _ _ ↦ rfl)

/-- **Elementary pointwise Young inequality**: for `0 ≤ u, a`, `1 ≤ k ≤ m`, and `0 < δ ≤ 1`,
`u ^ (m - k) * a ^ k ≤ δ * u ^ m + (δ⁻¹ * a) ^ m`. -/
theorem pow_sub_mul_pow_le {u a δ : ℝ} {k m : ℕ} (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    u ^ (m - k) * a ^ k ≤ δ * u ^ m + (δ⁻¹ * a) ^ m := by
  by_cases h : u ≤ δ⁻¹ * a
  · have ha_le : a ≤ δ⁻¹ * a := le_mul_of_one_le_left ha ((one_le_inv₀ hδ0).mpr hδ1)
    have h1 : u ^ (m - k) * a ^ k ≤ (δ⁻¹ * a) ^ (m - k) * (δ⁻¹ * a) ^ k :=
      mul_le_mul (pow_le_pow_left₀ hu h _) (pow_le_pow_left₀ ha ha_le _)
        (pow_nonneg ha _) (pow_nonneg (mul_nonneg (inv_nonneg.mpr hδ0.le) ha) _)
    rw [← pow_add, Nat.sub_add_cancel hkm] at h1
    linarith [mul_nonneg hδ0.le (pow_nonneg hu m)]
  · push Not at h
    have ha_le : a ≤ δ * u := by
      have := mul_le_mul_of_nonneg_left h.le hδ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul] at this
    have h1 : u ^ (m - k) * a ^ k ≤ u ^ (m - k) * (δ * u) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha_le k) (pow_nonneg hu _)
    have h2 : u ^ (m - k) * (δ * u) ^ k = δ ^ k * u ^ m := by
      rw [mul_pow, ← mul_assoc, mul_comm (u ^ (m - k)), mul_assoc, ← pow_add,
        Nat.sub_add_cancel hkm]
    have hδk : δ ^ k ≤ δ := by
      have : δ ^ k = δ ^ (k - 1) * δ := by rw [← pow_succ, Nat.sub_add_cancel hk1]
      rw [this]
      exact mul_le_of_le_one_left hδ0.le (pow_le_one₀ hδ0.le hδ1)
    have h3 : δ ^ k * u ^ m ≤ δ * u ^ m := mul_le_mul_of_nonneg_right hδk (pow_nonneg hu m)
    linarith [h1, h2, h3, pow_nonneg (mul_nonneg (inv_nonneg.mpr hδ0.le) ha) m]

end CoreDefs

/-! ### Section 2: Interpolated Wigner--GUE Data and Master Stein--Cumulant Expansion -/
section MasterExpansion

/-- Abstract probabilistic specification of an interpolated complex Hermitian Wigner--GUE pair
`(A, G)` with `M(θ) = cos θ • A + sin θ • G`, entry bound `R` on `A`, diagonal variance bound
`c₂ / N`, and uniform `√N`-scaled coordinate moment bounds `μ`. -/
structure IsInterpolatedWigner {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (A G : Ω → Matrix (Fin N) (Fin N) ℂ) (θ c₂ R : ℝ) (μ : ℕ → ℝ) : Prop where
  hA_herm : ∀ ω, (A ω).IsHermitian
  hG_herm : ∀ ω, (G ω).IsHermitian
  hA_meas : ∀ i j, Measurable fun ω ↦ A ω i j
  hG_meas : ∀ i j, Measurable fun ω ↦ G ω i j
  hR_nonneg : 0 ≤ R
  hc₂_nonneg : 0 ≤ c₂
  hμ_nonneg : ∀ r, 0 ≤ μ r
  hA_re_indep : ∀ a k,
    IndepFun (fun ω ↦ (A ω a k).re)
      (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) -
        (Real.cos θ * (A ω a k).re) • Matrix.symmElementary a k) P
  hA_im_indep : ∀ a k, a ≠ k →
    IndepFun (fun ω ↦ (A ω a k).im)
      (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) -
        (Real.cos θ * (A ω a k).im) • Matrix.skewHermitianElementary a k) P
  hG_re_indep : ∀ a k,
    IndepFun (fun ω ↦ (G ω a k).re)
      (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) -
        (Real.sin θ * (G ω a k).re) • Matrix.symmElementary a k) P
  hG_im_indep : ∀ a k, a ≠ k →
    IndepFun (fun ω ↦ (G ω a k).im)
      (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) -
        (Real.sin θ * (G ω a k).im) • Matrix.skewHermitianElementary a k) P
  hA_re_mean : ∀ a k, ∫ ω, (A ω a k).re ∂P = 0
  hA_im_mean : ∀ a k, ∫ ω, (A ω a k).im ∂P = 0
  hA_re_var_off : ∀ a k, a ≠ k → ∫ ω, ((A ω a k).re) ^ 2 ∂P = (2 * (N : ℝ))⁻¹
  hA_im_var_off : ∀ a k, a ≠ k → ∫ ω, ((A ω a k).im) ^ 2 ∂P = (2 * (N : ℝ))⁻¹
  hA_re_var_diag : ∀ a, ∫ ω, ((A ω a a).re) ^ 2 ∂P ≤ c₂ / (N : ℝ)
  hA_re_bound : ∀ ω a k, |(A ω a k).re| ≤ R
  hA_im_bound : ∀ ω a k, |(A ω a k).im| ≤ R
  hA_re_mom : ∀ r a k, ∫ ω, |Real.sqrt N * (A ω a k).re| ^ r ∂P ≤ μ r
  hA_im_mom : ∀ r a k, ∫ ω, |Real.sqrt N * (A ω a k).im| ^ r ∂P ≤ μ r
  hG_re_law_diag : ∀ a,
    P.map (fun ω ↦ (G ω a a).re) = gaussianReal 0 ⟨(N : ℝ)⁻¹, by positivity⟩
  hG_re_law_off : ∀ a k, a ≠ k →
    P.map (fun ω ↦ (G ω a k).re) = gaussianReal 0 ⟨(2 * (N : ℝ))⁻¹, by positivity⟩
  hG_im_law_off : ∀ a k, a ≠ k →
    P.map (fun ω ↦ (G ω a k).im) = gaussianReal 0 ⟨(2 * (N : ℝ))⁻¹, by positivity⟩

/-- Dimension-free cumulant remainder prefactor determined solely by `L` and `μ`. -/
def cumulantRemConst (L : ℕ) (μ : ℕ → ℝ) : ℝ :=
  μ (L + 1) / (L.factorial : ℝ) +
    ∑ ℓ ∈ Finset.Ico 1 L,
      momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) *
        (μ (L - ℓ) / ((L - ℓ).factorial : ℝ))

theorem cumulantRemConst_def (L : ℕ) (μ : ℕ → ℝ) :
    cumulantRemConst L μ =
      μ (L + 1) / (L.factorial : ℝ) +
        ∑ ℓ ∈ Finset.Ico 1 L,
          momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) *
            (μ (L - ℓ) / ((L - ℓ).factorial : ℝ)) := by rfl

theorem cumulantRemConst_nonneg (L : ℕ) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) :
    0 ≤ cumulantRemConst L μ := by
  rw [cumulantRemConst_def]
  refine add_nonneg (div_nonneg (hμ _) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ℓ hℓ ↦ ?_)
  have hℓL : ℓ + 1 ≤ L := by have := (Finset.mem_Ico.mp hℓ).2; omega
  have hK := momentCumulantBound_nonneg (L := L) (fun r _ ↦ hμ r) hℓL
  exact mul_nonneg (div_nonneg hK (Nat.cast_nonneg _)) (div_nonneg (hμ _) (Nat.cast_nonneg _))

/-- Scaling bound on `momentCumulant` for a `√N`-scaled coordinate with moment bounds `μ`. -/
theorem abs_momentCumulant_coord_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {X : Ω → ℝ} {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hmom : ∀ r, ∫ ω, |Real.sqrt N * X ω| ^ r ∂P ≤ μ r) (m : ℕ) :
    |momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) m| ≤
      momentCumulantBound μ m * (Real.sqrt N)⁻¹ ^ m := by
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  refine abs_momentCumulant_le (L := m) (inv_nonneg.mpr hNpos.le) (fun r _ ↦ hμ r)
    (fun r _ ↦ ?_) le_rfl
  have h1 : |∫ ω, X ω ^ r ∂P| ≤ ∫ ω, |X ω| ^ r ∂P := by
    simpa only [Real.norm_eq_abs, abs_pow] using norm_integral_le_integral_norm (fun ω ↦ X ω ^ r)
  have h2 : ∫ ω, |X ω| ^ r ∂P = (Real.sqrt N)⁻¹ ^ r * ∫ ω, |Real.sqrt N * X ω| ^ r ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_pos hNpos, mul_pow, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
  calc |∫ ω, X ω ^ r ∂P| ≤ ∫ ω, |X ω| ^ r ∂P := h1
    _ = (Real.sqrt N)⁻¹ ^ r * ∫ ω, |Real.sqrt N * X ω| ^ r ∂P := h2
    _ ≤ (Real.sqrt N)⁻¹ ^ r * μ r :=
        mul_le_mul_of_nonneg_left (hmom r) (pow_nonneg (inv_nonneg.mpr hNpos.le) r)
    _ = μ r * (Real.sqrt N)⁻¹ ^ r := mul_comm _ _

/-- Scaling bound on `cumulantRemainderCoeff L` for a `√N`-scaled coordinate. -/
theorem cumulantRemainderCoeff_coord_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {X : Ω → ℝ} {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hmom : ∀ r, ∫ ω, |Real.sqrt N * X ω| ^ r ∂P ≤ μ r) (L : ℕ) :
    cumulantRemainderCoeff L (fun r ↦ ∫ ω, X ω ^ r ∂P) (fun r ↦ ∫ ω, |X ω| ^ r ∂P) ≤
      cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1) := by
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hmabs (r : ℕ) : ∫ ω, |X ω| ^ r ∂P ≤ μ r * (Real.sqrt N)⁻¹ ^ r := by
    have h2 : ∫ ω, |X ω| ^ r ∂P = (Real.sqrt N)⁻¹ ^ r * ∫ ω, |Real.sqrt N * X ω| ^ r ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [abs_mul, abs_of_pos hNpos, mul_pow, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_right (hmom r) (pow_nonneg (inv_nonneg.mpr hNpos.le) r)
  rw [cumulantRemainderCoeff_def, cumulantRemConst_def, add_mul, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hmabs (L + 1)) (Nat.cast_nonneg _)
  · have hℓL : ℓ < L := (Finset.mem_Ico.mp hℓ).2
    have hK := abs_momentCumulant_coord_le hN hμ hmom (ℓ + 1)
    have hK_nn : 0 ≤ momentCumulantBound μ (ℓ + 1) :=
      momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hμ r) le_rfl
    have hma := hmabs (L - ℓ)
    have hpow : (Real.sqrt N)⁻¹ ^ (ℓ + 1) * (Real.sqrt N)⁻¹ ^ (L - ℓ) =
        (Real.sqrt N)⁻¹ ^ (L + 1) := by rw [← pow_add]; congr 1; omega
    calc |momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1)| / (ℓ.factorial : ℝ) *
            ((∫ ω, |X ω| ^ (L - ℓ) ∂P) / ((L - ℓ).factorial : ℝ))
        ≤ (momentCumulantBound μ (ℓ + 1) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) / (ℓ.factorial : ℝ) *
            ((μ (L - ℓ) * (Real.sqrt N)⁻¹ ^ (L - ℓ)) / ((L - ℓ).factorial : ℝ)) := by gcongr
      _ = momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) *
            (μ (L - ℓ) / ((L - ℓ).factorial : ℝ)) *
            ((Real.sqrt N)⁻¹ ^ (ℓ + 1) * (Real.sqrt N)⁻¹ ^ (L - ℓ)) := by ring
      _ = momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) *
            (μ (L - ℓ) / ((L - ℓ).factorial : ℝ)) * (Real.sqrt N)⁻¹ ^ (L + 1) := by rw [hpow]

private lemma iteratedDeriv_comp_smul_shift {N : ℕ}
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {Y B : Matrix (Fin N) (Fin N) ℂ}
    {c x : ℝ} {ℓ : ℕ}
    (hf : ContDiff ℝ (ℓ : ℕ∞) (fun t : ℝ ↦ f (Y + t • B))) :
    iteratedDeriv ℓ (fun s : ℝ ↦ f (Y + (c * s) • B)) x =
      (c ^ ℓ : ℝ) • iteratedDeriv ℓ (fun t : ℝ ↦ f ((Y + (c * x) • B) + t • B)) 0 := by
  have h1 := congrFun (iteratedDeriv_comp_const_smul (n := ℓ) hf c) x
  have hshift : iteratedDeriv ℓ (fun t : ℝ ↦ f (Y + t • B)) (c * x) =
      iteratedDeriv ℓ (fun t : ℝ ↦ f ((Y + (c * x) • B) + t • B)) 0 := by
    have heq : (fun t : ℝ ↦ f ((Y + (c * x) • B) + t • B)) =
        fun t : ℝ ↦ (fun u : ℝ ↦ f (Y + u • B)) (t + c * x) := funext fun t ↦ by
      rw [add_assoc, ← add_smul, add_comm t]
    rw [heq, congrFun (iteratedDeriv_comp_add_const ℓ (fun u : ℝ ↦ f (Y + u • B)) (c * x)) 0,
      zero_add]
  simpa only [hshift] using h1

private lemma norm_integral_coord_cumulant_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → Matrix (Fin N) (Fin N) ℂ} {B : Matrix (Fin N) (Fin N) ℂ}
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_rem : Matrix (Fin N) (Fin N) ℂ → ℝ}
    {α c R : ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hXm : Measurable X) (hYm : Measurable Y) (hXY : IndepFun X Y P)
    (hY_herm : ∀ ω, (Y ω).IsHermitian)
    (hX0 : ∫ ω, X ω ∂P = 0) (hXR : ∀ ω, |X ω| ≤ R)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ f (hermPart y + t • B)))
    (hf_meas : Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      f (hermPart p.2 + (c * p.1) • B)))
    (hf_bdd : ∃ K, ∀ y (t : ℝ), ‖f (hermPart y + t • B)‖ ≤ K)
    (hderiv_meas : ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0))
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K)
    (hM_meas : Measurable M_rem)
    (hM_bdd : ∃ K, ∀ y, |M_rem y| ≤ K)
    (hM : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦ f (hermPart y + (c * s) • B)) t‖ ≤ M_rem y) :
    ‖∫ ω, ((α * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P -
        ((α * c * ∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          (((α * c ^ ℓ * momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P)‖ ≤
      |α| * (∫ ω, M_rem (Y ω) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, X ω ^ r ∂P) (fun r ↦ ∫ ω, |X ω| ^ r ∂P) := by
  let g : ℝ × Matrix (Fin N) (Fin N) ℂ → ℂ := fun p ↦ f (hermPart p.2 + (c * p.1) • B)
  have hg_cd (y : Matrix (Fin N) (Fin N) ℂ) : ContDiff ℝ (L : ℕ) (fun s : ℝ ↦ g (s, y)) := by
    have hmul : ContDiff ℝ (L : ℕ∞) (fun s : ℝ ↦ c * s) :=
      (contDiff_const (c := c)).mul contDiff_id
    exact (hf_cd y).comp hmul
  obtain ⟨Kf, hKf⟩ := hf_bdd
  have hg_int : Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ (p.1 : ℂ) * g p)
      ((P.map X).prod (P.map Y)) := by
    have hX_ae : ∀ᵐ p ∂((P.map X).prod (P.map Y)), |p.1| ≤ R := by
      have h1 : ∀ᵐ x ∂(P.map X), |x| ≤ R :=
        (ae_map_iff hXm.aemeasurable
          (measurableSet_le continuous_abs.measurable measurable_const)).mpr (.of_forall hXR)
      exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    refine (integrable_const (R * Kf)).mono'
      ((Complex.continuous_ofReal.comp continuous_fst).mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [hX_ae] with p hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hp (hKf p.2 (c * p.1)) (norm_nonneg _)
      (le_trans (abs_nonneg _) hp)
  have hderiv_eq (ℓ : ℕ) (hℓ : ℓ ≤ L) (y : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
      iteratedDeriv ℓ (fun s : ℝ ↦ g (s, y)) x =
        (c ^ ℓ : ℝ) • iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + (c * x) • B + t • B)) 0 :=
    iteratedDeriv_comp_smul_shift ((hf_cd y).of_le (by exact_mod_cast hℓ))
  have hderiv_int : ∀ ℓ ∈ Finset.Ico 1 L,
      Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun s : ℝ ↦ g (s, p.2)) p.1) ((P.map X).prod (P.map Y)) := by
    intro ℓ hℓ
    have hℓL : ℓ ≤ L := (Finset.mem_Ico.mp hℓ).2.le
    obtain ⟨Kd, hKd⟩ := hderiv_bdd ℓ hℓ
    have hcont : Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun s : ℝ ↦ g (s, p.2)) p.1) := by
      have heq : (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
          iteratedDeriv ℓ (fun s : ℝ ↦ g (s, p.2)) p.1) =
          fun p ↦ (c ^ ℓ : ℝ) •
            iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0 :=
        funext fun p ↦ hderiv_eq ℓ hℓL p.2 p.1
      rw [heq]; exact (continuous_const (y := (c ^ ℓ : ℝ))).smul (hderiv_meas ℓ hℓ)
    refine (integrable_const (|c| ^ ℓ * Kd)).mono' hcont.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [hderiv_eq ℓ hℓL p.2 p.1, norm_smul, Real.norm_eq_abs, abs_pow]
    have hsh : iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0 =
        iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart p.2 + u • B)) (c * p.1) := by
      have : (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) =
          fun t : ℝ ↦ (fun u : ℝ ↦ f (hermPart p.2 + u • B)) (t + c * p.1) := funext fun t ↦ by
        rw [add_assoc, ← add_smul, add_comm t]
      rw [this,
        congrFun (iteratedDeriv_comp_add_const ℓ (fun u : ℝ ↦ f (hermPart p.2 + u • B))
          (c * p.1)) 0, zero_add]
    rw [hsh]; exact mul_le_mul_of_nonneg_left (hKd p.2 (c * p.1)) (pow_nonneg (abs_nonneg c) ℓ)
  have hM_int : Integrable M_rem (P.map Y) := by
    obtain ⟨KM, hKM⟩ := hM_bdd
    exact (integrable_const KM).mono' hM_meas.aestronglyMeasurable
      (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hKM y)
  have hmain := norm_integral_indep_mul_sub_cumulant_sum_le hXm hYm hXY hX0 (.of_forall hXR)
    hg_cd hg_int hderiv_int hM_int hM
  have hsplit : Finset.Ico 1 L = insert 1 (Finset.Ico 2 L) := by
    ext ℓ; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hκ2 : momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) 2 = ∫ ω, X ω ^ 2 ∂P := by
    rw [momentCumulant_add_two]; simp
  have hlhs_eq :
      ∫ ω, ((α * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P -
          ((α * c * ∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) *
            ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P -
          ∑ ℓ ∈ Finset.Ico 2 L,
            (((α * c ^ ℓ * momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P) =
        (α : ℂ) * (∫ ω, (X ω : ℂ) * g (X ω, Y ω) ∂P - ∑ ℓ ∈ Finset.Ico 1 L,
          ((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun s : ℝ ↦ g (s, Y ω)) (X ω) ∂P) := by
    rw [hsplit, Finset.sum_insert (by simp), mul_sub, mul_add, ← sub_sub]
    have hA1 : (α : ℂ) * ∫ ω, (X ω : ℂ) * g (X ω, Y ω) ∂P =
        ∫ ω, ((α * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [g, hermPart_eq_self (hY_herm ω), Complex.ofReal_mul, mul_assoc]
    have hA2 : (α : ℂ) * (((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (1 + 1) /
            ((1 : ℕ).factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv 1 (fun s : ℝ ↦ g (s, Y ω)) (X ω) ∂P) =
        ((α * c * ∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P := by
      rw [show (1 : ℕ) + 1 = 2 from rfl, hκ2, Nat.factorial_one, Nat.cast_one, div_one]
      have h1d : (fun ω ↦ iteratedDeriv 1 (fun s : ℝ ↦ g (s, Y ω)) (X ω)) =
          fun ω ↦ (c : ℂ) * deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 :=
        funext fun ω ↦ by
          rw [hderiv_eq 1 (by omega) (Y ω) (X ω), hermPart_eq_self (hY_herm ω), pow_one,
            iteratedDeriv_one, Complex.real_smul]
      rw [h1d, integral_const_mul]; push_cast; ring
    have hA3 : (α : ℂ) * ∑ ℓ ∈ Finset.Ico 2 L,
          ((momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun s : ℝ ↦ g (s, Y ω)) (X ω) ∂P =
        ∑ ℓ ∈ Finset.Ico 2 L,
          (((α * c ^ ℓ * momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓL : ℓ ≤ L := (Finset.mem_Ico.mp hℓ).2.le
      have hld : (fun ω ↦ iteratedDeriv ℓ (fun s : ℝ ↦ g (s, Y ω)) (X ω)) =
          fun ω ↦ ((c ^ ℓ : ℝ) : ℂ) *
            iteratedDeriv ℓ (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 :=
        funext fun ω ↦ by
          rw [hderiv_eq ℓ hℓL (Y ω) (X ω), hermPart_eq_self (hY_herm ω), Complex.real_smul]
      rw [hld, integral_const_mul]; push_cast; ring
    rw [hA1, hA2, hA3]
  rw [hlhs_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (abs_nonneg α)

private lemma integral_coord_gaussian_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → Matrix (Fin N) (Fin N) ℂ} {B : Matrix (Fin N) (Fin N) ℂ}
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {β c : ℝ} {v : ℝ≥0}
    (hXm : Measurable X) (hYm : Measurable Y) (hXY : IndepFun X Y P)
    (hY_herm : ∀ ω, (Y ω).IsHermitian)
    (hXlaw : P.map X = gaussianReal 0 v)
    (hf_cd : ∀ y, ContDiff ℝ (1 : ℕ∞) (fun t : ℝ ↦ f (hermPart y + t • B)))
    (hf_meas : Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      f (hermPart p.2 + (c * p.1) • B)))
    (hf_bdd : ∃ K, ∀ y (t : ℝ), ‖f (hermPart y + t • B)‖ ≤ K)
    (hdf_meas : Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      deriv (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0))
    (hdf_bdd : ∃ K, ∀ y (t : ℝ), ‖deriv (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K) :
    ∫ ω, ((β * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P =
      ((β * c * (v : ℝ) : ℝ) : ℂ) *
        ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P := by
  let g : ℝ × Matrix (Fin N) (Fin N) ℂ → ℂ := fun p ↦ f (hermPart p.2 + (c * p.1) • B)
  have hg_diff (y : Matrix (Fin N) (Fin N) ℂ) : Differentiable ℝ (fun s : ℝ ↦ g (s, y)) :=
    ((hf_cd y).comp ((contDiff_const (c := c)).mul contDiff_id)).differentiable one_ne_zero
  obtain ⟨Kf, hKf⟩ := hf_bdd
  obtain ⟨Kd, hKd⟩ := hdf_bdd
  have h1g : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 v) := by
    have hmem : MemLp id 1 (gaussianReal 0 v) :=
      memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp)
    simpa only [id_eq, Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hmem).norm
  have hg_int : Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ (p.1 : ℂ) * g p)
      ((gaussianReal 0 v).prod (P.map Y)) := by
    refine ((h1g.comp_fst (P.map Y)).const_mul Kf).mono'
      ((Complex.continuous_ofReal.comp continuous_fst).mul hf_meas).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Kf]
    exact mul_le_mul_of_nonneg_left (hKf p.2 (c * p.1)) (abs_nonneg p.1)
  have hderiv_eq (y : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
      deriv (fun s : ℝ ↦ g (s, y)) x =
        (c : ℂ) * deriv (fun t : ℝ ↦ f (hermPart y + (c * x) • B + t • B)) 0 := by
    have h1 := iteratedDeriv_comp_smul_shift (ℓ := 1) (c := c) (x := x) (hf_cd y)
    simpa only [iteratedDeriv_one, pow_one, Complex.real_smul] using h1
  have hdg_int : Integrable (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      deriv (fun s : ℝ ↦ g (s, p.2)) p.1) ((gaussianReal 0 v).prod (P.map Y)) := by
    have hcont : Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
        deriv (fun s : ℝ ↦ g (s, p.2)) p.1) := by
      have : (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ deriv (fun s : ℝ ↦ g (s, p.2)) p.1) =
          fun p ↦ (c : ℂ) * deriv (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0 :=
        funext fun p ↦ hderiv_eq p.2 p.1
      rw [this]; exact continuous_const.mul hdf_meas
    refine (integrable_const (|c| * Kd)).mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [hderiv_eq p.2 p.1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsh : deriv (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0 =
        deriv (fun u : ℝ ↦ f (hermPart p.2 + u • B)) (c * p.1) := by
      have h1 := congrFun (iteratedDeriv_comp_add_const 1
        (fun u : ℝ ↦ f (hermPart p.2 + u • B)) (c * p.1)) 0
      simp only [iteratedDeriv_one, zero_add] at h1
      rw [← h1]; congr 1; funext t; rw [add_assoc, ← add_smul, add_comm t]
    rw [hsh]; exact mul_le_mul_of_nonneg_left (hKd p.2 (c * p.1)) (abs_nonneg c)
  have hstein := integral_indep_mul_eq_var_mul_integral_deriv_gaussian v hXm hYm hXY hXlaw
    hg_diff hg_int hdg_int
  have hL : ∫ ω, ((β * X ω : ℝ) : ℂ) * f (Y ω + (c * X ω) • B) ∂P =
      (β : ℂ) * ∫ ω, (X ω : ℂ) * g (X ω, Y ω) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [g, hermPart_eq_self (hY_herm ω), Complex.ofReal_mul, mul_assoc]
  have hR : ∫ ω, deriv (fun s : ℝ ↦ g (s, Y ω)) (X ω) ∂P =
      (c : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (Y ω + (c * X ω) • B + t • B)) 0 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hderiv_eq (Y ω) (X ω), hermPart_eq_self (hY_herm ω)]
  rw [hL, hstein, hR]; push_cast; ring

private lemma continuous_f_shift {N : ℕ} {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (hf_cont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart y))) (c : ℝ) :
    Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart p.2 + (c * p.1) • B)) := by
  have heq : (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart p.2 + (c * p.1) • B)) =
      fun p ↦ f (hermPart (hermPart p.2 + (c * p.1) • B)) := funext fun p ↦ by
    rw [hermPart_eq_self ((isHermitian_hermPart p.2).add (hB.smul (by simp [IsSelfAdjoint])))]
  rw [heq]
  exact hf_cont.comp ((continuous_hermPart.comp continuous_snd).add
    ((continuous_const.mul continuous_fst).smul continuous_const))

private lemma bdd_f_shift {N : ℕ} {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K) :
    ∃ K, ∀ y (t : ℝ), ‖f (hermPart y + t • B)‖ ≤ K := by
  obtain ⟨K, hK⟩ := hf_bdd
  refine ⟨K, fun y t ↦ ?_⟩
  have hh : (hermPart y + t • B).IsHermitian :=
    (isHermitian_hermPart y).add (hB.smul (k := t) (by simp [IsSelfAdjoint]))
  simpa only [hermPart_eq_self hh] using hK (hermPart y + t • B)

private lemma continuous_deriv_shift {N : ℕ} {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) {ℓ : ℕ}
    (hcont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0)) (c : ℝ) :
    Continuous (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0) := by
  have heq : (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart p.2 + (c * p.1) • B + t • B)) 0) =
      fun p ↦ iteratedDeriv ℓ (fun t : ℝ ↦
        f (hermPart (hermPart p.2 + (c * p.1) • B) + t • B)) 0 := funext fun p ↦ by
    rw [hermPart_eq_self ((isHermitian_hermPart p.2).add (hB.smul (by simp [IsSelfAdjoint])))]
  rw [heq]
  exact hcont.comp ((continuous_hermPart.comp continuous_snd).add
    ((continuous_const.mul continuous_fst).smul continuous_const))

private lemma integrable_gaussian_mul_f {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {X : Ω → ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {v : ℝ≥0} {Kf : ℝ}
    (hX : Measurable X) (hXlaw : P.map X = gaussianReal 0 v)
    (hfM_meas : Measurable (fun ω ↦ f (M ω))) (hfM_bdd : ∀ ω, ‖f (M ω)‖ ≤ Kf) (c : ℝ) :
    Integrable (fun ω ↦ ((c * X ω : ℝ) : ℂ) * f (M ω)) P := by
  have h1g : Integrable (fun x : ℝ ↦ |x|) (P.map X) := by
    rw [hXlaw]
    have hmem : MemLp id 1 (gaussianReal 0 v) :=
      memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp)
    simpa only [id_eq, Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hmem).norm
  have h1X : Integrable (fun ω ↦ |X ω|) P := by
    rwa [integrable_map_measure continuous_abs.aestronglyMeasurable hX.aemeasurable] at h1g
  exact (h1X.const_mul (|c| * Kf)).mono'
    ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hX)).mul
      hfM_meas).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |c| * |X ω| * ‖f (M ω)‖ ≤ |c| * |X ω| * Kf :=
            mul_le_mul_of_nonneg_left (hfM_bdd ω) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |c| * Kf * |X ω| := by ring)

private lemma measurable_f_comp_herm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {M : Ω → Matrix (Fin N) (Fin N) ℂ} {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (hM_herm : ∀ ω, (M ω).IsHermitian) (hM_meas : Measurable M)
    (hf_cont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart y))) :
    Measurable (fun ω ↦ f (M ω)) := by
  have : (fun ω ↦ f (M ω)) = fun ω ↦ f (hermPart (M ω)) := funext fun ω ↦ by
    rw [hermPart_eq_self (hM_herm ω)]
  rw [this]; exact hf_cont.measurable.comp hM_meas

private lemma integrable_bounded_mul_f {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {R Kf : ℝ} (hR : 0 ≤ R) (hX : Measurable X)
    (hXb : ∀ ω, |X ω| ≤ R) (hfM_meas : Measurable (fun ω ↦ f (M ω)))
    (hfM_bdd : ∀ ω, ‖f (M ω)‖ ≤ Kf) (c : ℝ) :
    Integrable (fun ω ↦ ((c * X ω : ℝ) : ℂ) * f (M ω)) P :=
  (integrable_const (|c| * R * Kf)).mono'
    ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hX)).mul
      hfM_meas).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hXb ω) (abs_nonneg c)) (hfM_bdd ω)
        (norm_nonneg _) (mul_nonneg (abs_nonneg c) hR))

/-- **General off-diagonal Stein--Cumulant expansion** for `(α • A + β • G) a k * f (M(θ))`
(`a ≠ k`). Specializing `(α, β) = (cos θ, sin θ)` gives the local-law expansion, while
`(α, β) = (-sin θ, cos θ)` gives the Green-comparison derivative where the `ℓ = 1` variance terms
cancel identically. -/
theorem norm_integral_lincomb_mul_offDiag_sub_expansion_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (α β : ℝ) {a k : Fin N} (hak : a ≠ k)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {M_S M_A : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ y, ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ f (hermPart y + t • B)))
    (hf_cont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart y)))
    (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0))
    (hderiv_bdd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ y (t : ℝ), ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMA_meas : Measurable M_A)
    (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K) (hMA_bdd : ∃ K, ∀ y, |M_A y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦
        f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a k)) t‖ ≤ M_S y)
    (hMA : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦
        f (hermPart y + (Real.cos θ * s) • Matrix.skewHermitianElementary a k)) t‖ ≤ M_A y) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let S := Matrix.symmElementary a k
    let Sk := Matrix.skewHermitianElementary a k
    let c1 : ℝ := (α * Real.cos θ + β * Real.sin θ) * (2 * (N : ℝ))⁻¹
    ‖∫ ω, (α • A ω + β • G ω) a k * f (M ω) ∂P -
        (c1 : ℂ) *
          ∫ ω, (deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 +
            Complex.I * deriv (fun t : ℝ ↦ f (M ω + t • Sk)) 0) ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          ((((α * Real.cos θ ^ ℓ *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P +
            Complex.I * (((α * Real.cos θ ^ ℓ *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P)))‖ ≤
      |α| * ((∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) +
      (∫ ω, M_A (M ω - (Real.cos θ * (A ω a k).im) • Sk) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P)) := by
  intro M S Sk c1
  have hS_herm : S.IsHermitian := Matrix.isHermitian_symmElementary a k
  have hSk_herm : Sk.IsHermitian := Matrix.isHermitian_skewHermitianElementary a k
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM_meas : Measurable M := by
    change Measurable (fun ω (i j : Fin N) ↦ (Real.cos θ • A ω + Real.sin θ • G ω) i j)
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have heq : (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) i j) =
        fun ω ↦ Real.cos θ • A ω i j + Real.sin θ • G ω i j := funext fun ω ↦ by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    rw [heq]
    exact ((measurable_const (a := Real.cos θ)).smul (hdata.hA_meas i j)).add
      ((measurable_const (a := Real.sin θ)).smul (hdata.hG_meas i j))
  have hAre_meas : Measurable (fun ω ↦ (A ω a k).re) :=
    Complex.continuous_re.measurable.comp (hdata.hA_meas a k)
  have hAim_meas : Measurable (fun ω ↦ (A ω a k).im) :=
    Complex.continuous_im.measurable.comp (hdata.hA_meas a k)
  have hGre_meas : Measurable (fun ω ↦ (G ω a k).re) :=
    Complex.continuous_re.measurable.comp (hdata.hG_meas a k)
  have hGim_meas : Measurable (fun ω ↦ (G ω a k).im) :=
    Complex.continuous_im.measurable.comp (hdata.hG_meas a k)
  have hY_meas (X : Ω → ℝ) (hX : Measurable X) (c : ℝ) (B : Matrix (Fin N) (Fin N) ℂ) :
      Measurable (fun ω ↦ M ω - (c * X ω) • B) :=
    hM_meas.sub ((measurable_const.mul hX).smul measurable_const)
  have hY_herm (X : Ω → ℝ) (c : ℝ) {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (ω : Ω) :
      (M ω - (c * X ω) • B).IsHermitian :=
    (hM_herm ω).sub (hB.smul (by simp [IsSelfAdjoint]))
  have hcont_p (c : ℝ) {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) :=
    continuous_f_shift hB hf_cont c
  have hbdd_p {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) := bdd_f_shift hB hf_bdd
  have hdcont_p (c : ℝ) {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
      (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 L) :=
    continuous_deriv_shift hB (hderiv_cont B hB ℓ hℓ) c
  have hA1 := norm_integral_coord_cumulant_le (α := α) hL hAre_meas
    (hY_meas _ hAre_meas (Real.cos θ) S) (hdata.hA_re_indep a k)
    (hY_herm _ (Real.cos θ) hS_herm) (hdata.hA_re_mean a k) (fun ω ↦ hdata.hA_re_bound ω a k)
    (hf_cd S hS_herm) (hcont_p (Real.cos θ) hS_herm) (hbdd_p hS_herm)
    (fun ℓ hℓ ↦ hdcont_p (Real.cos θ) hS_herm ℓ hℓ) (hderiv_bdd S hS_herm)
    hMS_meas hMS_bdd hMS
  have hA2 := norm_integral_coord_cumulant_le (α := α) hL hAim_meas
    (hY_meas _ hAim_meas (Real.cos θ) Sk) (hdata.hA_im_indep a k hak)
    (hY_herm _ (Real.cos θ) hSk_herm) (hdata.hA_im_mean a k) (fun ω ↦ hdata.hA_im_bound ω a k)
    (hf_cd Sk hSk_herm) (hcont_p (Real.cos θ) hSk_herm) (hbdd_p hSk_herm)
    (fun ℓ hℓ ↦ hdcont_p (Real.cos θ) hSk_herm ℓ hℓ) (hderiv_bdd Sk hSk_herm)
    hMA_meas hMA_bdd hMA
  have h1mem : 1 ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hG1 := integral_coord_gaussian_eq (β := β) hGre_meas (hY_meas _ hGre_meas (Real.sin θ) S)
    (hdata.hG_re_indep a k) (hY_herm _ (Real.sin θ) hS_herm) (hdata.hG_re_law_off a k hak)
    (fun y ↦ (hf_cd S hS_herm y).of_le (by exact_mod_cast (by omega : 1 ≤ L)))
    (hcont_p (Real.sin θ) hS_herm) (hbdd_p hS_herm)
    (by simpa only [iteratedDeriv_one] using hdcont_p (Real.sin θ) hS_herm 1 h1mem)
    (by simpa only [iteratedDeriv_one] using hderiv_bdd S hS_herm 1 h1mem)
  have hG2 := integral_coord_gaussian_eq (β := β) hGim_meas (hY_meas _ hGim_meas (Real.sin θ) Sk)
    (hdata.hG_im_indep a k hak) (hY_herm _ (Real.sin θ) hSk_herm) (hdata.hG_im_law_off a k hak)
    (fun y ↦ (hf_cd Sk hSk_herm y).of_le (by exact_mod_cast (by omega : 1 ≤ L)))
    (hcont_p (Real.sin θ) hSk_herm) (hbdd_p hSk_herm)
    (by simpa only [iteratedDeriv_one] using hdcont_p (Real.sin θ) hSk_herm 1 h1mem)
    (by simpa only [iteratedDeriv_one] using hderiv_bdd Sk hSk_herm 1 h1mem)
  simp only [sub_add_cancel] at hA1 hA2 hG1 hG2
  rw [hdata.hA_re_var_off a k hak] at hA1
  rw [hdata.hA_im_var_off a k hak] at hA2
  have hM_split (ω : Ω) : (α • A ω + β • G ω) a k * f (M ω) =
      (((α * (A ω a k).re : ℝ) : ℂ) * f (M ω) +
        Complex.I * (((α * (A ω a k).im : ℝ) : ℂ) * f (M ω))) +
      (((β * (G ω a k).re : ℝ) : ℂ) * f (M ω) +
        Complex.I * (((β * (G ω a k).im : ℝ) : ℂ) * f (M ω))) := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.real_smul]
    simp only [Complex.ofReal_mul]
    have h1 := (Complex.re_add_im (A ω a k)).symm
    have h2 := (Complex.re_add_im (G ω a k)).symm
    linear_combination (α : ℂ) * f (M ω) * h1 + (β : ℂ) * f (M ω) * h2
  obtain ⟨Kf, hKf⟩ := hf_bdd
  have hfM_meas := measurable_f_comp_herm hM_herm hM_meas hf_cont
  have hfM_bdd (ω : Ω) : ‖f (M ω)‖ ≤ Kf := by
    simpa only [hermPart_eq_self (hM_herm ω)] using hKf (M ω)
  have hint1 := integrable_bounded_mul_f (P := P) hdata.hR_nonneg hAre_meas
    (fun ω ↦ hdata.hA_re_bound ω a k) hfM_meas hfM_bdd α
  have hint2 := integrable_bounded_mul_f (P := P) hdata.hR_nonneg hAim_meas
    (fun ω ↦ hdata.hA_im_bound ω a k) hfM_meas hfM_bdd α
  have hint3 := integrable_gaussian_mul_f hGre_meas (hdata.hG_re_law_off a k hak) hfM_meas hfM_bdd β
  have hint4 := integrable_gaussian_mul_f hGim_meas (hdata.hG_im_law_off a k hak) hfM_meas hfM_bdd β
  have hintM : ∫ ω, (α • A ω + β • G ω) a k * f (M ω) ∂P =
      (∫ ω, ((α * (A ω a k).re : ℝ) : ℂ) * f (M ω) ∂P +
        Complex.I * ∫ ω, ((α * (A ω a k).im : ℝ) : ℂ) * f (M ω) ∂P) +
      (∫ ω, ((β * (G ω a k).re : ℝ) : ℂ) * f (M ω) ∂P +
        Complex.I * ∫ ω, ((β * (G ω a k).im : ℝ) : ℂ) * f (M ω) ∂P) := by
    have h12 : Integrable (fun ω ↦ ((α * (A ω a k).re : ℝ) : ℂ) * f (M ω) +
        Complex.I * (((α * (A ω a k).im : ℝ) : ℂ) * f (M ω))) P :=
      hint1.add (hint2.const_mul Complex.I)
    have h34 : Integrable (fun ω ↦ ((β * (G ω a k).re : ℝ) : ℂ) * f (M ω) +
        Complex.I * (((β * (G ω a k).im : ℝ) : ℂ) * f (M ω))) P :=
      hint3.add (hint4.const_mul Complex.I)
    simp_rw [hM_split]
    rw [integral_add h12 h34, integral_add hint1 (hint2.const_mul Complex.I),
      integral_add hint3 (hint4.const_mul Complex.I),
      integral_const_mul, integral_const_mul]
  have hdint (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian) :
      Integrable (fun ω ↦ deriv (fun t : ℝ ↦ f (M ω + t • B)) 0) P := by
    obtain ⟨Kd, hKd⟩ := hderiv_bdd B hB 1 h1mem
    have hcont := hderiv_cont B hB 1 h1mem
    have heq : (fun ω ↦ deriv (fun t : ℝ ↦ f (M ω + t • B)) 0) =
        fun ω ↦ iteratedDeriv 1 (fun t : ℝ ↦ f (hermPart (M ω) + t • B)) 0 := funext fun ω ↦ by
      rw [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)]
    rw [heq]
    exact (integrable_const Kd).mono' (hcont.measurable.comp hM_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ hKd (M ω) 0)
  have hc1_eq : ((α * Real.cos θ * (2 * (N : ℝ))⁻¹ : ℝ) : ℂ) +
      ((β * Real.sin θ * (2 * (N : ℝ))⁻¹ : ℝ) : ℂ) = (c1 : ℂ) := by
    rw [← Complex.ofReal_add]; congr 1; dsimp only [c1]; ring
  have hcomb :
      ∫ ω, (α • A ω + β • G ω) a k * f (M ω) ∂P -
          (c1 : ℂ) *
            ∫ ω, (deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 +
              Complex.I * deriv (fun t : ℝ ↦ f (M ω + t • Sk)) 0) ∂P -
          ∑ ℓ ∈ Finset.Ico 2 L,
            ((((α * Real.cos θ ^ ℓ *
                momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
                ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P +
              Complex.I * (((α * Real.cos θ ^ ℓ *
                momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
                ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P))) =
        (∫ ω, ((α * (A ω a k).re : ℝ) : ℂ) * f (M ω) ∂P -
          ((α * Real.cos θ * (2 * (N : ℝ))⁻¹ : ℝ) : ℂ) *
            ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
          ∑ ℓ ∈ Finset.Ico 2 L,
            (((α * Real.cos θ ^ ℓ *
                momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)) +
        Complex.I * (∫ ω, ((α * (A ω a k).im : ℝ) : ℂ) * f (M ω) ∂P -
          ((α * Real.cos θ * (2 * (N : ℝ))⁻¹ : ℝ) : ℂ) *
            ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P -
          ∑ ℓ ∈ Finset.Ico 2 L,
            (((α * Real.cos θ ^ ℓ *
                momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P)) := by
    change ∫ ω, ((β * (G ω a k).re : ℝ) : ℂ) * f (M ω) ∂P =
        ((β * Real.sin θ * (2 * (N : ℝ))⁻¹ : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P at hG1
    change ∫ ω, ((β * (G ω a k).im : ℝ) : ℂ) * f (M ω) ∂P =
        ((β * Real.sin θ * (2 * (N : ℝ))⁻¹ : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P at hG2
    rw [hintM, hG1, hG2,
      integral_add (hdint S hS_herm) ((hdint Sk hSk_herm).const_mul Complex.I),
      integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hc1_eq]
    ring
  rw [hcomb]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, mul_add]
  have h1 : ‖∫ ω, ((α * (A ω a k).re : ℝ) : ℂ) * f (M ω) ∂P -
        ((α * Real.cos θ * (2 * (N : ℝ))⁻¹ : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          (((α * Real.cos θ ^ ℓ *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      |α| * ((∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P)) := by
    simpa only [mul_assoc] using hA1
  have h2 : ‖∫ ω, ((α * (A ω a k).im : ℝ) : ℂ) * f (M ω) ∂P -
        ((α * Real.cos θ * (2 * (N : ℝ))⁻¹ : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          (((α * Real.cos θ ^ ℓ *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P)‖ ≤
      |α| * ((∫ ω, M_A (M ω - (Real.cos θ * (A ω a k).im) • Sk) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P)) := by
    simpa only [mul_assoc] using hA2
  exact add_le_add h1 h2

/-- **General diagonal Stein--Cumulant expansion** for `(α • A + β • G) a a * f (M(θ))`. -/
theorem norm_integral_lincomb_mul_diag_sub_expansion_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (α β : ℝ) (a : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a)))
    (hf_cont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart y)))
    (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a)) 0))
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ y (t : ℝ),
        ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a a)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦
        f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a a)) t‖ ≤ M_S y) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let S := Matrix.symmElementary a a
    let va : ℝ := α * Real.cos θ * (∫ ω, (A ω a a).re ^ 2 ∂P) + β * Real.sin θ * (N : ℝ)⁻¹
    ‖∫ ω, (α • A ω + β • G ω) a a * f (M ω) ∂P -
        (va : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          (((α * Real.cos θ ^ ℓ *
              momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      |α| * ((∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P)) := by
  intro M S va
  have hS_herm : S.IsHermitian := Matrix.isHermitian_symmElementary a a
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM_meas : Measurable M := by
    change Measurable (fun ω (i j : Fin N) ↦ (Real.cos θ • A ω + Real.sin θ • G ω) i j)
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have heq : (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) i j) =
        fun ω ↦ Real.cos θ • A ω i j + Real.sin θ • G ω i j := funext fun ω ↦ by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    rw [heq]
    exact ((measurable_const (a := Real.cos θ)).smul (hdata.hA_meas i j)).add
      ((measurable_const (a := Real.sin θ)).smul (hdata.hG_meas i j))
  have hAre_meas : Measurable (fun ω ↦ (A ω a a).re) :=
    Complex.continuous_re.measurable.comp (hdata.hA_meas a a)
  have hGre_meas : Measurable (fun ω ↦ (G ω a a).re) :=
    Complex.continuous_re.measurable.comp (hdata.hG_meas a a)
  have hY_meas (X : Ω → ℝ) (hX : Measurable X) (c : ℝ) :
      Measurable (fun ω ↦ M ω - (c * X ω) • S) :=
    hM_meas.sub ((measurable_const.mul hX).smul measurable_const)
  have hY_herm (X : Ω → ℝ) (c : ℝ) (ω : Ω) : (M ω - (c * X ω) • S).IsHermitian :=
    (hM_herm ω).sub (hS_herm.smul (by simp [IsSelfAdjoint]))
  have hcont_p (c : ℝ) := continuous_f_shift hS_herm hf_cont c
  have hbdd_p := bdd_f_shift hS_herm hf_bdd
  have hdcont_p (c : ℝ) (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 L) :=
    continuous_deriv_shift hS_herm (hderiv_cont ℓ hℓ) c
  have h1mem : 1 ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hA1 := norm_integral_coord_cumulant_le (α := α) hL hAre_meas
    (hY_meas _ hAre_meas (Real.cos θ)) (hdata.hA_re_indep a a)
    (hY_herm _ (Real.cos θ)) (hdata.hA_re_mean a a) (fun ω ↦ hdata.hA_re_bound ω a a)
    hf_cd (hcont_p (Real.cos θ)) hbdd_p (hdcont_p (Real.cos θ)) hderiv_bdd hMS_meas hMS_bdd hMS
  have hG1 := integral_coord_gaussian_eq (β := β) hGre_meas (hY_meas _ hGre_meas (Real.sin θ))
    (hdata.hG_re_indep a a) (hY_herm _ (Real.sin θ)) (hdata.hG_re_law_diag a)
    (fun y ↦ (hf_cd y).of_le (by exact_mod_cast (by omega : 1 ≤ L)))
    (hcont_p (Real.sin θ)) hbdd_p
    (by simpa only [iteratedDeriv_one] using hdcont_p (Real.sin θ) 1 h1mem)
    (by simpa only [iteratedDeriv_one] using hderiv_bdd 1 h1mem)
  simp only [S, sub_add_cancel] at hA1 hG1
  have hdiag_im_zero {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) : (X a a).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hX a) a)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have hM_split (ω : Ω) : (α • A ω + β • G ω) a a * f (M ω) =
      ((α * (A ω a a).re : ℝ) : ℂ) * f (M ω) +
      ((β * (G ω a a).re : ℝ) : ℂ) * f (M ω) := by
    have hA0 : A ω a a = ((A ω a a).re : ℂ) := by
      rw [← Complex.re_add_im (A ω a a), hdiag_im_zero (hdata.hA_herm ω)]; simp
    have hG0 : G ω a a = ((G ω a a).re : ℂ) := by
      rw [← Complex.re_add_im (G ω a a), hdiag_im_zero (hdata.hG_herm ω)]; simp
    conv_lhs =>
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.real_smul, hA0, hG0]
    simp only [Complex.ofReal_mul]; ring
  obtain ⟨Kf, hKf⟩ := hf_bdd
  have hfM_meas := measurable_f_comp_herm hM_herm hM_meas hf_cont
  have hfM_bdd (ω : Ω) : ‖f (M ω)‖ ≤ Kf := by
    simpa only [hermPart_eq_self (hM_herm ω)] using hKf (M ω)
  have hint1 := integrable_bounded_mul_f (P := P) hdata.hR_nonneg hAre_meas
    (fun ω ↦ hdata.hA_re_bound ω a a) hfM_meas hfM_bdd α
  have hint2 := integrable_gaussian_mul_f hGre_meas (hdata.hG_re_law_diag a) hfM_meas hfM_bdd β
  have hcomb :
      ∫ ω, (α • A ω + β • G ω) a a * f (M ω) ∂P -
          (va : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
          ∑ ℓ ∈ Finset.Ico 2 L,
            (((α * Real.cos θ ^ ℓ *
                momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P) =
        ∫ ω, ((α * (A ω a a).re : ℝ) : ℂ) * f (M ω) ∂P -
          ((α * Real.cos θ * ∫ ω, (A ω a a).re ^ 2 ∂P : ℝ) : ℂ) *
            ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
          ∑ ℓ ∈ Finset.Ico 2 L,
            (((α * Real.cos θ ^ ℓ *
                momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P) := by
    change ∫ ω, ((β * (G ω a a).re : ℝ) : ℂ) * f (M ω) ∂P =
        ((β * Real.sin θ * (N : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P at hG1
    simp_rw [hM_split]
    rw [integral_add hint1 hint2, hG1]
    dsimp only [va, S]
    simp only [Complex.ofReal_add]; ring
  rw [hcomb]
  simpa only [mul_assoc] using hA1

/-- **Master off-diagonal Stein--Cumulant expansion** for `M(θ) = cos θ • A + sin θ • G` at `a ≠ k`:
combines the `cos² θ` and `sin² θ` variance terms into `(2 N)⁻¹ (∂_{S_{ak}} + i ∂_{A_{ak}})`. -/
theorem norm_integral_mul_offDiag_sub_expansion_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    {a k : Fin N} (hak : a ≠ k)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {M_S M_A : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ y, ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ f (hermPart y + t • B)))
    (hf_cont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart y)))
    (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0))
    (hderiv_bdd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ y (t : ℝ), ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMA_meas : Measurable M_A)
    (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K) (hMA_bdd : ∃ K, ∀ y, |M_A y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦
        f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a k)) t‖ ≤ M_S y)
    (hMA : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦
        f (hermPart y + (Real.cos θ * s) • Matrix.skewHermitianElementary a k)) t‖ ≤ M_A y) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let S := Matrix.symmElementary a k
    let Sk := Matrix.skewHermitianElementary a k
    ‖∫ ω, M ω a k * f (M ω) ∂P -
        ((2 * (N : ℝ))⁻¹ : ℂ) *
          ∫ ω, (deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 +
            Complex.I * deriv (fun t : ℝ ↦ f (M ω + t • Sk)) 0) ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          ((((Real.cos θ) ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P +
            Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P)‖ ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) +
      (∫ ω, M_A (M ω - (Real.cos θ * (A ω a k).im) • Sk) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P) := by
  intro M S Sk
  have hgen := norm_integral_lincomb_mul_offDiag_sub_expansion_le hdata (Real.cos θ) (Real.sin θ)
    hak hL hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMA_meas hMS_bdd hMA_bdd hMS hMA
  have hc1 : (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) * (2 * (N : ℝ))⁻¹ =
      (2 * (N : ℝ))⁻¹ := by
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq, one_mul]
  have hpow (ℓ : ℕ) : Real.cos θ * Real.cos θ ^ ℓ = Real.cos θ ^ (ℓ + 1) := (pow_succ' _ _).symm
  have hR1 : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
      (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) :=
    cumulantRemainderCoeff_nonneg L _ fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
  have hR2 : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
      (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P) :=
    cumulantRemainderCoeff_nonneg L _ fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
  have hM1_nn : 0 ≤ ∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P :=
    integral_nonneg fun ω ↦ (norm_nonneg _).trans (hMS _ 0 (by simpa using hdata.hR_nonneg))
  have hM2_nn : 0 ≤ ∫ ω, M_A (M ω - (Real.cos θ * (A ω a k).im) • Sk) ∂P :=
    integral_nonneg fun ω ↦ (norm_nonneg _).trans (hMA _ 0 (by simpa using hdata.hR_nonneg))
  dsimp only at hgen
  simp only [hc1, hpow, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, mul_assoc] at hgen ⊢
  exact hgen.trans (mul_le_of_le_one_left (add_nonneg (mul_nonneg hM1_nn hR1)
    (mul_nonneg hM2_nn hR2)) (Real.abs_cos_le_one θ))

/-- **Master diagonal Stein--Cumulant expansion** for `M(θ) = cos θ • A + sin θ • G` at `(a, a)`. -/
theorem norm_integral_mul_diag_sub_expansion_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (a : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {M_S : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a)))
    (hf_cont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart y)))
    (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • Matrix.symmElementary a a)) 0))
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ y (t : ℝ),
        ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • Matrix.symmElementary a a)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦
        f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a a)) t‖ ≤ M_S y) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let S := Matrix.symmElementary a a
    let va : ℝ := Real.cos θ ^ 2 * (∫ ω, (A ω a a).re ^ 2 ∂P) + Real.sin θ ^ 2 * (N : ℝ)⁻¹
    ‖∫ ω, M ω a a * f (M ω) ∂P -
        (va : ℂ) * ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          (((Real.cos θ ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P) := by
  intro M S va
  have hgen := norm_integral_lincomb_mul_diag_sub_expansion_le hdata (Real.cos θ) (Real.sin θ)
    a hL hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMS_bdd hMS
  have hpow (ℓ : ℕ) : Real.cos θ * Real.cos θ ^ ℓ = Real.cos θ ^ (ℓ + 1) := (pow_succ' _ _).symm
  have hR1 : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
      (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P) :=
    cumulantRemainderCoeff_nonneg L _ fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
  have hM1_nn : 0 ≤ ∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P :=
    integral_nonneg fun ω ↦ (norm_nonneg _).trans (hMS _ 0 (by simpa using hdata.hR_nonneg))
  dsimp only at hgen
  simp only [← sq, hpow] at hgen
  exact hgen.trans (mul_le_of_le_one_left (mul_nonneg hM1_nn hR1) (Real.abs_cos_le_one θ))

/-- **Off-diagonal Stein--Cumulant expansion for the interpolation derivative**
`∂_θ M(θ) = -sin θ • A + cos θ • G` at `a ≠ k`: the `ℓ = 1` variance terms cancel identically! -/
theorem norm_integral_deriv_mul_offDiag_sub_expansion_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    {a k : Fin N} (hak : a ≠ k)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {M_S M_A : Matrix (Fin N) (Fin N) ℂ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hf_cd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ y, ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ f (hermPart y + t • B)))
    (hf_cont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart y)))
    (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0))
    (hderiv_bdd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ y (t : ℝ), ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K)
    (hMS_meas : Measurable M_S) (hMA_meas : Measurable M_A)
    (hMS_bdd : ∃ K, ∀ y, |M_S y| ≤ K) (hMA_bdd : ∃ K, ∀ y, |M_A y| ≤ K)
    (hMS : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦
        f (hermPart y + (Real.cos θ * s) • Matrix.symmElementary a k)) t‖ ≤ M_S y)
    (hMA : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦
        f (hermPart y + (Real.cos θ * s) • Matrix.skewHermitianElementary a k)) t‖ ≤ M_A y) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let S := Matrix.symmElementary a k
    let Sk := Matrix.skewHermitianElementary a k
    ‖∫ ω, ((-Real.sin θ) • A ω + Real.cos θ • G ω) a k * f (M ω) ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          ((((-Real.sin θ * Real.cos θ ^ ℓ *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P +
            Complex.I * (((-Real.sin θ * Real.cos θ ^ ℓ *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • Sk)) 0 ∂P)))‖ ≤
      (∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) +
      (∫ ω, M_A (M ω - (Real.cos θ * (A ω a k).im) • Sk) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P) := by
  intro M S Sk
  have hgen := norm_integral_lincomb_mul_offDiag_sub_expansion_le hdata (-Real.sin θ) (Real.cos θ)
    hak hL hf_cd hf_cont hf_bdd hderiv_cont hderiv_bdd hMS_meas hMA_meas hMS_bdd hMA_bdd hMS hMA
  have hc0 : (-Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ) * (2 * (N : ℝ))⁻¹ = 0 := by ring
  have hR1 : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
      (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) :=
    cumulantRemainderCoeff_nonneg L _ fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
  have hR2 : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
      (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P) :=
    cumulantRemainderCoeff_nonneg L _ fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
  have hM1_nn : 0 ≤ ∫ ω, M_S (M ω - (Real.cos θ * (A ω a k).re) • S) ∂P :=
    integral_nonneg fun ω ↦ (norm_nonneg _).trans (hMS _ 0 (by simpa using hdata.hR_nonneg))
  have hM2_nn : 0 ≤ ∫ ω, M_A (M ω - (Real.cos θ * (A ω a k).im) • Sk) ∂P :=
    integral_nonneg fun ω ↦ (norm_nonneg _).trans (hMA _ 0 (by simpa using hdata.hR_nonneg))
  dsimp only at hgen
  rw [hc0, Complex.ofReal_zero, zero_mul, sub_zero, abs_neg] at hgen
  exact hgen.trans (mul_le_of_le_one_left (add_nonneg (mul_nonneg hM1_nn hR1)
    (mul_nonneg hM2_nn hR2)) (Real.abs_sin_le_one θ))

/-- **Single-coordinate Green-comparison Stein--Cumulant expansion**: for a real coordinate
`(-sin θ * X_A + cos θ * X_G)` multiplying `f(M)` along a Hermitian direction `B`, when `X_A`
and `X_G ∼ N(0, v)` have matching variance `v`, the `ℓ = 1` variance terms cancel identically. -/
theorem norm_integral_deriv_coord_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_A X_G : Ω → ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℂ} {B : Matrix (Fin N) (Fin N) ℂ}
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M_rem : Matrix (Fin N) (Fin N) ℂ → ℝ}
    {θ R : ℝ} {v : ℝ≥0} {L : ℕ} (hL : 2 ≤ L) (hR : 0 ≤ R) (hB : B.IsHermitian)
    (hM_herm : ∀ ω, (M ω).IsHermitian) (hM_meas : Measurable M)
    (hXAm : Measurable X_A) (hXGm : Measurable X_G)
    (hXA_indep : IndepFun X_A (fun ω ↦ M ω - (Real.cos θ * X_A ω) • B) P)
    (hXG_indep : IndepFun X_G (fun ω ↦ M ω - (Real.sin θ * X_G ω) • B) P)
    (hXA0 : ∫ ω, X_A ω ∂P = 0) (hXA_var : ∫ ω, X_A ω ^ 2 ∂P = (v : ℝ))
    (hXAR : ∀ ω, |X_A ω| ≤ R) (hXGlaw : P.map X_G = gaussianReal 0 v)
    (hf_cd : ∀ y, ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ f (hermPart y + t • B)))
    (hf_cont : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ f (hermPart y)))
    (hf_bdd : ∃ K, ∀ y, ‖f (hermPart y)‖ ≤ K)
    (hderiv_cont : ∀ ℓ ∈ Finset.Ico 1 L,
      Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0))
    (hderiv_bdd : ∀ ℓ ∈ Finset.Ico 1 L,
      ∃ K, ∀ y (t : ℝ), ‖iteratedDeriv ℓ (fun u : ℝ ↦ f (hermPart y + u • B)) t‖ ≤ K)
    (hMrem_meas : Measurable M_rem) (hMrem_bdd : ∃ K, ∀ y, |M_rem y| ≤ K)
    (hM_rem : ∀ y t, |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦ f (hermPart y + (Real.cos θ * s) • B)) t‖ ≤ M_rem y) :
    ‖∫ ω, (((-Real.sin θ * X_A ω + Real.cos θ * X_G ω : ℝ) : ℂ) * f (M ω)) ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          (((-Real.sin θ * Real.cos θ ^ ℓ *
              momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P)‖ ≤
      (∫ ω, M_rem (M ω - (Real.cos θ * X_A ω) • B) ∂P) *
        cumulantRemainderCoeff L (fun r ↦ ∫ ω, X_A ω ^ r ∂P) (fun r ↦ ∫ ω, |X_A ω| ^ r ∂P) := by
  have hY_meas (X : Ω → ℝ) (hX : Measurable X) (c : ℝ) :
      Measurable (fun ω ↦ M ω - (c * X ω) • B) :=
    hM_meas.sub ((measurable_const.mul hX).smul measurable_const)
  have hY_herm (X : Ω → ℝ) (c : ℝ) (ω : Ω) : (M ω - (c * X ω) • B).IsHermitian :=
    (hM_herm ω).sub (hB.smul (by simp [IsSelfAdjoint]))
  have hcont_p (c : ℝ) := continuous_f_shift hB hf_cont c
  have hbdd_p := bdd_f_shift hB hf_bdd
  have hdcont_p (c : ℝ) (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 L) :=
    continuous_deriv_shift hB (hderiv_cont ℓ hℓ) c
  have h1mem : 1 ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hA := norm_integral_coord_cumulant_le (α := -Real.sin θ) hL hXAm
    (hY_meas _ hXAm (Real.cos θ)) hXA_indep (hY_herm _ (Real.cos θ)) hXA0 hXAR
    hf_cd (hcont_p (Real.cos θ)) hbdd_p (hdcont_p (Real.cos θ)) hderiv_bdd
    hMrem_meas hMrem_bdd hM_rem
  have hG := integral_coord_gaussian_eq (β := Real.cos θ) hXGm
    (hY_meas _ hXGm (Real.sin θ)) hXG_indep (hY_herm _ (Real.sin θ)) hXGlaw
    (fun y ↦ (hf_cd y).of_le (by exact_mod_cast (by omega : 1 ≤ L)))
    (hcont_p (Real.sin θ)) hbdd_p
    (by simpa only [iteratedDeriv_one] using hdcont_p (Real.sin θ) 1 h1mem)
    (by simpa only [iteratedDeriv_one] using hderiv_bdd 1 h1mem)
  simp only [sub_add_cancel] at hA hG
  rw [hXA_var] at hA
  obtain ⟨Kf, hKf⟩ := hf_bdd
  have hfM_meas := measurable_f_comp_herm hM_herm hM_meas hf_cont
  have hfM_bdd (ω : Ω) : ‖f (M ω)‖ ≤ Kf := by
    simpa only [hermPart_eq_self (hM_herm ω)] using hKf (M ω)
  have hint1 := integrable_bounded_mul_f (P := P) hR hXAm hXAR hfM_meas hfM_bdd (-Real.sin θ)
  have hint2 := integrable_gaussian_mul_f hXGm hXGlaw hfM_meas hfM_bdd (Real.cos θ)
  have hcomb :
      ∫ ω, (((-Real.sin θ * X_A ω + Real.cos θ * X_G ω : ℝ) : ℂ) * f (M ω)) ∂P -
          ∑ ℓ ∈ Finset.Ico 2 L,
            (((-Real.sin θ * Real.cos θ ^ ℓ *
                momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P) =
        ∫ ω, ((-Real.sin θ * X_A ω : ℝ) : ℂ) * f (M ω) ∂P -
          ((-Real.sin θ * Real.cos θ * (v : ℝ) : ℝ) : ℂ) *
            ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P -
          ∑ ℓ ∈ Finset.Ico 2 L,
            (((-Real.sin θ * Real.cos θ ^ ℓ *
                momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) (ℓ + 1) /
                (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P) := by
    have hpt : (fun ω ↦ (((-Real.sin θ * X_A ω + Real.cos θ * X_G ω : ℝ) : ℂ) * f (M ω))) =
        fun ω ↦ ((-Real.sin θ * X_A ω : ℝ) : ℂ) * f (M ω) +
          ((Real.cos θ * X_G ω : ℝ) : ℂ) * f (M ω) := funext fun ω ↦ by
      rw [Complex.ofReal_add, add_mul]
    rw [hpt, integral_add hint1 hint2, hG]
    have hcoeff : ((Real.cos θ * Real.sin θ * (v : ℝ) : ℝ) : ℂ) =
        -((-Real.sin θ * Real.cos θ * (v : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg]; congr 1; ring
    rw [hcoeff]; ring
  rw [hcomb]
  have hR_nn : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, X_A ω ^ r ∂P)
      (fun r ↦ ∫ ω, |X_A ω| ^ r ∂P) :=
    cumulantRemainderCoeff_nonneg L _ fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
  have hM_nn : 0 ≤ ∫ ω, M_rem (M ω - (Real.cos θ * X_A ω) • B) ∂P :=
    integral_nonneg fun ω ↦ (norm_nonneg _).trans (hM_rem _ 0 (by simpa using hR))
  exact hA.trans (by
    rw [abs_neg, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hM_nn hR_nn) (Real.abs_sin_le_one θ))

end MasterExpansion

end ProbabilityTheory
