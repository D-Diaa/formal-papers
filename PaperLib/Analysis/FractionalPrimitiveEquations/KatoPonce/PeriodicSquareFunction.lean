module

public import PaperLib.Analysis.FractionalPrimitiveEquations.KatoPonce.PeriodicDyadic
public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.One
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace

/-!
# Periodic Weighted Littlewood–Paley Square Function Estimates on $\mathbb{T}$

Vector-valued Calderón–Zygmund $L^p(\mathbb{R})$ bounds and de Leeuw transference from $\mathbb{R}$
to the one-dimensional unit torus $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) for
dyadically rescaled smooth annular Fourier multipliers, specialized to the fractional-Laplacian
weighted Littlewood–Paley family $\eta_t(\xi) = (2\pi|\xi|)^t \psi_1(\xi)$.

## Main declarations

- `annularSymbol`, `annularSymbol_apply`: dyadically rescaled complex Schwartz symbols
  $\xi \mapsto \eta(2^{-j}\xi)$ built from a smooth real-valued annularly supported profile $\eta$.
- `exists_eLpNorm_periodicAnnularSquare_le`: uniform periodic square-function estimate
  $\|\bigl(\sum_{j < N} |T_{\eta(2^{-j}\cdot)} f|^2\bigr)^{1/2}\|_{L^p(\mathbb{T})} \le
  C \|f\|_{L^p(\mathbb{T})}$ for all $1 < p < \infty$ via Euclidean Calderón–Zygmund theory and
  de Leeuw transference.
- `weightedDyadicFun`, `weightedDyadicSymbol`, `weightedDyadicSymbol_int_eq`: smooth weighted
  annular Littlewood–Paley family $\eta_t(2^{-j}\xi) = 2^{-jt}(2\pi|\xi|)^t \psi_{j+1}(\xi)$.
- `periodicSchwartzOp_weightedDyadicSymbol_neg_fracLaplacian`: exact spectral cancellation identity
  $T_{\eta_{-s}(2^{-j}\cdot)}(\Lambda_h^s g) = 2^{js} \Delta_{j+1} g$.
- `exists_eLpNorm_weightedDyadicSquare_le`: uniform weighted Littlewood–Paley square-function
  estimate on $\mathbb{T}$ for arbitrary real weight $t \in \mathbb{R}$ and $1 < p < \infty$.

## Implementation notes

The file is organized in two parts: first, general vector-valued Calderón–Zygmund and de Leeuw
transference bounds for dyadic annular families on $\mathbb{R}$ and $\mathbb{T}$; second, the
weighted dyadic Littlewood–Paley specialization for the fractional Laplacian. In `annularSymbol`,
only the upper support bound $|\xi| \le b$ is needed to construct the Schwartz symbol, while the
lower radius $0 < a$ is used later for uniform finite dyadic overlap.
-/

@[expose] public section

namespace FractionalPrimitiveEquations

open MeasureTheory Metric Filter ContinuousLinearMap Module FourierTransform Set
open scoped ENNReal NNReal FourierTransform SchwartzMap LineDeriv InnerProductSpace Topology

private lemma volume_eq_haar_sq :
    (volume : Measure UnitAddCircle) = (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-! ### Elementary $\ell^2$ and Periodic Multiplier Helpers -/

/-- Finite $\ell^2$ triangle inequality on `Finset.range N` in $\mathbb{R}_{\ge 0}^\infty$ for
finite nonnegative sequences. -/
private lemma ennreal_sq_sum_rpow_add_le (N : ℕ) (a b : ℕ → ℝ≥0∞)
    (ha : ∀ j ∈ Finset.range N, a j ≠ ∞) (hb : ∀ j ∈ Finset.range N, b j ≠ ∞) :
    (∑ j ∈ Finset.range N, (a j + b j) ^ 2) ^ (2⁻¹ : ℝ) ≤
      (∑ j ∈ Finset.range N, (a j) ^ 2) ^ (2⁻¹ : ℝ) +
        (∑ j ∈ Finset.range N, (b j) ^ 2) ^ (2⁻¹ : ℝ) := by
  set u : ℕ → ℝ := fun j ↦ (a j).toReal
  set v : ℕ → ℝ := fun j ↦ (b j).toReal
  have hu : ∀ j, 0 ≤ u j := fun _ ↦ ENNReal.toReal_nonneg
  have hv : ∀ j, 0 ≤ v j := fun _ ↦ ENNReal.toReal_nonneg
  have hconv : ∀ (f : ℕ → ℝ≥0∞), (∀ j ∈ Finset.range N, f j ≠ ∞) →
      (∑ j ∈ Finset.range N, (f j) ^ 2) ^ (2⁻¹ : ℝ) =
        ENNReal.ofReal (Real.sqrt (∑ j ∈ Finset.range N, (f j).toReal ^ 2)) := by
    intro f hf
    have hsum : ∑ j ∈ Finset.range N, (f j) ^ 2 =
        ENNReal.ofReal (∑ j ∈ Finset.range N, (f j).toReal ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf j hj)]
    rw [hsum, Real.sqrt_eq_rpow, one_div,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)]
  have hab : ∀ j ∈ Finset.range N, a j + b j ≠ ∞ := fun j hj ↦
    ENNReal.add_ne_top.mpr ⟨ha j hj, hb j hj⟩
  rw [hconv (fun j ↦ a j + b j) hab, hconv a ha, hconv b hb,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum_eq : ∑ j ∈ Finset.range N, (a j + b j).toReal ^ 2 =
      ∑ j ∈ Finset.range N, (u j + v j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ENNReal.toReal_add (ha j hj) (hb j hj)]
  rw [hsum_eq]
  have hU : 0 ≤ ∑ j ∈ Finset.range N, u j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV : 0 ≤ ∑ j ∈ Finset.range N, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : ∑ j ∈ Finset.range N, u j * v j ≤
      Real.sqrt (∑ j ∈ Finset.range N, u j ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range N, v j ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u v
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu j) (hv j)),
      Real.sqrt_mul hU] at hle
    exact hle
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hexp : ∑ j ∈ Finset.range N, (u j + v j) ^ 2 =
      (∑ j ∈ Finset.range N, u j ^ 2) + 2 * (∑ j ∈ Finset.range N, u j * v j) +
        (∑ j ∈ Finset.range N, v j ^ 2) := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hU, Real.sq_sqrt hV]
  linarith

/-- Finite $\ell^2 \le \ell^1$ inequality on `Finset.range N` in $\mathbb{R}_{\ge 0}^\infty$. -/
private lemma ennreal_sq_sum_rpow_le_sum (N : ℕ) (a : ℕ → ℝ≥0∞)
    (ha : ∀ j ∈ Finset.range N, a j ≠ ∞) :
    (∑ j ∈ Finset.range N, (a j) ^ 2) ^ (2⁻¹ : ℝ) ≤ ∑ j ∈ Finset.range N, a j := by
  have hreal : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (a j).toReal ^ 2 ≤ (∑ j ∈ Finset.range n, (a j).toReal) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sq]
      have h1 : 0 ≤ ∑ j ∈ Finset.range n, (a j).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have h2 : 0 ≤ (a n).toReal := ENNReal.toReal_nonneg
      nlinarith
  have hsum : ∑ j ∈ Finset.range N, (a j) ^ 2 ≤ (∑ j ∈ Finset.range N, a j) ^ 2 := by
    have hconv1 : ∑ j ∈ Finset.range N, (a j) ^ 2 =
        ENNReal.ofReal (∑ j ∈ Finset.range N, (a j).toReal ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha j hj)]
    have hconv2 : (∑ j ∈ Finset.range N, a j) ^ 2 =
        ENNReal.ofReal ((∑ j ∈ Finset.range N, (a j).toReal) ^ 2) := by
      rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ (ENNReal.ofReal_toReal (ha j hj)).symm
    rw [hconv1, hconv2]
    exact ENNReal.ofReal_le_ofReal (hreal N)
  calc (∑ j ∈ Finset.range N, (a j) ^ 2) ^ (2⁻¹ : ℝ)
      ≤ ((∑ j ∈ Finset.range N, a j) ^ 2) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ = ∑ j ∈ Finset.range N, a j := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- Additivity of `periodicSchwartzOp` in the input profile for integrable functions. -/
private lemma periodicSchwartzOp_add_fun (σ : 𝓢(ℝ, ℂ)) {f g : UnitAddCircle → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (x : UnitAddCircle) :
    periodicSchwartzOp σ (f + g) x = periodicSchwartzOp σ f x + periodicSchwartzOp σ g x := by
  rw [volume_eq_haar_sq] at hf hg
  simp only [periodicSchwartzOp_apply]
  have hterm : ∀ k : ℤ,
      σ (k : ℝ) * fourierCoeff (T := 1) (f + g) k * fourier (T := 1) k x =
        σ (k : ℝ) * fourierCoeff (T := 1) f k * fourier (T := 1) k x +
          σ (k : ℝ) * fourierCoeff (T := 1) g k * fourier (T := 1) k x := fun k ↦ by
    rw [congr_fun (fourierCoeff.add hf hg) k, Pi.add_apply]
    ring
  simp_rw [hterm]
  exact (summable_norm_periodicSchwartzOp_term σ f x).of_norm.tsum_add
    (summable_norm_periodicSchwartzOp_term σ g x).of_norm

/-- Negation linearity of `periodicSchwartzOp` in the input profile. -/
private lemma periodicSchwartzOp_neg_fun (σ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ)
    (x : UnitAddCircle) :
    periodicSchwartzOp σ (-f) x = -periodicSchwartzOp σ f x := by
  simp only [periodicSchwartzOp_apply]
  have hterm : ∀ k : ℤ,
      σ (k : ℝ) * fourierCoeff (T := 1) (-f) k * fourier (T := 1) k x =
        -(σ (k : ℝ) * fourierCoeff (T := 1) f k * fourier (T := 1) k x) := fun k ↦ by
    have hfun : (-f : UnitAddCircle → ℂ) = fun z ↦ (-1 : ℂ) * f z := funext fun z ↦ by simp
    have hneg : fourierCoeff (T := 1) (-f) k = -fourierCoeff (T := 1) f k := by
      rw [hfun]
      simpa using fourierCoeff.const_mul (T := 1) f (-1 : ℂ) k
    rw [hneg]
    ring
  simp_rw [hterm]
  exact tsum_neg

/-- Subtraction linearity of `periodicSchwartzOp` in the input profile. -/
private lemma periodicSchwartzOp_sub_fun (σ : 𝓢(ℝ, ℂ)) {f g : UnitAddCircle → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (x : UnitAddCircle) :
    periodicSchwartzOp σ (f - g) x = periodicSchwartzOp σ f x - periodicSchwartzOp σ g x := by
  rw [sub_eq_add_neg, periodicSchwartzOp_add_fun σ hf hg.neg x, periodicSchwartzOp_neg_fun,
    ← sub_eq_add_neg]

/-! ### Dyadically Rescaled Smooth Annular Symbols -/

/-- Compact support of a function vanishing outside `[-b, b]`. -/
private lemma hasCompactSupport_of_abs_le {η : ℝ → ℝ} {a b : ℝ}
    (hsupp : ∀ ξ : ℝ, η ξ ≠ 0 → a ≤ |ξ| ∧ |ξ| ≤ b) :
    HasCompactSupport η :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) b) fun ξ hξ ↦ by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact (hsupp ξ hξ).2

/-- Dyadically rescaled complex Schwartz symbol $\xi \mapsto \eta(2^{-j}\xi)$ attached to a smooth
real profile $\eta$ supported in the annulus $a \le |\xi| \le b$. Only the upper support bound
$|\xi| \le b$ is used to form the Schwartz map; the lower bound $a$ is retained in `hsupp` for
uniform finite-overlap estimates on the dyadic family. -/
noncomputable def annularSymbol (η : ℝ → ℝ) {a b : ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsupp : ∀ ξ : ℝ, η ξ ≠ 0 → a ≤ |ξ| ∧ |ξ| ≤ b) (j : ℕ) : 𝓢(ℝ, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) ((2 : ℝ) ^ j * b)) fun ξ hξ ↦ by
      rw [Function.mem_support] at hξ
      have hne : η (((2 : ℝ) ^ j)⁻¹ * ξ) ≠ 0 := fun h0 ↦ hξ (by simp [h0])
      have hle : |((2 : ℝ) ^ j)⁻¹ * ξ| ≤ b := (hsupp _ hne).2
      rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at hle
      simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hle).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hη.comp
      ((contDiff_const (c := ((2 : ℝ) ^ j)⁻¹)).mul contDiff_id)))

/-- Pointwise evaluation formula for `annularSymbol`. -/
@[simp] lemma annularSymbol_apply (η : ℝ → ℝ) {a b : ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsupp : ∀ ξ : ℝ, η ξ ≠ 0 → a ≤ |ξ| ∧ |ξ| ≤ b) (j : ℕ) (ξ : ℝ) :
    annularSymbol η hη hsupp j ξ = (η (((2 : ℝ) ^ j)⁻¹ * ξ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-! ### Euclidean Vector-Valued Calderón–Zygmund Bound for Annular Families -/

section EuclideanAnnularSquare

variable (η : ℝ → ℝ) {a b : ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
  (hsupp : ∀ ξ : ℝ, η ξ ≠ 0 → a ≤ |ξ| ∧ |ξ| ≤ b)

/-- Real-structure Schwartz functions on $\mathbb{R}$ valued in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
private abbrev AnnularL2Schwartz : Type _ :=
  @SchwartzMap ℝ (lp (fun _ : ℕ ↦ ℂ) 2) _ _ _ NormedSpace.complexToReal

/-- The $\ell^2$-valued Schwartz symbol $\xi \mapsto \eta(2^{-j}\xi) e_j$. -/
private noncomputable def annularVecSymbol (j : ℕ) : AnnularL2Schwartz :=
  SchwartzMap.postcompCLM (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 j)
    (annularSymbol η hη hsupp j)

private lemma annularVecSymbol_apply (j : ℕ) (ξ : ℝ) :
    annularVecSymbol η hη hsupp j ξ = lp.single 2 j (η (((2 : ℝ) ^ j)⁻¹ * ξ) : ℂ) := by
  rw [← annularSymbol_apply η hη hsupp j ξ]
  rfl

private lemma norm_iteratedFDeriv_annularVecSymbol_le (j k : ℕ) (ξ : ℝ) :
    ‖iteratedFDeriv ℝ k (annularVecSymbol η hη hsupp j : ℝ → lp (fun _ : ℕ ↦ ℂ) 2) ξ‖ ≤
      ‖iteratedFDeriv ℝ k (fun y : ℝ ↦ η (((2 : ℝ) ^ j)⁻¹ * y)) ξ‖ := by
  set L : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℂ) 2 j).comp Complex.ofRealCLM
  have hL : ‖L‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun r ↦ by simp [L]
  have hfun : (annularVecSymbol η hη hsupp j : ℝ → lp (fun _ : ℕ ↦ ℂ) 2) =
      L ∘ (fun y : ℝ ↦ η (((2 : ℝ) ^ j)⁻¹ * y)) := funext fun y ↦ by
    simp [annularVecSymbol_apply, L]
  rw [hfun]
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ η (((2 : ℝ) ^ j)⁻¹ * y)) :=
    hη.comp (contDiff_const.mul contDiff_id)
  refine (L.norm_iteratedFDeriv_comp_left hsm.contDiffAt (mod_cast le_top)).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) hL

include hη hsupp in
private lemma exists_norm_iteratedFDeriv_annular_le (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : ℝ),
      ‖iteratedFDeriv ℝ k (fun y : ℝ ↦ η (((2 : ℝ) ^ j)⁻¹ * y)) ξ‖ ≤ B / ((2 : ℝ) ^ j) ^ k := by
  have hcs := hasCompactSupport_of_abs_le hsupp
  obtain ⟨M, hM⟩ := (hη.continuous_iteratedFDeriv (m := k) (mod_cast le_top)
    |>.norm).bounded_above_of_compact_support (hcs.iteratedFDeriv k).norm
  simp only [norm_norm] at hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, fun j ξ ↦ ?_⟩
  have hfun : (fun y : ℝ ↦ η (((2 : ℝ) ^ j)⁻¹ * y)) = fun y : ℝ ↦ η (((2 : ℝ) ^ j)⁻¹ • y) := rfl
  rw [hfun, iteratedFDeriv_comp_const_smul (((2 : ℝ) ^ j)⁻¹) (hη.of_le (mod_cast le_top)),
    norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (hM _) (by positivity)

private lemma support_annularVecSymbol_subset {m : ℕ} (hm : b ≤ (2 : ℝ) ^ m) (j : ℕ) :
    Function.support (annularVecSymbol η hη hsupp j) ⊆ closedBall (0 : ℝ) (2 ^ ((j : ℤ) + m)) := by
  intro ξ hξ
  rw [Function.mem_support, annularVecSymbol_apply] at hξ
  have hne : η (((2 : ℝ) ^ j)⁻¹ * ξ) ≠ 0 := fun h0 ↦ hξ (by simp [h0])
  have hle : |((2 : ℝ) ^ j)⁻¹ * ξ| ≤ b := (hsupp _ hne).2
  rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at hle
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]
  exact hle.trans (mul_le_mul_of_nonneg_left hm (by positivity))

private lemma norm_iterate_lineDerivOp_annularVecSymbol_le {ι : Type*} [Fintype ι]
    (b₀ : OrthonormalBasis ι ℝ ℝ) {k : ℕ} {B : ℝ}
    (hB : ∀ (j : ℕ) (ξ : ℝ),
      ‖iteratedFDeriv ℝ k (fun y : ℝ ↦ η (((2 : ℝ) ^ j)⁻¹ * y)) ξ‖ ≤ B / ((2 : ℝ) ^ j) ^ k)
    (m j : ℕ) (i : ι) (ξ : ℝ) :
    ‖(∂_{b₀ i})^[k] (annularVecSymbol η hη hsupp j) ξ‖ ≤
      B * ((2 : ℝ) ^ m) ^ k / (2 ^ ((j : ℤ) + m)) ^ k := by
  rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  refine ((iteratedFDeriv ℝ k
      (annularVecSymbol η hη hsupp j : ℝ → lp (fun _ : ℕ ↦ ℂ) 2) ξ).le_opNorm _).trans ?_
  simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one]
  refine (norm_iteratedFDeriv_annularVecSymbol_le η hη hsupp j k ξ).trans ((hB j ξ).trans_eq ?_)
  rw [zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_pow]
  field_simp

/-- The $\ell^2$-valued kernel $K_N(z) = \sum_{j < N} (\mathcal{F}^{-1}\sigma_j)(z) e_j$. -/
private noncomputable def annularKernel (N : ℕ) : AnnularL2Schwartz :=
  𝓕⁻ (∑ j ∈ Finset.range N, annularVecSymbol η hη hsupp j)

private lemma annularKernel_apply (N : ℕ) (z : ℝ) :
    annularKernel η hη hsupp N z =
      ∑ j ∈ Finset.range N, lp.single 2 j (𝓕⁻ (annularSymbol η hη hsupp j) z) := by
  rw [annularKernel, FourierTransform.fourierInv_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact SchwartzMap.fourierInv_postcompCLM_apply _ (annularSymbol η hη hsupp j) z

/-- Uniform Hörmander condition for the $\ell^2$-valued annular kernels. -/
private lemma exists_setIntegral_norm_annularKernel_sub_sub_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (h : ℝ),
      ∫ x in {x : ℝ | 2 * ‖h‖ < ‖x‖},
        ‖annularKernel η hη hsupp N (x - h) - annularKernel η hη hsupp N x‖ ≤ B := by
  have hN : finrank ℝ ℝ < 2 * 1 := by simp
  obtain ⟨C, hC, hK⟩ := SchwartzMap.exists_setIntegral_norm_fourierInv_sum_sub_sub_le
    (H := lp (fun _ : ℕ ↦ ℂ) 2) (stdOrthonormalBasis ℝ ℝ) hN
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt b (one_lt_two (α := ℝ))
  choose B hB0 hB using fun k ↦ exists_norm_iteratedFDeriv_annular_le η hη hsupp k
  set A : ℝ := ∑ k ∈ Finset.range 2, B k * ((2 : ℝ) ^ m) ^ k
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB0 k) (by positivity)
  refine ⟨C * A, mul_nonneg hC hA, fun N h ↦ ?_⟩
  set σ : ℤ → AnnularL2Schwartz := fun i ↦ annularVecSymbol η hη hsupp (i - m).toNat
  set s : Finset ℤ := (Finset.range N).map
    ⟨fun j : ℕ ↦ (j : ℤ) + m, fun x y hxy ↦ by simpa using hxy⟩
  have hσ : ∀ j : ℕ, σ ((j : ℤ) + m) = annularVecSymbol η hη hsupp j := fun j ↦ by
    simp only [σ, add_sub_cancel_right, Int.toNat_natCast]
  have hsum : ∑ i ∈ s, σ i = ∑ j ∈ Finset.range N, annularVecSymbol η hη hsupp j := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ hσ j
  have hmem : ∀ i ∈ s, ∃ j : ℕ, i = (j : ℤ) + m ∧ σ i = annularVecSymbol η hη hsupp j :=
    fun i hi ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact ⟨j, rfl, hσ j⟩
  have hsupp_i : ∀ i ∈ s, Function.support (σ i) ⊆ closedBall (0 : ℝ) (2 ^ i) := fun i hi ↦ by
    obtain ⟨j, rfl, hσj⟩ := hmem i hi
    rw [hσj]
    exact support_annularVecSymbol_subset η hη hsupp hm.le j
  have hderiv : ∀ i ∈ s, ∀ k ≤ 1, ∀ i' ξ,
      ‖(∂_{stdOrthonormalBasis ℝ ℝ i'})^[k] (σ i) ξ‖ ≤ A / (2 ^ i) ^ k := by
    intro i hi k hk i' ξ
    obtain ⟨j, rfl, hσj⟩ := hmem i hi
    rw [hσj]
    refine (norm_iterate_lineDerivOp_annularVecSymbol_le η hη hsupp _ (hB k) m j i' ξ).trans ?_
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun k ↦ B k * ((2 : ℝ) ^ m) ^ k)
        (fun k _ ↦ mul_nonneg (hB0 k) (by positivity)) (Finset.mem_range.2 (by omega)))
      (by positivity)
  have hres := hK σ s hA hsupp_i hderiv h
  rwa [hsum] at hres

private noncomputable def annularSqKernel (N : ℕ) (x y : ℝ) : ℂ →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑ j ∈ Finset.range N,
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℂ) 2 j).comp
      (lsmul ℝ ℂ (𝓕⁻ (annularSymbol η hη hsupp j) (x - y)))

private noncomputable def annularSqKernelAdj (N : ℕ) (x y : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] ℂ :=
  ∑ j ∈ Finset.range N,
    (lsmul ℝ ℂ (𝓕⁻ (annularSymbol η hη hsupp j) (x - y))).comp
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℂ) 2 j)

private lemma annularKernel_sub_annularKernel (N : ℕ) (z z' : ℝ) :
    annularKernel η hη hsupp N z - annularKernel η hη hsupp N z' =
      ∑ j ∈ Finset.range N,
        lp.single 2 j
          (𝓕⁻ (annularSymbol η hη hsupp j) z - 𝓕⁻ (annularSymbol η hη hsupp j) z') := by
  simp only [annularKernel_apply, ← Finset.sum_sub_distrib, lp.single_sub]

private lemma norm_annularSqKernel_sub_le (N : ℕ) (x y y' : ℝ) :
    ‖annularSqKernel η hη hsupp N x y - annularSqKernel η hη hsupp N x y'‖ ≤
      ‖annularKernel η hη hsupp N (x - y) - annularKernel η hη hsupp N (x - y')‖ := by
  rw [annularKernel_sub_annularKernel, annularSqKernel, annularSqKernel, ← Finset.sum_sub_distrib]
  simp_rw [← comp_sub, ← map_sub]
  exact lp.norm_sum_single_comp_lsmul_le _ _

private lemma norm_annularSqKernelAdj_sub_le (N : ℕ) (x y y' : ℝ) :
    ‖annularSqKernelAdj η hη hsupp N x y - annularSqKernelAdj η hη hsupp N x y'‖ ≤
      ‖annularKernel η hη hsupp N (x - y) - annularKernel η hη hsupp N (x - y')‖ := by
  rw [annularKernel_sub_annularKernel, annularSqKernelAdj, annularSqKernelAdj,
    ← Finset.sum_sub_distrib]
  simp_rw [← sub_comp, ← map_sub]
  exact lp.norm_sum_lsmul_comp_evalCLM_le _ _

private lemma stronglyMeasurable_annularSqKernel (N : ℕ) :
    StronglyMeasurable (Function.uncurry (annularSqKernel η hη hsupp N)) :=
  Finset.stronglyMeasurable_fun_sum (Finset.range N)
    (f := fun j (p : ℝ × ℝ) ↦
      (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℂ) 2 j).comp
        (lsmul ℝ ℂ (𝓕⁻ (annularSymbol η hη hsupp j) (p.1 - p.2)))) fun j _ ↦
    (continuous_const.clm_comp (lsmul ℝ ℂ).continuous).comp_stronglyMeasurable
      ((𝓕⁻ (annularSymbol η hη hsupp j)).continuous.comp continuous_sub).stronglyMeasurable

private lemma stronglyMeasurable_annularSqKernelAdj (N : ℕ) :
    StronglyMeasurable (Function.uncurry (annularSqKernelAdj η hη hsupp N)) :=
  Finset.stronglyMeasurable_fun_sum (Finset.range N)
    (f := fun j (p : ℝ × ℝ) ↦
      (lsmul ℝ ℂ (𝓕⁻ (annularSymbol η hη hsupp j) (p.1 - p.2))).comp
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℂ) 2 j)) fun j _ ↦
    ((lsmul ℝ ℂ).continuous.clm_comp continuous_const).comp_stronglyMeasurable
      ((𝓕⁻ (annularSymbol η hη hsupp j)).continuous.comp continuous_sub).stronglyMeasurable

/-- Single $L^2(\mathbb{R})$ Fourier multiplier block associated to `annularSymbol`. -/
private noncomputable def annularBlock (j : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierMultiplierCLM ℂ ((annularSymbol η hη hsupp j).toLp ∞)).restrictScalars ℝ

/-- Truncated $\ell^2$-valued Euclidean annular square-function operator on $L^2(\mathbb{R})$. -/
private noncomputable def annularSqFun (N : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp (lp (fun _ : ℕ ↦ ℂ) 2) 2 (volume : Measure ℝ) :=
  ∑ j ∈ Finset.range N,
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℂ) 2 j).compLpL 2 volume ∘L
      annularBlock η hη hsupp j

/-- Formal $L^2$ adjoint of `annularSqFun`. -/
private noncomputable def annularSqFunAdj (N : ℕ) :
    Lp (lp (fun _ : ℕ ↦ ℂ) 2) 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  ∑ j ∈ Finset.range N,
    annularBlock η hη hsupp j ∘L (lp.evalCLM ℝ (fun _ : ℕ ↦ ℂ) 2 j).compLpL 2 volume

private lemma coeFn_annularBlock (j : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    annularBlock η hη hsupp j F =ᵐ[volume]
      fun x ↦ ∫ z : ℝ, 𝓕⁻ (annularSymbol η hη hsupp j) (x - z) • F z :=
  (annularSymbol η hη hsupp j).coeFn_fourierMultiplierCLM_toLp F

private lemma coeFn_annularSqFun (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    annularSqFun η hη hsupp N F =ᵐ[volume]
      fun x ↦ ∑ j ∈ Finset.range N, lp.single 2 j (annularBlock η hη hsupp j F x) := by
  have hj := ae_all_iff.2 fun j : ℕ ↦
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℂ) 2 j).coeFn_compLpL
      (annularBlock η hη hsupp j F)
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) fun j ↦
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℂ) 2 j).compLpL 2 volume
      (annularBlock η hη hsupp j F), hj] with x hx hjx
  rw [annularSqFun, sum_apply]
  simp only [comp_apply]
  rw [hx]
  exact Finset.sum_congr rfl fun j _ ↦ hjx j

private lemma ae_annularSqFun_eq_integral (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, annularSqFun η hη hsupp N F x =
      ∫ z : ℝ, annularSqKernel η hη hsupp N x z (F z) := by
  filter_upwards [coeFn_annularSqFun η hη hsupp N F,
    ae_all_iff.2 fun j ↦ coeFn_annularBlock η hη hsupp j F] with x hx hjx
  rw [hx]
  simp only [annularSqKernel, sum_apply, coe_comp, Function.comp_apply, lsmul_apply,
    lp.singleContinuousLinearMap_apply]
  rw [integral_finsetSum _ fun j _ ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hjx j]
    exact ((lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℂ) 2 j).integral_comp_comm
      ((𝓕⁻ (annularSymbol η hη hsupp j)).integrable_sub_smul one_le_two (Lp.memLp F) x)).symm
  · exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℂ) 2 j).integrable_comp
      ((𝓕⁻ (annularSymbol η hη hsupp j)).integrable_sub_smul one_le_two (Lp.memLp F) x)

private lemma ae_annularSqFunAdj_eq_integral (N : ℕ)
    (G : Lp (lp (fun _ : ℕ ↦ ℂ) 2) 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, annularSqFunAdj η hη hsupp N G x =
      ∫ z : ℝ, annularSqKernelAdj η hη hsupp N x z (G z) := by
  set u : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun j ↦
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℂ) 2 j).compLpL 2 volume G
  have hu : ∀ j, (u j : ℝ → ℂ) =ᵐ[volume] fun z ↦ G z j := fun j ↦
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℂ) 2 j).coeFn_compLpL G
  have hint : ∀ j x, Integrable (fun z : ℝ ↦ 𝓕⁻ (annularSymbol η hη hsupp j) (x - z) • G z j) :=
    fun j x ↦ ((𝓕⁻ (annularSymbol η hη hsupp j)).integrable_sub_smul one_le_two
      (Lp.memLp (u j)) x).congr ((hu j).mono fun z hz ↦ by simp [hz])
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) fun j ↦
      annularBlock η hη hsupp j (u j),
    ae_all_iff.2 fun j ↦ coeFn_annularBlock η hη hsupp j (u j)] with x hx hjx
  rw [annularSqFunAdj, sum_apply]
  simp only [comp_apply]
  rw [hx]
  simp only [annularSqKernelAdj, sum_apply, coe_comp, Function.comp_apply, lsmul_apply,
    lp.evalCLM_apply]
  rw [integral_finsetSum _ fun j _ ↦ hint j x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hjx j]
  exact integral_congr_ae ((hu j).mono fun z hz ↦ by simp [hz])

private lemma star_toLp_annularSymbol (j : ℕ) :
    star ((annularSymbol η hη hsupp j).toLp ∞ (volume : Measure ℝ)) =
      (annularSymbol η hη hsupp j).toLp ∞ volume := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((annularSymbol η hη hsupp j).toLp ∞ (volume : Measure ℝ)),
    (annularSymbol η hη hsupp j).coeFn_toLp ∞ (volume : Measure ℝ)] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂, annularSymbol_apply, Complex.star_def, Complex.conj_ofReal]

private lemma real_inner_L2_complex_eq_re (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℝ F G = Complex.re (inner ℂ F G) := by
  rw [L2.inner_def, L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) F G)

private lemma inner_annularBlock_left (j : ℕ) (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℝ (annularBlock η hη hsupp j F) G = inner ℝ F (annularBlock η hη hsupp j G) := by
  have hM : adjoint (Lp.fourierMultiplierCLM ℂ
      ((annularSymbol η hη hsupp j).toLp ∞ (volume : Measure ℝ))) =
      Lp.fourierMultiplierCLM ℂ ((annularSymbol η hη hsupp j).toLp ∞ volume) := by
    rw [Lp.adjoint_fourierMultiplierCLM, star_toLp_annularSymbol]
  simp only [annularBlock, coe_restrictScalars']
  rw [real_inner_L2_complex_eq_re, real_inner_L2_complex_eq_re]
  conv_lhs => rw [← hM]
  rw [adjoint_inner_left]

private lemma adjoint_annularSqFun (N : ℕ) :
    adjoint (annularSqFun η hη hsupp N) = annularSqFunAdj η hη hsupp N := by
  refine ((eq_adjoint_iff _ _).2 fun G F ↦ ?_).symm
  simp only [annularSqFunAdj, annularSqFun, sum_apply, comp_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_annularBlock_left, L2.inner_evalCLM_compLpL]

private lemma evalCLM_compLpL_annularSqFun {N j : ℕ} (hj : j ∈ Finset.range N)
    (F : Lp ℂ 2 (volume : Measure ℝ)) :
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℂ) 2 j).compLpL 2 volume (annularSqFun η hη hsupp N F) =
      annularBlock η hη hsupp j F := by
  apply Lp.ext
  filter_upwards [(lp.evalCLM ℝ (fun _ : ℕ ↦ ℂ) 2 j).coeFn_compLpL (annularSqFun η hη hsupp N F),
    coeFn_annularSqFun η hη hsupp N F] with x h₁ h₂
  rw [h₁, h₂, lp.evalCLM_apply, lp.coeFn_sum, Finset.sum_apply]
  simp [hj]

private lemma annularSqFunAdj_annularSqFun (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    annularSqFunAdj η hη hsupp N (annularSqFun η hη hsupp N F) =
      ∑ j ∈ Finset.range N, annularBlock η hη hsupp j (annularBlock η hη hsupp j F) := by
  simp only [annularSqFunAdj, sum_apply, comp_apply]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [evalCLM_compLpL_annularSqFun η hη hsupp hj]

include hη hsupp in
/-- Finite-overlap uniform bound on $\sum_{j \in s} \eta(2^{-j}\xi)^2$. -/
private lemma exists_sum_sq_annular_le (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (s : Finset ℕ) (ξ : ℝ),
      ∑ j ∈ s, (η (((2 : ℝ) ^ j)⁻¹ * ξ)) ^ 2 ≤ L := by
  obtain ⟨M, hM⟩ := (hη.continuous.norm).bounded_above_of_compact_support
    (hasCompactSupport_of_abs_le hsupp).norm
  simp only [norm_norm] at hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (b / a) (one_lt_two (α := ℝ))
  refine ⟨(K : ℝ) * M ^ 2, by positivity, fun s ξ ↦ ?_⟩
  classical
  set t : Finset ℕ := s.filter (fun j ↦ η (((2 : ℝ) ^ j)⁻¹ * ξ) ≠ 0)
  have hsum_eq : ∑ j ∈ s, (η (((2 : ℝ) ^ j)⁻¹ * ξ)) ^ 2 =
      ∑ j ∈ t, (η (((2 : ℝ) ^ j)⁻¹ * ξ)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h0 : η (((2 : ℝ) ^ j)⁻¹ * ξ) = 0 <;> simp [h0]
  rw [hsum_eq]
  have hcard : t.card ≤ K := by
    by_cases hne : t.Nonempty
    · set j₀ : ℕ := t.min' hne
      have hj₀ : j₀ ∈ t := Finset.min'_mem t hne
      have hsub : t ⊆ Finset.Ico j₀ (j₀ + K) := by
        intro j hj
        rw [Finset.mem_Ico]
        refine ⟨Finset.min'_le t j hj, ?_⟩
        have hne_j : η (((2 : ℝ) ^ j)⁻¹ * ξ) ≠ 0 := (Finset.mem_filter.mp hj).2
        have hne_j₀ : η (((2 : ℝ) ^ j₀)⁻¹ * ξ) ≠ 0 := (Finset.mem_filter.mp hj₀).2
        have h1 : a ≤ |((2 : ℝ) ^ j)⁻¹ * ξ| := (hsupp _ hne_j).1
        have h2 : |((2 : ℝ) ^ j₀)⁻¹ * ξ| ≤ b := (hsupp _ hne_j₀).2
        rw [abs_mul, abs_of_pos (by positivity), le_inv_mul_iff₀ (by positivity)] at h1
        rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at h2
        have hpow_le : (2 : ℝ) ^ j * a ≤ (2 : ℝ) ^ j₀ * b := h1.trans h2
        have hj₀_le : j₀ ≤ j := Finset.min'_le t j hj
        have hdiv : (2 : ℝ) ^ (j - j₀) ≤ b / a := by
          rw [le_div_iff₀ ha]
          have hmul : (2 : ℝ) ^ j₀ * ((2 : ℝ) ^ (j - j₀) * a) = (2 : ℝ) ^ j * a := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj₀_le]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
          nlinarith
        have hlt_pow : (2 : ℝ) ^ (j - j₀) < (2 : ℝ) ^ K := hdiv.trans_lt hK
        have hlt_nat : j - j₀ < K := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp hlt_pow
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le K
  calc ∑ j ∈ t, (η (((2 : ℝ) ^ j)⁻¹ * ξ)) ^ 2
      ≤ ∑ _j ∈ t, M ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle : |η (((2 : ℝ) ^ j)⁻¹ * ξ)| ≤ M := by
          simpa [Real.norm_eq_abs] using hM (((2 : ℝ) ^ j)⁻¹ * ξ)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = (t.card : ℝ) * M ^ 2 := by simp
    _ ≤ (K : ℝ) * M ^ 2 := by gcongr

private lemma exists_norm_sum_toLp_annularSymbol_smul_le (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : Finset ℕ,
      ‖∑ j ∈ s, ((annularSymbol η hη hsupp j).toLp ∞ volume •
        (annularSymbol η hη hsupp j).toLp ∞ volume : Lp ℂ ∞ (volume : Measure ℝ))‖ ≤ L := by
  obtain ⟨L, hL0, hL⟩ := exists_sum_sq_annular_le η hη hsupp ha
  refine ⟨L, hL0, fun s ↦ ?_⟩
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal hL0 (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [Lp.coeFn_fun_finsetSum s fun j ↦
      ((annularSymbol η hη hsupp j).toLp ∞ volume •
        (annularSymbol η hη hsupp j).toLp ∞ volume : Lp ℂ ∞ (volume : Measure ℝ)),
    ae_all_iff.2 fun j ↦ Lp.coeFn_lpSMul (r := ∞)
      ((annularSymbol η hη hsupp j).toLp ∞ (volume : Measure ℝ))
      ((annularSymbol η hη hsupp j).toLp ∞ volume),
    ae_all_iff.2 fun j ↦ (annularSymbol η hη hsupp j).coeFn_toLp ∞ (volume : Measure ℝ)]
    with ξ h₁ h₂ h₃
  rw [h₁]
  simp only [h₂, Pi.smul_apply', h₃, annularSymbol_apply, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)]
  simpa [sq] using hL s ξ

private lemma sum_annularBlock_annularBlock (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ∑ j ∈ Finset.range N, annularBlock η hη hsupp j (annularBlock η hη hsupp j F) =
      Lp.fourierMultiplierCLM ℂ (∑ j ∈ Finset.range N,
        ((annularSymbol η hη hsupp j).toLp ∞ volume •
          (annularSymbol η hη hsupp j).toLp ∞ volume : Lp ℂ ∞ (volume : Measure ℝ))) F := by
  simp only [Lp.fourierMultiplierCLM_sum, sum_apply, annularBlock, coe_restrictScalars',
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]

private lemma exists_norm_annularSqFun_apply_le (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)),
      ‖annularSqFun η hη hsupp N F‖ ≤ √L * ‖F‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_sum_toLp_annularSymbol_smul_le η hη hsupp ha
  refine ⟨L, hL0, fun N F ↦ ?_⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hL0, ← real_inner_self_eq_norm_sq, ← adjoint_inner_right,
    adjoint_annularSqFun, annularSqFunAdj_annularSqFun, sum_annularBlock_annularBlock]
  calc inner ℝ F (Lp.fourierMultiplierCLM ℂ _ F)
      ≤ ‖F‖ * ‖Lp.fourierMultiplierCLM ℂ _ F‖ := real_inner_le_norm _ _
    _ ≤ ‖F‖ * (L * ‖F‖) := by
        gcongr
        exact (Lp.norm_fourierMultiplierCLM_apply_le _ F).trans (by gcongr; exact hL _)
    _ = L * ‖F‖ ^ 2 := by ring

private lemma exists_eLpNorm_annularSqFun_le (ha : 0 < a) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)),
      eLpNorm (annularSqFun η hη hsupp N F) p volume ≤ C * eLpNorm F p volume := by
  obtain ⟨B, -, hB⟩ := exists_setIntegral_norm_annularKernel_sub_sub_le η hη hsupp
  obtain ⟨L, -, hL⟩ := exists_norm_annularSqFun_apply_le η hη hsupp ha
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_le_of_hormander (V := ℝ) (H := ℂ)
    (K := lp (fun _ : ℕ ↦ ℂ) 2) (M := ENNReal.ofReal √L) (B := ENNReal.ofReal B)
    (B' := ENNReal.ofReal B) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    hp hp_top
  refine ⟨C, fun N F ↦ hC (annularSqFun η hη hsupp N) (annularSqKernel η hη hsupp N)
    (annularSqKernelAdj η hη hsupp N) ?_
    (stronglyMeasurable_annularSqKernel η hη hsupp N)
    (stronglyMeasurable_annularSqKernelAdj η hη hsupp N)
    (TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le
      (annularKernel η hη hsupp N).integrable (norm_annularSqKernel_sub_le η hη hsupp N) (hB N))
    (TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le
      (annularKernel η hη hsupp N).integrable
      (norm_annularSqKernelAdj_sub_le η hη hsupp N) (hB N))
    (fun g _ _ _ ↦ (ae_annularSqFun_eq_integral η hη hsupp N g).mono fun _ hx _ ↦ hx)
    (fun g _ _ _ ↦ (adjoint_annularSqFun η hη hsupp N) ▸
      (ae_annularSqFunAdj_eq_integral η hη hsupp N g).mono fun _ hx _ ↦ hx)
    F⟩
  rw [← ofReal_norm (annularSqFun η hη hsupp N)]
  exact ENNReal.ofReal_le_ofReal (opNorm_le_bound _ (Real.sqrt_nonneg _) (hL N))

/-- Uniform Euclidean $L^p(\mathbb{R})$ square-function bound for a smooth annular family. -/
private lemma exists_eLpNorm_euclideanAnnularSquare_le (ha : 0 < a) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)),
      eLpNorm (fun x : ℝ ↦
        (∑ j ∈ Finset.range N,
          ‖∫ z : ℝ, (𝓕⁻ (annularSymbol η hη hsupp j)) (x - z) * F z‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤ C * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_annularSqFun_le η hη hsupp ha hp hp_top
  refine ⟨C, fun N F ↦ ?_⟩
  have hmeas : AEMeasurable (fun x : ℝ ↦
      (∑ j ∈ Finset.range N,
        ‖∫ z : ℝ, (𝓕⁻ (annularSymbol η hη hsupp j)) (x - z) * F z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume := by
    have hterm : ∀ j : ℕ, AEMeasurable (fun x : ℝ ↦
        ‖∫ z : ℝ, (𝓕⁻ (annularSymbol η hη hsupp j)) (x - z) * F z‖ₑ ^ 2) volume := fun j ↦
      ((Lp.aestronglyMeasurable (annularBlock η hη hsupp j F)).eNorm.pow_const 2).congr
        ((coeFn_annularBlock η hη hsupp j F).mono fun x hx ↦ by
          change ‖annularBlock η hη hsupp j F x‖ₑ ^ 2 = _
          simp [hx, smul_eq_mul])
    exact (Finset.aemeasurable_fun_sum _ fun j _ ↦ hterm j).pow_const _
  refine (eLpNorm_mono_eNorm_ae hmeas.aestronglyMeasurable ?_).trans (hC N F)
  filter_upwards [coeFn_annularSqFun η hη hsupp N F,
    ae_all_iff.2 fun j ↦ coeFn_annularBlock η hη hsupp j F] with x hx hjx
  rw [hx, eNorm_eq_self, lp.enorm_sum_single]
  refine le_of_eq (congrArg (fun t : ℝ≥0∞ ↦ t ^ (2⁻¹ : ℝ)) (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [hjx j]
  simp [smul_eq_mul]

end EuclideanAnnularSquare

/-! ### De Leeuw Transference to $\mathbb{T}$ -/

/-- Tail $L^1$ integral of a Schwartz function vanishes as the cutoff radius tends to $\infty$. -/
private lemma tendsto_schwartz_tail_lintegral (K : 𝓢(ℝ, ℂ)) :
    Tendsto (fun L : ℕ ↦ ∫⁻ t in {t : ℝ | (L : ℝ) < |t|}, ‖K t‖ₑ) atTop (𝓝 0) := by
  have hreal : Tendsto (fun L : ℕ ↦ ∫ t : ℝ,
      ({t : ℝ | (L : ℝ) < |t|}.indicator (fun u : ℝ ↦ ‖K u‖)) t) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun u : ℝ ↦ ‖K u‖)
      (fun L ↦ K.continuous.norm.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const continuous_abs.measurable))
      K.integrable.norm
      (fun L ↦ Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) u)]
        exact indicator_le_self' (fun _ _ ↦ norm_nonneg _) u)
      (Eventually.of_forall fun u ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈|u|⌉₊ + 1)
        fun L hL ↦ by
          have hnot : ¬((L : ℝ) < |u|) := by
            have h1 : |u| ≤ (⌈|u|⌉₊ : ℝ) := Nat.le_ceil |u|
            have h2 : (⌈|u|⌉₊ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL
            linarith
          simp [indicator_of_notMem, hnot])
  have hconv : ∀ L : ℕ, ∫⁻ t in {t : ℝ | (L : ℝ) < |t|}, ‖K t‖ₑ =
      ENNReal.ofReal (∫ t : ℝ, ({t : ℝ | (L : ℝ) < |t|}.indicator (fun u : ℝ ↦ ‖K u‖)) t) := by
    intro L
    have hmeas : MeasurableSet {t : ℝ | (L : ℝ) < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [integral_indicator hmeas,
      ← ofReal_integral_norm_eq_lintegral_eNorm K.integrable.integrableOn]
  simp_rw [hconv]
  have hof : Tendsto ENNReal.ofReal (𝓝 0) (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto 0
  exact hof.comp hreal

/-- Windowed de Leeuw transference estimate on `[-M, M]` for a bounded periodic profile `f`. -/
private lemma periodicAnnularSquare_window_le {σ : ℕ → 𝓢(ℝ, ℂ)} {p : ℝ≥0∞} {C : ℝ≥0}
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (hC : ∀ (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)),
      eLpNorm (fun x : ℝ ↦
        (∑ j ∈ Finset.range N, ‖∫ z : ℝ, (𝓕⁻ (σ j)) (x - z) * F z‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤ C * eLpNorm F p volume)
    (N : ℕ) {f : UnitAddCircle → ℂ} (hf_top : MemLp f ∞ volume) (L M : ℕ) (hM_pos : 0 < M) :
    eLpNorm (fun x : UnitAddCircle ↦
      (∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (((M + L : ℝ) / M) ^ (1 / p.toReal)) * eLpNorm f p volume +
        (∑ j ∈ Finset.range N,
          ((∫⁻ t in {t : ℝ | (L : ℝ) < |t|}, ‖(𝓕⁻ (σ j)) t‖ₑ) * eLpNorm f ∞ volume) ^ 2) ^
            (2⁻¹ : ℝ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hf_p : MemLp f p volume := hf_top.mono_exponent le_top
  have hf1 : Integrable f volume := (hf_top.mono_exponent le_top).integrable le_rfl
  set K : ℕ → 𝓢(ℝ, ℂ) := fun j ↦ 𝓕⁻ (σ j)
  set S_T : UnitAddCircle → ℝ≥0∞ := fun x ↦
    (∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hST_meas : Measurable S_T :=
    (Finset.measurable_sum _ fun j _ ↦
      ((continuous_periodicSchwartzOp (σ j) f).measurable.eNorm).pow_const 2).pow_const _
  set δ : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ t in {t : ℝ | (L : ℝ) < |t|}, ‖K j t‖ₑ
  set E_L : ℝ≥0∞ := (∑ j ∈ Finset.range N, (δ j * eLpNorm f ∞ volume) ^ 2) ^ (2⁻¹ : ℝ)
  have hδ_ne_top : ∀ j, δ j ≠ ∞ := fun j ↦
    ((setLIntegral_le_lintegral _ _).trans_lt (K j).integrable.2).ne
  have hf_top_ne : eLpNorm f ∞ volume ≠ ∞ := hf_top.ne
  set R : ℕ := M + L
  let F : ℝ → ℂ := (Icc (-(R : ℝ)) (R : ℝ)).indicator (fun z : ℝ ↦ f (z : UnitAddCircle))
  have hF_meas : AEStronglyMeasurable F volume :=
    (hf_top.aestronglyMeasurable.comp_quasiMeasurePreserving
      quasiMeasurePreserving_coe_unitAddCircle).indicator measurableSet_Icc
  have hF_mem2 : MemLp F 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF_meas]
    have hind : ∫⁻ z : ℝ, ‖F z‖ₑ ^ (2 : ℝ≥0∞).toReal =
        ∫⁻ z in Icc (-(R : ℝ)) (R : ℝ), ‖f (z : UnitAddCircle)‖ₑ ^ (2 : ℝ) := by
      rw [ENNReal.toReal_ofNat, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Icc (-(R : ℝ)) (R : ℝ)
      · simp [F, hz]
      · simp [F, hz, ENNReal.zero_rpow_of_pos two_pos]
    rw [hind, lintegral_periodic_Icc_nat R (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ))]
    have hf2 : MemLp f 2 volume := hf_top.mono_exponent le_top
    have hlt2 : ∫⁻ x : UnitAddCircle, ‖f x‖ₑ ^ (2 : ℝ) < ∞ := by
      have h2 : eLpNorm f 2 volume < ∞ := hf2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf2.aestronglyMeasurable, ENNReal.toReal_ofNat] at h2
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h2
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top (by finiteness) hlt2).ne
  have hF_norm_p : eLpNorm F p volume =
      (2 * (R : ℝ≥0∞)) ^ (1 / p.toReal) * eLpNorm f p volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_p.aestronglyMeasurable]
    have hind : ∫⁻ z : ℝ, ‖F z‖ₑ ^ p.toReal =
        ∫⁻ z in Icc (-(R : ℝ)) (R : ℝ), ‖f (z : UnitAddCircle)‖ₑ ^ p.toReal := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Icc (-(R : ℝ)) (R : ℝ)
      · simp [F, hz]
      · simp [F, hz, ENNReal.zero_rpow_of_pos hpr0]
    rw [hind, lintegral_periodic_Icc_nat R (fun x ↦ ‖f x‖ₑ ^ p.toReal),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  set F_L2 : Lp ℂ 2 (volume : Measure ℝ) := hF_mem2.toLp F
  have hF_coe : (F_L2 : ℝ → ℂ) =ᵐ[volume] F := hF_mem2.coeFn_toLp
  have hF_L2_p : eLpNorm F_L2 p volume =
      (2 * (R : ℝ≥0∞)) ^ (1 / p.toReal) * eLpNorm f p volume := by
    rw [eLpNorm_congr_ae hF_coe, hF_norm_p]
  set S_R : ℝ → ℝ≥0∞ := fun x ↦
    (∑ j ∈ Finset.range N, ‖∫ z : ℝ, K j (x - z) * F_L2 z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hae_top : ∀ᵐ z : ℝ, ‖f (z : UnitAddCircle)‖ₑ ≤ eLpNorm f ∞ volume := by
    rw [eLpNorm_exponent_top hf_top.aestronglyMeasurable]
    exact quasiMeasurePreserving_coe_unitAddCircle.ae ae_le_eLpNormEssSup
  have hpt : ∀ x ∈ Icc (-(M : ℝ)) (M : ℝ), S_T (x : UnitAddCircle) ≤ S_R x + E_L := by
    intro x hx
    have hdiff : ∀ j : ℕ, ‖periodicSchwartzOp (σ j) f (x : UnitAddCircle)‖ₑ ≤
        ‖∫ z : ℝ, K j (x - z) * F_L2 z‖ₑ + δ j * eLpNorm f ∞ volume := by
      intro j
      have hint_F : Integrable (fun z : ℝ ↦ K j (x - z) * F_L2 z) volume := by
        simpa [smul_eq_mul] using (K j).integrable_sub_smul one_le_two (Lp.memLp F_L2) x
      have hper_eq : periodicSchwartzOp (σ j) f (x : UnitAddCircle) =
          ∫ z : ℝ, K j (x - z) * f (z : UnitAddCircle) :=
        periodicSchwartzOp_eq_integral_fourierInv (σ j) hf1 x
      have hint_f : Integrable (fun z : ℝ ↦ K j (x - z) * f (z : UnitAddCircle)) volume := by
        have hmeas : AEStronglyMeasurable
            (fun z : ℝ ↦ K j (x - z) * f (z : UnitAddCircle)) volume :=
          ((K j).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (hf_top.aestronglyMeasurable.comp_quasiMeasurePreserving
              quasiMeasurePreserving_coe_unitAddCircle)
        refine ⟨hmeas, ?_⟩
        rw [HasFiniteIntegral]
        calc ∫⁻ z : ℝ, ‖K j (x - z) * f (z : UnitAddCircle)‖ₑ
            ≤ ∫⁻ z : ℝ, ‖K j (x - z)‖ₑ * eLpNorm f ∞ volume :=
              lintegral_mono_ae (hae_top.mono fun z hz ↦ by rw [eNorm_mul]; gcongr)
          _ = (∫⁻ z : ℝ, ‖K j (x - z)‖ₑ) * eLpNorm f ∞ volume :=
              lintegral_mul_const _ ((K j).continuous.comp
                (continuous_const.sub continuous_id)).measurable.eNorm
          _ = (∫⁻ t : ℝ, ‖K j t‖ₑ) * eLpNorm f ∞ volume := by
              congr 1
              exact (Measure.measurePreserving_sub_left volume x).lintegral_comp
                (K j).continuous.measurable.eNorm
          _ < ∞ := ENNReal.mul_lt_top (K j).integrable.2 hf_top
      have hsub_int : periodicSchwartzOp (σ j) f (x : UnitAddCircle) -
          ∫ z : ℝ, K j (x - z) * F_L2 z =
          ∫ z : ℝ, K j (x - z) * (f (z : UnitAddCircle) - F z) := by
        rw [hper_eq, ← integral_sub hint_f hint_F]
        refine integral_congr_ae (hF_coe.mono fun z hz ↦ ?_)
        dsimp only
        rw [hz]
        ring
      have herr : ‖periodicSchwartzOp (σ j) f (x : UnitAddCircle) -
          ∫ z : ℝ, K j (x - z) * F_L2 z‖ₑ ≤ δ j * eLpNorm f ∞ volume := by
        rw [hsub_int]
        have hbound_z : ∀ᵐ z : ℝ, ‖K j (x - z) * (f (z : UnitAddCircle) - F z)‖ₑ ≤
            ({z : ℝ | (R : ℝ) < |z|}.indicator (fun z ↦ ‖K j (x - z)‖ₑ *
              eLpNorm f ∞ volume)) z := hae_top.mono fun z hz ↦ by
          by_cases hzm : z ∈ Icc (-(R : ℝ)) (R : ℝ)
          · simp [F, indicator_of_mem hzm]
          · have hgt : z ∈ {z : ℝ | (R : ℝ) < |z|} := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hzm
              rcases hzm with hlt | hgt
              · exact (lt_neg.mp hlt).trans_le (neg_le_abs z)
              · exact hgt.trans_le (le_abs_self z)
            simp only [F, indicator_of_notMem hzm, sub_zero, indicator_of_mem hgt, eNorm_mul]
            gcongr
        have hsub_set : (fun z : ℝ ↦ x - z) ⁻¹' {t : ℝ | (L : ℝ) < |t|} ⊇
            {z : ℝ | (R : ℝ) < |z|} := by
          intro z hz
          have hx_abs : |x| ≤ (M : ℝ) := abs_le.mpr hx
          have hz_gt : (M : ℝ) + (L : ℝ) < |z| := by simpa [R, Nat.cast_add] using hz
          have htri : |z| - |x| ≤ |x - z| := by
            have h := abs_sub_abs_le_abs_sub z x
            rwa [abs_sub_comm] at h
          change (L : ℝ) < |x - z|
          linarith
        calc ‖∫ z : ℝ, K j (x - z) * (f (z : UnitAddCircle) - F z)‖ₑ
            ≤ ∫⁻ z : ℝ, ‖K j (x - z) * (f (z : UnitAddCircle) - F z)‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ z : ℝ, ({z : ℝ | (R : ℝ) < |z|}.indicator
                (fun z ↦ ‖K j (x - z)‖ₑ * eLpNorm f ∞ volume)) z :=
              lintegral_mono_ae hbound_z
          _ = ∫⁻ z in {z : ℝ | (R : ℝ) < |z|}, ‖K j (x - z)‖ₑ * eLpNorm f ∞ volume :=
              lintegral_indicator (measurableSet_lt measurable_const continuous_abs.measurable) _
          _ ≤ ∫⁻ z in (fun z : ℝ ↦ x - z) ⁻¹' {t : ℝ | (L : ℝ) < |t|},
                ‖K j (x - z)‖ₑ * eLpNorm f ∞ volume :=
              lintegral_mono_set hsub_set
          _ = ∫⁻ t in {t : ℝ | (L : ℝ) < |t|}, ‖K j t‖ₑ * eLpNorm f ∞ volume :=
              MeasurePreserving.setLIntegral_comp_preimage_emb
                (Measure.measurePreserving_sub_left volume x)
                (Homeomorph.subLeft x).measurableEmbedding
                (fun t ↦ ‖K j t‖ₑ * eLpNorm f ∞ volume) _
          _ = δ j * eLpNorm f ∞ volume :=
              lintegral_mul_const _ (K j).continuous.measurable.eNorm
      calc ‖periodicSchwartzOp (σ j) f (x : UnitAddCircle)‖ₑ
          = ‖(∫ z : ℝ, K j (x - z) * F_L2 z) +
              (periodicSchwartzOp (σ j) f (x : UnitAddCircle) -
                ∫ z : ℝ, K j (x - z) * F_L2 z)‖ₑ := by ring_nf
        _ ≤ ‖∫ z : ℝ, K j (x - z) * F_L2 z‖ₑ +
              ‖periodicSchwartzOp (σ j) f (x : UnitAddCircle) -
                ∫ z : ℝ, K j (x - z) * F_L2 z‖ₑ := eNorm_add_le _ _
        _ ≤ ‖∫ z : ℝ, K j (x - z) * F_L2 z‖ₑ + δ j * eLpNorm f ∞ volume := by gcongr
    calc S_T (x : UnitAddCircle)
        ≤ (∑ j ∈ Finset.range N,
            (‖∫ z : ℝ, K j (x - z) * F_L2 z‖ₑ + δ j * eLpNorm f ∞ volume) ^ 2) ^ (2⁻¹ : ℝ) := by
          refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          exact pow_le_pow_left' (hdiff j) 2
      _ ≤ S_R x + E_L :=
          ennreal_sq_sum_rpow_add_le N _ _
            (fun _ _ ↦ eNorm_ne_top)
            (fun j _ ↦ ENNReal.mul_ne_top (hδ_ne_top j) hf_top_ne)
  have hvol_M : (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) Set.univ = 2 * (M : ℝ≥0∞) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    have h2M : (M : ℝ) - -(M : ℝ) = 2 * (M : ℝ) := by ring
    rw [h2M, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hμM_ne : volume.restrict (Icc (-(M : ℝ)) (M : ℝ)) ≠ 0 := by
    intro h0
    have h1 : (2 * (M : ℝ≥0∞)) = 0 := by rw [← hvol_M, h0]; rfl
    exact (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hM_pos.ne')) h1
  have hST_meas_R : AEStronglyMeasurable (fun x : ℝ ↦ S_T (x : UnitAddCircle))
      (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) :=
    (hST_meas.comp AddCircle.measurable_mk').aestronglyMeasurable
  set W : ℝ≥0∞ := (2 * (M : ℝ≥0∞)) ^ (1 / p.toReal)
  have hLHS : eLpNorm (fun x : ℝ ↦ S_T (x : UnitAddCircle)) p
      (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) = W * eLpNorm S_T p volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hST_meas_R,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hST_meas.aestronglyMeasurable,
      lintegral_periodic_Icc_nat M (fun x ↦ ‖S_T x‖ₑ ^ p.toReal),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hconst_E : eLpNorm (fun _ : ℝ ↦ E_L) p (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) =
      E_L * W := by
    rw [eLpNorm_const E_L hp0 hμM_ne, hvol_M, eNorm_eq_self]
  have hmain : W * eLpNorm S_T p volume ≤
      (C : ℝ≥0∞) * ((2 * (R : ℝ≥0∞)) ^ (1 / p.toReal) * eLpNorm f p volume) + E_L * W := by
    rw [← hLHS, ← hconst_E]
    calc eLpNorm (fun x : ℝ ↦ S_T (x : UnitAddCircle)) p
          (volume.restrict (Icc (-(M : ℝ)) (M : ℝ)))
        ≤ eLpNorm (fun x : ℝ ↦ S_R x + E_L) p
            (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) := by
          refine eLpNorm_mono_eNorm_ae hST_meas_R ?_
          exact (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
            simpa [eNorm_eq_self] using hpt x hx
      _ ≤ eLpNorm S_R p (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) +
            eLpNorm (fun _ : ℝ ↦ E_L) p (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) :=
          eLpNorm_add_le hp.le
      _ ≤ eLpNorm S_R p volume +
            eLpNorm (fun _ : ℝ ↦ E_L) p (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ (C : ℝ≥0∞) * eLpNorm F_L2 p volume +
            eLpNorm (fun _ : ℝ ↦ E_L) p (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) := by
          gcongr
          exact hC N F_L2
      _ = (C : ℝ≥0∞) * ((2 * (R : ℝ≥0∞)) ^ (1 / p.toReal) * eLpNorm f p volume) +
            eLpNorm (fun _ : ℝ ↦ E_L) p (volume.restrict (Icc (-(M : ℝ)) (M : ℝ))) := by
          rw [hF_L2_p]
  have hW_pos : W ≠ 0 := by
    have hM_ne : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (mul_ne_zero two_ne_zero hM_ne))
      (by finiteness)).ne'
  have hW_top : W ≠ ∞ := by finiteness
  have hratio : W⁻¹ * (2 * (R : ℝ≥0∞)) ^ (1 / p.toReal) =
      ENNReal.ofReal (((M + L : ℝ) / M) ^ (1 / p.toReal)) := by
    have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have h2R_nn : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
    have hW_ofReal : W = ENNReal.ofReal ((2 * (M : ℝ)) ^ (1 / p.toReal)) := by
      simp only [W]
      rw [← ENNReal.ofReal_rpow_of_pos h2M_pos, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    have hR_ofReal : (2 * (R : ℝ≥0∞)) ^ (1 / p.toReal) =
        ENNReal.ofReal ((2 * (R : ℝ)) ^ (1 / p.toReal)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg h2R_nn (by positivity),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [hW_ofReal, hR_ofReal, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos h2M_pos _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.inv_rpow h2M_pos.le, ← Real.mul_rpow (by positivity) h2R_nn]
    congr 1
    simp only [R, Nat.cast_add]
    field_simp [hM_pos.ne']
  calc eLpNorm S_T p volume
      = W⁻¹ * (W * eLpNorm S_T p volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hW_pos hW_top, one_mul]
    _ ≤ W⁻¹ * ((C : ℝ≥0∞) * ((2 * (R : ℝ≥0∞)) ^ (1 / p.toReal) * eLpNorm f p volume) +
          E_L * W) := by gcongr
    _ = (C : ℝ≥0∞) * (W⁻¹ * (2 * (R : ℝ≥0∞)) ^ (1 / p.toReal)) * eLpNorm f p volume +
          E_L * (W⁻¹ * W) := by ring
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (((M + L : ℝ) / M) ^ (1 / p.toReal)) *
          eLpNorm f p volume + E_L := by
        rw [hratio, ENNReal.inv_mul_cancel hW_pos hW_top, mul_one]

/-- Periodic square-function bound for bounded profiles `f ∈ L^∞(𝕋)` via limits `M → ∞` and
`L → ∞`. -/
private lemma periodicAnnularSquare_bounded_le {σ : ℕ → 𝓢(ℝ, ℂ)} {p : ℝ≥0∞} {C : ℝ≥0}
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (hC : ∀ (N : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)),
      eLpNorm (fun x : ℝ ↦
        (∑ j ∈ Finset.range N, ‖∫ z : ℝ, (𝓕⁻ (σ j)) (x - z) * F z‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤ C * eLpNorm F p volume)
    (N : ℕ) {f : UnitAddCircle → ℂ} (hf_top : MemLp f ∞ volume) :
    eLpNorm (fun x : UnitAddCircle ↦
      (∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      C * eLpNorm f p volume := by
  have hf_p : MemLp f p volume := hf_top.mono_exponent le_top
  set S_T : UnitAddCircle → ℝ≥0∞ := fun x ↦
    (∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  set δ : ℕ → ℕ → ℝ≥0∞ := fun j L ↦ ∫⁻ t in {t : ℝ | (L : ℝ) < |t|}, ‖(𝓕⁻ (σ j)) t‖ₑ
  set E : ℕ → ℝ≥0∞ := fun L ↦
    (∑ j ∈ Finset.range N, (δ j L * eLpNorm f ∞ volume) ^ 2) ^ (2⁻¹ : ℝ)
  have hL_bound : ∀ L : ℕ, eLpNorm S_T p volume ≤ (C : ℝ≥0∞) * eLpNorm f p volume + E L := by
    intro L
    have hrat_lim :
        Tendsto (fun M : ℕ ↦ ((M + L : ℝ) / (M : ℝ)) ^ (1 / p.toReal)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) + (L : ℝ) / (M : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      have h2 : Tendsto (fun M : ℕ ↦ (M + L : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
        refine h1.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hM_ne]
      have hcont : Tendsto (fun t : ℝ ↦ t ^ (1 / p.toReal)) (𝓝 1) (𝓝 1) := by
        simpa [Real.one_rpow] using
          (Real.continuousAt_rpow_const 1 (1 / p.toReal) (Or.inl one_ne_zero)).tendsto
      exact (hcont.comp h2).congr (fun _ ↦ rfl)
    have hof : Tendsto (fun M : ℕ ↦
        ENNReal.ofReal (((M + L : ℝ) / (M : ℝ)) ^ (1 / p.toReal))) atTop (𝓝 1) := by
      have h1 : Tendsto ENNReal.ofReal (𝓝 1) (𝓝 1) := by
        simpa [ENNReal.ofReal_one] using ENNReal.continuous_ofReal.tendsto 1
      exact (h1.comp hrat_lim).congr (fun _ ↦ rfl)
    have hmul1 : Tendsto (fun M : ℕ ↦
        (C : ℝ≥0∞) * ENNReal.ofReal (((M + L : ℝ) / (M : ℝ)) ^ (1 / p.toReal)))
        atTop (𝓝 (C : ℝ≥0∞)) := by
      simpa using ENNReal.Tendsto.const_mul hof (Or.inr ENNReal.coe_ne_top)
    have hmul2 : Tendsto (fun M : ℕ ↦
        (C : ℝ≥0∞) * ENNReal.ofReal (((M + L : ℝ) / (M : ℝ)) ^ (1 / p.toReal)) *
          eLpNorm f p volume)
        atTop (𝓝 ((C : ℝ≥0∞) * eLpNorm f p volume)) :=
      ENNReal.Tendsto.mul_const hmul1 (Or.inr hf_p.ne)
    exact ge_of_tendsto (hmul2.add tendsto_const_nhds)
      (eventually_atTop.mpr ⟨1, fun M hM ↦
        periodicAnnularSquare_window_le hp hp_top hC N hf_top L M hM⟩)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hterm : ∀ j : ℕ, Tendsto (fun L : ℕ ↦ (δ j L * eLpNorm f ∞ volume) ^ 2) atTop (𝓝 0) := by
      intro j
      have h1 : Tendsto (fun L : ℕ ↦ δ j L * eLpNorm f ∞ volume) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const (tendsto_schwartz_tail_lintegral (𝓕⁻ (σ j)))
          (Or.inr hf_top.ne)
      have h2 : Tendsto (fun L : ℕ ↦ (δ j L * eLpNorm f ∞ volume) *
          (δ j L * eLpNorm f ∞ volume)) atTop (𝓝 (0 * 0)) :=
        ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) h1 (Or.inr ENNReal.zero_ne_top)
      simpa [sq] using h2
    have hsum_lim : ∀ n : ℕ, Tendsto (fun L : ℕ ↦
        ∑ j ∈ Finset.range n, (δ j L * eLpNorm f ∞ volume) ^ 2) atTop (𝓝 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        simpa using ih.add (hterm n)
    have hrpow : Tendsto (fun a : ℝ≥0∞ ↦ a ^ (2⁻¹ : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using
        (ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0
    exact (hrpow.comp (hsum_lim N)).congr (fun _ ↦ rfl)
  have hlim : Tendsto (fun L : ℕ ↦ (C : ℝ≥0∞) * eLpNorm f p volume + E L) atTop
      (𝓝 ((C : ℝ≥0∞) * eLpNorm f p volume)) := by
    simpa using tendsto_const_nhds.add hE_lim
  exact ge_of_tendsto hlim (Eventually.of_forall hL_bound)

/-- **Periodic annular square-function inequality on $\mathbb{T}$**: for every smooth real-valued
annular profile $\eta$ supported in $0 < a \le |\xi| \le b$ and every $1 < p < \infty$, there
exists $C \in \mathbb{R}_{\ge 0}$ such that for all $N \in \mathbb{N}$ and
$f \in L^p(\mathbb{T}, \mathbb{C})$,
$\|\bigl(\sum_{j < N} |T_{\eta(2^{-j}\cdot)} f|^2\bigr)^{1/2}\|_{L^p(\mathbb{T})} \le
C \|f\|_{L^p(\mathbb{T})}$. -/
theorem exists_eLpNorm_periodicAnnularSquare_le (η : ℝ → ℝ) {a b : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hsupp : ∀ ξ : ℝ, η ξ ≠ 0 → a ≤ |ξ| ∧ |ξ| ≤ b)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (f : UnitAddCircle → ℂ), MemLp f p volume →
      eLpNorm (fun x : UnitAddCircle ↦
        (∑ j ∈ Finset.range N,
          ‖periodicSchwartzOp (annularSymbol η hη hsupp j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_euclideanAnnularSquare_le η hη hsupp ha hp hp_top
  refine ⟨C, fun N f hf ↦ ?_⟩
  set σ : ℕ → 𝓢(ℝ, ℂ) := annularSymbol η hη hsupp
  set S_N : (UnitAddCircle → ℂ) → UnitAddCircle → ℝ≥0∞ := fun u x ↦
    (∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hf1 : Integrable f volume := (hf.mono_exponent hp.le).integrable le_rfl
  set M_N : ℝ≥0∞ := ∑ j ∈ Finset.range N, ∫⁻ t : ℝ, ‖(𝓕⁻ (σ j)) t‖ₑ
  have hMN_lt : M_N < ∞ := ENNReal.sum_lt_top.mpr fun j _ ↦ (𝓕⁻ (σ j)).integrable.2
  have hS_meas : ∀ u : UnitAddCircle → ℂ, Measurable (S_N u) := fun u ↦
    (Finset.measurable_sum _ fun j _ ↦
      ((continuous_periodicSchwartzOp (σ j) u).measurable.eNorm).pow_const 2).pow_const _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set D : ℝ≥0∞ := (C : ℝ≥0∞) + M_N + 1
  have hD_pos : 0 < D := by simp [D]
  have hD_top : D ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hMN_lt.ne⟩,
      ENNReal.one_ne_top⟩
  set η_eps : ℝ≥0∞ := (ε : ℝ≥0∞) / D
  have hη_ne : η_eps ≠ 0 :=
    (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') hD_top).ne'
  obtain ⟨g, hfg_lt, hg_p⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp_top hη_ne
  let g' : UnitAddCircle → ℂ := g
  have hg_top : MemLp g' ∞ volume := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x : UnitAddCircle, ‖g' x‖ ≤ B := by
      refine ⟨∑ y ∈ g.range, ‖y‖, fun x ↦ ?_⟩
      exact Finset.single_le_sum (f := fun y : ℂ ↦ ‖y‖) (fun _ _ ↦ norm_nonneg _)
        (g.mem_range_self x)
    exact MemLp.of_bound g.aestronglyMeasurable B (Eventually.of_forall hB)
  have hg1 : Integrable g' volume := (hg_p.mono_exponent hp.le).integrable le_rfl
  have hfg_p : MemLp (f - g') p volume := hf.sub hg_p
  have hpt : ∀ x : UnitAddCircle, S_N f x ≤
      S_N g' x + ∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ := by
    intro x
    have htri : ∀ j : ℕ, ‖periodicSchwartzOp (σ j) f x‖ₑ ≤
        ‖periodicSchwartzOp (σ j) g' x‖ₑ + ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ := fun j ↦ by
      have hdecomp : periodicSchwartzOp (σ j) f x =
          periodicSchwartzOp (σ j) g' x + periodicSchwartzOp (σ j) (f - g') x := by
        rw [periodicSchwartzOp_sub_fun (σ j) hf1 hg1 x]
        ring
      rw [hdecomp]
      exact eNorm_add_le _ _
    calc S_N f x
        ≤ (∑ j ∈ Finset.range N,
            (‖periodicSchwartzOp (σ j) g' x‖ₑ + ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ) ^ 2) ^
              (2⁻¹ : ℝ) := by
          refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          exact pow_le_pow_left' (htri j) 2
      _ ≤ S_N g' x + S_N (f - g') x :=
          ennreal_sq_sum_rpow_add_le N _ _ (fun _ _ ↦ eNorm_ne_top) (fun _ _ ↦ eNorm_ne_top)
      _ ≤ S_N g' x + ∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ := by
          gcongr
          exact ennreal_sq_sum_rpow_le_sum N _ (fun _ _ ↦ eNorm_ne_top)
  have hsum_lp : eLpNorm (fun x : UnitAddCircle ↦
      ∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ) p volume ≤
      M_N * eLpNorm (f - g') p volume := by
    calc eLpNorm (fun x : UnitAddCircle ↦
          ∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ) p volume
        ≤ ∑ j ∈ Finset.range N,
            eLpNorm (fun x : UnitAddCircle ↦ ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ) p volume := by
          rw [show (fun x : UnitAddCircle ↦
              ∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ) =
              ∑ j ∈ Finset.range N, fun x ↦ ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ by
                ext x; simp]
          exact eLpNorm_sum_le hp.le
      _ = ∑ j ∈ Finset.range N, eLpNorm (periodicSchwartzOp (σ j) (f - g')) p volume := by
          refine Finset.sum_congr rfl fun j _ ↦
            eLpNorm_eNorm _ (continuous_periodicSchwartzOp (σ j) (f - g')).aestronglyMeasurable
      _ ≤ ∑ j ∈ Finset.range N, (∫⁻ t : ℝ, ‖(𝓕⁻ (σ j)) t‖ₑ) * eLpNorm (f - g') p volume :=
          Finset.sum_le_sum fun j _ ↦ eLpNorm_periodicSchwartzOp_le (σ j) hp.le hfg_p
      _ = M_N * eLpNorm (f - g') p volume := (Finset.sum_mul _ _ _).symm
  have hg_le : eLpNorm g' p volume ≤ eLpNorm f p volume + eLpNorm (f - g') p volume := by
    have heq : g' = f + (-(f - g')) := by ext x; simp
    calc eLpNorm g' p volume
        = eLpNorm (f + (-(f - g'))) p volume := by rw [← heq]
      _ ≤ eLpNorm f p volume + eLpNorm (-(f - g')) p volume := eLpNorm_add_le hp.le
      _ = eLpNorm f p volume + eLpNorm (f - g') p volume := by rw [eLpNorm_neg]
  calc eLpNorm (S_N f) p volume
      ≤ eLpNorm (fun x : UnitAddCircle ↦
          S_N g' x + ∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ) p volume :=
        eLpNorm_mono_eNorm (hS_meas f).aestronglyMeasurable fun x ↦ by
          simpa [eNorm_eq_self] using hpt x
    _ ≤ eLpNorm (S_N g') p volume + eLpNorm (fun x : UnitAddCircle ↦
          ∑ j ∈ Finset.range N, ‖periodicSchwartzOp (σ j) (f - g') x‖ₑ) p volume :=
        eLpNorm_add_le hp.le
    _ ≤ (C : ℝ≥0∞) * eLpNorm g' p volume + M_N * eLpNorm (f - g') p volume :=
        add_le_add (periodicAnnularSquare_bounded_le hp hp_top hC N hg_top) hsum_lp
    _ ≤ (C : ℝ≥0∞) * (eLpNorm f p volume + eLpNorm (f - g') p volume) +
          M_N * eLpNorm (f - g') p volume := by gcongr
    _ = (C : ℝ≥0∞) * eLpNorm f p volume + ((C : ℝ≥0∞) + M_N) * eLpNorm (f - g') p volume := by ring
    _ ≤ (C : ℝ≥0∞) * eLpNorm f p volume + D * η_eps :=
        add_le_add le_rfl (mul_le_mul' le_self_add hfg_lt.le)
    _ = (C : ℝ≥0∞) * eLpNorm f p volume + (ε : ℝ≥0∞) := by
        rw [ENNReal.mul_div_cancel hD_pos.ne' hD_top]

/-! ### Fractional-Laplacian Weighted Littlewood–Paley Square Functions -/

/-- Smooth real-valued annularly supported weighted Littlewood–Paley profile
$\eta_t(\xi) = (2\pi |\xi|)^t \psi_1(\xi)$ for any real order $t \in \mathbb{R}$. -/
noncomputable def weightedDyadicFun (t : ℝ) (ξ : ℝ) : ℝ :=
  (2 * Real.pi * |ξ|) ^ t * dyadicBump.inhomogeneousLittlewoodPaley 1 ξ

/-- Pointwise evaluation formula for `weightedDyadicFun`. -/
@[simp] lemma weightedDyadicFun_apply (t : ℝ) (ξ : ℝ) :
    weightedDyadicFun t ξ =
      (2 * Real.pi * |ξ|) ^ t * dyadicBump.inhomogeneousLittlewoodPaley 1 ξ := rfl

/-- Annular support containment of `weightedDyadicFun t`: nonzero only on
$1/2 \le |\xi| \le 3/2$. -/
lemma support_weightedDyadicFun (t : ℝ) (ξ : ℝ) (hξ : weightedDyadicFun t ξ ≠ 0) :
    (1 / 2 : ℝ) ≤ |ξ| ∧ |ξ| ≤ 3 / 2 := by
  have hψ : dyadicBump.inhomogeneousLittlewoodPaley 1 ξ ≠ 0 :=
    right_ne_zero_of_mul hξ
  constructor
  · by_contra hlt
    push Not at hlt
    have h0 := dyadicBump.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (j := 0) (ξ := ξ)
      (by simpa [Real.norm_eq_abs, dyadicBump_rIn] using hlt.le)
    exact hψ h0
  · by_contra hgt
    push Not at hgt
    have h0 := dyadicBump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (j := 1) (ξ := ξ)
      (by
        rw [Real.norm_eq_abs, pow_one, dyadicBump_rOut]
        linarith)
    exact hψ h0

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `weightedDyadicFun t` for every $t \in \mathbb{R}$. -/
lemma contDiff_weightedDyadicFun (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (weightedDyadicFun t) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hsmall : |ξ| < 1 / 2
  · have hmem : ball (0 : ℝ) (1 / 2) ∈ 𝓝 ξ :=
      isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hsmall)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun x hx ↦ ?_)
    have hle : |x| ≤ 1 / 2 := (by simpa [Metric.mem_ball, Real.dist_eq] using hx : |x| < 1 / 2).le
    have h0 := dyadicBump.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (j := 0) (ξ := x)
      (by simpa [Real.norm_eq_abs, dyadicBump_rIn] using hle)
    simp [weightedDyadicFun_apply, h0]
  · push Not at hsmall
    have hne : ξ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hsmall; norm_num at hsmall
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmem : Iio (0 : ℝ) ∈ 𝓝 ξ := isOpen_Iio.mem_nhds hneg
      have hne_neg : 2 * Real.pi * (-ξ) ≠ 0 := mul_ne_zero (by positivity) (neg_ne_zero.mpr hneg.ne)
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun x : ℝ ↦ (2 * Real.pi * (-x)) ^ t * dyadicBump.inhomogeneousLittlewoodPaley 1 x) ξ :=
        ((contDiffAt_const.mul contDiffAt_id.neg).rpow_const_of_ne hne_neg).mul
          (dyadicBump.contDiff_inhomogeneousLittlewoodPaley (n := ⊤) 1).contDiffAt
      refine hcd.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun x hx ↦ ?_)
      simp [weightedDyadicFun_apply, abs_of_neg hx]
    · have hmem : Ioi (0 : ℝ) ∈ 𝓝 ξ := isOpen_Ioi.mem_nhds hpos
      have hne_pos : 2 * Real.pi * ξ ≠ 0 := mul_ne_zero (by positivity) hpos.ne'
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun x : ℝ ↦ (2 * Real.pi * x) ^ t * dyadicBump.inhomogeneousLittlewoodPaley 1 x) ξ :=
        ((contDiffAt_const.mul contDiffAt_id).rpow_const_of_ne hne_pos).mul
          (dyadicBump.contDiff_inhomogeneousLittlewoodPaley (n := ⊤) 1).contDiffAt
      refine hcd.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun x hx ↦ ?_)
      simp [weightedDyadicFun_apply, abs_of_pos hx]

/-- Dyadically rescaled weighted Littlewood–Paley Schwartz symbol
$\sigma_{t, j}(\xi) = \eta_t(2^{-j}\xi)$. -/
noncomputable def weightedDyadicSymbol (t : ℝ) (j : ℕ) : 𝓢(ℝ, ℂ) :=
  annularSymbol (weightedDyadicFun t) (contDiff_weightedDyadicFun t) (support_weightedDyadicFun t) j

/-- Pointwise evaluation formula for `weightedDyadicSymbol`. -/
@[simp] lemma weightedDyadicSymbol_apply (t : ℝ) (j : ℕ) (ξ : ℝ) :
    weightedDyadicSymbol t j ξ = (weightedDyadicFun t (((2 : ℝ) ^ j)⁻¹ * ξ) : ℂ) :=
  annularSymbol_apply _ _ _ j ξ

/-- Exact integer-frequency factorization of `weightedDyadicSymbol`:
$\sigma_{t, j}(k) = 2^{-jt} (2\pi|k|)^t \psi_{j+1}(k)$. -/
lemma weightedDyadicSymbol_int_eq (t : ℝ) (j : ℕ) (k : ℤ) :
    weightedDyadicSymbol t j (k : ℝ) =
      ((((2 : ℝ) ^ j) ^ (-t) : ℝ) : ℂ) * (fracLaplacianSymbol t k : ℂ) *
        dyadicBlockSymbol (j + 1) (k : ℝ) := by
  rw [weightedDyadicSymbol_apply, weightedDyadicFun_apply, dyadicBlockSymbol_apply,
    fracLaplacianSymbol_apply]
  have hpsi : dyadicBump.inhomogeneousLittlewoodPaley 1 (((2 : ℝ) ^ j)⁻¹ * (k : ℝ)) =
      dyadicBump.inhomogeneousLittlewoodPaley (j + 1) (k : ℝ) :=
    (dyadicBump.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j (k : ℝ)).symm
  rw [hpsi]
  have habs : 2 * Real.pi * |((2 : ℝ) ^ j)⁻¹ * (k : ℝ)| =
      ((2 : ℝ) ^ j)⁻¹ * (2 * Real.pi * |(k : ℝ)|) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    ring
  rw [habs, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  push_cast
  ring

/-- Exact spectral cancellation between the negatively weighted annular multiplier and
$\Lambda_h^s$: for every $g \in \mathcal{D}(\Lambda_h^s)$ and $j \in \mathbb{N}$,
$T_{\sigma_{-s, j}}(\Lambda_h^s g) = 2^{js} \Delta_{j+1} g$ everywhere on $\mathbb{T}$. -/
theorem periodicSchwartzOp_weightedDyadicSymbol_neg_fracLaplacian {s : ℝ} (j : ℕ)
    {g : UnitAddCircle → ℝ}
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g)
    (x : UnitAddCircle) :
    periodicSchwartzOp (weightedDyadicSymbol (-s) j)
        (fun z ↦ (circleFracLaplacian s g z : ℂ)) x =
      ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) *
        periodicSchwartzOp (dyadicBlockSymbol (j + 1)) (fun z ↦ (g z : ℂ)) x := by
  simp only [periodicSchwartzOp_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [weightedDyadicSymbol_int_eq (-s) j k, neg_neg]
  have hfc : fourierCoeff (T := 1) (fun z : UnitAddCircle ↦ (circleFracLaplacian s g z : ℂ)) k =
      (fracLaplacianSymbol s k : ℂ) * fourierCoeff (T := 1) (fun z ↦ (g z : ℂ)) k := by
    rw [← circleFourierCoeff_def, ← circleFourierCoeff_def, circleFracLaplacian_def]
    exact circleFourierCoeff_circleMultiplier (fracLaplacianSymbol_conj_symm s) hdom k
  rw [hfc]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hcancel : (fracLaplacianSymbol (-s) k : ℂ) * (fracLaplacianSymbol s k : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, fracLaplacianSymbol_mul_of_ne_zero (-s) s hk, neg_add_cancel,
        fracLaplacianSymbol_zero_order, Complex.ofReal_one]
    calc ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) * (fracLaplacianSymbol (-s) k : ℂ) *
          dyadicBlockSymbol (j + 1) (k : ℝ) *
          ((fracLaplacianSymbol s k : ℂ) * fourierCoeff (T := 1) (fun z ↦ (g z : ℂ)) k) *
          fourier (T := 1) k x
        = ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) *
            ((fracLaplacianSymbol (-s) k : ℂ) * (fracLaplacianSymbol s k : ℂ)) *
            (dyadicBlockSymbol (j + 1) (k : ℝ) *
              fourierCoeff (T := 1) (fun z ↦ (g z : ℂ)) k * fourier (T := 1) k x) := by ring
      _ = ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) *
            (dyadicBlockSymbol (j + 1) (k : ℝ) *
              fourierCoeff (T := 1) (fun z ↦ (g z : ℂ)) k * fourier (T := 1) k x) := by
          rw [hcancel, mul_one]

/-- **Weighted Littlewood–Paley square-function inequality on $\mathbb{T}$**: for every real weight
$t \in \mathbb{R}$ and every $1 < p < \infty$, there exists $C \in \mathbb{R}_{\ge 0}$ such that
for all $N \in \mathbb{N}$ and $f \in L^p(\mathbb{T}, \mathbb{C})$,
$\|\bigl(\sum_{j < N} |T_{\sigma_{t, j}} f|^2\bigr)^{1/2}\|_{L^p(\mathbb{T})} \le
C \|f\|_{L^p(\mathbb{T})}$. -/
theorem exists_eLpNorm_weightedDyadicSquare_le (t : ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (f : UnitAddCircle → ℂ), MemLp f p volume →
      eLpNorm (fun x : UnitAddCircle ↦
        (∑ j ∈ Finset.range N,
          ‖periodicSchwartzOp (weightedDyadicSymbol t j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume :=
  exists_eLpNorm_periodicAnnularSquare_le (weightedDyadicFun t) (by norm_num)
    (contDiff_weightedDyadicFun t) (support_weightedDyadicFun t) hp hp_top

end FractionalPrimitiveEquations
