module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Fractional
public import PaperLib.Analysis.Sobolev.PeriodicBox.Regularity

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Coordinate Derivatives, 2D Skew-Symmetric Advection, and Ladyzhenskaya Inequality

Extends `PeriodicBox.Fractional`, `PeriodicBox.Regularity`, and `PeriodicCalculus` on
`PeriodicBoxSobolev L s` with:
1. `partialDeriv` extensions (`opNorm`, `conj`, `spectralProj*`, `fracLaplacian`,
   `eval_partialDeriv*`), `partialDerivL2` (`Hˢ → H⁰`), `H⁰` IBP, and `∑ j, ‖∂_j u‖₀² = ‖Λ u‖₀²`.
2. 2D `perpGradAdvect` (`r > 2`) and `perpGradAdvectL2`: bilinearity, antisymmetry, Parseval,
   skew-symmetry, 2D `β = 0` IBP, and `L^∞`–`L²`/`ℓ¹`–`L²` trilinear bounds.
3. 2D periodic Ladyzhenskaya inequality on `boxDomain a b` (`9` in `L⁴`, `3` in `L²·Λ`) for
   `s > 2` and `1 ≤ s`.
-/

public section
noncomputable section

open Filter MeasureTheory Topology PaperLib.PeriodicBox
open scoped ENNReal InnerProductSpace DiscreteConvolution

namespace PeriodicBox

/-! ### Private Helpers -/

private theorem memℓp_of_forall_adv {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {c : (Fin d → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖c k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ normWeight L t k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (normWeight_nonneg _ _ _),
    Real.norm_of_nonneg hC]; exact h k
private theorem norm_le_of_forall_adv {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {v : PeriodicBoxSobolev L t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖v.coeff k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hs {r : ℝ} (w : PeriodicBoxSobolev L r) :
      HasSum (fun k ↦ (normWeight L r k * ‖w.coeff k‖) ^ 2) (‖w‖ ^ 2) := by
    convert hasSum_norm_sq w using 2 with k; rw [mul_pow, normWeight_sq]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by
    rw [mul_pow]; refine hasSum_le (fun k ↦ ?_) (hs v) ((hs u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)) (h k) 2)
private theorem conj_sub_adv {d : ℕ} {L : Fin d → ℝ} {s : ℝ} (u v : PeriodicBoxSobolev L s) :
    conj (u - v) = conj u - conj v := by ext k; simp
private theorem norm_coeff_le_inv_sqrt_boxVol {d : ℕ} {L : Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    ‖v.coeff k‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖v‖ := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L)), ← mul_one (Real.sqrt (boxVol L))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_sobolevWeight L hs _)
    (Real.sqrt_nonneg _)) (norm_nonneg _)).trans
    (by simpa only [normWeight_def] using norm_coeff_le v k)
private theorem summable_coeff_mul_sub_adv {d : ℕ} {L : Fin d → ℝ} {s₁ s₂ : ℝ}
    (hs₁ : (d : ℝ) / 2 < s₁) (hs₂ : 0 ≤ s₂) (u : PeriodicBoxSobolev L s₁)
    (v : PeriodicBoxSobolev L s₂) (k : Fin d → ℤ) :
    Summable fun m ↦ u.coeff m * v.coeff (k - m) :=
  ((summable_norm_coeff hs₁ u).mul_right _).of_norm_bounded fun m ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le_inv_sqrt_boxVol hs₂ v (k - m)) (norm_nonneg _)
private theorem fin2_cauchy_schwarz (a₀ a₁ b₀ b₁ : ℝ) :
    a₀ * b₀ + a₁ * b₁ ≤ Real.sqrt (a₀ ^ 2 + a₁ ^ 2) * Real.sqrt (b₀ ^ 2 + b₁ ^ 2) := by
  have hsq : (|a₀| * |b₀| + |a₁| * |b₁|) ^ 2 ≤ (a₀ ^ 2 + a₁ ^ 2) * (b₀ ^ 2 + b₁ ^ 2) := by
    nlinarith [sq_nonneg (|a₀| * |b₁| - |a₁| * |b₀|), sq_abs a₀, sq_abs a₁, sq_abs b₀, sq_abs b₁]
  rw [← Real.sqrt_mul (by positivity)]
  exact (add_le_add ((le_abs_self _).trans_eq (abs_mul _ _))
    ((le_abs_self _).trans_eq (abs_mul _ _))).trans (Real.le_sqrt_of_sq_le hsq)

/-! ### 1. Coordinate Partial Derivatives -/

section CoordinateDerivatives
variable {d : ℕ}

theorem opNorm_partialDeriv_le (L : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    ‖partialDeriv L j s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    (norm_partialDeriv_le L j s u).trans_eq (one_mul _).symm

/-- The `H⁰`-valued coordinate partial derivative
`∂_j : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L 0` for `1 ≤ s`. -/
def partialDerivL2 (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L 0 :=
  (inclusion (by linarith : (0 : ℝ) ≤ s - 1)).comp
    ((partialDeriv L j (s - 1)).comp (inclusion (by linarith : s - 1 + 1 ≤ s)))

theorem partialDerivL2_def (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) : (partialDerivL2 L hs j u).coeff =
    fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k := by ext k; simp [partialDerivL2]
@[simp] theorem partialDerivL2_coeff (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) : (partialDerivL2 L hs j u).coeff k =
    Complex.I * (freq L k j : ℂ) * u.coeff k := by simp [partialDerivL2]
theorem partialDerivL2_eq_inclusion (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) : partialDerivL2 L hs j u =
    inclusion (by linarith : (0 : ℝ) ≤ s - 1)
      (partialDeriv L j (s - 1) (inclusion (by linarith : s - 1 + 1 ≤ s) u)) := by rfl
theorem opNorm_partialDerivL2_le (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d) :
    ‖partialDerivL2 L hs j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
  rw [one_mul, partialDerivL2_eq_inclusion]
  exact (norm_inclusion_le _ _).trans
    ((norm_partialDeriv_le L j (s - 1) _).trans (norm_inclusion_le _ _))
theorem norm_partialDerivL2_le (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) : ‖partialDerivL2 L hs j u‖ ≤ ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_of_le_one_left (norm_nonneg _) (opNorm_partialDerivL2_le L hs j))
theorem partialDeriv_conj (L : Fin d → ℝ) (j : Fin d) (s : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L j s (conj u) = conj (partialDeriv L j s u) := by ext k; simp
theorem partialDerivL2_conj (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) :
    partialDerivL2 L hs j (conj u) = conj (partialDerivL2 L hs j u) := by ext k; simp
theorem isZeroMean_partialDerivL2 (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) : IsZeroMean (partialDerivL2 L hs j u) := by
  simp [isZeroMean_iff]
theorem IsReal.partialDerivL2 (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    {u : PeriodicBoxSobolev L s} (hu : IsReal u) :
    IsReal (partialDerivL2 L hs j u) := ((hu.inclusion _).partialDeriv).inclusion _
theorem partialDerivL2_comp_inclusion (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (hr : 1 ≤ r)
    (j : Fin d) (u : PeriodicBoxSobolev L s) :
    partialDerivL2 L hr j (inclusion h u) = partialDerivL2 L (hr.trans h) j u := by ext k; simp
theorem partialDeriv_comm_spectralProj (L : Fin d → ℝ) (j : Fin d) (s κ : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L j s (spectralProj L (s + 1) κ u) =
      spectralProj L s κ (partialDeriv L j s u) := by
  ext k; simp only [partialDeriv_coeff, spectralProj_coeff]; split_ifs <;> simp
theorem partialDeriv_comm_spectralProjCompl (L : Fin d → ℝ) (j : Fin d) (s κ : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L j s (spectralProjCompl L (s + 1) κ u) =
      spectralProjCompl L s κ (partialDeriv L j s u) := by
  ext k; simp only [partialDeriv_coeff, spectralProjCompl_coeff]; split_ifs <;> simp
theorem partialDerivL2_comm_spectralProj (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (κ : ℝ) (j : Fin d)
    (u : PeriodicBoxSobolev L s) : partialDerivL2 L hs j (spectralProj L s κ u) =
      spectralProj L 0 κ (partialDerivL2 L hs j u) := by
  ext k; simp only [partialDerivL2_coeff, spectralProj_coeff]; split_ifs <;> simp
theorem partialDerivL2_comm_spectralProjCompl (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s) (κ : ℝ)
    (j : Fin d) (u : PeriodicBoxSobolev L s) : partialDerivL2 L hs j (spectralProjCompl L s κ u) =
      spectralProjCompl L 0 κ (partialDerivL2 L hs j u) := by
  ext k; simp only [partialDerivL2_coeff, spectralProjCompl_coeff]; split_ifs <;> simp
theorem partialDeriv_comm_fracLaplacian (L : Fin d → ℝ) (j : Fin d) (s σ : ℝ)
    (u : PeriodicBoxSobolev L (s + 1)) :
    fracLaplacian L s σ (partialDeriv L j s u) = partialDeriv L j (s - σ)
      (inclusion (by linarith : s - σ + 1 ≤ s + 1 - σ) (fracLaplacian L (s + 1) σ u)) := by
  ext k; simp only [fracLaplacian_coeff, partialDeriv_coeff, inclusion_coeff]; ring
theorem partialDerivL2_comm_fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (j : Fin d) (u : PeriodicBoxSobolev L (s + 1)) :
    fracLaplacianL2 L σ hσ (partialDeriv L j s u) =
      partialDerivL2 L (by linarith : 1 ≤ s + 1 - σ) j (fracLaplacian L (s + 1) σ u) := by
  ext k; simp only [fracLaplacianL2_coeff, partialDeriv_coeff, partialDerivL2_coeff,
    fracLaplacian_coeff]; ring

/-- Compatibility of `partialDeriv` with the classical coordinate derivative of `eval a b u`. -/
theorem eval_partialDeriv (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) (j : Fin d)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) (s + 1)) (x : Fin d → ℝ) :
    eval a b (partialDeriv (fun i ↦ b i - a i) j s u) x =
      deriv (fun t ↦ eval a b u (Function.update x j t)) (x j) := by
  rw [deriv_eval_update a b (by linarith : (d : ℝ) / 2 + 1 < s + 1) u x j, eval_def]
  exact tsum_congr fun k ↦ by rw [partialDeriv_coeff]; ring

/-- Compatibility of `partialDeriv` with `fderiv ℝ (eval a b u) x (Pi.single j 1)`. -/
theorem eval_partialDeriv_eq_fderiv (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (j : Fin d) (u : PeriodicBoxSobolev (fun i ↦ b i - a i) (s + 1)) (x : Fin d → ℝ) :
    eval a b (partialDeriv (fun i ↦ b i - a i) j s u) x =
      fderiv ℝ (eval a b u) x (Pi.single j 1) := by
  rw [fderiv_eval_apply a b (by linarith : (d : ℝ) / 2 + 1 < s + 1) u x (Pi.single j 1),
    eval_def]
  exact tsum_congr fun k ↦ by rw [fderiv_boxChar_single, partialDeriv_coeff]; ring

/-- `H⁰` integration by parts for `partialDerivL2`: `⟪∂_j u, v⟫₀ = -⟪u, ∂_j v⟫₀`. -/
theorem inner_partialDerivL2_left (L : Fin d → ℝ) {s r : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (j : Fin d) (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L r) :
    ⟪partialDerivL2 L hs j u, inclusion (by linarith : 0 ≤ r) v⟫_ℂ =
      -⟪inclusion (by linarith : 0 ≤ s) u, partialDerivL2 L hr j v⟫_ℂ := by
  refine (hasSum_inner (partialDerivL2 L hs j u) (inclusion (by linarith : 0 ≤ r) v)).unique ?_
  refine ((hasSum_inner (inclusion (by linarith : 0 ≤ s) u)
    (partialDerivL2 L hr j v)).neg).congr_fun fun k ↦ ?_
  simp only [partialDerivL2_coeff, inclusion_coeff, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Real `H⁰` integration by parts for `partialDerivL2`. -/
theorem realInner_partialDerivL2_left (L : Fin d → ℝ) {s r : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (j : Fin d) (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L r) :
    realInner (partialDerivL2 L hs j u) (inclusion (by linarith : 0 ≤ r) v) =
      -realInner (inclusion (by linarith : 0 ≤ s) u) (partialDerivL2 L hr j v) := by
  rw [realInner_def, inner_partialDerivL2_left, Complex.neg_re, realInner_def]

/-- Gradient inner product identity: `∑ j, ⟪∂_j u, ∂_j v⟫₀ = ⟪(-Δ)^{1/2} u, (-Δ)^{1/2} v⟫₀`. -/
theorem sum_inner_partialDerivL2 (L : Fin d → ℝ) {s r : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L r) :
    ∑ j : Fin d, ⟪partialDerivL2 L hs j u, partialDerivL2 L hr j v⟫_ℂ =
      ⟪fracLaplacianL2 L 1 hs u, fracLaplacianL2 L 1 hr v⟫_ℂ := by
  refine (hasSum_sum fun j _ ↦ hasSum_inner (partialDerivL2 L hs j u)
    (partialDerivL2 L hr j v)).unique
    ((hasSum_inner (fracLaplacianL2 L 1 hs u) (fracLaplacianL2 L 1 hr v)).congr_fun fun k ↦ ?_)
  simp only [fracLaplacianL2_coeff, partialDerivL2_coeff, Real.rpow_zero, mul_one,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hfreq : ((∑ j : Fin d, freq L k j * freq L k j : ℝ) : ℂ) =
      (fracLaplacianWeight L 1 k : ℂ) ^ 2 := by
    norm_cast; rw [sq, ← fracLaplacianWeight_add, show (1 : ℝ) + 1 = 2 by norm_num,
      fracLaplacianWeight_two, freqSq_def]
    exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  rw [show (boxVol L : ℂ) * ((fracLaplacianWeight L 1 k : ℂ) * starRingEnd ℂ (u.coeff k)) *
      ((fracLaplacianWeight L 1 k : ℂ) * v.coeff k) =
      (boxVol L : ℂ) * (fracLaplacianWeight L 1 k : ℂ) ^ 2 *
        starRingEnd ℂ (u.coeff k) * v.coeff k by ring,
    ← hfreq, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_mul]; linear_combination -(boxVol L : ℂ) * (freq L k j : ℂ) ^ 2 *
    starRingEnd ℂ (u.coeff k) * v.coeff k * Complex.I_mul_I

/-- Gradient `H⁰` norm identity: `∑ j, ‖∂_j u‖₀² = ‖(-Δ)^{1/2} u‖₀²`. -/
theorem sum_norm_sq_partialDerivL2 (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s)
    (u : PeriodicBoxSobolev L s) :
    ∑ j : Fin d, ‖partialDerivL2 L hs j u‖ ^ 2 = ‖fracLaplacianL2 L 1 hs u‖ ^ 2 := by
  simpa only [Complex.re_sum, ← realInner_def, realInner_self_eq_norm_sq] using
    congrArg Complex.re (sum_inner_partialDerivL2 L hs hs u u)
theorem norm_partialDerivL2_le_norm_fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (hs : 1 ≤ s)
    (j : Fin d) (u : PeriodicBoxSobolev L s) :
    ‖partialDerivL2 L hs j u‖ ≤ ‖fracLaplacianL2 L 1 hs u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    ((Finset.single_le_sum (f := fun i ↦ ‖partialDerivL2 L hs i u‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq
      (sum_norm_sq_partialDerivL2 L hs u))

/-- Gradient real `H⁰` inner product identity. -/
theorem sum_realInner_partialDerivL2 (L : Fin d → ℝ) {s r : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L r) :
    ∑ j : Fin d, realInner (partialDerivL2 L hs j u) (partialDerivL2 L hr j v) =
      realInner (fracLaplacianL2 L 1 hs u) (fracLaplacianL2 L 1 hr v) := by
  simpa only [Complex.re_sum, realInner_def] using
    congrArg Complex.re (sum_inner_partialDerivL2 L hs hr u v)

end CoordinateDerivatives

/-! ### 2. 2D Periodic Skew-Symmetric Advection `perpGradAdvect` -/

section SkewAdvection

/-- The 2D skew-gradient advection bilinear operator
`∇⊥ψ · ∇θ = ∂₀ψ ∂₁θ - ∂₁ψ ∂₀θ : Hʳ × Hʳ → Hʳ⁻¹` for `r > 2`. -/
def perpGradAdvect (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : PeriodicBoxSobolev L (r - 1) :=
  mul (by norm_num; linarith : ((2 : ℕ) : ℝ) / 2 < r - 1)
    (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
    (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) -
    mul (by norm_num; linarith : ((2 : ℕ) : ℝ) / 2 < r - 1)
      (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
      (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ))

theorem perpGradAdvect_def (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr ψ θ =
      mul (by norm_num; linarith : ((2 : ℕ) : ℝ) / 2 < r - 1)
        (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
        (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) -
      mul (by norm_num; linarith : ((2 : ℕ) : ℝ) / 2 < r - 1)
        (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
        (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) := by rfl

/-- The `H⁰`-valued 2D skew-gradient advection operator `∇⊥ψ · ∇θ ∈ H⁰` for `r > 2`. -/
def perpGradAdvectL2 (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : PeriodicBoxSobolev L 0 :=
  inclusion (by linarith : (0 : ℝ) ≤ r - 1) (perpGradAdvect L hr ψ θ)

theorem perpGradAdvectL2_eq_inclusion (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr ψ θ =
      inclusion (by linarith : (0 : ℝ) ≤ r - 1) (perpGradAdvect L hr ψ θ) := by rfl
theorem perpGradAdvectL2_def (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) :
    (perpGradAdvectL2 L hr ψ θ).coeff = (perpGradAdvect L hr ψ θ).coeff := by
  ext k; rw [perpGradAdvectL2_eq_inclusion, inclusion_coeff]
@[simp] theorem perpGradAdvectL2_coeff (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) (k : Fin 2 → ℤ) :
    (perpGradAdvectL2 L hr ψ θ).coeff k = (perpGradAdvect L hr ψ θ).coeff k := by
  rw [perpGradAdvectL2_eq_inclusion, inclusion_coeff]
theorem perpGradAdvectL2_inclusion (L : Fin 2 → ℝ) {r₀ r : ℝ} (hr₀ : 2 < r₀) (hr : 2 < r)
    (h : r₀ ≤ r) (ψ θ : PeriodicBoxSobolev L r) :
    perpGradAdvectL2 L hr₀ (inclusion h ψ) (inclusion h θ) = perpGradAdvectL2 L hr ψ θ := by
  ext k; simp only [perpGradAdvectL2_coeff, perpGradAdvect_def, sub_coeff, mul_coeff,
    partialDeriv_coeff, inclusion_coeff]

theorem perpGradAdvect_add_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ₁ ψ₂ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr (ψ₁ + ψ₂) θ =
    perpGradAdvect L hr ψ₁ θ + perpGradAdvect L hr ψ₂ θ := by
  simp only [perpGradAdvect_def, map_add, add_mul]; abel
theorem perpGradAdvect_add_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ₁ θ₂ : PeriodicBoxSobolev L r) : perpGradAdvect L hr ψ (θ₁ + θ₂) =
    perpGradAdvect L hr ψ θ₁ + perpGradAdvect L hr ψ θ₂ := by
  simp only [perpGradAdvect_def, map_add, mul_add]; abel
theorem perpGradAdvect_sub_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ₁ ψ₂ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr (ψ₁ - ψ₂) θ =
    perpGradAdvect L hr ψ₁ θ - perpGradAdvect L hr ψ₂ θ := by
  simp only [perpGradAdvect_def, map_sub, sub_mul]; abel
theorem perpGradAdvect_sub_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ₁ θ₂ : PeriodicBoxSobolev L r) : perpGradAdvect L hr ψ (θ₁ - θ₂) =
    perpGradAdvect L hr ψ θ₁ - perpGradAdvect L hr ψ θ₂ := by
  simp only [perpGradAdvect_def, map_sub, mul_sub]; abel
theorem perpGradAdvect_smul_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (c : ℂ)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr (c • ψ) θ =
    c • perpGradAdvect L hr ψ θ := by simp only [perpGradAdvect_def, map_smul, smul_mul, smul_sub]
theorem perpGradAdvect_smul_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (c : ℂ)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr ψ (c • θ) =
    c • perpGradAdvect L hr ψ θ := by simp only [perpGradAdvect_def, map_smul, mul_smul, smul_sub]
theorem perpGradAdvect_neg_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr (-ψ) θ = -perpGradAdvect L hr ψ θ := by
  rw [← neg_one_smul ℂ ψ, perpGradAdvect_smul_left, neg_one_smul]
theorem perpGradAdvect_neg_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr ψ (-θ) = -perpGradAdvect L hr ψ θ := by
  rw [← neg_one_smul ℂ θ, perpGradAdvect_smul_right, neg_one_smul]
theorem perpGradAdvect_real_smul_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (c : ℝ)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr (c • ψ) θ =
    c • perpGradAdvect L hr ψ θ := by
  rw [← Complex.coe_smul, perpGradAdvect_smul_left, Complex.coe_smul]
theorem perpGradAdvect_real_smul_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (c : ℝ)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr ψ (c • θ) =
    c • perpGradAdvect L hr ψ θ := by
  rw [← Complex.coe_smul, perpGradAdvect_smul_right, Complex.coe_smul]
@[simp] theorem perpGradAdvect_zero_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (θ : PeriodicBoxSobolev L r) : perpGradAdvect L hr 0 θ = 0 := by simp [perpGradAdvect_def]
@[simp] theorem perpGradAdvect_zero_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ : PeriodicBoxSobolev L r) : perpGradAdvect L hr ψ 0 = 0 := by simp [perpGradAdvect_def]
theorem perpGradAdvectL2_add_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ₁ ψ₂ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr (ψ₁ + ψ₂) θ =
    perpGradAdvectL2 L hr ψ₁ θ + perpGradAdvectL2 L hr ψ₂ θ := by
  simp only [perpGradAdvectL2_eq_inclusion, perpGradAdvect_add_left, map_add]
theorem perpGradAdvectL2_add_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ₁ θ₂ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr ψ (θ₁ + θ₂) =
    perpGradAdvectL2 L hr ψ θ₁ + perpGradAdvectL2 L hr ψ θ₂ := by
  simp only [perpGradAdvectL2_eq_inclusion, perpGradAdvect_add_right, map_add]
theorem perpGradAdvectL2_sub_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ₁ ψ₂ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr (ψ₁ - ψ₂) θ =
    perpGradAdvectL2 L hr ψ₁ θ - perpGradAdvectL2 L hr ψ₂ θ := by
  simp only [perpGradAdvectL2_eq_inclusion, perpGradAdvect_sub_left, map_sub]
theorem perpGradAdvectL2_sub_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ₁ θ₂ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr ψ (θ₁ - θ₂) =
    perpGradAdvectL2 L hr ψ θ₁ - perpGradAdvectL2 L hr ψ θ₂ := by
  simp only [perpGradAdvectL2_eq_inclusion, perpGradAdvect_sub_right, map_sub]
theorem perpGradAdvectL2_neg_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr (-ψ) θ =
    -perpGradAdvectL2 L hr ψ θ := by
  simp only [perpGradAdvectL2_eq_inclusion, perpGradAdvect_neg_left, map_neg]
theorem perpGradAdvectL2_neg_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr ψ (-θ) =
    -perpGradAdvectL2 L hr ψ θ := by
  simp only [perpGradAdvectL2_eq_inclusion, perpGradAdvect_neg_right, map_neg]
theorem perpGradAdvectL2_smul_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (c : ℂ)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr (c • ψ) θ =
    c • perpGradAdvectL2 L hr ψ θ := by
  simp only [perpGradAdvectL2_eq_inclusion, perpGradAdvect_smul_left, map_smul]
theorem perpGradAdvectL2_smul_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (c : ℂ)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr ψ (c • θ) =
    c • perpGradAdvectL2 L hr ψ θ := by
  simp only [perpGradAdvectL2_eq_inclusion, perpGradAdvect_smul_right, map_smul]
theorem perpGradAdvectL2_real_smul_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (c : ℝ)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr (c • ψ) θ =
    c • perpGradAdvectL2 L hr ψ θ := by
  rw [← Complex.coe_smul, perpGradAdvectL2_smul_left, Complex.coe_smul]
theorem perpGradAdvectL2_real_smul_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (c : ℝ)
    (ψ θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr ψ (c • θ) =
    c • perpGradAdvectL2 L hr ψ θ := by
  rw [← Complex.coe_smul, perpGradAdvectL2_smul_right, Complex.coe_smul]
@[simp] theorem perpGradAdvectL2_zero_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (θ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr 0 θ = 0 := by
  simp [perpGradAdvectL2_eq_inclusion]
@[simp] theorem perpGradAdvectL2_zero_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr ψ 0 = 0 := by
  simp [perpGradAdvectL2_eq_inclusion]

theorem perpGradAdvect_conj (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (ψ θ : PeriodicBoxSobolev L r) :
    perpGradAdvect L hr (conj ψ) (conj θ) = conj (perpGradAdvect L hr ψ θ) := by
  have hci (w : PeriodicBoxSobolev L r) :
      inclusion (by linarith : r - 1 + 1 ≤ r) (conj w) =
        conj (inclusion (by linarith : r - 1 + 1 ≤ r) w) := by ext k; simp
  simp only [perpGradAdvect_def, conj_sub_adv, conj_mul, hci, partialDeriv_conj]
theorem perpGradAdvectL2_conj (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) :
    perpGradAdvectL2 L hr (conj ψ) (conj θ) = conj (perpGradAdvectL2 L hr ψ θ) := by
  ext k; simp [perpGradAdvect_conj]
theorem IsReal.perpGradAdvect (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    {ψ θ : PeriodicBoxSobolev L r} (hψ : IsReal ψ) (hθ : IsReal θ) :
    IsReal (perpGradAdvect L hr ψ θ) := by
  rw [isReal_def, ← perpGradAdvect_conj, (isReal_def ψ).1 hψ, (isReal_def θ).1 hθ]
theorem IsReal.perpGradAdvectL2 (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    {ψ θ : PeriodicBoxSobolev L r} (hψ : IsReal ψ) (hθ : IsReal θ) :
    IsReal (perpGradAdvectL2 L hr ψ θ) := (IsReal.perpGradAdvect L hr hψ hθ).inclusion _
theorem perpGradAdvect_antisymm (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (f g : PeriodicBoxSobolev L r) : perpGradAdvect L hr f g = -perpGradAdvect L hr g f := by
  rw [perpGradAdvect_def, perpGradAdvect_def,
    mul_comm _ (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) f)) _,
    mul_comm _ (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) f)) _]; abel
theorem perpGradAdvectL2_antisymm (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (f g : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr f g = -perpGradAdvectL2 L hr g f := by
  rw [perpGradAdvectL2_eq_inclusion, perpGradAdvect_antisymm, map_neg]; rfl
@[simp] theorem perpGradAdvect_self (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ : PeriodicBoxSobolev L r) : perpGradAdvect L hr ψ ψ = 0 := by
  rw [perpGradAdvect_def,
    mul_comm _ (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
      (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ)),
    sub_self]
@[simp] theorem perpGradAdvectL2_self (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ : PeriodicBoxSobolev L r) : perpGradAdvectL2 L hr ψ ψ = 0 := by
  rw [perpGradAdvectL2_eq_inclusion, perpGradAdvect_self, map_zero]
theorem eval_perpGradAdvect (a b : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev (fun j ↦ b j - a j) r) (x : Fin 2 → ℝ) :
    eval a b (perpGradAdvect (fun j ↦ b j - a j) hr ψ θ) x =
      eval a b (partialDeriv (fun j ↦ b j - a j) 0 (r - 1)
          (inclusion (by linarith : r - 1 + 1 ≤ r) ψ)) x *
        eval a b (partialDeriv (fun j ↦ b j - a j) 1 (r - 1)
          (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) x -
      eval a b (partialDeriv (fun j ↦ b j - a j) 1 (r - 1)
          (inclusion (by linarith : r - 1 + 1 ≤ r) ψ)) x *
        eval a b (partialDeriv (fun j ↦ b j - a j) 0 (r - 1)
          (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) x := by
  have hs1 : ((2 : ℕ) : ℝ) / 2 < r - 1 := by norm_num; linarith
  rw [perpGradAdvect_def, eval_sub a b hs1, eval_mul a b hs1, eval_mul a b hs1]

/-- Exact Fourier convolution formula for `perpGradAdvect`. -/
theorem perpGradAdvect_coeff (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) (k : Fin 2 → ℤ) : (perpGradAdvect L hr ψ θ).coeff k =
      -∑' m : Fin 2 → ℤ, ((freq L m 0 * freq L k 1 - freq L m 1 * freq L k 0 : ℝ) : ℂ) *
        ψ.coeff m * θ.coeff (k - m) := by
  have hs1 : ((2 : ℕ) : ℝ) / 2 < r - 1 := by norm_num; linarith
  let d0ψ := partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ)
  let d1ψ := partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ)
  let d0θ := partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ)
  let d1θ := partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ)
  have h1 := summable_coeff_mul_sub_adv hs1 (nonneg_of_div_two_lt hs1) d0ψ d1θ k
  have h2 := summable_coeff_mul_sub_adv hs1 (nonneg_of_div_two_lt hs1) d1ψ d0θ k
  rw [perpGradAdvect_def, sub_coeff, mul_coeff, mul_coeff, ← h1.tsum_sub h2, ← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  have hf (j : Fin 2) : freq L (k - m) j = freq L k j - freq L m j := by
    rw [sub_eq_add_neg, freq_add, freq_neg, sub_eq_add_neg]
  simp only [d0ψ, d1ψ, d0θ, d1θ, partialDeriv_coeff, inclusion_coeff, hf 0, hf 1,
    Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination ((freq L m 0 : ℂ) * (freq L k 1 : ℂ) -
    (freq L m 1 : ℂ) * (freq L k 0 : ℂ)) * ψ.coeff m * θ.coeff (k - m) * Complex.I_mul_I
theorem isZeroMean_perpGradAdvect (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : IsZeroMean (perpGradAdvect L hr ψ θ) := by
  rw [isZeroMean_iff, perpGradAdvect_coeff]; simp
theorem isZeroMean_perpGradAdvectL2 (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : IsZeroMean (perpGradAdvectL2 L hr ψ θ) := by
  rw [perpGradAdvectL2_eq_inclusion]; exact (isZeroMean_perpGradAdvect L hr ψ θ).inclusion _
private theorem summable_advect_triple (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ w : PeriodicBoxSobolev L r) : Summable fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      ((freq L p.2 0 * freq L p.1 1 - freq L p.2 1 * freq L p.1 0 : ℝ) : ℂ) *
        starRingEnd ℂ (ψ.coeff p.2 * θ.coeff (p.1 - p.2)) * w.coeff p.1 := by
  have hs1 : ((2 : ℕ) : ℝ) / 2 < r - 1 := by norm_num; linarith
  let Cθ : ℝ := (Real.sqrt (boxVol L))⁻¹ * ‖θ‖
  let pd (i : Fin 2) (v : PeriodicBoxSobolev L r) :=
    partialDeriv L i (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) v)
  have hp (i j : Fin 2) : Summable fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      ‖(pd i w).coeff p.1‖ * ‖(pd j ψ).coeff p.2‖ :=
    (summable_norm_coeff hs1 (pd i w)).mul_of_nonneg (summable_norm_coeff hs1 (pd j ψ))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine (((hp 1 0).add (hp 0 1)).mul_left Cθ).of_norm_bounded fun p ↦ ?_
  have hd (v : PeriodicBoxSobolev L r) (i : Fin 2) (q : Fin 2 → ℤ) :
      |freq L q i| * ‖v.coeff q‖ = ‖(pd i v).coeff q‖ := by
    rw [partialDeriv_coeff, inclusion_coeff, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, norm_mul]
  calc _ ≤ (|freq L p.2 0| * |freq L p.1 1| + |freq L p.2 1| * |freq L p.1 0|) *
          (‖ψ.coeff p.2‖ * Cθ) * ‖w.coeff p.1‖ := by
        gcongr; exacts [(abs_sub _ _).trans (by rw [abs_mul, abs_mul]),
          norm_coeff_le_inv_sqrt_boxVol (by linarith) θ _]
    _ = Cθ * (‖(pd 1 w).coeff p.1‖ * ‖(pd 0 ψ).coeff p.2‖ +
          ‖(pd 0 w).coeff p.1‖ * ‖(pd 1 ψ).coeff p.2‖) := by
        rw [← hd w 1 p.1, ← hd w 0 p.1, ← hd ψ 0 p.2, ← hd ψ 1 p.2]; ring

/-- Triple-sum Parseval formula for `⟪perpGradAdvectL2 L hr ψ θ, inclusion h₀ w⟫_ℂ`. -/
theorem inner_perpGradAdvectL2_eq_tsum (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (h₀ : 0 ≤ r) (ψ θ w : PeriodicBoxSobolev L r) :
    ⟪perpGradAdvectL2 L hr ψ θ, inclusion h₀ w⟫_ℂ =
      -(boxVol L : ℂ) * ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
        ((freq L p.2 0 * freq L p.1 1 - freq L p.2 1 * freq L p.1 0 : ℝ) : ℂ) *
          starRingEnd ℂ (ψ.coeff p.2 * θ.coeff (p.1 - p.2)) * w.coeff p.1 := by
  have hsum3 := summable_advect_triple L hr ψ θ w
  rw [← (hasSum_inner (perpGradAdvectL2 L hr ψ θ) (inclusion h₀ w)).tsum_eq]
  have hterm (k : Fin 2 → ℤ) : ((boxVol L * (1 + freqSq L k) ^ (0 : ℝ) : ℝ) : ℂ) *
      starRingEnd ℂ ((perpGradAdvectL2 L hr ψ θ).coeff k) * (inclusion h₀ w).coeff k =
      -(boxVol L : ℂ) * ∑' m : Fin 2 → ℤ, ((freq L m 0 * freq L k 1 -
        freq L m 1 * freq L k 0 : ℝ) : ℂ) *
        starRingEnd ℂ (ψ.coeff m * θ.coeff (k - m)) * w.coeff k := by
    rw [Real.rpow_zero, mul_one, inclusion_coeff, perpGradAdvectL2_coeff, perpGradAdvect_coeff,
      map_neg, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
    simp only [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal]
    rw [_root_.mul_neg, _root_.neg_mul, ← tsum_mul_left, ← tsum_mul_right, ← tsum_neg]
    conv_rhs => rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by ring
  rw [tsum_congr hterm, tsum_mul_left]; congr 1
  exact (hsum3.tsum_prod' fun k ↦ hsum3.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2).symm

/-- `H⁰` skew-symmetry of `perpGradAdvectL2` when `ψ` is real-valued. -/
theorem inner_perpGradAdvectL2_skew (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (h₀ : 0 ≤ r)
    {ψ : PeriodicBoxSobolev L r} (hψ : IsReal ψ) (θ w : PeriodicBoxSobolev L r) :
    ⟪perpGradAdvectL2 L hr ψ θ, inclusion h₀ w⟫_ℂ =
      -⟪inclusion h₀ θ, perpGradAdvectL2 L hr ψ w⟫_ℂ := by
  let e : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
    { toFun := fun p ↦ (p.1 - p.2, -p.2), invFun := fun p ↦ (p.1 - p.2, -p.2)
      left_inv := fun ⟨k, m⟩ ↦ by ext <;> simp, right_inv := fun ⟨k, m⟩ ↦ by ext <;> simp }
  rw [inner_perpGradAdvectL2_eq_tsum L hr h₀ ψ θ w,
    ← inner_conj_symm (𝕜 := ℂ) (inclusion h₀ θ) (perpGradAdvectL2 L hr ψ w),
    inner_perpGradAdvectL2_eq_tsum L hr h₀ ψ w θ, map_mul, map_neg, Complex.conj_ofReal,
    ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← e.tsum_eq]
  have hdet (k m : Fin 2 → ℤ) :
      freq L (-m) 0 * freq L (k - m) 1 - freq L (-m) 1 * freq L (k - m) 0 =
        -(freq L m 0 * freq L k 1 - freq L m 1 * freq L k 0) := by
    have hf (j : Fin 2) : freq L (k - m) j = freq L k j - freq L m j := by
      rw [sub_eq_add_neg, freq_add, freq_neg, sub_eq_add_neg]
    rw [freq_neg, freq_neg, hf 0, hf 1]; ring
  have hψc (m) : starRingEnd ℂ (ψ.coeff (-m)) = ψ.coeff m := by
    rw [(isReal_iff_coeff ψ).1 hψ m, Complex.conj_conj]
  conv_rhs => rw [neg_mul, neg_neg, ← neg_mul_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun ⟨k, m⟩ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Complex.conjCLE_apply, sub_neg_eq_add, sub_add_cancel,
    hdet k m, Complex.ofReal_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj, hψc m]; ring

/-- Real `H⁰` skew-symmetry of `perpGradAdvectL2` when `ψ` is real-valued. -/
theorem realInner_perpGradAdvectL2_skew (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (h₀ : 0 ≤ r)
    {ψ : PeriodicBoxSobolev L r} (hψ : IsReal ψ) (θ w : PeriodicBoxSobolev L r) :
    realInner (perpGradAdvectL2 L hr ψ θ) (inclusion h₀ w) =
      -realInner (perpGradAdvectL2 L hr ψ w) (inclusion h₀ θ) := by
  rw [realInner_def, inner_perpGradAdvectL2_skew L hr h₀ hψ θ w, Complex.neg_re,
    ← realInner_def, realInner_symm (inclusion h₀ θ)]

/-- `H⁰` orthogonality `(∇⊥ψ · ∇θ, θ)₀,ℝ = 0` when `ψ` is real-valued. -/
theorem realInner_perpGradAdvectL2_self_right (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (h₀ : 0 ≤ r)
    {ψ : PeriodicBoxSobolev L r} (hψ : IsReal ψ) (θ : PeriodicBoxSobolev L r) :
    realInner (perpGradAdvectL2 L hr ψ θ) (inclusion h₀ θ) = 0 := by
  linarith [realInner_perpGradAdvectL2_skew L hr h₀ hψ θ θ]

/-- `H⁰` orthogonality `(∇⊥ψ · ∇θ, ψ)₀,ℂ = 0` when `ψ` is real-valued. -/
theorem inner_perpGradAdvectL2_self_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (h₀ : 0 ≤ r)
    {ψ : PeriodicBoxSobolev L r} (hψ : IsReal ψ) (θ : PeriodicBoxSobolev L r) :
    ⟪perpGradAdvectL2 L hr ψ θ, inclusion h₀ ψ⟫_ℂ = 0 := by
  rw [inner_perpGradAdvectL2_skew L hr h₀ hψ θ ψ, perpGradAdvectL2_self,
    inner_zero_right, neg_zero]

/-- `H⁰` orthogonality `(∇⊥ψ · ∇θ, ψ)₀,ℝ = 0` when `ψ` is real-valued. -/
theorem realInner_perpGradAdvectL2_self_left (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r) (h₀ : 0 ≤ r)
    {ψ : PeriodicBoxSobolev L r} (hψ : IsReal ψ) (θ : PeriodicBoxSobolev L r) :
    realInner (perpGradAdvectL2 L hr ψ θ) (inclusion h₀ ψ) = 0 := by
  rw [realInner_def, inner_perpGradAdvectL2_self_left L hr h₀ hψ θ, Complex.zero_re]

/-- Product rule for `partialDeriv` acting on `perpGradAdvect` (`s > 2`). -/
theorem partialDeriv_perpGradAdvect (L : Fin 2 → ℝ) {s : ℝ} (hs : 2 < s) (j : Fin 2)
    (ψ θ : PeriodicBoxSobolev L (s + 1)) :
    partialDeriv L j (s - 1) (inclusion (by linarith : s - 1 + 1 ≤ s + 1 - 1)
        (perpGradAdvect L (by linarith : 2 < s + 1) ψ θ)) =
      perpGradAdvect L hs (partialDeriv L j s ψ) (inclusion (by linarith : s ≤ s + 1) θ) +
        perpGradAdvect L hs (inclusion (by linarith : s ≤ s + 1) ψ) (partialDeriv L j s θ) := by
  have hc (i : Fin 2) (w : PeriodicBoxSobolev L (s + 1)) :
      partialDeriv L j (s - 1) (inclusion (by linarith : s - 1 + 1 ≤ s + 1 - 1)
          (partialDeriv L i (s + 1 - 1)
            (inclusion (by linarith : s + 1 - 1 + 1 ≤ s + 1) w))) =
        partialDeriv L i (s - 1) (inclusion (by linarith : s - 1 + 1 ≤ s)
          (partialDeriv L j s w)) := by
    ext k; simp only [partialDeriv_coeff, inclusion_coeff]; ring
  have hi (i : Fin 2) (w : PeriodicBoxSobolev L (s + 1)) :
      inclusion (by linarith : s - 1 ≤ s - 1 + 1)
          (inclusion (by linarith : s - 1 + 1 ≤ s + 1 - 1)
            (partialDeriv L i (s + 1 - 1)
              (inclusion (by linarith : s + 1 - 1 + 1 ≤ s + 1) w))) =
        partialDeriv L i (s - 1)
          (inclusion (by linarith : s - 1 + 1 ≤ s)
            (inclusion (by linarith : s ≤ s + 1) w)) := by
    ext k; simp only [inclusion_coeff, partialDeriv_coeff]
  have hs1 : ((2 : ℕ) : ℝ) / 2 < s - 1 := by norm_num; linarith
  have hs2 : ((2 : ℕ) : ℝ) / 2 < s - 1 + 1 := by norm_num; linarith
  have hincl_mul {a b : PeriodicBoxSobolev L (s + 1 - 1)} :
      inclusion (by linarith : s - 1 + 1 ≤ s + 1 - 1)
          (mul (by norm_num; linarith : ((2 : ℕ) : ℝ) / 2 < s + 1 - 1) a b) =
        mul hs2 (inclusion (by linarith : s - 1 + 1 ≤ s + 1 - 1) a)
          (inclusion (by linarith : s - 1 + 1 ≤ s + 1 - 1) b) := by
    ext k; simp only [inclusion_coeff, mul_coeff]
  rw [perpGradAdvect_def, map_sub, hincl_mul, hincl_mul, map_sub,
    partialDeriv_mul L j hs1, partialDeriv_mul L j hs1, hc 0 ψ, hi 1 θ, hi 0 ψ, hc 1 θ,
    hc 1 ψ, hi 0 θ, hi 1 ψ, hc 0 θ, perpGradAdvect_def, perpGradAdvect_def]
  abel

/-- **2D `β = 0` advection–Laplacian integration-by-parts identity**:
`⟨∇⊥ψ · ∇(-Δψ), φ⟩₀,ℝ = -∑ j, ⟨∇⊥ψ · ∇(∂_j φ), ∂_j ψ⟩₀,ℝ`. -/
theorem realInner_perpGradAdvectL2_negLaplacian_eq (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    {ψ : PeriodicBoxSobolev L (r + 2)} (hψ : IsReal ψ) (φ : PeriodicBoxSobolev L (r + 2)) :
    realInner
        (perpGradAdvectL2 L hr (inclusion (by linarith : r ≤ r + 2) ψ) (negLaplacian L r ψ))
        (inclusion (by linarith : 0 ≤ r + 2) φ) = -∑ j : Fin 2,
        realInner
          (perpGradAdvectL2 L (by linarith : 2 < r + 1)
            (inclusion (by linarith : r + 1 ≤ r + 2) ψ)
            (partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ)))
          (partialDerivL2 L (by linarith : 1 ≤ r + 2) j ψ) := by
  let Pψ := inclusion (by linarith : r + 1 ≤ r + 2) ψ
  let Dψ (j : Fin 2) :=
    partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) ψ)
  let Dφ (j : Fin 2) :=
    partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ)
  have hcj (j : Fin 2) : perpGradAdvectL2 L hr (inclusion (by linarith : r ≤ r + 2) ψ)
      (partialDeriv L j r (Dψ j)) =
      partialDerivL2 L (by linarith : 1 ≤ r + 1 - 1) j
        (perpGradAdvect L (by linarith : 2 < r + 1) Pψ (Dψ j)) := by
    have hid := partialDeriv_perpGradAdvect L hr j Pψ (Dψ j)
    have hid_self : inclusion (by linarith : r ≤ r + 1) (Dψ j) = partialDeriv L j r Pψ := by
      ext k; simp only [Dψ, Pψ, inclusion_coeff, partialDeriv_coeff]
    have hid_psi : inclusion (by linarith : r ≤ r + 1) Pψ =
        inclusion (by linarith : r ≤ r + 2) ψ := by ext k; simp only [Pψ, inclusion_coeff]
    rw [hid_self, perpGradAdvect_self, zero_add, hid_psi] at hid
    ext k; have hk := congrArg (fun w ↦ w.coeff k) hid
    simp only [perpGradAdvectL2_coeff, partialDerivL2_coeff, partialDeriv_coeff,
      inclusion_coeff] at hk ⊢
    exact hk.symm
  have hterm (j : Fin 2) : realInner (partialDerivL2 L (by linarith : 1 ≤ r + 1 - 1) j
        (perpGradAdvect L (by linarith : 2 < r + 1) Pψ (Dψ j)))
        (inclusion (by linarith : 0 ≤ r + 2) φ) =
      realInner (perpGradAdvectL2 L (by linarith : 2 < r + 1) Pψ (Dφ j))
        (partialDerivL2 L (by linarith : 1 ≤ r + 2) j ψ) := by
    have hdp : partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) ψ) =
        Dψ j := rfl
    have hin : inclusion (by linarith : (0 : ℝ) ≤ r + 1) (Dψ j) =
        partialDerivL2 L (by linarith : 1 ≤ r + 2) j ψ := by
      ext k; simp only [Dψ, inclusion_coeff, partialDeriv_coeff, partialDerivL2_coeff]
    have hpd_phi : inclusion (by linarith : (0 : ℝ) ≤ r + 1) (Dφ j) =
        partialDerivL2 L (by linarith : 1 ≤ r + 2) j φ := by
      ext k; simp only [Dφ, inclusion_coeff, partialDeriv_coeff, partialDerivL2_coeff]
    rw [realInner_partialDerivL2_left L (by linarith : 1 ≤ r + 1 - 1) (by linarith : 1 ≤ r + 2),
      ← perpGradAdvectL2_eq_inclusion L (by linarith : 2 < r + 1) Pψ (Dψ j), ← hpd_phi,
      realInner_perpGradAdvectL2_skew L (by linarith : 2 < r + 1) (by linarith : 0 ≤ r + 1)
        (hψ.inclusion _) (Dψ j) (Dφ j), hin]
    ring
  rw [negLaplacian_eq_neg_sum_partialDeriv L r ψ, perpGradAdvectL2_neg_right, Fin.sum_univ_two,
    perpGradAdvectL2_add_right, hcj 0, hcj 1, realInner_neg_left, realInner_add_left,
    Fin.sum_univ_two, hterm 0, hterm 1]

/-- General `ℓ¹–L²` product bound for `mul` in arbitrary dimension and arbitrary `L`. -/
theorem norm_inclusion_mul_le_tsum {d : ℕ} {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) : ‖inclusion (nonneg_of_div_two_lt hs) (mul hs u v)‖ ≤
      (∑' k : Fin d → ℤ, ‖u.coeff k‖) * ‖inclusion (nonneg_of_div_two_lt hs) v‖ := by
  have h0s := nonneg_of_div_two_lt hs; let α : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ‖u.coeff k‖ₑ
  let β : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ‖v.coeff k‖ₑ
  have hpt (k : Fin d → ℤ) : ‖(mul hs u v).coeff k‖ₑ ≤ (α ⋆ᵣ₊ β) k := by
    rw [mul_coeff, DiscreteConvolution.addRingConvolution_eq_tsum_sub,
      ← (Equiv.subLeft k).tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ by
      simp only [α, β, Equiv.subLeft_apply, sub_sub_cancel, eNorm_mul, le_rfl])
  have hn0 (w : PeriodicBoxSobolev L 0) :
      ENNReal.ofReal (‖w‖ ^ 2) = ENNReal.ofReal (boxVol L) * ∑' k, ‖w.coeff k‖ₑ ^ 2 := by
    have hsum := hasSum_norm_sq w; simp only [Real.rpow_zero, mul_one] at hsum
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (boxVol_pos L).le (sq_nonneg _)) hsum.summable,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k ↦ by
      rw [ENNReal.ofReal_mul (boxVol_pos L).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hα : ∑' k, α k = ENNReal.ofReal (∑' k, ‖u.coeff k‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_coeff hs u)]
    exact tsum_congr fun k ↦ (ofReal_norm _).symm
  have hsq : ENNReal.ofReal (‖inclusion h0s (mul hs u v)‖ ^ 2) ≤
      ENNReal.ofReal (((∑' k, ‖u.coeff k‖) * ‖inclusion h0s v‖) ^ 2) := calc
    _ = ENNReal.ofReal (boxVol L) * ∑' k, ‖(mul hs u v).coeff k‖ₑ ^ 2 := by
      simpa only [inclusion_coeff] using hn0 (inclusion h0s (mul hs u v))
    _ ≤ ENNReal.ofReal (boxVol L) * ∑' k, (α ⋆ᵣ₊ β) k ^ 2 := by gcongr with k; exact hpt k
    _ ≤ ENNReal.ofReal (boxVol L) * ((∑' k, α k) ^ 2 * ∑' k, β k ^ 2) := by
      gcongr; exact DiscreteConvolution.tsum_addRingConvolution_sq_le' α β
    _ = ENNReal.ofReal (∑' k, ‖u.coeff k‖) ^ 2 * ENNReal.ofReal (‖inclusion h0s v‖ ^ 2) := by
      rw [hα, hn0 (inclusion h0s v)]; simp only [inclusion_coeff, β]; ring
    _ = _ := by
      rw [← ENNReal.ofReal_pow (tsum_nonneg fun _ ↦ norm_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq)
private theorem fin2_partialDerivL2_cs (L : Fin 2 → ℝ) {r : ℝ} (hr : 1 ≤ r)
    (ψ : PeriodicBoxSobolev L r) (c₀ c₁ : ℝ) :
    ‖partialDerivL2 L hr 0 ψ‖ * c₀ + ‖partialDerivL2 L hr 1 ψ‖ * c₁ ≤
      Real.sqrt (c₁ ^ 2 + c₀ ^ 2) * ‖fracLaplacianL2 L 1 hr ψ‖ := by
  have hsum : ‖partialDerivL2 L hr 0 ψ‖ ^ 2 + ‖partialDerivL2 L hr 1 ψ‖ ^ 2 =
      ‖fracLaplacianL2 L 1 hr ψ‖ ^ 2 := by
    rw [← sum_norm_sq_partialDerivL2 L hr ψ, Fin.sum_univ_two]
  refine (fin2_cauchy_schwarz _ _ _ _).trans_eq ?_
  rw [hsum, Real.sqrt_sq (norm_nonneg _), add_comm (c₀ ^ 2), _root_.mul_comm]

/-- Componentwise `L^∞`–`L²` bound for `perpGradAdvectL2` using `evalSupNorm`. -/
theorem norm_perpGradAdvectL2_le_evalSupNorm (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {r : ℝ} (hr : 2 < r) (ψ θ : PeriodicBoxSobolev (fun j ↦ b j - a j) r) :
    ‖perpGradAdvectL2 (fun j ↦ b j - a j) hr ψ θ‖ ≤
      ‖partialDerivL2 (fun j ↦ b j - a j) (by linarith : 1 ≤ r) 0 ψ‖ *
          evalSupNorm a b (partialDeriv (fun j ↦ b j - a j) 1 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) +
        ‖partialDerivL2 (fun j ↦ b j - a j) (by linarith : 1 ≤ r) 1 ψ‖ *
          evalSupNorm a b (partialDeriv (fun j ↦ b j - a j) 0 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) := by
  let L : Fin 2 → ℝ := fun j ↦ b j - a j
  have hs1 : ((2 : ℕ) : ℝ) / 2 < r - 1 := by norm_num; linarith
  have h1 := norm_toL2_mul_le a b hab hs1
    (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ))
    (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
  have h2 := norm_toL2_mul_le a b hab hs1
    (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ))
    (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
  rw [← mul_comm hs1] at h1 h2; rw [perpGradAdvectL2_eq_inclusion, perpGradAdvect_def, map_sub]
  refine (norm_sub_le _ _).trans ?_
  simpa only [partialDerivL2_eq_inclusion] using (add_le_add h1 h2).trans_eq (by ring)

/-- Trilinear `L^∞`–`L²`–`L²` bound for `realInner (perpGradAdvectL2 L hr ψ θ) w`. -/
theorem abs_realInner_perpGradAdvectL2_le_evalSupNorm (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {r : ℝ} (hr : 2 < r) (ψ θ : PeriodicBoxSobolev (fun j ↦ b j - a j) r)
    (w : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    |realInner (perpGradAdvectL2 (fun j ↦ b j - a j) hr ψ θ) w| ≤
      (‖partialDerivL2 (fun j ↦ b j - a j) (by linarith : 1 ≤ r) 0 ψ‖ *
          evalSupNorm a b (partialDeriv (fun j ↦ b j - a j) 1 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) +
        ‖partialDerivL2 (fun j ↦ b j - a j) (by linarith : 1 ≤ r) 1 ψ‖ *
          evalSupNorm a b (partialDeriv (fun j ↦ b j - a j) 0 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ))) * ‖w‖ :=
  (abs_realInner_le_norm_mul_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_perpGradAdvectL2_le_evalSupNorm a b hab hr ψ θ)
      (norm_nonneg _))

/-- Cauchy–Schwarz `L²`–`L^∞` bound for `perpGradAdvectL2` using `‖(-Δ)^{1/2} ψ‖₀`. -/
theorem norm_perpGradAdvectL2_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev (fun j ↦ b j - a j) r) :
    ‖perpGradAdvectL2 (fun j ↦ b j - a j) hr ψ θ‖ ≤
      Real.sqrt (evalSupNorm a b (partialDeriv (fun j ↦ b j - a j) 0 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) ^ 2 +
          evalSupNorm a b (partialDeriv (fun j ↦ b j - a j) 1 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) ^ 2) *
        ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 (by linarith : 1 ≤ r) ψ‖ :=
  (norm_perpGradAdvectL2_le_evalSupNorm a b hab hr ψ θ).trans
    (fin2_partialDerivL2_cs (fun j ↦ b j - a j) (by linarith : 1 ≤ r) ψ _ _)

/-- Cauchy–Schwarz trilinear bound for `|realInner (perpGradAdvectL2 L hr ψ θ) w|`. -/
theorem abs_realInner_perpGradAdvectL2_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {r : ℝ} (hr : 2 < r) (ψ θ : PeriodicBoxSobolev (fun j ↦ b j - a j) r)
    (w : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    |realInner (perpGradAdvectL2 (fun j ↦ b j - a j) hr ψ θ) w| ≤
      Real.sqrt (evalSupNorm a b (partialDeriv (fun j ↦ b j - a j) 0 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) ^ 2 +
          evalSupNorm a b (partialDeriv (fun j ↦ b j - a j) 1 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)) ^ 2) *
        ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 (by linarith : 1 ≤ r) ψ‖ * ‖w‖ :=
  (abs_realInner_le_norm_mul_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_perpGradAdvectL2_le a b hab hr ψ θ) (norm_nonneg _))

/-- Arbitrary-box Fourier `ℓ¹`–`L²` bound for `perpGradAdvectL2`. -/
theorem norm_perpGradAdvectL2_le_tsum (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) : ‖perpGradAdvectL2 L hr ψ θ‖ ≤
      Real.sqrt ((∑' k : Fin 2 → ℤ, ‖(partialDeriv L 0 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)).coeff k‖) ^ 2 +
          (∑' k : Fin 2 → ℤ, ‖(partialDeriv L 1 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)).coeff k‖) ^ 2) *
        ‖fracLaplacianL2 L 1 (by linarith : 1 ≤ r) ψ‖ := by
  have hs1 : ((2 : ℕ) : ℝ) / 2 < r - 1 := by norm_num; linarith
  have h1 := norm_inclusion_mul_le_tsum hs1
    (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ))
    (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
  have h2 := norm_inclusion_mul_le_tsum hs1
    (partialDeriv L 0 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) θ))
    (partialDeriv L 1 (r - 1) (inclusion (by linarith : r - 1 + 1 ≤ r) ψ))
  rw [← mul_comm hs1, ← partialDerivL2_eq_inclusion L (by linarith : 1 ≤ r) 0 ψ] at h1
  rw [← mul_comm hs1, ← partialDerivL2_eq_inclusion L (by linarith : 1 ≤ r) 1 ψ] at h2
  rw [perpGradAdvectL2_eq_inclusion, perpGradAdvect_def, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [_root_.mul_comm _ ‖partialDerivL2 L _ 0 ψ‖, _root_.mul_comm _ ‖partialDerivL2 L _ 1 ψ‖]
  exact fin2_partialDerivL2_cs L (by linarith : 1 ≤ r) ψ _ _

/-- Arbitrary-box Fourier `ℓ¹`–`L²`–`L²` trilinear bound for `perpGradAdvectL2`. -/
theorem abs_realInner_perpGradAdvectL2_le_tsum (L : Fin 2 → ℝ) {r : ℝ} (hr : 2 < r)
    (ψ θ : PeriodicBoxSobolev L r) (w : PeriodicBoxSobolev L 0) :
    |realInner (perpGradAdvectL2 L hr ψ θ) w| ≤
      Real.sqrt ((∑' k : Fin 2 → ℤ, ‖(partialDeriv L 0 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)).coeff k‖) ^ 2 +
          (∑' k : Fin 2 → ℤ, ‖(partialDeriv L 1 (r - 1)
            (inclusion (by linarith : r - 1 + 1 ≤ r) θ)).coeff k‖) ^ 2) *
        ‖fracLaplacianL2 L 1 (by linarith : 1 ≤ r) ψ‖ * ‖w‖ :=
  (abs_realInner_le_norm_mul_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_perpGradAdvectL2_le_tsum L hr ψ θ) (norm_nonneg _))

private theorem abs_realInner_perpGradAdvectL2_negLaplacian_of_bound (L : Fin 2 → ℝ) {r : ℝ}
    (hr : 2 < r) {ψ : PeriodicBoxSobolev L (r + 2)} (hψ : IsReal ψ)
    (φ : PeriodicBoxSobolev L (r + 2)) {A : Fin 2 → ℝ} (hA : ∀ j, 0 ≤ A j)
    (hbd : ∀ j : Fin 2,
      |realInner (perpGradAdvectL2 L (by linarith : 2 < r + 1)
          (inclusion (by linarith : r + 1 ≤ r + 2) ψ)
          (partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ)))
          (partialDerivL2 L (by linarith : 1 ≤ r + 2) j ψ)| ≤
        Real.sqrt (A j) * ‖fracLaplacianL2 L 1 (by linarith : 1 ≤ r + 2) ψ‖ *
          ‖partialDerivL2 L (by linarith : 1 ≤ r + 2) j ψ‖) :
    |realInner
        (perpGradAdvectL2 L hr (inclusion (by linarith : r ≤ r + 2) ψ) (negLaplacian L r ψ))
        (inclusion (by linarith : 0 ≤ r + 2) φ)| ≤ Real.sqrt (∑ j : Fin 2, A j) *
        ‖fracLaplacianL2 L 1 (by linarith : 1 ≤ r + 2) ψ‖ ^ 2 := by
  rw [realInner_perpGradAdvectL2_negLaplacian_eq L hr hψ φ, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hbd j).trans ?_)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hcs := fin2_partialDerivL2_cs L (by linarith : 1 ≤ r + 2) ψ
    (Real.sqrt (A 0)) (Real.sqrt (A 1))
  rw [Real.sq_sqrt (hA 1), Real.sq_sqrt (hA 0), add_comm (A 1)] at hcs
  exact (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hcs (norm_nonneg _))).trans_eq
    (by ring)

/-- Quadratic bound for the 2D `β = 0` advection–Laplacian pairing
`|⟨∇⊥ψ · ∇(-Δψ), φ⟩₀,ℝ|` in terms of `‖(-Δ)^{1/2} ψ‖₀²` and `‖∇² φ‖_{L^∞}`. -/
theorem abs_realInner_perpGradAdvectL2_negLaplacian_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {r : ℝ} (hr : 2 < r) {ψ : PeriodicBoxSobolev (fun j ↦ b j - a j) (r + 2)}
    (hψ : IsReal ψ) (φ : PeriodicBoxSobolev (fun j ↦ b j - a j) (r + 2)) :
    |realInner
        (perpGradAdvectL2 (fun j ↦ b j - a j) hr
          (inclusion (by linarith : r ≤ r + 2) ψ) (negLaplacian (fun j ↦ b j - a j) r ψ))
        (inclusion (by linarith : 0 ≤ r + 2) φ)| ≤ Real.sqrt (∑ j : Fin 2,
          (evalSupNorm a b (partialDeriv (fun i ↦ b i - a i) 0 r
              (partialDeriv (fun i ↦ b i - a i) j (r + 1)
                (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ))) ^ 2 +
            evalSupNorm a b (partialDeriv (fun i ↦ b i - a i) 1 r
              (partialDeriv (fun i ↦ b i - a i) j (r + 1)
                (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ))) ^ 2)) *
        ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 (by linarith : 1 ≤ r + 2) ψ‖ ^ 2 := by
  let L : Fin 2 → ℝ := fun j ↦ b j - a j
  refine abs_realInner_perpGradAdvectL2_negLaplacian_of_bound L hr hψ φ
    (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) fun j ↦ ?_
  have hb := abs_realInner_perpGradAdvectL2_le a b hab (by linarith : 2 < r + 1)
    (inclusion (by linarith : r + 1 ≤ r + 2) ψ)
    (partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ))
    (partialDerivL2 L (by linarith : 1 ≤ r + 2) j ψ)
  rw [fracLaplacianL2_comp_inclusion] at hb
  have he (i : Fin 2) : evalSupNorm a b (partialDeriv L i (r + 1 - 1)
      (inclusion (by linarith : r + 1 - 1 + 1 ≤ r + 1)
        (partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ)))) =
      evalSupNorm a b (partialDeriv L i r
        (partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ))) := by
    simp only [evalSupNorm_def, eval_def, partialDeriv_coeff, inclusion_coeff]
  rwa [he 0, he 1] at hb

/-- Arbitrary-box `ℓ¹` quadratic bound for `|⟨∇⊥ψ · ∇(-Δψ), φ⟩₀,ℝ|`. -/
theorem abs_realInner_perpGradAdvectL2_negLaplacian_le_tsum (L : Fin 2 → ℝ) {r : ℝ}
    (hr : 2 < r) {ψ : PeriodicBoxSobolev L (r + 2)} (hψ : IsReal ψ)
    (φ : PeriodicBoxSobolev L (r + 2)) :
    |realInner
        (perpGradAdvectL2 L hr (inclusion (by linarith : r ≤ r + 2) ψ) (negLaplacian L r ψ))
        (inclusion (by linarith : 0 ≤ r + 2) φ)| ≤ Real.sqrt (∑ j : Fin 2,
          ((∑' k : Fin 2 → ℤ, ‖(partialDeriv L 0 r
              (partialDeriv L j (r + 1)
                (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ))).coeff k‖) ^ 2 +
            (∑' k : Fin 2 → ℤ, ‖(partialDeriv L 1 r
              (partialDeriv L j (r + 1)
                (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ))).coeff k‖) ^ 2)) *
        ‖fracLaplacianL2 L 1 (by linarith : 1 ≤ r + 2) ψ‖ ^ 2 := by
  refine abs_realInner_perpGradAdvectL2_negLaplacian_of_bound L hr hψ φ
    (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) fun j ↦ ?_
  have hb := abs_realInner_perpGradAdvectL2_le_tsum L (by linarith : 2 < r + 1)
    (inclusion (by linarith : r + 1 ≤ r + 2) ψ)
    (partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ))
    (partialDerivL2 L (by linarith : 1 ≤ r + 2) j ψ)
  rw [fracLaplacianL2_comp_inclusion] at hb
  have he (i : Fin 2) (k : Fin 2 → ℤ) : (partialDeriv L i (r + 1 - 1)
      (inclusion (by linarith : r + 1 - 1 + 1 ≤ r + 1)
        (partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ)))).coeff k =
      (partialDeriv L i r
        (partialDeriv L j (r + 1) (inclusion (by linarith : r + 1 + 1 ≤ r + 2) φ))).coeff k := by
    simp only [partialDeriv_coeff, inclusion_coeff]
  simpa only [he 0, he 1] using hb

end SkewAdvection


/-! ### 3. 2D Periodic Ladyzhenskaya Inequality -/

section Ladyzhenskaya

private noncomputable def anisoBound (L₀ L₁ x d₀ d₁ : ℝ) : ℝ :=
  Real.sqrt ((L₀⁻¹ * x ^ 2 + 2 * x * d₀) * (L₁⁻¹ * x ^ 2 + 2 * x * d₁))

private theorem intervalIntegral_slice_norm_sq_le {a b : ℝ} (hab : a < b) {g : ℝ → ℂ}
    (hg : ContDiff ℝ 1 g) (hper : g b = g a) {x : ℝ} (hx : x ∈ Set.Icc a b) : ‖g x‖ ^ 2 ≤
      (b - a)⁻¹ * (∫ t in a..b, ‖g t‖ ^ 2) + 2 * ∫ t in a..b, ‖g t‖ * ‖deriv g t‖ := by
  let φ : ℝ → ℝ := fun t ↦ (g t).re ^ 2 + (g t).im ^ 2
  let φ' : ℝ → ℝ := fun t ↦ 2 * ((g t).re * (deriv g t).re + (g t).im * (deriv g t).im)
  have hφ_eq (t : ℝ) : φ t = ‖g t‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [φ]; ring
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have hd := (hg.differentiable one_ne_zero t).hasDerivAt
    exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).fun_pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).fun_pow 2)).congr_deriv
      (by dsimp [φ']; ring)
  have hcd : Continuous (deriv g) := by
    rw [show deriv g = fun t ↦ fderiv ℝ g t 1 from funext fun t ↦
      ((hg.differentiable one_ne_zero t).hasFDerivAt.hasDerivAt.deriv).symm]
    exact (ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hcφ' : Continuous φ' := continuous_const.mul
    (((Complex.continuous_re.comp hg.continuous).mul (Complex.continuous_re.comp hcd)).add
      ((Complex.continuous_im.comp hg.continuous).mul (Complex.continuous_im.comp hcd)))
  have hcbd (u v : ℝ) : IntervalIntegrable (fun t ↦ 2 * (‖g t‖ * ‖deriv g t‖)) volume u v :=
    (continuous_const.mul (hg.continuous.norm.mul hcd.norm)).intervalIntegrable u v
  have hsub {u v : ℝ} (huv : u ≤ v) : φ v - φ u ≤ ∫ t in u..v, 2 * (‖g t‖ * ‖deriv g t‖) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
      (hcφ'.intervalIntegrable u v)]
    refine intervalIntegral.integral_mono_on huv (hcφ'.intervalIntegrable u v) (hcbd u v)
      fun t _ ↦ ?_
    rw [show φ' t = 2 * (starRingEnd ℂ (g t) * deriv g t).re by dsimp [φ']; simp [Complex.mul_re]]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, Complex.norm_conj]))) zero_le_two
  have hxy (y : ℝ) (hy : y ∈ Set.Icc a b) :
      φ x - φ y ≤ 2 * ∫ t in a..b, ‖g t‖ * ‖deriv g t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    have hnn {u v : ℝ} (huv : u ≤ v) : 0 ≤ ∫ t in u..v, 2 * (‖g t‖ * ‖deriv g t‖) :=
      intervalIntegral.integral_nonneg huv fun _ _ ↦ by positivity
    have : φ b = φ a := by rw [hφ_eq, hφ_eq, hper]
    rcases le_or_gt y x with hyx | hxy_lt
    · linarith [hsub hyx, hnn hy.1, hnn hx.2,
        intervalIntegral.integral_add_adjacent_intervals (hcbd a y) (hcbd y x),
        intervalIntegral.integral_add_adjacent_intervals (hcbd a x) (hcbd x b)]
    · linarith [hsub hx.1, hsub hy.2, hnn hxy_lt.le,
        intervalIntegral.integral_add_adjacent_intervals (hcbd a x) (hcbd x y),
        intervalIntegral.integral_add_adjacent_intervals (hcbd a y) (hcbd y b)]
  have hcg2 : Continuous fun t ↦ ‖g t‖ ^ 2 := hg.continuous.norm.pow 2
  have hmono : ∫ _ in a..b, ‖g x‖ ^ 2 ≤
      ∫ y in a..b, (‖g y‖ ^ 2 + 2 * ∫ t in a..b, ‖g t‖ * ‖deriv g t‖) :=
    intervalIntegral.integral_mono_on hab.le (continuous_const.intervalIntegrable a b)
      ((hcg2.add continuous_const).intervalIntegrable a b) fun y hy ↦ by
      have := hxy y hy; rw [hφ_eq x, hφ_eq y] at this; linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add
      (hcg2.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hba : 0 < b - a := sub_pos.2 hab
  simpa only [← _root_.mul_assoc, inv_mul_cancel₀ hba.ne', one_mul, _root_.mul_add] using
    mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hba.le)

private theorem continuous_finTwo_pair {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ ↦ g ![p.1, p.2] :=
  hg.comp (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
private theorem continuous_param_pair {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) (a₀ b₀ : ℝ) :
    Continuous fun x : ℝ ↦ ∫ t in a₀..b₀, g ![x, t] :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t ↦ g ![x, t]) (continuous_finTwo_pair hg) a₀ b₀
private theorem continuous_param_swap {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) (a₀ b₀ : ℝ) :
    Continuous fun x : ℝ ↦ ∫ t in a₀..b₀, g ![t, x] :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t ↦ g ![t, x]) ((continuous_finTwo_pair hg).comp continuous_swap) a₀ b₀
private theorem integrableOn_finTwo_Ioo {a b : Fin 2 → ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1)) (volume.prod volume) :=
  (hf.integrableOn_Icc (a := (a 0, a 1)) (b := (b 0, b 1))).mono_set
    (by rw [Set.Icc_prod_eq]; exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
private theorem setIntegral_boxDomain_eq_Ioo (a b : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    ∫ x in boxDomain a b, g x = ∫ p : ℝ × ℝ in Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1),
      g ![p.1, p.2] ∂(volume.prod volume) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he_pre : e.symm ⁻¹' boxDomain a b = Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1) := by
    ext ⟨t₀, t₁⟩; simp only [Set.mem_preimage, mem_boxDomain, Set.mem_prod, Set.mem_Ioo,
      Fin.forall_fin_two]; rfl
  rw [← (volume_preserving_finTwoArrow ℝ).symm.setIntegral_preimage_emb
    e.symm.measurableEmbedding g (boxDomain a b), he_pre]; rfl
private theorem setIntegral_boxDomain_finTwo (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x in boxDomain a b, g x = ∫ t₀ in (a 0)..(b 0), ∫ t₁ in (a 1)..(b 1), g ![t₀, t₁] := by
  rw [setIntegral_boxDomain_eq_Ioo,
    setIntegral_prod _ (integrableOn_finTwo_Ioo (continuous_finTwo_pair hg))]
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hab _).le]
private theorem setIntegral_boxDomain_finTwo_symm (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x in boxDomain a b, g x = ∫ t₁ in (a 1)..(b 1), ∫ t₀ in (a 0)..(b 0), g ![t₀, t₁] := by
  rw [setIntegral_boxDomain_finTwo a b hab hg]
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    (((continuous_finTwo_pair hg).integrableOn_Icc (a := (a 0, a 1)) (b := (b 0, b 1))).mono_set
      (by rw [Set.Icc_prod_eq, Set.uIoc_of_le (hab 0).le, Set.uIoc_of_le (hab 1).le]
          exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
private theorem integral_norm_eval_sq_eq (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : ((2 : ℕ) : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    ∫ x in boxDomain a b, ‖eval a b u x‖ ^ 2 = ‖inclusion (nonneg_of_div_two_lt hs) u‖ ^ 2 := by
  let w := toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u)
  have h3 : ⟪w, w⟫_ℂ = ∫ x in boxDomain a b, ((‖eval a b u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs u] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hre := congrArg Complex.re ((by
    push_cast; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm :
      ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ).trans h3)
  rw [Complex.ofReal_re, integral_complex_ofReal] at hre
  simpa only [w, norm_toL2, Complex.ofReal_re] using hre.symm
private theorem integral_norm_eval_mul_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s₁ s₂ : ℝ}
    (hs₁ : ((2 : ℕ) : ℝ) / 2 < s₁) (hs₂ : ((2 : ℕ) : ℝ) / 2 < s₂)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s₁)
    (v : PeriodicBoxSobolev (fun j ↦ b j - a j) s₂) :
    ∫ x in boxDomain a b, ‖eval a b u x‖ * ‖eval a b v x‖ ≤
      ‖inclusion (nonneg_of_div_two_lt hs₁) u‖ * ‖inclusion (nonneg_of_div_two_lt hs₂) v‖ := by
  let μ := volume.restrict (boxDomain a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hab
  have hmem {r : ℝ} (hr : ((2 : ℕ) : ℝ) / 2 < r) (w : PeriodicBoxSobolev (fun j ↦ b j - a j) r) :
      MemLp (fun x ↦ ‖eval a b w x‖) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact MemLp.of_bound (continuous_eval a b hr w).norm.aestronglyMeasurable
      (embeddingConst (fun j ↦ b j - a j) r * ‖w‖) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_eval_le a b hr w x)
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hmem hs₁ u) (hmem hs₂ v)
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at hhold
  rw [integral_norm_eval_sq_eq a b hab hs₁ u, integral_norm_eval_sq_eq a b hab hs₂ v] at hhold
  refine hhold.trans_eq ?_
  simp only [one_div, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
private theorem slice_rhs_nonneg {a b : ℝ} (hab : a < b) (f₁ f₂ : ℝ → ℝ)
    (h₁ : ∀ t, 0 ≤ f₁ t) (h₂ : ∀ t, 0 ≤ f₂ t) :
    0 ≤ (b - a)⁻¹ * (∫ t in a..b, f₁ t) + 2 * ∫ t in a..b, f₂ t :=
  add_nonneg (mul_nonneg (inv_nonneg.2 (sub_pos.2 hab).le)
      (intervalIntegral.integral_nonneg hab.le fun t _ ↦ h₁ t))
    (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hab.le fun t _ ↦ h₂ t))

/-- General anisotropic 2D `L⁴` Sobolev interpolation bound for `eval a b u` (`s > 2`). -/
theorem integral_norm_eval_four_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    ∫ x in boxDomain a b, ‖eval a b u x‖ ^ 4 ≤
      ((b 0 - a 0)⁻¹ * ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 +
        2 * ‖inclusion (by linarith : 0 ≤ s) u‖ *
          ‖partialDerivL2 (fun j ↦ b j - a j) (by linarith : 1 ≤ s) 0 u‖) *
      ((b 1 - a 1)⁻¹ * ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 +
        2 * ‖inclusion (by linarith : 0 ≤ s) u‖ *
          ‖partialDerivL2 (fun j ↦ b j - a j) (by linarith : 1 ≤ s) 1 u‖) := by
  let L : Fin 2 → ℝ := fun j ↦ b j - a j
  have hs0 : ((2 : ℕ) : ℝ) / 2 < s := by norm_num; linarith
  have hs1 : ((2 : ℕ) : ℝ) / 2 < s - 1 := by norm_num; linarith
  let dj (j : Fin 2) := partialDeriv L j (s - 1) (inclusion (by linarith : s - 1 + 1 ≤ s) u)
  have hcd := contDiff_eval a b (by norm_num; linarith : ((2 : ℕ) : ℝ) / 2 + (1 : ℕ) < s) u
  have hcu := continuous_eval a b hs0 u
  have hcu2 : Continuous fun x ↦ ‖eval a b u x‖ ^ 2 := hcu.norm.pow 2
  have hcu_d (j : Fin 2) :
      Continuous fun x ↦ ‖eval a b u x‖ * ‖eval a b (dj j) x‖ :=
    hcu.norm.mul (continuous_eval a b hs1 (dj j)).norm
  let A : ℝ → ℝ := fun x₁ ↦ (b 0 - a 0)⁻¹ * (∫ t₀ in (a 0)..(b 0), ‖eval a b u ![t₀, x₁]‖ ^ 2) +
    2 * ∫ t₀ in (a 0)..(b 0), ‖eval a b u ![t₀, x₁]‖ * ‖eval a b (dj 0) ![t₀, x₁]‖
  let B : ℝ → ℝ := fun x₀ ↦ (b 1 - a 1)⁻¹ * (∫ t₁ in (a 1)..(b 1), ‖eval a b u ![x₀, t₁]‖ ^ 2) +
    2 * ∫ t₁ in (a 1)..(b 1), ‖eval a b u ![x₀, t₁]‖ * ‖eval a b (dj 1) ![x₀, t₁]‖
  have hslice (j : Fin 2) (x : Fin 2 → ℝ) (hx : x j ∈ Set.Icc (a j) (b j)) :
      ‖eval a b u x‖ ^ 2 ≤ (b j - a j)⁻¹ *
          (∫ t in (a j)..(b j), ‖eval a b u (Function.update x j t)‖ ^ 2) +
        2 * ∫ t in (a j)..(b j), ‖eval a b u (Function.update x j t)‖ *
          ‖eval a b (dj j) (Function.update x j t)‖ := by
    have hg : ContDiff ℝ 1 fun t ↦ eval a b u (Function.update x j t) := hcd.comp
      (contDiff_pi.2 fun i ↦ by
        by_cases h : i = j
        · subst h; simp only [Function.update_self]; exact contDiff_id
        · simp [h, contDiff_const])
    have hper :
        eval a b u (Function.update x j (b j)) = eval a b u (Function.update x j (a j)) := by
      rw [show Function.update x j (b j) = fun i ↦ Function.update x j (a j) i +
        ((Pi.single j (1 : ℤ) : Fin 2 → ℤ) i : ℝ) * (b i - a i) by
        ext i; by_cases h : i = j <;> simp [h], eval_periodic hab]
    have hder (t : ℝ) : deriv (fun τ ↦ eval a b u (Function.update x j τ)) t =
        eval a b (dj j) (Function.update x j t) := by
      have hev1 (y : Fin 2 → ℝ) :
          eval a b (inclusion (by linarith : s - 1 + 1 ≤ s) u) y = eval a b u y := by
        simp only [eval_def, inclusion_coeff]
      rw [show (fun τ ↦ eval a b u (Function.update x j τ)) =
          fun τ ↦ eval a b (inclusion (by linarith : s - 1 + 1 ≤ s) u)
            (Function.update (Function.update x j t) j τ) from
        funext fun τ ↦ by rw [hev1]; congr 1; ext i; by_cases h : i = j <;> simp [h]]
      simpa only [Function.update_self] using
        (eval_partialDeriv a b hs1 j (inclusion (by linarith : s - 1 + 1 ≤ s) u)
          (Function.update x j t)).symm
    simpa only [Function.update_eq_self, hder] using
      intervalIntegral_slice_norm_sq_le (hab j) hg hper hx
  have hcs_A1 := continuous_param_swap hcu2 (a 0) (b 0)
  have hcs_A2 := continuous_param_swap (hcu_d 0) (a 0) (b 0)
  have hcs_B1 := continuous_param_pair hcu2 (a 1) (b 1)
  have hcs_B2 := continuous_param_pair (hcu_d 1) (a 1) (b 1)
  have hA_nn (x₁ : ℝ) : 0 ≤ A x₁ :=
    slice_rhs_nonneg (hab 0) _ _ (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity)
  have hB_nn (x₀ : ℝ) : 0 ≤ B x₀ :=
    slice_rhs_nonneg (hab 1) _ _ (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity)
  have hprod_le : ∫ x in boxDomain a b, ‖eval a b u x‖ ^ 4 ≤
      ∫ p : ℝ × ℝ in Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1), B p.1 * A p.2
        ∂(volume.prod volume) := by
    rw [setIntegral_boxDomain_eq_Ioo]
    refine setIntegral_mono_on (integrableOn_finTwo_Ioo (continuous_finTwo_pair (hcu.norm.pow 4)))
      (integrableOn_finTwo_Ioo ((((hcs_B1.const_mul _).add (hcs_B2.const_mul _)).comp
        continuous_fst).mul (((hcs_A1.const_mul _).add (hcs_A2.const_mul _)).comp
          continuous_snd)))
      (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨x₀, x₁⟩ hx ↦ ?_
    change ‖eval a b u ![x₀, x₁]‖ ^ 4 ≤ B x₀ * A x₁
    have hB := hslice 1 ![x₀, x₁] (Set.Ioo_subset_Icc_self hx.2)
    have hA := hslice 0 ![x₀, x₁] (Set.Ioo_subset_Icc_self hx.1)
    simp only [show ∀ t, Function.update ![x₀, x₁] 1 t = ![x₀, t] from fun t ↦ by
      ext i; fin_cases i <;> rfl] at hB
    simp only [show ∀ t, Function.update ![x₀, x₁] 0 t = ![t, x₁] from fun t ↦ by
      ext i; fin_cases i <;> rfl] at hA
    rw [show ‖eval a b u ![x₀, x₁]‖ ^ 4 =
      ‖eval a b u ![x₀, x₁]‖ ^ 2 * ‖eval a b u ![x₀, x₁]‖ ^ 2 by ring]
    exact mul_le_mul hB hA (sq_nonneg _) (hB_nn x₀)
  have hsplit_prod : ∫ p : ℝ × ℝ in Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1),
      B p.1 * A p.2 ∂(volume.prod volume) =
      (∫ x₀ in (a 0)..(b 0), B x₀) * (∫ x₁ in (a 1)..(b 1), A x₁) := by
    rw [← Measure.prod_restrict, integral_prod_mul]
    simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (hab _).le]
  have hint_A : ∫ x₁ in (a 1)..(b 1), A x₁ ≤
      (b 0 - a 0)⁻¹ * ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 +
        2 * ‖inclusion (by linarith : 0 ≤ s) u‖ *
          ‖partialDerivL2 L (by linarith : 1 ≤ s) 0 u‖ := by
    have hmul := integral_norm_eval_mul_le a b hab hs0 hs1 u (dj 0)
    rw [← partialDerivL2_eq_inclusion L (by linarith : 1 ≤ s) 0 u] at hmul
    rw [intervalIntegral.integral_add ((hcs_A1.const_mul _).intervalIntegrable _ _)
        ((hcs_A2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← setIntegral_boxDomain_finTwo_symm a b hab hcu2,
      ← setIntegral_boxDomain_finTwo_symm a b hab (hcu_d 0),
      integral_norm_eval_sq_eq a b hab hs0 u]; linarith
  have hint_B : ∫ x₀ in (a 0)..(b 0), B x₀ ≤
      (b 1 - a 1)⁻¹ * ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 +
        2 * ‖inclusion (by linarith : 0 ≤ s) u‖ *
          ‖partialDerivL2 L (by linarith : 1 ≤ s) 1 u‖ := by
    have hmul := integral_norm_eval_mul_le a b hab hs0 hs1 u (dj 1)
    rw [← partialDerivL2_eq_inclusion L (by linarith : 1 ≤ s) 1 u] at hmul
    rw [intervalIntegral.integral_add ((hcs_B1.const_mul _).intervalIntegrable _ _)
        ((hcs_B2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← setIntegral_boxDomain_finTwo a b hab hcu2,
      ← setIntegral_boxDomain_finTwo a b hab (hcu_d 1),
      integral_norm_eval_sq_eq a b hab hs0 u]; linarith
  exact hprod_le.trans (hsplit_prod.trans_le ((mul_le_mul hint_B hint_A
    (intervalIntegral.integral_nonneg (hab 1).le fun x₁ _ ↦ hA_nn x₁)
    ((intervalIntegral.integral_nonneg (hab 0).le fun x₀ _ ↦ hB_nn x₀).trans hint_B)).trans_eq
    (_root_.mul_comm _ _)))

private theorem ladyzhenskaya_factor_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : 1 ≤ s) {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s}
    (hu : IsZeroMean u) (j : Fin 2) : (b j - a j)⁻¹ * ‖inclusion hs0 u‖ ^ 2 +
        2 * ‖inclusion hs0 u‖ * ‖partialDerivL2 (fun i ↦ b i - a i) hs1 j u‖ ≤
      (maxLen (fun i ↦ b i - a i) / (2 * Real.pi * (b j - a j)) + 2) *
        ‖inclusion hs0 u‖ * ‖fracLaplacianL2 (fun i ↦ b i - a i) 1 hs1 u‖ := by
  let L : Fin 2 → ℝ := fun i ↦ b i - a i
  have hL : 0 < b j - a j := sub_pos.2 (hab j)
  have hmin_eq : maxLen L / (2 * Real.pi * (b j - a j)) * minFreq L = (b j - a j)⁻¹ := by
    rw [minFreq_def]; field_simp [hL.ne', Real.pi_pos.ne', (maxLen_pos L (by norm_num)).ne']
  have h1 : (b j - a j)⁻¹ * ‖inclusion hs0 u‖ ≤
      maxLen L / (2 * Real.pi * (b j - a j)) * ‖fracLaplacianL2 L 1 hs1 u‖ := by
    rw [← hmin_eq, _root_.mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
      mul_norm_inclusion_le_norm_fracLaplacianL2 zero_le_one hs0 hs1 hu)
      (div_nonneg (maxLen_nonneg L) (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hL.le))
  have h2 := norm_partialDerivL2_le_norm_fracLaplacianL2 L hs1 j u
  nlinarith [norm_nonneg (inclusion hs0 u)]

private theorem ladyzhenskaya_const_box_prod_le (a b : Fin 2 → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hba : ∀ j, b j - a j = L₀) :
    (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 0 - a 0)) + 2) *
        (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 1 - a 1)) + 2) ≤ 9 := by
  let L : Fin 2 → ℝ := fun j ↦ b j - a j
  have hmax : maxLen L = L₀ := by
    have hmin := minFreq_eq_of_const (d := 2) hL₀ (by norm_num)
    rw [minFreq_def, ← show L = fun _ : Fin 2 ↦ L₀ from funext hba] at hmin
    field_simp [(maxLen_pos L (by norm_num)).ne', hL₀.ne', Real.pi_pos.ne'] at hmin
    exact hmin.symm
  have hcoeff (j : Fin 2) : maxLen L / (2 * Real.pi * (b j - a j)) + 2 ≤ 3 := by
    rw [hmax, hba j]
    have : L₀ / (2 * Real.pi * L₀) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.two_le_pi]
    linarith
  have h1 : 0 ≤ b 1 - a 1 := by linarith [hba 1]
  have hnn : 0 ≤ maxLen L / (2 * Real.pi * (b 1 - a 1)) + 2 := by
    have := maxLen_nonneg L; positivity
  exact (mul_le_mul (hcoeff 0) (hcoeff 1) hnn (by norm_num)).trans_eq (by norm_num)

private theorem aniso_factor_sq_le_ladyzhenskaya (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : 1 ≤ s) {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s}
    (hu : IsZeroMean u) : ((b 0 - a 0)⁻¹ * ‖inclusion hs0 u‖ ^ 2 +
        2 * ‖inclusion hs0 u‖ * ‖partialDerivL2 (fun j ↦ b j - a j) hs1 0 u‖) *
      ((b 1 - a 1)⁻¹ * ‖inclusion hs0 u‖ ^ 2 +
        2 * ‖inclusion hs0 u‖ * ‖partialDerivL2 (fun j ↦ b j - a j) hs1 1 u‖) ≤
      (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 0 - a 0)) + 2) *
        (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 1 - a 1)) + 2) *
        ‖inclusion hs0 u‖ ^ 2 * ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 hs1 u‖ ^ 2 := by
  have hf (j : Fin 2) := ladyzhenskaya_factor_le a b hab hs0 hs1 hu j
  have hnn (j : Fin 2) : 0 ≤ (b j - a j)⁻¹ * ‖inclusion hs0 u‖ ^ 2 +
      2 * ‖inclusion hs0 u‖ * ‖partialDerivL2 (fun i ↦ b i - a i) hs1 j u‖ := by
    have := (sub_pos.2 (hab j)).le; positivity
  exact (mul_le_mul (hf 0) (hf 1) (hnn 1) ((hnn 0).trans (hf 0))).trans_eq (by ring)
private theorem anisoBound_le_ladyzhenskaya (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : 1 ≤ s) {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s}
    (hu : IsZeroMean u) :
    anisoBound (b 0 - a 0) (b 1 - a 1) ‖inclusion hs0 u‖
        ‖partialDerivL2 (fun j ↦ b j - a j) hs1 0 u‖
        ‖partialDerivL2 (fun j ↦ b j - a j) hs1 1 u‖ ≤
      Real.sqrt ((maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 0 - a 0)) + 2) *
          (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 1 - a 1)) + 2)) *
        ‖inclusion hs0 u‖ * ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 hs1 u‖ := by
  let c (j : Fin 2) := maxLen (fun i ↦ b i - a i) / (2 * Real.pi * (b j - a j)) + 2
  have h0 : 0 ≤ b 0 - a 0 := (sub_pos.2 (hab 0)).le
  have h1 : 0 ≤ b 1 - a 1 := (sub_pos.2 (hab 1)).le
  have hm := maxLen_nonneg (fun i ↦ b i - a i)
  refine (Real.sqrt_le_sqrt (aniso_factor_sq_le_ladyzhenskaya a b hab hs0 hs1 hu)).trans_eq ?_
  rw [show c 0 * c 1 * ‖inclusion hs0 u‖ ^ 2 * ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 hs1 u‖ ^ 2 =
      (c 0 * c 1) * (‖inclusion hs0 u‖ * ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 hs1 u‖) ^ 2 by
      ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    ← _root_.mul_assoc (Real.sqrt _)]

/-- **2D periodic Ladyzhenskaya inequality** on `boxDomain a b` for zero-mean fields `u ∈ Hˢ`
(`s > 2`). -/
theorem integral_norm_eval_four_le_ladyzhenskaya (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : 2 < s) {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hu : IsZeroMean u) :
    ∫ x in boxDomain a b, ‖eval a b u x‖ ^ 4 ≤
      (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 0 - a 0)) + 2) *
        (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 1 - a 1)) + 2) *
        ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 *
        ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 (by linarith : 1 ≤ s) u‖ ^ 2 :=
  (integral_norm_eval_four_le a b hab hs u).trans
    (aniso_factor_sq_le_ladyzhenskaya a b hab (by linarith) (by linarith) hu)

/-- Isotropic square-box **2D periodic Ladyzhenskaya inequality** with explicit constant `9`. -/
theorem integral_norm_eval_four_le_const_box (a b : Fin 2 → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hba : ∀ j, b j - a j = L₀) {s : ℝ} (hs : 2 < s)
    {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hu : IsZeroMean u) :
    ∫ x in boxDomain a b, ‖eval a b u x‖ ^ 4 ≤ 9 * ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 *
        ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 (by linarith : 1 ≤ s) u‖ ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_right (ladyzhenskaya_const_box_prod_le a b hL₀ hba)
    (show 0 ≤ ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 *
      ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 (by linarith : 1 ≤ s) u‖ ^ 2 by positivity)
  linarith [integral_norm_eval_four_le_ladyzhenskaya a b (fun j ↦ by linarith [hba j]) hs hu]

private theorem toReal_eLpNorm_four_sq_eq {a b : Fin 2 → ℝ} {f : (Fin 2 → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (boxDomain a b))) :
    (eLpNorm f 4 (volume.restrict (boxDomain a b))).toReal ^ 2 =
      Real.sqrt (∫ x in boxDomain a b, ‖f x‖ ^ 4) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hf,
    show (4 : ℝ≥0∞).toReal = 4 by norm_num, Real.sqrt_eq_rpow]
  simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  rw [← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]; norm_num
private theorem eLpNorm_four_sq_of_integral_le {a b : Fin 2 → ℝ} {f : (Fin 2 → ℝ) → ℂ}
    (hf : MemLp f 4 (volume.restrict (boxDomain a b))) {C : ℝ} (hC : 0 ≤ C)
    (hint : ∫ x in boxDomain a b, ‖f x‖ ^ 4 ≤ C ^ 2) :
    eLpNorm f 4 (volume.restrict (boxDomain a b)) ^ 2 ≤ ENNReal.ofReal C := by
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by
    rw [toReal_eLpNorm_four_sq_eq hf.aestronglyMeasurable]; exact Real.sqrt_le_iff.2 ⟨hC, hint⟩)
private theorem memLp_eval_four {a b : Fin 2 → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : ((2 : ℕ) : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    MemLp (eval a b u) 4 (volume.restrict (boxDomain a b)) :=
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  MemLp.of_bound (continuous_eval a b hs u).aestronglyMeasurable
    (embeddingConst (fun j ↦ b j - a j) s * ‖u‖) (Eventually.of_forall (norm_eval_le a b hs u))
private theorem eLpNorm_eval_four_sq_le_general {a b : Fin 2 → ℝ} (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : 2 < s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    eLpNorm (eval a b u) 4 (volume.restrict (boxDomain a b)) ^ 2 ≤
      ENNReal.ofReal (anisoBound (b 0 - a 0) (b 1 - a 1) ‖inclusion (by linarith : 0 ≤ s) u‖
        ‖partialDerivL2 (fun j ↦ b j - a j) (by linarith : 1 ≤ s) 0 u‖
        ‖partialDerivL2 (fun j ↦ b j - a j) (by linarith : 1 ≤ s) 1 u‖) := by
  refine eLpNorm_four_sq_of_integral_le (memLp_eval_four hab (by norm_num; linarith) u)
    (Real.sqrt_nonneg _) ?_
  have h0 : 0 ≤ b 0 - a 0 := (sub_pos.2 (hab 0)).le
  have h1 : 0 ≤ b 1 - a 1 := (sub_pos.2 (hab 1)).le
  rw [anisoBound, Real.sq_sqrt (by positivity)]; exact integral_norm_eval_four_le a b hab hs u

/-- `eLpNorm` form of the 2D periodic Ladyzhenskaya inequality for `eval a b u` (`s > 2`). -/
theorem eLpNorm_eval_four_sq_le_ladyzhenskaya (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : 2 < s) {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hu : IsZeroMean u) :
    eLpNorm (eval a b u) 4 (volume.restrict (boxDomain a b)) ^ 2 ≤
      ENNReal.ofReal
        (Real.sqrt ((maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 0 - a 0)) + 2) *
            (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 1 - a 1)) + 2)) *
          ‖inclusion (by linarith : 0 ≤ s) u‖ *
          ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 (by linarith : 1 ≤ s) u‖) :=
  (eLpNorm_eval_four_sq_le_general hab hs u).trans (ENNReal.ofReal_le_ofReal
    (anisoBound_le_ladyzhenskaya a b hab (by linarith) (by linarith) hu))

/-- Isotropic square-box `eLpNorm` Ladyzhenskaya inequality for `eval a b u` (`s > 2`). -/
theorem eLpNorm_eval_four_sq_le_const_box (a b : Fin 2 → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hba : ∀ j, b j - a j = L₀) {s : ℝ} (hs : 2 < s)
    {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hu : IsZeroMean u) :
    eLpNorm (eval a b u) 4 (volume.restrict (boxDomain a b)) ^ 2 ≤
      ENNReal.ofReal (3 * ‖inclusion (by linarith : 0 ≤ s) u‖ *
        ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 (by linarith : 1 ≤ s) u‖) :=
  eLpNorm_four_sq_of_integral_le (memLp_eval_four (fun j ↦ by linarith [hba j])
    (by norm_num; linarith) u) (by positivity)
    ((integral_norm_eval_four_le_const_box a b hL₀ hba hs hu).trans_eq (by ring))

private theorem lp_eLpNorm_eq_ofReal_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (f : Lp ℂ p μ) : eLpNorm (⇑f) p μ = ENNReal.ofReal ‖f‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
private theorem tendsto_proj_diff_norm {d : ℕ} (L : Fin d → ℝ) (w : PeriodicBoxSobolev L 0) :
    Tendsto (fun p : ℕ × ℕ ↦ ‖proj L 0 p.1 w - proj L 0 p.2 w‖) atTop (𝓝 0) := by
  have h := tendsto_proj L 0 w; rw [← prod_atTop_atTop_eq]
  simpa only [Function.comp_def, sub_self, norm_zero] using
    ((h.comp tendsto_fst).sub (h.comp tendsto_snd)).norm
private theorem memLp_and_eLpNorm_toL2_four_aux (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : 1 ≤ s) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    MemLp (toL2 a b hab (inclusion (by linarith : 0 ≤ s) u)) 4 (volume.restrict (boxDomain a b)) ∧
      eLpNorm (toL2 a b hab (inclusion (by linarith : 0 ≤ s) u)) 4
          (volume.restrict (boxDomain a b)) ^ 2 ≤
        ENNReal.ofReal (anisoBound (b 0 - a 0) (b 1 - a 1) ‖inclusion (by linarith : 0 ≤ s) u‖
          ‖partialDerivL2 (fun j ↦ b j - a j) hs 0 u‖
          ‖partialDerivL2 (fun j ↦ b j - a j) hs 1 u‖) := by
  let L : Fin 2 → ℝ := fun j ↦ b j - a j; let μ := volume.restrict (boxDomain a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hab
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let inc := inclusion (by linarith : 0 ≤ s) u
  let pd (j : Fin 2) := partialDerivL2 L hs j u
  let uN : ℕ → PeriodicBoxSobolev L 3 := fun N ↦ projLift L s 3 N u
  have hmemN (N : ℕ) : MemLp (eval a b (uN N)) 4 μ :=
    memLp_eval_four hab (by norm_num : ((2 : ℕ) : ℝ) / 2 < 3) (uN N)
  let FN : ℕ → Lp ℂ 4 μ := fun N ↦ (hmemN N).toLp (eval a b (uN N))
  have hinc_proj (N : ℕ) : inclusion (by linarith : (0 : ℝ) ≤ 3) (uN N) = proj L 0 N inc := by
    ext k; simp [uN, inc]
  have hpd_proj (j : Fin 2) (N : ℕ) :
      partialDerivL2 L (by linarith : (1 : ℝ) ≤ 3) j (uN N) = proj L 0 N (pd j) := by
    ext k; simp [uN, pd]
  let Δu (M N : ℕ) := proj L 0 M inc - proj L 0 N inc
  let Δpd (j : Fin 2) (M N : ℕ) := proj L 0 M (pd j) - proj L 0 N (pd j)
  let D (M N : ℕ) : ℝ := anisoBound (b 0 - a 0) (b 1 - a 1) ‖Δu M N‖ ‖Δpd 0 M N‖ ‖Δpd 1 M N‖
  have hFN_diff (M N : ℕ) : ‖FN M - FN N‖ ^ 2 ≤ D M N := by
    have hae : ((FN M - FN N : Lp ℂ 4 μ) : (Fin 2 → ℝ) → ℂ) =ᵐ[μ] eval a b (uN M - uN N) := by
      filter_upwards [Lp.coeFn_sub (FN M) (FN N), (hmemN M).coeFn_toLp, (hmemN N).coeFn_toLp]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, eval_sub a b (by norm_num : ((2 : ℕ) : ℝ) / 2 < 3)]
    have h4 : eLpNorm ((FN M - FN N : Lp ℂ 4 μ) : (Fin 2 → ℝ) → ℂ) 4 μ ^ 2 ≤
        ENNReal.ofReal (D M N) := by
      rw [eLpNorm_congr_ae hae]
      simpa only [L, D, map_sub, hinc_proj, hpd_proj] using
        eLpNorm_eval_four_sq_le_general hab (by norm_num : (2 : ℝ) < 3) (uN M - uN N)
    rwa [Lp.norm_def, ← ENNReal.toReal_pow,
      ← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ D M N from Real.sqrt_nonneg _),
      ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top _))]
  have hD_lim : Tendsto (fun p : ℕ × ℕ ↦ D p.1 p.2) atTop (𝓝 0) := by
    have ht0 := tendsto_proj_diff_norm L inc
    have hfac (j : Fin 2) : Tendsto (fun p : ℕ × ℕ ↦ (b j - a j)⁻¹ * ‖Δu p.1 p.2‖ ^ 2 +
        2 * ‖Δu p.1 p.2‖ * ‖Δpd j p.1 p.2‖) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, MulZeroClass.mul_zero, add_zero] using
        (tendsto_const_nhds.mul (ht0.pow 2)).add
          ((tendsto_const_nhds.mul ht0).mul (tendsto_proj_diff_norm L (pd j)))
    have hmul : Tendsto (fun p : ℕ × ℕ ↦
        ((b 0 - a 0)⁻¹ * ‖Δu p.1 p.2‖ ^ 2 + 2 * ‖Δu p.1 p.2‖ * ‖Δpd 0 p.1 p.2‖) *
        ((b 1 - a 1)⁻¹ * ‖Δu p.1 p.2‖ ^ 2 + 2 * ‖Δu p.1 p.2‖ * ‖Δpd 1 p.1 p.2‖))
        atTop (𝓝 0) := by simpa only [MulZeroClass.mul_zero] using (hfac 0).mul (hfac 1)
    simpa only [Function.comp_def, D, anisoBound, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hmul
  have hCauchy : CauchySeq FN := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_)
      (by simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hD_lim)
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hFN_diff p.1 p.2)
  obtain ⟨(f4 : Lp ℂ 4 μ), hf4⟩ := cauchySeq_tendsto_of_complete hCauchy
  let gL2 : Lp ℂ 2 μ := toL2 a b hab inc
  have hL2_zero : eLpNorm ((f4 : (Fin 2 → ℝ) → ℂ) - ⇑gL2) 2 μ = 0 := by
    have h_lim4 : Tendsto (fun N : ℕ ↦ eLpNorm ((f4 : (Fin 2 → ℝ) → ℂ) - ⇑(FN N)) 4 μ)
        atTop (𝓝 0) := by
      simp_rw [fun N ↦ show eLpNorm ((f4 : (Fin 2 → ℝ) → ℂ) - ⇑(FN N)) 4 μ =
          ENNReal.ofReal ‖f4 - FN N‖ by
        rw [eLpNorm_congr_ae (Lp.coeFn_sub f4 (FN N)).symm, lp_eLpNorm_eq_ofReal_norm],
        ← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_iff_norm_sub_tendsto_zero.1 hf4).congr fun N ↦ norm_sub_rev _ _)
    have h1 : Tendsto (fun N ↦ eLpNorm ((f4 : (Fin 2 → ℝ) → ℂ) - ⇑(FN N)) 2 μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        simpa only [MulZeroClass.zero_mul] using ENNReal.Tendsto.mul_const h_lim4
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))))
        (fun _ ↦ zero_le) fun N ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (by norm_num : (2 : ℝ≥0∞) ≤ 4)
          ((Lp.aestronglyMeasurable f4).sub (Lp.aestronglyMeasurable (FN N)))
    have h2 : Tendsto (fun N : ℕ ↦ eLpNorm (⇑(FN N) - ⇑gL2) 2 μ) atTop (𝓝 0) := by
      have h_eq (N : ℕ) :
          eLpNorm (⇑(FN N) - ⇑gL2) 2 μ = ENNReal.ofReal ‖proj L 0 N inc - inc‖ := by
        have h2a := toL2_inclusion_ae_eq_eval a b hab (by norm_num : ((2 : ℕ) : ℝ) / 2 < 3) (uN N)
        rw [hinc_proj N] at h2a
        have hae : (⇑(FN N) - ⇑gL2 : (Fin 2 → ℝ) → ℂ) =ᵐ[μ]
            ⇑(toL2 a b hab (proj L 0 N inc) - gL2) := by
          filter_upwards [(hmemN N).coeFn_toLp, h2a,
            Lp.coeFn_sub (toL2 a b hab (proj L 0 N inc)) gL2] with x hx1 hx2 hx3
          rw [Pi.sub_apply, hx1, ← hx2, hx3, Pi.sub_apply]
        rw [eLpNorm_congr_ae hae, ← map_sub, ← norm_toL2 a b hab, lp_eLpNorm_eq_ofReal_norm]
      simp_rw [h_eq, ← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_proj L 0 inc))
    refine le_antisymm (ge_of_tendsto (by simpa only [add_zero] using h1.add h2)
      (Eventually.of_forall fun N ↦ ?_)) zero_le
    rw [show ((f4 : (Fin 2 → ℝ) → ℂ) - ⇑gL2) =
      ((f4 : (Fin 2 → ℝ) → ℂ) - ⇑(FN N)) + (⇑(FN N) - ⇑gL2) by ext x; simp]
    exact eLpNorm_add_le one_le_two
  have h_ae : (f4 : (Fin 2 → ℝ) → ℂ) =ᵐ[μ] ⇑gL2 :=
    ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hL2_zero).mono fun _ hx ↦
      sub_eq_zero.1 hx
  refine ⟨(Lp.memLp f4).ae_eq h_ae, ?_⟩
  have h_FN_bd (N : ℕ) : eLpNorm (⇑(FN N)) 4 μ ^ 2 ≤
      ENNReal.ofReal (anisoBound (b 0 - a 0) (b 1 - a 1) ‖inc‖ ‖pd 0‖ ‖pd 1‖) := by
    rw [eLpNorm_congr_ae (hmemN N).coeFn_toLp]
    refine (eLpNorm_eval_four_sq_le_general hab (by norm_num : (2 : ℝ) < 3) (uN N)).trans
      (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
    rw [hinc_proj N, hpd_proj 0 N, hpd_proj 1 N]
    have := norm_proj_le L 0 N inc; have := norm_proj_le L 0 N (pd 0)
    have := norm_proj_le L 0 N (pd 1); have := inv_nonneg.2 (sub_pos.2 (hab 0)).le
    have := inv_nonneg.2 (sub_pos.2 (hab 1)).le; gcongr
  have h_lim_sq :
      Tendsto (fun N ↦ eLpNorm (⇑(FN N)) 4 μ ^ 2) atTop (𝓝 (eLpNorm (⇑f4) 4 μ ^ 2)) := by
    simp_rw [fun g : Lp ℂ 4 μ ↦ show eLpNorm (⇑g) 4 μ ^ 2 = ENNReal.ofReal (‖g‖ ^ 2) by
      rw [lp_eLpNorm_eq_ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((continuous_norm.tendsto f4).comp hf4).pow 2)
  rw [eLpNorm_congr_ae h_ae.symm]; exact le_of_tendsto h_lim_sq (Eventually.of_forall h_FN_bd)

/-- For `1 ≤ s`, `toL2 a b hab (inclusion _ u)` belongs to `L⁴(boxDomain a b)`. -/
theorem memLp_toL2_four (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ} (hs : 1 ≤ s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    MemLp (toL2 a b hab (inclusion (by linarith : 0 ≤ s) u)) 4
      (volume.restrict (boxDomain a b)) :=
  (memLp_and_eLpNorm_toL2_four_aux a b hab hs u).1

/-- General anisotropic `L⁴` interpolation estimate for `1 ≤ s`. -/
theorem eLpNorm_toL2_four_sq_le (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ} (hs : 1 ≤ s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    eLpNorm (toL2 a b hab (inclusion (by linarith : 0 ≤ s) u)) 4
        (volume.restrict (boxDomain a b)) ^ 2 ≤ ENNReal.ofReal
        (Real.sqrt (((b 0 - a 0)⁻¹ * ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 +
            2 * ‖inclusion (by linarith : 0 ≤ s) u‖ *
              ‖partialDerivL2 (fun j ↦ b j - a j) hs 0 u‖) *
          ((b 1 - a 1)⁻¹ * ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 +
            2 * ‖inclusion (by linarith : 0 ≤ s) u‖ *
              ‖partialDerivL2 (fun j ↦ b j - a j) hs 1 u‖))) :=
  (memLp_and_eLpNorm_toL2_four_aux a b hab hs u).2

/-- **2D periodic Ladyzhenskaya inequality** in `L⁴` for all `1 ≤ s` and zero-mean `u ∈ Hˢ`. -/
theorem eLpNorm_toL2_four_sq_le_ladyzhenskaya (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : 1 ≤ s) {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hu : IsZeroMean u) :
    eLpNorm (toL2 a b hab (inclusion (by linarith : 0 ≤ s) u)) 4
        (volume.restrict (boxDomain a b)) ^ 2 ≤ ENNReal.ofReal
        (Real.sqrt ((maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 0 - a 0)) + 2) *
            (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 1 - a 1)) + 2)) *
          ‖inclusion (by linarith : 0 ≤ s) u‖ *
          ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 hs u‖) :=
  (eLpNorm_toL2_four_sq_le a b hab hs u).trans
    (ENNReal.ofReal_le_ofReal (anisoBound_le_ladyzhenskaya a b hab (by linarith) hs hu))

/-- Isotropic square-box `eLpNorm` Ladyzhenskaya inequality in `L⁴` for all `1 ≤ s`. -/
theorem eLpNorm_toL2_four_sq_le_const_box (a b : Fin 2 → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hba : ∀ j, b j - a j = L₀) {s : ℝ} (hs : 1 ≤ s)
    {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hu : IsZeroMean u) :
    eLpNorm (toL2 a b (fun j ↦ by linarith [hba j]) (inclusion (by linarith : 0 ≤ s) u)) 4
        (volume.restrict (boxDomain a b)) ^ 2 ≤
      ENNReal.ofReal (3 * ‖inclusion (by linarith : 0 ≤ s) u‖ *
        ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 hs u‖) := by
  have hprod : Real.sqrt ((maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 0 - a 0)) + 2) *
      (maxLen (fun j ↦ b j - a j) / (2 * Real.pi * (b 1 - a 1)) + 2)) ≤ 3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, (ladyzhenskaya_const_box_prod_le a b hL₀ hba).trans_eq
      (by norm_num)⟩
  exact (eLpNorm_toL2_four_sq_le_ladyzhenskaya a b (fun j ↦ by linarith [hba j]) hs hu).trans
    (ENNReal.ofReal_le_ofReal (by gcongr))

/-- Isotropic square-box `L⁴` integral Ladyzhenskaya inequality for `toL2` at all `1 ≤ s`. -/
theorem integral_norm_toL2_four_le_const_box (a b : Fin 2 → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hba : ∀ j, b j - a j = L₀) {s : ℝ} (hs : 1 ≤ s)
    {u : PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hu : IsZeroMean u) :
    ∫ x in boxDomain a b,
        ‖(toL2 a b (fun j ↦ by linarith [hba j]) (inclusion (by linarith : 0 ≤ s) u)) x‖ ^ 4 ≤
      9 * ‖inclusion (by linarith : 0 ≤ s) u‖ ^ 2 *
        ‖fracLaplacianL2 (fun j ↦ b j - a j) 1 hs u‖ ^ 2 := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNorm_toL2_four_sq_le_const_box a b hL₀ hba hs hu)
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), toReal_eLpNorm_four_sq_eq
    (memLp_toL2_four a b (fun j ↦ by linarith [hba j]) hs u).aestronglyMeasurable] at h1
  exact (Real.sqrt_le_iff.1 h1).2.trans_eq (by ring)

end Ladyzhenskaya

end PeriodicBox
