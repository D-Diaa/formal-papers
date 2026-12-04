module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chang–Cooper and Scharfetter–Gummel Structure-Preserving Schemes

Analytic and matrix-theoretic foundations of the Chang–Cooper (1970) and Scharfetter–Gummel (1969)
exponential-fitting discretizations for linear drift-diffusion and Fokker–Planck equations:

1. **Unconditional resolvent positivity for column-zero-sum Metzler matrices (`Matrix.*`)**: strict
   column diagonal dominance, invertibility, entrywise nonnegativity, and mass conservation of
   `(1 - τ • L)⁻¹` for all `τ ≥ 0`.
2. **Bernoulli function and Chang–Cooper convex weight (`NumericalAnalysis.*`)**: `bernoulliFun`
   and `changCooperWeight`, with functional equations, continuity, sharp hyperbolic quadratic
   bounds `0 ≤ B(z) - (1 - z / 2) ≤ z ^ 2 / 12`, strict convex enclosure `0 < δ(z) < 1`, and
   midpoint proximity `|δ(z) - 1 / 2| ≤ |z| / 12`.
3. **Two-point numerical flux, equilibrium capture, and midpoint consistency**: `changCooperInterp`
   and `changCooperFlux`, Scharfetter–Gummel Bernoulli representation, constant- and
   variable-coefficient zero-flux Gibbs equilibrium characterizations, and quantitative `O(h ^ 2)`
   midpoint consistency for `C^3` profiles.
4. **One-dimensional `(N + 1)`-cell zero-flux Chang–Cooper operator**: `changCooper1DMatrix`,
   summation by parts, Metzler and zero-column-sum conservation laws, exact stationary profile
   `changCooperGibbsProfile` spanning `ker L`, inverse-Gibbs weighted Dirichlet form, unconditional
   backward-Euler positivity and Crank–Nicolson weighted-`ℓ²` contractivity, conditional
   Crank–Nicolson positivity under the diagonal step bound, and three-cell witnesses.

## Main declarations

- `Matrix.IsMetzler.isStrictlyColDiagDominant_one_sub_smul_of_colSum_eq_zero`,
  `Matrix.IsMetzler.isUnit_one_sub_smul_of_colSum_eq_zero`,
  `Matrix.IsMetzler.isEntrywiseNonneg_inv_one_sub_smul_of_colSum_eq_zero`,
  `Matrix.IsMetzler.sum_inv_one_sub_smul_mulVec_of_colSum_eq_zero`.
- `NumericalAnalysis.bernoulliFun`, `NumericalAnalysis.bernoulliFun_pos`,
  `NumericalAnalysis.bernoulliFun_neg_sub_self`, `NumericalAnalysis.bernoulliFun_neg_eq_exp_mul`,
  `NumericalAnalysis.bernoulliFun_sub_one_add_half_nonneg`,
  `NumericalAnalysis.bernoulliFun_sub_one_add_half_le`,
  `NumericalAnalysis.abs_bernoulliFun_sub_one_sub_half_le`,
  `NumericalAnalysis.continuous_bernoulliFun`.
- `NumericalAnalysis.changCooperWeight`,
  `NumericalAnalysis.one_sub_mul_changCooperWeight_eq_bernoulliFun`,
  `NumericalAnalysis.one_add_mul_one_sub_changCooperWeight_eq_bernoulliFun_neg`,
  `NumericalAnalysis.changCooperWeight_neg`,
  `NumericalAnalysis.abs_changCooperWeight_sub_half_le`,
  `NumericalAnalysis.changCooperWeight_mem_Ioo`,
  `NumericalAnalysis.continuous_changCooperWeight`.
- `NumericalAnalysis.changCooperInterp`, `NumericalAnalysis.changCooperFlux`,
  `NumericalAnalysis.changCooperInterp_mem_Icc`, `NumericalAnalysis.changCooperFlux_eq_bernoulli`,
  `NumericalAnalysis.changCooperFlux_eq_zero_iff`,
  `NumericalAnalysis.changCooperFlux_integral_eq_zero_iff`,
  `NumericalAnalysis.abs_changCooperFlux_sub_exact_le`.
- `NumericalAnalysis.changCooper1DFluxVec`, `NumericalAnalysis.changCooper1DMatrix`,
  `NumericalAnalysis.isMetzler_changCooper1DMatrix`,
  `NumericalAnalysis.colSum_changCooper1DMatrix_eq_zero`,
  `NumericalAnalysis.sum_changCooper1DMatrix_mulVec_eq_zero`,
  `NumericalAnalysis.changCooperGibbsProfile`,
  `NumericalAnalysis.changCooper1DMatrix_mulVec_gibbsProfile`,
  `NumericalAnalysis.changCooper1DMatrix_mulVec_eq_zero_iff`,
  `NumericalAnalysis.changCooperWeightedInner`, `NumericalAnalysis.changCooperWeightedNorm`,
  `NumericalAnalysis.changCooperWeightedInner_mulVec`,
  `NumericalAnalysis.changCooperCrankNicolsonMatrix`,
  `NumericalAnalysis.changCooperCrankNicolson_weightedNorm_le`,
  `NumericalAnalysis.changCooperCrankNicolson_nonneg_of_diag_bound`,
  `NumericalAnalysis.exists_changCooperCrankNicolson_neg_fin3`.
-/

public section

open Filter
open scoped Matrix Topology

/-! ### 1. Unconditional Resolvent Positivity for Column-Zero-Sum Metzler Matrices -/

namespace Matrix

section MetzlerColZeroSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any finite Metzler matrix `L : Matrix ι ι ℝ` with zero column sums `∑ i, L i j = 0` and any
`τ ≥ 0`, the backward-Euler matrix `1 - τ • L` is strictly column diagonally dominant. -/
theorem IsMetzler.isStrictlyColDiagDominant_one_sub_smul_of_colSum_eq_zero
    {L : Matrix ι ι ℝ} (hL : L.IsMetzler) (hcol : ∀ j, ∑ i, L i j = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 - τ • L).IsStrictlyColDiagDominant := by
  rw [isStrictlyColDiagDominant_iff]
  intro j
  rw [offDiagColSum_def]
  have hsplit : L j j + ∑ i ∈ Finset.univ.erase j, L i j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ L i j) (Finset.mem_univ j)]; exact hcol j
  have hoff_sum : ∑ i ∈ Finset.univ.erase j, L i j = -L j j := eq_neg_of_add_eq_zero_right hsplit
  have hoff_nonneg : 0 ≤ -L j j := by
    rw [← hoff_sum]; exact Finset.sum_nonneg fun i hi ↦ hL.offDiag (Finset.mem_erase.mp hi).1
  have hsum_norm : (∑ i ∈ Finset.univ.erase j, ‖(1 - τ • L) i j‖) = τ * (-L j j) := by
    calc (∑ i ∈ Finset.univ.erase j, ‖(1 - τ • L) i j‖)
        = ∑ i ∈ Finset.univ.erase j, τ * L i j := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            have hval : (1 - τ • L) i j = -(τ * L i j) := by simp [hij]
            rw [hval, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hτ (hL.offDiag hij))]
      _ = τ * (-L j j) := by rw [← Finset.mul_sum, hoff_sum]
  have hdiag_norm : ‖(1 - τ • L) j j‖ = 1 + τ * (-L j j) := by
    have hpos : 0 ≤ 1 - τ * L j j := by nlinarith
    have hval : (1 - τ • L) j j = 1 - τ * L j j := by simp
    rw [hval, Real.norm_eq_abs, abs_of_nonneg hpos]; ring
  rw [hsum_norm, hdiag_norm]; linarith

/-- For any finite Metzler matrix `L : Matrix ι ι ℝ` with zero column sums and any `τ ≥ 0`,
`1 - τ • L` is invertible in `Matrix ι ι ℝ`. -/
theorem IsMetzler.isUnit_one_sub_smul_of_colSum_eq_zero
    {L : Matrix ι ι ℝ} (hL : L.IsMetzler) (hcol : ∀ j, ∑ i, L i j = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsUnit (1 - τ • L) :=
  (hL.isStrictlyColDiagDominant_one_sub_smul_of_colSum_eq_zero hcol hτ).isUnit

/-- **Unconditional backward-Euler resolvent positivity**: if `L : Matrix ι ι ℝ` is Metzler with
`∑ i, L i j = 0` for all `j`, then `(1 - τ • L)⁻¹` is entrywise nonnegative for every `τ ≥ 0`. -/
theorem IsMetzler.isEntrywiseNonneg_inv_one_sub_smul_of_colSum_eq_zero
    {L : Matrix ι ι ℝ} (hL : L.IsMetzler) (hcol : ∀ j, ∑ i, L i j = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((1 - τ • L)⁻¹).IsEntrywiseNonneg := by
  have hunit : IsUnit (1 - τ • L) := hL.isUnit_one_sub_smul_of_colSum_eq_zero hcol hτ
  have htr_mat : (1 - τ • Lᵀ)ᵀ = 1 - τ • L := by
    rw [transpose_sub, transpose_one, transpose_smul, transpose_transpose]
  have hdet_T : IsUnit (1 - τ • Lᵀ).det := by
    have hd : (1 - τ • Lᵀ).det = (1 - τ • L).det := by rw [← det_transpose, htr_mat]
    rw [hd]; exact (isUnit_iff_isUnit_det _).mp hunit
  have hinv_T : ((1 - τ • Lᵀ)⁻¹).IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff_forall_mulVec_nonneg]
    intro b hb i
    have hne : Finset.univ.Nonempty := ⟨i, Finset.mem_univ i⟩
    set x : ι → ℝ := (1 - τ • Lᵀ)⁻¹ *ᵥ b
    obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ x hne
    have hx_eq : (1 - τ • Lᵀ) *ᵥ x = b := by
      dsimp [x]; rw [mulVec_mulVec, mul_nonsing_inv _ hdet_T, one_mulVec]
    have hrow : b i₀ = x i₀ - τ * ∑ j : ι, L j i₀ * (x j - x i₀) := by
      have hi₀ : b i₀ = ((1 - τ • Lᵀ) *ᵥ x) i₀ := (congr_fun hx_eq i₀).symm
      rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi₀
      have hmul : (Lᵀ *ᵥ x) i₀ = ∑ j : ι, L j i₀ * x j := rfl
      have hzero : (∑ j : ι, L j i₀ * x i₀) = 0 := by rw [← Finset.sum_mul, hcol i₀, zero_mul]
      rw [hi₀, hmul]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hzero, sub_zero]
    have hsum_nonneg : 0 ≤ ∑ j : ι, L j i₀ * (x j - x i₀) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hji : j = i₀
      · subst hji; simp
      · exact mul_nonneg (hL.offDiag hji) (sub_nonneg.mpr (hmin j (Finset.mem_univ j)))
    have hbi₀ : 0 ≤ b i₀ := hb i₀
    have hxi₀ : 0 ≤ x i₀ := by nlinarith
    exact hxi₀.trans (hmin i (Finset.mem_univ i))
  have htr_inv : (1 - τ • L)⁻¹ = ((1 - τ • Lᵀ)⁻¹)ᵀ := by
    have hprod : (1 - τ • L) * ((1 - τ • Lᵀ)⁻¹)ᵀ = 1 := by
      have h1 : (1 - τ • Lᵀ)⁻¹ * (1 - τ • Lᵀ) = 1 := nonsing_inv_mul _ hdet_T
      have h2 := congrArg Matrix.transpose h1
      simpa [htr_mat] using h2
    exact inv_eq_right_inv hprod
  rw [htr_inv]
  exact hinv_T.transpose

/-- **Mass conservation of the backward-Euler resolvent**: if `L : Matrix ι ι ℝ` is Metzler with
zero column sums `∑ i, L i j = 0`, then `∑ i, ((1 - τ • L)⁻¹ *ᵥ f) i = ∑ i, f i` for `τ ≥ 0`. -/
theorem IsMetzler.sum_inv_one_sub_smul_mulVec_of_colSum_eq_zero
    {L : Matrix ι ι ℝ} (hL : L.IsMetzler) (hcol : ∀ j, ∑ i, L i j = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : ι → ℝ) :
    ∑ i, ((1 - τ • L)⁻¹ *ᵥ f) i = ∑ i, f i := by
  let u : ι → ℝ := (1 - τ • L)⁻¹ *ᵥ f
  have hunit : IsUnit (1 - τ • L) := hL.isUnit_one_sub_smul_of_colSum_eq_zero hcol hτ
  have hu : (1 - τ • L) *ᵥ u = f := by
    dsimp [u]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit), one_mulVec]
  have hLsum : ∑ i, (L *ᵥ u) i = 0 := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  calc ∑ i, u i
      = ∑ i, u i - τ * ∑ i, (L *ᵥ u) i := by rw [hLsum, mul_zero, sub_zero]
    _ = ∑ i, ((1 - τ • L) *ᵥ u) i := by
          simp [sub_mulVec, smul_mulVec, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ i, f i := by rw [hu]

end MetzlerColZeroSum

end Matrix

/-! ### 2. Bernoulli Function and Chang–Cooper Convex Weight -/

namespace NumericalAnalysis

section BernoulliAndWeight

private lemma exp_sub_one_ne_zero {z : ℝ} (hz : z ≠ 0) : Real.exp z - 1 ≠ 0 := by
  intro h
  exact hz (Real.exp_injective (by linarith [Real.exp_zero]))

/-- The **Bernoulli generating function** `B(z) = z / (exp z - 1)` for `z ≠ 0`, continuously
extended by `B(0) = 1`. -/
@[expose] noncomputable def bernoulliFun (z : ℝ) : ℝ :=
  if z = 0 then 1 else z / (Real.exp z - 1)

/-- Definitional expansion of `NumericalAnalysis.bernoulliFun`. -/
theorem bernoulliFun_def (z : ℝ) :
    bernoulliFun z = if z = 0 then 1 else z / (Real.exp z - 1) := rfl

@[simp, grind =]
theorem bernoulliFun_zero : bernoulliFun 0 = 1 := by simp [bernoulliFun]

/-- Evaluation of `NumericalAnalysis.bernoulliFun` away from zero. -/
theorem bernoulliFun_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    bernoulliFun z = z / (Real.exp z - 1) := by simp [bernoulliFun, hz]

/-- The Bernoulli function is strictly positive on all of `ℝ`. -/
theorem bernoulliFun_pos (z : ℝ) : 0 < bernoulliFun z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [bernoulliFun_of_ne_zero hz.ne]
    exact div_pos_of_neg_of_neg hz (sub_neg.mpr (Real.exp_lt_one_iff.mpr hz))
  · simp
  · rw [bernoulliFun_of_ne_zero hz.ne']
    exact div_pos hz (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz))

/-- The Bernoulli function never vanishes on `ℝ`. -/
theorem bernoulliFun_ne_zero (z : ℝ) : bernoulliFun z ≠ 0 := (bernoulliFun_pos z).ne'

/-- Exponential reflection law `B(-z) = exp(z) * B(z)` for the Bernoulli function. -/
theorem bernoulliFun_neg_eq_exp_mul (z : ℝ) :
    bernoulliFun (-z) = Real.exp z * bernoulliFun z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    have hexp1 : Real.exp z - 1 ≠ 0 := exp_sub_one_ne_zero hz
    have hexp2 : Real.exp (-z) - 1 ≠ 0 := exp_sub_one_ne_zero hnz
    rw [bernoulliFun_of_ne_zero hnz, bernoulliFun_of_ne_zero hz, div_eq_iff hexp2]
    have hprod : Real.exp z * (Real.exp (-z) - 1) = 1 - Real.exp z := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc -z = -(z / (Real.exp z - 1) * (Real.exp z - 1)) := by rw [div_mul_cancel₀ z hexp1]
      _ = z / (Real.exp z - 1) * (1 - Real.exp z) := by ring
      _ = Real.exp z * (z / (Real.exp z - 1)) * (Real.exp (-z) - 1) := by rw [← hprod]; ring

/-- Difference identity `B(-z) - B(z) = z` for all `z : ℝ`. -/
@[simp, grind =]
theorem bernoulliFun_neg_sub_self (z : ℝ) :
    bernoulliFun (-z) - bernoulliFun z = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [bernoulliFun_neg_eq_exp_mul, bernoulliFun_of_ne_zero hz]
    have hexp1 : Real.exp z - 1 ≠ 0 := exp_sub_one_ne_zero hz
    calc Real.exp z * (z / (Real.exp z - 1)) - z / (Real.exp z - 1)
        = (Real.exp z - 1) * (z / (Real.exp z - 1)) := by ring
      _ = z := mul_div_cancel₀ z hexp1

/-- Ratio identity `B(z) / B(-z) = exp(-z)` for all `z : ℝ`. -/
@[simp, grind =]
theorem bernoulliFun_div_bernoulliFun_neg (z : ℝ) :
    bernoulliFun z / bernoulliFun (-z) = Real.exp (-z) := by
  rw [bernoulliFun_neg_eq_exp_mul, Real.exp_neg]
  have hB : bernoulliFun z ≠ 0 := bernoulliFun_ne_zero z
  have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  rw [mul_comm (Real.exp z), div_mul_eq_div_div, div_self hB, one_div]

private lemma bernoulliFun_quad_even (z : ℝ) :
    bernoulliFun (-z) - (1 - (-z) / 2) = bernoulliFun z - (1 - z / 2) := by
  linarith [bernoulliFun_neg_sub_self z]

private lemma bernoulliFun_two_mul_sub_eq_sinh_cosh {u : ℝ} (hu : 0 < u) :
    bernoulliFun (2 * u) - (1 - u) = (u * Real.cosh u - Real.sinh u) / Real.sinh u := by
  have h2u : 2 * u ≠ 0 := by linarith
  have hexp1 : Real.exp (2 * u) - 1 ≠ 0 := exp_sub_one_ne_zero h2u
  have hsinh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  have hexp_prod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_2u : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [two_mul, Real.exp_add]
  have hden : Real.exp (2 * u) - 1 = 2 * Real.exp u * Real.sinh u := by
    rw [Real.sinh_eq, hexp_2u]
    calc Real.exp u * Real.exp u - 1
        = Real.exp u * Real.exp u - Real.exp u * Real.exp (-u) := by rw [hexp_prod]
      _ = 2 * Real.exp u * ((Real.exp u - Real.exp (-u)) / 2) := by ring
  have hnum : 2 * u + (u - 1) * (Real.exp (2 * u) - 1) =
      2 * Real.exp u * (u * Real.cosh u - Real.sinh u) := by
    rw [Real.cosh_eq, Real.sinh_eq, hexp_2u]
    calc 2 * u + (u - 1) * (Real.exp u * Real.exp u - 1)
        = 2 * u * 1 + (u - 1) * (Real.exp u * Real.exp u - 1) := by ring
      _ = 2 * u * (Real.exp u * Real.exp (-u)) +
            (u - 1) * (Real.exp u * Real.exp u - Real.exp u * Real.exp (-u)) := by rw [hexp_prod]
      _ = 2 * Real.exp u *
            (u * ((Real.exp u + Real.exp (-u)) / 2) - (Real.exp u - Real.exp (-u)) / 2) := by ring
  rw [bernoulliFun_of_ne_zero h2u]
  have hstep : 2 * u / (Real.exp (2 * u) - 1) - (1 - u) =
      (2 * u + (u - 1) * (Real.exp (2 * u) - 1)) / (Real.exp (2 * u) - 1) := by
    field_simp [hexp1]; ring
  rw [hstep, hnum, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Real.exp_pos u).ne')]

private lemma mul_cosh_sub_sinh_bounds {u : ℝ} (hu : 0 < u) :
    0 < u * Real.cosh u - Real.sinh u ∧
      u * Real.cosh u - Real.sinh u ≤ u ^ 2 / 3 * Real.sinh u := by
  let φ : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (t * Real.sinh t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub (Real.hasDerivAt_sinh t)
    exact h1.congr_deriv (by dsimp; ring)
  have hφ_mono := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (Differentiable.continuous fun t ↦ (hφ_deriv t).differentiableAt).continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hφ_deriv t).deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hφ_pos : ∀ t : ℝ, 0 < t → 0 < φ t := fun t ht ↦ by
    simpa [φ] using hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  let ψ : ℝ → ℝ := fun t ↦ t ^ 2 / 3 * Real.sinh t - φ t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ((t / 3) * φ t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 3) (2 * t / 3) t :=
      ((hasDerivAt_pow 2 t).div_const 3).congr_deriv (by ring)
    exact ((hsq.fun_mul (Real.hasDerivAt_sinh t)).fun_sub (hφ_deriv t)).congr_deriv
      (by dsimp [φ]; ring)
  have hψ_mono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Differentiable.continuous fun t ↦ (hψ_deriv t).differentiableAt).continuousOn
    (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hψ_deriv t).deriv]
      exact mul_nonneg (by linarith [ht.le]) (hφ_pos t ht).le
  have hψ_nonneg : 0 ≤ ψ u := by
    simpa [ψ, φ] using hψ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu.le
  exact ⟨hφ_pos u hu, by dsimp [ψ, φ] at hψ_nonneg; linarith⟩

private lemma bernoulliFun_pos_half_bounds {z : ℝ} (hz : 0 < z) :
    0 < bernoulliFun z - (1 - z / 2) ∧ bernoulliFun z - (1 - z / 2) ≤ z ^ 2 / 12 := by
  have hu : 0 < z / 2 := by linarith
  obtain ⟨hpos, hle⟩ := mul_cosh_sub_sinh_bounds hu
  have hsinh : 0 < Real.sinh (z / 2) := Real.sinh_pos_iff.mpr hu
  have hid : bernoulliFun z - (1 - z / 2) =
      ((z / 2) * Real.cosh (z / 2) - Real.sinh (z / 2)) / Real.sinh (z / 2) := by
    have heq : z = 2 * (z / 2) := by ring
    nth_rw 1 [heq]; exact bernoulliFun_two_mul_sub_eq_sinh_cosh hu
  rw [hid]
  exact ⟨div_pos hpos hsinh, ((div_le_iff₀ hsinh).mpr hle).trans_eq (by ring)⟩

/-- Strict lower bound `0 < B(z) - (1 - z / 2)` for every nonzero `z : ℝ`. -/
theorem bernoulliFun_sub_one_add_half_pos {z : ℝ} (hz : z ≠ 0) :
    0 < bernoulliFun z - (1 - z / 2) := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [← bernoulliFun_quad_even z]; exact (bernoulliFun_pos_half_bounds (neg_pos.mpr hlt)).1
  · exact (bernoulliFun_pos_half_bounds hgt).1

/-- Nonnegative lower bound `0 ≤ B(z) - (1 - z / 2)` for all `z : ℝ`. -/
theorem bernoulliFun_sub_one_add_half_nonneg (z : ℝ) :
    0 ≤ bernoulliFun z - (1 - z / 2) := by
  by_cases hz : z = 0
  · subst hz; simp
  · exact (bernoulliFun_sub_one_add_half_pos hz).le

/-- Sharp quadratic upper bound `B(z) - (1 - z / 2) ≤ z ^ 2 / 12` for all `z : ℝ`. -/
theorem bernoulliFun_sub_one_add_half_le (z : ℝ) :
    bernoulliFun z - (1 - z / 2) ≤ z ^ 2 / 12 := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [← bernoulliFun_quad_even z]
    exact ((bernoulliFun_pos_half_bounds (neg_pos.mpr hlt)).2).trans_eq (by ring)
  · simp
  · exact (bernoulliFun_pos_half_bounds hgt).2

/-- Absolute quadratic remainder estimate `|B(z) - (1 - z / 2)| ≤ z ^ 2 / 12` for all `z : ℝ`. -/
theorem abs_bernoulliFun_sub_one_sub_half_le (z : ℝ) :
    |bernoulliFun z - (1 - z / 2)| ≤ z ^ 2 / 12 := by
  rw [abs_of_nonneg (bernoulliFun_sub_one_add_half_nonneg z)]
  exact bernoulliFun_sub_one_add_half_le z

/-- The Bernoulli function `bernoulliFun` is continuous on `ℝ`. -/
theorem continuous_bernoulliFun : Continuous bernoulliFun := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, bernoulliFun_zero]
    have hlow : Tendsto (fun t : ℝ ↦ 1 - t / 2) (𝓝 0) (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ 1 - t / 2) (𝓝 0) (𝓝 (1 - (0 : ℝ) / 2)) :=
        tendsto_const_nhds.sub (tendsto_id.div_const (2 : ℝ))
      simpa using h0
    have hhigh : Tendsto (fun t : ℝ ↦ (1 - t / 2) + t ^ 2 / 12) (𝓝 0) (𝓝 1) := by
      have h0 := hlow.add (((continuous_pow 2).tendsto (0 : ℝ)).div_const (12 : ℝ))
      simpa using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun t ↦ by linarith [bernoulliFun_sub_one_add_half_nonneg t])
      (fun t ↦ by linarith [bernoulliFun_sub_one_add_half_le t])
  · refine (continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const)
      (exp_sub_one_ne_zero hz)).congr ?_
    filter_upwards [eventually_ne_nhds hz] with t ht
    exact (bernoulliFun_of_ne_zero ht).symm

/-- The **Chang–Cooper convex interpolation weight** `δ(z) = 1 / z + 1 / (1 - exp z)` for `z ≠ 0`,
continuously extended by `δ(0) = 1 / 2`. -/
@[expose] noncomputable def changCooperWeight (z : ℝ) : ℝ :=
  if z = 0 then 1 / 2 else 1 / z + 1 / (1 - Real.exp z)

/-- Definitional expansion of `NumericalAnalysis.changCooperWeight`. -/
theorem changCooperWeight_def (z : ℝ) :
    changCooperWeight z = if z = 0 then 1 / 2 else 1 / z + 1 / (1 - Real.exp z) := rfl

@[simp, grind =]
theorem changCooperWeight_zero : changCooperWeight 0 = 1 / 2 := by simp [changCooperWeight]

/-- Evaluation of `NumericalAnalysis.changCooperWeight` away from zero. -/
theorem changCooperWeight_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    changCooperWeight z = 1 / z + 1 / (1 - Real.exp z) := by simp [changCooperWeight, hz]

/-- Algebraic bridge `1 - z * δ(z) = B(z)` for all `z : ℝ`. -/
@[simp, grind =]
theorem one_sub_mul_changCooperWeight_eq_bernoulliFun (z : ℝ) :
    1 - z * changCooperWeight z = bernoulliFun z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hexp' : Real.exp z - 1 ≠ 0 := exp_sub_one_ne_zero hz
    have hexp : 1 - Real.exp z ≠ 0 := by intro h; exact hexp' (by linarith)
    rw [changCooperWeight_of_ne_zero hz, bernoulliFun_of_ne_zero hz]
    field_simp [hz, hexp, hexp']; ring

/-- Dual algebraic bridge `1 + z * (1 - δ(z)) = B(-z)` for all `z : ℝ`. -/
@[simp, grind =]
theorem one_add_mul_one_sub_changCooperWeight_eq_bernoulliFun_neg (z : ℝ) :
    1 + z * (1 - changCooperWeight z) = bernoulliFun (-z) := by
  linarith [one_sub_mul_changCooperWeight_eq_bernoulliFun z, bernoulliFun_neg_sub_self z]

/-- Away from `0`, the Chang–Cooper weight satisfies `δ(z) = (1 - B(z)) / z`. -/
theorem changCooperWeight_eq_one_sub_bernoulliFun_div {z : ℝ} (hz : z ≠ 0) :
    changCooperWeight z = (1 - bernoulliFun z) / z := by
  rw [← one_sub_mul_changCooperWeight_eq_bernoulliFun z]; field_simp [hz]; ring

/-- Reflection symmetry `δ(-z) = 1 - δ(z)` of the Chang–Cooper weight. -/
@[simp, grind =]
theorem changCooperWeight_neg (z : ℝ) :
    changCooperWeight (-z) = 1 - changCooperWeight z := by
  by_cases hz : z = 0
  · subst hz; norm_num
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [changCooperWeight_eq_one_sub_bernoulliFun_div hnz,
      changCooperWeight_eq_one_sub_bernoulliFun_div hz]
    have hdiff := bernoulliFun_neg_sub_self z
    field_simp [hz, hnz]; linarith

/-- Linear midpoint proximity `|δ(z) - 1 / 2| ≤ |z| / 12` for all `z : ℝ`. -/
theorem abs_changCooperWeight_sub_half_le (z : ℝ) :
    |changCooperWeight z - 1 / 2| ≤ |z| / 12 := by
  by_cases hz : z = 0
  · subst hz; norm_num
  · have hid : changCooperWeight z - 1 / 2 = -(bernoulliFun z - (1 - z / 2)) / z := by
      rw [changCooperWeight_eq_one_sub_bernoulliFun_div hz]; field_simp [hz]; ring
    have habs_pos : 0 < |z| := abs_pos.mpr hz
    rw [hid, abs_div, abs_neg]
    calc |bernoulliFun z - (1 - z / 2)| / |z|
        ≤ (z ^ 2 / 12) / |z| :=
          div_le_div_of_nonneg_right (abs_bernoulliFun_sub_one_sub_half_le z) habs_pos.le
      _ = |z| ^ 2 / (12 * |z|) := by rw [sq_abs]; ring
      _ = |z| / 12 := by field_simp [habs_pos.ne']

/-- For positive drift-to-diffusion ratio `z > 0`, `δ(z) < 1 / 2`. -/
theorem changCooperWeight_lt_half_of_pos {z : ℝ} (hz : 0 < z) :
    changCooperWeight z < 1 / 2 := by
  have hid : changCooperWeight z - 1 / 2 = -(bernoulliFun z - (1 - z / 2)) / z := by
    rw [changCooperWeight_eq_one_sub_bernoulliFun_div hz.ne']; field_simp [hz.ne']; ring
  linarith [div_neg_of_neg_of_pos (neg_neg_of_pos (bernoulliFun_sub_one_add_half_pos hz.ne')) hz]

/-- For negative drift-to-diffusion ratio `z < 0`, `1 / 2 < δ(z)`. -/
theorem half_lt_changCooperWeight_of_neg {z : ℝ} (hz : z < 0) :
    1 / 2 < changCooperWeight z := by
  have h := changCooperWeight_lt_half_of_pos (neg_pos.mpr hz)
  rw [changCooperWeight_neg] at h; linarith

/-- Strict positivity `0 < δ(z)` of the Chang–Cooper weight for all `z : ℝ`. -/
theorem changCooperWeight_pos (z : ℝ) : 0 < changCooperWeight z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · linarith [half_lt_changCooperWeight_of_neg hz]
  · norm_num
  · rw [changCooperWeight_eq_one_sub_bernoulliFun_div hz.ne', bernoulliFun_of_ne_zero hz.ne']
    have hexp_gt : z < Real.exp z - 1 := by linarith [Real.add_one_lt_exp hz.ne']
    exact div_pos (sub_pos.mpr ((div_lt_one (hz.trans hexp_gt)).mpr hexp_gt)) hz

/-- Strict upper bound `δ(z) < 1` of the Chang–Cooper weight for all `z : ℝ`. -/
theorem changCooperWeight_lt_one (z : ℝ) : changCooperWeight z < 1 := by
  have h := changCooperWeight_pos (-z)
  rw [changCooperWeight_neg] at h; linarith

/-- The Chang–Cooper weight lies strictly inside `(0, 1)` for all `z : ℝ`. -/
theorem changCooperWeight_mem_Ioo (z : ℝ) : changCooperWeight z ∈ Set.Ioo 0 1 :=
  ⟨changCooperWeight_pos z, changCooperWeight_lt_one z⟩

/-- The Chang–Cooper weight `changCooperWeight` is continuous on `ℝ`. -/
theorem continuous_changCooperWeight : Continuous changCooperWeight := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, changCooperWeight_zero, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨12 * ε, by positivity, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht; rw [Real.dist_eq]
    exact (abs_changCooperWeight_sub_half_le t).trans_lt (by linarith)
  · have hcont : ContinuousAt (fun t : ℝ ↦ (1 - bernoulliFun t) / t) z :=
      (continuousAt_const.sub continuous_bernoulliFun.continuousAt).div continuousAt_id hz
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hz] with t ht
    exact (changCooperWeight_eq_one_sub_bernoulliFun_div ht).symm

end BernoulliAndWeight

/-! ### 3. Chang–Cooper Interface Interpolation, Two-Point Flux, and Midpoint Consistency -/

section InterfaceFlux

/-- **Chang–Cooper convex interface interpolation** `(1 - δ(peclet)) * fR + δ(peclet) * fL`. -/
@[expose] noncomputable def changCooperInterp (peclet fL fR : ℝ) : ℝ :=
  (1 - changCooperWeight peclet) * fR + changCooperWeight peclet * fL

/-- Definitional expansion of `NumericalAnalysis.changCooperInterp`. -/
theorem changCooperInterp_def (peclet fL fR : ℝ) :
    changCooperInterp peclet fL fR =
      (1 - changCooperWeight peclet) * fR + changCooperWeight peclet * fL := rfl

@[simp, grind =]
theorem changCooperInterp_zero (fL fR : ℝ) :
    changCooperInterp 0 fL fR = (fL + fR) / 2 := by
  rw [changCooperInterp_def, changCooperWeight_zero]; ring

@[simp, grind =]
theorem changCooperInterp_same (peclet c : ℝ) :
    changCooperInterp peclet c c = c := by rw [changCooperInterp_def]; ring

/-- The Chang–Cooper interface value lies in `[min fL fR, max fL fR]`. -/
theorem changCooperInterp_mem_Icc (peclet fL fR : ℝ) :
    changCooperInterp peclet fL fR ∈ Set.Icc (min fL fR) (max fL fR) := by
  have h0 : 0 ≤ changCooperWeight peclet := (changCooperWeight_pos peclet).le
  have h1 : 0 ≤ 1 - changCooperWeight peclet := sub_nonneg.mpr (changCooperWeight_lt_one peclet).le
  rw [changCooperInterp_def]
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (min_le_right fL fR) h1,
      mul_le_mul_of_nonneg_left (min_le_left fL fR) h0]
  · linarith [mul_le_mul_of_nonneg_left (le_max_right fL fR) h1,
      mul_le_mul_of_nonneg_left (le_max_left fL fR) h0]

/-- **Chang–Cooper two-point numerical flux** `A * f̃ + D * (fR - fL) / h` across an interface. -/
@[expose] noncomputable def changCooperFlux (A D h fL fR : ℝ) : ℝ :=
  A * changCooperInterp (h * A / D) fL fR + D * ((fR - fL) / h)

/-- Definitional expansion of `NumericalAnalysis.changCooperFlux`. -/
theorem changCooperFlux_def (A D h fL fR : ℝ) :
    changCooperFlux A D h fL fR =
      A * changCooperInterp (h * A / D) fL fR + D * ((fR - fL) / h) := rfl

@[simp, grind =]
theorem changCooperFlux_zero_drift (D h fL fR : ℝ) :
    changCooperFlux 0 D h fL fR = D * ((fR - fL) / h) := by simp [changCooperFlux_def]

@[simp, grind =]
theorem changCooperFlux_zero_state (A D h : ℝ) :
    changCooperFlux A D h 0 0 = 0 := by simp [changCooperFlux_def]

/-- Additivity of `changCooperFlux` in the pair of cell states `(fL, fR)`. -/
theorem changCooperFlux_add (A D h fL fR gL gR : ℝ) :
    changCooperFlux A D h (fL + gL) (fR + gR) =
      changCooperFlux A D h fL fR + changCooperFlux A D h gL gR := by
  simp only [changCooperFlux_def, changCooperInterp_def]; ring

/-- Homogeneity of `changCooperFlux` in the pair of cell states `(fL, fR)`. -/
theorem changCooperFlux_smul (A D h c fL fR : ℝ) :
    changCooperFlux A D h (c * fL) (c * fR) = c * changCooperFlux A D h fL fR := by
  simp only [changCooperFlux_def, changCooperInterp_def]; ring

/-- **Scharfetter–Gummel Bernoulli representation** of the Chang–Cooper flux (`D > 0`, `h > 0`). -/
theorem changCooperFlux_eq_bernoulli {A D h : ℝ} (hD : 0 < D) (hh : 0 < h) (fL fR : ℝ) :
    changCooperFlux A D h fL fR =
      (D / h) * (bernoulliFun (-(h * A / D)) * fR - bernoulliFun (h * A / D) * fL) := by
  set lam : ℝ := h * A / D
  have hA_eq : A = (D / h) * lam := by dsimp [lam]; field_simp [hD.ne', hh.ne']
  rw [changCooperFlux_def, changCooperInterp_def]
  change A * ((1 - changCooperWeight lam) * fR + changCooperWeight lam * fL) +
      D * ((fR - fL) / h) = (D / h) * (bernoulliFun (-lam) * fR - bernoulliFun lam * fL)
  rw [← one_add_mul_one_sub_changCooperWeight_eq_bernoulliFun_neg lam,
    ← one_sub_mul_changCooperWeight_eq_bernoulliFun lam, hA_eq]
  field_simp [hh.ne']; ring

/-- **Zero-flux equilibrium characterization**: for `D > 0` and `h > 0`, the Chang–Cooper numerical
flux vanishes if and only if `fR = exp(-(h * A / D)) * fL`. -/
theorem changCooperFlux_eq_zero_iff {A D h : ℝ} (hD : 0 < D) (hh : 0 < h) (fL fR : ℝ) :
    changCooperFlux A D h fL fR = 0 ↔ fR = Real.exp (-(h * A / D)) * fL := by
  rw [changCooperFlux_eq_bernoulli hD hh]
  set lam : ℝ := h * A / D
  have hDh : D / h ≠ 0 := div_ne_zero hD.ne' hh.ne'
  have hBn : bernoulliFun (-lam) ≠ 0 := bernoulliFun_ne_zero (-lam)
  rw [mul_eq_zero, or_iff_right hDh, sub_eq_zero]
  constructor
  · intro hEq
    rw [← bernoulliFun_div_bernoulliFun_neg]; field_simp [hBn]; linarith
  · intro hEq
    rw [hEq, ← bernoulliFun_div_bernoulliFun_neg]; field_simp [hBn]

/-- **Variable-coefficient potential equilibrium characterization**: if `V` has derivative `V'`
satisfying `D_var(x) * V'(x) = A_var(x)` with `D_var(x) > 0` on `[xL, xR]` (`xL < xR`) and
`A_var / D_var` is interval-integrable on `[xL, xR]`, then the Chang–Cooper flux with effective
drift `(D_int / (xR - xL)) * ∫ x in xL..xR, A_var x / D_var x` (`D_int > 0`) vanishes iff
`exp (V xR) * fR = exp (V xL) * fL`. -/
theorem changCooperFlux_integral_eq_zero_iff {xL xR D_int : ℝ} {A_var D_var V V' : ℝ → ℝ}
    (hx : xL < xR) (hD_int : 0 < D_int) (hD_var : ∀ x ∈ Set.Icc xL xR, 0 < D_var x)
    (hV : ∀ x ∈ Set.Icc xL xR, HasDerivAt V (V' x) x)
    (hAD : ∀ x ∈ Set.Icc xL xR, D_var x * V' x = A_var x)
    (hint : IntervalIntegrable (fun x ↦ A_var x / D_var x) MeasureTheory.volume xL xR)
    (fL fR : ℝ) :
    changCooperFlux ((D_int / (xR - xL)) * ∫ x in xL..xR, A_var x / D_var x) D_int (xR - xL)
        fL fR = 0 ↔
      Real.exp (V xR) * fR = Real.exp (V xL) * fL := by
  have hh : 0 < xR - xL := sub_pos.mpr hx
  have hderiv_ratio : ∀ x ∈ Set.uIcc xL xR, HasDerivAt V (A_var x / D_var x) x := by
    rw [Set.uIcc_of_le hx.le]
    intro x hx_mem
    have hDx : D_var x ≠ 0 := (hD_var x hx_mem).ne'
    have hVx : V' x = A_var x / D_var x := by rw [← hAD x hx_mem]; field_simp [hDx]
    exact hVx ▸ hV x hx_mem
  have hftc : (∫ x in xL..xR, A_var x / D_var x) = V xR - V xL :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ratio hint
  rw [changCooperFlux_eq_zero_iff hD_int hh]
  have hpec : (xR - xL) * ((D_int / (xR - xL)) * ∫ x in xL..xR, A_var x / D_var x) / D_int =
      V xR - V xL := by rw [hftc]; field_simp [hh.ne', hD_int.ne']
  rw [hpec]
  refine ⟨fun hfR ↦ ?_, fun hexp ↦ ?_⟩
  · rw [hfR, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hfR : fR = Real.exp (-(V xR)) * (Real.exp (V xL) * fL) := by
      rw [← hexp, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hfR, ← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma contDiff_three_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (y : ℝ) :
    HasDerivAt f (deriv f y) y ∧
      HasDerivAt (deriv f) (iteratedDeriv 2 f y) y ∧
      HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f y) y := by
  refine ⟨(hf.differentiable (by norm_num) y).hasDerivAt, ?_, ?_⟩
  · have hd := (hf.differentiable_iteratedDeriv 1 (by norm_num) y).hasDerivAt
    have h2 : deriv (deriv f) y = iteratedDeriv 2 f y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_one, h2] at hd
    exact hd
  · have hd := (hf.differentiable_iteratedDeriv 2 (by norm_num) y).hasDerivAt
    rwa [← iteratedDeriv_succ] at hd

private lemma hasDerivAt_comp_affine {g : ℝ → ℝ} {g' x₀ s t : ℝ}
    (hg : HasDerivAt g g' (x₀ + s * t)) :
    HasDerivAt (fun r ↦ g (x₀ + s * r)) (s * g') t := by
  have haff : HasDerivAt (fun r ↦ x₀ + s * r) s t :=
    ((hasDerivAt_const t x₀).fun_add ((hasDerivAt_id t).const_mul s)).congr_deriv (by ring)
  exact (hg.comp t haff).congr_deriv (by ring)

private lemma nonneg_of_deriv_nonneg_Icc {g g' : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hg0 : g 0 = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t) (hnonneg : ∀ t ∈ Set.Icc 0 η, 0 ≤ g' t) :
    ∀ t ∈ Set.Icc 0 η, 0 ≤ g t := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 η)
    (Differentiable.continuous fun t ↦ (hderiv t).differentiableAt).continuousOn
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hderiv t).deriv]; exact hnonneg t (interior_subset ht)
  exact fun t ht ↦ by simpa [hg0] using hmono ⟨le_rfl, hη⟩ ht ht.1

private lemma taylor_order_one_step_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {x₀ η M₂ s : ℝ}
    (hη : 0 ≤ η) (hs : s = 1 ∨ s = -1)
    (hbdd : ∀ y ∈ Set.Icc (x₀ - η) (x₀ + η), |iteratedDeriv 2 f y| ≤ M₂) :
    |f (x₀ + s * η) - (f x₀ + s * η * deriv f x₀)| ≤ M₂ * η ^ 2 / 2 := by
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hmem : ∀ t ∈ Set.Icc 0 η, x₀ + s * t ∈ Set.Icc (x₀ - η) (x₀ + η) := by
    rintro t ⟨ht0, htη⟩; rcases hs with rfl | rfl <;> constructor <;> linarith
  have hsign : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      0 ≤ M₂ * η ^ 2 / 2 - σ * (f (x₀ + s * η) - (f x₀ + s * η * deriv f x₀)) := by
    intro σ hσ
    let g₁ : ℝ → ℝ := fun t ↦ M₂ * t - σ * s * (deriv f (x₀ + s * t) - deriv f x₀)
    have hg₁_deriv : ∀ t : ℝ,
        HasDerivAt g₁ (M₂ - σ * s ^ 2 * iteratedDeriv 2 f (x₀ + s * t)) t := fun t ↦ by
      have hc := hasDerivAt_comp_affine (contDiff_three_hasDerivAt hf (x₀ + s * t)).2.1
      exact (((hasDerivAt_id t).const_mul M₂).fun_sub
        ((hc.sub_const (deriv f x₀)).const_mul (σ * s))).congr_deriv (by ring)
    have hg₁_nn : ∀ t ∈ Set.Icc 0 η, 0 ≤ g₁ t :=
      nonneg_of_deriv_nonneg_Icc hη (by simp [g₁]) hg₁_deriv fun t ht ↦ by
        have hb := abs_le.mp (hbdd (x₀ + s * t) (hmem t ht))
        rw [hs_sq, mul_one]; rcases hσ with rfl | rfl <;> linarith
    let g₀ : ℝ → ℝ := fun t ↦ M₂ * t ^ 2 / 2 - σ * (f (x₀ + s * t) - (f x₀ + s * t * deriv f x₀))
    have hg₀_deriv : ∀ t : ℝ, HasDerivAt g₀ (g₁ t) t := fun t ↦ by
      have hc := hasDerivAt_comp_affine (contDiff_three_hasDerivAt hf (x₀ + s * t)).1
      have hlin := (hasDerivAt_const t (f x₀)).fun_add
        (((hasDerivAt_id t).const_mul s).mul_const (deriv f x₀))
      have hq := (((hasDerivAt_pow 2 t).const_mul M₂).div_const 2)
      exact (hq.fun_sub ((hc.fun_sub hlin).const_mul σ)).congr_deriv (by dsimp [g₁]; ring)
    exact nonneg_of_deriv_nonneg_Icc hη (by simp [g₀]) hg₀_deriv hg₁_nn η ⟨hη, le_rfl⟩
  exact abs_le.mpr ⟨by linarith [hsign (-1) (Or.inr rfl)], by linarith [hsign 1 (Or.inl rfl)]⟩

private lemma taylor_order_two_step_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {x₀ η M₃ s : ℝ}
    (hη : 0 ≤ η) (hs : s = 1 ∨ s = -1)
    (hbdd : ∀ y ∈ Set.Icc (x₀ - η) (x₀ + η), |iteratedDeriv 3 f y| ≤ M₃) :
    |f (x₀ + s * η) - (f x₀ + s * η * deriv f x₀ + (s * η) ^ 2 / 2 * iteratedDeriv 2 f x₀)| ≤
      M₃ * η ^ 3 / 6 := by
  have hmem : ∀ t ∈ Set.Icc 0 η, x₀ + s * t ∈ Set.Icc (x₀ - η) (x₀ + η) := by
    rintro t ⟨ht0, htη⟩; rcases hs with rfl | rfl <;> constructor <;> linarith
  have hsign : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      0 ≤ M₃ * η ^ 3 / 6 - σ * (f (x₀ + s * η) -
        (f x₀ + s * η * deriv f x₀ + (s * η) ^ 2 / 2 * iteratedDeriv 2 f x₀)) := by
    intro σ hσ
    have hpm : σ * s ^ 3 = 1 ∨ σ * s ^ 3 = -1 := by
      rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
    let g₂ : ℝ → ℝ :=
      fun t ↦ M₃ * t - σ * s ^ 2 * (iteratedDeriv 2 f (x₀ + s * t) - iteratedDeriv 2 f x₀)
    have hg₂_deriv : ∀ t : ℝ,
        HasDerivAt g₂ (M₃ - σ * s ^ 3 * iteratedDeriv 3 f (x₀ + s * t)) t := fun t ↦ by
      have hc := hasDerivAt_comp_affine (contDiff_three_hasDerivAt hf (x₀ + s * t)).2.2
      exact (((hasDerivAt_id t).const_mul M₃).fun_sub
        ((hc.sub_const (iteratedDeriv 2 f x₀)).const_mul (σ * s ^ 2))).congr_deriv (by ring)
    have hg₂_nn : ∀ t ∈ Set.Icc 0 η, 0 ≤ g₂ t :=
      nonneg_of_deriv_nonneg_Icc hη (by simp [g₂]) hg₂_deriv fun t ht ↦ by
        have hb := abs_le.mp (hbdd (x₀ + s * t) (hmem t ht))
        rcases hpm with h1 | h1 <;> rw [h1] <;> linarith
    let g₁ : ℝ → ℝ := fun t ↦ M₃ * t ^ 2 / 2 - σ * s *
      (deriv f (x₀ + s * t) - (deriv f x₀ + s * t * iteratedDeriv 2 f x₀))
    have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
      have hc := hasDerivAt_comp_affine (contDiff_three_hasDerivAt hf (x₀ + s * t)).2.1
      have hlin := (hasDerivAt_const t (deriv f x₀)).fun_add
        (((hasDerivAt_id t).const_mul s).mul_const (iteratedDeriv 2 f x₀))
      have hq := (((hasDerivAt_pow 2 t).const_mul M₃).div_const 2)
      exact (hq.fun_sub ((hc.fun_sub hlin).const_mul (σ * s))).congr_deriv (by dsimp [g₂]; ring)
    have hg₁_nn : ∀ t ∈ Set.Icc 0 η, 0 ≤ g₁ t :=
      nonneg_of_deriv_nonneg_Icc hη (by simp [g₁]) hg₁_deriv hg₂_nn
    let g₀ : ℝ → ℝ := fun t ↦ M₃ * t ^ 3 / 6 - σ * (f (x₀ + s * t) -
      (f x₀ + s * t * deriv f x₀ + (s * t) ^ 2 / 2 * iteratedDeriv 2 f x₀))
    have hg₀_deriv : ∀ t : ℝ, HasDerivAt g₀ (g₁ t) t := fun t ↦ by
      have hc := hasDerivAt_comp_affine (contDiff_three_hasDerivAt hf (x₀ + s * t)).1
      have hp1 := (hasDerivAt_const t (f x₀)).fun_add
        (((hasDerivAt_id t).const_mul s).mul_const (deriv f x₀))
      have hp2 : HasDerivAt (fun r : ℝ ↦ (s * r) ^ 2 / 2 * iteratedDeriv 2 f x₀)
          (s ^ 2 * t * iteratedDeriv 2 f x₀) t := by
        have hsq : (fun r : ℝ ↦ (s * r) ^ 2 / 2 * iteratedDeriv 2 f x₀) =
            fun r ↦ r ^ 2 * (s ^ 2 / 2 * iteratedDeriv 2 f x₀) := by ext r; ring
        rw [hsq]
        exact ((hasDerivAt_pow 2 t).mul_const _).congr_deriv (by ring)
      have hcub := (((hasDerivAt_pow 3 t).const_mul M₃).div_const 6)
      exact (hcub.fun_sub ((hc.fun_sub (hp1.fun_add hp2)).const_mul σ)).congr_deriv
        (by dsimp [g₁]; ring)
    exact nonneg_of_deriv_nonneg_Icc hη (by simp [g₀]) hg₀_deriv hg₁_nn η ⟨hη, le_rfl⟩
  exact abs_le.mpr ⟨by linarith [hsign (-1) (Or.inr rfl)], by linarith [hsign 1 (Or.inl rfl)]⟩

/-- **Second-order `O(h ^ 2)` midpoint consistency of the Chang–Cooper flux** for `C^3` profiles. -/
theorem abs_changCooperFlux_sub_exact_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {A D h x₀ M₁ M₂ M₃ : ℝ}
    (hD : 0 < D) (hh : 0 < h)
    (hM₁ : ∀ y ∈ Set.Icc (x₀ - h / 2) (x₀ + h / 2), |deriv f y| ≤ M₁)
    (hM₂ : ∀ y ∈ Set.Icc (x₀ - h / 2) (x₀ + h / 2), |iteratedDeriv 2 f y| ≤ M₂)
    (hM₃ : ∀ y ∈ Set.Icc (x₀ - h / 2) (x₀ + h / 2), |iteratedDeriv 3 f y| ≤ M₃) :
    |changCooperFlux A D h (f (x₀ - h / 2)) (f (x₀ + h / 2)) - (A * f x₀ + D * deriv f x₀)| ≤
      (A ^ 2 * M₁ / (12 * D) + |A| * M₂ / 8 + D * M₃ / 24) * h ^ 2 := by
  have hx₀_mem : x₀ ∈ Set.Icc (x₀ - h / 2) (x₀ + h / 2) := ⟨by linarith, by linarith⟩
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ x₀ hx₀_mem)
  let η : ℝ := h / 2
  have hη : 0 < η := by dsimp [η]; linarith
  set fL : ℝ := f (x₀ - η)
  set fR : ℝ := f (x₀ + η)
  set lam : ℝ := h * A / D
  have hdecomp : changCooperFlux A D h fL fR - (A * f x₀ + D * deriv f x₀) =
      A * ((1 / 2 - changCooperWeight lam) * (fR - fL)) +
        A * ((fL + fR) / 2 - f x₀) + D * ((fR - fL) / h - deriv f x₀) := by
    rw [changCooperFlux_def, changCooperInterp_def]
    change A * ((1 - changCooperWeight lam) * fR + changCooperWeight lam * fL) +
      D * ((fR - fL) / h) - (A * f x₀ + D * deriv f x₀) = _
    ring
  have hf_diff_le : |fR - fL| ≤ M₁ * h := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (contDiff_three_hasDerivAt hf y).1.differentiableAt)
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₁ y hy) (convex_Icc (x₀ - η) (x₀ + η))
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show (x₀ + η) - (x₀ - η) = h by dsimp [η]; ring, abs_of_pos hh] at hmvt
    exact hmvt
  have hwt_le : |1 / 2 - changCooperWeight lam| ≤ h * |A| / (12 * D) := by
    rw [abs_sub_comm]
    refine (abs_changCooperWeight_sub_half_le lam).trans_eq ?_
    dsimp [lam]; rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hD]; ring
  have hterm1 : |A * ((1 / 2 - changCooperWeight lam) * (fR - fL))| ≤
      A ^ 2 * M₁ / (12 * D) * h ^ 2 := by
    rw [abs_mul, abs_mul]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul hwt_le hf_diff_le (abs_nonneg _) (by positivity)) (abs_nonneg A)
    refine hmul.trans_eq ?_
    have hsq : |A| * |A| = A ^ 2 := by rw [← sq_abs]; ring
    calc |A| * (h * |A| / (12 * D) * (M₁ * h))
        = (|A| * |A|) * M₁ / (12 * D) * h ^ 2 := by ring
      _ = A ^ 2 * M₁ / (12 * D) * h ^ 2 := by rw [hsq]
  have havg_le : |(fL + fR) / 2 - f x₀| ≤ M₂ / 8 * h ^ 2 := by
    have h1 : |fR - (f x₀ + η * deriv f x₀)| ≤ M₂ * η ^ 2 / 2 := by
      simpa [fR] using taylor_order_one_step_bound hf hη.le (s := 1) (Or.inl rfl) hM₂
    have h2 : |fL - (f x₀ - η * deriv f x₀)| ≤ M₂ * η ^ 2 / 2 := by
      simpa [fL, sub_eq_add_neg, neg_mul] using
        taylor_order_one_step_bound hf hη.le (s := -1) (Or.inr rfl) hM₂
    have hid : (fL + fR) / 2 - f x₀ =
        ((fR - (f x₀ + η * deriv f x₀)) + (fL - (f x₀ - η * deriv f x₀))) / 2 := by ring
    rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hadd := abs_add_le (fR - (f x₀ + η * deriv f x₀)) (fL - (f x₀ - η * deriv f x₀))
    have hsum : (M₂ * η ^ 2 / 2 + M₂ * η ^ 2 / 2) / 2 = M₂ / 8 * h ^ 2 := by dsimp [η]; ring
    linarith
  have hterm2 : |A * ((fL + fR) / 2 - f x₀)| ≤ |A| * M₂ / 8 * h ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left havg_le (abs_nonneg A)).trans_eq (by ring)
  have hdiff_le : |(fR - fL) / h - deriv f x₀| ≤ M₃ / 24 * h ^ 2 := by
    have h1 : |fR - (f x₀ + η * deriv f x₀ + η ^ 2 / 2 * iteratedDeriv 2 f x₀)| ≤
        M₃ * η ^ 3 / 6 := by
      simpa [fR] using taylor_order_two_step_bound hf hη.le (s := 1) (Or.inl rfl) hM₃
    have h2 : |fL - (f x₀ - η * deriv f x₀ + η ^ 2 / 2 * iteratedDeriv 2 f x₀)| ≤
        M₃ * η ^ 3 / 6 := by
      simpa [fL, sub_eq_add_neg, neg_mul] using
        taylor_order_two_step_bound hf hη.le (s := -1) (Or.inr rfl) hM₃
    have hid : (fR - fL) / h - deriv f x₀ =
        ((fR - (f x₀ + η * deriv f x₀ + η ^ 2 / 2 * iteratedDeriv 2 f x₀)) -
         (fL - (f x₀ - η * deriv f x₀ + η ^ 2 / 2 * iteratedDeriv 2 f x₀))) / h := by
      dsimp [η]; field_simp [hh.ne']; ring
    rw [hid, abs_div, abs_of_pos hh]
    have hsub := abs_sub (fR - (f x₀ + η * deriv f x₀ + η ^ 2 / 2 * iteratedDeriv 2 f x₀))
      (fL - (f x₀ - η * deriv f x₀ + η ^ 2 / 2 * iteratedDeriv 2 f x₀))
    have hnum : |(fR - (f x₀ + η * deriv f x₀ + η ^ 2 / 2 * iteratedDeriv 2 f x₀)) -
        (fL - (f x₀ - η * deriv f x₀ + η ^ 2 / 2 * iteratedDeriv 2 f x₀))| ≤ M₃ * η ^ 3 / 3 := by
      linarith
    exact (div_le_div_of_nonneg_right hnum hh.le).trans_eq (by dsimp [η]; field_simp [hh.ne']; ring)
  have hterm3 : |D * ((fR - fL) / h - deriv f x₀)| ≤ D * M₃ / 24 * h ^ 2 := by
    rw [abs_mul, abs_of_pos hD]; exact (mul_le_mul_of_nonneg_left hdiff_le hD.le).trans_eq (by ring)
  rw [show changCooperFlux A D h (f (x₀ - h / 2)) (f (x₀ + h / 2)) = changCooperFlux A D h fL fR
    from rfl, hdecomp]
  have htri1 := abs_add_le (A * ((1 / 2 - changCooperWeight lam) * (fR - fL)) +
    A * ((fL + fR) / 2 - f x₀)) (D * ((fR - fL) / h - deriv f x₀))
  have htri2 := abs_add_le (A * ((1 / 2 - changCooperWeight lam) * (fR - fL)))
    (A * ((fL + fR) / 2 - f x₀))
  linarith

end InterfaceFlux

end NumericalAnalysis

end

@[expose] public section

open Filter
open scoped Matrix Topology

/-! ### 4. One-Dimensional `(N + 1)`-Cell Zero-Flux Chang–Cooper Operator -/

namespace NumericalAnalysis

section ChangCooper1D

/-- **Interior interface flux vector** of the 1D `(N + 1)`-cell Chang–Cooper discretization. -/
noncomputable def changCooper1DFluxVec {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (f : Fin (N + 1) → ℝ) (k : Fin N) : ℝ :=
  changCooperFlux (A k) (D k) h (f k.castSucc) (f k.succ)

/-- Definitional expansion of `NumericalAnalysis.changCooper1DFluxVec`. -/
theorem changCooper1DFluxVec_def {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (f : Fin (N + 1) → ℝ) (k : Fin N) :
    changCooper1DFluxVec A D h f k =
      changCooperFlux (A k) (D k) h (f k.castSucc) (f k.succ) := rfl

@[simp, grind =]
theorem changCooper1DFluxVec_zero {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) :
    changCooper1DFluxVec A D h 0 = 0 := by ext k; simp [changCooper1DFluxVec_def]

/-- Additivity of `changCooper1DFluxVec` in the state vector `f`. -/
@[simp, grind =]
theorem changCooper1DFluxVec_add {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (f g : Fin (N + 1) → ℝ) (k : Fin N) :
    changCooper1DFluxVec A D h (f + g) k =
      changCooper1DFluxVec A D h f k + changCooper1DFluxVec A D h g k := by
  simp [changCooper1DFluxVec_def, changCooperFlux_add]

/-- Scalar homogeneity of `changCooper1DFluxVec` in the state vector `f`. -/
@[simp, grind =]
theorem changCooper1DFluxVec_smul {N : ℕ} (A D : Fin N → ℝ) (h c : ℝ)
    (f : Fin (N + 1) → ℝ) (k : Fin N) :
    changCooper1DFluxVec A D h (c • f) k = c * changCooper1DFluxVec A D h f k := by
  simp [changCooper1DFluxVec_def, changCooperFlux_smul]

private lemma changCooper1DFluxVec_sum {N : ℕ} {ι : Type*} (A D : Fin N → ℝ) (h : ℝ)
    (s : Finset ι) (v : ι → Fin (N + 1) → ℝ) (k : Fin N) :
    changCooper1DFluxVec A D h (∑ j ∈ s, v j) k =
      ∑ j ∈ s, changCooper1DFluxVec A D h (v j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [changCooper1DFluxVec_def]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, changCooper1DFluxVec_add, ih, Finset.sum_insert ha]

/-- **One-dimensional `(N + 1)`-cell zero-flux Chang–Cooper operator matrix** on `Fin (N + 1)`. -/
noncomputable def changCooper1DMatrix {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    ((if hR : (i : ℕ) < N then changCooper1DFluxVec A D h (Pi.single j 1) ⟨i, hR⟩ else 0) -
     (if hL : 0 < (i : ℕ) then
       changCooper1DFluxVec A D h (Pi.single j 1) ⟨(i : ℕ) - 1, by omega⟩ else 0)) / h

/-- Definitional expansion of `NumericalAnalysis.changCooper1DMatrix`. -/
theorem changCooper1DMatrix_def {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) (i j : Fin (N + 1)) :
    changCooper1DMatrix A D h i j =
      ((if hR : (i : ℕ) < N then changCooper1DFluxVec A D h (Pi.single j 1) ⟨i, hR⟩ else 0) -
       (if hL : 0 < (i : ℕ) then
         changCooper1DFluxVec A D h (Pi.single j 1) ⟨(i : ℕ) - 1, by omega⟩ else 0)) / h := rfl

private lemma sum_ite_castSucc_eq {N : ℕ} (J : Fin N → ℝ) (i : Fin (N + 1)) :
    (∑ k : Fin N, if i = k.castSucc then J k else 0) =
      if hR : (i : ℕ) < N then J ⟨i, hR⟩ else 0 := by
  split_ifs with hR
  · let k₀ : Fin N := ⟨i, hR⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : i = k₀.castSucc := Fin.ext rfl
      simp [hk₀]
    · intro k _ hk
      have hne : i ≠ k.castSucc := fun h ↦
        hk (Fin.ext (by simpa [k₀] using congrArg Fin.val h.symm))
      simp [hne]
    · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i ≠ k.castSucc := fun h ↦ hR (by simpa using h ▸ k.isLt)
    simp [hne]

private lemma sum_ite_succ_eq {N : ℕ} (J : Fin N → ℝ) (i : Fin (N + 1)) :
    (∑ k : Fin N, if i = k.succ then J k else 0) =
      if hL : 0 < (i : ℕ) then J ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
  split_ifs with hL
  · let k₀ : Fin N := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : i = k₀.succ := Fin.ext (by dsimp [k₀]; omega)
      simp [hk₀]
    · intro k _ hk
      have hne : i ≠ k.succ := fun h ↦ hk (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp [k₀] at hv ⊢; omega))
      simp [hne]
    · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i ≠ k.succ := fun h ↦ hL (by have hv := congrArg Fin.val h; simp at hv; omega)
    simp [hne]

/-- **Conservative flux-difference representation** of `changCooper1DMatrix A D h *ᵥ f`. -/
theorem changCooper1DMatrix_mulVec {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (changCooper1DMatrix A D h *ᵥ f) i =
      ((if hR : (i : ℕ) < N then changCooper1DFluxVec A D h f ⟨i, hR⟩ else 0) -
       (if hL : 0 < (i : ℕ) then
         changCooper1DFluxVec A D h f ⟨(i : ℕ) - 1, by omega⟩ else 0)) / h := by
  have hf_basis : f = ∑ j : Fin (N + 1), f j • Pi.single j 1 := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ k : Fin N, changCooper1DFluxVec A D h f k =
      ∑ j : Fin (N + 1), f j * changCooper1DFluxVec A D h (Pi.single j 1) k := fun k ↦ by
    conv_lhs => rw [hf_basis]
    rw [changCooper1DFluxVec_sum]
    exact Finset.sum_congr rfl fun j _ ↦ changCooper1DFluxVec_smul A D h (f j) (Pi.single j 1) k
  simp only [Matrix.mulVec, dotProduct, changCooper1DMatrix_def]
  have hR_eq : (if hR : (i : ℕ) < N then changCooper1DFluxVec A D h f ⟨i, hR⟩ else 0) =
      ∑ j : Fin (N + 1), f j * (if hR : (i : ℕ) < N then
        changCooper1DFluxVec A D h (Pi.single j 1) ⟨i, hR⟩ else 0) := by
    split_ifs with hR <;> simp [hlin]
  have hL_eq : (if hL : 0 < (i : ℕ) then
      changCooper1DFluxVec A D h f ⟨(i : ℕ) - 1, by omega⟩ else 0) =
      ∑ j : Fin (N + 1), f j * (if hL : 0 < (i : ℕ) then
        changCooper1DFluxVec A D h (Pi.single j 1) ⟨(i : ℕ) - 1, by omega⟩ else 0) := by
    split_ifs with hL <;> simp [hlin]
  rw [hR_eq, hL_eq, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma changCooper1DMatrix_mulVec_eq_sum_interfaces {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (changCooper1DMatrix A D h *ᵥ f) i =
      h⁻¹ * ∑ k : Fin N,
        ((if i = k.castSucc then (1 : ℝ) else 0) - (if i = k.succ then (1 : ℝ) else 0)) *
          changCooper1DFluxVec A D h f k := by
  rw [changCooper1DMatrix_mulVec, ← sum_ite_castSucc_eq (changCooper1DFluxVec A D h f) i,
    ← sum_ite_succ_eq (changCooper1DFluxVec A D h f) i, div_eq_inv_mul, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring

/-- **Discrete summation by parts** for the 1D zero-flux Chang–Cooper operator. -/
theorem sum_mul_changCooper1DMatrix_mulVec {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (g f : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), g i * (changCooper1DMatrix A D h *ᵥ f) i =
      -(1 / h) * ∑ k : Fin N, (g k.succ - g k.castSucc) * changCooper1DFluxVec A D h f k := by
  simp_rw [changCooper1DMatrix_mulVec_eq_sum_interfaces A D h f]
  have hcomm :
      (∑ i : Fin (N + 1), g i * (h⁻¹ * ∑ k : Fin N,
        ((if i = k.castSucc then (1 : ℝ) else 0) - (if i = k.succ then (1 : ℝ) else 0)) *
          changCooper1DFluxVec A D h f k)) =
      h⁻¹ * ∑ k : Fin N, (∑ i : Fin (N + 1),
        g i * ((if i = k.castSucc then (1 : ℝ) else 0) - (if i = k.succ then (1 : ℝ) else 0))) *
          changCooper1DFluxVec A D h f k := by
    simp_rw [← mul_assoc, mul_comm (g _), mul_assoc, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcomm]
  have hinner : ∀ k : Fin N,
      (∑ i : Fin (N + 1),
        g i * ((if i = k.castSucc then (1 : ℝ) else 0) - (if i = k.succ then (1 : ℝ) else 0))) =
        g k.castSucc - g k.succ := fun k ↦ by simp [mul_sub, Finset.sum_sub_distrib]
  simp_rw [hinner]
  rw [one_div, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Discrete conservation law**: the components of `changCooper1DMatrix A D h *ᵥ f` sum to `0`. -/
@[simp]
theorem sum_changCooper1DMatrix_mulVec_eq_zero {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (f : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), (changCooper1DMatrix A D h *ᵥ f) i = 0 := by
  simpa using sum_mul_changCooper1DMatrix_mulVec A D h (fun _ ↦ 1) f

/-- Every column of `changCooper1DMatrix A D h` sums to zero. -/
@[simp]
theorem colSum_changCooper1DMatrix_eq_zero {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) (j : Fin (N + 1)) :
    ∑ i : Fin (N + 1), changCooper1DMatrix A D h i j = 0 := by
  simpa using sum_changCooper1DMatrix_mulVec_eq_zero A D h (Pi.single j 1)

/-- **Metzler property of the 1D Chang–Cooper matrix** (`D k > 0`, `h > 0`). -/
theorem isMetzler_changCooper1DMatrix {N : ℕ} {A D : Fin N → ℝ} {h : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) :
    (changCooper1DMatrix A D h).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i j hij
  have hentry : changCooper1DMatrix A D h i j = (changCooper1DMatrix A D h *ᵥ Pi.single j 1) i := by
    simp
  rw [hentry, changCooper1DMatrix_mulVec_eq_sum_interfaces]
  refine mul_nonneg (inv_nonneg.mpr hh.le) (Finset.sum_nonneg fun k _ ↦ ?_)
  rw [changCooper1DFluxVec_def, changCooperFlux_eq_bernoulli (hD k) hh]
  have hDh : 0 ≤ D k / h := div_nonneg (hD k).le hh.le
  have hBp : 0 ≤ bernoulliFun (h * A k / D k) := (bernoulliFun_pos _).le
  have hBn : 0 ≤ bernoulliFun (-(h * A k / D k)) := (bernoulliFun_pos _).le
  simp only [Pi.single_apply]
  by_cases hi1 : i = k.castSucc
  · subst hi1
    have hj1 : k.castSucc ≠ j := hij
    by_cases hj2 : k.succ = j <;> (simp only [↓reduceIte, hj1, hj2]; nlinarith)
  · by_cases hi2 : i = k.succ
    · subst hi2
      have hj2 : k.succ ≠ j := hij
      by_cases hj1 : k.castSucc = j <;> (simp only [↓reduceIte, hj1, hj2]; nlinarith)
    · simp [hi1, hi2]

/-- **Unconditional backward-Euler invertibility** of `1 - dt • changCooper1DMatrix A D h`. -/
theorem isUnit_one_sub_smul_changCooper1DMatrix {N : ℕ} {A D : Fin N → ℝ} {h dt : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (hdt : 0 ≤ dt) :
    IsUnit (1 - dt • changCooper1DMatrix A D h) :=
  (isMetzler_changCooper1DMatrix hD hh).isUnit_one_sub_smul_of_colSum_eq_zero
    (colSum_changCooper1DMatrix_eq_zero A D h) hdt

/-- **Unconditional backward-Euler positivity** of `(1 - dt • changCooper1DMatrix A D h)⁻¹`. -/
theorem isEntrywiseNonneg_inv_one_sub_smul_changCooper1DMatrix {N : ℕ} {A D : Fin N → ℝ} {h dt : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (hdt : 0 ≤ dt) :
    ((1 - dt • changCooper1DMatrix A D h)⁻¹).IsEntrywiseNonneg :=
  (isMetzler_changCooper1DMatrix hD hh).isEntrywiseNonneg_inv_one_sub_smul_of_colSum_eq_zero
    (colSum_changCooper1DMatrix_eq_zero A D h) hdt

/-- **Unconditional backward-Euler mass conservation** for all `dt ≥ 0`. -/
theorem sum_inv_one_sub_smul_changCooper1DMatrix_mulVec {N : ℕ} {A D : Fin N → ℝ} {h dt : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (hdt : 0 ≤ dt) (f : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), ((1 - dt • changCooper1DMatrix A D h)⁻¹ *ᵥ f) i = ∑ i : Fin (N + 1), f i :=
  (isMetzler_changCooper1DMatrix hD hh).sum_inv_one_sub_smul_mulVec_of_colSum_eq_zero
    (colSum_changCooper1DMatrix_eq_zero A D h) hdt f

/-- **Discrete Maxwell–Boltzmann–Gibbs stationary profile** on `Fin (N + 1)`. -/
noncomputable def changCooperGibbsProfile {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (i : Fin (N + 1)) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (i : ℕ)), Real.exp (-(h * A k / D k))

/-- Definitional expansion of `NumericalAnalysis.changCooperGibbsProfile`. -/
theorem changCooperGibbsProfile_def {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) (i : Fin (N + 1)) :
    changCooperGibbsProfile A D h i =
      ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (i : ℕ)),
        Real.exp (-(h * A k / D k)) := rfl

@[simp, grind =]
theorem changCooperGibbsProfile_zero {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) :
    changCooperGibbsProfile A D h 0 = 1 := by
  rw [changCooperGibbsProfile_def]
  have hemp : Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < ((0 : Fin (N + 1)) : ℕ)) = ∅ := by
    ext k; simp
  rw [hemp, Finset.prod_empty]

/-- Multiplicative step relation `f^∞_{k+1} = exp(-(h * A k / D k)) * f^∞_k` across `k`. -/
@[simp, grind =]
theorem changCooperGibbsProfile_succ {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) (k : Fin N) :
    changCooperGibbsProfile A D h k.succ =
      Real.exp (-(h * A k / D k)) * changCooperGibbsProfile A D h k.castSucc := by
  simp only [changCooperGibbsProfile_def, Fin.val_succ, Fin.val_castSucc]
  have hset : Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (k : ℕ) + 1) =
      insert k (Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (k : ℕ))) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hset, Finset.prod_insert (by simp)]

/-- Every entry of `changCooperGibbsProfile A D h` is strictly positive. -/
theorem changCooperGibbsProfile_pos {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) (i : Fin (N + 1)) :
    0 < changCooperGibbsProfile A D h i :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

/-- Every interior interface flux vanishes on `changCooperGibbsProfile A D h`. -/
@[simp, grind =]
theorem changCooper1DFluxVec_gibbsProfile {N : ℕ} {A D : Fin N → ℝ} {h : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) :
    changCooper1DFluxVec A D h (changCooperGibbsProfile A D h) = 0 := by
  ext k; rw [Pi.zero_apply, changCooper1DFluxVec_def, changCooperFlux_eq_zero_iff (hD k) hh]
  exact changCooperGibbsProfile_succ A D h k

/-- **Exact Gibbs equilibrium preservation**: `L *ᵥ f^∞ = 0`. -/
@[simp, grind =]
theorem changCooper1DMatrix_mulVec_gibbsProfile {N : ℕ} {A D : Fin N → ℝ} {h : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) :
    changCooper1DMatrix A D h *ᵥ changCooperGibbsProfile A D h = 0 := by
  ext i; rw [Pi.zero_apply, changCooper1DMatrix_mulVec]
  simp [changCooper1DFluxVec_gibbsProfile hD hh]

/-- **Inverse-Gibbs weighted inner product** `∑ i, g i * f i / f^∞_i` on `Fin (N + 1) → ℝ`. -/
noncomputable def changCooperWeightedInner {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (g f : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), g i * f i / changCooperGibbsProfile A D h i

/-- Definitional expansion of `NumericalAnalysis.changCooperWeightedInner`. -/
theorem changCooperWeightedInner_def {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) (g f : Fin (N + 1) → ℝ) :
    changCooperWeightedInner A D h g f =
      ∑ i : Fin (N + 1), g i * f i / changCooperGibbsProfile A D h i := rfl

/-- Symmetry of `changCooperWeightedInner`. -/
theorem changCooperWeightedInner_comm {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) (g f : Fin (N + 1) → ℝ) :
    changCooperWeightedInner A D h g f = changCooperWeightedInner A D h f g := by
  simp only [changCooperWeightedInner_def]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `changCooperWeightedInner A D h f f`. -/
theorem changCooperWeightedInner_self_nonneg {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (f : Fin (N + 1) → ℝ) : 0 ≤ changCooperWeightedInner A D h f f :=
  Finset.sum_nonneg fun i _ ↦
    div_nonneg (mul_self_nonneg (f i)) (changCooperGibbsProfile_pos A D h i).le

/-- **Inverse-Gibbs weighted `ℓ²` norm** `√(changCooperWeightedInner A D h f f)`. -/
noncomputable def changCooperWeightedNorm {N : ℕ} (A D : Fin N → ℝ) (h : ℝ)
    (f : Fin (N + 1) → ℝ) : ℝ :=
  Real.sqrt (changCooperWeightedInner A D h f f)

/-- Definitional expansion of `NumericalAnalysis.changCooperWeightedNorm`. -/
theorem changCooperWeightedNorm_def {N : ℕ} (A D : Fin N → ℝ) (h : ℝ) (f : Fin (N + 1) → ℝ) :
    changCooperWeightedNorm A D h f = Real.sqrt (changCooperWeightedInner A D h f f) := rfl

/-- **Exact weighted Dirichlet-form identity** for `changCooper1DMatrix A D h`. -/
theorem changCooperWeightedInner_mulVec {N : ℕ} {A D : Fin N → ℝ} {h : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (g f : Fin (N + 1) → ℝ) :
    changCooperWeightedInner A D h g (changCooper1DMatrix A D h *ᵥ f) =
      -(1 / h ^ 2) * ∑ k : Fin N,
        D k * bernoulliFun (h * A k / D k) * changCooperGibbsProfile A D h k.castSucc *
          (g k.succ / changCooperGibbsProfile A D h k.succ -
            g k.castSucc / changCooperGibbsProfile A D h k.castSucc) *
          (f k.succ / changCooperGibbsProfile A D h k.succ -
            f k.castSucc / changCooperGibbsProfile A D h k.castSucc) := by
  let finf := changCooperGibbsProfile A D h
  have hrew : changCooperWeightedInner A D h g (changCooper1DMatrix A D h *ᵥ f) =
      ∑ i : Fin (N + 1), (g i / finf i) * (changCooper1DMatrix A D h *ᵥ f) i := by
    rw [changCooperWeightedInner_def]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [finf]; ring
  rw [hrew, sum_mul_changCooper1DMatrix_mulVec]
  have hflux_rel : ∀ k : Fin N,
      changCooper1DFluxVec A D h f k =
        (D k / h) * bernoulliFun (h * A k / D k) * finf k.castSucc *
          (f k.succ / finf k.succ - f k.castSucc / finf k.castSucc) := fun k ↦ by
    set lam : ℝ := h * A k / D k
    have hsucc : finf k.succ = Real.exp (-lam) * finf k.castSucc :=
      changCooperGibbsProfile_succ A D h k
    have hf0 : finf k.castSucc ≠ 0 := (changCooperGibbsProfile_pos A D h k.castSucc).ne'
    have hratio : finf k.castSucc / finf k.succ = Real.exp lam := by
      rw [hsucc, div_eq_iff (mul_ne_zero (Real.exp_pos (-lam)).ne' hf0), ← mul_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hlin : finf k.castSucc * (f k.succ / finf k.succ - f k.castSucc / finf k.castSucc) =
        Real.exp lam * f k.succ - f k.castSucc := by
      calc finf k.castSucc * (f k.succ / finf k.succ - f k.castSucc / finf k.castSucc)
          = (finf k.castSucc / finf k.succ) * f k.succ -
              (finf k.castSucc / finf k.castSucc) * f k.castSucc := by ring
        _ = Real.exp lam * f k.succ - f k.castSucc := by rw [hratio, div_self hf0, one_mul]
    rw [changCooper1DFluxVec_def, changCooperFlux_eq_bernoulli (hD k) hh,
      bernoulliFun_neg_eq_exp_mul, mul_assoc ((D k / h) * bernoulliFun lam), hlin]
    ring
  simp_rw [hflux_rel]
  rw [neg_mul, neg_mul, neg_inj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [finf]; field_simp [hh.ne']

/-- Symmetry of `changCooper1DMatrix` with respect to `changCooperWeightedInner`. -/
theorem changCooperWeightedInner_mulVec_comm {N : ℕ} {A D : Fin N → ℝ} {h : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (g f : Fin (N + 1) → ℝ) :
    changCooperWeightedInner A D h g (changCooper1DMatrix A D h *ᵥ f) =
      changCooperWeightedInner A D h (changCooper1DMatrix A D h *ᵥ g) f := by
  rw [changCooperWeightedInner_comm A D h _ f, changCooperWeightedInner_mulVec hD hh,
    changCooperWeightedInner_mulVec hD hh]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Negative-semidefiniteness `<f, L f>_{f^∞} ≤ 0` in the inverse-Gibbs weighted inner product. -/
theorem changCooperWeightedInner_mulVec_self_nonpos {N : ℕ} {A D : Fin N → ℝ} {h : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (f : Fin (N + 1) → ℝ) :
    changCooperWeightedInner A D h f (changCooper1DMatrix A D h *ᵥ f) ≤ 0 := by
  rw [changCooperWeightedInner_mulVec hD hh]
  have hsum : 0 ≤ ∑ k : Fin N,
      D k * bernoulliFun (h * A k / D k) * changCooperGibbsProfile A D h k.castSucc *
        (f k.succ / changCooperGibbsProfile A D h k.succ -
          f k.castSucc / changCooperGibbsProfile A D h k.castSucc) *
        (f k.succ / changCooperGibbsProfile A D h k.succ -
          f k.castSucc / changCooperGibbsProfile A D h k.castSucc) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [mul_assoc]
    exact mul_nonneg (mul_pos (mul_pos (hD k) (bernoulliFun_pos _))
      (changCooperGibbsProfile_pos A D h _)).le (mul_self_nonneg _)
  have hh2 : 0 ≤ 1 / h ^ 2 := by positivity
  nlinarith

/-- **One-dimensional kernel characterization**: `L *ᵥ f = 0 ↔ ∃ c, f = c • f^∞`. -/
theorem changCooper1DMatrix_mulVec_eq_zero_iff {N : ℕ} {A D : Fin N → ℝ} {h : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (f : Fin (N + 1) → ℝ) :
    changCooper1DMatrix A D h *ᵥ f = 0 ↔ ∃ c : ℝ, f = c • changCooperGibbsProfile A D h := by
  constructor
  · intro hf0
    have hdir := changCooperWeightedInner_mulVec (A := A) hD hh f f
    have hzero : changCooperWeightedInner A D h f (changCooper1DMatrix A D h *ᵥ f) = 0 := by
      rw [hf0]; simp [changCooperWeightedInner_def]
    rw [hzero] at hdir
    have hh2_ne : -(1 / h ^ 2) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 hh.ne'))
    have hsum_zero := (mul_eq_zero.mp hdir.symm).resolve_left hh2_ne
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      rw [mul_assoc]
      exact mul_nonneg (mul_pos (mul_pos (hD k) (bernoulliFun_pos _))
        (changCooperGibbsProfile_pos A D h _)).le (mul_self_nonneg _)).mp hsum_zero
    have hconst_ratio : ∀ k : Fin N,
        f k.succ / changCooperGibbsProfile A D h k.succ =
          f k.castSucc / changCooperGibbsProfile A D h k.castSucc := fun k ↦ by
      have hk := hall k (Finset.mem_univ k)
      rw [mul_assoc] at hk
      have hw_ne : D k * bernoulliFun (h * A k / D k) *
          changCooperGibbsProfile A D h k.castSucc ≠ 0 :=
        (mul_pos (mul_pos (hD k) (bernoulliFun_pos (h * A k / D k)))
          (changCooperGibbsProfile_pos A D h k.castSucc)).ne'
      exact sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hw_ne))
    have hind : ∀ i : Fin (N + 1), f i / changCooperGibbsProfile A D h i = f 0 :=
      Fin.induction (by simp) fun k ih ↦ (hconst_ratio k).trans ih
    refine ⟨f 0, ?_⟩
    ext i
    have hgi : changCooperGibbsProfile A D h i ≠ 0 := (changCooperGibbsProfile_pos A D h i).ne'
    rw [Pi.smul_apply, smul_eq_mul, ← hind i, div_mul_cancel₀ _ hgi]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, changCooper1DMatrix_mulVec_gibbsProfile hD hh, smul_zero]

/-- **Crank–Nicolson propagator matrix** `(1 - (dt / 2) • L)⁻¹ * (1 + (dt / 2) • L)`. -/
noncomputable def changCooperCrankNicolsonMatrix {N : ℕ} (A D : Fin N → ℝ) (h dt : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 - (dt / 2) • changCooper1DMatrix A D h)⁻¹ * (1 + (dt / 2) • changCooper1DMatrix A D h)

/-- Definitional expansion of `NumericalAnalysis.changCooperCrankNicolsonMatrix`. -/
theorem changCooperCrankNicolsonMatrix_def {N : ℕ} (A D : Fin N → ℝ) (h dt : ℝ) :
    changCooperCrankNicolsonMatrix A D h dt =
      (1 - (dt / 2) • changCooper1DMatrix A D h)⁻¹ *
        (1 + (dt / 2) • changCooper1DMatrix A D h) := rfl

private lemma changCooperWeightedInner_bilinear_diff {N : ℕ} (A D : Fin N → ℝ) (h α : ℝ)
    (w v : Fin (N + 1) → ℝ) :
    changCooperWeightedInner A D h (w + α • v) (w + α • v) -
        changCooperWeightedInner A D h (w - α • v) (w - α • v) =
      4 * α * changCooperWeightedInner A D h w v := by
  simp only [changCooperWeightedInner_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Unconditional Crank–Nicolson weighted quadratic contractivity** for all `dt ≥ 0`. -/
theorem changCooperCrankNicolson_weightedInner_le {N : ℕ} {A D : Fin N → ℝ} {h dt : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (hdt : 0 ≤ dt) (f : Fin (N + 1) → ℝ) :
    changCooperWeightedInner A D h (changCooperCrankNicolsonMatrix A D h dt *ᵥ f)
        (changCooperCrankNicolsonMatrix A D h dt *ᵥ f) ≤
      changCooperWeightedInner A D h f f := by
  set L := changCooper1DMatrix A D h
  set α : ℝ := dt / 2
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hunit : IsUnit (1 - α • L) := isUnit_one_sub_smul_changCooper1DMatrix hD hh hα
  have hdet : IsUnit (1 - α • L).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  set w : Fin (N + 1) → ℝ := (1 - α • L)⁻¹ *ᵥ f
  have hw_mul : (1 - α • L) *ᵥ w = f := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hw_sub : w - α • (L *ᵥ w) = f := by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hw_mul
  have hsys : (1 - α • L) *ᵥ (w + α • (L *ᵥ w)) = (1 + α • L) *ᵥ f := by
    rw [← hw_sub]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
    ext i; simp; ring
  have hu_add : changCooperCrankNicolsonMatrix A D h dt *ᵥ f = w + α • (L *ᵥ w) := by
    rw [changCooperCrankNicolsonMatrix_def, ← Matrix.mulVec_mulVec]
    change (1 - α • L)⁻¹ *ᵥ ((1 + α • L) *ᵥ f) = _
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hf_eq : changCooperWeightedInner A D h f f =
      changCooperWeightedInner A D h (w - α • (L *ᵥ w)) (w - α • (L *ᵥ w)) := by rw [hw_sub]
  rw [hu_add, hf_eq]
  have hdiff := changCooperWeightedInner_bilinear_diff A D h α w (L *ᵥ w)
  have hdiss := changCooperWeightedInner_mulVec_self_nonpos (A := A) hD hh w
  nlinarith

/-- **Unconditional Crank–Nicolson weighted-`ℓ²` norm stability** for all `dt ≥ 0`. -/
theorem changCooperCrankNicolson_weightedNorm_le {N : ℕ} {A D : Fin N → ℝ} {h dt : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (hdt : 0 ≤ dt) (f : Fin (N + 1) → ℝ) :
    changCooperWeightedNorm A D h (changCooperCrankNicolsonMatrix A D h dt *ᵥ f) ≤
      changCooperWeightedNorm A D h f :=
  Real.sqrt_le_sqrt (changCooperCrankNicolson_weightedInner_le hD hh hdt f)

/-- **Unconditional backward-Euler weighted-`ℓ²` norm stability** for all `dt ≥ 0`. -/
theorem changCooperBackwardEuler_weightedNorm_le {N : ℕ} {A D : Fin N → ℝ} {h dt : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (hdt : 0 ≤ dt) (f : Fin (N + 1) → ℝ) :
    changCooperWeightedNorm A D h ((1 - dt • changCooper1DMatrix A D h)⁻¹ *ᵥ f) ≤
      changCooperWeightedNorm A D h f := by
  set L := changCooper1DMatrix A D h
  set v : Fin (N + 1) → ℝ := (1 - dt • L)⁻¹ *ᵥ f
  have hunit : IsUnit (1 - dt • L) := isUnit_one_sub_smul_changCooper1DMatrix hD hh hdt
  have hv : v - dt • (L *ᵥ v) = f := by
    have hmul : (1 - dt • L) *ᵥ v = f := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hmul
  refine Real.sqrt_le_sqrt ?_
  have hexpand : changCooperWeightedInner A D h f f =
      changCooperWeightedInner A D h v v - 2 * dt * changCooperWeightedInner A D h v (L *ᵥ v) +
        dt ^ 2 * changCooperWeightedInner A D h (L *ᵥ v) (L *ᵥ v) := by
    rw [← hv]
    simp only [changCooperWeightedInner_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiss := changCooperWeightedInner_mulVec_self_nonpos (A := A) hD hh v
  have hsq := changCooperWeightedInner_self_nonneg A D h (L *ᵥ v)
  have hdt2 : 0 ≤ dt ^ 2 := sq_nonneg dt
  nlinarith

/-- **Exact explicit-Euler positivity criterion**: for `dt ≥ 0`, `1 + dt • L` is entrywise
nonnegative if and only if `dt * (-L i i) ≤ 1` for all `i`. -/
theorem isEntrywiseNonneg_one_add_smul_changCooper1DMatrix_iff {N : ℕ} {A D : Fin N → ℝ} {h dt : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (hdt : 0 ≤ dt) :
    (1 + dt • changCooper1DMatrix A D h).IsEntrywiseNonneg ↔
      ∀ i : Fin (N + 1), dt * (-changCooper1DMatrix A D h i i) ≤ 1 := by
  rw [Matrix.isEntrywiseNonneg_iff]
  refine ⟨fun hpos i ↦ ?_, fun hdiag i j ↦ ?_⟩
  · have hii := hpos i i; simp at hii; linarith
  · by_cases hij : i = j
    · subst hij; have hii := hdiag i; simp; linarith
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul,
        zero_add]
      exact mul_nonneg hdt ((isMetzler_changCooper1DMatrix hD hh).offDiag hij)

/-- **Crank–Nicolson positivity under the diagonal CFL step bound** `(dt / 2) * (-L i i) ≤ 1`. -/
theorem changCooperCrankNicolson_nonneg_of_diag_bound {N : ℕ} {A D : Fin N → ℝ} {h dt : ℝ}
    {f : Fin (N + 1) → ℝ} (hD : ∀ k, 0 < D k) (hh : 0 < h) (hdt : 0 ≤ dt)
    (hdiag : ∀ i : Fin (N + 1), (dt / 2) * (-changCooper1DMatrix A D h i i) ≤ 1)
    (hf : ∀ i : Fin (N + 1), 0 ≤ f i) :
    ∀ i : Fin (N + 1), 0 ≤ (changCooperCrankNicolsonMatrix A D h dt *ᵥ f) i := by
  have hdt2 : 0 ≤ dt / 2 := by linarith
  have hexp_pos := (isEntrywiseNonneg_one_add_smul_changCooper1DMatrix_iff hD hh hdt2).mpr hdiag
  have himp_pos := isEntrywiseNonneg_inv_one_sub_smul_changCooper1DMatrix (A := A) hD hh hdt2
  exact (himp_pos.mul hexp_pos).mulVec_nonneg hf

/-! ### 5. Concrete Three-Cell Benchmarks and Positivity-CFL Sharpness Witness -/

/-- **Heterogeneous three-cell Gibbs equilibrium witness** (`A = ![1, 2]`, `D = ![1, 1]`,
`h = 1`). -/
theorem exists_changCooper1DMatrix_nontrivial_gibbs_fin3 :
    ∃ (A D : Fin 2 → ℝ), (∀ k, 0 < D k) ∧
      (changCooper1DMatrix A D 1).IsMetzler ∧
      changCooper1DMatrix A D 1 *ᵥ changCooperGibbsProfile A D 1 = 0 ∧
      changCooperGibbsProfile A D 1 0 = 1 ∧
      changCooperGibbsProfile A D 1 1 = Real.exp (-1) ∧
      changCooperGibbsProfile A D 1 2 = Real.exp (-3) ∧
      changCooperGibbsProfile A D 1 2 < changCooperGibbsProfile A D 1 1 ∧
      changCooperGibbsProfile A D 1 1 < changCooperGibbsProfile A D 1 0 := by
  let A : Fin 2 → ℝ := ![1, 2]
  let D : Fin 2 → ℝ := ![1, 1]
  have hD : ∀ k : Fin 2, 0 < D k := by intro k; fin_cases k <;> norm_num [D]
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hg0 : changCooperGibbsProfile A D 1 0 = 1 := changCooperGibbsProfile_zero A D 1
  have hg1 : changCooperGibbsProfile A D 1 1 = Real.exp (-1) := by
    simpa [A, D, hg0] using changCooperGibbsProfile_succ A D 1 0
  have hg2 : changCooperGibbsProfile A D 1 2 = Real.exp (-3) := by
    have hs := changCooperGibbsProfile_succ A D 1 1
    change changCooperGibbsProfile A D 1 2 =
      Real.exp (-(1 * A 1 / D 1)) * changCooperGibbsProfile A D 1 1 at hs
    rw [hs, hg1, ← Real.exp_add]; norm_num [A, D]
  refine ⟨A, D, hD, isMetzler_changCooper1DMatrix hD hh,
    changCooper1DMatrix_mulVec_gibbsProfile hD hh, hg0, hg1, hg2, ?_, ?_⟩
  · rw [hg2, hg1]; exact Real.exp_lt_exp.mpr (by norm_num)
  · rw [hg1, hg0, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)

/-- **Sharpness of the Crank–Nicolson diagonal positivity bound on `Fin 3`**: Crank–Nicolson
strictly contracts `changCooperWeightedNorm` yet produces entry `-1 / 7 < 0` at `dt = 4`. -/
theorem exists_changCooperCrankNicolson_neg_fin3 :
    ∃ (A D : Fin 2 → ℝ) (h dt : ℝ) (f : Fin 3 → ℝ),
      (∀ k, 0 < D k) ∧ 0 < h ∧ 0 < dt ∧ (∀ i, 0 ≤ f i) ∧
      changCooperWeightedNorm A D h (changCooperCrankNicolsonMatrix A D h dt *ᵥ f) <
        changCooperWeightedNorm A D h f ∧
      (changCooperCrankNicolsonMatrix A D h dt *ᵥ f) 1 = -1 / 7 ∧
      (changCooperCrankNicolsonMatrix A D h dt *ᵥ f) 1 < 0 := by
  let A : Fin 2 → ℝ := ![0, 0]
  let D : Fin 2 → ℝ := ![1, 1]
  let f : Fin 3 → ℝ := ![0, 1, 0]
  let u : Fin 3 → ℝ := ![4 / 7, -1 / 7, 4 / 7]
  have hD : ∀ k : Fin 2, 0 < D k := by intro k; fin_cases k <;> norm_num [D]
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hf_nonneg : ∀ i : Fin 3, 0 ≤ f i := by intro i; fin_cases i <;> norm_num [f]
  let L := changCooper1DMatrix A D 1
  have hL_eval : ∀ v : Fin 3 → ℝ, L *ᵥ v = ![v 1 - v 0, v 0 - 2 * v 1 + v 2, v 1 - v 2] := by
    intro v; ext i; rw [changCooper1DMatrix_mulVec]
    fin_cases i
    · simp [changCooper1DFluxVec_def, A, D]
    · simp [changCooper1DFluxVec_def, A, D]; ring
    · simp [changCooper1DFluxVec_def, A, D]
  have hsys : (1 - ((4 : ℝ) / 2) • L) *ᵥ u = (1 + ((4 : ℝ) / 2) • L) *ᵥ f := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hL_eval]
    ext i; fin_cases i <;> norm_num [u, f]
  have hunit : IsUnit (1 - ((4 : ℝ) / 2) • L) :=
    isUnit_one_sub_smul_changCooper1DMatrix hD hh (by norm_num)
  have hu_eq : changCooperCrankNicolsonMatrix A D 1 4 *ᵥ f = u := by
    rw [changCooperCrankNicolsonMatrix_def, ← Matrix.mulVec_mulVec]
    change (1 - ((4 : ℝ) / 2) • L)⁻¹ *ᵥ ((1 + ((4 : ℝ) / 2) • L) *ᵥ f) = u
    rw [← hsys, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hgibbs : ∀ i : Fin 3, changCooperGibbsProfile A D 1 i = 1 := fun i ↦ by
    rw [changCooperGibbsProfile_def]
    exact Finset.prod_eq_one fun k _ ↦ by fin_cases k <;> simp [A, D]
  have hnorm_u : changCooperWeightedInner A D 1 u u = 33 / 49 := by
    rw [changCooperWeightedInner_def, Fin.sum_univ_three]; simp only [hgibbs]; norm_num [u]
  have hnorm_f : changCooperWeightedInner A D 1 f f = 1 := by
    rw [changCooperWeightedInner_def, Fin.sum_univ_three]; simp only [hgibbs]; norm_num [f]
  refine ⟨A, D, 1, 4, f, hD, hh, by norm_num, hf_nonneg, ?_, ?_, ?_⟩
  · rw [hu_eq, changCooperWeightedNorm_def, changCooperWeightedNorm_def, hnorm_u, hnorm_f]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hu_eq]; norm_num [u]
  · rw [hu_eq]; norm_num [u]

end ChangCooper1D

end NumericalAnalysis
