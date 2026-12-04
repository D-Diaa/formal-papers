module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Radial Hardy Inequalities on `[R, ∞)` and Product Spaces

This file establishes the weighted 1D radial Hardy inequality on compact intervals `[R, M]`
(`0 ≤ R ≤ M`) and half-lines `(R, ∞)` (`0 ≤ R`), together with its Fubini/product-measure
extension over arbitrary measure spaces `(Ω, μ)` (such as the sphere `(S², dω)` in null-cone
energy estimates).

## Main declarations

- `Analysis.Calculus.radialWeightedL2Sq`, `Analysis.Calculus.radialDerivWeightedL2Sq`:
  radial `r⁻¹`-weighted and derivative-weighted `L²` functionals on `Set.Ioi R`.
- `Analysis.Calculus.radial_hardy_interval_identity`:
  exact integration-by-parts identity on `[R, M]` relating `∫ r in R..M, f r ^ 2`,
  `∫ r in R..M, r ^ 2 * (deriv f r) ^ 2`, the boundary terms at `R` and `M`, and
  `∫ r in R..M, (f r + 2 * r * deriv f r) ^ 2`.
- `Analysis.Calculus.radial_hardy_interval`, `Analysis.Calculus.radial_hardy_interval_le`:
  weighted 1D Hardy inequalities on `[R, M]` (`0 ≤ R ≤ M`) for `C¹` functions vanishing at `M`.
- `Analysis.Calculus.radial_hardy_Ioi`, `Analysis.Calculus.radial_hardy_Ioi_weighted`:
  weighted 1D Hardy inequalities on `Set.Ioi R` (`0 ≤ R`) for compactly supported `C¹` functions.
- `Analysis.Calculus.radial_hardy_measure_integral`,
  `Analysis.Calculus.radial_hardy_measure_integral_add`:
  product-measure / angular-integrated radial Hardy inequalities over any `(Ω, μ)` (with optional
  nonnegative angular term).
- `Analysis.Calculus.radial_hardy_interval_witness`,
  `Analysis.Calculus.radial_hardy_Ioi_witness`:
  0-axiom non-trivial polynomial and compactly supported `C¹` witnesses under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Analysis.Calculus

/-- Radial `r⁻¹`-weighted `L²` energy squared on `(R, ∞)`:
`∫ r in Set.Ioi R, (r⁻¹ * f r) ^ 2 * r ^ 2`. -/
def radialWeightedL2Sq (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ioi R, (r⁻¹ * f r) ^ 2 * r ^ 2

theorem radialWeightedL2Sq_def (R : ℝ) (f : ℝ → ℝ) :
    radialWeightedL2Sq R f = ∫ r in Set.Ioi R, (r⁻¹ * f r) ^ 2 * r ^ 2 := by
  rw [radialWeightedL2Sq]

/-- Radial derivative-weighted `L²` energy squared on `(R, ∞)`:
`∫ r in Set.Ioi R, (deriv f r) ^ 2 * r ^ 2`. -/
def radialDerivWeightedL2Sq (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ioi R, (deriv f r) ^ 2 * r ^ 2

theorem radialDerivWeightedL2Sq_def (R : ℝ) (f : ℝ → ℝ) :
    radialDerivWeightedL2Sq R f = ∫ r in Set.Ioi R, (deriv f r) ^ 2 * r ^ 2 := by
  rw [radialDerivWeightedL2Sq]

@[simp] theorem radialWeightedL2Sq_eq_integral_sq {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℝ) :
    radialWeightedL2Sq R f = ∫ r in Set.Ioi R, f r ^ 2 := by
  rw [radialWeightedL2Sq_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : r ≠ 0 := (lt_of_le_of_lt hR hr).ne'
  field_simp [hr0]

/-! ### 1. Exact Integration-by-Parts Identity and Hardy Inequality on `[R, M]` -/

private theorem hasDerivAt_two_mul_id_mul_sq {f : ℝ → ℝ} (hf : Differentiable ℝ f) (r : ℝ) :
    HasDerivAt (fun t ↦ 2 * (t * f t ^ 2)) (2 * f r ^ 2 + 4 * r * f r * deriv f r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 r := hasDerivAt_id r
  have h2 : HasDerivAt (fun t : ℝ ↦ f t ^ 2) (2 * f r * deriv f r) r := by
    have hpow := (hf.differentiableAt (x := r)).hasDerivAt.pow 2
    convert hpow using 1
    ring
  have h3 := (h1.mul h2).const_mul (2 : ℝ)
  convert h3 using 1
  ring

/-- **Exact radial Hardy integration-by-parts identity** on `[R, M]`:
for any `C¹` function `f : ℝ → ℝ`,
`∫ r in R..M, f r ^ 2 + 2 * R * f R ^ 2 + ∫ r in R..M, (f r + 2 * r * deriv f r) ^ 2 =`
`4 * ∫ r in R..M, r ^ 2 * (deriv f r) ^ 2 + 2 * M * f M ^ 2`. -/
theorem radial_hardy_interval_identity {R M : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ r in R..M, f r ^ 2) + 2 * R * f R ^ 2 + ∫ r in R..M, (f r + 2 * r * deriv f r) ^ 2 =
      4 * (∫ r in R..M, r ^ 2 * (deriv f r) ^ 2) + 2 * M * f M ^ 2 := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_f : Continuous f := hdiff.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hint_ibp : IntervalIntegrable (fun r ↦ 2 * f r ^ 2 + 4 * r * f r * deriv f r)
      volume R M :=
    ((continuous_const.mul (hcont_f.pow 2)).add
      (((continuous_const.mul continuous_id).mul hcont_f).mul hcont_df)).intervalIntegrable R M
  have hftc : ∫ r in R..M, (2 * f r ^ 2 + 4 * r * f r * deriv f r) =
      2 * (M * f M ^ 2) - 2 * (R * f R ^ 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_two_mul_id_mul_sq hdiff r) hint_ibp
  have hint_f2 : IntervalIntegrable (fun r ↦ f r ^ 2) volume R M :=
    (hcont_f.pow 2).intervalIntegrable R M
  have hint_rdf2 : IntervalIntegrable (fun r ↦ r ^ 2 * (deriv f r) ^ 2) volume R M :=
    ((continuous_id.pow 2).mul (hcont_df.pow 2)).intervalIntegrable R M
  have hint_err : IntervalIntegrable (fun r ↦ (f r + 2 * r * deriv f r) ^ 2) volume R M :=
    ((hcont_f.add ((continuous_const.mul continuous_id).mul hcont_df)).pow 2).intervalIntegrable
      R M
  have hpt : (fun r ↦ (2 * f r ^ 2 + 4 * r * f r * deriv f r) - (f r + 2 * r * deriv f r) ^ 2) =
      fun r ↦ f r ^ 2 - 4 * (r ^ 2 * (deriv f r) ^ 2) := by
    funext r; ring
  have hsub1 : ∫ r in R..M,
      ((2 * f r ^ 2 + 4 * r * f r * deriv f r) - (f r + 2 * r * deriv f r) ^ 2) =
      (∫ r in R..M, (2 * f r ^ 2 + 4 * r * f r * deriv f r)) -
        ∫ r in R..M, (f r + 2 * r * deriv f r) ^ 2 :=
    intervalIntegral.integral_sub hint_ibp hint_err
  have hsub2 : ∫ r in R..M, (f r ^ 2 - 4 * (r ^ 2 * (deriv f r) ^ 2)) =
      (∫ r in R..M, f r ^ 2) - 4 * (∫ r in R..M, r ^ 2 * (deriv f r) ^ 2) := by
    rw [intervalIntegral.integral_sub hint_f2 (hint_rdf2.const_mul 4),
      intervalIntegral.integral_const_mul]
  rw [hpt, hsub2] at hsub1
  linarith

/-- **Weighted 1D radial Hardy inequality on `[R, M]`** with boundary term `2 * R * f R ^ 2`:
for `R ≤ M` and `C¹` `f : ℝ → ℝ` with `f M = 0`,
`∫ r in R..M, f r ^ 2 + 2 * R * f R ^ 2 ≤ 4 * ∫ r in R..M, r ^ 2 * (deriv f r) ^ 2`. -/
theorem radial_hardy_interval {R M : ℝ} (hRM : R ≤ M) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hM : f M = 0) :
    (∫ r in R..M, f r ^ 2) + 2 * R * f R ^ 2 ≤
      4 * ∫ r in R..M, r ^ 2 * (deriv f r) ^ 2 := by
  have hid := radial_hardy_interval_identity (R := R) (M := M) hf
  rw [hM, zero_pow two_ne_zero, mul_zero] at hid
  have herr : 0 ≤ ∫ r in R..M, (f r + 2 * r * deriv f r) ^ 2 :=
    intervalIntegral.integral_nonneg hRM fun r _ ↦ sq_nonneg _
  linarith

/-- **Weighted 1D radial Hardy inequality on `[R, M]`** without boundary term:
for `0 ≤ R ≤ M` and `C¹` `f : ℝ → ℝ` with `f M = 0`,
`∫ r in R..M, f r ^ 2 ≤ 4 * ∫ r in R..M, r ^ 2 * (deriv f r) ^ 2`. -/
theorem radial_hardy_interval_le {R M : ℝ} (hR : 0 ≤ R) (hRM : R ≤ M) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hM : f M = 0) :
    ∫ r in R..M, f r ^ 2 ≤ 4 * ∫ r in R..M, r ^ 2 * (deriv f r) ^ 2 := by
  have h := radial_hardy_interval hRM hf hM
  have hbd : 0 ≤ 2 * R * f R ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hR) (sq_nonneg _)
  linarith

/-! ### 2. Half-Line `[R, ∞)` Weighted Radial Hardy Inequality -/

private theorem exists_upper_bound_tsupport {f : ℝ → ℝ} (hc : HasCompactSupport f) (R : ℝ) :
    ∃ M : ℝ, R ≤ M ∧ ∀ r : ℝ, M ≤ r → r ∉ tsupport f := by
  obtain ⟨M₀, hM₀⟩ := hc.isCompact.bddAbove
  refine ⟨max R (M₀ + 1), le_max_left _ _, fun r hr hmem ↦ ?_⟩
  have hle : r ≤ M₀ := hM₀ hmem
  have hgt : M₀ + 1 ≤ r := le_trans (le_max_right _ _) hr
  linarith

private theorem integrableOn_Ioi_of_continuous_of_support_subset {R M : ℝ} (hRM : R ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : ∀ r : ℝ, M < r → g r = 0) :
    IntegrableOn g (Set.Ioi R) ∧ ∫ r in Set.Ioi R, g r = ∫ r in R..M, g r := by
  have hsplit : Set.Ioi R = Set.Ioc R M ∪ Set.Ioi M := by
    ext r
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hr
      by_cases h : r ≤ M
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · exact lt_of_le_of_lt hRM hr
  have hdisj : Disjoint (Set.Ioc R M) (Set.Ioi M) :=
    Set.disjoint_left.mpr fun _ ⟨_, hle⟩ hgt ↦ not_lt_of_ge hle hgt
  have hint_Ioc : IntegrableOn g (Set.Ioc R M) :=
    (hg.integrableOn_Icc (a := R) (b := M)).mono_set Set.Ioc_subset_Icc_self
  have hint_IoiM : IntegrableOn g (Set.Ioi M) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi M)).congr_fun (fun r hr ↦ ?_)
      measurableSet_Ioi
    exact (hsupp r hr).symm
  have hint : IntegrableOn g (Set.Ioi R) := by
    rw [hsplit]
    exact hint_Ioc.union hint_IoiM
  have heq : ∫ r in Set.Ioi R, g r = ∫ r in R..M, g r := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_IoiM]
    have hzero : ∫ r in Set.Ioi M, g r = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hsupp r hr]
      simp
    rw [hzero, add_zero, intervalIntegral.integral_of_le hRM]
  exact ⟨hint, heq⟩

private theorem support_deriv_subset_of_tsupport {f : ℝ → ℝ} {M r : ℝ}
    (hsupp : ∀ x : ℝ, M ≤ x → x ∉ tsupport f) (hr : M < r) :
    f r = 0 ∧ deriv f r = 0 := by
  have hnot : r ∉ tsupport f := hsupp r hr.le
  have hf0 : f r = 0 := image_eq_zero_of_notMem_tsupport hnot
  have hU : (tsupport f)ᶜ ∈ 𝓝 r := (isClosed_tsupport f).isOpen_compl.mem_nhds hnot
  have hev : f =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem hU fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hdf0 : deriv f r = 0 := by
    rw [hev.deriv_eq, deriv_const]
  exact ⟨hf0, hdf0⟩

/-- Integrability of `r ↦ f r ^ 2` and `r ↦ r ^ 2 * (deriv f r) ^ 2` on `Set.Ioi R` for compactly
supported `C¹` functions. -/
theorem integrableOn_radial_hardy_Ioi {R : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    IntegrableOn (fun r ↦ f r ^ 2) (Set.Ioi R) ∧
      IntegrableOn (fun r ↦ r ^ 2 * (deriv f r) ^ 2) (Set.Ioi R) := by
  obtain ⟨M, hRM, hsupp⟩ := exists_upper_bound_tsupport hc R
  have hcont_f : Continuous f := (hf.differentiable one_ne_zero).continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv le_rfl
  refine ⟨(integrableOn_Ioi_of_continuous_of_support_subset hRM (g := fun r ↦ f r ^ 2)
      (hcont_f.pow 2) fun r hr ↦ by rw [(support_deriv_subset_of_tsupport hsupp hr).1]; norm_num).1,
    (integrableOn_Ioi_of_continuous_of_support_subset hRM
      (g := fun r ↦ r ^ 2 * (deriv f r) ^ 2) ((continuous_id.pow 2).mul (hcont_df.pow 2))
      fun r hr ↦ by rw [(support_deriv_subset_of_tsupport hsupp hr).2]; norm_num).1⟩

/-- **Half-line `[R, ∞)` weighted radial Hardy inequality** with boundary term `2 * R * f R ^ 2`:
for `R : ℝ` and compactly supported `C¹` `f : ℝ → ℝ`,
`∫ r in Set.Ioi R, f r ^ 2 + 2 * R * f R ^ 2 ≤ 4 * ∫ r in Set.Ioi R, r ^ 2 * (deriv f r) ^ 2`. -/
theorem radial_hardy_Ioi_with_boundary {R : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ r in Set.Ioi R, f r ^ 2) + 2 * R * f R ^ 2 ≤
      4 * ∫ r in Set.Ioi R, r ^ 2 * (deriv f r) ^ 2 := by
  obtain ⟨M, hRM, hsupp⟩ := exists_upper_bound_tsupport hc R
  have hcont_f : Continuous f := (hf.differentiable one_ne_zero).continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hlhs := (integrableOn_Ioi_of_continuous_of_support_subset hRM (g := fun r ↦ f r ^ 2)
    (hcont_f.pow 2) fun r hr ↦ by rw [(support_deriv_subset_of_tsupport hsupp hr).1]; norm_num).2
  have hrhs := (integrableOn_Ioi_of_continuous_of_support_subset hRM
    (g := fun r ↦ r ^ 2 * (deriv f r) ^ 2) ((continuous_id.pow 2).mul (hcont_df.pow 2))
    fun r hr ↦ by rw [(support_deriv_subset_of_tsupport hsupp hr).2]; norm_num).2
  have hM0 : f M = 0 := image_eq_zero_of_notMem_tsupport (hsupp M le_rfl)
  rw [hlhs, hrhs]
  exact radial_hardy_interval hRM hf hM0

/-- **Half-line `[R, ∞)` weighted radial Hardy inequality**: for `0 ≤ R` and compactly supported
`C¹` `f : ℝ → ℝ`,
`∫ r in Set.Ioi R, f r ^ 2 ≤ 4 * ∫ r in Set.Ioi R, r ^ 2 * (deriv f r) ^ 2`. -/
theorem radial_hardy_Ioi {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ r in Set.Ioi R, f r ^ 2 ≤ 4 * ∫ r in Set.Ioi R, r ^ 2 * (deriv f r) ^ 2 := by
  have h := radial_hardy_Ioi_with_boundary (R := R) hf hc
  have hbd : 0 ≤ 2 * R * f R ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hR) (sq_nonneg _)
  linarith

/-- **Weighted `r⁻¹` radial Hardy inequality on `(R, ∞)`**: for `0 ≤ R` and compactly supported
`C¹` `f : ℝ → ℝ`,
`∫ r in Set.Ioi R, (r⁻¹ * f r) ^ 2 * r ^ 2 ≤ 4 * ∫ r in Set.Ioi R, (deriv f r) ^ 2 * r ^ 2`. -/
theorem radial_hardy_Ioi_weighted {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ r in Set.Ioi R, (r⁻¹ * f r) ^ 2 * r ^ 2 ≤
      4 * ∫ r in Set.Ioi R, (deriv f r) ^ 2 * r ^ 2 := by
  have h := radial_hardy_Ioi hR hf hc
  rw [← radialWeightedL2Sq_eq_integral_sq hR f, radialWeightedL2Sq_def] at h
  have hrhs : (∫ r in Set.Ioi R, r ^ 2 * (deriv f r) ^ 2) =
      ∫ r in Set.Ioi R, (deriv f r) ^ 2 * r ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _
  rwa [← hrhs]

/-- Functional formulation of the weighted radial Hardy inequality on `(R, ∞)`. -/
theorem radial_hardy_functional {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    radialWeightedL2Sq R f ≤ 4 * radialDerivWeightedL2Sq R f := by
  rw [radialWeightedL2Sq_def, radialDerivWeightedL2Sq_def]
  exact radial_hardy_Ioi_weighted hR hf hc

/-! ### 3. Product-Measure / Angular-Integrated Radial Hardy Inequality -/

/-- **Product-measure / spherical-null-cone weighted radial Hardy inequality**: integrating the 1D
weighted radial Hardy inequality over any measure space `(Ω, μ)` (such as `(S², dω)`). -/
theorem radial_hardy_measure_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {R : ℝ} (hR : 0 ≤ R) (φ : Ω → ℝ → ℝ)
    (hφ : ∀ ω, ContDiff ℝ 1 (φ ω)) (hc : ∀ ω, HasCompactSupport (φ ω))
    (hlhs : Integrable (fun ω ↦ ∫ r in Set.Ioi R, (r⁻¹ * φ ω r) ^ 2 * r ^ 2) μ)
    (hrhs : Integrable (fun ω ↦ ∫ r in Set.Ioi R, (deriv (φ ω) r) ^ 2 * r ^ 2) μ) :
    ∫ ω, (∫ r in Set.Ioi R, (r⁻¹ * φ ω r) ^ 2 * r ^ 2) ∂μ ≤
      4 * ∫ ω, (∫ r in Set.Ioi R, (deriv (φ ω) r) ^ 2 * r ^ 2) ∂μ := by
  have hmono :
      ∫ ω, (∫ r in Set.Ioi R, (r⁻¹ * φ ω r) ^ 2 * r ^ 2) ∂μ ≤
        ∫ ω, (4 * ∫ r in Set.Ioi R, (deriv (φ ω) r) ^ 2 * r ^ 2) ∂μ :=
    integral_mono hlhs (hrhs.const_mul 4) fun ω ↦
      radial_hardy_Ioi_weighted hR (hφ ω) (hc ω)
  simpa [integral_const_mul] using hmono

/-- **Product-measure / spherical-null-cone radial Hardy inequality with nonnegative angular term**:
for any `A ≥ 0` (for example an angular derivative energy `∫ |∇̸ φ|²`),
`∫ ω, ∫_{r > R} (r⁻¹ φ)² r² ≤ 4 ∫ ω, ∫_{r > R} (∂_r φ)² r² + A`. -/
theorem radial_hardy_measure_integral_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (φ : Ω → ℝ → ℝ)
    (hφ : ∀ ω, ContDiff ℝ 1 (φ ω)) (hc : ∀ ω, HasCompactSupport (φ ω))
    (hlhs : Integrable (fun ω ↦ ∫ r in Set.Ioi R, (r⁻¹ * φ ω r) ^ 2 * r ^ 2) μ)
    (hrhs : Integrable (fun ω ↦ ∫ r in Set.Ioi R, (deriv (φ ω) r) ^ 2 * r ^ 2) μ) :
    ∫ ω, (∫ r in Set.Ioi R, (r⁻¹ * φ ω r) ^ 2 * r ^ 2) ∂μ ≤
      4 * ∫ ω, (∫ r in Set.Ioi R, (deriv (φ ω) r) ^ 2 * r ^ 2) ∂μ + A := by
  linarith [radial_hardy_measure_integral μ hR φ hφ hc hlhs hrhs]

/-! ### 4. Concrete 0-Axiom Non-Trivial Witnesses -/

/-- Concrete polynomial witness on `[1, 2]`: `f(r) = (2 - r)^2` satisfies `f(2) = 0`,
`f(1) = 1 ≠ 0`, and the weighted radial Hardy inequality with boundary term `2 * 1 * f(1)^2`. -/
theorem radial_hardy_interval_witness :
    let f : ℝ → ℝ := fun r ↦ (2 - r) ^ 2
    f 1 = 1 ∧ f 2 = 0 ∧ ContDiff ℝ 1 f ∧
      (∫ r in (1 : ℝ)..2, f r ^ 2) + 2 * (1 : ℝ) * f 1 ^ 2 ≤
        4 * ∫ r in (1 : ℝ)..2, r ^ 2 * (deriv f r) ^ 2 := by
  intro f
  have hf : ContDiff ℝ 1 f := (contDiff_const.sub contDiff_id).pow 2
  have hf1 : f 1 = 1 := by norm_num [f]
  have hf2 : f 2 = 0 := by norm_num [f]
  exact ⟨hf1, hf2, hf, radial_hardy_interval (by norm_num) hf hf2⟩

private noncomputable def bumpSq (r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ 2 then r ^ 2 * (2 - r) ^ 2 else 0

private def bumpSqDeriv (r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ 2 then 2 * r * (2 - r) ^ 2 - 2 * r ^ 2 * (2 - r) else 0

private theorem hasDerivAt_bumpSq (r : ℝ) : HasDerivAt bumpSq (bumpSqDeriv r) r := by
  let p : ℝ → ℝ := fun t ↦ t ^ 2 * (2 - t) ^ 2
  let p' : ℝ → ℝ := fun t ↦ 2 * t * (2 - t) ^ 2 - 2 * t ^ 2 * (2 - t)
  have hp : ∀ t, HasDerivAt p (p' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ ↦ (2 - s) ^ 2) (-2 * (2 - t)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ 2 - s) (0 - 1) t :=
        (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
      have := hs.pow 2
      convert this using 1
      · ring
    convert h1.mul h2 using 1
    simp only [p']; ring
  by_cases hlt0 : r < 0
  · have hev : bumpSq =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ by
        simp [bumpSq, not_le.mpr ht]
    have hval : bumpSqDeriv r = 0 := by simp [bumpSqDeriv, not_le.mpr hlt0]
    rw [hval]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt2 : 2 < r
    · have hev : bumpSq =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt2) fun t ht ↦ by
          simp [bumpSq, not_le.mpr ht]
      have hval : bumpSqDeriv r = 0 := by simp [bumpSqDeriv, not_le.mpr hgt2]
      rw [hval]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    · have hr0 : 0 ≤ r := le_of_not_gt hlt0
      have hr2 : r ≤ 2 := le_of_not_gt hgt2
      by_cases heq0 : r = 0
      · subst heq0
        have hp'0 : p' 0 = 0 := by norm_num [p']
        have hright : HasDerivWithinAt bumpSq 0 (Ici 0) 0 := by
          have h1 : HasDerivWithinAt p 0 (Ici 0) 0 :=
            (hp 0).hasDerivWithinAt.congr_deriv hp'0
          refine h1.congr_of_eventuallyEq ?_ (by simp [bumpSq, p])
          exact Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 2))
            fun t ht ↦ by simp [bumpSq, p, ht.1, ht.2.le]
        have hleft : HasDerivWithinAt bumpSq 0 (Iic 0) 0 := by
          refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun t ht ↦ ?_)
            (by simp [bumpSq])
          by_cases h0 : t = 0
          · subst h0; simp [bumpSq]
          · simp [bumpSq, not_le.mpr (lt_of_le_of_ne ht h0)]
        have hunion : HasDerivWithinAt bumpSq 0 (Iic 0 ∪ Ici 0) 0 := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        simpa [bumpSqDeriv] using hunion
      · by_cases heq2 : r = 2
        · subst heq2
          have hp'2 : p' 2 = 0 := by norm_num [p']
          have hleft : HasDerivWithinAt bumpSq 0 (Iic 2) 2 := by
            have h1 : HasDerivWithinAt p 0 (Iic 2) 2 :=
              (hp 2).hasDerivWithinAt.congr_deriv hp'2
            refine h1.congr_of_eventuallyEq ?_ (by simp [bumpSq, p])
            exact Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 2))
              fun t ht ↦ by simp [bumpSq, p, ht.1.le, ht.2]
          have hright : HasDerivWithinAt bumpSq 0 (Ici 2) 2 := by
            refine (hasDerivWithinAt_const (2 : ℝ) (Ici 2) (0 : ℝ)).congr (fun t ht ↦ ?_)
              (by simp [bumpSq])
            by_cases h2 : t = 2
            · subst h2; simp [bumpSq]
            · simp [bumpSq, not_le.mpr (lt_of_le_of_ne ht (Ne.symm h2))]
          have hunion : HasDerivWithinAt bumpSq 0 (Iic 2 ∪ Ici 2) 2 := hleft.union hright
          rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
          simpa [bumpSqDeriv] using hunion
        · have hr0' : 0 < r := lt_of_le_of_ne hr0 (Ne.symm heq0)
          have hr2' : r < 2 := lt_of_le_of_ne hr2 heq2
          have hev : bumpSq =ᶠ[𝓝 r] p :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr0' hr2') fun t ht ↦ by
              simp [bumpSq, p, ht.1.le, ht.2.le]
          have hval : bumpSqDeriv r = p' r := by simp [bumpSqDeriv, p', hr0, hr2]
          rw [hval]
          exact (hp r).congr_of_eventuallyEq hev

private theorem continuous_bumpSqDeriv : Continuous bumpSqDeriv := by
  let p' : ℝ → ℝ := fun t ↦ 2 * t * (2 - t) ^ 2 - 2 * t ^ 2 * (2 - t)
  have hp' : Continuous p' :=
    (((continuous_const.mul continuous_id).mul ((continuous_const.sub continuous_id).pow 2)).sub
      (((continuous_const.mul (continuous_id.pow 2)).mul (continuous_const.sub continuous_id))))
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hlt0 : r < 0
  · have hev : bumpSqDeriv =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ by
        simp [bumpSqDeriv, not_le.mpr ht]
    exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  · by_cases hgt2 : 2 < r
    · have hev : bumpSqDeriv =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt2) fun t ht ↦ by
          simp [bumpSqDeriv, not_le.mpr ht]
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
    · have hr0 : 0 ≤ r := le_of_not_gt hlt0
      have hr2 : r ≤ 2 := le_of_not_gt hgt2
      by_cases heq0 : r = 0
      · subst heq0
        have hright : ContinuousWithinAt bumpSqDeriv (Ici 0) 0 := by
          refine (hp'.continuousWithinAt (s := Ici 0) (x := 0)).congr_of_eventuallyEq ?_
            (by simp [bumpSqDeriv, p'])
          exact Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 2))
            fun t ht ↦ by simp [bumpSqDeriv, p', ht.1, ht.2.le]
        have hleft : ContinuousWithinAt bumpSqDeriv (Iic 0) 0 := by
          refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun t ht ↦ ?_)
            (by simp [bumpSqDeriv])
          by_cases h0 : t = 0
          · subst h0; simp [bumpSqDeriv]
          · simp [bumpSqDeriv, not_le.mpr (lt_of_le_of_ne ht h0)]
        have hunion : ContinuousWithinAt bumpSqDeriv (Iic 0 ∪ Ici 0) 0 := hleft.union hright
        rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
      · by_cases heq2 : r = 2
        · subst heq2
          have hleft : ContinuousWithinAt bumpSqDeriv (Iic 2) 2 := by
            refine (hp'.continuousWithinAt (s := Iic 2) (x := 2)).congr_of_eventuallyEq ?_
              (by simp [bumpSqDeriv, p'])
            exact Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 2))
              fun t ht ↦ by simp [bumpSqDeriv, p', ht.1.le, ht.2]
          have hright : ContinuousWithinAt bumpSqDeriv (Ici 2) 2 := by
            refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun t ht ↦ ?_)
              (by simp [bumpSqDeriv])
            by_cases h2 : t = 2
            · subst h2; simp [bumpSqDeriv]
            · simp [bumpSqDeriv, not_le.mpr (lt_of_le_of_ne ht (Ne.symm h2))]
          have hunion : ContinuousWithinAt bumpSqDeriv (Iic 2 ∪ Ici 2) 2 := hleft.union hright
          rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
        · have hr0' : 0 < r := lt_of_le_of_ne hr0 (Ne.symm heq0)
          have hr2' : r < 2 := lt_of_le_of_ne hr2 heq2
          have hev : bumpSqDeriv =ᶠ[𝓝 r] p' :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr0' hr2') fun t ht ↦ by
              simp [bumpSqDeriv, p', ht.1.le, ht.2.le]
          exact hp'.continuousAt.congr hev.symm

private theorem contDiff_bumpSq : ContDiff ℝ 1 bumpSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_bumpSq r).differentiableAt, ?_⟩
  have hderiv : deriv bumpSq = bumpSqDeriv := funext fun r ↦ (hasDerivAt_bumpSq r).deriv
  rw [hderiv]
  exact continuous_bumpSqDeriv

private theorem hasCompactSupport_bumpSq : HasCompactSupport bumpSq :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 2))
    fun r hr ↦ by
      by_contra hnot
      rw [Set.mem_Icc] at hnot
      apply hr
      simp [bumpSq, hnot]

/-- Concrete compactly supported `C¹` witness on `(0, ∞)`: `bumpSq` vanishes outside `[0, 2]`,
satisfies `bumpSq 1 = 1 ≠ 0`, and verifies the half-line weighted radial Hardy inequality. -/
theorem radial_hardy_Ioi_witness :
    ∃ f : ℝ → ℝ, f 1 = 1 ∧ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      radialWeightedL2Sq 0 f ≤ 4 * radialDerivWeightedL2Sq 0 f :=
  ⟨bumpSq, by norm_num [bumpSq], contDiff_bumpSq, hasCompactSupport_bumpSq,
    radial_hardy_functional le_rfl contDiff_bumpSq hasCompactSupport_bumpSq⟩

end Analysis.Calculus

end
