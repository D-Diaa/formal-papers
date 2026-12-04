module

public import PaperLib.Probability.LogSobolev.OttoReznikoffCore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Single-Site Conditional Gibbs Disintegration and `C¹` Regularity

This module develops the single-site conditional Gibbs disintegration and parametric
differentiation machinery for the Otto–Reznikoff logarithmic Sobolev theorem
(`PaperLib.Probability.LogSobolev.OttoReznikoff`):

1. **Single-site conditional Gibbs measures `condGibbs` and operators `condExpectSite`**: defines
   `condGibbs ν β H i x = (ν i).tilted (fun y ↦ -β * H (Function.update x i y))` and
   `condExpectSite ν β H i g x = ∫ y, g (Function.update x i y) ∂condGibbs ν β H i x`,
   proving measurability, pointwise range preservation, exact conditional disintegration
   (`integral_condExpectSite`) for arbitrary `[∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)]`
   families, and the single-site conditional entropy chain rule
   (`entropy_sub_entropy_condExpectSite_le`).
2. **Cross-Hessian bounds and `C¹` regularity**: from `ContDiff ℝ 2 H`, uniform cross-Hessian
   bounds `‖D^2 H(x)(e_i u, e_j v)‖ ≤ κ i j ‖u‖ ‖v‖` (`i ≠ j`), and uniform
   conditional LSI (which supplies Herbst exponential-moment domination of `y ↦ ‖y‖`), proves
   `ContDiff ℝ 1` of `condExpectSite ν β H i g` together with the explicit
   derivative-covariance identity (`condExpectSite_contDiff_one`).

## Main declarations

* `MeasureTheory.Measure.condGibbs`, `MeasureTheory.Measure.condGibbs_def`,
  `MeasureTheory.Measure.condGibbs_update_self`,
  `MeasureTheory.Measure.condExpectSite`, `MeasureTheory.Measure.condExpectSite_def`,
  `MeasureTheory.Measure.condExpectSite_update_self`,
  `MeasureTheory.Measure.isProbabilityMeasure_condGibbs`,
  `MeasureTheory.Measure.condExpectSite_mem_Icc`,
  `MeasureTheory.Measure.measurable_condExpectSite`,
  `MeasureTheory.Measure.integral_condExpectSite`,
  `MeasureTheory.Measure.entropy_sub_entropy_condExpectSite_le`.
* `MeasureTheory.Measure.abs_fderiv_update_sub_le_of_crossHessian`,
  `MeasureTheory.Measure.condExpectSite_contDiff_one`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal Topology

namespace MeasureTheory.Measure

/-! ### Part 1: Single-site conditional Gibbs measures and conditional disintegration -/

section ConditionalGibbs

section BasicDefs

variable {E : Type*} [MeasurableSpace E]

/-- Single-site conditional Gibbs probability measure at coordinate `i` given configuration
`x : Fin N → E`, defined by tilting `ν i` by `y ↦ -β * H (Function.update x i y)`. -/
@[expose] def condGibbs {N : ℕ} (ν : Fin N → Measure E) (β : ℝ) (H : (Fin N → E) → ℝ)
    (i : Fin N) (x : Fin N → E) : Measure E :=
  (ν i).tilted (fun y ↦ -β * H (Function.update x i y))

/-- Definitional unfolding of `MeasureTheory.Measure.condGibbs`. -/
theorem condGibbs_def {N : ℕ} (ν : Fin N → Measure E) (β : ℝ) (H : (Fin N → E) → ℝ)
    (i : Fin N) (x : Fin N → E) :
    condGibbs ν β H i x = (ν i).tilted (fun y ↦ -β * H (Function.update x i y)) := rfl

/-- Updating `x` at coordinate `i` leaves `condGibbs ν β H i x` unchanged. -/
@[simp, grind =]
theorem condGibbs_update_self {N : ℕ} (ν : Fin N → Measure E) (β : ℝ)
    (H : (Fin N → E) → ℝ) (i : Fin N) (x : Fin N → E) (z : E) :
    condGibbs ν β H i (Function.update x i z) = condGibbs ν β H i x := by
  simp only [condGibbs_def, Function.update_idem]

/-- Single-site conditional Gibbs expectation operator
`P_i g(x) = ∫ y, g (update x i y) dμ_{i}(x)`. -/
@[expose] def condExpectSite {N : ℕ} (ν : Fin N → Measure E) (β : ℝ)
    (H : (Fin N → E) → ℝ) (i : Fin N) (g : (Fin N → E) → ℝ) (x : Fin N → E) : ℝ :=
  ∫ y, g (Function.update x i y) ∂condGibbs ν β H i x

/-- Definitional unfolding of `MeasureTheory.Measure.condExpectSite`. -/
theorem condExpectSite_def {N : ℕ} (ν : Fin N → Measure E) (β : ℝ)
    (H : (Fin N → E) → ℝ) (i : Fin N) (g : (Fin N → E) → ℝ) (x : Fin N → E) :
    condExpectSite ν β H i g x = ∫ y, g (Function.update x i y) ∂condGibbs ν β H i x := rfl

/-- Updating `x` at coordinate `i` leaves `condExpectSite ν β H i g x` unchanged. -/
@[simp, grind =]
theorem condExpectSite_update_self {N : ℕ} (ν : Fin N → Measure E) (β : ℝ)
    (H : (Fin N → E) → ℝ) (i : Fin N) (g : (Fin N → E) → ℝ) (x : Fin N → E) (z : E) :
    condExpectSite ν β H i g (Function.update x i z) = condExpectSite ν β H i g x := by
  simp only [condExpectSite_def, condGibbs_update_self, Function.update_idem]

/-- Each single-site conditional Gibbs measure is a probability measure whenever
`y ↦ exp (-β * H (Function.update x i y))` is `(ν i)`-integrable and `NeZero (ν i)`. -/
theorem isProbabilityMeasure_condGibbs {N : ℕ} (ν : Fin N → Measure E) (β : ℝ)
    (H : (Fin N → E) → ℝ) (i : Fin N) [NeZero (ν i)] (x : Fin N → E)
    (hint : Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i)) :
    IsProbabilityMeasure (condGibbs ν β H i x) :=
  isProbabilityMeasure_tilted hint

/-- Pointwise bounds `a ≤ g ≤ M` are preserved by `condExpectSite` when `condGibbs` is a
probability measure. -/
theorem condExpectSite_mem_Icc {N : ℕ} {ν : Fin N → Measure E} {β : ℝ}
    {H : (Fin N → E) → ℝ} {i : Fin N} {g : (Fin N → E) → ℝ} {a M : ℝ}
    (hprob : ∀ x, IsProbabilityMeasure (condGibbs ν β H i x))
    (hg_meas : Measurable g) (ha : ∀ x, a ≤ g x) (hM : ∀ x, g x ≤ M) (x : Fin N → E) :
    condExpectSite ν β H i g x ∈ Icc a M := by
  have := hprob x
  have hgm : Measurable (fun y ↦ g (Function.update x i y)) :=
    hg_meas.comp (measurable_update'.comp (measurable_const.prodMk measurable_id))
  have hint : Integrable (fun y ↦ g (Function.update x i y)) (condGibbs ν β H i x) :=
    Integrable.of_bound hgm.aestronglyMeasurable (max |a| |M|) (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have ha' := neg_abs_le a
      have hm' := le_abs_self M
      constructor <;> linarith [ha (Function.update x i y), hM (Function.update x i y),
        le_max_left |a| |M|, le_max_right |a| |M|])
  refine ⟨?_, ?_⟩
  · have hca : a = ∫ _, a ∂condGibbs ν β H i x := by simp
    rw [hca, condExpectSite_def]
    exact integral_mono (integrable_const a) hint fun y ↦ ha _
  · have hcm : M = ∫ _, M ∂condGibbs ν β H i x := by simp
    rw [hcm, condExpectSite_def]
    exact integral_mono hint (integrable_const M) fun y ↦ hM _

end BasicDefs

section DisintegrationAndChainRule

private lemma neZero_measurePi {E : Type*} [MeasurableSpace E] {N : ℕ} (ν : Fin N → Measure E)
    [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)] : NeZero (Measure.pi ν) :=
  ⟨fun h ↦ by
    have hu : (Measure.pi ν) univ = 0 := by simp [h]
    rw [Measure.pi_univ] at hu
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hu
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne (ν i)) hi⟩

/-- Measurability of `condExpectSite ν β H i g` when `H` and `g` are measurable. -/
theorem measurable_condExpectSite {E : Type*} [MeasurableSpace E] {N : ℕ}
    (ν : Fin N → Measure E) [∀ i, SigmaFinite (ν i)] (β : ℝ) {H : (Fin N → E) → ℝ}
    (hH : Measurable H) (i : Fin N) {g : (Fin N → E) → ℝ} (hg_meas : Measurable g) :
    Measurable (condExpectSite ν β H i g) := by
  let Z : (Fin N → E) → ℝ :=
    fun x ↦ ∫ y, Real.exp (-β * H (Function.update x i y)) ∂ν i
  have hnum_m : Measurable (fun x ↦
      ∫ y, g (Function.update x i y) * Real.exp (-β * H (Function.update x i y)) ∂ν i) :=
    (((hg_meas.comp measurable_update').mul
      (((hH.comp measurable_update').const_mul
        (-β)).exp)).stronglyMeasurable.integral_prod_right').measurable
  have hden_m : Measurable Z :=
    ((((hH.comp measurable_update').const_mul
      (-β)).exp).stronglyMeasurable.integral_prod_right').measurable
  have heq : condExpectSite ν β H i g = fun x ↦
      (∫ y, g (Function.update x i y) *
        Real.exp (-β * H (Function.update x i y)) ∂ν i) / Z x := by
    ext x
    rw [condExpectSite_def, condGibbs_def, integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _)]
    rw [integral_div]
  rw [heq]
  exact hnum_m.div hden_m

/-- **Exact conditional disintegration for `condExpectSite`**: under `[∀ i, SigmaFinite (ν i)]`
and `[∀ i, NeZero (ν i)]`, for the global Gibbs probability measure
`μN = (Measure.pi ν).tilted (fun x ↦ -β * H x)` and every bounded measurable function `g`,
`∫ x, condExpectSite ν β H i g x ∂μN = ∫ x, g x ∂μN`. -/
theorem integral_condExpectSite {E : Type*} [MeasurableSpace E] [Nonempty E] {N : ℕ}
    (ν : Fin N → Measure E) [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)]
    (β : ℝ) {H : (Fin N → E) → ℝ} (hH : Measurable H)
    (hH_int : Integrable (fun x ↦ Real.exp (-β * H x)) (Measure.pi ν))
    (hcond_int : ∀ (i : Fin N) (x : Fin N → E),
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i))
    (i : Fin N) {g : (Fin N → E) → ℝ} (hg_meas : Measurable g) {M : ℝ}
    (hg_bdd : ∀ x, |g x| ≤ M) :
    ∫ x, condExpectSite ν β H i g x ∂((Measure.pi ν).tilted (fun x ↦ -β * H x)) =
      ∫ x, g x ∂((Measure.pi ν).tilted (fun x ↦ -β * H x)) := by
  let μ₀ := Measure.pi ν
  let Z : (Fin N → E) → ℝ :=
    fun x ↦ ∫ y, Real.exp (-β * H (Function.update x i y)) ∂ν i
  have hZ_pos (x : Fin N → E) : 0 < Z x := integral_exp_pos (hcond_int i x)
  let e := Equiv.piSplitAt i (fun _ : Fin N ↦ E)
  let μ_hat : Measure (∀ j : {k : Fin N // k ≠ i}, E) := Measure.pi fun j ↦ ν j.1
  have hmp := TauCeti.measurePreserving_piSplitAt ν i
  have he_meas :
      Measurable (e.symm : E × (∀ j : {k : Fin N // k ≠ i}, E) → Fin N → E) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    by_cases hk : k = i
    · subst hk; simpa [e] using measurable_fst
    · have : (fun p : E × (∀ j : {k : Fin N // k ≠ i}, E) ↦ e.symm p k) =
          fun p ↦ p.2 (⟨k, hk⟩ : {j : Fin N // j ≠ i}) := by
        ext p; simp [e, hk, Equiv.piSplitAt_symm_apply]
      rw [this]
      exact (measurable_pi_apply (⟨k, hk⟩ : {j : Fin N // j ≠ i})).comp measurable_snd
  have hmp_symm : MeasurePreserving e.symm ((ν i).prod μ_hat) μ₀ := by
    refine ⟨he_meas, ?_⟩
    rw [← hmp.map_eq, Measure.map_map he_meas hmp.measurable]
    have hid : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
    rw [hid, Measure.map_id]
  have hPg_meas : Measurable (condExpectSite ν β H i g) :=
    measurable_condExpectSite ν β hH i hg_meas
  have hPg_bdd (x : Fin N → E) : |condExpectSite ν β H i g x| ≤ M := abs_le.mpr <|
    condExpectSite_mem_Icc (fun z ↦ isProbabilityMeasure_condGibbs ν β H i z (hcond_int i z))
      hg_meas (fun z ↦ neg_abs_le (g z) |>.trans' (neg_le_neg (hg_bdd z)))
      (fun z ↦ (le_abs_self (g z)).trans (hg_bdd z)) x
  rw [integral_tilted, integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  congr 1
  have hL_int : Integrable (fun x ↦ Real.exp (-β * H x) * condExpectSite ν β H i g x) μ₀ :=
    (hH_int.const_mul M).mono'
      (((hH.const_mul (-β)).exp).aestronglyMeasurable.mul hPg_meas.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hPg_bdd x) (Real.exp_pos _).le)
  have hR_int : Integrable (fun x ↦ Real.exp (-β * H x) * g x) μ₀ :=
    (hH_int.const_mul M).mono'
      (((hH.const_mul (-β)).exp).aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hg_bdd x) (Real.exp_pos _).le)
  have hcomp_L : ∫ x, Real.exp (-β * H x) * condExpectSite ν β H i g x ∂μ₀ =
      ∫ p : E × (∀ j : {k : Fin N // k ≠ i}, E),
        Real.exp (-β * H (e.symm p)) *
          condExpectSite ν β H i g (e.symm p) ∂((ν i).prod μ_hat) := by
    rw [← hmp_symm.map_eq, integral_map he_meas.aemeasurable
      (hmp_symm.map_eq.symm ▸ hL_int.aestronglyMeasurable)]
  have hcomp_R : ∫ x, Real.exp (-β * H x) * g x ∂μ₀ =
      ∫ p : E × (∀ j : {k : Fin N // k ≠ i}, E),
        Real.exp (-β * H (e.symm p)) * g (e.symm p) ∂((ν i).prod μ_hat) := by
    rw [← hmp_symm.map_eq, integral_map he_meas.aemeasurable
      (hmp_symm.map_eq.symm ▸ hR_int.aestronglyMeasurable)]
  rw [hcomp_L, hcomp_R,
    integral_prod_symm
      (fun p ↦ Real.exp (-β * H (e.symm p)) * condExpectSite ν β H i g (e.symm p))
      (hmp_symm.integrable_comp_of_integrable hL_int),
    integral_prod_symm (fun p ↦ Real.exp (-β * H (e.symm p)) * g (e.symm p))
      (hmp_symm.integrable_comp_of_integrable hR_int)]
  refine integral_congr_ae (.of_forall fun xRest ↦ ?_)
  let y₀ : E := Classical.arbitrary E
  let x₀ : Fin N → E := e.symm (y₀, xRest)
  have hsymm_eq (y : E) : e.symm (y, xRest) = Function.update x₀ i y := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [e, x₀]
    · simp [e, x₀, hk, Equiv.piSplitAt_symm_apply]
  simp_rw [hsymm_eq, condExpectSite_update_self]
  have hLHS :
      (∫ y, Real.exp (-β * H (Function.update x₀ i y)) *
          condExpectSite ν β H i g x₀ ∂ν i) =
        Z x₀ * condExpectSite ν β H i g x₀ := by
    rw [integral_mul_const]
  rw [hLHS, condExpectSite_def, condGibbs_def, integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  change Z x₀ * ((∫ y, Real.exp (-β * H (Function.update x₀ i y)) *
      g (Function.update x₀ i y) ∂ν i) / Z x₀) = _
  rw [mul_div_cancel₀ _ (hZ_pos x₀).ne']

private def singleCLM {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin N) : E →L[ℝ] (Fin N → E) :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ Function.update 0 i v
       map_add' := fun x y ↦ by ext k; by_cases hk : k = i <;> simp [hk]
       map_smul' := fun c v ↦ by ext k; by_cases hk : k = i <;> simp [hk] } :
      E →ₗ[ℝ] (Fin N → E))
    1 (fun v ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k ↦ by
        by_cases hk : k = i <;> simp [hk])

private lemma singleCLM_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin N) (v : E) : singleCLM i v = Pi.single i v := by
  ext k; by_cases hk : k = i <;> simp [singleCLM, hk]

private lemma norm_singleCLM_le {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin N) : ‖singleCLM (N := N) (E := E) i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma continuous_update_self {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : Fin N → E) (i : Fin N) :
    Continuous (fun y : E ↦ Function.update x i y) := by
  have heq : (fun y : E ↦ Function.update x i y) =
      fun y ↦ Function.update x i 0 + singleCLM i y := by
    ext y k; by_cases hk : k = i <;> simp [hk, singleCLM_apply]
  rw [heq]; exact continuous_const.add (singleCLM i).continuous

private lemma contDiff_update_self {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin N → E) (i : Fin N) : ContDiff ℝ 1 (fun y : E ↦ Function.update x i y) := by
  have heq : (fun y : E ↦ Function.update x i y) =
      fun y ↦ Function.update x i 0 + singleCLM i y := by
    ext y k; by_cases hk : k = i <;> simp [hk, singleCLM_apply]
  rw [heq]
  exact contDiff_const.add ((singleCLM (N := N) (E := E) i).contDiff.of_le le_top)

private lemma hasFDerivAt_update_self {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : Fin N → E) (i : Fin N) (y : E) :
    HasFDerivAt (fun z ↦ Function.update x i z) (singleCLM i) y := by
  have heq : (fun z ↦ Function.update x i z) =
      fun z ↦ Function.update x i 0 + singleCLM i z := by
    ext z k; by_cases hk : k = i <;> simp [hk, singleCLM_apply]
  rw [heq]
  exact ((singleCLM i).hasFDerivAt.const_add (Function.update x i 0))

private lemma fderiv_update_self_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin N → E) → ℝ} (hf : Differentiable ℝ f) (x : Fin N → E) (i : Fin N) (y : E) :
    fderiv ℝ (fun z ↦ f (Function.update x i z)) y =
      (fderiv ℝ f (Function.update x i y)).comp (singleCLM i) :=
  ((hf (Function.update x i y)).hasFDerivAt.comp y (hasFDerivAt_update_self x i y)).fderiv

/-- **Single-site conditional entropy chain rule**: for a bounded `C¹` function `g` with
`0 < a ≤ g ≤ M` and bounded coordinate derivative at `i`, if every conditional Gibbs measure
`condGibbs ν β H i x` satisfies `LogSobolevInequality lam⁻¹` (`0 < lam`), then
`μN.entropy g - μN.entropy (condExpectSite ν β H i g) ≤`
`(2 * lam)⁻¹ * ∫ x, ‖D_i g(x)‖² / g(x) dμN`. -/
theorem entropy_sub_entropy_condExpectSite_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (ν : Fin N → Measure E) [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)]
    (β : ℝ) {H : (Fin N → E) → ℝ} (hH : Measurable H)
    (hH_int : Integrable (fun x ↦ Real.exp (-β * H x)) (Measure.pi ν))
    (hcond_int : ∀ (i : Fin N) (x : Fin N → E),
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i))
    {i : Fin N} {lam : ℝ} (hlam : 0 < lam)
    (hLSI : ∀ x : Fin N → E, (condGibbs ν β H i x).LogSobolevInequality lam⁻¹)
    {g : (Fin N → E) → ℝ} (hg : ContDiff ℝ 1 g) {a M B : ℝ} (ha : 0 < a)
    (hga : ∀ x, a ≤ g x) (hgM : ∀ x, g x ≤ M)
    (hgi_bdd : ∀ x, ‖fderiv ℝ (fun z ↦ g (Function.update x i z)) (x i)‖ ≤ B) :
    let μN := (Measure.pi ν).tilted (fun x ↦ -β * H x)
    μN.entropy g - μN.entropy (condExpectSite ν β H i g) ≤
      (2 * lam)⁻¹ *
        ∫ x, ‖fderiv ℝ (fun z ↦ g (Function.update x i z)) (x i)‖ ^ 2 / g x ∂μN := by
  intro μN
  have : NeZero (Measure.pi ν) := neZero_measurePi ν
  have : IsProbabilityMeasure μN := isProbabilityMeasure_tilted hH_int
  let Pg := condExpectSite ν β H i g
  have hPg_meas : Measurable Pg := measurable_condExpectSite ν β hH i hg.continuous.measurable
  have hPg_mem (x : Fin N → E) : Pg x ∈ Icc a M :=
    condExpectSite_mem_Icc (fun z ↦ isProbabilityMeasure_condGibbs ν β H i z (hcond_int i z))
      hg.continuous.measurable hga hgM x
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := M)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hPglog_int : Integrable (fun x ↦ Pg x * Real.log (Pg x)) μN :=
    Integrable.of_bound (continuous_mul_log.measurable.comp hPg_meas).aestronglyMeasurable K
      (.of_forall fun x ↦ hK _ (hPg_mem x))
  have hPg_glog_int :
      Integrable (fun x ↦ condExpectSite ν β H i (fun z ↦ g z * Real.log (g z)) x) μN :=
    Integrable.of_bound
      (measurable_condExpectSite ν β hH i
        (continuous_mul_log.comp hg.continuous).measurable).aestronglyMeasurable K
      (.of_forall fun x ↦ by
        have hmem := condExpectSite_mem_Icc
          (fun z ↦ isProbabilityMeasure_condGibbs ν β H i z (hcond_int i z))
          (continuous_mul_log.comp hg.continuous).measurable
          (fun z ↦ (neg_abs_le _).trans' (neg_le_neg (by
            simpa [Real.norm_eq_abs] using hK _ ⟨hga z, hgM z⟩)))
          (fun z ↦ (le_abs_self _).trans (by
            simpa [Real.norm_eq_abs] using hK _ ⟨hga z, hgM z⟩)) x
        rw [Real.norm_eq_abs, abs_le]; exact hmem)
  have hint_eq : ∫ x, Pg x ∂μN = ∫ x, g x ∂μN :=
    integral_condExpectSite ν β hH hH_int hcond_int i hg.continuous.measurable (M := M)
      fun x ↦ by rw [abs_of_pos (ha.trans_le (hga x))]; exact hgM x
  have hlog_eq : ∫ x, condExpectSite ν β H i (fun z ↦ g z * Real.log (g z)) x ∂μN =
      ∫ x, g x * Real.log (g x) ∂μN :=
    integral_condExpectSite ν β hH hH_int hcond_int i
      (continuous_mul_log.comp hg.continuous).measurable (M := K)
      fun x ↦ by simpa [Real.norm_eq_abs] using hK _ ⟨hga x, hgM x⟩
  have hent_diff : μN.entropy g - μN.entropy Pg =
      ∫ x, (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y)) ∂μN := by
    rw [Measure.entropy_def, Measure.entropy_def, hint_eq]
    calc (∫ x, g x * Real.log (g x) ∂μN -
            (∫ x, g x ∂μN) * Real.log (∫ x, g x ∂μN)) -
          (∫ x, Pg x * Real.log (Pg x) ∂μN -
            (∫ x, g x ∂μN) * Real.log (∫ x, g x ∂μN))
        = ∫ x, condExpectSite ν β H i (fun z ↦ g z * Real.log (g z)) x ∂μN -
            ∫ x, Pg x * Real.log (Pg x) ∂μN := by rw [hlog_eq]; ring
      _ = ∫ x, (condExpectSite ν β H i (fun z ↦ g z * Real.log (g z)) x -
            Pg x * Real.log (Pg x)) ∂μN := (integral_sub hPg_glog_int hPglog_int).symm
      _ = ∫ x, (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y)) ∂μN :=
            integral_congr_ae (.of_forall fun x ↦ by
              dsimp only [Pg]; rw [Measure.entropy_def, condExpectSite_def, condExpectSite_def])
  let F : (Fin N → E) → ℝ := fun x ↦
    (2 * lam)⁻¹ * (‖fderiv ℝ (fun z ↦ g (Function.update x i z)) (x i)‖ ^ 2 / g x)
  have hF_cont : Continuous F := by
    have heq :
        F = fun x ↦ (2 * lam)⁻¹ * (‖(fderiv ℝ g x).comp (singleCLM i)‖ ^ 2 / g x) := by
      ext x; dsimp only [F]
      rw [fderiv_update_self_eq (hg.differentiable one_ne_zero) x i (x i),
        Function.update_eq_self]
    rw [heq]
    exact continuous_const.mul
      ((((hg.continuous_fderiv one_ne_zero).clm_comp continuous_const).norm.pow 2).div
        hg.continuous fun x ↦ (ha.trans_le (hga x)).ne')
  have hF_bdd (x : Fin N → E) : ‖F x‖ ≤ (2 * lam)⁻¹ * (B ^ 2 / a) := by
    have hnn : 0 ≤ F x :=
      mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (ha.trans_le (hga x)).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (hgi_bdd x) 2) ha (hga x)) (by positivity)
  have hPF_int : Integrable (condExpectSite ν β H i F) μN :=
    Integrable.of_bound
      (measurable_condExpectSite ν β hH i hF_cont.measurable).aestronglyMeasurable
      ((2 * lam)⁻¹ * (B ^ 2 / a)) (.of_forall fun x ↦ by
        have hmem := condExpectSite_mem_Icc
          (fun z ↦ isProbabilityMeasure_condGibbs ν β H i z (hcond_int i z)) hF_cont.measurable
          (fun z ↦ mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (ha.trans_le (hga z)).le))
          (fun z ↦ mul_le_mul_of_nonneg_left (div_le_div₀ (sq_nonneg _)
            (pow_le_pow_left₀ (norm_nonneg _) (hgi_bdd z) 2) ha (hga z)) (by positivity)) x
        rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
        exact hmem.2)
  have hslice (x : Fin N → E) :
      (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y)) ≤
        condExpectSite ν β H i F x := by
    have : IsProbabilityMeasure (condGibbs ν β H i x) :=
      isProbabilityMeasure_condGibbs ν β H i x (hcond_int i x)
    let u : E → ℝ := fun y ↦ Real.sqrt (g (Function.update x i y))
    have hu_c1 : ContDiff ℝ 1 u := contDiff_iff_contDiffAt.mpr fun y ↦
      ((hg.comp (contDiff_update_self x i)).contDiffAt).sqrt (ha.trans_le (hga _)).ne'
    have hu_bdd (y : E) : |u y| ≤ Real.sqrt M := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hgM _)
    have hdu_eq (y : E) : fderiv ℝ u y =
        (2 * u y)⁻¹ • fderiv ℝ (fun z ↦ g (Function.update x i z)) y := by
      have hupd_d : DifferentiableAt ℝ (fun z ↦ g (Function.update x i z)) y :=
        ((hg.differentiable one_ne_zero (Function.update x i y)).hasFDerivAt.comp y
          (hasFDerivAt_update_self x i y)).differentiableAt
      simpa [u, one_div, Function.comp_def] using
        ((hasDerivAt_sqrt (ha.trans_le (hga _)).ne').comp_hasFDerivAt y
          hupd_d.hasFDerivAt).fderiv
    have hdu_bdd (y : E) : ‖fderiv ℝ u y‖ ≤ (2 * Real.sqrt a)⁻¹ * B := by
      rw [hdu_eq y, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hinv : (2 * u y)⁻¹ ≤ (2 * Real.sqrt a)⁻¹ :=
        inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hga _)) zero_le_two)
      have hfd_le : ‖fderiv ℝ (fun z ↦ g (Function.update x i z)) y‖ ≤ B := by
        have heq : fderiv ℝ (fun z ↦ g (Function.update x i z)) y =
            fderiv ℝ (fun z ↦ g (Function.update (Function.update x i y) i z))
              (Function.update x i y i) := by
          simp_rw [Function.update_idem, Function.update_self]
        rw [heq]; exact hgi_bdd _
      exact mul_le_mul hinv hfd_le (norm_nonneg _) (by positivity)
    have hlsi := (hLSI x).apply_of_contDiff_one_of_bdd hu_c1 hu_bdd hdu_bdd
    rw [show (fun y ↦ u y ^ 2) = fun y ↦ g (Function.update x i y) from
      funext fun y ↦ Real.sq_sqrt (ha.trans_le (hga _)).le] at hlsi
    refine hlsi.trans_eq ?_
    rw [condExpectSite_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have heq_fd : fderiv ℝ (fun z ↦ g (Function.update x i z)) y =
        fderiv ℝ (fun z ↦ g (Function.update (Function.update x i y) i z))
          (Function.update x i y i) := by
      simp_rw [Function.update_idem, Function.update_self]
    dsimp only [u, F]
    rw [hdu_eq y, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      mul_pow, show u y = Real.sqrt (g (Function.update x i y)) from rfl,
      Real.sq_sqrt (ha.trans_le (hga _)).le, heq_fd]
    ring
  have hPF_eq : ∫ x, condExpectSite ν β H i F x ∂μN = ∫ x, F x ∂μN :=
    integral_condExpectSite ν β hH hH_int hcond_int i hF_cont.measurable
      (M := (2 * lam)⁻¹ * (B ^ 2 / a)) fun x ↦ by
        simpa [Real.norm_eq_abs] using hF_bdd x
  have hent_int :
      Integrable (fun x ↦ (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y)))
        μN := by
    have heq : (fun x ↦ (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y))) =
        fun x ↦ condExpectSite ν β H i (fun z ↦ g z * Real.log (g z)) x -
          Pg x * Real.log (Pg x) := by
      ext x; dsimp only [Pg]; rw [Measure.entropy_def, condExpectSite_def, condExpectSite_def]
    rw [heq]; exact hPg_glog_int.sub hPglog_int
  calc μN.entropy g - μN.entropy Pg
      = ∫ x, (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y)) ∂μN :=
        hent_diff
    _ ≤ ∫ x, condExpectSite ν β H i F x ∂μN := integral_mono hent_int hPF_int hslice
    _ = ∫ x, F x ∂μN := hPF_eq
    _ = (2 * lam)⁻¹ *
          ∫ x, ‖fderiv ℝ (fun z ↦ g (Function.update x i z)) (x i)‖ ^ 2 / g x ∂μN := by
        simp only [F]; exact integral_const_mul _ _

end DisintegrationAndChainRule

end ConditionalGibbs

/-! ### Part 2: Cross-Hessian bounds and `C¹` regularity of `condExpectSite` -/

section CrossHessianAndRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cross-coordinate Lipschitz bound for partial derivatives of `H` under uniform cross-Hessian
bounds `‖D^2 H(x)(e_i u, e_j v)‖ ≤ κ i j ‖u‖ ‖v‖` (`i ≠ j`). -/
theorem abs_fderiv_update_sub_le_of_crossHessian {N : ℕ} {H : (Fin N → E) → ℝ}
    (hH : ContDiff ℝ 2 H) {κ : Fin N → Fin N → ℝ} (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    {i j : Fin N} (hij : i ≠ j) (x : Fin N → E) (y₁ y₂ v : E) :
    |fderiv ℝ H (Function.update x i y₁) (Pi.single j v) -
        fderiv ℝ H (Function.update x i y₂) (Pi.single j v)| ≤
      κ i j * ‖v‖ * ‖y₁ - y₂‖ := by
  let φ : E → ℝ := fun y ↦ fderiv ℝ H (Function.update x i y) (Pi.single j v)
  have hH_c1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  let ev : ((Fin N → E) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single j v)
  have hφ_fd (y : E) : HasFDerivAt φ
      (ev.comp ((fderiv ℝ (fderiv ℝ H) (Function.update x i y)).comp (singleCLM i))) y := by
    have hcomp : HasFDerivAt (fun z ↦ ev (fderiv ℝ H (Function.update x i z)))
        (ev.comp ((fderiv ℝ (fderiv ℝ H) (Function.update x i y)).comp (singleCLM i))) y :=
      ev.hasFDerivAt.comp y
        ((hH_c1.differentiable one_ne_zero _).hasFDerivAt.comp y (hasFDerivAt_update_self x i y))
    exact hcomp
  have hφ_bound (y : E) : ‖fderiv ℝ φ y‖ ≤ κ i j * ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (hκ_nn i j) (norm_nonneg v)) fun u ↦ ?_
    rw [(hφ_fd y).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [ev, ContinuousLinearMap.apply_apply, singleCLM_apply]
    exact (hcross (Function.update x i y) i j hij u v).trans_eq (by ring)
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hφ_fd y).differentiableAt)
    (fun y _ ↦ hφ_bound y) (mem_univ y₂) (mem_univ y₁)

private lemma abs_fderiv_H_update_sub_le {N : ℕ} {H : (Fin N → E) → ℝ}
    (hH : ContDiff ℝ 2 H) {κ : Fin N → Fin N → ℝ} (hκ_sym : ∀ i j, κ i j = κ j i)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    (i : Fin N) (x₁ x₂ : Fin N → E) (y u : E) :
    |fderiv ℝ H (Function.update x₁ i y) (Pi.single i u) -
        fderiv ℝ H (Function.update x₂ i y) (Pi.single i u)| ≤
      (∑ j ∈ Finset.univ.erase i, κ i j * ‖x₁ j - x₂ j‖) * ‖u‖ := by
  let a := Function.update x₂ i y
  let b := Function.update x₁ i y
  have hba_eq : b - a = ∑ j ∈ Finset.univ.erase i, Pi.single j (x₁ j - x₂ j) := by
    ext k; simp only [Finset.sum_apply, Pi.sub_apply]
    by_cases hk : k = i
    · subst hk; simp [a, b]
    · rw [Finset.sum_eq_single k]
      · simp [a, b, hk]
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hni; exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hni
  let γ : ℝ → Fin N → E := fun t ↦ a + t • (b - a)
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ H (γ t) (Pi.single i u)
  have hH_c1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have hγ_d (t : ℝ) : HasDerivAt γ (b - a) t := by
    have hd := ((hasDerivAt_id t).smul_const (b - a)).const_add a
    convert hd using 1
    · ext s k; simp [γ]
    · simp
  let ev : ((Fin N → E) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i u)
  have hψ_d (t : ℝ) :
      HasDerivAt ψ (fderiv ℝ (fderiv ℝ H) (γ t) (b - a) (Pi.single i u)) t :=
    ev.hasFDerivAt.comp_hasDerivAt t
      ((hH_c1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t))
  have hbound (t : ℝ) :
      ‖fderiv ℝ (fderiv ℝ H) (γ t) (b - a) (Pi.single i u)‖ ≤
        (∑ j ∈ Finset.univ.erase i, κ i j * ‖x₁ j - x₂ j‖) * ‖u‖ := by
    rw [hba_eq, _root_.map_sum, sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [hκ_sym i j]; exact hcross (γ t) j i (Finset.ne_of_mem_erase hj) (x₁ j - x₂ j) u
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hψ_d t).differentiableAt)
    (fun t _ ↦ by simpa only [(hψ_d t).deriv] using hbound t)
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [ψ, γ, a, b, Real.norm_eq_abs, sub_zero] using hmvt

private lemma abs_H_update_sub_le {N : ℕ} {H : (Fin N → E) → ℝ} (hH : ContDiff ℝ 2 H)
    {κ : Fin N → Fin N → ℝ}
    (hκ_nn : ∀ i j, 0 ≤ κ i j) (hκ_sym : ∀ i j, κ i j = κ j i)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    (i : Fin N) (x₁ x₂ : Fin N → E) (y : E) :
    |H (Function.update x₁ i y) - H (Function.update x₂ i y)| ≤
      |H (Function.update x₁ i 0) - H (Function.update x₂ i 0)| +
        (∑ j ∈ Finset.univ.erase i, κ i j * ‖x₁ j - x₂ j‖) * ‖y‖ := by
  let η : E → ℝ := fun z ↦ H (Function.update x₁ i z) - H (Function.update x₂ i z)
  have hη_diff : Differentiable ℝ η := fun z ↦
    ((hH.differentiable (by norm_num) _).hasFDerivAt.comp z
      (hasFDerivAt_update_self x₁ i z)).differentiableAt.sub
      ((hH.differentiable (by norm_num) _).hasFDerivAt.comp z
        (hasFDerivAt_update_self x₂ i z)).differentiableAt
  have hη_bound (z : E) :
      ‖fderiv ℝ η z‖ ≤ ∑ j ∈ Finset.univ.erase i, κ i j * ‖x₁ j - x₂ j‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hκ_nn i j) (norm_nonneg _)) fun u ↦ ?_
    have hd1 : HasFDerivAt (fun w ↦ H (Function.update x₁ i w))
        ((fderiv ℝ H (Function.update x₁ i z)).comp (singleCLM i)) z :=
      (hH.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_update_self x₁ i z)
    have hd2 : HasFDerivAt (fun w ↦ H (Function.update x₂ i w))
        ((fderiv ℝ H (Function.update x₂ i z)).comp (singleCLM i)) z :=
      (hH.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_update_self x₂ i z)
    have hfd : fderiv ℝ η z =
        (fderiv ℝ H (Function.update x₁ i z)).comp (singleCLM i) -
          (fderiv ℝ H (Function.update x₂ i z)).comp (singleCLM i) := (hd1.sub hd2).fderiv
    rw [hfd, _root_.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, singleCLM_apply]
    exact abs_fderiv_H_update_sub_le hH hκ_sym hcross i x₁ x₂ z u
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hη_diff z) (fun z _ ↦ hη_bound z) (mem_univ (0 : E)) (mem_univ y)
  simp only [Real.norm_eq_abs, sub_zero] at hmvt
  linarith [abs_sub_abs_le_abs_sub (η y) (η 0)]

private lemma norm_fderiv_H_update_le [FiniteDimensional ℝ E] {N : ℕ}
    {H : (Fin N → E) → ℝ} (hH : ContDiff ℝ 2 H) {κ : Fin N → Fin N → ℝ}
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    (i : Fin N) (x₀ : Fin N → E) :
    ∃ C_H L_H : ℝ, 0 ≤ C_H ∧ 0 ≤ L_H ∧
      ∀ x ∈ Metric.closedBall x₀ 1, ∀ (y : E) (v : Fin N → E),
        |fderiv ℝ H (Function.update x i y) (Function.update v i 0)| ≤
          (C_H + L_H * ‖y‖) * ‖v‖ := by
  have hupd_cont : Continuous (fun x : Fin N → E ↦ fderiv ℝ H (Function.update x i 0)) := by
    have hcont : Continuous (fun x : Fin N → E ↦ Function.update x i 0) :=
      continuous_pi fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne hk]; exact continuous_apply k
    exact (hH.continuous_fderiv (by norm_num)).comp hcont
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn hupd_cont.continuousOn
  let C_H : ℝ := (N : ℝ) * max M₀ 0
  let L_H : ℝ := ∑ j ∈ Finset.univ.erase i, κ i j
  refine ⟨C_H, L_H, by positivity,
    Finset.sum_nonneg fun j _ ↦ hκ_nn i j, fun x hx y v ↦ ?_⟩
  have hv_eq : Function.update v i 0 = ∑ j ∈ Finset.univ.erase i, Pi.single j (v j) := by
    ext k; simp only [Finset.sum_apply]
    by_cases hk : k = i
    · subst hk; simp
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hni; exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hni
  rw [hv_eq, _root_.map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.univ.erase i, |fderiv ℝ H (Function.update x i y) (Pi.single j (v j))|
      ≤ ∑ j ∈ Finset.univ.erase i,
          (|fderiv ℝ H (Function.update x i 0) (Pi.single j (v j))| +
            κ i j * ‖v j‖ * ‖y‖) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hlip := abs_fderiv_update_sub_le_of_crossHessian hH hκ_nn hcross
          (Finset.ne_of_mem_erase hj).symm x y 0 (v j)
        rw [sub_zero] at hlip
        linarith [abs_sub_abs_le_abs_sub (fderiv ℝ H (Function.update x i y) (Pi.single j (v j)))
          (fderiv ℝ H (Function.update x i 0) (Pi.single j (v j)))]
    _ ≤ ∑ j ∈ Finset.univ.erase i, (max M₀ 0 * ‖v‖ + κ i j * ‖v‖ * ‖y‖) := by
        refine Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_
        · calc |fderiv ℝ H (Function.update x i 0) (Pi.single j (v j))|
              ≤ ‖fderiv ℝ H (Function.update x i 0)‖ *
                  ‖(Pi.single j (v j) : Fin N → E)‖ :=
                (fderiv ℝ H (Function.update x i 0)).le_opNorm _
            _ ≤ max M₀ 0 * ‖v‖ := by
                simp only [Pi.norm_single]
                exact mul_le_mul ((hM₀ x hx).trans (le_max_left _ _)) (norm_le_pi_norm v j)
                  (norm_nonneg _) (le_max_right _ _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (hκ_nn i j)) (norm_nonneg _)
    _ ≤ (C_H + L_H * ‖y‖) * ‖v‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
          ← Finset.sum_mul]
        have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Finset.card_fin N)
        have h1 :
            ((Finset.univ.erase i).card : ℝ) * (max M₀ 0 * ‖v‖) ≤ C_H * ‖v‖ := by
          dsimp [C_H]; rw [← mul_assoc]; gcongr
        have h2 : (∑ j ∈ Finset.univ.erase i, κ i j) * ‖v‖ * ‖y‖ =
            (L_H * ‖y‖) * ‖v‖ := by
          dsimp [L_H]; ring
        linarith

/-- **`C¹` regularity of `condExpectSite`**: under `ContDiff ℝ 2 H`, uniform cross-Hessian
bounds, uniform conditional LSI, and `ContDiff ℝ 1 g` with bounded `g` and `fderiv ℝ g`,
`condExpectSite ν β H i g` is `ContDiff ℝ 1` with explicit derivative formula given by the
conditional gradient plus `-β` times the conditional covariance with `D H`. -/
theorem condExpectSite_contDiff_one [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (ν : Fin N → Measure E) [∀ i, NeZero (ν i)]
    (β : ℝ) {H : (Fin N → E) → ℝ} (hH : ContDiff ℝ 2 H)
    (hcond_int : ∀ (i : Fin N) (x : Fin N → E),
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i))
    {κ : Fin N → Fin N → ℝ}
    (hκ_nn : ∀ i j, 0 ≤ κ i j) (hκ_sym : ∀ i j, κ i j = κ j i)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    {i : Fin N} {lam : ℝ} (hlam : 0 < lam)
    (hLSI : ∀ x : Fin N → E, (condGibbs ν β H i x).LogSobolevInequality lam⁻¹)
    {g : (Fin N → E) → ℝ} (hg : ContDiff ℝ 1 g) {M_g B_g : ℝ}
    (hg_bdd : ∀ x, |g x| ≤ M_g) (hdg_bdd : ∀ x, ‖fderiv ℝ g x‖ ≤ B_g) :
    ContDiff ℝ 1 (condExpectSite ν β H i g) ∧
      ∀ (x v : Fin N → E),
        fderiv ℝ (condExpectSite ν β H i g) x v =
          (∫ y, fderiv ℝ g (Function.update x i y) (Function.update v i 0)
            ∂condGibbs ν β H i x) -
          β * (∫ y, g (Function.update x i y) *
                fderiv ℝ H (Function.update x i y) (Function.update v i 0)
                ∂condGibbs ν β H i x -
              condExpectSite ν β H i g x *
                ∫ y, fderiv ℝ H (Function.update x i y) (Function.update v i 0)
                ∂condGibbs ν β H i x) := by
  have hM_nn : 0 ≤ M_g := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hB_nn : 0 ≤ B_g := (norm_nonneg _).trans (hdg_bdd 0)
  let Z : (Fin N → E) → ℝ :=
    fun x ↦ ∫ y, Real.exp (-β * H (Function.update x i y)) ∂ν i
  let Ng : (Fin N → E) → ℝ :=
    fun x ↦ ∫ y, g (Function.update x i y) * Real.exp (-β * H (Function.update x i y)) ∂ν i
  have hZ_pos (x : Fin N → E) : 0 < Z x := integral_exp_pos (hcond_int i x)
  have hPg_eq : condExpectSite ν β H i g = fun x ↦ Ng x / Z x := by
    ext x
    rw [condExpectSite_def, condGibbs_def, integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _)]
    rw [integral_div]
  let upd0 : (Fin N → E) →L[ℝ] (Fin N → E) :=
    ContinuousLinearMap.pi fun k ↦ if hk : k = i then 0 else ContinuousLinearMap.proj k
  have hupd0_apply (v : Fin N → E) : upd0 v = Function.update v i 0 := by
    ext k; by_cases hk : k = i <;> simp [upd0, hk]
  have hupd_eq (x : Fin N → E) (y : E) : Function.update x i y = upd0 x + Pi.single i y := by
    ext k; by_cases hk : k = i <;> simp [upd0, hk]
  have hupd_diff (y : E) (x : Fin N → E) :
      HasFDerivAt (fun z ↦ Function.update z i y) upd0 x := by
    simp_rw [hupd_eq]; exact upd0.hasFDerivAt.add_const (Pi.single i y)
  let Z' : (Fin N → E) → E → (Fin N → E) →L[ℝ] ℝ := fun x y ↦
    ((-β * Real.exp (-β * H (Function.update x i y))) •
      (fderiv ℝ H (Function.update x i y))).comp upd0
  let Ng' : (Fin N → E) → E → (Fin N → E) →L[ℝ] ℝ := fun x y ↦
    ((Real.exp (-β * H (Function.update x i y))) •
      ((fderiv ℝ g (Function.update x i y)).comp upd0) +
     (g (Function.update x i y) * (-β * Real.exp (-β * H (Function.update x i y)))) •
      ((fderiv ℝ H (Function.update x i y)).comp upd0))
  have hZ_der (x₀ : Fin N → E) :
      HasFDerivAt Z (∫ y, Z' x₀ y ∂ν i) x₀ ∧
        ContinuousAt (fun x ↦ ∫ y, Z' x y ∂ν i) x₀ ∧
        HasFDerivAt Ng (∫ y, Ng' x₀ y ∂ν i) x₀ ∧
        ContinuousAt (fun x ↦ ∫ y, Ng' x y ∂ν i) x₀ ∧
        Integrable (fun y ↦ Z' x₀ y) (ν i) ∧
        Integrable (fun y ↦ Ng' x₀ y) (ν i) := by
    obtain ⟨C_H, L_H, hCH, hLH, hDH⟩ := norm_fderiv_H_update_le hH hκ_nn hcross i x₀
    have hH0_cont : Continuous (fun x : Fin N → E ↦ H (Function.update x i 0)) :=
      hH.continuous.comp (by
        have heq : (fun x : Fin N → E ↦ Function.update x i 0) = fun x ↦ upd0 x := by
          ext x k; simp [hupd0_apply]
        rw [heq]; exact upd0.continuous)
    obtain ⟨M_H0, hM_H0⟩ :=
      (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn hH0_cont.continuousOn
    let C₁ : ℝ := |β| * (M_H0 + |H (Function.update x₀ i 0)|)
    let L₁ : ℝ := |β| * ∑ j ∈ Finset.univ.erase i, κ i j
    have hexp_bound {x : Fin N → E} (hx : x ∈ Metric.closedBall x₀ 1) (y : E) :
        Real.exp (-β * H (Function.update x i y)) ≤
          Real.exp C₁ * Real.exp (L₁ * ‖y‖) *
            Real.exp (-β * H (Function.update x₀ i y)) := by
      have hdiff := abs_H_update_sub_le hH hκ_nn hκ_sym hcross i x x₀ y
      have hdist (j : Fin N) : ‖x j - x₀ j‖ ≤ 1 :=
        (norm_le_pi_norm (x - x₀) j).trans
          (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx)
      have hH0_bd : |H (Function.update x i 0) - H (Function.update x₀ i 0)| ≤
          M_H0 + |H (Function.update x₀ i 0)| :=
        (abs_sub _ _).trans (add_le_add (hM_H0 x hx) le_rfl)
      have hsum_bd : ∑ j ∈ Finset.univ.erase i, κ i j * ‖x j - x₀ j‖ ≤
          ∑ j ∈ Finset.univ.erase i, κ i j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hκ_nn i j) (hdist j)
      have hexp_le : -β * H (Function.update x i y) ≤
          -β * H (Function.update x₀ i y) + (C₁ + L₁ * ‖y‖) := by
        have habs : |-β * H (Function.update x i y) - (-β * H (Function.update x₀ i y))| ≤
            C₁ + L₁ * ‖y‖ := by
          rw [← mul_sub, abs_mul, abs_neg]
          calc |β| * |H (Function.update x i y) - H (Function.update x₀ i y)|
              ≤ |β| * (|H (Function.update x i 0) - H (Function.update x₀ i 0)| +
                  (∑ j ∈ Finset.univ.erase i, κ i j * ‖x j - x₀ j‖) * ‖y‖) :=
                mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
            _ ≤ |β| * (M_H0 + |H (Function.update x₀ i 0)| +
                  (∑ j ∈ Finset.univ.erase i, κ i j) * ‖y‖) := by gcongr
            _ = C₁ + L₁ * ‖y‖ := by dsimp [C₁, L₁]; ring
        linarith [(le_abs_self _).trans habs]
      calc Real.exp (-β * H (Function.update x i y))
          ≤ Real.exp (-β * H (Function.update x₀ i y) + (C₁ + L₁ * ‖y‖)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = Real.exp C₁ * Real.exp (L₁ * ‖y‖) *
              Real.exp (-β * H (Function.update x₀ i y)) := by
            rw [Real.exp_add, Real.exp_add]; ring
    let lam' : ℝ≥0 := ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩
    have hLSI' : (condGibbs ν β H i x₀).LogSobolevInequality lam' := hLSI x₀
    have : IsProbabilityMeasure (condGibbs ν β H i x₀) :=
      isProbabilityMeasure_condGibbs ν β H i x₀ (hcond_int i x₀)
    have hLip_norm : LipschitzWith 1 (fun y : E ↦ ‖y‖) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le a b
    have herbst := hLSI'.integrable_exp_mul_of_lipschitzWith hLip_norm (L₁ + 1)
    have herbst_ν : Integrable (fun y ↦
        Real.exp ((L₁ + 1) * ‖y‖) *
          Real.exp (-β * H (Function.update x₀ i y))) (ν i) := by
      have hZ₀_pos := integral_exp_pos (hcond_int i x₀)
      rw [condGibbs_def] at herbst
      have hwd : Integrable (fun y ↦
          Real.exp ((L₁ + 1) * ‖y‖) *
            (Real.exp (-β * H (Function.update x₀ i y)) / Z x₀)) (ν i) := by
        have h1 : Integrable (fun y ↦
            (ENNReal.ofReal (Real.exp (-β * H (Function.update x₀ i y)) / Z x₀)).toReal •
              Real.exp ((L₁ + 1) * ‖y‖)) (ν i) :=
          (integrable_withDensity_iff_integrable_smul₀'
            (((hH.continuous.comp (continuous_update_self x₀ i)).measurable.const_mul
              (-β)).exp.div_const _).ennreal_ofReal.aemeasurable
            (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp herbst
        refine h1.congr (.of_forall fun y ↦ ?_)
        dsimp only [Z]
        rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ₀_pos.le),
          smul_eq_mul, mul_comm]
      refine (hwd.mul_const (Z x₀)).congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_assoc, div_mul_cancel₀ _ hZ₀_pos.ne']
    let bound : E → ℝ := fun y ↦
      ((|β| + 1) * (C_H + L_H + 1) * (M_g + 1) + B_g) * Real.exp C₁ *
        (Real.exp ((L₁ + 1) * ‖y‖) * Real.exp (-β * H (Function.update x₀ i y)))
    have hbound_int : Integrable bound (ν i) := herbst_ν.const_mul _
    have hZ'_cont (x : Fin N → E) : Continuous (fun y ↦ Z' x y) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        ((hH.continuous.comp (continuous_update_self x i)).const_mul (-β)))).smul
        ((hH.continuous_fderiv (by norm_num)).comp (continuous_update_self x i))).clm_comp
        continuous_const
    have hNg'_cont (x : Fin N → E) : Continuous (fun y ↦ Ng' x y) :=
      ((Real.continuous_exp.comp
        ((hH.continuous.comp (continuous_update_self x i)).const_mul (-β))).smul
        (((hg.continuous_fderiv one_ne_zero).comp (continuous_update_self x i)).clm_comp
          continuous_const)).add
        (((hg.continuous.comp (continuous_update_self x i)).mul (continuous_const.mul
          (Real.continuous_exp.comp
            ((hH.continuous.comp (continuous_update_self x i)).const_mul (-β))))).smul
          (((hH.continuous_fderiv (by norm_num)).comp (continuous_update_self x i)).clm_comp
            continuous_const))
    have hZ'_le (x : Fin N → E) (hx : x ∈ Metric.ball x₀ 1) (y : E) :
        ‖Z' x y‖ ≤ bound y := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have h1 :
          |fderiv ℝ H (Function.update x i y) (upd0 v)| ≤ (C_H + L_H * ‖y‖) * ‖v‖ := by
        rw [hupd0_apply]; exact hDH x (Metric.ball_subset_closedBall hx) y v
      have h2 : C_H + L_H * ‖y‖ ≤ (C_H + L_H + 1) * Real.exp ‖y‖ := by
        have := Real.one_le_exp (norm_nonneg y); have := Real.add_one_le_exp ‖y‖
        nlinarith [hCH, hLH]
      have he3 := hexp_bound (Metric.ball_subset_closedBall hx) y
      have hZ'v : Z' x y v = (-β * Real.exp (-β * H (Function.update x i y))) *
          fderiv ℝ H (Function.update x i y) (upd0 v) := by simp [Z']
      rw [Real.norm_eq_abs, hZ'v, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      calc |β| * Real.exp (-β * H (Function.update x i y)) *
            |fderiv ℝ H (Function.update x i y) (upd0 v)|
          ≤ |β| * (Real.exp C₁ * Real.exp (L₁ * ‖y‖) *
              Real.exp (-β * H (Function.update x₀ i y))) *
              ((C_H + L_H + 1) * Real.exp ‖y‖ * ‖v‖) := by
            gcongr; exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        _ = |β| * (C_H + L_H + 1) * Real.exp C₁ *
              ((Real.exp (L₁ * ‖y‖) * Real.exp ‖y‖) *
                Real.exp (-β * H (Function.update x₀ i y))) * ‖v‖ := by
            ring
        _ ≤ bound y * ‖v‖ := by
            rw [← Real.exp_add, show L₁ * ‖y‖ + ‖y‖ = (L₁ + 1) * ‖y‖ by ring]
            dsimp [bound]
            have hcoeff :
                |β| * (C_H + L_H + 1) ≤ (|β| + 1) * (C_H + L_H + 1) * (M_g + 1) + B_g := by
              calc |β| * (C_H + L_H + 1)
                  ≤ (|β| + 1) * (C_H + L_H + 1) * 1 := by nlinarith [hCH, hLH]
                _ ≤ (|β| + 1) * (C_H + L_H + 1) * (M_g + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith [hM_nn])
                      (mul_nonneg (by positivity) (by linarith [hCH, hLH]))
                _ ≤ _ := le_add_of_nonneg_right hB_nn
            gcongr
    have hNg'_le (x : Fin N → E) (hx : x ∈ Metric.ball x₀ 1) (y : E) :
        ‖Ng' x y‖ ≤ bound y := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hupd_norm : ‖upd0 v‖ ≤ ‖v‖ := by
        rw [hupd0_apply]
        exact pi_norm_le_iff_of_nonneg (norm_nonneg v) |>.mpr fun k ↦ by
          by_cases hk : k = i <;> simp [hk, norm_le_pi_norm v k]
      have h1 :
          |fderiv ℝ H (Function.update x i y) (upd0 v)| ≤ (C_H + L_H * ‖y‖) * ‖v‖ := by
        rw [hupd0_apply]; exact hDH x (Metric.ball_subset_closedBall hx) y v
      have h2 : C_H + L_H * ‖y‖ ≤ (C_H + L_H + 1) * Real.exp ‖y‖ := by
        have := Real.one_le_exp (norm_nonneg y); have := Real.add_one_le_exp ‖y‖
        nlinarith [hCH, hLH]
      have hg_d_le : |fderiv ℝ g (Function.update x i y) (upd0 v)| ≤ B_g * ‖v‖ :=
        (fderiv ℝ g _).le_opNorm (upd0 v) |>.trans
          (mul_le_mul (hdg_bdd _) hupd_norm (norm_nonneg _) hB_nn)
      have he3 := hexp_bound (Metric.ball_subset_closedBall hx) y
      have hNg'v : Ng' x y v =
          Real.exp (-β * H (Function.update x i y)) *
            fderiv ℝ g (Function.update x i y) (upd0 v) +
          g (Function.update x i y) * (-β * Real.exp (-β * H (Function.update x i y))) *
            fderiv ℝ H (Function.update x i y) (upd0 v) := by simp [Ng']
      rw [Real.norm_eq_abs, hNg'v]
      have hexp_prod :
          Real.exp (L₁ * ‖y‖) * Real.exp ‖y‖ = Real.exp ((L₁ + 1) * ‖y‖) := by
        rw [← Real.exp_add, show L₁ * ‖y‖ + ‖y‖ = (L₁ + 1) * ‖y‖ by ring]
      have hterm1 : |Real.exp (-β * H (Function.update x i y)) *
            fderiv ℝ g (Function.update x i y) (upd0 v)| ≤
          B_g * Real.exp C₁ *
            (Real.exp ((L₁ + 1) * ‖y‖) * Real.exp (-β * H (Function.update x₀ i y))) *
            ‖v‖ := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-β * H (Function.update x i y)) *
              |fderiv ℝ g (Function.update x i y) (upd0 v)|
            ≤ (Real.exp C₁ * Real.exp (L₁ * ‖y‖) *
                Real.exp (-β * H (Function.update x₀ i y))) * (B_g * ‖v‖) := by gcongr
          _ ≤ (Real.exp C₁ * (Real.exp (L₁ * ‖y‖) * Real.exp ‖y‖) *
                Real.exp (-β * H (Function.update x₀ i y))) * (B_g * ‖v‖) := by
              gcongr
              exact le_mul_of_one_le_right (Real.exp_pos _).le
                (Real.one_le_exp (norm_nonneg y))
          _ = B_g * Real.exp C₁ *
                (Real.exp ((L₁ + 1) * ‖y‖) * Real.exp (-β * H (Function.update x₀ i y))) *
                ‖v‖ := by
              rw [hexp_prod]; ring
      have hterm2 :
          |g (Function.update x i y) * (-β * Real.exp (-β * H (Function.update x i y))) *
            fderiv ℝ H (Function.update x i y) (upd0 v)| ≤
          (|β| + 1) * (C_H + L_H + 1) * (M_g + 1) * Real.exp C₁ *
            (Real.exp ((L₁ + 1) * ‖y‖) * Real.exp (-β * H (Function.update x₀ i y))) *
            ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        calc |g (Function.update x i y)| * (|β| * Real.exp (-β * H (Function.update x i y))) *
              |fderiv ℝ H (Function.update x i y) (upd0 v)|
            ≤ M_g * (|β| * (Real.exp C₁ * Real.exp (L₁ * ‖y‖) *
                Real.exp (-β * H (Function.update x₀ i y)))) *
                ((C_H + L_H + 1) * Real.exp ‖y‖ * ‖v‖) := by
              gcongr
              · exact hg_bdd _
              · exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          _ = M_g * |β| * (C_H + L_H + 1) * Real.exp C₁ *
                ((Real.exp (L₁ * ‖y‖) * Real.exp ‖y‖) *
                  Real.exp (-β * H (Function.update x₀ i y))) * ‖v‖ := by ring
          _ = (|β| * (C_H + L_H + 1) * M_g) * Real.exp C₁ *
                (Real.exp ((L₁ + 1) * ‖y‖) * Real.exp (-β * H (Function.update x₀ i y))) *
                ‖v‖ := by
              rw [hexp_prod]; ring
          _ ≤ (|β| + 1) * (C_H + L_H + 1) * (M_g + 1) * Real.exp C₁ *
                (Real.exp ((L₁ + 1) * ‖y‖) * Real.exp (-β * H (Function.update x₀ i y))) *
                ‖v‖ := by
              have hcoeff :
                  |β| * (C_H + L_H + 1) * M_g ≤ (|β| + 1) * (C_H + L_H + 1) * (M_g + 1) := by
                nlinarith [abs_nonneg β, hCH, hLH, hM_nn]
              gcongr
      refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
      dsimp [bound]; ring
    have hZ_diff (x : Fin N → E) (y : E) :
        HasFDerivAt (fun z ↦ Real.exp (-β * H (Function.update z i y))) (Z' x y) x := by
      have hH_d : HasFDerivAt (fun z ↦ -β * H (Function.update z i y))
          ((-β) • ((fderiv ℝ H (Function.update x i y)).comp upd0)) x :=
        ((hH.differentiable (by norm_num) _).hasFDerivAt.comp x (hupd_diff y x)).const_mul (-β)
      refine (hH_d.exp).congr_fderiv ?_
      ext v; simp [Z', smul_smul, mul_comm]
    have hNg_diff (x : Fin N → E) (y : E) :
        HasFDerivAt
          (fun z ↦ g (Function.update z i y) * Real.exp (-β * H (Function.update z i y)))
          (Ng' x y) x := by
      have hg_d : HasFDerivAt (fun z ↦ g (Function.update z i y))
          ((fderiv ℝ g (Function.update x i y)).comp upd0) x :=
        (hg.differentiable one_ne_zero _).hasFDerivAt.comp x (hupd_diff y x)
      refine (hg_d.mul (hZ_diff x y)).congr_fderiv ?_
      ext v; simp [Ng', Z', add_comm, mul_assoc]
    have hZ_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y ↦ Real.exp (-β * H (Function.update x i y)))
      (F' := Z') (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x _ ↦
        (hcond_int i x).aestronglyMeasurable)
      (hcond_int i x₀)
      (hZ'_cont x₀).aestronglyMeasurable
      (.of_forall fun y x hx ↦ hZ'_le x hx y)
      hbound_int (.of_forall fun y x _ ↦ hZ_diff x y)
    have hNg_int (x : Fin N → E) :
        Integrable
          (fun y ↦ g (Function.update x i y) * Real.exp (-β * H (Function.update x i y)))
          (ν i) :=
      ((hcond_int i x).const_mul M_g).mono'
        ((hg.continuous.comp (continuous_update_self x i)).aestronglyMeasurable.mul
          (hcond_int i x).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hg_bdd _) (Real.exp_pos _).le)
    have hNg_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y ↦ g (Function.update x i y) * Real.exp (-β * H (Function.update x i y)))
      (F' := Ng') (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x _ ↦
        (hNg_int x).aestronglyMeasurable)
      (hNg_int x₀)
      (hNg'_cont x₀).aestronglyMeasurable
      (.of_forall fun y x hx ↦ hNg'_le x hx y)
      hbound_int (.of_forall fun y x _ ↦ hNg_diff x y)
    have hZ'_contAt : ContinuousAt (fun x ↦ ∫ y, Z' x y ∂ν i) x₀ := by
      refine tendsto_integral_filter_of_dominated_convergence bound
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x _ ↦
          (hZ'_cont x).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx ↦
          .of_forall fun y ↦ hZ'_le x hx y)
        hbound_int (.of_forall fun y ↦ ?_)
      have hupd_x : Continuous (fun z : Fin N → E ↦ Function.update z i y) := by
        simp_rw [hupd_eq]; exact upd0.continuous.add continuous_const
      exact (((continuous_const.mul (Real.continuous_exp.comp
        ((hH.continuous.comp hupd_x).const_mul (-β)))).smul
        ((hH.continuous_fderiv (by norm_num)).comp hupd_x)).clm_comp
        continuous_const).continuousAt.tendsto
    have hNg'_contAt : ContinuousAt (fun x ↦ ∫ y, Ng' x y ∂ν i) x₀ := by
      refine tendsto_integral_filter_of_dominated_convergence bound
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x _ ↦
          (hNg'_cont x).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx ↦
          .of_forall fun y ↦ hNg'_le x hx y)
        hbound_int (.of_forall fun y ↦ ?_)
      have hupd_x : Continuous (fun z : Fin N → E ↦ Function.update z i y) := by
        simp_rw [hupd_eq]; exact upd0.continuous.add continuous_const
      have hc1 : Continuous (fun z ↦ Real.exp (-β * H (Function.update z i y))) :=
        Real.continuous_exp.comp ((hH.continuous.comp hupd_x).const_mul (-β))
      have hc2 : Continuous (fun z ↦ (fderiv ℝ g (Function.update z i y)).comp upd0) :=
        ((hg.continuous_fderiv one_ne_zero).comp hupd_x).clm_comp continuous_const
      have hc3 : Continuous (fun z ↦ g (Function.update z i y) *
          (-β * Real.exp (-β * H (Function.update z i y)))) :=
        (hg.continuous.comp hupd_x).mul (continuous_const.mul hc1)
      have hc4 : Continuous (fun z ↦ (fderiv ℝ H (Function.update z i y)).comp upd0) :=
        ((hH.continuous_fderiv (by norm_num)).comp hupd_x).clm_comp continuous_const
      exact ((hc1.smul hc2).add (hc3.smul hc4)).continuousAt.tendsto
    exact ⟨hZ_fderiv, hZ'_contAt, hNg_fderiv, hNg'_contAt,
      hbound_int.mono' (hZ'_cont x₀).aestronglyMeasurable
        (.of_forall fun y ↦ hZ'_le x₀ (Metric.mem_ball_self one_pos) y),
      hbound_int.mono' (hNg'_cont x₀).aestronglyMeasurable
        (.of_forall fun y ↦ hNg'_le x₀ (Metric.mem_ball_self one_pos) y)⟩
  have hZ_c1 : ContDiff ℝ 1 Z := contDiff_one_iff_fderiv.mpr
    ⟨fun x ↦ (hZ_der x).1.differentiableAt,
     continuous_iff_continuousAt.mpr fun x ↦ by
       have heq : fderiv ℝ Z = fun z ↦ ∫ y, Z' z y ∂ν i :=
         funext fun z ↦ (hZ_der z).1.fderiv
       rw [heq]; exact (hZ_der x).2.1⟩
  have hNg_c1 : ContDiff ℝ 1 Ng := contDiff_one_iff_fderiv.mpr
    ⟨fun x ↦ (hZ_der x).2.2.1.differentiableAt,
     continuous_iff_continuousAt.mpr fun x ↦ by
       have heq : fderiv ℝ Ng = fun z ↦ ∫ y, Ng' z y ∂ν i :=
         funext fun z ↦ (hZ_der z).2.2.1.fderiv
       rw [heq]; exact (hZ_der x).2.2.2.1⟩
  refine ⟨?_, ?_⟩
  · rw [hPg_eq]; exact hNg_c1.div hZ_c1 fun x ↦ (hZ_pos x).ne'
  · intro x v
    have hZ_d : HasFDerivAt Z (∫ y, Z' x y ∂ν i) x := (hZ_der x).1
    have hNg_d : HasFDerivAt Ng (∫ y, Ng' x y ∂ν i) x := (hZ_der x).2.2.1
    have hprod_d : HasFDerivAt (fun z ↦ Ng z * (Z z)⁻¹)
        (Ng x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(Z x ^ 2)⁻¹)).comp
          (∫ y, Z' x y ∂ν i)) + (Z x)⁻¹ • (∫ y, Ng' x y ∂ν i)) x :=
      hNg_d.mul ((hasFDerivAt_inv (hZ_pos x).ne').comp x hZ_d)
    rw [hPg_eq, show (fun z ↦ Ng z / Z z) = fun z ↦ Ng z * (Z z)⁻¹ from
        funext fun z ↦ div_eq_mul_inv _ _,
      hprod_d.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have heval_Z : (∫ y, Z' x y ∂ν i) v =
        ∫ y, (-β * Real.exp (-β * H (Function.update x i y))) *
          fderiv ℝ H (Function.update x i y) (upd0 v) ∂ν i := by
      rw [ContinuousLinearMap.integral_apply (hZ_der x).2.2.2.2.1 v]; rfl
    have heval_Ng : (∫ y, Ng' x y ∂ν i) v =
        ∫ y, (Real.exp (-β * H (Function.update x i y)) *
            fderiv ℝ g (Function.update x i y) (upd0 v) +
          g (Function.update x i y) * (-β * Real.exp (-β * H (Function.update x i y))) *
            fderiv ℝ H (Function.update x i y) (upd0 v)) ∂ν i := by
      rw [ContinuousLinearMap.integral_apply (hZ_der x).2.2.2.2.2 v]; rfl
    rw [heval_Z, heval_Ng]
    have hterm1_int : Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y)) *
        fderiv ℝ g (Function.update x i y) (upd0 v)) (ν i) :=
      ((hcond_int i x).const_mul (B_g * ‖upd0 v‖)).mono'
        (((Real.continuous_exp.comp
          ((hH.continuous.comp (continuous_update_self x i)).const_mul (-β))).mul
          (((hg.continuous_fderiv one_ne_zero).comp (continuous_update_self x i)).clm_apply
            continuous_const)).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (B_g * ‖upd0 v‖)]
          exact mul_le_mul_of_nonneg_left ((fderiv ℝ g _).le_opNorm (upd0 v) |>.trans
            (mul_le_mul_of_nonneg_right (hdg_bdd _) (norm_nonneg _))) (Real.exp_pos _).le)
    have hterm2_int : Integrable (fun y ↦ g (Function.update x i y) *
        (-β * Real.exp (-β * H (Function.update x i y))) *
        fderiv ℝ H (Function.update x i y) (upd0 v)) (ν i) :=
      (((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
        (hZ_der x).2.2.2.2.2).sub hterm1_int).congr (.of_forall fun y ↦ by simp [Ng'])
    rw [integral_add hterm1_int hterm2_int]
    have htil1 : (∫ y, fderiv ℝ g (Function.update x i y) (Function.update v i 0)
        ∂condGibbs ν β H i x) =
        (∫ y, Real.exp (-β * H (Function.update x i y)) *
          fderiv ℝ g (Function.update x i y) (upd0 v) ∂ν i) / Z x := by
      rw [condGibbs_def, integral_tilted]; simp_rw [smul_eq_mul, div_mul_eq_mul_div, hupd0_apply]
      exact integral_div _ _
    have htil2 : (∫ y, g (Function.update x i y) *
          fderiv ℝ H (Function.update x i y) (Function.update v i 0) ∂condGibbs ν β H i x) =
        (∫ y, Real.exp (-β * H (Function.update x i y)) *
          (g (Function.update x i y) * fderiv ℝ H (Function.update x i y) (upd0 v)) ∂ν i) /
          Z x := by
      rw [condGibbs_def, integral_tilted]; simp_rw [smul_eq_mul, div_mul_eq_mul_div, hupd0_apply]
      exact integral_div _ _
    have htil3 : (∫ y, fderiv ℝ H (Function.update x i y) (Function.update v i 0)
        ∂condGibbs ν β H i x) =
        (∫ y, Real.exp (-β * H (Function.update x i y)) *
          fderiv ℝ H (Function.update x i y) (upd0 v) ∂ν i) / Z x := by
      rw [condGibbs_def, integral_tilted]; simp_rw [smul_eq_mul, div_mul_eq_mul_div, hupd0_apply]
      exact integral_div _ _
    rw [htil1, htil2, htil3,
      show (∫ y, g (Function.update x i y) * (-β * Real.exp (-β * H (Function.update x i y))) *
          fderiv ℝ H (Function.update x i y) (upd0 v) ∂ν i) =
        (-β) * ∫ y, Real.exp (-β * H (Function.update x i y)) *
          (g (Function.update x i y) * fderiv ℝ H (Function.update x i y) (upd0 v)) ∂ν i
        from by
          rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y ↦ by ring),
      show (∫ y, (-β * Real.exp (-β * H (Function.update x i y))) *
          fderiv ℝ H (Function.update x i y) (upd0 v) ∂ν i) =
        (-β) * ∫ y, Real.exp (-β * H (Function.update x i y)) *
          fderiv ℝ H (Function.update x i y) (upd0 v) ∂ν i
        from by
          rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y ↦ by ring)]
    field_simp [(hZ_pos x).ne']
    ring

end CrossHessianAndRegularity

end MeasureTheory.Measure
