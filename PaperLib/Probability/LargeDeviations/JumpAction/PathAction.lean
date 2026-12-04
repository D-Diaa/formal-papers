module

public import PaperLib.Probability.LargeDeviations.JumpAction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Jump-Process Sample-Path Action Functional

Theory of the Shwartz–Weiss / Freidlin–Wentzell path-space large deviation action functional for
finite-channel jump processes in $\mathbb{R}^{\iota}$.

## Main definitions

- `PaperLib.ProbabilityTheory.pathConcat`: concatenation of two paths across a split time `T₁`.
- `PaperLib.ProbabilityTheory.jumpPathAction`: the sample-path action functional on absolutely
  continuous curves over `[0, T]` (using Mathlib's `AbsolutelyContinuousOnInterval`), taking the
  value `⊤` outside $AC([0, T]; \mathbb{R}^\iota)$ or for negative horizons.

## Main results

- `PaperLib.ProbabilityTheory.jumpPathAction_def`,
  `PaperLib.ProbabilityTheory.jumpPathAction_of_ac`,
  `PaperLib.ProbabilityTheory.jumpPathAction_of_not_ac`,
  `PaperLib.ProbabilityTheory.jumpPathAction_of_neg`,
  `PaperLib.ProbabilityTheory.jumpPathAction_zero_time`,
  `PaperLib.ProbabilityTheory.jumpPathAction_congr`: basic evaluation and congruence properties.
- `PaperLib.ProbabilityTheory.aemeasurable_jumpLagrangian_deriv`: countable-supremum
  representation and almost-everywhere measurability of the action integrand.
- `PaperLib.ProbabilityTheory.jumpPathAction_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.jumpPathAction_eq_zero_iff_continuousOn`: zero-action
  characterization via the integral drift ODE.
- `PaperLib.ProbabilityTheory.jumpPathAction_comp_smul`,
  `PaperLib.ProbabilityTheory.pathConcat_def`,
  `PaperLib.ProbabilityTheory.jumpPathAction_concat`: exact time-rescaling invariance and
  concatenation additivity.
- `PaperLib.ProbabilityTheory.jumpPathAction_l1Dist_le`,
  `PaperLib.ProbabilityTheory.jumpPathAction_equicontinuous`: total-variation coercivity and
  uniform $\ell^1$ equicontinuity on action sublevel sets.
- `PaperLib.ProbabilityTheory.ofReal_integral_sub_jumpHamiltonian_le_jumpPathAction`,
  `PaperLib.ProbabilityTheory.ofReal_ibp_sub_jumpHamiltonian_le_jumpPathAction`: dual variational
  lower bounds for continuous and $C^1$ test covectors.
- `PaperLib.ProbabilityTheory.jumpPathAction_affine_const_rates`: closed-form action of affine
  paths under constant rates.

## References

- A. Shwartz and A. Weiss, *Large Deviations for Performance Analysis*, CRC Press, 2019.
  DOI: 10.1201/9780429454820.
- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998. DOI: 10.1007/978-1-4612-5320-4.
- P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  John Wiley & Sons, 1997. DOI: 10.1002/9781118165904.
- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed.,
  Springer, 2012. DOI: 10.1007/978-3-642-25847-3.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

private lemma intervalIntegrable_finset_sum_fun {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have h : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
        funext t; exact Finset.sum_insert hi
      rw [h]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_fun {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have h : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
        funext t; exact Finset.sum_insert hi
      rw [h, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum_fun s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma intervalIntegrable_proj_comp {ι : Type*} [Fintype ι] {f : ℝ → ι → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : ι) :
    IntervalIntegrable (fun t ↦ f t i) volume a b := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  exact ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma deriv_comp_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    deriv (fun s ↦ f (c * s)) t = c • deriv f (c * t) := by
  by_cases hd : DifferentiableAt ℝ f (c * t)
  · have h1 : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact (hd.hasDerivAt.scomp t h1).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ f (c * s)) t := by
      intro hcomp
      have h2 : HasDerivAt (fun s ↦ c⁻¹ * s) c⁻¹ (c * t) := by
        simpa using (hasDerivAt_id (c * t)).const_mul c⁻¹
      have hcomp' : DifferentiableAt ℝ (fun s ↦ f (c * s)) (c⁻¹ * (c * t)) := by
        simpa [inv_mul_cancel_left₀ hc] using hcomp
      have hdiff := hcomp'.comp (c * t) h2.differentiableAt
      have heq : (fun s ↦ f (c * (c⁻¹ * s))) = f := by
        funext s; simp [mul_inv_cancel_left₀ hc]
      exact hd (by simpa only [Function.comp_def, heq] using hdiff)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, smul_zero]

private lemma deriv_comp_sub_const_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a t : ℝ) :
    deriv (fun s ↦ f (s - a)) t = deriv f (t - a) := by
  by_cases hd : DifferentiableAt ℝ f (t - a)
  · have h1 : HasDerivAt (fun s ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa only [Function.comp_def, one_smul] using (hd.hasDerivAt.scomp t h1).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ f (s - a)) t := by
      intro hcomp
      have h2 : HasDerivAt (fun s ↦ s + a) 1 (t - a) := (hasDerivAt_id (t - a)).add_const a
      have hcomp' : DifferentiableAt ℝ (fun s ↦ f (s - a)) ((t - a) + a) := by
        simpa [sub_add_cancel] using hcomp
      have hdiff := hcomp'.comp (t - a) h2.differentiableAt
      have heq : (fun s ↦ f (s + a - a)) = f := by funext s; simp
      exact hd (by simpa only [Function.comp_def, heq] using hdiff)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]

section PathConcat

/-- Concatenation of two paths `z₁` on `[0, T₁]` and `z₂` on `[0, T₂]`, shifting `z₂` by `T₁`. -/
def pathConcat {ι : Type*} (T₁ : ℝ) (z₁ z₂ : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ :=
  if t ≤ T₁ then z₁ t else z₂ (t - T₁)

/-- Definitional expansion of `pathConcat`. -/
theorem pathConcat_def {ι : Type*} (T₁ : ℝ) (z₁ z₂ : ℝ → ι → ℝ) (t : ℝ) :
    pathConcat T₁ z₁ z₂ t = if t ≤ T₁ then z₁ t else z₂ (t - T₁) := by
  rw [pathConcat]

end PathConcat

section PathAction

variable {ι R : Type*} [Fintype ι] [Fintype R]

/-- The **jump-process sample-path action functional** on `[0, T]` associated with jump channels
`ζ : R → ι → ℝ` and state-dependent jump rates `q : (ι → ℝ) → R → ℝ≥0`:
$I_T(z) = \int_0^T L(q(z(t)), z'(t))\,\mathrm{d}t$ when `0 ≤ T` and `z` is absolutely continuous
on `[0, T]`, and `⊤` otherwise. -/
def jumpPathAction (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) (T : ℝ)
    (z : ℝ → ι → ℝ) : ℝ≥0∞ :=
  ⨅ (_ : 0 ≤ T ∧ AbsolutelyContinuousOnInterval z 0 T),
    ∫⁻ t in Set.Icc 0 T, jumpLagrangian ζ (q (z t)) (deriv z t)

/-- Definitional expansion of `jumpPathAction`. -/
theorem jumpPathAction_def (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) (T : ℝ)
    (z : ℝ → ι → ℝ) :
    jumpPathAction ζ q T z =
      ⨅ (_ : 0 ≤ T ∧ AbsolutelyContinuousOnInterval z 0 T),
        ∫⁻ t in Set.Icc 0 T, jumpLagrangian ζ (q (z t)) (deriv z t) := by
  rw [jumpPathAction]

lemma jumpPathAction_of_ac (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T : ℝ}
    {z : ℝ → ι → ℝ} (hT : 0 ≤ T) (hz : AbsolutelyContinuousOnInterval z 0 T) :
    jumpPathAction ζ q T z = ∫⁻ t in Set.Icc 0 T, jumpLagrangian ζ (q (z t)) (deriv z t) := by
  simp [jumpPathAction_def, hT, hz]

lemma jumpPathAction_of_not_ac (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T : ℝ}
    {z : ℝ → ι → ℝ} (hz : ¬ AbsolutelyContinuousOnInterval z 0 T) :
    jumpPathAction ζ q T z = ⊤ := by
  simp [jumpPathAction_def, hz]

lemma jumpPathAction_of_neg (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T : ℝ}
    {z : ℝ → ι → ℝ} (hT : T < 0) :
    jumpPathAction ζ q T z = ⊤ := by
  simp [jumpPathAction_def, not_le.mpr hT]

@[simp]
lemma jumpPathAction_zero_time (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) (z : ℝ → ι → ℝ) :
    jumpPathAction ζ q 0 z = 0 := by
  rw [jumpPathAction_of_ac ζ q le_rfl (AbsolutelyContinuousOnInterval.refl z 0)]
  have hmeas : volume (Set.Icc (0 : ℝ) 0) = 0 := by simp
  rw [Measure.restrict_eq_zero.mpr hmeas, lintegral_zero_measure]

/-- `jumpPathAction` depends only on the values of the path `z` on `[0, T]`. -/
theorem jumpPathAction_congr (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T : ℝ}
    {z₁ z₂ : ℝ → ι → ℝ} (hT : 0 ≤ T) (h : Set.EqOn z₁ z₂ (Set.Icc 0 T)) :
    jumpPathAction ζ q T z₁ = jumpPathAction ζ q T z₂ := by
  have hac_iff : AbsolutelyContinuousOnInterval z₁ 0 T ↔ AbsolutelyContinuousOnInterval z₂ 0 T := by
    rw [← uIcc_of_le hT] at h
    exact ⟨fun h₁ ↦ h₁.congr fun t ht ↦ h ht, fun h₂ ↦ h₂.congr fun t ht ↦ (h ht).symm⟩
  by_cases hz₁ : AbsolutelyContinuousOnInterval z₁ 0 T
  · have hz₂ : AbsolutelyContinuousOnInterval z₂ 0 T := hac_iff.mp hz₁
    rw [jumpPathAction_of_ac ζ q hT hz₁, jumpPathAction_of_ac ζ q hT hz₂,
      ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hnhds : z₁ =ᶠ[𝓝 t] z₂ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ h (Ioo_subset_Icc_self hs)
    rw [h (Ioo_subset_Icc_self ht), hnhds.deriv_eq]
  · rw [jumpPathAction_of_not_ac ζ q hz₁, jumpPathAction_of_not_ac ζ q (mt hac_iff.mpr hz₁)]

/-! ### Countable-supremum representation and measurability -/

private lemma jumpLagrangian_eq_iSup_rat (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ) :
    jumpLagrangian ζ q v =
      ⨆ θ : ι → ℚ, ENNReal.ofReal (∑ i, (θ i : ℝ) * v i - jumpHamiltonian ζ q (fun i ↦ θ i)) := by
  refine le_antisymm ?_ (iSup_le fun θ ↦
    ofReal_sub_jumpHamiltonian_le_jumpLagrangian ζ q v (fun i ↦ (θ i : ℝ)))
  rw [jumpLagrangian_def]
  refine iSup_le fun θ ↦ ?_
  let f : (ι → ℝ) → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (∑ i, ξ i * v i - jumpHamiltonian ζ q ξ)
  have hf_cont : Continuous f := by
    refine ENNReal.continuous_ofReal.comp ?_
    have h1 : Continuous (fun ξ : ι → ℝ ↦ ∑ i, ξ i * v i) := by fun_prop
    exact h1.sub (continuous_jumpHamiltonian ζ q)
  have hex : ∀ (n : ℕ) (i : ι), ∃ r : ℚ, θ i < (r : ℝ) ∧ (r : ℝ) < θ i + 1 / ((n : ℝ) + 1) :=
    fun n i ↦ exists_rat_btwn (lt_add_of_pos_right (θ i) (by positivity))
  choose u hu_lo hu_hi using hex
  have hu_lim : Tendsto (fun (n : ℕ) (i : ι) ↦ (u n i : ℝ)) atTop (𝓝 θ) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := θ i)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hu_lo n i).le) (fun n ↦ (hu_hi n i).le)
  have hlim : Tendsto (fun n ↦ f (fun i ↦ (u n i : ℝ))) atTop (𝓝 (f θ)) :=
    (hf_cont.tendsto θ).comp hu_lim
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
    le_iSup (fun r : ι → ℚ ↦ f (fun i ↦ (r i : ℝ))) (u n))

/-- Measurability of the integrand `t ↦ jumpLagrangian ζ (q (z t)) (deriv z t)` on `[0, T]`
whenever `z` is absolutely continuous on `[0, T]` and `t ↦ q (z t)` is a.e. measurable. -/
theorem aemeasurable_jumpLagrangian_deriv (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0)
    {T : ℝ} {z : ℝ → ι → ℝ} (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hq : AEMeasurable (fun t ↦ q (z t)) (volume.restrict (Set.Icc 0 T))) :
    AEMeasurable (fun t ↦ jumpLagrangian ζ (q (z t)) (deriv z t))
      (volume.restrict (Set.Icc 0 T)) := by
  have heq : (fun t ↦ jumpLagrangian ζ (q (z t)) (deriv z t)) =
      fun t ↦ ⨆ θ : ι → ℚ, ENNReal.ofReal
        (∑ i, (θ i : ℝ) * deriv z t i - jumpHamiltonian ζ (q (z t)) (fun i ↦ θ i)) := by
    funext t; exact jumpLagrangian_eq_iSup_rat ζ (q (z t)) (deriv z t)
  rw [heq]
  have hderiv : AEMeasurable (deriv z) (volume.restrict (Set.Icc 0 T)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hz.integrableOn_deriv_Ioc.aestronglyMeasurable.aemeasurable
  refine AEMeasurable.iSup fun θ ↦ ?_
  have h1 : AEMeasurable (fun t ↦ ∑ i, (θ i : ℝ) * deriv z t i)
      (volume.restrict (Set.Icc 0 T)) := by
    have hcont : Continuous (fun w : ι → ℝ ↦ ∑ i, (θ i : ℝ) * w i) := by fun_prop
    exact hcont.measurable.comp_aemeasurable hderiv
  have h2 : AEMeasurable (fun t ↦ jumpHamiltonian ζ (q (z t)) (fun i ↦ θ i))
      (volume.restrict (Set.Icc 0 T)) :=
    (continuous_jumpHamiltonian_rates ζ (fun i ↦ (θ i : ℝ))).measurable.comp_aemeasurable hq
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable (h1.sub h2)

/-! ### Zero-action characterization -/

/-- **Zero-action characterization**: for a continuous rate field `q` and horizon `T ≥ 0`,
`jumpPathAction ζ q T z = 0` if and only if `z` is absolutely continuous on `[0, T]` and solves
the integral drift ODE `z t = z 0 + ∫ s in 0..t, ∑ r, q (z s) r • ζ r` on `[0, T]`. -/
theorem jumpPathAction_eq_zero_iff (ζ : R → ι → ℝ) {q : (ι → ℝ) → R → ℝ≥0}
    (hq : Continuous q) {T : ℝ} (hT : 0 ≤ T) (z : ℝ → ι → ℝ) :
    jumpPathAction ζ q T z = 0 ↔
      AbsolutelyContinuousOnInterval z 0 T ∧
        ∀ t ∈ Set.Icc 0 T, z t = z 0 + ∫ s in (0 : ℝ)..t, ∑ r, (q (z s) r : ℝ) • ζ r := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hz, hode⟩ ↦ ?_⟩
  · have hne_top : jumpPathAction ζ q T z ≠ ⊤ := by simp [h0]
    have hz : AbsolutelyContinuousOnInterval z 0 T := by
      by_contra hnot
      exact hne_top (jumpPathAction_of_not_ac ζ q hnot)
    refine ⟨hz, fun t ht ↦ ?_⟩
    rw [jumpPathAction_of_ac ζ q hT hz] at h0
    have hq_cont : ContinuousOn (fun s ↦ q (z s)) (Set.Icc 0 T) :=
      hq.comp_continuousOn (by simpa only [uIcc_of_le hT] using hz.continuousOn)
    have hae_meas := aemeasurable_jumpLagrangian_deriv ζ q hz
      (hq_cont.aemeasurable measurableSet_Icc)
    have hae_zero : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        jumpLagrangian ζ (q (z s)) (deriv z s) = 0 :=
      (lintegral_eq_zero_iff' hae_meas).mp h0
    have hae_deriv : ∀ᵐ s ∂volume, s ∈ Set.Icc 0 T →
        deriv z s = ∑ r, (q (z s) r : ℝ) • ζ r := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae_zero
      filter_upwards [hae_zero] with s hs hmem
      exact (jumpLagrangian_eq_zero_iff ζ (q (z s)) (deriv z s)).mp (hs hmem)
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2
    have hftc := (hz.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
    have hint_eq : (∫ s in (0 : ℝ)..t, deriv z s) =
        ∫ s in (0 : ℝ)..t, ∑ r, (q (z s) r : ℝ) • ζ r := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_deriv] with s hs hmem
      rw [uIoc_of_le ht.1] at hmem
      exact hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
    rw [← hint_eq, hftc]; abel
  · rw [jumpPathAction_of_ac ζ q hT hz, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hdrift_cont : Continuous (fun x : ι → ℝ ↦ ∑ r, (q x r : ℝ) • ζ r) := by fun_prop
    have hz_cont : ContinuousOn z (Set.Icc 0 T) := by
      simpa only [uIcc_of_le hT] using hz.continuousOn
    have hg_cont : ContinuousOn (fun s ↦ ∑ r, (q (z s) r : ℝ) • ζ r) (Set.Icc 0 T) :=
      hdrift_cont.comp_continuousOn hz_cont
    have hg_int : IntervalIntegrable (fun s ↦ ∑ r, (q (z s) r : ℝ) • ζ r) volume 0 T :=
      hg_cont.intervalIntegrable_of_Icc hT
    have hzero : ∀ t ∈ Set.Ioo 0 T, jumpLagrangian ζ (q (z t)) (deriv z t) = 0 := by
      intro t ht
      have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1.le, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2.le
      have hcont_t : ContinuousAt (fun s ↦ ∑ r, (q (z s) r : ℝ) • ζ r) t :=
        hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hmeas_t : StronglyMeasurableAtFilter (fun s ↦ ∑ r, (q (z s) r : ℝ) • ζ r)
          (𝓝 t) volume :=
        ⟨Set.Icc 0 T, Icc_mem_nhds ht.1 ht.2, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
      have hderiv_int : HasDerivAt (fun u ↦ z 0 + ∫ s in (0 : ℝ)..u, ∑ r, (q (z s) r : ℝ) • ζ r)
          (∑ r, (q (z t) r : ℝ) • ζ r) t := by
        simpa using (intervalIntegral.integral_hasDerivAt_right (hg_int.mono_set hsub)
          hmeas_t hcont_t).const_add (z 0)
      have hnhds : z =ᶠ[𝓝 t] fun u ↦ z 0 + ∫ s in (0 : ℝ)..u, ∑ r, (q (z s) r : ℝ) • ζ r :=
        Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun u hu ↦ hode u hu
      exact (jumpLagrangian_eq_zero_iff ζ (q (z t)) (deriv z t)).mpr
        (hderiv_int.congr_of_eventuallyEq hnhds).deriv
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero]; simp

/-- Equivalent zero-action characterization assuming only `ContinuousOn z (Set.Icc 0 T)` on the
ODE side: any continuous solution of the integral drift ODE is automatically absolutely
continuous. -/
theorem jumpPathAction_eq_zero_iff_continuousOn (ζ : R → ι → ℝ) {q : (ι → ℝ) → R → ℝ≥0}
    (hq : Continuous q) {T : ℝ} (hT : 0 ≤ T) (z : ℝ → ι → ℝ) :
    jumpPathAction ζ q T z = 0 ↔
      ContinuousOn z (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, z t = z 0 + ∫ s in (0 : ℝ)..t, ∑ r, (q (z s) r : ℝ) • ζ r := by
  rw [jumpPathAction_eq_zero_iff ζ hq hT z]
  refine ⟨fun ⟨hz, hode⟩ ↦ ⟨by simpa only [uIcc_of_le hT] using hz.continuousOn, hode⟩,
    fun ⟨hcont, hode⟩ ↦ ⟨?_, hode⟩⟩
  have hdrift_cont : Continuous (fun x : ι → ℝ ↦ ∑ r, (q x r : ℝ) • ζ r) := by fun_prop
  have hg_int : IntervalIntegrable (fun s ↦ ∑ r, (q (z s) r : ℝ) • ζ r) volume 0 T :=
    (hdrift_cont.comp_continuousOn hcont).intervalIntegrable_of_Icc hT
  have hac_int := hg_int.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) (by simp)
  have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ z 0) 0 T :=
    (LipschitzWith.const (z 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  exact (hac_const.add hac_int).congr fun t ht ↦ by
    rw [uIcc_of_le hT] at ht; simpa only [Pi.add_apply] using (hode t ht).symm

/-! ### Time rescaling and path concatenation -/

/-- **Exact time-rescaling invariance**: scaling all channel rates by `c > 0` while speeding up
time by `c` leaves the path action invariant. -/
theorem jumpPathAction_comp_smul (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {c : ℝ≥0}
    (hc : 0 < c) {T : ℝ} (hT : 0 ≤ T) (z : ℝ → ι → ℝ) :
    jumpPathAction ζ (fun x ↦ c • q x) (T / (c : ℝ)) (fun t ↦ z ((c : ℝ) * t)) =
      jumpPathAction ζ q T z := by
  have hcpos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  have hTc : 0 ≤ T / (c : ℝ) := div_nonneg hT hcpos.le
  have hac_iff : AbsolutelyContinuousOnInterval (fun t ↦ z ((c : ℝ) * t)) 0 (T / (c : ℝ)) ↔
      AbsolutelyContinuousOnInterval z 0 T := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmap : MapsTo (fun t : ℝ ↦ (c : ℝ)⁻¹ * t + 0) (uIcc 0 T) (uIcc 0 (T / (c : ℝ))) := by
        intro t ht
        rw [uIcc_of_le hT] at ht; rw [uIcc_of_le hTc]
        exact ⟨by simp only [add_zero]; exact mul_nonneg (inv_nonneg.mpr hcpos.le) ht.1, by
          simp only [add_zero, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hcpos.le)⟩
      exact (h.comp_affine (c : ℝ)⁻¹ 0 hmap).congr fun t _ ↦ by
        simp [mul_inv_cancel_left₀ hcpos.ne']
    · have hmap : MapsTo (fun t : ℝ ↦ (c : ℝ) * t + 0) (uIcc 0 (T / (c : ℝ))) (uIcc 0 T) := by
        intro t ht
        rw [uIcc_of_le hTc] at ht; rw [uIcc_of_le hT]
        exact ⟨by simp only [add_zero]; exact mul_nonneg hcpos.le ht.1, by
          simp only [add_zero]; exact (le_div_iff₀' hcpos).mp ht.2⟩
      simpa only [Function.comp_def, add_zero] using h.comp_affine (c : ℝ) 0 hmap
  by_cases hz : AbsolutelyContinuousOnInterval z 0 T
  · rw [jumpPathAction_of_ac ζ _ hTc (hac_iff.mpr hz), jumpPathAction_of_ac ζ q hT hz]
    let g : ℝ → ℝ≥0∞ := fun s ↦ jumpLagrangian ζ (q (z s)) (deriv z s)
    have hintegrand : ∀ t : ℝ,
        jumpLagrangian ζ (c • q (z ((c : ℝ) * t))) (deriv (fun s ↦ z ((c : ℝ) * s)) t) =
          (c : ℝ≥0∞) * g ((c : ℝ) * t) := fun t ↦ by
      rw [deriv_comp_const_mul z hcpos.ne' t, jumpLagrangian_smul]
    simp_rw [hintegrand]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    let e := (Homeomorph.mulLeft₀ (c : ℝ) hcpos.ne').toMeasurableEquiv
    have hmap : Measure.map e volume = ENNReal.ofReal |(c : ℝ)⁻¹| • volume :=
      Real.map_volume_mul_left hcpos.ne'
    have hpre : e ⁻¹' Set.Icc 0 T = Set.Icc 0 (T / (c : ℝ)) := by
      ext t
      simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀,
        Set.mem_preimage, Set.mem_Icc, mul_nonneg_iff_of_pos_left hcpos, le_div_iff₀' hcpos]
    have hlhs : ∫⁻ t in Set.Icc 0 (T / (c : ℝ)), g ((c : ℝ) * t) =
        ∫⁻ t, Set.indicator (Set.Icc 0 T) g (e t) := by
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1; funext t
      by_cases ht : t ∈ Set.Icc 0 (T / (c : ℝ))
      · have het : e t ∈ Set.Icc 0 T := by rwa [← Set.mem_preimage, hpre]
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem het]; rfl
      · have het : e t ∉ Set.Icc 0 T := by rwa [← Set.mem_preimage, hpre]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem het]
    rw [hlhs, ← lintegral_map_equiv (Set.indicator (Set.Icc 0 T) g) e, hmap,
      lintegral_smul_measure, lintegral_indicator measurableSet_Icc]
    rw [smul_eq_mul, ← mul_assoc, abs_of_pos (inv_pos.mpr hcpos), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul hcpos.le, mul_inv_cancel₀ hcpos.ne', ENNReal.ofReal_one, one_mul]
  · rw [jumpPathAction_of_not_ac ζ _ (mt hac_iff.mp hz), jumpPathAction_of_not_ac ζ q hz]

/-- **Path concatenation additivity**: concatenating `z₁` on `[0, T₁]` and `z₂` on `[0, T₂]`
with matching endpoint `z₁ T₁ = z₂ 0` adds their path actions. -/
theorem jumpPathAction_concat (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {z₁ z₂ : ℝ → ι → ℝ} (hmatch : z₁ T₁ = z₂ 0) :
    jumpPathAction ζ q (T₁ + T₂) (pathConcat T₁ z₁ z₂) =
      jumpPathAction ζ q T₁ z₁ + jumpPathAction ζ q T₂ z₂ := by
  have hT12 : 0 ≤ T₁ + T₂ := add_nonneg hT₁ hT₂
  have hmemT₁ : T₁ ∈ uIcc 0 (T₁ + T₂) := by rw [uIcc_of_le hT12]; exact ⟨hT₁, by linarith⟩
  have heq₁ : EqOn (pathConcat T₁ z₁ z₂) z₁ (uIcc 0 T₁) := fun t ht ↦ by
    rw [uIcc_of_le hT₁] at ht; simp [pathConcat_def, ht.2]
  have heq₂ : EqOn (pathConcat T₁ z₁ z₂) (fun t ↦ z₂ (t - T₁)) (uIcc T₁ (T₁ + T₂)) := fun t ht ↦ by
    rw [uIcc_of_le (by linarith : T₁ ≤ T₁ + T₂)] at ht
    rw [pathConcat_def]
    split_ifs with h
    · have ht' : t = T₁ := le_antisymm h ht.1
      subst ht'; simpa using hmatch
    · rfl
  have hac₂_iff : AbsolutelyContinuousOnInterval (fun t ↦ z₂ (t - T₁)) T₁ (T₁ + T₂) ↔
      AbsolutelyContinuousOnInterval z₂ 0 T₂ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmap : MapsTo (fun t : ℝ ↦ 1 * t + T₁) (uIcc 0 T₂) (uIcc T₁ (T₁ + T₂)) := fun t ht ↦ by
        rw [uIcc_of_le hT₂] at ht; rw [uIcc_of_le (by linarith)]
        exact ⟨by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩
      exact (h.comp_affine 1 T₁ hmap).congr fun t _ ↦ by simp
    · have hmap : MapsTo (fun t : ℝ ↦ 1 * t + (-T₁)) (uIcc T₁ (T₁ + T₂)) (uIcc 0 T₂) :=
        fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; rw [uIcc_of_le hT₂]
          exact ⟨by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩
      exact (h.comp_affine 1 (-T₁) hmap).congr fun t _ ↦ by simp [sub_eq_add_neg]
  have hac₁_iff : AbsolutelyContinuousOnInterval (pathConcat T₁ z₁ z₂) 0 T₁ ↔
      AbsolutelyContinuousOnInterval z₁ 0 T₁ :=
    ⟨fun h ↦ h.congr fun t ht ↦ heq₁ ht, fun h ↦ h.congr fun t ht ↦ (heq₁ ht).symm⟩
  have hac₂_cat_iff : AbsolutelyContinuousOnInterval (pathConcat T₁ z₁ z₂) T₁ (T₁ + T₂) ↔
      AbsolutelyContinuousOnInterval z₂ 0 T₂ :=
    ⟨fun h ↦ hac₂_iff.mp (h.congr fun t ht ↦ heq₂ ht),
      fun h ↦ (hac₂_iff.mpr h).congr fun t ht ↦ (heq₂ ht).symm⟩
  have hac_iff : AbsolutelyContinuousOnInterval (pathConcat T₁ z₁ z₂) 0 (T₁ + T₂) ↔
      AbsolutelyContinuousOnInterval z₁ 0 T₁ ∧ AbsolutelyContinuousOnInterval z₂ 0 T₂ := by
    rw [TauCeti.absolutelyContinuousOnInterval_iff_and hmemT₁]
    exact and_congr hac₁_iff hac₂_cat_iff
  by_cases hz₁ : AbsolutelyContinuousOnInterval z₁ 0 T₁
  · by_cases hz₂ : AbsolutelyContinuousOnInterval z₂ 0 T₂
    · have hzc := hac_iff.mpr ⟨hz₁, hz₂⟩
      rw [jumpPathAction_of_ac ζ q hT12 hzc, jumpPathAction_of_ac ζ q hT₁ hz₁,
        jumpPathAction_of_ac ζ q hT₂ hz₂]
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← Ioc_union_Ioc_eq_Ioc hT₁ (by linarith : T₁ ≤ T₁ + T₂),
        lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      congr 1
      · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hnhds : pathConcat T₁ z₁ z₂ =ᶠ[𝓝 t] z₁ :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
            by simp [pathConcat_def, hs.2.le]
        rw [show pathConcat T₁ z₁ z₂ t = z₁ t by simp [pathConcat_def, ht.2.le], hnhds.deriv_eq]
      · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        have hpart : ∫⁻ t in Set.Ioo T₁ (T₁ + T₂),
            jumpLagrangian ζ (q (pathConcat T₁ z₁ z₂ t)) (deriv (pathConcat T₁ z₁ z₂) t) =
            ∫⁻ t in Set.Ioo T₁ (T₁ + T₂),
              jumpLagrangian ζ (q (z₂ (t - T₁))) (deriv z₂ (t - T₁)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hnhds : pathConcat T₁ z₁ z₂ =ᶠ[𝓝 t] fun s ↦ z₂ (s - T₁) :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
              by simp [pathConcat_def, not_le.mpr hs.1]
          rw [show pathConcat T₁ z₁ z₂ t = z₂ (t - T₁) by simp [pathConcat_def, not_le.mpr ht.1],
            hnhds.deriv_eq, deriv_comp_sub_const_vec]
        rw [hpart, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        rw [← lintegral_add_right_eq_self _ T₁]
        congr 1; funext s
        by_cases hs : s ∈ Set.Ioo 0 T₂
        · have hs' : s + T₁ ∈ Set.Ioo T₁ (T₁ + T₂) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          simp [hs, hs']
        · have hs' : s + T₁ ∉ Set.Ioo T₁ (T₁ + T₂) := fun h ↦
            hs ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [hs, hs']
    · rw [jumpPathAction_of_not_ac ζ q (mt hac_iff.mp fun h ↦ hz₂ h.2),
        jumpPathAction_of_not_ac ζ q hz₂, add_top]
  · rw [jumpPathAction_of_not_ac ζ q (mt hac_iff.mp fun h ↦ hz₁ h.1),
      jumpPathAction_of_not_ac ζ q hz₁, top_add]

/-! ### Equicontinuity and total-variation coercivity -/

/-- **Total-variation coercivity bound**: if every jump vector has $\ell^1$-norm at most `B ≥ 0`,
the total jump rate along `z` on `[0, T]` is at most `Λ`, and `jumpPathAction ζ q T z ≤ K`,
then for every `s, t ∈ [0, T]` and every scaling parameter `M > 0`,
`∑ i, |z t i - z s i| ≤ (K + Λ * |t - s| * (exp (M * B) - 1)) / M`. -/
theorem jumpPathAction_l1Dist_le (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T B Λ K M : ℝ}
    (hT : 0 ≤ T) (hB0 : 0 ≤ B) (hB : ∀ r, (∑ i, |ζ r i|) ≤ B) (hΛ0 : 0 ≤ Λ) (hK0 : 0 ≤ K)
    (hM : 0 < M) {z : ℝ → ι → ℝ} (hqΛ : ∀ u ∈ Set.Icc 0 T, (∑ r, (q (z u) r : ℝ)) ≤ Λ)
    (hact : jumpPathAction ζ q T z ≤ ENNReal.ofReal K)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    ∑ i, |z t i - z s i| ≤ (K + Λ * |t - s| * (Real.exp (M * B) - 1)) / M := by
  have hz : AbsolutelyContinuousOnInterval z 0 T := by
    by_contra hnot
    have htop : ⊤ ≤ ENNReal.ofReal K := (jumpPathAction_of_not_ac ζ q hnot) ▸ hact
    exact ENNReal.ofReal_ne_top (top_unique htop)
  wlog hst : s ≤ t generalizing s t
  · have := this ht hs (le_of_not_ge hst)
    simpa only [abs_sub_comm] using this
  have hsub : uIcc s t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hst, uIcc_of_le hT]; exact Icc_subset_Icc hs.1 ht.2
  have hderiv_int := (hz.mono hsub).intervalIntegrable_deriv_of_finiteDimensional
  have hftc := (hz.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  have hcoord : ∀ i, |z t i - z s i| ≤ ∫ u in s..t, |deriv z u i| := fun i ↦ by
    let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
    have hci : z t i - z s i = ∫ u in s..t, deriv z u i := by
      have h1 : proj (∫ u in s..t, deriv z u) = proj (z t - z s) := congr_arg proj hftc
      rw [← proj.intervalIntegral_comp_comm hderiv_int] at h1
      exact h1.symm
    rw [hci]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun u ↦ deriv z u i) hst
    simpa only [Real.norm_eq_abs] using hnorm
  have hsum_int : ∑ i, |z t i - z s i| ≤ ∫ u in s..t, (∑ i, |deriv z u i|) := by
    calc ∑ i, |z t i - z s i| ≤ ∑ i, ∫ u in s..t, |deriv z u i| :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ∫ u in s..t, (∑ i, |deriv z u i|) :=
          (intervalIntegral_finset_sum_fun Finset.univ (fun i u ↦ |deriv z u i|)
            fun i _ ↦ (intervalIntegrable_proj_comp hderiv_int i).abs).symm
  have hnorm_int : IntegrableOn (fun u ↦ M * ∑ i, |deriv z u i|) (Set.Icc s t) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hint : IntervalIntegrable (fun u ↦ ∑ i, |deriv z u i|) volume s t :=
      intervalIntegrable_finset_sum_fun Finset.univ (fun i u ↦ |deriv z u i|)
        fun i _ ↦ (intervalIntegrable_proj_comp hderiv_int i).abs
    exact (hint.const_mul M).1
  have hexp_nonneg : 0 ≤ Real.exp (M * B) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM.le hB0))
  have hcoer_pt : ∀ u ∈ Set.Icc s t,
      ENNReal.ofReal (M * ∑ i, |deriv z u i|) ≤
        jumpLagrangian ζ (q (z u)) (deriv z u) + ENNReal.ofReal (Λ * (Real.exp (M * B) - 1)) := by
    intro u hu
    have huT : u ∈ Set.Icc 0 T := Icc_subset_Icc hs.1 ht.2 hu
    refine (ofReal_mul_l1Norm_le_jumpLagrangian_add ζ (q (z u)) (deriv z u) hB hM.le).trans ?_
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hqΛ u huT) hexp_nonneg))
  have hterm_nonneg : 0 ≤ Λ * (t - s) * (Real.exp (M * B) - 1) :=
    mul_nonneg (mul_nonneg hΛ0 (sub_nonneg.mpr hst)) hexp_nonneg
  have hlint_le : ENNReal.ofReal (M * ∑ i, |z t i - z s i|) ≤
      ENNReal.ofReal (K + Λ * (t - s) * (Real.exp (M * B) - 1)) := by
    have h1 : M * ∑ i, |z t i - z s i| ≤ ∫ u in Set.Icc s t, M * ∑ i, |deriv z u i| := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hst,
        intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hsum_int hM.le
    calc ENNReal.ofReal (M * ∑ i, |z t i - z s i|)
        ≤ ENNReal.ofReal (∫ u in Set.Icc s t, M * ∑ i, |deriv z u i|) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ u in Set.Icc s t, ENNReal.ofReal (M * ∑ i, |deriv z u i|) :=
          ofReal_integral_eq_lintegral_ofReal hnorm_int
            (Filter.Eventually.of_forall fun u ↦
              mul_nonneg hM.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ ≤ ∫⁻ u in Set.Icc s t,
            (jumpLagrangian ζ (q (z u)) (deriv z u) +
              ENNReal.ofReal (Λ * (Real.exp (M * B) - 1))) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hcoer_pt)
      _ = (∫⁻ u in Set.Icc s t, jumpLagrangian ζ (q (z u)) (deriv z u)) +
            ENNReal.ofReal (Λ * (Real.exp (M * B) - 1)) * ENNReal.ofReal (t - s) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc]
      _ ≤ jumpPathAction ζ q T z +
            ENNReal.ofReal (Λ * (t - s) * (Real.exp (M * B) - 1)) := by
          rw [jumpPathAction_of_ac ζ q hT hz]
          refine add_le_add (lintegral_mono_set (Icc_subset_Icc hs.1 ht.2)) ?_
          rw [← ENNReal.ofReal_mul' (sub_nonneg.mpr hst)]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      _ ≤ ENNReal.ofReal K + ENNReal.ofReal (Λ * (t - s) * (Real.exp (M * B) - 1)) := by gcongr
      _ = ENNReal.ofReal (K + Λ * (t - s) * (Real.exp (M * B) - 1)) :=
          (ENNReal.ofReal_add hK0 hterm_nonneg).symm
  rw [abs_of_nonneg (sub_nonneg.mpr hst), le_div_iff₀' hM]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hK0 hterm_nonneg)).mp hlint_le

/-- **Uniform equicontinuity of action sublevel sets**: on any bounded-rate region
`∑ r, q (z u) r ≤ Λ`, paths with `jumpPathAction ζ q T z ≤ K` admit a uniform modulus of
continuity in the $\ell^1$ metric. -/
theorem jumpPathAction_equicontinuous (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T B Λ K ε : ℝ}
    (hT : 0 ≤ T) (hB0 : 0 ≤ B) (hB : ∀ r, (∑ i, |ζ r i|) ≤ B) (hΛ0 : 0 ≤ Λ) (hK0 : 0 ≤ K)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ → ι → ℝ,
      (∀ u ∈ Set.Icc 0 T, (∑ r, (q (z u) r : ℝ)) ≤ Λ) →
      jumpPathAction ζ q T z ≤ ENNReal.ofReal K →
      ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |t - s| < δ → ∑ i, |z t i - z s i| < ε := by
  let M : ℝ := 2 * (K + 1) / ε
  have hM : 0 < M := by positivity
  have hexp : 0 ≤ Real.exp (M * B) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM.le hB0))
  let δ : ℝ := ε * M / (2 * (Λ * (Real.exp (M * B) - 1) + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun z hqΛ hact s hs t ht hst ↦ ?_⟩
  have hbound := jumpPathAction_l1Dist_le ζ q hT hB0 hB hΛ0 hK0 hM hqΛ hact hs ht
  have hterm1 : K / M < ε / 2 := by
    rw [div_lt_iff₀ hM]
    have : ε / 2 * M = K + 1 := by dsimp only [M]; field_simp [hε.ne']
    linarith
  have hterm2 : Λ * |t - s| * (Real.exp (M * B) - 1) / M < ε / 2 := by
    have hdenom : 0 < Λ * (Real.exp (M * B) - 1) + 1 := by positivity
    have hle : Λ * |t - s| * (Real.exp (M * B) - 1) ≤
        |t - s| * (Λ * (Real.exp (M * B) - 1) + 1) := by
      have hts : 0 ≤ |t - s| := abs_nonneg _
      nlinarith
    have hlt : |t - s| * (Λ * (Real.exp (M * B) - 1) + 1) < ε * M / 2 := by
      have hmul := mul_lt_mul_of_pos_right hst hdenom
      have hsimp : δ * (Λ * (Real.exp (M * B) - 1) + 1) = ε * M / 2 := by
        dsimp only [δ]; field_simp [hdenom.ne']
      rwa [hsimp] at hmul
    rw [div_lt_iff₀ hM]; linarith
  calc ∑ i, |z t i - z s i| ≤ (K + Λ * |t - s| * (Real.exp (M * B) - 1)) / M := hbound
    _ = K / M + Λ * |t - s| * (Real.exp (M * B) - 1) / M := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-! ### Dual variational bounds -/

/-- **Dual variational lower bound**: for any continuous covector path `θ` on `[0, T]` and any
absolutely continuous path `z` such that `t ↦ jumpHamiltonian ζ (q (z t)) (θ t)` is interval
integrable, the integrated Legendre pairing bounds `jumpPathAction ζ q T z` from below. -/
theorem ofReal_integral_sub_jumpHamiltonian_le_jumpPathAction
    (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T : ℝ} (hT : 0 ≤ T)
    {z θ : ℝ → ι → ℝ} (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hθ : ContinuousOn θ (Set.Icc 0 T))
    (hH_int : IntervalIntegrable (fun t ↦ jumpHamiltonian ζ (q (z t)) (θ t)) volume 0 T) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..T,
        (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t))) ≤
      jumpPathAction ζ q T z := by
  rw [jumpPathAction_of_ac ζ q hT hz]
  have hderiv_int := hz.intervalIntegrable_deriv_of_finiteDimensional
  have hdot_int : IntervalIntegrable (fun t ↦ ∑ i, θ t i * deriv z t i) volume 0 T := by
    refine intervalIntegrable_finset_sum_fun Finset.univ
      (fun i t ↦ θ t i * deriv z t i) fun i _ ↦ ?_
    have hθi : ContinuousOn (fun t ↦ θ t i) (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact (continuous_apply i).comp_continuousOn hθ
    exact (intervalIntegrable_proj_comp hderiv_int i).continuousOn_mul hθi
  have hsub_int : IntervalIntegrable
      (fun t ↦ ∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) volume 0 T :=
    hdot_int.sub hH_int
  have hsub_Icc : IntegrableOn
      (fun t ↦ ∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t))
      (Set.Icc 0 T) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hsub_int.1
  have hpos_int : IntegrableOn
      (fun t ↦ max (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) 0)
      (Set.Icc 0 T) volume :=
    hsub_Icc.sup (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hle_max : (∫ t in (0 : ℝ)..T,
      (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t))) ≤
      ∫ t in Set.Icc 0 T,
        max (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) 0 := by
    rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact setIntegral_mono_on hsub_Icc hpos_int measurableSet_Icc fun _ _ ↦ le_max_left _ _
  calc ENNReal.ofReal (∫ t in (0 : ℝ)..T,
          (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)))
      ≤ ENNReal.ofReal (∫ t in Set.Icc 0 T,
          max (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) 0) :=
        ENNReal.ofReal_le_ofReal hle_max
    _ = ∫⁻ t in Set.Icc 0 T,
          ENNReal.ofReal (max (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) 0) :=
        ofReal_integral_eq_lintegral_ofReal hpos_int
          (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    _ ≤ ∫⁻ t in Set.Icc 0 T, jumpLagrangian ζ (q (z t)) (deriv z t) := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
        have hmax : ENNReal.ofReal
            (max (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) 0) =
            ENNReal.ofReal (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) := by
          rcases le_total
            (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
          · rw [max_eq_left h]
        rw [hmax]
        exact ofReal_sub_jumpHamiltonian_le_jumpLagrangian ζ (q (z t)) (deriv z t) (θ t)

/-- **Integration-by-parts dual bound** for $C^1$ test covectors `θ`: eliminates `deriv z` from
the variational lower bound for `jumpPathAction`. -/
theorem ofReal_ibp_sub_jumpHamiltonian_le_jumpPathAction
    (ζ : R → ι → ℝ) (q : (ι → ℝ) → R → ℝ≥0) {T : ℝ} (hT : 0 ≤ T)
    {z θ : ℝ → ι → ℝ} (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hθ : ContDiffOn ℝ 1 θ (Set.Icc 0 T))
    (hH_int : IntervalIntegrable (fun t ↦ jumpHamiltonian ζ (q (z t)) (θ t)) volume 0 T) :
    ENNReal.ofReal (((∑ i, θ T i * z T i) - (∑ i, θ 0 i * z 0 i)) -
        ∫ t in (0 : ℝ)..T, (∑ i, deriv θ t i * z t i + jumpHamiltonian ζ (q (z t)) (θ t))) ≤
      jumpPathAction ζ q T z := by
  have hθ_uIcc : ContDiffOn ℝ 1 θ (uIcc 0 T) := by simpa only [uIcc_of_le hT] using hθ
  have hθ_ac : AbsolutelyContinuousOnInterval θ 0 T := hθ_uIcc.absolutelyContinuousOnInterval
  have hθ_cont : ContinuousOn θ (Set.Icc 0 T) := hθ.continuousOn
  have hderiv_z := hz.intervalIntegrable_deriv_of_finiteDimensional
  have hderiv_θ := hθ_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hint_dot_i : ∀ i, IntervalIntegrable (fun t ↦ θ t i * deriv z t i) volume 0 T := fun i ↦
    (intervalIntegrable_proj_comp hderiv_z i).continuousOn_mul
      ((continuous_apply i).comp_continuousOn hθ_ac.continuousOn)
  have hint_dθz_i : ∀ i, IntervalIntegrable (fun t ↦ deriv θ t i * z t i) volume 0 T := fun i ↦
    (intervalIntegrable_proj_comp hderiv_θ i).mul_continuousOn
      ((continuous_apply i).comp_continuousOn hz.continuousOn)
  have hibp_coord : ∀ i : ι,
      ∫ t in (0 : ℝ)..T, θ t i * deriv z t i =
        (θ T i * z T i - θ 0 i * z 0 i) - ∫ t in (0 : ℝ)..T, deriv θ t i * z t i := by
    intro i
    let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
    have hθi_ac : AbsolutelyContinuousOnInterval (fun t ↦ θ t i) 0 T :=
      proj.lipschitzWith.comp_absolutelyContinuousOnInterval hθ_ac
    have hzi_ac : AbsolutelyContinuousOnInterval (fun t ↦ z t i) 0 T :=
      proj.lipschitzWith.comp_absolutelyContinuousOnInterval hz
    have hprod := hθi_ac.integral_deriv_mul_eq_sub hzi_ac
    have hderiv_θi : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → deriv (fun s ↦ θ s i) t = deriv θ t i := by
      filter_upwards [hθ_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
      exact (proj.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc hmem)).hasDerivAt).deriv
    have hderiv_zi : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → deriv (fun s ↦ z s i) t = deriv z t i := by
      filter_upwards [hz.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
      exact (proj.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc hmem)).hasDerivAt).deriv
    have hprod' : ∫ t in (0 : ℝ)..T, (deriv θ t i * z t i + θ t i * deriv z t i) =
        θ T i * z T i - θ 0 i * z 0 i := by
      rw [← hprod]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hderiv_θi, hderiv_zi] with t h1 h2 hmem
      rw [h1 hmem, h2 hmem]
    rw [intervalIntegral.integral_add (hint_dθz_i i) (hint_dot_i i)] at hprod'
    linarith
  have hint_dot := intervalIntegrable_finset_sum_fun Finset.univ
    (fun i t ↦ θ t i * deriv z t i) fun i _ ↦ hint_dot_i i
  have hint_dθz := intervalIntegrable_finset_sum_fun Finset.univ
    (fun i t ↦ deriv θ t i * z t i) fun i _ ↦ hint_dθz_i i
  have hrewrite :
      ((∑ i, θ T i * z T i) - (∑ i, θ 0 i * z 0 i)) -
          ∫ t in (0 : ℝ)..T, (∑ i, deriv θ t i * z t i + jumpHamiltonian ζ (q (z t)) (θ t)) =
        ∫ t in (0 : ℝ)..T, (∑ i, θ t i * deriv z t i - jumpHamiltonian ζ (q (z t)) (θ t)) := by
    rw [intervalIntegral.integral_sub hint_dot hH_int,
      intervalIntegral.integral_add hint_dθz hH_int,
      intervalIntegral_finset_sum_fun Finset.univ (fun i t ↦ θ t i * deriv z t i)
        (fun i _ ↦ hint_dot_i i),
      intervalIntegral_finset_sum_fun Finset.univ (fun i t ↦ deriv θ t i * z t i)
        (fun i _ ↦ hint_dθz_i i)]
    simp_rw [hibp_coord, Finset.sum_sub_distrib]
    ring
  rw [hrewrite]
  exact ofReal_integral_sub_jumpHamiltonian_le_jumpPathAction ζ q hT hz hθ_cont hH_int

/-! ### Explicit evaluation on affine paths and nontrivial witnesses -/

/-- Closed-form action of an affine path `t ↦ x₀ + t • v` under a constant rate vector `q`. -/
theorem jumpPathAction_affine_const_rates (ζ : R → ι → ℝ) (q : R → ℝ≥0) {T : ℝ} (hT : 0 ≤ T)
    (x₀ v : ι → ℝ) :
    jumpPathAction ζ (fun _ ↦ q) T (fun t ↦ x₀ + t • v) =
      ENNReal.ofReal T * jumpLagrangian ζ q v := by
  have hac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ x₀ + t • v) 0 T :=
    TauCeti.absolutelyContinuousOnInterval_add_smul x₀ v 0 T
  rw [jumpPathAction_of_ac ζ _ hT hac]
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ x₀ + s • v) t = v := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) ((1 : ℝ) • v) t :=
      ((hasDerivAt_id t).smul_const v).const_add x₀
    simpa only [one_smul] using h1.deriv
  simp_rw [hderiv]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

/-- Non-vacuity and separation witnesses on the nontrivial carrier `Fin 2`:
zero-action drift trajectory, strictly positive finite-action trajectory, infinite-action
infeasible-velocity trajectory, and infinite-action discontinuous (non-AC) step path. -/
private theorem exists_jumpPathAction_witnesses :
    ∃ (ζ : Fin 2 → Fin 2 → ℝ) (q : (Fin 2 → ℝ) → Fin 2 → ℝ≥0)
      (z₀ z₁ z₂ z₃ : ℝ → Fin 2 → ℝ),
      jumpPathAction ζ q 1 z₀ = 0 ∧
      0 < jumpPathAction ζ q 1 z₁ ∧ jumpPathAction ζ q 1 z₁ < ⊤ ∧
      jumpPathAction ζ q 1 z₂ = ⊤ ∧
      ¬ AbsolutelyContinuousOnInterval z₃ 0 1 ∧ jumpPathAction ζ q 1 z₃ = ⊤ := by
  let ζ : Fin 2 → Fin 2 → ℝ := fun r ↦ Pi.single r (1 : ℝ)
  let q₀ : Fin 2 → ℝ≥0 := fun _ ↦ 1
  let q : (Fin 2 → ℝ) → Fin 2 → ℝ≥0 := fun _ ↦ q₀
  let z₀ : ℝ → Fin 2 → ℝ := fun t ↦ (0 : Fin 2 → ℝ) + t • (fun _ ↦ 1)
  let z₁ : ℝ → Fin 2 → ℝ := fun t ↦ (0 : Fin 2 → ℝ) + t • (fun _ ↦ 2)
  let z₂ : ℝ → Fin 2 → ℝ := fun t ↦ (0 : Fin 2 → ℝ) + t • (fun _ ↦ -1)
  let z₃ : ℝ → Fin 2 → ℝ := fun t ↦ if t < 1 / 2 then 0 else fun _ ↦ 1
  have h2 : jumpLagrangian ζ q₀ (fun _ ↦ 2) = ∑ i : Fin 2, poissonDiv (Real.toNNReal 2) (q₀ i) := by
    rw [jumpLagrangian_stdBasis_eq_sum_poissonDiv]
    split_ifs with h
    · rfl
    · exact (h fun _ ↦ by norm_num).elim
  have hnot_ac : ¬ AbsolutelyContinuousOnInterval z₃ 0 1 := by
    intro hac
    have hcont : ContinuousOn z₃ (Set.Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using hac.continuousOn
    have hcont0 : ContinuousAt (fun t ↦ z₃ t 0) (1 / 2) :=
      ((continuous_apply (0 : Fin 2)).comp_continuousOn hcont).continuousAt
        (Icc_mem_nhds (by norm_num) (by norm_num))
    have hlim_arg : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using hsub
    have hlim : Tendsto (fun n : ℕ ↦ z₃ (1 / 2 - 1 / ((n : ℝ) + 1)) 0) atTop (𝓝 (z₃ (1 / 2) 0)) :=
      hcont0.tendsto.comp hlim_arg
    have hval0 : ∀ n : ℕ, z₃ (1 / 2 - 1 / ((n : ℝ) + 1)) 0 = 0 := fun n ↦ by
      dsimp only [z₃]
      split_ifs with hlt
      · rfl
      · exfalso; exact hlt (sub_lt_self _ (by positivity))
    have hval1 : z₃ (1 / 2) 0 = 1 := by simp [z₃]
    simp_rw [hval0, hval1] at hlim
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
  refine ⟨ζ, q, z₀, z₁, z₂, z₃, ?_, ?_, ?_, ?_, hnot_ac, jumpPathAction_of_not_ac ζ q hnot_ac⟩
  · rw [jumpPathAction_affine_const_rates ζ q₀ zero_le_one, ENNReal.ofReal_one, one_mul,
      jumpLagrangian_stdBasis_eq_sum_poissonDiv]
    simp [q₀]
  · rw [jumpPathAction_affine_const_rates ζ q₀ zero_le_one, ENNReal.ofReal_one, one_mul, h2]
    have hpos : (0 : ℝ≥0∞) < poissonDiv (Real.toNNReal 2) 1 := by
      rw [pos_iff_ne_zero, ne_eq, poissonDiv_eq_zero_iff]
      intro h; have := congr_arg (Subtype.val : ℝ≥0 → ℝ) h; norm_num at this
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun i : Fin 2 ↦ poissonDiv (Real.toNNReal 2) (q₀ i))
        (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin 2)))
  · rw [jumpPathAction_affine_const_rates ζ q₀ zero_le_one, ENNReal.ofReal_one, one_mul, h2]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦
      lt_top_iff_ne_top.mpr (poissonDiv_ne_top_of_ne_zero _ one_ne_zero)
  · rw [jumpPathAction_affine_const_rates ζ q₀ zero_le_one, ENNReal.ofReal_one, one_mul,
      jumpLagrangian_stdBasis_eq_sum_poissonDiv]
    split_ifs with h
    · linarith [h 0]
    · rfl

end PathAction

end PaperLib.ProbabilityTheory
