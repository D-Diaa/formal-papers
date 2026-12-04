module

public import PaperLib.Analysis.PseudoParabolic.CauchyLocal1D
public import PaperLib.Analysis.PseudoParabolic.DuhamelParabolic1D

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Unconditional Parabolic (`γ > 0`) Local Well-Posedness in `W^{3,2}(ℝ)`

This module establishes the unconditional local existence, `C⁰_t W^{3,2} ∩ L²_t W^{4,2}` maximal
regularity, time-differentiation, and uniqueness for the one-dimensional fourth-order
dispersive-dissipative pseudo-parabolic Cauchy problem
`(1 - α ∂_x²) ∂_t φ - β ∂_x² φ + δ ∂_x³ φ + γ ∂_x⁴ φ = -∂_x(f(φ + U) - f(U)) + F`
(`α > 0`, `β ≥ 0`, `γ > 0`, `δ ∈ ℝ`, `f ∈ C²(ℝ)`), with lifespan `t₀ = t₀(M) ∈ (0, 1]` independent
of the initial time `τ ≥ 0`:

1. **General Duhamel time-integration (FTC) for `γ ≥ 0`, `δ ∈ ℝ`**:
   - `TauCeti.integral_lowerOrder_pseudoParabolicSemigroup1D_eq_integral_deriv`: Bochner Fubini FTC
     in `W^{k,2}(ℝ)` for `∫_τ^t S_{k+2}(t - s) (v s) ds` when `v ∈ C⁰([τ, T]; W^{k+2,2}(ℝ))`.
2. **Parabolic `L²(τ, T; W^{4,2}(ℝ))` lifts and `W^{2,2}` time-integration (`γ > 0`)**:
   - `TauCeti.pseudoParabolicHomogLift1D`, `TauCeti.integral_norm_sq_pseudoParabolicHomogLift1D_le`,
     `TauCeti.lowerOrder_pseudoParabolicSemigroup1D_sub_eq_integral_homogLift`: `W^{4,2}` lift,
     `L²_t` trace bound, and `W^{2,2}` Bochner FTC for `S₃(t - τ) φ_τ` (`φ_τ ∈ W^{3,2}(ℝ)`).
   - `TauCeti.lowerOrder_pseudoParabolicDuhamel1DSmooth_eq_integral`: `W^{2,2}` Bochner FTC for
     `pseudoParabolicDuhamel1DSmooth` with forcing `G ∈ L²(τ, T; W^{0,2}(ℝ))`.
3. **Strong-solution regularity and unconditional local well-posedness for `γ > 0`**:
   - `TauCeti.pseudoParabolicParabolicStrongSol_of_mild`: upgrades any `C⁰([τ, T]; W^{3,2}(ℝ))`
     mild solution with `L²(τ, T; L²(ℝ))` forcing `F` to a strong solution `(φ, φ_t, φ4)` with
     `φ_t ∈ L²(τ, T; W^{2,2}(ℝ))`, `φ4 ∈ L²(τ, T; W^{4,2}(ℝ))` (`∂_x φ4 ∈ L²_t W^{3,2}`), Bochner
     FTC in `W^{2,2}(ℝ)`, and exact `W^{0,2}` and a.e. PDE equalities.
   - `TauCeti.existsUnique_pseudoParabolic_local`: complete unconditional local well-posedness for
     `γ > 0` with `τ`-independent lifespan `t₀ = t₀(M) ∈ (0, 1]`.

## Main declarations

* `TauCeti.integral_lowerOrder_pseudoParabolicSemigroup1D_eq_integral_deriv`
* `TauCeti.pseudoParabolicHomogLift1D`
* `TauCeti.integral_norm_sq_pseudoParabolicHomogLift1D_le`
* `TauCeti.lowerOrder_pseudoParabolicSemigroup1D_sub_eq_integral_homogLift`
* `TauCeti.lowerOrder_pseudoParabolicDuhamel1DSmooth_eq_integral`
* `TauCeti.pseudoParabolicParabolicStrongSol_of_mild`
* `TauCeti.existsUnique_pseudoParabolic_local`
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### 0. Shared Measure, Norm, and Sobolev Helpers -/

private lemma restrict_Ioc_le {τ t T : ℝ} (ht : t ≤ T) :
    volume.restrict (Set.Ioc τ t) ≤ volume.restrict (Set.Ioc τ T) :=
  Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl

private lemma ii_mono_right {E : Type*} [NormedAddCommGroup E] {τ t T : ℝ} (ht : t ∈ Set.Icc τ T)
    {f : ℝ → E} (hf : IntervalIntegrable f volume τ T) : IntervalIntegrable f volume τ t :=
  hf.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2))

private lemma intervalIntegrable_of_sq_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {φ : ℝ → E}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc a b)))
    (hφ2 : IntervalIntegrable (fun s ↦ ‖φ s‖ ^ 2) volume a b) :
    IntervalIntegrable φ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hφ2 ⊢
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  exact memLp_one_iff_integrable.mp
    (((memLp_two_iff_integrable_sq_norm hφ_meas).mpr hφ2).mono_exponent one_le_two)

private lemma norm_sq_wkp_succ_le_lowerOrder_add_deriv (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    ‖u‖ ^ 2 ≤ ‖Wkp.lowerOrder k u‖ ^ 2 + ‖wkpDeriv1D k u‖ ^ 2 := by
  rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u,
    ← norm_wkpIterDeriv1D_self_eq_norm_iteratedGradient k u,
    wkpIterDeriv1D_succ_apply k k le_rfl u]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_wkpIterDeriv1D_le k k le_rfl (wkpDeriv1D k u)) 2]

private lemma wkpLowerOrder1D_succ_eq (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpLowerOrder1D k (k + 1) (Nat.le_succ k) u = Wkp.lowerOrder k u :=
  wkpValue1D_injective k (by rw [wkpValue1D_wkpLowerOrder1D, wkpValue1D_lowerOrder])

private lemma wkpLowerOrder1D_zero_two_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    wkpLowerOrder1D 0 2 (by omega) u = Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u) :=
  wkpValue1D_injective 0 (by
    rw [wkpValue1D_wkpLowerOrder1D, wkpValue1D_lowerOrder, wkpValue1D_lowerOrder])

private lemma norm_wkp_sub_le_of_sq_add {k : ℕ} {τ t : ℝ} (ht : τ ≤ t)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ioc τ t)))
    (hlow_sq : IntervalIntegrable (fun s ↦ ‖Wkp.lowerOrder k (u s)‖ ^ 2) volume τ t)
    (hder_sq : IntervalIntegrable (fun s ↦ ‖wkpDeriv1D k (u s)‖ ^ 2) volume τ t) :
    IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume τ t ∧
      ∫ s in τ..t, ‖u s‖ ^ 2 ≤
        (∫ s in τ..t, ‖Wkp.lowerOrder k (u s)‖ ^ 2) + ∫ s in τ..t, ‖wkpDeriv1D k (u s)‖ ^ 2 := by
  have hsum_int := hlow_sq.add hder_sq
  have hu_sq : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume τ t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hsum_int).mono' (hu_meas.norm.pow 2)
        (.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact norm_sq_wkp_succ_le_lowerOrder_add_deriv k (u s)))
  refine ⟨hu_sq, ?_⟩
  rw [← intervalIntegral.integral_add hlow_sq hder_sq]
  exact intervalIntegral.integral_mono_on ht hu_sq hsum_int fun s _ ↦
    norm_sq_wkp_succ_le_lowerOrder_add_deriv k (u s)

private lemma memLp_two_Ioc_of_continuous {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (volume.restrict (Set.Ioc a b)) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (((by fun_prop : Continuous fun s ↦ ‖f s‖ ^ 2).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self)

private lemma intervalIntegrable_clm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hf_sq : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume a b) :
    IntervalIntegrable (fun s ↦ ‖L (f s)‖ ^ 2) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf_sq).const_mul (‖L‖ ^ 2)).mono'
      ((L.continuous.comp_aestronglyMeasurable hf_meas).norm.pow 2) (.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2))

private lemma intervalIntegrable_sq_add_le {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (hab : a ≤ b) {f g : ℝ → E}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hf_sq : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume a b)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)))
    (hg_sq : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume a b) :
    IntervalIntegrable (fun s ↦ ‖f s + g s‖ ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf_sq hg_sq ⊢
  refine ((hf_sq.const_mul 2).add (hg_sq.const_mul 2)).mono' ((hf_meas.add hg_meas).norm.pow 2)
    (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖f s + g s‖ ^ 2 ≤ 2 * ‖f s‖ ^ 2 + 2 * ‖g s‖ ^ 2
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f s) (g s)) 2,
    sq_nonneg (‖f s‖ - ‖g s‖)]

private lemma norm_integral_sub_le_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hf_sq : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume a b)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)))
    (hg_sq : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume a b) :
    ‖(∫ s in a..b, f s) - ∫ s in a..b, g s‖ ≤
      Real.sqrt (b - a) * Real.sqrt (∫ s in a..b, ‖f s - g s‖ ^ 2) := by
  have hdiff_sq : IntervalIntegrable (fun s ↦ ‖f s - g s‖ ^ 2) volume a b := by
    have hng : IntervalIntegrable (fun s ↦ ‖-g s‖ ^ 2) volume a b := by simpa using hg_sq
    simpa [sub_eq_add_neg] using intervalIntegrable_sq_add_le hab hf_meas hf_sq hg_meas.neg hng
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_of_sq_intervalIntegrable hab hf_meas hf_sq)
    (intervalIntegrable_of_sq_intervalIntegrable hab hg_meas hg_sq)]
  set μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let h : ℝ → E := fun s ↦ f s - g s
  have hmeas : AEStronglyMeasurable h μ := hf_meas.sub hg_meas
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ) (μ := μ))
    ((memLp_two_iff_integrable_sq_norm hmeas.norm).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hdiff_sq).congr
        (.of_forall fun _ ↦ by simp [h])))
  rw [show ∫ _ : ℝ, (1 : ℝ) ^ 2 ∂μ = b - a by simp [μ, Measure.real, Real.volume_Ioc, hab]] at hcs
  have hcs' : (∫ s in a..b, ‖f s - g s‖) ^ 2 ≤ (b - a) * ∫ s in a..b, ‖f s - g s‖ ^ 2 := by
    simpa only [one_mul, intervalIntegral.integral_of_le hab, h] using hcs
  have hnn_int : 0 ≤ ∫ s in a..b, ‖f s - g s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hsq : ‖∫ s in a..b, (f s - g s)‖ ^ 2 ≤
      (Real.sqrt (b - a) * Real.sqrt (∫ s in a..b, ‖f s - g s‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt hnn_int]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans hcs'
  nlinarith [norm_nonneg (∫ s in a..b, (f s - g s)),
    mul_nonneg (Real.sqrt_nonneg (b - a)) (Real.sqrt_nonneg (∫ s in a..b, ‖f s - g s‖ ^ 2))]

private lemma intervalIntegral_sq_mono_right {E : Type*} [NormedAddCommGroup E] {τ t T : ℝ}
    (ht : t ∈ Set.Icc τ T) {φ : ℝ → E}
    (hφ : IntervalIntegrable (fun s ↦ ‖φ s‖ ^ 2) volume τ T) :
    ∫ s in τ..t, ‖φ s‖ ^ 2 ≤ ∫ s in τ..T, ‖φ s‖ ^ 2 := by
  have hτT : τ ≤ T := ht.1.trans ht.2
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hτT]
  exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hφ)
    (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))

/-! ### 1. General Time-Integration (FTC) of the Duhamel Integral (`γ ≥ 0`, `δ ∈ ℝ`) -/

section GeneralFTC

variable {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β) {γ : ℝ} (hγ : 0 ≤ γ) (δ : ℝ)

private lemma lowerOrder_pseudoParabolicSemigroup1D_sub_eq_integral (k : ℕ) {a b : ℝ} (hab : a ≤ b)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    Wkp.lowerOrder k (Wkp.lowerOrder (k + 1)
        (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (b - a) u)) -
      Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) u) =
      ∫ r in a..b, pseudoParabolicGenerator1D α hα β γ δ k
        (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (r - a) u) := by
  let g : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k := fun r ↦
    Wkp.lowerOrder k (Wkp.lowerOrder (k + 1)
      (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (r - a) u))
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (((Wkp.lowerOrderL k).comp (Wkp.lowerOrderL (k + 1))).continuous.comp
      ((continuous_pseudoParabolicSemigroup1D_apply α hα β hβ γ hγ δ (k + 2) u).comp
        (continuous_id.sub (continuous_const (y := a))))).continuousOn.congr fun r _ ↦ by
      dsimp only [g, Function.comp_apply, Pi.sub_apply, id_eq]
      rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
  have hg_deriv : ∀ r ∈ Set.Ioo a b, HasDerivAt g (pseudoParabolicGenerator1D α hα β γ δ k
      (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (r - a) u)) r := fun r hr ↦ by
    simpa [g] using (hasDerivAt_lowerOrder_pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k u
      (sub_pos.mpr hr.1)).comp_sub_const r a
  have hg'_int : IntervalIntegrable (fun r ↦ pseudoParabolicGenerator1D α hα β γ δ k
      (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (r - a) u)) volume a b :=
    (((pseudoParabolicGenerator1D α hα β γ δ k).continuous.comp
      ((continuous_pseudoParabolicSemigroup1D_apply α hα β hβ γ hγ δ (k + 2) u).comp
        (continuous_id.sub continuous_const))).continuousOn).intervalIntegrable_of_Icc hab
  simpa [g] using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    hg_cont hg_deriv hg'_int).symm

/-- **Time-integration (FTC) of the general (`γ ≥ 0`, `δ ∈ ℝ`) Duhamel integral in `W^{k,2}(ℝ)`**:
for `v ∈ C⁰([τ, T]; W^{k+2,2}(ℝ))` and `t ∈ [τ, T]`,
`Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) (∫ s in τ..t, S_{k+2}(t - s) (v s)))` equals
`∫ r in τ..t, (A_k (∫ s in τ..r, S_{k+2}(r - s) (v s)) + lowerOrder k (lowerOrder (k+1) (v r)))`. -/
theorem integral_lowerOrder_pseudoParabolicSemigroup1D_eq_integral_deriv (k : ℕ) {τ T : ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)} (hv : ContinuousOn v (Set.Icc τ T))
    {t : ℝ} (ht : t ∈ Set.Icc τ T) :
    Wkp.lowerOrder k (Wkp.lowerOrder (k + 1)
        (∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (t - s) (v s))) =
      ∫ r in τ..t, (pseudoParabolicGenerator1D α hα β γ δ k
          (∫ s in τ..r, pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) (r - s) (v s)) +
        Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) (v r))) := by
  let S := pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2)
  let A := pseudoParabolicGenerator1D α hα β γ δ k
  let L : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
    (Wkp.lowerOrderL k).comp (Wkp.lowerOrderL (k + 1))
  have hL_apply (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
      L u = Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) u) := by
    rw [show L u = Wkp.lowerOrderL k (Wkp.lowerOrderL (k + 1) u) from rfl,
      Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
  let W : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) := fun r ↦ ∫ s in τ..r, S (r - s) (v s)
  have hW_cont : ContinuousOn W (Set.Icc τ T) :=
    continuousOn_integral_pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) hv
  have hAW_int : IntervalIntegrable (fun r ↦ A (W r)) volume τ t :=
    ((A.continuous.comp_continuousOn hW_cont).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hLv_int : IntervalIntegrable (fun r ↦ L (v r)) volume τ t :=
    ((L.continuous.comp_continuousOn hv).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  simp_rw [← hL_apply]
  rw [intervalIntegral.integral_add hAW_int hLv_int]
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ t)
  let Φ : ℝ × ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k := fun p ↦
    if p.2 ≤ p.1 then A (S (p.1 - p.2) (v p.2)) else 0
  have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioc τ t ×ˢ Set.Ioc τ t) :=
    Measure.prod_restrict (μ := volume) (ν := volume) (Set.Ioc τ t) (Set.Ioc τ t)
  have hΦ_meas : AEStronglyMeasurable Φ (μ.prod μ) := by
    have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦ A (S (p.1 - p.2) (v p.2)))
        (Set.Icc τ T ×ˢ Set.Icc τ T) :=
      (A.continuous.comp_continuousOn
        (continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ (k + 2) hv)).mono
        (Set.prod_mono_left (Set.subset_univ _))
    have hsub : Set.Ioc τ t ×ˢ Set.Ioc τ t ⊆ Set.Icc τ T ×ˢ Set.Icc τ T :=
      Set.prod_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
    have hsm_base : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ A (S (p.1 - p.2) (v p.2)))
        (μ.prod μ) := by
      rw [hprod_eq]
      exact (hcont_on.mono hsub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    rw [show Φ = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ A (S (p.1 - p.2) (v p.2))) by
      ext p; simp [Φ, Set.indicator]]
    exact hsm_base.indicator (measurableSet_le continuous_snd.measurable continuous_fst.measurable)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hΦ_int : Integrable Φ (μ.prod μ) := by
    have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    refine (integrable_const (‖A‖ * max B 0)).mono' hΦ_meas ?_
    rw [hprod_eq]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
    dsimp only [Φ]; split_ifs
    · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ (k + 2) _ _).trans
          ((hB p.2 ⟨hp.2.1.le, hp.2.2.trans ht.2⟩).trans (le_max_left _ _))) (norm_nonneg _))
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (le_max_right _ _)
  have hL : ∫ r in τ..t, A (W r) = ∫ r, (∫ s, Φ (r, s) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hS_int : IntervalIntegrable (fun s ↦ S (r - s) (v s)) volume τ r :=
      (((continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ (k + 2) hv).comp
        (f := fun s ↦ (r, s)) (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ ⟨Set.mem_univ r, hs⟩)).mono
        (Set.Icc_subset_Icc_right (hr.2.trans ht.2))).intervalIntegrable_of_Icc hr.1.le
    rw [← A.intervalIntegral_comp_comm hS_int, intervalIntegral.integral_of_le hr.1.le,
      show ∫ s in Set.Ioc τ r, A (S (r - s) (v s)) =
          ∫ s in Set.Ioc τ t, (Set.Ioc τ r).indicator (fun s ↦ A (S (r - s) (v s))) s by
        rw [setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hr.2)]]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [Φ, Set.indicator]; by_cases hsr : s ≤ r <;> simp [hsr, hs.1]
  have hR : ∫ s, (∫ r, Φ (r, s) ∂μ) ∂μ = ∫ s in τ..t, (L (S (t - s) (v s)) - L (v s)) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hset_eq : ∫ r in Set.Ioc τ t, Φ (r, s) = ∫ r in Set.Ioc s t, A (S (r - s) (v s)) := by
      rw [show ∫ r in Set.Ioc s t, A (S (r - s) (v s)) =
          ∫ r in Set.Ioc τ t, (Set.Ioc s t).indicator (fun r ↦ A (S (r - s) (v s))) r by
        rw [setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hs.1.le)]]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [volume.ae_ne s] with r hrs hr
      dsimp only [Φ, Set.indicator]
      by_cases hsr : s ≤ r
      · simp [hsr, lt_of_le_of_ne hsr hrs.symm, hr.2]
      · simp [hsr, show ¬(s < r ∧ r ≤ t) from fun h ↦ hsr h.1.le]
    rw [hset_eq, ← intervalIntegral.integral_of_le hs.2, hL_apply, hL_apply]
    exact (lowerOrder_pseudoParabolicSemigroup1D_sub_eq_integral hα hβ hγ δ k hs.2 (v s)).symm
  have hSt_cont : ContinuousOn (fun s ↦ S (t - s) (v s)) (Set.Icc τ t) :=
    ((continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ δ (k + 2) hv).comp
      (f := fun s ↦ (t, s)) (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨Set.mem_univ t, hs⟩)).mono (Set.Icc_subset_Icc_right ht.2)
  have hLSt_int : IntervalIntegrable (fun s ↦ L (S (t - s) (v s))) volume τ t :=
    (L.continuous.comp_continuousOn hSt_cont).intervalIntegrable_of_Icc ht.1
  rw [(hL.trans (integral_integral_swap hΦ_int)).trans hR,
    intervalIntegral.integral_sub hLSt_int hLv_int,
    sub_add_cancel, L.intervalIntegral_comp_comm (hSt_cont.intervalIntegrable_of_Icc ht.1)]

end GeneralFTC

/-! ### 2. Parabolic `W^{4,2}` Lifts and `W^{2,2}` Time-Integration (`γ > 0`) -/

section ParabolicLifts

variable (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 ≤ β) (γ : ℝ) (hγ : 0 < γ) (δ : ℝ)

/-- Canonical `W^{k+1,2}(ℝ)` smoothing lift of the homogeneous semigroup `S_k(t - τ) u` for `γ > 0`
(defined as `pseudoParabolicSemigroup1DSmooth ... k 1 (t - τ) ht u` for `t > τ` and `0` for
`t ≤ τ`). -/
def pseudoParabolicHomogLift1D (k : ℕ) (τ t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1) :=
  if ht : τ < t then
    pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k 1 (t - τ) (sub_pos.mpr ht) u
  else 0

theorem pseudoParabolicHomogLift1D_of_lt (k : ℕ) {τ t : ℝ} (ht : τ < t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u =
      pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k 1 (t - τ) (sub_pos.mpr ht) u := by
  simp [pseudoParabolicHomogLift1D, ht]

theorem pseudoParabolicHomogLift1D_sub (k : ℕ) (τ t : ℝ)
    (u v : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u -
        pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t v =
      pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t (u - v) := by
  by_cases ht : τ < t
  · simp [pseudoParabolicHomogLift1D, ht, map_sub]
  · simp [pseudoParabolicHomogLift1D, ht]

theorem lowerOrder_pseudoParabolicHomogLift1D (k : ℕ) {τ t : ℝ} (ht : τ < t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Wkp.lowerOrder k (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u) =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ k (t - τ) u := by
  rw [pseudoParabolicHomogLift1D_of_lt α hα β hβ γ hγ δ k ht u]
  exact lowerOrder_pseudoParabolicSemigroup1DSmooth_one α hα β hβ γ hγ δ k (t - τ)
    (sub_pos.mpr ht) u

theorem wkpDeriv1D_pseudoParabolicHomogLift1D (k : ℕ) {τ t : ℝ} (ht : τ < t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpDeriv1D k (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u) =
      pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k (t - τ) u := by
  rw [pseudoParabolicHomogLift1D_of_lt α hα β hβ γ hγ δ k ht u,
    pseudoParabolicSemigroup1DDeriv_of_pos α hα β hβ γ hγ δ k (sub_pos.mpr ht) u]

theorem pseudoParabolicHomogLift1D_of_lowerOrder (k : ℕ) {τ t : ℝ} (ht : τ < t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t (Wkp.lowerOrder k u) =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ (k + 1) (t - τ) u := by
  apply wkpValue1D_injective (k + 1)
  rw [← wkpValue1D_lowerOrder k, ← wkpValue1D_lowerOrder k,
    lowerOrder_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k ht,
    lowerOrder_pseudoParabolicSemigroup1D]

theorem continuousOn_pseudoParabolicHomogLift1D (k : ℕ) (τ : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ContinuousOn (fun t ↦ pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u) (Set.Ioi τ) := by
  have hc := (continuousOn_pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k 1 u).comp
    (f := fun t : ℝ ↦ t - τ) (continuous_id.sub continuous_const).continuousOn
    (fun t (ht : t ∈ Set.Ioi τ) ↦ sub_pos.mpr (Set.mem_Ioi.mp ht))
  exact hc.congr fun t (ht : t ∈ Set.Ioi τ) ↦ by
    have hlt : τ < t := Set.mem_Ioi.mp ht
    have hpos : 0 < t - τ := sub_pos.mpr hlt
    simp [pseudoParabolicHomogLift1D, hlt, hpos]

theorem aestronglyMeasurable_pseudoParabolicHomogLift1D (k : ℕ) (τ T : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    AEStronglyMeasurable (fun t ↦ pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u)
      (volume.restrict (Set.Ioc τ T)) :=
  ((continuousOn_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ u).mono
    (Set.Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioc

/-- **Shifted homogeneous `L²(τ, T; W^{k+1,2}(ℝ))` trace bound for `γ > 0`**:
for `τ ≤ T` and `u ∈ W^{k,2}(ℝ)`, both `‖∂_x (S_{k+1}(t - τ) u)‖_{W^{k,2}}²` and
`‖S_{k+1}(t - τ) u‖_{W^{k+1,2}}²` are interval integrable on `[τ, T]` with explicit bounds. -/
theorem integral_norm_sq_pseudoParabolicHomogLift1D_le (k : ℕ) {τ T : ℝ} (hτT : τ ≤ T)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    IntervalIntegrable (fun t ↦
        ‖wkpDeriv1D k (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u)‖ ^ 2) volume τ T ∧
      (∫ t in τ..T,
          ‖wkpDeriv1D k (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u)‖ ^ 2) ≤
        ((T - τ) + (1 + α) / (2 * γ)) * ‖u‖ ^ 2 ∧
      IntervalIntegrable (fun t ↦
        ‖pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u‖ ^ 2) volume τ T ∧
      (∫ t in τ..T, ‖pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u‖ ^ 2) ≤
        (2 * (T - τ) + (1 + α) / (2 * γ)) * ‖u‖ ^ 2 := by
  have hbase := integral_norm_sq_pseudoParabolicSemigroup1DDeriv_le α hα β hβ γ hγ δ k
    (sub_nonneg.mpr hτT) u
  have hshift_int : IntervalIntegrable (fun t ↦
      ‖pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k (t - τ) u‖ ^ 2) volume τ T := by
    simpa [sub_self] using hbase.1.comp_sub_right τ
  have hshift_eq : (∫ t in τ..T,
        ‖pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k (t - τ) u‖ ^ 2) =
      ∫ s in (0 : ℝ)..(T - τ),
        ‖pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k s u‖ ^ 2 := by
    simpa [sub_self] using intervalIntegral.integral_comp_sub_right
      (fun s ↦ ‖pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k s u‖ ^ 2) τ (a := τ) (b := T)
  have hder_ae : (fun t ↦ ‖wkpDeriv1D k (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u)‖ ^ 2)
      =ᵐ[volume.restrict (Set.Ioc τ T)]
      fun t ↦ ‖pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k (t - τ) u‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [wkpDeriv1D_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k ht.1 u]
  have hder_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hshift_int).congr hder_ae.symm)
  have hder_le : (∫ t in τ..T,
        ‖wkpDeriv1D k (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u)‖ ^ 2) ≤
      ((T - τ) + (1 + α) / (2 * γ)) * ‖u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hτT, integral_congr_ae hder_ae,
      ← intervalIntegral.integral_of_le hτT, hshift_eq]
    exact hbase.2
  have hlow_ae : (fun t ↦
        ‖Wkp.lowerOrder k (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u)‖ ^ 2)
      =ᵐ[volume.restrict (Set.Ioc τ T)]
      fun t ↦ ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ k (t - τ) u‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [lowerOrder_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k ht.1 u]
  have hS_sq_int : IntervalIntegrable (fun t ↦
      ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ k (t - τ) u‖ ^ 2) volume τ T :=
    ((((continuous_pseudoParabolicSemigroup1D_apply α hα β hβ γ hγ.le δ k u).comp
      (continuous_id.sub continuous_const)).norm.pow 2).intervalIntegrable τ T)
  have hlow_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hS_sq_int).congr hlow_ae.symm)
  have hlow_le : (∫ t in τ..T,
        ‖Wkp.lowerOrder k (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ t u)‖ ^ 2) ≤
      (T - τ) * ‖u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hτT, integral_congr_ae hlow_ae,
      ← intervalIntegral.integral_of_le hτT]
    simpa [intervalIntegral.integral_const, smul_eq_mul] using intervalIntegral.integral_mono_on hτT
      hS_sq_int (intervalIntegrable_const (c := ‖u‖ ^ 2)) fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ.le δ k (t - τ) u) 2
  obtain ⟨hfull_int, hfull_le⟩ := norm_wkp_sub_le_of_sq_add hτT
    (aestronglyMeasurable_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ k τ T u) hlow_int hder_int
  exact ⟨hder_int, hder_le, hfull_int, by linarith⟩

/-- **`W^{2,2}(ℝ)` Bochner FTC for the homogeneous semigroup `S₃(t - τ) u` (`u ∈ W^{3,2}(ℝ)`)**:
for `γ > 0` and `t ≥ τ`,
`Wkp.lowerOrder 2 (S₃(t - τ) u) - Wkp.lowerOrder 2 u =
  ∫ s in τ..t, A₂ (pseudoParabolicHomogLift1D ... 3 τ s u)`. -/
theorem lowerOrder_pseudoParabolicSemigroup1D_sub_eq_integral_homogLift {τ t : ℝ} (ht : τ ≤ t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 3) :
    Wkp.lowerOrder 2 (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ) u) -
        Wkp.lowerOrder 2 u =
      ∫ s in τ..t, pseudoParabolicGenerator1D α hα β γ δ 2
        (pseudoParabolicHomogLift1D α hα β hβ γ hγ δ 3 τ s u) := by
  let A := pseudoParabolicGenerator1D α hα β γ δ 2
  let S4 : Wkp (volume : Measure ℝ) ⊤ 2 3 → ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4 :=
    fun v s ↦ pseudoParabolicHomogLift1D α hα β hβ γ hγ δ 3 τ s v
  let uN : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 4 := fun n ↦ wkpFreqCutoff1D 3 1 (n : ℝ) u
  have huN_low (n : ℕ) : Wkp.lowerOrder 3 (uN n) = wkpFreqCutoff1D 3 0 (n : ℝ) u := by
    have h := wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := 3) (m₁ := 0) (k₂ := 3) (m₂ := 1)
      le_rfl (by omega) (n : ℝ) u
    rwa [wkpLowerOrder1D_self, wkpLowerOrder1D_succ_eq] at h
  have huN_tendsto : Tendsto (fun n : ℕ ↦ Wkp.lowerOrder 3 (uN n)) atTop (𝓝 u) := by
    simp_rw [huN_low]; exact (tendsto_wkpFreqCutoff1D_self 3 u).comp tendsto_natCast_atTop_atTop
  have hftc_n (n : ℕ) :
      Wkp.lowerOrder 2 (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ)
          (Wkp.lowerOrder 3 (uN n))) - Wkp.lowerOrder 2 (Wkp.lowerOrder 3 (uN n)) =
      ∫ s in τ..t, A (S4 (Wkp.lowerOrder 3 (uN n)) s) := by
    have h := lowerOrder_pseudoParabolicSemigroup1D_sub_eq_integral hα hβ hγ.le δ 2 ht (uN n)
    rw [lowerOrder_pseudoParabolicSemigroup1D] at h
    refine h.trans (by rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
                       refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
                       dsimp only [S4]
                       rw [pseudoParabolicHomogLift1D_of_lowerOrder α hα β hβ γ hγ δ 3 hs.1 (uN n)])
  have hLHS_lim : Tendsto (fun n : ℕ ↦
      Wkp.lowerOrder 2 (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ)
          (Wkp.lowerOrder 3 (uN n))) - Wkp.lowerOrder 2 (Wkp.lowerOrder 3 (uN n))) atTop
      (𝓝 (Wkp.lowerOrder 2 (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ) u) -
        Wkp.lowerOrder 2 u)) := by
    have hsub := (((Wkp.lowerOrderL 2).comp
      (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ))).continuous.tendsto u |>.comp
        huN_tendsto).sub (((Wkp.lowerOrderL 2).continuous.tendsto u).comp huN_tendsto)
    have hfun : (fun n : ℕ ↦ ((Wkp.lowerOrderL 2).comp
          (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ))) (Wkp.lowerOrder 3 (uN n)) -
          Wkp.lowerOrderL 2 (Wkp.lowerOrder 3 (uN n))) = fun n : ℕ ↦ Wkp.lowerOrder 2
          (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ) (Wkp.lowerOrder 3 (uN n))) -
          Wkp.lowerOrder 2 (Wkp.lowerOrder 3 (uN n)) := by
      ext n; rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
    have hlim : ((Wkp.lowerOrderL 2).comp
        (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ))) u - Wkp.lowerOrderL 2 u =
        Wkp.lowerOrder 2 (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ) u) -
          Wkp.lowerOrder 2 u := by
      rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
    exact hlim ▸ hfun ▸ hsub
  have hRHS_lim : Tendsto (fun n : ℕ ↦ ∫ s in τ..t, A (S4 (Wkp.lowerOrder 3 (uN n)) s))
      atTop (𝓝 (∫ s in τ..t, A (S4 u s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C : ℝ := ‖A‖ * Real.sqrt (t - τ) * Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ))
    have hbound (n : ℕ) :
        ‖(∫ s in τ..t, A (S4 (Wkp.lowerOrder 3 (uN n)) s)) - ∫ s in τ..t, A (S4 u s)‖ ≤
          C * ‖Wkp.lowerOrder 3 (uN n) - u‖ := by
      have hm_n := aestronglyMeasurable_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ 3 τ t
        (Wkp.lowerOrder 3 (uN n))
      have hm_u := aestronglyMeasurable_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ 3 τ t u
      have hsq_n := (integral_norm_sq_pseudoParabolicHomogLift1D_le α hα β hβ γ hγ δ 3 ht
        (Wkp.lowerOrder 3 (uN n))).2.2.1
      have hsq_u := (integral_norm_sq_pseudoParabolicHomogLift1D_le α hα β hβ γ hγ δ 3 ht u).2.2.1
      have hdiff_le := norm_integral_sub_le_sqrt ht
        (A.continuous.comp_aestronglyMeasurable hm_n) (intervalIntegrable_clm_sq A ht hm_n hsq_n)
        (A.continuous.comp_aestronglyMeasurable hm_u) (intervalIntegrable_clm_sq A ht hm_u hsq_u)
      have hdiff_int_le :
          ∫ s in τ..t, ‖A (S4 (Wkp.lowerOrder 3 (uN n)) s) - A (S4 u s)‖ ^ 2 ≤
            ‖A‖ ^ 2 * ((2 * (t - τ) + (1 + α) / (2 * γ)) * ‖Wkp.lowerOrder 3 (uN n) - u‖ ^ 2) := by
        have hsub_tr := integral_norm_sq_pseudoParabolicHomogLift1D_le α hα β hβ γ hγ δ 3 ht
          (Wkp.lowerOrder 3 (uN n) - u)
        have hAdiff_sq : IntervalIntegrable (fun s ↦
            ‖A (S4 (Wkp.lowerOrder 3 (uN n)) s) - A (S4 u s)‖ ^ 2) volume τ t := by
          have h2 : IntervalIntegrable (fun s ↦ ‖-A (S4 u s)‖ ^ 2) volume τ t := by
            simpa using intervalIntegrable_clm_sq A ht hm_u hsq_u
          simpa [sub_eq_add_neg] using intervalIntegrable_sq_add_le ht
            (A.continuous.comp_aestronglyMeasurable hm_n)
            (intervalIntegrable_clm_sq A ht hm_n hsq_n)
            (A.continuous.comp_aestronglyMeasurable hm_u).neg h2
        calc ∫ s in τ..t, ‖A (S4 (Wkp.lowerOrder 3 (uN n)) s) - A (S4 u s)‖ ^ 2
            ≤ ∫ s in τ..t, ‖A‖ ^ 2 * ‖S4 (Wkp.lowerOrder 3 (uN n) - u) s‖ ^ 2 :=
              intervalIntegral.integral_mono_on ht hAdiff_sq (hsub_tr.2.2.1.const_mul _)
                fun s _ ↦ by
                  rw [← map_sub, pseudoParabolicHomogLift1D_sub, ← mul_pow]
                  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
          _ = ‖A‖ ^ 2 * ∫ s in τ..t, ‖S4 (Wkp.lowerOrder 3 (uN n) - u) s‖ ^ 2 :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ ‖A‖ ^ 2 * ((2 * (t - τ) + (1 + α) / (2 * γ)) * ‖Wkp.lowerOrder 3 (uN n) - u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsub_tr.2.2.2 (sq_nonneg _)
      have hsqrt_le : Real.sqrt (∫ s in τ..t,
            ‖A (S4 (Wkp.lowerOrder 3 (uN n)) s) - A (S4 u s)‖ ^ 2) ≤
          ‖A‖ * Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ)) * ‖Wkp.lowerOrder 3 (uN n) - u‖ := by
        have hts : 0 ≤ t - τ := sub_nonneg.mpr ht
        refine (Real.sqrt_le_sqrt hdiff_int_le).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]; ring
      exact (hdiff_le.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))).trans_eq
        (by dsimp only [C]; ring)
    refine squeeze_zero (fun n ↦ norm_nonneg _) hbound ?_
    simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp huN_tendsto)
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n ↦ (hftc_n n).symm)

private lemma exists_continuous_wkp2_approx {τ T : ℝ} (hτT : τ ≤ T)
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ T)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ Gn : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2, Continuous Gn ∧
      ∫ s in τ..T, ‖G s - Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (Gn s))‖ ^ 2 ≤ ε ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  have hG_mem2 : MemLp G 2 μ := (memLp_two_iff_integrable_sq_norm hG_meas).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hG_sq)
  have hG_mem2' : MemLp G (ENNReal.ofReal 2) μ := by simpa using hG_mem2
  obtain ⟨H, _, hH_dist, hH_cont, _⟩ := hG_mem2'.exists_hasCompactSupport_integral_rpow_sub_le
    two_pos (ε := (ε / 2) ^ 2) (by positivity)
  have hlow_cut (R : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 0) :
      Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (wkpFreqCutoff1D 0 2 (R : ℝ) v)) =
        wkpFreqCutoff1D 0 0 (R : ℝ) v := by
    have h := wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := 0) (m₁ := 0) (k₂ := 0) (m₂ := 2)
      le_rfl (by omega) (R : ℝ) v
    rw [wkpLowerOrder1D_self, wkpLowerOrder1D_zero_two_eq] at h
    exact h
  have hcont_PR (R : ℕ) :
      Continuous fun s ↦
        Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (wkpFreqCutoff1D 0 2 (R : ℝ) (H s))) := by
    simp_rw [hlow_cut R]
    exact (wkpFreqCutoff1D 0 0 (R : ℝ)).continuous.comp hH_cont
  have hPR_tendsto : Tendsto (fun R : ℕ ↦
      ∫ s in τ..T, ‖H s - Wkp.lowerOrder 0 (Wkp.lowerOrder 1
        (wkpFreqCutoff1D 0 2 (R : ℝ) (H s)))‖ ^ 2) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _s in τ..T, (0 : ℝ) by simp]
    simp_rw [intervalIntegral.integral_of_le hτT, hlow_cut]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun s ↦ 4 * ‖H s‖ ^ 2)
      (fun R ↦ ((hH_cont.sub ((wkpFreqCutoff1D 0 0 (R : ℝ)).continuous.comp hH_cont)).norm.pow
        2).aestronglyMeasurable)
      (((by fun_prop : Continuous fun s ↦ 4 * ‖H s‖ ^ 2).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
      (fun R ↦ .of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖H s - wkpFreqCutoff1D 0 0 (R : ℝ) (H s)‖ ≤ 2 * ‖H s‖ :=
          (norm_sub_le _ _).trans (by linarith [norm_wkpFreqCutoff1D_self_le 0 (R : ℝ) (H s)])
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2])
      (.of_forall fun s ↦ by
        have hlim := tendsto_iff_norm_sub_tendsto_zero.mp
          ((tendsto_wkpFreqCutoff1D_self 0 (H s)).comp tendsto_natCast_atTop_atTop)
        have hpow : Tendsto (fun n : ℕ ↦ ‖H s - wkpFreqCutoff1D 0 0 (n : ℝ) (H s)‖ ^ 2)
            atTop (𝓝 (0 ^ 2)) := by
          refine (hlim.pow 2).congr fun n ↦ ?_
          simp only [Function.comp_apply, norm_sub_rev]
        simpa using hpow)
  obtain ⟨R, hR⟩ := (hPR_tendsto.eventually (gt_mem_nhds (by positivity : 0 < (ε / 2) ^ 2))).exists
  refine ⟨fun s ↦ wkpFreqCutoff1D 0 2 (R : ℝ) (H s),
    (wkpFreqCutoff1D 0 2 (R : ℝ)).continuous.comp hH_cont, ?_⟩
  have hH_dist' : ∫ s in τ..T, ‖G s - H s‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [intervalIntegral.integral_of_le hτT]; simpa [Real.rpow_two] using hH_dist
  have h_ii {f : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0} (hf : Continuous f) :
      IntervalIntegrable (fun s ↦ ‖G s - f s‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
      ((memLp_two_iff_integrable_sq_norm (hG_meas.sub hf.aestronglyMeasurable)).mp
        (hG_mem2.sub (memLp_two_Ioc_of_continuous hf)))
  have h2_int : IntervalIntegrable (fun s ↦ ‖H s -
      Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (wkpFreqCutoff1D 0 2 (R : ℝ) (H s)))‖ ^ 2) volume τ T :=
    ((hH_cont.sub (hcont_PR R)).norm.pow 2).intervalIntegrable τ T
  have htri : ∫ s in τ..T, ‖G s - Wkp.lowerOrder 0 (Wkp.lowerOrder 1
        (wkpFreqCutoff1D 0 2 (R : ℝ) (H s)))‖ ^ 2 ≤
      2 * (∫ s in τ..T, ‖G s - H s‖ ^ 2) +
      2 * (∫ s in τ..T, ‖H s - Wkp.lowerOrder 0 (Wkp.lowerOrder 1
        (wkpFreqCutoff1D 0 2 (R : ℝ) (H s)))‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((h_ii hH_cont).const_mul 2) (h2_int.const_mul 2)]
    refine intervalIntegral.integral_mono_on hτT (h_ii (hcont_PR R))
      (((h_ii hH_cont).const_mul 2).add (h2_int.const_mul 2)) fun s _ ↦ ?_
    have hsq' := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (G s) (H s)
      (Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (wkpFreqCutoff1D 0 2 (R : ℝ) (H s))))) 2
    nlinarith [sq_nonneg (‖G s - H s‖ -
      ‖H s - Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (wkpFreqCutoff1D 0 2 (R : ℝ) (H s)))‖)]
  linarith [hH_dist', hR.le]

/-- `L²(τ, T; W^{4,2}(ℝ))` bound on the difference lift `D4` for `diffG = G - Gn0`. -/
private lemma duhamel_diff_lift4_L2_bound {τ T : ℝ} (hτT : τ ≤ T)
    {diffG : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0}
    (hdiffG_meas : AEStronglyMeasurable diffG (volume.restrict (Set.Ioc τ T)))
    (hdiffG_sq : IntervalIntegrable (fun s ↦ ‖diffG s‖ ^ 2) volume τ T) :
    let C_R0 : ℝ := max 1 α⁻¹ * Real.sqrt ((0 + 3 : ℝ) * 2 ^ 0)
    let C_low : ℝ := (Real.sqrt 2 * C_R0) ^ 2 * (2 * (T - τ) + (1 + α) / (2 * γ)) * (T - τ)
    let C_der : ℝ := C_R0 ^ 2 * (2 * (T - τ) * (2 * (T - τ) + (1 + α) / (2 * γ)) +
      ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2))
    ∃ D4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4,
      AEStronglyMeasurable D4 (volume.restrict (Set.Ioc τ T)) ∧
      (∀ᵐ r ∂(volume.restrict (Set.Ioc τ T)),
        Wkp.lowerOrder 3 (D4 r) = pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r diffG) ∧
      IntervalIntegrable (fun r ↦ ‖D4 r‖ ^ 2) volume τ T ∧
      ∫ r in τ..T, ‖D4 r‖ ^ 2 ≤ (C_low + C_der) * ∫ s in τ..T, ‖diffG s‖ ^ 2 := by
  intro C_R0 C_low C_der
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  obtain ⟨D4, hD4_meas, hD4_low, hD4_der_int, hD4_der_le⟩ :=
    exists_pseudoParabolicDuhamel1D_lift4_and_L2_bound α hα β hβ γ hγ δ 0 hτT hdiffG_meas hdiffG_sq
  have hD4_low_int : IntervalIntegrable (fun r ↦ ‖Wkp.lowerOrder 3 (D4 r)‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
      (((((continuousOn_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 hdiffG_meas
        hdiffG_sq).norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).congr
        (hD4_low.mono fun r h ↦ by
          change ‖pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r diffG‖ ^ 2 =
            ‖Wkp.lowerOrder 3 (D4 r)‖ ^ 2
          rw [h]))
  have hD4_low_le : ∫ r in τ..T, ‖Wkp.lowerOrder 3 (D4 r)‖ ^ 2 ≤
      C_low * ∫ s in τ..T, ‖diffG s‖ ^ 2 := by
    have hts_nn : 0 ≤ T - τ := sub_nonneg.mpr hτT
    have hpt : ∀ᵐ r ∂μ, ‖Wkp.lowerOrder 3 (D4 r)‖ ^ 2 ≤
        (Real.sqrt 2 * C_R0) ^ 2 * (2 * (T - τ) + (1 + α) / (2 * γ)) *
          ∫ s in τ..T, ‖diffG s‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hD4_low] with r hr hlow
      rw [hlow]
      have h0 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_pseudoParabolicDuhamel1DSmooth_le α hα β hβ γ hγ δ 0 hr.1.le
          (hdiffG_meas.mono_measure (restrict_Ioc_le hr.2))
          (ii_mono_right ⟨hr.1.le, hr.2⟩ hdiffG_sq)) 2
      have h1 : ‖pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r diffG‖ ^ 2 ≤
          ((Real.sqrt 2 * C_R0) * Real.sqrt (2 * (r - τ) + (1 + α) / (2 * γ)) *
            Real.sqrt (∫ s in τ..r, ‖diffG s‖ ^ 2)) ^ 2 := by
        simpa only [C_R0, Nat.cast_zero] using h0
      have hr_nn : 0 ≤ r - τ := sub_nonneg.mpr hr.1.le
      have hG_nn : 0 ≤ ∫ s in τ..r, ‖diffG s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hr.1.le fun _ _ ↦ sq_nonneg _
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hG_nn] at h1
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (sq_nonneg _))
        (intervalIntegral_sq_mono_right ⟨hr.1.le, hr.2⟩ hdiffG_sq) hG_nn (by positivity))
    rw [intervalIntegral.integral_of_le hτT]
    refine (integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hD4_low_int)
      (integrable_const _) hpt).trans_eq ?_
    rw [integral_const, smul_eq_mul]
    simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal hts_nn, C_low]; ring
  obtain ⟨hD4_sq_int, hD4_sq_le⟩ :=
    norm_wkp_sub_le_of_sq_add hτT hD4_meas hD4_low_int hD4_der_int
  have hD4_der_le' : ∫ r in τ..T, ‖wkpDeriv1D 3 (D4 r)‖ ^ 2 ≤
      C_der * ∫ s in τ..T, ‖diffG s‖ ^ 2 := by
    simpa only [C_der, C_R0, Nat.cast_zero] using hD4_der_le
  refine ⟨D4, hD4_meas, hD4_low, hD4_sq_int, ?_⟩
  have hdist : (C_low + C_der) * ∫ s in τ..T, ‖diffG s‖ ^ 2 =
      C_low * (∫ s in τ..T, ‖diffG s‖ ^ 2) + C_der * (∫ s in τ..T, ‖diffG s‖ ^ 2) := by ring
  linarith [hD4_sq_le, hD4_low_le, hD4_der_le']

/-- Bound on the RHS integral error in `lowerOrder_pseudoParabolicDuhamel1DSmooth_eq_integral`. -/
private lemma duhamel_approx_rhs_sub_le {τ T t : ℝ} (ht : t ∈ Set.Icc τ T)
    {G Gn0 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ T)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ T)
    (hGn0_cont : Continuous Gn0)
    (hdiff_sq : IntervalIntegrable (fun s ↦ ‖G s - Gn0 s‖ ^ 2) volume τ T)
    {W4 W4n : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4}
    (hW4_meas : AEStronglyMeasurable W4 (volume.restrict (Set.Ioc τ T)))
    (hW4_sq : IntervalIntegrable (fun r ↦ ‖W4 r‖ ^ 2) volume τ T)
    (hW4_low : ∀ᵐ r ∂(volume.restrict (Set.Ioc τ T)),
      Wkp.lowerOrder 3 (W4 r) = pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r G)
    (hW4n_cont : ContinuousOn W4n (Set.Icc τ T))
    (hW4n_low : ∀ r ∈ Set.Icc τ T,
      Wkp.lowerOrder 3 (W4n r) = pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r Gn0)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∫ s in τ..T, ‖G s - Gn0 s‖ ^ 2 ≤ ε ^ 2) :
    let A := pseudoParabolicGenerator1D α hα β γ δ 2
    let C_R0 : ℝ := max 1 α⁻¹ * Real.sqrt ((0 + 3 : ℝ) * 2 ^ 0)
    let C_low : ℝ := (Real.sqrt 2 * C_R0) ^ 2 * (2 * (T - τ) + (1 + α) / (2 * γ)) * (T - τ)
    let C_der : ℝ := C_R0 ^ 2 * (2 * (T - τ) * (2 * (T - τ) + (1 + α) / (2 * γ)) +
      ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2))
    ‖(∫ r in τ..t, (A (W4n r) + helmholtzResolvent1D α hα 0 (Gn0 r))) -
      ∫ r in τ..t, (A (W4 r) + helmholtzResolvent1D α hα 0 (G r))‖ ≤
      Real.sqrt (t - τ) *
        (‖A‖ * Real.sqrt (C_low + C_der) + ‖helmholtzResolvent1D α hα 0‖) * ε := by
  intro A C_R0 C_low C_der
  have hτT : τ ≤ T := ht.1.trans ht.2
  have hts_nn : 0 ≤ T - τ := sub_nonneg.mpr hτT
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  have hAW4_meas := A.continuous.comp_aestronglyMeasurable hW4_meas
  have hAW4_sq := intervalIntegrable_clm_sq A hτT hW4_meas hW4_sq
  have hRG_meas := (helmholtzResolvent1D α hα 0).continuous.comp_aestronglyMeasurable hG_meas
  have hRG_sq := intervalIntegrable_clm_sq (helmholtzResolvent1D α hα 0) hτT hG_meas hG_sq
  have hAW4n_int : IntervalIntegrable (fun r ↦ A (W4n r)) volume τ t :=
    ((A.continuous.comp_continuousOn hW4n_cont).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hRGn_int : IntervalIntegrable (fun r ↦ helmholtzResolvent1D α hα 0 (Gn0 r)) volume τ t :=
    ((helmholtzResolvent1D α hα 0).continuous.comp hGn0_cont).intervalIntegrable τ t
  rw [intervalIntegral.integral_add hAW4n_int hRGn_int, intervalIntegral.integral_add
      (intervalIntegrable_of_sq_intervalIntegrable ht.1
        (hAW4_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hAW4_sq))
      (intervalIntegrable_of_sq_intervalIntegrable ht.1
        (hRG_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hRG_sq))]
  have hsplit : ((∫ r in τ..t, A (W4n r)) + ∫ r in τ..t, helmholtzResolvent1D α hα 0 (Gn0 r)) -
      ((∫ r in τ..t, A (W4 r)) + ∫ r in τ..t, helmholtzResolvent1D α hα 0 (G r)) =
      ((∫ r in τ..t, A (W4n r)) - ∫ r in τ..t, A (W4 r)) +
      ((∫ r in τ..t, helmholtzResolvent1D α hα 0 (Gn0 r)) -
        ∫ r in τ..t, helmholtzResolvent1D α hα 0 (G r)) := by abel
  rw [hsplit]
  let diffG : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 := fun s ↦ G s - Gn0 s
  have hdiffG_meas : AEStronglyMeasurable diffG μ := hG_meas.sub hGn0_cont.aestronglyMeasurable
  obtain ⟨D4, hD4_meas, hD4_low, hD4_sq_int, hD4_le⟩ :=
    duhamel_diff_lift4_L2_bound α hα β hβ γ hγ δ hτT hdiffG_meas hdiff_sq
  have hD4_eq : ∀ᵐ r ∂μ, W4 r - W4n r = D4 r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hW4_low, hD4_low] with r hr h1 h2
    apply wkpValue1D_injective 4
    rw [← wkpValue1D_lowerOrder 3, ← wkpValue1D_lowerOrder 3, ← Wkp.lowerOrderL_apply,
      map_sub, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply, h1, hW4n_low r ⟨hr.1.le, hr.2⟩,
      h2, pseudoParabolicDuhamel1DSmooth_sub α hα β hβ γ hγ δ 0 hr.1.le
        (hG_meas.mono_measure (restrict_Ioc_le hr.2)) (ii_mono_right ⟨hr.1.le, hr.2⟩ hG_sq)
        hGn0_cont.aestronglyMeasurable ((hGn0_cont.norm.pow 2).intervalIntegrable τ r)]
  have hC_nn : 0 ≤ C_low + C_der := by positivity
  have hD4_total : ∫ r in τ..T, ‖D4 r‖ ^ 2 ≤ (C_low + C_der) * ε ^ 2 :=
    hD4_le.trans (mul_le_mul_of_nonneg_left hdist hC_nn)
  have hterm1 : ‖(∫ r in τ..t, A (W4n r)) - ∫ r in τ..t, A (W4 r)‖ ≤
      Real.sqrt (t - τ) * (‖A‖ * Real.sqrt (C_low + C_der)) * ε := by
    have hAW4n_sq : IntervalIntegrable (fun r ↦ ‖A (W4n r)‖ ^ 2) volume τ t :=
      (((A.continuous.comp_continuousOn hW4n_cont).norm.pow 2).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h1 := norm_integral_sub_le_sqrt ht.1
      (((A.continuous.comp_continuousOn hW4n_cont).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) le_rfl))
      hAW4n_sq (hAW4_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hAW4_sq)
    have hsq_le : ∫ r in τ..t, ‖A (W4n r) - A (W4 r)‖ ^ 2 ≤
        ‖A‖ ^ 2 * ((C_low + C_der) * ε ^ 2) := by
      have hsub_ae : (fun r ↦ ‖A (W4n r) - A (W4 r)‖ ^ 2) =ᵐ[volume.restrict (Set.Ioc τ t)]
          fun r ↦ ‖A (D4 r)‖ ^ 2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2)
          hD4_eq] with r hr
        rw [norm_sub_rev, ← map_sub, hr]
      have hAD4_sq_T := intervalIntegrable_clm_sq A hτT hD4_meas hD4_sq_int
      rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae hsub_ae,
        ← intervalIntegral.integral_of_le ht.1]
      have hleA : ∫ r in τ..T, ‖A (D4 r)‖ ^ 2 ≤ ‖A‖ ^ 2 * ∫ r in τ..T, ‖D4 r‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hτT hAD4_sq_T (hD4_sq_int.const_mul _) fun r _ ↦ by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
      exact ((intervalIntegral_sq_mono_right ht hAD4_sq_T).trans hleA).trans
        (mul_le_mul_of_nonneg_left hD4_total (sq_nonneg _))
    have hsqrt := (Real.sqrt_le_sqrt hsq_le).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul hC_nn,
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε])
    exact (h1.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hterm2 : ‖(∫ r in τ..t, helmholtzResolvent1D α hα 0 (Gn0 r)) -
        ∫ r in τ..t, helmholtzResolvent1D α hα 0 (G r)‖ ≤
      Real.sqrt (t - τ) * ‖helmholtzResolvent1D α hα 0‖ * ε := by
    have h1 := norm_integral_sub_le_sqrt ht.1
      ((helmholtzResolvent1D α hα 0).continuous.comp hGn0_cont).aestronglyMeasurable
      ((((helmholtzResolvent1D α hα 0).continuous.comp hGn0_cont).norm.pow
        2).intervalIntegrable τ t)
      (hRG_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hRG_sq)
    have hsq_le : ∫ r in τ..t,
        ‖helmholtzResolvent1D α hα 0 (Gn0 r) - helmholtzResolvent1D α hα 0 (G r)‖ ^ 2 ≤
        ‖helmholtzResolvent1D α hα 0‖ ^ 2 * ε ^ 2 := by
      have hdiff_t := ii_mono_right ht hdiff_sq
      have hRdiff_sq : IntervalIntegrable (fun r ↦
          ‖helmholtzResolvent1D α hα 0 (Gn0 r) - helmholtzResolvent1D α hα 0 (G r)‖ ^ 2)
          volume τ t := by
        have h := intervalIntegrable_clm_sq (helmholtzResolvent1D α hα 0) ht.1
          (hdiffG_meas.mono_measure (restrict_Ioc_le ht.2)) hdiff_t
        have heq : (fun r ↦ ‖helmholtzResolvent1D α hα 0 (diffG r)‖ ^ 2) =
            fun r ↦ ‖helmholtzResolvent1D α hα 0 (Gn0 r) -
              helmholtzResolvent1D α hα 0 (G r)‖ ^ 2 := by
          ext r; dsimp only [diffG]; rw [map_sub, norm_sub_rev]
        exact heq ▸ h
      have hle1 : ∫ r in τ..t,
          ‖helmholtzResolvent1D α hα 0 (Gn0 r) - helmholtzResolvent1D α hα 0 (G r)‖ ^ 2 ≤
          ‖helmholtzResolvent1D α hα 0‖ ^ 2 * ∫ r in τ..t, ‖G r - Gn0 r‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on ht.1 hRdiff_sq (hdiff_t.const_mul _) fun r _ ↦ by
          rw [norm_sub_rev, ← map_sub, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((helmholtzResolvent1D α hα 0).le_opNorm _) 2
      exact hle1.trans (mul_le_mul_of_nonneg_left
        ((intervalIntegral_sq_mono_right ht hdiff_sq).trans hdist) (sq_nonneg _))
    have hsqrt := (Real.sqrt_le_sqrt hsq_le).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε])
    exact (h1.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))).trans_eq (by ring)
  exact (norm_add_le _ _).trans (by
    have hsum : Real.sqrt (t - τ) * (‖A‖ * Real.sqrt (C_low + C_der)) * ε +
        Real.sqrt (t - τ) * ‖helmholtzResolvent1D α hα 0‖ * ε =
        Real.sqrt (t - τ) * (‖A‖ * Real.sqrt (C_low + C_der) +
          ‖helmholtzResolvent1D α hα 0‖) * ε := by ring
    linarith)

/-- **`W^{2,2}(ℝ)` Bochner FTC for the parabolic Duhamel lift (`γ > 0`)**:
given `G ∈ L²(τ, T; W^{0,2}(ℝ))` and any a.e. `W^{4,2}(ℝ)` lift `W4` of
`pseudoParabolicDuhamel1DSmooth ... 0 τ · G` with `∂_x W4 ∈ L²(τ, T; W^{3,2}(ℝ))`, for every
`t ∈ [τ, T]`,
`Wkp.lowerOrder 2 (pseudoParabolicDuhamel1DSmooth ... 0 τ t G) =
  ∫ r in τ..t, (pseudoParabolicGenerator1D ... 2 (W4 r) + helmholtzResolvent1D α hα 0 (G r))`. -/
theorem lowerOrder_pseudoParabolicDuhamel1DSmooth_eq_integral {τ T : ℝ}
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc τ T)))
    (hG_sq : IntervalIntegrable (fun s ↦ ‖G s‖ ^ 2) volume τ T)
    {W4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4}
    (hW4_meas : AEStronglyMeasurable W4 (volume.restrict (Set.Ioc τ T)))
    (hW4_low : ∀ᵐ r ∂(volume.restrict (Set.Ioc τ T)),
      Wkp.lowerOrder 3 (W4 r) = pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r G)
    (hW4_der_sq : IntervalIntegrable (fun r ↦ ‖wkpDeriv1D 3 (W4 r)‖ ^ 2) volume τ T)
    {t : ℝ} (ht : t ∈ Set.Icc τ T) :
    Wkp.lowerOrder 2 (pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t G) =
      ∫ r in τ..t, (pseudoParabolicGenerator1D α hα β γ δ 2 (W4 r) +
        helmholtzResolvent1D α hα 0 (G r)) := by
  have hτT : τ ≤ T := ht.1.trans ht.2
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  let A := pseudoParabolicGenerator1D α hα β γ δ 2
  let W3 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 :=
    fun r ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r G
  have hW3_cont : ContinuousOn W3 (Set.Icc τ T) :=
    continuousOn_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 hG_meas hG_sq
  have hW4_low_sq : IntervalIntegrable (fun r ↦ ‖Wkp.lowerOrder 3 (W4 r)‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
      ((((hW3_cont.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).congr
        (hW4_low.mono fun r h ↦ by change ‖W3 r‖ ^ 2 = ‖Wkp.lowerOrder 3 (W4 r)‖ ^ 2; rw [h]))
  have hW4_sq := (norm_wkp_sub_le_of_sq_add hτT hW4_meas hW4_low_sq hW4_der_sq).1
  have hG_mem2 : MemLp G 2 μ := (memLp_two_iff_integrable_sq_norm hG_meas).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hG_sq)
  choose Gn hGn_cont hGn_dist using fun n : ℕ ↦
    exists_continuous_wkp2_approx hτT hG_meas hG_sq (ε := (n + 1 : ℝ)⁻¹) (by positivity)
  let Gn0 : ℕ → ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 :=
    fun n s ↦ Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (Gn n s))
  let W4n : ℕ → ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4 := fun n r ↦
    ∫ s in τ..r, pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 4 (r - s)
      (helmholtzResolvent1D α hα 2 (Gn n s))
  have hGn0_cont (n : ℕ) : Continuous (Gn0 n) := by
    have hc := ((Wkp.lowerOrderL 0).comp (Wkp.lowerOrderL 1)).continuous.comp (hGn_cont n)
    have heq : (fun s ↦ ((Wkp.lowerOrderL 0).comp (Wkp.lowerOrderL 1)) (Gn n s)) = Gn0 n := by
      ext s; rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
    exact heq ▸ hc
  have hRGn_cont (n : ℕ) : Continuous fun s ↦ helmholtzResolvent1D α hα 2 (Gn n s) :=
    (helmholtzResolvent1D α hα 2).continuous.comp (hGn_cont n)
  have hW4n_cont (n : ℕ) : ContinuousOn (W4n n) (Set.Icc τ T) :=
    continuousOn_integral_pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 4
      (hRGn_cont n).continuousOn
  have hW4n_low (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc τ T) :
      Wkp.lowerOrder 3 (W4n n r) =
        pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r (Gn0 n) := by
    have hlow2 : Wkp.lowerOrder 2 (Wkp.lowerOrder 3 (W4n n r)) =
        pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ 0 τ r (Gn0 n) := by
      let L24 : Wkp (volume : Measure ℝ) ⊤ 2 4 →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 2 :=
        (Wkp.lowerOrderL 2).comp (Wkp.lowerOrderL 3)
      have hL24 (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
          L24 u = Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u) := by
        rw [show L24 u = Wkp.lowerOrderL 2 (Wkp.lowerOrderL 3 u) from rfl,
          Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
      have hint : IntervalIntegrable (fun s ↦
          pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 4 (r - s)
            (helmholtzResolvent1D α hα 2 (Gn n s))) volume τ r :=
        ((continuousOn_pseudoParabolicDuhamel1D_integrand α hα β hβ γ hγ.le δ 2 r
          (hGn_cont n).continuousOn).mono
          (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
      rw [pseudoParabolicDuhamel1D_def, ← hL24, ← L24.intervalIntegral_comp_comm hint]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hL24, lowerOrder_pseudoParabolicSemigroup1D, lowerOrder_pseudoParabolicSemigroup1D,
        lowerOrder_helmholtzResolvent1D, lowerOrder_helmholtzResolvent1D]
    have hlow_sm := lowerOrder_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 hr.1
      (hGn0_cont n).aestronglyMeasurable (((hGn0_cont n).norm.pow 2).intervalIntegrable τ r)
    exact wkpValue1D_injective 3 (by
      rw [← wkpValue1D_lowerOrder 2, ← wkpValue1D_lowerOrder 2, hlow2, hlow_sm])
  have hftc_n (n : ℕ) :
      Wkp.lowerOrder 2 (pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t (Gn0 n)) =
        ∫ r in τ..t, (A (W4n n r) + helmholtzResolvent1D α hα 0 (Gn0 n r)) := by
    rw [← hW4n_low n t ht]
    refine (integral_lowerOrder_pseudoParabolicSemigroup1D_eq_integral_deriv hα hβ hγ.le δ 2
      (hRGn_cont n).continuousOn ht).trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
    congr 1; rw [lowerOrder_helmholtzResolvent1D, lowerOrder_helmholtzResolvent1D]
  have hdiff_sq_int (n : ℕ) : IntervalIntegrable (fun s ↦ ‖G s - Gn0 n s‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
      ((memLp_two_iff_integrable_sq_norm (hG_meas.sub (hGn0_cont n).aestronglyMeasurable)).mp
        (hG_mem2.sub (memLp_two_Ioc_of_continuous (hGn0_cont n))))
  have hinv_lim : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  set C_R0 : ℝ := max 1 α⁻¹ * Real.sqrt ((0 + 3 : ℝ) * 2 ^ 0)
  have hLHS_lim : Tendsto (fun n : ℕ ↦
      Wkp.lowerOrder 2 (pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t (Gn0 n)))
      atTop (𝓝 (Wkp.lowerOrder 2 (W3 t))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C3 : ℝ := (Real.sqrt 2 * C_R0) * Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ))
    have hbd (n : ℕ) :
        ‖Wkp.lowerOrder 2 (pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t (Gn0 n)) -
          Wkp.lowerOrder 2 (W3 t)‖ ≤ C3 * (n + 1 : ℝ)⁻¹ := by
      rw [← Wkp.lowerOrderL_apply, ← Wkp.lowerOrderL_apply, ← map_sub, Wkp.lowerOrderL_apply]
      refine (Wkp.norm_lowerOrder_le 2 _).trans ?_
      rw [norm_sub_rev, pseudoParabolicDuhamel1DSmooth_sub α hα β hβ γ hγ δ 0 ht.1
        (hG_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hG_sq)
        (hGn0_cont n).aestronglyMeasurable (((hGn0_cont n).norm.pow 2).intervalIntegrable τ t)]
      let diffG : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 := fun s ↦ G s - Gn0 n s
      have hdiff_meas : AEStronglyMeasurable diffG (volume.restrict (Set.Ioc τ t)) :=
        (hG_meas.sub (hGn0_cont n).aestronglyMeasurable).mono_measure (restrict_Ioc_le ht.2)
      have h1 : ‖pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t diffG‖ ≤
          C3 * Real.sqrt (∫ s in τ..t, ‖G s - Gn0 n s‖ ^ 2) := by
        simpa only [C3, C_R0, Nat.cast_zero] using norm_pseudoParabolicDuhamel1DSmooth_le
          α hα β hβ γ hγ δ 0 ht.1 hdiff_meas (ii_mono_right ht (hdiff_sq_int n))
      have hmono := (intervalIntegral_sq_mono_right ht (hdiff_sq_int n)).trans (hGn_dist n)
      refine h1.trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hmono).trans_eq (Real.sqrt_sq (by positivity))) ?_)
      have : 0 ≤ t - τ := sub_nonneg.mpr ht.1
      dsimp only [C3, C_R0]; positivity
    refine squeeze_zero (fun n ↦ norm_nonneg _) hbd ?_
    simpa [mul_zero] using (tendsto_const_nhds (x := C3)).mul hinv_lim
  have hRHS_lim : Tendsto (fun n : ℕ ↦
      ∫ r in τ..t, (A (W4n n r) + helmholtzResolvent1D α hα 0 (Gn0 n r)))
      atTop (𝓝 (∫ r in τ..t, (A (W4 r) + helmholtzResolvent1D α hα 0 (G r)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦
      duhamel_approx_rhs_sub_le α hα β hβ γ hγ δ ht hG_meas hG_sq (hGn0_cont n) (hdiff_sq_int n)
        hW4_meas hW4_sq hW4_low (hW4n_cont n) (hW4n_low n) (by positivity) (hGn_dist n)) ?_
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt (t - τ) *
      (‖A‖ * Real.sqrt (((Real.sqrt 2 * (max 1 α⁻¹ * Real.sqrt ((0 + 3 : ℝ) * 2 ^ 0))) ^ 2 *
        (2 * (T - τ) + (1 + α) / (2 * γ)) * (T - τ)) +
        ((max 1 α⁻¹ * Real.sqrt ((0 + 3 : ℝ) * 2 ^ 0)) ^ 2 *
          (2 * (T - τ) * (2 * (T - τ) + (1 + α) / (2 * γ)) +
            ((T - τ) ^ 2 + ((1 + α) / γ) ^ 2)))) + ‖helmholtzResolvent1D α hα 0‖))).mul hinv_lim
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n ↦ (hftc_n n).symm)

end ParabolicLifts

/-! ### 3. Strong-Solution Regularity and Unconditional Local Well-Posedness (`γ > 0`) -/

section ParabolicStrong

variable {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β) {γ : ℝ} (hγ : 0 < γ) (δ : ℝ)

private lemma continuousOn_lowerOrder_loc {k : ℕ} {S : Set ℝ}
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)} (hφ : ContinuousOn φ S) :
    ContinuousOn (fun s ↦ Wkp.lowerOrder k (φ s)) S :=
  ((Wkp.lowerOrderL k).continuous.comp_continuousOn hφ).congr fun s _ ↦
    (Wkp.lowerOrderL_apply k (φ s)).symm

private lemma continuousOn_nemytskiiH2_comp_loc {τ T : ℝ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {U : ℝ → ℝ → ℝ} {M_U M_U' M_U'' : ℝ} {gU : ℝ → ℝ}
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hφ : ContinuousOn φ (Set.Icc τ T)) :
    ContinuousOn (fun s ↦
      nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
        (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (φ s)) (Set.Icc τ T) :=
  (continuous_nemytskiiH2_uncurry (X := ℝ) hf hU hMU hMU' hMU'' hgU hU'_dom
    hU_cont hU'_cont hU''_cont).comp_continuousOn (continuousOn_id.prodMk hφ)

private lemma pde_ae_of_helmholtzOp1D_zero {φ : Wkp (volume : Measure ℝ) ⊤ 2 3}
    {φ_t : Wkp (volume : Measure ℝ) ⊤ 2 2} {φ4 : Wkp (volume : Measure ℝ) ⊤ 2 4}
    {G0 : Wkp (volume : Measure ℝ) ⊤ 2 0}
    (hφ4_eq : wkpLowerOrder1D 3 4 (by omega) φ4 = φ)
    (hhelm : helmholtzOp1D α 0 φ_t =
      β • wkpDeriv1D 0 (wkpDeriv1D 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 φ4))) -
        δ • wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (Wkp.lowerOrder 3 φ4))) -
        γ • wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (wkpDeriv1D 3 φ4))) + G0) :
    (fun x : ℝ ↦
      wkpValue1D 2 φ_t x - α * wkpIterDeriv1D 2 2 le_rfl φ_t x -
        β * wkpIterDeriv1D 2 3 (by omega) φ x +
        δ * wkpIterDeriv1D 3 3 le_rfl φ x +
        γ * wkpIterDeriv1D 4 4 le_rfl φ4 x) =ᵐ[volume] wkpValue1D 0 G0 := by
  have hlow3 : Wkp.lowerOrder 3 φ4 = φ := by rw [← wkpLowerOrder1D_succ_eq 3, hφ4_eq]
  have hd2 : wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 φ4)))) =
      wkpIterDeriv1D 2 3 (by omega) φ := by
    rw [hlow3, ← wkpIterDeriv1D_zero 0 le_rfl, ← wkpIterDeriv1D_succ_apply 0 0 le_rfl,
      ← wkpIterDeriv1D_succ_apply 1 1 le_rfl, wkpIterDeriv1D_lowerOrder]
  have hd3 : wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (Wkp.lowerOrder 3 φ4)))) =
      wkpIterDeriv1D 3 3 le_rfl φ := by
    rw [hlow3, ← wkpIterDeriv1D_zero 0 le_rfl, ← wkpIterDeriv1D_succ_apply 0 0 le_rfl,
      ← wkpIterDeriv1D_succ_apply 1 1 le_rfl, ← wkpIterDeriv1D_succ_apply 2 2 le_rfl]
  have hd4 : wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (wkpDeriv1D 3 φ4)))) =
      wkpIterDeriv1D 4 4 le_rfl φ4 := by
    rw [← wkpIterDeriv1D_zero 0 le_rfl, ← wkpIterDeriv1D_succ_apply 0 0 le_rfl,
      ← wkpIterDeriv1D_succ_apply 1 1 le_rfl, ← wkpIterDeriv1D_succ_apply 2 2 le_rfl,
      ← wkpIterDeriv1D_succ_apply 3 3 le_rfl]
  have hval := congrArg (wkpValue1D 0) hhelm
  rw [helmholtzOp1D_apply, map_sub, map_smul, wkpValue1D_lowerOrder, wkpValue1D_lowerOrder,
    map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hd2, hd3, hd4] at hval
  have hdt2 : wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 φ_t)) = wkpIterDeriv1D 2 2 le_rfl φ_t := by
    rw [← wkpIterDeriv1D_zero 0 le_rfl, ← wkpIterDeriv1D_succ_apply 0 0 le_rfl,
      ← wkpIterDeriv1D_succ_apply 1 1 le_rfl]
  rw [hdt2] at hval
  set t0 := wkpValue1D 2 φ_t
  set t2 := wkpIterDeriv1D 2 2 le_rfl φ_t
  set d2 := wkpIterDeriv1D 2 3 (by omega) φ
  set d3 := wkpIterDeriv1D 3 3 le_rfl φ
  set d4 := wkpIterDeriv1D 4 4 le_rfl φ4
  filter_upwards [Lp.coeFn_sub t0 (α • t2), Lp.coeFn_smul α t2,
    Lp.coeFn_add (β • d2 - δ • d3 - γ • d4) (wkpValue1D 0 G0),
    Lp.coeFn_sub (β • d2 - δ • d3) (γ • d4), Lp.coeFn_sub (β • d2) (δ • d3),
    Lp.coeFn_smul β d2, Lp.coeFn_smul δ d3, Lp.coeFn_smul γ d4,
    EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 volume ↦ (z : ℝ → ℝ)) hval)]
    with x hs0 hmα ha1 hs1 hs2 hmβ hmδ hmγ heq
  have hL : (t0 - α • t2) x = t0 x - α * t2 x := by
    rw [hs0, Pi.sub_apply, hmα, Pi.smul_apply, smul_eq_mul]
  have hR : (β • d2 - δ • d3 - γ • d4 + wkpValue1D 0 G0) x =
      β * d2 x - δ * d3 x - γ * d4 x + wkpValue1D 0 G0 x := by
    rw [ha1, Pi.add_apply, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hmβ, hmδ, hmγ,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linarith [hL, hR, heq]

private lemma mild_duhamel_combine_eq {τ T : ℝ}
    {N2 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hN2_cont : ContinuousOn N2 (Set.Icc τ T))
    {F0 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0}
    (hF0_meas : AEStronglyMeasurable F0 (volume.restrict (Set.Ioc τ T)))
    (hF0_sq : IntervalIntegrable (fun s ↦ ‖F0 s‖ ^ 2) volume τ T)
    {t : ℝ} (ht : t ∈ Set.Icc τ T) :
    let N0 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 :=
      fun s ↦ -wkpDeriv1D 0 (Wkp.lowerOrder 1 (N2 s));
    -(∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - s)
        (helmholtzDerivResolvent1D α hα 2 (N2 s))) +
      pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t F0 =
    pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t (fun s ↦ N0 s + F0 s) := by
  intro N0
  have hτT : τ ≤ T := ht.1.trans ht.2
  have hN0_cont : ContinuousOn N0 (Set.Icc τ T) :=
    (((wkpDeriv1D 0).comp (Wkp.lowerOrderL 1)).continuous.comp_continuousOn hN2_cont).neg.congr
      fun s _ ↦ by
        dsimp only [N0, Pi.neg_apply, Function.comp_apply]
        rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
  have hN0_meas : AEStronglyMeasurable N0 (volume.restrict (Set.Ioc τ T)) :=
    (hN0_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hN0_sq : IntervalIntegrable (fun s ↦ ‖N0 s‖ ^ 2) volume τ T :=
    (hN0_cont.norm.pow 2).intervalIntegrable_of_Icc hτT
  have hG0_meas : AEStronglyMeasurable (fun s ↦ N0 s + F0 s) (volume.restrict (Set.Ioc τ T)) :=
    hN0_meas.add hF0_meas
  have hG0_sq := intervalIntegrable_sq_add_le hτT hN0_meas hN0_sq hF0_meas hF0_sq
  apply wkpValue1D_injective 3
  rw [← wkpValue1D_lowerOrder 2, ← wkpValue1D_lowerOrder 2, ← Wkp.lowerOrderL_apply, map_add,
    map_neg, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
    lowerOrder_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 ht.1
      (hF0_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hF0_sq),
    lowerOrder_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 ht.1
      (hG0_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hG0_sq)]
  have hN_int : IntervalIntegrable (fun s ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - s)
        (helmholtzDerivResolvent1D α hα 2 (N2 s))) volume τ t :=
    (((continuousOn_pseudoParabolicSemigroup1D_comp α hα β hβ γ hγ.le δ 3
      ((helmholtzDerivResolvent1D α hα 2).continuous.comp_continuousOn hN2_cont)).comp
      (f := fun s ↦ (t, s)) (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨Set.mem_univ t, hs⟩)).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hlowN : -(Wkp.lowerOrder 2 (∫ s in τ..t,
      pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - s)
        (helmholtzDerivResolvent1D α hα 2 (N2 s)))) =
      pseudoParabolicDuhamel1D α hα β hβ γ hγ.le δ 0 τ t N0 := by
    rw [← Wkp.lowerOrderL_apply, ← (Wkp.lowerOrderL 2).intervalIntegral_comp_comm hN_int,
      ← intervalIntegral.integral_neg, pseudoParabolicDuhamel1D_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Wkp.lowerOrderL_apply, lowerOrder_pseudoParabolicSemigroup1D,
      lowerOrder_helmholtzDerivResolvent1D, helmholtzDerivResolvent1D_succ_eq α hα 0,
      ← map_neg, ← map_neg]
  have hN0_di := intervalIntegrable_pseudoParabolicDuhamel1D_integrand α hα β hβ γ hγ.le δ 0 ht.1
    (hN0_meas.mono_measure (restrict_Ioc_le ht.2)) (intervalIntegrable_of_sq_intervalIntegrable ht.1
      (hN0_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hN0_sq)).norm
  have hF0_di := intervalIntegrable_pseudoParabolicDuhamel1D_integrand α hα β hβ γ hγ.le δ 0 ht.1
    (hF0_meas.mono_measure (restrict_Ioc_le ht.2)) (intervalIntegrable_of_sq_intervalIntegrable ht.1
      (hF0_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hF0_sq)).norm
  rw [hlowN, pseudoParabolicDuhamel1D_def, pseudoParabolicDuhamel1D_def,
    pseudoParabolicDuhamel1D_def, ← intervalIntegral.integral_add hN0_di hF0_di]
  congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by simp only [map_add]

/-- **Strong-solution regularity and PDE verification for `γ > 0`**:
if `φ ∈ C⁰([τ, T]; W^{3,2}(ℝ))` solves the parabolic mild Duhamel equation with forcing
`F ∈ L²(τ, T; L²(ℝ))` (`F0 s = wkpZeroEquivLp1D.symm (F s)`), then there exist
`φ_t : ℝ → W^{2,2}(ℝ)` and `φ4 : ℝ → W^{4,2}(ℝ)` satisfying:
1. `IntervalIntegrable φ_t volume τ T` and
   `IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc τ T) volume`;
2. `AEStronglyMeasurable φ4 (volume.restrict (Set.Ioc τ T))`,
   `wkpLowerOrder1D 3 4 _ (φ4 s) = φ s` a.e. on `(τ, T]`,
   `IntegrableOn (fun s ↦ ‖wkpDeriv1D 3 (φ4 s)‖ ^ 2) (Set.Ioc τ T) volume`, and
   `IntegrableOn (fun s ↦ ‖wkpIterDeriv1D 4 4 le_rfl (φ4 s)‖ ^ 2) (Set.Ioc τ T) volume`;
3. `wkpLowerOrder1D 2 3 _ (φ t) - wkpLowerOrder1D 2 3 _ (φ τ) = ∫ s in τ..t, φ_t s` on `[τ, T]`;
4. exact `W^{0,2}(ℝ)` Helmholtz PDE and a.e. `L²(ℝ)` PDE equalities on `(τ, T]`, matching the
   exact hypotheses of `pp_energy_identity_zero`, `pp_energy_identity_zero_convex_flux`,
   `pp_energy_identity_one`, and `pp_energy_identity_two`. -/
theorem pseudoParabolicParabolicStrongSol_of_mild {τ T : ℝ} (hτT : τ ≤ T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {U : ℝ → ℝ → ℝ} {M_U M_U' M_U'' : ℝ} {gU : ℝ → ℝ}
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3)
    {F : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Set.Ioc τ T)))
    (hF_sq : IntervalIntegrable (fun s ↦ ‖F s‖ ^ 2) volume τ T)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hφ : ContinuousOn φ (Set.Icc τ T))
    (hmild : ∀ t ∈ Set.Icc τ T,
      φ t = pseudoParabolicMildRHS hα hβ hγ.le δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ
        (fun r ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r
          (fun s ↦ wkpZeroEquivLp1D.symm (F s)))
        (fun s ↦ Wkp.lowerOrder 2 (φ s)) t) :
    let G0 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 := fun s ↦
      -wkpDeriv1D 0 (Wkp.lowerOrder 1
        (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
          (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (Wkp.lowerOrder 2 (φ s)))) +
      wkpZeroEquivLp1D.symm (F s)
    ∃ (φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2)
      (φ4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4),
      IntervalIntegrable φ_t volume τ T ∧
      IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc τ T) volume ∧
      AEStronglyMeasurable φ4 (volume.restrict (Set.Ioc τ T)) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc τ T)), wkpLowerOrder1D 3 4 (by omega) (φ4 s) = φ s) ∧
      IntegrableOn (fun s ↦ ‖wkpDeriv1D 3 (φ4 s)‖ ^ 2) (Set.Ioc τ T) volume ∧
      IntegrableOn (fun s ↦ ‖wkpIterDeriv1D 4 4 le_rfl (φ4 s)‖ ^ 2) (Set.Ioc τ T) volume ∧
      (∀ t ∈ Set.Icc τ T,
        wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ τ) =
          ∫ s in τ..t, φ_t s) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc τ T)),
        helmholtzOp1D α 0 (φ_t s) =
          β • wkpDeriv1D 0 (wkpDeriv1D 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 (φ4 s)))) -
            δ • wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (Wkp.lowerOrder 3 (φ4 s)))) -
            γ • wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (wkpDeriv1D 3 (φ4 s)))) + G0 s) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc τ T)),
        (fun x : ℝ ↦
          wkpValue1D 2 (φ_t s) x - α * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x -
            β * wkpIterDeriv1D 2 3 (by omega) (φ s) x +
            δ * wkpIterDeriv1D 3 3 le_rfl (φ s) x +
            γ * wkpIterDeriv1D 4 4 le_rfl (φ4 s) x) =ᵐ[volume] wkpValue1D 0 (G0 s)) := by
  intro G0
  set μ : Measure ℝ := volume.restrict (Set.Ioc τ T)
  let F0 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 := fun s ↦ wkpZeroEquivLp1D.symm (F s)
  let N2 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2 := fun s ↦
    nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
      (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (Wkp.lowerOrder 2 (φ s))
  let N0 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 := fun s ↦ -wkpDeriv1D 0 (Wkp.lowerOrder 1 (N2 s))
  have hN2_cont : ContinuousOn N2 (Set.Icc τ T) :=
    continuousOn_nemytskiiH2_comp_loc hf hU hMU hMU' hMU'' hgU hU'_dom
      hU_cont hU'_cont hU''_cont (continuousOn_lowerOrder_loc hφ)
  have hN0_cont : ContinuousOn N0 (Set.Icc τ T) :=
    (((wkpDeriv1D 0).comp (Wkp.lowerOrderL 1)).continuous.comp_continuousOn hN2_cont).neg.congr
      fun s _ ↦ by
        dsimp only [N0, Pi.neg_apply, Function.comp_apply]
        rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
  have hN0_meas : AEStronglyMeasurable N0 μ :=
    (hN0_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hN0_sq : IntervalIntegrable (fun s ↦ ‖N0 s‖ ^ 2) volume τ T :=
    (hN0_cont.norm.pow 2).intervalIntegrable_of_Icc hτT
  have hF0_meas : AEStronglyMeasurable F0 μ :=
    wkpZeroEquivLp1D.symm.continuous.comp_aestronglyMeasurable hF_meas
  have hF0_sq : IntervalIntegrable (fun s ↦ ‖F0 s‖ ^ 2) volume τ T := by
    simpa [F0, LinearIsometryEquiv.norm_map] using hF_sq
  have hG0_meas : AEStronglyMeasurable G0 μ := hN0_meas.add hF0_meas
  have hG0_sq : IntervalIntegrable (fun s ↦ ‖G0 s‖ ^ 2) volume τ T :=
    intervalIntegrable_sq_add_le hτT hN0_meas hN0_sq hF0_meas hF0_sq
  have hW_eq : ∀ t ∈ Set.Icc τ T,
      φ t = pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ) φ_τ +
        pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t G0 := fun t ht ↦ by
    rw [hmild t ht, pseudoParabolicMildRHS_def]
    have hdu := mild_duhamel_combine_eq hα hβ hγ δ hN2_cont hF0_meas hF0_sq ht
    calc _ = pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ) φ_τ +
            (-(∫ s in τ..t, pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - s)
                (helmholtzDerivResolvent1D α hα 2 (N2 s))) +
              pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t F0) := by abel
      _ = _ := by rw [hdu]
  obtain ⟨W4, hW4_meas, hW4_low, hW4_der_sq, _⟩ :=
    exists_pseudoParabolicDuhamel1D_lift4_and_L2_bound α hα β hβ γ hγ δ 0 hτT hG0_meas hG0_sq
  let S4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4 :=
    fun s ↦ pseudoParabolicHomogLift1D α hα β hβ γ hγ δ 3 τ s φ_τ
  let φ4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4 := fun s ↦ S4 s + W4 s
  let φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2 :=
    fun s ↦ pseudoParabolicGenerator1D α hα β γ δ 2 (φ4 s) + helmholtzResolvent1D α hα 0 (G0 s)
  have hS4_meas := aestronglyMeasurable_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ 3 τ T φ_τ
  have hS4_tr := integral_norm_sq_pseudoParabolicHomogLift1D_le α hα β hβ γ hγ δ 3 hτT φ_τ
  have hφ4_meas : AEStronglyMeasurable φ4 μ := hS4_meas.add hW4_meas
  have hφ4_eq : ∀ᵐ s ∂μ, wkpLowerOrder1D 3 4 (by omega) (φ4 s) = φ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hW4_low] with s hs hW
    rw [wkpLowerOrder1D_succ_eq 3, ← Wkp.lowerOrderL_apply, map_add, Wkp.lowerOrderL_apply,
      Wkp.lowerOrderL_apply, lowerOrder_pseudoParabolicHomogLift1D α hα β hβ γ hγ δ 3 hs.1 φ_τ,
      hW, hW_eq s ⟨hs.1.le, hs.2⟩]
  have hφ4_der_sq : IntervalIntegrable (fun s ↦ ‖wkpDeriv1D 3 (φ4 s)‖ ^ 2) volume τ T := by
    simpa [φ4, map_add] using intervalIntegrable_sq_add_le hτT
      ((wkpDeriv1D 3).continuous.comp_aestronglyMeasurable hS4_meas) hS4_tr.1
      ((wkpDeriv1D 3).continuous.comp_aestronglyMeasurable hW4_meas) hW4_der_sq
  have hφ4_der_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hφ4_der_sq
  have hφ4_d4_on : IntegrableOn (fun s ↦ ‖wkpIterDeriv1D 4 4 le_rfl (φ4 s)‖ ^ 2)
      (Set.Ioc τ T) volume :=
    hφ4_der_on.mono'
      (((wkpIterDeriv1D 4 4 le_rfl).continuous.comp_aestronglyMeasurable hφ4_meas).norm.pow 2)
      (.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), wkpIterDeriv1D_succ_apply 3 3 le_rfl]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_wkpIterDeriv1D_le 3 3 le_rfl (wkpDeriv1D 3 (φ4 s))) 2)
  have hφ4_low_sq : IntervalIntegrable (fun s ↦ ‖Wkp.lowerOrder 3 (φ4 s)‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
      ((((hφ.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).congr
        (hφ4_eq.mono fun s hs ↦ by
          change ‖φ s‖ ^ 2 = ‖Wkp.lowerOrder 3 (φ4 s)‖ ^ 2
          rw [← hs, wkpLowerOrder1D_succ_eq 3]))
  have hφ4_sq := (norm_wkp_sub_le_of_sq_add hτT hφ4_meas hφ4_low_sq hφ4_der_sq).1
  have hAφ4_meas :=
    (pseudoParabolicGenerator1D α hα β γ δ 2).continuous.comp_aestronglyMeasurable hφ4_meas
  have hAφ4_sq :=
    intervalIntegrable_clm_sq (pseudoParabolicGenerator1D α hα β γ δ 2) hτT hφ4_meas hφ4_sq
  have hRG0_meas := (helmholtzResolvent1D α hα 0).continuous.comp_aestronglyMeasurable hG0_meas
  have hRG0_sq := intervalIntegrable_clm_sq (helmholtzResolvent1D α hα 0) hτT hG0_meas hG0_sq
  have hφt_sq_ii := intervalIntegrable_sq_add_le hτT hAφ4_meas hAφ4_sq hRG0_meas hRG0_sq
  have hφt_int :=
    intervalIntegrable_of_sq_intervalIntegrable hτT (hAφ4_meas.add hRG0_meas) hφt_sq_ii
  have hftc2 : ∀ t ∈ Set.Icc τ T,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ τ) =
        ∫ s in τ..t, φ_t s := fun t ht ↦ by
    have hφτ : φ τ = φ_τ := by
      have h := hmild τ ⟨le_rfl, hτT⟩
      simp only [pseudoParabolicMildRHS_self, pseudoParabolicDuhamel1DSmooth_self, add_zero] at h
      exact h
    rw [wkpLowerOrder1D_succ_eq 2, wkpLowerOrder1D_succ_eq 2, hW_eq t ht, hφτ,
      ← Wkp.lowerOrderL_apply, map_add, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
    have h1 := lowerOrder_pseudoParabolicSemigroup1D_sub_eq_integral_homogLift
      α hα β hβ γ hγ δ ht.1 φ_τ
    have h2 := lowerOrder_pseudoParabolicDuhamel1DSmooth_eq_integral
      α hα β hβ γ hγ δ hG0_meas hG0_sq hW4_meas hW4_low hW4_der_sq ht
    have hI1 : IntervalIntegrable
        (fun s ↦ pseudoParabolicGenerator1D α hα β γ δ 2 (S4 s)) volume τ t :=
      intervalIntegrable_of_sq_intervalIntegrable ht.1
        ((pseudoParabolicGenerator1D α hα β γ δ 2).continuous.comp_aestronglyMeasurable
          (hS4_meas.mono_measure (restrict_Ioc_le ht.2)))
        (intervalIntegrable_clm_sq (pseudoParabolicGenerator1D α hα β γ δ 2) ht.1
          (hS4_meas.mono_measure (restrict_Ioc_le ht.2)) (ii_mono_right ht hS4_tr.2.2.1))
    have hI2 : IntervalIntegrable (fun s ↦
        pseudoParabolicGenerator1D α hα β γ δ 2 (W4 s) + helmholtzResolvent1D α hα 0 (G0 s))
        volume τ t := by
      have heq : (fun s ↦ pseudoParabolicGenerator1D α hα β γ δ 2 (W4 s) +
          helmholtzResolvent1D α hα 0 (G0 s)) = fun s ↦ φ_t s -
            pseudoParabolicGenerator1D α hα β γ δ 2 (S4 s) := by
        ext s; dsimp only [φ_t, φ4]
        rw [map_add (pseudoParabolicGenerator1D α hα β γ δ 2)]; abel
      rw [heq]; exact (ii_mono_right ht hφt_int).sub hI1
    have hrearr :
        Wkp.lowerOrder 2 (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ) φ_τ) +
          Wkp.lowerOrder 2 (pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t G0) -
          Wkp.lowerOrder 2 φ_τ =
        (Wkp.lowerOrder 2 (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ 3 (t - τ) φ_τ) -
          Wkp.lowerOrder 2 φ_τ) +
          Wkp.lowerOrder 2 (pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t G0) := by abel
    rw [hrearr, h1, h2, ← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [φ_t, φ4]; rw [map_add (pseudoParabolicGenerator1D α hα β γ δ 2)]; abel
  have hpde_wkp : ∀ᵐ s ∂μ,
      helmholtzOp1D α 0 (φ_t s) =
        β • wkpDeriv1D 0 (wkpDeriv1D 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 (φ4 s)))) -
          δ • wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (Wkp.lowerOrder 3 (φ4 s)))) -
          γ • wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (wkpDeriv1D 3 (φ4 s)))) + G0 s :=
    .of_forall fun s ↦ by
      dsimp only [φ_t]
      rw [map_add, helmholtzOp1D_pseudoParabolicGenerator1D α hα β γ δ 0 (φ4 s),
        helmholtzOp1D_helmholtzResolvent1D α hα 0 (G0 s)]
  exact ⟨φ_t, φ4, hφt_int, (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mp hφt_sq_ii,
    hφ4_meas, hφ4_eq, hφ4_der_on, hφ4_d4_on, hftc2, hpde_wkp, by
      filter_upwards [hφ4_eq, hpde_wkp] with s h4 hhelm
      exact pde_ae_of_helmholtzOp1D_zero δ h4 hhelm⟩

/-- **Unconditional local well-posedness in `C⁰([τ, τ + t₀]; W^{3,2}(ℝ))` for `γ > 0`**
(for
`γ > 0`):

For `α > 0`, `β ≥ 0`, `γ > 0`, `δ ∈ ℝ`, `f ∈ C²(ℝ)`, uniformly bounded `C²` background `U(t, ·)`
with dominated `∂_x U ∈ L²(ℝ)`, measurable forcing `F : ℝ → L²(ℝ)` uniformly bounded by `B_F` on
`[0, ∞)`, and any `M > 0`, there exists `t₀ = t₀(M) ∈ (0, 1]` **independent of `τ ≥ 0`** such that
for every `τ ≥ 0` and every `φ_τ ∈ W^{3,2}(ℝ)` with `‖φ_τ‖ ≤ M`, the Cauchy problem
`(1 - α ∂_x²) ∂_t φ - β ∂_x² φ + δ ∂_x³ φ + γ ∂_x⁴ φ = -∂_x(f(φ + U) - f(U)) + F`,
`φ(τ) = φ_τ` admits a unique mild/strong solution `(φ, φ_t, φ4)` on `[τ, τ + t₀]` satisfying
`C⁰_t W^{3,2} ∩ L²_t W^{4,2}`, `φ_t ∈ L²_t W^{2,2}`, the Bochner FTC identity, exact `W^{0,2}` and
a.e. `L²` PDE equalities, the mild equation, and uniqueness among continuous `W^{3,2}` mild
solutions.
-/
theorem existsUnique_pseudoParabolic_local
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {U : ℝ → ℝ → ℝ} {M_U M_U' M_U'' : ℝ} {gU : ℝ → ℝ}
    (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x)
    {F : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {B_F : ℝ}
    (hF_meas : ∀ τ ≥ 0, AEStronglyMeasurable F (volume.restrict (Set.Ioc τ (τ + 1))))
    (hF_bd : ∀ t ≥ 0, ‖F t‖ ≤ B_F)
    {M : ℝ} (hM : 0 < M) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ (τ : ℝ), 0 ≤ τ →
      ∀ (φ_τ : Wkp (volume : Measure ℝ) ⊤ 2 3), ‖φ_τ‖ ≤ M →
      ∃ (φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3)
        (φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2)
        (φ4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4),
        let G0 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 := fun s ↦
          -wkpDeriv1D 0 (Wkp.lowerOrder 1
            (nemytskiiH2 hf (hU s) (hMU s) (hMU' s) (hMU'' s)
              (memLp_deriv_of_dom (hU s) hgU (hU'_dom s)) (Wkp.lowerOrder 2 (φ s)))) +
          wkpZeroEquivLp1D.symm (F s)
        ContinuousOn φ (Set.Icc τ (τ + t₀)) ∧
        φ τ = φ_τ ∧
        (∀ t ∈ Set.Icc τ (τ + t₀), ‖φ t‖ ≤ 2 * M) ∧
        IntervalIntegrable φ_t volume τ (τ + t₀) ∧
        IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc τ (τ + t₀)) volume ∧
        AEStronglyMeasurable φ4 (volume.restrict (Set.Ioc τ (τ + t₀))) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioc τ (τ + t₀))),
          wkpLowerOrder1D 3 4 (by omega) (φ4 s) = φ s) ∧
        IntegrableOn (fun s ↦ ‖wkpDeriv1D 3 (φ4 s)‖ ^ 2) (Set.Ioc τ (τ + t₀)) volume ∧
        IntegrableOn (fun s ↦ ‖wkpIterDeriv1D 4 4 le_rfl (φ4 s)‖ ^ 2)
          (Set.Ioc τ (τ + t₀)) volume ∧
        (∀ t ∈ Set.Icc τ (τ + t₀),
          wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ τ) =
            ∫ s in τ..t, φ_t s) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioc τ (τ + t₀))),
          helmholtzOp1D α 0 (φ_t s) =
            β • wkpDeriv1D 0 (wkpDeriv1D 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 (φ4 s)))) -
              δ • wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (Wkp.lowerOrder 3 (φ4 s)))) -
              γ • wkpDeriv1D 0 (wkpDeriv1D 1 (wkpDeriv1D 2 (wkpDeriv1D 3 (φ4 s)))) + G0 s) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioc τ (τ + t₀))),
          (fun x : ℝ ↦
            wkpValue1D 2 (φ_t s) x - α * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x -
              β * wkpIterDeriv1D 2 3 (by omega) (φ s) x +
              δ * wkpIterDeriv1D 3 3 le_rfl (φ s) x +
              γ * wkpIterDeriv1D 4 4 le_rfl (φ4 s) x) =ᵐ[volume] wkpValue1D 0 (G0 s)) ∧
        (∀ t ∈ Set.Icc τ (τ + t₀),
          φ t = pseudoParabolicMildRHS hα hβ hγ.le δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ
            (fun r ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r
              (fun s ↦ wkpZeroEquivLp1D.symm (F s)))
            (fun s ↦ Wkp.lowerOrder 2 (φ s)) t) ∧
        (∀ ψ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3,
          ContinuousOn ψ (Set.Icc τ (τ + t₀)) →
          (∀ t ∈ Set.Icc τ (τ + t₀),
            ψ t = pseudoParabolicMildRHS hα hβ hγ.le δ hf hU hMU hMU' hMU'' hgU hU'_dom τ φ_τ
              (fun r ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ r
                (fun s ↦ wkpZeroEquivLp1D.symm (F s)))
              (fun s ↦ Wkp.lowerOrder 2 (ψ s)) t) →
          ∀ t ∈ Set.Icc τ (τ + t₀), ψ t = φ t) := by
  have hBF_nn : 0 ≤ B_F := (norm_nonneg (F 0)).trans (hF_bd 0 le_rfl)
  let F0 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 0 := fun s ↦ wkpZeroEquivLp1D.symm (F s)
  have hF0_meas : ∀ τ ≥ 0, AEStronglyMeasurable F0 (volume.restrict (Set.Ioc τ (τ + 1))) :=
    fun τ hτ ↦ wkpZeroEquivLp1D.symm.continuous.comp_aestronglyMeasurable (hF_meas τ hτ)
  have hF_sq_1 : ∀ τ ≥ 0, IntervalIntegrable (fun s ↦ ‖F s‖ ^ 2) volume τ (τ + 1) := fun τ hτ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc τ (τ + 1))) := ⟨by simp [Real.volume_Ioc]⟩
    refine (integrable_const (B_F ^ 2)).mono' ((hF_meas τ hτ).norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF_bd s (hτ.trans hs.1.le)) 2
  have hF0_sq_1 : ∀ τ ≥ 0, IntervalIntegrable (fun s ↦ ‖F0 s‖ ^ 2) volume τ (τ + 1) :=
    fun τ hτ ↦ by simpa [F0, LinearIsometryEquiv.norm_map] using hF_sq_1 τ hτ
  set C_R0 : ℝ := max 1 α⁻¹ * Real.sqrt ((0 + 3 : ℝ) * 2 ^ 0)
  set C_F : ℝ := (Real.sqrt 2 * C_R0) * Real.sqrt (2 + (1 + α) / (2 * γ)) * B_F
  let W_F : ℝ → ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 :=
    fun τ t ↦ pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0 τ t F0
  have hWF_bd : ∀ τ ≥ 0, ∀ t ∈ Set.Icc τ (τ + 1), ‖W_F τ t‖ ≤ C_F * Real.sqrt (t - τ) := by
    intro τ hτ t ht
    have hF0_sq_t := ii_mono_right ht (hF0_sq_1 τ hτ)
    have h1' : ‖W_F τ t‖ ≤ (Real.sqrt 2 * C_R0) * Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ)) *
        Real.sqrt (∫ s in τ..t, ‖F0 s‖ ^ 2) := by
      simpa only [W_F, C_R0, Nat.cast_zero] using norm_pseudoParabolicDuhamel1DSmooth_le
        α hα β hβ γ hγ δ 0 ht.1 ((hF0_meas τ hτ).mono_measure (restrict_Ioc_le ht.2)) hF0_sq_t
    have hint_le : ∫ s in τ..t, ‖F0 s‖ ^ 2 ≤ B_F ^ 2 * (t - τ) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on ht.1 hF0_sq_t (intervalIntegrable_const (c := B_F ^ 2))
          fun s hs ↦ by
            simpa [F0, LinearIsometryEquiv.norm_map] using
              pow_le_pow_left₀ (norm_nonneg _) (hF_bd s (hτ.trans hs.1)) 2
    have hsqrt_int : Real.sqrt (∫ s in τ..t, ‖F0 s‖ ^ 2) ≤ B_F * Real.sqrt (t - τ) :=
      (Real.sqrt_le_sqrt hint_le).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hBF_nn])
    have hfac : Real.sqrt (2 * (t - τ) + (1 + α) / (2 * γ)) ≤ Real.sqrt (2 + (1 + α) / (2 * γ)) :=
      Real.sqrt_le_sqrt (by linarith [ht.2])
    exact (h1'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) hsqrt_int
      (Real.sqrt_nonneg _) (by positivity))).trans_eq (by dsimp only [C_F]; ring)
  obtain ⟨t₀, ht₀_pos, ht₀_le1, hmain⟩ :=
    existsUnique_pseudoParabolicMild hα hβ hγ.le δ hf hU hMU hMU' hMU'' hgU hU'_dom
      hU_cont hU'_cont hU''_cont W_F (by positivity : 0 ≤ C_F) (fun τ hτ ↦
        continuousOn_pseudoParabolicDuhamel1DSmooth α hα β hβ γ hγ δ 0
          (hF0_meas τ hτ) (hF0_sq_1 τ hτ)) hWF_bd hM
  refine ⟨t₀, ht₀_pos, ht₀_le1, fun τ hτ φ_τ hφ_τ ↦ ?_⟩
  obtain ⟨φ, hφ_cont, hφ_bd, hφ_mild, hφ_uniq⟩ := hmain τ hτ φ_τ hφ_τ
  obtain ⟨φ_t, φ4, hφt_int, hφt_sq, hφ4_meas, hφ4_eq, hφ4_der, hφ4_d4, hftc2, hpde_wkp, hpde_ae⟩ :=
    pseudoParabolicParabolicStrongSol_of_mild hα hβ hγ δ (by linarith : τ ≤ τ + t₀) hf
      hU hMU hMU' hMU'' hgU hU'_dom hU_cont hU'_cont hU''_cont φ_τ
      ((hF_meas τ hτ).mono_measure (restrict_Ioc_le (by linarith)))
      (ii_mono_right ⟨by linarith, by linarith⟩ (hF_sq_1 τ hτ)) hφ_cont hφ_mild
  have hφ_init : φ τ = φ_τ := by
    have h := hφ_mild τ ⟨le_rfl, by linarith⟩
    simpa only [pseudoParabolicMildRHS_self, W_F, pseudoParabolicDuhamel1DSmooth_self, add_zero]
      using h
  exact ⟨φ, φ_t, φ4, hφ_cont, hφ_init, hφ_bd, hφt_int, hφt_sq, hφ4_meas, hφ4_eq, hφ4_der, hφ4_d4,
    hftc2, hpde_wkp, hpde_ae, hφ_mild, hφ_uniq⟩

end ParabolicStrong

end TauCeti
