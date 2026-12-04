module

public import PaperLib.MeasureTheory.Measure.LocalStieltjes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Signed Lebesgue–Stieltjes Calculus, Chain Rule, and Tail Integrability

Reusable signed Lebesgue–Stieltjes calculus on `ℝ` for locally bounded-variation right-continuous
integrators (`MeasureTheory.localStieltjesIntegral`) and bi-infinite improper Lebesgue–Stieltjes
integrals (`MeasureTheory.ImproperStieltjesIntegrable`,
`MeasureTheory.improperStieltjesIntegral`).

## Main declarations

- `MeasureTheory.ImproperStieltjesIntegrable`, `MeasureTheory.improperStieltjesIntegral`:
  bi-infinite improper Lebesgue–Stieltjes integral
  $\int_{-\infty}^{\infty} \varphi(x)\,dh(x) = \lim_{a \to -\infty,\, b \to +\infty}
  \int_{(a, b]} \varphi(x)\,dh(x)$ together with linearity, constant-integrator vanishing, and
  Lebesgue-measure reduction.
- `MeasureTheory.localStieltjesIntegral_add_adjacent`, `MeasureTheory.localStieltjesIntegral_add`,
  `MeasureTheory.localStieltjesIntegral_sub`, `MeasureTheory.localStieltjesIntegral_const_mul`:
  interval additivity on adjacent half-open intervals `(a, b] ∪ (b, c] = (a, c]` and integrand
  linearity.
- `MeasureTheory.isLocallyBV_localStieltjesIntegral_right`,
  `MeasureTheory.continuousWithinAt_localStieltjesIntegral_right`,
  `MeasureTheory.localStieltjesIntegral_comp_primitive`: indefinite signed Stieltjes primitives
  $H(x) = \int_{(a_0, x]} w(t)\,dh(t)$ remain locally BV and right-continuous, and satisfy
  $\int_{(a, b]} f(x)\,dH(x) = \int_{(a, b]} f(x) w(x)\,dh(x)$ for continuous (or locally BV) $w$.
- `MeasureTheory.localStieltjesIntegral_ibp_continuous`,
  `MeasureTheory.localStieltjesIntegral_comp_cdf_eq_sub`: integration by parts for continuous
  locally-BV integrators and $\int_{(a, b]} \varphi(F(x))\,dh(x) = \varphi(F(b)) h(b) -
  \varphi(F(a)) h(a) - \int_{(a, b]} h(x) \varphi'(F(x))\,d\mu_F(x)$ for continuous monotone
  $F : \mathbb{R} \to [0, 1]$ and $C^1([0, 1])$ weight $\varphi$.
- `MeasureTheory.tendsto_mul_eq_zero_of_improperStieltjesIntegrable`,
  `MeasureTheory.abs_localStieltjesIntegral_ibp_le`,
  `MeasureTheory.exists_stieltjesCalculus_witness`: tail vanishing $w(b) h(b) \to 0$
  and $w(a) h(a) \to 0$ whenever $\int_{-\infty}^{\infty} w(x)\,dh(x)$ exists improperly with
  $w(x) = \sqrt{F(x)(1 - F(x))}$, quantitative IBP variation bound, and active witness.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal BigOperators

namespace MeasureTheory

/-! ### 1. Bi-Infinite Improper Lebesgue–Stieltjes Integral and Basic Algebraic Identities -/

/-- A real function `φ : ℝ → ℝ` is improperly Lebesgue–Stieltjes integrable against `h : ℝ → ℝ`
if `localStieltjesIntegral φ h a b` converges to a finite limit as `(a, b) → (atBot ×ˢ atTop)`. -/
@[expose] def ImproperStieltjesIntegrable (φ h : ℝ → ℝ) : Prop :=
  ∃ I : ℝ, Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral φ h p.1 p.2) (atBot ×ˢ atTop) (𝓝 I)

theorem improperStieltjesIntegrable_def (φ h : ℝ → ℝ) :
    ImproperStieltjesIntegrable φ h =
      ∃ I : ℝ, Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral φ h p.1 p.2)
        (atBot ×ˢ atTop) (𝓝 I) := rfl

theorem improperStieltjesIntegrable_iff (φ h : ℝ → ℝ) :
    ImproperStieltjesIntegrable φ h ↔
      ∃ I : ℝ, Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral φ h p.1 p.2)
        (atBot ×ˢ atTop) (𝓝 I) := Iff.rfl

/-- Bi-infinite improper Lebesgue–Stieltjes integral
$\int_{-\infty}^{\infty} \varphi(x)\,dh(x) = \lim_{a \to -\infty,\, b \to +\infty}
\int_{(a, b]} \varphi(x)\,dh(x)$ (totalized to `0` if the limit does not exist). -/
@[expose] def improperStieltjesIntegral (φ h : ℝ → ℝ) : ℝ :=
  limUnder (atBot ×ˢ atTop) (fun p : ℝ × ℝ ↦ localStieltjesIntegral φ h p.1 p.2)

theorem improperStieltjesIntegral_def (φ h : ℝ → ℝ) :
    improperStieltjesIntegral φ h =
      limUnder (atBot ×ˢ atTop) (fun p : ℝ × ℝ ↦ localStieltjesIntegral φ h p.1 p.2) := rfl

/-- If `localStieltjesIntegral φ h a b → I` as `(a, b) → (atBot ×ˢ atTop)`, then
`ImproperStieltjesIntegrable φ h` holds and `improperStieltjesIntegral φ h = I`. -/
theorem ImproperStieltjesIntegrable.hasLimit {φ h : ℝ → ℝ} {I : ℝ}
    (hI : Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral φ h p.1 p.2) (atBot ×ˢ atTop) (𝓝 I)) :
    ImproperStieltjesIntegrable φ h ∧ improperStieltjesIntegral φ h = I :=
  ⟨⟨I, hI⟩, hI.limUnder_eq⟩

/-- When `h` is constant, `localStieltjesIntegral φ h a b = 0` for all `a ≤ b`. -/
theorem localStieltjesIntegral_const_right (φ : ℝ → ℝ) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    localStieltjesIntegral φ (fun _ ↦ c) a b = 0 := by
  have hbv : BoundedVariationOn (fun _ : ℝ ↦ c) (Icc a b) := isLocallyBV_const c a b hab
  rw [localStieltjesIntegral_of_le _ _ hab hbv]
  have hvm : hbv.vectorMeasureIcc hab = 0 := by
    refine VectorMeasure.ext_of_restrict_Ioc hab (hbv.vectorMeasureIcc_restrict hab)
      (by ext s; simp) fun x hx ↦ ?_
    rw [hbv.vectorMeasureIcc_Ioc hab continuousWithinAt_const continuousWithinAt_const
      (left_mem_Icc.mpr hab) hx hx.1, sub_self, zero_apply]
  rw [hvm]; simp

/-- Integrating against a constant function gives `0` improperly. -/
theorem improperStieltjesIntegral_const_right (φ : ℝ → ℝ) (c : ℝ) :
    ImproperStieltjesIntegrable φ (fun _ ↦ c) ∧
      improperStieltjesIntegral φ (fun _ ↦ c) = 0 := by
  refine ImproperStieltjesIntegrable.hasLimit (tendsto_const_nhds.congr' ?_)
  filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_mk (eventually_ge_atTop (0 : ℝ))] with p hp
  exact (localStieltjesIntegral_const_right φ c (hp.1.trans hp.2)).symm

/-- On every compact interval `[a, b]` (`a ≤ b`), `localStieltjesIntegral φ (fun x ↦ c * x) a b`
equals `c * ∫ x in Ioc a b, φ x`. -/
theorem localStieltjesIntegral_const_mul_id (φ : ℝ → ℝ) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    localStieltjesIntegral φ (fun x ↦ c * x) a b = c * ∫ x in Ioc a b, φ x := by
  let m : ℝ → ℝ := fun x ↦ c * x
  have hbv : BoundedVariationOn m (Icc a b) := (monotone_id.isLocallyBV).const_smul c a b hab
  have hm_cont : Continuous m := continuous_const.mul continuous_id
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  have hres : (c • (volume.restrict (Ioc a b)).toSignedMeasure).restrict (Ioc a b) =
      c • (volume.restrict (Ioc a b)).toSignedMeasure := by
    ext s hs
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs, smul_apply, smul_apply,
      Measure.toSignedMeasure_apply_measurable (hs.inter measurableSet_Ioc),
      Measure.toSignedMeasure_apply_measurable hs, measureReal_def, measureReal_def,
      Measure.restrict_apply hs, Measure.restrict_apply (hs.inter measurableSet_Ioc),
      inter_assoc, inter_self]
  have hvm :
      hbv.vectorMeasureIcc hab = c • (volume.restrict (Ioc a b)).toSignedMeasure := by
    refine VectorMeasure.ext_of_restrict_Ioc hab
      (hbv.vectorMeasureIcc_restrict hab) hres fun x hx ↦ ?_
    rw [hbv.vectorMeasureIcc_Ioc hab hm_cont.continuousWithinAt hm_cont.continuousWithinAt
      (left_mem_Icc.mpr hab) hx hx.1, smul_apply,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_left hx.2,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1)]
    dsimp [m]; ring
  rw [localStieltjesIntegral_of_le _ _ hab hbv, hvm]
  change ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
    (c • (volume.restrict (Ioc a b)).toSignedMeasure).restrict (Ioc a b)] = _
  rw [hres, VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_mul_toSignedMeasure,
    smul_eq_mul]

/-- For a Bochner-integrable function `φ : ℝ → ℝ`, `φ` is improperly Stieltjes-integrable
against `x ↦ c * x` with integral `c * ∫ x, φ x`. -/
theorem improperStieltjesIntegral_const_mul_id {φ : ℝ → ℝ} (c : ℝ) (hφ : Integrable φ volume) :
    ImproperStieltjesIntegrable φ (fun x ↦ c * x) ∧
      improperStieltjesIntegral φ (fun x ↦ c * x) = c * ∫ x, φ x := by
  refine ImproperStieltjesIntegrable.hasLimit ?_
  have hdom : Tendsto (fun p : ℝ × ℝ ↦ ∫ x, (Ioc p.1 p.2).indicator φ x)
      (atBot ×ˢ atTop) (𝓝 (∫ x, φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖φ x‖)
      (Eventually.of_forall fun p ↦ hφ.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Ioc p.1 p.2 <;> simp [hx])
      hφ.norm
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [(eventually_lt_atBot x).prod_mk (eventually_ge_atTop x)] with p hp
    exact (Set.indicator_of_mem (mem_Ioc.mpr ⟨hp.1, hp.2⟩) φ).symm
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ c * ∫ x in Ioc p.1 p.2, φ x)
      (atBot ×ˢ atTop) (𝓝 (c * ∫ x, φ x)) :=
    (tendsto_const_nhds (x := c)).mul (hdom.congr fun p ↦ integral_indicator measurableSet_Ioc)
  refine hlim.congr' ?_
  filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_mk (eventually_ge_atTop (0 : ℝ))] with p hp
  exact (localStieltjesIntegral_const_mul_id φ c (hp.1.trans hp.2)).symm

private lemma localStieltjesIntegral_of_not (φ h : ℝ → ℝ) {a b : ℝ}
    (hnot : ¬(a ≤ b ∧ BoundedVariationOn h (Icc a b))) :
    localStieltjesIntegral φ h a b = 0 := by
  classical
  change (if hz : a ≤ b ∧ BoundedVariationOn h (Icc a b) then
    ∫ᵛ x in Ioc a b, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hz.2.vectorMeasureIcc hz.1] else 0) = 0
  exact dite_eq_right hnot

/-- Scalar multiplication in the integrand of `localStieltjesIntegral`. -/
theorem localStieltjesIntegral_const_mul (c : ℝ) (φ h : ℝ → ℝ) (a b : ℝ) :
    localStieltjesIntegral (fun x ↦ c * φ x) h a b = c * localStieltjesIntegral φ h a b := by
  classical
  by_cases hab : a ≤ b ∧ BoundedVariationOn h (Icc a b)
  · rw [localStieltjesIntegral_of_le _ _ hab.1 hab.2,
      localStieltjesIntegral_of_le _ _ hab.1 hab.2]
    exact VectorMeasure.integral_const_mul _ c φ
  · rw [localStieltjesIntegral_of_not _ _ hab, localStieltjesIntegral_of_not _ _ hab, mul_zero]

/-- Scalar multiplication in the integrand of `improperStieltjesIntegral`. -/
theorem ImproperStieltjesIntegrable.const_mul {φ h : ℝ → ℝ} (c : ℝ)
    (hφ : ImproperStieltjesIntegrable φ h) :
    ImproperStieltjesIntegrable (fun x ↦ c * φ x) h ∧
      improperStieltjesIntegral (fun x ↦ c * φ x) h = c * improperStieltjesIntegral φ h := by
  obtain ⟨L, hL⟩ := hφ
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral (fun x ↦ c * φ x) h p.1 p.2)
      (atBot ×ˢ atTop) (𝓝 (c * L)) :=
    ((tendsto_const_nhds (x := c)).mul hL).congr fun p ↦
      (localStieltjesIntegral_const_mul c φ h p.1 p.2).symm
  refine ⟨⟨c * L, hlim⟩, ?_⟩
  rw [improperStieltjesIntegral_def, improperStieltjesIntegral_def, hL.limUnder_eq,
    hlim.limUnder_eq]

/-! ### 2. Interval Additivity, Integrator Linearity, and Indefinite Primitives -/

private lemma vectorMeasureIcc_integrable_of_bounded {φ h : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hbv : BoundedVariationOn h (Icc a b))
    (hφ_meas : AEStronglyMeasurable φ ((hbv.vectorMeasureIcc hab).variation.restrict (Ioc a b)))
    (hφ_bdd : ∀ x ∈ Icc a b, |φ x| ≤ C) :
    (hbv.vectorMeasureIcc hab).IntegrableOn φ (Ioc a b) := by
  let μv := (hbv.vectorMeasureIcc hab).variation
  have : IsFiniteMeasure μv := hbv.isFiniteMeasure_variation_vectorMeasureIcc hab
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_Ioc]
  refine (integrable_const C).mono' hφ_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hφ_bdd x (Ioc_subset_Icc_self hx)

private lemma vectorMeasureIcc_integrable_of_continuousOn {φ h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hbv : BoundedVariationOn h (Icc a b)) (hφ : ContinuousOn φ (Icc a b)) :
    (hbv.vectorMeasureIcc hab).IntegrableOn φ (Ioc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  exact vectorMeasureIcc_integrable_of_bounded hab hbv
    ((hφ.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self) hC

private lemma boundedVariationOn_integrable_and_bound {w h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw_bv : BoundedVariationOn w (Icc a b)) (hbv : BoundedVariationOn h (Icc a b)) :
    ((hbv.vectorMeasureIcc hab).Integrable w) ∧ (∃ C : ℝ, ∀ x ∈ Icc a b, |w x| ≤ C) := by
  let wExt : ℝ → ℝ := IccExtend hab (w ∘ Subtype.val)
  have hwExt_sm : StronglyMeasurable wExt := (hw_bv.IccExtend hab).stronglyMeasurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ Icc a b, |w x| ≤ C := by
    refine ⟨|w a| + (eVariationOn w (Icc a b)).toReal, fun x hx ↦ ?_⟩
    have hreal := ENNReal.toReal_mono hw_bv (eVariationOn.edist_le w hx (left_mem_Icc.mpr hab))
    rw [← dist_edist, Real.dist_eq] at hreal
    linarith [abs_sub_abs_le_abs_sub (w x) (w a)]
  have hmeas_int : (hbv.vectorMeasureIcc hab).IntegrableOn w (Ioc a b) := by
    refine vectorMeasureIcc_integrable_of_bounded hab hbv ?_ hC
    exact hwExt_sm.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦
      IccExtend_of_mem hab (w ∘ Subtype.val) (Ioc_subset_Icc_self hx))
  have hint_full : (hbv.vectorMeasureIcc hab).Integrable w := by
    rw [VectorMeasure.Integrable]
    nth_rw 1 [← hbv.vectorMeasureIcc_restrict hab]
    exact hmeas_int
  exact ⟨hint_full, C, hC⟩

private lemma continuous_integrable_and_bound {w h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : ContinuousOn w (Icc a b)) (hbv : BoundedVariationOn h (Icc a b)) :
    ((hbv.vectorMeasureIcc hab).Integrable w) ∧ (∃ C : ℝ, ∀ x ∈ Icc a b, |w x| ≤ C) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hmeas_int := vectorMeasureIcc_integrable_of_continuousOn hab hbv hw
  have hint_full : (hbv.vectorMeasureIcc hab).Integrable w := by
    rw [VectorMeasure.Integrable]
    nth_rw 1 [← hbv.vectorMeasureIcc_restrict hab]
    exact hmeas_int
  exact ⟨hint_full, C, hC⟩

private lemma localStieltjesIntegral_add_adjacent_of_integrableOn {φ h : ℝ → ℝ}
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hint_ac : ((hh_bv a c (hab.trans hbc)).vectorMeasureIcc (hab.trans hbc)).IntegrableOn
      φ (Ioc a c)) :
    localStieltjesIntegral φ h a b + localStieltjesIntegral φ h b c =
      localStieltjesIntegral φ h a c := by
  have hac : a ≤ c := hab.trans hbc
  have hbv_ac := hh_bv a c hac
  have hbv_ab := hh_bv a b hab
  have hbv_bc := hh_bv b c hbc
  have hrc_ac : ∀ x ∈ Icc a c, ContinuousWithinAt h (Icc x c) x := fun x _ ↦
    (hh_rc x).mono Icc_subset_Ici_self
  have hvm_ab : (hbv_ac.vectorMeasureIcc hac).restrict (Ioc a b) = hbv_ab.vectorMeasureIcc hab :=
    (hbv_ac.vectorMeasureIcc_restrict_Ioc hac hrc_ac
      (left_mem_Icc.mpr hac) ⟨hab, hbc⟩ hab).trans
      (BoundedVariationOn.vectorMeasureIcc_congr _ hbv_ab hab (fun _ _ ↦ rfl))
  have hvm_bc : (hbv_ac.vectorMeasureIcc hac).restrict (Ioc b c) = hbv_bc.vectorMeasureIcc hbc :=
    (hbv_ac.vectorMeasureIcc_restrict_Ioc hac hrc_ac
      ⟨hab, hbc⟩ (right_mem_Icc.mpr hac) hbc).trans
      (BoundedVariationOn.vectorMeasureIcc_congr _ hbv_bc hbc (fun _ _ ↦ rfl))
  have hdisj : Disjoint (Ioc a b) (Ioc b c) := Ioc_disjoint_Ioc_of_le le_rfl
  have hunion : Ioc a b ∪ Ioc b c = Ioc a c := Ioc_union_Ioc_eq_Ioc hab hbc
  rw [localStieltjesIntegral_of_le _ _ hab hbv_ab,
    localStieltjesIntegral_of_le _ _ hbc hbv_bc,
    localStieltjesIntegral_of_le _ _ hac hbv_ac]
  have hpart := VectorMeasure.setIntegral_union (B := ContinuousLinearMap.mul ℝ ℝ)
    hdisj measurableSet_Ioc measurableSet_Ioc
    (hint_ac.mono measurableSet_Ioc (Ioc_subset_Ioc_right hbc))
    (hint_ac.mono measurableSet_Ioc (Ioc_subset_Ioc_left hab))
  rw [hunion] at hpart
  have h1 : ∫ᵛ x in Ioc a b, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hbv_ab.vectorMeasureIcc hab] =
      ∫ᵛ x in Ioc a b, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hbv_ac.vectorMeasureIcc hac] := by
    rw [← hvm_ab, VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
  have h2 : ∫ᵛ x in Ioc b c, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hbv_bc.vectorMeasureIcc hbc] =
      ∫ᵛ x in Ioc b c, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hbv_ac.vectorMeasureIcc hac] := by
    rw [← hvm_bc, VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
  rw [h1, h2, ← hpart]

/-- **Interval additivity** for `localStieltjesIntegral`: for locally-BV right-continuous `h` and
continuous `φ` on `[a, c]` with `a ≤ b ≤ c`,
`localStieltjesIntegral φ h a b + localStieltjesIntegral φ h b c = localStieltjesIntegral φ h a c`.
-/
theorem localStieltjesIntegral_add_adjacent {φ h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hφ : ContinuousOn φ (Icc a c)) :
    localStieltjesIntegral φ h a b + localStieltjesIntegral φ h b c =
      localStieltjesIntegral φ h a c :=
  localStieltjesIntegral_add_adjacent_of_integrableOn hh_bv hh_rc hab hbc
    (vectorMeasureIcc_integrable_of_continuousOn (hab.trans hbc) (hh_bv a c (hab.trans hbc)) hφ)

/-- **Interval additivity for locally-BV integrands** in `localStieltjesIntegral`. -/
theorem localStieltjesIntegral_add_adjacent_of_bv {φ h : ℝ → ℝ} (hφ_bv : IsLocallyBV φ)
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    localStieltjesIntegral φ h a b + localStieltjesIntegral φ h b c =
      localStieltjesIntegral φ h a c :=
  localStieltjesIntegral_add_adjacent_of_integrableOn hh_bv hh_rc hab hbc
    ((boundedVariationOn_integrable_and_bound (hab.trans hbc) (hφ_bv a c (hab.trans hbc))
      (hh_bv a c (hab.trans hbc))).1.integrableOn)

/-- Additivity in the integrand of `localStieltjesIntegral` for continuous integrands. -/
theorem localStieltjesIntegral_add {φ₁ φ₂ h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    {a b : ℝ} (hab : a ≤ b) (hφ₁ : ContinuousOn φ₁ (Icc a b))
    (hφ₂ : ContinuousOn φ₂ (Icc a b)) :
    localStieltjesIntegral (fun x ↦ φ₁ x + φ₂ x) h a b =
      localStieltjesIntegral φ₁ h a b + localStieltjesIntegral φ₂ h a b := by
  have hbv := hh_bv a b hab
  rw [localStieltjesIntegral_of_le _ _ hab hbv, localStieltjesIntegral_of_le _ _ hab hbv,
    localStieltjesIntegral_of_le _ _ hab hbv]
  exact VectorMeasure.integral_fun_add
    (vectorMeasureIcc_integrable_of_continuousOn hab hbv hφ₁)
    (vectorMeasureIcc_integrable_of_continuousOn hab hbv hφ₂)

/-- Subtractivity in the integrand of `localStieltjesIntegral` for continuous integrands. -/
theorem localStieltjesIntegral_sub {φ₁ φ₂ h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    {a b : ℝ} (hab : a ≤ b) (hφ₁ : ContinuousOn φ₁ (Icc a b))
    (hφ₂ : ContinuousOn φ₂ (Icc a b)) :
    localStieltjesIntegral (fun x ↦ φ₁ x - φ₂ x) h a b =
      localStieltjesIntegral φ₁ h a b - localStieltjesIntegral φ₂ h a b := by
  have heq : (fun x ↦ φ₁ x - φ₂ x) = fun x ↦ φ₁ x + (-1 : ℝ) * φ₂ x := by ext; ring
  have hneg : ContinuousOn (fun x ↦ (-1 : ℝ) * φ₂ x) (Icc a b) := continuousOn_const.mul hφ₂
  rw [heq, localStieltjesIntegral_add hh_bv hab hφ₁ hneg, localStieltjesIntegral_const_mul]
  ring

/-- Additivity of improper Lebesgue–Stieltjes integrals for continuous integrands. -/
theorem ImproperStieltjesIntegrable.add {φ₁ φ₂ h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    (h₁ : ImproperStieltjesIntegrable φ₁ h) (h₂ : ImproperStieltjesIntegrable φ₂ h) :
    ImproperStieltjesIntegrable (fun x ↦ φ₁ x + φ₂ x) h ∧
      improperStieltjesIntegral (fun x ↦ φ₁ x + φ₂ x) h =
        improperStieltjesIntegral φ₁ h + improperStieltjesIntegral φ₂ h := by
  obtain ⟨L₁, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂⟩ := h₂
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ localStieltjesIntegral (fun x ↦ φ₁ x + φ₂ x) h p.1 p.2)
      (atBot ×ˢ atTop) (𝓝 (L₁ + L₂)) := by
    refine (hL₁.add hL₂).congr' ?_
    filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_mk (eventually_ge_atTop (0 : ℝ))] with p hp
    exact (localStieltjesIntegral_add hh_bv (hp.1.trans hp.2) hφ₁_cont.continuousOn
      hφ₂_cont.continuousOn).symm
  refine ⟨⟨L₁ + L₂, hlim⟩, ?_⟩
  rw [improperStieltjesIntegral_def, improperStieltjesIntegral_def, improperStieltjesIntegral_def,
    hL₁.limUnder_eq, hL₂.limUnder_eq, hlim.limUnder_eq]

/-- Subtractivity of improper Lebesgue–Stieltjes integrals for continuous integrands. -/
theorem ImproperStieltjesIntegrable.sub {φ₁ φ₂ h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    (h₁ : ImproperStieltjesIntegrable φ₁ h) (h₂ : ImproperStieltjesIntegrable φ₂ h) :
    ImproperStieltjesIntegrable (fun x ↦ φ₁ x - φ₂ x) h ∧
      improperStieltjesIntegral (fun x ↦ φ₁ x - φ₂ x) h =
        improperStieltjesIntegral φ₁ h - improperStieltjesIntegral φ₂ h := by
  obtain ⟨h2m, h2m_val⟩ := h₂.const_mul (-1)
  have heq : (fun x ↦ φ₁ x - φ₂ x) = fun x ↦ φ₁ x + (-1 : ℝ) * φ₂ x := by ext; ring
  have hneg : Continuous (fun x ↦ (-1 : ℝ) * φ₂ x) := continuous_const.mul hφ₂_cont
  have hsum := h₁.add hh_bv hφ₁_cont hneg h2m
  rw [heq]
  refine ⟨hsum.1, ?_⟩
  rw [hsum.2, h2m_val]; ring

/-- On a zero-length interval `[a, a]`, `localStieltjesIntegral φ h a a = 0`. -/
@[simp]
theorem localStieltjesIntegral_self (φ h : ℝ → ℝ) (a : ℝ) :
    localStieltjesIntegral φ h a a = 0 := by
  classical
  by_cases hbv : BoundedVariationOn h (Icc a a)
  · rw [localStieltjesIntegral_of_le _ _ le_rfl hbv, hbv.vectorMeasureIcc_self]; simp
  · exact localStieltjesIntegral_of_not φ h fun hc ↦ hbv hc.2

/-- Agreement on `(a, b]` yields equal local Lebesgue–Stieltjes integrals. -/
theorem localStieltjesIntegral_congr_fun {φ₁ φ₂ h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    {a b : ℝ} (hab : a ≤ b) (heq : EqOn φ₁ φ₂ (Ioc a b)) :
    localStieltjesIntegral φ₁ h a b = localStieltjesIntegral φ₂ h a b := by
  have hbv := hh_bv a b hab
  rw [localStieltjesIntegral_of_le _ _ hab hbv, localStieltjesIntegral_of_le _ _ hab hbv]
  exact VectorMeasure.setIntegral_congr_fun heq

/-- Adding a constant to a right-continuous locally-BV integrator leaves `localStieltjesIntegral`
unchanged. -/
theorem localStieltjesIntegral_add_const_right (φ : ℝ → ℝ) {h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    localStieltjesIntegral φ (fun x ↦ h x + c) a b = localStieltjesIntegral φ h a b := by
  have hbv1 := hh_bv a b hab
  have hbv2 : BoundedVariationOn (fun x ↦ h x + c) (Icc a b) :=
    hh_bv.add (isLocallyBV_const c) a b hab
  have hrc2 : ∀ z, ContinuousWithinAt (fun x ↦ h x + c) (Ici z) z :=
    fun z ↦ (hh_rc z).add continuousWithinAt_const
  have hvm : hbv2.vectorMeasureIcc hab = hbv1.vectorMeasureIcc hab := by
    refine VectorMeasure.ext_of_restrict_Ioc hab (hbv2.vectorMeasureIcc_restrict hab)
      (hbv1.vectorMeasureIcc_restrict hab) fun x hx ↦ ?_
    rw [hbv2.vectorMeasureIcc_Ioc hab ((hrc2 a).mono Icc_subset_Ici_self)
        ((hrc2 x).mono Icc_subset_Ici_self) (left_mem_Icc.mpr hab) hx hx.1,
      hbv1.vectorMeasureIcc_Ioc hab ((hh_rc a).mono Icc_subset_Ici_self)
        ((hh_rc x).mono Icc_subset_Ici_self) (left_mem_Icc.mpr hab) hx hx.1]
    ring
  rw [localStieltjesIntegral_of_le _ _ hab hbv2, localStieltjesIntegral_of_le _ _ hab hbv1, hvm]

/-- Negating a right-continuous locally-BV integrator negates `localStieltjesIntegral`. -/
theorem localStieltjesIntegral_neg_right (φ : ℝ → ℝ) {h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) {a b : ℝ} (hab : a ≤ b) :
    localStieltjesIntegral φ (-h) a b = -localStieltjesIntegral φ h a b := by
  have hbv1 := hh_bv a b hab
  have hbv2 : BoundedVariationOn (-h) (Icc a b) := hh_bv.neg a b hab
  have hrc2 : ∀ z, ContinuousWithinAt (-h) (Ici z) z := fun z ↦ (hh_rc z).neg
  have hvm : hbv2.vectorMeasureIcc hab = -(hbv1.vectorMeasureIcc hab) := by
    refine VectorMeasure.ext_of_restrict_Ioc hab (hbv2.vectorMeasureIcc_restrict hab)
      (by
        ext s hs
        rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs, neg_apply, neg_apply]
        congr 1
        rw [← VectorMeasure.restrict_apply _ measurableSet_Ioc hs,
          hbv1.vectorMeasureIcc_restrict hab]) fun x hx ↦ ?_
    rw [hbv2.vectorMeasureIcc_Ioc hab ((hrc2 a).mono Icc_subset_Ici_self)
        ((hrc2 x).mono Icc_subset_Ici_self) (left_mem_Icc.mpr hab) hx hx.1,
      neg_apply, hbv1.vectorMeasureIcc_Ioc hab ((hh_rc a).mono Icc_subset_Ici_self)
        ((hh_rc x).mono Icc_subset_Ici_self) (left_mem_Icc.mpr hab) hx hx.1]
    simp only [Pi.neg_apply]; ring
  rw [localStieltjesIntegral_of_le _ _ hab hbv2, localStieltjesIntegral_of_le _ _ hab hbv1, hvm]
  have hneg_res : (-(hbv1.vectorMeasureIcc hab)).restrict (Ioc a b) =
      -((hbv1.vectorMeasureIcc hab).restrict (Ioc a b)) := by
    ext s hs
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs, neg_apply, neg_apply,
      VectorMeasure.restrict_apply _ measurableSet_Ioc hs]
  change ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; (-(hbv1.vectorMeasureIcc hab)).restrict (Ioc a b)]
      = _
  rw [hneg_res, VectorMeasure.integral_neg_vectorMeasure]

/-- For continuous monotone `m : ℝ → ℝ`, `localStieltjesIntegral φ m a b` coincides with the
set Bochner integral against the Stieltjes measure `(stieltjesOfMonotoneContinuous m ...).measure`
over `Ioc a b`. -/
theorem localStieltjesIntegral_stieltjesOfMonotoneContinuous (φ : ℝ → ℝ) {m : ℝ → ℝ}
    (hm_mono : Monotone m) (hm_cont : Continuous m) {a b : ℝ} (hab : a ≤ b) :
    localStieltjesIntegral φ m a b =
      ∫ x in Ioc a b, φ x ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure := by
  let sm := stieltjesOfMonotoneContinuous m hm_mono hm_cont
  have : IsFiniteMeasure (sm.measure.restrict (Ioc a b)) :=
    ⟨by simp [StieltjesFunction.measure_Ioc]⟩
  have hres : (sm.measure.restrict (Ioc a b)).toSignedMeasure.restrict (Ioc a b) =
      (sm.measure.restrict (Ioc a b)).toSignedMeasure := by
    ext s hs
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs,
      Measure.toSignedMeasure_apply_measurable (hs.inter measurableSet_Ioc),
      Measure.toSignedMeasure_apply_measurable hs, measureReal_def, measureReal_def,
      Measure.restrict_apply hs, Measure.restrict_apply (hs.inter measurableSet_Ioc),
      inter_assoc, inter_self]
  have hbv := hm_mono.isLocallyBV a b hab
  have hvm : hbv.vectorMeasureIcc hab = (sm.measure.restrict (Ioc a b)).toSignedMeasure := by
    refine VectorMeasure.ext_of_restrict_Ioc hab (hbv.vectorMeasureIcc_restrict hab) hres
      fun x hx ↦ ?_
    rw [hbv.vectorMeasureIcc_Ioc hab hm_cont.continuousWithinAt hm_cont.continuousWithinAt
        (left_mem_Icc.mpr hab) hx hx.1,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_left hx.2,
      StieltjesFunction.measure_Ioc, stieltjesOfMonotoneContinuous_apply,
      stieltjesOfMonotoneContinuous_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr (hm_mono hx.1))]
  rw [localStieltjesIntegral_of_le _ _ hab hbv, hvm]
  change ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
      (sm.measure.restrict (Ioc a b)).toSignedMeasure.restrict (Ioc a b)] = _
  rw [hres, VectorMeasure.integral_mul_toSignedMeasure]

private lemma localStieltjesIntegral_eq_vectorMeasure_integral_subinterval {φ h : ℝ → ℝ}
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    {a b c d : ℝ} (hab : a ≤ b) (hca : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    localStieltjesIntegral φ h c d =
      ∫ᵛ x in Ioc c d, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hh_bv a b hab).vectorMeasureIcc hab] := by
  have hbv_ab := hh_bv a b hab
  have hbv_cd := hh_bv c d hcd
  have hrc_ab : ∀ x ∈ Icc a b, ContinuousWithinAt h (Icc x b) x := fun x _ ↦
    (hh_rc x).mono Icc_subset_Ici_self
  have hvm_cd : (hbv_ab.vectorMeasureIcc hab).restrict (Ioc c d) =
      hbv_cd.vectorMeasureIcc hcd :=
    (hbv_ab.vectorMeasureIcc_restrict_Ioc hab hrc_ab ⟨hca, hcd.trans hdb⟩ ⟨hca.trans hcd, hdb⟩
      hcd).trans (BoundedVariationOn.vectorMeasureIcc_congr _ hbv_cd hcd (fun _ _ ↦ rfl))
  rw [localStieltjesIntegral_of_le _ _ hcd hbv_cd, ← hvm_cd,
    VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]

private lemma eVariationOn_le_of_monotone_bound {H M : ℝ → ℝ} {s : Set ℝ}
    (hH_le : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → |H y - H x| ≤ M y - M x) :
    eVariationOn H s ≤ eVariationOn M s := by
  refine iSup_le fun p ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (eVariationOn.sum_le p.2.2.1 p.2.2.2)
  have hu : p.2.1 i ≤ p.2.1 (i + 1) := p.2.2.1 (Nat.le_succ i)
  have hle := hH_le _ (p.2.2.2 i) _ (p.2.2.2 (i + 1)) hu
  have hM_nn : 0 ≤ M (p.2.1 (i + 1)) - M (p.2.1 i) := (abs_nonneg _).trans hle
  calc edist (H (p.2.1 (i + 1))) (H (p.2.1 i))
      = ENNReal.ofReal |H (p.2.1 (i + 1)) - H (p.2.1 i)| := by
        rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (M (p.2.1 (i + 1)) - M (p.2.1 i)) := ENNReal.ofReal_le_ofReal hle
    _ = edist (M (p.2.1 (i + 1))) (M (p.2.1 i)) := by
        rw [edist_dist, Real.dist_eq, abs_of_nonneg hM_nn]

private lemma norm_clm_mul_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
  have h : ‖ContinuousLinearMap.mul ℝ ℝ‖₊ = 1 := ContinuousLinearMap.opNNNorm_mul ℝ ℝ
  exact_mod_cast h.le

private lemma isLocallyBV_localStieltjesIntegral_right_aux {w h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) (a₀ : ℝ)
    (hw_add : ∀ a b c, a ≤ b → b ≤ c →
      localStieltjesIntegral w h a b + localStieltjesIntegral w h b c =
        localStieltjesIntegral w h a c)
    (hw_bdd : ∀ a b, a ≤ b → ∃ C : ℝ, ∀ x ∈ Icc a b, |w x| ≤ C) :
    IsLocallyBV (fun x ↦ localStieltjesIntegral w h a₀ x) := by
  intro a b hab
  have ha₁ : min a a₀ ≤ a₀ := min_le_right _ _
  have hb₁ : a₀ ≤ max b a₀ := le_max_right _ _
  have hle : min a a₀ ≤ max b a₀ := ha₁.trans hb₁
  have hbv_full := hh_bv (min a a₀) (max b a₀) hle
  let μ_full := hbv_full.vectorMeasureIcc hle
  let μv := μ_full.variation
  have : IsFiniteMeasure μv := hbv_full.isFiniteMeasure_variation_vectorMeasureIcc hle
  obtain ⟨C, hC⟩ := hw_bdd (min a a₀) (max b a₀) hle
  have hC_nn : 0 ≤ C := (abs_nonneg (w a₀)).trans (hC a₀ ⟨ha₁, hb₁⟩)
  let M : ℝ → ℝ := fun x ↦ C * μv.real (Ioc (min a a₀) x)
  have hM_mono : Monotone M := fun x y hxy ↦
    mul_le_mul_of_nonneg_left (measureReal_mono (Ioc_subset_Ioc_right hxy)) hC_nn
  have hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      |localStieltjesIntegral w h a₀ y - localStieltjesIntegral w h a₀ x| ≤ M y - M x := by
    intro x hx y hy hxy
    have hsub_le : |localStieltjesIntegral w h a₀ y - localStieltjesIntegral w h a₀ x| ≤
        C * μv.real (Ioc x y) := by
      by_cases hx0 : a₀ ≤ x
      · have heq : localStieltjesIntegral w h a₀ y - localStieltjesIntegral w h a₀ x =
            localStieltjesIntegral w h x y := by linarith [hw_add a₀ x y hx0 hxy]
        rw [heq, localStieltjesIntegral_eq_vectorMeasure_integral_subinterval hh_bv hh_rc hle
          ((min_le_left _ _).trans hx.1) hxy (hy.2.trans (le_max_left _ _))]
        have hnorm := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := μ_full)
          (B := ContinuousLinearMap.mul ℝ ℝ) (s := Ioc x y) (C := C) fun t ht ↦ by
            rw [Real.norm_eq_abs]
            exact hC t ⟨((min_le_left _ _).trans hx.1).trans ht.1.le,
              ht.2.trans (hy.2.trans (le_max_left _ _))⟩
        exact hnorm.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left norm_clm_mul_le_one hC_nn) measureReal_nonneg).trans_eq
          (by ring))
      · have hx_le0 : x ≤ a₀ := (not_le.mp hx0).le
        have hx0_val : localStieltjesIntegral w h a₀ x = 0 :=
          localStieltjesIntegral_of_not w h fun hc ↦ hx0 hc.1
        rw [hx0_val, sub_zero]
        by_cases hy0 : a₀ ≤ y
        · rw [localStieltjesIntegral_eq_vectorMeasure_integral_subinterval hh_bv hh_rc hle
            ha₁ hy0 (hy.2.trans (le_max_left _ _))]
          have hnorm := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := μ_full)
            (B := ContinuousLinearMap.mul ℝ ℝ) (s := Ioc a₀ y) (C := C) fun t ht ↦ by
              rw [Real.norm_eq_abs]
              exact hC t ⟨ha₁.trans ht.1.le, ht.2.trans (hy.2.trans (le_max_left _ _))⟩
          calc |∫ᵛ t in Ioc a₀ y, w t ∂[ContinuousLinearMap.mul ℝ ℝ; μ_full]|
              ≤ C * ‖ContinuousLinearMap.mul ℝ ℝ‖ * μv.real (Ioc a₀ y) := hnorm
            _ ≤ C * 1 * μv.real (Ioc a₀ y) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left norm_clm_mul_le_one hC_nn)
                  measureReal_nonneg
            _ = C * μv.real (Ioc a₀ y) := by ring
            _ ≤ C * μv.real (Ioc x y) :=
                mul_le_mul_of_nonneg_left (measureReal_mono (Ioc_subset_Ioc_left hx_le0)) hC_nn
        · have hy0_val : localStieltjesIntegral w h a₀ y = 0 :=
            localStieltjesIntegral_of_not w h fun hc ↦ hy0 hc.1
          rw [hy0_val, abs_zero]
          exact mul_nonneg hC_nn measureReal_nonneg
    refine hsub_le.trans_eq ?_
    dsimp only [M]
    have ha1_x : min a a₀ ≤ x := (min_le_left _ _).trans hx.1
    rw [← mul_sub, ← Ioc_union_Ioc_eq_Ioc ha1_x hxy,
      measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      add_sub_cancel_left]
  exact ne_top_of_le_ne_top (hM_mono.isLocallyBV a b hab) (eVariationOn_le_of_monotone_bound hbound)

/-- Indefinite signed Stieltjes primitives $H(x) = \int_{(a_0, x]} w(t)\,dh(t)$ remain locally
bounded variation on $\mathbb{R}$ when $w$ is continuous and $h$ is locally BV and
right-continuous. -/
theorem isLocallyBV_localStieltjesIntegral_right {w h : ℝ → ℝ} (hw : Continuous w)
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) (a₀ : ℝ) :
    IsLocallyBV (fun x ↦ localStieltjesIntegral w h a₀ x) :=
  isLocallyBV_localStieltjesIntegral_right_aux hh_bv hh_rc a₀
    (fun _ _ _ hab hbc ↦ localStieltjesIntegral_add_adjacent hh_bv hh_rc hab hbc hw.continuousOn)
    fun _ _ _ ↦ isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn

/-- Indefinite signed Stieltjes primitives $H(x) = \int_{(a_0, x]} w(t)\,dh(t)$ remain locally
bounded variation on $\mathbb{R}$ when $w$ is locally BV and $h$ is locally BV and
right-continuous. -/
theorem isLocallyBV_localStieltjesIntegral_right_of_bv {w h : ℝ → ℝ} (hw : IsLocallyBV w)
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) (a₀ : ℝ) :
    IsLocallyBV (fun x ↦ localStieltjesIntegral w h a₀ x) :=
  isLocallyBV_localStieltjesIntegral_right_aux hh_bv hh_rc a₀
    (fun _ _ _ hab hbc ↦ localStieltjesIntegral_add_adjacent_of_bv hw hh_bv hh_rc hab hbc)
    fun a b hab ↦ (boundedVariationOn_integrable_and_bound hab (hw a b hab) (hh_bv a b hab)).2

private lemma continuousWithinAt_localStieltjesIntegral_right_aux {w h : ℝ → ℝ}
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) (a₀ : ℝ)
    (hw_add : ∀ a b c, a ≤ b → b ≤ c →
      localStieltjesIntegral w h a b + localStieltjesIntegral w h b c =
        localStieltjesIntegral w h a c)
    (hw_bdd : ∀ a b, a ≤ b → ∃ C : ℝ, ∀ x ∈ Icc a b, |w x| ≤ C)
    (z : ℝ) :
    ContinuousWithinAt (fun x ↦ localStieltjesIntegral w h a₀ x) (Ici z) z := by
  by_cases hza₀ : z < a₀
  · have hmem : Ici z ∩ Iio a₀ ∈ 𝓝[≥] z := inter_mem_nhdsWithin _ (Iio_mem_nhds hza₀)
    refine (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Ici z) z).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun y hy ↦ ?_) ?_
    · exact localStieltjesIntegral_of_not w h fun hc ↦ not_le.mpr hy.2 hc.1
    · exact localStieltjesIntegral_of_not w h fun hc ↦ not_le.mpr hza₀ hc.1
  · have ha₀z : a₀ ≤ z := not_lt.mp hza₀
    have hle : z ≤ z + 1 := by linarith
    have hbv := hh_bv z (z + 1) hle
    let μ_full := hbv.vectorMeasureIcc hle
    let μv := μ_full.variation
    have : IsFiniteMeasure μv := hbv.isFiniteMeasure_variation_vectorMeasureIcc hle
    obtain ⟨C, hC⟩ := hw_bdd z (z + 1) hle
    have hC_nn : 0 ≤ C := (abs_nonneg (w z)).trans (hC z (left_mem_Icc.mpr hle))
    have hlim_seq : Tendsto (fun n : ℕ ↦ μv.real (Ioc z (z + 1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h_inter : (⋂ n : ℕ, Ioc z (z + 1 / ((n : ℝ) + 1))) = ∅ := by
        ext t
        simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
        by_cases hzt : z < t
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hzt)
          exact ⟨n, fun h ↦ not_le.mpr (by linarith : z + 1 / ((n : ℝ) + 1) < t) h.2⟩
        · exact ⟨0, fun h ↦ hzt h.1⟩
      have h_anti : Antitone (fun n : ℕ ↦ Ioc z (z + 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
        Ioc_subset_Ioc_right (add_le_add_right (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)) z)
      have htend := tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Ioc.nullMeasurableSet)
        h_anti ⟨0, measure_ne_top μv _⟩
      rw [h_inter, measure_empty] at htend
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hlim_seq.eventually (gt_mem_nhds (by positivity : 0 < ε / (C + 1)))).exists
    let δ : ℝ := min 1 (1 / ((N : ℝ) + 1))
    refine ⟨δ, lt_min zero_lt_one (by positivity), fun y hy hyd ↦ ?_⟩
    have hy_ge : z ≤ y := hy
    have hyd' : |y - z| < δ := by simpa [Real.dist_eq] using hyd
    have hy_lt1 : y < z + 1 := by
      linarith [(abs_lt.mp hyd').2, min_le_left (1 : ℝ) (1 / ((N : ℝ) + 1))]
    have hy_ltN : y < z + 1 / ((N : ℝ) + 1) := by
      linarith [(abs_lt.mp hyd').2, min_le_right (1 : ℝ) (1 / ((N : ℝ) + 1))]
    have hdiff : localStieltjesIntegral w h a₀ y - localStieltjesIntegral w h a₀ z =
        localStieltjesIntegral w h z y := by
      linarith [hw_add a₀ z y ha₀z hy_ge]
    rw [Real.dist_eq, hdiff,
      localStieltjesIntegral_eq_vectorMeasure_integral_subinterval hh_bv hh_rc hle le_rfl hy_ge
        hy_lt1.le]
    have hnorm := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := μ_full)
      (B := ContinuousLinearMap.mul ℝ ℝ) (s := Ioc z y) (C := C) fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hC t ⟨ht.1.le, ht.2.trans hy_lt1.le⟩
    calc |∫ᵛ t in Ioc z y, w t ∂[ContinuousLinearMap.mul ℝ ℝ; μ_full]|
        ≤ C * ‖ContinuousLinearMap.mul ℝ ℝ‖ * μv.real (Ioc z y) := hnorm
      _ ≤ C * 1 * μv.real (Ioc z y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left norm_clm_mul_le_one hC_nn)
            measureReal_nonneg
      _ = C * μv.real (Ioc z y) := by ring
      _ ≤ C * μv.real (Ioc z (z + 1 / ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (measureReal_mono (Ioc_subset_Ioc_right hy_ltN.le)) hC_nn
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hN.le hC_nn
      _ < (C + 1) * (ε / (C + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Indefinite signed Stieltjes primitives $H(x) = \int_{(a_0, x]} w(t)\,dh(t)$ are
right-continuous everywhere on $\mathbb{R}$ when $w$ is continuous and $h$ is locally BV and
right-continuous. -/
theorem continuousWithinAt_localStieltjesIntegral_right {w h : ℝ → ℝ} (hw : Continuous w)
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) (a₀ z : ℝ) :
    ContinuousWithinAt (fun x ↦ localStieltjesIntegral w h a₀ x) (Ici z) z :=
  continuousWithinAt_localStieltjesIntegral_right_aux hh_bv hh_rc a₀
    (fun _ _ _ hab hbc ↦ localStieltjesIntegral_add_adjacent hh_bv hh_rc hab hbc hw.continuousOn)
    (fun _ _ _ ↦ isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn) z

/-- Indefinite signed Stieltjes primitives $H(x) = \int_{(a_0, x]} w(t)\,dh(t)$ are
right-continuous everywhere on $\mathbb{R}$ when $w$ is locally BV and $h$ is locally BV and
right-continuous. -/
theorem continuousWithinAt_localStieltjesIntegral_right_of_bv {w h : ℝ → ℝ} (hw : IsLocallyBV w)
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) (a₀ z : ℝ) :
    ContinuousWithinAt (fun x ↦ localStieltjesIntegral w h a₀ x) (Ici z) z :=
  continuousWithinAt_localStieltjesIntegral_right_aux hh_bv hh_rc a₀
    (fun _ _ _ hab hbc ↦ localStieltjesIntegral_add_adjacent_of_bv hw hh_bv hh_rc hab hbc)
    (fun a b hab ↦ (boundedVariationOn_integrable_and_bound hab (hw a b hab) (hh_bv a b hab)).2) z

private lemma localStieltjesIntegral_comp_primitive_aux {f w h : ℝ → ℝ}
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    {a₀ a b : ℝ} (ha₀ : a₀ ≤ a) (hab : a ≤ b)
    (hH_bv : IsLocallyBV (fun x ↦ localStieltjesIntegral w h a₀ x))
    (hH_rc : ∀ z, ContinuousWithinAt (fun x ↦ localStieltjesIntegral w h a₀ x) (Ici z) z)
    (hw_add : ∀ x y z, x ≤ y → y ≤ z →
      localStieltjesIntegral w h x y + localStieltjesIntegral w h y z =
        localStieltjesIntegral w h x z)
    (hw_int : ((hh_bv a b hab).vectorMeasureIcc hab).Integrable w) :
    localStieltjesIntegral f (fun x ↦ localStieltjesIntegral w h a₀ x) a b =
      localStieltjesIntegral (fun x ↦ f x * w x) h a b := by
  let H : ℝ → ℝ := fun x ↦ localStieltjesIntegral w h a₀ x
  let hbv_H := hH_bv a b hab
  let hbv_h := hh_bv a b hab
  let μ_H := hbv_H.vectorMeasureIcc hab
  let μ_h := hbv_h.vectorMeasureIcc hab
  let ν := μ_h.withDensity w (ContinuousLinearMap.mul ℝ ℝ)
  have hν_res : ν.restrict (Ioc a b) = ν := by
    ext s hs
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs,
      VectorMeasure.withDensity_apply hw_int, VectorMeasure.withDensity_apply hw_int]
    change ∫ᵛ x in s ∩ Ioc a b, w x ∂[ContinuousLinearMap.mul ℝ ℝ; μ_h] =
      ∫ᵛ x in s, w x ∂[ContinuousLinearMap.mul ℝ ℝ; μ_h]
    rw [← VectorMeasure.integral_indicator (hs.inter measurableSet_Ioc),
      ← VectorMeasure.integral_indicator hs]
    have hvar_zero : μ_h.variation (Ioc a b)ᶜ = 0 := by
      have h1 : μ_h.variation = μ_h.variation.restrict (Ioc a b) := by
        dsimp only [μ_h]
        rw [← VectorMeasure.variation_restrict measurableSet_Ioc,
          hbv_h.vectorMeasureIcc_restrict hab]
      rw [h1, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty]
    refine VectorMeasure.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hvar_zero] with x hx
    have hx' : x ∈ Ioc a b := Classical.byContradiction hx
    by_cases hxs : x ∈ s <;> simp [hxs, hx']
  have hvm : μ_H = ν := by
    refine VectorMeasure.ext_of_restrict_Ioc hab (hbv_H.vectorMeasureIcc_restrict hab) hν_res
      fun x hx ↦ ?_
    rw [hbv_H.vectorMeasureIcc_Ioc hab ((hH_rc a).mono Icc_subset_Ici_self)
        ((hH_rc x).mono Icc_subset_Ici_self) (left_mem_Icc.mpr hab) hx hx.1,
      VectorMeasure.withDensity_apply hw_int]
    have hdiff : H x - H a = localStieltjesIntegral w h a x := by
      dsimp only [H]; linarith [hw_add a₀ a x ha₀ hx.1]
    rw [hdiff, localStieltjesIntegral_eq_vectorMeasure_integral_subinterval hh_bv hh_rc hab le_rfl
      hx.1 hx.2]
  dsimp only [μ_H, μ_h] at hvm ν
  rw [localStieltjesIntegral_of_le _ _ hab hbv_H, localStieltjesIntegral_of_le _ _ hab hbv_h, hvm,
    ← VectorMeasure.integral_indicator measurableSet_Ioc,
    ← VectorMeasure.integral_indicator measurableSet_Ioc,
    VectorMeasure.integral_withDensity_mul hw_int]
  congr 1; ext x; by_cases hx : x ∈ Ioc a b <;> simp [hx]

/-- **Chain rule for continuous indefinite Stieltjes primitives**: for `a₀ ≤ a ≤ b`, continuous `w`,
and right-continuous locally-BV `h`, integrating any `f : ℝ → ℝ` against the primitive
$H(x) = \int_{(a_0, x]} w(t)\,dh(t)$ equals $\int_{(a, b]} f(x) w(x)\,dh(x)$. -/
theorem localStieltjesIntegral_comp_primitive (f : ℝ → ℝ) {w h : ℝ → ℝ} (hw : Continuous w)
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    {a₀ a b : ℝ} (ha₀ : a₀ ≤ a) (hab : a ≤ b) :
    localStieltjesIntegral f (fun x ↦ localStieltjesIntegral w h a₀ x) a b =
      localStieltjesIntegral (fun x ↦ f x * w x) h a b :=
  localStieltjesIntegral_comp_primitive_aux hh_bv hh_rc ha₀ hab
    (isLocallyBV_localStieltjesIntegral_right hw hh_bv hh_rc a₀)
    (continuousWithinAt_localStieltjesIntegral_right hw hh_bv hh_rc a₀)
    (fun _ _ _ h1 h2 ↦ localStieltjesIntegral_add_adjacent hh_bv hh_rc h1 h2 hw.continuousOn)
    (continuous_integrable_and_bound hab hw.continuousOn (hh_bv a b hab)).1

/-- **Chain rule for locally-BV indefinite Stieltjes primitives**: for `a₀ ≤ a ≤ b`, locally-BV `w`,
and right-continuous locally-BV `h`, integrating any `f : ℝ → ℝ` against the primitive
$H(x) = \int_{(a_0, x]} w(t)\,dh(t)$ equals $\int_{(a, b]} f(x) w(x)\,dh(x)$. -/
theorem localStieltjesIntegral_comp_primitive_of_bv (f : ℝ → ℝ) {w h : ℝ → ℝ} (hw : IsLocallyBV w)
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    {a₀ a b : ℝ} (ha₀ : a₀ ≤ a) (hab : a ≤ b) :
    localStieltjesIntegral f (fun x ↦ localStieltjesIntegral w h a₀ x) a b =
      localStieltjesIntegral (fun x ↦ f x * w x) h a b :=
  localStieltjesIntegral_comp_primitive_aux hh_bv hh_rc ha₀ hab
    (isLocallyBV_localStieltjesIntegral_right_of_bv hw hh_bv hh_rc a₀)
    (continuousWithinAt_localStieltjesIntegral_right_of_bv hw hh_bv hh_rc a₀)
    (fun _ _ _ h1 h2 ↦ localStieltjesIntegral_add_adjacent_of_bv hw hh_bv hh_rc h1 h2)
    (boundedVariationOn_integrable_and_bound hab (hw a b hab) (hh_bv a b hab)).1

/-- Substitution of an integrator `H` whose increments on `[a, b]` coincide with
`localStieltjesIntegral w h` for a locally-BV weight `w`. -/
theorem localStieltjesIntegral_eq_of_sub_eq_bv (f : ℝ → ℝ) {H w h : ℝ → ℝ}
    (hw : IsLocallyBV w) (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    {a b : ℝ} (hab : a ≤ b)
    (hrep : ∀ x ∈ Icc a b, H x - H a = localStieltjesIntegral w h a x) :
    localStieltjesIntegral f H a b = localStieltjesIntegral (fun x ↦ f x * w x) h a b := by
  let P : ℝ → ℝ := fun x ↦ localStieltjesIntegral w h a x + H a
  have hP_bv : IsLocallyBV P :=
    (isLocallyBV_localStieltjesIntegral_right_of_bv hw hh_bv hh_rc a).add (isLocallyBV_const (H a))
  have hHP_eq : EqOn H P (Icc a b) := fun x hx ↦ by
    dsimp only [P]; linarith [hrep x hx]
  have hbv_H : BoundedVariationOn H (Icc a b) := (hP_bv a b hab).congr hHP_eq.symm
  have hbv_P := hP_bv a b hab
  have hvm : hbv_H.vectorMeasureIcc hab = hbv_P.vectorMeasureIcc hab :=
    BoundedVariationOn.vectorMeasureIcc_congr hbv_H hbv_P hab hHP_eq
  rw [localStieltjesIntegral_of_le _ _ hab hbv_H, hvm, ← localStieltjesIntegral_of_le _ _ hab hbv_P,
    localStieltjesIntegral_add_const_right f
      (isLocallyBV_localStieltjesIntegral_right_of_bv hw hh_bv hh_rc a)
      (continuousWithinAt_localStieltjesIntegral_right_of_bv hw hh_bv hh_rc a) (H a) hab]
  exact localStieltjesIntegral_comp_primitive_of_bv f hw hh_bv hh_rc le_rfl hab

/-! ### 3. Integration by Parts for Continuous Integrators and $C^1([0, 1]) \circ F$ -/

/-- **General Lebesgue–Stieltjes integration by parts** for continuous locally-BV `m` against
right-continuous locally-BV `h`: for every `a ≤ b`,
`localStieltjesIntegral m h a b = m b * h b - m a * h a - localStieltjesIntegral h m a b`. -/
theorem localStieltjesIntegral_ibp_continuous {m h : ℝ → ℝ} (hm_bv : IsLocallyBV m)
    (hm_cont : Continuous m) (hh_bv : IsLocallyBV h)
    (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) {a b : ℝ} (hab : a ≤ b) :
    localStieltjesIntegral m h a b = m b * h b - m a * h a - localStieltjesIntegral h m a b := by
  let mExt : ℝ → ℝ := IccExtend hab (m ∘ Subtype.val)
  let hExt : ℝ → ℝ := IccExtend hab (h ∘ Subtype.val)
  have hm_ext_bv : BoundedVariationOn mExt univ := (hm_bv a b hab).IccExtend hab
  have hh_ext_bv : BoundedVariationOn hExt univ := (hh_bv a b hab).IccExtend hab
  have hm_ext_cont : Continuous mExt := hm_cont.continuousOn.domRestrict.Icc_extend'
  have hh_ext_rc : ∀ x, ContinuousWithinAt hExt (Ici x) x := fun x ↦
    TauCeti.continuousWithinAt_IccExtend_Ici hab fun _ ↦ (hh_rc x).mono Icc_subset_Ici_self
  have hibp := hm_ext_bv.setIntegral_Ioc_rightLim_smul_vectorMeasure_eq_sub hh_ext_bv hab
  have hm_rL : mExt.rightLim = mExt := funext fun _ ↦
    hm_ext_cont.continuousAt.continuousWithinAt.rightLim_eq
  have hh_rL : hExt.rightLim = hExt := funext fun x ↦ (hh_ext_rc x).rightLim_eq
  have : NullSingletonClass hm_ext_bv.vectorMeasure.variation :=
    hm_ext_bv.nullSingletonClass_variation_vectorMeasure hm_ext_cont
  have hdisc_null : hm_ext_bv.vectorMeasure.variation {x | ¬ ContinuousAt hExt x} = 0 :=
    hh_ext_bv.countable_not_continuousAt.measure_zero _
  have hh_ae : hExt.leftLim =ᵐ[hm_ext_bv.vectorMeasure.variation] hExt := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdisc_null] with x hx
    exact (Classical.byContradiction hx).continuousWithinAt.leftLim_eq
  have hflip_eq : (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
    ext; simp
  have hlsmul_eq : ContinuousLinearMap.lsmul ℝ ℝ = ContinuousLinearMap.mul ℝ ℝ := by
    ext; simp
  have hlhs : localStieltjesIntegral m h a b =
      ∫ᵛ x in Ioc a b, mExt.rightLim x ∂• hh_ext_bv.vectorMeasure := by
    rw [localStieltjesIntegral_of_le _ _ hab (hh_bv a b hab),
      BoundedVariationOn.vectorMeasureIcc_def, hlsmul_eq,
      VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
    exact VectorMeasure.setIntegral_congr_fun fun x hx ↦ by
      rw [hm_rL]; exact (IccExtend_of_mem hab (m ∘ Subtype.val) (Ioc_subset_Icc_self hx)).symm
  have hrhs : localStieltjesIntegral h m a b =
      ∫ᵛ x in Ioc a b, hExt.leftLim x ∂<• hm_ext_bv.vectorMeasure := by
    rw [localStieltjesIntegral_of_le _ _ hab (hm_bv a b hab),
      BoundedVariationOn.vectorMeasureIcc_def, hflip_eq,
      VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self,
      VectorMeasure.setIntegral_congr_ae (hh_ae.mono fun _ ha _ ↦ ha)]
    exact VectorMeasure.setIntegral_congr_fun fun x hx ↦
      (IccExtend_of_mem hab (h ∘ Subtype.val) (Ioc_subset_Icc_self hx)).symm
  rw [hlhs, hrhs, hibp, hm_rL, hh_rL]
  simp only [smul_eq_mul, mExt, hExt, IccExtend_of_mem hab _ (left_mem_Icc.mpr hab),
    IccExtend_of_mem hab _ (right_mem_Icc.mpr hab), Function.comp_apply]

private lemma exists_deriv_eq_slope_Icc {φ : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ (Icc 0 1))
    {u v : ℝ} (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (huv : u < v) :
    ∃ c ∈ Ioo u v, φ v - φ u = deriv φ c * (v - u) := by
  have hsub : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu0 hv1
  have hcont : ContinuousOn φ (Icc u v) := hφ_diff.continuousOn.mono hsub
  have hdiff : DifferentiableOn ℝ φ (Ioo u v) :=
    hφ_diff.mono (Ioo_subset_Icc_self.trans hsub)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) huv hcont fun x hx ↦
    ((hdiff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  refine ⟨c, hc, ?_⟩
  rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]

/-- **Chain-rule and integration by parts for $C^1([0, 1]) \circ F$**: for continuous monotone
$F : \mathbb{R} \to [0, 1]$, differentiable $\varphi$ on $[0, 1]$ with continuous derivative on
$[0, 1]$, and right-continuous locally-BV $h : \mathbb{R} \to \mathbb{R}$,
$$\int_{(a, b]} \varphi(F(x))\,dh(x) = \varphi(F(b)) h(b) - \varphi(F(a)) h(a) -
\int_{(a, b]} h(x) \varphi'(F(x))\,d\mu_F(x).$$ -/
theorem localStieltjesIntegral_comp_cdf_eq_sub {φ F h : ℝ → ℝ}
    (hF_mono : Monotone F) (hF_cont : Continuous F) (hF_ran : ∀ x, F x ∈ Icc 0 1)
    (hφ_diff : DifferentiableOn ℝ φ (Icc 0 1)) (hφ_deriv : ContinuousOn (deriv φ) (Icc 0 1))
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    {a b : ℝ} (hab : a ≤ b) :
    localStieltjesIntegral (fun x ↦ φ (F x)) h a b =
      φ (F b) * h b - φ (F a) * h a -
        ∫ x in Ioc a b, h x * deriv φ (F x)
          ∂(stieltjesOfMonotoneContinuous F hF_mono hF_cont).measure := by
  let m : ℝ → ℝ := fun x ↦ φ (F x)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_deriv
  have hC_nn : 0 ≤ C := (norm_nonneg (deriv φ 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hm_cont : Continuous m := hφ_diff.continuousOn.comp_continuous hF_cont hF_ran
  have hm_lip : ∀ x y, x ≤ y → |m y - m x| ≤ C * F y - C * F x := by
    intro x y hxy
    rcases eq_or_lt_of_le (hF_mono hxy) with heq | hlt
    · simp only [m, heq, sub_self, abs_zero]; linarith
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope_Icc hφ_diff (hF_ran x).1 (hF_ran y).2 hlt
      have hc01 : c ∈ Icc 0 1 := ⟨(hF_ran x).1.trans hc.1.le, hc.2.le.trans (hF_ran y).2⟩
      have hbd : |deriv φ c| ≤ C := by simpa [Real.norm_eq_abs] using hC c hc01
      calc |m y - m x| = |deriv φ c| * |F y - F x| := by dsimp [m]; rw [hce, abs_mul]
        _ ≤ C * (F y - F x) := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono hxy))]
            exact mul_le_mul_of_nonneg_right hbd (sub_nonneg.mpr (hF_mono hxy))
        _ = C * F y - C * F x := by ring
  have hm_bv : IsLocallyBV m := fun c d hcd ↦
    ne_top_of_le_ne_top ((hF_mono.const_mul hC_nn).isLocallyBV c d hcd)
      (eVariationOn_le_of_monotone_bound fun x _ y _ hxy ↦ hm_lip x y hxy)
  have hchain : ∀ c d, c ≤ d →
      m d - m c = localStieltjesIntegral (fun x ↦ deriv φ (F x)) F c d := by
    intro c d hcd
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · simp
    let FExt : ℝ → ℝ := IccExtend hcd (F ∘ Subtype.val)
    have hFExt_bv : BoundedVariationOn FExt univ := (hF_mono.isLocallyBV c d hcd).IccExtend hcd
    have hFExt_cont : Continuous FExt := hF_cont.continuousOn.domRestrict.Icc_extend'
    have hderiv_cont : Continuous (fun x ↦ deriv φ (F x)) :=
      hφ_deriv.comp_continuous hF_cont hF_ran
    let τ : ℕ → ℕ → ℝ := fun k i ↦ c + (i : ℝ) / ((k + 1 : ℕ) : ℝ) * (d - c)
    have hτ_mono (k : ℕ) : Monotone (τ k) := fun i j hij ↦ by dsimp only [τ]; gcongr
    have hτ_0 (k : ℕ) : τ k 0 = c := by simp [τ]
    have hτ_n (k : ℕ) : τ k (k + 1) = d := by
      dsimp only [τ]; rw [div_self (by positivity), one_mul, add_sub_cancel]
    have hcell (k : ℕ) (i : ℕ) (hi : i ≤ k + 1) : τ k i ∈ Icc c d := by
      simpa only [hτ_0 k, hτ_n k] using (hτ_mono k).mapsTo_Icc ⟨Nat.zero_le i, hi⟩
    have hex_tag (k i : ℕ) (hi : i < k + 1) :
        ∃ ξ ∈ Icc (τ k i) (τ k (i + 1)),
          m (τ k (i + 1)) - m (τ k i) =
            deriv φ (F ξ) * (F (τ k (i + 1)) - F (τ k i)) := by
      have htle : τ k i ≤ τ k (i + 1) := hτ_mono k (Nat.le_succ i)
      rcases eq_or_lt_of_le (hF_mono htle) with heq | hFlt
      · refine ⟨τ k i, ⟨le_rfl, htle⟩, ?_⟩; simp only [m, heq, sub_self, mul_zero]
      · obtain ⟨u, hu, hu_eq⟩ := exists_deriv_eq_slope_Icc hφ_diff
          (hF_ran (τ k i)).1 (hF_ran (τ k (i + 1))).2 hFlt
        obtain ⟨ξ, hξ_mem, hFξ⟩ :=
          intermediate_value_Icc htle hF_cont.continuousOn ⟨hu.1.le, hu.2.le⟩
        refine ⟨ξ, hξ_mem, ?_⟩; dsimp only [m]; rw [hFξ, hu_eq]
    choose ξ hξ_mem hξ_eq using hex_tag
    let ξ' : ℕ → ℕ → ℝ := fun k i ↦ if hi : i < k + 1 then ξ k i hi else c
    have hξ'_mem (k i : ℕ) (hi : i < k + 1) : ξ' k i ∈ Icc (τ k i) (τ k (i + 1)) := by
      dsimp only [ξ']; rw [dite_eq_left hi]; exact hξ_mem k i hi
    have hsum_const (k : ℕ) :
        ∑ i ∈ Finset.range (k + 1),
          deriv φ (F (ξ' k i)) * (FExt (τ k (i + 1)) - FExt (τ k i)) = m d - m c := by
      have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
          deriv φ (F (ξ' k i)) * (FExt (τ k (i + 1)) - FExt (τ k i)) =
            m (τ k (i + 1)) - m (τ k i) := by
        have hlt := Finset.mem_range.mp hi
        dsimp only [FExt]
        rw [IccExtend_of_mem hcd (F ∘ Subtype.val) (hcell k (i + 1) hlt),
          IccExtend_of_mem hcd (F ∘ Subtype.val) (hcell k i hlt.le)]
        dsimp only [ξ']; rw [dite_eq_left hlt]; exact (hξ_eq k i hlt).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun i ↦ m (τ k i)), hτ_n k, hτ_0 k]
    have hmesh (k i : ℕ) (_ : i < k + 1) :
        τ k (i + 1) - τ k i ≤ (d - c) / ((k : ℝ) + 1) := by
      dsimp only [τ]
      have heq : (c + ((i + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * (d - c)) -
          (c + (i : ℝ) / ((k + 1 : ℕ) : ℝ) * (d - c)) = (d - c) / ((k : ℝ) + 1) := by
        push_cast; ring
      exact heq.le
    have hδ : Tendsto (fun k : ℕ ↦ (d - c) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := d - c)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have htend := BoundedVariationOn.tendsto_sum_tagged_sub hFExt_bv hderiv_cont.continuousOn
      (fun x _ ↦ hFExt_cont.continuousAt.continuousWithinAt) (ContinuousLinearMap.mul ℝ ℝ)
      hτ_mono hτ_0 hτ_n hξ'_mem hmesh hδ
    have htend' : Tendsto (fun _ : ℕ ↦ m d - m c) atTop
        (𝓝 (∫ᵛ x in Ioc c d, deriv φ (F x) ∂[ContinuousLinearMap.mul ℝ ℝ;
          hFExt_bv.vectorMeasure])) :=
      htend.congr fun k ↦ by simpa [ContinuousLinearMap.mul_apply'] using hsum_const k
    rw [tendsto_nhds_unique tendsto_const_nhds htend',
      localStieltjesIntegral_of_le _ _ hcd (hF_mono.isLocallyBV c d hcd),
      BoundedVariationOn.vectorMeasureIcc_def,
      VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
  have hibp := localStieltjesIntegral_ibp_continuous hm_bv hm_cont hh_bv hh_rc hab
  have hsubst : localStieltjesIntegral h m a b =
      localStieltjesIntegral (fun x ↦ h x * deriv φ (F x)) F a b := by
    let P : ℝ → ℝ := fun x ↦ localStieltjesIntegral (fun t ↦ deriv φ (F t)) F a x + m a
    have hderiv_cont : Continuous (fun x ↦ deriv φ (F x)) :=
      hφ_deriv.comp_continuous hF_cont hF_ran
    have hP_bv : IsLocallyBV P :=
      (isLocallyBV_localStieltjesIntegral_right hderiv_cont hF_mono.isLocallyBV
        (fun _ ↦ hF_cont.continuousAt.continuousWithinAt) a).add (isLocallyBV_const (m a))
    have hmP : EqOn m P (Icc a b) := fun x hx ↦ by dsimp only [P]; linarith [hchain a x hx.1]
    have hbv_P := hP_bv a b hab
    have hvm : (hm_bv a b hab).vectorMeasureIcc hab = hbv_P.vectorMeasureIcc hab :=
      BoundedVariationOn.vectorMeasureIcc_congr (hm_bv a b hab) hbv_P hab hmP
    rw [localStieltjesIntegral_of_le _ _ hab (hm_bv a b hab), hvm,
      ← localStieltjesIntegral_of_le _ _ hab hbv_P,
      localStieltjesIntegral_add_const_right h
        (isLocallyBV_localStieltjesIntegral_right hderiv_cont hF_mono.isLocallyBV
          (fun _ ↦ hF_cont.continuousAt.continuousWithinAt) a)
        (continuousWithinAt_localStieltjesIntegral_right hderiv_cont hF_mono.isLocallyBV
          (fun _ ↦ hF_cont.continuousAt.continuousWithinAt) a) (m a) hab]
    exact localStieltjesIntegral_comp_primitive h hderiv_cont hF_mono.isLocallyBV
      (fun _ ↦ hF_cont.continuousAt.continuousWithinAt) le_rfl hab
  rw [hibp, hsubst, localStieltjesIntegral_stieltjesOfMonotoneContinuous _ hF_mono hF_cont hab]

/-- **Quantitative integration-by-parts variation bound**: for continuous locally-BV `θ`,
right-continuous locally-BV `v`, and `a ≤ b`, if `∀ t ∈ Icc a b, |v t| ≤ δ`, then
`localStieltjesIntegral θ v a b` is bounded in magnitude by
`(|θ b| + |θ a| + (eVariationOn θ (Icc a b)).toReal) * δ`. -/
theorem abs_localStieltjesIntegral_ibp_le {θ v : ℝ → ℝ} (hθ_bv : IsLocallyBV θ)
    (hθ_cont : Continuous θ) (hv_bv : IsLocallyBV v)
    (hv_rc : ∀ z, ContinuousWithinAt v (Ici z) z) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hv_bd : ∀ t ∈ Icc a b, |v t| ≤ δ) :
    |localStieltjesIntegral θ v a b| ≤
      (|θ b| + |θ a| + (eVariationOn θ (Icc a b)).toReal) * δ := by
  rw [localStieltjesIntegral_ibp_continuous hθ_bv hθ_cont hv_bv hv_rc hab]
  have hθ_ext_bv : BoundedVariationOn (IccExtend hab (θ ∘ Subtype.val)) univ :=
    (hθ_bv a b hab).IccExtend hab
  have hvar_le : ((hθ_bv a b hab).vectorMeasureIcc hab).variation.real (Ioc a b) ≤
      (eVariationOn θ (Icc a b)).toReal := by
    have hcomp : IccExtend hab (θ ∘ Subtype.val) = θ ∘ fun t : ℝ ↦ (projIcc a b hab t : ℝ) := rfl
    have h1 : ((hθ_bv a b hab).vectorMeasureIcc hab).variation (Ioc a b) ≤
        eVariationOn θ (Icc a b) := by
      rw [BoundedVariationOn.vectorMeasureIcc_def]
      calc (hθ_ext_bv.vectorMeasure.restrict (Ioc a b)).variation (Ioc a b)
          = hθ_ext_bv.vectorMeasure.variation (Ioc a b) := by
              rw [VectorMeasure.variation_restrict measurableSet_Ioc,
                Measure.restrict_apply measurableSet_Ioc, inter_self]
        _ ≤ hθ_ext_bv.vectorMeasure.variation univ := measure_mono (subset_univ _)
        _ ≤ eVariationOn (IccExtend hab (θ ∘ Subtype.val)) univ :=
              hθ_ext_bv.variation_vectorMeasure_univ_le
        _ ≤ eVariationOn θ (Icc a b) := by
              rw [hcomp]
              exact eVariationOn.comp_le_of_monotoneOn θ _
                (fun _ _ _ _ h ↦ (monotone_projIcc hab h : _ ≤ _))
                fun t _ ↦ (projIcc a b hab t).property
    exact ENNReal.toReal_mono (hθ_bv a b hab) h1
  have hint_bd : |localStieltjesIntegral v θ a b| ≤ δ * (eVariationOn θ (Icc a b)).toReal := by
    rw [localStieltjesIntegral_of_le _ _ hab (hθ_bv a b hab)]
    have hnorm := VectorMeasure.norm_setIntegral_le_of_norm_le_const
      (μ := (hθ_bv a b hab).vectorMeasureIcc hab) (B := ContinuousLinearMap.mul ℝ ℝ)
      (s := Ioc a b) (C := δ) fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hv_bd t (Ioc_subset_Icc_self ht)
    calc |∫ᵛ t in Ioc a b, v t ∂[ContinuousLinearMap.mul ℝ ℝ;
          (hθ_bv a b hab).vectorMeasureIcc hab]|
        ≤ δ * ‖ContinuousLinearMap.mul ℝ ℝ‖ *
            ((hθ_bv a b hab).vectorMeasureIcc hab).variation.real (Ioc a b) := hnorm
      _ ≤ δ * 1 * ((hθ_bv a b hab).vectorMeasureIcc hab).variation.real (Ioc a b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left norm_clm_mul_le_one hδ)
            measureReal_nonneg
      _ ≤ δ * (eVariationOn θ (Icc a b)).toReal := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hvar_le hδ
  have hb1 : |θ b * v b| ≤ |θ b| * δ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_bd b (right_mem_Icc.mpr hab)) (abs_nonneg _)
  have ha1 : |θ a * v a| ≤ |θ a| * δ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_bd a (left_mem_Icc.mpr hab)) (abs_nonneg _)
  calc |θ b * v b - θ a * v a - localStieltjesIntegral v θ a b|
      ≤ |θ b * v b - θ a * v a| + |localStieltjesIntegral v θ a b| := abs_sub _ _
    _ ≤ (|θ b * v b| + |θ a * v a|) + |localStieltjesIntegral v θ a b| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|θ b| * δ + |θ a| * δ) + δ * (eVariationOn θ (Icc a b)).toReal :=
        add_le_add (add_le_add hb1 ha1) hint_bd
    _ = (|θ b| + |θ a| + (eVariationOn θ (Icc a b)).toReal) * δ := by ring

/-! ### 4. Tail Convergence and Kronecker Tail Vanishing for Improper Stieltjes Integrals -/

/-- If `ImproperStieltjesIntegrable φ h` holds for continuous `φ` and right-continuous locally-BV
`h`, then the one-sided improper limits $\lim_{b \to +\infty} \int_{(z_0, b]} \varphi\,dh$ and
$\lim_{a \to -\infty} \int_{(a, z_0]} \varphi\,dh$ exist for every anchor $z_0 \in \mathbb{R}$. -/
theorem tendsto_localStieltjesIntegral_right_of_improper {φ h : ℝ → ℝ}
    (hφ : Continuous φ) (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    (himp : ImproperStieltjesIntegrable φ h) (z₀ : ℝ) :
    (∃ Lp : ℝ, Tendsto (fun b ↦ localStieltjesIntegral φ h z₀ b) atTop (𝓝 Lp)) ∧
      (∃ Lm : ℝ, Tendsto (fun a ↦ localStieltjesIntegral φ h a z₀) atBot (𝓝 Lm)) := by
  obtain ⟨L, hL⟩ := himp
  have hlim_sub : ∀ ε > 0, ∃ A₀ ≤ z₀, ∃ B₀ ≥ z₀, ∀ a ≤ A₀, ∀ b ≥ B₀,
      |localStieltjesIntegral φ h a b - L| < ε := by
    intro ε hε
    have hmem := Metric.tendsto_nhds.mp hL ε hε
    rw [Filter.eventually_prod_iff] at hmem
    obtain ⟨p, hp, q, hq, hpq⟩ := hmem
    obtain ⟨A₀, hA₀⟩ := Filter.eventually_atBot.mp hp
    obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp hq
    refine ⟨min A₀ z₀, min_le_right _ _, max B₀ z₀, le_max_right _ _, fun a ha b hb ↦ ?_⟩
    exact Real.dist_eq _ _ ▸ hpq (hA₀ a (ha.trans (min_le_left _ _)))
      (hB₀ b ((le_max_left _ _).trans hb))
  refine ⟨?_, ?_⟩
  · have hcauchy : CauchySeq (fun b ↦ localStieltjesIntegral φ h z₀ b) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := hlim_sub (ε / 2) (half_pos hε)
      refine ⟨B₀, fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
      have h1 := localStieltjesIntegral_add_adjacent hh_bv hh_rc hA₀ (hB₀.trans hb₁) hφ.continuousOn
      have h2 := localStieltjesIntegral_add_adjacent hh_bv hh_rc hA₀ (hB₀.trans hb₂) hφ.continuousOn
      have heq : localStieltjesIntegral φ h z₀ b₁ - localStieltjesIntegral φ h z₀ b₂ =
          (localStieltjesIntegral φ h A₀ b₁ - L) - (localStieltjesIntegral φ h A₀ b₂ - L) := by
        linarith
      rw [Real.dist_eq, heq]
      exact (abs_sub _ _).trans_lt (by linarith [hAB A₀ le_rfl b₁ hb₁, hAB A₀ le_rfl b₂ hb₂])
    exact cauchySeq_tendsto_of_complete hcauchy
  · have hcauchy : CauchySeq (fun t : ℝ ↦ localStieltjesIntegral φ h (-t) z₀) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := hlim_sub (ε / 2) (half_pos hε)
      refine ⟨-A₀, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have h1 := localStieltjesIntegral_add_adjacent hh_bv hh_rc ((neg_le.mp ht₁).trans hA₀)
        hB₀ hφ.continuousOn
      have h2 := localStieltjesIntegral_add_adjacent hh_bv hh_rc ((neg_le.mp ht₂).trans hA₀)
        hB₀ hφ.continuousOn
      have heq : localStieltjesIntegral φ h (-t₁) z₀ - localStieltjesIntegral φ h (-t₂) z₀ =
          (localStieltjesIntegral φ h (-t₁) B₀ - L) -
            (localStieltjesIntegral φ h (-t₂) B₀ - L) := by linarith
      rw [Real.dist_eq, heq]
      exact (abs_sub _ _).trans_lt (by
        linarith [hAB (-t₁) (neg_le.mp ht₁) B₀ le_rfl, hAB (-t₂) (neg_le.mp ht₂) B₀ le_rfl])
    obtain ⟨Lm, hLm⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨Lm, (hLm.comp tendsto_neg_atBot_atTop).congr fun a ↦ by simp⟩

/-- **Kronecker-type tail vanishing for weighted improper Lebesgue–Stieltjes integrals**:
if $F : \mathbb{R} \to \mathbb{R}$ is continuous and monotone with $F \to 0$ at $-\infty$ and
$F \to 1$ at $+\infty$, $w(x) = \sqrt{F(x)(1 - F(x))}$, and $h$ is locally BV and
right-continuous with `ImproperStieltjesIntegrable w h`, then
$\lim_{b \to +\infty} w(b) h(b) = 0$ and $\lim_{a \to -\infty} w(a) h(a) = 0$. -/
theorem tendsto_mul_eq_zero_of_improperStieltjesIntegrable {F h : ℝ → ℝ}
    (hF_mono : Monotone F) (hF_cont : Continuous F)
    (hF_bot : Tendsto F atBot (𝓝 0)) (hF_top : Tendsto F atTop (𝓝 1))
    (hh_bv : IsLocallyBV h) (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z)
    (himp : ImproperStieltjesIntegrable (fun x ↦ √(F x * (1 - F x))) h) :
    Tendsto (fun b ↦ √(F b * (1 - F b)) * h b) atTop (𝓝 0) ∧
      Tendsto (fun a ↦ √(F a * (1 - F a)) * h a) atBot (𝓝 0) := by
  let w : ℝ → ℝ := fun x ↦ √(F x * (1 - F x))
  have hF_nonneg : ∀ x, 0 ≤ F x := fun x ↦
    le_of_tendsto hF_bot (Filter.eventually_atBot.mpr ⟨x, fun _ htx ↦ hF_mono htx⟩)
  have hF_le_one : ∀ x, F x ≤ 1 := fun x ↦
    ge_of_tendsto hF_top (Filter.eventually_atTop.mpr ⟨x, fun _ hxy ↦ hF_mono hxy⟩)
  have hw_cont : Continuous w := by
    have : w = fun x ↦ √(F x * (1 - F x)) := rfl
    rw [this]; fun_prop
  have hw_top : Tendsto w atTop (𝓝 0) := by
    simpa [w] using (hF_top.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hF_top)).sqrt
  have hw_bot : Tendsto w atBot (𝓝 0) := by
    simpa [w] using (hF_bot.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hF_bot)).sqrt
  constructor
  · by_cases hhit : ∃ b₁ : ℝ, F b₁ = 1
    · obtain ⟨b₁, hb₁⟩ := hhit
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop b₁] with b hb
      have hFb : F b = 1 := le_antisymm (hF_le_one b) (hb₁ ▸ hF_mono hb)
      simp [hFb]
    · have hF_lt1 : ∀ x, F x < 1 := fun x ↦ lt_of_le_of_ne (hF_le_one x) fun h ↦ hhit ⟨x, h⟩
      obtain ⟨z₁, hz₁⟩ := Filter.eventually_atTop.mp
        (hF_top.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      have hz₁_ge : 1 / 2 ≤ F z₁ := (hz₁ z₁ le_rfl).le
      obtain ⟨Lp, hLp⟩ := (tendsto_localStieltjesIntegral_right_of_improper hw_cont hh_bv hh_rc
        himp z₁).1
      let V : ℝ → ℝ := fun x ↦ localStieltjesIntegral w h z₁ x - Lp
      have hV_lim : Tendsto V atTop (𝓝 0) := by
        simpa [V] using hLp.sub (tendsto_const_nhds (x := Lp))
      have hV_bv : IsLocallyBV V :=
        (isLocallyBV_localStieltjesIntegral_right hw_cont hh_bv hh_rc z₁).sub
          (isLocallyBV_const Lp)
      have hV_rc : ∀ z, ContinuousWithinAt V (Ici z) z := fun z ↦
        (continuousWithinAt_localStieltjesIntegral_right hw_cont hh_bv hh_rc z₁ z).sub
          continuousWithinAt_const
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨c₀, hc₀⟩ := Filter.eventually_atTop.mp
        (hV_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 5)))
      let c : ℝ := max c₀ z₁
      have hc_ge : z₁ ≤ c := le_max_right _ _
      have hc_V : ∀ x, c ≤ x → |V x| ≤ ε / 5 := fun x hx ↦ by
        have hbx := hc₀ x ((le_max_left _ _).trans hx)
        rw [Real.dist_eq, sub_zero] at hbx; exact hbx.le
      have hw_pos : ∀ x, c ≤ x → 0 < w x := fun x hx ↦ by
        have hFx_ge : 1 / 2 ≤ F x := hz₁_ge.trans (hF_mono (hc_ge.trans hx))
        exact Real.sqrt_pos.mpr (mul_pos (by linarith) (sub_pos.mpr (hF_lt1 x)))
      have hw_anti : ∀ x y, c ≤ x → x ≤ y → w y ≤ w x := fun x y hcx hxy ↦ by
        dsimp only [w]; refine Real.sqrt_le_sqrt ?_
        have h1 : 1 / 2 ≤ F x := hz₁_ge.trans (hF_mono (hc_ge.trans hcx))
        have h2 : F x ≤ F y := hF_mono hxy
        have h3 : F y ≤ 1 := hF_le_one y
        nlinarith
      have hwc_pos : 0 < w c := hw_pos c le_rfl
      have hsmall1 : ∀ᶠ b in atTop, w b * |h c| ≤ ε / 5 :=
        (show Tendsto (fun b ↦ w b * |h c|) atTop (𝓝 0) by
          simpa using hw_top.mul_const |h c|).eventually
            (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 5))
      have hsmall2 : ∀ᶠ b in atTop, w b * (|V c| / w c) ≤ ε / 5 :=
        (show Tendsto (fun b ↦ w b * (|V c| / w c)) atTop (𝓝 0) by
          simpa using hw_top.mul_const (|V c| / w c)).eventually
            (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 5))
      have hsmall_term : ∀ᶠ b in atTop, w b * |h c| ≤ ε / 5 ∧ w b * (|V c| / w c) ≤ ε / 5 :=
        hsmall1.and hsmall2
      filter_upwards [eventually_ge_atTop c, hsmall_term] with b hb ⟨hbhc, hbVc⟩
      let f : ℝ → ℝ := fun x ↦ (w (projIcc c b hb x : ℝ))⁻¹
      have hf_cont : Continuous f :=
        (hw_cont.comp (continuous_subtype_val.comp
          (continuous_projIcc (a := c) (b := b) (h := hb)))).inv₀ fun x ↦
          (hw_pos _ (projIcc c b hb x).property.1).ne'
      have hf_mono : Monotone f := fun x y hxy ↦
        inv_anti₀ (hw_pos _ (projIcc c b hb y).property.1)
          (hw_anti _ _ (projIcc c b hb x).property.1 (monotone_projIcc hb hxy))
      have hfw_eq : EqOn (fun x ↦ f x * w x) (fun _ ↦ 1) (Ioc c b) := fun x hx ↦ by
        have hx' : x ∈ Icc c b := Ioc_subset_Icc_self hx
        dsimp only [f]; rw [projIcc_of_mem hb hx', inv_mul_cancel₀ (hw_pos x hx'.1).ne']
      have hhc_hb : h b - h c = localStieltjesIntegral f V c b := by
        rw [← localStieltjesIntegral_const_one hh_bv hh_rc hb,
          ← localStieltjesIntegral_congr_fun hh_bv hb hfw_eq,
          ← localStieltjesIntegral_comp_primitive f hw_cont hh_bv hh_rc hc_ge hb,
          ← localStieltjesIntegral_add_const_right f
            (isLocallyBV_localStieltjesIntegral_right hw_cont hh_bv hh_rc z₁)
            (continuousWithinAt_localStieltjesIntegral_right hw_cont hh_bv hh_rc z₁) (-Lp) hb]
        rfl
      have hV_int : |localStieltjesIntegral V f c b| ≤ (ε / 5) * (f b - f c) := by
        rw [localStieltjesIntegral_stieltjesOfMonotoneContinuous V hf_mono hf_cont hb]
        let μf := (stieltjesOfMonotoneContinuous f hf_mono hf_cont).measure
        have hfin : μf (Ioc c b) < ∞ := by simp [μf, StieltjesFunction.measure_Ioc]
        have hnorm := norm_setIntegral_le_of_norm_le_const (f := V) (μ := μf) hfin fun t ht ↦ by
          rw [Real.norm_eq_abs]; exact hc_V t ht.1.le
        rw [Real.norm_eq_abs, measureReal_def, StieltjesFunction.measure_Ioc,
          stieltjesOfMonotoneContinuous_apply, stieltjesOfMonotoneContinuous_apply,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (hf_mono hb))] at hnorm
        exact hnorm
      have hibp := localStieltjesIntegral_ibp_continuous hf_mono.isLocallyBV hf_cont hV_bv hV_rc hb
      rw [hibp] at hhc_hb
      rw [show f b = (w b)⁻¹ by simp [f], show f c = (w c)⁻¹ by simp [f]] at hhc_hb hV_int
      have hwb_pos : 0 < w b := hw_pos b hb
      have hprod_eq : w b * h b = w b * h c + V b - w b * (V c / w c) -
          w b * localStieltjesIntegral V f c b := by
        have h1 : w b * (h b - h c) = w b * ((w b)⁻¹ * V b - (w c)⁻¹ * V c -
            localStieltjesIntegral V f c b) := congrArg (fun t ↦ w b * t) hhc_hb
        rw [mul_sub, mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hwb_pos.ne', one_mul] at h1
        rw [div_eq_mul_inv]; linarith
      have hterm4 : |w b * localStieltjesIntegral V f c b| ≤ ε / 5 := by
        rw [abs_mul, abs_of_pos hwb_pos]
        have hle1 : 1 - w b / w c ≤ 1 := by linarith [div_nonneg hwb_pos.le hwc_pos.le]
        calc w b * |localStieltjesIntegral V f c b|
            ≤ w b * ((ε / 5) * ((w b)⁻¹ - (w c)⁻¹)) :=
              mul_le_mul_of_nonneg_left hV_int hwb_pos.le
          _ = (ε / 5) * (1 - w b / w c) := by
              field_simp [hwb_pos.ne', hwc_pos.ne']
          _ ≤ (ε / 5) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = ε / 5 := mul_one _
      have hterm1 : |w b * h c| ≤ ε / 5 := by rwa [abs_mul, abs_of_pos hwb_pos]
      have hterm2 : |V b| ≤ ε / 5 := hc_V b hb
      have hterm3 : |w b * (V c / w c)| ≤ ε / 5 := by
        rwa [abs_mul, abs_div, abs_of_pos hwb_pos, abs_of_pos hwc_pos]
      rw [Real.dist_eq, sub_zero, hprod_eq]
      have htri :
          |w b * h c + V b - w b * (V c / w c) - w b * localStieltjesIntegral V f c b| ≤
            |w b * h c| + |V b| + |w b * (V c / w c)| + |w b * localStieltjesIntegral V f c b| := by
        linarith
          [abs_sub (w b * h c + V b - w b * (V c / w c)) (w b * localStieltjesIntegral V f c b),
          abs_sub (w b * h c + V b) (w b * (V c / w c)), abs_add_le (w b * h c) (V b)]
      exact htri.trans_lt (by linarith)
  · by_cases hhit : ∃ a₁ : ℝ, F a₁ = 0
    · obtain ⟨a₁, ha₁⟩ := hhit
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot a₁] with a ha
      have hFa : F a = 0 := le_antisymm (ha₁ ▸ hF_mono ha) (hF_nonneg a)
      simp [hFa]
    · have hF_pos : ∀ x, 0 < F x := fun x ↦ lt_of_le_of_ne (hF_nonneg x) fun h ↦ hhit ⟨x, h.symm⟩
      obtain ⟨z₁, hz₁⟩ := Filter.eventually_atBot.mp
        (hF_bot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      have hz₁_le : F z₁ ≤ 1 / 2 := (hz₁ z₁ le_rfl).le
      obtain ⟨Lm, hLm⟩ := (tendsto_localStieltjesIntegral_right_of_improper hw_cont hh_bv hh_rc
        himp z₁).2
      let V : ℝ → ℝ := fun x ↦ Lm - localStieltjesIntegral w h x z₁
      have hV_lim : Tendsto V atBot (𝓝 0) := by
        simpa [V] using (tendsto_const_nhds (x := Lm)).sub hLm
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨c₀, hc₀⟩ := Filter.eventually_atBot.mp
        (hV_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 5)))
      let c : ℝ := min c₀ z₁
      have hc_le : c ≤ z₁ := min_le_right _ _
      have hc_V : ∀ x, x ≤ c → |V x| ≤ ε / 5 := fun x hx ↦ by
        have hbx := hc₀ x (hx.trans (min_le_left _ _))
        rw [Real.dist_eq, sub_zero] at hbx; exact hbx.le
      have hw_pos : ∀ x, x ≤ c → 0 < w x := fun x hx ↦ by
        have hFx_le : F x ≤ 1 / 2 := (hF_mono (hx.trans hc_le)).trans hz₁_le
        exact Real.sqrt_pos.mpr (mul_pos (hF_pos x) (by linarith))
      have hw_mono : ∀ x y, x ≤ y → y ≤ c → w x ≤ w y := fun x y hxy hyc ↦ by
        dsimp only [w]; refine Real.sqrt_le_sqrt ?_
        have h0 : 0 ≤ F x := hF_nonneg x
        have h1 : F x ≤ F y := hF_mono hxy
        have h2 : F y ≤ 1 / 2 := (hF_mono (hyc.trans hc_le)).trans hz₁_le
        nlinarith
      have hwc_pos : 0 < w c := hw_pos c le_rfl
      have hsmall1 : ∀ᶠ a in atBot, w a * |h c| ≤ ε / 5 :=
        (show Tendsto (fun a ↦ w a * |h c|) atBot (𝓝 0) by
          simpa using hw_bot.mul_const |h c|).eventually
            (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 5))
      have hsmall2 : ∀ᶠ a in atBot, w a * (|V c| / w c) ≤ ε / 5 :=
        (show Tendsto (fun a ↦ w a * (|V c| / w c)) atBot (𝓝 0) by
          simpa using hw_bot.mul_const (|V c| / w c)).eventually
            (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 5))
      have hsmall_term : ∀ᶠ a in atBot, w a * |h c| ≤ ε / 5 ∧ w a * (|V c| / w c) ≤ ε / 5 :=
        hsmall1.and hsmall2
      filter_upwards [eventually_le_atBot c, hsmall_term] with a ha ⟨hahc, haVc⟩
      let f : ℝ → ℝ := fun x ↦ (w (projIcc a c ha x : ℝ))⁻¹
      have hf_cont : Continuous f :=
        (hw_cont.comp (continuous_subtype_val.comp
          (continuous_projIcc (a := a) (b := c) (h := ha)))).inv₀ fun x ↦
          (hw_pos _ (projIcc a c ha x).property.2).ne'
      have hf_anti : Antitone f := fun x y hxy ↦
        inv_anti₀ (hw_pos _ (projIcc a c ha x).property.2)
          (hw_mono _ _ (monotone_projIcc ha hxy) (projIcc a c ha y).property.2)
      have hfw_eq : EqOn (fun x ↦ f x * w x) (fun _ ↦ 1) (Ioc a c) := fun x hx ↦ by
        have hx' : x ∈ Icc a c := Ioc_subset_Icc_self hx
        dsimp only [f]; rw [projIcc_of_mem ha hx', inv_mul_cancel₀ (hw_pos x hx'.2).ne']
      let W : ℝ → ℝ := fun x ↦ localStieltjesIntegral w h a x + V a
      have hW_bv : IsLocallyBV W :=
        (isLocallyBV_localStieltjesIntegral_right hw_cont hh_bv hh_rc a).add (isLocallyBV_const _)
      have hW_rc : ∀ z, ContinuousWithinAt W (Ici z) z := fun z ↦
        (continuousWithinAt_localStieltjesIntegral_right hw_cont hh_bv hh_rc a z).add
          continuousWithinAt_const
      have hW_eq : ∀ x ∈ Icc a c, W x = V x := fun x hx ↦ by
        have h1 := localStieltjesIntegral_add_adjacent hh_bv hh_rc hx.1 (hx.2.trans hc_le)
          hw_cont.continuousOn
        dsimp only [W, V]; linarith
      have hhc_ha : h c - h a = localStieltjesIntegral f W a c := by
        rw [← localStieltjesIntegral_const_one hh_bv hh_rc ha,
          ← localStieltjesIntegral_congr_fun hh_bv ha hfw_eq,
          ← localStieltjesIntegral_comp_primitive f hw_cont hh_bv hh_rc le_rfl ha,
          ← localStieltjesIntegral_add_const_right f
            (isLocallyBV_localStieltjesIntegral_right hw_cont hh_bv hh_rc a)
            (continuousWithinAt_localStieltjesIntegral_right hw_cont hh_bv hh_rc a) (V a) ha]
      have hW_int : |localStieltjesIntegral W f a c| ≤ (ε / 5) * (f a - f c) := by
        have hneg : localStieltjesIntegral W f a c =
            -localStieltjesIntegral W (fun x ↦ -f x) a c := by
          have h := localStieltjesIntegral_neg_right W hf_anti.isLocallyBV
            (fun _ ↦ hf_cont.continuousAt.continuousWithinAt) ha
          change localStieltjesIntegral W (-f) a c = -localStieltjesIntegral W f a c at h
          change localStieltjesIntegral W f a c = -localStieltjesIntegral W (-f) a c
          linarith
        rw [hneg, abs_neg,
          localStieltjesIntegral_stieltjesOfMonotoneContinuous W hf_anti.neg hf_cont.neg ha]
        let μf := (stieltjesOfMonotoneContinuous (fun x ↦ -f x) hf_anti.neg hf_cont.neg).measure
        have hfin : μf (Ioc a c) < ∞ := by simp [μf, StieltjesFunction.measure_Ioc]
        have hnorm := norm_setIntegral_le_of_norm_le_const (f := W) (μ := μf) hfin fun t ht ↦ by
          rw [Real.norm_eq_abs, hW_eq t (Ioc_subset_Icc_self ht)]; exact hc_V t ht.2
        rw [Real.norm_eq_abs, measureReal_def, StieltjesFunction.measure_Ioc,
          stieltjesOfMonotoneContinuous_apply, stieltjesOfMonotoneContinuous_apply,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (hf_anti.neg ha))] at hnorm
        simpa [sub_eq_add_neg, add_comm] using hnorm
      have hibp := localStieltjesIntegral_ibp_continuous hf_anti.isLocallyBV hf_cont hW_bv hW_rc ha
      rw [hibp] at hhc_ha
      rw [hW_eq c (right_mem_Icc.mpr ha), hW_eq a (left_mem_Icc.mpr ha),
        show f c = (w c)⁻¹ by simp [f], show f a = (w a)⁻¹ by simp [f]] at hhc_ha
      rw [show f a = (w a)⁻¹ by simp [f], show f c = (w c)⁻¹ by simp [f]] at hW_int
      have hwa_pos : 0 < w a := hw_pos a ha
      have hprod_eq : w a * h a = w a * h c - w a * (V c / w c) + V a +
          w a * localStieltjesIntegral W f a c := by
        have h1 : w a * (h c - h a) = w a * ((w c)⁻¹ * V c - (w a)⁻¹ * V a -
            localStieltjesIntegral W f a c) := congrArg (fun t ↦ w a * t) hhc_ha
        rw [mul_sub, mul_sub, mul_sub, ← mul_assoc (w a) (w a)⁻¹ (V a),
          mul_inv_cancel₀ hwa_pos.ne', one_mul] at h1
        rw [div_eq_mul_inv]; linarith
      have hterm4 : |w a * localStieltjesIntegral W f a c| ≤ ε / 5 := by
        rw [abs_mul, abs_of_pos hwa_pos]
        have hle1 : 1 - w a / w c ≤ 1 := by linarith [div_nonneg hwa_pos.le hwc_pos.le]
        calc w a * |localStieltjesIntegral W f a c|
            ≤ w a * ((ε / 5) * ((w a)⁻¹ - (w c)⁻¹)) :=
              mul_le_mul_of_nonneg_left hW_int hwa_pos.le
          _ = (ε / 5) * (1 - w a / w c) := by
              field_simp [hwa_pos.ne', hwc_pos.ne']
          _ ≤ (ε / 5) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = ε / 5 := mul_one _
      have hterm1 : |w a * h c| ≤ ε / 5 := by rwa [abs_mul, abs_of_pos hwa_pos]
      have hterm2 : |w a * (V c / w c)| ≤ ε / 5 := by
        rwa [abs_mul, abs_div, abs_of_pos hwa_pos, abs_of_pos hwc_pos]
      have hterm3 : |V a| ≤ ε / 5 := hc_V a ha
      rw [Real.dist_eq, sub_zero, hprod_eq]
      have htri :
          |w a * h c - w a * (V c / w c) + V a + w a * localStieltjesIntegral W f a c| ≤
            |w a * h c| + |w a * (V c / w c)| + |V a| + |w a * localStieltjesIntegral W f a c| := by
        linarith [abs_add_le (w a * h c - w a * (V c / w c) + V a)
            (w a * localStieltjesIntegral W f a c),
          abs_add_le (w a * h c - w a * (V c / w c)) (V a),
          abs_sub (w a * h c) (w a * (V c / w c))]
      exact htri.trans_lt (by linarith)

/-- **Non-vacuity witness for Stieltjes IBP and tail vanishing**: on the piecewise-linear CDF
$F(x) = \max(0, \min(x, 1))$, $\varphi = \mathrm{id}$, and $h = \mathrm{id}$, every hypothesis of
`localStieltjesIntegral_comp_cdf_eq_sub` and `tendsto_mul_eq_zero_of_improperStieltjesIntegrable`
holds simultaneously, yielding $\int_{(0, 1]} F(x)\,dx = 1/2$ and vanishing tail products. -/
theorem exists_stieltjesCalculus_witness :
    let F : ℝ → ℝ := fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
    localStieltjesIntegral F id 0 1 = 1 / 2 ∧
      ImproperStieltjesIntegrable (fun x ↦ √(F x * (1 - F x))) id ∧
      Tendsto (fun b ↦ √(F b * (1 - F b)) * id b) atTop (𝓝 0) ∧
      Tendsto (fun a ↦ √(F a * (1 - F a)) * id a) atBot (𝓝 0) := by
  intro F
  have hF_mono : Monotone F := fun _ _ hxy ↦ monotone_projIcc zero_le_one hxy
  have hF_cont : Continuous F := continuous_subtype_val.comp (continuous_projIcc (a := 0) (b := 1))
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    dsimp only [F]; rw [Set.coe_projIcc, min_eq_right (hx.trans zero_le_one), max_eq_left hx]
  have hF_top : Tendsto F atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [F]; rw [Set.coe_projIcc, min_eq_left hx, max_eq_right zero_le_one]
  have hval : localStieltjesIntegral F id 0 1 = 1 / 2 := by
    have hid : (id : ℝ → ℝ) = fun x ↦ (1 : ℝ) * x := funext fun x ↦ (one_mul x).symm
    rw [hid, localStieltjesIntegral_const_mul_id F 1 zero_le_one, one_mul]
    have hcongr : EqOn F id (Ioc 0 1) := fun x hx ↦ by
      simp [F, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hx)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [id]
    rw [integral_id]
    norm_num
  have hw_int : Integrable (fun x ↦ √(F x * (1 - F x))) volume := by
    have hdom : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc])).integrable_indicator
        measurableSet_Icc
    have hw_cont : Continuous (fun x ↦ √(F x * (1 - F x))) := by fun_prop
    refine hdom.mono' hw_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Real.sqrt_le_one]
      have hFx : F x ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one x).property
      nlinarith [hFx.1, hFx.2]
    · rw [Set.indicator_of_notMem hx]
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx0 | hx1
      · dsimp only [F]
        rw [Set.coe_projIcc, min_eq_right (hx0.le.trans zero_le_one), max_eq_left hx0.le]
        simp
      · dsimp only [F]
        rw [Set.coe_projIcc, min_eq_left hx1.le, max_eq_right zero_le_one]
        simp
  have himp : ImproperStieltjesIntegrable (fun x ↦ √(F x * (1 - F x))) id := by
    have hid : (id : ℝ → ℝ) = fun x ↦ (1 : ℝ) * x := funext fun x ↦ (one_mul x).symm
    rw [hid]
    exact (improperStieltjesIntegral_const_mul_id 1 hw_int).1
  have htail := tendsto_mul_eq_zero_of_improperStieltjesIntegrable hF_mono hF_cont hF_bot hF_top
    (monotone_id.isLocallyBV) (fun _ ↦ continuous_id.continuousAt.continuousWithinAt) himp
  exact ⟨hval, himp, htail.1, htail.2⟩

end MeasureTheory
