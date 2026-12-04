module

public import PaperLib.Analysis.PDE.EulerAlignment.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Euler-Alignment Conservation Laws, Maximum Principle, and Effective-Flux Equivalence

Conservation of periodic mass and momentum, antisymmetric Fubini orthogonality of the Cucker–Smale
alignment force, the velocity maximum and minimum principle, and the bidirectional equivalence
between smooth periodic velocity solutions `(ρ, u)` and effective-flux solutions `(ρ, u, G)` of the
one-dimensional Euler-alignment system under standard Lean axioms.

## Main declarations

* `PDE.EulerAlignment.periodicMass_const_of_isClassicalPeriodicAlignmentSolOn`,
  `PDE.EulerAlignment.periodicMass_const_of_isClassicalPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.periodicMass_const_of_isGlobalSmoothPeriodicAlignmentSol`,
  `PDE.EulerAlignment.periodicMass_const_of_isGlobalSmoothPeriodicEffectiveSol`
* `PDE.EulerAlignment.integral_mul_torusAlignForce_eq_zero`,
  `PDE.EulerAlignment.periodicMomentum_const_of_isClassicalPeriodicAlignmentSolOn`,
  `PDE.EulerAlignment.periodicMomentum_const_of_isGlobalSmoothPeriodicAlignmentSol`
* `PDE.EulerAlignment.velocity_mem_Icc_inf_sup_of_isClassicalPeriodicAlignmentSolOn`,
  `PDE.EulerAlignment.velocity_mem_Icc_inf_sup_of_isGlobalSmoothPeriodicAlignmentSol`
* `PDE.EulerAlignment.IsSmoothPeriodicAlignmentSolOn.isSmoothPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.IsGlobalSmoothPeriodicAlignmentSol.isGlobalSmoothPeriodicEffectiveSol`,
  `PDE.EulerAlignment.IsSmoothPeriodicEffectiveSolOn.isSmoothPeriodicAlignmentSolOn`,
  `PDE.EulerAlignment.IsGlobalSmoothPeriodicEffectiveSol.isGlobalSmoothPeriodicAlignmentSol`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PDE.EulerAlignment

section ConservationAndMaxPrinciple

private lemma nonneg_deriv_of_strict_max_before {y : ℝ → ℝ} {t₁ y' M : ℝ}
    (ht₁ : 0 < t₁) (hy_eq : y t₁ = M) (hy_lt : ∀ s ∈ Ico 0 t₁, y s < M)
    (hderiv : HasDerivWithinAt y y' (Icc 0 t₁) t₁) : 0 ≤ y' := by
  have hslope : Tendsto (slope y t₁) (𝓝[<] t₁) (𝓝 y') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left <| nhdsWithin_le_iff.mpr
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁) fun s hs ↦ ⟨⟨hs.1.le, hs.2.le⟩, hs.2.ne⟩)
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsLT ht₁] with s hs
  simpa only [slope_def_field] using
    div_nonneg_of_nonpos (by linarith [hy_lt s ⟨hs.1.le, hs.2⟩]) (sub_neg.mpr hs.2).le

private lemma contDiffOn_slab_space_hasDerivAt {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ f (t, y)) (fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, x) (0, 1)) x :=
  HasFDerivWithinAt.comp_hasDerivAt x
    (hf.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    (Filter.Eventually.of_forall fun y ↦ ⟨ht, mem_univ y⟩)

private lemma continuousOn_slab_space_deriv {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) (Icc 0 T ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn
    (hf.continuousOn_fderivWithin hu le_rfl)).congr fun q hq ↦ ?_
  exact (contDiffOn_slab_space_hasDerivAt hf hq.1 q.2).deriv

private lemma intervalIntegral_const_of_pde_ab {T a b : ℝ} (hab : a ≤ b)
    {w wt : ℝ × ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 T ×ˢ univ))
    (hwt_cont : ContinuousOn wt (Icc 0 T ×ˢ univ))
    (hw_deriv : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ w (τ, x)) (wt (t, x)) (Icc 0 T) t)
    (hrhs_eq : ∀ t ∈ Icc 0 T, (∫ x in a..b, wt (t, x)) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in a..b, w (t, x)) = ∫ x in a..b, w (0, x) := by
  let M : ℝ → ℝ := fun s ↦ ∫ x in a..b, w (s, x)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hM_cont : ContinuousOn M (Icc 0 T) := by
    have hint_eq : M = fun s ↦ ∫ x in uIoc a b, w (s, x) := by
      ext s; exact (intervalIntegral.integral_of_le hab).trans (by rw [uIoc_of_le hab])
    rw [hint_eq]
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hw_cont.mono (prod_mono_right (subset_univ _)))
    have : Fact (volume (uIoc a b) < ⊤) :=
      ⟨by rw [uIoc_of_le hab, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine continuousOn_of_dominated
      (fun s hs ↦ ((hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ ↦ ⟨hs, mem_univ x⟩)).mono
          (uIoc_subset_uIcc.trans huIcc.subset)).aestronglyMeasurable measurableSet_uIoc)
      (fun s hs ↦ (ae_restrict_iff' measurableSet_uIoc).mpr <|
        Filter.Eventually.of_forall fun x hx ↦
          hC (s, x) ⟨hs, (uIoc_subset_uIcc.trans huIcc.subset) hx⟩)
      (integrable_const C)
      ((ae_restrict_iff' measurableSet_uIoc).mpr <| Filter.Eventually.of_forall fun x _ ↦
        hw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ x⟩)
  have hM_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt M 0 s := fun s hs ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hs)
    set K : Set ℝ := Metric.closedBall s (ε / 2)
    have hK_Ioo : K ⊆ Ioo 0 T := (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hK_Icc : K ⊆ Icc 0 T := hK_Ioo.trans Ioo_subset_Icc_self
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall s (ε / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
        (hwt_cont.mono (prod_mono hK_Icc (subset_univ _)))
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds s (by linarith))
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦
        ((hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x _ ↦ ⟨Ioo_subset_Icc_self hτ, mem_univ x⟩)).mono
          (uIoc_subset_uIcc.trans huIcc.subset)).aestronglyMeasurable measurableSet_uIoc)
      ((hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ ↦ ⟨Ioo_subset_Icc_self hs, mem_univ x⟩)).intervalIntegrable (μ := volume))
      (((hwt_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ ↦ ⟨Ioo_subset_Icc_self hs, mem_univ x⟩)).mono
        (uIoc_subset_uIcc.trans huIcc.subset)).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun x hx τ hτ ↦
        hC (τ, x) ⟨hτ, (uIoc_subset_uIcc.trans huIcc.subset) hx⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ τ hτ ↦
        (hw_deriv τ (hK_Icc hτ) x).hasDerivAt (Icc_mem_nhds (hK_Ioo hτ).1 (hK_Ioo hτ).2))).2
    rwa [hrhs_eq s (Ioo_subset_Icc_self hs)] at hleib
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ ↦ 0) ht_pos
      (hM_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hM_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hzero := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
    dsimp only [M] at hzero; linarith

private lemma periodicMass_const_of_continuity {T : ℝ} (hT : 0 < T)
    {ρ₀ : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ)) (hu_cd : ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1)
    (hinit : ∀ x : ℝ, ρ (0, x) = ρ₀ x)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x)) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x := by
  have hρu_cd : ContDiffOn ℝ 1 (fun q ↦ ρ q * u q) (Icc 0 T ×ˢ univ) := hρ_cd.mul hu_cd
  have hrhs_eq : ∀ s ∈ Icc 0 T,
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), -deriv (fun y ↦ ρ (s, y) * u (s, y)) x) = 0 := by
    intro s hs
    have hftc := intervalIntegral.integral_deriv_eq_sub (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (fun x _ ↦ (contDiffOn_slab_space_hasDerivAt hρu_cd hs x).differentiableAt)
      (((continuousOn_slab_space_deriv hT hρu_cd).comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ ↦ ⟨hs, mem_univ x⟩)).intervalIntegrable)
    have hρp : ρ (s, (-1 / 2 : ℝ) + 1) = ρ (s, (-1 / 2 : ℝ)) := (hper s hs).1 (-1 / 2)
    have hup : u (s, (-1 / 2 : ℝ) + 1) = u (s, (-1 / 2 : ℝ)) := (hper s hs).2 (-1 / 2)
    rw [intervalIntegral.integral_neg, hftc, show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num,
      hρp, hup, sub_self, neg_zero]
  exact (intervalIntegral_const_of_pde_ab (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    hρ_cd.continuousOn (continuousOn_slab_space_deriv hT hρu_cd).neg hpde hrhs_eq ht).trans
    (by congr 1; ext x; exact hinit x)

/-- Conservation of periodic mass for classical `C¹` `1`-periodic velocity solutions of the
Euler-alignment system: `∫_{-1/2}^{1/2} ρ(t, x) dx = ∫_{-1/2}^{1/2} ρ₀(x) dx` for `t ∈ [0, T]`. -/
theorem periodicMass_const_of_isClassicalPeriodicAlignmentSolOn {ψ : UnitAddCircle → ℝ}
    {ρ₀ u₀ : ℝ → ℝ} {T : ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x)) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x := by
  rcases isClassicalPeriodicAlignmentSolOn_iff.mp hsol with ⟨hT, hρ_cd, hu_cd, hper, hinit, hpde⟩
  exact periodicMass_const_of_continuity hT hρ_cd hu_cd hper (fun x ↦ (hinit x).1)
    (fun s hs x ↦ (hpde s hs x).1) ht

/-- Conservation of periodic mass for classical `C¹` `1`-periodic effective-flux solutions of the
Euler-alignment system: `∫_{-1/2}^{1/2} ρ(t, x) dx = ∫_{-1/2}^{1/2} ρ₀(x) dx` for `t ∈ [0, T]`. -/
theorem periodicMass_const_of_isClassicalPeriodicEffectiveSolOn {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x)) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, _, hper, hinit, hpde⟩
  exact periodicMass_const_of_continuity hT hρ_cd hu_cd
    (fun s hs ↦ ⟨(hper s hs).1, (hper s hs).2.1⟩) (fun x ↦ (hinit x).1)
    (fun s hs x ↦ (hpde s hs x).1) ht

/-- Conservation of periodic mass for global smooth `1`-periodic velocity solutions on `[0, +∞)`. -/
theorem periodicMass_const_of_isGlobalSmoothPeriodicAlignmentSol {ψ : UnitAddCircle → ℝ}
    {ρ₀ u₀ : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x)) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x :=
  periodicMass_const_of_isClassicalPeriodicAlignmentSolOn
    ((hsol.restrict_Icc (T := max t 1)
      (lt_max_of_lt_right zero_lt_one)).isClassicalPeriodicAlignmentSolOn)
    ⟨ht, le_max_left t 1⟩

/-- Conservation of periodic mass for global smooth `1`-periodic effective-flux solutions on
`[0, +∞)`. -/
theorem periodicMass_const_of_isGlobalSmoothPeriodicEffectiveSol {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u G) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x)) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x :=
  periodicMass_const_of_isClassicalPeriodicEffectiveSolOn
    (hsol.isClassicalPeriodicEffectiveSolOn (T := max t 1) (lt_max_of_lt_right zero_lt_one))
    ⟨ht, le_max_left t 1⟩

/-- Antisymmetric Fubini cancellation of the periodic alignment force: for an even kernel
`ψ ∈ L¹(UnitAddCircle)` (`ψ (-z) = ψ z`) and continuous `1`-periodic profiles `ρ, u : ℝ → ℝ`,
`∫_{-1/2}^{1/2} ρ(x) torusAlignForce ψ ρ u x dx = 0`. -/
theorem integral_mul_torusAlignForce_eq_zero {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_even : ∀ z : UnitAddCircle, ψ (-z) = ψ z)
    {ρ u : ℝ → ℝ} (hρ_cont : Continuous ρ) (hu_cont : Continuous u)
    (hρ_per : Periodic ρ 1) (hu_per : Periodic u 1) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ x * torusAlignForce ψ ρ u x) = 0 := by
  have hρu_per : Periodic (fun y ↦ ρ y * u y) 1 := fun y ↦ by
    change ρ (y + 1) * u (y + 1) = ρ y * u y; rw [hρ_per y, hu_per y]
  have hf_per : Periodic (fun x ↦ ρ x * torusAlignForce ψ ρ u x) 1 := fun x ↦ by
    change ρ (x + 1) * torusAlignForce ψ ρ u (x + 1) = ρ x * torusAlignForce ψ ρ u x
    rw [hρ_per x, periodic_torusAlignForce ψ hρ_per hu_per x]
  rw [← integral_lift_eq_intervalIntegral hf_per]
  have hshift : ∀ (g : UnitAddCircle → ℝ) (z : UnitAddCircle),
      (∫ y : UnitAddCircle, ψ y * g (z - y)) = ∫ y : UnitAddCircle, ψ (z - y) * g y :=
    fun g z ↦ (integral_sub_left_eq_self (fun y ↦ ψ y * g (z - y)) volume z).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp only [sub_sub_cancel]))
  have hlift_eq : ∀ x : UnitAddCircle, hf_per.lift x =
      ∫ y : UnitAddCircle, ψ (x - y) * (hρ_per.lift x * hρ_per.lift y *
        (hu_per.lift y - hu_per.lift x)) := fun x ↦ by
    obtain ⟨rx, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hf_per.lift_coe, torusAlignForce_apply, torusConv_eq_scalarConv_lift ψ hρu_per rx,
      torusConv_eq_scalarConv_lift ψ hρ_per rx]
    have hψs := (Measure.measurePreserving_sub_left (volume : Measure UnitAddCircle)
      (rx : UnitAddCircle)).integrable_comp_of_integrable hψ_int
    have hm1 := memLp_top_lift_of_continuous (hρ_cont.mul hu_cont) hρu_per
    have hm2 := memLp_top_lift_of_continuous hρ_cont hρ_per
    have hint1 : Integrable (fun y : UnitAddCircle ↦ ψ ((rx : UnitAddCircle) - y) *
        hρu_per.lift y) volume :=
      hψs.mul_bdd hm1.aestronglyMeasurable (ae_le_lpNorm_exponent_top hm1)
    have hint2 : Integrable (fun y : UnitAddCircle ↦ ψ ((rx : UnitAddCircle) - y) *
        hρ_per.lift y) volume :=
      hψs.mul_bdd hm2.aestronglyMeasurable (ae_le_lpNorm_exponent_top hm2)
    simp only [MeasureTheory.scalarConv_apply, hshift]
    rw [mul_sub, ← mul_assoc, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hint1.const_mul _) (hint2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    obtain ⟨ry, rfl⟩ := QuotientAddGroup.mk_surjective y
    simp only [hρ_per.lift_coe, hu_per.lift_coe, hρu_per.lift_coe]; ring
  simp_rw [hlift_eq]
  let F : UnitAddCircle × UnitAddCircle → ℝ := fun p ↦
    ψ (p.1 - p.2) * (hρ_per.lift p.1 * hρ_per.lift p.2 * (hu_per.lift p.2 - hu_per.lift p.1))
  have hF_int : Integrable F (volume.prod (volume : Measure UnitAddCircle)) := by
    have hψ_prod : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ ψ (p.1 - p.2))
        (volume.prod volume) :=
      (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
        (hψ_int.comp_fst (μ := volume) (ν := volume))
    have hcρ : Continuous hρ_per.lift :=
      (QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
        hρ_cont
    have hcu : Continuous hu_per.lift :=
      (QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
        hu_cont
    have hbd_cont : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
        hρ_per.lift p.1 * hρ_per.lift p.2 * (hu_per.lift p.2 - hu_per.lift p.1) := by fun_prop
    have hbd_mem := hbd_cont.memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (volume.prod (volume : Measure UnitAddCircle))
    exact hψ_prod.mul_bdd hbd_mem.aestronglyMeasurable (ae_le_lpNorm_exponent_top hbd_mem)
  have hswap : (∫ p : UnitAddCircle × UnitAddCircle, F p) =
      ∫ p : UnitAddCircle × UnitAddCircle, F p.swap := (integral_prod_swap F).symm
  have hneg : (∫ p : UnitAddCircle × UnitAddCircle, F p.swap) =
      -∫ p : UnitAddCircle × UnitAddCircle, F p := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F, Prod.swap]; rw [← neg_sub p.1 p.2, hψ_even (p.1 - p.2)]; ring
  simpa only [F] using (integral_prod F hF_int).symm.trans (by linarith : ∫ p, F p = 0)

private lemma continuousOn_torusConv_slab {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) {T : ℝ}
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hf_per : ∀ s ∈ Icc 0 T, Periodic (fun x ↦ f (s, x)) 1) :
    ContinuousOn (fun q : ℝ × ℝ ↦ torusConv ψ (fun y ↦ f (q.1, y)) q.2) (Icc 0 T ×ˢ univ) := by
  by_cases hT : 0 ≤ T
  · have hle_half : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
    have hint_eq : (fun q : ℝ × ℝ ↦ torusConv ψ (fun y ↦ f (q.1, y)) q.2) =
        fun q ↦ ∫ y in uIoc (-1 / 2 : ℝ) (1 / 2), ψ (y : UnitAddCircle) * f (q.1, q.2 - y) := by
      ext q; rw [torusConv_apply, intervalIntegral.integral_of_le hle_half, uIoc_of_le hle_half]
    rw [hint_eq]
    have hψ_int' : IntegrableOn (fun y : ℝ ↦ ψ (y : UnitAddCircle))
        (uIoc (-1 / 2 : ℝ) (1 / 2)) volume := by
      rw [uIoc_of_le hle_half]
      have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable
        hψ_int
      rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hf_cont.mono (prod_mono_right (subset_univ _)))
    have hf_bd : ∀ s ∈ Icc 0 T, ∀ z : ℝ, ‖f (s, z)‖ ≤ C := fun s hs z ↦ by
      obtain ⟨y, hy_mem, hy_eq⟩ := (hf_per s hs).exists_mem_Ico₀ one_pos z
      simpa only [hy_eq] using
        hC (s, y) ⟨hs, Ico_subset_Icc_self (by simpa [zero_add] using hy_mem)⟩
    refine continuousOn_of_dominated
      (fun q hq ↦ hψ_int'.aestronglyMeasurable.mul ((hf_cont.comp
        (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
        (fun _ _ ↦ ⟨hq.1, mem_univ _⟩)).aestronglyMeasurable measurableSet_uIoc))
      (fun q hq ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf_bd q.1 hq.1 (q.2 - y)) (norm_nonneg _))
      (hψ_int'.norm.mul_const C)
      (Filter.Eventually.of_forall fun y ↦ continuousOn_const.mul <|
        hf_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const))
          fun q hq ↦ ⟨hq.1, mem_univ _⟩)
  · rw [Icc_eq_empty hT, empty_prod]; exact continuousOn_empty _

/-- Conservation of periodic momentum for classical `C¹` `1`-periodic velocity solutions of the
Euler-alignment system when `ψ ∈ L¹(UnitAddCircle)` is even (`ψ (-z) = ψ z`):
`∫_{-1/2}^{1/2} ρ(t, x) u(t, x) dx = ∫_{-1/2}^{1/2} ρ₀(x) u₀(x) dx` for `t ∈ [0, T]`. -/
theorem periodicMomentum_const_of_isClassicalPeriodicAlignmentSolOn {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_even : ∀ z : UnitAddCircle, ψ (-z) = ψ z)
    {ρ₀ u₀ : ℝ → ℝ} {T : ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x) * u (t, x)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x * u₀ x := by
  rcases isClassicalPeriodicAlignmentSolOn_iff.mp hsol with ⟨hT, hρ_cd, hu_cd, hper, hinit, hpde⟩
  let w : ℝ × ℝ → ℝ := fun q ↦ ρ q * u q
  let wt : ℝ × ℝ → ℝ := fun q ↦
    -deriv (fun y ↦ ρ (q.1, y) * u (q.1, y) ^ 2) q.2 +
      ρ q * torusAlignForce ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
  have hρu2_cd : ContDiffOn ℝ 1 (fun q ↦ ρ q * u q ^ 2) (Icc 0 T ×ˢ univ) :=
    hρ_cd.mul (hu_cd.pow 2)
  have hw_deriv : ∀ s ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ w (τ, x)) (wt (s, x)) (Icc 0 T) s := fun s hs x ↦ by
    obtain ⟨hdρ, hdu⟩ := hpde s hs x
    have hρ_dx := (contDiffOn_slab_space_hasDerivAt hρ_cd hs x).differentiableAt.hasDerivAt
    have hu_dx := (contDiffOn_slab_space_hasDerivAt hu_cd hs x).differentiableAt.hasDerivAt
    have hru_dx : deriv (fun y ↦ ρ (s, y) * u (s, y)) x =
        deriv (fun y ↦ ρ (s, y)) x * u (s, x) + ρ (s, x) * deriv (fun y ↦ u (s, y)) x :=
      (hρ_dx.mul hu_dx).deriv
    have hru2_dx : deriv (fun y ↦ ρ (s, y) * u (s, y) ^ 2) x =
        deriv (fun y ↦ ρ (s, y)) x * u (s, x) ^ 2 +
          ρ (s, x) * (2 * u (s, x) * deriv (fun y ↦ u (s, y)) x) := by
      have hsq_eq : (fun y ↦ ρ (s, y) * u (s, y) ^ 2) =
          (fun y ↦ ρ (s, y)) * ((fun y ↦ u (s, y)) * (fun y ↦ u (s, y))) := by ext y; simp [sq]
      rw [hsq_eq, (hρ_dx.mul (hu_dx.mul hu_dx)).deriv]; simp only [Pi.mul_apply]; ring
    refine (hdρ.mul hdu).congr_deriv ?_
    dsimp only [wt] at hru_dx ⊢; rw [hru_dx, hru2_dx]; ring
  have hper_mul : ∀ s ∈ Icc 0 T, Periodic (fun y ↦ ρ (s, y) * u (s, y)) 1 := fun s hs y ↦ by
    have hρp : ρ (s, y + 1) = ρ (s, y) := (hper s hs).1 y
    have hup : u (s, y + 1) = u (s, y) := (hper s hs).2 y
    change ρ (s, y + 1) * u (s, y + 1) = ρ (s, y) * u (s, y); rw [hρp, hup]
  have hwt_cont : ContinuousOn wt (Icc 0 T ×ˢ univ) := by
    dsimp only [wt]; simp_rw [torusAlignForce_apply]
    exact (continuousOn_slab_space_deriv hT hρu2_cd).neg.add <| hρ_cd.continuousOn.mul <|
      (continuousOn_torusConv_slab hψ_int (hρ_cd.continuousOn.mul hu_cd.continuousOn) hper_mul).sub
        (hu_cd.continuousOn.mul <| continuousOn_torusConv_slab hψ_int hρ_cd.continuousOn
          fun s hs ↦ (hper s hs).1)
  have hrhs_eq : ∀ s ∈ Icc 0 T, (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), wt (s, x)) = 0 := fun s hs ↦ by
    have hint_pos : IntervalIntegrable
        (fun y ↦ deriv (fun z ↦ ρ (s, z) * u (s, z) ^ 2) y) volume (-1 / 2) (1 / 2) :=
      ((continuousOn_slab_space_deriv hT hρu2_cd).comp (continuousOn_const.prodMk continuousOn_id)
        fun x _ ↦ ⟨hs, mem_univ x⟩).intervalIntegrable
    have hint_neg : IntervalIntegrable
        (fun y ↦ -deriv (fun z ↦ ρ (s, z) * u (s, z) ^ 2) y) volume (-1 / 2) (1 / 2) :=
      hint_pos.neg
    have hρ_sl : Continuous (fun y ↦ ρ (s, y)) :=
      hρ_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨hs, mem_univ _⟩
    have hu_sl : Continuous (fun y ↦ u (s, y)) :=
      hu_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨hs, mem_univ _⟩
    have hforce_cont : Continuous (torusAlignForce ψ (fun y ↦ ρ (s, y)) (fun y ↦ u (s, y))) := by
      rw [torusAlignForce_def]
      exact (continuous_torusConv hψ_int (hρ_sl.mul hu_sl) (hper_mul s hs)).sub
        (hu_sl.mul (continuous_torusConv hψ_int hρ_sl (hper s hs).1))
    have hpart2_int : IntervalIntegrable
        (fun x ↦ ρ (s, x) * torusAlignForce ψ (fun y ↦ ρ (s, y)) (fun y ↦ u (s, y)) x)
        volume (-1 / 2) (1 / 2) :=
      (hρ_sl.mul hforce_cont).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (contDiffOn_slab_space_hasDerivAt hρu2_cd hs x).differentiableAt) hint_pos
    have hρp : ρ (s, (-1 / 2 : ℝ) + 1) = ρ (s, (-1 / 2 : ℝ)) := (hper s hs).1 (-1 / 2)
    have hup : u (s, (-1 / 2 : ℝ) + 1) = u (s, (-1 / 2 : ℝ)) := (hper s hs).2 (-1 / 2)
    have hpart1 : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        -deriv (fun y ↦ ρ (s, y) * u (s, y) ^ 2) x) = 0 := by
      rw [intervalIntegral.integral_neg, hftc, show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num,
        hρp, hup, sub_self, neg_zero]
    have hpart2 := integral_mul_torusAlignForce_eq_zero hψ_int hψ_even hρ_sl hu_sl
      (hper s hs).1 (hper s hs).2
    rw [show (fun x ↦ wt (s, x)) = fun x ↦ -deriv (fun y ↦ ρ (s, y) * u (s, y) ^ 2) x +
        ρ (s, x) * torusAlignForce ψ (fun y ↦ ρ (s, y)) (fun y ↦ u (s, y)) x from rfl,
      intervalIntegral.integral_add hint_neg hpart2_int, hpart1, hpart2, add_zero]
  exact (intervalIntegral_const_of_pde_ab (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (hρ_cd.mul hu_cd).continuousOn hwt_cont hw_deriv hrhs_eq ht).trans (by
    congr 1; ext x; change ρ (0, x) * u (0, x) = _; rw [(hinit x).1, (hinit x).2])

/-- Conservation of periodic momentum for global smooth `1`-periodic velocity solutions on
`[0, +∞)` under an even kernel `ψ ∈ L¹(UnitAddCircle)`. -/
theorem periodicMomentum_const_of_isGlobalSmoothPeriodicAlignmentSol {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_even : ∀ z : UnitAddCircle, ψ (-z) = ψ z)
    {ρ₀ u₀ : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x) * u (t, x)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x * u₀ x :=
  periodicMomentum_const_of_isClassicalPeriodicAlignmentSolOn hψ_int hψ_even
    ((hsol.restrict_Icc (T := max t 1)
      (lt_max_of_lt_right zero_lt_one)).isClassicalPeriodicAlignmentSolOn)
    ⟨ht, le_max_left t 1⟩

private lemma velocity_extremum_of_isClassicalPeriodicAlignmentSolOn {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ} {T : ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u)
    (hρ_nn : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, σ * u (t, x) ≤ ⨆ y : ℝ, σ * u₀ y := by
  rcases isClassicalPeriodicAlignmentSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, hper, hinit, hpde⟩
  have hu₀_cont : Continuous (fun y ↦ σ * u₀ y) :=
    (continuous_const.mul (hu_cd.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨left_mem_Icc.mpr hT.le, mem_univ _⟩)).congr fun x ↦ by
        change σ * u (0, x) = σ * u₀ x; rw [(hinit x).2]
  have hu₀_per : Periodic (fun y ↦ σ * u₀ y) 1 := fun x ↦ by
    change σ * u₀ (x + 1) = σ * u₀ x
    have hup : u (0, x + 1) = u (0, x) := (hper 0 (left_mem_Icc.mpr hT.le)).2 x
    rw [← (hinit (x + 1)).2, ← (hinit x).2, hup]
  have hbdd := bddAbove_range_of_continuous_periodic hu₀_cont hu₀_per
  let M : ℝ := ⨆ y : ℝ, σ * u₀ y
  intro t ht x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices hle : ∀ s ∈ Icc 0 T, ∀ z : ℝ, σ * u (s, z) ≤ M + (ε / (1 + T)) * (1 + s) by
    have h2 : (ε / (1 + T)) * (1 + t) ≤ ε :=
      (mul_le_mul_of_nonneg_left (show 1 + t ≤ 1 + T by linarith [ht.2])
        (div_nonneg hε.le (by linarith))).trans_eq
        (by field_simp [(by linarith : (1 + T : ℝ) ≠ 0)])
    linarith [hle t ht x]
  let δ : ℝ := ε / (1 + T)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let w : ℝ × ℝ → ℝ := fun q ↦ σ * u q - M - δ * (1 + q.1)
  have hw_cont : ContinuousOn w (Icc 0 T ×ˢ univ) :=
    ((continuousOn_const.mul hu_cd.continuousOn).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_const.add continuousOn_fst))
  by_contra! hnot
  obtain ⟨t₀, ht₀, x₀, hx₀⟩ := hnot
  let B : Set (ℝ × ℝ) := (Icc 0 T ×ˢ Icc (0 : ℝ) 1) ∩ w ⁻¹' Ici 0
  have hB_ne : B.Nonempty := by
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := (hper t₀ ht₀).2.exists_mem_Ico₀ one_pos x₀
    have hy₀_mem' : y₀ ∈ Ico (0 : ℝ) 1 := by simpa [zero_add] using hy₀_mem
    refine ⟨(t₀, y₀), ⟨⟨ht₀, Ico_subset_Icc_self hy₀_mem'⟩, ?_⟩⟩
    change 0 ≤ σ * u (t₀, y₀) - M - δ * (1 + t₀); rw [← hy₀_eq]; linarith
  have hB_compact : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((hw_cont.mono (prod_mono_right (subset_univ _))).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_Icc) isClosed_Ici) (fun _ h ↦ h.1)
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hB_compact.exists_isMinOn hB_ne continuousOn_fst
  let t₁ : ℝ := q₀.1; let x₁ : ℝ := q₀.2
  have ht₁_mem : t₁ ∈ Icc 0 T := hq₀_mem.1.1
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ by
    have hw0 : w (0, x₁) < 0 := by
      change σ * u (0, x₁) - M - δ * (1 + 0) < 0; rw [(hinit x₁).2]; linarith [le_ciSup hbdd x₁]
    have hmem : 0 ≤ w (t₁, x₁) := hq₀_mem.2
    rw [h0.symm] at hmem; linarith
  have hw_neg_before : ∀ s ∈ Ico 0 t₁, ∀ z : ℝ, w (s, z) < 0 := fun s hs z ↦ by
    obtain ⟨y, hy_mem, hy_eq⟩ := (hper s ⟨hs.1, hs.2.le.trans ht₁_mem.2⟩).2.exists_mem_Ico₀
      one_pos z
    have hy_mem' : y ∈ Ico (0 : ℝ) 1 := by simpa [zero_add] using hy_mem
    by_contra! hle
    exact (hq₀_min ⟨⟨⟨hs.1, hs.2.le.trans ht₁_mem.2⟩, Ico_subset_Icc_self hy_mem'⟩, by
      change 0 ≤ σ * u (s, y) - M - δ * (1 + s); rw [← hy_eq]; exact hle⟩).not_gt hs.2
  have hw_t₁_le : ∀ z : ℝ, w (t₁, z) ≤ 0 := fun z ↦ by
    have htend := ((hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, mem_univ z⟩) t₁ ht₁_mem).mono_left <| nhdsWithin_le_iff.mpr
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos) fun s hs ↦
          ⟨hs.1.le, hs.2.le.trans ht₁_mem.2⟩)
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs using (hw_neg_before s ⟨hs.1.le, hs.2⟩ z).le
  have hw_eq_zero : w (t₁, x₁) = 0 := le_antisymm (hw_t₁_le x₁) hq₀_mem.2
  have hmax_u : ∀ y : ℝ, σ * u (t₁, y) ≤ σ * u (t₁, x₁) := fun y ↦ by
    have h1 := hw_t₁_le y; dsimp only [w] at h1 hw_eq_zero; linarith
  have hdu_x : deriv (fun y ↦ u (t₁, y)) x₁ = 0 := by
    have hσ_du := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax_u)
    rw [deriv_const_mul σ (contDiffOn_slab_space_hasDerivAt hu_cd ht₁_mem x₁).differentiableAt,
      mul_eq_zero] at hσ_du
    exact hσ_du.resolve_left (by rcases hσ with rfl | rfl <;> norm_num)
  have hforce_le : σ * torusAlignForce ψ (fun y ↦ ρ (t₁, y)) (fun y ↦ u (t₁, y)) x₁ ≤ 0 := by
    rw [torusAlignForce_apply, torusConv_apply, torusConv_apply]
    have hle_half : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
    have hρ_cont : Continuous (fun y ↦ ρ (t₁, y)) :=
      hρ_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨ht₁_mem, mem_univ _⟩
    have hu_cont : Continuous (fun y ↦ u (t₁, y)) :=
      hu_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨ht₁_mem, mem_univ _⟩
    have hψ_i : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle)) volume (-1 / 2) (1 / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_half]
      have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable
        hψ_int
      rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint
    have hi1 : IntervalIntegrable
        (fun y : ℝ ↦ ψ (y : UnitAddCircle) * (ρ (t₁, x₁ - y) * u (t₁, x₁ - y)))
        volume (-1 / 2) (1 / 2) :=
      hψ_i.mul_continuousOn ((hρ_cont.mul hu_cont).comp
        ((continuous_const : Continuous fun _ : ℝ ↦ x₁).sub continuous_id)).continuousOn
    have hi2 : IntervalIntegrable
        (fun y : ℝ ↦ ψ (y : UnitAddCircle) * ρ (t₁, x₁ - y))
        volume (-1 / 2) (1 / 2) :=
      hψ_i.mul_continuousOn (hρ_cont.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ x₁).sub continuous_id)).continuousOn
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul _),
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle_half]
    refine integral_nonpos_of_ae ?_
    have hae_ψ : ∀ᵐ y : ℝ ∂volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2)),
        0 ≤ ψ (y : UnitAddCircle) := by
      have hae' := (UnitAddCircle.measurePreserving_mk (-1 / 2)).quasiMeasurePreserving.ae hψ_nn
      rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hae'
    filter_upwards [hae_ψ] with y hy
    rw [show σ * (ψ (y : UnitAddCircle) * (ρ (t₁, x₁ - y) * u (t₁, x₁ - y)) -
          u (t₁, x₁) * (ψ (y : UnitAddCircle) * ρ (t₁, x₁ - y))) =
        ψ (y : UnitAddCircle) * ρ (t₁, x₁ - y) * (σ * u (t₁, x₁ - y) - σ * u (t₁, x₁)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hy (hρ_nn t₁ ht₁_mem (x₁ - y))) (sub_nonpos.mpr (hmax_u (x₁ - y)))
  have hd_u := ((hpde t₁ ht₁_mem x₁).2.const_mul σ).mono (Icc_subset_Icc_right ht₁_mem.2)
  have hderiv_val := hd_u.derivWithin (uniqueDiffOn_Icc ht₁_pos t₁ ⟨ht₁_pos.le, le_rfl⟩)
  have hdt_le : derivWithin (fun τ ↦ σ * u (τ, x₁)) (Icc 0 t₁) t₁ ≤ 0 := by
    rw [hderiv_val, hdu_x]; nlinarith [hforce_le]
  have hd_w : HasDerivWithinAt (fun τ ↦ w (τ, x₁))
      (derivWithin (fun τ ↦ σ * u (τ, x₁)) (Icc 0 t₁) t₁ - δ) (Icc 0 t₁) t₁ := by
    rw [hderiv_val]
    have hd_lin : HasDerivWithinAt (fun τ ↦ M + δ * (1 + τ)) δ (Icc 0 t₁) t₁ := by
      simpa using (((hasDerivWithinAt_const t₁ (Icc 0 t₁) 1).add
        (hasDerivWithinAt_id t₁ (Icc 0 t₁))).const_mul δ).const_add M
    exact (hd_u.sub hd_lin).congr
      (fun s _ ↦ by dsimp only [w, Pi.sub_apply]; ring) (by dsimp only [w, Pi.sub_apply]; ring)
  linarith [nonneg_deriv_of_strict_max_before ht₁_pos hw_eq_zero
    (fun s hs ↦ hw_neg_before s hs x₁) hd_w]

/-- Velocity maximum and minimum principle for classical `C¹` `1`-periodic Euler-alignment
solutions with nonnegative kernel `ψ` and nonnegative density `ρ`:
`⨅ y : ℝ, u₀ y ≤ u (t, x) ∧ u (t, x) ≤ ⨆ y : ℝ, u₀ y` for all `t ∈ [0, T]` and `x : ℝ`. -/
theorem velocity_mem_Icc_inf_sup_of_isClassicalPeriodicAlignmentSolOn
    {ψ : UnitAddCircle → ℝ} (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {ρ₀ u₀ : ℝ → ℝ} {T : ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u)
    (hρ_nn : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x)) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, (⨅ y : ℝ, u₀ y) ≤ u (t, x) ∧ u (t, x) ≤ ⨆ y : ℝ, u₀ y := by
  have hup := velocity_extremum_of_isClassicalPeriodicAlignmentSolOn hψ_int hψ_nn hsol hρ_nn
    (σ := 1) (Or.inl rfl)
  have hlo := velocity_extremum_of_isClassicalPeriodicAlignmentSolOn hψ_int hψ_nn hsol hρ_nn
    (σ := -1) (Or.inr rfl)
  rcases isClassicalPeriodicAlignmentSolOn_iff.mp hsol with ⟨hT, _, hu_cd, hper, hinit, _⟩
  have hu₀_cont : Continuous u₀ :=
    (hu_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨left_mem_Icc.mpr hT.le, mem_univ _⟩).congr fun x ↦ (hinit x).2
  have hu₀_per : Periodic u₀ 1 := fun x ↦ by
    rw [← (hinit (x + 1)).2, ← (hinit x).2]; exact (hper 0 (left_mem_Icc.mpr hT.le)).2 x
  have hbdd_lo := bddBelow_range_of_continuous_periodic hu₀_cont hu₀_per
  have hbdd_neg := bddAbove_range_of_continuous_periodic hu₀_cont.neg fun x ↦ by
    change -u₀ (x + 1) = -u₀ x; rw [hu₀_per x]
  have hsup_neg : (⨆ y : ℝ, (-1 : ℝ) * u₀ y) = -(⨅ y : ℝ, u₀ y) := by
    simp only [neg_one_mul]
    exact le_antisymm (ciSup_le fun y ↦ neg_le_neg (ciInf_le hbdd_lo y))
      (neg_le.mpr (le_ciInf fun y ↦ neg_le.mp (le_ciSup hbdd_neg y)))
  intro t ht x
  refine ⟨?_, by simpa only [one_mul] using hup t ht x⟩
  have h1 := hlo t ht x; rw [hsup_neg] at h1; linarith

/-- Velocity maximum and minimum principle for global smooth `1`-periodic Euler-alignment solutions
on `[0, +∞)` with nonnegative kernel `ψ` and nonnegative density `ρ`. -/
theorem velocity_mem_Icc_inf_sup_of_isGlobalSmoothPeriodicAlignmentSol
    {ψ : UnitAddCircle → ℝ} (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {ρ₀ u₀ : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u)
    (hρ_nn : ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, 0 ≤ ρ (t, x)) :
    ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, (⨅ y : ℝ, u₀ y) ≤ u (t, x) ∧ u (t, x) ≤ ⨆ y : ℝ, u₀ y :=
  fun t ht x ↦ velocity_mem_Icc_inf_sup_of_isClassicalPeriodicAlignmentSolOn hψ_int hψ_nn
    ((hsol.restrict_Icc (T := max t 1)
      (lt_max_of_lt_right zero_lt_one)).isClassicalPeriodicAlignmentSolOn)
    (fun s hs ↦ hρ_nn s hs.1) t ⟨ht, le_max_left t 1⟩ x

end ConservationAndMaxPrinciple

section FormulationEquivalence

private lemma hasDerivAt_spacetime_time {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun τ ↦ f (τ, x)) (fderiv ℝ f (t, x) (1, 0)) t :=
  (((hf.differentiable (by simp)) (t, x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_spacetime_space {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun y ↦ f (t, y)) (fderiv ℝ f (t, x) (0, 1)) x :=
  (((hf.differentiable (by simp)) (t, x)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

private lemma contDiff_spacetime_space_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) (fderiv ℝ f q) := by
    ext q; exact (hasDerivAt_spacetime_space hf q.1 q.2).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

private lemma deriv_time_deriv_space_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    deriv (fun τ ↦ deriv (fun y ↦ f (τ, y)) x) t =
      deriv (fun y ↦ deriv (fun τ ↦ f (τ, y)) t) x := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hdf_at := ((hdf.differentiable (by simp)) (t, x)).hasFDerivAt
  let L₁ := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
  let L₂ := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have h2 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  have hd_tx : HasDerivAt (fun τ ↦ deriv (fun y ↦ f (τ, y)) x)
      (fderiv ℝ (fderiv ℝ f) (t, x) (1, 0) (0, 1)) t := by
    have hcomp := (L₁.hasFDerivAt.comp (t, x) hdf_at).comp_hasDerivAt t h1
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (hasDerivAt_spacetime_space hf τ x).deriv)
  have hd_xt : HasDerivAt (fun y ↦ deriv (fun τ ↦ f (τ, y)) t)
      (fderiv ℝ (fderiv ℝ f) (t, x) (0, 1) (1, 0)) x := by
    have hcomp := (L₂.hasFDerivAt.comp (t, x) hdf_at).comp_hasDerivAt x h2
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (hasDerivAt_spacetime_time hf t y).deriv)
  rw [hd_tx.deriv, hd_xt.deriv]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma hasDerivAt_momentumResidual_space {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle))
    {ρ u : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hu : ContDiff ℝ ∞ u)
    (hper : ∀ s : ℝ, Periodic (fun y ↦ ρ (s, y)) 1 ∧ Periodic (fun y ↦ u (s, y)) 1)
    {t : ℝ}
    (hmass : ∀ y : ℝ, deriv (fun τ ↦ ρ (τ, y)) t + deriv (fun z ↦ ρ (t, z) * u (t, z)) y = 0)
    (x : ℝ) :
    HasDerivAt
      (fun y ↦ deriv (fun τ ↦ u (τ, y)) t + u (t, y) * deriv (fun z ↦ u (t, z)) y -
        torusAlignForce ψ (fun z ↦ ρ (t, z)) (fun z ↦ u (t, z)) y)
      (deriv (fun τ ↦ torusEffectiveFlux ψ (fun z ↦ ρ (τ, z)) (fun z ↦ u (τ, z)) x) t +
        deriv (fun y ↦ u (t, y) * torusEffectiveFlux ψ (fun z ↦ ρ (t, z)) (fun z ↦ u (t, z)) y) x)
      x := by
  let Gf : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun z ↦ ρ (q.1, z)) (fun z ↦ u (q.1, z)) q.2
  have hGf_smooth : ContDiff ℝ ∞ Gf := by
    have heq : Gf = fun q ↦
        deriv (fun z ↦ u (q.1, z)) q.2 + torusConv ψ (fun z ↦ ρ (q.1, z)) q.2 := by
      ext q; exact torusEffectiveFlux_apply _ _ _ _
    rw [heq]
    exact (contDiff_spacetime_space_deriv hu).add
      (contDiff_torusConv_spacetime hψ hρ fun s ↦ (hper s).1)
  have hut_smooth : ContDiff ℝ ∞ (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) := by
    have heq : (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) =
        fun y ↦ (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) (fderiv ℝ u (t, y)) := by
      ext y; exact (hasDerivAt_spacetime_time hu t y).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp
      ((hu.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_id))
  have hd_ut : HasDerivAt (fun y ↦ deriv (fun τ ↦ u (τ, y)) t)
      (deriv (fun τ ↦ deriv (fun y ↦ u (τ, y)) x) t) x :=
    (deriv_time_deriv_space_comm hu t x) ▸ ((hut_smooth.differentiable (by simp)) x).hasDerivAt
  have huGf_smooth : ContDiff ℝ ∞ (fun y ↦ u (t, y) * Gf (t, y)) :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).mul
      (hGf_smooth.comp (contDiff_const.prodMk contDiff_id))
  have hd_uGf := ((huGf_smooth.differentiable (by simp)) x).hasDerivAt
  have hρu_cd1 : ContDiff ℝ 1 (fun y ↦ ρ (t, y) * u (t, y)) :=
    (((hρ.comp (contDiff_const.prodMk contDiff_id)).mul
      (hu.comp (contDiff_const.prodMk contDiff_id))).of_le (by simp))
  have hρu_per : Periodic (fun y ↦ ρ (t, y) * u (t, y)) 1 := fun y ↦ by
    have h1 : ρ (t, y + 1) = ρ (t, y) := (hper t).1 y
    have h2 : u (t, y + 1) = u (t, y) := (hper t).2 y
    change ρ (t, y + 1) * u (t, y + 1) = ρ (t, y) * u (t, y); rw [h1, h2]
  have hd_conv_x : HasDerivAt (torusConv ψ (fun y ↦ ρ (t, y) * u (t, y)))
      (-torusConv ψ (fun y ↦ deriv (fun τ ↦ ρ (τ, y)) t) x) x := by
    have h1 := hasDerivAt_torusConv_space hψ hρu_cd1 hρu_per x
    have h2 : torusConv ψ (deriv (fun y ↦ ρ (t, y) * u (t, y))) x =
        -torusConv ψ (fun y ↦ deriv (fun τ ↦ ρ (τ, y)) t) x := by
      rw [torusConv_apply, torusConv_apply, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have heq_d : deriv (fun z ↦ ρ (t, z) * u (t, z)) (x - y) =
          -deriv (fun τ ↦ ρ (τ, x - y)) t := by linarith [hmass (x - y)]
      rw [heq_d]; ring
    rwa [h2] at h1
  have hd_conv_t := hasDerivAt_torusConv_time hψ (hρ.of_le (by simp)) (fun s ↦ (hper s).1) t x
  have hd_ux_t : DifferentiableAt ℝ (fun τ ↦ deriv (fun y ↦ u (τ, y)) x) t :=
    (((contDiff_spacetime_space_deriv hu).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t
  have hd_Gf_t : HasDerivAt (fun τ ↦ Gf (τ, x))
      (deriv (fun τ ↦ deriv (fun y ↦ u (τ, y)) x) t +
        torusConv ψ (fun y ↦ deriv (fun τ ↦ ρ (τ, y)) t) x) t := by
    have heq : (fun τ ↦ Gf (τ, x)) =
        fun τ ↦ deriv (fun y ↦ u (τ, y)) x + torusConv ψ (fun z ↦ ρ (τ, z)) x := by
      ext τ; exact torusEffectiveFlux_apply _ _ _ _
    rw [heq]; exact hd_ux_t.hasDerivAt.add hd_conv_t
  have hres_eq :
      (fun y ↦ deriv (fun τ ↦ u (τ, y)) t + u (t, y) * deriv (fun z ↦ u (t, z)) y -
        torusAlignForce ψ (fun z ↦ ρ (t, z)) (fun z ↦ u (t, z)) y) =
      fun y ↦ deriv (fun τ ↦ u (τ, y)) t + u (t, y) * Gf (t, y) -
        torusConv ψ (fun z ↦ ρ (t, z) * u (t, z)) y := by
    ext y; dsimp only [Gf]; rw [torusAlignForce_apply, torusEffectiveFlux_apply]; ring
  rw [hres_eq]
  refine ((hd_ut.add hd_uGf).sub hd_conv_x).congr_deriv ?_
  rw [hd_Gf_t.deriv]; dsimp only [Gf]; ring

/-- Every smooth `1`-periodic velocity solution `(ρ, u)` of the Euler-alignment system on `[0, T]`
induces a smooth `1`-periodic effective-flux solution `(ρ, u, G)` on `[0, T]` with
`G(t, x) = torusEffectiveFlux ψ (ρ(t, ·)) (u(t, ·)) x` and `G₀ = torusEffectiveFlux ψ ρ₀ u₀`. -/
theorem IsSmoothPeriodicAlignmentSolOn.isSmoothPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ} {T : ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u)
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) :
    IsSmoothPeriodicEffectiveSolOn ψ ρ₀ (torusEffectiveFlux ψ ρ₀ u₀) T ρ u
      (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) := by
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp hsol with ⟨hT, hρ, hu, hper, hinit, hpde⟩
  let G : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
  have hG_smooth : ContDiff ℝ ∞ G := by
    have heq : G = fun q ↦
        deriv (fun y ↦ u (q.1, y)) q.2 + torusConv ψ (fun y ↦ ρ (q.1, y)) q.2 := by
      ext q; exact torusEffectiveFlux_apply _ _ _ _
    rw [heq]
    exact (contDiff_spacetime_space_deriv hu).add
      (contDiff_torusConv_spacetime hψ hρ fun t ↦ (hper t).1)
  refine isSmoothPeriodicEffectiveSolOn_iff.mpr ⟨hT, hρ, hu, hG_smooth,
    fun t ↦ ⟨(hper t).1, (hper t).2, periodic_torusEffectiveFlux ψ (hper t).1 (hper t).2⟩,
    fun x ↦ ⟨(hinit x).1, ?_⟩, fun t ht x ↦ ?_⟩
  · dsimp only [G]
    rw [show (fun y ↦ ρ (0, y)) = ρ₀ from funext fun y ↦ (hinit y).1,
      show (fun y ↦ u (0, y)) = u₀ from funext fun y ↦ (hinit y).2]
  · refine ⟨(hpde t ht x).1, ?_, ?_⟩
    · have hres := hasDerivAt_momentumResidual_space hψ hρ hu hper (fun y ↦ (hpde t ht y).1) x
      have hres_zero : (fun y ↦
          deriv (fun τ ↦ u (τ, y)) t + u (t, y) * deriv (fun z ↦ u (t, z)) y -
            torusAlignForce ψ (fun z ↦ ρ (t, z)) (fun z ↦ u (t, z)) y) = fun _ ↦ 0 := by
        ext y; linarith [(hpde t ht y).2]
      rw [hres_zero] at hres
      exact ((hasDerivAt_const x (0 : ℝ)).unique hres).symm
    · dsimp only [G]; rw [torusEffectiveFlux_apply]; ring

/-- Global `[0, +∞)` derivation of the smooth `1`-periodic effective-flux system from a global
smooth `1`-periodic velocity solution. -/
theorem IsGlobalSmoothPeriodicAlignmentSol.isGlobalSmoothPeriodicEffectiveSol
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u)
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) :
    IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ (torusEffectiveFlux ψ ρ₀ u₀) ρ u
      (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) := by
  have h1 := isSmoothPeriodicEffectiveSolOn_iff.mp
    ((hsol.restrict_Icc (T := 1) zero_lt_one).isSmoothPeriodicEffectiveSolOn hψ)
  refine isGlobalSmoothPeriodicEffectiveSol_iff.mpr
    ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, fun t ht x ↦ ?_⟩
  have hT := isSmoothPeriodicEffectiveSolOn_iff.mp
    ((hsol.restrict_Icc (T := max t 1)
      (lt_max_of_lt_right zero_lt_one)).isSmoothPeriodicEffectiveSolOn hψ)
  exact hT.2.2.2.2.2.2 t ⟨ht, le_max_left t 1⟩ x

private lemma hasDerivAt_intervalIntegral_spacetime {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F (τ, x))
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun τ ↦ F (τ, x)) t) t := by
  let D : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q (1, 0)
  have hD_cont : Continuous D :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp
      ((hF.fderiv_right (m := ∞) (by simp)).continuous)
  have hD_eq : ∀ s x : ℝ, deriv (fun τ ↦ F (τ, x)) s = D (s, x) :=
    fun s x ↦ (hasDerivAt_spacetime_time hF s x).deriv
  have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD_cont.continuousOn
  have huIoc : uIoc (-1 / 2 : ℝ) (1 / 2) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]; exact Ioc_subset_Icc_self
  have hlt1 : t - 1 < t := by linarith
  have hlt2 : t < t + 1 := by linarith
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (t - 1) (t + 1)) (F' := fun τ x ↦ deriv (fun s ↦ F (s, x)) τ)
    (bound := fun _ ↦ M) (Ioo_mem_nhds hlt1 hlt2)
    (Filter.Eventually.of_forall fun τ ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (by
      have heq : (fun x ↦ deriv (fun s ↦ F (s, x)) t) = fun x ↦ D (t, x) :=
        funext fun x ↦ hD_eq t x
      rw [heq]
      exact (hD_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x hx τ hτ ↦ by
      rw [hD_eq τ x]; exact hM (τ, x) ⟨Ioo_subset_Icc_self hτ, huIoc hx⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ τ _ ↦ by
      rw [hD_eq τ x]; exact hasDerivAt_spacetime_time hF τ x)).2

/-- Converse recovery of the smooth `1`-periodic velocity formulation on `[0, T]` from a smooth
`1`-periodic effective-flux solution `(ρ, u, G)` when `ψ ∈ L¹(UnitAddCircle)` is even, the initial
mass `∫_{-1/2}^{1/2} ρ₀(x) dx` is nonzero, and total periodic momentum `∫_{-1/2}^{1/2} ρ u dx` is
conserved on `[0, T]`. -/
theorem IsSmoothPeriodicEffectiveSolOn.isSmoothPeriodicAlignmentSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsSmoothPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hu₀ : ∀ x : ℝ, u (0, x) = u₀ x)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_even : ∀ z : UnitAddCircle, ψ (-z) = ψ z)
    (hmass_ne : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x) ≠ 0)
    (hmom_const : ∀ t ∈ Icc 0 T,
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x) * u (t, x)) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x * u₀ x) :
    IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u := by
  have hclass := hsol.isClassicalPeriodicEffectiveSolOn
  rcases isSmoothPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ, hu, hG, hper, hinit, hpde⟩
  let Gf : ℝ × ℝ → ℝ :=
    fun q ↦ torusEffectiveFlux ψ (fun z ↦ ρ (q.1, z)) (fun z ↦ u (q.1, z)) q.2
  have hGf_smooth : ContDiff ℝ ∞ Gf := by
    have heq : Gf = fun q ↦
        deriv (fun z ↦ u (q.1, z)) q.2 + torusConv ψ (fun z ↦ ρ (q.1, z)) q.2 := by
      ext q; exact torusEffectiveFlux_apply _ _ _ _
    rw [heq]
    exact (contDiff_spacetime_space_deriv hu).add
      (contDiff_torusConv_spacetime hψ_int hρ fun s ↦ (hper s).1)
  have hG_eq_on : ∀ s ∈ Icc 0 T, ∀ y : ℝ, G (s, y) = Gf (s, y) := fun s hs y ↦ by
    dsimp only [Gf]; rw [torusEffectiveFlux_apply]; linarith [(hpde s hs y).2.2]
  refine isSmoothPeriodicAlignmentSolOn_iff.mpr
    ⟨hT, hρ, hu, fun s ↦ ⟨(hper s).1, (hper s).2.1⟩, fun x ↦ ⟨(hinit x).1, hu₀ x⟩,
      fun t ht x ↦ ⟨(hpde t ht x).1, ?_⟩⟩
  have hu_t := uniqueDiffOn_Icc hT t ht
  let R : ℝ → ℝ := fun y ↦
    deriv (fun τ ↦ u (τ, y)) t + u (t, y) * deriv (fun z ↦ u (t, z)) y -
      torusAlignForce ψ (fun z ↦ ρ (t, z)) (fun z ↦ u (t, z)) y
  have hdG_eq : ∀ y : ℝ, deriv (fun τ ↦ Gf (τ, y)) t = deriv (fun τ ↦ G (τ, y)) t := fun y ↦ by
    have hd1 : HasDerivWithinAt (fun τ ↦ Gf (τ, y)) (deriv (fun τ ↦ Gf (τ, y)) t) (Icc 0 T) t :=
      (hasDerivAt_spacetime_time hGf_smooth t y).deriv ▸
        (hasDerivAt_spacetime_time hGf_smooth t y).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun τ ↦ G (τ, y)) (deriv (fun τ ↦ G (τ, y)) t) (Icc 0 T) t :=
      (hasDerivAt_spacetime_time hG t y).deriv ▸
        (hasDerivAt_spacetime_time hG t y).hasDerivWithinAt
    have hd1' := hd1.congr (fun s hs ↦ hG_eq_on s hs y) (hG_eq_on t ht y)
    exact (hd1'.derivWithin hu_t).symm.trans (hd2.derivWithin hu_t)
  have hR_deriv0 : ∀ y : ℝ, HasDerivAt R 0 y := fun y ↦ by
    have hres := hasDerivAt_momentumResidual_space hψ_int hρ hu
      (fun s ↦ ⟨(hper s).1, (hper s).2.1⟩) (fun z ↦ (hpde t ht z).1) y
    have hsum0 : deriv (fun τ ↦ Gf (τ, y)) t + deriv (fun z ↦ u (t, z) * Gf (t, z)) y = 0 := by
      rw [hdG_eq y, show (fun z ↦ u (t, z) * Gf (t, z)) = fun z ↦ u (t, z) * G (t, z) from
        funext fun z ↦ by rw [hG_eq_on t ht z]]
      exact (hpde t ht y).2.1
    exact hsum0 ▸ hres
  have hR_const : ∀ y : ℝ, R y = R 0 := fun y ↦
    is_const_of_deriv_eq_zero (fun z ↦ (hR_deriv0 z).differentiableAt)
      (fun z ↦ (hR_deriv0 z).deriv) y 0
  have hρ_sl : Continuous (fun y ↦ ρ (t, y)) :=
    hρ.continuous.comp (continuous_const.prodMk continuous_id)
  have hu_sl : Continuous (fun y ↦ u (t, y)) :=
    hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hint_lhs : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, y) * R y) =
      (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) * R 0 := by
    simp_rw [hR_const]
    rw [intervalIntegral.integral_mul_const,
      periodicMass_const_of_isClassicalPeriodicEffectiveSolOn hclass ht]
  have hdt_mom_zero :
      (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun τ ↦ ρ (τ, y) * u (τ, y)) t) = 0 := by
    have hP_deriv := (hasDerivAt_intervalIntegral_spacetime (hρ.mul hu) t).hasDerivWithinAt
      (s := Icc 0 T)
    have hP_zero : HasDerivWithinAt
        (fun τ ↦ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (τ, y) * u (τ, y)) 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T)
        (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y * u₀ y)).congr
        (fun s hs ↦ hmom_const s hs) (hmom_const t ht)
    exact (hP_deriv.derivWithin hu_t).symm.trans (hP_zero.derivWithin hu_t)
  have hcd_ru2 : ContDiff ℝ 1 (fun z ↦ ρ (t, z) * u (t, z) ^ 2) :=
    (((hρ.comp (contDiff_const.prodMk contDiff_id)).mul
      ((hu.comp (contDiff_const.prodMk contDiff_id)).pow 2)).of_le (by simp))
  have hint_dx2 : IntervalIntegrable
      (fun y ↦ deriv (fun z ↦ ρ (t, z) * u (t, z) ^ 2) y) volume (-1 / 2) (1 / 2) :=
    hcd_ru2.continuous_deriv_one.intervalIntegrable _ _
  have hdx_mom2_zero :
      (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun z ↦ ρ (t, z) * u (t, z) ^ 2) y) = 0 := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun z _ ↦ (hcd_ru2.differentiable one_ne_zero) z) hint_dx2
    have hρp : ρ (t, (-1 / 2 : ℝ) + 1) = ρ (t, (-1 / 2 : ℝ)) := (hper t).1 (-1 / 2)
    have hup : u (t, (-1 / 2 : ℝ) + 1) = u (t, (-1 / 2 : ℝ)) := (hper t).2.1 (-1 / 2)
    rw [hftc, show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num, hρp, hup, sub_self]
  have hpt_id : ∀ y : ℝ,
      ρ (t, y) * (deriv (fun τ ↦ u (τ, y)) t + u (t, y) * deriv (fun z ↦ u (t, z)) y) =
        deriv (fun τ ↦ ρ (τ, y) * u (τ, y)) t +
          deriv (fun z ↦ ρ (t, z) * u (t, z) ^ 2) y := fun y ↦ by
    have hdρ_t := (hasDerivAt_spacetime_time hρ t y).differentiableAt.hasDerivAt
    have hdu_t := (hasDerivAt_spacetime_time hu t y).differentiableAt.hasDerivAt
    have hdρ_x := (hasDerivAt_spacetime_space hρ t y).differentiableAt.hasDerivAt
    have hdu_x := (hasDerivAt_spacetime_space hu t y).differentiableAt.hasDerivAt
    have hdt_ru := (hdρ_t.mul hdu_t).deriv
    have hdx_ru := (hdρ_x.mul hdu_x).deriv
    have hdx_ru2 : deriv (fun z ↦ ρ (t, z) * u (t, z) ^ 2) y =
        deriv (fun z ↦ ρ (t, z)) y * u (t, y) ^ 2 +
          ρ (t, y) * (2 * u (t, y) * deriv (fun z ↦ u (t, z)) y) := by
      have hsq : (fun z ↦ ρ (t, z) * u (t, z) ^ 2) =
          (fun z ↦ ρ (t, z)) * ((fun z ↦ u (t, z)) * (fun z ↦ u (t, z))) := by ext z; simp [sq]
      rw [hsq, (hdρ_x.mul (hdu_x.mul hdu_x)).deriv]; simp only [Pi.mul_apply]; ring
    have hmass_y := (hpde t ht y).1
    have hdx_ru' : deriv (fun z ↦ ρ (t, z) * u (t, z)) y =
        deriv (fun z ↦ ρ (t, z)) y * u (t, y) + ρ (t, y) * deriv (fun z ↦ u (t, z)) y := hdx_ru
    have hdt_ru' : deriv (fun τ ↦ ρ (τ, y) * u (τ, y)) t =
        deriv (fun τ ↦ ρ (τ, y)) t * u (t, y) + ρ (t, y) * deriv (fun τ ↦ u (τ, y)) t := hdt_ru
    rw [hdx_ru'] at hmass_y; rw [hdt_ru', hdx_ru2]; linear_combination -u (t, y) * hmass_y
  have hint_dt : IntervalIntegrable
      (fun y ↦ deriv (fun τ ↦ ρ (τ, y) * u (τ, y)) t) volume (-1 / 2) (1 / 2) := by
    have hcont : Continuous (fun y ↦ deriv (fun τ ↦ ρ (τ, y) * u (τ, y)) t) := by
      have heq : (fun y ↦ deriv (fun τ ↦ ρ (τ, y) * u (τ, y)) t) =
          fun y ↦ fderiv ℝ (fun q ↦ ρ q * u q) (t, y) (1, 0) :=
        funext fun y ↦ (hasDerivAt_spacetime_time (hρ.mul hu) t y).deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp
        ((((hρ.mul hu).fderiv_right (m := ∞) (by simp)).continuous).comp
          (continuous_const.prodMk continuous_id))
    exact hcont.intervalIntegrable _ _
  have hint_force : IntervalIntegrable
      (fun y ↦ ρ (t, y) * torusAlignForce ψ (fun z ↦ ρ (t, z)) (fun z ↦ u (t, z)) y)
      volume (-1 / 2) (1 / 2) := by
    have hρu_per : Periodic (fun z ↦ ρ (t, z) * u (t, z)) 1 := fun z ↦ by
      have h1 : ρ (t, z + 1) = ρ (t, z) := (hper t).1 z
      have h2 : u (t, z + 1) = u (t, z) := (hper t).2.1 z
      change ρ (t, z + 1) * u (t, z + 1) = ρ (t, z) * u (t, z); rw [h1, h2]
    have hf_cont : Continuous (torusAlignForce ψ (fun z ↦ ρ (t, z)) (fun z ↦ u (t, z))) := by
      rw [torusAlignForce_def]
      exact (continuous_torusConv hψ_int (hρ_sl.mul hu_sl) hρu_per).sub
        (hu_sl.mul (continuous_torusConv hψ_int hρ_sl (hper t).1))
    exact (hρ_sl.mul hf_cont).intervalIntegrable _ _
  have hrint_zero : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, y) * R y) = 0 := by
    have hdecomp : (fun y ↦ ρ (t, y) * R y) = fun y ↦
        (deriv (fun τ ↦ ρ (τ, y) * u (τ, y)) t + deriv (fun z ↦ ρ (t, z) * u (t, z) ^ 2) y) -
          ρ (t, y) * torusAlignForce ψ (fun z ↦ ρ (t, z)) (fun z ↦ u (t, z)) y := by
      ext y; dsimp only [R]; rw [mul_sub, hpt_id y]
    rw [hdecomp, intervalIntegral.integral_sub (hint_dt.add hint_dx2) hint_force,
      intervalIntegral.integral_add hint_dt hint_dx2, hdt_mom_zero, hdx_mom2_zero,
      integral_mul_torusAlignForce_eq_zero hψ_int hψ_even hρ_sl hu_sl (hper t).1 (hper t).2.1]
    ring
  have hR0_zero : R 0 = 0 :=
    (mul_eq_zero.mp (hint_lhs.symm.trans hrint_zero)).resolve_left hmass_ne
  have hRx_zero : R x = 0 := (hR_const x).trans hR0_zero
  dsimp only [R] at hRx_zero; linarith

/-- Global `[0, +∞)` converse recovery of the smooth `1`-periodic velocity formulation from a
global smooth `1`-periodic effective-flux solution under even kernel `ψ ∈ L¹(UnitAddCircle)`,
nonzero initial mass, and conserved periodic momentum on `[0, +∞)`. -/
theorem IsGlobalSmoothPeriodicEffectiveSol.isGlobalSmoothPeriodicAlignmentSol
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ G₀ : ℝ → ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u G)
    (hu₀ : ∀ x : ℝ, u (0, x) = u₀ x)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_even : ∀ z : UnitAddCircle, ψ (-z) = ψ z)
    (hmass_ne : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x) ≠ 0)
    (hmom_const : ∀ t ∈ Ici (0 : ℝ),
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ (t, x) * u (t, x)) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x * u₀ x) :
    IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u := by
  have h1 := isSmoothPeriodicAlignmentSolOn_iff.mp
    ((hsol.restrict_Icc (T := 1) zero_lt_one).isSmoothPeriodicAlignmentSolOn
      hu₀ hψ_int hψ_even hmass_ne fun s hs ↦ hmom_const s hs.1)
  refine isGlobalSmoothPeriodicAlignmentSol_iff.mpr
    ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, fun t ht x ↦ ?_⟩
  have hT := isSmoothPeriodicAlignmentSolOn_iff.mp
    ((hsol.restrict_Icc (T := max t 1)
      (lt_max_of_lt_right zero_lt_one)).isSmoothPeriodicAlignmentSolOn
      hu₀ hψ_int hψ_even hmass_ne fun s hs ↦ hmom_const s hs.1)
  exact hT.2.2.2.2.2 t ⟨ht, le_max_left t 1⟩ x

end FormulationEquivalence

end PDE.EulerAlignment
