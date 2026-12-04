module

public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Bochner-Integrable Duhamel Formula, $L^2$ Stability, and Hilbert Weak Continuity

This module develops Bochner-integrable and $L^2$-forcing theory for Duhamel's
variation-of-constants formula `StronglyContinuousSemigroup.duhamelBochner` on real Banach and
Hilbert spaces: algebraic identities and the cocycle law; joint continuity of `S.realOperator`,
measurability, integrability, continuity on `[0, T]`, and $L^1$/$L^2$ bounds; domain
equicontinuity and $C^{1/2}$ forcing regularity; extrapolation compatibility and Yosida $L^2$
approximation; and Hilbert-space adjoint resolvents and weak continuity of `duhamelBochner` in
`(x₀, f)`.

## Main declarations

* `duhamelBochner`, `duhamelBochner_def`, `duhamelBochner_zero`, `duhamelBochner_zero_forcing`,
  `duhamelBochner_eq_duhamel`, `duhamelBochner_eq_add_intervalIntegral`, `duhamelBochner_congr_ae`,
  `duhamelBochner_add`, `duhamelBochner_sub`, `duhamelBochner_smul`, `duhamelBochner_add_right`.
* `aestronglyMeasurable_realOperator_comp`, `integrableOn_realOperator_comp`,
  `continuousOn_duhamelBochner`, `norm_duhamelBochner_le`,
  `norm_duhamelBochner_le_sqrt_mul_eLpNorm`, `norm_duhamelBochner_le_sqrt_mul_norm`.
* `norm_realOperator_sub_le_of_mem_domain`, `lipschitzOnWith_realOperator_of_mem_domain`,
  `duhamelBochner_mem_domain_of_mem_domain`, `generator_duhamelBochner_of_mem_domain`,
  `norm_generator_duhamelBochner_le`, `norm_duhamelBochner_sub_le_of_mem_domain`.
* `embed_duhamelBochner`, `embed_mem_semigroup_domain`, `eLpNorm_duhamelBochner_sub_le`,
  `tendsto_eLpNorm_smul_resolvent_comp`, `tendsto_l2_duhamelBochner_yosida`,
  `tendstoUniformlyOn_duhamelBochner_yosida`.
* `adjoint_generator_resolvent_eq`, `tendsto_smul_adjoint_resolvent_atTop`,
  `tendsto_toWeakSpace_duhamelBochner`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### 1. Bochner Duhamel operator and basic identities -/

section BasicAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Duhamel's variation-of-constants formula for a strongly continuous semigroup `S`, initial
state `x₀ : X`, and forcing `f : ℝ → X`. -/
def duhamelBochner (S : StronglyContinuousSemigroup X) (x₀ : X) (f : ℝ → X) (t : ℝ) : X :=
  S.realOperator t x₀ + ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s)

/-- Function-level unfolding of `StronglyContinuousSemigroup.duhamelBochner`. -/
theorem duhamelBochner_def (S : StronglyContinuousSemigroup X) (x₀ : X) (f : ℝ → X) :
    S.duhamelBochner x₀ f =
      fun t ↦ S.realOperator t x₀ + ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s) := by
  ext t; rw [duhamelBochner]

/-- Pointwise evaluation of `StronglyContinuousSemigroup.duhamelBochner`. -/
theorem duhamelBochner_apply (S : StronglyContinuousSemigroup X) (x₀ : X) (f : ℝ → X) (t : ℝ) :
    S.duhamelBochner x₀ f t =
      S.realOperator t x₀ + ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s) := by
  rw [duhamelBochner]

@[simp]
theorem duhamelBochner_zero (S : StronglyContinuousSemigroup X) (x₀ : X) (f : ℝ → X) :
    S.duhamelBochner x₀ f 0 = x₀ := by simp [duhamelBochner_apply]

theorem duhamelBochner_of_nonpos (S : StronglyContinuousSemigroup X) (x₀ : X) (f : ℝ → X)
    {t : ℝ} (ht : t ≤ 0) : S.duhamelBochner x₀ f t = x₀ := by
  rw [duhamelBochner_apply, S.realOperator_of_nonpos_apply ht,
    Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty, add_zero]

/-- With zero forcing, `duhamelBochner` equals `S.realOperator t x₀`. -/
theorem duhamelBochner_zero_forcing (S : StronglyContinuousSemigroup X) (x₀ : X) (t : ℝ) :
    S.duhamelBochner x₀ 0 t = S.realOperator t x₀ := by simp [duhamelBochner_apply]

theorem duhamelBochner_zero_initial (S : StronglyContinuousSemigroup X) (f : ℝ → X) (t : ℝ) :
    S.duhamelBochner 0 f t = ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s) := by
  simp [duhamelBochner_apply]

/-- Agreement of `S.duhamelBochner x₀ f t` with `S.duhamel f x₀ t`. -/
theorem duhamelBochner_eq_duhamel (S : StronglyContinuousSemigroup X) (x₀ : X) (f : ℝ → X)
    (t : ℝ) : S.duhamelBochner x₀ f t = S.duhamel f x₀ t := by
  rw [duhamelBochner_apply, S.duhamel_apply]

/-- Interval-integral form of `S.duhamelBochner x₀ f t` for `0 ≤ t`. -/
theorem duhamelBochner_eq_add_intervalIntegral (S : StronglyContinuousSemigroup X) (x₀ : X)
    (f : ℝ → X) {t : ℝ} (ht : 0 ≤ t) :
    S.duhamelBochner x₀ f t =
      S.realOperator t x₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s) := by
  rw [duhamelBochner_apply, intervalIntegral.integral_of_le ht]

/-- Almost-everywhere congruence of `duhamelBochner` in the forcing term on `(0, t]`. -/
theorem duhamelBochner_congr_ae (S : StronglyContinuousSemigroup X) (x₀ : X)
    {f g : ℝ → X} {t : ℝ} (hfg : f =ᵐ[volume.restrict (Set.Ioc 0 t)] g) :
    S.duhamelBochner x₀ f t = S.duhamelBochner x₀ g t := by
  rw [duhamelBochner_apply, duhamelBochner_apply]
  congr 1; exact integral_congr_ae (hfg.mono fun s hs ↦ congrArg (S.realOperator (t - s)) hs)

theorem duhamelBochner_congr_ae_Ioo (S : StronglyContinuousSemigroup X) (x₀ : X)
    {T t : ℝ} {f g : ℝ → X} (ht : t ≤ T) (hfg : f =ᵐ[volume.restrict (Set.Ioo 0 T)] g) :
    S.duhamelBochner x₀ f t = S.duhamelBochner x₀ g t := by
  refine S.duhamelBochner_congr_ae x₀ (hfg.filter_mono (ae_mono ?_))
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl

/-- Joint scalar homogeneity of `duhamelBochner` in initial state and forcing. -/
theorem duhamelBochner_smul (S : StronglyContinuousSemigroup X) (c : ℝ) (x₀ : X) (f : ℝ → X)
    (t : ℝ) : S.duhamelBochner (c • x₀) (c • f) t = c • S.duhamelBochner x₀ f t := by
  rw [duhamelBochner_apply, duhamelBochner_apply, _root_.map_smul, smul_add]
  congr 1; simp only [Pi.smul_apply, _root_.map_smul]
  exact integral_smul c fun s ↦ S.realOperator (t - s) (f s)

theorem duhamelBochner_neg (S : StronglyContinuousSemigroup X) (x₀ : X) (f : ℝ → X) (t : ℝ) :
    S.duhamelBochner (-x₀) (-f) t = -S.duhamelBochner x₀ f t := by
  simpa only [neg_one_smul] using S.duhamelBochner_smul (-1 : ℝ) x₀ f t

end BasicAlgebra

/-! ### 2. Measurability, Bochner integrability, linearity, and cocycle -/

section BanachSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma integrableOn_Ioc_of_memLp_Ioo {f : ℝ → X} {T : ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T))) : IntegrableOn f (Set.Ioc 0 T) volume := by
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact hf.integrable one_le_two

/-- Joint continuity of `(t, x) ↦ S.realOperator t x` on `ℝ × X` on a real Banach space. -/
theorem continuous_realOperator_apply_uncurry (S : StronglyContinuousSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    S.tendsto_realOperator_apply continuous_fst.continuousAt continuous_snd.continuousAt

/-- Strong measurability of `a ↦ S.realOperator (τ a) (f a)` under `AEMeasurable τ` and
`AEStronglyMeasurable f`. -/
theorem aestronglyMeasurable_realOperator_comp (S : StronglyContinuousSemigroup X)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ : α → ℝ} {f : α → X}
    (hτ : AEMeasurable τ μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun a ↦ S.realOperator (τ a) (f a)) μ :=
  Continuous.comp_aestronglyMeasurable₂ (g := fun r x ↦ S.realOperator r x)
    S.continuous_realOperator_apply_uncurry hτ.aestronglyMeasurable hf

/-- Existence of a uniform operator-norm bound `C ≥ 1` for `S.realOperator τ` on `[0, T]`. -/
theorem exists_bound_realOperator_Icc (S : StronglyContinuousSemigroup X) (T : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  exact ⟨M * Real.exp (max ω 0 * max T 0), one_le_mul_of_one_le_of_one_le hb.one_le
    (Real.one_le_exp (mul_nonneg (le_max_right ω 0) (le_max_right T 0))),
    fun τ hτ ↦ hb.norm_le_mul_exp_max_zero_mul_of_le hτ.1 (hτ.2.trans (le_max_left T 0))⟩

/-- Bochner integrability of `s ↦ S.realOperator (t - s) (f s)` on `(0, t]` from
`IntegrableOn f (Set.Ioc 0 t) volume`. -/
theorem integrableOn_realOperator_comp_of_integrableOn (S : StronglyContinuousSemigroup X)
    {f : ℝ → X} {t : ℝ} (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Set.Ioc 0 t) volume := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.Ioc_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty
  obtain ⟨C, _, hC⟩ := S.exists_bound_realOperator_Icc t
  refine Integrable.mono' (hf.integrable.norm.const_mul C)
    (S.aestronglyMeasurable_realOperator_comp
      (measurable_const.sub measurable_id).aemeasurable hf.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ((S.realOperator (t - s)).le_opNorm
      (f s)).trans (mul_le_mul_of_nonneg_right
        (hC (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩) (norm_nonneg _)))

/-- Bochner integrability of `s ↦ S.realOperator (t - s) (f s)` on `(0, t]` when
`IntegrableOn f (Set.Ioc 0 T) volume` and `t ∈ Set.Icc 0 T`. -/
theorem integrableOn_realOperator_comp (S : StronglyContinuousSemigroup X) {T t : ℝ}
    {f : ℝ → X} (hf : IntegrableOn f (Set.Ioc 0 T) volume) (ht : t ∈ Set.Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Set.Ioc 0 t) volume :=
  S.integrableOn_realOperator_comp_of_integrableOn (hf.mono_set (Set.Ioc_subset_Ioc_right ht.2))

/-- Additivity of `duhamelBochner` for Bochner-integrable forcing terms on `(0, t]`. -/
theorem duhamelBochner_add (S : StronglyContinuousSemigroup X) (x₀ y₀ : X)
    {f g : ℝ → X} {t : ℝ} (hf : IntegrableOn f (Set.Ioc 0 t) volume)
    (hg : IntegrableOn g (Set.Ioc 0 t) volume) :
    S.duhamelBochner (x₀ + y₀) (f + g) t = S.duhamelBochner x₀ f t + S.duhamelBochner y₀ g t := by
  rw [duhamelBochner_apply, duhamelBochner_apply, duhamelBochner_apply,
    ContinuousLinearMap.map_add]
  have hint : (∫ s in Set.Ioc 0 t, S.realOperator (t - s) ((f + g) s)) =
      (∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s)) +
        ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (g s) := by
    simp only [Pi.add_apply, ContinuousLinearMap.map_add]
    exact integral_add (S.integrableOn_realOperator_comp_of_integrableOn hf)
      (S.integrableOn_realOperator_comp_of_integrableOn hg)
  rw [hint]; abel

/-- Subtractivity of `duhamelBochner` for Bochner-integrable forcing terms on `(0, t]`. -/
theorem duhamelBochner_sub (S : StronglyContinuousSemigroup X) (x₀ y₀ : X)
    {f g : ℝ → X} {t : ℝ} (hf : IntegrableOn f (Set.Ioc 0 t) volume)
    (hg : IntegrableOn g (Set.Ioc 0 t) volume) :
    S.duhamelBochner (x₀ - y₀) (f - g) t = S.duhamelBochner x₀ f t - S.duhamelBochner y₀ g t := by
  simpa only [sub_eq_add_neg, S.duhamelBochner_neg] using S.duhamelBochner_add x₀ (-y₀) hf hg.neg

/-- Cocycle evolution law for `duhamelBochner` with Bochner-integrable forcing on `(0, t + h]`. -/
theorem duhamelBochner_add_right (S : StronglyContinuousSemigroup X) (x₀ : X) {f : ℝ → X}
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hf : IntegrableOn f (Set.Ioc 0 (t + h)) volume) :
    S.duhamelBochner x₀ f (t + h) =
      S.realOperator h (S.duhamelBochner x₀ f t) +
        ∫ s in Set.Ioc 0 h, S.realOperator (h - s) (f (t + s)) := by
  have hth : 0 ≤ t + h := add_nonneg ht hh
  have h_iiv_full := (intervalIntegrable_iff_integrableOn_Ioc_of_le hth).mpr
    (S.integrableOn_realOperator_comp_of_integrableOn hf)
  have h_iiv_t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (S.integrableOn_realOperator_comp hf ⟨ht, le_add_of_nonneg_right hh⟩)
  rw [S.duhamelBochner_eq_add_intervalIntegral x₀ f hth,
    S.duhamelBochner_eq_add_intervalIntegral x₀ f ht, ContinuousLinearMap.map_add,
    ← S.realOperator_add_apply h t hh ht x₀, add_comm h t,
    ← intervalIntegral.integral_add_adjacent_intervals
      (h_iiv_full.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le hth]; exact ⟨ht, by linarith⟩)))
      (h_iiv_full.mono_set
        (uIcc_subset_uIcc_right (by rw [uIcc_of_le hth]; exact ⟨ht, by linarith⟩)))]
  have hpush : S.realOperator h (∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s)) =
      ∫ s in (0 : ℝ)..t, S.realOperator (t + h - s) (f s) := by
    rw [← (S.realOperator h).intervalIntegral_comp_comm h_iiv_t]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [← S.realOperator_add_apply h (t - s) hh (sub_nonneg.mpr (uIcc_of_le ht ▸ hs).2),
      show h + (t - s) = t + h - s by ring]
  have hshift : ∫ s in t..(t + h), S.realOperator (t + h - s) (f s) =
      ∫ s in Set.Ioc 0 h, S.realOperator (h - s) (f (t + s)) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun u ↦ S.realOperator (t + h - u) (f u)) t (a := 0) (b := h)
    rw [add_zero] at hcomp; rw [← intervalIntegral.integral_of_le hh, ← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [show t + h - (t + s) = h - s by ring]
  rw [hpush, hshift, add_assoc]

/-- For continuous forcing `f` on `[0, ∞)`, `S.duhamelBochner x₀ f` is an inhomogeneous mild
solution for `S.generator`. -/
theorem isInhomogeneousMildSolution_duhamelBochner (S : StronglyContinuousSemigroup X) (x₀ : X)
    {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0)) :
    IsInhomogeneousMildSolution S.generator f x₀ (S.duhamelBochner x₀ f) :=
  (S.isInhomogeneousMildSolution_duhamel hf x₀).congr (Set.eqOn_refl f _)
    fun t _ ↦ (S.duhamelBochner_eq_duhamel x₀ f t).symm

/-! ### 3. Continuity and a priori bounds on `[0, T]` -/

/-- Continuity of `S.duhamelBochner x₀ f` on `[0, T]` for `IntegrableOn f (Set.Ioc 0 T) volume`.
-/
theorem continuousOn_duhamelBochner (S : StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : X) {f : ℝ → X} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    ContinuousOn (S.duhamelBochner x₀ f) (Set.Icc 0 T) := by
  refine (S.continuous_realOperator_apply x₀).continuousOn.add (fun t₀ ht₀ ↦ ?_)
  let g : ℝ → X := (Set.Ioc 0 T).indicator f
  have hg_int : Integrable g volume := hf.integrable_indicator measurableSet_Ioc
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let B : ℝ := M * Real.exp (max ω 0 * (T + 2))
  let F : ℝ → ℝ → X := fun t s ↦ S.realOperator (t - s) (g s)
  have hF_meas : ∀ t, AEStronglyMeasurable (F t) (volume.restrict (uIoc (-1) (T + 1))) :=
    fun t ↦ S.aestronglyMeasurable_realOperator_comp
      (measurable_const.sub measurable_id).aemeasurable hg_int.aestronglyMeasurable.restrict
  have h_bound : ∀ᶠ t in 𝓝 t₀, ∀ᵐ s ∂volume.restrict (uIoc (-1) (T + 1)),
      ‖F t s‖ ≤ B * ‖g s‖ := by
    filter_upwards [Icc_mem_nhds (a := -1) (b := T + 1)
      (by linarith [ht₀.1]) (by linarith [ht₀.2])] with t ht
    refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_
    have hs' : s ∈ Set.Ioc (-1) (T + 1) := by rwa [uIoc_of_le (by linarith)] at hs
    have hnorm : ‖S.realOperator (t - s)‖ ≤ B := by
      rw [← S.realOperator_max_zero]
      exact hb.norm_le_mul_exp_max_zero_mul_of_le (le_max_right _ _)
        (max_le (by linarith [ht.2, hs'.1]) (by linarith [hT]))
    exact ((S.realOperator (t - s)).le_opNorm (g s)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg (g s)))
  have hdom : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, F p.1 s) (t₀, t₀) :=
    intervalIntegral.continuousAt_parametric_primitive_of_dominated (μ := volume)
      (F := F) (fun s ↦ B * ‖g s‖) (-1) (T + 1) (a₀ := 0) (b₀ := t₀) (x₀ := t₀)
      hF_meas h_bound (hg_int.norm.const_mul B).intervalIntegrable
      (ae_of_all _ fun s ↦ ((S.continuous_realOperator_apply (g s)).comp
        (continuous_id.sub continuous_const)).continuousAt)
      ⟨by linarith, by linarith⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ Real.volume_singleton
  have hcomp : ContinuousAt (fun t ↦ ∫ s in (0 : ℝ)..t, F t s) t₀ :=
    hdom.comp (f := fun t : ℝ ↦ (t, t)) (continuous_id.prodMk continuous_id).continuousAt
  refine hcomp.continuousWithinAt.congr (fun t ht ↦ ?_) ?_
  · rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [F, g]; rw [Set.indicator_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Set.Ioc 0 T)]
  · rw [intervalIntegral.integral_of_le ht₀.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [F, g]; rw [Set.indicator_of_mem (⟨hs.1, hs.2.trans ht₀.2⟩ : s ∈ Set.Ioc 0 T)]

/-- A priori $L^1$ bound for `S.duhamelBochner x₀ f t` under a uniform norm bound `C` on `[0, T]`.
-/
theorem norm_duhamelBochner_le (S : StronglyContinuousSemigroup X) {T C : ℝ}
    (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C) (x₀ : X) {f : ℝ → X}
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖S.duhamelBochner x₀ f t‖ ≤ C * ‖x₀‖ + C * ∫ s in Set.Ioc 0 t, ‖f s‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  rw [duhamelBochner_apply]
  have h1 : ‖S.realOperator t x₀‖ ≤ C * ‖x₀‖ :=
    ((S.realOperator t).le_opNorm x₀).trans (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _))
  have h2 : ‖∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s)‖ ≤
      C * ∫ s in Set.Ioc 0 t, ‖f s‖ :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (S.integrableOn_realOperator_comp hf ht).norm
        ((hf.mono_set (Set.Ioc_subset_Ioc_right ht.2)).norm.const_mul C) measurableSet_Ioc
        fun s hs ↦ ((S.realOperator (t - s)).le_opNorm (f s)).trans (mul_le_mul_of_nonneg_right
          (hC (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩) (norm_nonneg _))).trans_eq
        (integral_const_mul C _)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Growth-bound $L^1$ estimate for `S.duhamelBochner x₀ f t` at any `0 ≤ t`. -/
theorem norm_duhamelBochner_le_of_hasGrowthBound (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x₀ : X) {f : ℝ → X} {t : ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) volume) (ht : 0 ≤ t) :
    ‖S.duhamelBochner x₀ f t‖ ≤
      M * Real.exp (ω * t) * ‖x₀‖ + M * ∫ s in Set.Ioc 0 t, Real.exp (ω * (t - s)) * ‖f s‖ := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have hrhs_int : IntegrableOn (fun s ↦ M * (Real.exp (ω * (t - s)) * ‖f s‖))
      (Set.Ioc 0 t) volume := by
    refine (hf.norm.const_mul (M * Real.exp (max ω 0 * t))).mono'
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
        hf.norm.aestronglyMeasurable).const_mul M)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hM (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))]
    have hexp : Real.exp (ω * (t - s)) ≤ Real.exp (max ω 0 * t) := Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right (le_max_left ω 0) (sub_nonneg.mpr hs.2)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (le_max_right ω 0))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) hM).trans_eq
      (mul_assoc _ _ _).symm
  rw [duhamelBochner_apply]
  have h1 : ‖S.realOperator t x₀‖ ≤ M * Real.exp (ω * t) * ‖x₀‖ :=
    ((S.realOperator t).le_opNorm x₀).trans (mul_le_mul_of_nonneg_right (hb.bound t ht)
      (norm_nonneg _))
  have h2 : ‖∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s)‖ ≤
      M * ∫ s in Set.Ioc 0 t, Real.exp (ω * (t - s)) * ‖f s‖ :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (S.integrableOn_realOperator_comp_of_integrableOn hf).norm
        hrhs_int measurableSet_Ioc fun s hs ↦ ((S.realOperator (t - s)).le_opNorm (f s)).trans <|
          (mul_le_mul_of_nonneg_right (hb.bound (t - s) (sub_nonneg.mpr hs.2))
            (norm_nonneg _)).trans_eq (mul_assoc _ _ _)).trans_eq (integral_const_mul M _)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Cauchy–Schwarz helper: `∫ s in Set.Ioc a b, ‖f s‖ ≤ √(b - a) * ‖f‖_{L²(0, T)}`. -/
private lemma setIntegral_norm_Ioc_le_sqrt_mul_eLpNorm {f : ℝ → X} {T a b : ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T))) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    ∫ s in Set.Ioc a b, ‖f s‖ ≤
      Real.sqrt (b - a) * (eLpNorm f 2 (volume.restrict (Set.Ioo 0 T))).toReal := by
  have hmeas : volume.restrict (Set.Ioc a b) ≤ volume.restrict (Set.Ioo 0 T) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc ha hbT) le_rfl
  have hcs := (hf.mono_measure hmeas).integral_norm_le_mul_eLpNorm one_le_two
  have hvol : (volume.restrict (Set.Ioc a b) Set.univ ^
      (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofNat,
      show (1 - 1 / (2 : ℝ) : ℝ) = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.sqrt_eq_rpow]
  rw [hvol] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hmeas)) (Real.sqrt_nonneg _))

/-- A priori $L^2$ Cauchy–Schwarz bound for `duhamelBochner` in terms of `eLpNorm`:
`‖S.duhamelBochner x₀ f t‖ ≤ C * ‖x₀‖ + C * √T * ‖f‖_{L²(0, T; X)}`. -/
theorem norm_duhamelBochner_le_sqrt_mul_eLpNorm (S : StronglyContinuousSemigroup X) {T C : ℝ}
    (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C) (x₀ : X) {f : ℝ → X}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T))) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖S.duhamelBochner x₀ f t‖ ≤
      C * ‖x₀‖ + C * Real.sqrt T * (eLpNorm f 2 (volume.restrict (Set.Ioo 0 T))).toReal := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  have hcs := setIntegral_norm_Ioc_le_sqrt_mul_eLpNorm hf le_rfl ht.1 ht.2
  rw [sub_zero] at hcs
  have hcsT := hcs.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) ENNReal.toReal_nonneg)
  exact ((S.norm_duhamelBochner_le hC x₀ (integrableOn_Ioc_of_memLp_Ioo hf) ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hcsT hC0) _)).trans_eq (by ring)

/-- A priori $L^2$ Cauchy–Schwarz bound for `duhamelBochner` on `Lp`. -/
theorem norm_duhamelBochner_le_sqrt_mul_norm (S : StronglyContinuousSemigroup X) {T C : ℝ}
    (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C) (x₀ : X)
    (f : Lp X 2 (volume.restrict (Set.Ioo 0 T))) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖S.duhamelBochner x₀ f t‖ ≤ C * ‖x₀‖ + C * Real.sqrt T * ‖f‖ := by
  simpa only [Lp.norm_def, toReal_eLpNorm] using
    S.norm_duhamelBochner_le_sqrt_mul_eLpNorm hC x₀ (Lp.memLp f) ht

/-! ### 4. Equicontinuity and $C^{1/2}$ forcing regularity -/

/-- Lipschitz increment bound on `[0, T]` for orbits starting in `S.domain`. -/
theorem norm_realOperator_sub_le_of_mem_domain (S : StronglyContinuousSemigroup X)
    {T C s t : ℝ} {y : X} (hy : y ∈ S.domain) (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖S.realOperator t y - S.realOperator s y‖ ≤
      C * ‖S.generator ⟨y, S.generator_domain.symm ▸ hy⟩‖ * (t - s) := by
  let Ay : X := S.generator ⟨y, S.generator_domain.symm ▸ hy⟩
  have hderiv : ∀ τ ∈ Set.Ioo s t,
      HasDerivWithinAt (fun u : ℝ ↦ S.realOperator u y) (S.realOperator τ Ay) (Set.Ioi τ) τ :=
    fun τ hτ ↦ by
      have h0 : 0 ≤ τ := hs.trans hτ.1.le
      have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨y, hy⟩ h0).mono (Set.Ioi_subset_Ici h0)
      rwa [S.realOperator_generator_map ⟨y, hy⟩] at h1
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst
    ((S.realOperator_continuousOn_Ici y).mono fun _ hτ ↦ hs.trans hτ.1) hderiv
    (((S.realOperator_continuousOn_Ici Ay).mono fun _ hτ ↦
      hs.trans (Set.uIcc_of_le hst ▸ hτ).1).intervalIntegrable)]
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun τ ↦ S.realOperator τ Ay) fun τ hτ ↦ by
      rw [Set.uIoc_of_le hst] at hτ
      exact ((S.realOperator τ).le_opNorm Ay).trans
        (mul_le_mul_of_nonneg_right (hC τ ⟨hs.trans hτ.1.le, hτ.2.trans ht⟩) (norm_nonneg Ay))
  rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at hm

/-- Orbits starting in `S.domain` are Lipschitz on `[0, T]` with constant `C * ‖S.generator y‖`. -/
theorem lipschitzOnWith_realOperator_of_mem_domain (S : StronglyContinuousSemigroup X)
    {T C : ℝ} (hT : 0 ≤ T) (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C) {y : X}
    (hy : y ∈ S.domain) :
    LipschitzOnWith (Real.toNNReal (C * ‖S.generator ⟨y, S.generator_domain.symm ▸ hy⟩‖))
      (fun t ↦ S.realOperator t y) (Set.Icc 0 T) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro t ht s hs
  rw [Real.coe_toNNReal _ (mul_nonneg hC0 (norm_nonneg _)), Real.norm_eq_abs]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact S.norm_realOperator_sub_le_of_mem_domain hy hC hs.1 hst ht.2
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact S.norm_realOperator_sub_le_of_mem_domain hy hC ht.1 hts hs.2

/-- Closed-graph Bochner integration lemma under almost-everywhere graph membership. -/
private lemma closed_integral_mem_domain_ae {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {φ ψ : ι → X}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) (hmem : ∀ᵐ s ∂μ, (φ s, ψ s) ∈ A.graph) :
    ∃ hdom : (∫ s, φ s ∂μ) ∈ A.domain, A ⟨∫ s, φ s ∂μ, hdom⟩ = ∫ s, ψ s ∂μ := by
  classical
  have hcomplete : CompleteSpace A.graph := hA.isComplete.completeSpace_coe
  let φ' : ι → X := fun s ↦ if (φ s, ψ s) ∈ A.graph then φ s else 0
  let ψ' : ι → X := fun s ↦ if (φ s, ψ s) ∈ A.graph then ψ s else 0
  have hφ_ae : φ =ᵐ[μ] φ' := hmem.mono fun s hs ↦ by dsimp only [φ']; split_ifs; rfl
  have hψ_ae : ψ =ᵐ[μ] ψ' := hmem.mono fun s hs ↦ by dsimp only [ψ']; split_ifs; rfl
  let g : ι → A.graph := fun s ↦ ⟨(φ' s, ψ' s), by
    dsimp only [φ', ψ']
    split_ifs with hs
    · exact hs
    · exact A.graph.zero_mem⟩
  have hiso : Isometry (Subtype.val : A.graph → X × X) := isometry_subtype_coe
  have hg : Integrable g μ := by
    rw [← hiso.lipschitzWith.integrable_comp_iff_of_antilipschitz hiso.antilipschitzWith rfl]
    exact (hφ.congr hφ_ae).prodMk (hψ.congr hψ_ae)
  have hp : (∫ s, (φ' s, ψ' s) ∂μ) ∈ A.graph :=
    (A.graph.subtypeL.integral_comp_comm hg) ▸ (∫ s, g s ∂μ).property
  rw [integral_pair (hφ.congr hφ_ae) (hψ.congr hψ_ae),
    ← integral_congr_ae hφ_ae, ← integral_congr_ae hψ_ae] at hp
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff A).mp hp
  dsimp only at hz1 hz2
  exact ⟨hz1 ▸ z.property, hz2 ▸ congrArg A (Subtype.ext hz1.symm)⟩

private lemma duhamelBochner_integral_mem_domain_aux (S : StronglyContinuousSemigroup X) {T t : ℝ}
    {f g : ℝ → X} (hf : IntegrableOn f (Set.Ioc 0 T) volume)
    (hg : IntegrableOn g (Set.Ioc 0 T) volume)
    (hfg : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∃ hs : f s ∈ S.domain,
      S.generator ⟨f s, S.generator_domain.symm ▸ hs⟩ = g s)
    (ht : t ∈ Set.Icc 0 T) :
    ∃ hdom : (∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s)) ∈ S.generator.domain,
      S.generator ⟨∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s), hdom⟩ =
        ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (g s) := by
  have hle : volume.restrict (Set.Ioc 0 t) ≤ volume.restrict (Set.Ioo 0 T) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
  refine closed_integral_mem_domain_ae S.isClosed_generator
    (S.integrableOn_realOperator_comp hf ht) (S.integrableOn_realOperator_comp hg ht) ?_
  refine (hfg.filter_mono (ae_mono hle)).mono fun s ⟨hfs, hgs⟩ ↦ ?_
  have hmem : S.realOperator (t - s) (f s) ∈ S.generator.domain := by
    rw [S.generator_domain]; exact S.realOperator_mem_domain hfs
  rw [LinearPMap.mem_graph_iff]
  exact ⟨⟨S.realOperator (t - s) (f s), hmem⟩, rfl,
    (S.realOperator_generator_map ⟨f s, hfs⟩).trans (congrArg (S.realOperator (t - s)) hgs)⟩

/-- Domain preservation for `duhamelBochner` under a.e. domain-valued $L^1$ forcing. -/
theorem duhamelBochner_mem_domain_of_mem_domain (S : StronglyContinuousSemigroup X) {T t : ℝ}
    {x₀ : X} (hx₀ : x₀ ∈ S.domain) {f g : ℝ → X}
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) (hg : IntegrableOn g (Set.Ioc 0 T) volume)
    (hfg : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∃ hs : f s ∈ S.domain,
      S.generator ⟨f s, S.generator_domain.symm ▸ hs⟩ = g s)
    (ht : t ∈ Set.Icc 0 T) :
    S.duhamelBochner x₀ f t ∈ S.domain := by
  rw [duhamelBochner_apply]
  have h2 : (∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s)) ∈ S.domain := by
    rw [← S.generator_domain]; exact (S.duhamelBochner_integral_mem_domain_aux hf hg hfg ht).choose
  exact S.domain.add_mem (S.realOperator_mem_domain hx₀) h2

/-- Generator commutation with `duhamelBochner`:
`S.generator (S.duhamelBochner x₀ f t) = S.duhamelBochner (S.generator x₀) (A f) t`. -/
theorem generator_duhamelBochner_of_mem_domain (S : StronglyContinuousSemigroup X) {T t : ℝ}
    {x₀ : X} (hx₀ : x₀ ∈ S.domain) {f g : ℝ → X}
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) (hg : IntegrableOn g (Set.Ioc 0 T) volume)
    (hfg : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∃ hs : f s ∈ S.domain,
      S.generator ⟨f s, S.generator_domain.symm ▸ hs⟩ = g s)
    (ht : t ∈ Set.Icc 0 T) :
    S.generator ⟨S.duhamelBochner x₀ f t,
      S.generator_domain.symm ▸ S.duhamelBochner_mem_domain_of_mem_domain hx₀ hf hg hfg ht⟩ =
      S.duhamelBochner (S.generator ⟨x₀, S.generator_domain.symm ▸ hx₀⟩) g t := by
  obtain ⟨hdom_int, hmap_int⟩ := S.duhamelBochner_integral_mem_domain_aux hf hg hfg ht
  have hdom1 : S.realOperator t x₀ ∈ S.generator.domain := by
    rw [S.generator_domain]; exact S.realOperator_mem_domain hx₀
  have hsplit : (⟨S.duhamelBochner x₀ f t,
      S.generator_domain.symm ▸ S.duhamelBochner_mem_domain_of_mem_domain hx₀ hf hg hfg ht⟩ :
      S.generator.domain) =
      ⟨S.realOperator t x₀, hdom1⟩ +
        ⟨∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s), hdom_int⟩ := by
    ext; exact S.duhamelBochner_apply x₀ f t
  rw [hsplit, S.generator.map_add, S.realOperator_generator_map ⟨x₀, hx₀⟩, hmap_int,
    S.duhamelBochner_apply]

/-- A priori $L^2$ graph-norm bound for `S.duhamelBochner 0 f t`:
`‖S.generator (S.duhamelBochner 0 f t)‖ ≤ C * √T * ‖A f‖_{L²(0, T; X)}`. -/
theorem norm_generator_duhamelBochner_le (S : StronglyContinuousSemigroup X) {T C t : ℝ}
    (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C) {f g : ℝ → X}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 T)))
    (hfg : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∃ hs : f s ∈ S.domain,
      S.generator ⟨f s, S.generator_domain.symm ▸ hs⟩ = g s)
    (ht : t ∈ Set.Icc 0 T) :
    ‖S.generator ⟨S.duhamelBochner 0 f t, S.generator_domain.symm ▸
      S.duhamelBochner_mem_domain_of_mem_domain S.domain.zero_mem
        (by rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact hf.integrable one_le_two)
        (by rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact hg.integrable one_le_two)
        hfg ht⟩‖ ≤
      C * Real.sqrt T * (eLpNorm g 2 (volume.restrict (Set.Ioo 0 T))).toReal := by
  rw [S.generator_duhamelBochner_of_mem_domain S.domain.zero_mem
      (integrableOn_Ioc_of_memLp_Ioo hf) (integrableOn_Ioc_of_memLp_Ioo hg) hfg ht,
    show (⟨(0 : X), S.generator_domain.symm ▸ S.domain.zero_mem⟩ : S.generator.domain) = 0 from rfl,
    S.generator.map_zero]
  simpa only [norm_zero, mul_zero, zero_add] using
    S.norm_duhamelBochner_le_sqrt_mul_eLpNorm hC 0 hg ht

/-- $C^{1/2}$ Hölder–Lipschitz equicontinuity estimate for `duhamelBochner` with $L^2$
domain-valued forcing:
`‖u(t) - u(s)‖ ≤ C ‖f‖_{L²} √(t - s) + C^2 √T ‖A f‖_{L²} (t - s)` for `0 ≤ s ≤ t ≤ T`. -/
theorem norm_duhamelBochner_sub_le_of_mem_domain (S : StronglyContinuousSemigroup X) {T C : ℝ}
    (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C) {f g : ℝ → X}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 T)))
    (hfg : ∀ᵐ τ ∂volume.restrict (Set.Ioo 0 T), ∃ hτ : f τ ∈ S.domain,
      S.generator ⟨f τ, S.generator_domain.symm ▸ hτ⟩ = g τ)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ‖S.duhamelBochner 0 f t - S.duhamelBochner 0 f s‖ ≤
      C * (eLpNorm f 2 (volume.restrict (Set.Ioo 0 T))).toReal * Real.sqrt (t - s) +
        C ^ 2 * Real.sqrt T * (eLpNorm g 2 (volume.restrict (Set.Ioo 0 T))).toReal * (t - s) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hs0.trans (hst.trans htT)⟩)
  have hf_int := integrableOn_Ioc_of_memLp_Ioo hf
  have hg_int := integrableOn_Ioc_of_memLp_Ioo hg
  have hconv_t := S.integrableOn_realOperator_comp hf_int ⟨hs0.trans hst, htT⟩
  have hconv_s := S.integrableOn_realOperator_comp hf_int ⟨hs0, hst.trans htT⟩
  have hconv_t_s := hconv_t.mono_set (Set.Ioc_subset_Ioc_right hst)
  have hconv_st := hconv_t.mono_set (Set.Ioc_subset_Ioc_left hs0)
  have hsplit : S.duhamelBochner 0 f t - S.duhamelBochner 0 f s =
      (∫ τ in Set.Ioc s t, S.realOperator (t - τ) (f τ)) +
        ∫ τ in Set.Ioc 0 s, (S.realOperator (t - τ) (f τ) - S.realOperator (s - τ) (f τ)) := by
    have h_union : ∫ τ in Set.Ioc 0 t, S.realOperator (t - τ) (f τ) =
        (∫ τ in Set.Ioc 0 s, S.realOperator (t - τ) (f τ)) +
          ∫ τ in Set.Ioc s t, S.realOperator (t - τ) (f τ) := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hconv_t_s
        hconv_st, Set.Ioc_union_Ioc_eq_Ioc hs0 hst]
    rw [duhamelBochner_zero_initial, duhamelBochner_zero_initial, h_union,
      integral_sub hconv_t_s hconv_s]; abel
  have hterm1 : ‖∫ τ in Set.Ioc s t, S.realOperator (t - τ) (f τ)‖ ≤
      C * (eLpNorm f 2 (volume.restrict (Set.Ioo 0 T))).toReal * Real.sqrt (t - s) := by
    refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on hconv_st.norm
      ((hf_int.mono_set (Set.Ioc_subset_Ioc hs0 htT)).norm.const_mul C) measurableSet_Ioc
      fun τ hτ ↦ ((S.realOperator (t - τ)).le_opNorm (f τ)).trans (mul_le_mul_of_nonneg_right
        (hC (t - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, hs0, htT]⟩)
        (norm_nonneg _))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (setIntegral_norm_Ioc_le_sqrt_mul_eLpNorm hf hs0 hst htT) hC0).trans_eq (by ring)
  have hterm2_sharp :
      ‖∫ τ in Set.Ioc 0 s, (S.realOperator (t - τ) (f τ) - S.realOperator (s - τ) (f τ))‖ ≤
        C * Real.sqrt T * (eLpNorm g 2 (volume.restrict (Set.Ioo 0 T))).toReal * (t - s) := by
    have hle_m : volume.restrict (Set.Ioc 0 s) ≤ volume.restrict (Set.Ioo 0 T) := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right (hst.trans htT)) le_rfl
    have hmaj : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 s),
        ‖S.realOperator (t - τ) (f τ) - S.realOperator (s - τ) (f τ)‖ ≤
          C * (t - s) * ‖g τ‖ := by
      refine ((ae_restrict_mem measurableSet_Ioc).and (hfg.filter_mono (ae_mono hle_m))).mono
        fun τ ⟨hτ, hτ_dom, hτ_gen⟩ ↦ ?_
      have hlip := S.norm_realOperator_sub_le_of_mem_domain hτ_dom hC (sub_nonneg.mpr hτ.2)
        (sub_le_sub_right hst τ) (by linarith [hτ.1, htT])
      rw [show t - τ - (s - τ) = t - s by ring, hτ_gen] at hlip
      exact hlip.trans_eq (by ring)
    have hcs_g := setIntegral_norm_Ioc_le_sqrt_mul_eLpNorm hg le_rfl hs0 (hst.trans htT)
    rw [sub_zero] at hcs_g
    refine (norm_integral_le_of_norm_le
      ((hg_int.mono_set (Set.Ioc_subset_Ioc_right (hst.trans htT))).norm.const_mul _) hmaj).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hcs_g.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hst.trans htT)) ENNReal.toReal_nonneg))
      (mul_nonneg hC0 (sub_nonneg.mpr hst))).trans_eq (by ring)
  rw [hsplit]
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · rw [Subsingleton.elim (_ + _) 0, norm_zero]; positivity
  · have h1leC : 1 ≤ C := by
      have hid := hC 0 ⟨le_rfl, hs0.trans (hst.trans htT)⟩
      rwa [S.realOperator_zero, ContinuousLinearMap.norm_id] at hid
    have hCsq : C ≤ C ^ 2 := by nlinarith
    exact (norm_add_le _ _).trans (add_le_add hterm1 (hterm2_sharp.trans (by gcongr)))

/-! ### 5. Extrapolation compatibility and Yosida $L^2$ approximation -/

/-- Compatibility of `duhamelBochner` with `ExtrapolationSpace.embed S`. -/
theorem embed_duhamelBochner (S : StronglyContinuousSemigroup X) (x₀ : X) {f : ℝ → X} {t : ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    ExtrapolationSpace.embed S (S.duhamelBochner x₀ f t) =
      (ExtrapolationSpace.semigroup S).duhamelBochner (ExtrapolationSpace.embed S x₀)
        (fun s ↦ ExtrapolationSpace.embed S (f s)) t := by
  have hconv := S.integrableOn_realOperator_comp_of_integrableOn hf
  rw [duhamelBochner_apply, duhamelBochner_apply, ContinuousLinearMap.map_add,
    ← (ExtrapolationSpace.embed S).integral_comp_comm hconv]
  congr 1
  · rw [S.realOperator_def, (ExtrapolationSpace.semigroup S).realOperator_def,
      ExtrapolationSpace.semigroup_apply_embed]
  · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [S.realOperator_def, (ExtrapolationSpace.semigroup S).realOperator_def,
      ExtrapolationSpace.semigroup_apply_embed]

private lemma tendsto_semigroup_embed_diff (S : StronglyContinuousSemigroup X) (x : X) :
    let y : X := S.generator.resolvent S.extrapolationShift x
    let hy_gen : y ∈ S.generator.domain :=
      LinearPMap.resolvent_mem_domain S.extrapolationShift_mem_resolventSet x
    Tendsto (fun t : ℝ ↦ (1 / t) •
        ((ExtrapolationSpace.semigroup S).realOperator t (ExtrapolationSpace.embed S x) -
          ExtrapolationSpace.embed S x)) (𝓝[>] 0)
      (𝓝 ((ExtrapolationSpace.canonicalResolventLi S).symm (S.generator ⟨y, hy_gen⟩))) := by
  intro y hy_gen
  have hy : y ∈ S.domain := by rwa [S.generator_domain] at hy_gen
  have h := (ExtrapolationSpace.canonicalResolventLi S).symm.continuous.continuousAt.tendsto.comp
    (S.generator_tendsto ⟨y, hy⟩)
  have h_emb : ExtrapolationSpace.embed S x =
      (ExtrapolationSpace.canonicalResolventLi S).symm y := by
    dsimp only [y]
    rw [← ExtrapolationSpace.canonicalResolventLi_embed S x,
      LinearIsometryEquiv.symm_apply_apply]
  refine h.congr fun t ↦ ?_
  change (ExtrapolationSpace.canonicalResolventLi S).symm ((1 / t) • (S.realOperator t y - y)) = _
  rw [_root_.map_smul, _root_.map_sub, (ExtrapolationSpace.semigroup S).realOperator_def,
    S.realOperator_def, ExtrapolationSpace.semigroup_apply, h_emb,
    LinearIsometryEquiv.apply_symm_apply]

/-- Every vector of `X` embeds into `(ExtrapolationSpace.semigroup S).domain`. -/
theorem embed_mem_semigroup_domain (S : StronglyContinuousSemigroup X) (x : X) :
    ExtrapolationSpace.embed S x ∈ (ExtrapolationSpace.semigroup S).domain :=
  (mem_domain_iff_tendsto _ _).mpr ⟨_, S.tendsto_semigroup_embed_diff x⟩

/-- Norm estimate for the extrapolated generator acting on `ExtrapolationSpace.embed S x`. -/
theorem norm_generator_semigroup_embed_le (S : StronglyContinuousSemigroup X) (x : X) :
    ‖(ExtrapolationSpace.semigroup S).generator ⟨ExtrapolationSpace.embed S x,
      (ExtrapolationSpace.semigroup S).generator_domain.symm ▸
        S.embed_mem_semigroup_domain x⟩‖ ≤
      (|S.extrapolationShift| * ‖S.generator.resolvent S.extrapolationShift‖ + 1) * ‖x‖ := by
  let y : X := S.generator.resolvent S.extrapolationShift x
  have heq := (ExtrapolationSpace.semigroup S).generator_eq_of_tendsto
    (S.embed_mem_semigroup_domain x) (S.tendsto_semigroup_embed_diff x)
  rw [heq, LinearIsometryEquiv.norm_map,
    LinearPMap.apply_resolvent S.extrapolationShift_mem_resolventSet x]
  calc ‖S.extrapolationShift • y - x‖
      ≤ ‖S.extrapolationShift • y‖ + ‖x‖ := norm_sub_le _ _
    _ ≤ |S.extrapolationShift| * (‖S.generator.resolvent S.extrapolationShift‖ * ‖x‖) + ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs]; gcongr
        exact (S.generator.resolvent S.extrapolationShift).le_opNorm x
    _ = (|S.extrapolationShift| * ‖S.generator.resolvent S.extrapolationShift‖ + 1) * ‖x‖ := by
        ring

private lemma memLp_two_Ioo_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {u : ℝ → E} (hu : ContinuousOn u (Set.Icc 0 T)) :
    MemLp u 2 (volume.restrict (Set.Ioo 0 T)) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Set.Ioo_eq_empty (not_lt.mpr hT), Measure.restrict_empty]; exact memLp_measure_zero
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioo 0 T)) := by
    rw [restrict_Ioo_eq_restrict_Icc]; exact hu.aestronglyMeasurable measurableSet_Icc
  refine MemLp.of_bound hmeas B ?_
  rw [restrict_Ioo_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hB t ht

/-- $L^2(0, T; X)$ stability estimate for `duhamelBochner` (in `ENNReal` seminorm):
`‖u₁ - u₂‖_{L²(0, T; X)} ≤ (C * T / √2) * ‖f₁ - f₂‖_{L²(0, T; X)}`. -/
theorem eLpNorm_duhamelBochner_sub_le (S : StronglyContinuousSemigroup X) {T C : ℝ} (hT : 0 ≤ T)
    (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C) (x₀ : X) {f g : ℝ → X}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 T))) :
    eLpNorm (fun t ↦ S.duhamelBochner x₀ f t - S.duhamelBochner x₀ g t) 2
        (volume.restrict (Set.Ioo 0 T)) ≤
      ENNReal.ofReal (C * T / Real.sqrt 2) * eLpNorm (f - g) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
  have hf_int := integrableOn_Ioc_of_memLp_Ioo hf
  have hg_int := integrableOn_Ioc_of_memLp_Ioo hg
  let μ := volume.restrict (Set.Ioo 0 T)
  let w : ℝ → X := fun t ↦ S.duhamelBochner x₀ f t - S.duhamelBochner x₀ g t
  have hw_mem : MemLp w 2 μ := memLp_two_Ioo_of_continuousOn
    ((S.continuousOn_duhamelBochner hT x₀ hf_int).sub (S.continuousOn_duhamelBochner hT x₀ hg_int))
  let L : ℝ := (eLpNorm (f - g) 2 μ).toReal
  have hpt : ∀ t ∈ Set.Ioc 0 T, ‖w t‖ ^ 2 ≤ (C ^ 2 * L ^ 2) * t := fun t ht ↦ by
    have hdiff : w t = S.duhamelBochner 0 (f - g) t := by
      have h := S.duhamelBochner_sub x₀ x₀ (hf_int.mono_set (Set.Ioc_subset_Ioc_right ht.2))
        (hg_int.mono_set (Set.Ioc_subset_Ioc_right ht.2))
      rw [sub_self] at h; exact h.symm
    have hcs := setIntegral_norm_Ioc_le_sqrt_mul_eLpNorm (hf.sub hg) le_rfl ht.1.le ht.2
    rw [sub_zero] at hcs
    have hnorm : ‖w t‖ ≤ C * Real.sqrt t * L := by
      rw [hdiff]
      have hle := S.norm_duhamelBochner_le hC 0 (hf_int.sub hg_int) ⟨ht.1.le, ht.2⟩
      rw [norm_zero, mul_zero, zero_add] at hle
      exact (hle.trans (mul_le_mul_of_nonneg_left hcs hC0)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt ht.1.le]; ring)
  have hw_sq_int : Integrable (fun t ↦ ‖w t‖ ^ 2) (volume.restrict (Set.Ioc 0 T)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact hw_mem.integrable_norm_pow two_ne_zero
  have hrhs_int : Integrable (fun t : ℝ ↦ (C ^ 2 * L ^ 2) * t) (volume.restrict (Set.Ioc 0 T)) :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_sq : (eLpNorm w 2 μ).toReal ^ 2 ≤ (C * T / Real.sqrt 2 * L) ^ 2 := by
    have h_eLp : (eLpNorm w 2 μ).toReal ^ 2 = ∫ t in Set.Ioc 0 T, ‖w t‖ ^ 2 := by
      rw [← Lp.norm_toLp w hw_mem, hw_mem.norm_toLp_sq]
      dsimp only [μ]; rw [restrict_Ioo_eq_restrict_Ioc]
    have h_rhs : ∫ t in Set.Ioc 0 T, (C ^ 2 * L ^ 2) * t = (C * T / Real.sqrt 2 * L) ^ 2 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hT, integral_id,
        zero_pow two_ne_zero, sub_zero, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    exact h_eLp.symm ▸ (setIntegral_mono_on hw_sq_int hrhs_int measurableSet_Ioc hpt).trans_eq h_rhs
  rw [← ENNReal.ofReal_toReal hw_mem.eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (hf.sub hg).eLpNorm_ne_top, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq hint_sq (by positivity))

/-- Real-valued $L^2(0, T; X)$ stability estimate for `duhamelBochner`:
`‖u₁ - u₂‖_{L²(0, T; X)} ≤ (C * T / √2) * ‖f₁ - f₂‖_{L²(0, T; X)}`. -/
theorem eLpNorm_toReal_duhamelBochner_sub_le (S : StronglyContinuousSemigroup X) {T C : ℝ}
    (hT : 0 ≤ T) (hC : ∀ τ ∈ Set.Icc 0 T, ‖S.realOperator τ‖ ≤ C) (x₀ : X) {f g : ℝ → X}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 T))) :
    (eLpNorm (fun t ↦ S.duhamelBochner x₀ f t - S.duhamelBochner x₀ g t) 2
        (volume.restrict (Set.Ioo 0 T))).toReal ≤
      C * T / Real.sqrt 2 * (eLpNorm (f - g) 2 (volume.restrict (Set.Ioo 0 T))).toReal := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf.sub hg).eLpNorm_ne_top)
    (S.eLpNorm_duhamelBochner_sub_le hT hC x₀ hf hg)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

/-- Strong Yosida convergence `μ • S.generator.resolvent μ x → x` as `μ → +∞`. -/
theorem tendsto_smul_generator_resolvent_atTop (S : StronglyContinuousSemigroup X) (x : X) :
    Tendsto (fun μ : ℝ ↦ μ • S.generator.resolvent μ x) atTop (𝓝 x) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  refine (S.tendsto_smul_resolventFun_apply hb x).congr' ?_
  filter_upwards [eventually_gt_atTop ω] with μ hμ
  rw [S.resolventFun_of_lt hb hμ, S.generator_resolvent_eq hb hμ]

/-- Dominated convergence in `L^q` for the Yosida regularization `μ • S.generator.resolvent μ ∘ f`
as `μ → +∞` (for any finite exponent `q ≠ ∞` and any measure `m`). -/
theorem tendsto_eLpNorm_smul_resolvent_comp (S : StronglyContinuousSemigroup X)
    {α : Type*} [MeasurableSpace α] {m : Measure α} {q : ℝ≥0∞} (hq : q ≠ ∞) {f : α → X}
    (hf : MemLp f q m) :
    Tendsto (fun μ : ℝ ↦ eLpNorm (fun s ↦ μ • S.generator.resolvent μ (f s) - f s) q m)
      atTop (𝓝 0) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  let ω' : ℝ := max ω 0
  let C : ℝ≥0 := ⟨2 * M + 1, by positivity⟩
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := C) hq
    (Eventually.of_forall fun μ ↦
      (μ • S.generator.resolvent μ).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    hf ?_ (ae_of_all _ fun s ↦ S.tendsto_smul_generator_resolvent_atTop (f s))
  filter_upwards [eventually_ge_atTop (2 * ω' + 1)] with μ hμ
  have hμ0 : 0 < μ := by have : 0 ≤ ω' := le_max_right ω 0; linarith
  have hμω : ω < μ := by
    have h1 : ω ≤ ω' := le_max_left ω 0; have h2 : 0 ≤ ω' := le_max_right ω 0; linarith
  have hres_le : ‖μ • S.generator.resolvent μ‖ ≤ 2 * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ0]
    have hbound := S.norm_generator_resolvent_le hb hμω
    have hdiff_pos : 0 < μ - ω := sub_pos.mpr hμω
    have hhalf : μ ≤ 2 * (μ - ω) := by have h1 : ω ≤ ω' := le_max_left ω 0; linarith
    calc μ * ‖S.generator.resolvent μ‖ ≤ μ * (M / (μ - ω)) := by gcongr
      _ ≤ 2 * M := by rw [mul_div_assoc', div_le_iff₀ hdiff_pos]; nlinarith
  refine ae_of_all _ fun s ↦ ?_
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
  calc ‖μ • S.generator.resolvent μ (f s) - f s‖
      ≤ ‖μ • S.generator.resolvent μ (f s)‖ + ‖f s‖ := norm_sub_le _ _
    _ ≤ (2 * M) * ‖f s‖ + ‖f s‖ := by
        gcongr; exact ((μ • S.generator.resolvent μ).le_opNorm (f s)).trans
          (mul_le_mul_of_nonneg_right hres_le (norm_nonneg _))
    _ = (C : ℝ) * ‖f s‖ := by
        change (2 * M) * ‖f s‖ + ‖f s‖ = ((2 * M + 1 : ℝ) * ‖f s‖); ring

/-- Convergence in `L²(0, T; X)` of Yosida-regularized Duhamel trajectories as `μ → +∞`. -/
theorem tendsto_l2_duhamelBochner_yosida (S : StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : X) {f : ℝ → X} (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T))) :
    Tendsto (fun μ : ℝ ↦ eLpNorm (fun t ↦
        S.duhamelBochner x₀ (fun s ↦ μ • S.generator.resolvent μ (f s)) t -
          S.duhamelBochner x₀ f t) 2 (volume.restrict (Set.Ioo 0 T)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := S.exists_bound_realOperator_Icc T
  have hmem : ∀ μ : ℝ, MemLp (fun s ↦ μ • S.generator.resolvent μ (f s)) 2
      (volume.restrict (Set.Ioo 0 T)) := fun μ ↦ (μ • S.generator.resolvent μ).comp_memLp' hf
  have htend : Tendsto (fun μ : ℝ ↦ ENNReal.ofReal (C * T / Real.sqrt 2) *
      eLpNorm (fun s ↦ μ • S.generator.resolvent μ (f s) - f s) 2
        (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (S.tendsto_eLpNorm_smul_resolvent_comp (by norm_num) hf) (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ bot_le) (fun μ ↦ S.eLpNorm_duhamelBochner_sub_le hT hC x₀ (hmem μ) hf)

/-- Uniform convergence on `[0, T]` of the Yosida-regularized Duhamel trajectories
`S.duhamelBochner x₀ (fun s ↦ μ • S.generator.resolvent μ (f s))` to `S.duhamelBochner x₀ f`
as `μ → +∞`. -/
theorem tendstoUniformlyOn_duhamelBochner_yosida (S : StronglyContinuousSemigroup X) {T : ℝ}
    (x₀ : X) {f : ℝ → X} (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T))) :
    TendstoUniformlyOn
      (fun μ t ↦ S.duhamelBochner x₀ (fun s ↦ μ • S.generator.resolvent μ (f s)) t)
      (fun t ↦ S.duhamelBochner x₀ f t) atTop (Set.Icc 0 T) := by
  obtain ⟨C, hC1, hC⟩ := S.exists_bound_realOperator_Icc T
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hmem : ∀ μ : ℝ, MemLp (fun s ↦ μ • S.generator.resolvent μ (f s)) 2
      (volume.restrict (Set.Ioo 0 T)) := fun μ ↦ (μ • S.generator.resolvent μ).comp_memLp' hf
  have hbound : ∀ (μ : ℝ) (t : ℝ), t ∈ Set.Icc 0 T →
      dist (S.duhamelBochner x₀ f t)
        (S.duhamelBochner x₀ (fun s ↦ μ • S.generator.resolvent μ (f s)) t) ≤
        C * Real.sqrt T * (eLpNorm (fun s ↦ μ • S.generator.resolvent μ (f s) - f s) 2
            (volume.restrict (Set.Ioo 0 T))).toReal := fun μ t ht ↦ by
    rw [dist_comm, dist_eq_norm]
    have hdiff : S.duhamelBochner x₀ (fun s ↦ μ • S.generator.resolvent μ (f s)) t -
        S.duhamelBochner x₀ f t =
        S.duhamelBochner 0 ((fun s ↦ μ • S.generator.resolvent μ (f s)) - f) t := by
      have h := S.duhamelBochner_sub x₀ x₀
        ((integrableOn_Ioc_of_memLp_Ioo (hmem μ)).mono_set (Set.Ioc_subset_Ioc_right ht.2))
        ((integrableOn_Ioc_of_memLp_Ioo hf).mono_set (Set.Ioc_subset_Ioc_right ht.2))
      rw [sub_self] at h; exact h.symm
    rw [hdiff]
    have hle := S.norm_duhamelBochner_le_sqrt_mul_eLpNorm hC 0 ((hmem μ).sub hf) ht
    rwa [norm_zero, mul_zero, zero_add] at hle
  have htend_toReal : Tendsto (fun μ : ℝ ↦ C * Real.sqrt T *
      (eLpNorm (fun s ↦ μ • S.generator.resolvent μ (f s) - f s) 2
        (volume.restrict (Set.Ioo 0 T))).toReal) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (S.tendsto_eLpNorm_smul_resolvent_comp (by norm_num) hf)
    simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
      h0.const_mul (C * Real.sqrt T)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp htend_toReal) ε hε] with μ hμ t ht
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg T)) ENNReal.toReal_nonneg)] at hμ
  exact (hbound μ t ht).trans_lt hμ

end BanachSpace

/-! ### 6. Hilbert-space adjoint resolvents and weak continuity of Duhamel -/

section HilbertSpace

open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- On a real Hilbert space,
`(S.generator.resolvent μ).adjoint = S.hilbertAdjoint.generator.resolvent μ` for `μ > ω`. -/
theorem adjoint_generator_resolvent_eq (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ) :
    ContinuousLinearMap.adjoint (S.generator.resolvent μ) =
      S.hilbertAdjoint.generator.resolvent μ := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  have hint_y := (S.integrableOn_resolvent_integrand hb μ hμ y).integrable
  have hint_x :=
    (S.hilbertAdjoint.integrableOn_resolvent_integrand hb.hilbertAdjoint μ hμ x).integrable
  rw [ContinuousLinearMap.adjoint_inner_left, S.generator_resolvent_eq hb hμ, S.resolvent_apply,
    S.hilbertAdjoint.generator_resolvent_eq hb.hilbertAdjoint hμ, S.hilbertAdjoint.resolvent_apply,
    ← integral_inner hint_y x]
  conv_rhs => rw [real_inner_comm, ← integral_inner hint_x y]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [inner_smul_right, inner_smul_right, S.hilbertAdjoint_realOperator,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Strong Yosida convergence of the adjoint resolvents on a real Hilbert space:
`μ • (S.generator.resolvent μ).adjoint y → y` as `μ → +∞`. -/
theorem tendsto_smul_adjoint_resolvent_atTop (S : StronglyContinuousSemigroup X) (y : X) :
    Tendsto (fun μ : ℝ ↦ μ • ContinuousLinearMap.adjoint (S.generator.resolvent μ) y)
      atTop (𝓝 y) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  refine (S.hilbertAdjoint.tendsto_smul_generator_resolvent_atTop y).congr' ?_
  filter_upwards [eventually_gt_atTop ω] with μ hμ
  rw [S.adjoint_generator_resolvent_eq hb hμ]

/-- Weak continuity of `S.duhamelBochner` in `(x₀, f)` on a real Hilbert space. -/
theorem tendsto_toWeakSpace_duhamelBochner (S : StronglyContinuousSemigroup X) {ι : Type*}
    {l : Filter ι} {T t : ℝ} (ht : t ∈ Set.Icc 0 T) {xₙ : ι → X} {x : X}
    (hx : Tendsto (fun i ↦ toWeakSpace ℝ X (xₙ i)) l (𝓝 (toWeakSpace ℝ X x)))
    {fₙ : ι → Lp X 2 (volume.restrict (Set.Ioo 0 T))}
    {f : Lp X 2 (volume.restrict (Set.Ioo 0 T))}
    (hf : Tendsto (fun i ↦ toWeakSpace ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T))) (fₙ i)) l
      (𝓝 (toWeakSpace ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T))) f))) :
    Tendsto (fun i ↦ toWeakSpace ℝ X (S.duhamelBochner (xₙ i) (fₙ i) t)) l
      (𝓝 (toWeakSpace ℝ X (S.duhamelBochner x f t))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  let y : X := (InnerProductSpace.toDual ℝ X).symm φ
  have hφ_eq : ∀ z : X, φ z = ⟪y, z⟫ := fun z ↦ by
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm]
  let g : ℝ → X := (Set.Ioc 0 t).indicator fun s ↦ S.hilbertAdjoint.realOperator (t - s) y
  have hg_cont : Continuous fun s : ℝ ↦ S.hilbertAdjoint.realOperator (t - s) y :=
    (S.hilbertAdjoint.continuous_realOperator_apply y).comp (continuous_const.sub continuous_id)
  have hg_mem : MemLp g 2 (volume.restrict (Set.Ioo 0 T)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      (s := Set.Icc 0 t)
    refine MemLp.of_bound (hg_cont.aestronglyMeasurable.indicator measurableSet_Ioc)
      (max B 0) (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioc 0 t
    · simpa [g, hs] using (hB s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ 0)
    · simp [g, hs]
  let G : Lp X 2 (volume.restrict (Set.Ioo 0 T)) := hg_mem.toLp g
  have h_eval_hom :
      Tendsto (fun i ↦ ⟪y, S.realOperator t (xₙ i)⟫) l (𝓝 ⟪y, S.realOperator t x⟫) := by
    have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx)
      (φ.comp (S.realOperator t))
    simpa only [ContinuousLinearMap.comp_apply, hφ_eq] using h1
  have h_pair : ∀ u : Lp X 2 (volume.restrict (Set.Ioo 0 T)),
      ⟪y, ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (u s)⟫ = ⟪G, u⟫ := fun u ↦ by
    have hconv := S.integrableOn_realOperator_comp (integrableOn_Ioc_of_memLp_Ioo (Lp.memLp u)) ht
    rw [← integral_inner hconv y, integral_Ioc_eq_integral_Ioo, L2.inner_def]
    have hne : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), s ≠ t :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr Real.volume_singleton)
    have h_ae : (fun s ↦ ⟪G s, u s⟫) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        (Set.Ioo 0 t).indicator (fun s ↦ ⟪y, S.realOperator (t - s) (u s)⟫) := by
      filter_upwards [hg_mem.coeFn_toLp, hne] with s hsG hst_ne
      rw [hsG]
      by_cases hst : s ∈ Set.Ioo 0 t
      · dsimp only [g]
        rw [Set.indicator_of_mem (⟨hst.1, hst.2.le⟩ : s ∈ Set.Ioc 0 t),
          Set.indicator_of_mem hst, S.hilbertAdjoint_realOperator,
          ContinuousLinearMap.adjoint_inner_left]
      · have hnot : s ∉ Set.Ioc 0 t := fun h ↦ hst ⟨h.1, lt_of_le_of_ne h.2 hst_ne⟩
        simp [g, hnot, hst]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right ht.2)]
  have h_eval_forc :
      Tendsto (fun i ↦ ⟪y, ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (fₙ i s)⟫) l
        (𝓝 ⟪y, ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s)⟫) := by
    simp_rw [h_pair]
    simpa only [innerSL_apply_apply] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hf) (innerSL ℝ G)
  have h_eq : ∀ (x' : X) (u : Lp X 2 (volume.restrict (Set.Ioo 0 T))),
      φ (S.duhamelBochner x' u t) =
        ⟪y, S.realOperator t x'⟫ + ⟪y, ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (u s)⟫ :=
    fun x' u ↦ by rw [duhamelBochner_apply, hφ_eq, inner_add_right]
  simp_rw [h_eq]; exact h_eval_hom.add h_eval_forc

/-- Weak continuity of `S.duhamelBochner` in `(x₀, f)` on a real Hilbert space for unbundled
`MemLp` forcing terms. -/
theorem tendsto_toWeakSpace_duhamelBochner_of_memLp (S : StronglyContinuousSemigroup X)
    {ι : Type*} {l : Filter ι} {T t : ℝ} (ht : t ∈ Set.Icc 0 T) {xₙ : ι → X} {x : X}
    (hx : Tendsto (fun i ↦ toWeakSpace ℝ X (xₙ i)) l (𝓝 (toWeakSpace ℝ X x)))
    {fₙ : ι → ℝ → X} {f : ℝ → X}
    (hfₙ : ∀ i, MemLp (fₙ i) 2 (volume.restrict (Set.Ioo 0 T)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T)))
    (hfw : Tendsto (fun i ↦ toWeakSpace ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T)))
      ((hfₙ i).toLp (fₙ i))) l
      (𝓝 (toWeakSpace ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T))) (hf.toLp f)))) :
    Tendsto (fun i ↦ toWeakSpace ℝ X (S.duhamelBochner (xₙ i) (fₙ i) t)) l
      (𝓝 (toWeakSpace ℝ X (S.duhamelBochner x f t))) := by
  have h0 := S.tendsto_toWeakSpace_duhamelBochner ht hx hfw
  rw [S.duhamelBochner_congr_ae_Ioo (x₀ := x) ht.2 hf.coeFn_toLp] at h0
  exact h0.congr' (Eventually.of_forall fun i ↦ by
    rw [S.duhamelBochner_congr_ae_Ioo (x₀ := xₙ i) ht.2 (hfₙ i).coeFn_toLp])

end HilbertSpace

end StronglyContinuousSemigroup

/-! ### 7. Nontrivial witness for discontinuous $L^2$ forcing -/

section Witnesses

/-- Non-vacuous witness on `ℝ` for discontinuous $L^2$ forcing `f = Set.indicator (Set.Ioc 0 1) 1`:
`f` is discontinuous at `t = 1`, yet `S.duhamelBochner x₀ f` is continuous on `[0, 2]` and equals
`x₀ + min t 1`. -/
theorem exists_duhamelBochner_discontinuous_step_real (x₀ : ℝ) :
    let S := StronglyContinuousSemigroup.id ℝ
    let f : ℝ → ℝ := Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℝ))
    ¬ ContinuousOn f (Set.Ici 0) ∧
      IntegrableOn f (Set.Ioc 0 2) volume ∧
      ContinuousOn (S.duhamelBochner x₀ f) (Set.Icc 0 2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 2, S.duhamelBochner x₀ f t = x₀ + min t 1 := by
  intro S f
  have hnot : ¬ ContinuousOn f (Set.Ici 0) := by
    intro hc
    have htend : Tendsto f (𝓝[>] 1) (𝓝 (f 1)) :=
      (hc 1 (by norm_num)).mono_left (nhdsWithin_mono 1 (Set.Ioi_subset_Ici (by norm_num)))
    have h0 : Tendsto f (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_mem_nhdsWithin).mono fun x hx ↦ by
        simp [f, Set.mem_Ioc, (Set.mem_Ioi.mp hx).not_ge])
    have h1 : f 1 = 1 := by simp [f]
    linarith [tendsto_nhds_unique htend h0]
  have hint : IntegrableOn f (Set.Ioc 0 2) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
  have hid : ∀ r : ℝ, S.realOperator r = ContinuousLinearMap.id ℝ ℝ := fun r ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
  have heval : ∀ t ∈ Set.Icc (0 : ℝ) 2, S.duhamelBochner x₀ f t = x₀ + min t 1 := fun t ht ↦ by
    rw [StronglyContinuousSemigroup.duhamelBochner_apply]
    simp_rw [hid, ContinuousLinearMap.id_apply]
    congr 1
    rw [← integral_indicator measurableSet_Ioc, Set.indicator_indicator]
    have hinter : Set.Ioc 0 t ∩ Set.Ioc 0 1 = Set.Ioc 0 (min t 1) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]; tauto
    rw [hinter, integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc_of_le (le_min ht.1 zero_le_one), sub_zero, smul_eq_mul, mul_one]
  exact ⟨hnot, hint, S.continuousOn_duhamelBochner (by norm_num) x₀ hint, heval⟩

end Witnesses

end TauCeti.Semigroups

end
