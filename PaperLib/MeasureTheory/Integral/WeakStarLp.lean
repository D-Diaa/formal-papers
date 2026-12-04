module

public import PaperLib.MeasureTheory.Integral.GelfandIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak-$*$ Almost-Everywhere Equivalence and Gelfand $L^q_{w*}$ Spaces

Develops weak-$*$ almost-everywhere equivalence `MeasureTheory.WeakStarAEEq`, the
`StrongDual`-valued set Gelfand integral `MeasureTheory.gelfandIntegralOn`, scalar $L^q$
majorants `MeasureTheory.IsWeakStarLqMajorant`, the Gelfand $L^q_{w*}(a, b; X^*)$ seminorms
`MeasureTheory.gelfandLqENorm` / `MeasureTheory.gelfandLqNorm`, membership
`MeasureTheory.MemWeakStarLpOn`, and the isometric embedding of Bochner $L^q(a, b; X^*)$ into
Gelfand $L^q_{w*}(a, b; X^*)$.

## Main declarations

- `MeasureTheory.WeakStarAEEq`, `MeasureTheory.weakStarAEEq_equivalence`,
  `MeasureTheory.WeakStarAEEq.ae_eq_of_separableSpace`,
  `MeasureTheory.WeakStarAEEq.eval_ae_eq`,
  `MeasureTheory.aestronglyMeasurable_eval_of_weakStar`,
  `MeasureTheory.ae_abs_eval_le_of_dom`.
- `MeasureTheory.gelfandIntegralOn`, `MeasureTheory.gelfandIntegralOn_apply`,
  `MeasureTheory.gelfandIntegralOn_congr_weakStarAEEq`,
  `MeasureTheory.norm_gelfandIntegralOn_le_integral_majorant`,
  `MeasureTheory.gelfandIntegralOn_eq_bochnerIntegral`,
  `MeasureTheory.gelfandIntegralOn_Ioo_add_Ioo`.
- `MeasureTheory.IsWeakStarLqMajorant`, `MeasureTheory.gelfandLqENorm`,
  `MeasureTheory.gelfandLqNorm`, `MeasureTheory.MemWeakStarLpOn`,
  `MeasureTheory.memWeakStarLpOn_of_memLp`,
  `MeasureTheory.gelfandLqENorm_eq_eLpNorm_of_memLp`.
- `[Nontrivial]` witnesses: `MeasureTheory.exists_memWeakStarLpOn_nontrivial`,
  `MeasureTheory.exists_memWeakStarLpOn_one_not_top`.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Weak-$*$ almost-everywhere equivalence and curve pairings -/

section WeakStarAEEq

variable {α X : Type*} [MeasurableSpace α] [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two `StrongDual ℝ X`-valued maps are weak-$*$ almost everywhere equal with respect to `μ`
if for every `x : X`, their scalar pairings agree `μ`-a.e. -/
def WeakStarAEEq (μ : Measure α) (f g : α → StrongDual ℝ X) : Prop :=
  ∀ x : X, (fun t ↦ f t x) =ᵐ[μ] (fun t ↦ g t x)

variable {μ : Measure α} {f g h : α → StrongDual ℝ X}

@[simp, grind =] theorem weakStarAEEq_iff :
    WeakStarAEEq μ f g ↔ ∀ x : X, (fun t ↦ f t x) =ᵐ[μ] (fun t ↦ g t x) := Iff.rfl

theorem WeakStarAEEq.refl (f : α → StrongDual ℝ X) : WeakStarAEEq μ f f :=
  fun _ ↦ EventuallyEq.rfl

theorem WeakStarAEEq.symm (hfg : WeakStarAEEq μ f g) : WeakStarAEEq μ g f :=
  fun x ↦ (hfg x).symm

theorem WeakStarAEEq.trans (hfg : WeakStarAEEq μ f g) (hgh : WeakStarAEEq μ g h) :
    WeakStarAEEq μ f h := fun x ↦ (hfg x).trans (hgh x)

/-- `MeasureTheory.WeakStarAEEq μ` is an equivalence relation. -/
theorem weakStarAEEq_equivalence (μ : Measure α) : Equivalence (WeakStarAEEq (X := X) μ) :=
  ⟨WeakStarAEEq.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem WeakStarAEEq.of_ae_eq (hfg : f =ᵐ[μ] g) : WeakStarAEEq μ f g :=
  fun x ↦ hfg.mono fun _ ht ↦ congrArg (· x) ht

theorem WeakStarAEEq.restrict (hfg : WeakStarAEEq μ f g) {s : Set α} :
    WeakStarAEEq (μ.restrict s) f g := fun x ↦ ae_restrict_of_ae (hfg x)

theorem WeakStarAEEq.add {f₁ f₂ g₁ g₂ : α → StrongDual ℝ X}
    (hf : WeakStarAEEq μ f₁ f₂) (hg : WeakStarAEEq μ g₁ g₂) :
    WeakStarAEEq μ (f₁ + g₁) (f₂ + g₂) := fun x ↦ by
  filter_upwards [hf x, hg x] with t hft hgt; simp [hft, hgt]

theorem WeakStarAEEq.neg (hfg : WeakStarAEEq μ f g) : WeakStarAEEq μ (-f) (-g) := fun x ↦ by
  filter_upwards [hfg x] with t ht; simp [ht]

theorem WeakStarAEEq.sub {f₁ f₂ g₁ g₂ : α → StrongDual ℝ X}
    (hf : WeakStarAEEq μ f₁ f₂) (hg : WeakStarAEEq μ g₁ g₂) :
    WeakStarAEEq μ (f₁ - g₁) (f₂ - g₂) := fun x ↦ by
  filter_upwards [hf x, hg x] with t hft hgt; simp [hft, hgt]

theorem WeakStarAEEq.const_smul (hfg : WeakStarAEEq μ f g) (c : ℝ) :
    WeakStarAEEq μ (fun t ↦ c • f t) (fun t ↦ c • g t) := fun x ↦ by
  filter_upwards [hfg x] with t ht; simp [ht]

theorem WeakStarAEEq.isWeakStarScalarlyIntegrable_iff (hfg : WeakStarAEEq μ f g) :
    IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) μ ↔
      IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (g t)) μ :=
  forall_congr' fun x ↦ integrable_congr (hfg x)

/-- On a separable space `X`, weak-$*$ a.e. equality coincides with genuine `μ`-a.e. equality. -/
theorem WeakStarAEEq.ae_eq_of_separableSpace [SeparableSpace X] (hfg : WeakStarAEEq μ f g) :
    f =ᵐ[μ] g := by
  filter_upwards [ae_all_iff.mpr fun n ↦ hfg (denseSeq X n)] with t ht
  exact DFunLike.ext' <| (f t).continuous.ext_on (denseRange_denseSeq X) (g t).continuous
    (Set.eqOn_range.mpr (funext ht))

theorem weakStarAEEq_iff_ae_eq [SeparableSpace X] : WeakStarAEEq μ f g ↔ f =ᵐ[μ] g :=
  ⟨WeakStarAEEq.ae_eq_of_separableSpace, WeakStarAEEq.of_ae_eq⟩

/-- Evaluating a weak-$*$ scalarly integrable dual-valued map at `x : X` is integrable on `s`. -/
theorem integrableOn_eval_of_isWeakStarScalarlyIntegrable {f : α → StrongDual ℝ X} {s : Set α}
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict s))
    (x : X) : IntegrableOn (fun t ↦ f t x) s μ := hf x

/-- Restricting a weak-$*$ scalarly integrable dual-valued map to a subset preserves scalar
integrability. -/
theorem isWeakStarScalarlyIntegrable_mono_set {f : α → StrongDual ℝ X} {s t : Set α}
    (hf : IsWeakStarScalarlyIntegrable (fun r ↦ StrongDual.toWeakDual (f r)) (μ.restrict t))
    (hst : s ⊆ t) :
    IsWeakStarScalarlyIntegrable (fun r ↦ StrongDual.toWeakDual (f r)) (μ.restrict s) :=
  fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf x).mono_set hst

omit [NormedSpace ℝ X] in
/-- Any `AEStronglyMeasurable` curve is the `μ`-a.e. pointwise limit of a sequence of
`SimpleFunc`s. -/
theorem exists_seq_simpleFunc_tendsto_ae {v : α → X} (hv : AEStronglyMeasurable v μ) :
    ∃ s : ℕ → SimpleFunc α X, ∀ᵐ t ∂μ, Tendsto (fun n ↦ s n t) atTop (𝓝 (v t)) := by
  refine ⟨fun n ↦ hv.stronglyMeasurable_mk.approx n, ?_⟩
  filter_upwards [hv.ae_eq_mk] with t ht
  exact ht ▸ hv.stronglyMeasurable_mk.tendsto_approx t

/-- Evaluating weak-$*$ a.e. equal dual-valued maps along any strongly measurable curve `v : α → X`
produces `μ`-a.e. equal real-valued functions, without requiring `X` to be separable. -/
theorem WeakStarAEEq.eval_ae_eq (hfg : WeakStarAEEq μ f g) {v : α → X}
    (hv : AEStronglyMeasurable v μ) :
    (fun t ↦ f t (v t)) =ᵐ[μ] (fun t ↦ g t (v t)) := by
  obtain ⟨s, hs⟩ := exists_seq_simpleFunc_tendsto_ae hv
  have hsn : ∀ n : ℕ, ∀ᵐ t ∂μ, f t (s n t) = g t (s n t) := fun n ↦
    ((ae_ball_iff (s n).range.countable_toSet).mpr fun x _ ↦ hfg x).mono fun t ht ↦
      ht (s n t) ((s n).mem_range_self t)
  filter_upwards [hs, ae_all_iff.mpr hsn] with t ht_lim ht_eq
  exact tendsto_nhds_unique (((f t).continuous.tendsto (v t)).comp ht_lim)
    ((((g t).continuous.tendsto (v t)).comp ht_lim).congr fun n ↦ (ht_eq n).symm)

/-- Pairing a weak-$*$ scalarly a.e. strongly measurable dual-valued map with an a.e. strongly
measurable curve `v : α → X` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_eval_of_weakStar {f : α → StrongDual ℝ X} {v : α → X}
    (hf : ∀ x : X, AEStronglyMeasurable (fun t ↦ f t x) μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t ↦ f t (v t)) μ := by
  obtain ⟨s, hs⟩ := exists_seq_simpleFunc_tendsto_ae hv
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n t ↦ f t (s n t)) (fun n ↦ ?_)
    (hs.mono fun t ht ↦ ((f t).continuous.tendsto (v t)).comp ht)
  have hsum : (fun t ↦ f t (s n t)) =
      fun t ↦ ∑ x ∈ (s n).range, (s n ⁻¹' {x}).indicator (fun t ↦ f t x) t := by
    funext t
    rw [Finset.sum_eq_single (s n t)
      (fun x _ hxt ↦ by rw [indicator_of_notMem]; simpa using Ne.symm hxt)
      (fun hmem ↦ (hmem ((s n).mem_range_self t)).elim)]
    simp
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
    (hf x).indicator ((s n).measurableSet_fiber x)

/-- Pointwise a.e. domination along any strongly measurable curve `v : α → X` from a scalar
majorant `g` of `f : α → StrongDual ℝ X`. -/
theorem ae_abs_eval_le_of_dom {f : α → StrongDual ℝ X} {g : α → ℝ} {v : α → X}
    (hdom : ∀ x : X, ∀ᵐ t ∂μ, |f t x| ≤ g t * ‖x‖) (hv : AEStronglyMeasurable v μ) :
    ∀ᵐ t ∂μ, |f t (v t)| ≤ g t * ‖v t‖ := by
  obtain ⟨s, hs⟩ := exists_seq_simpleFunc_tendsto_ae hv
  have hsn : ∀ n : ℕ, ∀ᵐ t ∂μ, |f t (s n t)| ≤ g t * ‖s n t‖ := fun n ↦
    ((ae_ball_iff (s n).range.countable_toSet).mpr fun x _ ↦ hdom x).mono fun t ht ↦
      ht (s n t) ((s n).mem_range_self t)
  filter_upwards [hs, ae_all_iff.mpr hsn] with t ht_lim ht_le
  exact le_of_tendsto_of_tendsto'
    (continuous_abs.continuousAt.tendsto.comp (((f t).continuous.tendsto (v t)).comp ht_lim))
    (tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp ht_lim))
    ht_le

end WeakStarAEEq

/-! ### 2. The `StrongDual`-valued set Gelfand integral -/

section GelfandIntegralOn

variable {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- The `StrongDual ℝ X`-valued set Gelfand integral over `E : Set α`, built directly on
`MeasureTheory.setGelfandIntegral` via `WeakDual.toStrongDual`. -/
def gelfandIntegralOn (μ : Measure α) (E : Set α) (f : α → StrongDual ℝ X) : StrongDual ℝ X :=
  WeakDual.toStrongDual (setGelfandIntegral μ (fun t ↦ StrongDual.toWeakDual (f t)) E)

variable {μ : Measure α} {E F : Set α} {f g : α → StrongDual ℝ X}

theorem gelfandIntegralOn_def (μ : Measure α) (E : Set α) (f : α → StrongDual ℝ X) :
    gelfandIntegralOn μ E f =
      WeakDual.toStrongDual (setGelfandIntegral μ (fun t ↦ StrongDual.toWeakDual (f t)) E) := rfl

theorem gelfandIntegralOn_apply
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E))
    (x : X) : gelfandIntegralOn μ E f x = ∫ t in E, f t x ∂μ :=
  setGelfandIntegral_apply hf x

@[simp, grind =] theorem gelfandIntegralOn_zero (μ : Measure α) (E : Set α) :
    gelfandIntegralOn μ E (0 : α → StrongDual ℝ X) = 0 := by
  ext x; change setGelfandIntegral μ (0 : α → WeakDual ℝ X) E x = 0
  rw [setGelfandIntegral_def, gelfandIntegral_zero, WeakDual.zero_apply']

@[simp, grind =] theorem gelfandIntegralOn_empty (μ : Measure α) (f : α → StrongDual ℝ X) :
    gelfandIntegralOn μ ∅ f = 0 := by
  ext x; change setGelfandIntegral μ (fun t ↦ StrongDual.toWeakDual (f t)) ∅ x = 0
  rw [setGelfandIntegral_empty, WeakDual.zero_apply']

theorem gelfandIntegralOn_of_measure_eq_zero (f : α → StrongDual ℝ X) (hE : μ E = 0) :
    gelfandIntegralOn μ E f = 0 := by
  ext x; change setGelfandIntegral μ (fun t ↦ StrongDual.toWeakDual (f t)) E x = 0
  rw [setGelfandIntegral_of_measure_eq_zero _ hE, WeakDual.zero_apply']

/-- `gelfandIntegralOn` respects weak-$*$ almost-everywhere equality on `E`. -/
theorem gelfandIntegralOn_congr_weakStarAEEq (hfg : WeakStarAEEq (μ.restrict E) f g) :
    gelfandIntegralOn μ E f = gelfandIntegralOn μ E g := by
  have hint := hfg.isWeakStarScalarlyIntegrable_iff
  by_cases hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E)
  · ext x; rw [gelfandIntegralOn_apply hf x, gelfandIntegralOn_apply (hint.mp hf) x]
    exact integral_congr_ae (hfg x)
  · have hg : ¬IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (g t)) (μ.restrict E) :=
      mt hint.mpr hf
    simp only [gelfandIntegralOn_def, setGelfandIntegral_def,
      gelfandIntegral_eq_zero_of_not_isWeakStarScalarlyIntegrable hf,
      gelfandIntegral_eq_zero_of_not_isWeakStarScalarlyIntegrable hg]

theorem gelfandIntegralOn_add
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E))
    (hg : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (g t)) (μ.restrict E)) :
    gelfandIntegralOn μ E (f + g) = gelfandIntegralOn μ E f + gelfandIntegralOn μ E g := by
  ext x
  have hfg : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual ((f + g) t))
      (μ.restrict E) := fun y ↦
    (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf y).add
      (integrableOn_eval_of_isWeakStarScalarlyIntegrable hg y)
  rw [gelfandIntegralOn_apply hfg x, FunLike.coe_add, Pi.add_apply,
    gelfandIntegralOn_apply hf x, gelfandIntegralOn_apply hg x]
  exact integral_add (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf x)
    (integrableOn_eval_of_isWeakStarScalarlyIntegrable hg x)

theorem gelfandIntegralOn_neg
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E)) :
    gelfandIntegralOn μ E (-f) = -gelfandIntegralOn μ E f := by
  ext x
  have hnf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual ((-f) t))
      (μ.restrict E) := fun y ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf y).neg
  rw [gelfandIntegralOn_apply hnf x, FunLike.coe_neg, Pi.neg_apply,
    gelfandIntegralOn_apply hf x]
  exact integral_neg (fun t ↦ f t x)

theorem gelfandIntegralOn_sub
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E))
    (hg : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (g t)) (μ.restrict E)) :
    gelfandIntegralOn μ E (f - g) = gelfandIntegralOn μ E f - gelfandIntegralOn μ E g := by
  have hng : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual ((-g) t))
      (μ.restrict E) := fun y ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable hg y).neg
  rw [sub_eq_add_neg, sub_eq_add_neg, gelfandIntegralOn_add hf hng, gelfandIntegralOn_neg hg]

theorem gelfandIntegralOn_const_smul
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E))
    (c : ℝ) : gelfandIntegralOn μ E (fun t ↦ c • f t) = c • gelfandIntegralOn μ E f := by
  ext x
  have hcf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (c • f t))
      (μ.restrict E) := fun y ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf y).const_mul c
  rw [gelfandIntegralOn_apply hcf x, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    gelfandIntegralOn_apply hf x]
  exact integral_const_mul c (fun t ↦ f t x)

theorem gelfandIntegralOn_union (hd : Disjoint E F) (hF : MeasurableSet F)
    (hfE : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E))
    (hfF : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict F)) :
    gelfandIntegralOn μ (E ∪ F) f = gelfandIntegralOn μ E f + gelfandIntegralOn μ F f := by
  ext x
  simpa [gelfandIntegralOn_def, WeakDual.add_apply'] using
    congrArg (· x) (setGelfandIntegral_union hd hF hfE hfF)

/-- Dual-norm triangle inequality for `gelfandIntegralOn` when `t ↦ ‖f t‖` is integrable on `E`. -/
theorem norm_gelfandIntegralOn_le_integral_norm
    (hf_norm : IntegrableOn (fun t ↦ ‖f t‖) E μ) :
    ‖gelfandIntegralOn μ E f‖ ≤ ∫ t in E, ‖f t‖ ∂μ := by
  simpa [gelfandIntegralOn_def, setGelfandIntegral_def] using
    norm_toStrongDual_gelfandIntegral_le_integral_norm (μ := μ.restrict E)
      (f := fun t ↦ StrongDual.toWeakDual (f t)) hf_norm

/-- Dual-norm estimate for `gelfandIntegralOn` under a scalar integrable majorant `g`. -/
theorem norm_gelfandIntegralOn_le_integral_majorant
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E))
    {g : α → ℝ} (hg_nn : ∀ᵐ t ∂μ.restrict E, 0 ≤ g t) (hg_int : IntegrableOn g E μ)
    (hdom : ∀ x : X, ∀ᵐ t ∂μ.restrict E, |f t x| ≤ g t * ‖x‖) :
    ‖gelfandIntegralOn μ E f‖ ≤ ∫ t in E, g t ∂μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg_of_ae hg_nn) fun x ↦ ?_
  rw [gelfandIntegralOn_apply hf x, Real.norm_eq_abs, ← integral_mul_const]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf x).abs
      (hg_int.mul_const ‖x‖) (hdom x))

/-- Agreement with the Bochner integral: if `f : α → StrongDual ℝ X` is Bochner integrable on `E`,
then `gelfandIntegralOn μ E f = ∫ t in E, f t ∂μ`. -/
theorem gelfandIntegralOn_eq_bochnerIntegral (hf : IntegrableOn f E μ) :
    gelfandIntegralOn μ E f = ∫ t in E, f t ∂μ := by
  have hws : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (μ.restrict E) :=
    fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hf
  ext x
  rw [gelfandIntegralOn_apply hws x]
  simpa using (ContinuousLinearMap.apply ℝ ℝ x).integral_comp_comm hf

/-- Additivity of `gelfandIntegralOn` over adjacent open intervals `(a, c)` and `(c, b)`. -/
theorem gelfandIntegralOn_Ioo_add_Ioo {f : ℝ → StrongDual ℝ X} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t))
      (volume.restrict (Ioo a b))) :
    gelfandIntegralOn volume (Ioo a c) f + gelfandIntegralOn volume (Ioo c b) f =
      gelfandIntegralOn volume (Ioo a b) f := by
  have hfac := isWeakStarScalarlyIntegrable_mono_set hf (Ioo_subset_Ioo le_rfl hcb)
  have hfcb := isWeakStarScalarlyIntegrable_mono_set hf (Ioo_subset_Ioo hac le_rfl)
  ext x
  rw [FunLike.coe_add, Pi.add_apply, gelfandIntegralOn_apply hfac x,
    gelfandIntegralOn_apply hfcb x, gelfandIntegralOn_apply hf x,
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hac,
    ← intervalIntegral.integral_of_le hcb, ← intervalIntegral.integral_of_le (hac.trans hcb)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hac).mpr
      (integrableOn_eval_of_isWeakStarScalarlyIntegrable hfac x))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcb).mpr
      (integrableOn_eval_of_isWeakStarScalarlyIntegrable hfcb x))

end GelfandIntegralOn

/-! ### 3. Gelfand $L^q_{w*}(a, b; X^*)$ spaces and Bochner isometry -/

section WeakStarLp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `g : ℝ → ℝ` is a scalar $L^q(a, b)$ majorant of `f : ℝ → StrongDual ℝ X` if `0 ≤ g` a.e.,
`g ∈ L^q(a, b)`, and `|f(t)(x)| ≤ g(t) ‖x‖` a.e. on `(a, b)` for every `x : X`. -/
def IsWeakStarLqMajorant (a b : ℝ) (q : ℝ≥0∞) (f : ℝ → StrongDual ℝ X) (g : ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ g t) ∧
  MemLp g q (volume.restrict (Ioo a b)) ∧
  ∀ x : X, ∀ᵐ t ∂volume.restrict (Ioo a b), |f t x| ≤ g t * ‖x‖

variable {a b : ℝ} {q q₁ q₂ : ℝ≥0∞} {f f₁ f₂ : ℝ → StrongDual ℝ X} {g g₁ g₂ : ℝ → ℝ}

@[simp, grind =] theorem isWeakStarLqMajorant_iff :
    IsWeakStarLqMajorant a b q f g ↔
      (∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ g t) ∧
      MemLp g q (volume.restrict (Ioo a b)) ∧
      ∀ x : X, ∀ᵐ t ∂volume.restrict (Ioo a b), |f t x| ≤ g t * ‖x‖ := Iff.rfl

theorem IsWeakStarLqMajorant.ae_nonneg (hg : IsWeakStarLqMajorant a b q f g) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ g t := hg.1

theorem IsWeakStarLqMajorant.memLp (hg : IsWeakStarLqMajorant a b q f g) :
    MemLp g q (volume.restrict (Ioo a b)) := hg.2.1

theorem IsWeakStarLqMajorant.ae_abs_le (hg : IsWeakStarLqMajorant a b q f g) (x : X) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), |f t x| ≤ g t * ‖x‖ := hg.2.2 x

theorem IsWeakStarLqMajorant.congr_weakStarAEEq
    (hfg : WeakStarAEEq (volume.restrict (Ioo a b)) f₁ f₂)
    (hg : IsWeakStarLqMajorant a b q f₁ g) : IsWeakStarLqMajorant a b q f₂ g :=
  ⟨hg.1, hg.2.1, fun x ↦ by filter_upwards [hfg x, hg.2.2 x] with t hteq htd; rwa [← hteq]⟩

theorem isWeakStarLqMajorant_zero (a b : ℝ) (q : ℝ≥0∞) :
    IsWeakStarLqMajorant a b q (0 : ℝ → StrongDual ℝ X) 0 :=
  ⟨ae_of_all _ fun _ ↦ le_rfl, MemLp.zero, fun _ ↦ ae_of_all _ fun _ ↦ by simp⟩

theorem IsWeakStarLqMajorant.add (hg₁ : IsWeakStarLqMajorant a b q f₁ g₁)
    (hg₂ : IsWeakStarLqMajorant a b q f₂ g₂) :
    IsWeakStarLqMajorant a b q (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨by filter_upwards [hg₁.1, hg₂.1] with t h₁ h₂ using add_nonneg h₁ h₂,
    hg₁.2.1.add hg₂.2.1, fun x ↦ ?_⟩
  filter_upwards [hg₁.2.2 x, hg₂.2.2 x] with t h₁ h₂
  calc |(f₁ + f₂) t x| ≤ |f₁ t x| + |f₂ t x| := abs_add_le _ _
    _ ≤ g₁ t * ‖x‖ + g₂ t * ‖x‖ := add_le_add h₁ h₂
    _ = (g₁ + g₂) t * ‖x‖ := (add_mul _ _ _).symm

theorem IsWeakStarLqMajorant.neg (hg : IsWeakStarLqMajorant a b q f g) :
    IsWeakStarLqMajorant a b q (-f) g :=
  ⟨hg.1, hg.2.1, fun x ↦ (hg.2.2 x).mono fun _ ht ↦ by simpa using ht⟩

theorem IsWeakStarLqMajorant.const_smul (hg : IsWeakStarLqMajorant a b q f g) (c : ℝ) :
    IsWeakStarLqMajorant a b q (fun t ↦ c • f t) (fun t ↦ |c| * g t) := by
  refine ⟨hg.1.mono fun _ ht ↦ mul_nonneg (abs_nonneg c) ht, hg.2.1.const_mul |c|, fun x ↦ ?_⟩
  filter_upwards [hg.2.2 x] with t ht
  calc |(c • f t) x| = |c| * |f t x| := by simp [abs_mul]
    _ ≤ |c| * (g t * ‖x‖) := mul_le_mul_of_nonneg_left ht (abs_nonneg c)
    _ = |c| * g t * ‖x‖ := (mul_assoc _ _ _).symm

theorem IsWeakStarLqMajorant.mono_exponent (hg : IsWeakStarLqMajorant a b q₁ f g)
    (hq : q₂ ≤ q₁) : IsWeakStarLqMajorant a b q₂ f g := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact ⟨hg.1, hg.2.1.mono_exponent hq, hg.2.2⟩

/-- On a separable predual `X`, any scalar $L^q$ majorant `g` dominates `‖f(t)‖` a.e. on
`(a, b)`. -/
theorem IsWeakStarLqMajorant.norm_ae_le_of_separableSpace [SeparableSpace X]
    (hg : IsWeakStarLqMajorant a b q f g) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖f t‖ ≤ g t := by
  filter_upwards [hg.1, ae_all_iff.mpr fun n ↦ hg.2.2 (denseSeq X n)] with t ht_nn ht_seq
  exact (WeakDual.norm_toStrongDual_le_iff_forall_denseSeq
    (xStar := StrongDual.toWeakDual (f t)) ht_nn).mpr ht_seq

/-- Extended Gelfand $L^q_{w*}(a, b; X^*)$ seminorm: the infimum of `eLpNorm g q` over all
scalar $L^q(a, b)$ majorants `g` of `f` (`⊤` when no majorant exists). -/
def gelfandLqENorm (a b : ℝ) (q : ℝ≥0∞) (f : ℝ → StrongDual ℝ X) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ g : ℝ → ℝ,
    IsWeakStarLqMajorant a b q f g ∧ eLpNorm g q (volume.restrict (Ioo a b)) = r}

/-- Real-valued Gelfand $L^q_{w*}(a, b; X^*)$ seminorm (`ENNReal.toReal` of `gelfandLqENorm`). -/
def gelfandLqNorm (a b : ℝ) (q : ℝ≥0∞) (f : ℝ → StrongDual ℝ X) : ℝ :=
  (gelfandLqENorm a b q f).toReal

theorem gelfandLqENorm_def (a b : ℝ) (q : ℝ≥0∞) (f : ℝ → StrongDual ℝ X) :
    gelfandLqENorm a b q f =
      sInf {r : ℝ≥0∞ | ∃ g : ℝ → ℝ,
        IsWeakStarLqMajorant a b q f g ∧ eLpNorm g q (volume.restrict (Ioo a b)) = r} := rfl

theorem gelfandLqNorm_def (a b : ℝ) (q : ℝ≥0∞) (f : ℝ → StrongDual ℝ X) :
    gelfandLqNorm a b q f = (gelfandLqENorm a b q f).toReal := rfl

theorem gelfandLqENorm_le_of_majorant (hg : IsWeakStarLqMajorant a b q f g) :
    gelfandLqENorm a b q f ≤ eLpNorm g q (volume.restrict (Ioo a b)) :=
  sInf_le ⟨g, hg, rfl⟩

theorem gelfandLqENorm_congr_weakStarAEEq
    (hfg : WeakStarAEEq (volume.restrict (Ioo a b)) f₁ f₂) :
    gelfandLqENorm a b q f₁ = gelfandLqENorm a b q f₂ := by
  simp only [gelfandLqENorm_def]; congr 1; ext r
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ h.congr_weakStarAEEq hfg, fun h ↦ h.congr_weakStarAEEq hfg.symm⟩

@[simp, grind =] theorem gelfandLqENorm_zero (a b : ℝ) (q : ℝ≥0∞) :
    gelfandLqENorm a b q (0 : ℝ → StrongDual ℝ X) = 0 :=
  le_antisymm ((gelfandLqENorm_le_of_majorant (isWeakStarLqMajorant_zero a b q)).trans
    (by simp)) bot_le

theorem gelfandLqENorm_lt_top_iff :
    gelfandLqENorm a b q f < ⊤ ↔ ∃ g : ℝ → ℝ, IsWeakStarLqMajorant a b q f g := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦
    (gelfandLqENorm_le_of_majorant hg).trans_lt hg.2.1.eLpNorm_lt_top⟩
  by_contra hnone
  have hemp : {r : ℝ≥0∞ | ∃ g : ℝ → ℝ,
      IsWeakStarLqMajorant a b q f g ∧ eLpNorm g q (volume.restrict (Ioo a b)) = r} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro g hg; exact (hnone ⟨g, hg⟩).elim
  rw [gelfandLqENorm_def, hemp, sInf_empty] at h
  exact lt_irrefl _ h

/-- Membership in the Gelfand space $L^q_{w*}(a, b; X^*)$: `f` is weak-$*$ scalarly integrable on
`(a, b)` and admits a scalar $L^q(a, b)$ majorant. -/
def MemWeakStarLpOn (a b : ℝ) (q : ℝ≥0∞) (f : ℝ → StrongDual ℝ X) : Prop :=
  IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (volume.restrict (Ioo a b)) ∧
  ∃ g : ℝ → ℝ, IsWeakStarLqMajorant a b q f g

@[simp, grind =] theorem memWeakStarLpOn_iff :
    MemWeakStarLpOn a b q f ↔
      IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t))
        (volume.restrict (Ioo a b)) ∧
      ∃ g : ℝ → ℝ, IsWeakStarLqMajorant a b q f g := Iff.rfl

theorem MemWeakStarLpOn.isWeakStarScalarlyIntegrable (hf : MemWeakStarLpOn a b q f) :
    IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t))
      (volume.restrict (Ioo a b)) := hf.1

theorem MemWeakStarLpOn.exists_majorant (hf : MemWeakStarLpOn a b q f) :
    ∃ g : ℝ → ℝ, IsWeakStarLqMajorant a b q f g := hf.2

theorem memWeakStarLpOn_iff_gelfandLqENorm_lt_top :
    MemWeakStarLpOn a b q f ↔
      IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t))
        (volume.restrict (Ioo a b)) ∧
      gelfandLqENorm a b q f < ⊤ :=
  and_congr_right fun _ ↦ gelfandLqENorm_lt_top_iff.symm

theorem MemWeakStarLpOn.gelfandLqENorm_ne_top (hf : MemWeakStarLpOn a b q f) :
    gelfandLqENorm a b q f ≠ ⊤ := ((memWeakStarLpOn_iff_gelfandLqENorm_lt_top.mp hf).2).ne

theorem MemWeakStarLpOn.congr_weakStarAEEq
    (hfg : WeakStarAEEq (volume.restrict (Ioo a b)) f₁ f₂)
    (hf : MemWeakStarLpOn a b q f₁) : MemWeakStarLpOn a b q f₂ :=
  ⟨hfg.isWeakStarScalarlyIntegrable_iff.mp hf.1,
    let ⟨g, hg⟩ := hf.2; ⟨g, hg.congr_weakStarAEEq hfg⟩⟩

theorem memWeakStarLpOn_zero (a b : ℝ) (q : ℝ≥0∞) :
    MemWeakStarLpOn a b q (0 : ℝ → StrongDual ℝ X) :=
  ⟨isWeakStarScalarlyIntegrable_zero _, 0, isWeakStarLqMajorant_zero a b q⟩

theorem memWeakStarLpOn_const (a b : ℝ) (q : ℝ≥0∞) (xStar : StrongDual ℝ X) :
    MemWeakStarLpOn a b q (fun _ ↦ xStar) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨isWeakStarScalarlyIntegrable_const _, fun _ ↦ ‖xStar‖,
    ae_of_all _ fun _ ↦ norm_nonneg _, memLp_const _, fun x ↦ ae_of_all _ fun _ ↦ ?_⟩
  simpa [Real.norm_eq_abs] using xStar.le_opNorm x

theorem MemWeakStarLpOn.add (hf₁ : MemWeakStarLpOn a b q f₁) (hf₂ : MemWeakStarLpOn a b q f₂) :
    MemWeakStarLpOn a b q (f₁ + f₂) :=
  ⟨fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf₁.1 x).add
      (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf₂.1 x),
    let ⟨g₁, hg₁⟩ := hf₁.2; let ⟨g₂, hg₂⟩ := hf₂.2; ⟨g₁ + g₂, hg₁.add hg₂⟩⟩

theorem MemWeakStarLpOn.neg (hf : MemWeakStarLpOn a b q f) : MemWeakStarLpOn a b q (-f) :=
  ⟨fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf.1 x).neg,
    let ⟨g, hg⟩ := hf.2; ⟨g, hg.neg⟩⟩

theorem MemWeakStarLpOn.sub (hf₁ : MemWeakStarLpOn a b q f₁) (hf₂ : MemWeakStarLpOn a b q f₂) :
    MemWeakStarLpOn a b q (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact hf₁.add hf₂.neg

theorem MemWeakStarLpOn.const_smul (hf : MemWeakStarLpOn a b q f) (c : ℝ) :
    MemWeakStarLpOn a b q (fun t ↦ c • f t) :=
  ⟨fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf.1 x).const_mul c,
    let ⟨g, hg⟩ := hf.2; ⟨fun t ↦ |c| * g t, hg.const_smul c⟩⟩

theorem MemWeakStarLpOn.mono_exponent (hf : MemWeakStarLpOn a b q₁ f) (hq : q₂ ≤ q₁) :
    MemWeakStarLpOn a b q₂ f :=
  ⟨hf.1, let ⟨g, hg⟩ := hf.2; ⟨g, hg.mono_exponent hq⟩⟩

/-- Triangle inequality for `gelfandLqENorm` when `1 ≤ q`. -/
theorem gelfandLqENorm_add_le (hq : 1 ≤ q) (f₁ f₂ : ℝ → StrongDual ℝ X) :
    gelfandLqENorm a b q (f₁ + f₂) ≤ gelfandLqENorm a b q f₁ + gelfandLqENorm a b q f₂ := by
  by_cases h₁ : ∃ g₁, IsWeakStarLqMajorant a b q f₁ g₁
  · by_cases h₂ : ∃ g₂, IsWeakStarLqMajorant a b q f₂ g₂
    · rw [gelfandLqENorm_def a b q f₁, gelfandLqENorm_def a b q f₂, ENNReal.sInf_add]
      refine le_iInf₂ fun r₁ ⟨g₁, hg₁, hr₁⟩ ↦ ?_
      rw [← hr₁, ENNReal.add_sInf]
      refine le_iInf₂ fun r₂ ⟨g₂, hg₂, hr₂⟩ ↦ ?_
      rw [← hr₂]
      exact (gelfandLqENorm_le_of_majorant (hg₁.add hg₂)).trans (eLpNorm_add_le hq)
    · have ht : gelfandLqENorm a b q f₂ = ⊤ :=
        eq_top_iff.mpr (not_lt.mp (mt gelfandLqENorm_lt_top_iff.mp h₂))
      simp [ht]
  · have ht : gelfandLqENorm a b q f₁ = ⊤ :=
      eq_top_iff.mpr (not_lt.mp (mt gelfandLqENorm_lt_top_iff.mp h₁))
    simp [ht]

/-- Every Bochner $L^q(a, b; X^*)$ function (`1 ≤ q`) belongs to $L^q_{w*}(a, b; X^*)$. -/
theorem memWeakStarLpOn_of_memLp (hq : 1 ≤ q) (hf : MemLp f q (volume.restrict (Ioo a b))) :
    MemWeakStarLpOn a b q f := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf1 : IntegrableOn f (Ioo a b) volume := memLp_one_iff_integrable.mp (hf.mono_exponent hq)
  refine ⟨fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hf1,
    fun t ↦ ‖f t‖, ae_of_all _ fun _ ↦ norm_nonneg _, hf.norm, fun x ↦ ae_of_all _ fun t ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (f t).le_opNorm x

/-- Isometric embedding $L^q(a, b; X^*) \hookrightarrow L^q_{w*}(a, b; X^*)$: for any Bochner
`MemLp f q (volume.restrict (Ioo a b))`, `gelfandLqENorm a b q f = eLpNorm f q`. -/
theorem gelfandLqENorm_eq_eLpNorm_of_memLp (hf : MemLp f q (volume.restrict (Ioo a b))) :
    gelfandLqENorm a b q f = eLpNorm f q (volume.restrict (Ioo a b)) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · have hmaj : IsWeakStarLqMajorant a b q f (fun t ↦ ‖f t‖) :=
      ⟨ae_of_all _ fun _ ↦ norm_nonneg _, hf.norm,
        fun x ↦ ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using (f t).le_opNorm x⟩
    rw [← eLpNorm_norm f hf.aestronglyMeasurable]
    exact gelfandLqENorm_le_of_majorant hmaj
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨C, hC_count, hC_dense⟩ :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.isSeparable_range
    have hnorming : ∀ φ : StrongDual ℝ X, ∀ m : ℕ,
        ∃ x : X, ‖x‖ ≤ 1 ∧ ‖φ‖ - 1 / ((m : ℝ) + 1) ≤ |φ x| := fun φ m ↦ by
      by_cases hφ : ‖φ‖ - 1 / ((m : ℝ) + 1) ≤ 0
      · exact ⟨0, by simp, hφ.trans (abs_nonneg _)⟩
      · have hpos : 0 < ‖φ‖ - 1 / ((m : ℝ) + 1) := not_le.mp hφ
        have hlt : ‖φ‖ - 1 / ((m : ℝ) + 1) < ‖φ‖ := sub_lt_self _ (by positivity)
        have hnot : ¬(∀ x : X, ‖φ x‖ ≤ (‖φ‖ - 1 / ((m : ℝ) + 1)) * ‖x‖) := fun hbound ↦
          not_le_of_gt hlt (φ.opNorm_le_bound hpos.le hbound)
        push Not at hnot
        obtain ⟨x, hx⟩ := hnot
        have hx0 : x ≠ 0 := by
          intro h0; simp [h0] at hx
        have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], ?_⟩
        rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hxn, ← div_eq_inv_mul,
          le_div_iff₀ hxn]
        simpa [Real.norm_eq_abs] using hx.le
    choose xn hxn_norm hxn_eval using hnorming
    have hdom_all : ∀ᵐ t ∂volume.restrict (Ioo a b),
        ∀ φ ∈ C, ∀ m : ℕ, |f t (xn φ m)| ≤ g t * ‖xn φ m‖ :=
      (ae_ball_iff hC_count).mpr fun φ _ ↦ ae_all_iff.mpr fun m ↦ hg.2.2 (xn φ m)
    have hnorm_le : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖f t‖ ≤ ‖g t‖ := by
      filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, hdom_all, hg.1] with t hteq htd htnn
      rw [Real.norm_eq_abs, abs_of_nonneg htnn]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
      obtain ⟨φ, hφC, hφ_dist⟩ :=
        Metric.mem_closure_iff.mp (hC_dense ⟨t, hteq.symm⟩) (ε / 3) (by linarith)
      have hdiff : ‖f t - φ‖ < ε / 3 := by rwa [← dist_eq_norm]
      have h1 : ‖f t‖ ≤ ‖φ‖ + ‖f t - φ‖ := by
        calc ‖f t‖ = ‖φ + (f t - φ)‖ := by abel_nf
          _ ≤ ‖φ‖ + ‖f t - φ‖ := norm_add_le _ _
      have h2 : |φ (xn φ m)| ≤ |f t (xn φ m)| + ‖f t - φ‖ := by
        calc |φ (xn φ m)| = |f t (xn φ m) - (f t - φ) (xn φ m)| := by simp
          _ ≤ |f t (xn φ m)| + |(f t - φ) (xn φ m)| := abs_sub _ _
          _ ≤ |f t (xn φ m)| + ‖f t - φ‖ * ‖xn φ m‖ := by
              gcongr; simpa [Real.norm_eq_abs] using (f t - φ).le_opNorm _
          _ ≤ |f t (xn φ m)| + ‖f t - φ‖ := by
              gcongr; exact mul_le_of_le_one_right (norm_nonneg _) (hxn_norm φ m)
      have h3 : |f t (xn φ m)| ≤ g t :=
        (htd φ hφC m).trans (mul_le_of_le_one_right htnn (hxn_norm φ m))
      linarith [hxn_eval φ m]
    exact eLpNorm_mono_ae hf.aestronglyMeasurable hnorm_le

end WeakStarLp

/-! ### 4. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `MemWeakStarLpOn`: `t ↦ t • id_ℝ` lies in
$L^q_{w*}(0, 1; \mathbb{R}^*)$ for every `1 ≤ q ≤ ∞` and is not weak-$*$ a.e. zero. -/
theorem exists_memWeakStarLpOn_nontrivial (q : ℝ≥0∞) :
    ∃ f : ℝ → StrongDual ℝ ℝ,
      ¬WeakStarAEEq (volume.restrict (Ioo (0 : ℝ) 1)) f 0 ∧ MemWeakStarLpOn 0 1 q f := by
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → StrongDual ℝ ℝ := fun t ↦ t • idR
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨f, fun h0 ↦ ?_,
    fun x ↦ (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self,
    fun _ ↦ (1 : ℝ), ae_of_all _ fun _ ↦ zero_le_one, memLp_const 1, fun x ↦ ?_⟩
  · have hvol : volume (Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; simp
    obtain ⟨t, ht, hzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (h0 1)
    exact ht.1.ne' (by simpa [f, idR] using hzero)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [f, idR, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, one_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg x) (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩)

/-- Negative `[Nontrivial]` separation witness for `MemWeakStarLpOn`: `t ↦ t^(-1/2) • id_ℝ`
belongs to $L^1_{w*}(0, 1; \mathbb{R}^*)$ but not to $L^\infty_{w*}(0, 1; \mathbb{R}^*)$. -/
theorem exists_memWeakStarLpOn_one_not_top :
    ∃ f : ℝ → StrongDual ℝ ℝ, MemWeakStarLpOn 0 1 1 f ∧ ¬MemWeakStarLpOn 0 1 ⊤ f := by
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let u : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
  let f : ℝ → StrongDual ℝ ℝ := fun t ↦ u t • idR
  have hu_int : IntegrableOn u (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hf1 : MemWeakStarLpOn 0 1 1 f := by
    refine ⟨fun x ↦ ?_, u,
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ Real.rpow_nonneg ht.1.le _,
      memLp_one_iff_integrable.mpr hu_int, fun x ↦ ?_⟩
    · change IntegrableOn (fun t ↦ u t * x) (Ioo (0 : ℝ) 1) volume
      exact hu_int.mul_const x
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hut : 0 ≤ u t := Real.rpow_nonneg ht.1.le _
      simp [f, idR, abs_mul, abs_of_nonneg hut]
  refine ⟨f, hf1, fun htop ↦ ?_⟩
  obtain ⟨g, hg⟩ := htop.2
  have hu_top : MemLp u ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hg.2.1.mono' hu_int.aestronglyMeasurable ?_
    filter_upwards [hg.2.2 1, hg.1] with t ht htnn
    simpa [f, idR, Real.norm_eq_abs, abs_of_nonneg htnn] using ht
  let K : ℝ := (eLpNorm u ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal
  let M : ℝ := max K 0 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (1 / 2) (M ^ (-2 : ℝ))
  have hδ : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM _)
  have hsub : Ioo 0 δ ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨hx.1, hx.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
  have hvol : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo 0 δ) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    simp [hδ]
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖u x‖ₑ ≤ eLpNorm u ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [eLpNorm_exponent_top hu_top.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
  obtain ⟨x, hx, hxb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (ae_restrict_of_ae hae)
  have hlt : M < u x := by
    calc M = (M ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_mul hM.le]; norm_num
      _ < u x := Real.rpow_lt_rpow_of_neg hx.1 (hx.2.trans_le (min_le_right _ _)) (by norm_num)
  have hle : u x ≤ K := (le_abs_self _).trans <| by
    simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hu_top.eLpNorm_ne_top hxb
  linarith [le_max_left K 0]

end Witnesses

end MeasureTheory

end
