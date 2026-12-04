module

public import PaperLib.MeasureTheory.Integral.WeakStarLp
public import PaperLib.MeasureTheory.Measure.RadonDecomposition
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Gelfand–Sobolev Spaces $W^{1,q}_{w*}$, Weak-$*$ FTC, and Integration by Parts

Develops the Gelfand weak (G-weak) derivative `MeasureTheory.HasWeakStarDerivOn`, the
Gelfand–Sobolev spaces `MeasureTheory.MemWeakStarSobolevOn` ($W^{1,q}_{w*}(a, b; X^*)$) and
`MeasureTheory.MemWeakStarSobolevTargetOn` ($W^{1,q}_{w*}(a, b; Y, X^*)$) for $1 \le q \le \infty$,
the Gelfand primitive `MeasureTheory.gelfandPrimitive`, its quantitative Hölder and absolute
continuity regularity, the weak-$*$ fundamental theorem of calculus, and weak-$*$ integration by
parts against Bochner $W^{1,1}$ test curves.

## Main declarations

- `MeasureTheory.HasWeakStarDerivOn`,
  `MeasureTheory.hasWeakStarDerivOn_iff_gelfandIntegralOn`,
  `MeasureTheory.HasWeakStarDerivOn.unique`, `MeasureTheory.MemWeakStarSobolevOn`,
  `MeasureTheory.MemWeakStarSobolevTargetOn`.
- `MeasureTheory.gelfandPrimitive`, `MeasureTheory.weakStarHolderExp`,
  `MeasureTheory.coe_weakStarHolderExp`,
  `MeasureTheory.norm_gelfandPrimitive_sub_le_eLpNorm`,
  `MeasureTheory.holderOnWith_gelfandPrimitive`,
  `MeasureTheory.absContinuous_gelfandPrimitive`,
  `MeasureTheory.continuousOn_gelfandPrimitive`.
- `MeasureTheory.existsUnique_initial_of_hasWeakStarDerivOn`,
  `MeasureTheory.exists_continuous_rep_of_memWeakStarSobolevOn`,
  `MeasureTheory.weakStar_integral_by_parts`,
  `MeasureTheory.weakStar_integral_by_parts_of_hasDerivAt`.
- `[Nontrivial]` witnesses: `MeasureTheory.exists_memWeakStarSobolevOn_nontrivial`,
  `MeasureTheory.exists_not_memWeakStarSobolevOn_heaviside`.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

/-! ### 1. Gelfand weak derivative and Gelfand–Sobolev spaces -/

section WeakStarSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `f'` is the Gelfand weak (G-weak) derivative of `f` on `(a, b)` if both `f` and `f'` are
weak-$*$ scalarly integrable on `(a, b)` and satisfy
`∫ t in Ioo a b, f t x * deriv η t = - ∫ t in Ioo a b, f' t x * η t`
for every `x : X` and `η ∈ C_c^∞(a, b)`. -/
def HasWeakStarDerivOn (a b : ℝ) (f f' : ℝ → StrongDual ℝ X) : Prop :=
  IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t)) (volume.restrict (Ioo a b)) ∧
  IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f' t)) (volume.restrict (Ioo a b)) ∧
  ∀ (x : X) (η : ℝ → ℝ), IsSmoothCompactSupportOn η (Ioo a b) →
    ∫ t in Ioo a b, f t x * deriv η t = -∫ t in Ioo a b, f' t x * η t

variable {a b : ℝ} {q q₁ q₂ : ℝ≥0∞} {f f₁ f₂ f' f₁' f₂' : ℝ → StrongDual ℝ X}

@[simp, grind =] theorem hasWeakStarDerivOn_iff :
    HasWeakStarDerivOn a b f f' ↔
      IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t))
        (volume.restrict (Ioo a b)) ∧
      IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f' t))
        (volume.restrict (Ioo a b)) ∧
      ∀ (x : X) (η : ℝ → ℝ), IsSmoothCompactSupportOn η (Ioo a b) →
        ∫ t in Ioo a b, f t x * deriv η t = -∫ t in Ioo a b, f' t x * η t := Iff.rfl

theorem HasWeakStarDerivOn.isWeakStarScalarlyIntegrable (h : HasWeakStarDerivOn a b f f') :
    IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t))
      (volume.restrict (Ioo a b)) := h.1

theorem HasWeakStarDerivOn.deriv_isWeakStarScalarlyIntegrable (h : HasWeakStarDerivOn a b f f') :
    IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f' t))
      (volume.restrict (Ioo a b)) := h.2.1

theorem HasWeakStarDerivOn.integral_mul_deriv_eq (h : HasWeakStarDerivOn a b f f')
    (x : X) {η : ℝ → ℝ} (hη : IsSmoothCompactSupportOn η (Ioo a b)) :
    ∫ t in Ioo a b, f t x * deriv η t = -∫ t in Ioo a b, f' t x * η t := h.2.2 x η hη

/-- Multiplying a scalar pairing of a weak-$*$ scalarly integrable map by a smooth compactly
supported test function `η ∈ C_c^∞(a, b)` is integrable on `(a, b)`. -/
theorem integrableOn_eval_mul_of_isSmoothCompactSupportOn {h : ℝ → StrongDual ℝ X} {η : ℝ → ℝ}
    (hh : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (h t))
      (volume.restrict (Ioo a b)))
    (hη : IsSmoothCompactSupportOn η (Ioo a b)) (x : X) :
    IntegrableOn (fun t ↦ h t x * η t) (Ioo a b) volume := by
  obtain ⟨C, hC⟩ := hη.1.continuous.bounded_above_of_compact_support hη.2.1
  have hmul : IntegrableOn (fun t ↦ η t * h t x) (Ioo a b) volume :=
    (integrableOn_eval_of_isWeakStarScalarlyIntegrable hh x).bdd_mul
      hη.1.continuous.aestronglyMeasurable (ae_of_all _ fun t ↦ hC t)
  exact hmul.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioo

/-- Equivalence of `HasWeakStarDerivOn` with the Gelfand-integral identity
`⨍_{(a, b)} η'(t) f(t) dt = - ⨍_{(a, b)} η(t) f'(t) dt`. -/
theorem hasWeakStarDerivOn_iff_gelfandIntegralOn [CompleteSpace X]
    (hf : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f t))
      (volume.restrict (Ioo a b)))
    (hf' : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (f' t))
      (volume.restrict (Ioo a b))) :
    HasWeakStarDerivOn a b f f' ↔
      ∀ η : ℝ → ℝ, IsSmoothCompactSupportOn η (Ioo a b) →
        gelfandIntegralOn volume (Ioo a b) (fun t ↦ deriv η t • f t) =
          -gelfandIntegralOn volume (Ioo a b) (fun t ↦ η t • f' t) := by
  have hsmul (h : ℝ → StrongDual ℝ X)
      (hh : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (h t))
        (volume.restrict (Ioo a b)))
      {φ : ℝ → ℝ} (hφ : IsSmoothCompactSupportOn φ (Ioo a b)) :
      IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (φ t • h t))
        (volume.restrict (Ioo a b)) := fun x ↦ by
    change IntegrableOn (fun t ↦ φ t * h t x) (Ioo a b) volume
    exact (integrableOn_eval_mul_of_isSmoothCompactSupportOn hh hφ x).congr_fun
      (fun t _ ↦ mul_comm _ _) measurableSet_Ioo
  refine ⟨fun h η hη ↦ ?_, fun h ↦ ⟨hf, hf', fun x η hη ↦ ?_⟩⟩
  · ext x
    rw [gelfandIntegralOn_apply (hsmul f hf hη.deriv) x, FunLike.coe_neg,
      Pi.neg_apply, gelfandIntegralOn_apply (hsmul f' hf' hη) x]
    simpa [mul_comm] using h.2.2 x η hη
  · have hx := congrArg (· x) (h η hη)
    rw [gelfandIntegralOn_apply (hsmul f hf hη.deriv) x, FunLike.coe_neg,
      Pi.neg_apply, gelfandIntegralOn_apply (hsmul f' hf' hη) x] at hx
    simpa [mul_comm] using hx

theorem HasWeakStarDerivOn.congr_weakStarAEEq
    (hf : WeakStarAEEq (volume.restrict (Ioo a b)) f₁ f₂)
    (hf' : WeakStarAEEq (volume.restrict (Ioo a b)) f₁' f₂')
    (h : HasWeakStarDerivOn a b f₁ f₁') : HasWeakStarDerivOn a b f₂ f₂' := by
  refine ⟨hf.isWeakStarScalarlyIntegrable_iff.mp h.1,
    hf'.isWeakStarScalarlyIntegrable_iff.mp h.2.1, fun x η hη ↦ ?_⟩
  have h1 : ∫ t in Ioo a b, f₂ t x * deriv η t = ∫ t in Ioo a b, f₁ t x * deriv η t :=
    integral_congr_ae ((hf x).symm.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  have h2 : ∫ t in Ioo a b, f₂' t x * η t = ∫ t in Ioo a b, f₁' t x * η t :=
    integral_congr_ae ((hf' x).symm.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  rw [h1, h2, h.2.2 x η hη]

/-- Uniqueness of the Gelfand weak derivative up to weak-$*$ a.e. equality on `(a, b)`. -/
theorem HasWeakStarDerivOn.unique (h₁ : HasWeakStarDerivOn a b f f₁')
    (h₂ : HasWeakStarDerivOn a b f f₂') :
    WeakStarAEEq (volume.restrict (Ioo a b)) f₁' f₂' := fun x ↦ by
  have hloc : LocallyIntegrableOn (fun t ↦ f₁' t x - f₂' t x) (Ioo a b) volume :=
    ((integrableOn_eval_of_isWeakStarScalarlyIntegrable h₁.2.1 x).sub
      (integrableOn_eval_of_isWeakStarScalarlyIntegrable h₂.2.1 x)).locallyIntegrableOn
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t, φ t • (f₁' t x - f₂' t x) = 0 := fun φ hφ hφc hφs ↦ by
    have htest : IsSmoothCompactSupportOn φ (Ioo a b) := ⟨hφ, hφc, hφs⟩
    have hset : ∫ t, φ t • (f₁' t x - f₂' t x) = ∫ t in Ioo a b, (f₁' t x - f₂' t x) * φ t := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hφs hm), zero_smul]]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [mul_comm]
    rw [hset]
    have hsub : ∫ t in Ioo a b, (f₁' t x - f₂' t x) * φ t =
        (∫ t in Ioo a b, f₁' t x * φ t) - ∫ t in Ioo a b, f₂' t x * φ t := by
      simpa [sub_mul] using
        integral_sub (integrableOn_eval_mul_of_isSmoothCompactSupportOn h₁.2.1 htest x)
          (integrableOn_eval_mul_of_isSmoothCompactSupportOn h₂.2.1 htest x)
    rw [hsub]; linarith [h₁.2.2 x φ htest, h₂.2.2 x φ htest]
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hae] with t ht
  exact sub_eq_zero.mp ht

theorem hasWeakStarDerivOn_const (a b : ℝ) (xStar : StrongDual ℝ X) :
    HasWeakStarDerivOn a b (fun _ ↦ xStar) 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨isWeakStarScalarlyIntegrable_const _, isWeakStarScalarlyIntegrable_zero _,
    fun x η hη ↦ ?_⟩
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba)]
  · have hη0 : ∀ t ∉ Ioo a b, η t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη.2.2 hm)
    have hftc : ∫ t in Ioo a b, deriv η t = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hη.1.differentiable (by simp) t)
          (hη.deriv.1.continuous.intervalIntegrable _ _),
        hη0 b (by simp), hη0 a (by simp), sub_self]
    simp [integral_const_mul, hftc]

theorem HasWeakStarDerivOn.add (h₁ : HasWeakStarDerivOn a b f₁ f₁')
    (h₂ : HasWeakStarDerivOn a b f₂ f₂') : HasWeakStarDerivOn a b (f₁ + f₂) (f₁' + f₂') := by
  refine ⟨fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable h₁.1 x).add
      (integrableOn_eval_of_isWeakStarScalarlyIntegrable h₂.1 x),
    fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable h₁.2.1 x).add
      (integrableOn_eval_of_isWeakStarScalarlyIntegrable h₂.2.1 x), fun x η hη ↦ ?_⟩
  have hl : ∫ t in Ioo a b, (f₁ + f₂) t x * deriv η t =
      (∫ t in Ioo a b, f₁ t x * deriv η t) + ∫ t in Ioo a b, f₂ t x * deriv η t := by
    simpa [add_mul] using
      integral_add (integrableOn_eval_mul_of_isSmoothCompactSupportOn h₁.1 hη.deriv x)
        (integrableOn_eval_mul_of_isSmoothCompactSupportOn h₂.1 hη.deriv x)
  have hr : ∫ t in Ioo a b, (f₁' + f₂') t x * η t =
      (∫ t in Ioo a b, f₁' t x * η t) + ∫ t in Ioo a b, f₂' t x * η t := by
    simpa [add_mul] using
      integral_add (integrableOn_eval_mul_of_isSmoothCompactSupportOn h₁.2.1 hη x)
        (integrableOn_eval_mul_of_isSmoothCompactSupportOn h₂.2.1 hη x)
  rw [hl, hr, h₁.2.2 x η hη, h₂.2.2 x η hη, neg_add]

theorem HasWeakStarDerivOn.neg (h : HasWeakStarDerivOn a b f f') :
    HasWeakStarDerivOn a b (-f) (-f') := by
  refine ⟨fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable h.1 x).neg,
    fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable h.2.1 x).neg, fun x η hη ↦ ?_⟩
  have hl : ∫ t in Ioo a b, (-f) t x * deriv η t = -∫ t in Ioo a b, f t x * deriv η t := by
    simpa [neg_mul] using integral_neg (fun t ↦ f t x * deriv η t)
  have hr : ∫ t in Ioo a b, (-f') t x * η t = -∫ t in Ioo a b, f' t x * η t := by
    simpa [neg_mul] using integral_neg (fun t ↦ f' t x * η t)
  rw [hl, hr, h.2.2 x η hη]

theorem HasWeakStarDerivOn.const_smul (h : HasWeakStarDerivOn a b f f') (c : ℝ) :
    HasWeakStarDerivOn a b (fun t ↦ c • f t) (fun t ↦ c • f' t) := by
  refine ⟨fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable h.1 x).const_mul c,
    fun x ↦ (integrableOn_eval_of_isWeakStarScalarlyIntegrable h.2.1 x).const_mul c,
    fun x η hη ↦ ?_⟩
  have hl : ∫ t in Ioo a b, (c • f t) x * deriv η t = c * ∫ t in Ioo a b, f t x * deriv η t := by
    simpa [mul_assoc] using integral_const_mul c (fun t ↦ f t x * deriv η t)
  have hr : ∫ t in Ioo a b, (c • f' t) x * η t = c * ∫ t in Ioo a b, f' t x * η t := by
    simpa [mul_assoc] using integral_const_mul c (fun t ↦ f' t x * η t)
  rw [hl, hr, h.2.2 x η hη, mul_neg]

/-- Membership in the Gelfand–Sobolev space $W^{1,q}_{w*}(a, b; X^*)$: `f, f' ∈ L^q_{w*}(a, b; X^*)`
and `f'` is the Gelfand weak derivative of `f` on `(a, b)`. -/
def MemWeakStarSobolevOn (a b : ℝ) (q : ℝ≥0∞) (f f' : ℝ → StrongDual ℝ X) : Prop :=
  MemWeakStarLpOn a b q f ∧ MemWeakStarLpOn a b q f' ∧ HasWeakStarDerivOn a b f f'

@[simp, grind =] theorem memWeakStarSobolevOn_iff :
    MemWeakStarSobolevOn a b q f f' ↔
      MemWeakStarLpOn a b q f ∧ MemWeakStarLpOn a b q f' ∧ HasWeakStarDerivOn a b f f' := Iff.rfl

theorem MemWeakStarSobolevOn.memWeakStarLpOn (h : MemWeakStarSobolevOn a b q f f') :
    MemWeakStarLpOn a b q f := h.1

theorem MemWeakStarSobolevOn.deriv_memWeakStarLpOn (h : MemWeakStarSobolevOn a b q f f') :
    MemWeakStarLpOn a b q f' := h.2.1

theorem MemWeakStarSobolevOn.hasWeakStarDerivOn (h : MemWeakStarSobolevOn a b q f f') :
    HasWeakStarDerivOn a b f f' := h.2.2

theorem MemWeakStarSobolevOn.mono_exponent (h : MemWeakStarSobolevOn a b q₁ f f')
    (hq : q₂ ≤ q₁) : MemWeakStarSobolevOn a b q₂ f f' :=
  ⟨h.1.mono_exponent hq, h.2.1.mono_exponent hq, h.2.2⟩

theorem MemWeakStarSobolevOn.congr_weakStarAEEq
    (hf : WeakStarAEEq (volume.restrict (Ioo a b)) f₁ f₂)
    (hf' : WeakStarAEEq (volume.restrict (Ioo a b)) f₁' f₂')
    (h : MemWeakStarSobolevOn a b q f₁ f₁') : MemWeakStarSobolevOn a b q f₂ f₂' :=
  ⟨h.1.congr_weakStarAEEq hf, h.2.1.congr_weakStarAEEq hf', h.2.2.congr_weakStarAEEq hf hf'⟩

theorem memWeakStarSobolevOn_const (a b : ℝ) (q : ℝ≥0∞) (xStar : StrongDual ℝ X) :
    MemWeakStarSobolevOn a b q (fun _ ↦ xStar) 0 :=
  ⟨memWeakStarLpOn_const a b q xStar, memWeakStarLpOn_zero a b q,
    hasWeakStarDerivOn_const a b xStar⟩

theorem MemWeakStarSobolevOn.add (h₁ : MemWeakStarSobolevOn a b q f₁ f₁')
    (h₂ : MemWeakStarSobolevOn a b q f₂ f₂') :
    MemWeakStarSobolevOn a b q (f₁ + f₂) (f₁' + f₂') :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.add h₂.2.2⟩

theorem MemWeakStarSobolevOn.neg (h : MemWeakStarSobolevOn a b q f f') :
    MemWeakStarSobolevOn a b q (-f) (-f') := ⟨h.1.neg, h.2.1.neg, h.2.2.neg⟩

theorem MemWeakStarSobolevOn.const_smul (h : MemWeakStarSobolevOn a b q f f') (c : ℝ) :
    MemWeakStarSobolevOn a b q (fun t ↦ c • f t) (fun t ↦ c • f' t) :=
  ⟨h.1.const_smul c, h.2.1.const_smul c, h.2.2.const_smul c⟩

/-- Target-restricted Gelfand–Sobolev space $W^{1,q}_{w*}(a, b; Y, X^*)$: elements of
$W^{1,q}_{w*}(a, b; X^*)$ taking values in `Y ⊆ X*` almost everywhere on `(a, b)`. -/
def MemWeakStarSobolevTargetOn (a b : ℝ) (q : ℝ≥0∞) (Y : Set (StrongDual ℝ X))
    (f f' : ℝ → StrongDual ℝ X) : Prop :=
  MemWeakStarSobolevOn a b q f f' ∧ ∀ᵐ t ∂volume.restrict (Ioo a b), f t ∈ Y

@[simp, grind =] theorem memWeakStarSobolevTargetOn_iff {Y : Set (StrongDual ℝ X)} :
    MemWeakStarSobolevTargetOn a b q Y f f' ↔
      MemWeakStarSobolevOn a b q f f' ∧ ∀ᵐ t ∂volume.restrict (Ioo a b), f t ∈ Y := Iff.rfl

theorem MemWeakStarSobolevTargetOn.memWeakStarSobolevOn {Y : Set (StrongDual ℝ X)}
    (h : MemWeakStarSobolevTargetOn a b q Y f f') : MemWeakStarSobolevOn a b q f f' := h.1

theorem MemWeakStarSobolevTargetOn.ae_mem_target {Y : Set (StrongDual ℝ X)}
    (h : MemWeakStarSobolevTargetOn a b q Y f f') :
    ∀ᵐ t ∂volume.restrict (Ioo a b), f t ∈ Y := h.2

theorem MemWeakStarSobolevTargetOn.of_forall {Y : Set (StrongDual ℝ X)}
    (h : MemWeakStarSobolevOn a b q f f') (hY : ∀ t ∈ Ioo a b, f t ∈ Y) :
    MemWeakStarSobolevTargetOn a b q Y f f' :=
  ⟨h, ae_restrict_of_forall_mem measurableSet_Ioo hY⟩

theorem MemWeakStarSobolevTargetOn.mono_target {Y₁ Y₂ : Set (StrongDual ℝ X)}
    (h : MemWeakStarSobolevTargetOn a b q Y₁ f f') (hY : Y₁ ⊆ Y₂) :
    MemWeakStarSobolevTargetOn a b q Y₂ f f' := ⟨h.1, h.2.mono fun _ ht ↦ hY ht⟩

theorem MemWeakStarSobolevTargetOn.mono_exponent {Y : Set (StrongDual ℝ X)}
    (h : MemWeakStarSobolevTargetOn a b q₁ Y f f') (hq : q₂ ≤ q₁) :
    MemWeakStarSobolevTargetOn a b q₂ Y f f' := ⟨h.1.mono_exponent hq, h.2⟩

end WeakStarSobolev

/-! ### 2. Gelfand primitive, Hölder/AC continuity, Weak-$*$ FTC, and Weak-$*$ IBP -/

section WeakStarFTCAndIBP

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The Gelfand primitive of `f' : ℝ → StrongDual ℝ X` anchored at `(t₀, x₀)`. -/
def gelfandPrimitive (t₀ : ℝ) (x₀ : StrongDual ℝ X) (f' : ℝ → StrongDual ℝ X) (t : ℝ) :
    StrongDual ℝ X :=
  x₀ + if t₀ ≤ t then gelfandIntegralOn volume (Ioo t₀ t) f'
    else -gelfandIntegralOn volume (Ioo t t₀) f'

variable {a b t₀ t t₁ t₂ : ℝ} {q : ℝ≥0∞} {x₀ : StrongDual ℝ X} {f f' : ℝ → StrongDual ℝ X}

theorem gelfandPrimitive_def (t₀ : ℝ) (x₀ : StrongDual ℝ X) (f' : ℝ → StrongDual ℝ X) (t : ℝ) :
    gelfandPrimitive t₀ x₀ f' t =
      x₀ + if t₀ ≤ t then gelfandIntegralOn volume (Ioo t₀ t) f'
        else -gelfandIntegralOn volume (Ioo t t₀) f' := rfl

@[simp, grind =] theorem gelfandPrimitive_self (t₀ : ℝ) (x₀ : StrongDual ℝ X)
    (f' : ℝ → StrongDual ℝ X) : gelfandPrimitive t₀ x₀ f' t₀ = x₀ := by
  simp [gelfandPrimitive_def]

/-- Evaluating `gelfandPrimitive t₀ x₀ f' t` at `x : X` computes `x₀ x + ∫ s in t₀..t, f' s x`
whenever `t₀, t ∈ [a, b]` and `f'` is weak-$*$ scalarly integrable on `(a, b)`. -/
theorem gelfandPrimitive_apply_eq_intervalIntegral
    (hf' : IsWeakStarScalarlyIntegrable (fun s ↦ StrongDual.toWeakDual (f' s))
      (volume.restrict (Ioo a b)))
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (x : X) :
    gelfandPrimitive t₀ x₀ f' t x = x₀ x + ∫ s in t₀..t, f' s x := by
  rw [gelfandPrimitive_def, FunLike.coe_add, Pi.add_apply]
  congr 1
  split_ifs with hle
  · rw [gelfandIntegralOn_apply (isWeakStarScalarlyIntegrable_mono_set hf'
        (Ioo_subset_Ioo ht₀.1 ht.2)) x,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  · have hlt : t ≤ t₀ := (not_le.mp hle).le
    rw [FunLike.coe_neg, Pi.neg_apply,
      gelfandIntegralOn_apply (isWeakStarScalarlyIntegrable_mono_set hf'
        (Ioo_subset_Ioo ht.1 ht₀.2)) x,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt,
      intervalIntegral.integral_symm, neg_neg]

/-- Increment formula for `gelfandPrimitive`: for `t₁ ≤ t₂` in `[a, b]`,
`gelfandPrimitive t₀ x₀ f' t₂ - gelfandPrimitive t₀ x₀ f' t₁` equals
`gelfandIntegralOn volume (Ioo t₁ t₂) f'`. -/
theorem gelfandPrimitive_sub_eq
    (hf' : IsWeakStarScalarlyIntegrable (fun s ↦ StrongDual.toWeakDual (f' s))
      (volume.restrict (Ioo a b)))
    (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (h12 : t₁ ≤ t₂) :
    gelfandPrimitive t₀ x₀ f' t₂ - gelfandPrimitive t₀ x₀ f' t₁ =
      gelfandIntegralOn volume (Ioo t₁ t₂) f' := by
  have hsub : Ioo t₁ t₂ ⊆ Ioo a b := Ioo_subset_Ioo ht₁.1 ht₂.2
  ext x
  rw [FunLike.coe_sub, Pi.sub_apply,
    gelfandPrimitive_apply_eq_intervalIntegral hf' ht₀ ht₂ x,
    gelfandPrimitive_apply_eq_intervalIntegral hf' ht₀ ht₁ x,
    gelfandIntegralOn_apply (isWeakStarScalarlyIntegrable_mono_set hf' hsub) x,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h12]
  have hint_t₀_t₁ : IntervalIntegrable (fun s ↦ f' s x) volume t₀ t₁ := by
    rcases le_total t₀ t₁ with h | h
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le h).mpr
        ((integrableOn_eval_of_isWeakStarScalarlyIntegrable hf' x).mono_set
          (Ioo_subset_Ioo ht₀.1 ht₁.2))
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h).mpr
        ((integrableOn_eval_of_isWeakStarScalarlyIntegrable hf' x).mono_set
          (Ioo_subset_Ioo ht₁.1 ht₀.2))).symm
  have hint_t₁_t₂ : IntervalIntegrable (fun s ↦ f' s x) volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h12).mpr
      ((integrableOn_eval_of_isWeakStarScalarlyIntegrable hf' x).mono_set hsub)
  linarith [intervalIntegral.integral_add_adjacent_intervals hint_t₀_t₁ hint_t₁_t₂]

/-- Symmetric norm bound for `gelfandPrimitive` under a scalar integrable majorant `g`. -/
theorem norm_gelfandPrimitive_sub_le_integral
    (hf' : IsWeakStarScalarlyIntegrable (fun s ↦ StrongDual.toWeakDual (f' s))
      (volume.restrict (Ioo a b)))
    {g : ℝ → ℝ} (hg_nn : ∀ᵐ s ∂volume.restrict (Ioo a b), 0 ≤ g s)
    (hg_int : IntegrableOn g (Ioo a b) volume)
    (hdom : ∀ x : X, ∀ᵐ s ∂volume.restrict (Ioo a b), |f' s x| ≤ g s * ‖x‖)
    (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    ‖gelfandPrimitive t₀ x₀ f' t₂ - gelfandPrimitive t₀ x₀ f' t₁‖ ≤
      ∫ s in Ioo (min t₁ t₂) (max t₁ t₂), g s := by
  have hsub : Ioo (min t₁ t₂) (max t₁ t₂) ⊆ Ioo a b :=
    Ioo_subset_Ioo (le_min ht₁.1 ht₂.1) (max_le ht₁.2 ht₂.2)
  have hrest : ∀ {P : ℝ → Prop}, (∀ᵐ s ∂volume.restrict (Ioo a b), P s) →
      ∀ᵐ s ∂volume.restrict (Ioo (min t₁ t₂) (max t₁ t₂)), P s := fun hP ↦
    ae_mono (Measure.restrict_mono hsub le_rfl) hP
  have hbound : ‖gelfandIntegralOn volume (Ioo (min t₁ t₂) (max t₁ t₂)) f'‖ ≤
      ∫ s in Ioo (min t₁ t₂) (max t₁ t₂), g s :=
    norm_gelfandIntegralOn_le_integral_majorant (isWeakStarScalarlyIntegrable_mono_set hf' hsub)
      (hrest hg_nn) (hg_int.mono_set hsub) (fun x ↦ hrest (hdom x))
  rcases le_total t₁ t₂ with h12 | h21
  · rw [min_eq_left h12, max_eq_right h12] at hbound ⊢
    rwa [gelfandPrimitive_sub_eq hf' ht₀ ht₁ ht₂ h12]
  · rw [min_eq_right h21, max_eq_left h21] at hbound ⊢
    rw [norm_sub_rev, gelfandPrimitive_sub_eq hf' ht₀ ht₂ ht₁ h21]
    exact hbound

/-- Hölder continuity exponent `1 - 1 / q.toReal` as an `ℝ≥0` for `1 ≤ q ≤ ∞`
(equals `0` at `q = 1`, `1 - 1/q` for `1 < q < ∞`, and `1` at `q = ∞`). -/
def weakStarHolderExp (q : ℝ≥0∞) : ℝ≥0 :=
  Real.toNNReal (1 - 1 / q.toReal)

theorem coe_weakStarHolderExp (hq : 1 ≤ q) : (weakStarHolderExp q : ℝ) = 1 - 1 / q.toReal := by
  refine Real.coe_toNNReal _ ?_
  by_cases htop : q = ⊤
  · simp [htop]
  · have h1 : (1 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq
    rw [sub_nonneg, div_le_one (by linarith)]; exact h1

/-- Quantitative Hölder estimate for `gelfandPrimitive` under a scalar $L^q$ majorant `g`
(`1 ≤ q ≤ ∞`, uniformly covering $L^1$, $1 < q < \infty$, and Lipschitz $q = \infty$). -/
theorem norm_gelfandPrimitive_sub_le_eLpNorm (hq : 1 ≤ q)
    (hf' : IsWeakStarScalarlyIntegrable (fun s ↦ StrongDual.toWeakDual (f' s))
      (volume.restrict (Ioo a b)))
    {g : ℝ → ℝ} (hg : IsWeakStarLqMajorant a b q f' g)
    (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    ‖gelfandPrimitive t₀ x₀ f' t₂ - gelfandPrimitive t₀ x₀ f' t₁‖ ≤
      (eLpNorm g q (volume.restrict (Ioo a b))).toReal * |t₂ - t₁| ^ (1 - 1 / q.toReal) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg_int : IntegrableOn g (Ioo a b) volume :=
    memLp_one_iff_integrable.mp (hg.memLp.mono_exponent hq)
  set u := min t₁ t₂; set v := max t₁ t₂
  have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo (le_min ht₁.1 ht₂.1) (max_le ht₁.2 ht₂.2)
  have hlen : v - u = |t₂ - t₁| := by
    rcases le_total t₁ t₂ with h | h
    · simp [u, v, h, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [u, v, h, abs_of_nonpos (sub_nonpos.mpr h)]
  have h1 := norm_gelfandPrimitive_sub_le_integral hf' hg.ae_nonneg hg_int hg.ae_abs_le
    ht₀ ht₁ ht₂ (x₀ := x₀)
  have hg_uv : AEStronglyMeasurable g (volume.restrict (Ioo u v)) :=
    hg.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have heLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hg_uv
  have hexp_nn : 0 ≤ 1 - 1 / q.toReal := by
    rw [← coe_weakStarHolderExp hq]; exact (weakStarHolderExp q).2
  have hrhs_le : eLpNorm g 1 (volume.restrict (Ioo u v)) ≤
      eLpNorm g q (volume.restrict (Ioo a b)) *
        ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / q.toReal)) := by
    have hvol : (volume.restrict (Ioo u v)) Set.univ = ENNReal.ofReal |t₂ - t₁| := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, hlen]
    rw [hvol, ENNReal.toReal_one, div_one,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hexp_nn] at heLp
    exact heLp.trans
      (mul_le_mul_left (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)) _)
  have hint_eq : ∫ s in Ioo u v, g s = (eLpNorm g 1 (volume.restrict (Ioo u v))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm hg_uv]
    · have hnn_uv : ∀ᵐ s ∂volume.restrict (Ioo u v), 0 ≤ g s :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hg.ae_nonneg
      exact integral_congr_ae (hnn_uv.mono fun s hs ↦ by
        change g s = ‖g s‖; rw [Real.norm_eq_abs, abs_of_nonneg hs])
    · exact hg_uv
  have hfin_rhs : eLpNorm g q (volume.restrict (Ioo a b)) *
      ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / q.toReal)) ≠ ⊤ :=
    ENNReal.mul_ne_top hg.memLp.eLpNorm_ne_top ENNReal.ofReal_ne_top
  refine h1.trans ?_
  rw [hint_eq]
  have h2 := ENNReal.toReal_mono hfin_rhs hrhs_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] at h2

/-- **Hölder regularity of the Gelfand primitive**: if `f' ∈ L^q_{w*}(a, b; X*)` (`1 ≤ q ≤ ∞`),
then `gelfandPrimitive t₀ x₀ f'` is `HolderOnWith` on `[a, b]` with exponent `1 - 1 / q`
(in particular Lipschitz when `q = ⊤`). -/
theorem holderOnWith_gelfandPrimitive (hq : 1 ≤ q) (hf' : MemWeakStarLpOn a b q f')
    (ht₀ : t₀ ∈ Icc a b) :
    ∃ C : ℝ≥0, HolderOnWith C (weakStarHolderExp q) (gelfandPrimitive t₀ x₀ f') (Icc a b) := by
  obtain ⟨g, hg⟩ := hf'.exists_majorant
  let C : ℝ≥0 := Real.toNNReal (eLpNorm g q (volume.restrict (Ioo a b))).toReal
  refine ⟨C, fun t₂ ht₂ t₁ ht₁ ↦ ?_⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal (eLpNorm g q (volume.restrict (Ioo a b))).toReal := by
    simp [C, ENNReal.ofReal]
  have hrpow : ENNReal.ofReal |t₂ - t₁| ^ (weakStarHolderExp q : ℝ) =
      ENNReal.ofReal (|t₂ - t₁| ^ (weakStarHolderExp q : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (weakStarHolderExp q).2
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, hC, hrpow,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal <| by
    simpa [coe_weakStarHolderExp hq] using
      norm_gelfandPrimitive_sub_le_eLpNorm hq hf'.isWeakStarScalarlyIntegrable hg
        ht₀ ht₁ ht₂ (x₀ := x₀)

/-- **Absolute continuity of the Gelfand primitive** for every `1 ≤ q ≤ ∞` (including `q = 1`):
given `ε > 0`, there is `δ > 0` such that the sum of norm increments over any finite collection
of pairwise disjoint open subintervals `(u_i, v_i) ⊆ [a, b]` of total length `< δ` is `< ε`. -/
theorem absContinuous_gelfandPrimitive (hq : 1 ≤ q) (hf' : MemWeakStarLpOn a b q f')
    (ht₀ : t₀ ∈ Icc a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ {ι : Type*} (s : Finset ι) (u v : ι → ℝ),
      (∀ i ∈ s, u i ∈ Icc a b ∧ v i ∈ Icc a b ∧ u i ≤ v i) →
      (s : Set ι).PairwiseDisjoint (fun i ↦ Ioo (u i) (v i)) →
      ∑ i ∈ s, (v i - u i) < δ →
      ∑ i ∈ s, ‖gelfandPrimitive t₀ x₀ f' (v i) - gelfandPrimitive t₀ x₀ f' (u i)‖ < ε := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨g, hg⟩ := hf'.exists_majorant
  have hg_int : IntegrableOn g (Ioo a b) volume :=
    memLp_one_iff_integrable.mp (hg.memLp.mono_exponent hq)
  intro ε hε
  have htend := hg_int.tendsto_setIntegral_nhds_zero (s := id)
    (l := Filter.comap (volume.restrict (Ioo a b)) (𝓝 0)) tendsto_comap
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp htend ε hε)
  obtain ⟨δ_e, hδ_pos, hδ_sub⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hU_nhds
  set δ : ℝ := if δ_e = ⊤ then 1 else δ_e.toReal
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hδ_pos.ne' htop
  refine ⟨δ, hδ, fun s u v huv hdisj hlen ↦ ?_⟩
  have hsub : (⋃ i ∈ s, Ioo (u i) (v i)) ⊆ Ioo a b :=
    iUnion₂_subset fun i hi ↦ Ioo_subset_Ioo (huv i hi).1.1 (huv i hi).2.1.2
  have hmeas_E : MeasurableSet (⋃ i ∈ s, Ioo (u i) (v i)) :=
    Finset.measurableSet_biUnion s fun _ _ ↦ measurableSet_Ioo
  have hle_sum : ∑ i ∈ s, ‖gelfandPrimitive t₀ x₀ f' (v i) - gelfandPrimitive t₀ x₀ f' (u i)‖ ≤
      ∫ r in ⋃ i ∈ s, Ioo (u i) (v i), g r := by
    calc ∑ i ∈ s, ‖gelfandPrimitive t₀ x₀ f' (v i) - gelfandPrimitive t₀ x₀ f' (u i)‖
        ≤ ∑ i ∈ s, ∫ r in Ioo (u i) (v i), g r := Finset.sum_le_sum fun i hi ↦ by
          obtain ⟨hui, hvi, huv_le⟩ := huv i hi
          simpa [min_eq_left huv_le, max_eq_right huv_le] using
            norm_gelfandPrimitive_sub_le_integral hf'.isWeakStarScalarlyIntegrable hg.ae_nonneg
              hg_int hg.ae_abs_le ht₀ hui hvi (x₀ := x₀)
      _ = ∫ r in ⋃ i ∈ s, Ioo (u i) (v i), g r := by
          rw [integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioo) hdisj
            (fun i hi ↦ hg_int.mono_set (Ioo_subset_Ioo (huv i hi).1.1 (huv i hi).2.1.2))]
  have hmeas_lt : (volume.restrict (Ioo a b)) (⋃ i ∈ s, Ioo (u i) (v i)) < δ_e := by
    rw [Measure.restrict_apply hmeas_E, inter_eq_left.mpr hsub,
      measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
    have hsum_vol : ∑ i ∈ s, volume (Ioo (u i) (v i)) = ENNReal.ofReal (∑ i ∈ s, (v i - u i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ sub_nonneg.mpr (huv i hi).2.2]
      exact Finset.sum_congr rfl fun _ _ ↦ Real.volume_Ioo
    rw [hsum_vol]; dsimp [δ] at hlen; split_ifs at hlen with htop
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · exact ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hδ_pos.ne' htop)).mpr hlen).trans_eq
        (ENNReal.ofReal_toReal htop)
  have hlt : |∫ r in ⋃ i ∈ s, Ioo (u i) (v i), g r| < ε := by
    have hmem : (⋃ i ∈ s, Ioo (u i) (v i)) ∈
        volume.restrict (Ioo a b) ⁻¹' U := hδ_sub hmeas_lt
    have hdist : |∫ r in ⋃ i ∈ s, Ioo (u i) (v i), g r ∂volume.restrict (Ioo a b)| < ε := by
      simpa [Real.dist_eq, sub_zero, id_eq] using hU_sub hmem
    rwa [Measure.restrict_restrict hmeas_E, inter_eq_left.mpr hsub] at hdist
  exact (hle_sum.trans (le_abs_self _)).trans_lt hlt

/-- Continuity of `gelfandPrimitive` on `[a, b]` for all `1 ≤ q ≤ ∞`. -/
theorem continuousOn_gelfandPrimitive (hq : 1 ≤ q) (hf' : MemWeakStarLpOn a b q f')
    (ht₀ : t₀ ∈ Icc a b) : ContinuousOn (gelfandPrimitive t₀ x₀ f') (Icc a b) := by
  refine Metric.continuousOn_iff.mpr fun t₁ ht₁ ε hε ↦ ?_
  obtain ⟨δ, hδ, hAC⟩ := absContinuous_gelfandPrimitive hq hf' ht₀ (x₀ := x₀) ε hε
  refine ⟨δ, hδ, fun t₂ ht₂ hdist ↦ ?_⟩
  rw [dist_eq_norm]
  rcases le_total t₁ t₂ with h12 | h21
  · simpa using hAC ({()} : Finset Unit) (fun _ ↦ t₁) (fun _ ↦ t₂)
      (fun _ _ ↦ ⟨ht₁, ht₂, h12⟩) (by simp [Set.PairwiseDisjoint, Set.Pairwise])
      (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h12)] using hdist)
  · simpa [norm_sub_rev] using hAC ({()} : Finset Unit) (fun _ ↦ t₂) (fun _ ↦ t₁)
      (fun _ _ ↦ ⟨ht₂, ht₁, h21⟩) (by simp [Set.PairwiseDisjoint, Set.Pairwise])
      (by simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h21), neg_sub] using hdist)

private lemma integral_primitive_mul_deriv_eq_neg {a b : ℝ} {h η : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo a b) volume) (hη : IsSmoothCompactSupportOn η (Ioo a b)) :
    ∫ t in Ioo a b, (∫ s in a..t, h s) * deriv η t = -∫ s in Ioo a b, h s * η s := by
  set μ := volume.restrict (Ioo a b)
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hT : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst
  have hprod : Integrable
      (Function.uncurry fun t s ↦ T.indicator (fun p : ℝ × ℝ ↦ h p.2 * deriv η p.1) (t, s))
      (μ.prod μ) := by
    have hη_int : Integrable (deriv η) μ :=
      (hη.deriv.1.continuous.integrable_of_hasCompactSupport hη.deriv.2.1).integrableOn
    have hp : Integrable (fun p : ℝ × ℝ ↦ h p.2 * deriv η p.1) (μ.prod μ) := by
      simpa [mul_comm] using hη_int.mul_prod hh
    exact hp.indicator hT
  have hswap := integral_integral_swap hprod
  have hlhs : ∫ t in Ioo a b, ∫ s in Ioo a b,
      T.indicator (fun p : ℝ × ℝ ↦ h p.2 * deriv η p.1) (t, s) =
      ∫ t in Ioo a b, (∫ s in a..t, h s) * deriv η t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hind : (fun s ↦ T.indicator (fun p : ℝ × ℝ ↦ h p.2 * deriv η p.1) (t, s)) =
        (Iio t).indicator (fun s ↦ h s * deriv η t) := by
      funext s; by_cases hst : s < t <;> simp [T, hst]
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right ht.2.le,
      integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
  have hη0 : ∀ t ∉ Ioo a b, η t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη.2.2 hm)
  have hrhs : ∫ s in Ioo a b, ∫ t in Ioo a b,
      T.indicator (fun p : ℝ × ℝ ↦ h p.2 * deriv η p.1) (t, s) =
      -∫ s in Ioo a b, h s * η s := by
    have hinner : ∫ s in Ioo a b, ∫ t in Ioo a b,
        T.indicator (fun p : ℝ × ℝ ↦ h p.2 * deriv η p.1) (t, s) =
        ∫ s in Ioo a b, h s * (-η s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hind : (fun t ↦ T.indicator (fun p : ℝ × ℝ ↦ h p.2 * deriv η p.1) (t, s)) =
          (Ioi s).indicator (fun t ↦ h s * deriv η t) := by
        funext t; by_cases hst : s < t <;> simp [T, hst]
      rw [hind, setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, max_eq_right hs.1.le,
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hη.1.differentiable (by simp) t)
          (hη.deriv.1.continuous.intervalIntegrable _ _),
        hη0 b (by simp), zero_sub]
    rw [hinner]; simpa [mul_neg] using integral_neg (fun s ↦ h s * η s)
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- **Weak-$*$ Fundamental Theorem of Calculus (existence & uniqueness of initial value)**:
if `HasWeakStarDerivOn a b f f'` with `a < b`, then there exists a unique `x₀ : StrongDual ℝ X`
such that `barf := gelfandPrimitive a x₀ f'` satisfies
`WeakStarAEEq (volume.restrict (Ioo a b)) f barf` and
`barf t₂ - barf t₁ = gelfandIntegralOn volume (Ioo t₁ t₂) f'` for all `t₁ ≤ t₂` in `[a, b]`. -/
theorem existsUnique_initial_of_hasWeakStarDerivOn (hab : a < b)
    (h : HasWeakStarDerivOn a b f f') :
    ∃! x₀ : StrongDual ℝ X,
      WeakStarAEEq (volume.restrict (Ioo a b)) f (gelfandPrimitive a x₀ f') ∧
      ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ →
        gelfandPrimitive a x₀ f' t₂ - gelfandPrimitive a x₀ f' t₁ =
          gelfandIntegralOn volume (Ioo t₁ t₂) f' := by
  let F : ℝ → StrongDual ℝ X := gelfandPrimitive a 0 f'
  have hF_ws : IsWeakStarScalarlyIntegrable (fun t ↦ StrongDual.toWeakDual (F t))
      (volume.restrict (Ioo a b)) := fun x ↦ by
    have hint_uIcc : IntegrableOn (fun s ↦ f' s x) (uIcc a b) volume := by
      rw [uIcc_of_le hab.le]
      exact (integrableOn_Icc_iff_integrableOn_Ioo).mpr
        (integrableOn_eval_of_isWeakStarScalarlyIntegrable h.2.1 x)
    have hcont : ContinuousOn (fun t ↦ ∫ s in a..t, f' s x) (Icc a b) := by
      simpa [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioo
    simpa [F] using (gelfandPrimitive_apply_eq_intervalIntegral h.2.1
      (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht) x (x₀ := 0)).symm
  let x₀ : StrongDual ℝ X :=
    (b - a)⁻¹ • (gelfandIntegralOn volume (Ioo a b) f - gelfandIntegralOn volume (Ioo a b) F)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hae : WeakStarAEEq (volume.restrict (Ioo a b)) f (gelfandPrimitive a x₀ f') := fun x ↦ by
    have hdiff_loc : LocallyIntegrableOn (fun t ↦ f t x - F t x) (Ioo a b) volume :=
      ((integrableOn_eval_of_isWeakStarScalarlyIntegrable h.1 x).sub
        (integrableOn_eval_of_isWeakStarScalarlyIntegrable hF_ws x)).locallyIntegrableOn
    have hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
        ∫ t, deriv ψ t • (f t x - F t x) = 0 := fun ψ hψ hψs ↦ by
      have htest : IsSmoothCompactSupportOn ψ (Ioo a b) :=
        ⟨hψ, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport ψ).trans (hψs.trans Ioo_subset_Icc_self)), hψs⟩
      have hset : ∫ t, deriv ψ t • (f t x - F t x) =
          ∫ t in Ioo a b, (f t x - F t x) * deriv ψ t := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (htest.deriv.2.2 hm), zero_smul]]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [mul_comm]
      rw [hset]
      have hsub : ∫ t in Ioo a b, (f t x - F t x) * deriv ψ t =
          (∫ t in Ioo a b, f t x * deriv ψ t) - ∫ t in Ioo a b, F t x * deriv ψ t := by
        simpa [sub_mul] using
          integral_sub (integrableOn_eval_mul_of_isSmoothCompactSupportOn h.1 htest.deriv x)
            (integrableOn_eval_mul_of_isSmoothCompactSupportOn hF_ws htest.deriv x)
      have hF_eq : ∫ t in Ioo a b, F t x * deriv ψ t =
          ∫ t in Ioo a b, (∫ s in a..t, f' s x) * deriv ψ t :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [show F t x = ∫ s in a..t, f' s x by
            simpa [F] using gelfandPrimitive_apply_eq_intervalIntegral h.2.1
              (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht) x (x₀ := 0)]
      rw [hsub, h.2.2 x ψ htest, hF_eq,
        integral_primitive_mul_deriv_eq_neg
          (integrableOn_eval_of_isWeakStarScalarlyIntegrable h.2.1 x) htest, sub_self]
    obtain ⟨c, hc⟩ := hdiff_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hzero
    have hcx : x₀ x = c := by
      have hint_eq : ∫ t in Ioo a b, (f t x - F t x) = (b - a) * c := by
        rw [integral_congr_ae hc, setIntegral_const, smul_eq_mul, measureReal_def,
          Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
      calc x₀ x = (b - a)⁻¹ * ((∫ t in Ioo a b, f t x) - ∫ t in Ioo a b, F t x) := by
            simp [x₀, gelfandIntegralOn_apply h.1 x, gelfandIntegralOn_apply hF_ws x]
        _ = (b - a)⁻¹ * ∫ t in Ioo a b, (f t x - F t x) := by
            rw [← integral_sub (integrableOn_eval_of_isWeakStarScalarlyIntegrable h.1 x)
              (integrableOn_eval_of_isWeakStarScalarlyIntegrable hF_ws x)]
        _ = c := by rw [hint_eq, inv_mul_cancel_left₀ hba_pos.ne' c]
    filter_upwards [hc] with t ht
    have hprim : gelfandPrimitive a x₀ f' t x = x₀ x + F t x := by simp [F, gelfandPrimitive_def]
    rw [hprim, hcx]; linarith
  refine ⟨x₀, ⟨hae, fun t₁ ht₁ t₂ ht₂ h12 ↦
    gelfandPrimitive_sub_eq h.2.1 (left_mem_Icc.mpr hab.le) ht₁ ht₂ h12⟩, ?_⟩
  rintro x₁ ⟨hx₁, -⟩
  ext x
  have hconst : (fun _ : ℝ ↦ x₁ x) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ x₀ x := by
    filter_upwards [(hx₁ x).symm.trans (hae x)] with t ht
    have h1 : gelfandPrimitive a x₁ f' t x = x₁ x + F t x := by simp [F, gelfandPrimitive_def]
    have h0 : gelfandPrimitive a x₀ f' t x = x₀ x + F t x := by simp [F, gelfandPrimitive_def]
    linarith
  have hvol : volume (Ioo a b) ≠ 0 := by rw [Real.volume_Ioo]; simp [hab]
  obtain ⟨_, _, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol hconst
  exact ht

/-- **Weak-$*$ Fundamental Theorem of Calculus** for $W^{1,q}_{w*}(a, b; X^*)$ (`1 ≤ q ≤ ∞`):
there exists `x₀ : StrongDual ℝ X` such that `barf := gelfandPrimitive a x₀ f'` is continuous
on `[a, b]`, agrees weak-$*$ a.e. with `f` on `(a, b)`, and satisfies the FTC increment formula. -/
theorem exists_continuous_rep_of_memWeakStarSobolevOn (hab : a < b) (hq : 1 ≤ q)
    (h : MemWeakStarSobolevOn a b q f f') :
    ∃ x₀ : StrongDual ℝ X,
      let barf := gelfandPrimitive a x₀ f'
      ContinuousOn barf (Icc a b) ∧
      WeakStarAEEq (volume.restrict (Ioo a b)) f barf ∧
      ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ →
        barf t₂ - barf t₁ = gelfandIntegralOn volume (Ioo t₁ t₂) f' := by
  obtain ⟨x₀, ⟨hae, hinc⟩, _⟩ := existsUnique_initial_of_hasWeakStarDerivOn hab h.2.2
  exact ⟨x₀, continuousOn_gelfandPrimitive hq h.2.1 (left_mem_Icc.mpr hab.le), hae, hinc⟩

/-- **Weak-$*$ Integration by Parts**: for `f' ∈ L^q_{w*}(a, b; X^*)` (`1 ≤ q ≤ ∞`),
`WeakStarAEEq (volume.restrict (Ioo a b)) f (gelfandPrimitive a x₀ f')`, and any Bochner $W^{1,1}$
curve `α` on `[t₁, t₂] ⊆ [a, b]` represented by `α t = α t₁ + ∫ s in t₁..t, α' s`,
`∫ t in t₁..t₂, f' t (α t) = barf t₂ (α t₂) - barf t₁ (α t₁) - ∫ t in t₁..t₂, f t (α' t)`. -/
theorem weakStar_integral_by_parts (hq : 1 ≤ q)
    (hf' : MemWeakStarLpOn a b q f')
    (hfb : WeakStarAEEq (volume.restrict (Ioo a b)) f (gelfandPrimitive a x₀ f'))
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (h12 : t₁ ≤ t₂)
    {α α' : ℝ → X} (hα'_int : IntegrableOn α' (Ioo t₁ t₂) volume)
    (hα_eq : ∀ t ∈ Icc t₁ t₂, α t = α t₁ + ∫ s in t₁..t, α' s) :
    ∫ t in t₁..t₂, f' t (α t) =
      gelfandPrimitive a x₀ f' t₂ (α t₂) - gelfandPrimitive a x₀ f' t₁ (α t₁) -
        ∫ t in t₁..t₂, f t (α' t) := by
  set barf := gelfandPrimitive a x₀ f'
  set μ := volume.restrict (Ioo t₁ t₂)
  have hsub : Ioo t₁ t₂ ⊆ Ioo a b := Ioo_subset_Ioo ht₁.1 ht₂.2
  have hhab : a ≤ b := ht₁.1.trans (h12.trans ht₂.2)
  have hfin_ab : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨g', hg'⟩ := hf'.exists_majorant
  have hg'_int : IntegrableOn g' (Ioo a b) volume :=
    memLp_one_iff_integrable.mp (hg'.memLp.mono_exponent hq)
  obtain ⟨s_seq, hs_seq⟩ := exists_seq_simpleFunc_tendsto_ae hα'_int.aestronglyMeasurable
  have hjoint_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f' p.1 (α' p.2)) (μ.prod μ) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n (p : ℝ × ℝ) ↦ f' p.1 (s_seq n p.2)) (fun n ↦ ?_) ?_
    · have hsum : (fun p : ℝ × ℝ ↦ f' p.1 (s_seq n p.2)) =
          fun p ↦ ∑ x ∈ (s_seq n).range,
            ((Set.univ : Set ℝ) ×ˢ (s_seq n ⁻¹' {x})).indicator (fun p : ℝ × ℝ ↦ f' p.1 x) p := by
        funext p
        rw [Finset.sum_eq_single (s_seq n p.2)
          (fun x _ hxp ↦ by rw [indicator_of_notMem]; simpa using Ne.symm hxp)
          (fun hmem ↦ (hmem ((s_seq n).mem_range_self p.2)).elim)]
        simp
      rw [hsum]
      refine Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦ ?_
      have hx_int :=
        (integrableOn_eval_of_isWeakStarScalarlyIntegrable
          hf'.isWeakStarScalarlyIntegrable x).mono_set hsub
      exact (hx_int.aestronglyMeasurable.comp_fst).indicator
        (MeasurableSet.univ.prod ((s_seq n).measurableSet_fiber x))
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs_seq] with p hp
      exact ((f' p.1).continuous.tendsto (α' p.2)).comp hp
  have hjoint_dom : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), ‖f' p.1 (α' p.2)‖ ≤ g' p.1 * ‖α' p.2‖ := by
    have hsn : ∀ n : ℕ, ∀ᵐ t ∂μ, ∀ x ∈ (s_seq n).range, |f' t x| ≤ g' t * ‖x‖ := fun n ↦
      (ae_ball_iff (s_seq n).range.countable_toSet).mpr fun x _ ↦
        ae_mono (Measure.restrict_mono hsub le_rfl) (hg'.ae_abs_le x)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr hsn),
      Measure.quasiMeasurePreserving_snd.ae hs_seq] with p hp1 hp2
    rw [Real.norm_eq_abs]
    exact le_of_tendsto_of_tendsto'
      (continuous_abs.continuousAt.tendsto.comp (((f' p.1).continuous.tendsto (α' p.2)).comp hp2))
      (tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp hp2))
      (fun n ↦ hp1 n (s_seq n p.2) ((s_seq n).mem_range_self p.2))
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hT : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst
  have hprod_ind : Integrable
      (Function.uncurry fun t s ↦ T.indicator (fun p : ℝ × ℝ ↦ f' p.1 (α' p.2)) (t, s))
      (μ.prod μ) :=
    (((hg'_int.mono_set hsub).mul_prod hα'_int.norm).mono' hjoint_meas hjoint_dom).indicator hT
  have hswap := integral_integral_swap hprod_ind
  have hlhs_inner : ∀ t ∈ Ioo t₁ t₂,
      ∫ s in Ioo t₁ t₂, T.indicator (fun p : ℝ × ℝ ↦ f' p.1 (α' p.2)) (t, s) =
        f' t (α t) - f' t (α t₁) := fun t ht ↦ by
    have hind : (fun s ↦ T.indicator (fun p : ℝ × ℝ ↦ f' p.1 (α' p.2)) (t, s)) =
        (Iio t).indicator (fun s ↦ f' t (α' s)) := by
      funext s; by_cases hst : s < t <;> simp [T, hst]
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right ht.2.le,
      (f' t).integral_comp_comm (hα'_int.mono_set (Ioo_subset_Ioo le_rfl ht.2.le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
      show ∫ s in t₁..t, α' s = α t - α t₁ from
        eq_sub_of_add_eq' (hα_eq t (Ioo_subset_Icc_self ht)).symm, map_sub]
  have hα_cont : ContinuousOn α (Icc t₁ t₂) := by
    have hint_uIcc : IntegrableOn α' (uIcc t₁ t₂) volume := by
      rw [uIcc_of_le h12]
      exact (integrableOn_Icc_iff_integrableOn_Ioo).mpr hα'_int
    have hprim_cont : ContinuousOn (fun t ↦ ∫ s in t₁..t, α' s) (Icc t₁ t₂) := by
      simpa [uIcc_of_le h12] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    exact (continuousOn_const.add hprim_cont).congr hα_eq
  have hf'α_int : IntegrableOn (fun t ↦ f' t (α t)) (Ioo t₁ t₂) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
    have hmeas_α : AEStronglyMeasurable α μ :=
      (hα_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hf'_meas : ∀ x : X, AEStronglyMeasurable (fun t ↦ f' t x) μ := fun x ↦
      ((integrableOn_eval_of_isWeakStarScalarlyIntegrable
        hf'.isWeakStarScalarlyIntegrable x).mono_set hsub).aestronglyMeasurable
    refine ((hg'_int.mono_set hsub).mul_const M).mono'
      (aestronglyMeasurable_eval_of_weakStar hf'_meas hmeas_α) ?_
    filter_upwards [ae_abs_eval_le_of_dom
        (fun x ↦ ae_mono (Measure.restrict_mono hsub le_rfl) (hg'.ae_abs_le x)) hmeas_α,
      ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub le_rfl) hg'.ae_nonneg] with t ht_le ht_mem htnn
    rw [Real.norm_eq_abs]
    exact ht_le.trans (mul_le_mul_of_nonneg_left (hM t (Ioo_subset_Icc_self ht_mem)) htnn)
  have hlhs : ∫ t in Ioo t₁ t₂, ∫ s in Ioo t₁ t₂,
      T.indicator (fun p : ℝ × ℝ ↦ f' p.1 (α' p.2)) (t, s) =
      (∫ t in Ioo t₁ t₂, f' t (α t)) - (barf t₂ (α t₁) - barf t₁ (α t₁)) := by
    have hf'_ws := hf'.isWeakStarScalarlyIntegrable
    have hα₁_int :=
      (integrableOn_eval_of_isWeakStarScalarlyIntegrable hf'_ws (α t₁)).mono_set hsub
    rw [setIntegral_congr_fun measurableSet_Ioo hlhs_inner,
      integral_sub hf'α_int hα₁_int,
      ← gelfandIntegralOn_apply (isWeakStarScalarlyIntegrable_mono_set hf'_ws hsub) (α t₁),
      ← gelfandPrimitive_sub_eq hf'_ws (left_mem_Icc.mpr hhab) ht₁ ht₂ h12,
      FunLike.coe_sub, Pi.sub_apply]
  have hrhs_inner : ∀ s ∈ Ioo t₁ t₂,
      ∫ t in Ioo t₁ t₂, T.indicator (fun p : ℝ × ℝ ↦ f' p.1 (α' p.2)) (t, s) =
        barf t₂ (α' s) - barf s (α' s) := fun s hs ↦ by
    have hind : (fun t ↦ T.indicator (fun p : ℝ × ℝ ↦ f' p.1 (α' p.2)) (t, s)) =
        (Ioi s).indicator (fun t ↦ f' t (α' s)) := by
      funext t; by_cases hst : s < t <;> simp [T, hst]
    have hsub_s : Ioo s t₂ ⊆ Ioo a b := Ioo_subset_Ioo (ht₁.1.trans hs.1.le) ht₂.2
    rw [hind, setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, max_eq_right hs.1.le,
      ← gelfandIntegralOn_apply
        (isWeakStarScalarlyIntegrable_mono_set hf'.isWeakStarScalarlyIntegrable hsub_s) (α' s),
      ← gelfandPrimitive_sub_eq hf'.isWeakStarScalarlyIntegrable (left_mem_Icc.mpr hhab)
        ⟨ht₁.1.trans hs.1.le, hs.2.le.trans ht₂.2⟩ ht₂ hs.2.le,
      FunLike.coe_sub, Pi.sub_apply]
  have hbarf_cont : ContinuousOn barf (Icc a b) :=
    continuousOn_gelfandPrimitive hq hf' (left_mem_Icc.mpr hhab)
  have hbarf_α'_int : IntegrableOn (fun s ↦ barf s (α' s)) (Ioo t₁ t₂) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hbarf_cont
    have hbarf_meas : ∀ x : X, AEStronglyMeasurable (fun s ↦ barf s x) μ := fun x ↦
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn
        (hbarf_cont.mono (hsub.trans Ioo_subset_Icc_self))).aestronglyMeasurable measurableSet_Ioo
    have hmeas : AEStronglyMeasurable (fun s ↦ barf s (α' s)) μ :=
      aestronglyMeasurable_eval_of_weakStar hbarf_meas hα'_int.aestronglyMeasurable
    refine (hα'_int.norm.const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hop : |barf s (α' s)| ≤ ‖barf s‖ * ‖α' s‖ := by
      simpa [Real.norm_eq_abs] using (barf s).le_opNorm (α' s)
    rw [Real.norm_eq_abs]
    exact hop.trans
      (mul_le_mul_of_nonneg_right (hM s (Ioo_subset_Icc_self (hsub hs))) (norm_nonneg _))
  have hrhs : ∫ s in Ioo t₁ t₂, ∫ t in Ioo t₁ t₂,
      T.indicator (fun p : ℝ × ℝ ↦ f' p.1 (α' p.2)) (t, s) =
      barf t₂ (α t₂) - barf t₂ (α t₁) - ∫ s in Ioo t₁ t₂, barf s (α' s) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hrhs_inner,
      integral_sub ((barf t₂).integrable_comp hα'_int) hbarf_α'_int,
      (barf t₂).integral_comp_comm hα'_int, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h12,
      show ∫ s in t₁..t₂, α' s = α t₂ - α t₁ from
        eq_sub_of_add_eq' (hα_eq t₂ (right_mem_Icc.mpr h12)).symm, map_sub]
  have heq := hlhs.symm.trans (hswap.trans hrhs)
  have hf_barf_eq : ∫ s in Ioo t₁ t₂, f s (α' s) = ∫ s in Ioo t₁ t₂, barf s (α' s) :=
    integral_congr_ae (WeakStarAEEq.eval_ae_eq
      (fun x ↦ ae_mono (Measure.restrict_mono hsub le_rfl) (hfb x)) hα'_int.aestronglyMeasurable)
  rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hf_barf_eq]
  linarith

/-- **Weak-$*$ Integration by Parts** for a pointwise differentiable test curve `α : ℝ → X` on
`[t₁, t₂] ⊆ [a, b]` with integrable derivative `α'`. -/
theorem weakStar_integral_by_parts_of_hasDerivAt (hq : 1 ≤ q)
    (hf' : MemWeakStarLpOn a b q f')
    (hfb : WeakStarAEEq (volume.restrict (Ioo a b)) f (gelfandPrimitive a x₀ f'))
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (h12 : t₁ ≤ t₂)
    {α α' : ℝ → X} (hderiv : ∀ t ∈ Icc t₁ t₂, HasDerivAt α (α' t) t)
    (hα'_int : IntegrableOn α' (Ioo t₁ t₂) volume) :
    ∫ t in t₁..t₂, f' t (α t) =
      gelfandPrimitive a x₀ f' t₂ (α t₂) - gelfandPrimitive a x₀ f' t₁ (α t₁) -
        ∫ t in t₁..t₂, f t (α' t) := by
  refine weakStar_integral_by_parts hq hf' hfb ht₁ ht₂ h12 hα'_int fun t ht ↦ ?_
  have hint : IntervalIntegrable α' volume t₁ t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (hα'_int.mono_set (Ioo_subset_Ioo le_rfl ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩) hint
  exact eq_add_of_sub_eq' hftc.symm

end WeakStarFTCAndIBP

/-! ### 3. Nontrivial positive and negative witnesses -/

section Witnesses

private lemma not_weakStarAEEq_zero_Ioo {f : ℝ → StrongDual ℝ ℝ}
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, f t 1 ≠ 0) :
    ¬WeakStarAEEq (volume.restrict (Ioo (0 : ℝ) 1)) f 0 := by
  intro h
  have hvol : volume (Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; simp
  obtain ⟨t, ht, h0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (h 1)
  exact hf t ht h0

/-- Positive `[Nontrivial]` witness for `MemWeakStarSobolevOn`: `f(t) = t • id_ℝ` with G-weak
derivative `f'(t) = id_ℝ` lies in $W^{1,q}_{w*}(0, 1; \mathbb{R}^*)$ for every `1 ≤ q ≤ ∞`. -/
theorem exists_memWeakStarSobolevOn_nontrivial (q : ℝ≥0∞) :
    ∃ f f' : ℝ → StrongDual ℝ ℝ,
      ¬WeakStarAEEq (volume.restrict (Ioo (0 : ℝ) 1)) f 0 ∧
      ¬WeakStarAEEq (volume.restrict (Ioo (0 : ℝ) 1)) f' 0 ∧
      MemWeakStarSobolevOn 0 1 q f f' := by
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → StrongDual ℝ ℝ := fun t ↦ t • idR
  let f' : ℝ → StrongDual ℝ ℝ := fun _ ↦ idR
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf_lp : MemWeakStarLpOn 0 1 q f := by
    refine ⟨fun x ↦ (continuous_id.mul continuous_const).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self,
      fun _ ↦ (1 : ℝ), ae_of_all _ fun _ ↦ zero_le_one, memLp_const 1, fun x ↦ ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [f, idR, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, one_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg x) (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩)
  have hwd : HasWeakStarDerivOn 0 1 f f' := by
    refine ⟨hf_lp.isWeakStarScalarlyIntegrable,
      (memWeakStarLpOn_const 0 1 q idR).isWeakStarScalarlyIntegrable, fun x η hη ↦ ?_⟩
    have hη0 : ∀ t ∉ Ioo (0 : ℝ) 1, η t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη.2.2 hm)
    have hderiv_mul : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ s * η s) (1 * η t + t * deriv η t) t := fun t _ ↦
      (hasDerivAt_id t).mul (hη.1.differentiable (by simp) t).hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_mul
      (((continuous_const.mul hη.1.continuous).add
        (continuous_id.mul hη.deriv.1.continuous)).intervalIntegrable 0 1)
    have hi_a : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * η t) (Ioo (0 : ℝ) 1) volume :=
      (continuous_const.mul hη.1.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_b : IntegrableOn (fun t : ℝ ↦ t * deriv η t) (Ioo (0 : ℝ) 1) volume :=
      (continuous_id.mul hη.deriv.1.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hη0 1 (by simp), hη0 0 (by simp), mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_add hi_a hi_b] at hftc
    have h1 : ∫ t in Ioo (0 : ℝ) 1, f t x * deriv η t =
        x * ∫ t in Ioo (0 : ℝ) 1, t * deriv η t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [f, idR]; ring
    have h2 : ∫ t in Ioo (0 : ℝ) 1, f' t x * η t = x * ∫ t in Ioo (0 : ℝ) 1, 1 * η t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [f', idR]
    rw [h1, h2, show ∫ t in Ioo (0 : ℝ) 1, t * deriv η t =
        -∫ t in Ioo (0 : ℝ) 1, (1 : ℝ) * η t by linarith, mul_neg]
  exact ⟨f, f', not_weakStarAEEq_zero_Ioo fun t ht ↦ by simp [f, idR, ht.1.ne'],
    not_weakStarAEEq_zero_Ioo fun _ _ ↦ by simp [f', idR],
    ⟨hf_lp, memWeakStarLpOn_const 0 1 q idR, hwd⟩⟩

/-- Negative `[Nontrivial]` witness for `MemWeakStarSobolevOn`: the Heaviside step function
`t ↦ 1_{[1/2, ∞)}(t) • id_ℝ` lies in $L^q_{w*}(0, 1; \mathbb{R}^*)$ yet admits no G-weak
derivative in $W^{1,q}_{w*}(0, 1; \mathbb{R}^*)$ for any `1 ≤ q ≤ ∞`. -/
theorem exists_not_memWeakStarSobolevOn_heaviside {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ f : ℝ → StrongDual ℝ ℝ,
      MemWeakStarLpOn 0 1 q f ∧ ∀ f' : ℝ → StrongDual ℝ ℝ, ¬MemWeakStarSobolevOn 0 1 q f f' := by
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → StrongDual ℝ ℝ := fun t ↦ (if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) • idR
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf_lp : MemWeakStarLpOn 0 1 q f := by
    refine ⟨fun x ↦ ?_, fun _ ↦ (1 : ℝ), ae_of_all _ fun _ ↦ zero_le_one, memLp_const 1,
      fun x ↦ ae_of_all _ fun t ↦ ?_⟩
    · refine Integrable.of_bound (Measurable.aestronglyMeasurable
        ((Measurable.ite measurableSet_Iio measurable_const measurable_const).mul measurable_const))
        |x| (ae_of_all _ fun t ↦ ?_)
      change |(if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) * x| ≤ |x|
      split_ifs <;> simp
    · change |(if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) * x| ≤ 1 * |x|
      split_ifs <;> simp
  refine ⟨f, hf_lp, fun f' hsob ↦ ?_⟩
  obtain ⟨x₀, hcont, hae, _⟩ := exists_continuous_rep_of_memWeakStarSobolevOn zero_lt_one hq hsob
  set barf := gelfandPrimitive 0 x₀ f'
  have hleft : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), barf t 1 = 0 := by
    have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl (by norm_num)
    have hae_l : (fun t ↦ barf t 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hae 1).symm,
        ae_restrict_mem measurableSet_Ioo] with t ht htmem
      have hft : f t 1 = 0 := by
        change (if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) * (1 : ℝ) = 0
        split_ifs with h
        · ring
        · exact (h htmem.2).elim
      exact ht.trans hft
    exact Measure.eqOn_open_of_ae_eq hae_l isOpen_Ioo
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
        (hcont.mono (hsub.trans Ioo_subset_Icc_self))) continuousOn_const
  have hright : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, barf t 1 = 1 := by
    have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
    have hae_r : (fun t ↦ barf t 1) =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hae 1).symm,
        ae_restrict_mem measurableSet_Ioo] with t ht htmem
      have hft : f t 1 = 1 := by
        change (if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) * (1 : ℝ) = 1
        split_ifs with h
        · exact (not_lt.mpr htmem.1.le h).elim
        · ring
      exact ht.trans hft
    exact Measure.eqOn_open_of_ae_eq hae_r isOpen_Ioo
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
        (hcont.mono (hsub.trans Ioo_subset_Icc_self))) continuousOn_const
  have hc_eval : ContinuousOn (fun t ↦ barf t 1) (Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hcont
  have h0 : barf (1 / 2) 1 = 0 := by
    have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 3 : ℕ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
      refine h.congr fun n ↦ ?_
      push_cast; ring
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4)) atTop
        (𝓝[Icc (0 : ℝ) 1] (1 / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub htend0)
        (Eventually.of_forall fun n ↦ ⟨by
          have : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 := by gcongr; linarith
          linarith, by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
          linarith⟩)
    have hlim := (hc_eval (1 / 2) (by constructor <;> norm_num)).tendsto.comp htend
    dsimp only [Function.comp_def] at hlim
    have heq : (fun n : ℕ ↦ barf ((1 / 2 : ℝ) - 1 / ((n : ℝ) + 4)) 1) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ hleft _ ⟨by
        have : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 := by gcongr; linarith
        linarith, by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
        linarith⟩
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have h1 : barf (1 / 2) 1 = 1 := by
    have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 3 : ℕ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
      refine h.congr fun n ↦ ?_
      push_cast; ring
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / ((n : ℝ) + 4)) atTop
        (𝓝[Icc (0 : ℝ) 1] (1 / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add htend0)
        (Eventually.of_forall fun n ↦ ⟨by positivity, by
          have : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 := by gcongr; linarith
          linarith⟩)
    have hlim := (hc_eval (1 / 2) (by constructor <;> norm_num)).tendsto.comp htend
    dsimp only [Function.comp_def] at hlim
    have heq : (fun n : ℕ ↦ barf ((1 / 2 : ℝ) + 1 / ((n : ℝ) + 4)) 1) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ hright _ ⟨by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
        linarith, by
        have : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 := by gcongr; linarith
        linarith⟩
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  linarith

end Witnesses

end MeasureTheory

end
