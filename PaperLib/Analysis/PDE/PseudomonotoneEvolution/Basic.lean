module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Pseudomonotone Operators, Semi-Coercivity, and Evolution Sobolev Spaces

Foundational operator classes, Brézis pseudomonotonicity criteria, semi-coercivity bounds, and
evolution Sobolev shift estimates on real Banach and Hilbert spaces: demicontinuous, bounded,
strongly continuous, and pseudomonotone operators; pivot-relative semi-coercivity; evolution
Sobolev spaces `W^{1,p,q}(a, b; V₁, V₂)`; Franců–Roubíček pseudomonotonicity criteria; the
`W^{1,∞,2}` temporal shift inequality; and concrete positive and negative witnesses.

## Main declarations

* `TauCeti.PDE.IsDemicontinuous`, `TauCeti.PDE.isDemicontinuous_def`,
  `TauCeti.PDE.isDemicontinuous_iff`, `TauCeti.PDE.isDemicontinuous_of_continuous`
* `TauCeti.PDE.IsBoundedOperator`, `TauCeti.PDE.isBoundedOperator_def`,
  `TauCeti.PDE.isBoundedOperator_iff`
* `TauCeti.PDE.IsStronglyContinuousOp`, `TauCeti.PDE.isStronglyContinuousOp_def`,
  `TauCeti.PDE.isStronglyContinuousOp_iff`,
  `TauCeti.PDE.isStronglyContinuousOp_of_continuous_toWeakSpace`
* `TauCeti.PDE.IsPseudomonotone`, `TauCeti.PDE.isPseudomonotone_def`,
  `TauCeti.PDE.isPseudomonotone_iff`, `TauCeti.PDE.IsPseudomonotone.zero_le_liminf_self`
* `TauCeti.PDE.IsSemiCoercive`, `TauCeti.PDE.isSemiCoercive_def`,
  `TauCeti.PDE.isSemiCoercive_iff`, `TauCeti.PDE.IsSemiCoercive.mul_norm_sq_sub_le`
* `TauCeti.PDE.IsW1pqOn`, `TauCeti.PDE.isW1pqOn_def`, `TauCeti.PDE.isW1pqOn_iff`
* `TauCeti.PDE.isPseudomonotone_of_monotone_of_isHemicontinuous`,
  `TauCeti.PDE.isPseudomonotone_of_isStronglyContinuousOp`, `TauCeti.PDE.IsPseudomonotone.add`,
  `TauCeti.PDE.isPseudomonotone_of_sPlus_of_isDemicontinuous`,
  `TauCeti.PDE.isW1pqOn_continuousOn_and_shift_eLpNorm_le`
* `TauCeti.PDE.isPseudomonotone_innerSL`, `TauCeti.PDE.isSemiCoercive_innerSL`,
  `TauCeti.PDE.not_isPseudomonotone_neg_innerSL_l2`,
  `TauCeti.PDE.exists_not_isPseudomonotone`, `TauCeti.PDE.isW1pqOn_linear_witness`
-/

@[expose] public section
noncomputable section

namespace TauCeti.PDE

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### Part 1: Operator regularity classes -/

section OperatorClasses

/-- An operator `A : V → StrongDual ℝ V` is **demicontinuous** if `u ↦ A u w` is norm-to-weak
continuous for every test vector `w : V`. -/
def IsDemicontinuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → StrongDual ℝ V) : Prop :=
  ∀ w : V, Continuous fun u ↦ A u w

section Demicontinuous
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isDemicontinuous_def (A : V → StrongDual ℝ V) :
    IsDemicontinuous A = (∀ w : V, Continuous fun u ↦ A u w) := rfl

@[simp, grind =] theorem isDemicontinuous_iff (A : V → StrongDual ℝ V) :
    IsDemicontinuous A ↔ ∀ w : V, Continuous fun u ↦ A u w := Iff.rfl

theorem IsDemicontinuous.continuous_apply {A : V → StrongDual ℝ V} (hA : IsDemicontinuous A)
    (w : V) : Continuous fun u ↦ A u w := hA w

theorem IsDemicontinuous.tendsto_apply {A : V → StrongDual ℝ V} (hA : IsDemicontinuous A)
    {α : Type*} {l : Filter α} {u : α → V} {u₀ : V} (hu : Tendsto u l (𝓝 u₀)) (w : V) :
    Tendsto (fun n ↦ A (u n) w) l (𝓝 (A u₀ w)) := ((hA.continuous_apply w).tendsto u₀).comp hu

theorem isDemicontinuous_zero : IsDemicontinuous (0 : V → StrongDual ℝ V) :=
  fun _ ↦ continuous_const

theorem isDemicontinuous_const (f : StrongDual ℝ V) : IsDemicontinuous (fun _ : V ↦ f) :=
  fun _ ↦ continuous_const

theorem IsDemicontinuous.neg {A : V → StrongDual ℝ V} (hA : IsDemicontinuous A) :
    IsDemicontinuous (-A) := fun w ↦ by
  simpa only [Function.comp_def, Pi.neg_apply, neg_apply] using continuous_neg.comp (hA w)

theorem IsDemicontinuous.add {A₁ A₂ : V → StrongDual ℝ V} (h₁ : IsDemicontinuous A₁)
    (h₂ : IsDemicontinuous A₂) : IsDemicontinuous (A₁ + A₂) := fun w ↦ by
  simpa only [Function.comp_def, Pi.add_apply, add_apply] using
    continuous_add.comp ((h₁ w).prodMk (h₂ w))

theorem IsDemicontinuous.sub {A₁ A₂ : V → StrongDual ℝ V} (h₁ : IsDemicontinuous A₁)
    (h₂ : IsDemicontinuous A₂) : IsDemicontinuous (A₁ - A₂) := fun w ↦ by
  simpa only [Function.comp_def, Pi.sub_apply, sub_apply] using
    continuous_sub.comp ((h₁ w).prodMk (h₂ w))

theorem IsDemicontinuous.smul {A : V → StrongDual ℝ V} (hA : IsDemicontinuous A) (c : ℝ) :
    IsDemicontinuous (c • A) := fun w ↦ by
  simpa only [Function.comp_def, Pi.smul_apply, smul_apply, smul_eq_mul] using
    (continuous_const_mul c).comp (hA w)

/-- Every norm-to-norm continuous operator `V → StrongDual ℝ V` is demicontinuous. -/
theorem isDemicontinuous_of_continuous {A : V → StrongDual ℝ V} (hA : Continuous A) :
    IsDemicontinuous A := fun w ↦ (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp hA

/-- Every continuous linear operator `V →L[ℝ] StrongDual ℝ V` is demicontinuous. -/
theorem isDemicontinuous_of_continuousLinearMap (T : V →L[ℝ] StrongDual ℝ V) :
    IsDemicontinuous T := isDemicontinuous_of_continuous T.continuous

end Demicontinuous

/-- An operator `A : V → StrongDual ℝ V` is **bounded** if every norm ball in `V` maps into a
norm-bounded subset of `StrongDual ℝ V`. -/
def IsBoundedOperator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → StrongDual ℝ V) : Prop :=
  ∀ R : ℝ, ∃ M : ℝ, ∀ u : V, ‖u‖ ≤ R → ‖A u‖ ≤ M

section BoundedOperator
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isBoundedOperator_def (A : V → StrongDual ℝ V) :
    IsBoundedOperator A = (∀ R : ℝ, ∃ M : ℝ, ∀ u : V, ‖u‖ ≤ R → ‖A u‖ ≤ M) := rfl

@[simp, grind =] theorem isBoundedOperator_iff (A : V → StrongDual ℝ V) :
    IsBoundedOperator A ↔ ∀ R : ℝ, ∃ M : ℝ, ∀ u : V, ‖u‖ ≤ R → ‖A u‖ ≤ M := Iff.rfl

theorem IsBoundedOperator.exists_norm_le {A : V → StrongDual ℝ V} (hA : IsBoundedOperator A)
    (R : ℝ) : ∃ M : ℝ, ∀ u : V, ‖u‖ ≤ R → ‖A u‖ ≤ M := hA R

theorem IsBoundedOperator.isBounded_image {A : V → StrongDual ℝ V} (hA : IsBoundedOperator A)
    {s : Set V} (hs : Bornology.IsBounded s) : Bornology.IsBounded (A '' s) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0; obtain ⟨M, hM⟩ := hA.exists_norm_le R
  exact isBounded_iff_forall_norm_le.2 ⟨M, fun _ ⟨u, hu, h⟩ ↦ h ▸ hM u
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu)⟩

theorem isBoundedOperator_zero : IsBoundedOperator (0 : V → StrongDual ℝ V) :=
  fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩

theorem isBoundedOperator_const (f : StrongDual ℝ V) : IsBoundedOperator (fun _ : V ↦ f) :=
  fun _ ↦ ⟨‖f‖, fun _ _ ↦ le_rfl⟩

theorem IsBoundedOperator.neg {A : V → StrongDual ℝ V} (hA : IsBoundedOperator A) :
    IsBoundedOperator (-A) := fun R ↦
  let ⟨M, hM⟩ := hA R; ⟨M, fun u hu ↦ by simpa only [Pi.neg_apply, norm_neg] using hM u hu⟩

theorem IsBoundedOperator.add {A₁ A₂ : V → StrongDual ℝ V} (h₁ : IsBoundedOperator A₁)
    (h₂ : IsBoundedOperator A₂) : IsBoundedOperator (A₁ + A₂) := fun R ↦
  let ⟨M₁, hM₁⟩ := h₁ R; let ⟨M₂, hM₂⟩ := h₂ R
  ⟨M₁ + M₂, fun u hu ↦ (norm_add_le (A₁ u) (A₂ u)).trans (add_le_add (hM₁ u hu) (hM₂ u hu))⟩

theorem IsBoundedOperator.sub {A₁ A₂ : V → StrongDual ℝ V} (h₁ : IsBoundedOperator A₁)
    (h₂ : IsBoundedOperator A₂) : IsBoundedOperator (A₁ - A₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsBoundedOperator.smul {A : V → StrongDual ℝ V} (hA : IsBoundedOperator A) (c : ℝ) :
    IsBoundedOperator (c • A) := fun R ↦
  let ⟨M, hM⟩ := hA R; ⟨|c| * M, fun u hu ↦ by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (hM u hu) (abs_nonneg c)⟩

theorem isBoundedOperator_of_continuousLinearMap (T : V →L[ℝ] StrongDual ℝ V) :
    IsBoundedOperator T := fun R ↦ ⟨‖T‖ * max R 0, fun u hu ↦
  (T.le_opNorm u).trans (mul_le_mul_of_nonneg_left (hu.trans (le_max_left R 0)) (norm_nonneg T))⟩

end BoundedOperator

/-- An operator `A : V → StrongDual ℝ V` is **strongly continuous** if it maps weakly convergent
sequences in `V` to norm-convergent sequences in `StrongDual ℝ V`. -/
def IsStronglyContinuousOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → StrongDual ℝ V) : Prop :=
  ∀ (u : ℕ → V) (u₀ : V),
    Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
    Tendsto (fun n ↦ A (u n)) atTop (𝓝 (A u₀))

section StronglyContinuousOp
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isStronglyContinuousOp_def (A : V → StrongDual ℝ V) :
    IsStronglyContinuousOp A = (∀ (u : ℕ → V) (u₀ : V),
      Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
      Tendsto (fun n ↦ A (u n)) atTop (𝓝 (A u₀))) := rfl

@[simp, grind =] theorem isStronglyContinuousOp_iff (A : V → StrongDual ℝ V) :
    IsStronglyContinuousOp A ↔ ∀ (u : ℕ → V) (u₀ : V),
      Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
      Tendsto (fun n ↦ A (u n)) atTop (𝓝 (A u₀)) := Iff.rfl

theorem IsStronglyContinuousOp.tendsto {A : V → StrongDual ℝ V} (hA : IsStronglyContinuousOp A)
    {u : ℕ → V} {u₀ : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀))) :
    Tendsto (fun n ↦ A (u n)) atTop (𝓝 (A u₀)) := hA u u₀ hu

theorem isStronglyContinuousOp_zero : IsStronglyContinuousOp (0 : V → StrongDual ℝ V) :=
  fun _ _ _ ↦ tendsto_const_nhds

theorem isStronglyContinuousOp_const (f : StrongDual ℝ V) :
    IsStronglyContinuousOp (fun _ : V ↦ f) := fun _ _ _ ↦ tendsto_const_nhds

theorem IsStronglyContinuousOp.neg {A : V → StrongDual ℝ V} (hA : IsStronglyContinuousOp A) :
    IsStronglyContinuousOp (-A) := fun _ _ hu ↦ (hA.tendsto hu).neg

theorem IsStronglyContinuousOp.add {A₁ A₂ : V → StrongDual ℝ V}
    (h₁ : IsStronglyContinuousOp A₁) (h₂ : IsStronglyContinuousOp A₂) :
    IsStronglyContinuousOp (A₁ + A₂) := fun _ _ hu ↦ (h₁.tendsto hu).add (h₂.tendsto hu)

theorem IsStronglyContinuousOp.sub {A₁ A₂ : V → StrongDual ℝ V}
    (h₁ : IsStronglyContinuousOp A₁) (h₂ : IsStronglyContinuousOp A₂) :
    IsStronglyContinuousOp (A₁ - A₂) := fun _ _ hu ↦ (h₁.tendsto hu).sub (h₂.tendsto hu)

theorem IsStronglyContinuousOp.smul {A : V → StrongDual ℝ V} (hA : IsStronglyContinuousOp A)
    (c : ℝ) : IsStronglyContinuousOp (c • A) :=
  fun _ _ hu ↦ (tendsto_const_nhds (x := c)).smul (hA.tendsto hu)

/-- An operator continuous from `WeakSpace ℝ V` to `StrongDual ℝ V` is strongly continuous. -/
theorem isStronglyContinuousOp_of_continuous_toWeakSpace {A : V → StrongDual ℝ V}
    (hA : Continuous fun w : WeakSpace ℝ V ↦ A ((toWeakSpace ℝ V).symm w)) :
    IsStronglyContinuousOp A := fun _ u₀ hu ↦ (hA.tendsto (toWeakSpace ℝ V u₀)).comp hu

/-- Every strongly continuous operator is demicontinuous. -/
theorem IsStronglyContinuousOp.isDemicontinuous {A : V → StrongDual ℝ V}
    (hA : IsStronglyContinuousOp A) : IsDemicontinuous A := fun w ↦ by
  refine continuous_iff_seqContinuous.mpr fun u u₀ hu ↦ ?_
  have hw := ((toWeakSpaceCLM ℝ V).continuous.tendsto u₀).comp hu
  exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (A u₀)).comp (hA.tendsto hw)

/-- Norm convergence in `StrongDual ℝ V` paired with weak convergence in `V` yields convergence
of the duality pairings. -/
theorem tendsto_pairing_of_tendsto_of_tendsto_toWeakSpace {F : ℕ → StrongDual ℝ V}
    {F₀ : StrongDual ℝ V} (hF : Tendsto F atTop (𝓝 F₀)) {w : ℕ → V} {w₀ : V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ V (w n)) atTop (𝓝 (toWeakSpace ℝ V w₀))) :
    Tendsto (fun n ↦ F n (w n)) atTop (𝓝 (F₀ w₀)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hw.isBounded_range_of_toWeakSpace
  have h1 : Tendsto (fun n ↦ (F n - F₀) (w n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (g := fun n ↦ ‖F n - F₀‖ * max C 0)
      (fun _ ↦ norm_nonneg _) (fun n ↦ (F n - F₀).le_opNorm (w n) |>.trans
        (mul_le_mul_of_nonneg_left ((hC _ (mem_range_self n)).trans (le_max_left C 0))
          (norm_nonneg _)))
      (by simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.1 hF).mul_const (max C 0))
  have h2 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw F₀
  simpa only [sub_apply, sub_add_cancel, zero_add] using h1.add h2

theorem IsStronglyContinuousOp.tendsto_pairing {A : V → StrongDual ℝ V}
    (hA : IsStronglyContinuousOp A) {u w : ℕ → V} {u₀ w₀ : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ V (w n)) atTop (𝓝 (toWeakSpace ℝ V w₀))) :
    Tendsto (fun n ↦ A (u n) (w n)) atTop (𝓝 (A u₀ w₀)) :=
  tendsto_pairing_of_tendsto_of_tendsto_toWeakSpace (hA.tendsto hu) hw

end StronglyContinuousOp

/-- An operator `A : V → StrongDual ℝ V` is **pseudomonotone** (in the sense of Brézis) if for
every sequence `u n ⇀ u₀` weakly in `V` with `limsup ⟨A(u n), u n - u₀⟩ ≤ 0` in `EReal`, one has
`⟨A u₀, u₀ - v⟩ ≤ liminf ⟨A(u n), u n - v⟩` in `EReal` for every `v : V`. -/
def IsPseudomonotone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → StrongDual ℝ V) : Prop :=
  ∀ (u : ℕ → V) (u₀ : V),
    Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
    Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
    ∀ v : V, ((A u₀ (u₀ - v) : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ ((A (u n) (u n - v) : ℝ) : EReal)) atTop

section Pseudomonotone
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isPseudomonotone_def (A : V → StrongDual ℝ V) :
    IsPseudomonotone A = (∀ (u : ℕ → V) (u₀ : V),
      Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
      Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
      ∀ v : V, ((A u₀ (u₀ - v) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((A (u n) (u n - v) : ℝ) : EReal)) atTop) := rfl

@[simp, grind =] theorem isPseudomonotone_iff (A : V → StrongDual ℝ V) :
    IsPseudomonotone A ↔ ∀ (u : ℕ → V) (u₀ : V),
      Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
      Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
      ∀ v : V, ((A u₀ (u₀ - v) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((A (u n) (u n - v) : ℝ) : EReal)) atTop := Iff.rfl

theorem IsPseudomonotone.le_liminf {A : V → StrongDual ℝ V} (hA : IsPseudomonotone A)
    {u : ℕ → V} {u₀ : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)))
    (hsup : Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0) (v : V) :
    ((A u₀ (u₀ - v) : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ ((A (u n) (u n - v) : ℝ) : EReal)) atTop := hA u u₀ hu hsup v

theorem isPseudomonotone_zero : IsPseudomonotone (0 : V → StrongDual ℝ V) :=
  fun _ _ _ _ _ ↦ by simp

theorem IsPseudomonotone.smul_of_nonneg {A : V → StrongDual ℝ V} (hA : IsPseudomonotone A)
    {c : ℝ} (hc : 0 ≤ c) : IsPseudomonotone (c • A) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa only [zero_smul] using isPseudomonotone_zero
  intro u u₀ hu hsup v
  have hce : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc_pos
  have hc_nt : (c : EReal) ≠ ⊤ := EReal.coe_ne_top c
  have hsup' : Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 := by
    have hmul : (c : EReal) * Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤
        0 := by
      rw [← EReal.limsup_const_mul_of_nonneg_of_ne_top hce.le hc_nt]
      simpa only [Pi.smul_apply, smul_apply, smul_eq_mul, EReal.coe_mul] using hsup
    by_contra! hpos; exact (EReal.mul_pos hce hpos).not_ge hmul
  have hmul_inf := mul_le_mul_of_nonneg_left (hA.le_liminf hu hsup' v) hce.le
  rw [← EReal.coe_mul, ← EReal.liminf_const_mul_of_nonneg_of_ne_top hce.le hc_nt] at hmul_inf
  simpa only [Pi.smul_apply, smul_apply, smul_eq_mul, EReal.coe_mul] using hmul_inf

/-- Any pseudomonotone operator satisfies `0 ≤ liminf ⟨A(u n), u n - u₀⟩` along every weakly
convergent sequence `u n ⇀ u₀`. -/
theorem IsPseudomonotone.zero_le_liminf_self {A : V → StrongDual ℝ V} (hA : IsPseudomonotone A)
    {u : ℕ → V} {u₀ : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀))) :
    0 ≤ Filter.liminf (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop := by
  by_contra! hlt
  obtain ⟨φ, hφ_lim, hφ_atTop⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal))
  have hle := hA.le_liminf (hu.comp hφ_atTop) (hφ_lim.limsup_eq.le.trans hlt.le) u₀
  have hzero : ((A u₀ (u₀ - u₀) : ℝ) : EReal) = 0 := by simp
  have hlim_eq : Filter.liminf (fun k ↦ ((A (u (φ k)) (u (φ k) - u₀) : ℝ) : EReal)) atTop =
      Filter.liminf (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop := hφ_lim.liminf_eq
  rw [hzero, hlim_eq] at hle; exact hlt.not_ge hle

end Pseudomonotone

end OperatorClasses

/-! ### Part 2: Semi-coercivity and evolution Sobolev spaces -/

section SemiCoercive

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An operator `A : V → StrongDual ℝ V` is **semi-coercive** with constants `c₀ > 0`, `c₁, c₂ : ℝ`
relative to `ι : V →L[ℝ] H` and `p : Seminorm ℝ V` if `p · + ‖ι ·‖` controls `‖·‖_V` and
`⟨A v, v⟩ ≥ c₀ (p v)² - c₁ (p v) - c₂ ‖ι v‖²`. -/
def IsSemiCoercive (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (p : Seminorm ℝ V)
    (c₀ c₁ c₂ : ℝ) : Prop :=
  0 < c₀ ∧ (∃ cNorm : ℝ, 0 < cNorm ∧ ∀ v : V, ‖v‖ ≤ cNorm * (p v + ‖ι v‖)) ∧
  ∀ v : V, c₀ * p v ^ 2 - c₁ * p v - c₂ * ‖ι v‖ ^ 2 ≤ A v v

theorem isSemiCoercive_def (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (p : Seminorm ℝ V)
    (c₀ c₁ c₂ : ℝ) :
    IsSemiCoercive ι A p c₀ c₁ c₂ = (0 < c₀ ∧
      (∃ cNorm : ℝ, 0 < cNorm ∧ ∀ v : V, ‖v‖ ≤ cNorm * (p v + ‖ι v‖)) ∧
      ∀ v : V, c₀ * p v ^ 2 - c₁ * p v - c₂ * ‖ι v‖ ^ 2 ≤ A v v) := rfl

@[simp, grind =] theorem isSemiCoercive_iff (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V)
    (p : Seminorm ℝ V) (c₀ c₁ c₂ : ℝ) :
    IsSemiCoercive ι A p c₀ c₁ c₂ ↔ 0 < c₀ ∧
      (∃ cNorm : ℝ, 0 < cNorm ∧ ∀ v : V, ‖v‖ ≤ cNorm * (p v + ‖ι v‖)) ∧
      ∀ v : V, c₀ * p v ^ 2 - c₁ * p v - c₂ * ‖ι v‖ ^ 2 ≤ A v v := Iff.rfl

theorem IsSemiCoercive.c₀_pos {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {p : Seminorm ℝ V}
    {c₀ c₁ c₂ : ℝ} (h : IsSemiCoercive ι A p c₀ c₁ c₂) : 0 < c₀ := h.1

theorem IsSemiCoercive.exists_norm_le {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {p : Seminorm ℝ V} {c₀ c₁ c₂ : ℝ} (h : IsSemiCoercive ι A p c₀ c₁ c₂) :
    ∃ cNorm : ℝ, 0 < cNorm ∧ ∀ v : V, ‖v‖ ≤ cNorm * (p v + ‖ι v‖) := h.2.1

theorem IsSemiCoercive.le_apply {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {p : Seminorm ℝ V}
    {c₀ c₁ c₂ : ℝ} (h : IsSemiCoercive ι A p c₀ c₁ c₂) (v : V) :
    c₀ * p v ^ 2 - c₁ * p v - c₂ * ‖ι v‖ ^ 2 ≤ A v v := h.2.2 v

/-- Every semi-coercive operator satisfies a quadratic norm lower bound
`μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 - κ ≤ A v v` with `0 < μ`, `0 ≤ ω`, and `0 ≤ κ`. -/
theorem IsSemiCoercive.mul_norm_sq_sub_le {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {p : Seminorm ℝ V} {c₀ c₁ c₂ : ℝ} (h : IsSemiCoercive ι A p c₀ c₁ c₂) :
    ∃ μ ω κ : ℝ, 0 < μ ∧ 0 ≤ ω ∧ 0 ≤ κ ∧
      ∀ v : V, μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 - κ ≤ A v v := by
  obtain ⟨cNorm, hcNorm, hnorm⟩ := h.exists_norm_le; have hc₀ := h.c₀_pos
  refine ⟨c₀ / (4 * cNorm ^ 2), c₀ / 2 + max c₂ 0, c₁ ^ 2 / (2 * c₀),
    div_pos hc₀ (by positivity), by positivity, by positivity, fun v ↦ ?_⟩
  have hv_sq : ‖v‖ ^ 2 ≤ 2 * cNorm ^ 2 * (p v ^ 2 + ‖ι v‖ ^ 2) := by
    have h1 : ‖v‖ ^ 2 ≤ cNorm ^ 2 * (p v + ‖ι v‖) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg v) (hnorm v) 2
    have h2 : (p v + ‖ι v‖) ^ 2 ≤ 2 * (p v ^ 2 + ‖ι v‖ ^ 2) := by
      nlinarith [sq_nonneg (p v - ‖ι v‖)]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring))
  have hμ_bound := (mul_le_mul_of_nonneg_left hv_sq (div_nonneg hc₀.le (by positivity))).trans_eq
    (show c₀ / (4 * cNorm ^ 2) * (2 * cNorm ^ 2 * (p v ^ 2 + ‖ι v‖ ^ 2)) =
      c₀ / 2 * p v ^ 2 + c₀ / 2 * ‖ι v‖ ^ 2 by field_simp; ring)
  have hp_comp : c₀ / 2 * p v ^ 2 - c₁ ^ 2 / (2 * c₀) ≤ c₀ * p v ^ 2 - c₁ * p v := by
    have hsq : 0 ≤ (c₀ / 2) * (p v - c₁ / c₀) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hid : c₀ * p v ^ 2 - c₁ * p v - (c₀ / 2 * p v ^ 2 - c₁ ^ 2 / (2 * c₀)) =
        (c₀ / 2) * (p v - c₁ / c₀) ^ 2 := by field_simp; ring
    linarith
  have hι_bound := mul_le_mul_of_nonneg_right (le_max_left c₂ 0) (sq_nonneg ‖ι v‖)
  linarith [h.le_apply v]

/-- Weakening constants `0 < c₀' ≤ c₀`, `c₁ ≤ c₁'`, `c₂ ≤ c₂'` preserves `IsSemiCoercive`. -/
theorem IsSemiCoercive.mono_constants {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {p : Seminorm ℝ V} {c₀ c₁ c₂ c₀' c₁' c₂' : ℝ} (h : IsSemiCoercive ι A p c₀ c₁ c₂)
    (hc₀' : 0 < c₀') (hc₀ : c₀' ≤ c₀) (hc₁ : c₁ ≤ c₁') (hc₂ : c₂ ≤ c₂') :
    IsSemiCoercive ι A p c₀' c₁' c₂' := by
  refine ⟨hc₀', h.exists_norm_le, fun v ↦ ?_⟩
  have h0 := mul_le_mul_of_nonneg_right hc₀ (sq_nonneg (p v))
  have h1 := mul_le_mul_of_nonneg_right hc₁ (apply_nonneg p v)
  have h2 := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg ‖ι v‖)
  linarith [h.le_apply v]

end SemiCoercive

/-- A pair `(u, u')` belongs to the evolution Sobolev space `W^{1,p,q}(a, b; V₁, V₂)` relative to
`j : V₁ →L[ℝ] V₂` if `u ∈ L^p(a, b; V₁)`, `u' ∈ L^q(a, b; V₂)`, and `u'` is the weak time
derivative of `j ∘ u` on `(a, b)`. -/
def IsW1pqOn {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (j : V₁ →L[ℝ] V₂) (a b : ℝ) (p q : ℝ≥0∞)
    (u : ℝ → V₁) (u' : ℝ → V₂) : Prop :=
  MemLp u p (volume.restrict (Ioo a b)) ∧
  MemLp u' q (volume.restrict (Ioo a b)) ∧
  TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (u t)) u' 1

section W1pq
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne

theorem isW1pqOn_def (j : V₁ →L[ℝ] V₂) (a b : ℝ) (p q : ℝ≥0∞) (u : ℝ → V₁) (u' : ℝ → V₂) :
    IsW1pqOn j a b p q u u' = (MemLp u p (volume.restrict (Ioo a b)) ∧
      MemLp u' q (volume.restrict (Ioo a b)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (u t)) u' 1) := rfl

@[simp, grind =] theorem isW1pqOn_iff (j : V₁ →L[ℝ] V₂) (a b : ℝ) (p q : ℝ≥0∞) (u : ℝ → V₁)
    (u' : ℝ → V₂) :
    IsW1pqOn j a b p q u u' ↔ MemLp u p (volume.restrict (Ioo a b)) ∧
      MemLp u' q (volume.restrict (Ioo a b)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (u t)) u' 1 := Iff.rfl

theorem IsW1pqOn.memLp {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁} {u' : ℝ → V₂}
    (h : IsW1pqOn j a b p q u u') : MemLp u p (volume.restrict (Ioo a b)) := h.1

theorem IsW1pqOn.memLp_deriv {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁}
    {u' : ℝ → V₂} (h : IsW1pqOn j a b p q u u') : MemLp u' q (volume.restrict (Ioo a b)) := h.2.1

theorem IsW1pqOn.hasWeakLineDerivOn {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁}
    {u' : ℝ → V₂} (h : IsW1pqOn j a b p q u u') :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ j (u t)) u' 1 := h.2.2

theorem IsW1pqOn.completeSpace_codomain {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞}
    {u : ℝ → V₁} {u' : ℝ → V₂} (h : IsW1pqOn j a b p q u u') : CompleteSpace V₂ :=
  h.hasWeakLineDerivOn.completeSpace

theorem IsW1pqOn.integrableOn_deriv {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁}
    {u' : ℝ → V₂} (h : IsW1pqOn j a b p q u u') (hq : 1 ≤ q) : IntegrableOn u' (Ioo a b) :=
  let _ := isFiniteMeasure_Ioo a b; h.memLp_deriv.integrable hq

theorem isW1pqOn_zero [CompleteSpace V₂] (j : V₁ →L[ℝ] V₂) (a b : ℝ) (p q : ℝ≥0∞) :
    IsW1pqOn j a b p q 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, ?_⟩
  rw [show (fun t : ℝ ↦ j ((0 : ℝ → V₁) t)) = 0 by ext; simp]
  exact hasWeakLineDerivOn_zero

theorem isW1pqOn_const [CompleteSpace V₂] (j : V₁ →L[ℝ] V₂) (a b : ℝ) (p q : ℝ≥0∞) (c : V₁) :
    IsW1pqOn j a b p q (fun _ ↦ c) 0 :=
  let _ := isFiniteMeasure_Ioo a b; ⟨memLp_const c, MemLp.zero, hasWeakLineDerivOn_const (j c)⟩

theorem IsW1pqOn.neg {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁} {u' : ℝ → V₂}
    (h : IsW1pqOn j a b p q u u') : IsW1pqOn j a b p q (-u) (-u') :=
  ⟨h.memLp.neg, h.memLp_deriv.neg,
    (show (fun t ↦ j ((-u) t)) = -(fun t ↦ j (u t)) by ext; simp) ▸ h.hasWeakLineDerivOn.neg⟩

theorem IsW1pqOn.add {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u₁ u₂ : ℝ → V₁}
    {u₁' u₂' : ℝ → V₂} (h₁ : IsW1pqOn j a b p q u₁ u₁') (h₂ : IsW1pqOn j a b p q u₂ u₂') :
    IsW1pqOn j a b p q (u₁ + u₂) (u₁' + u₂') :=
  ⟨h₁.memLp.add h₂.memLp, h₁.memLp_deriv.add h₂.memLp_deriv,
    (show (fun t ↦ j ((u₁ + u₂) t)) = (fun t ↦ j (u₁ t)) + (fun t ↦ j (u₂ t)) by ext; simp) ▸
      h₁.hasWeakLineDerivOn.add h₂.hasWeakLineDerivOn⟩

theorem IsW1pqOn.sub {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u₁ u₂ : ℝ → V₁}
    {u₁' u₂' : ℝ → V₂} (h₁ : IsW1pqOn j a b p q u₁ u₁') (h₂ : IsW1pqOn j a b p q u₂ u₂') :
    IsW1pqOn j a b p q (u₁ - u₂) (u₁' - u₂') :=
  ⟨h₁.memLp.sub h₂.memLp, h₁.memLp_deriv.sub h₂.memLp_deriv,
    (show (fun t ↦ j ((u₁ - u₂) t)) = (fun t ↦ j (u₁ t)) - (fun t ↦ j (u₂ t)) by ext; simp) ▸
      h₁.hasWeakLineDerivOn.sub h₂.hasWeakLineDerivOn⟩

theorem IsW1pqOn.smul {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁} {u' : ℝ → V₂}
    (h : IsW1pqOn j a b p q u u') (c : ℝ) : IsW1pqOn j a b p q (c • u) (c • u') :=
  ⟨h.memLp.const_smul c, h.memLp_deriv.const_smul c,
    (show (fun t ↦ j ((c • u) t)) = c • (fun t ↦ j (u t)) by ext; simp) ▸
      h.hasWeakLineDerivOn.const_smul c⟩

theorem IsW1pqOn.congr_ae {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u v : ℝ → V₁}
    {u' v' : ℝ → V₂} (h : IsW1pqOn j a b p q u u')
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) (huv' : u' =ᵐ[volume.restrict (Ioo a b)] v') :
    IsW1pqOn j a b p q v v' :=
  ⟨h.memLp.ae_eq huv, h.memLp_deriv.ae_eq huv',
    (h.hasWeakLineDerivOn.congr_ae (huv.fun_comp j)).congr_ae_deriv huv'⟩

theorem IsW1pqOn.mono_interval {j : V₁ →L[ℝ] V₂} {a b a' b' : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁}
    {u' : ℝ → V₂} (h : IsW1pqOn j a b p q u u') (hsub : Ioo a' b' ⊆ Ioo a b) :
    IsW1pqOn j a' b' p q u u' :=
  ⟨h.memLp.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.memLp_deriv.mono_measure (Measure.restrict_mono hsub le_rfl), h.hasWeakLineDerivOn.mono hsub⟩

theorem IsW1pqOn.mono_exponent {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p p' q q' : ℝ≥0∞}
    {u : ℝ → V₁} {u' : ℝ → V₂} (h : IsW1pqOn j a b p q u u') (hp : p' ≤ p) (hq : q' ≤ q) :
    IsW1pqOn j a b p' q' u u' :=
  let _ := isFiniteMeasure_Ioo a b
  ⟨h.memLp.mono_exponent hp, h.memLp_deriv.mono_exponent hq, h.hasWeakLineDerivOn⟩

theorem IsW1pqOn.clm_comp {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    [CompleteSpace V₃] {j : V₁ →L[ℝ] V₂} {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁} {u' : ℝ → V₂}
    (h : IsW1pqOn j a b p q u u') (L : V₂ →L[ℝ] V₃) :
    IsW1pqOn (L.comp j) a b p q u (fun t ↦ L (u' t)) :=
  ⟨h.memLp, L.comp_memLp' h.memLp_deriv, h.hasWeakLineDerivOn.clm_comp L⟩

end W1pq

/-! ### Part 3: Pseudomonotonicity criteria -/

section PseudomonotonicityCriteria

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem tendsto_pairing_zero_of_toWeakSpace {u : ℕ → V} {u₀ : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)))
    (ℓ : StrongDual ℝ V) : Tendsto (fun n ↦ ℓ (u n - u₀)) atTop (𝓝 0) := by
  simpa only [map_sub, sub_self] using
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu ℓ).sub_const (ℓ u₀)

/-- A monotone, hemicontinuous operator `A : V → StrongDual ℝ V` is pseudomonotone. -/
theorem isPseudomonotone_of_monotone_of_isHemicontinuous {A : V → StrongDual ℝ V}
    (hmono : ∀ u v : V, 0 ≤ (A u - A v) (u - v))
    (hhemi : ∀ u v w : V, Continuous fun t : ℝ ↦ A (u + t • v) w) :
    IsPseudomonotone A := by
  intro u u₀ hu hsup v
  have hle_diag : ∀ n : ℕ, ((A u₀ (u n - u₀) : ℝ) : EReal) ≤
      ((A (u n) (u n - u₀) : ℝ) : EReal) := fun n ↦ by
    exact_mod_cast (sub_nonneg.1 (by simpa only [sub_apply] using hmono (u n) u₀))
  have hdiag_liminf : 0 ≤ Filter.liminf (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop :=
    (EReal.tendsto_coe.2 (tendsto_pairing_zero_of_toWeakSpace hu (A u₀))).liminf_eq.symm.trans_le
      (liminf_le_liminf (Eventually.of_forall hle_diag))
  have hdiag_tend : Tendsto (fun n ↦ A (u n) (u n - u₀)) atTop (𝓝 0) :=
    EReal.tendsto_coe.1 (tendsto_of_le_liminf_of_limsup_le hdiag_liminf hsup)
  have hseg : ∀ θ : ℝ, 0 < θ →
      ((A (u₀ + θ • (v - u₀)) (u₀ - v) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((A (u n) (u n - v) : ℝ) : EReal)) atTop := fun θ hθ ↦ by
    set wθ : V := u₀ + θ • (v - u₀)
    let err : ℕ → ℝ := fun n ↦ ((θ - 1) / θ) * A (u n) (u n - u₀) + θ⁻¹ * A wθ (u n - u₀)
    have hpt : ∀ n : ℕ, A wθ (u₀ - v) + err n ≤ A (u n) (u n - v) := fun n ↦ by
      have hmn := hmono (u n) wθ
      have hdecomp : u n - wθ = (u n - u₀) + θ • (u₀ - v) := by simp only [wθ, smul_sub]; abel
      have huv_split : u n - v = (u n - u₀) + (u₀ - v) := by abel
      rw [sub_apply, hdecomp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hmn
      have hlhs : θ * (A wθ (u₀ - v) + err n) =
          θ * A wθ (u₀ - v) + (θ - 1) * A (u n) (u n - u₀) + A wθ (u n - u₀) := by
        dsimp [err]; field_simp [hθ.ne']; ring
      have h3 : A (u n) (u n - v) = A (u n) (u n - u₀) + A (u n) (u₀ - v) := by
        rw [huv_split, map_add]
      exact le_of_mul_le_mul_left (by rw [hlhs, h3]; linarith) hθ
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      simpa only [err, mul_zero, add_zero] using (tendsto_const_nhds.mul hdiag_tend).add
        (tendsto_const_nhds.mul (tendsto_pairing_zero_of_toWeakSpace hu (A wθ)))
    have hlim_lhs := EReal.tendsto_coe.2 (by simpa only [add_zero] using
      (tendsto_const_nhds (x := A wθ (u₀ - v))).add herr_tend)
    exact hlim_lhs.liminf_eq.symm.trans_le
      (liminf_le_liminf (Eventually.of_forall fun n ↦ by exact_mod_cast hpt n))
  have hθ_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hhemi_tend : Tendsto (fun k : ℕ ↦
      ((A (u₀ + ((1 : ℝ) / ((k : ℝ) + 2)) • (v - u₀)) (u₀ - v) : ℝ) : EReal))
      atTop (𝓝 ((A u₀ (u₀ - v) : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 (by simpa only [Function.comp_def, zero_smul, add_zero] using
      (hhemi u₀ (v - u₀) (u₀ - v)).continuousAt.tendsto.comp hθ_tend)
  exact le_of_tendsto hhemi_tend (Eventually.of_forall fun k ↦ hseg _ (by positivity))

/-- Every strongly continuous operator `A : V → StrongDual ℝ V` is pseudomonotone. -/
theorem isPseudomonotone_of_isStronglyContinuousOp {A : V → StrongDual ℝ V}
    (hA : IsStronglyContinuousOp A) : IsPseudomonotone A := fun u u₀ hu _ v ↦ by
  have hw : Tendsto (fun n ↦ toWeakSpace ℝ V (u n - v)) atTop (𝓝 (toWeakSpace ℝ V (u₀ - v))) := by
    simpa only [map_sub] using hu.sub tendsto_const_nhds
  exact (EReal.tendsto_coe.2 (hA.tendsto_pairing hu hw)).liminf_eq.symm.le

/-- The sum of two pseudomonotone operators is pseudomonotone. -/
theorem IsPseudomonotone.add {A₁ A₂ : V → StrongDual ℝ V} (h₁ : IsPseudomonotone A₁)
    (h₂ : IsPseudomonotone A₂) : IsPseudomonotone (A₁ + A₂) := by
  intro u u₀ hu hsup v
  have hlimsup_split : ∀ {B₁ B₂ : V → StrongDual ℝ V},
      Filter.limsup (fun n ↦ (((B₁ + B₂) (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
      0 ≤ Filter.liminf (fun n ↦ ((B₂ (u n) (u n - u₀) : ℝ) : EReal)) atTop →
      Filter.limsup (fun n ↦ ((B₁ (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 := by
    intro B₁ B₂ hB12 hB2_nn
    let s12 : ℕ → EReal := fun n ↦ (((B₁ + B₂) (u n) (u n - u₀) : ℝ) : EReal)
    let neg2 : ℕ → EReal := fun n ↦ ((-B₂ (u n) (u n - u₀) : ℝ) : EReal)
    have hneg2_sup : Filter.limsup neg2 atTop ≤ 0 := by
      have hneg : neg2 = -(fun n ↦ ((B₂ (u n) (u n - u₀) : ℝ) : EReal)) := by
        ext n; simp only [neg2, Pi.neg_apply, EReal.coe_neg]
      rw [hneg, EReal.limsup_neg]; exact EReal.neg_le_zero.2 hB2_nn
    have hsum_eq : (fun n ↦ ((B₁ (u n) (u n - u₀) : ℝ) : EReal)) = s12 + neg2 := by
      ext n; dsimp [s12, neg2]; rw [← EReal.coe_neg, ← EReal.coe_add]; congr 1
      simp only [add_apply, add_neg_cancel_right]
    rw [hsum_eq]
    calc Filter.limsup (s12 + neg2) atTop
        ≤ Filter.limsup s12 atTop + Filter.limsup neg2 atTop := EReal.limsup_add_le
          (.inr (hneg2_sup.trans_lt (EReal.coe_lt_top 0)).ne)
          (.inl (hB12.trans_lt (EReal.coe_lt_top 0)).ne)
      _ ≤ 0 + 0 := add_le_add hB12 hneg2_sup
      _ = 0 := zero_add 0
  have hle₁ := h₁.le_liminf hu (hlimsup_split hsup (h₂.zero_le_liminf_self hu)) v
  have hle₂ := h₂.le_liminf hu
    (hlimsup_split (by simpa only [add_comm A₁ A₂] using hsup) (h₁.zero_le_liminf_self hu)) v
  have hsum_eq : (fun n ↦ (((A₁ + A₂) (u n) (u n - v) : ℝ) : EReal)) =
      (fun n ↦ ((A₁ (u n) (u n - v) : ℝ) : EReal)) +
        (fun n ↦ ((A₂ (u n) (u n - v) : ℝ) : EReal)) := by
    ext n; dsimp; rw [← EReal.coe_add]; congr 1
  rw [hsum_eq]
  calc (((A₁ + A₂) u₀ (u₀ - v) : ℝ) : EReal)
      = ((A₁ u₀ (u₀ - v) : ℝ) : EReal) + ((A₂ u₀ (u₀ - v) : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1
    _ ≤ Filter.liminf (fun n ↦ ((A₁ (u n) (u n - v) : ℝ) : EReal)) atTop +
        Filter.liminf (fun n ↦ ((A₂ (u n) (u n - v) : ℝ) : EReal)) atTop := add_le_add hle₁ hle₂
    _ ≤ Filter.liminf ((fun n ↦ ((A₁ (u n) (u n - v) : ℝ) : EReal)) +
        (fun n ↦ ((A₂ (u n) (u n - v) : ℝ) : EReal))) atTop := EReal.le_liminf_add

/-- On a real Banach space `V`, every demicontinuous operator satisfying property `(S)_+` is
pseudomonotone. -/
theorem isPseudomonotone_of_sPlus_of_isDemicontinuous [CompleteSpace V] {A : V → StrongDual ℝ V}
    (hdemi : IsDemicontinuous A)
    (hsPlus : ∀ (u : ℕ → V) (u₀ : V),
      Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀)) →
      Filter.limsup (fun n ↦ (((A (u n) - A u₀) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
      Tendsto u atTop (𝓝 u₀)) :
    IsPseudomonotone A := by
  intro u u₀ hu hsup v
  let f : ℕ → EReal := fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)
  let g : ℕ → EReal := fun n ↦ ((-A u₀ (u n - u₀) : ℝ) : EReal)
  have hg_sup : Filter.limsup g atTop = 0 := (EReal.tendsto_coe.2 (by simpa only [neg_zero] using
    (tendsto_pairing_zero_of_toWeakSpace hu (A u₀)).neg)).limsup_eq
  have hdiff_sup :
      Filter.limsup (fun n ↦ (((A (u n) - A u₀) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 := by
    have heq : (fun n ↦ (((A (u n) - A u₀) (u n - u₀) : ℝ) : EReal)) = f + g := by
      ext n; dsimp [f, g]; rw [sub_apply, sub_eq_add_neg, EReal.coe_add]; rfl
    rw [heq]
    calc Filter.limsup (f + g) atTop
        ≤ Filter.limsup f atTop + Filter.limsup g atTop :=
          EReal.limsup_add_le (.inr (by simp [hg_sup])) (.inr (by simp [hg_sup]))
      _ ≤ 0 + 0 := by rw [hg_sup]; exact add_le_add hsup le_rfl
      _ = 0 := zero_add 0
  have hu_strong : Tendsto u atTop (𝓝 u₀) := hsPlus u u₀ hu hdiff_sup
  have hpt : ∀ w : V, ∃ C : ℝ, ∀ n : ℕ, ‖A (u n) w‖ ≤ C := fun w ↦
    let ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (hdemi.tendsto_apply hu_strong w).cauchySeq.isBounded_range
    ⟨C, fun n ↦ hC _ (mem_range_self n)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n ↦ A (u n)) hpt
  have hdiag : Tendsto (fun n ↦ A (u n) (u n - u₀)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (g := fun n ↦ max C 0 * ‖u n - u₀‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ (A (u n)).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (norm_nonneg _)))
      (by simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hu_strong))
  have hsplit : (fun n ↦ A (u n) (u n - v)) = fun n ↦ A (u n) (u n - u₀) + A (u n) (u₀ - v) := by
    ext n; rw [← map_add]; congr 1; abel
  have hpair : Tendsto (fun n ↦ ((A (u n) (u n - v) : ℝ) : EReal)) atTop
      (𝓝 ((A u₀ (u₀ - v) : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.2 ?_
    have hfixed := hdemi.tendsto_apply hu_strong (u₀ - v)
    rw [hsplit]
    simpa only [zero_add] using hdiag.add hfixed
  exact hpair.liminf_eq.symm.le

end PseudomonotonicityCriteria

/-! ### Part 4: Continuous representative and `L^2` temporal shift bound -/

section ShiftBound

/-- Every `W^{1,∞,2}(a, b; E, E)` pair `(g, g')` in a real Banach space `E` admits a continuous
representative `g₀` on `[a, b]` agreeing a.e. with `g` on `(a, b)`, satisfying
`g₀ t - g₀ s = ∫ r in s..t, g' r` on `[a, b]`, and obeying the temporal shift estimate
`∫ t in Ioo a (b - h), ‖g₀ (t + h) - g₀ t‖ ^ 2 ≤ h ^ 2 * ∫ t in Ioo a b, ‖g' t‖ ^ 2` for
`0 < h` with `a + h ≤ b`. -/
theorem isW1pqOn_continuousOn_and_shift_eLpNorm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b h : ℝ} (hab : a < b) (hh : 0 < h) (hah : a + h ≤ b)
    {g g' : ℝ → E} (hg : IsW1pqOn (ContinuousLinearMap.id ℝ E) a b ⊤ 2 g g') :
    ∃ g₀ : ℝ → E, ContinuousOn g₀ (Icc a b) ∧
      g =ᵐ[volume.restrict (Ioo a b)] g₀ ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, g₀ t - g₀ s = ∫ r in s..t, g' r) ∧
      ∫ t in Ioo a (b - h), ‖g₀ (t + h) - g₀ t‖ ^ 2 ≤
        h ^ 2 * ∫ t in Ioo a b, ‖g' t‖ ^ 2 := by
  let _ := hg.completeSpace_codomain
  have hg'_int : IntegrableOn g' (Ioo a b) := hg.integrableOn_deriv one_le_two
  have hg_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g' 1 := by
    simpa only [ContinuousLinearMap.id_apply] using hg.hasWeakLineDerivOn
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨c, hg_ae⟩ := hg_weak.exists_ae_eq_add_intervalIntegral ht₀
  let g₀ : ℝ → E := fun t ↦ c + ∫ s in (a + b) / 2..t, g' s
  have hg₀_cont : ContinuousOn g₀ (Icc a b) := continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg'_int
      (Ioo_subset_Icc_self ht₀))
  have hftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, g₀ t - g₀ s = ∫ r in s..t, g' r :=
    fun s hs t ht ↦ (hg_weak.integral_eq_sub hg'_int hg₀_cont hg_ae hs ht).symm
  refine ⟨g₀, hg₀_cont, hg_ae, hftc, ?_⟩
  have hg'_sq_int : IntegrableOn (fun r ↦ ‖g' r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hg.memLp_deriv.aestronglyMeasurable).1 hg.memLp_deriv
  let μ₁ : Measure ℝ := volume.restrict (Ioo a (b - h))
  let μ₂ : Measure ℝ := volume.restrict (Ioo a b)
  let _ := isFiniteMeasure_Ioo a (b - h); let _ := isFiniteMeasure_Ioo a b
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + h}
  have hS_open : IsOpen S := (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))
  let K : ℝ → ℝ → ℝ := fun t r ↦ if t < r ∧ r < t + h then ‖g' r‖ ^ 2 else 0
  have hK_int : Integrable (Function.uncurry K) (μ₁.prod μ₂) := by
    have hK_eq : Function.uncurry K = S.indicator (fun p : ℝ × ℝ ↦ ‖g' p.2‖ ^ 2) := by
      ext ⟨t, r⟩; simp [K, S, indicator_apply]
    rw [hK_eq]; exact (hg'_sq_int.comp_snd μ₁).indicator hS_open.measurableSet
  have hinner_left : ∀ t ∈ Ioo a (b - h), ∫ r, K t r ∂μ₂ = ∫ r in t..(t + h), ‖g' r‖ ^ 2 := by
    intro t ht
    have hK_t : (fun r ↦ K t r) = (Ioo t (t + h)).indicator (fun r ↦ ‖g' r‖ ^ 2) := by
      ext r; simp [K, indicator_apply, mem_Ioo]
    rw [hK_t, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 (Ioo_subset_Ioo ht.1.le (by linarith [ht.2])),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
  have hinner_right : ∀ r : ℝ, ∫ t, K t r ∂μ₁ ≤ h * ‖g' r‖ ^ 2 := fun r ↦ by
    have hK_r : (fun t ↦ K t r) = (Ioo (r - h) r).indicator (fun _ ↦ ‖g' r‖ ^ 2) := by
      ext t
      have hiff : t < r ∧ r < t + h ↔ r - h < t ∧ t < r := ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
      simp [K, indicator_apply, mem_Ioo, hiff]
    rw [hK_r, setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
    have hvol : volume.real (Ioo a (b - h) ∩ Ioo (r - h) r) ≤ h :=
      (ENNReal.toReal_mono (by simp) (measure_mono inter_subset_right)).trans
        (by simp [Real.volume_Ioo, hh.le])
    exact mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
  have hpt : ∀ t ∈ Ioo a (b - h), ‖g₀ (t + h) - g₀ t‖ ^ 2 ≤ h * ∫ r, K t r ∂μ₂ := fun t ht ↦ by
    have hsq_int_t : IntervalIntegrable (fun r ↦ ‖g' r‖ ^ 2) volume t (t + h) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : t ≤ t + h)).2
        (hg'_sq_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Ioo ht.1 (by linarith [ht.2]))))
    have hnorm : ‖g₀ (t + h) - g₀ t‖ ≤ √h * √(∫ r in t..(t + h), ‖g' r‖ ^ 2) := by
      rw [hftc t ⟨ht.1.le, by linarith [ht.2]⟩ (t + h) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      calc ‖∫ r in t..(t + h), g' r‖ ≤ ∫ r in t..(t + h), ‖g' r‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith : t ≤ t + h)
        _ ≤ √(t + h - t) * √(∫ r in t..(t + h), ‖g' r‖ ^ 2) :=
            TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (by linarith : t ≤ t + h) hsq_int_t
        _ = √h * √(∫ r in t..(t + h), ‖g' r‖ ^ 2) := by ring_nf
    have hI_nn : 0 ≤ ∫ r in t..(t + h), ‖g' r‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith : t ≤ t + h) fun _ _ ↦ sq_nonneg _
    rw [hinner_left t ht]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt hI_nn])
  have hlhs_cont : ContinuousOn (fun t ↦ ‖g₀ (t + h) - g₀ t‖ ^ 2) (Icc a (b - h)) :=
    ((hg₀_cont.comp (continuousOn_id.add continuousOn_const)
      fun t ht ↦ ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).sub
      (hg₀_cont.mono (Icc_subset_Icc_right (by linarith)))).norm.pow 2
  have hlhs_int : IntegrableOn (fun t ↦ ‖g₀ (t + h) - g₀ t‖ ^ 2) (Ioo a (b - h)) :=
    (hlhs_cont.intervalIntegrable_of_Icc (by linarith [hah])).1.mono_set Ioo_subset_Ioc_self
  calc ∫ t in Ioo a (b - h), ‖g₀ (t + h) - g₀ t‖ ^ 2
      ≤ ∫ t, h * ∫ r, K t r ∂μ₂ ∂μ₁ :=
        setIntegral_mono_on hlhs_int (hK_int.integral_prod_left.const_mul h) measurableSet_Ioo hpt
    _ = h * ∫ t, ∫ r, K t r ∂μ₂ ∂μ₁ := integral_const_mul _ _
    _ = h * ∫ r, ∫ t, K t r ∂μ₁ ∂μ₂ := by rw [integral_integral_swap hK_int]
    _ ≤ h * ∫ r, h * ‖g' r‖ ^ 2 ∂μ₂ := mul_le_mul_of_nonneg_left
        (integral_mono hK_int.swap.integral_prod_left (hg'_sq_int.const_mul h) hinner_right) hh.le
    _ = h ^ 2 * ∫ t in Ioo a b, ‖g' t‖ ^ 2 := by rw [integral_const_mul]; ring

end ShiftBound

/-! ### Part 5: Concrete positive and negative witnesses -/

section Witnesses

section InnerProductWitness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Riesz operator `innerSL ℝ : H → StrongDual ℝ H` is monotone. -/
theorem monotone_innerSL :
    ∀ u v : H, 0 ≤ ((innerSL ℝ u : StrongDual ℝ H) - innerSL ℝ v) (u - v) := fun u v ↦ by
  rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- The Riesz operator `innerSL ℝ : H → StrongDual ℝ H` is demicontinuous. -/
theorem isDemicontinuous_innerSL : IsDemicontinuous (innerSL ℝ : H → StrongDual ℝ H) :=
  isDemicontinuous_of_continuousLinearMap (innerSL ℝ : H →L[ℝ] StrongDual ℝ H)

/-- The Riesz operator `innerSL ℝ : H → StrongDual ℝ H` is bounded on bounded sets. -/
theorem isBoundedOperator_innerSL : IsBoundedOperator (innerSL ℝ : H → StrongDual ℝ H) :=
  isBoundedOperator_of_continuousLinearMap (innerSL ℝ : H →L[ℝ] StrongDual ℝ H)

/-- The Riesz operator `innerSL ℝ : H → StrongDual ℝ H` is pseudomonotone. -/
theorem isPseudomonotone_innerSL : IsPseudomonotone (innerSL ℝ : H → StrongDual ℝ H) :=
  isPseudomonotone_of_monotone_of_isHemicontinuous monotone_innerSL fun _ _ w ↦
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      ((innerSL ℝ : H →L[ℝ] StrongDual ℝ H).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))

/-- The Riesz operator `innerSL ℝ : H → StrongDual ℝ H` satisfies property `(S)_+`. -/
theorem tendsto_of_innerSL_limsup_le_zero {u : ℕ → H} {u₀ : H}
    (hsup : Filter.limsup (fun n ↦
      ((((innerSL ℝ (u n) : StrongDual ℝ H) - innerSL ℝ u₀) (u n - u₀) : ℝ) : EReal)) atTop ≤
      0) : Tendsto u atTop (𝓝 u₀) := by
  have hsq : ∀ n : ℕ, ((‖u n - u₀‖ ^ 2 : ℝ) : EReal) =
      ((((innerSL ℝ (u n) : StrongDual ℝ H) - innerSL ℝ u₀) (u n - u₀) : ℝ) : EReal) :=
    fun n ↦ by congr 1; rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left,
      real_inner_self_eq_norm_sq]
  have hlim_nn : 0 ≤ Filter.liminf (fun n ↦ ((‖u n - u₀‖ ^ 2 : ℝ) : EReal)) atTop :=
    le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ by exact_mod_cast sq_nonneg ‖u n - u₀‖)
  have htend_sq_e : Tendsto (fun n ↦ ((‖u n - u₀‖ ^ 2 : ℝ) : EReal)) atTop
      (𝓝 ((0 : ℝ) : EReal)) := by
    simpa only [EReal.coe_zero] using
      tendsto_of_le_liminf_of_limsup_le hlim_nn (by simpa only [hsq] using hsup)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (EReal.tendsto_coe.1 htend_sq_e))

/-- The Riesz operator `innerSL ℝ : H → StrongDual ℝ H` is semi-coercive relative to the
identity embedding and `normSeminorm ℝ H`. -/
theorem isSemiCoercive_innerSL :
    IsSemiCoercive (ContinuousLinearMap.id ℝ H) (innerSL ℝ : H → StrongDual ℝ H)
      (normSeminorm ℝ H) 1 0 0 :=
  ⟨zero_lt_one, ⟨1, zero_lt_one, fun _ ↦ by
    simp only [one_mul, coe_normSeminorm, ContinuousLinearMap.id_apply, le_add_iff_nonneg_right,
      norm_nonneg]⟩, fun _ ↦ by simp⟩

/-- For any continuous linear map `ι : V →L[ℝ] H` into a real inner product space `H`,
`ι.gelfandDual.comp ι : V → StrongDual ℝ V` is pseudomonotone. -/
theorem isPseudomonotone_gelfandDual_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ι : V →L[ℝ] H) : IsPseudomonotone (ι.gelfandDual.comp ι) := by
  refine isPseudomonotone_of_monotone_of_isHemicontinuous (fun u v ↦ ?_) (fun _ _ w ↦ ?_)
  · have h : ((ι.gelfandDual.comp ι u : StrongDual ℝ V) - ι.gelfandDual.comp ι v) (u - v) =
        ‖ι (u - v)‖ ^ 2 := by
      rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.gelfandDual_apply,
        ← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
    rw [h]; exact sq_nonneg _
  · exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp ((ι.gelfandDual.comp ι).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))

end InnerProductWitness

section InfiniteDimensionalWitness

/-- On the infinite-dimensional real Hilbert space `ℓ²`, `innerSL ℝ` is pseudomonotone. -/
theorem isPseudomonotone_innerSL_l2 :
    IsPseudomonotone (innerSL ℝ : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  isPseudomonotone_innerSL

/-- On the infinite-dimensional real Hilbert space `ℓ²`, `innerSL ℝ` is semi-coercive. -/
theorem isSemiCoercive_innerSL_l2 :
    IsSemiCoercive (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (innerSL ℝ : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 1 0 0 :=
  isSemiCoercive_innerSL

/-- On the infinite-dimensional real Hilbert space `ℓ²`, `v ↦ -(innerSL ℝ v)` is not
pseudomonotone (despite being continuous, bounded, and demicontinuous). -/
theorem not_isPseudomonotone_neg_innerSL_l2 :
    ¬ IsPseudomonotone (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -(innerSL ℝ v)) := by
  intro hpseudo
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (e n)) atTop (𝓝 (toWeakSpace ℝ _ 0)) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun ℓ ↦ ?_
    let y : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ _).symm ℓ
    have heval : ∀ n : ℕ, ℓ (e n) = y n := fun n ↦ by
      have h0 : ℓ (e n) = ⟪y, e n⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
      have h1 : ⟪y, lp.single 2 n (1 : ℝ)⟫_ℝ = ⟪y n, (1 : ℝ)⟫_ℝ :=
        lp.inner_single_right n (1 : ℝ) y
      rw [h0]; simpa [e] using h1
    have hy_sq : Summable fun n : ℕ ↦ y n ^ 2 := by
      have hs : Summable fun n : ℕ ↦ ⟪y n, y n⟫_ℝ := lp.summable_inner y y
      simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using hs
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (y n ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hy_sq.tendsto_atTop_zero
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hsqrt
    simpa only [heval, map_zero] using
      tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using hsqrt)
  have hdiag : ∀ n : ℕ, ((-innerSL ℝ (e n) : StrongDual ℝ _) (e n - 0)) = -1 := fun n ↦ by
    rw [sub_zero, neg_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    simp [e, lp.norm_single]
  have hsup : Filter.limsup (fun n ↦
      (((-innerSL ℝ (e n) : StrongDual ℝ _) (e n - 0) : ℝ) : EReal)) atTop ≤ 0 := by
    simp only [hdiag, EReal.coe_neg, EReal.coe_one, limsup_const]
    exact EReal.coe_le_coe_iff.2 (by norm_num)
  have hle := hpseudo.le_liminf he_weak hsup 0
  have h0 : (((-(innerSL ℝ (0 : lp (fun _ : ℕ ↦ ℝ) 2))) (0 - 0) : ℝ) : EReal) = 0 := by simp
  have hconst_eq : (fun n ↦ (((-innerSL ℝ (e n) : StrongDual ℝ _) (e n - 0) : ℝ) : EReal)) =
      fun _ ↦ (-1 : EReal) := by ext n; rw [hdiag n]; rfl
  rw [h0, hconst_eq, liminf_const] at hle
  exact (show ¬((0 : EReal) ≤ -1) by simp) hle

end InfiniteDimensionalWitness

section NontrivialCounterexamples

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem tendsto_inv_nat_smul (x₀ : V) :
    Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • x₀) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa only [zero_smul] using hc.smul_const x₀

variable [Nontrivial V]

/-- Every nontrivial real normed space admits an operator `V → StrongDual ℝ V` that is not
pseudomonotone. -/
theorem exists_not_isPseudomonotone : ∃ A : V → StrongDual ℝ V, ¬ IsPseudomonotone A := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, _, hℓ_apply⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.2 hx₀)
  let A : V → StrongDual ℝ V := fun v ↦ if v = 0 then ℓ else 0
  refine ⟨A, fun hA ↦ ?_⟩
  have hu_weak : Tendsto (fun n : ℕ ↦ toWeakSpace ℝ V (((1 : ℝ) / ((n : ℝ) + 1)) • x₀)) atTop
      (𝓝 (toWeakSpace ℝ V 0)) :=
    ((toWeakSpaceCLM ℝ V).continuous.tendsto 0).comp (tendsto_inv_nat_smul x₀)
  have hAu : ∀ n : ℕ, A (((1 : ℝ) / ((n : ℝ) + 1)) • x₀) = 0 := fun n ↦
    ite_eq_right_iff.2 fun h ↦ absurd h (smul_ne_zero (by positivity) hx₀)
  have hle := hA.le_liminf hu_weak
    (by simp only [hAu, zero_apply, EReal.coe_zero, limsup_const, le_refl]) (-x₀)
  have hA0 : A 0 = ℓ := ite_eq_left_iff.2 fun h ↦ absurd rfl h
  simp only [hAu, zero_apply, EReal.coe_zero, liminf_const, hA0, sub_neg_eq_add, zero_add,
    hℓ_apply, EReal.coe_nonpos] at hle
  exact (norm_pos_iff.2 hx₀).not_ge hle

/-- Every nontrivial real normed space admits an operator `V → StrongDual ℝ V` that is not
demicontinuous. -/
theorem exists_not_isDemicontinuous : ∃ A : V → StrongDual ℝ V, ¬ IsDemicontinuous A := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, _, hℓ_apply⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.2 hx₀)
  let A : V → StrongDual ℝ V := fun v ↦ if v = 0 then 0 else ℓ
  refine ⟨A, fun hA ↦ ?_⟩
  have htend := hA.tendsto_apply (tendsto_inv_nat_smul x₀) x₀
  have hconst : (fun n : ℕ ↦ A (((1 : ℝ) / ((n : ℝ) + 1)) • x₀) x₀) = fun _ ↦ ‖x₀‖ :=
    funext fun n ↦ by
      have hAn : A (((1 : ℝ) / ((n : ℝ) + 1)) • x₀) = ℓ :=
        ite_eq_right_iff.2 fun h ↦ absurd h (smul_ne_zero (by positivity) hx₀)
      rw [hAn]; simpa using hℓ_apply
  rw [hconst, show A 0 x₀ = 0 by simp [A]] at htend
  exact (norm_pos_iff.2 hx₀).ne' (tendsto_const_nhds_iff.1 htend)

/-- Every nontrivial real normed space admits an operator `V → StrongDual ℝ V` that is not
bounded on bounded sets. -/
theorem exists_not_isBoundedOperator : ∃ A : V → StrongDual ℝ V, ¬ IsBoundedOperator A := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  obtain ⟨ℓ, hℓ_norm, _⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.2 hx₀)
  let A : V → StrongDual ℝ V := fun v ↦ if v = 0 then 0 else ‖v‖⁻¹ • ℓ
  refine ⟨A, fun hA ↦ ?_⟩
  obtain ⟨M, hM⟩ := hA.exists_norm_le ‖x₀‖
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  obtain ⟨N, hN⟩ := exists_nat_gt (M * ‖x₀‖)
  let n : ℕ := N + 1; let v : V := ((1 : ℝ) / (n : ℝ)) • x₀
  have hv_norm : ‖v‖ = (1 / (n : ℝ)) * ‖x₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hv_le : ‖v‖ ≤ ‖x₀‖ := hv_norm ▸ mul_le_of_le_one_left hx₀_pos.le
    (div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 N) (by positivity))
  have hAv_norm : ‖A v‖ = (n : ℝ) / ‖x₀‖ := by
    have hAv : A v = ‖v‖⁻¹ • ℓ :=
      ite_eq_right_iff.2 fun h ↦ absurd h (smul_ne_zero (by positivity) hx₀)
    rw [hAv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), hℓ_norm, mul_one,
      hv_norm]
    field_simp [hx₀_pos.ne']
  have hlt : M < (n : ℝ) / ‖x₀‖ := (lt_div_iff₀ hx₀_pos).2
    (hN.trans (by exact_mod_cast Nat.lt_succ_self N))
  exact hlt.not_ge (hAv_norm ▸ hM v hv_le)

/-- On any nontrivial real normed space, the zero operator is not semi-coercive relative to `0`
and `normSeminorm ℝ V`. -/
theorem exists_not_isSemiCoercive :
    ∃ (ι : V →L[ℝ] V) (A : V → StrongDual ℝ V) (p : Seminorm ℝ V),
      ∀ c₀ c₁ c₂ : ℝ, ¬ IsSemiCoercive ι A p c₀ c₁ c₂ := by
  refine ⟨0, 0, normSeminorm ℝ V, fun c₀ c₁ c₂ h ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V); have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  obtain ⟨k, hk⟩ := exists_nat_gt ((max c₁ 0 + 1) / (c₀ * ‖x₀‖))
  let t : ℝ := (k : ℝ) + 1; have ht_pos : 0 < t := by positivity
  have hle := h.le_apply (t • x₀)
  have hp : normSeminorm ℝ V (t • x₀) = t * ‖x₀‖ := by
    rw [coe_normSeminorm, norm_smul, Real.norm_of_nonneg ht_pos.le]
  simp only [Pi.zero_apply, zero_apply, hp, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero] at hle
  have hgt : c₁ < c₀ * (t * ‖x₀‖) := by
    have hmul := (div_lt_iff₀ (mul_pos h.c₀_pos hx₀_pos)).1 (hk.trans (by simp [t] : (k : ℝ) < t))
    linarith [le_max_left c₁ 0]
  have hpos_prod := mul_pos (sub_pos.2 hgt) (mul_pos ht_pos hx₀_pos)
  nlinarith

end NontrivialCounterexamples

/-- On any nontrivial real Banach space `E`, `g t = t • v₀` with `g' t = v₀` belongs to
`W^{1,∞,2}(0, 2; E, E)` and witnesses the joint hypotheses of
`isW1pqOn_continuousOn_and_shift_eLpNorm_le`. -/
theorem isW1pqOn_linear_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] :
    ∃ (g g' : ℝ → E), IsW1pqOn (ContinuousLinearMap.id ℝ E) 0 2 ⊤ 2 g g' ∧
      0 < ∫ t in Ioo (0 : ℝ) 2, ‖g' t‖ ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let g : ℝ → E := fun t ↦ t • v₀; let g' : ℝ → E := fun _ ↦ v₀
  let _ := isFiniteMeasure_Ioo 0 2
  refine ⟨g, g', ⟨memLp_top_of_bound (continuous_id.smul continuous_const).aestronglyMeasurable
    (2 * ‖v₀‖) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _))),
    memLp_const v₀, ?_⟩, ?_⟩
  · have hloc : LocallyIntegrableOn g (Ioo (0 : ℝ) 2) volume :=
      (continuous_id.smul continuous_const : Continuous g).continuousOn.locallyIntegrableOn
        measurableSet_Ioo
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 2, HasLineDerivAt ℝ g (g' t) t 1 := fun t _ ↦ by
      have hd : HasDerivAt g (g' t) t := by
        simpa only [g, g', id_eq, one_smul] using (hasDerivAt_id t).smul_const v₀
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hd.hasFDerivAt.hasLineDerivAt 1
    simpa only [ContinuousLinearMap.id_apply] using hasWeakLineDerivOn_of_hasLineDerivAt hloc
      (continuous_const.continuousOn.locallyIntegrableOn measurableSet_Ioo) hderiv
  · have hv₀_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv₀)
    have hint : ∫ t in Ioo (0 : ℝ) 2, ‖g' t‖ ^ 2 = 2 * ‖v₀‖ ^ 2 := by
      simp [g', Measure.real, Real.volume_Ioo]
    rw [hint]; positivity

end Witnesses

end TauCeti.PDE
