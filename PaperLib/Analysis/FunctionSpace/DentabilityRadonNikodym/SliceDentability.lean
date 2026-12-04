module

public import PaperLib.Analysis.Normed.BanachRadonNikodym.Defs
public import Mathlib.Analysis.Convex.Uniform

import PaperLib.Analysis.LocallyConvex.MilmanConverse
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Open Half-Space Slices, Dentability, and Bush Embeddings

Open half-space slices, dentability, Mazur/Krein–Milman and uniform-convexity dentability, and
equivalence between hereditary dentability and failure of $\varepsilon$-separated bush embeddings
in real normed spaces, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`)
(`\label{sec:fda_slice_dentability}`).
-/

public section

namespace Analysis.SchauderPietschType

open Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise ZeroAtInfty

universe u

/-! ### Section 1: Open Half-Space Slices, Dentability, Strongly Exposed Points & w*-Dentability -/

section SlicesAndDentability

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open half-space slice of `C : Set E` for `f : StrongDual ℝ E` and `α : ℝ`
(`PaperLib.BanachRadonNikodym.slice`). -/
@[expose] def OpenHalfSpaceSlice (C : Set E) (f : StrongDual ℝ E) (α : ℝ) : Set E :=
  PaperLib.BanachRadonNikodym.slice C f α

/-- Definitional unfolding of `OpenHalfSpaceSlice`. -/
theorem openHalfSpaceSlice_def (C : Set E) (f : StrongDual ℝ E) (α : ℝ) :
    OpenHalfSpaceSlice C f α = PaperLib.BanachRadonNikodym.slice C f α := rfl

/-- Membership characterization of `OpenHalfSpaceSlice`. -/
@[simp, grind =] theorem mem_openHalfSpaceSlice_iff {C : Set E} {f : StrongDual ℝ E} {α : ℝ}
    {x : E} :
    x ∈ OpenHalfSpaceSlice C f α ↔
      x ∈ C ∧ BddAbove (f '' C) ∧ sSup (f '' C) - α < f x := Iff.rfl

/-- Every open half-space slice of `C` is a subset of `C`. -/
theorem openHalfSpaceSlice_subset {C : Set E} {f : StrongDual ℝ E} {α : ℝ} :
    OpenHalfSpaceSlice C f α ⊆ C := PaperLib.BanachRadonNikodym.slice_subset

/-- Any open half-space slice of the empty set is empty. -/
@[simp] theorem openHalfSpaceSlice_empty (f : StrongDual ℝ E) (α : ℝ) :
    OpenHalfSpaceSlice (∅ : Set E) f α = ∅ := PaperLib.BanachRadonNikodym.slice_empty f α

/-- Increasing the slice width `α` enlarges `OpenHalfSpaceSlice C f α`. -/
theorem openHalfSpaceSlice_mono_alpha {C : Set E} {f : StrongDual ℝ E} {α β : ℝ} (hαβ : α ≤ β) :
    OpenHalfSpaceSlice C f α ⊆ OpenHalfSpaceSlice C f β :=
  PaperLib.BanachRadonNikodym.slice_mono_alpha hαβ

/-- On a bounded set `C`, membership in `OpenHalfSpaceSlice C f α` drops `BddAbove`. -/
theorem mem_openHalfSpaceSlice_iff_of_isBounded {C : Set E} (hC : Bornology.IsBounded C)
    {f : StrongDual ℝ E} {α : ℝ} {x : E} :
    x ∈ OpenHalfSpaceSlice C f α ↔ x ∈ C ∧ sSup (f '' C) - α < f x :=
  PaperLib.BanachRadonNikodym.mem_slice_iff_of_isBounded hC

/-- Any open half-space slice of a nonempty bounded set with `0 < α` is nonempty. -/
theorem openHalfSpaceSlice_nonempty_of_isBounded {C : Set E} (hCne : C.Nonempty)
    (hC : Bornology.IsBounded C) (f : StrongDual ℝ E) {α : ℝ} (hα : 0 < α) :
    (OpenHalfSpaceSlice C f α).Nonempty :=
  PaperLib.BanachRadonNikodym.slice_nonempty_of_isBounded hCne hC f hα

/-- Continuous linear equivalences transport open half-space slices via the dual pullback. -/
theorem image_openHalfSpaceSlice_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (C : Set E) (f : StrongDual ℝ E)
    (α : ℝ) :
    e '' OpenHalfSpaceSlice C f α =
      OpenHalfSpaceSlice (e '' C) (f.comp e.symm.toContinuousLinearMap) α :=
  PaperLib.BanachRadonNikodym.image_slice_continuousLinearEquiv e C f α

/-- Weak-$*$ open half-space slice of `A : Set (StrongDual ℝ E)` at `x : E` of width `α : ℝ`. -/
@[expose] def WeakStarHalfSpaceSlice (A : Set (StrongDual ℝ E)) (x : E) (α : ℝ) :
    Set (StrongDual ℝ E) :=
  { f ∈ A | BddAbove ((fun g : StrongDual ℝ E ↦ g x) '' A) ∧
    sSup ((fun g : StrongDual ℝ E ↦ g x) '' A) - α < f x }

/-- Definitional unfolding of `WeakStarHalfSpaceSlice`. -/
theorem weakStarHalfSpaceSlice_def (A : Set (StrongDual ℝ E)) (x : E) (α : ℝ) :
    WeakStarHalfSpaceSlice A x α =
      { f ∈ A | BddAbove ((fun g : StrongDual ℝ E ↦ g x) '' A) ∧
        sSup ((fun g : StrongDual ℝ E ↦ g x) '' A) - α < f x } := rfl

/-- Membership characterization of `WeakStarHalfSpaceSlice`. -/
@[simp, grind =] theorem mem_weakStarHalfSpaceSlice_iff {A : Set (StrongDual ℝ E)} {x : E} {α : ℝ}
    {f : StrongDual ℝ E} :
    f ∈ WeakStarHalfSpaceSlice A x α ↔
      f ∈ A ∧ BddAbove ((fun g : StrongDual ℝ E ↦ g x) '' A) ∧
        sSup ((fun g : StrongDual ℝ E ↦ g x) '' A) - α < f x := Iff.rfl

/-- Every weak-$*$ half-space slice of `A` is a subset of `A`. -/
theorem weakStarHalfSpaceSlice_subset {A : Set (StrongDual ℝ E)} {x : E} {α : ℝ} :
    WeakStarHalfSpaceSlice A x α ⊆ A := fun _ hf ↦ hf.1

/-- Any weak-$*$ half-space slice of the empty set is empty. -/
@[simp] theorem weakStarHalfSpaceSlice_empty (x : E) (α : ℝ) :
    WeakStarHalfSpaceSlice (∅ : Set (StrongDual ℝ E)) x α = ∅ :=
  subset_empty_iff.mp weakStarHalfSpaceSlice_subset

/-- Increasing the slice width `α` enlarges `WeakStarHalfSpaceSlice A x α`. -/
theorem weakStarHalfSpaceSlice_mono_alpha {A : Set (StrongDual ℝ E)} {x : E} {α β : ℝ}
    (hαβ : α ≤ β) : WeakStarHalfSpaceSlice A x α ⊆ WeakStarHalfSpaceSlice A x β :=
  fun _ ⟨hfA, hbdd, hlt⟩ ↦ ⟨hfA, hbdd, by linarith⟩

/-- Evaluation at `x : E` is bounded above on any norm-bounded subset of `StrongDual ℝ E`. -/
theorem bddAbove_eval_of_isBounded {A : Set (StrongDual ℝ E)}
    (hA : Bornology.IsBounded A) (x : E) :
    BddAbove ((fun g : StrongDual ℝ E ↦ g x) '' A) := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : StrongDual ℝ E)
  refine ⟨max R 0 * ‖x‖, ?_⟩; rintro _ ⟨g, hgA, rfl⟩
  exact (Real.le_norm_self _).trans ((g.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((mem_closedBall_zero_iff.mp (hR hgA)).trans (le_max_left R 0))
      (norm_nonneg x)))

/-- On a bounded set `A ⊆ StrongDual ℝ E`, `WeakStarHalfSpaceSlice` drops `BddAbove`. -/
theorem mem_weakStarHalfSpaceSlice_iff_of_isBounded {A : Set (StrongDual ℝ E)}
    (hA : Bornology.IsBounded A) {x : E} {α : ℝ} {f : StrongDual ℝ E} :
    f ∈ WeakStarHalfSpaceSlice A x α ↔
      f ∈ A ∧ sSup ((fun g : StrongDual ℝ E ↦ g x) '' A) - α < f x := by
  simp [bddAbove_eval_of_isBounded hA x]

/-- Every weak-$*$ half-space slice of a nonempty norm-bounded set with `0 < α` is nonempty. -/
theorem weakStarHalfSpaceSlice_nonempty_of_isBounded {A : Set (StrongDual ℝ E)}
    (hAne : A.Nonempty) (hA : Bornology.IsBounded A) (x : E) {α : ℝ} (hα : 0 < α) :
    (WeakStarHalfSpaceSlice A x α).Nonempty := by
  have hbdd := bddAbove_eval_of_isBounded hA x
  obtain ⟨_, ⟨f, hfA, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup (hAne.image fun g : StrongDual ℝ E ↦ g x) (sub_lt_self _ hα)
  exact ⟨f, hfA, hbdd, hlt⟩

private theorem weakStarHalfSpaceSlice_eq_openHalfSpaceSlice (A : Set (StrongDual ℝ E))
    (x : E) (α : ℝ) :
    WeakStarHalfSpaceSlice A x α =
      OpenHalfSpaceSlice A (NormedSpace.inclusionInDoubleDual ℝ E x) α := rfl

/-- A subset `C : Set E` is **dentable** if (when nonempty) it has nonempty bounded open
half-space slices of arbitrarily small positive diameter. -/
@[expose] def IsDentableSubset (C : Set E) : Prop :=
  ∀ ε > 0, C.Nonempty → ∃ (f : StrongDual ℝ E) (α : ℝ), 0 < α ∧
    (OpenHalfSpaceSlice C f α).Nonempty ∧ Bornology.IsBounded (OpenHalfSpaceSlice C f α) ∧
    Metric.diam (OpenHalfSpaceSlice C f α) < ε

/-- Definitional unfolding of `IsDentableSubset`. -/
theorem isDentableSubset_def (C : Set E) :
    IsDentableSubset C =
      (∀ ε > 0, C.Nonempty → ∃ (f : StrongDual ℝ E) (α : ℝ), 0 < α ∧
        (OpenHalfSpaceSlice C f α).Nonempty ∧ Bornology.IsBounded (OpenHalfSpaceSlice C f α) ∧
        Metric.diam (OpenHalfSpaceSlice C f α) < ε) := rfl

/-- Logical characterization of `IsDentableSubset`. -/
@[grind =] theorem isDentableSubset_iff (C : Set E) :
    IsDentableSubset C ↔
      ∀ ε > 0, C.Nonempty → ∃ (f : StrongDual ℝ E) (α : ℝ), 0 < α ∧
        (OpenHalfSpaceSlice C f α).Nonempty ∧ Bornology.IsBounded (OpenHalfSpaceSlice C f α) ∧
        Metric.diam (OpenHalfSpaceSlice C f α) < ε := Iff.rfl

/-- The empty set is vacuously dentable. -/
@[simp] theorem isDentableSubset_empty : IsDentableSubset (∅ : Set E) := fun _ _ hne ↦
  absurd hne not_nonempty_empty

/-- Rieffel's characterization of dentability on bounded sets. -/
theorem isDentableSubset_iff_exists_notMem_closure_convexHull {C : Set E}
    (hC : Bornology.IsBounded C) :
    IsDentableSubset C ↔
      ∀ ε > 0, C.Nonempty → ∃ x ∈ C, x ∉ closure (convexHull ℝ (C \ Metric.ball x ε)) := by
  constructor
  · intro hdent ε hε hCne; obtain ⟨f, α, _, ⟨x, hx⟩, hbdd, hdiam⟩ := hdent ε hε hCne
    refine ⟨x, hx.1, fun hmem ↦ ?_⟩
    have hsub : C \ Metric.ball x ε ⊆ { y | f y ≤ sSup (f '' C) - α } := fun y ⟨hyC, hyb⟩ ↦
      by_contra fun hlt ↦ hyb (Metric.mem_ball.mpr
        ((Metric.dist_le_diam_of_mem hbdd ⟨hyC, hx.2.1, not_le.mp hlt⟩ hx).trans_lt hdiam))
    have hle : f x ≤ sSup (f '' C) - α := (closure_minimal (convexHull_min hsub
      ((convex_Iic _).linear_preimage f.toLinearMap)) (isClosed_Iic.preimage f.continuous)) hmem
    linarith [hx.2.2]
  · intro hex ε hε hCne; obtain ⟨x, hxC, hxnot⟩ := hex (ε / 3) (by positivity) hCne
    obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _).closure isClosed_closure hxnot
    have hbdd : BddAbove (f '' C) := (f.lipschitzWith.isBounded_image hC).bddAbove
    let α : ℝ := sSup (f '' C) - u
    have hslice_sub : OpenHalfSpaceSlice C f α ⊆ Metric.ball x (ε / 3) := fun y ⟨hyC, _, hygt⟩ ↦
      by_contra fun hyball ↦
        have hyu := hfu y (subset_closure (subset_convexHull ℝ _ ⟨hyC, hyball⟩))
        by dsimp [α] at hygt; linarith
    have hdiam : Metric.diam (OpenHalfSpaceSlice C f α) ≤ 2 * (ε / 3) :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦
        (dist_triangle y x z).trans (by
          linarith [Metric.mem_ball.mp (hslice_sub hy), Metric.mem_ball'.mp (hslice_sub hz)])
    exact ⟨f, α, sub_pos.mpr (hux.trans_le (le_csSup hbdd ⟨x, hxC, rfl⟩)),
      ⟨x, hxC, hbdd, by dsimp [α]; linarith⟩, hC.subset openHalfSpaceSlice_subset,
      hdiam.trans_lt (by linarith)⟩

private theorem isDentableSubset_image_of_cle {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {C : Set E}
    (hdent : IsDentableSubset C) : IsDentableSubset (e '' C) := by
  intro ε hε ⟨_, x₀, hx₀, _⟩; let M : ℝ := max ‖(e : E →L[ℝ] F)‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨f, α, hα, hslice_ne, hslice_bdd, hdiam⟩ := hdent (ε / M) (div_pos hε hM) ⟨x₀, hx₀⟩
  let g : StrongDual ℝ F := f.comp e.symm.toContinuousLinearMap
  have himg : OpenHalfSpaceSlice (e '' C) g α = e '' OpenHalfSpaceSlice C f α :=
    (image_openHalfSpaceSlice_continuousLinearEquiv e C f α).symm
  refine ⟨g, α, hα, himg ▸ hslice_ne.image e,
    himg ▸ (e : E →L[ℝ] F).lipschitzWith.isBounded_image hslice_bdd, ?_⟩; rw [himg]
  have hdiam_le : Metric.diam (e '' OpenHalfSpaceSlice C f α) ≤
      M * Metric.diam (OpenHalfSpaceSlice C f α) := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hM.le Metric.diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    calc dist (e x) (e y) = ‖(e : E →L[ℝ] F) (x - y)‖ := by rw [dist_eq_norm, ← map_sub]; rfl
      _ ≤ ‖(e : E →L[ℝ] F)‖ * ‖x - y‖ := (e : E →L[ℝ] F).le_opNorm _
      _ ≤ M * Metric.diam (OpenHalfSpaceSlice C f α) := mul_le_mul (le_max_left _ _)
          ((dist_eq_norm x y).symm.le.trans (Metric.dist_le_diam_of_mem hslice_bdd hx hy))
          (norm_nonneg _) hM.le
  exact (hdiam_le.trans_lt (mul_lt_mul_of_pos_left hdiam hM)).trans_eq (mul_div_cancel₀ _ hM.ne')

/-- Continuous linear equivalences preserve dentability of subsets. -/
theorem ContinuousLinearEquiv.isDentableSubset_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (C : Set E) :
    IsDentableSubset C ↔ IsDentableSubset (e '' C) :=
  ⟨isDentableSubset_image_of_cle e, fun hdent ↦ by
    have hback := isDentableSubset_image_of_cle e.symm hdent
    rwa [show e.symm '' (e '' C) = C by ext z; simp] at hback⟩

/-- A subset `A : Set (StrongDual ℝ E)` is **weak-$*$ dentable** if (when nonempty) it admits
nonempty bounded weak-$*$ half-space slices of arbitrarily small positive norm-diameter. -/
@[expose] def IsWeakStarDentableSubset (A : Set (StrongDual ℝ E)) : Prop :=
  ∀ ε > 0, A.Nonempty → ∃ (x : E) (α : ℝ), 0 < α ∧
    (WeakStarHalfSpaceSlice A x α).Nonempty ∧ Bornology.IsBounded (WeakStarHalfSpaceSlice A x α) ∧
    Metric.diam (WeakStarHalfSpaceSlice A x α) < ε

/-- Definitional unfolding of `IsWeakStarDentableSubset`. -/
theorem isWeakStarDentableSubset_def (A : Set (StrongDual ℝ E)) :
    IsWeakStarDentableSubset A =
      (∀ ε > 0, A.Nonempty → ∃ (x : E) (α : ℝ), 0 < α ∧
        (WeakStarHalfSpaceSlice A x α).Nonempty ∧
        Bornology.IsBounded (WeakStarHalfSpaceSlice A x α) ∧
        Metric.diam (WeakStarHalfSpaceSlice A x α) < ε) := rfl

/-- Logical characterization of `IsWeakStarDentableSubset`. -/
@[grind =] theorem isWeakStarDentableSubset_iff (A : Set (StrongDual ℝ E)) :
    IsWeakStarDentableSubset A ↔
      ∀ ε > 0, A.Nonempty → ∃ (x : E) (α : ℝ), 0 < α ∧
        (WeakStarHalfSpaceSlice A x α).Nonempty ∧
        Bornology.IsBounded (WeakStarHalfSpaceSlice A x α) ∧
        Metric.diam (WeakStarHalfSpaceSlice A x α) < ε := Iff.rfl

/-- The empty subset of `StrongDual ℝ E` is vacuously weak-$*$ dentable. -/
@[simp] theorem isWeakStarDentableSubset_empty :
    IsWeakStarDentableSubset (∅ : Set (StrongDual ℝ E)) := fun _ _ hne ↦
  absurd hne not_nonempty_empty

/-- Every weak-$*$ dentable subset of `StrongDual ℝ E` is norm dentable. -/
theorem IsWeakStarDentableSubset.isDentableSubset {A : Set (StrongDual ℝ E)}
    (hA : IsWeakStarDentableSubset A) : IsDentableSubset A := fun ε hε hAne ↦ by
  obtain ⟨x, α, hα, hne, hbdd, hdiam⟩ := hA ε hε hAne
  exact ⟨NormedSpace.inclusionInDoubleDual ℝ E x, α, hα,
    by simpa only [weakStarHalfSpaceSlice_eq_openHalfSpaceSlice] using hne,
    by simpa only [weakStarHalfSpaceSlice_eq_openHalfSpaceSlice] using hbdd,
    by simpa only [weakStarHalfSpaceSlice_eq_openHalfSpaceSlice] using hdiam⟩

/-- Predicate stating that `x : E` is a strongly exposed point of `C : Set E`. -/
@[expose] def IsStronglyExposedPoint (C : Set E) (x : E) : Prop :=
  x ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ C

/-- Definitional unfolding of `IsStronglyExposedPoint`. -/
theorem isStronglyExposedPoint_def (C : Set E) (x : E) :
    IsStronglyExposedPoint C x =
      (x ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ C) := rfl

/-- Logical characterization of `IsStronglyExposedPoint`. -/
@[simp, grind =] theorem isStronglyExposedPoint_iff (C : Set E) (x : E) :
    IsStronglyExposedPoint C x ↔
      x ∈ PaperLib.BanachRadonNikodym.stronglyExposedPoints ℝ C := Iff.rfl

/-- Every strongly exposed point of `C` is a denting point of `C`. -/
theorem IsStronglyExposedPoint.mem_dentingPoints {C : Set E} {x : E}
    (hx : IsStronglyExposedPoint C x) : x ∈ PaperLib.BanachRadonNikodym.dentingPoints C :=
  PaperLib.BanachRadonNikodym.stronglyExposedPoints_subset_dentingPoints hx

/-- A set whose nonempty case admits a denting point is dentable. -/
theorem isDentableSubset_of_nonempty_dentingPoints {C : Set E}
    (hdent : C.Nonempty → (PaperLib.BanachRadonNikodym.dentingPoints C).Nonempty) :
    IsDentableSubset C := by
  intro ε hε hCne; obtain ⟨x, hx⟩ := hdent hCne
  obtain ⟨f, α, hα, hxslice, hbdd, hdiam⟩ :=
    (PaperLib.BanachRadonNikodym.mem_dentingPoints_iff_exists_slice_diam.mp hx).2 ε hε
  exact ⟨f, α, hα, ⟨x, hxslice⟩, hbdd, hdiam⟩

/-- Any set possessing a strongly exposed point is dentable. -/
theorem IsStronglyExposedPoint.isDentableSubset {C : Set E} {x : E}
    (hx : IsStronglyExposedPoint C x) : IsDentableSubset C :=
  isDentableSubset_of_nonempty_dentingPoints fun _ ↦ ⟨x, hx.mem_dentingPoints⟩

end SlicesAndDentability

/-! ### Section 2: Compact & Uniformly Convex Dentability -/

section CompactAndUniformConvex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isCompact_convexHull_of_finite {t : Set E} (ht : t.Finite) :
    IsCompact (convexHull ℝ t) := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | _
  · simp
  let F : Finset E := ht.toFinset; have hF : (F : Set E) = t := ht.coe_toFinset
  let Δ : Set (F → ℝ) := (⋂ i : F, { w : F → ℝ | 0 ≤ w i }) ∩ { w : F → ℝ | ∑ i : F, w i = 1 }
  have hΔ_closed : IsClosed Δ :=
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum' Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const)
  have hΔ_compact : IsCompact Δ :=
    (isCompact_pi_infinite fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hΔ_closed fun w hw i ↦ ⟨mem_iInter.mp hw.1 i,
        (Finset.single_le_sum (fun j _ ↦ mem_iInter.mp hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
  let Φ : (F → ℝ) → E := fun w ↦ ∑ i : F, w i • (i : E)
  have himg_eq : Φ '' Δ = convexHull ℝ t := by
    refine subset_antisymm ?_ (convexHull_min (fun x hx ↦ ?_) ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact (convex_convexHull ℝ t).sum_mem (fun i _ ↦ mem_iInter.mp hw.1 i) hw.2 fun i _ ↦
        subset_convexHull ℝ t (hF ▸ i.2)
    · let i₀ : F := ⟨x, ht.mem_toFinset.mpr hx⟩
      refine ⟨Pi.single i₀ 1, ⟨mem_iInter.mpr fun i ↦ by
        by_cases hi : i = i₀ <;> simp [hi], by simp⟩, ?_⟩
      dsimp [Φ]; rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro i _ hi; simp [hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
      refine ⟨fun i ↦ a * w₁ i + b * w₂ i, ⟨mem_iInter.mpr fun i ↦ add_nonneg (mul_nonneg ha
        (mem_iInter.mp hw₁.1 i)) (mul_nonneg hb (mem_iInter.mp hw₂.1 i)), ?_⟩, ?_⟩
      · change ∑ i : F, (a * w₁ i + b * w₂ i) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁.2, hw₂.2]; linarith
      · dsimp [Φ]; simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  exact himg_eq ▸ hΔ_compact.image (continuous_finset_sum' Finset.univ fun i _ ↦
    (continuous_apply i).smul continuous_const)

/-- **Mazur's total boundedness lemma**: `convexHull ℝ K` is totally bounded when `K` is. -/
theorem totallyBounded_convexHull {K : Set E} (hK : TotallyBounded K) :
    TotallyBounded (convexHull ℝ K) := by
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK (ε / 2) (half_pos hε)
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_convexHull_of_finite ht_fin).totallyBounded (ε / 2) (half_pos hε)
  refine ⟨s, hs_fin, ?_⟩
  let B : Set E := { z : E | ∃ u ∈ convexHull ℝ t, dist z u < ε / 2 }
  have hB_conv : Convex ℝ B := by
    rintro z₁ ⟨u₁, hu₁, hz₁⟩ z₂ ⟨u₂, hu₂, hz₂⟩ a b ha hb hab
    refine ⟨a • u₁ + b • u₂, (convex_convexHull ℝ t) hu₁ hu₂ ha hb hab, ?_⟩
    rw [dist_eq_norm, show (a • z₁ + b • z₂) - (a • u₁ + b • u₂) =
      a • (z₁ - u₁) + b • (z₂ - u₂) by simp only [smul_sub]; abel]
    have hle : ‖a • (z₁ - u₁) + b • (z₂ - u₂)‖ ≤ a * dist z₁ u₁ + b * dist z₂ u₂ :=
      (norm_add_le _ _).trans (by
        simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, dist_eq_norm]; rfl)
    refine hle.trans_lt ?_
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hz₂
    · have := mul_lt_mul_of_pos_left hz₁ ha_pos; have := mul_le_mul_of_nonneg_left hz₂.le hb
      have : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
      linarith
  intro z hz
  obtain ⟨u, huS, hzu⟩ := convexHull_min (fun x hxK ↦ by
    obtain ⟨y, hy_mem, hy_ball⟩ := mem_iUnion₂.mp (ht_cov hxK)
    exact ⟨y, subset_convexHull ℝ t hy_mem, Metric.mem_ball.mp hy_ball⟩) hB_conv hz
  obtain ⟨w, hws, huw⟩ := mem_iUnion₂.mp (hs_cov huS)
  exact mem_iUnion₂.mpr ⟨w, hws, Metric.mem_ball.mpr
    ((dist_triangle z u w).trans_lt (by linarith [Metric.mem_ball.mp huw]))⟩

/-- **Mazur's compactness theorem**: in `[CompleteSpace E]`, `closure (convexHull ℝ K)` is compact
whenever `K` is compact. -/
theorem isCompact_closure_convexHull_of_isCompact [CompleteSpace E] {K : Set E}
    (hK : IsCompact K) : IsCompact (closure (convexHull ℝ K)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull hK.totallyBounded).closure, isClosed_closure.isComplete⟩

/-- Every extreme point of a compact convex subset of a real normed space is a denting point. -/
theorem IsCompact.extremePoints_subset_dentingPoints {B : Set E} (hBconv : Convex ℝ B)
    (hB : IsCompact B) :
    B.extremePoints ℝ ⊆ PaperLib.BanachRadonNikodym.dentingPoints B := fun x hx ↦
  ⟨hx.1, fun ε hε hxmem ↦ by
    let B₀ : Set E := closure (convexHull ℝ (B \ Metric.ball x ε))
    have hK₀ : IsCompact (B \ Metric.ball x ε) :=
      hB.of_isClosed_subset (hB.isClosed.sdiff Metric.isOpen_ball) Set.sdiff_subset
    have hB₀_sub : B₀ ⊆ B :=
      hB.isClosed.closure_subset_iff.mpr (convexHull_min Set.sdiff_subset hBconv)
    exact (hK₀.extremePoints_closure_convexHull_subset (hB.of_isClosed_subset isClosed_closure
      hB₀_sub) (inter_extremePoints_subset_extremePoints_of_subset hB₀_sub ⟨hxmem, hx⟩)).2
      (Metric.mem_ball_self hε)⟩

private theorem isCompact_dentingPoints_nonempty_of_completeSpace [CompleteSpace E] {K : Set E}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    (PaperLib.BanachRadonNikodym.dentingPoints K).Nonempty := by
  have hB_comp := isCompact_closure_convexHull_of_isCompact hK
  obtain ⟨x, hxB⟩ := hB_comp.extremePoints_nonempty
    (hKne.mono ((subset_convexHull ℝ K).trans subset_closure))
  have hx_dent_B := IsCompact.extremePoints_subset_dentingPoints
    (convex_convexHull ℝ K).closure hB_comp hxB
  exact ⟨x, hK.extremePoints_closure_convexHull_subset hB_comp hxB, fun ε hε hxcl ↦
    hx_dent_B.2 ε hε (closure_mono (convexHull_mono
      (Set.sdiff_subset_sdiff_left ((subset_convexHull ℝ K).trans subset_closure))) hxcl)⟩

/-- Every nonempty compact subset of a real normed space admits a denting point (via
`UniformSpace.Completion.toComplL`). -/
theorem IsCompact.dentingPoints_nonempty {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) :
    (PaperLib.BanachRadonNikodym.dentingPoints K).Nonempty := by
  let ι : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hisom : Isometry ι := UniformSpace.Completion.toComplₗᵢ.isometry
  obtain ⟨_, ⟨x, hxK, rfl⟩, hx_dent'⟩ :=
    isCompact_dentingPoints_nonempty_of_completeSpace (hK.image ι.continuous) (hKne.image ι)
  refine ⟨x, hxK, fun ε hε hxcl ↦ ?_⟩
  have hsub : ι '' (K \ Metric.ball x ε) ⊆ (ι '' K) \ Metric.ball (ι x) ε := by
    rintro _ ⟨y, ⟨hyK, hyball⟩, rfl⟩
    exact ⟨⟨y, hyK, rfl⟩, fun hyb ↦ hyball (by simpa [Metric.mem_ball, hisom.dist_eq] using hyb)⟩
  have himg : ι '' convexHull ℝ (K \ Metric.ball x ε) =
      convexHull ℝ (ι '' (K \ Metric.ball x ε)) := ι.toLinearMap.image_convexHull _
  have hz := image_closure_subset_closure_image ι.continuous ⟨x, hxcl, rfl⟩
  rw [himg] at hz; exact hx_dent' ε hε (closure_mono (convexHull_mono hsub) hz)

/-- Every compact subset of a real normed space is dentable. -/
theorem isDentableSubset_of_isCompact {K : Set E} (hK : IsCompact K) : IsDentableSubset K :=
  isDentableSubset_of_nonempty_dentingPoints fun hKne ↦ IsCompact.dentingPoints_nonempty hK hKne

/-- Every totally bounded subset of a real normed space is dentable. -/
theorem isDentableSubset_of_totallyBounded {S : Set E} (hS : TotallyBounded S) :
    IsDentableSubset S := by
  intro ε hε hSne
  let ι : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hisom : Isometry ι := UniformSpace.Completion.toComplₗᵢ.isometry
  let K' : Set (UniformSpace.Completion E) := closure (ι '' S)
  have hK'_comp : IsCompact K' := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(hS.image ι.uniformContinuous).closure, isClosed_closure.isComplete⟩
  obtain ⟨g, α, hα, ⟨z, hz_sl⟩, hbdd', hdiam'⟩ :=
    isDentableSubset_of_isCompact hK'_comp ε hε ((hSne.image ι).mono subset_closure)
  let f : StrongDual ℝ E := g.comp ι
  have hf_img : f '' S = g '' (ι '' S) := by ext r; simp [f, Set.image_image]
  have hbdd_S : BddAbove (g '' (ι '' S)) :=
    (g.lipschitzWith.isBounded_image (hK'_comp.isBounded.subset subset_closure)).bddAbove
  have hbdd_K' : BddAbove (g '' K') := (g.lipschitzWith.isBounded_image hK'_comp.isBounded).bddAbove
  have hf_sup : sSup (f '' S) = sSup (g '' K') := by
    rw [hf_img]
    exact le_antisymm (csSup_le_csSup hbdd_K' ((hSne.image ι).image g) (image_mono subset_closure))
      (csSup_le ((hSne.image ι |>.mono subset_closure).image g) fun _ ⟨y, hyK', hyeq⟩ ↦
        hyeq ▸ (closure_minimal (fun w hw ↦ le_csSup hbdd_S ⟨w, hw, rfl⟩)
          (isClosed_Iic.preimage g.continuous)) hyK')
  obtain ⟨_, ⟨x, hxS, rfl⟩, hx_open⟩ :=
    (closure_inter_open_nonempty_iff (isOpen_lt continuous_const g.continuous)).mp
      ⟨z, hz_sl.1, hz_sl.2.2⟩
  have hslice_sub : ι '' OpenHalfSpaceSlice S f α ⊆ OpenHalfSpaceSlice K' g α := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨subset_closure ⟨y, hy.1, rfl⟩, hbdd_K', hf_sup ▸ hy.2.2⟩
  refine ⟨f, α, hα, ⟨x, hxS, hf_img ▸ hbdd_S, hf_sup ▸ hx_open⟩,
    hS.isBounded.subset openHalfSpaceSlice_subset, (Metric.diam_le_of_forall_dist_le
      Metric.diam_nonneg fun a ha b hb ↦ by
        rw [← hisom.dist_eq a b]
        exact Metric.dist_le_diam_of_mem hbdd' (hslice_sub ⟨a, ha, rfl⟩)
          (hslice_sub ⟨b, hb, rfl⟩)).trans_lt hdiam'⟩

/-- In `[UniformConvexSpace E]`, every `x ∈ Metric.sphere c r` (`r > 0`) is strongly exposed in
`Metric.closedBall c r` and lies in arbitrarily small open half-space slices. -/
theorem uniformConvex_closedBall_boundary_stronglyExposed_slices [UniformConvexSpace E]
    {c x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.sphere c r) :
    IsStronglyExposedPoint (Metric.closedBall c r) x ∧
      ∀ ε > 0, ∃ (f : StrongDual ℝ E) (α : ℝ),
        0 < α ∧ x ∈ OpenHalfSpaceSlice (Metric.closedBall c r) f α ∧
        Bornology.IsBounded (OpenHalfSpaceSlice (Metric.closedBall c r) f α) ∧
        Metric.diam (OpenHalfSpaceSlice (Metric.closedBall c r) f α) < ε := by
  have hx_norm : ‖x - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hx_cb : x ∈ Metric.closedBall c r := Metric.sphere_subset_closedBall hx
  obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector ℝ (x - c) fun h0 ↦ by rw [h0] at hx_norm; linarith
  rw [hx_norm] at hfx; change f (x - c) = r at hfx
  have hf_max : ∀ y ∈ Metric.closedBall c r, f y ≤ f x := fun y hy ↦ by
    have h1 : f (y - c) ≤ r := (Real.le_norm_self _).trans ((f.le_opNorm _).trans
      (by rw [hf_norm, one_mul]; simpa [Metric.mem_closedBall, dist_eq_norm] using hy))
    have hsub : f y - f x = f (y - c) - f (x - c) := by rw [map_sub, map_sub]; ring
    linarith
  have hbdd : BddAbove (f '' Metric.closedBall c r) :=
    (f.lipschitzWith.isBounded_image Metric.isBounded_closedBall).bddAbove
  have hsup : sSup (f '' Metric.closedBall c r) = f x := le_antisymm
    (csSup_le ((Metric.nonempty_closedBall.mpr hr.le).image f)
      (by rintro _ ⟨z, hz, rfl⟩; exact hf_max z hz))
    (le_csSup hbdd ⟨x, hx_cb, rfl⟩)
  have hslice_ball : ∀ η > 0, ∃ α > 0,
      PaperLib.BanachRadonNikodym.slice (Metric.closedBall c r) f α ⊆ Metric.ball x η :=
    fun η hη ↦ by
    obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub E hη r
    refine ⟨δ, hδ, fun y hy ↦ by_contra fun hnot ↦ ?_⟩
    have hfy : f x - δ < f y := by simpa [hsup] using hy.2.2
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    have hsum_le := huc (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy.1) hx_norm.le
      (by simpa [sub_sub_sub_cancel_right] using hnot)
    have hf_sum : f (y - c) + f (x - c) ≤ 2 * r - δ :=
      ((map_add f _ _).symm ▸ (Real.le_norm_self _).trans (f.le_opNorm _)).trans
        (by rw [hf_norm, one_mul]; exact hsum_le)
    have hdiff2 : f y - f x = f (y - c) - f (x - c) := by rw [map_sub, map_sub]; ring
    linarith
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · rw [isStronglyExposedPoint_iff,
      PaperLib.BanachRadonNikodym.mem_stronglyExposedPoints_iff_slice]
    exact ⟨hx_cb, f, hf_max, hslice_ball⟩
  · obtain ⟨α, hα, hsub⟩ := hslice_ball (ε / 3) (by positivity)
    have hdiam_le : Metric.diam (OpenHalfSpaceSlice (Metric.closedBall c r) f α) ≤ 2 * (ε / 3) :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦
        (dist_triangle y x z).trans (by
          linarith [Metric.mem_ball.mp (hsub hy), Metric.mem_ball'.mp (hsub hz)])
    exact ⟨f, α, hα, ⟨hx_cb, hbdd, by rw [hsup]; linarith⟩,
      Metric.isBounded_closedBall.subset openHalfSpaceSlice_subset, hdiam_le.trans_lt (by linarith)⟩

/-- Every bounded subset of a uniformly convex real normed space is dentable. -/
theorem isDentableSubset_of_uniformConvexSpace [UniformConvexSpace E] {C : Set E}
    (hC : Bornology.IsBounded C) : IsDentableSubset C := by
  intro ε hε hCne
  have hnorm_bdd : BddAbove ((fun y : E ↦ ‖y‖) '' C) := by
    obtain ⟨r, hr⟩ := hC.subset_closedBall (0 : E)
    exact ⟨max r 0, by rintro _ ⟨y, hyC, rfl⟩; exact
      (mem_closedBall_zero_iff.mp (hr hyC)).trans (le_max_left r 0)⟩
  let R : ℝ := sSup ((fun y : E ↦ ‖y‖) '' C)
  have hR_ge : ∀ y ∈ C, ‖y‖ ≤ R := fun y hyC ↦ le_csSup hnorm_bdd ⟨y, hyC, rfl⟩
  obtain ⟨y₀, hy₀⟩ := hCne
  rcases eq_or_lt_of_le ((norm_nonneg y₀).trans (hR_ge y₀ hy₀)) with hR0 | hR_pos
  · have hC_zero : ∀ y ∈ C, y = 0 := fun y hyC ↦ norm_le_zero_iff.mp (by linarith [hR_ge y hyC])
    have hbdd0 : BddAbove ((0 : StrongDual ℝ E) '' C) := ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
    have hsup0 : sSup ((0 : StrongDual ℝ E) '' C) = 0 :=
      le_antisymm (csSup_le ⟨0, y₀, hy₀, rfl⟩ (by rintro _ ⟨_, _, rfl⟩; simp))
        (le_csSup hbdd0 ⟨y₀, hy₀, rfl⟩)
    exact ⟨0, 1, zero_lt_one, ⟨y₀, hy₀, hbdd0, by rw [hsup0]; simp⟩,
      hC.subset openHalfSpaceSlice_subset, (Metric.diam_le_of_forall_dist_le le_rfl fun a ha b hb ↦
        by rw [hC_zero a ha.1, hC_zero b hb.1, dist_self]).trans_lt hε⟩
  · obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub E (half_pos hε) R
    let η : ℝ := min (δ / 4) (R / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (half_pos hR_pos)
    have hne_norm : ((fun y : E ↦ ‖y‖) '' C).Nonempty := ⟨‖y₀‖, y₀, hy₀, rfl⟩
    obtain ⟨_, ⟨x, hxC, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup hne_norm (sub_lt_self R hη_pos)
    have hx_pos : 0 < ‖x‖ := by linarith [min_le_right (δ / 4) (R / 2)]
    obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector ℝ x hx_pos.ne'
    change f x = ‖x‖ at hfx
    have hfbdd := (f.lipschitzWith.isBounded_image hC).bddAbove
    let α : ℝ := sSup (f '' C) - (R - η)
    have hdiam_le : Metric.diam (OpenHalfSpaceSlice C f α) ≤ ε / 2 :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ by_contra fun hge ↦ by
        have ha_gt : R - η < f a := by simpa [α] using ha.2.2
        have hb_gt : R - η < f b := by simpa [α] using hb.2.2
        have hsum_gt : 2 * R - δ < ‖a + b‖ := by
          calc 2 * R - δ < 2 * R - 2 * η := by linarith [min_le_left (δ / 4) (R / 2)]
            _ < f a + f b := by linarith
            _ = f (a + b) := (map_add f a b).symm
            _ ≤ ‖f‖ * ‖a + b‖ := (Real.le_norm_self _).trans (f.le_opNorm _)
            _ = ‖a + b‖ := by rw [hf_norm, one_mul]
        rw [dist_eq_norm, not_le] at hge; linarith [huc (hR_ge a ha.1) (hR_ge b hb.1) hge.le]
    exact ⟨f, α, sub_pos.mpr ((by linarith : R - η < f x).trans_le (le_csSup hfbdd
      ⟨x, hxC, rfl⟩)), ⟨x, hxC, hfbdd, by dsimp [α]; linarith⟩,
      hC.subset openHalfSpaceSlice_subset, hdiam_le.trans_lt (by linarith)⟩

end CompactAndUniformConvex

/-! ### Section 3: Hereditary Dentability ↔ Failure of ε-Separated Bush Embeddings -/

section HereditaryDentabilityAndBushes

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `C : Set E` is **hereditarily dentable** if every subset `S ⊆ C` is dentable. -/
@[expose] def IsHereditarilyDentable (C : Set E) : Prop := ∀ S ⊆ C, IsDentableSubset S

/-- Definitional unfolding of `IsHereditarilyDentable`. -/
theorem isHereditarilyDentable_def (C : Set E) :
    IsHereditarilyDentable C = (∀ S ⊆ C, IsDentableSubset S) := rfl

/-- Logical characterization of `IsHereditarilyDentable`. -/
@[grind =] theorem isHereditarilyDentable_iff (C : Set E) :
    IsHereditarilyDentable C ↔ ∀ S ⊆ C, IsDentableSubset S := Iff.rfl

/-- The empty set is hereditarily dentable. -/
@[simp] theorem isHereditarilyDentable_empty : IsHereditarilyDentable (∅ : Set E) := fun _ hS ↦
  (subset_empty_iff.mp hS) ▸ isDentableSubset_empty

/-- Hereditary dentability is downward closed under subsets. -/
theorem IsHereditarilyDentable.mono {S C : Set E} (hSC : S ⊆ C)
    (hC : IsHereditarilyDentable C) : IsHereditarilyDentable S := fun T hTS ↦ hC T (hTS.trans hSC)

/-- Every hereditarily dentable subset is dentable. -/
theorem IsHereditarilyDentable.isDentableSubset {C : Set E}
    (hC : IsHereditarilyDentable C) : IsDentableSubset C := hC C Subset.rfl

/-- Continuous linear equivalences preserve hereditary dentability. -/
theorem ContinuousLinearEquiv.isHereditarilyDentable_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (C : Set E) :
    IsHereditarilyDentable C ↔ IsHereditarilyDentable (e '' C) :=
  ⟨fun hC S hS ↦ by
    have hpre : e.symm '' S ⊆ C := by
      rintro x ⟨y, hyS, rfl⟩; obtain ⟨z, hzC, hzy⟩ := hS hyS; simpa [← hzy] using hzC
    have hdent := (ContinuousLinearEquiv.isDentableSubset_iff e _).mp (hC (e.symm '' S) hpre)
    rwa [show e '' (e.symm '' S) = S by ext z; simp] at hdent,
    fun hC S hS ↦
      (ContinuousLinearEquiv.isDentableSubset_iff e S).mpr (hC (e '' S) (image_mono hS))⟩

/-- Every compact subset of a real normed space is hereditarily dentable. -/
theorem isHereditarilyDentable_of_isCompact {K : Set E} (hK : IsCompact K) :
    IsHereditarilyDentable K :=
  fun _ hSK ↦ isDentableSubset_of_totallyBounded (hK.totallyBounded.subset hSK)

/-- Every bounded subset of a uniformly convex real normed space is hereditarily dentable. -/
theorem isHereditarilyDentable_of_uniformConvexSpace [UniformConvexSpace E] {C : Set E}
    (hC : Bornology.IsBounded C) : IsHereditarilyDentable C :=
  fun _ hSC ↦ isDentableSubset_of_uniformConvexSpace (hC.subset hSC)

/-- An **$\varepsilon$-separated bush embedding** into `C : Set E`. -/
structure SeparatedBushEmbedding (C : Set E) (ε : ℝ) : Type (u + 1) where
  /-- Index type of bush nodes. -/
  Node : Type u
  /-- Distinguished root node witnessing nonemptiness of the bush. -/
  root : Node
  /-- Ambient vector assigned to each bush node. -/
  val : Node → E
  /-- Every bush node lies in `C`. -/
  mem_set : ∀ v : Node, val v ∈ C
  /-- Every node is approximated arbitrarily closely by a convex combination of
  `ε`-separated children. -/
  approx_branch : ∀ (v : Node) (m : ℕ), ∃ (k : ℕ) (w : Fin k → ℝ) (ch : Fin k → Node),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ε ≤ dist (val (ch j)) (val v)) ∧
    dist (val v) (∑ j, w j • val (ch j)) < 1 / ((m : ℝ) + 1)

/-- An **$\varepsilon$-separated dyadic tree** inside `C : Set E`. -/
@[ext]
structure DyadicSeparatedTree (C : Set E) (ε : ℝ) : Type u where
  /-- Ambient vector at each finite binary word. -/
  node : List Bool → E
  /-- Every tree node lies in `C`. -/
  mem_set : ∀ w : List Bool, node w ∈ C
  /-- Each parent is the midpoint of its two dyadic children. -/
  midpoint : ∀ w : List Bool,
    node w = (1 / 2 : ℝ) • node (w ++ [false]) + (1 / 2 : ℝ) • node (w ++ [true])
  /-- Each child is at distance at least `ε` from its parent. -/
  separated : ∀ (w : List Bool) (b : Bool), ε ≤ dist (node (w ++ [b])) (node w)

/-- Every $\varepsilon$-separated dyadic tree yields an $\varepsilon$-separated bush embedding. -/
def DyadicSeparatedTree.toSeparatedBushEmbedding {C : Set E} {ε : ℝ}
    (T : DyadicSeparatedTree C ε) : SeparatedBushEmbedding C ε where
  Node := ULift (List Bool); root := ULift.up []; val v := T.node v.down
  mem_set v := T.mem_set v.down
  approx_branch v _ := ⟨2, ![1 / 2, 1 / 2],
    ![ULift.up (v.down ++ [false]), ULift.up (v.down ++ [true])],
    fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two],
    fun j ↦ by fin_cases j <;> [exact T.separated v.down false; exact T.separated v.down true],
    by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
       rw [← T.midpoint v.down, dist_self]; positivity⟩

/-- A hereditarily dentable set admits no $\varepsilon$-separated bush embedding for `ε > 0`. -/
theorem IsHereditarilyDentable.isEmpty_separatedBushEmbedding {C : Set E}
    (hC : IsHereditarilyDentable C) {ε : ℝ} (hε : 0 < ε) :
    IsEmpty (SeparatedBushEmbedding C ε) := by
  refine ⟨fun B ↦ ?_⟩; let S : Set E := Set.range B.val
  obtain ⟨f, α, _, ⟨x, hx⟩, hslice_bdd, hdiam⟩ :=
    (hC S (by rintro _ ⟨v, rfl⟩; exact B.mem_set v)) ε hε ⟨B.val B.root, B.root, rfl⟩
  obtain ⟨v, rfl⟩ := hx.1; let s : ℝ := sSup (f '' S); let δ : ℝ := f (B.val v) - (s - α)
  have hδ : 0 < δ := sub_pos.mpr hx.2.2; obtain ⟨m, hm⟩ := exists_nat_gt ((‖f‖ + 1) / δ)
  have hm_mul : ‖f‖ * (1 / ((m : ℝ) + 1)) < δ := by
    have h1 := (div_lt_iff₀ hδ).mp (by linarith : (‖f‖ + 1) / δ < (m : ℝ) + 1)
    rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨k, w, ch, hw0, hw1, hsep, hdist⟩ := B.approx_branch v m
  let z : E := ∑ j : Fin k, w j • B.val (ch j)
  have hf_diff : |f (B.val v) - f z| < δ :=
    ((Real.norm_eq_abs _ ▸ map_sub f (B.val v) z ▸ f.le_opNorm _).trans_eq
      (congrArg _ (dist_eq_norm (B.val v) z).symm)).trans_lt (by
        rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hf_pos
        · simpa [← hf0] using hδ
        · exact (mul_lt_mul_of_pos_left hdist hf_pos).trans hm_mul)
  have hfz_gt : s - α < f z := by have := (abs_lt.mp hf_diff).2; dsimp [δ] at this; linarith
  have hex_j : ∃ j : Fin k, s - α < f (B.val (ch j)) := by
    by_contra hno; push Not at hno
    have hfz_le : f z ≤ s - α :=
      (calc f z = ∑ j : Fin k, w j * f (B.val (ch j)) := by
              simp [z, map_sum, map_smul, smul_eq_mul]
        _ ≤ ∑ j : Fin k, w j * (s - α) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hno j) (hw0 j)
        _ = s - α := by rw [← Finset.sum_mul, hw1, one_mul])
    linarith
  obtain ⟨j, hj⟩ := hex_j
  linarith [(Metric.dist_le_diam_of_mem hslice_bdd ⟨⟨ch j, rfl⟩, hx.2.1, hj⟩ hx).trans_lt hdiam,
    hsep j]

/-- **Equivalence of hereditary dentability and absence of separated bushes** on bounded sets. -/
theorem isHereditarilyDentable_iff_isEmpty_separatedBushEmbedding {C : Set E}
    (hC : Bornology.IsBounded C) :
    IsHereditarilyDentable C ↔ ∀ ε > 0, IsEmpty (SeparatedBushEmbedding C ε) := by
  refine ⟨fun hher _ hε ↦ hher.isEmpty_separatedBushEmbedding hε, fun hno S hSC ↦ ?_⟩
  rw [isDentableSubset_iff_exists_notMem_closure_convexHull (hC.subset hSC)]
  by_contra hnot; push Not at hnot; obtain ⟨ε, hε, ⟨x₀, hx₀⟩, hcl⟩ := hnot
  exact (hno ε hε).false
    { Node := ↥S, root := ⟨x₀, hx₀⟩, val := Subtype.val, mem_set := fun v ↦ hSC v.2
      approx_branch := fun v m ↦ by
        obtain ⟨z, hz_hull, hdist⟩ :=
          Metric.mem_closure_iff.mp (hcl v.1 v.2) (1 / ((m : ℝ) + 1)) (by positivity)
        obtain ⟨ι, _, w, y, hw0, hw1, hy_mem, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hz_hull
        let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
        refine ⟨Fintype.card ι, w ∘ e, fun j ↦ ⟨y (e j), (hy_mem (e j)).1⟩,
          fun j ↦ hw0 (e j), by simpa [Function.comp_def, e.sum_comp] using hw1,
          fun j ↦ by simpa [Metric.mem_ball, dist_comm] using (hy_mem (e j)).2, ?_⟩
        have hsum_eq : ∑ j : Fin (Fintype.card ι), w (e j) • y (e j) = z :=
          (Equiv.sum_comp e fun i ↦ w i • y i).trans hsum
        simpa [Function.comp_def, hsum_eq] using hdist }

/-- Any hereditarily dentable subset admits no $\varepsilon$-separated dyadic tree for `ε > 0`. -/
theorem IsHereditarilyDentable.isEmpty_dyadicSeparatedTree {C : Set E}
    (hC : IsHereditarilyDentable C) {ε : ℝ} (hε : 0 < ε) : IsEmpty (DyadicSeparatedTree C ε) :=
  ⟨fun T ↦ (hC.isEmpty_separatedBushEmbedding hε).false T.toSeparatedBushEmbedding⟩

private def binaryHeapCode (w : List Bool) : ℕ :=
  w.foldl (fun n b ↦ 2 * n + if b then 1 else 0) 1

private theorem binaryHeapCode_bounds (w : List Bool) (a : ℕ) :
    2 ^ w.length * a ≤ w.foldl (fun n b ↦ 2 * n + if b then 1 else 0) a ∧
      w.foldl (fun n b ↦ 2 * n + if b then 1 else 0) a < 2 ^ w.length * (a + 1) := by
  induction w generalizing a with
  | nil => simp
  | cons b w ih =>
      simp only [List.foldl_cons, List.length_cons, pow_succ']
      let a' : ℕ := 2 * a + if b then 1 else 0; obtain ⟨h1, h2⟩ := ih a'
      have ha1 : 2 * a ≤ a' := by dsimp [a']; omega
      have ha2 : a' + 1 ≤ 2 * (a + 1) := by cases b <;> (dsimp [a']; omega)
      exact ⟨(Nat.mul_le_mul_left _ ha1).trans_eq' (by ring) |>.trans h1,
        h2.trans_le ((Nat.mul_le_mul_left _ ha2).trans_eq (by ring))⟩

private theorem binaryHeapCode_strictMono_take (w : List Bool) {j k : ℕ}
    (hjk : j < k) (hk : k ≤ w.length) : binaryHeapCode (w.take j) < binaryHeapCode (w.take k) := by
  have h1 := (binaryHeapCode_bounds (w.take j) 1).2
  have h2 := (binaryHeapCode_bounds (w.take k) 1).1
  rw [List.length_take_of_le (hjk.le.trans hk)] at h1; rw [List.length_take_of_le hk, mul_one] at h2
  calc binaryHeapCode (w.take j) < 2 ^ j * (1 + 1) := h1
    _ = 2 ^ (j + 1) := by ring
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
    _ ≤ binaryHeapCode (w.take k) := h2

private noncomputable def c0DyadicNode (w : List Bool) : C₀(ℕ, ℝ) :=
  ∑ k ∈ Finset.range w.length, ZeroAtInftyContinuousMap.single (binaryHeapCode (w.take k))
    (match w[k]? with | some true => 1 | some false => -1 | none => 0)

private theorem c0DyadicNode_append (w : List Bool) (b : Bool) :
    c0DyadicNode (w ++ [b]) = c0DyadicNode w +
      ZeroAtInftyContinuousMap.single (binaryHeapCode w) (if b then 1 else -1) := by
  classical
  dsimp [c0DyadicNode]; rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    simp [List.take_append_of_le_length hk'.le, List.getElem?_append_left hk']
  · simp [List.take_append_of_le_length le_rfl]; cases b <;> simp

private theorem norm_c0DyadicNode_le (w : List Bool) : ‖c0DyadicNode w‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun n ↦ ?_
  dsimp [c0DyadicNode]; rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  by_cases hex : ∃ k ∈ Finset.range w.length, binaryHeapCode (w.take k) = n
  · obtain ⟨k, hk, hkn⟩ := hex
    rw [Finset.sum_eq_single k (fun j hj hjk ↦ ZeroAtInftyContinuousMap.single_eq_of_ne (by
      rw [← hkn]; rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact (binaryHeapCode_strictMono_take w hlt (Finset.mem_range.mp hk).le).ne'
      · exact (binaryHeapCode_strictMono_take w hgt (Finset.mem_range.mp hj).le).ne) _)
      fun hnot ↦ absurd hk hnot]
    rw [← hkn, ZeroAtInftyContinuousMap.single_eq_same]; rcases w[k]? with _ | (_ | _) <;> norm_num
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk ↦ ZeroAtInftyContinuousMap.single_eq_of_ne
      (Ne.symm (hex k hk)) _]
    norm_num

/-- Negative witness in `C₀(ℕ, ℝ)`: `Metric.closedBall (0 : C₀(ℕ, ℝ)) 1` has a `1`-separated
dyadic tree. -/
theorem exists_dyadicSeparatedTree_closedBall_zeroAtInfty_nat :
    Nonempty (DyadicSeparatedTree (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) 1) :=
  ⟨⟨c0DyadicNode, fun w ↦ mem_closedBall_zero_iff.mpr (norm_c0DyadicNode_le w), fun w ↦ by
    rw [c0DyadicNode_append w false, c0DyadicNode_append w true]; ext n
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ZeroAtInftyContinuousMap.single_apply]
    by_cases hn : n = binaryHeapCode w <;> simp [hn] <;> ring, fun w b ↦ by
    rw [dist_eq_norm, c0DyadicNode_append w b, add_sub_cancel_left,
      ZeroAtInftyContinuousMap.norm_single]
    cases b <;> norm_num⟩⟩

/-- Positive witness in `C₀(ℕ, ℝ)`: `Metric.closedBall (0 : C₀(ℕ, ℝ)) 1` admits a `1`-separated
bush embedding. -/
theorem exists_separatedBushEmbedding_closedBall_zeroAtInfty_nat :
    Nonempty (SeparatedBushEmbedding (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) 1) :=
  let ⟨T⟩ := exists_dyadicSeparatedTree_closedBall_zeroAtInfty_nat
  ⟨T.toSeparatedBushEmbedding⟩

/-- `Metric.closedBall (0 : C₀(ℕ, ℝ)) 1` is not hereditarily dentable. -/
theorem not_isHereditarilyDentable_closedBall_zeroAtInfty_nat :
    ¬ IsHereditarilyDentable (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := fun hher ↦
  let ⟨T⟩ := exists_dyadicSeparatedTree_closedBall_zeroAtInfty_nat
  (hher.isEmpty_dyadicSeparatedTree zero_lt_one).false T

/-- `Metric.closedBall (0 : C₀(ℕ, ℝ)) 1` is not dentable. -/
theorem not_isDentableSubset_closedBall_zeroAtInfty_nat :
    ¬ IsDentableSubset (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  rw [isDentableSubset_iff_exists_notMem_closure_convexHull Metric.isBounded_closedBall]; push Not
  refine ⟨1 / 2, by positivity, ⟨0, by simp⟩, fun x hx ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (Nat.cofinite_eq_atTop ▸ x.tendsto_cofinite)
    (1 / 4) (by positivity)
  have hxN : |x N| < 1 / 4 := by simpa [Real.dist_eq] using hN N le_rfl
  have hmem_pm : ∀ s : ℝ, |s| = 3 / 4 →
      x + ZeroAtInftyContinuousMap.single N s ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 ∧
        x + ZeroAtInftyContinuousMap.single N s ∉ Metric.ball x (1 / 2) := fun s hs ↦
    ⟨mem_closedBall_zero_iff.mpr ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun n ↦ by
      change |x n + ZeroAtInftyContinuousMap.single N s n| ≤ 1
      by_cases hn : n = N
      · subst hn; rw [ZeroAtInftyContinuousMap.single_eq_same]
        exact (abs_add_le _ _).trans (by linarith [hxN, hs])
      · rw [ZeroAtInftyContinuousMap.single_eq_of_ne hn, add_zero]
        exact (Real.norm_eq_abs _ ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm x n).trans
          (mem_closedBall_zero_iff.mp hx)),
      by rw [Metric.mem_ball, not_lt, dist_eq_norm, add_sub_cancel_left,
        ZeroAtInftyContinuousMap.norm_single, Real.norm_eq_abs, hs]; norm_num⟩
  have hp := hmem_pm (3 / 4) (by norm_num); have hm := hmem_pm (-(3 / 4)) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (x + ZeroAtInftyContinuousMap.single N (3 / 4)) +
      (1 / 2 : ℝ) • (x + ZeroAtInftyContinuousMap.single N (-(3 / 4))) = x := by
    ext n; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ZeroAtInftyContinuousMap.single_apply]
    by_cases hn : n = N <;> simp [hn] <;> ring
  have hx_in : (1 / 2 : ℝ) • (x + ZeroAtInftyContinuousMap.single N (3 / 4)) +
      (1 / 2 : ℝ) • (x + ZeroAtInftyContinuousMap.single N (-(3 / 4))) ∈
      closure (convexHull ℝ (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 \ Metric.ball x (1 / 2))) :=
    subset_closure ((convex_convexHull ℝ _) (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hm)
      (by positivity) (by positivity) (by norm_num))
  rwa [hmid] at hx_in

private theorem uniformConvexSpace_of_innerProductSpace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] : UniformConvexSpace H where
  uniform_convex ε hε := by
    let δ : ℝ := min (1 : ℝ) (ε ^ 2 / 8)
    refine ⟨δ, lt_min zero_lt_one (by positivity), fun x hx y hy hxy ↦ ?_⟩
    have hpar := parallelogram_law_with_norm ℝ x y; rw [hx, hy] at hpar
    have hsum_sq : ‖x + y‖ ^ 2 ≤ 4 - ε ^ 2 := by
      have : ε ^ 2 ≤ ‖x - y‖ * ‖x - y‖ := by rw [← sq]; exact pow_le_pow_left₀ hε.le hxy 2
      rw [sq]; linarith
    have hbound : ‖x + y‖ ^ 2 ≤ (2 - δ) ^ 2 := by
      have : 4 - ε ^ 2 ≤ 4 - 8 * δ := by linarith [min_le_right (1 : ℝ) (ε ^ 2 / 8)]
      nlinarith
    have hnonneg : 0 ≤ 2 - δ := by linarith [min_le_left (1 : ℝ) (ε ^ 2 / 8)]
    nlinarith [norm_nonneg (x + y)]

/-- Positive witness in `ℓ²(ℕ, ℝ)`: `Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1` is
hereditarily dentable. -/
theorem isHereditarilyDentable_closedBall_lp_two :
    IsHereditarilyDentable (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  let _ : UniformConvexSpace (lp (fun _ : ℕ ↦ ℝ) 2) := uniformConvexSpace_of_innerProductSpace
  exact isHereditarilyDentable_of_uniformConvexSpace Metric.isBounded_closedBall

/-- For every `ε > 0`, `Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1` admits no `ε`-separated
bush embedding. -/
theorem isEmpty_separatedBushEmbedding_closedBall_lp_two {ε : ℝ} (hε : 0 < ε) :
    IsEmpty (SeparatedBushEmbedding (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ε) :=
  isHereditarilyDentable_closedBall_lp_two.isEmpty_separatedBushEmbedding hε

end HereditaryDentabilityAndBushes

end Analysis.SchauderPietschType
