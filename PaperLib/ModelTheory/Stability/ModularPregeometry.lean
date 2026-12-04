module

public import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
public import PaperLib.ModelTheory.Stability.Pregeometry
public import Mathlib.Combinatorics.Matroid.Rank.Cardinal
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Modular Pregeometries, Ternary Closure Independence, and Examples

This module develops relativisation and restriction of closure operators and pregeometries, the
ternary closure-independence relation `c.AreIndependentOver A B C` (`c (A ∪ C) ∩ c (B ∪ C) = c C`),
pregeometry basis independence over closed sets, finite codimension, modular pregeometries
(`ClosureOperator.IsModular`), their three-way equivalence with modular spanning and base
monotonicity, finite-codimension intersection stability, modular moving, canonical degenerate,
linear-span, and projective examples, and counterexamples separating modularity from unconditional
intersection independence and unqualified spanning.

## Main declarations

- **Relativisation & restriction**: `ClosureOperator.relativize`, `ClosureOperator.restrict`,
  `IsPregeometry.relativize`, `IsPregeometry.matroid_relativize_eq`, `IsPregeometry.restrict`.
- **Ternary closure independence**: `ClosureOperator.AreIndependentOver`,
  `ClosureOperator.HasBaseMonotonicity`, `AreIndependentOver.relativize_iff`, and the closure
  independence calculus (`_self_right`, `_self_left`, `_union_right_iff`, `_comm`, `mono_left`,
  `mono_right`, `trans`).
- **Basis independence & codimension**: `IsPregeometry.areIndependentOver_closure_of_isBasisOver`,
  `ClosureOperator.HasFiniteCodimension`, `hasFiniteCodimension_iff_exists_finite_closure`,
  `IsPregeometry.exists_closed_hasFiniteCodimension_areIndependentOver_empty`.
- **Modularity & consequences**: `ClosureOperator.IsModular`, `ClosureOperator.HasModularSpanning`,
  `IsPregeometry.isModular_iff_hasBaseMonotonicity`,
  `IsPregeometry.isModular_iff_hasModularSpanning`, `isModular_iff_hasModularSpanning_nonempty`,
  `IsModular.relativize`,
  `IsModular.not_areIndependentOver_insert_of_mem_closure_union`,
  `IsModular.hasFiniteCodimension_inter`, `IsModular.hasFiniteCodimension_iInter`,
  `IsModular.areIndependentOver_union_right_iff_union_left`.
- **Examples & counterexamples**: `ClosureOperator.IsDegenerate`, `isModular_id`,
  `Submodule.spanClosure`, `Submodule.isModular_spanClosure`, `Projectivization.projClosure`,
  `Projectivization.isModular_projClosure`, `ClosureOperator.areIndependentOver_inter_self`,
  `ClosureOperator.uniformThreeFour`, `not_isModular_uniformThreeFour`,
  `not_unmodifiedModularSpanning_id_fin_four`,
  `not_areIndependentOver_union_right_of_union_left_spanClosure`.
-/

public section

open Set
open scoped Cardinal LinearAlgebra.Projectivization

namespace ClosureOperator

/-! ### 1. Relativisation and Restriction -/

section RelativizeAndRestrict

variable {α : Type*}

/-- Relativisation of a closure operator `c : ClosureOperator (Set α)` over a parameter set `A`:
maps `B ↦ c (B ∪ A)`. -/
def relativize (c : ClosureOperator (Set α)) (A : Set α) : ClosureOperator (Set α) :=
  ClosureOperator.mk' (fun B ↦ c (B ∪ A))
    (fun _ _ h ↦ c.monotone (union_subset_union_left A h))
    (fun _ ↦ subset_union_left.trans (c.le_closure _))
    (fun B ↦ by simpa only [c.closure_union_closure_left, union_assoc, union_self] using Subset.rfl)

/-- Definitional expansion of `ClosureOperator.relativize`. -/
theorem relativize_def (c : ClosureOperator (Set α)) (A : Set α) :
    (c.relativize A : Set α → Set α) = fun B ↦ c (B ∪ A) := by rfl

/-- Evaluation of `c.relativize A` on `B : Set α`. -/
@[simp, grind =]
theorem relativize_apply (c : ClosureOperator (Set α)) (A B : Set α) :
    c.relativize A B = c (B ∪ A) := by rfl

/-- Relativising over `∅` recovers `c`. -/
@[simp]
theorem relativize_empty (c : ClosureOperator (Set α)) : c.relativize ∅ = c := by
  ext B x; simp

/-- Iterated relativisation `(c.relativize A).relativize B` equals `c.relativize (A ∪ B)`. -/
theorem relativize_relativize (c : ClosureOperator (Set α)) (A B : Set α) :
    (c.relativize A).relativize B = c.relativize (A ∪ B) := by
  ext S x; simp [union_assoc, union_comm B A]

/-- A subset `B` is closed for `c.relativize A` iff `c (B ∪ A) = B`. -/
theorem isClosed_relativize_iff (c : ClosureOperator (Set α)) (A B : Set α) :
    (c.relativize A).IsClosed B ↔ c (B ∪ A) = B :=
  ⟨fun h ↦ by simpa only [relativize_apply] using h.closure_eq, fun h ↦ by
    rw [← relativize_apply c A B] at h; exact h ▸ ClosureOperator.isClosed_closure _ _⟩

/-- Relativising preserves finite character. -/
theorem IsFinitary.relativize {c : ClosureOperator (Set α)} (hc : c.IsFinitary) (A : Set α) :
    (c.relativize A).IsFinitary := by
  intro B x hx
  rw [relativize_apply] at hx
  obtain ⟨S₀, hS₀_sub, hS₀_fin, hxS₀⟩ := hc (B ∪ A) hx
  refine ⟨S₀ ∩ B, inter_subset_right, hS₀_fin.subset inter_subset_left, ?_⟩
  rw [relativize_apply]
  exact c.monotone (fun y hy ↦ (hS₀_sub hy).elim (fun hyB ↦ Or.inl ⟨hy, hyB⟩) Or.inr) hxS₀

/-- Relativising preserves the Steinitz exchange property. -/
theorem HasSteinitzExchange.relativize {c : ClosureOperator (Set α)}
    (hexc : c.HasSteinitzExchange) (A : Set α) : (c.relativize A).HasSteinitzExchange := by
  intro B x y ⟨hxy, hxB⟩
  rw [relativize_apply, union_right_comm] at hxy
  rw [relativize_apply] at hxB ⊢
  rw [union_right_comm]
  exact hexc (B ∪ A) ⟨hxy, hxB⟩

/-- Relativising a pregeometry yields a pregeometry. -/
theorem IsPregeometry.relativize {c : ClosureOperator (Set α)} (hc : c.IsPregeometry)
    (A : Set α) : (c.relativize A).IsPregeometry :=
  ⟨hc.isFinitary.relativize A, hc.hasSteinitzExchange.relativize A⟩

/-- Independence over `B` in `c.relativize A` equals independence over `A ∪ B` in `c`. -/
theorem isIndependentOver_relativize_iff {c : ClosureOperator (Set α)} {A B I : Set α} :
    (c.relativize A).IsIndependentOver B I ↔ c.IsIndependentOver (A ∪ B) I := by
  simp only [isIndependentOver_iff, relativize_apply]
  refine forall₂_congr fun x _ ↦ ?_
  rw [union_assoc, union_comm (I \ {x}) A, ← union_assoc, union_comm B A]

/-- Bases of `X` over `B` in `c.relativize A` coincide with bases of `X` over `A ∪ B` in `c`. -/
theorem isBasisOver_relativize_iff {c : ClosureOperator (Set α)} {A B X I : Set α} :
    (c.relativize A).IsBasisOver B X I ↔ c.IsBasisOver (A ∪ B) X I := by
  simp only [isBasisOver_iff, isIndependentOver_relativize_iff, relativize_apply]
  rw [union_assoc, union_comm I A, ← union_assoc, union_comm B A]

/-- The matroid associated to `c.relativize A` equals `hc.matroidOver A`. -/
theorem IsPregeometry.matroid_relativize_eq {c : ClosureOperator (Set α)} (hc : c.IsPregeometry)
    (A : Set α) : (hc.relativize A).matroid = hc.matroidOver A :=
  Matroid.ext_closure fun X ↦ by
    rw [(hc.relativize A).matroid_closure_eq, hc.matroidOver_closure_eq, relativize_apply,
      union_comm]

/-- Restriction of a closure operator `c : ClosureOperator (Set α)` to a subset `A : Set α`:
maps `B : Set A` to `Subtype.val ⁻¹' c (Subtype.val '' B)`. -/
def restrict (c : ClosureOperator (Set α)) (A : Set α) : ClosureOperator (Set A) :=
  ClosureOperator.mk' (fun B ↦ Subtype.val ⁻¹' c (Subtype.val '' B))
    (fun _ _ h ↦ preimage_mono (c.monotone (image_mono h)))
    (fun _ x hx ↦ c.le_closure _ ⟨x, hx, rfl⟩)
    (fun _ ↦ preimage_mono <|
      (c.monotone (image_preimage_subset (Subtype.val : A → α) _)).trans_eq (c.idempotent _))

/-- Definitional expansion of `ClosureOperator.restrict`. -/
theorem restrict_def (c : ClosureOperator (Set α)) (A : Set α) :
    (c.restrict A : Set A → Set A) = fun B ↦ Subtype.val ⁻¹' c (Subtype.val '' B) := by rfl

/-- Evaluation of `c.restrict A` on `B : Set A`. -/
@[simp, grind =]
theorem restrict_apply (c : ClosureOperator (Set α)) (A : Set α) (B : Set A) :
    c.restrict A B = Subtype.val ⁻¹' c (Subtype.val '' B) := by rfl

/-- Restricting a finitary closure operator preserves finite character. -/
theorem IsFinitary.restrict {c : ClosureOperator (Set α)} (hc : c.IsFinitary) (A : Set α) :
    (c.restrict A).IsFinitary := by
  intro B x hx
  rw [restrict_apply, mem_preimage] at hx
  obtain ⟨S₀, hS₀_sub, hS₀_fin, hxS₀⟩ := hc (Subtype.val '' B) hx
  refine ⟨Subtype.val ⁻¹' S₀, fun y hy ↦ ?_, hS₀_fin.preimage Subtype.val_injective.injOn, ?_⟩
  · obtain ⟨z, hzB, hzy⟩ := hS₀_sub hy; exact Subtype.val_injective hzy ▸ hzB
  · rw [restrict_apply, mem_preimage]
    refine c.monotone (fun s hs ↦ ?_) hxS₀
    obtain ⟨z, _, rfl⟩ := hS₀_sub hs; exact ⟨z, hs, rfl⟩

/-- Restricting preserves the Steinitz exchange property. -/
theorem HasSteinitzExchange.restrict {c : ClosureOperator (Set α)}
    (hexc : c.HasSteinitzExchange) (A : Set α) : (c.restrict A).HasSteinitzExchange := by
  intro B x y ⟨hxy, hxB⟩
  rw [restrict_apply, mem_preimage, image_union, image_singleton] at hxy ⊢
  rw [restrict_apply, mem_preimage] at hxB
  exact hexc (Subtype.val '' B) ⟨hxy, hxB⟩

/-- Restricting a pregeometry to any subset `A : Set α` yields a pregeometry on `Set A`. -/
theorem IsPregeometry.restrict {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) (A : Set α) :
    (c.restrict A).IsPregeometry :=
  ⟨hc.isFinitary.restrict A, hc.hasSteinitzExchange.restrict A⟩

/-- Relative independence in `c.restrict A` corresponds to relative independence of images in `c`.
-/
theorem isIndependentOver_restrict_iff {c : ClosureOperator (Set α)} {A : Set α}
    {B I : Set A} :
    (c.restrict A).IsIndependentOver B I ↔
      c.IsIndependentOver (Subtype.val '' B) (Subtype.val '' I) := by
  simp only [isIndependentOver_iff, restrict_apply, mem_preimage]
  constructor
  · rintro h _ ⟨x, hxI, rfl⟩ hx_cl
    refine h x hxI (c.monotone ?_ hx_cl)
    rw [image_union]
    refine union_subset_union_right _ ?_
    rintro _ ⟨⟨y, hyI, rfl⟩, hyx⟩
    exact ⟨y, ⟨hyI, fun heq ↦ hyx (congrArg Subtype.val heq)⟩, rfl⟩
  · intro h x hxI hx_cl
    refine h x.1 ⟨x, hxI, rfl⟩ (c.monotone ?_ hx_cl)
    rw [image_union]
    refine union_subset_union_right _ ?_
    rintro _ ⟨y, ⟨hyI, hyx⟩, rfl⟩
    exact ⟨⟨y, hyI, rfl⟩, fun heq ↦ hyx (Subtype.val_injective heq)⟩

end RelativizeAndRestrict

/-! ### 2. Ternary Closure Independence Calculus -/

section TernaryIndependence

variable {α : Type*}

/-- Ternary closure independence `A ⊥_C B` with respect to a closure operator
`c : ClosureOperator (Set α)`: `c (A ∪ C) ∩ c (B ∪ C) = c C`. -/
def AreIndependentOver (c : ClosureOperator (Set α)) (A B C : Set α) : Prop :=
  c (A ∪ C) ∩ c (B ∪ C) = c C

/-- Definitional expansion of `ClosureOperator.AreIndependentOver`. -/
theorem areIndependentOver_def (c : ClosureOperator (Set α)) (A B C : Set α) :
    c.AreIndependentOver A B C = (c (A ∪ C) ∩ c (B ∪ C) = c C) := by rfl

/-- Propositional equivalence for `ClosureOperator.AreIndependentOver`. -/
@[simp, grind =]
theorem areIndependentOver_iff {c : ClosureOperator (Set α)} {A B C : Set α} :
    c.AreIndependentOver A B C ↔ c (A ∪ C) ∩ c (B ∪ C) = c C := by rfl

/-- Ternary closure independence over `∅` reduces to `c A ∩ c B = c ∅`. -/
theorem areIndependentOver_empty_iff {c : ClosureOperator (Set α)} {A B : Set α} :
    c.AreIndependentOver A B ∅ ↔ c A ∩ c B = c ∅ := by
  simp only [areIndependentOver_iff, union_empty]

private lemma areIndependentOver_iff_subset {c : ClosureOperator (Set α)} {A B C : Set α} :
    c.AreIndependentOver A B C ↔ c (A ∪ C) ∩ c (B ∪ C) ⊆ c C := by
  rw [areIndependentOver_iff]
  exact ⟨fun h ↦ h.subset, fun h ↦ Subset.antisymm h
    (subset_inter (c.monotone subset_union_right) (c.monotone subset_union_right))⟩

/-- Existence (right base reflexivity): `c.AreIndependentOver A C C` holds for all `A, C`. -/
theorem areIndependentOver_self_right (c : ClosureOperator (Set α)) (A C : Set α) :
    c.AreIndependentOver A C C := by
  rw [areIndependentOver_iff, union_self]
  exact inter_eq_right.mpr (c.monotone subset_union_right)

/-- Symmetry (commutativity of the two sides over the base `C`). -/
theorem areIndependentOver_comm (c : ClosureOperator (Set α)) (A B C : Set α) :
    c.AreIndependentOver A B C ↔ c.AreIndependentOver B A C := by
  simp only [areIndependentOver_iff, inter_comm]

/-- Symmetry of ternary closure independence: `A ⊥_C B → B ⊥_C A`. -/
theorem AreIndependentOver.symm {c : ClosureOperator (Set α)} {A B C : Set α}
    (h : c.AreIndependentOver A B C) : c.AreIndependentOver B A C :=
  (c.areIndependentOver_comm A B C).mp h

/-- Left base reflexivity: `c.AreIndependentOver C B C` holds for every `B` and `C`. -/
theorem areIndependentOver_self_left (c : ClosureOperator (Set α)) (B C : Set α) :
    c.AreIndependentOver C B C :=
  (c.areIndependentOver_self_right B C).symm

/-- Empty-set independence on the left: `c.AreIndependentOver ∅ B C`. -/
theorem areIndependentOver_empty_left (c : ClosureOperator (Set α)) (B C : Set α) :
    c.AreIndependentOver ∅ B C := by
  rw [areIndependentOver_iff, empty_union]
  exact inter_eq_left.mpr (c.monotone subset_union_right)

/-- Empty-set independence on the right: `c.AreIndependentOver A ∅ C`. -/
theorem areIndependentOver_empty_right (c : ClosureOperator (Set α)) (A C : Set α) :
    c.AreIndependentOver A ∅ C :=
  (c.areIndependentOver_empty_left A C).symm

/-- Absorbing the base `C` on the right preserves ternary closure independence. -/
theorem areIndependentOver_union_right_iff (c : ClosureOperator (Set α)) (A B C : Set α) :
    c.AreIndependentOver A (B ∪ C) C ↔ c.AreIndependentOver A B C := by
  simp only [areIndependentOver_iff, union_assoc, union_self]

/-- Absorbing the base `C` on the left preserves ternary closure independence. -/
theorem areIndependentOver_union_left_iff (c : ClosureOperator (Set α)) (A B C : Set α) :
    c.AreIndependentOver (A ∪ C) B C ↔ c.AreIndependentOver A B C := by
  simp only [areIndependentOver_iff, union_assoc, union_self]

/-- Normality of ternary closure independence: `A ⊥_C B → A ⊥_C (B ∪ C)`. -/
theorem AreIndependentOver.normality {c : ClosureOperator (Set α)} {A B C : Set α}
    (h : c.AreIndependentOver A B C) : c.AreIndependentOver A (B ∪ C) C :=
  (c.areIndependentOver_union_right_iff A B C).mpr h

/-- Right monotonicity of ternary closure independence: `B' ⊆ B → A ⊥_C B → A ⊥_C B'`. -/
theorem AreIndependentOver.mono_right {c : ClosureOperator (Set α)} {A B B' C : Set α}
    (h : c.AreIndependentOver A B C) (hB : B' ⊆ B) : c.AreIndependentOver A B' C := by
  rw [areIndependentOver_iff_subset] at h ⊢
  exact (inter_subset_inter_right _ (c.monotone (union_subset_union_left C hB))).trans h

/-- Left monotonicity of ternary closure independence: `A' ⊆ A → A ⊥_C B → A' ⊥_C B`. -/
theorem AreIndependentOver.mono_left {c : ClosureOperator (Set α)} {A A' B C : Set α}
    (h : c.AreIndependentOver A B C) (hA : A' ⊆ A) : c.AreIndependentOver A' B C :=
  (h.symm.mono_right hA).symm

/-- Transitivity of ternary closure independence along `C ⊆ B`:
if `A ⊥_C B` and `A ⊥_B D`, then `A ⊥_C D`. -/
theorem AreIndependentOver.trans {c : ClosureOperator (Set α)} {A B C D : Set α}
    (hABC : c.AreIndependentOver A B C) (hADB : c.AreIndependentOver A D B)
    (hCB : C ⊆ B) : c.AreIndependentOver A D C := by
  rw [areIndependentOver_iff_subset] at hABC hADB ⊢
  intro x ⟨hxAC, hxDC⟩
  have hxB : x ∈ c B := hADB ⟨c.monotone (union_subset_union_right A hCB) hxAC,
    c.monotone (union_subset_union_right D hCB) hxDC⟩
  exact hABC ⟨hxAC, c.monotone subset_union_left hxB⟩

/-- Replacing `A` by `c A` preserves `c.AreIndependentOver A B C`. -/
theorem areIndependentOver_closure_left_iff (c : ClosureOperator (Set α)) (A B C : Set α) :
    c.AreIndependentOver (c A) B C ↔ c.AreIndependentOver A B C := by
  simp only [areIndependentOver_iff, c.closure_union_closure_left]

/-- Replacing `B` by `c B` preserves `c.AreIndependentOver A B C`. -/
theorem areIndependentOver_closure_right_iff (c : ClosureOperator (Set α)) (A B C : Set α) :
    c.AreIndependentOver A (c B) C ↔ c.AreIndependentOver A B C := by
  simp only [areIndependentOver_iff, c.closure_union_closure_left]

/-- Replacing the base `C` by `c C` preserves `c.AreIndependentOver A B C`. -/
theorem areIndependentOver_closure_base_iff (c : ClosureOperator (Set α)) (A B C : Set α) :
    c.AreIndependentOver A B (c C) ↔ c.AreIndependentOver A B C := by
  simp only [areIndependentOver_iff, c.closure_union_closure_right, c.idempotent]

/-- **Base monotonicity** for ternary closure independence: whenever `C ⊆ B ⊆ D` and
`c.AreIndependentOver A D C`, one has `c.AreIndependentOver A D B`. -/
def HasBaseMonotonicity (c : ClosureOperator (Set α)) : Prop :=
  ∀ ⦃A B C D : Set α⦄, C ⊆ B → B ⊆ D → c.AreIndependentOver A D C → c.AreIndependentOver A D B

/-- Definitional expansion of `ClosureOperator.HasBaseMonotonicity`. -/
theorem hasBaseMonotonicity_def (c : ClosureOperator (Set α)) :
    c.HasBaseMonotonicity =
      (∀ ⦃A B C D : Set α⦄, C ⊆ B → B ⊆ D →
        c.AreIndependentOver A D C → c.AreIndependentOver A D B) := by rfl

/-- Propositional equivalence for `ClosureOperator.HasBaseMonotonicity`. -/
@[simp, grind =]
theorem hasBaseMonotonicity_iff {c : ClosureOperator (Set α)} :
    c.HasBaseMonotonicity ↔
      ∀ ⦃A B C D : Set α⦄, C ⊆ B → B ⊆ D →
        c.AreIndependentOver A D C → c.AreIndependentOver A D B := by rfl

/-- Ternary closure independence in `c.relativize D` reduces to independence over `C ∪ D`. -/
theorem AreIndependentOver.relativize_iff {c : ClosureOperator (Set α)} {A B C D : Set α} :
    (c.relativize D).AreIndependentOver A B C ↔ c.AreIndependentOver A B (C ∪ D) := by
  simp only [areIndependentOver_iff, relativize_apply, union_assoc]

/-- Relativisation preserves `HasBaseMonotonicity`. -/
theorem HasBaseMonotonicity.relativize {c : ClosureOperator (Set α)}
    (hbm : c.HasBaseMonotonicity) (E : Set α) : (c.relativize E).HasBaseMonotonicity := by
  intro A B C D hCB hBD hADC
  rw [AreIndependentOver.relativize_iff] at hADC ⊢
  exact (hbm (union_subset_union_left E hCB)
    (union_subset (hBD.trans subset_union_left) (subset_union_right.trans subset_union_right))
    hADC.normality).mono_right subset_union_left

end TernaryIndependence

/-! ### 3. Closed-Set Basis Independence and Finite Codimension -/

section BasisIndependenceAndCodim

variable {α : Type*}

private lemma exists_minimal_finset_mem_closure {c : ClosureOperator (Set α)}
    (hc : c.IsFinitary) {B : Set α} {x : α} (hx : x ∈ c B) :
    ∃ F : Finset α, (F : Set α) ⊆ B ∧ x ∈ c (F : Set α) ∧
      ∀ G : Finset α, (G : Set α) ⊆ B → x ∈ c (G : Set α) → F.card ≤ G.card := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ F : Finset α, F.card = n ∧ (F : Set α) ⊆ B ∧ x ∈ c (F : Set α)
  obtain ⟨F₀, hF₀_sub, hF₀_fin, hxF₀⟩ := hc B hx
  have hex : ∃ n, P n := ⟨hF₀_fin.toFinset.card, hF₀_fin.toFinset, rfl,
    by simpa using hF₀_sub, by simpa using hxF₀⟩
  obtain ⟨F, hFcard, hFsub, hxF⟩ := Nat.find_spec hex
  exact ⟨F, hFsub, hxF, fun G hGsub hxG ↦ hFcard ▸ Nat.find_min' hex ⟨G, rfl, hGsub, hxG⟩⟩

/-- In a pregeometry, if `C` is closed and `B` is `c`-independent over `C`, then `c B` is
independent from `C` over `∅`. -/
theorem IsPregeometry.areIndependentOver_closure_of_isIndependentOver
    {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) {C B : Set α}
    (hC : c C = C) (hB : c.IsIndependentOver C B) : c.AreIndependentOver (c B) C ∅ := by
  rw [areIndependentOver_empty_iff, c.idempotent]
  refine Subset.antisymm (fun x ⟨hxB, hxC⟩ ↦ by_contra fun hx0 ↦ ?_)
    (subset_inter (c.monotone (empty_subset B)) (c.monotone (empty_subset C)))
  obtain ⟨F, hFsub, hxF, hFmin⟩ := exists_minimal_finset_mem_closure hc.isFinitary hxB
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hFeq ↦
    hx0 (by simpa only [hFeq, Finset.coe_empty] using hxF)
  obtain ⟨b, hbF⟩ := hFne
  classical
  have hx_not_erase : x ∉ c (F.erase b : Set α) := fun hx_er ↦ by
    have hcard := hFmin (F.erase b)
      ((Finset.coe_subset.mpr (Finset.erase_subset b F)).trans hFsub) hx_er
    have hlt := Finset.card_erase_lt_of_mem hbF; omega
  have hF_eq : (F : Set α) = (F.erase b : Set α) ∪ {b} := by
    ext z; by_cases hz : z = b <;> simp [hz, hbF]
  rw [hF_eq] at hxF
  have hb_cl := hc.hasSteinitzExchange (F.erase b : Set α) ⟨hxF, hx_not_erase⟩
  have hsub : (F.erase b : Set α) ∪ {x} ⊆ C ∪ (B \ {b}) := by
    rintro z (hz_er | rfl)
    · obtain ⟨hzb, hzF⟩ := Finset.mem_erase.mp hz_er; exact Or.inr ⟨hFsub hzF, hzb⟩
    · exact Or.inl (hC ▸ hxC)
  exact hB b (hFsub hbF) (c.monotone hsub hb_cl)

/-- In a pregeometry, if `C` is closed and `B` is a `c`-basis of `X` over `C`, then `c B` is
independent from `C` over `∅`. -/
theorem IsPregeometry.areIndependentOver_closure_of_isBasisOver
    {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) {C X B : Set α}
    (hC : c C = C) (hB : c.IsBasisOver C X B) : c.AreIndependentOver (c B) C ∅ :=
  hc.areIndependentOver_closure_of_isIndependentOver hC hB.isIndependentOver

/-- A subset `A : Set α` has *finite codimension* with respect to a pregeometry
`hc : c.IsPregeometry` if the localized matroid `hc.matroidOver A` has finite rank. -/
def HasFiniteCodimension {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) (A : Set α) :
    Prop :=
  (hc.matroidOver A).RankFinite

/-- Definitional expansion of `ClosureOperator.HasFiniteCodimension`. -/
theorem hasFiniteCodimension_def {c : ClosureOperator (Set α)} (hc : c.IsPregeometry)
    (A : Set α) : HasFiniteCodimension hc A = (hc.matroidOver A).RankFinite := by rfl

/-- Propositional equivalence for `ClosureOperator.HasFiniteCodimension`. -/
@[simp, grind =]
theorem hasFiniteCodimension_iff {c : ClosureOperator (Set α)} (hc : c.IsPregeometry)
    {A : Set α} : HasFiniteCodimension hc A ↔ (hc.matroidOver A).RankFinite := by rfl

/-- A set `A` has finite codimension in `c` iff `c (A ∪ F) = Set.univ` for some finite `F`. -/
theorem hasFiniteCodimension_iff_exists_finite_closure {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) {A : Set α} :
    HasFiniteCodimension hc A ↔ ∃ F : Set α, F.Finite ∧ c (A ∪ F) = Set.univ := by
  rw [hasFiniteCodimension_iff]
  constructor
  · intro _
    obtain ⟨B, hB⟩ := (hc.matroidOver A).exists_isBase
    exact ⟨B, hB.finite, by
      rw [← hc.matroidOver_closure_eq A B, hB.closure_eq, hc.matroidOver_ground]⟩
  · rintro ⟨F, hFfin, hFspan⟩
    have hRkCl := (Matroid.isRkFinite_of_finite (hc.matroidOver A) hFfin).closure
    rw [hc.matroidOver_closure_eq, hFspan, ← hc.matroidOver_ground] at hRkCl
    exact (hc.matroidOver A).isRkFinite_ground_iff_rankFinite.mp hRkCl

/-- Upward monotonicity of finite codimension: if `A ⊆ B` and `A` has finite codimension, so does
`B`. -/
theorem HasFiniteCodimension.mono {c : ClosureOperator (Set α)} {hc : c.IsPregeometry}
    {A B : Set α} (hA : HasFiniteCodimension hc A) (hAB : A ⊆ B) :
    HasFiniteCodimension hc B := by
  rw [hasFiniteCodimension_iff_exists_finite_closure] at hA ⊢
  obtain ⟨F, hFfin, hFspan⟩ := hA
  exact ⟨F, hFfin, eq_univ_of_univ_subset (hFspan ▸ c.monotone (union_subset_union_left F hAB))⟩

/-- A subset `A` has finite codimension iff its closure `c A` has finite codimension. -/
theorem hasFiniteCodimension_closure_iff {c : ClosureOperator (Set α)} (hc : c.IsPregeometry)
    (A : Set α) : HasFiniteCodimension hc (c A) ↔ HasFiniteCodimension hc A := by
  simp only [hasFiniteCodimension_iff_exists_finite_closure, c.closure_union_closure_left]

/-- `Set.univ` always has finite codimension. -/
theorem hasFiniteCodimension_univ {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) :
    HasFiniteCodimension hc Set.univ :=
  (hasFiniteCodimension_iff_exists_finite_closure hc).mpr
    ⟨∅, finite_empty, by rw [union_empty]; exact c.closure_top⟩

/-- Given a finite subset `C : Set α` in a pregeometry, there exists a closed subset `D` of finite
codimension that is independent from `C` over `∅`. -/
theorem IsPregeometry.exists_closed_hasFiniteCodimension_areIndependentOver_empty
    {c : ClosureOperator (Set α)} (hc : c.IsPregeometry) {C : Set α} (hC : C.Finite) :
    ∃ D : Set α, c D = D ∧ HasFiniteCodimension hc D ∧ c.AreIndependentOver D C ∅ := by
  obtain ⟨B, hB⟩ := hc.exists_isBasisOver (c C) Set.univ
  refine ⟨c B, c.idempotent B, ?_, ?_⟩
  · rw [hasFiniteCodimension_iff_exists_finite_closure]
    refine ⟨C, hC, ?_⟩
    rw [c.closure_union_closure_left, union_comm, ← c.closure_union_closure_left]
    exact eq_univ_of_univ_subset hB.subset_closure
  · have hInd := hc.areIndependentOver_closure_of_isBasisOver (c.idempotent C) hB
    rwa [c.areIndependentOver_closure_right_iff] at hInd

end BasisIndependenceAndCodim

/-! ### 4. Modularity, Three-Way Equivalence, and Consequences -/

section Modularity

variable {α : Type*}

/-- A closure operator `c : ClosureOperator (Set α)` is *modular* (`IsModular`) if it is a
pregeometry whose matroid cardinal rank satisfies
`cRk (A ∪ B) + cRk (A ∩ B) = cRk A + cRk B` for all closed subsets `A, B`. -/
def IsModular (c : ClosureOperator (Set α)) : Prop :=
  ∃ hc : c.IsPregeometry, ∀ A B : Set α, c A = A → c B = B →
    hc.matroid.cRk (A ∪ B) + hc.matroid.cRk (A ∩ B) = hc.matroid.cRk A + hc.matroid.cRk B

/-- Definitional expansion of `ClosureOperator.IsModular`. -/
theorem isModular_def (c : ClosureOperator (Set α)) :
    c.IsModular =
      (∃ hc : c.IsPregeometry, ∀ A B : Set α, c A = A → c B = B →
        hc.matroid.cRk (A ∪ B) + hc.matroid.cRk (A ∩ B) = hc.matroid.cRk A + hc.matroid.cRk B) :=
  by rfl

/-- Propositional equivalence for `ClosureOperator.IsModular`. -/
@[simp, grind =]
theorem isModular_iff {c : ClosureOperator (Set α)} :
    c.IsModular ↔
      ∃ hc : c.IsPregeometry, ∀ A B : Set α, c A = A → c B = B →
        hc.matroid.cRk (A ∪ B) + hc.matroid.cRk (A ∩ B) = hc.matroid.cRk A + hc.matroid.cRk B :=
  by rfl

/-- Every modular closure operator is a pregeometry. -/
theorem IsModular.isPregeometry {c : ClosureOperator (Set α)} (hm : c.IsModular) :
    c.IsPregeometry := hm.1

/-- Modular cardinal-rank identity for closed subsets `A, B` of a modular pregeometry. -/
theorem IsModular.cardinalRank_union_add_inter {c : ClosureOperator (Set α)} (hm : c.IsModular)
    {A B : Set α} (hA : c A = A) (hB : c B = B) :
    hm.isPregeometry.matroid.cRk (A ∪ B) + hm.isPregeometry.matroid.cRk (A ∩ B) =
      hm.isPregeometry.matroid.cRk A + hm.isPregeometry.matroid.cRk B :=
  hm.2 A B hA hB

/-- A closure operator `c : ClosureOperator (Set α)` satisfies *modular spanning*
(`HasModularSpanning`) if every `x ∈ c (A ∪ B)` lies in `c A`, `c B`, or `c {a, b}` for some
`a ∈ c A` and `b ∈ c B`. -/
def HasModularSpanning (c : ClosureOperator (Set α)) : Prop :=
  ∀ A B : Set α, ∀ x ∈ c (A ∪ B),
    x ∈ c A ∨ x ∈ c B ∨ ∃ a ∈ c A, ∃ b ∈ c B, x ∈ c {a, b}

/-- Definitional expansion of `ClosureOperator.HasModularSpanning`. -/
theorem hasModularSpanning_def (c : ClosureOperator (Set α)) :
    c.HasModularSpanning =
      (∀ A B : Set α, ∀ x ∈ c (A ∪ B),
        x ∈ c A ∨ x ∈ c B ∨ ∃ a ∈ c A, ∃ b ∈ c B, x ∈ c {a, b}) := by rfl

/-- Propositional equivalence for `ClosureOperator.HasModularSpanning`. -/
@[simp, grind =]
theorem hasModularSpanning_iff {c : ClosureOperator (Set α)} :
    c.HasModularSpanning ↔
      ∀ A B : Set α, ∀ x ∈ c (A ∪ B),
        x ∈ c A ∨ x ∈ c B ∨ ∃ a ∈ c A, ∃ b ∈ c B, x ∈ c {a, b} := by rfl

/-- Relativisation preserves `HasModularSpanning`. -/
theorem HasModularSpanning.relativize {c : ClosureOperator (Set α)}
    (hms : c.HasModularSpanning) (E : Set α) : (c.relativize E).HasModularSpanning := by
  intro A B x hx
  rw [relativize_apply] at hx
  have hx' : x ∈ c ((A ∪ E) ∪ (B ∪ E)) := by
    simpa only [union_assoc, union_left_comm E B E, union_self] using hx
  rcases hms (A ∪ E) (B ∪ E) x hx' with hA | hB | ⟨a, ha, b, hb, hab⟩
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · refine Or.inr (Or.inr ⟨a, ha, b, hb, ?_⟩)
    rw [relativize_apply]; exact c.monotone subset_union_left hab

private lemma isClosed_inter {c : ClosureOperator (Set α)} {A B : Set α}
    (hA : c A = A) (hB : c B = B) : c (A ∩ B) = A ∩ B :=
  Subset.antisymm (subset_inter ((c.monotone inter_subset_left).trans_eq hA)
    ((c.monotone inter_subset_right).trans_eq hB)) (c.le_closure _)

private lemma hasBaseMonotonicity_of_hasModularSpanning {c : ClosureOperator (Set α)}
    (hexc : c.HasSteinitzExchange) (hms : c.HasModularSpanning) : c.HasBaseMonotonicity := by
  intro A B C D hCB hBD hADC
  rw [areIndependentOver_iff_subset] at hADC ⊢
  intro x ⟨hxAB, hxDB⟩
  have hxD : x ∈ c D := c.monotone (union_subset Subset.rfl hBD) hxDB
  rcases hms A B x hxAB with hxA | hxB | ⟨a, haA, b, hbB, hxab⟩
  · exact c.monotone hCB (hADC ⟨c.monotone subset_union_left hxA, c.monotone subset_union_left hxD⟩)
  · exact hxB
  · by_cases hxb : x ∈ c {b}
    · exact (c.monotone (singleton_subset_iff.mpr hbB)).trans_eq (c.idempotent B) hxb
    · have hxba : x ∈ c ({b} ∪ {a}) := by simpa only [union_singleton, pair_comm] using hxab
      have ha_cl : a ∈ c ({b} ∪ {x}) := hexc {b} ⟨hxba, hxb⟩
      have hb_cl : {b} ∪ {x} ⊆ c D := by
        rintro z (rfl | rfl); exacts [c.monotone hBD hbB, hxD]
      have haD := (c.monotone hb_cl).trans_eq (c.idempotent D) ha_cl
      have haC := hADC ⟨c.monotone subset_union_left haA, c.monotone subset_union_left haD⟩
      exact (c.monotone (pair_subset (c.monotone hCB haC) hbB)).trans_eq (c.idempotent B) hxab

private lemma exists_mem_closure_pair_of_hasBaseMonotonicity {c : ClosureOperator (Set α)}
    (hexc : c.HasSteinitzExchange) (hbm : c.HasBaseMonotonicity)
    {A B : Set α} {x : α} (hx : x ∈ c (A ∪ B)) (hxB : x ∉ c B) :
    ∃ a ∈ c A, x ∈ c (B ∪ {a}) := by
  let A' := c A; let B' := c B; let C₀ := A' ∩ B'
  have hC₀_cl := isClosed_inter (c.idempotent A) (c.idempotent B)
  have hnot_ind : ¬ c.AreIndependentOver A' (B' ∪ {x}) C₀ := fun hind ↦ by
    have hind' := hbm (inter_subset_right : C₀ ⊆ B') (subset_union_left : B' ⊆ B' ∪ {x}) hind
    rw [areIndependentOver_iff] at hind'
    have hx_in : x ∈ c (A' ∪ B') ∩ c ((B' ∪ {x}) ∪ B') :=
      ⟨by simpa only [A', B', c.closure_union_closure_left, c.closure_union_closure_right] using hx,
        c.le_closure _ (Or.inl (Or.inr rfl))⟩
    rw [hind'] at hx_in
    exact hxB ((c.idempotent B).subset hx_in)
  rw [areIndependentOver_iff, union_eq_self_of_subset_right inter_subset_left,
    union_eq_self_of_subset_right (inter_subset_right.trans subset_union_left),
    c.idempotent, hC₀_cl] at hnot_ind
  have hsub_inter : C₀ ⊆ A' ∩ c (B' ∪ {x}) := subset_inter inter_subset_left
    (inter_subset_right.trans (subset_union_left.trans (c.le_closure _)))
  obtain ⟨a, ⟨haA, hax⟩, haC₀⟩ :=
    not_subset.mp fun hsub ↦ hnot_ind (Subset.antisymm hsub hsub_inter)
  have haB' : a ∉ c B' := by rw [c.idempotent]; exact fun haB ↦ haC₀ ⟨haA, haB⟩
  exact ⟨a, haA, by simpa only [B', c.closure_union_closure_left] using hexc B' ⟨hax, haB'⟩⟩

private lemma hasModularSpanning_of_hasBaseMonotonicity {c : ClosureOperator (Set α)}
    (hexc : c.HasSteinitzExchange) (hbm : c.HasBaseMonotonicity) : c.HasModularSpanning := by
  intro A B x hx
  by_cases hxA : x ∈ c A; · exact Or.inl hxA
  by_cases hxB : x ∈ c B; · exact Or.inr (Or.inl hxB)
  obtain ⟨a, haA, hxa⟩ := exists_mem_closure_pair_of_hasBaseMonotonicity hexc hbm hx hxB
  have hx_not_a : x ∉ c {a} := fun h ↦
    hxA ((c.monotone (singleton_subset_iff.mpr haA)).trans_eq (c.idempotent A) h)
  obtain ⟨b, hbB, hxb⟩ := exists_mem_closure_pair_of_hasBaseMonotonicity hexc hbm hxa hx_not_a
  exact Or.inr (Or.inr ⟨a, haA, b, hbB, by simpa only [union_singleton, pair_comm] using hxb⟩)

private lemma isModular_of_hasModularSpanning {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) (hms : c.HasModularSpanning) : c.IsModular := by
  refine ⟨hc, fun A B hA hB ↦ ?_⟩
  obtain ⟨I₀, hI₀⟩ := hc.exists_isBasisOver ∅ (A ∩ B)
  obtain ⟨I_A, hI₀A, hI_A⟩ :=
    hc.exists_isBasisOver_superset (hI₀.subset.trans inter_subset_left) hI₀.isIndependentOver
  obtain ⟨I_B, hI₀B, hI_B⟩ :=
    hc.exists_isBasisOver_superset (hI₀.subset.trans inter_subset_right) hI₀.isIndependentOver
  let J_B := I_B \ I₀
  have hdisj_B : Disjoint I₀ J_B := disjoint_sdiff_self_right
  have hsplit_B : I₀ ∪ J_B = I_B := union_sdiff_cancel hI₀B
  have hdisj_AB : Disjoint I_A J_B := disjoint_left.mpr fun x hxA hxB ↦ by
    have hx_cl : x ∈ c I₀ := by
      simpa only [empty_union] using hI₀.subset_closure ⟨hI_A.subset hxA, hI_B.subset hxB.1⟩
    have hI₀_sub : I₀ ⊆ I_A \ {x} := fun y hy ↦ ⟨hI₀A hy, fun heq ↦ hxB.2 (heq ▸ hy)⟩
    exact hI_A.isIndependentOver.notMem_closure hxA
      (by simpa only [empty_union] using c.monotone hI₀_sub hx_cl)
  have hJB_ind_A : c.IsIndependentOver A J_B := by
    intro x hxJB hx_cl
    have hxI_B := hxJB.1; have hxI₀ := hxJB.2
    let B₁ := c (I₀ ∪ (J_B \ {x}))
    have hI₀JB_eq : I₀ ∪ (J_B \ {x}) = I_B \ {x} := by
      ext z; by_cases hzx : z = x <;> simp [← hsplit_B, hzx, hxI₀]
    have hx_not_B₁ : x ∉ B₁ := by
      dsimp only [B₁]; rw [hI₀JB_eq]
      simpa only [empty_union] using hI_B.isIndependentOver.notMem_closure hxI_B
    have hB₁_sub : B₁ ⊆ B := by
      dsimp only [B₁]; rw [hI₀JB_eq, ← hB]; exact c.monotone (sdiff_subset.trans hI_B.subset)
    have hx_in_cl : x ∈ c (A ∪ B₁) :=
      c.monotone (union_subset_union_right A (subset_union_right.trans (c.le_closure _))) hx_cl
    rcases hms A B₁ x hx_in_cl with hxA | hxB₁ | ⟨a, haA, b, hbB₁, hxab⟩
    · have hx_cl_I₀ : x ∈ c I₀ := by
        simpa only [empty_union] using hI₀.subset_closure ⟨hA ▸ hxA, hI_B.subset hxI_B⟩
      exact hx_not_B₁ (c.monotone subset_union_left hx_cl_I₀)
    · exact hx_not_B₁ ((c.idempotent _).subset hxB₁)
    · have hb_cl : b ∈ B₁ := (c.idempotent _).subset hbB₁
      have hxb_not : x ∉ c {b} := fun h ↦
        hx_not_B₁ ((c.monotone (singleton_subset_iff.mpr hb_cl)).trans_eq (c.idempotent _) h)
      have hxba : x ∈ c ({b} ∪ {a}) := by simpa only [union_singleton, pair_comm] using hxab
      have ha_cl : a ∈ c ({b} ∪ {x}) := hc.hasSteinitzExchange {b} ⟨hxba, hxb_not⟩
      have haB : a ∈ B :=
        (c.monotone (pair_subset (hB₁_sub hb_cl) (hI_B.subset hxI_B))).trans_eq hB ha_cl
      have haI₀ : a ∈ c I₀ := by
        simpa only [empty_union] using hI₀.subset_closure ⟨hA.subset haA, haB⟩
      exact hx_not_B₁
        ((c.monotone (pair_subset (c.monotone subset_union_left haI₀) hb_cl)).trans_eq
          (c.idempotent _) hxab)
  have hJB_ind_IA : c.IsIndependentOver (∅ ∪ I_A) J_B := by
    rw [empty_union, ← isIndependentOver_closure_left_iff]
    have hIA_cl : c I_A = A := Subset.antisymm ((c.monotone hI_A.subset).trans_eq hA)
      (by simpa only [empty_union] using hI_A.subset_closure)
    rwa [hIA_cl]
  have hU_ind := (hc.isIndependentOver_union_iff hdisj_AB).mpr ⟨hI_A.isIndependentOver, hJB_ind_IA⟩
  have hU_sub : I_A ∪ J_B ⊆ A ∪ B := union_subset (hI_A.subset.trans subset_union_left)
    (sdiff_subset.trans (hI_B.subset.trans subset_union_right))
  have hIA_span : A ⊆ c I_A := by simpa only [empty_union] using hI_A.subset_closure
  have hIB_span : B ⊆ c I_B := by simpa only [empty_union] using hI_B.subset_closure
  have hIB_sub : I_B ⊆ I_A ∪ J_B := by
    rw [← hsplit_B]; exact union_subset (hI₀A.trans subset_union_left) subset_union_right
  have hU_span : A ∪ B ⊆ c (∅ ∪ (I_A ∪ J_B)) := by
    rw [empty_union]
    exact union_subset (hIA_span.trans (c.monotone subset_union_left))
      (hIB_span.trans (c.monotone hIB_sub))
  have hU_bas : c.IsBasisOver ∅ (A ∪ B) (I_A ∪ J_B) := ⟨hU_sub, hU_ind, hU_span⟩
  rw [← (hc.matroid_isBasis_iff.mpr hU_bas).cardinalMk_eq_cRk,
    ← (hc.matroid_isBasis_iff.mpr hI₀).cardinalMk_eq_cRk,
    ← (hc.matroid_isBasis_iff.mpr hI_A).cardinalMk_eq_cRk,
    ← (hc.matroid_isBasis_iff.mpr hI_B).cardinalMk_eq_cRk,
    Cardinal.mk_union_of_disjoint hdisj_AB,
    ← hsplit_B, Cardinal.mk_union_of_disjoint hdisj_B, add_assoc, add_comm (#J_B) (#I₀)]

private lemma cRk_eq_natCast_rk {M : Matroid α} {X : Set α} (hX : M.IsRkFinite X) :
    M.cRk X = (M.rk X : Cardinal) := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (Matroid.isRkFinite_iff_cRk_lt_aleph0.mp hX)
  have he : M.eRk X = n := by rw [← M.toENat_cRk_eq X, hn]; simp
  have hrk : M.rk X = n := by rw [Matroid.rk_def, he]; simp
  rw [hn, hrk]

private lemma exists_mem_diff_of_isModular_finite {c : ClosureOperator (Set α)}
    (hm : c.IsModular) {X Y : Set α} (hX : c X = X) (hY : c Y = Y)
    (hXf : hm.isPregeometry.matroid.IsRkFinite X) (hYf : hm.isPregeometry.matroid.IsRkFinite Y)
    {z : α} (hzXY : z ∈ c (X ∪ Y)) (hzX : z ∉ X) : ∃ w ∈ Y \ X, w ∈ c (X ∪ {z}) := by
  let X' := c (X ∪ {z})
  have hX' : c X' = X' := c.idempotent _
  have hX'_eq : X' = hm.isPregeometry.matroid.closure (insert z X) := by
    simp only [X', hm.isPregeometry.matroid_closure_eq, union_singleton]
  have hX'f : hm.isPregeometry.matroid.IsRkFinite X' := by rw [hX'_eq]; exact (hXf.insert z).closure
  have hXY_eq : c (X' ∪ Y) = c (X ∪ Y) := by
    refine Subset.antisymm ?_
      (c.monotone (union_subset_union_left Y (subset_union_left.trans (c.le_closure _))))
    have hsub : X' ∪ Y ⊆ c (X ∪ Y) := union_subset
      (c.closure_min (union_subset (subset_union_left.trans (c.le_closure _))
        (singleton_subset_iff.mpr hzXY)) (c.isClosed_closure _))
      (subset_union_right.trans (c.le_closure _))
    exact (c.monotone hsub).trans_eq (c.idempotent _)
  have hXY_rk_eq : hm.isPregeometry.matroid.cRk (X' ∪ Y) =
      hm.isPregeometry.matroid.cRk (X ∪ Y) := by
    have := Matroid.invariantCardinalRank_of_finitary (M := hm.isPregeometry.matroid)
    rw [← hm.isPregeometry.matroid.cRk_closure (X' ∪ Y),
      ← hm.isPregeometry.matroid.cRk_closure (X ∪ Y),
      hm.isPregeometry.matroid_closure_eq, hm.isPregeometry.matroid_closure_eq, hXY_eq]
  have hzX_ground : z ∈ hm.isPregeometry.matroid.E \ hm.isPregeometry.matroid.closure X := by
    rw [hm.isPregeometry.matroid_ground, hm.isPregeometry.matroid_closure_eq, hX]
    exact ⟨mem_univ z, hzX⟩
  have hrk_succ : hm.isPregeometry.matroid.rk X' = hm.isPregeometry.matroid.rk X + 1 := by
    rw [hX'_eq, Matroid.rk_def, Matroid.eRk_closure_eq,
      Matroid.eRk_insert_eq_add_one hzX_ground, ← Matroid.cast_rk_eq hXf]
    simp
  have hmod₁ := hm.cardinalRank_union_add_inter hX hY
  have hmod₂ := hm.cardinalRank_union_add_inter hX' hY
  rw [cRk_eq_natCast_rk (hXf.union hYf), cRk_eq_natCast_rk hXf.inter_right,
    cRk_eq_natCast_rk hXf, cRk_eq_natCast_rk hYf] at hmod₁
  rw [hXY_rk_eq, cRk_eq_natCast_rk (hXf.union hYf), cRk_eq_natCast_rk hX'f.inter_right,
    cRk_eq_natCast_rk hX'f, cRk_eq_natCast_rk hYf, hrk_succ] at hmod₂
  norm_cast at hmod₁ hmod₂
  have hlt : hm.isPregeometry.matroid.rk (X ∩ Y) < hm.isPregeometry.matroid.rk (X' ∩ Y) := by
    omega
  have hne : X' ∩ Y ≠ X ∩ Y := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
  have hsub : X ∩ Y ⊆ X' ∩ Y :=
    inter_subset_inter_left Y (subset_union_left.trans (c.le_closure _))
  obtain ⟨w, hwX'Y, hwXY⟩ := not_subset.mp fun h ↦ hne (Subset.antisymm h hsub)
  exact ⟨w, ⟨hwX'Y.2, fun hwX ↦ hwXY ⟨hwX, hwX'Y.2⟩⟩, hwX'Y.1⟩

private lemma hasModularSpanning_of_isModular {c : ClosureOperator (Set α)}
    (hm : c.IsModular) : c.HasModularSpanning := by
  intro A B x hx
  by_cases hxA : x ∈ c A; · exact Or.inl hxA
  by_cases hxB : x ∈ c B; · exact Or.inr (Or.inl hxB)
  have hc := hm.isPregeometry
  obtain ⟨F, hFsub, hFfin, hxF⟩ := hc.isFinitary (A ∪ B) hx
  let F_A := F ∩ A; let F_B := F ∩ B; let A₀ := c F_A; let B₀ := c F_B
  have hA₀_sub : A₀ ⊆ c A := c.monotone inter_subset_right
  have hB₀_sub : B₀ ⊆ c B := c.monotone inter_subset_right
  have hA₀_fin : hc.matroid.IsRkFinite A₀ := by
    dsimp only [A₀]; rw [← hc.matroid_closure_eq F_A]
    exact (Matroid.isRkFinite_of_finite _ (hFfin.subset inter_subset_left)).closure
  have hB₀_fin : hc.matroid.IsRkFinite B₀ := by
    dsimp only [B₀]; rw [← hc.matroid_closure_eq F_B]
    exact (Matroid.isRkFinite_of_finite _ (hFfin.subset inter_subset_left)).closure
  have hxA₀B₀ : x ∈ c (A₀ ∪ B₀) := c.monotone (fun z hz ↦
    (hFsub hz).elim (fun hzA ↦ Or.inl (c.le_closure F_A ⟨hz, hzA⟩))
      (fun hzB ↦ Or.inr (c.le_closure F_B ⟨hz, hzB⟩))) hxF
  obtain ⟨b, ⟨hbB₀, hbA₀⟩, hbx⟩ := exists_mem_diff_of_isModular_finite hm
    (c.idempotent F_A) (c.idempotent F_B) hA₀_fin hB₀_fin hxA₀B₀ (fun h ↦ hxA (hA₀_sub h))
  have hxAb := hc.hasSteinitzExchange A₀ ⟨hbx, fun h ↦ hbA₀ ((c.idempotent F_A).subset h)⟩
  let B₁ := c {b}
  have hB₁_fin : hc.matroid.IsRkFinite B₁ := by
    dsimp only [B₁]; rw [← hc.matroid_closure_eq {b}]; exact (Matroid.isRkFinite_singleton).closure
  have hxB₁A₀ : x ∈ c (B₁ ∪ A₀) := by
    rw [union_comm]; simpa only [B₁, c.closure_union_closure_right] using hxAb
  have hx_not_B₁ : x ∉ B₁ := fun h ↦
    hxB ((c.monotone (singleton_subset_iff.mpr (hB₀_sub hbB₀))).trans_eq (c.idempotent B) h)
  obtain ⟨a, ⟨haA₀, haB₁⟩, hax⟩ := exists_mem_diff_of_isModular_finite hm
    (c.idempotent {b}) (c.idempotent F_A) hB₁_fin hA₀_fin hxB₁A₀ hx_not_B₁
  have hax' : a ∈ c ({b} ∪ {x}) \ c {b} :=
    ⟨by simpa only [B₁, c.closure_union_closure_left] using hax, haB₁⟩
  have hxba := hc.hasSteinitzExchange {b} hax'
  exact Or.inr (Or.inr ⟨a, hA₀_sub haA₀, b, hB₀_sub hbB₀,
    by simpa only [union_singleton, pair_comm] using hxba⟩)

/-- **Equivalence between modularity and modular spanning**: a pregeometry `c` is modular iff it
satisfies `HasModularSpanning`. -/
theorem IsPregeometry.isModular_iff_hasModularSpanning {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) : c.IsModular ↔ c.HasModularSpanning :=
  ⟨hasModularSpanning_of_isModular, isModular_of_hasModularSpanning hc⟩

/-- **Equivalence between modularity and base monotonicity**: a pregeometry `c` is modular iff its
ternary closure independence satisfies `HasBaseMonotonicity`. -/
theorem IsPregeometry.isModular_iff_hasBaseMonotonicity {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) : c.IsModular ↔ c.HasBaseMonotonicity := by
  rw [hc.isModular_iff_hasModularSpanning]
  exact ⟨hasBaseMonotonicity_of_hasModularSpanning hc.hasSteinitzExchange,
    hasModularSpanning_of_hasBaseMonotonicity hc.hasSteinitzExchange⟩

/-- **Nonempty modular spanning equivalence**: `c` is modular iff it is a pregeometry satisfying
the two-point spanning condition for all nonempty pairs `A, B`. -/
theorem isModular_iff_hasModularSpanning_nonempty {c : ClosureOperator (Set α)} :
    c.IsModular ↔
      c.IsPregeometry ∧
        ∀ A B : Set α, A.Nonempty → B.Nonempty → ∀ x ∈ c (A ∪ B),
          ∃ a ∈ c A, ∃ b ∈ c B, x ∈ c {a, b} := by
  constructor
  · intro hm
    have hc := hm.isPregeometry
    refine ⟨hc, fun A B ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ x hx ↦ ?_⟩
    rcases hc.isModular_iff_hasModularSpanning.mp hm A B x hx with
      hxA | hxB | ⟨a, ha, b, hb, hxab⟩
    · exact ⟨x, hxA, b₀, c.le_closure _ hb₀, c.le_closure _ (Or.inl rfl)⟩
    · exact ⟨a₀, c.le_closure _ ha₀, x, hxB, c.le_closure _ (Or.inr rfl)⟩
    · exact ⟨a, ha, b, hb, hxab⟩
  · rintro ⟨hc, hne⟩
    refine hc.isModular_iff_hasModularSpanning.mpr fun A B x hx ↦ ?_
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact Or.inr (Or.inl (by simpa using hx))
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact Or.inl (by simpa using hx)
    exact Or.inr (Or.inr (hne A B hAne hBne x hx))

/-- Relativising a modular closure operator yields a modular closure operator. -/
theorem IsModular.relativize {c : ClosureOperator (Set α)} (hm : c.IsModular) (A : Set α) :
    (c.relativize A).IsModular :=
  ((hm.isPregeometry.relativize A).isModular_iff_hasModularSpanning).mpr
    ((hm.isPregeometry.isModular_iff_hasModularSpanning.mp hm).relativize A)

/-- In a modular pregeometry, adjoining `a ∈ c (A ∪ B) \ (A ∪ B)` to a closed set `A` breaks
independence from closed `B` over `∅`. -/
theorem IsModular.not_areIndependentOver_insert_of_mem_closure_union
    {c : ClosureOperator (Set α)} (hm : c.IsModular) {A B : Set α}
    (hA : c A = A) (hB : c B = B) {a : α} (ha : a ∈ c (A ∪ B) \ (A ∪ B)) :
    ¬ c.AreIndependentOver (A ∪ {a}) B ∅ := by
  have hc := hm.isPregeometry
  have ha_not_A : a ∉ c A := by rw [hA]; exact fun h ↦ ha.2 (Or.inl h)
  have ha_not_B : a ∉ c B := by rw [hB]; exact fun h ↦ ha.2 (Or.inr h)
  rcases hc.isModular_iff_hasModularSpanning.mp hm A B a ha.1 with
    h | h | ⟨a', ha'A, b', hb'B, ha_pair⟩
  · exact (ha_not_A h).elim
  · exact (ha_not_B h).elim
  · have ha_not_a' : a ∉ c {a'} := fun h ↦
      ha_not_A ((c.monotone (singleton_subset_iff.mpr ha'A)).trans_eq (c.idempotent A) h)
    have ha_ab : a ∈ c ({a'} ∪ {b'}) := by simpa only [singleton_union] using ha_pair
    have hb'_cl : b' ∈ c ({a'} ∪ {a}) := hc.hasSteinitzExchange {a'} ⟨ha_ab, ha_not_a'⟩
    have ha'A' : a' ∈ A := hA.subset ha'A
    have hb'_Aa : b' ∈ c (A ∪ {a}) := c.monotone
      (union_subset ((singleton_subset_iff.mpr ha'A').trans subset_union_left)
        subset_union_right) hb'_cl
    have hb'_not_0 : b' ∉ c ∅ := fun h ↦ ha_not_A
      (c.monotone (pair_subset ha'A' (hA.subset (c.monotone (empty_subset A) h))) ha_pair)
    intro hind
    rw [areIndependentOver_empty_iff] at hind
    exact hb'_not_0 (hind ▸ ⟨hb'_Aa, hb'B⟩)

private lemma finite_of_forall_subset_ncard_le {S : Set α} {n : ℕ}
    (h : ∀ T : Set α, T ⊆ S → T.Finite → T.ncard ≤ n) : S.Finite := by
  by_contra hinf
  obtain ⟨T, hTS, hTfin, hTcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf (n + 1)
  have hle := h T hTS hTfin; omega

/-- In a modular pregeometry, the intersection of two closed sets of finite codimension has finite
codimension. -/
theorem IsModular.hasFiniteCodimension_inter {c : ClosureOperator (Set α)} (hm : c.IsModular)
    {A B : Set α} (hA : c A = A) (hB : c B = B)
    (hcA : HasFiniteCodimension hm.isPregeometry A)
    (hcB : HasFiniteCodimension hm.isPregeometry B) :
    HasFiniteCodimension hm.isPregeometry (A ∩ B) := by
  have hc := hm.isPregeometry
  have hms := hc.isModular_iff_hasModularSpanning.mp hm
  rw [hasFiniteCodimension_iff_exists_finite_closure] at hcA hcB ⊢
  obtain ⟨F_A, hFA_fin, hFA_span⟩ := hcA
  obtain ⟨F_B, hFB_fin, hFB_span⟩ := hcB
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver (A ∩ B) A
  have hI_ind_B : c.IsIndependentOver B I := by
    intro x hxI hx_cl
    let J := I \ {x}
    rcases hms B J x hx_cl with hxB | hxJ | ⟨b, hbB, u, huJ, hxbu⟩
    · exact hI.isIndependentOver.notMem_closure hxI
        (c.monotone subset_union_left (c.le_closure _ ⟨hI.subset hxI, hB ▸ hxB⟩))
    · exact hI.isIndependentOver.notMem_closure hxI (c.monotone subset_union_right hxJ)
    · have hx_not_u : x ∉ c {u} := fun h ↦
        hI.isIndependentOver.notMem_closure hxI (c.monotone subset_union_right
          ((c.monotone (singleton_subset_iff.mpr huJ)).trans_eq (c.idempotent J) h))
      have hxub : x ∈ c ({u} ∪ {b}) := by simpa only [union_singleton, pair_comm] using hxbu
      have hb_cl : b ∈ c ({u} ∪ {x}) := hc.hasSteinitzExchange {u} ⟨hxub, hx_not_u⟩
      have huA : u ∈ A := hA ▸ c.monotone (sdiff_subset.trans hI.subset) huJ
      have hbAB : b ∈ A ∩ B :=
        ⟨(c.monotone (pair_subset huA (hI.subset hxI))).trans_eq hA hb_cl, hB ▸ hbB⟩
      have hbu_sub : {b, u} ⊆ c ((A ∩ B) ∪ J) :=
        pair_subset (c.le_closure _ (Or.inl hbAB)) (c.monotone subset_union_right huJ)
      exact hI.isIndependentOver.notMem_closure hxI
        ((c.monotone hbu_sub).trans_eq (c.idempotent _) hxbu)
  have hI_fin : I.Finite := finite_of_forall_subset_ncard_le fun T hTI hTfin ↦
    hc.hasSteinitzExchange.ncard_le_ncard_of_isIndependentOver_of_subset_closure hTfin hFB_fin
      (hI_ind_B.mono hTI) (hFB_span ▸ subset_univ T)
  refine ⟨I ∪ F_A, hI_fin.union hFA_fin, eq_univ_of_univ_subset ?_⟩
  rw [← hFA_span]
  have hsub : A ∪ F_A ⊆ c ((A ∩ B) ∪ (I ∪ F_A)) := union_subset
    (hI.subset_closure.trans (c.monotone (union_subset_union_right _ subset_union_left)))
    (subset_union_right.trans (subset_union_right.trans (c.le_closure _)))
  exact (c.monotone hsub).trans_eq (c.idempotent _)

/-- In a modular pregeometry, the intersection of any finite family of closed sets of finite
codimension has finite codimension. -/
theorem IsModular.hasFiniteCodimension_iInter {c : ClosureOperator (Set α)} (hm : c.IsModular)
    {ι : Type*} [Finite ι] {F : ι → Set α} (hclosed : ∀ i, c (F i) = F i)
    (hfin : ∀ i, HasFiniteCodimension hm.isPregeometry (F i)) :
    HasFiniteCodimension hm.isPregeometry (⋂ i, F i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfinset : ∀ s : Finset ι,
      c (⋂ i ∈ s, F i) = (⋂ i ∈ s, F i) ∧
        HasFiniteCodimension hm.isPregeometry (⋂ i ∈ s, F i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
      exact ⟨c.closure_top, hasFiniteCodimension_univ hm.isPregeometry⟩
    | insert a s ha ih =>
      have hinter_eq : (⋂ i ∈ insert a s, F i) = F a ∩ (⋂ i ∈ s, F i) := by
        ext x; simp [Finset.mem_insert]
      rw [hinter_eq]
      exact ⟨isClosed_inter (hclosed a) ih.1,
        hm.hasFiniteCodimension_inter (hclosed a) ih.1 (hfin a) ih.2⟩
  simpa only [Finset.mem_univ, iInter_true] using (hfinset Finset.univ).2

private lemma areIndependentOver_union_left_iff_right_base {c : ClosureOperator (Set α)}
    (hm : c.IsModular) {C U V : Set α} (hUV : c.AreIndependentOver U V ∅) :
    c.AreIndependentOver (C ∪ U) V ∅ ↔ c.AreIndependentOver C V U := by
  have hc := hm.isPregeometry
  have hms := hc.isModular_iff_hasModularSpanning.mp hm
  constructor
  · intro hCUV
    rw [areIndependentOver_empty_iff] at hCUV hUV; rw [areIndependentOver_iff_subset]
    intro x ⟨hxCU, hxVU⟩; by_contra hxU
    rcases hms V U x hxVU with hxV | hxU' | ⟨v, hvV, u, huU, hxvu⟩
    · exact hxU (c.monotone (empty_subset U) (hCUV ▸ ⟨hxCU, hxV⟩))
    · exact hxU hxU'
    · have hxu_not : x ∉ c {u} := fun h ↦
        hxU ((c.monotone (singleton_subset_iff.mpr huU)).trans_eq (c.idempotent U) h)
      have hxuv : x ∈ c ({u} ∪ {v}) := by simpa only [union_singleton, pair_comm] using hxvu
      have hv_cl : v ∈ c ({u} ∪ {x}) := hc.hasSteinitzExchange {u} ⟨hxuv, hxu_not⟩
      have hvCU : v ∈ c (C ∪ U) :=
        (c.monotone (pair_subset (c.monotone subset_union_right huU) hxCU)).trans_eq
          (c.idempotent _) hv_cl
      have hv_0 : v ∈ c ∅ := hCUV ▸ ⟨hvCU, hvV⟩
      exact hxU ((c.monotone (pair_subset (c.monotone (empty_subset U) hv_0) huU)).trans_eq
        (c.idempotent U) hxvu)
  · intro hCVU
    rw [areIndependentOver_empty_iff] at hUV ⊢; rw [areIndependentOver_iff] at hCVU
    refine Subset.antisymm (fun y ⟨hyCU, hyV⟩ ↦ ?_)
      (subset_inter (c.monotone (empty_subset _)) (c.monotone (empty_subset _)))
    exact hUV ▸ ⟨hCVU ▸ ⟨hyCU, c.monotone subset_union_left hyV⟩, hyV⟩

/-- Forward direction of modular moving: in a modular pregeometry, if `U ⊥_∅ V` and
`C ⊥_∅ (U ∪ V)`, then `(C ∪ U) ⊥_∅ V`. -/
theorem IsModular.areIndependentOver_union_left_of_union_right {c : ClosureOperator (Set α)}
    (hm : c.IsModular) {C U V : Set α} (hUV : c.AreIndependentOver U V ∅)
    (hC : c.AreIndependentOver C (U ∪ V) ∅) : c.AreIndependentOver (C ∪ U) V ∅ := by
  have hbm := hm.isPregeometry.isModular_iff_hasBaseMonotonicity.mp hm
  exact (areIndependentOver_union_left_iff_right_base hm hUV).mpr
    ((hbm (empty_subset U) subset_union_left hC).mono_right subset_union_right)

/-- Exact modular moving equivalence: in a modular pregeometry, whenever `U ⊥_∅ V`, one has
`C ⊥_∅ (U ∪ V) ↔ C ⊥_∅ U ∧ (C ∪ U) ⊥_∅ V`. -/
theorem IsModular.areIndependentOver_union_right_iff_and_union_left
    {c : ClosureOperator (Set α)} (hm : c.IsModular) {C U V : Set α}
    (hUV : c.AreIndependentOver U V ∅) :
    c.AreIndependentOver C (U ∪ V) ∅ ↔
      c.AreIndependentOver C U ∅ ∧ c.AreIndependentOver (C ∪ U) V ∅ := by
  constructor
  · intro hC
    exact ⟨hC.mono_right subset_union_left,
      hm.areIndependentOver_union_left_of_union_right hUV hC⟩
  · rintro ⟨hCU, hCUV⟩
    have hC_VU := ((areIndependentOver_union_left_iff_right_base hm hUV).mp hCUV).normality
    rw [union_comm V U] at hC_VU
    exact hCU.trans hC_VU (empty_subset U)

/-- Modular moving equivalence under `C ⊥_∅ U`: in a modular pregeometry, whenever `U ⊥_∅ V` and
`C ⊥_∅ U`, one has `C ⊥_∅ (U ∪ V) ↔ (C ∪ U) ⊥_∅ V`. -/
theorem IsModular.areIndependentOver_union_right_iff_union_left
    {c : ClosureOperator (Set α)} (hm : c.IsModular) {C U V : Set α}
    (hUV : c.AreIndependentOver U V ∅) (hCU : c.AreIndependentOver C U ∅) :
    c.AreIndependentOver C (U ∪ V) ∅ ↔ c.AreIndependentOver (C ∪ U) V ∅ := by
  rw [hm.areIndependentOver_union_right_iff_and_union_left hUV, and_iff_right hCU]

end Modularity

/-! ### 5. Degenerate, Linear, and Projective Examples, and Counterexamples -/

section ExamplesAndCounterexamples

variable {α : Type*}

/-- A closure operator `c : ClosureOperator (Set α)` is *degenerate* (`IsDegenerate`) if
`c A = c ∅ ∪ ⋃ a ∈ A, c {a}` for every `A : Set α`. -/
def IsDegenerate (c : ClosureOperator (Set α)) : Prop :=
  ∀ A : Set α, c A = c ∅ ∪ ⋃ a ∈ A, c {a}

/-- Definitional expansion of `ClosureOperator.IsDegenerate`. -/
theorem isDegenerate_def (c : ClosureOperator (Set α)) :
    c.IsDegenerate = (∀ A : Set α, c A = c ∅ ∪ ⋃ a ∈ A, c {a}) := by rfl

/-- Propositional equivalence for `ClosureOperator.IsDegenerate`. -/
@[simp, grind =]
theorem isDegenerate_iff {c : ClosureOperator (Set α)} :
    c.IsDegenerate ↔ ∀ A : Set α, c A = c ∅ ∪ ⋃ a ∈ A, c {a} := by rfl

/-- Any closure operator satisfying `c A = ⋃ a ∈ A, c {a}` for all `A` is degenerate (with
`c ∅ = ∅`). -/
theorem IsDegenerate.of_forall_eq_biUnion {c : ClosureOperator (Set α)}
    (h : ∀ A : Set α, c A = ⋃ a ∈ A, c {a}) : c.IsDegenerate := by
  intro A
  have h0 : c ∅ = ∅ := by simpa using h ∅
  rw [h0, empty_union, h A]

/-- Every degenerate closure operator satisfies `HasModularSpanning`. -/
theorem IsDegenerate.hasModularSpanning {c : ClosureOperator (Set α)} (hdeg : c.IsDegenerate) :
    c.HasModularSpanning := by
  intro A B x hx
  rw [hdeg (A ∪ B)] at hx
  rcases hx with hx0 | hxAB
  · exact Or.inl (c.monotone (empty_subset A) hx0)
  · simp only [mem_iUnion, exists_prop] at hxAB
    obtain ⟨y, hyAB, hxy⟩ := hxAB
    exact hyAB.elim (fun hyA ↦ Or.inl (c.monotone (singleton_subset_iff.mpr hyA) hxy))
      (fun hyB ↦ Or.inr (Or.inl (c.monotone (singleton_subset_iff.mpr hyB) hxy)))

/-- Every degenerate pregeometry is modular. -/
theorem IsPregeometry.isModular_of_isDegenerate {c : ClosureOperator (Set α)}
    (hc : c.IsPregeometry) (hdeg : c.IsDegenerate) : c.IsModular :=
  (hc.isModular_iff_hasModularSpanning).mpr hdeg.hasModularSpanning

/-- The identity closure operator `ClosureOperator.id (Set α)` is degenerate. -/
theorem isDegenerate_id : (ClosureOperator.id (Set α)).IsDegenerate :=
  IsDegenerate.of_forall_eq_biUnion fun A ↦ by ext x; simp

/-- The identity closure operator `ClosureOperator.id (Set α)` is modular. -/
theorem isModular_id : (ClosureOperator.id (Set α)).IsModular :=
  isPregeometry_id.isModular_of_isDegenerate isDegenerate_id

/-- The uniform rank-`1` closure operator `uniformClosure` is degenerate. -/
theorem isDegenerate_uniformClosure : (uniformClosure (α := α)).IsDegenerate := by
  intro A; ext x; simp [Set.nonempty_def]

/-- The uniform rank-`1` closure operator `uniformClosure` is modular. -/
theorem isModular_uniformClosure : (uniformClosure (α := α)).IsModular :=
  isPregeometry_uniformClosure.isModular_of_isDegenerate isDegenerate_uniformClosure

end ExamplesAndCounterexamples

end ClosureOperator

namespace Submodule

section LinearSpanClosure

variable (K : Type*) [DivisionRing K] (V : Type*) [AddCommGroup V] [Module K V]

/-- Closure operator on `Set V` given by `K`-linear span `Submodule.span K`. -/
def spanClosure : ClosureOperator (Set V) :=
  (Submodule.gi (R := K) (M := V)).gc.closureOperator

/-- Definitional expansion of `Submodule.spanClosure`. -/
theorem spanClosure_def :
    spanClosure K V = (Submodule.gi (R := K) (M := V)).gc.closureOperator := by rfl

/-- Evaluation of `Submodule.spanClosure K V` at `s : Set V` is `(Submodule.span K s : Set V)`. -/
@[simp, grind =]
theorem spanClosure_apply (s : Set V) :
    spanClosure K V s = (Submodule.span K s : Set V) := by rfl

variable {K V}

/-- `Submodule.spanClosure K V` has finite character. -/
theorem isFinitary_spanClosure : (spanClosure K V).IsFinitary := by
  intro A x hx
  rw [spanClosure_apply, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact ⟨{y}, singleton_subset_iff.mpr hy, finite_singleton y,
      Submodule.subset_span (mem_singleton y)⟩
  | zero => exact ⟨∅, empty_subset A, finite_empty, Submodule.zero_mem _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Ax, hAx, hAx_fin, hxAx⟩ := ihx
    obtain ⟨Ay, hAy, hAy_fin, hyAy⟩ := ihy
    exact ⟨Ax ∪ Ay, union_subset hAx hAy, hAx_fin.union hAy_fin,
      Submodule.add_mem _ (Submodule.span_mono subset_union_left hxAx)
        (Submodule.span_mono subset_union_right hyAy)⟩
  | smul c x _ ihx =>
    obtain ⟨Ax, hAx, hAx_fin, hxAx⟩ := ihx
    exact ⟨Ax, hAx, hAx_fin, Submodule.smul_mem _ c hxAx⟩

/-- `Submodule.spanClosure K V` satisfies the Steinitz exchange property. -/
theorem hasSteinitzExchange_spanClosure : (spanClosure K V).HasSteinitzExchange := by
  intro A x y ⟨hxy, hxA⟩
  rw [spanClosure_apply, SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at hxy
  rw [spanClosure_apply, SetLike.mem_coe] at hxA
  obtain ⟨a, ha, z, hz, haz⟩ := hxy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, add_zero] at haz; exact (hxA (haz ▸ ha)).elim
  · rw [spanClosure_apply, SetLike.mem_coe,
      show y = c⁻¹ • (x - a) by rw [← haz, add_sub_cancel_left, inv_smul_smul₀ hc]]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.sub_mem _
      (Submodule.subset_span (Or.inr (mem_singleton x))) (Submodule.span_mono subset_union_left ha))

/-- `Submodule.spanClosure K V` is a pregeometry on `V`. -/
theorem isPregeometry_spanClosure : (spanClosure K V).IsPregeometry :=
  ⟨isFinitary_spanClosure, hasSteinitzExchange_spanClosure⟩

/-- `Submodule.spanClosure K V` is a modular pregeometry on `V`. -/
theorem isModular_spanClosure : (spanClosure K V).IsModular := by
  refine (isPregeometry_spanClosure (K := K) (V := V)).isModular_iff_hasModularSpanning.mpr ?_
  intro A B x hx
  rw [spanClosure_apply, SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  refine Or.inr (Or.inr ⟨a, ha, b, hb, ?_⟩)
  rw [spanClosure_apply, SetLike.mem_coe]
  exact Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
    (Submodule.subset_span (Or.inr (mem_singleton b)))

end LinearSpanClosure

end Submodule

namespace Projectivization

section ProjClosure

variable (K : Type*) [DivisionRing K] (V : Type*) [AddCommGroup V] [Module K V]

/-- Projective closure operator on `Set (ℙ K V)` induced by `Matroid.projGeomMatroid K V`. -/
noncomputable def projClosure : ClosureOperator (Set (ℙ K V)) :=
  (Matroid.projGeomMatroid K V).toClosureOperator (Matroid.projGeomMatroid_ground K V)

/-- Definitional expansion of `Projectivization.projClosure`. -/
theorem projClosure_def :
    projClosure K V =
      (Matroid.projGeomMatroid K V).toClosureOperator (Matroid.projGeomMatroid_ground K V) :=
  by rfl

/-- Evaluation of `Projectivization.projClosure K V` at `s : Set (ℙ K V)` is matroid closure in
`Matroid.projGeomMatroid K V`. -/
@[simp, grind =]
theorem projClosure_apply (s : Set (ℙ K V)) :
    projClosure K V s = (Matroid.projGeomMatroid K V).closure s := by rfl

variable {K V}

/-- Membership in `Projectivization.projClosure K V s` is linear-span membership of projective
representatives. -/
theorem mem_projClosure_iff {s : Set (ℙ K V)} {e : ℙ K V} :
    e ∈ projClosure K V s ↔ e.rep ∈ Submodule.span K (Projectivization.rep '' s) := by
  rw [projClosure_apply, Matroid.mem_projGeomMatroid_closure_iff]

/-- `Projectivization.projClosure K V` is a pregeometry on `ℙ K V`. -/
theorem isPregeometry_projClosure : (projClosure K V).IsPregeometry :=
  Matroid.isPregeometry_toClosureOperator (Matroid.projGeomMatroid K V)
    (Matroid.projGeomMatroid_ground K V)

/-- `Projectivization.projClosure K V` is a modular pregeometry on `ℙ K V`. -/
theorem isModular_projClosure : (projClosure K V).IsModular := by
  refine (isPregeometry_projClosure (K := K) (V := V)).isModular_iff_hasModularSpanning.mpr ?_
  intro A B x hx
  rw [mem_projClosure_iff, image_union, Submodule.span_union, Submodule.mem_sup] at hx
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  by_cases hu0 : u = 0
  · exact Or.inr (Or.inl (by rw [mem_projClosure_iff, ← huv, hu0, zero_add]; exact hv))
  by_cases hv0 : v = 0
  · exact Or.inl (by rw [mem_projClosure_iff, ← huv, hv0, add_zero]; exact hu)
  let a := Projectivization.mk K u hu0; let b := Projectivization.mk K v hv0
  obtain ⟨c₁, hc₁⟩ := Projectivization.exists_smul_eq_mk_rep K u hu0
  obtain ⟨c₂, hc₂⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
  have haA : a ∈ projClosure K V A := by
    rw [mem_projClosure_iff, ← hc₁]; exact Submodule.smul_mem _ (c₁ : K) hu
  have hbB : b ∈ projClosure K V B := by
    rw [mem_projClosure_iff, ← hc₂]; exact Submodule.smul_mem _ (c₂ : K) hv
  refine Or.inr (Or.inr ⟨a, haA, b, hbB, ?_⟩)
  rw [mem_projClosure_iff, ← huv]
  have hu_span : u ∈ Submodule.span K (Projectivization.rep '' {a, b}) := by
    rw [show u = (c₁⁻¹ : Kˣ) • a.rep by rw [← hc₁, inv_smul_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Or.inl rfl, rfl⟩)
  have hv_span : v ∈ Submodule.span K (Projectivization.rep '' {a, b}) := by
    rw [show v = (c₂⁻¹ : Kˣ) • b.rep by rw [← hc₂, inv_smul_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, Or.inr (mem_singleton b), rfl⟩)
  exact Submodule.add_mem _ hu_span hv_span

end ProjClosure

end Projectivization

namespace ClosureOperator

section Counterexamples

variable {α : Type*}

/-- For *every* closure operator `c : ClosureOperator (Set α)` and closed subsets `A, B`,
`c.AreIndependentOver A B (A ∩ B)` holds unconditionally (so intersection independence does not
characterize modularity). -/
theorem areIndependentOver_inter_self (c : ClosureOperator (Set α)) {A B : Set α}
    (hA : c A = A) (hB : c B = B) : c.AreIndependentOver A B (A ∩ B) := by
  rw [areIndependentOver_iff, union_eq_self_of_subset_right inter_subset_left,
    union_eq_self_of_subset_right inter_subset_right, hA, hB, isClosed_inter hA hB]

private lemma uniformThreeFour_mono {A B : Set (Fin 4)} (hAB : A ⊆ B) :
    (if 3 ≤ A.ncard then (Set.univ : Set (Fin 4)) else A) ⊆
      if 3 ≤ B.ncard then Set.univ else B := by
  by_cases hA : 3 ≤ A.ncard
  · simp [hA, hA.trans (Set.ncard_le_ncard hAB (Set.toFinite B))]
  · by_cases hB : 3 ≤ B.ncard <;> simp [hA, hB, hAB]

private lemma uniformThreeFour_le (A : Set (Fin 4)) :
    A ⊆ if 3 ≤ A.ncard then (Set.univ : Set (Fin 4)) else A := by
  split_ifs <;> simp

private lemma uniformThreeFour_idem (A : Set (Fin 4)) :
    (if 3 ≤ (if 3 ≤ A.ncard then (Set.univ : Set (Fin 4)) else A).ncard
        then (Set.univ : Set (Fin 4))
        else if 3 ≤ A.ncard then Set.univ else A) ⊆
      if 3 ≤ A.ncard then Set.univ else A := by
  by_cases hA : 3 ≤ A.ncard <;> simp [hA]

/-- Closure operator of the uniform matroid $U_{3,4}$ on `Fin 4`: sends subsets of size `< 3` to
themselves and subsets of size `≥ 3` to `Set.univ`. -/
noncomputable def uniformThreeFour : ClosureOperator (Set (Fin 4)) :=
  ClosureOperator.mk' (fun A ↦ if 3 ≤ A.ncard then Set.univ else A)
    (fun _ _ h ↦ uniformThreeFour_mono h) uniformThreeFour_le uniformThreeFour_idem

/-- Definitional expansion of `ClosureOperator.uniformThreeFour`. -/
theorem uniformThreeFour_def :
    (uniformThreeFour : Set (Fin 4) → Set (Fin 4)) =
      fun A ↦ if 3 ≤ A.ncard then Set.univ else A := by rfl

/-- Evaluation of `ClosureOperator.uniformThreeFour` on `A : Set (Fin 4)`. -/
@[simp, grind =]
theorem uniformThreeFour_apply (A : Set (Fin 4)) :
    uniformThreeFour A = if 3 ≤ A.ncard then Set.univ else A := by rfl

/-- `ClosureOperator.uniformThreeFour` is a pregeometry on `Fin 4`. -/
theorem isPregeometry_uniformThreeFour : uniformThreeFour.IsPregeometry := by
  refine ⟨fun A _ hx ↦ ⟨A, Subset.rfl, Set.toFinite A, hx⟩, fun A x y ⟨hxy, hxA⟩ ↦ ?_⟩
  by_cases hA : 3 ≤ A.ncard
  · simp [hA] at hxA
  · have hx_not_A : x ∉ A := fun hx_in ↦ hxA (uniformThreeFour_le A hx_in)
    by_cases hAy : 3 ≤ (A ∪ {y}).ncard
    · have hAy_le : (A ∪ {y}).ncard ≤ A.ncard + 1 := by
        rw [union_singleton]; exact ncard_insert_le y A
      have hAx_card : (A ∪ {x}).ncard = 3 := by
        rw [union_singleton, ncard_insert_of_notMem hx_not_A (Set.toFinite A)]; omega
      rw [uniformThreeFour_apply, hAx_card]; simp
    · simp only [uniformThreeFour_apply, hAy, ↓reduceIte] at hxy
      exact uniformThreeFour_le (A ∪ {x}) <|
        hxy.elim (fun hx_in ↦ (hx_not_A hx_in).elim) (fun hxeq ↦ Or.inr hxeq.symm)

/-- `ClosureOperator.uniformThreeFour` ($U_{3,4}$) is **not** modular (even though
`areIndependentOver_inter_self` holds for it). -/
theorem not_isModular_uniformThreeFour : ¬ uniformThreeFour.IsModular := by
  intro hm
  have hms := isPregeometry_uniformThreeFour.isModular_iff_hasModularSpanning.mp hm
  let A : Set (Fin 4) := {0, 1}; let B : Set (Fin 4) := {2}
  have hAc : A.ncard = 2 := ncard_pair (by decide : (0 : Fin 4) ≠ 1)
  have hBc : B.ncard = 1 := ncard_singleton 2
  have hAB : 3 ≤ (A ∪ B).ncard := by
    rw [ncard_union_eq (by simp [A, B]) (Set.toFinite A) (Set.toFinite B), hAc, hBc]
  rcases hms A B 3 (by simp [hAB]) with hxA | hxB | ⟨a, haA, b, hbB, hxab⟩
  · simp [A, hAc] at hxA
  · simp [B, hBc] at hxB
  · have haA' : a = 0 ∨ a = 1 := by simpa [A, hAc] using haA
    have hbB' : b = 2 := by simpa [B, hBc] using hbB
    have h_le : ({a, b} : Set (Fin 4)).ncard ≤ 2 := (ncard_insert_le a {b}).trans (by simp)
    have hlt : ¬ 3 ≤ ({a, b} : Set (Fin 4)).ncard := by omega
    simp only [uniformThreeFour_apply, hlt, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at hxab
    rcases hxab with rfl | rfl
    · exact absurd haA' (by decide)
    · exact absurd hbB' (by decide)

/-- Witness that not every pregeometry is modular: `uniformThreeFour` on `Fin 4`. -/
theorem exists_isPregeometry_not_isModular :
    ∃ c : ClosureOperator (Set (Fin 4)), c.IsPregeometry ∧ ¬ c.IsModular :=
  ⟨uniformThreeFour, isPregeometry_uniformThreeFour, not_isModular_uniformThreeFour⟩

/-- Counterexample showing why the `x ∈ c A ∨ x ∈ c B` disjuncts in `HasModularSpanning` cannot be
omitted: for `c = ClosureOperator.id (Set (Fin 4))` and `B = ∅`, `0 ∈ c ({0} ∪ ∅)` has no
`b ∈ c ∅`. -/
theorem not_unmodifiedModularSpanning_id_fin_four :
    ¬ (∀ A B : Set (Fin 4), ∀ x ∈ ClosureOperator.id (Set (Fin 4)) (A ∪ B),
      ∃ a ∈ ClosureOperator.id (Set (Fin 4)) A,
        ∃ b ∈ ClosureOperator.id (Set (Fin 4)) B,
          x ∈ ClosureOperator.id (Set (Fin 4)) {a, b}) := by
  intro h; obtain ⟨_, _, _, hb, _⟩ := h {0} ∅ 0 (Or.inl rfl); simp at hb

/-- Counterexample showing why `c.AreIndependentOver C U ∅` cannot be omitted in the backward
direction of `IsModular.areIndependentOver_union_right_iff_union_left`: in
`Submodule.spanClosure ℝ (Fin 2 → ℝ)` with `U = {![1, 0]}`, `V = {![0, 1]}`, and `C = U`,
`U ⊥_∅ V` and `(C ∪ U) ⊥_∅ V` hold while `C ⊥_∅ (U ∪ V)` fails. -/
theorem not_areIndependentOver_union_right_of_union_left_spanClosure :
    ∃ (U V C : Set (Fin 2 → ℝ)),
      (Submodule.spanClosure ℝ (Fin 2 → ℝ)).AreIndependentOver U V ∅ ∧
        (Submodule.spanClosure ℝ (Fin 2 → ℝ)).AreIndependentOver (C ∪ U) V ∅ ∧
        ¬ (Submodule.spanClosure ℝ (Fin 2 → ℝ)).AreIndependentOver C (U ∪ V) ∅ := by
  let c := Submodule.spanClosure ℝ (Fin 2 → ℝ)
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have he₀₁ : c.AreIndependentOver {e₀} {e₁} ∅ := by
    rw [areIndependentOver_empty_iff]
    ext v
    simp only [c, Submodule.spanClosure_apply, Submodule.span_empty, Submodule.bot_coe,
      mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton, mem_singleton_iff]
    constructor
    · rintro ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩
      have h0 : s * 0 = r * 1 := congr_fun hs 0
      rw [mul_zero, mul_one] at h0
      subst h0
      simp
    · rintro rfl
      exact ⟨⟨0, zero_smul ℝ e₀⟩, ⟨0, zero_smul ℝ e₁⟩⟩
  refine ⟨{e₀}, {e₁}, {e₀}, he₀₁, by simpa only [union_self] using he₀₁, fun h ↦ ?_⟩
  rw [areIndependentOver_empty_iff] at h
  have he₀_mem : e₀ ∈ c {e₀} ∩ c ({e₀} ∪ {e₁}) :=
    ⟨c.le_closure _ rfl, c.le_closure _ (Or.inl rfl)⟩
  rw [h] at he₀_mem
  simp only [Submodule.spanClosure_apply, Submodule.span_empty, Submodule.bot_coe,
    mem_singleton_iff] at he₀_mem
  exact one_ne_zero (congr_fun he₀_mem 0)

end Counterexamples

end ClosureOperator
