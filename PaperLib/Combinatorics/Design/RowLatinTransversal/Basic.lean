/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.GroupTheory.PGroup

/-!
# Row-Latin Rectangles and Group-Action Transversals: Basic Definitions and Counterexamples

This module defines row-Latin rectangles, row-Latin transversals, group-action transversals
(`PaperLib.MulAction.HasActionTransversal`, `PaperLib.MulAction.HasNonidTransversal`), the `Option`
fixed-point reduction, and sharpness counterexamples at order `4`.

## Main declarations

- `PaperLib.IsRowLatinRectangle`, `PaperLib.IsRowLatinTransversal`,
  `PaperLib.HasRowLatinTransversal`: row-injective arrays and row-selection transversals
  `f : ι ↪ ρ` with bijective diagonal `i ↦ M (f i) i`.
- `PaperLib.MulAction.HasActionTransversal`, `PaperLib.MulAction.HasNonidTransversal`,
  `PaperLib.MulAction.HasNonidTransversal.hasActionTransversal`,
  `PaperLib.MulAction.hasNonidTransversal_iff_exists_equiv`,
  `PaperLib.MulAction.hasNonidTransversal_of_isEmpty`: group-action transversals `ι ↪ Q` and
  identity-avoiding transversals `ι ↪ {q : Q // q ≠ 1}`, with upgrade to `ι ≃ {q : Q // q ≠ 1}`
  when `Fintype.card ι = Fintype.card Q - 1`.
- `PaperLib.MulAction.hasNonidTransversal_iff_option`: adjoining a single `Q`-fixed point `none` on
  `Option ι` identifies `HasNonidTransversal Q ι` with `HasActionTransversal Q (Option ι)` when
  `Fintype.card ι = Fintype.card Q - 1`.
- `PaperLib.MulAction.hasNonidTransversal_of_trivial`: any finite group acting trivially on `ι` with
  `Fintype.card ι ≤ Fintype.card Q - 1` admits a non-identity action transversal.
- `PaperLib.nonGroupRowLatinFourByThree`,
  `PaperLib.isRowLatinRectangle_nonGroupRowLatinFourByThree`,
  `PaperLib.not_hasRowLatinTransversal_nonGroupRowLatinFourByThree`,
  `PaperLib.MulAction.not_hasActionTransversal_multiplicative_zmod_four`: sharpness counterexamples
  showing that neither the group-action hypothesis nor `Fintype.card ι ≤ Fintype.card Q - 1` can be
  dropped.
-/

public section

namespace PaperLib

/-! ### Row-Latin rectangles and row-Latin transversals -/

section RowLatin

/-- An array `M : ρ → ι → σ` is a row-Latin rectangle when every row map `M r : ι → σ` is
injective. -/
@[expose] def IsRowLatinRectangle {ρ ι σ : Type*} (M : ρ → ι → σ) : Prop :=
  ∀ r, Function.Injective (M r)

lemma isRowLatinRectangle_def {ρ ι σ : Type*} (M : ρ → ι → σ) :
    IsRowLatinRectangle M = ∀ r, Function.Injective (M r) :=
  rfl

@[grind =]
lemma isRowLatinRectangle_iff {ρ ι σ : Type*} {M : ρ → ι → σ} :
    IsRowLatinRectangle M ↔ ∀ r, Function.Injective (M r) :=
  Iff.rfl

/-- Every Latin rectangle is in particular a row-Latin rectangle. -/
theorem IsLatinRectangle.isRowLatinRectangle {ρ ι σ : Type*} {M : ρ → ι → σ}
    (hM : _root_.IsLatinRectangle M) : IsRowLatinRectangle M :=
  hM.1

/-- Reindexing rows of a row-Latin rectangle preserves the row-Latin property. -/
theorem IsRowLatinRectangle.comp_row {ρ' ρ ι σ : Type*} {M : ρ → ι → σ}
    (hM : IsRowLatinRectangle M) (g : ρ' → ρ) :
    IsRowLatinRectangle (fun r i ↦ M (g r) i) :=
  fun r ↦ hM (g r)

/-- An injective row-selection map `f : ι ↪ ρ` is a row-Latin transversal of `M : ρ → ι → ι` when
the diagonal symbol map `i ↦ M (f i) i` is bijective on `ι`. -/
@[expose] def IsRowLatinTransversal {ρ ι : Type*} (M : ρ → ι → ι) (f : ι ↪ ρ) : Prop :=
  Function.Bijective (fun i ↦ M (f i) i)

lemma isRowLatinTransversal_def {ρ ι : Type*} (M : ρ → ι → ι) (f : ι ↪ ρ) :
    IsRowLatinTransversal M f = Function.Bijective (fun i ↦ M (f i) i) :=
  rfl

@[simp, grind =]
lemma isRowLatinTransversal_iff {ρ ι : Type*} {M : ρ → ι → ι} {f : ι ↪ ρ} :
    IsRowLatinTransversal M f ↔ Function.Bijective (fun i ↦ M (f i) i) :=
  Iff.rfl

/-- An array `M : ρ → ι → ι` admits a row-Latin transversal when there exists an injection
`f : ι ↪ ρ` such that `i ↦ M (f i) i` is bijective on `ι`. -/
@[expose] def HasRowLatinTransversal {ρ ι : Type*} (M : ρ → ι → ι) : Prop :=
  ∃ f : ι ↪ ρ, IsRowLatinTransversal M f

lemma hasRowLatinTransversal_def {ρ ι : Type*} (M : ρ → ι → ι) :
    HasRowLatinTransversal M = ∃ f : ι ↪ ρ, IsRowLatinTransversal M f :=
  rfl

@[grind =]
lemma hasRowLatinTransversal_iff {ρ ι : Type*} {M : ρ → ι → ι} :
    HasRowLatinTransversal M ↔ ∃ f : ι ↪ ρ, Function.Bijective (fun i ↦ M (f i) i) :=
  Iff.rfl

end RowLatin

/-! ### Group-action transversals and non-identity action transversals -/

namespace MulAction

/-- A left group action of `Q` on `ι` admits an action transversal when there exists an injection
`f : ι ↪ Q` such that the twisted evaluation map `i ↦ f i • i` is bijective on `ι`. -/
@[expose] def HasActionTransversal (Q ι : Type*) [Group Q] [_root_.MulAction Q ι] : Prop :=
  ∃ f : ι ↪ Q, Function.Bijective (fun i ↦ f i • i)

lemma hasActionTransversal_def (Q ι : Type*) [Group Q] [_root_.MulAction Q ι] :
    HasActionTransversal Q ι = ∃ f : ι ↪ Q, Function.Bijective (fun i ↦ f i • i) :=
  rfl

/-- A left group action of `Q` on `ι` admits a non-identity action transversal when there exists an
injection `f : ι ↪ {q : Q // q ≠ 1}` into the non-identity elements of `Q` such that
`i ↦ (f i : Q) • i` is bijective on `ι`. -/
@[expose] def HasNonidTransversal (Q ι : Type*) [Group Q] [_root_.MulAction Q ι] : Prop :=
  ∃ f : ι ↪ {q : Q // q ≠ 1}, Function.Bijective (fun i ↦ (f i : Q) • i)

lemma hasNonidTransversal_def (Q ι : Type*) [Group Q] [_root_.MulAction Q ι] :
    HasNonidTransversal Q ι =
      ∃ f : ι ↪ {q : Q // q ≠ 1}, Function.Bijective (fun i ↦ (f i : Q) • i) :=
  rfl

/-- The action array `(q, i) ↦ q • i` of a group `Q` on `ι` is a row-Latin rectangle. -/
theorem isRowLatinRectangle_smul (Q ι : Type*) [Group Q] [_root_.MulAction Q ι] :
    IsRowLatinRectangle (fun (q : Q) (i : ι) ↦ q • i) :=
  fun q ↦ _root_.MulAction.injective q

/-- The restricted action array `(q, i) ↦ (q : Q) • i` on `{q : Q // q ≠ 1} × ι` is a row-Latin
rectangle. -/
theorem isRowLatinRectangle_nonid_smul (Q ι : Type*) [Group Q] [_root_.MulAction Q ι] :
    IsRowLatinRectangle (fun (q : {q : Q // q ≠ 1}) (i : ι) ↦ (q : Q) • i) :=
  fun q ↦ _root_.MulAction.injective (q : Q)

section Basic

variable {Q ι : Type*} [Group Q] [_root_.MulAction Q ι]

@[grind =]
lemma hasActionTransversal_iff :
    HasActionTransversal Q ι ↔ ∃ f : ι ↪ Q, Function.Bijective (fun i ↦ f i • i) :=
  Iff.rfl

@[grind =]
lemma hasNonidTransversal_iff :
    HasNonidTransversal Q ι ↔
      ∃ f : ι ↪ {q : Q // q ≠ 1}, Function.Bijective (fun i ↦ (f i : Q) • i) :=
  Iff.rfl

/-- Any group action on an empty type vacuously admits a non-identity action transversal. -/
theorem hasNonidTransversal_of_isEmpty [IsEmpty ι] : HasNonidTransversal Q ι :=
  ⟨Function.Embedding.ofIsEmpty, ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩⟩

/-- Equivalence between `HasActionTransversal Q ι` and `HasRowLatinTransversal` of the action
array `(q, i) ↦ q • i`. -/
theorem hasActionTransversal_iff_hasRowLatinTransversal :
    HasActionTransversal Q ι ↔ HasRowLatinTransversal (fun (q : Q) (i : ι) ↦ q • i) :=
  Iff.rfl

/-- Equivalence between `HasNonidTransversal Q ι` and `HasRowLatinTransversal` of the non-identity
action array `(q, i) ↦ (q : Q) • i`. -/
theorem hasNonidTransversal_iff_hasRowLatinTransversal :
    HasNonidTransversal Q ι ↔
      HasRowLatinTransversal (fun (q : {q : Q // q ≠ 1}) (i : ι) ↦ (q : Q) • i) :=
  Iff.rfl

/-- Every non-identity action transversal induces an action transversal into `Q`. -/
theorem HasNonidTransversal.hasActionTransversal (h : HasNonidTransversal Q ι) :
    HasActionTransversal Q ι := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans (Function.Embedding.subtype _), hf⟩

/-- When `Q` and `ι` are finite and `Fintype.card ι = Fintype.card Q - 1`, `HasNonidTransversal Q ι`
holds if and only if there exists a bijection `f : ι ≃ {q : Q // q ≠ 1}` such that
`i ↦ (f i : Q) • i` is bijective on `ι`. -/
theorem hasNonidTransversal_iff_exists_equiv [Fintype Q] [Fintype ι]
    (hcard : Fintype.card ι = Fintype.card Q - 1) :
    HasNonidTransversal Q ι ↔
      ∃ f : ι ≃ {q : Q // q ≠ 1}, Function.Bijective (fun i ↦ (f i : Q) • i) := by
  classical
  have hnonid_card : Fintype.card {q : Q // q ≠ 1} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨f.toEmbedding, hf⟩⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard.trans hnonid_card.symm⟩
  exact ⟨Equiv.ofBijective f hbij, hf⟩

/-- Transport of `HasActionTransversal` along a group isomorphism `φ : Q₁ ≃* Q₂` and a compatible
bijection `e : ι₁ ≃ ι₂`. -/
theorem HasActionTransversal.congr {Q₁ Q₂ ι₁ ι₂ : Type*} [Group Q₁] [Group Q₂]
    [_root_.MulAction Q₁ ι₁] [_root_.MulAction Q₂ ι₂] (φ : Q₁ ≃* Q₂) (e : ι₁ ≃ ι₂)
    (heq : ∀ (q : Q₁) (i : ι₁), e (q • i) = φ q • e i)
    (h : HasActionTransversal Q₁ ι₁) : HasActionTransversal Q₂ ι₂ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨e.symm.toEmbedding.trans (f.trans φ.toEquiv.toEmbedding), ?_⟩
  have hcomp :
      (fun j : ι₂ ↦ (e.symm.toEmbedding.trans (f.trans φ.toEquiv.toEmbedding)) j • j) =
        e ∘ (fun i : ι₁ ↦ f i • i) ∘ e.symm := by
    funext j
    change φ (f (e.symm j)) • j = e (f (e.symm j) • e.symm j)
    rw [heq, e.apply_symm_apply]
  rw [hcomp]
  exact e.bijective.comp (hf.comp e.symm.bijective)

/-- Transport of `HasNonidTransversal` along a group isomorphism `φ : Q₁ ≃* Q₂` and a compatible
bijection `e : ι₁ ≃ ι₂`. -/
theorem HasNonidTransversal.congr {Q₁ Q₂ ι₁ ι₂ : Type*} [Group Q₁] [Group Q₂]
    [_root_.MulAction Q₁ ι₁] [_root_.MulAction Q₂ ι₂] (φ : Q₁ ≃* Q₂) (e : ι₁ ≃ ι₂)
    (heq : ∀ (q : Q₁) (i : ι₁), e (q • i) = φ q • e i)
    (h : HasNonidTransversal Q₁ ι₁) : HasNonidTransversal Q₂ ι₂ := by
  obtain ⟨f, hf⟩ := h
  let φ' : {q : Q₁ // q ≠ 1} ≃ {q : Q₂ // q ≠ 1} :=
    { toFun := fun q ↦ ⟨φ q.1, by simp [q.2]⟩
      invFun := fun q ↦ ⟨φ.symm q.1, by simp [q.2]⟩
      left_inv := fun q ↦ Subtype.ext (φ.symm_apply_apply q.1)
      right_inv := fun q ↦ Subtype.ext (φ.apply_symm_apply q.1) }
  refine ⟨e.symm.toEmbedding.trans (f.trans φ'.toEmbedding), ?_⟩
  have hcomp :
      (fun j : ι₂ ↦ ((e.symm.toEmbedding.trans (f.trans φ'.toEmbedding)) j : Q₂) • j) =
        e ∘ (fun i : ι₁ ↦ (f i : Q₁) • i) ∘ e.symm := by
    funext j
    change φ (f (e.symm j)) • j = e ((f (e.symm j) : Q₁) • e.symm j)
    rw [heq, e.apply_symm_apply]
  rw [hcomp]
  exact e.bijective.comp (hf.comp e.symm.bijective)

/-- Adjoining a single `Q`-fixed point `none` on `Option ι`: when `Q` and `ι` are finite with
`Fintype.card ι = Fintype.card Q - 1`, `HasNonidTransversal Q ι` is equivalent to
`HasActionTransversal Q (Option ι)`. -/
theorem hasNonidTransversal_iff_option [Fintype Q] [Fintype ι]
    (hcard : Fintype.card ι = Fintype.card Q - 1) :
    HasNonidTransversal Q ι ↔ HasActionTransversal Q (Option ι) := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · let g : Option ι → Q := fun
      | none => 1
      | some i => (f i : Q)
    have hginj : Function.Injective g := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some j => exact ((f j).2 hxy.symm).elim
      | some i =>
        cases y with
        | none => exact ((f i).2 hxy).elim
        | some j => exact congr_arg some (f.injective (Subtype.ext hxy))
    refine ⟨⟨g, hginj⟩, ?_⟩
    have hmap : (fun x : Option ι ↦ ({ toFun := g, inj' := hginj } : Option ι ↪ Q) x • x) =
        Option.map (fun i ↦ (f i : Q) • i) := by
      funext x
      cases x <;> rfl
    rw [hmap]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      cases x <;> cases y <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
        reduceCtorEq] at hxy ⊢
      exact hf.injective hxy
    · intro y
      cases y with
      | none => exact ⟨none, rfl⟩
      | some j =>
        obtain ⟨i, hi⟩ := hf.surjective j
        exact ⟨some i, congr_arg some hi⟩
  · have hQpos : 1 ≤ Fintype.card Q := Fintype.card_pos
    have hcard_opt : Fintype.card (Option ι) = Fintype.card Q := by
      rw [Fintype.card_option, hcard, Nat.sub_add_cancel hQpos]
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard_opt⟩
    let h0 : Q := (f none)⁻¹
    let f' : Option ι → Q := fun x ↦ h0 * f x
    have hf'bij : Function.Bijective f' := (Equiv.mulLeft h0).bijective.comp hfbij
    have hf'_none : f' none = 1 := inv_mul_cancel (f none)
    have hf'_smul : Function.Bijective (fun x : Option ι ↦ f' x • x) := by
      have heq : (fun x : Option ι ↦ f' x • x) =
          (fun x : Option ι ↦ h0 • x) ∘ (fun x : Option ι ↦ f x • x) := by
        funext x
        exact mul_smul h0 (f x) x
      rw [heq]
      exact (_root_.MulAction.bijective h0).comp hf
    let f_sub : ι → {q : Q // q ≠ 1} := fun i ↦
      ⟨f' (some i), fun heq1 ↦ Option.some_ne_none i (hf'bij.injective (heq1.trans hf'_none.symm))⟩
    have hf_sub_inj : Function.Injective f_sub := fun i j hij ↦
      Option.some.inj (hf'bij.injective (congr_arg Subtype.val hij))
    refine ⟨⟨f_sub, hf_sub_inj⟩, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩⟩
    intro i j hij
    have h_opt : f' (some i) • (some i : Option ι) = f' (some j) • (some j : Option ι) :=
      congr_arg (some : ι → Option ι) hij
    exact Option.some.inj (hf'_smul.injective h_opt)

/-- **Trivial-action transversal theorem**: any finite group `Q` acting trivially on a finite type
`ι` with `Fintype.card ι ≤ Fintype.card Q - 1` admits a non-identity action transversal. -/
theorem hasNonidTransversal_of_trivial [Fintype Q] [Fintype ι]
    (htriv : ∀ (q : Q) (i : ι), q • i = i)
    (hι : Fintype.card ι ≤ Fintype.card Q - 1) :
    HasNonidTransversal Q ι := by
  classical
  have hcard : Fintype.card ι ≤ Fintype.card {q : Q // q ≠ 1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact hι
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨f, ?_⟩
  have hid : (fun i : ι ↦ (f i : Q) • i) = id := funext fun i ↦ htriv _ i
  rw [hid]
  exact Function.bijective_id

end Basic

end MulAction

/-! ### Sharpness counterexamples at order `4` -/

section Counterexamples

/-- The concrete `4 × 3` row-Latin rectangle whose first two rows are the identity permutation on
`Fin 3` and whose last two rows are the `3`-cycle `i ↦ i + 1` on `Fin 3`. -/
@[expose] def nonGroupRowLatinFourByThree (r : Fin 4) (i : Fin 3) : Fin 3 :=
  if r.val < 2 then i else i + 1

lemma nonGroupRowLatinFourByThree_def (r : Fin 4) (i : Fin 3) :
    nonGroupRowLatinFourByThree r i = if r.val < 2 then i else i + 1 :=
  rfl

@[simp, grind =]
lemma nonGroupRowLatinFourByThree_apply (r : Fin 4) (i : Fin 3) :
    nonGroupRowLatinFourByThree r i = if r.val < 2 then i else i + 1 :=
  rfl

/-- `nonGroupRowLatinFourByThree` is a row-Latin rectangle. -/
theorem isRowLatinRectangle_nonGroupRowLatinFourByThree :
    IsRowLatinRectangle nonGroupRowLatinFourByThree := by
  intro r i j hij
  simp only [nonGroupRowLatinFourByThree_apply] at hij
  split_ifs at hij
  · exact hij
  · exact add_right_cancel hij

/-- Sharpness of the group-action hypothesis in Drisko's `p^a × (p^a - 1)` theorem (`p = 2`,
`a = 2`): the `4 × 3` row-Latin rectangle `nonGroupRowLatinFourByThree` admits no row-Latin
transversal. -/
theorem not_hasRowLatinTransversal_nonGroupRowLatinFourByThree :
    ¬ HasRowLatinTransversal nonGroupRowLatinFourByThree := by
  rintro ⟨⟨f, hfinj⟩, hf⟩
  have hinj := hf.injective
  have h01 : nonGroupRowLatinFourByThree (f 0) 0 ≠ nonGroupRowLatinFourByThree (f 1) 1 :=
    fun h ↦ absurd (hinj h) (by decide)
  have h02 : nonGroupRowLatinFourByThree (f 0) 0 ≠ nonGroupRowLatinFourByThree (f 2) 2 :=
    fun h ↦ absurd (hinj h) (by decide)
  have h12 : nonGroupRowLatinFourByThree (f 1) 1 ≠ nonGroupRowLatinFourByThree (f 2) 2 :=
    fun h ↦ absurd (hinj h) (by decide)
  have hf01 : f 0 ≠ f 1 := fun h ↦ absurd (hfinj h) (by decide)
  have hf02 : f 0 ≠ f 2 := fun h ↦ absurd (hfinj h) (by decide)
  have hf12 : f 1 ≠ f 2 := fun h ↦ absurd (hfinj h) (by decide)
  revert h01 h02 h12 hf01 hf02 hf12
  generalize f 0 = r0, f 1 = r1, f 2 = r2
  decide +revert

/-- Sharpness of the cardinality bound `Fintype.card ι ≤ Fintype.card Q - 1`: the cyclic `2`-group
`Multiplicative (ZMod 4)` of order `4` acting on itself by left multiplication (`|ι| = 4 = |Q|`)
admits no action transversal. -/
theorem MulAction.not_hasActionTransversal_multiplicative_zmod_four :
    ¬ MulAction.HasActionTransversal (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) := by
  rintro ⟨f, hf⟩
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩
  let c : ZMod 4 → ZMod 4 := fun x ↦ Multiplicative.toAdd (f (Multiplicative.ofAdd x))
  have hcbij : Function.Bijective c :=
    Multiplicative.toAdd.bijective.comp (hfbij.comp Multiplicative.ofAdd.bijective)
  have hdiag : Function.Bijective (fun x : ZMod 4 ↦ x + c x) := by
    have heq : (fun x : ZMod 4 ↦ x + c x) =
        Multiplicative.toAdd ∘ (fun y : Multiplicative (ZMod 4) ↦ f y • y) ∘
          Multiplicative.ofAdd := by
      ext x
      simp [c, add_comm]
    rw [heq]
    exact Multiplicative.toAdd.bijective.comp (hf.comp Multiplicative.ofAdd.bijective)
  have htrans : (LatinSquare.add (ZMod 4)).HasTransversal := ⟨c, hcbij, hdiag⟩
  exact LatinSquare.not_hasTransversal_add_zmod_even 1 htrans

end Counterexamples

end PaperLib
