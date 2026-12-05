/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.BooleanAlgebra.BooleanPoset.Basic

/-!
# Separation Witnesses for Boolean Posets and Poset Symmetric Difference

This module constructs two canonical separation witnesses in `namespace PaperLib.Order`
demonstrating the sharpness of the distributivity and saturation hypotheses in the theory of
Boolean posets and the poset symmetric difference operator `PaperLib.Order.symmDiffOp`:

1. **`PaperLib.Order.NonDistribComplPoset10` (10-element non-distributive orthoposet)**: an
   explicit 10-element inductive type (`bot, a, b, c, d, d', c', b', a', top`) with `Fintype`
   (`Fintype.card PaperLib.Order.NonDistribComplPoset10 = 10`), `DecidableEq`, `PartialOrder`,
   `BoundedOrder`, `Compl`, and `Orthoposet` instances (so `isGLB_compl`, `isLUB_compl`,
   `compl_compl`, and `compl_anti` all hold), which fails cone distributivity
   (`PaperLib.Order.not_isDistributivePoset_nonDistribComplPoset10`, witnessed explicitly at
   `(a, b, c)`) and satisfies `PaperLib.Order.symmDiffOp b c = {⊥}` despite `b ≠ c`
   (`PaperLib.Order.NonDistribComplPoset10.symmDiffOp_b_c`), showing that distributivity cannot
   be omitted from `PaperLib.BooleanPoset.symmDiffOp_eq_singleton_bot_iff`.
2. **`PaperLib.Order.InfBooleanPoset` (infinite unsaturated Boolean poset)**: the subtype of
   `Set (ℕ ⊕ Bool)` consisting of subsets `S` whose `ℕ`-part is finite when `S` omits at least
   one `Bool` element and cofinite in `Set.range Sum.inl` when `S` contains at least one `Bool`
   element. Equipped with `PaperLib.BooleanPoset.ofSingletonSubsetFamily`
   (`PaperLib.Order.InfBooleanPoset.instBooleanPoset`), it is an infinite Boolean poset
   (`PaperLib.Order.InfBooleanPoset.instInfinite`) that fails `PaperLib.Order.IsSaturatedPoset`
   (`PaperLib.Order.not_isSaturatedPoset_infBooleanPoset`) and witnesses that the saturated
   reduction formula `PaperLib.BooleanPoset.symmDiffOp_eq_minimalElements_maximalElements` fails
   in general unsaturated Boolean posets
   (`PaperLib.Order.InfBooleanPoset.symmDiffOp_ne_minimalElements_maximalElements`).

## Main declarations

- `PaperLib.Order.NonDistribComplPoset10`, `PaperLib.Order.NonDistribComplPoset10.instFintype`,
  `PaperLib.Order.NonDistribComplPoset10.card`,
  `PaperLib.Order.NonDistribComplPoset10.instPartialOrder`,
  `PaperLib.Order.NonDistribComplPoset10.instBoundedOrder`,
  `PaperLib.Order.NonDistribComplPoset10.instCompl`,
  `PaperLib.Order.NonDistribComplPoset10.instOrthoposet`: 10-element non-distributive orthoposet.
- `PaperLib.Order.not_isDistributivePoset_nonDistribComplPoset10`,
  `PaperLib.Order.not_exists_booleanPoset_nonDistribComplPoset10`,
  `PaperLib.Order.NonDistribComplPoset10.symmDiffOp_b_c`,
  `PaperLib.Order.NonDistribComplPoset10.b_ne_c`: non-distributivity witness and non-cancellation
  of `PaperLib.Order.symmDiffOp` in a non-distributive orthoposet.
- `PaperLib.Order.infBooleanPosetCarrier`, `PaperLib.Order.InfBooleanPoset`,
  `PaperLib.Order.InfBooleanPoset.instBooleanPoset`,
  `PaperLib.Order.InfBooleanPoset.instInfinite`,
  `PaperLib.Order.InfBooleanPoset.lowerBounds_upperBounds_eq`: infinite unsaturated Boolean poset
  and its cone-closure characterization.
- `PaperLib.Order.not_isSaturatedPoset_infBooleanPoset`,
  `PaperLib.Order.InfBooleanPoset.maximalElements_lowerBounds_witnessX_compl_witnessY`,
  `PaperLib.Order.InfBooleanPoset.symmDiffOp_witnessX_witnessY`,
  `PaperLib.Order.InfBooleanPoset.minimalElements_upperBounds_maximalElements_witnessX_witnessY`,
  `PaperLib.Order.InfBooleanPoset.symmDiffOp_ne_minimalElements_maximalElements`: failure of
  saturation and separation of `PaperLib.Order.symmDiffOp` from its maximal-lower-bound
  approximation.

## References

- Milan Matoušek and Pavel Pták, *Orthocomplemented Posets with a Symmetric Difference*,
  Order, 2009, `doi:10.1007/s11083-008-9102-8`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN 978-3-0348-0018-1.
-/

public section

namespace PaperLib

open _root_.Order (maximalElements mem_maximalElements_iff)
open PaperLib.Order

namespace Order

/-! ### 10-element non-distributive orthoposet witness -/

/-- A 10-element non-distributive orthoposet, consisting of bottom `bot`, four atoms
`a, b, c, d`, four coatoms `d', c', b', a'`, and top `top`, where every distinct pair of atoms
except `{b, c}` is orthogonal (`x ≤ yᶜ`). -/
inductive NonDistribComplPoset10 : Type
  /-- Least element `⊥`. -/
  | bot
  /-- First atom `a`, orthogonal to `b`, `c`, and `d`. -/
  | a
  /-- Second atom `b`, orthogonal to `a` and `d` (not `c`). -/
  | b
  /-- Third atom `c`, orthogonal to `a` and `d` (not `b`). -/
  | c
  /-- Fourth atom `d`, orthogonal to `a`, `b`, and `c`. -/
  | d
  /-- Coatom `d'` (complement of `d`). -/
  | d'
  /-- Coatom `c'` (complement of `c`). -/
  | c'
  /-- Coatom `b'` (complement of `b`). -/
  | b'
  /-- Coatom `a'` (complement of `a`). -/
  | a'
  /-- Greatest element `⊤`. -/
  | top
  deriving DecidableEq

namespace NonDistribComplPoset10

/-- Explicit 10-element `Fintype` enumeration of `PaperLib.Order.NonDistribComplPoset10`. -/
instance instFintype : Fintype NonDistribComplPoset10 where
  elems := ⟨([bot, a, b, c, d, d', c', b', a', top] : List NonDistribComplPoset10), by decide⟩
  complete x := by cases x <;> decide

/-- `PaperLib.Order.NonDistribComplPoset10` has cardinality `10`. -/
theorem card : Fintype.card NonDistribComplPoset10 = 10 := by
  decide

/-- Boolean decision procedure for the partial order on `PaperLib.Order.NonDistribComplPoset10`. -/
@[expose]
def leBool : NonDistribComplPoset10 → NonDistribComplPoset10 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .b, .b | .c, .c | .d, .d => true
  | .d', .d' | .c', .c' | .b', .b' | .a', .a' => true
  | .a, .d' | .a, .c' | .a, .b' => true
  | .b, .d' | .b, .a' => true
  | .c, .d' | .c, .a' => true
  | .d, .c' | .d, .b' | .d, .a' => true
  | _, _ => false

/-- Partial order on `PaperLib.Order.NonDistribComplPoset10`. -/
instance instPartialOrder : PartialOrder NonDistribComplPoset10 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Bounded order on `PaperLib.Order.NonDistribComplPoset10` with `⊥ = bot` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder NonDistribComplPoset10 where
  bot := .bot
  bot_le x := by cases x <;> rfl
  top := .top
  le_top x := by cases x <;> rfl

/-- Nontriviality of `PaperLib.Order.NonDistribComplPoset10` (`bot ≠ top`). -/
instance instNontrivial : Nontrivial NonDistribComplPoset10 :=
  ⟨⟨bot, top, by decide⟩⟩

/-- Decidability of `(· ≤ ·)` on `PaperLib.Order.NonDistribComplPoset10`. -/
instance instDecidableRelLE :
    DecidableRel (· ≤ · : NonDistribComplPoset10 → NonDistribComplPoset10 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Complementation on `PaperLib.Order.NonDistribComplPoset10` pairing `bot ↔ top`, `a ↔ a'`,
`b ↔ b'`, `c ↔ c'`, and `d ↔ d'`. -/
instance instCompl : Compl NonDistribComplPoset10 where
  compl
    | .bot => .top
    | .a => .a'
    | .b => .b'
    | .c => .c'
    | .d => .d'
    | .d' => .d
    | .c' => .c
    | .b' => .b
    | .a' => .a
    | .top => .bot

/-- Definitional unfolding of `≤` on `PaperLib.Order.NonDistribComplPoset10` via `leBool`. -/
theorem le_def (x y : NonDistribComplPoset10) : (x ≤ y) = (leBool x y = true) :=
  rfl

/-- Order characterization on `PaperLib.Order.NonDistribComplPoset10` via `leBool`. -/
@[simp, grind =]
theorem le_iff_leBool_eq_true {x y : NonDistribComplPoset10} : x ≤ y ↔ leBool x y = true :=
  Iff.rfl

/-- Normalization identifying `PaperLib.Order.NonDistribComplPoset10.bot` with `⊥`. -/
theorem bot_eq_bot : bot = (⊥ : NonDistribComplPoset10) :=
  rfl

/-- Normalization identifying `PaperLib.Order.NonDistribComplPoset10.top` with `⊤`. -/
theorem top_eq_top : top = (⊤ : NonDistribComplPoset10) :=
  rfl

@[simp, grind =] theorem compl_bot : (⊥ : NonDistribComplPoset10)ᶜ = ⊤ := rfl

@[simp, grind =] theorem compl_a : aᶜ = a' := rfl

@[simp, grind =] theorem compl_b : bᶜ = b' := rfl

@[simp, grind =] theorem compl_c : cᶜ = c' := rfl

@[simp, grind =] theorem compl_d : dᶜ = d' := rfl

@[simp, grind =] theorem compl_d' : d'ᶜ = d := rfl

@[simp, grind =] theorem compl_c' : c'ᶜ = c := rfl

@[simp, grind =] theorem compl_b' : b'ᶜ = b := rfl

@[simp, grind =] theorem compl_a' : a'ᶜ = a := rfl

@[simp, grind =] theorem compl_top : (⊤ : NonDistribComplPoset10)ᶜ = ⊥ := rfl

/-- `PaperLib.Order.NonDistribComplPoset10` forms an `Orthoposet`: complementation is an
involutive, order-reversing complementation operation. -/
instance instOrthoposet : Orthoposet NonDistribComplPoset10 where
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} := by cases x <;> cases y <;> decide
  isGLB_compl x := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro y (hy | hy) <;> rw [hy] <;> cases x <;> rfl
    · have h1 := hw (Set.mem_insert x ({xᶜ} : Set NonDistribComplPoset10))
      have h2 := hw (Set.mem_insert_of_mem x rfl)
      revert h1 h2
      cases x <;> cases w <;> decide
  isLUB_compl x := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro y (hy | hy) <;> rw [hy] <;> cases x <;> rfl
    · have h1 := hw (Set.mem_insert x ({xᶜ} : Set NonDistribComplPoset10))
      have h2 := hw (Set.mem_insert_of_mem x rfl)
      revert h1 h2
      cases x <;> cases w <;> decide

/-- In `PaperLib.Order.NonDistribComplPoset10`, `c` lies in
`lowerBounds (upperBounds {a, b} ∪ {c})`. -/
theorem c_mem_lowerBounds_upperBounds_a_b_union_c :
    c ∈ lowerBounds (upperBounds ({a, b} : Set NonDistribComplPoset10) ∪ {c}) := by
  rintro u (hu | hu)
  · have ha : a ≤ u := hu (Set.mem_insert a {b})
    have hb : b ≤ u := hu (Set.mem_insert_of_mem a rfl)
    revert ha hb
    cases u <;> decide
  · rw [Set.mem_singleton_iff.mp hu]

/-- In `PaperLib.Order.NonDistribComplPoset10`, `lowerBounds {a, c} = {⊥}`. -/
theorem lowerBounds_a_c : lowerBounds ({a, c} : Set NonDistribComplPoset10) = {⊥} := by
  ext w
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  cases w <;> decide

/-- In `PaperLib.Order.NonDistribComplPoset10`, `lowerBounds {b, c} = {⊥}`. -/
theorem lowerBounds_b_c : lowerBounds ({b, c} : Set NonDistribComplPoset10) = {⊥} := by
  ext w
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  cases w <;> decide

/-- In `PaperLib.Order.NonDistribComplPoset10`,
`lowerBounds (upperBounds (lowerBounds {a, c} ∪ lowerBounds {b, c})) = {⊥}`. -/
theorem lowerBounds_upperBounds_lowerBounds_a_c_b_c :
    lowerBounds (upperBounds (lowerBounds ({a, c} : Set NonDistribComplPoset10) ∪
      lowerBounds {b, c})) = {⊥} := by
  rw [lowerBounds_a_c, lowerBounds_b_c, Set.union_self, upperBounds_singleton]
  ext w
  simp only [mem_lowerBounds, Set.mem_Ici, Set.mem_singleton_iff]
  exact ⟨fun h ↦ le_bot_iff.mp (h ⊥ le_rfl), fun h u hu ↦ h ▸ hu⟩

/-- Explicit failure of the Larmerová–Rachůnek distributive cone identity at `(a, b, c)` in
`PaperLib.Order.NonDistribComplPoset10`. -/
theorem lowerBounds_upperBounds_a_b_union_c_ne :
    lowerBounds (upperBounds ({a, b} : Set NonDistribComplPoset10) ∪ {c}) ≠
      lowerBounds (upperBounds (lowerBounds {a, c} ∪ lowerBounds {b, c})) := by
  intro heq
  have hc : c ∈ lowerBounds (upperBounds (lowerBounds ({a, c} : Set NonDistribComplPoset10) ∪
      lowerBounds {b, c})) :=
    heq ▸ c_mem_lowerBounds_upperBounds_a_b_union_c
  rw [lowerBounds_upperBounds_lowerBounds_a_c_b_c, Set.mem_singleton_iff] at hc
  exact absurd hc (by decide)

/-- In `PaperLib.Order.NonDistribComplPoset10`, `lowerBounds {bᶜ, c} = {⊥}`. -/
theorem lowerBounds_b_compl_c :
    lowerBounds ({bᶜ, c} : Set NonDistribComplPoset10) = {⊥} := by
  ext w
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  cases w <;> decide

/-- In `PaperLib.Order.NonDistribComplPoset10`, `lowerBounds {b, cᶜ} = {⊥}`. -/
theorem lowerBounds_b_c_compl :
    lowerBounds ({b, cᶜ} : Set NonDistribComplPoset10) = {⊥} := by
  ext w
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  cases w <;> decide

/-- In `PaperLib.Order.NonDistribComplPoset10`, `PaperLib.Order.symmDiffOp b c = {⊥}` even though
`b ≠ c`, showing that cone distributivity is essential for
`PaperLib.BooleanPoset.symmDiffOp_eq_singleton_bot_iff`. -/
theorem symmDiffOp_b_c :
    symmDiffOp NonDistribComplPoset10.b NonDistribComplPoset10.c = {⊥} := by
  rw [symmDiffOp_def, lowerBounds_b_compl_c, lowerBounds_b_c_compl, Set.union_self]
  exact minimalElements_upperBounds_singleton_eq ⊥

/-- Distinctness of the atoms `b` and `c` in `PaperLib.Order.NonDistribComplPoset10`. -/
theorem b_ne_c : NonDistribComplPoset10.b ≠ NonDistribComplPoset10.c := by
  decide

/-- Joint witness in `PaperLib.Order.NonDistribComplPoset10`: `symmDiffOp b c = {⊥}` while
`b ≠ c`. -/
theorem symmDiffOp_b_c_and_ne :
    symmDiffOp NonDistribComplPoset10.b NonDistribComplPoset10.c = {⊥} ∧
      NonDistribComplPoset10.b ≠ NonDistribComplPoset10.c :=
  ⟨symmDiffOp_b_c, b_ne_c⟩

end NonDistribComplPoset10

/-- `PaperLib.Order.NonDistribComplPoset10` is not a distributive poset
(`¬ PaperLib.Order.IsDistributivePoset`). -/
theorem not_isDistributivePoset_nonDistribComplPoset10 :
    ¬ IsDistributivePoset NonDistribComplPoset10 := by
  intro h
  exact NonDistribComplPoset10.lowerBounds_upperBounds_a_b_union_c_ne
    (h.lowerBounds_upperBounds_union_singleton
      NonDistribComplPoset10.a NonDistribComplPoset10.b NonDistribComplPoset10.c)

/-- `PaperLib.Order.NonDistribComplPoset10` admits no compatible `BooleanPoset` structure. -/
theorem not_exists_booleanPoset_nonDistribComplPoset10 :
    ¬ ∃ inst : BooleanPoset NonDistribComplPoset10,
      inst.toPartialOrder = NonDistribComplPoset10.instPartialOrder := by
  rintro ⟨inst, hinst⟩
  apply not_isDistributivePoset_nonDistribComplPoset10
  rw [isDistributivePoset_iff]
  intro x y z
  have hlb : ∀ s : Set NonDistribComplPoset10,
      @lowerBounds NonDistribComplPoset10 inst.toPartialOrder.toPreorder.toLE s = lowerBounds s :=
    fun s ↦ by
      ext w
      exact forall₂_congr fun _ _ ↦ hinst ▸ Iff.rfl
  have hub : ∀ s : Set NonDistribComplPoset10,
      @upperBounds NonDistribComplPoset10 inst.toPartialOrder.toPreorder.toLE s = upperBounds s :=
    fun s ↦ by
      ext w
      exact forall₂_congr fun _ _ ↦ hinst ▸ Iff.rfl
  have h := @IsDistributivePoset.lowerBounds_upperBounds_union_singleton
    NonDistribComplPoset10 inst.toPartialOrder inst.toIsDistributivePoset x y z
  simpa only [hlb, hub] using h

/-! ### Infinite unsaturated Boolean poset -/

/-- Carrier family of subsets of `ℕ ⊕ Bool` defining `PaperLib.Order.InfBooleanPoset`:
subsets `S` whose `ℕ`-part `S ∩ Set.range Sum.inl` is finite when `S` omits at least one `Bool`
element, or cofinite in `Set.range Sum.inl` when `S` contains at least one `Bool` element. -/
def infBooleanPosetCarrier : Set (Set (ℕ ⊕ Bool)) :=
  {S : Set (ℕ ⊕ Bool) |
    ((S ∩ Set.range Sum.inl).Finite ∧ ¬ (Sum.inr true ∈ S ∧ Sum.inr false ∈ S)) ∨
    ((Set.range Sum.inl \ S).Finite ∧ (Sum.inr true ∈ S ∨ Sum.inr false ∈ S))}

/-- Definitional unfolding of `PaperLib.Order.infBooleanPosetCarrier`. -/
theorem infBooleanPosetCarrier_def :
    infBooleanPosetCarrier =
      {S : Set (ℕ ⊕ Bool) |
        ((S ∩ Set.range Sum.inl).Finite ∧ ¬ (Sum.inr true ∈ S ∧ Sum.inr false ∈ S)) ∨
        ((Set.range Sum.inl \ S).Finite ∧ (Sum.inr true ∈ S ∨ Sum.inr false ∈ S))} := by
  rfl

/-- Membership characterization for `PaperLib.Order.infBooleanPosetCarrier`. -/
@[simp, grind =]
theorem mem_infBooleanPosetCarrier_iff {S : Set (ℕ ⊕ Bool)} :
    S ∈ infBooleanPosetCarrier ↔
      ((S ∩ Set.range Sum.inl).Finite ∧ ¬ (Sum.inr true ∈ S ∧ Sum.inr false ∈ S)) ∨
      ((Set.range Sum.inl \ S).Finite ∧ (Sum.inr true ∈ S ∨ Sum.inr false ∈ S)) := by
  rfl

/-- `Set.univ` belongs to `PaperLib.Order.infBooleanPosetCarrier`. -/
theorem mem_infBooleanPosetCarrier_univ :
    (Set.univ : Set (ℕ ⊕ Bool)) ∈ infBooleanPosetCarrier := by
  refine Or.inr ⟨?_, Or.inl (Set.mem_univ _)⟩
  rw [Set.sdiff_univ]
  exact Set.finite_empty

/-- `PaperLib.Order.infBooleanPosetCarrier` is closed under set complementation `ᶜ`. -/
theorem mem_infBooleanPosetCarrier_compl {S : Set (ℕ ⊕ Bool)}
    (hS : S ∈ infBooleanPosetCarrier) :
    Sᶜ ∈ infBooleanPosetCarrier := by
  have h1 : Sᶜ ∩ Set.range Sum.inl = Set.range Sum.inl \ S := by
    rw [Set.inter_comm, ← Set.sdiff_eq]
  have h2 : Set.range Sum.inl \ Sᶜ = S ∩ Set.range Sum.inl := by
    rw [Set.sdiff_compl, Set.inter_comm]
  rcases hS with ⟨hfin, hnot⟩ | ⟨hcofin, hor⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rwa [h2]
    · simp only [Set.mem_compl_iff]
      exact not_and_or.mp hnot
  · refine Or.inl ⟨?_, ?_⟩
    · rwa [h1]
    · simp only [Set.mem_compl_iff, not_and, not_not]
      intro ht
      by_contra hf
      exact hor.elim ht hf

/-- Every singleton `{z} : Set (ℕ ⊕ Bool)` belongs to `PaperLib.Order.infBooleanPosetCarrier`. -/
theorem mem_infBooleanPosetCarrier_singleton (z : ℕ ⊕ Bool) :
    ({z} : Set (ℕ ⊕ Bool)) ∈ infBooleanPosetCarrier := by
  refine Or.inl ⟨(Set.finite_singleton z).subset Set.inter_subset_left, ?_⟩
  rintro ⟨ht, hf⟩
  rw [Set.mem_singleton_iff] at ht hf
  exact Bool.false_ne_true (Sum.inr.inj (hf.trans ht.symm))

/-- Every cosingleton `{z}ᶜ : Set (ℕ ⊕ Bool)` belongs to
`PaperLib.Order.infBooleanPosetCarrier`. -/
theorem mem_infBooleanPosetCarrier_compl_singleton (z : ℕ ⊕ Bool) :
    ({z} : Set (ℕ ⊕ Bool))ᶜ ∈ infBooleanPosetCarrier :=
  mem_infBooleanPosetCarrier_compl (mem_infBooleanPosetCarrier_singleton z)

/-- For every `b : Bool`, `Set.range Sum.inl ∪ {Sum.inr b}` belongs to
`PaperLib.Order.infBooleanPosetCarrier`. -/
theorem mem_infBooleanPosetCarrier_range_inl_union_inr (b : Bool) :
    (Set.range Sum.inl ∪ {Sum.inr b} : Set (ℕ ⊕ Bool)) ∈ infBooleanPosetCarrier := by
  refine Or.inr ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr Set.subset_union_left]
    exact Set.finite_empty
  · cases b
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr rfl)

/-- Infinite unsaturated Boolean poset realized as the subtype of `Set (ℕ ⊕ Bool)` consisting of
all sets in `PaperLib.Order.infBooleanPosetCarrier`. -/
abbrev InfBooleanPoset : Type :=
  {S : Set (ℕ ⊕ Bool) // S ∈ infBooleanPosetCarrier}

namespace InfBooleanPoset

open scoped PaperLib.Order.InfBooleanPoset

/-- `PaperLib.Order.InfBooleanPoset` forms a `BooleanPoset` under inclusion and set complementation,
constructed via `PaperLib.BooleanPoset.ofSingletonSubsetFamily`. -/
instance instBooleanPoset : BooleanPoset InfBooleanPoset :=
  BooleanPoset.ofSingletonSubsetFamily infBooleanPosetCarrier
    mem_infBooleanPosetCarrier_univ
    (fun _ hs ↦ mem_infBooleanPosetCarrier_compl hs)
    mem_infBooleanPosetCarrier_singleton

/-- Ordering characterization on `PaperLib.Order.InfBooleanPoset`. -/
@[scoped simp, scoped grind =]
theorem le_iff {x y : InfBooleanPoset} : x ≤ y ↔ x.val ⊆ y.val :=
  Iff.rfl

/-- Underlying subset of `⊥ : PaperLib.Order.InfBooleanPoset`. -/
@[scoped simp, scoped grind =]
theorem bot_val : (⊥ : InfBooleanPoset).val = ∅ :=
  rfl

/-- Underlying subset of `⊤ : PaperLib.Order.InfBooleanPoset`. -/
@[scoped simp, scoped grind =]
theorem top_val : (⊤ : InfBooleanPoset).val = Set.univ :=
  rfl

/-- Underlying subset of `xᶜ` in `PaperLib.Order.InfBooleanPoset`. -/
@[scoped simp, scoped grind =]
theorem compl_val (x : InfBooleanPoset) : xᶜ.val = x.valᶜ :=
  rfl

/-- Singleton element `{z}` inside `PaperLib.Order.InfBooleanPoset`. -/
@[expose]
def singleton (z : ℕ ⊕ Bool) : InfBooleanPoset :=
  ⟨{z}, mem_infBooleanPosetCarrier_singleton z⟩

/-- Underlying subset of `PaperLib.Order.InfBooleanPoset.singleton z`. -/
@[simp, grind =]
theorem singleton_val (z : ℕ ⊕ Bool) : (singleton z).val = {z} :=
  rfl

/-- Injectivity of `PaperLib.Order.InfBooleanPoset.singleton`. -/
theorem singleton_injective : Function.Injective singleton :=
  fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)

/-- `PaperLib.Order.InfBooleanPoset` is infinite, witnessed by `n ↦ {Sum.inl n}`. -/
instance instInfinite : Infinite InfBooleanPoset :=
  Infinite.of_injective (fun n : ℕ ↦ singleton (Sum.inl n))
    (singleton_injective.comp Sum.inl_injective)

/-- Explicit cone-closure characterization on `PaperLib.Order.InfBooleanPoset`: for every subset
`A : Set InfBooleanPoset`, `lowerBounds (upperBounds A) = {w | w.val ⊆ ⋃ s ∈ A, s.val}`. -/
theorem lowerBounds_upperBounds_eq (A : Set InfBooleanPoset) :
    lowerBounds (upperBounds A) = {w : InfBooleanPoset | w.val ⊆ ⋃ s ∈ A, s.val} :=
  BooleanPoset.lowerBounds_upperBounds_subsetFamily infBooleanPosetCarrier
    (fun _ hs ↦ mem_infBooleanPosetCarrier_compl hs)
    mem_infBooleanPosetCarrier_singleton A

/-- First witness element `{Sum.inr true}` in `PaperLib.Order.InfBooleanPoset`. -/
@[expose]
def witnessX : InfBooleanPoset :=
  singleton (Sum.inr true)

/-- Second witness element `Set.range Sum.inl ∪ {Sum.inr true}` in
`PaperLib.Order.InfBooleanPoset`. -/
@[expose]
def witnessY : InfBooleanPoset :=
  ⟨Set.range Sum.inl ∪ {Sum.inr true}, mem_infBooleanPosetCarrier_range_inl_union_inr true⟩

/-- Companion minimal upper bound `Set.range Sum.inl ∪ {Sum.inr false}` in
`PaperLib.Order.InfBooleanPoset`. -/
@[expose]
def witnessYAlt : InfBooleanPoset :=
  ⟨Set.range Sum.inl ∪ {Sum.inr false}, mem_infBooleanPosetCarrier_range_inl_union_inr false⟩

@[simp, grind =]
theorem witnessX_val : witnessX.val = {Sum.inr true} :=
  rfl

@[simp, grind =]
theorem witnessY_val : witnessY.val = Set.range Sum.inl ∪ {Sum.inr true} :=
  rfl

@[simp, grind =]
theorem witnessYAlt_val : witnessYAlt.val = Set.range Sum.inl ∪ {Sum.inr false} :=
  rfl

/-- Complement of `witnessY` in `Order.InfBooleanPoset` has underlying set `{Sum.inr false}`. -/
@[simp, grind =]
theorem witnessY_compl_val : witnessYᶜ.val = {Sum.inr false} := by
  ext z
  rcases z with n | b
  · simp
  · cases b <;> simp

/-- Characterization of `lowerBounds {witnessXᶜ, witnessY}` in `Order.InfBooleanPoset` as all
finite subsets of `Set.range Sum.inl`. -/
theorem mem_lowerBounds_witnessX_compl_witnessY_iff {t : InfBooleanPoset} :
    t ∈ lowerBounds ({witnessXᶜ, witnessY} : Set InfBooleanPoset) ↔
      t.val ⊆ Set.range Sum.inl ∧ t.val.Finite := by
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, le_iff, compl_val, witnessX_val, witnessY_val, Set.subset_compl_singleton_iff]
  refine ⟨fun ⟨ht_not, ht_sub⟩ ↦ ?_, fun ⟨hsub, hfin⟩ ↦ ⟨?_, hsub.trans Set.subset_union_left⟩⟩
  · have hsub : t.val ⊆ Set.range Sum.inl := by
      intro z hz
      rcases ht_sub hz with hz_inl | hz_inr
      · exact hz_inl
      · exact absurd (Set.mem_singleton_iff.mp hz_inr ▸ hz) ht_not
    have ht_false : Sum.inr false ∉ t.val := by
      intro hf
      rcases hsub hf with ⟨n, hn⟩
      exact Sum.inl_ne_inr hn
    rcases t.2 with ⟨hfin, _⟩ | ⟨_, hor⟩
    · refine ⟨hsub, ?_⟩
      rwa [Set.inter_eq_left.mpr hsub] at hfin
    · exact absurd hor (not_or.mpr ⟨ht_not, ht_false⟩)
  · intro ht
    rcases hsub ht with ⟨n, hn⟩
    exact Sum.inl_ne_inr hn

/-- In `Order.InfBooleanPoset`, the binary lower cone `lowerBounds {witnessXᶜ, witnessY}` has no
maximal elements (`maximalElements (lowerBounds {witnessXᶜ, witnessY}) = ∅`). -/
theorem maximalElements_lowerBounds_witnessX_compl_witnessY :
    maximalElements (lowerBounds ({witnessXᶜ, witnessY} : Set InfBooleanPoset)) = ∅ := by
  ext m
  simp only [mem_maximalElements_iff, mem_lowerBounds_witnessX_compl_witnessY_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hm_sub, hm_fin⟩ hmax
  have hpre_fin : (Sum.inl ⁻¹' m.val : Set ℕ).Finite :=
    hm_fin.preimage Sum.inl_injective.injOn
  have hne_univ : (Sum.inl ⁻¹' m.val : Set ℕ) ≠ Set.univ :=
    fun h ↦ Set.infinite_univ (h ▸ hpre_fin)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Sum.inl n ∉ m.val := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  have hins_sub : insert (Sum.inl n) m.val ⊆ Set.range Sum.inl :=
    Set.insert_subset ⟨n, rfl⟩ hm_sub
  have hins_fin : (insert (Sum.inl n) m.val).Finite := hm_fin.insert (Sum.inl n)
  have hins_mem : insert (Sum.inl n) m.val ∈ infBooleanPosetCarrier := by
    refine Or.inl ⟨hins_fin.inter_of_left _, ?_⟩
    rintro ⟨ht, _⟩
    rcases hins_sub ht with ⟨k, hk⟩
    exact Sum.inl_ne_inr hk
  let m' : InfBooleanPoset := ⟨insert (Sum.inl n) m.val, hins_mem⟩
  have hm'_eq : m' = m :=
    hmax m' ⟨hins_sub, hins_fin⟩ (Set.subset_insert (Sum.inl n) m.val)
  exact hn (hm'_eq ▸ Set.mem_insert (Sum.inl n) m.val)

/-- In `Order.InfBooleanPoset`, `lowerBounds {witnessX, witnessYᶜ} = {⊥}`. -/
theorem lowerBounds_witnessX_witnessY_compl :
    lowerBounds ({witnessX, witnessYᶜ} : Set InfBooleanPoset) = {⊥} := by
  ext t
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, le_iff, witnessX_val, witnessY_compl_val]
  rw [Subtype.ext_iff, bot_val]
  refine ⟨fun ⟨ht1, ht2⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_,
    fun h ↦ by rw [h]; exact ⟨Set.empty_subset _, Set.empty_subset _⟩⟩
  have h1 := Set.mem_singleton_iff.mp (ht1 hz)
  have h2 := Set.mem_singleton_iff.mp (ht2 hz)
  exact Bool.false_ne_true (Sum.inr.inj (h2.symm.trans h1))

/-- In `Order.InfBooleanPoset`, the minimal upper bounds of
`maximalElements (lowerBounds {witnessXᶜ, witnessY})` union
`maximalElements (lowerBounds {witnessX, witnessYᶜ})` equal `{⊥}`. -/
theorem minimalElements_upperBounds_maximalElements_witnessX_witnessY :
    minimalElements (upperBounds
      (maximalElements (lowerBounds ({witnessXᶜ, witnessY} : Set InfBooleanPoset)) ∪
        maximalElements (lowerBounds {witnessX, witnessYᶜ}))) = {⊥} := by
  rw [maximalElements_lowerBounds_witnessX_compl_witnessY, lowerBounds_witnessX_witnessY_compl,
    maximalElements_singleton, Set.empty_union]
  exact minimalElements_upperBounds_singleton_eq ⊥

/-- Characterization of
`upperBounds (lowerBounds {witnessXᶜ, witnessY} ∪ lowerBounds {witnessX, witnessYᶜ})`
in `Order.InfBooleanPoset` as all elements containing `Set.range Sum.inl`. -/
theorem mem_upperBounds_symmDiff_witnessX_witnessY_iff {w : InfBooleanPoset} :
    w ∈ upperBounds (lowerBounds ({witnessXᶜ, witnessY} : Set InfBooleanPoset) ∪
      lowerBounds {witnessX, witnessYᶜ}) ↔ Set.range Sum.inl ⊆ w.val := by
  refine ⟨fun hw z hz ↦ ?_, fun hw t ht ↦ ?_⟩
  · rcases hz with ⟨n, rfl⟩
    have hmem : singleton (Sum.inl n) ∈
        lowerBounds ({witnessXᶜ, witnessY} : Set InfBooleanPoset) := by
      rw [mem_lowerBounds_witnessX_compl_witnessY_iff]
      exact ⟨Set.singleton_subset_iff.mpr ⟨n, rfl⟩, Set.finite_singleton _⟩
    exact hw (Or.inl hmem) rfl
  · rcases ht with ht | ht
    · exact ((mem_lowerBounds_witnessX_compl_witnessY_iff.mp ht).1).trans hw
    · rw [lowerBounds_witnessX_witnessY_compl, Set.mem_singleton_iff] at ht
      rw [ht]
      exact bot_le

/-- In `Order.InfBooleanPoset`, `symmDiffOp witnessX witnessY` equals the two-element antichain
`{witnessY, witnessYAlt}`, i.e.
`{Set.range Sum.inl ∪ {Sum.inr true}, Set.range Sum.inl ∪ {Sum.inr false}}`. -/
theorem symmDiffOp_witnessX_witnessY :
    symmDiffOp witnessX witnessY = {witnessY, witnessYAlt} := by
  have hrange_inf : ¬ (Set.range (Sum.inl : ℕ → ℕ ⊕ Bool)).Finite :=
    Set.infinite_range_of_injective Sum.inl_injective
  have hcases : ∀ w : InfBooleanPoset, Set.range Sum.inl ⊆ w.val →
      witnessY ≤ w ∨ witnessYAlt ≤ w := by
    intro w hw
    rcases w.2 with ⟨hfin, _⟩ | ⟨_, hor⟩
    · rw [Set.inter_eq_right.mpr hw] at hfin
      exact absurd hfin hrange_inf
    · rcases hor with ht | hf
      · exact Or.inl (Set.union_subset hw (Set.singleton_subset_iff.mpr ht))
      · exact Or.inr (Set.union_subset hw (Set.singleton_subset_iff.mpr hf))
  ext w
  simp only [mem_symmDiffOp_iff, mem_minimalElements_iff,
    mem_upperBounds_symmDiff_witnessX_witnessY_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hw, hmin⟩ ↦ ?_, ?_⟩
  · rcases hcases w hw with hy | hyalt
    · exact Or.inl (hmin witnessY Set.subset_union_left hy).symm
    · exact Or.inr (hmin witnessYAlt Set.subset_union_left hyalt).symm
  · rintro (rfl | rfl)
    · refine ⟨Set.subset_union_left, fun v hv hvw ↦ ?_⟩
      rcases hcases v hv with hy | hyalt
      · exact le_antisymm hvw hy
      · have hf : Sum.inr false ∈ witnessY.val := hvw (hyalt (Or.inr rfl))
        rcases hf with ⟨n, hn⟩ | hf
        · exact absurd hn Sum.inl_ne_inr
        · exact absurd (Sum.inr.inj (Set.mem_singleton_iff.mp hf)) Bool.false_ne_true
    · refine ⟨Set.subset_union_left, fun v hv hvw ↦ ?_⟩
      rcases hcases v hv with hy | hyalt
      · have ht : Sum.inr true ∈ witnessYAlt.val := hvw (hy (Or.inr rfl))
        rcases ht with ⟨n, hn⟩ | ht
        · exact absurd hn Sum.inl_ne_inr
        · exact absurd (Sum.inr.inj (Set.mem_singleton_iff.mp ht)) (by decide)
      · exact le_antisymm hvw hyalt

/-- In `Order.InfBooleanPoset`, `symmDiffOp witnessX witnessY` differs from the minimal upper bounds
of `maximalElements (lowerBounds {witnessXᶜ, witnessY})` union
`maximalElements (lowerBounds {witnessX, witnessYᶜ})`, separating general Boolean posets from
saturated Boolean posets. -/
theorem symmDiffOp_ne_minimalElements_maximalElements :
    symmDiffOp witnessX witnessY ≠
      minimalElements (upperBounds
        (maximalElements (lowerBounds ({witnessXᶜ, witnessY} : Set InfBooleanPoset)) ∪
          maximalElements (lowerBounds {witnessX, witnessYᶜ}))) := by
  rw [symmDiffOp_witnessX_witnessY, minimalElements_upperBounds_maximalElements_witnessX_witnessY]
  intro heq
  have hy : witnessY ∈ ({⊥} : Set InfBooleanPoset) := heq ▸ Set.mem_insert witnessY {witnessYAlt}
  have hy_val : witnessY.val = (⊥ : InfBooleanPoset).val :=
    congrArg Subtype.val (Set.mem_singleton_iff.mp hy)
  have hmem : Sum.inr true ∈ (⊥ : InfBooleanPoset).val :=
    hy_val ▸ (Or.inr rfl : Sum.inr true ∈ witnessY.val)
  exact hmem

/-- Existential separation statement in `Order.InfBooleanPoset`: there exist `x, y` whose
symmetric difference does not coincide with the maximal-lower-bound approximation. -/
theorem exists_symmDiffOp_ne_minimalElements_maximalElements :
    ∃ x y : InfBooleanPoset,
      symmDiffOp x y ≠
        minimalElements (upperBounds
          (maximalElements (lowerBounds {xᶜ, y}) ∪ maximalElements (lowerBounds {x, yᶜ}))) :=
  ⟨witnessX, witnessY, symmDiffOp_ne_minimalElements_maximalElements⟩

end InfBooleanPoset

/-- `PaperLib.Order.InfBooleanPoset` is not a saturated poset (`¬ Order.IsSaturatedPoset`). -/
theorem not_isSaturatedPoset_infBooleanPoset : ¬ IsSaturatedPoset InfBooleanPoset := by
  intro h
  have hne := @maximalElements_lowerBounds_nonempty InfBooleanPoset _ _ h
    InfBooleanPoset.witnessXᶜ InfBooleanPoset.witnessY
  rw [InfBooleanPoset.maximalElements_lowerBounds_witnessX_compl_witnessY] at hne
  exact hne.ne_empty rfl

end Order

end PaperLib
