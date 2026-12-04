module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Well-Founded Additive Submonoids and Lexicographic Products

This file develops reusable order-theoretic infrastructure for well-foundedness (`Set.IsWF`) of
additive submonoid closures, explicit natural-number linear combination sets, and lexicographic
products.

In any linearly ordered cancellative commutative additive monoid, if a subset `Y` is well-founded
and consists of nonnegative elements, then its additive submonoid closure
`(AddSubmonoid.closure Y : Set α)` — equivalently, the set `Set.natLinearCombinationSet Y` of
all finite natural-number linear combinations `∑ i, a i • y i` of elements of `Y` — is
well-founded. When `Y` is nonempty, every element in `Set.natLinearCombinationSet Y` bounds the
total multiplicity `∑ i, a i` by `hY.min hne`, yielding the real floor bound
`∑ i, a i ≤ ⌊x / hY.min hne⌋₊` for `Y ⊆ (0, ∞)`.

We further establish well-foundedness of lexicographic products `Set.IsWF.prodLex` and
`Set.IsWF.prodLex_nat`, together with their `WellFoundedLT` subtype instances and an exact `iff`
characterization for nonempty factors, plus positive and hypothesis-sharpness witnesses in `ℝ`.

## Main declarations

- `Set.natLinearCombinationSet`, `Set.natLinearCombinationSet_def`,
  `Set.mem_natLinearCombinationSet_iff`, `Set.mem_natLinearCombinationSet_iff_mul`
- `Set.natLinearCombinationSet_eq_addSubmonoid_closure`
- `Set.IsWF.addSubmonoid_closure_of_nonneg`, `Set.IsWF.addSubmonoid_closure`
- `Set.IsWF.natLinearCombinationSet`, `Set.IsWF.natLinearCombinationSet_of_pos`
- `Set.IsWF.sum_nsmul_min_le`, `Set.IsWF.sum_le_natFloor_div_min`
- `Set.IsWF.wellFoundedLT`, `Set.IsWF.prodLex`, `Set.isWF_prodLex_iff`
- `Set.IsWF.prodLex_of_wellFoundedLT`, `Set.IsWF.prodLex_nat`
- `Set.IsWF.wellFoundedLT_prodLex`, `Set.IsWF.wellFoundedLT_prodLex_nat`,
  `Set.IsWF.wellFoundedLT_subtype_prodLex`, `Set.IsWF.wellFoundedLT_subtype_prodLex_nat`
- `Set.isWF_addSubmonoid_closure_one_sqrt_two`,
  `Set.isWF_natLinearCombinationSet_one_sqrt_two`,
  `Set.not_isWF_addSubmonoid_closure_neg_one`,
  `Set.not_isWF_addSubmonoid_closure_inv_nat_succ`,
  `Set.not_isWF_prodLex_nat_neg_nat`
-/

@[expose] public section

namespace Set

section NatLinearCombinationSet

variable {α : Type*} [AddCommMonoid α]

/-- The set of all finite natural-number linear combinations `∑ i, a i • y i` of elements of `Y`
in a commutative additive monoid `α`. -/
def natLinearCombinationSet (Y : Set α) : Set α :=
  {x : α | ∃ (m : ℕ) (a : Fin m → ℕ) (y : Fin m → α),
    (∀ i, y i ∈ Y) ∧ x = ∑ i, a i • y i}

/-- Definitional unfolding lemma for `Set.natLinearCombinationSet`. -/
theorem natLinearCombinationSet_def (Y : Set α) :
    natLinearCombinationSet Y =
      {x : α | ∃ (m : ℕ) (a : Fin m → ℕ) (y : Fin m → α),
        (∀ i, y i ∈ Y) ∧ x = ∑ i, a i • y i} :=
  rfl

@[simp, grind =]
theorem mem_natLinearCombinationSet_iff {Y : Set α} {x : α} :
    x ∈ natLinearCombinationSet Y ↔
      ∃ (m : ℕ) (a : Fin m → ℕ) (y : Fin m → α),
        (∀ i, y i ∈ Y) ∧ x = ∑ i, a i • y i :=
  Iff.rfl

/-- In a semiring (such as `ℝ`), membership in `Set.natLinearCombinationSet Y` is equivalently
expressed using ordinary multiplication `(a i : R) * y i`. -/
theorem mem_natLinearCombinationSet_iff_mul {R : Type*} [NonAssocSemiring R]
    {Y : Set R} {x : R} :
    x ∈ natLinearCombinationSet Y ↔
      ∃ (m : ℕ) (a : Fin m → ℕ) (y : Fin m → R),
        (∀ i, y i ∈ Y) ∧ x = ∑ i, (a i : R) * y i := by
  simp_rw [mem_natLinearCombinationSet_iff, nsmul_eq_mul]

/-- The set of finite natural-number linear combinations of elements of `Y` coincides with the
underlying set of `AddSubmonoid.closure Y`. -/
theorem natLinearCombinationSet_eq_addSubmonoid_closure (Y : Set α) :
    natLinearCombinationSet Y = (AddSubmonoid.closure Y : Set α) := by
  ext x
  constructor
  · rintro ⟨m, a, y, hy, rfl⟩
    exact sum_mem fun i _ ↦ nsmul_mem (AddSubmonoid.subset_closure (hy i)) (a i)
  · intro hx
    refine AddSubmonoid.closure_induction
      (motive := fun z _ ↦ z ∈ natLinearCombinationSet Y) ?_ ?_ ?_ hx
    · intro y hy
      refine ⟨1, fun _ ↦ 1, fun _ ↦ y, fun _ ↦ hy, ?_⟩
      simp
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
      simp
    · rintro x₁ x₂ _ _ ⟨m₁, a₁, y₁, hy₁, rfl⟩ ⟨m₂, a₂, y₂, hy₂, rfl⟩
      refine ⟨m₁ + m₂, Fin.addCases a₁ a₂, Fin.addCases y₁ y₂, ?_, ?_⟩
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simpa using hy₁ j
        · intro j
          simpa using hy₂ j
      · rw [Fin.sum_univ_add]
        simp

/-- `0` always belongs to `Set.natLinearCombinationSet Y`. -/
theorem zero_mem_natLinearCombinationSet (Y : Set α) : (0 : α) ∈ natLinearCombinationSet Y := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure]
  exact zero_mem _

/-- Every generator set `Y` is contained in `Set.natLinearCombinationSet Y`. -/
theorem subset_natLinearCombinationSet (Y : Set α) : Y ⊆ natLinearCombinationSet Y := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure]
  exact AddSubmonoid.subset_closure

/-- `Set.natLinearCombinationSet Y` is closed under addition. -/
theorem add_mem_natLinearCombinationSet {Y : Set α} {x y : α}
    (hx : x ∈ natLinearCombinationSet Y) (hy : y ∈ natLinearCombinationSet Y) :
    x + y ∈ natLinearCombinationSet Y := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure] at hx hy ⊢
  exact add_mem hx hy

/-- `Set.natLinearCombinationSet Y` is closed under natural-number scalar multiplication. -/
theorem nsmul_mem_natLinearCombinationSet {Y : Set α} {x : α}
    (hx : x ∈ natLinearCombinationSet Y) (n : ℕ) :
    n • x ∈ natLinearCombinationSet Y := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure] at hx ⊢
  exact nsmul_mem hx n

/-- `Set.natLinearCombinationSet` is monotone in the generating set. -/
theorem natLinearCombinationSet_mono {Y₁ Y₂ : Set α} (h : Y₁ ⊆ Y₂) :
    natLinearCombinationSet Y₁ ⊆ natLinearCombinationSet Y₂ := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure,
    natLinearCombinationSet_eq_addSubmonoid_closure]
  exact AddSubmonoid.closure_mono h

@[simp]
theorem natLinearCombinationSet_empty :
    natLinearCombinationSet (∅ : Set α) = {0} := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure, AddSubmonoid.closure_empty]
  rfl

@[simp]
theorem natLinearCombinationSet_insert_zero (Y : Set α) :
    natLinearCombinationSet (insert 0 Y) = natLinearCombinationSet Y := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure,
    natLinearCombinationSet_eq_addSubmonoid_closure, AddSubmonoid.closure_insert_zero]

@[simp]
theorem natLinearCombinationSet_diff_zero (Y : Set α) :
    natLinearCombinationSet (Y \ {0}) = natLinearCombinationSet Y := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure,
    natLinearCombinationSet_eq_addSubmonoid_closure, AddSubmonoid.closure_sdiff_singleton_zero]

@[simp]
theorem natLinearCombinationSet_idem (Y : Set α) :
    natLinearCombinationSet (natLinearCombinationSet Y) = natLinearCombinationSet Y := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure,
    natLinearCombinationSet_eq_addSubmonoid_closure, AddSubmonoid.closure_eq]

/-- Additive monoid homomorphisms commute with `Set.natLinearCombinationSet`. -/
theorem image_natLinearCombinationSet {β : Type*} [AddCommMonoid β]
    (f : α →+ β) (Y : Set α) :
    f '' natLinearCombinationSet Y = natLinearCombinationSet (f '' Y) := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure,
    natLinearCombinationSet_eq_addSubmonoid_closure, ← AddSubmonoid.coe_map,
    AddMonoidHom.map_mclosure]

/-- Every finite natural-number linear combination of nonnegative elements is nonnegative. -/
theorem nonneg_of_mem_natLinearCombinationSet [PartialOrder α] [IsOrderedAddMonoid α]
    {Y : Set α} (hnonneg : ∀ y ∈ Y, 0 ≤ y) {x : α} (hx : x ∈ natLinearCombinationSet Y) :
    0 ≤ x := by
  rcases hx with ⟨m, a, y, hy, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ nsmul_nonneg (hnonneg (y i) (hy i)) (a i)

end NatLinearCombinationSet

section WellFoundedClosure

/-- If `Y` is a well-founded subset of nonnegative elements in a linearly ordered cancellative
commutative additive monoid, then its additive submonoid closure is well-founded. -/
theorem IsWF.addSubmonoid_closure_of_nonneg
    {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
    {Y : Set α} (hY : Y.IsWF) (hnonneg : ∀ y ∈ Y, 0 ≤ y) :
    (AddSubmonoid.closure Y : Set α).IsWF :=
  (hY.isPWO.addSubmonoid_closure hnonneg).isWF

/-- If `Y` is a well-founded subset of strictly positive elements in a linearly ordered
cancellative commutative additive monoid, then its additive submonoid closure is well-founded. -/
theorem IsWF.addSubmonoid_closure
    {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
    {Y : Set α} (hY : Y.IsWF) (hpos : ∀ y ∈ Y, 0 < y) :
    (AddSubmonoid.closure Y : Set α).IsWF :=
  hY.addSubmonoid_closure_of_nonneg fun y hy ↦ (hpos y hy).le

/-- If `Y` is a well-founded subset of nonnegative elements in a linearly ordered cancellative
commutative additive monoid, then the set of finite natural-number linear combinations of `Y` is
well-founded. -/
theorem IsWF.natLinearCombinationSet
    {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
    {Y : Set α} (hY : Y.IsWF) (hnonneg : ∀ y ∈ Y, 0 ≤ y) :
    (Set.natLinearCombinationSet Y).IsWF := by
  rw [natLinearCombinationSet_eq_addSubmonoid_closure]
  exact hY.addSubmonoid_closure_of_nonneg hnonneg

/-- If `Y` is a well-founded subset of strictly positive elements in a linearly ordered
cancellative commutative additive monoid, then the set of finite natural-number linear
combinations of `Y` is well-founded. -/
theorem IsWF.natLinearCombinationSet_of_pos
    {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
    {Y : Set α} (hY : Y.IsWF) (hpos : ∀ y ∈ Y, 0 < y) :
    (Set.natLinearCombinationSet Y).IsWF :=
  hY.natLinearCombinationSet fun y hy ↦ (hpos y hy).le

/-- In a linearly ordered additive commutative monoid, any finite natural-number linear combination
of elements of a nonempty well-founded set `Y` is bounded below by the total multiplicity times
`hY.min hne`. -/
theorem IsWF.sum_nsmul_min_le
    {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    {Y : Set α} (hY : Y.IsWF) (hne : Y.Nonempty) {m : ℕ} {a : Fin m → ℕ} {y : Fin m → α}
    (hy : ∀ i, y i ∈ Y) :
    (∑ i, a i) • hY.min hne ≤ ∑ i, a i • y i := by
  have hsum : (∑ i, a i) • hY.min hne = ∑ i, a i • hY.min hne := by
    classical
    induction Finset.univ (α := Fin m) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, add_nsmul, ih]
  rw [hsum]
  exact Finset.sum_le_sum fun i _ ↦ nsmul_le_nsmul_right (hY.min_le hne (hy i)) (a i)

/-- For a nonempty well-founded subset `Y ⊆ (0, ∞)` of `ℝ`, the total multiplicity
`∑ i, a i` of any representation `x = ∑ i, (a i : ℝ) * y i` (`y i ∈ Y`) is bounded above by
`⌊x / hY.min hne⌋₊`. -/
theorem IsWF.sum_le_natFloor_div_min
    {Y : Set ℝ} (hY : Y.IsWF) (hne : Y.Nonempty) (hpos : ∀ y ∈ Y, 0 < y)
    {m : ℕ} {a : Fin m → ℕ} {y : Fin m → ℝ} (hy : ∀ i, y i ∈ Y) :
    ∑ i, a i ≤ ⌊(∑ i, (a i : ℝ) * y i) / hY.min hne⌋₊ := by
  have hmin_pos : 0 < hY.min hne := hpos _ (hY.min_mem hne)
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hmin_pos]
  have hle := hY.sum_nsmul_min_le hne (a := a) hy
  simpa [nsmul_eq_mul] using hle

end WellFoundedClosure

section ProdLex

variable {α β : Type*} [LT α] [LT β]

/-- A well-founded subset `s` of a type with `<` carries a `WellFoundedLT` structure as a
subtype. -/
theorem IsWF.wellFoundedLT {s : Set α} (hs : s.IsWF) : WellFoundedLT s :=
  hs

/-- The lexicographic product of two well-founded subsets `X : Set α` and `Y : Set β` is
well-founded in `α ×ₗ β`. -/
theorem IsWF.prodLex {X : Set α} {Y : Set β} (hX : X.IsWF) (hY : Y.IsWF) :
    ({p : α ×ₗ β | (ofLex p).1 ∈ X ∧ (ofLex p).2 ∈ Y}).IsWF := by
  let s : Set (α ×ₗ β) := {p | (ofLex p).1 ∈ X ∧ (ofLex p).2 ∈ Y}
  have hfst : s.WellFoundedOn (Function.onFun (· < ·) fun p : α ×ₗ β ↦ (ofLex p).1) :=
    (hX.onFun (f := fun p : s ↦ (⟨(ofLex p.1).1, p.2.1⟩ : X))).mono fun _ _ h ↦ h
  have hsnd : ∀ a : α, (s ∩ (fun p : α ×ₗ β ↦ (ofLex p).1) ⁻¹' {a}).WellFoundedOn
      (Function.onFun (· < ·) fun p : α ×ₗ β ↦ (ofLex p).2) := fun a ↦
    (hY.onFun (f := fun p : ↑(s ∩ (fun p : α ×ₗ β ↦ (ofLex p).1) ⁻¹' {a}) ↦
      (⟨(ofLex p.1).2, p.2.1.2⟩ : Y))).mono fun _ _ h ↦ h
  exact Set.WellFoundedOn.prod_lex_of_wellFoundedOn_fiber hfst hsnd

/-- For nonempty subsets `X : Set α` and `Y : Set β`, their lexicographic product in
`α ×ₗ β` is well-founded if and only if both `X` and `Y` are well-founded. -/
theorem isWF_prodLex_iff {X : Set α} {Y : Set β} (hXne : X.Nonempty) (hYne : Y.Nonempty) :
    ({p : α ×ₗ β | (ofLex p).1 ∈ X ∧ (ofLex p).2 ∈ Y}).IsWF ↔ X.IsWF ∧ Y.IsWF := by
  constructor
  · intro hXY
    obtain ⟨x₀, hx₀⟩ := hXne
    obtain ⟨y₀, hy₀⟩ := hYne
    refine ⟨?_, ?_⟩
    · refine (hXY.onFun (f := fun x : X ↦ ⟨toLex (x.1, y₀), x.2, hy₀⟩)).mono ?_
      intro a b hab
      exact Prod.Lex.toLex_lt_toLex.mpr (.inl hab)
    · refine (hXY.onFun (f := fun y : Y ↦ ⟨toLex (x₀, y.1), hx₀, y.2⟩)).mono ?_
      intro a b hab
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, hab⟩)
  · rintro ⟨hX, hY⟩
    exact hX.prodLex hY

/-- If `X : Set α` is well-founded and `β` has `WellFoundedLT`, then
`{p : α ×ₗ β | (ofLex p).1 ∈ X}` is well-founded. -/
theorem IsWF.prodLex_of_wellFoundedLT [WellFoundedLT β] {X : Set α} (hX : X.IsWF) :
    ({p : α ×ₗ β | (ofLex p).1 ∈ X}).IsWF := by
  have h := hX.prodLex (IsWF.of_wellFoundedLT (Set.univ : Set β))
  simpa using h

/-- If `X : Set α` is well-founded, then `{p : α ×ₗ ℕ | (ofLex p).1 ∈ X}` is
well-founded. -/
theorem IsWF.prodLex_nat {X : Set α} (hX : X.IsWF) :
    ({p : α ×ₗ ℕ | (ofLex p).1 ∈ X}).IsWF :=
  hX.prodLex_of_wellFoundedLT

/-- `WellFoundedLT` on the lexicographic product subset
`{p : α ×ₗ β | (ofLex p).1 ∈ X ∧ (ofLex p).2 ∈ Y}`. -/
theorem IsWF.wellFoundedLT_prodLex {X : Set α} {Y : Set β} (hX : X.IsWF) (hY : Y.IsWF) :
    WellFoundedLT {p : α ×ₗ β | (ofLex p).1 ∈ X ∧ (ofLex p).2 ∈ Y} :=
  (hX.prodLex hY).wellFoundedLT

/-- `WellFoundedLT` on `{p : α ×ₗ ℕ | (ofLex p).1 ∈ X}` for any well-founded
`X : Set α`. -/
theorem IsWF.wellFoundedLT_prodLex_nat {X : Set α} (hX : X.IsWF) :
    WellFoundedLT {p : α ×ₗ ℕ | (ofLex p).1 ∈ X} :=
  hX.prodLex_nat.wellFoundedLT

/-- `WellFoundedLT` on the subtype lexicographic product `X ×ₗ Y` for well-founded
`X` and `Y`. -/
theorem IsWF.wellFoundedLT_subtype_prodLex {X : Set α} {Y : Set β} (hX : X.IsWF) (hY : Y.IsWF) :
    WellFoundedLT (X ×ₗ Y) :=
  hX.prod_lex hY

/-- `WellFoundedLT` on the subtype lexicographic product `X ×ₗ ℕ` for well-founded `X`. -/
theorem IsWF.wellFoundedLT_subtype_prodLex_nat {X : Set α} (hX : X.IsWF) :
    WellFoundedLT (X ×ₗ ℕ) :=
  hX.prod_lex wellFounded_lt

end ProdLex

section Witnesses

/-- Positive witness: `Y = {1, √2} ⊆ (0, ∞)` is well-founded and generates a well-founded
additive submonoid closure in `ℝ`. -/
theorem isWF_addSubmonoid_closure_one_sqrt_two :
    (AddSubmonoid.closure ({(1 : ℝ), Real.sqrt 2} : Set ℝ) : Set ℝ).IsWF := by
  have hY : ({(1 : ℝ), Real.sqrt 2} : Set ℝ).IsWF :=
    (Set.toFinite ({(1 : ℝ), Real.sqrt 2} : Set ℝ)).isWF
  refine hY.addSubmonoid_closure fun y hy ↦ ?_
  rcases hy with rfl | rfl
  · positivity
  · exact Real.sqrt_pos.mpr (by positivity)

/-- Positive witness for `Set.natLinearCombinationSet`: `1 + √2` lies in the well-founded set of
natural-number linear combinations of `{1, √2}`. -/
theorem isWF_natLinearCombinationSet_one_sqrt_two :
    (natLinearCombinationSet ({(1 : ℝ), Real.sqrt 2} : Set ℝ)).IsWF ∧
      (1 : ℝ) + Real.sqrt 2 ∈ natLinearCombinationSet ({(1 : ℝ), Real.sqrt 2} : Set ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [natLinearCombinationSet_eq_addSubmonoid_closure]
    exact isWF_addSubmonoid_closure_one_sqrt_two
  · refine add_mem_natLinearCombinationSet ?_ ?_
    · exact subset_natLinearCombinationSet _ (by simp)
    · exact subset_natLinearCombinationSet _ (by simp)

/-- Sharpness witness (nonnegativity cannot be dropped): `{-1} ⊆ ℝ` is well-founded, yet its
additive submonoid closure is not well-founded. -/
theorem not_isWF_addSubmonoid_closure_neg_one :
    ({(-1 : ℝ)} : Set ℝ).IsWF ∧
      ¬ (AddSubmonoid.closure ({(-1 : ℝ)} : Set ℝ) : Set ℝ).IsWF := by
  refine ⟨Set.isWF_singleton, fun hwf ↦ ?_⟩
  rw [Set.isWF_iff_no_descending_seq] at hwf
  refine hwf (fun n : ℕ ↦ -(n : ℝ)) ?_ fun n ↦ ?_
  · intro m n hmn
    exact neg_lt_neg (Nat.cast_lt.mpr hmn)
  · have hmem : (-1 : ℝ) ∈ AddSubmonoid.closure ({(-1 : ℝ)} : Set ℝ) :=
      AddSubmonoid.subset_closure (by simp)
    have hnsmul : n • (-1 : ℝ) ∈ AddSubmonoid.closure ({(-1 : ℝ)} : Set ℝ) :=
      nsmul_mem hmem n
    simpa [nsmul_eq_mul] using hnsmul

/-- Sharpness witness (well-foundedness of generators cannot be dropped):
`Y = {((n : ℝ) + 1)⁻¹ | n : ℕ}` lies in `(0, ∞)` but is neither well-founded nor does it
generate a well-founded additive submonoid closure. -/
theorem not_isWF_addSubmonoid_closure_inv_nat_succ :
    (∀ y ∈ {x : ℝ | ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ = x}, 0 < y) ∧
      ¬ ({x : ℝ | ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ = x}).IsWF ∧
      ¬ (AddSubmonoid.closure
          {x : ℝ | ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ = x} : Set ℝ).IsWF := by
  let Y : Set ℝ := {x : ℝ | ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ = x}
  have hpos : ∀ y ∈ Y, 0 < y := by
    rintro y ⟨n, rfl⟩
    positivity
  have hnotwf : ¬ Y.IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    push Not
    refine ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, ?_, fun n ↦ ⟨n, rfl⟩⟩
    intro m n hmn
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := add_lt_add_left (Nat.cast_lt.mpr hmn) 1
    exact inv_strictAnti₀ hm hlt
  refine ⟨hpos, hnotwf, fun hclosure ↦ hnotwf (hclosure.mono AddSubmonoid.subset_closure)⟩

/-- Sharpness witness for lexicographic products: dropping well-foundedness of the first factor
breaks well-foundedness of `{p : ℝ ×ₗ ℕ | (ofLex p).1 ∈ X}`. -/
theorem not_isWF_prodLex_nat_neg_nat :
    ¬ ({p : ℝ ×ₗ ℕ | (ofLex p).1 ∈ Set.range (fun n : ℕ ↦ -(n : ℝ))}).IsWF := by
  intro hwf
  rw [Set.isWF_iff_no_descending_seq] at hwf
  refine hwf (fun n : ℕ ↦ toLex (-(n : ℝ), 0)) ?_ fun n ↦ ⟨n, rfl⟩
  intro m n hmn
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl (neg_lt_neg (Nat.cast_lt.mpr hmn)))

end Witnesses

end Set
