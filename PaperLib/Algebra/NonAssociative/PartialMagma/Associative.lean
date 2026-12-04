module

public import PaperLib.Algebra.NonAssociative.PartialMagma.Defs

/-!
# Associativity and Partial Associativity for Partial Magmas

This module develops strict (Catena) associativity and partial (weak) associativity for
`PaperLib.PartialMagma`, building on the partial equality (`PaperLib.PFun.PartialEq`), totality
(`PaperLib.PartialMagma.IsTotal`), totalization (`PaperLib.PartialMagma.ofTotal`), and isomorphism
(`PaperLib.PartialMagma.Equiv`) infrastructure from
`PaperLib.Algebra.NonAssociative.PartialMagma.Defs`.

Given a partial magma `M`, we form the left and right ternary product partial functions
`M.tripleLeft` and `M.tripleRight` from `M × M × M` to `M`, representing `x * (y * z)` and
`(x * y) * z`. Requiring partial equality (`PaperLib.PFun.PartialEq`) yields
`PaperLib.PartialMagma.IsPartiallyAssociative` (agreement wherever both parenthesizations are
defined), while requiring strict equality of partial functions yields
`PaperLib.PartialMagma.IsAssociative` (matching both definedness and values).

## Main definitions

- `PaperLib.PartialMagma.tripleLeft`, `PaperLib.PartialMagma.tripleRight`: left and right ternary
  product partial functions.
- `PaperLib.PartialMagma.IsPartiallyAssociative`, `PaperLib.PartialMagma.IsAssociative`: weak
  (overlap) and strong (Catena) associativity predicates.
- `PaperLib.PartialMagma.toSemigroup`: induced `Semigroup` structure on a total associative partial
  magma.

## Main results

- `PaperLib.PartialMagma.isAssociative_iff_isPartiallyAssociative_and_dom`,
  `PaperLib.PartialMagma.isAssociative_iff_isPartiallyAssociative_of_isTotal`: comparison between
  partial and strict associativity.
- `PaperLib.PartialMagma.isAssociative_ofTotal_iff`,
  `PaperLib.PartialMagma.isTotal_and_isAssociative_iff_exists_semigroup`: exact correspondence with
  `Semigroup` on total partial magmas.
- `PaperLib.PartialMagma.Equiv.isPartiallyAssociative_iff`,
  `PaperLib.PartialMagma.Equiv.isAssociative_iff`: isomorphism invariance.
- `PaperLib.PartialMagma.exists_not_isTotal_isAssociative`,
  `PaperLib.PartialMagma.not_isAssociative_of_isPartiallyAssociative`: finite separation witnesses.

## References

- E. S. Ljapin and A. E. Evseev, *The Theory of Partial Algebraic Operations*, Kluwer Academic
  Publishers, 1997, DOI: 10.1007/978-94-017-3483-7.
- P. Burmeister, *A Model Theoretic Oriented Approach to Partial Algebras*, Akademie-Verlag,
  Berlin, 1986, DOI: 10.1515/9783112720875.
-/

public section

universe u

namespace PaperLib

namespace PartialMagma

/-! ### 1. Left and right ternary product partial functions -/

section TernaryProducts

/-- The left-associated ternary product `M × M × M →. M`, sending `(x, y, z)` to `x * (y * z)`. -/
def tripleLeft (M : PartialMagma.{u}) : M × M × M →. M :=
  M.op.comp ((_root_.PFun.id M).prodMap M.op)

/-- Definitional unfolding of `PartialMagma.tripleLeft`. -/
theorem tripleLeft_def (M : PartialMagma.{u}) :
    M.tripleLeft = M.op.comp ((_root_.PFun.id M).prodMap M.op) := by
  rfl

/-- The right-associated ternary product `M × M × M →. M`, sending `(x, y, z)` to `(x * y) * z`. -/
def tripleRight (M : PartialMagma.{u}) : M × M × M →. M :=
  (M.op.comp (M.op.prodMap (_root_.PFun.id M))).comp
    (_root_.PFun.lift fun p : M × M × M ↦ ((p.1, p.2.1), p.2.2))

/-- Definitional unfolding of `PartialMagma.tripleRight`. -/
theorem tripleRight_def (M : PartialMagma.{u}) :
    M.tripleRight =
      (M.op.comp (M.op.prodMap (_root_.PFun.id M))).comp
        (_root_.PFun.lift fun p : M × M × M ↦ ((p.1, p.2.1), p.2.2)) := by
  rfl

/-- Pointwise membership characterization of `PartialMagma.tripleLeft`. -/
@[simp, grind =]
theorem mem_tripleLeft (M : PartialMagma.{u}) (x y z w : M) :
    w ∈ M.tripleLeft (x, y, z) ↔ ∃ u ∈ M.op (y, z), w ∈ M.op (x, u) := by
  rw [tripleLeft_def, PFun.mem_comp]
  constructor
  · rintro ⟨⟨x', u⟩, hpair, hw⟩
    rw [_root_.PFun.mem_prodMap, _root_.PFun.id_apply, Part.mem_some_iff] at hpair
    rcases hpair with ⟨rfl, hu⟩
    exact ⟨u, hu, hw⟩
  · rintro ⟨u, hu, hw⟩
    exact ⟨(x, u), _root_.PFun.mem_prodMap.mpr ⟨Part.mem_some x, hu⟩, hw⟩

/-- Pointwise membership characterization of `PartialMagma.tripleRight`. -/
@[simp, grind =]
theorem mem_tripleRight (M : PartialMagma.{u}) (x y z w : M) :
    w ∈ M.tripleRight (x, y, z) ↔ ∃ v ∈ M.op (x, y), w ∈ M.op (v, z) := by
  rw [tripleRight_def, PFun.mem_comp]
  constructor
  · rintro ⟨p, hp, hw⟩
    simp only [_root_.PFun.coe_val, Part.mem_some_iff] at hp
    subst hp
    rw [PFun.mem_comp] at hw
    obtain ⟨⟨v, z'⟩, hpair, hw'⟩ := hw
    rw [_root_.PFun.mem_prodMap, _root_.PFun.id_apply, Part.mem_some_iff] at hpair
    rcases hpair with ⟨hv, rfl⟩
    exact ⟨v, hv, hw'⟩
  · rintro ⟨v, hv, hw⟩
    refine ⟨((x, y), z), Part.mem_some _, ?_⟩
    rw [PFun.mem_comp]
    exact ⟨(v, z), _root_.PFun.mem_prodMap.mpr ⟨hv, Part.mem_some z⟩, hw⟩

/-- Evaluation of `PartialMagma.tripleLeft` via `Part.bind`. -/
theorem tripleLeft_apply (M : PartialMagma.{u}) (x y z : M) :
    M.tripleLeft (x, y, z) = (M.op (y, z)).bind fun u ↦ M.op (x, u) := by
  ext w
  rw [mem_tripleLeft, Part.mem_bind_iff]

/-- Evaluation of `PartialMagma.tripleRight` via `Part.bind`. -/
theorem tripleRight_apply (M : PartialMagma.{u}) (x y z : M) :
    M.tripleRight (x, y, z) = (M.op (x, y)).bind fun v ↦ M.op (v, z) := by
  ext w
  rw [mem_tripleRight, Part.mem_bind_iff]

/-- On `PartialMagma.ofTotal X`, `tripleLeft` evaluates to `Part.some (x * (y * z))`. -/
theorem tripleLeft_ofTotal (X : Type u) [Mul X] (x y z : X) :
    (ofTotal X).tripleLeft (x, y, z) = Part.some (x * (y * z)) := by
  rw [tripleLeft_apply, op_ofTotal, Part.bind_some, op_ofTotal]

/-- On `PartialMagma.ofTotal X`, `tripleRight` evaluates to `Part.some ((x * y) * z)`. -/
theorem tripleRight_ofTotal (X : Type u) [Mul X] (x y z : X) :
    (ofTotal X).tripleRight (x, y, z) = Part.some (x * y * z) := by
  rw [tripleRight_apply, op_ofTotal, Part.bind_some, op_ofTotal]

end TernaryProducts

/-! ### 2. Partial associativity and associativity predicates -/

section Predicates

/-- A partial magma `M` is *partially associative* (or *weakly associative*) if the ternary
products `M.tripleLeft` and `M.tripleRight` agree wherever both are defined. -/
def IsPartiallyAssociative (M : PartialMagma.{u}) : Prop :=
  PFun.PartialEq M.tripleLeft M.tripleRight

/-- Definitional unfolding of `PartialMagma.IsPartiallyAssociative`. -/
theorem isPartiallyAssociative_def (M : PartialMagma.{u}) :
    M.IsPartiallyAssociative ↔ PFun.PartialEq M.tripleLeft M.tripleRight := by
  rfl

/-- Elementwise characterization of `PartialMagma.IsPartiallyAssociative`. -/
@[grind =]
theorem isPartiallyAssociative_iff (M : PartialMagma.{u}) :
    M.IsPartiallyAssociative ↔
      ∀ x y z : M, ∀ u ∈ M.op (y, z), ∀ w₁ ∈ M.op (x, u),
        ∀ v ∈ M.op (x, y), ∀ w₂ ∈ M.op (v, z), w₁ = w₂ := by
  rw [isPartiallyAssociative_def, PFun.partialEq_iff]
  constructor
  · intro h x y z u hu w₁ hw₁ v hv w₂ hw₂
    exact h (x, y, z) w₁ ((mem_tripleLeft M x y z w₁).mpr ⟨u, hu, hw₁⟩)
      w₂ ((mem_tripleRight M x y z w₂).mpr ⟨v, hv, hw₂⟩)
  · rintro h ⟨x, y, z⟩ w₁ hw₁ w₂ hw₂
    rw [mem_tripleLeft] at hw₁
    rw [mem_tripleRight] at hw₂
    obtain ⟨u, hu, hw₁'⟩ := hw₁
    obtain ⟨v, hv, hw₂'⟩ := hw₂
    exact h x y z u hu w₁ hw₁' v hv w₂ hw₂'

/-- A partial magma `M` is *associative* (in the strong/Catena sense) if `M.tripleLeft` and
`M.tripleRight` are equal as partial functions. -/
def IsAssociative (M : PartialMagma.{u}) : Prop :=
  M.tripleLeft = M.tripleRight

/-- Definitional unfolding of `PartialMagma.IsAssociative`. -/
theorem isAssociative_def (M : PartialMagma.{u}) :
    M.IsAssociative ↔ M.tripleLeft = M.tripleRight := by
  rfl

/-- Elementwise membership characterization of `PartialMagma.IsAssociative`. -/
@[grind =]
theorem isAssociative_iff (M : PartialMagma.{u}) :
    M.IsAssociative ↔
      ∀ x y z w : M,
        (∃ u ∈ M.op (y, z), w ∈ M.op (x, u)) ↔ ∃ v ∈ M.op (x, y), w ∈ M.op (v, z) := by
  rw [isAssociative_def, _root_.PFun.ext_iff]
  constructor
  · intro h x y z w
    have hxyz := h (x, y, z) w
    rwa [mem_tripleLeft, mem_tripleRight] at hxyz
  · intro h ⟨x, y, z⟩ w
    rw [mem_tripleLeft, mem_tripleRight]
    exact h x y z w

/-- Characterization of `PartialMagma.IsAssociative` as pointwise `Part.bind` equality. -/
theorem isAssociative_iff_bind (M : PartialMagma.{u}) :
    M.IsAssociative ↔
      ∀ x y z : M,
        (M.op (y, z)).bind (fun u ↦ M.op (x, u)) = (M.op (x, y)).bind fun v ↦ M.op (v, z) := by
  rw [isAssociative_iff]
  constructor
  · intro h x y z
    ext w
    rw [Part.mem_bind_iff, Part.mem_bind_iff]
    exact h x y z w
  · intro h x y z w
    rw [← Part.mem_bind_iff, ← Part.mem_bind_iff, h x y z]

/-- Associativity is equivalent to partial associativity together with equality of the left and
right ternary product domains at every triple. -/
theorem isAssociative_iff_isPartiallyAssociative_and_dom (M : PartialMagma.{u}) :
    M.IsAssociative ↔
      M.IsPartiallyAssociative ∧
        ∀ x y z : M, (M.tripleLeft (x, y, z)).Dom ↔ (M.tripleRight (x, y, z)).Dom := by
  rw [isAssociative_def, isPartiallyAssociative_def, PFun.eq_iff_partialEq_and_dom]
  exact ⟨fun ⟨hp, hd⟩ ↦ ⟨hp, fun x y z ↦ hd (x, y, z)⟩,
    fun ⟨hp, hd⟩ ↦ ⟨hp, fun ⟨x, y, z⟩ ↦ hd x y z⟩⟩

end Predicates

/-! ### 3. Structural implications and `Semigroup` correspondence -/

section Structural

/-- Every associative partial magma is partially associative. -/
theorem IsAssociative.isPartiallyAssociative {M : PartialMagma.{u}} (h : M.IsAssociative) :
    M.IsPartiallyAssociative :=
  PFun.PartialEq.of_eq ((isAssociative_def M).mp h)

/-- On a total partial magma, associativity and partial associativity coincide. -/
theorem isAssociative_iff_isPartiallyAssociative_of_isTotal {M : PartialMagma.{u}}
    (hTot : M.IsTotal) : M.IsAssociative ↔ M.IsPartiallyAssociative := by
  constructor
  · exact IsAssociative.isPartiallyAssociative
  · intro hp
    rw [isAssociative_iff_isPartiallyAssociative_and_dom]
    refine ⟨hp, fun x y z ↦ ?_⟩
    obtain ⟨u, hu⟩ := hTot.exists_mem y z
    obtain ⟨w₁, hw₁⟩ := hTot.exists_mem x u
    obtain ⟨v, hv⟩ := hTot.exists_mem x y
    obtain ⟨w₂, hw₂⟩ := hTot.exists_mem v z
    have hL : (M.tripleLeft (x, y, z)).Dom :=
      Part.dom_iff_mem.mpr ⟨w₁, (mem_tripleLeft M x y z w₁).mpr ⟨u, hu, hw₁⟩⟩
    have hR : (M.tripleRight (x, y, z)).Dom :=
      Part.dom_iff_mem.mpr ⟨w₂, (mem_tripleRight M x y z w₂).mpr ⟨v, hv, hw₂⟩⟩
    exact iff_of_true hL hR

/-- `PartialMagma.ofTotal X` is partially associative if and only if `*` on `X` satisfies
`∀ x y z : X, x * (y * z) = (x * y) * z`. -/
theorem isPartiallyAssociative_ofTotal_iff (X : Type u) [Mul X] :
    (ofTotal X).IsPartiallyAssociative ↔ ∀ x y z : X, x * (y * z) = x * y * z := by
  rw [isPartiallyAssociative_iff]
  constructor
  · intro h x y z
    exact h x y z (y * z) ((mem_op_ofTotal X y z _).mpr rfl) (x * (y * z))
      ((mem_op_ofTotal X x (y * z) _).mpr rfl) (x * y)
      ((mem_op_ofTotal X x y _).mpr rfl) (x * y * z)
      ((mem_op_ofTotal X (x * y) z _).mpr rfl)
  · intro h x y z u hu w₁ hw₁ v hv w₂ hw₂
    rw [mem_op_ofTotal] at hu hw₁ hv hw₂
    subst hu hw₁ hv hw₂
    exact h x y z

/-- `PartialMagma.ofTotal X` is associative if and only if `*` on `X` satisfies
`∀ x y z : X, x * (y * z) = (x * y) * z`. -/
theorem isAssociative_ofTotal_iff (X : Type u) [Mul X] :
    (ofTotal X).IsAssociative ↔ ∀ x y z : X, x * (y * z) = x * y * z := by
  rw [isAssociative_iff_isPartiallyAssociative_of_isTotal (isTotal_ofTotal X),
    isPartiallyAssociative_ofTotal_iff]

/-- Every `Semigroup` induces an associative partial magma via `PartialMagma.ofTotal`. -/
theorem isAssociative_ofTotal (X : Type u) [Semigroup X] : (ofTotal X).IsAssociative :=
  (isAssociative_ofTotal_iff X).mpr fun x y z ↦ (mul_assoc x y z).symm

/-- Every `Semigroup` induces a partially associative partial magma via `PartialMagma.ofTotal`. -/
theorem isPartiallyAssociative_ofTotal (X : Type u) [Semigroup X] :
    (ofTotal X).IsPartiallyAssociative :=
  (isAssociative_ofTotal X).isPartiallyAssociative

/-- A total associative partial magma `M` induces a canonical `Semigroup M` structure extending
`PartialMagma.toMul`. -/
@[expose, instance_reducible]
def toSemigroup {M : PartialMagma.{u}} (hTot : M.IsTotal) (hAssoc : M.IsAssociative) :
    Semigroup M :=
  { toMul hTot with
    mul_assoc := fun x y z ↦ by
      have hp := (isPartiallyAssociative_iff M).mp hAssoc.isPartiallyAssociative
      exact (hp x y z _ (mem_op_toMul hTot y z) _ (mem_op_toMul hTot x _)
        _ (mem_op_toMul hTot x y) _ (mem_op_toMul hTot _ z)).symm }

/-- Evaluation of the multiplication in `PartialMagma.toSemigroup`. -/
@[simp, grind =]
theorem toSemigroup_mul {M : PartialMagma.{u}} (hTot : M.IsTotal) (hAssoc : M.IsAssociative)
    (x y : M) :
    (toSemigroup hTot hAssoc).mul x y = (M.op (x, y)).get (hTot.dom x y) :=
  rfl

/-- Re-bundling a total associative partial magma with `toSemigroup` recovers `M`. -/
theorem ofTotal_toSemigroup {M : PartialMagma.{u}} (hTot : M.IsTotal) (hAssoc : M.IsAssociative) :
    @PartialMagma.ofTotal M (toSemigroup hTot hAssoc).toMul = M :=
  ofTotal_toMul hTot

/-- A partial magma `M` is total and associative if and only if its operation comes from a
`Semigroup` structure on `M`. -/
theorem isTotal_and_isAssociative_iff_exists_semigroup (M : PartialMagma.{u}) :
    (M.IsTotal ∧ M.IsAssociative) ↔
      ∃ inst : Semigroup M, @PartialMagma.ofTotal M inst.toMul = M := by
  constructor
  · rintro ⟨hTot, hAssoc⟩
    exact ⟨toSemigroup hTot hAssoc, ofTotal_toSemigroup hTot hAssoc⟩
  · rintro ⟨inst, hEq⟩
    have hTot : M.IsTotal := by
      rw [← hEq]
      exact @isTotal_ofTotal M inst.toMul
    have hAssoc : M.IsAssociative := by
      rw [← hEq]
      exact @isAssociative_ofTotal M inst
    exact ⟨hTot, hAssoc⟩

end Structural

/-! ### 4. Isomorphism invariance -/

namespace Equiv

section Invariance

variable {M N : PartialMagma.{u}}

private lemma mem_tripleLeft_equiv (e : Equiv M N) (x y z w : M) :
    e w ∈ N.tripleLeft (e x, e y, e z) ↔ w ∈ M.tripleLeft (x, y, z) := by
  rw [mem_tripleLeft, mem_tripleLeft]
  constructor
  · rintro ⟨u', hu', hw⟩
    rw [← e.apply_symm_apply u'] at hu' hw
    rw [e.mem_op_iff] at hu' hw
    exact ⟨e.symm u', hu', hw⟩
  · rintro ⟨u, hu, hw⟩
    exact ⟨e u, (e.mem_op_iff y z u).mpr hu, (e.mem_op_iff x u w).mpr hw⟩

private lemma mem_tripleRight_equiv (e : Equiv M N) (x y z w : M) :
    e w ∈ N.tripleRight (e x, e y, e z) ↔ w ∈ M.tripleRight (x, y, z) := by
  rw [mem_tripleRight, mem_tripleRight]
  constructor
  · rintro ⟨v', hv', hw⟩
    rw [← e.apply_symm_apply v'] at hv' hw
    rw [e.mem_op_iff] at hv' hw
    exact ⟨e.symm v', hv', hw⟩
  · rintro ⟨v, hv, hw⟩
    exact ⟨e v, (e.mem_op_iff x y v).mpr hv, (e.mem_op_iff v z w).mpr hw⟩

/-- Partial associativity is invariant under partial magma isomorphisms
`e : PartialMagma.Equiv M N`. -/
theorem isPartiallyAssociative_iff (e : Equiv M N) :
    N.IsPartiallyAssociative ↔ M.IsPartiallyAssociative := by
  rw [isPartiallyAssociative_def, PFun.partialEq_iff,
    isPartiallyAssociative_def, PFun.partialEq_iff]
  constructor
  · rintro hN ⟨x, y, z⟩ w₁ hw₁ w₂ hw₂
    have he₁ := (e.mem_tripleLeft_equiv x y z w₁).mpr hw₁
    have he₂ := (e.mem_tripleRight_equiv x y z w₂).mpr hw₂
    exact e.toEquiv.injective (hN (e x, e y, e z) (e w₁) he₁ (e w₂) he₂)
  · rintro hM ⟨a, b, c⟩ w₁ hw₁ w₂ hw₂
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← e.apply_symm_apply c] at hw₁ hw₂
    rw [← e.apply_symm_apply w₁] at hw₁
    rw [← e.apply_symm_apply w₂] at hw₂
    have hm₁ := (e.mem_tripleLeft_equiv (e.symm a) (e.symm b) (e.symm c) (e.symm w₁)).mp hw₁
    have hm₂ := (e.mem_tripleRight_equiv (e.symm a) (e.symm b) (e.symm c) (e.symm w₂)).mp hw₂
    have heq := hM (e.symm a, e.symm b, e.symm c) (e.symm w₁) hm₁ (e.symm w₂) hm₂
    rw [← e.apply_symm_apply w₁, ← e.apply_symm_apply w₂, heq]

/-- Associativity is invariant under partial magma isomorphisms `e : PartialMagma.Equiv M N`. -/
theorem isAssociative_iff (e : Equiv M N) :
    N.IsAssociative ↔ M.IsAssociative := by
  rw [isAssociative_def, _root_.PFun.ext_iff, isAssociative_def, _root_.PFun.ext_iff]
  constructor
  · intro hN ⟨x, y, z⟩ w
    have he := hN (e x, e y, e z) (e w)
    rwa [e.mem_tripleLeft_equiv, e.mem_tripleRight_equiv] at he
  · intro hM ⟨a, b, c⟩ w
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← e.apply_symm_apply c,
      ← e.apply_symm_apply w, e.mem_tripleLeft_equiv, e.mem_tripleRight_equiv]
    exact hM (e.symm a, e.symm b, e.symm c) (e.symm w)

end Invariance

end Equiv

/-! ### 5. Separation and sharpness witnesses -/

section Counterexamples

/-- Associativity of a partial magma does not imply totality. -/
theorem exists_not_isTotal_isAssociative :
    ∃ M : PartialMagma.{0}, ¬ M.IsTotal ∧ M.IsAssociative := by
  let M : PartialMagma.{0} :=
    PartialMagma.of Bool (fun p ↦ if p.1 then Part.none else Part.some p.2)
  refine ⟨M, ?_, ?_⟩
  · rw [isTotal_iff]
    intro h
    have hdom := h true false
    dsimp only [M] at hdom
    exact Part.not_none_dom hdom
  · rw [isAssociative_iff]
    intro x y z w
    cases x
    · simp only [M, Bool.false_eq_true, ↓reduceIte, Part.mem_some_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨y, rfl, hu⟩
      · rintro ⟨v, rfl, hv⟩
        exact ⟨w, hv, rfl⟩
    · simp only [M, ↓reduceIte, Part.notMem_none, exists_false, and_false]
      constructor
      · intro hfalse
        exact hfalse.elim
      · rintro ⟨v, hfalse, _⟩
        exact hfalse.elim

/-- A partially associative partial magma need not be associative. -/
theorem not_isAssociative_of_isPartiallyAssociative :
    ∃ M : PartialMagma.{0}, M.IsPartiallyAssociative ∧ ¬ M.IsAssociative := by
  let M : PartialMagma.{0} :=
    PartialMagma.of Bool (fun p ↦ if p.1 = true ∧ p.2 = false then Part.none else Part.some true)
  refine ⟨M, ?_, ?_⟩
  · rw [isPartiallyAssociative_iff]
    intro x y z u _ w₁ hw₁ v _ w₂ hw₂
    have hw₁' : w₁ = true := by
      dsimp only [M] at hw₁
      split_ifs at hw₁
      · exact (Part.notMem_none w₁ hw₁).elim
      · exact Part.mem_some_iff.mp hw₁
    have hw₂' : w₂ = true := by
      dsimp only [M] at hw₂
      split_ifs at hw₂
      · exact (Part.notMem_none w₂ hw₂).elim
      · exact Part.mem_some_iff.mp hw₂
    exact hw₁'.trans hw₂'.symm
  · rw [isAssociative_iff]
    intro h
    have hL : ∃ u ∈ M.op (false, false), true ∈ M.op (false, u) := by
      refine ⟨true, ?_, ?_⟩ <;> simp [M]
    obtain ⟨v, hv, hvt⟩ := (h false false false true).mp hL
    have hv' : v = true := by simpa [M] using hv
    subst hv'
    simp [M] at hvt

end Counterexamples

end PartialMagma

end PaperLib
