module

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.Hypercube.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Multiary Groupoids, Unital Operations, Quasigroups, Isotopisms, and Conjugates

Foundational theory of `m`-ary operations (`(Fin m → X) → X`) on arbitrary carriers `X`: constant
operations, identity coordinate sets and two-sided identity sets (`identityCoordSet`,
`identitySet`, `identitySet_finZero`, `mem_identitySet_finOne_iff`), unital `m`-ary operations
(`HasIdentity`, with legacy alias `IsMonoid`; no associativity axiom is imposed), inverse sets,
at-most-one-inverse and unique-inverse unital operations (`invSet`, `IsInvertible`,
`HasAtMostOneInverse`, `HasUniqueInverses`, `HasUniqueInverses.invFun`,
`HasUniqueInverses.exists_mem_identitySet_invFun`), multiary quasigroups bridged directly to
`LatinSquare.IsLatinHypercube` and `LatinSquare.LatinHypercube` with coordinatewise
equation-solving permutations (`IsQuasigroup`, `quasigroupEquivLatinHypercube`,
`IsQuasigroup.lineEquiv`, `IsQuasigroup.solve`), binary and ternary bridges to `Quasigroup` and
`LatinSquare`, homomorphisms, isomorphisms, and isotopisms (`IsHom`, `Hom`, `Iso`, `IsIsomorphic`,
`Isotopism`, `IsIsotopic`, `isotopismEquivFinTwo`), parastrophic conjugates (`IsConjugateBy`,
`IsConjugate`, `restrictLastPerm`, `conjFixedLast`, `quasigroupConj`, `quasigroupConj_swap_last`,
`quasigroupConj_finTwo_eq_parastrophy`), and separating ternary witnesses on `ZMod 3`.

## Main declarations

- `PaperLib.MultiaryOp.constOp`, `PaperLib.MultiaryOp.constOp_injective`,
  `PaperLib.MultiaryOp.identityCoordSet`, `PaperLib.MultiaryOp.identitySet`,
  `PaperLib.MultiaryOp.identitySet_finZero`, `PaperLib.MultiaryOp.mem_identitySet_finOne_iff`,
  `PaperLib.MultiaryOp.HasIdentity`, `PaperLib.MultiaryOp.HasIdentity.nonempty_carrier`,
  `PaperLib.MultiaryOp.IsMonoid`, `PaperLib.MultiaryOp.IsMonoid.nonempty_carrier`:
  constant `m`-ary operations, identity elements, and unital `m`-ary operations (without
  associativity; `IsMonoid` is retained as a legacy alias for `HasIdentity`).
- `PaperLib.MultiaryOp.invSet`, `PaperLib.MultiaryOp.IsInvertible`,
  `PaperLib.MultiaryOp.HasAtMostOneInverse`, `PaperLib.MultiaryOp.HasUniqueInverses`,
  `PaperLib.MultiaryOp.identitySet_subset_invSet`,
  `PaperLib.MultiaryOp.HasAtMostOneInverse.subsingleton_identitySet`,
  `PaperLib.MultiaryOp.subsingleton_identitySet_of_subsingleton_invSet`,
  `PaperLib.MultiaryOp.HasAtMostOneInverse.existsUnique_mem_identitySet`,
  `PaperLib.MultiaryOp.HasUniqueInverses.subsingleton_identitySet`,
  `PaperLib.MultiaryOp.HasUniqueInverses.existsUnique_mem_identitySet`,
  `PaperLib.MultiaryOp.HasUniqueInverses.ncard_identitySet_eq_one`,
  `PaperLib.MultiaryOp.HasUniqueInverses.invFun`,
  `PaperLib.MultiaryOp.HasUniqueInverses.exists_mem_identitySet_invFun`,
  `PaperLib.MultiaryOp.HasUniqueInverses.invFun_spec`:
  inverses, uniqueness of the identity under unique inverses, and the inversion map.
- `PaperLib.MultiaryOp.IsQuasigroup`, `PaperLib.MultiaryOp.isQuasigroup_iff_isLatinHypercube`,
  `PaperLib.MultiaryOp.quasigroupEquivLatinHypercube`,
  `PaperLib.MultiaryOp.isQuasigroup_iff_existsUnique`,
  `PaperLib.MultiaryOp.isQuasigroup_succ_iff_insertNth`,
  `PaperLib.MultiaryOp.IsQuasigroup.lineEquiv`, `PaperLib.MultiaryOp.IsQuasigroup.solve`,
  `PaperLib.MultiaryOp.finTwoOp`, `PaperLib.MultiaryOp.ofBinary`,
  `PaperLib.MultiaryOp.isQuasigroup_iff_isLatinSquare`,
  `PaperLib.MultiaryOp.isQuasigroup_ofBinary_iff`,
  `PaperLib.MultiaryOp.quasigroupEquivLatinSquare`, `PaperLib.MultiaryOp.isQuasigroup_ofBinary_mul`,
  `PaperLib.MultiaryOp.isQuasigroup_finThree_iff`: multiary quasigroups, Latin hypercube bridge,
  and binary/ternary correspondences.
- `PaperLib.MultiaryOp.IsHom`, `PaperLib.MultiaryOp.Hom`, `PaperLib.MultiaryOp.Iso`,
  `PaperLib.MultiaryOp.IsIsomorphic`, `PaperLib.MultiaryOp.Isotopism`,
  `PaperLib.MultiaryOp.IsIsotopic`, `PaperLib.MultiaryOp.Isotopism.isQuasigroup_iff`,
  `PaperLib.MultiaryOp.isotopismEquivFinTwo`: homomorphisms, isomorphisms, and isotopisms.
- `PaperLib.MultiaryOp.IsConjugateBy`, `PaperLib.MultiaryOp.IsConjugate`,
  `PaperLib.MultiaryOp.restrictLastPerm`, `PaperLib.MultiaryOp.conjFixedLast`,
  `PaperLib.MultiaryOp.quasigroupConj`, `PaperLib.MultiaryOp.quasigroupConj_swap_last`,
  `PaperLib.MultiaryOp.quasigroupConj_finTwo_eq_parastrophy`:
  parastrophic conjugates and `LatinSquare` parastrophy compatibility.
- `PaperLib.MultiaryOp.isQuasigroup_zmodThreeTwist`,
  `PaperLib.MultiaryOp.identitySet_zmodThreeTwist_eq_empty`,
  `PaperLib.MultiaryOp.isIsotopic_zmodThreeTwist_zmodThreeAdd`,
  `PaperLib.MultiaryOp.not_isIsomorphic_zmodThreeTwist_zmodThreeAdd`,
  `PaperLib.MultiaryOp.isQuasigroup_zmodThreeAdd`, `PaperLib.MultiaryOp.isMonoid_zmodThreeAdd`,
  `PaperLib.MultiaryOp.hasUniqueInverses_zmodThreeAdd`, `PaperLib.MultiaryOp.zmodThreeTwoIdOp`,
  `PaperLib.MultiaryOp.identitySet_zmodThreeTwoIdOp`,
  `PaperLib.MultiaryOp.identitySet_zmodThreeCubic`,
  `PaperLib.MultiaryOp.not_exists_isConjugateBy_zmodThreeCubic`,
  `PaperLib.MultiaryOp.not_isQuasigroup_zmodThreeProj`,
  `PaperLib.MultiaryOp.not_isMonoid_zmodThreeProj`:
  separating ternary witnesses on `ZMod 3`.
-/

public section

namespace PaperLib

namespace MultiaryOp

/-! ### Constant operations, identity sets, and multiary monoids -/

section ConstOp

/-- The constant `n`-ary operation on `X` taking every `n`-tuple to `c`. -/
@[expose] def constOp {X : Type*} (n : ℕ) (c : X) : (Fin n → X) → X := fun _ ↦ c

@[simp, grind =] theorem constOp_apply {X : Type*} (n : ℕ) (c : X) (a : Fin n → X) :
    constOp n c a = c := rfl

/-- `constOp n` is injective for every type `X` and every arity `n : ℕ`. -/
theorem constOp_injective {X : Type*} (n : ℕ) : Function.Injective (constOp (X := X) n) :=
  fun c₁ _ h ↦ congrFun h (fun _ ↦ c₁)

@[simp] theorem constOp_inj {X : Type*} {n : ℕ} {c₁ c₂ : X} :
    constOp n c₁ = constOp n c₂ ↔ c₁ = c₂ := (constOp_injective n).eq_iff

end ConstOp

section Monoids
variable {m : ℕ} {X : Type*}

/-- The set of `i`-th coordinate identity elements of an `m`-ary operation `f`. -/
@[expose] def identityCoordSet (f : (Fin m → X) → X) (i : Fin m) : Set X :=
  {e | ∀ a : X, f (Function.update (fun _ ↦ e) i a) = a}

@[grind =] theorem mem_identityCoordSet_iff {f : (Fin m → X) → X} {i : Fin m} {e : X} :
    e ∈ identityCoordSet f i ↔ ∀ a : X, f (Function.update (fun _ ↦ e) i a) = a := Iff.rfl

/-- The set of two-sided (all-coordinate) identity elements of an `m`-ary operation `f`. -/
@[expose] def identitySet (f : (Fin m → X) → X) : Set X := ⋂ i : Fin m, identityCoordSet f i

/-- `e ∈ identitySet f` iff `e ∈ identityCoordSet f i` for every coordinate `i : Fin m`. -/
theorem mem_identitySet_iff_forall_mem_identityCoordSet {f : (Fin m → X) → X} {e : X} :
    e ∈ identitySet f ↔ ∀ i : Fin m, e ∈ identityCoordSet f i := Set.mem_iInter

@[grind =] theorem mem_identitySet_iff {f : (Fin m → X) → X} {e : X} :
    e ∈ identitySet f ↔ ∀ (i : Fin m) (a : X), f (Function.update (fun _ ↦ e) i a) = a :=
  Set.mem_iInter

/-- An `m`-ary operation `f` is a multiary monoid when `identitySet f` is nonempty. -/
@[expose] def IsMonoid (f : (Fin m → X) → X) : Prop := (identitySet f).Nonempty

@[grind =] theorem isMonoid_iff {f : (Fin m → X) → X} :
    IsMonoid f ↔ (identitySet f).Nonempty := Iff.rfl

/-- Any carrier supporting a multiary monoid operation is nonempty. -/
theorem IsMonoid.nonempty_carrier {f : (Fin m → X) → X} (hf : IsMonoid f) : Nonempty X :=
  let ⟨e, _⟩ := hf; ⟨e⟩

end Monoids

/-! ### Inverses and unique-inverse multiary monoids -/
section Inverses
variable {m : ℕ} {X : Type*}

/-- The set of inverses of `a : X` with respect to an `m`-ary operation `f`. -/
@[expose] def invSet (f : (Fin m → X) → X) (a : X) : Set X :=
  {b | ∃ e ∈ identitySet f, ∀ i : Fin m, f (Function.update (fun _ ↦ a) i b) = e}

@[grind =] theorem mem_invSet_iff {f : (Fin m → X) → X} {a b : X} :
    b ∈ invSet f a ↔
      ∃ e ∈ identitySet f, ∀ i : Fin m, f (Function.update (fun _ ↦ a) i b) = e := Iff.rfl

/-- An element `a : X` is invertible for `f` if `invSet f a` is nonempty. -/
@[expose] def IsInvertible (f : (Fin m → X) → X) (a : X) : Prop := (invSet f a).Nonempty

@[grind =] theorem isInvertible_iff {f : (Fin m → X) → X} {a : X} :
    IsInvertible f a ↔ (invSet f a).Nonempty := Iff.rfl

/-- An `m`-ary operation `f` has at most one inverse per element if `invSet f a` is a
subsingleton for every `a : X`. -/
@[expose] def HasAtMostOneInverse (f : (Fin m → X) → X) : Prop :=
  ∀ a : X, (invSet f a).Subsingleton

@[grind =] theorem hasAtMostOneInverse_iff {f : (Fin m → X) → X} :
    HasAtMostOneInverse f ↔ ∀ a : X, (invSet f a).Subsingleton := Iff.rfl

/-- An `m`-ary operation `f` has unique inverses if it is a multiary monoid and every `a : X`
possesses a unique inverse in `invSet f a`. -/
@[expose] def HasUniqueInverses (f : (Fin m → X) → X) : Prop :=
  IsMonoid f ∧ ∀ a : X, ∃! b : X, b ∈ invSet f a

@[grind =] theorem hasUniqueInverses_iff {f : (Fin m → X) → X} :
    HasUniqueInverses f ↔ IsMonoid f ∧ ∀ a : X, ∃! b : X, b ∈ invSet f a := Iff.rfl

/-- Any operation with unique inverses has at most one inverse per element. -/
theorem HasUniqueInverses.hasAtMostOneInverse {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) : HasAtMostOneInverse f :=
  fun a _ hb₁ _ hb₂ ↦ (hf.2 a).unique hb₁ hb₂

/-- Every two-sided identity of `f` belongs to `invSet f e` for any `e ∈ identitySet f`. -/
theorem identitySet_subset_invSet {f : (Fin m → X) → X} {e : X} (he : e ∈ identitySet f) :
    identitySet f ⊆ invSet f e :=
  fun e' he' ↦ ⟨e', he', fun i ↦ mem_identitySet_iff.mp he i e'⟩

/-- If every element has at most one inverse for `f`, then `identitySet f` has at most one
element. -/
theorem subsingleton_identitySet_of_subsingleton_invSet {f : (Fin m → X) → X}
    (h : ∀ a : X, (invSet f a).Subsingleton) : (identitySet f).Subsingleton :=
  fun e₁ he₁ _ he₂ ↦ h e₁ (identitySet_subset_invSet he₁ he₁) (identitySet_subset_invSet he₁ he₂)

/-- In a multiary operation with at most one inverse per element, `identitySet f` is a
subsingleton. -/
theorem HasAtMostOneInverse.subsingleton_identitySet {f : (Fin m → X) → X}
    (hf : HasAtMostOneInverse f) : (identitySet f).Subsingleton :=
  subsingleton_identitySet_of_subsingleton_invSet hf

/-- Every multiary monoid with at most one inverse per element has a unique identity element. -/
theorem HasAtMostOneInverse.existsUnique_mem_identitySet {f : (Fin m → X) → X}
    (hm : IsMonoid f) (hf : HasAtMostOneInverse f) : ∃! e : X, e ∈ identitySet f :=
  let ⟨e, he⟩ := hm; ⟨e, he, fun _ he' ↦ hf.subsingleton_identitySet he' he⟩

/-- In a multiary operation with unique inverses, `identitySet f` has at most one element. -/
theorem HasUniqueInverses.subsingleton_identitySet {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) : (identitySet f).Subsingleton :=
  hf.hasAtMostOneInverse.subsingleton_identitySet

/-- A multiary operation with unique inverses possesses a unique identity element. -/
theorem HasUniqueInverses.existsUnique_mem_identitySet {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) : ∃! e : X, e ∈ identitySet f :=
  hf.hasAtMostOneInverse.existsUnique_mem_identitySet hf.1

/-- In a multiary operation with unique inverses, `(identitySet f).ncard = 1`. -/
theorem HasUniqueInverses.ncard_identitySet_eq_one {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) : (identitySet f).ncard = 1 := by
  obtain ⟨e, he, huniq⟩ := hf.existsUnique_mem_identitySet
  exact Set.ncard_eq_one.mpr ⟨e, Set.eq_singleton_iff_unique_mem.mpr ⟨he, huniq⟩⟩

/-- The canonical inversion map `a ↦ a⁻¹` for an operation satisfying `HasUniqueInverses`. -/
noncomputable def HasUniqueInverses.invFun {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) (a : X) : X := (hf.2 a).choose

/-- `hf.invFun a` belongs to `invSet f a`. -/
theorem HasUniqueInverses.invFun_mem_invSet {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) (a : X) : hf.invFun a ∈ invSet f a := (hf.2 a).choose_spec.1

/-- An element `b` equals `hf.invFun a` if and only if `b ∈ invSet f a`. -/
theorem HasUniqueInverses.eq_invFun_iff {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) {a b : X} : b = hf.invFun a ↔ b ∈ invSet f a :=
  ⟨fun h ↦ h ▸ hf.invFun_mem_invSet a, fun hb ↦ (hf.2 a).unique hb (hf.invFun_mem_invSet a)⟩

/-- Specification of `HasUniqueInverses.invFun`. -/
theorem HasUniqueInverses.invFun_spec {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) (a : X) :
    ∃ e : X, (∀ (i : Fin m) (x : X), f (Function.update (fun _ ↦ e) i x) = x) ∧
      ∀ i : Fin m, f (Function.update (fun _ ↦ a) i (hf.invFun a)) = e :=
  let ⟨e, he, hspec⟩ := hf.invFun_mem_invSet a; ⟨e, mem_identitySet_iff.mp he, hspec⟩

/-- Evaluating `f` on `fun _ ↦ a` updated at `i` by `hf.invFun a` equals any `e ∈ identitySet f`. -/
theorem HasUniqueInverses.apply_update_invFun {f : (Fin m → X) → X}
    (hf : HasUniqueInverses f) {e : X} (he : e ∈ identitySet f) (a : X) (i : Fin m) :
    f (Function.update (fun _ ↦ a) i (hf.invFun a)) = e := by
  obtain ⟨e', he', hspec⟩ := hf.invFun_spec a
  exact (hspec i).trans (hf.subsingleton_identitySet (mem_identitySet_iff.mpr he') he)

end Inverses

/-! ### Multiary quasigroups and binary/ternary bridges -/
section Quasigroups
variable {m : ℕ} {X : Type*}

/-- An `m`-ary operation `f : (Fin m → X) → X` is a multiary quasigroup if fixing any `m - 1`
arguments yields a bijection `x ↦ f (Function.update a i x)` in the remaining coordinate `i`,
equivalently `LatinSquare.IsLatinHypercube f`. -/
@[expose] def IsQuasigroup (f : (Fin m → X) → X) : Prop :=
  LatinSquare.IsLatinHypercube f

/-- A multiary operation `f` is an `m`-ary quasigroup iff it is a Latin hypercube. -/
theorem isQuasigroup_iff_isLatinHypercube {f : (Fin m → X) → X} :
    IsQuasigroup f ↔ LatinSquare.IsLatinHypercube f := Iff.rfl

@[grind =] theorem isQuasigroup_iff {f : (Fin m → X) → X} :
    IsQuasigroup f ↔
      ∀ (i : Fin m) (a : Fin m → X), Function.Bijective (fun x ↦ f (Function.update a i x)) :=
  LatinSquare.isLatinHypercube_iff

/-- An `m`-ary operation `f` is a multiary quasigroup iff every single-coordinate equation
`f (Function.update a i x) = b` admits a unique solution `x : X`. -/
theorem isQuasigroup_iff_existsUnique {f : (Fin m → X) → X} :
    IsQuasigroup f ↔
      ∀ (i : Fin m) (a : Fin m → X) (b : X), ∃! x : X, f (Function.update a i x) = b :=
  LatinSquare.isLatinHypercube_iff_existsUnique

/-- Canonical equivalence between `m`-ary quasigroup operations on `X` and bundled
`LatinSquare.LatinHypercube m X`. -/
@[expose] def quasigroupEquivLatinHypercube :
    {f : (Fin m → X) → X // IsQuasigroup f} ≃ LatinSquare.LatinHypercube m X where
  toFun f := ⟨f.1, isQuasigroup_iff.mp f.2⟩
  invFun L := ⟨L, isQuasigroup_iff_isLatinHypercube.mpr L.isLatinHypercube⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := LatinSquare.LatinHypercube.ext fun _ ↦ rfl

@[simp, grind =] theorem quasigroupEquivLatinHypercube_apply
    (f : {f : (Fin m → X) → X // IsQuasigroup f}) (a : Fin m → X) :
    quasigroupEquivLatinHypercube f a = f.1 a := rfl

@[simp, grind =] theorem quasigroupEquivLatinHypercube_symm_apply
    (L : LatinSquare.LatinHypercube m X) (a : Fin m → X) :
    (quasigroupEquivLatinHypercube.symm L).1 a = L a := rfl

/-- Characterization of `(m + 1)`-ary quasigroups in terms of `Fin.insertNth`. -/
theorem isQuasigroup_succ_iff_insertNth {f : (Fin (m + 1) → X) → X} :
    IsQuasigroup f ↔
      ∀ (i : Fin (m + 1)) (p : Fin m → X), Function.Bijective (fun x ↦ f (i.insertNth x p)) := by
  rw [isQuasigroup_iff]
  constructor
  · intro hf i p; refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · exact (hf i (i.insertNth x₁ p)).injective (by simpa only [Fin.update_insertNth] using h)
    · obtain ⟨x, hx⟩ := (hf i (i.insertNth y p)).surjective y
      exact ⟨x, by simpa only [Fin.update_insertNth] using hx⟩
  · intro h i a
    have heq : (fun x ↦ f (Function.update a i x)) = fun x ↦ f (i.insertNth x (i.removeNth a)) :=
      funext fun x ↦ congrArg f (Fin.insertNth_removeNth i x a).symm
    rw [heq]; exact h i (i.removeNth a)

namespace IsQuasigroup
/-- The coordinatewise translation permutation `x ↦ f (Function.update a i x)` of a multiary
quasigroup `f`. -/
@[expose] noncomputable def lineEquiv {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (a : Fin m → X) : Equiv.Perm X :=
  Equiv.ofBijective _ (isQuasigroup_iff.mp hf i a)

@[simp] theorem lineEquiv_apply {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (a : Fin m → X) (x : X) : hf.lineEquiv i a x = f (Function.update a i x) := rfl

/-- `hf.lineEquiv` coincides with `LatinSquare.LatinHypercube.lineEquiv`. -/
theorem lineEquiv_eq_latinHypercube {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (a : Fin m → X) :
    hf.lineEquiv i a = (quasigroupEquivLatinHypercube ⟨f, hf⟩).lineEquiv i a := by
  ext x; simp [LatinSquare.LatinHypercube.lineEquiv_apply]

/-- Unique solution `x` to `f (Function.update a i x) = b` in a multiary quasigroup `f`. -/
@[expose] noncomputable def solve {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (a : Fin m → X) (b : X) : X := (hf.lineEquiv i a).symm b

/-- Applying `f` after replacing coordinate `i` of `a` with `hf.solve i a b` yields `b`. -/
theorem apply_update_solve {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (a : Fin m → X) (b : X) : f (Function.update a i (hf.solve i a b)) = b :=
  (hf.lineEquiv i a).apply_symm_apply b

@[simp] theorem solve_update_apply {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (a : Fin m → X) (x : X) : hf.solve i a (f (Function.update a i x)) = x :=
  (hf.lineEquiv i a).symm_apply_apply x

/-- `hf.solve i a b = x` holds if and only if `f (Function.update a i x) = b`. -/
theorem solve_eq_iff {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    {i : Fin m} {a : Fin m → X} {b x : X} :
    hf.solve i a b = x ↔ f (Function.update a i x) = b :=
  (hf.lineEquiv i a).symm_apply_eq.trans eq_comm

/-- `hf.solve` coincides with `LatinSquare.LatinHypercube.div`. -/
theorem solve_eq_latinHypercube_div {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (a : Fin m → X) (b : X) :
    hf.solve i a b = (quasigroupEquivLatinHypercube ⟨f, hf⟩).div i a b := by
  rw [hf.solve_eq_iff]
  exact LatinSquare.LatinHypercube.apply_div (quasigroupEquivLatinHypercube ⟨f, hf⟩) i a b

/-- Solving in coordinate `i` with fixed `a` is a bijection on `X`. -/
theorem solve_bijective {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (a : Fin m → X) : Function.Bijective (hf.solve i a) :=
  (hf.lineEquiv i a).symm.bijective
end IsQuasigroup
end Quasigroups

section BinaryTernary
variable {X : Type*}

private lemma finTwo_eq_vec (a : Fin 2 → X) : ![a 0, a 1] = a := by ext i; fin_cases i <;> rfl

private lemma finThree_update_zero (a : Fin 3 → X) (x : X) :
    Function.update a 0 x = ![x, a 1, a 2] := by ext i; fin_cases i <;> rfl

private lemma finThree_update_one (a : Fin 3 → X) (x : X) :
    Function.update a 1 x = ![a 0, x, a 2] := by ext i; fin_cases i <;> rfl

private lemma finThree_update_two (a : Fin 3 → X) (x : X) :
    Function.update a 2 x = ![a 0, a 1, x] := by ext i; fin_cases i <;> rfl

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- View a binary operation `f : (Fin 2 → X) → X` as a curried binary map `X → X → X`. -/
@[expose] def finTwoOp (f : (Fin 2 → X) → X) (x y : X) : X := f ![x, y]

@[simp, grind =] theorem finTwoOp_apply (f : (Fin 2 → X) → X) (x y : X) :
    finTwoOp f x y = f ![x, y] := rfl

/-- Package a curried binary map `op : X → X → X` as a binary operation `(Fin 2 → X) → X`. -/
@[expose] def ofBinary (op : X → X → X) : (Fin 2 → X) → X := fun a ↦ op (a 0) (a 1)

@[simp, grind =] theorem ofBinary_apply (op : X → X → X) (a : Fin 2 → X) :
    ofBinary op a = op (a 0) (a 1) := rfl

@[simp] theorem finTwoOp_ofBinary (op : X → X → X) : finTwoOp (ofBinary op) = op := rfl

@[simp] theorem ofBinary_finTwoOp (f : (Fin 2 → X) → X) : ofBinary (finTwoOp f) = f := by
  ext a; simp [finTwo_eq_vec]

/-- A binary operation `f : (Fin 2 → X) → X` is a `2`-ary quasigroup if and only if
`finTwoOp f` is a Latin square (`IsLatinSquare`). -/
theorem isQuasigroup_iff_isLatinSquare {f : (Fin 2 → X) → X} :
    IsQuasigroup f ↔ IsLatinSquare (finTwoOp f) :=
  LatinSquare.isLatinHypercube_finTwo_iff

/-- `ofBinary op` is a `2`-ary quasigroup if and only if `op` is a Latin square. -/
theorem isQuasigroup_ofBinary_iff {op : X → X → X} :
    IsQuasigroup (ofBinary op) ↔ IsLatinSquare op := by
  rw [isQuasigroup_iff_isLatinSquare, finTwoOp_ofBinary]

/-- Canonical equivalence between `2`-ary quasigroup operations on `X` and bundled
`LatinSquare X`, factoring through `LatinSquare.LatinHypercube 2 X`. -/
@[expose] def quasigroupEquivLatinSquare :
    {f : (Fin 2 → X) → X // IsQuasigroup f} ≃ LatinSquare X :=
  quasigroupEquivLatinHypercube.trans LatinSquare.LatinHypercube.equivLatinSquare

@[simp, grind =] theorem quasigroupEquivLatinSquare_apply
    (f : {f : (Fin 2 → X) → X // IsQuasigroup f}) (x y : X) :
    quasigroupEquivLatinSquare f x y = f.1 ![x, y] :=
  LatinSquare.LatinHypercube.equivLatinSquare_apply (quasigroupEquivLatinHypercube f) x y

@[simp, grind =] theorem quasigroupEquivLatinSquare_symm_apply
    (L : LatinSquare X) (a : Fin 2 → X) :
    (quasigroupEquivLatinSquare.symm L).1 a = L (a 0) (a 1) :=
  LatinSquare.LatinHypercube.equivLatinSquare_symm_apply L a

/-- Multiplication of a `Quasigroup Q` (`PaperLib.Algebra.Loop.Basic`) yields a `2`-ary
quasigroup `ofBinary (· * ·)`. -/
theorem isQuasigroup_ofBinary_mul (Q : Type*) [Quasigroup Q] :
    IsQuasigroup (ofBinary ((· * ·) : Q → Q → Q)) :=
  isQuasigroup_ofBinary_iff.mpr
    ⟨fun x ↦ (Quasigroup.leftMulPerm x).bijective,
     fun y ↦ (Quasigroup.rightMulPerm y).bijective⟩

/-- Ternary Latin-cube characterization: `f : (Fin 3 → X) → X` is a `3`-ary quasigroup iff
fixing any two coordinates gives a bijection in the remaining coordinate. -/
theorem isQuasigroup_finThree_iff {f : (Fin 3 → X) → X} :
    IsQuasigroup f ↔
      (∀ j k, Function.Bijective (fun i ↦ f ![i, j, k])) ∧
      (∀ i k, Function.Bijective (fun j ↦ f ![i, j, k])) ∧
      (∀ i j, Function.Bijective (fun k ↦ f ![i, j, k])) := by
  rw [isQuasigroup_iff, forall_fin_three]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun j k ↦ by simpa [finThree_update_zero] using h0 ![j, j, k],
      fun i k ↦ by simpa [finThree_update_one] using h1 ![i, i, k],
      fun i j ↦ by simpa [finThree_update_two] using h2 ![i, j, j]⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun a ↦ by simpa [finThree_update_zero] using h0 (a 1) (a 2),
      fun a ↦ by simpa [finThree_update_one] using h1 (a 0) (a 2),
      fun a ↦ by simpa [finThree_update_two] using h2 (a 0) (a 1)⟩

end BinaryTernary

/-! ### Homomorphisms, isomorphisms, and isotopisms -/

section Morphisms

/-- Unbundled homomorphism predicate for `m`-ary operations `f` on `X` and `g` on `Y`. -/
@[expose] def IsHom {m : ℕ} {X Y : Type*} (f : (Fin m → X) → X) (g : (Fin m → Y) → Y)
    (φ : X → Y) : Prop := ∀ a : Fin m → X, φ (f a) = g (φ ∘ a)

@[grind =] theorem isHom_iff {m : ℕ} {X Y : Type*} {f : (Fin m → X) → X}
    {g : (Fin m → Y) → Y} {φ : X → Y} :
    IsHom f g φ ↔ ∀ a : Fin m → X, φ (f a) = g (φ ∘ a) := Iff.rfl

/-- The identity map is a homomorphism of `f`. -/
theorem IsHom.id {m : ℕ} {X : Type*} (f : (Fin m → X) → X) : IsHom f f _root_.id := fun _ ↦ rfl

/-- Composition of `IsHom` homomorphisms is a homomorphism. -/
theorem IsHom.comp {m : ℕ} {X Y Z : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
    {h : (Fin m → Z) → Z} {ψ : Y → Z} {φ : X → Y} (hψ : IsHom g h ψ) (hφ : IsHom f g φ) :
    IsHom f h (ψ ∘ φ) := fun a ↦ by
  change ψ (φ (f a)) = h (ψ ∘ (φ ∘ a)); rw [hφ a, hψ (φ ∘ a)]

/-- Bundled homomorphism between `m`-ary operations `f` on `X` and `g` on `Y`. -/
@[ext]
structure Hom {m : ℕ} {X Y : Type*} (f : (Fin m → X) → X) (g : (Fin m → Y) → Y) where
  /-- The underlying map `X → Y`. -/
  toFun : X → Y
  /-- Homomorphism preservation law `toFun (f a) = g (toFun ∘ a)`. -/
  map_apply' : ∀ a : Fin m → X, toFun (f a) = g (toFun ∘ a)

namespace Hom
section Basic
variable {m : ℕ} {X Y Z : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
  {h : (Fin m → Z) → Z}
/-- `FunLike` coercion of `PaperLib.MultiaryOp.Hom f g` to `X → Y`. -/
instance instFunLike : FunLike (Hom f g) X Y where
  coe := Hom.toFun
  coe_injective φ ψ heq := by cases φ; cases ψ; congr

@[simp] theorem mk_apply (toFun : X → Y) (hm : ∀ a : Fin m → X, toFun (f a) = g (toFun ∘ a))
    (x : X) : (⟨toFun, hm⟩ : Hom f g) x = toFun x := rfl

theorem map_apply (φ : Hom f g) (a : Fin m → X) : φ (f a) = g (φ ∘ a) := φ.map_apply' a

theorem isHom (φ : Hom f g) : IsHom f g φ := φ.map_apply'

/-- The identity homomorphism on `f`. -/
@[expose] protected def id (f : (Fin m → X) → X) : Hom f f := ⟨_root_.id, fun _ ↦ rfl⟩

@[simp] theorem id_apply (f : (Fin m → X) → X) (x : X) : Hom.id f x = x := rfl

/-- Composition of homomorphisms of `m`-ary operations. -/
@[expose] def comp (ψ : Hom g h) (φ : Hom f g) : Hom f h := ⟨ψ ∘ φ, ψ.isHom.comp φ.isHom⟩

@[simp] theorem comp_apply (ψ : Hom g h) (φ : Hom f g) (x : X) : ψ.comp φ x = ψ (φ x) := rfl

@[simp] theorem comp_id (φ : Hom f g) : φ.comp (Hom.id f) = φ := by ext; rfl

@[simp] theorem id_comp (φ : Hom f g) : (Hom.id g).comp φ = φ := by ext; rfl

theorem comp_assoc {W : Type*} {e : (Fin m → W) → W} (χ : Hom g h) (ψ : Hom f g)
    (φ : Hom e f) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext; rfl
end Basic
end Hom

/-- Bundled isomorphism between `m`-ary operations `f` on `X` and `g` on `Y`. -/
@[ext]
structure Iso {m : ℕ} {X Y : Type*} (f : (Fin m → X) → X) (g : (Fin m → Y) → Y) where
  /-- The underlying bijection `X ≃ Y`. -/
  toEquiv : X ≃ Y
  /-- Isomorphism compatibility law `toEquiv (f a) = g (toEquiv ∘ a)`. -/
  map_apply' : ∀ a : Fin m → X, toEquiv (f a) = g (toEquiv ∘ a)

namespace Iso
section Basic
variable {m : ℕ} {X Y Z : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
  {h : (Fin m → Z) → Z}
/-- `EquivLike` instance for `PaperLib.MultiaryOp.Iso f g`. -/
instance instEquivLike : EquivLike (Iso f g) X Y where
  coe φ := φ.toEquiv
  inv φ := φ.toEquiv.symm
  left_inv φ := φ.toEquiv.left_inv
  right_inv φ := φ.toEquiv.right_inv
  coe_injective' φ ψ heq _ := by cases φ; cases ψ; congr; exact Equiv.coe_fn_injective heq

@[simp] theorem mk_apply (toEquiv : X ≃ Y)
    (hm : ∀ a : Fin m → X, toEquiv (f a) = g (toEquiv ∘ a)) (x : X) :
    (⟨toEquiv, hm⟩ : Iso f g) x = toEquiv x := rfl

theorem map_apply (φ : Iso f g) (a : Fin m → X) : φ (f a) = g (φ ∘ a) := φ.map_apply' a

theorem isHom (φ : Iso f g) : IsHom f g φ := φ.map_apply'

/-- The identity isomorphism of `f`. -/
@[expose] def refl (f : (Fin m → X) → X) : Iso f f := ⟨Equiv.refl X, fun _ ↦ rfl⟩

@[simp] theorem refl_toEquiv (f : (Fin m → X) → X) :
    (Iso.refl f).toEquiv = Equiv.refl X := rfl

/-- Inverse of an isomorphism between `m`-ary operations. -/
@[expose] def symm (φ : Iso f g) : Iso g f where
  toEquiv := φ.toEquiv.symm
  map_apply' b := by
    rw [Equiv.symm_apply_eq, φ.map_apply']
    congr 1; ext i; exact (φ.toEquiv.apply_symm_apply (b i)).symm

@[simp] theorem symm_toEquiv (φ : Iso f g) : φ.symm.toEquiv = φ.toEquiv.symm := rfl

@[simp] theorem symm_symm (φ : Iso f g) : φ.symm.symm = φ := rfl

/-- Composition of isomorphisms in diagram order. -/
@[expose] def trans (φ : Iso f g) (ψ : Iso g h) : Iso f h where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_apply' a := by
    change ψ (φ (f a)) = h ((ψ ∘ φ) ∘ a); rw [φ.map_apply, ψ.map_apply]; rfl

@[simp] theorem trans_toEquiv (φ : Iso f g) (ψ : Iso g h) :
    (φ.trans ψ).toEquiv = φ.toEquiv.trans ψ.toEquiv := rfl

/-- View an isomorphism `Iso f g` as a homomorphism `Hom f g`. -/
@[expose] def toHom (φ : Iso f g) : Hom f g := ⟨φ.toEquiv, φ.map_apply'⟩

@[simp] theorem toHom_apply (φ : Iso f g) (x : X) : φ.toHom x = φ x := rfl
end Basic
end Iso

/-- Two `m`-ary operations `f` and `g` are isomorphic when there exists an `Iso f g`. -/
@[expose] def IsIsomorphic {m : ℕ} {X Y : Type*} (f : (Fin m → X) → X) (g : (Fin m → Y) → Y) :
    Prop :=
  Nonempty (Iso f g)

@[grind =] theorem isIsomorphic_iff {m : ℕ} {X Y : Type*} {f : (Fin m → X) → X}
    {g : (Fin m → Y) → Y} : IsIsomorphic f g ↔ Nonempty (Iso f g) := Iff.rfl

/-- Isomorphism of `m`-ary operations is reflexive. -/
theorem IsIsomorphic.refl {m : ℕ} {X : Type*} (f : (Fin m → X) → X) : IsIsomorphic f f :=
  ⟨Iso.refl f⟩

/-- Isomorphism of `m`-ary operations is symmetric. -/
theorem IsIsomorphic.symm {m : ℕ} {X Y : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
    (h : IsIsomorphic f g) : IsIsomorphic g f := h.map Iso.symm

/-- Isomorphism of `m`-ary operations is transitive. -/
theorem IsIsomorphic.trans {m : ℕ} {X Y Z : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
    {h : (Fin m → Z) → Z} (h₁₂ : IsIsomorphic f g) (h₂₃ : IsIsomorphic g h) : IsIsomorphic f h :=
  Nonempty.map2 Iso.trans h₁₂ h₂₃

/-- An isotopism from an `m`-ary operation `f` on `X` to an `m`-ary operation `g` on `Y` is a
family of coordinate bijections `inEquiv : Fin m → X ≃ Y` and an output bijection `outEquiv : X ≃ Y`
intertwining `f` and `g`. -/
@[ext]
structure Isotopism {m : ℕ} {X Y : Type*} (f : (Fin m → X) → X) (g : (Fin m → Y) → Y) where
  /-- Bijections on each input coordinate `i : Fin m`. -/
  inEquiv : Fin m → X ≃ Y
  /-- Bijection on the output carrier. -/
  outEquiv : X ≃ Y
  /-- Intertwining compatibility `outEquiv (f a) = g (fun i ↦ inEquiv i (a i))`. -/
  map_apply : ∀ a : Fin m → X, outEquiv (f a) = g (fun i ↦ inEquiv i (a i))

namespace Isotopism
section Basic
variable {m : ℕ} {X Y Z : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
  {h : (Fin m → Z) → Z}
/-- The identity isotopism on `f`. -/
@[expose] def refl (f : (Fin m → X) → X) : Isotopism f f :=
  ⟨fun _ ↦ Equiv.refl X, Equiv.refl X, fun _ ↦ rfl⟩

@[simp] theorem refl_inEquiv (f : (Fin m → X) → X) (i : Fin m) :
    (Isotopism.refl f).inEquiv i = Equiv.refl X := rfl

@[simp] theorem refl_outEquiv (f : (Fin m → X) → X) :
    (Isotopism.refl f).outEquiv = Equiv.refl X := rfl

/-- Inverse of an isotopism between `m`-ary operations. -/
@[expose] def symm (φ : Isotopism f g) : Isotopism g f where
  inEquiv i := (φ.inEquiv i).symm
  outEquiv := φ.outEquiv.symm
  map_apply b := by
    rw [Equiv.symm_apply_eq, φ.map_apply]
    congr 1; ext i; exact (Equiv.apply_symm_apply (φ.inEquiv i) (b i)).symm

@[simp] theorem symm_inEquiv (φ : Isotopism f g) (i : Fin m) :
    φ.symm.inEquiv i = (φ.inEquiv i).symm := rfl

@[simp] theorem symm_outEquiv (φ : Isotopism f g) : φ.symm.outEquiv = φ.outEquiv.symm := rfl

@[simp] theorem symm_symm (φ : Isotopism f g) : φ.symm.symm = φ := rfl

/-- Composition of isotopisms in diagram order. -/
@[expose] def trans (φ : Isotopism f g) (ψ : Isotopism g h) : Isotopism f h where
  inEquiv i := (φ.inEquiv i).trans (ψ.inEquiv i)
  outEquiv := φ.outEquiv.trans ψ.outEquiv
  map_apply a := by
    change ψ.outEquiv (φ.outEquiv (f a)) = h (fun i ↦ ψ.inEquiv i (φ.inEquiv i (a i)))
    rw [φ.map_apply, ψ.map_apply]

@[simp] theorem trans_inEquiv (φ : Isotopism f g) (ψ : Isotopism g h) (i : Fin m) :
    (φ.trans ψ).inEquiv i = (φ.inEquiv i).trans (ψ.inEquiv i) := rfl

@[simp] theorem trans_outEquiv (φ : Isotopism f g) (ψ : Isotopism g h) :
    (φ.trans ψ).outEquiv = φ.outEquiv.trans ψ.outEquiv := rfl

/-- Every isomorphism `Iso f g` induces a diagonal isotopism `Isotopism f g`. -/
@[expose] def ofIso (φ : Iso f g) : Isotopism f g := ⟨fun _ ↦ φ.toEquiv, φ.toEquiv, φ.map_apply'⟩

@[simp] theorem ofIso_inEquiv (φ : Iso f g) (i : Fin m) : (ofIso φ).inEquiv i = φ.toEquiv := rfl

@[simp] theorem ofIso_outEquiv (φ : Iso f g) : (ofIso φ).outEquiv = φ.toEquiv := rfl

private lemma isQuasigroup_of_isotopism (φ : Isotopism f g) (hf : IsQuasigroup f) :
    IsQuasigroup g := by
  rw [isQuasigroup_iff]
  intro i b
  let a : Fin m → X := fun j ↦ (φ.inEquiv j).symm (b j)
  have hcomp : (fun y ↦ g (Function.update b i y)) =
      φ.outEquiv ∘ (fun x ↦ f (Function.update a i x)) ∘ (φ.inEquiv i).symm := by
    ext y
    change g (Function.update b i y) = φ.outEquiv (f (Function.update a i ((φ.inEquiv i).symm y)))
    rw [φ.map_apply]
    congr 1; ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, a]
  rw [hcomp]
  exact φ.outEquiv.bijective.comp ((isQuasigroup_iff.mp hf i a).comp (φ.inEquiv i).symm.bijective)

/-- An isotopism preserves and reflects the multiary quasigroup property. -/
theorem isQuasigroup_iff (φ : Isotopism f g) : IsQuasigroup f ↔ IsQuasigroup g :=
  ⟨isQuasigroup_of_isotopism φ, isQuasigroup_of_isotopism φ.symm⟩
end Basic
end Isotopism

/-- Two `m`-ary operations `f` and `g` are isotopic when there exists an isotopism between them. -/
@[expose] def IsIsotopic {m : ℕ} {X Y : Type*} (f : (Fin m → X) → X) (g : (Fin m → Y) → Y) :
    Prop :=
  Nonempty (Isotopism f g)

@[grind =] theorem isIsotopic_iff {m : ℕ} {X Y : Type*} {f : (Fin m → X) → X}
    {g : (Fin m → Y) → Y} : IsIsotopic f g ↔ Nonempty (Isotopism f g) := Iff.rfl

/-- Isotopy of `m`-ary operations is reflexive. -/
theorem IsIsotopic.refl {m : ℕ} {X : Type*} (f : (Fin m → X) → X) : IsIsotopic f f :=
  ⟨Isotopism.refl f⟩

/-- Isotopy of `m`-ary operations is symmetric. -/
theorem IsIsotopic.symm {m : ℕ} {X Y : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
    (h : IsIsotopic f g) : IsIsotopic g f := h.map Isotopism.symm

/-- Isotopy of `m`-ary operations is transitive. -/
theorem IsIsotopic.trans {m : ℕ} {X Y Z : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
    {h : (Fin m → Z) → Z} (h₁₂ : IsIsotopic f g) (h₂₃ : IsIsotopic g h) : IsIsotopic f h :=
  Nonempty.map2 Isotopism.trans h₁₂ h₂₃

/-- Isomorphic `m`-ary operations are isotopic. -/
theorem IsIsomorphic.isIsotopic {m : ℕ} {X Y : Type*} {f : (Fin m → X) → X} {g : (Fin m → Y) → Y}
    (h : IsIsomorphic f g) : IsIsotopic f g := h.map Isotopism.ofIso

/-- Isotopic `m`-ary operations are simultaneously quasigroups or non-quasigroups. -/
theorem IsIsotopic.isQuasigroup_iff {m : ℕ} {X Y : Type*} {f : (Fin m → X) → X}
    {g : (Fin m → Y) → Y} (h : IsIsotopic f g) : IsQuasigroup f ↔ IsQuasigroup g :=
  let ⟨φ⟩ := h; φ.isQuasigroup_iff

/-- Canonical equivalence between `Isotopism f g` for binary quasigroups and
`LatinSquare.Isotopism` of their corresponding Latin squares. -/
@[expose] def isotopismEquivFinTwo {X Y : Type*} {f : (Fin 2 → X) → X} {g : (Fin 2 → Y) → Y}
    (hf : IsQuasigroup f) (hg : IsQuasigroup g) :
    Isotopism f g ≃
      LatinSquare.Isotopism (quasigroupEquivLatinSquare ⟨f, hf⟩)
        (quasigroupEquivLatinSquare ⟨g, hg⟩) where
  toFun φ :=
    { rowEquiv := φ.inEquiv 0
      colEquiv := φ.inEquiv 1
      symEquiv := φ.outEquiv
      map_apply := fun i j ↦ by
        rw [quasigroupEquivLatinSquare_apply, quasigroupEquivLatinSquare_apply]
        dsimp only; rw [φ.map_apply]; congr 1; ext k; fin_cases k <;> rfl }
  invFun ψ :=
    { inEquiv := ![ψ.rowEquiv, ψ.colEquiv]
      outEquiv := ψ.symEquiv
      map_apply := fun a ↦ by
        have hψ := ψ.map_apply (a 0) (a 1)
        rw [quasigroupEquivLatinSquare_apply, quasigroupEquivLatinSquare_apply] at hψ
        dsimp only at hψ
        rw [finTwo_eq_vec] at hψ; rw [hψ]; congr 1; ext k; fin_cases k <;> rfl }
  left_inv φ := Isotopism.ext (funext fun k ↦ by fin_cases k <;> rfl) rfl
  right_inv _ := rfl

@[simp] theorem isotopismEquivFinTwo_rowEquiv {X Y : Type*} {f : (Fin 2 → X) → X}
    {g : (Fin 2 → Y) → Y} (hf : IsQuasigroup f) (hg : IsQuasigroup g) (φ : Isotopism f g) :
    (isotopismEquivFinTwo hf hg φ).rowEquiv = φ.inEquiv 0 := rfl

@[simp] theorem isotopismEquivFinTwo_colEquiv {X Y : Type*} {f : (Fin 2 → X) → X}
    {g : (Fin 2 → Y) → Y} (hf : IsQuasigroup f) (hg : IsQuasigroup g) (φ : Isotopism f g) :
    (isotopismEquivFinTwo hf hg φ).colEquiv = φ.inEquiv 1 := rfl

@[simp] theorem isotopismEquivFinTwo_symEquiv {X Y : Type*} {f : (Fin 2 → X) → X}
    {g : (Fin 2 → Y) → Y} (hf : IsQuasigroup f) (hg : IsQuasigroup g) (φ : Isotopism f g) :
    (isotopismEquivFinTwo hf hg φ).symEquiv = φ.outEquiv := rfl

/-- Binary quasigroup operations are isotopic if and only if their corresponding Latin squares are
isotopic. -/
theorem isIsotopic_finTwo_iff {X Y : Type*} {f : (Fin 2 → X) → X} {g : (Fin 2 → Y) → Y}
    (hf : IsQuasigroup f) (hg : IsQuasigroup g) :
    IsIsotopic f g ↔
      (quasigroupEquivLatinSquare ⟨f, hf⟩).Isotopic (quasigroupEquivLatinSquare ⟨g, hg⟩) :=
  (isotopismEquivFinTwo hf hg).nonempty_congr
end Morphisms

/-! ### Parastrophic conjugates -/
section Conjugates
variable {m : ℕ} {X : Type*}

/-- `g` is the `π`-parastrophic conjugate of `f` (`IsConjugateBy π f g`) when for every
`(m + 1)`-tuple `a : Fin (m + 1) → X`, the relation `g (a ∘ π ∘ castSucc) = a (π (last m))`
is equivalent to `f (a ∘ castSucc) = a (last m)`. -/
@[expose] def IsConjugateBy (π : Equiv.Perm (Fin (m + 1))) (f g : (Fin m → X) → X) : Prop :=
  ∀ a : Fin (m + 1) → X,
    g (fun i : Fin m ↦ a (π i.castSucc)) = a (π (Fin.last m)) ↔
      f (fun i : Fin m ↦ a i.castSucc) = a (Fin.last m)

@[grind =] theorem isConjugateBy_iff {π : Equiv.Perm (Fin (m + 1))}
    {f g : (Fin m → X) → X} :
    IsConjugateBy π f g ↔
      ∀ a : Fin (m + 1) → X,
        g (fun i : Fin m ↦ a (π i.castSucc)) = a (π (Fin.last m)) ↔
          f (fun i : Fin m ↦ a i.castSucc) = a (Fin.last m) := Iff.rfl

/-- Uniqueness of the `π`-parastrophic conjugate. -/
theorem IsConjugateBy.eq {π : Equiv.Perm (Fin (m + 1))} {f g₁ g₂ : (Fin m → X) → X}
    (h₁ : IsConjugateBy π f g₁) (h₂ : IsConjugateBy π f g₂) : g₁ = g₂ := by
  ext b
  let a : Fin (m + 1) → X := fun j ↦ Fin.snoc (α := fun _ ↦ X) b (g₁ b) (π.symm j)
  have hcast : (fun i : Fin m ↦ a (π i.castSucc)) = b := funext fun i ↦ by
    simp [a, Fin.snoc_castSucc]
  have hlast : a (π (Fin.last m)) = g₁ b := by simp [a, Fin.snoc_last]
  have ha2 : g₂ (fun i : Fin m ↦ a (π i.castSucc)) = a (π (Fin.last m)) :=
    (h₂ a).mpr ((h₁ a).mp (by rw [hcast, hlast]))
  rw [hcast, hlast] at ha2; exact ha2.symm

/-- Every `m`-ary operation `f` is its own conjugate under the identity permutation `1`. -/
theorem IsConjugateBy.refl (f : (Fin m → X) → X) :
    IsConjugateBy (1 : Equiv.Perm (Fin (m + 1))) f f := fun _ ↦ Iff.rfl

/-- Inversion symmetry of `IsConjugateBy`. -/
theorem IsConjugateBy.symm {π : Equiv.Perm (Fin (m + 1))} {f g : (Fin m → X) → X}
    (h : IsConjugateBy π f g) : IsConjugateBy π⁻¹ g f := by
  intro a
  have ha := h (a ∘ (π⁻¹ : Equiv.Perm (Fin (m + 1))))
  change (g (fun i : Fin m ↦ a (π⁻¹ (π i.castSucc))) = a (π⁻¹ (π (Fin.last m))) ↔
    f (fun i : Fin m ↦ a (π⁻¹ i.castSucc)) = a (π⁻¹ (Fin.last m))) at ha
  simpa using ha.symm

/-- Transitivity of `IsConjugateBy` under permutation multiplication `π₁ * π₂`. -/
theorem IsConjugateBy.trans {π₁ π₂ : Equiv.Perm (Fin (m + 1))} {f g h : (Fin m → X) → X}
    (h₁ : IsConjugateBy π₁ f g) (h₂ : IsConjugateBy π₂ g h) :
    IsConjugateBy (π₁ * π₂) f h := by
  intro a
  have hb := h₂ (a ∘ π₁)
  change (h (fun i : Fin m ↦ a (π₁ (π₂ i.castSucc))) = a (π₁ (π₂ (Fin.last m))) ↔
    g (fun i : Fin m ↦ a (π₁ i.castSucc)) = a (π₁ (Fin.last m))) at hb
  exact hb.trans (h₁ a)

private lemma isQuasigroup_of_isConjugateBy {π : Equiv.Perm (Fin (m + 1))}
    {f g : (Fin m → X) → X} (h : IsConjugateBy π f g) (hf : IsQuasigroup f) :
    IsQuasigroup g := by
  rw [isQuasigroup_iff]
  intro i b; rw [Function.bijective_iff_existsUnique]; intro z
  let sn : Fin (m + 1) → X := Fin.snoc (α := fun _ ↦ X) b z
  let c₀ : X → Fin (m + 1) → X := fun x j ↦ if π.symm j = i.castSucc then x else sn (π.symm j)
  have hsnoc : ∀ x : X, (fun j : Fin m ↦ c₀ x (π j.castSucc)) = Function.update b i x :=
    fun x ↦ funext fun j ↦ by
      dsimp [c₀]
      by_cases hj : j = i
      · subst hj; simp
      · have hne : π.symm (π j.castSucc) ≠ i.castSucc :=
          fun heq ↦ hj (Fin.castSucc_inj.mp ((π.symm_apply_apply _).symm.trans heq))
        rw [ite_eq_right hne, π.symm_apply_apply, Function.update_of_ne hj]
        exact Fin.snoc_castSucc _ _ _
  have hlast_g : ∀ x : X, c₀ x (π (Fin.last m)) = z := fun x ↦ by
    dsimp [c₀]
    have hne : π.symm (π (Fin.last m)) ≠ i.castSucc :=
      fun heq ↦ Fin.castSucc_ne_last i ((π.symm_apply_apply _).symm.trans heq).symm
    rw [ite_eq_right hne, π.symm_apply_apply]
    exact Fin.snoc_last _ _
  have hiff : ∀ x : X, g (Function.update b i x) = z ↔
      f (fun j : Fin m ↦ c₀ x j.castSucc) = c₀ x (Fin.last m) := fun x ↦ by
    have ha := h (c₀ x); rwa [hsnoc x, hlast_g x] at ha
  by_cases hpi : π i.castSucc = Fin.last m
  · let fixedArg : Fin m → X := fun j ↦ sn (π.symm j.castSucc)
    have harg : ∀ x : X, (fun j : Fin m ↦ c₀ x j.castSucc) = fixedArg := fun x ↦ funext fun j ↦ by
      have hne : π.symm j.castSucc ≠ i.castSucc := fun heq ↦
        Fin.castSucc_ne_last j ((π.symm_apply_eq.mp heq).trans hpi)
      exact ite_eq_right hne
    have hval : ∀ x : X, c₀ x (Fin.last m) = x := fun x ↦
      ite_eq_left (π.symm_apply_eq.mpr hpi.symm)
    refine ⟨f fixedArg, (hiff (f fixedArg)).mpr (by rw [harg, hval]), fun x hx ↦ ?_⟩
    have hfx := (hiff x).mp hx; rw [harg, hval] at hfx; exact hfx.symm
  · let j₀ : Fin m := (π i.castSucc).castLT (Fin.val_lt_last hpi)
    have hj₀ : j₀.castSucc = π i.castSucc := Fin.ext rfl
    have hpi_last : π.symm (Fin.last m) ≠ i.castSucc := fun heq ↦
      hpi (π.symm_apply_eq.mp heq).symm
    let w : X := sn (π.symm (Fin.last m))
    let d : Fin m → X := fun j ↦ if j = j₀ then w else sn (π.symm j.castSucc)
    have harg : ∀ x : X, (fun j : Fin m ↦ c₀ x j.castSucc) = Function.update d j₀ x :=
      fun x ↦ funext fun j ↦ by
        dsimp [c₀, d]
        by_cases hj : j = j₀
        · subst hj
          rw [ite_eq_left (by rw [hj₀, π.symm_apply_apply]), Function.update_self]
        · have hne : π.symm j.castSucc ≠ i.castSucc := fun heq ↦
            hj (Fin.castSucc_inj.mp ((π.symm_apply_eq.mp heq).trans hj₀.symm))
          rw [ite_eq_right hne, Function.update_of_ne hj, ite_eq_right hj]
    have hval : ∀ x : X, c₀ x (Fin.last m) = w := fun _ ↦ ite_eq_right hpi_last
    obtain ⟨x₀, hx₀, huniq⟩ := (isQuasigroup_iff.mp hf j₀ d).existsUnique w
    refine ⟨x₀, (hiff x₀).mpr (by rw [harg, hval]; exact hx₀), fun x hx ↦ ?_⟩
    have hfx := (hiff x).mp hx; rw [harg, hval] at hfx; exact huniq x hfx

/-- Parastrophic conjugation by `π` preserves and reflects `IsQuasigroup`. -/
theorem IsConjugateBy.isQuasigroup_iff {π : Equiv.Perm (Fin (m + 1))} {f g : (Fin m → X) → X}
    (h : IsConjugateBy π f g) : IsQuasigroup f ↔ IsQuasigroup g :=
  ⟨isQuasigroup_of_isConjugateBy h, isQuasigroup_of_isConjugateBy h.symm⟩

/-- Two `m`-ary operations `f` and `g` are parastrophic conjugates if `IsConjugateBy π f g` holds
for some permutation `π : Equiv.Perm (Fin (m + 1))`. -/
@[expose] def IsConjugate (f g : (Fin m → X) → X) : Prop :=
  ∃ π : Equiv.Perm (Fin (m + 1)), IsConjugateBy π f g

@[grind =] theorem isConjugate_iff {f g : (Fin m → X) → X} :
    IsConjugate f g ↔ ∃ π : Equiv.Perm (Fin (m + 1)), IsConjugateBy π f g := Iff.rfl

/-- Parastrophic conjugacy is reflexive. -/
theorem IsConjugate.refl (f : (Fin m → X) → X) : IsConjugate f f := ⟨1, IsConjugateBy.refl f⟩

/-- Parastrophic conjugacy is symmetric. -/
theorem IsConjugate.symm {f g : (Fin m → X) → X} (h : IsConjugate f g) : IsConjugate g f :=
  let ⟨π, hπ⟩ := h; ⟨π⁻¹, hπ.symm⟩

/-- Parastrophic conjugacy is transitive. -/
theorem IsConjugate.trans {f g h : (Fin m → X) → X}
    (h₁ : IsConjugate f g) (h₂ : IsConjugate g h) : IsConjugate f h :=
  let ⟨π₁, hπ₁⟩ := h₁; let ⟨π₂, hπ₂⟩ := h₂; ⟨π₁ * π₂, hπ₁.trans hπ₂⟩

/-- Parastrophic conjugacy preserves and reflects `IsQuasigroup`. -/
theorem IsConjugate.isQuasigroup_iff {f g : (Fin m → X) → X} (h : IsConjugate f g) :
    IsQuasigroup f ↔ IsQuasigroup g :=
  let ⟨_, hπ⟩ := h; hπ.isQuasigroup_iff

/-- Restrict a permutation `π : Equiv.Perm (Fin (m + 1))` fixing `Fin.last m` to a permutation
of `Fin m`. -/
def restrictLastPerm (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(π i.castSucc).val, Fin.val_lt_last fun h ↦
    Fin.castSucc_ne_last i (π.injective (h.trans hπ.symm))⟩
  invFun i := ⟨(π.symm i.castSucc).val, Fin.val_lt_last fun h ↦
    Fin.castSucc_ne_last i (π.symm.injective (h.trans (π.symm_apply_eq.mpr hπ.symm).symm))⟩
  left_inv i := Fin.ext <| by
    have hcs : ∀ (x : Fin (m + 1)) (hx : x.val < m), Fin.castSucc ⟨x.val, hx⟩ = x :=
      fun _ _ ↦ Fin.ext rfl
    dsimp only; rw [hcs, π.symm_apply_apply]; rfl
  right_inv i := Fin.ext <| by
    have hcs : ∀ (x : Fin (m + 1)) (hx : x.val < m), Fin.castSucc ⟨x.val, hx⟩ = x :=
      fun _ _ ↦ Fin.ext rfl
    dsimp only; rw [hcs, π.apply_symm_apply]; rfl

@[simp] theorem castSucc_restrictLastPerm (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π (Fin.last m) = Fin.last m) (i : Fin m) :
    (restrictLastPerm π hπ i).castSucc = π i.castSucc := Fin.ext rfl

@[simp] theorem castSucc_restrictLastPerm_symm (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π (Fin.last m) = Fin.last m) (i : Fin m) :
    ((restrictLastPerm π hπ).symm i).castSucc = π.symm i.castSucc := Fin.ext rfl

/-- The parastrophic conjugate of an `m`-ary operation `f` along a permutation `π` fixing
`Fin.last m`. -/
@[expose] def conjFixedLast (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π (Fin.last m) = Fin.last m) (f : (Fin m → X) → X) : (Fin m → X) → X :=
  fun b ↦ f (fun i ↦ b ((restrictLastPerm π hπ).symm i))

@[simp, grind =] theorem conjFixedLast_apply (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π (Fin.last m) = Fin.last m) (f : (Fin m → X) → X) (b : Fin m → X) :
    conjFixedLast π hπ f b = f (fun i ↦ b ((restrictLastPerm π hπ).symm i)) := rfl

/-- `conjFixedLast π hπ f` is the `π`-parastrophic conjugate of `f`. -/
theorem isConjugateBy_conjFixedLast (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π (Fin.last m) = Fin.last m) (f : (Fin m → X) → X) :
    IsConjugateBy π f (conjFixedLast π hπ f) := by
  intro a
  have harg : (fun i : Fin m ↦ a (π ((restrictLastPerm π hπ).symm i).castSucc)) =
      fun i : Fin m ↦ a i.castSucc := funext fun i ↦ by
    rw [castSucc_restrictLastPerm_symm, π.apply_symm_apply]
  simp only [conjFixedLast_apply, harg, hπ]

/-- The `π`-parastrophic conjugate of a multiary quasigroup `f` for an arbitrary permutation
`π : Equiv.Perm (Fin (m + 1))`. -/
noncomputable def quasigroupConj {f : (Fin m → X) → X}
    (hf : IsQuasigroup f) (π : Equiv.Perm (Fin (m + 1))) : (Fin m → X) → X :=
  if hπ : π (Fin.last m) = Fin.last m then
    conjFixedLast π hπ f
  else
    let i₀ : Fin m := (π (Fin.last m)).castLT (Fin.val_lt_last hπ)
    have hπ_inv : π.symm (Fin.last m) ≠ Fin.last m := fun h ↦
      hπ (π.symm_apply_eq.mp h).symm
    let r₀ : Fin m := (π.symm (Fin.last m)).castLT (Fin.val_lt_last hπ_inv)
    fun b ↦
      let c : Fin m → X := fun i ↦
        if hi : i = i₀ then b r₀
        else b ((π.symm i.castSucc).castLT (Fin.val_lt_last fun heq ↦
          hi (Fin.castSucc_inj.mp ((π.symm_apply_eq.mp heq).trans (Fin.ext rfl)))))
      hf.solve i₀ c (b r₀)

/-- `quasigroupConj hf π` satisfies `IsConjugateBy π f (quasigroupConj hf π)`. -/
theorem isConjugateBy_quasigroupConj {f : (Fin m → X) → X}
    (hf : IsQuasigroup f) (π : Equiv.Perm (Fin (m + 1))) :
    IsConjugateBy π f (quasigroupConj hf π) := by
  by_cases hπ : π (Fin.last m) = Fin.last m
  · simp only [quasigroupConj, dite_eq_left hπ]
    exact isConjugateBy_conjFixedLast π hπ f
  · simp only [quasigroupConj, dite_eq_right hπ]
    intro a
    dsimp only
    let i₀ : Fin m := (π (Fin.last m)).castLT (Fin.val_lt_last hπ)
    have hπ_inv : π.symm (Fin.last m) ≠ Fin.last m := fun h ↦
      hπ (π.symm_apply_eq.mp h).symm
    let r₀ : Fin m := (π.symm (Fin.last m)).castLT (Fin.val_lt_last hπ_inv)
    have hi₀ : i₀.castSucc = π (Fin.last m) := Fin.ext rfl
    have hr₀ : r₀.castSucc = π.symm (Fin.last m) := Fin.ext rfl
    have hbr₀ : a (π r₀.castSucc) = a (Fin.last m) := by rw [hr₀, π.apply_symm_apply]
    let c : Fin m → X := fun i ↦
      if hi : i = i₀ then a (π r₀.castSucc)
      else a (π ((π.symm i.castSucc).castLT (Fin.val_lt_last fun heq ↦
        hi (Fin.castSucc_inj.mp ((π.symm_apply_eq.mp heq).trans (Fin.ext rfl))))).castSucc)
    have hupd : Function.update c i₀ (a (π (Fin.last m))) = fun i : Fin m ↦ a i.castSucc := by
      ext i
      by_cases hi : i = i₀
      · subst hi; rw [Function.update_self, hi₀]
      · rw [Function.update_of_ne hi]
        change (if h : i = i₀ then _ else _) = a i.castSucc
        rw [dite_eq_right hi]
        have hcs : ∀ (x : Fin (m + 1)) (hx : x.val < m), (x.castLT hx).castSucc = x :=
          fun _ _ ↦ Fin.ext rfl
        rw [hcs, π.apply_symm_apply]
    change hf.solve i₀ c (a (π r₀.castSucc)) = a (π (Fin.last m)) ↔
      f (fun i : Fin m ↦ a i.castSucc) = a (Fin.last m)
    rw [hf.solve_eq_iff, hupd, hbr₀]

/-- Every parastrophic conjugate `quasigroupConj hf π` of a multiary quasigroup `f` is again a
multiary quasigroup. -/
theorem isQuasigroup_quasigroupConj {f : (Fin m → X) → X}
    (hf : IsQuasigroup f) (π : Equiv.Perm (Fin (m + 1))) :
    IsQuasigroup (quasigroupConj hf π) :=
  (isConjugateBy_quasigroupConj hf π).isQuasigroup_iff.mp hf

/-- Any operation `g` satisfying `IsConjugateBy π f g` coincides with `quasigroupConj hf π`. -/
theorem quasigroupConj_eq_of_isConjugateBy {f g : (Fin m → X) → X}
    (hf : IsQuasigroup f) {π : Equiv.Perm (Fin (m + 1))} (h : IsConjugateBy π f g) :
    quasigroupConj hf π = g :=
  (isConjugateBy_quasigroupConj hf π).eq h

@[simp] theorem quasigroupConj_one {f : (Fin m → X) → X} (hf : IsQuasigroup f) :
    quasigroupConj hf 1 = f :=
  quasigroupConj_eq_of_isConjugateBy hf (IsConjugateBy.refl f)

/-- Multiplicativity law of `quasigroupConj`. -/
theorem quasigroupConj_mul {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (π₁ π₂ : Equiv.Perm (Fin (m + 1))) :
    quasigroupConj hf (π₁ * π₂) =
      quasigroupConj (isQuasigroup_quasigroupConj hf π₁) π₂ :=
  quasigroupConj_eq_of_isConjugateBy hf
    ((isConjugateBy_quasigroupConj hf π₁).trans
      (isConjugateBy_quasigroupConj (isQuasigroup_quasigroupConj hf π₁) π₂))

/-- Swapping input coordinate `i` with the output coordinate `Fin.last m` gives the `i`-th
coordinate solution map `hf.solve i c (c i)`. -/
theorem quasigroupConj_swap_last {f : (Fin m → X) → X} (hf : IsQuasigroup f)
    (i : Fin m) (c : Fin m → X) :
    quasigroupConj hf (Equiv.swap i.castSucc (Fin.last m)) c = hf.solve i c (c i) := by
  have hconj :
      IsConjugateBy (Equiv.swap i.castSucc (Fin.last m)) f (fun b ↦ hf.solve i b (b i)) := by
    intro a
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hf.solve_eq_iff]
    have hupd :
        Function.update (fun j : Fin m ↦ a (Equiv.swap i.castSucc (Fin.last m) j.castSucc)) i
          (a i.castSucc) = fun j : Fin m ↦ a j.castSucc := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj,
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hj) (Fin.castSucc_ne_last j)]
    rw [hupd]
  exact congrFun (quasigroupConj_eq_of_isConjugateBy hf hconj) c

/-- For binary quasigroups `f : (Fin 2 → X) → X`, `quasigroupConj hf π` corresponds under
`quasigroupEquivLatinSquare` to `LatinSquare.parastrophy π⁻¹`. -/
theorem quasigroupConj_finTwo_eq_parastrophy {f : (Fin 2 → X) → X}
    (hf : IsQuasigroup f) (π : Equiv.Perm (Fin 3)) :
    quasigroupEquivLatinSquare ⟨quasigroupConj hf π, isQuasigroup_quasigroupConj hf π⟩ =
      (quasigroupEquivLatinSquare ⟨f, hf⟩).parastrophy π⁻¹ := by
  let L : LatinSquare X := quasigroupEquivLatinSquare ⟨f, hf⟩
  have hconj : IsConjugateBy π f (ofBinary (L.parastrophy π⁻¹)) := by
    intro a
    change (L.parastrophy π⁻¹) (a (π 0)) (a (π 1)) = a (π 2) ↔
      f (fun i : Fin 2 ↦ a i.castSucc) = a 2
    rw [LatinSquare.parastrophy_apply_eq_iff]
    have hvec : ∀ k : Fin 3, ![a (π 0), a (π 1), a (π 2)] k = a (π k) := fun k ↦ by
      fin_cases k <;> rfl
    simp only [hvec, Equiv.Perm.inv_def, π.apply_symm_apply]
    dsimp only [L]
    rw [quasigroupEquivLatinSquare_apply]
    have h01 : ![a 0, a 1] = (fun i : Fin 2 ↦ a i.castSucc) := by ext i; fin_cases i <;> rfl
    rw [h01]
  have heq : quasigroupConj hf π = ofBinary (L.parastrophy π⁻¹) :=
    quasigroupConj_eq_of_isConjugateBy hf hconj
  ext x y
  rw [quasigroupEquivLatinSquare_apply]
  dsimp only
  rw [heq, ofBinary_apply]; rfl

end Conjugates

/-! ### Separating ternary witnesses on `ZMod 3` -/

section Witnesses

private lemma zmodThree_add_self_self (a : ZMod 3) : a + a + a = 0 := by fin_cases a <;> rfl

private lemma zmodThree_mul_two_invol (x : ZMod 3) : 2 * (2 * x) = x := by fin_cases x <;> rfl

/-- Witness `f₁(x, y, z) = x + y + 2z` on `ZMod 3` is a `3`-ary quasigroup. -/
theorem isQuasigroup_zmodThreeTwist :
    IsQuasigroup (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + 2 * a 2) := by
  rw [isQuasigroup_finThree_iff]
  refine ⟨fun j k ↦ ?_, fun i k ↦ ?_, fun i j ↦ ?_⟩
  · refine ⟨fun x₁ x₂ h ↦ add_right_cancel (add_right_cancel h), fun z ↦ ⟨z - j - 2 * k, ?_⟩⟩
    change z - j - 2 * k + j + 2 * k = z
    rw [add_right_comm (z - j - 2 * k) j (2 * k), sub_add_cancel, sub_add_cancel]
  · refine ⟨fun x₁ x₂ h ↦ add_left_cancel (add_right_cancel h), fun z ↦ ⟨z - i - 2 * k, ?_⟩⟩
    change i + (z - i - 2 * k) + 2 * k = z
    rw [add_comm i, add_right_comm (z - i - 2 * k) i (2 * k), sub_add_cancel, sub_add_cancel]
  · refine ⟨fun x₁ x₂ h ↦ ?_, fun z ↦ ⟨2 * (z - (i + j)), ?_⟩⟩
    · have h' : 2 * x₁ = 2 * x₂ := add_left_cancel h
      have h'' := congrArg (2 * ·) h'
      rwa [zmodThree_mul_two_invol, zmodThree_mul_two_invol] at h''
    · change i + j + 2 * (2 * (z - (i + j))) = z
      rw [zmodThree_mul_two_invol, add_sub_cancel]

/-- Every element of `ZMod 3` is a `0`-th coordinate identity for `x + y + 2z`. -/
theorem identityCoordSet_zmodThreeTwist_zero :
    identityCoordSet (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + 2 * a 2) 0 = Set.univ := by
  ext e
  simp only [mem_identityCoordSet_iff, Set.mem_univ, iff_true, finThree_update_zero]
  intro x
  fin_cases e <;> fin_cases x <;> rfl

/-- Every element of `ZMod 3` is a `1`-st coordinate identity for `x + y + 2z`. -/
theorem identityCoordSet_zmodThreeTwist_one :
    identityCoordSet (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + 2 * a 2) 1 = Set.univ := by
  ext e
  simp only [mem_identityCoordSet_iff, Set.mem_univ, iff_true, finThree_update_one]
  intro x
  fin_cases e <;> fin_cases x <;> rfl

/-- No element of `ZMod 3` is a `2`-nd coordinate identity for `x + y + 2z`. -/
theorem identityCoordSet_zmodThreeTwist_two :
    identityCoordSet (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + 2 * a 2) 2 = ∅ := by
  ext e
  simp only [mem_identityCoordSet_iff, Set.mem_empty_iff_false, iff_false, finThree_update_two]
  intro he
  have h := he (e + 1)
  revert h
  fin_cases e <;> decide

/-- The twisted ternary quasigroup `x + y + 2z` on `ZMod 3` has no two-sided identity. -/
theorem identitySet_zmodThreeTwist_eq_empty :
    identitySet (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + 2 * a 2) = ∅ :=
  Set.eq_empty_of_subset_empty
    ((Set.iInter_subset _ 2).trans_eq identityCoordSet_zmodThreeTwist_two)

/-- `x + y + 2z` is isotopic to `x + y + z` on `ZMod 3`. -/
theorem isIsotopic_zmodThreeTwist_zmodThreeAdd :
    IsIsotopic (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + 2 * a 2)
      (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2) := by
  let mulTwo : Equiv.Perm (ZMod 3) :=
    ⟨(2 * ·), (2 * ·), zmodThree_mul_two_invol, zmodThree_mul_two_invol⟩
  exact ⟨⟨![Equiv.refl _, Equiv.refl _, mulTwo], Equiv.refl _, fun _ ↦ rfl⟩⟩

/-- `x + y + 2z` is not isomorphic to `x + y + z` on `ZMod 3` (since `x + y + z` has an
identity element whereas `x + y + 2z` does not). -/
theorem not_isIsomorphic_zmodThreeTwist_zmodThreeAdd :
    ¬ IsIsomorphic (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + 2 * a 2)
      (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2) := by
  rintro ⟨φ⟩
  have h0 : φ.symm 0 ∈ identitySet (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + 2 * a 2) := by
    rw [mem_identitySet_iff]
    intro i x
    apply φ.toEquiv.injective
    change φ _ = φ x
    have hmap := φ.map_apply (Function.update (fun _ : Fin 3 ↦ φ.symm 0) i x)
    have hcomp :
        (φ ∘ Function.update (fun _ : Fin 3 ↦ φ.symm 0) i x) =
          Function.update (fun _ : Fin 3 ↦ (0 : ZMod 3)) i (φ x) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [Function.comp_apply, Function.update_of_ne hj]
        exact φ.toEquiv.apply_symm_apply 0
    rw [hmap, hcomp]
    fin_cases i <;> simp
  rw [identitySet_zmodThreeTwist_eq_empty] at h0
  exact h0

/-- Positive witness: `f₂(x, y, z) = x + y + z` on `ZMod 3` is a `3`-ary quasigroup. -/
theorem isQuasigroup_zmodThreeAdd :
    IsQuasigroup (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2) := by
  rw [isQuasigroup_finThree_iff]
  refine ⟨fun j k ↦ ?_, fun i k ↦ ?_, fun i j ↦ ?_⟩
  · refine ⟨fun x₁ x₂ h ↦ add_right_cancel (add_right_cancel h), fun z ↦ ⟨z - j - k, ?_⟩⟩
    change z - j - k + j + k = z
    rw [add_right_comm (z - j - k) j k, sub_add_cancel, sub_add_cancel]
  · refine ⟨fun x₁ x₂ h ↦ add_left_cancel (add_right_cancel h), fun z ↦ ⟨z - i - k, ?_⟩⟩
    change i + (z - i - k) + k = z
    rw [add_comm i, add_right_comm (z - i - k) i k, sub_add_cancel, sub_add_cancel]
  · refine ⟨fun x₁ x₂ h ↦ add_left_cancel h, fun z ↦ ⟨z - i - j, ?_⟩⟩
    change i + j + (z - i - j) = z; rw [sub_sub, add_sub_cancel]

/-- The two-sided identity set of `x + y + z` on `ZMod 3` is `{0}`. -/
theorem identitySet_zmodThreeAdd :
    identitySet (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2) = {0} := by
  ext e
  simp only [mem_identitySet_iff, Set.mem_singleton_iff]
  constructor
  · intro he
    have h0 := he 0 0
    rw [finThree_update_zero] at h0
    exact (by decide : ∀ x : ZMod 3, ![0, x, x] 0 + ![0, x, x] 1 + ![0, x, x] 2 = 0 → x = 0) e h0
  · rintro rfl i x
    fin_cases i <;> simp

/-- Positive witness: `x + y + z` on `ZMod 3` is a multiary monoid with identity `0`. -/
theorem isMonoid_zmodThreeAdd :
    IsMonoid (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2) :=
  ⟨0, identitySet_zmodThreeAdd.symm ▸ Set.mem_singleton 0⟩

/-- In `x + y + z` on `ZMod 3`, every element `a` is its own unique inverse (`invSet = {a}`). -/
theorem invSet_zmodThreeAdd (a : ZMod 3) :
    invSet (fun x : Fin 3 → ZMod 3 ↦ x 0 + x 1 + x 2) a = {a} := by
  ext b
  simp only [mem_invSet_iff, identitySet_zmodThreeAdd, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hb
    have h0 := hb 0
    rw [finThree_update_zero] at h0
    exact (by decide : ∀ x y : ZMod 3,
      ![y, x, x] 0 + ![y, x, x] 1 + ![y, x, x] 2 = 0 → y = x) a b h0
  · rintro rfl i
    fin_cases i <;> simp [zmodThree_add_self_self]

/-- Positive witness: `x + y + z` on `ZMod 3` has unique inverses. -/
theorem hasUniqueInverses_zmodThreeAdd :
    HasUniqueInverses (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2) :=
  ⟨isMonoid_zmodThreeAdd, fun a ↦ ⟨a, by simp [invSet_zmodThreeAdd],
    fun b hb ↦ by simpa [invSet_zmodThreeAdd] using hb⟩⟩

/-- Separating ternary operation `f₃` on `ZMod 3` with two distinct two-sided identities `0`
and `1` (and not a quasigroup). -/
@[expose] def zmodThreeTwoIdOp (a : Fin 3 → ZMod 3) : ZMod 3 :=
  if a 1 = a 2 ∧ (a 1 = 0 ∨ a 1 = 1) then a 0
  else if a 0 = a 2 ∧ (a 0 = 0 ∨ a 0 = 1) then a 1
  else if a 0 = a 1 ∧ (a 0 = 0 ∨ a 0 = 1) then a 2
  else 0

/-- The two-sided identity set of `zmodThreeTwoIdOp` is `{0, 1}`. -/
theorem identitySet_zmodThreeTwoIdOp :
    identitySet zmodThreeTwoIdOp = ({0, 1} : Set (ZMod 3)) := by
  ext e
  simp only [mem_identitySet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro he
    have h := he 0 1
    rw [finThree_update_zero] at h
    exact (by decide : ∀ x : ZMod 3, zmodThreeTwoIdOp ![1, x, x] = 1 → x = 0 ∨ x = 1) e h
  · rintro (rfl | rfl) i x <;>
      match i with
      | 0 => rw [finThree_update_zero]; fin_cases x <;> rfl
      | 1 => rw [finThree_update_one]; fin_cases x <;> rfl
      | 2 => rw [finThree_update_two]; fin_cases x <;> rfl

/-- `zmodThreeTwoIdOp` is a ternary monoid. -/
theorem isMonoid_zmodThreeTwoIdOp : IsMonoid zmodThreeTwoIdOp :=
  ⟨0, identitySet_zmodThreeTwoIdOp.symm ▸ Set.mem_insert 0 _⟩

/-- `zmodThreeTwoIdOp` fails `HasUniqueInverses` (having two distinct identities `0` and `1`). -/
theorem not_hasUniqueInverses_zmodThreeTwoIdOp : ¬ HasUniqueInverses zmodThreeTwoIdOp := by
  intro h
  have h01 : (0 : ZMod 3) = 1 :=
    h.subsingleton_identitySet
      (identitySet_zmodThreeTwoIdOp.symm ▸ Set.mem_insert 0 _)
      (identitySet_zmodThreeTwoIdOp.symm ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
  revert h01; decide

/-- `zmodThreeTwoIdOp` is not a `3`-ary quasigroup. -/
theorem not_isQuasigroup_zmodThreeTwoIdOp : ¬ IsQuasigroup zmodThreeTwoIdOp := by
  intro h
  have h01 : (0 : ZMod 3) = 1 := (isQuasigroup_iff.mp h 2 ![2, 2, 0]).injective (by decide)
  revert h01; decide

/-- The two-sided identity set of `f₄(x, y, z) = x + y + z - x * y * z` on `ZMod 3` is `{0}`. -/
theorem identitySet_zmodThreeCubic :
    identitySet (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2 - a 0 * a 1 * a 2) = {0} := by
  ext e
  simp only [mem_identitySet_iff, Set.mem_singleton_iff]
  constructor
  · intro he
    have h := he 0 e
    rw [finThree_update_zero] at h
    exact (by decide : ∀ x : ZMod 3,
      ![x, x, x] 0 + ![x, x, x] 1 + ![x, x, x] 2 -
        ![x, x, x] 0 * ![x, x, x] 1 * ![x, x, x] 2 = x → x = 0) e h
  · rintro rfl i x
    match i with
    | 0 => rw [finThree_update_zero]; fin_cases x <;> rfl
    | 1 => rw [finThree_update_one]; fin_cases x <;> rfl
    | 2 => rw [finThree_update_two]; fin_cases x <;> rfl

/-- `f₄(x, y, z) = x + y + z - x * y * z` on `ZMod 3` is a ternary monoid. -/
theorem isMonoid_zmodThreeCubic :
    IsMonoid (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2 - a 0 * a 1 * a 2) :=
  ⟨0, identitySet_zmodThreeCubic.symm ▸ Set.mem_singleton 0⟩

/-- `f₄(x, y, z) = x + y + z - x * y * z` on `ZMod 3` is not a `3`-ary quasigroup. -/
theorem not_isQuasigroup_zmodThreeCubic :
    ¬ IsQuasigroup (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2 - a 0 * a 1 * a 2) := by
  intro h
  have h01 : (0 : ZMod 3) = 1 := (isQuasigroup_iff.mp h 2 ![1, 1, 0]).injective (by decide)
  revert h01; decide

/-- In `f₄(x, y, z) = x + y + z - x * y * z` on `ZMod 3`, the element `1` has no inverse. -/
theorem invSet_zmodThreeCubic_one_eq_empty :
    invSet (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2 - a 0 * a 1 * a 2) 1 = ∅ := by
  ext b
  simp only [mem_invSet_iff, identitySet_zmodThreeCubic, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_empty_iff_false, iff_false]
  intro hb
  have h2 := hb 2
  rw [finThree_update_two] at h2
  revert h2
  fin_cases b <;> decide

/-- `f₄(x, y, z) = x + y + z - x * y * z` on `ZMod 3` admits no `(2 3)`-conjugate. -/
theorem not_exists_isConjugateBy_zmodThreeCubic :
    ¬ ∃ g : (Fin 3 → ZMod 3) → ZMod 3,
      IsConjugateBy (Equiv.swap (2 : Fin 4) 3)
        (fun a : Fin 3 → ZMod 3 ↦ a 0 + a 1 + a 2 - a 0 * a 1 * a 2) g := by
  rintro ⟨g, hg⟩
  have h0 : g ![1, 1, 2] = 0 := by
    have ha := (hg ![1, 1, 0, 2]).mpr (by decide)
    have harg : (fun i : Fin 3 ↦ (![1, 1, 0, 2] : Fin 4 → ZMod 3)
        (Equiv.swap (2 : Fin 4) 3 i.castSucc)) = ![1, 1, 2] := by
      ext i; fin_cases i <;> decide
    rw [harg] at ha
    exact ha
  have h1 : g ![1, 1, 2] = 1 := by
    have ha := (hg ![1, 1, 1, 2]).mpr (by decide)
    have harg : (fun i : Fin 3 ↦ (![1, 1, 1, 2] : Fin 4 → ZMod 3)
        (Equiv.swap (2 : Fin 4) 3 i.castSucc)) = ![1, 1, 2] := by
      ext i; fin_cases i <;> decide
    rw [harg] at ha
    exact ha
  have h01 : (0 : ZMod 3) = 1 := h0.symm.trans h1
  revert h01; decide

/-- Negative witness: the projection `f₀(x, y, z) = x` on `ZMod 3` is not a `3`-ary quasigroup. -/
theorem not_isQuasigroup_zmodThreeProj :
    ¬ IsQuasigroup (fun a : Fin 3 → ZMod 3 ↦ a 0) := by
  intro h
  have h01 : (0 : ZMod 3) = 1 := (isQuasigroup_iff.mp h 1 (fun _ ↦ 0)).injective rfl
  revert h01; decide

/-- Negative witness: the projection `f₀(x, y, z) = x` on `ZMod 3` is not a multiary monoid. -/
theorem not_isMonoid_zmodThreeProj :
    ¬ IsMonoid (fun a : Fin 3 → ZMod 3 ↦ a 0) := by
  rintro ⟨e, he⟩
  have h0 : e = 0 := by simpa [Function.update_of_ne] using mem_identitySet_iff.mp he 1 0
  have h1 : e = 1 := by simpa [Function.update_of_ne] using mem_identitySet_iff.mp he 1 1
  have h01 : (0 : ZMod 3) = 1 := h0.symm.trans h1; revert h01; decide

example : Nontrivial {f : (Fin 3 → ZMod 3) → ZMod 3 // IsQuasigroup f} := by
  refine ⟨⟨⟨fun a ↦ a 0 + a 1 + a 2, isQuasigroup_zmodThreeAdd⟩,
    ⟨fun a ↦ a 0 + a 1 + a 2 + 1, ?_⟩, fun h ↦ ?_⟩⟩
  · rw [isQuasigroup_finThree_iff]
    have hadd := isQuasigroup_finThree_iff.mp isQuasigroup_zmodThreeAdd
    exact ⟨fun j k ↦ (Equiv.addRight (1 : ZMod 3)).bijective.comp (hadd.1 j k),
      fun i k ↦ (Equiv.addRight (1 : ZMod 3)).bijective.comp (hadd.2.1 i k),
      fun i j ↦ (Equiv.addRight (1 : ZMod 3)).bijective.comp (hadd.2.2 i j)⟩
  · have h0 := congrFun (congrArg Subtype.val h) 0
    simp at h0

end Witnesses
end MultiaryOp

end PaperLib
