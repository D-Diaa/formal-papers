module

public import PaperLib.Algebra.Divisibility.Lcm
public import TauCeti.GroupTheory.Coxeter.Artin
public import TauCeti.GroupTheory.Coxeter.BraidEquivalence

import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# Artin–Tits Positive Braid Monoids: Quotient Construction, Universal Property, and Word Length

This module constructs the Artin–Tits positive braid monoid $B^+(M)$ associated with an arbitrary
Coxeter matrix $M$ directly as the quotient of finite words over the index set by braid equivalence
`CoxeterSystem.BraidEquivalent`, develops its universal property (`ArtinMonoid.lift` and
`ArtinMonoid.hom_ext`), additive positive word length (`ArtinMonoid.wordLen`) and absence of
nontrivial one-sided units, and establishes the canonical projections `ArtinMonoid.toArtinGroup`
and `ArtinMonoid.toCoxeterGroup` together with generator injectivity.

## Main declarations

- `TauCeti.coxeter_alternatingWord_eq_monoid_alternatingWord`,
  `TauCeti.prod_map_braidWord_eq_iff_alternatingProd`: bridge between `CoxeterSystem.braidWord`
  and `Monoid.alternatingProd`.
- `TauCeti.artinMonoidSetoid`, `TauCeti.ArtinMonoid`, `TauCeti.ArtinMonoid.ofWord`,
  `TauCeti.ArtinMonoid.gen`: the braid-equivalence setoid on words, the Artin–Tits positive braid
  monoid $B^+(M)$, word projection, and standard positive braid generators.
- `TauCeti.ArtinMonoid.prod_map_gen_braidWord`, `TauCeti.ArtinMonoid.alternatingProd_gen_eq`,
  `TauCeti.ArtinMonoid.lift`, `TauCeti.ArtinMonoid.hom_ext`,
  `TauCeti.ArtinMonoid.existsUnique_lift`: homogeneous braid relations in both `braidWord` and
  `Monoid.alternatingProd` forms, universal lifting property, and homomorphism extensionality.
- `TauCeti.ArtinMonoid.wordLen`, `TauCeti.ArtinMonoid.hasNoNontrivialUnit`,
  `TauCeti.ArtinMonoid.wordLength_gen`: additive positive word length, absence of nontrivial
  one-sided units, and agreement with `Monoid.wordLength`.
- `TauCeti.ArtinMonoid.toArtinGroup`, `TauCeti.ArtinMonoid.toCoxeterGroup`,
  `TauCeti.ArtinMonoid.gen_injective`, `TauCeti.ArtinMonoid.isGeneratingFamily_gen`: canonical
  homomorphisms to the Artin–Tits group and Coxeter group, injectivity of standard generators, and
  generating-family structure.
-/

@[expose] public section

namespace TauCeti

section AlternatingBridge

variable {B N : Type*} [Monoid N]

/-- Mathlib's `CoxeterSystem.alternatingWord i j n` (ending in `j`) agrees with
`Monoid.alternatingWord i j n` (starting with `i`) when `n` is even, and with
`Monoid.alternatingWord j i n` (starting with `j`) when `n` is odd. -/
theorem coxeter_alternatingWord_eq_monoid_alternatingWord (i j : B) (n : ℕ) :
    CoxeterSystem.alternatingWord i j n =
      if Even n then Monoid.alternatingWord i j n else Monoid.alternatingWord j i n := by
  induction n generalizing i j with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ', ih]
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]

/-- Evaluating `CoxeterSystem.alternatingWord i j n` along a family `f : B → N` into a monoid `N`
produces `Monoid.alternatingProd (f i) (f j) n` when `n` is even and
`Monoid.alternatingProd (f j) (f i) n` when `n` is odd. -/
theorem prod_map_alternatingWord_eq_alternatingProd (f : B → N) (i j : B) (n : ℕ) :
    ((CoxeterSystem.alternatingWord i j n).map f).prod =
      if Even n then Monoid.alternatingProd (f i) (f j) n
      else Monoid.alternatingProd (f j) (f i) n := by
  rw [coxeter_alternatingWord_eq_monoid_alternatingWord i j n]
  by_cases hn : Even n <;> simp [hn]

/-- Equality of the two mapped `CoxeterSystem.alternatingWord` products of length `n` on `i` and
`j` is equivalent to equality of the two `Monoid.alternatingProd` expressions of length `n` on
`f i` and `f j`. -/
theorem prod_map_alternatingWord_eq_iff_alternatingProd (f : B → N) (i j : B) (n : ℕ) :
    ((CoxeterSystem.alternatingWord i j n).map f).prod =
        ((CoxeterSystem.alternatingWord j i n).map f).prod ↔
      Monoid.alternatingProd (f i) (f j) n = Monoid.alternatingProd (f j) (f i) n := by
  rw [prod_map_alternatingWord_eq_alternatingProd f i j n,
    prod_map_alternatingWord_eq_alternatingProd f j i n]
  by_cases hn : Even n <;> simp [hn, eq_comm]

/-- For any Coxeter matrix `M`, a family `f : B → N` satisfies the braid relation on `(i, j)` in
terms of `CoxeterSystem.braidWord` if and only if it satisfies the homogeneous alternating-product
relation of length `M i j` in terms of `Monoid.alternatingProd`. -/
theorem prod_map_braidWord_eq_iff_alternatingProd (M : CoxeterMatrix B) (f : B → N) (i j : B) :
    ((CoxeterSystem.braidWord M i j).map f).prod =
        ((CoxeterSystem.braidWord M j i).map f).prod ↔
      Monoid.alternatingProd (f i) (f j) (M i j) =
        Monoid.alternatingProd (f j) (f i) (M i j) := by
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric j i]
  exact prod_map_alternatingWord_eq_iff_alternatingProd f i j (M i j)

end AlternatingBridge

section QuotientAndMonoid

variable {B : Type*}

/-- The setoid on finite words `List B` induced by `CoxeterSystem.BraidEquivalent M`. -/
def artinMonoidSetoid (M : CoxeterMatrix B) : Setoid (List B) where
  r := CoxeterSystem.BraidEquivalent M
  iseqv := ⟨CoxeterSystem.BraidEquivalent.refl, CoxeterSystem.BraidEquivalent.symm,
    CoxeterSystem.BraidEquivalent.trans⟩

/-- Definitional expansion of `artinMonoidSetoid M`. -/
theorem artinMonoidSetoid_def (M : CoxeterMatrix B) :
    artinMonoidSetoid M = ⟨CoxeterSystem.BraidEquivalent M,
      ⟨CoxeterSystem.BraidEquivalent.refl, CoxeterSystem.BraidEquivalent.symm,
        CoxeterSystem.BraidEquivalent.trans⟩⟩ := rfl

/-- The relation underlying `artinMonoidSetoid M` is `CoxeterSystem.BraidEquivalent M`. -/
theorem artinMonoidSetoid_rel (M : CoxeterMatrix B) (u v : List B) :
    (artinMonoidSetoid M).r u v ↔ CoxeterSystem.BraidEquivalent M u v := Iff.rfl

/-- The Artin–Tits positive braid monoid $B^+(M)$ associated with a Coxeter matrix $M$, defined as
the quotient of finite words over $B$ by `CoxeterSystem.BraidEquivalent M`. -/
def ArtinMonoid (M : CoxeterMatrix B) : Type _ := Quotient (artinMonoidSetoid M)

namespace ArtinMonoid

/-- The positive braid in `ArtinMonoid M` represented by a word `w : List B`. -/
def ofWord (M : CoxeterMatrix B) (w : List B) : ArtinMonoid M :=
  Quotient.mk (artinMonoidSetoid M) w

/-- Definitional formula for `ofWord M w` as `Quotient.mk (artinMonoidSetoid M) w`. -/
theorem ofWord_def (M : CoxeterMatrix B) (w : List B) :
    ofWord M w = Quotient.mk (artinMonoidSetoid M) w := rfl

/-- Two words represent the same element of `ArtinMonoid M` if and only if they are connected by
braid moves (`CoxeterSystem.BraidEquivalent M`). -/
@[simp, grind =]
theorem ofWord_eq_iff {M : CoxeterMatrix B} {u v : List B} :
    ofWord M u = ofWord M v ↔ CoxeterSystem.BraidEquivalent M u v := Quotient.eq

/-- Every element of `ArtinMonoid M` is represented by at least one word in `List B`. -/
theorem ofWord_surjective (M : CoxeterMatrix B) : Function.Surjective (ofWord M) :=
  Quotient.mk_surjective

/-- The identity element `1` of `ArtinMonoid M`, represented by the empty word `[]`. -/
instance instOne (M : CoxeterMatrix B) : One (ArtinMonoid M) where
  one := ofWord M []

/-- Multiplication on `ArtinMonoid M` induced by word concatenation `List.append`. -/
instance instMul (M : CoxeterMatrix B) : Mul (ArtinMonoid M) where
  mul := Quotient.lift₂ (fun u v ↦ ofWord M (u ++ v))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (CoxeterSystem.BraidEquivalent.append h₁ h₂))

/-- The empty word represents the identity element `1` in `ArtinMonoid M`. -/
@[simp, grind =] theorem ofWord_nil (M : CoxeterMatrix B) : ofWord M [] = 1 := rfl

/-- Concatenating words corresponds to multiplication in `ArtinMonoid M`. -/
@[simp, grind =]
theorem ofWord_append (M : CoxeterMatrix B) (u v : List B) :
    ofWord M (u ++ v) = ofWord M u * ofWord M v := rfl

/-- Multiplicative monoid structure on the Artin–Tits positive braid monoid `ArtinMonoid M`. -/
instance instMonoid (M : CoxeterMatrix B) : Monoid (ArtinMonoid M) where
  mul_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact congrArg (ofWord M) (List.append_assoc _ _ _)
  one_mul a := by induction a using Quotient.ind; exact congrArg (ofWord M) (List.nil_append _)
  mul_one a := by induction a using Quotient.ind; exact congrArg (ofWord M) (List.append_nil _)

/-- `ArtinMonoid M` is inhabited by `1`. -/
instance instInhabited (M : CoxeterMatrix B) : Inhabited (ArtinMonoid M) := ⟨1⟩

/-- The $i$-th standard positive braid generator $\sigma_i^+$ of `ArtinMonoid M`, represented by
the singleton word `[i]`. -/
def gen (M : CoxeterMatrix B) (i : B) : ArtinMonoid M := ofWord M [i]

/-- Definitional formula for `gen M i` as `ofWord M [i]`. -/
theorem gen_def (M : CoxeterMatrix B) (i : B) : gen M i = ofWord M [i] := rfl

/-- The singleton word `[i]` represents the standard generator `gen M i`. -/
@[simp, grind =] theorem ofWord_singleton (M : CoxeterMatrix B) (i : B) :
    ofWord M [i] = gen M i := rfl

/-- Prepending `i` to a word `w` multiplies `ofWord M w` on the left by `gen M i`. -/
theorem ofWord_cons (M : CoxeterMatrix B) (i : B) (w : List B) :
    ofWord M (i :: w) = gen M i * ofWord M w := by
  rw [← List.singleton_append, ofWord_append, ofWord_singleton]

/-- Appending `i` to a word `w` multiplies `ofWord M w` on the right by `gen M i`. -/
theorem ofWord_concat (M : CoxeterMatrix B) (w : List B) (i : B) :
    ofWord M (w.concat i) = ofWord M w * gen M i := by
  rw [List.concat_eq_append, ofWord_append, ofWord_singleton]

/-- The product of the standard generators along a word `w : List B` equals `ofWord M w`. -/
@[simp, grind =]
theorem prod_map_gen (M : CoxeterMatrix B) (w : List B) : (w.map (gen M)).prod = ofWord M w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.map_cons, List.prod_cons, ih, ofWord_cons]

/-- A word `w` is a word representation of `x : ArtinMonoid M` over `gen M` iff `ofWord M w = x`. -/
theorem isWordRep_gen_iff {M : CoxeterMatrix B} {w : List B} {x : ArtinMonoid M} :
    Monoid.IsWordRep (gen M) w x ↔ ofWord M w = x := by
  rw [Monoid.isWordRep_iff, prod_map_gen]

/-- The standard generators `gen M` generate `ArtinMonoid M` as a submonoid. -/
@[simp, grind =]
theorem closure_range_gen (M : CoxeterMatrix B) :
    Submonoid.closure (Set.range (ArtinMonoid.gen M)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  exact (isWordRep_gen_iff.mpr rfl).mem_closure

/-- Induction principle on `ArtinMonoid M`: to prove a property for every positive braid, it
suffices to prove it for every standard generator and `1`, and show closure under multiplication. -/
theorem gen_induction_on {M : CoxeterMatrix B} {p : ArtinMonoid M → Prop} (x : ArtinMonoid M)
    (gen : ∀ i : B, p (ArtinMonoid.gen M i)) (one : p 1)
    (mul : ∀ x y : ArtinMonoid M, p x → p y → p (x * y)) : p x := by
  have hx : x ∈ Submonoid.closure (Set.range (ArtinMonoid.gen M)) :=
    (closure_range_gen M).symm ▸ Submonoid.mem_top x
  exact Submonoid.closure_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ gen i) one
    (fun a b _ _ ha hb ↦ mul a b ha hb) hx

/-- The two alternating braid words of length `M i j` in `i` and `j` represent the same element of
`ArtinMonoid M`. -/
theorem ofWord_braidWord_eq (M : CoxeterMatrix B) (i j : B) :
    ofWord M (CoxeterSystem.braidWord M i j) = ofWord M (CoxeterSystem.braidWord M j i) :=
  ofWord_eq_iff.mpr (CoxeterSystem.BraidEquivalent.braidWord i j)

/-- Defining braid relation of `ArtinMonoid M` in terms of `CoxeterSystem.braidWord`. -/
theorem prod_map_gen_braidWord (M : CoxeterMatrix B) (i j : B) :
    ((CoxeterSystem.braidWord M i j).map (gen M)).prod =
      ((CoxeterSystem.braidWord M j i).map (gen M)).prod := by
  rw [prod_map_gen, prod_map_gen, ofWord_braidWord_eq]

/-- Defining braid relation of `ArtinMonoid M` in terms of `Monoid.alternatingProd`:
$\Pi_{M_{i,j}}(\sigma_i^+, \sigma_j^+) = \Pi_{M_{i,j}}(\sigma_j^+, \sigma_i^+)$. -/
theorem alternatingProd_gen_eq (M : CoxeterMatrix B) (i j : B) :
    Monoid.alternatingProd (gen M i) (gen M j) (M i j) =
      Monoid.alternatingProd (gen M j) (gen M i) (M i j) :=
  (prod_map_braidWord_eq_iff_alternatingProd M (gen M) i j).mp (prod_map_gen_braidWord M i j)

/-- Two standard generators of `ArtinMonoid M` commute when `M i j = 2`. -/
theorem gen_mul_gen_comm {M : CoxeterMatrix B} {i j : B} (h : M i j = 2) :
    ArtinMonoid.gen M i * ArtinMonoid.gen M j = ArtinMonoid.gen M j * ArtinMonoid.gen M i := by
  have hb := alternatingProd_gen_eq M i j
  rwa [h, Monoid.alternatingProd_two, Monoid.alternatingProd_two] at hb

/-- Two standard generators of `ArtinMonoid M` satisfy the length-three braid relation when
`M i j = 3`. -/
theorem gen_braid {M : CoxeterMatrix B} {i j : B} (h : M i j = 3) :
    ArtinMonoid.gen M i * ArtinMonoid.gen M j * ArtinMonoid.gen M i =
      ArtinMonoid.gen M j * ArtinMonoid.gen M i * ArtinMonoid.gen M j := by
  have hb := alternatingProd_gen_eq M i j
  rwa [h, Monoid.alternatingProd_three, Monoid.alternatingProd_three] at hb

end ArtinMonoid

end QuotientAndMonoid

section UniversalProperty

namespace ArtinMonoid

variable {B N : Type*} [Monoid N]

/-- Universal property of `ArtinMonoid M`: any family `f : B → N` in a monoid `N` satisfying the
braid relations of `M` extends to a monoid homomorphism `ArtinMonoid M →* N`. -/
def lift (M : CoxeterMatrix B) (f : B → N)
    (hf : ∀ i j, ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod) : ArtinMonoid M →* N where
  toFun := Quotient.lift (fun w ↦ (w.map f).prod)
    (fun _ _ h ↦ CoxeterSystem.BraidEquivalent.prod_map_eq f hf h)
  map_one' := rfl
  map_mul' a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact (congrArg List.prod List.map_append).trans List.prod_append

/-- Evaluating `lift M f hf` on a positive word `ofWord M w` takes the product `(w.map f).prod`. -/
@[simp, grind =]
theorem lift_ofWord (M : CoxeterMatrix B) (f : B → N)
    (hf : ∀ i j, ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod) (w : List B) :
    lift M f hf (ofWord M w) = (w.map f).prod := rfl

/-- Evaluating `lift M f hf` on a standard generator `gen M i` recovers `f i`. -/
@[simp, grind =]
theorem lift_gen (M : CoxeterMatrix B) (f : B → N)
    (hf : ∀ i j, ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod) (i : B) :
    lift M f hf (gen M i) = f i := mul_one (f i)

/-- Two monoid homomorphisms out of `ArtinMonoid M` are equal if they agree on all `gen M i`. -/
@[ext (iff := false)]
theorem hom_ext {M : CoxeterMatrix B} {φ ψ : ArtinMonoid M →* N}
    (h : ∀ i : B, φ (gen M i) = ψ (gen M i)) : φ = ψ :=
  MonoidHom.eq_of_eqOn_denseM (closure_range_gen M) (fun _ ⟨i, hi⟩ ↦ hi ▸ h i)

/-- Two monoid homomorphisms out of `ArtinMonoid M` are equal if and only if they agree on every
standard generator `gen M i`. -/
theorem hom_ext_iff {M : CoxeterMatrix B} {φ ψ : ArtinMonoid M →* N} :
    φ = ψ ↔ ∀ i : B, φ (gen M i) = ψ (gen M i) :=
  ⟨fun h i ↦ congrArg (· (gen M i)) h, hom_ext⟩

/-- Uniqueness of `lift M f hf` among monoid homomorphisms sending `gen M i` to `f i`. -/
theorem lift_unique {M : CoxeterMatrix B} (f : B → N)
    (hf : ∀ i j, ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod)
    (φ : ArtinMonoid M →* N) (hφ : ∀ i : B, φ (gen M i) = f i) : φ = lift M f hf :=
  hom_ext fun i ↦ (hφ i).trans (lift_gen M f hf i).symm

/-- Existence and uniqueness of the monoid homomorphism extending a braid-compatible family
`f : B → N` along `gen M`. -/
theorem existsUnique_lift (M : CoxeterMatrix B) (f : B → N)
    (hf : ∀ i j, ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod) :
    ∃! φ : ArtinMonoid M →* N, ∀ i : B, φ (gen M i) = f i :=
  ⟨lift M f hf, lift_gen M f hf, fun φ hφ ↦ lift_unique f hf φ hφ⟩

/-- Lifting the standard generators `gen M` yields the identity homomorphism on `ArtinMonoid M`. -/
@[simp]
theorem lift_gen_self (M : CoxeterMatrix B) :
    lift M (gen M) (prod_map_gen_braidWord M) = MonoidHom.id (ArtinMonoid M) :=
  hom_ext fun i ↦ lift_gen M (gen M) (prod_map_gen_braidWord M) i

end ArtinMonoid

end UniversalProperty

section WordLengthAndUnits

namespace ArtinMonoid

variable {B : Type*}

/-- Positive word length $\ell : B^+(M) \to \mathbb{N}$ on `ArtinMonoid M`, descended from
`List.length` via `CoxeterSystem.BraidEquivalent.length_eq`. -/
def wordLen (M : CoxeterMatrix B) (x : ArtinMonoid M) : ℕ :=
  Quotient.lift (s := artinMonoidSetoid M) List.length
    (fun _ _ h ↦ CoxeterSystem.BraidEquivalent.length_eq h) x

/-- Definitional formula for `wordLen M` via `Quotient.lift`. -/
theorem wordLen_def (M : CoxeterMatrix B) (x : ArtinMonoid M) :
    wordLen M x = Quotient.lift (s := artinMonoidSetoid M) List.length
      (fun _ _ h ↦ CoxeterSystem.BraidEquivalent.length_eq h) x := rfl

/-- The positive word length of `ofWord M w` equals `w.length`. -/
@[simp, grind =] theorem wordLen_ofWord (M : CoxeterMatrix B) (w : List B) :
    wordLen M (ofWord M w) = w.length := rfl

/-- The identity element `1` in `ArtinMonoid M` has word length `0`. -/
@[simp, grind =] theorem wordLen_one (M : CoxeterMatrix B) : wordLen M 1 = 0 := rfl

/-- Every standard generator `gen M i` has word length `1`. -/
@[simp, grind =] theorem wordLen_gen (M : CoxeterMatrix B) (i : B) : wordLen M (gen M i) = 1 := rfl

/-- Positive word length on `ArtinMonoid M` is additive under multiplication. -/
@[simp, grind =]
theorem wordLen_mul {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    wordLen M (x * y) = wordLen M x + wordLen M y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact List.length_append

/-- Positive word length multiplies by the exponent on natural-number powers. -/
@[simp, grind =]
theorem wordLen_pow {M : CoxeterMatrix B} (x : ArtinMonoid M) (n : ℕ) :
    wordLen M (x ^ n) = n * wordLen M x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', wordLen_mul, ih, Nat.succ_mul, Nat.add_comm]

/-- The alternating product of length `n` in two standard generators has word length `n`. -/
@[simp, grind =]
theorem wordLen_alternatingProd_gen (M : CoxeterMatrix B) (i j : B) (n : ℕ) :
    wordLen M (Monoid.alternatingProd (gen M i) (gen M j) n) = n := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih => rw [Monoid.alternatingProd_succ, wordLen_mul, wordLen_gen, ih, Nat.add_comm]

/-- An element of `ArtinMonoid M` has word length `0` if and only if it is `1`. -/
@[simp, grind =]
theorem wordLen_eq_zero_iff {M : CoxeterMatrix B} {x : ArtinMonoid M} :
    wordLen M x = 0 ↔ x = 1 := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  rw [wordLen_ofWord]
  refine ⟨fun h ↦ by rw [List.eq_nil_of_length_eq_zero h, ofWord_nil], fun h ↦ ?_⟩
  simpa using (ofWord_eq_iff.mp h).length_eq

/-- An element of `ArtinMonoid M` has word length `1` if and only if it is a standard generator. -/
theorem wordLen_eq_one_iff {M : CoxeterMatrix B} {x : ArtinMonoid M} :
    wordLen M x = 1 ↔ ∃ i : B, x = gen M i := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  rw [wordLen_ofWord, List.length_eq_one_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, ofWord_singleton]⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  have hlen := (ofWord_eq_iff.mp hi).length_eq
  rw [List.length_singleton] at hlen
  exact List.length_eq_one_iff.mp hlen

/-- Every standard generator of `ArtinMonoid M` is distinct from `1`. -/
@[simp]
theorem gen_ne_one (M : CoxeterMatrix B) (i : B) : gen M i ≠ 1 := by
  intro h; have hlen := congrArg (wordLen M) h; simp at hlen

/-- Whenever the index type `B` is nonempty, `ArtinMonoid M` is nontrivial. -/
instance instNontrivial [Nonempty B] (M : CoxeterMatrix B) : Nontrivial (ArtinMonoid M) :=
  let ⟨i⟩ := ‹Nonempty B›
  ⟨⟨gen M i, 1, gen_ne_one M i⟩⟩

/-- When the index type `B` is empty, `ArtinMonoid M` is a subsingleton. -/
instance instSubsingleton [IsEmpty B] (M : CoxeterMatrix B) : Subsingleton (ArtinMonoid M) where
  allEq x y := by
    obtain ⟨u, rfl⟩ := ofWord_surjective M x; obtain ⟨v, rfl⟩ := ofWord_surjective M y
    have hu : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ ↦ isEmptyElim i
    have hv : v = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ ↦ isEmptyElim i
    rw [hu, hv]

/-- The Artin–Tits positive braid monoid `ArtinMonoid M` has no nontrivial left or right units. -/
theorem hasNoNontrivialUnit (M : CoxeterMatrix B) :
    Monoid.HasNoNontrivialUnit (ArtinMonoid M) :=
  Monoid.hasNoNontrivialUnit_of_length (wordLen M) wordLen_mul (fun _ ↦ wordLen_eq_zero_iff)

/-- Left divisibility in `ArtinMonoid M` is monotone with respect to `wordLen M`. -/
theorem wordLen_le_of_leftDvd {M : CoxeterMatrix B} {x y : ArtinMonoid M}
    (h : Monoid.LeftDvd x y) : wordLen M x ≤ wordLen M y := by
  rcases h with ⟨z, rfl⟩; rw [wordLen_mul]; exact Nat.le_add_right _ _

/-- Right divisibility in `ArtinMonoid M` is monotone with respect to `wordLen M`. -/
theorem wordLen_le_of_rightDvd {M : CoxeterMatrix B} {x y : ArtinMonoid M}
    (h : Monoid.RightDvd y x) : wordLen M x ≤ wordLen M y := by
  rcases h with ⟨z, rfl⟩; rw [wordLen_mul]; exact Nat.le_add_left _ _

/-- Every word representing `x : ArtinMonoid M` over `gen M` is a reduced word representation. -/
theorem isReducedWordRep_gen_iff {M : CoxeterMatrix B} {w : List B} {x : ArtinMonoid M} :
    Monoid.IsReducedWordRep (gen M) w x ↔ ofWord M w = x :=
  ⟨fun h ↦ isWordRep_gen_iff.mp h.isWordRep, fun h ↦
    Monoid.isReducedWordRep_of_isWordRep_of_additive_length (isWordRep_gen_iff.mpr h)
      (wordLen M) (wordLen_one M) wordLen_mul (wordLen_gen M)⟩

/-- `ArtinMonoid.wordLen M` agrees with `Monoid.wordLength (gen M)`. -/
@[simp, grind =]
theorem wordLength_gen (M : CoxeterMatrix B) (x : ArtinMonoid M) :
    Monoid.wordLength (gen M) x = wordLen M x := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  exact Monoid.wordLength_eq_of_additive_length ⟨w, isWordRep_gen_iff.mpr rfl⟩
    (wordLen M) (wordLen_one M) wordLen_mul (wordLen_gen M)

end ArtinMonoid

end WordLengthAndUnits

section CanonicalHomomorphismsAndGenerators

namespace ArtinMonoid

variable {B W : Type*} [Group W]

/-- Canonical monoid homomorphism `ArtinMonoid M →* ArtinGroup M` sending `gen M i` to
`ArtinGroup.gen M i`. -/
def toArtinGroup (M : CoxeterMatrix B) : ArtinMonoid M →* ArtinGroup M :=
  lift M (ArtinGroup.gen M) (ArtinGroup.prod_map_gen_braidWord M)

/-- Definitional formula for `toArtinGroup M` via `ArtinMonoid.lift`. -/
theorem toArtinGroup_def (M : CoxeterMatrix B) :
    toArtinGroup M = lift M (ArtinGroup.gen M) (ArtinGroup.prod_map_gen_braidWord M) := rfl

/-- `toArtinGroup M` maps each standard positive generator `gen M i` to `ArtinGroup.gen M i`. -/
@[simp, grind =] theorem toArtinGroup_gen (M : CoxeterMatrix B) (i : B) :
    toArtinGroup M (gen M i) = ArtinGroup.gen M i :=
  lift_gen M (ArtinGroup.gen M) (ArtinGroup.prod_map_gen_braidWord M) i

/-- Evaluating `toArtinGroup M` on a word `ofWord M w` yields `(w.map (ArtinGroup.gen M)).prod`. -/
@[simp, grind =] theorem toArtinGroup_ofWord (M : CoxeterMatrix B) (w : List B) :
    toArtinGroup M (ofWord M w) = (w.map (ArtinGroup.gen M)).prod := rfl

/-- Composing `ArtinGroup.exponentSum` with `toArtinGroup` recovers `wordLen` cast to `ℤ`. -/
@[simp, grind =]
theorem exponentSum_toArtinGroup (M : CoxeterMatrix B) (x : ArtinMonoid M) :
    ArtinGroup.exponentSum M (toArtinGroup M x) = Multiplicative.ofAdd (wordLen M x : ℤ) := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [ofWord_cons, map_mul, map_mul, toArtinGroup_gen, ArtinGroup.exponentSum_gen, ih,
      wordLen_mul, wordLen_gen, Nat.cast_add, Nat.cast_one, ofAdd_add]

/-- Canonical monoid homomorphism `ArtinMonoid M →* W` onto a Coxeter group with system
`cs : CoxeterSystem M W`, sending `gen M i` to `cs.simple i`. -/
def toCoxeterGroup {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : ArtinMonoid M →* W :=
  lift M cs.simple cs.wordProd_braidWord_eq

/-- Definitional formula for `toCoxeterGroup cs` via `ArtinMonoid.lift`. -/
theorem toCoxeterGroup_def {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    toCoxeterGroup cs = lift M cs.simple cs.wordProd_braidWord_eq := rfl

/-- `toCoxeterGroup cs` maps each standard generator `gen M i` to the simple reflection
`cs.simple i`. -/
@[simp, grind =] theorem toCoxeterGroup_gen {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    toCoxeterGroup cs (gen M i) = cs.simple i :=
  lift_gen M cs.simple cs.wordProd_braidWord_eq i

/-- Evaluating `toCoxeterGroup cs` on `ofWord M w` yields `cs.wordProd w`. -/
@[simp, grind =]
theorem toCoxeterGroup_ofWord {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : List B) :
    toCoxeterGroup cs (ofWord M w) = cs.wordProd w := rfl

/-- `toCoxeterGroup cs` factors through `toArtinGroup M` followed by
`ArtinGroup.toCoxeterGroup cs`. -/
theorem toCoxeterGroup_eq_comp {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    toCoxeterGroup cs = (ArtinGroup.toCoxeterGroup cs).comp (toArtinGroup M) :=
  hom_ext fun i ↦ by simp

/-- Pointwise factorization of `toCoxeterGroup cs` through `toArtinGroup M`. -/
@[simp, grind =]
theorem toCoxeterGroup_toArtinGroup {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) :
    ArtinGroup.toCoxeterGroup cs (toArtinGroup M x) = toCoxeterGroup cs x :=
  DFunLike.congr_fun (toCoxeterGroup_eq_comp cs).symm x

/-- The canonical projection `toCoxeterGroup cs : ArtinMonoid M →* W` is surjective. -/
theorem toCoxeterGroup_surjective {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    Function.Surjective (toCoxeterGroup cs) := fun w ↦
  let ⟨ω, hω⟩ := cs.wordProd_surjective w
  ⟨ofWord M ω, hω⟩

/-- For every positive braid `x : ArtinMonoid M`, the Coxeter length of its image in `W` is at most
`wordLen M x`. -/
theorem length_toCoxeterGroup_le {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) : cs.length (toCoxeterGroup cs x) ≤ wordLen M x := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  exact cs.length_wordProd_le w

/-- Distinct indices in `B` yield distinct standard generators in `ArtinMonoid M`. -/
theorem gen_injective (M : CoxeterMatrix B) : Function.Injective (ArtinMonoid.gen M) := by
  intro i j hij
  have h := congrArg (toCoxeterGroup M.toCoxeterSystem) hij
  rw [toCoxeterGroup_gen, toCoxeterGroup_gen] at h
  exact M.toCoxeterSystem.simple_injective h

/-- Two standard generators `gen M i` and `gen M j` are equal if and only if `i = j`. -/
@[simp, grind =] theorem gen_inj {M : CoxeterMatrix B} {i j : B} :
    gen M i = gen M j ↔ i = j := (gen_injective M).eq_iff

/-- `gen M : B → ArtinMonoid M` is an injective generating family of `ArtinMonoid M`. -/
theorem isGeneratingFamily_gen (M : CoxeterMatrix B) : Monoid.IsGeneratingFamily (gen M) :=
  ⟨gen_injective M, closure_range_gen M⟩

end ArtinMonoid

end CanonicalHomomorphismsAndGenerators

end TauCeti
