module

public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Order.UpperLower.Principal

/-!
# Choice Functions on Ordered Sets: Lattice Structure, Conservativeness, and Path Independence

This module develops the foundational order-theoretic theory of choice functions on ordered sets
under standard Lean axioms, establishing their complete lattice structure, the equivalence of
conservativeness with the Komornik–Komornik–Viauroux condition, Plott's path independence theorem
and its sharpness, supremum closure of conservative choice functions, and the characterization of
conservative choice functions on linear orders via constant choice functions:

1. **Choice functions and complete lattice structure**: a `PaperLib.Order.ChoiceFunction P` on a
   type equipped with `≤` is a contraction `f : LowerSet P → LowerSet P` satisfying `f X ≤ X`.
   Pointwise ordering turns `PaperLib.Order.ChoiceFunction P` into a complete lattice in which
   binary joins, binary meets, arbitrary joins, `⊥`, `⊤ = id`, and nonempty meets are computed
   pointwise, while `sInf S` intersects with the identity (`(sInf S) X = X ⊓ ⨅ f ∈ S, f X`) so
   that `sInf ∅ = ⊤`.
2. **Heredity, outcast, conservativeness, and path independence**: definitions and API for
   `PaperLib.Order.ChoiceFunction.IsHereditary`, `PaperLib.Order.ChoiceFunction.IsOutcast`,
   `PaperLib.Order.ChoiceFunction.IsConservative`,
   `PaperLib.Order.ChoiceFunction.IsPathIndependent`, and
   `PaperLib.Order.ChoiceFunction.IsArbitraryPathIndependent`, together with the
   Komornik–Komornik–Viauroux single-condition equivalence
   `PaperLib.Order.ChoiceFunction.isConservative_iff_kkv` and idempotence
   (`PaperLib.Order.ChoiceFunction.IsOutcast.idem`,
   `PaperLib.Order.ChoiceFunction.IsConservative.idem`).
3. **Plott's path independence theorem and sharpness**: every conservative choice function
   satisfies arbitrary path independence
   (`PaperLib.Order.ChoiceFunction.IsConservative.isArbitraryPathIndependent`) and binary path
   independence (`PaperLib.Order.ChoiceFunction.IsConservative.isPathIndependent`), and conversely
   binary path independence implies the outcast property
   (`PaperLib.Order.ChoiceFunction.IsPathIndependent.isOutcast`). The threshold choice function
   `PaperLib.Order.ChoiceFunction.boolThresholdCF` on `Bool` demonstrates that even arbitrary path
   independence does not imply heredity
   (`PaperLib.Order.ChoiceFunction.not_isHereditary_boolThresholdCF`).
4. **Join closure and linear-order characterization**: `IsHereditary`, `IsOutcast`, and
   `IsConservative` are closed under `⊥`, `⊤`, binary joins `⊔`, and arbitrary joins `sSup` and
   `iSup`. Constant choice functions `PaperLib.Order.ChoiceFunction.const I` (`X ↦ I ⊓ X`) embed
   `LowerSet P` into conservative choice functions preserving `⊥`, `⊤`, and all joins
   (`const_top`, `const_bot`, `const_sup`, `const_sSup`, `const_iSup`), and on any linear order
   every conservative choice function has the form `const (f ⊤)`
   (`PaperLib.Order.ChoiceFunction.eq_const_top_of_linearOrder`,
   `PaperLib.Order.ChoiceFunction.isConservative_iff_exists_eq_const`).

## Main definitions

- `PaperLib.Order.ChoiceFunction`, `PaperLib.Order.ChoiceFunction.instFunLike`,
  `PaperLib.Order.ChoiceFunction.instPartialOrder`,
  `PaperLib.Order.ChoiceFunction.instCompleteLattice`,
  `PaperLib.Order.ChoiceFunction.instInhabited`
- `PaperLib.Order.ChoiceFunction.IsHereditary`, `PaperLib.Order.ChoiceFunction.IsOutcast`,
  `PaperLib.Order.ChoiceFunction.IsConservative`,
  `PaperLib.Order.ChoiceFunction.IsPathIndependent`,
  `PaperLib.Order.ChoiceFunction.IsArbitraryPathIndependent`
- `PaperLib.Order.ChoiceFunction.boolThresholdCF`, `PaperLib.Order.ChoiceFunction.const`

## Main results

- `PaperLib.Order.ChoiceFunction.ext`, `PaperLib.Order.ChoiceFunction.choice_le`,
  `PaperLib.Order.ChoiceFunction.le_iff`, `PaperLib.Order.ChoiceFunction.sup_apply`,
  `PaperLib.Order.ChoiceFunction.inf_apply`, `PaperLib.Order.ChoiceFunction.sSup_apply`,
  `PaperLib.Order.ChoiceFunction.iSup_apply`, `PaperLib.Order.ChoiceFunction.sInf_apply`,
  `PaperLib.Order.ChoiceFunction.sInf_apply_of_nonempty`,
  `PaperLib.Order.ChoiceFunction.iInf_apply`,
  `PaperLib.Order.ChoiceFunction.iInf_apply_of_nonempty`
- `PaperLib.Order.ChoiceFunction.isConservative_iff_kkv`,
  `PaperLib.Order.ChoiceFunction.IsOutcast.idem`,
  `PaperLib.Order.ChoiceFunction.IsConservative.idem`,
  `PaperLib.Order.ChoiceFunction.IsOutcast.eq_bot_of_le`
- `PaperLib.Order.ChoiceFunction.IsConservative.isArbitraryPathIndependent`,
  `PaperLib.Order.ChoiceFunction.IsConservative.isPathIndependent`,
  `PaperLib.Order.ChoiceFunction.IsPathIndependent.idem`,
  `PaperLib.Order.ChoiceFunction.IsPathIndependent.isOutcast`,
  `PaperLib.Order.ChoiceFunction.isArbitraryPathIndependent_boolThresholdCF`,
  `PaperLib.Order.ChoiceFunction.isPathIndependent_boolThresholdCF`,
  `PaperLib.Order.ChoiceFunction.not_isHereditary_boolThresholdCF`,
  `PaperLib.Order.ChoiceFunction.exists_isArbitraryPathIndependent_not_isHereditary_bool`
- `PaperLib.Order.ChoiceFunction.bot_isConservative`,
  `PaperLib.Order.ChoiceFunction.top_isConservative`,
  `PaperLib.Order.ChoiceFunction.isHereditary_sSup`,
  `PaperLib.Order.ChoiceFunction.isOutcast_sSup`,
  `PaperLib.Order.ChoiceFunction.isConservative_sSup`,
  `PaperLib.Order.ChoiceFunction.isConservative_iSup`,
  `PaperLib.Order.ChoiceFunction.isConservative_sup`
- `PaperLib.Order.ChoiceFunction.const_isConservative`,
  `PaperLib.Order.ChoiceFunction.const_injective`, `PaperLib.Order.ChoiceFunction.const_inj`,
  `PaperLib.Order.ChoiceFunction.eq_const_top_of_linearOrder`,
  `PaperLib.Order.ChoiceFunction.isConservative_iff_exists_eq_const`

## References

- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, 2002 (ISBN 0-521-78451-4).
- V. I. Danilov, *Choice Functions on Posets*, Order, 2022 (`doi:10.1007/s11083-022-09618-2`).
- V. Komornik, Z. Komornik, and C. K. Viauroux, *Stable schedule matchings*,
  Acta Mathematica Hungarica, 2011 (`doi:10.1007/s10474-011-0165-4`).
- C. R. Plott, *Path Independence, Rationality, and Social Choice*, Econometrica 41 (1973),
  1075–1091 (`doi:10.2307/1914037`).
-/

public section

namespace PaperLib.Order

/-- A choice function on a type `P` equipped with `≤` is a contractive map
`toFun : LowerSet P → LowerSet P` satisfying `toFun X ≤ X` for every lower set `X`. -/
structure ChoiceFunction (P : Type*) [LE P] where
  /-- The underlying map sending each lower set `X` to the chosen lower subset of `X`. -/
  toFun : LowerSet P → LowerSet P
  /-- Contraction axiom: the chosen lower set is contained in the input lower set. -/
  choice_le' : ∀ X : LowerSet P, toFun X ≤ X

namespace ChoiceFunction

/-! ### Basic API and Complete Lattice Structure -/

section LE

variable {P : Type*} [LE P]

/-- `FunLike` instance coercing a `PaperLib.Order.ChoiceFunction P` to a map
`LowerSet P → LowerSet P`. -/
instance instFunLike : FunLike (ChoiceFunction P) (LowerSet P) (LowerSet P) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two choice functions on `P` are equal if and only if they agree on all lower sets. -/
@[ext]
theorem ext {f g : ChoiceFunction P} (h : ∀ X : LowerSet P, f X = g X) : f = g :=
  DFunLike.ext f g h

/-- Coercion of a constructed choice function `mk f hf` equals `f`. -/
@[simp]
lemma coe_mk (f : LowerSet P → LowerSet P) (hf : ∀ X : LowerSet P, f X ≤ X) :
    ⇑(mk f hf) = f :=
  rfl

/-- The underlying function field `f.toFun` coincides with the function coercion of `f`. -/
@[simp]
lemma toFun_eq_coe (f : ChoiceFunction P) : f.toFun = f :=
  rfl

/-- Contraction property of a choice function: `f X ≤ X`. -/
lemma choice_le (f : ChoiceFunction P) (X : LowerSet P) : f X ≤ X :=
  f.choice_le' X

/-- Subset formulation of the contraction property: `(f X : Set P) ⊆ X`. -/
lemma choice_subset (f : ChoiceFunction P) (X : LowerSet P) : (f X : Set P) ⊆ X :=
  f.choice_le X

/-- Any element belonging to `f X` belongs to `X`. -/
lemma mem_of_mem_choice {f : ChoiceFunction P} {X : LowerSet P} {x : P} (hx : x ∈ f X) :
    x ∈ X :=
  f.choice_le X hx

/-- Every choice function maps the empty lower set `⊥` to `⊥`. -/
@[simp]
lemma apply_bot (f : ChoiceFunction P) : f ⊥ = ⊥ :=
  le_bot_iff.mp (f.choice_le ⊥)

/-- Pointwise partial order on `PaperLib.Order.ChoiceFunction P`. -/
instance instPartialOrder : PartialOrder (ChoiceFunction P) :=
  PartialOrder.lift _ DFunLike.coe_injective

/-- Pointwise characterization of the partial order on `PaperLib.Order.ChoiceFunction P`. -/
@[grind =]
lemma le_iff {f g : ChoiceFunction P} : f ≤ g ↔ ∀ X : LowerSet P, f X ≤ g X :=
  Iff.rfl

/-- Complete lattice structure on `PaperLib.Order.ChoiceFunction P`, with joins, finite meets, `⊥`,
and `⊤ = id` computed pointwise, and `sInf S` intersected with the identity so that `sInf ∅ = ⊤`. -/
instance instCompleteLattice : CompleteLattice (ChoiceFunction P) where
  __ := instPartialOrder
  sup f g := ⟨fun X ↦ f X ⊔ g X, fun X ↦ sup_le (f.choice_le X) (g.choice_le X)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ X := sup_le (h₁ X) (h₂ X)
  inf f g := ⟨fun X ↦ f X ⊓ g X, fun X ↦ inf_le_of_left_le (f.choice_le X)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ X := le_inf (h₁ X) (h₂ X)
  top := ⟨id, fun _ ↦ le_rfl⟩
  le_top f X := f.choice_le X
  bot := ⟨fun _ ↦ ⊥, fun _ ↦ bot_le⟩
  bot_le _ _ := bot_le
  sSup S := ⟨fun X ↦ ⨆ f ∈ S, f X, fun X ↦ iSup₂_le fun f _ ↦ f.choice_le X⟩
  isLUB_sSup _ :=
    ⟨fun _ hf X ↦ le_biSup (fun g ↦ g X) hf, fun _ hg X ↦ iSup₂_le fun _ hf ↦ hg hf X⟩
  sInf S := ⟨fun X ↦ X ⊓ ⨅ f ∈ S, f X, fun _ ↦ inf_le_left⟩
  isGLB_sInf _ :=
    ⟨fun f hf X ↦ inf_le_of_right_le (iInf_le_of_le f (iInf_le (fun _ ↦ f X) hf)),
      fun g hg X ↦ le_inf (g.choice_le X) (le_iInf₂ fun _ hf ↦ hg hf X)⟩

/-- Default inhabited choice function `⊥`. -/
instance instInhabited : Inhabited (ChoiceFunction P) :=
  ⟨⊥⟩

/-- Pointwise evaluation of binary join `f ⊔ g`. -/
@[simp, grind =]
lemma sup_apply (f g : ChoiceFunction P) (X : LowerSet P) : (f ⊔ g) X = f X ⊔ g X :=
  rfl

/-- Pointwise evaluation of binary meet `f ⊓ g`. -/
@[simp, grind =]
lemma inf_apply (f g : ChoiceFunction P) (X : LowerSet P) : (f ⊓ g) X = f X ⊓ g X :=
  rfl

/-- Pointwise evaluation of the top choice function `⊤`. -/
@[simp, grind =]
lemma top_apply (X : LowerSet P) : (⊤ : ChoiceFunction P) X = X :=
  rfl

/-- Pointwise evaluation of the bottom choice function `⊥`. -/
@[simp, grind =]
lemma bot_apply (X : LowerSet P) : (⊥ : ChoiceFunction P) X = ⊥ :=
  rfl

/-- Pointwise evaluation of the arbitrary join `sSup S`. -/
@[simp, grind =]
lemma sSup_apply (S : Set (ChoiceFunction P)) (X : LowerSet P) :
    (sSup S) X = ⨆ f ∈ S, f X :=
  rfl

/-- Pointwise evaluation of an indexed join `⨆ i, f i`. -/
@[simp, grind =]
lemma iSup_apply {ι : Sort*} (f : ι → ChoiceFunction P) (X : LowerSet P) :
    (⨆ i, f i) X = ⨆ i, f i X := by
  change (sSup (Set.range f)) X = ⨆ i, f i X
  rw [sSup_apply, iSup_range]

/-- Pointwise evaluation of the arbitrary meet `sInf S`. -/
lemma sInf_apply (S : Set (ChoiceFunction P)) (X : LowerSet P) :
    (sInf S) X = X ⊓ ⨅ f ∈ S, f X :=
  rfl

/-- On a nonempty set `S`, `(sInf S) X` equals the pure pointwise infimum `⨅ f ∈ S, f X`. -/
lemma sInf_apply_of_nonempty {S : Set (ChoiceFunction P)} (hS : S.Nonempty) (X : LowerSet P) :
    (sInf S) X = ⨅ f ∈ S, f X := by
  rw [sInf_apply, inf_eq_right]
  obtain ⟨f, hf⟩ := hS
  exact (iInf_le_of_le f (iInf_le (fun _ ↦ f X) hf)).trans (f.choice_le X)

/-- Pointwise evaluation of an indexed meet `⨅ i, f i`. -/
lemma iInf_apply {ι : Sort*} (f : ι → ChoiceFunction P) (X : LowerSet P) :
    (⨅ i, f i) X = X ⊓ ⨅ i, f i X := by
  change (sInf (Set.range f)) X = X ⊓ ⨅ i, f i X
  rw [sInf_apply, iInf_range]

/-- On a nonempty index type `ι`, `(⨅ i, f i) X` equals the pure pointwise infimum
`⨅ i, f i X`. -/
lemma iInf_apply_of_nonempty {ι : Sort*} [Nonempty ι] (f : ι → ChoiceFunction P)
    (X : LowerSet P) : (⨅ i, f i) X = ⨅ i, f i X := by
  rw [iInf_apply, inf_eq_right]
  exact Nonempty.elim ‹Nonempty ι› fun i ↦ (iInf_le (fun j ↦ f j X) i).trans ((f i).choice_le X)

/-- Membership criterion for `(f ⊔ g) X`. -/
lemma mem_sup_iff {f g : ChoiceFunction P} {X : LowerSet P} {x : P} :
    x ∈ (f ⊔ g) X ↔ x ∈ f X ∨ x ∈ g X := by
  simp

/-- Membership criterion for `(f ⊓ g) X`. -/
lemma mem_inf_iff {f g : ChoiceFunction P} {X : LowerSet P} {x : P} :
    x ∈ (f ⊓ g) X ↔ x ∈ f X ∧ x ∈ g X := by
  simp

/-- Membership criterion for `(⊤ : ChoiceFunction P) X`. -/
lemma mem_top_iff {X : LowerSet P} {x : P} : x ∈ (⊤ : ChoiceFunction P) X ↔ x ∈ X := by
  simp

/-- No element belongs to `(⊥ : ChoiceFunction P) X`. -/
lemma notMem_bot {X : LowerSet P} {x : P} : x ∉ (⊥ : ChoiceFunction P) X := by
  simp

/-- Membership criterion for `(sSup S) X`. -/
lemma mem_sSup_iff {S : Set (ChoiceFunction P)} {X : LowerSet P} {x : P} :
    x ∈ (sSup S) X ↔ ∃ f ∈ S, x ∈ f X := by
  simp

/-- Membership criterion for `(⨆ i, f i) X`. -/
lemma mem_iSup_iff {ι : Sort*} {f : ι → ChoiceFunction P} {X : LowerSet P} {x : P} :
    x ∈ (⨆ i, f i) X ↔ ∃ i, x ∈ f i X := by
  simp

/-! ### Predicates: Heredity, Outcast, Conservativeness, and Path Independence -/

/-- A choice function `f` is *hereditary* (Chernoff / Sen's property `α`) if whenever `A ≤ B`,
every element chosen in `B` that lies in `A` is also chosen in `A`: `f B ⊓ A ≤ f A`. -/
def IsHereditary (f : ChoiceFunction P) : Prop :=
  ∀ ⦃A B : LowerSet P⦄, A ≤ B → f B ⊓ A ≤ f A

/-- Definitional equality for `PaperLib.Order.ChoiceFunction.IsHereditary`. -/
lemma isHereditary_def (f : ChoiceFunction P) :
    f.IsHereditary = (∀ ⦃A B : LowerSet P⦄, A ≤ B → f B ⊓ A ≤ f A) := by
  rfl

/-- Characterization of `PaperLib.Order.ChoiceFunction.IsHereditary`. -/
lemma isHereditary_iff {f : ChoiceFunction P} :
    f.IsHereditary ↔ ∀ ⦃A B : LowerSet P⦄, A ≤ B → f B ⊓ A ≤ f A :=
  Iff.rfl

/-- Dot-notation projection from `IsHereditary`: `A ≤ B` implies `f B ⊓ A ≤ f A`. -/
lemma IsHereditary.inf_le {f : ChoiceFunction P} (hf : f.IsHereditary) {A B : LowerSet P}
    (hAB : A ≤ B) : f B ⊓ A ≤ f A :=
  hf hAB

/-- Elementwise heredity: if `A ≤ B`, `x ∈ f B`, and `x ∈ A`, then `x ∈ f A`. -/
lemma IsHereditary.mem_of_mem_of_le {f : ChoiceFunction P} (hf : f.IsHereditary)
    {A B : LowerSet P} (hAB : A ≤ B) {x : P} (hxB : x ∈ f B) (hxA : x ∈ A) : x ∈ f A :=
  hf hAB ⟨hxB, hxA⟩

/-- A choice function `f` satisfies the *outcast* property (Aizerman) if whenever `f B ≤ A ≤ B`,
we have `f A = f B`. -/
def IsOutcast (f : ChoiceFunction P) : Prop :=
  ∀ ⦃A B : LowerSet P⦄, f B ≤ A → A ≤ B → f A = f B

/-- Definitional equality for `PaperLib.Order.ChoiceFunction.IsOutcast`. -/
lemma isOutcast_def (f : ChoiceFunction P) :
    f.IsOutcast = (∀ ⦃A B : LowerSet P⦄, f B ≤ A → A ≤ B → f A = f B) := by
  rfl

/-- Characterization of `PaperLib.Order.ChoiceFunction.IsOutcast`. -/
lemma isOutcast_iff {f : ChoiceFunction P} :
    f.IsOutcast ↔ ∀ ⦃A B : LowerSet P⦄, f B ≤ A → A ≤ B → f A = f B :=
  Iff.rfl

/-- Dot-notation projection from `IsOutcast`: `f B ≤ A` and `A ≤ B` imply `f A = f B`. -/
lemma IsOutcast.eq_of_le {f : ChoiceFunction P} (hf : f.IsOutcast) {A B : LowerSet P}
    (hfB : f B ≤ A) (hAB : A ≤ B) : f A = f B :=
  hf hfB hAB

/-- A choice function `f` is *conservative* if it is both hereditary and satisfies the outcast
property. -/
def IsConservative (f : ChoiceFunction P) : Prop :=
  IsHereditary f ∧ IsOutcast f

/-- Definitional equality for `PaperLib.Order.ChoiceFunction.IsConservative`. -/
lemma isConservative_def (f : ChoiceFunction P) :
    f.IsConservative = (IsHereditary f ∧ IsOutcast f) := by
  rfl

/-- Characterization of `PaperLib.Order.ChoiceFunction.IsConservative`. -/
@[grind =]
lemma isConservative_iff {f : ChoiceFunction P} :
    f.IsConservative ↔ f.IsHereditary ∧ f.IsOutcast :=
  Iff.rfl

/-- A conservative choice function is hereditary. -/
lemma IsConservative.isHereditary {f : ChoiceFunction P} (hf : f.IsConservative) :
    f.IsHereditary :=
  hf.1

/-- A conservative choice function satisfies the outcast property. -/
lemma IsConservative.isOutcast {f : ChoiceFunction P} (hf : f.IsConservative) :
    f.IsOutcast :=
  hf.2

/-- Dot-notation heredity projection for conservative choice functions. -/
lemma IsConservative.inf_le {f : ChoiceFunction P} (hf : f.IsConservative) {A B : LowerSet P}
    (hAB : A ≤ B) : f B ⊓ A ≤ f A :=
  hf.1 hAB

/-- Dot-notation outcast projection for conservative choice functions. -/
lemma IsConservative.eq_of_le {f : ChoiceFunction P} (hf : f.IsConservative) {A B : LowerSet P}
    (hfB : f B ≤ A) (hAB : A ≤ B) : f A = f B :=
  hf.2 hfB hAB

/-- A choice function `f` is *path independent* (Plott) if `f (X ⊔ Y) = f (f X ⊔ f Y)` for
all lower sets `X, Y`. -/
def IsPathIndependent (f : ChoiceFunction P) : Prop :=
  ∀ X Y : LowerSet P, f (X ⊔ Y) = f (f X ⊔ f Y)

/-- Definitional equality for `PaperLib.Order.ChoiceFunction.IsPathIndependent`. -/
lemma isPathIndependent_def (f : ChoiceFunction P) :
    f.IsPathIndependent = (∀ X Y : LowerSet P, f (X ⊔ Y) = f (f X ⊔ f Y)) := by
  rfl

/-- Characterization of `PaperLib.Order.ChoiceFunction.IsPathIndependent`. -/
lemma isPathIndependent_iff {f : ChoiceFunction P} :
    f.IsPathIndependent ↔ ∀ X Y : LowerSet P, f (X ⊔ Y) = f (f X ⊔ f Y) :=
  Iff.rfl

/-- Dot-notation projection from `IsPathIndependent`: `f (X ⊔ Y) = f (f X ⊔ f Y)`. -/
lemma IsPathIndependent.apply_sup {f : ChoiceFunction P} (hf : f.IsPathIndependent)
    (X Y : LowerSet P) : f (X ⊔ Y) = f (f X ⊔ f Y) :=
  hf X Y

/-- A choice function `f` is *arbitrary path independent* if `f (sSup S) = f (sSup (f '' S))`
for every set `S` of lower sets. -/
def IsArbitraryPathIndependent (f : ChoiceFunction P) : Prop :=
  ∀ S : Set (LowerSet P), f (sSup S) = f (sSup (f '' S))

/-- Definitional equality for `PaperLib.Order.ChoiceFunction.IsArbitraryPathIndependent`. -/
lemma isArbitraryPathIndependent_def (f : ChoiceFunction P) :
    f.IsArbitraryPathIndependent = (∀ S : Set (LowerSet P), f (sSup S) = f (sSup (f '' S))) := by
  rfl

/-- Characterization of `PaperLib.Order.ChoiceFunction.IsArbitraryPathIndependent`. -/
lemma isArbitraryPathIndependent_iff {f : ChoiceFunction P} :
    f.IsArbitraryPathIndependent ↔ ∀ S : Set (LowerSet P), f (sSup S) = f (sSup (f '' S)) :=
  Iff.rfl

/-- Dot-notation projection from `IsArbitraryPathIndependent`:
`f (sSup S) = f (sSup (f '' S))`. -/
lemma IsArbitraryPathIndependent.apply_sSup {f : ChoiceFunction P}
    (hf : f.IsArbitraryPathIndependent) (S : Set (LowerSet P)) :
    f (sSup S) = f (sSup (f '' S)) :=
  hf S

/-- Indexed supremum form of arbitrary path independence:
`f (⨆ i, X i) = f (⨆ i, f (X i))`. -/
theorem IsArbitraryPathIndependent.iSup {f : ChoiceFunction P}
    (hf : f.IsArbitraryPathIndependent) {ι : Sort*} (X : ι → LowerSet P) :
    f (⨆ i, X i) = f (⨆ i, f (X i)) := by
  rw [← sSup_range, hf (Set.range X), ← Set.range_comp, sSup_range]
  rfl

/-- Arbitrary path independence implies binary path independence. -/
theorem IsArbitraryPathIndependent.isPathIndependent {f : ChoiceFunction P}
    (hf : f.IsArbitraryPathIndependent) : f.IsPathIndependent := by
  intro X Y
  rw [← sSup_pair, hf {X, Y}, Set.image_pair, sSup_pair]

/-! ### Komornik–Komornik–Viauroux Characterization and Idempotence -/

/-- **Komornik–Komornik–Viauroux characterization**: a choice function `f` is conservative if and
only if `f A ≤ B` implies `f B ⊓ A ≤ f A` for all lower sets `A` and `B`. -/
theorem isConservative_iff_kkv {f : ChoiceFunction P} :
    f.IsConservative ↔ ∀ ⦃A B : LowerSet P⦄, f A ≤ B → f B ⊓ A ≤ f A := by
  constructor
  · intro hf A B hAB
    have hf_sup_le : f (A ⊔ B) ≤ B := by
      intro x hx
      rcases LowerSet.mem_sup_iff.mp (f.choice_le (A ⊔ B) hx) with hxA | hxB
      · exact hAB (hf.isHereditary le_sup_left ⟨hx, hxA⟩)
      · exact hxB
    have h_eq : f B = f (A ⊔ B) := hf.isOutcast hf_sup_le le_sup_right
    simpa only [h_eq] using hf.isHereditary le_sup_left
  · intro h
    have h_her : f.IsHereditary := fun A B hAB ↦ h ((f.choice_le A).trans hAB)
    refine ⟨h_her, fun A B hfB hAB ↦ le_antisymm ?_ ?_⟩
    · have hle : f A ⊓ B ≤ f B := h hfB
      simpa only [inf_eq_left.mpr ((f.choice_le A).trans hAB)] using hle
    · have hle : f B ⊓ A ≤ f A := h_her hAB
      simpa only [inf_eq_left.mpr hfB] using hle

/-- Every outcast choice function is idempotent: `f (f X) = f X`. -/
theorem IsOutcast.idem {f : ChoiceFunction P} (hf : f.IsOutcast) (X : LowerSet P) :
    f (f X) = f X :=
  hf le_rfl (f.choice_le X)

/-- Every conservative choice function is idempotent: `f (f X) = f X`. -/
theorem IsConservative.idem {f : ChoiceFunction P} (hf : f.IsConservative) (X : LowerSet P) :
    f (f X) = f X :=
  hf.isOutcast.idem X

/-- For an outcast choice function, `f B = ⊥` and `A ≤ B` imply `f A = ⊥`. -/
theorem IsOutcast.eq_bot_of_le {f : ChoiceFunction P} (hf : f.IsOutcast) {A B : LowerSet P}
    (hB : f B = ⊥) (hAB : A ≤ B) : f A = ⊥ := by
  rw [hf (hB ▸ bot_le) hAB, hB]

/-! ### Plott's Path Independence Theorem and Sharpness -/

/-- Conservative choice functions are arbitrary path independent:
`f (sSup S) = f (sSup (f '' S))` for every set `S` of lower sets. -/
theorem IsConservative.isArbitraryPathIndependent {f : ChoiceFunction P}
    (hf : f.IsConservative) : f.IsArbitraryPathIndependent := by
  intro S
  have hle₁ : sSup (f '' S) ≤ sSup S :=
    sSup_le fun _ ⟨X, hXS, hX⟩ ↦ hX ▸ (f.choice_le X).trans (le_sSup hXS)
  have hle₂ : f (sSup S) ≤ sSup (f '' S) := by
    intro x hx
    obtain ⟨X, hXS, hxX⟩ := LowerSet.mem_sSup_iff.mp (f.choice_le (sSup S) hx)
    exact LowerSet.mem_sSup_iff.mpr
      ⟨f X, Set.mem_image_of_mem f hXS, hf.isHereditary (le_sSup hXS) ⟨hx, hxX⟩⟩
  exact (hf.isOutcast hle₂ hle₁).symm

/-- Conservative choice functions are binary path independent. -/
theorem IsConservative.isPathIndependent {f : ChoiceFunction P} (hf : f.IsConservative) :
    f.IsPathIndependent :=
  hf.isArbitraryPathIndependent.isPathIndependent

/-- Every binary path independent choice function is idempotent: `f (f X) = f X`. -/
theorem IsPathIndependent.idem {f : ChoiceFunction P} (hf : f.IsPathIndependent)
    (X : LowerSet P) : f (f X) = f X := by
  simpa only [sup_idem] using (hf X X).symm

/-- **Plott's theorem** (converse direction): binary path independence implies the outcast
property. -/
theorem IsPathIndependent.isOutcast {f : ChoiceFunction P} (hf : f.IsPathIndependent) :
    f.IsOutcast := by
  intro A B hfB hAB
  calc
    f A = f (f B ⊔ A) := by rw [sup_eq_right.mpr hfB]
    _ = f (f (f B) ⊔ f A) := hf (f B) A
    _ = f (f B ⊔ f A) := by rw [hf.idem B]
    _ = f (B ⊔ A) := (hf B A).symm
    _ = f B := by rw [sup_eq_left.mpr hAB]

/-- Threshold choice function on `Bool` sending `⊤` to `⊤` and every proper lower set to `⊥`. -/
def boolThresholdCF : ChoiceFunction Bool where
  toFun X := ⟨{ _b : Bool | X = ⊤ }, fun _ _ _ h ↦ h⟩
  choice_le' _ _ hx := hx ▸ LowerSet.mem_top

/-- `boolThresholdCF` maps `⊤` to `⊤`. -/
@[simp]
lemma boolThresholdCF_apply_top : boolThresholdCF ⊤ = ⊤ :=
  LowerSet.ext <| Set.ext fun _ ↦ iff_of_true rfl trivial

/-- `boolThresholdCF` maps every proper lower set `X ≠ ⊤` on `Bool` to `⊥`. -/
lemma boolThresholdCF_apply_of_ne_top {X : LowerSet Bool} (hX : X ≠ ⊤) :
    boolThresholdCF X = ⊥ :=
  LowerSet.ext <| Set.ext fun _ ↦ ⟨fun (h : X = ⊤) ↦ (hX h).elim, False.elim⟩

/-- The threshold choice function `boolThresholdCF` on `Bool` is arbitrary path independent. -/
theorem isArbitraryPathIndependent_boolThresholdCF :
    boolThresholdCF.IsArbitraryPathIndependent := by
  classical
  intro S
  by_cases htop : (⊤ : LowerSet Bool) ∈ S
  · have hs : sSup S = ⊤ := top_unique (le_sSup htop)
    have him : sSup (boolThresholdCF '' S) = ⊤ :=
      top_unique (le_sSup ⟨⊤, htop, boolThresholdCF_apply_top⟩)
    rw [hs, him]
  · have hs : sSup S ≠ ⊤ := by
      intro h
      have htrue : true ∈ sSup S := h ▸ (LowerSet.mem_top : true ∈ (⊤ : LowerSet Bool))
      obtain ⟨X, hXS, htrueX⟩ := LowerSet.mem_sSup_iff.mp htrue
      have hXtop : X = ⊤ := LowerSet.coe_eq_univ.mp
        (Set.eq_univ_of_forall fun b ↦ X.lower (Bool.le_true b) htrueX)
      exact htop (hXtop ▸ hXS)
    have him : sSup (boolThresholdCF '' S) = ⊥ := by
      refine le_bot_iff.mp (sSup_le ?_)
      rintro _ ⟨X, hXS, rfl⟩
      rw [boolThresholdCF_apply_of_ne_top (fun h ↦ htop (h ▸ hXS))]
    have hbot_ne_top : (⊥ : LowerSet Bool) ≠ ⊤ :=
      fun h ↦ LowerSet.notMem_bot (h ▸ (LowerSet.mem_top : true ∈ (⊤ : LowerSet Bool)))
    rw [boolThresholdCF_apply_of_ne_top hs, him, boolThresholdCF_apply_of_ne_top hbot_ne_top]

/-- The threshold choice function `boolThresholdCF` on `Bool` is binary path independent. -/
theorem isPathIndependent_boolThresholdCF : boolThresholdCF.IsPathIndependent :=
  isArbitraryPathIndependent_boolThresholdCF.isPathIndependent

/-- The threshold choice function `boolThresholdCF` on `Bool` is not hereditary. -/
theorem not_isHereditary_boolThresholdCF : ¬ boolThresholdCF.IsHereditary := by
  intro h
  have hle : boolThresholdCF ⊤ ⊓ LowerSet.Iic false ≤ boolThresholdCF (LowerSet.Iic false) :=
    h le_top
  have hne : LowerSet.Iic false ≠ (⊤ : LowerSet Bool) := by
    intro htop
    have htf : true ∈ LowerSet.Iic false := htop ▸ (LowerSet.mem_top : true ∈ (⊤ : LowerSet Bool))
    exact absurd (LowerSet.mem_Iic_iff.mp htf) (by decide)
  rw [boolThresholdCF_apply_top, top_inf_eq, boolThresholdCF_apply_of_ne_top hne] at hle
  exact LowerSet.notMem_bot (hle (LowerSet.mem_Iic_iff.mpr le_rfl))

/-- Sharpness witness for Plott's theorem: there exists an arbitrary path independent choice
function on `Bool` that is not hereditary. -/
theorem exists_isArbitraryPathIndependent_not_isHereditary_bool :
    ∃ f : ChoiceFunction Bool, f.IsArbitraryPathIndependent ∧ ¬ f.IsHereditary :=
  ⟨boolThresholdCF, isArbitraryPathIndependent_boolThresholdCF, not_isHereditary_boolThresholdCF⟩

/-! ### Closure under Joins and Bounds -/

/-- The bottom choice function `⊥` is hereditary. -/
theorem bot_isHereditary : (⊥ : ChoiceFunction P).IsHereditary := by
  intro A B _
  simp

/-- The bottom choice function `⊥` satisfies the outcast property. -/
theorem bot_isOutcast : (⊥ : ChoiceFunction P).IsOutcast := by
  intro A B _ _
  simp

/-- The bottom choice function `⊥` is conservative. -/
theorem bot_isConservative : (⊥ : ChoiceFunction P).IsConservative :=
  ⟨bot_isHereditary, bot_isOutcast⟩

/-- The top choice function `⊤` is hereditary. -/
theorem top_isHereditary : (⊤ : ChoiceFunction P).IsHereditary := by
  intro A B _
  simp

/-- The top choice function `⊤` satisfies the outcast property. -/
theorem top_isOutcast : (⊤ : ChoiceFunction P).IsOutcast := by
  intro A B hfB hAB
  exact le_antisymm hAB hfB

/-- The top choice function `⊤` is conservative. -/
theorem top_isConservative : (⊤ : ChoiceFunction P).IsConservative :=
  ⟨top_isHereditary, top_isOutcast⟩

/-- The property `IsHereditary` is closed under arbitrary joins `sSup`. -/
theorem isHereditary_sSup {S : Set (ChoiceFunction P)}
    (hS : ∀ f ∈ S, f.IsHereditary) : (sSup S).IsHereditary := by
  intro A B hAB x ⟨hxS, hxA⟩
  obtain ⟨f, hfS, hxf⟩ := mem_sSup_iff.mp hxS
  exact mem_sSup_iff.mpr ⟨f, hfS, hS f hfS hAB ⟨hxf, hxA⟩⟩

/-- The property `IsHereditary` is closed under indexed joins `⨆ i, f i`. -/
theorem isHereditary_iSup {ι : Sort*} {f : ι → ChoiceFunction P}
    (hf : ∀ i, (f i).IsHereditary) : (⨆ i, f i).IsHereditary := by
  rw [← sSup_range]
  exact isHereditary_sSup (Set.forall_mem_range.mpr hf)

/-- The property `IsHereditary` is closed under binary joins `f ⊔ g`. -/
theorem isHereditary_sup {f g : ChoiceFunction P} (hf : f.IsHereditary) (hg : g.IsHereditary) :
    (f ⊔ g).IsHereditary := by
  intro A B hAB x ⟨hx, hxA⟩
  rcases mem_sup_iff.mp hx with hxf | hxg
  · exact mem_sup_iff.mpr (Or.inl (hf hAB ⟨hxf, hxA⟩))
  · exact mem_sup_iff.mpr (Or.inr (hg hAB ⟨hxg, hxA⟩))

/-- The property `IsOutcast` is closed under arbitrary joins `sSup`. -/
theorem isOutcast_sSup {S : Set (ChoiceFunction P)}
    (hS : ∀ f ∈ S, f.IsOutcast) : (sSup S).IsOutcast := by
  intro A B hsup hAB
  refine SetLike.ext fun x ↦ ?_
  simp only [sSup_apply, LowerSet.mem_iSup₂_iff]
  exact exists₂_congr fun f hfS ↦ by rw [hS f hfS ((le_sSup hfS B).trans hsup) hAB]

/-- The property `IsOutcast` is closed under indexed joins `⨆ i, f i`. -/
theorem isOutcast_iSup {ι : Sort*} {f : ι → ChoiceFunction P}
    (hf : ∀ i, (f i).IsOutcast) : (⨆ i, f i).IsOutcast := by
  rw [← sSup_range]
  exact isOutcast_sSup (Set.forall_mem_range.mpr hf)

/-- The property `IsOutcast` is closed under binary joins `f ⊔ g`. -/
theorem isOutcast_sup {f g : ChoiceFunction P} (hf : f.IsOutcast) (hg : g.IsOutcast) :
    (f ⊔ g).IsOutcast := by
  intro A B hsup hAB
  have hfB : f B ≤ A := (le_sup_left (a := f) (b := g) B).trans hsup
  have hgB : g B ≤ A := (le_sup_right (a := f) (b := g) B).trans hsup
  simp only [sup_apply, hf hfB hAB, hg hgB hAB]

/-- Conservativeness is closed under arbitrary joins `sSup`. -/
theorem isConservative_sSup {S : Set (ChoiceFunction P)}
    (hS : ∀ f ∈ S, f.IsConservative) : (sSup S).IsConservative :=
  ⟨isHereditary_sSup fun f hf ↦ (hS f hf).1, isOutcast_sSup fun f hf ↦ (hS f hf).2⟩

/-- Conservativeness is closed under indexed joins `⨆ i, f i`. -/
theorem isConservative_iSup {ι : Sort*} {f : ι → ChoiceFunction P}
    (hf : ∀ i, (f i).IsConservative) : (⨆ i, f i).IsConservative :=
  ⟨isHereditary_iSup fun i ↦ (hf i).1, isOutcast_iSup fun i ↦ (hf i).2⟩

/-- Conservativeness is closed under binary joins `f ⊔ g`. -/
theorem isConservative_sup {f g : ChoiceFunction P} (hf : f.IsConservative)
    (hg : g.IsConservative) : (f ⊔ g).IsConservative :=
  ⟨isHereditary_sup hf.1 hg.1, isOutcast_sup hf.2 hg.2⟩

/-! ### Constant Choice Functions -/

/-- The constant choice function determined by a lower set `I`, mapping `X ↦ I ⊓ X`. -/
def const (I : LowerSet P) : ChoiceFunction P where
  toFun X := I ⊓ X
  choice_le' _ := inf_le_right

/-- Definitional presentation of `PaperLib.Order.ChoiceFunction.const`. -/
lemma const_def (I : LowerSet P) :
    const I = ⟨fun X ↦ I ⊓ X, fun _ ↦ inf_le_right⟩ := by
  rfl

/-- Pointwise evaluation of `const I`. -/
@[grind =]
lemma const_apply (I X : LowerSet P) : const I X = I ⊓ X := by
  rfl

/-- Membership criterion for `const I X`. -/
lemma mem_const_iff {I X : LowerSet P} {x : P} : x ∈ const I X ↔ x ∈ I ∧ x ∈ X := by
  simp [const_apply]

/-- `const ⊤ = ⊤`. -/
@[simp]
lemma const_top : const (⊤ : LowerSet P) = ⊤ := by
  ext X
  simp [const_apply]

/-- `const ⊥ = ⊥`. -/
@[simp]
lemma const_bot : const (⊥ : LowerSet P) = ⊥ := by
  ext X
  simp [const_apply]

/-- `const` preserves binary joins. -/
lemma const_sup (I J : LowerSet P) : const (I ⊔ J) = const I ⊔ const J := by
  ext X
  simp [const_apply, inf_sup_right]

/-- `const` preserves arbitrary joins `sSup`. -/
lemma const_sSup (S : Set (LowerSet P)) : const (sSup S) = ⨆ I ∈ S, const I := by
  refine ChoiceFunction.ext fun X ↦ SetLike.ext fun x ↦ ?_
  simp only [const_apply, iSup_apply, LowerSet.mem_inf_iff, LowerSet.mem_sSup_iff,
    LowerSet.mem_iSup₂_iff]
  exact ⟨fun ⟨⟨I, hI, hxI⟩, hxX⟩ ↦ ⟨I, hI, hxI, hxX⟩,
    fun ⟨I, hI, hxI, hxX⟩ ↦ ⟨⟨I, hI, hxI⟩, hxX⟩⟩

/-- `const` preserves indexed joins `iSup`. -/
lemma const_iSup {ι : Sort*} (I : ι → LowerSet P) :
    const (⨆ i, I i) = ⨆ i, const (I i) := by
  rw [← sSup_range, const_sSup, iSup_range]

/-- Every constant choice function `const I` is hereditary. -/
theorem const_isHereditary (I : LowerSet P) : (const I).IsHereditary := by
  intro A B _
  rw [const_apply, const_apply, inf_assoc]
  exact inf_le_inf_left I inf_le_right

/-- Every constant choice function `const I` satisfies the outcast property. -/
theorem const_isOutcast (I : LowerSet P) : (const I).IsOutcast := by
  intro A B hIB hAB
  exact le_antisymm (inf_le_inf_left I hAB) (le_inf inf_le_left hIB)

/-- Every constant choice function `const I` is conservative. -/
theorem const_isConservative (I : LowerSet P) : (const I).IsConservative :=
  ⟨const_isHereditary I, const_isOutcast I⟩

/-- The map `const : LowerSet P → ChoiceFunction P` is injective. -/
theorem const_injective : Function.Injective (const : LowerSet P → ChoiceFunction P) := by
  intro I J h
  simpa only [const_apply, inf_top_eq] using DFunLike.congr_fun h ⊤

/-- Injectivity equivalence for `const`: `const I = const J ↔ I = J`. -/
@[simp]
lemma const_inj {I J : LowerSet P} : const I = const J ↔ I = J :=
  const_injective.eq_iff

end LE

/-! ### Linear-Order Characterization -/

section LinearOrder

variable {P : Type*} [LinearOrder P]

/-- On a linear order, every conservative choice function equals the constant choice function
determined by `f ⊤`. -/
theorem eq_const_top_of_linearOrder {f : ChoiceFunction P} (hf : f.IsConservative) :
    f = const (f ⊤) := by
  refine ChoiceFunction.ext fun X ↦ ?_
  rcases le_total (f ⊤) X with h | h
  · rw [const_apply, inf_eq_left.mpr h]
    exact hf.isOutcast h le_top
  · rw [const_apply, inf_eq_right.mpr h]
    have hher : f ⊤ ⊓ X ≤ f X := hf.isHereditary le_top
    rw [inf_eq_right.mpr h] at hher
    exact le_antisymm (f.choice_le X) hher

/-- On a linear order, a choice function is conservative if and only if it is a constant choice
function `const I` for some lower set `I`. -/
theorem isConservative_iff_exists_eq_const {f : ChoiceFunction P} :
    f.IsConservative ↔ ∃ I : LowerSet P, f = const I :=
  ⟨fun hf ↦ ⟨f ⊤, eq_const_top_of_linearOrder hf⟩, fun ⟨I, hI⟩ ↦ hI ▸ const_isConservative I⟩

end LinearOrder

end ChoiceFunction

end PaperLib.Order
