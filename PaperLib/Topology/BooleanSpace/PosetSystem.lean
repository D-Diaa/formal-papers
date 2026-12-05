module

public import Mathlib.Basic.FunLike.Equiv
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.WithBot

import Mathlib.Logic.Relation

/-!
# PO Systems, Ideals, Congruences, and Simple Images

Partially ordered systems (PO systems, formalized via `Order.PosetOrder`)---sets equipped with a
transitive, antisymmetric binary relation `<` that need not be irreflexive---together with induced
partial orders, ideal completions, separation and compactness, morphisms, congruences, and the
Pierce--Hansoul Simple Image Theorem.

## Main declarations

`Order.PosetOrder`, `Order.PartialOrder.toPosetOrder`, and inside `Order.PosetOrder`: `le`,
`toPartialOrder`, `sstrict`, `reflexiveSet`, `irreflexiveSet`, `lowerClosure`, `upperClosure`,
`minElems`, `maxElems`, `Dual`, `IsLowerSet`, `IsUpperSet`, `IsFiniteFoundation`,
`HasFiniteFoundation`, `finiteFoundationSet`, `Ideal`, `Ideal.principal`,
`Ideal.irreflexiveSet_eq`, `IsLUB`, `IsSeparated`, `IsCompact`, `Embedding`, `IsWeaklySeparated`,
`IsOmegaComplete`, `Hom`, `Iso`, `Congruence`, `Hom.kerCongruence`,
`Hom.quotientKerIsoOfSurjective`, `Hom.existsUnique_factor_of_surjective`, `IsSimple`,
`isSimple_iff_injective_hom`, `maxCongruence`, `SimpleImage`, `simpleImageHom`,
`isSimple_simpleImage`, `unique_surjective_hom_simpleImage`,
`existsUnique_iso_simpleImage_of_isSimple`, `eq_refl_of_iso_simpleImage`,
`existsUnique_factor_simpleImage`.
-/

@[expose] public section

universe u v w

namespace Order

/-- A partially ordered system (PO system): a type equipped with a transitive, antisymmetric
binary relation `<` that need not be irreflexive. -/
class PosetOrder (P : Type u) extends LT P where
  lt_trans : ∀ {a b c : P}, a < b → b < c → a < c
  lt_antisymm : ∀ {a b : P}, a < b → b < a → a = b

/-- Any `PartialOrder` induces a `PosetOrder` whose elements are all irreflexive. -/
@[instance_reducible]
def PartialOrder.toPosetOrder (P : Type u) [PartialOrder P] : PosetOrder P where
  toLT := inferInstance; lt_trans := _root_.lt_trans
  lt_antisymm {_ _} hab hba := (lt_asymm hab hba).elim

namespace PosetOrder

section Basic

/-- The reflexive (limit) subset `P₁ = {p ∈ P | p < p}`. -/
def reflexiveSet (P : Type u) [PosetOrder P] : Set P := {p : P | p < p}

/-- The discrete (irreflexive) subset `P^d = {p ∈ P | ¬ p < p}`. -/
def irreflexiveSet (P : Type u) [PosetOrder P] : Set P := {p : P | ¬ p < p}

@[simp, grind =] theorem mem_reflexiveSet {P : Type u} [PosetOrder P] {p : P} :
    p ∈ reflexiveSet P ↔ p < p := Iff.rfl

@[simp, grind =] theorem mem_irreflexiveSet {P : Type u} [PosetOrder P] {p : P} :
    p ∈ irreflexiveSet P ↔ ¬ p < p := Iff.rfl

theorem disjoint_reflexiveSet_irreflexiveSet (P : Type u) [PosetOrder P] :
    Disjoint (reflexiveSet P) (irreflexiveSet P) := Set.disjoint_left.mpr fun _ hp hnp => hnp hp

theorem reflexiveSet_union_irreflexiveSet (P : Type u) [PosetOrder P] :
    reflexiveSet P ∪ irreflexiveSet P = Set.univ := by ext p; simp [em (p < p)]

section
variable {P : Type u} [PosetOrder P]
/-- The partial order associated with a PO system: `le a b` holds iff `a < b ∨ a = b`. -/
def le (a b : P) : Prop := a < b ∨ a = b

/-- Definitional unfolding of `Order.PosetOrder.le`. -/
theorem le_def (a b : P) : le a b = (a < b ∨ a = b) := rfl

@[grind =] theorem le_iff {a b : P} : le a b ↔ a < b ∨ a = b := Iff.rfl

@[simp] theorem le_refl (a : P) : le a a := Or.inr rfl

theorem le_of_lt {a b : P} (h : a < b) : le a b := Or.inl h

theorem le_antisymm {a b : P} (hab : le a b) (hba : le b a) : a = b :=
  hab.elim (fun h₁ => hba.elim (PosetOrder.lt_antisymm h₁) Eq.symm) id

theorem le_trans {a b c : P} (hab : le a b) (hbc : le b c) : le a c :=
  hab.elim (fun h₁ => hbc.elim (fun h₂ => Or.inl (PosetOrder.lt_trans h₁ h₂))
    (fun h₂ => Or.inl (h₂ ▸ h₁))) (· ▸ hbc)

theorem lt_of_lt_of_le {a b c : P} (hab : a < b) (hbc : le b c) : a < c :=
  hbc.elim (PosetOrder.lt_trans hab) (· ▸ hab)

theorem lt_of_le_of_lt {a b c : P} (hab : le a b) (hbc : b < c) : a < c :=
  hab.elim (fun h => PosetOrder.lt_trans h hbc) (· ▸ hbc)

/-- The strict partial order associated with `le`: `sstrict a b` holds iff `le a b ∧ a ≠ b`. -/
def sstrict (a b : P) : Prop := le a b ∧ a ≠ b

/-- Definitional unfolding of `Order.PosetOrder.sstrict`. -/
theorem sstrict_def (a b : P) : sstrict a b = (le a b ∧ a ≠ b) := rfl

@[simp, grind =] theorem sstrict_iff {a b : P} : sstrict a b ↔ le a b ∧ a ≠ b := Iff.rfl

theorem sstrict_iff_lt_and_ne {a b : P} : sstrict a b ↔ a < b ∧ a ≠ b := by
  rw [sstrict_iff, le_iff]; tauto

/-- The lower closure `Q_↓ = {p ∈ P | ∃ q ∈ Q, le p q}`. -/
def lowerClosure (Q : Set P) : Set P := {p : P | ∃ q ∈ Q, le p q}

/-- The upper closure `Q_↑ = {p ∈ P | ∃ q ∈ Q, le q p}`. -/
def upperClosure (Q : Set P) : Set P := {p : P | ∃ q ∈ Q, le q p}

/-- The set of minimal elements `Q_min = {q ∈ Q | ∀ r ∈ Q, le r q → r = q}`. -/
def minElems (Q : Set P) : Set P := {q ∈ Q | ∀ r ∈ Q, le r q → r = q}

/-- The set of maximal elements `Q_max = {q ∈ Q | ∀ r ∈ Q, le q r → r = q}`. -/
def maxElems (Q : Set P) : Set P := {q ∈ Q | ∀ r ∈ Q, le q r → r = q}

@[simp, grind =] theorem mem_lowerClosure {Q : Set P} {p : P} :
    p ∈ lowerClosure Q ↔ ∃ q ∈ Q, le p q := Iff.rfl

@[simp, grind =] theorem mem_upperClosure {Q : Set P} {p : P} :
    p ∈ upperClosure Q ↔ ∃ q ∈ Q, le q p := Iff.rfl

@[simp, grind =] theorem mem_minElems {Q : Set P} {q : P} :
    q ∈ minElems Q ↔ q ∈ Q ∧ ∀ r ∈ Q, le r q → r = q := Iff.rfl

@[simp, grind =] theorem mem_maxElems {Q : Set P} {q : P} :
    q ∈ maxElems Q ↔ q ∈ Q ∧ ∀ r ∈ Q, le q r → r = q := Iff.rfl

theorem subset_lowerClosure (Q : Set P) : Q ⊆ lowerClosure Q := fun q hq => ⟨q, hq, le_refl q⟩

theorem subset_upperClosure (Q : Set P) : Q ⊆ upperClosure Q := fun q hq => ⟨q, hq, le_refl q⟩

@[simp] theorem lowerClosure_lowerClosure (Q : Set P) :
    lowerClosure (lowerClosure Q) = lowerClosure Q := Set.Subset.antisymm
  (fun _ ⟨_, ⟨r, hr, hqr⟩, hpq⟩ => ⟨r, hr, le_trans hpq hqr⟩) (subset_lowerClosure _)

@[simp] theorem upperClosure_upperClosure (Q : Set P) :
    upperClosure (upperClosure Q) = upperClosure Q := Set.Subset.antisymm
  (fun _ ⟨_, ⟨r, hr, hrq⟩, hqp⟩ => ⟨r, hr, le_trans hrq hqp⟩) (subset_upperClosure _)

/-- The dual PO system `Dual P` with reversed `<` relation. -/
def Dual (P : Type u) : Type u := P

/-- Canonical equivalence from `P` to `Dual P`. -/
def Dual.toDual : P ≃ Dual P := Equiv.refl P

/-- Canonical equivalence from `Dual P` to `P`. -/
def Dual.ofDual : Dual P ≃ P := Equiv.refl P

instance instPosetOrderDual : PosetOrder (Dual P) where
  lt a b := Dual.ofDual b < Dual.ofDual a; lt_trans hab hbc := PosetOrder.lt_trans hbc hab
  lt_antisymm hab hba := Dual.ofDual.injective (PosetOrder.lt_antisymm hba hab)

@[simp, grind =] theorem dual_lt_iff {a b : Dual P} :
    a < b ↔ Dual.ofDual b < Dual.ofDual a := Iff.rfl

@[simp, grind =] theorem dual_le_iff {a b : Dual P} :
    le a b ↔ le (Dual.ofDual b) (Dual.ofDual a) := by
  simp [le_iff, Dual.ofDual.injective.eq_iff, eq_comm]

/-- A subset `Q ⊆ P` is a lower set if `le p q` and `q ∈ Q` imply `p ∈ Q`. -/
def IsLowerSet (Q : Set P) : Prop := ∀ ⦃p q : P⦄, le p q → q ∈ Q → p ∈ Q

/-- A subset `Q ⊆ P` is an upper set if `le p q` and `p ∈ Q` imply `q ∈ Q`. -/
def IsUpperSet (Q : Set P) : Prop := ∀ ⦃p q : P⦄, le p q → p ∈ Q → q ∈ Q

@[simp, grind =] theorem isLowerSet_iff {Q : Set P} :
    IsLowerSet Q ↔ ∀ ⦃p q : P⦄, le p q → q ∈ Q → p ∈ Q := Iff.rfl

@[simp, grind =] theorem isUpperSet_iff {Q : Set P} :
    IsUpperSet Q ↔ ∀ ⦃p q : P⦄, le p q → p ∈ Q → q ∈ Q := Iff.rfl

theorem isLowerSet_lowerClosure (Q : Set P) : IsLowerSet (lowerClosure Q) :=
  fun _ _ hpq ⟨r, hr, hqr⟩ => ⟨r, hr, le_trans hpq hqr⟩

theorem isUpperSet_upperClosure (Q : Set P) : IsUpperSet (upperClosure Q) :=
  fun _ _ hpq ⟨r, hr, hrp⟩ => ⟨r, hr, le_trans hrp hpq⟩

/-- A subset `F ⊆ P` is a finite foundation of `Q ⊆ P` if `F` is finite, `F ⊆ Q_↓`, and
`Q_↓ ⊆ F_↑`. -/
def IsFiniteFoundation (F Q : Set P) : Prop :=
  F.Finite ∧ F ⊆ lowerClosure Q ∧ lowerClosure Q ⊆ upperClosure F

@[simp, grind =] theorem isFiniteFoundation_iff {F Q : Set P} : IsFiniteFoundation F Q ↔
    F.Finite ∧ F ⊆ lowerClosure Q ∧ lowerClosure Q ⊆ upperClosure F := Iff.rfl

/-- A subset `Q ⊆ P` has a finite foundation if there exists a finite foundation `F` of `Q`. -/
def HasFiniteFoundation (Q : Set P) : Prop := ∃ F : Set P, IsFiniteFoundation F Q

@[simp, grind =] theorem hasFiniteFoundation_iff {Q : Set P} :
    HasFiniteFoundation Q ↔ ∃ F : Set P, IsFiniteFoundation F Q := Iff.rfl

theorem IsFiniteFoundation.nonempty_of_nonempty {F Q : Set P}
    (hF : IsFiniteFoundation F Q) (hQ : Q.Nonempty) : F.Nonempty :=
  let ⟨_, hq⟩ := hQ; let ⟨f, hf, _⟩ := hF.2.2 (subset_lowerClosure Q hq); ⟨f, hf⟩
end

theorem isRefl_le (P : Type u) [PosetOrder P] : Std.Refl (le (P := P)) := ⟨le_refl⟩

theorem isAntisymm_le (P : Type u) [PosetOrder P] : Std.Antisymm (le (P := P)) :=
  ⟨fun _ _ => le_antisymm⟩

theorem isTrans_le (P : Type u) [PosetOrder P] : IsTrans P (le (P := P)) := ⟨fun _ _ _ => le_trans⟩

/-- Package `le` and `sstrict` as an explicit `PartialOrder P` (not a global instance). -/
@[instance_reducible]
def toPartialOrder (P : Type u) [PosetOrder P] : PartialOrder P where
  le := le; lt := sstrict; le_refl := le_refl; le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  lt_iff_le_not_ge {a _} := ⟨fun ⟨h, hn⟩ => ⟨h, fun hba => hn (le_antisymm h hba)⟩,
    fun ⟨h, hn⟩ => ⟨h, fun he => hn (he ▸ le_refl a)⟩⟩

/-- The set `P_Δ = {p ∈ P | HasFiniteFoundation {p}}` of elements with finite foundation. -/
def finiteFoundationSet (P : Type u) [PosetOrder P] : Set P :=
  {p : P | HasFiniteFoundation ({p} : Set P)}

@[simp, grind =] theorem mem_finiteFoundationSet {P : Type u} [PosetOrder P] {p : P} :
    p ∈ finiteFoundationSet P ↔ HasFiniteFoundation ({p} : Set P) := Iff.rfl
end Basic
section IdealsAndCompleteness
/-- An ideal of a PO system `P`: a nonempty lower subset directed upward with respect to `le`. -/
@[ext]
structure Ideal (P : Type u) [PosetOrder P] where
  /-- Underlying carrier set of the ideal. -/
  carrier : Set P
  nonempty' : carrier.Nonempty
  lower' : ∀ ⦃x y : P⦄, le x y → y ∈ carrier → x ∈ carrier
  directed' : ∀ ⦃x : P⦄, x ∈ carrier → ∀ ⦃y : P⦄, y ∈ carrier →
    ∃ z ∈ carrier, le x z ∧ le y z

section
variable {P : Type u} [PosetOrder P]
instance : Membership P (Ideal P) where mem J x := x ∈ J.carrier

@[simp, grind =] theorem Ideal.mem_coe {J : Ideal P} {x : P} : x ∈ J.carrier ↔ x ∈ J := Iff.rfl

theorem Ideal.nonempty (J : Ideal P) : ∃ x : P, x ∈ J := J.nonempty'

theorem Ideal.lower (J : Ideal P) {x y : P} (hxy : le x y) (hy : y ∈ J) : x ∈ J := J.lower' hxy hy

theorem Ideal.directed (J : Ideal P) {x y : P} (hx : x ∈ J) (hy : y ∈ J) :
    ∃ z ∈ J, le x z ∧ le y z := J.directed' hx hy

/-- The principal ideal `p_↓ = {x ∈ P | le x p}` generated by `p : P`. -/
def Ideal.principal (p : P) : Ideal P where
  carrier := {x : P | le x p}; nonempty' := ⟨p, le_refl p⟩
  lower' _ _ hxy hyp := le_trans hxy hyp; directed' _ hxp _ hyp := ⟨p, le_refl p, hxp, hyp⟩

@[simp, grind =] theorem Ideal.mem_principal {p x : P} : x ∈ Ideal.principal p ↔ le x p := Iff.rfl

theorem Ideal.principal_injective : Function.Injective (Ideal.principal (P := P)) := fun p q hpq =>
  le_antisymm (Ideal.mem_principal.mp (hpq ▸ Ideal.mem_principal.mpr (le_refl p)))
    (Ideal.mem_principal.mp (hpq.symm ▸ Ideal.mem_principal.mpr (le_refl q)))

instance instPosetOrderIdeal : PosetOrder (Ideal P) where
  lt J K := J.carrier ⊆ K.carrier ∧ (J ≠ K ∨ ∀ p ∈ J, (∀ x ∈ J, le x p) → p < p)
  lt_trans hJK hKL := ⟨Set.Subset.trans hJK.1 hKL.1, hJK.2.elim
    (fun hne => Or.inl fun hJL => hne (Ideal.ext (Set.Subset.antisymm hJK.1 (hJL ▸ hKL.1))))
    Or.inr⟩
  lt_antisymm hJK hKJ := Ideal.ext (Set.Subset.antisymm hJK.1 hKJ.1)

@[grind =] theorem Ideal.lt_iff {J K : Ideal P} :
    J < K ↔ J.carrier ⊆ K.carrier ∧ (J ≠ K ∨ ∀ p ∈ J, (∀ x ∈ J, le x p) → p < p) := Iff.rfl

@[simp, grind =] theorem Ideal.le_iff_subset {J K : Ideal P} : le J K ↔ J.carrier ⊆ K.carrier := by
  rw [le_iff, Ideal.lt_iff]
  exact ⟨fun h => h.elim And.left (· ▸ Set.Subset.rfl),
    fun h => by_cases (fun e : J = K => Or.inr e) (fun ne => Or.inl ⟨h, Or.inl ne⟩)⟩

@[simp, grind =] theorem Ideal.principal_lt_principal_iff {p q : P} :
    Ideal.principal p < Ideal.principal q ↔ p < q := by
  rw [Ideal.lt_iff]
  refine ⟨fun ⟨hsub, hcond⟩ => ?_, fun hpq => ⟨fun _ hx => le_trans hx (le_of_lt hpq), ?_⟩⟩
  · rcases hsub (Ideal.mem_principal.mpr (le_refl p)) with hpq | rfl
    · exact hpq
    · exact hcond.elim (fun h => (h rfl).elim) (fun h => h p (le_refl p) fun _ hx => hx)
  · by_cases hEq : Ideal.principal p = Ideal.principal q
    · right; obtain rfl : p = q := Ideal.principal_injective hEq
      intro r hr hmax; exact le_antisymm hr (hmax p (le_refl p)) ▸ hpq
    · exact Or.inl hEq

@[grind =] theorem Ideal.principal_le_principal_iff {p q : P} :
    le (Ideal.principal p) (Ideal.principal q) ↔ le p q := by
  rw [le_iff, le_iff, Ideal.principal_lt_principal_iff, Ideal.principal_injective.eq_iff]
end

/-- The irreflexive elements of `Ideal P` are precisely the principal ideals generated by
irreflexive elements of `P`. -/
theorem Ideal.irreflexiveSet_eq (P : Type u) [PosetOrder P] :
    irreflexiveSet (Ideal P) = Ideal.principal '' irreflexiveSet P := by
  ext J; refine ⟨fun hJ => ?_, fun ⟨p, hp, hEq⟩ hlt => ?_⟩
  · by_contra hnot; apply hJ; refine ⟨Set.Subset.rfl, Or.inr fun p hpJ hmax => ?_⟩
    by_contra hnp
    exact hnot ⟨p, hnp, Ideal.ext (Set.ext fun x => ⟨fun hx => J.lower hx hpJ, hmax x⟩)⟩
  · subst hEq; exact hlt.2.elim (fun h => h rfl) (fun h => hp (h p (le_refl p) fun _ hx => hx))

section
variable {P : Type u} [PosetOrder P]
/-- `IsLUB S p` holds when `p` is the least upper bound of `S` with respect to `le`. -/
def IsLUB (S : Set P) (p : P) : Prop := (∀ x ∈ S, le x p) ∧ ∀ u : P, (∀ x ∈ S, le x u) → le p u

@[simp, grind =] theorem isLUB_iff {S : Set P} {p : P} :
    IsLUB S p ↔ (∀ x ∈ S, le x p) ∧ ∀ u : P, (∀ x ∈ S, le x u) → le p u := Iff.rfl

theorem IsLUB.unique {S : Set P} {p q : P} (hp : IsLUB S p) (hq : IsLUB S q) : p = q :=
  le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

theorem isLUB_of_mem_of_forall_le {S : Set P} {p : P}
    (hp : p ∈ S) (hub : ∀ x ∈ S, le x p) : IsLUB S p := ⟨hub, fun _ hu => hu p hp⟩

theorem isLUB_principal (p : P) : IsLUB (Ideal.principal p).carrier p :=
  isLUB_of_mem_of_forall_le (le_refl p) fun _ hx => hx

/-- An element `p : P` is separated if `IsLUB J.carrier p` implies `p ∈ J` for every ideal `J`. -/
def IsSeparated (p : P) : Prop := ∀ J : Ideal P, IsLUB J.carrier p → p ∈ J

@[simp, grind =] theorem isSeparated_iff {p : P} :
    IsSeparated p ↔ ∀ J : Ideal P, IsLUB J.carrier p → p ∈ J := Iff.rfl

/-- An element `p : P` is compact if `IsLUB J.carrier s` and `le p s` imply `p ∈ J` for every
ideal `J`. -/
def IsCompact (p : P) : Prop := ∀ (J : Ideal P) (s : P), IsLUB J.carrier s → le p s → p ∈ J

@[simp, grind =] theorem isCompact_iff {p : P} :
    IsCompact p ↔ ∀ (J : Ideal P) (s : P), IsLUB J.carrier s → le p s → p ∈ J := Iff.rfl

theorem IsCompact.isSeparated {p : P} (hp : IsCompact p) : IsSeparated p :=
  fun J hJ => hp J p hJ (le_refl p)

instance instPosetOrderSubtype (S : Set P) : PosetOrder ↥S where
  toLT := inferInstance; lt_trans := PosetOrder.lt_trans
  lt_antisymm {_ _} hab hba := Subtype.ext (PosetOrder.lt_antisymm hab hba)

@[simp, grind =] theorem subtype_le_iff {S : Set P} {a b : ↥S} : le a b ↔ le (a : P) (b : P) :=
  ⟨fun h => h.imp id (congrArg Subtype.val), fun h => h.imp id Subtype.ext⟩
end

/-- An order-reflecting embedding of PO systems `Q → P`. -/
@[ext]
structure Embedding (Q : Type u) (P : Type v) [PosetOrder Q] [PosetOrder P] where
  /-- Underlying function of the embedding. -/
  toFun : Q → P
  inj' : Function.Injective toFun
  map_lt_iff' : ∀ {a b : Q}, toFun a < toFun b ↔ a < b

instance {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P] :
    FunLike (Embedding Q P) Q P where
  coe := Embedding.toFun; coe_injective e₁ e₂ h := by cases e₁; cases e₂; congr

@[simp, grind =] theorem Embedding.map_lt_iff {Q : Type u} {P : Type v}
    [PosetOrder Q] [PosetOrder P] (e : Embedding Q P) {a b : Q} :
    e a < e b ↔ a < b := e.map_lt_iff'

@[simp, grind =] theorem Embedding.map_le_iff {Q : Type u} {P : Type v}
    [PosetOrder Q] [PosetOrder P] (e : Embedding Q P) {a b : Q} : le (e a) (e b) ↔ le a b :=
  ⟨fun h => h.imp e.map_lt_iff.mp fun h' => e.inj' h', fun h => h.imp e.map_lt_iff.mpr (congrArg e)⟩

/-- The canonical sub-PO system embedding `↥S → P` for a subset `S : Set P`. -/
def subtypeEmbedding {P : Type u} [PosetOrder P] (S : Set P) : Embedding ↥S P where
  toFun := Subtype.val; inj' := Subtype.val_injective; map_lt_iff' := Iff.rfl

/-- A sub-PO system `S ⊆ P` is weakly separated in `P` if whenever `p ∈ S` is the least upper
bound in `P` of an ideal `J` of `S`, we have `p ∈ J`. -/
def IsWeaklySeparated {P : Type u} [PosetOrder P] (S : Set P) : Prop :=
  ∀ (p : ↥S) (J : Ideal ↥S), IsLUB (Subtype.val '' J.carrier) (p : P) → p ∈ J

@[simp, grind =] theorem isWeaklySeparated_iff {P : Type u} [PosetOrder P] {S : Set P} :
    IsWeaklySeparated S ↔
      ∀ (p : ↥S) (J : Ideal ↥S), IsLUB (Subtype.val '' J.carrier) (p : P) → p ∈ J := Iff.rfl

/-- `Set.univ` is weakly separated in `P` iff every element of `P` is separated in `P`. -/
theorem isWeaklySeparated_univ_iff (P : Type u) [PosetOrder P] :
    IsWeaklySeparated (Set.univ : Set P) ↔ ∀ p : P, IsSeparated p := by
  refine ⟨fun h p J hJ => h ⟨p, trivial⟩
    { carrier := {x | (x : P) ∈ J}, nonempty' := let ⟨x, hx⟩ := J.nonempty; ⟨⟨x, trivial⟩, hx⟩,
      lower' := fun _ _ hxy hy => J.lower (subtype_le_iff.mp hxy) hy,
      directed' := fun _ hx _ hy => let ⟨z, hz, hxz, hyz⟩ := J.directed hx hy;
        ⟨⟨z, trivial⟩, hz, subtype_le_iff.mpr hxz, subtype_le_iff.mpr hyz⟩ }
    ((by ext x; simp : Subtype.val '' {x : ↥(Set.univ : Set P) | (x : P) ∈ J} = J.carrier) ▸ hJ),
    fun h p J hJ => ?_⟩
  obtain ⟨q, hq, hqp⟩ := h (p : P)
    { carrier := Subtype.val '' J.carrier, nonempty' := let ⟨x, hx⟩ := J.nonempty; ⟨x, x, hx, rfl⟩,
      lower' := fun x _ hxy ⟨_, hy', hy'eq⟩ =>
        ⟨⟨x, trivial⟩, J.lower (subtype_le_iff.mpr (hy'eq ▸ hxy)) hy', rfl⟩,
      directed' := fun _ ⟨_, hx', hx'eq⟩ _ ⟨_, hy', hy'eq⟩ =>
        let ⟨z', hz', hx'z', hy'z'⟩ := J.directed hx' hy'
        ⟨z', ⟨z', hz', rfl⟩, hx'eq ▸ subtype_le_iff.mp hx'z', hy'eq ▸ subtype_le_iff.mp hy'z'⟩ } hJ
  exact Subtype.ext hqp ▸ hq

/-- `P` is `ω`-complete over a sub-PO system `S ⊆ P` if every `le`-ascending sequence in `S`
has a least upper bound in `P`. -/
def IsOmegaComplete {P : Type u} [PosetOrder P] (S : Set P) : Prop :=
  ∀ f : ℕ → ↥S, (∀ n : ℕ, le (f n) (f (n + 1))) →
    ∃ q : P, IsLUB (Set.range fun n : ℕ => (f n : P)) q

@[simp, grind =] theorem isOmegaComplete_iff {P : Type u} [PosetOrder P] {S : Set P} :
    IsOmegaComplete S ↔ ∀ f : ℕ → ↥S, (∀ n : ℕ, le (f n) (f (n + 1))) →
      ∃ q : P, IsLUB (Set.range fun n : ℕ => (f n : P)) q := Iff.rfl

private theorem monotone_of_succ_le {Q : Type u} [PosetOrder Q] {f : ℕ → Q}
    (hf : ∀ n : ℕ, le (f n) (f (n + 1))) {m n : ℕ} (hmn : m ≤ n) : le (f m) (f n) := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact le_refl _
  | succ n ih => exact (Nat.of_le_succ hmn).elim (fun h => le_trans (ih h) (hf n)) (· ▸ le_refl _)

/-- `IsOmegaComplete S` is equivalent to every strictly `<`-ascending sequence in `S` having a
least upper bound in `P`. -/
theorem isOmegaComplete_iff_forall_lt_chain {P : Type u} [PosetOrder P] {S : Set P} :
    IsOmegaComplete S ↔
      ∀ g : ℕ → ↥S, (∀ n : ℕ, g n < g (n + 1)) →
        ∃ q : P, IsLUB (Set.range fun n : ℕ => (g n : P)) q := by
  refine ⟨fun h g hg => h g fun n => le_of_lt (hg n), fun h f hf => ?_⟩
  classical
  by_cases hstab : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = f N
  · obtain ⟨N, hN⟩ := hstab
    refine ⟨(f N : P), ⟨?_, fun u hu => hu _ ⟨N, rfl⟩⟩⟩
    rintro _ ⟨k, rfl⟩; exact (le_total k N).elim
      (fun hkN => subtype_le_iff.mp (monotone_of_succ_le hf hkN))
      (fun hNk => congrArg Subtype.val (hN k hNk) ▸ le_refl _)
  · push Not at hstab
    let idx : ℕ → ℕ := Nat.rec 0 fun _ prev => Classical.choose (hstab prev)
    have hidx : ∀ k : ℕ, idx k ≤ idx (k + 1) ∧ f (idx (k + 1)) ≠ f (idx k) :=
      fun k => Classical.choose_spec (hstab (idx k))
    have hle_idx : ∀ k : ℕ, k ≤ idx k := fun k => Nat.rec (Nat.zero_le _)
      (fun k ih => Nat.succ_le_of_lt (_root_.lt_of_le_of_lt ih ((lt_or_eq_of_le (hidx k).1).elim id
        fun heq => ((hidx k).2 (congrArg f heq.symm)).elim))) k
    obtain ⟨q, hq⟩ := h (fun k => f (idx k)) fun k =>
      (monotone_of_succ_le hf (hidx k).1).elim id (fun heq => ((hidx k).2 heq.symm).elim)
    exact ⟨q, ⟨fun _ ⟨n, hn⟩ => hn ▸ le_trans
      (subtype_le_iff.mp (monotone_of_succ_le hf (hle_idx n))) (hq.1 _ ⟨n, rfl⟩),
      fun u hu => hq.2 u fun x ⟨k, hk⟩ => hu x ⟨idx k, hk⟩⟩⟩

end IdealsAndCompleteness

section MorphismsAndSimpleImages

/-- A PO system morphism `α : Q → P`, preserving upper `<`-cones:
`α '' {r | q < r} = {p | α q < p}` for every `q : Q`. -/
@[ext]
structure Hom (Q : Type u) (P : Type v) [PosetOrder Q] [PosetOrder P] where
  /-- Underlying function of the PO system morphism. -/
  toFun : Q → P
  map_gt_image' : ∀ q : Q, toFun '' {r : Q | q < r} = {p : P | toFun q < p}

instance {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P] :
    FunLike (Hom Q P) Q P where
  coe := Hom.toFun; coe_injective α β h := by cases α; cases β; congr

private theorem hom_image_eq_iff {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P]
    (α : Q → P) (q : Q) :
    α '' {r : Q | q < r} = {p : P | α q < p} ↔
      (∀ r : Q, q < r → α q < α r) ∧ (∀ p : P, α q < p → ∃ r : Q, q < r ∧ α r = p) := by
  refine ⟨fun h => ⟨fun r hqr => ?_, fun p hqp => ?_⟩, fun ⟨hmap, hsurj⟩ => ?_⟩
  · have : α r ∈ α '' {r' : Q | q < r'} := ⟨r, hqr, rfl⟩; rwa [h] at this
  · have : p ∈ {p' : P | α q < p'} := hqp; rwa [← h] at this
  · ext p; exact ⟨by rintro ⟨r, hqr, rfl⟩; exact hmap r hqr, hsurj p⟩

/-- Elementwise characterization of PO system morphisms. -/
theorem hom_iff {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P] (α : Q → P) :
    (∀ q : Q, α '' {r : Q | q < r} = {p : P | α q < p}) ↔
      (∀ {q r : Q}, q < r → α q < α r) ∧
        (∀ {q : Q} {p : P}, α q < p → ∃ r : Q, q < r ∧ α r = p) := by
  simp only [hom_image_eq_iff]
  exact ⟨fun h => ⟨fun {q r} => (h q).1 r, fun {q p} => (h q).2 p⟩,
    fun ⟨h₁, h₂⟩ q => ⟨fun r => h₁, fun p => h₂⟩⟩

section
variable {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P]
@[simp, grind =] theorem Hom.map_gt_image (α : Hom Q P) (q : Q) :
    α '' {r : Q | q < r} = {p : P | α q < p} := α.map_gt_image' q

theorem Hom.map_lt (α : Hom Q P) {q r : Q} (hqr : q < r) : α q < α r :=
  ((hom_iff α).mp α.map_gt_image).1 hqr

theorem Hom.exists_lt_of_lt (α : Hom Q P) {q : Q} {p : P} (hqp : α q < p) :
    ∃ r : Q, q < r ∧ α r = p := ((hom_iff α).mp α.map_gt_image).2 hqp

theorem Hom.map_le (α : Hom Q P) {q r : Q} (hqr : le q r) : le (α q) (α r) :=
  hqr.imp α.map_lt (congrArg α)

theorem Hom.lt_iff_of_injective (α : Hom Q P) (hinj : Function.Injective α) {q r : Q} :
    α q < α r ↔ q < r :=
  ⟨fun h => let ⟨_, hqs, hsr⟩ := α.exists_lt_of_lt h; hinj hsr ▸ hqs, α.map_lt⟩
end

/-- Identity morphism on a PO system. -/
def Hom.id (P : Type u) [PosetOrder P] : Hom P P where
  toFun := _root_.id; map_gt_image' q := by ext p; simp

@[simp] theorem Hom.id_apply {P : Type u} [PosetOrder P] (p : P) : Hom.id P p = p := rfl

/-- Composition of PO system morphisms. -/
def Hom.comp {Q : Type u} {P : Type v} {R : Type w}
    [PosetOrder Q] [PosetOrder P] [PosetOrder R] (β : Hom P R) (α : Hom Q P) : Hom Q R where
  toFun := β ∘ α; map_gt_image' q := by rw [Set.image_comp, α.map_gt_image, β.map_gt_image]; rfl

@[simp] theorem Hom.comp_apply {Q : Type u} {P : Type v} {R : Type w}
    [PosetOrder Q] [PosetOrder P] [PosetOrder R]
    (β : Hom P R) (α : Hom Q P) (q : Q) : (β.comp α) q = β (α q) := rfl

/-- An isomorphism of PO systems: a bijection preserving `<` in both directions. -/
structure Iso (Q : Type u) (P : Type v) [PosetOrder Q] [PosetOrder P] extends Q ≃ P where
  map_lt_iff' : ∀ {a b : Q}, toFun a < toFun b ↔ a < b

instance {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P] :
    EquivLike (Iso Q P) Q P where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv; right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

section
variable {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P]
@[ext] theorem Iso.ext {e₁ e₂ : Iso Q P} (h : ∀ q : Q, e₁ q = e₂ q) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem Iso.map_lt_iff (e : Iso Q P) {a b : Q} :
    e a < e b ↔ a < b := e.map_lt_iff'

/-- Coerce a PO system isomorphism to a morphism. -/
def Iso.toHom (e : Iso Q P) : Hom Q P where
  toFun := e
  map_gt_image' q := by
    rw [hom_image_eq_iff]
    exact ⟨fun _ h => e.map_lt_iff.mpr h, fun p h => ⟨e.symm p,
      e.map_lt_iff.mp ((e.toEquiv.apply_symm_apply p).symm ▸ h), e.toEquiv.apply_symm_apply p⟩⟩

@[simp] theorem Iso.toHom_apply (e : Iso Q P) (q : Q) : e.toHom q = e q := rfl

/-- Inverse of a PO system isomorphism. -/
def Iso.symm (e : Iso Q P) : Iso P Q where
  toEquiv := e.toEquiv.symm
  map_lt_iff' {a b} := by
    have h := e.map_lt_iff (a := e.toEquiv.symm a) (b := e.toEquiv.symm b)
    have ha : e (e.toEquiv.symm a) = a := e.toEquiv.apply_symm_apply a
    have hb : e (e.toEquiv.symm b) = b := e.toEquiv.apply_symm_apply b
    rw [ha, hb] at h; exact h.symm

/-- Any bijective PO system morphism is a PO system isomorphism. -/
noncomputable def Hom.toIsoOfBijective (α : Hom Q P) (hα : Function.Bijective α) : Iso Q P where
  toEquiv := Equiv.ofBijective α hα; map_lt_iff' := α.lt_iff_of_injective hα.1
end

/-- Identity isomorphism of a PO system. -/
def Iso.refl (P : Type u) [PosetOrder P] : Iso P P where
  toEquiv := Equiv.refl P; map_lt_iff' := Iff.rfl

@[simp] theorem Iso.refl_apply {P : Type u} [PosetOrder P] (p : P) : Iso.refl P p = p := rfl

/-- Composition of PO system isomorphisms. -/
def Iso.trans {Q : Type u} {P : Type v} {R : Type w}
    [PosetOrder Q] [PosetOrder P] [PosetOrder R] (e₁ : Iso Q P) (e₂ : Iso P R) : Iso Q R where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv; map_lt_iff' := (e₂.map_lt_iff).trans e₁.map_lt_iff

/-- A congruence on a PO system `Q`: an equivalence relation `rel` such that whenever `q < r` and
`rel q s`, there exists `t : Q` with `rel r t` and `s < t`. -/
@[ext]
structure Congruence (Q : Type u) [PosetOrder Q] where
  /-- Underlying equivalence relation of the congruence. -/
  rel : Q → Q → Prop
  iseqv : Equivalence rel
  forth' : ∀ {q r s : Q}, q < r → rel q s → ∃ t : Q, rel r t ∧ s < t

section
variable {Q : Type u} [PosetOrder Q]
instance : CoeFun (Congruence Q) (fun _ => Q → Q → Prop) where coe := Congruence.rel

/-- The `Setoid` underlying a congruence. -/
def Congruence.toSetoid (c : Congruence Q) : Setoid Q := ⟨c.rel, c.iseqv⟩

theorem Congruence.refl (c : Congruence Q) (q : Q) : c q q := c.iseqv.refl q

theorem Congruence.symm (c : Congruence Q) {q r : Q} (h : c q r) : c r q := c.iseqv.symm h

theorem Congruence.trans (c : Congruence Q) {q r s : Q} (h₁ : c q r) (h₂ : c r s) :
    c q s := c.iseqv.trans h₁ h₂

theorem Congruence.forth (c : Congruence Q) {q r s : Q} (hqr : q < r) (hqs : c q s) :
    ∃ t : Q, c r t ∧ s < t := c.forth' hqr hqs

/-- The quotient carrier `Quotient c.toSetoid` of a congruence `c`. -/
abbrev Congruence.Quotient (c : Congruence Q) : Type u := _root_.Quotient c.toSetoid

instance (c : Congruence Q) : LT c.Quotient where
  lt u v := ∃ x y : Q,
    _root_.Quotient.mk c.toSetoid x = u ∧ _root_.Quotient.mk c.toSetoid y = v ∧ x < y

theorem Congruence.mk_lt_mk_iff (c : Congruence Q) (q₁ q₂ : Q) :
    _root_.Quotient.mk c.toSetoid q₁ < _root_.Quotient.mk c.toSetoid q₂ ↔
      ∃ x y : Q, c x q₁ ∧ c y q₂ ∧ x < y :=
  ⟨fun ⟨x, y, hx, hy, hxy⟩ => ⟨x, y, _root_.Quotient.exact hx, _root_.Quotient.exact hy, hxy⟩,
    fun ⟨x, y, hx, hy, hxy⟩ => ⟨x, y, _root_.Quotient.sound hx, _root_.Quotient.sound hy, hxy⟩⟩

theorem Congruence.mk_lt_mk_iff_exists (c : Congruence Q) (q₁ q₂ : Q) :
    _root_.Quotient.mk c.toSetoid q₁ < _root_.Quotient.mk c.toSetoid q₂ ↔
      ∃ y : Q, c y q₂ ∧ q₁ < y := by
  rw [c.mk_lt_mk_iff]
  refine ⟨fun ⟨_, y, hxq, hyq, hxy⟩ => let ⟨t, hyt, hqt⟩ := c.forth hxy hxq;
    ⟨t, c.trans (c.symm hyt) hyq, hqt⟩, fun ⟨y, hy, hqy⟩ => ⟨q₁, y, c.refl q₁, hy, hqy⟩⟩

theorem Congruence.quotient_lt_trans (c : Congruence Q)
    {u v w : c.Quotient} (huv : u < v) (hvw : v < w) : u < w := by
  induction u using _root_.Quotient.inductionOn with | _ q₁ =>
  induction v using _root_.Quotient.inductionOn with | _ q₂ =>
  induction w using _root_.Quotient.inductionOn with | _ q₃ =>
  obtain ⟨y₂, hy₂, hq₁y₂⟩ := (c.mk_lt_mk_iff_exists q₁ q₂).mp huv
  obtain ⟨y₃, hy₃, hq₂y₃⟩ := (c.mk_lt_mk_iff_exists q₂ q₃).mp hvw
  obtain ⟨t, hyt, hy₂t⟩ := c.forth hq₂y₃ (c.symm hy₂)
  exact (c.mk_lt_mk_iff_exists q₁ q₃).mpr
    ⟨t, c.trans (c.symm hyt) hy₃, PosetOrder.lt_trans hq₁y₂ hy₂t⟩

/-- Predicate asserting that the quotient relation `<` on `c.Quotient` is antisymmetric. -/
def Congruence.IsAntisymmetric (c : Congruence Q) : Prop :=
  ∀ ⦃q r : Q⦄,
    _root_.Quotient.mk c.toSetoid q < _root_.Quotient.mk c.toSetoid r →
    _root_.Quotient.mk c.toSetoid r < _root_.Quotient.mk c.toSetoid q → c q r

/-- Package `c.Quotient` as a `PosetOrder` when `c.IsAntisymmetric` holds. -/
@[instance_reducible]
def Congruence.toPosetOrder (c : Congruence Q) (hc : c.IsAntisymmetric) :
    PosetOrder c.Quotient where
  toLT := inferInstance; lt_trans := c.quotient_lt_trans
  lt_antisymm {u v} huv hvu := by
    induction u using _root_.Quotient.inductionOn
    induction v using _root_.Quotient.inductionOn
    exact _root_.Quotient.sound (hc huv hvu)

/-- The canonical surjective quotient morphism `Q → c.Quotient` for an antisymmetric
congruence `c`. -/
def Congruence.mkHom (c : Congruence Q) (hc : c.IsAntisymmetric) :
    @Hom Q c.Quotient _ (c.toPosetOrder hc) :=
  let inst := c.toPosetOrder hc
  @Hom.mk Q c.Quotient _ inst (_root_.Quotient.mk c.toSetoid) fun q => by
    rw [@hom_image_eq_iff Q c.Quotient _ inst]
    refine ⟨fun r hqr => (c.mk_lt_mk_iff_exists q r).mpr ⟨r, c.refl r, hqr⟩, fun u hu => ?_⟩
    induction u using _root_.Quotient.inductionOn with | _ r =>
    obtain ⟨y, hy, hqy⟩ := (c.mk_lt_mk_iff_exists q r).mp hu
    exact ⟨y, hqy, _root_.Quotient.sound hy⟩

theorem Congruence.surjective_mkHom (c : Congruence Q) (hc : c.IsAntisymmetric) :
    Function.Surjective (c.mkHom hc) := _root_.Quotient.mk_surjective
end

/-- The equality congruence on `Q`. -/
def Congruence.eq (Q : Type u) [PosetOrder Q] : Congruence Q where
  rel := Eq; iseqv := eq_equivalence; forth' hqr hqs := ⟨_, rfl, hqs ▸ hqr⟩

@[simp, grind =] theorem Congruence.eq_apply {Q : Type u} [PosetOrder Q] (x y : Q) :
    Congruence.eq Q x y ↔ x = y := Iff.rfl

section
variable {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P]
/-- The kernel congruence `q₁ ~ q₂ ↔ α q₁ = α q₂` of a PO system morphism `α`. -/
def Hom.kerCongruence (α : Hom Q P) : Congruence Q where
  rel q₁ q₂ := α q₁ = α q₂
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  forth' hqr hqs :=
    let ⟨t, hst, htr⟩ := α.exists_lt_of_lt (hqs ▸ α.map_lt hqr); ⟨t, htr.symm, hst⟩

@[simp, grind =] theorem Hom.kerCongruence_apply (α : Hom Q P) (q₁ q₂ : Q) :
    α.kerCongruence q₁ q₂ ↔ α q₁ = α q₂ := Iff.rfl

theorem Hom.isAntisymmetric_kerCongruence (α : Hom Q P) : α.kerCongruence.IsAntisymmetric := by
  intro q r hqr hrq
  obtain ⟨y₁, hy₁, hqy₁⟩ := (α.kerCongruence.mk_lt_mk_iff_exists q r).mp hqr
  obtain ⟨y₂, hy₂, hry₂⟩ := (α.kerCongruence.mk_lt_mk_iff_exists r q).mp hrq
  exact PosetOrder.lt_antisymm
    ((α.kerCongruence_apply y₁ r).mp hy₁ ▸ α.map_lt hqy₁)
    ((α.kerCongruence_apply y₂ q).mp hy₂ ▸ α.map_lt hry₂)

/-- Canonical injective morphism `α.kerCongruence.Quotient → P` factoring `α : Hom Q P`. -/
def Hom.factorHom (α : Hom Q P) :
    @Hom α.kerCongruence.Quotient P
      (α.kerCongruence.toPosetOrder α.isAntisymmetric_kerCongruence) _ :=
  let inst := α.kerCongruence.toPosetOrder α.isAntisymmetric_kerCongruence
  @Hom.mk α.kerCongruence.Quotient P inst _ (_root_.Quotient.lift α fun _ _ h => h) fun u => by
    induction u using _root_.Quotient.inductionOn with | _ q =>
    rw [@hom_image_eq_iff α.kerCongruence.Quotient P inst _]
    refine ⟨fun v huv => ?_, fun p hqp => let ⟨r, hqr, hrp⟩ := α.exists_lt_of_lt hqp;
      ⟨_root_.Quotient.mk _ r, (α.kerCongruence.mk_lt_mk_iff_exists q r).mpr ⟨r, rfl, hqr⟩, hrp⟩⟩
    induction v using _root_.Quotient.inductionOn with | _ r =>
    obtain ⟨y, hy, hqy⟩ := (α.kerCongruence.mk_lt_mk_iff_exists q r).mp huv
    change α q < α r; rw [← (α.kerCongruence_apply y r).mp hy]; exact α.map_lt hqy

theorem Hom.injective_factorHom (α : Hom Q P) : Function.Injective α.factorHom := by
  intro u v huv; induction u using _root_.Quotient.inductionOn
  induction v using _root_.Quotient.inductionOn; exact _root_.Quotient.sound huv

/-- When `α : Hom Q P` is surjective, `α.kerCongruence.Quotient` is isomorphic to `P`. -/
noncomputable def Hom.quotientKerIsoOfSurjective (α : Hom Q P) (hα : Function.Surjective α) :
    @Iso α.kerCongruence.Quotient P
      (α.kerCongruence.toPosetOrder α.isAntisymmetric_kerCongruence) _ :=
  let inst := α.kerCongruence.toPosetOrder α.isAntisymmetric_kerCongruence
  @Hom.toIsoOfBijective α.kerCongruence.Quotient P inst _ α.factorHom
    ⟨α.injective_factorHom, fun p => let ⟨q, hq⟩ := hα p; ⟨_root_.Quotient.mk _ q, hq⟩⟩
end

/-- A congruence `c` on `Q` is antisymmetric iff `c` is the kernel congruence of some morphism
into a PO system. -/
theorem Congruence.isAntisymmetric_iff_exists_hom {Q : Type u} [PosetOrder Q]
    (c : Congruence Q) : c.IsAntisymmetric ↔
      ∃ (P : Type u) (_ : PosetOrder P) (α : Hom Q P), α.kerCongruence = c :=
  ⟨fun hc => ⟨c.Quotient, c.toPosetOrder hc, c.mkHom hc,
    Congruence.ext (funext₂ fun _ _ => propext _root_.Quotient.eq_iff_equiv)⟩,
   fun ⟨_, _, α, h⟩ => h ▸ α.isAntisymmetric_kerCongruence⟩

/-- Universal factorization of morphisms through a surjective morphism. -/
theorem Hom.existsUnique_factor_of_surjective {Q : Type u} {P : Type v} {R : Type w}
    [PosetOrder Q] [PosetOrder P] [PosetOrder R]
    (α : Hom Q P) (hα : Function.Surjective α) (β : Hom Q R)
    (hker : ∀ x y : Q, α x = α y → β x = β y) : ∃! γ : Hom P R, γ.comp α = β := by
  classical
  let g : P → R := fun p => β (Classical.choose (hα p))
  have hg_eq : ∀ q : Q, g (α q) = β q := fun q => hker _ _ (Classical.choose_spec (hα (α q)))
  have hg_hom : ∀ p : P, g '' {p' : P | p < p'} = {r : R | g p < r} := fun p => by
    obtain ⟨q, rfl⟩ := hα p; rw [hom_image_eq_iff]
    exact ⟨fun _ hp => let ⟨q₂, hqq₂, hq₂p⟩ := α.exists_lt_of_lt hp;
        hq₂p ▸ hg_eq q ▸ hg_eq q₂ ▸ β.map_lt hqq₂,
      fun _ hgr => let ⟨q₂, hqq₂, hq₂r⟩ := β.exists_lt_of_lt (hg_eq q ▸ hgr);
        ⟨α q₂, α.map_lt hqq₂, (hg_eq q₂).trans hq₂r⟩⟩
  refine ⟨⟨g, hg_hom⟩, Hom.ext (funext hg_eq), fun γ' hγ' => Hom.ext (funext fun p => ?_)⟩
  obtain ⟨q, rfl⟩ := hα p; exact (DFunLike.congr_fun hγ' q).trans (hg_eq q).symm

/-- A PO system `Q` is simple if its only congruence is equality. -/
def IsSimple (Q : Type u) [PosetOrder Q] : Prop := ∀ c : Congruence Q, c = Congruence.eq Q

@[simp, grind =] theorem isSimple_iff {Q : Type u} [PosetOrder Q] :
    IsSimple Q ↔ ∀ c : Congruence Q, c = Congruence.eq Q := Iff.rfl

theorem IsSimple.injective_hom {Q : Type u} {P : Type v} [PosetOrder Q] [PosetOrder P]
    (hQ : IsSimple Q) (α : Hom Q P) : Function.Injective α := fun q₁ q₂ hq =>
  (Congruence.eq_apply q₁ q₂).mp (hQ α.kerCongruence ▸ (α.kerCongruence_apply q₁ q₂).mpr hq)

/-- The maximum congruence `~_max` on `P`, defined as the reflexive-transitive closure of the
union of all congruences on `P`. -/
def maxCongruence (P : Type u) [PosetOrder P] : Congruence P where
  rel := Relation.ReflTransGen fun x y : P => ∃ c : Congruence P, c x y
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl,
    fun h => Relation.ReflTransGen.recOn h Relation.ReflTransGen.refl fun _ ⟨cg, hbc'⟩ ih =>
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨cg, cg.symm hbc'⟩) ih,
    fun h₁ h₂ => Relation.ReflTransGen.trans h₁ h₂⟩
  forth' {q r s} hqr hqs := by
    induction hqs generalizing r with
    | refl => exact ⟨r, Relation.ReflTransGen.refl, hqr⟩
    | @tail _ _ _ hbs ih =>
      obtain ⟨t₁, hrt₁, hbt₁⟩ := ih hqr; obtain ⟨c, hcbs⟩ := hbs
      obtain ⟨t₂, hct₁t₂, hst₂⟩ := c.forth hbt₁ hcbs
      exact ⟨t₂, Relation.ReflTransGen.tail hrt₁ ⟨c, hct₁t₂⟩, hst₂⟩

theorem le_maxCongruence {P : Type u} [PosetOrder P] (c : Congruence P)
    {x y : P} (h : c x y) : maxCongruence P x y := Relation.ReflTransGen.single ⟨c, h⟩

/-- `maxCongruence P` is an antisymmetric congruence. -/
theorem isAntisymmetric_maxCongruence (P : Type u) [PosetOrder P] :
    (maxCongruence P).IsAntisymmetric := by
  intro q r hqr hrq
  obtain ⟨r₁, hcr₁, hqr₁⟩ := ((maxCongruence P).mk_lt_mk_iff_exists q r).mp hqr
  obtain ⟨q₁, hcq₁, hrq₁⟩ := ((maxCongruence P).mk_lt_mk_iff_exists r q).mp hrq
  let m := maxCongruence P
  let rel : P → P → Prop := fun x y => m x y ∨ (m x q ∧ m r y) ∨ (m x r ∧ m q y)
  have hsymm : ∀ {x y}, rel x y → rel y x := fun h => h.elim (fun h => Or.inl (m.symm h))
    (·.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inr ⟨m.symm hy, m.symm hx⟩))
      (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨m.symm hy, m.symm hx⟩)))
  have htrans : ∀ {x y z}, rel x y → rel y z → rel x z := by
    rintro x y z (hxy | ⟨hx, hy⟩ | ⟨hx, hy⟩) (hyz | ⟨hy', hz⟩ | ⟨hy', hz⟩)
    exacts [Or.inl (m.trans hxy hyz), Or.inr (Or.inl ⟨m.trans hxy hy', hz⟩),
      Or.inr (Or.inr ⟨m.trans hxy hy', hz⟩), Or.inr (Or.inl ⟨hx, m.trans hy hyz⟩),
      Or.inr (Or.inl ⟨hx, hz⟩), Or.inl (m.trans hx hz), Or.inr (Or.inr ⟨hx, m.trans hy hyz⟩),
      Or.inl (m.trans hx hz), Or.inr (Or.inr ⟨hx, hz⟩)]
  have hforth : ∀ {a b s : P}, a < b → rel a s → ∃ t : P, rel b t ∧ s < t := by
    rintro a b s hab (has | ⟨haq, hrs⟩ | ⟨har, hqs⟩)
    · exact (m.forth hab has).imp fun _ h => ⟨Or.inl h.1, h.2⟩
    · obtain ⟨a', hq₁a', hsa'⟩ := m.forth hrq₁ hrs
      exact (m.forth hab (m.trans haq (m.trans (m.symm hcq₁) hq₁a'))).imp fun _ h =>
        ⟨Or.inl h.1, PosetOrder.lt_trans hsa' h.2⟩
    · obtain ⟨a', hr₁a', hsa'⟩ := m.forth hqr₁ hqs
      exact (m.forth hab (m.trans har (m.trans (m.symm hcr₁) hr₁a'))).imp fun _ h =>
        ⟨Or.inl h.1, PosetOrder.lt_trans hsa' h.2⟩
  exact le_maxCongruence ⟨rel, ⟨fun x => Or.inl (m.refl x), hsymm, htrans⟩, hforth⟩
    (Or.inr (Or.inl ⟨m.refl q, m.refl r⟩))

/-- The canonical simple image `s(P) = P / ~_max` of a PO system `P`. -/
abbrev SimpleImage (P : Type u) [PosetOrder P] : Type u := (maxCongruence P).Quotient

instance instPosetOrderSimpleImage (P : Type u) [PosetOrder P] : PosetOrder (SimpleImage P) :=
  (maxCongruence P).toPosetOrder (isAntisymmetric_maxCongruence P)

/-- The canonical surjective morphism `P → SimpleImage P`. -/
def simpleImageHom (P : Type u) [PosetOrder P] : Hom P (SimpleImage P) :=
  (maxCongruence P).mkHom (isAntisymmetric_maxCongruence P)

theorem surjective_simpleImageHom (P : Type u) [PosetOrder P] :
    Function.Surjective (simpleImageHom P) :=
  (maxCongruence P).surjective_mkHom (isAntisymmetric_maxCongruence P)

/-- The simple image `SimpleImage P` is a simple PO system. -/
theorem isSimple_simpleImage (P : Type u) [PosetOrder P] : IsSimple (SimpleImage P) := by
  intro c; ext u v; rw [Congruence.eq_apply]
  refine ⟨fun huv => ?_, fun h => h ▸ c.refl u⟩
  induction u using _root_.Quotient.inductionOn with | _ q =>
  induction v using _root_.Quotient.inductionOn with | _ r =>
  exact _root_.Quotient.sound (le_maxCongruence
    { rel := fun x y => c (simpleImageHom P x) (simpleImageHom P y)
      iseqv := ⟨fun _ => c.refl _, fun h => c.symm h, fun h₁ h₂ => c.trans h₁ h₂⟩
      forth' := fun hxy hxz => by
        obtain ⟨w, hyw, hzw⟩ := c.forth ((simpleImageHom P).map_lt hxy) hxz
        obtain ⟨t, hzt, htw⟩ := (simpleImageHom P).exists_lt_of_lt hzw
        exact ⟨t, htw ▸ hyw, hzt⟩ } huv)

/-- A PO system `Q` is simple iff every morphism out of `Q` is injective. -/
theorem isSimple_iff_injective_hom {Q : Type u} [PosetOrder Q] :
    IsSimple Q ↔ ∀ (P : Type u) [PosetOrder P] (α : Hom Q P), Function.Injective α := by
  refine ⟨fun hQ P _ α => hQ.injective_hom α, fun hinj c => ?_⟩
  have hsim : Function.Injective (simpleImageHom Q) := hinj (SimpleImage Q) (simpleImageHom Q)
  ext x y; rw [Congruence.eq_apply]
  exact ⟨fun h => hsim (_root_.Quotient.sound (le_maxCongruence c h)), fun h => h ▸ c.refl x⟩

/-- Any morphism `P → SimpleImage P` coincides with `simpleImageHom P`. -/
theorem hom_simpleImage_eq (P : Type u) [PosetOrder P] (α : Hom P (SimpleImage P)) :
    α = simpleImageHom P := by
  let R : SimpleImage P → SimpleImage P → Prop := fun u v =>
    ∃ p : P, α p = u ∧ simpleImageHom P p = v
  let c : Congruence (SimpleImage P) :=
    { rel := Relation.ReflTransGen fun u v => R u v ∨ R v u
      iseqv := ⟨fun _ => Relation.ReflTransGen.refl,
        fun h => Relation.ReflTransGen.recOn h Relation.ReflTransGen.refl
          fun _ hbd ih => Relation.ReflTransGen.trans (Relation.ReflTransGen.single hbd.symm) ih,
        fun h₁ h₂ => Relation.ReflTransGen.trans h₁ h₂⟩
      forth' := fun {u v w} huv huw => by
        induction huw generalizing v with
        | refl => exact ⟨v, Relation.ReflTransGen.refl, huv⟩
        | @tail _ _ _ hbw ih =>
          obtain ⟨t₁, hvt₁, hbt₁⟩ := ih huv
          rcases hbw with ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
          · obtain ⟨q, hpq, hqt₁⟩ := α.exists_lt_of_lt hbt₁
            exact ⟨simpleImageHom P q, .tail hvt₁ (Or.inl ⟨q, hqt₁, rfl⟩),
              (simpleImageHom P).map_lt hpq⟩
          · obtain ⟨q, hpq, hqt₁⟩ := (simpleImageHom P).exists_lt_of_lt hbt₁
            exact ⟨α q, .tail hvt₁ (Or.inr ⟨q, rfl, hqt₁⟩), α.map_lt hpq⟩ }
  ext p; exact (Congruence.eq_apply _ _).mp
    (isSimple_simpleImage P c ▸ Relation.ReflTransGen.single (Or.inl ⟨p, rfl, rfl⟩))

/-- Uniqueness of the surjective morphism `P → SimpleImage P`. -/
theorem unique_surjective_hom_simpleImage (P : Type u) [PosetOrder P]
    (α : Hom P (SimpleImage P)) (_hα : Function.Surjective α) :
    α = simpleImageHom P := hom_simpleImage_eq P α

/-- `SimpleImage P` admits no nontrivial automorphism. -/
theorem eq_refl_of_iso_simpleImage (P : Type u) [PosetOrder P]
    (σ : Iso (SimpleImage P) (SimpleImage P)) : σ = Iso.refl (SimpleImage P) := by
  have hcomp := hom_simpleImage_eq P (σ.toHom.comp (simpleImageHom P))
  ext u; obtain ⟨p, rfl⟩ := surjective_simpleImageHom P u; exact DFunLike.congr_fun hcomp p

/-- Universal factorization of any surjective morphism `β : P → Q` through `simpleImageHom P`. -/
theorem existsUnique_factor_simpleImage {P : Type u} {Q : Type v}
    [PosetOrder P] [PosetOrder Q] (β : Hom P Q) (hβ : Function.Surjective β) :
    ∃! γ : Hom Q (SimpleImage P), Function.Surjective γ ∧ γ.comp β = simpleImageHom P := by
  obtain ⟨γ, hγ_comp, hγ_uniq⟩ := Hom.existsUnique_factor_of_surjective β hβ (simpleImageHom P)
    fun x y h => _root_.Quotient.sound (le_maxCongruence β.kerCongruence h)
  refine ⟨γ, ⟨fun u => let ⟨p, hp⟩ := surjective_simpleImageHom P u;
      ⟨β p, (DFunLike.congr_fun hγ_comp p).trans hp⟩, hγ_comp⟩, fun γ' ⟨_, hγ'⟩ => hγ_uniq γ' hγ'⟩

/-- Uniqueness up to unique isomorphism: any simple PO system `S` admitting a surjective morphism
`β : P → S` is uniquely isomorphic to `SimpleImage P` compatibly with `simpleImageHom P`. -/
theorem existsUnique_iso_simpleImage_of_isSimple (P S : Type u)
    [PosetOrder P] [PosetOrder S] (hS : IsSimple S)
    (β : Hom P S) (hβ : Function.Surjective β) :
    ∃! e : Iso S (SimpleImage P), e.toHom.comp β = simpleImageHom P := by
  obtain ⟨γ, ⟨hγ_surj, hγ_comp⟩, hγ_uniq⟩ := existsUnique_factor_simpleImage β hβ
  refine ⟨γ.toIsoOfBijective ⟨hS.injective_hom γ, hγ_surj⟩, hγ_comp, fun e' he' => ?_⟩
  ext s; exact DFunLike.congr_fun (hγ_uniq e'.toHom ⟨e'.toEquiv.surjective, he'⟩) s
end MorphismsAndSimpleImages
section Witnesses
/-- A two-element PO system with one reflexive element `loop` and one irreflexive element `iso`. -/
inductive TwoPoint : Type | loop | iso deriving DecidableEq

instance : PosetOrder TwoPoint where
  lt a _ := a = TwoPoint.loop; lt_trans hab _ := hab; lt_antisymm hab hba := by rw [hab, hba]

theorem mem_reflexiveSet_twoPoint_loop : TwoPoint.loop ∈ reflexiveSet TwoPoint := rfl

theorem mem_irreflexiveSet_twoPoint_iso : TwoPoint.iso ∈ irreflexiveSet TwoPoint := by
  intro h; cases h

theorem isSimple_twoPoint : IsSimple TwoPoint := by
  intro c; ext a b; rw [Congruence.eq_apply]; refine ⟨fun hab => ?_, fun hab => hab ▸ c.refl a⟩
  rcases a with _ | _ <;> rcases b with _ | _
  · rfl
  · obtain ⟨_, _, h⟩ := c.forth (q := .loop) (r := .iso) (s := .iso) rfl hab; cases h
  · obtain ⟨_, _, h⟩ := c.forth (q := .loop) (r := .iso) (s := .iso) rfl (c.symm hab); cases h
  · rfl

/-- A two-element reflexive chain (`0 < 0`, `0 < 1`, `1 < 1`) providing a non-simple PO system. -/
structure TwoReflexiveChain : Type where
  /-- Underlying `Fin 2` index. -/
  val : Fin 2
  deriving DecidableEq

instance : PosetOrder TwoReflexiveChain where
  lt a b := a.val ≤ b.val; lt_trans := _root_.le_trans
  lt_antisymm hab hba := by
    cases ‹TwoReflexiveChain›; cases ‹TwoReflexiveChain›; congr; exact _root_.le_antisymm hab hba

theorem not_isSimple_twoReflexiveChain : ¬ IsSimple TwoReflexiveChain := fun h =>
  Fin.zero_ne_one (congrArg TwoReflexiveChain.val ((Congruence.eq_apply (⟨0⟩ : TwoReflexiveChain)
    ⟨1⟩).mp (h ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
      fun {_ _ s} _ _ => ⟨s, trivial, _root_.le_refl s.val⟩⟩ ▸ trivial)))

private theorem withTop_le_of_posetLe {a b : WithTop ℕ}
    (h : @le (WithTop ℕ) (PartialOrder.toPosetOrder (WithTop ℕ)) a b) : a ≤ b :=
  h.elim _root_.le_of_lt (fun e => e ▸ _root_.le_refl _)

/-- In `WithTop ℕ`, every natural number is compact. -/
theorem isCompact_coe_withTop_nat (n : ℕ) :
    @IsCompact (WithTop ℕ) (PartialOrder.toPosetOrder (WithTop ℕ)) (n : WithTop ℕ) := by
  let inst := PartialOrder.toPosetOrder (WithTop ℕ)
  intro J s hs hns; have hle_ns : (n : WithTop ℕ) ≤ s := withTop_le_of_posetLe hns
  by_contra hnJ
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := J.nonempty
    have h0x : ((0 : ℕ) : WithTop ℕ) ≤ x := by
      cases x with | top => exact le_top | coe m => exact WithTop.coe_le_coe.mpr (Nat.zero_le m)
    exact (eq_or_lt_of_le h0x).elim (fun h => hnJ (h ▸ hx))
      (fun h => hnJ (@Ideal.lower (WithTop ℕ) inst J ((0 : ℕ) : WithTop ℕ) x (Or.inl h) hx))
  | succ k _ =>
    have hub : ∀ x ∈ J.carrier, @le (WithTop ℕ) inst x (k : WithTop ℕ) := by
      intro x hx; cases x with
      | top => exact (hnJ (@Ideal.lower (WithTop ℕ) inst J ((k + 1 : ℕ) : WithTop ℕ) ⊤
          (Or.inl (WithTop.coe_lt_top (k + 1))) hx)).elim
      | coe m =>
        rcases lt_or_ge m (k + 1) with hm | hm
        · exact (eq_or_lt_of_le (Nat.lt_succ_iff.mp hm)).elim (fun h => Or.inr (congrArg _ h))
            (fun h => Or.inl (WithTop.coe_lt_coe.mpr h))
        · exact (eq_or_lt_of_le (WithTop.coe_le_coe.mpr hm)).elim (fun h => (hnJ (h ▸ hx)).elim)
            (fun h => (hnJ (@Ideal.lower (WithTop ℕ) inst J ((k + 1 : ℕ) : WithTop ℕ)
              (m : WithTop ℕ) (Or.inl h) hx)).elim)
    exact Nat.not_succ_le_self k (WithTop.coe_le_coe.mp
      (_root_.le_trans hle_ns (withTop_le_of_posetLe (hs.2 (k : WithTop ℕ) hub))))

/-- In `WithTop ℕ`, the top element `⊤` is not separated. -/
theorem not_isSeparated_top_withTop_nat :
    @IsSeparated (WithTop ℕ) (PartialOrder.toPosetOrder (WithTop ℕ)) (⊤ : WithTop ℕ) → False := by
  let inst := PartialOrder.toPosetOrder (WithTop ℕ)
  intro hsep
  let J : @Ideal (WithTop ℕ) inst :=
    { carrier := {x : WithTop ℕ | ∃ n : ℕ, x = n}, nonempty' := ⟨(0 : ℕ), 0, rfl⟩,
      lower' := fun x _ hxy ⟨m, hm⟩ => by
        subst hm; have hle := withTop_le_of_posetLe hxy
        cases x with
        | top => exact (WithTop.top_ne_coe (top_le_iff.mp hle).symm).elim
        | coe k => exact ⟨k, rfl⟩
      directed' := fun _ ⟨m, hm⟩ _ ⟨n, hn⟩ => by
        subst hm; subst hn
        exact ⟨((max m n + 1 : ℕ) : WithTop ℕ), ⟨max m n + 1, rfl⟩,
          Or.inl (WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le (le_max_left m n))),
          Or.inl (WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le (le_max_right m n)))⟩ }
  obtain ⟨_, hm⟩ := hsep J ⟨fun x _ => (eq_or_lt_of_le (le_top : x ≤ ⊤)).elim Or.inr Or.inl,
    fun u hu => by cases u with
      | top => exact Or.inr rfl
      | coe m => exact False.elim ((hu ((m + 1 : ℕ) : WithTop ℕ) ⟨m + 1, rfl⟩).elim
          (fun h => Nat.not_succ_le_self m (WithTop.coe_lt_coe.mp h).le)
          (fun h => Nat.succ_ne_self m (WithTop.coe_inj.mp h)))⟩
  exact WithTop.top_ne_coe hm

private theorem exists_lower_bound_int_of_finite (F : Set ℤ) (hF : F.Finite) :
    ∃ b : ℤ, ∀ f ∈ F, b ≤ f := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ h => False.elim h⟩
  | @insert a s _ _ ih =>
    obtain ⟨b, hb⟩ := ih; exact ⟨min a b, fun f hf =>
      hf.elim (fun h => h ▸ min_le_left _ _) (fun h => _root_.le_trans (min_le_right _ _) (hb f h))⟩

/-- In `(ℤ, <)`, `{0}` has no finite foundation. -/
theorem not_hasFiniteFoundation_singleton_int :
    @HasFiniteFoundation ℤ (PartialOrder.toPosetOrder ℤ) ({(0 : ℤ)} : Set ℤ) → False := by
  let inst := PartialOrder.toPosetOrder ℤ
  rintro ⟨F, hF_fin, _, hF_sub⟩
  obtain ⟨b, hb⟩ := exists_lower_bound_int_of_finite F hF_fin
  obtain ⟨f, hf, hfn⟩ := hF_sub (⟨0, rfl, Or.inl (by omega)⟩ :
    (-(Int.natAbs b + 1 : ℕ) : ℤ) ∈ @lowerClosure ℤ inst {0})
  have hfn_le : f ≤ -(Int.natAbs b + 1 : ℕ) := hfn.elim _root_.le_of_lt (· ▸ _root_.le_refl _)
  have hbf := hb f hf; omega

/-- Congruence on `ℤ × Bool` whose quotient relation `<` fails antisymmetry. -/
theorem exists_congruence_not_isAntisymmetric :
    ∃ (Q : Type) (_ : PosetOrder Q) (c : Congruence Q), ¬ c.IsAntisymmetric := by
  let inst : PosetOrder (ℤ × Bool) :=
    { lt := fun a b => a.1 < b.1, lt_trans := Int.lt_trans,
      lt_antisymm := fun hab hba => (Int.lt_asymm hab hba).elim }
  let c : @Congruence (ℤ × Bool) inst :=
    { rel := fun a b => a.2 = b.2,
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩,
      forth' := fun {_ r s} _ _ => ⟨(s.1 + 1, r.2), rfl, Int.lt_succ s.1⟩ }
  exact ⟨ℤ × Bool, inst, c, fun hc => Bool.false_ne_true (hc
    ((@Congruence.mk_lt_mk_iff_exists (ℤ × Bool) inst c ((0 : ℤ), false) ((0 : ℤ), true)).mpr
      ⟨((1 : ℤ), true), rfl, by decide⟩)
    ((@Congruence.mk_lt_mk_iff_exists (ℤ × Bool) inst c ((0 : ℤ), true) ((0 : ℤ), false)).mpr
      ⟨((1 : ℤ), false), rfl, by decide⟩))⟩
end Witnesses
end PosetOrder
end Order
