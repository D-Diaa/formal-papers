module

public import PaperLib.Order.WellQuasiOrder.Basic
public import PaperLib.Order.WellQuasiOrder.Higman
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Lattice

/-!
# Normed Well-Quasi-Orders, Powerset Extensions, Strong Reflections, and Length Functions

This module develops the general theory of normed quasi-orders (`Order.NormedQuasiOrder`), normed
well-quasi-orders (`Order.IsNormedWQO`), product and disjoint-union constructions, finite majoring
and minoring powerset extensions (`Order.MajoringFinset`, `Order.MinoringFinset`), order
reflections and norm-decreasing strong reflections (`Order.IsReflection`,
`Order.IsStrongReflection`), normed order isomorphisms (`Order.NormedOrderIso`), control functions
(`Order.IsControlFunction`), finite controlled bad sequences (`Order.IsControlledBadList`), König
finiteness of controlled bad sequences, and maximum bad-sequence length and norm functions
(`Order.badSeqLength`, `Order.badSeqMaxNorm`).

## Main declarations

* `Order.NormedQuasiOrder`, `Order.IsNormedWQO`: preorders equipped with a proper natural-valued
  norm whose sublevel sets `{q | norm q ≤ n}` are all finite, and their well-quasi-ordered
  specialization.
* `Nat.instNormedQuasiOrder`, `Prod.instNormedQuasiOrder`, `Pi.instNormedQuasiOrder`,
  `Sum.instNormedQuasiOrder`, `Sigma.instNormedQuasiOrder`: standard natural, $\ell^\infty$-product,
  and disjoint-union normed quasi-order instances, together with `WellQuasiOrderedLE` preservation
  (including Dickson's lemma `Pi.instWellQuasiOrderedLE`).
* `Order.MajoringFinset`, `Order.MinoringFinset`, `Order.powerNorm`: finite powerset extensions
  under the Hoare majoring order ($B \subseteq {\downarrow} C$) and Smyth minoring order
  ($C \subseteq {\uparrow} B$) equipped with the maximum-cardinality-and-element norm, together with
  well-quasi-ordering of `Order.MajoringFinset` via Higman's lemma and disjoint-sum preservation for
  `Order.MinoringFinset`.
* `Order.IsReflection`, `Order.IsStrongReflection`, `Order.NormedOrderIso`: order-reflecting maps,
  norm-decreasing strong reflections, and norm-preserving order isomorphisms, with functorial
  lifting across products, sums, majoring finsets, and minoring finsets.
* `Order.IsControlFunction`, `Order.IsBadList`, `Order.IsControlledBadList`, `Order.badSeqLength`,
  `Order.badSeqMaxNorm`: $(f, t)$-controlled finite bad sequences, König finiteness
  `Order.finite_isControlledBadList`, exact evaluation `Order.badSeqLength_nat` on $\mathbb{N}$,
  norm bound `Order.badSeqMaxNorm_le_iterate`, and length monotonicity under strong reflections
  `Order.IsStrongReflection.badSeqLength_le`.
-/

public section

namespace Order

section CoreDefs

/-- A normed quasi-order is a preordered type `Q` equipped with a proper norm `norm : Q → ℕ` such
that every norm sublevel set `{q : Q | norm q ≤ n}` is finite. -/
class NormedQuasiOrder (Q : Type*) extends Preorder Q where
  /-- Proper natural-number norm measuring element size. -/
  norm : Q → ℕ
  /-- Properness: for every bound `n : ℕ`, only finitely many elements have norm at most `n`. -/
  finite_le_norm : ∀ n : ℕ, {q : Q | norm q ≤ n}.Finite

/-- Convenience alias for `NormedQuasiOrder.norm`. -/
abbrev nqoNorm {Q : Type*} [NormedQuasiOrder Q] (q : Q) : ℕ :=
  NormedQuasiOrder.norm q

@[simp]
theorem nqoNorm_eq_norm {Q : Type*} [NormedQuasiOrder Q] (q : Q) :
    nqoNorm q = NormedQuasiOrder.norm q := rfl

/-- Every exact norm fiber `{q : Q | norm q = n}` in a normed quasi-order is finite. -/
theorem NormedQuasiOrder.finite_eq_norm (Q : Type*) [NormedQuasiOrder Q] (n : ℕ) :
    {q : Q | NormedQuasiOrder.norm q = n}.Finite :=
  (NormedQuasiOrder.finite_le_norm (Q := Q) n).subset fun _ h ↦ le_of_eq h

/-- A normed quasi-order `Q` is a normed well-quasi-order when its underlying preorder satisfies
`WellQuasiOrderedLE Q`. -/
def IsNormedWQO (Q : Type*) [NormedQuasiOrder Q] : Prop :=
  WellQuasiOrderedLE Q

@[simp]
theorem isNormedWQO_iff (Q : Type*) [NormedQuasiOrder Q] :
    IsNormedWQO Q ↔ WellQuasiOrderedLE Q := Iff.rfl

end CoreDefs

end Order

section StandardConstructions

/-- The natural numbers with standard order `≤` and identity norm `n ↦ n` form a normed
quasi-order. -/
instance Nat.instNormedQuasiOrder : Order.NormedQuasiOrder ℕ where
  norm n := n
  finite_le_norm n := Set.finite_le_nat n

@[simp]
theorem Nat.normedQuasiOrder_norm (n : ℕ) : Order.NormedQuasiOrder.norm n = n := rfl

/-- The standard normed quasi-order on `ℕ` is a normed well-quasi-order. -/
theorem Nat.isNormedWQO : Order.IsNormedWQO ℕ :=
  show WellQuasiOrderedLE ℕ from inferInstance

/-- Any finite preordered type equipped with the zero norm forms a normed quasi-order. -/
@[instance_reducible]
def Order.NormedQuasiOrder.ofFinite (Q : Type*) [Preorder Q] [Finite Q] :
    Order.NormedQuasiOrder Q where
  norm _ := 0
  finite_le_norm _ := Set.toFinite _

/-- Binary product of two `WellQuasiOrderedLE` types satisfies `WellQuasiOrderedLE`. -/
instance Prod.instWellQuasiOrderedLE {P Q : Type*} [LE P] [LE Q]
    [WellQuasiOrderedLE P] [WellQuasiOrderedLE Q] : WellQuasiOrderedLE (P × Q) :=
  ⟨wellQuasiOrdered_le.prod_rel wellQuasiOrdered_le⟩

/-- Indexed finite product (Dickson's lemma) of `WellQuasiOrderedLE` types satisfies
`WellQuasiOrderedLE`. -/
instance Pi.instWellQuasiOrderedLE {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LE (X i)] [∀ i, WellQuasiOrderedLE (X i)] : WellQuasiOrderedLE (∀ i, X i) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, WellQuasiOrdered (fun f g : ∀ i, X i ↦ ∀ i ∈ s, f i ≤ g i) by
    refine ⟨(this Finset.univ).mono fun f g h i ↦ h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact fun f ↦ ⟨0, 1, Nat.zero_lt_one, fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
  | @insert a s ha ih =>
    have hprod : WellQuasiOrdered
        (fun p q : X a × (∀ i, X i) ↦ p.1 ≤ q.1 ∧ ∀ i ∈ s, p.2 i ≤ q.2 i) :=
      wellQuasiOrdered_le.prod_rel ih
    exact hprod.onFun (fun f ↦ (f a, f)) fun f g h i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact h.1
      · exact h.2 i his

/-- Binary direct product of normed quasi-orders equipped with the $\ell^\infty$ maximum norm. -/
instance Prod.instNormedQuasiOrder {P Q : Type*}
    [Order.NormedQuasiOrder P] [Order.NormedQuasiOrder Q] :
    Order.NormedQuasiOrder (P × Q) where
  norm p := max (Order.NormedQuasiOrder.norm p.1) (Order.NormedQuasiOrder.norm p.2)
  finite_le_norm n := by
    classical
    have hP := Order.NormedQuasiOrder.finite_le_norm (Q := P) n
    have hQ := Order.NormedQuasiOrder.finite_le_norm (Q := Q) n
    refine (hP.toFinset ×ˢ hQ.toFinset).finite_toSet.subset ?_
    rintro ⟨a, b⟩ h
    change max (Order.NormedQuasiOrder.norm a) (Order.NormedQuasiOrder.norm b) ≤ n at h
    rw [Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

@[simp]
theorem Prod.normedQuasiOrder_norm {P Q : Type*}
    [Order.NormedQuasiOrder P] [Order.NormedQuasiOrder Q] (p : P × Q) :
    Order.NormedQuasiOrder.norm p =
      max (Order.NormedQuasiOrder.norm p.1) (Order.NormedQuasiOrder.norm p.2) := rfl

/-- Indexed finite direct product of normed quasi-orders equipped with the $\ell^\infty$ supremum
norm. -/
instance Pi.instNormedQuasiOrder {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Order.NormedQuasiOrder (X i)] : Order.NormedQuasiOrder (∀ i, X i) where
  norm f := Finset.univ.sup fun i ↦ Order.NormedQuasiOrder.norm (f i)
  finite_le_norm n := by
    classical
    let F (i : ι) : Finset (X i) := (Order.NormedQuasiOrder.finite_le_norm (Q := X i) n).toFinset
    refine (Fintype.piFinset F).finite_toSet.subset ?_
    intro f hf
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Set.Finite.mem_toFinset]
    exact (Finset.le_sup (f := fun j ↦ Order.NormedQuasiOrder.norm (f j))
      (Finset.mem_univ i)).trans hf

@[simp]
theorem Pi.normedQuasiOrder_norm {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Order.NormedQuasiOrder (X i)] (f : ∀ i, X i) :
    Order.NormedQuasiOrder.norm f = Finset.univ.sup fun i ↦ Order.NormedQuasiOrder.norm (f i) :=
  rfl

/-- Binary disjoint sum `P ⊕ Q` of normed quasi-orders with fiberwise norm. -/
instance Sum.instNormedQuasiOrder {P Q : Type*}
    [Order.NormedQuasiOrder P] [Order.NormedQuasiOrder Q] :
    Order.NormedQuasiOrder (P ⊕ Q) where
  norm := Sum.elim Order.NormedQuasiOrder.norm Order.NormedQuasiOrder.norm
  finite_le_norm n := by
    refine (((Order.NormedQuasiOrder.finite_le_norm (Q := P) n).image Sum.inl).union
      ((Order.NormedQuasiOrder.finite_le_norm (Q := Q) n).image Sum.inr)).subset ?_
    rintro (a | b) h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨b, h, rfl⟩

@[simp]
theorem Sum.normedQuasiOrder_norm_inl {P Q : Type*}
    [Order.NormedQuasiOrder P] [Order.NormedQuasiOrder Q] (a : P) :
    Order.NormedQuasiOrder.norm (Sum.inl a : P ⊕ Q) = Order.NormedQuasiOrder.norm a := rfl

@[simp]
theorem Sum.normedQuasiOrder_norm_inr {P Q : Type*}
    [Order.NormedQuasiOrder P] [Order.NormedQuasiOrder Q] (b : Q) :
    Order.NormedQuasiOrder.norm (Sum.inr b : P ⊕ Q) = Order.NormedQuasiOrder.norm b := rfl

/-- Finite indexed disjoint union `Σ i, X i` of normed quasi-orders with fiberwise norm. -/
instance Sigma.instNormedQuasiOrder {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, Order.NormedQuasiOrder (X i)] : Order.NormedQuasiOrder (Σ i, X i) where
  norm p := Order.NormedQuasiOrder.norm p.2
  finite_le_norm n := by
    classical
    cases nonempty_fintype ι
    let F (i : ι) : Finset (X i) := (Order.NormedQuasiOrder.finite_le_norm (Q := X i) n).toFinset
    refine ((Finset.univ : Finset ι).sigma F).finite_toSet.subset ?_
    rintro ⟨i, x⟩ hx
    rw [Finset.mem_coe, Finset.mem_sigma]
    exact ⟨Finset.mem_univ i, (Set.Finite.mem_toFinset _).mpr hx⟩

@[simp]
theorem Sigma.normedQuasiOrder_norm {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, Order.NormedQuasiOrder (X i)] (i : ι) (x : X i) :
    Order.NormedQuasiOrder.norm (⟨i, x⟩ : Σ j, X j) = Order.NormedQuasiOrder.norm x := rfl

end StandardConstructions

namespace Order

section PowersetExtensions

/-- Power norm on `Finset Q`, defined as $\max(|B|, \sup_{b \in B} \|b\|)$. -/
def powerNorm {Q : Type*} [NormedQuasiOrder Q] (B : Finset Q) : ℕ :=
  max B.card (B.sup NormedQuasiOrder.norm)

@[simp]
theorem powerNorm_empty {Q : Type*} [NormedQuasiOrder Q] :
    powerNorm (∅ : Finset Q) = 0 := by
  simp [powerNorm]

theorem card_le_powerNorm {Q : Type*} [NormedQuasiOrder Q] (B : Finset Q) :
    B.card ≤ powerNorm B :=
  le_max_left _ _

theorem norm_le_powerNorm_of_mem {Q : Type*} [NormedQuasiOrder Q] {B : Finset Q} {b : Q}
    (hb : b ∈ B) : NormedQuasiOrder.norm b ≤ powerNorm B :=
  (Finset.le_sup (f := NormedQuasiOrder.norm) hb).trans (le_max_right _ _)

/-- Sublevel finiteness for `Order.powerNorm` over any normed quasi-order. -/
theorem finite_le_powerNorm (Q : Type*) [NormedQuasiOrder Q] (n : ℕ) :
    {B : Finset Q | powerNorm B ≤ n}.Finite := by
  classical
  have hS := NormedQuasiOrder.finite_le_norm (Q := Q) n
  refine (hS.toFinset.powerset : Finset (Finset Q)).finite_toSet.subset ?_
  intro B hB
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro b hb
  rw [Set.Finite.mem_toFinset]
  exact (norm_le_powerNorm_of_mem hb).trans hB

/-- Finite subsets of `Q` ordered by the Hoare majoring quasi-order
$B \preccurlyeq_{\mathrm{maj}} C \iff \forall b \in B,\, \exists c \in C,\, b \le c$. -/
@[ext]
structure MajoringFinset (Q : Type*) where
  /-- Underlying finite subset of `Q`. -/
  toFinset : Finset Q

/-- Finite subsets of `Q` ordered by the Smyth minoring quasi-order
$B \preccurlyeq_{\mathrm{min}} C \iff \forall c \in C,\, \exists b \in B,\, b \le c$. -/
@[ext]
structure MinoringFinset (Q : Type*) where
  /-- Underlying finite subset of `Q`. -/
  toFinset : Finset Q

instance MajoringFinset.instPreorder {Q : Type*} [Preorder Q] : Preorder (MajoringFinset Q) where
  le B C := ∀ b ∈ B.toFinset, ∃ c ∈ C.toFinset, b ≤ c
  le_refl B b hb := ⟨b, hb, le_rfl⟩
  le_trans A B C hAB hBC a ha := by
    obtain ⟨b, hb, hab⟩ := hAB a ha
    obtain ⟨c, hc, hbc⟩ := hBC b hb
    exact ⟨c, hc, hab.trans hbc⟩

@[simp]
theorem MajoringFinset.le_iff {Q : Type*} [Preorder Q] {B C : MajoringFinset Q} :
    B ≤ C ↔ ∀ b ∈ B.toFinset, ∃ c ∈ C.toFinset, b ≤ c := Iff.rfl

instance MinoringFinset.instPreorder {Q : Type*} [Preorder Q] : Preorder (MinoringFinset Q) where
  le B C := ∀ c ∈ C.toFinset, ∃ b ∈ B.toFinset, b ≤ c
  le_refl B c hc := ⟨c, hc, le_rfl⟩
  le_trans A B C hAB hBC c hc := by
    obtain ⟨b, hb, hbc⟩ := hBC c hc
    obtain ⟨a, ha, hab⟩ := hAB b hb
    exact ⟨a, ha, hab.trans hbc⟩

@[simp]
theorem MinoringFinset.le_iff {Q : Type*} [Preorder Q] {B C : MinoringFinset Q} :
    B ≤ C ↔ ∀ c ∈ C.toFinset, ∃ b ∈ B.toFinset, b ≤ c := Iff.rfl

instance MajoringFinset.instNormedQuasiOrder {Q : Type*} [NormedQuasiOrder Q] :
    NormedQuasiOrder (MajoringFinset Q) where
  norm B := powerNorm B.toFinset
  finite_le_norm n := by
    refine ((finite_le_powerNorm Q n).image MajoringFinset.mk).subset ?_
    rintro ⟨B⟩ hB
    exact ⟨B, hB, rfl⟩

@[simp]
theorem MajoringFinset.norm_mk {Q : Type*} [NormedQuasiOrder Q] (B : Finset Q) :
    NormedQuasiOrder.norm (MajoringFinset.mk B) = powerNorm B := rfl

instance MinoringFinset.instNormedQuasiOrder {Q : Type*} [NormedQuasiOrder Q] :
    NormedQuasiOrder (MinoringFinset Q) where
  norm B := powerNorm B.toFinset
  finite_le_norm n := by
    refine ((finite_le_powerNorm Q n).image MinoringFinset.mk).subset ?_
    rintro ⟨B⟩ hB
    exact ⟨B, hB, rfl⟩

@[simp]
theorem MinoringFinset.norm_mk {Q : Type*} [NormedQuasiOrder Q] (B : Finset Q) :
    NormedQuasiOrder.norm (MinoringFinset.mk B) = powerNorm B := rfl

/-- If `Q` is well-quasi-ordered, then `MajoringFinset Q` is well-quasi-ordered (via Higman's
lemma on finite list enumerations). -/
instance MajoringFinset.instWellQuasiOrderedLE {Q : Type*} [Preorder Q] [WellQuasiOrderedLE Q] :
    WellQuasiOrderedLE (MajoringFinset Q) := by
  refine ⟨fun f ↦ ?_⟩
  have hHig : WellQuasiOrdered (DominatedSubword (· ≤ · : Q → Q → Prop)) :=
    wellQuasiOrdered_dominatedSubword_le
  obtain ⟨i, j, hij, hdom⟩ := hHig (fun n ↦ (f n).toFinset.toList)
  refine ⟨i, j, hij, fun b hb ↦ ?_⟩
  have hb_list : b ∈ (f i).toFinset.toList := Finset.mem_toList.mpr hb
  obtain ⟨c, hc_list, hbc⟩ := hdom.exists_mem_right hb_list
  exact ⟨c, Finset.mem_toList.mp hc_list, hbc⟩

/-- Disjoint sums preserve the minoring WQO property: if `MinoringFinset P` and `MinoringFinset Q`
are well-quasi-ordered, then so is `MinoringFinset (P ⊕ Q)`. -/
theorem MinoringFinset.wellQuasiOrderedLE_sum {P Q : Type*} [Preorder P] [Preorder Q]
    [WellQuasiOrderedLE (MinoringFinset P)] [WellQuasiOrderedLE (MinoringFinset Q)] :
    WellQuasiOrderedLE (MinoringFinset (P ⊕ Q)) := by
  classical
  let projP (S : MinoringFinset (P ⊕ Q)) : MinoringFinset P :=
    ⟨S.toFinset.biUnion fun | Sum.inl a => {a} | Sum.inr _ => ∅⟩
  let projQ (S : MinoringFinset (P ⊕ Q)) : MinoringFinset Q :=
    ⟨S.toFinset.biUnion fun | Sum.inl _ => ∅ | Sum.inr b => {b}⟩
  exact ⟨wellQuasiOrdered_le (α := MinoringFinset P × MinoringFinset Q) |>.onFun
    (fun S ↦ (projP S, projQ S)) fun S T h c hc ↦ by
      rcases c with a | b
      · have ha : a ∈ (projP T).toFinset :=
          Finset.mem_biUnion.mpr ⟨Sum.inl a, hc, Finset.mem_singleton_self a⟩
        obtain ⟨a', ha', ha'a⟩ := h.1 a ha
        rcases Finset.mem_biUnion.mp ha' with ⟨x, hx, hx'⟩
        cases x with
        | inl a₀ =>
          rw [Finset.mem_singleton] at hx'
          subst hx'
          exact ⟨Sum.inl a', hx, Sum.inl_le_inl_iff.mpr ha'a⟩
        | inr b₀ => simp at hx'
      · have hb : b ∈ (projQ T).toFinset :=
          Finset.mem_biUnion.mpr ⟨Sum.inr b, hc, Finset.mem_singleton_self b⟩
        obtain ⟨b', hb', hb'b⟩ := h.2 b hb
        rcases Finset.mem_biUnion.mp hb' with ⟨x, hx, hx'⟩
        cases x with
        | inl a₀ => simp at hx'
        | inr b₀ =>
          rw [Finset.mem_singleton] at hx'
          subst hx'
          exact ⟨Sum.inr b', hx, Sum.inr_le_inr_iff.mpr hb'b⟩⟩

end PowersetExtensions

section Reflections

/-- An order reflection (order-reflecting map) from `P` to `Q` satisfies `φ x ≤ φ y → x ≤ y`. -/
def IsReflection {P Q : Type*} [LE P] [LE Q] (φ : P → Q) : Prop :=
  ∀ ⦃x y : P⦄, φ x ≤ φ y → x ≤ y

@[simp]
theorem isReflection_iff {P Q : Type*} [LE P] [LE Q] {φ : P → Q} :
    IsReflection φ ↔ ∀ ⦃x y : P⦄, φ x ≤ φ y → x ≤ y := Iff.rfl

/-- Existence of an order reflection from `P` into `Q`. -/
def HasReflection (P Q : Type*) [LE P] [LE Q] : Prop :=
  ∃ φ : P → Q, IsReflection φ

/-- A strong reflection between normed quasi-orders is an order reflection that is also
norm-decreasing (`norm (φ x) ≤ norm x`). -/
def IsStrongReflection {P Q : Type*} [NormedQuasiOrder P] [NormedQuasiOrder Q] (φ : P → Q) :
    Prop :=
  IsReflection φ ∧ ∀ x : P, NormedQuasiOrder.norm (φ x) ≤ NormedQuasiOrder.norm x

@[simp]
theorem isStrongReflection_iff {P Q : Type*} [NormedQuasiOrder P] [NormedQuasiOrder Q]
    {φ : P → Q} :
    IsStrongReflection φ ↔
      IsReflection φ ∧ ∀ x : P, NormedQuasiOrder.norm (φ x) ≤ NormedQuasiOrder.norm x :=
  Iff.rfl

/-- Existence of a strong reflection from `P` into `Q`. -/
def HasStrongReflection (P Q : Type*) [NormedQuasiOrder P] [NormedQuasiOrder Q] : Prop :=
  ∃ φ : P → Q, IsStrongReflection φ

/-- Norm-preserving order isomorphism between normed quasi-orders. -/
structure NormedOrderIso (P Q : Type*) [NormedQuasiOrder P] [NormedQuasiOrder Q]
    extends P ≃o Q where
  /-- Norm preservation on all elements. -/
  map_norm' : ∀ x : P, NormedQuasiOrder.norm (toFun x) = NormedQuasiOrder.norm x

/-- Reflections reflect `WellQuasiOrderedLE` from codomain to domain. -/
theorem IsReflection.wellQuasiOrderedLE {P Q : Type*} [LE P] [LE Q] {φ : P → Q}
    (hφ : IsReflection φ) [WellQuasiOrderedLE Q] : WellQuasiOrderedLE P :=
  ⟨wellQuasiOrdered_le.onFun φ hφ⟩

theorem IsStrongReflection.wellQuasiOrderedLE {P Q : Type*}
    [NormedQuasiOrder P] [NormedQuasiOrder Q] {φ : P → Q}
    (hφ : IsStrongReflection φ) [WellQuasiOrderedLE Q] : WellQuasiOrderedLE P :=
  hφ.1.wellQuasiOrderedLE

theorem isStrongReflection_id (Q : Type*) [NormedQuasiOrder Q] :
    IsStrongReflection (id : Q → Q) :=
  ⟨fun _ _ h ↦ h, fun _ ↦ le_rfl⟩

theorem IsReflection.comp {P Q R : Type*} [LE P] [LE Q] [LE R] {ψ : Q → R} {φ : P → Q}
    (hψ : IsReflection ψ) (hφ : IsReflection φ) : IsReflection (ψ ∘ φ) :=
  fun _ _ h ↦ hφ (hψ h)

theorem IsStrongReflection.comp {P Q R : Type*}
    [NormedQuasiOrder P] [NormedQuasiOrder Q] [NormedQuasiOrder R]
    {ψ : Q → R} {φ : P → Q} (hψ : IsStrongReflection ψ) (hφ : IsStrongReflection φ) :
    IsStrongReflection (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, fun x ↦ (hψ.2 (φ x)).trans (hφ.2 x)⟩

theorem NormedOrderIso.isStrongReflection {P Q : Type*}
    [NormedQuasiOrder P] [NormedQuasiOrder Q] (e : NormedOrderIso P Q) :
    IsStrongReflection (e.toRelIso : P → Q) :=
  ⟨fun _ _ h ↦ e.toRelIso.map_rel_iff.mp h, fun x ↦ (e.map_norm' x).le⟩

/-- Coordinatewise product of strong reflections is a strong reflection on indexed products. -/
theorem IsStrongReflection.pi {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    [∀ i, NormedQuasiOrder (X i)] [∀ i, NormedQuasiOrder (Y i)]
    {φ : ∀ i, X i → Y i} (hφ : ∀ i, IsStrongReflection (φ i)) :
    IsStrongReflection (fun (f : ∀ i, X i) (i : ι) ↦ φ i (f i)) := by
  refine ⟨fun f g h i ↦ ?_, fun f ↦ ?_⟩
  · have hle : ∀ j : ι, φ j (f j) ≤ φ j (g j) := h
    exact (hφ i).1 (hle i)
  simp only [Pi.normedQuasiOrder_norm, Finset.sup_le_iff]
  intro i hi
  exact ((hφ i).2 (f i)).trans
    (Finset.le_sup (f := fun j ↦ NormedQuasiOrder.norm (f j)) hi)

/-- Fiberwise disjoint union of strong reflections is a strong reflection on `Σ i, X i`. -/
theorem IsStrongReflection.sigma {ι : Type*} [Finite ι] {X Y : ι → Type*}
    [∀ i, NormedQuasiOrder (X i)] [∀ i, NormedQuasiOrder (Y i)]
    {φ : ∀ i, X i → Y i} (hφ : ∀ i, IsStrongReflection (φ i)) :
    IsStrongReflection (fun p : Σ i, X i ↦ (⟨p.1, φ p.1 p.2⟩ : Σ i, Y i)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    change (⟨i, φ i a⟩ : Σ k, Y k) ≤ ⟨j, φ j b⟩ at h
    have hij : i = j := by cases h; rfl
    subst hij
    exact Sigma.mk_le_mk_iff.mpr ((hφ i).1 (Sigma.mk_le_mk_iff.mp h))
  · rintro ⟨i, a⟩
    exact (hφ i).2 a

private lemma powerNorm_image_le {P Q : Type*} [NormedQuasiOrder P] [NormedQuasiOrder Q]
    [DecidableEq Q] {φ : P → Q} (hnorm : ∀ x : P, NormedQuasiOrder.norm (φ x) ≤
      NormedQuasiOrder.norm x) (B : Finset P) :
    powerNorm (B.image φ) ≤ powerNorm B := by
  refine max_le (Finset.card_image_le.trans (card_le_powerNorm B)) ?_
  rw [Finset.sup_image]
  refine Finset.sup_le fun b hb ↦ (hnorm b).trans (norm_le_powerNorm_of_mem hb)

/-- Direct image along a strong reflection induces a strong reflection on `MajoringFinset`. -/
theorem IsStrongReflection.majoringFinset {P Q : Type*}
    [NormedQuasiOrder P] [NormedQuasiOrder Q] [DecidableEq Q]
    {φ : P → Q} (hφ : IsStrongReflection φ) :
    IsStrongReflection (fun B : MajoringFinset P ↦ MajoringFinset.mk (B.toFinset.image φ)) := by
  refine ⟨fun B C h b hb ↦ ?_, fun B ↦ powerNorm_image_le hφ.2 B.toFinset⟩
  obtain ⟨y, hy, hby⟩ := h (φ b) (Finset.mem_image_of_mem φ hb)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨c, hc, hφ.1 hby⟩

/-- Direct image along a strong reflection induces a strong reflection on `MinoringFinset`. -/
theorem IsStrongReflection.minoringFinset {P Q : Type*}
    [NormedQuasiOrder P] [NormedQuasiOrder Q] [DecidableEq Q]
    {φ : P → Q} (hφ : IsStrongReflection φ) :
    IsStrongReflection (fun B : MinoringFinset P ↦ MinoringFinset.mk (B.toFinset.image φ)) := by
  refine ⟨fun B C h c hc ↦ ?_, fun B ↦ powerNorm_image_le hφ.2 B.toFinset⟩
  obtain ⟨x, hx, hxc⟩ := h (φ c) (Finset.mem_image_of_mem φ hc)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨b, hb, hφ.1 hxc⟩

end Reflections

section ControlledBadSequences

/-- A control function `f : ℕ → ℕ` is strictly monotone and expansive (`x ≤ f x`). -/
def IsControlFunction (f : ℕ → ℕ) : Prop :=
  StrictMono f ∧ ∀ x : ℕ, x ≤ f x

@[simp]
theorem isControlFunction_iff {f : ℕ → ℕ} :
    IsControlFunction f ↔ StrictMono f ∧ ∀ x : ℕ, x ≤ f x := Iff.rfl

theorem isControlFunction_succ : IsControlFunction Nat.succ :=
  ⟨fun _ _ h ↦ Nat.succ_lt_succ h, Nat.le_succ⟩

theorem IsControlFunction.iterate_mono_left {f : ℕ → ℕ} (hf : IsControlFunction f)
    {i j : ℕ} (hij : i ≤ j) (t : ℕ) : f^[i] t ≤ f^[j] t := by
  induction hij with
  | refl => exact le_rfl
  | @step m h ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf.2 (f^[m] t))

theorem IsControlFunction.iterate_mono_right {f : ℕ → ℕ} (hf : IsControlFunction f)
    (i : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : f^[i] t₁ ≤ f^[i] t₂ :=
  (hf.1.monotone.iterate i) ht

/-- A finite list `l : List Q` is a bad sequence when no earlier entry is `≤` a later entry. -/
def IsBadList {Q : Type*} [LE Q] (l : List Q) : Prop :=
  ∀ ⦃i j : ℕ⦄ (hi : i < l.length) (hj : j < l.length), i < j → ¬ l[i] ≤ l[j]

@[simp]
theorem isBadList_nil {Q : Type*} [LE Q] : IsBadList ([] : List Q) :=
  fun _ _ hi _ _ ↦ absurd hi (Nat.not_lt_zero _)

theorem isBadList_singleton {Q : Type*} [LE Q] (q : Q) : IsBadList [q] := by
  intro i j _ hj hij
  simp only [List.length_singleton] at hj
  omega

theorem IsBadList.take {Q : Type*} [LE Q] {l : List Q} (hl : IsBadList l) (k : ℕ) :
    IsBadList (l.take k) := by
  intro i j hi hj hij
  have hi' : i < l.length := by rw [List.length_take] at hi; omega
  have hj' : j < l.length := by rw [List.length_take] at hj; omega
  rw [List.getElem_take, List.getElem_take]
  exact hl hi' hj' hij

/-- A finite list `l : List Q` is an `(f, t)`-controlled bad sequence over `Q` if `l` is bad and
`norm l[i] ≤ f^[i] t` holds for every index `i < l.length`. -/
def IsControlledBadList {Q : Type*} [NormedQuasiOrder Q] (f : ℕ → ℕ) (t : ℕ) (l : List Q) :
    Prop :=
  IsBadList l ∧ ∀ (i : ℕ) (hi : i < l.length), NormedQuasiOrder.norm l[i] ≤ f^[i] t

@[simp]
theorem isControlledBadList_nil {Q : Type*} [NormedQuasiOrder Q] (f : ℕ → ℕ) (t : ℕ) :
    IsControlledBadList f t ([] : List Q) :=
  ⟨isBadList_nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

theorem IsControlledBadList.take {Q : Type*} [NormedQuasiOrder Q] {f : ℕ → ℕ} {t : ℕ}
    {l : List Q} (hl : IsControlledBadList f t l) (k : ℕ) :
    IsControlledBadList f t (l.take k) := by
  refine ⟨hl.1.take k, fun i hi ↦ ?_⟩
  have hi' : i < l.length := by rw [List.length_take] at hi; omega
  rw [List.getElem_take]
  exact hl.2 i hi'

theorem IsControlledBadList.map_strongReflection {P Q : Type*}
    [NormedQuasiOrder P] [NormedQuasiOrder Q] {φ : P → Q} (hφ : IsStrongReflection φ)
    {f : ℕ → ℕ} {t : ℕ} {l : List P} (hl : IsControlledBadList f t l) :
    IsControlledBadList f t (l.map φ) := by
  refine ⟨fun i j hi hj hij hle ↦ ?_, fun i hi ↦ ?_⟩
  · rw [List.length_map] at hi hj
    rw [List.getElem_map, List.getElem_map] at hle
    exact hl.1 hi hj hij (hφ.1 hle)
  · rw [List.length_map] at hi
    rw [List.getElem_map]
    exact (hφ.2 l[i]).trans (hl.2 i hi)

/-- **König's Lemma for Controlled Bad Sequences**: Over any normed well-quasi-order `Q`, the set
of `(f, t)`-controlled finite bad sequences is finite. -/
theorem finite_isControlledBadList (Q : Type*) [NormedQuasiOrder Q] [WellQuasiOrderedLE Q]
    (f : ℕ → ℕ) (t : ℕ) : {l : List Q | IsControlledBadList f t l}.Finite := by
  classical
  by_contra hinf
  rw [Set.not_finite] at hinf
  let Ext (p : List Q) : Set (List Q) :=
    {l : List Q | IsControlledBadList f t l ∧ p <+: l}
  have hExt_nil : (Ext []).Infinite := by
    refine hinf.mono fun l hl ↦ ⟨hl, List.nil_prefix⟩
  have hstep : ∀ p : List Q, (Ext p).Infinite →
      ∃ x : Q, NormedQuasiOrder.norm x ≤ f^[p.length] t ∧ (Ext (p ++ [x])).Infinite := by
    intro p hp
    let S : Set Q := {x : Q | NormedQuasiOrder.norm x ≤ f^[p.length] t}
    have hSfin : S.Finite := NormedQuasiOrder.finite_le_norm (Q := Q) (f^[p.length] t)
    by_contra! hno
    have hsub : Ext p ⊆ {p} ∪ ⋃ x ∈ S, Ext (p ++ [x]) := by
      intro l ⟨hl, hpref⟩
      obtain ⟨r, rfl⟩ := hpref
      cases r with
      | nil => simp
      | cons x xs =>
        right
        refine Set.mem_biUnion (x := x) ?_ ⟨hl, ⟨xs, by simp [List.append_assoc]⟩⟩
        have hlen : p.length < (p ++ x :: xs).length := by simp
        have hget : (p ++ x :: xs)[p.length]'hlen = x := by
          simp
        have hbd := hl.2 p.length hlen
        rw [hget] at hbd
        exact hbd
    have hfin_union : ({p} ∪ ⋃ x ∈ S, Ext (p ++ [x])).Finite :=
      (Set.finite_singleton p).union (hSfin.biUnion fun x hx ↦ hno x hx)
    exact hp (hfin_union.subset hsub)
  let build : ∀ n : ℕ, {p : List Q // p.length = n ∧ (Ext p).Infinite} :=
    Nat.rec ⟨[], rfl, hExt_nil⟩ fun n ⟨p, hplen, hpinf⟩ ↦
      let h := hstep p hpinf
      let x := Classical.choose h
      have hx := Classical.choose_spec h
      ⟨p ++ [x], by simp [hplen], hx.2⟩
  have hpref_succ : ∀ n : ℕ, (build n).1 <+: (build (n + 1)).1 := fun n ↦
    ⟨[Classical.choose (hstep (build n).1 (build n).2.2)], rfl⟩
  have hpref_le : ∀ {m n : ℕ}, m ≤ n → (build m).1 <+: (build n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step k _ ih => exact ih.trans (hpref_succ k)
  let seq (n : ℕ) : Q :=
    (build (n + 1)).1[n]'(by rw [(build (n + 1)).2.1]; exact Nat.lt_succ_self n)
  have hbad : IsBadSeq (· ≤ · : Q → Q → Prop) seq := by
    intro i j hij hle
    obtain ⟨l, hl, hpl⟩ := (build (j + 1)).2.2.nonempty
    have hpi : (build (i + 1)).1 <+: l :=
      (hpref_le (Nat.succ_le_succ (le_of_lt hij))).trans hpl
    have hlen_j : j < l.length := by
      have := hpl.length_le; rw [(build (j + 1)).2.1] at this; omega
    have hlen_i : i < l.length := lt_trans hij hlen_j
    have hgi : l[i]'hlen_i = seq i := by
      obtain ⟨r, rfl⟩ := hpi
      have hi_lt : i < (build (i + 1)).1.length := by
        rw [(build (i + 1)).2.1]; exact Nat.lt_succ_self i
      exact List.getElem_append_left hi_lt
    have hgj : l[j]'hlen_j = seq j := by
      obtain ⟨r, rfl⟩ := hpl
      have hj_lt : j < (build (j + 1)).1.length := by
        rw [(build (j + 1)).2.1]; exact Nat.lt_succ_self j
      exact List.getElem_append_left hj_lt
    exact hl.1 hlen_i hlen_j hij (by rwa [hgi, hgj])
  exact wellQuasiOrdered_iff_not_exists_isBadSeq.mp wellQuasiOrdered_le ⟨seq, hbad⟩

/-- Maximum length $L[\mathbf{Q}, f](t)$ of an $(f, t)$-controlled bad sequence over `Q`. -/
noncomputable def badSeqLength (Q : Type*) [NormedQuasiOrder Q] (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  sSup (List.length '' {l : List Q | IsControlledBadList f t l})

/-- Maximum element norm $N[\mathbf{Q}, f](t)$ appearing in an $(f, t)$-controlled bad sequence
over `Q`. -/
noncomputable def badSeqMaxNorm (Q : Type*) [NormedQuasiOrder Q] (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  sSup ((fun l : List Q ↦ l.foldr (fun q m ↦ max (NormedQuasiOrder.norm q) m) 0) ''
    {l : List Q | IsControlledBadList f t l})

theorem IsControlledBadList.length_le_badSeqLength {Q : Type*}
    [NormedQuasiOrder Q] [WellQuasiOrderedLE Q] {f : ℕ → ℕ} {t : ℕ} {l : List Q}
    (hl : IsControlledBadList f t l) : l.length ≤ badSeqLength Q f t :=
  le_csSup ((finite_isControlledBadList Q f t).image List.length).bddAbove ⟨l, hl, rfl⟩

theorem exists_length_eq_badSeqLength (Q : Type*) [NormedQuasiOrder Q] [WellQuasiOrderedLE Q]
    (f : ℕ → ℕ) (t : ℕ) :
    ∃ l : List Q, IsControlledBadList f t l ∧ l.length = badSeqLength Q f t := by
  classical
  let S : Set ℕ := List.length '' {l : List Q | IsControlledBadList f t l}
  have hfin : S.Finite := (finite_isControlledBadList Q f t).image List.length
  have hne_fin : hfin.toFinset.Nonempty := by
    refine ⟨0, (Set.Finite.mem_toFinset hfin).mpr ⟨[], isControlledBadList_nil f t, rfl⟩⟩
  let m : ℕ := hfin.toFinset.max' hne_fin
  have hm_mem : m ∈ S := (Set.Finite.mem_toFinset hfin).mp (Finset.max'_mem hfin.toFinset hne_fin)
  have hm_eq : m = badSeqLength Q f t := by
    apply le_antisymm
    · exact le_csSup hfin.bddAbove hm_mem
    · refine csSup_le ⟨0, [], isControlledBadList_nil f t, rfl⟩ fun k hk ↦ ?_
      exact Finset.le_max' hfin.toFinset k ((Set.Finite.mem_toFinset hfin).mpr hk)
  obtain ⟨l, hl, hlen⟩ := hm_mem
  exact ⟨l, hl, hlen.trans hm_eq⟩

theorem IsControlledBadList.norm_getElem_le_badSeqMaxNorm {Q : Type*}
    [NormedQuasiOrder Q] [WellQuasiOrderedLE Q] {f : ℕ → ℕ} {t : ℕ} {l : List Q}
    (hl : IsControlledBadList f t l) (i : ℕ) (hi : i < l.length) :
    NormedQuasiOrder.norm l[i] ≤ badSeqMaxNorm Q f t := by
  let listMax (xs : List Q) : ℕ := xs.foldr (fun q m ↦ max (NormedQuasiOrder.norm q) m) 0
  have hmem_le : ∀ {xs : List Q} {q : Q}, q ∈ xs → NormedQuasiOrder.norm q ≤ listMax xs := by
    intro xs q hq
    induction xs with
    | nil => cases hq
    | cons x xs ih =>
      rcases List.mem_cons.mp hq with rfl | hxs
      · exact le_max_left _ _
      · exact (ih hxs).trans (le_max_right _ _)
  exact (hmem_le (List.getElem_mem hi)).trans <|
    le_csSup ((finite_isControlledBadList Q f t).image listMax).bddAbove ⟨l, hl, rfl⟩

/-- Monotonicity of `Order.badSeqLength` in the initial norm bound `t`. -/
theorem badSeqLength_mono_right (Q : Type*) [NormedQuasiOrder Q] [WellQuasiOrderedLE Q]
    {f : ℕ → ℕ} (hf : IsControlFunction f) : Monotone (badSeqLength Q f) := by
  intro t₁ t₂ ht
  obtain ⟨l, hl, hlen⟩ := exists_length_eq_badSeqLength Q f t₁
  rw [← hlen]
  refine IsControlledBadList.length_le_badSeqLength ⟨hl.1, fun i hi ↦ ?_⟩
  exact (hl.2 i hi).trans (hf.iterate_mono_right i ht)

/-- Monotonicity of `Order.badSeqLength` under pointwise larger control functions. -/
theorem badSeqLength_mono_control (Q : Type*) [NormedQuasiOrder Q] [WellQuasiOrderedLE Q]
    {f₁ f₂ : ℕ → ℕ} (hff : ∀ x, f₁ x ≤ f₂ x) (hf₂ : IsControlFunction f₂) (t : ℕ) :
    badSeqLength Q f₁ t ≤ badSeqLength Q f₂ t := by
  have hit : ∀ i : ℕ, f₁^[i] t ≤ f₂^[i] t := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hff _).trans (hf₂.1.monotone ih)
  obtain ⟨l, hl, hlen⟩ := exists_length_eq_badSeqLength Q f₁ t
  rw [← hlen]
  exact IsControlledBadList.length_le_badSeqLength ⟨hl.1, fun i hi ↦ (hl.2 i hi).trans (hit i)⟩

/-- Upper bound `N[Q, f](t) ≤ f^[L[Q, f](t)](t)` relating maximum element norm to bad-sequence
length. -/
theorem badSeqMaxNorm_le_iterate (Q : Type*) [NormedQuasiOrder Q] [WellQuasiOrderedLE Q]
    {f : ℕ → ℕ} (hf : IsControlFunction f) (t : ℕ) :
    badSeqMaxNorm Q f t ≤ f^[badSeqLength Q f t] t := by
  let listMax (xs : List Q) : ℕ := xs.foldr (fun q m ↦ max (NormedQuasiOrder.norm q) m) 0
  have hne : (listMax '' {l : List Q | IsControlledBadList f t l}).Nonempty :=
    ⟨0, [], isControlledBadList_nil f t, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨l, hl, rfl⟩
  have hlen : l.length ≤ badSeqLength Q f t := hl.length_le_badSeqLength
  have hget : ∀ (i : ℕ) (hi : i < l.length),
      NormedQuasiOrder.norm l[i] ≤ f^[badSeqLength Q f t] t := fun i hi ↦
    (hl.2 i hi).trans (hf.iterate_mono_left (le_of_lt (lt_of_lt_of_le hi hlen)) t)
  have hmem : ∀ q ∈ l, NormedQuasiOrder.norm q ≤ f^[badSeqLength Q f t] t := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact hget i hi
  clear hl hlen hget
  induction l with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    exact max_le (hmem q List.mem_cons_self)
      (ih fun x hx ↦ hmem x (List.mem_cons_of_mem q hx))

/-- Strong reflections transfer bad-sequence length upper bounds: if `φ : P → Q` is a strong
reflection into a normed WQO `Q`, then `badSeqLength P f t ≤ badSeqLength Q f t`. -/
theorem IsStrongReflection.badSeqLength_le {P Q : Type*}
    [NormedQuasiOrder P] [NormedQuasiOrder Q] [WellQuasiOrderedLE Q]
    {φ : P → Q} (hφ : IsStrongReflection φ) (f : ℕ → ℕ) (t : ℕ) :
    badSeqLength P f t ≤ badSeqLength Q f t := by
  have : WellQuasiOrderedLE P := hφ.wellQuasiOrderedLE
  obtain ⟨l, hl, hlen⟩ := exists_length_eq_badSeqLength P f t
  rw [← hlen, ← List.length_map (f := φ)]
  exact (hl.map_strongReflection hφ).length_le_badSeqLength

/-- Over the standard normed WQO `ℕ`, every control function `f` has exact length function
`badSeqLength ℕ f t = t + 1`, witnessed by `[t, t - 1, ..., 0]`. -/
theorem badSeqLength_nat {f : ℕ → ℕ} (hf : IsControlFunction f) (t : ℕ) :
    badSeqLength ℕ f t = t + 1 := by
  apply le_antisymm
  · obtain ⟨l, hl, hlen⟩ := exists_length_eq_badSeqLength ℕ f t
    rw [← hlen]
    cases hll : l.length with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hdesc : ∀ k : ℕ, (hk : k ≤ m) → l[k]'(by omega) + k ≤ l[0]'(by omega) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hk' : k ≤ m := Nat.le_of_succ_le hk
          have hbad : ¬ l[k]'(by omega) ≤ l[k + 1]'(by omega) :=
            hl.1 (by omega) (by omega) (Nat.lt_succ_self k)
          have hlt : l[k + 1]'(by omega) < l[k]'(by omega) := Nat.lt_of_not_ge hbad
          have := ih hk'
          omega
      have hm := hdesc m le_rfl
      have h0 : l[0]'(by omega) ≤ t := by simpa using hl.2 0 (by omega)
      omega
  · let w : List ℕ := (List.range (t + 1)).reverse
    have hwlen : w.length = t + 1 := by simp [w]
    rw [← hwlen]
    refine IsControlledBadList.length_le_badSeqLength ⟨?_, ?_⟩
    · intro i j hi hj hij
      rw [hwlen] at hi hj
      simp only [w, List.getElem_reverse, List.length_range, List.getElem_range]
      omega
    · intro i hi
      rw [hwlen] at hi
      simp only [w, Nat.normedQuasiOrder_norm, List.getElem_reverse, List.length_range,
        List.getElem_range]
      have hle_t : t + 1 - 1 - i ≤ t := by omega
      exact hle_t.trans (hf.iterate_mono_left (Nat.zero_le i) t)

end ControlledBadSequences

end Order
