module

public import PaperLib.Algebra.Hyperstructure.Defs

/-!
# Algebraic Hyperoperations, Semihypergroups, and Canonical Hypergroups

This module extends the set-valued hyperoperation foundations from
`PaperLib.Algebra.Hyperstructure.Defs` (`namespace Hyperop`) with additional setwise and
finite-hypersum calculus, symmetric-inverse and reversibility predicates, and the algebraic
hyperstructure typeclass hierarchy (Marty 1934, Mittas 1972, Krasner 1983): hypergroupoids,
semihypergroups, subsemihypergroups, Marty hypergroups, hypermonoids, commutative hypermonoids,
canonical hypergroups (with their elementary properties), and abelian canonical hypergroups.

## Main declarations

- `Hyperop.hopSet_eq_biUnion_hopLeft`, `Hyperop.hopSet_eq_biUnion_hopRight`,
  `Hyperop.hopSet_iUnion_left`, `Hyperop.hopSet_iUnion_right`, `Hyperop.hopSet_hopSet_comm`:
  decompositions, indexed-union distributivity, and four-fold subset interchange for `Hyperop`.
- `Hyperop.IsScalarId.unique`, `Hyperop.IsScalarId.hopList_eq_foldr`,
  `Hyperop.hopList_append_of_ne_nil`, `Hyperop.IsHypermonoid.hopList_append`,
  `Hyperop.hopList_subset`: scalar identity uniqueness and finite-list hypersum calculus.
- `Hyperop.HasSymmetricInverse`, `Hyperop.IsReversibleHyperop`: symmetric-inverse and
  reversibility predicates on binary hyperoperations.
- `Hypergroupoid`, `Semihypergroup`, `MartyHypergroup`, `Hypermonoid`, `CommHypermonoid`,
  `CanonicalHypergroup`, `AbelianCanonicalHypergroup`: algebraic hyperstructure typeclasses and
  `Hypergroupoid.IsSubsemihypergroup`.
- `CanonicalHypergroup.neg_neg`, `CanonicalHypergroup.neg_zero`,
  `CanonicalHypergroup.zero_mem_hop_iff`, `CanonicalHypergroup.toMartyHypergroup`,
  `CanonicalHypergroup.image_neg_hop`, `AbelianCanonicalHypergroup.image_neg_hop`: elementary
  properties of canonical hypergroups.
-/

@[expose] public section

namespace Hyperop

section HyperopSetLifting

variable {H : Type*}

/-- Every hyperproduct $x \cdot y$ under a total hyperoperation is nonempty. -/
theorem IsTotal.nonempty {hop : H → H → Set H} (h : IsTotal hop) (x y : H) :
    (hop x y).Nonempty := isTotal_iff.mp h x y

/-- Decomposition of $A \cdot B$ as the union of left element-subset products $a \cdot B$ for
$a \in A$. -/
theorem hopSet_eq_biUnion_hopLeft (hop : H → H → Set H) (A B : Set H) :
    hopSet hop A B = ⋃ a ∈ A, hopLeft hop a B := by
  rw [hopSet_def]; simp only [← hopLeft_def]

/-- Decomposition of $A \cdot B$ as the union of right subset-element products $A \cdot b$ for
$b \in B$. -/
theorem hopSet_eq_biUnion_hopRight (hop : H → H → Set H) (A B : Set H) :
    hopSet hop A B = ⋃ b ∈ B, hopRight hop A b := by
  ext x; simp only [mem_hopSet_iff, Set.mem_iUnion, mem_hopRight_iff, exists_prop]
  exact ⟨fun ⟨a, ha, b, hb, hx⟩ ↦ ⟨b, hb, a, ha, hx⟩, fun ⟨b, hb, a, ha, hx⟩ ↦ ⟨a, ha, b, hb, hx⟩⟩

/-- For $a \in A$ and $b \in B$, the elementwise hyperproduct $a \cdot b$ is contained in
$A \cdot B$. -/
theorem subset_hopSet_of_mem {hop : H → H → Set H} {A B : Set H} {a b : H}
    (ha : a ∈ A) (hb : b ∈ B) : hop a b ⊆ hopSet hop A B :=
  fun _ hx ↦ mem_hopSet_iff.mpr ⟨a, ha, b, hb, hx⟩

/-- For $b \in B$, the elementwise hyperproduct $a \cdot b$ is contained in $a \cdot B$. -/
theorem subset_hopLeft_of_mem {hop : H → H → Set H} {a : H} {B : Set H} {b : H}
    (hb : b ∈ B) : hop a b ⊆ hopLeft hop a B :=
  fun _ hx ↦ mem_hopLeft_iff.mpr ⟨b, hb, hx⟩

/-- For $a \in A$, the elementwise hyperproduct $a \cdot b$ is contained in $A \cdot b$. -/
theorem subset_hopRight_of_mem {hop : H → H → Set H} {A : Set H} {a b : H}
    (ha : a ∈ A) : hop a b ⊆ hopRight hop A b :=
  fun _ hx ↦ mem_hopRight_iff.mpr ⟨a, ha, hx⟩

/-- Left distributivity of setwise hyperoperation lifting over indexed set unions. -/
theorem hopSet_iUnion_left {ι : Sort*} (hop : H → H → Set H) (A : ι → Set H) (B : Set H) :
    hopSet hop (⋃ i, A i) B = ⋃ i, hopSet hop (A i) B := by
  ext x; simp only [mem_hopSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, ha⟩, b, hb, hx⟩ ↦ ⟨i, a, ha, b, hb, hx⟩,
    fun ⟨i, a, ha, b, hb, hx⟩ ↦ ⟨a, ⟨i, ha⟩, b, hb, hx⟩⟩

/-- Right distributivity of setwise hyperoperation lifting over indexed set unions. -/
theorem hopSet_iUnion_right {ι : Sort*} (hop : H → H → Set H) (A : Set H) (B : ι → Set H) :
    hopSet hop A (⋃ i, B i) = ⋃ i, hopSet hop A (B i) := by
  ext x; simp only [mem_hopSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ha, b, ⟨i, hb⟩, hx⟩ ↦ ⟨i, a, ha, b, hb, hx⟩,
    fun ⟨i, a, ha, b, hb, hx⟩ ↦ ⟨a, ha, b, ⟨i, hb⟩, hx⟩⟩

/-- Under a total hyperoperation, the setwise product of two nonempty subsets is nonempty. -/
theorem IsTotal.hopSet_nonempty {hop : H → H → Set H} (hhop : IsTotal hop)
    {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) : (hopSet hop A B).Nonempty := by
  rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩; rcases hhop.nonempty a b with ⟨x, hx⟩
  exact ⟨x, mem_hopSet_iff.mpr ⟨a, ha, b, hb, hx⟩⟩

/-- Under a total hyperoperation, the left product of an element with a nonempty subset is
nonempty. -/
theorem IsTotal.hopLeft_nonempty {hop : H → H → Set H} (hhop : IsTotal hop)
    (a : H) {B : Set H} (hB : B.Nonempty) : (hopLeft hop a B).Nonempty := by
  rw [← hopSet_singleton_left]; exact hhop.hopSet_nonempty (Set.singleton_nonempty a) hB

/-- Under a total hyperoperation, the right product of a nonempty subset with an element is
nonempty. -/
theorem IsTotal.hopRight_nonempty {hop : H → H → Set H} (hhop : IsTotal hop)
    {A : Set H} (hA : A.Nonempty) (b : H) : (hopRight hop A b).Nonempty := by
  rw [← hopSet_singleton_right]; exact hhop.hopSet_nonempty hA (Set.singleton_nonempty b)

end HyperopSetLifting

section AssociativeAndCommutativeHyperops

variable {H : Type*}

/-- Elementwise associativity $(a \cdot b) \cdot c = a \cdot (b \cdot c)$ of an associative
hyperoperation. -/
lemma IsAssoc.assoc {hop : H → H → Set H} (h : IsAssoc hop)
    (a b c : H) : hopRight hop (hop a b) c = hopLeft hop a (hop b c) := isAssoc_iff.mp h a b c

/-- Characterization of `IsAssoc` in terms of `hopSet` on singletons. -/
lemma isAssoc_iff_hopSet {hop : H → H → Set H} :
    IsAssoc hop ↔
      ∀ a b c : H, hopSet hop (hop a b) {c} = hopSet hop {a} (hop b c) := by
  simp only [isAssoc_iff, hopSet_singleton_right, hopSet_singleton_left]

/-- Mixed left-element and setwise associativity $a \cdot (B \cdot C) = (a \cdot B) \cdot C$. -/
theorem IsAssoc.hopLeft_hopSet {hop : H → H → Set H}
    (h : IsAssoc hop) (a : H) (B C : Set H) :
    hopLeft hop a (hopSet hop B C) = hopSet hop (hopLeft hop a B) C := by
  rw [← hopSet_singleton_left, ← h.hopSet_assoc, hopSet_singleton_left]

/-- Mixed setwise and right-element associativity $(A \cdot B) \cdot c = A \cdot (B \cdot c)$. -/
theorem IsAssoc.hopRight_hopSet {hop : H → H → Set H}
    (h : IsAssoc hop) (A B : Set H) (c : H) :
    hopRight hop (hopSet hop A B) c = hopSet hop A (hopRight hop B c) := by
  rw [← hopSet_singleton_right, h.hopSet_assoc, hopSet_singleton_right]

/-- Mixed left-element and right-element associativity
$a \cdot (B \cdot c) = (a \cdot B) \cdot c$. -/
theorem IsAssoc.hopLeft_hopRight {hop : H → H → Set H}
    (h : IsAssoc hop) (a : H) (B : Set H) (c : H) :
    hopLeft hop a (hopRight hop B c) = hopRight hop (hopLeft hop a B) c := by
  rw [← hopSet_singleton_left, ← hopSet_singleton_right, ← h.hopSet_assoc,
    hopSet_singleton_left, hopSet_singleton_right]

/-- Elementwise commutativity $a \cdot b = b \cdot a$ of a commutative hyperoperation. -/
lemma IsComm.comm {hop : H → H → Set H} (h : IsComm hop)
    (a b : H) : hop a b = hop b a := isComm_iff.mp h a b

/-- For a commutative hyperoperation, left and right element-subset liftings coincide:
$a \cdot B = B \cdot a$. -/
theorem IsComm.hopLeft_eq_hopRight {hop : H → H → Set H}
    (h : IsComm hop) (a : H) (B : Set H) :
    hopLeft hop a B = hopRight hop B a := by
  rw [← hopSet_singleton_left, h.hopSet_comm, hopSet_singleton_right]

/-- Four-fold subset interchange law: for an associative and commutative hyperoperation `hop`,
$(A \cdot B) \cdot (C \cdot D) = (A \cdot C) \cdot (B \cdot D)$ for all `A, B, C, D : Set H`. -/
theorem hopSet_hopSet_comm {hop : H → H → Set H}
    (hassoc : IsAssoc hop) (hcomm : IsComm hop) (A B C D : Set H) :
    hopSet hop (hopSet hop A B) (hopSet hop C D) =
      hopSet hop (hopSet hop A C) (hopSet hop B D) := by
  rw [hassoc.hopSet_assoc, ← hassoc.hopSet_assoc B C D, hcomm.hopSet_comm B C,
    hassoc.hopSet_assoc C B D, ← hassoc.hopSet_assoc]

end AssociativeAndCommutativeHyperops

section ScalarIdentitiesAndFiniteHypersums

variable {H : Type*}

/-- Left scalar identity equation $e \cdot a = \{a\}$. -/
lemma IsScalarId.hop_left {hop : H → H → Set H} {e : H}
    (h : IsScalarId hop e) (a : H) : hop e a = {a} := (isScalarId_iff.mp h a).1

/-- Right scalar identity equation $a \cdot e = \{a\}$. -/
lemma IsScalarId.hop_right {hop : H → H → Set H} {e : H}
    (h : IsScalarId hop e) (a : H) : hop a e = {a} := (isScalarId_iff.mp h a).2

/-- A scalar identity element for a binary set-valued operation is unique. -/
theorem IsScalarId.unique {hop : H → H → Set H} {e₁ e₂ : H}
    (h₁ : IsScalarId hop e₁) (h₂ : IsScalarId hop e₂) : e₁ = e₂ := by
  have h : ({e₂} : Set H) = {e₁} := by rw [← h₁.hop_left e₂, h₂.hop_right e₁]
  exact Set.singleton_eq_singleton_iff.mp h.symm

/-- Left action of a scalar identity on any subset $A \subseteq H$ fixes $A$: $e \cdot A = A$. -/
theorem IsScalarId.hopLeft_self {hop : H → H → Set H} {e : H}
    (h : IsScalarId hop e) (A : Set H) : hopLeft hop e A = A := by
  ext x; simp only [mem_hopLeft_iff, h.hop_left, Set.mem_singleton_iff, exists_eq_right']

/-- Right action of a scalar identity on any subset $A \subseteq H$ fixes $A$: $A \cdot e = A$. -/
theorem IsScalarId.hopRight_self {hop : H → H → Set H} {e : H}
    (h : IsScalarId hop e) (A : Set H) : hopRight hop A e = A := by
  ext x; simp only [mem_hopRight_iff, h.hop_right, Set.mem_singleton_iff, exists_eq_right']

/-- Setwise left multiplication by the singleton of a scalar identity fixes $A$:
$\{e\} \cdot A = A$. -/
theorem IsScalarId.hopSet_singleton_left {hop : H → H → Set H} {e : H}
    (h : IsScalarId hop e) (A : Set H) : hopSet hop {e} A = A := by
  rw [Hyperop.hopSet_singleton_left, h.hopLeft_self]

/-- Setwise right multiplication by the singleton of a scalar identity fixes $A$:
$A \cdot \{e\} = A$. -/
theorem IsScalarId.hopSet_singleton_right {hop : H → H → Set H} {e : H}
    (h : IsScalarId hop e) (A : Set H) : hopSet hop A {e} = A := by
  rw [Hyperop.hopSet_singleton_right, h.hopRight_self]

/-- The binary operation of a hypermonoid is total. -/
lemma IsHypermonoid.isTotal {hop : H → H → Set H} {e : H}
    (h : IsHypermonoid hop e) : IsTotal hop := (isHypermonoid_iff.mp h).1

/-- The binary operation of a hypermonoid is associative. -/
lemma IsHypermonoid.isAssoc {hop : H → H → Set H} {e : H}
    (h : IsHypermonoid hop e) : IsAssoc hop := (isHypermonoid_iff.mp h).2.1

/-- The distinguished element of a hypermonoid is a scalar identity. -/
lemma IsHypermonoid.isScalarId {hop : H → H → Set H} {e : H}
    (h : IsHypermonoid hop e) : IsScalarId hop e := (isHypermonoid_iff.mp h).2.2

/-- Every commutative hypermonoid is a hypermonoid. -/
lemma IsCommHypermonoid.isHypermonoid {hop : H → H → Set H} {e : H}
    (h : IsCommHypermonoid hop e) : IsHypermonoid hop e := (isCommHypermonoid_iff.mp h).1

/-- The binary operation of a commutative hypermonoid is commutative. -/
lemma IsCommHypermonoid.isComm {hop : H → H → Set H} {e : H}
    (h : IsCommHypermonoid hop e) : IsComm hop := (isCommHypermonoid_iff.mp h).2

/-- The finite hypersum of a two-element list `[x, y]` equals `hop x y`. -/
theorem hopList_pair (hop : H → H → Set H) (zero x y : H) :
    hopList hop zero [x, y] = hop x y := by
  rw [hopList_cons_cons, hopList_singleton, hopLeft_singleton]

/-- When `zero` is a scalar identity, `hopList` agrees with `List.foldr (hopLeft hop) {zero}`. -/
theorem IsScalarId.hopList_eq_foldr {hop : H → H → Set H} {zero : H}
    (he : IsScalarId hop zero) (l : List H) :
    hopList hop zero l = l.foldr (hopLeft hop) {zero} := by
  induction l with
  | nil => rw [hopList_nil, List.foldr_nil]
  | cons x xs ih => rw [he.hopList_cons, List.foldr_cons, ih]

/-- For an associative hyperoperation, the finite hypersum of the concatenation of two nonempty
lists equals the setwise hyperproduct of their finite hypersums. -/
theorem hopList_append_of_ne_nil {hop : H → H → Set H}
    (hassoc : IsAssoc hop) (zero : H) {l₁ l₂ : List H}
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    hopList hop zero (l₁ ++ l₂) =
      hopSet hop (hopList hop zero l₁) (hopList hop zero l₂) := by
  induction l₁ with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => contradiction
      | cons z zs =>
        rw [List.singleton_append, hopList_cons_cons, hopList_singleton,
          hopSet_singleton_left]
    | cons y ys =>
      rw [List.cons_append, List.cons_append, hopList_cons_cons, hopList_cons_cons,
        ← List.cons_append, ih (List.cons_ne_nil y ys), hassoc.hopLeft_hopSet]

/-- In a hypermonoid, the finite hypersum of the concatenation of any two lists equals the setwise
hyperproduct of their finite hypersums. -/
theorem IsHypermonoid.hopList_append {hop : H → H → Set H} {zero : H}
    (hm : IsHypermonoid hop zero) (l₁ l₂ : List H) :
    hopList hop zero (l₁ ++ l₂) =
      hopSet hop (hopList hop zero l₁) (hopList hop zero l₂) := by
  induction l₁ with
  | nil => rw [List.nil_append, hopList_nil, hm.isScalarId.hopSet_singleton_left]
  | cons x xs ih =>
    rw [List.cons_append, hm.isScalarId.hopList_cons,
      hm.isScalarId.hopList_cons, ih, hm.isAssoc.hopLeft_hopSet]

/-- Under a total hyperoperation, the finite hypersum of any list is nonempty. -/
theorem IsTotal.hopList_nonempty {hop : H → H → Set H}
    (hhop : IsTotal hop) (zero : H) (l : List H) :
    (hopList hop zero l).Nonempty := by
  induction l with
  | nil => rw [hopList_nil]; exact Set.singleton_nonempty zero
  | cons x xs ih =>
    cases xs with
    | nil => rw [hopList_singleton]; exact Set.singleton_nonempty x
    | cons y ys => rw [hopList_cons_cons]; exact hhop.hopLeft_nonempty x ih

/-- If $S \subseteq H$ is closed under `hop`, then the finite hypersum of any nonempty list of
elements of $S$ is contained in $S$. -/
theorem hopList_subset_of_ne_nil {hop : H → H → Set H} {S : Set H}
    (hS : ∀ a ∈ S, ∀ b ∈ S, hop a b ⊆ S) (zero : H) :
    ∀ {l : List H}, l ≠ [] → (∀ x ∈ l, x ∈ S) → hopList hop zero l ⊆ S
  | [], hne, _ => absurd rfl hne
  | [x], _, hl => by
    rw [hopList_singleton, Set.singleton_subset_iff]
    exact hl x (List.mem_singleton.mpr rfl)
  | x :: y :: xs, _, hl => by
    rw [hopList_cons_cons]; intro z hz
    rcases mem_hopLeft_iff.mp hz with ⟨b, hb, hzb⟩
    exact hS x (hl x List.mem_cons_self) b (hopList_subset_of_ne_nil hS zero
      (List.cons_ne_nil y xs) (fun w hw ↦ hl w (List.mem_cons_of_mem x hw)) hb) hzb

/-- If $S \subseteq H$ contains `zero` and is closed under `hop`, then the finite hypersum of any
list of elements of $S$ is contained in $S$. -/
theorem hopList_subset {hop : H → H → Set H} {S : Set H} {zero : H}
    (hzero : zero ∈ S) (hS : ∀ a ∈ S, ∀ b ∈ S, hop a b ⊆ S) {l : List H}
    (hl : ∀ x ∈ l, x ∈ S) : hopList hop zero l ⊆ S := by
  cases l with
  | nil => rw [hopList_nil, Set.singleton_subset_iff]; exact hzero
  | cons x xs => exact hopList_subset_of_ne_nil hS zero (List.cons_ne_nil x xs) hl

/-- Inverse existence and symmetry condition for a binary map `hop : H → H → Set H`, distinguished
element `zero : H`, and unary map `neg : H → H`: for every `x : H`, $0 \in x + (-x)$ and
$x + (-x) = (-x) + x$. -/
def HasSymmetricInverse (hop : H → H → Set H) (zero : H) (neg : H → H) : Prop :=
  ∀ x : H, zero ∈ hop x (neg x) ∧ hop x (neg x) = hop (neg x) x

/-- Definitional unfolding of `Hyperop.HasSymmetricInverse`. -/
lemma hasSymmetricInverse_def (hop : H → H → Set H) (zero : H) (neg : H → H) :
    HasSymmetricInverse hop zero neg =
      ∀ x : H, zero ∈ hop x (neg x) ∧ hop x (neg x) = hop (neg x) x := rfl

/-- Characterization of `Hyperop.HasSymmetricInverse` in terms of `zero ∈ hop x (neg x)` and
symmetry `hop x (neg x) = hop (neg x) x`. -/
@[simp, grind =] theorem hasSymmetricInverse_iff
    {hop : H → H → Set H} {zero : H} {neg : H → H} :
    HasSymmetricInverse hop zero neg ↔
      ∀ x : H, zero ∈ hop x (neg x) ∧ hop x (neg x) = hop (neg x) x := Iff.rfl

/-- Reversibility property for a binary map `hop : H → H → Set H` and unary map `neg : H → H`: for
all `x, y, z : H`, if $z \in x + y$, then $x \in z + (-y)$ and $y \in (-x) + z$. -/
def IsReversibleHyperop (hop : H → H → Set H) (neg : H → H) : Prop :=
  ∀ x y z : H, z ∈ hop x y → x ∈ hop z (neg y) ∧ y ∈ hop (neg x) z

/-- Definitional unfolding of `Hyperop.IsReversibleHyperop`. -/
lemma isReversibleHyperop_def (hop : H → H → Set H) (neg : H → H) :
    IsReversibleHyperop hop neg =
      ∀ x y z : H, z ∈ hop x y → x ∈ hop z (neg y) ∧ y ∈ hop (neg x) z := rfl

/-- Characterization of `Hyperop.IsReversibleHyperop` by left and right reversibility
implications. -/
@[simp, grind =] theorem isReversibleHyperop_iff {hop : H → H → Set H} {neg : H → H} :
    IsReversibleHyperop hop neg ↔
      ∀ x y z : H, z ∈ hop x y → x ∈ hop z (neg y) ∧ y ∈ hop (neg x) z := Iff.rfl

/-- Left reproduction $a \cdot H = H$ under `IsReproductive`. -/
lemma IsReproductive.hopLeft_univ {hop : H → H → Set H}
    (h : IsReproductive hop) (a : H) : hopLeft hop a Set.univ = Set.univ :=
  (isReproductive_iff.mp h a).1

/-- Right reproduction $H \cdot a = H$ under `IsReproductive`. -/
lemma IsReproductive.hopRight_univ {hop : H → H → Set H}
    (h : IsReproductive hop) (a : H) : hopRight hop Set.univ a = Set.univ :=
  (isReproductive_iff.mp h a).2

end ScalarIdentitiesAndFiniteHypersums

end Hyperop

section HypergroupoidAndSemihypergroupClasses

open Hyperop

/-- A hypergroupoid is a carrier type `H` equipped with a binary hyperoperation
`hop : H → H → Set H` whose values are nonempty subsets of `H` (`(hop x y).Nonempty` for all
`x, y : H`). -/
class Hypergroupoid (H : Type*) where
  /-- The underlying binary hyperoperation $H \times H \to \mathcal{P}^*(H)$. -/
  hop : H → H → Set H
  /-- Nonemptiness of every binary hyperproduct $x \cdot y$. -/
  hop_nonempty (x y : H) : (hop x y).Nonempty

/-- A semihypergroup is a hypergroupoid `(H, hop)` whose binary hyperoperation is associative:
$(a \cdot b) \cdot c = a \cdot (b \cdot c)$ for all `a, b, c : H`. -/
class Semihypergroup (H : Type*) extends Hypergroupoid H where
  /-- Associativity $(a \cdot b) \cdot c = a \cdot (b \cdot c)$ of the hyperoperation. -/
  hop_assoc (a b c : H) : hopRight hop (hop a b) c = hopLeft hop a (hop b c)

/-- A Marty hypergroup is a semihypergroup `(H, hop)` satisfying Marty's reproduction axiom
$a \cdot H = H \cdot a = H$ for all `a : H`. -/
class MartyHypergroup (H : Type*) extends Semihypergroup H where
  /-- Left reproduction $a \cdot H = H$ for all `a : H`. -/
  hopLeft_univ (a : H) : hopLeft hop a Set.univ = Set.univ
  /-- Right reproduction $H \cdot a = H$ for all `a : H`. -/
  hopRight_univ (a : H) : hopRight hop Set.univ a = Set.univ

/-- A hypermonoid is a semihypergroup `(H, hop)` equipped with a scalar identity element `0 : H`
satisfying $0 \cdot a = a \cdot 0 = \{a\}$ for all `a : H`. -/
class Hypermonoid (H : Type*) extends Semihypergroup H, Zero H where
  /-- Left scalar identity law $0 \cdot a = \{a\}$. -/
  zero_hop (a : H) : hop 0 a = {a}
  /-- Right scalar identity law $a \cdot 0 = \{a\}$. -/
  hop_zero (a : H) : hop a 0 = {a}

/-- A commutative hypermonoid is a hypermonoid `(H, hop, 0)` whose binary hyperoperation is
commutative: $a \cdot b = b \cdot a$ for all `a, b : H`. -/
class CommHypermonoid (H : Type*) extends Hypermonoid H where
  /-- Commutativity $a \cdot b = b \cdot a$ of the hyperoperation. -/
  hop_comm (a b : H) : hop a b = hop b a

/-- A canonical hypergroup (Mittas 1972) is a hypermonoid `(H, hop, 0)` equipped with a unary
negation `- : H → H` having symmetric inverses ($0 \in x + (-x)$ and $x + (-x) = (-x) + x$) and
satisfying reversibility ($z \in x + y \implies x \in z + (-y) \land y \in (-x) + z$). -/
class CanonicalHypergroup (H : Type*) extends Hypermonoid H, Neg H where
  /-- Inverse existence: $0 \in x + (-x)$ for all `x : H`. -/
  zero_mem_hop_neg (x : H) : (0 : H) ∈ hop x (-x)
  /-- Inverse symmetry: $x + (-x) = (-x) + x$ for all `x : H`. -/
  hop_neg_comm (x : H) : hop x (-x) = hop (-x) x
  /-- Right reversibility: if $z \in x + y$, then $x \in z + (-y)$. -/
  mem_hop_neg_of_mem_hop {x y z : H} : z ∈ hop x y → x ∈ hop z (-y)
  /-- Left reversibility: if $z \in x + y$, then $y \in (-x) + z$. -/
  mem_neg_hop_of_mem_hop {x y z : H} : z ∈ hop x y → y ∈ hop (-x) z

/-- An abelian canonical hypergroup is a canonical hypergroup `(H, hop, 0, -)` whose hyperaddition
is commutative (Mittas 1972, Krasner 1983). -/
class AbelianCanonicalHypergroup (H : Type*) extends CanonicalHypergroup H, CommHypermonoid H

attribute [simp, grind =] Hypermonoid.zero_hop Hypermonoid.hop_zero
  MartyHypergroup.hopLeft_univ MartyHypergroup.hopRight_univ

end HypergroupoidAndSemihypergroupClasses

section HypergroupoidAPI

namespace Hypergroupoid

open Hyperop

variable {H : Type*} [Hypergroupoid H]

variable (H) in
/-- The binary operation of any `Hypergroupoid H` satisfies `Hyperop.IsTotal`. -/
theorem isTotal : IsTotal (hop (H := H)) := isTotal_iff.mpr hop_nonempty

/-- Under `Hypergroupoid H`, the finite hypersum of any list is nonempty. -/
theorem hopList_nonempty (zero : H) (l : List H) :
    (hopList (hop (H := H)) zero l).Nonempty :=
  (isTotal H).hopList_nonempty zero l

/-- A subset `S : Set H` is a subsemihypergroup of a `Hypergroupoid H` if it is closed under the
binary hyperoperation: $a \cdot b \subseteq S$ for all $a, b \in S$. -/
def IsSubsemihypergroup (S : Set H) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, hop a b ⊆ S

/-- Characterization of `Hypergroupoid.IsSubsemihypergroup` by elementwise closure under binary
hyperproducts. -/
@[simp, grind =] theorem isSubsemihypergroup_iff {S : Set H} :
    IsSubsemihypergroup S ↔ ∀ a ∈ S, ∀ b ∈ S, hop a b ⊆ S := Iff.rfl

/-- Equivalent characterization of `Hypergroupoid.IsSubsemihypergroup` via
`hopSet hop S S ⊆ S`. -/
theorem isSubsemihypergroup_iff_hopSet_subset {S : Set H} :
    IsSubsemihypergroup S ↔ hopSet hop S S ⊆ S :=
  ⟨fun h _ hx ↦ by rcases mem_hopSet_iff.mp hx with ⟨a, ha, b, hb, hxab⟩; exact h a ha b hb hxab,
    fun h a ha b hb _ hxab ↦ h (mem_hopSet_iff.mpr ⟨a, ha, b, hb, hxab⟩)⟩

end Hypergroupoid

end HypergroupoidAPI

section SemihypergroupAndMartyAPI

open Hyperop

variable {H : Type*}

/-- The binary operation of any `Semihypergroup H` satisfies `Hyperop.IsAssoc`. -/
theorem Semihypergroup.isAssoc (H : Type*) [Semihypergroup H] :
    IsAssoc (Hypergroupoid.hop (H := H)) :=
  isAssoc_iff.mpr Semihypergroup.hop_assoc

/-- Lifted subset associativity $(A \cdot B) \cdot C = A \cdot (B \cdot C)$ in a
`Semihypergroup H`. -/
theorem Semihypergroup.hopSet_assoc [Semihypergroup H] (A B C : Set H) :
    hopSet Hypergroupoid.hop (hopSet Hypergroupoid.hop A B) C =
      hopSet Hypergroupoid.hop A (hopSet Hypergroupoid.hop B C) :=
  (Semihypergroup.isAssoc H).hopSet_assoc A B C

/-- The binary operation of any `MartyHypergroup H` satisfies `Hyperop.IsReproductive`. -/
theorem MartyHypergroup.isReproductive (H : Type*) [MartyHypergroup H] :
    IsReproductive (Hypergroupoid.hop (H := H)) :=
  isReproductive_iff.mpr fun a ↦ ⟨MartyHypergroup.hopLeft_univ a, MartyHypergroup.hopRight_univ a⟩

end SemihypergroupAndMartyAPI

section HypermonoidAPI

open Hyperop

variable {H : Type*}

/-- In any `Hypermonoid H`, `0 : H` is a scalar identity for `Hypergroupoid.hop`. -/
theorem Hypermonoid.isScalarId (H : Type*) [Hypermonoid H] :
    IsScalarId (Hypergroupoid.hop (H := H)) (0 : H) :=
  isScalarId_iff.mpr fun a ↦ ⟨Hypermonoid.zero_hop a, Hypermonoid.hop_zero a⟩

/-- Every `Hypermonoid H` satisfies `Hyperop.IsHypermonoid Hypergroupoid.hop 0`. -/
theorem Hypermonoid.isHypermonoid (H : Type*) [Hypermonoid H] :
    IsHypermonoid (Hypergroupoid.hop (H := H)) (0 : H) :=
  isHypermonoid_iff.mpr
    ⟨Hypergroupoid.isTotal H, Semihypergroup.isAssoc H, Hypermonoid.isScalarId H⟩

/-- In any `Hypermonoid H`, the finite hypersum of a concatenated list equals the setwise
hyperproduct of the finite hypersums. -/
theorem Hypermonoid.hopList_append [Hypermonoid H] (l₁ l₂ : List H) :
    hopList Hypergroupoid.hop (0 : H) (l₁ ++ l₂) =
      hopSet Hypergroupoid.hop (hopList Hypergroupoid.hop 0 l₁)
        (hopList Hypergroupoid.hop 0 l₂) :=
  (Hypermonoid.isHypermonoid H).hopList_append l₁ l₂

/-- The binary operation of any `CommHypermonoid H` satisfies `Hyperop.IsComm`. -/
theorem CommHypermonoid.isComm (H : Type*) [CommHypermonoid H] :
    IsComm (Hypergroupoid.hop (H := H)) :=
  isComm_iff.mpr CommHypermonoid.hop_comm

/-- Every `CommHypermonoid H` satisfies `Hyperop.IsCommHypermonoid Hypergroupoid.hop 0`. -/
theorem CommHypermonoid.isCommHypermonoid (H : Type*) [CommHypermonoid H] :
    IsCommHypermonoid (Hypergroupoid.hop (H := H)) (0 : H) :=
  isCommHypermonoid_iff.mpr ⟨Hypermonoid.isHypermonoid H, CommHypermonoid.isComm H⟩

end HypermonoidAPI

section CanonicalHypergroupProperties

namespace CanonicalHypergroup

variable {H : Type*} [CanonicalHypergroup H]

open Hyperop Hypergroupoid

variable (H) in
/-- Every `CanonicalHypergroup H` satisfies `Hyperop.HasSymmetricInverse`. -/
theorem hasSymmetricInverse :
    HasSymmetricInverse (hop (H := H)) (0 : H) Neg.neg :=
  fun x ↦ ⟨zero_mem_hop_neg x, hop_neg_comm x⟩

variable (H) in
/-- Every `CanonicalHypergroup H` satisfies `Hyperop.IsReversibleHyperop`. -/
theorem isReversibleHyperop :
    IsReversibleHyperop (hop (H := H)) Neg.neg :=
  fun _ _ _ hz ↦ ⟨mem_hop_neg_of_mem_hop hz, mem_neg_hop_of_mem_hop hz⟩

/-- In a canonical hypergroup, $0 \in (-x) + x$ for all $x \in H$. -/
theorem zero_mem_neg_hop (x : H) : (0 : H) ∈ hop (-x) x :=
  hop_neg_comm x ▸ zero_mem_hop_neg x

/-- In any canonical hypergroup, $-(-a) = a$ for all $a \in H$. -/
@[simp, grind =] theorem neg_neg (a : H) : -(-a) = a := by
  have hrev := mem_hop_neg_of_mem_hop (zero_mem_hop_neg a)
  rw [Hypermonoid.zero_hop] at hrev
  exact (Set.mem_singleton_iff.mp hrev).symm

/-- Uniqueness of inverse in a canonical hypergroup: if $0 \in a + b$, then $b = -a$. -/
theorem eq_neg_of_zero_mem_hop {a b : H} (hz : (0 : H) ∈ hop a b) : b = -a := by
  have hrev := mem_neg_hop_of_mem_hop hz
  rw [Hypermonoid.hop_zero] at hrev
  exact Set.mem_singleton_iff.mp hrev

/-- In any canonical hypergroup, $0 \in a + b$ if and only if $b = -a$. -/
@[simp, grind =] theorem zero_mem_hop_iff {a b : H} : (0 : H) ∈ hop a b ↔ b = -a :=
  ⟨eq_neg_of_zero_mem_hop, fun hb ↦ hb ▸ zero_mem_hop_neg a⟩

/-- In any canonical hypergroup, $-0 = 0$. -/
@[simp, grind =] theorem neg_zero : -(0 : H) = 0 := by
  have hz : (0 : H) ∈ hop (0 : H) 0 := (Hypermonoid.zero_hop (0 : H)).symm ▸ Set.mem_singleton 0
  exact (eq_neg_of_zero_mem_hop hz).symm

/-- Uniqueness of the scalar zero in a canonical hypergroup: any scalar identity for `hop` is
equal to `0`. -/
theorem zero_unique {e : H} (he : IsScalarId (hop (H := H)) e) : e = 0 :=
  he.unique (Hypermonoid.isScalarId H)

/-- Right reversibility equivalence in a canonical hypergroup: $x \in z + (-y) \iff z \in x + y$. -/
theorem mem_hop_neg_iff {x y z : H} : x ∈ hop z (-y) ↔ z ∈ hop x y := by
  refine ⟨fun hx ↦ ?_, mem_hop_neg_of_mem_hop⟩
  have hz := mem_hop_neg_of_mem_hop hx
  rwa [neg_neg] at hz

/-- Left reversibility equivalence in a canonical hypergroup: $y \in (-x) + z \iff z \in x + y$. -/
theorem mem_neg_hop_iff {x y z : H} : y ∈ hop (-x) z ↔ z ∈ hop x y := by
  refine ⟨fun hy ↦ ?_, mem_neg_hop_of_mem_hop⟩
  have hz := mem_neg_hop_of_mem_hop hy
  rwa [neg_neg] at hz

/-- Left reproduction law $a + H = H$ in a canonical hypergroup. -/
theorem hopLeft_univ (a : H) : hopLeft hop a Set.univ = Set.univ := by
  ext x; simp only [mem_hopLeft_iff, Set.mem_univ, true_and, iff_true]
  rcases hop_nonempty (-a) x with ⟨y, hy⟩
  exact ⟨y, mem_neg_hop_iff.mp hy⟩

/-- Right reproduction law $H + a = H$ in a canonical hypergroup. -/
theorem hopRight_univ (a : H) : hopRight hop Set.univ a = Set.univ := by
  ext x; simp only [mem_hopRight_iff, Set.mem_univ, true_and, iff_true]
  rcases hop_nonempty x (-a) with ⟨y, hy⟩
  exact ⟨y, mem_hop_neg_iff.mp hy⟩

variable (H) in
/-- Every canonical hypergroup satisfies Marty's reproduction property. -/
theorem isReproductive : IsReproductive (hop (H := H)) :=
  isReproductive_iff.mpr fun a ↦ ⟨hopLeft_univ a, hopRight_univ a⟩

/- Lower-priority forgetful instance; shares `Semihypergroup H` definitionally with
`CanonicalHypergroup H`. -/
/-- Every canonical hypergroup is canonically a Marty hypergroup. -/
instance (priority := 100) toMartyHypergroup : MartyHypergroup H where
  hopLeft_univ := hopLeft_univ
  hopRight_univ := hopRight_univ

/-- In any canonical hypergroup, $-(a + b) = (-b) + (-a)$ for all $a, b \in H$. -/
theorem image_neg_hop (a b : H) : (- ·) '' hop a b = hop (-b) (-a) := by
  ext w; simp only [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : b ∈ hop (-a) z := mem_neg_hop_of_mem_hop hz
    have h2 : -a ∈ hop b (-z) := mem_hop_neg_of_mem_hop h1
    exact mem_neg_hop_of_mem_hop h2
  · intro hw
    refine ⟨-w, ?_, neg_neg w⟩
    have h1 : -a ∈ hop (-(-b)) w := mem_neg_hop_of_mem_hop hw
    rw [neg_neg] at h1
    have h2 : b ∈ hop (-a) (-w) := mem_hop_neg_of_mem_hop h1
    have h3 : -w ∈ hop (-(-a)) b := mem_neg_hop_of_mem_hop h2
    rwa [neg_neg] at h3

end CanonicalHypergroup

/-- In any abelian canonical hypergroup, $-(a + b) = (-a) + (-b)$ for all $a, b \in H$. -/
theorem AbelianCanonicalHypergroup.image_neg_hop {H : Type*} [AbelianCanonicalHypergroup H]
    (a b : H) : (- ·) '' Hypergroupoid.hop a b = Hypergroupoid.hop (-a) (-b) := by
  rw [CanonicalHypergroup.image_neg_hop, CommHypermonoid.hop_comm (-b) (-a)]

end CanonicalHypergroupProperties
