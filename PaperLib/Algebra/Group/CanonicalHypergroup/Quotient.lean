module

public import PaperLib.Algebra.Group.CanonicalHypergroup.Basic

import Mathlib.Data.Int.Basic

/-!
# Total Marty Hypergroups and Multivalued Symmetric Quotient Hypergroups

Building on `PaperLib.Algebra.Group.CanonicalHypergroup.Basic`, this module constructs the total
multivalued Marty hypergroup `TotalHypergroupoid` on any nonempty carrier ($x \cdot y = H$) and the
genuinely multivalued symmetric quotient abelian canonical hypergroup `NatAbsHypergroup` on
$\mathbb{N}$ representing $\mathbb{Z} / \{\pm 1\}$ under
$a \boxplus b = \{a + b, \lvert a - b \rvert\}$,
together with its absolute-value inclusion homomorphism `NatAbsHypergroup.ofInt` from $\mathbb{Z}$
(separating inclusion homomorphisms from good homomorphisms) and multivalued non-vacuity witnesses.

## Main declarations

- `TotalHypergroupoid`, `TotalHypergroupoid.equiv`, `TotalHypergroupoid.instHypergroupoid`,
  `TotalHypergroupoid.instMartyHypergroup`: total hypergroupoid and Marty hypergroup wrapper on a
  nonempty carrier.
- `NatAbsHypergroup`, `NatAbsHypergroup.equiv`, `NatAbsHypergroup.mem_hop_iff_sign`,
  `NatAbsHypergroup.mem_hopRight_hop_iff_sign`,
  `NatAbsHypergroup.instAbelianCanonicalHypergroup`, `NatAbsHypergroup.nontrivial_hop`: symmetric
  quotient abelian canonical hypergroup on $\mathbb{N}$ under
  $a \boxplus b = \{a + b, \lvert a - b \rvert\}$.
- `NatAbsHypergroup.ofInt`, `NatAbsHypergroup.isInclusionHom_ofInt`,
  `NatAbsHypergroup.not_isGoodHom_ofInt`: absolute-value projection $\mathbb{Z} \to
  \mathrm{NatAbsHypergroup}$, forming an inclusion homomorphism that is not a good homomorphism.
-/

@[expose] public section

section TotalMartyHypergroup

/-- Type wrapper equipping a nonempty carrier `H` with the total hyperoperation
$x \cdot y = H$, forming a genuinely multivalued Marty hypergroup whenever `H` is nontrivial. -/
@[ext]
structure TotalHypergroupoid (H : Type*) where
  /-- Wrap an element of `H` into `TotalHypergroupoid H`. -/
  ofVal ::
  /-- Underlying element of `H`. -/
  val : H

namespace TotalHypergroupoid

open Hyperop

variable {H : Type*}

/-- Unwrapping `TotalHypergroupoid.ofVal x` recovers `x`. -/
@[simp] theorem val_ofVal (x : H) : (ofVal x).val = x := rfl

/-- Re-wrapping the underlying value of an element of `TotalHypergroupoid H` yields the same
element. -/
@[simp] theorem ofVal_val (x : TotalHypergroupoid H) : ofVal x.val = x := rfl

variable (H) in
/-- Canonical equivalence between `TotalHypergroupoid H` and `H`. -/
def equiv : TotalHypergroupoid H ≃ H where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `TotalHypergroupoid.equiv` extracts the underlying element of `H`. -/
@[simp, grind =] theorem equiv_apply (x : TotalHypergroupoid H) : equiv H x = x.val := rfl

/-- Applying the inverse of `TotalHypergroupoid.equiv` wraps an element via
`TotalHypergroupoid.ofVal`. -/
@[simp, grind =] theorem equiv_symm_apply (x : H) : (equiv H).symm x = ofVal x := rfl

/-- `TotalHypergroupoid H` is nonempty whenever `H` is nonempty. -/
instance instNonempty [h : Nonempty H] : Nonempty (TotalHypergroupoid H) :=
  h.map ofVal

/-- `TotalHypergroupoid H` is nontrivial whenever `H` is nontrivial. -/
instance instNontrivial [Nontrivial H] : Nontrivial (TotalHypergroupoid H) :=
  (equiv H).symm.injective.nontrivial

/-- Total hypergroupoid structure on `TotalHypergroupoid H` for nonempty `H`, where every binary
product equals `Set.univ`. -/
instance instHypergroupoid [Nonempty H] : Hypergroupoid (TotalHypergroupoid H) where
  hop _ _ := Set.univ
  hop_nonempty _ _ := Set.univ_nonempty

/-- In `TotalHypergroupoid H`, every binary hyperproduct equals `Set.univ`. -/
@[simp, grind =] theorem hop_eq_univ [Nonempty H] (x y : TotalHypergroupoid H) :
    Hypergroupoid.hop x y = Set.univ := rfl

/-- For any nonempty carrier `H`, `TotalHypergroupoid H` is a Marty hypergroup. -/
instance instMartyHypergroup [Nonempty H] : MartyHypergroup (TotalHypergroupoid H) where
  hop_assoc _ _ _ := by
    ext x
    simp only [hop_eq_univ, mem_hopRight_iff, mem_hopLeft_iff, Set.mem_univ, and_true, exists_const]
  hopLeft_univ _ := by
    ext x
    simp only [hop_eq_univ, mem_hopLeft_iff, Set.mem_univ, and_true, exists_const]
  hopRight_univ _ := by
    ext x
    simp only [hop_eq_univ, mem_hopRight_iff, Set.mem_univ, and_true, exists_const]

end TotalHypergroupoid

end TotalMartyHypergroup

section SymmetricNatHypergroup

/-- Type wrapper on `ℕ` carrying the symmetric quotient abelian canonical hypergroup structure
representing $\mathbb{Z} / \{\pm 1\}$ under multivalued hyperaddition
$a \boxplus b = \{a + b, \lvert a - b \rvert\}$, scalar zero `0`, and self-inverse `-a = a`. -/
@[ext]
structure NatAbsHypergroup where
  /-- Wrap a natural number into `NatAbsHypergroup`. -/
  ofVal ::
  /-- Underlying natural number of an element of `NatAbsHypergroup`. -/
  val : ℕ

namespace NatAbsHypergroup

open Hyperop

/-- Unwrapping `NatAbsHypergroup.ofVal n` recovers `n`. -/
@[simp] theorem val_ofVal (n : ℕ) : (ofVal n).val = n := rfl

/-- Re-wrapping the underlying natural number of an element of `NatAbsHypergroup` yields the same
element. -/
@[simp] theorem ofVal_val (a : NatAbsHypergroup) : ofVal a.val = a := rfl

/-- Canonical equivalence between `NatAbsHypergroup` and `ℕ`. -/
def equiv : NatAbsHypergroup ≃ ℕ where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `NatAbsHypergroup.equiv`. -/
lemma equiv_def : equiv = ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Applying `NatAbsHypergroup.equiv` extracts the underlying natural number. -/
@[simp, grind =] theorem equiv_apply (a : NatAbsHypergroup) : equiv a = a.val := rfl

/-- Applying the inverse of `NatAbsHypergroup.equiv` wraps a natural number via
`NatAbsHypergroup.ofVal`. -/
@[simp, grind =] theorem equiv_symm_apply (n : ℕ) : equiv.symm n = ofVal n := rfl

/-- Scalar zero `0` of `NatAbsHypergroup`, wrapping `0 : ℕ`. -/
instance instZero : Zero NatAbsHypergroup := ⟨ofVal 0⟩

/-- Definitional unfolding of `0 : NatAbsHypergroup` as `ofVal 0`. -/
lemma zero_def : (0 : NatAbsHypergroup) = ofVal 0 := rfl

/-- The underlying natural number of `0 : NatAbsHypergroup` is `0`. -/
@[simp, grind =] theorem val_zero : (0 : NatAbsHypergroup).val = 0 := rfl

/-- Self-inverse negation `-a = a` on `NatAbsHypergroup`. -/
instance instNeg : Neg NatAbsHypergroup := ⟨fun a ↦ a⟩

/-- Every element of `NatAbsHypergroup` is its own additive inverse (`-a = a`). -/
@[simp, grind =] theorem neg_eq_self (a : NatAbsHypergroup) : -a = a := rfl

/-- `NatAbsHypergroup` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial NatAbsHypergroup :=
  equiv.symm.injective.nontrivial

/-- Symmetric quotient hypergroupoid structure on `NatAbsHypergroup` with multivalued hyperaddition
$a \boxplus b = \{a + b, \lvert a - b \rvert\}$. -/
instance instHypergroupoid : Hypergroupoid NatAbsHypergroup where
  hop a b := {ofVal (a.val + b.val), ofVal (↑a.val - ↑b.val : ℤ).natAbs}
  hop_nonempty a b := ⟨ofVal (a.val + b.val), Or.inl rfl⟩

/-- Explicit set formula for hyperaddition in `NatAbsHypergroup`. -/
theorem hop_eq (a b : NatAbsHypergroup) :
    Hypergroupoid.hop a b = {ofVal (a.val + b.val), ofVal (↑a.val - ↑b.val : ℤ).natAbs} := rfl

private lemma neg_is_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : -ε = 1 ∨ -ε = -1 := by
  rcases hε with rfl | rfl <;> omega

/-- Sign representation of hyperaddition in `NatAbsHypergroup`: $m \in a \boxplus b$ if and only if
$(m : \mathbb{Z}) = \varepsilon_1 a + \varepsilon_2 b$ for some signs
$\varepsilon_1, \varepsilon_2 \in \{1, -1\}$. -/
theorem mem_hop_iff_sign {a b m : NatAbsHypergroup} :
    m ∈ Hypergroupoid.hop a b ↔
      ∃ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
        (m.val : ℤ) = ε₁ * a.val + ε₂ * b.val := by
  simp only [hop_eq, Set.mem_insert_iff, Set.mem_singleton_iff, NatAbsHypergroup.ext_iff]
  constructor
  · rintro (hm | hm)
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by omega⟩
    · by_cases h : (b.val : ℤ) ≤ a.val
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by omega⟩
      · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by omega⟩
  · rintro ⟨ε₁, ε₂, rfl | rfl, rfl | rfl, hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

/-- Three-term sign representation of $(a \boxplus b) \boxplus c$ in `NatAbsHypergroup`:
$m \in (a \boxplus b) \boxplus c$ if and only if
$(m : \mathbb{Z}) = \varepsilon_1 a + \varepsilon_2 b + \varepsilon_3 c$ for some signs
$\varepsilon_1, \varepsilon_2, \varepsilon_3 \in \{1, -1\}$. -/
theorem mem_hopRight_hop_iff_sign {a b c m : NatAbsHypergroup} :
    m ∈ hopRight Hypergroupoid.hop (Hypergroupoid.hop a b) c ↔
      ∃ ε₁ ε₂ ε₃ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ (ε₃ = 1 ∨ ε₃ = -1) ∧
        (m.val : ℤ) = ε₁ * a.val + ε₂ * b.val + ε₃ * c.val := by
  simp only [mem_hopRight_iff, mem_hop_iff_sign]
  constructor
  · rintro ⟨u, ⟨ε₁, ε₂, hε₁, hε₂, hu⟩, δ₁, δ₂, rfl | rfl, hδ₂, hm⟩
    · exact ⟨ε₁, ε₂, δ₂, hε₁, hε₂, hδ₂, by omega⟩
    · refine ⟨-ε₁, -ε₂, δ₂, neg_is_sign hε₁, neg_is_sign hε₂, hδ₂, ?_⟩
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hδ₂ with rfl | rfl <;>
        omega
  · rintro ⟨ε₁, ε₂, ε₃, hε₁, hε₂, hε₃, hm⟩
    by_cases hs : 0 ≤ ε₁ * a.val + ε₂ * b.val
    · refine ⟨ofVal (ε₁ * a.val + ε₂ * b.val).natAbs, ⟨ε₁, ε₂, hε₁, hε₂, ?_⟩,
        1, ε₃, Or.inl rfl, hε₃, ?_⟩ <;> dsimp only <;> omega
    · refine ⟨ofVal (ε₁ * a.val + ε₂ * b.val).natAbs,
        ⟨-ε₁, -ε₂, neg_is_sign hε₁, neg_is_sign hε₂, ?_⟩, -1, ε₃, Or.inr rfl, hε₃, ?_⟩ <;>
        dsimp only
      · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> omega
      · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;>
          omega

/-- Hyperaddition on `NatAbsHypergroup` is commutative. -/
theorem isComm_hop :
    IsComm (Hypergroupoid.hop (H := NatAbsHypergroup)) := by
  rw [isComm_iff]
  intro a b
  ext m
  rw [mem_hop_iff_sign, mem_hop_iff_sign]
  exact ⟨fun ⟨ε₁, ε₂, h1, h2, hm⟩ ↦ ⟨ε₂, ε₁, h2, h1, by omega⟩,
    fun ⟨ε₂, ε₁, h2, h1, hm⟩ ↦ ⟨ε₁, ε₂, h1, h2, by omega⟩⟩

private lemma zero_hop_aux (a : NatAbsHypergroup) : Hypergroupoid.hop 0 a = {a} := by
  ext m
  simp only [hop_eq, val_zero, Set.mem_insert_iff, Set.mem_singleton_iff, NatAbsHypergroup.ext_iff]
  omega

private lemma mem_hop_of_mem_hop {x y z : NatAbsHypergroup}
    (hz : z ∈ Hypergroupoid.hop x y) : x ∈ Hypergroupoid.hop z y := by
  rw [mem_hop_iff_sign]
  rcases mem_hop_iff_sign.mp hz with ⟨ε₁, ε₂, rfl | rfl, rfl | rfl, h⟩
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by omega⟩
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by omega⟩
  · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by omega⟩
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by omega⟩

/-- `NatAbsHypergroup` is an abelian canonical hypergroup under $a \boxplus b =
\{a + b, \lvert a - b \rvert\}$, zero `0`, and self-inverse `-a = a`. -/
instance instAbelianCanonicalHypergroup : AbelianCanonicalHypergroup NatAbsHypergroup where
  hop_assoc a b c := by
    rw [isComm_hop.hopLeft_eq_hopRight a (Hypergroupoid.hop b c), isComm_hop.comm b c]
    ext m
    rw [mem_hopRight_hop_iff_sign, mem_hopRight_hop_iff_sign]
    exact ⟨fun ⟨ε₁, ε₂, ε₃, h1, h2, h3, hm⟩ ↦ ⟨ε₃, ε₂, ε₁, h3, h2, h1, by omega⟩,
      fun ⟨ε₃, ε₂, ε₁, h3, h2, h1, hm⟩ ↦ ⟨ε₁, ε₂, ε₃, h1, h2, h3, by omega⟩⟩
  zero_hop a := by exact zero_hop_aux a
  hop_zero a := by exact (isComm_hop.comm a 0).trans (zero_hop_aux a)
  hop_comm := isComm_hop.comm
  zero_mem_hop_neg x := by
    rw [neg_eq_self, hop_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr (by ext; simp only [val_zero, sub_self, Int.natAbs_zero])
  hop_neg_comm _ := rfl
  mem_hop_neg_of_mem_hop hz := by rw [neg_eq_self]; exact mem_hop_of_mem_hop hz
  mem_neg_hop_of_mem_hop {x y z} hz := by
    rw [neg_eq_self, isComm_hop.comm x z]
    exact mem_hop_of_mem_hop (isComm_hop.comm x y ▸ hz)

/-- Hyperaddition in `NatAbsHypergroup` is genuinely multivalued:
$1 \boxplus 2 = \{3, 1\}$ contains two distinct elements. -/
theorem nontrivial_hop : (Hypergroupoid.hop (ofVal 1) (ofVal 2)).Nontrivial :=
  ⟨ofVal 3, Or.inl rfl, ofVal 1, Or.inr rfl, fun h ↦ by
    have h31 : 3 = 1 := congrArg val h
    omega⟩

/-- Canonical absolute-value projection $\mathbb{Z} \to \mathrm{NatAbsHypergroup}$ mapping
$z \in \mathbb{Z}$ to $\lvert z \rvert \in \mathbb{N}$. -/
def ofInt (z : ℤ) : NatAbsHypergroup := ofVal z.natAbs

/-- Definitional unfolding of `NatAbsHypergroup.ofInt`. -/
lemma ofInt_def (z : ℤ) : ofInt z = ofVal z.natAbs := rfl

/-- The underlying natural number of `NatAbsHypergroup.ofInt z` is `z.natAbs`. -/
@[simp, grind =] theorem val_ofInt (z : ℤ) : (ofInt z).val = z.natAbs := rfl

/-- `NatAbsHypergroup.ofInt` maps `0 : ℤ` to `0 : NatAbsHypergroup`. -/
@[simp, grind =] theorem ofInt_zero : ofInt 0 = 0 := rfl

/-- `NatAbsHypergroup.ofInt` is invariant under integer negation. -/
@[simp, grind =] theorem ofInt_neg (z : ℤ) : ofInt (-z) = ofInt z := by
  ext; simp only [val_ofInt, Int.natAbs_neg]

/-- `NatAbsHypergroup.ofInt` maps a coerced natural number `n` to `NatAbsHypergroup.ofVal n`. -/
@[simp, grind =] theorem ofInt_natCast (n : ℕ) : ofInt (n : ℤ) = ofVal n := by
  ext; simp only [val_ofInt, Int.natAbs_natCast]

/-- The integer absolute-value projection `NatAbsHypergroup.ofInt` ($\mathbb{Z} \to
\mathrm{NatAbsHypergroup}$) is an inclusion homomorphism from `ℤ` (under singleton addition) to
`NatAbsHypergroup`. -/
theorem isInclusionHom_ofInt : Hypergroupoid.IsInclusionHom ofInt := by
  intro x y z hz
  simp only [Add.hop_eq_singleton, Set.image_singleton, Set.mem_singleton_iff] at hz
  subst hz
  rw [mem_hop_iff_sign, val_ofInt, val_ofInt, val_ofInt]
  by_cases hxy : 0 ≤ x + y
  · by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by omega⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by omega⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by omega⟩
    · omega
  · by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · omega
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by omega⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by omega⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by omega⟩

/-- The integer absolute-value projection `NatAbsHypergroup.ofInt` ($\mathbb{Z} \to
\mathrm{NatAbsHypergroup}$) is not a good homomorphism from `ℤ` to `NatAbsHypergroup`. -/
theorem not_isGoodHom_ofInt : ¬ Hypergroupoid.IsGoodHom ofInt := by
  intro hg
  have h1 := hg 1 (-2)
  simp only [Add.hop_eq_singleton, Set.image_singleton] at h1
  have hmem : ofVal 3 ∈ Hypergroupoid.hop (ofInt 1) (ofInt (-2)) := Or.inl rfl
  rw [← h1, Set.mem_singleton_iff, NatAbsHypergroup.ext_iff] at hmem
  simp only [val_ofInt] at hmem
  omega

end NatAbsHypergroup

end SymmetricNatHypergroup

section MultivaluedWitnesses

namespace CanonicalHypergroup

open Hyperop

/-- Positive non-vacuity witness for `MartyHypergroup` with genuinely multivalued products on a
nontrivial carrier. -/
theorem exists_nontrivial_martyHypergroup :
    ∃ (H : Type) (_ : Nontrivial H) (_ : MartyHypergroup H) (x y : H),
      (Hypergroupoid.hop x y).Nontrivial := by
  refine ⟨TotalHypergroupoid ℤ, inferInstance, inferInstance, .ofVal 0, .ofVal 0, ?_⟩
  rw [TotalHypergroupoid.hop_eq_univ]
  exact ⟨.ofVal 0, Set.mem_univ _, .ofVal 1, Set.mem_univ _, fun h ↦ by
    have h01 : (0 : ℤ) = 1 := congrArg TotalHypergroupoid.val h
    omega⟩

/-- Genuinely multivalued witness for `AbelianCanonicalHypergroup` on a nontrivial carrier. -/
theorem exists_nontrivial_multivalued_abelianCanonicalHypergroup :
    ∃ (H : Type) (_ : Nontrivial H) (_ : AbelianCanonicalHypergroup H) (x y : H),
      (Hypergroupoid.hop x y).Nontrivial :=
  ⟨NatAbsHypergroup, inferInstance, inferInstance, .ofVal 1, .ofVal 2,
    NatAbsHypergroup.nontrivial_hop⟩

/-- Genuinely multivalued witness for `CanonicalHypergroup` on a nontrivial carrier. -/
theorem exists_nontrivial_multivalued_canonicalHypergroup :
    ∃ (H : Type) (_ : Nontrivial H) (_ : CanonicalHypergroup H) (x y : H),
      (Hypergroupoid.hop x y).Nontrivial :=
  ⟨NatAbsHypergroup, inferInstance, inferInstance, .ofVal 1, .ofVal 2,
    NatAbsHypergroup.nontrivial_hop⟩

/-- Genuinely multivalued positive non-vacuity witness for `Hyperop.HasSymmetricInverse` on a
nontrivial carrier. -/
theorem exists_nontrivial_multivalued_hasSymmetricInverse :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (zero : H) (neg : H → H),
      HasSymmetricInverse hop zero neg ∧ ∃ x y : H, (hop x y).Nontrivial :=
  ⟨NatAbsHypergroup, inferInstance, Hypergroupoid.hop, 0, Neg.neg,
    CanonicalHypergroup.hasSymmetricInverse NatAbsHypergroup,
    .ofVal 1, .ofVal 2, NatAbsHypergroup.nontrivial_hop⟩

/-- Genuinely multivalued positive non-vacuity witness for `Hyperop.IsReversibleHyperop` on a
nontrivial carrier. -/
theorem exists_nontrivial_multivalued_isReversibleHyperop :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (neg : H → H),
      IsReversibleHyperop hop neg ∧ ∃ x y : H, (hop x y).Nontrivial :=
  ⟨NatAbsHypergroup, inferInstance, Hypergroupoid.hop, Neg.neg,
    CanonicalHypergroup.isReversibleHyperop NatAbsHypergroup,
    .ofVal 1, .ofVal 2, NatAbsHypergroup.nontrivial_hop⟩

/-- Genuinely multivalued positive non-vacuity witness for `Hyperop.IsReproductive` on a nontrivial
carrier. -/
theorem exists_nontrivial_multivalued_isReproductive :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H),
      IsReproductive hop ∧ ∃ x y : H, (hop x y).Nontrivial :=
  ⟨NatAbsHypergroup, inferInstance, Hypergroupoid.hop,
    CanonicalHypergroup.isReproductive NatAbsHypergroup,
    .ofVal 1, .ofVal 2, NatAbsHypergroup.nontrivial_hop⟩


/-- Witness separating `Hypergroupoid.IsInclusionHom` from `Hypergroupoid.IsGoodHom` between
nontrivial canonical hypergroups via $\lvert \cdot \rvert : \mathbb{Z} \to
\mathrm{NatAbsHypergroup}$. -/
theorem exists_nontrivial_isInclusionHom_and_not_isGoodHom :
    ∃ (H H' : Type) (_ : Nontrivial H) (_ : Nontrivial H')
      (_ : CanonicalHypergroup H) (_ : AbelianCanonicalHypergroup H') (f : H → H'),
      Hypergroupoid.IsInclusionHom f ∧ ¬ Hypergroupoid.IsGoodHom f :=
  ⟨ℤ, NatAbsHypergroup, inferInstance, inferInstance, inferInstance, inferInstance,
    NatAbsHypergroup.ofInt, NatAbsHypergroup.isInclusionHom_ofInt,
    NatAbsHypergroup.not_isGoodHom_ofInt⟩


end CanonicalHypergroup

end MultivaluedWitnesses
