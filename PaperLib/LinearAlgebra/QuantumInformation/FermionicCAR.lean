module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Data.ZMod.Basic

/-!
# Fermionic Canonical Anticommutation Relations and Majorana Operators

This module develops the finite-mode fermionic Fock space $\mathcal{F}_m \cong \mathbb{C}^{2^m}$
indexed by occupation bitstrings `FockIndex m = Fin m → Bool`, Majorana label combinatorics and
disjoint-union cocycle phases, and the concrete Jordan–Wigner representation of the $2m$ Majorana
operators $\gamma_0, \dots, \gamma_{2m-1}$, together with the fermionic annihilation, creation,
and occupation-number operators satisfying the canonical anticommutation relations (CAR).

## Main declarations

- `QuantumInformation.FockIndex`, `QuantumInformation.FockOp`, `QuantumInformation.card_fockIndex`:
  occupation bitstrings and linear operators on the $m$-mode fermionic Fock space.
- `QuantumInformation.majoranaMode`, `QuantumInformation.majoranaEvenIdx`,
  `QuantumInformation.majoranaOddIdx`, `QuantumInformation.majoranaPair`,
  `QuantumInformation.majoranaLabelSet`, `QuantumInformation.majoranaParity`,
  `QuantumInformation.paritySign`, `QuantumInformation.localMajoranaParity`,
  `QuantumInformation.fermionicSupport`, `QuantumInformation.fermionicSupportPair`,
  `QuantumInformation.majoranaInversionCount`, `QuantumInformation.majoranaJoinPhase`:
  Majorana index combinatorics, $\mathbb{Z}_2$ parity signs, fermionic supports, and disjoint-union
  cocycle phases.
- `QuantumInformation.jwSign`, `QuantumInformation.majoranaOp`,
  `QuantumInformation.majoranaOp_isHermitian`, `QuantumInformation.majoranaOp_sq`,
  `QuantumInformation.majoranaOp_mul_comm_of_ne`, `QuantumInformation.majoranaOp_anticomm`:
  Jordan–Wigner parity signs, concrete Jordan–Wigner Majorana operators, and their Clifford
  algebra relations.
- `QuantumInformation.fermionicAnnihilation`, `QuantumInformation.fermionicCreation`,
  `QuantumInformation.fermionicNumberOp`, `QuantumInformation.totalNumberOp`,
  `QuantumInformation.fermionicAnnihilation_anticomm`,
  `QuantumInformation.fermionicCreation_anticomm`,
  `QuantumInformation.fermionicCreation_annihilation_anticomm`,
  `QuantumInformation.fermionicNumberOp_isHermitian`,
  `QuantumInformation.fermionicNumberOp_sq`, `QuantumInformation.fermionicNumberOp_apply`,
  `QuantumInformation.majoranaOp_two_modes_witness`:
  canonical creation, annihilation, and occupation-number operators, CAR relations, projection
  properties, and a concrete two-mode non-degeneracy witness.
-/

@[expose] public section

open scoped Matrix

namespace QuantumInformation

/-! ### Section 1: Occupation Fock Space and Majorana Combinatorics -/

section MajoranaCombinatorics

/-- Occupation-number basis index for an $m$-mode fermionic Fock space. -/
abbrev FockIndex (m : ℕ) : Type := Fin m → Bool

/-- Linear operators on the $m$-mode fermionic Fock space represented as complex matrices in the
occupation-number basis. -/
abbrev FockOp (m : ℕ) : Type := Matrix (FockIndex m) (FockIndex m) ℂ

/-- The occupation-number basis of the $m$-mode fermionic Fock space has cardinality $2^m$. -/
theorem card_fockIndex (m : ℕ) : Fintype.card (FockIndex m) = 2 ^ m := by
  simp [FockIndex]

/-- Fermionic mode index $\lfloor a / 2 \rfloor \in \mathrm{Fin}\,m$ associated with a Majorana
label $a \in \mathrm{Fin}(2m)$. -/
def majoranaMode {m : ℕ} (a : Fin (2 * m)) : Fin m :=
  ⟨a.val / 2, by omega⟩

/-- Definitional formula for `majoranaMode`. -/
theorem majoranaMode_def {m : ℕ} (a : Fin (2 * m)) :
    majoranaMode a = ⟨a.val / 2, by omega⟩ := rfl

/-- Underlying natural-number value of `majoranaMode`. -/
@[simp] theorem majoranaMode_val {m : ℕ} (a : Fin (2 * m)) :
    (majoranaMode a).val = a.val / 2 := rfl

/-- Even Majorana label $2j \in \mathrm{Fin}(2m)$ associated with mode $j \in \mathrm{Fin}\,m$. -/
def majoranaEvenIdx {m : ℕ} (j : Fin m) : Fin (2 * m) :=
  ⟨2 * j.val, by omega⟩

/-- Definitional formula for `majoranaEvenIdx`. -/
theorem majoranaEvenIdx_def {m : ℕ} (j : Fin m) :
    majoranaEvenIdx j = ⟨2 * j.val, by omega⟩ := rfl

/-- Underlying natural-number value of `majoranaEvenIdx`. -/
@[simp] theorem majoranaEvenIdx_val {m : ℕ} (j : Fin m) :
    (majoranaEvenIdx j).val = 2 * j.val := rfl

/-- Odd Majorana label $2j + 1 \in \mathrm{Fin}(2m)$ associated with mode
$j \in \mathrm{Fin}\,m$. -/
def majoranaOddIdx {m : ℕ} (j : Fin m) : Fin (2 * m) :=
  ⟨2 * j.val + 1, by omega⟩

/-- Definitional formula for `majoranaOddIdx`. -/
theorem majoranaOddIdx_def {m : ℕ} (j : Fin m) :
    majoranaOddIdx j = ⟨2 * j.val + 1, by omega⟩ := rfl

/-- Underlying natural-number value of `majoranaOddIdx`. -/
@[simp] theorem majoranaOddIdx_val {m : ℕ} (j : Fin m) :
    (majoranaOddIdx j).val = 2 * j.val + 1 := rfl

/-- The two-element set $\{2j, 2j+1\}$ of Majorana labels belonging to fermionic mode $j$. -/
def majoranaPair {m : ℕ} (j : Fin m) : Finset (Fin (2 * m)) :=
  {majoranaEvenIdx j, majoranaOddIdx j}

/-- Definitional formula for `majoranaPair`. -/
theorem majoranaPair_def {m : ℕ} (j : Fin m) :
    majoranaPair j = {majoranaEvenIdx j, majoranaOddIdx j} := rfl

/-- The even and odd Majorana labels of the same mode are distinct. -/
theorem majoranaEvenIdx_ne_majoranaOddIdx {m : ℕ} (j : Fin m) :
    majoranaEvenIdx j ≠ majoranaOddIdx j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [majoranaEvenIdx_val, majoranaOddIdx_val] at hv
  omega

/-- Each mode carries exactly two Majorana labels. -/
theorem card_majoranaPair {m : ℕ} (j : Fin m) :
    (majoranaPair j).card = 2 := by
  rw [majoranaPair_def, Finset.card_pair (majoranaEvenIdx_ne_majoranaOddIdx j)]

/-- Membership in `majoranaPair j` is equivalent to having `majoranaMode a = j`. -/
@[simp] theorem mem_majoranaPair_iff {m : ℕ} {j : Fin m} {a : Fin (2 * m)} :
    a ∈ majoranaPair j ↔ majoranaMode a = j := by
  rw [majoranaPair_def, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · ext; simp
    · ext; simp; omega
  · intro h
    have hv : a.val / 2 = j.val := congrArg Fin.val h
    by_cases hmod : a.val % 2 = 0
    · left
      ext
      simp only [majoranaEvenIdx_val]
      omega
    · right
      ext
      simp only [majoranaOddIdx_val]
      omega

/-- Majorana label pairs of distinct modes are disjoint. -/
theorem majoranaPair_disjoint_of_ne {m : ℕ} {j l : Fin m} (hjl : j ≠ l) :
    Disjoint (majoranaPair j) (majoranaPair l) := by
  rw [Finset.disjoint_left]
  intro a haj hal
  rw [mem_majoranaPair_iff] at haj hal
  exact hjl (haj.symm.trans hal)

/-- The mode of the even Majorana label `majoranaEvenIdx j` is `j`. -/
@[simp] theorem majoranaMode_majoranaEvenIdx {m : ℕ} (j : Fin m) :
    majoranaMode (majoranaEvenIdx j) = j := by
  ext
  simp

/-- The mode of the odd Majorana label `majoranaOddIdx j` is `j`. -/
@[simp] theorem majoranaMode_majoranaOddIdx {m : ℕ} (j : Fin m) :
    majoranaMode (majoranaOddIdx j) = j := by
  ext
  simp
  omega

/-- Set $\mathcal{M}(e) = \bigcup_{j \in e} \{2j, 2j+1\}$ of Majorana labels attached to a subset
$e \subseteq \mathrm{Fin}\,m$ of fermionic modes. -/
def majoranaLabelSet {m : ℕ} (e : Finset (Fin m)) : Finset (Fin (2 * m)) :=
  e.biUnion majoranaPair

/-- Definitional formula for `majoranaLabelSet`. -/
theorem majoranaLabelSet_def {m : ℕ} (e : Finset (Fin m)) :
    majoranaLabelSet e = e.biUnion majoranaPair := rfl

/-- A Majorana label lies in $\mathcal{M}(e)$ iff its fermionic mode lies in $e$. -/
@[simp] theorem mem_majoranaLabelSet_iff {m : ℕ} {e : Finset (Fin m)} {a : Fin (2 * m)} :
    a ∈ majoranaLabelSet e ↔ majoranaMode a ∈ e := by
  rw [majoranaLabelSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, ha⟩
    rwa [mem_majoranaPair_iff.mp ha]
  · intro ha
    exact ⟨majoranaMode a, ha, mem_majoranaPair_iff.mpr rfl⟩

/-- The Majorana label set of the empty mode set is empty. -/
@[simp] theorem majoranaLabelSet_empty {m : ℕ} :
    majoranaLabelSet (∅ : Finset (Fin m)) = ∅ := by
  simp [majoranaLabelSet_def]

/-- The Majorana label set of all modes is the full set of $2m$ Majorana labels. -/
@[simp] theorem majoranaLabelSet_univ {m : ℕ} :
    majoranaLabelSet (Finset.univ : Finset (Fin m)) = Finset.univ := by
  ext a
  simp

/-- The Majorana label set $\mathcal{M}(e)$ has cardinality $2|e|$. -/
theorem card_majoranaLabelSet {m : ℕ} (e : Finset (Fin m)) :
    (majoranaLabelSet e).card = 2 * e.card := by
  rw [majoranaLabelSet_def, Finset.card_biUnion]
  · simp [card_majoranaPair, mul_comm]
  · intro j _ l _ hjl
    exact majoranaPair_disjoint_of_ne hjl

/-- `majoranaLabelSet` is monotone with respect to inclusion of mode sets. -/
theorem majoranaLabelSet_mono {m : ℕ} {e₁ e₂ : Finset (Fin m)} (h : e₁ ⊆ e₂) :
    majoranaLabelSet e₁ ⊆ majoranaLabelSet e₂ := by
  intro a ha
  rw [mem_majoranaLabelSet_iff] at ha ⊢
  exact h ha

/-- Total $\mathbb{Z}_2$ parity $\pi(A) = |A| \bmod 2$ of a subset of Majorana labels. -/
def majoranaParity {m : ℕ} (A : Finset (Fin (2 * m))) : ZMod 2 :=
  (A.card : ZMod 2)

/-- Definitional formula for `majoranaParity`. -/
theorem majoranaParity_def {m : ℕ} (A : Finset (Fin (2 * m))) :
    majoranaParity A = (A.card : ZMod 2) := rfl

/-- The empty subset of Majorana labels has even parity. -/
@[simp] theorem majoranaParity_empty {m : ℕ} :
    majoranaParity (∅ : Finset (Fin (2 * m))) = 0 := by
  simp [majoranaParity_def]

/-- A singleton Majorana subset has odd parity. -/
@[simp] theorem majoranaParity_singleton {m : ℕ} (a : Fin (2 * m)) :
    majoranaParity ({a} : Finset (Fin (2 * m))) = 1 := by
  simp [majoranaParity_def]

/-- Parity is additive over disjoint unions. -/
theorem majoranaParity_union_of_disjoint {m : ℕ} {A B : Finset (Fin (2 * m))}
    (h : Disjoint A B) :
    majoranaParity (A ∪ B) = majoranaParity A + majoranaParity B := by
  simp [majoranaParity_def, Finset.card_union_of_disjoint h]

/-- Parity is additive under symmetric difference. -/
theorem majoranaParity_symmDiff {m : ℕ} (A B : Finset (Fin (2 * m))) :
    majoranaParity (symmDiff A B) = majoranaParity A + majoranaParity B := by
  have h1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have h2 : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter B A).symm
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hd1 : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hd2 : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter B A
  have hd3 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hcA : majoranaParity A = majoranaParity (A \ B) + majoranaParity (A ∩ B) := by
    conv_lhs => rw [h1]
    exact majoranaParity_union_of_disjoint hd1
  have hcB : majoranaParity B = majoranaParity (B \ A) + majoranaParity (A ∩ B) := by
    conv_lhs => rw [h2]
    exact majoranaParity_union_of_disjoint hd2
  have hcSD : majoranaParity (symmDiff A B) = majoranaParity (A \ B) + majoranaParity (B \ A) := by
    rw [hsd]
    exact majoranaParity_union_of_disjoint hd3
  rw [hcSD, hcA, hcB]
  have htwo : majoranaParity (A ∩ B) + majoranaParity (A ∩ B) = 0 := CharTwo.add_self_eq_zero _
  calc
    majoranaParity (A \ B) + majoranaParity (B \ A)
        = majoranaParity (A \ B) + majoranaParity (B \ A) + 0 := (add_zero _).symm
    _ = majoranaParity (A \ B) + majoranaParity (B \ A) +
          (majoranaParity (A ∩ B) + majoranaParity (A ∩ B)) := by rw [htwo]
    _ = (majoranaParity (A \ B) + majoranaParity (A ∩ B)) +
          (majoranaParity (B \ A) + majoranaParity (A ∩ B)) := by abel

/-- Character $(-1)^p \in \{\pm 1\} \subset \mathbb{C}$ associated with $p \in \mathbb{Z}_2$. -/
def paritySign (p : ZMod 2) : ℂ :=
  (-1 : ℂ) ^ p.val

/-- Definitional formula for `paritySign`. -/
theorem paritySign_def (p : ZMod 2) :
    paritySign p = (-1 : ℂ) ^ p.val := rfl

/-- Even parity maps to sign $+1$. -/
@[simp] theorem paritySign_zero : paritySign 0 = 1 := by
  simp [paritySign_def]

/-- Odd parity maps to sign $-1$. -/
@[simp] theorem paritySign_one : paritySign 1 = -1 := by
  rw [paritySign_def]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp [h1]

private theorem zmod_two_eq_zero_or_one (p : ZMod 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · left; rfl
  · right; rfl

/-- `paritySign` is a group homomorphism from $(\mathbb{Z}_2, +)$ to
$(\mathbb{C}^\times, \cdot)$. -/
theorem paritySign_add (p q : ZMod 2) :
    paritySign (p + q) = paritySign p * paritySign q := by
  rcases zmod_two_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one q with rfl | rfl
  · simp
  · simp
  · simp
  · have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    simp [h2]

/-- Every parity sign squares to $1$. -/
@[simp] theorem paritySign_mul_self (p : ZMod 2) :
    paritySign p * paritySign p = 1 := by
  rcases zmod_two_eq_zero_or_one p with rfl | rfl <;> simp

/-- Parity signs are real (invariant under complex conjugation). -/
@[simp] theorem star_paritySign (p : ZMod 2) :
    star (paritySign p) = paritySign p := by
  rcases zmod_two_eq_zero_or_one p with rfl | rfl <;> simp

/-- Parity signs have unit modulus. -/
@[simp] theorem norm_paritySign (p : ZMod 2) :
    ‖paritySign p‖ = 1 := by
  rcases zmod_two_eq_zero_or_one p with rfl | rfl <;> simp

private theorem neg_one_pow_eq_paritySign (n : ℕ) :
    (-1 : ℂ) ^ n = paritySign (n : ZMod 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, paritySign_add, paritySign_one, mul_neg, mul_one]

/-- Local $\mathbb{Z}_2$ parity $q_j(A) = |A \cap \{2j, 2j+1\}| \bmod 2$ of $A$ at mode $j$. -/
def localMajoranaParity {m : ℕ} (j : Fin m) (A : Finset (Fin (2 * m))) : ZMod 2 :=
  ((A ∩ majoranaPair j).card : ZMod 2)

/-- Definitional formula for `localMajoranaParity`. -/
theorem localMajoranaParity_def {m : ℕ} (j : Fin m) (A : Finset (Fin (2 * m))) :
    localMajoranaParity j A = ((A ∩ majoranaPair j).card : ZMod 2) := rfl

/-- Total Majorana parity decomposes as the sum of local mode parities. -/
theorem majoranaParity_eq_sum_localMajoranaParity {m : ℕ} (A : Finset (Fin (2 * m))) :
    majoranaParity A = ∑ j : Fin m, localMajoranaParity j A := by
  have hpart : A = Finset.univ.biUnion fun j : Fin m ↦ A ∩ majoranaPair j := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, mem_majoranaPair_iff,
      true_and]
    exact ⟨fun ha ↦ ⟨majoranaMode a, ha, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha⟩
  have hcard : A.card = ∑ j : Fin m, (A ∩ majoranaPair j).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro j _ l _ hjl
    exact (majoranaPair_disjoint_of_ne hjl).mono Finset.inter_subset_right Finset.inter_subset_right
  simp only [majoranaParity_def, localMajoranaParity_def, hcard, Nat.cast_sum]

/-- Fermionic mode support $\mathrm{supp}_{\mathrm{f}}(A) = \{\lfloor a/2 \rfloor : a \in A\}$. -/
def fermionicSupport {m : ℕ} (A : Finset (Fin (2 * m))) : Finset (Fin m) :=
  A.image majoranaMode

/-- Definitional formula for `fermionicSupport`. -/
theorem fermionicSupport_def {m : ℕ} (A : Finset (Fin (2 * m))) :
    fermionicSupport A = A.image majoranaMode := rfl

/-- A mode $j$ lies in the fermionic support of $A$ iff $A$ meets `{2j, 2j+1}`. -/
theorem mem_fermionicSupport_iff {m : ℕ} {j : Fin m} {A : Finset (Fin (2 * m))} :
    j ∈ fermionicSupport A ↔ (A ∩ majoranaPair j).Nonempty := by
  rw [fermionicSupport_def, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_inter.mpr ⟨ha, mem_majoranaPair_iff.mpr rfl⟩⟩
  · rintro ⟨a, ha⟩
    rw [Finset.mem_inter, mem_majoranaPair_iff] at ha
    exact ⟨a, ha.1, ha.2⟩

/-- The fermionic support of the empty label set is empty. -/
@[simp] theorem fermionicSupport_empty {m : ℕ} :
    fermionicSupport (∅ : Finset (Fin (2 * m))) = ∅ := by
  simp [fermionicSupport_def]

/-- `fermionicSupport A ⊆ e` holds iff `A ⊆ majoranaLabelSet e`. -/
theorem fermionicSupport_subset_iff {m : ℕ} {A : Finset (Fin (2 * m))} {e : Finset (Fin m)} :
    fermionicSupport A ⊆ e ↔ A ⊆ majoranaLabelSet e := by
  constructor
  · intro h a ha
    rw [mem_majoranaLabelSet_iff]
    exact h (Finset.mem_image_of_mem majoranaMode ha)
  · intro h j hj
    rw [fermionicSupport_def, Finset.mem_image] at hj
    rcases hj with ⟨a, ha, rfl⟩
    exact mem_majoranaLabelSet_iff.mp (h ha)

/-- Joint fermionic mode support $\mathrm{supp}_{\mathrm{f}}(A) \cup \mathrm{supp}_{\mathrm{f}}(B)$
of a pair of Majorana label sets. -/
def fermionicSupportPair {m : ℕ} (A B : Finset (Fin (2 * m))) : Finset (Fin m) :=
  fermionicSupport A ∪ fermionicSupport B

/-- Definitional formula for `fermionicSupportPair`. -/
theorem fermionicSupportPair_def {m : ℕ} (A B : Finset (Fin (2 * m))) :
    fermionicSupportPair A B = fermionicSupport A ∪ fermionicSupport B := rfl

/-- `fermionicSupportPair A B ⊆ e` holds iff both `A` and `B` lie in `majoranaLabelSet e`. -/
theorem fermionicSupportPair_subset_iff {m : ℕ} {A B : Finset (Fin (2 * m))}
    {e : Finset (Fin m)} :
    fermionicSupportPair A B ⊆ e ↔ A ⊆ majoranaLabelSet e ∧ B ⊆ majoranaLabelSet e := by
  rw [fermionicSupportPair_def, Finset.union_subset_iff, fermionicSupport_subset_iff,
    fermionicSupport_subset_iff]

/-- `fermionicSupportPair` is symmetric in its two arguments. -/
theorem fermionicSupportPair_comm {m : ℕ} (A B : Finset (Fin (2 * m))) :
    fermionicSupportPair A B = fermionicSupportPair B A :=
  Finset.union_comm _ _

/-- `fermionicSupportPair A B` is empty iff both `A` and `B` are empty. -/
theorem fermionicSupportPair_eq_empty_iff {m : ℕ} {A B : Finset (Fin (2 * m))} :
    fermionicSupportPair A B = ∅ ↔ A = ∅ ∧ B = ∅ := by
  simp [fermionicSupportPair_def, fermionicSupport_def]

/-- Number $\nu(A, E) = |\{(a, e) \in A \times E : e < a\}|$ of inversions between $A$ and $E$. -/
def majoranaInversionCount {m : ℕ} (A E : Finset (Fin (2 * m))) : ℕ :=
  ((A ×ˢ E).filter fun p ↦ p.2 < p.1).card

/-- Definitional formula for `majoranaInversionCount`. -/
theorem majoranaInversionCount_def {m : ℕ} (A E : Finset (Fin (2 * m))) :
    majoranaInversionCount A E = ((A ×ˢ E).filter fun p ↦ p.2 < p.1).card := rfl

/-- Cocycle phase $\omega(A, E) = (-1)^{\nu(A, E)} i^{|A|\cdot|E|}$ relating $\Gamma_{A \cup E}$ to
$\Gamma_A \Gamma_E$ for disjoint label sets $A, E$. -/
def majoranaJoinPhase {m : ℕ} (A E : Finset (Fin (2 * m))) : ℂ :=
  (-1 : ℂ) ^ majoranaInversionCount A E * Complex.I ^ (A.card * E.card)

/-- Definitional formula for `majoranaJoinPhase`. -/
theorem majoranaJoinPhase_def {m : ℕ} (A E : Finset (Fin (2 * m))) :
    majoranaJoinPhase A E =
      (-1 : ℂ) ^ majoranaInversionCount A E * Complex.I ^ (A.card * E.card) := rfl

/-- The join phase with an empty left set is $1$. -/
@[simp] theorem majoranaJoinPhase_empty_left {m : ℕ} (E : Finset (Fin (2 * m))) :
    majoranaJoinPhase ∅ E = 1 := by
  simp [majoranaJoinPhase_def, majoranaInversionCount_def]

/-- The join phase with an empty right set is $1$. -/
@[simp] theorem majoranaJoinPhase_empty_right {m : ℕ} (A : Finset (Fin (2 * m))) :
    majoranaJoinPhase A ∅ = 1 := by
  simp [majoranaJoinPhase_def, majoranaInversionCount_def]

/-- Every join phase $\omega(A, E)$ has unit modulus. -/
@[simp] theorem norm_majoranaJoinPhase {m : ℕ} (A E : Finset (Fin (2 * m))) :
    ‖majoranaJoinPhase A E‖ = 1 := by
  simp [majoranaJoinPhase_def]

private theorem majoranaInversionCount_add_swap_of_disjoint {m : ℕ}
    {A E : Finset (Fin (2 * m))} (h : Disjoint A E) :
    majoranaInversionCount A E + majoranaInversionCount E A = A.card * E.card := by
  have hswap : majoranaInversionCount E A = ((A ×ˢ E).filter fun p ↦ p.1 < p.2).card := by
    rw [majoranaInversionCount_def]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  rw [majoranaInversionCount_def, hswap, ← Finset.card_union_of_disjoint]
  · have hunion : ((A ×ˢ E).filter fun p ↦ p.2 < p.1) ∪ ((A ×ˢ E).filter fun p ↦ p.1 < p.2) =
        A ×ˢ E := by
      ext ⟨a, e⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨hmem, _⟩ | ⟨hmem, _⟩) <;> exact hmem
      · rintro ⟨ha, he⟩
        have hne : a ≠ e := by
          intro hEq
          subst hEq
          exact Finset.disjoint_left.mp h ha he
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨⟨ha, he⟩, hlt⟩
        · exact Or.inl ⟨⟨ha, he⟩, hgt⟩
    rw [hunion, Finset.card_product]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2

/-- Swapping two disjoint label sets multiplies `majoranaJoinPhase` by the Koszul parity sign
`paritySign (majoranaParity A * majoranaParity E)`. -/
theorem majoranaJoinPhase_swap_of_disjoint {m : ℕ} {A E : Finset (Fin (2 * m))}
    (h : Disjoint A E) :
    majoranaJoinPhase A E =
      paritySign (majoranaParity A * majoranaParity E) * majoranaJoinPhase E A := by
  have hsum := majoranaInversionCount_add_swap_of_disjoint h
  have hsign : (-1 : ℂ) ^ majoranaInversionCount A E =
      paritySign (majoranaParity A * majoranaParity E) * (-1 : ℂ) ^ majoranaInversionCount E A := by
    have hmul : (-1 : ℂ) ^ (majoranaInversionCount A E + majoranaInversionCount E A) =
        paritySign (majoranaParity A * majoranaParity E) := by
      rw [hsum, neg_one_pow_eq_paritySign, Nat.cast_mul]
      rfl
    rw [pow_add] at hmul
    calc
      (-1 : ℂ) ^ majoranaInversionCount A E
          = (-1 : ℂ) ^ majoranaInversionCount A E *
              ((-1 : ℂ) ^ majoranaInversionCount E A * (-1 : ℂ) ^ majoranaInversionCount E A) := by
            rw [← pow_add, ← two_mul, pow_mul]
            norm_num
      _ = ((-1 : ℂ) ^ majoranaInversionCount A E * (-1 : ℂ) ^ majoranaInversionCount E A) *
            (-1 : ℂ) ^ majoranaInversionCount E A := by ring
      _ = paritySign (majoranaParity A * majoranaParity E) *
            (-1 : ℂ) ^ majoranaInversionCount E A := by rw [hmul]
  rw [majoranaJoinPhase_def, majoranaJoinPhase_def, hsign, mul_comm E.card A.card]
  ring

/-- Ratio form of the join-phase symmetry for disjoint label sets. -/
theorem majoranaJoinPhase_mul_swap_of_disjoint {m : ℕ} {A E : Finset (Fin (2 * m))}
    (h : Disjoint A E) :
    majoranaJoinPhase A E * (majoranaJoinPhase E A)⁻¹ =
      paritySign (majoranaParity A * majoranaParity E) := by
  have hne : majoranaJoinPhase E A ≠ 0 := by
    intro h0
    have hnorm := norm_majoranaJoinPhase E A
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  rw [majoranaJoinPhase_swap_of_disjoint h, mul_assoc, mul_inv_cancel₀ hne, mul_one]

end MajoranaCombinatorics

/-! ### Section 2: Concrete Jordan–Wigner Majorana, Creation/Annihilation, and Number Operators -/

section JordanWigner

/-- Jordan–Wigner parity sign $(-1)^{\sum_{i < j} \nu_i} \in \{\pm 1\}$ attached to occupation
bitstring $\nu$ and mode $j$. -/
def jwSign {m : ℕ} (ν : FockIndex m) (j : Fin m) : ℂ :=
  (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin m ↦ i < j ∧ ν i = true).card

/-- Definitional formula for `jwSign`. -/
theorem jwSign_def {m : ℕ} (ν : FockIndex m) (j : Fin m) :
    jwSign ν j = (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin m ↦ i < j ∧ ν i = true).card := rfl

private theorem jwSign_mul_self {m : ℕ} (ν : FockIndex m) (j : Fin m) :
    jwSign ν j * jwSign ν j = 1 := by
  rw [jwSign_def, ← pow_add, ← two_mul, pow_mul]; norm_num

private theorem star_jwSign {m : ℕ} (ν : FockIndex m) (j : Fin m) :
    star (jwSign ν j) = jwSign ν j := by
  simp [jwSign_def]

private theorem jwSign_update_of_le {m : ℕ} (ν : FockIndex m) {j l : Fin m} (h : j ≤ l)
    (b : Bool) :
    jwSign (Function.update ν l b) j = jwSign ν j := by
  simp only [jwSign_def]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hij, hval⟩
  · rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hij h))] at hval; exact ⟨hij, hval⟩
  · rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hij h))]; exact ⟨hij, hval⟩

private theorem jwSign_update_flip_of_lt {m : ℕ} (ν : FockIndex m) {j l : Fin m} (h : l < j) :
    jwSign (Function.update ν l (!ν l)) j = -(jwSign ν j) := by
  simp only [jwSign_def]
  set S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i < j ∧ ν i = true
  set T : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ i < j ∧ Function.update ν l (!ν l) i = true
  cases hνl : ν l
  · have hlS : l ∉ S := by simp [S, hνl]
    have hT : T = insert l S := by
      ext i
      simp only [T, S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hil : i = l
      · subst hil; simp [h, hνl]
      · simp [hil]
    rw [hT, Finset.card_insert_of_notMem hlS, pow_succ]; ring
  · have hlT : l ∉ T := by simp [T, hνl]
    have hS : S = insert l T := by
      ext i
      simp only [T, S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hil : i = l
      · subst hil; simp [h, hνl]
      · simp [hil]
    rw [hS, Finset.card_insert_of_notMem hlT, pow_succ]; ring

private theorem update_flip_involutive {m : ℕ} (ν : FockIndex m) (j : Fin m) :
    Function.update (Function.update ν j (!ν j)) j (!(Function.update ν j (!ν j) j)) = ν := by
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij]

private theorem eq_update_flip_iff {m : ℕ} (μ ν : FockIndex m) (j : Fin m) :
    μ = Function.update ν j (!ν j) ↔ ν = Function.update μ j (!μ j) := by
  constructor <;> rintro rfl <;> exact (update_flip_involutive _ j).symm

/-- Concrete Jordan–Wigner Majorana operator $\gamma_a \in \mathrm{End}(\mathcal{F}_m)$ for
$a \in \mathrm{Fin}(2m)$. -/
def majoranaOp (m : ℕ) (a : Fin (2 * m)) : FockOp m :=
  Matrix.of fun μ ν ↦
    let j := majoranaMode a
    if μ = Function.update ν j (!ν j) then
      if a.val % 2 = 0 then jwSign ν j
      else (if ν j then -Complex.I else Complex.I) * jwSign ν j
    else 0

/-- Matrix entry formula for `majoranaOp`. -/
theorem majoranaOp_apply (m : ℕ) (a : Fin (2 * m)) (μ ν : FockIndex m) :
    majoranaOp m a μ ν =
      let j := majoranaMode a
      if μ = Function.update ν j (!ν j) then
        if a.val % 2 = 0 then jwSign ν j
        else (if ν j then -Complex.I else Complex.I) * jwSign ν j
      else 0 := rfl

private def majoranaCoeff {m : ℕ} (a : Fin (2 * m)) (b : Bool) : ℂ :=
  if a.val % 2 = 0 then 1 else if b then -Complex.I else Complex.I

private theorem majoranaOp_apply_eq (m : ℕ) (a : Fin (2 * m)) (μ ν : FockIndex m) :
    majoranaOp m a μ ν =
      if μ = Function.update ν (majoranaMode a) (!ν (majoranaMode a)) then
        majoranaCoeff a (ν (majoranaMode a)) * jwSign ν (majoranaMode a)
      else 0 := by
  rw [majoranaOp_apply, majoranaCoeff]
  dsimp only
  split_ifs <;> simp

private theorem majoranaOp_mul_apply (m : ℕ) (a b : Fin (2 * m)) (μ ν : FockIndex m) :
    (majoranaOp m a * majoranaOp m b) μ ν =
      majoranaOp m a μ (Function.update ν (majoranaMode b) (!ν (majoranaMode b))) *
        majoranaOp m b (Function.update ν (majoranaMode b) (!ν (majoranaMode b))) ν := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single (Function.update ν (majoranaMode b) (!ν (majoranaMode b))) ?_ ?_
  · intro σ _ hσ
    rw [majoranaOp_apply_eq m b σ ν]
    simp [hσ]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Every Jordan–Wigner Majorana operator $\gamma_a$ is Hermitian. -/
theorem majoranaOp_isHermitian (m : ℕ) (a : Fin (2 * m)) :
    (majoranaOp m a).IsHermitian := by
  ext μ ν
  rw [Matrix.conjTranspose_apply, majoranaOp_apply_eq, majoranaOp_apply_eq]
  set j := majoranaMode a
  by_cases hμ : μ = Function.update ν j (!ν j)
  · have hν : ν = Function.update μ j (!μ j) := (eq_update_flip_iff μ ν j).mp hμ
    rw [ite_eq_left_iff.mpr fun h ↦ (h hν).elim, ite_eq_left_iff.mpr fun h ↦ (h hμ).elim]
    have hjw : jwSign μ j = jwSign ν j := by
      rw [hμ]; exact jwSign_update_of_le ν le_rfl (!ν j)
    have hbit : μ j = !ν j := by simp [hμ]
    rw [star_mul', star_jwSign, hjw]
    congr 1
    rw [hbit, majoranaCoeff, majoranaCoeff]
    cases ν j <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> simp
  · have hν : ν ≠ Function.update μ j (!μ j) := mt (eq_update_flip_iff μ ν j).mpr hμ
    rw [ite_eq_right_iff.mpr fun h ↦ (hν h).elim, ite_eq_right_iff.mpr fun h ↦ (hμ h).elim,
      star_zero]

/-- Every Jordan–Wigner Majorana operator squares to the identity: $\gamma_a^2 = I$. -/
theorem majoranaOp_sq (m : ℕ) (a : Fin (2 * m)) :
    majoranaOp m a * majoranaOp m a = 1 := by
  ext μ ν
  rw [majoranaOp_mul_apply, Matrix.one_apply]
  set j := majoranaMode a
  set ρ : FockIndex m := Function.update ν j (!ν j)
  rw [majoranaOp_apply_eq m a μ ρ, majoranaOp_apply_eq m a ρ ν]
  rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, update_flip_involutive ν j]
  by_cases hμν : μ = ν
  · simp only [hμν, ↓reduceIte]
    have hjw : jwSign ρ j = jwSign ν j := jwSign_update_of_le ν le_rfl (!ν j)
    have hρj : ρ j = !ν j := by simp [ρ]
    calc
      majoranaCoeff a (ρ j) * jwSign ρ j * (majoranaCoeff a (ν j) * jwSign ν j)
          = (majoranaCoeff a (!ν j) * majoranaCoeff a (ν j)) * (jwSign ν j * jwSign ν j) := by
            rw [hjw, hρj]; ring
      _ = majoranaCoeff a (!ν j) * majoranaCoeff a (ν j) := by rw [jwSign_mul_self, mul_one]
      _ = 1 := by
        unfold majoranaCoeff
        cases ν j <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
          split_ifs <;> simp
  · simp only [hμν, ↓reduceIte, zero_mul]

/-- Distinct Jordan–Wigner Majorana operators anticommute:
$\gamma_a \gamma_b = -\gamma_b \gamma_a$. -/
theorem majoranaOp_mul_comm_of_ne (m : ℕ) {a b : Fin (2 * m)} (hab : a ≠ b) :
    majoranaOp m a * majoranaOp m b = -(majoranaOp m b * majoranaOp m a) := by
  ext μ ν
  rw [Matrix.neg_apply, majoranaOp_mul_apply, majoranaOp_mul_apply,
    majoranaOp_apply_eq, majoranaOp_apply_eq, majoranaOp_apply_eq, majoranaOp_apply_eq]
  set ja := majoranaMode a
  set jb := majoranaMode b
  set ρb : FockIndex m := Function.update ν jb (!ν jb)
  set ρa : FockIndex m := Function.update ν ja (!ν ja)
  rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  by_cases hmode : ja = jb
  · have hflip : Function.update ρb ja (!ρb ja) = ν := by
      rw [hmode]; exact update_flip_involutive ν jb
    have hflip' : Function.update ρa jb (!ρa jb) = ν := by
      rw [← hmode]; exact update_flip_involutive ν ja
    rw [hflip, hflip']
    by_cases hμν : μ = ν
    · simp only [hμν, ↓reduceIte]
      have hpar : a.val % 2 ≠ b.val % 2 := by
        intro hEq; apply hab; ext
        have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val hmode
        omega
      have hjwL : jwSign ρb ja * jwSign ν jb = 1 := by
        rw [hmode, jwSign_update_of_le ν le_rfl (!ν jb), jwSign_mul_self]
      have hjwR : jwSign ρa jb * jwSign ν ja = 1 := by
        rw [← hmode, jwSign_update_of_le ν le_rfl (!ν ja), jwSign_mul_self]
      have hρbj : ρb ja = !ν jb := by simp [ρb, hmode]
      have hρaj : ρa jb = !ν ja := by simp [ρa, ← hmode]
      have hνeq : ν ja = ν jb := congrArg ν hmode
      calc
        majoranaCoeff a (ρb ja) * jwSign ρb ja * (majoranaCoeff b (ν jb) * jwSign ν jb)
            = (majoranaCoeff a (!ν jb) * majoranaCoeff b (ν jb)) *
                (jwSign ρb ja * jwSign ν jb) := by rw [hρbj]; ring
        _ = majoranaCoeff a (!ν jb) * majoranaCoeff b (ν jb) := by rw [hjwL, mul_one]
        _ = -(majoranaCoeff b (!ν ja) * majoranaCoeff a (ν ja)) := by
              rw [hνeq]; unfold majoranaCoeff
              cases ν jb <;>
                simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
                split_ifs <;> try omega
              all_goals simp
        _ = -((majoranaCoeff b (!ν ja) * majoranaCoeff a (ν ja)) *
                (jwSign ρa jb * jwSign ν ja)) := by rw [hjwR, mul_one]
        _ = -(majoranaCoeff b (ρa jb) * jwSign ρa jb *
                (majoranaCoeff a (ν ja) * jwSign ν ja)) := by rw [hρaj]; ring
    · simp only [hμν, ↓reduceIte, zero_mul, neg_zero]
  · have hρba : ρb ja = ν ja := Function.update_of_ne hmode (!ν jb) ν
    have hρab : ρa jb = ν jb := Function.update_of_ne (Ne.symm hmode) (!ν ja) ν
    have hcomm_upd : Function.update ρb ja (!ρb ja) = Function.update ρa jb (!ρa jb) := by
      rw [hρba, hρab]
      ext i
      by_cases hia : i = ja
      · subst hia; simp [ρa, ρb, Function.update_of_ne hmode]
      · by_cases hib : i = jb
        · subst hib; simp [ρa, ρb, Function.update_of_ne (Ne.symm hmode)]
        · simp [ρa, ρb, Function.update_of_ne hia, Function.update_of_ne hib]
    rw [hcomm_upd]
    by_cases hμ : μ = Function.update ρa jb (!ρa jb)
    · simp only [hμ, ↓reduceIte, hρba, hρab]
      have hjw_neg : jwSign ρb ja * jwSign ν jb = -(jwSign ρa jb * jwSign ν ja) := by
        rcases lt_or_gt_of_ne hmode with hlt | hgt
        · rw [jwSign_update_of_le ν (le_of_lt hlt) (!ν jb),
            jwSign_update_flip_of_lt ν hlt]; ring
        · rw [jwSign_update_flip_of_lt ν hgt,
            jwSign_update_of_le ν (le_of_lt hgt) (!ν ja)]; ring
      calc
        majoranaCoeff a (ν ja) * jwSign ρb ja * (majoranaCoeff b (ν jb) * jwSign ν jb)
            = (majoranaCoeff a (ν ja) * majoranaCoeff b (ν jb)) *
                (jwSign ρb ja * jwSign ν jb) := by ring
        _ = (majoranaCoeff a (ν ja) * majoranaCoeff b (ν jb)) *
              (-(jwSign ρa jb * jwSign ν ja)) := by rw [hjw_neg]
        _ = -(majoranaCoeff b (ν jb) * jwSign ρa jb *
                (majoranaCoeff a (ν ja) * jwSign ν ja)) := by ring
    · simp only [hμ, ↓reduceIte, zero_mul, neg_zero]

/-- Clifford anticommutation relations $\{\gamma_a, \gamma_b\} = 2 \delta_{a,b} I$. -/
theorem majoranaOp_anticomm (m : ℕ) (a b : Fin (2 * m)) :
    majoranaOp m a * majoranaOp m b + majoranaOp m b * majoranaOp m a =
      if a = b then (2 : ℂ) • 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, majoranaOp_sq, two_smul]
  · simp only [hab, ↓reduceIte, majoranaOp_mul_comm_of_ne m hab, neg_add_cancel]

/-- Fermionic annihilation operator $c_j = \tfrac{1}{2}(\gamma_{2j} + i \gamma_{2j+1})$. -/
noncomputable def fermionicAnnihilation (m : ℕ) (j : Fin m) : FockOp m :=
  (1 / 2 : ℂ) • (majoranaOp m (majoranaEvenIdx j) + Complex.I • majoranaOp m (majoranaOddIdx j))

/-- Definitional formula for `fermionicAnnihilation`. -/
theorem fermionicAnnihilation_def (m : ℕ) (j : Fin m) :
    fermionicAnnihilation m j =
      (1 / 2 : ℂ) •
        (majoranaOp m (majoranaEvenIdx j) + Complex.I • majoranaOp m (majoranaOddIdx j)) := rfl

/-- Fermionic creation operator $c_j^\dagger = (c_j)^*$. -/
noncomputable def fermionicCreation (m : ℕ) (j : Fin m) : FockOp m :=
  (fermionicAnnihilation m j)ᴴ

/-- Definitional formula for `fermionicCreation`. -/
theorem fermionicCreation_def (m : ℕ) (j : Fin m) :
    fermionicCreation m j = (fermionicAnnihilation m j)ᴴ := rfl

/-- Mode occupation-number operator $n_j = c_j^\dagger c_j$. -/
noncomputable def fermionicNumberOp (m : ℕ) (j : Fin m) : FockOp m :=
  fermionicCreation m j * fermionicAnnihilation m j

/-- Definitional formula for `fermionicNumberOp`. -/
theorem fermionicNumberOp_def (m : ℕ) (j : Fin m) :
    fermionicNumberOp m j = fermionicCreation m j * fermionicAnnihilation m j := rfl

/-- Total fermion number operator $N = \sum_{j=0}^{m-1} n_j$. -/
noncomputable def totalNumberOp (m : ℕ) : FockOp m :=
  ∑ j : Fin m, fermionicNumberOp m j

/-- Definitional formula for `totalNumberOp`. -/
theorem totalNumberOp_def (m : ℕ) :
    totalNumberOp m = ∑ j : Fin m, fermionicNumberOp m j := rfl

/-- Expression of the fermionic creation operator in terms of Majorana operators. -/
theorem fermionicCreation_eq_majorana (m : ℕ) (j : Fin m) :
    fermionicCreation m j =
      (1 / 2 : ℂ) •
        (majoranaOp m (majoranaEvenIdx j) - Complex.I • majoranaOp m (majoranaOddIdx j)) := by
  rw [fermionicCreation_def, fermionicAnnihilation_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (majoranaOp_isHermitian m (majoranaEvenIdx j)).eq,
    (majoranaOp_isHermitian m (majoranaOddIdx j)).eq]
  simp [sub_eq_add_neg]

/-- Expression of the mode number operator in terms of the Majorana pair product. -/
theorem fermionicNumberOp_eq_majorana (m : ℕ) (j : Fin m) :
    fermionicNumberOp m j =
      (1 / 2 : ℂ) •
        (1 + Complex.I •
          (majoranaOp m (majoranaEvenIdx j) * majoranaOp m (majoranaOddIdx j))) := by
  rw [fermionicNumberOp_def, fermionicCreation_eq_majorana, fermionicAnnihilation_def]
  set g0 := majoranaOp m (majoranaEvenIdx j)
  set g1 := majoranaOp m (majoranaOddIdx j)
  have hg0 : g0 * g0 = 1 := majoranaOp_sq m (majoranaEvenIdx j)
  have hg1 : g1 * g1 = 1 := majoranaOp_sq m (majoranaOddIdx j)
  have hanti : g1 * g0 = -(g0 * g1) :=
    majoranaOp_mul_comm_of_ne m (majoranaEvenIdx_ne_majoranaOddIdx j).symm
  have hexp : (g0 - Complex.I • g1) * (g0 + Complex.I • g1) =
      (g0 * g0 + Complex.I • (g0 * g1)) -
        (Complex.I • (g1 * g0) + (Complex.I * Complex.I) • (g1 * g1)) := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    ext μ ν
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hexp, hg0, hg1, hanti, Complex.I_mul_I]
  ext μ ν
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private theorem majoranaOp_even_anticomm (m : ℕ) (j l : Fin m) :
    majoranaOp m (majoranaEvenIdx j) * majoranaOp m (majoranaEvenIdx l) +
      majoranaOp m (majoranaEvenIdx l) * majoranaOp m (majoranaEvenIdx j) =
      if j = l then (2 : ℂ) • 1 else 0 := by
  have heq : majoranaEvenIdx j = majoranaEvenIdx l ↔ j = l := by
    constructor
    · intro h; ext; have hv := congrArg Fin.val h; simp only [majoranaEvenIdx_val] at hv; omega
    · rintro rfl; rfl
  simpa [heq] using majoranaOp_anticomm m (majoranaEvenIdx j) (majoranaEvenIdx l)

private theorem majoranaOp_odd_anticomm (m : ℕ) (j l : Fin m) :
    majoranaOp m (majoranaOddIdx j) * majoranaOp m (majoranaOddIdx l) +
      majoranaOp m (majoranaOddIdx l) * majoranaOp m (majoranaOddIdx j) =
      if j = l then (2 : ℂ) • 1 else 0 := by
  have heq : majoranaOddIdx j = majoranaOddIdx l ↔ j = l := by
    constructor
    · intro h; ext; have hv := congrArg Fin.val h; simp only [majoranaOddIdx_val] at hv; omega
    · rintro rfl; rfl
  simpa [heq] using majoranaOp_anticomm m (majoranaOddIdx j) (majoranaOddIdx l)

private theorem majoranaOp_even_odd_anticomm (m : ℕ) (j l : Fin m) :
    majoranaOp m (majoranaEvenIdx j) * majoranaOp m (majoranaOddIdx l) +
      majoranaOp m (majoranaOddIdx l) * majoranaOp m (majoranaEvenIdx j) = 0 := by
  have hne : majoranaEvenIdx j ≠ majoranaOddIdx l := by
    intro h; have hv := congrArg Fin.val h
    simp only [majoranaEvenIdx_val, majoranaOddIdx_val] at hv; omega
  simpa [hne] using majoranaOp_anticomm m (majoranaEvenIdx j) (majoranaOddIdx l)

/-- Canonical anticommutation relations $\{c_j, c_l\} = 0$ for fermionic annihilation
operators. -/
theorem fermionicAnnihilation_anticomm (m : ℕ) (j l : Fin m) :
    fermionicAnnihilation m j * fermionicAnnihilation m l +
      fermionicAnnihilation m l * fermionicAnnihilation m j = 0 := by
  rw [fermionicAnnihilation_def, fermionicAnnihilation_def]
  set g0 := majoranaOp m (majoranaEvenIdx j)
  set g1 := majoranaOp m (majoranaOddIdx j)
  set h0 := majoranaOp m (majoranaEvenIdx l)
  set h1 := majoranaOp m (majoranaOddIdx l)
  have hrearr :
      (g0 + Complex.I • g1) * (h0 + Complex.I • h1) +
        (h0 + Complex.I • h1) * (g0 + Complex.I • g1) =
        (g0 * h0 + h0 * g0) + Complex.I • (g0 * h1 + h1 * g0) +
          Complex.I • (h0 * g1 + g1 * h0) + (Complex.I * Complex.I) • (g1 * h1 + h1 * g1) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    ext μ ν
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← smul_add, hrearr, majoranaOp_even_anticomm, majoranaOp_even_odd_anticomm,
    majoranaOp_even_odd_anticomm, majoranaOp_odd_anticomm, Complex.I_mul_I]
  split_ifs <;> simp

/-- Canonical anticommutation relations $\{c_j^\dagger, c_l^\dagger\} = 0$ for fermionic
creation operators. -/
theorem fermionicCreation_anticomm (m : ℕ) (j l : Fin m) :
    fermionicCreation m j * fermionicCreation m l +
      fermionicCreation m l * fermionicCreation m j = 0 := by
  have h := congrArg Matrix.conjTranspose (fermionicAnnihilation_anticomm m l j)
  simpa [fermionicCreation_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul] using h

/-- Canonical anticommutation relations $\{c_j^\dagger, c_l\} = \delta_{j,l} I$ between
fermionic creation and annihilation operators. -/
theorem fermionicCreation_annihilation_anticomm (m : ℕ) (j l : Fin m) :
    fermionicCreation m j * fermionicAnnihilation m l +
      fermionicAnnihilation m l * fermionicCreation m j =
      if j = l then 1 else 0 := by
  rw [fermionicCreation_eq_majorana, fermionicAnnihilation_def]
  set g0 := majoranaOp m (majoranaEvenIdx j)
  set g1 := majoranaOp m (majoranaOddIdx j)
  set h0 := majoranaOp m (majoranaEvenIdx l)
  set h1 := majoranaOp m (majoranaOddIdx l)
  have hrearr :
      (g0 - Complex.I • g1) * (h0 + Complex.I • h1) +
        (h0 + Complex.I • h1) * (g0 - Complex.I • g1) =
        (g0 * h0 + h0 * g0) + Complex.I • (g0 * h1 + h1 * g0) -
          Complex.I • (h0 * g1 + g1 * h0) - (Complex.I * Complex.I) • (g1 * h1 + h1 * g1) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    ext μ ν
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← smul_add, hrearr, majoranaOp_even_anticomm, majoranaOp_even_odd_anticomm,
    majoranaOp_even_odd_anticomm, majoranaOp_odd_anticomm, Complex.I_mul_I]
  split_ifs
  · ext μ ν
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  · simp

/-- Every mode occupation-number operator $n_j$ is Hermitian. -/
theorem fermionicNumberOp_isHermitian (m : ℕ) (j : Fin m) :
    (fermionicNumberOp m j).IsHermitian := by
  rw [Matrix.IsHermitian, fermionicNumberOp_def, fermionicCreation_def,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Matrix entry formula for the mode occupation-number operator in the occupation-number basis:
$(n_j)_{\mu, \nu} = \delta_{\mu, \nu} \mathbf{1}_{\nu_j = \mathrm{true}}$. -/
theorem fermionicNumberOp_apply (m : ℕ) (j : Fin m) (μ ν : FockIndex m) :
    fermionicNumberOp m j μ ν =
      if μ = ν then (if ν j then 1 else 0) else 0 := by
  rw [fermionicNumberOp_eq_majorana]
  set ρ : FockIndex m := Function.update ν j (!ν j)
  have hprod :
      (majoranaOp m (majoranaEvenIdx j) * majoranaOp m (majoranaOddIdx j)) μ ν =
        if μ = ν then (if ν j then -Complex.I else Complex.I) else 0 := by
    rw [majoranaOp_mul_apply, majoranaMode_majoranaOddIdx, majoranaOp_apply_eq,
      majoranaOp_apply_eq, majoranaMode_majoranaEvenIdx, majoranaMode_majoranaOddIdx]
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, update_flip_involutive ν j]
    by_cases hμν : μ = ν
    · simp only [hμν, ↓reduceIte]
      have hjw : jwSign ρ j = jwSign ν j := jwSign_update_of_le ν le_rfl (!ν j)
      have hce : majoranaCoeff (majoranaEvenIdx j) (ρ j) = 1 := by simp [majoranaCoeff]
      have hco : majoranaCoeff (majoranaOddIdx j) (ν j) =
          if ν j then -Complex.I else Complex.I := by simp [majoranaCoeff]
      rw [hjw, hce, hco, one_mul]
      calc
        jwSign ν j * ((if ν j then -Complex.I else Complex.I) * jwSign ν j)
            = (if ν j then -Complex.I else Complex.I) * (jwSign ν j * jwSign ν j) := by ring
        _ = if ν j then -Complex.I else Complex.I := by rw [jwSign_mul_self, mul_one]
    · simp only [hμν, ↓reduceIte, zero_mul]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hprod, smul_eq_mul]
  by_cases hμν : μ = ν
  · simp only [hμν, ↓reduceIte]
    cases ν j
    · simp
    · simp; ring
  · simp [hμν]

/-- Every mode occupation-number operator $n_j$ is an orthogonal projection ($n_j^2 = n_j$). -/
theorem fermionicNumberOp_sq (m : ℕ) (j : Fin m) :
    fermionicNumberOp m j * fermionicNumberOp m j = fermionicNumberOp m j := by
  ext μ ν
  rw [Matrix.mul_apply, fermionicNumberOp_apply, Finset.sum_eq_single ν]
  · by_cases hμν : μ = ν
    · subst hμν; rw [fermionicNumberOp_apply]; cases μ j <;> simp
    · simp [fermionicNumberOp_apply, hμν]
  · intro σ _ hσ; simp [fermionicNumberOp_apply, hσ]
  · intro hmem; exact (hmem (Finset.mem_univ ν)).elim

/-- Concrete non-degeneracy witness for $m = 2$ fermionic modes: $\gamma_0 \gamma_1 \ne 0$,
$\gamma_0 \gamma_1 = -\gamma_1 \gamma_0$, and the occupation-number operator $n_0$ has
eigenvalues $0$ and $1$ attained on explicit nonzero Fock basis states. -/
theorem majoranaOp_two_modes_witness :
    majoranaOp 2 0 * majoranaOp 2 1 ≠ 0 ∧
    majoranaOp 2 0 * majoranaOp 2 1 = -(majoranaOp 2 1 * majoranaOp 2 0) ∧
    (∃ v₀ : FockIndex 2 → ℂ, v₀ ≠ 0 ∧
      fermionicNumberOp 2 0 *ᵥ v₀ = (0 : ℂ) • v₀) ∧
    (∃ v₁ : FockIndex 2 → ℂ, v₁ ≠ 0 ∧
      fermionicNumberOp 2 0 *ᵥ v₁ = (1 : ℂ) • v₁) := by
  refine ⟨?_, majoranaOp_mul_comm_of_ne 2 (by decide), ?_, ?_⟩
  · intro h0
    have h1 : (1 : FockOp 2) = 0 := by
      calc
        (1 : FockOp 2) = majoranaOp 2 0 * majoranaOp 2 0 := (majoranaOp_sq 2 0).symm
        _ = majoranaOp 2 0 * (majoranaOp 2 1 * majoranaOp 2 1) * majoranaOp 2 0 := by
          rw [majoranaOp_sq 2 1, Matrix.mul_one]
        _ = (majoranaOp 2 0 * majoranaOp 2 1) * (majoranaOp 2 1 * majoranaOp 2 0) := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    have hdiag := congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false)
    simp at hdiag
  · refine ⟨Pi.single (fun _ : Fin 2 ↦ false) (1 : ℂ), ?_, ?_⟩
    · intro h0; have hv := congrFun h0 (fun _ ↦ false); simp at hv
    · ext μ
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, zero_mul]
      rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ false)]
      · simp [fermionicNumberOp_apply]
      · intro ν _ hν; simp [Pi.single_eq_of_ne hν]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · refine ⟨Pi.single (fun _ : Fin 2 ↦ true) (1 : ℂ), ?_, ?_⟩
    · intro h0; have hv := congrFun h0 (fun _ ↦ true); simp at hv
    · ext μ
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ true)]
      · by_cases hμ : μ = fun _ : Fin 2 ↦ true
        · subst hμ; simp [fermionicNumberOp_apply]
        · simp [fermionicNumberOp_apply, hμ]
      · intro ν _ hν; simp [Pi.single_eq_of_ne hν]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end JordanWigner

end QuantumInformation
