module

public import PaperLib.InformationTheory.Coding.DyadicCode.TannerGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases

/-!
# Absorbing Sets and Connected Component Decomposition in Tanner Graphs

This module develops combinatorial absorbing sets in bipartite Tanner graphs `tannerGraph H` for
binary parity-check matrices $H \in \mathbb{F}_2^{C \times V}$:

1. **Neighborhoods, induced check degrees, and absorbing-set predicates**: defines
   `InformationTheory.tannerVarNeighbors`, `InformationTheory.tannerCheckNeighbors`,
   `InformationTheory.tannerCheckNeighborhood`, `InformationTheory.tannerInducedDegree`,
   `InformationTheory.tannerEvenChecks`, `InformationTheory.tannerOddChecks`,
   `InformationTheory.tannerSupportVerts`, `InformationTheory.tannerEvenSupportVerts`,
   `InformationTheory.IsAbsorbingSet`, `InformationTheory.IsConnectedAbsorbingSet`,
   `InformationTheory.IsElementaryAbsorbingSet`, and `InformationTheory.IsFullyAbsorbingSet`.
2. **Syndrome support and bit-flip local minimality**: proves
   `InformationTheory.support_mulVec_indicator_eq_tannerOddChecks`,
   `InformationTheory.hammingNorm_mulVec_indicator_eq_card_tannerOddChecks`,
   `InformationTheory.card_tannerOddChecks_erase`,
   `InformationTheory.isAbsorbingSet_iff_card_tannerOddChecks_erase`,
   `InformationTheory.isFullyAbsorbingSet_iff_hammingNorm_syndrome`, and
   `InformationTheory.isAbsorbingSet_zero_iff_mem_checkedBy`.
3. **Degree lower bounds, cycle containment, and elementary edge count**: proves
   `InformationTheory.tannerVarNeighbors_inter_evenChecks_card_ge`,
   `InformationTheory.exists_isCycle_in_evenSupportVerts_of_absorbingSet`, and
   `InformationTheory.two_mul_card_evenChecks_add_eq_sum`.
4. **Connected component decomposition and benchmark witness**: proves
   `InformationTheory.isConnectedAbsorbingSet_tannerComponentVars`,
   `InformationTheory.exists_connectedAbsorbingSet_of_isAbsorbingSet`, and certifies the $K_{2,2}$
   $(2, 0)$-absorbing set witness (`InformationTheory.k22ParityCheck`,
   `InformationTheory.isConnectedAbsorbingSet_k22`).

## Main declarations

* `InformationTheory.tannerVarNeighbors`, `InformationTheory.tannerCheckNeighbors`,
  `InformationTheory.tannerCheckNeighborhood`, `InformationTheory.tannerInducedDegree`,
  `InformationTheory.tannerEvenChecks`, `InformationTheory.tannerOddChecks`,
  `InformationTheory.tannerSupportVerts`, `InformationTheory.tannerEvenSupportVerts`.
* `InformationTheory.IsAbsorbingSet`, `InformationTheory.IsConnectedAbsorbingSet`,
  `InformationTheory.IsElementaryAbsorbingSet`, `InformationTheory.IsFullyAbsorbingSet`,
  `InformationTheory.isElementaryAbsorbingSet_iff_eq_two_one`.
* `InformationTheory.support_mulVec_indicator_eq_tannerOddChecks`,
  `InformationTheory.hammingNorm_mulVec_indicator_eq_card_tannerOddChecks`,
  `InformationTheory.card_tannerOddChecks_erase_add`,
  `InformationTheory.card_tannerOddChecks_erase`,
  `InformationTheory.isAbsorbingSet_iff_card_tannerOddChecks_erase`,
  `InformationTheory.isFullyAbsorbingSet_iff_hammingNorm_syndrome`,
  `InformationTheory.isAbsorbingSet_zero_iff_mem_checkedBy`.
* `InformationTheory.tannerVarNeighbors_inter_evenChecks_card_ge`,
  `InformationTheory.exists_isCycle_in_evenSupportVerts_of_absorbingSet`,
  `InformationTheory.two_mul_card_evenChecks_add_eq_sum`.
* `InformationTheory.tannerComponentVars`, `InformationTheory.sum_card_tannerComponentVars`,
  `InformationTheory.sum_card_tannerOddChecks_tannerComponentVars`,
  `InformationTheory.isConnectedAbsorbingSet_tannerComponentVars`,
  `InformationTheory.exists_connectedAbsorbingSet_of_isAbsorbingSet`,
  `InformationTheory.k22ParityCheck`, `InformationTheory.isConnectedAbsorbingSet_k22`,
  `InformationTheory.isElementaryAbsorbingSet_k22`.

## Formalization notes

None.
-/

@[expose] public section

namespace InformationTheory

open Matrix

section AbsorbingSets

variable {C V : Type*}

/-- Check neighborhood $N_{G_H}(v)$ of a variable node `v` in `tannerGraph H`. -/
def tannerVarNeighbors [Fintype C] (H : Matrix C V (ZMod 2)) (v : V) : Finset C :=
  Finset.univ.filter fun c ↦ H c v = 1

/-- Definitional expansion of `InformationTheory.tannerVarNeighbors`. -/
lemma tannerVarNeighbors_def [Fintype C] (H : Matrix C V (ZMod 2)) (v : V) :
    tannerVarNeighbors H v = Finset.univ.filter fun c ↦ H c v = 1 := rfl

/-- Membership characterization for `InformationTheory.tannerVarNeighbors`. -/
@[simp, grind =]
lemma mem_tannerVarNeighbors_iff [Fintype C] (H : Matrix C V (ZMod 2)) (v : V) (c : C) :
    c ∈ tannerVarNeighbors H v ↔ H c v = 1 := by
  simp [tannerVarNeighbors_def]

/-- Variable neighborhood $N_{G_H}(c)$ of a check node `c` in `tannerGraph H`. -/
def tannerCheckNeighbors [Fintype V] (H : Matrix C V (ZMod 2)) (c : C) : Finset V :=
  Finset.univ.filter fun v ↦ H c v = 1

/-- Definitional expansion of `InformationTheory.tannerCheckNeighbors`. -/
lemma tannerCheckNeighbors_def [Fintype V] (H : Matrix C V (ZMod 2)) (c : C) :
    tannerCheckNeighbors H c = Finset.univ.filter fun v ↦ H c v = 1 := rfl

/-- Membership characterization for `InformationTheory.tannerCheckNeighbors`. -/
@[simp, grind =]
lemma mem_tannerCheckNeighbors_iff [Fintype V] (H : Matrix C V (ZMod 2)) (c : C) (v : V) :
    v ∈ tannerCheckNeighbors H c ↔ H c v = 1 := by
  simp [tannerCheckNeighbors_def]

/-- Check neighborhood $N_{G_H}(D) = \bigcup_{v \in D} N_{G_H}(v)$ of a variable subset `D`. -/
def tannerCheckNeighborhood [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) : Finset C :=
  D.biUnion (tannerVarNeighbors H)

/-- Definitional expansion of `InformationTheory.tannerCheckNeighborhood`. -/
lemma tannerCheckNeighborhood_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    tannerCheckNeighborhood H D = D.biUnion (tannerVarNeighbors H) := rfl

/-- Membership characterization for `InformationTheory.tannerCheckNeighborhood`. -/
@[simp, grind =]
lemma mem_tannerCheckNeighborhood_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    c ∈ tannerCheckNeighborhood H D ↔ ∃ v ∈ D, H c v = 1 := by
  simp [tannerCheckNeighborhood_def]

/-- Variable-node check neighbors lie inside the check neighborhood of any containing set `D`. -/
lemma tannerVarNeighbors_subset_tannerCheckNeighborhood [Fintype C] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {D : Finset V} {v : V} (hv : v ∈ D) :
    tannerVarNeighbors H v ⊆ tannerCheckNeighborhood H D :=
  Finset.subset_biUnion_of_mem (tannerVarNeighbors H) hv

/-- Induced degree $\deg_D(c) = |N_{G_H}(c) \cap D|$ of check node `c` in variable subset `D`. -/
def tannerInducedDegree (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) : ℕ :=
  (D.filter fun v ↦ H c v = 1).card

/-- Definitional expansion of `InformationTheory.tannerInducedDegree`. -/
lemma tannerInducedDegree_def (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    tannerInducedDegree H D c = (D.filter fun v ↦ H c v = 1).card := rfl

/-- Induced check degree expressed as `(tannerCheckNeighbors H c ∩ D).card`. -/
lemma tannerInducedDegree_eq_card_inter [Fintype V] [DecidableEq V]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    tannerInducedDegree H D c = (tannerCheckNeighbors H c ∩ D).card := by
  rw [tannerInducedDegree_def]
  congr 1
  ext v
  simp [and_comm]

/-- Even-degree (satisfied) check subset $\mathcal{E}(D) \subseteq N_{G_H}(D)$. -/
def tannerEvenChecks [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) : Finset C :=
  (tannerCheckNeighborhood H D).filter fun c ↦ Even (tannerInducedDegree H D c)

/-- Definitional expansion of `InformationTheory.tannerEvenChecks`. -/
lemma tannerEvenChecks_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    tannerEvenChecks H D =
      (tannerCheckNeighborhood H D).filter fun c ↦ Even (tannerInducedDegree H D c) := rfl

/-- Membership characterization for `InformationTheory.tannerEvenChecks`. -/
@[simp, grind =]
lemma mem_tannerEvenChecks_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    c ∈ tannerEvenChecks H D ↔
      c ∈ tannerCheckNeighborhood H D ∧ Even (tannerInducedDegree H D c) := by
  simp [tannerEvenChecks_def]

/-- Odd-degree (unsatisfied) check subset $\mathcal{O}(D) \subseteq N_{G_H}(D)$. -/
def tannerOddChecks [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) : Finset C :=
  (tannerCheckNeighborhood H D).filter fun c ↦ Odd (tannerInducedDegree H D c)

/-- Definitional expansion of `InformationTheory.tannerOddChecks`. -/
lemma tannerOddChecks_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    tannerOddChecks H D =
      (tannerCheckNeighborhood H D).filter fun c ↦ Odd (tannerInducedDegree H D c) := rfl

/-- Membership characterization for `InformationTheory.tannerOddChecks`. -/
@[simp, grind =]
lemma mem_tannerOddChecks_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    c ∈ tannerOddChecks H D ↔ Odd (tannerInducedDegree H D c) := by
  simp only [tannerOddChecks_def, Finset.mem_filter, and_iff_right_iff_imp]
  intro hodd
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Odd.pos hodd)
  rw [Finset.mem_filter] at hv
  exact (mem_tannerCheckNeighborhood_iff H D c).mpr ⟨v, hv.1, hv.2⟩

/-- Even checks in `N_{G_H}(D)` are checks with positive even induced degree in `D`. -/
lemma mem_tannerEvenChecks_iff_pos_and_even [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    c ∈ tannerEvenChecks H D ↔
      0 < tannerInducedDegree H D c ∧ Even (tannerInducedDegree H D c) := by
  rw [mem_tannerEvenChecks_iff, mem_tannerCheckNeighborhood_iff, tannerInducedDegree_def,
    Finset.card_pos]
  simp [Finset.Nonempty]

/-- Even checks in `N_{G_H}(D)` have induced degree at least `2`. -/
lemma mem_tannerEvenChecks_iff_two_le_and_even [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    c ∈ tannerEvenChecks H D ↔
      2 ≤ tannerInducedDegree H D c ∧ Even (tannerInducedDegree H D c) := by
  rw [mem_tannerEvenChecks_iff_pos_and_even]
  refine ⟨fun ⟨hpos, k, hk⟩ ↦ ⟨by omega, k, hk⟩, fun ⟨hle, hev⟩ ↦ ⟨by omega, hev⟩⟩

/-- `tannerEvenChecks H D` and `tannerOddChecks H D` are disjoint. -/
lemma disjoint_tannerEvenChecks_tannerOddChecks [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    Disjoint (tannerEvenChecks H D) (tannerOddChecks H D) := by
  rw [Finset.disjoint_left]
  intro c hev hodd
  rw [mem_tannerEvenChecks_iff] at hev
  rw [mem_tannerOddChecks_iff] at hodd
  exact (Nat.not_odd_iff_even.mpr hev.2) hodd

/-- `tannerEvenChecks H D` and `tannerOddChecks H D` partition `tannerCheckNeighborhood H D`. -/
lemma tannerEvenChecks_union_tannerOddChecks [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    tannerEvenChecks H D ∪ tannerOddChecks H D = tannerCheckNeighborhood H D := by
  ext c
  simp only [Finset.mem_union, mem_tannerEvenChecks_iff, mem_tannerOddChecks_iff]
  refine ⟨fun h ↦ h.elim And.left fun hodd ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Odd.pos hodd)
    rw [Finset.mem_filter] at hv
    exact (mem_tannerCheckNeighborhood_iff H D c).mpr ⟨v, hv.1, hv.2⟩
  · rcases Nat.even_or_odd (tannerInducedDegree H D c) with hev | hodd
    · exact Or.inl ⟨hc, hev⟩
    · exact Or.inr hodd

private lemma card_varNeighbors_inter_even_add_odd [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) {v : V} (hv : v ∈ D) :
    (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card +
      (tannerVarNeighbors H v ∩ tannerOddChecks H D).card =
      (tannerVarNeighbors H v).card := by
  have hdisj : Disjoint (tannerVarNeighbors H v ∩ tannerEvenChecks H D)
      (tannerVarNeighbors H v ∩ tannerOddChecks H D) :=
    (disjoint_tannerEvenChecks_tannerOddChecks H D).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hunion : (tannerVarNeighbors H v ∩ tannerEvenChecks H D) ∪
      (tannerVarNeighbors H v ∩ tannerOddChecks H D) = tannerVarNeighbors H v := by
    rw [← Finset.inter_union_distrib_left, tannerEvenChecks_union_tannerOddChecks,
      Finset.inter_eq_left.mpr (tannerVarNeighbors_subset_tannerCheckNeighborhood hv)]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Vertex subset $D \cup N_{G_H}(D)$ in `V ⊕ C` associated with a variable subset `D : Finset V`.
-/
def tannerSupportVerts [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) : Set (V ⊕ C) :=
  {x | match x with
    | Sum.inl v => v ∈ D
    | Sum.inr c => c ∈ tannerCheckNeighborhood H D}

/-- Definitional expansion of `InformationTheory.tannerSupportVerts`. -/
lemma tannerSupportVerts_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    tannerSupportVerts H D = {x | match x with
      | Sum.inl v => v ∈ D
      | Sum.inr c => c ∈ tannerCheckNeighborhood H D} := rfl

/-- Variable-node membership in `tannerSupportVerts H D`. -/
@[simp, grind =]
lemma mem_tannerSupportVerts_inl [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (v : V) :
    Sum.inl v ∈ tannerSupportVerts H D ↔ v ∈ D := Iff.rfl

/-- Check-node membership in `tannerSupportVerts H D`. -/
@[simp, grind =]
lemma mem_tannerSupportVerts_inr [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    Sum.inr c ∈ tannerSupportVerts H D ↔ c ∈ tannerCheckNeighborhood H D := Iff.rfl

/-- Vertex subset $D \cup \mathcal{E}(D)$ in `V ⊕ C` consisting of `D` and its even-degree checks.
-/
def tannerEvenSupportVerts [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) : Set (V ⊕ C) :=
  {x | match x with
    | Sum.inl v => v ∈ D
    | Sum.inr c => c ∈ tannerEvenChecks H D}

/-- Definitional expansion of `InformationTheory.tannerEvenSupportVerts`. -/
lemma tannerEvenSupportVerts_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    tannerEvenSupportVerts H D = {x | match x with
      | Sum.inl v => v ∈ D
      | Sum.inr c => c ∈ tannerEvenChecks H D} := rfl

/-- Variable-node membership in `tannerEvenSupportVerts H D`. -/
@[simp, grind =]
lemma mem_tannerEvenSupportVerts_inl [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (v : V) :
    Sum.inl v ∈ tannerEvenSupportVerts H D ↔ v ∈ D := Iff.rfl

/-- Check-node membership in `tannerEvenSupportVerts H D`. -/
@[simp, grind =]
lemma mem_tannerEvenSupportVerts_inr [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    Sum.inr c ∈ tannerEvenSupportVerts H D ↔ c ∈ tannerEvenChecks H D := Iff.rfl

/-- A subset `D : Finset V` is an `(a, b)`-absorbing set of `H` if `D.card = a`,
`(tannerOddChecks H D).card = b`, and every variable node `v ∈ D` has strictly more neighbors in
`tannerEvenChecks H D` than in `tannerOddChecks H D`. -/
def IsAbsorbingSet [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) : Prop :=
  D.card = a ∧ (tannerOddChecks H D).card = b ∧
    ∀ v ∈ D, (tannerVarNeighbors H v ∩ tannerOddChecks H D).card <
      (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card

/-- Definitional expansion of `InformationTheory.IsAbsorbingSet`. -/
lemma isAbsorbingSet_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsAbsorbingSet H D a b ↔
      D.card = a ∧ (tannerOddChecks H D).card = b ∧
        ∀ v ∈ D, (tannerVarNeighbors H v ∩ tannerOddChecks H D).card <
          (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card := Iff.rfl

/-- Characterization of `InformationTheory.IsAbsorbingSet`. -/
@[simp, grind =]
lemma isAbsorbingSet_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsAbsorbingSet H D a b ↔
      D.card = a ∧ (tannerOddChecks H D).card = b ∧
        ∀ v ∈ D, (tannerVarNeighbors H v ∩ tannerOddChecks H D).card <
          (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card := Iff.rfl

/-- An `(a, b)`-absorbing set `D` is *connected* if `1 ≤ a` and the induced subgraph on
`tannerSupportVerts H D` is connected. -/
def IsConnectedAbsorbingSet [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) : Prop :=
  IsAbsorbingSet H D a b ∧ 1 ≤ a ∧
    ((tannerGraph H).induce (tannerSupportVerts H D)).Connected

/-- Definitional expansion of `InformationTheory.IsConnectedAbsorbingSet`. -/
lemma isConnectedAbsorbingSet_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsConnectedAbsorbingSet H D a b ↔
      IsAbsorbingSet H D a b ∧ 1 ≤ a ∧
        ((tannerGraph H).induce (tannerSupportVerts H D)).Connected := Iff.rfl

/-- Characterization of `InformationTheory.IsConnectedAbsorbingSet`. -/
@[simp, grind =]
lemma isConnectedAbsorbingSet_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsConnectedAbsorbingSet H D a b ↔
      IsAbsorbingSet H D a b ∧ 1 ≤ a ∧
        ((tannerGraph H).induce (tannerSupportVerts H D)).Connected := Iff.rfl

/-- An `(a, b)`-absorbing set `D` is *elementary* if every check `c ∈ tannerCheckNeighborhood H D`
has induced degree `tannerInducedDegree H D c ≤ 2`. -/
def IsElementaryAbsorbingSet [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) : Prop :=
  IsAbsorbingSet H D a b ∧ ∀ c ∈ tannerCheckNeighborhood H D, tannerInducedDegree H D c ≤ 2

/-- Definitional expansion of `InformationTheory.IsElementaryAbsorbingSet`. -/
lemma isElementaryAbsorbingSet_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsElementaryAbsorbingSet H D a b ↔
      IsAbsorbingSet H D a b ∧
        ∀ c ∈ tannerCheckNeighborhood H D, tannerInducedDegree H D c ≤ 2 := Iff.rfl

/-- Characterization of `InformationTheory.IsElementaryAbsorbingSet`. -/
@[simp, grind =]
lemma isElementaryAbsorbingSet_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsElementaryAbsorbingSet H D a b ↔
      IsAbsorbingSet H D a b ∧
        ∀ c ∈ tannerCheckNeighborhood H D, tannerInducedDegree H D c ≤ 2 := Iff.rfl

/-- An absorbing set `D` is elementary if and only if every check in `tannerEvenChecks H D` has
induced degree `2` and every check in `tannerOddChecks H D` has induced degree `1`. -/
theorem isElementaryAbsorbingSet_iff_eq_two_one [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsElementaryAbsorbingSet H D a b ↔
      IsAbsorbingSet H D a b ∧
        (∀ c ∈ tannerEvenChecks H D, tannerInducedDegree H D c = 2) ∧
        (∀ c ∈ tannerOddChecks H D, tannerInducedDegree H D c = 1) := by
  rw [isElementaryAbsorbingSet_def]
  refine and_congr_right fun _ ↦ ⟨fun hle ↦ ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩, ?_⟩
  · have h2 := hle c ((mem_tannerEvenChecks_iff H D c).mp hc).1
    obtain ⟨hle2, k, hk⟩ := (mem_tannerEvenChecks_iff_two_le_and_even H D c).mp hc
    omega
  · have hc_nbr : c ∈ tannerCheckNeighborhood H D := by
      rw [← tannerEvenChecks_union_tannerOddChecks]
      exact Finset.mem_union_right _ hc
    have h2 := hle c hc_nbr
    obtain ⟨k, hk⟩ := (mem_tannerOddChecks_iff H D c).mp hc
    omega
  · rintro ⟨hev, hodd⟩ c hc
    rw [← tannerEvenChecks_union_tannerOddChecks, Finset.mem_union] at hc
    rcases hc with hc | hc
    · rw [hev c hc]
    · rw [hodd c hc]; decide

/-- An `(a, b)`-absorbing set `D` is *fully absorbing* if every external variable node `v ∉ D`
has strictly more neighbors outside `tannerOddChecks H D` than inside `tannerOddChecks H D`. -/
def IsFullyAbsorbingSet [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) : Prop :=
  IsAbsorbingSet H D a b ∧
    ∀ v : V, v ∉ D →
      (tannerVarNeighbors H v ∩ tannerOddChecks H D).card <
        (tannerVarNeighbors H v \ tannerOddChecks H D).card

/-- Definitional expansion of `InformationTheory.IsFullyAbsorbingSet`. -/
lemma isFullyAbsorbingSet_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsFullyAbsorbingSet H D a b ↔
      IsAbsorbingSet H D a b ∧
        ∀ v : V, v ∉ D →
          (tannerVarNeighbors H v ∩ tannerOddChecks H D).card <
            (tannerVarNeighbors H v \ tannerOddChecks H D).card := Iff.rfl

/-- Characterization of `InformationTheory.IsFullyAbsorbingSet`. -/
@[simp, grind =]
lemma isFullyAbsorbingSet_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsFullyAbsorbingSet H D a b ↔
      IsAbsorbingSet H D a b ∧
        ∀ v : V, v ∉ D →
          (tannerVarNeighbors H v ∩ tannerOddChecks H D).card <
            (tannerVarNeighbors H v \ tannerOddChecks H D).card := Iff.rfl

/-! #### Syndrome Support and Bit-Flip Local Minimality -/

private lemma mulVec_indicator_apply [Fintype V]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (c : C) :
    (H *ᵥ Set.indicator (D : Set V) fun _ ↦ (1 : ZMod 2)) c =
      (tannerInducedDegree H D c : ZMod 2) := by
  classical
  have hfilt : (Finset.univ.filter fun v ↦ v ∈ D ∧ H c v = 1) = D.filter fun v ↦ H c v = 1 := by
    ext v; simp
  rw [Matrix.mulVec, dotProduct, tannerInducedDegree_def, ← hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ D
  · simp only [Set.indicator_of_mem (Finset.mem_coe.mpr hv), mul_one, hv, true_and]
    generalize H c v = x
    fin_cases x <;> rfl
  · simp [hv]

/-- The support of the syndrome $H \mathbf{1}_D$ equals the odd-degree check subset
`tannerOddChecks H D`. -/
theorem support_mulVec_indicator_eq_tannerOddChecks [Fintype V] [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    Function.support (H *ᵥ Set.indicator (D : Set V) fun _ ↦ (1 : ZMod 2)) =
      (tannerOddChecks H D : Set C) := by
  ext c
  rw [Function.mem_support, mulVec_indicator_apply, ne_eq, ZMod.natCast_eq_zero_iff_even,
    Nat.not_even_iff_odd, Finset.mem_coe, mem_tannerOddChecks_iff]

/-- The Hamming weight of the syndrome $H \mathbf{1}_D$ equals `(tannerOddChecks H D).card`. -/
theorem hammingNorm_mulVec_indicator_eq_card_tannerOddChecks [Fintype V] [Fintype C]
    [DecidableEq C] (H : Matrix C V (ZMod 2)) (D : Finset V) :
    hammingNorm (H *ᵥ Set.indicator (D : Set V) fun _ ↦ (1 : ZMod 2)) =
      (tannerOddChecks H D).card := by
  have hsupp := support_mulVec_indicator_eq_tannerOddChecks H D
  rw [hammingNorm]
  congr 1
  ext c
  simpa using Set.ext_iff.mp hsupp c

private lemma tannerInducedDegree_erase [DecidableEq V] (H : Matrix C V (ZMod 2))
    (D : Finset V) {v : V} (hv : v ∈ D) (c : C) :
    tannerInducedDegree H (D.erase v) c =
      if H c v = 1 then tannerInducedDegree H D c - 1 else tannerInducedDegree H D c := by
  simp only [tannerInducedDegree_def]
  split_ifs with hcv
  · have hfilt : (D.erase v).filter (fun u ↦ H c u = 1) =
        (D.filter fun u ↦ H c u = 1).erase v := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, hcv⟩)]
  · have hfilt : (D.erase v).filter (fun u ↦ H c u = 1) = D.filter fun u ↦ H c u = 1 := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase, and_congr_left_iff,
        and_iff_right_iff_imp]; rintro hne _hu rfl; exact hcv hne
    rw [hfilt]

private lemma tannerOddChecks_erase [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) {v : V} (hv : v ∈ D) :
    tannerOddChecks H (D.erase v) =
      (tannerOddChecks H D \ tannerVarNeighbors H v) ∪
        (tannerVarNeighbors H v ∩ tannerEvenChecks H D) := by
  ext c
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, mem_tannerOddChecks_iff,
    mem_tannerVarNeighbors_iff, mem_tannerEvenChecks_iff, tannerInducedDegree_erase H D hv]
  by_cases hcv : H c v = 1
  · have hpos : 0 < tannerInducedDegree H D c :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hcv⟩⟩
    have hc_nbr : c ∈ tannerCheckNeighborhood H D :=
      (mem_tannerCheckNeighborhood_iff H D c).mpr ⟨v, hv, hcv⟩
    simp only [hcv, ↓reduceIte, not_true_eq_false, and_false, true_and, hc_nbr, false_or]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, Nat.succ_sub_one, ← Nat.not_even_iff_odd, Nat.even_add_one]
  · simp [hcv]

/-- Additive form of the odd-check count after removing `v ∈ D`. -/
theorem card_tannerOddChecks_erase_add [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) {v : V} (hv : v ∈ D) :
    (tannerOddChecks H (D.erase v)).card +
      (tannerVarNeighbors H v ∩ tannerOddChecks H D).card =
      (tannerOddChecks H D).card + (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card := by
  rw [tannerOddChecks_erase H D hv, Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1)]
  have hsdiff := Finset.card_sdiff_add_card_inter (tannerOddChecks H D) (tannerVarNeighbors H v)
  rw [Finset.inter_comm] at hsdiff
  omega

/-- Cardinality of `tannerOddChecks H (D.erase v)` when flipping a variable node `v ∈ D`. -/
theorem card_tannerOddChecks_erase [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) {v : V} (hv : v ∈ D) :
    (tannerOddChecks H (D.erase v)).card =
      (tannerOddChecks H D).card + (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card -
        (tannerVarNeighbors H v ∩ tannerOddChecks H D).card := by
  have hadd := card_tannerOddChecks_erase_add H D hv
  omega

/-- Bit-flip characterization of `(a, b)`-absorbing sets: `D` is an `(a, b)`-absorbing set if and
only if `D.card = a`, `(tannerOddChecks H D).card = b`, and erasing any `v ∈ D` strictly
increases the number of unsatisfied checks above `b`. -/
theorem isAbsorbingSet_iff_card_tannerOddChecks_erase [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsAbsorbingSet H D a b ↔
      D.card = a ∧ (tannerOddChecks H D).card = b ∧
        ∀ v ∈ D, b < (tannerOddChecks H (D.erase v)).card := by
  rw [isAbsorbingSet_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hb ↦
    ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hadd := card_tannerOddChecks_erase_add H D hv; have hlt := h v hv; omega
  · have hadd := card_tannerOddChecks_erase_add H D hv; have hlt := h v hv; omega

private lemma tannerInducedDegree_insert [DecidableEq V] (H : Matrix C V (ZMod 2))
    (D : Finset V) {v : V} (hv : v ∉ D) (c : C) :
    tannerInducedDegree H (insert v D) c =
      if H c v = 1 then tannerInducedDegree H D c + 1 else tannerInducedDegree H D c := by
  simp only [tannerInducedDegree_def]
  split_ifs with hcv
  · have hfilt : (insert v D).filter (fun u ↦ H c u = 1) =
        insert v (D.filter fun u ↦ H c u = 1) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun heq ↦ Or.inl heq) (fun hu ↦ Or.inr ⟨hu, h2⟩),
        fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hcv⟩) (fun ⟨hu, h2⟩ ↦ ⟨Or.inr hu, h2⟩)⟩
    rw [hfilt, Finset.card_insert_of_notMem (fun h ↦ hv (Finset.mem_filter.mp h).1)]
  · have hfilt : (insert v D).filter (fun u ↦ H c u = 1) = D.filter fun u ↦ H c u = 1 := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, and_congr_left_iff,
        or_iff_right_iff_imp]; rintro hcv_u rfl; exact (hcv hcv_u).elim
    rw [hfilt]

private lemma tannerOddChecks_insert [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) {v : V} (hv : v ∉ D) :
    tannerOddChecks H (insert v D) =
      (tannerOddChecks H D \ tannerVarNeighbors H v) ∪
        (tannerVarNeighbors H v \ tannerOddChecks H D) := by
  ext c
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_tannerOddChecks_iff,
    mem_tannerVarNeighbors_iff, tannerInducedDegree_insert H D hv]
  by_cases hcv : H c v = 1
  · simp [hcv, Nat.odd_add_one]
  · simp [hcv]

private lemma card_tannerOddChecks_insert_add [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) {v : V} (hv : v ∉ D) :
    (tannerOddChecks H (insert v D)).card +
      (tannerVarNeighbors H v ∩ tannerOddChecks H D).card =
      (tannerOddChecks H D).card + (tannerVarNeighbors H v \ tannerOddChecks H D).card := by
  rw [tannerOddChecks_insert H D hv, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter (tannerOddChecks H D) (tannerVarNeighbors H v)
  have h2 := Finset.card_sdiff_add_card_inter (tannerVarNeighbors H v) (tannerOddChecks H D)
  rw [Finset.inter_comm] at h1
  omega

private lemma indicator_add_single_of_mem [DecidableEq V] (D : Finset V) {v : V} (hv : v ∈ D) :
    (Set.indicator (D : Set V) fun _ ↦ (1 : ZMod 2)) + Pi.single v 1 =
      Set.indicator ((D.erase v : Finset V) : Set V) fun _ ↦ (1 : ZMod 2) := by
  ext u
  simp only [Pi.add_apply, Pi.single_apply, Set.indicator_apply, Finset.mem_coe, Finset.mem_erase]
  by_cases huv : u = v
  · subst huv; simp [hv, (by decide : (1 : ZMod 2) + 1 = 0)]
  · simp [huv]

private lemma indicator_add_single_of_notMem [DecidableEq V] (D : Finset V) {v : V} (hv : v ∉ D) :
    (Set.indicator (D : Set V) fun _ ↦ (1 : ZMod 2)) + Pi.single v 1 =
      Set.indicator ((insert v D : Finset V) : Set V) fun _ ↦ (1 : ZMod 2) := by
  ext u
  simp only [Pi.add_apply, Pi.single_apply, Set.indicator_apply, Finset.mem_coe, Finset.mem_insert]
  by_cases huv : u = v
  · subst huv; simp [hv]
  · simp [huv]

/-- Syndrome Hamming-weight characterization of fully `(a, b)`-absorbing sets: flipping any
single coordinate `v : V` strictly increases the Hamming weight of the syndrome $H \mathbf{1}_D$.
-/
theorem isFullyAbsorbingSet_iff_hammingNorm_syndrome [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (H : Matrix C V (ZMod 2)) (D : Finset V) (a b : ℕ) :
    IsFullyAbsorbingSet H D a b ↔
      D.card = a ∧ (tannerOddChecks H D).card = b ∧
        ∀ v : V, hammingNorm (H *ᵥ Set.indicator (D : Set V) fun _ ↦ (1 : ZMod 2)) <
          hammingNorm (H *ᵥ (Set.indicator (D : Set V) (fun _ ↦ (1 : ZMod 2)) +
            Pi.single v 1)) := by
  rw [isFullyAbsorbingSet_def, isAbsorbingSet_def,
    hammingNorm_mulVec_indicator_eq_card_tannerOddChecks]
  refine ⟨fun ⟨⟨ha, hb, hin⟩, hout⟩ ↦ ⟨ha, hb, fun v ↦ ?_⟩,
    fun ⟨ha, hb, hwt⟩ ↦ ⟨⟨ha, hb, fun v hv ↦ ?_⟩, fun v hv ↦ ?_⟩⟩
  · by_cases hv : v ∈ D
    · rw [indicator_add_single_of_mem D hv, hammingNorm_mulVec_indicator_eq_card_tannerOddChecks]
      have hadd := card_tannerOddChecks_erase_add H D hv; have hlt := hin v hv; omega
    · rw [indicator_add_single_of_notMem D hv, hammingNorm_mulVec_indicator_eq_card_tannerOddChecks]
      have hadd := card_tannerOddChecks_insert_add H D hv; have hlt := hout v hv; omega
  · have hlt := hwt v
    rw [indicator_add_single_of_mem D hv,
      hammingNorm_mulVec_indicator_eq_card_tannerOddChecks] at hlt
    have hadd := card_tannerOddChecks_erase_add H D hv; omega
  · have hlt := hwt v
    rw [indicator_add_single_of_notMem D hv,
      hammingNorm_mulVec_indicator_eq_card_tannerOddChecks] at hlt
    have hadd := card_tannerOddChecks_insert_add H D hv; omega

/-- Characterization of `(a, 0)`-absorbing sets: `D` is an `(a, 0)`-absorbing set if and only if
`D.card = a`, its indicator vector lies in `H.checkedBy`, and every `v ∈ D` has at least one
neighbor in `tannerGraph H`. -/
theorem isAbsorbingSet_zero_iff_mem_checkedBy [Fintype V] [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) (a : ℕ) :
    IsAbsorbingSet H D a 0 ↔
      D.card = a ∧
        (Set.indicator (D : Set V) fun _ ↦ (1 : ZMod 2)) ∈ H.checkedBy ∧
        ∀ v ∈ D, 1 ≤ (tannerVarNeighbors H v).card := by
  rw [isAbsorbingSet_def, Matrix.mem_checkedBy_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hcard0, hlt⟩ ↦ ⟨?_, fun v hv ↦ ?_⟩,
    fun ⟨hsyndrome, hdeg⟩ ↦ ⟨?_, fun v hv ↦ ?_⟩⟩
  · ext c
    have hempty : tannerOddChecks H D = ∅ := Finset.card_eq_zero.mp hcard0
    have hnot : c ∉ Function.support
        (H *ᵥ Set.indicator (D : Set V) fun _ ↦ (1 : ZMod 2)) := by
      rw [support_mulVec_indicator_eq_tannerOddChecks, hempty]
      exact Finset.notMem_empty c
    exact not_not.mp hnot
  · have hle : (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card ≤
        (tannerVarNeighbors H v).card := Finset.card_le_card Finset.inter_subset_left
    have hpos := hlt v hv; omega
  · rw [Finset.card_eq_zero, ← Finset.coe_eq_empty, ← support_mulVec_indicator_eq_tannerOddChecks,
      hsyndrome, Function.support_zero]
  · have hempty : tannerOddChecks H D = ∅ := by
      rw [← Finset.coe_eq_empty, ← support_mulVec_indicator_eq_tannerOddChecks,
        hsyndrome, Function.support_zero]
    have hpart := card_varNeighbors_inter_even_add_odd H D hv
    rw [hempty, Finset.inter_empty, Finset.card_empty] at hpart ⊢
    have h1 := hdeg v hv
    omega

/-! #### Degree Lower Bounds, Cycle Containment, and Elementary Edge Count -/

/-- Every vertex `v ∈ D` in an `(a, b)`-absorbing set has at least
`(tannerVarNeighbors H v).card / 2 + 1` neighbors in `tannerEvenChecks H D`. -/
theorem tannerVarNeighbors_inter_evenChecks_card_ge [Fintype C] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {D : Finset V} {a b : ℕ}
    (hD : IsAbsorbingSet H D a b) {v : V} (hv : v ∈ D) :
    (tannerVarNeighbors H v).card / 2 + 1 ≤
      (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card := by
  have hpart := card_varNeighbors_inter_even_add_odd H D hv
  have hlt := hD.2.2 v hv
  omega

/-- If `D` is an `(a, b)`-absorbing set with `1 ≤ a` and every `v ∈ D` has at least `2` neighbors
in `tannerGraph H`, then the induced subgraph on `tannerEvenSupportVerts H D` contains a simple
cycle. -/
theorem exists_isCycle_in_evenSupportVerts_of_absorbingSet [Fintype C] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {D : Finset V} {a b : ℕ}
    (hD : IsAbsorbingSet H D a b) (ha : 1 ≤ a)
    (hdeg : ∀ v ∈ D, 2 ≤ (tannerVarNeighbors H v).card) :
    ∃ (x : V ⊕ C) (c : (tannerGraph H).Walk x x),
      c.IsCycle ∧ ∀ y ∈ c.support, y ∈ tannerEvenSupportVerts H D := by
  classical
  let S := tannerEvenSupportVerts H D
  let G' := (tannerGraph H).induce S
  have hS_eq : S = Sum.inl '' (D : Set V) ∪ Sum.inr '' (tannerEvenChecks H D : Set C) := by
    ext (v | c) <;> simp [S]
  have hS_fin : S.Finite := by
    rw [hS_eq]
    exact (D.finite_toSet.image Sum.inl).union ((tannerEvenChecks H D).finite_toSet.image Sum.inr)
  let _ : Finite S := hS_fin.to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hD.1]; omega : 0 < D.card)
  have hne : Nonempty S := ⟨⟨Sum.inl v₀, hv₀⟩⟩
  have hdeg2 : ∀ x : S, 2 ≤ G'.degree x := by
    rintro ⟨v | c, hx⟩
    · have hvD : v ∈ D := hx
      have hge : 2 ≤ (tannerVarNeighbors H v ∩ tannerEvenChecks H D).card := by
        have h1 := tannerVarNeighbors_inter_evenChecks_card_ge hD hvD
        have h2 := hdeg v hvD
        omega
      refine hge.trans (Finset.card_le_card_of_injOn
        (fun c ↦ if hc : c ∈ tannerEvenChecks H D then ⟨Sum.inr c, hc⟩ else ⟨Sum.inl v₀, hv₀⟩)
        (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_))
      · obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
        simp only [hc2, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact (tannerGraph_adj_inl_inr_zmod2 H v c).mpr ((mem_tannerVarNeighbors_iff H v c).mp hc1)
      · obtain ⟨_, hc1⟩ := Finset.mem_inter.mp hc₁
        obtain ⟨_, hc2⟩ := Finset.mem_inter.mp hc₂
        simp only [hc1, hc2, ↓reduceDIte] at heq
        exact Sum.inr.inj (Subtype.ext_iff.mp heq)
    · have hcE : c ∈ tannerEvenChecks H D := hx
      have hge : 2 ≤ tannerInducedDegree H D c :=
        ((mem_tannerEvenChecks_iff_two_le_and_even H D c).mp hcE).1
      rw [tannerInducedDegree_def] at hge
      refine hge.trans (Finset.card_le_card_of_injOn
        (fun v ↦ if hv : v ∈ D then ⟨Sum.inl v, hv⟩ else ⟨Sum.inl v₀, hv₀⟩)
        (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_))
      · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
        simp only [hv1, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact (tannerGraph_adj_inr_inl_zmod2 H c v).mpr hv2
      · obtain ⟨hv1, _⟩ := Finset.mem_filter.mp hv₁
        obtain ⟨hv2, _⟩ := Finset.mem_filter.mp hv₂
        simp only [hv1, hv2, ↓reduceDIte] at heq
        exact Sum.inl.inj (Subtype.ext_iff.mp heq)
  have hcard_le : Nat.card S ≤ G'.edgeSet.ncard := by
    have hsum := G'.sum_degrees_eq_twice_card_edges
    have hle : ∑ _x : S, 2 ≤ ∑ x : S, G'.degree x :=
      Finset.sum_le_sum fun x _ ↦ hdeg2 x
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum] at hle
    rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
    change Fintype.card S ≤ G'.edgeFinset.card
    omega
  obtain ⟨x, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hcard_le
  let f : G' →g tannerGraph H := (SimpleGraph.Embedding.induce S).toHom
  refine ⟨x.1, c.map f, hc.map Subtype.val_injective, fun y hy ↦ ?_⟩
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map f c ▸ hy)
  exact z.2

/-- Edge-counting identity for an elementary `(a, b)`-absorbing set:
`2 * (tannerEvenChecks H D).card + b = ∑ v ∈ D, (tannerVarNeighbors H v).card`. -/
theorem two_mul_card_evenChecks_add_eq_sum [Fintype C] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {D : Finset V} {a b : ℕ}
    (hD : IsElementaryAbsorbingSet H D a b) :
    2 * (tannerEvenChecks H D).card + b = ∑ v ∈ D, (tannerVarNeighbors H v).card := by
  have hdouble : ∑ v ∈ D, (tannerVarNeighbors H v).card =
      ∑ c ∈ tannerCheckNeighborhood H D, tannerInducedDegree H D c := by
    have h1 : ∀ v ∈ D, (tannerVarNeighbors H v).card =
        ∑ c ∈ tannerCheckNeighborhood H D, if H c v = 1 then 1 else 0 := by
      intro v hv
      rw [tannerVarNeighbors_def, Finset.card_filter,
        ← Finset.sum_filter_of_ne (fun c _ hne ↦ by
          have hcv : H c v = 1 := by by_contra hnot; exact hne (ite_eq_right hnot)
          exact tannerVarNeighbors_subset_tannerCheckNeighborhood hv
            ((mem_tannerVarNeighbors_iff H v c).mpr hcv))]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [tannerInducedDegree_def, Finset.card_filter]
  rw [hdouble, ← tannerEvenChecks_union_tannerOddChecks,
    Finset.sum_union (disjoint_tannerEvenChecks_tannerOddChecks H D)]
  obtain ⟨hev, hodd⟩ := (isElementaryAbsorbingSet_iff_eq_two_one H D a b).mp hD |>.2
  rw [Finset.sum_congr rfl (fun c hc ↦ hev c hc),
    Finset.sum_congr rfl (fun c hc ↦ hodd c hc)]
  simp [hD.1.2.1, mul_comm]

/-! #### Connected Component Decomposition -/

/-- Variable nodes in `D` belonging to a connected component `K` of the induced subgraph on
`tannerSupportVerts H D`. -/
noncomputable def tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ hv : Sum.inl v ∈ tannerSupportVerts H D,
    ((tannerGraph H).induce (tannerSupportVerts H D)).connectedComponentMk
      ⟨Sum.inl v, hv⟩ = K) (Classical.decPred _) D

/-- Definitional expansion of `InformationTheory.tannerComponentVars`. -/
lemma tannerComponentVars_def [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) :
    tannerComponentVars H D K =
      @Finset.filter V (fun v ↦ ∃ hv : Sum.inl v ∈ tannerSupportVerts H D,
        ((tannerGraph H).induce (tannerSupportVerts H D)).connectedComponentMk
          ⟨Sum.inl v, hv⟩ = K) (Classical.decPred _) D := rfl

/-- Membership characterization for `InformationTheory.tannerComponentVars`. -/
@[simp, grind =]
lemma mem_tannerComponentVars_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) (v : V) :
    v ∈ tannerComponentVars H D K ↔
      ∃ hv : Sum.inl v ∈ tannerSupportVerts H D,
        ((tannerGraph H).induce (tannerSupportVerts H D)).connectedComponentMk
          ⟨Sum.inl v, hv⟩ = K := by
  rw [tannerComponentVars_def, @Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩

/-- Each component variable subset `tannerComponentVars H D K` is contained in `D`. -/
lemma tannerComponentVars_subset [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) :
    tannerComponentVars H D K ⊆ D := fun v hv ↦
  ((mem_tannerComponentVars_iff H D K v).mp hv).1

/-- Every connected component `K` of `G_H[D ∪ N_{G_H}(D)]` contains at least one variable node. -/
lemma tannerComponentVars_nonempty [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) :
    (tannerComponentVars H D K).Nonempty := by
  obtain ⟨⟨x, hx⟩, hrep⟩ := K.exists_rep
  rcases x with v | c
  · exact ⟨v, (mem_tannerComponentVars_iff H D K v).mpr ⟨hx, hrep⟩⟩
  · obtain ⟨v, hvD, hcv⟩ := (mem_tannerCheckNeighborhood_iff H D c).mp hx
    have hadj : ((tannerGraph H).induce (tannerSupportVerts H D)).Adj
        ⟨Sum.inl v, hvD⟩ ⟨Sum.inr c, hx⟩ := (tannerGraph_adj_inl_inr_zmod2 H v c).mpr hcv
    have hmk : ((tannerGraph H).induce (tannerSupportVerts H D)).connectedComponentMk
        ⟨Sum.inl v, hvD⟩ = K := by
      rw [← hrep]
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact ⟨v, (mem_tannerComponentVars_iff H D K v).mpr ⟨hvD, hmk⟩⟩

/-- Distinct connected components have disjoint variable subsets. -/
lemma pairwise_disjoint_tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    Pairwise fun K₁ K₂ ↦ Disjoint (tannerComponentVars H D K₁) (tannerComponentVars H D K₂) := by
  intro K₁ K₂ hne
  rw [Finset.disjoint_left]
  intro v h1 h2
  obtain ⟨_, hk1⟩ := (mem_tannerComponentVars_iff H D K₁ v).mp h1
  obtain ⟨_, hk2⟩ := (mem_tannerComponentVars_iff H D K₂ v).mp h2
  exact hne (hk1.symm.trans hk2)

/-- The component variable subsets partition `D`. -/
theorem biUnion_tannerComponentVars [Fintype C] [DecidableEq C] [DecidableEq V]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    [Fintype ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent] :
    Finset.univ.biUnion (tannerComponentVars H D) = D := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_tannerComponentVars_iff, true_and]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, hv, rfl⟩⟩

/-- The cardinalities of the component variable subsets sum to `D.card`. -/
theorem sum_card_tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    [Fintype ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent] :
    ∑ K, (tannerComponentVars H D K).card = D.card := by
  classical
  rw [← Finset.card_biUnion (fun K₁ _ K₂ _ h ↦ pairwise_disjoint_tannerComponentVars H D h),
    biUnion_tannerComponentVars]

private lemma mem_tannerCheckNeighborhood_tannerComponentVars_iff [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) (c : C) :
    c ∈ tannerCheckNeighborhood H (tannerComponentVars H D K) ↔
      ∃ hc : Sum.inr c ∈ tannerSupportVerts H D,
        ((tannerGraph H).induce (tannerSupportVerts H D)).connectedComponentMk
          ⟨Sum.inr c, hc⟩ = K := by
  rw [mem_tannerCheckNeighborhood_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hvK, hcv⟩
    obtain ⟨hvD, hmk⟩ := (mem_tannerComponentVars_iff H D K v).mp hvK
    have hcD : Sum.inr c ∈ tannerSupportVerts H D :=
      (mem_tannerCheckNeighborhood_iff H D c).mpr ⟨v, hvD, hcv⟩
    have hadj : ((tannerGraph H).induce (tannerSupportVerts H D)).Adj
        ⟨Sum.inr c, hcD⟩ ⟨Sum.inl v, hvD⟩ := (tannerGraph_adj_inr_inl_zmod2 H c v).mpr hcv
    exact ⟨hcD, by rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj, hmk]⟩
  · rintro ⟨hcD, hmk⟩
    obtain ⟨v, hvD, hcv⟩ := (mem_tannerCheckNeighborhood_iff H D c).mp hcD
    have hadj : ((tannerGraph H).induce (tannerSupportVerts H D)).Adj
        ⟨Sum.inl v, hvD⟩ ⟨Sum.inr c, hcD⟩ := (tannerGraph_adj_inl_inr_zmod2 H v c).mpr hcv
    have hmkv : ((tannerGraph H).induce (tannerSupportVerts H D)).connectedComponentMk
        ⟨Sum.inl v, hvD⟩ = K := by
      rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj, hmk]
    exact ⟨v, (mem_tannerComponentVars_iff H D K v).mpr ⟨hvD, hmkv⟩, hcv⟩

private lemma tannerInducedDegree_tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent)
    {c : C} (hc : c ∈ tannerCheckNeighborhood H (tannerComponentVars H D K)) :
    tannerInducedDegree H (tannerComponentVars H D K) c = tannerInducedDegree H D c := by
  obtain ⟨hcD, hmk⟩ := (mem_tannerCheckNeighborhood_tannerComponentVars_iff H D K c).mp hc
  simp only [tannerInducedDegree_def]
  congr 1
  ext v
  simp only [Finset.mem_filter, mem_tannerComponentVars_iff]
  refine ⟨fun ⟨⟨hvD, _⟩, hcv⟩ ↦ ⟨hvD, hcv⟩, fun ⟨hvD, hcv⟩ ↦ ⟨⟨hvD, ?_⟩, hcv⟩⟩
  have hadj : ((tannerGraph H).induce (tannerSupportVerts H D)).Adj
      ⟨Sum.inl v, hvD⟩ ⟨Sum.inr c, hcD⟩ := (tannerGraph_adj_inl_inr_zmod2 H v c).mpr hcv
  rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj, hmk]

private lemma tannerEvenChecks_tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) :
    tannerEvenChecks H (tannerComponentVars H D K) =
      (tannerEvenChecks H D).filter
        fun c ↦ c ∈ tannerCheckNeighborhood H (tannerComponentVars H D K) := by
  ext c
  simp only [mem_tannerEvenChecks_iff, Finset.mem_filter]
  refine ⟨fun ⟨hcK, hev⟩ ↦ ?_, fun ⟨⟨_, hev⟩, hcK⟩ ↦ ?_⟩
  · have hcD := ((mem_tannerCheckNeighborhood_tannerComponentVars_iff H D K c).mp hcK).1
    rw [tannerInducedDegree_tannerComponentVars H D K hcK] at hev
    exact ⟨⟨hcD, hev⟩, hcK⟩
  · rw [← tannerInducedDegree_tannerComponentVars H D K hcK] at hev
    exact ⟨hcK, hev⟩

/-- Odd checks of a connected component `K` equal the odd checks of `D` in `K`'s neighborhood. -/
theorem tannerOddChecks_tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) :
    tannerOddChecks H (tannerComponentVars H D K) =
      (tannerOddChecks H D).filter
        fun c ↦ c ∈ tannerCheckNeighborhood H (tannerComponentVars H D K) := by
  ext c
  simp only [mem_tannerOddChecks_iff, Finset.mem_filter]
  refine ⟨fun hodd ↦ ?_, fun ⟨hodd, hcK⟩ ↦ ?_⟩
  · have hcK : c ∈ tannerCheckNeighborhood H (tannerComponentVars H D K) := by
      rw [← tannerEvenChecks_union_tannerOddChecks]
      exact Finset.mem_union_right _ ((mem_tannerOddChecks_iff _ _ c).mpr hodd)
    rw [tannerInducedDegree_tannerComponentVars H D K hcK] at hodd
    exact ⟨hodd, hcK⟩
  · rwa [tannerInducedDegree_tannerComponentVars H D K hcK]

/-- Distinct connected components have disjoint odd-check subsets. -/
lemma pairwise_disjoint_tannerOddChecks_tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V) :
    Pairwise fun K₁ K₂ ↦
      Disjoint (tannerOddChecks H (tannerComponentVars H D K₁))
        (tannerOddChecks H (tannerComponentVars H D K₂)) := by
  intro K₁ K₂ hne
  rw [Finset.disjoint_left]
  intro c h1 h2
  rw [tannerOddChecks_tannerComponentVars, Finset.mem_filter] at h1 h2
  obtain ⟨_, hk1⟩ := (mem_tannerCheckNeighborhood_tannerComponentVars_iff H D K₁ c).mp h1.2
  obtain ⟨_, hk2⟩ := (mem_tannerCheckNeighborhood_tannerComponentVars_iff H D K₂ c).mp h2.2
  exact hne (hk1.symm.trans hk2)

/-- The component odd-check subsets partition `tannerOddChecks H D`. -/
theorem biUnion_tannerOddChecks_tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    [Fintype ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent] :
    Finset.univ.biUnion (fun K ↦ tannerOddChecks H (tannerComponentVars H D K)) =
      tannerOddChecks H D := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_univ, tannerOddChecks_tannerComponentVars,
    Finset.mem_filter, true_and]
  refine ⟨fun ⟨_, hodd, _⟩ ↦ hodd, fun hodd ↦ ?_⟩
  have hcD : c ∈ tannerCheckNeighborhood H D := by
    rw [← tannerEvenChecks_union_tannerOddChecks]
    exact Finset.mem_union_right _ hodd
  refine ⟨_, hodd, (mem_tannerCheckNeighborhood_tannerComponentVars_iff H D _ c).mpr ⟨hcD, rfl⟩⟩

/-- The cardinalities of the component odd-check subsets sum to `(tannerOddChecks H D).card`. -/
theorem sum_card_tannerOddChecks_tannerComponentVars [Fintype C] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (D : Finset V)
    [Fintype ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent] :
    ∑ K, (tannerOddChecks H (tannerComponentVars H D K)).card = (tannerOddChecks H D).card := by
  rw [← Finset.card_biUnion
      (fun K₁ _ K₂ _ h ↦ pairwise_disjoint_tannerOddChecks_tannerComponentVars H D h),
    biUnion_tannerOddChecks_tannerComponentVars]

/-- Each connected component `K` of `G_H[D ∪ N_{G_H}(D)]` induces a connected absorbing set
`tannerComponentVars H D K`. -/
theorem isConnectedAbsorbingSet_tannerComponentVars [Fintype C] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {D : Finset V} {a b : ℕ} (hD : IsAbsorbingSet H D a b)
    (K : ((tannerGraph H).induce (tannerSupportVerts H D)).ConnectedComponent) :
    IsConnectedAbsorbingSet H (tannerComponentVars H D K)
      (tannerComponentVars H D K).card (tannerOddChecks H (tannerComponentVars H D K)).card := by
  let D_K := tannerComponentVars H D K
  refine ⟨⟨rfl, rfl, fun v hvK ↦ ?_⟩,
    Finset.card_pos.mpr (tannerComponentVars_nonempty H D K), ?_⟩
  · have hvD : v ∈ D := tannerComponentVars_subset H D K hvK
    have hev_eq : tannerVarNeighbors H v ∩ tannerEvenChecks H D_K =
        tannerVarNeighbors H v ∩ tannerEvenChecks H D := by
      ext c
      rw [Finset.mem_inter, tannerEvenChecks_tannerComponentVars, Finset.mem_filter,
        Finset.mem_inter]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, h2, tannerVarNeighbors_subset_tannerCheckNeighborhood hvK h1⟩⟩
    have hodd_eq : tannerVarNeighbors H v ∩ tannerOddChecks H D_K =
        tannerVarNeighbors H v ∩ tannerOddChecks H D := by
      ext c
      rw [Finset.mem_inter, tannerOddChecks_tannerComponentVars, Finset.mem_filter,
        Finset.mem_inter]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, h2, tannerVarNeighbors_subset_tannerCheckNeighborhood hvK h1⟩⟩
    rw [hev_eq, hodd_eq]
    exact hD.2.2 v hvD
  · have hsupp_iff : ∀ x : V ⊕ C, x ∈ tannerSupportVerts H D_K ↔
        ∃ hx : x ∈ tannerSupportVerts H D,
          ((tannerGraph H).induce (tannerSupportVerts H D)).connectedComponentMk
            ⟨x, hx⟩ = K := by
      rintro (v | c)
      · exact mem_tannerComponentVars_iff H D K v
      · exact mem_tannerCheckNeighborhood_tannerComponentVars_iff H D K c
    let φ : K.toSimpleGraph ≃g (tannerGraph H).induce (tannerSupportVerts H D_K) :=
      { toFun := fun y ↦ ⟨y.1.1, (hsupp_iff y.1.1).mpr ⟨y.1.2, y.2⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, ((hsupp_iff x.1).mp x.2).1⟩, ((hsupp_iff x.1).mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (SimpleGraph.Iso.connected_iff φ).mp K.connected_toSimpleGraph

/-- Every `(a, b)`-absorbing set `D` with `1 ≤ a` contains a connected `(a', b')`-absorbing set
with `1 ≤ a' ≤ a` and `b' ≤ b`. -/
theorem exists_connectedAbsorbingSet_of_isAbsorbingSet [Fintype C] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {D : Finset V} {a b : ℕ}
    (hD : IsAbsorbingSet H D a b) (ha : 1 ≤ a) :
    ∃ (D' : Finset V) (a' b' : ℕ),
      D' ⊆ D ∧ 1 ≤ a' ∧ a' ≤ a ∧ b' ≤ b ∧ IsConnectedAbsorbingSet H D' a' b' := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hD.1]; omega : 0 < D.card)
  let G_D := (tannerGraph H).induce (tannerSupportVerts H D)
  let K : G_D.ConnectedComponent := G_D.connectedComponentMk ⟨Sum.inl v₀, hv₀⟩
  let D' := tannerComponentVars H D K
  have hsub : D' ⊆ D := tannerComponentVars_subset H D K
  have ha'1 : 1 ≤ D'.card := Finset.card_pos.mpr (tannerComponentVars_nonempty H D K)
  have ha'2 : D'.card ≤ a := hD.1 ▸ Finset.card_le_card hsub
  have hb' : (tannerOddChecks H D').card ≤ b := by
    rw [← hD.2.1, tannerOddChecks_tannerComponentVars]
    exact Finset.card_filter_le _ _
  exact ⟨D', D'.card, (tannerOddChecks H D').card, hsub, ha'1, ha'2, hb',
    isConnectedAbsorbingSet_tannerComponentVars hD K⟩

/-! #### Benchmark Witness: $K_{2,2}$ Four-Cycle Tanner Graph -/

/-- All-ones `2 × 2` parity-check matrix defining the $K_{2,2}$ four-cycle Tanner graph. -/
def k22ParityCheck : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- The variable set `Finset.univ` is a connected `(2, 0)`-absorbing set in `tannerGraph
k22ParityCheck`. -/
theorem isConnectedAbsorbingSet_k22 :
    IsConnectedAbsorbingSet k22ParityCheck Finset.univ 2 0 := by
  let G' := (tannerGraph k22ParityCheck).induce (tannerSupportVerts k22ParityCheck Finset.univ)
  have h_eq : G'.Connected := by
    let _ : Nonempty (tannerSupportVerts k22ParityCheck Finset.univ) := ⟨⟨Sum.inl 0, by simp⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    rcases x with v₁ | c₁ <;> rcases y with v₂ | c₂
    · have h0 : Sum.inr (0 : Fin 2) ∈ tannerSupportVerts k22ParityCheck Finset.univ := by
        simp [mem_tannerCheckNeighborhood_iff, k22ParityCheck]
      have h1 : G'.Adj ⟨Sum.inl v₁, hx⟩ ⟨Sum.inr 0, h0⟩ := by simp [G', k22ParityCheck]
      have h2 : G'.Adj ⟨Sum.inr 0, h0⟩ ⟨Sum.inl v₂, hy⟩ := by simp [G', k22ParityCheck]
      exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)⟩
    · have h1 : G'.Adj ⟨Sum.inl v₁, hx⟩ ⟨Sum.inr c₂, hy⟩ := by simp [G', k22ParityCheck]
      exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil⟩
    · have h1 : G'.Adj ⟨Sum.inr c₁, hx⟩ ⟨Sum.inl v₂, hy⟩ := by simp [G', k22ParityCheck]
      exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil⟩
    · have h1 : G'.Adj ⟨Sum.inr c₁, hx⟩ ⟨Sum.inl 0, by simp⟩ := by simp [G', k22ParityCheck]
      have h2 : G'.Adj ⟨Sum.inl 0, by simp⟩ ⟨Sum.inr c₂, hy⟩ := by simp [G', k22ParityCheck]
      exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)⟩
  refine ⟨⟨by decide, by decide, fun v _ ↦ by fin_cases v <;> decide⟩, by decide, h_eq⟩

/-- The variable set `Finset.univ` is an elementary `(2, 0)`-absorbing set in `tannerGraph
k22ParityCheck`. -/
theorem isElementaryAbsorbingSet_k22 :
    IsElementaryAbsorbingSet k22ParityCheck Finset.univ 2 0 :=
  ⟨isConnectedAbsorbingSet_k22.1, fun c _ ↦ by fin_cases c <;> decide⟩

/-- The variable subset `{0, 1}` is a fully `(2, 0)`-absorbing set with nonempty complement
in the `2 × 3` complete bipartite Tanner graph. -/
theorem exists_isFullyAbsorbingSet_nonempty_compl :
    ∃ (H : Matrix (Fin 2) (Fin 3) (ZMod 2)) (D : Finset (Fin 3)) (v : Fin 3),
      v ∉ D ∧ IsFullyAbsorbingSet H D 2 0 := by
  refine ⟨Matrix.of fun _ _ ↦ 1, {0, 1}, 2, by decide,
    ⟨by decide, by decide, fun v hv ↦ by fin_cases v <;> decide⟩,
    fun v hv ↦ by fin_cases v <;> decide⟩

end AbsorbingSets

end InformationTheory
