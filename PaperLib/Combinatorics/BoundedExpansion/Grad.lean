module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith

/-!
# Connected Ball Families, Ball Quotients, and Greatest Reduced Average Density

This module develops connected ball families, ball quotients, the greatest reduced average density
invariants $\nabla_r^c(G)$, $\nabla_r(G)$, and $\nabla(G)$, and rank-`0` orientation and
degeneracy characterizations on `SimpleGraph`:

1. **Connected ball families and quotients (`SimpleGraph.IsBallFamily`,
   `SimpleGraph.IsRCBallFamily`, `SimpleGraph.ballQuotient`)**: radius bounds in `ℕ∞`, vertex
   multiplicity (complexity) bounds, equivalence between complexity `1` and pairwise disjointness,
   minor-model structure at complexity `1`, and finite double-counting bounds.
2. **Grad invariants (`SimpleGraph.gradWithComplexity`, `SimpleGraph.grad`,
   `SimpleGraph.maxGrad`, `SimpleGraph.hadwigerNumber`, `SimpleGraph.HasBoundedExpansion`,
   `SimpleGraph.classLexComplete`)**: finiteness and exact attainment on finite graphs,
   monotonicity in rank, complexity, and spanning subgraphs, and graph isomorphism invariance.
3. **Rank-`0` grad, Hakimi orientations, and degeneracy**: rank-`0` characterization via maximum
   induced edge-to-vertex ratio, Hakimi's indegree orientation equivalence
   `SimpleGraph.exists_isOrientationOf_maxInDegree_le_iff_grad_zero_le` proved via Hall's marriage
   theorem, `⌊2 * G.grad 0⌋₊`-subgraph-degeneracy, and `(⌊2 * G.grad 0⌋₊ + 1)`-colorability.

## Main declarations

- `SimpleGraph.IsBallFamily`, `SimpleGraph.IsRCBallFamily`, `SimpleGraph.ballQuotient`,
  `SimpleGraph.gradWithComplexity`, `SimpleGraph.grad`, `SimpleGraph.maxGrad`,
  `SimpleGraph.hadwigerNumber`, `SimpleGraph.HasBoundedExpansion`, `SimpleGraph.classLexComplete`
- `SimpleGraph.exists_isRCBallFamily_eq_gradWithComplexity`,
  `SimpleGraph.exists_isRCBallFamily_eq_grad`,
  `SimpleGraph.gradWithComplexity_mono_rank`, `SimpleGraph.gradWithComplexity_mono_complexity`,
  `SimpleGraph.grad_mono_rank`, `SimpleGraph.Iso.gradWithComplexity_eq`,
  `SimpleGraph.Iso.grad_eq`, `SimpleGraph.Iso.maxGrad_eq`
- `SimpleGraph.grad_zero_eq_sSup_induce_density`,
  `SimpleGraph.induce_edgeSet_ncard_le_mul_grad_zero`,
  `SimpleGraph.exists_isOrientationOf_maxInDegree_le_iff_grad_zero_le`,
  `SimpleGraph.isSubgraphDegenerate_natFloor_two_mul_grad_zero`,
  `SimpleGraph.colorable_natFloor_two_mul_grad_zero_add_one`
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section BallFamiliesAndGrad

variable {V W : Type*}

/-- An indexed family `P : Fin p → Set V` is a *ball family* in `G` if every `P i` induces a
connected (hence nonempty) subgraph of `G`. -/
def IsBallFamily (G : SimpleGraph V) {p : ℕ} (P : Fin p → Set V) : Prop :=
  ∀ i : Fin p, (G.induce (P i)).Connected

/-- Definitional unfolding of `SimpleGraph.IsBallFamily`. -/
lemma isBallFamily_def (G : SimpleGraph V) {p : ℕ} (P : Fin p → Set V) :
    G.IsBallFamily P = ∀ i : Fin p, (G.induce (P i)).Connected := rfl

/-- An indexed family `P : Fin p → Set V` is an `(r, c)`-ball family in `G` if `1 ≤ p`, every `P i`
induces a connected subgraph of radius at most `(r : ℕ∞)`, and every vertex `v : V` belongs to at
most `c` members of `P`. -/
def IsRCBallFamily (G : SimpleGraph V) {p : ℕ} (r c : ℕ) (P : Fin p → Set V) : Prop :=
  1 ≤ p ∧ G.IsBallFamily P ∧
    (∀ i : Fin p, (G.induce (P i)).radius ≤ (r : ℕ∞)) ∧
    (∀ v : V, {i : Fin p | v ∈ P i}.ncard ≤ c)

/-- Definitional unfolding of `SimpleGraph.IsRCBallFamily`. -/
lemma isRCBallFamily_def (G : SimpleGraph V) {p : ℕ} (r c : ℕ) (P : Fin p → Set V) :
    G.IsRCBallFamily r c P =
      (1 ≤ p ∧ G.IsBallFamily P ∧
        (∀ i : Fin p, (G.induce (P i)).radius ≤ (r : ℕ∞)) ∧
        (∀ v : V, {i : Fin p | v ∈ P i}.ncard ≤ c)) := rfl

/-- Every member of a ball family is nonempty. -/
theorem IsBallFamily.nonempty {G : SimpleGraph V} {p : ℕ} {P : Fin p → Set V}
    (hP : G.IsBallFamily P) (i : Fin p) : (P i).Nonempty :=
  Set.nonempty_coe_sort.mp (hP i).nonempty

/-- Complexity `1` (`∀ v, {i | v ∈ P i}.ncard ≤ 1`) is equivalent to pairwise disjointness. -/
theorem forall_ncard_mem_le_one_iff_pairwise_disjoint {p : ℕ} (P : Fin p → Set V) :
    (∀ v : V, {i : Fin p | v ∈ P i}.ncard ≤ 1) ↔ Pairwise fun i j ↦ Disjoint (P i) (P j) := by
  refine ⟨fun hc i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦ hij ?_, fun hdisj v ↦ ?_⟩
  · have hsub : ({i, j} : Set (Fin p)) ⊆ {k : Fin p | v ∈ P k} := by
      intro k hk
      rcases Set.mem_insert_iff.mp hk with rfl | hkj
      · exact hvi
      · rw [Set.mem_singleton_iff] at hkj; exact hkj ▸ hvj
    have h2 : ({i, j} : Set (Fin p)).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hc v)
    by_contra hne
    rw [Set.ncard_pair hne] at h2
    omega
  · by_cases hne : {i : Fin p | v ∈ P i}.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hsub : {i : Fin p | v ∈ P i} ⊆ {i₀} := fun j hj ↦ by
        rw [Set.mem_singleton_iff]
        by_contra hji
        exact Set.disjoint_left.mp (hdisj hji) hj hi₀
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton i₀)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact Nat.zero_le 1

/-- The ball quotient graph $G / \mathcal{P}$ on `Fin p`, where distinct `i ≠ j` are adjacent
whenever `P i` and `P j` intersect or are joined by an edge of `G`. -/
def ballQuotient (G : SimpleGraph V) {p : ℕ} (P : Fin p → Set V) : SimpleGraph (Fin p) where
  Adj i j := i ≠ j ∧ ∃ x ∈ P i, ∃ y ∈ P j, x = y ∨ G.Adj x y
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hor⟩ ↦
    ⟨hne.symm, y, hy, x, hx, hor.imp Eq.symm fun h ↦ h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.ballQuotient`. -/
lemma ballQuotient_def (G : SimpleGraph V) {p : ℕ} (P : Fin p → Set V) :
    G.ballQuotient P =
      { Adj := fun i j ↦ i ≠ j ∧ ∃ x ∈ P i, ∃ y ∈ P j, x = y ∨ G.Adj x y
        symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hor⟩ ↦
          ⟨hne.symm, y, hy, x, hx, hor.imp Eq.symm fun h ↦ h.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.ballQuotient`. -/
@[simp, grind =]
theorem ballQuotient_adj {G : SimpleGraph V} {p : ℕ} {P : Fin p → Set V} {i j : Fin p} :
    (G.ballQuotient P).Adj i j ↔ i ≠ j ∧ ∃ x ∈ P i, ∃ y ∈ P j, x = y ∨ G.Adj x y := .rfl

/-- Every complexity-`1` ball family `P` is a minor model of `G.ballQuotient P` in `G`. -/
theorem IsRCBallFamily.isMinorModel_of_one {G : SimpleGraph V} {p r : ℕ} {P : Fin p → Set V}
    (hP : G.IsRCBallFamily r 1 P) : IsMinorModel (G.ballQuotient P) G P := by
  have hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j) :=
    (forall_ncard_mem_le_one_iff_pairwise_disjoint P).mp hP.2.2.2
  rw [isMinorModel_iff]
  refine ⟨hP.2.1.nonempty, hP.2.1, hdisj, fun i j hadj ↦ ?_⟩
  obtain ⟨hij, x, hx, y, hy, rfl | hxy⟩ := hadj
  · exact (Set.disjoint_left.mp (hdisj hij) hx hy).elim
  · exact ⟨x, hx, y, hy, hxy⟩

/-- Every complexity-`1` ball quotient `G.ballQuotient P` is a minor of `G`. -/
theorem IsRCBallFamily.isMinor_ballQuotient_of_one {G : SimpleGraph V} {p r : ℕ}
    {P : Fin p → Set V} (hP : G.IsRCBallFamily r 1 P) : IsMinor (G.ballQuotient P) G :=
  (isMinor_iff _ _).mpr ⟨P, hP.isMinorModel_of_one⟩

/-- Double-counting bound on the size `p` of any `(r, c)`-ball family on a finite carrier `V`:
`p ≤ c * Nat.card V`. -/
theorem IsRCBallFamily.le_mul_natCard [Finite V] {G : SimpleGraph V} {p r c : ℕ}
    {P : Fin p → Set V} (hP : G.IsRCBallFamily r c P) : p ≤ c * Nat.card V := by
  classical
  let instFT1 : Fintype V := Fintype.ofFinite _
  have hrow : ∀ i : Fin p, 1 ≤ (Finset.univ.filter fun v : V ↦ v ∈ P i).card := fun i ↦ by
    obtain ⟨v, hv⟩ := hP.2.1.nonempty i
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hcol : ∀ v : V, (Finset.univ.filter fun i : Fin p ↦ v ∈ P i).card ≤ c := fun v ↦ by
    have heq : ((Finset.univ.filter fun i : Fin p ↦ v ∈ P i) : Set (Fin p)) =
        {i : Fin p | v ∈ P i} := by ext i; simp
    rw [← Set.ncard_coe_finset, heq]
    exact hP.2.2.2 v
  calc p = ∑ _i : Fin p, 1 := by simp
    _ ≤ ∑ i : Fin p, (Finset.univ.filter fun v : V ↦ v ∈ P i).card :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ i : Fin p, ∑ v : V, if v ∈ P i then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ v : V, ∑ i : Fin p, if v ∈ P i then 1 else 0 := Finset.sum_comm
    _ = ∑ v : V, (Finset.univ.filter fun i : Fin p ↦ v ∈ P i).card := by
        simp only [Finset.card_filter]
    _ ≤ ∑ _v : V, c := Finset.sum_le_sum fun v _ ↦ hcol v
    _ = c * Nat.card V := by simp [Nat.mul_comm, Nat.card_eq_fintype_card]

private lemma edgeSet_ncard_le_sq {α : Type*} [Fintype α] (H : SimpleGraph α) :
    H.edgeSet.ncard ≤ Fintype.card α * Fintype.card α := by
  classical
  have hsub : H.edgeSet ⊆ (fun xy : α × α ↦ s(xy.1, xy.2)) '' Set.univ := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact ⟨(x, y), Set.mem_univ _, rfl⟩
  calc H.edgeSet.ncard
      ≤ ((fun xy : α × α ↦ s(xy.1, xy.2)) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.univ : Set (α × α)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Fintype.card α * Fintype.card α := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod]

/-- The greatest reduced average density $\nabla_r^c(G)$ of `G` with rank `r` and complexity `c`. -/
noncomputable def gradWithComplexity (G : SimpleGraph V) (r c : ℕ) : ℝ :=
  sSup (insert (0 : ℝ)
    {q : ℝ | ∃ (p : ℕ) (P : Fin p → Set V), G.IsRCBallFamily r c P ∧
      q = ((G.ballQuotient P).edgeSet.ncard : ℝ) / (p : ℝ)})

/-- Definitional unfolding of `SimpleGraph.gradWithComplexity`. -/
lemma gradWithComplexity_def (G : SimpleGraph V) (r c : ℕ) :
    G.gradWithComplexity r c =
      sSup (insert (0 : ℝ)
        {q : ℝ | ∃ (p : ℕ) (P : Fin p → Set V), G.IsRCBallFamily r c P ∧
          q = ((G.ballQuotient P).edgeSet.ncard : ℝ) / (p : ℝ)}) := rfl

/-- The greatest reduced average density $\nabla_r(G) = \nabla_r^1(G)$ of `G` with rank `r`. -/
noncomputable def grad (G : SimpleGraph V) (r : ℕ) : ℝ :=
  G.gradWithComplexity r 1

/-- Definitional unfolding of `SimpleGraph.grad`. -/
lemma grad_def (G : SimpleGraph V) (r : ℕ) :
    G.grad r = G.gradWithComplexity r 1 := rfl

/-- The unbounded-rank greatest reduced average density $\nabla(G) = \sup_r \nabla_r(G)$. -/
noncomputable def maxGrad (G : SimpleGraph V) : ℝ :=
  sSup (G.grad '' Set.univ)

/-- Definitional unfolding of `SimpleGraph.maxGrad`. -/
lemma maxGrad_def (G : SimpleGraph V) :
    G.maxGrad = sSup (G.grad '' Set.univ) := rfl

/-- The Hadwiger number $h(G)$: the supremum of `k : ℕ` such that `completeGraph (Fin k)` is a
minor of `G`. -/
noncomputable def hadwigerNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | IsMinor (completeGraph (Fin k)) G}

/-- Definitional unfolding of `SimpleGraph.hadwigerNumber`. -/
lemma hadwigerNumber_def (G : SimpleGraph V) :
    G.hadwigerNumber = sSup {k : ℕ | IsMinor (completeGraph (Fin k)) G} := rfl

/-- A class `𝒞` of finite simple graphs has *bounded expansion* if for every radius `r : ℕ` there
exists `M : ℝ` bounding `G.2.grad r ≤ M` across all `G ∈ 𝒞`. -/
def HasBoundedExpansion (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ r : ℕ, ∃ M : ℝ, ∀ G ∈ 𝒞, G.2.grad r ≤ M

/-- Definitional unfolding of `SimpleGraph.HasBoundedExpansion`. -/
lemma hasBoundedExpansion_def (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasBoundedExpansion 𝒞 = ∀ r : ℕ, ∃ M : ℝ, ∀ G ∈ 𝒞, G.2.grad r ≤ M := rfl

/-- The lexicographic blow-up class $\mathcal{C} \bullet K_c$ on `Σ n : ℕ, SimpleGraph (Fin n)`,
consisting of all graphs on `Fin n` isomorphic to `G.2.lexProd (completeGraph (Fin c))` for some
`G ∈ 𝒞`. -/
def classLexComplete (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) (c : ℕ) :
    Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  {H | ∃ G ∈ 𝒞, Nonempty (H.2 ≃g G.2.lexProd (completeGraph (Fin c)))}

/-- Definitional unfolding of `SimpleGraph.classLexComplete`. -/
lemma classLexComplete_def (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) (c : ℕ) :
    classLexComplete 𝒞 c =
      {H | ∃ G ∈ 𝒞, Nonempty (H.2 ≃g G.2.lexProd (completeGraph (Fin c)))} := rfl

private lemma finite_ratio_set [Finite V] (G : SimpleGraph V) (r c : ℕ) :
    (insert (0 : ℝ)
      {q : ℝ | ∃ (p : ℕ) (P : Fin p → Set V), G.IsRCBallFamily r c P ∧
        q = ((G.ballQuotient P).edgeSet.ncard : ℝ) / (p : ℝ)}).Finite := by
  let B := c * Nat.card V
  let S_grid : Set ℝ := insert (0 : ℝ)
    ((fun pm : Fin B × Fin (B * B + 1) ↦ ((pm.2 : ℕ) : ℝ) / (((pm.1 : ℕ) + 1 : ℕ) : ℝ)) ''
      Set.univ)
  refine (Set.toFinite S_grid).subset ?_
  rintro q (rfl | ⟨p, P, hP, rfl⟩)
  · exact Set.mem_insert 0 _
  · refine Set.mem_insert_of_mem 0 ?_
    have hp1 : 1 ≤ p := hP.1
    have hpB : p ≤ B := hP.le_mul_natCard
    have hm : (G.ballQuotient P).edgeSet.ncard ≤ B * B := by
      have hsq := edgeSet_ncard_le_sq (G.ballQuotient P)
      rw [Fintype.card_fin] at hsq
      exact hsq.trans (Nat.mul_le_mul hpB hpB)
    refine ⟨(⟨p - 1, by omega⟩, ⟨(G.ballQuotient P).edgeSet.ncard, by omega⟩),
      Set.mem_univ _, ?_⟩
    have hp_eq : p - 1 + 1 = p := by omega
    simp [hp_eq]

private lemma sSup_mem_of_finite_nonempty {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sSup S ∈ S ∧ ∀ x ∈ S, x ≤ sSup S := by
  classical
  let T : Finset ℝ := hfin.toFinset
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨m, hmT, hmax⟩ := exists_max_image T id hTne
  have hmS : m ∈ S := hfin.mem_toFinset.mp hmT
  have hall : ∀ x ∈ S, x ≤ m := fun x hx ↦ hmax x (hfin.mem_toFinset.mpr hx)
  have heq : sSup S = m := le_antisymm (csSup_le hne hall) (le_csSup hfin.bddAbove hmS)
  exact ⟨heq ▸ hmS, fun x hx ↦ heq ▸ hall x hx⟩

/-- On any finite vertex type, `0 ≤ G.gradWithComplexity r c`. -/
theorem gradWithComplexity_nonneg [Finite V] (G : SimpleGraph V) (r c : ℕ) :
    0 ≤ G.gradWithComplexity r c := by
  rw [gradWithComplexity_def]
  exact (sSup_mem_of_finite_nonempty (finite_ratio_set G r c) ⟨0, Set.mem_insert 0 _⟩).2
    0 (Set.mem_insert 0 _)

/-- On any finite vertex type, `0 ≤ G.grad r`. -/
theorem grad_nonneg [Finite V] (G : SimpleGraph V) (r : ℕ) : 0 ≤ G.grad r :=
  G.gradWithComplexity_nonneg r 1

/-- Every `(r, c)`-ball family `P : Fin p → Set V` on a finite graph `G` has quotient average
density at most `G.gradWithComplexity r c`. -/
theorem le_gradWithComplexity_of_isRCBallFamily [Finite V] {G : SimpleGraph V} {p r c : ℕ}
    {P : Fin p → Set V} (hP : G.IsRCBallFamily r c P) :
    ((G.ballQuotient P).edgeSet.ncard : ℝ) / (p : ℝ) ≤ G.gradWithComplexity r c := by
  rw [gradWithComplexity_def]
  exact (sSup_mem_of_finite_nonempty (finite_ratio_set G r c) ⟨0, Set.mem_insert 0 _⟩).2
    _ (Set.mem_insert_of_mem 0 ⟨p, P, hP, rfl⟩)

/-- Upper-bound characterization of `G.gradWithComplexity r c` on finite vertex types. -/
theorem gradWithComplexity_le_iff [Finite V] {G : SimpleGraph V} {r c : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    G.gradWithComplexity r c ≤ B ↔
      ∀ (p : ℕ) (P : Fin p → Set V), G.IsRCBallFamily r c P →
        ((G.ballQuotient P).edgeSet.ncard : ℝ) / (p : ℝ) ≤ B := by
  refine ⟨fun hle p P hP ↦ (le_gradWithComplexity_of_isRCBallFamily hP).trans hle, fun hall ↦ ?_⟩
  rw [gradWithComplexity_def]
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro q (rfl | ⟨p, P, hP, rfl⟩)
  · exact hB
  · exact hall p P hP

/-- On an empty vertex type, `gradWithComplexity` vanishes. -/
@[simp]
theorem gradWithComplexity_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (r c : ℕ) :
    G.gradWithComplexity r c = 0 := by
  apply le_antisymm
  · refine (gradWithComplexity_le_iff le_rfl).mpr fun p P hP ↦ ?_
    obtain ⟨v, _⟩ := hP.2.1.nonempty ⟨0, hP.1⟩
    exact (IsEmpty.false v).elim
  · exact G.gradWithComplexity_nonneg r c

/-- At overlap complexity `0`, `gradWithComplexity` vanishes. -/
@[simp]
theorem gradWithComplexity_zero_right [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.gradWithComplexity r 0 = 0 := by
  apply le_antisymm
  · refine (gradWithComplexity_le_iff le_rfl).mpr fun p P hP ↦ ?_
    have i₀ : Fin p := ⟨0, hP.1⟩
    obtain ⟨v, hv⟩ := hP.2.1.nonempty i₀
    have hpos : 0 < {i : Fin p | v ∈ P i}.ncard := (Set.ncard_pos).mpr ⟨i₀, hv⟩
    have h0 := hP.2.2.2 v
    omega
  · exact G.gradWithComplexity_nonneg r 0

/-- On an empty vertex type, `grad` vanishes. -/
@[simp]
theorem grad_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (r : ℕ) : G.grad r = 0 :=
  G.gradWithComplexity_of_isEmpty r 1

/-- Singleton ball family existence on any nonempty carrier when `1 ≤ c`. -/
private lemma exists_singleton_isRCBallFamily [Nonempty V] (G : SimpleGraph V) (r : ℕ) {c : ℕ}
    (hc : 1 ≤ c) :
    ∃ P : Fin 1 → Set V, G.IsRCBallFamily r c P ∧
      ((G.ballQuotient P).edgeSet.ncard : ℝ) / (1 : ℝ) = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let P : Fin 1 → Set V := fun _ ↦ {v₀}
  have hconn : (G.induce {v₀}).Connected := by
    let instUnique : Unique ({v₀} : Set V) :=
      { default := ⟨v₀, Set.mem_singleton v₀⟩
        uniq := fun x ↦ Subtype.ext x.2 }
    exact ⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩
  have hrad : (G.induce {v₀}).radius = 0 := by
    let instUnique : Unique ({v₀} : Set V) :=
      { default := ⟨v₀, Set.mem_singleton v₀⟩
        uniq := fun x ↦ Subtype.ext x.2 }
    exact radius_eq_zero_iff.mpr ⟨inferInstance, inferInstance⟩
  refine ⟨P, ⟨le_rfl, fun _ ↦ hconn, fun _ ↦ by
    dsimp [P]; rw [hrad]; exact zero_le, fun v ↦ ?_⟩, ?_⟩
  · calc {i : Fin 1 | v ∈ P i}.ncard
        ≤ (Set.univ : Set (Fin 1)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = 1 := by simp
      _ ≤ c := hc
  · have hempty : (G.ballQuotient P).edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ i j =>
        simp [Subsingleton.elim i j]
    simp [hempty]

/-- Exact attainment of `G.gradWithComplexity r c` on nonempty finite carriers for `1 ≤ c`. -/
theorem exists_isRCBallFamily_eq_gradWithComplexity [Finite V] [Nonempty V] (G : SimpleGraph V)
    (r : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    ∃ (p : ℕ) (P : Fin p → Set V), G.IsRCBallFamily r c P ∧
      ((G.ballQuotient P).edgeSet.ncard : ℝ) / (p : ℝ) = G.gradWithComplexity r c := by
  have hmem := (sSup_mem_of_finite_nonempty (finite_ratio_set G r c) ⟨0, Set.mem_insert 0 _⟩).1
  rw [← gradWithComplexity_def] at hmem
  rcases hmem with h0 | ⟨p, P, hP, hq⟩
  · obtain ⟨P₀, hP₀, h0'⟩ := exists_singleton_isRCBallFamily G r hc
    exact ⟨1, P₀, hP₀, by simpa using h0'.trans h0.symm⟩
  · exact ⟨p, P, hP, hq.symm⟩

/-- Exact attainment of `G.grad r` on nonempty finite carriers. -/
theorem exists_isRCBallFamily_eq_grad [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    ∃ (p : ℕ) (P : Fin p → Set V), G.IsRCBallFamily r 1 P ∧
      ((G.ballQuotient P).edgeSet.ncard : ℝ) / (p : ℝ) = G.grad r :=
  G.exists_isRCBallFamily_eq_gradWithComplexity r le_rfl

/-- `G.gradWithComplexity r c` is monotone in the rank `r`. -/
theorem gradWithComplexity_mono_rank [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (c : ℕ) : G.gradWithComplexity r₁ c ≤ G.gradWithComplexity r₂ c := by
  refine (gradWithComplexity_le_iff (G.gradWithComplexity_nonneg r₂ c)).mpr fun p P hP ↦ ?_
  refine le_gradWithComplexity_of_isRCBallFamily ⟨hP.1, hP.2.1, fun i ↦ ?_, hP.2.2.2⟩
  exact (hP.2.2.1 i).trans (Nat.cast_le.mpr hr)

/-- `G.gradWithComplexity r c` is monotone in the complexity `c`. -/
theorem gradWithComplexity_mono_complexity [Finite V] (G : SimpleGraph V) (r : ℕ) {c₁ c₂ : ℕ}
    (hc : c₁ ≤ c₂) : G.gradWithComplexity r c₁ ≤ G.gradWithComplexity r c₂ := by
  refine (gradWithComplexity_le_iff (G.gradWithComplexity_nonneg r c₂)).mpr fun p P hP ↦ ?_
  exact le_gradWithComplexity_of_isRCBallFamily
    ⟨hP.1, hP.2.1, hP.2.2.1, fun v ↦ (hP.2.2.2 v).trans hc⟩

/-- `G.grad r` is monotone in the rank `r`. -/
theorem grad_mono_rank [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.grad r₁ ≤ G.grad r₂ :=
  G.gradWithComplexity_mono_rank hr 1

/-- Walk pushforward distance bound: if `f : H →g G` is a graph homomorphism, then
`G.edist (f u) (f v) ≤ H.edist u v`. -/
private lemma edist_map_le {A B : Type*} {H : SimpleGraph A} {G : SimpleGraph B} (f : H →g G)
    (u v : A) : G.edist (f u) (f v) ≤ H.edist u v := by
  by_cases hreach : H.Reachable u v
  · obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_edist
    calc G.edist (f u) (f v) ≤ ((w.map f).length : ℕ∞) := G.edist_le (w.map f)
      _ = (w.length : ℕ∞) := by simp
      _ = H.edist u v := hw
  · rw [edist_eq_top_of_not_reachable hreach]
    exact le_top

private lemma radius_le_of_bijective_hom {A B : Type*} {H : SimpleGraph A} {G : SimpleGraph B}
    (f : H →g G) (hbij : Function.Bijective f) : G.radius ≤ H.radius := by
  let e : A ≃ B := Equiv.ofBijective f hbij
  by_cases hne : Nonempty A
  · have : Nonempty A := hne
    have : Nonempty B := e.symm.nonempty
    obtain ⟨u, hu⟩ := H.exists_eccent_eq_radius
    calc G.radius ≤ G.eccent (f u) := radius_le_eccent
      _ ≤ H.eccent u := by
          rw [eccent_def, eccent_def]
          refine iSup_le fun b ↦ ?_
          obtain ⟨v, rfl⟩ := hbij.2 b
          exact (edist_map_le f u v).trans (le_iSup (H.edist u) v)
      _ = H.radius := hu
  · have hEA : IsEmpty A := not_nonempty_iff.mp hne
    have hEB : IsEmpty B := e.symm.isEmpty
    rw [@radius_eq_top_of_isEmpty _ H hEA]
    exact le_top

/-- Spanning-subgraph monotonicity of `SimpleGraph.gradWithComplexity`. -/
theorem gradWithComplexity_mono_graph [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) (r c : ℕ) :
    H.gradWithComplexity r c ≤ G.gradWithComplexity r c := by
  refine (gradWithComplexity_le_iff (G.gradWithComplexity_nonneg r c)).mpr fun p P hP ↦ ?_
  have hP_G : G.IsRCBallFamily r c P := by
    refine ⟨hP.1, fun i ↦ ?_, fun i ↦ ?_, hP.2.2.2⟩
    · let g : H.induce (P i) →g G.induce (P i) := ⟨id, fun hab ↦ hle hab⟩
      exact (hP.2.1 i).map g Function.surjective_id
    · let g : H.induce (P i) →g G.induce (P i) := ⟨id, fun hab ↦ hle hab⟩
      exact (radius_le_of_bijective_hom g Function.bijective_id).trans (hP.2.2.1 i)
  have hquot_le : H.ballQuotient P ≤ G.ballQuotient P := by
    intro i j ⟨hij, x, hx, y, hy, hor⟩
    exact ⟨hij, x, hx, y, hy, hor.imp id (hle ·)⟩
  have hedge_le : (H.ballQuotient P).edgeSet.ncard ≤ (G.ballQuotient P).edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_mono hquot_le) (Set.toFinite _)
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hedge_le) (Nat.cast_nonneg p)).trans
    (le_gradWithComplexity_of_isRCBallFamily hP_G)

/-- Spanning-subgraph monotonicity of `SimpleGraph.grad`. -/
theorem grad_mono_graph [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) (r : ℕ) :
    H.grad r ≤ G.grad r :=
  gradWithComplexity_mono_graph hle r 1

private lemma gradWithComplexity_le_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r c : ℕ) :
    G.gradWithComplexity r c ≤ H.gradWithComplexity r c := by
  refine (gradWithComplexity_le_iff (H.gradWithComplexity_nonneg r c)).mpr fun p P hP ↦ ?_
  let P' : Fin p → Set W := fun i ↦ e '' P i
  have hP' : H.IsRCBallFamily r c P' := by
    refine ⟨hP.1, ?_, ?_, ?_⟩
    · intro i
      let φ : G.induce (P i) →g H.induce (P' i) :=
        ⟨fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩, fun hab ↦ e.map_rel_iff.mpr hab⟩
      have hsurj : Function.Surjective φ := by
        rintro ⟨w, u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, rfl⟩
      exact (hP.2.1 i).map φ hsurj
    · intro i
      let φ : G.induce (P i) →g H.induce (P' i) :=
        ⟨fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩, fun hab ↦ e.map_rel_iff.mpr hab⟩
      have hbij : Function.Bijective φ :=
        ⟨fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)),
          by rintro ⟨w, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩⟩
      exact (radius_le_of_bijective_hom φ hbij).trans (hP.2.2.1 i)
    · intro w
      have hset : {i : Fin p | w ∈ P' i} = {i : Fin p | e.symm w ∈ P i} := by
        ext i
        simp only [Set.mem_ofPred, Set.mem_image, P']
        exact ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu,
          fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩
      rw [hset]
      exact hP.2.2.2 (e.symm w)
  have hquot_eq : G.ballQuotient P = H.ballQuotient P' := by
    ext i j
    simp only [ballQuotient_adj, P']
    refine ⟨fun ⟨hij, x, hx, y, hy, hor⟩ ↦
      ⟨hij, e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩,
        hor.imp (congrArg e) (e.map_rel_iff.mpr ·)⟩, ?_⟩
    rintro ⟨hij, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hor⟩
    exact ⟨hij, x, hx, y, hy, hor.imp (e.injective ·) (e.map_rel_iff.mp ·)⟩
  rw [hquot_eq]
  exact le_gradWithComplexity_of_isRCBallFamily hP'

/-- Graph isomorphism invariance of `SimpleGraph.gradWithComplexity`. -/
theorem Iso.gradWithComplexity_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r c : ℕ) : G.gradWithComplexity r c = H.gradWithComplexity r c :=
  le_antisymm (gradWithComplexity_le_of_iso e r c) (gradWithComplexity_le_of_iso e.symm r c)

/-- Graph isomorphism invariance of `SimpleGraph.grad`. -/
theorem Iso.grad_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : G.grad r = H.grad r :=
  e.gradWithComplexity_eq r 1

/-- Graph isomorphism invariance of `SimpleGraph.maxGrad`. -/
theorem Iso.maxGrad_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.maxGrad = H.maxGrad := by
  have hfun : G.grad = H.grad := funext e.grad_eq
  rw [maxGrad_def, maxGrad_def, hfun]

end BallFamiliesAndGrad

section RankZeroAndOrientations

variable {V : Type*}

private lemma edgeSet_ncard_eq_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have himg : Sym2.map e '' G₁.edgeSet = G₂.edgeSet := by
    ext z
    induction z using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_image, mem_edgeSet]
      refine ⟨?_, fun hab ↦ ⟨s(e.symm a, e.symm b), ?_, ?_⟩⟩
      · rintro ⟨z', hz', hz'_eq⟩
        induction z' using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at hz'
          have hadj : G₂.Adj (e x) (e y) := e.map_rel_iff.mpr hz'
          have hmem : s(e x, e y) ∈ G₂.edgeSet := G₂.mem_edgeSet.mpr hadj
          change s(e x, e y) = s(a, b) at hz'_eq
          exact G₂.mem_edgeSet.mp (hz'_eq ▸ hmem)
      · rw [mem_edgeSet]; exact e.symm.map_rel_iff.mpr hab
      · change s(e (e.symm a), e (e.symm b)) = s(a, b)
        rw [e.apply_symm_apply, e.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]


/-- Rank-`0` characterization: `G.grad 0` equals the supremum of `|E(G[S])| / |S|` over all
nonempty subsets `S ⊆ V` (together with `0`). -/
theorem grad_zero_eq_sSup_induce_density [Finite V] (G : SimpleGraph V) :
    G.grad 0 =
      sSup (insert (0 : ℝ)
        {q : ℝ | ∃ S : Set V, S.Nonempty ∧
          q = ((G.induce S).edgeSet.ncard : ℝ) / (S.ncard : ℝ)}) := by
  classical
  let instFT2 : Fintype V := Fintype.ofFinite _
  let S_rhs : Set ℝ := insert (0 : ℝ)
    {q : ℝ | ∃ S : Set V, S.Nonempty ∧ q = ((G.induce S).edgeSet.ncard : ℝ) / (S.ncard : ℝ)}
  have hfin_rhs : S_rhs.Finite := by
    let B := Fintype.card V
    let S_grid : Set ℝ := insert (0 : ℝ)
      ((fun pm : Fin B × Fin (B * B + 1) ↦ ((pm.2 : ℕ) : ℝ) / (((pm.1 : ℕ) + 1 : ℕ) : ℝ)) ''
        Set.univ)
    refine (Set.toFinite S_grid).subset ?_
    rintro q (rfl | ⟨S, hSne, rfl⟩)
    · exact Set.mem_insert 0 _
    · refine Set.mem_insert_of_mem 0 ?_
      have hp1 : 1 ≤ S.ncard := (Set.ncard_pos).mpr hSne
      have hpB : S.ncard ≤ B := by
        change S.ncard ≤ Fintype.card V
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
      let instFT3 : Fintype S := Fintype.ofFinite _
      have hm : (G.induce S).edgeSet.ncard ≤ B * B := by
        have hsq := edgeSet_ncard_le_sq (G.induce S)
        have hcardS : Fintype.card S = S.ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        rw [hcardS] at hsq
        exact hsq.trans (Nat.mul_le_mul hpB hpB)
      refine ⟨(⟨S.ncard - 1, by omega⟩, ⟨(G.induce S).edgeSet.ncard, by omega⟩),
        Set.mem_univ _, ?_⟩
      have hp_eq : S.ncard - 1 + 1 = S.ncard := by omega
      simp [hp_eq]
  apply le_antisymm
  · refine (gradWithComplexity_le_iff ?_).mpr fun p P hP ↦ ?_
    · exact (sSup_mem_of_finite_nonempty hfin_rhs ⟨0, Set.mem_insert 0 _⟩).2 0 (Set.mem_insert 0 _)
    · have hsing : ∀ i : Fin p, ∃ x : V, P i = {x} := fun i ↦ by
        have hr0 : (G.induce (P i)).radius = 0 := nonpos_iff_eq_zero.mp (hP.2.2.1 i)
        have hsub : Subsingleton (P i) := (radius_eq_zero_iff.mp hr0).2
        obtain ⟨x, hx⟩ := hP.2.1.nonempty i
        refine ⟨x, Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hx⟩⟩
        rw [Set.mem_singleton_iff]
        exact congrArg Subtype.val (hsub.elim ⟨y, hy⟩ ⟨x, hx⟩)
      choose f hf using hsing
      have hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j) :=
        (forall_ncard_mem_le_one_iff_pairwise_disjoint P).mp hP.2.2.2
      have hfinj : Function.Injective f := fun i j hij ↦ by
        by_contra hne
        have hmem_i : f i ∈ P i := by rw [hf i]; exact Set.mem_singleton _
        have hmem_j : f i ∈ P j := by rw [hf j, hij]; exact Set.mem_singleton _
        exact Set.disjoint_left.mp (hdisj hne) hmem_i hmem_j
      let S : Set V := Set.range f
      have hSne : S.Nonempty := ⟨f ⟨0, hP.1⟩, ⟨⟨0, hP.1⟩, rfl⟩⟩
      have hS_ncard : S.ncard = p := by
        have himg : f '' Set.univ = S := Set.image_univ
        rw [← himg, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_fin]
      have hiso : G.ballQuotient P ≃g G.induce S :=
        { toEquiv := Equiv.ofInjective f hfinj
          map_rel_iff' := by
            intro i j
            simp only [induce_adj, ballQuotient_adj]
            refine ⟨fun h ↦ ?_, fun ⟨hij, x, hx, y, hy, hor⟩ ↦ ?_⟩
            · exact ⟨fun heq ↦ h.ne (congrArg f heq), f i, by simp [hf i], f j, by simp [hf j],
                .inr h⟩
            · rw [hf i, Set.mem_singleton_iff] at hx
              rw [hf j, Set.mem_singleton_iff] at hy
              subst hx hy
              rcases hor with heq | hadj
              · exact (hij (hfinj heq)).elim
              · exact hadj }
      have hedge_eq : (G.ballQuotient P).edgeSet.ncard = (G.induce S).edgeSet.ncard :=
        edgeSet_ncard_eq_of_iso hiso
      rw [hedge_eq, ← hS_ncard]
      exact le_csSup hfin_rhs.bddAbove (Set.mem_insert_of_mem 0 ⟨S, hSne, rfl⟩)
  · refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro q (rfl | ⟨S, hSne, rfl⟩)
    · exact G.grad_nonneg 0
    · cases nonempty_fintype S
      let p := Fintype.card S
      have hp1 : 1 ≤ p := Fintype.card_pos_iff.mpr hSne.to_subtype
      let e : Fin p ≃ S := (Fintype.equivFin S).symm
      let P : Fin p → Set V := fun i ↦ {(e i).1}
      have hP : G.IsRCBallFamily 0 1 P := by
        refine ⟨hp1, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
        · let instUnique : Unique (P i) :=
            { default := ⟨(e i).1, Set.mem_singleton _⟩
              uniq := fun x ↦ Subtype.ext x.2 }
          exact ⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩
        · let instUnique : Unique (P i) :=
            { default := ⟨(e i).1, Set.mem_singleton _⟩
              uniq := fun x ↦ Subtype.ext x.2 }
          simp [radius_eq_zero_iff.mpr ⟨inferInstance, inferInstance⟩]
        · rw [forall_ncard_mem_le_one_iff_pairwise_disjoint]
          intro i j hij
          refine Set.disjoint_left.mpr fun v hvi hvj ↦ hij ?_
          rw [Set.mem_singleton_iff] at hvi hvj
          exact e.injective (Subtype.ext (hvi.symm.trans hvj))
      have hiso : G.induce S ≃g G.ballQuotient P :=
        { toEquiv := e.symm
          map_rel_iff' := by
            intro x y
            simp only [ballQuotient_adj, induce_adj, P]
            refine ⟨fun ⟨hne, u, hu, w, hw, hor⟩ ↦ ?_, fun hadj ↦ ?_⟩
            · rw [Set.mem_singleton_iff] at hu hw
              have hux : u = x.1 := by simpa [e] using hu
              have hwy : w = y.1 := by simpa [e] using hw
              subst hux hwy
              rcases hor with heq | hxy
              · exact (hne (congrArg e.symm (Subtype.ext heq))).elim
              · exact hxy
            · refine ⟨fun heq ↦ hadj.ne (congrArg Subtype.val ( e.symm.injective heq)),
                x.1, by simp [e], y.1, by simp [e], .inr hadj⟩ }
      have hedge_eq : (G.induce S).edgeSet.ncard = (G.ballQuotient P).edgeSet.ncard :=
        edgeSet_ncard_eq_of_iso hiso
      have hS_ncard : S.ncard = p := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hedge_eq, hS_ncard]
      exact le_gradWithComplexity_of_isRCBallFamily hP

/-- Every induced subgraph `G.induce S` on a finite carrier satisfies
`((G.induce S).edgeSet.ncard : ℝ) ≤ G.grad 0 * (S.ncard : ℝ)`. -/
theorem induce_edgeSet_ncard_le_mul_grad_zero [Finite V] (G : SimpleGraph V) (S : Set V) :
    ((G.induce S).edgeSet.ncard : ℝ) ≤ G.grad 0 * (S.ncard : ℝ) := by
  by_cases hSne : S.Nonempty
  · have hpos : (0 : ℝ) < (S.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos).mpr hSne)
    have hdiv : ((G.induce S).edgeSet.ncard : ℝ) / (S.ncard : ℝ) ≤ G.grad 0 := by
      rw [G.grad_zero_eq_sSup_induce_density]
      let instFT4 : Fintype V := Fintype.ofFinite _
      have hbdd : BddAbove (insert (0 : ℝ)
          {q : ℝ | ∃ U : Set V, U.Nonempty ∧
            q = ((G.induce U).edgeSet.ncard : ℝ) / (U.ncard : ℝ)}) := by
        refine ⟨(Fintype.card V * Fintype.card V : ℕ), ?_⟩
        rintro q (rfl | ⟨U, hUne, rfl⟩)
        · positivity
        · have hU_pos : (1 : ℝ) ≤ (U.ncard : ℝ) := by
            exact_mod_cast (Set.ncard_pos).mpr hUne
          let instFT5 : Fintype U := Fintype.ofFinite _
          have hm : (G.induce U).edgeSet.ncard ≤ Fintype.card V * Fintype.card V := by
            have hsq := edgeSet_ncard_le_sq (G.induce U)
            have hle : Fintype.card U ≤ Fintype.card V := by
              rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card,
                ← Set.ncard_univ]
              exact Set.ncard_le_ncard (Set.subset_univ U) (Set.toFinite _)
            exact hsq.trans (Nat.mul_le_mul hle hle)
          calc ((G.induce U).edgeSet.ncard : ℝ) / (U.ncard : ℝ)
              ≤ ((G.induce U).edgeSet.ncard : ℝ) / 1 :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hU_pos
            _ = ((G.induce U).edgeSet.ncard : ℝ) := div_one _
            _ ≤ (Fintype.card V * Fintype.card V : ℕ) := by exact_mod_cast hm
      exact le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨S, hSne, rfl⟩)
    exact (div_le_iff₀ hpos).mp hdiv
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
    have hE : IsEmpty (∅ : Set V) := inferInstance
    have hempty : (G.induce (∅ : Set V)).edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ x _ => exact (hE.false x).elim
    simp [hempty]

/-- Hakimi's orientation theorem via `grad 0`: a finite simple graph `G` admits an orientation `D`
with `D.maxInDegree ≤ k` if and only if `G.grad 0 ≤ (k : ℝ)`. -/
theorem exists_isOrientationOf_maxInDegree_le_iff_grad_zero_le [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ D.maxInDegree ≤ k) ↔ G.grad 0 ≤ (k : ℝ) := by
  classical
  refine ⟨fun ⟨D, hD, hdeg⟩ ↦ ?_, fun hk ↦ ?_⟩
  · rw [G.grad_zero_eq_sSup_induce_density]
    refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro q (rfl | ⟨S, hSne, rfl⟩)
    · positivity
    · have hpos : (0 : ℝ) < (S.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos).mpr hSne)
      rw [div_le_iff₀ hpos]
      have horient : ∀ e : (G.induce S).edgeSet,
          ∃ uv : S × S, D.Adj uv.1.1 uv.2.1 ∧ e.1 = s(uv.1, uv.2) := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at he
          have hxyG : G.Adj x.1 y.1 := he
          rcases hD.adj_or_adj_of_adj hxyG with hxyD | hyxD
          · exact ⟨(x, y), hxyD, rfl⟩
          · exact ⟨(y, x), hyxD, Sym2.eq_swap⟩
      choose φ hφAdj hφEq using horient
      let f : (G.induce S).edgeSet → Σ v : S, D.inNeighborSet v.1 := fun e ↦
        ⟨(φ e).2, ⟨(φ e).1.1, Digraph.mem_inNeighborSet_iff.mpr (hφAdj e)⟩⟩
      have hfinj : Function.Injective f := by
        intro e₁ e₂ heq
        have h2 : (φ e₁).2 = (φ e₂).2 := congrArg Sigma.fst heq
        have h1_val : (φ e₁).1.1 = (φ e₂).1.1 :=
          congrArg (fun z : Σ v : S, D.inNeighborSet v.1 ↦ z.2.1) heq
        have h1 : (φ e₁).1 = (φ e₂).1 := Subtype.ext h1_val
        apply Subtype.ext
        rw [hφEq e₁, hφEq e₂, h1, h2]
      let instFT6 : Fintype S := Fintype.ofFinite _
      let instFT7 : Fintype (G.induce S).edgeSet := Fintype.ofFinite _
      have hcard_le : (G.induce S).edgeSet.ncard ≤ k * S.ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
          ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        calc Fintype.card (G.induce S).edgeSet
            ≤ Fintype.card (Σ v : S, D.inNeighborSet v.1) :=
              Fintype.card_le_of_injective f hfinj
          _ = ∑ v : S, Fintype.card (D.inNeighborSet v.1) := Fintype.card_sigma
          _ ≤ ∑ _v : S, k := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hin : Fintype.card (D.inNeighborSet v.1) = D.inDegree v.1 := by
                rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, D.inDegree_eq_ncard]
              rw [hin]
              exact (D.inDegree_le_maxInDegree v.1).trans hdeg
          _ = k * Fintype.card S := by simp [Nat.mul_comm]
      exact_mod_cast hcard_le
  · cases nonempty_fintype G.edgeSet
    let t : G.edgeSet → Finset (V × Fin k) := fun e ↦
      Finset.univ.filter fun vj ↦ vj.1 ∈ e.1
    have hHall : ∀ s : Finset G.edgeSet, s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases hs : s.Nonempty
      · let U : Set V := {v : V | ∃ e ∈ s, v ∈ e.1}
        have h_inj_ind : ∃ g : s → (G.induce U).edgeSet, Function.Injective g := by
          let g : s → (G.induce U).edgeSet := fun e ↦ by
            let x : V := (Quot.out e.1.1).1
            let y : V := (Quot.out e.1.1).2
            have hmk : s(x, y) = e.1.1 := Quot.out_eq e.1.1
            have hxU : x ∈ U := ⟨e.1, e.2, hmk ▸ Sym2.mem_mk_left x y⟩
            have hyU : y ∈ U := ⟨e.1, e.2, hmk ▸ Sym2.mem_mk_right x y⟩
            have hadj : G.Adj x y := (G.mem_edgeSet).mp (hmk.symm ▸ e.1.2)
            exact ⟨s(⟨x, hxU⟩, ⟨y, hyU⟩), (G.induce U).mem_edgeSet.mpr hadj⟩
          refine ⟨g, fun e₁ e₂ hge ↦ ?_⟩
          have hval := congrArg (fun z : (G.induce U).edgeSet ↦ Sym2.map Subtype.val z.1) hge
          change s((Quot.out e₁.1.1).1, (Quot.out e₁.1.1).2) =
            s((Quot.out e₂.1.1).1, (Quot.out e₂.1.1).2) at hval
          have hmk₁ : s((Quot.out e₁.1.1).1, (Quot.out e₁.1.1).2) = e₁.1.1 := Quot.out_eq e₁.1.1
          have hmk₂ : s((Quot.out e₂.1.1).1, (Quot.out e₂.1.1).2) = e₂.1.1 := Quot.out_eq e₂.1.1
          rw [hmk₁, hmk₂] at hval
          exact Subtype.ext (Subtype.ext hval)
        obtain ⟨g, hginj⟩ := h_inj_ind
        let instFT8 : Fintype (G.induce U).edgeSet := Fintype.ofFinite _
        have hs_le_ind : s.card ≤ (G.induce U).edgeSet.ncard := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_coe]
          exact Fintype.card_le_of_injective g hginj
        have hind_real : ((G.induce U).edgeSet.ncard : ℝ) ≤ (k : ℝ) * (U.ncard : ℝ) :=
          (G.induce_edgeSet_ncard_le_mul_grad_zero U).trans
            (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
        have hind_nat : (G.induce U).edgeSet.ncard ≤ k * U.ncard := by exact_mod_cast hind_real
        have hbiU : (s.biUnion t).card = U.ncard * k := by
          have heq : s.biUnion t = (Finset.univ.filter fun v : V ↦ v ∈ U) ×ˢ Finset.univ := by
            ext ⟨v, j⟩
            simp [t, U]
          rw [heq, Finset.card_product, Finset.card_fin]
          congr 1
          have hcoe : ((Finset.univ.filter fun v : V ↦ v ∈ U) : Set V) = U := by ext v; simp
          rw [← Set.ncard_coe_finset, hcoe]
        rw [hbiU, Nat.mul_comm]
        exact hs_le_ind.trans hind_nat
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty]
        exact Nat.zero_le _
    obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    have hφ_end : ∀ e : G.edgeSet, (φ e).1 ∈ e.1 := fun e ↦
      (Finset.mem_filter.mp (hφ_mem e)).2
    let D : Digraph V :=
      ⟨fun u v ↦ ∃ h : G.Adj u v, (φ ⟨s(u, v), G.mem_edgeSet.mpr h⟩).1 = v⟩
    have hDOrient : D.IsOrientationOf G := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext u v
        simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
        rintro ⟨huv, hv⟩ ⟨hvu, hu⟩
        have heq_edge : (⟨s(u, v), G.mem_edgeSet.mpr huv⟩ : G.edgeSet) =
            ⟨s(v, u), G.mem_edgeSet.mpr hvu⟩ := Subtype.ext Sym2.eq_swap
        rw [heq_edge] at hv
        exact huv.ne (hu.symm.trans hv)
      · ext u v
        simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
        refine ⟨?_, fun huv ↦ ?_⟩
        · rintro (⟨huv, _⟩ | ⟨hvu, _⟩)
          · exact huv
          · exact hvu.symm
        · have hmem := hφ_end ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
          rcases Sym2.mem_iff.mp hmem with h_eq | h_eq
          · right
            refine ⟨huv.symm, ?_⟩
            have heq_edge : (⟨s(v, u), G.mem_edgeSet.mpr huv.symm⟩ : G.edgeSet) =
                ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := Subtype.ext Sym2.eq_swap
            rw [heq_edge]
            exact h_eq
          · exact .inl ⟨huv, h_eq⟩
    refine ⟨D, hDOrient, Digraph.maxInDegree_le_iff.mpr fun v ↦ ?_⟩
    rw [D.inDegree_eq_ncard]
    let g_in : D.inNeighborSet v → Fin k := fun u ↦ by
      have hadj : D.Adj u.1 v := Digraph.mem_inNeighborSet_iff.mp u.2
      exact (φ ⟨s(u.1, v), G.mem_edgeSet.mpr hadj.choose⟩).2
    have hgin_inj : Function.Injective g_in := by
      intro u₁ u₂ heq
      have hadj₁ : D.Adj u₁.1 v := Digraph.mem_inNeighborSet_iff.mp u₁.2
      have hadj₂ : D.Adj u₂.1 v := Digraph.mem_inNeighborSet_iff.mp u₂.2
      obtain ⟨huv₁, hfst₁⟩ := hadj₁
      obtain ⟨huv₂, hfst₂⟩ := hadj₂
      have hpair : φ ⟨s(u₁.1, v), G.mem_edgeSet.mpr huv₁⟩ =
          φ ⟨s(u₂.1, v), G.mem_edgeSet.mpr huv₂⟩ :=
        Prod.ext (hfst₁.trans hfst₂.symm) heq
      have hedge := congrArg Subtype.val (hφ_inj hpair)
      rcases Sym2.eq_iff.mp hedge with ⟨h12, _⟩ | ⟨h1v, _⟩
      · exact Subtype.ext h12
      · exact (huv₁.ne h1v).elim
    let instFT9 : Fintype (D.inNeighborSet v) := Fintype.ofFinite _
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective g_in hgin_inj).trans (by simp)

/-- Every finite simple graph `G` is `⌊2 * G.grad 0⌋₊`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_natFloor_two_mul_grad_zero [Finite V] (G : SimpleGraph V) :
    G.IsSubgraphDegenerate ⌊2 * G.grad 0⌋₊ := by
  classical
  let instFT10 : Fintype V := Fintype.ofFinite _
  rw [isSubgraphDegenerate_iff_forall_induce]
  intro S hSne
  let H := G.induce (S : Set V)
  by_contra! hall
  have hsum_deg : (⌊2 * G.grad 0⌋₊ + 1) * Fintype.card (S : Set V) ≤
      ∑ v : (S : Set V), H.degree v := by
    calc (⌊2 * G.grad 0⌋₊ + 1) * Fintype.card (S : Set V)
        = ∑ _v : (S : Set V), (⌊2 * G.grad 0⌋₊ + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ v : (S : Set V), H.degree v := Finset.sum_le_sum fun v _ ↦ hall v
  have hhand : ∑ v : (S : Set V), H.degree v = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hedge_ncard : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
  have hcard_S : Fintype.card (S : Set V) = (S : Set V).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hpos_S : 0 < (S : Set V).ncard := (Set.ncard_pos).mpr hSne
  rw [hcard_S] at hsum_deg
  have hineq_nat : (⌊2 * G.grad 0⌋₊ + 1) * (S : Set V).ncard ≤ 2 * H.edgeSet.ncard := by
    omega
  have hineq_real : ((⌊2 * G.grad 0⌋₊ + 1 : ℕ) : ℝ) * ((S : Set V).ncard : ℝ) ≤
      2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hineq_nat
  have hgrad_le : 2 * (H.edgeSet.ncard : ℝ) ≤ 2 * G.grad 0 * ((S : Set V).ncard : ℝ) := by
    have h1 := G.induce_edgeSet_ncard_le_mul_grad_zero (S : Set V)
    linarith
  have hpos_real : (0 : ℝ) < ((S : Set V).ncard : ℝ) := Nat.cast_pos.mpr hpos_S
  have hlt_floor : 2 * G.grad 0 < ((⌊2 * G.grad 0⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (2 * G.grad 0)
  nlinarith

/-- Every finite simple graph `G` is `(⌊2 * G.grad 0⌋₊ + 1)`-colorable. -/
theorem colorable_natFloor_two_mul_grad_zero_add_one [Finite V] (G : SimpleGraph V) :
    G.Colorable (⌊2 * G.grad 0⌋₊ + 1) := by
  obtain ⟨_, hord⟩ := G.isSubgraphDegenerate_natFloor_two_mul_grad_zero.isDegenerate
  exact hord.colorable

end RankZeroAndOrientations

end SimpleGraph
