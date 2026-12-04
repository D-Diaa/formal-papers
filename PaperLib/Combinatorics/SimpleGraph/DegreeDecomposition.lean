module

public import PaperLib.Combinatorics.SimpleGraph.QuorumColoring.KIndependent
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Lovász's Degree-Decomposition Theorem and Defective Chromatic Bounds

This module develops heterogeneous degree decompositions of simple graphs (`SimpleGraph V`),
Lovász's 1966 degree-decomposition theorem via integer potential minimization, equivalences between
degree decompositions, $d$-improper colorings, and degree-bounded $(d + 1)$-independent ($d$-sparse)
color classes, finite attainment of the $d$-defective chromatic number $\chi_d(G)$, general upper
and lower bounds on $\chi_d(G)$, exact evaluation on complete graphs, and concrete sharpness
witnesses on $K_4$.

## Main declarations

- `SimpleGraph.IsDegreeDecomposition`, `SimpleGraph.isDegreeDecomposition_const_iff`,
  `SimpleGraph.isDegreeDecomposition_iff_forall_isDegKIndepSet`,
  `SimpleGraph.isDegreeDecomposition_iff_forall_maxDegree_induce_le`
- `SimpleGraph.exists_isDegreeDecomposition_of_maxDegree_lt`,
  `SimpleGraph.exists_isDegreeDecomposition_of_int_le`,
  `SimpleGraph.exists_finset_partition_maxDegree_induce_le`
- `SimpleGraph.isDegKIndepSet_succ_iff_maxDegree_induce_le`,
  `SimpleGraph.isImproperColoring_iff_forall_isDegKIndepSet`,
  `SimpleGraph.improperColorable_iff_exists_isDegKIndepSet_partition`,
  `SimpleGraph.improperColorable_toNat_improperChromaticNumber`,
  `SimpleGraph.improperChromaticNumber_ne_top`,
  `SimpleGraph.coe_toNat_improperChromaticNumber`,
  `SimpleGraph.toNat_improperChromaticNumber_le_iff`,
  `SimpleGraph.le_toNat_improperChromaticNumber_iff`,
  `SimpleGraph.improperChromaticNumber_eq_zero_iff`,
  `SimpleGraph.toNat_improperChromaticNumber_eq_zero_iff`
- `SimpleGraph.improperChromaticNumber_le_div`,
  `SimpleGraph.toNat_improperChromaticNumber_le_ceil`,
  `SimpleGraph.chromaticNumber_le_improperChromaticNumber_mul`,
  `SimpleGraph.ceil_chromaticNumber_div_le_improperChromaticNumber`,
  `SimpleGraph.card_le_toNat_improperChromaticNumber_mul_degKIndepNum`,
  `SimpleGraph.div_degKIndepNum_le_toNat_improperChromaticNumber`,
  `SimpleGraph.improperChromaticNumber_induce_le`,
  `SimpleGraph.improperChromaticNumber_le_add_induce`,
  `SimpleGraph.toNat_improperChromaticNumber_le_add_induce`,
  `SimpleGraph.improperChromaticNumber_top`,
  `SimpleGraph.toNat_improperChromaticNumber_top_eq_ceil`
- `SimpleGraph.isDegreeDecomposition_top_fin_four_zero_two`,
  `SimpleGraph.exists_isDegreeDecomposition_top_fin_four_zero_two`,
  `SimpleGraph.not_exists_isDegreeDecomposition_top_fin_four_zero_one`,
  `SimpleGraph.improperChromaticNumber_top_fin_four`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### Heterogeneous degree decompositions and Lovász's theorem -/

section DegreeDecomposition

variable {V W α : Type*}

/-- A map `c : V → α` is a *heterogeneous degree decomposition* of `G` with degree-bound profile
`k : α → ℕ` if every monochromatic neighborhood `G.monoNeighborSet c v` is finite of cardinality at
most `k (c v)`. -/
def IsDegreeDecomposition (G : SimpleGraph V) (k : α → ℕ) (c : V → α) : Prop :=
  ∀ v : V, (G.monoNeighborSet c v).Finite ∧ (G.monoNeighborSet c v).ncard ≤ k (c v)

/-- Definitional expansion of `SimpleGraph.IsDegreeDecomposition`. -/
lemma isDegreeDecomposition_def (G : SimpleGraph V) (k : α → ℕ) (c : V → α) :
    G.IsDegreeDecomposition k c ↔
      ∀ v : V, (G.monoNeighborSet c v).Finite ∧ (G.monoNeighborSet c v).ncard ≤ k (c v) :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsDegreeDecomposition`. -/
@[simp, grind =] theorem isDegreeDecomposition_iff {G : SimpleGraph V} {k : α → ℕ} {c : V → α} :
    G.IsDegreeDecomposition k c ↔
      ∀ v : V, (G.monoNeighborSet c v).Finite ∧ (G.monoNeighborSet c v).ncard ≤ k (c v) :=
  Iff.rfl

/-- Every vertex map is a degree decomposition of the edgeless graph `⊥` for any profile `k`. -/
theorem bot_isDegreeDecomposition (k : α → ℕ) (c : V → α) :
    (⊥ : SimpleGraph V).IsDegreeDecomposition k c := by simp

/-- Pointwise relaxation of the degree-bound profile (`k₁ a ≤ k₂ a`) preserves degree
decompositions. -/
theorem IsDegreeDecomposition.mono_bound {G : SimpleGraph V} {k₁ k₂ : α → ℕ} {c : V → α}
    (hc : G.IsDegreeDecomposition k₁ c) (hk : ∀ a : α, k₁ a ≤ k₂ a) :
    G.IsDegreeDecomposition k₂ c :=
  fun v ↦ ⟨(hc v).1, (hc v).2.trans (hk (c v))⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves degree decompositions. -/
theorem IsDegreeDecomposition.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {k : α → ℕ}
    {c : V → α} (hc : G₂.IsDegreeDecomposition k c) : G₁.IsDegreeDecomposition k c := fun v ↦
  have hsub : G₁.monoNeighborSet c v ⊆ G₂.monoNeighborSet c v := fun _ hw ↦
    mem_monoNeighborSet_iff.mpr ⟨hG (mem_monoNeighborSet_iff.mp hw).1,
      (mem_monoNeighborSet_iff.mp hw).2⟩
  ⟨(hc v).1.subset hsub, (Set.ncard_le_ncard hsub (hc v).1).trans (hc v).2⟩

/-- Graph isomorphisms preserve and reflect degree decompositions under precomposition. -/
theorem Iso.isDegreeDecomposition_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {k : α → ℕ} {c' : W → α} :
    G.IsDegreeDecomposition k (c' ∘ φ) ↔ G'.IsDegreeDecomposition k c' := by
  rw [isDegreeDecomposition_def, isDegreeDecomposition_def]
  refine ⟨fun h y ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective y
    rw [← φ.image_monoNeighborSet c' v, Set.ncard_image_of_injective _ φ.injective]
    exact ⟨(h v).1.image φ, (h v).2⟩
  · have hy := h (φ v)
    rw [← φ.image_monoNeighborSet c' v, Set.ncard_image_of_injective _ φ.injective] at hy
    exact ⟨(Set.finite_image_iff φ.injective.injOn).mp hy.1, hy.2⟩

/-- On finite `V`, `G.IsDegreeDecomposition k c ↔ ∀ v, (G.monoNeighborSet c v).ncard ≤ k (c v)`. -/
theorem isDegreeDecomposition_iff_ncard_le [Finite V] {G : SimpleGraph V} {k : α → ℕ}
    {c : V → α} :
    G.IsDegreeDecomposition k c ↔ ∀ v : V, (G.monoNeighborSet c v).ncard ≤ k (c v) := by
  simp [Set.toFinite]

/-- A degree decomposition with constant degree bound `d` is precisely a `d`-improper coloring. -/
theorem isDegreeDecomposition_const_iff {G : SimpleGraph V} {d : ℕ} {c : V → α} :
    G.IsDegreeDecomposition (fun _ : α ↦ d) c ↔ G.IsImproperColoring d c := by
  rw [isDegreeDecomposition_def, isImproperColoring_def]

/-- On arbitrary (possibly infinite) `V` and `α`, `c : V → α` is a degree decomposition with
profile `k` if and only if every color fiber `{v : V | c v = a}` is `(k a + 1)`-independent in
`G`. -/
theorem isDegreeDecomposition_iff_forall_isDegKIndepSet {G : SimpleGraph V} {k : α → ℕ}
    {c : V → α} :
    G.IsDegreeDecomposition k c ↔ ∀ a : α, IsDegKIndepSet G (k a + 1) {v : V | c v = a} := by
  rw [isDegreeDecomposition_def]
  have hset : ∀ v : V, G.neighborSet v ∩ {w : V | c w = c v} = G.monoNeighborSet c v := fun v ↦ by
    ext w; simp
  refine ⟨fun hc a ↦ (isDegKIndepSet_succ_iff G (k a) _).mpr fun v hv ↦ ?_, fun h v ↦ ?_⟩
  · have hv' : c v = a := hv
    subst hv'
    rw [hset v, ← (hc v).1.cast_ncard_eq, Nat.cast_le]
    exact (hc v).2
  · have hle := (isDegKIndepSet_succ_iff G (k (c v)) _).mp (h (c v)) v rfl
    rw [hset v] at hle
    have hfin : (G.monoNeighborSet c v).Finite :=
      Set.encard_lt_top_iff.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
    rw [← hfin.cast_ncard_eq, Nat.cast_le] at hle
    exact ⟨hfin, hle⟩

/-- For any finite subset `S : Set V`, `S` is `(d + 1)`-independent in `G` if and only if the
induced subgraph `G.induce S` has maximum degree at most `d`. -/
theorem isDegKIndepSet_succ_iff_maxDegree_induce_le {G : SimpleGraph V} {d : ℕ} {S : Set V}
    [Fintype S] [DecidableRel (G.induce S).Adj] :
    IsDegKIndepSet G (d + 1) S ↔ (G.induce S).maxDegree ≤ d := by
  have hdeg : ∀ u : S, (G.induce S).degree u = (G.neighborSet u.1 ∩ S).ncard := fun u ↦ by
    have himg : Subtype.val '' (G.induce S).neighborSet u = G.neighborSet u.1 ∩ S := by
      ext w
      simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, Set.mem_inter_iff]
      exact ⟨fun ⟨_, hw, hadj, rfl⟩ ↦ ⟨hadj, hw⟩, fun ⟨hadj, hw⟩ ↦ ⟨w, hw, hadj, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
      ← (G.induce S).card_neighborFinset_eq_degree u, ← Set.ncard_coe_finset, coe_neighborFinset]
  rw [isDegKIndepSet_iff_ncard_of_finite G (d + 1) S.toFinite]
  refine ⟨fun h ↦ (G.induce S).maxDegree_le_of_forall_degree_le d fun u ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [hdeg u]; exact Nat.lt_succ_iff.mp (h u.1 u.2)
  · have hu := ((G.induce S).degree_le_maxDegree ⟨v, hv⟩).trans h
    rw [hdeg ⟨v, hv⟩] at hu
    exact Nat.lt_succ_iff.mpr hu

/-- On finite `V`, `c : V → α` is a degree decomposition with profile `k` if and only if every
color fiber `{v : V | c v = a}` induces a subgraph of maximum degree at most `k a`. -/
theorem isDegreeDecomposition_iff_forall_maxDegree_induce_le [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : α → ℕ} {c : V → α} :
    G.IsDegreeDecomposition k c ↔ ∀ a : α, (G.induce {v : V | c v = a}).maxDegree ≤ k a := by
  rw [isDegreeDecomposition_iff_forall_isDegKIndepSet]
  exact forall_congr' fun _ ↦ isDegKIndepSet_succ_iff_maxDegree_induce_le

private lemma orderedMonoSum_split_fin [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → α) (v : V) :
    (∑ u : V, #((G.neighborFinset u).filter fun w ↦ f w = f u)) =
      (∑ u ∈ Finset.univ.erase v, #(((G.neighborFinset u).erase v).filter fun w ↦ f w = f u)) +
        2 * #((G.neighborFinset v).filter fun w ↦ f w = f v) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hsplit : ∀ u ∈ Finset.univ.erase v, #((G.neighborFinset u).filter fun w ↦ f w = f u) =
      #(((G.neighborFinset u).erase v).filter fun w ↦ f w = f u) +
        if v ∈ G.neighborFinset u ∧ f v = f u then 1 else 0 := fun u _ ↦ by
    rw [Finset.filter_erase]; split_ifs with hv'
    · exact (Finset.card_erase_add_one (Finset.mem_filter.mpr hv')).symm
    · rw [Finset.erase_eq_of_notMem (by simpa using hv'), add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.card_filter]
  have hfilt : (Finset.univ.erase v).filter (fun u ↦ v ∈ G.neighborFinset u ∧ f v = f u) =
      (G.neighborFinset v).filter fun u ↦ f u = f v := by
    ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset]
    exact ⟨fun ⟨_, hadj, hfeq⟩ ↦ ⟨hadj.symm, hfeq.symm⟩,
      fun ⟨hadj, hfeq⟩ ↦ ⟨hadj.ne.symm, hadj.symm, hfeq.symm⟩⟩
  rw [hfilt]; omega

/-- **Lovász's heterogeneous degree-decomposition theorem (1966).** On a finite simple graph `G`,
if `G.maxDegree + 1 ≤ ∑ i : Fin m, (k i + 1)`, then `G` admits a degree decomposition
`c : V → Fin m` with degree-bound profile `k`. -/
theorem exists_isDegreeDecomposition_of_maxDegree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {k : Fin m → ℕ}
    (hdeg : G.maxDegree + 1 ≤ ∑ i : Fin m, (k i + 1)) :
    ∃ c : V → Fin m, G.IsDegreeDecomposition k c := by
  classical
  have hm : 0 < m := by
    by_contra! hm0
    obtain rfl : m = 0 := Nat.le_zero.mp hm0
    simp at hdeg
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let Ψ : (V → Fin m) → ℤ := fun c ↦
    (∑ u : V, (#((G.neighborFinset u).filter fun w ↦ c w = c u) : ℤ)) -
      2 * ∑ u : V, (k (c u) : ℤ)
  obtain ⟨c₀, -, hmin⟩ :=
    (Finset.univ : Finset (V → Fin m)).exists_min_image Ψ Finset.univ_nonempty
  refine ⟨c₀, isDegreeDecomposition_iff_ncard_le.mpr fun v ↦ ?_⟩
  have hset : G.monoNeighborSet c₀ v =
      (((G.neighborFinset v).filter fun w ↦ c₀ w = c₀ v : Finset V) : Set V) := by
    ext w; simp [mem_neighborFinset]
  rw [hset, Set.ncard_coe_finset]
  by_contra! hlt
  have hsplitΨ : ∀ c : V → Fin m, Ψ c =
      ((∑ u ∈ Finset.univ.erase v,
          (#(((G.neighborFinset u).erase v).filter fun w ↦ c w = c u) : ℤ)) -
        2 * ∑ u ∈ Finset.univ.erase v, (k (c u) : ℤ)) +
      2 * ((#((G.neighborFinset v).filter fun w ↦ c w = c v) : ℤ) - (k (c v) : ℤ)) := fun c ↦ by
    have h1 : (∑ u : V, (#((G.neighborFinset u).filter fun w ↦ c w = c u) : ℤ)) =
        (∑ u ∈ Finset.univ.erase v,
          (#(((G.neighborFinset u).erase v).filter fun w ↦ c w = c u) : ℤ)) +
          2 * (#((G.neighborFinset v).filter fun w ↦ c w = c v) : ℤ) := by
      exact_mod_cast orderedMonoSum_split_fin G c v
    have h2 : (∑ u : V, (k (c u) : ℤ)) =
        (k (c v) : ℤ) + ∑ u ∈ Finset.univ.erase v, (k (c u) : ℤ) :=
      (Finset.add_sum_erase Finset.univ (fun u ↦ (k (c u) : ℤ)) (Finset.mem_univ v)).symm
    dsimp only [Ψ]
    rw [h1, h2]
    omega
  have hle_i : ∀ i : Fin m, k i + 1 ≤ #((G.neighborFinset v).filter fun w ↦ c₀ w = i) := fun i ↦ by
    let c' : V → Fin m := Function.update c₀ v i
    have hR₁ : (∑ u ∈ Finset.univ.erase v,
          (#(((G.neighborFinset u).erase v).filter fun w ↦ c' w = c' u) : ℤ)) =
        ∑ u ∈ Finset.univ.erase v,
          (#(((G.neighborFinset u).erase v).filter fun w ↦ c₀ w = c₀ u) : ℤ) :=
      Finset.sum_congr rfl fun u hu ↦ congrArg Nat.cast <| congrArg Finset.card <|
        Finset.filter_congr fun w hw ↦ by
          simp [c', (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hw).1]
    have hR₂ : (∑ u ∈ Finset.univ.erase v, (k (c' u) : ℤ)) =
        ∑ u ∈ Finset.univ.erase v, (k (c₀ u) : ℤ) :=
      Finset.sum_congr rfl fun u hu ↦ by simp [c', (Finset.mem_erase.mp hu).1]
    have hv' : ((G.neighborFinset v).filter fun w ↦ c' w = c' v) =
        (G.neighborFinset v).filter fun w ↦ c₀ w = i := Finset.filter_congr fun w hw ↦ by
      simp [c', (G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm]
    have hcv : c' v = i := Function.update_self v i c₀
    have hle := hmin c' (Finset.mem_univ c')
    rw [hsplitΨ c₀, hsplitΨ c', hR₁, hR₂, hv', hcv] at hle
    omega
  have hsum : (∑ i : Fin m, (k i + 1)) ≤ G.maxDegree := calc
    (∑ i : Fin m, (k i + 1))
        ≤ ∑ i : Fin m, #((G.neighborFinset v).filter fun w ↦ c₀ w = i) :=
      Finset.sum_le_sum fun i _ ↦ hle_i i
    _ = #(G.neighborFinset v) :=
      (Finset.card_eq_sum_card_fiberwise fun w _ ↦ Finset.mem_univ (c₀ w)).symm
    _ ≤ G.maxDegree := (G.card_neighborFinset_eq_degree v).trans_le (G.degree_le_maxDegree v)
  omega

/-- Integer-subtracted form of Lovász's heterogeneous degree-decomposition theorem: if
`(G.maxDegree : ℤ) ≤ (∑ i : Fin m, ((k i : ℤ) + 1)) - 1`, then `G` admits a degree decomposition
`c : V → Fin m` with profile `k`. -/
theorem exists_isDegreeDecomposition_of_int_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {k : Fin m → ℕ}
    (hdeg : (G.maxDegree : ℤ) ≤ (∑ i : Fin m, ((k i : ℤ) + 1)) - 1) :
    ∃ c : V → Fin m, G.IsDegreeDecomposition k c := by
  refine exists_isDegreeDecomposition_of_maxDegree_lt ?_
  have hsum : (∑ i : Fin m, ((k i : ℤ) + 1)) = ((∑ i : Fin m, (k i + 1) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hsum] at hdeg
  omega

/-- Partition form of Lovász's heterogeneous degree-decomposition theorem: under
`(G.maxDegree : ℤ) ≤ (∑ i : Fin m, ((k i : ℤ) + 1)) - 1`, `Finset.univ` partitions into `m`
pairwise disjoint finsets `P i` whose induced subgraphs satisfy
`(G.induce (P i : Set V)).maxDegree ≤ k i`. -/
theorem exists_finset_partition_maxDegree_induce_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {k : Fin m → ℕ}
    (hdeg : (G.maxDegree : ℤ) ≤ (∑ i : Fin m, ((k i : ℤ) + 1)) - 1) :
    ∃ P : Fin m → Finset V,
      ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P ∧
      Finset.univ.biUnion P = Finset.univ ∧
      ∀ i : Fin m, (G.induce (P i : Set V)).maxDegree ≤ k i := by
  obtain ⟨c, hc⟩ := exists_isDegreeDecomposition_of_int_le hdeg
  let P : Fin m → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ c v = i
  refine ⟨P, fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun _ _ hi hj ↦ hij (hi.symm.trans hj),
    by ext v; simp [P], fun i ↦ isDegKIndepSet_succ_iff_maxDegree_induce_le.mp ?_⟩
  have hcoe : (P i : Set V) = {v : V | c v = i} := by ext v; simp [P]
  rw [hcoe]
  exact isDegreeDecomposition_iff_forall_isDegKIndepSet.mp hc i

end DegreeDecomposition

/-! ### Sparse-set bridges and finite `improperChromaticNumber` API -/

section SparseBridgeAndFiniteAPI

variable {V α : Type*}

/-- On arbitrary `V` and `α`, `c : V → α` is a `d`-improper coloring of `G` if and only if every
color fiber `{v : V | c v = a}` is `(d + 1)`-independent in `G`. -/
theorem isImproperColoring_iff_forall_isDegKIndepSet {G : SimpleGraph V} {d : ℕ} {c : V → α} :
    G.IsImproperColoring d c ↔ ∀ a : α, IsDegKIndepSet G (d + 1) {v : V | c v = a} := by
  rw [← isDegreeDecomposition_const_iff, isDegreeDecomposition_iff_forall_isDegKIndepSet]

/-- `G` is `k`-colorable with defect `d` if and only if `V` is covered by `k` pairwise disjoint
`(d + 1)`-independent subsets. -/
theorem improperColorable_iff_exists_isDegKIndepSet_partition {G : SimpleGraph V} {d k : ℕ} :
    G.ImproperColorable d k ↔
      ∃ P : Fin k → Set V,
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = Set.univ ∧
        ∀ i : Fin k, IsDegKIndepSet G (d + 1) (P i) := by
  rw [improperColorable_def]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ {v : V | c v = i},
      fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj),
      by ext v; simp, isImproperColoring_iff_forall_isDegKIndepSet.mp hc⟩,
    fun ⟨P, hdisj, hcov, hdeg⟩ ↦ ?_⟩
  choose c hc using fun v : V ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
  refine ⟨c, isImproperColoring_iff_forall_isDegKIndepSet.mpr fun i ↦ ?_⟩
  have hset : {v : V | c v = i} = P i := by
    ext v
    exact ⟨fun hv ↦ hv ▸ hc v, fun hv ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hdisj (c v) i hne) (hc v) hv⟩
  rw [hset]; exact hdeg i

/-- Every finite graph `G` is `(Nat.card V)`-colorable with any defect `d`. -/
theorem improperColorable_natCard [Finite V] (G : SimpleGraph V) (d : ℕ) :
    G.ImproperColorable d (Nat.card V) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  refine ⟨e, isImproperColoring_def G d e |>.mpr fun v ↦ ?_⟩
  have hemp : G.monoNeighborSet e v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hw ↦ G.ne_of_adj (mem_monoNeighborSet_iff.mp hw).1
      (e.injective (mem_monoNeighborSet_iff.mp hw).2).symm
  rw [hemp]; exact ⟨Set.finite_empty, by simp⟩

/-- On finite `V`, the `d`-defective chromatic number `G.improperChromaticNumber d` is finite
(not `⊤`). -/
theorem improperChromaticNumber_ne_top [Finite V] (G : SimpleGraph V) (d : ℕ) :
    G.improperChromaticNumber d ≠ ⊤ :=
  (lt_of_le_of_lt
    (improperChromaticNumber_le_iff_improperColorable.mpr (G.improperColorable_natCard d))
    (ENat.natCast_lt_top _)).ne

/-- On finite `V`, casting `(G.improperChromaticNumber d).toNat` back to `ℕ∞` recovers
`G.improperChromaticNumber d`. -/
theorem coe_toNat_improperChromaticNumber [Finite V] (G : SimpleGraph V) (d : ℕ) :
    ((G.improperChromaticNumber d).toNat : ℕ∞) = G.improperChromaticNumber d :=
  ENat.natCast_toNat (G.improperChromaticNumber_ne_top d)

/-- Every finite graph `G` attains its `d`-defective chromatic number: `G` is
`(G.improperChromaticNumber d).toNat`-colorable with defect `d`. -/
theorem improperColorable_toNat_improperChromaticNumber [Finite V] (G : SimpleGraph V) (d : ℕ) :
    G.ImproperColorable d (G.improperChromaticNumber d).toNat :=
  improperChromaticNumber_le_iff_improperColorable.mp
    (G.coe_toNat_improperChromaticNumber d).symm.le

/-- On finite `V`, `(G.improperChromaticNumber d).toNat ≤ n` holds if and only if
`G.ImproperColorable d n`. -/
theorem toNat_improperChromaticNumber_le_iff [Finite V] {G : SimpleGraph V} {d n : ℕ} :
    (G.improperChromaticNumber d).toNat ≤ n ↔ G.ImproperColorable d n := by
  rw [← Nat.cast_le (α := ℕ∞), G.coe_toNat_improperChromaticNumber d,
    improperChromaticNumber_le_iff_improperColorable]

/-- On finite `V`, `n ≤ (G.improperChromaticNumber d).toNat` holds if and only if `n ≤ m` for all
`m` with `G.ImproperColorable d m`. -/
theorem le_toNat_improperChromaticNumber_iff [Finite V] {G : SimpleGraph V} {d n : ℕ} :
    n ≤ (G.improperChromaticNumber d).toNat ↔ ∀ m, G.ImproperColorable d m → n ≤ m :=
  ⟨fun hn _ hm ↦ hn.trans (toNat_improperChromaticNumber_le_iff.mpr hm),
    fun h ↦ h _ (G.improperColorable_toNat_improperChromaticNumber d)⟩

private lemma improperColorable_zero_right_iff {G : SimpleGraph V} {d : ℕ} :
    G.ImproperColorable d 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c,
    fun _ ↦ ⟨isEmptyElim, (isImproperColoring_def G d _).mpr isEmptyElim⟩⟩

/-- `G.improperChromaticNumber d = 0` holds if and only if `V` is empty. -/
@[simp] theorem improperChromaticNumber_eq_zero_iff {G : SimpleGraph V} {d : ℕ} :
    G.improperChromaticNumber d = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, improperChromaticNumber_le_iff_improperColorable,
    improperColorable_zero_right_iff]

/-- On finite `V`, `(G.improperChromaticNumber d).toNat = 0` holds if and only if `V` is empty. -/
theorem toNat_improperChromaticNumber_eq_zero_iff [Finite V] {G : SimpleGraph V} {d : ℕ} :
    (G.improperChromaticNumber d).toNat = 0 ↔ IsEmpty V := by
  rw [← Nat.le_zero, toNat_improperChromaticNumber_le_iff, improperColorable_zero_right_iff]

end SparseBridgeAndFiniteAPI

/-! ### Defective chromatic number bounds and complete-graph formula -/

section DefectiveChromaticBounds

variable {V W α : Type*}

private lemma nat_ceil_div_succ_eq (a d : ℕ) :
    ⌈(a : ℝ) / ((d : ℝ) + 1)⌉₊ = (a + d) / (d + 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by exact_mod_cast Nat.add_one_pos d
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hd_pos]
    have hdiv := Nat.div_add_mod (a + d) (d + 1)
    have hmod := Nat.mod_lt (a + d) (Nat.add_one_pos d)
    rw [Nat.mul_comm] at hdiv
    have ha : a ≤ ((a + d) / (d + 1)) * (d + 1) := by omega
    exact_mod_cast ha
  · have hle_real : (a : ℝ) / ((d : ℝ) + 1) ≤ ⌈(a : ℝ) / ((d : ℝ) + 1)⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hd_pos] at hle_real
    have ha : a ≤ ⌈(a : ℝ) / ((d : ℝ) + 1)⌉₊ * (d + 1) := by exact_mod_cast hle_real
    set c := ⌈(a : ℝ) / ((d : ℝ) + 1)⌉₊
    have hadd : a + d ≤ (d + 1) * c + d := by rw [Nat.mul_comm (d + 1) c]; omega
    calc
      (a + d) / (d + 1) ≤ ((d + 1) * c + d) / (d + 1) := Nat.div_le_div_right hadd
      _ = c + d / (d + 1) := Nat.mul_add_div (Nat.add_one_pos d) c d
      _ = c := by rw [Nat.div_eq_of_lt (Nat.lt_succ_self d), add_zero]

/-- **Lovász upper bound on `improperChromaticNumber` (`ℕ∞` form).** For every finite simple graph
`G` and `d : ℕ`, `G.improperChromaticNumber d ≤ ((G.maxDegree + d + 1) / (d + 1) : ℕ)`. -/
theorem improperChromaticNumber_le_div [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) :
    G.improperChromaticNumber d ≤ ((G.maxDegree + d + 1) / (d + 1) : ℕ) := by
  have hk : 1 ≤ (G.maxDegree + d + 1) / (d + 1) := (Nat.div_self (Nat.add_one_pos d)).symm.trans_le
    (Nat.div_le_div_right (Nat.le_add_left (d + 1) G.maxDegree))
  have hlt : G.maxDegree < ((G.maxDegree + d + 1) / (d + 1)) * (d + 1) := by
    have hdiv := Nat.div_add_mod (G.maxDegree + d + 1) (d + 1)
    have hmod := Nat.mod_lt (G.maxDegree + d + 1) (Nat.add_one_pos d)
    rw [Nat.mul_comm] at hdiv
    omega
  exact improperChromaticNumber_le_iff_improperColorable.mpr
    (exists_isImproperColoring_of_maxDegree_lt hk hlt)

/-- **Lovász upper bound on `improperChromaticNumber` (ceiling form).** For every finite simple
graph `G` and `d : ℕ`, `(G.improperChromaticNumber d).toNat ≤ ⌈(G.maxDegree + 1) / (d + 1)⌉₊`. -/
theorem toNat_improperChromaticNumber_le_ceil [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) :
    (G.improperChromaticNumber d).toNat ≤ ⌈((G.maxDegree : ℝ) + 1) / ((d : ℝ) + 1)⌉₊ := by
  have hceil : ⌈((G.maxDegree : ℝ) + 1) / ((d : ℝ) + 1)⌉₊ = (G.maxDegree + d + 1) / (d + 1) := by
    simpa [Nat.add_right_comm G.maxDegree 1 d] using nat_ceil_div_succ_eq (G.maxDegree + 1) d
  rw [hceil, toNat_improperChromaticNumber_le_iff,
    ← improperChromaticNumber_le_iff_improperColorable]
  exact G.improperChromaticNumber_le_div d

/-- Every finite graph `n`-colorable with defect `d` is properly `(n * (d + 1))`-colorable. -/
theorem ImproperColorable.colorable_mul [Finite V] {G : SimpleGraph V} {d n : ℕ}
    (h : G.ImproperColorable d n) : G.Colorable (n * (d + 1)) := by
  cases nonempty_fintype V
  classical
  obtain ⟨c, hc⟩ := h
  have hcol : ∀ i : Fin n, (G.induce {v : V | c v = i}).Colorable (d + 1) := fun i ↦
    (((G.induce {v : V | c v = i}).isSubgraphDegenerate_maxDegree).mono
      (isImproperColoring_iff_forall_maxDegree_induce_le.mp hc i)).colorable_of_finite
  let f : ∀ i : Fin n, (G.induce {v : V | c v = i}).Coloring (Fin (d + 1)) :=
    fun i ↦ (hcol i).some
  have hfeq : ∀ {w : V} {i j : Fin n} (hi : c w = i) (hj : c w = j),
      i = j → f i ⟨w, hi⟩ = f j ⟨w, hj⟩ := fun _ _ hij ↦ by subst hij; rfl
  refine ⟨Coloring.mk (fun v ↦ finProdFinEquiv (c v, f (c v) ⟨v, rfl⟩)) fun {u w} hadj heq ↦ ?_⟩
  have hinj := finProdFinEquiv.injective heq
  have hcw : c w = c u := (Prod.mk.inj hinj).1.symm
  have h2 : f (c u) ⟨u, rfl⟩ = f (c u) ⟨w, hcw⟩ :=
    (Prod.mk.inj hinj).2.trans (hfeq rfl hcw hcw)
  exact (f (c u)).valid (induce_adj.mpr hadj) h2

/-- **Chromatic lower bound (`ℕ∞` product form).** On finite `V`,
`G.chromaticNumber ≤ G.improperChromaticNumber d * (d + 1)`. -/
theorem chromaticNumber_le_improperChromaticNumber_mul [Finite V] (G : SimpleGraph V) (d : ℕ) :
    G.chromaticNumber ≤ G.improperChromaticNumber d * (d + 1) := by
  have hcol := (G.improperColorable_toNat_improperChromaticNumber d).colorable_mul
  calc
    G.chromaticNumber ≤ (((G.improperChromaticNumber d).toNat * (d + 1) : ℕ) : ℕ∞) :=
      hcol.chromaticNumber_le
    _ = ((G.improperChromaticNumber d).toNat : ℕ∞) * ((d : ℕ∞) + 1) := by norm_cast
    _ = G.improperChromaticNumber d * (d + 1) := by rw [G.coe_toNat_improperChromaticNumber d]

/-- **Chromatic lower bound (ceiling form).** On finite `V`,
`⌈G.chromaticNumber.toNat / (d + 1)⌉₊ ≤ (G.improperChromaticNumber d).toNat`. -/
theorem ceil_chromaticNumber_div_le_improperChromaticNumber [Finite V] (G : SimpleGraph V)
    (d : ℕ) :
    ⌈(G.chromaticNumber.toNat : ℝ) / ((d : ℝ) + 1)⌉₊ ≤
      (G.improperChromaticNumber d).toNat := by
  have hcol := (G.improperColorable_toNat_improperChromaticNumber d).colorable_mul
  have hle_enat : G.chromaticNumber ≤ (((G.improperChromaticNumber d).toNat * (d + 1) : ℕ) : ℕ∞) :=
    hcol.chromaticNumber_le
  have hne_top : G.chromaticNumber ≠ ⊤ := (lt_of_le_of_lt hle_enat (ENat.natCast_lt_top _)).ne
  have hle_nat : G.chromaticNumber.toNat ≤ (G.improperChromaticNumber d).toNat * (d + 1) := by
    rwa [← ENat.natCast_toNat hne_top, Nat.cast_le] at hle_enat
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by exact_mod_cast Nat.add_one_pos d
  rw [Nat.ceil_le, div_le_iff₀ hd_pos]
  exact_mod_cast hle_nat

/-- **Sparse-set lower bound (product form).** On finite `V`,
`Fintype.card V ≤ (G.improperChromaticNumber d).toNat * degKIndepNum G (d + 1)`. -/
theorem card_le_toNat_improperChromaticNumber_mul_degKIndepNum [Fintype V] (G : SimpleGraph V)
    (d : ℕ) :
    Fintype.card V ≤ (G.improperChromaticNumber d).toNat * degKIndepNum G (d + 1) := by
  classical
  obtain ⟨c, hc⟩ := G.improperColorable_toNat_improperChromaticNumber d
  have hfib : ∀ i : Fin (G.improperChromaticNumber d).toNat,
      #(Finset.univ.filter fun v : V ↦ c v = i) ≤ degKIndepNum G (d + 1) := fun i ↦ by
    have hset : ((Finset.univ.filter fun v : V ↦ c v = i : Finset V) : Set V) =
        {v : V | c v = i} := by ext v; simp
    have hind : IsDegKIndepSet G (d + 1)
        ((Finset.univ.filter fun v : V ↦ c v = i : Finset V) : Set V) := by
      rw [hset]; exact isImproperColoring_iff_forall_isDegKIndepSet.mp hc i
    exact hind.card_le_degKIndepNum
  calc
    Fintype.card V
        = ∑ i : Fin (G.improperChromaticNumber d).toNat,
            #(Finset.univ.filter fun v : V ↦ c v = i) := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ (c v)
    _ ≤ ∑ _i : Fin (G.improperChromaticNumber d).toNat, degKIndepNum G (d + 1) :=
      Finset.sum_le_sum fun i _ ↦ hfib i
    _ = (G.improperChromaticNumber d).toNat * degKIndepNum G (d + 1) := by simp

/-- **Sparse-set lower bound (ratio form).** On finite nonempty `V`,
`(Fintype.card V : ℝ) / degKIndepNum G (d + 1) ≤ (G.improperChromaticNumber d).toNat`. -/
theorem div_degKIndepNum_le_toNat_improperChromaticNumber [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (d : ℕ) :
    (Fintype.card V : ℝ) / (degKIndepNum G (d + 1) : ℝ) ≤
      (G.improperChromaticNumber d).toNat := by
  have hpos : 0 < degKIndepNum G (d + 1) := Nat.pos_of_ne_zero fun h0 ↦ by
    rcases (degKIndepNum_eq_zero_iff G (d + 1)).mp h0 with hd | hemp
    · omega
    · exact not_isEmpty_of_nonempty V hemp
  rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
  exact_mod_cast G.card_le_toNat_improperChromaticNumber_mul_degKIndepNum d

/-- Graph embeddings pull back `d`-improper colorings contravariantly. -/
theorem Embedding.isImproperColoring_comp {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G)
    {d : ℕ} {c : V → α} (hc : G.IsImproperColoring d c) :
    H.IsImproperColoring d (c ∘ f) := by
  rw [isImproperColoring_def]
  intro u
  have hsub : f '' H.monoNeighborSet (c ∘ f) u ⊆ G.monoNeighborSet c (f u) := by
    rintro _ ⟨w, hw, rfl⟩
    rcases mem_monoNeighborSet_iff.mp hw with ⟨hadj, hcw⟩
    exact mem_monoNeighborSet_iff.mpr ⟨f.map_adj_iff.mpr hadj, hcw⟩
  have hfin_img : (f '' H.monoNeighborSet (c ∘ f) u).Finite := (hc (f u)).1.subset hsub
  refine ⟨(Set.finite_image_iff f.injective.injOn).mp hfin_img, ?_⟩
  rw [← Set.ncard_image_of_injective _ f.injective]
  exact (Set.ncard_le_ncard hsub (hc (f u)).1).trans (hc (f u)).2

/-- Graph embeddings preserve `improperChromaticNumber` monotonically. -/
theorem Embedding.improperChromaticNumber_le {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (d : ℕ) :
    H.improperChromaticNumber d ≤ G.improperChromaticNumber d := by
  rw [improperChromaticNumber_def G d]
  exact le_iInf₂ fun n hn ↦ improperChromaticNumber_le_iff_improperColorable.mpr <|
    let ⟨c, hc⟩ := hn; ⟨c ∘ f, f.isImproperColoring_comp hc⟩

/-- For any vertex subset `S : Set V`, `(G.induce S).improperChromaticNumber d` is at most
`G.improperChromaticNumber d`. -/
theorem improperChromaticNumber_induce_le (G : SimpleGraph V) (d : ℕ) (S : Set V) :
    (G.induce S).improperChromaticNumber d ≤ G.improperChromaticNumber d :=
  (Embedding.induce S).improperChromaticNumber_le d

private lemma improperColorable_add_of_induce_union {G : SimpleGraph V} {d m n : ℕ}
    {A B : Set V} (hAB : A ∪ B = Set.univ) (hA : (G.induce A).ImproperColorable d m)
    (hB : (G.induce B).ImproperColorable d n) : G.ImproperColorable d (m + n) := by
  classical
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cB, hcB⟩ := hB
  have hvB : ∀ {v : V}, v ∉ A → v ∈ B := fun {v} hvA ↦
    ((Set.mem_union v A B).mp (hAB.symm ▸ Set.mem_univ v)).resolve_left hvA
  let c : V → Fin m ⊕ Fin n :=
    fun v ↦ if hv : v ∈ A then Sum.inl (cA ⟨v, hv⟩) else Sum.inr (cB ⟨v, hvB hv⟩)
  have hc : G.IsImproperColoring d c := by
    rw [isImproperColoring_def]
    intro v
    by_cases hv : v ∈ A
    · have hsub : G.monoNeighborSet c v ⊆
          Subtype.val '' (G.induce A).monoNeighborSet cA ⟨v, hv⟩ := by
        intro w hw
        rcases mem_monoNeighborSet_iff.mp hw with ⟨hadj, hcw⟩
        by_cases hwA : w ∈ A
        · simp only [c, hv, hwA, ↓reduceDIte, Sum.inl.injEq] at hcw
          exact ⟨⟨w, hwA⟩, mem_monoNeighborSet_iff.mpr ⟨induce_adj.mpr hadj, hcw⟩, rfl⟩
        · simp [c, hv, hwA] at hcw
      have hfinA := ((isImproperColoring_def _ d cA).mp hcA ⟨v, hv⟩).1.image Subtype.val
      refine ⟨hfinA.subset hsub, (Set.ncard_le_ncard hsub hfinA).trans ?_⟩
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact ((isImproperColoring_def _ d cA).mp hcA ⟨v, hv⟩).2
    · have hsub : G.monoNeighborSet c v ⊆
          Subtype.val '' (G.induce B).monoNeighborSet cB ⟨v, hvB hv⟩ := by
        intro w hw
        rcases mem_monoNeighborSet_iff.mp hw with ⟨hadj, hcw⟩
        by_cases hwA : w ∈ A
        · simp [c, hv, hwA] at hcw
        · simp only [c, hv, hwA, ↓reduceDIte, Sum.inr.injEq] at hcw
          exact ⟨⟨w, hvB hwA⟩, mem_monoNeighborSet_iff.mpr ⟨induce_adj.mpr hadj, hcw⟩, rfl⟩
      have hfinB := ((isImproperColoring_def _ d cB).mp hcB ⟨v, hvB hv⟩).1.image Subtype.val
      refine ⟨hfinB.subset hsub, (Set.ncard_le_ncard hsub hfinB).trans ?_⟩
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact ((isImproperColoring_def _ d cB).mp hcB ⟨v, hvB hv⟩).2
  exact ⟨finSumFinEquiv ∘ c, hc.comp_of_injective finSumFinEquiv.injective⟩

/-- **Vertex-cover subadditivity of `improperChromaticNumber` (`ℕ∞` form).** Whenever `A ∪ B` covers
`Set.univ`, `G.improperChromaticNumber d` is at most the sum of the `d`-defective chromatic numbers
of `G.induce A` and `G.induce B`. -/
theorem improperChromaticNumber_le_add_induce {G : SimpleGraph V} {d : ℕ} {A B : Set V}
    (hAB : A ∪ B = Set.univ) :
    G.improperChromaticNumber d ≤
      (G.induce A).improperChromaticNumber d + (G.induce B).improperChromaticNumber d := by
  rcases eq_top_or_lt_top ((G.induce A).improperChromaticNumber d) with hA | hA
  · simp [hA]
  · rcases eq_top_or_lt_top ((G.induce B).improperChromaticNumber d) with hB | hB
    · simp [hB]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hA.ne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hB.ne
      rw [← hm, ← hn, ← Nat.cast_add, improperChromaticNumber_le_iff_improperColorable]
      exact improperColorable_add_of_induce_union hAB
        (improperChromaticNumber_le_iff_improperColorable.mp hm.symm.le)
        (improperChromaticNumber_le_iff_improperColorable.mp hn.symm.le)

/-- **Vertex-cover subadditivity of `improperChromaticNumber` (`ℕ` form).** On finite `V`, whenever
`A ∪ B = Set.univ`, `(G.improperChromaticNumber d).toNat` is at most the sum of the `.toNat`
defective chromatic numbers of `G.induce A` and `G.induce B`. -/
theorem toNat_improperChromaticNumber_le_add_induce [Finite V] {G : SimpleGraph V} {d : ℕ}
    {A B : Set V} (hAB : A ∪ B = Set.univ) :
    (G.improperChromaticNumber d).toNat ≤
      ((G.induce A).improperChromaticNumber d).toNat +
        ((G.induce B).improperChromaticNumber d).toNat := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, G.coe_toNat_improperChromaticNumber d,
    (G.induce A).coe_toNat_improperChromaticNumber d,
    (G.induce B).coe_toNat_improperChromaticNumber d]
  exact improperChromaticNumber_le_add_induce hAB

/-- **Exact `d`-defective chromatic number of complete graphs (`ℕ∞` form).** For every finite
vertex type `V` and `d : ℕ`,
`(⊤ : SimpleGraph V).improperChromaticNumber d = ((Fintype.card V + d) / (d + 1) : ℕ)`. -/
theorem improperChromaticNumber_top [Fintype V] (d : ℕ) :
    (⊤ : SimpleGraph V).improperChromaticNumber d = ((Fintype.card V + d) / (d + 1) : ℕ) := by
  classical
  cases isEmpty_or_nonempty V
  · rw [improperChromaticNumber_eq_zero_iff.mpr ‹IsEmpty V›, Fintype.card_eq_zero, zero_add,
      Nat.div_eq_of_lt (Nat.lt_succ_self d), Nat.cast_zero]
  · refine le_antisymm ?_ ?_
    · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      have hmax : (⊤ : SimpleGraph V).maxDegree = Fintype.card V - 1 := maxDegree_top
      have heq : (⊤ : SimpleGraph V).maxDegree + d + 1 = Fintype.card V + d := by omega
      exact heq ▸ (⊤ : SimpleGraph V).improperChromaticNumber_le_div d
    · rw [← (⊤ : SimpleGraph V).coe_toNat_improperChromaticNumber d, Nat.cast_le]
      set m := ((⊤ : SimpleGraph V).improperChromaticNumber d).toNat
      have hcard := (⊤ : SimpleGraph V).card_le_toNat_improperChromaticNumber_mul_degKIndepNum d
      rw [degKIndepNum_top] at hcard
      have hmul : Fintype.card V ≤ m * (d + 1) :=
        hcard.trans (Nat.mul_le_mul_left m (min_le_left _ _))
      have hadd : Fintype.card V + d ≤ (d + 1) * m + d := by
        rw [Nat.mul_comm (d + 1) m]; omega
      calc
        (Fintype.card V + d) / (d + 1)
            ≤ ((d + 1) * m + d) / (d + 1) := Nat.div_le_div_right hadd
        _ = m + d / (d + 1) := Nat.mul_add_div (Nat.succ_pos d) m d
        _ = m := by rw [Nat.div_eq_of_lt (Nat.lt_succ_self d), add_zero]

/-- **Exact `d`-defective chromatic number of complete graphs (ceiling form).** For every finite
vertex type `V` and `d : ℕ`,
`((⊤ : SimpleGraph V).improperChromaticNumber d).toNat = ⌈(Fintype.card V : ℝ) / (d + 1)⌉₊`. -/
theorem toNat_improperChromaticNumber_top_eq_ceil [Fintype V] (d : ℕ) :
    ((⊤ : SimpleGraph V).improperChromaticNumber d).toNat =
      ⌈(Fintype.card V : ℝ) / ((d : ℝ) + 1)⌉₊ := by
  rw [improperChromaticNumber_top, ENat.toNat_natCast, nat_ceil_div_succ_eq]

end DefectiveChromaticBounds

/-! ### Concrete witnesses and sharpness on `⊤ : SimpleGraph (Fin 4)` -/

section Witnesses

/-- Explicit `(0, 2)`-degree decomposition of $K_4$ (`⊤ : SimpleGraph (Fin 4)`): assigning `0` to
color `0` and `{1, 2, 3}` to color `1` achieves monochromatic degree bounds `![0, 2]`. -/
theorem isDegreeDecomposition_top_fin_four_zero_two :
    (⊤ : SimpleGraph (Fin 4)).IsDegreeDecomposition ![0, 2]
      (fun v : Fin 4 ↦ if v = 0 then (0 : Fin 2) else 1) := by
  rw [isDegreeDecomposition_iff_forall_maxDegree_induce_le]
  intro i
  fin_cases i <;> decide

/-- Existence of a heterogeneous `![0, 2]`-degree decomposition on $K_4$, where Lovász's bound
`Δ(K₄) + 1 = 4 ≤ (0 + 1) + (2 + 1) = 4` holds with equality. -/
theorem exists_isDegreeDecomposition_top_fin_four_zero_two :
    ∃ c : Fin 4 → Fin 2, (⊤ : SimpleGraph (Fin 4)).IsDegreeDecomposition ![0, 2] c :=
  ⟨_, isDegreeDecomposition_top_fin_four_zero_two⟩

/-- Sharpness of Lovász's bound on $K_4$: decreasing `![0, 2]` by one unit to `![0, 1]`
(`(0 + 1) + (1 + 1) = 3 < 4 = Δ(K₄) + 1`) destroys decomposability, so no `![0, 1]`-degree
decomposition of `⊤ : SimpleGraph (Fin 4)` exists. -/
theorem not_exists_isDegreeDecomposition_top_fin_four_zero_one :
    ¬ ∃ c : Fin 4 → Fin 2, (⊤ : SimpleGraph (Fin 4)).IsDegreeDecomposition ![0, 1] c := by
  rintro ⟨c, hc⟩
  have hind := isDegreeDecomposition_iff_forall_isDegKIndepSet.mp hc
  have h0 : #(Finset.univ.filter fun v : Fin 4 ↦ c v = 0) ≤ 1 := by
    have hset : ((Finset.univ.filter fun v : Fin 4 ↦ c v = 0 : Finset (Fin 4)) : Set (Fin 4)) =
        {v : Fin 4 | c v = 0} := by ext v; simp
    have htop := (isDegKIndepSet_top_iff 1 _).mp (hset ▸ hind 0)
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at htop
  have h1 : #(Finset.univ.filter fun v : Fin 4 ↦ c v = 1) ≤ 2 := by
    have hset : ((Finset.univ.filter fun v : Fin 4 ↦ c v = 1 : Finset (Fin 4)) : Set (Fin 4)) =
        {v : Fin 4 | c v = 1} := by ext v; simp
    have htop := (isDegKIndepSet_top_iff 2 _).mp (hset ▸ hind 1)
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at htop
  have hsum : 4 = #(Finset.univ.filter fun v : Fin 4 ↦ c v = 0) +
      #(Finset.univ.filter fun v : Fin 4 ↦ c v = 1) := calc
    4 = #(Finset.univ : Finset (Fin 4)) := rfl
    _ = ∑ i : Fin 2, #(Finset.univ.filter fun v : Fin 4 ↦ c v = i) :=
      Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ (c v)
    _ = #(Finset.univ.filter fun v : Fin 4 ↦ c v = 0) +
          #(Finset.univ.filter fun v : Fin 4 ↦ c v = 1) := by
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
  omega

/-- Exact defective chromatic profile of $K_4$ (`⊤ : SimpleGraph (Fin 4)`) across defects
`d = 0, 1, 2, 3`. -/
theorem improperChromaticNumber_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).improperChromaticNumber 0 = 4 ∧
    (⊤ : SimpleGraph (Fin 4)).improperChromaticNumber 1 = 2 ∧
    (⊤ : SimpleGraph (Fin 4)).improperChromaticNumber 2 = 2 ∧
    (⊤ : SimpleGraph (Fin 4)).improperChromaticNumber 3 = 1 := by
  simp [improperChromaticNumber_top]

end Witnesses

end SimpleGraph
