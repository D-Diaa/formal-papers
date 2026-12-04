module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.Basic
public import PaperLib.Probability.Percolation.GraphPercolation

/-!
# General-Capacity Flows, Branching-Ruin Number, and Quasi-Independent Tree Percolation

Develops general-capacity tree flows, the branching-ruin number, and Lyons' criterion for
quasi-independent bond percolation on locally finite rooted trees `(G, o)`:
1. `SimpleGraph.IsTree.IsNonRootMinimalCutset`, `SimpleGraph.IsTree.IsFlow`,
   `SimpleGraph.IsTree.IsCapFlow`, max-flow min-cut duality
   (`SimpleGraph.IsTree.exists_isCapFlow_root_eq_iInf_cutset`,
   `SimpleGraph.IsTree.exists_isFlow_root_eq_iInf_nonRootCutset`), and the potential-to-energy
   bound (`SimpleGraph.IsTree.IsFlow.tsum_sq_mul_le_of_ancestor_sum_le`).
2. `SimpleGraph.IsTree.branchingRuinNumber`, subcritical/supercritical threshold characterizations,
   and `SimpleGraph.IsTree.branchingRuinNumber_eq_top_of_one_lt_branchingNumber`.
3. `SimpleGraph.IsTree.IsQuasiIndepBondPercolation`, Bernoulli verification
   (`SimpleGraph.IsTree.bondTwoPoint_eq_pow`,
   `SimpleGraph.IsTree.isQuasiIndepBondPercolation_bondMeasure`), adapted resistances/conductances
   (`SimpleGraph.IsTree.adaptedResistance`, `SimpleGraph.IsTree.adaptedConductance`), and Lyons'
   criterion (`SimpleGraph.IsTree.bondInfClusterEvent_eq_zero_of_iInf_cutset_eq_zero`,
   `SimpleGraph.IsTree.bondInfClusterEvent_pos_of_finite_energy_flow`,
   `SimpleGraph.IsTree.bondInfClusterEvent_pos_of_finite_conductance_energy`).
4. Concrete computations (`natLineGraph`, `homogeneousTree 2`) and positive/negative witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace SimpleGraph

/-! ### Non-Root Minimal Cutsets, Flows, and General-Capacity Max-Flow Min-Cut Duality -/

section NonRootCutsets
variable {V : Type*} {G : SimpleGraph V}

/-- A finite vertex set `C` in a rooted tree `(G, o)` is a *non-root minimal vertex cutset* if it
is a minimal vertex cutset not containing `o`. -/
def IsTree.IsNonRootMinimalCutset (hG : G.IsTree) (o : V) (C : Finset V) : Prop :=
  hG.IsMinimalCutset o C ∧ o ∉ C

/-- Definitional unfolding of `SimpleGraph.IsTree.IsNonRootMinimalCutset`. -/
theorem IsTree.isNonRootMinimalCutset_def (hG : G.IsTree) (o : V) (C : Finset V) :
    hG.IsNonRootMinimalCutset o C = (hG.IsMinimalCutset o C ∧ o ∉ C) := rfl
section NonRootCutsetOps
variable {hG : G.IsTree} {o : V} {C : Finset V}
theorem IsTree.isNonRootMinimalCutset_iff :
    hG.IsNonRootMinimalCutset o C ↔ hG.IsMinimalCutset o C ∧ o ∉ C := Iff.rfl
theorem IsTree.IsNonRootMinimalCutset.ne_root_of_mem (hC : hG.IsNonRootMinimalCutset o C)
    {v : V} (hv : v ∈ C) : v ≠ o := fun h ↦ hC.2 (h ▸ hv)
theorem IsTree.IsNonRootMinimalCutset.dist_pos_of_mem (hC : hG.IsNonRootMinimalCutset o C)
    {v : V} (hv : v ∈ C) : 0 < G.dist o v :=
  hG.connected.pos_dist_of_ne (hC.ne_root_of_mem hv).symm
end NonRootCutsetOps

/-- Every positive-depth level finset `hG.levelFinset o n` (`1 ≤ n`) is a non-root minimal vertex
cutset. -/
theorem IsTree.isNonRootMinimalCutset_levelFinset (hG : G.IsTree) [G.LocallyFinite] (o : V)
    {n : ℕ} (hn : 1 ≤ n) : hG.IsNonRootMinimalCutset o (hG.levelFinset o n) :=
  ⟨hG.isMinimalCutset_levelFinset o n, fun ho ↦ by
    have h0 := hG.mem_levelFinset_iff.mp ho; rw [dist_self] at h0; omega⟩
/-- The first level finset `hG.levelFinset o 1` equals `hG.childrenFinset o o`. -/
theorem IsTree.levelFinset_one_eq_childrenFinset (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    hG.levelFinset o 1 = hG.childrenFinset o o := by
  classical rw [hG.levelFinset_succ_eq_biUnion_childrenFinset o 0, hG.levelFinset_zero,
    Finset.singleton_biUnion]

private lemma capCutsetSum_bddBelow (hG : G.IsTree) (o : V) {cap : V → ℝ}
    (hcap : ∀ v, 0 ≤ cap v) :
    BddBelow (Set.range fun C : {C : Finset V // hG.IsMinimalCutset o C} ↦ ∑ v ∈ C.1, cap v) :=
  ⟨0, by rintro _ ⟨C, rfl⟩; exact Finset.sum_nonneg fun v _ ↦ hcap v⟩
private lemma nonRootCutsetSum_bddBelow (hG : G.IsTree) (o : V) {cap : V → ℝ}
    (hcap : ∀ v, v ≠ o → 0 ≤ cap v) :
    BddBelow (Set.range fun C : {C : Finset V // hG.IsNonRootMinimalCutset o C} ↦
      ∑ v ∈ C.1, cap v) :=
  ⟨0, by rintro _ ⟨C, rfl⟩; exact Finset.sum_nonneg fun v hv ↦ hcap v (C.2.ne_root_of_mem hv)⟩
private lemma nonempty_nonRootCutset (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    Nonempty {C : Finset V // hG.IsNonRootMinimalCutset o C} :=
  ⟨⟨hG.levelFinset o 1, hG.isNonRootMinimalCutset_levelFinset o le_rfl⟩⟩
end NonRootCutsets

section FlowsAndCapFlows
variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- A nonnegative *flow* on a locally finite rooted tree `(G, o)`: `0 ≤ f v` and child-conserving
at every vertex `v`. -/
def IsTree.IsFlow (hG : G.IsTree) (o : V) (f : V → ℝ) : Prop :=
  ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w
/-- Definitional unfolding of `SimpleGraph.IsTree.IsFlow`. -/
theorem IsTree.isFlow_def (hG : G.IsTree) (o : V) (f : V → ℝ) :
    hG.IsFlow o f = ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w := rfl

/-- A *capacity-bounded flow* on `(G, o)`: a nonnegative child-conserving function `f : V → ℝ`
bounded above by `cap v` at every vertex `v`. -/
def IsTree.IsCapFlow (hG : G.IsTree) (o : V) (cap f : V → ℝ) : Prop :=
  ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w ∧ f v ≤ cap v
/-- Definitional unfolding of `SimpleGraph.IsTree.IsCapFlow`. -/
theorem IsTree.isCapFlow_def (hG : G.IsTree) (o : V) (cap f : V → ℝ) :
    hG.IsCapFlow o cap f =
      ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w ∧ f v ≤ cap v := rfl
/-- The zero function is a `cap`-flow for every nonnegative vertex capacity `cap`. -/
theorem IsTree.isCapFlow_zero (hG : G.IsTree) (o : V) {cap : V → ℝ} (hcap : ∀ v, 0 ≤ cap v) :
    hG.IsCapFlow o cap (fun _ ↦ 0) := fun v ↦ ⟨le_rfl, by simp, hcap v⟩
/-- A `lam`-flow is precisely a `cap`-flow with exponential capacities `v ↦ lam⁻¹ ^ G.dist o v`. -/
theorem IsTree.isLambdaFlow_iff_isCapFlow (hG : G.IsTree) (o : V) (lam : ℝ) (f : V → ℝ) :
    hG.IsLambdaFlow o lam f ↔ hG.IsCapFlow o (fun v ↦ lam⁻¹ ^ G.dist o v) f := Iff.rfl

section FlowOps
variable {hG : G.IsTree} {o : V} {cap f : V → ℝ}
theorem IsTree.isFlow_iff :
    hG.IsFlow o f ↔ ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w := Iff.rfl
theorem IsTree.isCapFlow_iff :
    hG.IsCapFlow o cap f ↔
      ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w ∧ f v ≤ cap v := Iff.rfl

theorem IsTree.IsFlow.nonneg (hf : hG.IsFlow o f) (v : V) : 0 ≤ f v := (hf v).1
theorem IsTree.IsFlow.sum_children (hf : hG.IsFlow o f) (v : V) :
    f v = ∑ w ∈ hG.childrenFinset o v, f w := (hf v).2
theorem IsTree.IsFlow.smul {c : ℝ} (hf : hG.IsFlow o f) (hc : 0 ≤ c) :
    hG.IsFlow o (fun v ↦ c * f v) := fun v ↦
  ⟨mul_nonneg hc (hf.nonneg v), by dsimp only; rw [hf.sum_children v, Finset.mul_sum]⟩
theorem IsTree.IsCapFlow.nonneg (hf : hG.IsCapFlow o cap f) (v : V) : 0 ≤ f v := (hf v).1
theorem IsTree.IsCapFlow.sum_children (hf : hG.IsCapFlow o cap f) (v : V) :
    f v = ∑ w ∈ hG.childrenFinset o v, f w := (hf v).2.1
theorem IsTree.IsCapFlow.le_cap (hf : hG.IsCapFlow o cap f) (v : V) : f v ≤ cap v := (hf v).2.2
theorem IsTree.IsCapFlow.isFlow (hf : hG.IsCapFlow o cap f) : hG.IsFlow o f :=
  fun v ↦ ⟨hf.nonneg v, hf.sum_children v⟩
theorem IsTree.IsCapFlow.mono_cap {cap₂ : V → ℝ} (hf : hG.IsCapFlow o cap f)
    (hle : ∀ v, cap v ≤ cap₂ v) : hG.IsCapFlow o cap₂ f :=
  fun v ↦ ⟨hf.nonneg v, hf.sum_children v, (hf.le_cap v).trans (hle v)⟩

/-- Exact flow conservation across any minimal vertex cutset: `∑ v ∈ C, f v = f o`. -/
theorem IsTree.IsFlow.sum_cutset_eq_root (hf : hG.IsFlow o f) {C : Finset V}
    (hC : hG.IsMinimalCutset o C) : ∑ v ∈ C, f v = f o := by
  classical
  by_cases ho : o ∈ C
  · have hEq : C = {o} := by
      ext v; simp only [Finset.mem_singleton]
      exact ⟨fun hv ↦ (hC.1 o ho v hv (hG.isAncestor_root o v)).symm, fun h ↦ h ▸ ho⟩
    rw [hEq, Finset.sum_singleton]
  · have hSfin := hC.finite_not_exists_ancestor_in; let A := hSfin.toFinset
    have hmemA : ∀ x : V, x ∈ A ↔ ∀ u ∈ C, ¬ hG.IsAncestor o u x := fun _ ↦ hSfin.mem_toFinset
    have hoA : o ∈ A := (hmemA o).mpr fun u hu huo ↦ ho (hG.isAncestor_root_iff.mp huo ▸ hu)
    have hdisjAC : Disjoint (A.erase o) C := Finset.disjoint_left.mpr fun v hvA hvC ↦
      (hmemA v).mp (Finset.mem_of_mem_erase hvA) v hvC (hG.isAncestor_refl o v)
    have hbiUnion : A.biUnion (hG.childrenFinset o) = A.erase o ∪ C := by
      ext w
      simp only [Finset.mem_biUnion, hG.mem_childrenFinset_iff, Finset.mem_union, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxA, hchild⟩
        by_cases hwC : w ∈ C
        · exact Or.inr hwC
        · refine Or.inl ⟨hchild.ne_root, (hmemA w).mpr fun u hu huw ↦ ?_⟩
          rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hchild.ne_root).mp huw with
            rfl | hup
          · exact hwC hu
          · rw [hG.isAncestor_treeParent_of_isChild hchild] at hup; exact (hmemA x).mp hxA u hu hup
      · rintro (⟨hwo, hwA⟩ | hwC)
        · exact ⟨hG.treeParent o w, (hmemA _).mpr fun u hu hup ↦
            (hmemA w).mp hwA u hu (hG.isAncestor_trans hup (hG.treeParent_isAncestor hwo)),
            hG.isChild_treeParent hwo⟩
        · have hwo : w ≠ o := fun h ↦ ho (h ▸ hwC)
          refine ⟨hG.treeParent o w, (hmemA _).mpr fun u hu hup ↦ ?_, hG.isChild_treeParent hwo⟩
          have hle := hG.vertexLength_le_of_isAncestor
            ((hC.1 u hu w hwC (hG.isAncestor_trans hup (hG.treeParent_isAncestor hwo))) ▸ hup)
          have := hG.vertexLength_treeParent_add_one hwo; omega
    have hdisjCh : Set.PairwiseDisjoint (A : Set V) (hG.childrenFinset o) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
        hne ((hG.mem_childrenFinset_iff.mp hw₁).unique_parent (hG.mem_childrenFinset_iff.mp hw₂))
    have hsum : ∑ x ∈ A, f x = ∑ w ∈ A.erase o, f w + ∑ w ∈ C, f w := by
      rw [Finset.sum_congr rfl (fun x _ ↦ hf.sum_children x), ← Finset.sum_biUnion hdisjCh,
        hbiUnion, Finset.sum_union hdisjAC]
    linarith [Finset.add_sum_erase A f hoA]

/-- Exact flow conservation at every level: `∑ v ∈ hG.levelFinset o n, f v = f o`. -/
theorem IsTree.IsFlow.sum_levelFinset_eq_root (hf : hG.IsFlow o f) (n : ℕ) :
    ∑ v ∈ hG.levelFinset o n, f v = f o :=
  hf.sum_cutset_eq_root (hG.isMinimalCutset_levelFinset o n)

/-- Flow conservation restricted to the descendants of `z` at any level `n ≥ G.dist o z`. -/
theorem IsTree.IsFlow.sum_levelFinset_filter_isAncestor (hf : hG.IsFlow o f) {z : V}
    [DecidablePred (hG.IsAncestor o z)] {n : ℕ} (hzn : G.dist o z ≤ n) :
    ∑ u ∈ (hG.levelFinset o n).filter (hG.IsAncestor o z), f u = f z := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hzn; clear hzn
  induction k with
  | zero =>
    rw [add_zero, show (hG.levelFinset o (G.dist o z)).filter (hG.IsAncestor o z) = {z} by
      ext u; simp only [Finset.mem_filter, hG.mem_levelFinset_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hd, hanc⟩ ↦ by_contra fun hne ↦ by
        have hlt := hG.vertexLength_lt_of_isAncestor_ne hanc (Ne.symm hne)
        rw [vertexLength_def, vertexLength_def, hd] at hlt; exact lt_irrefl _ hlt,
        by rintro rfl; exact ⟨rfl, hG.isAncestor_refl o u⟩⟩, Finset.sum_singleton]
  | succ k ih =>
    rw [← add_assoc]
    have hbi : (hG.levelFinset o (G.dist o z + k + 1)).filter (hG.IsAncestor o z) =
        ((hG.levelFinset o (G.dist o z + k)).filter (hG.IsAncestor o z)).biUnion
          (hG.childrenFinset o) := by
      ext u; simp only [Finset.mem_filter, hG.mem_levelFinset_iff, Finset.mem_biUnion,
        hG.mem_childrenFinset_iff]
      refine ⟨fun ⟨hdu, hzu⟩ ↦ ?_, fun ⟨x, ⟨hdx, hzx⟩, hchild⟩ ↦
        ⟨by rw [(hG.isChild_iff_adj_and_dist_eq.mp hchild).2, hdx],
          hG.isAncestor_trans hzx hchild.isAncestor⟩⟩
      have hune : u ≠ o := fun h ↦ by rw [h, dist_self] at hdu; omega
      have huz : z ≠ u := fun h ↦ by rw [h] at hdu; omega
      have hp := hG.vertexLength_treeParent_add_one hune
      rw [vertexLength_def, vertexLength_def] at hp
      exact ⟨hG.treeParent o u, ⟨by omega,
        ((hG.isAncestor_iff_eq_or_isAncestor_treeParent hune).mp hzu).resolve_left huz⟩,
        hG.isChild_treeParent hune⟩
    have hdisj : Set.PairwiseDisjoint
        (((hG.levelFinset o (G.dist o z + k)).filter (hG.IsAncestor o z)) : Set V)
        (hG.childrenFinset o) := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      hne ((hG.mem_childrenFinset_iff.mp hw₁).unique_parent (hG.mem_childrenFinset_iff.mp hw₂))
    rw [hbi, Finset.sum_biUnion hdisj]
    exact (Finset.sum_congr rfl fun x _ ↦ (hf.sum_children x).symm).trans ih

private lemma flow_partial_sum_sq_mul_le [DecidableEq V] (hf : hG.IsFlow o f) {r : V → ℝ}
    (hr : ∀ v : V, v ≠ o → 0 ≤ r v) {C : ℝ} (hC : 0 ≤ C)
    (hpot : ∀ v : V, v ≠ o → ∑ u ∈ (hG.ancestorFinset o v).erase o, f u * r u ≤ C)
    (F : Finset {v : V // v ≠ o}) : ∑ v ∈ F, (f v.1) ^ 2 * r v.1 ≤ C * f o := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | _
  · simp [mul_nonneg hC (hf.nonneg o)]
  · let N : ℕ := max 1 (F.sup fun v ↦ G.dist o v.1)
    have hsub : F.image Subtype.val ⊆ (hG.ballFinset o N).erase o := fun u hu ↦ by
      obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_erase.mpr ⟨v.2, hG.mem_ballFinset_iff.mpr (by
        rw [vertexLength_def]; exact (Finset.le_sup (f := fun x : {v : V // v ≠ o} ↦
          G.dist o x.1) hvF).trans (le_max_right _ _))⟩
    have hF_le : ∑ v ∈ F, (f v.1) ^ 2 * r v.1 ≤
        ∑ u ∈ (hG.ballFinset o N).erase o, (f u) ^ 2 * r u := by
      rw [← Finset.sum_image (f := fun u ↦ (f u) ^ 2 * r u) (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦
        mul_nonneg (sq_nonneg _) (hr u (Finset.mem_erase.mp hu).1)
    have hdouble : ∑ u ∈ (hG.ballFinset o N).erase o, (f u) ^ 2 * r u =
        ∑ w ∈ hG.levelFinset o N, f w * ∑ u ∈ (hG.ancestorFinset o w).erase o, f u * r u := by
      calc ∑ u ∈ (hG.ballFinset o N).erase o, (f u) ^ 2 * r u
        _ = ∑ u ∈ (hG.ballFinset o N).erase o, ∑ w ∈ hG.levelFinset o N,
              if hG.IsAncestor o u w then f u * r u * f w else 0 :=
            Finset.sum_congr rfl fun u hu ↦ by
              have hdu : G.dist o u ≤ N := by
                simpa [vertexLength_def] using hG.mem_ballFinset_iff.mp (Finset.mem_of_mem_erase hu)
              rw [← Finset.sum_filter, ← Finset.mul_sum,
                hf.sum_levelFinset_filter_isAncestor hdu]; ring
        _ = ∑ w ∈ hG.levelFinset o N, ∑ u ∈ (hG.ballFinset o N).erase o,
              if hG.IsAncestor o u w then f u * r u * f w else 0 := Finset.sum_comm
        _ = ∑ w ∈ hG.levelFinset o N, f w * ∑ u ∈ (hG.ancestorFinset o w).erase o, f u * r u :=
            Finset.sum_congr rfl fun w hw ↦ by
              have hdw : G.dist o w = N := hG.mem_levelFinset_iff.mp hw
              rw [← Finset.sum_filter, Finset.mul_sum, show ((hG.ballFinset o N).erase o).filter
                  (fun u ↦ hG.IsAncestor o u w) = (hG.ancestorFinset o w).erase o by
                ext u; simp only [Finset.mem_filter, Finset.mem_erase, hG.mem_ballFinset_iff,
                  hG.mem_ancestorFinset_iff, vertexLength_def]
                exact ⟨fun ⟨⟨h, _⟩, ha⟩ ↦ ⟨h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨⟨h, by
                  have hle := hG.vertexLength_le_of_isAncestor ha
                  rw [vertexLength_def, vertexLength_def, hdw] at hle; exact hle⟩, ha⟩⟩]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine hF_le.trans (hdouble.trans_le ((Finset.sum_le_sum fun w hw ↦
      mul_le_mul_of_nonneg_left (hpot w fun h ↦ by
        have hd := hG.mem_levelFinset_iff.mp hw; rw [h, dist_self] at hd
        have : 1 ≤ N := le_max_left _ _; omega) (hf.nonneg w)).trans_eq (by
      rw [← Finset.sum_mul, hf.sum_levelFinset_eq_root N, mul_comm])))

/-- **Potential-to-energy summability bound**: if `∑_{u ∈ anc(v) \ {o}} f u * r u ≤ C` uniformly
for `v ≠ o`, then `∑' v ≠ o, (f v)^2 * r v` is summable. -/
theorem IsTree.IsFlow.summable_sq_mul_of_ancestor_sum_le [DecidableEq V] (hf : hG.IsFlow o f)
    {r : V → ℝ} (hr : ∀ v : V, v ≠ o → 0 ≤ r v) {C : ℝ} (hC : 0 ≤ C)
    (hpot : ∀ v : V, v ≠ o → ∑ u ∈ (hG.ancestorFinset o v).erase o, f u * r u ≤ C) :
    Summable fun v : {v : V // v ≠ o} ↦ (f v.1) ^ 2 * r v.1 :=
  summable_of_sum_le (c := C * f o) (fun v ↦ mul_nonneg (sq_nonneg _) (hr v.1 v.2))
    (flow_partial_sum_sq_mul_le hf hr hC hpot)

/-- **Potential-to-energy quantitative bound**: under a uniform path-potential bound `C ≥ 0`,
`∑' v ≠ o, (f v)^2 * r v ≤ C * f o`. -/
theorem IsTree.IsFlow.tsum_sq_mul_le_of_ancestor_sum_le [DecidableEq V] (hf : hG.IsFlow o f)
    {r : V → ℝ} (hr : ∀ v : V, v ≠ o → 0 ≤ r v) {C : ℝ} (hC : 0 ≤ C)
    (hpot : ∀ v : V, v ≠ o → ∑ u ∈ (hG.ancestorFinset o v).erase o, f u * r u ≤ C) :
    ∑' v : {v : V // v ≠ o}, (f v.1) ^ 2 * r v.1 ≤ C * f o :=
  (hf.summable_sq_mul_of_ancestor_sum_le hr hC hpot).tsum_le_of_sum_le
    (flow_partial_sum_sq_mul_le hf hr hC hpot)

/-- Exact flow conservation across any minimal vertex cutset for a `cap`-flow. -/
theorem IsTree.IsCapFlow.sum_cutset_eq_root (hf : hG.IsCapFlow o cap f) {C : Finset V}
    (hC : hG.IsMinimalCutset o C) : ∑ v ∈ C, f v = f o := hf.isFlow.sum_cutset_eq_root hC

/-- Weak max-flow min-cut duality for arbitrary capacities: `f o ≤ ∑ v ∈ C, cap v`. -/
theorem IsTree.IsCapFlow.root_le_sum_cutset (hf : hG.IsCapFlow o cap f) {C : Finset V}
    (hC : hG.IsMinimalCutset o C) : f o ≤ ∑ v ∈ C, cap v := by
  rw [← hf.sum_cutset_eq_root hC]; exact Finset.sum_le_sum fun v _ ↦ hf.le_cap v

end FlowOps

private noncomputable def dpCapGen (hG : G.IsTree) (o : V) (cap : V → ℝ) : ℕ → V → ℝ
  | 0, v => cap v
  | k + 1, v => min (cap v) (∑ w ∈ hG.childrenFinset o v, dpCapGen hG o cap k w)
private lemma dpCapGen_nonneg (hG : G.IsTree) (o : V) {cap : V → ℝ} (hcap : ∀ v, 0 ≤ cap v) :
    ∀ (k : ℕ) (v : V), 0 ≤ dpCapGen hG o cap k v
  | 0, v => hcap v
  | k + 1, v => le_min (hcap v) (Finset.sum_nonneg fun w _ ↦ dpCapGen_nonneg hG o hcap k w)
private lemma dpCapGen_le_cap (hG : G.IsTree) (o : V) (cap : V → ℝ) :
    ∀ (k : ℕ) (v : V), dpCapGen hG o cap k v ≤ cap v
  | 0, _ => le_rfl
  | _ + 1, _ => min_le_left _ _

section CutsetDPGen
variable [DecidableEq V]
private noncomputable def dpCutsetGen (hG : G.IsTree) (o : V) (cap : V → ℝ) : ℕ → V → Finset V
  | 0, v => {v}
  | k + 1, v => if cap v ≤ ∑ w ∈ hG.childrenFinset o v, dpCapGen hG o cap k w then {v}
      else (hG.childrenFinset o v).biUnion (dpCutsetGen hG o cap k)
private lemma dpCutsetGen_subset_sector (hG : G.IsTree) (o : V) (cap : V → ℝ) :
    ∀ (k : ℕ) (v u : V), u ∈ dpCutsetGen hG o cap k v → hG.IsAncestor o v u
  | 0, v, u, hu => by
      rw [dpCutsetGen, Finset.mem_singleton] at hu; exact hu ▸ hG.isAncestor_refl o v
  | k + 1, v, u, hu => by
      dsimp only [dpCutsetGen] at hu; split_ifs at hu with hle
      · rw [Finset.mem_singleton] at hu; exact hu ▸ hG.isAncestor_refl o v
      · obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp hu
        exact hG.isAncestor_trans (hG.mem_childrenFinset_iff.mp hw).isAncestor
          (dpCutsetGen_subset_sector hG o cap k w u huw)
private lemma dpCutsetGen_antichain (hG : G.IsTree) (o : V) (cap : V → ℝ) :
    ∀ (k : ℕ) (v u₁ u₂ : V), u₁ ∈ dpCutsetGen hG o cap k v → u₂ ∈ dpCutsetGen hG o cap k v →
      hG.IsAncestor o u₁ u₂ → u₁ = u₂
  | 0, _, _, _, h₁, h₂, _ => by
      rw [dpCutsetGen, Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm
  | k + 1, v, u₁, u₂, h₁, h₂, hanc => by
      dsimp only [dpCutsetGen] at h₁ h₂; split_ifs at h₁ h₂ with hle
      · rw [Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm
      · obtain ⟨w₁, hw₁, hu₁⟩ := Finset.mem_biUnion.mp h₁
        obtain ⟨w₂, hw₂, hu₂⟩ := Finset.mem_biUnion.mp h₂
        have hw12 : w₁ = w₂ := by_contra fun hne ↦ Set.disjoint_left.mp
          (hG.disjoint_sector_of_isChild_ne (hG.mem_childrenFinset_iff.mp hw₁)
            (hG.mem_childrenFinset_iff.mp hw₂) hne)
          (hG.isAncestor_trans (dpCutsetGen_subset_sector hG o cap k w₁ u₁ hu₁) hanc)
          (dpCutsetGen_subset_sector hG o cap k w₂ u₂ hu₂)
        subst hw12; exact dpCutsetGen_antichain hG o cap k w₁ u₁ u₂ hu₁ hu₂ hanc
private lemma dpCutsetGen_meets_isDownrayFrom (hG : G.IsTree) (o : V) (cap : V → ℝ) :
    ∀ (k : ℕ) (v : V) (r : ℕ → V),
      hG.IsDownrayFrom o v r → ∃ n ≤ k, r n ∈ dpCutsetGen hG o cap k v
  | 0, _, _, hr => ⟨0, le_rfl, by simp [dpCutsetGen, hr.1]⟩
  | k + 1, v, r, hr => by
      dsimp only [dpCutsetGen]; split_ifs with hle
      · exact ⟨0, Nat.zero_le _, by simp [hr.1]⟩
      · obtain ⟨m, hm, hmem⟩ := dpCutsetGen_meets_isDownrayFrom hG o cap k (r 1) _ (hr.shift 1)
        exact ⟨1 + m, by omega, Finset.mem_biUnion.mpr
          ⟨r 1, by rw [hG.mem_childrenFinset_iff, ← hr.1]; exact hr.2 0, hmem⟩⟩
private lemma sum_dpCutsetGen_eq_dpCapGen (hG : G.IsTree) (o : V) (cap : V → ℝ) :
    ∀ (k : ℕ) (v : V), ∑ u ∈ dpCutsetGen hG o cap k v, cap u = dpCapGen hG o cap k v
  | 0, v => by simp [dpCutsetGen, dpCapGen]
  | k + 1, v => by
      dsimp only [dpCutsetGen, dpCapGen]; split_ifs with hle
      · rw [Finset.sum_singleton, min_eq_left hle]
      · have hdisj : Set.PairwiseDisjoint (hG.childrenFinset o v : Set V)
            (dpCutsetGen hG o cap k) := fun w₁ hw₁ w₂ hw₂ hne ↦ Finset.disjoint_left.mpr
          fun u hu₁ hu₂ ↦ Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne
            (hG.mem_childrenFinset_iff.mp hw₁) (hG.mem_childrenFinset_iff.mp hw₂) hne)
            (dpCutsetGen_subset_sector hG o cap k w₁ u hu₁)
            (dpCutsetGen_subset_sector hG o cap k w₂ u hu₂)
        rw [Finset.sum_biUnion hdisj, min_eq_right (le_of_not_ge hle)]
        exact Finset.sum_congr rfl fun w _ ↦ sum_dpCutsetGen_eq_dpCapGen hG o cap k w
end CutsetDPGen

private noncomputable def dpFlowAuxGen (hG : G.IsTree) (o : V) (cap : V → ℝ) (N : ℕ) : ℕ → V → ℝ
  | 0, v => by classical exact if v = o then dpCapGen hG o cap N o else 0
  | d + 1, v =>
      let p := hG.treeParent o v
      let S := ∑ u ∈ hG.childrenFinset o p, dpCapGen hG o cap (N - (d + 1)) u
      if d + 1 ≤ N ∧ S ≠ 0 then
        (dpFlowAuxGen hG o cap N d p / S) * dpCapGen hG o cap (N - (d + 1)) v
      else 0

private noncomputable def dpFlowGen (hG : G.IsTree) (o : V) (cap : V → ℝ) (N : ℕ) (v : V) : ℝ :=
  dpFlowAuxGen hG o cap N (G.dist o v) v

private lemma dpFlowAuxGen_bounds (hG : G.IsTree) (o : V) {cap : V → ℝ}
    (hcap : ∀ v, 0 ≤ cap v) (N : ℕ) :
    ∀ (d : ℕ) (v : V), G.dist o v = d →
      0 ≤ dpFlowAuxGen hG o cap N d v ∧
        (d ≤ N → dpFlowAuxGen hG o cap N d v ≤ dpCapGen hG o cap (N - d) v) ∧
        dpFlowAuxGen hG o cap N d v ≤ cap v
  | 0, v, hd => by
      have := (hG.connected.dist_eq_zero_iff.mp hd).symm; subst v; classical
      simp only [dpFlowAuxGen, ↓reduceIte, Nat.sub_zero]
      exact ⟨dpCapGen_nonneg hG o hcap N o, fun _ ↦ le_rfl, dpCapGen_le_cap hG o cap N o⟩
  | d + 1, v, hd => by
      have hvne : v ≠ o := fun h ↦ by rw [h, dist_self] at hd; omega
      have hpar := hG.vertexLength_treeParent_add_one hvne
      rw [vertexLength_def, vertexLength_def, hd] at hpar
      obtain ⟨hp_nonneg, hp_le, _⟩ :=
        dpFlowAuxGen_bounds hG o hcap N d (hG.treeParent o v) (by omega)
      dsimp only [dpFlowAuxGen]; split_ifs with hcond
      · rcases hcond with ⟨hdN, hSne⟩
        let S := ∑ u ∈ hG.childrenFinset o (hG.treeParent o v), dpCapGen hG o cap (N - (d + 1)) u
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ ↦ dpCapGen_nonneg hG o hcap _ u
        have hp_le_S : dpFlowAuxGen hG o cap N d (hG.treeParent o v) ≤ S := (hp_le (by omega)).trans
          (by rw [show N - d = (N - (d + 1)) + 1 by omega]; exact min_le_right _ _)
        have hc0 := dpCapGen_nonneg hG o hcap (N - (d + 1)) v
        have hval : (dpFlowAuxGen hG o cap N d (hG.treeParent o v) / S) *
            dpCapGen hG o cap (N - (d + 1)) v ≤ dpCapGen hG o cap (N - (d + 1)) v := by
          simpa using mul_le_mul_of_nonneg_right
            ((div_le_one (lt_of_le_of_ne hS0 (Ne.symm hSne))).mpr hp_le_S) hc0
        exact ⟨mul_nonneg (div_nonneg hp_nonneg hS0) hc0, fun _ ↦ hval,
          hval.trans (dpCapGen_le_cap hG o cap (N - (d + 1)) v)⟩
      · exact ⟨le_rfl, fun _ ↦ dpCapGen_nonneg hG o hcap _ v, hcap v⟩

private lemma dpFlowGen_sum_children (hG : G.IsTree) (o : V) {cap : V → ℝ}
    (hcap : ∀ v, 0 ≤ cap v) {N : ℕ} {v : V} (hv : G.dist o v < N) :
    dpFlowGen hG o cap N v = ∑ w ∈ hG.childrenFinset o v, dpFlowGen hG o cap N w := by
  let d := G.dist o v
  let S := ∑ u ∈ hG.childrenFinset o v, dpCapGen hG o cap (N - (d + 1)) u
  have hterm : ∀ w ∈ hG.childrenFinset o v, dpFlowGen hG o cap N w =
      if d + 1 ≤ N ∧ S ≠ 0 then
        (dpFlowAuxGen hG o cap N d v / S) * dpCapGen hG o cap (N - (d + 1)) w
      else 0 := fun w hw ↦ by
    have hch := hG.mem_childrenFinset_iff.mp hw
    rw [dpFlowGen, (hG.isChild_iff_adj_and_dist_eq.mp hch).2]
    dsimp only [dpFlowAuxGen]; rw [hG.isAncestor_treeParent_of_isChild hch]
  rw [Finset.sum_congr rfl hterm]
  by_cases hS : S = 0
  · simp only [hS, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero]
    obtain ⟨h0, hle, _⟩ := dpFlowAuxGen_bounds hG o hcap N d v rfl
    exact le_antisymm ((hle hv.le).trans (by
      rw [show N - d = (N - (d + 1)) + 1 by omega]; exact (min_le_right _ _).trans_eq hS)) h0
  · simp only [show d + 1 ≤ N from hv, hS, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
      ← Finset.mul_sum]; exact (div_mul_cancel₀ _ hS).symm

/-- **General-Capacity Max-Flow Min-Cut Duality on Trees**: on any locally finite rooted tree
`(G, o)` with nonnegative vertex capacities `cap : V → ℝ`, there exists a `cap`-flow `f` whose
root value equals `⨅ C, ∑ v ∈ C, cap v` over all minimal vertex cutsets `C`. -/
theorem IsTree.exists_isCapFlow_root_eq_iInf_cutset (hG : G.IsTree) (o : V) {cap : V → ℝ}
    (hcap : ∀ v, 0 ≤ cap v) :
    ∃ f : V → ℝ, hG.IsCapFlow o cap f ∧
      f o = ⨅ C : {C : Finset V // hG.IsMinimalCutset o C}, ∑ v ∈ C.1, cap v := by
  classical
  let K : Set (V → ℝ) := Set.pi Set.univ fun v ↦ Set.Icc (0 : ℝ) (cap v)
  have hleK : Filter.map (dpFlowGen hG o cap) Filter.atTop ≤ Filter.principal K :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N v _ ↦
      let ⟨h0, _, hle⟩ := dpFlowAuxGen_bounds hG o hcap N (G.dist o v) v rfl; ⟨h0, hle⟩))
  obtain ⟨f, hfK, hfcl⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_clusterPt hleK
  have : (𝓝 f ⊓ Filter.map (dpFlowGen hG o cap) Filter.atTop).NeBot := hfcl
  have hf : hG.IsCapFlow o cap f := fun v ↦ by
    refine ⟨(hfK v trivial).1, ?_, (hfK v trivial).2⟩
    let g : (V → ℝ) → ℝ := fun h ↦ h v - ∑ w ∈ hG.childrenFinset o v, h w
    have hg : Continuous g := by fun_prop
    have hev : ∀ᶠ y in 𝓝 f ⊓ Filter.map (dpFlowGen hG o cap) Filter.atTop, (0 : ℝ) = g y :=
      ((Filter.eventually_map (m := dpFlowGen hG o cap) (P := fun y ↦ (0 : ℝ) = g y)).mpr
        (Filter.eventually_atTop.mpr ⟨G.dist o v + 1, fun _ hN ↦
          (sub_eq_zero.mpr (dpFlowGen_sum_children hG o hcap (by omega))).symm⟩)).filter_mono
        inf_le_right
    exact sub_eq_zero.mp (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left inf_le_left)
      (tendsto_const_nhds.congr' hev))
  have : Nonempty {C : Finset V // hG.IsMinimalCutset o C} :=
    ⟨⟨{o}, hG.isMinimalCutset_singleton_root o⟩⟩
  refine ⟨f, hf, le_antisymm (le_ciInf fun C ↦ hf.root_le_sum_cutset C.2) ?_⟩
  have hge_ev : ∀ᶠ y in 𝓝 f ⊓ Filter.map (dpFlowGen hG o cap) Filter.atTop,
      (⨅ C : {C : Finset V // hG.IsMinimalCutset o C}, ∑ v ∈ C.1, cap v) ≤ y o :=
    ((Filter.eventually_map (m := dpFlowGen hG o cap)).mpr (Filter.Eventually.of_forall fun N ↦ by
      have hcut : hG.IsMinimalCutset o (dpCutsetGen hG o cap N o) :=
        ⟨fun u hu v hv huv ↦ dpCutsetGen_antichain hG o cap N o u v hu hv huv,
          fun r hr ↦ let ⟨n, _, hn⟩ := dpCutsetGen_meets_isDownrayFrom hG o cap N o r hr; ⟨n, hn⟩⟩
      rw [show dpFlowGen hG o cap N o = dpCapGen hG o cap N o by simp [dpFlowGen, dpFlowAuxGen],
        ← sum_dpCutsetGen_eq_dpCapGen hG o cap N o]
      exact ciInf_le (capCutsetSum_bddBelow hG o hcap) ⟨_, hcut⟩)).filter_mono inf_le_right
  exact ge_of_tendsto ((continuous_apply o).continuousAt.tendsto.mono_left inf_le_left) hge_ev

/-- **Non-Root Cutset Max-Flow Min-Cut Duality on Trees**: given nonnegative capacities `cap v` on
all non-root vertices `v ≠ o`, there exists a flow `f` bounded by `cap` on `V \ {o}` whose root
value equals `⨅ C, ∑ v ∈ C, cap v` over all non-root minimal vertex cutsets `C`. -/
theorem IsTree.exists_isFlow_root_eq_iInf_nonRootCutset (hG : G.IsTree) (o : V) {cap : V → ℝ}
    (hcap : ∀ v, v ≠ o → 0 ≤ cap v) :
    ∃ f : V → ℝ, hG.IsFlow o f ∧ (∀ v, v ≠ o → f v ≤ cap v) ∧
      f o = ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C}, ∑ v ∈ C.1, cap v := by
  classical
  let cap' : V → ℝ := fun v ↦ if v = o then ∑ w ∈ hG.childrenFinset o o, cap w else cap v
  have hcap' : ∀ v, 0 ≤ cap' v := fun v ↦ by
    dsimp only [cap']; split_ifs with hv
    · exact Finset.sum_nonneg fun w hw ↦ hcap w (hG.mem_childrenFinset_iff.mp hw).ne_root
    · exact hcap v hv
  obtain ⟨f, hf, hfo⟩ := hG.exists_isCapFlow_root_eq_iInf_cutset o hcap'
  have : Nonempty {C : Finset V // hG.IsMinimalCutset o C} :=
    ⟨⟨{o}, hG.isMinimalCutset_singleton_root o⟩⟩
  have := nonempty_nonRootCutset hG o
  have hiInf_eq : (⨅ C : {C : Finset V // hG.IsMinimalCutset o C}, ∑ v ∈ C.1, cap' v) =
      ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C}, ∑ v ∈ C.1, cap v := by
    refine le_antisymm (le_ciInf fun C ↦ ?_) (le_ciInf fun C ↦ ?_)
    · have hsum : ∑ v ∈ C.1, cap' v = ∑ v ∈ C.1, cap v :=
        Finset.sum_congr rfl fun v hv ↦ by simp [cap', C.2.ne_root_of_mem hv]
      exact hsum ▸ ciInf_le (capCutsetSum_bddBelow hG o hcap') ⟨C.1, C.2.1⟩
    · by_cases ho : o ∈ C.1
      · have hEq : C.1 = {o} := by
          ext v; simp only [Finset.mem_singleton]
          exact ⟨fun hv ↦ (C.2.1 o ho v hv (hG.isAncestor_root o v)).symm, fun h ↦ h ▸ ho⟩
        rw [hEq, Finset.sum_singleton]
        simp only [cap', ↓reduceIte, ← hG.levelFinset_one_eq_childrenFinset]
        exact ciInf_le (nonRootCutsetSum_bddBelow hG o hcap)
          ⟨_, hG.isNonRootMinimalCutset_levelFinset o le_rfl⟩
      · have hsum : ∑ v ∈ C.1, cap' v = ∑ v ∈ C.1, cap v :=
          Finset.sum_congr rfl fun v hv ↦ by
            have hvne : v ≠ o := fun h ↦ ho (h ▸ hv); simp [cap', hvne]
        exact hsum.symm ▸ ciInf_le (nonRootCutsetSum_bddBelow hG o hcap) ⟨C.1, C.2, ho⟩
  exact ⟨f, hf.isFlow, fun v hv ↦ by simpa [cap', hv] using hf.le_cap v, hfo.trans hiInf_eq⟩

end FlowsAndCapFlows

/-! ### Branching-Ruin Number on Rooted Trees -/

section BranchingRuinNumber
variable {V : Type*} {G : SimpleGraph V}

/-- The *branching-ruin number* of a rooted tree `(G, o)` in `ℝ≥0∞`:
$\sup\{\gamma > 0 : \inf_C \sum_{v \in C} d(o, v)^{-\gamma} > 0\}$ over non-root minimal vertex
cutsets `C`. -/
noncomputable def IsTree.branchingRuinNumber (hG : G.IsTree) (o : V) : ℝ≥0∞ :=
  ⨆ (γ : ℝ) (_ : 0 < γ) (_ : 0 < ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
    ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ)), ENNReal.ofReal γ

/-- Definitional unfolding of `SimpleGraph.IsTree.branchingRuinNumber`. -/
theorem IsTree.branchingRuinNumber_def (hG : G.IsTree) (o : V) :
    hG.branchingRuinNumber o = ⨆ (γ : ℝ) (_ : 0 < γ)
      (_ : 0 < ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
        ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ)), ENNReal.ofReal γ := rfl

private lemma rpow_cutsetSum_bddBelow (hG : G.IsTree) (o : V) (γ : ℝ) :
    BddBelow (Set.range fun C : {C : Finset V // hG.IsNonRootMinimalCutset o C} ↦
      ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ)) :=
  nonRootCutsetSum_bddBelow hG o fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Every finite rooted tree has branching-ruin number `0`. -/
theorem IsTree.branchingRuinNumber_eq_zero_of_finite (hG : G.IsTree) [Finite V] (o : V) :
    hG.branchingRuinNumber o = 0 := by
  rw [hG.branchingRuinNumber_def]
  have hempty : hG.IsNonRootMinimalCutset o ∅ :=
    ⟨⟨fun _ hu ↦ (Finset.notMem_empty _ hu).elim,
      fun r hr ↦ (hG.not_exists_isDownray_of_finite o ⟨r, hr⟩).elim⟩, Finset.notMem_empty o⟩
  refine le_antisymm (iSup_le fun γ ↦ iSup_le fun _ ↦ iSup_le fun hpos ↦ ?_) bot_le
  have hle0 := ciInf_le (rpow_cutsetSum_bddBelow hG o γ) ⟨∅, hempty⟩
  simp only [Finset.sum_empty] at hle0; linarith

section LocallyFiniteBranchingRuin
variable [G.LocallyFinite]

private lemma iInf_nonRootCutset_rpow_anti (hG : G.IsTree) (o : V) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) :
    (⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C}, ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ₂)) ≤
      ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
        ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ₁) := by
  have := nonempty_nonRootCutset hG o
  refine ciInf_mono (rpow_cutsetSum_bddBelow hG o γ₂) fun C ↦ Finset.sum_le_sum fun v hv ↦
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast C.2.dist_pos_of_mem hv) (neg_le_neg hle)

/-- Below the branching-ruin number, the infimal polynomial cutset sum is strictly positive. -/
theorem IsTree.iInf_nonRootCutset_rpow_pos_of_lt_branchingRuinNumber (hG : G.IsTree) (o : V)
    {γ : ℝ} (hlt : ENNReal.ofReal γ < hG.branchingRuinNumber o) :
    0 < ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
      ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ) := by
  rw [hG.branchingRuinNumber_def] at hlt
  obtain ⟨γ', hlt₁⟩ := lt_iSup_iff.mp hlt; obtain ⟨hγ'pos, hlt₂⟩ := lt_iSup_iff.mp hlt₁
  obtain ⟨hinf', hof⟩ := lt_iSup_iff.mp hlt₂
  exact lt_of_lt_of_le hinf'
    (iInf_nonRootCutset_rpow_anti hG o ((ENNReal.ofReal_lt_ofReal_iff hγ'pos).mp hof).le)

/-- For any exponent `γ` strictly below the branching-ruin number, there exists a nonzero flow
bounded on `V \ {o}` by `d(o, v)^(-γ)`. -/
theorem IsTree.exists_rpow_flow_of_lt_branchingRuinNumber (hG : G.IsTree) (o : V) {γ : ℝ}
    (hlt : ENNReal.ofReal γ < hG.branchingRuinNumber o) :
    ∃ θ : V → ℝ, hG.IsFlow o θ ∧ 0 < θ o ∧ ∀ v : V, v ≠ o → θ v ≤ (G.dist o v : ℝ) ^ (-γ) := by
  obtain ⟨θ, hθ, hθle, hθo⟩ := hG.exists_isFlow_root_eq_iInf_nonRootCutset o
    (cap := fun v ↦ (G.dist o v : ℝ) ^ (-γ)) fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨θ, hθ, hθo.symm ▸ hG.iInf_nonRootCutset_rpow_pos_of_lt_branchingRuinNumber o hlt, hθle⟩

/-- Below the branching-ruin number, there exists an intermediate positive exponent `γ > α` still
below `hG.branchingRuinNumber o` admitting a nonzero flow bounded by `d(o, v)^(-γ)`. -/
theorem IsTree.exists_between_rpow_flow_of_lt_branchingRuinNumber (hG : G.IsTree) (o : V) {α : ℝ}
    (hlt : ENNReal.ofReal α < hG.branchingRuinNumber o) :
    ∃ γ : ℝ, α < γ ∧ 0 < γ ∧ ENNReal.ofReal γ < hG.branchingRuinNumber o ∧
      ∃ θ : V → ℝ, hG.IsFlow o θ ∧ 0 < θ o ∧ ∀ v : V, v ≠ o → θ v ≤ (G.dist o v : ℝ) ^ (-γ) := by
  rw [hG.branchingRuinNumber_def] at hlt
  obtain ⟨γ', hlt₁⟩ := lt_iSup_iff.mp hlt; obtain ⟨hγ'pos, hlt₂⟩ := lt_iSup_iff.mp hlt₁
  obtain ⟨hinf', hof⟩ := lt_iSup_iff.mp hlt₂
  have hmax : max α 0 < γ' := max_lt ((ENNReal.ofReal_lt_ofReal_iff hγ'pos).mp hof) hγ'pos
  let γ : ℝ := (max α 0 + γ') / 2
  have hγ_lt : ENNReal.ofReal γ < hG.branchingRuinNumber o :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hγ'pos).mpr (by dsimp only [γ]; linarith))
      (by rw [hG.branchingRuinNumber_def]
          exact le_iSup_of_le γ' (le_iSup_of_le hγ'pos (le_iSup_of_le hinf' le_rfl)))
  exact ⟨γ, by dsimp only [γ]; linarith [le_max_left α 0],
    by dsimp only [γ]; linarith [le_max_right α 0], hγ_lt,
    hG.exists_rpow_flow_of_lt_branchingRuinNumber o hγ_lt⟩

/-- Above the branching-ruin number, the infimal polynomial cutset sum vanishes. -/
theorem IsTree.iInf_nonRootCutset_rpow_eq_zero_of_branchingRuinNumber_lt (hG : G.IsTree) (o : V)
    {γ : ℝ} (hγ : 0 < γ) (hgt : hG.branchingRuinNumber o < ENNReal.ofReal γ) :
    ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
      ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ) = 0 := by
  have := nonempty_nonRootCutset hG o
  refine le_antisymm ?_ (le_ciInf fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_contra hpos; push Not at hpos
  refine not_lt_of_ge (a := ENNReal.ofReal γ) (b := hG.branchingRuinNumber o) ?_ hgt
  rw [hG.branchingRuinNumber_def]
  exact le_iSup_of_le γ (le_iSup_of_le hγ (le_iSup_of_le hpos le_rfl))

/-- Above the branching-ruin number, non-root minimal vertex cutsets have arbitrarily small
polynomial capacity sum. -/
theorem IsTree.exists_nonRootCutset_rpow_sum_lt_of_branchingRuinNumber_lt (hG : G.IsTree) (o : V)
    {γ ε : ℝ} (hγ : 0 < γ) (hgt : hG.branchingRuinNumber o < ENNReal.ofReal γ) (hε : 0 < ε) :
    ∃ C : Finset V, hG.IsNonRootMinimalCutset o C ∧ ∑ v ∈ C, (G.dist o v : ℝ) ^ (-γ) < ε := by
  have := nonempty_nonRootCutset hG o
  obtain ⟨C, hClt⟩ := (ciInf_lt_iff (rpow_cutsetSum_bddBelow hG o γ)).mp
    (by rwa [hG.iInf_nonRootCutset_rpow_eq_zero_of_branchingRuinNumber_lt o hγ hgt])
  exact ⟨C.1, C.2, hClt⟩

/-- If `hG.branchingRuinNumber o < ENNReal.ofReal α` with `0 < α`, there exists `0 < γ < α`
strictly above `hG.branchingRuinNumber o` at which the infimal polynomial cutset sum vanishes. -/
theorem IsTree.exists_between_iInf_nonRootCutset_rpow_eq_zero (hG : G.IsTree) (o : V) {α : ℝ}
    (hα : 0 < α) (hgt : hG.branchingRuinNumber o < ENNReal.ofReal α) :
    ∃ γ : ℝ, 0 < γ ∧ γ < α ∧ hG.branchingRuinNumber o < ENNReal.ofReal γ ∧
      ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
        ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ) = 0 := by
  have hne := ne_top_of_lt hgt; let b := (hG.branchingRuinNumber o).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hba : b < α := (ENNReal.ofReal_lt_ofReal_iff hα).mp
    (by simpa [b, ENNReal.ofReal_toReal hne] using hgt)
  let γ := (b + α) / 2; have hγpos : 0 < γ := by dsimp only [γ]; linarith
  have hbrr_lt : hG.branchingRuinNumber o < ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_toReal hne]; exact (ENNReal.ofReal_lt_ofReal_iff hγpos).mpr
      (by dsimp only [γ, b]; linarith)
  exact ⟨γ, hγpos, by dsimp only [γ]; linarith, hbrr_lt,
    hG.iInf_nonRootCutset_rpow_eq_zero_of_branchingRuinNumber_lt o hγpos hbrr_lt⟩

/-- Any locally finite rooted tree with exponential branching number strictly exceeding `1` has
infinite branching-ruin number (`⊤`). -/
theorem IsTree.branchingRuinNumber_eq_top_of_one_lt_branchingNumber (hG : G.IsTree) (o : V)
    (hbr : 1 < hG.branchingNumber o) : hG.branchingRuinNumber o = ⊤ := by
  obtain ⟨β, h1β, _, f, hf, hfo⟩ :=
    hG.exists_between_isLambdaFlow_of_lt_branchingNumber o zero_lt_one (by simpa using hbr)
  have hβpos : 0 < β := lt_trans zero_lt_one h1β
  have hle_forall : ∀ γ : ℝ, 0 < γ → ENNReal.ofReal γ ≤ hG.branchingRuinNumber o := fun γ hγ ↦ by
    let k := Nat.ceil γ; let g : ℕ → ℝ := fun m ↦ (m : ℝ) ^ k / β ^ m
    have hg0 : ∀ m : ℕ, 0 ≤ g m := fun m ↦
      div_nonneg (pow_nonneg (Nat.cast_nonneg m) k) (pow_nonneg hβpos.le m)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp (tendsto_pow_const_div_const_pow_of_one_lt k h1β)).2 1 zero_lt_one)
    let M : ℝ := 1 + ∑ n ∈ Finset.range N, g n
    have hMpos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ ↦ hg0 m)
    have hbound : ∀ n : ℕ, g n ≤ M := fun n ↦ by
      by_cases hn : N ≤ n
      · linarith [hN n hn, Finset.sum_nonneg (s := Finset.range N) fun m _ ↦ hg0 m]
      · linarith [Finset.single_le_sum (f := g) (fun m _ ↦ hg0 m)
          (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))]
    have hcut_pos : 0 < ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
        ∑ v ∈ C.1, (G.dist o v : ℝ) ^ (-γ) := by
      have := nonempty_nonRootCutset hG o
      refine lt_of_lt_of_le (div_pos hfo hMpos) (le_ciInf fun C ↦ ?_)
      rw [div_le_iff₀ hMpos, ← hf.sum_cutset_eq_root C.2.1, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hd1 : (1 : ℝ) ≤ (G.dist o v : ℝ) := by exact_mod_cast C.2.dist_pos_of_mem hv
      have hdpos : (0 : ℝ) < (G.dist o v : ℝ) := lt_of_lt_of_le zero_lt_one hd1
      have hdiv_le : β⁻¹ ^ G.dist o v ≤ (G.dist o v : ℝ) ^ (-((k : ℝ))) * M := by
        rw [inv_pow, Real.rpow_neg hdpos.le, Real.rpow_natCast, inv_mul_eq_div,
          le_div_iff₀ (pow_pos hdpos k), mul_comm, ← div_eq_mul_inv]; exact hbound (G.dist o v)
      exact (hf.le_inv_pow v).trans (hdiv_le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg (Nat.le_ceil γ))) hMpos.le))
    rw [hG.branchingRuinNumber_def]
    exact le_iSup_of_le γ (le_iSup_of_le hγ (le_iSup_of_le hcut_pos le_rfl))
  by_contra hne
  let b := (hG.branchingRuinNumber o).toReal; have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hlt : hG.branchingRuinNumber o < ENNReal.ofReal (b + 1) := by
    rw [← ENNReal.ofReal_toReal hne]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
      (by linarith)
  exact not_lt_of_ge (hle_forall (b + 1) (by linarith)) hlt

end LocallyFiniteBranchingRuin
end BranchingRuinNumber

/-! ### Tree Bond Connectivity, Quasi-Independence, Adapted Resistances, and Lyons' Criterion -/

section TreeBondEvents
variable {V : Type*} {G : SimpleGraph V}

private lemma uniquePath_eq_of_bondPath (hG : G.IsTree) {o v : V} (ω : G.edgeSet → Bool)
    (q : (G.bondOpenGraph ω).Path o v) :
    q.1.map (Hom.ofLE (G.bondOpenGraph_le ω)) = hG.uniquePath o v :=
  hG.uniquePath_eq_of_isPath (Walk.IsPath.mk'
    (by rw [Walk.support_map]; exact q.2.support_nodup.map Function.injective_id))

private lemma reachable_bondOpenGraph_of_walk {u v : V} (ω : G.edgeSet → Bool) (p : G.Walk u v)
    (hp : ∀ e : G.edgeSet, e.1 ∈ p.edges → ω e = true) : (G.bondOpenGraph ω).Reachable u v := by
  induction p with
  | nil => exact .rfl
  | @cons a b _ hab _ ih =>
    exact (Adj.reachable ((G.bondOpenGraph_adj ω a b).mpr
      ⟨hab, hp ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ (by simp)⟩)).trans
      (ih fun e he ↦ hp e (List.mem_cons_of_mem _ he))

/-- Every vertex is connected to itself in every bond configuration. -/
@[simp] theorem IsTree.bondConnEvent_self (hG : G.IsTree) (o : V) :
    G.bondConnEvent o o = Set.univ := by let _ := hG; ext ω; simp
/-- Connectivity from `o` to `v` in a tree implies connectivity from `o` to every ancestor `u`. -/
theorem IsTree.bondConnEvent_subset_of_isAncestor (hG : G.IsTree) {o u v : V}
    (huv : hG.IsAncestor o u v) : G.bondConnEvent o v ⊆ G.bondConnEvent o u := by
  classical
  intro ω hω; obtain ⟨p⟩ := (G.mem_bondConnEvent o v ω).mp hω; let q := p.toPath
  have hu : u ∈ q.1.support := by
    have hmem : u ∈ (q.1.map (Hom.ofLE (G.bondOpenGraph_le ω))).support :=
      (uniquePath_eq_of_bondPath hG ω q).symm ▸ huv
    rw [Walk.support_map] at hmem; simpa using hmem
  exact ⟨q.1.takeUntil u hu⟩
/-- Connectivity from `o` to `v` implies connectivity from `o` to `hG.treeParent o v`. -/
theorem IsTree.bondConnEvent_subset_treeParent (hG : G.IsTree) (o v : V) :
    G.bondConnEvent o v ⊆ G.bondConnEvent o (hG.treeParent o v) := by
  by_cases hv : v = o
  · subst hv; rw [hG.treeParent_root]
  · exact hG.bondConnEvent_subset_of_isAncestor (hG.treeParent_isAncestor hv)
/-- Simultaneous connectivity from `o` to `x` and `y` implies connectivity from `o` to `x ∧_o y`. -/
theorem IsTree.bondConnEvent_inter_subset_confluent (hG : G.IsTree) (o x y : V) :
    G.bondConnEvent o x ∩ G.bondConnEvent o y ⊆ G.bondConnEvent o (hG.confluent o x y) :=
  Set.inter_subset_left.trans (hG.bondConnEvent_subset_of_isAncestor
    (hG.confluent_isAncestor_left o x y))

private lemma mem_bondConnEvent_iff_forall_edges (hG : G.IsTree) (o v : V)
    (ω : G.edgeSet → Bool) :
    ω ∈ G.bondConnEvent o v ↔
      ∀ e : G.edgeSet, e.1 ∈ (hG.uniquePath o v).edges → ω e = true := by
  classical
  refine ⟨fun hω e he ↦ ?_, fun hall ↦ reachable_bondOpenGraph_of_walk ω (hG.uniquePath o v) hall⟩
  obtain ⟨p⟩ := (G.mem_bondConnEvent o v ω).mp hω; let q := p.toPath
  have hmem : e.1 ∈ q.1.edges := by
    rw [← uniquePath_eq_of_bondPath hG ω q, Walk.edges_map] at he; simpa using he
  rcases e with ⟨e', _⟩; induction e' using Sym2.ind with | _ a b =>
    exact ((G.bondOpenGraph_adj ω a b).mp (Walk.adj_of_mem_edges q.1 hmem)).2

/-- For `v ≠ o` in a tree, `o` connects to `v` iff `o` connects to `treeParent o v` and the parent
edge `{treeParent o v, v}` is open. -/
theorem IsTree.mem_bondConnEvent_iff_treeParent_and_edge (hG : G.IsTree) {o v : V} (hv : v ≠ o)
    (ω : G.edgeSet → Bool) :
    ω ∈ G.bondConnEvent o v ↔
      ω ∈ G.bondConnEvent o (hG.treeParent o v) ∧
        ω ⟨s(hG.treeParent o v, v), G.mem_edgeSet.mpr (hG.adj_treeParent hv)⟩ = true := by
  have hch := hG.isChild_treeParent hv
  have hconcat := hG.isAcyclic.path_concat (hG.uniquePath_isPath o (hG.treeParent o v))
    (hG.uniquePath_isPath o v) hch.adj hch.isAncestor
  rw [mem_bondConnEvent_iff_forall_edges hG, mem_bondConnEvent_iff_forall_edges hG, hconcat,
    Walk.edges_concat, List.concat_eq_append]
  let pe : G.edgeSet := ⟨s(hG.treeParent o v, v), G.mem_edgeSet.mpr (hG.adj_treeParent hv)⟩
  refine ⟨fun hall ↦ ⟨fun e he ↦ hall e (List.mem_append_left _ he),
      hall pe (List.mem_append_right _ (by simp [pe]))⟩,
    fun ⟨hp, he⟩ e hmem ↦ (List.mem_append.mp hmem).elim (hp e) fun hEq ↦
      (Subtype.ext (List.mem_singleton.mp hEq) : e = pe) ▸ he⟩

/-- On a locally finite rooted tree, every infinite open cluster at `o` meets every minimal
vertex cutset `C`. -/
theorem IsTree.bondInfClusterEvent_subset_iUnion_cutset (hG : G.IsTree) [G.LocallyFinite] {o : V}
    {C : Finset V} (hC : hG.IsMinimalCutset o C) :
    G.bondInfClusterEvent o ⊆ ⋃ v ∈ C, G.bondConnEvent o v := by
  intro ω hω
  obtain ⟨r, hr, hrcl⟩ := hG.exists_isDownrayFrom_of_infinite_ancestorClosed
    (by rw [hG.sector_root]; exact Set.subset_univ _) hω (G.self_mem_bondCluster ω o)
    (fun _ hu _ _ hwu ↦ hG.bondConnEvent_subset_of_isAncestor hwu hu)
  obtain ⟨n, hn⟩ := hC.2 r hr; exact Set.mem_biUnion hn (hrcl n)

/-- On a locally finite rooted tree, `G.bondInfClusterEvent o` equals the decreasing intersection
over `n : ℕ` of the events that `o` connects to level `n`. -/
theorem IsTree.bondInfClusterEvent_eq_iInter_levelFinset (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    G.bondInfClusterEvent o = ⋂ n : ℕ, ⋃ v ∈ hG.levelFinset o n, G.bondConnEvent o v := by
  refine Set.Subset.antisymm (Set.subset_iInter fun n ↦
    hG.bondInfClusterEvent_subset_iUnion_cutset (hG.isMinimalCutset_levelFinset o n)) fun ω hω ↦ ?_
  rw [Set.mem_iInter] at hω
  have hex : ∀ n : ℕ, ∃ v : V, G.dist o v = n ∧ v ∈ G.bondCluster ω o := fun n ↦
    let ⟨v, hv, hconn⟩ := Set.mem_iUnion₂.mp (hω n); ⟨v, hG.mem_levelFinset_iff.mp hv, hconn⟩
  have hfinj : Function.Injective (fun n ↦ Classical.choose (hex n)) := fun m n hmn ↦ by
    rw [← (Classical.choose_spec (hex m)).1, ← (Classical.choose_spec (hex n)).1]
    exact congrArg (G.dist o) hmn
  exact (Set.infinite_range_of_injective hfinj).mono
    (by rintro _ ⟨n, rfl⟩; exact (Classical.choose_spec (hex n)).2)

private lemma antitone_levelConnEvent (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    Antitone (fun n : ℕ ↦ ⋃ v ∈ hG.levelFinset o n, G.bondConnEvent o v) :=
  antitone_nat_of_succ_le fun n ω hω ↦ by
    obtain ⟨v, hv, hconn⟩ := Set.mem_iUnion₂.mp hω
    have hdv := hG.mem_levelFinset_iff.mp hv
    have hvne : v ≠ o := fun h ↦ by rw [h, dist_self] at hdv; omega
    have hp := hG.vertexLength_treeParent_add_one hvne
    rw [vertexLength_def, vertexLength_def, hdv] at hp
    exact Set.mem_iUnion₂.mpr ⟨hG.treeParent o v, hG.mem_levelFinset_iff.mpr (by omega),
      hG.bondConnEvent_subset_treeParent o v hconn⟩

/-- A bond percolation measure `Q` on a rooted tree `(G, o)` is *quasi-independent* if there exists
`M > 0` such that for all `x, y : V`,
`Q(o ↔ x, o ↔ y) * Q(o ↔ x ∧_o y) ≤ M * Q(o ↔ x) * Q(o ↔ y)`. -/
def IsTree.IsQuasiIndepBondPercolation (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ x y : V,
    Q.real (G.bondConnEvent o x ∩ G.bondConnEvent o y) *
        Q.real (G.bondConnEvent o (hG.confluent o x y)) ≤
      M * Q.real (G.bondConnEvent o x) * Q.real (G.bondConnEvent o y)
/-- Definitional unfolding of `SimpleGraph.IsTree.IsQuasiIndepBondPercolation`. -/
theorem IsTree.isQuasiIndepBondPercolation_def (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) :
    hG.IsQuasiIndepBondPercolation o Q = (∃ M : ℝ, 0 < M ∧ ∀ x y : V,
      Q.real (G.bondConnEvent o x ∩ G.bondConnEvent o y) *
          Q.real (G.bondConnEvent o (hG.confluent o x y)) ≤
        M * Q.real (G.bondConnEvent o x) * Q.real (G.bondConnEvent o y)) := rfl
theorem IsTree.isQuasiIndepBondPercolation_iff (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) :
    hG.IsQuasiIndepBondPercolation o Q ↔ ∃ M : ℝ, 0 < M ∧ ∀ x y : V,
      Q.real (G.bondConnEvent o x ∩ G.bondConnEvent o y) *
          Q.real (G.bondConnEvent o (hG.confluent o x y)) ≤
        M * Q.real (G.bondConnEvent o x) * Q.real (G.bondConnEvent o y) := Iff.rfl

/-- Conditional-probability form of `IsQuasiIndepBondPercolation` when all root connection
probabilities are strictly positive. -/
theorem IsTree.isQuasiIndepBondPercolation_iff_cond (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) (hpos : ∀ v : V, 0 < Q.real (G.bondConnEvent o v)) :
    hG.IsQuasiIndepBondPercolation o Q ↔
      ∃ M : ℝ, 0 < M ∧ ∀ x y : V,
        Q.real (G.bondConnEvent o x ∩ G.bondConnEvent o y) /
            Q.real (G.bondConnEvent o (hG.confluent o x y)) ≤
          M * (Q.real (G.bondConnEvent o x) / Q.real (G.bondConnEvent o (hG.confluent o x y))) *
            (Q.real (G.bondConnEvent o y) / Q.real (G.bondConnEvent o (hG.confluent o x y))) := by
  rw [hG.isQuasiIndepBondPercolation_iff]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_
  set c := Q.real (G.bondConnEvent o (hG.confluent o x y)); have hc : 0 < c := hpos _
  rw [show Q.real (G.bondConnEvent o x ∩ G.bondConnEvent o y) / c =
      (Q.real (G.bondConnEvent o x ∩ G.bondConnEvent o y) * c) / c ^ 2 by field_simp [hc.ne'],
    show M * (Q.real (G.bondConnEvent o x) / c) * (Q.real (G.bondConnEvent o y) / c) =
      (M * Q.real (G.bondConnEvent o x) * Q.real (G.bondConnEvent o y)) / c ^ 2 by
      field_simp [hc.ne'], div_le_div_iff_of_pos_right (sq_pos_of_pos hc)]

private lemma bondMeasure_real_inter_edges (G : SimpleGraph V) (p : unitInterval)
    (F : Finset G.edgeSet) :
    (G.bondMeasure p).real (⋂ e ∈ F, {ω : G.edgeSet → Bool | ω e = true}) = (p : ℝ) ^ F.card := by
  have hind := iIndepFun_eval_bernoulliProdMeasure (ι := G.edgeSet) (fun _ ↦ p)
  rw [show (⋂ e ∈ F, {ω : G.edgeSet → Bool | ω e = true}) =
      ⋂ e ∈ F, (fun ω : G.edgeSet → Bool ↦ ω e) ⁻¹' {true} by ext ω; simp,
    G.bondMeasure_def, bernoulliHomMeasure_def, measureReal_def,
    hind.measure_inter_preimage_eq_mul F (fun _ _ ↦ measurableSet_singleton true),
    ENNReal.toReal_prod]
  exact (Finset.prod_congr rfl fun e _ ↦ by
    rw [← measureReal_def]
    exact bernoulliProdMeasure_real_eval_true (fun _ : G.edgeSet ↦ p) e).trans (Finset.prod_const _)

private noncomputable def uniquePathEdgeFinset (hG : G.IsTree) (o v : V) : Finset G.edgeSet := by
  classical exact ((hG.uniquePath o v).edges.attach.map fun e ↦
    ⟨e.1, (hG.uniquePath o v).edges_subset_edgeSet e.2⟩).toFinset

private lemma mem_uniquePathEdgeFinset_iff (hG : G.IsTree) (o v : V) (e : G.edgeSet) :
    e ∈ uniquePathEdgeFinset hG o v ↔ e.1 ∈ (hG.uniquePath o v).edges := by
  classical
  simp only [uniquePathEdgeFinset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun ⟨_, he, hEq⟩ ↦ hEq ▸ he, fun he ↦ ⟨e.1, he, Subtype.ext rfl⟩⟩

private lemma card_uniquePathEdgeFinset (hG : G.IsTree) (o v : V) :
    (uniquePathEdgeFinset hG o v).card = G.dist o v := by
  classical
  have hnodup : ((hG.uniquePath o v).edges.attach.map fun e ↦
      (⟨e.1, (hG.uniquePath o v).edges_subset_edgeSet e.2⟩ : G.edgeSet)).Nodup :=
    List.Nodup.map (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
      (List.nodup_attach.mpr (hG.uniquePath_isPath o v).isTrail.edges_nodup)
  rw [uniquePathEdgeFinset, List.toFinset_card_of_nodup hnodup, List.length_map,
    List.length_attach, Walk.length_edges, hG.uniquePath_length_eq_dist]

private lemma uniquePathEdgeFinset_inter_eq_confluent (hG : G.IsTree) [DecidableEq V] (o x y : V) :
    uniquePathEdgeFinset hG o x ∩ uniquePathEdgeFinset hG o y =
      uniquePathEdgeFinset hG o (hG.confluent o x y) := by
  ext e; simp only [Finset.mem_inter, mem_uniquePathEdgeFinset_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun hc ↦
    ⟨by rw [← hG.uniquePath_append_of_mem_support (hG.confluent_isAncestor_left o x y),
        Walk.edges_append]; exact List.mem_append_left _ hc,
      by rw [← hG.uniquePath_append_of_mem_support (hG.confluent_isAncestor_right o x y),
        Walk.edges_append]; exact List.mem_append_left _ hc⟩⟩
  rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u w =>
    have huc := hG.isAncestor_confluent_iff.mpr
      ⟨Walk.fst_mem_support_of_mem_edges _ hx, Walk.fst_mem_support_of_mem_edges _ hy⟩
    have hwc := hG.isAncestor_confluent_iff.mpr
      ⟨Walk.snd_mem_support_of_mem_edges _ hx, Walk.snd_mem_support_of_mem_edges _ hy⟩
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp (G.mem_edgeSet.mp he') with hch | hch
    · rw [← hG.uniquePath_append_of_mem_support hwc, hG.isAcyclic.path_concat
          (hG.uniquePath_isPath o u) (hG.uniquePath_isPath o w) hch.adj hch.isAncestor,
        Walk.edges_append, Walk.edges_concat, List.concat_eq_append]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · rw [← hG.uniquePath_append_of_mem_support huc, hG.isAcyclic.path_concat
          (hG.uniquePath_isPath o w) (hG.uniquePath_isPath o u) hch.adj hch.isAncestor,
        Walk.edges_append, Walk.edges_concat, List.concat_eq_append, Sym2.eq_swap]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))

/-- Under homogeneous Bernoulli bond percolation `G.bondMeasure p` on a tree, the two-point
connectivity probability from `o` to `v` equals `p ^ G.dist o v`. -/
theorem IsTree.bondTwoPoint_eq_pow (hG : G.IsTree) (p : unitInterval) (o v : V) :
    G.bondTwoPoint p o v = (p : ℝ) ^ G.dist o v := by
  rw [G.bondTwoPoint_def, show G.bondConnEvent o v =
      ⋂ e ∈ uniquePathEdgeFinset hG o v, {ω : G.edgeSet → Bool | ω e = true} by
    ext ω; simp only [mem_bondConnEvent_iff_forall_edges hG, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_uniquePathEdgeFinset_iff], bondMeasure_real_inter_edges, card_uniquePathEdgeFinset]

/-- Homogeneous Bernoulli bond percolation `G.bondMeasure p` on any rooted tree `(G, o)` is
quasi-independent with constant `M = 1`. -/
theorem IsTree.isQuasiIndepBondPercolation_bondMeasure (hG : G.IsTree) (o : V) (p : unitInterval) :
    hG.IsQuasiIndepBondPercolation o (G.bondMeasure p) := by
  classical
  refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
  let Fx := uniquePathEdgeFinset hG o x; let Fy := uniquePathEdgeFinset hG o y
  have hinter : G.bondConnEvent o x ∩ G.bondConnEvent o y =
      ⋂ e ∈ (Fx ∪ Fy), {ω : G.edgeSet → Bool | ω e = true} := by
    ext ω; simp only [Set.mem_inter_iff, mem_bondConnEvent_iff_forall_edges hG, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_union, mem_uniquePathEdgeFinset_iff, Fx, Fy]
    exact ⟨fun ⟨hx, hy⟩ e h ↦ h.elim (hx e) (hy e),
      fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩⟩
  have hbp : ∀ v, (G.bondMeasure p).real (G.bondConnEvent o v) = (p : ℝ) ^ G.dist o v :=
    hG.bondTwoPoint_eq_pow p o
  rw [hinter, bondMeasure_real_inter_edges, hbp, hbp, hbp, one_mul, ← pow_add, ← pow_add]
  have hcard := Finset.card_union_add_card_inter Fx Fy
  rw [uniquePathEdgeFinset_inter_eq_confluent, card_uniquePathEdgeFinset,
    card_uniquePathEdgeFinset, card_uniquePathEdgeFinset] at hcard; rw [hcard]

/-- The *adapted resistance* of `{treeParent o v, v}` for `Q` on `(G, o)`: `1` at distance `1`,
and `Q(o ↔ v)⁻¹ - Q(o ↔ treeParent o v)⁻¹` at distance `> 1`. -/
noncomputable def IsTree.adaptedResistance (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) (v : V) : ℝ :=
  if G.dist o v = 1 then 1
  else (Q.real (G.bondConnEvent o v))⁻¹ - (Q.real (G.bondConnEvent o (hG.treeParent o v)))⁻¹
/-- Definitional unfolding of `SimpleGraph.IsTree.adaptedResistance`. -/
theorem IsTree.adaptedResistance_def (hG : G.IsTree) (o : V) (Q : Measure (G.edgeSet → Bool))
    (v : V) : hG.adaptedResistance o Q v = if G.dist o v = 1 then 1
      else (Q.real (G.bondConnEvent o v))⁻¹ -
        (Q.real (G.bondConnEvent o (hG.treeParent o v)))⁻¹ := rfl
@[simp] theorem IsTree.adaptedResistance_of_dist_eq_one (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) {v : V} (hv : G.dist o v = 1) :
    hG.adaptedResistance o Q v = 1 := by simp [hG.adaptedResistance_def, hv]
theorem IsTree.adaptedResistance_of_one_lt_dist (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) {v : V} (hv : 1 < G.dist o v) :
    hG.adaptedResistance o Q v =
      (Q.real (G.bondConnEvent o v))⁻¹ - (Q.real (G.bondConnEvent o (hG.treeParent o v)))⁻¹ := by
  simp [hG.adaptedResistance_def, ne_of_gt hv]
/-- Under any finite measure `Q`, `adaptedResistance o Q v ≥ 0` when `Q(o ↔ v) > 0`. -/
theorem IsTree.adaptedResistance_nonneg (hG : G.IsTree) (o : V) (Q : Measure (G.edgeSet → Bool))
    [IsFiniteMeasure Q] {v : V} (hv : 0 < Q.real (G.bondConnEvent o v)) :
    0 ≤ hG.adaptedResistance o Q v := by
  rw [hG.adaptedResistance_def]; split_ifs
  · exact zero_le_one
  · have hle := measureReal_mono (hG.bondConnEvent_subset_treeParent o v) (measure_ne_top Q _)
    exact sub_nonneg.mpr ((inv_le_inv₀ (hv.trans_le hle) hv).mpr hle)

/-- The *adapted conductance* of `{treeParent o v, v}` for `Q` on `(G, o)`: `1` at distance `1`,
and `Q(o ↔ v) * Q(o ↔ treeParent o v) / (Q(o ↔ treeParent o v) - Q(o ↔ v))` at distance `> 1`. -/
noncomputable def IsTree.adaptedConductance (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) (v : V) : ℝ :=
  if G.dist o v = 1 then 1
  else Q.real (G.bondConnEvent o v) * Q.real (G.bondConnEvent o (hG.treeParent o v)) /
    (Q.real (G.bondConnEvent o (hG.treeParent o v)) - Q.real (G.bondConnEvent o v))
/-- Definitional unfolding of `SimpleGraph.IsTree.adaptedConductance`. -/
theorem IsTree.adaptedConductance_def (hG : G.IsTree) (o : V) (Q : Measure (G.edgeSet → Bool))
    (v : V) : hG.adaptedConductance o Q v = if G.dist o v = 1 then 1
      else Q.real (G.bondConnEvent o v) * Q.real (G.bondConnEvent o (hG.treeParent o v)) /
        (Q.real (G.bondConnEvent o (hG.treeParent o v)) - Q.real (G.bondConnEvent o v)) := rfl
@[simp] theorem IsTree.adaptedConductance_of_dist_eq_one (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) {v : V} (hv : G.dist o v = 1) :
    hG.adaptedConductance o Q v = 1 := by simp [hG.adaptedConductance_def, hv]
theorem IsTree.adaptedConductance_of_one_lt_dist (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) {v : V} (hv : 1 < G.dist o v) :
    hG.adaptedConductance o Q v =
      Q.real (G.bondConnEvent o v) * Q.real (G.bondConnEvent o (hG.treeParent o v)) /
        (Q.real (G.bondConnEvent o (hG.treeParent o v)) - Q.real (G.bondConnEvent o v)) := by
  simp [hG.adaptedConductance_def, ne_of_gt hv]

/-- Reciprocal identity relating `adaptedResistance` and `adaptedConductance`. -/
theorem IsTree.adaptedResistance_eq_inv_adaptedConductance (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) {v : V} (hv0 : 0 < Q.real (G.bondConnEvent o v))
    (hstrict : 1 < G.dist o v →
      Q.real (G.bondConnEvent o v) < Q.real (G.bondConnEvent o (hG.treeParent o v)))
    (hd : 1 ≤ G.dist o v) : hG.adaptedResistance o Q v = (hG.adaptedConductance o Q v)⁻¹ := by
  rw [hG.adaptedResistance_def, hG.adaptedConductance_def]; split_ifs with h1
  · simp
  · have hlt := hstrict (by omega); have hpar0 := hv0.trans hlt
    have hdiff : Q.real (G.bondConnEvent o (hG.treeParent o v)) -
        Q.real (G.bondConnEvent o v) ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hv0.ne', hpar0.ne', hdiff]

private lemma exists_level_one_ancestor (hG : G.IsTree) {o w : V} (hw : w ≠ o) :
    ∃ w₁ : V, hG.IsAncestor o w₁ w ∧ G.dist o w₁ = 1 := by
  suffices ∀ (k : ℕ) (x : V), G.dist o x = 1 + k →
      ∃ w₁ : V, hG.IsAncestor o w₁ x ∧ G.dist o w₁ = 1 from
    let ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hG.connected.pos_dist_of_ne hw.symm); this k w hk
  intro k; induction k with
  | zero => intro x hx; exact ⟨x, hG.isAncestor_refl o x, by omega⟩
  | succ k ih =>
    intro x hx; have hxne : x ≠ o := fun h ↦ by rw [h, dist_self] at hx; omega
    have hp := hG.vertexLength_treeParent_add_one hxne
    rw [vertexLength_def, vertexLength_def, hx] at hp
    obtain ⟨w₁, hw₁p, hw₁d⟩ := ih (hG.treeParent o x) (by omega)
    exact ⟨w₁, hG.isAncestor_trans hw₁p (hG.treeParent_isAncestor hxne), hw₁d⟩

private lemma ancestorFinset_erase_eq_insert (hG : G.IsTree) [DecidableEq V] {o x : V}
    (hx : x ≠ o) :
    (hG.ancestorFinset o x).erase o =
        insert x ((hG.ancestorFinset o (hG.treeParent o x)).erase o) ∧
      x ∉ (hG.ancestorFinset o (hG.treeParent o x)).erase o := by
  refine ⟨?_, fun hmem ↦ by
    have hle := hG.vertexLength_le_of_isAncestor
      (hG.mem_ancestorFinset_iff.mp (Finset.mem_of_mem_erase hmem))
    have hp := hG.vertexLength_treeParent_add_one hx; omega⟩
  ext z; simp only [Finset.mem_erase, Finset.mem_insert, hG.mem_ancestorFinset_iff]
  rw [hG.isAncestor_iff_eq_or_isAncestor_treeParent hx]
  exact ⟨fun ⟨hzo, h⟩ ↦ h.imp id fun hp ↦ ⟨hzo, hp⟩,
    fun h ↦ h.elim (by rintro rfl; exact ⟨hx, Or.inl rfl⟩) fun ⟨hzo, hp⟩ ↦ ⟨hzo, Or.inr hp⟩⟩

/-- **Telescoping resistance identity**: along the non-root ancestors of `w ≠ o` with level-`1`
ancestor `w₁`, the sum of adapted resistances equals `1 + Q(o ↔ w)⁻¹ - Q(o ↔ w₁)⁻¹`. -/
theorem IsTree.sum_ancestorFinset_erase_adaptedResistance (hG : G.IsTree) [DecidableEq V] (o : V)
    (Q : Measure (G.edgeSet → Bool)) {w w₁ : V} (hw₁_anc : hG.IsAncestor o w₁ w)
    (hw₁_dist : G.dist o w₁ = 1) :
    ∑ z ∈ (hG.ancestorFinset o w).erase o, hG.adaptedResistance o Q z =
      1 + (Q.real (G.bondConnEvent o w))⁻¹ - (Q.real (G.bondConnEvent o w₁))⁻¹ := by
  suffices ∀ (k : ℕ) (x : V), hG.IsAncestor o w₁ x → G.dist o x = 1 + k →
      ∑ z ∈ (hG.ancestorFinset o x).erase o, hG.adaptedResistance o Q z =
        1 + (Q.real (G.bondConnEvent o x))⁻¹ - (Q.real (G.bondConnEvent o w₁))⁻¹ by
    have h := hG.vertexLength_le_of_isAncestor hw₁_anc
    rw [vertexLength_def, vertexLength_def, hw₁_dist] at h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h; exact this k w hw₁_anc hk
  intro k; induction k with
  | zero =>
    intro x hx_anc hdx
    have hEq := (hG.eq_of_isAncestor_of_dist_eq hx_anc (hG.isAncestor_refl o x)
      (hw₁_dist.trans (by omega))).symm
    subst x; have hwo : w₁ ≠ o := fun h ↦ by rw [h, dist_self] at hw₁_dist; omega
    have hp := hG.vertexLength_treeParent_add_one hwo
    rw [vertexLength_def, vertexLength_def, hw₁_dist] at hp
    have hpar_o : hG.treeParent o w₁ = o := (hG.connected.dist_eq_zero_iff.mp (by omega)).symm
    rw [(ancestorFinset_erase_eq_insert hG hwo).1, hpar_o, hG.ancestorFinset_root,
      Finset.erase_singleton, Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty,
      add_zero, hG.adaptedResistance_of_dist_eq_one o Q hw₁_dist]; ring
  | succ k ih =>
    intro x hx_anc hdx; have hxo : x ≠ o := fun h ↦ by rw [h, dist_self] at hdx; omega
    have hp := hG.vertexLength_treeParent_add_one hxo
    rw [vertexLength_def, vertexLength_def, hdx] at hp
    have hw₁_par := ((hG.isAncestor_iff_eq_or_isAncestor_treeParent hxo).mp hx_anc).resolve_left
      (fun h ↦ by rw [h] at hw₁_dist; omega)
    obtain ⟨hset, hnot⟩ := ancestorFinset_erase_eq_insert hG hxo
    rw [hset, Finset.sum_insert hnot, ih _ hw₁_par (by omega),
      hG.adaptedResistance_of_one_lt_dist o Q (by omega)]; ring

section LyonsTheorem
variable [G.LocallyFinite]

/-- **Lyons' Percolation Criterion (Part (i) — Extinction)**: if
`⨅ C, ∑ v ∈ C, Q.real (G.bondConnEvent o v) = 0` over non-root minimal vertex cutsets `C`, then
`Q (G.bondInfClusterEvent o) = 0`. -/
theorem IsTree.bondInfClusterEvent_eq_zero_of_iInf_cutset_eq_zero (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure Q]
    (hinf : ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
      ∑ v ∈ C.1, Q.real (G.bondConnEvent o v) = 0) :
    Q (G.bondInfClusterEvent o) = 0 := by
  have := nonempty_nonRootCutset hG o
  have hle : Q.real (G.bondInfClusterEvent o) ≤
      ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
        ∑ v ∈ C.1, Q.real (G.bondConnEvent o v) := le_ciInf fun C ↦
    (measureReal_mono (hG.bondInfClusterEvent_subset_iUnion_cutset C.2.1)
      (measure_ne_top Q _)).trans (measureReal_biUnion_finset_le _ _)
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (hle.trans_eq hinf) measureReal_nonneg)
    |>.resolve_right (measure_ne_top Q _)

private lemma inv_bondConnEvent_le_sum_adaptedResistance (hG : G.IsTree) [DecidableEq V] (o : V)
    (Q : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure Q]
    (hpos : ∀ v : V, 0 < Q.real (G.bondConnEvent o v)) (w : V) :
    (Q.real (G.bondConnEvent o w))⁻¹ ≤
      1 + (1 + ∑ c ∈ hG.childrenFinset o o, (Q.real (G.bondConnEvent o c))⁻¹) *
        ∑ z ∈ (hG.ancestorFinset o w).erase o, hG.adaptedResistance o Q z := by
  let K₁ : ℝ := 1 + ∑ c ∈ hG.childrenFinset o o, (Q.real (G.bondConnEvent o c))⁻¹
  by_cases hw : w = o
  · subst w; simp [hG.bondConnEvent_self]
  · obtain ⟨w₁, hw₁_anc, hw₁_d⟩ := exists_level_one_ancestor hG hw
    have hw₁_ne : w₁ ≠ o := fun h ↦ by rw [h, dist_self] at hw₁_d; omega
    have htele := hG.sum_ancestorFinset_erase_adaptedResistance o Q hw₁_anc hw₁_d
    set S : ℝ := ∑ z ∈ (hG.ancestorFinset o w).erase o, hG.adaptedResistance o Q z
    have h1_le_S : 1 ≤ S := by
      have hsing := Finset.single_le_sum (f := hG.adaptedResistance o Q)
        (fun z _ ↦ hG.adaptedResistance_nonneg o Q (hpos z))
        (Finset.mem_erase.mpr ⟨hw₁_ne, hG.mem_ancestorFinset_iff.mpr hw₁_anc⟩)
      rwa [hG.adaptedResistance_of_dist_eq_one o Q hw₁_d] at hsing
    have hw₁_ch : w₁ ∈ hG.childrenFinset o o := by
      rw [← hG.levelFinset_one_eq_childrenFinset, hG.mem_levelFinset_iff]; exact hw₁_d
    have hinv_le : (Q.real (G.bondConnEvent o w₁))⁻¹ ≤ K₁ - 1 := by
      dsimp only [K₁]; linarith [Finset.single_le_sum
        (f := fun c ↦ (Q.real (G.bondConnEvent o c))⁻¹)
        (fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg) hw₁_ch]
    have hK1 : 1 ≤ K₁ :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg)
    nlinarith

private lemma sum_confluent_resistance_eq [DecidableEq V] {hG : G.IsTree} {o : V} {θ : V → ℝ}
    (hθ : hG.IsFlow o θ) (r : V → ℝ) (n : ℕ) :
    ∑ u ∈ hG.levelFinset o n, ∑ v ∈ hG.levelFinset o n,
        θ u * θ v * ∑ z ∈ (hG.ancestorFinset o (hG.confluent o u v)).erase o, r z =
      ∑ z ∈ (hG.ballFinset o n).erase o, (θ z) ^ 2 * r z := by
  classical
  let L := hG.levelFinset o n
  have hstep1 : ∀ u ∈ L, ∀ v ∈ L,
      ∑ z ∈ (hG.ancestorFinset o (hG.confluent o u v)).erase o, r z =
        ∑ z ∈ (hG.ballFinset o n).erase o,
          if hG.IsAncestor o z u ∧ hG.IsAncestor o z v then r z else 0 := fun u hu _ _ ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext z; simp only [Finset.mem_erase, hG.mem_ancestorFinset_iff, hG.isAncestor_confluent_iff,
      Finset.mem_filter, hG.mem_ballFinset_iff, vertexLength_def]
    have hdu := hG.mem_levelFinset_iff.mp hu
    exact ⟨fun ⟨hzo, hzu, hzv⟩ ↦ ⟨⟨hzo, by
      have hle := hG.vertexLength_le_of_isAncestor hzu
      rw [vertexLength_def, vertexLength_def, hdu] at hle; exact hle⟩, hzu, hzv⟩,
      fun ⟨⟨hzo, _⟩, h⟩ ↦ ⟨hzo, h⟩⟩
  calc ∑ u ∈ L, ∑ v ∈ L, θ u * θ v * ∑ z ∈ (hG.ancestorFinset o (hG.confluent o u v)).erase o, r z
    _ = ∑ u ∈ L, ∑ v ∈ L, ∑ z ∈ (hG.ballFinset o n).erase o,
          if hG.IsAncestor o z u ∧ hG.IsAncestor o z v then θ u * θ v * r z else 0 :=
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
          rw [hstep1 u hu v hv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ z ∈ (hG.ballFinset o n).erase o, ∑ u ∈ L, ∑ v ∈ L,
          if hG.IsAncestor o z u ∧ hG.IsAncestor o z v then θ u * θ v * r z else 0 := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ = ∑ z ∈ (hG.ballFinset o n).erase o, (θ z) ^ 2 * r z :=
        Finset.sum_congr rfl fun z hz ↦ by
          have hdz : G.dist o z ≤ n := by
            simpa [vertexLength_def] using hG.mem_ballFinset_iff.mp (Finset.mem_of_mem_erase hz)
          rw [show ∑ u ∈ L, ∑ v ∈ L,
              (if hG.IsAncestor o z u ∧ hG.IsAncestor o z v then θ u * θ v * r z else 0) =
              (∑ u ∈ L.filter (hG.IsAncestor o z), θ u) *
                (∑ v ∈ L.filter (hG.IsAncestor o z), θ v) * r z by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases hzu : hG.IsAncestor o z u
            · simp only [hzu, true_and, ↓reduceIte]; rw [Finset.mul_sum, Finset.sum_mul,
                Finset.sum_filter]
            · simp [hzu], hθ.sum_levelFinset_filter_isAncestor hdz, sq]

private lemma paley_zygmund_level_lower_bound {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {A : Set Ω} (hA : MeasurableSet A) {W : Ω → ℝ} (hW : Integrable W Q)
    (hWsq : Integrable (fun ω ↦ (W ω) ^ 2) Q) (hsupp : ∀ ω, ω ∉ A → W ω = 0)
    {μ B : ℝ} (hμ : 0 < μ) (hB : 0 < B) (hEW : ∫ ω, W ω ∂Q = μ)
    (hEWsq : ∫ ω, (W ω) ^ 2 ∂Q ≤ B) : μ ^ 2 / B ≤ Q.real A := by
  let indA : Ω → ℝ := A.indicator (1 : Ω → ℝ)
  have hQA_pos : 0 < Q.real A := by
    by_contra hle0
    have hQ0 : Q A = 0 := (ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm (le_of_not_gt hle0) measureReal_nonneg) |>.resolve_right (measure_ne_top Q _)
    have hWae : W =ᵐ[Q] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hQ0] with ω hω; exact hsupp ω hω
    linarith [show ∫ ω, W ω ∂Q = 0 by simpa using integral_congr_ae hWae]
  have hexp : ∀ ω, (Q.real A * W ω - μ * indA ω) ^ 2 =
      Q.real A ^ 2 * (W ω) ^ 2 - 2 * Q.real A * μ * W ω + μ ^ 2 * indA ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [indA, Set.indicator_of_mem hω, Pi.one_apply]; ring
    · simp only [indA, Set.indicator_of_notMem hω, hsupp ω hω]; ring
  have hquad0 : 0 ≤ Q.real A * (Q.real A * (∫ ω, (W ω) ^ 2 ∂Q) - μ ^ 2) := by
    have h0 : 0 ≤ ∫ ω, (Q.real A * W ω - μ * indA ω) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_add (f := fun ω ↦ Q.real A ^ 2 * (W ω) ^ 2 - 2 * Q.real A * μ * W ω)
        (g := fun ω ↦ μ ^ 2 * indA ω) ((hWsq.const_mul _).sub (hW.const_mul _))
        (((integrable_const (1 : ℝ)).indicator hA).const_mul _),
      integral_sub (f := fun ω ↦ Q.real A ^ 2 * (W ω) ^ 2)
        (g := fun ω ↦ 2 * Q.real A * μ * W ω) (hWsq.const_mul _) (hW.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hEW,
      integral_indicator_one hA] at h0; linarith
  exact (div_le_iff₀ hB).mpr ((by nlinarith [(mul_nonneg_iff_of_pos_left hQA_pos).mp hquad0] :
    μ ^ 2 ≤ Q.real A * ∫ ω, (W ω) ^ 2 ∂Q).trans
    (mul_le_mul_of_nonneg_left hEWsq measureReal_nonneg))

/-- **Lyons' Percolation Criterion (Part (ii) — Survival via Adapted Resistance)**: on a locally
finite rooted tree `(G, o)`, if `Q` is quasi-independent with `Q.real (G.bondConnEvent o v) > 0`
for all `v ≠ o`, and there exists a nonzero flow `θ` with summable adapted-resistance energy
`∑' v ≠ o, (θ v)^2 * hG.adaptedResistance o Q v`, then `0 < Q (G.bondInfClusterEvent o)`. -/
theorem IsTree.bondInfClusterEvent_pos_of_finite_energy_flow (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure Q]
    (hQI : hG.IsQuasiIndepBondPercolation o Q)
    (hpos : ∀ v : V, v ≠ o → 0 < Q.real (G.bondConnEvent o v))
    {θ : V → ℝ} (hθ : hG.IsFlow o θ) (hθo : 0 < θ o)
    (hE : Summable fun v : {v : V // v ≠ o} ↦ (θ v.1) ^ 2 * hG.adaptedResistance o Q v.1) :
    0 < Q (G.bondInfClusterEvent o) := by
  classical
  have : Countable V := hG.countable_of_locallyFinite
  obtain ⟨M, hM, hQI_ineq⟩ := hQI
  have hpos_all : ∀ v : V, 0 < Q.real (G.bondConnEvent o v) := fun v ↦ by
    by_cases hv : v = o
    · subst v; simp [hG.bondConnEvent_self]
    · exact hpos v hv
  let r := hG.adaptedResistance o Q
  have hr0 : ∀ v : V, 0 ≤ r v := fun v ↦ hG.adaptedResistance_nonneg o Q (hpos_all v)
  let K₁ : ℝ := 1 + ∑ c ∈ hG.childrenFinset o o, (Q.real (G.bondConnEvent o c))⁻¹
  have hK1 : 1 ≤ K₁ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg)
  let E : ℝ := ∑' v : {v : V // v ≠ o}, (θ v.1) ^ 2 * r v.1
  have hE0 : 0 ≤ E := tsum_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (hr0 v.1)
  let B : ℝ := M * ((θ o) ^ 2 + K₁ * E)
  have hB : 0 < B :=
    mul_pos hM (add_pos_of_pos_of_nonneg (sq_pos_of_pos hθo) (mul_nonneg (by linarith) hE0))
  let A : ℕ → Set (G.edgeSet → Bool) := fun n ↦ ⋃ v ∈ hG.levelFinset o n, G.bondConnEvent o v
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    Finset.measurableSet_biUnion _ fun v _ ↦ G.measurableSet_bondConnEvent o v
  have hA_lb : ∀ n : ℕ, (θ o) ^ 2 / B ≤ Q.real (A n) := fun n ↦ by
    let L := hG.levelFinset o n; let c : V → ℝ := fun v ↦ θ v / Q.real (G.bondConnEvent o v)
    let ind : V → (G.edgeSet → Bool) → ℝ := fun v ↦ (G.bondConnEvent o v).indicator 1
    let W : (G.edgeSet → Bool) → ℝ := fun ω ↦ ∑ v ∈ L, c v * ind v ω
    have hind : ∀ v : V, Integrable (ind v) Q := fun v ↦
      (integrable_const (1 : ℝ)).indicator (G.measurableSet_bondConnEvent o v)
    have hEW : ∫ ω, W ω ∂Q = θ o := by
      rw [integral_finsetSum L fun v _ ↦ (hind v).const_mul (c v)]
      exact (Finset.sum_congr rfl fun v _ ↦ by
        rw [integral_const_mul, integral_indicator_one (G.measurableSet_bondConnEvent o v),
          div_mul_cancel₀ _ (hpos_all v).ne']).trans (hθ.sum_levelFinset_eq_root n)
    have hWsq_eq : ∀ ω, (W ω) ^ 2 = ∑ u ∈ L, ∑ v ∈ L,
        (c u * c v) * (G.bondConnEvent o u ∩ G.bondConnEvent o v).indicator 1 ω := fun ω ↦ by
      dsimp only [W]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum ..).trans
        (Finset.sum_congr rfl fun v _ ↦ by
          by_cases hu : ω ∈ G.bondConnEvent o u <;> by_cases hv : ω ∈ G.bondConnEvent o v <;>
            simp [ind, hu, hv, mul_comm])
    have hpair : ∀ u v : V, Integrable (fun ω ↦ (c u * c v) *
        (G.bondConnEvent o u ∩ G.bondConnEvent o v).indicator 1 ω) Q := fun u v ↦
      ((integrable_const (1 : ℝ)).indicator ((G.measurableSet_bondConnEvent o u).inter
        (G.measurableSet_bondConnEvent o v))).const_mul _
    have hWsq_int : Integrable (fun ω ↦ (W ω) ^ 2) Q := by
      rw [show (fun ω ↦ (W ω) ^ 2) = _ from funext hWsq_eq]
      exact integrable_finsetSum L fun u _ ↦ integrable_finsetSum L fun v _ ↦ hpair u v
    have hEWsq_le : ∫ ω, (W ω) ^ 2 ∂Q ≤ B := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hWsq_eq),
        integral_finsetSum L fun u _ ↦ integrable_finsetSum L fun v _ ↦ hpair u v,
        Finset.sum_congr rfl fun u _ ↦ (integral_finsetSum L fun v _ ↦ hpair u v).trans
          (Finset.sum_congr rfl fun v _ ↦ by rw [integral_const_mul, integral_indicator_one
            ((G.measurableSet_bondConnEvent o u).inter (G.measurableSet_bondConnEvent o v))])]
      have hterm : ∀ u ∈ L, ∀ v ∈ L,
          (c u * c v) * Q.real (G.bondConnEvent o u ∩ G.bondConnEvent o v) ≤
            M * (θ u * θ v) + M * K₁ * (θ u * θ v *
              ∑ z ∈ (hG.ancestorFinset o (hG.confluent o u v)).erase o, r z) := fun u _ v _ ↦ by
        have hpu := hpos_all u; have hpv := hpos_all v; have hpw := hpos_all (hG.confluent o u v)
        have h1 : Q.real (G.bondConnEvent o u ∩ G.bondConnEvent o v) /
            (Q.real (G.bondConnEvent o u) * Q.real (G.bondConnEvent o v)) ≤
            M * (Q.real (G.bondConnEvent o (hG.confluent o u v)))⁻¹ := by
          rw [div_le_iff₀ (mul_pos hpu hpv),
            show M * (Q.real (G.bondConnEvent o (hG.confluent o u v)))⁻¹ *
              (Q.real (G.bondConnEvent o u) * Q.real (G.bondConnEvent o v)) =
              (M * Q.real (G.bondConnEvent o u) * Q.real (G.bondConnEvent o v)) /
                Q.real (G.bondConnEvent o (hG.confluent o u v)) by field_simp [hpw.ne']]
          exact (le_div_iff₀ hpw).mpr (hQI_ineq u v)
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hθ.nonneg u) (hθ.nonneg v))
        have := mul_le_mul_of_nonneg_left
          (inv_bondConnEvent_le_sum_adaptedResistance hG o Q hpos_all (hG.confluent o u v))
          (mul_nonneg hM.le (mul_nonneg (hθ.nonneg u) (hθ.nonneg v)))
        have : (c u * c v) * Q.real (G.bondConnEvent o u ∩ G.bondConnEvent o v) =
            (θ u * θ v) * (Q.real (G.bondConnEvent o u ∩ G.bondConnEvent o v) /
              (Q.real (G.bondConnEvent o u) * Q.real (G.bondConnEvent o v))) := by
          dsimp only [c]; ring
        linarith
      have hball_le : ∑ z ∈ (hG.ballFinset o n).erase o, (θ z) ^ 2 * r z ≤ E := by
        let F : Finset {v : V // v ≠ o} := ((hG.ballFinset o n).erase o).attach.map
          ⟨fun z ↦ ⟨z.1, (Finset.mem_erase.mp z.2).1⟩,
            fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        have hFsum : ∑ v ∈ F, (θ v.1) ^ 2 * r v.1 =
            ∑ z ∈ (hG.ballFinset o n).erase o, (θ z) ^ 2 * r z :=
          (Finset.sum_map ..).trans (Finset.sum_attach _ fun z ↦ (θ z) ^ 2 * r z)
        exact hFsum ▸ hE.sum_le_tsum F fun v _ ↦ mul_nonneg (sq_nonneg _) (hr0 v.1)
      have hsum_le : ∑ u ∈ L, ∑ v ∈ L,
          (c u * c v) * Q.real (G.bondConnEvent o u ∩ G.bondConnEvent o v) ≤
          M * (∑ u ∈ L, ∑ v ∈ L, θ u * θ v) + M * K₁ * (∑ u ∈ L, ∑ v ∈ L, θ u * θ v *
            ∑ z ∈ (hG.ancestorFinset o (hG.confluent o u v)).erase o, r z) :=
        (Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm u hu v hv).trans_eq
          (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum])
      rw [show ∑ u ∈ L, ∑ v ∈ L, θ u * θ v = (θ o) ^ 2 by
        rw [← Finset.sum_mul_sum, hθ.sum_levelFinset_eq_root n, sq],
        sum_confluent_resistance_eq hθ r n] at hsum_le
      have := mul_le_mul_of_nonneg_left hball_le (mul_nonneg hM.le (by linarith : 0 ≤ K₁))
      have : M * (θ o) ^ 2 + M * K₁ * E = B := by dsimp only [B]; ring
      linarith
    exact paley_zygmund_level_lower_bound (hA_meas n)
      (integrable_finsetSum L fun v _ ↦ (hind v).const_mul (c v)) hWsq_int
      (fun ω hω ↦ Finset.sum_eq_zero fun v hv ↦ by
        simp [ind, show ω ∉ G.bondConnEvent o v from fun h ↦ hω (Set.mem_biUnion hv h)])
      hθo hB hEW hEWsq_le
  have htend := MeasureTheory.tendsto_measure_iInter_atTop
    (fun n ↦ (hA_meas n).nullMeasurableSet) (antitone_levelConnEvent hG o) ⟨0, measure_ne_top Q _⟩
  rw [hG.bondInfClusterEvent_eq_iInter_levelFinset o]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (sq_pos_of_pos hθo) hB))
    (ge_of_tendsto' htend fun n ↦ by
      dsimp only [Function.comp_apply]; rw [← ENNReal.ofReal_toReal (measure_ne_top Q (A n))]
      exact ENNReal.ofReal_le_ofReal (hA_lb n))

/-- **Lyons' Percolation Criterion (Part (ii) — Survival via Adapted Conductance)**: conductance
form of `bondInfClusterEvent_pos_of_finite_energy_flow`. -/
theorem IsTree.bondInfClusterEvent_pos_of_finite_conductance_energy (hG : G.IsTree) (o : V)
    (Q : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure Q]
    (hQI : hG.IsQuasiIndepBondPercolation o Q)
    (hpos : ∀ v : V, v ≠ o → 0 < Q.real (G.bondConnEvent o v))
    (hstrict : ∀ v : V, 1 < G.dist o v →
      Q.real (G.bondConnEvent o v) < Q.real (G.bondConnEvent o (hG.treeParent o v)))
    {θ : V → ℝ} (hθ : hG.IsFlow o θ) (hθo : 0 < θ o)
    (hE : Summable fun v : {v : V // v ≠ o} ↦ (θ v.1) ^ 2 / hG.adaptedConductance o Q v.1) :
    0 < Q (G.bondInfClusterEvent o) := by
  refine hG.bondInfClusterEvent_pos_of_finite_energy_flow o Q hQI hpos hθ hθo (hE.congr fun v ↦ ?_)
  rw [div_eq_mul_inv, ← hG.adaptedResistance_eq_inv_adaptedConductance o Q (hpos v.1 v.2)
    (hstrict v.1) (hG.connected.pos_dist_of_ne v.2.symm)]
end LyonsTheorem
end TreeBondEvents

/-! ### Concrete Computations and Nontrivial Witnesses -/

section ConcreteWitnesses

private lemma levelFinset_natLineGraph (n : ℕ) : isTree_natLineGraph.levelFinset 0 n = {n} := by
  ext v; simp [isTree_natLineGraph.mem_levelFinset_iff, dist_natLineGraph_zero]

private lemma childrenFinset_natLineGraph (n : ℕ) :
    isTree_natLineGraph.childrenFinset 0 n = {n + 1} := by
  ext v; rw [isTree_natLineGraph.mem_childrenFinset_iff,
    isTree_natLineGraph.isChild_iff_adj_and_dist_eq, natLineGraph_adj, dist_natLineGraph_zero,
    dist_natLineGraph_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by subst h; simp, h⟩⟩

/-- Positive witness on `[Nontrivial ℕ]`: `{1}` is a non-root minimal vertex cutset. -/
theorem isNonRootMinimalCutset_natLineGraph_singleton_one :
    isTree_natLineGraph.IsNonRootMinimalCutset 0 {1} := by
  simpa [levelFinset_natLineGraph] using
    isTree_natLineGraph.isNonRootMinimalCutset_levelFinset 0 le_rfl
/-- Negative witness on any rooted tree: `{o}` is never a non-root minimal vertex cutset. -/
theorem not_isNonRootMinimalCutset_singleton_root {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) : ¬ hG.IsNonRootMinimalCutset o {o} := fun h ↦ h.2 (Finset.mem_singleton_self o)
/-- Positive witness on `[Nontrivial ℕ]`: constant `1` is a flow on `(natLineGraph, 0)`. -/
theorem isFlow_natLineGraph_const_one : isTree_natLineGraph.IsFlow 0 (fun _ ↦ 1) := fun _ ↦ by
  simp [childrenFinset_natLineGraph]
/-- Negative witness on `[Nontrivial ℕ]`: the root indicator fails child conservation. -/
theorem not_isFlow_natLineGraph_root_only :
    ¬ isTree_natLineGraph.IsFlow 0 (fun n ↦ if n = 0 then 1 else 0) := fun h ↦ by
  have h0 := h.sum_children 0; simp [childrenFinset_natLineGraph] at h0
/-- Positive witness on `[Nontrivial ℕ]`: constant `1` is a capacity-`1` flow. -/
theorem isCapFlow_natLineGraph_const_one :
    isTree_natLineGraph.IsCapFlow 0 (fun _ ↦ 1) (fun _ ↦ 1) := fun _ ↦ by
  simp [childrenFinset_natLineGraph]
/-- Negative witness on `[Nontrivial ℕ]`: constant `2` violates unit capacity. -/
theorem not_isCapFlow_natLineGraph_const_two :
    ¬ isTree_natLineGraph.IsCapFlow 0 (fun _ ↦ 1) (fun _ ↦ 2) := fun h ↦ by
  have h0 := h.le_cap 0; norm_num at h0

/-- Exact branching-ruin number of `SimpleGraph.natLineGraph`: `branchingRuinNumber = 0`. -/
theorem branchingRuinNumber_natLineGraph : isTree_natLineGraph.branchingRuinNumber 0 = 0 := by
  rw [isTree_natLineGraph.branchingRuinNumber_def]
  refine le_antisymm (iSup_le fun γ ↦ iSup_le fun hγ ↦ iSup_le fun hpos ↦ ?_) bot_le
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (⨅ C : {C : Finset ℕ // isTree_natLineGraph.IsNonRootMinimalCutset 0 C},
        ∑ v ∈ C.1, (natLineGraph.dist 0 v : ℝ) ^ (-γ)) ≤ (n : ℝ) ^ (-γ) := fun n hn ↦ by
    simpa [levelFinset_natLineGraph, dist_natLineGraph_zero] using
      ciInf_le (rpow_cutsetSum_bddBelow isTree_natLineGraph 0 γ)
        ⟨_, isTree_natLineGraph.isNonRootMinimalCutset_levelFinset 0 hn⟩
  linarith [ge_of_tendsto ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop)
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩)]

/-- Positive witness of infinite branching-ruin number: `homogeneousTree 2` has `br_r = ⊤`. -/
theorem branchingRuinNumber_homogeneousTree_two :
    (isTree_homogeneousTree 2).branchingRuinNumber (.root _) = ⊤ := by
  refine (isTree_homogeneousTree 2).branchingRuinNumber_eq_top_of_one_lt_branchingNumber _ ?_
  let f : SphericallySymmetricVertex (fun _ ↦ 2) → ℝ := fun v ↦ (2 : ℝ)⁻¹ ^ v.1.length
  have hf : (isTree_homogeneousTree 2).IsLambdaFlow (.root _) 2 f := fun v ↦ by
    refine ⟨by positivity, ?_, by simp [f, homogeneousTree_def, dist_root_sphericallySymmetricTree]⟩
    have hterm : ∀ w ∈ (isTree_homogeneousTree 2).childrenFinset (.root _) v,
        f w = (2 : ℝ)⁻¹ ^ (v.1.length + 1) := fun w hw ↦ by
      have hd := ((isTree_homogeneousTree 2).isChild_iff_adj_and_dist_eq.mp
        ((isTree_homogeneousTree 2).mem_childrenFinset_iff.mp hw)).2
      simp only [homogeneousTree_def, dist_root_sphericallySymmetricTree] at hd; simp [f, hd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_childrenFinset_homogeneousTree,
      nsmul_eq_mul, pow_succ]; ring
  have h1lt2 : (1 : ℝ≥0∞) < ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  refine lt_of_lt_of_le h1lt2 ?_
  rw [(isTree_homogeneousTree 2).branchingNumber_def]
  exact le_iSup_of_le (2 : ℝ) (le_iSup_of_le (by norm_num)
    (le_iSup_of_le ⟨f, hf, by simp [f]⟩ le_rfl))

/-- Positive witness on `[Nontrivial ℤ]`: Bernoulli `p = 1/2` bond percolation on `intLineGraph`
is quasi-independent. -/
theorem isQuasiIndepBondPercolation_intLineGraph_half :
    isTree_intLineGraph.IsQuasiIndepBondPercolation 0
      (intLineGraph.bondMeasure ⟨1 / 2, by norm_num, by norm_num⟩) :=
  isTree_intLineGraph.isQuasiIndepBondPercolation_bondMeasure 0 _

/-- Negative witness on `[Nontrivial ℤ]`: a geometric mixture of symmetric open intervals `[-k, k]`
on `(intLineGraph, 0)` is a bond percolation probability measure that is not quasi-independent. -/
theorem exists_not_isQuasiIndepBondPercolation_intLineGraph :
    ∃ Q : Measure (intLineGraph.edgeSet → Bool),
      IsProbabilityMeasure Q ∧ ¬ isTree_intLineGraph.IsQuasiIndepBondPercolation 0 Q := by
  classical
  let ω : ℕ → intLineGraph.edgeSet → Bool := fun k e ↦ decide (∀ z ∈ e.1, z.natAbs ≤ k)
  let w : ℕ → ℝ≥0∞ := fun k ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)
  let Q : Measure (intLineGraph.edgeSet → Bool) := Measure.sum fun k ↦ w k • Measure.dirac (ω k)
  have htsum_w : ∑' k : ℕ, w k = 1 := by
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := ENNReal.sub_eq_of_eq_add (by norm_num)
      (by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
    rw [show (∑' k : ℕ, w k) = (2 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp only [w]; rw [pow_succ'],
      ENNReal.tsum_geometric, hsub, inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, Measure.sum_apply _ MeasurableSet.univ, htsum_w]⟩
  have hdir : ∀ (k n : ℕ) (s : ℤ), |s| = 1 →
      (ω k ∈ intLineGraph.bondConnEvent 0 (s * n) ↔ n ≤ k) := fun k n s hs ↦ by
    have hsabs : s.natAbs = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hs with rfl | rfl <;> rfl
    refine ⟨fun hconn ↦ ?_, fun hnk ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | _
      · exact Nat.zero_le k
      · obtain ⟨p⟩ := (intLineGraph.mem_bondConnEvent _ _ _).mp hconn
        have hstep : ∀ {a b : ℤ}, (intLineGraph.bondOpenGraph (ω k)).Walk a b →
            a.natAbs ≤ k → b.natAbs ≤ k := fun q ↦ by
          induction q with
          | nil => exact id
          | @cons x y _ hxy _ ih =>
            exact fun _ ↦ ih ((of_decide_eq_true hxy.2) y (Sym2.mem_mk_right x y))
        simpa [Int.natAbs_mul, hsabs] using hstep p (by simp)
    · induction n with
      | zero => simp [isTree_intLineGraph.bondConnEvent_self]
      | succ m ih =>
        have hadj : intLineGraph.Adj (s * m) (s * ((m + 1 : ℕ) : ℤ)) := by
          rw [intLineGraph_adj, show s * (m : ℤ) - s * ((m + 1 : ℕ) : ℤ) = -s by push_cast; ring,
            abs_neg, hs]
        have hopen : ω k ⟨s(s * m, s * ((m + 1 : ℕ) : ℤ)),
            intLineGraph.mem_edgeSet.mpr hadj⟩ = true := decide_eq_true fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [Int.natAbs_mul, hsabs] <;> omega
        exact ((intLineGraph.mem_bondConnEvent _ _ _).mp (ih (by omega))).trans
          (Adj.reachable ((intLineGraph.bondOpenGraph_adj _ _ _).mpr ⟨hadj, hopen⟩))
  have hmeas := intLineGraph.measurableSet_bondConnEvent 0
  have hQ_eq : ∀ (n : ℕ) {S : Set (intLineGraph.edgeSet → Bool)}, MeasurableSet S →
      (∀ k, ω k ∈ S ↔ n ≤ k) → Q S = ∑' k : ℕ, if n ≤ k then w k else 0 := fun n S hS hiff ↦ by
    simp [Q, Measure.sum_apply _ hS, smul_apply, Measure.dirac_apply' _ hS,
      Set.indicator_apply, hiff]
  have hpos_Q : ∀ n : ℕ, 0 < Q.real (intLineGraph.bondConnEvent 0 (n : ℤ)) := fun n ↦ by
    have hge : w n ≤ Q (intLineGraph.bondConnEvent 0 (n : ℤ)) := by
      rw [hQ_eq n (hmeas _) fun k ↦ by simpa using hdir k n 1 (by norm_num)]
      simpa using le_tsum (f := fun k ↦ if n ≤ k then w k else 0) n
    exact ENNReal.toReal_pos ((lt_of_lt_of_le (ENNReal.pow_pos
      (ENNReal.inv_pos.mpr (by norm_num)) _) hge).ne') (measure_ne_top Q _)
  have htend : Filter.Tendsto (Q ∘ fun n : ℕ ↦ intLineGraph.bondConnEvent 0 (n : ℤ))
      Filter.atTop (𝓝 0) := by
    have hanti : Antitone (fun n : ℕ ↦ intLineGraph.bondConnEvent 0 (n : ℤ)) :=
      antitone_nat_of_succ_le fun n ↦ isTree_intLineGraph.bondConnEvent_subset_of_isAncestor
        (by rw [isTree_intLineGraph.isAncestor_iff_dist_add_dist_eq]
            change intLineGraph.dist 0 (n : ℤ) +
                (intLineGraph.edist (n : ℤ) ((n + 1 : ℕ) : ℤ)).toNat =
              intLineGraph.dist 0 ((n + 1 : ℕ) : ℤ)
            simp [dist_intLineGraph_zero]; omega)
    have hiInter : Q (⋂ n : ℕ, intLineGraph.bondConnEvent 0 (n : ℤ)) = 0 := by
      rw [Measure.sum_apply _ (MeasurableSet.iInter fun n ↦ hmeas _), tsum_eq_zero_iff]
      intro k
      have hnot : ω k ∉ ⋂ n : ℕ, intLineGraph.bondConnEvent 0 (n : ℤ) := fun h ↦ by
        have := (by simpa using hdir k (k + 1) 1 (by norm_num) :
          ω k ∈ intLineGraph.bondConnEvent 0 ((k + 1 : ℕ) : ℤ) ↔ k + 1 ≤ k).mp
          (Set.mem_iInter.mp h (k + 1)); omega
      simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.iInter fun n ↦ hmeas _), hnot]
    simpa [hiInter] using MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (hmeas _).nullMeasurableSet) hanti ⟨0, measure_ne_top Q _⟩
  refine ⟨Q, hprob, fun ⟨M, hM, hineq⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((ENNReal.tendsto_toReal (by simp)).comp htend |>.eventually (gt_mem_nhds (inv_pos.mpr hM)))
  have hlt : Q.real (intLineGraph.bondConnEvent 0 (n : ℤ)) < M⁻¹ := hn n le_rfl
  have hconf : isTree_intLineGraph.confluent 0 (n : ℤ) (-(n : ℤ)) = 0 := by
    refine isTree_intLineGraph.confluent_eq_of_forall fun u ↦ ?_
    rw [isTree_intLineGraph.isAncestor_root_iff,
      isTree_intLineGraph.isAncestor_iff_dist_add_dist_eq,
      isTree_intLineGraph.isAncestor_iff_dist_add_dist_eq]
    refine ⟨by rintro rfl; simp, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hd : ∀ z : ℤ, intLineGraph.dist u z = (u - z).natAbs := fun z ↦ by
      change (intLineGraph.edist u z).toNat = _; simp
    simp only [dist_intLineGraph_zero, Int.natAbs_natCast, Int.natAbs_neg, hd] at h1 h2; omega
  have h1 := hQ_eq n (hmeas (n : ℤ)) fun k ↦ by simpa using hdir k n 1 (by norm_num)
  have h2 := hQ_eq n (hmeas (-(n : ℤ))) fun k ↦ by simpa using hdir k n (-1) (by norm_num)
  have h3 := hQ_eq n ((hmeas (n : ℤ)).inter (hmeas (-(n : ℤ)))) fun k ↦ by
    simp [Set.mem_inter_iff, by simpa using hdir k n 1 (by norm_num),
      by simpa using hdir k n (-1) (by norm_num)]
  have hstep := hineq (n : ℤ) (-(n : ℤ))
  simp only [measureReal_def, hconf, isTree_intLineGraph.bondConnEvent_self, measure_univ,
    ENNReal.toReal_one, mul_one, h2.trans h1.symm, h3.trans h1.symm] at hstep
  have hqp : 0 < Q.real (intLineGraph.bondConnEvent 0 (n : ℤ)) := hpos_Q n
  have hle1 : M * Q.real (intLineGraph.bondConnEvent 0 (n : ℤ)) < 1 := by
    simpa [mul_inv_cancel₀ hM.ne'] using mul_lt_mul_of_pos_left hlt hM
  rw [measureReal_def] at hqp hle1; nlinarith
end ConcreteWitnesses
end SimpleGraph
