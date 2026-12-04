/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Clustering.SingleLinkage
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DBSCAN Density-Based Clustering and Single-Linkage Equivalence

Density-based spatial clustering of applications with noise (DBSCAN) on finite indexed families
`x : ι → E` in a pseudometric space `(E, dist)` with radius parameter `ε : ℝ` and core-point
threshold `minPts : ℕ`. Under standard Lean axioms, this module formalizes closed
`ε`-neighborhoods, core points, direct density-reachability, density-reachability,
density-connectivity, DBSCAN clusters and noise sets, monotonicity in `(ε, minPts)`, the
Ester–Kriegel–Sander–Xu maximality and density-connectivity characterization of DBSCAN clusters,
exact equivalence with single-linkage threshold clustering at `minPts = 1` and `0 ≤ ε`, and a
planar Euclidean separation theorem exhibiting core points and nonempty noise at `minPts = 2`.

## Main definitions

- `PaperLib.ProbabilityTheory.dbscanEpsBall`, `PaperLib.ProbabilityTheory.IsDbscanCore`: closed
  `ε`-neighborhoods and core-point predicate `minPts ≤ (dbscanEpsBall x ε i).card`.
- `PaperLib.ProbabilityTheory.DbscanDirectReachable`,
  `PaperLib.ProbabilityTheory.DbscanReachable`,
  `PaperLib.ProbabilityTheory.DbscanDensityConnected`: direct density-reachability, its
  reflexive-transitive closure, and symmetric density-connectivity through a common ancestor.
- `PaperLib.ProbabilityTheory.dbscanCluster`, `PaperLib.ProbabilityTheory.dbscanClusters`,
  `PaperLib.ProbabilityTheory.dbscanNoise`: core-generated DBSCAN clusters, cluster collection, and
  noise complement.

## Main results

- `PaperLib.ProbabilityTheory.DbscanReachable.symm_of_isDbscanCore`,
  `PaperLib.ProbabilityTheory.dbscanDensityConnected_iff_dbscanReachable_of_isDbscanCore`:
  symmetry of reachability between core points and equivalence with density-connectivity from a
  core seed.
- `PaperLib.ProbabilityTheory.dbscanCluster_eq_of_isDbscanCore_mem`,
  `PaperLib.ProbabilityTheory.mem_dbscanClusters_iff`: Ester–Kriegel–Sander–Xu cluster
  characterization via reachability maximality, pairwise density-connectivity, and core-point
  containment.
- `PaperLib.ProbabilityTheory.mem_dbscanNoise_iff_not_reachable`,
  `PaperLib.ProbabilityTheory.dbscanNoise_disjoint_biUnion_dbscanClusters`,
  `PaperLib.ProbabilityTheory.dbscanNoise_union_biUnion_dbscanClusters`: noise characterization and
  partition decomposition of the index space.
- `PaperLib.ProbabilityTheory.dbscanClusters_one_eq_singleLinkPartition`,
  `PaperLib.ProbabilityTheory.isClusterPartition_dbscanClusters_one`,
  `PaperLib.ProbabilityTheory.exists_dbscan_enumeration`,
  `PaperLib.ProbabilityTheory.card_dbscanClusters_one_pos_and_le`: equivalence with single-linkage
  partitions at `minPts = 1` and `0 ≤ ε`, canonical block enumeration, and cluster count bounds.
- `PaperLib.ProbabilityTheory.exists_dbscan_minPts_two_core_and_noise`: Euclidean plane
  separation theorem exhibiting core points and nonempty noise at `minPts = 2`.

## References

* M. Ester, H.-P. Kriegel, J. Sander, and X. Xu, *A density-based algorithm for discovering clusters
  in large spatial databases with noise*, Proceedings of the Second International Conference on
  Knowledge Discovery and Data Mining (KDD-96), AAAI Press (1996), 226–231.
* M. Hahsler, M. Piekenbrock, and D. Doran, *dbscan: Fast Density-Based Clustering with R*,
  Journal of Statistical Software **91** (2019), no. 1, 1–30, `doi:10.18637/jss.v091.i01`.
* G. Carlsson and F. Mémoli, *Characterization, Stability and Convergence of Hierarchical Clustering
  Methods*, Journal of Machine Learning Research **11** (2010), 1425–1470.
* B. S. Everitt, S. Landau, and M. Leese, *Cluster Analysis*, Wiley, 1974.

## Tags

DBSCAN, density-based clustering, single-linkage clustering, pseudometric space
-/

public section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Closed Neighborhoods, Core Points, and Density-Reachability -/

section DbscanCoreAndReachability

variable {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]

/-- Closed `ε`-neighborhood `{j | dist (x i) (x j) ≤ ε}` around point `i`. -/
@[expose] noncomputable def dbscanEpsBall (x : ι → E) (ε : ℝ) (i : ι) : Finset ι :=
  @Finset.filter ι (fun j ↦ dist (x i) (x j) ≤ ε) (fun _ ↦ Classical.propDecidable _)
    Finset.univ

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.dbscanEpsBall`. -/
theorem dbscanEpsBall_def (x : ι → E) (ε : ℝ) (i : ι) : dbscanEpsBall x ε i =
    @Finset.filter ι (fun j ↦ dist (x i) (x j) ≤ ε) (fun _ ↦ Classical.propDecidable _)
      Finset.univ := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.dbscanEpsBall`. -/
@[simp, grind =] theorem mem_dbscanEpsBall (x : ι → E) (ε : ℝ) (i j : ι) :
    j ∈ dbscanEpsBall x ε i ↔ dist (x i) (x j) ≤ ε := by
  rw [dbscanEpsBall_def, @Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Every point lies in its own closed `ε`-neighborhood when `0 ≤ ε`. -/
theorem self_mem_dbscanEpsBall (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i : ι) :
    i ∈ dbscanEpsBall x ε i :=
  (mem_dbscanEpsBall x ε i i).2 (by rw [dist_self]; exact hε)

/-- When `ε < 0`, every closed `ε`-neighborhood is empty. -/
theorem dbscanEpsBall_empty_of_neg (x : ι → E) {ε : ℝ} (hε : ε < 0) (i : ι) :
    dbscanEpsBall x ε i = ∅ := by
  ext j
  simp only [mem_dbscanEpsBall, Finset.notMem_empty, iff_false, not_le]
  exact hε.trans_le dist_nonneg

/-- When `0 ≤ ε`, every closed `ε`-neighborhood has cardinality at least `1`. -/
theorem one_le_card_dbscanEpsBall (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i : ι) :
    1 ≤ (dbscanEpsBall x ε i).card :=
  Finset.card_pos.2 ⟨i, self_mem_dbscanEpsBall x hε i⟩

/-- Monotonicity of `dbscanEpsBall` with respect to the radius `ε`. -/
@[gcongr] theorem dbscanEpsBall_mono (x : ι → E) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (i : ι) :
    dbscanEpsBall x ε₁ i ⊆ dbscanEpsBall x ε₂ i := fun j hj ↦
  (mem_dbscanEpsBall x ε₂ i j).2 (((mem_dbscanEpsBall x ε₁ i j).1 hj).trans hε)

/-- DBSCAN core-point predicate: `minPts ≤ (dbscanEpsBall x ε i).card`. -/
@[expose] def IsDbscanCore (x : ι → E) (ε : ℝ) (minPts : ℕ) (i : ι) : Prop :=
  minPts ≤ (dbscanEpsBall x ε i).card

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.IsDbscanCore`. -/
theorem isDbscanCore_def (x : ι → E) (ε : ℝ) (minPts : ℕ) (i : ι) :
    IsDbscanCore x ε minPts i = (minPts ≤ (dbscanEpsBall x ε i).card) := rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsDbscanCore`. -/
@[simp, grind =] theorem isDbscanCore_iff (x : ι → E) (ε : ℝ) (minPts : ℕ) (i : ι) :
    IsDbscanCore x ε minPts i ↔ minPts ≤ (dbscanEpsBall x ε i).card := Iff.rfl

/-- At `minPts = 1` and `0 ≤ ε`, every point is a DBSCAN core point. -/
theorem isDbscanCore_one (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i : ι) :
    IsDbscanCore x ε 1 i := one_le_card_dbscanEpsBall x hε i

/-- Increasing the radius `ε` preserves the DBSCAN core-point property. -/
theorem IsDbscanCore.mono_eps {x : ι → E} {ε₁ ε₂ : ℝ} {minPts : ℕ} {i : ι}
    (h : IsDbscanCore x ε₁ minPts i) (hε : ε₁ ≤ ε₂) : IsDbscanCore x ε₂ minPts i :=
  h.trans (Finset.card_le_card (dbscanEpsBall_mono x hε i))

/-- Decreasing the threshold `minPts` preserves the DBSCAN core-point property. -/
theorem IsDbscanCore.anti_minPts {x : ι → E} {ε : ℝ} {m₁ m₂ : ℕ} {i : ι}
    (h : IsDbscanCore x ε m₂ i) (hm : m₁ ≤ m₂) : IsDbscanCore x ε m₁ i := hm.trans h

/-- Direct density-reachability in DBSCAN: `j` is core and `dist (x j) (x i) ≤ ε`. -/
@[expose] def DbscanDirectReachable (x : ι → E) (ε : ℝ) (minPts : ℕ) (j i : ι) : Prop :=
  IsDbscanCore x ε minPts j ∧ dist (x j) (x i) ≤ ε

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.DbscanDirectReachable`. -/
theorem dbscanDirectReachable_def (x : ι → E) (ε : ℝ) (minPts : ℕ) (j i : ι) :
    DbscanDirectReachable x ε minPts j i = (IsDbscanCore x ε minPts j ∧ dist (x j) (x i) ≤ ε) :=
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.DbscanDirectReachable`. -/
@[grind =] theorem dbscanDirectReachable_iff (x : ι → E) (ε : ℝ) (minPts : ℕ)
    (j i : ι) : DbscanDirectReachable x ε minPts j i ↔
      IsDbscanCore x ε minPts j ∧ dist (x j) (x i) ≤ ε := Iff.rfl

/-- The source point of a direct density-reachability step is a core point. -/
theorem DbscanDirectReachable.isDbscanCore {x : ι → E} {ε : ℝ} {minPts : ℕ} {j i : ι}
    (h : DbscanDirectReachable x ε minPts j i) : IsDbscanCore x ε minPts j := h.1

/-- Direct density-reachability bounds the pairwise distance by `ε`. -/
theorem DbscanDirectReachable.dist_le {x : ι → E} {ε : ℝ} {minPts : ℕ} {j i : ι}
    (h : DbscanDirectReachable x ε minPts j i) : dist (x j) (x i) ≤ ε := h.2

/-- Increasing the radius `ε` preserves `DbscanDirectReachable`. -/
theorem DbscanDirectReachable.mono_eps {x : ι → E} {ε₁ ε₂ : ℝ} {minPts : ℕ} {j i : ι}
    (h : DbscanDirectReachable x ε₁ minPts j i) (hε : ε₁ ≤ ε₂) :
    DbscanDirectReachable x ε₂ minPts j i :=
  ⟨h.1.mono_eps hε, h.2.trans hε⟩

/-- Decreasing the threshold `minPts` preserves `DbscanDirectReachable`. -/
theorem DbscanDirectReachable.anti_minPts {x : ι → E} {ε : ℝ} {m₁ m₂ : ℕ} {j i : ι}
    (h : DbscanDirectReachable x ε m₂ j i) (hm : m₁ ≤ m₂) :
    DbscanDirectReachable x ε m₁ j i :=
  ⟨h.1.anti_minPts hm, h.2⟩

/-- Density-reachability in DBSCAN: reflexive-transitive closure of `DbscanDirectReachable`. -/
@[expose] def DbscanReachable (x : ι → E) (ε : ℝ) (minPts : ℕ) (j i : ι) : Prop :=
  Relation.ReflTransGen (DbscanDirectReachable x ε minPts) j i

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.DbscanReachable`. -/
theorem dbscanReachable_def (x : ι → E) (ε : ℝ) (minPts : ℕ) (j i : ι) :
    DbscanReachable x ε minPts j i =
      Relation.ReflTransGen (DbscanDirectReachable x ε minPts) j i := rfl

/-- Characterization of `PaperLib.ProbabilityTheory.DbscanReachable`. -/
@[simp, grind =] theorem dbscanReachable_iff (x : ι → E) (ε : ℝ) (minPts : ℕ) (j i : ι) :
    DbscanReachable x ε minPts j i ↔
      Relation.ReflTransGen (DbscanDirectReachable x ε minPts) j i := Iff.rfl

/-- Reflexivity of `DbscanReachable`. -/
theorem DbscanReachable.refl (x : ι → E) (ε : ℝ) (minPts : ℕ) (i : ι) :
    DbscanReachable x ε minPts i i := Relation.ReflTransGen.refl

/-- Embedding of direct density-reachability into `DbscanReachable`. -/
theorem DbscanReachable.of_direct {x : ι → E} {ε : ℝ} {minPts : ℕ} {j i : ι}
    (h : DbscanDirectReachable x ε minPts j i) : DbscanReachable x ε minPts j i :=
  Relation.ReflTransGen.single h

/-- Transitivity of `DbscanReachable`. -/
theorem DbscanReachable.trans {x : ι → E} {ε : ℝ} {minPts : ℕ} {k j i : ι}
    (hkj : DbscanReachable x ε minPts k j) (hji : DbscanReachable x ε minPts j i) :
    DbscanReachable x ε minPts k i := Relation.ReflTransGen.trans hkj hji

/-- Increasing the radius `ε` preserves `DbscanReachable`. -/
theorem DbscanReachable.mono_eps {x : ι → E} {ε₁ ε₂ : ℝ} {minPts : ℕ} {j i : ι}
    (h : DbscanReachable x ε₁ minPts j i) (hε : ε₁ ≤ ε₂) :
    DbscanReachable x ε₂ minPts j i := by
  rw [dbscanReachable_iff] at h ⊢
  exact Relation.ReflTransGen.mono (fun _ _ hstep ↦ DbscanDirectReachable.mono_eps hstep hε) j i h

/-- Decreasing the threshold `minPts` preserves `DbscanReachable`. -/
theorem DbscanReachable.anti_minPts {x : ι → E} {ε : ℝ} {m₁ m₂ : ℕ} {j i : ι}
    (h : DbscanReachable x ε m₂ j i) (hm : m₁ ≤ m₂) :
    DbscanReachable x ε m₁ j i := by
  rw [dbscanReachable_iff] at h ⊢
  exact Relation.ReflTransGen.mono (fun _ _ hstep ↦ DbscanDirectReachable.anti_minPts hstep hm)
    j i h

/-- Symmetry of `DbscanReachable` whenever the target point is also a core point. -/
theorem DbscanReachable.symm_of_isDbscanCore {x : ι → E} {ε : ℝ} {minPts : ℕ}
    {j i : ι} (hi : IsDbscanCore x ε minPts i) (hji : DbscanReachable x ε minPts j i) :
    DbscanReachable x ε minPts i j := by
  rw [dbscanReachable_iff] at hji ⊢
  induction hji with
  | refl => exact .refl
  | @tail _ _ _ hbc ih =>
    exact (Relation.ReflTransGen.single ⟨hi, by rw [dist_comm]; exact hbc.2⟩).trans (ih hbc.1)

/-- Density-connectivity in DBSCAN: `i` and `j` are density-reachable from a common point `o`. -/
@[expose] def DbscanDensityConnected (x : ι → E) (ε : ℝ) (minPts : ℕ) (i j : ι) : Prop :=
  ∃ o : ι, DbscanReachable x ε minPts o i ∧ DbscanReachable x ε minPts o j

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.DbscanDensityConnected`. -/
theorem dbscanDensityConnected_def (x : ι → E) (ε : ℝ) (minPts : ℕ) (i j : ι) :
    DbscanDensityConnected x ε minPts i j =
      ∃ o : ι, DbscanReachable x ε minPts o i ∧ DbscanReachable x ε minPts o j := rfl

/-- Characterization of `PaperLib.ProbabilityTheory.DbscanDensityConnected`. -/
@[grind =] theorem dbscanDensityConnected_iff (x : ι → E) (ε : ℝ) (minPts : ℕ)
    (i j : ι) : DbscanDensityConnected x ε minPts i j ↔
      ∃ o : ι, DbscanReachable x ε minPts o i ∧ DbscanReachable x ε minPts o j := Iff.rfl

/-- Reflexivity of `DbscanDensityConnected`. -/
theorem DbscanDensityConnected.refl (x : ι → E) (ε : ℝ) (minPts : ℕ) (i : ι) :
    DbscanDensityConnected x ε minPts i i :=
  ⟨i, .refl x ε minPts i, .refl x ε minPts i⟩

/-- Symmetry of `DbscanDensityConnected`. -/
theorem DbscanDensityConnected.symm {x : ι → E} {ε : ℝ} {minPts : ℕ} {i j : ι}
    (h : DbscanDensityConnected x ε minPts i j) : DbscanDensityConnected x ε minPts j i :=
  let ⟨o, hoi, hoj⟩ := h; ⟨o, hoj, hoi⟩

/-- Increasing the radius `ε` preserves `DbscanDensityConnected`. -/
theorem DbscanDensityConnected.mono_eps {x : ι → E} {ε₁ ε₂ : ℝ} {minPts : ℕ} {i j : ι}
    (h : DbscanDensityConnected x ε₁ minPts i j) (hε : ε₁ ≤ ε₂) :
    DbscanDensityConnected x ε₂ minPts i j :=
  let ⟨o, hoi, hoj⟩ := h; ⟨o, hoi.mono_eps hε, hoj.mono_eps hε⟩

/-- Decreasing the threshold `minPts` preserves `DbscanDensityConnected`. -/
theorem DbscanDensityConnected.anti_minPts {x : ι → E} {ε : ℝ} {m₁ m₂ : ℕ} {i j : ι}
    (h : DbscanDensityConnected x ε m₂ i j) (hm : m₁ ≤ m₂) :
    DbscanDensityConnected x ε m₁ i j :=
  let ⟨o, hoi, hoj⟩ := h; ⟨o, hoi.anti_minPts hm, hoj.anti_minPts hm⟩

/-- From a core point `c`, density-connectivity coincides with density-reachability. -/
theorem dbscanDensityConnected_iff_dbscanReachable_of_isDbscanCore {x : ι → E} {ε : ℝ}
    {minPts : ℕ} {c : ι} (hc : IsDbscanCore x ε minPts c) (i : ι) :
    DbscanDensityConnected x ε minPts c i ↔ DbscanReachable x ε minPts c i :=
  ⟨fun ⟨_, hoc, hoi⟩ ↦ (hoc.symm_of_isDbscanCore hc).trans hoi,
   fun hci ↦ ⟨c, .refl x ε minPts c, hci⟩⟩

end DbscanCoreAndReachability

/-! ### Section 2: DBSCAN Clusters, Maximality/Connectivity Characterization, and Noise -/

section DbscanClustersAndNoise

variable {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]

/-- DBSCAN cluster generated by seed `c`: density-reachable points if `c` is core, else `∅`. -/
@[expose] noncomputable def dbscanCluster (x : ι → E) (ε : ℝ) (minPts : ℕ) (c : ι) : Finset ι :=
  @ite (Finset ι) (IsDbscanCore x ε minPts c) (Classical.propDecidable _)
    (@Finset.filter ι (DbscanReachable x ε minPts c) (fun _ ↦ Classical.propDecidable _)
      Finset.univ) ∅

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.dbscanCluster`. -/
theorem dbscanCluster_def (x : ι → E) (ε : ℝ) (minPts : ℕ) (c : ι) :
    dbscanCluster x ε minPts c = @ite (Finset ι) (IsDbscanCore x ε minPts c)
      (Classical.propDecidable _) (@Finset.filter ι (DbscanReachable x ε minPts c)
        (fun _ ↦ Classical.propDecidable _) Finset.univ) ∅ := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.dbscanCluster`. -/
@[simp, grind =] theorem mem_dbscanCluster (x : ι → E) (ε : ℝ) (minPts : ℕ) (c i : ι) :
    i ∈ dbscanCluster x ε minPts c ↔
      IsDbscanCore x ε minPts c ∧ DbscanReachable x ε minPts c i := by
  rw [dbscanCluster_def]
  split_ifs with hc
  · rw [@Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_and_self]
    exact fun _ ↦ hc
  · simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun h ↦ absurd h hc

/-- Non-core seeds generate the empty DBSCAN cluster. -/
theorem dbscanCluster_eq_empty_of_not_isDbscanCore {x : ι → E} {ε : ℝ} {minPts : ℕ} {c : ι}
    (hc : ¬ IsDbscanCore x ε minPts c) : dbscanCluster x ε minPts c = ∅ := by
  ext i
  simp only [mem_dbscanCluster, Finset.notMem_empty, iff_false, not_and]
  exact fun h ↦ absurd h hc

/-- Every core point belongs to the DBSCAN cluster it generates. -/
theorem self_mem_dbscanCluster {x : ι → E} {ε : ℝ} {minPts : ℕ} {c : ι}
    (hc : IsDbscanCore x ε minPts c) : c ∈ dbscanCluster x ε minPts c :=
  (mem_dbscanCluster x ε minPts c c).2 ⟨hc, DbscanReachable.refl x ε minPts c⟩

/-- The DBSCAN cluster generated by any core point is nonempty. -/
theorem dbscanCluster_nonempty_of_isDbscanCore {x : ι → E} {ε : ℝ} {minPts : ℕ}
    {c : ι} (hc : IsDbscanCore x ε minPts c) : (dbscanCluster x ε minPts c).Nonempty :=
  ⟨c, self_mem_dbscanCluster hc⟩

/-- Increasing the radius `ε` enlarges every seed's DBSCAN cluster. -/
@[gcongr] theorem dbscanCluster_mono_eps (x : ι → E) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (minPts : ℕ)
    (c : ι) : dbscanCluster x ε₁ minPts c ⊆ dbscanCluster x ε₂ minPts c := by
  intro i hi
  rw [mem_dbscanCluster] at hi ⊢
  exact ⟨hi.1.mono_eps hε, hi.2.mono_eps hε⟩

/-- From a core seed `c`, membership in `dbscanCluster x ε minPts c` is equivalent to
density-connectivity to `c`. -/
theorem mem_dbscanCluster_iff_dbscanDensityConnected {x : ι → E} {ε : ℝ} {minPts : ℕ} {c : ι}
    (hc : IsDbscanCore x ε minPts c) (i : ι) :
    i ∈ dbscanCluster x ε minPts c ↔ DbscanDensityConnected x ε minPts c i := by
  rw [mem_dbscanCluster, dbscanDensityConnected_iff_dbscanReachable_of_isDbscanCore hc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩

/-- Two core points generate the same DBSCAN cluster iff one belongs to the other's cluster. -/
theorem dbscanCluster_eq_iff_of_isDbscanCore {x : ι → E} {ε : ℝ} {minPts : ℕ}
    {c₁ c₂ : ι} (hc₁ : IsDbscanCore x ε minPts c₁) (hc₂ : IsDbscanCore x ε minPts c₂) :
    c₂ ∈ dbscanCluster x ε minPts c₁ ↔
      dbscanCluster x ε minPts c₁ = dbscanCluster x ε minPts c₂ := by
  refine ⟨fun hmem ↦ ?_, fun heq ↦ heq ▸ self_mem_dbscanCluster hc₂⟩
  have h12 := ((mem_dbscanCluster x ε minPts c₁ c₂).1 hmem).2
  ext i
  simp only [mem_dbscanCluster, hc₁, hc₂, true_and]
  exact ⟨fun h ↦ (h12.symm_of_isDbscanCore hc₂).trans h, fun h ↦ h12.trans h⟩

/-- Collection of all DBSCAN clusters generated by core points of `x`. -/
@[expose] noncomputable def dbscanClusters (x : ι → E) (ε : ℝ) (minPts : ℕ) :
    Finset (Finset ι) :=
  @Finset.image ι (Finset ι) (Classical.typeDecidableEq _) (dbscanCluster x ε minPts)
    (@Finset.filter ι (IsDbscanCore x ε minPts) (fun _ ↦ Classical.propDecidable _)
      Finset.univ)

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.dbscanClusters`. -/
theorem dbscanClusters_def (x : ι → E) (ε : ℝ) (minPts : ℕ) : dbscanClusters x ε minPts =
    @Finset.image ι (Finset ι) (Classical.typeDecidableEq _) (dbscanCluster x ε minPts)
      (@Finset.filter ι (IsDbscanCore x ε minPts) (fun _ ↦ Classical.propDecidable _)
        Finset.univ) := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.dbscanClusters`. -/
@[grind =] theorem mem_dbscanClusters (x : ι → E) (ε : ℝ) (minPts : ℕ)
    (C : Finset ι) : C ∈ dbscanClusters x ε minPts ↔
      ∃ c : ι, IsDbscanCore x ε minPts c ∧ dbscanCluster x ε minPts c = C := by
  rw [dbscanClusters_def, @Finset.mem_image]
  simp only [@Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every cluster in `dbscanClusters` is nonempty. -/
theorem nonempty_of_mem_dbscanClusters {x : ι → E} {ε : ℝ} {minPts : ℕ}
    {C : Finset ι} (hC : C ∈ dbscanClusters x ε minPts) : C.Nonempty := by
  obtain ⟨c, hc, rfl⟩ := (mem_dbscanClusters x ε minPts C).1 hC
  exact dbscanCluster_nonempty_of_isDbscanCore hc

/-- Reachability maximality: every cluster in `dbscanClusters` is closed under `DbscanReachable`. -/
theorem mem_dbscanCluster_of_reachable {x : ι → E} {ε : ℝ} {minPts : ℕ}
    {C : Finset ι} (hC : C ∈ dbscanClusters x ε minPts) {p q : ι}
    (hp : p ∈ C) (hpq : DbscanReachable x ε minPts p q) : q ∈ C := by
  obtain ⟨c, hc, rfl⟩ := (mem_dbscanClusters x ε minPts C).1 hC
  exact (mem_dbscanCluster x ε minPts c q).2
    ⟨hc, ((mem_dbscanCluster x ε minPts c p).1 hp).2.trans hpq⟩

/-- Pairwise density-connectivity: any two points in a DBSCAN cluster are density-connected. -/
theorem dbscanDensityConnected_of_mem_dbscanClusters {x : ι → E} {ε : ℝ} {minPts : ℕ}
    {C : Finset ι} (hC : C ∈ dbscanClusters x ε minPts) {p q : ι}
    (hp : p ∈ C) (hq : q ∈ C) : DbscanDensityConnected x ε minPts p q := by
  obtain ⟨c, _, rfl⟩ := (mem_dbscanClusters x ε minPts C).1 hC
  exact ⟨c, ((mem_dbscanCluster x ε minPts c p).1 hp).2,
    ((mem_dbscanCluster x ε minPts c q).1 hq).2⟩

/-- Ester–Kriegel–Sander–Xu cluster uniqueness lemma: any subset `C` closed under
`DbscanReachable` and pairwise `DbscanDensityConnected` equals `dbscanCluster x ε minPts c` for
every core point `c ∈ C`. -/
theorem dbscanCluster_eq_of_isDbscanCore_mem {x : ι → E} {ε : ℝ} {minPts : ℕ}
    {C : Finset ι} (hmax : ∀ {p q : ι}, p ∈ C → DbscanReachable x ε minPts p q → q ∈ C)
    (hconn : ∀ {p q : ι}, p ∈ C → q ∈ C → DbscanDensityConnected x ε minPts p q)
    {c : ι} (hcC : c ∈ C) (hc : IsDbscanCore x ε minPts c) :
    C = dbscanCluster x ε minPts c := by
  ext q
  refine ⟨fun hq ↦ (mem_dbscanCluster x ε minPts c q).2 ⟨hc, ?_⟩,
    fun hq ↦ hmax hcC ((mem_dbscanCluster x ε minPts c q).1 hq).2⟩
  exact (dbscanDensityConnected_iff_dbscanReachable_of_isDbscanCore hc q).1 (hconn hcC hq)

/-- Ester–Kriegel–Sander–Xu cluster characterization: `C ∈ dbscanClusters x ε minPts` if and only
if `C` contains a core point, is closed under `DbscanReachable` (maximality), and is pairwise
`DbscanDensityConnected` (connectivity). -/
theorem mem_dbscanClusters_iff (x : ι → E) (ε : ℝ) (minPts : ℕ) (C : Finset ι) :
    C ∈ dbscanClusters x ε minPts ↔
      (∃ c ∈ C, IsDbscanCore x ε minPts c) ∧
      (∀ p ∈ C, ∀ q, DbscanReachable x ε minPts p q → q ∈ C) ∧
      (∀ p ∈ C, ∀ q ∈ C, DbscanDensityConnected x ε minPts p q) := by
  refine ⟨fun hC ↦ ?_, fun ⟨⟨c, hcC, hc⟩, hmax, hconn⟩ ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := (mem_dbscanClusters x ε minPts C).1 hC
    exact ⟨⟨c, self_mem_dbscanCluster hc, hc⟩,
      fun p hp q hpq ↦ mem_dbscanCluster_of_reachable hC hp hpq,
      fun p hp q hq ↦ dbscanDensityConnected_of_mem_dbscanClusters hC hp hq⟩
  · exact (mem_dbscanClusters x ε minPts C).2
      ⟨c, hc, (dbscanCluster_eq_of_isDbscanCore_mem (fun hp hpq ↦ hmax _ hp _ hpq)
        (fun hp hq ↦ hconn _ hp _ hq) hcC hc).symm⟩

/-- DBSCAN noise set: points not belonging to any cluster in `dbscanClusters`. -/
@[expose] noncomputable def dbscanNoise (x : ι → E) (ε : ℝ) (minPts : ℕ) : Finset ι :=
  @Finset.filter ι (fun i ↦ ∀ C ∈ dbscanClusters x ε minPts, i ∉ C)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.dbscanNoise`. -/
theorem dbscanNoise_def (x : ι → E) (ε : ℝ) (minPts : ℕ) : dbscanNoise x ε minPts =
    @Finset.filter ι (fun i ↦ ∀ C ∈ dbscanClusters x ε minPts, i ∉ C)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.dbscanNoise`. -/
@[grind =] theorem mem_dbscanNoise (x : ι → E) (ε : ℝ) (minPts : ℕ) (i : ι) :
    i ∈ dbscanNoise x ε minPts ↔ ∀ C ∈ dbscanClusters x ε minPts, i ∉ C := by
  rw [dbscanNoise_def, @Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- A point belongs to `dbscanNoise` iff it is not density-reachable from any core point. -/
theorem mem_dbscanNoise_iff_not_reachable (x : ι → E) (ε : ℝ) (minPts : ℕ) (i : ι) :
    i ∈ dbscanNoise x ε minPts ↔
      ∀ c : ι, IsDbscanCore x ε minPts c → ¬ DbscanReachable x ε minPts c i := by
  rw [mem_dbscanNoise]
  refine ⟨fun h c hc hci ↦ h _ ((mem_dbscanClusters x ε minPts _).2
    ⟨c, hc, rfl⟩) ((mem_dbscanCluster x ε minPts c i).2 ⟨hc, hci⟩), fun h C hC hiC ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := (mem_dbscanClusters x ε minPts C).1 hC
  exact h c hc ((mem_dbscanCluster x ε minPts c i).1 hiC).2

/-- Increasing the radius `ε` shrinks the DBSCAN noise set. -/
@[gcongr] theorem dbscanNoise_anti_eps (x : ι → E) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (minPts : ℕ) :
    dbscanNoise x ε₂ minPts ⊆ dbscanNoise x ε₁ minPts := by
  intro i hi
  rw [mem_dbscanNoise_iff_not_reachable] at hi ⊢
  intro c hc hci
  exact hi c (hc.mono_eps hε) (hci.mono_eps hε)

/-- Increasing the threshold `minPts` enlarges the DBSCAN noise set. -/
@[gcongr] theorem dbscanNoise_mono_minPts (x : ι → E) (ε : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    dbscanNoise x ε m₁ ⊆ dbscanNoise x ε m₂ := by
  intro i hi
  rw [mem_dbscanNoise_iff_not_reachable] at hi ⊢
  intro c hc hci
  exact hi c (hc.anti_minPts hm) (hci.anti_minPts hm)

/-- The DBSCAN noise set is disjoint from the union of all DBSCAN clusters. -/
theorem dbscanNoise_disjoint_biUnion_dbscanClusters [DecidableEq ι] (x : ι → E) (ε : ℝ)
    (minPts : ℕ) :
    Disjoint (dbscanNoise x ε minPts) ((dbscanClusters x ε minPts).biUnion id) := by
  rw [Finset.disjoint_left]
  intro i hi hbi
  obtain ⟨C, hC, hiC⟩ := Finset.mem_biUnion.1 hbi
  exact (mem_dbscanNoise x ε minPts i).1 hi C hC hiC

/-- Every point lies either in `dbscanNoise` or in at least one cluster of `dbscanClusters`. -/
theorem dbscanNoise_union_biUnion_dbscanClusters [DecidableEq ι] (x : ι → E) (ε : ℝ)
    (minPts : ℕ) :
    dbscanNoise x ε minPts ∪ (dbscanClusters x ε minPts).biUnion id = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_dbscanNoise, Finset.mem_biUnion, id_eq, Finset.mem_univ,
    iff_true]
  by_cases h : ∀ C ∈ dbscanClusters x ε minPts, i ∉ C
  · exact Or.inl h
  · push Not at h
    exact Or.inr h

end DbscanClustersAndNoise

/-! ### Section 3: Equivalence with Single-Linkage Clustering at `minPts = 1` and `0 ≤ ε` -/

section DbscanSingleLinkage

variable {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]

/-- At `minPts = 1` and `0 ≤ ε`, DBSCAN produces no noise points. -/
theorem dbscanNoise_one_eq_empty (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) : dbscanNoise x ε 1 = ∅ := by
  ext i
  simp only [mem_dbscanNoise_iff_not_reachable, Finset.notMem_empty, iff_false]
  push Not
  exact ⟨i, isDbscanCore_one x hε i, .refl x ε 1 i⟩

/-- At `minPts = 1` and `0 ≤ ε`, direct density-reachability coincides with `SingleLinkStep`. -/
theorem dbscanDirectReachable_one_iff_singleLinkStep (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε)
    (j i : ι) : DbscanDirectReachable x ε 1 j i ↔
      SingleLinkStep Finset.univ (fun a b ↦ dist (x a) (x b)) ε j i := by
  simp only [dbscanDirectReachable_iff, singleLinkStep_iff, Finset.mem_univ, true_and]
  exact and_iff_right (isDbscanCore_one x hε j)

/-- At `minPts = 1` and `0 ≤ ε`, density-reachability coincides with `SingleLinkRel`. -/
theorem dbscanReachable_one_iff_singleLinkRel (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε)
    (j i : ι) : DbscanReachable x ε 1 j i ↔
      SingleLinkRel Finset.univ (fun a b ↦ dist (x a) (x b)) ε j i := by
  have hstep : DbscanDirectReachable x ε 1 =
      SingleLinkStep Finset.univ (fun a b ↦ dist (x a) (x b)) ε := by
    ext a b
    exact dbscanDirectReachable_one_iff_singleLinkStep x hε a b
  rw [dbscanReachable_iff, hstep, singleLinkRel_iff]
  simp only [Finset.mem_univ, true_and]

/-- At `minPts = 1` and `0 ≤ ε`, density-connectivity coincides with `SingleLinkRel`. -/
theorem dbscanDensityConnected_one_iff_singleLinkRel (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε)
    (i j : ι) : DbscanDensityConnected x ε 1 i j ↔
      SingleLinkRel Finset.univ (fun a b ↦ dist (x a) (x b)) ε i j := by
  refine ⟨fun ⟨o, hoi, hoj⟩ ↦ ?_, fun hij ↦ ⟨i, .refl x ε 1 i,
    (dbscanReachable_one_iff_singleLinkRel x hε i j).2 hij⟩⟩
  rw [dbscanReachable_one_iff_singleLinkRel x hε] at hoi hoj
  exact (hoi.symm fun a _ b _ ↦ dist_comm (x a) (x b)).trans hoj

/-- At `minPts = 1` and `0 ≤ ε`, each DBSCAN cluster equals the single-linkage cluster. -/
theorem dbscanCluster_one_eq_singleLinkCluster (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε)
    (c : ι) : dbscanCluster x ε 1 c =
      singleLinkCluster Finset.univ (fun a b ↦ dist (x a) (x b)) ε c := by
  ext i
  rw [mem_dbscanCluster, mem_singleLinkCluster, dbscanReachable_one_iff_singleLinkRel x hε]
  exact and_iff_right (isDbscanCore_one x hε c)

/-- At `minPts = 1` and `0 ≤ ε`, `dbscanClusters x ε 1` equals `singleLinkPartition`. -/
theorem dbscanClusters_one_eq_singleLinkPartition (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) :
    dbscanClusters x ε 1 =
      singleLinkPartition Finset.univ (fun a b ↦ dist (x a) (x b)) ε := by
  ext C
  simp only [mem_dbscanClusters, mem_singleLinkPartition, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, _, h⟩ ↦ ⟨c, h ▸ (dbscanCluster_one_eq_singleLinkCluster x hε c).symm⟩,
    fun ⟨c, h⟩ ↦ ⟨c, isDbscanCore_one x hε c, h ▸ dbscanCluster_one_eq_singleLinkCluster x hε c⟩⟩

/-- At `minPts = 1` and `0 ≤ ε`, `dbscanClusters x ε 1` forms a valid `IsClusterPartition`. -/
theorem isClusterPartition_dbscanClusters_one [DecidableEq ι] (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) :
    IsClusterPartition Finset.univ (dbscanClusters x ε 1) id := by
  rw [dbscanClusters_one_eq_singleLinkPartition x hε]
  exact isClusterPartition_singleLinkPartition fun a _ b _ ↦ dist_comm (x a) (x b)

/-- Canonical enumeration of `dbscanClusters x ε 1` (`minPts = 1`, `0 ≤ ε`): indexing the DBSCAN
partition by `Fin (dbscanClusters x ε 1).card` yields an injective family of nonempty blocks
forming an `IsClusterPartition` of `Finset.univ`. -/
theorem exists_dbscan_enumeration [DecidableEq ι] (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ I : Fin (dbscanClusters x ε 1).card → Finset ι,
      Finset.image I Finset.univ = dbscanClusters x ε 1 ∧
      Function.Injective I ∧
      IsClusterPartition Finset.univ Finset.univ I ∧
      ∀ l : Fin (dbscanClusters x ε 1).card, (I l).Nonempty := by
  classical
  let e := (dbscanClusters x ε 1).equivFin
  let I : Fin (dbscanClusters x ε 1).card → Finset ι := fun l ↦ (e.symm l).1
  have hinj : Function.Injective I := fun l₁ l₂ h ↦ e.symm.injective (Subtype.ext h)
  have himg : Finset.image I Finset.univ = dbscanClusters x ε 1 := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, I]
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (e.symm l).2, fun hB ↦ ⟨e ⟨B, hB⟩, by simp⟩⟩
  have hpart_id := (isClusterPartition_iff _ _ _).1
    (isClusterPartition_dbscanClusters_one x hε)
  refine ⟨I, himg, hinj, (isClusterPartition_iff _ _ _).2 ⟨?_, ?_⟩,
    fun l ↦ nonempty_of_mem_dbscanClusters (e.symm l).2⟩
  · rw [show Finset.univ.biUnion I = (Finset.image I Finset.univ).biUnion id by ext i; simp, himg]
    exact hpart_id.1
  · exact fun l₁ _ l₂ _ hne ↦ hpart_id.2 (e.symm l₁).2 (e.symm l₂).2 fun h ↦ hne (hinj h)

/-- When `ι` is nonempty and `0 ≤ ε`, the DBSCAN cluster count `(dbscanClusters x ε 1).card` lies
between `1` and `Fintype.card ι`. -/
theorem card_dbscanClusters_one_pos_and_le [Nonempty ι] (x : ι → E) {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ (dbscanClusters x ε 1).card ∧ (dbscanClusters x ε 1).card ≤ Fintype.card ι := by
  classical
  obtain ⟨I, -, -, hP, hne⟩ := exists_dbscan_enumeration x hε
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpos : 1 ≤ (dbscanClusters x ε 1).card :=
    Finset.card_pos.2 ⟨dbscanCluster x ε 1 i₀,
      (mem_dbscanClusters x ε 1 _).2 ⟨i₀, isDbscanCore_one x hε i₀, rfl⟩⟩
  have hle : (dbscanClusters x ε 1).card ≤ Fintype.card ι := by
    calc (dbscanClusters x ε 1).card
        = ∑ _l : Fin (dbscanClusters x ε 1).card, 1 := by simp
      _ ≤ ∑ l : Fin (dbscanClusters x ε 1).card, (I l).card :=
          Finset.sum_le_sum fun l _ ↦ (hne l).card_pos
      _ = Fintype.card ι := by simpa using hP.card_sum
  exact ⟨hpos, hle⟩

end DbscanSingleLinkage

/-! ### Section 4: Planar Euclidean Core/Noise Separation -/

section DbscanWitness

/-- Concrete `minPts = 2` DBSCAN witness in the Euclidean plane exhibiting core points and
nonempty noise. -/
theorem exists_dbscan_minPts_two_core_and_noise :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ IsDbscanCore x ε 2 0 ∧ IsDbscanCore x ε 2 1 ∧ ¬ IsDbscanCore x ε 2 2 ∧
      dbscanClusters x ε 2 = {{0, 1}} ∧ dbscanNoise x ε 2 = {2} ∧
      (dbscanNoise x ε 2).Nonempty := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[5, 0]]
  let c : Fin 3 → ℝ := ![0, 1, 5]
  -- Step 1: Reduce planar Euclidean distances along the horizontal axis to 1D differences.
  have hline : ∀ a b : ℝ,
      dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[b, 0] = |a - b| := fun a b ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hdist : ∀ i j : Fin 3, dist (x i) (x j) = |c i - c j| := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> exact hline _ _
  -- Step 2: Determine closed 1-balls and core-point status for each index.
  have hb0 : dbscanEpsBall x 1 0 = {0, 1} := by
    ext i
    rw [mem_dbscanEpsBall, hdist]
    fin_cases i <;> norm_num [c]
  have hb1 : dbscanEpsBall x 1 1 = {0, 1} := by
    ext i
    rw [mem_dbscanEpsBall, hdist]
    fin_cases i <;> norm_num [c]
  have hb2 : dbscanEpsBall x 1 2 = {2} := by
    ext i
    rw [mem_dbscanEpsBall, hdist]
    fin_cases i <;> norm_num [c]
  have hc0 : IsDbscanCore x 1 2 0 := by rw [isDbscanCore_iff, hb0]; decide
  have hc1 : IsDbscanCore x 1 2 1 := by rw [isDbscanCore_iff, hb1]; decide
  have hc2 : ¬ IsDbscanCore x 1 2 2 := by rw [isDbscanCore_iff, hb2]; decide
  -- Step 3: Compute the unique core-generated cluster `{0, 1}` and noise `{2}`.
  have hfar : ¬ (dist (x 0) (x 2) ≤ 1) ∧ ¬ (dist (x 1) (x 2) ≤ 1) := by
    rw [hdist, hdist]
    constructor <;> norm_num [c]
  have hcl0 : dbscanCluster x 1 2 0 = {0, 1} := by
    ext i
    rw [mem_dbscanCluster]
    refine ⟨fun ⟨_, h0i⟩ ↦ ?_, fun hi ↦ ?_⟩
    · rw [dbscanReachable_iff] at h0i
      have hstay : ∀ {a b : Fin 3}, Relation.ReflTransGen (DbscanDirectReachable x 1 2) a b →
          a = 0 ∨ a = 1 → b = 0 ∨ b = 1 := fun hab ha ↦ by
        induction hab with
        | refl => exact ha
        | @tail _ v _ huv ih =>
          rcases ih with rfl | rfl <;> fin_cases v
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd huv.2 hfar.1
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd huv.2 hfar.2
      rcases hstay h0i (Or.inl rfl) with rfl | rfl <;> simp
    · rcases Finset.mem_insert.1 hi with rfl | hi1
      · exact ⟨hc0, .refl x 1 2 0⟩
      · exact ⟨hc0, .of_direct ⟨hc0, by rw [Finset.mem_singleton.1 hi1, hdist]; norm_num [c]⟩⟩
  have hclusters : dbscanClusters x 1 2 = {{0, 1}} := by
    ext C
    rw [mem_dbscanClusters, Finset.mem_singleton]
    refine ⟨fun ⟨s, hs, h⟩ ↦ h ▸ ?_, fun hC ↦ ⟨0, hc0, hcl0.trans hC.symm⟩⟩
    have hcl1 : dbscanCluster x 1 2 1 = {0, 1} :=
      ((dbscanCluster_eq_iff_of_isDbscanCore hc0 hc1).1 (by rw [hcl0]; simp)).symm.trans hcl0
    fin_cases s
    exacts [hcl0, hcl1, absurd hs hc2]
  have hnoise : dbscanNoise x 1 2 = {2} := by
    ext i
    rw [mem_dbscanNoise, hclusters, Finset.mem_singleton]
    fin_cases i <;> simp
  exact ⟨x, 1, zero_lt_one, hc0, hc1, hc2, hclusters, hnoise, hnoise ▸ Finset.singleton_nonempty 2⟩

end DbscanWitness

end PaperLib.ProbabilityTheory
