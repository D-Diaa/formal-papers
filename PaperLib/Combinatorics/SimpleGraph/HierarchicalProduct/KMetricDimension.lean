module

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# $k$-Metric Dimension, Distance Spheres, and Relative $k$-Metric Dimension

This module develops $k$-metric representations, $k$-metric generators, $k$-metric dimension in
`ℕ∞`, $k$-metric bases, distance spheres, relative $k$-metric dimension
`PaperLib.SimpleGraph.relKMetricDim`, and rooted-path sphere characterizations on canonical
`Mathlib` `SimpleGraph` carriers under standard Lean axioms:

1. **Metric representations (`PaperLib.SimpleGraph.metricERepr`,
   `PaperLib.SimpleGraph.metricRepr`)**: extended (`ℕ∞`-valued) and finite (`ℕ`-valued) metric
   representation vectors with respect to an indexed landmark family, with evaluation rules and
   separation characterizations.
2. **$k$-metric generators, $k$-metric dimension, and $k$-metric bases**:
   `PaperLib.SimpleGraph.IsKMetricGeneratorFor`, `PaperLib.SimpleGraph.IsKMetricGenerator`,
   `PaperLib.SimpleGraph.kMetricDim`, and `PaperLib.SimpleGraph.IsKMetricBasis`, with connected
   `dist` reductions, `Finset.filter` cardinality characterizations, monotonicity, basis existence
   below `⊤`, isomorphism invariance, bridges to `SimpleGraph.metricDim` at `k = 1` and
   `SimpleGraph.faultTolerantMetricDim` at `k = 2`, and twin separation/impossibility bounds.
3. **Distance spheres, relative $k$-metric dimension, and rooted paths**:
   `SimpleGraph.distSphere`, `PaperLib.SimpleGraph.IsRelKMetricGenerator`,
   `PaperLib.SimpleGraph.relKMetricDim`, the union-of-family characterization
   `PaperLib.SimpleGraph.relKMetricDim_eq_iInf_biUnion`, basepoint removal
   `PaperLib.SimpleGraph.IsRelKMetricGenerator.diff_singleton`,
   `PaperLib.SimpleGraph.IsRootedPath`, exact path distances
   `PaperLib.SimpleGraph.dist_pathGraph_eq_max_sub_min`, the finite connected sphere equivalence
   `PaperLib.SimpleGraph.isRootedPath_iff_forall_distSphere_subsingleton`, and exact evaluations
   on complete graphs and path graphs.

## Main definitions

* `PaperLib.SimpleGraph.metricERepr`, `PaperLib.SimpleGraph.metricRepr`: extended (`ℕ∞`) and
  finite (`ℕ`) metric representation vectors with respect to an indexed landmark family.
* `PaperLib.SimpleGraph.IsKMetricGeneratorFor`, `PaperLib.SimpleGraph.IsKMetricGenerator`,
  `PaperLib.SimpleGraph.kMetricDim`, `PaperLib.SimpleGraph.IsKMetricBasis`: $k$-metric
  generators, $k$-metric dimension in `ℕ∞`, and $k$-metric bases.
* `PaperLib.SimpleGraph.IsRelKMetricGenerator`, `PaperLib.SimpleGraph.relKMetricDim`,
  `PaperLib.SimpleGraph.IsRootedPath`: relative $k$-metric generators and dimension with respect to
  `SimpleGraph.distSphere`, and rooted path isomorphism predicates.

## Main results

* `PaperLib.SimpleGraph.metricERepr_ne_iff`,
  `PaperLib.SimpleGraph.Connected.metricRepr_ne_iff`: separation characterizations of metric
  representations.
* `PaperLib.SimpleGraph.isKMetricGenerator_one_iff`,
  `PaperLib.SimpleGraph.kMetricDim_one_eq`,
  `PaperLib.SimpleGraph.isKMetricGenerator_two_iff`,
  `PaperLib.SimpleGraph.kMetricDim_two_eq`: bridges to `SimpleGraph.metricDim` at `k = 1` and
  `SimpleGraph.faultTolerantMetricDim` at `k = 2`.
* `PaperLib.SimpleGraph.mem_of_isTwin_of_isKMetricGenerator`,
  `PaperLib.SimpleGraph.kMetricDim_eq_top_of_isTwin_of_three_le`: twin separation and
  impossibility bounds for `3 ≤ k`.
* `PaperLib.SimpleGraph.relKMetricDim_eq_iInf_biUnion`,
  `PaperLib.SimpleGraph.IsRelKMetricGenerator.diff_singleton`,
  `PaperLib.SimpleGraph.dist_pathGraph_eq_max_sub_min`,
  `PaperLib.SimpleGraph.isRootedPath_iff_forall_distSphere_subsingleton`,
  `PaperLib.SimpleGraph.relKMetricDim_eq_zero_iff_isRootedPath`,
  `PaperLib.SimpleGraph.le_relKMetricDim_of_not_isRootedPath`: union-of-family and rooted-path
  sphere characterizations of relative $k$-metric dimension.
* `PaperLib.SimpleGraph.kMetricDim_top_two`, `PaperLib.SimpleGraph.kMetricDim_top_of_three_le`,
  `PaperLib.SimpleGraph.kMetricDim_pathGraph_two`,
  `PaperLib.SimpleGraph.isKMetricBasis_pathGraph_two_endpoints`,
  `PaperLib.SimpleGraph.kMetricDim_pathGraph_lt_top`,
  `PaperLib.SimpleGraph.kMetricDim_pathGraph_two_one`: exact evaluations on complete graphs and
  path graphs.

## References

* G. Chartrand, L. Eroh, M. A. Johnson, and O. R. Oellermann, *Resolvability in graphs and the
  metric dimension of a graph*, Discrete Appl. Math. (2000),
  doi:10.1016/s0166-218x(00)00198-0.
* A. F. Beardon and J. A. Rodríguez-Velázquez, *On the $k$-metric dimension of metric spaces*,
  Ars Math. Contemp. (2018), doi:10.26493/1855-3974.1281.c7f.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  doi:10.1201/b10959.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer, London,
  2008, doi:10.1007/978-1-84628-970-5.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Metric Representations -/

section MetricRepr

variable {V : Type*}

/-- The extended (`ℕ∞`-valued) metric representation of a vertex `v` in `G` with respect to an
indexed vertex family `s : ι → V`. -/
noncomputable def metricERepr {ι : Type*} (G : SimpleGraph V) (s : ι → V) (v : V) : ι → ℕ∞ :=
  fun i ↦ G.edist (s i) v

/-- Definitional expansion of `PaperLib.SimpleGraph.metricERepr`. -/
theorem metricERepr_def {ι : Type*} (G : SimpleGraph V) (s : ι → V) (v : V) :
    metricERepr G s v = fun i ↦ G.edist (s i) v := by rfl

/-- Evaluation of `PaperLib.SimpleGraph.metricERepr` at an index `i`. -/
@[simp, grind =] theorem metricERepr_apply {ι : Type*} (G : SimpleGraph V) (s : ι → V) (v : V)
    (i : ι) : metricERepr G s v i = G.edist (s i) v := by rfl

/-- The finite (`ℕ`-valued) metric representation of a vertex `v` in `G` with respect to an
indexed vertex family `s : ι → V`. -/
noncomputable def metricRepr {ι : Type*} (G : SimpleGraph V) (s : ι → V) (v : V) : ι → ℕ :=
  fun i ↦ G.dist (s i) v

/-- Definitional expansion of `PaperLib.SimpleGraph.metricRepr`. -/
theorem metricRepr_def {ι : Type*} (G : SimpleGraph V) (s : ι → V) (v : V) :
    metricRepr G s v = fun i ↦ G.dist (s i) v := by rfl

/-- Evaluation of `PaperLib.SimpleGraph.metricRepr` at an index `i`. -/
@[simp, grind =] theorem metricRepr_apply {ι : Type*} (G : SimpleGraph V) (s : ι → V) (v : V)
    (i : ι) : metricRepr G s v i = G.dist (s i) v := by rfl

/-- Two vertices have distinct extended metric representations iff they differ in extended distance
from some `s i`. -/
theorem metricERepr_ne_iff {ι : Type*} (G : SimpleGraph V) (s : ι → V) (u v : V) :
    metricERepr G s u ≠ metricERepr G s v ↔ ∃ i : ι, G.edist (s i) u ≠ G.edist (s i) v := by
  simp [ne_eq, funext_iff]

/-- On a connected graph, two vertices have distinct finite metric representations iff they differ
in extended distance from some `s i`. -/
theorem Connected.metricRepr_ne_iff {ι : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (s : ι → V) (u v : V) :
    metricRepr G s u ≠ metricRepr G s v ↔ ∃ i : ι, G.edist (s i) u ≠ G.edist (s i) v := by
  simp only [ne_eq, funext_iff, metricRepr_apply, not_forall]
  refine exists_congr fun i ↦ ?_
  rw [← (hG (s i) u).coe_dist_eq_edist, ← (hG (s i) v).coe_dist_eq_edist, Nat.cast_inj]

end MetricRepr

/-! ### 2. $k$-Metric Generators, $k$-Metric Dimension, and $k$-Metric Bases -/

section KMetricDimension

variable {V W : Type*}

private lemma exists_finset_card_eq_iInf_of_lt_top {P : Finset V → Prop}
    (hlt : (⨅ (S : Finset V) (_ : P S), (S.card : ℕ∞)) < ⊤) :
    ∃ S : Finset V, P S ∧ (S.card : ℕ∞) = ⨅ (T : Finset V) (_ : P T), (T.card : ℕ∞) := by
  let A : Set ℕ := {n : ℕ | ∃ S : Finset V, P S ∧ S.card = n}
  have hne : A.Nonempty := by
    obtain ⟨S, hS⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hPS, -⟩ := iInf_lt_iff.mp hS
    exact ⟨S.card, S, hPS, rfl⟩
  obtain ⟨S, hPS, hcard⟩ := Nat.sInf_mem hne
  refine ⟨S, hPS, le_antisymm ?_ (iInf₂_le S hPS)⟩
  refine le_iInf₂ fun T hPT ↦ ?_
  rw [hcard, Nat.cast_le]
  exact Nat.sInf_le ⟨T, hPT, rfl⟩

/-- A vertex subset `S : Set V` is a *$k$-metric generator for `X`* in `G` if every pair of
distinct vertices `u, v ∈ X` is distinguished in extended distance by at least `k` vertices of
`S`. -/
@[expose] def IsKMetricGeneratorFor (G : SimpleGraph V) (k : ℕ) (X S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → u ≠ v →
    ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧ ∀ s ∈ T, G.edist s u ≠ G.edist s v

theorem isKMetricGeneratorFor_def (G : SimpleGraph V) (k : ℕ) (X S : Set V) :
    IsKMetricGeneratorFor G k X S ↔
      ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → u ≠ v →
        ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧ ∀ s ∈ T, G.edist s u ≠ G.edist s v := Iff.rfl

@[grind =] theorem isKMetricGeneratorFor_iff (G : SimpleGraph V) (k : ℕ) (X S : Set V) :
    IsKMetricGeneratorFor G k X S ↔
      ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → u ≠ v →
        ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧ ∀ s ∈ T, G.edist s u ≠ G.edist s v := Iff.rfl

/-- A vertex subset `S : Set V` is a *$k$-metric generator* of `G` if it is a $k$-metric
generator for `Set.univ`. -/
@[expose] def IsKMetricGenerator (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  IsKMetricGeneratorFor G k Set.univ S

theorem isKMetricGenerator_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKMetricGenerator G k S ↔ IsKMetricGeneratorFor G k Set.univ S := Iff.rfl

@[grind =] theorem isKMetricGenerator_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKMetricGenerator G k S ↔ IsKMetricGeneratorFor G k Set.univ S := Iff.rfl

theorem isKMetricGenerator_iff_forall (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKMetricGenerator G k S ↔
      ∀ ⦃u v : V⦄, u ≠ v →
        ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧ ∀ s ∈ T, G.edist s u ≠ G.edist s v := by
  simp only [isKMetricGenerator_def, isKMetricGeneratorFor_def, Set.mem_univ, true_imp_iff]

/-- The *$k$-metric dimension* `kMetricDim G k` in `ℕ∞`, defined as the infimum of cardinalities
of finite $k$-metric generators of `G` (taking `⊤` when none exists). -/
noncomputable def kMetricDim (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ (S : Finset V) (_ : IsKMetricGenerator G k (S : Set V)), (S.card : ℕ∞)

theorem kMetricDim_def (G : SimpleGraph V) (k : ℕ) :
    kMetricDim G k =
      ⨅ (S : Finset V) (_ : IsKMetricGenerator G k (S : Set V)), (S.card : ℕ∞) := by rfl

/-- A vertex subset `S : Set V` is a *$k$-metric basis* of `G` if `S` is finite, is a $k$-metric
generator of `G`, and satisfies `(S.ncard : ℕ∞) = kMetricDim G k`. -/
@[expose] def IsKMetricBasis (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  S.Finite ∧ IsKMetricGenerator G k S ∧ (S.ncard : ℕ∞) = kMetricDim G k

theorem isKMetricBasis_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKMetricBasis G k S ↔
      S.Finite ∧ IsKMetricGenerator G k S ∧ (S.ncard : ℕ∞) = kMetricDim G k := Iff.rfl

@[grind =] theorem isKMetricBasis_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    IsKMetricBasis G k S ↔
      S.Finite ∧ IsKMetricGenerator G k S ∧ (S.ncard : ℕ∞) = kMetricDim G k := Iff.rfl

/-- On a connected graph, `IsKMetricGeneratorFor` reduces to natural-number `G.dist`. -/
theorem Connected.isKMetricGeneratorFor_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) (X S : Set V) :
    IsKMetricGeneratorFor G k X S ↔
      ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → u ≠ v →
        ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧ ∀ s ∈ T, G.dist s u ≠ G.dist s v := by
  refine forall₅_congr fun u v _ _ _ ↦ exists_congr fun T ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  rw [← (hG s u).coe_dist_eq_edist, ← (hG s v).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

/-- On a connected graph, `IsKMetricGenerator` reduces to natural-number `G.dist`. -/
theorem Connected.isKMetricGenerator_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) (S : Set V) :
    IsKMetricGenerator G k S ↔
      ∀ ⦃u v : V⦄, u ≠ v →
        ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧ ∀ s ∈ T, G.dist s u ≠ G.dist s v := by
  rw [isKMetricGenerator_def, Connected.isKMetricGeneratorFor_iff_dist hG]
  simp only [Set.mem_univ, true_imp_iff]

/-- Unconditional `Finset.filter` characterization of `IsKMetricGeneratorFor` for finite sets
`S : Finset V` using extended distance `G.edist`. -/
theorem isKMetricGeneratorFor_finset_iff_card_filter_edist
    (G : SimpleGraph V) (k : ℕ) (X : Set V) (S : Finset V) :
    IsKMetricGeneratorFor G k X (S : Set V) ↔
      ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → u ≠ v →
        k ≤ (S.filter fun s ↦ G.edist s u ≠ G.edist s v).card := by
  refine forall₅_congr fun u v _ _ _ ↦ ⟨?_, fun hcard ↦ ?_⟩
  · rintro ⟨T, hTS, hTcard, hTdiff⟩
    exact hTcard ▸ Finset.card_le_card fun s hsT ↦
      Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hTS hsT), hTdiff s hsT⟩
  · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨T, fun s hsT ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (hTsub hsT)).1, hTcard,
      fun s hsT ↦ (Finset.mem_filter.mp (hTsub hsT)).2⟩

/-- Connected `Finset.filter` characterization of `IsKMetricGeneratorFor` for `S : Finset V`
using natural-number `G.dist`. -/
theorem Connected.isKMetricGeneratorFor_finset_iff_card_filter
    {G : SimpleGraph V} (hG : G.Connected) (k : ℕ) (X : Set V) (S : Finset V) :
    IsKMetricGeneratorFor G k X (S : Set V) ↔
      ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → u ≠ v →
        k ≤ (S.filter fun s ↦ G.dist s u ≠ G.dist s v).card := by
  rw [isKMetricGeneratorFor_finset_iff_card_filter_edist]
  refine forall₅_congr fun u v _ _ _ ↦ ?_
  have hfilt : (S.filter fun s ↦ G.edist s u ≠ G.edist s v) =
      S.filter fun s ↦ G.dist s u ≠ G.dist s v := by
    ext s; simp only [Finset.mem_filter]
    rw [← (hG s u).coe_dist_eq_edist, ← (hG s v).coe_dist_eq_edist, Nat.cast_injective.ne_iff]
  rw [hfilt]

/-- Connected `Finset.filter` characterization of `IsKMetricGenerator` for `S : Finset V` using
natural-number `G.dist`. -/
theorem Connected.isKMetricGenerator_finset_iff_card_filter
    {G : SimpleGraph V} (hG : G.Connected) (k : ℕ) (S : Finset V) :
    IsKMetricGenerator G k (S : Set V) ↔
      ∀ ⦃u v : V⦄, u ≠ v →
        k ≤ (S.filter fun s ↦ G.dist s u ≠ G.dist s v).card := by
  rw [isKMetricGenerator_def, Connected.isKMetricGeneratorFor_finset_iff_card_filter hG]
  simp only [Set.mem_univ, true_imp_iff]

/-- Any set is a `0`-metric generator for any subset `X`. -/
theorem isKMetricGeneratorFor_zero (G : SimpleGraph V) (X S : Set V) :
    IsKMetricGeneratorFor G 0 X S :=
  fun _ _ _ _ _ ↦ ⟨∅, by simp, Finset.card_empty, fun _ hs ↦ by simp at hs⟩

/-- Any set `S` (and in particular `∅`) is a `k`-metric generator for any subsingleton `X`. -/
theorem isKMetricGeneratorFor_of_subsingleton {G : SimpleGraph V} {k : ℕ} {X S : Set V}
    (hX : X.Subsingleton) : IsKMetricGeneratorFor G k X S :=
  fun _ _ hu hv huv ↦ (huv (hX hu hv)).elim

/-- In particular, `∅` is a `k`-metric generator for any subsingleton `X`. -/
theorem isKMetricGeneratorFor_empty_of_subsingleton {G : SimpleGraph V} {k : ℕ} {X : Set V}
    (hX : X.Subsingleton) : IsKMetricGeneratorFor G k X ∅ :=
  isKMetricGeneratorFor_of_subsingleton hX

/-- Monotonicity of `IsKMetricGeneratorFor` in `k`, target set `X`, and generator set `S`. -/
theorem IsKMetricGeneratorFor.mono {G : SimpleGraph V} {k k' : ℕ} {X X' S S' : Set V}
    (hk : k' ≤ k) (hX : X' ⊆ X) (hS : S ⊆ S') (hgen : IsKMetricGeneratorFor G k X S) :
    IsKMetricGeneratorFor G k' X' S' := by
  intro u v hu hv huv
  obtain ⟨T, hTS, hTcard, hTdiff⟩ := hgen (hX hu) (hX hv) huv
  obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (hTcard ▸ hk)
  exact ⟨T', (Finset.coe_subset.mpr hT'T).trans (hTS.trans hS), hT'card,
    fun s hs ↦ hTdiff s (hT'T hs)⟩

/-- Monotonicity of `IsKMetricGenerator` in `k` and generator set `S`. -/
theorem IsKMetricGenerator.mono {G : SimpleGraph V} {k k' : ℕ} {S S' : Set V}
    (hk : k' ≤ k) (hS : S ⊆ S') (hgen : IsKMetricGenerator G k S) :
    IsKMetricGenerator G k' S' :=
  IsKMetricGeneratorFor.mono hk Set.Subset.rfl hS hgen

/-- The $k$-metric dimension is monotone in `k`. -/
theorem kMetricDim_mono_k (G : SimpleGraph V) {k' k : ℕ} (hk : k' ≤ k) :
    kMetricDim G k' ≤ kMetricDim G k :=
  le_iInf₂ fun S hS ↦ iInf₂_le S (hS.mono hk Set.Subset.rfl)

/-- Any finite $k$-metric generator `S` gives `kMetricDim G k ≤ S.card`. -/
theorem kMetricDim_le_card_of_isKMetricGenerator {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : IsKMetricGenerator G k (S : Set V)) : kMetricDim G k ≤ (S.card : ℕ∞) :=
  iInf₂_le S hS

/-- Any finite set `S : Set V` that is a $k$-metric generator gives
`kMetricDim G k ≤ (S.ncard : ℕ∞)`. -/
theorem kMetricDim_le_ncard_of_isKMetricGenerator {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS_fin : S.Finite) (hS : IsKMetricGenerator G k S) :
    kMetricDim G k ≤ (S.ncard : ℕ∞) := by
  have hS' : IsKMetricGenerator G k (hS_fin.toFinset : Set V) := by
    simpa [Set.Finite.coe_toFinset] using hS
  have hle := kMetricDim_le_card_of_isKMetricGenerator hS'
  rwa [← Set.ncard_coe_finset hS_fin.toFinset, Set.Finite.coe_toFinset] at hle

/-- `kMetricDim G k < ⊤` iff `G` admits a finite $k$-metric generator. -/
theorem kMetricDim_lt_top_iff (G : SimpleGraph V) (k : ℕ) :
    kMetricDim G k < ⊤ ↔ ∃ S : Finset V, IsKMetricGenerator G k (S : Set V) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · obtain ⟨S, hS, -⟩ := exists_finset_card_eq_iInf_of_lt_top hlt
    exact ⟨S, hS⟩
  · exact lt_of_le_of_lt (kMetricDim_le_card_of_isKMetricGenerator hS) (ENat.natCast_lt_top _)

/-- Whenever `kMetricDim G k < ⊤`, there exists a finite $k$-metric basis realizing
`kMetricDim G k`. -/
theorem exists_finset_isKMetricBasis_of_lt_top {G : SimpleGraph V} {k : ℕ}
    (hlt : kMetricDim G k < ⊤) :
    ∃ S : Finset V, IsKMetricBasis G k (S : Set V) ∧ (S.card : ℕ∞) = kMetricDim G k := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_iInf_of_lt_top hlt
  have hcard' : (S.card : ℕ∞) = kMetricDim G k := hcard
  exact ⟨S, ⟨S.finite_toSet, hS, by simpa [Set.ncard_coe_finset] using hcard'⟩, hcard'⟩

theorem isKMetricBasis_coe_finset_iff {G : SimpleGraph V} {k : ℕ} {S : Finset V} :
    IsKMetricBasis G k (S : Set V) ↔
      IsKMetricGenerator G k (S : Set V) ∧ (S.card : ℕ∞) = kMetricDim G k := by
  simp [isKMetricBasis_def, S.finite_toSet]

/-- On any nontrivial graph, `kMetricDim G k ≥ k`. -/
theorem le_kMetricDim_of_nontrivial [Nontrivial V] (G : SimpleGraph V) (k : ℕ) :
    (k : ℕ∞) ≤ kMetricDim G k := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine le_iInf₂ fun S hS ↦ ?_
  obtain ⟨T, hTS, hTcard, -⟩ := (isKMetricGenerator_iff_forall G k _).mp hS huv
  rw [Nat.cast_le, ← hTcard]
  exact Finset.card_le_card fun s hs ↦ Finset.mem_coe.mp (hTS hs)

/-- On any subsingleton graph, `kMetricDim G k = 0`. -/
theorem kMetricDim_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (k : ℕ) :
    kMetricDim G k = 0 := by
  refine le_antisymm ?_ bot_le
  have hgen : IsKMetricGenerator G k ((∅ : Finset V) : Set V) :=
    isKMetricGeneratorFor_of_subsingleton Set.subsingleton_of_subsingleton
  exact (kMetricDim_le_card_of_isKMetricGenerator hgen).trans_eq (by simp)

/-- Graph isomorphisms preserve `IsKMetricGeneratorFor`. -/
theorem Iso.isKMetricGeneratorFor_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} {X S : Set V} :
    IsKMetricGeneratorFor H k (f '' X) (f '' S) ↔ IsKMetricGeneratorFor G k X S := by
  classical
  refine ⟨fun h u v hu hv huv ↦ ?_, fun h u' v' hu' hv' huv' ↦ ?_⟩
  · obtain ⟨T, hTS, hTcard, hTdiff⟩ :=
      h (Set.mem_image_of_mem f hu) (Set.mem_image_of_mem f hv) (f.injective.ne huv)
    refine ⟨T.image f.symm, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨s, hsS, hys⟩ := hTS hyT
      simpa [← hys] using hsS
    · rw [Finset.card_image_of_injective _ f.symm.injective, hTcard]
    · intro s hs
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hs
      have hdiff := hTdiff y hyT
      rw [← f.apply_symm_apply y, f.edist_eq, f.edist_eq] at hdiff
      exact hdiff
  · obtain ⟨u, hu, rfl⟩ := hu'
    obtain ⟨v, hv, rfl⟩ := hv'
    obtain ⟨T, hTS, hTcard, hTdiff⟩ := h hu hv (fun heq ↦ huv' (congrArg f heq))
    refine ⟨T.image f, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact Set.mem_image_of_mem f (hTS hsT)
    · rw [Finset.card_image_of_injective _ f.injective, hTcard]
    · intro y hy
      obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp hy
      simpa [f.edist_eq] using hTdiff s hsT

/-- Graph isomorphisms preserve `IsKMetricGenerator`. -/
theorem Iso.isKMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} {S : Set V} :
    IsKMetricGenerator H k (f '' S) ↔ IsKMetricGenerator G k S := by
  have huniv : f '' (Set.univ : Set V) = Set.univ := by
    rw [Set.image_univ]; exact f.surjective.range_eq
  simpa only [isKMetricGenerator_def, huniv] using
    (Iso.isKMetricGeneratorFor_iff f (k := k) (X := Set.univ) (S := S))

/-- Graph isomorphisms preserve $k$-metric dimension. -/
theorem Iso.kMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (k : ℕ) :
    kMetricDim G k = kMetricDim H k := by
  classical
  refine le_antisymm (le_iInf₂ fun T hT ↦ ?_) (le_iInf₂ fun S hS ↦ ?_)
  · have hT' : IsKMetricGenerator G k ((T.image f.symm : Finset V) : Set V) := by
      rw [Finset.coe_image]
      exact (Iso.isKMetricGenerator_iff f.symm).mpr hT
    exact (kMetricDim_le_card_of_isKMetricGenerator hT').trans_eq
      (by rw [Finset.card_image_of_injective _ f.symm.injective])
  · have hS' : IsKMetricGenerator H k ((S.image f : Finset W) : Set W) := by
      rw [Finset.coe_image]
      exact (Iso.isKMetricGenerator_iff f).mpr hS
    exact (kMetricDim_le_card_of_isKMetricGenerator hS').trans_eq
      (by rw [Finset.card_image_of_injective _ f.injective])

/-- Graph isomorphisms preserve $k$-metric bases. -/
theorem Iso.isKMetricBasis_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} {S : Set V} :
    IsKMetricBasis H k (f '' S) ↔ IsKMetricBasis G k S := by
  simp only [isKMetricBasis_def, Set.finite_image_iff f.injective.injOn,
    Iso.isKMetricGenerator_iff f, Set.ncard_image_of_injective S f.injective, Iso.kMetricDim_eq f]

/-! #### Bridges at `k = 1`, `k = 2`, and twin vertices -/

/-- `1`-metric generators coincide with metric generators (`SimpleGraph.IsMetricGenerator`). -/
theorem isKMetricGenerator_one_iff (G : SimpleGraph V) (S : Set V) :
    IsKMetricGenerator G 1 S ↔ G.IsMetricGenerator S := by
  rw [isKMetricGenerator_iff_forall, isMetricGenerator_def]
  refine forall₃_congr fun x y _ ↦ ⟨?_, fun ⟨v, hvS, hdiff⟩ ↦ ?_⟩
  · rintro ⟨T, hTS, hTcard, hTdiff⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hTcard
    exact ⟨v, hTS (by simp), hTdiff v (Finset.mem_singleton_self v)⟩
  · exact ⟨{v}, by simpa using hvS, Finset.card_singleton v, fun s hs ↦ by
      rw [Finset.mem_singleton.mp hs]; exact hdiff⟩

/-- On a finite graph, `kMetricDim G 1` equals `(G.metricDim : ℕ∞)`. -/
theorem kMetricDim_one_eq [Finite V] (G : SimpleGraph V) :
    kMetricDim G 1 = (G.metricDim : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
    rw [← hcard]
    exact kMetricDim_le_card_of_isKMetricGenerator ((isKMetricGenerator_one_iff G S).mpr hS)
  · refine le_iInf₂ fun S hS ↦ ?_
    rw [Nat.cast_le]
    exact metricDim_le_of_isMetricGenerator ((isKMetricGenerator_one_iff G S).mp hS)

/-- `2`-metric generators coincide with fault-tolerant metric generators
(`SimpleGraph.IsFaultTolerantMetricGenerator`). -/
theorem isKMetricGenerator_two_iff (G : SimpleGraph V) (S : Set V) :
    IsKMetricGenerator G 2 S ↔ G.IsFaultTolerantMetricGenerator S := by
  classical
  rw [isKMetricGenerator_iff_forall, isFaultTolerantMetricGenerator_iff_exists_two]
  refine forall₃_congr fun x y _ ↦ ⟨?_, fun ⟨u, huS, v, hvS, huv, hu, hv⟩ ↦ ?_⟩
  · rintro ⟨T, hTS, hTcard, hTdiff⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hTcard
    exact ⟨u, hTS (by simp), v, hTS (by simp), huv,
      hTdiff u (by simp), hTdiff v (by simp)⟩
  · refine ⟨{u, v}, ?_, Finset.card_pair huv, fun s hs ↦ ?_⟩
    · rintro s hs
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs'
      · exact huS
      · rw [Finset.mem_singleton.mp hs']; exact hvS
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hu
      · rw [Finset.mem_singleton.mp hs']; exact hv

/-- On a finite graph, `kMetricDim G 2` equals `(G.faultTolerantMetricDim : ℕ∞)`. -/
theorem kMetricDim_two_eq [Finite V] (G : SimpleGraph V) :
    kMetricDim G 2 = (G.faultTolerantMetricDim : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨F, hcard, hF⟩ := G.exists_finset_card_eq_faultTolerantMetricDim
    rw [← hcard]
    exact kMetricDim_le_card_of_isKMetricGenerator ((isKMetricGenerator_two_iff G F).mpr hF)
  · refine le_iInf₂ fun F hF ↦ ?_
    rw [Nat.cast_le]
    exact faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator
      ((isKMetricGenerator_two_iff G F).mp hF)

/-- Any vertex `z ∉ {u, v}` is equidistant from twin vertices `u` and `v`. -/
theorem edist_eq_of_isTwin_of_ne {G : SimpleGraph V} {u v z : V} (ht : G.IsTwin u v)
    (hzu : z ≠ u) (hzv : z ≠ v) : G.edist z u = G.edist z v := by
  let ψ : G ≃g G := twinSwapIso (Or.inr ht)
  have h1 : ψ z = z := twinSwapIso_apply_of_ne (Or.inr ht) hzu hzv
  have h2 : ψ u = v := twinSwapIso_apply_left (Or.inr ht)
  simpa [h1, h2] using (ψ.edist_eq z u).symm

private lemma subset_pair_of_isTwin_of_isKMetricGenerator [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {S : Set V} {u v : V} (ht : G.IsTwin u v) (huv : u ≠ v)
    (hS : IsKMetricGenerator G k S) :
    ∃ T : Finset V, (T : Set V) ⊆ S ∧ T.card = k ∧ T ⊆ ({u, v} : Finset V) := by
  obtain ⟨T, hTS, hTcard, hTdiff⟩ := (isKMetricGenerator_iff_forall G k S).mp hS huv
  refine ⟨T, hTS, hTcard, fun s hsT ↦ ?_⟩
  by_contra hsnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsnot
  exact hTdiff s hsT (edist_eq_of_isTwin_of_ne ht hsnot.1 hsnot.2)

/-- Every `k`-metric generator with `2 ≤ k` contains both vertices of any twin pair. -/
theorem mem_of_isTwin_of_isKMetricGenerator {G : SimpleGraph V} {k : ℕ} {S : Set V} {u v : V}
    (ht : G.IsTwin u v) (huv : u ≠ v) (hk : 2 ≤ k) (hS : IsKMetricGenerator G k S) :
    u ∈ S ∧ v ∈ S := by
  classical
  obtain ⟨T, hTS, hTcard, hTsub⟩ := subset_pair_of_isTwin_of_isKMetricGenerator ht huv hS
  have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hTeq : T = {u, v} := Finset.eq_of_subset_of_card_le hTsub (by omega)
  exact ⟨hTS (by rw [hTeq]; simp), hTS (by rw [hTeq]; simp)⟩

/-- No set can be a `k`-metric generator with `3 ≤ k` in a graph with a pair of twins. -/
theorem not_isKMetricGenerator_of_isTwin_of_three_le {G : SimpleGraph V} {k : ℕ} {S : Set V}
    {u v : V} (ht : G.IsTwin u v) (huv : u ≠ v) (hk : 3 ≤ k) :
    ¬ IsKMetricGenerator G k S := by
  classical
  intro hS
  obtain ⟨T, -, hTcard, hTsub⟩ := subset_pair_of_isTwin_of_isKMetricGenerator ht huv hS
  have hle : T.card ≤ ({u, v} : Finset V).card := Finset.card_le_card hTsub
  have hpair : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

/-- Any graph possessing a pair of twins has `kMetricDim G k = ⊤` for all `3 ≤ k`. -/
theorem kMetricDim_eq_top_of_isTwin_of_three_le {G : SimpleGraph V} {k : ℕ} {u v : V}
    (ht : G.IsTwin u v) (huv : u ≠ v) (hk : 3 ≤ k) : kMetricDim G k = ⊤ := by
  simp [kMetricDim, not_isKMetricGenerator_of_isTwin_of_three_le ht huv hk]

end KMetricDimension

/-! ### 3. Distance Spheres, Relative $k$-Metric Dimension, and Rooted Paths -/

section RelKMetricDimension

variable {V W : Type*}

/-- On a connected graph, `G.distSphere u l` coincides with `{v : V | G.dist u v = l}`. -/
theorem Connected.distSphere_eq {G : SimpleGraph V} (hG : G.Connected) (u : V) (l : ℕ) :
    G.distSphere u l = {v : V | G.dist u v = l} := by
  ext v; rw [mem_distSphere, Set.mem_ofPred_eq, ← (hG u v).coe_dist_eq_edist, Nat.cast_inj]

/-- A vertex subset `S : Set V` is a *relative $k$-metric generator* for `G(U)` if `S` is a
$k$-metric generator for every distance sphere `G.distSphere u l` with `u ∈ U` and `1 ≤ l`. -/
@[expose] def IsRelKMetricGenerator (G : SimpleGraph V) (k : ℕ) (U S : Set V) : Prop :=
  ∀ u ∈ U, ∀ l : ℕ, 1 ≤ l → IsKMetricGeneratorFor G k (G.distSphere u l) S

theorem isRelKMetricGenerator_def (G : SimpleGraph V) (k : ℕ) (U S : Set V) :
    IsRelKMetricGenerator G k U S ↔
      ∀ u ∈ U, ∀ l : ℕ, 1 ≤ l → IsKMetricGeneratorFor G k (G.distSphere u l) S := Iff.rfl

@[grind =] theorem isRelKMetricGenerator_iff (G : SimpleGraph V) (k : ℕ) (U S : Set V) :
    IsRelKMetricGenerator G k U S ↔
      ∀ u ∈ U, ∀ l : ℕ, 1 ≤ l → IsKMetricGeneratorFor G k (G.distSphere u l) S := Iff.rfl

/-- The *relative $k$-metric dimension* `relKMetricDim G k U` in `ℕ∞`, defined as the infimum
of cardinalities of finite relative $k$-metric generators for `G(U)`. -/
noncomputable def relKMetricDim (G : SimpleGraph V) (k : ℕ) (U : Set V) : ℕ∞ :=
  ⨅ (S : Finset V) (_ : IsRelKMetricGenerator G k U (S : Set V)), (S.card : ℕ∞)

theorem relKMetricDim_def (G : SimpleGraph V) (k : ℕ) (U : Set V) :
    relKMetricDim G k U =
      ⨅ (S : Finset V) (_ : IsRelKMetricGenerator G k U (S : Set V)), (S.card : ℕ∞) := by rfl

/-- Monotonicity of `IsRelKMetricGenerator` in `k`, root set `U`, and generator set `S`. -/
theorem IsRelKMetricGenerator.mono {G : SimpleGraph V} {k k' : ℕ} {U U' S S' : Set V}
    (hk : k' ≤ k) (hU : U' ⊆ U) (hS : S ⊆ S') (hgen : IsRelKMetricGenerator G k U S) :
    IsRelKMetricGenerator G k' U' S' :=
  fun u hu l hl ↦ (hgen u (hU hu) l hl).mono hk Set.Subset.rfl hS

/-- Monotonicity of `relKMetricDim` in the root set `U`. -/
theorem relKMetricDim_mono_set (G : SimpleGraph V) (k : ℕ) {U' U : Set V} (hU : U' ⊆ U) :
    relKMetricDim G k U' ≤ relKMetricDim G k U :=
  le_iInf₂ fun S hS ↦ iInf₂_le S (hS.mono le_rfl hU Set.Subset.rfl)

/-- Monotonicity of `relKMetricDim` in `k`. -/
theorem relKMetricDim_mono_k (G : SimpleGraph V) {k' k : ℕ} (U : Set V) (hk : k' ≤ k) :
    relKMetricDim G k' U ≤ relKMetricDim G k U :=
  le_iInf₂ fun S hS ↦ iInf₂_le S (hS.mono hk Set.Subset.rfl Set.Subset.rfl)

/-- For the empty root set `∅`, the relative $k$-metric dimension is `0`. -/
@[simp] theorem relKMetricDim_empty (G : SimpleGraph V) (k : ℕ) : relKMetricDim G k ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  have hgen : IsRelKMetricGenerator G k ∅ ((∅ : Finset V) : Set V) :=
    fun _ hu ↦ (Set.notMem_empty _ hu).elim
  exact (iInf₂_le (∅ : Finset V) hgen).trans_eq (by simp)

/-- Any finite relative $k$-metric generator `S` gives `relKMetricDim G k U ≤ S.card`. -/
theorem relKMetricDim_le_card_of_isRelKMetricGenerator {G : SimpleGraph V} {k : ℕ} {U : Set V}
    {S : Finset V} (hS : IsRelKMetricGenerator G k U (S : Set V)) :
    relKMetricDim G k U ≤ (S.card : ℕ∞) := iInf₂_le S hS

/-- `relKMetricDim G k U < ⊤` iff `G(U)` admits a finite relative $k$-metric generator. -/
theorem relKMetricDim_lt_top_iff (G : SimpleGraph V) (k : ℕ) (U : Set V) :
    relKMetricDim G k U < ⊤ ↔ ∃ S : Finset V, IsRelKMetricGenerator G k U (S : Set V) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · obtain ⟨S, hS, -⟩ := exists_finset_card_eq_iInf_of_lt_top hlt; exact ⟨S, hS⟩
  · exact lt_of_le_of_lt (relKMetricDim_le_card_of_isRelKMetricGenerator hS) (ENat.natCast_lt_top _)

/-- Whenever `relKMetricDim G k U < ⊤`, there exists a finite relative $k$-metric generator
realizing `relKMetricDim G k U`. -/
theorem exists_finset_card_eq_relKMetricDim_of_lt_top {G : SimpleGraph V} {k : ℕ} {U : Set V}
    (hlt : relKMetricDim G k U < ⊤) :
    ∃ S : Finset V, IsRelKMetricGenerator G k U (S : Set V) ∧
      (S.card : ℕ∞) = relKMetricDim G k U :=
  exists_finset_card_eq_iInf_of_lt_top hlt

/-- The relative $k$-metric dimension is at most the global $k$-metric dimension. -/
theorem relKMetricDim_le_kMetricDim (G : SimpleGraph V) (k : ℕ) (U : Set V) :
    relKMetricDim G k U ≤ kMetricDim G k :=
  le_iInf₂ fun S hS ↦ iInf₂_le S fun _ _ _ _ ↦
    IsKMetricGeneratorFor.mono le_rfl (Set.subset_univ _) Set.Subset.rfl hS

/-- Graph isomorphisms preserve `IsRelKMetricGenerator`. -/
theorem Iso.isRelKMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} {U S : Set V} :
    IsRelKMetricGenerator H k (f '' U) (f '' S) ↔ IsRelKMetricGenerator G k U S := by
  refine ⟨fun h u hu l hl ↦ ?_, fun h w hw l hl ↦ ?_⟩
  · rw [← Iso.isKMetricGeneratorFor_iff f (X := G.distSphere u l) (S := S), f.image_distSphere]
    exact h (f u) (Set.mem_image_of_mem f hu) l hl
  · obtain ⟨u, hu, rfl⟩ := hw
    rw [← f.image_distSphere u l, Iso.isKMetricGeneratorFor_iff f]; exact h u hu l hl

/-- Graph isomorphisms preserve `relKMetricDim`. -/
theorem Iso.relKMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (U : Set V) : relKMetricDim G k U = relKMetricDim H k (f '' U) := by
  classical
  refine le_antisymm (le_iInf₂ fun T hT ↦ ?_) (le_iInf₂ fun S hS ↦ ?_)
  · have hT' : IsRelKMetricGenerator G k U ((T.image f.symm : Finset V) : Set V) := by
      rw [Finset.coe_image]
      have hU : f.symm '' (f '' U) = U := by ext x; simp
      rw [← hU]; exact (Iso.isRelKMetricGenerator_iff f.symm).mpr hT
    exact (relKMetricDim_le_card_of_isRelKMetricGenerator hT').trans_eq
      (by rw [Finset.card_image_of_injective _ f.symm.injective])
  · have hS' : IsRelKMetricGenerator H k (f '' U) ((S.image f : Finset W) : Set W) := by
      rw [Finset.coe_image]; exact (Iso.isRelKMetricGenerator_iff f).mpr hS
    exact (relKMetricDim_le_card_of_isRelKMetricGenerator hS').trans_eq
      (by rw [Finset.card_image_of_injective _ f.injective])

/-- Characterization of `relKMetricDim` as the infimum of union cardinalities over families
resolving each distance sphere `G.distSphere u l` (`u ∈ U`, `1 ≤ l`). -/
theorem relKMetricDim_eq_iInf_biUnion (G : SimpleGraph V) (k : ℕ) (U : Set V) :
    relKMetricDim G k U =
      ⨅ (fam : V → ℕ → Finset V)
        (_ : ∀ u ∈ U, ∀ l : ℕ, 1 ≤ l →
          IsKMetricGeneratorFor G k (G.distSphere u l) (fam u l : Set V)),
        (⋃ u ∈ U, ⋃ l ∈ {l : ℕ | 1 ≤ l}, (fam u l : Set V)).encard := by
  apply le_antisymm
  · refine le_iInf₂ fun fam hfam ↦ ?_
    let B : Set V := ⋃ u ∈ U, ⋃ l ∈ {l : ℕ | 1 ≤ l}, (fam u l : Set V)
    change relKMetricDim G k U ≤ B.encard
    by_cases htop : B.encard = ⊤
    · exact htop ▸ le_top
    · have hfin : B.Finite := Set.encard_ne_top_iff.mp htop
      have hB : IsRelKMetricGenerator G k U (hfin.toFinset : Set V) := fun u hu l hl ↦ by
        refine (hfam u hu l hl).mono le_rfl Set.Subset.rfl ?_
        rw [Set.Finite.coe_toFinset]; exact fun x hx ↦ Set.mem_biUnion hu (Set.mem_biUnion hl hx)
      refine (relKMetricDim_le_card_of_isRelKMetricGenerator hB).trans_eq ?_
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
  · refine le_iInf₂ fun S hS ↦ ?_
    let fam : V → ℕ → Finset V := fun _ _ ↦ S
    have hfam : ∀ u ∈ U, ∀ l : ℕ, 1 ≤ l →
        IsKMetricGeneratorFor G k (G.distSphere u l) (fam u l : Set V) :=
      fun u hu l hl ↦ hS u hu l hl
    refine iInf₂_le_of_le fam hfam ?_
    have hsub : (⋃ u ∈ U, ⋃ l ∈ {l : ℕ | 1 ≤ l}, (fam u l : Set V)) ⊆ (S : Set V) :=
      Set.iUnion₂_subset fun _ _ ↦ Set.iUnion₂_subset fun _ _ ↦ Set.Subset.rfl
    exact (Set.encard_le_encard hsub).trans_eq (Set.encard_coe_eq_coe_finsetCard S)

/-- Removing the basepoint `a` preserves relative $k$-metric generators for `{a}`. -/
theorem IsRelKMetricGenerator.diff_singleton {G : SimpleGraph V} {k : ℕ} {a : V} {S : Set V}
    (hS : IsRelKMetricGenerator G k {a} S) : IsRelKMetricGenerator G k {a} (S \ {a}) := by
  intro u hu l hl x y hx hy hxy
  obtain rfl : u = a := Set.mem_singleton_iff.mp hu
  obtain ⟨T, hTS, hTcard, hTdiff⟩ := hS u rfl l hl hx hy hxy
  refine ⟨T, fun s hs ↦ ⟨hTS hs, fun hsu ↦ ?_⟩, hTcard, hTdiff⟩
  rw [Set.mem_singleton_iff] at hsu
  exact hTdiff s hs (by
    rw [hsu]
    exact (mem_distSphere.mp hx).trans (mem_distSphere.mp hy).symm)

/-! #### Rooted Paths and Path Distances -/

/-- A rooted graph `(G, u)` is a *rooted path* if there exists `n ≥ 1` and a graph isomorphism
`f : G ≃g pathGraph n` sending `u` to `0`. -/
@[expose] def IsRootedPath (G : SimpleGraph V) (u : V) : Prop :=
  ∃ (n : ℕ) (_ : 1 ≤ n) (f : G ≃g pathGraph n), f u = ⟨0, by omega⟩

theorem isRootedPath_def (G : SimpleGraph V) (u : V) :
    IsRootedPath G u ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (f : G ≃g pathGraph n), f u = ⟨0, by omega⟩ := Iff.rfl

@[grind =] theorem isRootedPath_iff (G : SimpleGraph V) (u : V) :
    IsRootedPath G u ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (f : G ≃g pathGraph n), f u = ⟨0, by omega⟩ := Iff.rfl

/-- Graph isomorphisms preserve `IsRootedPath`. -/
theorem Iso.isRootedPath_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    IsRootedPath H (e u) ↔ IsRootedPath G u := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, f, hf⟩; exact ⟨n, hn, e.trans f, by simpa using hf⟩
  · rintro ⟨n, hn, f, hf⟩; exact ⟨n, hn, e.symm.trans f, by simpa using hf⟩

/-- `pathGraph n` rooted at `0` is a rooted path whenever `1 ≤ n`. -/
theorem isRootedPath_pathGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    IsRootedPath (pathGraph n) ⟨0, by omega⟩ := ⟨n, hn, _root_.SimpleGraph.Iso.refl, rfl⟩

/-- `pathGraph n` rooted at `n - 1` is a rooted path whenever `1 ≤ n`. -/
theorem isRootedPath_pathGraph_last {n : ℕ} (hn : 1 ≤ n) :
    IsRootedPath (pathGraph n) ⟨n - 1, by omega⟩ := by
  refine ⟨n, hn, TauCeti.pathGraphRevIso n, Fin.ext ?_⟩
  simp only [TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega

/-- For `1 ≤ n`, `pathGraph n` is connected. -/
theorem connected_pathGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected :=
  connected_pathGraph.mpr (by omega)

private lemma le_walk_length_pathGraph {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v) :
    max u.val v.val - min u.val v.val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih => have hstep := pathGraph_adj.mp hadj; rw [Walk.length_cons]; omega

private lemma exists_walk_pathGraph_of_add {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val → ∃ w : (pathGraph n).Walk u v, w.length = d
  | 0, u, v, h => by obtain rfl : u = v := Fin.ext (by omega); exact ⟨.nil, rfl⟩
  | d + 1, u, v, h => by
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    obtain ⟨w', hw'⟩ := exists_walk_pathGraph_of_add d u' v (by dsimp [u']; omega)
    exact ⟨.cons (pathGraph_adj.mpr (.inl rfl)) w', by simp [hw']⟩

private lemma edist_pathGraph_eq {n : ℕ} (i j : Fin n) :
    (pathGraph n).edist i j = ((max i.val j.val - min i.val j.val : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rcases le_total i.val j.val with hij | hji
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_add (j.val - i.val) i j (by omega)
      refine (edist_le w).trans_eq ?_; rw [hw, max_eq_right hij, min_eq_left hij]
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_add (i.val - j.val) j i (by omega)
      rw [edist_comm]; refine (edist_le w).trans_eq ?_
      rw [hw, max_eq_left hji, min_eq_right hji]
  · rw [edist_eq_sInf]; refine le_sInf ?_
    rintro _ ⟨w, rfl⟩; exact Nat.cast_le.mpr (le_walk_length_pathGraph w)

/-- Exact natural-number distance on `pathGraph n`:
`(pathGraph n).dist i j = max i.val j.val - min i.val j.val`. -/
theorem dist_pathGraph_eq_max_sub_min {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = max (i : ℕ) (j : ℕ) - min (i : ℕ) (j : ℕ) := by
  rw [SimpleGraph.dist, edist_pathGraph_eq, ENat.toNat_natCast]

private lemma exists_walk_getVert_length_eq {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      ∃ q : G.Walk u (p.getVert k), q.length = k
  | _, _, .nil, 0, _ => ⟨.nil, rfl⟩
  | _, _, .cons _ _, 0, _ => ⟨.nil, rfl⟩
  | _, _, .cons hadj w, k + 1, hk => by
    obtain ⟨q, hq⟩ := exists_walk_getVert_length_eq w k (by simp at hk; omega)
    exact ⟨.cons hadj q, by simp [hq]⟩

private lemma iso_pathGraph_of_forall_distSphere_subsingleton [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {u : V} (hsph : ∀ l : ℕ, 1 ≤ l → (G.distSphere u l).Subsingleton) :
    IsRootedPath G u := by
  let _ : Fintype V := Fintype.ofFinite V
  have hinj : Function.Injective (fun x : V ↦ G.dist u x) := by
    intro x y hxy
    rcases Nat.eq_zero_or_pos (G.dist u x) with h0 | hpos
    · have hx : x = u := (hG.dist_eq_zero_iff).mp h0 |>.symm
      have hy : y = u := (hG.dist_eq_zero_iff).mp (hxy.symm.trans h0) |>.symm
      exact hx.trans hy.symm
    · have hx : x ∈ G.distSphere u (G.dist u x) := by
        rw [Connected.distSphere_eq hG]; exact rfl
      have hy : y ∈ G.distSphere u (G.dist u x) := by
        rw [Connected.distSphere_eq hG]; exact hxy.symm
      exact hsph (G.dist u x) hpos hx hy
  have hlt : ∀ x : V, G.dist u x < Fintype.card V := by
    intro x
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u x
    have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
    have hlen : p.support.length ≤ Fintype.card V := hpath.support_nodup.length_le_card
    rw [Walk.length_support, hp] at hlen
    omega
  let n : ℕ := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨u⟩
  let toFin : V → Fin n := fun x ↦ ⟨G.dist u x, hlt x⟩
  have hbij : Function.Bijective toFin :=
    (Fintype.bijective_iff_injective_and_card toFin).mpr
      ⟨fun x y hxy ↦ hinj (congrArg Fin.val hxy), by simp [n]⟩
  let φ : V ≃ Fin n := Equiv.ofBijective toFin hbij
  have hφ : ∀ x : V, (φ x : ℕ) = G.dist u x := fun _ ↦ rfl
  have hstep : ∀ x y : V, G.dist u x + 1 = G.dist u y → G.Adj x y := by
    intro x y hxy
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u y
    let k : ℕ := G.dist u x
    have hkle : k < p.length := by rw [hp]; omega
    have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hkle
    have hlast : p.getVert (k + 1) = y := by
      have hlen : k + 1 = p.length := by rw [hp]; exact hxy
      rw [hlen, Walk.getVert_length]
    rw [hlast] at hadj
    obtain ⟨q, hq⟩ := exists_walk_getVert_length_eq p k (le_of_lt hkle)
    have hdle : G.dist u (p.getVert k) ≤ k := (dist_le q).trans_eq hq
    have hdtri : G.dist u y ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) y := hG.dist_triangle
    have hdy1 : G.dist (p.getVert k) y = 1 := dist_eq_one_iff_adj.mpr hadj
    have hdeq : G.dist u (p.getVert k) = G.dist u x := by omega
    rwa [hinj hdeq] at hadj
  refine ⟨n, hn, ⟨φ, ?_⟩, Fin.ext ?_⟩
  · intro x y
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · change (pathGraph n).Adj (φ x) (φ y) at hadj
      rw [pathGraph_adj, hφ, hφ] at hadj
      rcases hadj with h | h
      · exact hstep x y h
      · exact (hstep y x h).symm
    · change (pathGraph n).Adj (φ x) (φ y)
      rw [pathGraph_adj, hφ, hφ]
      have hne : G.dist u x ≠ G.dist u y := fun h ↦ hadj.ne (hinj h)
      rcases hadj.diff_dist_adj (u := u) with h | h | h
      · exact (hne h.symm).elim
      · left; omega
      · right; omega
  · change (φ u : ℕ) = 0
    simp [hφ]

/-- On a finite connected graph `G`, `(G, u)` is a rooted path iff every distance sphere
`G.distSphere u l` (`1 ≤ l`) is a subsingleton. -/
theorem isRootedPath_iff_forall_distSphere_subsingleton [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    IsRootedPath G u ↔ ∀ l : ℕ, 1 ≤ l → (G.distSphere u l).Subsingleton := by
  refine ⟨?_, fun hsph ↦ iso_pathGraph_of_forall_distSphere_subsingleton hG hsph⟩
  rintro ⟨n, hn, f, hfu⟩ l hl x hx y hy
  rw [Connected.distSphere_eq hG] at hx hy
  have hdx : (pathGraph n).dist ⟨0, by omega⟩ (f x) = l := by
    rw [← hfu, f.dist_eq]; exact hx
  have hdy : (pathGraph n).dist ⟨0, by omega⟩ (f y) = l := by
    rw [← hfu, f.dist_eq]; exact hy
  rw [dist_pathGraph_eq_max_sub_min] at hdx hdy
  have hxval : (f x : ℕ) = l := by dsimp at hdx; omega
  have hyval : (f y : ℕ) = l := by dsimp at hdy; omega
  exact f.injective (Fin.ext (hxval.trans hyval.symm))

/-- On a finite connected graph `G` with `1 ≤ k`, `relKMetricDim G k {u} = 0` iff `(G, u)` is a
rooted path. -/
theorem relKMetricDim_eq_zero_iff_isRootedPath [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {k : ℕ} (hk : 1 ≤ k) (u : V) :
    relKMetricDim G k {u} = 0 ↔ IsRootedPath G u := by
  rw [isRootedPath_iff_forall_distSphere_subsingleton hG u]
  refine ⟨fun h0 l hl x hx y hy ↦ ?_, fun hsph ↦ ?_⟩
  · have hlt : relKMetricDim G k {u} < ⊤ := h0 ▸ ENat.natCast_lt_top 0
    obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_relKMetricDim_of_lt_top hlt
    rw [h0, Nat.cast_eq_zero] at hcard
    have hSempty : (S : Set V) = ∅ := by simp [Finset.card_eq_zero.mp hcard]
    by_contra hxy
    obtain ⟨T, hTS, hTcard, -⟩ := hS u rfl l hl hx hy hxy
    have hTsub : T ⊆ ∅ := fun s hs ↦ by simpa [hSempty] using hTS hs
    have hT0 : T.card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hTsub)
    omega
  · refine le_antisymm ?_ bot_le
    have hgen : IsRelKMetricGenerator G k {u} ((∅ : Finset V) : Set V) := by
      intro w hw l hl
      rw [Set.mem_singleton_iff.mp hw]
      exact isKMetricGeneratorFor_of_subsingleton (hsph l hl)
    exact (relKMetricDim_le_card_of_isRelKMetricGenerator hgen).trans_eq (by simp)

/-- On a finite connected graph `G`, if `(G, u)` is not a rooted path, then
`relKMetricDim G k {u} ≥ k`. -/
theorem le_relKMetricDim_of_not_isRootedPath [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (k : ℕ) {u : V} (hu : ¬ IsRootedPath G u) : (k : ℕ∞) ≤ relKMetricDim G k {u} := by
  rw [isRootedPath_iff_forall_distSphere_subsingleton hG u] at hu
  push Not at hu
  obtain ⟨l, hl, hnot⟩ := hu
  obtain ⟨x, hx, y, hy, hxy⟩ := hnot
  refine le_iInf₂ fun S hS ↦ ?_
  obtain ⟨T, hTS, hTcard, -⟩ := hS u rfl l hl hx hy hxy
  rw [Nat.cast_le, ← hTcard]
  exact Finset.card_le_card fun s hs ↦ Finset.mem_coe.mp (hTS hs)

/-! #### Complete Graphs and Path Graphs -/

/-- For any nontrivial finite type `V`, `kMetricDim (⊤ : SimpleGraph V) 2 = Fintype.card V`. -/
theorem kMetricDim_top_two [Fintype V] [Nontrivial V] :
    kMetricDim (⊤ : SimpleGraph V) 2 = Fintype.card V := by
  classical
  apply le_antisymm
  · have huniv : IsKMetricGenerator (⊤ : SimpleGraph V) 2 ((Finset.univ : Finset V) : Set V) := by
      rw [isKMetricGenerator_iff_forall]
      intro u v huv
      refine ⟨{u, v}, by simp, Finset.card_pair huv, fun s hs ↦ ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · simp [edist_top_of_ne huv]
      · rw [Finset.mem_singleton.mp hs']
        simp [edist_top_of_ne huv.symm]
    exact (kMetricDim_le_card_of_isKMetricGenerator huniv).trans_eq (by simp)
  · refine le_iInf₂ fun S hS ↦ ?_
    rw [Nat.cast_le, ← Finset.card_univ]
    refine Finset.card_le_card fun u _ ↦ ?_
    obtain ⟨v, huv⟩ := exists_ne u
    have htwin : (⊤ : SimpleGraph V).IsTwin u v :=
      (isTwin_iff_forall_adj_of_ne (⊤ : SimpleGraph V) u v).mpr
        ⟨huv.symm, fun w hwu hwv ↦ by simp [top_adj, hwu.symm, hwv.symm]⟩
    exact Finset.mem_coe.mp
      (mem_of_isTwin_of_isKMetricGenerator htwin huv.symm le_rfl hS).1

/-- For any nontrivial type `V` and `3 ≤ k`, `kMetricDim (⊤ : SimpleGraph V) k = ⊤`. -/
theorem kMetricDim_top_of_three_le [Nontrivial V] {k : ℕ} (hk : 3 ≤ k) :
    kMetricDim (⊤ : SimpleGraph V) k = ⊤ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have htwin : (⊤ : SimpleGraph V).IsTwin u v :=
    (isTwin_iff_forall_adj_of_ne (⊤ : SimpleGraph V) u v).mpr
      ⟨huv, fun w hwu hwv ↦ by simp [top_adj, hwu.symm, hwv.symm]⟩
  exact kMetricDim_eq_top_of_isTwin_of_three_le htwin huv hk

private lemma isKMetricGenerator_pathGraph_two_endpoints {n : ℕ} (hn : 2 ≤ n) :
    IsKMetricGenerator (pathGraph n) 2
      (({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph_of_one_le (by omega)
  rw [Connected.isKMetricGenerator_iff_dist hconn]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  intro u v huv
  refine ⟨{a, b}, Set.Subset.rfl, Finset.card_pair hab, fun s hs ↦ ?_⟩
  rcases Finset.mem_insert.mp hs with rfl | hs'
  · simp only [dist_pathGraph_eq_max_sub_min, a]; intro _; exact huv (Fin.ext (by omega))
  · rw [Finset.mem_singleton.mp hs']; simp only [dist_pathGraph_eq_max_sub_min, b]
    intro _; exact huv (Fin.ext (by omega))

/-- For `2 ≤ n`, `kMetricDim (pathGraph n) 2 = 2`. -/
theorem kMetricDim_pathGraph_two {n : ℕ} (hn : 2 ≤ n) :
    kMetricDim (pathGraph n) 2 = 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine le_antisymm ?_ (by simpa using le_kMetricDim_of_nontrivial (pathGraph n) 2)
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hle :=
    kMetricDim_le_card_of_isKMetricGenerator (isKMetricGenerator_pathGraph_two_endpoints hn)
  rwa [Finset.card_pair hab] at hle

/-- For `2 ≤ n`, the endpoints `{0, n - 1}` form a $2$-metric basis of `pathGraph n`. -/
theorem isKMetricBasis_pathGraph_two_endpoints {n : ℕ} (hn : 2 ≤ n) :
    IsKMetricBasis (pathGraph n) 2 ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) := by
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hcoe : (({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) : Set (Fin n)) =
      {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by simp
  rw [← hcoe, isKMetricBasis_coe_finset_iff]
  exact ⟨isKMetricGenerator_pathGraph_two_endpoints hn,
    by rw [Finset.card_pair hab, kMetricDim_pathGraph_two hn]; rfl⟩

/-- For `2 ≤ d` and `m ≤ d - 1`, `kMetricDim (pathGraph d) m < ⊤`. -/
theorem kMetricDim_pathGraph_lt_top {d m : ℕ} (hd : 2 ≤ d) (hm : m ≤ d - 1) :
    kMetricDim (pathGraph d) m < ⊤ := by
  classical
  have hconn : (pathGraph d).Connected := connected_pathGraph_of_one_le (by omega)
  rw [kMetricDim_lt_top_iff]
  refine ⟨Finset.univ, ?_⟩
  rw [Connected.isKMetricGenerator_finset_iff_card_filter hconn]
  intro u v huv
  let eqSet : Finset (Fin d) :=
    Finset.univ.filter fun s ↦ (pathGraph d).dist s u = (pathGraph d).dist s v
  let neSet : Finset (Fin d) :=
    Finset.univ.filter fun s ↦ (pathGraph d).dist s u ≠ (pathGraph d).dist s v
  have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have heq_le : eqSet.card ≤ 1 := Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ by
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    rw [dist_pathGraph_eq_max_sub_min, dist_pathGraph_eq_max_sub_min] at h1 h2
    exact Fin.ext (by omega)
  have hsum : neSet.card + eqSet.card = d := by
    simpa [neSet, eqSet, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (fun s ↦ (pathGraph d).dist s u ≠ (pathGraph d).dist s v)
  change m ≤ neSet.card; omega

/-- The path graph `pathGraph 2` has $1$-metric dimension `1`. -/
theorem kMetricDim_pathGraph_two_one : kMetricDim (pathGraph 2) 1 = 1 := by
  refine le_antisymm ?_ (by simpa using le_kMetricDim_of_nontrivial (pathGraph 2) 1)
  have hgen :
      IsKMetricGenerator (pathGraph 2) 1 (({(0 : Fin 2)} : Finset (Fin 2)) : Set (Fin 2)) := by
    rw [Connected.isKMetricGenerator_iff_dist (connected_pathGraph_of_one_le (by omega))]
    intro u v huv
    refine ⟨{0}, Set.Subset.rfl, Finset.card_singleton 0, fun s hs ↦ ?_⟩
    rw [Finset.mem_singleton.mp hs, dist_pathGraph_eq_max_sub_min,
      dist_pathGraph_eq_max_sub_min]
    have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    dsimp; omega
  exact (kMetricDim_le_card_of_isKMetricGenerator hgen).trans_eq (by simp)

end RelKMetricDimension

end PaperLib.SimpleGraph
