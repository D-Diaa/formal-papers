module

public import PaperLib.Combinatorics.SimpleGraph.HypercubePartition.Basic
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import Mathlib.Data.Nat.Log

import PaperLib.Combinatorics.SimpleGraph.HypercubePartition.BipartiteFactor
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Doubling Constructions and Exact Thresholds for Regular Partitions of Hypercubes

This module develops subcube factors of vertex subsets in binary hypercubes $Q_m$, the general
doubling construction $Q_m \to Q_{2m + l}$ preserving and extending regular partitions, and exact
existence thresholds for $(t, 2^s - t)$-regular partitions of $Q_{2^s - c}$ when $t \in \{1, 3,
5, 7\}$.

1. **Subcube factors**: `PaperLib.SimpleGraph.IsSubcubeFactor` and
   `PaperLib.SimpleGraph.HasSubcubeFactor`, $0$-cube existence
   (`PaperLib.SimpleGraph.hasSubcubeFactor_zero`), monotonicity in cube dimension
   (`PaperLib.SimpleGraph.HasSubcubeFactor.mono_le`), direction-map characterization
   (`PaperLib.SimpleGraph.hasSubcubeFactor_iff_exists_dirMap`), and $1$-factors from induced
   bipartite regularity (`PaperLib.SimpleGraph.IsOneFactor.hasSubcubeFactor_one`,
   `PaperLib.SimpleGraph.hasSubcubeFactor_one_of_isRegularPartition`).
2. **General doubling construction ($Q_m \to Q_{2m + l}$)**: paired coordinates
   `PaperLib.SimpleGraph.evenCoord` / `PaperLib.SimpleGraph.oddCoord` /
   `PaperLib.SimpleGraph.tailCoord`, projection `PaperLib.SimpleGraph.doublingProj`, parity filter
   `PaperLib.SimpleGraph.doublingParity`, explicit doubling with subcube-factor preservation
   (`PaperLib.SimpleGraph.doubling_of_dirMap`,
   `PaperLib.SimpleGraph.exists_isRegularPartition_hasSubcubeFactor_doubling`,
   `PaperLib.SimpleGraph.HasRegularPartition.doubling_of_hasSubcubeFactor`), $0$-dimensional and
   $1$-factor specializations (`PaperLib.SimpleGraph.HasRegularPartition.doubling_zero`,
   `PaperLib.SimpleGraph.HasRegularPartition.doubling_one_factor`), and general power-of-two bounds
   (`PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_one_factor`,
   `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_of_le_two`).
3. **Exact thresholds for $t \in \{1, 3, 5, 7\}$**: sharp thresholds via doubling, slice König
   $Q_2$-factorization on $Q_{14}$
   (`PaperLib.SimpleGraph.exists_isRegularPartition_doubling_lift_hasSubcubeFactor_two`),
   and a cyclic Fano $Q_3$-factor on $Q_7$
   (`PaperLib.SimpleGraph.exists_isRegularPartition_seven_seven_one_hasSubcubeFactor_three`).
4. **Concrete witnesses**: positive witnesses on $Q_3$, $Q_6$, $Q_{28}$, and $Q_{59}$, together with
   a sharpness witness showing that an unclosed cyclic direction map on $Q_3$ fails to produce a
   $(3, 5)$-regular partition of $Q_6$ under the doubling formula.

## Main definitions

* `PaperLib.SimpleGraph.IsSubcubeFactor`, `PaperLib.SimpleGraph.HasSubcubeFactor`: $k$-subcube
  factors of a vertex subset in $Q_m$ and their existence predicate.
* `PaperLib.SimpleGraph.evenCoord`, `PaperLib.SimpleGraph.oddCoord`,
  `PaperLib.SimpleGraph.tailCoord`, `PaperLib.SimpleGraph.doublingProj`,
  `PaperLib.SimpleGraph.doublingParity`, `PaperLib.SimpleGraph.doublingLeft`,
  `PaperLib.SimpleGraph.doublingRight`: coordinate embeddings, XOR projection, parity filter, and
  doubled partition parts for $Q_m \to Q_{2m + l}$.

## Main results

* `PaperLib.SimpleGraph.isSubcubeFactor_def`, `PaperLib.SimpleGraph.isSubcubeFactor_iff`,
  `PaperLib.SimpleGraph.hasSubcubeFactor_def`, `PaperLib.SimpleGraph.hasSubcubeFactor_iff`,
  `PaperLib.SimpleGraph.hasSubcubeFactor_zero`, `PaperLib.SimpleGraph.HasSubcubeFactor.mono_le`,
  `PaperLib.SimpleGraph.hasSubcubeFactor_iff_exists_dirMap`,
  `PaperLib.SimpleGraph.IsOneFactor.hasSubcubeFactor_one`,
  `PaperLib.SimpleGraph.hasSubcubeFactor_one_of_isRegularPartition`.
* `PaperLib.SimpleGraph.evenCoord_val`, `PaperLib.SimpleGraph.oddCoord_val`,
  `PaperLib.SimpleGraph.tailCoord_val`, `PaperLib.SimpleGraph.evenCoord_injective`,
  `PaperLib.SimpleGraph.oddCoord_injective`, `PaperLib.SimpleGraph.tailCoord_injective`,
  `PaperLib.SimpleGraph.evenCoord_ne_oddCoord`, `PaperLib.SimpleGraph.evenCoord_ne_tailCoord`,
  `PaperLib.SimpleGraph.oddCoord_ne_tailCoord`, `PaperLib.SimpleGraph.doublingProj_def`,
  `PaperLib.SimpleGraph.doublingProj_apply`, `PaperLib.SimpleGraph.doubling_of_dirMap`,
  `PaperLib.SimpleGraph.HasRegularPartition.doubling_of_hasSubcubeFactor`,
  `PaperLib.SimpleGraph.exists_isRegularPartition_hasSubcubeFactor_doubling`,
  `PaperLib.SimpleGraph.HasRegularPartition.doubling_zero`,
  `PaperLib.SimpleGraph.HasRegularPartition.doubling_one_factor`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_one_factor`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_of_le_two`.
* `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_one_odd_one`,
  `PaperLib.SimpleGraph.hasRegularPartition_six_five_three`,
  `PaperLib.SimpleGraph.hasRegularPartition_six_three_five`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_three`,
  `PaperLib.SimpleGraph.exists_isRegularPartition_doubling_lift_hasSubcubeFactor_two`,
  `PaperLib.SimpleGraph.hasRegularPartition_twentyeight_five_twentyseven`,
  `PaperLib.SimpleGraph.hasRegularPartition_fiftynine_five_fiftynine`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_five`,
  `PaperLib.SimpleGraph.exists_isRegularPartition_seven_seven_one_hasSubcubeFactor_three`,
  `PaperLib.SimpleGraph.hasRegularPartition_twentyeight_seven_twentyfive`,
  `PaperLib.SimpleGraph.hasRegularPartition_fiftynine_seven_fiftyseven`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_seven_of_le_five`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_seven_six`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_seven_self`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_seven`.
* `PaperLib.SimpleGraph.hasSubcubeFactor_three_three_one`,
  `PaperLib.SimpleGraph.not_isRegularPartition_doubling_cyclic_three_one`.

## References

* D. G. Fon-Der-Flaass, *Perfect 2-colorings of a hypercube*, Siberian Mathematical Journal 48
  (2007), no. 4, 740–745, doi:10.1007/s11202-007-0075-4.
* D. M. Cardoso, C. Delorme, and P. Rama, *Laplacian eigenvectors and eigenvalues and almost
  equitable partitions*, European Journal of Combinatorics 28 (2007), no. 3, 665–673,
  doi:10.1016/j.ejc.2005.03.006.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2011,
  doi:10.1007/978-1-4614-1939-6.
* S. Jukna, *Extremal Combinatorics*, Texts in Theoretical Computer Science, Springer, Berlin,
  2011, doi:10.1007/978-3-642-17364-6.
-/

public section

namespace PaperLib.SimpleGraph

open Finset Function _root_.SimpleGraph

/-! ### 1. Subcube Factors -/

section SubcubeFactor

/-- A collection `C : Set (Subcube (Fin m))` is a **`k`-subcube factor** of `V₂` if the vertex sets
of subcubes in `C` are pairwise disjoint, their union equals `V₂`, and every subcube in `C` has
dimension `k`. -/
@[expose] def IsSubcubeFactor {m : ℕ} (k : ℕ) (V₂ : Set (Fin m → Bool))
    (C : Set (Subcube (Fin m))) : Prop :=
  C.PairwiseDisjoint Subcube.verts ∧ (⋃ c ∈ C, c.verts) = V₂ ∧ ∀ c ∈ C, c.dim = k

/-- Definitional expansion of `PaperLib.SimpleGraph.IsSubcubeFactor`. -/
theorem isSubcubeFactor_def {m : ℕ} (k : ℕ) (V₂ : Set (Fin m → Bool))
    (C : Set (Subcube (Fin m))) :
    IsSubcubeFactor k V₂ C =
      (C.PairwiseDisjoint Subcube.verts ∧ (⋃ c ∈ C, c.verts) = V₂ ∧ ∀ c ∈ C, c.dim = k) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsSubcubeFactor`. -/
theorem isSubcubeFactor_iff {m k : ℕ} {V₂ : Set (Fin m → Bool)}
    {C : Set (Subcube (Fin m))} :
    IsSubcubeFactor k V₂ C ↔
      C.PairwiseDisjoint Subcube.verts ∧ (⋃ c ∈ C, c.verts) = V₂ ∧ ∀ c ∈ C, c.dim = k :=
  Iff.rfl

/-- A vertex subset `V₂ ⊆ Q_m` **has a `k`-subcube factor** if there exists a collection `C` of
pairwise vertex-disjoint `k`-dimensional subcubes covering `V₂`. -/
@[expose] def HasSubcubeFactor {m : ℕ} (k : ℕ) (V₂ : Set (Fin m → Bool)) : Prop :=
  ∃ C, IsSubcubeFactor k V₂ C

/-- Definitional expansion of `PaperLib.SimpleGraph.HasSubcubeFactor`. -/
theorem hasSubcubeFactor_def {m : ℕ} (k : ℕ) (V₂ : Set (Fin m → Bool)) :
    HasSubcubeFactor k V₂ = ∃ C, IsSubcubeFactor k V₂ C :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasSubcubeFactor`. -/
theorem hasSubcubeFactor_iff {m k : ℕ} {V₂ : Set (Fin m → Bool)} :
    HasSubcubeFactor k V₂ ↔ ∃ C, IsSubcubeFactor k V₂ C :=
  Iff.rfl

/-- Every vertex subset `V₂` of `Q_m` admits a `0`-subcube factor via singleton vertex subcubes. -/
theorem hasSubcubeFactor_zero {m : ℕ} (V₂ : Set (Fin m → Bool)) : HasSubcubeFactor 0 V₂ := by
  refine ⟨Subcube.vertex '' V₂, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg Subcube.vertex h)
    dsimp only [Function.onFun]
    simp [Subcube.verts_vertex, hxy]
  · ext x
    simp [Subcube.verts_vertex]
  · rintro _ ⟨x, _, rfl⟩
    exact Subcube.dim_vertex x

private lemma mem_verts_ofVertexFinset_closure {m k : ℕ} {V₂ : Set (Fin m → Bool)}
    {N : (Fin m → Bool) → Finset (Fin m)}
    (hN : ∀ p ∈ V₂, (N p).card = k ∧
      ∀ i ∈ N p, Function.update p i (!p i) ∈ V₂ ∧ N (Function.update p i (!p i)) = N p) :
    ∀ (d : ℕ) (p q : Fin m → Bool),
      p ∈ V₂ → q ∈ (Subcube.ofVertexFinset p (N p)).verts →
      hammingDist p q = d → q ∈ V₂ ∧ N q = N p := by
  intro d; induction d with
  | zero =>
    intro p q hp _ hdist; obtain rfl := hammingDist_eq_zero.mp hdist; exact ⟨hp, rfl⟩
  | succ d ih =>
    intro p q hp hq hdist
    have hpos : 0 < hammingDist p q := by omega
    obtain ⟨i, hne⟩ := Function.ne_iff.mp (hammingDist_pos.mp hpos)
    have hi : i ∈ N p := by
      by_contra hni; exact hne ((Subcube.mem_verts_ofVertexFinset_iff.mp hq i hni).symm)
    let p' := Function.update p i (!p i)
    have hp' : p' ∈ V₂ ∧ N p' = N p := (hN p hp).2 i hi
    have hq_bool : q i = !p i := by cases hpi : p i <;> cases hqi : q i <;> simp_all
    have hq' : q ∈ (Subcube.ofVertexFinset p' (N p')).verts := by
      rw [Subcube.mem_verts_ofVertexFinset_iff]; intro j hj; rw [hp'.2] at hj
      have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
      rw [Subcube.mem_verts_ofVertexFinset_iff.mp hq j hj]; simp [p', hji]
    have hfilter : (Finset.univ.filter fun j ↦ p' j ≠ q j) =
        (Finset.univ.filter fun j ↦ p j ≠ q j).erase i := by
      ext j; by_cases hji : j = i
      · subst hji; simp [p', hq_bool]
      · simp [p', hji]
    have himem : i ∈ Finset.univ.filter fun j ↦ p j ≠ q j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hcard := Finset.card_erase_add_one himem
    have hdist' : hammingDist p' q = d := by
      rw [hammingDist, hfilter]; rw [hammingDist] at hdist; omega
    obtain ⟨hqV, hNq⟩ := ih p' q hp'.1 hq' hdist'
    exact ⟨hqV, hNq.trans hp'.2⟩

/-- **Direction-map characterization of subcube factors**: `V₂` admits a `k`-subcube factor if
and only if there is a map `N : (Fin m → Bool) → Finset (Fin m)` assigning `k` coordinates to each
`p ∈ V₂` such that flipping any coordinate `i ∈ N p` stays in `V₂` and preserves `N`. -/
theorem hasSubcubeFactor_iff_exists_dirMap {m k : ℕ} {V₂ : Set (Fin m → Bool)} :
    HasSubcubeFactor k V₂ ↔
      ∃ N : (Fin m → Bool) → Finset (Fin m),
        ∀ p ∈ V₂, (N p).card = k ∧
          ∀ i ∈ N p, Function.update p i (!p i) ∈ V₂ ∧ N (Function.update p i (!p i)) = N p := by
  classical
  constructor
  · rintro ⟨C, hdisj, huniv, hdim⟩
    have hcov : ∀ p ∈ V₂, ∃ c ∈ C, p ∈ c.verts := fun p hp ↦ by
      have : p ∈ ⋃ c ∈ C, c.verts := huniv.symm ▸ hp; simpa using this
    let N : (Fin m → Bool) → Finset (Fin m) := fun p ↦
      if hp : p ∈ V₂ then (Subcube.isFiniteDim_of_finite (hcov p hp).choose).freeFinset else ∅
    refine ⟨N, fun p hp ↦ ?_⟩
    set c := (hcov p hp).choose
    have hcC : c ∈ C := (hcov p hp).choose_spec.1
    have hpc : p ∈ c.verts := (hcov p hp).choose_spec.2
    have hNp : N p = (Subcube.isFiniteDim_of_finite c).freeFinset := dite_eq_left hp
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hNp, Subcube.IsFiniteDim.card_freeFinset, hdim c hcC]
    · have hic : c i = none := by rwa [hNp, Subcube.mem_freeFinset_iff] at hi
      let q := Function.update p i (!p i)
      have hqc : q ∈ c.verts := fun j b hcj ↦ by
        have hji : j ≠ i := fun h ↦ by rw [h, hic] at hcj; cases hcj
        simpa [q, hji] using hpc j b hcj
      have hqV : q ∈ V₂ := by rw [← huniv]; exact Set.mem_biUnion hcC hqc
      set c' := (hcov q hqV).choose
      have hc'C : c' ∈ C := (hcov q hqV).choose_spec.1
      have hqc' : q ∈ c'.verts := (hcov q hqV).choose_spec.2
      have hcc' : c' = c := by
        by_contra hne; exact Set.disjoint_left.mp (hdisj hc'C hcC hne) hqc' hqc
      have hNq : N q = (Subcube.isFiniteDim_of_finite c').freeFinset := dite_eq_left hqV
      exact ⟨hqV, by rw [hNq, hNp, hcc']⟩
  · rintro ⟨N, hN⟩
    refine ⟨(fun p ↦ Subcube.ofVertexFinset p (N p)) '' V₂, ?_, ?_, ?_⟩
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
      dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro q hq₁ hq₂
      obtain ⟨_, hqN₁⟩ := mem_verts_ofVertexFinset_closure hN (hammingDist p₁ q) p₁ q hp₁ hq₁ rfl
      obtain ⟨_, hqN₂⟩ := mem_verts_ofVertexFinset_closure hN (hammingDist p₂ q) p₂ q hp₂ hq₂ rfl
      have hc₁ : Subcube.ofVertexFinset p₁ (N p₁) = Subcube.ofVertexFinset q (N q) :=
        (Subcube.ofVertexFinset_eq_iff_of_mem_verts (σ := N q) hq₁).mpr
          (by rw [Subcube.freeSet_ofVertexFinset, hqN₁])
      have hc₂ : Subcube.ofVertexFinset p₂ (N p₂) = Subcube.ofVertexFinset q (N q) :=
        (Subcube.ofVertexFinset_eq_iff_of_mem_verts (σ := N q) hq₂).mpr
          (by rw [Subcube.freeSet_ofVertexFinset, hqN₂])
      exact hne (hc₁.trans hc₂.symm)
    · ext q; simp only [Set.mem_iUnion, Set.mem_image, exists_prop, exists_exists_and_eq_and]
      refine ⟨fun ⟨p, hp, hq⟩ ↦ (mem_verts_ofVertexFinset_closure hN (hammingDist p q) p q hp hq
        rfl).1, fun hq ↦ ⟨q, hq, Subcube.mem_verts_ofVertexFinset_iff.mpr fun _ _ ↦ rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩; rw [Subcube.dim_ofVertexFinset]; exact (hN p hp).1

/-- Monotonicity of subcube factors in dimension: if `V₂` has a `k`-subcube factor and `k' ≤ k`,
then `V₂` also has a `k'`-subcube factor. -/
theorem HasSubcubeFactor.mono_le {m k k' : ℕ} {V₂ : Set (Fin m → Bool)}
    (h : HasSubcubeFactor k V₂) (hk : k' ≤ k) : HasSubcubeFactor k' V₂ := by
  classical
  obtain ⟨N, hN⟩ := hasSubcubeFactor_iff_exists_dirMap.mp h
  let sub : Finset (Fin m) → Finset (Fin m) := fun S ↦
    if hS : k' ≤ S.card then (Finset.exists_subset_card_eq hS).choose else ∅
  rw [hasSubcubeFactor_iff_exists_dirMap]
  refine ⟨fun p ↦ sub (N p), fun p hp ↦ ?_⟩
  have hk_card : k' ≤ (N p).card := hk.trans_eq (hN p hp).1.symm
  have hspec := (Finset.exists_subset_card_eq hk_card).choose_spec
  have hsub_eq : sub (N p) = (Finset.exists_subset_card_eq hk_card).choose := by
    dsimp only [sub]; exact dite_eq_left hk_card
  refine ⟨by dsimp only; rw [hsub_eq]; exact hspec.2, fun i hi ↦ ?_⟩
  obtain ⟨hqV, hNq⟩ := (hN p hp).2 i (hspec.1 (hsub_eq ▸ hi))
  exact ⟨hqV, congrArg sub hNq⟩

/-- Any `1`-factor involution on the induced subgraph `(hypercubeGraph m).induce V₂` yields a
`1`-subcube factor of `V₂`. -/
theorem IsOneFactor.hasSubcubeFactor_one {m : ℕ} {V₂ : Set (Fin m → Bool)} {μ : ↥V₂ → ↥V₂}
    (hμ : ((hypercubeGraph m).induce V₂).IsOneFactor μ) : HasSubcubeFactor 1 V₂ := by
  classical
  rw [hasSubcubeFactor_iff_exists_dirMap]
  have hex : ∀ v : ↥V₂, ∃ i : Fin m, (μ v).1 = Function.update v.1 i (!v.1 i) := fun v ↦
    hypercubeGraph_adj_iff_exists_update_not.mp (hμ.adj v)
  let N : (Fin m → Bool) → Finset (Fin m) := fun p ↦
    if hp : p ∈ V₂ then {(hex ⟨p, hp⟩).choose} else ∅
  refine ⟨N, fun p hp ↦ ?_⟩
  have hNp : N p = {(hex ⟨p, hp⟩).choose} := dite_eq_left hp
  refine ⟨by rw [hNp, Finset.card_singleton], fun i hi ↦ ?_⟩
  rw [hNp, Finset.mem_singleton] at hi; subst hi
  set i := (hex ⟨p, hp⟩).choose
  let q := Function.update p i (!p i)
  have hq_eq : q = (μ ⟨p, hp⟩).1 := (hex ⟨p, hp⟩).choose_spec.symm
  have hqV : q ∈ V₂ := hq_eq ▸ (μ ⟨p, hp⟩).2
  have hq_sub : (⟨q, hqV⟩ : ↥V₂) = μ ⟨p, hp⟩ := Subtype.ext hq_eq
  set j := (hex ⟨q, hqV⟩).choose
  have hj_spec : Function.update q j (!q j) = (μ ⟨q, hqV⟩).1 := (hex ⟨q, hqV⟩).choose_spec.symm
  have hinv : Function.update q j (!q j) = p := by rw [hj_spec, hq_sub, hμ.apply_apply]
  have hi_inv : Function.update q i (!q i) = p := by
    ext r; by_cases hri : r = i
    · subst hri; simp [q]
    · simp [q, hri]
  have hji : j = i := by
    by_contra hne; have hv := congrFun (hinv.trans hi_inv.symm) j; simp [hne] at hv
  have hNq : N q = {j} := dite_eq_left hqV
  exact ⟨hqV, by rw [hNq, hNp, hji]⟩

/-- If `(V₁, V₂)` is a `(d₁, d₂)`-regular partition of `Q_m` with `d₂ + 1 ≤ m`, then `V₂` admits
a `1`-subcube factor by König's `1`-factor theorem on the induced bipartite `(m - d₂)`-regular
subgraph. -/
theorem hasSubcubeFactor_one_of_isRegularPartition {m d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin m → Bool)}
    (h : IsRegularPartition m d₁ d₂ V₁ V₂) (hd₂ : d₂ + 1 ≤ m) : HasSubcubeFactor 1 V₂ := by
  classical
  have hbip : ((hypercubeGraph m).induce V₂).IsBipartite :=
    IsBipartite.induce (isBipartite_hypercubeGraph m) V₂
  have hreg : ((hypercubeGraph m).induce V₂).IsRegularOfDegree (m - d₂) :=
    h.induce_isRegularOfDegree_right
  obtain ⟨μ, hμ⟩ :=
    exists_isOneFactor_of_isBipartite_isRegularOfDegree hbip hreg (by omega)
  exact IsOneFactor.hasSubcubeFactor_one hμ

end SubcubeFactor

/-! ### 2. General Doubling Construction (`Q_m → Q_{2m + l}`) -/

section Doubling

/-- First coordinate of the `j`-th pair in `Fin (2 * m + l)` (`2 * j`). -/
@[expose] def evenCoord {m l : ℕ} (j : Fin m) : Fin (2 * m + l) := ⟨2 * j.1, by omega⟩

/-- Second coordinate of the `j`-th pair in `Fin (2 * m + l)` (`2 * j + 1`). -/
@[expose] def oddCoord {m l : ℕ} (j : Fin m) : Fin (2 * m + l) := ⟨2 * j.1 + 1, by omega⟩

/-- `r`-th tail coordinate in `Fin (2 * m + l)` (`2 * m + r`). -/
@[expose] def tailCoord {m l : ℕ} (r : Fin l) : Fin (2 * m + l) := ⟨2 * m + r.1, by omega⟩

@[simp, grind =] lemma evenCoord_val {m l : ℕ} (j : Fin m) : (evenCoord (l := l) j).1 = 2 * j.1 :=
  rfl

@[simp, grind =] lemma oddCoord_val {m l : ℕ} (j : Fin m) : (oddCoord (l := l) j).1 = 2 * j.1 + 1 :=
  rfl

@[simp, grind =] lemma tailCoord_val {m l : ℕ} (r : Fin l) :
    (tailCoord (m := m) r).1 = 2 * m + r.1 :=
  rfl

/-- `evenCoord` is injective. -/
theorem evenCoord_injective {m l : ℕ} : Function.Injective (evenCoord (m := m) (l := l)) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- `oddCoord` is injective. -/
theorem oddCoord_injective {m l : ℕ} : Function.Injective (oddCoord (m := m) (l := l)) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- `tailCoord` is injective. -/
theorem tailCoord_injective {m l : ℕ} : Function.Injective (tailCoord (m := m) (l := l)) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- `evenCoord` and `oddCoord` have disjoint ranges. -/
theorem evenCoord_ne_oddCoord {m l : ℕ} (i j : Fin m) :
    evenCoord (l := l) i ≠ oddCoord (l := l) j :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

/-- `evenCoord` and `tailCoord` have disjoint ranges. -/
theorem evenCoord_ne_tailCoord {m l : ℕ} (i : Fin m) (r : Fin l) :
    evenCoord (l := l) i ≠ tailCoord (m := m) r :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

/-- `oddCoord` and `tailCoord` have disjoint ranges. -/
theorem oddCoord_ne_tailCoord {m l : ℕ} (i : Fin m) (r : Fin l) :
    oddCoord (l := l) i ≠ tailCoord (m := m) r :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

/-- Doubling projection `Q_{2m + l} → Q_m`, taking `xor (x (evenCoord j)) (x (oddCoord j))` at each
coordinate `j : Fin m`. -/
@[expose] def doublingProj {m l : ℕ} (x : Fin (2 * m + l) → Bool) : Fin m → Bool :=
  fun j ↦ xor (x (evenCoord j)) (x (oddCoord j))

/-- Definitional expansion of `PaperLib.SimpleGraph.doublingProj`. -/
theorem doublingProj_def {m l : ℕ} (x : Fin (2 * m + l) → Bool) :
    doublingProj x = fun j ↦ xor (x (evenCoord j)) (x (oddCoord j)) :=
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.doublingProj` at coordinate `j`. -/
@[simp, grind =] theorem doublingProj_apply {m l : ℕ} (x : Fin (2 * m + l) → Bool) (j : Fin m) :
    doublingProj x j = xor (x (evenCoord j)) (x (oddCoord j)) :=
  rfl

/-- Parity check for the doubling construction with direction map `N`: sums mod `2` all `evenCoord`
bits, the `oddCoord` bits indexed by `N (doublingProj x)`, and all `tailCoord` bits. -/
@[expose] def doublingParity {m l : ℕ} (N : (Fin m → Bool) → Finset (Fin m))
    (x : Fin (2 * m + l) → Bool) : Bool :=
  decide
    ((#(Finset.univ.filter fun j : Fin m ↦ x (evenCoord j) = true) +
      #(Finset.filter (fun j : Fin m ↦ x (oddCoord j) = true) (N (doublingProj x))) +
      #(Finset.univ.filter fun r : Fin l ↦ x (tailCoord r) = true)) % 2 = 1)

/-- First part `V₁'` of the doubled partition of `Q_{2m + l}`. -/
@[expose] def doublingLeft {m l : ℕ} (N : (Fin m → Bool) → Finset (Fin m))
    (V₁ V₂ : Set (Fin m → Bool)) : Set (Fin (2 * m + l) → Bool) :=
  {x | doublingProj x ∈ V₁ ∨ (doublingProj x ∈ V₂ ∧ doublingParity N x = true)}

/-- Second part `V₂'` of the doubled partition of `Q_{2m + l}`. -/
@[expose] def doublingRight {m l : ℕ} (N : (Fin m → Bool) → Finset (Fin m))
    (V₂ : Set (Fin m → Bool)) : Set (Fin (2 * m + l) → Bool) :=
  {x | doublingProj x ∈ V₂ ∧ doublingParity N x = false}

private lemma doublingProj_update_even {m l : ℕ} (x : Fin (2 * m + l) → Bool) (j : Fin m) :
    doublingProj (Function.update x (evenCoord j) (!x (evenCoord j))) =
      Function.update (doublingProj x) j (!(doublingProj x j)) := by
  ext i
  by_cases hij : i = j
  · subst hij
    have hne : oddCoord (l := l) i ≠ evenCoord (l := l) i := (evenCoord_ne_oddCoord i i).symm
    simp only [doublingProj_apply, Function.update_self, Function.update_of_ne hne]
    cases x (evenCoord i) <;> cases x (oddCoord i) <;> rfl
  · have he := (evenCoord_injective (l := l)).ne hij
    have ho : oddCoord (l := l) i ≠ evenCoord (l := l) j := (evenCoord_ne_oddCoord j i).symm
    simp [hij, he, ho]

private lemma doublingProj_update_odd {m l : ℕ} (x : Fin (2 * m + l) → Bool) (j : Fin m) :
    doublingProj (Function.update x (oddCoord j) (!x (oddCoord j))) =
      Function.update (doublingProj x) j (!(doublingProj x j)) := by
  ext i
  by_cases hij : i = j
  · subst hij
    have hne : evenCoord (l := l) i ≠ oddCoord (l := l) i := evenCoord_ne_oddCoord i i
    simp only [doublingProj_apply, Function.update_self, Function.update_of_ne hne]
    cases x (evenCoord i) <;> cases x (oddCoord i) <;> rfl
  · have ho := (oddCoord_injective (l := l)).ne hij
    have he := evenCoord_ne_oddCoord (l := l) i j
    simp [hij, he, ho]

private lemma doublingProj_update_tail {m l : ℕ} (x : Fin (2 * m + l) → Bool) (r : Fin l) :
    doublingProj (Function.update x (tailCoord r) (!x (tailCoord r))) = doublingProj x := by
  ext i
  simp [evenCoord_ne_tailCoord i r, oddCoord_ne_tailCoord i r]

private lemma card_filter_update_mem {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (hf : Function.Injective f) (x : β → Bool) {a : α} (ha : a ∈ s) :
    (#(s.filter fun i ↦ Function.update x (f a) (!x (f a)) (f i) = true) + 1 =
      #(s.filter fun i ↦ x (f i) = true)) ∨
    (#(s.filter fun i ↦ x (f i) = true) + 1 =
      #(s.filter fun i ↦ Function.update x (f a) (!x (f a)) (f i) = true)) := by
  classical
  by_cases hx : x (f a) = true
  · left
    have her : (s.filter fun i ↦ Function.update x (f a) (!x (f a)) (f i) = true) =
        (s.filter fun i ↦ x (f i) = true).erase a := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [ha, hx]
      · simp [hf.ne hia, hia]
    have hmem : a ∈ s.filter fun i ↦ x (f i) = true := Finset.mem_filter.mpr ⟨ha, hx⟩
    rw [her, Finset.card_erase_add_one hmem]
  · right
    have hxf : x (f a) = false := Bool.eq_false_of_not_eq_true hx
    have hins : (s.filter fun i ↦ Function.update x (f a) (!x (f a)) (f i) = true) =
        insert a (s.filter fun i ↦ x (f i) = true) := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [ha, hxf]
      · simp [hf.ne hia, hia]
    have hna : a ∉ s.filter fun i ↦ x (f i) = true := by simp [hxf]
    rw [hins, Finset.card_insert_of_notMem hna]

private lemma card_filter_update_of_ne {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (x : β → Bool) (b : β) (hfb : ∀ i ∈ s, f i ≠ b) :
    (s.filter fun i ↦ Function.update x b (!x b) (f i) = true) =
      s.filter fun i ↦ x (f i) = true := by
  ext i
  simp only [Finset.mem_filter]
  exact and_congr_right fun hi ↦ by simp [Function.update_of_ne (hfb i hi)]

private lemma doublingParity_flip_of_step {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (h : (a₁ + 1 = a₂ ∨ a₂ + 1 = a₁) ∧ b₁ = b₂ ∧ c₁ = c₂ ∨
      a₁ = a₂ ∧ (b₁ + 1 = b₂ ∨ b₂ + 1 = b₁) ∧ c₁ = c₂ ∨
      a₁ = a₂ ∧ b₁ = b₂ ∧ (c₁ + 1 = c₂ ∨ c₂ + 1 = c₁)) :
    decide ((a₁ + b₁ + c₁) % 2 = 1) = !(decide ((a₂ + b₂ + c₂) % 2 = 1)) := by
  have hne : (a₁ + b₁ + c₁) % 2 ≠ (a₂ + b₂ + c₂) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one (a₁ + b₁ + c₁) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (a₂ + b₂ + c₂) with h2 | h2 <;> simp_all

private lemma doublingParity_update_tail {m l : ℕ} (N : (Fin m → Bool) → Finset (Fin m))
    (x : Fin (2 * m + l) → Bool) (r : Fin l) :
    doublingParity N (Function.update x (tailCoord r) (!x (tailCoord r))) =
      !(doublingParity N x) := by
  unfold doublingParity
  rw [doublingProj_update_tail,
    card_filter_update_of_ne Finset.univ evenCoord x _ (fun i _ ↦ evenCoord_ne_tailCoord i r),
    card_filter_update_of_ne (N (doublingProj x)) oddCoord x _
      (fun i _ ↦ oddCoord_ne_tailCoord i r)]
  exact doublingParity_flip_of_step (Or.inr (Or.inr ⟨rfl, rfl,
    card_filter_update_mem Finset.univ tailCoord tailCoord_injective x (Finset.mem_univ r)⟩))

private lemma doublingParity_update_even_of_eq {m l : ℕ} {N : (Fin m → Bool) → Finset (Fin m)}
    {x : Fin (2 * m + l) → Bool} {j : Fin m}
    (hN : N (Function.update (doublingProj x) j (!(doublingProj x j))) = N (doublingProj x)) :
    doublingParity N (Function.update x (evenCoord j) (!x (evenCoord j))) =
      !(doublingParity N x) := by
  unfold doublingParity
  rw [doublingProj_update_even, hN, card_filter_update_of_ne (N (doublingProj x)) oddCoord x _
    (fun i _ ↦ (evenCoord_ne_oddCoord j i).symm),
    card_filter_update_of_ne Finset.univ tailCoord x _
      (fun r _ ↦ (evenCoord_ne_tailCoord j r).symm)]
  exact doublingParity_flip_of_step (Or.inl ⟨card_filter_update_mem Finset.univ evenCoord
    evenCoord_injective x (Finset.mem_univ j), rfl, rfl⟩)

private lemma doublingParity_update_odd_of_eq_of_mem {m l : ℕ}
    {N : (Fin m → Bool) → Finset (Fin m)} {x : Fin (2 * m + l) → Bool} {j : Fin m}
    (hN : N (Function.update (doublingProj x) j (!(doublingProj x j))) = N (doublingProj x))
    (hj : j ∈ N (doublingProj x)) :
    doublingParity N (Function.update x (oddCoord j) (!x (oddCoord j))) =
      !(doublingParity N x) := by
  unfold doublingParity
  rw [doublingProj_update_odd, hN,
    card_filter_update_of_ne Finset.univ evenCoord x _ (fun i _ ↦ evenCoord_ne_oddCoord i j),
    card_filter_update_of_ne Finset.univ tailCoord x _
      (fun r _ ↦ (oddCoord_ne_tailCoord j r).symm)]
  exact doublingParity_flip_of_step (Or.inr (Or.inl ⟨rfl,
    card_filter_update_mem (N (doublingProj x)) oddCoord oddCoord_injective x hj, rfl⟩))

private lemma doublingParity_update_odd_of_eq_of_notMem {m l : ℕ}
    {N : (Fin m → Bool) → Finset (Fin m)} {x : Fin (2 * m + l) → Bool} {j : Fin m}
    (hN : N (Function.update (doublingProj x) j (!(doublingProj x j))) = N (doublingProj x))
    (hj : j ∉ N (doublingProj x)) :
    doublingParity N (Function.update x (oddCoord j) (!x (oddCoord j))) =
      doublingParity N x := by
  unfold doublingParity
  rw [doublingProj_update_odd, hN,
    card_filter_update_of_ne Finset.univ evenCoord x _ (fun i _ ↦ evenCoord_ne_oddCoord i j),
    card_filter_update_of_ne (N (doublingProj x)) oddCoord x (oddCoord (l := l) j)
      (fun i hi heq ↦ hj (oddCoord_injective (l := l) heq ▸ hi)),
    card_filter_update_of_ne Finset.univ tailCoord x _
      (fun r _ ↦ (oddCoord_ne_tailCoord j r).symm)]

private lemma doublingParity_update_even_ne_odd {m l : ℕ} {N : (Fin m → Bool) → Finset (Fin m)}
    {x : Fin (2 * m + l) → Bool} {j : Fin m}
    (hj : j ∉ N (Function.update (doublingProj x) j (!(doublingProj x j)))) :
    doublingParity N (Function.update x (evenCoord j) (!x (evenCoord j))) =
      !(doublingParity N (Function.update x (oddCoord j) (!x (oddCoord j)))) := by
  unfold doublingParity
  rw [doublingProj_update_even, doublingProj_update_odd]
  set p' := Function.update (doublingProj x) j (!(doublingProj x j))
  rw [card_filter_update_of_ne (N p') oddCoord x _ (fun i _ ↦ (evenCoord_ne_oddCoord j i).symm),
    card_filter_update_of_ne Finset.univ tailCoord x _
      (fun r _ ↦ (evenCoord_ne_tailCoord j r).symm),
    card_filter_update_of_ne Finset.univ evenCoord x _ (fun i _ ↦ evenCoord_ne_oddCoord i j),
    card_filter_update_of_ne (N p') oddCoord x (oddCoord (l := l) j)
      (fun i hi heq ↦ hj (oddCoord_injective (l := l) heq ▸ hi)),
    card_filter_update_of_ne Finset.univ tailCoord x _ (fun r _ ↦ (oddCoord_ne_tailCoord j r).symm)]
  exact doublingParity_flip_of_step (Or.inl ⟨card_filter_update_mem Finset.univ evenCoord
    evenCoord_injective x (Finset.mem_univ j), rfl, rfl⟩)

private lemma dirMap_notMem_flip {m : ℕ} {V₂ : Set (Fin m → Bool)}
    {N : (Fin m → Bool) → Finset (Fin m)}
    (hN : ∀ p ∈ V₂, ∀ j ∈ N p,
      Function.update p j (!p j) ∈ V₂ ∧ N (Function.update p j (!p j)) = N p)
    {p : Fin m → Bool} {j : Fin m} (hj : j ∉ N p)
    (hp' : Function.update p j (!p j) ∈ V₂) :
    j ∉ N (Function.update p j (!p j)) := by
  intro hj'
  have heq := (hN _ hp' j hj').2
  have hinv : Function.update (Function.update p j (!p j)) j (!(Function.update p j (!p j) j)) =
      p := by ext i; by_cases hij : i = j <;> simp [hij]
  rw [hinv] at heq
  exact hj (heq ▸ hj')

private lemma encard_neighborSet_inter_eq_card {n : ℕ} (x : Fin n → Bool)
    (S : Set (Fin n → Bool)) :
    ((hypercubeGraph n).neighborSet x ∩ S).encard =
      ENat.card { i : Fin n // Function.update x i (!x i) ∈ S } := by
  classical
  let eqv : { i : Fin n // Function.update x i (!x i) ∈ S } ≃
      ↑((hypercubeGraph n).neighborSet x ∩ S) :=
    Equiv.ofBijective
      (fun ⟨i, hi⟩ ↦ ⟨Function.update x i (!x i),
        adj_hypercubeGraph_update x i (Bool.not_ne_self (x i)), hi⟩)
      ⟨fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ by
        have heq : Function.update x i (!x i) = Function.update x j (!x j) :=
          congrArg Subtype.val hij
        by_contra hne
        have hne' : i ≠ j := fun h ↦ hne (Subtype.ext h)
        have hval := congrFun heq i
        simp only [Function.update_self, Function.update_of_ne hne'] at hval
        exact Bool.not_ne_self (x i) hval,
       fun ⟨y, hy_adj, hy_S⟩ ↦ by
        obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hy_adj
        exact ⟨⟨i, hy_S⟩, rfl⟩⟩
  rw [← Set.coe_fintypeCard, Fintype.card_congr eqv.symm, ENat.card_eq_coe_fintype_card]

private lemma sum_fin_two_mul (m : ℕ) (f : Fin (2 * m) → ℕ) :
    (∑ i : Fin (2 * m), f i) =
      ∑ j : Fin m, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let g : Fin (2 * m + 1 + 1) → ℕ := fun i ↦ f ⟨i.1, by omega⟩
    have h1 : (∑ i : Fin (2 * (m + 1)), f i) = ∑ i : Fin (2 * m + 1 + 1), g i :=
      Fintype.sum_equiv (finCongr (by omega)) f g fun _ ↦ rfl
    have hsum : (∑ i : Fin (2 * m), f ⟨i.1, by omega⟩) =
        ∑ j : Fin m, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := ih _
    rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [g, Fin.val_castSucc, Fin.val_last]
    rw [hsum, add_assoc]

private lemma card_filter_doublingCoord {m l : ℕ} (P : Fin (2 * m + l) → Prop) [DecidablePred P] :
    #(Finset.univ.filter P) =
      (∑ j : Fin m, ((if P (evenCoord j) then 1 else 0) +
        (if P (oddCoord j) then 1 else 0))) +
      #(Finset.univ.filter fun r : Fin l ↦ P (tailCoord r)) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add,
    sum_fin_two_mul m fun i ↦ if P (Fin.castAdd l i) then 1 else 0]
  rfl

private lemma card_filter_update_compl_add {n : ℕ} {A B : Set (Fin n → Bool)}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ) (x : Fin n → Bool)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    #(Finset.univ.filter fun j : Fin n ↦ Function.update x j (!x j) ∈ A) +
      #(Finset.univ.filter fun j : Fin n ↦ Function.update x j (!x j) ∈ B) = n := by
  have hun : (Finset.univ.filter fun j : Fin n ↦ Function.update x j (!x j) ∈ A) ∪
      (Finset.univ.filter fun j : Fin n ↦ Function.update x j (!x j) ∈ B) = Finset.univ := by
    ext j; simpa [Set.mem_union] using Set.eq_univ_iff_forall.mp huniv (Function.update x j (!x j))
  have hdj : Disjoint (Finset.univ.filter fun j : Fin n ↦ Function.update x j (!x j) ∈ A)
      (Finset.univ.filter fun j : Fin n ↦ Function.update x j (!x j) ∈ B) := by
    rw [Finset.disjoint_left]; intro j hjA hjB
    simp only [Finset.mem_filter] at hjA hjB
    exact Set.disjoint_left.mp hdisj hjA.2 hjB.2
  rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_update_eq_of_mem {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (hpart : IsRegularPartition n d₁ d₂ V₁ V₂) [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)] :
    (∀ p ∈ V₁, #(Finset.univ.filter fun j : Fin n ↦ Function.update p j (!p j) ∈ V₂) = d₁) ∧
    (∀ p ∈ V₂, #(Finset.univ.filter fun j : Fin n ↦ Function.update p j (!p j) ∈ V₁) = d₂) := by
  refine ⟨fun p hp₁ ↦ ?_, fun p hp₂ ↦ ?_⟩
  · have henc := hpart.2.2.1 p hp₁
    rw [encard_neighborSet_inter_eq_card, ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
      at henc
    exact_mod_cast henc
  · have henc := hpart.2.2.2 p hp₂
    rw [encard_neighborSet_inter_eq_card, ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
      at henc
    exact_mod_cast henc

/-- **Explicit dir-map doubling lemma**: given a `(d₁, d₂)`-regular partition `(V₁, V₂)` of `Q_m`
with `d₁ + d₂ = m + k + l`, a `k`-dir-map `N` on `V₂`, and a `(k + d')`-dir-map `M` on `V₂`
containing `N` such that `M`-flips preserve `N`, the doubled sets `(doublingLeft N V₁ V₂,
doublingRight N V₂)` form a `(d₁, m + d₂ + k + l)`-regular partition of `Q_{2m + l}` whose second
part admits the explicit `d'`-dir-map `fun x ↦ (M (doublingProj x) \ N (doublingProj x)).image
oddCoord`. -/
theorem doubling_of_dirMap {m l d₁ d₂ k d' : ℕ} {V₁ V₂ : Set (Fin m → Bool)}
    (hpart : IsRegularPartition m d₁ d₂ V₁ V₂) (hsum : d₁ + d₂ = m + k + l)
    {N M : (Fin m → Bool) → Finset (Fin m)} (hN_sub : ∀ p ∈ V₂, N p ⊆ M p)
    (hN_card : ∀ p ∈ V₂, (N p).card = k)
    (hM : ∀ p ∈ V₂, (M p).card = k + d' ∧
      ∀ j ∈ M p, Function.update p j (!p j) ∈ V₂ ∧
        M (Function.update p j (!p j)) = M p ∧ N (Function.update p j (!p j)) = N p) :
    IsRegularPartition (2 * m + l) d₁ (m + d₂ + k + l)
      (doublingLeft (l := l) N V₁ V₂) (doublingRight (l := l) N V₂) ∧
    (∀ x ∈ doublingRight (l := l) N V₂,
      ((M (doublingProj x) \ N (doublingProj x)).image (oddCoord (l := l))).card = d' ∧
      ∀ i ∈ (M (doublingProj x) \ N (doublingProj x)).image (oddCoord (l := l)),
        Function.update x i (!x i) ∈ doublingRight (l := l) N V₂ ∧
        (M (doublingProj (Function.update x i (!x i))) \
          N (doublingProj (Function.update x i (!x i)))).image (oddCoord (l := l)) =
          (M (doublingProj x) \ N (doublingProj x)).image (oddCoord (l := l))) := by
  classical
  have hN_inv : ∀ p ∈ V₂, ∀ j ∈ N p,
      Function.update p j (!p j) ∈ V₂ ∧ N (Function.update p j (!p j)) = N p := fun p hp j hj ↦
    let h1 := (hM p hp).2 j (hN_sub p hp hj); ⟨h1.1, h1.2.2⟩
  have hdisj : Disjoint (doublingLeft (l := l) N V₁ V₂) (doublingRight (l := l) N V₂) := by
    rw [Set.disjoint_left]; rintro x (hx₁ | ⟨_, hxpar⟩) ⟨hx₂, hxpar'⟩
    · exact Set.disjoint_left.mp hpart.1 hx₁ hx₂
    · simp_all
  have huniv : doublingLeft (l := l) N V₁ V₂ ∪ doublingRight (l := l) N V₂ = Set.univ := by
    ext x; simp only [Set.mem_union, doublingLeft, doublingRight, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    rcases Set.eq_univ_iff_forall.mp hpart.2.1 (doublingProj x) with h₁ | h₂
    · exact Or.inl (Or.inl h₁)
    · cases hpar : doublingParity N x
      · exact Or.inr ⟨h₂, rfl⟩
      · exact Or.inl (Or.inr ⟨h₂, rfl⟩)
  obtain ⟨hdegV₁, hdegV₂⟩ := card_filter_update_eq_of_mem hpart
  have hdeg1 : ∀ x ∈ doublingLeft (l := l) N V₁ V₂,
      ((hypercubeGraph (2 * m + l)).neighborSet x ∩
        doublingRight (l := l) N V₂).encard = d₁ := by
    intro x hx
    rw [encard_neighborSet_inter_eq_card, ENat.card_eq_coe_fintype_card, Fintype.card_subtype,
      Nat.cast_inj, card_filter_doublingCoord]
    let p := doublingProj x
    rcases hx with hp₁ | ⟨hp₂, hpar⟩
    · have htail : #(Finset.univ.filter fun r : Fin l ↦
          Function.update x (tailCoord r) (!x (tailCoord r)) ∈
            doublingRight (l := l) N V₂) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro r _ hxmem
        rw [doublingRight, Set.mem_ofPred_eq, doublingProj_update_tail] at hxmem
        exact Set.disjoint_left.mp hpart.1 hp₁ hxmem.1
      have hterm : ∀ j : Fin m,
          ((if Function.update x (evenCoord j) (!x (evenCoord j)) ∈
                doublingRight (l := l) N V₂ then 1 else 0) +
            (if Function.update x (oddCoord j) (!x (oddCoord j)) ∈
                doublingRight (l := l) N V₂ then 1 else 0)) =
          if Function.update p j (!p j) ∈ V₂ then 1 else 0 := by
        intro j; let p' := Function.update p j (!p j)
        simp only [doublingRight, Set.mem_ofPred_eq, doublingProj_update_even,
          doublingProj_update_odd]
        change (if p' ∈ V₂ ∧ doublingParity N _ = false then 1 else 0) +
          (if p' ∈ V₂ ∧ doublingParity N _ = false then 1 else 0) = if p' ∈ V₂ then 1 else 0
        by_cases hp' : p' ∈ V₂
        · have hjN : j ∉ N p' := fun hj ↦ by
            have hp_in := (hN_inv p' hp' j hj).1
            have hinv : Function.update p' j (!p' j) = p := by
              ext i; by_cases hij : i = j <;> simp [p', hij]
            rw [hinv] at hp_in; exact Set.disjoint_left.mp hpart.1 hp₁ hp_in
          have hne := doublingParity_update_even_ne_odd (x := x) (j := j) hjN
          cases hpar' : doublingParity N (Function.update x (oddCoord j) (!x (oddCoord j))) <;>
            simp [hp', hne, hpar']
        · simp [hp']
      rw [htail, add_zero, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_boole, Nat.cast_id]
      exact hdegV₁ p hp₁
    · have hall : (Finset.univ.filter fun r : Fin l ↦
          Function.update x (tailCoord r) (!x (tailCoord r)) ∈
            doublingRight (l := l) N V₂) = Finset.univ := by
        ext r; simp [doublingRight, doublingProj_update_tail, hp₂, doublingParity_update_tail, hpar]
      have hterm : ∀ j : Fin m,
          ((if Function.update x (evenCoord j) (!x (evenCoord j)) ∈
                doublingRight (l := l) N V₂ then 1 else 0) +
            (if Function.update x (oddCoord j) (!x (oddCoord j)) ∈
                doublingRight (l := l) N V₂ then 1 else 0)) =
          (if Function.update p j (!p j) ∈ V₂ then 1 else 0) + (if j ∈ N p then 1 else 0) := by
        intro j; let p' := Function.update p j (!p j)
        simp only [doublingRight, Set.mem_ofPred_eq, doublingProj_update_even,
          doublingProj_update_odd]
        change (if p' ∈ V₂ ∧ doublingParity N _ = false then 1 else 0) +
          (if p' ∈ V₂ ∧ doublingParity N _ = false then 1 else 0) =
          (if p' ∈ V₂ then 1 else 0) + (if j ∈ N p then 1 else 0)
        by_cases hp' : p' ∈ V₂
        · by_cases hjN : j ∈ N p
          · have hNp' := (hN_inv p hp₂ j hjN).2
            simp [hp', hjN, doublingParity_update_even_of_eq hNp',
              doublingParity_update_odd_of_eq_of_mem hNp' hjN, hpar]
          · have hne := doublingParity_update_even_ne_odd (x := x) (j := j)
              (dirMap_notMem_flip hN_inv hjN hp')
            cases hpar' : doublingParity N (Function.update x (oddCoord j) (!x (oddCoord j))) <;>
              simp [hp', hjN, hne, hpar']
        · have hjN : j ∉ N p := fun hj ↦ hp' (hN_inv p hp₂ j hj).1
          simp [hp', hjN]
      rw [hall, Finset.card_univ, Fintype.card_fin, Finset.sum_congr rfl fun j _ ↦ hterm j,
        Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
      have hfilter_N : (Finset.univ.filter fun j : Fin m ↦ j ∈ N p) = N p := by ext j; simp
      have hpart_m := card_filter_update_compl_add hpart.1 hpart.2.1 p
      rw [hfilter_N, hN_card p hp₂, hdegV₂ p hp₂] at *; omega
  have hdeg2 : ∀ x ∈ doublingRight (l := l) N V₂,
      ((hypercubeGraph (2 * m + l)).neighborSet x ∩
        doublingLeft (l := l) N V₁ V₂).encard = m + d₂ + k + l := by
    intro x ⟨hp₂, hpar⟩
    rw [encard_neighborSet_inter_eq_card, ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
    norm_cast; rw [card_filter_doublingCoord]; let p := doublingProj x
    have hall : (Finset.univ.filter fun r : Fin l ↦
        Function.update x (tailCoord r) (!x (tailCoord r)) ∈
          doublingLeft (l := l) N V₁ V₂) = Finset.univ := by
      ext r; simp [doublingLeft, doublingProj_update_tail, hp₂, doublingParity_update_tail, hpar]
    have hterm : ∀ j : Fin m,
        ((if Function.update x (evenCoord j) (!x (evenCoord j)) ∈
              doublingLeft (l := l) N V₁ V₂ then 1 else 0) +
          (if Function.update x (oddCoord j) (!x (oddCoord j)) ∈
              doublingLeft (l := l) N V₁ V₂ then 1 else 0)) =
        1 + (if Function.update p j (!p j) ∈ V₁ then 1 else 0) + (if j ∈ N p then 1 else 0) := by
      intro j; let p' := Function.update p j (!p j)
      simp only [doublingLeft, Set.mem_ofPred_eq, doublingProj_update_even,
        doublingProj_update_odd]
      change (if p' ∈ V₁ ∨ p' ∈ V₂ ∧ doublingParity N _ = true then 1 else 0) +
        (if p' ∈ V₁ ∨ p' ∈ V₂ ∧ doublingParity N _ = true then 1 else 0) =
        1 + (if p' ∈ V₁ then 1 else 0) + (if j ∈ N p then 1 else 0)
      by_cases hp₁ : p' ∈ V₁
      · have hjN : j ∉ N p := fun hj ↦ Set.disjoint_left.mp hpart.1 hp₁ (hN_inv p hp₂ j hj).1
        simp [hp₁, hjN]
      · have hp' : p' ∈ V₂ := (Set.eq_univ_iff_forall.mp hpart.2.1 p').resolve_left hp₁
        by_cases hjN : j ∈ N p
        · have hNp' := (hN_inv p hp₂ j hjN).2
          simp [hp₁, hp', hjN, doublingParity_update_even_of_eq hNp',
            doublingParity_update_odd_of_eq_of_mem hNp' hjN, hpar]
        · have hne := doublingParity_update_even_ne_odd (x := x) (j := j)
            (dirMap_notMem_flip hN_inv hjN hp')
          cases hpar' : doublingParity N (Function.update x (oddCoord j) (!x (oddCoord j))) <;>
            simp [hp₁, hp', hjN, hne, hpar']
    rw [hall, Finset.card_univ, Fintype.card_fin, Finset.sum_congr rfl fun j _ ↦ hterm j,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Finset.sum_boole, Nat.cast_id,
      Nat.cast_id]
    have hfilter_N : (Finset.univ.filter fun j : Fin m ↦ j ∈ N p) = N p := by ext j; simp
    rw [hfilter_N, hN_card p hp₂, hdegV₂ p hp₂]
  refine ⟨⟨hdisj, huniv, hdeg1, hdeg2⟩, fun x ⟨hp₂, hpar⟩ ↦ ?_⟩
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ oddCoord_injective,
      Finset.card_sdiff_of_subset (hN_sub _ hp₂), (hM _ hp₂).1, hN_card _ hp₂]; omega
  · rw [Finset.mem_image] at hi; obtain ⟨j, hj, rfl⟩ := hi; rw [Finset.mem_sdiff] at hj
    have hstep := (hM _ hp₂).2 j hj.1
    rw [doublingRight, Set.mem_ofPred_eq, doublingProj_update_odd]
    refine ⟨⟨hstep.1, ?_⟩, ?_⟩
    · rw [doublingParity_update_odd_of_eq_of_notMem hstep.2.2 hj.2, hpar]
    · rw [hstep.2.1, hstep.2.2]

/-- **General doubling theorem**: if `(V₁, V₂)` is a `(d₁, d₂)`-regular partition of `Q_m` with
`d₁ + d₂ = m + k + l` and `V₂` admits a `k`-subcube factor, then `Q_{2m + l}` admits a
`(d₁, m + d₂ + k + l)`-regular partition together with a `d'`-subcube factor on its second part
whenever `V₂` admits a `(k + d')`-subcube factor. -/
theorem exists_isRegularPartition_hasSubcubeFactor_doubling {m l d₁ d₂ k d' : ℕ}
    {V₁ V₂ : Set (Fin m → Bool)} (hpart : IsRegularPartition m d₁ d₂ V₁ V₂)
    (hfac : HasSubcubeFactor (k + d') V₂) (hsum : d₁ + d₂ = m + k + l) :
    ∃ V₁' V₂', IsRegularPartition (2 * m + l) d₁ (m + d₂ + k + l) V₁' V₂' ∧
      HasSubcubeFactor d' V₂' := by
  classical
  obtain ⟨M, hM⟩ := hasSubcubeFactor_iff_exists_dirMap.mp hfac
  let sub : Finset (Fin m) → Finset (Fin m) := fun S ↦
    if hS : k ≤ S.card then (Finset.exists_subset_card_eq hS).choose else ∅
  let N : (Fin m → Bool) → Finset (Fin m) := fun p ↦ sub (M p)
  have hN_sub : ∀ p ∈ V₂, N p ⊆ M p := fun p hp ↦ by
    have hk : k ≤ (M p).card := by rw [(hM p hp).1]; omega
    dsimp only [N, sub]; rw [dite_eq_left hk]
    exact (Finset.exists_subset_card_eq hk).choose_spec.1
  have hN_card : ∀ p ∈ V₂, (N p).card = k := fun p hp ↦ by
    have hk : k ≤ (M p).card := by rw [(hM p hp).1]; omega
    dsimp only [N, sub]; rw [dite_eq_left hk]
    exact (Finset.exists_subset_card_eq hk).choose_spec.2
  have hM' : ∀ p ∈ V₂, (M p).card = k + d' ∧
      ∀ j ∈ M p, Function.update p j (!p j) ∈ V₂ ∧
        M (Function.update p j (!p j)) = M p ∧ N (Function.update p j (!p j)) = N p := by
    intro p hp
    refine ⟨(hM p hp).1, fun j hj ↦ ?_⟩
    obtain ⟨hqV, hMq⟩ := (hM p hp).2 j hj
    exact ⟨hqV, hMq, congrArg sub hMq⟩
  obtain ⟨hreg', hdir'⟩ := doubling_of_dirMap hpart hsum hN_sub hN_card hM'
  exact ⟨_, _, hreg', hasSubcubeFactor_iff_exists_dirMap.mpr ⟨_, hdir'⟩⟩

/-- **Pure doubling theorem**: if `(V₁, V₂)` is a `(d₁, d₂)`-regular partition of `Q_m` with
`d₁ + d₂ = m + k + l` and `V₂` admits a `k`-subcube factor, then `Q_{2m + l}` admits a
`(d₁, m + d₂ + k + l)`-regular partition. -/
theorem HasRegularPartition.doubling_of_hasSubcubeFactor {m l d₁ d₂ k : ℕ}
    {V₁ V₂ : Set (Fin m → Bool)} (hpart : IsRegularPartition m d₁ d₂ V₁ V₂)
    (hfac : HasSubcubeFactor k V₂) (hsum : d₁ + d₂ = m + k + l) :
    HasRegularPartition (2 * m + l) d₁ (m + d₂ + k + l) := by
  obtain ⟨V₁', V₂', hreg', _⟩ :=
    exists_isRegularPartition_hasSubcubeFactor_doubling (d' := 0) hpart
      (by simpa using hfac) hsum
  exact ⟨V₁', V₂', hreg'⟩

/-- **`0`-subcube doubling**: if `Q_m` admits a `(d₁, d₂)`-regular partition with `d₁ + d₂ = m + l`,
then `Q_{2m + l}` admits a `(d₁, m + d₂ + l)`-regular partition. -/
theorem HasRegularPartition.doubling_zero {m l d₁ d₂ : ℕ}
    (h : HasRegularPartition m d₁ d₂) (hsum : d₁ + d₂ = m + l) :
    HasRegularPartition (2 * m + l) d₁ (m + d₂ + l) := by
  obtain ⟨V₁, V₂, hpart⟩ := h
  simpa using HasRegularPartition.doubling_of_hasSubcubeFactor hpart (hasSubcubeFactor_zero V₂)
    (by omega)

/-- **`1`-factor doubling**: if `Q_m` admits a `(d₁, d₂)`-regular partition with `d₂ + 1 ≤ m` and
`d₁ + d₂ = m + 1 + l`, then `Q_{2m + l}` admits a `(d₁, m + d₂ + 1 + l)`-regular partition. -/
theorem HasRegularPartition.doubling_one_factor {m l d₁ d₂ : ℕ}
    (h : HasRegularPartition m d₁ d₂) (hd₂ : d₂ + 1 ≤ m) (hsum : d₁ + d₂ = m + 1 + l) :
    HasRegularPartition (2 * m + l) d₁ (m + d₂ + 1 + l) := by
  obtain ⟨V₁, V₂, hpart⟩ := h
  exact HasRegularPartition.doubling_of_hasSubcubeFactor hpart
    (hasSubcubeFactor_one_of_isRegularPartition hpart hd₂) hsum

private lemma hasRegularPartition_step_two_pow_sub {t c s : ℕ}
    (hc : c ≤ 2 ^ s) (ht : t ≤ 2 ^ s)
    (h : HasRegularPartition (2 ^ s - c) t (2 ^ s - t)) :
    HasRegularPartition (2 ^ (s + 1) - c) t (2 ^ (s + 1) - t) := by
  have hsum : t + (2 ^ s - t) = (2 ^ s - c) + c := by omega
  have h1 : 2 * (2 ^ s - c) + c = 2 ^ (s + 1) - c := by rw [pow_succ']; omega
  have h2 : (2 ^ s - c) + (2 ^ s - t) + c = 2 ^ (s + 1) - t := by rw [pow_succ']; omega
  simpa only [h1, h2] using h.doubling_zero hsum

private lemma hasRegularPartition_two_pow_sub_ge {t c s₀ s : ℕ}
    (hc : c ≤ 2 ^ s₀) (ht : t ≤ 2 ^ s₀) (hs : s₀ ≤ s)
    (h0 : HasRegularPartition (2 ^ s₀ - c) t (2 ^ s₀ - t)) :
    HasRegularPartition (2 ^ s - c) t (2 ^ s - t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  clear hs
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hk : s₀ ≤ k + s₀ := by omega
    rw [show k + 1 + s₀ = (k + s₀) + 1 by omega]
    exact hasRegularPartition_step_two_pow_sub
      (hc.trans (Nat.pow_le_pow_right (by decide) hk))
      (ht.trans (Nat.pow_le_pow_right (by decide) hk)) ih

/-- **`1`-factor threshold for `Q_{2^s - c}`**: whenever `1 ≤ c ≤ t` and
`max 1 (Nat.clog 2 t) + c - 1 ≤ s`, the hypercube `Q_{2^s - c}` admits a
`(t, 2^s - t)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_one_factor {t c s : ℕ} (hc1 : 1 ≤ c) (hct : c ≤ t)
    (hs : max 1 (Nat.clog 2 t) + c - 1 ≤ s) :
    HasRegularPartition (2 ^ s - c) t (2 ^ s - t) := by
  induction c generalizing s with
  | zero => omega
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · have ht : t ≤ 2 ^ s :=
        (Nat.le_pow_clog (by decide) t).trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact hasRegularPartition_two_pow_sub_one ht
    · have hmax : 1 ≤ max 1 (Nat.clog 2 t) := le_max_left 1 _
      have hprev := ih (s := s - 1) hcpos (by omega) (by omega)
      have ht_prev : t ≤ 2 ^ (s - 1) :=
        (Nat.le_pow_clog (by decide) t).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
      have hdoub := hprev.doubling_one_factor (l := c - 1) (by omega) (by omega)
      simpa only [show 2 * (2 ^ (s - 1) - c) + (c - 1) = 2 ^ s - (c + 1) by omega,
        show (2 ^ (s - 1) - c) + (2 ^ (s - 1) - t) + 1 + (c - 1) = 2 ^ s - t by omega] using hdoub

/-- **General bound for `c ≤ min 2 t`**: whenever `0 < t`, `c ≤ min 2 t`, and
`Nat.clog 2 t + Nat.clog 2 c ≤ s`, the hypercube `Q_{2^s - c}` admits a
`(t, 2^s - t)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_of_le_two {t c s : ℕ} (ht : 0 < t)
    (hc : c ≤ min 2 t) (hs : Nat.clog 2 t + Nat.clog 2 c ≤ s) :
    HasRegularPartition (2 ^ s - c) t (2 ^ s - t) := by
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · have hc1 : c ≤ 1 := le_trans hc (by decide)
    have h1_pow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    interval_cases c
    · simpa using (hasRegularPartition_two_pow_sub_one h1_pow).mono (Nat.sub_le _ _)
    · exact hasRegularPartition_two_pow_sub_one h1_pow
  · have hc2 : c ≤ 2 := le_trans hc (min_le_left _ _)
    have hct : c ≤ t := le_trans hc (min_le_right _ _)
    have ht_pow : t ≤ 2 ^ s :=
      (Nat.le_pow_clog (by decide) t).trans
        (Nat.pow_le_pow_right (by decide) (le_trans (Nat.le_add_right _ _) hs))
    interval_cases c
    · simpa using (hasRegularPartition_two_pow_sub_one ht_pow).mono (Nat.sub_le _ _)
    · exact hasRegularPartition_two_pow_sub_one ht_pow
    · have hclog2 : Nat.clog 2 2 = 1 := by decide
      have hclog_t : 1 ≤ Nat.clog 2 t := hclog2 ▸ Nat.clog_mono_right 2 ht2
      rw [hclog2] at hs
      exact hasRegularPartition_two_pow_sub_one_factor (by decide) hct (by omega)

end Doubling

/-! ### 3. Exact Threshold Constructions for $t \in \{1, 3, 5, 7\}$ -/

section SmallOddThresholds

/-- **Exact `t = 1` threshold**: for every `c ≤ 1` and `s : ℕ`, `Q_{2^s - c}` admits a
`(1, 2^s - 1)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_one_odd_one {c s : ℕ} (hc : c ≤ 1) :
    HasRegularPartition (2 ^ s - c) 1 (2 ^ s - 1) :=
  hasRegularPartition_two_pow_sub_of_le_two (by decide) (by omega)
    (by interval_cases c <;> simp)

/-- **`Q_6` admits a `(3, 5)`-regular partition** by `1`-factor doubling from `Q_3` `(3, 1)`. -/
theorem hasRegularPartition_six_three_five : HasRegularPartition 6 3 5 := by
  simpa using hasRegularPartition_three_three_one.doubling_one_factor (l := 0)
    (by decide) (by decide)

/-- **`Q_6` admits a `(5, 3)`-regular partition** by symmetry from `Q_6` `(3, 5)`. -/
theorem hasRegularPartition_six_five_three : HasRegularPartition 6 5 3 :=
  hasRegularPartition_six_three_five.symm

/-- **Exact `t = 3` threshold**: whenever `c ≤ 3` and `Nat.clog 2 3 + Nat.clog 2 c ≤ s`, the
hypercube `Q_{2^s - c}` admits a `(3, 2^s - 3)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_three {c s : ℕ} (hc : c ≤ 3)
    (hs : Nat.clog 2 3 + Nat.clog 2 c ≤ s) :
    HasRegularPartition (2 ^ s - c) 3 (2 ^ s - 3) := by
  rcases le_or_gt c 2 with hc2 | hc3
  · exact hasRegularPartition_two_pow_sub_of_le_two (by decide) (by omega) hs
  · have : c = 3 := by omega
    subst this
    have : Nat.clog 2 3 = 2 := by decide
    exact hasRegularPartition_two_pow_sub_ge (s₀ := 4) (by decide) (by decide) (by omega) <| by
      simpa using hasRegularPartition_six_three_five.doubling_one_factor (l := 1)
        (by decide) (by decide)

private lemma fin_init_update_castSucc {m : ℕ} (y : Fin (m + 1) → Bool) (i : Fin m) (b : Bool) :
    Fin.init (Function.update y i.castSucc b) = Function.update (Fin.init y) i b := by
  ext j; by_cases hji : j = i <;> simp [Fin.init, hji]

private lemma fin_init_update_last {m : ℕ} (y : Fin (m + 1) → Bool) (b : Bool) :
    Fin.init (Function.update y (Fin.last m) b) = Fin.init y := by
  ext j; simp [Fin.init, (Fin.castSucc_lt_last j).ne]

private lemma isRegularPartition_lift_succ {m d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin m → Bool)}
    (hpart : IsRegularPartition m d₁ d₂ V₁ V₂) :
    IsRegularPartition (m + 1) d₁ d₂
      {y : Fin (m + 1) → Bool | Fin.init y ∈ V₁}
      {y : Fin (m + 1) → Bool | Fin.init y ∈ V₂} := by
  classical
  let V₁L : Set (Fin (m + 1) → Bool) := {y | Fin.init y ∈ V₁}
  let V₂L : Set (Fin (m + 1) → Bool) := {y | Fin.init y ∈ V₂}
  obtain ⟨hdegV₁, hdegV₂⟩ := card_filter_update_eq_of_mem hpart
  have hlift : ∀ (y : Fin (m + 1) → Bool) (B : Set (Fin m → Bool)) (d : ℕ), Fin.init y ∉ B →
      #(Finset.univ.filter fun j : Fin m ↦ Function.update (Fin.init y) j (!(Fin.init y j)) ∈ B) =
        d → ((hypercubeGraph (m + 1)).neighborSet y ∩ {z | Fin.init z ∈ B}).encard = d := by
    intro y B d hnot hcard
    rw [encard_neighborSet_inter_eq_card, ENat.card_eq_coe_fintype_card, Fintype.card_subtype,
      Nat.cast_inj, Finset.card_filter, Fin.sum_univ_castSucc]
    have hlast : Function.update y (Fin.last m) (!y (Fin.last m)) ∉
        ({z : Fin (m + 1) → Bool | Fin.init z ∈ B} : Set _) := by
      simpa [Set.mem_ofPred_eq, fin_init_update_last] using hnot
    simp only [hlast, ↓reduceIte, add_zero, ← hcard, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Set.mem_ofPred_eq, fin_init_update_castSucc]; rfl
  refine ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hpart.1 h1 h2, ?_, ?_, ?_⟩
  · ext y; simpa [V₁L, V₂L] using Set.eq_univ_iff_forall.mp hpart.2.1 (Fin.init y)
  · exact fun y hy₁ ↦ hlift y V₂ d₁ (Set.disjoint_left.mp hpart.1 hy₁) (hdegV₁ _ hy₁)
  · exact fun y hy₂ ↦ hlift y V₁ d₂ (fun h ↦ Set.disjoint_left.mp hpart.1 h hy₂) (hdegV₂ _ hy₂)

private lemma induce_degree_hypercubeGraph {n : ℕ} (S : Set (Fin n → Bool)) [Fintype ↥S]
    [DecidableRel ((hypercubeGraph n).induce S).Adj] [DecidablePred (· ∈ S)] (v : ↥S) :
    ((hypercubeGraph n).induce S).degree v =
      #(Finset.univ.filter fun j : Fin n ↦ Function.update v.1 j (!v.1 j) ∈ S) := by
  let eqv : { j : Fin n // Function.update v.1 j (!v.1 j) ∈ S } ≃
      ↥(((hypercubeGraph n).induce S).neighborSet v) :=
    Equiv.ofBijective
      (fun ⟨j, hj⟩ ↦ ⟨⟨Function.update v.1 j (!v.1 j), hj⟩,
        adj_hypercubeGraph_update v.1 j (Bool.not_ne_self (v.1 j))⟩)
      ⟨fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ by
        have heq : Function.update v.1 i (!v.1 i) = Function.update v.1 j (!v.1 j) :=
          congrArg (fun u : ↥(((hypercubeGraph n).induce S).neighborSet v) ↦ u.1.1) hij
        by_contra hne
        have hne' : i ≠ j := fun h ↦ hne (Subtype.ext h)
        have hval := congrFun heq i
        simp only [Function.update_self, Function.update_of_ne hne'] at hval
        exact Bool.not_ne_self (v.1 i) hval,
       fun ⟨w, hw⟩ ↦ by
        obtain ⟨j, hj_eq⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hw
        exact ⟨⟨j, hj_eq ▸ w.2⟩, Subtype.ext (Subtype.ext hj_eq.symm)⟩⟩
  rw [← _root_.SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr eqv,
    Fintype.card_subtype]

/-- **Slice König `Q_2`-factorization on doubled lifts**: given a `(d₁, d₂)`-regular partition
`(V₁, V₂)` of `Q_m` with `d₂ + 2 ≤ m` and `d₁ + d₂ = m + 2`, lifting to `Q_{m + 1}` and doubling
produces a `(d₁, (m + 1) + d₂ + 1)`-regular partition of `Q_{2(m + 1)}` whose second part admits a
`2`-subcube factor. -/
theorem exists_isRegularPartition_doubling_lift_hasSubcubeFactor_two {m d₁ d₂ : ℕ}
    {V₁ V₂ : Set (Fin m → Bool)} (hpart : IsRegularPartition m d₁ d₂ V₁ V₂)
    (hd₂ : d₂ + 2 ≤ m) (hsum : d₁ + d₂ = m + 2) :
    ∃ V₁' V₂', IsRegularPartition (2 * (m + 1)) d₁ ((m + 1) + d₂ + 1) V₁' V₂' ∧
      HasSubcubeFactor 2 V₂' := by
  classical
  let V₁L : Set (Fin (m + 1) → Bool) := {y | Fin.init y ∈ V₁}
  let V₂L : Set (Fin (m + 1) → Bool) := {y | Fin.init y ∈ V₂}
  have hpartL := isRegularPartition_lift_succ hpart
  obtain ⟨N, hN⟩ := hasSubcubeFactor_iff_exists_dirMap.mp
    (hasSubcubeFactor_one_of_isRegularPartition hpart (by omega))
  let NL : (Fin (m + 1) → Bool) → Finset (Fin (m + 1)) := fun y ↦
    (N (Fin.init y)).map Fin.castSuccEmb
  have hNL_card : ∀ y ∈ V₂L, (NL y).card = 1 := fun y hy ↦ by
    change ((N (Fin.init y)).map Fin.castSuccEmb).card = 1
    rw [Finset.card_map, (hN (Fin.init y) hy).1]
  have hNL_inv : ∀ y ∈ V₂L, (NL y).card = 1 + 0 ∧ ∀ j ∈ NL y, Function.update y j (!y j) ∈ V₂L ∧
      NL (Function.update y j (!y j)) = NL y ∧ NL (Function.update y j (!y j)) = NL y := by
    intro y hy; refine ⟨by simpa using hNL_card y hy, fun j hj ↦ ?_⟩
    simp only [NL, Finset.mem_map, Fin.castSuccEmb_apply] at hj; obtain ⟨i, hiN, rfl⟩ := hj
    have hstep := (hN (Fin.init y) hy).2 i hiN
    have hy' : Function.update y i.castSucc (!y i.castSucc) ∈ V₂L := by
      change Fin.init (Function.update y i.castSucc (!y i.castSucc)) ∈ V₂
      rw [fin_init_update_castSucc]; exact hstep.1
    have heq : NL (Function.update y i.castSucc (!y i.castSucc)) = NL y := by
      simp only [NL, fin_init_update_castSucc]
      exact congrArg (fun s ↦ s.map Fin.castSuccEmb) hstep.2
    exact ⟨hy', heq, heq⟩
  have hNL_last : ∀ y, Fin.last m ∉ NL y := fun y hmem ↦ by
    simp only [NL, Finset.mem_map, Fin.castSuccEmb_apply] at hmem
    obtain ⟨i, _, hi⟩ := hmem; exact (Fin.castSucc_lt_last i).ne hi
  obtain ⟨hreg', _⟩ := doubling_of_dirMap (l := 0) (k := 1) (d' := 0) hpartL (by omega)
    (fun _ _ ↦ Finset.Subset.rfl) hNL_card hNL_inv
  let V₁' := doublingLeft (m := m + 1) (l := 0) NL V₁L V₂L
  let V₂' := doublingRight (m := m + 1) (l := 0) NL V₂L
  let iStar : Fin (2 * (m + 1) + 0) := oddCoord (m := m + 1) (l := 0) (Fin.last m)
  have hV₂'_flip : ∀ x ∈ V₂', Function.update x iStar (!x iStar) ∈ V₂' := by
    rintro x ⟨hy₂, hpar⟩
    have hNL_eq : NL (Function.update (doublingProj x) (Fin.last m)
        (!(doublingProj x (Fin.last m)))) = NL (doublingProj x) := by
      simp only [NL, fin_init_update_last]
    refine ⟨?_, (doublingParity_update_odd_of_eq_of_notMem hNL_eq
      (hNL_last (doublingProj x))).trans hpar⟩
    change Fin.init (doublingProj (Function.update x iStar (!x iStar))) ∈ V₂
    rw [doublingProj_update_odd, fin_init_update_last]; exact hy₂
  let S : Set (Fin (2 * (m + 1) + 0) → Bool) := {x | x ∈ V₂' ∧ x iStar = false}
  have hbip : ((hypercubeGraph (2 * (m + 1) + 0)).induce S).IsBipartite :=
    IsBipartite.induce (isBipartite_hypercubeGraph _) S
  have hregS : ((hypercubeGraph (2 * (m + 1) + 0)).induce S).IsRegularOfDegree (m - d₂ - 1) := by
    intro v; rw [induce_degree_hypercubeGraph]
    have hv2' : v.1 ∈ V₂' := v.2.1
    have hvi : v.1 iStar = false := v.2.2
    have hpart_dim := card_filter_update_compl_add hreg'.1 hreg'.2.1 v.1
    have hV₁'_card : #(Finset.univ.filter fun j : Fin (2 * (m + 1) + 0) ↦
        Function.update v.1 j (!v.1 j) ∈ V₁') = (m + 1) + d₂ + 1 + 0 :=
      (card_filter_update_eq_of_mem hreg').2 v.1 hv2'
    have hins : (Finset.univ.filter fun j : Fin (2 * (m + 1) + 0) ↦
          Function.update v.1 j (!v.1 j) ∈ V₂') =
        insert iStar (Finset.univ.filter fun j : Fin (2 * (m + 1) + 0) ↦
          Function.update v.1 j (!v.1 j) ∈ S) := by
      ext j; by_cases hji : j = iStar
      · subst hji; have hflip := hV₂'_flip v.1 hv2'; simp only [hvi, Bool.not_false] at hflip
        simp [S, hflip, hvi]
      · simp [S, hji, Ne.symm hji, hvi]
    have hni : iStar ∉ Finset.univ.filter fun j : Fin (2 * (m + 1) + 0) ↦
        Function.update v.1 j (!v.1 j) ∈ S := by simp [S, hvi]
    rw [hins, Finset.card_insert_of_notMem hni, hV₁'_card] at hpart_dim; omega
  obtain ⟨μ, hμ⟩ := exists_isOneFactor_of_isBipartite_isRegularOfDegree hbip hregS (by omega)
  obtain ⟨NS, hNS⟩ := hasSubcubeFactor_iff_exists_dirMap.mp (IsOneFactor.hasSubcubeFactor_one hμ)
  let projS : (Fin (2 * (m + 1) + 0) → Bool) → (Fin (2 * (m + 1) + 0) → Bool) := fun x ↦
    if x iStar = false then x else Function.update x iStar false
  let N₂ : (Fin (2 * (m + 1) + 0) → Bool) → Finset (Fin (2 * (m + 1) + 0)) := fun x ↦
    insert iStar (NS (projS x))
  have hprojS : ∀ x ∈ V₂', projS x ∈ S := fun x hx ↦ by
    by_cases hxi : x iStar = false
    · have hS : x ∈ S := ⟨hx, hxi⟩; simpa [projS, hxi] using hS
    · have hxt : x iStar = true := Bool.eq_true_of_not_eq_false hxi
      have hS : Function.update x iStar false ∈ S := ⟨by simpa [hxt] using hV₂'_flip x hx, by simp⟩
      simpa [projS, hxi] using hS
  have hNS_ne : ∀ y ∈ S, iStar ∉ NS y := fun y hy hmem ↦ by
    have hfalse : (Function.update y iStar (!y iStar)) iStar = false :=
      ((hNS y hy).2 iStar hmem).1.2
    simp [hy.2] at hfalse
  have hN₂ : ∀ x ∈ V₂', (N₂ x).card = 2 ∧
      ∀ i ∈ N₂ x, Function.update x i (!x i) ∈ V₂' ∧ N₂ (Function.update x i (!x i)) = N₂ x := by
    intro x hx; have hpx := hprojS x hx
    refine ⟨by rw [Finset.card_insert_of_notMem (hNS_ne _ hpx), (hNS _ hpx).1], fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · have hproj_eq : projS (Function.update x iStar (!x iStar)) = projS x := by
        ext r; by_cases hri : r = iStar <;> cases hxi : x iStar <;> simp [projS, hri, hxi]
      exact ⟨hV₂'_flip x hx, by simp [N₂, hproj_eq]⟩
    · have hne : i ≠ iStar := fun h ↦ hNS_ne _ hpx (h ▸ hiS)
      have hproj_up : projS (Function.update x i (!x i)) =
          Function.update (projS x) i (!projS x i) := by
        ext r; by_cases hri : r = iStar <;> by_cases hrj : r = i <;> cases hxi : x iStar <;>
          simp [projS, hri, hrj, hxi, hne, hne.symm]
      have hstep := (hNS (projS x) hpx).2 i hiS; rw [← hproj_up] at hstep
      have hx'_in : Function.update x i (!x i) ∈ V₂' := by
        by_cases hxi : Function.update x i (!x i) iStar = false
        · have hpeq : projS (Function.update x i (!x i)) = Function.update x i (!x i) := by
            simp [projS, hxi]
          exact (hpeq ▸ hstep.1).1
        · have hback : Function.update (projS (Function.update x i (!x i))) iStar
              (!(projS (Function.update x i (!x i))) iStar) = Function.update x i (!x i) := by
            ext r; by_cases hri : r = iStar <;> simp [projS, hxi, hri]
          exact hback ▸ hV₂'_flip _ hstep.1.1
      exact ⟨hx'_in, by simp only [N₂, hstep.2]⟩
  exact ⟨V₁', V₂', by simpa only [Nat.add_zero] using hreg',
    hasSubcubeFactor_iff_exists_dirMap.mpr ⟨N₂, by simpa only [Nat.add_zero] using hN₂⟩⟩

/-- **`Q_{28}` admits a `(5, 27)`-regular partition** by slice `Q_2`-factor doubling from `Q_6`
`(5, 3)`. -/
theorem hasRegularPartition_twentyeight_five_twentyseven : HasRegularPartition 28 5 27 := by
  obtain ⟨V₁, V₂, hpart, hfac⟩ := exists_isRegularPartition_doubling_lift_hasSubcubeFactor_two
    hasRegularPartition_six_five_three.choose_spec.choose_spec (by decide) (by decide)
  exact HasRegularPartition.doubling_of_hasSubcubeFactor hpart hfac (l := 0) (by decide)

/-- **`Q_{59}` admits a `(5, 59)`-regular partition** by `1`-factor doubling from `Q_{28}`
`(5, 27)`. -/
theorem hasRegularPartition_fiftynine_five_fiftynine : HasRegularPartition 59 5 59 :=
  hasRegularPartition_twentyeight_five_twentyseven.doubling_one_factor (l := 3)
    (by decide) (by decide)

private lemma clog_two_small :
    Nat.clog 2 3 = 2 ∧ Nat.clog 2 4 = 2 ∧ Nat.clog 2 5 = 3 ∧ Nat.clog 2 7 = 3 := by decide

/-- **Exact `t = 5` threshold**: whenever `c ≤ 5` and `Nat.clog 2 5 + Nat.clog 2 c ≤ s`, the
hypercube `Q_{2^s - c}` admits a `(5, 2^s - 5)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_five {c s : ℕ} (hc : c ≤ 5)
    (hs : Nat.clog 2 5 + Nat.clog 2 c ≤ s) :
    HasRegularPartition (2 ^ s - c) 5 (2 ^ s - 5) := by
  rcases le_or_gt c 2 with hc2 | hc3
  · exact hasRegularPartition_two_pow_sub_of_le_two (by decide) (by omega) hs
  · rcases clog_two_small with ⟨h3, h4, h5, _⟩
    rw [h5] at hs
    interval_cases c
    · rw [h3] at hs; exact hasRegularPartition_two_pow_sub_ge (s₀ := 5) (by decide) (by decide)
        (by omega) (hasRegularPartition_twentyeight_five_twentyseven.mono (by decide))
    · rw [h4] at hs; exact hasRegularPartition_two_pow_sub_ge (s₀ := 5) (by decide) (by decide)
        (by omega) hasRegularPartition_twentyeight_five_twentyseven
    · rw [h5] at hs; exact hasRegularPartition_two_pow_sub_ge (s₀ := 6) (by decide) (by decide)
        (by omega) hasRegularPartition_fiftynine_five_fiftynine

private def alphaPow : Fin 7 → Fin 8
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 6 | 5 => 7 | 6 => 5

private def gf8Syn (x : Fin 7 → Bool) : Fin 8 :=
  (if x 0 then 1 else 0) ^^^ (if x 1 then 2 else 0) ^^^ (if x 2 then 4 else 0) ^^^
    (if x 3 then 3 else 0) ^^^ (if x 4 then 6 else 0) ^^^ (if x 5 then 7 else 0) ^^^
    (if x 6 then 5 else 0)

private lemma fin8_xor_assoc (a b c : Fin 8) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  fin_cases a <;> revert b c <;> decide

private lemma fin8_xor_left_comm (a b c : Fin 8) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  fin_cases a <;> revert b c <;> decide

private lemma fin8_xor_zero (a : Fin 8) : a ^^^ 0 = a := by revert a; decide

private lemma fin8_xor_eq_zero (a b : Fin 8) : a ^^^ b = 0 ↔ a = b := by revert a b; decide

private lemma fin8_xor_if (b : Bool) (c : Fin 8) :
    (if b = false then c else 0) = c ^^^ (if b = true then c else 0) := by
  cases b <;> revert c <;> decide

private lemma gf8Syn_update (x : Fin 7 → Bool) (i : Fin 7) :
    gf8Syn (Function.update x i (!x i)) = alphaPow i ^^^ gf8Syn x := by
  fin_cases i <;>
  · simp only [gf8Syn, alphaPow, Function.update_apply, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Bool.not_eq_true']
    rw [fin8_xor_if]
    simp only [fin8_xor_assoc]
    repeat (first
      | rw [fin8_xor_left_comm _ 2] | rw [fin8_xor_left_comm _ 4]
      | rw [fin8_xor_left_comm _ 3] | rw [fin8_xor_left_comm _ 6]
      | rw [fin8_xor_left_comm _ 7] | rw [fin8_xor_left_comm _ 5])

private def fanoDir (k : Fin 7) : Finset (Fin 7) := {k, k + 1, k + 3}

private def fanoBase (k : Fin 7) (b : Bool) : Fin 7 → Bool := fun i ↦ if i - k = 6 then b else !b

private noncomputable def fanoCube (k : Fin 7) (b : Bool) : Subcube (Fin 7) :=
  Subcube.ofVertexFinset (fanoBase k b) (fanoDir k)

private def fanoVert (k : Fin 7) (b c₀ c₁ c₃ : Bool) : Fin 7 → Bool :=
  fun i ↦ if i = k then c₀ else if i = k + 1 then c₁ else if i = k + 3 then c₃ else fanoBase k b i

private def fanoSliceCheck (x : Fin 7 → Bool) (k : Fin 7) (b : Bool) : Bool :=
  (x (k + 2) == !b) && (x (k + 4) == !b) && (x (k + 5) == !b) && (x (k + 6) == b)

private def bits7 (n : Fin 128) : Fin 7 → Bool
  | 0 => decide (n.1 % 2 = 1) | 1 => decide ((n.1 / 2) % 2 = 1)
  | 2 => decide ((n.1 / 4) % 2 = 1) | 3 => decide ((n.1 / 8) % 2 = 1)
  | 4 => decide ((n.1 / 16) % 2 = 1) | 5 => decide ((n.1 / 32) % 2 = 1)
  | 6 => decide ((n.1 / 64) % 2 = 1)

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private lemma b2n_true : b2n true = 1 := rfl

private lemma b2n_false : b2n false = 0 := rfl

private def enc7 (x : Fin 7 → Bool) : Fin 128 :=
  ⟨b2n (x 0) + 2 * b2n (x 1) + 4 * b2n (x 2) + 8 * b2n (x 3) +
    16 * b2n (x 4) + 32 * b2n (x 5) + 64 * b2n (x 6), by
      have h : ∀ b, b2n b ≤ 1 := fun b ↦ by cases b <;> decide
      have := h (x 0); have := h (x 1); have := h (x 2); have := h (x 3)
      have := h (x 4); have := h (x 5); have := h (x 6); omega⟩

private lemma bits7_enc7 (x : Fin 7 → Bool) : bits7 (enc7 x) = x := by
  have h : ∀ b, b2n b ≤ 1 := fun b ↦ by cases b <;> decide
  have := h (x 0); have := h (x 1); have := h (x 2); have := h (x 3)
  have := h (x 4); have := h (x 5); have := h (x 6)
  ext i; rcases i with ⟨i, hi⟩; interval_cases i
  · change bits7 (enc7 x) 0 = x 0; cases hx : x 0 <;> simp only [bits7, enc7, hx, b2n_true,
      b2n_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  · change bits7 (enc7 x) 1 = x 1; cases hx : x 1 <;> simp only [bits7, enc7, hx, b2n_true,
      b2n_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  · change bits7 (enc7 x) 2 = x 2; cases hx : x 2 <;> simp only [bits7, enc7, hx, b2n_true,
      b2n_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  · change bits7 (enc7 x) 3 = x 3; cases hx : x 3 <;> simp only [bits7, enc7, hx, b2n_true,
      b2n_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  · change bits7 (enc7 x) 4 = x 4; cases hx : x 4 <;> simp only [bits7, enc7, hx, b2n_true,
      b2n_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  · change bits7 (enc7 x) 5 = x 5; cases hx : x 5 <;> simp only [bits7, enc7, hx, b2n_true,
      b2n_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  · change bits7 (enc7 x) 6 = x 6; cases hx : x 6 <;> simp only [bits7, enc7, hx, b2n_true,
      b2n_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

private lemma notMem_fanoDir_iff (i k : Fin 7) :
    i ∉ fanoDir k ↔ i - k ≠ 0 ∧ i - k ≠ 1 ∧ i - k ≠ 3 := by fin_cases k <;> fin_cases i <;> decide

private lemma fanoDisj_check : ∀ k₁ k₂ : Fin 7, ∀ b₁ b₂ : Bool, (k₁, b₁) ≠ (k₂, b₂) →
    ∃ i : Fin 7, (i - k₁ ≠ 0 ∧ i - k₁ ≠ 1 ∧ i - k₁ ≠ 3) ∧
      (i - k₂ ≠ 0 ∧ i - k₂ ≠ 1 ∧ i - k₂ ≠ 3) ∧ fanoBase k₁ b₁ i ≠ fanoBase k₂ b₂ i := by decide

private lemma fanoVert_nz :
    ∀ k : Fin 7, ∀ b c₀ c₁ c₃ : Bool, gf8Syn (fanoVert k b c₀ c₁ c₃) ≠ 0 := by decide

private lemma fanoSlice_cov : ∀ n : Fin 128, gf8Syn (bits7 n) ≠ 0 →
    ∃ k : Fin 7, ∃ b : Bool, fanoSliceCheck (bits7 n) k b = true := by decide

/-- **`Q_7` admits a `(7, 1)`-regular partition with a `3`-subcube factor** via the `[7, 4, 3]`
Hamming code and a cyclic Fano `Q_3`-factor on its complement. -/
theorem exists_isRegularPartition_seven_seven_one_hasSubcubeFactor_three :
    ∃ V₁ V₂, IsRegularPartition 7 7 1 V₁ V₂ ∧ HasSubcubeFactor 3 V₂ := by
  classical
  let V₁ : Set (Fin 7 → Bool) := {x | gf8Syn x = 0}
  let V₂ : Set (Fin 7 → Bool) := {x | gf8Syn x ≠ 0}
  have halpha_nz : ∀ i : Fin 7, alphaPow i ≠ 0 := by decide
  have halpha_inj : Function.Injective alphaPow := by decide
  have halpha_surj : ∀ v : Fin 8, v ≠ 0 → ∃ i : Fin 7, alphaPow i = v := by decide
  have hreg : IsRegularPartition 7 7 1 V₁ V₂ := by
    refine ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1, ?_, ?_, ?_⟩
    · ext x; simp [V₁, V₂, em]
    · intro x hx₁
      rw [encard_neighborSet_inter_eq_card, ENat.card_eq_coe_fintype_card, Fintype.card_subtype,
        Nat.cast_inj]
      have hall : (Finset.univ.filter fun i : Fin 7 ↦ Function.update x i (!x i) ∈ V₂) =
          Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        dsimp only [V₂]; rw [Set.mem_ofPred_eq, gf8Syn_update, hx₁, fin8_xor_zero]
        exact halpha_nz i
      rw [hall, Finset.card_univ, Fintype.card_fin]
    · intro x hx₂
      rw [encard_neighborSet_inter_eq_card, ENat.card_eq_coe_fintype_card, Fintype.card_subtype,
        Nat.cast_inj]
      obtain ⟨i₀, hi₀⟩ := halpha_surj (gf8Syn x) hx₂
      have huniq : (Finset.univ.filter fun i : Fin 7 ↦ Function.update x i (!x i) ∈ V₁) = {i₀} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, V₁,
          Set.mem_ofPred_eq, gf8Syn_update, fin8_xor_eq_zero, ← hi₀]; exact halpha_inj.eq_iff
      rw [huniq, Finset.card_singleton]
  have hdim : ∀ k : Fin 7, (fanoDir k).card = 3 := by decide
  have hslice_ok : ∀ (x : Fin 7 → Bool) (k : Fin 7) (b : Bool),
      fanoSliceCheck x k b = true → ∀ i : Fin 7, i ∉ fanoDir k → x i = fanoBase k b i := by
    intro x k b hs i hni
    simp only [fanoSliceCheck, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ⟨⟨⟨hb2, hb4⟩, hb5⟩, hb6⟩
    have h7 : ∀ a c : Fin 7, (a - c ≠ 0 ∧ a - c ≠ 1 ∧ a - c ≠ 3) →
        a = c + 2 ∨ a = c + 4 ∨ a = c + 5 ∨ a = c + 6 := by decide
    rcases h7 i k ((notMem_fanoDir_iff i k).mp hni) with rfl | rfl | rfl | rfl <;>
      simp [fanoBase, hb2, hb4, hb5, hb6]
  refine ⟨V₁, V₂, hreg, Set.range (fun p : Fin 7 × Bool ↦ fanoCube p.1 p.2), ?_, ?_, ?_⟩
  · rintro _ ⟨⟨k₁, b₁⟩, rfl⟩ _ ⟨⟨k₂, b₂⟩, rfl⟩ hne
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hx₁ hx₂
    have hp : (k₁, b₁) ≠ (k₂, b₂) := fun h ↦ by
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hne rfl
    obtain ⟨i, hi₁, hi₂, hdiff⟩ := fanoDisj_check k₁ k₂ b₁ b₂ hp
    rw [fanoCube, Subcube.mem_verts_ofVertexFinset_iff] at hx₁ hx₂
    exact hdiff ((hx₁ i ((notMem_fanoDir_iff i k₁).mpr hi₁)).symm.trans
      (hx₂ i ((notMem_fanoDir_iff i k₂).mpr hi₂)))
  · ext x; simp only [Set.mem_iUnion, Set.mem_range, Prod.exists, V₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨k, b, rfl⟩, hxb⟩
      rw [fanoCube, Subcube.mem_verts_ofVertexFinset_iff] at hxb
      have heq : x = fanoVert k b (x k) (x (k + 1)) (x (k + 3)) := by
        ext i; by_cases h0 : i = k
        · subst h0; simp [fanoVert]
        · by_cases h1 : i = k + 1
          · subst h1; simp [fanoVert, h0]
          · by_cases h3 : i = k + 3
            · subst h3; simp [fanoVert, h0, h1]
            · simp [fanoVert, h0, h1, h3, hxb i (by simp [fanoDir, h0, h1, h3])]
      exact heq ▸ fanoVert_nz k b (x k) (x (k + 1)) (x (k + 3))
    · intro hnz; have hnz' : gf8Syn (bits7 (enc7 x)) ≠ 0 := by rwa [bits7_enc7]
      obtain ⟨k, b, hchk⟩ := fanoSlice_cov (enc7 x) hnz'; rw [bits7_enc7] at hchk
      exact ⟨fanoCube k b, ⟨k, b, rfl⟩,
        by rw [fanoCube, Subcube.mem_verts_ofVertexFinset_iff]; exact hslice_ok x k b hchk⟩
  · rintro _ ⟨p, rfl⟩; dsimp only; rw [fanoCube, Subcube.dim_ofVertexFinset]; exact hdim p.1

/-- **`Q_{28}` admits a `(7, 25)`-regular partition** by `Q_2`-factor doubling from `Q_{14}`
`(7, 9)`. -/
theorem hasRegularPartition_twentyeight_seven_twentyfive : HasRegularPartition 28 7 25 := by
  obtain ⟨V₁, V₂, hpart, hfac⟩ := exists_isRegularPartition_seven_seven_one_hasSubcubeFactor_three
  obtain ⟨V₁', V₂', hpart', hfac'⟩ := exists_isRegularPartition_hasSubcubeFactor_doubling
    (k := 1) (d' := 2) (l := 0) hpart hfac (by decide)
  exact HasRegularPartition.doubling_of_hasSubcubeFactor hpart' hfac' (l := 0) (by decide)

/-- **`Q_{59}` admits a `(7, 57)`-regular partition** by `1`-factor doubling from `Q_{28}`
`(7, 25)`. -/
theorem hasRegularPartition_fiftynine_seven_fiftyseven : HasRegularPartition 59 7 57 :=
  hasRegularPartition_twentyeight_seven_twentyfive.doubling_one_factor (l := 3)
    (by decide) (by decide)

/-- **Exact `t = 7` threshold (`c ≤ 5`)**: whenever `c ≤ 5` and `Nat.clog 2 7 + Nat.clog 2 c ≤ s`,
the hypercube `Q_{2^s - c}` admits a `(7, 2^s - 7)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_seven_of_le_five {c s : ℕ} (hc : c ≤ 5)
    (hs : Nat.clog 2 7 + Nat.clog 2 c ≤ s) :
    HasRegularPartition (2 ^ s - c) 7 (2 ^ s - 7) := by
  rcases le_or_gt c 2 with hc2 | hc3
  · exact hasRegularPartition_two_pow_sub_of_le_two (by decide) (by omega) hs
  · rcases clog_two_small with ⟨h3, h4, h5, h7⟩
    rw [h7] at hs
    interval_cases c
    · rw [h3] at hs; exact hasRegularPartition_two_pow_sub_ge (s₀ := 5) (by decide) (by decide)
        (by omega) (hasRegularPartition_twentyeight_seven_twentyfive.mono (by decide))
    · rw [h4] at hs; exact hasRegularPartition_two_pow_sub_ge (s₀ := 5) (by decide) (by decide)
        (by omega) hasRegularPartition_twentyeight_seven_twentyfive
    · rw [h5] at hs; exact hasRegularPartition_two_pow_sub_ge (s₀ := 6) (by decide) (by decide)
        (by omega) hasRegularPartition_fiftynine_seven_fiftyseven

/-- **Exact `t = 7` threshold (`c = 6`)**: for every `s ≥ 7`, `Q_{2^s - 6}` admits a
`(7, 2^s - 7)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_seven_six {s : ℕ} (hs : 7 ≤ s) :
    HasRegularPartition (2 ^ s - 6) 7 (2 ^ s - 7) :=
  hasRegularPartition_two_pow_sub_ge (s₀ := 7) (by decide) (by decide) hs <| by
    simpa using hasRegularPartition_fiftynine_seven_fiftyseven.doubling_one_factor (l := 4)
      (by decide) (by decide)

/-- **Exact `t = 7` threshold (`c = 7`)**: for every `s ≥ 8`, `Q_{2^s - 7}` admits a
`(7, 2^s - 7)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_seven_self {s : ℕ} (hs : 8 ≤ s) :
    HasRegularPartition (2 ^ s - 7) 7 (2 ^ s - 7) :=
  hasRegularPartition_two_pow_sub_ge (s₀ := 8) (by decide) (by decide) hs <| by
    have h122 : HasRegularPartition 122 7 121 :=
      hasRegularPartition_fiftynine_seven_fiftyseven.doubling_one_factor (l := 4)
        (by decide) (by decide)
    simpa using h122.doubling_one_factor (l := 5) (by decide) (by decide)

/-- **Exact `t = 7` thresholds**: covers all `c ≤ 5` from `Nat.clog 2 7 + Nat.clog 2 c ≤ s`,
`c = 6` from `7 ≤ s`, and `c = 7` from `8 ≤ s`. -/
theorem hasRegularPartition_two_pow_sub_seven :
    (∀ {c s : ℕ}, c ≤ 5 → Nat.clog 2 7 + Nat.clog 2 c ≤ s →
      HasRegularPartition (2 ^ s - c) 7 (2 ^ s - 7)) ∧
    (∀ {s : ℕ}, 7 ≤ s → HasRegularPartition (2 ^ s - 6) 7 (2 ^ s - 7)) ∧
    (∀ {s : ℕ}, 8 ≤ s → HasRegularPartition (2 ^ s - 7) 7 (2 ^ s - 7)) :=
  ⟨hasRegularPartition_two_pow_sub_seven_of_le_five, hasRegularPartition_two_pow_sub_seven_six,
    hasRegularPartition_two_pow_sub_seven_self⟩

end SmallOddThresholds

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- **Positive `1`-subcube factor witness on `Q_3` `(3, 1)`**: the complement of the antipodal pair
`{000, 111}` in `Q_3` admits a `1`-subcube factor. -/
theorem hasSubcubeFactor_three_three_one :
    HasSubcubeFactor 1 ({fun _ : Fin 3 ↦ false, fun _ ↦ true}ᶜ) :=
  hasSubcubeFactor_one_of_isRegularPartition isRegularPartition_three_three_one (by decide)

/-- **Sharpness witness for the subcube-factor invariance hypothesis**: on the `(3, 1)`-regular
partition `(V₁, V₂)` of `Q_3`, there exists a map `Nbad : (Fin 3 → Bool) → Finset (Fin 3)`
assigning to every `p ∈ V₂` a single direction `i ∈ Nbad p` whose flip stays in `V₂`, yet failing
the closedness condition `Nbad (update p i (!p i)) = Nbad p`, and under the doubling formula
`(doublingLeft Nbad V₁ V₂, doublingRight Nbad V₂)` fails to be a `(3, 5)`-regular partition of
`Q_6`. -/
theorem not_isRegularPartition_doubling_cyclic_three_one :
    let V₁ : Set (Fin 3 → Bool) := {fun _ ↦ false, fun _ ↦ true}
    let V₂ : Set (Fin 3 → Bool) := V₁ᶜ
    ∃ Nbad : (Fin 3 → Bool) → Finset (Fin 3),
      (∀ p ∈ V₂, (Nbad p).card = 1 ∧ ∀ i ∈ Nbad p, Function.update p i (!p i) ∈ V₂) ∧
      ¬ IsRegularPartition 6 3 5
        (doublingLeft (l := 0) Nbad V₁ V₂) (doublingRight (l := 0) Nbad V₂) := by
  intro V₁ V₂
  let Nbad : (Fin 3 → Bool) → Finset (Fin 3) := fun p ↦
    if p 0 = true ∧ p 1 = false ∧ p 2 = false then {1}
    else if p 0 = true ∧ p 1 = true ∧ p 2 = false then {0}
    else if p 0 = false ∧ p 1 = true ∧ p 2 = false then {2}
    else if p 0 = false ∧ p 1 = true ∧ p 2 = true then {1}
    else if p 0 = false ∧ p 1 = false ∧ p 2 = true then {0}
    else {2}
  refine ⟨Nbad, ?_, ?_⟩
  · have hok : ∀ p : Fin 3 → Bool, p ≠ (fun _ ↦ false) → p ≠ (fun _ ↦ true) →
        (Nbad p).card = 1 ∧ ∀ i ∈ Nbad p,
          Function.update p i (!p i) ≠ (fun _ ↦ false) ∧
          Function.update p i (!p i) ≠ (fun _ ↦ true) := by decide
    intro p hp
    have hp' : p ≠ (fun _ ↦ false) ∧ p ≠ (fun _ ↦ true) := by simpa [V₂, V₁] using hp
    simpa [V₂, V₁] using hok p hp'.1 hp'.2
  · intro hreg
    let x0 : Fin 6 → Bool := ![false, false, true, false, false, true]
    have hx0_V₂ : doublingProj (m := 3) (l := 0) x0 ∈ V₂ := by
      have hne : doublingProj (m := 3) (l := 0) x0 ≠ (fun _ ↦ false) ∧
          doublingProj (m := 3) (l := 0) x0 ≠ (fun _ ↦ true) := by decide
      simpa [V₂, V₁] using hne
    have hx0_par : doublingParity (m := 3) (l := 0) Nbad x0 = true := by decide
    have henc := hreg.2.2.1 x0 (Or.inr ⟨hx0_V₂, hx0_par⟩)
    have hpred : (fun i : Fin 6 ↦ Function.update x0 i (!x0 i) ∈ doublingRight (l := 0) Nbad V₂) =
        fun i : Fin 6 ↦
          (doublingProj (m := 3) (l := 0) (Function.update x0 i (!x0 i)) ≠ (fun _ ↦ false) ∧
           doublingProj (m := 3) (l := 0) (Function.update x0 i (!x0 i)) ≠ (fun _ ↦ true)) ∧
          doublingParity (m := 3) (l := 0) Nbad (Function.update x0 i (!x0 i)) = false := by
      ext i; simp [doublingRight, V₂, V₁]
    rw [encard_neighborSet_inter_eq_card, hpred, ENat.card_eq_coe_fintype_card,
      Fintype.card_subtype, Nat.cast_inj] at henc
    have hdeg_one : #(Finset.univ.filter fun i : Fin 6 ↦
        (doublingProj (m := 3) (l := 0) (Function.update x0 i (!x0 i)) ≠ (fun _ ↦ false) ∧
         doublingProj (m := 3) (l := 0) (Function.update x0 i (!x0 i)) ≠ (fun _ ↦ true)) ∧
        doublingParity (m := 3) (l := 0) Nbad (Function.update x0 i (!x0 i)) = false) = 1 := by
      decide
    omega

end Witnesses

end PaperLib.SimpleGraph
