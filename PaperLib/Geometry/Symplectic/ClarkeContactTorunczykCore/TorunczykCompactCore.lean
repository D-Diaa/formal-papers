module

public import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.BingShrinkingCore
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DisjointMaps

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compact Core of Toruńczyk's Hilbert-Cube Characterization

This module develops the compact $Z$-set, controlled absolute-retract extension,
Baire-category $Z$-embedding approximation, and projection-shrinking infrastructure underlying
Toruńczyk's characterization of the Hilbert cube $Q = [0, 1]^{\mathbb{N}}$.

A closed subset $A$ of a pseudo-metric space $X$ is a *$Z$-set* (`IsZSet A`) if for every
$\varepsilon > 0$ there is a continuous self-map $f \colon X \to X$ moving every point by less
than $\varepsilon$ whose image is disjoint from $A$. A continuous map $f \colon K \to X$ is a
*$Z$-map* (`IsZMap f`) if its range is a $Z$-set.

All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.IsZSet`: closed subsets avoidable by
  arbitrarily small continuous self-maps.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.IsZMap`: continuous maps whose image is a
  $Z$-set.

## Main results

* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.IsZSet.isNowhereDense`,
  `IsZSet.subset_of_isClosed`, `IsZSet.union`, `isZSet_biUnion`, `IsZSet.of_homeomorph`,
  `isZSet_congr`, `isZSet_prod_right_of_isZSet`, `isZSet_univ_prod_singleton_hilbertCube`,
  `isZSet_of_frequently_coord_ne`:
  structural properties of $Z$-sets.
* `PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.exists_controlled_extension_of_compact_ar`:
  controlled continuous extension from closed subsets into a compact metric absolute retract.
* `exists_disjoint_maps_from_compact_of_ar_disjointMaps`,
  `exists_disjoint_selfMaps_of_ar_disjointMaps`,
  `exists_pairwise_disjoint_approx_of_ar_disjointMaps`:
  disjoint approximation of maps from compact metrizable domains and finite families.
* `exists_zEmbedding_approx_of_ar_disjointMaps`, `exists_zSet_approx_of_ar_disjointMaps`:
  Toruńczyk's $Z$-embedding and $Z$-map approximation theorems for compact metric absolute
  retracts with the disjoint-maps property.
* `isNearHomeomorph_fst_iff_isBingShrinkable_fst`,
  `nonempty_homeomorph_prod_hilbertCube_of_isBingShrinkable_fst`,
  `nonempty_homeomorph_hilbertCube_of_isBingShrinkable_fst`,
  `hasTorunczykDisjointMapsProperty_of_isBingShrinkable_fst`:
  projection-shrinking reduction linking Bing's shrinking criterion to $Q$-stability.
* `isZSet_singleton_hilbertCube`, `not_isZSet_univ_Icc`, `not_isZSet_midpoint_Icc`,
  `exists_embedding_approx_hilbertCube`:
  concrete non-degenerate witnesses and sharpness results.

## References

* H. Toruńczyk, *On CE-images of the Hilbert cube and characterization of $Q$-manifolds*,
  Fund. Math. 106 (1980), 31–40.
* J. van Mill, *Infinite-Dimensional Topology: Prerequisites and Introduction*,
  North-Holland Mathematical Library 43, Elsevier (1989).
-/

public section

universe u v w

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

open Filter Topology

section ZSetBasics

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset $A$ of a pseudo-metric space $X$ is a *$Z$-set* if it is closed and for every
$\varepsilon > 0$ there is a continuous map $f \colon X \to X$ with $\mathrm{dist}(f(x), x) <
\varepsilon$
for all $x \in X$ and $\mathrm{range}(f) \cap A = \emptyset$. -/
def IsZSet (A : Set X) : Prop :=
  IsClosed A ∧
    ∀ ε : ℝ, 0 < ε → ∃ f : X → X,
      Continuous f ∧ (∀ x : X, dist (f x) x < ε) ∧ Disjoint (Set.range f) A

/-- Definitional unfolding of `IsZSet`. -/
lemma isZSet_def (A : Set X) :
    IsZSet A =
      (IsClosed A ∧
        ∀ ε : ℝ, 0 < ε → ∃ f : X → X,
          Continuous f ∧ (∀ x : X, dist (f x) x < ε) ∧ Disjoint (Set.range f) A) := by
  rfl

/-- Characterization of `IsZSet`. -/
lemma isZSet_iff {A : Set X} :
    IsZSet A ↔
      IsClosed A ∧
        ∀ ε : ℝ, 0 < ε → ∃ f : X → X,
          Continuous f ∧ (∀ x : X, dist (f x) x < ε) ∧ Disjoint (Set.range f) A := by
  exact Iff.rfl

/-- A $Z$-set is closed. -/
theorem IsZSet.isClosed {A : Set X} (hA : IsZSet A) : IsClosed A :=
  hA.1

/-- For every $\varepsilon > 0$, a $Z$-set can be missed by a continuous $\varepsilon$-close
self-map. -/
theorem IsZSet.exists_approx {A : Set X} (hA : IsZSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X → X, Continuous f ∧ (∀ x : X, dist (f x) x < ε) ∧ Disjoint (Set.range f) A :=
  hA.2 ε hε

/-- A map $f \colon K \to X$ is a *$Z$-map* if it is continuous and its range is a $Z$-set. -/
def IsZMap {K : Type v} [TopologicalSpace K] (f : K → X) : Prop :=
  Continuous f ∧ IsZSet (Set.range f)

/-- Characterization of `IsZMap`. -/
lemma isZMap_iff {K : Type v} [TopologicalSpace K] {f : K → X} :
    IsZMap f ↔ Continuous f ∧ IsZSet (Set.range f) := by
  exact Iff.rfl

/-- A $Z$-map is continuous. -/
theorem IsZMap.continuous {K : Type v} [TopologicalSpace K] {f : K → X} (hf : IsZMap f) :
    Continuous f :=
  hf.1

/-- The range of a $Z$-map is a $Z$-set. -/
theorem IsZMap.isZSet_range {K : Type v} [TopologicalSpace K] {f : K → X} (hf : IsZMap f) :
    IsZSet (Set.range f) :=
  hf.2

/-- The empty set is a $Z$-set in every pseudo-metric space. -/
theorem isZSet_empty : IsZSet (∅ : Set X) :=
  ⟨isClosed_empty, fun _ hε ↦ ⟨id, continuous_id, fun x ↦ by simpa using hε, Set.disjoint_empty _⟩⟩

/-- Every closed subset of a $Z$-set is a $Z$-set. -/
theorem IsZSet.subset_of_isClosed {A B : Set X} (hB : IsZSet B) (hA : IsClosed A)
    (hAB : A ⊆ B) : IsZSet A := by
  refine ⟨hA, fun ε hε ↦ ?_⟩
  obtain ⟨f, hf, hdist, hdisj⟩ := hB.exists_approx hε
  exact ⟨f, hf, hdist, hdisj.mono_right hAB⟩

/-- Every $Z$-set is nowhere dense. -/
theorem IsZSet.isNowhereDense {A : Set X} (hA : IsZSet A) : IsNowhereDense A := by
  rw [IsNowhereDense, hA.isClosed.closure_eq, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨f, _, hdist, hdisj⟩ := hA.exists_approx hε
  have hmem : f x ∈ A := interior_subset (hball (Metric.mem_ball.mpr (hdist x)))
  exact Set.disjoint_left.mp hdisj (Set.mem_range_self x) hmem

/-- On a compact pseudo-metric space, the union of two $Z$-sets is a $Z$-set. -/
theorem IsZSet.union [CompactSpace X] {A B : Set X} (hA : IsZSet A) (hB : IsZSet B) :
    IsZSet (A ∪ B) := by
  refine ⟨hA.isClosed.union hB.isClosed, fun ε hε ↦ ?_⟩
  obtain ⟨f₁, hf₁, hdist₁, hdisj₁⟩ := hA.exists_approx (half_pos hε)
  have hsub : Set.range f₁ ⊆ Aᶜ := hdisj₁.subset_compl_right
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_range hf₁).exists_thickening_subset_open hA.isClosed.isOpen_compl hsub
  obtain ⟨f₂, hf₂, hdist₂, hdisj₂⟩ := hB.exists_approx (lt_min (half_pos hε) hδ)
  refine ⟨f₂ ∘ f₁, hf₂.comp hf₁, fun x ↦ ?_, ?_⟩
  · calc
      dist (f₂ (f₁ x)) x ≤ dist (f₂ (f₁ x)) (f₁ x) + dist (f₁ x) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 :=
        add_lt_add (lt_of_lt_of_le (hdist₂ (f₁ x)) (min_le_left _ _)) (hdist₁ x)
      _ = ε := add_halves ε
  · rw [Set.disjoint_union_right]
    refine ⟨?_, hdisj₂.mono_left (Set.range_comp_subset_range f₁ f₂)⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hxA
    have hlt : dist (f₂ (f₁ x)) (f₁ x) < δ :=
      lt_of_lt_of_le (hdist₂ (f₁ x)) (min_le_right _ _)
    have hmem : f₂ (f₁ x) ∈ Metric.thickening δ (Set.range f₁) :=
      Metric.mem_thickening_iff.mpr ⟨f₁ x, Set.mem_range_self x, hlt⟩
    exact hthick hmem hxA

/-- On a compact pseudo-metric space, every finite union of $Z$-sets is a $Z$-set. -/
theorem isZSet_biUnion [CompactSpace X] {ι : Type*} (s : Finset ι) {A : ι → Set X}
    (hA : ∀ i ∈ s, IsZSet (A i)) : IsZSet (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isZSet_empty (X := X))
  | insert a t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hA a (Finset.mem_insert_self a t)).union
        (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Homeomorphisms from compact pseudo-metric spaces preserve $Z$-sets. -/
theorem IsZSet.of_homeomorph [CompactSpace X] (e : X ≃ₜ Y) {A : Set X} (hA : IsZSet A) :
    IsZSet (e '' A) := by
  refine ⟨e.isClosed_image.mpr hA.isClosed, fun ε hε ↦ ?_⟩
  have huc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨f, hf, hdist, hdisj⟩ := hA.exists_approx hδ
  refine ⟨e ∘ f ∘ e.symm, e.continuous.comp (hf.comp e.symm.continuous), fun y ↦ ?_, ?_⟩
  · have hlt : dist (f (e.symm y)) (e.symm y) < δ := hdist (e.symm y)
    simpa [e.apply_symm_apply] using hδ_uc hlt
  · rw [Set.range_comp, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact Set.disjoint_image_of_injective e.injective hdisj

/-- On compact pseudo-metric spaces, being a $Z$-set is invariant under homeomorphism. -/
theorem isZSet_congr [CompactSpace X] (e : X ≃ₜ Y) {A : Set X} :
    IsZSet A ↔ IsZSet (e '' A) := by
  have : CompactSpace Y := e.compactSpace
  refine ⟨fun h ↦ h.of_homeomorph e, fun h ↦ ?_⟩
  have hback := h.of_homeomorph e.symm
  rwa [← Set.image_comp, show (e.symm ∘ e : X → X) = id from funext e.symm_apply_apply,
    Set.image_id] at hback

/-- If $A$ is a $Z$-set in $Y$, then $X \times A$ is a $Z$-set in $X \times Y$. -/
theorem isZSet_prod_right_of_isZSet {A : Set Y} (hA : IsZSet A) :
    IsZSet (Set.univ ×ˢ A : Set (X × Y)) := by
  refine ⟨isClosed_univ.prod hA.isClosed, fun ε hε ↦ ?_⟩
  obtain ⟨f, hf, hdist, hdisj⟩ := hA.exists_approx hε
  refine ⟨fun p ↦ (p.1, f p.2), continuous_fst.prodMk (hf.comp continuous_snd), fun p ↦ ?_, ?_⟩
  · simpa [Prod.dist_eq, dist_nonneg] using hdist p.2
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    exact Set.disjoint_left.mp hdisj (Set.mem_range_self p.2) hp.2

/-- If $A$ is a $Z$-set in $X$, then $A \times Y$ is a $Z$-set in $X \times Y$. -/
theorem isZSet_prod_left_of_isZSet {A : Set X} (hA : IsZSet A) :
    IsZSet (A ×ˢ Set.univ : Set (X × Y)) := by
  refine ⟨hA.isClosed.prod isClosed_univ, fun ε hε ↦ ?_⟩
  obtain ⟨f, hf, hdist, hdisj⟩ := hA.exists_approx hε
  refine ⟨fun p ↦ (f p.1, p.2), (hf.comp continuous_fst).prodMk continuous_snd, fun p ↦ ?_, ?_⟩
  · simpa [Prod.dist_eq, dist_nonneg] using hdist p.1
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    exact Set.disjoint_left.mp hdisj (Set.mem_range_self p.1) hp.1

end ZSetBasics

section HilbertCubeZSets

open scoped PiCountable

private lemma continuous_update_hilbertCube (N : ℕ) (c : Set.Icc (0 : ℝ) 1) :
    Continuous (fun z : TopologicalSpace.HilbertCube ↦ Function.update z N c) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = N
  · subst hi
    rw [show (fun z : TopologicalSpace.HilbertCube ↦ Function.update z i c i) = fun _ ↦ c from
      funext fun z ↦ Function.update_self i c z]
    exact continuous_const
  · rw [show (fun z : TopologicalSpace.HilbertCube ↦ Function.update z N c i) =
        fun z ↦ z i from funext fun z ↦ Function.update_of_ne hi c z]
    exact continuous_apply i

private lemma dist_update_hilbertCube_le (z : TopologicalSpace.HilbertCube)
    (N : ℕ) (c : Set.Icc (0 : ℝ) 1) :
    dist (Function.update z N c) z ≤ (2⁻¹ : ℝ) ^ N := by
  rw [dist_comm, PiCountable.dist_eq_tsum, tsum_eq_single N]
  · simpa only [Encodable.encode_nat] using min_le_left ((2⁻¹ : ℝ) ^ N) _
  · intro i hi
    simp only [Function.update_of_ne hi, dist_self,
      min_eq_right (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ Encodable.encode i)]

/-- Every singleton in the Hilbert cube is a $Z$-set. -/
theorem isZSet_singleton_hilbertCube (q₀ : TopologicalSpace.HilbertCube) :
    IsZSet ({q₀} : Set TopologicalSpace.HilbertCube) := by
  refine ⟨isClosed_singleton, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  let c : Set.Icc (0 : ℝ) 1 :=
    if q₀ N = TopologicalSpace.hilbertCubeZero 0 then
      TopologicalSpace.hilbertCubeOne 0
    else
      TopologicalSpace.hilbertCubeZero 0
  have hc_ne : c ≠ q₀ N := by
    dsimp only [c]
    split_ifs with h
    · rw [h]
      intro heq
      have hcoe := congrArg (fun t : Set.Icc (0 : ℝ) 1 ↦ (t : ℝ)) heq
      simp only [TopologicalSpace.coe_hilbertCubeOne_apply,
        TopologicalSpace.coe_hilbertCubeZero_apply] at hcoe
      exact one_ne_zero hcoe
    · exact Ne.symm h
  refine ⟨fun z ↦ Function.update z N c, continuous_update_hilbertCube N c,
    fun z ↦ (dist_update_hilbertCube_le z N c).trans_lt hN, ?_⟩
  rw [Set.disjoint_singleton_right]
  rintro ⟨z, hz⟩
  have hcoord : Function.update z N c N = q₀ N := congrFun hz N
  rw [Function.update_self] at hcoord
  exact hc_ne hcoord

/-- Every factor slice $X \times \{q_0\}$ in $X \times Q$ is a $Z$-set. -/
theorem isZSet_univ_prod_singleton_hilbertCube {X : Type u} [PseudoMetricSpace X]
    (q₀ : TopologicalSpace.HilbertCube) :
    IsZSet (Set.univ ×ˢ ({q₀} : Set TopologicalSpace.HilbertCube) :
      Set (X × TopologicalSpace.HilbertCube)) :=
  isZSet_prod_right_of_isZSet (isZSet_singleton_hilbertCube q₀)

/-- Any closed subset of $X \times Q$ that omits a coordinate value in arbitrarily high Hilbert-cube
coordinates is a $Z$-set (in particular, every closed set factoring through finitely many
Hilbert-cube coordinates). -/
theorem isZSet_of_frequently_coord_ne {X : Type u} [PseudoMetricSpace X]
    {A : Set (X × TopologicalSpace.HilbertCube)} (hA : IsClosed A)
    (homit : ∀ M : ℕ, ∃ N ≥ M, ∃ c : Set.Icc (0 : ℝ) 1, ∀ p ∈ A, p.2 N ≠ c) :
    IsZSet A := by
  refine ⟨hA, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨N, hMN, c, hne⟩ := homit M
  refine ⟨fun p ↦ (p.1, Function.update p.2 N c),
    continuous_fst.prodMk ((continuous_update_hilbertCube N c).comp continuous_snd),
    fun p ↦ ?_, ?_⟩
  · have hpow : (2⁻¹ : ℝ) ^ N ≤ (2⁻¹ : ℝ) ^ M :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hMN
    have hlt : dist (Function.update p.2 N c) p.2 < ε :=
      ((dist_update_hilbertCube_le p.2 N c).trans hpow).trans_lt hM
    simpa [Prod.dist_eq, dist_nonneg] using hlt
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hpA
    exact hne (p.1, Function.update p.2 N c) hpA (Function.update_self N c p.2)

end HilbertCubeZSets

section ControlledExtension

open scoped PiCountable

private def clampUnit (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private lemma clampUnit_coe_of_mem {a : Set.Icc (0 : ℝ) 1} :
    clampUnit (a : ℝ) = a := by
  ext
  simp [clampUnit, min_eq_right a.2.2, max_eq_right a.2.1]

private lemma abs_clampUnit_sub_le (a : Set.Icc (0 : ℝ) 1) (t : ℝ) :
    |(clampUnit t : ℝ) - (a : ℝ)| ≤ |t - (a : ℝ)| := by
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  change |max 0 (min 1 t) - (a : ℝ)| ≤ |t - (a : ℝ)|
  by_cases h0 : t ≤ 0
  · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · push Not at h0
    by_cases h1 : 1 ≤ t
    · rw [min_eq_left h1, max_eq_right zero_le_one]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at h1
      rw [min_eq_right h1.le, max_eq_right h0.le]

private lemma summable_half_pow : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) := by
  simpa only [one_div] using summable_geometric_two

private lemma tsum_half_pow_add (N : ℕ) :
    (∑' k : ℕ, (2⁻¹ : ℝ) ^ (N + k)) = 2 * (2⁻¹ : ℝ) ^ N := by
  have hrewrite : (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (N + k)) = fun k ↦ (2⁻¹ : ℝ) ^ N * (2⁻¹ : ℝ) ^ k :=
    funext fun k ↦ pow_add (2⁻¹ : ℝ) N k
  have htwo : (∑' k : ℕ, (2⁻¹ : ℝ) ^ k) = 2 := by
    simpa only [one_div] using tsum_geometric_two
  rw [hrewrite, tsum_mul_left, htwo, mul_comm]

private lemma piCountable_dist_le_finset_sum_add_tail
    (x y : TopologicalSpace.HilbertCube) (N : ℕ) :
    dist x y ≤
      (∑ k ∈ Finset.range N, dist (x k) (y k)) + 2 * (2⁻¹ : ℝ) ^ N := by
  rw [PiCountable.dist_eq_tsum]
  have hsumm : Summable (fun k : ℕ ↦ min ((2⁻¹ : ℝ) ^ Encodable.encode k) (dist (x k) (y k))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ le_min (by positivity) dist_nonneg)
      (fun k ↦ min_le_left _ _) ?_
    simpa only [Encodable.encode_nat] using summable_half_pow
  rw [← hsumm.sum_add_tsum_nat_add N]
  have hhead :
      (∑ k ∈ Finset.range N, min ((2⁻¹ : ℝ) ^ Encodable.encode k) (dist (x k) (y k))) ≤
        ∑ k ∈ Finset.range N, dist (x k) (y k) :=
    Finset.sum_le_sum fun k _ ↦ min_le_right _ _
  have htail_summ : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (N + k)) := by
    simpa only [pow_add] using summable_half_pow.mul_left ((2⁻¹ : ℝ) ^ N)
  have htail :
      (∑' k : ℕ, min ((2⁻¹ : ℝ) ^ Encodable.encode (k + N)) (dist (x (k + N)) (y (k + N)))) ≤
        2 * (2⁻¹ : ℝ) ^ N := by
    calc
      (∑' k : ℕ, min ((2⁻¹ : ℝ) ^ Encodable.encode (k + N)) (dist (x (k + N)) (y (k + N))))
          ≤ ∑' k : ℕ, (2⁻¹ : ℝ) ^ (N + k) := by
            have hcomp :
                Summable (fun k : ℕ ↦
                  min ((2⁻¹ : ℝ) ^ Encodable.encode (k + N)) (dist (x (k + N)) (y (k + N)))) :=
              hsumm.comp_injective (add_left_injective N)
            refine hcomp.tsum_le_tsum (fun k ↦ ?_) htail_summ
            rw [Encodable.encode_nat, add_comm k N]
            exact min_le_left _ _
      _ = 2 * (2⁻¹ : ℝ) ^ N := tsum_half_pow_add N
  exact add_le_add hhead htail

private lemma min_pow_dist_le_piCountable_dist
    (x y : TopologicalSpace.HilbertCube) (k : ℕ) :
    min ((2⁻¹ : ℝ) ^ k) (dist (x k) (y k)) ≤ dist x y := by
  rw [PiCountable.dist_eq_tsum]
  have hsumm : Summable (fun i : ℕ ↦ min ((2⁻¹ : ℝ) ^ Encodable.encode i) (dist (x i) (y i))) := by
    refine Summable.of_nonneg_of_le (fun i ↦ le_min (by positivity) dist_nonneg)
      (fun i ↦ min_le_left _ _) ?_
    simpa only [Encodable.encode_nat] using summable_half_pow
  simpa only [Encodable.encode_nat] using
    hsumm.le_tsum k (fun i _ ↦ le_min (by positivity) dist_nonneg)

/-- Controlled extension theorem for compact metric absolute retracts: for every $\varepsilon > 0$
there exists $\delta > 0$ such that whenever $S$ is a closed subset of a normal space $K$ and a
continuous map $g_0 \colon S \to X$ is $\delta$-close to a continuous map $f \colon K \to X$ on
$S$, $g_0$ extends to a continuous map $g \colon K \to X$ that is $\varepsilon$-close to $f$ on
all of $K$. -/
theorem exists_controlled_extension_of_compact_ar
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {K : Type v} [TopologicalSpace K] [T4Space K]
        {S : Set K}, IsClosed S →
        ∀ (f : K → X), Continuous f →
        ∀ (g₀ : S → X), Continuous g₀ →
        (∀ s : S, dist (g₀ s) (f s) < δ) →
        ∃ g : K → X, Continuous g ∧ (∀ s : S, g s = g₀ s) ∧ ∀ x : K, dist (g x) (f x) < ε := by
  have hRet : TopologicalSpace.IsRetract X TopologicalSpace.HilbertCube :=
    (TopologicalSpace.isAbsoluteRetractForMetrizable_iff_isRetract_hilbertCube X).mp hAR
  obtain ⟨i, r, hri⟩ := TopologicalSpace.isRetract_iff.mp hRet
  have hri_apply : ∀ x : X, r (i x) = x := fun x ↦ DFunLike.congr_fun hri x
  have hr_uc : UniformContinuous r := CompactSpace.uniformContinuous_of_continuous r.continuous
  obtain ⟨η, hη, hr_mod⟩ := Metric.uniformContinuous_iff.mp hr_uc ε hε
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (show 0 < η / 4 by linarith) (by norm_num : (2⁻¹ : ℝ) < 1)
  have _htail_lt : 2 * (2⁻¹ : ℝ) ^ N < η / 2 := by linarith
  let θ : ℝ := min ((2⁻¹ : ℝ) ^ N) (η / (2 * ((N : ℝ) + 1)))
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hi_uc : UniformContinuous i := CompactSpace.uniformContinuous_of_continuous i.continuous
  obtain ⟨δ, hδ, hi_mod⟩ := Metric.uniformContinuous_iff.mp hi_uc θ hθ_pos
  refine ⟨δ, hδ, fun {K} _ _ {S} hS f hf g₀ hg₀ hclose ↦ ?_⟩
  have hcoord_ext : ∀ k : ℕ, ∃ qk : C(K, Set.Icc (0 : ℝ) 1),
      (∀ s : S, qk s = i (g₀ s) k) ∧
      (k < N → ∀ x : K, dist (qk x) (i (f x) k) ≤ θ) := by
    intro k
    by_cases hk : k < N
    · let d_k : C(S, ℝ) :=
        ⟨fun s ↦ (i (g₀ s) k : ℝ) - (i (f s.1) k : ℝ),
          ((continuous_subtype_val.comp ((continuous_apply k).comp (i.continuous.comp hg₀))).sub
            (continuous_subtype_val.comp
              ((continuous_apply k).comp (i.continuous.comp (hf.comp continuous_subtype_val)))))⟩
      have hd_mem : ∀ s : S, d_k s ∈ Set.Icc (-θ) θ := by
        intro s
        have hi_lt : dist (i (g₀ s)) (i (f s.1)) < θ := hi_mod (hclose s)
        have hmin_lt : min ((2⁻¹ : ℝ) ^ k) (dist (i (g₀ s) k) (i (f s.1) k)) < θ :=
          (min_pow_dist_le_piCountable_dist (i (g₀ s)) (i (f s.1)) k).trans_lt hi_lt
        have hpow_ge : θ ≤ (2⁻¹ : ℝ) ^ k := by
          calc
            θ ≤ (2⁻¹ : ℝ) ^ N := min_le_left _ _
            _ ≤ (2⁻¹ : ℝ) ^ k :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_of_lt hk)
        have hdist_lt : dist (i (g₀ s) k) (i (f s.1) k) < θ := by
          by_contra hge
          push Not at hge
          have hle_min : θ ≤ min ((2⁻¹ : ℝ) ^ k) (dist (i (g₀ s) k) (i (f s.1) k)) :=
            le_min hpow_ge hge
          linarith
        have habs : |d_k s| ≤ θ := by
          simpa only [d_k, ContinuousMap.coe_mk, Subtype.dist_eq, Real.dist_eq] using hdist_lt.le
        exact abs_le.mp habs
      have hne : (Set.Icc (-θ) θ).Nonempty := ⟨0, by linarith, by linarith⟩
      obtain ⟨D_k, hD_mem, hD_eq⟩ :=
        d_k.exists_restrict_eq_forall_mem_of_closed hd_mem hne hS
      let qk : C(K, Set.Icc (0 : ℝ) 1) :=
        ⟨fun x ↦ clampUnit ((i (f x) k : ℝ) + D_k x),
          continuous_clampUnit.comp
            ((continuous_subtype_val.comp
              ((continuous_apply k).comp (i.continuous.comp hf))).add D_k.continuous)⟩
      refine ⟨qk, fun s ↦ ?_, fun _ x ↦ ?_⟩
      · have hDs : D_k s.1 = (i (g₀ s) k : ℝ) - (i (f s.1) k : ℝ) :=
          DFunLike.congr_fun hD_eq s
        change clampUnit ((i (f s.1) k : ℝ) + D_k s.1) = i (g₀ s) k
        rw [hDs, add_sub_cancel]
        exact clampUnit_coe_of_mem
      · rw [Subtype.dist_eq, Real.dist_eq]
        have hle := abs_clampUnit_sub_le (i (f x) k) ((i (f x) k : ℝ) + D_k x)
        rw [add_sub_cancel_left] at hle
        have hD_abs : |D_k x| ≤ θ := abs_le.mpr (hD_mem x)
        exact hle.trans hD_abs
    · let c_k : C(S, ℝ) :=
        ⟨fun s ↦ (i (g₀ s) k : ℝ),
          continuous_subtype_val.comp ((continuous_apply k).comp (i.continuous.comp hg₀))⟩
      have hc_mem : ∀ s : S, c_k s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ (i (g₀ s) k).2
      have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
      obtain ⟨C_k, hC_mem, hC_eq⟩ :=
        c_k.exists_restrict_eq_forall_mem_of_closed hc_mem hne hS
      let qk : C(K, Set.Icc (0 : ℝ) 1) :=
        ⟨fun x ↦ ⟨C_k x, hC_mem x⟩, C_k.continuous.subtype_mk hC_mem⟩
      refine ⟨qk, fun s ↦ ?_, fun hk' ↦ (hk hk').elim⟩
      ext
      exact DFunLike.congr_fun hC_eq s
  choose qcoord hq_eq hq_bound using hcoord_ext
  let q : K → TopologicalSpace.HilbertCube := fun x k ↦ qcoord k x
  have hq_cont : Continuous q := continuous_pi fun k ↦ (qcoord k).continuous
  refine ⟨fun x ↦ r (q x), r.continuous.comp hq_cont, fun s ↦ ?_, fun x ↦ ?_⟩
  · have hqs : q s.1 = i (g₀ s) := funext fun k ↦ hq_eq k s
    dsimp only
    rw [hqs, hri_apply]
  · have hdist_q : dist (q x) (i (f x)) < η := by
      have hle := piCountable_dist_le_finset_sum_add_tail (q x) (i (f x)) N
      have hsum : (∑ k ∈ Finset.range N, dist (q x k) (i (f x) k)) ≤ (N : ℝ) * θ := by
        calc
          (∑ k ∈ Finset.range N, dist (q x k) (i (f x) k))
              ≤ ∑ _k ∈ Finset.range N, θ :=
                Finset.sum_le_sum fun k hk ↦ hq_bound k (Finset.mem_range.mp hk) x
          _ = (N : ℝ) * θ := by simp
      have hNθ : (N : ℝ) * θ < η / 2 := by
        have hθ_le : θ ≤ η / (2 * ((N : ℝ) + 1)) := min_le_right _ _
        have hN_lt : (N : ℝ) < (N : ℝ) + 1 := lt_add_one _
        calc
          (N : ℝ) * θ ≤ (N : ℝ) * (η / (2 * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hθ_le (Nat.cast_nonneg N)
          _ < ((N : ℝ) + 1) * (η / (2 * ((N : ℝ) + 1))) :=
            mul_lt_mul_of_pos_right hN_lt (by positivity)
          _ = η / 2 := by field_simp
      linarith
    simpa only [hri_apply] using hr_mod hdist_q

end ControlledExtension

section DisjointMapsAndBaire

private theorem exists_extension_to_hilbertCube
    {K : Type v} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {X : Type u} [TopologicalSpace X]
    (hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable X)
    {f : K → X} (hf : Continuous f) :
    ∃ (e : K → TopologicalSpace.HilbertCube) (F : C(TopologicalSpace.HilbertCube, X)),
      Topology.IsEmbedding e ∧ ∀ k : K, F (e k) = f k := by
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨e, he⟩ := TopologicalSpace.exists_isEmbedding_hilbertCube K
  have hrange_closed : IsClosed (Set.range e) := (isCompact_range he.continuous).isClosed
  let eEquiv : K ≃ₜ Set.range e := he.toHomeomorph
  let f₀ : C(Set.range e, X) := ⟨f ∘ eEquiv.symm, hf.comp eEquiv.symm.continuous⟩
  obtain ⟨F, hF⟩ := hAR.exists_extension hrange_closed f₀
  refine ⟨e, F, he, fun k ↦ ?_⟩
  have hval := DFunLike.congr_fun hF ⟨e k, Set.mem_range_self k⟩
  simpa [f₀, eEquiv] using hval

/-- In a metric absolute retract with the disjoint-maps property, any two continuous maps
from compact metrizable domains can be arbitrarily closely approximated by continuous maps with
disjoint ranges. -/
theorem exists_disjoint_maps_from_compact_of_ar_disjointMaps
    {X : Type u} [MetricSpace X]
    (hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable X)
    (hDDP : TopologicalSpace.HasTorunczykDisjointMapsProperty X)
    {K₁ : Type v} [TopologicalSpace K₁] [CompactSpace K₁] [TopologicalSpace.MetrizableSpace K₁]
    {K₂ : Type w} [TopologicalSpace K₂] [CompactSpace K₂] [TopologicalSpace.MetrizableSpace K₂]
    {f₁ : K₁ → X} (hf₁ : Continuous f₁)
    {f₂ : K₂ → X} (hf₂ : Continuous f₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g₁ : K₁ → X) (g₂ : K₂ → X),
      Continuous g₁ ∧ Continuous g₂ ∧
      (∀ k : K₁, dist (g₁ k) (f₁ k) < ε) ∧
      (∀ k : K₂, dist (g₂ k) (f₂ k) < ε) ∧
      Disjoint (Set.range g₁) (Set.range g₂) := by
  obtain ⟨e₁, F₁, he₁, hF₁⟩ := exists_extension_to_hilbertCube hAR hf₁
  obtain ⟨e₂, F₂, he₂, hF₂⟩ := exists_extension_to_hilbertCube hAR hf₂
  obtain ⟨G₁, G₂, hG₁, hG₂, hd₁, hd₂, hdisj⟩ :=
    (TopologicalSpace.hasTorunczykDisjointMapsProperty_iff_forall_dist_lt X).mp
      hDDP ε hε F₁ F₂ F₁.continuous F₂.continuous
  refine ⟨G₁ ∘ e₁, G₂ ∘ e₂, hG₁.comp he₁.continuous, hG₂.comp he₂.continuous,
    fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · simpa only [Function.comp_apply, hF₁ k, dist_comm] using hd₁ (e₁ k)
  · simpa only [Function.comp_apply, hF₂ k, dist_comm] using hd₂ (e₂ k)
  · exact hdisj.mono (Set.range_comp_subset_range e₁ G₁) (Set.range_comp_subset_range e₂ G₂)

/-- Disjoint self-maps property for compact metric absolute retracts with the disjoint-maps
property. -/
theorem exists_disjoint_selfMaps_of_ar_disjointMaps
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable X)
    (hDDP : TopologicalSpace.HasTorunczykDisjointMapsProperty X)
    {f g : X → X} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f' g' : X → X),
      Continuous f' ∧ Continuous g' ∧
      (∀ x : X, dist (f' x) (f x) < ε) ∧
      (∀ x : X, dist (g' x) (g x) < ε) ∧
      Disjoint (Set.range f') (Set.range g') :=
  exists_disjoint_maps_from_compact_of_ar_disjointMaps hAR hDDP hf hg hε

/-- Finite pairwise-disjoint approximation property for compact metric absolute retracts with the
disjoint-maps property. -/
theorem exists_pairwise_disjoint_approx_of_ar_disjointMaps
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable X)
    (hDDP : TopologicalSpace.HasTorunczykDisjointMapsProperty X)
    {K : Type v} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K] :
    ∀ (m : ℕ) (f : Fin m → K → X), (∀ i, Continuous (f i)) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ g : Fin m → K → X,
          (∀ i, Continuous (g i)) ∧
          (∀ i k, dist (g i k) (f i k) < ε) ∧
          Pairwise (Function.onFun Disjoint fun i ↦ Set.range (g i))
  | 0, _, _, _, _ =>
      ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | m + 1, f, hf, ε, hε => by
      obtain ⟨g₀, hg₀_cont, hg₀_dist, hg₀_pair⟩ :=
        exists_pairwise_disjoint_approx_of_ar_disjointMaps hAR hDDP m
          (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc) (half_pos hε)
      have hgap : ∃ δ : ℝ, 0 < δ ∧
          ∀ i j : Fin m, i ≠ j →
            Metric.thickening δ (Set.range (g₀ i)) ⊆ (Set.range (g₀ j))ᶜ := by
        have hpair_gap : ∀ p : Fin m × Fin m, ∃ δ : ℝ, 0 < δ ∧
            (p.1 ≠ p.2 → Metric.thickening δ (Set.range (g₀ p.1)) ⊆ (Set.range (g₀ p.2))ᶜ) := by
          rintro ⟨i, j⟩
          by_cases hij : i = j
          · exact ⟨1, zero_lt_one, fun h ↦ (h hij).elim⟩
          · have hsub : Set.range (g₀ i) ⊆ (Set.range (g₀ j))ᶜ :=
              (hg₀_pair hij).subset_compl_right
            obtain ⟨δ, hδ, hth⟩ :=
              (isCompact_range (hg₀_cont i)).exists_thickening_subset_open
                (isCompact_range (hg₀_cont j)).isClosed.isOpen_compl hsub
            exact ⟨δ, hδ, fun _ ↦ hth⟩
        choose δ_fn hδ_pos hδ_th using hpair_gap
        let s : Finset (Fin m × Fin m) := Finset.univ
        by_cases hs : s.Nonempty
        · refine ⟨s.inf' hs δ_fn, (Finset.lt_inf'_iff hs).mpr fun p _ ↦ hδ_pos p,
            fun i j hij ↦ ?_⟩
          have hle : s.inf' hs δ_fn ≤ δ_fn (i, j) := Finset.inf'_le δ_fn (Finset.mem_univ _)
          intro x hx
          obtain ⟨y, hy, hlt⟩ := Metric.mem_thickening_iff.mp hx
          exact hδ_th (i, j) hij (Metric.mem_thickening_iff.mpr ⟨y, hy, hlt.trans_le hle⟩)
        · refine ⟨1, zero_lt_one, fun i _ _ ↦ (hs ⟨(i, i), Finset.mem_univ _⟩).elim⟩
      obtain ⟨δ, hδ_pos, hδ_th⟩ := hgap
      let η : ℝ := min (ε / 2) (δ / 2)
      have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hδ_pos)
      let F_prev : Fin m × K → X := fun p ↦ g₀ p.1 p.2
      have hF_prev : Continuous F_prev := by
        rw [continuous_def]
        intro V hV
        have hpre : F_prev ⁻¹' V = ⋃ i : Fin m, ({i} : Set (Fin m)) ×ˢ (g₀ i ⁻¹' V) := by
          ext ⟨i, k⟩
          simp [F_prev]
        rw [hpre]
        exact isOpen_iUnion fun i ↦ (isOpen_discrete _).prod (hV.preimage (hg₀_cont i))
      obtain ⟨G_prev, g_last, hG_prev, hg_last, hd_prev, hd_last, hdisj_last⟩ :=
        exists_disjoint_maps_from_compact_of_ar_disjointMaps hAR hDDP hF_prev
          (hf (Fin.last m)) hη_pos
      let g : Fin (m + 1) → K → X :=
        Fin.lastCases g_last (fun i k ↦ G_prev (i, k))
      refine ⟨g, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [g, Fin.lastCases_last] using hg_last
        · simp only [g, Fin.lastCases_castSucc]
          exact hG_prev.comp (continuous_const.prodMk continuous_id)
      · intro i k
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [g, Fin.lastCases_last] using
            (hd_last k).trans_le ((min_le_left _ _).trans (half_le_self hε.le))
        · simp only [g, Fin.lastCases_castSucc]
          calc
            dist (G_prev (j, k)) (f j.castSucc k)
                ≤ dist (G_prev (j, k)) (g₀ j k) + dist (g₀ j k) (f j.castSucc k) :=
                  dist_triangle _ _ _
            _ < ε / 2 + ε / 2 :=
              add_lt_add ((hd_prev (j, k)).trans_le (min_le_left _ _)) (hg₀_dist j k)
            _ = ε := add_halves ε
      · intro i₁ i₂ hne
        revert hne
        refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
        · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) i₂
          change Disjoint (Set.range (g (Fin.last m))) (Set.range (g j₂.castSucc))
          simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc]
          have hsub : Set.range (fun k ↦ G_prev (j₂, k)) ⊆ Set.range G_prev := by
            rintro _ ⟨k, rfl⟩; exact ⟨(j₂, k), rfl⟩
          exact (hdisj_last.symm).mono_right hsub
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne' ↦ ?_) i₂
          · change Disjoint (Set.range (g j₁.castSucc)) (Set.range (g (Fin.last m)))
            simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc]
            have hsub : Set.range (fun k ↦ G_prev (j₁, k)) ⊆ Set.range G_prev := by
              rintro _ ⟨k, rfl⟩; exact ⟨(j₁, k), rfl⟩
            exact hdisj_last.mono_left hsub
          · change Disjoint (Set.range (g j₁.castSucc)) (Set.range (g j₂.castSucc))
            simp only [g, Fin.lastCases_castSucc]
            have hjne : j₁ ≠ j₂ := fun h ↦ hne' (congrArg Fin.castSucc h)
            rw [Set.disjoint_left]
            rintro _ ⟨k₁, rfl⟩ ⟨k₂, hk⟩
            dsimp only at hk
            have h1 : dist (G_prev (j₁, k₁)) (g₀ j₁ k₁) < δ / 2 :=
              (hd_prev (j₁, k₁)).trans_le (min_le_right _ _)
            have h2 : dist (G_prev (j₂, k₂)) (g₀ j₂ k₂) < δ / 2 :=
              (hd_prev (j₂, k₂)).trans_le (min_le_right _ _)
            have hdist_g0 : dist (g₀ j₂ k₂) (g₀ j₁ k₁) < δ := by
              calc
                dist (g₀ j₂ k₂) (g₀ j₁ k₁)
                    ≤ dist (g₀ j₂ k₂) (G_prev (j₁, k₁)) + dist (G_prev (j₁, k₁)) (g₀ j₁ k₁) :=
                      dist_triangle _ _ _
                _ = dist (G_prev (j₂, k₂)) (g₀ j₂ k₂) + dist (G_prev (j₁, k₁)) (g₀ j₁ k₁) := by
                      rw [← hk, dist_comm (g₀ j₂ k₂)]
                _ < δ / 2 + δ / 2 := add_lt_add h2 h1
                _ = δ := add_halves δ
            have hmem : g₀ j₂ k₂ ∈ Metric.thickening δ (Set.range (g₀ j₁)) :=
              Metric.mem_thickening_iff.mpr ⟨g₀ j₁ k₁, Set.mem_range_self k₁, hdist_g0⟩
            exact hδ_th j₁ j₂ hjne hmem (Set.mem_range_self k₂)

private theorem continuous_piecewise_disjoint_closed
    {K : Type v} [TopologicalSpace K] {X : Type u} [TopologicalSpace X]
    {A B : Set K} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (g₁ : A → X) (hg₁ : Continuous g₁) (g₂ : B → X) (hg₂ : Continuous g₂) :
    ∃ g₀ : ↥(A ∪ B) → X, Continuous g₀ ∧
      (∀ a : A, g₀ ⟨a.1, Or.inl a.2⟩ = g₁ a) ∧
      (∀ b : B, g₀ ⟨b.1, Or.inr b.2⟩ = g₂ b) := by
  classical
  let g₀ : ↥(A ∪ B) → X := fun s ↦
    if h : s.1 ∈ A then g₁ ⟨s.1, h⟩ else g₂ ⟨s.1, s.2.resolve_left h⟩
  refine ⟨g₀, ?_, fun a ↦ by simp [g₀, a.2], fun b ↦ ?_⟩
  · rw [continuous_iff_isClosed]
    intro F hF
    obtain ⟨C₁, hC₁, hC₁_eq⟩ := isClosed_induced_iff.mp (hF.preimage hg₁)
    obtain ⟨C₂, hC₂, hC₂_eq⟩ := isClosed_induced_iff.mp (hF.preimage hg₂)
    have hpre : g₀ ⁻¹' F = Subtype.val ⁻¹' ((A ∩ C₁) ∪ (B ∩ C₂)) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
      by_cases hxA : x ∈ A
      · have hx_notB : x ∉ B := Set.disjoint_left.mp hAB hxA
        have hmem1 : g₁ ⟨x, hxA⟩ ∈ F ↔ x ∈ C₁ := by
          have := Set.ext_iff.mp hC₁_eq ⟨x, hxA⟩
          simpa using this.symm
        simp [g₀, hxA, hx_notB, hmem1]
      · have hxB : x ∈ B := hx.resolve_left hxA
        have hmem2 : g₂ ⟨x, hxB⟩ ∈ F ↔ x ∈ C₂ := by
          have := Set.ext_iff.mp hC₂_eq ⟨x, hxB⟩
          simpa using this.symm
        simp [g₀, hxA, hxB, hmem2]
    rw [hpre]
    exact ((hA.inter hC₁).union (hB.inter hC₂)).preimage continuous_subtype_val
  · have hb_notA : b.1 ∉ A := Set.disjoint_right.mp hAB b.2
    simp [g₀, hb_notA]

/-- Toruńczyk's $Z$-embedding approximation theorem: in a compact metric absolute retract with the
disjoint-maps property, every continuous map from a compact metrizable space can be arbitrarily
closely approximated by a topological embedding whose range is a $Z$-set. -/
theorem exists_zEmbedding_approx_of_ar_disjointMaps
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable X)
    (hDDP : TopologicalSpace.HasTorunczykDisjointMapsProperty X)
    {K : Type v} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {f : K → X} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : K → X,
      Continuous g ∧ Function.Injective g ∧ Topology.IsEmbedding g ∧
      IsZSet (Set.range g) ∧ (∀ k : K, dist (g k) (f k) < ε) := by
  by_cases hK : IsEmpty K
  · refine ⟨f, hf, fun x ↦ hK.elim x, ?_, ?_, fun k ↦ hK.elim k⟩
    · exact hf.isClosedEmbedding (fun x ↦ hK.elim x) |>.isEmbedding
    · rw [Set.range_eq_empty]
      exact isZSet_empty
  · rw [not_isEmpty_iff] at hK
    classical
    let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
    have : CompleteSpace X := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
    let ballSet : ℕ → ℕ → Set K := fun i m ↦ Metric.closedBall (d i) (1 / ((m : ℝ) + 1))
    let V : ℕ → Set C(K, X) := fun n ↦
      { g : C(K, X) | ∃ h : C(X, X),
          (∀ x : X, dist (h x) x < 1 / ((n : ℝ) + 1)) ∧
          Disjoint (Set.range g) (Set.range h) }
    let U : ℕ × ℕ × ℕ → Set C(K, X) := fun p ↦
      if Disjoint (ballSet p.1 p.2.2) (ballSet p.2.1 p.2.2) then
        { g : C(K, X) | Disjoint (g '' ballSet p.1 p.2.2) (g '' ballSet p.2.1 p.2.2) }
      else
        Set.univ
    have hV_open : ∀ n : ℕ, IsOpen (V n) := by
      intro n
      rw [Metric.isOpen_iff]
      rintro g ⟨h, hdist_h, hdisj_gh⟩
      have hsub : Set.range g ⊆ (Set.range h)ᶜ := hdisj_gh.subset_compl_right
      obtain ⟨r, hr, hth⟩ :=
        (isCompact_range g.continuous).exists_thickening_subset_open
          (isCompact_range h.continuous).isClosed.isOpen_compl hsub
      refine ⟨r, hr, fun g' hg' ↦ ⟨h, hdist_h, ?_⟩⟩
      have hdist_lt : dist g' g < r := Metric.mem_ball.mp hg'
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ hmem
      have hpt : dist (g' k) (g k) < r := (ContinuousMap.dist_lt_iff hr).mp hdist_lt k
      exact hth (Metric.mem_thickening_iff.mpr ⟨g k, Set.mem_range_self k, hpt⟩) hmem
    have hV_dense : ∀ n : ℕ, Dense (V n) := by
      intro n
      rw [Metric.dense_iff]
      intro g₀ η hη
      have hscale : 0 < min η (1 / ((n : ℝ) + 1)) := lt_min hη (by positivity)
      obtain ⟨g, h, hg, hh, hdg, hdh, hdisj⟩ :=
        exists_disjoint_maps_from_compact_of_ar_disjointMaps hAR hDDP
          g₀.continuous continuous_id hscale
      refine ⟨⟨g, hg⟩, ?_, ⟨⟨h, hh⟩, fun x ↦ (hdh x).trans_le (min_le_right _ _), hdisj⟩⟩
      rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hη]
      exact fun k ↦ (hdg k).trans_le (min_le_left _ _)
    have hU_open : ∀ p : ℕ × ℕ × ℕ, IsOpen (U p) := by
      rintro ⟨i, j, m⟩
      dsimp only [U]
      split_ifs with hdisj_ab
      · rw [Metric.isOpen_iff]
        intro g hg
        have hcompA : IsCompact (ballSet i m) := Metric.isClosed_closedBall.isCompact
        have hcompB : IsCompact (ballSet j m) := Metric.isClosed_closedBall.isCompact
        have hsub : g '' ballSet i m ⊆ (g '' ballSet j m)ᶜ := hg.subset_compl_right
        obtain ⟨r, hr, hth⟩ :=
          (hcompA.image g.continuous).exists_thickening_subset_open
            (hcompB.image g.continuous).isClosed.isOpen_compl hsub
        refine ⟨r / 2, half_pos hr, fun g' hg' ↦ ?_⟩
        have hdist_lt : dist g' g < r / 2 := Metric.mem_ball.mp hg'
        change Disjoint (g' '' ballSet i m) (g' '' ballSet j m)
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        have ha_lt : dist (g' a) (g a) < r / 2 :=
          (ContinuousMap.dist_lt_iff (half_pos hr)).mp hdist_lt a
        have hb_lt : dist (g' b) (g b) < r / 2 :=
          (ContinuousMap.dist_lt_iff (half_pos hr)).mp hdist_lt b
        have hgb_lt : dist (g b) (g a) < r := by
          calc
            dist (g b) (g a) ≤ dist (g b) (g' a) + dist (g' a) (g a) := dist_triangle _ _ _
            _ = dist (g' b) (g b) + dist (g' a) (g a) := by rw [← hba, dist_comm (g b)]
            _ < r / 2 + r / 2 := add_lt_add hb_lt ha_lt
            _ = r := add_halves r
        exact hth (Metric.mem_thickening_iff.mpr ⟨g a, ⟨a, ha, rfl⟩, hgb_lt⟩) ⟨b, hb, rfl⟩
      · exact isOpen_univ
    have hU_dense : ∀ p : ℕ × ℕ × ℕ, Dense (U p) := by
      rintro ⟨i, j, m⟩
      dsimp only [U]
      split_ifs with hdisj_ab
      · rw [Metric.dense_iff]
        intro g₀ η hη
        obtain ⟨δ, hδ, hext⟩ := exists_controlled_extension_of_compact_ar hAR hη
        have : CompactSpace ↥(ballSet i m) := isCompact_iff_compactSpace.mp
          Metric.isClosed_closedBall.isCompact
        have : CompactSpace ↥(ballSet j m) := isCompact_iff_compactSpace.mp
          Metric.isClosed_closedBall.isCompact
        obtain ⟨g₁, g₂, hg₁, hg₂, hd₁, hd₂, hdisj₁₂⟩ :=
          exists_disjoint_maps_from_compact_of_ar_disjointMaps hAR hDDP
            (g₀.continuous.comp
              (continuous_subtype_val : Continuous (Subtype.val : ↥(ballSet i m) → K)))
            (g₀.continuous.comp
              (continuous_subtype_val : Continuous (Subtype.val : ↥(ballSet j m) → K)))
            hδ
        obtain ⟨g_ab, hg_ab, hga, hgb⟩ :=
          continuous_piecewise_disjoint_closed Metric.isClosed_closedBall
            Metric.isClosed_closedBall hdisj_ab g₁ hg₁ g₂ hg₂
        have hclose_ab : ∀ s : ↥(ballSet i m ∪ ballSet j m), dist (g_ab s) (g₀ s.1) < δ := by
          rintro ⟨x, hx | hx⟩
          · rw [hga ⟨x, hx⟩]
            exact hd₁ ⟨x, hx⟩
          · rw [hgb ⟨x, hx⟩]
            exact hd₂ ⟨x, hx⟩
        obtain ⟨g, hg, hge, hdist_g⟩ := hext
          (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)
          g₀ g₀.continuous g_ab hg_ab hclose_ab
        refine ⟨⟨g, hg⟩, ?_, ?_⟩
        · rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hη]
          exact hdist_g
        · change Disjoint (g '' ballSet i m) (g '' ballSet j m)
          rw [Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
          have hga_eq : g a = g₁ ⟨a, ha⟩ := by
            rw [hge ⟨a, Or.inl ha⟩, hga ⟨a, ha⟩]
          have hgb_eq : g b = g₂ ⟨b, hb⟩ := by
            rw [hge ⟨b, Or.inr hb⟩, hgb ⟨b, hb⟩]
          exact Set.disjoint_left.mp hdisj₁₂ ⟨⟨a, ha⟩, hga_eq.symm⟩
            ⟨⟨b, hb⟩, hgb_eq.symm.trans hba⟩
      · exact dense_univ
    let W : ℕ ⊕ (ℕ × ℕ × ℕ) → Set C(K, X) := Sum.elim V U
    have hW_open : ∀ s, IsOpen (W s) := fun s ↦ by
      cases s with
      | inl n => exact hV_open n
      | inr p => exact hU_open p
    have hW_dense : ∀ s, Dense (W s) := fun s ↦ by
      cases s with
      | inl n => exact hV_dense n
      | inr p => exact hU_dense p
    have hInter_dense : Dense (⋂ s, W s) := dense_iInter_of_isOpen hW_open hW_dense
    let fC : C(K, X) := ⟨f, hf⟩
    obtain ⟨g, hg_ball, hg_mem⟩ := Metric.dense_iff.mp hInter_dense fC ε hε
    have hg_inj : Function.Injective g := by
      intro x y hxy
      by_contra hne
      have hpos : 0 < dist x y / 4 := div_pos (dist_pos.mpr hne) (by norm_num)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      set r : ℝ := 1 / ((m : ℝ) + 1)
      have hr_pos : 0 < r := by positivity
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hd x) r hr_pos
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hd y) r hr_pos
      have hxA : x ∈ ballSet i m := Metric.mem_closedBall.mpr hi.le
      have hyB : y ∈ ballSet j m := Metric.mem_closedBall.mpr hj.le
      have hdisj_ab : Disjoint (ballSet i m) (ballSet j m) := by
        rw [Set.disjoint_left]
        intro z hzA hzB
        have hzA' : dist (d i) z ≤ r := by
          rw [dist_comm]; exact Metric.mem_closedBall.mp hzA
        have hzB' : dist z (d j) ≤ r := Metric.mem_closedBall.mp hzB
        have hj' : dist (d j) y < r := by rw [dist_comm]; exact hj
        linarith [dist_triangle x (d i) y, dist_triangle (d i) z y, dist_triangle z (d j) y]
      have hgU : g ∈ U (i, j, m) := Set.mem_iInter.mp hg_mem (Sum.inr (i, j, m))
      dsimp only [U] at hgU
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hdisj_ab).elim)] at hgU
      exact Set.disjoint_left.mp hgU ⟨x, hxA, rfl⟩ ⟨y, hyB, hxy.symm⟩
    have hg_zset : IsZSet (Set.range g) := by
      refine ⟨(isCompact_range g.continuous).isClosed, fun η hη ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
      obtain ⟨h, hdist_h, hdisj_gh⟩ := Set.mem_iInter.mp hg_mem (Sum.inl n)
      exact ⟨h, h.continuous, fun x ↦ (hdist_h x).trans hn, hdisj_gh.symm⟩
    refine ⟨g, g.continuous, hg_inj, (g.continuous.isClosedEmbedding hg_inj).isEmbedding,
      hg_zset, fun k ↦ (ContinuousMap.dist_lt_iff hε).mp (Metric.mem_ball.mp hg_ball) k⟩

/-- Toruńczyk's $Z$-map approximation theorem: in a compact metric absolute retract with the
disjoint-maps property, every continuous map from a compact metrizable space can be arbitrarily
closely approximated by a $Z$-map. -/
theorem exists_zSet_approx_of_ar_disjointMaps
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable X)
    (hDDP : TopologicalSpace.HasTorunczykDisjointMapsProperty X)
    {K : Type v} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {f : K → X} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : K → X, IsZMap g ∧ ∀ k : K, dist (g k) (f k) < ε := by
  obtain ⟨g, hg, _, _, hg_z, hdist⟩ :=
    exists_zEmbedding_approx_of_ar_disjointMaps hAR hDDP hf hε
  exact ⟨g, ⟨hg, hg_z⟩, hdist⟩

end DisjointMapsAndBaire

section ProjectionShrinking

open scoped PiCountable

/-- Exact reduction of near-homeomorphicity of the projection
$\mathrm{pr}_1 \colon X \times Q \to X$ to Bing shrinkability on compact metric spaces. -/
theorem isNearHomeomorph_fst_iff_isBingShrinkable_fst
    {X : Type u} [MetricSpace X] [CompactSpace X] :
    Topology.IsNearHomeomorph (Prod.fst : X × TopologicalSpace.HilbertCube → X) ↔
      IsBingShrinkable (Prod.fst : X × TopologicalSpace.HilbertCube → X) := by
  let _ : MetricSpace TopologicalSpace.HilbertCube := PiCountable.metricSpace
  exact isNearHomeomorph_iff_isBingShrinkable

/-- If the projection $\mathrm{pr}_1 \colon X \times Q \to X$ is Bing-shrinkable, then $X$ is
$Q$-stable: $X \simeq_t X \times Q$. -/
theorem nonempty_homeomorph_prod_hilbertCube_of_isBingShrinkable_fst
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (hbing : IsBingShrinkable (Prod.fst : X × TopologicalSpace.HilbertCube → X)) :
    Nonempty (X ≃ₜ X × TopologicalSpace.HilbertCube) := by
  let _ : MetricSpace TopologicalSpace.HilbertCube := PiCountable.metricSpace
  exact (isNearHomeomorph_of_isBingShrinkable hbing).nonempty_homeomorph.map Homeomorph.symm

/-- Toruńczyk stability criterion: if $\mathrm{pr}_1 \colon X \times Q \to X$ is Bing-shrinkable
and $X \times Q \simeq_t Q$, then $X \simeq_t Q$. -/
theorem nonempty_homeomorph_hilbertCube_of_isBingShrinkable_fst
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (hbing : IsBingShrinkable (Prod.fst : X × TopologicalSpace.HilbertCube → X))
    (hprod : Nonempty (X × TopologicalSpace.HilbertCube ≃ₜ TopologicalSpace.HilbertCube)) :
    Nonempty (X ≃ₜ TopologicalSpace.HilbertCube) := by
  obtain ⟨e₁⟩ := nonempty_homeomorph_prod_hilbertCube_of_isBingShrinkable_fst hbing
  obtain ⟨e₂⟩ := hprod
  exact ⟨e₁.trans e₂⟩

/-- Every compact metric space whose projection $\mathrm{pr}_1 \colon X \times Q \to X$ is
Bing-shrinkable satisfies Toruńczyk's disjoint-maps property. -/
theorem hasTorunczykDisjointMapsProperty_of_isBingShrinkable_fst
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (hbing : IsBingShrinkable (Prod.fst : X × TopologicalSpace.HilbertCube → X)) :
    TopologicalSpace.HasTorunczykDisjointMapsProperty X := by
  obtain ⟨e⟩ := nonempty_homeomorph_prod_hilbertCube_of_isBingShrinkable_fst hbing
  have hprod :
      TopologicalSpace.HasTorunczykDisjointMapsProperty (X × TopologicalSpace.HilbertCube) :=
    TopologicalSpace.HasTorunczykDisjointMapsProperty.prod_right
      TopologicalSpace.hasTorunczykDisjointMapsProperty_hilbertCube
  exact hprod.of_homeomorph e.symm

end ProjectionShrinking

section Witnesses

open scoped PiCountable

/-- The whole unit interval $[0, 1]$ is not a $Z$-set in itself. -/
theorem not_isZSet_univ_Icc : ¬ IsZSet (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
  intro hZ
  have hnd := hZ.isNowhereDense
  rw [IsNowhereDense, closure_univ, interior_univ] at hnd
  exact Set.univ_nonempty.ne_empty hnd

/-- The singleton $\{1/2\}$ is closed and nowhere dense in $[0, 1]$ yet is not a $Z$-set,
showing that the $Z$-set condition is strictly stronger than being closed and nowhere dense. -/
theorem not_isZSet_midpoint_Icc :
    ¬ IsZSet ({(⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)} :
      Set (Set.Icc (0 : ℝ) 1)) := by
  intro hZ
  obtain ⟨f, hf, hdist, hdisj⟩ := hZ.exists_approx (by norm_num : (0 : ℝ) < 1 / 4)
  let a : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  let m : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hfa : (f a : ℝ) < 1 / 2 := by
    have hlt : |(f a : ℝ) - 0| < 1 / 4 := by
      simpa [a, Subtype.dist_eq, Real.dist_eq] using hdist a
    linarith [(abs_lt.mp hlt).2]
  have hfb : 1 / 2 < (f b : ℝ) := by
    have hlt : |(f b : ℝ) - 1| < 1 / 4 := by
      simpa [b, Subtype.dist_eq, Real.dist_eq] using hdist b
    linarith [(abs_lt.mp hlt).1]
  let g : ℝ → ℝ := fun t ↦ (f (clampUnit t) : ℝ)
  have hg : Continuous g :=
    continuous_subtype_val.comp (hf.comp continuous_clampUnit)
  have hga : g 0 = (f a : ℝ) := by
    dsimp only [g]
    exact congrArg (fun u ↦ (f u : ℝ)) (clampUnit_coe_of_mem (a := a))
  have hgb : g 1 = (f b : ℝ) := by
    dsimp only [g]
    exact congrArg (fun u ↦ (f u : ℝ)) (clampUnit_coe_of_mem (a := b))
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg.continuousOn hmem
  have hfx : f (clampUnit t) = m := Subtype.ext ht
  exact Set.disjoint_singleton_right.mp hdisj ⟨clampUnit t, hfx⟩

/-- Concrete non-degenerate witness of Toruńczyk's $Z$-embedding approximation theorem for
$K = [0, 1]$ and $X = Q$. -/
theorem exists_embedding_approx_hilbertCube
    (f : Set.Icc (0 : ℝ) 1 → TopologicalSpace.HilbertCube) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Set.Icc (0 : ℝ) 1 → TopologicalSpace.HilbertCube,
      Continuous g ∧ Function.Injective g ∧ Topology.IsEmbedding g ∧
      IsZSet (Set.range g) ∧ (∀ t : Set.Icc (0 : ℝ) 1, dist (g t) (f t) < ε) := by
  let _ : MetricSpace TopologicalSpace.HilbertCube := PiCountable.metricSpace
  exact exists_zEmbedding_approx_of_ar_disjointMaps
    TopologicalSpace.isAbsoluteRetractForMetrizable_hilbertCube
    TopologicalSpace.hasTorunczykDisjointMapsProperty_hilbertCube
    hf hε

end Witnesses

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
