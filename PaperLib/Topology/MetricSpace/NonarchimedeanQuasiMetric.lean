/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.WeakMetric
public import PaperLib.Topology.Order.SorgenfreyLine

/-!
# Non-Archimedean Quasi-Metrics and $\sigma$-Interior-Preserving Bases

This module develops non-archimedean weak metrics (quasi-metrics satisfying the strong triangle
inequality $\delta(x, z) \le \max(\delta(x, y), \delta(y, z))$), quasi-metrizable and
non-archimedeanly quasi-metrizable topological spaces, interior-preserving and
$\sigma$-interior-preserving families of open sets, and the classical characterization of
non-archimedean quasi-metrizability for $T_1$ topological spaces in terms of
$\sigma$-interior-preserving topological bases (Wilson 1931; Fletcher--Lindgren 1982;
Gruenhage 1984). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Metric.IsNonArchimedeanWeakMetric`: weak metrics satisfying the ultrametric triangle
  inequality $\delta(x, z) \le \max(\delta(x, y), \delta(y, z))$.
* `TopologicalSpace.IsQuasiMetrizable`, `TopologicalSpace.IsNonArchimedeanQuasiMetrizable`:
  topological spaces induced by the forward open-ball topology of a weak metric or
  non-archimedean weak metric.
* `TopologicalSpace.IsInteriorPreserving`, `TopologicalSpace.IsSigmaInteriorPreserving`:
  collections of open subsets closed under arbitrary nonempty intersections, and countable unions
  thereof.

## Main results

* `Metric.IsNonArchimedeanWeakMetric.dualPremetric`,
  `Metric.IsNonArchimedeanWeakMetric.symmetrizeDist_ultra`: dual invariance and ultrametricity
  of the symmetrized distance.
* `TopologicalSpace.IsQuasiMetrizable.t1Space`,
  `TopologicalSpace.IsQuasiMetrizable.firstCountableTopology`,
  `TopologicalSpace.IsQuasiMetrizable.of_metrizableSpace`, `Homeomorph.isQuasiMetrizable_iff`,
  `Homeomorph.isNonArchimedeanQuasiMetrizable_iff`: $T_1$ separation, first-countability,
  metrizability implication, and homeomorphism invariance.
* `TopologicalSpace.IsInteriorPreserving.isOpen_sInter`,
  `TopologicalSpace.IsInteriorPreserving.of_finite`,
  `TopologicalSpace.IsSigmaInteriorPreserving.of_countable`,
  `TopologicalSpace.IsSigmaInteriorPreserving.union`,
  `Homeomorph.isInteriorPreserving_image_iff`,
  `Homeomorph.isSigmaInteriorPreserving_image_iff`: stability under intersections, subcollections,
  countable/finite open families, finite unions, and homeomorphisms.
* `TopologicalSpace.isNonArchimedeanQuasiMetrizable_of_t1Space_sigmaInteriorPreserving_basis`,
  `TopologicalSpace.IsNonArchimedeanQuasiMetrizable.exists_sigmaInteriorPreserving_basis`,
  `TopologicalSpace.isNonArchimedeanQuasiMetrizable_iff_sigmaInteriorPreserving_basis`:
  characterization of non-archimedean quasi-metrizability for $T_1$ topological spaces via
  $\sigma$-interior-preserving bases.
* `TopologicalSpace.isNonArchimedeanQuasiMetrizable_of_discreteTopology`,
  `TopologicalSpace.isNonArchimedeanQuasiMetrizable_of_t1Space_secondCountable`,
  `TopologicalSpace.isNonArchimedeanQuasiMetrizable_real`,
  `TopologicalSpace.isNonArchimedeanQuasiMetrizable_sorgenfreyLine`: positive witnesses on
  discrete spaces, second-countable $T_1$-spaces, Euclidean $\mathbb{R}$, and the non-metrizable
  Sorgenfrey line (`TopologicalSpace.SorgenfreyLine`).

## References

* W. A. Wilson, *On quasi-metric spaces*, Amer. J. Math. **53** (1931), 675–684,
  `doi:10.2307/2370790`.
* P. Fletcher and W. F. Lindgren, *Quasi-Uniform Spaces*, Lecture Notes in Pure and Applied
  Mathematics **77**, Marcel Dekker, New York, 1982.
* G. Gruenhage, *Generalized metric spaces*, in *Handbook of Set-Theoretic Topology*
  (K. Kunen and J. E. Vaughan, eds.), North-Holland, Amsterdam, 1984, pp. 423–501.
* H. J. K. Junnila, *Metacompactness, paracompactness, and interior-preserving open covers*,
  Trans. Amer. Math. Soc. **249** (1979), 373–385, `doi:10.1090/s0002-9947-1979-0525679-9`.
* H.-P. A. Künzi, *Quasi-uniform spaces in the year 2001*, in *Recent Progress in General
  Topology II*, Elsevier, 2002, pp. 313–344, `doi:10.1016/b978-044450980-2/50012-1`.
* Ş. Cobzaş, *Functional Analysis in Asymmetric Normed Spaces*, Birkhäuser, 2012,
  `doi:10.1007/978-3-0348-0478-3`.
* R. Engelking, *General Topology*, Sigma Series in Pure Mathematics **6**, Heldermann Verlag,
  Berlin, 1989, `ISBN 3-88538-006-4`.

## Tags

quasi-metric, non-archimedean quasi-metric, interior-preserving, sigma-interior-preserving,
Sorgenfrey line, metrization
-/

public section

open Filter Function Set Topology

universe u v

namespace Metric

section NonArchimedeanWeakMetric

variable {X : Type*}

/-- A binary function $\delta : X \to X \to \mathbb{R}$ is a *non-archimedean weak metric* (or
*non-archimedean quasi-metric*) on $X$ if it is a weak metric satisfying the ultrametric
triangle inequality $\delta(x, z) \le \max(\delta(x, y), \delta(y, z))$ for all $x, y, z \in X$. -/
@[expose] def IsNonArchimedeanWeakMetric (δ : X → X → ℝ) : Prop :=
  IsWeakMetric δ ∧ ∀ x y z : X, δ x z ≤ max (δ x y) (δ y z)

/-- Definitional unfolding of `Metric.IsNonArchimedeanWeakMetric`. -/
lemma isNonArchimedeanWeakMetric_def (δ : X → X → ℝ) :
    IsNonArchimedeanWeakMetric δ =
      (IsWeakMetric δ ∧ ∀ x y z : X, δ x z ≤ max (δ x y) (δ y z)) := rfl

/-- Characterization of `Metric.IsNonArchimedeanWeakMetric`. -/
@[simp, grind =]
lemma isNonArchimedeanWeakMetric_iff {δ : X → X → ℝ} :
    IsNonArchimedeanWeakMetric δ ↔
      IsWeakMetric δ ∧ ∀ x y z : X, δ x z ≤ max (δ x y) (δ y z) := Iff.rfl

/-- Every non-archimedean weak metric is a weak metric. -/
lemma IsNonArchimedeanWeakMetric.isWeakMetric {δ : X → X → ℝ}
    (hδ : IsNonArchimedeanWeakMetric δ) : IsWeakMetric δ := hδ.1

/-- Nonnegativity of a non-archimedean weak metric. -/
lemma IsNonArchimedeanWeakMetric.nonneg {δ : X → X → ℝ}
    (hδ : IsNonArchimedeanWeakMetric δ) (x y : X) : 0 ≤ δ x y := hδ.1.nonneg x y

/-- Diagonal vanishing of a non-archimedean weak metric. -/
lemma IsNonArchimedeanWeakMetric.self {δ : X → X → ℝ}
    (hδ : IsNonArchimedeanWeakMetric δ) (x : X) : δ x x = 0 := hδ.1.self x

/-- Strong (ultrametric) triangle inequality for a non-archimedean weak metric. -/
lemma IsNonArchimedeanWeakMetric.ultra {δ : X → X → ℝ}
    (hδ : IsNonArchimedeanWeakMetric δ) (x y z : X) :
    δ x z ≤ max (δ x y) (δ y z) := hδ.2 x y z

/-- Point separation for a non-archimedean weak metric. -/
lemma IsNonArchimedeanWeakMetric.eq_of_eq_zero {δ : X → X → ℝ}
    (hδ : IsNonArchimedeanWeakMetric δ) {x y : X} (h : δ x y = 0) : x = y :=
  hδ.1.eq_of_eq_zero h

/-- The dual function $\delta^*(x, y) = \delta(y, x)$ of a non-archimedean weak metric is a
non-archimedean weak metric. -/
theorem IsNonArchimedeanWeakMetric.dualPremetric {δ : X → X → ℝ}
    (hδ : IsNonArchimedeanWeakMetric δ) :
    IsNonArchimedeanWeakMetric (QuasiUniformity.dualPremetric δ) := by
  refine ⟨hδ.isWeakMetric.dualPremetric, fun x y z ↦ ?_⟩
  simpa only [QuasiUniformity.dualPremetric_apply, max_comm] using hδ.ultra z y x

/-- The symmetrization `Metric.symmetrizeDist δ` of a non-archimedean weak metric satisfies the
ultrametric triangle inequality. -/
theorem IsNonArchimedeanWeakMetric.symmetrizeDist_ultra {δ : X → X → ℝ}
    (hδ : IsNonArchimedeanWeakMetric δ) (x y z : X) :
    symmetrizeDist δ x z ≤ max (symmetrizeDist δ x y) (symmetrizeDist δ y z) := by
  simp only [symmetrizeDist_apply]
  refine max_le ?_ ?_
  · exact (hδ.ultra x y z).trans (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact (hδ.ultra z y x).trans
      ((max_comm _ _).le.trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

end NonArchimedeanWeakMetric

end Metric

namespace TopologicalSpace

section QuasiMetrizable

variable {X : Type u} {Y : Type v}

/-- A topological space $(X, \tau)$ is *quasi-metrizable* if there exists a weak metric
(quasi-metric) $\delta : X \to X \to \mathbb{R}$ whose forward-ball topology
`Metric.weakMetricTopology δ` coincides with $\tau$. -/
@[expose] def IsQuasiMetrizable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ δ : X → X → ℝ, Metric.IsWeakMetric δ ∧ Metric.weakMetricTopology δ = t

/-- Definitional unfolding of `TopologicalSpace.IsQuasiMetrizable`. -/
lemma isQuasiMetrizable_def (X : Type*) [t : TopologicalSpace X] :
    IsQuasiMetrizable X =
      (∃ δ : X → X → ℝ, Metric.IsWeakMetric δ ∧ Metric.weakMetricTopology δ = t) := rfl

/-- Characterization of `TopologicalSpace.IsQuasiMetrizable`. -/
@[simp, grind =]
lemma isQuasiMetrizable_iff {X : Type*} [t : TopologicalSpace X] :
    IsQuasiMetrizable X ↔
      ∃ δ : X → X → ℝ, Metric.IsWeakMetric δ ∧ Metric.weakMetricTopology δ = t := Iff.rfl

/-- A topological space $(X, \tau)$ is *non-archimedeanly quasi-metrizable* if there exists a
non-archimedean weak metric $\delta : X \to X \to \mathbb{R}$ whose forward-ball topology
`Metric.weakMetricTopology δ` coincides with $\tau$. -/
@[expose] def IsNonArchimedeanQuasiMetrizable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ δ : X → X → ℝ, Metric.IsNonArchimedeanWeakMetric δ ∧ Metric.weakMetricTopology δ = t

/-- Definitional unfolding of `TopologicalSpace.IsNonArchimedeanQuasiMetrizable`. -/
lemma isNonArchimedeanQuasiMetrizable_def (X : Type*) [t : TopologicalSpace X] :
    IsNonArchimedeanQuasiMetrizable X =
      (∃ δ : X → X → ℝ,
        Metric.IsNonArchimedeanWeakMetric δ ∧ Metric.weakMetricTopology δ = t) := rfl

/-- Characterization of `TopologicalSpace.IsNonArchimedeanQuasiMetrizable`. -/
@[simp, grind =]
lemma isNonArchimedeanQuasiMetrizable_iff {X : Type*} [t : TopologicalSpace X] :
    IsNonArchimedeanQuasiMetrizable X ↔
      ∃ δ : X → X → ℝ,
        Metric.IsNonArchimedeanWeakMetric δ ∧ Metric.weakMetricTopology δ = t := Iff.rfl

/-- Every non-archimedeanly quasi-metrizable topological space is quasi-metrizable. -/
theorem IsNonArchimedeanQuasiMetrizable.isQuasiMetrizable {X : Type*} [TopologicalSpace X]
    (h : IsNonArchimedeanQuasiMetrizable X) : IsQuasiMetrizable X :=
  let ⟨δ, hδ, htop⟩ := h
  ⟨δ, hδ.isWeakMetric, htop⟩

/-- Every quasi-metrizable topological space is a $T_1$-space. -/
theorem IsQuasiMetrizable.t1Space {X : Type*} [TopologicalSpace X] (h : IsQuasiMetrizable X) :
    T1Space X := by
  obtain ⟨δ, hδ, htop⟩ := h
  refine ⟨fun x ↦ ?_⟩
  rw [← isOpen_compl_iff, ← htop]
  refine Metric.isOpen_weakMetricTopology_iff.mpr fun y hy ↦ ?_
  have hyx : y ≠ x := hy
  refine ⟨δ y x, hδ.pos_of_ne hyx, fun z hz hzx ↦ ?_⟩
  rw [QuasiUniformity.mem_forwardOpenBall, hzx] at hz
  exact lt_irrefl _ hz

/-- Every quasi-metrizable topological space is first-countable. -/
theorem IsQuasiMetrizable.firstCountableTopology {X : Type*} [TopologicalSpace X]
    (h : IsQuasiMetrizable X) : FirstCountableTopology X := by
  obtain ⟨δ, hδ, htop⟩ := h
  refine ⟨fun x ↦ ?_⟩
  have hbas : (@nhds X (Metric.weakMetricTopology δ) x).HasBasis
      (fun _ : ℕ ↦ True)
      (fun n ↦ QuasiUniformity.forwardOpenBall δ x (1 / ((n : ℝ) + 1))) := by
    rw [Filter.hasBasis_iff]
    intro N
    rw [Metric.mem_nhds_weakMetricTopology_iff hδ.isQuasiPseudometric]
    constructor
    · rintro ⟨r, hr, hsub⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      refine ⟨n, trivial, fun y hy ↦ hsub ?_⟩
      exact lt_trans (QuasiUniformity.mem_forwardOpenBall.mp hy) hn
    · rintro ⟨n, -, hsub⟩
      exact ⟨1 / ((n : ℝ) + 1), by positivity, hsub⟩
  rw [← htop]
  exact hbas.isCountablyGenerated

/-- Every metrizable topological space is quasi-metrizable. -/
theorem IsQuasiMetrizable.of_metrizableSpace (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    IsQuasiMetrizable X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact ⟨dist, Metric.isWeakMetric_dist X, Metric.weakMetricTopology_dist⟩

private lemma isWeakMetric_comap_equiv {δ : Y → Y → ℝ}
    (hδ : Metric.IsWeakMetric δ) (e : X ≃ Y) :
    Metric.IsWeakMetric (fun x₁ x₂ ↦ δ (e x₁) (e x₂)) :=
  ⟨⟨⟨fun _ _ ↦ hδ.nonneg _ _, fun _ ↦ hδ.self _⟩, fun _ _ _ ↦ hδ.triangle _ _ _⟩,
    fun _ _ h0 ↦ e.injective (hδ.eq_of_eq_zero h0)⟩

private lemma weakMetricTopology_comap_equiv {δ : Y → Y → ℝ}
    (hδ : Metric.IsWeakMetric δ) (e : X ≃ Y) :
    Metric.weakMetricTopology (fun x₁ x₂ ↦ δ (e x₁) (e x₂)) =
      (Metric.weakMetricTopology δ).induced e := by
  let _ : TopologicalSpace Y := Metric.weakMetricTopology δ
  ext s
  rw [Metric.isOpen_weakMetricTopology_iff, isOpen_induced_iff]
  constructor
  · intro hs
    refine ⟨⋃ x : s, QuasiUniformity.forwardOpenBall δ (e x.1)
      (Classical.choose (hs x.1 x.2)), ?_, ?_⟩
    · exact isOpen_iUnion fun x ↦
        Metric.isOpen_forwardOpenBall_weakMetricTopology hδ.isQuasiPseudometric _ _
    · ext x
      simp only [mem_preimage, mem_iUnion, QuasiUniformity.mem_forwardOpenBall]
      constructor
      · rintro ⟨⟨x₀, hx₀s⟩, hx₀⟩
        exact (Classical.choose_spec (hs x₀ hx₀s)).2 hx₀
      · intro hxs
        refine ⟨⟨x, hxs⟩, ?_⟩
        simpa only [hδ.self (e x)] using (Classical.choose_spec (hs x hxs)).1
  · rintro ⟨U, hUo, rfl⟩ x hxU
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_weakMetricTopology_iff.mp hUo (e x) hxU
    exact ⟨r, hr, fun y hy ↦ hsub hy⟩

private lemma isQuasiMetrizable_of_homeomorph {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ B) (hB : IsQuasiMetrizable B) :
    IsQuasiMetrizable A := by
  obtain ⟨δ, hδ, htop⟩ := hB
  exact ⟨fun a₁ a₂ ↦ δ (f a₁) (f a₂), isWeakMetric_comap_equiv hδ f.toEquiv,
    (weakMetricTopology_comap_equiv hδ f.toEquiv).trans (htop ▸ f.isInducing.eq_induced.symm)⟩

private lemma isNonArchimedeanQuasiMetrizable_of_homeomorph {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ B)
    (hB : IsNonArchimedeanQuasiMetrizable B) :
    IsNonArchimedeanQuasiMetrizable A := by
  obtain ⟨δ, hδ, htop⟩ := hB
  exact ⟨fun a₁ a₂ ↦ δ (f a₁) (f a₂),
    ⟨isWeakMetric_comap_equiv hδ.isWeakMetric f.toEquiv, fun _ _ _ ↦ hδ.ultra _ _ _⟩,
    (weakMetricTopology_comap_equiv hδ.isWeakMetric f.toEquiv).trans
      (htop ▸ f.isInducing.eq_induced.symm)⟩

/-- Quasi-metrizability is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isQuasiMetrizable_iff [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsQuasiMetrizable X ↔ IsQuasiMetrizable Y :=
  ⟨isQuasiMetrizable_of_homeomorph e.symm, isQuasiMetrizable_of_homeomorph e⟩

/-- Non-archimedean quasi-metrizability is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isNonArchimedeanQuasiMetrizable_iff
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsNonArchimedeanQuasiMetrizable X ↔ IsNonArchimedeanQuasiMetrizable Y :=
  ⟨isNonArchimedeanQuasiMetrizable_of_homeomorph e.symm,
    isNonArchimedeanQuasiMetrizable_of_homeomorph e⟩

end QuasiMetrizable

section InteriorPreserving

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A collection $\mathcal{U} \subseteq \mathcal{P}(X)$ of subsets of a topological space $X$ is
*interior-preserving* if every member of $\mathcal{U}$ is open in $X$ and for every nonempty
subcollection $\mathcal{V} \subseteq \mathcal{U}$, the intersection $\bigcap \mathcal{V}$ is
open in $X$. -/
@[expose] def IsInteriorPreserving (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ ∀ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 → 𝒱.Nonempty → IsOpen (⋂₀ 𝒱)

/-- Definitional unfolding of `TopologicalSpace.IsInteriorPreserving`. -/
lemma isInteriorPreserving_def (𝒰 : Set (Set X)) :
    IsInteriorPreserving 𝒰 =
      ((∀ U ∈ 𝒰, IsOpen U) ∧ ∀ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 → 𝒱.Nonempty → IsOpen (⋂₀ 𝒱)) := rfl

/-- Characterization of `TopologicalSpace.IsInteriorPreserving`. -/
@[simp, grind =]
lemma isInteriorPreserving_iff {𝒰 : Set (Set X)} :
    IsInteriorPreserving 𝒰 ↔
      (∀ U ∈ 𝒰, IsOpen U) ∧ ∀ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 → 𝒱.Nonempty → IsOpen (⋂₀ 𝒱) := Iff.rfl

/-- Every member of an interior-preserving collection is open. -/
lemma IsInteriorPreserving.isOpen {𝒰 : Set (Set X)} (h𝒰 : IsInteriorPreserving 𝒰)
    {U : Set X} (hU : U ∈ 𝒰) : IsOpen U := h𝒰.1 U hU

/-- The intersection of any subcollection (empty or nonempty) of an interior-preserving collection
is open. -/
lemma IsInteriorPreserving.isOpen_sInter {𝒰 : Set (Set X)} (h𝒰 : IsInteriorPreserving 𝒰)
    {𝒱 : Set (Set X)} (h𝒱 : 𝒱 ⊆ 𝒰) : IsOpen (⋂₀ 𝒱) := by
  rcases 𝒱.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact h𝒰.2 𝒱 h𝒱 hne

/-- Every subcollection of an interior-preserving collection is interior-preserving. -/
lemma IsInteriorPreserving.subset {𝒰 𝒱 : Set (Set X)} (h𝒰 : IsInteriorPreserving 𝒰)
    (h𝒱 : 𝒱 ⊆ 𝒰) : IsInteriorPreserving 𝒱 :=
  ⟨fun _ hU ↦ h𝒰.isOpen (h𝒱 hU), fun 𝒲 h𝒲 hne ↦ h𝒰.2 𝒲 (h𝒲.trans h𝒱) hne⟩

/-- Every finite collection of open sets is interior-preserving. -/
lemma IsInteriorPreserving.of_finite {𝒰 : Set (Set X)} (hfin : 𝒰.Finite)
    (hopen : ∀ U ∈ 𝒰, IsOpen U) : IsInteriorPreserving 𝒰 :=
  ⟨hopen, fun _ h𝒱 _ ↦ (hfin.subset h𝒱).isOpen_sInter fun U hU ↦ hopen U (h𝒱 hU)⟩

/-- Direct image under a homeomorphism preserves and reflects `IsInteriorPreserving`. -/
theorem _root_.Homeomorph.isInteriorPreserving_image_iff (e : X ≃ₜ Y) {𝒰 : Set (Set X)} :
    IsInteriorPreserving ((Set.image e) '' 𝒰) ↔ IsInteriorPreserving 𝒰 := by
  constructor
  · rintro ⟨hopen, hinter⟩
    refine ⟨fun U hU ↦ e.isOpen_image.mp (hopen (e '' U) (mem_image_of_mem _ hU)),
      fun 𝒱 h𝒱 hne ↦ ?_⟩
    have h1 : IsOpen (⋂₀ ((Set.image e) '' 𝒱)) :=
      hinter ((Set.image e) '' 𝒱) (image_mono h𝒱) (hne.image _)
    have heq : ⋂₀ ((Set.image e) '' 𝒱) = e '' (⋂₀ 𝒱) := by
      ext y
      simp only [mem_sInter, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · intro hy
        refine ⟨e.symm y, fun V hV ↦ ?_, e.apply_symm_apply y⟩
        obtain ⟨x, hxV, hxy⟩ := hy V hV
        rwa [← hxy, e.symm_apply_apply]
      · rintro ⟨x, hx, rfl⟩ V hV
        exact ⟨x, hx V hV, rfl⟩
    exact e.isOpen_image.mp (heq ▸ h1)
  · rintro ⟨hopen, hinter⟩
    refine ⟨?_, fun 𝒱 h𝒱 hne ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact e.isOpen_image.mpr (hopen U hU)
    · let 𝒲 : Set (Set X) := {U ∈ 𝒰 | e '' U ∈ 𝒱}
      have h𝒲 : 𝒲 ⊆ 𝒰 := fun _ h ↦ h.1
      have h𝒲ne : 𝒲.Nonempty := by
        obtain ⟨V, hV𝒱⟩ := hne
        obtain ⟨U, hU𝒰, rfl⟩ := h𝒱 hV𝒱
        exact ⟨U, hU𝒰, hV𝒱⟩
      have heq : ⋂₀ 𝒱 = e '' (⋂₀ 𝒲) := by
        ext y
        simp only [mem_sInter, mem_image, 𝒲, mem_ofPred_eq]
        constructor
        · intro hy
          refine ⟨e.symm y, fun U ⟨_, heU⟩ ↦ ?_, e.apply_symm_apply y⟩
          obtain ⟨x, hxU, hxy⟩ := hy (e '' U) heU
          rwa [← hxy, e.symm_apply_apply]
        · rintro ⟨x, hx, rfl⟩ V hV𝒱
          obtain ⟨U, hU𝒰, rfl⟩ := h𝒱 hV𝒱
          exact ⟨x, hx U ⟨hU𝒰, hV𝒱⟩, rfl⟩
      rw [heq, e.isOpen_image]
      exact hinter 𝒲 h𝒲 h𝒲ne

/-- A collection $\mathcal{U} \subseteq \mathcal{P}(X)$ of subsets of a topological space $X$ is
*$\sigma$-interior-preserving* if $\mathcal{U} = \bigcup_{n \in \mathbb{N}} \mathcal{U}_n$ for a
sequence of interior-preserving subcollections $\mathcal{U}_n$. -/
@[expose] def IsSigmaInteriorPreserving (𝒰 : Set (Set X)) : Prop :=
  ∃ U : ℕ → Set (Set X), (⋃ n, U n = 𝒰) ∧ ∀ n, IsInteriorPreserving (U n)

/-- Definitional unfolding of `TopologicalSpace.IsSigmaInteriorPreserving`. -/
lemma isSigmaInteriorPreserving_def (𝒰 : Set (Set X)) :
    IsSigmaInteriorPreserving 𝒰 =
      (∃ U : ℕ → Set (Set X), (⋃ n, U n = 𝒰) ∧ ∀ n, IsInteriorPreserving (U n)) := rfl

/-- Characterization of `TopologicalSpace.IsSigmaInteriorPreserving`. -/
@[simp, grind =]
lemma isSigmaInteriorPreserving_iff {𝒰 : Set (Set X)} :
    IsSigmaInteriorPreserving 𝒰 ↔
      ∃ U : ℕ → Set (Set X), (⋃ n, U n = 𝒰) ∧ ∀ n, IsInteriorPreserving (U n) := Iff.rfl

/-- Every member of a $\sigma$-interior-preserving collection is open. -/
lemma IsSigmaInteriorPreserving.isOpen {𝒰 : Set (Set X)} (h𝒰 : IsSigmaInteriorPreserving 𝒰)
    {U : Set X} (hU : U ∈ 𝒰) : IsOpen U := by
  obtain ⟨S, hScov, hS⟩ := h𝒰
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hScov.symm ▸ hU)
  exact (hS n).isOpen hn

/-- Every subcollection of a $\sigma$-interior-preserving collection is
$\sigma$-interior-preserving. -/
lemma IsSigmaInteriorPreserving.subset {𝒰 𝒱 : Set (Set X)}
    (h𝒰 : IsSigmaInteriorPreserving 𝒰) (h𝒱 : 𝒱 ⊆ 𝒰) :
    IsSigmaInteriorPreserving 𝒱 := by
  obtain ⟨S, hScov, hS⟩ := h𝒰
  refine ⟨fun n ↦ S n ∩ 𝒱, ?_, fun n ↦ (hS n).subset inter_subset_left⟩
  rw [← iUnion_inter, hScov, inter_eq_right.mpr h𝒱]

/-- Every interior-preserving collection is $\sigma$-interior-preserving. -/
lemma IsInteriorPreserving.isSigmaInteriorPreserving {𝒰 : Set (Set X)}
    (h𝒰 : IsInteriorPreserving 𝒰) : IsSigmaInteriorPreserving 𝒰 :=
  ⟨fun _ ↦ 𝒰, iUnion_const 𝒰, fun _ ↦ h𝒰⟩

/-- Every countable collection of open sets is $\sigma$-interior-preserving. -/
lemma IsSigmaInteriorPreserving.of_countable {𝒰 : Set (Set X)} (hcnt : 𝒰.Countable)
    (hopen : ∀ U ∈ 𝒰, IsOpen U) : IsSigmaInteriorPreserving 𝒰 := by
  rcases 𝒰.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ∅, iUnion_const ∅, fun _ ↦ IsInteriorPreserving.of_finite finite_empty
      (by simp)⟩
  · obtain ⟨f, rfl⟩ := hcnt.exists_eq_range hne
    refine ⟨fun n ↦ {f n}, ?_, fun n ↦ IsInteriorPreserving.of_finite (finite_singleton _)
      (by simp [hopen])⟩
    ext U
    simp

/-- The union of two $\sigma$-interior-preserving collections is $\sigma$-interior-preserving. -/
lemma IsSigmaInteriorPreserving.union {𝒰 𝒱 : Set (Set X)}
    (h𝒰 : IsSigmaInteriorPreserving 𝒰) (h𝒱 : IsSigmaInteriorPreserving 𝒱) :
    IsSigmaInteriorPreserving (𝒰 ∪ 𝒱) := by
  obtain ⟨U, hUcov, hU⟩ := h𝒰
  obtain ⟨V, hVcov, hV⟩ := h𝒱
  refine ⟨fun n ↦ if Even n then U (n / 2) else V (n / 2), ?_, fun n ↦ ?_⟩
  · ext W
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, hn⟩
      by_cases hev : Even n
      · rw [ite_eq_left hev] at hn
        exact Or.inl (hUcov ▸ mem_iUnion.mpr ⟨n / 2, hn⟩)
      · rw [ite_eq_right hev] at hn
        exact Or.inr (hVcov ▸ mem_iUnion.mpr ⟨n / 2, hn⟩)
    · rintro (hW | hW)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp (hUcov.symm ▸ hW)
        refine ⟨2 * k, ?_⟩
        rw [ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega]
        exact hk
      · obtain ⟨k, hk⟩ := mem_iUnion.mp (hVcov.symm ▸ hW)
        refine ⟨2 * k + 1, ?_⟩
        rw [ite_eq_right (by simp : ¬ Even (2 * k + 1)), show (2 * k + 1) / 2 = k by omega]
        exact hk
  · by_cases hev : Even n
    · simpa [hev] using hU _
    · simpa [hev] using hV _

/-- Direct image under a homeomorphism preserves and reflects `IsSigmaInteriorPreserving`. -/
theorem _root_.Homeomorph.isSigmaInteriorPreserving_image_iff (e : X ≃ₜ Y) {𝒰 : Set (Set X)} :
    IsSigmaInteriorPreserving ((Set.image e) '' 𝒰) ↔ IsSigmaInteriorPreserving 𝒰 := by
  constructor
  · rintro ⟨U, hUcov, hU⟩
    refine ⟨fun n ↦ {V ∈ 𝒰 | e '' V ∈ U n}, ?_, fun n ↦ ?_⟩
    · ext V
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨_, hV𝒰, _⟩; exact hV𝒰
      · intro hV𝒰
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hUcov.symm ▸ mem_image_of_mem (Set.image e) hV𝒰)
        exact ⟨n, hV𝒰, hn⟩
    · refine (e.isInteriorPreserving_image_iff).mp ((hU n).subset ?_)
      rintro _ ⟨V, ⟨_, heV⟩, rfl⟩
      exact heV
  · rintro ⟨U, hUcov, hU⟩
    refine ⟨fun n ↦ (Set.image e) '' U n, ?_, fun n ↦ (e.isInteriorPreserving_image_iff).mpr (hU n)⟩
    rw [← image_iUnion, hUcov]

end InteriorPreserving

section MinimalNeighborhoods

variable {X : Type*}

private def sliceMinNhds (U : Set (Set X)) (x : X) : Set X :=
  ⋂₀ {V ∈ U | x ∈ V}

private lemma mem_sliceMinNhds_self (U : Set (Set X)) (x : X) : x ∈ sliceMinNhds U x :=
  mem_sInter.mpr fun _ hV ↦ hV.2

private lemma sliceMinNhds_mono {U : Set (Set X)} {x y : X} (hy : y ∈ sliceMinNhds U x) :
    sliceMinNhds U y ⊆ sliceMinNhds U x :=
  sInter_subset_sInter fun V hV ↦ ⟨hV.1, mem_sInter.mp hy V hV⟩

private noncomputable def nonArchQuasiDist (U : ℕ → Set (Set X)) (x y : X) : ℝ :=
  @dite ℝ (∃ n : ℕ, y ∉ sliceMinNhds (U n) x) (Classical.propDecidable _)
    (fun h ↦ (1 / 2 : ℝ) ^ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) fun _ ↦ 0

private lemma nonArchQuasiDist_of_exists {U : ℕ → Set (Set X)} {x y : X}
    [DecidablePred fun n ↦ y ∉ sliceMinNhds (U n) x]
    (h : ∃ n : ℕ, y ∉ sliceMinNhds (U n) x) :
    nonArchQuasiDist U x y = (1 / 2 : ℝ) ^ Nat.find h := by
  unfold nonArchQuasiDist
  rw [dite_eq_left h]
  congr 2

private lemma nonArchQuasiDist_of_not_exists {U : ℕ → Set (Set X)} {x y : X}
    (h : ¬ ∃ n : ℕ, y ∉ sliceMinNhds (U n) x) :
    nonArchQuasiDist U x y = 0 := by
  unfold nonArchQuasiDist
  exact dite_eq_right h

private lemma nonArchQuasiDist_nonneg (U : ℕ → Set (Set X)) (x y : X) :
    0 ≤ nonArchQuasiDist U x y := by
  unfold nonArchQuasiDist
  split_ifs <;> positivity

private lemma nonArchQuasiDist_self (U : ℕ → Set (Set X)) (x : X) :
    nonArchQuasiDist U x x = 0 :=
  nonArchQuasiDist_of_not_exists fun ⟨n, hn⟩ ↦ hn (mem_sliceMinNhds_self (U n) x)

private lemma nonArchQuasiDist_ultra (U : ℕ → Set (Set X)) (x y z : X) :
    nonArchQuasiDist U x z ≤ max (nonArchQuasiDist U x y) (nonArchQuasiDist U y z) := by
  classical
  by_cases hxz : ∃ n : ℕ, z ∉ sliceMinNhds (U n) x
  · rw [nonArchQuasiDist_of_exists hxz]
    by_cases hy_in : y ∈ sliceMinNhds (U (Nat.find hxz)) x
    · have hz_out : z ∉ sliceMinNhds (U (Nat.find hxz)) y :=
        fun hz' ↦ Nat.find_spec hxz (sliceMinNhds_mono hy_in hz')
      have hyz : ∃ n : ℕ, z ∉ sliceMinNhds (U n) y := ⟨Nat.find hxz, hz_out⟩
      rw [nonArchQuasiDist_of_exists hyz]
      have hfind : Nat.find hyz ≤ Nat.find hxz := Nat.find_min' hyz hz_out
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hfind).trans (le_max_right _ _)
    · have hxy : ∃ n : ℕ, y ∉ sliceMinNhds (U n) x := ⟨Nat.find hxz, hy_in⟩
      rw [nonArchQuasiDist_of_exists hxy]
      have hfind : Nat.find hxy ≤ Nat.find hxz := Nat.find_min' hxy hy_in
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hfind).trans (le_max_left _ _)
  · rw [nonArchQuasiDist_of_not_exists hxz]
    exact le_max_of_le_left (nonArchQuasiDist_nonneg U x y)

private lemma mem_forwardOpenBall_nonArchQuasiDist_pow {U : ℕ → Set (Set X)}
    (x y : X) (n : ℕ) :
    y ∈ QuasiUniformity.forwardOpenBall (nonArchQuasiDist U) x ((1 / 2 : ℝ) ^ n) ↔
      ∀ k ≤ n, y ∈ sliceMinNhds (U k) x := by
  classical
  rw [QuasiUniformity.mem_forwardOpenBall]
  by_cases hex : ∃ m : ℕ, y ∉ sliceMinNhds (U m) x
  · rw [nonArchQuasiDist_of_exists hex]
    constructor
    · intro hlt k hk
      by_contra hyn
      have hfind : Nat.find hex ≤ k := Nat.find_min' hex hyn
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ Nat.find hex :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (hfind.trans hk)
      linarith
    · intro hall
      have hlt : n < Nat.find hex := by
        by_contra hle
        push Not at hle
        exact Nat.find_spec hex (hall (Nat.find hex) hle)
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hlt
  · rw [nonArchQuasiDist_of_not_exists hex]
    simp only [not_exists, not_not] at hex
    exact ⟨fun _ k _ ↦ hex k, fun _ ↦ by positivity⟩

end MinimalNeighborhoods

section Characterization

variable {X : Type*} [TopologicalSpace X]

private lemma isOpen_sliceMinNhds {U : Set (Set X)} (hU : IsInteriorPreserving U) (x : X) :
    IsOpen (sliceMinNhds U x) :=
  hU.isOpen_sInter fun _ hV ↦ hV.1

private lemma exists_not_mem_sliceMinNhds_of_ne [T1Space X] {U : ℕ → Set (Set X)}
    (hB : IsTopologicalBasis (⋃ n, U n)) {x y : X} (hxy : x ≠ y) :
    ∃ n : ℕ, y ∉ sliceMinNhds (U n) x := by
  have hx : x ∈ ({y}ᶜ : Set X) := hxy
  obtain ⟨V, hVB, hxV, hVy⟩ := hB.exists_subset_of_mem_open hx isOpen_compl_singleton
  obtain ⟨n, hn⟩ := mem_iUnion.mp hVB
  refine ⟨n, fun hyW ↦ hVy ?_ rfl⟩
  exact mem_sInter.mp hyW V ⟨hn, hxV⟩

private lemma nonArchQuasiDist_eq_of_eq_zero [T1Space X] {U : ℕ → Set (Set X)}
    (hB : IsTopologicalBasis (⋃ n, U n)) {x y : X} (h0 : nonArchQuasiDist U x y = 0) :
    x = y := by
  classical
  by_contra hxy
  have hex := exists_not_mem_sliceMinNhds_of_ne hB hxy
  rw [nonArchQuasiDist_of_exists hex] at h0
  exact absurd h0 (by positivity)

/-- **Sufficiency of a $\sigma$-interior-preserving base**: every $T_1$ topological space admitting
a $\sigma$-interior-preserving topological basis is non-archimedeanly quasi-metrizable. -/
theorem isNonArchimedeanQuasiMetrizable_of_t1Space_sigmaInteriorPreserving_basis
    [T1Space X] {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (hBsip : IsSigmaInteriorPreserving B) :
    IsNonArchimedeanQuasiMetrizable X := by
  -- Step 1: Decompose `B = ⋃ n, U n` into interior-preserving layers and set `δ`.
  obtain ⟨U, hUcov, hU⟩ := hBsip
  have hB' : IsTopologicalBasis (⋃ n, U n) := hUcov ▸ hB
  let δ := nonArchQuasiDist U
  have hδ_na : Metric.IsNonArchimedeanWeakMetric δ :=
    ⟨⟨⟨⟨nonArchQuasiDist_nonneg U, nonArchQuasiDist_self U⟩,
      fun x y z ↦ (nonArchQuasiDist_ultra U x y z).trans (max_le_add_of_nonneg
        (nonArchQuasiDist_nonneg U x y) (nonArchQuasiDist_nonneg U y z))⟩,
      fun _ _ h0 ↦ nonArchQuasiDist_eq_of_eq_zero hB' h0⟩,
      nonArchQuasiDist_ultra U⟩
  refine ⟨δ, hδ_na, ?_⟩
  -- Step 2: Match open sets of `weakMetricTopology δ` and the topology via `sliceMinNhds`.
  ext s
  rw [Metric.isOpen_weakMetricTopology_iff]
  constructor
  · intro hs
    rw [isOpen_iff_forall_mem_open]
    intro x hxs
    obtain ⟨r, hr, hsub⟩ := hs x hxs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨⋂ k ≤ n, sliceMinNhds (U k) x, ?_, ?_, ?_⟩
    · intro y hy
      apply hsub
      rw [QuasiUniformity.mem_forwardOpenBall]
      have hy' : y ∈ QuasiUniformity.forwardOpenBall δ x ((1 / 2 : ℝ) ^ n) :=
        (mem_forwardOpenBall_nonArchQuasiDist_pow x y n).mpr fun k hk ↦
          mem_iInter₂.mp hy k hk
      exact lt_trans hy' hn
    · exact (finite_le_nat n).isOpen_biInter fun k _ ↦ isOpen_sliceMinNhds (hU k) x
    · exact mem_iInter₂.mpr fun k _ ↦ mem_sliceMinNhds_self (U k) x
  · intro hs x hxs
    obtain ⟨V, hVB, hxV, hVs⟩ := hB'.exists_subset_of_mem_open hxs hs
    obtain ⟨n, hn⟩ := mem_iUnion.mp hVB
    refine ⟨(1 / 2 : ℝ) ^ n, by positivity, fun y hy ↦ hVs ?_⟩
    have hyW : y ∈ sliceMinNhds (U n) x :=
      (mem_forwardOpenBall_nonArchQuasiDist_pow x y n).mp hy n le_rfl
    exact mem_sInter.mp hyW V ⟨hn, hxV⟩

/-- **Necessity of a $\sigma$-interior-preserving base**: every non-archimedeanly
quasi-metrizable topological space admits a $\sigma$-interior-preserving topological basis. -/
theorem IsNonArchimedeanQuasiMetrizable.exists_sigmaInteriorPreserving_basis
    (h : IsNonArchimedeanQuasiMetrizable X) :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ IsSigmaInteriorPreserving B := by
  obtain ⟨δ, hδ, htop⟩ := h
  let U : ℕ → Set (Set X) := fun n ↦
    Set.range fun x : X ↦ QuasiUniformity.forwardOpenBall δ x ((1 / 2 : ℝ) ^ n)
  refine ⟨⋃ n, U n, ?_, ⟨U, rfl, fun n ↦ ⟨?_, ?_⟩⟩⟩
  · rw [← htop]
    refine @isTopologicalBasis_of_isOpen_of_nhds X (Metric.weakMetricTopology δ) _ ?_ ?_
    · rintro V hV
      obtain ⟨n, x, rfl⟩ := mem_iUnion.mp hV
      exact Metric.isOpen_forwardOpenBall_weakMetricTopology
        hδ.isWeakMetric.isQuasiPseudometric x _
    · intro x V hxV hVo
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_weakMetricTopology_iff.mp hVo x hxV
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨QuasiUniformity.forwardOpenBall δ x ((1 / 2 : ℝ) ^ n),
        mem_iUnion.mpr ⟨n, x, rfl⟩, ?_, fun y hy ↦ hsub ?_⟩
      · rw [QuasiUniformity.mem_forwardOpenBall, hδ.self x]
        positivity
      · exact lt_trans (QuasiUniformity.mem_forwardOpenBall.mp hy) hn
  · rintro _ ⟨x, rfl⟩
    rw [← htop]
    exact Metric.isOpen_forwardOpenBall_weakMetricTopology
      hδ.isWeakMetric.isQuasiPseudometric x _
  · intro 𝒱 h𝒱 _
    rw [← htop, Metric.isOpen_weakMetricTopology_iff]
    intro y hy
    refine ⟨(1 / 2 : ℝ) ^ n, by positivity, fun z hz ↦ mem_sInter.mpr fun V hV𝒱 ↦ ?_⟩
    obtain ⟨x, rfl⟩ := h𝒱 hV𝒱
    have hyV : δ x y < (1 / 2 : ℝ) ^ n := mem_sInter.mp hy _ hV𝒱
    have hzy : δ y z < (1 / 2 : ℝ) ^ n := hz
    rw [QuasiUniformity.mem_forwardOpenBall]
    exact lt_of_le_of_lt (hδ.ultra x y z) (max_lt hyV hzy)

end Characterization

/-- **Characterization of non-archimedean quasi-metrizability**: a $T_1$ topological space $X$ is
non-archimedeanly quasi-metrizable if and only if $X$ admits a $\sigma$-interior-preserving
topological basis. -/
theorem isNonArchimedeanQuasiMetrizable_iff_sigmaInteriorPreserving_basis
    (X : Type*) [TopologicalSpace X] [T1Space X] :
    IsNonArchimedeanQuasiMetrizable X ↔
      ∃ B : Set (Set X), IsTopologicalBasis B ∧ IsSigmaInteriorPreserving B :=
  ⟨IsNonArchimedeanQuasiMetrizable.exists_sigmaInteriorPreserving_basis,
    fun ⟨_, hB, hBsip⟩ ↦
      isNonArchimedeanQuasiMetrizable_of_t1Space_sigmaInteriorPreserving_basis hB hBsip⟩

section Witnesses

/-- Positive witness: every discrete topological space is non-archimedeanly quasi-metrizable. -/
theorem isNonArchimedeanQuasiMetrizable_of_discreteTopology
    (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    IsNonArchimedeanQuasiMetrizable X := by
  have hB : IsTopologicalBasis (Set.range fun x : X ↦ ({x} : Set X)) :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _) fun x U hxU _ ↦
      ⟨{x}, ⟨x, rfl⟩, mem_singleton x, singleton_subset_iff.mpr hxU⟩
  refine isNonArchimedeanQuasiMetrizable_of_t1Space_sigmaInteriorPreserving_basis hB ?_
  refine IsInteriorPreserving.isSigmaInteriorPreserving
    ⟨fun _ _ ↦ isOpen_discrete _, fun 𝒱 _ _ ↦ isOpen_discrete _⟩

/-- Positive witness: every second-countable $T_1$-space is non-archimedeanly quasi-metrizable. -/
theorem isNonArchimedeanQuasiMetrizable_of_t1Space_secondCountable
    (X : Type*) [TopologicalSpace X] [T1Space X] [SecondCountableTopology X] :
    IsNonArchimedeanQuasiMetrizable X :=
  isNonArchimedeanQuasiMetrizable_of_t1Space_sigmaInteriorPreserving_basis
    (isBasis_countableBasis X)
    (IsSigmaInteriorPreserving.of_countable (countable_countableBasis X)
      fun _ hU ↦ isOpen_of_mem_countableBasis hU)

/-- Positive witness on $\mathbb{R}$: the Euclidean real line is non-archimedeanly
quasi-metrizable. -/
theorem isNonArchimedeanQuasiMetrizable_real : IsNonArchimedeanQuasiMetrizable ℝ :=
  isNonArchimedeanQuasiMetrizable_of_t1Space_secondCountable ℝ

/-- Positive witness on `TopologicalSpace.SorgenfreyLine`: although the Sorgenfrey line fails to
be metrizable, it admits a $\sigma$-interior-preserving basis of rational-right-endpoint
half-open intervals $[x, q)$ and is therefore non-archimedeanly quasi-metrizable. -/
theorem isNonArchimedeanQuasiMetrizable_sorgenfreyLine :
    IsNonArchimedeanQuasiMetrizable SorgenfreyLine := by
  let U : ℚ → Set (Set SorgenfreyLine) := fun q ↦
    {W | ∃ x : SorgenfreyLine, x.toReal < (q : ℝ) ∧ W = Set.Ico x (SorgenfreyLine.ofReal q)}
  have hU_ip : ∀ q : ℚ, IsInteriorPreserving (U q) := by
    intro q
    refine ⟨?_, fun 𝒱 h𝒱 ⟨W₀, hW₀𝒱⟩ ↦ ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact SorgenfreyLine.isOpen_Ico _ _
    · rw [SorgenfreyLine.isOpen_iff_forall_exists_Ico]
      intro z hz
      obtain ⟨x₀, -, rfl⟩ := h𝒱 hW₀𝒱
      have hzq : z.toReal < (q : ℝ) := (mem_sInter.mp hz _ hW₀𝒱).2
      refine ⟨SorgenfreyLine.ofReal q, hzq, fun w hw ↦ mem_sInter.mpr fun W hW𝒱 ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := h𝒱 hW𝒱
      have hzw := mem_sInter.mp hz _ hW𝒱
      exact ⟨le_trans hzw.1 hw.1, hw.2⟩
  let B : Set (Set SorgenfreyLine) := ⋃ q : ℚ, U q
  have hB : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro W hW
      obtain ⟨q, x, _, rfl⟩ := mem_iUnion.mp hW
      exact SorgenfreyLine.isOpen_Ico _ _
    · intro x V hxV hVo
      obtain ⟨b, hxb, hsub⟩ := SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hVo x hxV
      obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn (SorgenfreyLine.toReal_lt_toReal.mpr hxb)
      have hle : SorgenfreyLine.ofReal q ≤ b := SorgenfreyLine.toReal_le_toReal.mp hqb.le
      refine ⟨Set.Ico x (SorgenfreyLine.ofReal q), mem_iUnion.mpr ⟨q, x, hxq, rfl⟩,
        Set.left_mem_Ico.mpr hxq, (Set.Ico_subset_Ico_right hle).trans hsub⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  refine isNonArchimedeanQuasiMetrizable_of_t1Space_sigmaInteriorPreserving_basis hB
    ⟨fun n ↦ U (f n), hf.iUnion_comp U, fun n ↦ hU_ip (f n)⟩

end Witnesses

end TopologicalSpace

end
