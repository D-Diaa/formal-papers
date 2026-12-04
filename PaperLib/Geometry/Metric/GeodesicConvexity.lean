module

public import PaperLib.Geometry.Metric.GeodesicConvexHull
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Intrinsic Geodesic Convexity Notions, Extreme Points, and Metric Cut Loci

This module develops intrinsic geodesic convexity notions, partition-splitting and extreme-point
theorems for `Metric.geodesicConvexHull`, and Poincaré's metric cut-locus theory on general metric
and geodesic spaces:

1. **Local geodesic arcs and intrinsic convexity hierarchy**:
   - `Metric.IsLocalGeodesicArc`: constant-speed locally distance-minimizing curves on $[0, 1]$,
     strictly generalizing `TauCeti.IsGeodesicSegment`
     (`IsGeodesicSegment.isLocalGeodesicArc`).
   - `Metric.IsWeaklyGeodesicallyConvex` (at least one geodesic segment in $S$),
     `Metric.IsUniquelyGeodesicallyConvex` (unique geodesic segment in $S$), and
     `Metric.IsTotallyGeodesicallyConvex` (invariance under all local geodesic arcs on $[0, 1]$),
     with full hierarchy implications into `Metric.IsGeodesicallyConvex`.
2. **Partition splitting and extreme points for `Metric.geodesicConvexHull`**:
   - `Metric.geodesicConvexHull_split`: $\mathrm{conv}(S) =
     \mathrm{conv}(\mathrm{conv}(S \setminus T) \cup T)$ for $T \subseteq S$.
   - `Metric.geodesicExtremePoints`: points of $S$ avoiding strict interiors $t \in (0, 1)$ of
     geodesic segments between distinct points of $S$, proving
     `geodesicExtremePoints (geodesicConvexHull S) ⊆ S` on any metric space and evaluating
     `geodesicExtremePoints (Set.Icc (0 : ℝ) 1) = {0, 1}`.
3. **Metric cut locus (`Metric.intrinsicCutLocus`) and separation witnesses on `AddCircle`**:
   - `Metric.HasMultipleGeodesics`, `Metric.multiGeodesicSet`, and
     `Metric.intrinsicCutLocus x = closure (multiGeodesicSet x)`: symmetry, closedness, isometry
     equivariance, vanishing on `CAT(0)` spaces (`intrinsicCutLocus_eq_empty_of_isCATZeroSpace`),
     and antipodal witness on `AddCircle (2 : ℝ)` (`hasMultipleGeodesics_addCircle_two`) together
     with separation of weak vs. all-geodesics convexity.

## Main declarations

- `Metric.IsLocalGeodesicArc`, `TauCeti.IsGeodesicSegment.isLocalGeodesicArc`
- `Metric.IsWeaklyGeodesicallyConvex`, `Metric.IsUniquelyGeodesicallyConvex`,
  `Metric.IsTotallyGeodesicallyConvex`
- `Metric.geodesicConvexHull_split`, `Metric.geodesicExtremePoints`,
  `Metric.geodesicExtremePoints_geodesicConvexHull_subset`,
  `Metric.geodesicExtremePoints_Icc_zero_one`
- `Metric.HasMultipleGeodesics`, `Metric.multiGeodesicSet`, `Metric.intrinsicCutLocus`,
  `Metric.intrinsicCutLocus_eq_empty_of_isCATZeroSpace`,
  `Metric.hasMultipleGeodesics_addCircle_two`
-/

public section

open Set Topology

namespace Metric

/-! ### 1. Local Geodesic Arcs and the Intrinsic Convexity Hierarchy -/

section ConvexityNotions

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve $\gamma : \mathbb{R} \to X$ is a **local geodesic arc** of speed $L \ge 0$ from $x$ to
$y$ on $[0, 1]$ if $\gamma(0) = x$, $\gamma(1) = y$, and every $t \in [0, 1]$ admits
$\varepsilon > 0$ on which $d(\gamma(s_1), \gamma(s_2)) = L |s_1 - s_2|$ for $s_1, s_2 \in
[0, 1] \cap [t - \varepsilon, t + \varepsilon]$. -/
def IsLocalGeodesicArc (γ : ℝ → X) (x y : X) (L : ℝ) : Prop :=
  0 ≤ L ∧ γ 0 = x ∧ γ 1 = y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0,
      ∀ s₁ ∈ Icc (0 : ℝ) 1 ∩ Icc (t - ε) (t + ε),
      ∀ s₂ ∈ Icc (0 : ℝ) 1 ∩ Icc (t - ε) (t + ε),
        dist (γ s₁) (γ s₂) = L * |s₁ - s₂|

theorem isLocalGeodesicArc_def (γ : ℝ → X) (x y : X) (L : ℝ) :
    IsLocalGeodesicArc γ x y L =
      (0 ≤ L ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0,
          ∀ s₁ ∈ Icc (0 : ℝ) 1 ∩ Icc (t - ε) (t + ε),
          ∀ s₂ ∈ Icc (0 : ℝ) 1 ∩ Icc (t - ε) (t + ε),
            dist (γ s₁) (γ s₂) = L * |s₁ - s₂|) := by
  rfl

@[simp, grind =]
theorem isLocalGeodesicArc_iff {γ : ℝ → X} {x y : X} {L : ℝ} :
    IsLocalGeodesicArc γ x y L ↔
      0 ≤ L ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0,
          ∀ s₁ ∈ Icc (0 : ℝ) 1 ∩ Icc (t - ε) (t + ε),
          ∀ s₂ ∈ Icc (0 : ℝ) 1 ∩ Icc (t - ε) (t + ε),
            dist (γ s₁) (γ s₂) = L * |s₁ - s₂| := by
  rfl

/-- Every global shortest geodesic segment `TauCeti.IsGeodesicSegment γ x y` is a local geodesic
arc of speed `dist x y`. -/
theorem _root_.TauCeti.IsGeodesicSegment.isLocalGeodesicArc {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    IsLocalGeodesicArc γ x y (dist x y) := by
  refine ⟨dist_nonneg, hγ.source, hγ.target, fun _ _ ↦ ⟨1, zero_lt_one, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩⟩
  rw [hγ.dist_eq s₁ hs₁.1 s₂ hs₂.1, mul_comm]

/-- A subset $S \subseteq X$ is **weakly geodesically convex** (*metrically convex*) if every pair
of points $x, y \in S$ is joined by *at least one* geodesic segment contained in $S$. -/
def IsWeaklyGeodesicallyConvex (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S

theorem isWeaklyGeodesicallyConvex_def (S : Set X) :
    IsWeaklyGeodesicallyConvex S =
      (∀ x ∈ S, ∀ y ∈ S, ∃ γ : ℝ → X,
        TauCeti.IsGeodesicSegment γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) := by
  rfl

@[simp, grind =]
theorem isWeaklyGeodesicallyConvex_iff {S : Set X} :
    IsWeaklyGeodesicallyConvex S ↔
      ∀ x ∈ S, ∀ y ∈ S, ∃ γ : ℝ → X,
        TauCeti.IsGeodesicSegment γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
  rfl

theorem isWeaklyGeodesicallyConvex_empty : IsWeaklyGeodesicallyConvex (∅ : Set X) := by
  simp

theorem isWeaklyGeodesicallyConvex_singleton (x : X) :
    IsWeaklyGeodesicallyConvex ({x} : Set X) := by
  rw [isWeaklyGeodesicallyConvex_iff]
  intro a ha b hb
  rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
  exact ⟨fun _ ↦ x, TauCeti.isGeodesicSegment_const x, fun _ _ ↦ mem_singleton x⟩

/-- A subset $S \subseteq X$ is **uniquely geodesically convex** if every pair $x, y \in S$ is
joined by a geodesic segment in $S$ and any two geodesic segments in $S$ joining $x$ to $y$ agree
on $[0, 1]$. -/
def IsUniquelyGeodesicallyConvex (S : Set X) : Prop :=
  IsWeaklyGeodesicallyConvex S ∧
    ∀ ⦃x y : X⦄, x ∈ S → y ∈ S → ∀ ⦃γ₁ γ₂ : ℝ → X⦄,
      TauCeti.IsGeodesicSegment γ₁ x y → TauCeti.IsGeodesicSegment γ₂ x y →
      (∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S) → (∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ S) →
      EqOn γ₁ γ₂ (Icc 0 1)

theorem isUniquelyGeodesicallyConvex_def (S : Set X) :
    IsUniquelyGeodesicallyConvex S =
      (IsWeaklyGeodesicallyConvex S ∧
        ∀ ⦃x y : X⦄, x ∈ S → y ∈ S → ∀ ⦃γ₁ γ₂ : ℝ → X⦄,
          TauCeti.IsGeodesicSegment γ₁ x y → TauCeti.IsGeodesicSegment γ₂ x y →
          (∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S) → (∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ S) →
          EqOn γ₁ γ₂ (Icc 0 1)) := by
  rfl

@[simp, grind =]
theorem isUniquelyGeodesicallyConvex_iff {S : Set X} :
    IsUniquelyGeodesicallyConvex S ↔
      IsWeaklyGeodesicallyConvex S ∧
        ∀ ⦃x y : X⦄, x ∈ S → y ∈ S → ∀ ⦃γ₁ γ₂ : ℝ → X⦄,
          TauCeti.IsGeodesicSegment γ₁ x y → TauCeti.IsGeodesicSegment γ₂ x y →
          (∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S) → (∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ S) →
          EqOn γ₁ γ₂ (Icc 0 1) := by
  rfl

theorem IsUniquelyGeodesicallyConvex.isWeaklyGeodesicallyConvex {S : Set X}
    (hS : IsUniquelyGeodesicallyConvex S) : IsWeaklyGeodesicallyConvex S :=
  hS.1

/-- A subset $S \subseteq X$ is **totally geodesically convex** if every local geodesic arc on
$[0, 1]$ with endpoints in $S$ lies wholly in $S$. -/
def IsTotallyGeodesicallyConvex (S : Set X) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄ ⦃L : ℝ⦄,
    IsLocalGeodesicArc γ x y L → x ∈ S → y ∈ S → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S

theorem isTotallyGeodesicallyConvex_def (S : Set X) :
    IsTotallyGeodesicallyConvex S =
      (∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄ ⦃L : ℝ⦄,
        IsLocalGeodesicArc γ x y L → x ∈ S → y ∈ S → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) := by
  rfl

@[simp, grind =]
theorem isTotallyGeodesicallyConvex_iff {S : Set X} :
    IsTotallyGeodesicallyConvex S ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄ ⦃L : ℝ⦄,
        IsLocalGeodesicArc γ x y L → x ∈ S → y ∈ S → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
  rfl

theorem isTotallyGeodesicallyConvex_empty : IsTotallyGeodesicallyConvex (∅ : Set X) := by
  simp

theorem isTotallyGeodesicallyConvex_univ : IsTotallyGeodesicallyConvex (univ : Set X) := by
  simp

/-- Total geodesic convexity implies all-geodesics convexity (`Metric.IsGeodesicallyConvex`). -/
theorem IsTotallyGeodesicallyConvex.isGeodesicallyConvex {S : Set X}
    (hS : IsTotallyGeodesicallyConvex S) : IsGeodesicallyConvex S :=
  isGeodesicallyConvex_iff.mpr fun _ _ _ hγ hx hy t ht ↦
    isTotallyGeodesicallyConvex_iff.mp hS hγ.isLocalGeodesicArc hx hy t ht

/-- In a geodesic space, all-geodesics convexity implies weak (metric) geodesic convexity. -/
theorem IsGeodesicallyConvex.isWeaklyGeodesicallyConvex [TauCeti.IsGeodesicSpace X] {S : Set X}
    (hS : IsGeodesicallyConvex S) : IsWeaklyGeodesicallyConvex S := by
  rw [isWeaklyGeodesicallyConvex_iff]
  intro x hx y hy
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  exact ⟨γ, hγ, isGeodesicallyConvex_iff.mp hS hγ hx hy⟩

/-- **Partition-splitting identity for `Metric.geodesicConvexHull`**: for every $T \subseteq S$,
$\mathrm{conv}(S) = \mathrm{conv}(\mathrm{conv}(S \setminus T) \cup T)$. -/
theorem geodesicConvexHull_split {S T : Set X} (hT : T ⊆ S) :
    geodesicConvexHull S = geodesicConvexHull (geodesicConvexHull (S \ T) ∪ T) := by
  apply Subset.antisymm
  · refine geodesicConvexHull_min ?_ (isGeodesicallyConvex_geodesicConvexHull _)
    refine (sdiff_union_of_subset hT).symm.subset.trans ?_
    exact (union_subset_union_left T (subset_geodesicConvexHull (S \ T))).trans
      (subset_geodesicConvexHull _)
  · refine geodesicConvexHull_min ?_ (isGeodesicallyConvex_geodesicConvexHull S)
    exact union_subset (geodesicConvexHull_mono sdiff_subset)
      (hT.trans (subset_geodesicConvexHull S))

end ConvexityNotions

/-! ### 2. Intrinsic Extreme Points -/

section ExtremeMetric

variable {X : Type*} [MetricSpace X]

/-- The set of **intrinsic extreme points** $\mathrm{ext}(S)$ of $S \subseteq X$: points $p \in S$
that do not lie at any strict interior parameter $t \in (0, 1)$ of any geodesic segment joining
two distinct points $x \neq y$ in $S$. -/
def geodesicExtremePoints (S : Set X) : Set X :=
  {p ∈ S | ¬ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
    ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧ ∃ t ∈ Ioo (0 : ℝ) 1, γ t = p}

theorem geodesicExtremePoints_def (S : Set X) :
    geodesicExtremePoints S =
      {p ∈ S | ¬ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
        ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧ ∃ t ∈ Ioo (0 : ℝ) 1, γ t = p} := by
  rfl

@[simp, grind =]
theorem mem_geodesicExtremePoints_iff {S : Set X} {p : X} :
    p ∈ geodesicExtremePoints S ↔
      p ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∀ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y → ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ p := by
  simp [geodesicExtremePoints_def]

theorem geodesicExtremePoints_subset (S : Set X) : geodesicExtremePoints S ⊆ S :=
  fun _ hp ↦ (mem_geodesicExtremePoints_iff.mp hp).1

@[simp]
theorem geodesicExtremePoints_empty : geodesicExtremePoints (∅ : Set X) = ∅ := by
  ext x; simp

@[simp]
theorem geodesicExtremePoints_singleton (x : X) :
    geodesicExtremePoints ({x} : Set X) = {x} := by
  ext p
  simp only [mem_geodesicExtremePoints_iff, mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun a ha b hb hab ↦ absurd (ha.trans hb.symm) hab⟩⟩

/-- Removing an intrinsic extreme point from an all-geodesics convex set preserves all-geodesics
convexity. -/
theorem IsGeodesicallyConvex.diff_singleton_of_mem_geodesicExtremePoints {S : Set X}
    (hS : IsGeodesicallyConvex S) {p : X} (hp : p ∈ geodesicExtremePoints S) :
    IsGeodesicallyConvex (S \ {p}) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  refine ⟨isGeodesicallyConvex_iff.mp hS hγ hx.1 hy.1 t ht, ?_⟩
  rw [mem_singleton_iff]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hγ.source]; exact hx.2
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [hγ.target]; exact hy.2
    · by_cases hxy : x = y
      · subst hxy
        have hd := hγ.dist_source_apply ht
        rw [dist_self, mul_zero, dist_eq_zero] at hd
        exact hd ▸ hx.2
      · exact (mem_geodesicExtremePoints_iff.mp hp).2 x hx.1 y hy.1 hxy γ hγ t ⟨ht0, ht1⟩

/-- **Extreme points of the all-geodesics convex hull lie in the generating set**:
$\mathrm{ext}(\mathrm{conv}(S)) \subseteq S$ for every subset $S \subseteq X$ of any metric
space. -/
theorem geodesicExtremePoints_geodesicConvexHull_subset (S : Set X) :
    geodesicExtremePoints (geodesicConvexHull S) ⊆ S := by
  intro p hp
  by_contra hpS
  have hconv : IsGeodesicallyConvex (geodesicConvexHull S \ {p}) :=
    (isGeodesicallyConvex_geodesicConvexHull S).diff_singleton_of_mem_geodesicExtremePoints hp
  have hsub : S ⊆ geodesicConvexHull S \ {p} := fun z hz ↦
    ⟨subset_geodesicConvexHull S hz, fun hzp ↦ hpS (mem_singleton_iff.mp hzp ▸ hz)⟩
  exact (geodesicConvexHull_min hsub hconv (geodesicExtremePoints_subset _ hp)).2 rfl

/-- Concrete evaluation on $[0, 1] \subseteq \mathbb{R}$: the intrinsic extreme points of
$[0, 1]$ are precisely $\{0, 1\}$. -/
theorem geodesicExtremePoints_Icc_zero_one :
    geodesicExtremePoints (Icc (0 : ℝ) 1) = {0, 1} := by
  ext p
  simp only [mem_geodesicExtremePoints_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hext⟩
    by_contra hne
    push Not at hne
    have hp0 : 0 < p := lt_of_le_of_ne hp.1 hne.1.symm
    have hp1 : p < 1 := lt_of_le_of_ne hp.2 hne.2
    have hseg : TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 :=
      TauCeti.isGeodesicSegment_lineMap 0 1
    refine hext 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_ne_one
      (AffineMap.lineMap 0 1) hseg p ⟨hp0, hp1⟩ ?_
    simp [AffineMap.lineMap_apply]
  · have hpair : ∀ q : ℝ, q = 0 ∨ q = 1 →
        q ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≠ y →
          ∀ γ : ℝ → ℝ, TauCeti.IsGeodesicSegment γ x y → ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ q := by
      intro q hq
      refine ⟨by rcases hq with rfl | rfl <;> simp, fun x hx y hy hxy γ hγ t ht hγt ↦ ?_⟩
      have heq := hγ.eq_lineMap ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [AffineMap.lineMap_apply_ring] at heq
      rcases hq with rfl | rfl
      · have hpos : 0 < (1 - t) * x + t * y := by
          rcases eq_or_lt_of_le hx.1 with rfl | hx0
          · have hy0 : 0 < y := lt_of_le_of_ne hy.1 hxy
            nlinarith [ht.1, ht.2]
          · nlinarith [ht.1, ht.2, hy.1]
        linarith
      · have hlt1 : (1 - t) * x + t * y < 1 := by
          rcases eq_or_lt_of_le hx.2 with rfl | hx1
          · have hy1 : y < 1 := lt_of_le_of_ne hy.2 hxy.symm
            nlinarith [ht.1, ht.2]
          · nlinarith [ht.1, ht.2, hy.2]
        linarith
    exact hpair p

end ExtremeMetric

/-! ### 3. Metric Cut Locus and Concrete Separation Witnesses -/

section CutLocus

variable {X : Type*} [PseudoMetricSpace X]

/-- Two distinct shortest paths exist from `x` to `y` if there are two geodesic segments from `x`
to `y` that do not coincide on `[0, 1]`. -/
def HasMultipleGeodesics (x y : X) : Prop :=
  ∃ γ₁ γ₂ : ℝ → X,
    TauCeti.IsGeodesicSegment γ₁ x y ∧ TauCeti.IsGeodesicSegment γ₂ x y ∧ ¬ EqOn γ₁ γ₂ (Icc 0 1)

theorem hasMultipleGeodesics_def (x y : X) :
    HasMultipleGeodesics x y =
      (∃ γ₁ γ₂ : ℝ → X, TauCeti.IsGeodesicSegment γ₁ x y ∧
        TauCeti.IsGeodesicSegment γ₂ x y ∧ ¬ EqOn γ₁ γ₂ (Icc 0 1)) := by
  rfl

@[simp, grind =]
theorem hasMultipleGeodesics_iff {x y : X} :
    HasMultipleGeodesics x y ↔
      ∃ γ₁ γ₂ : ℝ → X, TauCeti.IsGeodesicSegment γ₁ x y ∧
        TauCeti.IsGeodesicSegment γ₂ x y ∧ ¬ EqOn γ₁ γ₂ (Icc 0 1) := by
  rfl

theorem hasMultipleGeodesics_comm {x y : X} :
    HasMultipleGeodesics x y ↔ HasMultipleGeodesics y x := by
  have aux : ∀ {a b : X}, HasMultipleGeodesics a b → HasMultipleGeodesics b a := by
    intro a b h
    rw [hasMultipleGeodesics_iff] at h ⊢
    rcases h with ⟨γ₁, γ₂, h₁, h₂, hne⟩
    refine ⟨fun t ↦ γ₁ (1 - t), fun t ↦ γ₂ (1 - t), h₁.reverse, h₂.reverse, fun heq ↦ hne ?_⟩
    intro t ht
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using heq h1t
  exact ⟨aux, aux⟩

/-- Set of points $y \in X$ joined to $x$ by at least two distinct geodesic segments. -/
def multiGeodesicSet (x : X) : Set X :=
  {y : X | HasMultipleGeodesics x y}

theorem multiGeodesicSet_def (x : X) :
    multiGeodesicSet x = {y : X | HasMultipleGeodesics x y} := by
  rfl

@[simp, grind =]
theorem mem_multiGeodesicSet_iff {x y : X} :
    y ∈ multiGeodesicSet x ↔ HasMultipleGeodesics x y := by
  rfl

/-- Poincaré's **intrinsic metric cut locus** $C(x) = \overline{\{y \in X \mid
\mathrm{HasMultipleGeodesics}(x, y)\}}$ of a basepoint $x \in X$: the closure of the set of points
joined to $x$ by more than one shortest geodesic segment. -/
def intrinsicCutLocus (x : X) : Set X :=
  closure (multiGeodesicSet x)

theorem intrinsicCutLocus_def (x : X) :
    intrinsicCutLocus x = closure (multiGeodesicSet x) := by
  rfl

theorem subset_intrinsicCutLocus (x : X) :
    multiGeodesicSet x ⊆ intrinsicCutLocus x :=
  subset_closure

theorem isClosed_intrinsicCutLocus (x : X) :
    IsClosed (intrinsicCutLocus x) :=
  isClosed_closure

/-- Isometric equivariance of `Metric.intrinsicCutLocus`. -/
theorem _root_.IsometryEquiv.image_intrinsicCutLocus {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (x : X) :
    e '' intrinsicCutLocus x = intrinsicCutLocus (e x) := by
  have hmulti : e '' multiGeodesicSet x = multiGeodesicSet (e x) := by
    ext y
    simp only [mem_image, mem_multiGeodesicSet_iff, hasMultipleGeodesics_iff]
    constructor
    · rintro ⟨z, ⟨γ₁, γ₂, h₁, h₂, hne⟩, rfl⟩
      refine ⟨e ∘ γ₁, e ∘ γ₂, h₁.comp_isometry e.isometry, h₂.comp_isometry e.isometry,
        fun heq ↦ hne fun t ht ↦ e.injective (heq ht)⟩
    · rintro ⟨γ₁, γ₂, h₁, h₂, hne⟩
      refine ⟨e.symm y, ⟨e.symm ∘ γ₁, e.symm ∘ γ₂, ?_, ?_, fun heq ↦ hne fun t ht ↦ ?_⟩,
        e.apply_symm_apply y⟩
      · simpa using h₁.comp_isometry e.symm.isometry
      · simpa using h₂.comp_isometry e.symm.isometry
      · have := congrArg e (heq ht)
        simpa using this
  rw [intrinsicCutLocus_def, intrinsicCutLocus_def, ← hmulti]
  simpa using e.toHomeomorph.image_closure (multiGeodesicSet x)

end CutLocus

section CutLocusMetricAndCircle

theorem not_hasMultipleGeodesics_self {X : Type*} [MetricSpace X] (x : X) :
    ¬ HasMultipleGeodesics x x := by
  rw [hasMultipleGeodesics_iff]
  rintro ⟨γ₁, γ₂, h₁, h₂, hne⟩
  apply hne
  intro t ht
  have d1 := h₁.dist_source_apply ht
  have d2 := h₂.dist_source_apply ht
  rw [dist_self, mul_zero, dist_eq_zero] at d1 d2
  exact d1.symm.trans d2

/-- On any `CAT(0)` metric space (where geodesic segments between any two points are unique), the
intrinsic cut locus of every point is empty. -/
@[simp]
theorem intrinsicCutLocus_eq_empty_of_isCATZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (x : X) :
    intrinsicCutLocus x = ∅ := by
  have hempty : multiGeodesicSet x = ∅ := by
    ext y
    simp only [mem_multiGeodesicSet_iff, hasMultipleGeodesics_iff, mem_empty_iff_false, iff_false]
    rintro ⟨γ₁, γ₂, h₁, h₂, hne⟩
    exact hne (h₁.eqOn h₂)
  rw [intrinsicCutLocus_def, hempty, closure_empty]

private lemma norm_coe_addCircle_two_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    ‖(u : AddCircle (2 : ℝ))‖ = |u| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (2 : ℝ)) (by norm_num)).mpr (by norm_num; exact hu)

private lemma isGeodesicSegment_addCircle_pos :
    TauCeti.IsGeodesicSegment (fun t : ℝ ↦ (t : AddCircle (2 : ℝ)))
      (0 : AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ)) := by
  have hd01 : dist (0 : AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ)) = 1 := by
    rw [dist_zero_left]
    simpa using (AddCircle.norm_half_period_eq (p := (2 : ℝ)))
  refine TauCeti.isGeodesicSegment_of_dist_le (by simp) (by simp) fun s hs t ht hst ↦ ?_
  rw [hd01, mul_one, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  have hle : |(s - t : ℝ)| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    linarith [hs.1, ht.2]
  rw [norm_coe_addCircle_two_of_abs_le_one hle, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]

private lemma isGeodesicSegment_addCircle_neg :
    TauCeti.IsGeodesicSegment (fun t : ℝ ↦ ((-t : ℝ) : AddCircle (2 : ℝ)))
      (0 : AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ)) := by
  have hd01 : dist (0 : AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ)) = 1 := by
    rw [dist_zero_left]
    simpa using (AddCircle.norm_half_period_eq (p := (2 : ℝ)))
  have htarget : ((-1 : ℝ) : AddCircle (2 : ℝ)) = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    exact QuotientAddGroup.eq.mpr ⟨1, by norm_num⟩
  refine TauCeti.isGeodesicSegment_of_dist_le (by simp) htarget fun s hs t ht hst ↦ ?_
  rw [hd01, mul_one, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  have hsub : (-s - -t : ℝ) = t - s := by ring
  rw [hsub]
  have hle : |(t - s : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith [hs.1, ht.2]
  rw [norm_coe_addCircle_two_of_abs_le_one hle, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Concrete non-vacuity witness on `AddCircle (2 : ℝ)`: the antipode `1` is joined to `0` by two
distinct shortest paths $t \mapsto [t]$ and $t \mapsto [-t]$. -/
theorem hasMultipleGeodesics_addCircle_two :
    HasMultipleGeodesics (0 : AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ)) := by
  rw [hasMultipleGeodesics_iff]
  refine ⟨fun t : ℝ ↦ (t : AddCircle (2 : ℝ)), fun t : ℝ ↦ ((-t : ℝ) : AddCircle (2 : ℝ)),
    isGeodesicSegment_addCircle_pos, isGeodesicSegment_addCircle_neg, fun heq ↦ ?_⟩
  have hhalf : ((1 / 2 : ℝ) : AddCircle (2 : ℝ)) = ((-(1 / 2) : ℝ) : AddCircle (2 : ℝ)) :=
    heq ⟨by norm_num, by norm_num⟩
  have hmem := QuotientAddGroup.eq.mp hhalf
  rcases hmem with ⟨k, hk⟩
  dsimp at hk
  rw [zsmul_eq_mul] at hk
  have h1 : (k : ℝ) < 0 := by nlinarith
  have h2 : (-1 : ℝ) < k := by nlinarith
  have hk_lt : k < 0 := Int.cast_lt_zero.mp h1
  have hk_gt : -1 < k := by exact_mod_cast h2
  omega

/-- The antipode `1` lies in `Metric.intrinsicCutLocus 0` on `AddCircle (2 : ℝ)`. -/
theorem mem_intrinsicCutLocus_addCircle_two :
    ((1 : ℝ) : AddCircle (2 : ℝ)) ∈ intrinsicCutLocus (0 : AddCircle (2 : ℝ)) :=
  subset_intrinsicCutLocus _ (mem_multiGeodesicSet_iff.mpr hasMultipleGeodesics_addCircle_two)

/-- Concrete separation of weak (metric) convexity from all-geodesics (`ag`) convexity on
`AddCircle (2 : ℝ)`: the upper semicircle `{[u] | u ∈ [0, 1]}` is weakly geodesically convex,
whereas it fails `IsGeodesicallyConvex` because the lower semicircle `t ↦ [-t]` leaves it at
`t = 1/2`. -/
theorem isWeaklyGeodesicallyConvex_and_not_isGeodesicallyConvex_addCircle_two :
    let S : Set (AddCircle (2 : ℝ)) := (fun u : ℝ ↦ (u : AddCircle (2 : ℝ))) '' Icc 0 1
    IsWeaklyGeodesicallyConvex S ∧ ¬ IsGeodesicallyConvex S := by
  intro S
  refine ⟨?_, ?_⟩
  · rw [isWeaklyGeodesicallyConvex_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨fun t : ℝ ↦ ((AffineMap.lineMap a b t : ℝ) : AddCircle (2 : ℝ)), ?_, fun t ht ↦ ?_⟩
    · refine TauCeti.isGeodesicSegment_of_dist_le (by simp) (by simp) fun s hs t ht hst ↦ ?_
      have hab : |a - b| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith [ha.2, hb.1], by linarith [hb.2, ha.1]⟩
      have hdab : dist (a : AddCircle (2 : ℝ)) (b : AddCircle (2 : ℝ)) = |a - b| := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
        exact norm_coe_addCircle_two_of_abs_le_one hab
      rw [hdab, dist_eq_norm, ← QuotientAddGroup.mk_sub]
      have hlin : AffineMap.lineMap a b s - AffineMap.lineMap a b t = (t - s) * (a - b) := by
        simp [AffineMap.lineMap_apply_ring]
        ring
      rw [hlin]
      have hle : |(t - s) * (a - b)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
        have hts : t - s ≤ 1 := by linarith [hs.1, ht.2]
        nlinarith [abs_nonneg (a - b), sub_nonneg.mpr hst]
      rw [norm_coe_addCircle_two_of_abs_le_one hle, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
    · refine ⟨AffineMap.lineMap a b t, ?_, rfl⟩
      rw [AffineMap.lineMap_apply_ring]
      exact ⟨by nlinarith [ha.1, hb.1, ht.1, ht.2], by nlinarith [ha.2, hb.2, ht.1, ht.2]⟩
  · intro hconv
    have h0 : (0 : AddCircle (2 : ℝ)) ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have h1 : ((1 : ℝ) : AddCircle (2 : ℝ)) ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hmem := isGeodesicallyConvex_iff.mp hconv isGeodesicSegment_addCircle_neg h0 h1 (1 / 2)
      ⟨by norm_num, by norm_num⟩
    rcases hmem with ⟨u, hu, heq⟩
    have heq' : (u : AddCircle (2 : ℝ)) = ((-(1 / 2) : ℝ) : AddCircle (2 : ℝ)) := heq
    rcases QuotientAddGroup.eq.mp heq' with ⟨k, hk⟩
    dsimp at hk
    rw [zsmul_eq_mul] at hk
    have hk1 : (k : ℝ) < 0 := by nlinarith [hu.1]
    have hk2 : (-1 : ℝ) < k := by nlinarith [hu.2]
    have hlt : k < 0 := Int.cast_lt_zero.mp hk1
    have hgt : -1 < k := by exact_mod_cast hk2
    omega

end CutLocusMetricAndCircle

end Metric
