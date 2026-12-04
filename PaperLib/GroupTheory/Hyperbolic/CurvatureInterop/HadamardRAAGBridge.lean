module

public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.BusemannSpace
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.GroupTheory.Amenable.CrossStackInterop.MeanFolnerBridge
public import PaperLib.GroupTheory.Geometric.GraphProduct.Basic
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.GroupTheory.GeometricHyperbolic.QuasiIsometryGrowth

/-!
# Curvature and Geometric Group Theory Bridge: CAT(0) Spaces, Švarc–Milnor, and RAAGs

This module bridges nonpositive metric curvature (`CAT0MetricSpace`, `TauCeti.IsCATZeroSpace`,
`Metric.IsBusemannSpace`, `Metric.catZeroProj`, and `Metric.circumcenter`), geometric group
actions (`MulAction.IsGeometricSMul`, word-metric quasi-isometries via the Švarc–Milnor lemma),
and the amenability dichotomy for graph products and right-angled Artin groups
(`SimpleGraph.GraphProduct`, `SimpleGraph.RightAngledArtinGroup`).

## Main declarations

* `GroupTheory.Hyperbolic.CurvatureInterop.CAT0MetricSpace`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0MetricSpace_iff_isCATZeroSpace`,
  `GroupTheory.Hyperbolic.CurvatureInterop.instCAT0MetricSpaceOfInnerProductSpace`,
  `GroupTheory.Hyperbolic.CurvatureInterop.CAT0MetricSpace.toIsCATZeroSpace`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0_implies_busemannSpace`:
  complete $\mathrm{CAT}(0)$ (Hadamard) geodesic metric spaces axiomatized by the Bruhat–Tits
  midpoint parallelogram inequality, proved equivalent to
  `CompleteSpace X ∧ TauCeti.IsCATZeroSpace X`, instantiated on all complete real inner product
  spaces, and implying `Metric.IsBusemannSpace X`.
* `GroupTheory.Hyperbolic.CurvatureInterop.cat0_unique_geodesicSegment`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0_convexOn_dist`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0NearestPointProj`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0NearestPointProj_mem`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0NearestPointProj_dist_le`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0NearestPointProj_eq_self`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0NearestPointProj_idemp`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0NearestPointProj_eq_of_dist_le`,
  `GroupTheory.Hyperbolic.CurvatureInterop.cat0NearestPointProj_lipschitzWith_one`,
  `GroupTheory.Hyperbolic.CurvatureInterop.bruhatTits_fixedPoint_of_boundedOrbit`:
  uniqueness of geodesics, convexity of the distance function, $1$-Lipschitz nearest-point
  projection onto closed geodesically convex subsets, and the Bruhat–Tits circumcenter fixed-point
  theorem for isometric group actions with bounded orbits.
* `GroupTheory.Hyperbolic.CurvatureInterop.svarcMilnor_wordMetric_quasiIsometry`,
  `GroupTheory.Hyperbolic.CurvatureInterop.svarcMilnor_cat0_subexponentialGrowth_amenable`:
  the Švarc–Milnor fundamental lemma (proper cobounded isometric actions yield finite generation
  and word-metric quasi-isometries) and coarse invariance of subexponential growth and amenability.
* `GroupTheory.Hyperbolic.CurvatureInterop.raagFreeTwoEmbedding`,
  `GroupTheory.Hyperbolic.CurvatureInterop.raagFreeTwoEmbedding_of_zero`,
  `GroupTheory.Hyperbolic.CurvatureInterop.raagFreeTwoEmbedding_of_one`,
  `GroupTheory.Hyperbolic.CurvatureInterop.raagFreeTwoEmbedding_injective`,
  `GroupTheory.Hyperbolic.CurvatureInterop.raag_amenable_iff_completeGraph`,
  `GroupTheory.Hyperbolic.CurvatureInterop.raag_discreteMean_iff_completeGraph`,
  `GroupTheory.Hyperbolic.CurvatureInterop.raag_elementaryAmenable_iff_completeGraph`,
  `GroupTheory.Hyperbolic.CurvatureInterop.graphProductTopEquivPi`,
  `GroupTheory.Hyperbolic.CurvatureInterop.graphProductTopEquivPi_of`,
  `GroupTheory.Hyperbolic.CurvatureInterop.graphProductTopEquivPi_symm_mulSingle`,
  `GroupTheory.Hyperbolic.CurvatureInterop.graphProduct_top_elementaryAmenable`:
  canonical embedding of `FreeGroup (Fin 2)` into any right-angled Artin group $A(\Gamma)$ with
  non-adjacent vertices, sharp characterization that $A(\Gamma)$ is amenable if and only if
  $\Gamma = \top$, and complete-graph product isomorphism and amenability.
* `GroupTheory.Hyperbolic.CurvatureInterop.witness_cat0MetricSpace_real`,
  `GroupTheory.Hyperbolic.CurvatureInterop.witness_cat0MetricSpace_euclideanTwo`,
  `GroupTheory.Hyperbolic.CurvatureInterop.witness_not_cat0MetricSpace_int`,
  `GroupTheory.Hyperbolic.CurvatureInterop.witness_svarcMilnor_int_real`,
  `GroupTheory.Hyperbolic.CurvatureInterop.witness_raag_amenability_dichotomy`:
  non-degenerate witnesses under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal Pointwise

universe u v w

namespace GroupTheory.Hyperbolic.CurvatureInterop

/-! ### 1. Complete $\mathrm{CAT}(0)$ Spaces, Busemann Curvature, Projection, and Bruhat–Tits -/

section CAT0Geometry

/-- A **complete $\mathrm{CAT}(0)$ (Hadamard) metric space** is a complete geodesic metric space
satisfying the Bruhat–Tits midpoint parallelogram inequality: for every metric midpoint $m$ of
$y$ and $z$ and every $x \in X$,
$$d(x, m)^2 + \frac{1}{4} d(y, z)^2 \le \frac{1}{2} d(x, y)^2 + \frac{1}{2} d(x, z)^2.$$ -/
class CAT0MetricSpace (X : Type u) [MetricSpace X] : Prop extends
    CompleteSpace X, TauCeti.IsGeodesicSpace X where
  /-- Bruhat–Tits midpoint parallelogram inequality. -/
  bruhatTits_parallelogram :
    ∀ {x y z m : X}, IsMetricMidpoint y m z →
      dist x m ^ 2 + (1 / 4 : ℝ) * dist y z ^ 2 ≤
        (1 / 2 : ℝ) * dist x y ^ 2 + (1 / 2 : ℝ) * dist x z ^ 2

/-- `CAT0MetricSpace X` is equivalent to `CompleteSpace X ∧ TauCeti.IsCATZeroSpace X`. -/
theorem cat0MetricSpace_iff_isCATZeroSpace {X : Type u} [MetricSpace X] :
    CAT0MetricSpace X ↔ CompleteSpace X ∧ TauCeti.IsCATZeroSpace X := by
  refine ⟨fun h ↦ ⟨h.toCompleteSpace,
    { toIsGeodesicSpace := h.toIsGeodesicSpace
      dist_sq_le_of_dist_eq_half := fun {y z m} hym hmz x ↦ by
        have hmid : IsMetricMidpoint y m z :=
          (Metric.mem_midpointSet_iff (x := y) (y := z) (z := m)).mp
            ((Metric.mem_midpointSet_iff_dist (x := y) (y := z) (z := m)).mpr ⟨hym, hmz⟩)
        linarith [h.bruhatTits_parallelogram (x := x) hmid] }⟩,
    fun ⟨hcomp, hcat⟩ ↦
      { toCompleteSpace := hcomp
        toIsGeodesicSpace := hcat.toIsGeodesicSpace
        bruhatTits_parallelogram := fun {x y z m} hmid ↦ by
          obtain ⟨hym, hmz⟩ := (Metric.mem_midpointSet_iff_dist (x := y) (y := z) (z := m)).mp
            ((Metric.mem_midpointSet_iff (x := y) (y := z) (z := m)).mpr hmid)
          linarith [hcat.dist_sq_le_of_dist_eq_half hym hmz x] }⟩

/-- Every complete real inner product space (Hilbert space) is a complete $\mathrm{CAT}(0)$ metric
space. -/
instance instCAT0MetricSpaceOfInnerProductSpace {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : CAT0MetricSpace E :=
  cat0MetricSpace_iff_isCATZeroSpace.mpr ⟨inferInstance, inferInstance⟩

/-- Extract `TauCeti.IsCATZeroSpace X` from `CAT0MetricSpace X`. -/
theorem CAT0MetricSpace.toIsCATZeroSpace {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X] :
    TauCeti.IsCATZeroSpace X :=
  (cat0MetricSpace_iff_isCATZeroSpace.mp h).2

/-- **Nonpositive Curvature Comparison Bridge**: every complete $\mathrm{CAT}(0)$ metric space is a
Busemann nonpositively curved geodesic space (`Metric.IsBusemannSpace X`). -/
theorem cat0_implies_busemannSpace {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X] :
    IsBusemannSpace X := by
  let _ : TauCeti.IsCATZeroSpace X := h.toIsCATZeroSpace
  exact TauCeti.IsCATZeroSpace.toIsBusemannSpace

/-- **Uniqueness of Geodesic Segments**: any two constant-speed minimizing geodesic segments
joining $x$ to $y$ in a `CAT0MetricSpace` agree on $[0, 1]$. -/
theorem cat0_unique_geodesicSegment {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {γ₁ γ₂ : ℝ → X} {x y : X} (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  let _ : TauCeti.IsCATZeroSpace X := h.toIsCATZeroSpace
  exact hγ₁.eqOn hγ₂

/-- **Convexity of the Metric**: along any two constant-speed minimizing geodesic segments
$\gamma_1, \gamma_2$ in a `CAT0MetricSpace`, the distance $t \mapsto d(\gamma_1(t), \gamma_2(t))$
is convex on $[0, 1]$. -/
theorem cat0_convexOn_dist {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {γ₁ γ₂ : ℝ → X} {x₁ y₁ x₂ y₂ : X} (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x₁ y₁)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x₂ y₂) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ dist (γ₁ t) (γ₂ t)) := by
  let _ : TauCeti.IsCATZeroSpace X := h.toIsCATZeroSpace
  exact hγ₁.convexOn_dist hγ₂

/-- Nearest-point projection onto a nonempty closed geodesically convex subset $C$ of a complete
$\mathrm{CAT}(0)$ metric space. -/
def cat0NearestPointProj {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) : X :=
  @Metric.catZeroProj X _ h.toIsCATZeroSpace C hC_ne hC_closed.isComplete hC_conv x

/-- The nearest-point projection `cat0NearestPointProj` lands in $C$. -/
theorem cat0NearestPointProj_mem {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) :
    cat0NearestPointProj hC_ne hC_closed hC_conv x ∈ C :=
  @Metric.catZeroProj_mem X _ h.toIsCATZeroSpace C hC_ne hC_closed.isComplete hC_conv x

/-- The nearest-point projection `cat0NearestPointProj` minimizes distance to $C$. -/
theorem cat0NearestPointProj_dist_le {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) {c : X} (hc : c ∈ C) :
    dist x (cat0NearestPointProj hC_ne hC_closed hC_conv x) ≤ dist x c :=
  @Metric.dist_catZeroProj_le X _ h.toIsCATZeroSpace C hC_ne hC_closed.isComplete hC_conv x c hc

/-- Points already in $C$ are fixed by `cat0NearestPointProj`. -/
@[simp]
theorem cat0NearestPointProj_eq_self {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) {x : X} (hx : x ∈ C) :
    cat0NearestPointProj hC_ne hC_closed hC_conv x = x :=
  @Metric.catZeroProj_eq_self X _ h.toIsCATZeroSpace C hC_ne hC_closed.isComplete hC_conv x hx

/-- The nearest-point projection `cat0NearestPointProj` is idempotent. -/
@[simp]
theorem cat0NearestPointProj_idemp {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) :
    cat0NearestPointProj hC_ne hC_closed hC_conv
      (cat0NearestPointProj hC_ne hC_closed hC_conv x) =
        cat0NearestPointProj hC_ne hC_closed hC_conv x :=
  cat0NearestPointProj_eq_self hC_ne hC_closed hC_conv
    (cat0NearestPointProj_mem hC_ne hC_closed hC_conv x)

/-- Uniqueness characterization of `cat0NearestPointProj`: any distance minimizer in $C$ equals
`cat0NearestPointProj`. -/
theorem cat0NearestPointProj_eq_of_dist_le {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) {x p : X} (hpC : p ∈ C)
    (hmin : ∀ c ∈ C, dist x p ≤ dist x c) :
    p = cat0NearestPointProj hC_ne hC_closed hC_conv x :=
  @Metric.eq_catZeroProj_of_dist_le X _ h.toIsCATZeroSpace C hC_ne hC_closed.isComplete hC_conv
    x p hpC hmin

/-- **1-Lipschitz Contraction of Nearest-Point Projection**: in a complete $\mathrm{CAT}(0)$ metric
space, the nearest-point projection onto any nonempty closed geodesically convex subset is
$1$-Lipschitz. -/
theorem cat0NearestPointProj_lipschitzWith_one {X : Type u} [MetricSpace X] [h : CAT0MetricSpace X]
    {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) :
    LipschitzWith 1 (cat0NearestPointProj hC_ne hC_closed hC_conv) :=
  @Metric.lipschitzWith_one_catZeroProj X _ h.toIsCATZeroSpace C hC_ne hC_closed.isComplete hC_conv

/-- **Bruhat–Tits Fixed-Point Theorem**: every group $G$ acting by isometries on a complete
$\mathrm{CAT}(0)$ metric space $X$ with a bounded orbit fixes a common point $c \in X$ (namely the
unique circumcenter of the orbit). -/
theorem bruhatTits_fixedPoint_of_boundedOrbit {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [h : CAT0MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    {x₀ : X} (horb : Bornology.IsBounded (MulAction.orbit G x₀)) :
    ∃ c : X, ∀ g : G, g • c = c := by
  let _ : TauCeti.IsCATZeroSpace X := h.toIsCATZeroSpace
  exact TauCeti.IsCATZeroSpace.exists_fixedPoint_of_isBounded_orbit horb

end CAT0Geometry

/-! ### 2. Švarc–Milnor Fundamental Lemma and Coarse Amenability Transfer -/

section SvarcMilnorBridge

/-- **Švarc–Milnor Fundamental Lemma**: if a group $G$ acts geometrically (isometrically,
metrically properly, and coboundedly) on a geodesic metric space $X$, then $G$ is finitely
generated (`Group.FG G`) and $(G, d_T)$ is quasi-isometric to $X$ for every finite generating set
$T \subseteq G$. -/
theorem svarcMilnor_wordMetric_quasiIsometry {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] [MulAction G X] [MulAction.IsGeometricSMul G X] :
    Group.FG G ∧
      ∀ {T : Set G}, T.Finite → ∀ [Fact (Subgroup.closure T = ⊤)],
        Metric.IsQuasiIsometric (Group.WithWordDist T) X :=
  ⟨MulAction.IsGeometricSMul.fg G X, fun hFinT _ ↦
    (MulAction.IsGeometricSMul.isQuasiIsometric_withWordDist_of_isGeodesicSpace X hFinT).2⟩

private lemma hasSubexponentialGrowth_iff_not_hasExponentialGrowth {G : Type*} [Group G]
    [hFG : Group.FG G] :
    Group.HasSubexponentialGrowth G ↔ ¬ Group.HasExponentialGrowth G := by
  obtain ⟨_, S, -, hS_gen⟩ := Group.fg_iff'.mp hFG
  rw [Group.hasSubexponentialGrowth_iff_exists, Group.hasExponentialGrowth_def]
  refine ⟨fun ⟨T, hT_gen, hT_rate⟩ ⟨_, hall⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hrate : Group.growthRate S = 1 :=
      (Group.growthRate_eq_one_iff_of_closure_eq_top hT_gen hS_gen).mp hT_rate
    linarith [hall S hS_gen]
  · refine ⟨S, hS_gen, le_antisymm ?_ (Group.one_le_growthRate S)⟩
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hFG, fun T hT_gen ↦ by
      by_contra hle
      push Not at hle
      have hTeq : Group.growthRate T = 1 := le_antisymm hle (Group.one_le_growthRate T)
      have hSeq : Group.growthRate S = 1 :=
        (Group.growthRate_eq_one_iff_of_closure_eq_top hT_gen hS_gen).mp hTeq
      linarith⟩

/-- **Švarc–Milnor $\mathrm{CAT}(0)$ Growth and Amenability Transfer**: if $G_1$ and $G_2$ both act
geometrically on a complete $\mathrm{CAT}(0)$ metric space $X$ and $G_1$ has subexponential word
growth, then $G_2$ also has subexponential word growth and is `TauCeti.Amenable` in every
topological group topology. -/
theorem svarcMilnor_cat0_subexponentialGrowth_amenable {G₁ : Type u} {G₂ : Type v} {X : Type w}
    [Group G₁] [Group G₂] [MetricSpace X] [CAT0MetricSpace X]
    [MulAction G₁ X] [MulAction G₂ X]
    [MulAction.IsGeometricSMul G₁ X] [MulAction.IsGeometricSMul G₂ X]
    (hsub₁ : Group.HasSubexponentialGrowth G₁) :
    Group.HasSubexponentialGrowth G₂ ∧
      ∀ [TopologicalSpace G₂] [IsTopologicalGroup G₂], TauCeti.Amenable G₂ := by
  have hfg₁ : Group.FG G₁ := MulAction.IsGeometricSMul.fg G₁ X
  have hfg₂ : Group.FG G₂ := MulAction.IsGeometricSMul.fg G₂ X
  have hexp_iff : Group.HasExponentialGrowth G₁ ↔ Group.HasExponentialGrowth G₂ :=
    (MulAction.IsGeometricSMul.coarse_invariants_iff G₁ G₂ X).2.1
  have hnot_exp₁ : ¬ Group.HasExponentialGrowth G₁ :=
    (@hasSubexponentialGrowth_iff_not_hasExponentialGrowth G₁ _ hfg₁).mp hsub₁
  have hsub₂ : Group.HasSubexponentialGrowth G₂ :=
    (@hasSubexponentialGrowth_iff_not_hasExponentialGrowth G₂ _ hfg₂).mpr
      (fun h₂ ↦ hnot_exp₁ (hexp_iff.mpr h₂))
  exact ⟨hsub₂, fun {_} _ ↦
    @GroupTheory.Amenable.CrossStackInterop.subexponentialGrowth_implies_tauCetiAmenable
      G₂ _ hsub₂ _ _⟩

end SvarcMilnorBridge

/-! ### 3. Right-Angled Artin Group and Graph-Product Amenability Dichotomy -/

section RAAGAndGraphProductBridge

/-- Canonical homomorphism `FreeGroup (Fin 2) →* Γ.RightAngledArtinGroup` sending `0 ↦ raagGen u`
and `1 ↦ raagGen v` for any two non-adjacent vertices `u ≠ v` of `Γ`. -/
def raagFreeTwoEmbedding {V : Type u} {Γ : SimpleGraph V} (u v : V)
    (huv : u ≠ v) (hadj : ¬ Γ.Adj u v) :
    FreeGroup (Fin 2) →* Γ.RightAngledArtinGroup :=
  let U : Set V := {u, v}
  let e : Fin 2 ≃ U :=
    { toFun := fun i ↦ if i = 0 then ⟨u, Or.inl rfl⟩ else ⟨v, Or.inr rfl⟩
      invFun := fun x ↦ by
        classical
        exact if x.1 = u then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [huv.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases hx with rfl | rfl
        · simp
        · simp [huv.symm] }
  let hmap : (⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup →*
      (Γ.induce U).RightAngledArtinGroup :=
    (⊥ : SimpleGraph (Fin 2)).raagLift (fun i ↦ (Γ.induce U).raagGen (e i)) (fun h ↦ by
      simp at h)
  (SimpleGraph.RightAngledArtinGroup.induceHom Γ U).comp
    (hmap.comp SimpleGraph.freeGroupEquivRightAngledArtinBot.toMonoidHom)

/-- Image of `FreeGroup.of 0` under `raagFreeTwoEmbedding`. -/
@[simp]
theorem raagFreeTwoEmbedding_of_zero {V : Type u} {Γ : SimpleGraph V} (u v : V)
    (huv : u ≠ v) (hadj : ¬ Γ.Adj u v) :
    raagFreeTwoEmbedding u v huv hadj (FreeGroup.of 0) = Γ.raagGen u := by
  simp [raagFreeTwoEmbedding]

/-- Image of `FreeGroup.of 1` under `raagFreeTwoEmbedding`. -/
@[simp]
theorem raagFreeTwoEmbedding_of_one {V : Type u} {Γ : SimpleGraph V} (u v : V)
    (huv : u ≠ v) (hadj : ¬ Γ.Adj u v) :
    raagFreeTwoEmbedding u v huv hadj (FreeGroup.of 1) = Γ.raagGen v := by
  simp [raagFreeTwoEmbedding]

/-- **Free Subgroup Embedding into Non-Complete RAAGs**: whenever `u ≠ v` and `¬ Γ.Adj u v`, the
canonical homomorphism `raagFreeTwoEmbedding u v huv hadj` is injective. -/
theorem raagFreeTwoEmbedding_injective {V : Type u} {Γ : SimpleGraph V} (u v : V)
    (huv : u ≠ v) (hadj : ¬ Γ.Adj u v) :
    Function.Injective (raagFreeTwoEmbedding u v huv hadj) := by
  let U : Set V := {u, v}
  let e : Fin 2 ≃ U :=
    { toFun := fun i ↦ if i = 0 then ⟨u, Or.inl rfl⟩ else ⟨v, Or.inr rfl⟩
      invFun := fun x ↦ by
        classical
        exact if x.1 = u then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [huv.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases hx with rfl | rfl
        · simp
        · simp [huv.symm] }
  let hinv : (Γ.induce U).RightAngledArtinGroup →*
      (⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup :=
    (Γ.induce U).raagLift (fun x ↦ (⊥ : SimpleGraph (Fin 2)).raagGen (e.symm x)) (fun {a b} hab ↦ by
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (Γ.loopless.irrefl _ hab).elim
      · exact (hadj hab).elim
      · exact (hadj hab.symm).elim
      · exact (Γ.loopless.irrefl _ hab).elim)
  have hleft : ∀ x : (⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup,
      hinv (((⊥ : SimpleGraph (Fin 2)).raagLift (fun i ↦ (Γ.induce U).raagGen (e i))
        (fun h ↦ by simp at h)) x) = x := by
    intro x
    have hcomp : hinv.comp ((⊥ : SimpleGraph (Fin 2)).raagLift
        (fun i ↦ (Γ.induce U).raagGen (e i)) (fun h ↦ by simp at h)) = MonoidHom.id _ := by
      apply SimpleGraph.raag_hom_ext
      intro i
      simp [hinv]
    exact DFunLike.congr_fun hcomp x
  have hinj_map : Function.Injective ((⊥ : SimpleGraph (Fin 2)).raagLift
      (fun i ↦ (Γ.induce U).raagGen (e i)) (fun h ↦ by simp at h)) :=
    Function.HasLeftInverse.injective ⟨hinv, hleft⟩
  exact (SimpleGraph.RightAngledArtinGroup.induceHom_injective Γ U).comp
    (hinj_map.comp SimpleGraph.freeGroupEquivRightAngledArtinBot.injective)

/-- **Right-Angled Artin Group Amenability Dichotomy (`TauCeti.Amenable`)**: for any simple graph
`Γ : SimpleGraph V`, the discrete right-angled Artin group `Γ.RightAngledArtinGroup` is
`TauCeti.Amenable` if and only if `Γ` is the complete graph `⊤` (in which case it is free abelian
of rank `|V|`; otherwise any two distinct non-adjacent vertices generate a nonabelian free
subgroup `FreeGroup (Fin 2)`). -/
theorem raag_amenable_iff_completeGraph {V : Type u} (Γ : SimpleGraph V)
    [TopologicalSpace Γ.RightAngledArtinGroup] [DiscreteTopology Γ.RightAngledArtinGroup] :
    TauCeti.Amenable Γ.RightAngledArtinGroup ↔ Γ = ⊤ := by
  constructor
  · intro ham
    by_contra hne
    have hex : ∃ u v : V, u ≠ v ∧ ¬ Γ.Adj u v := by
      by_contra hall
      push Not at hall
      apply hne
      ext u v
      simp only [SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.ne, fun huv ↦ hall u v huv⟩
    obtain ⟨u, v, huv, hadj⟩ := hex
    exact GroupTheory.Amenable.CrossStackInterop.containsFreeTwo_not_tauCetiAmenable
      (raagFreeTwoEmbedding u v huv hadj) (raagFreeTwoEmbedding_injective u v huv hadj) ham
  · rintro rfl
    let _ : TopologicalSpace (Multiplicative (V →₀ ℤ)) := ⊥
    have _ : DiscreteTopology (Multiplicative (V →₀ ℤ)) := discreteTopology_bot _
    have hcomm : TauCeti.Amenable (Multiplicative (V →₀ ℤ)) :=
      TauCeti.Amenable.of_commGroup
    have heq : (⊤ : SimpleGraph V).RightAngledArtinGroup ≃ₜ* Multiplicative (V →₀ ℤ) :=
      { SimpleGraph.completeRightAngledArtinEquiv with
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    exact (heq.amenable_iff).mpr hcomm

/-- **RAAG Discrete Mean Characterization**: `Γ.RightAngledArtinGroup` admits a left-invariant
discrete mean on `ℓ^∞` if and only if `Γ = ⊤`. -/
theorem raag_discreteMean_iff_completeGraph {V : Type u} (Γ : SimpleGraph V) :
    Semigroup.IsLeftAmenable Γ.RightAngledArtinGroup ↔ Γ = ⊤ := by
  let _ : TopologicalSpace Γ.RightAngledArtinGroup := ⊥
  have _ : DiscreteTopology Γ.RightAngledArtinGroup := discreteTopology_bot _
  rw [← GroupTheory.Amenable.CrossStackInterop.tauCetiAmenable_iff_discreteMean,
    raag_amenable_iff_completeGraph]

/-- **RAAG Elementary Amenable Characterization**: `Γ.RightAngledArtinGroup` is elementary
amenable if and only if `Γ = ⊤`. -/
theorem raag_elementaryAmenable_iff_completeGraph {V : Type u} (Γ : SimpleGraph V) :
    Group.IsElementaryAmenable Γ.RightAngledArtinGroup ↔ Γ = ⊤ := by
  refine ⟨fun helem ↦ ?_, ?_⟩
  · rw [← raag_discreteMean_iff_completeGraph]
    exact GroupTheory.Amenable.CrossStackInterop.elementaryAmenable_implies_discreteMean helem
  · rintro rfl
    exact (Group.isElementaryAmenable_congr SimpleGraph.completeRightAngledArtinEquiv).mpr
      Group.IsElementaryAmenable.of_commGroup

/-- **Complete-Graph Product Isomorphism**: for a finite vertex type `V`, the graph product over
the complete graph `⊤` is canonically isomorphic to the direct product `∀ v : V, G v`. -/
def graphProductTopEquivPi {V : Type u} [Fintype V] [DecidableEq V]
    (G : V → Type v) [∀ v, Group (G v)] :
    SimpleGraph.GraphProduct (⊤ : SimpleGraph V) G ≃* (∀ v : V, G v) :=
  let toHom : SimpleGraph.GraphProduct (⊤ : SimpleGraph V) G →* (∀ v : V, G v) :=
    SimpleGraph.GraphProduct.lift (fun v ↦ MonoidHom.mulSingle G v) (fun {u w} huw g k ↦ by
      have hne : u ≠ w := huw
      ext x
      by_cases hxu : x = u
      · subst hxu
        simp [hne]
      · by_cases hxw : x = w
        · subst hxw
          simp [hne.symm]
        · simp [hxu, hxw])
  let invHom : (∀ v : V, G v) →* SimpleGraph.GraphProduct (⊤ : SimpleGraph V) G :=
    MonoidHom.noncommPiCoprod (fun v ↦ SimpleGraph.GraphProduct.of (⊤ : SimpleGraph V) G v)
      (fun i j hij g k ↦ SimpleGraph.GraphProduct.of_mul_of_comm (by simp [hij]) g k)
  { toFun := toHom
    invFun := invHom
    left_inv := fun x ↦ by
      induction x using SimpleGraph.GraphProduct.induction_on with
      | one => simp
      | of v g =>
        have h1 : toHom (SimpleGraph.GraphProduct.of (⊤ : SimpleGraph V) G v g) =
            MonoidHom.mulSingle G v g :=
          SimpleGraph.GraphProduct.lift_of _ _ v g
        rw [h1]
        exact MonoidHom.noncommPiCoprod_mulSingle _ v g
      | mul a b iha ihb =>
        rw [map_mul, map_mul, iha, ihb]
    right_inv := fun f ↦ by
      have hcomp : toHom.comp invHom = MonoidHom.id (∀ v : V, G v) := by
        apply MonoidHom.pi_ext
        intro v g
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        have h1 : invHom (Pi.mulSingle v g) =
            SimpleGraph.GraphProduct.of (⊤ : SimpleGraph V) G v g :=
          MonoidHom.noncommPiCoprod_mulSingle _ v g
        rw [h1]
        exact SimpleGraph.GraphProduct.lift_of _ _ v g
      exact DFunLike.congr_fun hcomp f
    map_mul' := fun a b ↦ map_mul toHom a b }

/-- Evaluation of `graphProductTopEquivPi` on vertex-group generators. -/
@[simp]
theorem graphProductTopEquivPi_of {V : Type u} [Fintype V] [DecidableEq V]
    (G : V → Type v) [∀ v, Group (G v)] (v : V) (g : G v) :
    graphProductTopEquivPi G (SimpleGraph.GraphProduct.of (⊤ : SimpleGraph V) G v g) =
      Pi.mulSingle v g :=
  SimpleGraph.GraphProduct.lift_of _ _ v g

/-- Evaluation of `(graphProductTopEquivPi G).symm` on coordinate singletons. -/
@[simp]
theorem graphProductTopEquivPi_symm_mulSingle {V : Type u} [Fintype V] [DecidableEq V]
    (G : V → Type v) [∀ v, Group (G v)] (v : V) (g : G v) :
    (graphProductTopEquivPi G).symm (Pi.mulSingle v g) =
      SimpleGraph.GraphProduct.of (⊤ : SimpleGraph V) G v g :=
  (MulEquiv.symm_apply_eq (graphProductTopEquivPi G)).mpr (graphProductTopEquivPi_of G v g).symm

/-- **Complete-Graph Product Elementary Amenability**: for a finite vertex type `V`, if every
vertex group `G v` is elementary amenable, then `SimpleGraph.GraphProduct (⊤ : SimpleGraph V) G` is
elementary amenable (and hence `TauCeti.Amenable` in every topological group topology). -/
theorem graphProduct_top_elementaryAmenable {V : Type u} [Finite V]
    (G : V → Type u) [∀ v, Group (G v)]
    (hG : ∀ v : V, Group.IsElementaryAmenable (G v)) :
    Group.IsElementaryAmenable (SimpleGraph.GraphProduct (⊤ : SimpleGraph V) G) := by
  cases nonempty_fintype V
  classical
  exact (Group.isElementaryAmenable_congr (graphProductTopEquivPi G)).mpr
    (Group.IsElementaryAmenable.pi hG)

end RAAGAndGraphProductBridge

/-! ### 4. Non-Degenerate Witnesses -/

section Witnesses

/-- Non-degenerate witness of a complete $\mathrm{CAT}(0)$ metric space: `ℝ` satisfies
`CAT0MetricSpace ℝ`. -/
theorem witness_cat0MetricSpace_real : CAT0MetricSpace ℝ :=
  inferInstance

/-- Non-degenerate higher-dimensional witness of a complete $\mathrm{CAT}(0)$ metric space: the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` satisfies `CAT0MetricSpace` and
`Metric.IsBusemannSpace`, and its closed unit ball admits a $1$-Lipschitz nearest-point projection
via `cat0NearestPointProj`. -/
theorem witness_cat0MetricSpace_euclideanTwo :
    CAT0MetricSpace (EuclideanSpace ℝ (Fin 2)) ∧
      IsBusemannSpace (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (hC_ne : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty)
        (hC_closed : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (hC_conv : IsGeodesicallyConvex (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)),
        LipschitzWith 1 (cat0NearestPointProj hC_ne hC_closed hC_conv) := by
  have hcat : CAT0MetricSpace (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hbus : IsBusemannSpace (EuclideanSpace ℝ (Fin 2)) := cat0_implies_busemannSpace
  have hne : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  have hcl : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := isClosed_closedBall
  have hconv : IsGeodesicallyConvex (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.isGeodesicallyConvex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  exact ⟨hcat, hbus, hne, hcl, hconv, cat0NearestPointProj_lipschitzWith_one hne hcl hconv⟩

/-- Non-degenerate negative witness for `CAT0MetricSpace`: the discrete integer line `ℤ` is a
complete metric space that fails to be geodesic and hence is not a `CAT0MetricSpace`. -/
theorem witness_not_cat0MetricSpace_int : ¬ CAT0MetricSpace ℤ := by
  intro h
  obtain ⟨γ, hγ⟩ := h.toIsGeodesicSpace.exists_isGeodesicSegment (0 : ℤ) 1
  have hmid := hγ.dist_eq (s := (0 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [hγ.source] at hmid
  have hdist : dist (0 : ℤ) (γ (1 / 2)) = (1 / 2 : ℝ) := by
    have h01 : dist (0 : ℤ) 1 = 1 := by simp [Int.dist_eq]
    have habs : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [h01, habs, mul_one] at hmid
    exact hmid
  rw [Int.dist_eq] at hdist
  have hcast : ((|(0 : ℤ) - γ (1 / 2)| : ℤ) : ℝ) = (1 / 2 : ℝ) := by
    simpa [Int.cast_abs] using hdist
  have htwo : (2 : ℤ) * |(0 : ℤ) - γ (1 / 2)| = 1 := by
    exact_mod_cast (by linarith : ((2 : ℤ) * |(0 : ℤ) - γ (1 / 2)| : ℝ) = (1 : ℝ))
  omega

/-- Non-degenerate Švarc–Milnor witness: the translation action of `Multiplicative ℤ` on `ℝ` is
geometric and yields `Group.FG (Multiplicative ℤ)` together with a word-metric quasi-isometry
`Metric.IsQuasiIsometric (Group.WithWordDist Group.intSymmetricGenSet) ℝ`. -/
theorem witness_svarcMilnor_int_real :
    let _ : Fact (Subgroup.closure Group.intSymmetricGenSet = ⊤) :=
      ⟨Group.isSymmetricGeneratingSet_intSymmetricGenSet.2⟩
    Group.FG (Multiplicative ℤ) ∧
      Metric.IsQuasiIsometric (Group.WithWordDist Group.intSymmetricGenSet) ℝ := by
  let _ : MulAction (Multiplicative ℤ) ℝ :=
    MulAction.addCastRealAction ℤ (Int.castAddHom ℝ)
  have _ : MulAction.IsGeometricSMul (Multiplicative ℤ) ℝ :=
    MulAction.isGeometricSMul_int_real
  let _ : Fact (Subgroup.closure Group.intSymmetricGenSet = ⊤) :=
    ⟨Group.isSymmetricGeneratingSet_intSymmetricGenSet.2⟩
  have hsm := svarcMilnor_wordMetric_quasiIsometry (G := Multiplicative ℤ) (X := ℝ)
  exact ⟨hsm.1, hsm.2 Group.intSymmetricGenSet_finite⟩

/-- Non-degenerate RAAG amenability dichotomy witness: on `Fin 2`, `(⊤ : SimpleGraph (Fin 2))` has
amenable RAAG (isomorphic to $\mathbb{Z}^2$), whereas `(⊥ : SimpleGraph (Fin 2))` has non-amenable
RAAG (isomorphic to $F_2$). -/
theorem witness_raag_amenability_dichotomy :
    (∀ [TopologicalSpace (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup]
      [DiscreteTopology (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup],
      TauCeti.Amenable (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup) ∧
    (∀ [TopologicalSpace (⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup]
      [DiscreteTopology (⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup],
      ¬ TauCeti.Amenable (⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup) :=
  ⟨fun {_} _ ↦ (raag_amenable_iff_completeGraph (⊤ : SimpleGraph (Fin 2))).mpr rfl,
   fun {_} _ ham ↦ by
     have htop : (⊥ : SimpleGraph (Fin 2)) = ⊤ :=
       (raag_amenable_iff_completeGraph (⊥ : SimpleGraph (Fin 2))).mp ham
     have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := by
       rw [htop]
       simp
     exact hadj⟩

end Witnesses

end GroupTheory.Hyperbolic.CurvatureInterop
