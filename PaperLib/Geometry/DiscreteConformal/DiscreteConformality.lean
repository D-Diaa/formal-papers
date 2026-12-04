module

public import PaperLib.Geometry.DiscreteConformal.PolyhedralSurfaceEnergy
public import PaperLib.Geometry.DiscreteConformal.Orientation

/-!
# Gu–Luo–Sun–Wu Discrete Conformality, Penner Delaunay Cones, and Uniformization Sharpness

This module formalizes the orientation-preserving Gu–Luo–Sun–Wu discrete conformality equivalence
relation on marked polyhedral metrics, separates oriented from unoriented Delaunay vertex-scaling
steps via conjugate polyhedral metrics, establishes Penner positive-orthant coordinates and
polyhedral Delaunay cones together with non-compactness of shift-invariant conformal cells, and
proves multi-vertex constant-curvature base cases and hypothesis-sharpness counterexamples for
Euclidean discrete uniformization under standard Lean axioms.

## Main declarations

- `DiscreteConformal.equilateralSurfaceCast`,
  `DiscreteConformal.GeodesicTriangulation.markingTransition`,
  `DiscreteConformal.IsDelaunayVertexStep`,
  `DiscreteConformal.IsDelaunayVertexStep.localOrientation_eq`,
  `DiscreteConformal.IsDiscreteConformal`,
  `DiscreteConformal.IsDiscreteConformal.setoid`,
  `DiscreteConformal.IsDiscreteConformal.localOrientation_eq`,
  `DiscreteConformal.not_isDiscreteConformal_conjPolyhedralMetric`
- `DiscreteConformal.IsUnorientedDelaunayVertexStep`,
  `DiscreteConformal.IsUnorientedDiscreteConformal`,
  `DiscreteConformal.isUnorientedDiscreteConformal_conjPolyhedralMetric`
- `DiscreteConformal.PositiveOrthant`, `DiscreteConformal.pennerCoord`,
  `DiscreteConformal.pennerHomeomorph`, `DiscreteConformal.IsPennerPolyhedralCone`
- `DiscreteConformal.not_isBounded_of_nonempty_add_const`,
  `DiscreteConformal.not_isCompact_of_nonempty_add_const`,
  `DiscreteConformal.isEmpty_homeomorph_compact_of_nonempty_add_const`
- `DiscreteConformal.tetra_constant_curvature_uniformization`,
  `DiscreteConformal.genusTwo_constant_curvature_uniformization`,
  `DiscreteConformal.not_exists_triangulated_metric_of_sum_ne_two_pi_eulerChar`,
  `DiscreteConformal.not_exists_polyhedralMetric_of_two_pi_le`,
  `DiscreteConformal.GeodesicTriangulation.two_sub_vertexDegree_mul_pi_lt_scaledCurvature`,
  `DiscreteConformal.tetra_exists_gaussBonnet_target_unachievable_without_retriangulation`
-/

public section

open PaperLib
noncomputable section

open Filter Real Set Topology

namespace DiscreteConformal

/-! ### Part 1: Orientation-Preserving Gu–Luo–Sun–Wu Discrete Conformality -/

/-- Canonical homeomorphism between `TauCeti.EquilateralSurface`s across an equality `hG : G₁ = G₂`
of underlying ribbon graphs. -/
def equilateralSurfaceCast {G₁ G₂ : PaperLib.RibbonGraph.{0}} (hG : G₁ = G₂)
    (hconn₁ : G₁.IsConnected) (hconn₂ : G₂.IsConnected) :
    TauCeti.EquilateralSurface G₁ hconn₁ ≃ₜ TauCeti.EquilateralSurface G₂ hconn₂ := by
  cases hG
  exact Homeomorph.refl _

/-- Definitional identity of `equilateralSurfaceCast` at `rfl`. -/
@[simp, grind =]
theorem equilateralSurfaceCast_rfl {G : PaperLib.RibbonGraph.{0}} (hconn₁ hconn₂ : G.IsConnected) :
    equilateralSurfaceCast rfl hconn₁ hconn₂ = Homeomorph.refl _ := by
  rfl

/-- Inverse of `equilateralSurfaceCast` equals `equilateralSurfaceCast` along `hG.symm`. -/
@[simp, grind =]
theorem equilateralSurfaceCast_symm {G₁ G₂ : PaperLib.RibbonGraph.{0}} (hG : G₁ = G₂)
    (hconn₁ : G₁.IsConnected) (hconn₂ : G₂.IsConnected) :
    (equilateralSurfaceCast hG hconn₁ hconn₂).symm =
      equilateralSurfaceCast hG.symm hconn₂ hconn₁ := by
  cases hG
  rfl

/-- Ambient surface transition homeomorphism `S ≃ₜ S` between two geodesic triangulations sharing
the same combinatorial ribbon graph (`hG : T₁.G = T₂.G`), transporting points of `S` via
`T₂.surfHomeomorph ∘ equilateralSurfaceCast hG ∘ T₁.surfHomeomorph.symm`. -/
def GeodesicTriangulation.markingTransition
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g₁ g₂ : PolyhedralMetric S embed}
    (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂) (hG : T₁.G = T₂.G) : S ≃ₜ S :=
  (T₁.surfHomeomorph.symm.trans (equilateralSurfaceCast hG T₁.hconn T₂.hconn)).trans
    T₂.surfHomeomorph

/-- Definitional unfolding of `GeodesicTriangulation.markingTransition`. -/
theorem GeodesicTriangulation.markingTransition_def
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g₁ g₂ : PolyhedralMetric S embed}
    (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂) (hG : T₁.G = T₂.G) :
    T₁.markingTransition T₂ hG =
      (T₁.surfHomeomorph.symm.trans (equilateralSurfaceCast hG T₁.hconn T₂.hconn)).trans
        T₂.surfHomeomorph := by
  rfl

/-- Inverse of `T₁.markingTransition T₂ hG` equals `T₂.markingTransition T₁ hG.symm`. -/
@[simp, grind =]
theorem GeodesicTriangulation.markingTransition_symm
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g₁ g₂ : PolyhedralMetric S embed}
    (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂) (hG : T₁.G = T₂.G) :
    (T₁.markingTransition T₂ hG).symm = T₂.markingTransition T₁ hG.symm := by
  rcases T₁ with ⟨G₁, _, _, _, _, _, _, _, _, _, _⟩
  rcases T₂ with ⟨G₂, _, _, _, _, _, _, _, _, _, _⟩
  cases hG
  ext p
  simp [GeodesicTriangulation.markingTransition]

/-- Open-edge equivariance of `GeodesicTriangulation.markingTransition` along every oriented edge
`d : T₁.G.D` and parameter `t ∈ (0, 1)`. -/
theorem GeodesicTriangulation.markingTransition_triEdgePoint
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g₁ g₂ : PolyhedralMetric S embed}
    (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂) (hG : T₁.G = T₂.G)
    (d : T₁.G.D) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (T₁.markingTransition T₂ hG) (T₁.surfHomeomorph (triEdgePoint T₁.hconn T₁.htri d ht)) =
      T₂.surfHomeomorph
        (triEdgePoint T₂.hconn T₂.htri (cast (congrArg PaperLib.RibbonGraph.D hG) d) ht) := by
  rcases T₁ with ⟨G₁, _, _, _, _, _, _, _, _, _, _⟩
  rcases T₂ with ⟨G₂, _, _, _, _, _, _, _, _, _, _⟩
  cases hG
  simp [GeodesicTriangulation.markingTransition]

/-- Single oriented Delaunay vertex-scaling step between marked polyhedral metrics `g₁` and `g₂`
(Gu, Luo, Sun, and Wu 2018, Section 2): there exist orientation-compatible Delaunay geodesic
triangulations `T₁` of `g₁` and `T₂` of `g₂` sharing the same combinatorial oriented ribbon graph
(`hG : T₁.G = T₂.G`), marked-vertex identification, and ambient marking homotopy class
(`T₁.markingTransition T₂ hG` is homotopic to `id_S` relative to `Set.range embed`), together with a
conformal factor `u : V → ℝ` scaling every edge length by `exp ((u v₁ + u v₂) / 2)`. -/
def IsDelaunayVertexStep {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g₁ g₂ : PolyhedralMetric S embed) : Prop :=
  ∃ (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂)
    (hG : T₁.G = T₂.G) (u : V → ℝ),
    T₁.IsDelaunay ∧ T₂.IsDelaunay ∧
    PaperLib.DiscreteConformal.IsOrientationPreserving T₁ ∧
    PaperLib.DiscreteConformal.IsOrientationPreserving T₂ ∧
    ContinuousMap.HomotopicRel
      ⟨T₁.markingTransition T₂ hG, (T₁.markingTransition T₂ hG).continuous⟩
      (ContinuousMap.id S) (Set.range embed) ∧
    (∀ v : T₁.G.Vertex,
      T₂.vertEquiv (cast (congrArg PaperLib.RibbonGraph.Vertex hG) v) = T₁.vertEquiv v) ∧
    (∀ d : T₁.G.D,
      T₂.edgeLen (T₂.G.edgeOf (cast (congrArg PaperLib.RibbonGraph.D hG) d)) =
        T₁.edgeLen (T₁.G.edgeOf d) * Real.exp
          ((u (T₁.vertEquiv (T₁.G.vertexOf d)) +
            u (T₁.vertEquiv (T₁.G.vertexOf (T₁.G.edgeRev d)))) / 2))

/-- Definitional unfolding of `IsDelaunayVertexStep`. -/
theorem isDelaunayVertexStep_def {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g₁ g₂ : PolyhedralMetric S embed) :
    IsDelaunayVertexStep g₁ g₂ ↔
      ∃ (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂)
        (hG : T₁.G = T₂.G) (u : V → ℝ),
        T₁.IsDelaunay ∧ T₂.IsDelaunay ∧
        PaperLib.DiscreteConformal.IsOrientationPreserving T₁ ∧
        PaperLib.DiscreteConformal.IsOrientationPreserving T₂ ∧
        ContinuousMap.HomotopicRel
          ⟨T₁.markingTransition T₂ hG, (T₁.markingTransition T₂ hG).continuous⟩
          (ContinuousMap.id S) (Set.range embed) ∧
        (∀ v : T₁.G.Vertex,
          T₂.vertEquiv (cast (congrArg PaperLib.RibbonGraph.Vertex hG) v) = T₁.vertEquiv v) ∧
        (∀ d : T₁.G.D,
          T₂.edgeLen (T₂.G.edgeOf (cast (congrArg PaperLib.RibbonGraph.D hG) d)) =
            T₁.edgeLen (T₁.G.edgeOf d) * Real.exp
              ((u (T₁.vertEquiv (T₁.G.vertexOf d)) +
                u (T₁.vertEquiv (T₁.G.vertexOf (T₁.G.edgeRev d)))) / 2)) := by
  rfl

namespace IsDelaunayVertexStep

variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}

private lemma homotopicRel_homeomorph_symm_id {A : Set S} (φ : S ≃ₜ S)
    (hhom : ContinuousMap.HomotopicRel ⟨φ, φ.continuous⟩ (ContinuousMap.id S) A) :
    ContinuousMap.HomotopicRel ⟨φ.symm, φ.symm.continuous⟩ (ContinuousMap.id S) A := by
  have h1 := (hhom.comp_continuousMap ⟨φ.symm, φ.symm.continuous⟩).symm
  have hc1 : (⟨φ.symm, φ.symm.continuous⟩ : C(S, S)).comp (ContinuousMap.id S) =
      ⟨φ.symm, φ.symm.continuous⟩ := rfl
  have hc2 : (⟨φ.symm, φ.symm.continuous⟩ : C(S, S)).comp ⟨φ, φ.continuous⟩ =
      ContinuousMap.id S := by
    ext p
    exact φ.symm_apply_apply p
  rwa [hc1, hc2] at h1

private lemma homotopicRel_homeomorph_trans_id {A : Set S} (φ₁ φ₂ : S ≃ₜ S)
    (hhom₁ : ContinuousMap.HomotopicRel ⟨φ₁, φ₁.continuous⟩ (ContinuousMap.id S) A)
    (hhom₂ : ContinuousMap.HomotopicRel ⟨φ₂, φ₂.continuous⟩ (ContinuousMap.id S) A) :
    ContinuousMap.HomotopicRel ⟨φ₁.trans φ₂, (φ₁.trans φ₂).continuous⟩ (ContinuousMap.id S) A := by
  have hstep := hhom₁.comp_continuousMap ⟨φ₂, φ₂.continuous⟩
  have hc1 : (⟨φ₂, φ₂.continuous⟩ : C(S, S)).comp ⟨φ₁, φ₁.continuous⟩ =
      ⟨φ₁.trans φ₂, (φ₁.trans φ₂).continuous⟩ := rfl
  have hc2 : (⟨φ₂, φ₂.continuous⟩ : C(S, S)).comp (ContinuousMap.id S) = ⟨φ₂, φ₂.continuous⟩ := rfl
  rw [hc1, hc2] at hstep
  exact hstep.trans hhom₂

/-- Every Delaunay vertex-scaling step induces an ambient homeomorphism `φ : S ≃ₜ S` homotopic to
`id_S` relative to `Set.range embed` that intertwines every oriented open geodesic edge. -/
theorem exists_homotopicRel_homeomorph {g₁ g₂ : PolyhedralMetric S embed}
    (h : IsDelaunayVertexStep g₁ g₂) :
    ∃ (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂)
      (hG : T₁.G = T₂.G) (φ : S ≃ₜ S),
      ContinuousMap.HomotopicRel ⟨φ, φ.continuous⟩ (ContinuousMap.id S) (Set.range embed) ∧
      ∀ (d : T₁.G.D) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1),
        φ (T₁.surfHomeomorph (triEdgePoint T₁.hconn T₁.htri d ht)) =
          T₂.surfHomeomorph
            (triEdgePoint T₂.hconn T₂.htri (cast (congrArg PaperLib.RibbonGraph.D hG) d) ht) := by
  obtain ⟨T₁, T₂, hG, _, _, _, _, _, hhom, _, _⟩ := h
  exact ⟨T₁, T₂, hG, T₁.markingTransition T₂ hG, hhom, T₁.markingTransition_triEdgePoint T₂ hG⟩

/-- Symmetry of `IsDelaunayVertexStep` via `hG.symm`, `(T₁.markingTransition T₂ hG).symm`, and
`-u`. -/
theorem symm {g₁ g₂ : PolyhedralMetric S embed} (h : IsDelaunayVertexStep g₁ g₂) :
    IsDelaunayVertexStep g₂ g₁ := by
  obtain ⟨T₁, T₂, hG, u, hdel₁, hdel₂, hori₁, hori₂, hhom, hvert, hlen⟩ := h
  have hhom' : ContinuousMap.HomotopicRel
      ⟨T₂.markingTransition T₁ hG.symm, (T₂.markingTransition T₁ hG.symm).continuous⟩
      (ContinuousMap.id S) (Set.range embed) := by
    have hsymm := homotopicRel_homeomorph_symm_id (T₁.markingTransition T₂ hG) hhom
    rwa [T₁.markingTransition_symm T₂ hG] at hsymm
  rcases T₁ with ⟨G₁, hconn₁, htri₁, ve₁, sh₁, shv₁, el₁, eadm₁, vca₁, ge₁, ff₁⟩
  rcases T₂ with ⟨G₂, hconn₂, htri₂, ve₂, sh₂, shv₂, el₂, eadm₂, vca₂, ge₂, ff₂⟩
  cases hG
  refine ⟨⟨G₁, hconn₂, htri₂, ve₂, sh₂, shv₂, el₂, eadm₂, vca₂, ge₂, ff₂⟩,
    ⟨G₁, hconn₁, htri₁, ve₁, sh₁, shv₁, el₁, eadm₁, vca₁, ge₁, ff₁⟩, rfl, -u, hdel₂, hdel₁,
    hori₂, hori₁, hhom', fun v ↦ (hvert v).symm, fun d ↦ ?_⟩
  dsimp only [cast_eq] at hvert hlen ⊢
  rw [hlen d, hvert (G₁.vertexOf d), hvert (G₁.vertexOf (G₁.edgeRev d)), Pi.neg_apply,
    Pi.neg_apply, mul_assoc, ← Real.exp_add]
  have hzero : (u (ve₁ (G₁.vertexOf d)) + u (ve₁ (G₁.vertexOf (G₁.edgeRev d)))) / 2 +
      (-u (ve₁ (G₁.vertexOf d)) + -u (ve₁ (G₁.vertexOf (G₁.edgeRev d)))) / 2 = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one]

private lemma isVertexScalingAdmissible_const_mul' {l : Fin 3 → ℝ}
    (hadm : IsVertexScalingAdmissible l 0) (c : ℝ) (hc : 0 < c) :
    IsVertexScalingAdmissible (fun k ↦ c * l k) 0 := by
  rw [isVertexScalingAdmissible_zero_iff, mem_metricTriangleCone_iff]
  have hm := mem_metricTriangleCone_iff.mp (isVertexScalingAdmissible_zero_iff.mp hadm)
  exact ⟨fun k ↦ mul_pos hc (hm.1 k), fun k ↦ by linarith [mul_lt_mul_of_pos_left (hm.2 k) hc]⟩

private lemma vertexScalingAngle_const_mul' {l : Fin 3 → ℝ}
    (hadm : IsVertexScalingAdmissible l 0) (c : ℝ) (hc : 0 < c) :
    vertexScalingAngle (fun k ↦ c * l k) 0 0 = vertexScalingAngle l 0 0 := by
  have hadm' := isVertexScalingAdmissible_const_mul' hadm c hc
  rw [vertexScalingAngle_def, vertexScalingAngle_def,
    euclidAngle_eq_arccos hadm'.euclidAdmissible 0,
    euclidAngle_eq_arccos hadm.euclidAdmissible 0]
  have hl1 : 0 < l 1 := hadm.len_pos 1
  have hl2 : 0 < l 2 := hadm.len_pos 2
  simp only [euclidEdgeLen_vertexScaling (fun k ↦ (hadm'.len_pos k).le),
    euclidEdgeLen_vertexScaling (fun k ↦ (hadm.len_pos k).le), Pi.zero_apply, add_zero, zero_div,
    Real.exp_zero, mul_one]
  congr 1
  field_simp [hc.ne', hl1.ne', hl2.ne']

/-- Precomposing a Delaunay vertex-scaling step on the left with a marked isometry. -/
theorem of_markedIsometric_left {g₁ g₁' g₂ : PolyhedralMetric S embed}
    (hiso : IsMarkedIsometric g₁ g₁') (hstep : IsDelaunayVertexStep g₁' g₂) :
    IsDelaunayVertexStep g₁ g₂ := by
  obtain ⟨T₁, T₂, hG, u, hdel₁, hdel₂, hori₁, hori₂, hhom_step, hvert, hlen⟩ := hstep
  have hiso' := hiso.symm
  have hiso_def := hiso'
  rw [isMarkedIsometric_def] at hiso_def
  obtain ⟨φ, hcone, hhom, -, hflat⟩ := hiso_def
  have hvert' : ∀ v : T₁.G.Vertex,
      (T₁.surfHomeomorph.trans φ) (TauCeti.vertexPoint (hconn := T₁.hconn) v) =
        embed (T₁.vertEquiv v) := fun v ↦ by
    change φ (T₁.surfHomeomorph (TauCeti.vertexPoint (hconn := T₁.hconn) v)) =
      embed (T₁.vertEquiv v)
    rw [T₁.surfHomeomorph_vertexPoint v]
    exact hhom.fst_eq_snd ⟨T₁.vertEquiv v, rfl⟩
  let T₁' : GeodesicTriangulation g₁ :=
    { G := T₁.G
      hconn := T₁.hconn
      htri := T₁.htri
      vertEquiv := T₁.vertEquiv
      surfHomeomorph := T₁.surfHomeomorph.trans φ
      surfHomeomorph_vertexPoint := hvert'
      edgeLen := T₁.edgeLen
      edge_admissible := T₁.edge_admissible
      vertexConeAngle_eq_sum := fun v ↦ by
        rw [← hiso'.vertexConeAngle_eq v, T₁.vertexConeAngle_eq_sum v]
      geodesic_edge := fun d t₀ ht₀ ↦ by
        let edgeSmooth : Set.Ioo (0 : ℝ) 1 → g₁'.SmoothLocus := fun s ↦
          ⟨T₁.surfHomeomorph (triEdgePoint T₁.hconn T₁.htri d s.2),
            surfHomeomorph_triEdgePoint_not_mem_coneSet g₁' T₁.hconn T₁.htri T₁.vertEquiv
              T₁.surfHomeomorph T₁.surfHomeomorph_vertexPoint d s.2⟩
        have hedge_cont : Continuous edgeSmooth :=
          (T₁.surfHomeomorph.continuous.comp
            ((TauCeti.continuous_equilateralEdgeEmbed T₁.hconn
              (faceDegree_ge_three_of_isTriangulation T₁.htri) d).comp
              ((Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
        obtain ⟨rot₀, z₀, hev_edge⟩ := T₁.geodesic_edge d t₀ ht₀
        obtain ⟨m, hev_m⟩ := hflat (edgeSmooth ⟨t₀, ht₀⟩)
        have hev_s := hedge_cont.continuousAt (x := ⟨t₀, ht₀⟩) |>.eventually hev_m
        rw [nhds_subtype_eq_comap] at hev_s
        obtain ⟨V_r, hVr_nhds, hVr_sub⟩ := Filter.mem_comap.mp hev_s
        refine ⟨m.rot * rot₀, (m.rot : ℂ) * z₀ + m.trans, ?_⟩
        filter_upwards [hev_edge, hVr_nhds] with t ⟨ht, hchart⟩ htVr
        refine ⟨ht, ?_⟩
        have hm_eq := hVr_sub (a := ⟨t, ht⟩) htVr
        change g₁.flatChartAt ⟨φ (edgeSmooth ⟨t₀, ht₀⟩).1, _⟩ ⟨φ (edgeSmooth ⟨t, ht⟩).1, _⟩ = _
        rw [hm_eq, hchart, TauCeti.EuclideanMotion2D.smul_def, Circle.coe_mul]
        ring
      flat_face :=
        T₁.flat_face.elim (fun h ↦ Or.inl (h.comp_flat_smul φ hcone hflat (hvert' := hvert')))
          (fun h ↦ Or.inr (h.comp_flat_smul φ hcone hflat (hvert' := hvert'))) }
  have hdel₁' : T₁'.IsDelaunay := by
    rw [GeodesicTriangulation.isDelaunay_def]
    rw [GeodesicTriangulation.isDelaunay_def] at hdel₁
    intro d
    simp only [← GeodesicTriangulation.dartCornerAngle_zero,
      GeodesicTriangulation.dartCornerAngle_def] at hdel₁ ⊢
    exact hdel₁ d
  have hori₁' : T₁'.IsOrientationCompatible :=
    T₁.isOrientationCompatible_of_flat_smul T₁' rfl φ hcone hflat HEq.rfl hori₁
  have htrans_eq : T₁'.markingTransition T₂ hG = φ.symm.trans (T₁.markingTransition T₂ hG) := by
    ext p
    rfl
  have hhom' : ContinuousMap.HomotopicRel
      ⟨T₁'.markingTransition T₂ hG, (T₁'.markingTransition T₂ hG).continuous⟩
      (ContinuousMap.id S) (Set.range embed) := by
    have hcomp := homotopicRel_homeomorph_trans_id φ.symm (T₁.markingTransition T₂ hG)
      (homotopicRel_homeomorph_symm_id φ hhom) hhom_step
    simpa only [htrans_eq] using hcomp
  exact ⟨T₁', T₂, hG, u, hdel₁', hdel₂, hori₁', hori₂, hhom', hvert, hlen⟩

/-- Postcomposing a Delaunay vertex-scaling step on the right with a marked isometry. -/
theorem of_markedIsometric_right {g₁ g₂ g₂' : PolyhedralMetric S embed}
    (hstep : IsDelaunayVertexStep g₁ g₂) (hiso : IsMarkedIsometric g₂ g₂') :
    IsDelaunayVertexStep g₁ g₂' :=
  (hstep.symm.of_markedIsometric_left hiso.symm).symm

/-- Positive exponential rescaling `g.scale (Real.exp c) (Real.exp_pos c)` of a polyhedral metric
with an orientation-compatible Delaunay triangulation `T` is a single Delaunay vertex-scaling step
via `fun _ ↦ c`. -/
theorem scale {g : PolyhedralMetric S embed} {T : GeodesicTriangulation g}
    (hT : T.IsDelaunay) (hori : T.IsOrientationCompatible) (c : ℝ) :
    IsDelaunayVertexStep g (g.scale (Real.exp c) (Real.exp_pos c)) := by
  have hc : 0 < Real.exp c := Real.exp_pos c
  let T' : GeodesicTriangulation (g.scale (Real.exp c) hc) :=
    { G := T.G
      hconn := T.hconn
      htri := T.htri
      vertEquiv := T.vertEquiv
      surfHomeomorph := T.surfHomeomorph
      surfHomeomorph_vertexPoint := T.surfHomeomorph_vertexPoint
      edgeLen := fun e ↦ Real.exp c * T.edgeLen e
      edge_admissible := fun d ↦
        isVertexScalingAdmissible_const_mul' (T.edge_admissible d) (Real.exp c) hc
      vertexConeAngle_eq_sum := fun v ↦ by
        rw [PolyhedralMetric.vertexConeAngle_scale, T.vertexConeAngle_eq_sum v]
        exact Finset.sum_congr rfl fun d _ ↦
          (vertexScalingAngle_const_mul' (T.edge_admissible d) (Real.exp c) hc).symm
      geodesic_edge := fun d t₀ ht₀ ↦ by
        obtain ⟨rot₀, z₀, hev⟩ := T.geodesic_edge d t₀ ht₀
        refine ⟨rot₀, (Real.exp c : ℂ) * z₀, ?_⟩
        filter_upwards [hev] with t ⟨ht, hchart⟩
        refine ⟨ht, ?_⟩
        rw [PolyhedralMetric.flatChartAt_scale_apply, hchart]
        push_cast
        ring
      flat_face :=
        T.flat_face.elim (fun h ↦ Or.inl (h.scale (Real.exp c) hc))
          (fun h ↦ Or.inr (h.scale (Real.exp c) hc)) }
  have hT' : T'.IsDelaunay := by
    rw [GeodesicTriangulation.isDelaunay_def]
    rw [GeodesicTriangulation.isDelaunay_def] at hT
    intro d
    simp only [← GeodesicTriangulation.dartCornerAngle_zero,
      GeodesicTriangulation.dartCornerAngle_def, Pi.zero_comp] at hT ⊢
    have h1 := vertexScalingAngle_const_mul' (T.edge_admissible ((T.G.facePerm^[2]) d))
      (Real.exp c) hc
    have h2 := vertexScalingAngle_const_mul'
      (T.edge_admissible ((T.G.facePerm^[2]) (T.G.edgeRev d))) (Real.exp c) hc
    change vertexScalingAngle
        (fun k ↦ Real.exp c * (T.edgeLen ∘ triOppEdge T.G ((T.G.facePerm^[2]) d)) k) 0 0 +
      vertexScalingAngle (fun k ↦ Real.exp c *
        (T.edgeLen ∘ triOppEdge T.G ((T.G.facePerm^[2]) (T.G.edgeRev d))) k) 0 0 ≤ Real.pi
    rw [h1, h2]
    exact hT d
  have hori' : T'.IsOrientationCompatible := by
    have ht2 : T2Space S := T.surfHomeomorph.symm.isEmbedding.t2Space
    have hrib : T'.ribbonOrientation = T.ribbonOrientation :=
      T'.ribbonOrientation_def.trans T.ribbonOrientation_def.symm
    rw [@GeodesicTriangulation.isOrientationCompatible_iff S _ ht2] at hori ⊢
    intro x
    rw [hrib]
    dsimp only [T']
    rw [@PolyhedralMetric.localOrientation_scale S _ ht2 V embed g (Real.exp c) hc]
    exact hori x
  have hhom : ContinuousMap.HomotopicRel
      ⟨T.markingTransition T' rfl, (T.markingTransition T' rfl).continuous⟩
      (ContinuousMap.id S) (Set.range embed) := by
    have hid : (⟨T.markingTransition T' rfl, (T.markingTransition T' rfl).continuous⟩ : C(S, S)) =
        ContinuousMap.id S := by
      ext p
      simp [GeodesicTriangulation.markingTransition, T']
    rw [hid]
    exact ContinuousMap.HomotopicRel.refl (ContinuousMap.id S)
  refine ⟨T, T', rfl, fun _ ↦ c, hT, hT', hori, hori', hhom, fun _ ↦ rfl, fun d ↦ ?_⟩
  change Real.exp c * T.edgeLen (T.G.edgeOf d) =
    T.edgeLen (T.G.edgeOf d) * Real.exp ((c + c) / 2)
  rw [show (c + c) / 2 = c by ring, mul_comm]

/-- On a compact, Hausdorff, connected, nonempty surface `S`, every oriented Delaunay vertex-scaling
step preserves the canonical local orientation of the surface. -/
theorem localOrientation_eq [CompactSpace S] [T2Space S] [ConnectedSpace S] [Nonempty S]
    {g₁ g₂ : PolyhedralMetric S embed} (h : IsDelaunayVertexStep g₁ g₂) :
    g₁.localOrientation = g₂.localOrientation := by
  obtain ⟨T₁, T₂, hG, _, _, _, hori₁, hori₂, hhom, _, _⟩ := h
  obtain ⟨H⟩ := hhom
  obtain ⟨φ, hφ, ⟨H'⟩⟩ :
      ∃ φ : S ≃ₜ S,
        T₁.markingTransition T₂ hG = φ ∧
        Nonempty (ContinuousMap.Homotopy ⟨φ, φ.continuous⟩ (ContinuousMap.id S)) :=
    ⟨T₁.markingTransition T₂ hG, rfl, ⟨H.toHomotopy⟩⟩
  clear H
  rcases T₁ with ⟨G₁, hconn₁, htri₁, ve₁, sh₁, shv₁, el₁, eadm₁, vca₁, ge₁, ff₁⟩
  rcases T₂ with ⟨G₂, hconn₂, htri₂, ve₂, sh₂, shv₂, el₂, eadm₂, vca₂, ge₂, ff₂⟩
  dsimp only at hG
  cases hG
  cases Subsingleton.elim hconn₁ hconn₂
  cases Subsingleton.elim htri₁ htri₂
  have hsheq : sh₂ = sh₁.trans φ := by
    subst hφ
    ext z
    simp [GeodesicTriangulation.markingTransition]
  clear hφ
  cases hsheq
  let T₁' : GeodesicTriangulation g₁ :=
    ⟨G₁, hconn₁, htri₁, ve₁, sh₁, shv₁, el₁, eadm₁, vca₁, ge₁, ff₁⟩
  let T₂' : GeodesicTriangulation g₂ :=
    ⟨G₁, hconn₁, htri₁, ve₂, sh₁.trans φ, shv₂, el₂, eadm₂, vca₂, ge₂, ff₂⟩
  change T₁'.IsOrientationCompatible at hori₁
  change T₂'.IsOrientationCompatible at hori₂
  have hrib : T₂'.ribbonOrientation = T₁'.ribbonOrientation :=
    T₂'.ribbonOrientation_def.trans T₁'.ribbonOrientation_def.symm
  rw [GeodesicTriangulation.isOrientationCompatible_iff] at hori₁ hori₂
  ext y : 1
  obtain ⟨x, rfl⟩ := sh₁.surjective y
  apply (φ.isOpenEmbedding.localOrientationEquiv (sh₁ x) 2).injective
  have hstep₁ :
      (sh₁.trans φ).isOpenEmbedding.localOrientationEquiv x 2 (T₁'.ribbonOrientation x) =
        g₂.localOrientation (φ (sh₁ x)) := by
    rw [← hrib]
    exact hori₂ x
  have hstep₂ :
      φ.isOpenEmbedding.localOrientationEquiv (sh₁ x) 2 (g₁.localOrientation (sh₁ x)) =
        g₂.localOrientation (φ (sh₁ x)) := by
    rw [← hori₁ x]
    exact (localOrientationEquiv_homeomorph_trans sh₁ φ x (T₁'.ribbonOrientation x)).symm.trans
      hstep₁
  exact hstep₂.trans (g₂.localOrientation_map_of_homotopic_id φ H' (sh₁ x)).symm

end IsDelaunayVertexStep

/-- Concrete `[Nontrivial tetraRibbonGraph.Vertex]` positive producer ($\chi = 2$): unit-shift
scaling of the tetrahedral equilateral polyhedral metric satisfies `IsDelaunayVertexStep`. -/
theorem tetra_scale_isDelaunayVertexStep :
    let g := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    IsDelaunayVertexStep g (g.scale (Real.exp 1) (Real.exp_pos 1)) :=
  IsDelaunayVertexStep.scale
    (isDelaunay_equilateralGeodesicTriangulation
      isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph)
    isOrientationCompatible_tetraGeodesicTriangulation 1

/-- Concrete `[Nontrivial torusTriRibbonGraph.Vertex]` positive producer ($\chi = 0$): unit-shift
scaling of the toroidal `(4, 8)` equilateral polyhedral metric satisfies `IsDelaunayVertexStep`. -/
theorem torus_scale_isDelaunayVertexStep :
    let g := equilateralPolyhedralMetric isConnected_torusTriRibbonGraph
      isTriangulation_torusTriRibbonGraph
    IsDelaunayVertexStep g (g.scale (Real.exp 1) (Real.exp_pos 1)) :=
  IsDelaunayVertexStep.scale
    (isDelaunay_equilateralGeodesicTriangulation
      isConnected_torusTriRibbonGraph isTriangulation_torusTriRibbonGraph)
    isOrientationCompatible_torusGeodesicTriangulation 1

/-- Gu–Luo–Sun–Wu discrete conformality: two marked polyhedral metrics `g, g'` on `(S, embed)` are
discrete conformal if they are connected by marked isometries at the endpoints and a finite chain
of orientation-compatible Delaunay vertex-scaling steps. -/
def IsDiscreteConformal {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g g' : PolyhedralMetric S embed) : Prop :=
  ∃ (m : ℕ) (d : Fin (m + 1) → PolyhedralMetric S embed),
    IsMarkedIsometric g (d 0) ∧ IsMarkedIsometric (d (Fin.last m)) g' ∧
    ∀ r : Fin m, IsDelaunayVertexStep (d r.castSucc) (d r.succ)

/-- Definitional unfolding of `IsDiscreteConformal`. -/
theorem isDiscreteConformal_def {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g g' : PolyhedralMetric S embed) :
    IsDiscreteConformal g g' ↔
      ∃ (m : ℕ) (d : Fin (m + 1) → PolyhedralMetric S embed),
        IsMarkedIsometric g (d 0) ∧ IsMarkedIsometric (d (Fin.last m)) g' ∧
        ∀ r : Fin m, IsDelaunayVertexStep (d r.castSucc) (d r.succ) := by
  rfl

namespace IsDiscreteConformal

variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}

/-- Every marked isometry induces discrete conformality (`m = 0`). -/
theorem of_isMarkedIsometric {g g' : PolyhedralMetric S embed} (h : IsMarkedIsometric g g') :
    IsDiscreteConformal g g' :=
  ⟨0, fun _ ↦ g', h, IsMarkedIsometric.refl g', fun r ↦ Fin.elim0 r⟩

/-- Reflexivity of `IsDiscreteConformal`. -/
@[refl]
theorem refl (g : PolyhedralMetric S embed) : IsDiscreteConformal g g :=
  of_isMarkedIsometric (IsMarkedIsometric.refl g)

/-- Every single Delaunay vertex-scaling step induces discrete conformality (`m = 1`). -/
theorem of_isDelaunayVertexStep {g g' : PolyhedralMetric S embed}
    (h : IsDelaunayVertexStep g g') : IsDiscreteConformal g g' :=
  ⟨1, ![g, g'], IsMarkedIsometric.refl g, IsMarkedIsometric.refl g', fun r ↦ by
    fin_cases r
    exact h⟩

/-- Symmetry of `IsDiscreteConformal`, reversing the chain via `Fin.rev`. -/
@[symm]
theorem symm {g g' : PolyhedralMetric S embed} (h : IsDiscreteConformal g g') :
    IsDiscreteConformal g' g := by
  obtain ⟨m, d, h₀, hlast, hsteps⟩ := h
  refine ⟨m, fun i ↦ d i.rev, by simpa [Fin.rev_zero] using hlast.symm,
    by simpa [Fin.rev_last] using h₀.symm, fun r ↦ ?_⟩
  change IsDelaunayVertexStep (d r.castSucc.rev) (d r.succ.rev)
  rw [Fin.rev_castSucc, Fin.rev_succ]
  exact (hsteps r.rev).symm

/-- Transitivity of `IsDiscreteConformal`. -/
@[trans]
theorem trans {g₁ g₂ g₃ : PolyhedralMetric S embed}
    (h₁₂ : IsDiscreteConformal g₁ g₂) (h₂₃ : IsDiscreteConformal g₂ g₃) :
    IsDiscreteConformal g₁ g₃ := by
  obtain ⟨m₁, d₁, h₁₀, h₁last, h₁steps⟩ := h₁₂
  obtain ⟨m₂, d₂, h₂₀, h₂last, h₂steps⟩ := h₂₃
  cases m₂ with
  | zero => exact ⟨m₁, d₁, h₁₀, h₁last.trans (h₂₀.trans h₂last), h₁steps⟩
  | succ k₂ =>
    let d : Fin (m₁ + (k₂ + 1) + 1) → PolyhedralMetric S embed := fun i ↦
      if hi : i.val ≤ m₁ then d₁ ⟨i.val, Nat.lt_succ_of_le hi⟩
      else d₂ ⟨i.val - m₁, by omega⟩
    refine ⟨m₁ + (k₂ + 1), d, ?_, ?_, ?_⟩
    · have hle₀ : (0 : Fin (m₁ + (k₂ + 1) + 1)).val ≤ m₁ := Nat.zero_le m₁
      dsimp only [d]
      rw [dite_eq_left hle₀]
      exact h₁₀
    · have hnot : ¬ ((Fin.last (m₁ + (k₂ + 1))).val ≤ m₁) := by
        change ¬ (m₁ + (k₂ + 1) ≤ m₁)
        omega
      have hidx : (⟨(Fin.last (m₁ + (k₂ + 1))).val - m₁, by omega⟩ : Fin (k₂ + 1 + 1)) =
          Fin.last (k₂ + 1) := by
        ext
        change m₁ + (k₂ + 1) - m₁ = k₂ + 1
        omega
      dsimp only [d]
      rw [dite_eq_right hnot, hidx]
      exact h₂last
    · intro r
      rcases lt_trichotomy r.val m₁ with hlt | heq | hgt
      · have hle₁ : r.castSucc.val ≤ m₁ := Nat.le_of_lt hlt
        have hle₂ : r.succ.val ≤ m₁ := hlt
        dsimp only [d]
        rw [dite_eq_left hle₁, dite_eq_left hle₂]
        exact h₁steps ⟨r.val, hlt⟩
      · have hle₁ : r.castSucc.val ≤ m₁ := le_of_eq heq
        have hnot₂ : ¬ (r.succ.val ≤ m₁) := by
          change ¬ (r.val + 1 ≤ m₁)
          omega
        have hidx₁ : (⟨r.castSucc.val, Nat.lt_succ_of_le hle₁⟩ : Fin (m₁ + 1)) = Fin.last m₁ :=
          Fin.ext heq
        have hidx₂ : (⟨r.succ.val - m₁, by omega⟩ : Fin (k₂ + 1 + 1)) =
            (0 : Fin (k₂ + 1)).succ := by
          ext
          change r.val + 1 - m₁ = 1
          omega
        dsimp only [d]
        rw [dite_eq_left hle₁, dite_eq_right hnot₂, hidx₁, hidx₂]
        exact (h₂steps 0).of_markedIsometric_left (h₁last.trans h₂₀)
      · have hnot₁ : ¬ (r.castSucc.val ≤ m₁) := by
          change ¬ (r.val ≤ m₁)
          omega
        have hnot₂ : ¬ (r.succ.val ≤ m₁) := by
          change ¬ (r.val + 1 ≤ m₁)
          omega
        let j : Fin (k₂ + 1) := ⟨r.val - m₁, by omega⟩
        have hidx₁ : (⟨r.castSucc.val - m₁, by omega⟩ : Fin (k₂ + 1 + 1)) = j.castSucc := rfl
        have hidx₂ : (⟨r.succ.val - m₁, by omega⟩ : Fin (k₂ + 1 + 1)) = j.succ := by
          ext
          change r.val + 1 - m₁ = r.val - m₁ + 1
          omega
        dsimp only [d]
        rw [dite_eq_right hnot₁, dite_eq_right hnot₂, hidx₁, hidx₂]
        exact h₂steps j

variable (S embed) in
/-- Equivalence-relation `Setoid` of Gu–Luo–Sun–Wu discrete conformality on
`PolyhedralMetric S embed`. -/
def setoid : Setoid (PolyhedralMetric S embed) :=
  ⟨IsDiscreteConformal, ⟨refl, symm, trans⟩⟩

private lemma scale_congr (g : PolyhedralMetric S embed) {a b : ℝ} (hab : a = b)
    (ha : 0 < a) (hb : 0 < b) : g.scale a ha = g.scale b hb := by
  subst hab
  rfl

/-- Positive rescaling `g.scale c hc` (`c > 0`) is discrete conformal to `g` whenever `g` admits an
orientation-compatible Delaunay geodesic triangulation. -/
theorem scale_of_exists_isDelaunay {g : PolyhedralMetric S embed}
    (hT : ∃ T : GeodesicTriangulation g, T.IsDelaunay ∧ T.IsOrientationCompatible)
    (c : ℝ) (hc : 0 < c) :
    IsDiscreteConformal g (g.scale c hc) := by
  obtain ⟨T, hdel, hori⟩ := hT
  have hstep := IsDelaunayVertexStep.scale hdel hori (Real.log c)
  rw [scale_congr g (Real.exp_log hc) (Real.exp_pos (Real.log c)) hc] at hstep
  exact of_isDelaunayVertexStep hstep

private lemma nonempty_geodesicTriangulation_imp {g g' : PolyhedralMetric S embed}
    (h : IsDiscreteConformal g g') :
    Nonempty (GeodesicTriangulation g) → Nonempty (GeodesicTriangulation g') := by
  obtain ⟨m, d, h₀, hlast, hsteps⟩ := h
  intro ⟨T⟩
  cases m with
  | zero => exact ⟨T.mapMarkedIsometry (h₀.trans hlast)⟩
  | succ k =>
    obtain ⟨_, T₂, -⟩ := hsteps (Fin.last k)
    exact ⟨T₂.mapMarkedIsometry hlast⟩

/-- Discrete conformality preserves existence of a geodesic triangulation. -/
theorem nonempty_geodesicTriangulation_iff {g g' : PolyhedralMetric S embed}
    (h : IsDiscreteConformal g g') :
    Nonempty (GeodesicTriangulation g) ↔ Nonempty (GeodesicTriangulation g') :=
  ⟨nonempty_geodesicTriangulation_imp h, nonempty_geodesicTriangulation_imp h.symm⟩

/-- On a compact, Hausdorff, connected, nonempty surface `S`, Gu–Luo–Sun–Wu discrete conformality
preserves the canonical local orientation of `S`. -/
theorem localOrientation_eq [CompactSpace S] [T2Space S] [ConnectedSpace S] [Nonempty S]
    {g g' : PolyhedralMetric S embed} (h : IsDiscreteConformal g g') :
    g.localOrientation = g'.localOrientation := by
  obtain ⟨m, d, h₀, hlast, hsteps⟩ := h
  have hchain : ∀ i : Fin (m + 1), (d 0).localOrientation = (d i).localOrientation := by
    refine Fin.induction rfl fun r ih ↦ ?_
    exact ih.trans (hsteps r).localOrientation_eq
  exact h₀.localOrientation_eq.trans ((hchain (Fin.last m)).trans hlast.localOrientation_eq)

end IsDiscreteConformal

/-- Orientation obstruction to discrete conformality: on any compact, Hausdorff, connected, nonempty
surface `S`, `conjPolyhedralMetric g` is never discrete conformal to `g`. -/
theorem not_isDiscreteConformal_conjPolyhedralMetric
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S] [Nonempty S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) :
    ¬ IsDiscreteConformal g (conjPolyhedralMetric g) := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have heq := congrFun h.localOrientation_eq x₀
  rw [localOrientation_conjPolyhedralMetric] at heq
  exact g.localOrientation_ne_neg x₀ heq

/-- Non-tautology witness (`[Nontrivial (Fin 2)]`): `flatPlaneMetric` and
`flatPlaneMetric.scale 2 two_pos` are not discrete conformal. -/
theorem not_isDiscreteConformal_flatPlaneMetric_scale_two :
    ¬ IsDiscreteConformal flatPlaneMetric (flatPlaneMetric.scale 2 two_pos) := by
  rintro ⟨m, d, h₀, hlast, hsteps⟩
  cases m with
  | zero => exact not_isMarkedIsometric_flatPlaneMetric_scale_two (h₀.trans hlast)
  | succ k =>
    obtain ⟨T₁, -⟩ := hsteps 0
    have hcomp : IsCompact (Set.univ : Set ℂ) :=
      T₁.surfHomeomorph.range_coe ▸ isCompact_range T₁.surfHomeomorph.continuous
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hcomp.isBounded
    have hdist := hC (Set.mem_univ (0 : ℂ)) (Set.mem_univ ((max C 0 + 1 : ℝ) : ℂ))
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hdist
    linarith [le_max_left C 0]

/-- Non-tautology witness (`[Nontrivial (Fin 2)]`): `flatPlaneMetric` and
`flatPlaneMetric.scale 2 two_pos` are not related by a Delaunay vertex-scaling step. -/
theorem not_isDelaunayVertexStep_flatPlaneMetric_scale_two :
    ¬ IsDelaunayVertexStep flatPlaneMetric (flatPlaneMetric.scale 2 two_pos) :=
  fun h ↦ not_isDiscreteConformal_flatPlaneMetric_scale_two
    (IsDiscreteConformal.of_isDelaunayVertexStep h)

/-! ### Part 1B: Unoriented Delaunay Vertex Steps and Orientation Separation -/

/-- Unoriented Delaunay vertex-scaling step between marked polyhedral metrics `g₁` and `g₂`,
obtained by omitting `IsOrientationCompatible` on `T₁` and `T₂` from `IsDelaunayVertexStep`. -/
def IsUnorientedDelaunayVertexStep {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g₁ g₂ : PolyhedralMetric S embed) : Prop :=
  ∃ (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂)
    (hG : T₁.G = T₂.G) (u : V → ℝ),
    T₁.IsDelaunay ∧ T₂.IsDelaunay ∧
    ContinuousMap.HomotopicRel
      ⟨T₁.markingTransition T₂ hG, (T₁.markingTransition T₂ hG).continuous⟩
      (ContinuousMap.id S) (Set.range embed) ∧
    (∀ v : T₁.G.Vertex,
      T₂.vertEquiv (cast (congrArg PaperLib.RibbonGraph.Vertex hG) v) = T₁.vertEquiv v) ∧
    (∀ d : T₁.G.D,
      T₂.edgeLen (T₂.G.edgeOf (cast (congrArg PaperLib.RibbonGraph.D hG) d)) =
        T₁.edgeLen (T₁.G.edgeOf d) * Real.exp
          ((u (T₁.vertEquiv (T₁.G.vertexOf d)) +
            u (T₁.vertEquiv (T₁.G.vertexOf (T₁.G.edgeRev d)))) / 2))

/-- Definitional unfolding of `IsUnorientedDelaunayVertexStep`. -/
theorem isUnorientedDelaunayVertexStep_def {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} (g₁ g₂ : PolyhedralMetric S embed) :
    IsUnorientedDelaunayVertexStep g₁ g₂ ↔
      ∃ (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂)
        (hG : T₁.G = T₂.G) (u : V → ℝ),
        T₁.IsDelaunay ∧ T₂.IsDelaunay ∧
        ContinuousMap.HomotopicRel
          ⟨T₁.markingTransition T₂ hG, (T₁.markingTransition T₂ hG).continuous⟩
          (ContinuousMap.id S) (Set.range embed) ∧
        (∀ v : T₁.G.Vertex,
          T₂.vertEquiv (cast (congrArg PaperLib.RibbonGraph.Vertex hG) v) = T₁.vertEquiv v) ∧
        (∀ d : T₁.G.D,
          T₂.edgeLen (T₂.G.edgeOf (cast (congrArg PaperLib.RibbonGraph.D hG) d)) =
            T₁.edgeLen (T₁.G.edgeOf d) * Real.exp
              ((u (T₁.vertEquiv (T₁.G.vertexOf d)) +
                u (T₁.vertEquiv (T₁.G.vertexOf (T₁.G.edgeRev d)))) / 2)) := by
  rfl

/-- Every oriented `IsDelaunayVertexStep` is an `IsUnorientedDelaunayVertexStep`. -/
theorem IsUnorientedDelaunayVertexStep.of_isDelaunayVertexStep {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g₁ g₂ : PolyhedralMetric S embed}
    (h : IsDelaunayVertexStep g₁ g₂) :
    IsUnorientedDelaunayVertexStep g₁ g₂ := by
  obtain ⟨T₁, T₂, hG, u, hdel₁, hdel₂, _, _, hhom, hvert, hlen⟩ := h
  exact ⟨T₁, T₂, hG, u, hdel₁, hdel₂, hhom, hvert, hlen⟩

/-- Whenever `g` admits a Delaunay geodesic triangulation `T`, `g` and `conjPolyhedralMetric g` are
related by a single `IsUnorientedDelaunayVertexStep` at `u = 0` via `conjGeodesicTriangulation T`.
-/
theorem isUnorientedDelaunayVertexStep_conjPolyhedralMetric {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed} {T : GeodesicTriangulation g}
    (hdel : T.IsDelaunay) :
    IsUnorientedDelaunayVertexStep g (conjPolyhedralMetric g) := by
  obtain ⟨T₂, hG, hproj, hdel₂⟩ :
      ∃ T₂ : GeodesicTriangulation (conjPolyhedralMetric g),
        T.G = T₂.G ∧
        (HEq T₂.vertEquiv T.vertEquiv ∧
          HEq T₂.surfHomeomorph T.surfHomeomorph ∧
          HEq T₂.edgeLen T.edgeLen) ∧
        T₂.IsDelaunay :=
    ⟨conjGeodesicTriangulation T, (conjGeodesicTriangulation_G T).symm,
      conjGeodesicTriangulation_projections T,
      (isDelaunay_conjGeodesicTriangulation_iff T).mpr hdel⟩
  rcases T with ⟨G₁, hconn₁, htri₁, ve₁, sh₁, shv₁, el₁, eadm₁, vca₁, ge₁, ff₁⟩
  rcases T₂ with ⟨G₂, hconn₂, htri₂, ve₂, sh₂, shv₂, el₂, eadm₂, vca₂, ge₂, ff₂⟩
  dsimp only at hG hproj
  cases hG
  cases Subsingleton.elim hconn₁ hconn₂
  cases Subsingleton.elim htri₁ htri₂
  rcases hproj with ⟨hve, hsh, hel⟩
  cases eq_of_heq hve
  cases eq_of_heq hsh
  cases eq_of_heq hel
  let T₁' : GeodesicTriangulation g :=
    ⟨G₁, hconn₁, htri₁, ve₁, sh₁, shv₁, el₁, eadm₁, vca₁, ge₁, ff₁⟩
  let T₂' : GeodesicTriangulation (conjPolyhedralMetric g) :=
    ⟨G₁, hconn₁, htri₁, ve₁, sh₁, shv₂, el₁, eadm₂, vca₂, ge₂, ff₂⟩
  refine ⟨T₁', T₂', rfl, 0, hdel, hdel₂, ?_, fun _ ↦ rfl, fun d ↦ ?_⟩
  · have hid : (⟨T₁'.markingTransition T₂' rfl,
        (T₁'.markingTransition T₂' rfl).continuous⟩ : C(S, S)) = ContinuousMap.id S := by
      ext p
      simp [GeodesicTriangulation.markingTransition, T₁', T₂']
    rw [hid]
    exact ContinuousMap.HomotopicRel.refl (ContinuousMap.id S)
  · change el₁ (G₁.edgeOf d) = el₁ (G₁.edgeOf d) * Real.exp ((0 + 0) / 2)
    simp

/-- Concrete `[Nontrivial tetraRibbonGraph.Vertex]` producer: the tetrahedral equilateral polyhedral
metric and its conjugate satisfy `IsUnorientedDelaunayVertexStep`. -/
theorem tetra_conj_isUnorientedDelaunayVertexStep :
    let g := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    IsUnorientedDelaunayVertexStep g (conjPolyhedralMetric g) :=
  isUnorientedDelaunayVertexStep_conjPolyhedralMetric
    (isDelaunay_equilateralGeodesicTriangulation
      isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph)

/-- Concrete `[Nontrivial torusTriRibbonGraph.Vertex]` producer: the toroidal `(4, 8)` equilateral
polyhedral metric and its conjugate satisfy `IsUnorientedDelaunayVertexStep`. -/
theorem torus_conj_isUnorientedDelaunayVertexStep :
    let g := equilateralPolyhedralMetric isConnected_torusTriRibbonGraph
      isTriangulation_torusTriRibbonGraph
    IsUnorientedDelaunayVertexStep g (conjPolyhedralMetric g) :=
  isUnorientedDelaunayVertexStep_conjPolyhedralMetric
    (isDelaunay_equilateralGeodesicTriangulation
      isConnected_torusTriRibbonGraph isTriangulation_torusTriRibbonGraph)

/-- Unoriented discrete conformality relation on `PolyhedralMetric S embed`, obtained by replacing
`IsDelaunayVertexStep` with `IsUnorientedDelaunayVertexStep` when orientation compatibility is
omitted. -/
def IsUnorientedDiscreteConformal {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g g' : PolyhedralMetric S embed) : Prop :=
  ∃ (m : ℕ) (d : Fin (m + 1) → PolyhedralMetric S embed),
    IsMarkedIsometric g (d 0) ∧ IsMarkedIsometric (d (Fin.last m)) g' ∧
    ∀ r : Fin m, IsUnorientedDelaunayVertexStep (d r.castSucc) (d r.succ)

/-- Definitional unfolding of `IsUnorientedDiscreteConformal`. -/
theorem isUnorientedDiscreteConformal_def {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} (g g' : PolyhedralMetric S embed) :
    IsUnorientedDiscreteConformal g g' ↔
      ∃ (m : ℕ) (d : Fin (m + 1) → PolyhedralMetric S embed),
        IsMarkedIsometric g (d 0) ∧ IsMarkedIsometric (d (Fin.last m)) g' ∧
        ∀ r : Fin m, IsUnorientedDelaunayVertexStep (d r.castSucc) (d r.succ) := by
  rfl

/-- Every oriented `IsDiscreteConformal` relation implies `IsUnorientedDiscreteConformal`. -/
theorem IsUnorientedDiscreteConformal.of_isDiscreteConformal {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g g' : PolyhedralMetric S embed}
    (h : IsDiscreteConformal g g') :
    IsUnorientedDiscreteConformal g g' := by
  obtain ⟨m, d, h₀, hlast, hsteps⟩ := h
  exact ⟨m, d, h₀, hlast, fun r ↦ IsUnorientedDelaunayVertexStep.of_isDelaunayVertexStep (hsteps r)⟩

/-- Whenever `g` admits a Delaunay geodesic triangulation, `g` and `conjPolyhedralMetric g` satisfy
`IsUnorientedDiscreteConformal`. -/
theorem isUnorientedDiscreteConformal_conjPolyhedralMetric {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed} {T : GeodesicTriangulation g}
    (hdel : T.IsDelaunay) :
    IsUnorientedDiscreteConformal g (conjPolyhedralMetric g) :=
  ⟨1, ![g, conjPolyhedralMetric g], IsMarkedIsometric.refl g,
    IsMarkedIsometric.refl (conjPolyhedralMetric g), fun r ↦ by
      fin_cases r
      exact isUnorientedDelaunayVertexStep_conjPolyhedralMetric hdel⟩

/-- Concrete `[Nontrivial tetraRibbonGraph.Vertex]` separating witness: the tetrahedral equilateral
polyhedral metric and its conjugate satisfy `IsUnorientedDiscreteConformal` yet fail
`IsDiscreteConformal`. -/
theorem tetra_conj_isUnorientedDiscreteConformal :
    let g := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    IsUnorientedDiscreteConformal g (conjPolyhedralMetric g) ∧
      ¬ IsDiscreteConformal g (conjPolyhedralMetric g) :=
  ⟨isUnorientedDiscreteConformal_conjPolyhedralMetric
      (isDelaunay_equilateralGeodesicTriangulation
        isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph),
    not_isDiscreteConformal_conjPolyhedralMetric _⟩

/-- Concrete `[Nontrivial torusTriRibbonGraph.Vertex]` separating witness: the toroidal `(4, 8)`
equilateral polyhedral metric and its conjugate satisfy `IsUnorientedDiscreteConformal` yet fail
`IsDiscreteConformal`. -/
theorem torus_conj_isUnorientedDiscreteConformal :
    let g := equilateralPolyhedralMetric isConnected_torusTriRibbonGraph
      isTriangulation_torusTriRibbonGraph
    IsUnorientedDiscreteConformal g (conjPolyhedralMetric g) ∧
      ¬ IsDiscreteConformal g (conjPolyhedralMetric g) :=
  ⟨isUnorientedDiscreteConformal_conjPolyhedralMetric
      (isDelaunay_equilateralGeodesicTriangulation
        isConnected_torusTriRibbonGraph isTriangulation_torusTriRibbonGraph),
    not_isDiscreteConformal_conjPolyhedralMetric _⟩

/-- Non-tautology witness (`[Nontrivial (Fin 2)]`): `flatPlaneMetric` and
`flatPlaneMetric.scale 2 two_pos` do not satisfy `IsUnorientedDiscreteConformal`. -/
theorem not_isUnorientedDiscreteConformal_flatPlaneMetric_scale_two :
    ¬ IsUnorientedDiscreteConformal flatPlaneMetric (flatPlaneMetric.scale 2 two_pos) := by
  rintro ⟨m, d, h₀, hlast, hsteps⟩
  cases m with
  | zero => exact not_isMarkedIsometric_flatPlaneMetric_scale_two (h₀.trans hlast)
  | succ k =>
    obtain ⟨T₁, -⟩ := hsteps 0
    have hcomp : IsCompact (Set.univ : Set ℂ) :=
      T₁.surfHomeomorph.range_coe ▸ isCompact_range T₁.surfHomeomorph.continuous
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hcomp.isBounded
    have hdist := hC (Set.mem_univ (0 : ℂ)) (Set.mem_univ ((max C 0 + 1 : ℝ) : ℂ))
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hdist
    linarith [le_max_left C 0]

/-- Non-tautology witness (`[Nontrivial (Fin 2)]`): `flatPlaneMetric` and
`flatPlaneMetric.scale 2 two_pos` do not satisfy `IsUnorientedDelaunayVertexStep`. -/
theorem not_isUnorientedDelaunayVertexStep_flatPlaneMetric_scale_two :
    ¬ IsUnorientedDelaunayVertexStep flatPlaneMetric (flatPlaneMetric.scale 2 two_pos) :=
  fun h ↦ not_isUnorientedDiscreteConformal_flatPlaneMetric_scale_two
    ⟨1, ![flatPlaneMetric, flatPlaneMetric.scale 2 two_pos],
      IsMarkedIsometric.refl flatPlaneMetric,
      IsMarkedIsometric.refl (flatPlaneMetric.scale 2 two_pos), fun r ↦ by
        fin_cases r
        exact h⟩

/-! ### Part 2: Penner Positive-Orthant Coordinates, Polyhedral Cones, and Non-Compactness -/

/-- The open positive orthant `(0, ∞)^V = {z : V → ℝ | ∀ v, 0 < z v}` of Penner horocycle
weights. -/
def PositiveOrthant (V : Type*) : Set (V → ℝ) := {z : V → ℝ | ∀ v : V, 0 < z v}

/-- Definitional unfolding of `PositiveOrthant`. -/
theorem positiveOrthant_def (V : Type*) :
    PositiveOrthant V = {z : V → ℝ | ∀ v : V, 0 < z v} := by
  rfl

@[simp, grind =]
theorem mem_positiveOrthant_iff {V : Type*} {z : V → ℝ} :
    z ∈ PositiveOrthant V ↔ ∀ v : V, 0 < z v := by
  rfl

/-- `PositiveOrthant V` is convex over `ℝ`. -/
theorem convex_positiveOrthant (V : Type*) : Convex ℝ (PositiveOrthant V) := by
  intro x hx y hy a b ha hb hab v
  simp only [mem_positiveOrthant_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    simpa using hy v
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx v)) (mul_nonneg hb (hy v).le)

/-- `PositiveOrthant V` is open in `V → ℝ` when `V` is finite. -/
theorem isOpen_positiveOrthant (V : Type*) [Finite V] : IsOpen (PositiveOrthant V) := by
  have heq : PositiveOrthant V = ⋂ v : V, (fun z : V → ℝ ↦ z v) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext z
    simp [PositiveOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun v ↦ isOpen_Ioi.preimage (continuous_apply v)

/-- Non-tautology witness: `0 ∉ PositiveOrthant V` whenever `V` is nonempty. -/
theorem zero_notMem_positiveOrthant (V : Type*) [Nonempty V] :
    (0 : V → ℝ) ∉ PositiveOrthant V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact fun hz ↦ lt_irrefl (0 : ℝ) (hz v₀)

/-- Penner coordinate map `u ↦ (v ↦ exp (-u v))` sending logarithmic conformal factors into
`PositiveOrthant V`. -/
def pennerCoord {V : Type*} (u : V → ℝ) : V → ℝ := fun v ↦ Real.exp (-u v)

/-- Definitional unfolding of `pennerCoord`. -/
theorem pennerCoord_def {V : Type*} (u : V → ℝ) :
    pennerCoord u = fun v ↦ Real.exp (-u v) := by
  rfl

@[simp, grind =]
theorem pennerCoord_apply {V : Type*} (u : V → ℝ) (v : V) :
    pennerCoord u v = Real.exp (-u v) := by
  rfl

@[simp]
theorem pennerCoord_zero {V : Type*} : pennerCoord (0 : V → ℝ) = 1 := by
  ext v
  simp [pennerCoord_apply]

/-- Adding a constant shift `c` to `u` rescales `pennerCoord u` by `Real.exp (-c)`. -/
theorem pennerCoord_add_const {V : Type*} (u : V → ℝ) (c : ℝ) :
    pennerCoord (fun v ↦ u v + c) = Real.exp (-c) • pennerCoord u := by
  ext v
  rw [pennerCoord_apply, Pi.smul_apply, smul_eq_mul, pennerCoord_apply, ← Real.exp_add]
  congr 1
  ring

/-- `pennerCoord u` lies in `PositiveOrthant V` for every `u : V → ℝ`. -/
theorem pennerCoord_mem_positiveOrthant {V : Type*} (u : V → ℝ) :
    pennerCoord u ∈ PositiveOrthant V := fun v ↦ Real.exp_pos (-u v)

/-- `pennerCoord` is injective on `V → ℝ`. -/
theorem pennerCoord_injective {V : Type*} : Function.Injective (pennerCoord (V := V)) :=
  fun _ _ h ↦ funext fun v ↦ neg_injective (Real.exp_injective (congrFun h v))

/-- Homeomorphism `(V → ℝ) ≃ₜ PositiveOrthant V` given by `pennerCoord` with inverse
`z ↦ (v ↦ -Real.log (z.1 v))`. -/
def pennerHomeomorph (V : Type*) : (V → ℝ) ≃ₜ PositiveOrthant V where
  toFun u := ⟨pennerCoord u, pennerCoord_mem_positiveOrthant u⟩
  invFun z v := -Real.log (z.1 v)
  left_inv u := by
    ext v
    simp [pennerCoord_apply]
  right_inv z := by
    ext v
    simp [pennerCoord_apply, Real.exp_log (z.2 v)]
  continuous_toFun :=
    (continuous_pi fun v ↦ Real.continuous_exp.comp (continuous_apply v).neg).subtype_mk _
  continuous_invFun := continuous_pi fun v ↦
    (Real.continuousOn_log.comp_continuous
      ((continuous_apply v).comp continuous_subtype_val) fun z ↦ (z.2 v).ne').neg

/-- Definitional characterization of `pennerHomeomorph` on forward values. -/
theorem pennerHomeomorph_def (V : Type*) (u : V → ℝ) :
    pennerHomeomorph V u = ⟨pennerCoord u, pennerCoord_mem_positiveOrthant u⟩ := by
  rfl

@[simp, grind =]
theorem pennerHomeomorph_apply_coe {V : Type*} (u : V → ℝ) :
    (pennerHomeomorph V u : V → ℝ) = pennerCoord u := by
  rfl

@[simp, grind =]
theorem pennerHomeomorph_symm_apply {V : Type*} (z : PositiveOrthant V) (v : V) :
    (pennerHomeomorph V).symm z v = -Real.log (z.1 v) := by
  rfl

/-- A subset `A ⊆ (V → ℝ)` is a **Penner polyhedral cone** if `pennerCoord '' A` is cut out inside
`PositiveOrthant V` by finitely many homogeneous linear inequalities `L i z ≤ 0`. -/
def IsPennerPolyhedralCone {V : Type*} (A : Set (V → ℝ)) : Prop :=
  ∃ (k : ℕ) (L : Fin k → ((V → ℝ) →ₗ[ℝ] ℝ)),
    pennerCoord '' A = PositiveOrthant V ∩ {z : V → ℝ | ∀ i : Fin k, L i z ≤ 0}

/-- Definitional unfolding of `IsPennerPolyhedralCone`. -/
theorem isPennerPolyhedralCone_def {V : Type*} (A : Set (V → ℝ)) :
    IsPennerPolyhedralCone A ↔
      ∃ (k : ℕ) (L : Fin k → ((V → ℝ) →ₗ[ℝ] ℝ)),
        pennerCoord '' A = PositiveOrthant V ∩ {z : V → ℝ | ∀ i : Fin k, L i z ≤ 0} := by
  rfl

namespace IsPennerPolyhedralCone

/-- The Penner image `pennerCoord '' A` of a Penner polyhedral cone `A` is convex in `V → ℝ`. -/
theorem convex_image {V : Type*} {A : Set (V → ℝ)} (hA : IsPennerPolyhedralCone A) :
    Convex ℝ (pennerCoord '' A) := by
  obtain ⟨k, L, heq⟩ := hA
  have hcones : {z : V → ℝ | ∀ i : Fin k, L i z ≤ 0} = ⋂ i : Fin k, L i ⁻¹' Set.Iic 0 := by
    ext z
    simp
  rw [heq, hcones]
  exact (convex_positiveOrthant V).inter
    (convex_iInter fun i ↦ (convex_Iic (0 : ℝ)).linear_preimage (L i))

/-- Every Penner polyhedral cone `A` is invariant under uniform additive shifts
`u ↦ fun v ↦ u v + c`. -/
theorem add_const_mem {V : Type*} {A : Set (V → ℝ)} (hA : IsPennerPolyhedralCone A)
    {u : V → ℝ} (hu : u ∈ A) (c : ℝ) : (fun v ↦ u v + c) ∈ A := by
  obtain ⟨k, L, heq⟩ := hA
  have hmem_u : pennerCoord u ∈ PositiveOrthant V ∩ {z : V → ℝ | ∀ i : Fin k, L i z ≤ 0} :=
    heq ▸ Set.mem_image_of_mem pennerCoord hu
  have hmem_shift : pennerCoord (fun v ↦ u v + c) ∈ pennerCoord '' A := by
    rw [heq]
    refine ⟨pennerCoord_mem_positiveOrthant _, fun i ↦ ?_⟩
    rw [pennerCoord_add_const, map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-c)).le (hmem_u.2 i)
  obtain ⟨w, hw, hw_eq⟩ := hmem_shift
  exact pennerCoord_injective hw_eq ▸ hw

/-- Every Penner polyhedral cone `A ⊆ (V → ℝ)` on a finite vertex set `V` is closed. -/
theorem isClosed {V : Type*} [Finite V] {A : Set (V → ℝ)} (hA : IsPennerPolyhedralCone A) :
    IsClosed A := by
  cases nonempty_fintype V
  obtain ⟨k, L, heq⟩ := hA
  have hpre : A = ⋂ i : Fin k, (fun u : V → ℝ ↦ L i (pennerCoord u)) ⁻¹' Set.Iic (0 : ℝ) := by
    ext u
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    refine ⟨fun hu i ↦ (heq ▸ Set.mem_image_of_mem pennerCoord hu).2 i, fun hL ↦ ?_⟩
    obtain ⟨w, hw, hw_eq⟩ : pennerCoord u ∈ pennerCoord '' A :=
      heq.symm ▸ ⟨pennerCoord_mem_positiveOrthant u, hL⟩
    exact pennerCoord_injective hw_eq ▸ hw
  rw [hpre]
  have hcont : Continuous (pennerCoord (V := V)) :=
    continuous_pi fun v ↦ Real.continuous_exp.comp (continuous_apply v).neg
  exact isClosed_iInter fun i ↦
    isClosed_Iic.preimage ((L i).continuous_of_finiteDimensional.comp hcont)

/-- Every nonempty Penner polyhedral cone `A ⊆ (V → ℝ)` is path-connected (via straight-line
interpolation in Penner coordinates pulled back along `(pennerHomeomorph V).symm`). -/
theorem isPathConnected {V : Type*} {A : Set (V → ℝ)} (hA : IsPennerPolyhedralCone A)
    (hne : A.Nonempty) : IsPathConnected A := by
  obtain ⟨u₀, hu₀⟩ := hne
  refine ⟨u₀, hu₀, fun {u₁} hu₁ ↦ ?_⟩
  have hseg : ∀ t : unitInterval,
      (1 - (t : ℝ)) • pennerCoord u₀ + (t : ℝ) • pennerCoord u₁ ∈ pennerCoord '' A := fun t ↦
    hA.convex_image (Set.mem_image_of_mem pennerCoord hu₀)
      (Set.mem_image_of_mem pennerCoord hu₁) (sub_nonneg.mpr t.2.2) t.2.1
      (sub_add_cancel 1 (t : ℝ))
  have hseg_pos : ∀ t : unitInterval,
      (1 - (t : ℝ)) • pennerCoord u₀ + (t : ℝ) • pennerCoord u₁ ∈ PositiveOrthant V := fun t ↦ by
    obtain ⟨w, -, hw⟩ := hseg t
    exact hw ▸ pennerCoord_mem_positiveOrthant w
  let γz : C(unitInterval, PositiveOrthant V) :=
    ⟨fun t ↦ ⟨(1 - (t : ℝ)) • pennerCoord u₀ + (t : ℝ) • pennerCoord u₁, hseg_pos t⟩,
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)).subtype_mk _⟩
  let γ : Path u₀ u₁ :=
    { toFun := fun t ↦ (pennerHomeomorph V).symm (γz t)
      continuous_toFun := (pennerHomeomorph V).symm.continuous.comp γz.continuous
      source' := by
        have h0 : γz 0 = pennerHomeomorph V u₀ := by
          ext v
          simp [γz]
        rw [h0, Homeomorph.symm_apply_apply]
      target' := by
        have h1 : γz 1 = pennerHomeomorph V u₁ := by
          ext v
          simp [γz]
        rw [h1, Homeomorph.symm_apply_apply] }
  refine ⟨γ, fun t ↦ ?_⟩
  obtain ⟨w, hw, hw_eq⟩ := hseg t
  change (pennerHomeomorph V).symm (γz t) ∈ A
  rw [show γz t = pennerHomeomorph V w from Subtype.ext hw_eq.symm, Homeomorph.symm_apply_apply]
  exact hw

end IsPennerPolyhedralCone

/-- Positive witness (`[Nontrivial (Fin 2)]`): `Set.univ : Set (Fin 2 → ℝ)` is a Penner polyhedral
cone (`k = 0`). -/
theorem isPennerPolyhedralCone_univ : IsPennerPolyhedralCone (Set.univ : Set (Fin 2 → ℝ)) := by
  refine ⟨0, Fin.elim0, ?_⟩
  ext z
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq,
    IsEmpty.forall_iff, and_true]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ pennerCoord_mem_positiveOrthant u,
    fun hz ↦ ⟨(pennerHomeomorph (Fin 2)).symm ⟨z, hz⟩,
      congrArg Subtype.val ((pennerHomeomorph (Fin 2)).apply_symm_apply ⟨z, hz⟩)⟩⟩

/-- Negative witness (`[Nontrivial (Fin 2)]`): `{0} : Set (Fin 2 → ℝ)` is not a Penner polyhedral
cone because it violates additive shift invariance. -/
theorem not_isPennerPolyhedralCone_singleton_zero :
    ¬ IsPennerPolyhedralCone ({0} : Set (Fin 2 → ℝ)) := by
  intro h
  have hmem := h.add_const_mem (Set.mem_singleton (0 : Fin 2 → ℝ)) 1
  have heq : (fun v : Fin 2 ↦ (0 : Fin 2 → ℝ) v + 1) (0 : Fin 2) = (0 : Fin 2 → ℝ) (0 : Fin 2) :=
    congrFun (Set.mem_singleton_iff.mp hmem) 0
  norm_num at heq

private lemma eval_image_eq_univ_of_nonempty_add_const {V : Type*} (v₀ : V) {A : Set (V → ℝ)}
    (hne : A.Nonempty) (hshift : ∀ u ∈ A, ∀ c : ℝ, (fun v ↦ u v + c) ∈ A) :
    Function.eval v₀ '' A = Set.univ := by
  obtain ⟨u₀, hu₀⟩ := hne
  ext r
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  exact ⟨fun v ↦ u₀ v + (r - u₀ v₀), hshift u₀ hu₀ (r - u₀ v₀), add_sub_cancel (u₀ v₀) r⟩

private lemma not_isBounded_univ_real : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := by
  intro hbdd
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  have hd := hC (Set.mem_univ (0 : ℝ)) (Set.mem_univ (max C 0 + 1))
  rw [dist_zero_left, Real.norm_of_nonneg (by positivity)] at hd
  linarith [le_max_left C 0]

/-- Every nonempty shift-invariant subset `A ⊆ (V → ℝ)` (`[Nonempty V]`) is unbounded. -/
theorem not_isBounded_of_nonempty_add_const {V : Type*} [Nonempty V] {A : Set (V → ℝ)}
    (hne : A.Nonempty) (hshift : ∀ u ∈ A, ∀ c : ℝ, (fun v ↦ u v + c) ∈ A) :
    ¬ Bornology.IsBounded A := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro hbdd
  exact not_isBounded_univ_real
    (eval_image_eq_univ_of_nonempty_add_const v₀ hne hshift ▸ hbdd.image_eval v₀)

/-- Every nonempty shift-invariant subset `A ⊆ (V → ℝ)` (`[Nonempty V]`) is non-compact. -/
theorem not_isCompact_of_nonempty_add_const {V : Type*} [Nonempty V] {A : Set (V → ℝ)}
    (hne : A.Nonempty) (hshift : ∀ u ∈ A, ∀ c : ℝ, (fun v ↦ u v + c) ∈ A) : ¬ IsCompact A := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro hK
  exact not_isBounded_univ_real (eval_image_eq_univ_of_nonempty_add_const v₀ hne hshift ▸
    (hK.image (continuous_apply v₀)).isBounded)

/-- No nonempty shift-invariant subset `A ⊆ (V → ℝ)` (`[Nonempty V]`) is homeomorphic to any
compact topological space `K`. -/
theorem isEmpty_homeomorph_compact_of_nonempty_add_const {V : Type*} [Nonempty V]
    {A : Set (V → ℝ)} (hne : A.Nonempty) (hshift : ∀ u ∈ A, ∀ c : ℝ, (fun v ↦ u v + c) ∈ A)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] : IsEmpty (A ≃ₜ K) :=
  ⟨fun e ↦ not_isCompact_of_nonempty_add_const hne hshift
    (isCompact_iff_compactSpace.mpr e.symm.compactSpace)⟩

/-! ### Part 3: Base Cases and Sharpness Counterexamples for Discrete Uniformization -/

private lemma vertexDegree_tetraRibbonGraph (v : tetraRibbonGraph.Vertex) :
    tetraRibbonGraph.vertexDegree v = 3 := by
  obtain ⟨d, rfl⟩ := tetraRibbonGraph.vertexOf_surjective v
  have hall : ∀ x : tetraRibbonGraph.D,
      tetraRibbonGraph.vertexDegree (tetraRibbonGraph.vertexOf x) = 3 := by decide
  exact hall d

private lemma vertexDegree_genusTwoTriRibbonGraph (v : genusTwoTriRibbonGraph.Vertex) :
    genusTwoTriRibbonGraph.vertexDegree v = 12 := by
  obtain ⟨d, rfl⟩ := genusTwoTriRibbonGraph.vertexOf_surjective v
  have hall : ∀ x : genusTwoTriRibbonGraph.D,
      genusTwoTriRibbonGraph.vertexDegree (genusTwoTriRibbonGraph.vertexOf x) = 12 := by decide
  exact hall d

/-- **Positive Euler-characteristic constant-curvature base case** ($\chi = 2$,
`[Nontrivial tetraRibbonGraph.Vertex]`): the tetrahedral equilateral polyhedral surface admits a
discrete conformal metric with constant curvature `π` at all `4` vertices and total `4π`. -/
theorem tetra_constant_curvature_uniformization :
    ∃ g' : PolyhedralMetric
        (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph)
        (equilateralVertexEmbed isConnected_tetraRibbonGraph),
      IsDiscreteConformal (equilateralPolyhedralMetric isConnected_tetraRibbonGraph
        isTriangulation_tetraRibbonGraph) g' ∧
      (∀ v, g'.vertexCurvature v = Real.pi) ∧ ∑ v, g'.vertexCurvature v = 4 * Real.pi := by
  let g₀ := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
    isTriangulation_tetraRibbonGraph
  refine ⟨g₀, IsDiscreteConformal.refl g₀, fun v ↦ ?_, ?_⟩
  · rw [equilateralPolyhedralMetric_vertexCurvature, vertexDegree_tetraRibbonGraph v]
    push_cast
    ring
  · have hgb := (equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph).sum_vertexCurvature_eq_two_pi_mul_graphEulerChar
    rw [equilateralGeodesicTriangulation_G, eulerChar_tetraRibbonGraph] at hgb
    push_cast at hgb
    linarith

/-- **Negative Euler-characteristic constant-curvature base case** ($\chi = -2$,
`[Nontrivial genusTwoTriRibbonGraph.Vertex]`): the genus-`2` `(12, 12)` equilateral polyhedral
surface admits a discrete conformal metric with constant curvature `-2π` and total `-4π`. -/
theorem genusTwo_constant_curvature_uniformization :
    ∃ g' : PolyhedralMetric
        (TauCeti.EquilateralSurface genusTwoTriRibbonGraph isConnected_genusTwoTriRibbonGraph)
        (equilateralVertexEmbed isConnected_genusTwoTriRibbonGraph),
      IsDiscreteConformal (equilateralPolyhedralMetric isConnected_genusTwoTriRibbonGraph
        isTriangulation_genusTwoTriRibbonGraph) g' ∧
      (∀ v, g'.vertexCurvature v = -2 * Real.pi) ∧ ∑ v, g'.vertexCurvature v = -4 * Real.pi := by
  let g₀ := equilateralPolyhedralMetric isConnected_genusTwoTriRibbonGraph
    isTriangulation_genusTwoTriRibbonGraph
  refine ⟨g₀, IsDiscreteConformal.refl g₀, fun v ↦ ?_, ?_⟩
  · rw [equilateralPolyhedralMetric_vertexCurvature, vertexDegree_genusTwoTriRibbonGraph v]
    push_cast
    ring
  · have hgb := (equilateralGeodesicTriangulation isConnected_genusTwoTriRibbonGraph
      isTriangulation_genusTwoTriRibbonGraph).sum_vertexCurvature_eq_two_pi_mul_graphEulerChar
    rw [equilateralGeodesicTriangulation_G, eulerChar_genusTwoTriRibbonGraph] at hgb
    push_cast at hgb
    linarith

/-- **Sharpness of the Gauss–Bonnet hypothesis**: if `∑ v, Kstar v ≠ 2 * π * χ(S)`, no polyhedral
metric on `(S, embed)` admitting a geodesic triangulation can realize vertex curvature `Kstar`. -/
theorem not_exists_triangulated_metric_of_sum_ne_two_pi_eulerChar
    {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] {embed : V ↪ S} {Kstar : V → ℝ}
    (hsum : ∑ v : V, Kstar v ≠ 2 * Real.pi * (TauCeti.eulerChar S : ℝ)) :
    ¬ ∃ g' : PolyhedralMetric S embed,
      Nonempty (GeodesicTriangulation g') ∧ g'.vertexCurvature = Kstar := by
  rintro ⟨g', ⟨T⟩, rfl⟩
  exact hsum T.sum_vertexCurvature_eq_two_pi_mul_eulerChar

/-- **Sharpness of `Kstar v < 2π`**: if `2π ≤ Kstar v` at some marked vertex `v`, no polyhedral
metric on `(S, embed)` can realize vertex curvature `Kstar`. -/
theorem not_exists_polyhedralMetric_of_two_pi_le
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S} {Kstar : V → ℝ}
    (hK : ∃ v : V, 2 * Real.pi ≤ Kstar v) :
    ¬ ∃ g' : PolyhedralMetric S embed, g'.vertexCurvature = Kstar := by
  rintro ⟨g', rfl⟩
  obtain ⟨v, hv⟩ := hK
  linarith [g'.vertexCurvature_lt_two_pi v]

/-- **Fixed-triangulation degree lower bound on vertex-scaled curvature**: for any geodesic
triangulation `T`, admissible conformal factor `u ∈ Ω_T`, and marked vertex `v`, every incident
corner angle is strictly less than `π`, forcing
`(2 - deg_G(ν⁻¹(v))) * π < T.scaledCurvature u v`. -/
theorem GeodesicTriangulation.two_sub_vertexDegree_mul_pi_lt_scaledCurvature
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) (v : V) :
    (2 - (T.G.vertexDegree (T.vertEquiv.symm v) : ℝ)) * Real.pi < T.scaledCurvature u v := by
  let s : Finset T.G.D := Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v)
  have hcard : s.card = T.G.vertexDegree (T.vertEquiv.symm v) :=
    (T.G.vertexDegree_def (T.vertEquiv.symm v)).symm
  have hs_ne : s.Nonempty :=
    Finset.card_pos.mp (hcard.symm ▸ T.G.vertexDegree_pos (T.vertEquiv.symm v))
  have hsum_lt : ∑ d ∈ s, T.dartCornerAngle u d <
      (T.G.vertexDegree (T.vertEquiv.symm v) : ℝ) * Real.pi := by
    calc ∑ d ∈ s, T.dartCornerAngle u d
        < ∑ _d ∈ s, Real.pi := Finset.sum_lt_sum_of_nonempty hs_ne fun d _ ↦ by
          rw [T.dartCornerAngle_def]
          exact vertexScalingAngle_lt_pi ((T.isAdmissible_def u).mp hu d) 0
      _ = (T.G.vertexDegree (T.vertEquiv.symm v) : ℝ) * Real.pi := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [T.scaledCurvature_def]
  change (2 - (T.G.vertexDegree (T.vertEquiv.symm v) : ℝ)) * Real.pi <
    2 * Real.pi - ∑ d ∈ s, T.dartCornerAngle u d
  linarith

/-- **Necessity of Delaunay retriangulation on `tetraRibbonGraph`**: there exists a target curvature
`Kstar : tetraRibbonGraph.Vertex → ℝ` satisfying both discrete uniformization hypotheses
(`∀ v, Kstar v < 2π` and `∑ v, Kstar v = 2π χ`) that cannot be realized by any admissible conformal
factor `u ∈ Ω_{T_tet}` on the fixed tetrahedral triangulation `T_tet`. -/
theorem tetra_exists_gaussBonnet_target_unachievable_without_retriangulation :
    let T_tet := equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    ∃ Kstar : tetraRibbonGraph.Vertex → ℝ,
      (∀ v : tetraRibbonGraph.Vertex, Kstar v < 2 * Real.pi) ∧
      ∑ v : tetraRibbonGraph.Vertex, Kstar v =
        2 * Real.pi * (tetraRibbonGraph.eulerChar : ℝ) ∧
      ∀ u : tetraRibbonGraph.Vertex → ℝ,
        T_tet.IsAdmissible u → T_tet.scaledCurvature u ≠ Kstar := by
  classical
  intro T_tet
  let v₀ : tetraRibbonGraph.Vertex := tetraRibbonGraph.vertexOf (0 : Fin 12)
  let Kstar : tetraRibbonGraph.Vertex → ℝ :=
    fun v ↦ if v = v₀ then -3 * Real.pi / 2 else 11 * Real.pi / 6
  refine ⟨Kstar, fun v ↦ ?_, ?_, ?_⟩
  · by_cases hv : v = v₀
    · simp only [Kstar, hv, ↓reduceIte]
      linarith [Real.pi_pos]
    · simp only [Kstar, hv, ↓reduceIte]
      linarith [Real.pi_pos]
  · have hcard : Fintype.card tetraRibbonGraph.Vertex = 4 := by decide
    have herase : ((Finset.univ : Finset tetraRibbonGraph.Vertex).erase v₀).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard]
    have hsum_erase : ∑ v ∈ (Finset.univ : Finset tetraRibbonGraph.Vertex).erase v₀, Kstar v =
        3 * (11 * Real.pi / 6) := by
      rw [Finset.sum_congr rfl fun v hv ↦ show Kstar v = 11 * Real.pi / 6 by
        simp [Kstar, Finset.ne_of_mem_erase hv], Finset.sum_const, herase, nsmul_eq_mul,
        Nat.cast_ofNat]
    have htot := (Finset.add_sum_erase Finset.univ Kstar (Finset.mem_univ v₀)).symm
    have hv₀ : Kstar v₀ = -3 * Real.pi / 2 := by simp [Kstar]
    rw [htot, hv₀, hsum_erase, eulerChar_tetraRibbonGraph]
    push_cast
    ring
  · intro u hu heq
    have hdeg_all : ∀ (G : PaperLib.RibbonGraph.{0}), G = tetraRibbonGraph →
        ∀ w : G.Vertex, G.vertexDegree w = 3 := by
      rintro _ rfl
      exact vertexDegree_tetraRibbonGraph
    have hdeg : T_tet.G.vertexDegree (T_tet.vertEquiv.symm v₀) = 3 :=
      hdeg_all T_tet.G (equilateralGeodesicTriangulation_G _ _) (T_tet.vertEquiv.symm v₀)
    have hlt := T_tet.two_sub_vertexDegree_mul_pi_lt_scaledCurvature hu v₀
    have hv₀ : Kstar v₀ = -3 * Real.pi / 2 := by simp [Kstar]
    rw [hdeg, heq, hv₀] at hlt
    push_cast at hlt
    linarith [Real.pi_pos]

end DiscreteConformal

end
