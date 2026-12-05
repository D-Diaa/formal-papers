module

public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral
public import PaperLib.Geometry.EuclideanConeSurface.PlanarPolytopePolygon
public import PaperLib.Geometry.Metric.ReshetnyakGluing.DoubleChordCurves

import PaperLib.Geometry.EuclideanConeSurface.PlanarDoubleSphere

/-!
# Doubly-Covered Closed Quasigeodesics on Intrinsic Convex Polyhedral Spheres

This module defines Pogorelov's degenerate doubly-covered simple closed quasigeodesics
(`PaperLib.Geometry.Euclidean.DoublyCoveredQuasigeodesic`) and the unified closed-quasigeodesic
type (`PaperLib.Geometry.Euclidean.ClosedQuasigeodesic`) on intrinsic convex polyhedral spheres
(`PolyhedralSurface.ConvexPolyhedralSphere`), together with unconditional structural properties
and a constructive existence theorem on metric doubles of planar convex polygons under standard
Lean axioms.

## Main definitions

- `PaperLib.Geometry.Euclidean.DoublyCoveredQuasigeodesic`: a simple polygonal geodesic-arc chain
  joining two distinct endpoints of cone angle at most $\pi$ (curvature $\ge \pi$) with single-ray
  local cone charts at both endpoints and complementary sector angles $0 < \alpha, \beta \le \pi$
  at every interior point.
- `PaperLib.Geometry.Euclidean.DoublyCoveredQuasigeodesic.trace`: the point-set trace of a
  doubly-covered closed quasigeodesic.
- `PaperLib.Geometry.Euclidean.DoublyCoveredQuasigeodesic.arcLength`: the one-way arc length
  $\sum_{i=0}^{m-1} L_i$ of a doubly-covered closed quasigeodesic.
- `PaperLib.Geometry.Euclidean.ClosedQuasigeodesic`: the disjoint union of non-degenerate Jordan
  `PolyhedralSurface.SimpleClosedQuasigeodesic`s and degenerate `DoublyCoveredQuasigeodesic`s,
  together with `PaperLib.Geometry.Euclidean.ClosedQuasigeodesic.carrier`.

## Main results

- `DoublyCoveredQuasigeodesic.arcLength_pos`, `DoublyCoveredQuasigeodesic.start_ne_finish`,
  `DoublyCoveredQuasigeodesic.start_mem_vertices`,
  `DoublyCoveredQuasigeodesic.finish_mem_vertices`: positive arc length and distinct vertex
  endpoints for every doubly-covered closed quasigeodesic.
- `DoublyCoveredQuasigeodesic.isEmpty_of_atMostOne_coneAngle_le_pi` and
  `ClosedQuasigeodesic.exists_simple_eq_carrier_of_atMostOne_coneAngle_le_pi`: an intrinsic convex
  polyhedral sphere with at most one vertex of cone angle $\le \pi$ admits no doubly-covered closed
  quasigeodesics, so every closed quasigeodesic has the carrier of a Jordan simple closed
  quasigeodesic.
- `DoublyCoveredQuasigeodesic.exists_interior_angles_eq_pi_of_notMem_vertices`: at every non-vertex
  interior point, the local cone chart splits into opposite rays at angle $\pi$.
- `PaperLib.Geometry.Euclidean.exists_edge_doublyCoveredQuasigeodesic`: every edge of a strictly
  positively convex planar $m$-gon ($m \ge 3$) whose two endpoints have interior angles at most
  $\pi / 2$ yields a $1$-edge doubly-covered closed quasigeodesic on any intrinsic convex
  polyhedral sphere isometric to the metric double.

## References

- A. V. Pogorelov, *Mat. Sb. (N.S.)* 25(67) (1949), 275--306.
- A. V. Pogorelov, *Extrinsic Geometry of Convex Surfaces*, Transl. Math. Monogr., vol. 35,
  American Mathematical Society, 1973, Ch. II, §5.
- A. D. Alexandrov and V. A. Zalgaller, *Intrinsic Geometry of Surfaces*, Transl. Math. Monogr.,
  vol. 15, American Mathematical Society, 1967, Ch. II.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Grad. Stud. Math., vol. 33,
  American Mathematical Society, 2001.
-/

public section

universe u

open Set Metric Topology BigOperators
open PolyhedralSurface

namespace PaperLib.Geometry.Euclidean

/-! ### 1. Doubly-Covered Quasigeodesics and Closed Quasigeodesics -/

/-- A **doubly-covered simple closed quasigeodesic** `Q` on an intrinsic convex polyhedral sphere
`P`: Pogorelov's degenerate limit of simple closed quasigeodesics in which a simple polygonal arc
of `m ≥ 1` local geodesic edges $\gamma_0, \dots, \gamma_{m-1}$ joins two distinct endpoints
`corner 0` and `corner (Fin.last m)` of cone angle at most $\pi$ (curvature $\ge \pi$, so folding
back onto itself yields exterior sector angle $\theta \le \pi$ and fold-back angle $0 \le \pi$),
pulls back to a single closed ray in local cone charts around both endpoints, and at every
interior point splits the local cone chart into complementary sector angles $0 < \alpha, \beta \le
\pi$ summing to `P.coneAngle q`. -/
structure DoublyCoveredQuasigeodesic (P : ConvexPolyhedralSphere.{u}) where
  /-- Number of local geodesic-arc edges along the underlying simple arc. -/
  numSides : ℕ
  /-- At least one geodesic edge arc. -/
  numSides_pos : 0 < numSides
  /-- Corner sequence `corner 0, ..., corner numSides` along the simple arc. -/
  corner : Fin (numSides + 1) → P
  /-- Parametrized local geodesic arcs `edgeArc i : ℝ → P` on `[0, 1]`. -/
  edgeArc : Fin numSides → ℝ → P
  /-- Strictly positive length of each geodesic edge arc. -/
  edgeLen : Fin numSides → ℝ
  /-- Strict positivity of every edge length. -/
  edgeLen_pos : ∀ i : Fin numSides, 0 < edgeLen i
  /-- Each `edgeArc i` is a local geodesic arc from `corner i.castSucc` to `corner i.succ`. -/
  isLocalGeodesicArc : ∀ i : Fin numSides,
    Metric.IsLocalGeodesicArc (edgeArc i) (corner i.castSucc) (corner i.succ) (edgeLen i)
  /-- The trace `⋃ i, edgeArc i '' Icc 0 1` is a simple topological arc (`≃ₜ Icc 0 1`) with
  endpoints `corner 0` and `corner (Fin.last numSides)`. -/
  isSimpleArc :
    ∃ e : Set.Icc (0 : ℝ) 1 ≃ₜ (⋃ i : Fin numSides, edgeArc i '' Icc 0 1),
      (e ⟨0, le_rfl, zero_le_one⟩).1 = corner 0 ∧
      (e ⟨1, zero_le_one, le_rfl⟩).1 = corner (Fin.last numSides)
  /-- Cone angle at the starting endpoint is at most $\pi$ (curvature $\ge \pi$). -/
  coneAngle_start_le_pi : P.coneAngle (corner 0) ≤ Real.pi
  /-- Cone angle at the ending endpoint is at most $\pi$ (curvature $\ge \pi$). -/
  coneAngle_end_le_pi : P.coneAngle (corner (Fin.last numSides)) ≤ Real.pi
  /-- Near `corner 0`, the trace pulls back in an apex-fixing isometric cone chart to a single
  closed ray. -/
  startRayChart :
    have : Fact (0 < P.coneAngle (corner 0)) := ⟨P.coneAngle_pos (corner 0)⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (P.coneAngle (corner 0)))) r → P)
      (u₀ : ℝ),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = corner 0 ∧
      Set.range φ = Metric.closedBall (corner 0) r ∧
      φ ⁻¹' (⋃ i : Fin numSides, edgeArc i '' Icc 0 1) =
        {x | x.1 = .vertex ∨
          ∃ (ρ : ℝ) (hρ : 0 < ρ), x.1 = .ray (u₀ : AddCircle (P.coneAngle (corner 0))) ρ hρ}
  /-- Near `corner (Fin.last numSides)`, the trace pulls back in an apex-fixing isometric cone
  chart to a single closed ray. -/
  endRayChart :
    have : Fact (0 < P.coneAngle (corner (Fin.last numSides))) :=
      ⟨P.coneAngle_pos (corner (Fin.last numSides))⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (P.coneAngle (corner (Fin.last numSides))))) r →
          P)
      (u₀ : ℝ),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = corner (Fin.last numSides) ∧
      Set.range φ = Metric.closedBall (corner (Fin.last numSides)) r ∧
      φ ⁻¹' (⋃ i : Fin numSides, edgeArc i '' Icc 0 1) =
        {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
          x.1 = .ray (u₀ : AddCircle (P.coneAngle (corner (Fin.last numSides)))) ρ hρ}
  /-- At every interior point `q` of the arc, an apex-fixing isometric cone chart pulls the trace
  back to two rays separating complementary sector angles $0 < \alpha, \beta \le \pi$ summing to
  `P.coneAngle q`. -/
  interiorSectorAngles :
    ∀ q ∈ (⋃ i : Fin numSides, edgeArc i '' Icc 0 1) \ {corner 0, corner (Fin.last numSides)},
      have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
      ∃ (α β : ℝ), 0 < α ∧ α ≤ Real.pi ∧ 0 < β ∧ β ≤ Real.pi ∧ α + β = P.coneAngle q ∧
      ∃ (r : ℝ) (hr : 0 < r)
        (φ : Metric.closedBall
            (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r → P)
        (u₀ : ℝ),
        Isometry φ ∧
        φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q ∧
        Set.range φ = Metric.closedBall q r ∧
        φ ⁻¹' (⋃ i : Fin numSides, edgeArc i '' Icc 0 1) =
          {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
            x.1 = .ray (u₀ : AddCircle (P.coneAngle q)) ρ hρ ∨
            x.1 = .ray ((u₀ + α : ℝ) : AddCircle (P.coneAngle q)) ρ hρ}

namespace DoublyCoveredQuasigeodesic

variable {P : ConvexPolyhedralSphere.{u}} (Q : DoublyCoveredQuasigeodesic P)

/-- Point-set trace `⋃ i, Q.edgeArc i '' Icc 0 1` of the doubly-covered arc `Q`. -/
@[expose] def trace : Set P :=
  ⋃ i : Fin Q.numSides, Q.edgeArc i '' Icc 0 1

/-- Total one-way arc length $\sum_{i=0}^{m-1} L_i$ of `Q` (half the traversed closed-curve
length). -/
@[expose] def arcLength : ℝ :=
  ∑ i : Fin Q.numSides, Q.edgeLen i

/-- The one-way arc length of a `DoublyCoveredQuasigeodesic` is strictly positive. -/
theorem arcLength_pos : 0 < Q.arcLength := by
  have : Nonempty (Fin Q.numSides) := ⟨⟨0, Q.numSides_pos⟩⟩
  exact Finset.sum_pos (fun i _ ↦ Q.edgeLen_pos i) Finset.univ_nonempty

/-- The two endpoints of a `DoublyCoveredQuasigeodesic` are distinct. -/
theorem start_ne_finish : Q.corner 0 ≠ Q.corner (Fin.last Q.numSides) := by
  intro heq
  obtain ⟨e, he0, he1⟩ := Q.isSimpleArc
  have hsub : e ⟨0, le_rfl, zero_le_one⟩ = e ⟨1, zero_le_one, le_rfl⟩ :=
    Subtype.ext (he0.trans (heq.trans he1.symm))
  have h01 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ :=
    e.injective hsub
  have hreal : (0 : ℝ) = 1 := congrArg Subtype.val h01
  norm_num at hreal

/-- The starting endpoint of a `DoublyCoveredQuasigeodesic` is a vertex of `P`. -/
theorem start_mem_vertices : Q.corner 0 ∈ P.vertices :=
  (P.mem_vertices_iff (Q.corner 0)).mpr
    (lt_of_le_of_lt Q.coneAngle_start_le_pi (by linarith [Real.pi_pos]))

/-- The ending endpoint of a `DoublyCoveredQuasigeodesic` is a vertex of `P`. -/
theorem finish_mem_vertices : Q.corner (Fin.last Q.numSides) ∈ P.vertices :=
  (P.mem_vertices_iff (Q.corner (Fin.last Q.numSides))).mpr
    (lt_of_le_of_lt Q.coneAngle_end_le_pi (by linarith [Real.pi_pos]))

/-- No intrinsic convex polyhedral sphere with at most one vertex of cone angle $\le \pi$ admits a
doubly-covered closed quasigeodesic. -/
theorem isEmpty_of_atMostOne_coneAngle_le_pi
    (h : ∀ v₁ ∈ P.vertices, ∀ v₂ ∈ P.vertices,
      P.coneAngle v₁ ≤ Real.pi → P.coneAngle v₂ ≤ Real.pi → v₁ = v₂) :
    IsEmpty (DoublyCoveredQuasigeodesic P) :=
  ⟨fun Q ↦ Q.start_ne_finish
    (h _ Q.start_mem_vertices _ Q.finish_mem_vertices
      Q.coneAngle_start_le_pi Q.coneAngle_end_le_pi)⟩

/-- At every non-vertex interior point of a `DoublyCoveredQuasigeodesic`, the local cone chart has
cone angle $2\pi$ and opposite ray separation $\pi$. -/
theorem exists_interior_angles_eq_pi_of_notMem_vertices {q : P}
    (hq : q ∈ Q.trace) (hq0 : q ≠ Q.corner 0) (hqn : q ≠ Q.corner (Fin.last Q.numSides))
    (hnotV : q ∉ P.vertices) :
    have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r → P)
      (u₀ : ℝ),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q ∧
      Set.range φ = Metric.closedBall q r ∧
      φ ⁻¹' Q.trace =
        {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
          x.1 = .ray (u₀ : AddCircle (P.coneAngle q)) ρ hρ ∨
          x.1 = .ray ((u₀ + Real.pi : ℝ) : AddCircle (P.coneAngle q)) ρ hρ} := by
  have hmem : q ∈ Q.trace \ {Q.corner 0, Q.corner (Fin.last Q.numSides)} :=
    ⟨hq, fun h ↦ h.elim hq0 hqn⟩
  obtain ⟨α, β, _, hαπ, _, hβπ, hsum, r, hr, φ, u₀, hφ, hv, hrng, hpre⟩ :=
    Q.interiorSectorAngles q hmem
  have hcone : P.coneAngle q = 2 * Real.pi :=
    le_antisymm (P.coneAngle_le_two_pi q)
      (not_lt.mp ((not_iff_not.mpr (P.mem_vertices_iff q)).mp hnotV))
  have hα : α = Real.pi := by linarith
  subst hα
  exact ⟨r, hr, φ, u₀, hφ, hv, hrng, hpre⟩

end DoublyCoveredQuasigeodesic

/-- A **closed quasigeodesic without self-intersections** on an intrinsic convex polyhedral sphere
`P`, in the sense of Pogorelov (1949): either a non-degenerate polygonal Jordan curve
`SimpleClosedQuasigeodesic P` or a degenerate `DoublyCoveredQuasigeodesic P` joining two distinct
vertices of cone angle at most $\pi$. -/
inductive ClosedQuasigeodesic (P : ConvexPolyhedralSphere.{u}) : Type u where
  /-- Non-degenerate Jordan simple closed quasigeodesic. -/
  | jordan (Q : SimpleClosedQuasigeodesic P) : ClosedQuasigeodesic P
  /-- Degenerate doubly-covered simple geodesic-arc chain between vertices of cone angle
  at most $\pi$. -/
  | doublyCovered (Q : DoublyCoveredQuasigeodesic P) : ClosedQuasigeodesic P

namespace ClosedQuasigeodesic

/-- Point-set carrier of a `ClosedQuasigeodesic` on `P`. -/
@[expose] def carrier {P : ConvexPolyhedralSphere.{u}} : ClosedQuasigeodesic P → Set P
  | .jordan Q => Q.carrier
  | .doublyCovered Q => Q.trace

/-- The carrier of a Jordan `ClosedQuasigeodesic` is the underlying Jordan curve carrier. -/
@[simp]
theorem carrier_jordan {P : ConvexPolyhedralSphere.{u}} (Q : SimpleClosedQuasigeodesic P) :
    (ClosedQuasigeodesic.jordan Q).carrier = Q.carrier := by
  rfl

/-- The carrier of a doubly-covered `ClosedQuasigeodesic` is the underlying arc trace. -/
@[simp]
theorem carrier_doublyCovered {P : ConvexPolyhedralSphere.{u}}
    (Q : DoublyCoveredQuasigeodesic P) :
    (ClosedQuasigeodesic.doublyCovered Q).carrier = Q.trace := by
  rfl

/-- On an intrinsic convex polyhedral sphere with at most one vertex of cone angle at most $\pi$,
every closed quasigeodesic has the same carrier as a non-degenerate Jordan simple closed
quasigeodesic. -/
theorem exists_simple_eq_carrier_of_atMostOne_coneAngle_le_pi
    {P : ConvexPolyhedralSphere.{u}}
    (h : ∀ v₁ ∈ P.vertices, ∀ v₂ ∈ P.vertices,
      P.coneAngle v₁ ≤ Real.pi → P.coneAngle v₂ ≤ Real.pi → v₁ = v₂)
    (Q : ClosedQuasigeodesic P) :
    ∃ S : SimpleClosedQuasigeodesic P, S.carrier = Q.carrier := by
  cases Q with
  | jordan S => exact ⟨S, rfl⟩
  | doublyCovered D =>
    exact (DoublyCoveredQuasigeodesic.isEmpty_of_atMostOne_coneAngle_le_pi h).elim D

end ClosedQuasigeodesic

/-! ### 2. Constructive Doubly-Covered Edges on Planar Convex Polygon Doubles -/

section PlanarDoubleEdge

open scoped RealInnerProductSpace EuclideanGeometry

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def edgeUnitDir (α : ℝ) : E2 :=
  WithLp.toLp 2 ![Real.cos α, Real.sin α]

private lemma edgeUnitDir_apply_zero (α : ℝ) : edgeUnitDir α 0 = Real.cos α := rfl

private lemma edgeUnitDir_apply_one (α : ℝ) : edgeUnitDir α 1 = Real.sin α := rfl

private lemma edgeUnitDir_add_pi (α : ℝ) : edgeUnitDir (α + Real.pi) = -edgeUnitDir α := by
  ext i; fin_cases i
  · change Real.cos (α + Real.pi) = -Real.cos α; exact Real.cos_add_pi α
  · change Real.sin (α + Real.pi) = -Real.sin α; exact Real.sin_add_pi α

private lemma areaForm_edgeUnitDir_shift (u : E2) (ρ φ : ℝ) :
    EuclideanGeometry.stdPlaneOrientation.areaForm u
        (ρ • edgeUnitDir ((EuclideanGeometry.planeToComplexL2 u).arg + φ)) =
      ‖u‖ * ρ * Real.sin φ := by
  set ψ₀ := (EuclideanGeometry.planeToComplexL2 u).arg
  have hu_polar : EuclideanGeometry.planeToComplexL2 u =
      (‖u‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (EuclideanGeometry.planeToComplexL2 u)
    simpa [ψ₀, EuclideanGeometry.planeToComplexL2.norm_map] using h.symm
  have hu0 : u 0 = ‖u‖ * Real.cos ψ₀ := by
    have hre := congr_arg Complex.re hu_polar
    simpa [EuclideanGeometry.planeToComplexL2_re, Complex.exp_ofReal_mul_I_re] using hre
  have hu1 : u 1 = ‖u‖ * Real.sin ψ₀ := by
    have him := congr_arg Complex.im hu_polar
    simpa [EuclideanGeometry.planeToComplexL2_im, Complex.exp_ofReal_mul_I_im] using him
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  have hw0 : (ρ • edgeUnitDir (ψ₀ + φ)) 0 = ρ * Real.cos (ψ₀ + φ) := rfl
  have hw1 : (ρ • edgeUnitDir (ψ₀ + φ)) 1 = ρ * Real.sin (ψ₀ + φ) := rfl
  rw [hu0, hu1, hw0, hw1, Real.sin_add, Real.cos_add]
  linear_combination ‖u‖ * ρ * Real.sin φ * Real.cos_sq_add_sin_sq ψ₀

private lemma eq_norm_smul_edgeUnitDir_arg (u : E2) :
    u = ‖u‖ • edgeUnitDir (EuclideanGeometry.planeToComplexL2 u).arg := by
  set ψ := (EuclideanGeometry.planeToComplexL2 u).arg
  have h := Complex.norm_mul_exp_arg_mul_I (EuclideanGeometry.planeToComplexL2 u)
  rw [EuclideanGeometry.planeToComplexL2.norm_map] at h
  ext i; fin_cases i
  · have hre := congr_arg Complex.re h.symm
    simpa [EuclideanGeometry.planeToComplexL2_re, Complex.exp_ofReal_mul_I_re,
      edgeUnitDir_apply_zero] using hre
  · have him := congr_arg Complex.im h.symm
    simpa [EuclideanGeometry.planeToComplexL2_im, Complex.exp_ofReal_mul_I_im,
      edgeUnitDir_apply_one] using him

private lemma eq_norm_smul_edgeUnitDir_add_angle {u v : E2} (hu : u ≠ 0) :
    let ψ := (EuclideanGeometry.planeToComplexL2 u).arg
    let θ := Polygon.ccwAngle (EuclideanGeometry.planeToComplexL2 u)
      (EuclideanGeometry.planeToComplexL2 v)
    v = ‖v‖ • edgeUnitDir (ψ + θ) := by
  intro ψ θ
  set zu := EuclideanGeometry.planeToComplexL2 u
  set zv := EuclideanGeometry.planeToComplexL2 v
  have hzu : zu ≠ 0 := by simpa [zu] using hu
  have h1 : (‖zv / zu‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = zv / zu :=
    Polygon.norm_mul_exp_ccwAngle_mul_I zu zv
  have h2 : (‖zu‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) = zu :=
    Complex.norm_mul_exp_arg_mul_I zu
  have hnorm : ‖v‖ = ‖zv / zu‖ * ‖zu‖ := by
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzu),
      EuclideanGeometry.planeToComplexL2.norm_map]
  have hzv : zv = (‖v‖ : ℂ) * Complex.exp (((ψ + θ : ℝ) : ℂ) * Complex.I) := by
    calc zv = (zv / zu) * zu := (div_mul_cancel₀ zv hzu).symm
      _ = ((‖zv / zu‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((‖zu‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by rw [h1, h2]
      _ = ((‖zv / zu‖ * ‖zu‖ : ℝ) : ℂ) *
            (Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          push_cast; ring
      _ = (‖v‖ : ℂ) * Complex.exp (((ψ + θ : ℝ) : ℂ) * Complex.I) := by
          rw [← hnorm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  ext i; fin_cases i
  · have hre := congr_arg Complex.re hzv
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re] at hre
    simpa [zv, EuclideanGeometry.planeToComplexL2_re, edgeUnitDir_apply_zero] using hre
  · have him := congr_arg Complex.im hzv
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] at him
    simpa [zv, EuclideanGeometry.planeToComplexL2_im, edgeUnitDir_apply_one] using him

private lemma areaForm_neg_inVec_edge {u v : E2} (hu : u ≠ 0) (ρ s : ℝ) :
    let ψ := (EuclideanGeometry.planeToComplexL2 u).arg
    let θ := Polygon.ccwAngle (EuclideanGeometry.planeToComplexL2 u)
      (EuclideanGeometry.planeToComplexL2 v)
    EuclideanGeometry.stdPlaneOrientation.areaForm (-v) (ρ • edgeUnitDir (ψ + s)) =
      ‖v‖ * ρ * Real.sin (θ - s) := by
  intro ψ θ
  have hv_pol : v = ‖v‖ • edgeUnitDir (ψ + θ) := eq_norm_smul_edgeUnitDir_add_angle hu
  have hv0 : (-v) 0 = -(‖v‖ * Real.cos (ψ + θ)) := by
    conv_lhs => rw [hv_pol]
    rfl
  have hv1 : (-v) 1 = -(‖v‖ * Real.sin (ψ + θ)) := by
    conv_lhs => rw [hv_pol]
    rfl
  have hw0 : (ρ • edgeUnitDir (ψ + s)) 0 = ρ * Real.cos (ψ + s) := rfl
  have hw1 : (ρ • edgeUnitDir (ψ + s)) 1 = ρ * Real.sin (ψ + s) := rfl
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, hv0, hv1, hw0, hw1,
    show θ - s = (ψ + θ) - (ψ + s) by ring, Real.sin_sub]
  ring

private lemma wedge_interior_not_mem_frontier {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {p₀ : E2} {θ ψ₀ R ρ s : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hs0 : 0 < s) (hsθ : s < θ)
    (hW : poly.hull ℝ ∩ Metric.closedBall p₀ R =
      {x ∈ Metric.closedBall p₀ R |
        x = p₀ ∨ ∃ (ρ' φ : ℝ), 0 < ρ' ∧ φ ∈ Set.Icc 0 θ ∧
          x = p₀ + ρ' • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]})
    (hpos_or : ∀ j : Fin m,
      0 < EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j) (p₀ - poly j) ∨
      0 < EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j)
        ((p₀ + ρ • edgeUnitDir (ψ₀ + s)) - poly j)) :
    p₀ + ρ • edgeUnitDir (ψ₀ + s) ∉ frontier (poly.hull ℝ) := by
  set z : E2 := p₀ + ρ • edgeUnitDir (ψ₀ + s)
  intro hz_fr
  have hz_hull : z ∈ poly.hull ℝ := by
    have hzW : z ∈ {x ∈ Metric.closedBall p₀ R |
        x = p₀ ∨ ∃ (ρ' φ : ℝ), 0 < ρ' ∧ φ ∈ Set.Icc 0 θ ∧
          x = p₀ + ρ' • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]} := by
      refine ⟨?_, Or.inr ⟨ρ, s, hρ, ⟨hs0.le, hsθ.le⟩, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm, show z - p₀ = ρ • edgeUnitDir (ψ₀ + s) by
        dsimp [z]; abel, norm_smul, Real.norm_of_nonneg hρ.le]
      have hnorm : ‖edgeUnitDir (ψ₀ + s)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [edgeUnitDir, Real.cos_sq_add_sin_sq]
      rw [hnorm, mul_one]; exact hρR.le
    rw [← hW] at hzW
    exact hzW.1
  have hz_not_int : z ∉ interior (poly.hull ℝ) := hz_fr.2
  rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter] at hz_not_int
  push Not at hz_not_int
  obtain ⟨j, hj_nmem⟩ := hz_not_int
  rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hj_nmem
  have hj_nonneg :
      0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j) (z - poly j) := by
    have hj_cl := (Set.mem_iInter.mp (hconv.hull_eq_iInter_closedEdgeHalfPlane ▸ hz_hull)) j
    rwa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hj_cl
  have hj_zero :
      EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j) (z - poly j) = 0 :=
    le_antisymm (not_lt.mp hj_nmem) hj_nonneg
  have hp₀_pos :
      0 < EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j) (p₀ - poly j) :=
    (hpos_or j).resolve_right (by rw [hj_zero]; exact lt_irrefl 0)
  set c : ℝ := (R + ρ) / (2 * ρ)
  have hc_gt : 1 < c := by dsimp [c]; rw [one_lt_div (by positivity)]; linarith
  have hcρ_le : c * ρ ≤ R := by dsimp [c]; field_simp [hρ.ne']; linarith
  have hcρ_pos : 0 < c * ρ := mul_pos (by linarith) hρ
  set z' : E2 := p₀ + (c * ρ) • edgeUnitDir (ψ₀ + s)
  have hz'_hull : z' ∈ poly.hull ℝ := by
    have hz'W : z' ∈ {x ∈ Metric.closedBall p₀ R |
        x = p₀ ∨ ∃ (ρ' φ : ℝ), 0 < ρ' ∧ φ ∈ Set.Icc 0 θ ∧
          x = p₀ + ρ' • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]} := by
      refine ⟨?_, Or.inr ⟨c * ρ, s, hcρ_pos, ⟨hs0.le, hsθ.le⟩, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm,
        show z' - p₀ = (c * ρ) • edgeUnitDir (ψ₀ + s) by dsimp [z']; abel,
        norm_smul, Real.norm_of_nonneg hcρ_pos.le]
      have hnorm : ‖edgeUnitDir (ψ₀ + s)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [edgeUnitDir, Real.cos_sq_add_sin_sq]
      rw [hnorm, mul_one]; exact hcρ_le
    rw [← hW] at hz'W
    exact hz'W.1
  have hz'_cl :
      0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j) (z' - poly j) := by
    have hcl := (Set.mem_iInter.mp (hconv.hull_eq_iInter_closedEdgeHalfPlane ▸ hz'_hull)) j
    rwa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hcl
  have hlin : z' - poly j = (1 - c) • (p₀ - poly j) + c • (z - poly j) := by
    dsimp [z, z']
    module
  rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hj_zero, mul_zero,
    add_zero] at hz'_cl
  nlinarith

private lemma mem_addCircle_eq_of_Ico {P : ℝ} (hP : 0 < P) {t a : ℝ}
    (ht0 : 0 ≤ t) (htP : t < P) (ha0 : 0 ≤ a) (haP : a < P) :
    (t : AddCircle P) = (a : AddCircle P) ↔ t = a := by
  constructor
  · intro heq
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp heq
    dsimp at hk
    rw [zsmul_eq_mul] at hk
    have hk0 : k = 0 := by
      have h1 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith)
      have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
      omega
    subst hk0
    simp at hk
    linarith
  · rintro rfl; rfl

private noncomputable def circleRepEdge {P : ℝ} [Fact (0 < P)] (u : AddCircle P) : ℝ :=
  (AddCircle.equivIco P 0 u).1

private lemma circleRepEdge_mem {P : ℝ} [Fact (0 < P)] (u : AddCircle P) :
    circleRepEdge u ∈ Set.Ico 0 P := by
  simpa [circleRepEdge, zero_add] using (AddCircle.equivIco P 0 u).2

private lemma coe_circleRepEdge {P : ℝ} [Fact (0 < P)] (u : AddCircle P) :
    ((circleRepEdge u : ℝ) : AddCircle P) = u :=
  (AddCircle.equivIco P 0).symm_apply_apply u

private lemma restrict_coneChart {X : Type*} [PseudoMetricSpace X] {θ : ℝ} {q : X}
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) (hr_le : r ≤ r₀)
    (φ₀ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₀ → X)
    (hφ₀_iso : Isometry φ₀)
    (hφ₀_vert : φ₀ ⟨.vertex, Metric.mem_closedBall_self hr₀.le⟩ = q)
    (hφ₀_rng : Set.range φ₀ = Metric.closedBall q r₀) :
    ∃ φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r → X,
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q ∧
      Set.range φ = Metric.closedBall q r ∧
      ∀ z : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r,
        φ z = φ₀ ⟨z.1, Metric.closedBall_subset_closedBall hr_le z.2⟩ := by
  let φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r → X :=
    fun z ↦ φ₀ ⟨z.1, Metric.closedBall_subset_closedBall hr_le z.2⟩
  refine ⟨φ, hφ₀_iso.comp isometry_subtype_coe, hφ₀_vert, ?_, fun _ ↦ rfl⟩
  ext y; constructor
  · rintro ⟨z, rfl⟩
    rw [Metric.mem_closedBall, ← hφ₀_vert]
    simpa [φ] using (hφ₀_iso.dist_eq ⟨z.1, Metric.closedBall_subset_closedBall hr_le z.2⟩
      ⟨.vertex, Metric.mem_closedBall_self hr₀.le⟩).trans_le (Metric.mem_closedBall.mp z.2)
  · intro hy
    have hy₀ : y ∈ Metric.closedBall q r₀ := Metric.closedBall_subset_closedBall hr_le hy
    rw [← hφ₀_rng] at hy₀
    rcases hy₀ with ⟨z₀, hz₀⟩
    have hz_mem : z₀.1 ∈ Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r := by
      rw [Metric.mem_closedBall, ← Subtype.dist_eq z₀ ⟨.vertex, Metric.mem_closedBall_self hr₀.le⟩,
        ← hφ₀_iso.dist_eq, hz₀, hφ₀_vert]
      exact Metric.mem_closedBall.mp hy
    exact ⟨⟨z₀.1, hz_mem⟩, hz₀⟩

private lemma exists_singleRayChart_of_angle_eq {X : Type*} [PseudoMetricSpace X]
    {θ₁ θ₂ : ℝ} [inst₁ : Fact (0 < θ₁)] [inst₂ : Fact (0 < θ₂)] (hθ : θ₁ = θ₂)
    {q : X} {S : Set X} {r : ℝ} (hr : 0 < r)
    (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₂)) r → X)
    (u₀ : ℝ) (hiso : Isometry φ)
    (hvert : φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q)
    (hrng : Set.range φ = Metric.closedBall q r)
    (hpre : φ ⁻¹' S =
      {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ), x.1 = .ray (u₀ : AddCircle θ₂) ρ hρ}) :
    ∃ (r' : ℝ) (hr' : 0 < r')
      (φ' : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₁)) r' → X) (u₀' : ℝ),
      Isometry φ' ∧
      φ' ⟨.vertex, Metric.mem_closedBall_self hr'.le⟩ = q ∧
      Set.range φ' = Metric.closedBall q r' ∧
      φ' ⁻¹' S =
        {x | x.1 = .vertex ∨
          ∃ (ρ : ℝ) (hρ : 0 < ρ), x.1 = .ray (u₀' : AddCircle θ₁) ρ hρ} := by
  cases inst₁
  cases inst₂
  subst hθ
  exact ⟨r, hr, φ, u₀, hiso, hvert, hrng, hpre⟩

private lemma exists_twoRayChart_of_angle_eq {X : Type*} [PseudoMetricSpace X]
    {θ₁ θ₂ : ℝ} [inst₁ : Fact (0 < θ₁)] [inst₂ : Fact (0 < θ₂)] (hθ : θ₁ = θ₂)
    {q : X} {S : Set X} {α β r : ℝ} (hα : 0 < α) (hαπ : α ≤ Real.pi)
    (hβ : 0 < β) (hβπ : β ≤ Real.pi) (hsum : α + β = θ₂) (hr : 0 < r)
    (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₂)) r → X)
    (u₀ : ℝ) (hiso : Isometry φ)
    (hvert : φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q)
    (hrng : Set.range φ = Metric.closedBall q r)
    (hpre : φ ⁻¹' S =
      {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
        x.1 = .ray (u₀ : AddCircle θ₂) ρ hρ ∨
        x.1 = .ray ((u₀ + α : ℝ) : AddCircle θ₂) ρ hρ}) :
    ∃ (α' β' : ℝ), 0 < α' ∧ α' ≤ Real.pi ∧ 0 < β' ∧ β' ≤ Real.pi ∧ α' + β' = θ₁ ∧
    ∃ (r' : ℝ) (hr' : 0 < r')
      (φ' : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₁)) r' → X) (u₀' : ℝ),
      Isometry φ' ∧
      φ' ⟨.vertex, Metric.mem_closedBall_self hr'.le⟩ = q ∧
      Set.range φ' = Metric.closedBall q r' ∧
      φ' ⁻¹' S =
        {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
          x.1 = .ray (u₀' : AddCircle θ₁) ρ hρ ∨
          x.1 = .ray ((u₀' + α' : ℝ) : AddCircle θ₁) ρ hρ} := by
  cases inst₁
  cases inst₂
  subst hθ
  exact ⟨α, β, hα, hαπ, hβ, hβπ, hsum, r, hr, φ, u₀, hiso, hvert, hrng, hpre⟩

private lemma finRotate_ne_symm_of_three_le {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finRotate m i ≠ (finRotate m).symm i := by
  have hi : i.1 < m := i.2
  have h1 := Fin.coe_finRotate_eq_ite i
  have h2 := Fin.coe_finRotate_eq_ite ((finRotate m).symm i)
  rw [Equiv.apply_symm_apply] at h2
  intro heq
  have hval : (finRotate m i).1 = ((finRotate m).symm i).1 := congrArg Fin.val heq
  split_ifs at h1 h2 with hc1 hc2 <;> omega

private lemma edge_seg_fwd {v₀ v₁ : E2} (hL_pos : 0 < ‖v₁ - v₀‖)
    {x₀ : E2} {a₀ : ℝ} (hx₀ : x₀ = (1 - a₀) • v₀ + a₀ • v₁) (ha0 : 0 ≤ a₀) (_ha1 : a₀ ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ (1 - a₀) * ‖v₁ - v₀‖) :
    x₀ + ρ • edgeUnitDir (EuclideanGeometry.planeToComplexL2 (v₁ - v₀)).arg ∈
      segment ℝ v₀ v₁ := by
  have hdir := eq_norm_smul_edgeUnitDir_arg (v₁ - v₀)
  have hstep : edgeUnitDir (EuclideanGeometry.planeToComplexL2 (v₁ - v₀)).arg =
      (‖v₁ - v₀‖⁻¹) • (v₁ - v₀) := by
    conv_rhs => arg 2; rw [hdir]
    rw [smul_smul, inv_mul_cancel₀ hL_pos.ne', one_smul]
  let t : ℝ := a₀ + ρ / ‖v₁ - v₀‖
  refine ⟨1 - t, t, sub_nonneg.mpr (by dsimp [t]; linarith [(div_le_iff₀ hL_pos).mpr hρ_le]),
    add_nonneg ha0 (div_nonneg hρ.le hL_pos.le), by ring, ?_⟩
  rw [hstep, smul_smul, hx₀]; dsimp [t]; module

private lemma edge_seg_bwd {v₀ v₁ : E2} (hL_pos : 0 < ‖v₁ - v₀‖)
    {x₀ : E2} {a₀ : ℝ} (hx₀ : x₀ = (1 - a₀) • v₀ + a₀ • v₁) (_ha0 : 0 ≤ a₀) (ha1 : a₀ ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ a₀ * ‖v₁ - v₀‖) :
    x₀ + ρ • edgeUnitDir ((EuclideanGeometry.planeToComplexL2 (v₁ - v₀)).arg + Real.pi) ∈
      segment ℝ v₀ v₁ := by
  have hdir := eq_norm_smul_edgeUnitDir_arg (v₁ - v₀)
  have hstep : edgeUnitDir ((EuclideanGeometry.planeToComplexL2 (v₁ - v₀)).arg + Real.pi) =
      -((‖v₁ - v₀‖⁻¹) • (v₁ - v₀)) := by
    rw [edgeUnitDir_add_pi]
    congr 1
    conv_rhs => arg 2; rw [hdir]
    rw [smul_smul, inv_mul_cancel₀ hL_pos.ne', one_smul]
  let t : ℝ := a₀ - ρ / ‖v₁ - v₀‖
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [(div_le_iff₀ hL_pos).mpr hρ_le]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [div_nonneg hρ.le hL_pos.le]
  refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, ?_⟩
  rw [hstep, smul_neg, smul_smul, hx₀]; dsimp [t]; module

private lemma edge_interior_twoRayChart
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    {m : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P) (i : Fin m) :
    let hi := isometry_frontierToBody K₂
    let v₀ : (K₂ : Set E2) := ⟨poly i, hhull ▸ Polygon.apply_mem_hull ℝ poly i⟩
    let v₁ : (K₂ : Set E2) := ⟨poly (finRotate m i),
      hhull ▸ Polygon.apply_mem_hull ℝ poly (finRotate m i)⟩
    let edgeTrace : Set P :=
      f '' PaperLib.Metric.MetricGlue.liftBodySetLeft hi (segment ℝ v₀.1 v₁.1)
    ∀ q ∈ edgeTrace \ {f (PaperLib.Metric.MetricGlue.inl hi hi v₀),
        f (PaperLib.Metric.MetricGlue.inl hi hi v₁)},
      have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
      ∃ (α β : ℝ), 0 < α ∧ α ≤ Real.pi ∧ 0 < β ∧ β ≤ Real.pi ∧ α + β = P.coneAngle q ∧
      ∃ (r : ℝ) (hr : 0 < r)
        (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r → P)
        (u₀ : ℝ),
        Isometry φ ∧
        φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q ∧
        Set.range φ = Metric.closedBall q r ∧
        φ ⁻¹' edgeTrace =
          {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
            x.1 = .ray (u₀ : AddCircle (P.coneAngle q)) ρ hρ ∨
            x.1 = .ray ((u₀ + α : ℝ) : AddCircle (P.coneAngle q)) ρ hρ} := by
  classical
  intro hi v₀ v₁ edgeTrace
  let i₁ : Fin m := finRotate m i
  have hm3 : 3 ≤ m := hconv.three_le
  have hv₀₁_val : v₀.1 ≠ v₁.1 := hconv.isWeaklyPosConvex.hasNondegenerateEdges i
  have hL_pos : 0 < ‖v₁.1 - v₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv₀₁_val.symm)
  let baseEdgeTrace : Set (PlanarBodyDouble K₂) :=
    PaperLib.Metric.MetricGlue.liftBodySetLeft hi (segment ℝ v₀.1 v₁.1)
  rintro q ⟨⟨w, hw, rfl⟩, hq_ne⟩
  obtain ⟨x, hx_seg, rfl⟩ := (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mp hw
  have hx_ne₀ : x.1 ≠ v₀.1 := fun h ↦
    hq_ne (Or.inl (congrArg (fun y ↦ f (PaperLib.Metric.MetricGlue.inl hi hi y)) (Subtype.ext h)))
  have hx_ne₁ : x.1 ≠ v₁.1 := fun h ↦
    hq_ne (Or.inr (congrArg (fun y ↦ f (PaperLib.Metric.MetricGlue.inl hi hi y)) (Subtype.ext h)))
  have ⟨a₀, b₀, ha₀, hb₀, hab₀, hx_comb⟩ :
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • v₀.1 + b • v₁.1 = x.1 := by
    rcases hx_seg with ⟨a, b, ha, hb, hab, hcomb⟩
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 ↦ hx_ne₁ (by
      have hb1 : b = 1 := by linarith
      rw [← hcomb, ← h0, hb1, zero_smul, one_smul, zero_add])
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 ↦ hx_ne₀ (by
      have ha1 : a = 1 := by linarith
      rw [← hcomb, ← h0, ha1, zero_smul, one_smul, add_zero])
    exact ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
  have hx_open : x.1 ∈ openSegment ℝ (poly i) (poly i₁) := ⟨a₀, b₀, ha₀, hb₀, hab₀, hx_comb⟩
  have hx_fr : x.1 ∈ frontier (K₂ : Set E2) :=
    Eq.mp (congrArg (fun S : Set E2 ↦ x.1 ∈ frontier S) hhull)
      (hconv.mem_frontier_hull_iff_vertex_or_openEdge.mpr (Or.inr ⟨i, hx_open⟩))
  have hx_not_vtx : ∀ j : Fin m,
      PaperLib.Metric.MetricGlue.inl hi hi x ≠
        PaperLib.Metric.MetricGlue.inl hi hi ⟨poly j, hhull ▸ Polygon.apply_mem_hull ℝ poly j⟩ := by
    intro j heq
    have hval : x.1 = poly j :=
      congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective heq)
    have hj_ext : poly j ∈ (K₂ : Set E2).extremePoints ℝ := by
      rw [← hhull, hconv.extremePoints_hull]; exact ⟨j, rfl⟩
    have hx_open_j : poly j ∈ openSegment ℝ v₀.1 v₁.1 := by
      simpa [v₀, v₁, i₁, hval] using hx_open
    have hj0 := (mem_extremePoints_iff_left.mp hj_ext).2 v₀.1 v₀.2 v₁.1 v₁.2 hx_open_j
    have hx_open_symm : poly j ∈ openSegment ℝ v₁.1 v₀.1 := by
      rwa [openSegment_symm]
    exact hv₀₁_val (hj0.trans ((mem_extremePoints_iff_left.mp hj_ext).2 v₁.1 v₁.2 v₀.1 v₀.2
      hx_open_symm).symm)
  have hcone_x : P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) = 2 * Real.pi :=
    PlanarBodyDouble.coneAngle_of_isometryEquiv_nonvertex K₂ hconv hhull f _ hx_not_vtx
  have : Fact (0 < P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x))) :=
    ⟨P.coneAngle_pos (f (PaperLib.Metric.MetricGlue.inl hi hi x))⟩
  obtain ⟨R, hR, hW⟩ := hconv.exists_openEdge_local_halfDisk i hx_open
  set ψ₀ := (EuclideanGeometry.planeToComplexL2 (v₁.1 - v₀.1)).arg
  have hW' : (K₂ : Set E2) ∩ Metric.closedBall x.1 R =
      {y ∈ Metric.closedBall x.1 R |
        y = x.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 Real.pi ∧
          y = x.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]} := by
    simpa [hhull, v₀, v₁, i₁, ψ₀] using hW
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨r₀, hr₀, φ₀, hr₀_le, hφ₀_iso, hφ₀_vert, hφ₀_rng, hφ₀_left, hφ₀_right⟩ :=
    PlanarBodyDouble.exists_boundary_wedge_coneChart K₂ x hx_fr Real.pi_pos le_rfl hR hW'
  set r : ℝ := min r₀ (min a₀ b₀ * ‖v₁.1 - v₀.1‖ / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_lt_R : r < R := by linarith [hr₀_le]
  have hr_le_a : r ≤ a₀ * ‖v₁.1 - v₀.1‖ :=
    (min_le_right _ _).trans (by nlinarith [min_le_left a₀ b₀, hL_pos])
  have hr_le_b : r ≤ b₀ * ‖v₁.1 - v₀.1‖ :=
    (min_le_right _ _).trans (by nlinarith [min_le_right a₀ b₀, hL_pos])
  obtain ⟨φ₁, hφ₁_iso, hφ₁_vert, hφ₁_rng, hφ₁_eq⟩ :=
    restrict_coneChart hr₀ hr hr_le_r₀ φ₀ hφ₀_iso hφ₀_vert hφ₀_rng
  have hφ₁_pre : φ₁ ⁻¹' baseEdgeTrace =
      {z | z.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
        z.1 = .ray (0 : AddCircle (2 * Real.pi)) ρ hρ ∨
        z.1 = .ray ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) ρ hρ} := by
    ext ⟨z, hz⟩; cases z with
    | vertex =>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, true_or, iff_true]
      rw [hφ₁_vert]
      exact (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mpr ⟨x, hx_seg, rfl⟩
    | ray u ρ hρ =>
      have hρr : ρ ≤ r := by
        simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hz
      set t := circleRepEdge u
      have ht := circleRepEdge_mem u
      rw [← coe_circleRepEdge u]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.MetricCone.ray_ne_vertex, false_or]
      rw [hφ₁_eq]
      by_cases htπ : t ≤ Real.pi
      · obtain ⟨_, hφ_eq⟩ := hφ₀_left t ρ hρ (hρr.trans hr_le_r₀) ht.1 htπ
        change φ₀ ⟨.ray (t : AddCircle (2 * Real.pi)) ρ hρ, _⟩ ∈ baseEdgeTrace ↔ _
        rw [hφ_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi]
        constructor
        · rintro ⟨w, hw_seg, heq⟩
          have hval : w.1 = x.1 + ρ • edgeUnitDir (ψ₀ + t) :=
            congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective heq)
          have hperp_x : EuclideanGeometry.stdPlaneOrientation.areaForm (v₁.1 - v₀.1)
              (x.1 - v₀.1) = 0 := by
            rw [← hx_comb, show a₀ • v₀.1 + b₀ • v₁.1 - v₀.1 = b₀ • (v₁.1 - v₀.1) by
              have ha : a₀ = 1 - b₀ := by linarith
              rw [ha, sub_smul, one_smul, smul_sub]; abel,
              map_smul, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, smul_zero]
          have hperp_w : EuclideanGeometry.stdPlaneOrientation.areaForm (v₁.1 - v₀.1)
              (w.1 - v₀.1) = 0 := by
            rcases hw_seg with ⟨a, b, _, _, hab, hw_comb⟩
            rw [← hw_comb, show a • v₀.1 + b • v₁.1 - v₀.1 = b • (v₁.1 - v₀.1) by
              have ha : a = 1 - b := by linarith
              rw [ha, sub_smul, one_smul, smul_sub]; abel,
              map_smul, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, smul_zero]
          have hperp0 : EuclideanGeometry.stdPlaneOrientation.areaForm (v₁.1 - v₀.1)
              (ρ • edgeUnitDir (ψ₀ + t)) = 0 := by
            rw [show ρ • edgeUnitDir (ψ₀ + t) = (w.1 - v₀.1) - (x.1 - v₀.1) by
              rw [hval]; abel, map_sub, hperp_w, hperp_x, sub_zero]
          rw [areaForm_edgeUnitDir_shift] at hperp0
          have hsin0 : Real.sin t = 0 :=
            (mul_eq_zero.mp hperp0).resolve_left (mul_pos hL_pos hρ).ne'
          rcases eq_or_lt_of_le ht.1 with h0 | ht_pos
          · rw [show (circleRepEdge u : ℝ) = 0 from h0.symm]
            exact ⟨ρ, hρ, Or.inl rfl⟩
          · rcases eq_or_lt_of_le htπ with hπ | ht_lt
            · rw [show (circleRepEdge u : ℝ) = Real.pi from hπ]
              exact ⟨ρ, hρ, Or.inr rfl⟩
            · exact absurd hsin0 (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne'
        · rintro ⟨ρ', hρ', hray | hray⟩
          · obtain ⟨hu_eq, rfl, _⟩ := Metric.MetricCone.ray_inj.mp hray
            have ht0 : t = 0 :=
              (mem_addCircle_eq_of_Ico (by positivity) ht.1 ht.2 le_rfl (by positivity)).mp hu_eq
            refine ⟨_, ?_, rfl⟩
            have hmem := edge_seg_fwd hL_pos (x₀ := x.1) (a₀ := b₀)
              (by rw [← hx_comb, show a₀ = 1 - b₀ by linarith]) hb₀.le (by linarith) hρ
              (by rw [show 1 - b₀ = a₀ by linarith]; exact hρr.trans hr_le_a)
            dsimp only [edgeUnitDir] at hmem
            dsimp only
            rw [ht0, add_zero]
            exact hmem
          · obtain ⟨hu_eq, rfl, _⟩ := Metric.MetricCone.ray_inj.mp hray
            have htπ' : t = Real.pi :=
              (mem_addCircle_eq_of_Ico (by positivity) ht.1 ht.2 Real.pi_pos.le
                (by linarith [Real.pi_pos])).mp hu_eq
            refine ⟨_, ?_, rfl⟩
            have hmem := edge_seg_bwd hL_pos (x₀ := x.1) (a₀ := b₀)
              (by rw [← hx_comb, show a₀ = 1 - b₀ by linarith]) hb₀.le (by linarith) hρ
              (hρr.trans hr_le_b)
            dsimp only [edgeUnitDir] at hmem
            dsimp only
            rw [htπ']
            exact hmem
      · obtain ⟨hxK, hφ_eq⟩ :=
          hφ₀_right t ρ hρ (hρr.trans hr_le_r₀) (not_le.mp htπ) ht.2
        change φ₀ ⟨.ray (t : AddCircle (2 * Real.pi)) ρ hρ, _⟩ ∈ baseEdgeTrace ↔ _
        rw [hφ_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi]
        constructor
        · rintro ⟨w, _, heq⟩
          let y : (K₂ : Set E2) :=
            ⟨x.1 + ρ • edgeUnitDir (ψ₀ + (2 * Real.pi - t)), hxK⟩
          have : CompleteSpace (frontier (K₂ : Set E2)) := isClosed_frontier.completeSpace_coe
          obtain ⟨a_fr, _, ha2⟩ := (PaperLib.Metric.MetricGlue.inl_eq_inr_iff hi hi w y).mp heq
          have hfr : y.1 ∈ frontier (poly.hull ℝ) := by
            have hv : y.1 = a_fr.1 := by
              simpa [coe_frontierToBody] using (congrArg Subtype.val ha2).symm
            rw [hhull, hv]; exact a_fr.2
          have hs0 : 0 < 2 * Real.pi - t := by linarith [ht.2]
          have hsπ : 2 * Real.pi - t < Real.pi := by linarith [not_le.mp htπ]
          have hW_poly : poly.hull ℝ ∩ Metric.closedBall x.1 R =
              {y ∈ Metric.closedBall x.1 R |
                y = x.1 ∨ ∃ (ρ' φ : ℝ), 0 < ρ' ∧ φ ∈ Set.Icc 0 Real.pi ∧
                  y = x.1 + ρ' • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]} := by
            rw [hhull]; exact hW'
          have hnot := wedge_interior_not_mem_frontier hconv hρ (hρr.trans_lt hr_lt_R) hs0 hsπ
            hW_poly fun j ↦ by
            by_cases hji : j = i
            · subst hji; right
              have hperp_x : EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j)
                  (x.1 - poly j) = 0 := by
                rw [Polygon.edgeVec_def, vsub_eq_sub, ← hx_comb,
                  show a₀ • v₀.1 + b₀ • v₁.1 - poly j = b₀ • (poly i₁ - poly j) by
                    have ha : a₀ = 1 - b₀ := by linarith
                    rw [ha, sub_smul, one_smul, smul_sub]; dsimp [v₀, v₁, i₁]; abel,
                  map_smul, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, smul_zero]
              have hdiff : x.1 + ρ • edgeUnitDir (ψ₀ + (2 * Real.pi - t)) - poly j =
                  (x.1 - poly j) + ρ • edgeUnitDir (ψ₀ + (2 * Real.pi - t)) := by abel
              rw [hdiff, map_add, hperp_x, zero_add, Polygon.edgeVec_def, vsub_eq_sub]
              change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (v₁.1 - v₀.1)
                (ρ • edgeUnitDir (ψ₀ + (2 * Real.pi - t)))
              rw [areaForm_edgeUnitDir_shift]
              exact mul_pos (mul_pos hL_pos hρ) (Real.sin_pos_of_pos_of_lt_pi hs0 hsπ)
            · left
              have hweak := hconv.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane
              have h1_nn : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
                  (poly.edgeVec j) (poly i - poly j) := by
                simpa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] using hweak j i
              have h2_nn : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
                  (poly.edgeVec j) (poly i₁ - poly j) := by
                simpa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] using hweak j i₁
              have hlin : x.1 - poly j =
                  a₀ • (poly i - poly j) + b₀ • (poly i₁ - poly j) := by
                rw [← hx_comb]
                calc a₀ • v₀.1 + b₀ • v₁.1 - poly j
                  _ = a₀ • v₀.1 + b₀ • v₁.1 - (a₀ + b₀) • poly j := by rw [hab₀, one_smul]
                  _ = _ := by dsimp [v₀, v₁]; module
              rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
              by_cases hj_rot : i = finRotate m j
              · have hj_eq : j = (finRotate m).symm i :=
                  (Equiv.eq_symm_apply (finRotate m)).mpr hj_rot.symm
                have hi1_ne_j : i₁ ≠ j := by
                  rw [hj_eq]
                  exact finRotate_ne_symm_of_three_le hm3 i
                have hi1_ne_rot : i₁ ≠ finRotate m j := by
                  rw [← hj_rot]
                  intro heq
                  have hval := congrArg Fin.val heq
                  have h1 := Fin.coe_finRotate_eq_ite i
                  have hi_lt : i.1 < m := i.2
                  split_ifs at h1 <;> omega
                have h2_pos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
                    (poly.edgeVec j) (poly i₁ - poly j) := by
                  have h := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 j i₁ hi1_ne_j
                    hi1_ne_rot
                  simpa [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] using h
                linarith [mul_nonneg ha₀.le h1_nn, mul_pos hb₀ h2_pos]
              · have h1_pos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
                    (poly.edgeVec j) (poly i - poly j) := by
                  have h := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 j i (Ne.symm hji)
                    hj_rot
                  simpa [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] using h
                linarith [mul_pos ha₀ h1_pos, mul_nonneg hb₀.le h2_nn]
          exact absurd hfr hnot
        · rintro ⟨ρ', hρ', hray | hray⟩
          · obtain ⟨hu_eq, rfl, _⟩ := Metric.MetricCone.ray_inj.mp hray
            have ht0 : t = 0 :=
              (mem_addCircle_eq_of_Ico (by positivity) ht.1 ht.2 le_rfl (by positivity)).mp hu_eq
            linarith [not_le.mp htπ, Real.pi_pos]
          · obtain ⟨hu_eq, rfl, _⟩ := Metric.MetricCone.ray_inj.mp hray
            have htπ' : t = Real.pi :=
              (mem_addCircle_eq_of_Ico (by positivity) ht.1 ht.2 Real.pi_pos.le
                (by linarith [Real.pi_pos])).mp hu_eq
            linarith [not_le.mp htπ]
  refine exists_twoRayChart_of_angle_eq hcone_x Real.pi_pos le_rfl Real.pi_pos le_rfl
    (by ring) hr (f ∘ φ₁) 0 (f.isometry.comp hφ₁_iso) (by simp [hφ₁_vert]) ?_ ?_
  · rw [Set.range_comp, hφ₁_rng]
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall] at hw ⊢; rwa [f.isometry.dist_eq]
    · intro hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      rw [Metric.mem_closedBall] at hy ⊢
      have h1 : dist (f (f.symm y)) (f (PaperLib.Metric.MetricGlue.inl hi hi x)) ≤ r := by
        rwa [f.apply_symm_apply]
      rwa [f.isometry.dist_eq] at h1
  · rw [Set.preimage_comp, Set.preimage_image_eq _ f.injective]
    simpa using hφ₁_pre

/-- **Constructive doubly-covered edge quasigeodesic**: on any intrinsic convex polyhedral sphere
`P` isometric to the metric double `PlanarBodyDouble K₂` of a strictly positively convex planar
polygon `poly` (`poly.hull ℝ = K₂`), every polygon edge `[poly i, poly (finRotate m i)]` whose two
endpoints have interior angles at most $\pi / 2$ (double cone angle at most $\pi$) yields a $1$-edge
`DoublyCoveredQuasigeodesic P` tracing out `f '' liftBodySetLeft hi (segment ℝ (poly i) _)`. -/
theorem exists_edge_doublyCoveredQuasigeodesic
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    {m : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P) (i : Fin m)
    (hθ₀ : (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i ≤ Real.pi / 2)
    (hθ₁ : (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle (finRotate m i) ≤
      Real.pi / 2) :
    ∃ Q : DoublyCoveredQuasigeodesic P,
      Q.numSides = 1 ∧
      Q.trace = f '' PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂)
        (segment ℝ (poly i) (poly (finRotate m i))) := by
  classical
  let hi := isometry_frontierToBody K₂
  let i₁ : Fin m := finRotate m i
  let v₀ : (K₂ : Set E2) := ⟨poly i, hhull ▸ Polygon.apply_mem_hull ℝ poly i⟩
  let v₁ : (K₂ : Set E2) := ⟨poly i₁, hhull ▸ Polygon.apply_mem_hull ℝ poly i₁⟩
  have hm3 : 3 ≤ m := hconv.three_le
  have hv₀₁_val : v₀.1 ≠ v₁.1 := hconv.isWeaklyPosConvex.hasNondegenerateEdges i
  have hv₀_ne_v₁ : v₀ ≠ v₁ := fun h ↦ hv₀₁_val (congrArg Subtype.val h)
  have hv₀_fr : v₀.1 ∈ frontier (K₂ : Set E2) := by
    change poly i ∈ frontier (K₂ : Set E2)
    rw [← hhull]
    exact hconv.mem_frontier_hull_iff_vertex_or_openEdge.mpr (Or.inl ⟨i, rfl⟩)
  have hv₁_fr : v₁.1 ∈ frontier (K₂ : Set E2) := by
    change poly i₁ ∈ frontier (K₂ : Set E2)
    rw [← hhull]
    exact hconv.mem_frontier_hull_iff_vertex_or_openEdge.mpr (Or.inl ⟨i₁, rfl⟩)
  set θ₀ : ℝ := (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i
  set θ₁ : ℝ := (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i₁
  have hθ₀_Ioo : 0 < θ₀ ∧ θ₀ < Real.pi := hconv.interiorAngle_mem_Ioo_pi i
  have hθ₁_Ioo : 0 < θ₁ ∧ θ₁ < Real.pi := hconv.interiorAngle_mem_Ioo_pi i₁
  have hL_pos : 0 < ‖v₁.1 - v₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv₀₁_val.symm)
  let baseEdgeTrace : Set (PlanarBodyDouble K₂) :=
    PaperLib.Metric.MetricGlue.liftBodySetLeft hi (segment ℝ v₀.1 v₁.1)
  let edgeTrace : Set P := f '' baseEdgeTrace
  let arcFn : ℝ → P := fun t ↦ f (PaperLib.Metric.MetricGlue.bodyChordArcLeft hi v₀ v₁ t)
  have htrace_eq_edge : (⋃ _j : Fin 1, arcFn '' Set.Icc 0 1) = edgeTrace := by
    rw [Set.iUnion_const]
    change (f ∘ PaperLib.Metric.MetricGlue.bodyChordArcLeft hi v₀ v₁) '' Set.Icc 0 1 = edgeTrace
    rw [Set.image_comp, PaperLib.Metric.MetricGlue.image_bodyChordArcLeft_Icc]
  have hcone_v₀ : P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₀)) = 2 * θ₀ :=
    PlanarBodyDouble.coneAngle_of_isometryEquiv_vertex K₂ hconv hhull f i
  have hcone_v₁ : P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₁)) = 2 * θ₁ :=
    PlanarBodyDouble.coneAngle_of_isometryEquiv_vertex K₂ hconv hhull f i₁
  have hvertex_not_fr : ∀ (k : Fin m) {R ρ s ψ : ℝ},
      ψ = (EuclideanGeometry.planeToComplexL2 (poly (finRotate m k) - poly k)).arg →
      0 < ρ → ρ < R → 0 < s →
      s < (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle k →
      (K₂ : Set E2) ∩ Metric.closedBall (poly k) R =
        {x ∈ Metric.closedBall (poly k) R |
          x = poly k ∨ ∃ (ρ' φ : ℝ), 0 < ρ' ∧
            φ ∈ Set.Icc 0 ((poly.map EuclideanGeometry.planeToComplexL2).interiorAngle k) ∧
            x = poly k + ρ' • WithLp.toLp 2 ![Real.cos (ψ + φ), Real.sin (ψ + φ)]} →
      poly k + ρ • edgeUnitDir (ψ + s) ∉ frontier (K₂ : Set E2) := by
    intro k R ρ s ψ hψ hρ hρR hs0 hsθ hW
    rw [← hhull]
    have hW_poly : poly.hull ℝ ∩ Metric.closedBall (poly k) R =
        {x ∈ Metric.closedBall (poly k) R |
          x = poly k ∨ ∃ (ρ' φ : ℝ), 0 < ρ' ∧
            φ ∈ Set.Icc 0 ((poly.map EuclideanGeometry.planeToComplexL2).interiorAngle k) ∧
            x = poly k + ρ' • WithLp.toLp 2 ![Real.cos (ψ + φ), Real.sin (ψ + φ)]} := by
      rw [hhull]; exact hW
    refine wedge_interior_not_mem_frontier hconv hρ hρR hs0 hsθ hW_poly fun j ↦ ?_
    let u := poly (finRotate m k) - poly k
    let v := poly ((finRotate m).symm k) - poly k
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges k).symm
    have hv_ne : v ≠ 0 := by
      have hnd := hconv.isWeaklyPosConvex.hasNondegenerateEdges ((finRotate m).symm k)
      rw [Equiv.apply_symm_apply] at hnd
      exact sub_ne_zero.mpr hnd
    have hk_lt_pi : (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle k < Real.pi :=
      (hconv.interiorAngle_mem_Ioo_pi k).2
    have hθ_int : Polygon.ccwAngle (EuclideanGeometry.planeToComplexL2 u)
        (EuclideanGeometry.planeToComplexL2 v) =
        (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle k := by
      have hout : (poly.map EuclideanGeometry.planeToComplexL2).outVec k =
          EuclideanGeometry.planeToComplexL2 u := by
        rw [Polygon.outVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub]
      have hin : (poly.map EuclideanGeometry.planeToComplexL2).inVec k =
          EuclideanGeometry.planeToComplexL2 v := by
        rw [Polygon.inVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub]
      rw [← hout, ← hin, ← Polygon.interiorAngle_def]
    by_cases hjk : j = k
    · subst hjk; right
      change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm u
        (poly j + ρ • edgeUnitDir (ψ + s) - poly j)
      rw [add_sub_cancel_left, hψ, areaForm_edgeUnitDir_shift]
      exact mul_pos (mul_pos (norm_pos_iff.mpr hu_ne) hρ)
        (Real.sin_pos_of_pos_of_lt_pi hs0 (hsθ.trans hk_lt_pi))
    · by_cases hj_prev : j = (finRotate m).symm k
      · subst hj_prev; right
        have hedge_prev : poly.edgeVec ((finRotate m).symm k) = -v := by
          rw [Polygon.edgeVec_def, Equiv.apply_symm_apply, vsub_eq_sub]; dsimp [v]; abel
        have hsub_prev : (poly k + ρ • edgeUnitDir (ψ + s)) -
            poly ((finRotate m).symm k) = ρ • edgeUnitDir (ψ + s) - v := by
          dsimp [v]; abel
        rw [hedge_prev, hsub_prev, map_sub,
          show EuclideanGeometry.stdPlaneOrientation.areaForm (-v) v = 0 by
            rw [map_neg, LinearMap.neg_apply,
              EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, neg_zero],
          sub_zero, hψ, areaForm_neg_inVec_edge hu_ne ρ s, hθ_int]
        exact mul_pos (mul_pos (norm_pos_iff.mpr hv_ne) hρ)
          (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hsθ)
            (by linarith [hk_lt_pi]))
      · left
        have hj_rot : k ≠ finRotate m j := fun h ↦
          hj_prev ((Equiv.symm_apply_eq (finRotate m)).mpr h).symm
        have h := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 j k (Ne.symm hjk) hj_rot
        rwa [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at h
  -- Start ray chart at `f (inl v₀)` (`u₀ = 0`).
  have hstart_chart :
      have : Fact (0 < P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₀))) :=
        ⟨P.coneAngle_pos (f (PaperLib.Metric.MetricGlue.inl hi hi v₀))⟩
      ∃ (r : ℝ) (hr : 0 < r)
        (φ : Metric.closedBall (.vertex : Metric.MetricCone
          (AddCircle (P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₀))))) r → P) (u₀ : ℝ),
        Isometry φ ∧
        φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ =
          f (PaperLib.Metric.MetricGlue.inl hi hi v₀) ∧
        Set.range φ = Metric.closedBall (f (PaperLib.Metric.MetricGlue.inl hi hi v₀)) r ∧
        φ ⁻¹' (⋃ _j : Fin 1, arcFn '' Set.Icc 0 1) =
          {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ), x.1 = .ray
            (u₀ : AddCircle (P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₀)))) ρ hρ} := by
    have : Fact (0 < P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₀))) :=
      ⟨P.coneAngle_pos (f (PaperLib.Metric.MetricGlue.inl hi hi v₀))⟩
    obtain ⟨R, hR, hW⟩ := hconv.exists_vertex_local_wedge i
    set ψ₀ := (EuclideanGeometry.planeToComplexL2 (v₁.1 - v₀.1)).arg
    have hW' : (K₂ : Set E2) ∩ Metric.closedBall v₀.1 R =
        {x ∈ Metric.closedBall v₀.1 R |
          x = v₀.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ₀ ∧
            x = v₀.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]} := by
      simpa [hhull, v₀, v₁, i₁, ψ₀, θ₀] using hW
    have : Fact (0 < 2 * θ₀) := ⟨by linarith [hθ₀_Ioo.1]⟩
    obtain ⟨r₀, hr₀, φ₀, hr₀_le, hφ₀_iso, hφ₀_vert, hφ₀_rng, hφ₀_left, hφ₀_right⟩ :=
      PlanarBodyDouble.exists_boundary_wedge_coneChart K₂ v₀ hv₀_fr hθ₀_Ioo.1 hθ₀_Ioo.2.le hR hW'
    set r : ℝ := min r₀ (‖v₁.1 - v₀.1‖ / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hL_pos)
    have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
    have hr_lt_R : r < R := by linarith [hr₀_le]
    have hr_le_L : r ≤ ‖v₁.1 - v₀.1‖ := (min_le_right _ _).trans (by linarith)
    obtain ⟨φ₁, hφ₁_iso, hφ₁_vert, hφ₁_rng, hφ₁_eq⟩ :=
      restrict_coneChart hr₀ hr hr_le_r₀ φ₀ hφ₀_iso hφ₀_vert hφ₀_rng
    have hφ₁_pre : φ₁ ⁻¹' baseEdgeTrace =
        {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
          x.1 = .ray (0 : AddCircle (2 * θ₀)) ρ hρ} := by
      ext ⟨z, hz⟩; cases z with
      | vertex =>
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, true_or, iff_true]
        rw [hφ₁_vert]
        exact (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mpr
          ⟨v₀, left_mem_segment ℝ v₀.1 v₁.1, rfl⟩
      | ray u ρ hρ =>
        have hρr : ρ ≤ r := by
          simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hz
        set t := circleRepEdge u
        have ht := circleRepEdge_mem u
        rw [← coe_circleRepEdge u]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.MetricCone.ray_ne_vertex, false_or]
        rw [hφ₁_eq]
        by_cases htθ : t ≤ θ₀
        · obtain ⟨_, hφ_eq⟩ := hφ₀_left t ρ hρ (hρr.trans hr_le_r₀) ht.1 htθ
          change φ₀ ⟨.ray (t : AddCircle (2 * θ₀)) ρ hρ, _⟩ ∈ baseEdgeTrace ↔ _
          rw [hφ_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi]
          constructor
          · rintro ⟨x, hx_seg, heq⟩
            have hval : x.1 = v₀.1 + ρ • edgeUnitDir (ψ₀ + t) :=
              congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective heq)
            have hperp0 : EuclideanGeometry.stdPlaneOrientation.areaForm (v₁.1 - v₀.1)
                (ρ • edgeUnitDir (ψ₀ + t)) = 0 := by
              rw [← add_sub_cancel_left v₀.1 (ρ • edgeUnitDir (ψ₀ + t)), ← hval]
              rcases hx_seg with ⟨a, b, _, _, hab, hx_comb⟩
              have hdiff : (a • v₀.1 + b • v₁.1) - v₀.1 = b • (v₁.1 - v₀.1) := by
                have ha : a = 1 - b := by linarith
                rw [ha, sub_smul, one_smul, smul_sub]; abel
              rw [← hx_comb, hdiff, map_smul,
                EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, smul_zero]
            rw [areaForm_edgeUnitDir_shift] at hperp0
            have hsin0 : Real.sin t = 0 :=
              (mul_eq_zero.mp hperp0).resolve_left (mul_pos hL_pos hρ).ne'
            have ht0 : t = 0 := by
              by_contra hne
              have hpos := Real.sin_pos_of_pos_of_lt_pi
                (lt_of_le_of_ne ht.1 (Ne.symm hne)) (lt_of_le_of_lt htθ hθ₀_Ioo.2)
              exact hpos.ne' hsin0
            rw [show (circleRepEdge u : ℝ) = 0 from ht0]
            exact ⟨ρ, hρ, rfl⟩
          · rintro ⟨ρ', hρ', hray⟩
            obtain ⟨hu_eq, rfl, _⟩ := Metric.MetricCone.ray_inj.mp hray
            have ht0 : t = 0 :=
              (mem_addCircle_eq_of_Ico (by linarith [hθ₀_Ioo.1]) ht.1 ht.2 le_rfl
                (by linarith [hθ₀_Ioo.1])).mp hu_eq
            refine ⟨_, ?_, rfl⟩
            have hmem := edge_seg_fwd hL_pos (a₀ := 0) (by module) le_rfl zero_le_one hρ
              (by linarith [hρr.trans hr_le_L])
            dsimp only [edgeUnitDir] at hmem
            dsimp only
            rw [ht0, add_zero]
            exact hmem
        · obtain ⟨hxK, hφ_eq⟩ :=
            hφ₀_right t ρ hρ (hρr.trans hr_le_r₀) (not_le.mp htθ) ht.2
          change φ₀ ⟨.ray (t : AddCircle (2 * θ₀)) ρ hρ, _⟩ ∈ baseEdgeTrace ↔ _
          rw [hφ_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi]
          constructor
          · rintro ⟨x, _, heq⟩
            let y : (K₂ : Set E2) :=
              ⟨v₀.1 + ρ • edgeUnitDir (ψ₀ + (2 * θ₀ - t)), hxK⟩
            have : CompleteSpace (frontier (K₂ : Set E2)) := isClosed_frontier.completeSpace_coe
            obtain ⟨a_fr, _, ha2⟩ := (PaperLib.Metric.MetricGlue.inl_eq_inr_iff hi hi x y).mp heq
            have hfr : y.1 ∈ frontier (K₂ : Set E2) := by
              have hv : y.1 = a_fr.1 := by
                simpa [coe_frontierToBody] using (congrArg Subtype.val ha2).symm
              rw [hv]; exact a_fr.2
            exact absurd hfr (hvertex_not_fr i rfl hρ (hρr.trans_lt hr_lt_R)
              (by linarith [ht.2]) (by linarith [not_le.mp htθ]) hW')
          · rintro ⟨ρ', hρ', hray⟩
            obtain ⟨hu_eq, rfl, _⟩ := Metric.MetricCone.ray_inj.mp hray
            have ht0 : t = 0 :=
              (mem_addCircle_eq_of_Ico (by linarith [hθ₀_Ioo.1]) ht.1 ht.2 le_rfl
                (by linarith [hθ₀_Ioo.1])).mp hu_eq
            linarith [not_le.mp htθ, hθ₀_Ioo.1]
    refine exists_singleRayChart_of_angle_eq hcone_v₀ hr (f ∘ φ₁) 0
      (f.isometry.comp hφ₁_iso) (by simp [hφ₁_vert]) ?_ ?_
    · rw [Set.range_comp, hφ₁_rng]
      ext q; constructor
      · rintro ⟨y, hy, rfl⟩
        rw [Metric.mem_closedBall] at hy ⊢
        rwa [f.isometry.dist_eq]
      · intro hq
        refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
        rw [Metric.mem_closedBall] at hq ⊢
        have h1 : dist (f (f.symm q)) (f (PaperLib.Metric.MetricGlue.inl hi hi v₀)) ≤ r := by
          rwa [f.apply_symm_apply]
        rwa [f.isometry.dist_eq] at h1
    · rw [htrace_eq_edge, Set.preimage_comp, Set.preimage_image_eq _ f.injective]
      exact hφ₁_pre
  -- End ray chart at `f (inl v₁)` (`u₀ = θ₁`).
  have hend_chart :
      have : Fact (0 < P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₁))) :=
        ⟨P.coneAngle_pos (f (PaperLib.Metric.MetricGlue.inl hi hi v₁))⟩
      ∃ (r : ℝ) (hr : 0 < r)
        (φ : Metric.closedBall (.vertex : Metric.MetricCone
          (AddCircle (P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₁))))) r → P) (u₀ : ℝ),
        Isometry φ ∧
        φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ =
          f (PaperLib.Metric.MetricGlue.inl hi hi v₁) ∧
        Set.range φ = Metric.closedBall (f (PaperLib.Metric.MetricGlue.inl hi hi v₁)) r ∧
        φ ⁻¹' (⋃ _j : Fin 1, arcFn '' Set.Icc 0 1) =
          {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ), x.1 = .ray
            (u₀ : AddCircle (P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₁)))) ρ hρ} := by
    have : Fact (0 < P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₁))) :=
      ⟨P.coneAngle_pos (f (PaperLib.Metric.MetricGlue.inl hi hi v₁))⟩
    obtain ⟨R, hR, hW⟩ := hconv.exists_vertex_local_wedge i₁
    let i₂ : Fin m := finRotate m i₁
    set ψ₁ := (EuclideanGeometry.planeToComplexL2 (poly i₂ - poly i₁)).arg
    have hW' : (K₂ : Set E2) ∩ Metric.closedBall v₁.1 R =
        {x ∈ Metric.closedBall v₁.1 R |
          x = v₁.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ₁ ∧
            x = v₁.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₁ + φ), Real.sin (ψ₁ + φ)]} := by
      simpa [hhull, v₁, i₁, i₂, ψ₁, θ₁] using hW
    have : Fact (0 < 2 * θ₁) := ⟨by linarith [hθ₁_Ioo.1]⟩
    obtain ⟨r₀, hr₀, φ₀, hr₀_le, hφ₀_iso, hφ₀_vert, hφ₀_rng, hφ₀_left, hφ₀_right⟩ :=
      PlanarBodyDouble.exists_boundary_wedge_coneChart K₂ v₁ hv₁_fr hθ₁_Ioo.1 hθ₁_Ioo.2.le hR hW'
    set r : ℝ := min r₀ (‖v₁.1 - v₀.1‖ / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hL_pos)
    have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
    have hr_lt_R : r < R := by linarith [hr₀_le]
    have hr_le_L : r ≤ ‖v₁.1 - v₀.1‖ := (min_le_right _ _).trans (by linarith)
    obtain ⟨φ₁, hφ₁_iso, hφ₁_vert, hφ₁_rng, hφ₁_eq⟩ :=
      restrict_coneChart hr₀ hr hr_le_r₀ φ₀ hφ₀_iso hφ₀_vert hφ₀_rng
    have hu_edge_ne : poly i₂ - poly i₁ ≠ 0 :=
      sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i₁).symm
    have hsym_i₁ : (finRotate m).symm i₁ = i := Equiv.symm_apply_apply (finRotate m) i
    have hccw1 : Polygon.ccwAngle (EuclideanGeometry.planeToComplexL2 (poly i₂ - poly i₁))
        (EuclideanGeometry.planeToComplexL2 (v₀.1 - v₁.1)) = θ₁ := by
      have hout : (poly.map EuclideanGeometry.planeToComplexL2).outVec i₁ =
          EuclideanGeometry.planeToComplexL2 (poly i₂ - poly i₁) := by
        rw [Polygon.outVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub]
      have hin : (poly.map EuclideanGeometry.planeToComplexL2).inVec i₁ =
          EuclideanGeometry.planeToComplexL2 (v₀.1 - v₁.1) := by
        rw [Polygon.inVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub, hsym_i₁]
      rw [← hout, ← hin, ← Polygon.interiorAngle_def]
    have hφ₁_pre : φ₁ ⁻¹' baseEdgeTrace =
        {x | x.1 = .vertex ∨ ∃ (ρ : ℝ) (hρ : 0 < ρ),
          x.1 = .ray ((θ₁ : ℝ) : AddCircle (2 * θ₁)) ρ hρ} := by
      ext ⟨z, hz⟩; cases z with
      | vertex =>
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, true_or, iff_true]
        rw [hφ₁_vert]
        exact (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mpr
          ⟨v₁, right_mem_segment ℝ v₀.1 v₁.1, rfl⟩
      | ray u ρ hρ =>
        have hρr : ρ ≤ r := by
          simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hz
        set t := circleRepEdge u
        have ht := circleRepEdge_mem u
        rw [← coe_circleRepEdge u]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.MetricCone.ray_ne_vertex, false_or]
        rw [hφ₁_eq]
        by_cases htθ : t ≤ θ₁
        · obtain ⟨_, hφ_eq⟩ := hφ₀_left t ρ hρ (hρr.trans hr_le_r₀) ht.1 htθ
          change φ₀ ⟨.ray (t : AddCircle (2 * θ₁)) ρ hρ, _⟩ ∈ baseEdgeTrace ↔ _
          rw [hφ_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi]
          constructor
          · rintro ⟨x, hx_seg, heq⟩
            have hval : x.1 = v₁.1 + ρ • edgeUnitDir (ψ₁ + t) :=
              congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective heq)
            have hperp0 : EuclideanGeometry.stdPlaneOrientation.areaForm (-(v₀.1 - v₁.1))
                (ρ • edgeUnitDir (ψ₁ + t)) = 0 := by
              rw [neg_sub, ← add_sub_cancel_left v₁.1 (ρ • edgeUnitDir (ψ₁ + t)), ← hval]
              rcases hx_seg with ⟨a, b, _, _, hab, hx_comb⟩
              have hdiff : (a • v₀.1 + b • v₁.1) - v₁.1 = a • (v₀.1 - v₁.1) := by
                have hb : b = 1 - a := by linarith
                rw [hb, sub_smul, one_smul, smul_sub]; abel
              rw [← hx_comb, hdiff, show v₁.1 - v₀.1 = -(v₀.1 - v₁.1) by abel, map_neg,
                LinearMap.neg_apply, map_smul,
                EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, smul_zero, neg_zero]
            change EuclideanGeometry.stdPlaneOrientation.areaForm (-(v₀.1 - v₁.1))
                (ρ • edgeUnitDir
                  ((EuclideanGeometry.planeToComplexL2 (poly i₂ - poly i₁)).arg + t)) =
              0 at hperp0
            rw [areaForm_neg_inVec_edge hu_edge_ne ρ t, hccw1] at hperp0
            have hsin0 : Real.sin (θ₁ - t) = 0 :=
              (mul_eq_zero.mp hperp0).resolve_left
                (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv₀₁_val)) hρ).ne'
            have ht_eq : t = θ₁ := by
              by_contra hne
              have hpos := Real.sin_pos_of_pos_of_lt_pi
                (sub_pos.mpr (lt_of_le_of_ne htθ hne)) (by linarith [ht.1, hθ₁_Ioo.2])
              exact hpos.ne' hsin0
            rw [show (circleRepEdge u : ℝ) = θ₁ from ht_eq]
            exact ⟨ρ, hρ, rfl⟩
          · rintro ⟨ρ', hρ', hray⟩
            obtain ⟨hu_eq, rfl, _⟩ := Metric.MetricCone.ray_inj.mp hray
            have ht_eq : t = θ₁ :=
              (mem_addCircle_eq_of_Ico (by linarith [hθ₁_Ioo.1]) ht.1 ht.2 hθ₁_Ioo.1.le
                (by linarith [hθ₁_Ioo.1])).mp hu_eq
            have hdir := eq_norm_smul_edgeUnitDir_add_angle
              (u := poly i₂ - poly i₁) (v := v₀.1 - v₁.1) hu_edge_ne
            rw [hccw1] at hdir
            have hstep : edgeUnitDir (ψ₁ + θ₁) =
                (‖v₀.1 - v₁.1‖⁻¹) • (v₀.1 - v₁.1) := by
              conv_rhs => arg 2; rw [hdir]
              rw [smul_smul, inv_mul_cancel₀
                (norm_pos_iff.mpr (sub_ne_zero.mpr hv₀₁_val)).ne', one_smul]
            have hmem_seg : v₁.1 + ρ • edgeUnitDir (ψ₁ + θ₁) ∈ segment ℝ v₀.1 v₁.1 := by
              let lam : ℝ := ρ / ‖v₁.1 - v₀.1‖
              have hlam_nn : 0 ≤ lam := div_nonneg hρ.le hL_pos.le
              have hlam_le : lam ≤ 1 := (div_le_iff₀ hL_pos).mpr (by linarith [hρr.trans hr_le_L])
              refine ⟨lam, 1 - lam, hlam_nn, sub_nonneg.mpr hlam_le, by ring, ?_⟩
              rw [hstep, smul_smul, norm_sub_rev v₀.1 v₁.1]
              dsimp [lam]; module
            refine ⟨_, ?_, rfl⟩
            dsimp only [edgeUnitDir] at hmem_seg
            dsimp only
            rw [ht_eq]
            exact hmem_seg
        · obtain ⟨hxK, hφ_eq⟩ :=
            hφ₀_right t ρ hρ (hρr.trans hr_le_r₀) (not_le.mp htθ) ht.2
          change φ₀ ⟨.ray (t : AddCircle (2 * θ₁)) ρ hρ, _⟩ ∈ baseEdgeTrace ↔ _
          rw [hφ_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi]
          constructor
          · rintro ⟨x, _, heq⟩
            let y : (K₂ : Set E2) :=
              ⟨v₁.1 + ρ • edgeUnitDir (ψ₁ + (2 * θ₁ - t)), hxK⟩
            have : CompleteSpace (frontier (K₂ : Set E2)) := isClosed_frontier.completeSpace_coe
            obtain ⟨a_fr, _, ha2⟩ := (PaperLib.Metric.MetricGlue.inl_eq_inr_iff hi hi x y).mp heq
            have hfr : y.1 ∈ frontier (K₂ : Set E2) := by
              have hv : y.1 = a_fr.1 := by
                simpa [coe_frontierToBody] using (congrArg Subtype.val ha2).symm
              rw [hv]; exact a_fr.2
            exact absurd hfr (hvertex_not_fr i₁ rfl hρ (hρr.trans_lt hr_lt_R)
              (by linarith [ht.2]) (by linarith [not_le.mp htθ]) hW')
          · rintro ⟨ρ', hρ', hray⟩
            obtain ⟨hu_eq, rfl, _⟩ := Metric.MetricCone.ray_inj.mp hray
            have ht_eq : t = θ₁ :=
              (mem_addCircle_eq_of_Ico (by linarith [hθ₁_Ioo.1]) ht.1 ht.2 hθ₁_Ioo.1.le
                (by linarith [hθ₁_Ioo.1])).mp hu_eq
            linarith [not_le.mp htθ]
    refine exists_singleRayChart_of_angle_eq hcone_v₁ hr (f ∘ φ₁) θ₁
      (f.isometry.comp hφ₁_iso) (by simp [hφ₁_vert]) ?_ ?_
    · rw [Set.range_comp, hφ₁_rng]
      ext q; constructor
      · rintro ⟨y, hy, rfl⟩
        rw [Metric.mem_closedBall] at hy ⊢
        rwa [f.isometry.dist_eq]
      · intro hq
        refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
        rw [Metric.mem_closedBall] at hq ⊢
        have h1 : dist (f (f.symm q)) (f (PaperLib.Metric.MetricGlue.inl hi hi v₁)) ≤ r := by
          rwa [f.apply_symm_apply]
        rwa [f.isometry.dist_eq] at h1
    · rw [htrace_eq_edge, Set.preimage_comp, Set.preimage_image_eq _ f.injective]
      exact hφ₁_pre
  have hseg_base := PaperLib.Metric.MetricGlue.isGeodesicSegment_bodyChordArcLeft hi v₀ v₁
  have hseg_f : TauCeti.IsGeodesicSegment arcFn
      (f (PaperLib.Metric.MetricGlue.inl hi hi v₀)) (f (PaperLib.Metric.MetricGlue.inl hi hi v₁)) :=
    { source := congrArg f hseg_base.source
      target := congrArg f hseg_base.target
      dist_eq := fun s hs t ht ↦ by
        change dist (f (PaperLib.Metric.MetricGlue.bodyChordArcLeft hi v₀ v₁ s))
            (f (PaperLib.Metric.MetricGlue.bodyChordArcLeft hi v₀ v₁ t)) =
          |s - t| * dist (f (PaperLib.Metric.MetricGlue.inl hi hi v₀))
            (f (PaperLib.Metric.MetricGlue.inl hi hi v₁))
        rw [f.isometry.dist_eq, f.isometry.dist_eq, hseg_base.dist_eq s hs t ht] }
  have hsimple : ∃ e : Set.Icc (0 : ℝ) 1 ≃ₜ (⋃ _j : Fin 1, arcFn '' Set.Icc 0 1),
      (e ⟨0, le_rfl, zero_le_one⟩).1 = f (PaperLib.Metric.MetricGlue.inl hi hi v₀) ∧
      (e ⟨1, zero_le_one, le_rfl⟩).1 = f (PaperLib.Metric.MetricGlue.inl hi hi v₁) := by
    let T := ↥(⋃ _j : Fin 1, arcFn '' Set.Icc 0 1)
    let g : Set.Icc (0 : ℝ) 1 → T := fun t ↦
      ⟨arcFn t.1, Set.mem_iUnion.mpr ⟨0, t.1, t.2, rfl⟩⟩
    have hdist_g : ∀ t₁ t₂ : Set.Icc (0 : ℝ) 1,
        dist (g t₁) (g t₂) = dist t₁ t₂ * dist v₀.1 v₁.1 := by
      intro t₁ t₂
      change dist (arcFn t₁.1) (arcFn t₂.1) = dist t₁.1 t₂.1 * dist v₀.1 v₁.1
      rw [hseg_f.dist_eq t₁.1 t₁.2 t₂.1 t₂.2, f.isometry.dist_eq,
        PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, Real.dist_eq]
    have hg_cont : Continuous g := by
      rw [Metric.continuous_iff]
      intro t ε hε
      refine ⟨ε / (dist v₀.1 v₁.1 + 1), div_pos hε (by positivity), fun s hs ↦ ?_⟩
      rw [hdist_g]
      have h1 : dist s t * dist v₀.1 v₁.1 ≤
          dist s t * (dist v₀.1 v₁.1 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
      have h2 : dist s t * (dist v₀.1 v₁.1 + 1) <
          (ε / (dist v₀.1 v₁.1 + 1)) * (dist v₀.1 v₁.1 + 1) :=
        mul_lt_mul_of_pos_right hs (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h2
      exact h1.trans_lt h2
    have hg_bij : Function.Bijective g := by
      constructor
      · intro t₁ t₂ heq
        have h0 : dist (g t₁) (g t₂) = 0 := by rw [heq, dist_self]
        rw [hdist_g] at h0
        have hdt : dist t₁ t₂ = 0 :=
          (mul_eq_zero.mp h0).resolve_right (dist_pos.mpr hv₀₁_val).ne'
        exact dist_eq_zero.mp hdt
      · rintro ⟨y, hy⟩
        rw [Set.mem_iUnion] at hy
        rcases hy with ⟨_, t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
    have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact ⟨hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij),
      congrArg f (PaperLib.Metric.MetricGlue.bodyChordArcLeft_zero hi v₀ v₁),
      congrArg f (PaperLib.Metric.MetricGlue.bodyChordArcLeft_one hi v₀ v₁)⟩
  let Q : DoublyCoveredQuasigeodesic P := {
    numSides := 1
    numSides_pos := one_pos
    corner := fun k ↦
      if k = 0 then f (PaperLib.Metric.MetricGlue.inl hi hi v₀)
      else f (PaperLib.Metric.MetricGlue.inl hi hi v₁)
    edgeArc := fun _ ↦ arcFn
    edgeLen := fun _ ↦ dist v₀.1 v₁.1
    edgeLen_pos := fun _ ↦ dist_pos.mpr hv₀₁_val
    isLocalGeodesicArc := fun k ↦ by
      fin_cases k
      change Metric.IsLocalGeodesicArc arcFn
        (f (PaperLib.Metric.MetricGlue.inl hi hi v₀)) (f (PaperLib.Metric.MetricGlue.inl hi hi v₁))
        (dist v₀.1 v₁.1)
      have hloc := hseg_f.isLocalGeodesicArc
      rwa [f.isometry.dist_eq, PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq] at hloc
    isSimpleArc := hsimple
    coneAngle_start_le_pi := by
      change P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₀)) ≤ Real.pi
      rw [hcone_v₀]; linarith
    coneAngle_end_le_pi := by
      change P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi v₁)) ≤ Real.pi
      rw [hcone_v₁]; linarith
    startRayChart := hstart_chart
    endRayChart := hend_chart
    interiorSectorAngles := by
      intro q hq
      rw [Set.mem_sdiff, htrace_eq_edge] at hq
      have hq_ne : q ∉ ({f (PaperLib.Metric.MetricGlue.inl hi hi v₀),
          f (PaperLib.Metric.MetricGlue.inl hi hi v₁)} : Set P) := by
        simpa [Fin.ext_iff] using hq.2
      rw [htrace_eq_edge]
      exact edge_interior_twoRayChart K₂ hconv hhull f i q ⟨hq.1, hq_ne⟩
  }
  exact ⟨Q, rfl, htrace_eq_edge⟩

end PlanarDoubleEdge

end PaperLib.Geometry.Euclidean
