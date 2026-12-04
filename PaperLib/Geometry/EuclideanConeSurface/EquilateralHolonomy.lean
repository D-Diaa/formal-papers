module

public import PaperLib.Geometry.EuclideanConeSurface.EquilateralMetric
public import PaperLib.Geometry.EuclideanConeSurface.HolonomyTheorem

/-!
# Rotational Holonomy Bounds and 2-Colorability Characterizations for Equilateral Maps

For a finite connected ribbon graph `M : PaperLib.RibbonGraph.{0}` with all face degrees at least
`3`, this module computes the rotational holonomy group of the canonical equilateral Euclidean cone
surface `TauCeti.equilateralConeSurface hconn hface` on `TauCeti.EquilateralSurface M hconn`:

1. **General cyclic holonomy bounds**:
   - For any triangulation (`M.IsTriangulation`), `rotHolonomyGroup ≤ cyclicCircleSubgroup 6`.
   - For any quadrangulation (`M.IsQuadrangulation`), `rotHolonomyGroup ≤ cyclicCircleSubgroup 4`.
   - For any hexangulation (`M.IsHexangulation`), `rotHolonomyGroup ≤ cyclicCircleSubgroup 6`.
2. **Small-holonomy 2-colorability characterizations**:
   - For a hexangulation, `rotHolonomyGroup ≤ cyclicCircleSubgroup 3 ↔ M.IsVertexBipartite`.
   - For a triangulation, `rotHolonomyGroup ≤ cyclicCircleSubgroup 3 ↔ M.IsFaceBipartite`.
   - For a quadrangulation,
     `rotHolonomyGroup ≤ cyclicCircleSubgroup 2 ↔ M.IsAlternatingEdgeBicolorable`.

## Main declarations

- `TauCeti.equilateralConeSurface_rotHolonomyGroup_le_of_gauge`,
  `TauCeti.equilateralConeSurface_rotHolonomyGroup_le_of_edge_gauge`: general gauge-reduction
  criteria bounding the rotational holonomy group from a flat-chart rotation gauge.
- `TauCeti.equilateralConeSurface_rotHolonomyGroup_le_six_of_isTriangulation`,
  `TauCeti.equilateralConeSurface_rotHolonomyGroup_le_four_of_isQuadrangulation`,
  `TauCeti.equilateralConeSurface_rotHolonomyGroup_le_six_of_isHexangulation`: cyclic holonomy
  bounds for triangulations, quadrangulations, and hexangulations.
- `TauCeti.equilateralConeSurface_rotHolonomyGroup_le_three_iff_isVertexBipartite`,
  `TauCeti.equilateralConeSurface_rotHolonomyGroup_le_three_iff_isFaceBipartite`,
  `TauCeti.equilateralConeSurface_rotHolonomyGroup_le_two_iff_isAlternatingEdgeBicolorable`:
  small-holonomy `2`-colorability characterizations.
-/

public section
open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology unitInterval ChartedSpace StructureGroupoid
open scoped Manifold ContDiff

namespace TauCeti

open PaperLib
section EquilateralHolonomy

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

/-! ### Part 1: Gauge-Reduction Criteria for Rotational Holonomy -/

/-- The flat chart index chosen by `equilateralFlatChartedSpace` at a smooth point `x`. -/
private def flatChartIdxAt
    (x : {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}) :
    EquilateralFlatChartIdx M :=
  (equilateralFlatChart_cover hconn hface x).choose

/-- Telescoping product of gauged transitions around a closed loop lies in `H`. -/
private theorem list_prod_gauged_mem {H : Subgroup Circle} {m : ℕ}
    (u : Fin (m + 2) → Circle) (r : Fin (m + 1) → Circle)
    (hclosed : u 0 = u (Fin.last (m + 1)))
    (hstep : ∀ k : Fin (m + 1), u k.castSucc * r k * (u k.succ)⁻¹ ∈ H) :
    (List.ofFn r).prod ∈ H := by
  have hprod : ∀ n (hn : n ≤ m + 1),
      u 0 * ((List.ofFn fun j : Fin n ↦ r ⟨j.1, by omega⟩).prod) * (u ⟨n, by omega⟩)⁻¹ ∈ H := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, mul_one]
      change u 0 * (u 0)⁻¹ ∈ H
      rw [mul_inv_cancel]; exact H.one_mem
    | succ n ih =>
      have hmul := H.mul_mem (ih (Nat.le_of_succ_le hn)) (hstep ⟨n, by omega⟩)
      rw [List.ofFn_succ', List.prod_concat]
      simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.val_castSucc, Fin.val_last,
        mul_assoc, inv_mul_cancel_left] using hmul
  have hfull := hprod (m + 1) le_rfl
  change u 0 * (List.ofFn r).prod * (u (Fin.last (m + 1)))⁻¹ ∈ H at hfull
  rw [← hclosed, mul_comm (u 0), mul_assoc, mul_inv_cancel, mul_one] at hfull
  exact hfull

private theorem rot_list_ofFn_prod {m : ℕ} (f : Fin m → EuclideanMotion2D) :
    (List.ofFn f).prod.rot = (List.ofFn fun k ↦ (f k).rot).prod := by
  simpa only [EuclideanMotion2D.rotPart_apply, List.map_ofFn, Function.comp_def] using
    map_list_prod EuclideanMotion2D.rotPart (List.ofFn f)

/-- **Gauge-reduction criterion for rotational holonomy**: if there exists a rotation gauge
`ρ : EquilateralFlatChartIdx M → Circle` and a subgroup `H ≤ Circle` such that on every overlap of
two flat charts `i, j` the gauged rotational transition `ρ j * g.rot * (ρ i)⁻¹` lies in `H`, then
the rotational holonomy group of `equilateralConeSurface hconn hface` at every basepoint `x₀` is
contained in `H`. -/
theorem equilateralConeSurface_rotHolonomyGroup_le_of_gauge {H : Subgroup Circle}
    (ρ : EquilateralFlatChartIdx M → Circle)
    (hgauge : ∀ (i j : EquilateralFlatChartIdx M)
      (x : equilateralFlatChartOpens M i) (y : equilateralFlatChartOpens M j),
      equilateralFlatChartEmbed hconn hface i x = equilateralFlatChartEmbed hconn hface j y →
      ∃ g : EuclideanMotion2D,
        (∀ᶠ x' : equilateralFlatChartOpens M i in 𝓝 x,
          ∃ hm : g • x'.1 ∈ equilateralFlatChartOpens M j,
            equilateralFlatChartEmbed hconn hface i x' =
              equilateralFlatChartEmbed hconn hface j ⟨_, hm⟩) ∧
        ρ j * g.rot * (ρ i)⁻¹ ∈ H)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤ H := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  intro u hu
  obtain ⟨α, rfl⟩ := ((equilateralConeSurface hconn hface).mem_rotHolonomyGroup_iff x₀).mp hu
  rw [EuclideanConeSurface.rotHolonomyHom_apply, EuclideanConeSurface.affineHolonomyHom_apply,
    holonomyHom_apply]
  obtain ⟨γ, hγ⟩ := Quot.exists_rep α⁻¹.toPath
  rw [show α⁻¹.toPath = Path.Homotopic.Quotient.mk γ from hγ.symm]
  obtain ⟨m, part, b, hb⟩ := exists_adapted_subdivision (X := ℂ) γ
  rw [pathTransport_eq_subdivisionTransport EuclideanMotion2D ℂ γ part b hb,
    subdivisionTransport_def, rot_list_ofFn_prod]
  let S := {p : EquilateralSurface M hconn // p ∉ equilateralConeSet hconn}
  let x₀' : S := x₀; let b' : Fin m → S := b
  refine list_prod_gauged_mem (fun k ↦ ρ (flatChartIdxAt hconn hface (subdivCenter x₀' x₀' b' k))) _
    (by rw [subdivCenter_zero, subdivCenter_last]) fun k ↦ ?_
  set p := γ (part.t k)
  set a := subdivCenter x₀ x₀ b k.succ; set c := subdivCenter x₀ x₀ b k.castSucc
  have ha : p ∈ (chartAt ℂ a).source := mem_subdivCenter_right (X := ℂ) γ part b hb k
  have hc : p ∈ (chartAt ℂ c).source := mem_subdivCenter_left (X := ℂ) γ part b hb k
  set ia := flatChartIdxAt hconn hface a; set ic := flatChartIdxAt hconn hface c
  have hch_a : (@chartAt ℂ _ S _ (equilateralFlatChartedSpace hconn hface) a) =
      equilateralFlatChart hconn hface ia := equilateralFlatChartedSpace_chartAt hconn hface a
  have hch_c : (@chartAt ℂ _ S _ (equilateralFlatChartedSpace hconn hface) c) =
      equilateralFlatChart hconn hface ic := equilateralFlatChartedSpace_chartAt hconn hface c
  obtain ⟨xa, hxa⟩ : (p : S) ∈ range (equilateralFlatChartEmbed hconn hface ia) := by
    rw [← equilateralFlatChart_source]; exact hch_a ▸ ha
  obtain ⟨xc, hxc⟩ : (p : S) ∈ range (equilateralFlatChartEmbed hconn hface ic) := by
    rw [← equilateralFlatChart_source]; exact hch_c ▸ hc
  obtain ⟨g, hev, hmem_H⟩ := hgauge ia ic xa xc (hxa.trans hxc.symm)
  have hg_eq : chartTransitionAt EuclideanMotion2D ℂ a c ha hc = g := by
    rw [chartTransitionAt_eq_iff]
    obtain ⟨U, hU_ev, hU_open, hxaU⟩ := _root_.eventually_nhds_iff.mp hev
    have hU_im_open : IsOpen (equilateralFlatChartEmbed hconn hface ia '' U) :=
      (isOpenEmbedding_equilateralFlatChartEmbed hconn hface ia).isOpenMap _ hU_open
    filter_upwards [hU_im_open.mem_nhds ⟨xa, hxaU, hxa⟩] with w hw
    obtain ⟨x', hx'U, rfl⟩ := hw
    obtain ⟨hm, hval⟩ := hU_ev x' hx'U
    have hL : (@chartAt ℂ _ S _ (equilateralFlatChartedSpace hconn hface) c)
        (equilateralFlatChartEmbed hconn hface ia x') = g • x'.1 := by
      rw [hch_c, hval, equilateralFlatChart_apply]
    have hR : (@chartAt ℂ _ S _ (equilateralFlatChartedSpace hconn hface) a)
        (equilateralFlatChartEmbed hconn hface ia x') = x'.1 := by
      rw [hch_a, equilateralFlatChart_apply]
    change (@chartAt ℂ _ S _ (equilateralFlatChartedSpace hconn hface) c) _ =
      g • (@chartAt ℂ _ S _ (equilateralFlatChartedSpace hconn hface) a) _
    rw [hL, hR]
  rwa [hg_eq]

/-- Circle cancellation helper `(a * b * c⁻¹) * (c * d * e⁻¹) = a * (b * d) * e⁻¹`. -/
private theorem circle_gauge_mul_assoc (a b c d e : Circle) :
    (a * b * c⁻¹) * (c * d * e⁻¹) = a * (b * d) * e⁻¹ := by
  calc (a * b * c⁻¹) * (c * d * e⁻¹) = a * (b * d) * e⁻¹ * (c⁻¹ * c) := by ac_rfl
    _ = a * (b * d) * e⁻¹ := by rw [inv_mul_cancel, mul_one]

/-- A real-affine line `{z : ℂ | (c * z + d).im = 0}` (for `c ≠ 0`) has dense open complement. -/
private theorem isOpen_dense_affine_im_ne_zero {c : ℂ} (hc : c ≠ 0) (d : ℂ) :
    IsOpen {z : ℂ | (c * z + d).im ≠ 0} ∧ Dense {z : ℂ | (c * z + d).im ≠ 0} := by
  refine ⟨isOpen_ne.preimage (by fun_prop), fun z₀ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  by_cases h0 : (c * z₀ + d).im ≠ 0
  · exact ⟨z₀, h0, by simp [hε]⟩
  · push Not at h0
    have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine ⟨z₀ + ((ε / 2 * ‖c‖ : ℝ) : ℂ) * Complex.I * c⁻¹, ?_, ?_⟩
    · have hval : c * (z₀ + ((ε / 2 * ‖c‖ : ℝ) : ℂ) * Complex.I * c⁻¹) + d =
          (c * z₀ + d) + ((ε / 2 * ‖c‖ : ℝ) : ℂ) * Complex.I := by field_simp [hc]; ring
      rw [Set.mem_ofPred_eq, hval, Complex.add_im, h0, zero_add]
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero] using (mul_pos (half_pos hε) hnc).ne'
    · rw [dist_eq_norm, show z₀ - (z₀ + ((ε / 2 * ‖c‖ : ℝ) : ℂ) * Complex.I * c⁻¹) =
          -(((ε / 2 * ‖c‖ : ℝ) : ℂ) * Complex.I * c⁻¹) by ring, norm_neg, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (mul_pos (half_pos hε) hnc).le, Complex.norm_I,
        mul_one, norm_inv, mul_inv_cancel_right₀ hnc.ne']; linarith

/-- The complement of a single point in `ℂ` is open and dense. -/
private theorem isOpen_dense_compl_singleton (p : ℂ) :
    IsOpen {z : ℂ | z ≠ p} ∧ Dense {z : ℂ | z ≠ p} := by
  refine ⟨isOpen_ne, fun z₀ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  by_cases h0 : z₀ ≠ p
  · exact ⟨z₀, h0, by simp [hε]⟩
  · push Not at h0; subst h0
    refine ⟨z₀ + ((ε / 2 : ℝ) : ℂ), fun h ↦ (half_pos hε).ne' <| Complex.ofReal_eq_zero.mp
      (by linear_combination h), ?_⟩
    rw [dist_eq_norm, show z₀ - (z₀ + ((ε / 2 : ℝ) : ℂ)) = -((ε / 2 : ℝ) : ℂ) by ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]; linarith

/-- If two `EuclideanMotion2D` actions agree on a nonempty open subset of `ℂ`, they are equal. -/
private theorem euclideanMotion2D_eq_of_eqOn_open {g₁ g₂ : EuclideanMotion2D} {U : Set ℂ}
    (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (heq : ∀ z ∈ U, g₁ • z = g₂ • z) : g₁ = g₂ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have h0 := heq z₀ hz₀
  have h1 := heq (z₀ + ((r / 2 : ℝ) : ℂ)) <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]; linarith
  rw [EuclideanMotion2D.smul_def, EuclideanMotion2D.smul_def] at h0 h1
  have hrot : g₁.rot = g₂.rot := Circle.coe_injective <| sub_eq_zero.mp <|
    (mul_eq_zero.mp (by linear_combination h1 - h0 :
      ((g₁.rot : ℂ) - (g₂.rot : ℂ)) * ((r / 2 : ℝ) : ℂ) = 0)).resolve_right
      (Complex.ofReal_ne_zero.mpr (half_pos hr).ne')
  exact EuclideanMotion2D.ext hrot (by rw [hrot] at h0; linear_combination h0)

/-- **Dart-gauge criterion for rotational holonomy**: given a subgroup `H ≤ Circle` and a dart
gauge `gauge : M.D → Circle` such that
1. reversing any dart multiplies `gauge` by `-1` modulo `H`:
   `gauge (M.edgeRev d) * (-1) * (gauge d)⁻¹ ∈ H`,
2. advancing along any face boundary multiplies `gauge` by `exp(-2π / k)` modulo `H`:
   `gauge (M.facePerm d) * Circle.exp (-(2 * π / faceDegree (faceOf d))) * (gauge d)⁻¹ ∈ H`,
then the rotational holonomy group of `equilateralConeSurface hconn hface` at every smooth
basepoint `x₀` is contained in `H`. -/
theorem equilateralConeSurface_rotHolonomyGroup_le_of_edge_gauge {H : Subgroup Circle}
    (gauge : M.D → Circle)
    (hrev : ∀ d : M.D, gauge (M.edgeRev d) * (-1 : Circle) * (gauge d)⁻¹ ∈ H)
    (hfp : ∀ d : M.D,
      gauge (M.facePerm d) * Circle.exp (-(2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ))) *
        (gauge d)⁻¹ ∈ H)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤ H := by
  have hfinRot : ∀ (N m : ℕ) (hm1 : m + 1 < N) (hm0 : m < N),
      finRotate N ⟨m, hm0⟩ = ⟨m + 1, hm1⟩ := by
    intro N m hm1 hm0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    exact finRotate_of_lt (by omega)
  have hfp_pow : ∀ (f : M.Face) (j : Fin (M.faceDegree f)),
      gauge (faceCycleDart M f j) *
        Circle.exp (-(2 * Real.pi * (j.1 : ℝ) / (M.faceDegree f : ℝ))) *
        (gauge (faceCycleDart M f ⟨0, M.faceDegree_pos f⟩))⁻¹ ∈ H := by
    intro f ⟨m, hm⟩
    induction m with
    | zero =>
      have hz : -(2 * Real.pi * ((0 : ℕ) : ℝ) / (M.faceDegree f : ℝ)) = 0 := by simp
      rw [hz, Circle.exp_zero, mul_one, mul_inv_cancel]; exact H.one_mem
    | succ m ih =>
      have hm' : m < M.faceDegree f := Nat.lt_of_succ_lt hm
      have hstep_d : faceCycleDart M f ⟨m + 1, hm⟩ = M.facePerm (faceCycleDart M f ⟨m, hm'⟩) := by
        rw [facePerm_faceCycleDart]; congr 1; exact (hfinRot _ _ hm hm').symm
      have hstep := hfp (faceCycleDart M f ⟨m, hm'⟩)
      rw [faceOf_faceCycleDart, ← hstep_d] at hstep
      have hmul := H.mul_mem hstep (ih hm')
      rw [circle_gauge_mul_assoc, ← Circle.exp_add] at hmul
      have harg : -(2 * Real.pi / (M.faceDegree f : ℝ)) +
            -(2 * Real.pi * (m : ℝ) / (M.faceDegree f : ℝ)) =
          -(2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M.faceDegree f : ℝ)) := by push_cast; ring
      rwa [harg] at hmul
  have hrot_step : ∀ d : M.D,
      gauge (M.rot d) *
        Circle.exp (-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d)))) *
        (gauge d)⁻¹ ∈ H := by
    intro d
    set d' := M.facePerm⁻¹ d
    have hd'_fp : M.facePerm d' = d := M.facePerm.apply_symm_apply d
    have hf_eq : M.faceOf d' = M.faceOf d := by rw [← hd'_fp, M.faceOf_facePerm]
    have h1 := hrev d'; rw [edgeRev_facePerm_inv] at h1
    have h2 := H.inv_mem (hfp d'); rw [hd'_fp, hf_eq] at h2
    have hmul := H.mul_mem h1 h2
    have hinv : (gauge d * Circle.exp (-(2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ))) *
          (gauge d')⁻¹)⁻¹ =
        gauge d' * (Circle.exp (-(2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ))))⁻¹ *
          (gauge d)⁻¹ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hinv, circle_gauge_mul_assoc] at hmul
    have hexp : (-1 : Circle) * (Circle.exp (-(2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ))))⁻¹ =
        Circle.exp (-(regularPolygonInteriorAngle (M.faceDegree (M.faceOf d)))) := by
      have hneg1 : (-1 : Circle) = Circle.exp (-Real.pi) := Circle.coe_injective <| by
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      rw [hneg1, ← Circle.exp_neg, neg_neg, ← Circle.exp_add, regularPolygonInteriorAngle_def]
      congr 1; have hk0 : (M.faceDegree (M.faceOf d) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (M.faceDegree_pos _).ne'
      field_simp [hk0]; ring
    rwa [hexp] at hmul
  have hvert_pow : ∀ (v : M.Vertex) (j : Fin (M.vertexDegree v)),
      gauge (vertCycleDart M v j) * Circle.exp (-vertAngularOffset M v j.1) *
        (gauge (vertCycleDart M v ⟨0, M.vertexDegree_pos v⟩))⁻¹ ∈ H := by
    intro v ⟨m, hm⟩
    induction m with
    | zero =>
      rw [vertAngularOffset_zero, neg_zero, Circle.exp_zero, mul_one, mul_inv_cancel]
      exact H.one_mem
    | succ m ih =>
      have hm' : m < M.vertexDegree v := Nat.lt_of_succ_lt hm
      have hstep_d : vertCycleDart M v ⟨m + 1, hm⟩ = M.rot (vertCycleDart M v ⟨m, hm'⟩) := by
        rw [rot_vertCycleDart]; congr 1; exact (hfinRot _ _ hm hm').symm
      have hstep := hrot_step (vertCycleDart M v ⟨m, hm'⟩)
      rw [← hstep_d] at hstep
      have hmul := H.mul_mem hstep (ih hm')
      rw [circle_gauge_mul_assoc, ← Circle.exp_add] at hmul
      have harg : -(regularPolygonInteriorAngle
              (M.faceDegree (M.faceOf (vertCycleDart M v ⟨m, hm'⟩)))) +
            -vertAngularOffset M v m =
          -vertAngularOffset M v (m + 1) := by
        have hoff : vertAngularOffset M v (m + 1) =
            vertAngularOffset M v m +
              regularPolygonInteriorAngle (M.faceDegree (M.faceOf (vertCycleDart M v ⟨m, hm'⟩))) :=
          by rw [← vertSectorAngle_def]; exact vertAngularOffset_succ M v ⟨m, hm'⟩
        linarith
      rwa [harg] at hmul
  let ρ : EquilateralFlatChartIdx M → Circle
    | .edge d => gauge d
    | .spoke d => gauge d
    | .face f => gauge (faceCycleDart M f ⟨0, M.faceDegree_pos f⟩)
    | .regVert v _ => gauge (vertCycleDart M v ⟨0, M.vertexDegree_pos v⟩)
  refine equilateralConeSurface_rotHolonomyGroup_le_of_gauge hconn hface ρ ?_ x₀
  have hfac : ∀ (i : EquilateralFlatChartIdx M) (x : equilateralFlatChartOpens M i), x.1 ≠ 0 →
      ∃ (d : M.D) (g : EuclideanMotion2D),
        ((∀ᶠ x' : equilateralFlatChartOpens M i in 𝓝 x,
            ∃ hm : g • x'.1 ∈ edgeDiamond M d,
              equilateralChartEmbed hconn hface i.toChartIdx x' =
                equilateralEdgeEmbed hconn hface d ⟨_, hm⟩) ∨
          (∀ᶠ x' : equilateralFlatChartOpens M i in 𝓝 x,
            ∃ hm : g • x'.1 ∈ spokeDiamond (M.faceDegree (M.faceOf d)),
              equilateralChartEmbed hconn hface i.toChartIdx x' =
                equilateralSpokeEmbed hconn hface d ⟨_, hm⟩)) ∧
        gauge d * g.rot * (ρ i)⁻¹ ∈ H := by
    intro i x hx0
    cases i with
    | edge d =>
      exact ⟨d, 1, Or.inl (Filter.Eventually.of_forall fun x' ↦
        ⟨by rw [one_smul]; exact x'.2,
          congrArg (equilateralEdgeEmbed hconn hface d) (Subtype.ext (one_smul _ _).symm)⟩),
        by change gauge d * (1 : EuclideanMotion2D).rot * (gauge d)⁻¹ ∈ H
           rw [EuclideanMotion2D.one_rot, mul_one, mul_inv_cancel]; exact H.one_mem⟩
    | spoke d =>
      exact ⟨d, 1, Or.inr (Filter.Eventually.of_forall fun x' ↦
        ⟨by rw [one_smul]; exact x'.2,
          congrArg (equilateralSpokeEmbed hconn hface d) (Subtype.ext (one_smul _ _).symm)⟩),
        by change gauge d * (1 : EuclideanMotion2D).rot * (gauge d)⁻¹ ∈ H
           rw [EuclideanMotion2D.one_rot, mul_one, mul_inv_cancel]; exact H.one_mem⟩
    | face f =>
      rcases equilateralFaceEmbed_eventually_edge_or_spoke hconn hface f x hx0 with
        ⟨j, hev⟩ | ⟨j, hev⟩
      · exact ⟨faceCycleDart M f j, faceToWedgeMotion (M.faceDegree f) j, Or.inl hev,
          by simpa only [ρ, faceToWedgeMotion_rot] using hfp_pow f j⟩
      · exact ⟨faceCycleDart M f j, faceToWedgeMotion (M.faceDegree f) j, Or.inr hev,
          by simpa only [ρ, faceToWedgeMotion_rot] using hfp_pow f j⟩
    | regVert v hv =>
      let xv : vertConeBall M v := ⟨x.1, x.2⟩
      have hb := vertUnfoldedAngle_bounds hface v xv.1
      set j := (existsUnique_vertSector hface v hb.1 hb.2).choose
      have hj := (existsUnique_vertSector hface v hb.1 hb.2).choose_spec.1
      rcases eq_or_lt_of_le hj.1 with hray | hgt
      · refine ⟨vertCycleDart M v j, ⟨Circle.exp (-vertAngularOffset M v j.1), 0⟩, Or.inl ?_,
          by simpa only [ρ] using hvert_pow v j⟩
        filter_upwards [regularVert_eventually_edge hconn hface hv xv hx0 j hray.symm] with
          z ⟨h, hz⟩
        have hsm : (⟨Circle.exp (-vertAngularOffset M v j.1), 0⟩ : EuclideanMotion2D) • z.1 =
            (Circle.exp (-vertAngularOffset M v j.1) : ℂ) * z.1 := by
          rw [EuclideanMotion2D.smul_def, add_zero]
        exact ⟨hsm.symm ▸ h,
          hz.trans (congrArg (equilateralEdgeEmbed hconn hface _) (Subtype.ext hsm.symm))⟩
      · set d := vertCycleDart M v j
        let grot : EuclideanMotion2D := ⟨Circle.exp (-vertAngularOffset M v j.1), 0⟩
        refine ⟨M.facePerm⁻¹ d, spokeFromNextMotion (M.faceDegree (M.faceOf d)) * grot,
          Or.inr (regularVert_eventually_spoke hconn hface hv xv hx0 j hgt hj.2), ?_⟩
        dsimp only [ρ]
        have hfp_inv := H.inv_mem (hfp (M.facePerm⁻¹ d))
        have hfp_eq : M.facePerm (M.facePerm⁻¹ d) = d := M.facePerm.apply_symm_apply d
        have hf_eq : M.faceOf (M.facePerm⁻¹ d) = M.faceOf d := by
          have h := M.faceOf_facePerm (M.facePerm⁻¹ d)
          rw [hfp_eq] at h; exact h.symm
        rw [hfp_eq, hf_eq] at hfp_inv
        have hmul := H.mul_mem hfp_inv (hvert_pow v j)
        have hinv : (gauge d * Circle.exp (-(2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ))) *
              (gauge (M.facePerm⁻¹ d))⁻¹)⁻¹ =
            gauge (M.facePerm⁻¹ d) * Circle.exp (2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ)) *
              (gauge d)⁻¹ := by
          simp only [mul_inv_rev, inv_inv, ← Circle.exp_neg, neg_neg, mul_assoc]
        rw [hinv, circle_gauge_mul_assoc] at hmul
        simpa only [EuclideanMotion2D.mul_rot, spokeFromNextMotion_rot, grot] using hmul
  have hopen_dart_from_es : ∀ {U : Opens ℂ} {φ : U → EquilateralSurface M hconn}
      {ρ₀ : Circle} {z₁ : U} {d : M.D} {g₁ : EuclideanMotion2D},
      ((∀ᶠ x' : U in 𝓝 z₁, ∃ hm : g₁ • x'.1 ∈ edgeDiamond M d,
          φ x' = equilateralEdgeEmbed hconn hface d ⟨_, hm⟩) ∨
        (∀ᶠ x' : U in 𝓝 z₁, ∃ hm : g₁ • x'.1 ∈ spokeDiamond (M.faceDegree (M.faceOf d)),
          φ x' = equilateralSpokeEmbed hconn hface d ⟨_, hm⟩)) →
      gauge d * g₁.rot * ρ₀⁻¹ ∈ H →
      ∃ (V D : Set ℂ), IsOpen V ∧ z₁.1 ∈ V ∧ V ⊆ (U : Set ℂ) ∧ IsOpen D ∧ Dense D ∧
        ∀ z ∈ V ∩ D, ∃ (da : M.D) (h : EuclideanMotion2D) (O : Set ℂ),
          IsOpen O ∧ z ∈ O ∧ gauge da * h.rot * ρ₀⁻¹ ∈ H ∧
          ∃ (hOsub : O ⊆ (U : Set ℂ)),
          ∀ (w : ℂ) (hw : w ∈ O),
            ∃ (zstd : stdTriangle),
              zstd.1 = wedgeToStd (M.faceDegree (M.faceOf da)) (h • w) ∧
              0 < stdTriBary 0 zstd.1 ∧ 0 < stdTriBary 1 zstd.1 ∧ 0 < stdTriBary 2 zstd.1 ∧
              φ ⟨w, hOsub hw⟩ = equilateralQuotMk da zstd := by
    intro U φ ρ₀ z₁ d g₁ hfac_es hg₁_H
    have hedge_bary : ∀ (da : M.D) (w : ℂ), w ∈ edgeDiamond M da → 0 < w.im →
        0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf da)) w) ∧
        0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf da)) w) ∧
        0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf da)) w) := by
      intro da w hw him
      have hh := equilateralApothem_pos (hface (M.faceOf da))
      have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf da)) w
      refine ⟨?_, ?_, ?_⟩
      · rw [hb.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hw.2.1] :
          w.im < (1 - w.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf da))))]
      · rw [hb.2.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hw.1] :
          w.im < w.re * (2 * equilateralApothem (M.faceDegree (M.faceOf da))))]
      · rw [hb.2.2]; exact div_pos him hh
    have hmk_std : ∀ {k : ℕ} {w : ℂ},
        0 < stdTriBary 0 (wedgeToStd k w) → 0 < stdTriBary 1 (wedgeToStd k w) →
        0 < stdTriBary 2 (wedgeToStd k w) → wedgeToStd k w ∈ stdTriangle :=
      fun ha hb hc ↦ (mem_stdTriangle_iff _).mpr fun j ↦ by
        fin_cases j <;> first | exact ha.le | exact hb.le | exact hc.le
    rcases hfac_es with hev_e | hev_s
    · obtain ⟨S, hS_ev, hS_open, hzS⟩ := _root_.eventually_nhds_iff.mp hev_e
      obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
      set V := W ∩ (U : Set ℂ)
      have hV_open : IsOpen V := hW_open.inter U.isOpen
      have hzV : z₁.1 ∈ V :=
        ⟨by have : z₁ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hzS; exact this, z₁.2⟩
      obtain ⟨hD_o, hD_d⟩ := isOpen_dense_affine_im_ne_zero (Circle.coe_ne_zero g₁.rot) g₁.trans
      refine ⟨V, _, hV_open, hzV, inter_subset_right, hD_o, hD_d, fun z ⟨hzV, hzD⟩ ↦ ?_⟩
      have hne : (g₁ • z).im ≠ 0 := by simpa [EuclideanMotion2D.smul_def] using hzD
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · refine ⟨M.edgeRev d, edgeRevMotion * g₁, V ∩ {w : ℂ | (g₁ • w).im < 0},
          hV_open.inter (isOpen_lt (by fun_prop) continuous_const), ⟨hzV, hneg⟩, ?_,
          inter_subset_left.trans inter_subset_right, fun w ⟨hwV, hwn⟩ ↦ ?_⟩
        · have hmul := H.mul_mem (hrev d) hg₁_H
          rw [circle_gauge_mul_assoc] at hmul
          simpa only [EuclideanMotion2D.mul_rot, edgeRevMotion_rot] using hmul
        · obtain ⟨hm, hval⟩ := hS_ev ⟨w, hwV.2⟩ (by rw [← hW_eq]; exact hwV.1)
          have hrev2 : M.edgeRev (M.edgeRev d) = d := M.edgeRev_apply_apply d
          have h1m_mem : edgeRevMotion • (g₁ • w) ∈ edgeDiamond M (M.edgeRev d) := by
            rw [edgeRevMotion_smul]
            refine ⟨?_, ?_, ?_, ?_⟩
            · simpa only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
                using hm.2.2.2
            · simpa only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
                sub_sub_cancel] using hm.2.2.1
            · simpa only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
                neg_neg, hrev2] using hm.2.1
            · simpa only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
                sub_sub_cancel, neg_neg, hrev2] using hm.1
          have h1m_im : 0 < (edgeRevMotion • (g₁ • w)).im := by
            rw [edgeRevMotion_smul, Complex.sub_im, Complex.one_im, zero_sub]
            exact neg_pos.mpr hwn
          have hb := hedge_bary (M.edgeRev d) _ h1m_mem h1m_im
          have hb' :
              0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d)))
                ((edgeRevMotion * g₁) • w)) ∧
              0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d)))
                ((edgeRevMotion * g₁) • w)) ∧
              0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf (M.edgeRev d)))
                ((edgeRevMotion * g₁) • w)) := by
            simpa only [mul_smul] using hb
          refine ⟨⟨wedgeToStd _ ((edgeRevMotion * g₁) • w),
            hmk_std hb'.1 hb'.2.1 hb'.2.2⟩, rfl, hb'.1, hb'.2.1, hb'.2.2, ?_⟩
          rw [hval, equilateralEdgeEmbed_of_im_neg hconn hface d ⟨_, hm⟩ hwn]
          congr 1; apply Subtype.ext; dsimp only; rw [mul_smul, edgeRevMotion_smul]
      · refine ⟨d, g₁, V ∩ {w : ℂ | 0 < (g₁ • w).im},
          hV_open.inter (isOpen_lt continuous_const (by fun_prop)), ⟨hzV, hpos⟩, hg₁_H,
          inter_subset_left.trans inter_subset_right, fun w ⟨hwV, hwp⟩ ↦ ?_⟩
        obtain ⟨hm, hval⟩ := hS_ev ⟨w, hwV.2⟩ (by rw [← hW_eq]; exact hwV.1)
        have hb := hedge_bary d _ hm hwp
        exact ⟨⟨wedgeToStd _ (g₁ • w), hmk_std hb.1 hb.2.1 hb.2.2⟩, rfl, hb.1, hb.2.1, hb.2.2,
          hval.trans (equilateralEdgeEmbed_of_im_nonneg hconn hface d ⟨_, hm⟩ hwp.le)⟩
    · obtain ⟨S, hS_ev, hS_open, hzS⟩ := _root_.eventually_nhds_iff.mp hev_s
      obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
      set V := W ∩ (U : Set ℂ)
      have hV_open : IsOpen V := hW_open.inter U.isOpen
      have hzV : z₁.1 ∈ V :=
        ⟨by have : z₁ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hzS; exact this, z₁.2⟩
      set h_ap := equilateralApothem (M.faceDegree (M.faceOf d))
      set α : ℂ := ⟨1, 2 * h_ap⟩
      have hα_ne : α ≠ 0 := fun h0 ↦
        (one_ne_zero (α := ℝ)) (by simpa [α] using congrArg Complex.re h0)
      have hlin : ∀ u : ℂ, (α * (u - 1)).im = u.im - 2 * h_ap * (1 - u.re) := fun u ↦ by
        simp only [α, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, sub_zero]; ring
      obtain ⟨hD_o, hD_d⟩ := isOpen_dense_affine_im_ne_zero
        (mul_ne_zero hα_ne (Circle.coe_ne_zero g₁.rot)) (α * (g₁.trans - 1))
      refine ⟨V, _, hV_open, hzV, inter_subset_right, hD_o, hD_d, fun z ⟨hzV, hzD⟩ ↦ ?_⟩
      have hne : (g₁ • z).im ≠ 2 * h_ap * (1 - (g₁ • z).re) := fun heq ↦ hzD <| by
        have hrew : α * (g₁.rot : ℂ) * z + α * (g₁.trans - 1) = α * (g₁ • z - 1) := by
          rw [EuclideanMotion2D.smul_def]; ring
        rw [hrew, hlin, heq, sub_self]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨d, g₁, V ∩ {w : ℂ | (g₁ • w).im < 2 * h_ap * (1 - (g₁ • w).re)},
          hV_open.inter (isOpen_lt (by fun_prop) (by fun_prop)), ⟨hzV, hlt⟩, hg₁_H,
          inter_subset_left.trans inter_subset_right, fun w ⟨hwV, hwl⟩ ↦ ?_⟩
        obtain ⟨hm, hval⟩ := hS_ev ⟨w, hwV.2⟩ (by rw [← hW_eq]; exact hwV.1)
        have hwl' : (g₁ • w).im < 2 * equilateralApothem (M.faceDegree (M.faceOf d)) *
            (1 - (g₁ • w).re) := hwl
        have hh := equilateralApothem_pos (hface (M.faceOf d))
        have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) (g₁ • w)
        have ha : 0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf d)) (g₁ • w)) := by
          rw [hb.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hwl'] :
            (g₁ • w).im < (1 - (g₁ • w).re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
        have hb1 : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf d)) (g₁ • w)) := by
          rw [hb.2.1]; linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hm.1.2] :
            (g₁ • w).im < (g₁ • w).re * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
        have hc : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf d)) (g₁ • w)) := by
          rw [hb.2.2]; exact div_pos hm.1.1 hh
        exact ⟨⟨wedgeToStd _ (g₁ • w), hmk_std ha hb1 hc⟩, rfl, ha, hb1, hc,
          hval.trans (equilateralSpokeEmbed_of_le hconn hface d ⟨_, hm⟩ hwl'.le)⟩
      · refine ⟨M.facePerm d, spokeToNextMotion (M.faceDegree (M.faceOf d)) * g₁,
          V ∩ {w : ℂ | 2 * h_ap * (1 - (g₁ • w).re) < (g₁ • w).im},
          hV_open.inter (isOpen_lt (by fun_prop) (by fun_prop)), ⟨hzV, hgt⟩, ?_,
          inter_subset_left.trans inter_subset_right, fun w ⟨hwV, hwg⟩ ↦ ?_⟩
        · have hmul := H.mul_mem (hfp d) hg₁_H
          rw [circle_gauge_mul_assoc] at hmul
          simpa only [EuclideanMotion2D.mul_rot, spokeToNextMotion_rot] using hmul
        · obtain ⟨hm, hval⟩ := hS_ev ⟨w, hwV.2⟩ (by rw [← hW_eq]; exact hwV.1)
          have hwg' : 2 * equilateralApothem (M.faceDegree (M.faceOf d)) *
              (1 - (g₁ • w).re) < (g₁ • w).im := hwg
          have hfp_k : M.faceDegree (M.faceOf (M.facePerm d)) = M.faceDegree (M.faceOf d) := by
            rw [M.faceOf_facePerm]
          have hh := equilateralApothem_pos (hface (M.faceOf d))
          set u := spokeRotToNext (M.faceDegree (M.faceOf d)) (g₁ • w)
          have hu_eq : (spokeToNextMotion (M.faceDegree (M.faceOf d)) * g₁) • w = u := by
            rw [mul_smul, spokeToNextMotion_smul]
          have hb := stdTriBary_wedgeToStd (M.faceDegree (M.faceOf d)) u
          have ha' : 0 < stdTriBary 0 (wedgeToStd (M.faceDegree (M.faceOf (M.facePerm d)))
              ((spokeToNextMotion (M.faceDegree (M.faceOf d)) * g₁) • w)) := by
            rw [hfp_k, hu_eq, hb.1]
            linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hm.2.2] :
              u.im < (1 - u.re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))))]
          have hb1' : 0 < stdTriBary 1 (wedgeToStd (M.faceDegree (M.faceOf (M.facePerm d)))
              ((spokeToNextMotion (M.faceDegree (M.faceOf d)) * g₁) • w)) := by
            rw [hfp_k, hu_eq, spokeRotToNext_bary1_eq_neg_bary0 (hface (M.faceOf d)),
              (stdTriBary_wedgeToStd _ (g₁ • w)).1]
            linarith [(lt_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith [hwg'] :
              (1 - (g₁ • w).re) * (2 * equilateralApothem (M.faceDegree (M.faceOf d))) <
                (g₁ • w).im)]
          have hc' : 0 < stdTriBary 2 (wedgeToStd (M.faceDegree (M.faceOf (M.facePerm d)))
              ((spokeToNextMotion (M.faceDegree (M.faceOf d)) * g₁) • w)) := by
            rw [hfp_k, hu_eq, hb.2.2]; exact div_pos hm.2.1 hh
          refine ⟨⟨wedgeToStd _ ((spokeToNextMotion (M.faceDegree (M.faceOf d)) * g₁) • w),
            hmk_std ha' hb1' hc'⟩, rfl, ha', hb1', hc', ?_⟩
          rw [hval, equilateralSpokeEmbed_of_gt hconn hface d ⟨_, hm⟩ hwg']
          congr 1; apply Subtype.ext; dsimp only; rw [hfp_k, hu_eq]
  intro i j x y hxy
  obtain ⟨g, hgx, hev⟩ := equilateralFlatChart_overlap_smul hconn hface i j x y hxy
  refine ⟨g, hev, ?_⟩
  obtain ⟨S, hS_ev, hS_open, hxS⟩ := _root_.eventually_nhds_iff.mp hev
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS_open
  set W₀ := W ∩ (equilateralFlatChartOpens M i : Set ℂ)
  have hW₀_open : IsOpen W₀ := hW_open.inter (equilateralFlatChartOpens M i).isOpen
  have hxW₀ : x.1 ∈ W₀ := ⟨by have : x ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hxS; exact this, x.2⟩
  obtain ⟨D₁_o, D₁_d⟩ := isOpen_dense_compl_singleton (0 : ℂ)
  obtain ⟨D₂_o, D₂_d⟩ := isOpen_dense_compl_singleton (g⁻¹ • (0 : ℂ))
  obtain ⟨z₁, hz₁W₀, hz₁_ne0, hz₁_neg⟩ :=
    (D₁_d.inter_of_isOpen_left D₂_d D₁_o).inter_open_nonempty W₀ hW₀_open ⟨x.1, hxW₀⟩
  have hgz₁_ne0 : g • z₁ ≠ 0 := fun h0 ↦ hz₁_neg (by rw [← h0, inv_smul_smul])
  obtain ⟨hgz₁_mem, _⟩ := hS_ev ⟨z₁, hz₁W₀.2⟩ (by rw [← hW_eq]; exact hz₁W₀.1)
  obtain ⟨d₁, g₁, hfac₁, hg₁_H⟩ := hfac i ⟨z₁, hz₁W₀.2⟩ hz₁_ne0
  obtain ⟨d₂, g₂, hfac₂, hg₂_H⟩ := hfac j ⟨g • z₁, hgz₁_mem⟩ hgz₁_ne0
  obtain ⟨V₁, D₁, hV₁_o, hz₁V₁, hV₁_sub, hD₁_o, hD₁_d, hOD₁⟩ :=
    hopen_dart_from_es hfac₁ hg₁_H
  obtain ⟨V₂, D₂, hV₂_o, hz₁V₂, hV₂_sub, hD₂_o, hD₂_d, hOD₂⟩ :=
    hopen_dart_from_es hfac₂ hg₂_H
  set D₂' := (fun w : ℂ ↦ g • w) ⁻¹' D₂
  have hD₂'_d : Dense D₂' := by
    refine dense_iff_inter_open.mpr fun U hU ⟨u, hu⟩ ↦ ?_
    have hU' : IsOpen ((fun w : ℂ ↦ g⁻¹ • w) ⁻¹' U) := hU.preimage (continuous_const_smul g⁻¹)
    obtain ⟨v, hvU', hvD₂⟩ := hD₂_d.inter_open_nonempty _ hU'
      ⟨g • u, by simpa only [mem_preimage, inv_smul_smul] using hu⟩
    exact ⟨g⁻¹ • v, hvU', by simpa only [D₂', mem_preimage, smul_inv_smul] using hvD₂⟩
  set V₀ := W₀ ∩ V₁ ∩ ((fun w : ℂ ↦ g • w) ⁻¹' V₂)
  have hV₀_o : IsOpen V₀ := (hW₀_open.inter hV₁_o).inter (hV₂_o.preimage (continuous_const_smul g))
  have hz₁V₀ : z₁ ∈ V₀ := ⟨⟨hz₁W₀, hz₁V₁⟩, hz₁V₂⟩
  obtain ⟨z₂, hz₂V₀, hz₂D₁, hz₂D₂'⟩ :=
    (hD₁_d.inter_of_isOpen_left hD₂'_d hD₁_o).inter_open_nonempty V₀ hV₀_o ⟨z₁, hz₁V₀⟩
  obtain ⟨da₁, h₁, O₁, hO₁_o, hz₂O₁, hh₁_H, hO₁_sub, hO₁_ev⟩ := hOD₁ z₂ ⟨hz₂V₀.1.2, hz₂D₁⟩
  obtain ⟨da₂, h₂, O₂, hO₂_o, hgz₂O₂, hh₂_H, hO₂_sub, hO₂_ev⟩ := hOD₂ (g • z₂) ⟨hz₂V₀.2, hz₂D₂'⟩
  set O := W₀ ∩ O₁ ∩ ((fun w : ℂ ↦ g • w) ⁻¹' O₂)
  have hO_o : IsOpen O := (hW₀_open.inter hO₁_o).inter (hO₂_o.preimage (continuous_const_smul g))
  have hz₂O : z₂ ∈ O := ⟨⟨hz₂V₀.1.1, hz₂O₁⟩, hgz₂O₂⟩
  have hmatch : ∀ w ∈ O, da₁ = da₂ ∧ h₁ • w = (h₂ * g) • w := by
    intro w ⟨⟨hwW₀, hwO₁⟩, hgwO₂⟩
    obtain ⟨hmw, hval_w⟩ := hS_ev ⟨w, hwW₀.2⟩ (by rw [← hW_eq]; exact hwW₀.1)
    obtain ⟨z₁', hz₁'_eq, ha₁, hb₁, hc₁, hq₁⟩ := hO₁_ev w hwO₁
    obtain ⟨z₂', hz₂'_eq, ha₂, hb₂, hc₂, hq₂⟩ := hO₂_ev (g • w) hgwO₂
    have hsum₁ : stdTriBary 0 z₁'.1 + stdTriBary 1 z₁'.1 + stdTriBary 2 z₁'.1 = 1 :=
      stdTriBary_sum z₁'.1
    have hq_eq : equilateralQuotMk da₁ z₁' = equilateralQuotMk da₂ z₂' :=
      hq₁.symm.trans ((congrArg Subtype.val hval_w).trans hq₂)
    rw [equilateralQuotMk_eq_iff] at hq_eq
    rcases hq_eq with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hprod⟩
    · dsimp only at h0; linarith
    · dsimp only at h0; linarith
    · dsimp only at h0; linarith
    · rcases hs with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
        (dsimp only at h0; linarith)
    · obtain ⟨hda, hz'⟩ := Prod.mk.inj hprod
      refine ⟨hda, ?_⟩
      subst hda
      have hval_z : wedgeToStd (M.faceDegree (M.faceOf da₁)) (h₁ • w) =
          wedgeToStd (M.faceDegree (M.faceOf da₁)) ((h₂ * g) • w) := by
        rw [mul_smul, ← hz₁'_eq, ← hz₂'_eq, hz']
      have hk := hface (M.faceOf da₁)
      exact (stdToWedge_wedgeToStd hk _).symm.trans
        ((congrArg (stdToWedge _) hval_z).trans (stdToWedge_wedgeToStd hk _))
  obtain ⟨rfl, -⟩ := hmatch z₂ hz₂O
  have hmotion : h₁ = h₂ * g :=
    euclideanMotion2D_eq_of_eqOn_open hO_o hz₂O (fun w hw ↦ (hmatch w hw).2)
  have hrot_id : (gauge da₁ * h₂.rot * (ρ j)⁻¹)⁻¹ * (gauge da₁ * h₁.rot * (ρ i)⁻¹) =
      ρ j * g.rot * (ρ i)⁻¹ := by
    rw [hmotion, EuclideanMotion2D.mul_rot]
    simp only [mul_inv_rev, inv_inv]
    calc (ρ j * (h₂.rot⁻¹ * (gauge da₁)⁻¹)) * (gauge da₁ * (h₂.rot * g.rot) * (ρ i)⁻¹)
        = ρ j * g.rot * (ρ i)⁻¹ * (((gauge da₁)⁻¹ * gauge da₁) * (h₂.rot⁻¹ * h₂.rot)) := by ac_rfl
      _ = ρ j * g.rot * (ρ i)⁻¹ := by rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
  rw [← hrot_id]
  exact H.mul_mem (H.inv_mem hh₂_H) hh₁_H

/-! ### Part 2: General Cyclic Holonomy Bounds -/

private theorem neg_one_mem_cyclicCircleSubgroup_of_even {n : ℕ} (hn : Even n) :
    (-1 : Circle) ∈ cyclicCircleSubgroup n := by
  rw [mem_cyclicCircleSubgroup_iff]
  obtain ⟨k, rfl⟩ := hn
  rw [show k + k = 2 * k by omega, pow_mul]
  have hsq : (-1 : Circle) ^ 2 = 1 := Circle.coe_injective (by simp)
  rw [hsq, one_pow]

private theorem exp_neg_two_pi_div_mem_cyclicCircleSubgroup {k n : ℕ} (hk : 0 < k) (hdvd : k ∣ n) :
    Circle.exp (-(2 * Real.pi / (k : ℝ))) ∈ cyclicCircleSubgroup n := by
  have hmem : Circle.exp (2 * Real.pi / (k : ℝ)) ∈ cyclicCircleSubgroup k := by
    simpa only [Int.cast_one, mul_one] using circleExp_mem_cyclicCircleSubgroup 1 hk
  have hinv : Circle.exp (-(2 * Real.pi / (k : ℝ))) ∈ cyclicCircleSubgroup k := by
    rw [Circle.exp_neg]; exact (cyclicCircleSubgroup k).inv_mem hmem
  exact (cyclicCircleSubgroup_le_iff hk).mpr hdvd hinv

/-- **General rotational holonomy bound for regular face maps**: for an `n`-angulation
(`M.IsRegularFaceMap n`) with `n ∣ N` and `N` even, the rotational holonomy group of
`equilateralConeSurface hconn hface` at every smooth basepoint `x₀` is contained in
`cyclicCircleSubgroup N`. -/
theorem equilateralConeSurface_rotHolonomyGroup_le_cyclic_of_isRegularFaceMap {n N : ℕ}
    (hreg : M.IsRegularFaceMap n) (hn : 0 < n) (hdvd : n ∣ N) (heven : Even N)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup N := by
  refine equilateralConeSurface_rotHolonomyGroup_le_of_edge_gauge hconn hface (fun _ ↦ 1)
    (fun _ ↦ by simpa using neg_one_mem_cyclicCircleSubgroup_of_even heven)
    (fun d ↦ ?_) x₀
  rw [(M.isRegularFaceMap_iff n).mp hreg (M.faceOf d)]
  simpa using exp_neg_two_pi_div_mem_cyclicCircleSubgroup hn hdvd

/-- For any triangulation (`M.IsTriangulation`), the rotational holonomy group of
`equilateralConeSurface hconn hface` is contained in `cyclicCircleSubgroup 6`. -/
theorem equilateralConeSurface_rotHolonomyGroup_le_six_of_isTriangulation
    (htri : M.IsTriangulation)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup 6 :=
  equilateralConeSurface_rotHolonomyGroup_le_cyclic_of_isRegularFaceMap hconn hface
    ((M.isRegularFaceMap_iff 3).mpr (M.isTriangulation_iff.mp htri)) (by decide) (by decide)
    ⟨3, rfl⟩ x₀

/-- For any quadrangulation (`M.IsQuadrangulation`), the rotational holonomy group of
`equilateralConeSurface hconn hface` is contained in `cyclicCircleSubgroup 4`. -/
theorem equilateralConeSurface_rotHolonomyGroup_le_four_of_isQuadrangulation
    (hquad : M.IsQuadrangulation)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup 4 :=
  equilateralConeSurface_rotHolonomyGroup_le_cyclic_of_isRegularFaceMap hconn hface
    ((M.isRegularFaceMap_iff 4).mpr (M.isQuadrangulation_iff.mp hquad)) (by decide) (by decide)
    ⟨2, rfl⟩ x₀

/-- For any hexangulation (`M.IsHexangulation`), the rotational holonomy group of
`equilateralConeSurface hconn hface` is contained in `cyclicCircleSubgroup 6`. -/
theorem equilateralConeSurface_rotHolonomyGroup_le_six_of_isHexangulation
    (hhex : M.IsHexangulation)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup 6 :=
  equilateralConeSurface_rotHolonomyGroup_le_cyclic_of_isRegularFaceMap hconn hface
    ((M.isRegularFaceMap_iff 6).mpr (M.isHexangulation_iff.mp hhex)) (by decide) (by decide)
    ⟨3, rfl⟩ x₀

/-! ### Part 3: Small-Holonomy 2-Colorability Characterizations -/

/-- Canonical smooth edge-midpoint `dartMidpoint hconn hface d` in the smooth locus of
`equilateralConeSurface hconn hface`. -/
private def dartMidpoint (d : M.D) :
    @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) :=
  equilateralFlatChartEmbed hconn hface (.edge d) ⟨((1 / 2 : ℝ) : ℂ), half_mem_edgeDiamond hface d⟩

private theorem dartMidpoint_edgeRev (d : M.D) :
    dartMidpoint hconn hface (M.edgeRev d) = dartMidpoint hconn hface d := by
  apply Subtype.ext
  change equilateralEdgeEmbed hconn hface (M.edgeRev d) _ = equilateralEdgeEmbed hconn hface d _
  have h12 : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hev := equilateralEdgeEmbed_eq_edgeRev_eventually hconn hface d
    ⟨((1 / 2 : ℝ) : ℂ), half_mem_edgeDiamond hface d⟩
    (by simpa only [h12] using half_mem_edgeDiamond hface (M.edgeRev d))
  obtain ⟨_, hval⟩ := hev.self_of_nhds
  have hsmul : edgeRevMotion • ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [edgeRevMotion_smul, h12]
  exact (congrArg (equilateralEdgeEmbed hconn hface (M.edgeRev d))
    (Subtype.ext hsmul.symm)).trans hval.symm

/-- The unique `EuclideanMotion2D` relating `equilateralFlatChart i` to `chartAt ℂ p` at a point
`p ∈ (equilateralFlatChart i).source`. -/
private def flatChartToChartAt (i : EquilateralFlatChartIdx M)
    {p : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)}
    (hp : p ∈ (equilateralFlatChart hconn hface i).source) : EuclideanMotion2D :=
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  (equilateralFlatChart_transition_exists hconn hface i (flatChartIdxAt hconn hface p) hp
    (by
      have hch : (@chartAt ℂ _ {q : EquilateralSurface M hconn // q ∉ equilateralConeSet hconn} _
          (equilateralFlatChartedSpace hconn hface) p) =
          equilateralFlatChart hconn hface (flatChartIdxAt hconn hface p) :=
        equilateralFlatChartedSpace_chartAt hconn hface p
      exact hch ▸ mem_chart_source ℂ p)).choose

private theorem flatChartToChartAt_spec (i : EquilateralFlatChartIdx M)
    {p : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)}
    (hp : p ∈ (equilateralFlatChart hconn hface i).source) :
    (@chartAt ℂ _ {q : EquilateralSurface M hconn // q ∉ equilateralConeSet hconn} _
        (equilateralFlatChartedSpace hconn hface) p) =ᶠ[𝓝 p]
      fun w ↦ flatChartToChartAt hconn hface i hp • equilateralFlatChart hconn hface i w := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  have hch : (@chartAt ℂ _ {q : EquilateralSurface M hconn // q ∉ equilateralConeSet hconn} _
      (equilateralFlatChartedSpace hconn hface) p) =
      equilateralFlatChart hconn hface (flatChartIdxAt hconn hface p) :=
    equilateralFlatChartedSpace_chartAt hconn hface p
  rw [hch]
  exact (equilateralFlatChart_transition_exists hconn hface i (flatChartIdxAt hconn hface p) hp
    (hch ▸ mem_chart_source ℂ p)).choose_spec.1

/-- Transport along any path `γ` remaining inside a single flat chart `equilateralFlatChart i`
equals `flatChartToChartAt i hx * (flatChartToChartAt i hy)⁻¹`. -/
private theorem pathTransport_of_mem_flatChart (i : EquilateralFlatChartIdx M)
    {x y : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)}
    (γ : Path x y) (hγ : ∀ t : I, γ t ∈ (equilateralFlatChart hconn hface i).source) :
    let _ := equilateralChartedSpace hconn hface
    have _ := equilateralIsManifold hconn hface
    pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ) =
      flatChartToChartAt hconn hface i (γ.source ▸ hγ 0) *
        (flatChartToChartAt hconn hface i (γ.target ▸ hγ 1))⁻¹ := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  obtain ⟨m, part, b, hb⟩ := exists_adapted_subdivision (X := ℂ) γ
  rw [pathTransport_eq_subdivisionTransport EuclideanMotion2D ℂ γ part b hb,
    subdivisionTransport_def]
  have hb_g : ∀ j : Fin m, ∃ g : EuclideanMotion2D,
      ∀ t ∈ Icc (part.t j.castSucc) (part.t j.succ),
        chartAt ℂ (b j) =ᶠ[𝓝 (γ t)]
          fun w ↦ g • equilateralFlatChart hconn hface i w := fun j ↦ by
    set ia := flatChartIdxAt hconn hface (b j)
    have hch : chartAt ℂ (b j) = equilateralFlatChart hconn hface ia :=
      equilateralFlatChartedSpace_chartAt hconn hface (b j)
    let f : Icc (part.t j.castSucc) (part.t j.succ) → EuclideanMotion2D := fun t ↦
      (equilateralFlatChart_transition_exists hconn hface i ia (hγ t.1) (hch ▸ hb j t.2)).choose
    have hf_spec : ∀ t : Icc (part.t j.castSucc) (part.t j.succ),
        equilateralFlatChart hconn hface ia =ᶠ[𝓝 (γ t.1)]
          fun w ↦ f t • equilateralFlatChart hconn hface i w := fun t ↦
      (equilateralFlatChart_transition_exists hconn hface i ia (hγ t.1)
        (hch ▸ hb j t.2)).choose_spec.1
    have hf_lc : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_exists_open]; intro t₀
      obtain ⟨W, hW_eq, hW_open, ht₀W⟩ := _root_.eventually_nhds_iff.mp (hf_spec t₀)
      refine ⟨(fun t : Icc _ _ ↦ γ t.1) ⁻¹' W,
        hW_open.preimage (γ.continuous.comp continuous_subtype_val), ht₀W, fun t ht ↦ ?_⟩
      exact ((equilateralFlatChart_transition_exists hconn hface i ia (hγ t.1)
        (hch ▸ hb j t.2)).choose_spec.2 (f t₀)
          (Filter.eventuallyEq_of_mem (hW_open.mem_nhds ht) hW_eq)).symm
    let _ : PreconnectedSpace (Icc (part.t j.castSucc) (part.t j.succ)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    refine ⟨f ⟨part.t j.castSucc, le_rfl, part.t_castSucc_le_succ j⟩, fun t ht ↦ ?_⟩
    rw [hch, ← hf_lc.apply_eq_of_preconnectedSpace ⟨t, ht⟩
      ⟨part.t j.castSucc, le_rfl, part.t_castSucc_le_succ j⟩]
    exact hf_spec ⟨t, ht⟩
  choose gb hgb using hb_g
  let u : Fin (m + 2) → EuclideanMotion2D :=
    subdivCenter (flatChartToChartAt hconn hface i (γ.source ▸ hγ 0))
      (flatChartToChartAt hconn hface i (γ.target ▸ hγ 1)) gb
  have hstep : ∀ k : Fin (m + 1),
      chartTransitionAt EuclideanMotion2D ℂ (subdivCenter x y b k.succ)
        (subdivCenter x y b k.castSucc)
        (mem_subdivCenter_right (X := ℂ) γ part b hb k)
        (mem_subdivCenter_left (X := ℂ) γ part b hb k) =
      u k.castSucc * (u k.succ)⁻¹ := by
    intro k
    have hevL : chartAt ℂ (subdivCenter x y b k.castSucc) =ᶠ[𝓝 (γ (part.t k))]
        fun w ↦ u k.castSucc • equilateralFlatChart hconn hface i w := by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · have hs : subdivCenter x y b (0 : Fin (m + 1)).castSucc = x := subdivCenter_zero x y b
        have hu : u (0 : Fin (m + 1)).castSucc =
            flatChartToChartAt hconn hface i (γ.source ▸ hγ 0) := subdivCenter_zero _ _ _
        have ht0 : γ (part.t 0) = x := by rw [part.t_zero, γ.source]
        rw [hs, hu, ht0]; exact flatChartToChartAt_spec hconn hface i (γ.source ▸ hγ 0)
      · have hidx : j.succ.castSucc = j.castSucc.succ := by ext; rfl
        have hsc : subdivCenter x y b j.succ.castSucc = b j := by
          rw [hidx, subdivCenter_succ_castSucc]
        have hu : u j.succ.castSucc = gb j := by rw [hidx]; exact subdivCenter_succ_castSucc _ _ _ j
        rw [hsc, hu]; exact hgb j (part.t j.succ) ⟨part.t_castSucc_le_succ j, le_rfl⟩
    have hevR : chartAt ℂ (subdivCenter x y b k.succ) =ᶠ[𝓝 (γ (part.t k))]
        fun w ↦ u k.succ • equilateralFlatChart hconn hface i w := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have hs : subdivCenter x y b (Fin.last m).succ = y := subdivCenter_last x y b
        have hu : u (Fin.last m).succ = flatChartToChartAt hconn hface i (γ.target ▸ hγ 1) :=
          subdivCenter_last _ _ _
        have htm : γ (part.t (Fin.last m)) = y := by rw [part.t_last, γ.target]
        rw [hs, hu, htm]; exact flatChartToChartAt_spec hconn hface i (γ.target ▸ hγ 1)
      · have hsc : subdivCenter x y b j.castSucc.succ = b j := subdivCenter_succ_castSucc x y b j
        have hu : u j.castSucc.succ = gb j := subdivCenter_succ_castSucc _ _ _ j
        rw [hsc, hu]; exact hgb j (part.t j.castSucc) ⟨le_rfl, part.t_castSucc_le_succ j⟩
    rw [chartTransitionAt_eq_iff]
    filter_upwards [hevL, hevR] with w hwL hwR
    rw [hwL, hwR, mul_smul, inv_smul_smul]
  have htele : ∀ n (hn : n ≤ m + 1),
      (List.ofFn fun j : Fin n ↦ u ⟨j.1, by omega⟩ * (u ⟨j.1 + 1, by omega⟩)⁻¹).prod =
        u 0 * (u ⟨n, by omega⟩)⁻¹ := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil]
      change 1 = u 0 * (u 0)⁻¹; rw [mul_inv_cancel]
    | succ n ih =>
      rw [List.ofFn_succ', List.prod_concat]
      have hpre : (List.ofFn fun j : Fin n ↦
            u ⟨j.castSucc.1, by omega⟩ * (u ⟨j.castSucc.1 + 1, by omega⟩)⁻¹) =
          List.ofFn fun j : Fin n ↦ u ⟨j.1, by omega⟩ * (u ⟨j.1 + 1, by omega⟩)⁻¹ := rfl
      rw [hpre, ih (Nat.le_of_succ_le hn)]
      simp only [Fin.val_last, mul_assoc, inv_mul_cancel_left]
  have hlist : (List.ofFn fun k : Fin (m + 1) ↦
        chartTransitionAt EuclideanMotion2D ℂ (subdivCenter x y b k.succ)
          (subdivCenter x y b k.castSucc)
          (mem_subdivCenter_right (X := ℂ) γ part b hb k)
          (mem_subdivCenter_left (X := ℂ) γ part b hb k)) =
      List.ofFn fun j : Fin (m + 1) ↦ u ⟨j.1, by omega⟩ * (u ⟨j.1 + 1, by omega⟩)⁻¹ :=
    congrArg List.ofFn (funext fun k ↦ hstep k)
  rw [hlist, htele (m + 1) le_rfl]
  have hlast : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
  rw [hlast]; simp only [u, subdivCenter_zero, subdivCenter_last]

/-- Rotational coordinate of the flat edge chart `equilateralFlatChart (.edge d)` relative to
`chartAt ℂ (dartMidpoint d)`. -/
private def edgeMidTwist (d : M.D) : Circle :=
  (flatChartToChartAt hconn hface (.edge d)
    (by rw [equilateralFlatChart_source]; exact ⟨⟨((1 / 2 : ℝ) : ℂ), half_mem_edgeDiamond hface d⟩,
      rfl⟩)).rot

/-- If two flat charts `i, j` satisfy `φ_i =ᶠ[𝓝 p] g • φ_j`, then their transitions to `chartAt ℂ p`
satisfy `flatChartToChartAt i hp_i * g = flatChartToChartAt j hp_j`. -/
private theorem flatChartToChartAt_eq_mul_of_eventuallyEq
    {i j : EquilateralFlatChartIdx M}
    {p₁ p₂ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)}
    (hp_eq : p₁ = p₂)
    (hp₁ : p₁ ∈ (equilateralFlatChart hconn hface i).source)
    (hp₂ : p₂ ∈ (equilateralFlatChart hconn hface j).source)
    {g : EuclideanMotion2D} {w₀ : equilateralFlatChartOpens M j}
    (hw₀ : equilateralFlatChartEmbed hconn hface j w₀ = p₂)
    (hev : ∀ᶠ w : equilateralFlatChartOpens M j in 𝓝 w₀,
      ∃ hm : g • w.1 ∈ equilateralFlatChartOpens M i,
        equilateralChartEmbed hconn hface j.toChartIdx w =
          equilateralChartEmbed hconn hface i.toChartIdx ⟨_, hm⟩) :
    flatChartToChartAt hconn hface i hp₁ * g = flatChartToChartAt hconn hface j hp₂ := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  have hij : equilateralFlatChart hconn hface i =ᶠ[𝓝 p₂]
      fun q ↦ g • equilateralFlatChart hconn hface j q := by
    obtain ⟨S, hS_ev, hS_open, hw₀S⟩ := _root_.eventually_nhds_iff.mp hev
    have him_open : IsOpen (equilateralFlatChartEmbed hconn hface j '' S) :=
      (isOpenEmbedding_equilateralFlatChartEmbed hconn hface j).isOpenMap _ hS_open
    filter_upwards [him_open.mem_nhds ⟨w₀, hw₀S, hw₀⟩] with q hq
    obtain ⟨w, hwS, rfl⟩ := hq
    obtain ⟨hm, hval⟩ := hS_ev w hwS
    have hsub : equilateralFlatChartEmbed hconn hface j w =
        equilateralFlatChartEmbed hconn hface i ⟨_, hm⟩ := Subtype.ext hval
    have hL : equilateralFlatChart hconn hface i (equilateralFlatChartEmbed hconn hface j w) =
        g • w.1 := by rw [hsub, equilateralFlatChart_apply]
    rw [hL, equilateralFlatChart_apply]
  have hspec₁ : chartAt ℂ p₂ =ᶠ[𝓝 p₂]
      fun q ↦ flatChartToChartAt hconn hface i hp₁ • equilateralFlatChart hconn hface i q :=
    hp_eq ▸ flatChartToChartAt_spec hconn hface i hp₁
  have hch_eq : chartAt ℂ p₂ =
      equilateralFlatChart hconn hface (flatChartIdxAt hconn hface p₂) :=
    equilateralFlatChartedSpace_chartAt hconn hface p₂
  exact (equilateralFlatChart_transition_exists hconn hface j (flatChartIdxAt hconn hface p₂)
    hp₂ (hch_eq ▸ mem_chart_source ℂ p₂)).choose_spec.2 _ (by
      filter_upwards [hspec₁, hij] with q hq1 hq2
      have hq1' : equilateralFlatChart hconn hface (flatChartIdxAt hconn hface p₂) q =
          flatChartToChartAt hconn hface i hp₁ • equilateralFlatChart hconn hface i q := by
        rw [← hch_eq]; exact hq1
      rw [hq1', hq2, mul_smul])

private theorem edgeMidTwist_edgeRev (d : M.D) :
    edgeMidTwist hconn hface (M.edgeRev d) = edgeMidTwist hconn hface d * (-1 : Circle) := by
  have hsrc_d : dartMidpoint hconn hface d ∈
      (equilateralFlatChart hconn hface (.edge d)).source := by
    rw [equilateralFlatChart_source]; exact ⟨_, rfl⟩
  have hsrc_r : dartMidpoint hconn hface (M.edgeRev d) ∈
      (equilateralFlatChart hconn hface (.edge (M.edgeRev d))).source := by
    rw [equilateralFlatChart_source]; exact ⟨_, rfl⟩
  have h12 : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hg_eq := flatChartToChartAt_eq_mul_of_eventuallyEq hconn hface
    (dartMidpoint_edgeRev hconn hface d) hsrc_r hsrc_d (w₀ := ⟨((1 / 2 : ℝ) : ℂ),
      half_mem_edgeDiamond hface d⟩) rfl
    (equilateralEdgeEmbed_eq_edgeRev_eventually hconn hface d _
      (by simpa only [h12] using half_mem_edgeDiamond hface (M.edgeRev d)))
  have hrot : edgeMidTwist hconn hface (M.edgeRev d) * (-1 : Circle) =
      edgeMidTwist hconn hface d := by
    have h := congrArg EuclideanMotion2D.rot hg_eq
    rwa [EuclideanMotion2D.mul_rot, edgeRevMotion_rot] at h
  have hneg1_inv : (-1 : Circle)⁻¹ = -1 := Circle.coe_injective (by simp)
  calc edgeMidTwist hconn hface (M.edgeRev d)
      = (edgeMidTwist hconn hface (M.edgeRev d) * (-1 : Circle)) * (-1 : Circle)⁻¹ := by
          rw [mul_inv_cancel_right]
    _ = edgeMidTwist hconn hface d * (-1 : Circle) := by rw [hrot, hneg1_inv]

/-- Explicit path inside `equilateralFlatChart i` joining two points whose complex coordinates
connect by a straight segment inside `equilateralFlatChartOpens M i`. -/
private def flatChartSegment (i : EquilateralFlatChartIdx M) {z₀ z₁ : ℂ}
    (hz₀ : z₀ ∈ equilateralFlatChartOpens M i) (hz₁ : z₁ ∈ equilateralFlatChartOpens M i)
    (hseg : ∀ t : I, (1 - (t : ℝ)) • z₀ + (t : ℝ) • z₁ ∈ equilateralFlatChartOpens M i) :
    Path (equilateralFlatChartEmbed hconn hface i ⟨z₀, hz₀⟩ :
        @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
          (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface))
      (equilateralFlatChartEmbed hconn hface i ⟨z₁, hz₁⟩ :
        @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
          (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) where
  toFun t := equilateralFlatChartEmbed hconn hface i ⟨_, hseg t⟩
  continuous_toFun :=
    (isOpenEmbedding_equilateralFlatChartEmbed hconn hface i).continuous.comp
      (Continuous.subtype_mk (by fun_prop) hseg)
  source' := by congr 1; apply Subtype.ext; simp
  target' := by congr 1; apply Subtype.ext; simp

private theorem flatChartSegment_mem_source (i : EquilateralFlatChartIdx M) {z₀ z₁ : ℂ}
    (hz₀ : z₀ ∈ equilateralFlatChartOpens M i) (hz₁ : z₁ ∈ equilateralFlatChartOpens M i)
    (hseg : ∀ t : I, (1 - (t : ℝ)) • z₀ + (t : ℝ) • z₁ ∈ equilateralFlatChartOpens M i) (t : I) :
    flatChartSegment hconn hface i hz₀ hz₁ hseg t ∈
      (equilateralFlatChart hconn hface i).source := by
  rw [equilateralFlatChart_source]; exact ⟨_, rfl⟩

/-- Explicit path from `dartMidpoint d` to `dartMidpoint (M.facePerm d)` satisfying
`(pathTransport [γ]).rot * edgeMidTwist (M.facePerm d) = exp(2π / k) * edgeMidTwist d`. -/
private theorem exists_path_facePerm_rot (d : M.D) :
    let _ := equilateralChartedSpace hconn hface
    have _ := equilateralIsManifold hconn hface
    ∃ γ : Path (dartMidpoint hconn hface d) (dartMidpoint hconn hface (M.facePerm d)),
      (pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ)).rot *
        edgeMidTwist hconn hface (M.facePerm d) =
      Circle.exp (2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ)) *
        edgeMidTwist hconn hface d := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  set k := M.faceDegree (M.faceOf d); have hk := hface (M.faceOf d)
  have hh := equilateralApothem_pos hk
  set w₀ : ℂ := ((1 : ℂ) + wedgeApex k) / 2
  have hw₀_re : w₀.re = 3 / 4 := by
    simp only [w₀, Complex.div_ofNat_re, Complex.add_re, Complex.one_re, wedgeApex_re]; norm_num
  have hw₀_im : w₀.im = equilateralApothem k / 2 := by
    simp only [w₀, Complex.div_ofNat_im, Complex.add_im, Complex.one_im, wedgeApex_im, zero_add]
  have hw₀_line : w₀.im = 2 * equilateralApothem k * (1 - w₀.re) := by rw [hw₀_re, hw₀_im]; ring
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_spokeDiamond k) w₀ (spokeMidpoint_mem_spokeDiamond hk)
  set ε : ℝ := min (δ / 2) (1 / 8)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hε_le : ε ≤ 1 / 8 := min_le_right _ _
  set wL : ℂ := w₀ - (ε : ℂ); set wR : ℂ := w₀ + (ε : ℂ)
  have hwL_sp : wL ∈ spokeDiamond k := hδ_ball <| by
    rw [Metric.mem_ball, dist_eq_norm, show wL - w₀ = -(ε : ℂ) by ring, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; exact hε_lt_δ
  have hwR_sp : wR ∈ spokeDiamond k := hδ_ball <| by
    rw [Metric.mem_ball, dist_eq_norm, show wR - w₀ = (ε : ℂ) by ring,
      Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; exact hε_lt_δ
  have hwL_lt : wL.im < 2 * equilateralApothem k * (1 - wL.re) := by
    simp only [wL, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith [hw₀_line]
  have hwR_gt : 2 * equilateralApothem k * (1 - wR.re) < wR.im := by
    simp only [wR, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith [hw₀_line]
  have hwL_ed : wL ∈ edgeDiamond M d := by
    have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev d)))
    have hre_pos : 0 < wL.re := by simp [wL, hw₀_re]; linarith
    have hre_lt : wL.re < 1 := by simp [wL, hw₀_re]; linarith
    have him_pos : 0 < wL.im := by simp [wL, hw₀_im]; linarith
    exact ⟨hwL_sp.1.2, hwL_lt, by nlinarith, by nlinarith⟩
  set wR' : ℂ := spokeRotToNext k wR
  have hwR'_ed : wR' ∈ edgeDiamond M (M.facePerm d) := by
    have hfp_k : M.faceDegree (M.faceOf (M.facePerm d)) = k := by rw [M.faceOf_facePerm]
    have hh' := equilateralApothem_pos (hface (M.faceOf (M.edgeRev (M.facePerm d))))
    have hb1 : 0 < stdTriBary 1 (wedgeToStd k wR') := by
      rw [spokeRotToNext_bary1_eq_neg_bary0 hk, (stdTriBary_wedgeToStd k wR).1]
      linarith [(lt_div_iff₀ (mul_pos two_pos hh)).mpr (by linarith :
        (1 - wR.re) * (2 * equilateralApothem k) < wR.im)]
    have hlt1 : wR'.im < 2 * equilateralApothem k * wR'.re := by
      rw [(stdTriBary_wedgeToStd k wR').2.1] at hb1
      linarith [(div_lt_iff₀ (mul_pos two_pos hh)).mp (by linarith :
        wR'.im / (2 * equilateralApothem k) < wR'.re)]
    have hlt2 : wR'.im < 2 * equilateralApothem k * (1 - wR'.re) := hwR_sp.2.2
    have him_pos : 0 < wR'.im := hwR_sp.2.1
    have hre_pos : 0 < wR'.re := by nlinarith
    have hre_lt : wR'.re < 1 := by nlinarith
    change wR'.im < 2 * equilateralApothem (M.faceDegree (M.faceOf (M.facePerm d))) * wR'.re ∧ _
    rw [hfp_k]; exact ⟨hlt1, hlt2, by nlinarith, by nlinarith⟩
  have hedge_seg : ∀ (da : M.D) {a b : ℂ}, a ∈ edgeDiamond M da → b ∈ edgeDiamond M da →
      ∀ t : I, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ edgeDiamond M da := by
    intro da a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hre : ((1 - (t : ℝ)) • a + (t : ℝ) • b).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by
      simp [Complex.real_smul]
    have him : ((1 - (t : ℝ)) • a + (t : ℝ) • b).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by
      simp [Complex.real_smul]
    have hcomb : ∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ < y₁ → x₂ < y₂ →
        (1 - (t : ℝ)) * x₁ + (t : ℝ) * x₂ < (1 - (t : ℝ)) * y₁ + (t : ℝ) * y₂ := by
      intro x₁ y₁ x₂ y₂ h₁ h₂
      rcases eq_or_lt_of_le ht0 with h0 | hpos
      · rw [← h0]; linarith
      · nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre, him]; linarith [hcomb a1 b1]
    · rw [hre, him]; have := hcomb a2 b2; linarith
    · rw [hre, him]; linarith [hcomb a3 b3]
    · rw [hre, him]; have := hcomb a4 b4; linarith
  have hsp_seg : ∀ t : I, (1 - (t : ℝ)) • wL + (t : ℝ) • wR ∈ spokeDiamond k := fun t ↦ by
    apply hδ_ball; rw [Metric.mem_ball, dist_eq_norm]
    have hvec : (1 - (t : ℝ)) • wL + (t : ℝ) • wR - w₀ = ((2 * (t : ℝ) - 1) * ε : ℝ) := by
      simp only [wL, wR, Complex.real_smul]; push_cast; ring
    rw [hvec, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
    have habs : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    nlinarith [hε_lt_δ]
  let SLoc := (equilateralConeSurface hconn hface).SmoothLocus
  let p₁ : SLoc := equilateralFlatChartEmbed hconn hface (.edge d) ⟨wL, hwL_ed⟩
  let p₂ : SLoc := equilateralFlatChartEmbed hconn hface (.spoke d) ⟨wL, hwL_sp⟩
  let p₃ : SLoc := equilateralFlatChartEmbed hconn hface (.spoke d) ⟨wR, hwR_sp⟩
  let p₄ : SLoc := equilateralFlatChartEmbed hconn hface (.edge (M.facePerm d)) ⟨wR', hwR'_ed⟩
  let γ₁ : Path (dartMidpoint hconn hface d) p₁ :=
    flatChartSegment hconn hface (.edge d)
      (half_mem_edgeDiamond hface d) hwL_ed (hedge_seg d (half_mem_edgeDiamond hface d) hwL_ed)
  let γ₂ : Path p₂ p₃ := flatChartSegment hconn hface (.spoke d) hwL_sp hwR_sp hsp_seg
  let γ₃ : Path p₄ (dartMidpoint hconn hface (M.facePerm d)) :=
    flatChartSegment hconn hface (.edge (M.facePerm d))
      hwR'_ed (half_mem_edgeDiamond hface (M.facePerm d))
      (hedge_seg (M.facePerm d) hwR'_ed (half_mem_edgeDiamond hface (M.facePerm d)))
  have hptL : p₁ = p₂ := by
    apply Subtype.ext
    obtain ⟨_, hval⟩ := (spoke_eventually_edge_left hconn hface d ⟨wL, hwL_sp⟩ hwL_lt).self_of_nhds
    exact (congrArg (equilateralEdgeEmbed hconn hface d)
      (Subtype.ext (one_smul (EuclideanMotion2D) wL).symm)).trans hval.symm
  have hptR : p₃ = p₄ := by
    apply Subtype.ext
    obtain ⟨_, hval⟩ := (spoke_eventually_edge_right hconn hface d ⟨wR, hwR_sp⟩ hwR_gt).self_of_nhds
    exact hval.trans (congrArg (equilateralEdgeEmbed hconn hface (M.facePerm d))
      (Subtype.ext (spokeToNextMotion_smul k wR)))
  let γ : Path (dartMidpoint hconn hface d) (dartMidpoint hconn hface (M.facePerm d)) :=
    (γ₁.cast rfl hptL.symm).trans ((γ₂.cast rfl hptR.symm).trans γ₃)
  refine ⟨γ, ?_⟩
  have htr : pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ) =
      pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ₁) *
        (pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ₂) *
          pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ₃)) := by
    have hq : Path.Homotopic.Quotient.mk γ =
        ((Path.Homotopic.Quotient.mk γ₁).cast rfl hptL.symm).trans
          (((Path.Homotopic.Quotient.mk γ₂).cast rfl hptR.symm).trans
            (Path.Homotopic.Quotient.mk γ₃)) := rfl
    rw [hq, pathTransport_trans, pathTransport_trans, pathTransport_cast, pathTransport_cast]
  have hmem₁ : ∀ t : I, γ₁ t ∈ (equilateralFlatChart hconn hface (.edge d)).source :=
    flatChartSegment_mem_source hconn hface (.edge d) _ _ _
  have hmem₂ : ∀ t : I, γ₂ t ∈ (equilateralFlatChart hconn hface (.spoke d)).source :=
    flatChartSegment_mem_source hconn hface (.spoke d) _ _ _
  have hmem₃ : ∀ t : I, γ₃ t ∈ (equilateralFlatChart hconn hface (.edge (M.facePerm d))).source :=
    flatChartSegment_mem_source hconn hface (.edge (M.facePerm d)) _ _ _
  rw [htr, pathTransport_of_mem_flatChart hconn hface (.edge d) γ₁ hmem₁,
    pathTransport_of_mem_flatChart hconn hface (.spoke d) γ₂ hmem₂,
    pathTransport_of_mem_flatChart hconn hface (.edge (M.facePerm d)) γ₃ hmem₃]
  have hmatchL : flatChartToChartAt hconn hface (.edge d) (γ₁.target ▸ hmem₁ 1) =
      flatChartToChartAt hconn hface (.spoke d) (γ₂.source ▸ hmem₂ 0) := by
    simpa only [mul_one] using flatChartToChartAt_eq_mul_of_eventuallyEq hconn hface
      (i := .edge d) (j := .spoke d) hptL
      (γ₁.target ▸ hmem₁ 1) (γ₂.source ▸ hmem₂ 0) (w₀ := ⟨wL, hwL_sp⟩) rfl
      (spoke_eventually_edge_left hconn hface d ⟨wL, hwL_sp⟩ hwL_lt)
  have hmatchR : flatChartToChartAt hconn hface (.edge (M.facePerm d)) (γ₃.source ▸ hmem₃ 0) *
        spokeToNextMotion k =
      flatChartToChartAt hconn hface (.spoke d) (γ₂.target ▸ hmem₂ 1) :=
    flatChartToChartAt_eq_mul_of_eventuallyEq hconn hface
      (i := .edge (M.facePerm d)) (j := .spoke d) hptR.symm
      (γ₃.source ▸ hmem₃ 0) (γ₂.target ▸ hmem₂ 1) (w₀ := ⟨wR, hwR_sp⟩) rfl
      (spoke_eventually_edge_right hconn hface d ⟨wR, hwR_sp⟩ hwR_gt)
  rw [← hmatchL, ← hmatchR]
  simp only [EuclideanMotion2D.mul_rot, EuclideanMotion2D.inv_rot, spokeToNextMotion_rot,
    mul_inv_rev, ← Circle.exp_neg, neg_neg]
  have h0 : (flatChartToChartAt hconn hface (.edge d) (γ₁.source ▸ hmem₁ 0)).rot =
      edgeMidTwist hconn hface d := rfl
  have h1 : (flatChartToChartAt hconn hface (.edge (M.facePerm d)) (γ₃.target ▸ hmem₃ 1)).rot =
      edgeMidTwist hconn hface (M.facePerm d) := rfl
  rw [h0, h1]
  set A := edgeMidTwist hconn hface d
  set B := (flatChartToChartAt hconn hface (.edge d) (γ₁.target ▸ hmem₁ 1)).rot
  set C := (flatChartToChartAt hconn hface (.edge (M.facePerm d)) (γ₃.source ▸ hmem₃ 0)).rot
  set D := edgeMidTwist hconn hface (M.facePerm d)
  set ζ := Circle.exp (2 * Real.pi / (k : ℝ))
  calc A * B⁻¹ * (B * (ζ * C⁻¹) * (C * D⁻¹)) * D
      = ζ * A * ((B⁻¹ * B) * (C⁻¹ * C) * (D⁻¹ * D)) := by ac_rfl
    _ = ζ * A := by
        rw [inv_mul_cancel, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one, mul_one]

/-- Path-independent `m`-th power of the dart transport phase when `rotHolonomyGroup ≤ C_m`. -/
private def dartPhasePow (m : ℕ)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface))
    (d : M.D) : Circle :=
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  let _ : PathConnectedSpace (equilateralConeSurface hconn hface).SmoothLocus :=
    EuclideanConeSurface.instPathConnectedSpaceSmoothLocus _
  ((pathTransport EuclideanMotion2D ℂ
    (Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath x₀ (dartMidpoint hconn hface d)))).rot *
      edgeMidTwist hconn hface d) ^ m

private theorem dartPhasePow_eq_of_path {m : ℕ}
    {x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)}
    (hH : @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup m)
    (d : M.D) (γ : Path x₀ (dartMidpoint hconn hface d)) :
    let _ := equilateralChartedSpace hconn hface
    have _ := equilateralIsManifold hconn hface
    dartPhasePow hconn hface m x₀ d =
      ((pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ)).rot *
        edgeMidTwist hconn hface d) ^ m := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  let _ : PathConnectedSpace (equilateralConeSurface hconn hface).SmoothLocus :=
    EuclideanConeSurface.instPathConnectedSpaceSmoothLocus _
  set q₀ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ (dartMidpoint hconn hface d))
  set q₁ := Path.Homotopic.Quotient.mk γ
  let α : FundamentalGroup (equilateralConeSurface hconn hface).SmoothLocus x₀ :=
    FundamentalGroup.fromPath (q₁.trans q₀.symm)
  have hmem : (equilateralConeSurface hconn hface).rotHolonomyHom x₀ α ∈
      cyclicCircleSubgroup m :=
    hH (((equilateralConeSurface hconn hface).mem_rotHolonomyGroup_iff x₀).mpr ⟨α, rfl⟩)
  rw [mem_cyclicCircleSubgroup_iff, EuclideanConeSurface.rotHolonomyHom_apply,
    EuclideanConeSurface.affineHolonomyHom_apply, holonomyHom_fromPath, pathTransport_trans,
    pathTransport_symm] at hmem
  simp only [EuclideanMotion2D.inv_rot, EuclideanMotion2D.mul_rot, mul_inv_rev, inv_inv] at hmem
  have hmul : (pathTransport EuclideanMotion2D ℂ q₀).rot ^ m =
      (pathTransport EuclideanMotion2D ℂ q₁).rot ^ m := by
    have h1 : ((pathTransport EuclideanMotion2D ℂ q₀).rot *
        (pathTransport EuclideanMotion2D ℂ q₁).rot⁻¹) ^ m = 1 := hmem
    rw [mul_pow, inv_pow, mul_inv_eq_one] at h1; exact h1
  dsimp only [dartPhasePow]; rw [mul_pow, mul_pow, hmul]

private theorem dartPhasePow_edgeRev {m : ℕ}
    {x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)}
    (hH : @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup m)
    (d : M.D) :
    dartPhasePow hconn hface m x₀ (M.edgeRev d) =
      (-1 : Circle) ^ m * dartPhasePow hconn hface m x₀ d := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  let _ : PathConnectedSpace (equilateralConeSurface hconn hface).SmoothLocus :=
    EuclideanConeSurface.instPathConnectedSpaceSmoothLocus _
  let γ : Path x₀ (dartMidpoint hconn hface (M.edgeRev d)) :=
    (PathConnectedSpace.somePath x₀ (dartMidpoint hconn hface d)).cast rfl
      (dartMidpoint_edgeRev hconn hface d)
  rw [dartPhasePow_eq_of_path hconn hface hH (M.edgeRev d) γ]
  have hq : Path.Homotopic.Quotient.mk γ =
      (Path.Homotopic.Quotient.mk
        (PathConnectedSpace.somePath x₀ (dartMidpoint hconn hface d))).cast rfl
        (dartMidpoint_edgeRev hconn hface d) := rfl
  rw [hq, pathTransport_cast, edgeMidTwist_edgeRev]
  dsimp only [dartPhasePow]; rw [← mul_assoc, mul_comm _ (-1 : Circle), mul_pow]

private theorem dartPhasePow_facePerm {m : ℕ}
    {x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)}
    (hH : @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup m)
    (d : M.D) :
    dartPhasePow hconn hface m x₀ (M.facePerm d) =
      Circle.exp (2 * Real.pi / (M.faceDegree (M.faceOf d) : ℝ)) ^ m *
        dartPhasePow hconn hface m x₀ d := by
  let _ := equilateralChartedSpace hconn hface
  have _ := equilateralIsManifold hconn hface
  let _ : PathConnectedSpace (equilateralConeSurface hconn hface).SmoothLocus :=
    EuclideanConeSurface.instPathConnectedSpaceSmoothLocus _
  obtain ⟨η, hη⟩ := exists_path_facePerm_rot hconn hface d
  let γ := (PathConnectedSpace.somePath x₀ (dartMidpoint hconn hface d)).trans η
  rw [dartPhasePow_eq_of_path hconn hface hH (M.facePerm d) γ]
  have hq : Path.Homotopic.Quotient.mk γ =
      (Path.Homotopic.Quotient.mk
        (PathConnectedSpace.somePath x₀ (dartMidpoint hconn hface d))).trans
        (Path.Homotopic.Quotient.mk η) := rfl
  rw [hq, pathTransport_trans, EuclideanMotion2D.mul_rot]
  dsimp only [dartPhasePow]; rw [mul_assoc, hη, mul_left_comm, mul_pow]

private theorem neg_ne_self_circle (u : Circle) : -u ≠ u := fun h ↦ by
  have hc : -(u : ℂ) = (u : ℂ) := by
    simpa only [Circle.coe_neg] using congrArg ((↑) : Circle → ℂ) h
  have h2 : (2 : ℂ) * u = 0 := by linear_combination -hc
  exact Circle.coe_ne_zero u ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

private theorem perm_apply_inv {α : Type*} (τ : Equiv.Perm α) (a : α) : τ (τ⁻¹ a) = a :=
  τ.apply_symm_apply a

private theorem const_on_sameCycle {α β : Type*} {τ : Equiv.Perm α} {f : α → β}
    (hf : ∀ a, f (τ a) = f a) {a b : α} (h : τ.SameCycle a b) : f a = f b := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : (τ ^ ((n : ℤ) + 1)) a = τ ((τ ^ (n : ℤ)) a) := by
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_one_add, Equiv.Perm.mul_apply]
    rw [h1, hf, ih]
  | pred n ih =>
    have h1 : τ ((τ ^ (-(n : ℤ) - 1)) a) = (τ ^ (-(n : ℤ))) a := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
    rw [ih, ← h1, hf]

/-- From a `±1`-valued dart invariant `ψ : M.D → Circle` on a connected map `M`, construct a
Boolean `2`-coloring that flips whenever `ψ` negates. -/
private theorem exists_bool_flip_of_sign_invariant (hconn : M.IsConnected) {f : M.D → Circle}
    (hrev : ∀ d : M.D, f (M.edgeRev d) = f d ∨ f (M.edgeRev d) = -f d)
    (hfp : ∀ d : M.D, f (M.facePerm d) = f d ∨ f (M.facePerm d) = -f d) :
    ∃ (d₀ : M.D), ∀ d : M.D, f d = f d₀ ∨ f d = -f d₀ := by
  have hrot : ∀ a : M.D, f (M.rot a) = f a ∨ f (M.rot a) = -f a := fun a ↦ by
    have h1 := hrev (M.facePerm⁻¹ a); rw [edgeRev_facePerm_inv] at h1
    have h2 := hfp (M.facePerm⁻¹ a); rw [perm_apply_inv] at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (by rw [h1, h2, neg_neg])
    · exact Or.inr (by rw [h1, h2])
    · exact Or.inl (by rw [h1, h2])
  let K : Subgroup (Equiv.Perm M.D) :=
    { carrier := {g : Equiv.Perm M.D | ∀ a : M.D, f (g a) = f a ∨ f (g a) = -f a}
      one_mem' := fun _ ↦ Or.inl rfl
      mul_mem' := fun {g₁ g₂} h₁ h₂ a ↦ by
        rcases h₁ (g₂ a) with ha | ha <;> rcases h₂ a with hb | hb
        · exact Or.inl (ha.trans hb)
        · exact Or.inr (ha.trans hb)
        · exact Or.inr (by rw [Equiv.Perm.mul_apply, ha, hb])
        · exact Or.inl (by rw [Equiv.Perm.mul_apply, ha, hb, neg_neg])
      inv_mem' := fun {g} hg a ↦ by
        rcases hg (g⁻¹ a) with h | h
        · rw [perm_apply_inv] at h; exact Or.inl h.symm
        · rw [perm_apply_inv] at h; exact Or.inr (by rw [h, neg_neg]) }
  have hle : M.monodromyGroup ≤ K := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hrot
    · exact hrev
  refine ⟨(M.isConnected_iff.mp hconn).1.some, fun d ↦ ?_⟩
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq
    (M.isConnected_iff.mp hconn).1.some d
  have hg_eq : (g : Equiv.Perm M.D) (M.isConnected_iff.mp hconn).1.some = d := hg
  rw [← hg_eq]; exact hle g.2 _

private theorem decide_eq_neg_ne [DecidableEq Circle] {u v : Circle}
    (h : u = v ∨ u = -v) : decide (-u = v) ≠ decide (u = v) := by
  rcases h with rfl | rfl
  · rw [decide_eq_true rfl, decide_eq_false (neg_ne_self_circle _)]; decide
  · rw [neg_neg, decide_eq_true rfl, decide_eq_false (neg_ne_self_circle _)]; decide

private theorem neg_one_gauge_mul_eq {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) (u : Circle) :
    (if b₁ then (-1 : Circle) else 1) * u * (if b₂ then (-1 : Circle) else 1)⁻¹ = -u := by
  cases b₁ <;> cases b₂
  · exact (hne rfl).elim
  · exact Circle.coe_injective (by simp)
  · exact Circle.coe_injective (by simp)
  · exact (hne rfl).elim

private theorem bool_coloring_of_sign_invariant (hconn : M.IsConnected)
    {Q : Type*} {proj : M.D → Q} (hsurj : Function.Surjective proj) {f : M.D → Circle}
    (hconst : ∀ d₁ d₂, proj d₁ = proj d₂ → f d₁ = f d₂)
    (hrev : ∀ d, f (M.edgeRev d) = f d ∨ f (M.edgeRev d) = -f d)
    (hfp : ∀ d, f (M.facePerm d) = f d ∨ f (M.facePerm d) = -f d)
    {τ : M.D → M.D} (hflip : ∀ d, f (τ d) = -f d) :
    ∃ c : Q → Bool, ∀ d : M.D, c (proj (τ d)) ≠ c (proj d) := by
  obtain ⟨d₀, hd₀⟩ := exists_bool_flip_of_sign_invariant hconn hrev hfp
  classical
  refine ⟨fun q ↦ decide (f (hsurj q).choose = f d₀), fun d ↦ ?_⟩
  dsimp only
  rw [hconst _ (τ d) (hsurj (proj (τ d))).choose_spec, hconst _ d (hsurj (proj d)).choose_spec,
    hflip d]
  exact decide_eq_neg_ne (hd₀ d)

/-- For a connected hexangulation (`M.IsHexangulation`), the rotational holonomy group of
`equilateralConeSurface hconn hface` is contained in `cyclicCircleSubgroup 3` if and only if `M` is
vertex-bipartite (`M.IsVertexBipartite`). -/
theorem equilateralConeSurface_rotHolonomyGroup_le_three_iff_isVertexBipartite
    (hhex : M.IsHexangulation)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup 3 ↔ M.IsVertexBipartite := by
  constructor
  · intro hH
    have hneg3 : (-1 : Circle) ^ 3 = -1 := Circle.coe_injective (by norm_num)
    have hexp3 : Circle.exp (2 * Real.pi / (6 : ℝ)) ^ 3 = -1 := by
      rw [← Circle.exp_natCast_mul]
      exact Circle.coe_injective (by
        rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one,
          show ((3 : ℕ) : ℝ) * (2 * Real.pi / 6) = Real.pi by push_cast; ring]
        exact Complex.exp_pi_mul_I)
    have hrev : ∀ d : M.D, dartPhasePow hconn hface 3 x₀ (M.edgeRev d) =
        -dartPhasePow hconn hface 3 x₀ d := fun d ↦ by
      rw [dartPhasePow_edgeRev hconn hface hH d, hneg3, neg_one_mul]
    have hfp : ∀ d : M.D, dartPhasePow hconn hface 3 x₀ (M.facePerm d) =
        -dartPhasePow hconn hface 3 x₀ d := fun d ↦ by
      rw [dartPhasePow_facePerm hconn hface hH d, M.isHexangulation_iff.mp hhex (M.faceOf d),
        show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num, hexp3, neg_one_mul]
    have hrot_inv : ∀ d : M.D, dartPhasePow hconn hface 3 x₀ (M.rot d) =
        dartPhasePow hconn hface 3 x₀ d := fun d ↦ by
      have h1 := hrev (M.facePerm⁻¹ d); rw [edgeRev_facePerm_inv] at h1
      have h2 := hfp (M.facePerm⁻¹ d); rw [perm_apply_inv] at h2
      rw [h1, h2]
    exact M.isVertexBipartite_iff.mpr (bool_coloring_of_sign_invariant hconn M.vertexOf_surjective
      (fun _ _ h ↦ const_on_sameCycle hrot_inv (M.vertexOf_eq_vertexOf_iff.mp h))
      (fun a ↦ Or.inr (hrev a)) (fun a ↦ Or.inr (hfp a)) hrev)
  · intro hbipart
    obtain ⟨c, hc⟩ := M.isVertexBipartite_iff.mp hbipart
    refine equilateralConeSurface_rotHolonomyGroup_le_of_edge_gauge hconn hface
      (fun d ↦ if c (M.vertexOf d) then -1 else 1) (fun d ↦ ?_) (fun d ↦ ?_) x₀
    · rw [neg_one_gauge_mul_eq (hc d), neg_neg]; exact (cyclicCircleSubgroup 3).one_mem
    · have hv_fp : M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
        rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
        simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm
      rw [M.isHexangulation_iff.mp hhex (M.faceOf d),
        neg_one_gauge_mul_eq (by rw [hv_fp]; exact hc d)]
      have hneg : (-1 : Circle) = Circle.exp Real.pi := Circle.coe_injective <| by
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      have hcoe : -Circle.exp (-(2 * Real.pi / ((6 : ℕ) : ℝ))) =
          Circle.exp (2 * Real.pi * (1 : ℤ) / 3) := by
        rw [← neg_one_mul, hneg, ← Circle.exp_add]
        congr 1; push_cast; ring
      rw [hcoe]; exact circleExp_mem_cyclicCircleSubgroup 1 (by decide)

/-- For a connected triangulation (`M.IsTriangulation`), the rotational holonomy group of
`equilateralConeSurface hconn hface` is contained in `cyclicCircleSubgroup 3` if and only if `M` is
face-bipartite (`M.IsFaceBipartite`). -/
theorem equilateralConeSurface_rotHolonomyGroup_le_three_iff_isFaceBipartite
    (htri : M.IsTriangulation)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup 3 ↔ M.IsFaceBipartite := by
  constructor
  · intro hH
    have hneg3 : (-1 : Circle) ^ 3 = -1 := Circle.coe_injective (by norm_num)
    have hexp3 : Circle.exp (2 * Real.pi / (3 : ℝ)) ^ 3 = 1 := by
      rw [← Circle.exp_natCast_mul,
        show ((3 : ℕ) : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi by push_cast; ring,
        Circle.exp_two_pi]
    have hrev : ∀ d : M.D, dartPhasePow hconn hface 3 x₀ (M.edgeRev d) =
        -dartPhasePow hconn hface 3 x₀ d := fun d ↦ by
      rw [dartPhasePow_edgeRev hconn hface hH d, hneg3, neg_one_mul]
    have hfp : ∀ d : M.D, dartPhasePow hconn hface 3 x₀ (M.facePerm d) =
        dartPhasePow hconn hface 3 x₀ d := fun d ↦ by
      rw [dartPhasePow_facePerm hconn hface hH d, M.isTriangulation_iff.mp htri (M.faceOf d),
        show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hexp3, one_mul]
    exact M.isFaceBipartite_iff.mpr (bool_coloring_of_sign_invariant hconn M.faceOf_surjective
      (fun _ _ h ↦ const_on_sameCycle hfp (M.faceOf_eq_faceOf_iff.mp h))
      (fun a ↦ Or.inr (hrev a)) (fun a ↦ Or.inl (hfp a)) hrev)
  · intro hbipart
    obtain ⟨c, hc⟩ := M.isFaceBipartite_iff.mp hbipart
    refine equilateralConeSurface_rotHolonomyGroup_le_of_edge_gauge hconn hface
      (fun d ↦ if c (M.faceOf d) then -1 else 1) (fun d ↦ ?_) (fun d ↦ ?_) x₀
    · rw [neg_one_gauge_mul_eq (hc d), neg_neg]; exact (cyclicCircleSubgroup 3).one_mem
    · rw [M.isTriangulation_iff.mp htri (M.faceOf d), M.faceOf_facePerm,
        mul_comm _ (Circle.exp _), mul_inv_cancel_right]
      exact exp_neg_two_pi_div_mem_cyclicCircleSubgroup (by decide) (dvd_refl 3)

/-- For a connected quadrangulation (`M.IsQuadrangulation`), the rotational holonomy group of
`equilateralConeSurface hconn hface` is contained in `cyclicCircleSubgroup 2` if and only if `M` is
alternating-edge-bicolorable (`M.IsAlternatingEdgeBicolorable`). -/
theorem equilateralConeSurface_rotHolonomyGroup_le_two_iff_isAlternatingEdgeBicolorable
    (hquad : M.IsQuadrangulation)
    (x₀ : @EuclideanConeSurface.SmoothLocus _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface)) :
    @EuclideanConeSurface.rotHolonomyGroup _ _ (equilateralChartedSpace hconn hface)
      (equilateralIsManifold hconn hface) (equilateralConeSurface hconn hface) x₀ ≤
      cyclicCircleSubgroup 2 ↔ M.IsAlternatingEdgeBicolorable := by
  constructor
  · intro hH
    have hneg2 : (-1 : Circle) ^ 2 = 1 := Circle.coe_injective (by norm_num)
    have hexp2 : Circle.exp (2 * Real.pi / (4 : ℝ)) ^ 2 = -1 := by
      rw [← Circle.exp_natCast_mul]
      exact Circle.coe_injective (by
        rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one,
          show ((2 : ℕ) : ℝ) * (2 * Real.pi / 4) = Real.pi by push_cast; ring]
        exact Complex.exp_pi_mul_I)
    have hrev : ∀ d : M.D, dartPhasePow hconn hface 2 x₀ (M.edgeRev d) =
        dartPhasePow hconn hface 2 x₀ d := fun d ↦ by
      rw [dartPhasePow_edgeRev hconn hface hH d, hneg2, one_mul]
    have hfp : ∀ d : M.D, dartPhasePow hconn hface 2 x₀ (M.facePerm d) =
        -dartPhasePow hconn hface 2 x₀ d := fun d ↦ by
      rw [dartPhasePow_facePerm hconn hface hH d, M.isQuadrangulation_iff.mp hquad (M.faceOf d),
        show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num, hexp2, neg_one_mul]
    exact M.isAlternatingEdgeBicolorable_iff_faceAlternating.mpr
      (bool_coloring_of_sign_invariant hconn M.edgeOf_surjective
        (fun d₁ d₂ heeq ↦ by
          rcases M.edgeOf_eq_edgeOf_iff.mp heeq with rfl | rfl
          · rfl
          · exact hrev d₂)
        (fun a ↦ Or.inl (hrev a)) (fun a ↦ Or.inr (hfp a)) hfp)
  · intro hbicol
    obtain ⟨c, _, hfp_c⟩ := M.isAlternatingEdgeBicolorable_iff.mp hbicol
    let gauge : M.D → Circle := fun d ↦ if c (M.edgeOf d) then Circle.exp (Real.pi / 2) else 1
    refine equilateralConeSurface_rotHolonomyGroup_le_of_edge_gauge hconn hface gauge
      (fun d ↦ ?_) (fun d ↦ ?_) x₀
    · have hsame : gauge (M.edgeRev d) = gauge d := by simp only [gauge, M.edgeOf_edgeRev]
      rw [hsame, mul_comm (gauge d), mul_assoc, mul_inv_cancel, mul_one]
      exact neg_one_mem_cyclicCircleSubgroup_of_even ⟨1, rfl⟩
    · have hne := hfp_c d
      rw [M.isQuadrangulation_iff.mp hquad (M.faceOf d),
        show (-(2 * Real.pi / ((4 : ℕ) : ℝ))) = -(Real.pi / 2) by push_cast; ring]
      dsimp only [gauge]
      cases h1 : c (M.edgeOf (M.facePerm d)) <;> cases h2 : c (M.edgeOf d)
      · exact (hne (h1.trans h2.symm)).elim
      · have heq : (1 : Circle) * Circle.exp (-(Real.pi / 2)) * (Circle.exp (Real.pi / 2))⁻¹ =
            -1 := by
          rw [one_mul, ← Circle.exp_neg, ← Circle.exp_add,
            show -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi by ring]
          exact Circle.coe_injective (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
        simpa only [Bool.false_eq_true, ↓reduceIte, heq] using
          neg_one_mem_cyclicCircleSubgroup_of_even (n := 2) ⟨1, rfl⟩
      · have heq : Circle.exp (Real.pi / 2) * Circle.exp (-(Real.pi / 2)) * (1 : Circle)⁻¹ = 1 :=
          by rw [inv_one, mul_one, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
        simpa only [Bool.false_eq_true, ↓reduceIte, heq] using (cyclicCircleSubgroup 2).one_mem
      · exact (hne (h1.trans h2.symm)).elim

end EquilateralHolonomy

end TauCeti
