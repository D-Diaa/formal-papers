/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovApprox
public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovObservables

/-!
# Smirnov Boundary Corners and Exterior Jordan Arc Localization

Given a `CardyChart` `S`, this module equips the approximating hexagonal Jordan domains
`S.approxDom δ` with:

1. **Triangle boundary geometry and left-side mark points**
   (`mem_frontier_equilateralTriangle_iff`, `markPt`, `markPt_mem_frontier_equilateralTriangle`,
   and distinctness lemmas) together with Voronoi-cell exterior disjointness
   (`triangularVoronoiCell_disjoint_filledHull_sdiff`), independent of `CardyChart`.
2. **Convex corner & mark boundary edges** (`CardyChart.cornerAt`, `CardyChart.corner0`,
   `CardyChart.corner1`, `CardyChart.corner2`, `CardyChart.markEdge t`) converging to
   `φ⁻¹(0), φ⁻¹(1), φ⁻¹(τ), φ⁻¹(t * τ)` for any parameter `t ∈ [0, 1]`, together with the
   CCW / CW three-arc orientation dichotomy (`CardyChart.eventually_threeArc_dichotomy`) and the
   arbitrary left-side mark index specification (`CardyChart.eventually_idxMark` for `t ∈ (0, 1)`).
3. **Exterior Jordan Arc Localization** (`CardyChart.bdryArc_eventually_near_image`): using the
   exterior four-arc crossing theorem (`jordan_exterior_crossing_inter`) and the unit-circle arc
   characterization (`sphere_arc_of_connected_split`), every discrete boundary arc between
   approximating corner edges localizes uniformly to the corresponding `φ⁻¹`-image of the
   continuum boundary arc.
-/

public section
noncomputable section

namespace PaperLib.Probability

open Complex Metric Set Filter Topology MeasureTheory ProbabilityTheory

private lemma sqrt3_pos_sb : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq_sb : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-! ### Section 1: Equilateral Triangle Frontier, Mark Points, and Exterior Voronoi Geometry -/

/-- A point `w : ℂ` lies on `frontier equilateralTriangle` if and only if it belongs to one of
the three closed sides `[0, 1]`, `[1, τ]`, or `[τ, 0]`. -/
theorem mem_frontier_equilateralTriangle_iff {w : ℂ} :
    w ∈ frontier equilateralTriangle ↔
      w ∈ segment ℝ (0 : ℂ) 1 ∨ w ∈ segment ℝ (1 : ℂ) equilateralTopVertex ∨
      w ∈ segment ℝ equilateralTopVertex (0 : ℂ) := by
  rw [isOpen_equilateralTriangle.frontier_eq, closure_equilateralTriangle, Set.mem_sdiff,
    mem_equilateralTriangle]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
    by_cases him0 : w.im = 0
    · left
      have hre0 : 0 ≤ w.re := by linarith [show w.im / Real.sqrt 3 = 0 by simp [him0]]
      have hre1 : w.re ≤ 1 := by linarith [show w.im / Real.sqrt 3 = 0 by simp [him0]]
      refine ⟨1 - w.re, w.re, by linarith, hre0, by ring, ?_⟩
      apply Complex.ext <;> simp [Complex.real_smul, him0]
    · by_cases hL : w.re - w.im / Real.sqrt 3 = 0
      · right; right
        set t : ℝ := 2 * w.im / Real.sqrt 3
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by
          have hdiv : w.im / Real.sqrt 3 ≤ 1 / 2 := by linarith
          have : 2 * (w.im / Real.sqrt 3) ≤ 1 := by linarith
          simpa [t, mul_div_assoc] using this
        refine ⟨t, 1 - t, ht0, by linarith, by ring, ?_⟩
        have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_sb.ne'
        have hL' : w.re * Real.sqrt 3 = w.im := by
          have := congrArg (· * Real.sqrt 3) hL
          simp only [sub_mul, div_mul_cancel₀ _ hne, zero_mul] at this
          linarith
        apply Complex.ext
        · simp only [Complex.real_smul, smul_zero, add_zero, mul_re, ofReal_re, ofReal_im,
            re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero, t]
          field_simp [hne]; linarith
        · simp only [Complex.real_smul, smul_zero, add_zero, mul_im, ofReal_re, ofReal_im,
            re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero, t]
          field_simp [hne]
      · right; left
        have hR : w.re + w.im / Real.sqrt 3 = 1 := by
          by_contra hne
          exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm him0), lt_of_le_of_ne h2 (Ne.symm hL),
            lt_of_le_of_ne h3 hne⟩
        set t : ℝ := 2 * w.im / Real.sqrt 3
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by
          have hdiv : w.im / Real.sqrt 3 ≤ 1 / 2 := by linarith
          have : 2 * (w.im / Real.sqrt 3) ≤ 1 := by linarith
          simpa [t, mul_div_assoc] using this
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_sb.ne'
        have hR' : w.re * Real.sqrt 3 + w.im = Real.sqrt 3 := by
          have := congrArg (· * Real.sqrt 3) hR
          simp only [add_mul, div_mul_cancel₀ _ hne, one_mul] at this
          exact this
        apply Complex.ext
        · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
            re_equilateralTopVertex, im_equilateralTopVertex, mul_one, zero_mul, sub_zero, t]
          field_simp [hne]; linarith
        · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, one_im,
            re_equilateralTopVertex, im_equilateralTopVertex, mul_zero, zero_mul, add_zero, t]
          field_simp [hne]; ring
  · rintro (⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩)
    · refine ⟨⟨?_, ?_, ?_⟩, fun h ↦ by simp [Complex.real_smul] at h⟩
      · simp [Complex.real_smul]
      · simp [Complex.real_smul, hb]
      · simp [Complex.real_smul]; linarith
    · have hre : (a • (1 : ℂ) + b • equilateralTopVertex).re = a + b / 2 := by
        simp [Complex.real_smul, re_equilateralTopVertex]; ring
      have him : (a • (1 : ℂ) + b • equilateralTopVertex).im = b * Real.sqrt 3 / 2 := by
        simp [Complex.real_smul, im_equilateralTopVertex]; ring
      have hdiv : (a • (1 : ℂ) + b • equilateralTopVertex).im / Real.sqrt 3 = b / 2 := by
        rw [him]; field_simp [sqrt3_pos_sb.ne']
      refine ⟨⟨by rw [him]; positivity, by rw [hre, hdiv]; linarith,
        by rw [hre, hdiv]; linarith⟩, fun h ↦ by rw [hre, hdiv] at h; linarith⟩
    · have hre : (a • equilateralTopVertex + b • (0 : ℂ)).re = a / 2 := by
        simp [Complex.real_smul, re_equilateralTopVertex]; ring
      have him : (a • equilateralTopVertex + b • (0 : ℂ)).im = a * Real.sqrt 3 / 2 := by
        simp [Complex.real_smul, im_equilateralTopVertex]; ring
      have hdiv : (a • equilateralTopVertex + b • (0 : ℂ)).im / Real.sqrt 3 = a / 2 := by
        rw [him]; field_simp [sqrt3_pos_sb.ne']
      refine ⟨⟨by rw [him]; positivity, by rw [hre, hdiv]; linarith,
        by rw [hre, hdiv]; linarith⟩, fun h ↦ by rw [hre, hdiv] at h; linarith⟩

/-- The vertex `0` lies on the frontier of `equilateralTriangle`. -/
theorem zero_mem_frontier_equilateralTriangle : (0 : ℂ) ∈ frontier equilateralTriangle :=
  mem_frontier_equilateralTriangle_iff.mpr (Or.inl (left_mem_segment ℝ _ _))

/-- The vertex `1` lies on the frontier of `equilateralTriangle`. -/
theorem one_mem_frontier_equilateralTriangle : (1 : ℂ) ∈ frontier equilateralTriangle :=
  mem_frontier_equilateralTriangle_iff.mpr (Or.inl (right_mem_segment ℝ _ _))

/-- The top vertex `equilateralTopVertex` lies on the frontier of `equilateralTriangle`. -/
theorem top_mem_frontier_equilateralTriangle :
    equilateralTopVertex ∈ frontier equilateralTriangle :=
  mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inl (right_mem_segment ℝ _ _)))

/-- The top vertex `equilateralTopVertex` is distinct from `0`. -/
theorem top_ne_zero : equilateralTopVertex ≠ (0 : ℂ) := fun h ↦ by
  have := congrArg Complex.im h; rw [im_equilateralTopVertex, zero_im] at this
  linarith [sqrt3_pos_sb]

/-- The top vertex `equilateralTopVertex` is distinct from `1`. -/
theorem top_ne_one : equilateralTopVertex ≠ (1 : ℂ) := fun h ↦ by
  have := congrArg Complex.im h; rw [im_equilateralTopVertex, one_im] at this
  linarith [sqrt3_pos_sb]

/-- Mark point `(t : ℂ) * τ` on the left side `[0, τ]` of `equilateralTriangle`. -/
@[expose] def markPt (t : ℝ) : ℂ := (t : ℂ) * equilateralTopVertex

/-- Unfolding lemma for `markPt`. -/
theorem markPt_def (t : ℝ) : markPt t = (t : ℂ) * equilateralTopVertex := rfl

/-- For `t ∈ [0, 1]`, `markPt t` lies on `frontier equilateralTriangle`. -/
theorem markPt_mem_frontier_equilateralTriangle {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    markPt t ∈ frontier equilateralTriangle := by
  rw [mem_frontier_equilateralTriangle_iff]
  right; right
  refine ⟨t, 1 - t, ht.1, by linarith [ht.2], by ring, ?_⟩
  simp [markPt_def, Complex.real_smul]

/-- For `t ≠ 0`, `markPt t ≠ 0`. -/
theorem markPt_ne_zero {t : ℝ} (ht : t ≠ 0) : markPt t ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) top_ne_zero

/-- For every `t : ℝ`, `markPt t ≠ 1`. -/
theorem markPt_ne_one (t : ℝ) : markPt t ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [markPt_def, mul_im, ofReal_re, ofReal_im, im_equilateralTopVertex,
    re_equilateralTopVertex, zero_mul, add_zero, one_im] at him
  have ht0 : t = 0 := by nlinarith [sqrt3_pos_sb]
  rw [markPt_def, ht0, Complex.ofReal_zero, zero_mul] at h
  exact zero_ne_one h

/-- For `t ≠ 1`, `markPt t ≠ equilateralTopVertex`. -/
theorem markPt_ne_top {t : ℝ} (ht : t ≠ 1) : markPt t ≠ equilateralTopVertex := by
  intro h
  apply ht
  have h1 : (t : ℂ) * equilateralTopVertex = (1 : ℂ) * equilateralTopVertex := by
    simpa [markPt_def] using h
  exact Complex.ofReal_injective (mul_right_cancel₀ top_ne_zero h1)

/-- Two complex-valued functions converging to distinct limits as `δ → 0⁺` are eventually
distinct. -/
theorem eventually_ne_of_tendsto_ne {f g : ℝ → ℂ} {a b : ℂ} (hab : a ≠ b)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) (hg : Tendsto g (𝓝[>] 0) (𝓝 b)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ ≠ g δ := by
  have hd : 0 < dist a b := dist_pos.mpr hab
  filter_upwards [(Metric.tendsto_nhds.mp hf) (dist a b / 2) (half_pos hd),
    (Metric.tendsto_nhds.mp hg) (dist a b / 2) (half_pos hd)] with δ h1 h2 heq
  rw [heq] at h1
  have := dist_triangle a (g δ) b
  rw [dist_comm a (g δ)] at this
  linarith

/-- For any lattice site `u ∉ D`, its unit triangular Voronoi cell is disjoint from the interior
`TauCeti.filledHull (hexCycleCurve D e₀) \ hexCycleCurve D e₀`. -/
theorem triangularVoronoiCell_disjoint_filledHull_sdiff {D : Finset (ℤ × ℤ)}
    (hD : IsHexJordanDomain D) {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {u : ℤ × ℤ} (hu : u ∉ D) {p : ℂ} (hp : p ∈ triangularVoronoiCell 1 u) :
    p ∉ TauCeti.filledHull (hexCycleCurve D e₀) \ hexCycleCurve D e₀ := by
  intro hp_in
  have hJ := isJordanCurve_hexCycleCurve he₀
  obtain ⟨E, _, hEB, _⟩ := hJ.exists_homeomorph_image_sphere
  have hopen : IsOpen (TauCeti.filledHull (hexCycleCurve D e₀) \ hexCycleCurve D e₀) := by
    rw [← hEB]; exact E.isOpenMap _ isOpen_ball
  let f : ℝ → ℂ := fun t ↦ (1 - t) • p + t • triangularEmbed u
  have hf_cont : Continuous f := by fun_prop
  have h0 : f 0 ∈ TauCeti.filledHull (hexCycleCurve D e₀) \ hexCycleCurve D e₀ := by
    simpa [f] using hp_in
  have hnhds : f ⁻¹' (TauCeti.filledHull (hexCycleCurve D e₀) \ hexCycleCurve D e₀) ∈ 𝓝 (0 : ℝ) :=
    hf_cont.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  set t : ℝ := min (r / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) one_pos
  have ht_le1 : t ≤ 1 := min_le_right _ _
  have ht_ball : t ∈ ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hft : f t ∈ TauCeti.filledHull (hexCycleCurve D e₀) := (hr_sub ht_ball).1
  rw [(bdryEdges_single_cycle hD he₀).2.1, Set.mem_iUnion₂] at hft
  obtain ⟨v, hvD, hfv⟩ := hft
  have huv : u ≠ v := fun h ↦ hu (h ▸ hvD)
  exact notMem_triangularVoronoiCell_of_convex_toward_center one_pos huv.symm hp ht_pos ht_le1
    (by simpa [f] using hfv)

/-! ### Section 2: Boundary Corners, Mark Edges, and Orientation Dichotomy -/

namespace CardyChart

variable (S : ProbabilityTheory.CardyChart)

/-- Point on `sphere 0 1` corresponding to `w ∈ closure equilateralTriangle` via `e⁻¹ ∘ φ⁻¹`. -/
@[expose] def spherePt (w : ℂ) : ℂ := S.schoenflies.symm (S.φInv w)

/-- Unfolding lemma for `spherePt`. -/
theorem spherePt_def (w : ℂ) : spherePt S w = S.schoenflies.symm (S.φInv w) := rfl

/-- Applying `S.schoenflies` to `spherePt S w` recovers `S.φInv w`. -/
theorem schoenflies_spherePt (w : ℂ) : S.schoenflies (spherePt S w) = S.φInv w := by
  rw [spherePt_def, Homeomorph.apply_symm_apply]

/-- `spherePt S` maps `frontier equilateralTriangle` into the unit circle `sphere 0 1`. -/
theorem spherePt_mem_sphere {w : ℂ} (hw : w ∈ frontier equilateralTriangle) :
    spherePt S w ∈ sphere (0 : ℂ) 1 := by
  have hfr : S.φInv w ∈ frontier S.Ω := S.φInv_mapsTo_frontier hw
  rw [← S.schoenflies_spec.1] at hfr
  obtain ⟨u, hu, huEq⟩ := hfr
  rw [spherePt_def, ← huEq, Homeomorph.symm_apply_apply]
  exact hu

/-- `circleToTriangle` is a left inverse to `spherePt` on `closure equilateralTriangle`. -/
theorem circleToTriangle_spherePt {w : ℂ} (hw : w ∈ closure equilateralTriangle) :
    S.circleToTriangle (spherePt S w) = w := by
  rw [S.circleToTriangle_def, schoenflies_spherePt, S.φ_φInv hw]

/-- `spherePt` is a left inverse to `circleToTriangle` on `sphere 0 1`. -/
theorem spherePt_circleToTriangle {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    spherePt S (S.circleToTriangle u) = u := by
  rw [spherePt_def, S.circleToTriangle_def,
    S.φInv_φ (S.schoenflies_spec.2.2 ▸ ⟨u, sphere_subset_closedBall hu, rfl⟩),
    Homeomorph.symm_apply_apply]

/-- `spherePt S` is injective on `closure equilateralTriangle`. -/
theorem spherePt_injOn : Set.InjOn (spherePt S) (closure equilateralTriangle) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have := congrArg S.circleToTriangle heq
  rwa [circleToTriangle_spherePt S hw₁, circleToTriangle_spherePt S hw₂] at this

/-- `spherePt S` is continuous on `closure equilateralTriangle`. -/
theorem continuousOn_spherePt : ContinuousOn (spherePt S) (closure equilateralTriangle) :=
  S.schoenflies.symm.continuous.continuousOn.comp S.continuousOn_φInv (mapsTo_univ _ _)

/-- The image of `frontier equilateralTriangle` under `spherePt S` is `sphere 0 1`. -/
theorem spherePt_image_frontier :
    spherePt S '' frontier equilateralTriangle = sphere (0 : ℂ) 1 := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩; exact spherePt_mem_sphere S hw
  · intro hu
    exact ⟨S.circleToTriangle u, S.circleToTriangle_mapsTo hu, spherePt_circleToTriangle S hu⟩

/-- Radial segment in the Schoenflies plane crossing `sphere 0 1` at `u`. -/
@[expose] def radialPt (u : ℂ) (δ t : ℝ) : ℂ :=
  S.schoenflies (((1 - S.innerR δ) + t * (S.innerR δ + 2 * S.bumpR δ)) • u)

/-- Unfolding lemma for `radialPt`. -/
theorem radialPt_def (u : ℂ) (δ t : ℝ) :
    radialPt S u δ t =
      S.schoenflies (((1 - S.innerR δ) + t * (S.innerR δ + 2 * S.bumpR δ)) • u) := rfl

private lemma exists_cornerAt_data {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ e ∈ bdryEdges (S.approxDom δ),
        hexLeft (bdryPrev (S.approxDom δ) e) = hexLeft e ∧
        ∃ q₀, S.schoenflies ((1 - S.innerR δ) • u) ∈ triangularVoronoiCell δ q₀ ∧
          ∃ w : SimpleGraph.triangularLatticeGraph.Walk q₀ (hexLeft e),
            ∀ p ∈ w.support, p ∈ S.approxDom δ ∧
              ∃ t ∈ Icc (0 : ℝ) 1,
                dist ((δ : ℂ) * triangularEmbed p) (radialPt S u δ t) ≤ 7 * δ := by
  filter_upwards [self_mem_nhdsWithin, S.isHexJordanDomain_approxDom, S.bumpR_props.2,
    S.innerR_props.2] with δ hδ hD hb hi
  have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  let γ : ℝ → ℂ := radialPt S u δ
  have hγc : ContinuousOn γ (Icc 0 1) := by
    have hlin : Continuous (fun t : ℝ ↦
        ((1 - S.innerR δ) + t * (S.innerR δ + 2 * S.bumpR δ)) • u) := by fun_prop
    exact (S.schoenflies.continuous.comp hlin).continuousOn
  obtain ⟨q₀, hq₀⟩ :=
    Set.mem_iUnion.mp ((iUnion_triangularVoronoiCell hδ).symm ▸ Set.mem_univ (γ 0))
  obtain ⟨q₁, hq₁⟩ :=
    Set.mem_iUnion.mp ((iUnion_triangularVoronoiCell hδ).symm ▸ Set.mem_univ (γ 1))
  have hγ0_eq : γ 0 = S.schoenflies ((1 - S.innerR δ) • u) := by
    dsimp only [γ, radialPt]; simp
  have hq₀D : q₀ ∈ S.approxDom δ := S.mem_approxDom_of_inner hδ hb.1.le hb.2.1 hi.1 hi.2.1 hi.2.2
    ⟨γ 0, hq₀, (1 - S.innerR δ) • u, by
      rw [mem_closedBall_zero_iff, norm_smul, hun, mul_one,
        Real.norm_of_nonneg (by linarith [hi.2.1])],
      hγ0_eq.symm⟩
  have hq₁_notD : q₁ ∉ S.approxDom δ := by
    intro hq₁D
    have hsub := (S.mem_approxSites_iff hδ hb.1.le hb.2.1).mp
      (S.approxDom_subset_approxSites δ hq₁D)
    obtain ⟨w₁, hw₁, hw₁Eq⟩ := hsub hq₁
    have hw₁_eq : w₁ = (1 + 2 * S.bumpR δ) • u := by
      have hcoef : (1 - S.innerR δ) + 1 * (S.innerR δ + 2 * S.bumpR δ) = 1 + 2 * S.bumpR δ := by
        ring
      have : S.schoenflies w₁ = S.schoenflies ((1 + 2 * S.bumpR δ) • u) := by
        rw [hw₁Eq]; dsimp only [γ, radialPt]; rw [hcoef]
      exact S.schoenflies.injective this
    rw [hw₁_eq, S.bumpedBall_def] at hw₁
    have hpos : 0 < 1 + 2 * S.bumpR δ := by linarith [hb.1]
    have hnorm : ‖(1 + 2 * S.bumpR δ) • u‖ = 1 + 2 * S.bumpR δ := by
      rw [norm_smul, hun, mul_one, Real.norm_of_nonneg hpos.le]
    rcases hw₁ with h0 | hlt
    · have := congrArg norm h0; rw [hnorm, norm_zero] at this; linarith
    · have hdir : (‖(1 + 2 * S.bumpR δ) • u‖⁻¹ : ℝ) • ((1 + 2 * S.bumpR δ) • u) = u := by
        rw [hnorm, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      rw [hdir, hnorm] at hlt
      have hchi := (S.chi_mem_Icc hu).2
      nlinarith [hb.1]
  obtain ⟨e₀, he₀, w₁, hw₁, _⟩ := exists_walk_to_bdry_of_path hδ hγc hq₀D hq₁_notD hq₀ hq₁
  obtain ⟨r, _, he_mem, hconv, w₂, hw₂⟩ := exists_convex_corner_close hD he₀ hδ
  refine ⟨(bdryNext (S.approxDom δ))^[r + 1] e₀, he_mem, hconv, q₀, hγ0_eq ▸ hq₀,
    w₁.append w₂, fun p hp ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hp
  rcases hp with hp1 | hp2
  · obtain ⟨hpD, z, hzp, t, ht, rfl⟩ := hw₁ p hp1
    have hdp : dist ((δ : ℂ) * triangularEmbed p) (γ t) ≤ δ := by
      rw [dist_comm]; exact dist_le_of_mem_triangularVoronoiCell hδ hzp
    exact ⟨hpD, t, ht, hdp.trans (by linarith [hδ.out])⟩
  · have hp2' : p ∈ w₂.support := List.mem_of_mem_tail hp2
    obtain ⟨hpD, hd2⟩ := hw₂ p hp2'
    obtain ⟨_, z₀, hz₀, t₀, ht₀, rfl⟩ := hw₁ (hexLeft e₀) w₁.end_mem_support
    have hd1 : dist ((δ : ℂ) * triangularEmbed (hexLeft e₀)) (γ t₀) ≤ δ := by
      rw [dist_comm]; exact dist_le_of_mem_triangularVoronoiCell hδ hz₀
    exact ⟨hpD, t₀, ht₀, (dist_triangle _ ((δ : ℂ) * triangularEmbed (hexLeft e₀)) _).trans
      (by linarith)⟩

/-- Canonical convex corner boundary edge of `approxDom δ` approximating `e(u)`. -/
def cornerAt (u : ℂ) (δ : ℝ) : HexDirEdge := by
  classical
  exact if h : ∃ e ∈ bdryEdges (S.approxDom δ),
      hexLeft (bdryPrev (S.approxDom δ) e) = hexLeft e ∧
      ∃ q₀, S.schoenflies ((1 - S.innerR δ) • u) ∈ triangularVoronoiCell δ q₀ ∧
        ∃ w : SimpleGraph.triangularLatticeGraph.Walk q₀ (hexLeft e),
          ∀ p ∈ w.support, p ∈ S.approxDom δ ∧
            ∃ t ∈ Icc (0 : ℝ) 1,
              dist ((δ : ℂ) * triangularEmbed p) (radialPt S u δ t) ≤ 7 * δ then
    Classical.choose h
  else
    (((0, 0), false), 0)

/-- Eventually as `δ → 0⁺`, `cornerAt S u δ` is a convex boundary edge of `S.approxDom δ`
connected by a primal walk staying within `7 * δ` of the radial segment `radialPt S u δ`. -/
theorem cornerAt_spec {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      cornerAt S u δ ∈ bdryEdges (S.approxDom δ) ∧
      hexLeft (bdryPrev (S.approxDom δ) (cornerAt S u δ)) = hexLeft (cornerAt S u δ) ∧
      ∃ q₀, S.schoenflies ((1 - S.innerR δ) • u) ∈ triangularVoronoiCell δ q₀ ∧
        ∃ w : SimpleGraph.triangularLatticeGraph.Walk q₀ (hexLeft (cornerAt S u δ)),
          ∀ p ∈ w.support, p ∈ S.approxDom δ ∧
            ∃ t ∈ Icc (0 : ℝ) 1,
              dist ((δ : ℂ) * triangularEmbed p) (radialPt S u δ t) ≤ 7 * δ := by
  filter_upwards [exists_cornerAt_data S hu] with δ h
  have heq : cornerAt S u δ = Classical.choose h := by unfold cornerAt; simp only [h, ↓reduceDIte]
  rw [heq]
  exact Classical.choose_spec h

/-- The scaled left hexagon center of `cornerAt S u δ` converges to `S.schoenflies u` as
`δ → 0⁺`. -/
theorem tendsto_cornerAt {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (cornerAt S u δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (S.schoenflies u)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont :=
    Metric.continuousAt_iff.mp (S.schoenflies.continuous.continuousAt (x := u)) (η / 2)
      (half_pos hη)
  obtain ⟨ρ, hρ, hρ_map⟩ := hcont
  have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hi0 := (Metric.tendsto_nhds.mp S.innerR_props.1) (ρ / 2) (half_pos hρ)
  have hb0 := (Metric.tendsto_nhds.mp S.bumpR_props.1) (ρ / 4) (by positivity)
  filter_upwards [self_mem_nhdsWithin, cornerAt_spec S hu, S.bumpR_props.2, S.innerR_props.2,
    hi0, hb0, Ioo_mem_nhdsGT (div_pos (half_pos hη) (by norm_num : (0 : ℝ) < 7))]
    with δ hδ hspec hb hi hi_sm hb_sm hδ7
  obtain ⟨_, _, q₀, _, w, hw⟩ := hspec
  obtain ⟨_, t, ht, hd⟩ := hw (hexLeft (cornerAt S u δ)) w.end_mem_support
  have hrad_dist : dist (radialPt S u δ t) (S.schoenflies u) < η / 2 := by
    apply hρ_map
    rw [dist_eq_norm, show ((1 - S.innerR δ) + t * (S.innerR δ + 2 * S.bumpR δ)) • u - u =
      ((t * (S.innerR δ + 2 * S.bumpR δ) - S.innerR δ) : ℝ) • u by module,
      norm_smul, hun, mul_one, Real.norm_eq_abs]
    have hi_lt : S.innerR δ < ρ / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hi.1] at hi_sm; exact hi_sm
    have hb_lt : S.bumpR δ < ρ / 4 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hb.1] at hb_sm; exact hb_sm
    rw [abs_lt]
    constructor <;> nlinarith [ht.1, ht.2, hi.1, hb.1]
  calc dist ((δ : ℂ) * triangularEmbed (hexLeft (cornerAt S u δ))) (S.schoenflies u)
      ≤ dist ((δ : ℂ) * triangularEmbed (hexLeft (cornerAt S u δ))) (radialPt S u δ t) +
        dist (radialPt S u δ t) (S.schoenflies u) := dist_triangle _ _ _
    _ < 7 * δ + η / 2 := by linarith
    _ < η := by linarith [hδ7.2]

/-- Boundary corner edge approximating `φ⁻¹(0)`. -/
@[expose] def corner0 (δ : ℝ) : HexDirEdge := cornerAt S (spherePt S 0) δ

/-- Boundary corner edge approximating `φ⁻¹(1)`. -/
@[expose] def corner1 (δ : ℝ) : HexDirEdge := cornerAt S (spherePt S 1) δ

/-- Boundary corner edge approximating `φ⁻¹(equilateralTopVertex)`. -/
@[expose] def corner2 (δ : ℝ) : HexDirEdge := cornerAt S (spherePt S equilateralTopVertex) δ

/-- Boundary edge approximating `φ⁻¹(markPt t)` for a left-side parameter `t : ℝ`. -/
@[expose] def markEdge (t : ℝ) (δ : ℝ) : HexDirEdge := cornerAt S (spherePt S (markPt t)) δ

/-- `corner0 S δ` converges to `S.φInv 0` as `δ → 0⁺`. -/
theorem tendsto_corner0 :
    Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (corner0 S δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (S.φInv 0)) := by
  simpa [corner0, schoenflies_spherePt] using tendsto_cornerAt S
    (spherePt_mem_sphere S zero_mem_frontier_equilateralTriangle)

/-- `corner1 S δ` converges to `S.φInv 1` as `δ → 0⁺`. -/
theorem tendsto_corner1 :
    Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (corner1 S δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (S.φInv 1)) := by
  simpa [corner1, schoenflies_spherePt] using tendsto_cornerAt S
    (spherePt_mem_sphere S one_mem_frontier_equilateralTriangle)

/-- `corner2 S δ` converges to `S.φInv equilateralTopVertex` as `δ → 0⁺`. -/
theorem tendsto_corner2 :
    Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (corner2 S δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (S.φInv equilateralTopVertex)) := by
  simpa [corner2, schoenflies_spherePt] using tendsto_cornerAt S
    (spherePt_mem_sphere S top_mem_frontier_equilateralTriangle)

/-- For any `t ∈ [0, 1]`, `markEdge S t δ` converges to `S.φInv (markPt t)` as `δ → 0⁺`. -/
theorem tendsto_markEdge {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (markEdge S t δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (S.φInv (markPt t))) := by
  simpa [markEdge, schoenflies_spherePt] using tendsto_cornerAt S
    (spherePt_mem_sphere S (markPt_mem_frontier_equilateralTriangle ht))

/-- Boundary cycle index of `e` starting from `e₀` in `approxDom δ`. -/
def cornerIdx (e₀ e : HexDirEdge) (δ : ℝ) : ℕ := by
  classical
  exact if h : ∃ k < bdryOrbitLen (S.approxDom δ) e₀,
      (bdryNext (S.approxDom δ))^[k] e₀ = e then
    Classical.choose h
  else 0

/-- Cycle index of `corner1 S δ` starting from `corner0 S δ`. -/
@[expose] def idx1 (δ : ℝ) : ℕ := cornerIdx S (corner0 S δ) (corner1 S δ) δ

/-- Cycle index of `corner2 S δ` starting from `corner0 S δ`. -/
@[expose] def idx2 (δ : ℝ) : ℕ := cornerIdx S (corner0 S δ) (corner2 S δ) δ

/-- Cycle index of `markEdge S t δ` starting from `corner0 S δ`. -/
@[expose] def idxMark (t : ℝ) (δ : ℝ) : ℕ := cornerIdx S (corner0 S δ) (markEdge S t δ) δ

/-- On any hexagonal Jordan domain `S.approxDom δ`, `cornerIdx S e₀ e δ` is strictly smaller than
the boundary orbit length and shifts `e₀` to `e`. -/
theorem cornerIdx_spec {δ : ℝ} (hD : IsHexJordanDomain (S.approxDom δ))
    {e₀ e : HexDirEdge} (he₀ : e₀ ∈ bdryEdges (S.approxDom δ))
    (he : e ∈ bdryEdges (S.approxDom δ)) :
    cornerIdx S e₀ e δ < bdryOrbitLen (S.approxDom δ) e₀ ∧
      (bdryNext (S.approxDom δ))^[cornerIdx S e₀ e δ] e₀ = e := by
  have hex := (bdryEdges_single_cycle hD he₀).1 e he
  have hEq : cornerIdx S e₀ e δ = Classical.choose hex := by
    unfold cornerIdx; simp only [hex, ↓reduceDIte]
  rw [hEq]
  exact Classical.choose_spec hex

private lemma corner_prev_of_convex {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) {k : ℕ} (hk : 0 < k)
    (hconv : hexLeft (bdryPrev D ((bdryNext D)^[k] e₀)) = hexLeft ((bdryNext D)^[k] e₀)) :
    hexLeft ((bdryNext D)^[k - 1] e₀) = hexLeft ((bdryNext D)^[k] e₀) := by
  have hprev : bdryPrev D ((bdryNext D)^[k] e₀) = (bdryNext D)^[k - 1] e₀ := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply']
    exact bdryPrev_bdryNext (bdryNext_iterate_mem he₀ (k - 1))
  rwa [hprev] at hconv

private lemma corner0_prev_of_convex {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (hconv : hexLeft (bdryPrev D e₀) = hexLeft e₀) :
    hexLeft ((bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀) = hexLeft e₀ := by
  have hN := (bdryOrbitLen_spec he₀).1
  have hret := (bdryOrbitLen_spec he₀).2.1
  have hprev : bdryPrev D e₀ = (bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀ := by
    conv_lhs => rw [← hret, show bdryOrbitLen D e₀ = (bdryOrbitLen D e₀ - 1) + 1 by omega,
      Function.iterate_succ_apply']
    exact bdryPrev_bdryNext (bdryNext_iterate_mem he₀ (bdryOrbitLen D e₀ - 1))
  rwa [hprev] at hconv

/-- **Three-Arc Orientation Dichotomy**: eventually `corner0, corner1, corner2` are distinct
convex boundary edges of `approxDom δ`, yielding either the CCW configuration
`IsThreeArcCorners (approxDom δ) (corner0 S δ) (idx1 S δ) (idx2 S δ)` or the CW configuration
`IsThreeArcCorners (approxDom δ) (corner0 S δ) (idx2 S δ) (idx1 S δ)`. -/
theorem eventually_threeArc_dichotomy :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsHexJordanDomain (S.approxDom δ) ∧
      corner0 S δ ∈ bdryEdges (S.approxDom δ) ∧
      corner1 S δ ∈ bdryEdges (S.approxDom δ) ∧
      corner2 S δ ∈ bdryEdges (S.approxDom δ) ∧
      0 < idx1 S δ ∧ idx1 S δ < bdryOrbitLen (S.approxDom δ) (corner0 S δ) ∧
      0 < idx2 S δ ∧ idx2 S δ < bdryOrbitLen (S.approxDom δ) (corner0 S δ) ∧
      idx1 S δ ≠ idx2 S δ ∧
      (bdryNext (S.approxDom δ))^[idx1 S δ] (corner0 S δ) = corner1 S δ ∧
      (bdryNext (S.approxDom δ))^[idx2 S δ] (corner0 S δ) = corner2 S δ ∧
      (idx1 S δ < idx2 S δ →
        IsThreeArcCorners (S.approxDom δ) (corner0 S δ) (idx1 S δ) (idx2 S δ)) ∧
      (idx2 S δ < idx1 S δ →
        IsThreeArcCorners (S.approxDom δ) (corner0 S δ) (idx2 S δ) (idx1 S δ)) := by
  have hφ_inj : ∀ {w₁ w₂ : ℂ}, w₁ ∈ closure equilateralTriangle →
      w₂ ∈ closure equilateralTriangle → w₁ ≠ w₂ → S.φInv w₁ ≠ S.φInv w₂ :=
    fun hw₁ hw₂ hne heq ↦ hne (by simpa [S.φ_φInv hw₁, S.φ_φInv hw₂] using congrArg S.φ heq)
  have h01 : S.φInv 0 ≠ S.φInv 1 :=
    hφ_inj (frontier_subset_closure zero_mem_frontier_equilateralTriangle)
      (frontier_subset_closure one_mem_frontier_equilateralTriangle) zero_ne_one
  have h02 : S.φInv 0 ≠ S.φInv equilateralTopVertex :=
    hφ_inj (frontier_subset_closure zero_mem_frontier_equilateralTriangle)
      (frontier_subset_closure top_mem_frontier_equilateralTriangle) top_ne_zero.symm
  have h12 : S.φInv 1 ≠ S.φInv equilateralTopVertex :=
    hφ_inj (frontier_subset_closure one_mem_frontier_equilateralTriangle)
      (frontier_subset_closure top_mem_frontier_equilateralTriangle) top_ne_one.symm
  filter_upwards [S.isHexJordanDomain_approxDom,
    cornerAt_spec S (spherePt_mem_sphere S zero_mem_frontier_equilateralTriangle),
    cornerAt_spec S (spherePt_mem_sphere S one_mem_frontier_equilateralTriangle),
    cornerAt_spec S (spherePt_mem_sphere S top_mem_frontier_equilateralTriangle),
    eventually_ne_of_tendsto_ne h01 (tendsto_corner0 S) (tendsto_corner1 S),
    eventually_ne_of_tendsto_ne h02 (tendsto_corner0 S) (tendsto_corner2 S),
    eventually_ne_of_tendsto_ne h12 (tendsto_corner1 S) (tendsto_corner2 S)]
    with δ hD h0 h1 h2 hne01 hne02 hne12
  have h0' : corner0 S δ ∈ bdryEdges (S.approxDom δ) := h0.1
  have h1' : corner1 S δ ∈ bdryEdges (S.approxDom δ) := h1.1
  have h2' : corner2 S δ ∈ bdryEdges (S.approxDom δ) := h2.1
  have ⟨hi1_lt, hi1_eq⟩ := cornerIdx_spec S hD h0' h1'
  have ⟨hi2_lt, hi2_eq⟩ := cornerIdx_spec S hD h0' h2'
  change idx1 S δ < bdryOrbitLen (S.approxDom δ) (corner0 S δ) at hi1_lt
  change (bdryNext (S.approxDom δ))^[idx1 S δ] (corner0 S δ) = corner1 S δ at hi1_eq
  change idx2 S δ < bdryOrbitLen (S.approxDom δ) (corner0 S δ) at hi2_lt
  change (bdryNext (S.approxDom δ))^[idx2 S δ] (corner0 S δ) = corner2 S δ at hi2_eq
  have hi1_pos : 0 < idx1 S δ := Nat.pos_of_ne_zero fun hz ↦ hne01 (by
    have : corner0 S δ = corner1 S δ := by simpa [hz] using hi1_eq
    rw [this])
  have hi2_pos : 0 < idx2 S δ := Nat.pos_of_ne_zero fun hz ↦ hne02 (by
    have : corner0 S δ = corner2 S δ := by simpa [hz] using hi2_eq
    rw [this])
  have hi12_ne : idx1 S δ ≠ idx2 S δ := fun heq ↦ hne12 (by
    have : corner1 S δ = corner2 S δ := by rw [← hi1_eq, ← hi2_eq, heq]
    rw [this])
  have hc0 := corner0_prev_of_convex h0' h0.2.1
  have hc1 := corner_prev_of_convex h0' hi1_pos (by rw [hi1_eq]; exact h1.2.1)
  have hc2 := corner_prev_of_convex h0' hi2_pos (by rw [hi2_eq]; exact h2.2.1)
  exact ⟨hD, h0', h1', h2', hi1_pos, hi1_lt, hi2_pos, hi2_lt, hi12_ne,
    hi1_eq, hi2_eq, fun hlt ↦ ⟨hi1_pos, hlt, hi2_lt, hc0, hc1, hc2⟩,
    fun hlt ↦ ⟨hi2_pos, hlt, hi1_lt, hc0, hc2, hc1⟩⟩

/-- For any interior left-side parameter `t ∈ (0, 1)`, eventually `markEdge S t δ` is a boundary
edge of `approxDom δ` whose cycle index `idxMark S t δ` is strictly positive, strictly less than
the boundary orbit length, distinct from `idx1 S δ` and `idx2 S δ`, and shifts `corner0 S δ` to
`markEdge S t δ`. -/
theorem eventually_idxMark {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      markEdge S t δ ∈ bdryEdges (S.approxDom δ) ∧
      0 < idxMark S t δ ∧
      idxMark S t δ < bdryOrbitLen (S.approxDom δ) (corner0 S δ) ∧
      idxMark S t δ ≠ idx1 S δ ∧
      idxMark S t δ ≠ idx2 S δ ∧
      (bdryNext (S.approxDom δ))^[idxMark S t δ] (corner0 S δ) = markEdge S t δ := by
  have ht_cl : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have hφ_inj : ∀ {w₁ w₂ : ℂ}, w₁ ∈ closure equilateralTriangle →
      w₂ ∈ closure equilateralTriangle → w₁ ≠ w₂ → S.φInv w₁ ≠ S.φInv w₂ :=
    fun hw₁ hw₂ hne heq ↦ hne (by simpa [S.φ_φInv hw₁, S.φ_φInv hw₂] using congrArg S.φ heq)
  have h0m : S.φInv 0 ≠ S.φInv (markPt t) :=
    hφ_inj (frontier_subset_closure zero_mem_frontier_equilateralTriangle)
      (frontier_subset_closure (markPt_mem_frontier_equilateralTriangle ht_cl))
      (markPt_ne_zero ht.1.ne').symm
  have hm1 : S.φInv (markPt t) ≠ S.φInv 1 :=
    hφ_inj (frontier_subset_closure (markPt_mem_frontier_equilateralTriangle ht_cl))
      (frontier_subset_closure one_mem_frontier_equilateralTriangle) (markPt_ne_one t)
  have hm2 : S.φInv (markPt t) ≠ S.φInv equilateralTopVertex :=
    hφ_inj (frontier_subset_closure (markPt_mem_frontier_equilateralTriangle ht_cl))
      (frontier_subset_closure top_mem_frontier_equilateralTriangle) (markPt_ne_top ht.2.ne)
  filter_upwards [eventually_threeArc_dichotomy S,
    cornerAt_spec S (spherePt_mem_sphere S (markPt_mem_frontier_equilateralTriangle ht_cl)),
    eventually_ne_of_tendsto_ne h0m (tendsto_corner0 S) (tendsto_markEdge S ht_cl),
    eventually_ne_of_tendsto_ne hm1 (tendsto_markEdge S ht_cl) (tendsto_corner1 S),
    eventually_ne_of_tendsto_ne hm2 (tendsto_markEdge S ht_cl) (tendsto_corner2 S)]
    with δ hd hm hne0m hnem1 hnem2
  have hm' : markEdge S t δ ∈ bdryEdges (S.approxDom δ) := hm.1
  have ⟨him_lt, him_eq⟩ := cornerIdx_spec S hd.1 hd.2.1 hm'
  change idxMark S t δ < bdryOrbitLen (S.approxDom δ) (corner0 S δ) at him_lt
  change (bdryNext (S.approxDom δ))^[idxMark S t δ] (corner0 S δ) = markEdge S t δ at him_eq
  have him_pos : 0 < idxMark S t δ := Nat.pos_of_ne_zero fun hz ↦ hne0m (by
    have : corner0 S δ = markEdge S t δ := by simpa [hz] using him_eq
    rw [this])
  have him_ne1 : idxMark S t δ ≠ idx1 S δ := fun heq ↦ hnem1 (by
    have : markEdge S t δ = corner1 S δ := by
      rw [← him_eq, heq, hd.2.2.2.2.2.2.2.2.2.1]
    rw [this])
  have him_ne2 : idxMark S t δ ≠ idx2 S δ := fun heq ↦ hnem2 (by
    have : markEdge S t δ = corner2 S δ := by
      rw [← him_eq, heq, hd.2.2.2.2.2.2.2.2.2.2.1]
    rw [this])
  exact ⟨hm', him_pos, him_lt, him_ne1, him_ne2, him_eq⟩

/-! ### Section 3: Exterior Jordan Arc Localization -/

/-- Any point outside the bumped continuum domain lies outside the scaled filled hull of
`S.approxDom δ`. -/
theorem notMem_filledHull_of_notMem_bumpedDom {δ : ℝ} (hδ : 0 < δ)
    (hb0 : 0 ≤ S.bumpR δ) (hb1 : S.bumpR δ ≤ 1 / 4)
    (hD : IsHexJordanDomain (S.approxDom δ)) {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges (S.approxDom δ)) {z : ℂ} (hz : z ∉ S.bumpedDom (S.bumpR δ)) :
    ((δ : ℂ)⁻¹ * z) ∉ TauCeti.filledHull (hexCycleCurve (S.approxDom δ) e₀) := by
  intro hmem
  rw [(bdryEdges_single_cycle hD he₀).2.1, Set.mem_iUnion₂] at hmem
  obtain ⟨v, hvD, hvz⟩ := hmem
  have hv_sub := (S.mem_approxSites_iff hδ hb0 hb1).mp (S.approxDom_subset_approxSites δ hvD)
  have hzv : z ∈ triangularVoronoiCell δ v :=
    (mem_triangularVoronoiCell_scale_iff hδ).mpr
      (by simpa [Complex.real_smul, Complex.ofReal_inv] using hvz)
  exact hz (hv_sub hzv)

private def concat2 (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

private lemma continuousOn_concat2 {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hjoin : f 1 = g 0) :
    ContinuousOn (concat2 f g) (Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ f (2 * t)) (Icc 0 (1 / 2)) :=
    hf.comp (continuous_const.mul continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : ContinuousOn (fun t : ℝ ↦ g (2 * t - 1)) (Icc (1 / 2) 1) :=
    hg.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq1 : EqOn (concat2 f g) (fun t ↦ f (2 * t)) (Icc 0 (1 / 2)) := fun t ht ↦ by
    simp only [concat2, ht.2, ↓reduceIte]
  have heq2 : EqOn (concat2 f g) (fun t ↦ g (2 * t - 1)) (Icc (1 / 2) 1) := fun t ht ↦ by
    unfold concat2
    by_cases h : t ≤ 1 / 2
    · have ht' : t = 1 / 2 := le_antisymm h ht.1
      simp only [ht', le_refl, ↓reduceIte]
      norm_num; exact hjoin
    · simp only [h, ↓reduceIte]
  have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
    ext t; simp only [mem_Icc, mem_union]; constructor <;> intro h
    · by_cases ht : t ≤ 1 / 2
      · exact Or.inl ⟨h.1, ht⟩
      · exact Or.inr ⟨by linarith, h.2⟩
    · rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
  rw [hcov]
  exact (h1.congr heq1).union_of_isClosed (h2.congr heq2) isClosed_Icc isClosed_Icc

private lemma concat2_zero (f g : ℝ → ℂ) : concat2 f g 0 = f 0 := by
  simp [concat2]

private lemma concat2_one (f g : ℝ → ℂ) : concat2 f g 1 = g 1 := by
  simp only [concat2, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
  norm_num

private lemma unit_exp_arcsin_of_dist_lt_half {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    (hd : dist w 1 < 1 / 2) : Complex.exp ((Real.arcsin w.im : ℂ) * I) = w := by
  have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hn, one_pow, Complex.normSq_apply] at this; linarith
  have hre_pos : 0 < w.re := by
    have h1 : 1 - w.re ≤ |w.re - 1| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : |w.re - 1| ≤ ‖w - 1‖ := by simpa using Complex.abs_re_le_norm (w - 1)
    rw [dist_eq_norm] at hd; linarith
  have him_abs : |w.im| ≤ 1 := by
    have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    linarith
  have him_Icc : w.im ∈ Icc (-1 : ℝ) 1 := abs_le.mp him_abs
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin,
      show 1 - w.im ^ 2 = w.re ^ 2 by linarith, Real.sqrt_sq hre_pos.le]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin him_Icc.1 him_Icc.2]

private lemma disjoint_sphereClosedArc_pos_dist {ua : ℂ} (hua : ua ∈ sphere (0 : ℂ) 1)
    {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ≤ b₁) (h12 : b₁ < a₂) (h2 : a₂ ≤ b₂)
    (h21 : b₂ < a₁ + 2 * Real.pi) :
    ∃ d > 0, ∀ z₁ ∈ sphereClosedArc ua a₁ b₁, ∀ z₂ ∈ sphereClosedArc ua a₂ b₂, d ≤ dist z₁ z₂ := by
  have hua_ne : ua ≠ 0 := fun h ↦ by simp [h] at hua
  have hcont : Continuous (fun t : ℝ ↦ ua * Complex.exp ((t : ℂ) * I)) := by fun_prop
  have hK₁ : IsCompact (sphereClosedArc ua a₁ b₁) := isCompact_Icc.image hcont
  have hK₂ : IsCompact (sphereClosedArc ua a₂ b₂) := isCompact_Icc.image hcont
  have hne₁ : (sphereClosedArc ua a₁ b₁).Nonempty := ⟨_, ⟨a₁, ⟨le_rfl, h1⟩, rfl⟩⟩
  have hne₂ : (sphereClosedArc ua a₂ b₂).Nonempty := ⟨_, ⟨a₂, ⟨le_rfl, h2⟩, rfl⟩⟩
  have hdisj : Disjoint (sphereClosedArc ua a₁ b₁) (sphereClosedArc ua a₂ b₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hexp : Complex.exp (((t₁ - a₁ : ℝ) : ℂ) * I) = Complex.exp (((t₂ - a₁ : ℝ) : ℂ) * I) := by
      have h0 := mul_left_cancel₀ hua_ne heq
      push_cast; rw [sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, h0]
    have ht_eq := exp_angle_injOn_Ico
      ⟨by linarith [ht₁.1], by linarith [ht₁.2, h12, h2, h21]⟩
      ⟨by linarith [ht₂.1, h1, h12], by linarith [ht₂.2, h21]⟩ hexp
    linarith [ht₁.2, ht₂.1, h12]
  have hKprod : IsCompact (sphereClosedArc ua a₁ b₁ ×ˢ sphereClosedArc ua a₂ b₂) := hK₁.prod hK₂
  obtain ⟨⟨z₁, z₂⟩, hz, hmin⟩ := hKprod.exists_isMinOn (hne₁.prod hne₂) continuous_dist.continuousOn
  refine ⟨dist z₁ z₂, dist_pos.mpr fun h ↦ Set.disjoint_left.mp hdisj hz.1 (h ▸ hz.2),
    fun w₁ hw₁ w₂ hw₂ ↦ hmin (Set.mk_mem_prod hw₁ hw₂)⟩

private lemma exists_exterior_ray_from_bdryEdge {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsHexJordanDomain (S.approxDom δ) ∧
      0 < S.bumpR δ ∧ S.bumpR δ ≤ 1 / 4 ∧
      ∀ {e₀ e : HexDirEdge}, e₀ ∈ bdryEdges (S.approxDom δ) → e ∈ bdryEdges (S.approxDom δ) →
        ∃ u_out ∈ sphere (0 : ℂ) 1,
          dist u_out ((‖S.schoenflies.symm ((δ : ℂ) * triangularEmbed (hexLeft e))‖⁻¹ : ℝ) •
            S.schoenflies.symm ((δ : ℂ) * triangularEmbed (hexLeft e))) < η ∧
          ∃ ρ : ℝ → ℂ, ContinuousOn ρ (Icc 0 1) ∧
            ρ 0 = hexMidpoint e ∧
            ρ 1 = (δ : ℂ)⁻¹ * S.schoenflies ((2 : ℝ) • u_out) ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
              ρ t ∉ TauCeti.filledHull (hexCycleCurve (S.approxDom δ) e₀) \
                hexCycleCurve (S.approxDom δ) e₀) ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
              S.schoenflies.symm ((δ : ℂ) * ρ t) ≠ 0 ∧
              dist ((‖S.schoenflies.symm ((δ : ℂ) * ρ t)‖⁻¹ : ℝ) •
                S.schoenflies.symm ((δ : ℂ) * ρ t)) u_out < η) := by
  let A : Set ℂ := {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}
  have hAcpt : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun w hw ↦ mem_closedBall_zero_iff.mpr hw.2
  let K : Set ℂ := S.schoenflies '' A
  have hKcpt : IsCompact K := hAcpt.image S.schoenflies.continuous
  let dir : ℂ → ℂ := fun z ↦
    (‖S.schoenflies.symm z‖⁻¹ : ℝ) • S.schoenflies.symm z
  have hdir_cont : ContinuousOn dir K := by
    refine ((continuous_norm.comp S.schoenflies.symm.continuous).continuousOn.inv₀
      ?_).smul S.schoenflies.symm.continuous.continuousOn
    rintro z ⟨w, hw, rfl⟩
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    linarith [hw.1]
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hKcpt.uniformContinuousOn_of_continuous hdir_cont) η hη
  have hK2 : IsCompact (S.schoenflies '' closedBall (0 : ℂ) (7 / 4)) :=
    (isCompact_closedBall (0 : ℂ) (7 / 4)).image S.schoenflies.continuous
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hK2.uniformContinuousOn_of_continuous S.schoenflies.symm.continuous.continuousOn)
    (1 / 4) (by norm_num)
  have hU_open : IsOpen (S.schoenflies '' ball (0 : ℂ) (7 / 4)) :=
    S.schoenflies.isOpenMap _ isOpen_ball
  have hK15 : IsCompact (S.schoenflies '' closedBall (0 : ℂ) (3 / 2)) :=
    (isCompact_closedBall (0 : ℂ) (3 / 2)).image S.schoenflies.continuous
  have hgap_ne : (S.schoenflies '' closedBall (0 : ℂ) (3 / 2)).Nonempty :=
    ⟨S.schoenflies 0, 0, mem_closedBall_zero_iff.mpr (by norm_num), rfl⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK15.exists_isMinOn hgap_ne
    (Metric.continuous_infDist_pt (S.schoenflies '' ball (0 : ℂ) (7 / 4))ᶜ).continuousOn
  set gap : ℝ := Metric.infDist z₀ (S.schoenflies '' ball (0 : ℂ) (7 / 4))ᶜ
  have hgap_pos : 0 < gap := by
    obtain ⟨w₀, hw₀, rfl⟩ := hz₀
    have hw₀' : S.schoenflies w₀ ∈ S.schoenflies '' ball (0 : ℂ) (7 / 4) :=
      ⟨w₀, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw₀]), rfl⟩
    exact (hU_open.isClosed_compl.notMem_iff_infDist_pos ⟨S.schoenflies 2, fun h ↦ by
      obtain ⟨w, hw, hwEq⟩ := h
      have := S.schoenflies.injective hwEq; subst this
      rw [mem_ball_zero_iff] at hw; norm_num at hw⟩).mp (fun h ↦ h hw₀')
  filter_upwards [self_mem_nhdsWithin, S.isHexJordanDomain_approxDom, S.bumpR_props.2,
    S.bdry_norm_eventually_close (by norm_num : (0 : ℝ) < 1 / 4),
    Ioo_mem_nhdsGT (div_pos (lt_min (lt_min hc₁_pos hc₂_pos) hgap_pos)
      (by norm_num : (0 : ℝ) < 2))]
    with δ hδ hD hb hnorm hδ_sm
  refine ⟨hD, hb.1, hb.2.1, fun {e₀ e} he₀ he ↦ ?_⟩
  have h2δ_c1 : 2 * δ < c₁ := by linarith [hδ_sm.2, min_le_left (min c₁ c₂) gap, min_le_left c₁ c₂]
  have h2δ_c2 : 2 * δ < c₂ := by linarith [hδ_sm.2, min_le_left (min c₁ c₂) gap, min_le_right c₁ c₂]
  have h2δ_gap : 2 * δ < gap := by linarith [hδ_sm.2, min_le_right (min c₁ c₂) gap]
  have hL_norm : |‖S.schoenflies.symm ((δ : ℂ) * triangularEmbed (hexLeft e))‖ - 1| < 1 / 4 :=
    hnorm e he
  have hL_K15 : (δ : ℂ) * triangularEmbed (hexLeft e) ∈
      S.schoenflies '' closedBall (0 : ℂ) (3 / 2) :=
    ⟨_, mem_closedBall_zero_iff.mpr (by linarith [(abs_lt.mp hL_norm).2]),
      S.schoenflies.apply_symm_apply _⟩
  have hL_K : (δ : ℂ) * triangularEmbed (hexLeft e) ∈ K :=
    ⟨_, ⟨by linarith [(abs_lt.mp hL_norm).1], by linarith [(abs_lt.mp hL_norm).2]⟩,
      S.schoenflies.apply_symm_apply _⟩
  have hR_notQ := S.hexRight_notMem_approxSites he
  rw [S.mem_approxSites_iff hδ hb.1.le hb.2.1, Set.not_subset] at hR_notQ
  obtain ⟨z_out, hz_outR, hz_out_not⟩ := hR_notQ
  have hdist_L_z : dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z_out < 2 * δ :=
    dist_hexLeft_lt_two_mul_of_mem_hexRight_cell hδ e hz_outR
  have hseg_in_K : ∀ z ∈ segment ℝ ((δ : ℂ) * hexMidpoint e) z_out,
      z ∈ K ∧ dist z z_out < 2 * δ := by
    intro z hz
    have hmidR : (δ : ℂ) * hexMidpoint e ∈ triangularVoronoiCell δ (hexRight e) :=
      hexMidpoint_mem_triangularVoronoiCell_right hδ e
    have hzR : z ∈ triangularVoronoiCell δ (hexRight e) :=
      (convex_triangularVoronoiCell δ (hexRight e)).segment_subset hmidR hz_outR hz
    have hdzL : dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < 2 * δ :=
      dist_hexLeft_lt_two_mul_of_mem_hexRight_cell hδ e hzR
    have hdzU : z ∈ S.schoenflies '' ball (0 : ℂ) (7 / 4) := by
      by_contra hnot
      have h1 : gap ≤ Metric.infDist ((δ : ℂ) * triangularEmbed (hexLeft e))
          (S.schoenflies '' ball (0 : ℂ) (7 / 4))ᶜ := hmin hL_K15
      have h2 := Metric.infDist_le_dist_of_mem (x := (δ : ℂ) * triangularEmbed (hexLeft e))
        (Set.mem_compl hnot)
      linarith
    have hdzK2 : z ∈ S.schoenflies '' closedBall (0 : ℂ) (7 / 4) :=
      Set.image_mono Metric.ball_subset_closedBall hdzU
    have hL_K2 : (δ : ℂ) * triangularEmbed (hexLeft e) ∈
        S.schoenflies '' closedBall (0 : ℂ) (7 / 4) :=
      Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num)) hL_K15
    have hsymm_d : dist (S.schoenflies.symm ((δ : ℂ) * triangularEmbed (hexLeft e)))
        (S.schoenflies.symm z) < 1 / 4 := hc₂ _ hL_K2 _ hdzK2 (lt_trans hdzL h2δ_c2)
    have hwn : |‖S.schoenflies.symm z‖ -
        ‖S.schoenflies.symm ((δ : ℂ) * triangularEmbed (hexLeft e))‖| < 1 / 4 := by
      rw [dist_eq_norm] at hsymm_d
      exact lt_of_le_of_lt (abs_norm_sub_norm_le _ _) (by rw [norm_sub_rev]; exact hsymm_d)
    have hzK : z ∈ K :=
      ⟨S.schoenflies.symm z, ⟨by linarith [(abs_lt.mp hL_norm).1, (abs_lt.mp hwn).1],
        by linarith [(abs_lt.mp hL_norm).2, (abs_lt.mp hwn).2]⟩,
        S.schoenflies.apply_symm_apply z⟩
    have hdz_out : dist z z_out < 2 * δ := by
      have h1 : dist z ((δ : ℂ) * triangularEmbed (hexRight e)) ≤ δ / Real.sqrt 3 :=
        dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hzR
      have h2 : dist z_out ((δ : ℂ) * triangularEmbed (hexRight e)) ≤ δ / Real.sqrt 3 :=
        dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hz_outR
      have hsq : 1 < Real.sqrt 3 := by nlinarith [sqrt3_sq_sb, sqrt3_pos_sb]
      have hdiv : δ / Real.sqrt 3 < δ := (div_lt_iff₀ sqrt3_pos_sb).mpr (by nlinarith [hδ.out])
      calc dist z z_out ≤ dist z ((δ : ℂ) * triangularEmbed (hexRight e)) +
            dist ((δ : ℂ) * triangularEmbed (hexRight e)) z_out := dist_triangle _ _ _
        _ < δ + δ := by rw [dist_comm _ z_out]; linarith
        _ = 2 * δ := by ring
    exact ⟨hzK, hdz_out⟩
  have hz_out_K : z_out ∈ K := (hseg_in_K z_out (right_mem_segment ℝ _ _)).1
  set w_out : ℂ := S.schoenflies.symm z_out
  have hw_out_ne : w_out ≠ 0 := by
    intro h0; obtain ⟨w, hw, hwEq⟩ := hz_out_K
    have hEq : w_out = w := by simp only [w_out, ← hwEq, Homeomorph.symm_apply_apply]
    have h1 : (1 / 2 : ℝ) ≤ ‖w‖ := hw.1
    rw [← hEq, h0, norm_zero] at h1; linarith
  have hw_out_le2 : ‖w_out‖ ≤ 2 := by
    obtain ⟨w, hw, hwEq⟩ := hz_out_K
    have hEq : w_out = w := by simp only [w_out, ← hwEq, Homeomorph.symm_apply_apply]
    rw [hEq]; exact hw.2
  have hw_out_notB : w_out ∉ S.bumpedBall (S.bumpR δ) := fun h ↦
    hz_out_not ⟨w_out, h, S.schoenflies.apply_symm_apply z_out⟩
  have hw_out_ge : 1 + S.bumpR δ * S.chi ((‖w_out‖⁻¹ : ℝ) • w_out) ≤ ‖w_out‖ := by
    by_contra hlt; push Not at hlt; exact hw_out_notB (Or.inr hlt)
  set u_out : ℂ := (‖w_out‖⁻¹ : ℝ) • w_out
  have hu_out : u_out ∈ sphere (0 : ℂ) 1 :=
    ProbabilityTheory.CardyChart.unit_dir_mem_sphere hw_out_ne
  have hdist_uL : dist u_out (dir ((δ : ℂ) * triangularEmbed (hexLeft e))) < η := by
    rw [dist_comm]
    exact hc₁ _ hL_K _ hz_out_K (lt_trans hdist_L_z h2δ_c1)
  let f₁ : ℝ → ℂ := fun t ↦ (1 - t) • hexMidpoint e + t • ((δ : ℂ)⁻¹ * z_out)
  let f₂ : ℝ → ℂ := fun t ↦
    (δ : ℂ)⁻¹ * S.schoenflies ((((1 - t) * ‖w_out‖ + t * 2) : ℝ) • u_out)
  have hf1c : ContinuousOn f₁ (Icc 0 1) := by fun_prop
  have hf2c : ContinuousOn f₂ (Icc 0 1) := by
    have hinner : Continuous (fun t : ℝ ↦ (((1 - t) * ‖w_out‖ + t * 2) : ℝ) • u_out) := by
      fun_prop
    exact (continuous_const.mul (S.schoenflies.continuous.comp hinner)).continuousOn
  have hjoin : f₁ 1 = f₂ 0 := by
    simp only [f₁, f₂, sub_self, zero_smul, one_smul, zero_add, sub_zero, one_mul, zero_mul,
      add_zero]
    have : ‖w_out‖ • u_out = w_out := by
      simp only [u_out, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_out_ne), one_smul]
    rw [this, S.schoenflies.apply_symm_apply]
  refine ⟨u_out, hu_out, hdist_uL, concat2 f₁ f₂, continuousOn_concat2 hf1c hf2c hjoin, ?_, ?_,
    ?_, ?_⟩
  · simp [concat2_zero, f₁]
  · simp [concat2_one, f₂]
  · intro t ht
    unfold concat2
    split_ifs with hhalf
    · have ht1 : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hmid1 : hexMidpoint e ∈ triangularVoronoiCell 1 (hexRight e) := by
        simpa [one_mul] using hexMidpoint_mem_triangularVoronoiCell_right one_pos e
      have hzout1 : (δ : ℂ)⁻¹ * z_out ∈ triangularVoronoiCell 1 (hexRight e) := by
        simpa [Complex.real_smul, Complex.ofReal_inv] using
          (mem_triangularVoronoiCell_scale_iff hδ).mp hz_outR
      have hf1_cell : f₁ (2 * t) ∈ triangularVoronoiCell 1 (hexRight e) :=
        convex_triangularVoronoiCell 1 (hexRight e) hmid1 hzout1
          (by linarith [ht1.2]) ht1.1 (by ring)
      exact triangularVoronoiCell_disjoint_filledHull_sdiff hD he₀
        (mem_bdryEdges_iff.mp he).2 hf1_cell
    · have ht2 : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      set s : ℝ := (1 - (2 * t - 1)) * ‖w_out‖ + (2 * t - 1) * 2
      have hs_ge : ‖w_out‖ ≤ s := by nlinarith [ht2.1, ht2.2, hw_out_le2]
      have hs_pos : 0 < s := lt_of_lt_of_le (norm_pos_iff.mpr hw_out_ne) hs_ge
      have hnotB : s • u_out ∉ S.bumpedBall (S.bumpR δ) := by
        rw [S.bumpedBall_def]; rintro (h0 | hlt)
        · have := congrArg norm h0
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mem_sphere_zero_iff_norm.mp hu_out,
            mul_one, norm_zero] at this; linarith
        · have hns : ‖s • u_out‖ = s := by
            rw [norm_smul, Real.norm_of_nonneg hs_pos.le,
              mem_sphere_zero_iff_norm.mp hu_out, mul_one]
          have hdir : (‖s • u_out‖⁻¹ : ℝ) • (s • u_out) = u_out := by
            rw [hns, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
          rw [hdir, hns] at hlt; linarith
      have hnotD : S.schoenflies (s • u_out) ∉ S.bumpedDom (S.bumpR δ) := by
        rintro ⟨w, hw, hwEq⟩; exact hnotB (S.schoenflies.injective hwEq ▸ hw)
      exact fun h ↦ notMem_filledHull_of_notMem_bumpedDom S hδ hb.1.le hb.2.1 hD he₀ hnotD h.1
  · intro t ht
    unfold concat2
    split_ifs with hhalf
    · have ht1 : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hmul : (δ : ℂ) * f₁ (2 * t) =
          (1 - 2 * t) • ((δ : ℂ) * hexMidpoint e) + (2 * t) • z_out := by
        simp only [f₁, mul_add, Complex.real_smul]
        rw [mul_left_comm ((δ : ℂ)) (((1 - 2 * t : ℝ) : ℂ)),
          mul_left_comm ((δ : ℂ)) (((2 * t : ℝ) : ℂ)),
          mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hδ.ne')]
      have hseg : (δ : ℂ) * f₁ (2 * t) ∈ segment ℝ ((δ : ℂ) * hexMidpoint e) z_out :=
        ⟨1 - 2 * t, 2 * t, by linarith [ht1.2], ht1.1, by ring, hmul.symm⟩
      obtain ⟨hzK, hdz⟩ := hseg_in_K _ hseg
      have hne0 : S.schoenflies.symm ((δ : ℂ) * f₁ (2 * t)) ≠ 0 := by
        intro h0; obtain ⟨w, hw, hwEq⟩ := hzK
        have hEq : S.schoenflies.symm ((δ : ℂ) * f₁ (2 * t)) = w := by
          rw [← hwEq, Homeomorph.symm_apply_apply]
        have h1 : (1 / 2 : ℝ) ≤ ‖w‖ := hw.1
        rw [← hEq, h0, norm_zero] at h1; linarith
      exact ⟨hne0, hc₁ _ hzK _ hz_out_K (lt_trans hdz h2δ_c1)⟩
    · have ht2 : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      set s : ℝ := (1 - (2 * t - 1)) * ‖w_out‖ + (2 * t - 1) * 2
      have hs_pos : 0 < s := lt_of_lt_of_le (norm_pos_iff.mpr hw_out_ne)
        (by nlinarith [ht2.1, ht2.2, hw_out_le2])
      have hsimp : S.schoenflies.symm ((δ : ℂ) * f₂ (2 * t - 1)) = s • u_out := by
        simp only [f₂, s, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hδ.ne'),
          Homeomorph.symm_apply_apply]
      rw [hsimp]
      have hns : ‖s • u_out‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mem_sphere_zero_iff_norm.mp hu_out, mul_one]
      have hne0 : s • u_out ≠ 0 := fun h ↦ by
        have := congrArg norm h; rw [hns, norm_zero] at this; linarith
      have hdir : (‖s • u_out‖⁻¹ : ℝ) • (s • u_out) = u_out := by
        rw [hns, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
      rw [hdir, dist_self]; exact ⟨hne0, hη⟩

private lemma mk_exterior_arc_curve {δ : ℝ} (hδ : 0 < δ)
    (hb0 : 0 < S.bumpR δ) (hb1 : S.bumpR δ ≤ 1 / 4)
    (hD : IsHexJordanDomain (S.approxDom δ)) {ea : HexDirEdge}
    (heaD : ea ∈ bdryEdges (S.approxDom δ)) {ua : ℂ} (hua_n : ‖ua‖ = 1)
    {η_dir : ℝ} (hη_dir_pos : 0 < η_dir)
    {t₁ t₂ lo hi : ℝ} {u₁ u₂ : ℂ} {ρ₁ ρ₂ : ℝ → ℂ}
    (ht1l : lo ≤ t₁) (ht1h : t₁ ≤ hi) (ht2l : lo ≤ t₂) (ht2h : t₂ ≤ hi)
    (hu1 : u₁ = ua * Complex.exp ((t₁ : ℂ) * I)) (hu2 : u₂ = ua * Complex.exp ((t₂ : ℂ) * I))
    (hρ1c : ContinuousOn ρ₁ (Icc 0 1)) (hρ2c : ContinuousOn ρ₂ (Icc 0 1))
    (hρ1_1 : ρ₁ 1 = (δ : ℂ)⁻¹ * S.schoenflies ((2 : ℝ) • u₁))
    (hρ2_1 : ρ₂ 1 = (δ : ℂ)⁻¹ * S.schoenflies ((2 : ℝ) • u₂))
    (hρ1e : ∀ t ∈ Icc (0 : ℝ) 1,
      ρ₁ t ∉ TauCeti.filledHull (hexCycleCurve (S.approxDom δ) ea) \
        hexCycleCurve (S.approxDom δ) ea)
    (hρ2e : ∀ t ∈ Icc (0 : ℝ) 1,
      ρ₂ t ∉ TauCeti.filledHull (hexCycleCurve (S.approxDom δ) ea) \
        hexCycleCurve (S.approxDom δ) ea)
    (hρ1d : ∀ t ∈ Icc (0 : ℝ) 1, S.schoenflies.symm ((δ : ℂ) * ρ₁ t) ≠ 0 ∧
      dist ((‖S.schoenflies.symm ((δ : ℂ) * ρ₁ t)‖⁻¹ : ℝ) •
        S.schoenflies.symm ((δ : ℂ) * ρ₁ t)) u₁ < η_dir / 2)
    (hρ2d : ∀ t ∈ Icc (0 : ℝ) 1, S.schoenflies.symm ((δ : ℂ) * ρ₂ t) ≠ 0 ∧
      dist ((‖S.schoenflies.symm ((δ : ℂ) * ρ₂ t)‖⁻¹ : ℝ) •
        S.schoenflies.symm ((δ : ℂ) * ρ₂ t)) u₂ < η_dir / 2) :
    ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) ∧ f 0 = ρ₁ 0 ∧ f 1 = ρ₂ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        f t ∉ TauCeti.filledHull (hexCycleCurve (S.approxDom δ) ea) \
          hexCycleCurve (S.approxDom δ) ea) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ w ∈ sphereClosedArc ua lo hi,
        dist ((‖S.schoenflies.symm ((δ : ℂ) * f t)‖⁻¹ : ℝ) •
          S.schoenflies.symm ((δ : ℂ) * f t)) w < η_dir / 2) := by
  let arc : ℝ → ℂ := fun t ↦ (δ : ℂ)⁻¹ * S.schoenflies
    ((2 : ℝ) • (ua * Complex.exp ((((1 - t) * t₁ + t * t₂ : ℝ) : ℂ) * I)))
  let ρ₂rev : ℝ → ℂ := fun t ↦ ρ₂ (1 - t)
  have harc_c : ContinuousOn arc (Icc 0 1) := by
    have hinner : Continuous (fun t : ℝ ↦
        (2 : ℝ) • (ua * Complex.exp ((((1 - t) * t₁ + t * t₂ : ℝ) : ℂ) * I))) := by fun_prop
    exact (continuous_const.mul (S.schoenflies.continuous.comp hinner)).continuousOn
  have hρ2r_c : ContinuousOn ρ₂rev (Icc 0 1) :=
    hρ2c.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hj1 : ρ₁ 1 = arc 0 := by simp [arc, hρ1_1, hu1]
  have hj2 : arc 1 = ρ₂rev 0 := by simp [arc, ρ₂rev, hρ2_1, hu2]
  let f := concat2 ρ₁ (concat2 arc ρ₂rev)
  refine ⟨f, continuousOn_concat2 hρ1c (continuousOn_concat2 harc_c hρ2r_c hj2)
    (by rw [concat2_zero, hj1]), by simp [f, concat2_zero],
    by simp [f, concat2_one, ρ₂rev], ?_, ?_⟩
  · intro t ht
    unfold f concat2
    split_ifs with h1' h2'
    · exact hρ1e (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · set s := 2 * (2 * t - 1)
      set w_s : ℂ := ua * Complex.exp ((((1 - s) * t₁ + s * t₂ : ℝ) : ℂ) * I)
      have hw_s_n : ‖w_s‖ = 1 := by
        rw [norm_mul, hua_n, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2w_notB : (2 : ℝ) • w_s ∉ S.bumpedBall (S.bumpR δ) := by
        rw [S.bumpedBall_def]; rintro (h0 | hlt)
        · have := congrArg norm h0; rw [norm_smul, hw_s_n] at this; norm_num at this
        · have hn2 : ‖(2 : ℝ) • w_s‖ = 2 := by rw [norm_smul, hw_s_n]; norm_num
          have hd2 : (‖(2 : ℝ) • w_s‖⁻¹ : ℝ) • ((2 : ℝ) • w_s) = w_s := by
            rw [hn2, smul_smul]; norm_num
          rw [hd2, hn2] at hlt
          have hchi := (S.chi_mem_Icc (mem_sphere_zero_iff_norm.mpr hw_s_n)).2
          nlinarith [hb0, hb1]
      have h2w_notD : S.schoenflies ((2 : ℝ) • w_s) ∉ S.bumpedDom (S.bumpR δ) := by
        rintro ⟨w, hw, hwEq⟩; exact h2w_notB (S.schoenflies.injective hwEq ▸ hw)
      exact fun h ↦ notMem_filledHull_of_notMem_bumpedDom S hδ hb0.le hb1 hD heaD h2w_notD h.1
    · exact hρ2e (1 - (2 * (2 * t - 1) - 1)) ⟨by linarith [ht.2], by linarith⟩
  · intro t ht
    unfold f concat2
    split_ifs with h1' h2'
    · exact ⟨u₁, ⟨t₁, ⟨ht1l, ht1h⟩, hu1.symm⟩,
        (hρ1d (2 * t) ⟨by linarith [ht.1], by linarith⟩).2⟩
    · set s := 2 * (2 * t - 1)
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      set θ := (1 - s) * t₁ + s * t₂
      set w_s : ℂ := ua * Complex.exp ((θ : ℂ) * I)
      have hw_s_n : ‖w_s‖ = 1 := by
        rw [norm_mul, hua_n, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsym : S.schoenflies.symm ((δ : ℂ) * arc s) = (2 : ℝ) • w_s := by
        simp only [arc, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hδ.ne'),
          Homeomorph.symm_apply_apply, w_s, θ]
      have hn2 : ‖(2 : ℝ) • w_s‖ = 2 := by rw [norm_smul, hw_s_n]; norm_num
      have hdir_eq : (‖S.schoenflies.symm ((δ : ℂ) * arc s)‖⁻¹ : ℝ) •
          S.schoenflies.symm ((δ : ℂ) * arc s) = w_s := by
        rw [hsym, hn2, smul_smul]; norm_num
      rw [hdir_eq]
      refine ⟨w_s, ⟨θ, ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, rfl⟩,
        by rw [dist_self]; exact half_pos hη_dir_pos⟩
    · exact ⟨u₂, ⟨t₂, ⟨ht2l, ht2h⟩, hu2.symm⟩,
        (hρ2d (1 - (2 * (2 * t - 1) - 1)) ⟨by linarith [ht.2], by linarith⟩).2⟩

/-- **Master Exterior Arc Localization Theorem**: if `ea, eb, ec` approach distinct points
`e(ua), e(ub), e(uc)` on `frontier Ω` and `(A, B)` splits `sphere 0 1` at `{ua, ub}` with
`uc ∈ B \ {ua, ub}`, then eventually EVERY edge `e ∈ bdryArc (approxDom δ) (ea δ) 0 jb` (whenever
`jb < jc < N`, `bdryNext^[jb] ea = eb`, `bdryNext^[jc] ea = ec`) lies within `η` of
`S.schoenflies '' A`. -/
theorem bdryArc_eventually_near_image {ua ub uc : ℂ}
    (hua : ua ∈ sphere (0 : ℂ) 1) (hub : ub ∈ sphere (0 : ℂ) 1) (huc : uc ∈ sphere (0 : ℂ) 1)
    (hab : ua ≠ ub) (hac : ua ≠ uc) (hbc : ub ≠ uc)
    {A B : Set ℂ} (hAB_u : A ∪ B = sphere (0 : ℂ) 1) (hAB_i : A ∩ B = {ua, ub})
    (hA_conn : IsPreconnected (A \ {ua, ub})) (hB_conn : IsPreconnected (B \ {ua, ub}))
    (hucB : uc ∈ B \ {ua, ub})
    {ea eb ec : ℝ → HexDirEdge}
    (hea : ∀ᶠ δ in 𝓝[>] 0, ea δ ∈ bdryEdges (S.approxDom δ))
    (heb : ∀ᶠ δ in 𝓝[>] 0, eb δ ∈ bdryEdges (S.approxDom δ))
    (hec : ∀ᶠ δ in 𝓝[>] 0, ec δ ∈ bdryEdges (S.approxDom δ))
    (ha_lim : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (ea δ)))
      (𝓝[>] 0) (𝓝 (S.schoenflies ua)))
    (hb_lim : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (eb δ)))
      (𝓝[>] 0) (𝓝 (S.schoenflies ub)))
    (hc_lim : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * triangularEmbed (hexLeft (ec δ)))
      (𝓝[>] 0) (𝓝 (S.schoenflies uc)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (jb jc : ℕ),
        jb < jc → jc < bdryOrbitLen (S.approxDom δ) (ea δ) →
        (bdryNext (S.approxDom δ))^[jb] (ea δ) = eb δ →
        (bdryNext (S.approxDom δ))^[jc] (ea δ) = ec δ →
        ∀ e ∈ bdryArc (S.approxDom δ) (ea δ) 0 jb,
          ∃ z ∈ S.schoenflies '' A, dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < η := by
  have hua_n : ‖ua‖ = 1 := mem_sphere_zero_iff_norm.mp hua
  have hub_n : ‖ub‖ = 1 := mem_sphere_zero_iff_norm.mp hub
  have huc_n : ‖uc‖ = 1 := mem_sphere_zero_iff_norm.mp huc
  have hua_ne : ua ≠ 0 := fun h ↦ by simp [h] at hua_n
  have hub_div : ub / ua ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, hub_n, hua_n, div_one]
  have huc_div : uc / ua ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, huc_n, hua_n, div_one]
  set β : ℝ := angle02pi (ub / ua)
  set γ : ℝ := angle02pi (uc / ua)
  have hβ_pos : 0 < β :=
    angle02pi_pos_of_ne_one hub_div fun h ↦ hab ((div_eq_one_iff_eq hua_ne).mp h).symm
  have hβ_lt : β < 2 * Real.pi := (angle02pi_mem_Ico _).2
  have hγ_pos : 0 < γ :=
    angle02pi_pos_of_ne_one huc_div fun h ↦ hac ((div_eq_one_iff_eq hua_ne).mp h).symm
  have hγ_lt : γ < 2 * Real.pi := (angle02pi_mem_Ico _).2
  have hβ_eq : ua * Complex.exp ((β : ℂ) * I) = ub := by
    rw [exp_angle02pi_mul_I hub_div, mul_div_cancel₀ _ hua_ne]
  have hγ_eq : ua * Complex.exp ((γ : ℂ) * I) = uc := by
    rw [exp_angle02pi_mul_I huc_div, mul_div_cancel₀ _ hua_ne]
  have hβγ_ne : β ≠ γ := fun h ↦ hbc (by rw [← hβ_eq, ← hγ_eq, h])
  have hsplit := sphere_arc_of_connected_split hua hub huc hab hAB_u hAB_i hA_conn hB_conn hucB
  -- Step 1: Uniform continuity of `S.schoenflies` on `closedBall 0 2`.
  obtain ⟨η_s, hη_s_pos, hη_s⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 2).uniformContinuousOn_of_continuous
      S.schoenflies.continuous.continuousOn) η hη
  -- Choose angular tolerance `α > 0` small enough for both cases (`β < γ` and `γ < β`).
  have hexp_cont : Continuous (fun t : ℝ ↦ ua * Complex.exp ((t : ℂ) * I)) := by fun_prop
  obtain ⟨α_e, hα_e_pos, hα_e⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2 * Real.pi + 1)).uniformContinuousOn_of_continuous
      hexp_cont.continuousOn) (η_s / 3) (by positivity)
  set gap_ang : ℝ := min (min β γ) (min |β - γ| (min (2 * Real.pi - β) (2 * Real.pi - γ)))
  have hgap_pos : 0 < gap_ang := by
    simp only [gap_ang, lt_min_iff]
    exact ⟨⟨hβ_pos, hγ_pos⟩, abs_pos.mpr (sub_ne_zero.mpr hβγ_ne), by linarith, by linarith⟩
  set α : ℝ := min (min (α_e / 3) (gap_ang / 10)) (1 / 4)
  have hα_pos : 0 < α := by positivity
  have hα_gap : 5 * α < gap_ang := by
    have : α ≤ gap_ang / 10 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hα_14 : α ≤ 1 / 4 := min_le_right _ _
  -- Step 2: Uniform disjoint-arc distance `d_arc > 0` for whichever order `β < γ` or `γ < β` holds.
  have hcase_dist : ∃ a₁ b₁ a₂ b₂ : ℝ,
      a₁ ≤ b₁ ∧ b₁ < a₂ ∧ a₂ ≤ b₂ ∧ b₂ < a₁ + 2 * Real.pi ∧
      (∀ t ∈ Icc a₁ b₁, ua * Complex.exp ((t : ℂ) * I) ∈ sphereClosedArc ua a₁ b₁) ∧
      (∀ u ∈ sphere (0 : ℂ) 1,
        (∃ t ∈ Icc (a₁ - α) (b₁ + α), u = ua * Complex.exp ((t : ℂ) * I)) →
        ∃ w ∈ A, dist u w < η_s / 3) ∧
      (∀ u ∈ sphere (0 : ℂ) 1,
        ¬(∃ t ∈ Icc (a₁ - α) (b₁ + α), u = ua * Complex.exp ((t : ℂ) * I)) →
        ∃ t ∈ Icc a₂ b₂, u = ua * Complex.exp ((t : ℂ) * I)) ∧
      (∃ ta ∈ Icc (a₁ + α) (b₁ - α), ua = ua * Complex.exp ((ta : ℂ) * I)) ∧
      (∃ tb ∈ Icc (a₁ + α) (b₁ - α), ub = ua * Complex.exp ((tb : ℂ) * I)) ∧
      (∃ tc ∈ Icc (a₂ + α) (b₂ - α), uc = ua * Complex.exp ((tc : ℂ) * I)) := by
    rcases lt_or_gt_of_ne hβγ_ne with hlt | hgt
    · have hA_eq : A = sphereClosedArc ua 0 β := hsplit.1 hlt
      have hg1 : 5 * α < β := lt_of_lt_of_le hα_gap ((min_le_left _ _).trans (min_le_left _ _))
      have hg2 : 5 * α < γ - β := by
        have := lt_of_lt_of_le hα_gap ((min_le_right _ _).trans (min_le_left _ _))
        rw [abs_of_neg (by linarith)] at this
        linarith
      have hg3 : 5 * α < 2 * Real.pi - γ :=
        lt_of_lt_of_le hα_gap
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      refine ⟨-α, β + α, β + 2 * α, 2 * Real.pi - 2 * α, by linarith, by linarith, by linarith,
        by linarith, fun t ht ↦ ⟨t, ht, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rintro u _ ⟨t, ht, rfl⟩
        set t' : ℝ := min (max t 0) β
        have ht'_mem : t' ∈ Icc 0 β := ⟨le_min (le_max_right _ _) hβ_pos.le, min_le_right _ _⟩
        refine ⟨ua * Complex.exp ((t' : ℂ) * I), hA_eq ▸ ⟨t', ht'_mem, rfl⟩, ?_⟩
        apply hα_e _ ⟨by linarith [ht.1], by linarith [ht.2, hβ_lt]⟩ _
          ⟨by linarith [ht'_mem.1], by linarith [ht'_mem.2, hβ_lt]⟩
        rw [Real.dist_eq, abs_lt]
        have hα_e3 : 2 * α < α_e := by
          have : α ≤ α_e / 3 := (min_le_left _ _).trans (min_le_left _ _); linarith
        by_cases h0 : t < 0
        · have : t' = 0 := by simp [t', max_eq_right h0.le, min_eq_left hβ_pos.le]
          rw [this]; constructor <;> linarith [ht.1]
        · by_cases h1 : β < t
          · have : t' = β := by simp [t', max_eq_left (by linarith : 0 ≤ t), min_eq_right h1.le]
            rw [this]; constructor <;> linarith [ht.2]
          · have : t' = t := by
              simp [t', max_eq_left (by linarith : 0 ≤ t), min_eq_left (by linarith : t ≤ β)]
            rw [this, sub_self]; constructor <;> linarith
      · intro u hu hnot
        have hu_div : u / ua ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.mp hu, hua_n, div_one]
        set t := angle02pi (u / ua)
        have ht_Ico := angle02pi_mem_Ico (u / ua)
        have hu_eq : u = ua * Complex.exp ((t : ℂ) * I) := by
          rw [exp_angle02pi_mul_I hu_div, mul_div_cancel₀ _ hua_ne]
        refine ⟨t, ⟨?_, ?_⟩, hu_eq⟩
        · by_contra hle; push Not at hle
          exact hnot ⟨t, ⟨by linarith [ht_Ico.1], by linarith⟩, hu_eq⟩
        · by_contra hgt'; push Not at hgt'
          refine hnot ⟨t - 2 * Real.pi, ⟨by linarith, by linarith [ht_Ico.2, hβ_pos]⟩, ?_⟩
          rw [hu_eq]; congr 1; push_cast
          rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      · exact ⟨0, ⟨by linarith, by linarith⟩, by simp⟩
      · exact ⟨β, ⟨by linarith, by linarith⟩, hβ_eq.symm⟩
      · exact ⟨γ, ⟨by linarith, by linarith⟩, hγ_eq.symm⟩
    · have hA_eq : A = sphereClosedArc ua β (2 * Real.pi) := hsplit.2 hgt
      have hg1 : 5 * α < γ := lt_of_lt_of_le hα_gap ((min_le_left _ _).trans (min_le_right _ _))
      have hg2 : 5 * α < β - γ := by
        have := lt_of_lt_of_le hα_gap ((min_le_right _ _).trans (min_le_left _ _))
        rwa [abs_of_pos (by linarith)] at this
      have hg3 : 5 * α < 2 * Real.pi - β :=
        lt_of_lt_of_le hα_gap
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      refine ⟨β - α, 2 * Real.pi + α, 2 * Real.pi + 2 * α, 2 * Real.pi + β - 2 * α,
        by linarith, by linarith, by linarith, by linarith,
        fun t ht ↦ ⟨t, ht, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rintro u _ ⟨t, ht, rfl⟩
        set t' : ℝ := min (max t β) (2 * Real.pi)
        have ht'_mem : t' ∈ Icc β (2 * Real.pi) :=
          ⟨le_min (le_max_right _ _) hβ_lt.le, min_le_right _ _⟩
        refine ⟨ua * Complex.exp ((t' : ℂ) * I), hA_eq ▸ ⟨t', ht'_mem, rfl⟩, ?_⟩
        apply hα_e _ ⟨by linarith [ht.1, hβ_pos], by linarith [ht.2]⟩ _
          ⟨by linarith [ht'_mem.1, hβ_pos], by linarith [ht'_mem.2]⟩
        rw [Real.dist_eq, abs_lt]
        have hα_e3 : 2 * α < α_e := by
          have : α ≤ α_e / 3 := (min_le_left _ _).trans (min_le_left _ _); linarith
        by_cases h0 : t < β
        · have : t' = β := by simp [t', max_eq_right h0.le, min_eq_left hβ_lt.le]
          rw [this]; constructor <;> linarith [ht.1]
        · by_cases h1 : 2 * Real.pi < t
          · have : t' = 2 * Real.pi := by
              simp [t', max_eq_left (by linarith : β ≤ t), min_eq_right h1.le]
            rw [this]; constructor <;> linarith [ht.2]
          · have : t' = t := by
              simp [t', max_eq_left (by linarith : β ≤ t),
                min_eq_left (by linarith : t ≤ 2 * Real.pi)]
            rw [this, sub_self]; constructor <;> linarith
      · intro u hu hnot
        have hu_div : u / ua ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.mp hu, hua_n, div_one]
        set t := angle02pi (u / ua)
        have ht_Ico := angle02pi_mem_Ico (u / ua)
        have hu_eq : u = ua * Complex.exp ((t : ℂ) * I) := by
          rw [exp_angle02pi_mul_I hu_div, mul_div_cancel₀ _ hua_ne]
        refine ⟨t + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
        · by_contra hlt'; push Not at hlt'
          refine hnot ⟨t + 2 * Real.pi, ⟨by linarith [ht_Ico.1, hβ_lt], by linarith⟩, ?_⟩
          rw [hu_eq]; congr 1; push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        · by_contra hgt'; push Not at hgt'
          exact hnot ⟨t, ⟨by linarith, by linarith [ht_Ico.2]⟩, hu_eq⟩
        · rw [hu_eq]; congr 1; push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · exact ⟨2 * Real.pi, ⟨by linarith, by linarith⟩, by
          push_cast; rw [Complex.exp_two_pi_mul_I, mul_one]⟩
      · exact ⟨β, ⟨by linarith, by linarith⟩, hβ_eq.symm⟩
      · exact ⟨γ + 2 * Real.pi, ⟨by linarith, by linarith⟩, by
          rw [← hγ_eq]; congr 1; push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩
  obtain ⟨a₁, b₁, a₂, b₂, h1, h12, h2, h21, _, hcloseA, hfar_in2, ⟨ta, hta, hta_eq⟩,
    ⟨tb, htb, htb_eq⟩, ⟨tc, htc, htc_eq⟩⟩ := hcase_dist
  obtain ⟨d_arc, hd_arc_pos, hd_arc⟩ := disjoint_sphereClosedArc_pos_dist hua h1 h12 h2 h21
  -- Choose direction tolerances so rays stay disjoint and `arcsin` stays `< α`.
  obtain ⟨η_sin, hη_sin_pos, hη_sin⟩ := Metric.continuousAt_iff.mp
    Real.continuous_arcsin.continuousAt α hα_pos
  set η_dir : ℝ := min (min (d_arc / 3) (η_s / 3)) (min (η_sin / 2) (1 / 4))
  have hη_dir_pos : 0 < η_dir := by positivity
  -- Convergence of `dir (δ * embed (hexLeft (ea/eb/ec δ)))` to `ua, ub, uc`.
  let dir : ℂ → ℂ := fun z ↦ (‖S.schoenflies.symm z‖⁻¹ : ℝ) • S.schoenflies.symm z
  have hdir_contAt : ∀ {u : ℂ}, u ∈ sphere (0 : ℂ) 1 →
      ContinuousAt dir (S.schoenflies u) := by
    intro u hu
    have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hinv : ContinuousAt (fun z ↦ ‖S.schoenflies.symm z‖⁻¹) (S.schoenflies u) :=
      (continuous_norm.comp S.schoenflies.symm.continuous).continuousAt.inv₀
        (by simp [hun])
    exact hinv.smul S.schoenflies.symm.continuous.continuousAt
  have hdir_val : ∀ {u : ℂ}, u ∈ sphere (0 : ℂ) 1 → dir (S.schoenflies u) = u := fun {u} hu ↦ by
    simp [dir, mem_sphere_zero_iff_norm.mp hu]
  have ha_dir : Tendsto (fun δ : ℝ ↦ dir ((δ : ℂ) * triangularEmbed (hexLeft (ea δ))))
      (𝓝[>] 0) (𝓝 ua) := hdir_val hua ▸ (hdir_contAt hua).tendsto.comp ha_lim
  have hb_dir : Tendsto (fun δ : ℝ ↦ dir ((δ : ℂ) * triangularEmbed (hexLeft (eb δ))))
      (𝓝[>] 0) (𝓝 ub) := hdir_val hub ▸ (hdir_contAt hub).tendsto.comp hb_lim
  have hc_dir : Tendsto (fun δ : ℝ ↦ dir ((δ : ℂ) * triangularEmbed (hexLeft (ec δ))))
      (𝓝[>] 0) (𝓝 uc) := hdir_val huc ▸ (hdir_contAt huc).tendsto.comp hc_lim
  filter_upwards [self_mem_nhdsWithin, hea, heb, hec,
    exists_exterior_ray_from_bdryEdge S (half_pos hη_dir_pos),
    S.bdry_norm_eventually_close
      (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (div_pos hη_s_pos (by norm_num : (0 : ℝ) < 3))),
    (Metric.tendsto_nhds.mp ha_dir) (η_dir / 2) (half_pos hη_dir_pos),
    (Metric.tendsto_nhds.mp hb_dir) (η_dir / 2) (half_pos hη_dir_pos),
    (Metric.tendsto_nhds.mp hc_dir) (η_dir / 2) (half_pos hη_dir_pos)]
    with δ hδ heaD hebD hecD hray hnorm ha_d hb_d hc_d
  obtain ⟨hD, hb0, hb1, hray_fn⟩ := hray
  intro jb jc hjb_jc hjc_N hjb_eq hjc_eq e he_arc
  rw [mem_bdryArc_iff] at he_arc
  obtain ⟨m, hm0, hm_lt, rfl⟩ := he_arc
  set em := (bdryNext (S.approxDom δ))^[m] (ea δ)
  have hemD : em ∈ bdryEdges (S.approxDom δ) := bdryNext_iterate_mem heaD m
  -- Extract exterior ray + unit direction `u_m` for `em`.
  obtain ⟨um, hum, hdist_um, ρm, hρmc, hρm0, hρm1, hρm_ext, hρm_dir⟩ := hray_fn heaD hemD
  -- Show `um` lies in `[a₁ - α, b₁ + α]`, else exterior crossing contradicts.
  have hum_in : ∃ t ∈ Icc (a₁ - α) (b₁ + α), um = ua * Complex.exp ((t : ℂ) * I) := by
    by_contra hnot
    -- First handle `m = 0`: `em = ea δ`, so `um` is close to `ua`, contradicting `hnot`.
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0' : m = 0 := by omega
      have hem_eq : em = ea δ := by simp [em, hm0']
      have hd_a : dist um ua < η_dir := by
        calc dist um ua ≤ dist um (dir ((δ : ℂ) * triangularEmbed (hexLeft (ea δ)))) +
              dist (dir ((δ : ℂ) * triangularEmbed (hexLeft (ea δ)))) ua := dist_triangle _ _ _
          _ < η_dir / 2 + η_dir / 2 := add_lt_add (hem_eq ▸ hdist_um) ha_d
          _ = η_dir := add_halves _
      have hdiv : um / ua ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.mp hum, hua_n, div_one]
      have hdiv_d : dist (um / ua) 1 < 1 / 2 := by
        rw [dist_eq_norm, show um / ua - 1 = (um - ua) / ua by field_simp [hua_ne],
          norm_div, hua_n, div_one, ← dist_eq_norm]
        exact lt_of_lt_of_le hd_a
          ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)))
      have harc := unit_exp_arcsin_of_dist_lt_half hdiv hdiv_d
      have hsin_lt : |Real.arcsin (um / ua).im| < α := by
        have him_lt : dist (um / ua).im 0 < η_sin := by
          rw [Real.dist_eq, sub_zero]
          have h1 : |(um / ua).im| ≤ ‖um / ua - 1‖ := by
            simpa using Complex.abs_im_le_norm (um / ua - 1)
          have h2 : ‖um / ua - 1‖ = dist um ua := by
            rw [show um / ua - 1 = (um - ua) / ua by field_simp [hua_ne], norm_div, hua_n,
              div_one, ← dist_eq_norm]
          have h3 : η_dir < η_sin := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
            (half_lt_self hη_sin_pos)
          linarith
        simpa [Real.dist_eq, Real.arcsin_zero] using hη_sin him_lt
      refine hnot ⟨ta + Real.arcsin (um / ua).im, ⟨by linarith [hta.1, (abs_lt.mp hsin_lt).1],
        by linarith [hta.2, (abs_lt.mp hsin_lt).2]⟩, ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, ← mul_assoc, ← hta_eq, harc, mul_div_cancel₀ _ hua_ne]
    -- Now `0 < m < jb < jc < N`: build disjoint exterior curves `α_c` and `β_c`.
    obtain ⟨tm, htm, hum_eq⟩ := hfar_in2 um hum hnot
    obtain ⟨ua', hua', hda', ρa, hρac, hρa0, hρa1, hρa_ext, hρa_dir⟩ := hray_fn heaD heaD
    obtain ⟨ub', hub', hdb', ρb, hρbc, hρb0, hρb1, hρb_ext, hρb_dir⟩ := hray_fn heaD hebD
    obtain ⟨uc', huc', hdc', ρc, hρcc, hρc0, hρc1, hρc_ext, hρc_dir⟩ := hray_fn heaD hecD
    have hshift : ∀ {u u' : ℂ} {t0 : ℝ}, u ∈ sphere (0 : ℂ) 1 → u' ∈ sphere (0 : ℂ) 1 →
        u = ua * Complex.exp ((t0 : ℂ) * I) → dist u' u < η_dir →
        ∃ t' ∈ Icc (t0 - α) (t0 + α), u' = ua * Complex.exp ((t' : ℂ) * I) := by
      intro u u' t0 hu hu' hu_eq hd
      have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hune : u ≠ 0 := fun h ↦ by simp [h] at hun
      have hdiv : u' / u ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.mp hu', hun, div_one]
      have hdiv_d : dist (u' / u) 1 < 1 / 2 := by
        rw [dist_eq_norm, show u' / u - 1 = (u' - u) / u by field_simp [hune],
          norm_div, hun, div_one, ← dist_eq_norm]
        exact lt_of_lt_of_le hd ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)))
      have harc := unit_exp_arcsin_of_dist_lt_half hdiv hdiv_d
      have hsin_lt : |Real.arcsin (u' / u).im| < α := by
        have him_lt : dist (u' / u).im 0 < η_sin := by
          rw [Real.dist_eq, sub_zero]
          have h1 : |(u' / u).im| ≤ ‖u' / u - 1‖ := by
            simpa using Complex.abs_im_le_norm (u' / u - 1)
          have h2 : ‖u' / u - 1‖ = dist u' u := by
            rw [show u' / u - 1 = (u' - u) / u by field_simp [hune], norm_div, hun,
              div_one, ← dist_eq_norm]
          have h3 : η_dir < η_sin := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
            (half_lt_self hη_sin_pos)
          linarith
        simpa [Real.dist_eq, Real.arcsin_zero] using hη_sin him_lt
      refine ⟨t0 + Real.arcsin (u' / u).im, ⟨by linarith [(abs_lt.mp hsin_lt).1],
        by linarith [(abs_lt.mp hsin_lt).2]⟩, ?_⟩
      push_cast; rw [add_mul, Complex.exp_add, ← mul_assoc, ← hu_eq, harc, mul_div_cancel₀ _ hune]
    obtain ⟨ta', hta', hua'_eq⟩ := hshift hua hua' hta_eq
      (by linarith [dist_triangle ua' (dir ((δ : ℂ) * triangularEmbed (hexLeft (ea δ)))) ua])
    obtain ⟨tb', htb', hub'_eq⟩ := hshift hub hub' htb_eq
      (by linarith [dist_triangle ub' (dir ((δ : ℂ) * triangularEmbed (hexLeft (eb δ)))) ub])
    obtain ⟨tc', htc', huc'_eq⟩ := hshift huc huc' htc_eq
      (by linarith [dist_triangle uc' (dir ((δ : ℂ) * triangularEmbed (hexLeft (ec δ)))) uc])
    obtain ⟨α_c, hαc, hα0, hα1, hαe, hαd⟩ := mk_exterior_arc_curve S hδ hb0 hb1 hD heaD hua_n
      hη_dir_pos (lo := a₁) (hi := b₁) (by linarith [hta.1, hta'.1]) (by linarith [hta.2, hta'.2])
      (by linarith [htb.1, htb'.1]) (by linarith [htb.2, htb'.2]) hua'_eq hub'_eq
      hρac hρbc hρa1 hρb1 hρa_ext hρb_ext hρa_dir hρb_dir
    obtain ⟨β_c, hβc, hβ0, hβ1, hβe, hβd⟩ := mk_exterior_arc_curve S hδ hb0 hb1 hD heaD hua_n
      hη_dir_pos (lo := a₂) (hi := b₂) htm.1 htm.2 (by linarith [htc.1, htc'.1])
      (by linarith [htc.2, htc'.2]) hum_eq huc'_eq
      hρmc hρcc hρm1 hρc1 hρm_ext hρc_ext hρm_dir hρc_dir
    -- Apply `jordan_exterior_crossing_inter` on `hexCycleCurve (approxDom δ) (ea δ)`.
    set N := bdryOrbitLen (S.approxDom δ) (ea δ)
    have ht12 : (1 / 2 : ℝ) < (m : ℝ) + 1 / 2 := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      linarith
    have ht23 : (m : ℝ) + 1 / 2 < (jb : ℝ) + 1 / 2 := by
      have : (m : ℝ) < (jb : ℝ) := by exact_mod_cast hm_lt
      linarith
    have ht34 : (jb : ℝ) + 1 / 2 < (jc : ℝ) + 1 / 2 := by
      have : (jb : ℝ) < (jc : ℝ) := by exact_mod_cast hjb_jc
      linarith
    have ht41 : (jc : ℝ) + 1 / 2 < (1 / 2 : ℝ) + (N : ℝ) := by
      have : (jc : ℝ) < (N : ℝ) := by exact_mod_cast hjc_N
      linarith
    have hα0_pt : α_c 0 =
        (hexCycleAddCircleHomeo heaD (((1 / 2 : ℝ) : AddCircle (N : ℝ))) : ℂ) := by
      rw [hα0, hρa0]
      simpa using hexMidpoint_eq_hexCycleAddCircleHomeo heaD 0
    have hα1_pt : α_c 1 = (hexCycleAddCircleHomeo heaD ((((jb : ℝ) + 1 / 2 : ℝ) :
        AddCircle (N : ℝ))) : ℂ) := by
      rw [hα1, hρb0, ← hjb_eq]; exact hexMidpoint_eq_hexCycleAddCircleHomeo heaD jb
    have hβ0_pt : β_c 0 = (hexCycleAddCircleHomeo heaD ((((m : ℝ) + 1 / 2 : ℝ) :
        AddCircle (N : ℝ))) : ℂ) := by
      rw [hβ0, hρm0]; exact hexMidpoint_eq_hexCycleAddCircleHomeo heaD m
    have hβ1_pt : β_c 1 = (hexCycleAddCircleHomeo heaD ((((jc : ℝ) + 1 / 2 : ℝ) :
        AddCircle (N : ℝ))) : ℂ) := by
      rw [hβ1, hρc0, ← hjc_eq]; exact hexMidpoint_eq_hexCycleAddCircleHomeo heaD jc
    obtain ⟨s, hs, t, ht, heq⟩ := jordan_exterior_crossing_inter ht12 ht23 ht34 ht41
      (hexCycleAddCircleHomeo heaD) hαc hβc hαe hβe
      ⟨1 / 2, ⟨le_rfl, ht12.le⟩, hα0_pt⟩ ⟨(jb : ℝ) + 1 / 2, ⟨le_rfl, ht34.le⟩, hα1_pt⟩
      ⟨(m : ℝ) + 1 / 2, ⟨le_rfl, ht23.le⟩, hβ0_pt⟩ ⟨(jc : ℝ) + 1 / 2, ⟨le_rfl, ht41.le⟩, hβ1_pt⟩
    obtain ⟨w₁, hw₁, hd₁⟩ := hαd s hs
    obtain ⟨w₂, hw₂, hd₂⟩ := hβd t ht
    rw [heq] at hd₁
    have h12_d := hd_arc w₁ hw₁ w₂ hw₂
    have htri := dist_triangle w₁ (dir ((δ : ℂ) * β_c t)) w₂
    rw [dist_comm w₁ (dir ((δ : ℂ) * β_c t))] at htri
    have hη_le : η_dir ≤ d_arc / 3 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  -- Step 3: Pull `δ * triangularEmbed (hexLeft em)` within `η` of `S.schoenflies '' A`.
  obtain ⟨wA, hwA, hdist_um_wA⟩ := hcloseA um hum hum_in
  have hwA_sph : wA ∈ sphere (0 : ℂ) 1 := hAB_u ▸ Or.inl hwA
  have hnorm_m := hnorm em hemD
  set wm := S.schoenflies.symm ((δ : ℂ) * triangularEmbed (hexLeft em))
  have hwm_dist_wA : dist wm wA < η_s := by
    have hwm_ne : wm ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hnorm_m
      linarith [(abs_lt.mp hnorm_m).1, min_le_left (1 / 4 : ℝ) (η_s / 3)]
    have hwm_dir : dist wm (dir ((δ : ℂ) * triangularEmbed (hexLeft em))) < η_s / 3 := by
      have hsub : wm - (‖wm‖⁻¹ : ℝ) • wm = ((1 - ‖wm‖⁻¹) : ℝ) • wm := by module
      have hdir_m : dir ((δ : ℂ) * triangularEmbed (hexLeft em)) = (‖wm‖⁻¹ : ℝ) • wm := rfl
      have hwn : 0 < ‖wm‖ := norm_pos_iff.mpr hwm_ne
      have habs : |1 - ‖wm‖⁻¹| * ‖wm‖ = |‖wm‖ - 1| := by
        calc |1 - ‖wm‖⁻¹| * ‖wm‖ = |1 - ‖wm‖⁻¹| * |‖wm‖| := by rw [abs_of_pos hwn]
          _ = |(1 - ‖wm‖⁻¹) * ‖wm‖| := (abs_mul _ _).symm
          _ = |‖wm‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hwn.ne', abs_sub_comm]
      rw [dist_eq_norm, hdir_m, hsub, norm_smul, Real.norm_eq_abs, habs]
      exact lt_of_lt_of_le hnorm_m (min_le_right _ _)
    have hdir_um : dist (dir ((δ : ℂ) * triangularEmbed (hexLeft em))) um < η_s / 3 := by
      rw [dist_comm]; exact lt_trans hdist_um (by
        have h1 : η_dir ≤ η_s / 3 := (min_le_left _ _).trans (min_le_right _ _)
        linarith)
    have ht1 := dist_triangle wm (dir ((δ : ℂ) * triangularEmbed (hexLeft em))) wA
    have ht2 := dist_triangle (dir ((δ : ℂ) * triangularEmbed (hexLeft em))) um wA
    linarith
  refine ⟨S.schoenflies wA, ⟨wA, hwA, rfl⟩, ?_⟩
  rw [← S.schoenflies.apply_symm_apply ((δ : ℂ) * triangularEmbed (hexLeft em))]
  exact hη_s wm (mem_closedBall_zero_iff.mpr
      (by linarith [(abs_lt.mp hnorm_m).2, min_le_left (1 / 4 : ℝ) (η_s / 3)]))
    wA (Metric.closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hwA_sph))
    hwm_dist_wA


end CardyChart

end PaperLib.Probability
