module

public import PaperLib.Geometry.StrebelDessinModuli.GluedManifold

/-!
# Topology of the Glued Surface

Proves that `GluedSurface D` is Hausdorff (`T2Space`), second-countable
(`SecondCountableTopology`), compact (`CompactSpace`), and connected (`ConnectedSpace`), making
`GluedSurface D` a compact connected Riemann surface.

## Main declarations

* `TauCeti.RiemannSurface.GluedSurface.instT2Space`
* `TauCeti.RiemannSurface.GluedSurface.instFiniteGluedChartIdx`
* `TauCeti.RiemannSurface.GluedSurface.instSecondCountableTopology`
* `TauCeti.RiemannSurface.GluedSurface.instCompactSpace`
* `TauCeti.RiemannSurface.GluedSurface.instPreconnectedSpace`
* `TauCeti.RiemannSurface.GluedSurface.instNonempty`
* `TauCeti.RiemannSurface.GluedSurface.instConnectedSpace`
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace TauCeti.RiemannSurface

namespace GluedSurface

variable (D : GluedRibbon)

/-! ### 1. Hausdorff Separation and Second Countability -/

/-- Minimum face perimeter across all faces of `D.G`. -/
private def minFacePerim : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr
    (let ⟨d⟩ := D.nonemptyD; ⟨D.G.faceOf d⟩)) D.facePerim

private theorem minFacePerim_pos : 0 < minFacePerim D := by
  rw [minFacePerim, Finset.lt_inf'_iff]; intro f _; exact D.facePerim_pos f

private theorem minFacePerim_le (f : D.G.Face) : minFacePerim D ≤ D.facePerim f :=
  Finset.inf'_le D.facePerim (Finset.mem_univ f)

/-- For `0 < r < 1` and `ε = (-log r) * minFacePerim / (4π)`, every `faceCoord d ζ` with
`ζ.im < ε` has `r < ‖faceCoord d ζ‖`. -/
private theorem lt_norm_faceCoord_of_im_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {d : D.G.D} {ζ : ℂ}
    (hlt : ζ.im < (-Real.log r) * minFacePerim D / (4 * Real.pi)) :
    r < ‖D.faceCoord d ζ‖ := by
  rw [D.norm_faceCoord, ← Real.exp_log hr0, Real.exp_lt_exp]
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hL : minFacePerim D ≤ D.facePerim (D.G.faceOf d) := minFacePerim_le D _
  have hLpos : 0 < D.facePerim (D.G.faceOf d) := D.facePerim_pos _
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 2 * Real.pi / D.facePerim (D.G.faceOf d) * ζ.im <
      2 * Real.pi / D.facePerim (D.G.faceOf d) *
        ((-Real.log r) * minFacePerim D / (4 * Real.pi)) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have h2 : 2 * Real.pi / D.facePerim (D.G.faceOf d) *
      ((-Real.log r) * minFacePerim D / (4 * Real.pi)) ≤ (-Real.log r) / 2 := by
    have hsimp : 2 * Real.pi / D.facePerim (D.G.faceOf d) *
        ((-Real.log r) * minFacePerim D / (4 * Real.pi)) =
        ((-Real.log r) / 2) * (minFacePerim D / D.facePerim (D.G.faceOf d)) := by
      field_simp [hpi.ne', hLpos.ne']; ring
    rw [hsimp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hLpos).mpr hL)
  linarith

/-- Separating open neighborhoods for a face point and an edge point. -/
private theorem sep_face_edge (f : D.G.Face) (z : ℂ) (hz : ‖z‖ < 1)
    (e : D.G.Edge) (t : ℝ) (ht : 0 < t ∧ t < D.w e) :
    ∃ U V : Set (GluedSurface D), IsOpen U ∧ IsOpen V ∧
      GluedSurface.face f z hz ∈ U ∧ GluedSurface.edge e t ht ∈ V ∧ Disjoint U V := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hzr : ‖z‖ < r := by dsimp only [r]; linarith
  let ε : ℝ := (-Real.log r) * minFacePerim D / (4 * Real.pi)
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    have := minFacePerim_pos D; have := Real.pi_pos; positivity
  let U₀ : Set (chartDom D (.face f)) := {u | ‖u.1‖ < r}
  let V₀ : Set (chartDom D (.edge e)) := {ζ | |ζ.1.im| < ε}
  have hU₀ : IsOpen U₀ := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hV₀ : IsOpen V₀ :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val))
      continuous_const
  refine ⟨faceEmbed D f '' U₀, edgeEmbed D e '' V₀,
    isOpenMap_gluedEmbed D (.face f) U₀ hU₀, isOpenMap_gluedEmbed D (.edge e) V₀ hV₀,
    ⟨⟨z, mem_ball_zero_iff.mpr hz⟩, hzr, rfl⟩,
    ⟨⟨(t : ℂ), by rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht⟩,
      by simp [V₀, hε_pos], edgeEmbed_of_im_zero D e _ (by simp)⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨ζ, hζ, heq⟩
  rw [faceEmbed_apply] at heq
  have hζ' : |ζ.1.im| < ε := hζ
  rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
  · rw [edgeEmbed_of_im_neg D e ζ hneg] at heq
    have hnorm := congrArg norm (GluedSurface.face.inj heq).2
    have hlt := lt_norm_faceCoord_of_im_lt D hr0 hr1 (d := D.G.edgeRev (D.edgeCanonDart e))
      (ζ := (D.w e : ℂ) - ζ.1) (by
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
        have := (abs_lt.mp hζ').1; dsimp only [ε] at this; linarith)
    have hu' : ‖u.1‖ < r := hu
    linarith
  · rw [edgeEmbed_of_im_zero D e ζ hzero] at heq; exact nomatch heq
  · rw [edgeEmbed_of_im_pos D e ζ hpos] at heq
    have hnorm := congrArg norm (GluedSurface.face.inj heq).2
    have hlt := lt_norm_faceCoord_of_im_lt D hr0 hr1 (d := D.edgeCanonDart e) (ζ := ζ.1)
      (abs_lt.mp hζ').2
    have hu' : ‖u.1‖ < r := hu
    linarith

/-- Separating open neighborhoods for a face point and a vertex. -/
private theorem sep_face_vert (f : D.G.Face) (z : ℂ) (hz : ‖z‖ < 1) (v : D.G.Vertex) :
    ∃ U V : Set (GluedSurface D), IsOpen U ∧ IsOpen V ∧
      GluedSurface.face f z hz ∈ U ∧ GluedSurface.vertex v ∈ V ∧ Disjoint U V := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hzr : ‖z‖ < r := by dsimp only [r]; linarith
  let ε : ℝ := min (D.flatRad / 2) ((-Real.log r) * minFacePerim D / (4 * Real.pi))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    have := minFacePerim_pos D; have := Real.pi_pos; have := D.flatRad_pos
    exact lt_min (by positivity) (by positivity)
  let ρ : ℝ := ε ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hε_pos _
  let U₀ : Set (chartDom D (.face f)) := {u | ‖u.1‖ < r}
  let V₀ : Set (chartDom D (.vert v)) := {w | ‖w.1‖ < ρ}
  have hU₀ : IsOpen U₀ := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hV₀ : IsOpen V₀ := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  refine ⟨faceEmbed D f '' U₀, vertEmbed D v '' V₀,
    isOpenMap_gluedEmbed D (.face f) U₀ hU₀, isOpenMap_gluedEmbed D (.vert v) V₀ hV₀,
    ⟨⟨z, mem_ball_zero_iff.mpr hz⟩, hzr, rfl⟩,
    ⟨⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩, by simp [V₀, hρ_pos], vertEmbed_zero D v⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, heq⟩
  rw [faceEmbed_apply] at heq
  rcases exists_vert_decomp D v w with hw0 | ⟨j, t, ht, hwt⟩ | ⟨j, ζ, hζ, hwζ⟩
  · rw [vertEmbed_eq_vertex_of_val_zero D hw0] at heq; exact nomatch heq
  · rw [vertEmbed_eq_ray_of_val D j ht hwt] at heq
    exact absurd heq (dartEdgePoint_ne_face D _ _ f u.1 _)
  · rw [vertEmbed_eq_sector_of_val D j hζ hwζ] at heq
    have hnorm := congrArg norm (GluedSurface.face.inj heq).2
    have hζ_norm : ‖ζ‖ < ε := by
      have hw' : ‖ζ‖ ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ)) <
          ε ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ)) := by
        simpa [V₀, ρ, hwζ, norm_sectorCoord j hζ] using hw
      have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by exact_mod_cast D.G.vertexDegree_pos v
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg ζ) _) hw'
        (by positivity : (0 : ℝ) < (D.G.vertexDegree v : ℝ) / 2)
      rwa [← Real.rpow_mul (norm_nonneg ζ), ← Real.rpow_mul hε_pos.le,
        show (2 : ℝ) / (D.G.vertexDegree v : ℝ) * ((D.G.vertexDegree v : ℝ) / 2) = 1 by
          field_simp [hkpos.ne'], Real.rpow_one, Real.rpow_one] at h1
    have him_lt : ζ.im < (-Real.log r) * minFacePerim D / (4 * Real.pi) :=
      lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm ζ))
        (lt_of_lt_of_le hζ_norm (min_le_right _ _))
    have hlt := lt_norm_faceCoord_of_im_lt D hr0 hr1 (d := D.vertDart v j) him_lt
    have hu' : ‖u.1‖ < r := hu
    linarith

/-- Separating open neighborhoods for an edge point and a vertex. -/
private theorem sep_edge_vert (e : D.G.Edge) (t : ℝ) (ht : 0 < t ∧ t < D.w e) (v : D.G.Vertex) :
    ∃ U V : Set (GluedSurface D), IsOpen U ∧ IsOpen V ∧
      GluedSurface.edge e t ht ∈ U ∧ GluedSurface.vertex v ∈ V ∧ Disjoint U V := by
  let ε : ℝ := min (t / 2) (min ((D.w e - t) / 2) (D.flatRad / 2))
  have hε_pos : 0 < ε := lt_min (by linarith [ht.1])
    (lt_min (by linarith [ht.2]) (by linarith [D.flatRad_pos]))
  have hε_t : ε ≤ t / 2 := min_le_left _ _
  have hε_wt : ε ≤ (D.w e - t) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  let ρ : ℝ := (ε / 2) ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by linarith) _
  let U₀ : Set (chartDom D (.edge e)) := {ζ | ‖ζ.1 - (t : ℂ)‖ < ε / 2}
  let V₀ : Set (chartDom D (.vert v)) := {w | ‖w.1‖ < ρ}
  have hU₀ : IsOpen U₀ :=
    isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const
  have hV₀ : IsOpen V₀ := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  refine ⟨edgeEmbed D e '' U₀, vertEmbed D v '' V₀,
    isOpenMap_gluedEmbed D (.edge e) U₀ hU₀, isOpenMap_gluedEmbed D (.vert v) V₀ hV₀,
    ⟨⟨(t : ℂ), by rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht⟩,
      by simp [U₀, hε_pos], edgeEmbed_of_im_zero D e _ (by simp)⟩,
    ⟨⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩, by simp [V₀, hρ_pos], vertEmbed_zero D v⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨ζ, hζ, rfl⟩ ⟨w, hw, heq⟩
  have hre_dist : |ζ.1.re - t| < ε / 2 := by
    have h1 := Complex.abs_re_le_norm (ζ.1 - (t : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    exact lt_of_le_of_lt h1 hζ
  have hre_lo : ε / 2 < ζ.1.re := by linarith [(abs_lt.mp hre_dist).1]
  have hre_hi : ε / 2 < D.w e - ζ.1.re := by linarith [(abs_lt.mp hre_dist).2]
  have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by exact_mod_cast D.G.vertexDegree_pos v
  have hrpow_inv : ∀ x : ℝ, 0 ≤ x →
      x ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ)) < ρ → x < ε / 2 := fun x hx0 hlt ↦ by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hx0 _) hlt
      (by positivity : (0 : ℝ) < (D.G.vertexDegree v : ℝ) / 2)
    rwa [← Real.rpow_mul hx0, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ ε / 2),
      show (2 : ℝ) / (D.G.vertexDegree v : ℝ) * ((D.G.vertexDegree v : ℝ) / 2) = 1 by
        field_simp [hkpos.ne'], Real.rpow_one, Real.rpow_one] at h1
  rcases exists_vert_decomp D v w with hw0 | ⟨j, s, hs, hws⟩ | ⟨j, ζ₂, hζ₂, hwζ⟩
  · rw [vertEmbed_eq_vertex_of_val_zero D hw0] at heq
    rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
    · rw [edgeEmbed_of_im_neg D e ζ hneg] at heq; exact nomatch heq
    · rw [edgeEmbed_of_im_zero D e ζ hzero] at heq; exact nomatch heq
    · rw [edgeEmbed_of_im_pos D e ζ hpos] at heq; exact nomatch heq
  · have hs_lt : s < ε / 2 := by
      refine hrpow_inv s hs.1.le ?_
      have hn : ‖w.1‖ = s ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ)) := by
        rw [hws, sectorCoord_ofReal_pos j hs.1, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos hs.1 _).le, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa [V₀, hn] using hw
    rw [vertEmbed_eq_ray_of_val D j hs hws] at heq
    rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
    · rw [edgeEmbed_of_im_neg D e ζ hneg] at heq
      exact absurd heq (dartEdgePoint_ne_face D _ _ _ _ _)
    · rw [edgeEmbed_of_im_zero D e ζ hzero] at heq
      by_cases hc : D.vertDart v j = D.edgeCanonDart (D.G.edgeOf (D.vertDart v j))
      · rw [dartEdgePoint_of_eq D hc] at heq
        linarith [(GluedSurface.edge.inj heq).2]
      · rw [dartEdgePoint_of_ne D hc] at heq
        have hinj := GluedSurface.edge.inj heq
        have hwe : D.w (D.G.edgeOf (D.vertDart v j)) = D.w e := congrArg D.w hinj.1
        linarith [hinj.2]
    · rw [edgeEmbed_of_im_pos D e ζ hpos] at heq
      exact absurd heq (dartEdgePoint_ne_face D _ _ _ _ _)
  · have hζ₂_lt : ‖ζ₂‖ < ε / 2 := hrpow_inv ‖ζ₂‖ (norm_nonneg _)
      (by simpa [V₀, hwζ, norm_sectorCoord j hζ₂] using hw)
    have hre2_abs : |ζ₂.re| < ε / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm ζ₂) hζ₂_lt
    have hre2_rad : |ζ₂.re| < D.flatRad := lt_of_le_of_lt (Complex.abs_re_le_norm ζ₂) hζ₂.1
    rw [vertEmbed_eq_sector_of_val D j hζ₂ hwζ] at heq
    set d := D.edgeCanonDart e; set d' := D.G.edgeRev d
    have hde : D.G.edgeOf d = e := D.edgeOf_edgeCanonDart e
    have hd'e : D.G.edgeOf d' = e := by rw [D.G.edgeOf_edgeRev, hde]
    rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
    · rw [edgeEmbed_of_im_neg D e ζ hneg] at heq
      have hinj := GluedSurface.face.inj heq
      have hre1 : 0 < ((D.w e : ℂ) - ζ.1).re ∧
          ((D.w e : ℂ) - ζ.1).re < D.w (D.G.edgeOf d') := by
        rw [hd'e]; simp only [Complex.sub_re, Complex.ofReal_re]
        exact ⟨by linarith [ζ.2.2], by linarith [ζ.2.1]⟩
      rcases D.faceCoord_eq_edge_vert hinj.1.symm hre1 hre2_rad hinj.2.symm with
        ⟨_, hζ_eq⟩ | ⟨_, hζ_eq⟩
      · have hre := congrArg Complex.re hζ_eq
        simp only [Complex.sub_re, Complex.ofReal_re] at hre
        linarith [(abs_lt.mp hre2_abs).2]
      · have hre := congrArg Complex.re hζ_eq
        simp only [D.G.edgeOf_edgeRev, D.edgeOf_edgeCanonDart,
          Complex.sub_re, Complex.ofReal_re] at hre
        linarith [(abs_lt.mp hre2_abs).1]
    · rw [edgeEmbed_of_im_zero D e ζ hzero] at heq; exact nomatch heq
    · rw [edgeEmbed_of_im_pos D e ζ hpos] at heq
      have hinj := GluedSurface.face.inj heq
      have hre1 : 0 < ζ.1.re ∧ ζ.1.re < D.w (D.G.edgeOf d) := by rw [hde]; exact ζ.2
      rcases D.faceCoord_eq_edge_vert hinj.1.symm hre1 hre2_rad hinj.2.symm with
        ⟨_, hζ_eq⟩ | ⟨_, hζ_eq⟩
      · have hre := congrArg Complex.re hζ_eq
        linarith [(abs_lt.mp hre2_abs).2]
      · have hre := congrArg Complex.re hζ_eq
        simp only [D.edgeOf_edgeCanonDart, Complex.sub_re, Complex.ofReal_re] at hre
        linarith [(abs_lt.mp hre2_abs).1]

/-- `GluedSurface D` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (GluedSurface D) where
  t2 x y hxy := by
    cases x with
    | face f₁ z₁ hz₁ =>
      cases y with
      | face f₂ z₂ hz₂ =>
        by_cases hf : f₁ = f₂
        · subst hf
          have hne : (⟨z₁, mem_ball_zero_iff.mpr hz₁⟩ : chartDom D (.face f₁)) ≠
              ⟨z₂, mem_ball_zero_iff.mpr hz₂⟩ := fun heq ↦ hxy (by cases heq; rfl)
          obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := t2_separation hne
          exact ⟨faceEmbed D f₁ '' U, faceEmbed D f₁ '' V,
            isOpenMap_gluedEmbed D (.face f₁) U hU, isOpenMap_gluedEmbed D (.face f₁) V hV,
            ⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩,
            Set.disjoint_image_of_injective (faceEmbed_injective D f₁) hdisj⟩
        · refine ⟨range (faceEmbed D f₁), range (faceEmbed D f₂),
            (isOpenEmbedding_gluedEmbed D (.face f₁)).isOpen_range,
            (isOpenEmbedding_gluedEmbed D (.face f₂)).isOpen_range,
            ⟨⟨z₁, mem_ball_zero_iff.mpr hz₁⟩, rfl⟩, ⟨⟨z₂, mem_ball_zero_iff.mpr hz₂⟩, rfl⟩, ?_⟩
          rw [Set.disjoint_left]; rintro _ ⟨u₁, rfl⟩ ⟨u₂, heq⟩
          exact hf (GluedSurface.face.inj heq).1.symm
      | edge e t ht => exact sep_face_edge D f₁ z₁ hz₁ e t ht
      | vertex v => exact sep_face_vert D f₁ z₁ hz₁ v
    | edge e₁ t₁ ht₁ =>
      cases y with
      | face f z hz =>
        obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := sep_face_edge D f z hz e₁ t₁ ht₁
        exact ⟨V, U, hV, hU, h2, h1, hdisj.symm⟩
      | edge e₂ t₂ ht₂ =>
        by_cases he : e₁ = e₂
        · subst he
          let ζ₁ : chartDom D (.edge e₁) :=
            ⟨(t₁ : ℂ), by rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht₁⟩
          let ζ₂ : chartDom D (.edge e₁) :=
            ⟨(t₂ : ℂ), by rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht₂⟩
          have hne : ζ₁ ≠ ζ₂ := fun heq ↦ hxy (by
            have ht_eq : t₁ = t₂ := by simpa [ζ₁, ζ₂] using congrArg (fun u ↦ u.1.re) heq
            subst ht_eq; rfl)
          obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := t2_separation hne
          exact ⟨edgeEmbed D e₁ '' U, edgeEmbed D e₁ '' V,
            isOpenMap_gluedEmbed D (.edge e₁) U hU, isOpenMap_gluedEmbed D (.edge e₁) V hV,
            ⟨ζ₁, h1, edgeEmbed_of_im_zero D e₁ ζ₁ (by simp [ζ₁])⟩,
            ⟨ζ₂, h2, edgeEmbed_of_im_zero D e₁ ζ₂ (by simp [ζ₂])⟩,
            Set.disjoint_image_of_injective (edgeEmbed_injective D e₁) hdisj⟩
        · exact ⟨range (edgeEmbed D e₁), range (edgeEmbed D e₂),
            (isOpenEmbedding_gluedEmbed D (.edge e₁)).isOpen_range,
            (isOpenEmbedding_gluedEmbed D (.edge e₂)).isOpen_range,
            ⟨⟨(t₁ : ℂ), by rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht₁⟩,
              edgeEmbed_of_im_zero D e₁ _ (by simp)⟩,
            ⟨⟨(t₂ : ℂ), by rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht₂⟩,
              edgeEmbed_of_im_zero D e₂ _ (by simp)⟩,
            disjoint_range_edgeEmbed D he⟩
      | vertex v => exact sep_edge_vert D e₁ t₁ ht₁ v
    | vertex v₁ =>
      cases y with
      | face f z hz =>
        obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := sep_face_vert D f z hz v₁
        exact ⟨V, U, hV, hU, h2, h1, hdisj.symm⟩
      | edge e t ht =>
        obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := sep_edge_vert D e t ht v₁
        exact ⟨V, U, hV, hU, h2, h1, hdisj.symm⟩
      | vertex v₂ =>
        have hne : v₁ ≠ v₂ := fun heq ↦ hxy (by rw [heq])
        exact ⟨range (vertEmbed D v₁), range (vertEmbed D v₂),
          (isOpenEmbedding_gluedEmbed D (.vert v₁)).isOpen_range,
          (isOpenEmbedding_gluedEmbed D (.vert v₂)).isOpen_range,
          ⟨⟨0, Metric.mem_ball_self (D.vertRad_pos v₁)⟩, vertEmbed_zero D v₁⟩,
          ⟨⟨0, Metric.mem_ball_self (D.vertRad_pos v₂)⟩, vertEmbed_zero D v₂⟩,
          disjoint_range_vertEmbed D hne⟩

/-- `GluedChartIdx D.G` is finite. -/
instance instFiniteGluedChartIdx : Finite (GluedChartIdx D.G) := by
  let e : GluedChartIdx D.G ≃ D.G.Face ⊕ D.G.Edge ⊕ D.G.Vertex := {
    toFun := fun | .face f => Sum.inl f | .edge e => Sum.inr (Sum.inl e)
                 | .vert v => Sum.inr (Sum.inr v)
    invFun := fun | Sum.inl f => .face f | Sum.inr (Sum.inl e) => .edge e
                  | Sum.inr (Sum.inr v) => .vert v
    left_inv := fun | .face _ => rfl | .edge _ => rfl | .vert _ => rfl
    right_inv := fun | Sum.inl _ => rfl | Sum.inr (Sum.inl _) => rfl
                     | Sum.inr (Sum.inr _) => rfl
  }
  exact Finite.of_equiv _ e.symm

/-- `GluedSurface D` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology (GluedSurface D) := by
  let b : Set (Set (GluedSurface D)) :=
    ⋃ idx : GluedChartIdx D.G,
      (fun s : Set (chartDom D idx) ↦ gluedEmbed D idx '' s) ''
        TopologicalSpace.countableBasis (chartDom D idx)
  have hcount : b.Countable := Set.countable_iUnion fun idx ↦
    (TopologicalSpace.countable_countableBasis (chartDom D idx)).image _
  have hbasis : TopologicalSpace.IsTopologicalBasis b := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U hU
      rw [Set.mem_iUnion] at hU
      obtain ⟨idx, s, hs, rfl⟩ := hU
      exact isOpenMap_gluedEmbed D idx s (TopologicalSpace.isOpen_of_mem_countableBasis hs)
    · intro x U hxU hU
      obtain ⟨idx, y, rfl⟩ := gluedEmbed_jointly_surjective D x
      have hy : y ∈ gluedEmbed D idx ⁻¹' U := hxU
      have hpre : IsOpen (gluedEmbed D idx ⁻¹' U) := hU.preimage (continuous_gluedEmbed D idx)
      obtain ⟨s, hs_mem, hys, hs_sub⟩ :=
        (TopologicalSpace.isBasis_countableBasis (chartDom D idx)).isOpen_iff.mp hpre y hy
      refine ⟨gluedEmbed D idx '' s, Set.mem_iUnion.mpr ⟨idx, s, hs_mem, rfl⟩, ⟨y, hys, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩; exact hs_sub hz
  exact hbasis.secondCountableTopology hcount

/-! ### 2. Compactness and Connectedness -/

private theorem faceOf_facePerm_pow_eq (n : ℕ) (d : D.G.D) :
    D.G.faceOf ((D.G.facePerm ^ n) d) = D.G.faceOf d := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, D.G.faceOf_facePerm, ih]

private theorem dartOffset_faceCanonDart (f : D.G.Face) :
    D.dartOffset (D.faceCanonDart f) = 0 := by
  have hdeg_pos : 0 < D.G.faceDegree f := D.G.faceDegree_pos f
  have hper : Function.minimalPeriod D.G.facePerm (D.faceCanonDart f) = D.G.faceDegree f := by
    rw [← D.G.faceDegree_faceOf_eq_minimalPeriod, D.faceOf_faceCanonDart]
  set m := D.G.faceDegree f - 1
  set d := (D.G.facePerm ^ m) (D.faceCanonDart f)
  have hstep : D.G.facePerm d = D.faceCanonDart f := by
    dsimp only [d]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show m + 1 = D.G.faceDegree f by omega, ← hper]
    exact Function.iterate_minimalPeriod
  rcases D.dartOffset_facePerm d with hadd | ⟨h0, _⟩
  · exfalso
    rw [hstep] at hadd
    by_cases hm0 : m = 0
    · have hd0 : d = D.faceCanonDart f := by dsimp only [d]; rw [hm0, pow_zero]; rfl
      rw [hd0] at hadd
      linarith [D.w_pos (D.G.edgeOf (D.faceCanonDart f))]
    · have hf0 : D.G.faceOf (D.faceCanonDart f) = D.G.faceOf d := by
        rw [D.faceOf_faceCanonDart, faceOf_facePerm_pow_eq, D.faceOf_faceCanonDart]
      have hidx0 : D.dartIdx (D.faceCanonDart f) = 0 :=
        D.dartIdx_eq_of_facePerm_pow (D.faceOf_faceCanonDart f) hdeg_pos rfl
      have hidxm : D.dartIdx d = m :=
        D.dartIdx_eq_of_facePerm_pow
          (by rw [faceOf_facePerm_pow_eq, D.faceOf_faceCanonDart]) (by omega) rfl
      have hlt : D.dartIdx (D.faceCanonDart f) < D.dartIdx d := by omega
      have hle := D.dartOffset_add_w_le_of_dartIdx_lt hf0 hlt
      linarith [D.w_pos (D.G.edgeOf (D.faceCanonDart f)), D.w_pos (D.G.edgeOf d)]
  · rwa [hstep] at h0

private theorem dartOffset_facePerm_pow (f : D.G.Face) :
    ∀ m < D.G.faceDegree f,
      D.dartOffset ((D.G.facePerm ^ m) (D.faceCanonDart f)) =
        ∑ j ∈ Finset.range m,
          D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f))) := by
  intro m
  induction m with
  | zero => intro _; simpa using dartOffset_faceCanonDart D f
  | succ k ih =>
    intro hk
    set dk := (D.G.facePerm ^ k) (D.faceCanonDart f)
    have ihk := ih (by omega)
    have hnext : (D.G.facePerm ^ (k + 1)) (D.faceCanonDart f) = D.G.facePerm dk := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hnext, Finset.sum_range_succ, ← ihk]
    rcases D.dartOffset_facePerm dk with hadd | ⟨_, hsum⟩
    · exact hadd
    · exfalso
      have hfk : D.G.faceOf dk = f := by
        rw [faceOf_facePerm_pow_eq, D.faceOf_faceCanonDart]
      rw [hfk, D.facePerim_eq_sum_range, ihk] at hsum
      have hsum' : ∑ j ∈ Finset.range (k + 1),
          D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f))) =
          ∑ j ∈ Finset.range (D.G.faceDegree f),
            D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f))) := by
        rw [Finset.sum_range_succ]; exact hsum
      have hsub : Finset.range (k + 1) ⊂ Finset.range (D.G.faceDegree f) := by
        rw [Finset.ssubset_iff_of_subset (Finset.range_mono (Nat.le_of_lt hk))]
        exact ⟨k + 1, Finset.mem_range.mpr hk, by simp⟩
      have hlt : ∑ j ∈ Finset.range (k + 1),
          D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f))) <
          ∑ j ∈ Finset.range (D.G.faceDegree f),
            D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f))) := by
        obtain ⟨j₀, hj₀_in, hj₀_not⟩ := Finset.exists_of_ssubset hsub
        have hsub_erase : Finset.range (k + 1) ⊆ (Finset.range (D.G.faceDegree f)).erase j₀ :=
          fun x hx ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hj₀_not (heq ▸ hx), hsub.1 hx⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j ↦ D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f))))
          hsub_erase (fun _ _ _ ↦ (D.w_pos _).le)
        have hadd := Finset.add_sum_erase (Finset.range (D.G.faceDegree f))
          (fun j ↦ D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f)))) hj₀_in
        linarith [D.w_pos (D.G.edgeOf ((D.G.facePerm ^ j₀) (D.faceCanonDart f)))]
      linarith

/-- Partition of `[0, facePerim f)` by the dart intervals `[dartOffset d, dartOffset d + w e)`. -/
private theorem exists_dart_offset_mem (f : D.G.Face) {s : ℝ}
    (hs0 : 0 ≤ s) (hsL : s < D.facePerim f) :
    ∃ d : D.G.D, D.G.faceOf d = f ∧
      D.dartOffset d ≤ s ∧ s < D.dartOffset d + D.w (D.G.edgeOf d) := by
  let F : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.range n, D.w (D.G.edgeOf ((D.G.facePerm ^ j) (D.faceCanonDart f)))
  have hstep : ∀ N : ℕ, s < F N → ∃ m < N, F m ≤ s ∧ s < F (m + 1) := by
    intro N
    induction N with
    | zero => intro h0; simp only [F, Finset.range_zero, Finset.sum_empty] at h0; linarith
    | succ n ih =>
      intro hn
      by_cases hlt : s < F n
      · obtain ⟨m, hm, h1, h2⟩ := ih hlt; exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
      · exact ⟨n, Nat.lt_succ_self n, not_lt.mp hlt, hn⟩
  have hsF : s < F (D.G.faceDegree f) := by
    dsimp only [F]; rw [← D.facePerim_eq_sum_range f]; exact hsL
  obtain ⟨m, hm, h1, h2⟩ := hstep (D.G.faceDegree f) hsF
  set d := (D.G.facePerm ^ m) (D.faceCanonDart f)
  refine ⟨d, by rw [faceOf_facePerm_pow_eq, D.faceOf_faceCanonDart], ?_, ?_⟩
  · rw [dartOffset_facePerm_pow D f m hm]; exact h1
  · rw [dartOffset_facePerm_pow D f m hm]
    simpa only [F, Finset.sum_range_succ] using h2

/-- Every nonzero point `z` in `B(0, 1)` admits a `faceCoord d ζ` lift on face `f` with
`0 ≤ ζ.re < w (edgeOf d)` and `ζ.im = -(L(f) / 2π) * log ‖z‖`. -/
private theorem exists_faceCoord_lift (f : D.G.Face) {z : ℂ} (hz0 : z ≠ 0) :
    ∃ (d : D.G.D) (ζ : ℂ), D.G.faceOf d = f ∧
      0 ≤ ζ.re ∧ ζ.re < D.w (D.G.edgeOf d) ∧
      ζ.im = -(D.facePerim f / (2 * Real.pi)) * Real.log ‖z‖ ∧
      D.faceCoord d ζ = z := by
  set L := D.facePerim f
  have hLpos : 0 < L := D.facePerim_pos f
  have hpi : 0 < Real.pi := Real.pi_pos
  set α : ℝ := z.arg
  set θ : ℝ := if 0 ≤ α then α else α + 2 * Real.pi
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg z]
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp only [θ]; split_ifs with h
    · linarith [Complex.arg_le_pi z]
    · linarith
  have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp ((α : ℂ) * Complex.I) := by
    dsimp only [θ]; split_ifs
    · rw [mul_comm]
    · push_cast; rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * ↑Real.pi),
        Complex.exp_two_pi_mul_I, mul_one, mul_comm]
  set s : ℝ := L / (2 * Real.pi) * θ
  have hs0 : 0 ≤ s := by positivity
  have hsL : s < L := by
    dsimp only [s]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨d, hdf, hlo, hhi⟩ := exists_dart_offset_mem D f hs0 hsL
  set u : ℝ := s - D.dartOffset d
  set y : ℝ := -(L / (2 * Real.pi)) * Real.log ‖z‖
  set ζ : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  refine ⟨d, ζ, hdf, by simp [ζ, u, hlo], by simp [ζ, u]; linarith, by simp [ζ], ?_⟩
  rw [faceCoord_eq D, dartPhase_eq D, hdf, ← Complex.exp_add]
  have harg_eq : Complex.I * ((2 * Real.pi / L * D.dartOffset d : ℝ) : ℂ) +
      Complex.I * ((2 * Real.pi / L : ℝ) : ℂ) * ζ =
      Complex.I * (θ : ℂ) + (Real.log ‖z‖ : ℂ) := by
    have hsum : (D.dartOffset d : ℂ) + (u : ℂ) = (s : ℂ) := by exact_mod_cast add_sub_cancel _ _
    have hsC : ((2 * Real.pi / L : ℝ) : ℂ) * (s : ℂ) = (θ : ℂ) := by
      exact_mod_cast (show 2 * Real.pi / L * (L / (2 * Real.pi) * θ) = θ by
        field_simp [hLpos.ne', hpi.ne'])
    have hyC : ((2 * Real.pi / L : ℝ) : ℂ) * (y : ℂ) = -(Real.log ‖z‖ : ℂ) := by
      exact_mod_cast (show 2 * Real.pi / L * (-(L / (2 * Real.pi)) * Real.log ‖z‖) =
        -Real.log ‖z‖ by field_simp [hLpos.ne', hpi.ne'])
    dsimp only [ζ]
    calc Complex.I * ((2 * Real.pi / L * D.dartOffset d : ℝ) : ℂ) +
          Complex.I * ((2 * Real.pi / L : ℝ) : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)
        = Complex.I * (((2 * Real.pi / L : ℝ) : ℂ) * ((D.dartOffset d : ℂ) + (u : ℂ))) +
          (Complex.I * Complex.I) * (((2 * Real.pi / L : ℝ) : ℂ) * (y : ℂ)) := by
            push_cast; ring
      _ = Complex.I * (θ : ℂ) + (-1) * (-(Real.log ‖z‖ : ℂ)) := by
            rw [hsum, hsC, hyC, Complex.I_mul_I]
      _ = Complex.I * (θ : ℂ) + (Real.log ‖z‖ : ℂ) := by ring
  rw [harg_eq, Complex.exp_add, hexp_θ, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr hz0), mul_comm, Complex.norm_mul_exp_arg_mul_I]

private theorem isCompact_preimage_chartDom (idx : GluedChartIdx D.G) {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ (chartDom D idx : Set ℂ)) :
    IsCompact (Subtype.val ⁻¹' K : Set (chartDom D idx)) := by
  refine IsInducing.subtypeVal.isCompact_iff.mpr ?_
  convert hK using 1
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hsub h, h⟩⟩

/-- `GluedSurface D` is compact. -/
instance instCompactSpace : CompactSpace (GluedSurface D) := by
  refine ⟨?_⟩
  let δ : ℝ := D.flatRad / 2
  have hδ_def : δ = D.flatRad / 2 := rfl
  have hδ_pos : 0 < δ := by linarith [D.flatRad_pos, hδ_def]
  let rFace : D.G.Face → ℝ := fun f ↦ Real.exp (-(2 * Real.pi / D.facePerim f) * (δ / 2))
  let Kface : D.G.Face → Set (GluedSurface D) := fun f ↦
    faceEmbed D f '' (Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) (rFace f))
  let Redge : D.G.Edge → Set ℂ := fun e ↦
    {ζ : ℂ | ζ.re ∈ Set.Icc δ (D.w e - δ) ∧ ζ.im ∈ Set.Icc (-δ) δ}
  let Kedge : D.G.Edge → Set (GluedSurface D) := fun e ↦
    edgeEmbed D e '' (Subtype.val ⁻¹' Redge e)
  let ρVert : D.G.Vertex → ℝ := fun v ↦
    (3 * D.flatRad / 4) ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ))
  let Kvert : D.G.Vertex → Set (GluedSurface D) := fun v ↦
    vertEmbed D v '' (Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) (ρVert v))
  have hKf : ∀ f, IsCompact (Kface f) := fun f ↦ by
    have hrf_lt : rFace f < 1 := by
      dsimp only [rFace]; rw [Real.exp_lt_one_iff]
      have hL := D.facePerim_pos f; have hpi := Real.pi_pos
      have hq : 0 < 2 * Real.pi / D.facePerim f := div_pos (mul_pos two_pos hpi) hL
      nlinarith
    have hsub : Metric.closedBall (0 : ℂ) (rFace f) ⊆ (chartDom D (.face f) : Set ℂ) :=
      Metric.closedBall_subset_ball hrf_lt
    exact (isCompact_preimage_chartDom D (.face f) (isCompact_closedBall 0 (rFace f)) hsub).image
      (continuous_gluedEmbed D (.face f))
  have hKe : ∀ e, IsCompact (Kedge e) := fun e ↦ by
    have hRe_eq : Redge e = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Set.Icc δ (D.w e - δ) ×ˢ Set.Icc (-δ) δ) := by
      ext ζ; constructor
      · rintro ⟨hre, him⟩
        exact ⟨(ζ.re, ζ.im), ⟨hre, him⟩, Complex.re_add_im ζ⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        simpa [Redge] using ⟨ha, hb⟩
    have hRe_comp : IsCompact (Redge e) := by
      rw [hRe_eq]
      exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    have hsub : Redge e ⊆ (chartDom D (.edge e) : Set ℂ) := fun ζ hζ ↦
      (mem_chartDom_edge D e ζ).mpr ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
    exact (isCompact_preimage_chartDom D (.edge e) hRe_comp hsub).image
      (continuous_gluedEmbed D (.edge e))
  have hKv : ∀ v, IsCompact (Kvert v) := fun v ↦ by
    have hρ_lt : ρVert v < D.vertRad v := by
      dsimp only [ρVert]; rw [vertRad_eq D]
      have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by exact_mod_cast D.G.vertexDegree_pos v
      exact Real.rpow_lt_rpow (by linarith [D.flatRad_pos]) (by linarith [D.flatRad_pos])
        (by positivity)
    have hsub : Metric.closedBall (0 : ℂ) (ρVert v) ⊆ (chartDom D (.vert v) : Set ℂ) :=
      Metric.closedBall_subset_ball hρ_lt
    exact (isCompact_preimage_chartDom D (.vert v) (isCompact_closedBall 0 (ρVert v)) hsub).image
      (continuous_gluedEmbed D (.vert v))
  have hK_comp : IsCompact ((⋃ f, Kface f) ∪ (⋃ e, Kedge e) ∪ (⋃ v, Kvert v)) :=
    ((isCompact_iUnion hKf).union (isCompact_iUnion hKe)).union (isCompact_iUnion hKv)
  have hcov : Set.univ ⊆ (⋃ f, Kface f) ∪ (⋃ e, Kedge e) ∪ (⋃ v, Kvert v) := fun x _ ↦ by
    cases x with
    | vertex v =>
      right; exact Set.mem_iUnion.mpr ⟨v, ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩,
        by simp [ρVert, Real.rpow_nonneg
          (by linarith [D.flatRad_pos] : (0 : ℝ) ≤ 3 * D.flatRad / 4)],
        vertEmbed_zero D v⟩
    | edge e t ht =>
      by_cases hlo : t < δ
      · right
        set d := D.edgeCanonDart e; set v := D.G.vertexOf d
        obtain ⟨j, hj, _⟩ := D.existsUnique_vertDart d
        have ht_rad : t < D.flatRad := by linarith
        have hmem : sectorCoord (D.G.vertexDegree v) j (t : ℂ) ∈ chartDom D (.vert v) :=
          sectorCoord_mem_vertDom D j (Or.inl ht.1) (by
            simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht_rad)
        refine Set.mem_iUnion.mpr ⟨v, ⟨sectorCoord _ j (t : ℂ), hmem⟩, ?_, ?_⟩
        · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          rw [norm_sectorCoord_of_slitPlane j (Or.inl ht.1), Complex.norm_real,
            Real.norm_of_nonneg ht.1.le]
          have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by
            exact_mod_cast D.G.vertexDegree_pos v
          exact Real.rpow_le_rpow ht.1.le (by linarith) (by positivity)
        · rw [vertEmbed_ray D v j ⟨ht.1, ht_rad⟩ hmem]
          have h1 := dartEdgePoint_congr D (t₁ := t) (t₂ := t)
            (ht₁ := ⟨ht.1, lt_of_lt_of_le ht_rad (D.flatRad_le_w _)⟩)
            (ht₂ := by rw [D.edgeOf_edgeCanonDart]; exact ht) hj rfl
          rw [h1, dartEdgePoint_of_eq D (by rw [D.edgeOf_edgeCanonDart])]
          congr 1; exact D.edgeOf_edgeCanonDart e
      · by_cases hhi : D.w e - δ < t
        · right
          set d' := D.G.edgeRev (D.edgeCanonDart e); set v := D.G.vertexOf d'
          obtain ⟨j, hj, _⟩ := D.existsUnique_vertDart d'
          let s := D.w e - t
          have hs_def : s = D.w e - t := rfl
          have hs_pos : 0 < s := by linarith [ht.2, hs_def]
          have hs_rad : s < D.flatRad := by linarith [hs_def, hδ_def, D.flatRad_pos]
          have hd'e : D.G.edgeOf d' = e := by rw [D.G.edgeOf_edgeRev, D.edgeOf_edgeCanonDart]
          have hmem : sectorCoord (D.G.vertexDegree v) j (s : ℂ) ∈ chartDom D (.vert v) :=
            sectorCoord_mem_vertDom D j (Or.inl hs_pos) (by
              simpa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using hs_rad)
          refine Set.mem_iUnion.mpr ⟨v, ⟨sectorCoord _ j (s : ℂ), hmem⟩, ?_, ?_⟩
          · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
            rw [norm_sectorCoord_of_slitPlane j (Or.inl hs_pos), Complex.norm_real,
              Real.norm_of_nonneg hs_pos.le]
            have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by
              exact_mod_cast D.G.vertexDegree_pos v
            exact Real.rpow_le_rpow hs_pos.le (by linarith [hs_def, hδ_def, D.flatRad_pos])
              (by positivity)
          · rw [vertEmbed_ray D v j ⟨hs_pos, hs_rad⟩ hmem]
            have h1 := dartEdgePoint_congr D (t₁ := s) (t₂ := s)
              (ht₁ := ⟨hs_pos, lt_of_lt_of_le hs_rad (D.flatRad_le_w _)⟩)
              (ht₂ := by rw [hd'e]; exact ⟨hs_pos, by linarith [ht.1, hs_def]⟩) hj rfl
            rw [h1, dartEdgePoint_of_ne D (by rw [hd'e]; exact D.G.edgeRev_ne _)]
            have h_edge_eq : ∀ (e' : D.G.Edge) (u : ℝ) (hu : 0 < u ∧ u < D.w e')
                (he' : e' = e) (hu' : u = t),
                GluedSurface.edge e' u hu = GluedSurface.edge e t ht := by
              rintro _ _ _ rfl rfl; rfl
            exact h_edge_eq _ _ _ hd'e (by rw [hd'e, hs_def]; ring)
        · left; right
          refine Set.mem_iUnion.mpr ⟨e, ⟨(t : ℂ), by rw [mem_chartDom_edge]; simpa using ht⟩,
            ⟨by simp [not_lt.mp hlo, not_lt.mp hhi], by simp [hδ_pos.le]⟩,
            edgeEmbed_of_im_zero D e _ (by simp)⟩
    | face f z hz =>
      by_cases hsmall : ‖z‖ ≤ rFace f
      · left; left
        exact Set.mem_iUnion.mpr ⟨f, ⟨z, mem_ball_zero_iff.mpr hz⟩,
          by simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hsmall,
          rfl⟩
      · have hr_pos : 0 < rFace f := Real.exp_pos _
        have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsmall; linarith
        obtain ⟨d, ζ, hdf, hre0, hre_lt, him_eq, hfc⟩ := exists_faceCoord_lift D f hz0
        have hy_pos : 0 < ζ.im := by
          rw [him_eq]
          have hlog : Real.log ‖z‖ < 0 := Real.log_neg (norm_pos_iff.mpr hz0) hz
          have hLpos := D.facePerim_pos f; have hpi := Real.pi_pos
          nlinarith [div_pos hLpos (mul_pos two_pos hpi)]
        have hy_lt : ζ.im < δ / 2 := by
          rw [him_eq]
          have hlog_gt : -(2 * Real.pi / D.facePerim f) * (δ / 2) < Real.log ‖z‖ := by
            rw [← Real.exp_lt_exp, Real.exp_log (norm_pos_iff.mpr hz0)]
            exact not_le.mp hsmall
          have hLpos := D.facePerim_pos f; have hpi := Real.pi_pos
          have h1 := mul_lt_mul_of_pos_left hlog_gt (div_pos hLpos (mul_pos two_pos hpi))
          have h2 : D.facePerim f / (2 * Real.pi) * (-(2 * Real.pi / D.facePerim f) * (δ / 2)) =
              -(δ / 2) := by field_simp [hLpos.ne', hpi.ne']
          linarith
        set e := D.G.edgeOf d
        by_cases hlo : ζ.re < δ
        · right
          set v := D.G.vertexOf d
          obtain ⟨j, hj, _⟩ := D.existsUnique_vertDart d
          have hnorm_le : ‖ζ‖ ≤ 3 * D.flatRad / 4 := by
            have h1 := Complex.norm_le_abs_re_add_abs_im ζ
            rw [abs_of_nonneg hre0, abs_of_pos hy_pos] at h1; linarith [hδ_def]
          have hnorm_lt : ‖ζ‖ < D.flatRad := by linarith [D.flatRad_pos]
          have hmem := sectorCoord_mem_vertDom D (v := v) j (Or.inr hy_pos.ne') hnorm_lt
          refine Set.mem_iUnion.mpr ⟨v, ⟨sectorCoord _ j ζ, hmem⟩, ?_, ?_⟩
          · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
            rw [norm_sectorCoord_of_slitPlane j (Or.inr hy_pos.ne')]
            have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by
              exact_mod_cast D.G.vertexDegree_pos v
            exact Real.rpow_le_rpow (norm_nonneg ζ) hnorm_le (by positivity)
          · rw [vertEmbed_sector D v j ⟨hnorm_lt, hy_pos⟩ hmem]
            congr 1
            · rw [hj, hdf]
            · rw [hj, hfc]
        · by_cases hhi : D.w e - δ < ζ.re
          · right
            set d₂ := D.G.facePerm d; set v := D.G.vertexOf d₂
            obtain ⟨j, hj, _⟩ := D.existsUnique_vertDart d₂
            set ζ₂ := ζ - (D.w e : ℂ)
            have hre2_neg : ζ₂.re < 0 := by simp [ζ₂]; linarith
            have hre2_gt : -δ < ζ₂.re := by simp [ζ₂]; linarith
            have him2 : ζ₂.im = ζ.im := by simp [ζ₂]
            have hnorm_le : ‖ζ₂‖ ≤ 3 * D.flatRad / 4 := by
              have h1 := Complex.norm_le_abs_re_add_abs_im ζ₂
              rw [abs_of_neg hre2_neg, him2, abs_of_pos hy_pos] at h1; linarith [hδ_def]
            have hnorm_lt : ‖ζ₂‖ < D.flatRad := by linarith [D.flatRad_pos]
            have hmem := sectorCoord_mem_vertDom D (v := v) j
              (Or.inr (him2.symm ▸ hy_pos).ne') hnorm_lt
            refine Set.mem_iUnion.mpr ⟨v, ⟨sectorCoord _ j ζ₂, hmem⟩, ?_, ?_⟩
            · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
              rw [norm_sectorCoord_of_slitPlane j (Or.inr (him2.symm ▸ hy_pos).ne')]
              have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by
                exact_mod_cast D.G.vertexDegree_pos v
              exact Real.rpow_le_rpow (norm_nonneg ζ₂) hnorm_le (by positivity)
            · rw [vertEmbed_sector D v j ⟨hnorm_lt, him2.symm ▸ hy_pos⟩ hmem]
              congr 1
              · rw [hj, D.G.faceOf_facePerm, hdf]
              · rw [hj, D.faceCoord_facePerm, ← hfc]; congr 1; dsimp only [ζ₂, e]; ring
          · left; right
            rcases D.eq_edgeCanonDart_or_edgeRev d with hd_eq | hd_eq
            · have hζ_dom : ζ ∈ chartDom D (.edge e) := by
                rw [mem_chartDom_edge]; exact ⟨by linarith [not_lt.mp hlo], hre_lt⟩
              refine Set.mem_iUnion.mpr ⟨e, ⟨ζ, hζ_dom⟩,
                ⟨⟨not_lt.mp hlo, not_lt.mp hhi⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
              rw [edgeEmbed_of_im_pos D e ⟨ζ, hζ_dom⟩ hy_pos]
              congr 1
              · rw [← hd_eq, hdf]
              · rw [← hd_eq, hfc]
            · set ζ' := (D.w e : ℂ) - ζ
              have hζ'_dom : ζ' ∈ chartDom D (.edge e) := by
                rw [mem_chartDom_edge]; simp only [ζ', Complex.sub_re, Complex.ofReal_re]
                exact ⟨by linarith [hre_lt], by linarith [not_lt.mp hlo]⟩
              refine Set.mem_iUnion.mpr ⟨e, ⟨ζ', hζ'_dom⟩,
                ⟨⟨by simp only [ζ', Complex.sub_re, Complex.ofReal_re]; linarith [not_lt.mp hhi],
                  by simp only [ζ', Complex.sub_re, Complex.ofReal_re]; linarith [not_lt.mp hlo]⟩,
                 ⟨by simp only [ζ', Complex.sub_im, Complex.ofReal_im]; linarith,
                  by simp only [ζ', Complex.sub_im, Complex.ofReal_im]; linarith⟩⟩, ?_⟩
              rw [edgeEmbed_of_im_neg D e ⟨ζ', hζ'_dom⟩ (by simp [ζ', hy_pos])]
              congr 1
              · rw [← hd_eq, hdf]
              · rw [← hd_eq, show (D.w e : ℂ) - ζ' = ζ by dsimp only [ζ']; ring, hfc]
  exact hK_comp.of_isClosed_subset isClosed_univ hcov

private theorem isPreconnected_range_gluedEmbed (idx : GluedChartIdx D.G) :
    IsPreconnected (range (gluedEmbed D idx)) := by
  have hconv : Convex ℝ (chartDom D idx : Set ℂ) := by
    cases idx with
    | face f => exact convex_ball 0 1
    | edge e =>
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have h1 := (mem_chartDom_edge D e z₁).mp hz₁
      have h2 := (mem_chartDom_edge D e z₂).mp hz₂
      apply (mem_chartDom_edge D e _).mpr
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact convex_Ioo 0 (D.w e) h1 h2 ha hb hab
    | vert v => exact convex_ball 0 (D.vertRad v)
  have hpre : IsPreconnected (Set.univ : Set (chartDom D idx)) := by
    have h1 := hconv.isPreconnected
    rw [← Subtype.range_coe (s := (chartDom D idx : Set ℂ)), ← Set.image_univ] at h1
    exact (IsInducing.subtypeVal.isPreconnected_image).mp h1
  simpa only [Set.image_univ] using hpre.image (gluedEmbed D idx)
    (continuous_gluedEmbed D idx).continuousOn

/-- `GluedSurface D` is preconnected. -/
instance instPreconnectedSpace : PreconnectedSpace (GluedSurface D) := by
  obtain ⟨d₀⟩ := D.nonemptyD
  set x₀ : GluedSurface D := GluedSurface.vertex (D.G.vertexOf d₀)
  set C : Set (GluedSurface D) := connectedComponent x₀
  have hsub_of_meet : ∀ (idx : GluedChartIdx D.G) (y : GluedSurface D),
      y ∈ range (gluedEmbed D idx) → y ∈ C → range (gluedEmbed D idx) ⊆ C := fun idx y hyR hyC ↦ by
    have hcomp : connectedComponent y = C := (connectedComponent_eq hyC).symm
    rw [← hcomp]
    exact (isPreconnected_range_gluedEmbed D idx).subset_connectedComponent hyR
  have hvert_sub : ∀ v : D.G.Vertex, GluedSurface.vertex v ∈ C →
      range (vertEmbed D v) ⊆ C := fun v hv ↦
    hsub_of_meet (.vert v) (GluedSurface.vertex v)
      ⟨⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩, vertEmbed_zero D v⟩ hv
  have hedge_bridge : ∀ d : D.G.D,
      GluedSurface.vertex (D.G.vertexOf d) ∈ C →
      range (edgeEmbed D (D.G.edgeOf d)) ⊆ C ∧
        GluedSurface.vertex (D.G.vertexOf (D.G.edgeRev d)) ∈ C := fun d hd ↦ by
    set e := D.G.edgeOf d
    set v₁ := D.G.vertexOf d; set v₂ := D.G.vertexOf (D.G.edgeRev d)
    let s : ℝ := D.flatRad / 2
    have hs_def : s = D.flatRad / 2 := rfl
    have hs_pos : 0 < s := by linarith [D.flatRad_pos, hs_def]
    have hs_rad : s < D.flatRad := by linarith [D.flatRad_pos, hs_def]
    have hs_w : s < D.w e := lt_of_lt_of_le hs_rad (D.flatRad_le_w e)
    obtain ⟨j₁, hj₁, _⟩ := D.existsUnique_vertDart d
    obtain ⟨j₂, hj₂, _⟩ := D.existsUnique_vertDart (D.G.edgeRev d)
    have hsc_slit : (s : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hs_pos)
    have hsc_norm : ‖(s : ℂ)‖ < D.flatRad := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using hs_rad
    have hmem1 := sectorCoord_mem_vertDom D (v := v₁) j₁ hsc_slit hsc_norm
    have hmem2 := sectorCoord_mem_vertDom D (v := v₂) j₂ hsc_slit hsc_norm
    set p₁ : GluedSurface D := dartEdgePoint D d ⟨hs_pos, hs_w⟩
    set p₂ : GluedSurface D := dartEdgePoint D (D.G.edgeRev d)
      (by rw [D.G.edgeOf_edgeRev]; exact ⟨hs_pos, hs_w⟩)
    have hp1_in_v1 : p₁ ∈ range (vertEmbed D v₁) :=
      ⟨⟨sectorCoord _ j₁ (s : ℂ), hmem1⟩, by
        rw [vertEmbed_ray D v₁ j₁ ⟨hs_pos, hs_rad⟩ hmem1]
        exact dartEdgePoint_congr D hj₁ rfl⟩
    have hp2_in_v2 : p₂ ∈ range (vertEmbed D v₂) :=
      ⟨⟨sectorCoord _ j₂ (s : ℂ), hmem2⟩, by
        rw [vertEmbed_ray D v₂ j₂ ⟨hs_pos, hs_rad⟩ hmem2]
        exact dartEdgePoint_congr D hj₂ rfl⟩
    have hdart_in_edge : ∀ (d' : D.G.D) (ht : 0 < s ∧ s < D.w (D.G.edgeOf d')),
        dartEdgePoint D d' ht ∈ range (edgeEmbed D (D.G.edgeOf d')) := fun d' ht ↦ by
      by_cases hc : d' = D.edgeCanonDart (D.G.edgeOf d')
      · rw [dartEdgePoint_of_eq D hc]
        exact ⟨⟨(s : ℂ), by rw [mem_chartDom_edge]; simpa using ht⟩,
          edgeEmbed_of_im_zero D _ _ (by simp)⟩
      · rw [dartEdgePoint_of_ne D hc]
        exact ⟨⟨((D.w (D.G.edgeOf d') - s : ℝ) : ℂ), by
          rw [mem_chartDom_edge, Complex.ofReal_re]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
          edgeEmbed_of_im_zero D _ _ (by simp)⟩
    have hp1_edge : p₁ ∈ range (edgeEmbed D e) := hdart_in_edge d ⟨hs_pos, hs_w⟩
    have hp2_edge : p₂ ∈ range (edgeEmbed D e) := by
      have h2 := hdart_in_edge (D.G.edgeRev d) (by rw [D.G.edgeOf_edgeRev]; exact ⟨hs_pos, hs_w⟩)
      have hrg : range (edgeEmbed D (D.G.edgeOf (D.G.edgeRev d))) = range (edgeEmbed D e) := by
        rw [D.G.edgeOf_edgeRev]
      exact hrg ▸ h2
    have hedge_sub : range (edgeEmbed D e) ⊆ C :=
      hsub_of_meet (.edge e) p₁ hp1_edge (hvert_sub v₁ hd hp1_in_v1)
    have hv2_sub : range (vertEmbed D v₂) ⊆ C :=
      hsub_of_meet (.vert v₂) p₂ hp2_in_v2 (hedge_sub hp2_edge)
    exact ⟨hedge_sub, hv2_sub ⟨⟨0, Metric.mem_ball_self (D.vertRad_pos v₂)⟩, vertEmbed_zero D v₂⟩⟩
  have hall_darts : ∀ d : D.G.D, GluedSurface.vertex (D.G.vertexOf d) ∈ C := by
    have hpre := (D.G.isConnected_iff.mp D.hconn).2
    intro d
    obtain ⟨⟨g, hg⟩, hgd⟩ := hpre.exists_smul_eq d₀ d
    have hinv : ∀ σ ∈ D.G.monodromyGroup,
        ∀ a : D.G.D, GluedSurface.vertex (D.G.vertexOf a) ∈ C ↔
          GluedSurface.vertex (D.G.vertexOf (σ a)) ∈ C := fun σ hσ ↦ by
      rw [D.G.monodromyGroup_def] at hσ
      refine Subgroup.closure_induction (p := fun τ _ ↦ ∀ a : D.G.D,
        GluedSurface.vertex (D.G.vertexOf a) ∈ C ↔
          GluedSurface.vertex (D.G.vertexOf (τ a)) ∈ C) ?_ ?_ ?_ ?_ hσ
      · intro τ hτ a
        rcases hτ with rfl | rfl
        · rw [D.G.vertexOf_rot]
        · exact ⟨fun h ↦ (hedge_bridge a h).2, fun h ↦ by
            simpa [D.G.edgeRev_apply_apply] using (hedge_bridge (D.G.edgeRev a) h).2⟩
      · intro a; rfl
      · intro τ₁ τ₂ _ _ ih1 ih2 a; exact (ih2 a).trans (ih1 (τ₂ a))
      · intro τ _ ih a
        have hτ := ih (τ⁻¹ a)
        have hcancel : τ (τ⁻¹ a) = a := Equiv.apply_symm_apply τ a
        rw [hcancel] at hτ
        exact hτ.symm
    have h1 := (hinv g hg d₀).mp mem_connectedComponent
    have hgd' : g d₀ = d := hgd
    rwa [hgd'] at h1
  have hC_univ : C = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]
    cases x with
    | vertex v =>
      obtain ⟨d, rfl⟩ := D.G.vertexOf_surjective v
      exact hall_darts d
    | edge e t ht =>
      have hedge_sub : range (edgeEmbed D e) ⊆ C := by
        have h1 := (hedge_bridge (D.edgeCanonDart e) (hall_darts _)).1
        rwa [D.edgeOf_edgeCanonDart] at h1
      exact hedge_sub ⟨⟨(t : ℂ), by rw [mem_chartDom_edge]; simpa using ht⟩,
        edgeEmbed_of_im_zero D e _ (by simp)⟩
    | face f z hz =>
      set d := D.faceCanonDart f; set e := D.G.edgeOf d
      have hedge_sub : range (edgeEmbed D e) ⊆ C := (hedge_bridge d (hall_darts d)).1
      set ζ_mid : ℂ := ((D.w e / 2 : ℝ) : ℂ) + Complex.I
      have hζ_dom : ζ_mid ∈ chartDom D (.edge e) := by
        rw [mem_chartDom_edge]; simp only [ζ_mid, Complex.add_re, Complex.ofReal_re,
          Complex.I_re, add_zero]
        exact ⟨by linarith [D.w_pos e], by linarith [D.w_pos e]⟩
      have hface_sub : range (faceEmbed D f) ⊆ C := by
        rcases D.eq_edgeCanonDart_or_edgeRev d with hd | hd
        · have hpt := edgeEmbed_of_im_pos D e ⟨ζ_mid, hζ_dom⟩ (by simp [ζ_mid])
          have hmem_face : edgeEmbed D e ⟨ζ_mid, hζ_dom⟩ ∈ range (faceEmbed D f) := by
            rw [hpt, ← hd]
            refine ⟨⟨D.faceCoord d ζ_mid, mem_ball_zero_iff.mpr
              (D.norm_faceCoord_lt_one d (by simp [ζ_mid]))⟩, ?_⟩
            rw [faceEmbed_apply]; congr 1; exact (D.faceOf_faceCanonDart f).symm
          exact hsub_of_meet (.face f) _ hmem_face (hedge_sub ⟨⟨ζ_mid, hζ_dom⟩, rfl⟩)
        · set ζ_neg : ℂ := ((D.w e / 2 : ℝ) : ℂ) - Complex.I
          have hζ_neg_dom : ζ_neg ∈ chartDom D (.edge e) := by
            rw [mem_chartDom_edge]; simp only [ζ_neg, Complex.sub_re, Complex.ofReal_re,
              Complex.I_re, sub_zero]
            exact ⟨by linarith [D.w_pos e], by linarith [D.w_pos e]⟩
          have hpt := edgeEmbed_of_im_neg D e ⟨ζ_neg, hζ_neg_dom⟩ (by simp [ζ_neg])
          have hmem_face : edgeEmbed D e ⟨ζ_neg, hζ_neg_dom⟩ ∈ range (faceEmbed D f) := by
            rw [hpt, ← hd]
            refine ⟨⟨D.faceCoord d ((D.w e : ℂ) - ζ_neg), mem_ball_zero_iff.mpr
              (D.norm_faceCoord_lt_one d (by simp [ζ_neg]))⟩, ?_⟩
            rw [faceEmbed_apply]; congr 1; exact (D.faceOf_faceCanonDart f).symm
          exact hsub_of_meet (.face f) _ hmem_face (hedge_sub ⟨⟨ζ_neg, hζ_neg_dom⟩, rfl⟩)
      exact hface_sub ⟨⟨z, mem_ball_zero_iff.mpr hz⟩, rfl⟩
  exact ⟨by rw [← hC_univ]; exact isPreconnected_connectedComponent⟩

/-- `GluedSurface D` is nonempty. -/
instance instNonempty : Nonempty (GluedSurface D) :=
  let ⟨d⟩ := D.nonemptyD; ⟨GluedSurface.vertex (D.G.vertexOf d)⟩

/-- `GluedSurface D` is connected. -/
instance instConnectedSpace : ConnectedSpace (GluedSurface D) := ConnectedSpace.mk (instNonempty D)

end GluedSurface

end TauCeti.RiemannSurface
