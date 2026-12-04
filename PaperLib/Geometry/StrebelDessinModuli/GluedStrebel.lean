module

public import PaperLib.Geometry.StrebelDessinModuli.GluedTopology
public import PaperLib.Geometry.StrebelDessinModuli.CriticalGraph

import Mathlib.Analysis.Complex.Basic

/-!
# Canonical Strebel Quadratic Differential on the Glued Surface

Constructs the canonical Jenkins--Strebel quadratic differential `gluedStrebelDiff D` on the
compact connected Hausdorff Riemann surface `GluedSurface D` associated to a connected metric
ribbon graph `D : GluedRibbon` (all vertex degrees `≥ 2`), proves its chart coefficient formulas
across the face, edge, and vertex charts, establishes `IsStrebelOn`, builds the explicit
`CriticalAtlas` on the vertex set `vertsFinset D`, and proves that the resulting critical metric
ribbon graph is metric-isomorphic to `(D.G, D.w)`.

## Main declarations

* `TauCeti.RiemannSurface.GluedSurface.gluedStrebelDiff`: the canonical Strebel quadratic
  differential on `GluedSurface D`.
* `TauCeti.RiemannSurface.GluedSurface.coeff_gluedStrebelDiff_face`,
  `TauCeti.RiemannSurface.GluedSurface.coeff_gluedStrebelDiff_edge`,
  `TauCeti.RiemannSurface.GluedSurface.coeff_gluedStrebelDiff_vert`: explicit chart coefficients.
* `TauCeti.RiemannSurface.GluedSurface.gluedStrebelWitness`,
  `TauCeti.RiemannSurface.GluedSurface.isStrebelOn_gluedStrebelDiff`,
  `TauCeti.RiemannSurface.GluedSurface.gluedCriticalAtlas`.
* `TauCeti.RiemannSurface.GluedSurface.gluedCriticalAtlas_areMetricIso`: the critical metric ribbon
  graph of `gluedCriticalAtlas D hF` is metric-isomorphic to `(D.G, D.w)`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold Metric Set Topology
open scoped Manifold ContDiff

namespace TauCeti.RiemannSurface

namespace GluedSurface

variable (D : GluedRibbon)

/-! ### 1. Lower-Order Manifold Instances and Quadratic Differential Definition -/

/-- `GluedSurface D` is a `C^∞` complex manifold. -/
instance instIsManifoldTop : IsManifold 𝓘(ℂ) (⊤ : ℕ∞) (GluedSurface D) :=
  IsManifold.of_le (n := ω) (m := (⊤ : ℕ∞)) le_top

/-- `GluedSurface D` is a `C^1` complex manifold. -/
instance instIsManifoldOne : IsManifold 𝓘(ℂ) 1 (GluedSurface D) :=
  IsManifold.of_le (n := ω) (m := 1) le_top

/-- The canonical Jenkins--Strebel quadratic differential on `GluedSurface D`, having local
expressions `-(L_f / (2π))² dz² / z²` on face disks, `dζ²` on edge strips, and
`(k / 2)² w^(k - 2) dw²` on `k`-prong vertex disks. -/
def gluedStrebelDiff : QuadraticDifferential (GluedSurface D)
  | .face f z hz =>
      if z = 0 then 0
      else (-(((D.facePerim f : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2) •
        OneForm.sq (mvfderiv 𝓘(ℂ) (gluedChart D (.face f))) (GluedSurface.face f z hz)
  | .edge e t ht =>
      OneForm.sq (mvfderiv 𝓘(ℂ) (gluedChart D (.edge e))) (GluedSurface.edge e t ht)
  | .vertex v =>
      ((((D.G.vertexDegree v : ℂ) / 2) ^ 2) * (0 : ℂ) ^ (D.G.vertexDegree v - 2)) •
        OneForm.sq (mvfderiv 𝓘(ℂ) (gluedChart D (.vert v))) (GluedSurface.vertex v)

/-- At a face center `face f 0 _`, `gluedStrebelDiff D` takes the canonical value `0`. -/
@[simp]
theorem gluedStrebelDiff_face_zero (f : D.G.Face) :
    gluedStrebelDiff D (GluedSurface.face f 0 (by simp)) = 0 := by
  simp [gluedStrebelDiff]

/-! ### 2. Local Chart Coefficients on Face, Edge, and Vertex Charts -/

private theorem two_pi_ne_zero_C : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem deriv_eq_of_eventuallyEq_ofReal {F g : ℂ → ℂ} {a b : ℂ} {t : ℝ}
    (hF : HasDerivAt F a (t : ℂ)) (hg : HasDerivAt g b (t : ℂ))
    (heq : ∀ᶠ s : ℝ in 𝓝 t, F (s : ℂ) = g (s : ℂ)) : a = b :=
  ((hF.comp_ofReal).congr_of_eventuallyEq (heq.mono fun _ h ↦ h.symm)).unique hg.comp_ofReal

private theorem faceCoord_deriv_sq_mul {d : D.G.D} {ζ : ℂ} :
    (-(((D.facePerim (D.G.faceOf d) : ℂ) / (2 * Real.pi)) ^ 2) / (D.faceCoord d ζ) ^ 2) *
      (D.faceCoord d ζ *
        (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) : ℝ) : ℂ))) ^ 2 = 1 := by
  have hL : (D.facePerim (D.G.faceOf d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (D.facePerim_pos _).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfc : D.faceCoord d ζ ≠ 0 := D.faceCoord_ne_zero d ζ
  push_cast
  field_simp [hL, hpi, hfc]
  rw [Complex.I_sq]
  ring

private theorem edge_congr {e₁ e₂ : D.G.Edge} {t₁ t₂ : ℝ}
    {h₁ : 0 < t₁ ∧ t₁ < D.w e₁} {h₂ : 0 < t₂ ∧ t₂ < D.w e₂}
    (he : e₁ = e₂) (ht : t₁ = t₂) :
    GluedSurface.edge e₁ t₁ h₁ = GluedSurface.edge e₂ t₂ h₂ := by
  subst he; subst ht; rfl

/-- Local coefficient of `gluedStrebelDiff D` in the face chart `gluedChart D (.face f)`. -/
theorem coeff_gluedStrebelDiff_face (f : D.G.Face) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (gluedStrebelDiff D).coeff (gluedChart D (.face f)) z =
      if z = 0 then 0 else -(((D.facePerim f : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2 := by
  have hz_dom : z ∈ chartDom D (.face f) := by rwa [mem_chartDom_face]
  let x : GluedSurface D := gluedEmbed D (.face f) ⟨z, hz_dom⟩
  have hx_src : x ∈ (gluedChart D (.face f)).source := by
    rw [gluedChart_source]; exact ⟨⟨z, hz_dom⟩, rfl⟩
  have hx_app : gluedChart D (.face f) x = z := gluedChart_apply_embed D (.face f) ⟨z, hz_dom⟩
  have hx_eq : x = GluedSurface.face f z (mem_ball_zero_iff.mp hz) := rfl
  rw [← hx_app, (gluedStrebelDiff D).coeff_eq_iff (gluedChart_mem_maximalAtlas D (.face f)) hx_src,
    hx_app, hx_eq]
  split_ifs with hz0
  · simp [gluedStrebelDiff, hz0]
  · simp [gluedStrebelDiff, hz0]

/-- Local coefficient of `gluedStrebelDiff D` in the edge chart `gluedChart D (.edge e)` is
identically `1`. -/
theorem coeff_gluedStrebelDiff_edge (e : D.G.Edge) {ζ : ℂ} (hζ : ζ ∈ chartDom D (.edge e)) :
    (gluedStrebelDiff D).coeff (gluedChart D (.edge e)) ζ = 1 := by
  let x : GluedSurface D := gluedEmbed D (.edge e) ⟨ζ, hζ⟩
  have hx_src : x ∈ (gluedChart D (.edge e)).source := by
    rw [gluedChart_source]; exact ⟨⟨ζ, hζ⟩, rfl⟩
  have hx_app : gluedChart D (.edge e) x = ζ := gluedChart_apply_embed D (.edge e) ⟨ζ, hζ⟩
  rcases lt_trichotomy ζ.im 0 with hneg | hzero | hpos
  · let d' := D.G.edgeRev (D.edgeCanonDart e)
    let f := D.G.faceOf d'
    have him_sub : 0 < ((D.w e : ℂ) - ζ).im := by simp [hneg]
    have hx_face : x = GluedSurface.face f (D.faceCoord d' ((D.w e : ℂ) - ζ))
        (D.norm_faceCoord_lt_one d' him_sub) := edgeEmbed_of_im_neg D e ⟨ζ, hζ⟩ hneg
    have hfc_ball : D.faceCoord d' ((D.w e : ℂ) - ζ) ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d' him_sub)
    have hfc_dom : D.faceCoord d' ((D.w e : ℂ) - ζ) ∈ chartDom D (.face f) := by
      rwa [mem_chartDom_face]
    have hx_fsrc : x ∈ (gluedChart D (.face f)).source := by
      rw [gluedChart_source]; exact ⟨⟨D.faceCoord d' ((D.w e : ℂ) - ζ), hfc_dom⟩, hx_face.symm⟩
    have hx_fapp : gluedChart D (.face f) x = D.faceCoord d' ((D.w e : ℂ) - ζ) := by
      have h1 : x = gluedEmbed D (.face f) ⟨D.faceCoord d' ((D.w e : ℂ) - ζ), hfc_dom⟩ := hx_face
      rw [h1, gluedChart_apply_embed]
    have htr := (gluedStrebelDiff D).coeff_eq_coeff_mul_deriv_sq
      (gluedChart_mem_maximalAtlas D (.face f)) (gluedChart_mem_maximalAtlas D (.edge e))
      hx_fsrc hx_src
    rw [hx_app, hx_fapp] at htr
    have hopen : IsOpen ((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | w.im < 0}) :=
      (chartDom D (.edge e)).isOpen.inter (isOpen_lt Complex.continuous_im continuous_const)
    have hcomp : (gluedChart D (.face f) ∘ (gluedChart D (.edge e)).symm) =ᶠ[𝓝 ζ]
        fun w ↦ D.faceCoord d' ((D.w e : ℂ) - w) := by
      filter_upwards [hopen.mem_nhds ⟨hζ, hneg⟩] with w ⟨hw, hw_neg⟩
      have hw_im : w.im < 0 := hw_neg
      dsimp only [Function.comp_apply]
      rw [gluedChart_symm_apply D (.edge e) hw, gluedEmbed_edge,
        edgeEmbed_of_im_neg D e ⟨w, hw⟩ hw_im]
      have hwd : D.faceCoord d' ((D.w e : ℂ) - w) ∈ chartDom D (.face f) := by
        rw [mem_chartDom_face, mem_ball_zero_iff]
        exact D.norm_faceCoord_lt_one d' (by
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_pos]; exact hw_im)
      exact gluedChart_apply_embed D (.face f) ⟨D.faceCoord d' ((D.w e : ℂ) - w), hwd⟩
    have hder : HasDerivAt (fun w ↦ D.faceCoord d' ((D.w e : ℂ) - w))
        ((D.faceCoord d' ((D.w e : ℂ) - ζ) *
          (Complex.I * ((2 * Real.pi / D.facePerim f : ℝ) : ℂ))) * (0 - 1)) ζ :=
      (hasDerivAt_faceCoord D d' ((D.w e : ℂ) - ζ)).comp ζ
        ((hasDerivAt_const ζ (D.w e : ℂ)).sub (hasDerivAt_id ζ))
    rw [htr, hcomp.deriv_eq, hder.deriv, coeff_gluedStrebelDiff_face D f hfc_ball,
      ite_eq_right (fun h ↦ absurd h (D.faceCoord_ne_zero d' _))]
    have hneg_sq :
        ((D.faceCoord d' ((D.w e : ℂ) - ζ) *
          (Complex.I * ((2 * Real.pi / D.facePerim f : ℝ) : ℂ))) * (0 - 1)) ^ 2 =
        (D.faceCoord d' ((D.w e : ℂ) - ζ) *
          (Complex.I * ((2 * Real.pi / D.facePerim f : ℝ) : ℂ))) ^ 2 := by ring
    rw [hneg_sq]
    exact faceCoord_deriv_sq_mul D
  · rw [← hx_app,
      (gluedStrebelDiff D).coeff_eq_iff (gluedChart_mem_maximalAtlas D (.edge e)) hx_src]
    have hx_eq : x = GluedSurface.edge e ζ.re hζ := edgeEmbed_of_im_zero D e ⟨ζ, hζ⟩ hzero
    rw [one_smul, hx_eq]; rfl
  · let d := D.edgeCanonDart e
    let f := D.G.faceOf d
    have hx_face : x = GluedSurface.face f (D.faceCoord d ζ) (D.norm_faceCoord_lt_one d hpos) :=
      edgeEmbed_of_im_pos D e ⟨ζ, hζ⟩ hpos
    have hfc_ball : D.faceCoord d ζ ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d hpos)
    have hfc_dom : D.faceCoord d ζ ∈ chartDom D (.face f) := by rwa [mem_chartDom_face]
    have hx_fsrc : x ∈ (gluedChart D (.face f)).source := by
      rw [gluedChart_source]; exact ⟨⟨D.faceCoord d ζ, hfc_dom⟩, hx_face.symm⟩
    have hx_fapp : gluedChart D (.face f) x = D.faceCoord d ζ := by
      have h1 : x = gluedEmbed D (.face f) ⟨D.faceCoord d ζ, hfc_dom⟩ := hx_face
      rw [h1, gluedChart_apply_embed]
    have htr := (gluedStrebelDiff D).coeff_eq_coeff_mul_deriv_sq
      (gluedChart_mem_maximalAtlas D (.face f)) (gluedChart_mem_maximalAtlas D (.edge e))
      hx_fsrc hx_src
    rw [hx_app, hx_fapp] at htr
    have hopen : IsOpen ((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | 0 < w.im}) :=
      (chartDom D (.edge e)).isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hcomp : (gluedChart D (.face f) ∘ (gluedChart D (.edge e)).symm) =ᶠ[𝓝 ζ]
        fun w ↦ D.faceCoord d w := by
      filter_upwards [hopen.mem_nhds ⟨hζ, hpos⟩] with w ⟨hw, hw_pos⟩
      have hw_im : 0 < w.im := hw_pos
      dsimp only [Function.comp_apply]
      rw [gluedChart_symm_apply D (.edge e) hw, gluedEmbed_edge,
        edgeEmbed_of_im_pos D e ⟨w, hw⟩ hw_im]
      have hwd : D.faceCoord d w ∈ chartDom D (.face f) := by
        rw [mem_chartDom_face, mem_ball_zero_iff]; exact D.norm_faceCoord_lt_one d hw_im
      exact gluedChart_apply_embed D (.face f) ⟨D.faceCoord d w, hwd⟩
    rw [htr, hcomp.deriv_eq, (hasDerivAt_faceCoord D d ζ).deriv,
      coeff_gluedStrebelDiff_face D f hfc_ball,
      ite_eq_right (fun h ↦ absurd h (D.faceCoord_ne_zero d ζ))]
    exact faceCoord_deriv_sq_mul D

private theorem coeff_vert_algebra {k : ℕ} (hk : 2 ≤ k) {z ζ c : ℂ}
    (hz_pow : z ^ k = ζ ^ 2) (hz_ne : z ≠ 0)
    (hmul : c * (((2 : ℂ) / (k : ℂ)) * z / ζ) ^ 2 = 1) :
    c = (((k : ℂ) / 2) ^ 2) * z ^ (k - 2) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_split : z ^ k = z ^ 2 * z ^ (k - 2) := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  have hζ2 : ζ ^ 2 = z ^ 2 * z ^ (k - 2) := hz_pow.symm.trans hpow_split
  have hfac : (((2 : ℂ) / (k : ℂ)) * z / ζ) ^ 2 = ((2 : ℂ) / (k : ℂ)) ^ 2 / z ^ (k - 2) := by
    rw [div_pow, mul_pow, hζ2]
    field_simp [hkC, hz_ne, pow_ne_zero (k - 2) hz_ne]
  rw [hfac] at hmul
  have hzkm2_ne : z ^ (k - 2) ≠ 0 := pow_ne_zero (k - 2) hz_ne
  have h2k_ne : ((2 : ℂ) / (k : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero two_ne_zero hkC)
  have hsol : c = z ^ (k - 2) / ((2 : ℂ) / (k : ℂ)) ^ 2 := by
    rw [eq_div_iff h2k_ne]
    have := congrArg (· * z ^ (k - 2)) hmul
    simp only [one_mul] at this
    rw [mul_div_assoc', div_mul_cancel₀ _ hzkm2_ne] at this
    exact this
  rw [hsol]
  field_simp [hkC]

/-- Local coefficient of `gluedStrebelDiff D` in the vertex chart `gluedChart D (.vert v)` equals
`((k / 2) ^ 2) * z ^ (k - 2)` where `k = D.G.vertexDegree v`. -/
theorem coeff_gluedStrebelDiff_vert (v : D.G.Vertex) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (D.vertRad v)) :
    (gluedStrebelDiff D).coeff (gluedChart D (.vert v)) z =
      (((D.G.vertexDegree v : ℂ) / 2) ^ 2) * z ^ (D.G.vertexDegree v - 2) := by
  have hz_dom : z ∈ chartDom D (.vert v) := by rwa [mem_chartDom_vert]
  let x : GluedSurface D := gluedEmbed D (.vert v) ⟨z, hz_dom⟩
  have hx_src : x ∈ (gluedChart D (.vert v)).source := by
    rw [gluedChart_source]; exact ⟨⟨z, hz_dom⟩, rfl⟩
  have hx_app : gluedChart D (.vert v) x = z := gluedChart_apply_embed D (.vert v) ⟨z, hz_dom⟩
  have hk2 : 2 ≤ D.G.vertexDegree v := D.hdeg v
  have hk_ne : D.G.vertexDegree v ≠ 0 := by omega
  rcases exists_vert_decomp D v ⟨z, hz_dom⟩ with hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzζ⟩
  · dsimp only at hz0
    rw [hz0] at hx_app ⊢
    rw [← hx_app,
      (gluedStrebelDiff D).coeff_eq_iff (gluedChart_mem_maximalAtlas D (.vert v)) hx_src]
    have hx_v : x = GluedSurface.vertex v := vertEmbed_eq_vertex_of_val_zero D hz0
    rw [hx_v] at hx_app
    rw [hx_v, hx_app]; rfl
  · dsimp only at hzt
    let d := D.vertDart v j
    let e := D.G.edgeOf d
    have hx_ray : x = dartEdgePoint D d ⟨ht.1, lt_of_lt_of_le ht.2 (D.flatRad_le_w e)⟩ :=
      vertEmbed_eq_ray_of_val D j ht hzt
    have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht.1)
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hz_pow : z ^ D.G.vertexDegree v = (t : ℂ) ^ 2 := by
      rw [hzt]; exact sectorCoord_pow_eq_sq_of_slitPlane hk_ne j ht_slit
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, zero_pow hk_ne] at hz_pow
      exact pow_ne_zero 2 ht_ne hz_pow.symm
    have hs_der := hasDerivAt_sectorCoord_of_slitPlane j ht_slit
    rw [← hzt] at hs_der
    by_cases hc : d = D.edgeCanonDart e
    · have ht_dom : (t : ℂ) ∈ chartDom D (.edge e) := by
        rw [mem_chartDom_edge, Complex.ofReal_re]
        exact ⟨ht.1, lt_of_lt_of_le ht.2 (D.flatRad_le_w e)⟩
      have hx_edge : x = edgeEmbed D e ⟨(t : ℂ), ht_dom⟩ := by
        rw [hx_ray, dartEdgePoint_of_eq D hc, edgeEmbed_of_im_zero D e ⟨(t : ℂ), ht_dom⟩ (by simp)]
        exact edge_congr D rfl (by simp)
      have hx_esrc : x ∈ (gluedChart D (.edge e)).source := by
        rw [gluedChart_source]; exact ⟨⟨(t : ℂ), ht_dom⟩, hx_edge.symm⟩
      have hx_eapp : gluedChart D (.edge e) x = (t : ℂ) := by
        rw [hx_edge]; exact gluedChart_apply_embed D (.edge e) ⟨(t : ℂ), ht_dom⟩
      have htr := (gluedStrebelDiff D).coeff_eq_coeff_mul_deriv_sq
        (gluedChart_mem_maximalAtlas D (.vert v)) (gluedChart_mem_maximalAtlas D (.edge e))
        hx_src hx_esrc
      rw [hx_app, hx_eapp, coeff_gluedStrebelDiff_edge D e ht_dom] at htr
      have hF_ana : AnalyticAt ℂ (gluedChart D (.vert v) ∘ (gluedChart D (.edge e)).symm) (t : ℂ) :=
        hx_eapp ▸ TauCeti.analyticAt_symm_trans (gluedChart_mem_maximalAtlas D (.edge e))
          (gluedChart_mem_maximalAtlas D (.vert v)) hx_esrc hx_src
      have hF_eq : ∀ᶠ s : ℝ in 𝓝 t,
          (gluedChart D (.vert v) ∘ (gluedChart D (.edge e)).symm) (s : ℂ) =
            sectorCoord (D.G.vertexDegree v) j (s : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        have hs' : 0 < s ∧ s < D.flatRad := hs
        have hs_dom : (s : ℂ) ∈ chartDom D (.edge e) := by
          rw [mem_chartDom_edge, Complex.ofReal_re]
          exact ⟨hs'.1, lt_of_lt_of_le hs'.2 (D.flatRad_le_w e)⟩
        have hs_slit : (s : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hs'.1)
        have hs_vdom : sectorCoord (D.G.vertexDegree v) j (s : ℂ) ∈ chartDom D (.vert v) :=
          sectorCoord_mem_vertDom D j hs_slit (by
            rw [Complex.norm_real, Real.norm_of_nonneg hs'.1.le]; exact hs'.2)
        dsimp only [Function.comp_apply]
        rw [gluedChart_symm_apply D (.edge e) hs_dom, gluedEmbed_edge,
          edgeEmbed_of_im_zero D e ⟨(s : ℂ), hs_dom⟩ (by simp)]
        have hray_s : GluedSurface.edge e ((s : ℂ).re) hs_dom =
            gluedEmbed D (.vert v) ⟨sectorCoord (D.G.vertexDegree v) j (s : ℂ), hs_vdom⟩ := by
          rw [gluedEmbed_vert, vertEmbed_ray D v j hs' hs_vdom, dartEdgePoint_of_eq D hc]
          exact edge_congr D rfl (by simp)
        rw [hray_s]
        exact gluedChart_apply_embed D (.vert v)
          ⟨sectorCoord (D.G.vertexDegree v) j (s : ℂ), hs_vdom⟩
      have hder_eq : deriv (gluedChart D (.vert v) ∘ (gluedChart D (.edge e)).symm) (t : ℂ) =
          ((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * z / (t : ℂ) :=
        deriv_eq_of_eventuallyEq_ofReal hF_ana.differentiableAt.hasDerivAt hs_der hF_eq
      rw [hder_eq] at htr
      exact coeff_vert_algebra hk2 hz_pow hz_ne htr.symm
    · let t' : ℝ := D.w e - t
      have ht'_mem : 0 < t' ∧ t' < D.w e :=
        ⟨by linarith [ht.2, D.flatRad_le_w e], by linarith [ht.1]⟩
      have ht'_dom : (t' : ℂ) ∈ chartDom D (.edge e) := by
        rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht'_mem
      have hx_edge : x = edgeEmbed D e ⟨(t' : ℂ), ht'_dom⟩ := by
        rw [hx_ray, dartEdgePoint_of_ne D hc,
          edgeEmbed_of_im_zero D e ⟨(t' : ℂ), ht'_dom⟩ (by simp)]
        exact edge_congr D rfl (by simp [t', e])
      have hx_esrc : x ∈ (gluedChart D (.edge e)).source := by
        rw [gluedChart_source]; exact ⟨⟨(t' : ℂ), ht'_dom⟩, hx_edge.symm⟩
      have hx_eapp : gluedChart D (.edge e) x = (t' : ℂ) := by
        rw [hx_edge]; exact gluedChart_apply_embed D (.edge e) ⟨(t' : ℂ), ht'_dom⟩
      have htr := (gluedStrebelDiff D).coeff_eq_coeff_mul_deriv_sq
        (gluedChart_mem_maximalAtlas D (.vert v)) (gluedChart_mem_maximalAtlas D (.edge e))
        hx_src hx_esrc
      rw [hx_app, hx_eapp, coeff_gluedStrebelDiff_edge D e ht'_dom] at htr
      have hF_ana : AnalyticAt ℂ (gluedChart D (.vert v) ∘ (gluedChart D (.edge e)).symm)
          (t' : ℂ) :=
        hx_eapp ▸ TauCeti.analyticAt_symm_trans (gluedChart_mem_maximalAtlas D (.edge e))
          (gluedChart_mem_maximalAtlas D (.vert v)) hx_esrc hx_src
      have hsub_t' : (D.w e : ℂ) - (t' : ℂ) = (t : ℂ) := by
        simp only [t']; push_cast; ring
      have hg_der : HasDerivAt (fun w ↦ sectorCoord (D.G.vertexDegree v) j ((D.w e : ℂ) - w))
          ((((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * z / (t : ℂ)) * (0 - 1)) (t' : ℂ) := by
        have hs' : HasDerivAt (sectorCoord (D.G.vertexDegree v) j)
            (((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * z / (t : ℂ)) ((D.w e : ℂ) - (t' : ℂ)) := by
          rwa [hsub_t']
        exact hs'.comp (t' : ℂ) ((hasDerivAt_const (t' : ℂ) (D.w e : ℂ)).sub (hasDerivAt_id _))
      have hF_eq : ∀ᶠ s : ℝ in 𝓝 t',
          (gluedChart D (.vert v) ∘ (gluedChart D (.edge e)).symm) (s : ℂ) =
            sectorCoord (D.G.vertexDegree v) j ((D.w e : ℂ) - (s : ℂ)) := by
        have ht'_I : t' ∈ Set.Ioo (D.w e - D.flatRad) (D.w e) :=
          ⟨by dsimp only [t']; linarith [ht.2], by dsimp only [t']; linarith [ht.1]⟩
        filter_upwards [isOpen_Ioo.mem_nhds ht'_I] with s hs
        have hs' : D.w e - D.flatRad < s ∧ s < D.w e := hs
        have hu_mem : 0 < D.w e - s ∧ D.w e - s < D.flatRad :=
          ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
        have hs_dom : (s : ℂ) ∈ chartDom D (.edge e) := by
          rw [mem_chartDom_edge, Complex.ofReal_re]
          exact ⟨by linarith [hs'.1, D.flatRad_le_w e], hs'.2⟩
        have hu_slit : ((D.w e - s : ℝ) : ℂ) ∈ Complex.slitPlane :=
          Or.inl (by simpa using hu_mem.1)
        have hu_norm : ‖((D.w e - s : ℝ) : ℂ)‖ < D.flatRad := by
          rw [Complex.norm_real, Real.norm_of_nonneg hu_mem.1.le]; exact hu_mem.2
        have hu_vdom : sectorCoord (D.G.vertexDegree v) j ((D.w e - s : ℝ) : ℂ) ∈
            chartDom D (.vert v) :=
          sectorCoord_mem_vertDom D j hu_slit hu_norm
        have hsub_s : (D.w e : ℂ) - (s : ℂ) = ((D.w e - s : ℝ) : ℂ) := by push_cast; rfl
        dsimp only [Function.comp_apply]
        rw [gluedChart_symm_apply D (.edge e) hs_dom, gluedEmbed_edge,
          edgeEmbed_of_im_zero D e ⟨(s : ℂ), hs_dom⟩ (by simp), hsub_s]
        have hray_s : GluedSurface.edge e ((s : ℂ).re) hs_dom =
            gluedEmbed D (.vert v)
              ⟨sectorCoord (D.G.vertexDegree v) j ((D.w e - s : ℝ) : ℂ), hu_vdom⟩ := by
          rw [gluedEmbed_vert, vertEmbed_ray D v j hu_mem hu_vdom, dartEdgePoint_of_ne D hc]
          exact edge_congr D rfl (by dsimp only [e]; simp only [Complex.ofReal_re]; ring)
        rw [hray_s]
        exact gluedChart_apply_embed D (.vert v)
          ⟨sectorCoord (D.G.vertexDegree v) j ((D.w e - s : ℝ) : ℂ), hu_vdom⟩
      have hder_eq :=
        deriv_eq_of_eventuallyEq_ofReal hF_ana.differentiableAt.hasDerivAt hg_der hF_eq
      rw [hder_eq] at htr
      have hsq_neg : ((((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * z / (t : ℂ)) * (0 - 1)) ^ 2 =
          (((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * z / (t : ℂ)) ^ 2 := by ring
      rw [hsq_neg] at htr
      exact coeff_vert_algebra hk2 hz_pow hz_ne htr.symm
  · dsimp only at hzζ
    let d := D.vertDart v j
    let f := D.G.faceOf d
    have hζ_slit : ζ ∈ Complex.slitPlane := Or.inr hζ.2.ne'
    have hζ_ne : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ_slit
    have hz_pow : z ^ D.G.vertexDegree v = ζ ^ 2 := by
      rw [hzζ]; exact sectorCoord_pow_eq_sq_of_slitPlane hk_ne j hζ_slit
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, zero_pow hk_ne] at hz_pow
      exact pow_ne_zero 2 hζ_ne hz_pow.symm
    have hx_face : x = GluedSurface.face f (D.faceCoord d ζ) (D.norm_faceCoord_lt_one d hζ.2) :=
      vertEmbed_eq_sector_of_val D j hζ hzζ
    have hfc_ball : D.faceCoord d ζ ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d hζ.2)
    have hfc_dom : D.faceCoord d ζ ∈ chartDom D (.face f) := by rwa [mem_chartDom_face]
    have hx_fsrc : x ∈ (gluedChart D (.face f)).source := by
      rw [gluedChart_source]; exact ⟨⟨D.faceCoord d ζ, hfc_dom⟩, hx_face.symm⟩
    have hx_fapp : gluedChart D (.face f) x = D.faceCoord d ζ := by
      have h1 : x = gluedEmbed D (.face f) ⟨D.faceCoord d ζ, hfc_dom⟩ := hx_face
      rw [h1, gluedChart_apply_embed]
    have htr := (gluedStrebelDiff D).coeff_eq_coeff_mul_deriv_sq
      (gluedChart_mem_maximalAtlas D (.face f)) (gluedChart_mem_maximalAtlas D (.vert v))
      hx_fsrc hx_src
    rw [hx_app, hx_fapp, coeff_gluedStrebelDiff_face D f hfc_ball,
      ite_eq_right (fun h ↦ absurd h (D.faceCoord_ne_zero d ζ))] at htr
    let F : ℂ → ℂ := gluedChart D (.face f) ∘ (gluedChart D (.vert v)).symm
    have hF_ana : AnalyticAt ℂ F z :=
      hx_app ▸ TauCeti.analyticAt_symm_trans (gluedChart_mem_maximalAtlas D (.vert v))
        (gluedChart_mem_maximalAtlas D (.face f)) hx_src hx_fsrc
    have hs_der := hasDerivAt_sectorCoord_of_slitPlane j hζ_slit
    have hchain : HasDerivAt (F ∘ sectorCoord (D.G.vertexDegree v) j)
        (deriv F z * (((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * z / ζ)) ζ := by
      rw [← hzζ] at hs_der
      have hFd : HasDerivAt F (deriv F z) (sectorCoord (D.G.vertexDegree v) j ζ) := by
        rw [← hzζ]; exact hF_ana.differentiableAt.hasDerivAt
      exact hFd.comp ζ hs_der
    have hopen_uhd : IsOpen (upperHalfDisk D.flatRad) :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hcomp_eq : (F ∘ sectorCoord (D.G.vertexDegree v) j) =ᶠ[𝓝 ζ] D.faceCoord d := by
      filter_upwards [hopen_uhd.mem_nhds hζ] with w hw
      have hw_vdom : sectorCoord (D.G.vertexDegree v) j w ∈ chartDom D (.vert v) :=
        sectorCoord_mem_vertDom D j (Or.inr hw.2.ne') hw.1
      have hw_fdom : D.faceCoord d w ∈ chartDom D (.face f) := by
        rw [mem_chartDom_face, mem_ball_zero_iff]; exact D.norm_faceCoord_lt_one d hw.2
      dsimp only [Function.comp_apply, F]
      rw [gluedChart_symm_apply D (.vert v) hw_vdom, gluedEmbed_vert,
        vertEmbed_sector D v j hw hw_vdom]
      exact gluedChart_apply_embed D (.face f) ⟨D.faceCoord d w, hw_fdom⟩
    have hprod_eq : deriv F z * (((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * z / ζ) =
        D.faceCoord d ζ * (Complex.I * ((2 * Real.pi / D.facePerim f : ℝ) : ℂ)) :=
      (hchain.congr_of_eventuallyEq hcomp_eq.symm).unique (hasDerivAt_faceCoord D d ζ)
    have hmul : (gluedStrebelDiff D).coeff (gluedChart D (.vert v)) z *
        (((2 : ℂ) / (D.G.vertexDegree v : ℂ)) * z / ζ) ^ 2 = 1 := by
      rw [htr, mul_assoc, ← mul_pow, hprod_eq]
      exact faceCoord_deriv_sq_mul D
    exact coeff_vert_algebra hk2 hz_pow hz_ne hmul

/-! ### 3. Poles, Holomorphy, Order Computations, and `IsStrebelOn` -/

/-- The pole point of `GluedSurface D` at the center of face `f`. -/
def polePoint (f : D.G.Face) : GluedSurface D :=
  GluedSurface.face f 0 (by simp)

/-- `polePoint D` is injective on `D.G.Face`. -/
theorem polePoint_injective : Function.Injective (polePoint D) := fun _ _ h ↦
  (GluedSurface.face.inj h).1

/-- Finite set of all poles of `gluedStrebelDiff D` (the centers of all faces). -/
def polesFinset : Finset (GluedSurface D) :=
  Finset.univ.map ⟨polePoint D, polePoint_injective D⟩

/-- Membership in `polesFinset D`. -/
@[simp]
theorem mem_polesFinset_iff {x : GluedSurface D} :
    x ∈ polesFinset D ↔ ∃ f : D.G.Face, x = polePoint D f := by
  simp [polesFinset, eq_comm]

/-- Number of poles of `gluedStrebelDiff D` equals `D.G.faceCount`. -/
theorem card_polesFinset : (polesFinset D).card = D.G.faceCount := by
  simp [polesFinset]; rfl

/-- Circumference assignment on `GluedSurface D`, mapping `polePoint D f` to `D.facePerim f`. -/
def poleCircum : GluedSurface D → ℝ
  | .face f _ _ => D.facePerim f
  | .edge _ _ _ => 1
  | .vertex _ => 1

/-- Value of `poleCircum D` at `polePoint D f`. -/
@[simp]
theorem poleCircum_polePoint (f : D.G.Face) : poleCircum D (polePoint D f) = D.facePerim f := rfl

/-- The face associated to a pole `p : polesFinset D`. -/
def faceOfPole (p : polesFinset D) : D.G.Face :=
  ((mem_polesFinset_iff D).mp p.2).choose

/-- `polePoint D (faceOfPole D p) = p.1`. -/
@[simp]
theorem polePoint_faceOfPole (p : polesFinset D) : polePoint D (faceOfPole D p) = p.1 :=
  ((mem_polesFinset_iff D).mp p.2).choose_spec.symm

/-- `faceOfPole D` is injective on `polesFinset D`. -/
theorem faceOfPole_injective : Function.Injective (faceOfPole D) := fun p₁ p₂ h ↦ by
  apply Subtype.ext
  rw [← polePoint_faceOfPole D p₁, ← polePoint_faceOfPole D p₂, h]

/-- `gluedStrebelDiff D` is holomorphic at every non-pole point. -/
theorem holomorphicAt_gluedStrebelDiff {x : GluedSurface D} (hx : x ∉ polesFinset D) :
    (gluedStrebelDiff D).HolomorphicAt x := by
  cases x with
  | face f z hz =>
    have hz0 : z ≠ 0 := fun h0 ↦ hx ((mem_polesFinset_iff D).mpr ⟨f, by subst h0; rfl⟩)
    have hz_dom : z ∈ chartDom D (.face f) := by rw [mem_chartDom_face, mem_ball_zero_iff]; exact hz
    have hx_src : GluedSurface.face f z hz ∈ (gluedChart D (.face f)).source := by
      rw [gluedChart_source]; exact ⟨⟨z, hz_dom⟩, rfl⟩
    have hx_app : gluedChart D (.face f) (GluedSurface.face f z hz) = z :=
      gluedChart_apply_embed D (.face f) ⟨z, hz_dom⟩
    rw [QuadraticDifferential.holomorphicAt_iff_of_mem_maximalAtlas
      (gluedChart_mem_maximalAtlas D (.face f)) hx_src, hx_app]
    have hev : (gluedStrebelDiff D).coeff (gluedChart D (.face f)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ -(((D.facePerim f : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2 := by
      have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w ≠ 0}) :=
        Metric.isOpen_ball.inter isOpen_ne
      filter_upwards [hopen.mem_nhds ⟨mem_ball_zero_iff.mpr hz, hz0⟩] with w ⟨hw_b, hw0⟩
      have hw_ne : w ≠ 0 := hw0
      rw [coeff_gluedStrebelDiff_face D f hw_b, ite_eq_right (fun h ↦ absurd h hw_ne)]
    exact (analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hz0)).congr hev.symm
  | edge e t ht =>
    have ht_dom : (t : ℂ) ∈ chartDom D (.edge e) := by
      rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht
    have hx_eq : GluedSurface.edge e t ht = gluedEmbed D (.edge e) ⟨(t : ℂ), ht_dom⟩ := by
      rw [gluedEmbed_edge, edgeEmbed_of_im_zero D e ⟨(t : ℂ), ht_dom⟩ (by simp)]
      exact edge_congr D rfl (by simp)
    have hx_src : GluedSurface.edge e t ht ∈ (gluedChart D (.edge e)).source := by
      rw [gluedChart_source]; exact ⟨⟨(t : ℂ), ht_dom⟩, hx_eq.symm⟩
    have hx_app : gluedChart D (.edge e) (GluedSurface.edge e t ht) = (t : ℂ) := by
      rw [hx_eq]; exact gluedChart_apply_embed D (.edge e) ⟨(t : ℂ), ht_dom⟩
    rw [QuadraticDifferential.holomorphicAt_iff_of_mem_maximalAtlas
      (gluedChart_mem_maximalAtlas D (.edge e)) hx_src, hx_app]
    have hev : (gluedStrebelDiff D).coeff (gluedChart D (.edge e)) =ᶠ[𝓝 (t : ℂ)]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [(chartDom D (.edge e)).isOpen.mem_nhds ht_dom] with w hw
      exact coeff_gluedStrebelDiff_edge D e hw
    exact analyticAt_const.congr hev.symm
  | vertex v =>
    have h0_dom : (0 : ℂ) ∈ chartDom D (.vert v) := by
      rw [mem_chartDom_vert]; exact Metric.mem_ball_self (D.vertRad_pos v)
    have hx_eq : GluedSurface.vertex v = gluedEmbed D (.vert v) ⟨0, h0_dom⟩ :=
      (vertEmbed_zero D v).symm
    have hx_src : GluedSurface.vertex v ∈ (gluedChart D (.vert v)).source := by
      rw [gluedChart_source]; exact ⟨⟨0, h0_dom⟩, hx_eq.symm⟩
    have hx_app : gluedChart D (.vert v) (GluedSurface.vertex v) = 0 := by
      rw [hx_eq]; exact gluedChart_apply_embed D (.vert v) ⟨0, h0_dom⟩
    rw [QuadraticDifferential.holomorphicAt_iff_of_mem_maximalAtlas
      (gluedChart_mem_maximalAtlas D (.vert v)) hx_src, hx_app]
    have hev : (gluedStrebelDiff D).coeff (gluedChart D (.vert v)) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ ↦ (((D.G.vertexDegree v : ℂ) / 2) ^ 2) * w ^ (D.G.vertexDegree v - 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (D.vertRad_pos v))] with w hw
      exact coeff_gluedStrebelDiff_vert D v hw
    exact (analyticAt_const.mul (analyticAt_id.pow _)).congr hev.symm

/-- `gluedStrebelDiff D` has a Jenkins--Strebel ring pole of circumference `D.facePerim f` at
`polePoint D f`. -/
theorem isStrebelRingPole_gluedStrebelDiff (f : D.G.Face) :
    (gluedStrebelDiff D).IsStrebelRingPole (polePoint D f) (D.facePerim f) := by
  let c : ℂ := -(((D.facePerim f : ℂ) / (2 * Real.pi)) ^ 2)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero
      (Complex.ofReal_ne_zero.mpr (D.facePerim_pos f).ne') two_pi_ne_zero_C))
  have h0_dom : (0 : ℂ) ∈ chartDom D (.face f) := by
    rw [mem_chartDom_face]; exact Metric.mem_ball_self zero_lt_one
  have hp_src : polePoint D f ∈ (gluedChart D (.face f)).source := by
    rw [gluedChart_source]; exact ⟨⟨0, h0_dom⟩, rfl⟩
  have hp_app : gluedChart D (.face f) (polePoint D f) = 0 :=
    gluedChart_apply_embed D (.face f) ⟨0, h0_dom⟩
  have hev_ne : (gluedStrebelDiff D).coeff (gluedChart D (.face f)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun w : ℂ ↦ (w - 0) ^ (-2 : ℤ) • c := by
    filter_upwards [nhdsWithin_le_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)),
      self_mem_nhdsWithin] with w hw hwne
    have hw0 : w ≠ 0 := hwne
    rw [coeff_gluedStrebelDiff_face D f hw, ite_eq_right (fun h ↦ absurd h hw0), sub_zero,
      smul_eq_mul, zpow_neg, zpow_ofNat, div_eq_inv_mul]
  have hzpow_mero : _root_.MeromorphicAt (fun w : ℂ ↦ (w - 0) ^ (-2 : ℤ)) 0 :=
    ((MeromorphicAt.id (𝕜 := ℂ) (x := (0 : ℂ))).sub (MeromorphicAt.const (0 : ℂ) (0 : ℂ))).zpow (-2)
  have hmero_f : _root_.MeromorphicAt (fun w : ℂ ↦ (w - 0) ^ (-2 : ℤ) • c) 0 :=
    hzpow_mero.smul analyticAt_const.meromorphicAt
  have hmero : (gluedStrebelDiff D).MeromorphicAt (polePoint D f) := by
    rw [QuadraticDifferential.meromorphicAt_iff_of_mem_maximalAtlas
      (gluedChart_mem_maximalAtlas D (.face f)) hp_src, hp_app]
    exact hmero_f.congr hev_ne.symm
  have hord : (gluedStrebelDiff D).order (polePoint D f) = (-2 : ℤ) := by
    rw [QuadraticDifferential.order_eq_of_mem_maximalAtlas
      (gluedChart_mem_maximalAtlas D (.face f)) hp_src, hp_app,
      _root_.meromorphicOrderAt_congr hev_ne]
    have hmul : (fun w : ℂ ↦ (w - 0) ^ (-2 : ℤ) • c) =
        (fun w : ℂ ↦ (w - 0) ^ (-2 : ℤ)) * (fun _ ↦ c) := by
      funext w; simp [smul_eq_mul]
    rw [hmul, _root_.meromorphicOrderAt_mul hzpow_mero analyticAt_const.meromorphicAt,
      fun_meromorphicOrderAt_zpow_id_sub_const,
      (analyticAt_const (v := c)).meromorphicOrderAt_eq,
      analyticOrderAt_eq_zero (f := fun _ : ℂ ↦ c) |>.mpr (Or.inr hc_ne)]
    simp
  have hres : (gluedStrebelDiff D).quadResidue (polePoint D f) = c := by
    rw [← QuadraticDifferential.quadResidue_eq_of_mem_maximalAtlas
      (gluedChart_mem_maximalAtlas D (.face f)) hp_src hmero (by rw [hord]; exact le_rfl), hp_app]
    have hev_res : (fun w ↦ (w - 0) * (gluedStrebelDiff D).coeff (gluedChart D (.face f)) w)
        =ᶠ[𝓝[≠] (0 : ℂ)] fun w : ℂ ↦ (w - 0) ^ (-1 : ℤ) • c := by
      filter_upwards [hev_ne, self_mem_nhdsWithin] with w hw hwne
      rw [hw, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hzp : (w - 0) * (w - 0) ^ (-2 : ℤ) = (w - 0) ^ (-1 : ℤ) := by
        have h1 := zpow_one_add₀ (sub_ne_zero.mpr hwne) (-2 : ℤ)
        norm_num at h1; simpa using h1.symm
      rw [hzp]
    simpa using Contour.residue_eq_of_eventuallyEq_zpow_smul (by norm_num) analyticAt_const hev_res
  exact ⟨D.facePerim_pos f, hmero, hord, hres⟩

/-- `gluedStrebelDiff D` is meromorphic everywhere on `GluedSurface D`. -/
theorem meromorphicAt_gluedStrebelDiff (x : GluedSurface D) :
    (gluedStrebelDiff D).MeromorphicAt x := by
  by_cases hx : x ∈ polesFinset D
  · obtain ⟨f, rfl⟩ := (mem_polesFinset_iff D).mp hx
    exact (isStrebelRingPole_gluedStrebelDiff D f).2.1
  · exact (holomorphicAt_gluedStrebelDiff D hx).meromorphicAt

/-- The union of all open face disks is dense in `GluedSurface D`. -/
theorem dense_iUnion_faceRange :
    Dense (⋃ p : polesFinset D, range (faceEmbed D (faceOfPole D p))) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hxV⟩
  cases x with
  | face f z hz =>
    let p : polesFinset D := ⟨polePoint D f, (mem_polesFinset_iff D).mpr ⟨f, rfl⟩⟩
    have hf : faceOfPole D p = f := polePoint_injective D (polePoint_faceOfPole D p)
    refine ⟨GluedSurface.face f z hz, hxV, mem_iUnion.mpr ⟨p, ?_⟩⟩
    rw [hf]
    exact ⟨⟨z, by rw [mem_chartDom_face, mem_ball_zero_iff]; exact hz⟩, rfl⟩
  | edge e t ht =>
    have ht_dom : (t : ℂ) ∈ chartDom D (.edge e) := by
      rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht
    have hpre_open : IsOpen ((edgeEmbed D e) ⁻¹' V) :=
      hV.preimage (continuous_gluedEmbed D (.edge e))
    have hpre_mem : (⟨(t : ℂ), ht_dom⟩ : chartDom D (.edge e)) ∈ (edgeEmbed D e) ⁻¹' V := by
      change edgeEmbed D e ⟨(t : ℂ), ht_dom⟩ ∈ V
      rw [edgeEmbed_of_im_zero D e ⟨(t : ℂ), ht_dom⟩ (by simp)]
      simpa only [Complex.ofReal_re] using hxV
    rw [Metric.isOpen_iff] at hpre_open
    obtain ⟨ε, hε_pos, hε_sub⟩ := hpre_open _ hpre_mem
    let w : ℂ := (t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I
    have hw_dom : w ∈ chartDom D (.edge e) := by
      rw [mem_chartDom_edge]; simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
      exact ht
    have hw_dist : dist (⟨w, hw_dom⟩ : chartDom D (.edge e)) ⟨(t : ℂ), ht_dom⟩ < ε := by
      change dist w (t : ℂ) < ε
      rw [dist_eq_norm, show w - (t : ℂ) = ((ε / 2 : ℝ) : ℂ) * Complex.I by dsimp only [w]; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hw_V : edgeEmbed D e ⟨w, hw_dom⟩ ∈ V := hε_sub hw_dist
    have hw_im : 0 < w.im := by
      simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      positivity
    rw [edgeEmbed_of_im_pos D e ⟨w, hw_dom⟩ hw_im] at hw_V
    let f := D.G.faceOf (D.edgeCanonDart e)
    let p : polesFinset D := ⟨polePoint D f, (mem_polesFinset_iff D).mpr ⟨f, rfl⟩⟩
    have hf : faceOfPole D p = f := polePoint_injective D (polePoint_faceOfPole D p)
    refine ⟨_, hw_V, mem_iUnion.mpr ⟨p, ?_⟩⟩
    rw [hf]
    exact ⟨⟨D.faceCoord (D.edgeCanonDart e) w, by
      rw [mem_chartDom_face, mem_ball_zero_iff]; exact D.norm_faceCoord_lt_one _ hw_im⟩, rfl⟩
  | vertex v =>
    have h0_dom : (0 : ℂ) ∈ chartDom D (.vert v) := by
      rw [mem_chartDom_vert]; exact Metric.mem_ball_self (D.vertRad_pos v)
    have hpre_open : IsOpen ((vertEmbed D v) ⁻¹' V) :=
      hV.preimage (continuous_gluedEmbed D (.vert v))
    have hpre_mem : (⟨0, h0_dom⟩ : chartDom D (.vert v)) ∈ (vertEmbed D v) ⁻¹' V := by
      change vertEmbed D v ⟨0, h0_dom⟩ ∈ V
      rwa [vertEmbed_zero D v]
    rw [Metric.isOpen_iff] at hpre_open
    obtain ⟨ε, hε_pos, hε_sub⟩ := hpre_open _ hpre_mem
    let k := D.G.vertexDegree v
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast D.G.vertexDegree_pos v
    have hmin_pos : 0 < min ε (D.vertRad v) := lt_min hε_pos (D.vertRad_pos v)
    let ρ : ℝ := min (D.flatRad / 2) ((min ε (D.vertRad v) / 2) ^ ((k : ℝ) / 2))
    have hρ_pos : 0 < ρ := lt_min (by linarith [D.flatRad_pos])
      (Real.rpow_pos_of_pos (half_pos hmin_pos) _)
    have hρ_flat : ρ < D.flatRad := lt_of_le_of_lt (min_le_left _ _) (by linarith [D.flatRad_pos])
    let ζ : ℂ := (ρ : ℂ) * Complex.I
    have hζ_norm : ‖ζ‖ = ρ := by
      simp [ζ, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hζ_im : 0 < ζ.im := by simp [ζ, hρ_pos]
    have hζ_uhd : ζ ∈ upperHalfDisk D.flatRad := ⟨hζ_norm.symm ▸ hρ_flat, hζ_im⟩
    let j0 : Fin (D.G.vertexDegree v) := ⟨0, D.G.vertexDegree_pos v⟩
    have hw_vdom : sectorCoord (D.G.vertexDegree v) j0 ζ ∈ chartDom D (.vert v) :=
      sectorCoord_mem_vertDom D j0 (Or.inr hζ_im.ne') hζ_uhd.1
    have hw_dist : dist (⟨sectorCoord (D.G.vertexDegree v) j0 ζ, hw_vdom⟩ : chartDom D (.vert v))
        ⟨0, h0_dom⟩ < ε := by
      change dist (sectorCoord (D.G.vertexDegree v) j0 ζ) 0 < ε
      rw [dist_zero_right, norm_sectorCoord_of_slitPlane j0 (Or.inr hζ_im.ne'), hζ_norm]
      have hle : ρ ^ ((2 : ℝ) / (k : ℝ)) ≤
          ((min ε (D.vertRad v) / 2) ^ ((k : ℝ) / 2)) ^ ((2 : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow hρ_pos.le (min_le_right _ _) (by positivity)
      rw [← Real.rpow_mul (half_pos hmin_pos).le,
        show ((k : ℝ) / 2) * (2 / (k : ℝ)) = 1 by field_simp [hk_pos.ne'],
        Real.rpow_one] at hle
      exact lt_of_le_of_lt hle (lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _))
    have hw_V : vertEmbed D v ⟨sectorCoord (D.G.vertexDegree v) j0 ζ, hw_vdom⟩ ∈ V :=
      hε_sub hw_dist
    rw [vertEmbed_sector D v j0 hζ_uhd hw_vdom] at hw_V
    let f := D.G.faceOf (D.vertDart v j0)
    let p : polesFinset D := ⟨polePoint D f, (mem_polesFinset_iff D).mpr ⟨f, rfl⟩⟩
    have hf : faceOfPole D p = f := polePoint_injective D (polePoint_faceOfPole D p)
    refine ⟨_, hw_V, mem_iUnion.mpr ⟨p, ?_⟩⟩
    rw [hf]
    exact ⟨⟨D.faceCoord (D.vertDart v j0) ζ, by
      rw [mem_chartDom_face, mem_ball_zero_iff]; exact D.norm_faceCoord_lt_one _ hζ_im⟩, rfl⟩

/-- Target of the face chart `gluedChart D (.face f)` is the open unit disk `ball 0 1`. -/
theorem gluedChart_face_target (f : D.G.Face) :
    (gluedChart D (.face f)).target = Metric.ball (0 : ℂ) 1 := by
  ext w; rw [gluedChart_target]; exact mem_chartDom_face D f w

/-- Target of the vertex chart `gluedChart D (.vert v)` is `ball 0 (D.vertRad v)`. -/
theorem gluedChart_vert_target (v : D.G.Vertex) :
    (gluedChart D (.vert v)).target = Metric.ball (0 : ℂ) (D.vertRad v) := by
  ext w; rw [gluedChart_target]; exact mem_chartDom_vert D v w

/-- Explicit bundled `StrebelWitness` for `gluedStrebelDiff D` using the open face disks. -/
def gluedStrebelWitness :
    StrebelWitness (gluedStrebelDiff D) (polesFinset D) (poleCircum D) where
  U p := range (faceEmbed D (faceOfPole D p))
  φ p := (gluedChart D (.face (faceOfPole D p))).symm
  ψ p := gluedChart D (.face (faceOfPole D p))
  isOpen_U p := (isOpenEmbedding_gluedEmbed D (.face (faceOfPole D p))).isOpen_range
  mem_U p := by
    rw [← polePoint_faceOfPole D p]
    exact ⟨⟨0, by rw [mem_chartDom_face]; exact Metric.mem_ball_self zero_lt_one⟩, rfl⟩
  pairwise_disjoint _ _ hne := by
    dsimp only
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, rfl⟩ ⟨z₂, h⟩
    exact hne (faceOfPole_injective D (GluedSurface.face.inj h).1.symm)
  dense_iUnion := dense_iUnion_faceRange D
  mapsTo_φ p z hz := by
    have h := (gluedChart D (.face (faceOfPole D p))).map_target
      ((gluedChart_face_target D _).symm ▸ hz)
    rwa [gluedChart_source] at h
  mapsTo_ψ p x hx := by
    have h := (gluedChart D (.face (faceOfPole D p))).map_source
      (by rw [gluedChart_source]; exact hx)
    rwa [gluedChart_face_target D _] at h
  leftInvOn p z hz :=
    (gluedChart D (.face (faceOfPole D p))).right_inv ((gluedChart_face_target D _).symm ▸ hz)
  rightInvOn p x hx :=
    (gluedChart D (.face (faceOfPole D p))).left_inv (by rw [gluedChart_source]; exact hx)
  φ_zero p := by
    rw [← polePoint_faceOfPole D p,
      gluedChart_symm_apply D (.face (faceOfPole D p))
        (by rw [mem_chartDom_face]; exact Metric.mem_ball_self zero_lt_one)]
    rfl
  mdiff_φ p z hz :=
    (mdifferentiableAt_symm_of_mem_maximalAtlas (gluedChart_mem_maximalAtlas D _)
      ((gluedChart_face_target D _).symm ▸ hz)).mdifferentiableWithinAt
  mdiff_ψ p x hx :=
    (mdifferentiableAt_of_mem_maximalAtlas (gluedChart_mem_maximalAtlas D _)
      (by rw [gluedChart_source]; exact hx)).mdifferentiableWithinAt
  coeff_pullback_φ p z hz := by
    let f := faceOfPole D p
    have hmax := gluedChart_mem_maximalAtlas D (.face f)
    have htgt := gluedChart_face_target D f
    have hmdiff := mdifferentiableAt_symm_of_mem_maximalAtlas hmax (htgt.symm ▸ hz.1)
    have hcp := (gluedStrebelDiff D).coeff_pullback
      (e := OpenPartialHomeomorph.refl ℂ) (d := gluedChart D (.face f))
      (chart_mem_maximalAtlas z) hmax (mem_univ z)
      ((gluedChart D (.face f)).map_target (htgt.symm ▸ hz.1)) hmdiff
    simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, id_eq] at hcp
    have hcomp_id : (gluedChart D (.face f) ∘ (gluedChart D (.face f)).symm) ∘
        (id : ℂ → ℂ) =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz.1] with w hw
      exact (gluedChart D (.face f)).right_inv (htgt.symm ▸ hw)
    change ((gluedStrebelDiff D).pullback (gluedChart D (.face f)).symm).coeff
      (OpenPartialHomeomorph.refl ℂ) z = _
    have hz_ne : z ≠ 0 := hz.2
    rw [hcp, (gluedChart D (.face f)).right_inv (htgt.symm ▸ hz.1), hcomp_id.deriv_eq,
      deriv_id, one_pow, mul_one, coeff_gluedStrebelDiff_face D f hz.1,
      ite_eq_right (fun h ↦ absurd h hz_ne), ← polePoint_faceOfPole D p, poleCircum_polePoint]

/-- `gluedStrebelDiff D` is a Jenkins--Strebel differential on `(polesFinset D, poleCircum D)`. -/
theorem isStrebelOn_gluedStrebelDiff :
    (gluedStrebelDiff D).IsStrebelOn (polesFinset D) (poleCircum D) := by
  let W := gluedStrebelWitness D
  refine ⟨meromorphicAt_gluedStrebelDiff D, fun _ hx ↦ holomorphicAt_gluedStrebelDiff D hx,
    fun p hp ↦ ?_, fun p hp ↦ ?_,
    ⟨W.U, W.φ, W.ψ, fun p ↦ ⟨W.isOpen_U p, W.mem_U p⟩, W.pairwise_disjoint, W.dense_iUnion,
      fun p ↦ ⟨W.mapsTo_φ p, W.mapsTo_ψ p, W.leftInvOn p, W.rightInvOn p, W.φ_zero p,
        W.mdiff_φ p, W.mdiff_ψ p, W.coeff_pullback_φ p⟩⟩⟩
  · obtain ⟨f, rfl⟩ := (mem_polesFinset_iff D).mp hp
    rw [poleCircum_polePoint]
    exact isStrebelRingPole_gluedStrebelDiff D f
  · obtain ⟨f, rfl⟩ := (mem_polesFinset_iff D).mp hp
    exact gluedStrebelDiff_face_zero D f

/-- Critical set of `gluedStrebelWitness D` consists precisely of all edge and vertex points. -/
theorem mem_criticalSet_gluedStrebelWitness {x : GluedSurface D} :
    x ∈ (gluedStrebelWitness D).criticalSet ↔ ∀ (f : D.G.Face) (z : ℂ) (hz : ‖z‖ < 1),
      x ≠ GluedSurface.face f z hz := by
  rw [StrebelWitness.mem_criticalSet_iff]
  constructor
  · intro h f z hz hEq
    let p : polesFinset D := ⟨polePoint D f, (mem_polesFinset_iff D).mpr ⟨f, rfl⟩⟩
    have hf : faceOfPole D p = f := polePoint_injective D (polePoint_faceOfPole D p)
    refine h p ?_
    change x ∈ range (faceEmbed D (faceOfPole D p))
    rw [hf, hEq]
    exact ⟨⟨z, by rw [mem_chartDom_face, mem_ball_zero_iff]; exact hz⟩, rfl⟩
  · intro h p ⟨⟨z, hz⟩, hEq⟩
    exact h (faceOfPole D p) z (by rwa [mem_chartDom_face, mem_ball_zero_iff] at hz) hEq.symm

/-! ### 4. Vanishing Orders, Vertex Finset, and Explicit `CriticalAtlas` -/

/-- Order of `gluedStrebelDiff D` at `GluedSurface.vertex v` equals `D.G.vertexDegree v - 2`. -/
theorem order_gluedStrebelDiff_vertex (v : D.G.Vertex) :
    (gluedStrebelDiff D).order (GluedSurface.vertex v) = ((D.G.vertexDegree v - 2 : ℕ) : ℤ) := by
  have h0_dom : (0 : ℂ) ∈ chartDom D (.vert v) := by
    rw [mem_chartDom_vert]; exact Metric.mem_ball_self (D.vertRad_pos v)
  have hx_eq : GluedSurface.vertex v = gluedEmbed D (.vert v) ⟨0, h0_dom⟩ :=
    (vertEmbed_zero D v).symm
  have hx_src : GluedSurface.vertex v ∈ (gluedChart D (.vert v)).source := by
    rw [gluedChart_source]; exact ⟨⟨0, h0_dom⟩, hx_eq.symm⟩
  have hx_app : gluedChart D (.vert v) (GluedSurface.vertex v) = 0 := by
    rw [hx_eq]; exact gluedChart_apply_embed D (.vert v) ⟨0, h0_dom⟩
  rw [QuadraticDifferential.order_eq_of_mem_maximalAtlas
    (gluedChart_mem_maximalAtlas D (.vert v)) hx_src, hx_app]
  let c : ℂ := ((D.G.vertexDegree v : ℂ) / 2) ^ 2
  have hc_ne : c ≠ 0 := pow_ne_zero 2 (div_ne_zero
    (Nat.cast_ne_zero.mpr (D.G.vertexDegree_pos v).ne') two_ne_zero)
  have hev : (gluedStrebelDiff D).coeff (gluedChart D (.vert v)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun _ ↦ c) * fun w : ℂ ↦ (w - 0) ^ (D.G.vertexDegree v - 2) := by
    filter_upwards [nhdsWithin_le_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (D.vertRad_pos v)))] with w hw
    simp [coeff_gluedStrebelDiff_vert D v hw, c]
  rw [_root_.meromorphicOrderAt_congr hev,
    _root_.meromorphicOrderAt_mul analyticAt_const.meromorphicAt
      ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt,
    (analyticAt_const (v := c)).meromorphicOrderAt_eq,
    (analyticOrderAt_eq_zero (f := fun _ : ℂ ↦ c)).mpr (Or.inr hc_ne),
    fun_meromorphicOrderAt_pow_id_sub_const]
  simp

/-- Order of `gluedStrebelDiff D` at `GluedSurface.edge e t ht` equals `0`. -/
theorem order_gluedStrebelDiff_edge (e : D.G.Edge) {t : ℝ} (ht : 0 < t ∧ t < D.w e) :
    (gluedStrebelDiff D).order (GluedSurface.edge e t ht) = (0 : ℤ) := by
  have ht_dom : (t : ℂ) ∈ chartDom D (.edge e) := by
    rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht
  have hx_eq : GluedSurface.edge e t ht = gluedEmbed D (.edge e) ⟨(t : ℂ), ht_dom⟩ := by
    rw [gluedEmbed_edge, edgeEmbed_of_im_zero D e ⟨(t : ℂ), ht_dom⟩ (by simp)]
    exact edge_congr D rfl (by simp)
  have hx_src : GluedSurface.edge e t ht ∈ (gluedChart D (.edge e)).source := by
    rw [gluedChart_source]; exact ⟨⟨(t : ℂ), ht_dom⟩, hx_eq.symm⟩
  have hx_app : gluedChart D (.edge e) (GluedSurface.edge e t ht) = (t : ℂ) := by
    rw [hx_eq]; exact gluedChart_apply_embed D (.edge e) ⟨(t : ℂ), ht_dom⟩
  rw [QuadraticDifferential.order_eq_of_mem_maximalAtlas
    (gluedChart_mem_maximalAtlas D (.edge e)) hx_src, hx_app]
  have hev : (gluedStrebelDiff D).coeff (gluedChart D (.edge e)) =ᶠ[𝓝[≠] (t : ℂ)]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds ((chartDom D (.edge e)).isOpen.mem_nhds ht_dom)] with w hw
    exact coeff_gluedStrebelDiff_edge D e hw
  rw [_root_.meromorphicOrderAt_congr hev, (analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
    (analyticOrderAt_eq_zero (f := fun _ : ℂ ↦ (1 : ℂ))).mpr (Or.inr one_ne_zero)]
  rfl

/-- Order of `gluedStrebelDiff D` at a non-pole face point `GluedSurface.face f z hz` (`z ≠ 0`)
equals `0`. -/
theorem order_gluedStrebelDiff_face_ne_zero (f : D.G.Face) {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    (gluedStrebelDiff D).order (GluedSurface.face f z hz) = (0 : ℤ) := by
  have hz_dom : z ∈ chartDom D (.face f) := by rw [mem_chartDom_face, mem_ball_zero_iff]; exact hz
  have hx_src : GluedSurface.face f z hz ∈ (gluedChart D (.face f)).source := by
    rw [gluedChart_source]; exact ⟨⟨z, hz_dom⟩, rfl⟩
  have hx_app : gluedChart D (.face f) (GluedSurface.face f z hz) = z :=
    gluedChart_apply_embed D (.face f) ⟨z, hz_dom⟩
  rw [QuadraticDifferential.order_eq_of_mem_maximalAtlas
    (gluedChart_mem_maximalAtlas D (.face f)) hx_src, hx_app]
  let g : ℂ → ℂ := fun w ↦ -(((D.facePerim f : ℂ) / (2 * Real.pi)) ^ 2) / w ^ 2
  have hg_ana : AnalyticAt ℂ g z :=
    analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hz0)
  have hg_ne : g z ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero
      (Complex.ofReal_ne_zero.mpr (D.facePerim_pos f).ne') two_pi_ne_zero_C)))
    (pow_ne_zero 2 hz0)
  have hev : (gluedStrebelDiff D).coeff (gluedChart D (.face f)) =ᶠ[𝓝[≠] z] g := by
    have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w ≠ 0}) :=
      Metric.isOpen_ball.inter isOpen_ne
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_ball_zero_iff.mpr hz, hz0⟩)]
      with w ⟨hw_b, hw0⟩
    have hw_ne : w ≠ 0 := hw0
    rw [coeff_gluedStrebelDiff_face D f hw_b, ite_eq_right (fun h ↦ absurd h hw_ne)]
  rw [_root_.meromorphicOrderAt_congr hev, hg_ana.meromorphicOrderAt_eq,
    (analyticOrderAt_eq_zero (f := g)).mpr (Or.inr hg_ne)]
  rfl

/-- Finite set of all vertex points of `GluedSurface D`. -/
def vertsFinset : Finset (GluedSurface D) :=
  Finset.univ.map ⟨GluedSurface.vertex, fun _ _ h ↦ GluedSurface.vertex.inj h⟩

/-- Membership in `vertsFinset D`. -/
@[simp]
theorem mem_vertsFinset_iff {x : GluedSurface D} :
    x ∈ vertsFinset D ↔ ∃ v : D.G.Vertex, x = GluedSurface.vertex v := by
  simp only [vertsFinset, Finset.mem_map, Finset.mem_univ, true_and, eq_comm]
  rfl

/-- `GluedSurface.vertex v ∈ vertsFinset D`. -/
theorem mem_vertsFinset (v : D.G.Vertex) : GluedSurface.vertex v ∈ vertsFinset D :=
  (mem_vertsFinset_iff D).mpr ⟨v, rfl⟩

/-- Extract the underlying combinatorial vertex of `z : vertsFinset D`. -/
def vertexOfVert (z : vertsFinset D) : D.G.Vertex :=
  ((mem_vertsFinset_iff D).mp z.2).choose

/-- `GluedSurface.vertex (vertexOfVert D z) = z.1`. -/
@[simp]
theorem vertex_vertexOfVert (z : vertsFinset D) : GluedSurface.vertex (vertexOfVert D z) = z.1 :=
  ((mem_vertsFinset_iff D).mp z.2).choose_spec.symm

/-- `vertexOfVert D ⟨GluedSurface.vertex v, _⟩ = v`. -/
@[simp]
theorem vertexOfVert_mk (v : D.G.Vertex) :
    vertexOfVert D ⟨GluedSurface.vertex v, mem_vertsFinset D v⟩ = v :=
  GluedSurface.vertex.inj (vertex_vertexOfVert D ⟨GluedSurface.vertex v, mem_vertsFinset D v⟩)

/-- Every zero of `gluedStrebelDiff D` lies in `vertsFinset D`. -/
theorem zeroFinset_subset_vertsFinset :
    (gluedStrebelDiff D).zeroFinset ⊆ vertsFinset D := by
  have hst := isStrebelOn_gluedStrebelDiff D
  intro x hx
  have hord := (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp hx
  cases x with
  | face f z hz =>
    exfalso
    by_cases hz0 : z = 0
    · subst hz0
      have hpole := (isStrebelRingPole_gluedStrebelDiff D f).2.2.1
      change (gluedStrebelDiff D).order (polePoint D f) > 0 at hord
      rw [hpole] at hord
      exact absurd (WithTop.coe_lt_coe.mp hord) (by decide)
    · rw [order_gluedStrebelDiff_face_ne_zero D f hz hz0] at hord
      exact absurd (WithTop.coe_lt_coe.mp hord) (by decide)
  | edge e t ht =>
    exfalso
    rw [order_gluedStrebelDiff_edge D e ht] at hord
    exact absurd (WithTop.coe_lt_coe.mp hord) (by decide)
  | vertex v => exact mem_vertsFinset D v

/-- When every vertex of `D.G` has degree `≥ 3`, `vertsFinset D` coincides with the zero finset of
`gluedStrebelDiff D`. -/
theorem vertsFinset_eq_zeroFinset (h3 : D.G.HasMinVertexDegreeThree) :
    vertsFinset D = (gluedStrebelDiff D).zeroFinset := by
  have hst := isStrebelOn_gluedStrebelDiff D
  refine Finset.Subset.antisymm ?_ (zeroFinset_subset_vertsFinset D)
  intro x hx
  obtain ⟨v, rfl⟩ := (mem_vertsFinset_iff D).mp hx
  rw [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top,
    order_gluedStrebelDiff_vertex D v]
  have hv3 : 3 ≤ D.G.vertexDegree v := (D.G.hasMinVertexDegreeThree_iff.mp h3) v
  change ((0 : ℤ) : WithTop ℤ) < (((D.G.vertexDegree v - 2 : ℕ) : ℤ) : WithTop ℤ)
  exact WithTop.coe_lt_coe.mpr (by omega)

/-- Explicit `CriticalAtlas` for `gluedStrebelDiff D` on `vertsFinset D`, using `gluedChart D
(.vert v)` at every vertex `v`. -/
def gluedCriticalAtlas (hF : 3 ≤ D.G.faceCount) :
    CriticalAtlas (isStrebelOn_gluedStrebelDiff D)
      (by rwa [card_polesFinset D]) (gluedStrebelWitness D) (vertsFinset D) where
  hV_zero := zeroFinset_subset_vertsFinset D
  hV_crit := fun x hx ↦ by
    obtain ⟨v, rfl⟩ := (mem_vertsFinset_iff D).mp hx
    rw [mem_criticalSet_gluedStrebelWitness]
    intro _ _ _ h; exact nomatch h
  rOf z := D.vertRad (vertexOfVert D z)
  eOf z := gluedChart D (.vert (vertexOfVert D z))
  hr_pos z := D.vertRad_pos (vertexOfVert D z)
  he_max z := gluedChart_mem_maximalAtlas D (.vert (vertexOfVert D z))
  hz_src z := by
    rw [gluedChart_source, ← vertex_vertexOfVert D z]
    exact ⟨⟨0, by rw [mem_chartDom_vert]; exact Metric.mem_ball_self (D.vertRad_pos _)⟩,
      vertEmbed_zero D _⟩
  he_zero z := by
    rw [← vertex_vertexOfVert D z]
    have h0 : (0 : ℂ) ∈ chartDom D (.vert (vertexOfVert D z)) := by
      rw [mem_chartDom_vert]; exact Metric.mem_ball_self (D.vertRad_pos _)
    have hx : GluedSurface.vertex (vertexOfVert D z) =
        gluedEmbed D (.vert (vertexOfVert D z)) ⟨0, h0⟩ := (vertEmbed_zero D _).symm
    rw [hx, gluedChart_apply_embed]
  he_tgt z := gluedChart_vert_target D (vertexOfVert D z)
  he_poles z := by
    intro x hx hp
    rw [gluedChart_source] at hx
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨f, hf⟩ := (mem_polesFinset_iff D).mp hp
    rcases exists_vert_decomp D (vertexOfVert D z) w with hw0 | ⟨j, t, ht, hwt⟩ | ⟨j, ζ, hζ, hwζ⟩
    · rw [gluedEmbed_vert, vertEmbed_eq_vertex_of_val_zero D hw0] at hf; exact nomatch hf
    · rw [gluedEmbed_vert, vertEmbed_eq_ray_of_val D j ht hwt] at hf
      exact dartEdgePoint_ne_face D _ _ _ _ _ hf
    · rw [gluedEmbed_vert, vertEmbed_eq_sector_of_val D j hζ hwζ] at hf
      exact D.faceCoord_ne_zero _ _ (GluedSurface.face.inj hf).2
  he_verts z := by
    ext x; constructor
    · rintro ⟨hx, hxv⟩
      rw [gluedChart_source] at hx
      obtain ⟨w, rfl⟩ := hx
      obtain ⟨v', hv'⟩ := (mem_vertsFinset_iff D).mp hxv
      rcases exists_vert_decomp D (vertexOfVert D z) w with hw0 | ⟨j, t, ht, hwt⟩ | ⟨j, ζ, hζ, hwζ⟩
      · rw [gluedEmbed_vert, vertEmbed_eq_vertex_of_val_zero D hw0, vertex_vertexOfVert D z]
        rfl
      · rw [gluedEmbed_vert, vertEmbed_eq_ray_of_val D j ht hwt] at hv'
        exact absurd hv' (dartEdgePoint_ne_vertex D _ _ _)
      · rw [gluedEmbed_vert, vertEmbed_eq_sector_of_val D j hζ hwζ] at hv'
        exact nomatch hv'
    · rintro rfl
      refine ⟨?_, z.2⟩
      rw [gluedChart_source, ← vertex_vertexOfVert D z]
      exact ⟨⟨0, by rw [mem_chartDom_vert]; exact Metric.mem_ball_self (D.vertRad_pos _)⟩,
        vertEmbed_zero D _⟩
  he_coeff z w hw := by
    have hord : ((gluedStrebelDiff D).order z.1).untop₀.toNat =
        D.G.vertexDegree (vertexOfVert D z) - 2 := by
      rw [← vertex_vertexOfVert D z, order_gluedStrebelDiff_vertex D (vertexOfVert D z)]
      change (((D.G.vertexDegree (vertexOfVert D z) - 2 : ℕ) : ℤ)).toNat = _
      exact Int.toNat_natCast _
    have hadd : D.G.vertexDegree (vertexOfVert D z) - 2 + 2 = D.G.vertexDegree (vertexOfVert D z) :=
      Nat.sub_add_cancel (D.hdeg (vertexOfVert D z))
    rw [hord, hadd]
    exact coeff_gluedStrebelDiff_vert D (vertexOfVert D z) hw

/-- The combinatorial degree in `gluedCriticalAtlas D hF` equals `D.G.vertexDegree`. -/
theorem deg_gluedCriticalAtlas (hF : 3 ≤ D.G.faceCount) (z : vertsFinset D) :
    (gluedCriticalAtlas D hF).deg z = D.G.vertexDegree (vertexOfVert D z) := by
  have hord : ((gluedStrebelDiff D).order z.1).untop₀.toNat =
      D.G.vertexDegree (vertexOfVert D z) - 2 := by
    rw [← vertex_vertexOfVert D z, order_gluedStrebelDiff_vertex D (vertexOfVert D z)]
    change (((D.G.vertexDegree (vertexOfVert D z) - 2 : ℕ) : ℤ)).toNat = _
    exact Int.toNat_natCast _
  rw [CriticalAtlas.deg_def, CriticalAtlas.ord_def, hord]
  exact Nat.sub_add_cancel (D.hdeg (vertexOfVert D z))

/-- The flat-coordinate radius in `gluedCriticalAtlas D hF` is uniformly `D.flatRad`. -/
theorem rad_gluedCriticalAtlas (hF : 3 ≤ D.G.faceCount) (z : vertsFinset D) :
    (gluedCriticalAtlas D hF).rad z = D.flatRad := by
  rw [CriticalAtlas.rad_def, deg_gluedCriticalAtlas D hF z]
  exact D.vertRad_rpow_half_deg (vertexOfVert D z)

/-! ### 5. Edge Trajectories and Metric Ribbon Graph Isomorphism -/

/-- Explicit unit-speed critical edge trajectory along dart `d : D.G.D` on `(0, D.w (edgeOf d))`. -/
def edgeTraj (d : D.G.D) (t : ℝ) : GluedSurface D :=
  if ht : 0 < t ∧ t < D.w (D.G.edgeOf d) then dartEdgePoint D d ht
  else GluedSurface.vertex (D.G.vertexOf d)

private theorem dartEdgePoint_mem_criticalSet (d : D.G.D) {t : ℝ}
    (ht : 0 < t ∧ t < D.w (D.G.edgeOf d)) :
    dartEdgePoint D d ht ∈ (gluedStrebelWitness D).criticalSet := by
  rw [mem_criticalSet_gluedStrebelWitness]
  intro f z hz h
  exact dartEdgePoint_ne_face D d ht f z hz h

private theorem dartEdgePoint_notMem_vertsFinset (d : D.G.D) {t : ℝ}
    (ht : 0 < t ∧ t < D.w (D.G.edgeOf d)) :
    dartEdgePoint D d ht ∉ vertsFinset D := by
  intro h
  obtain ⟨v, hv⟩ := (mem_vertsFinset_iff D).mp h
  exact dartEdgePoint_ne_vertex D d ht v hv

private theorem edgeTraj_isRegularTraj_canon (e : D.G.Edge) :
    IsRegularTraj (gluedStrebelWitness D) (vertsFinset D) 0 (D.w e)
      (edgeTraj D (D.edgeCanonDart e)) := by
  intro t ht
  have ht' : 0 < t ∧ t < D.w e := ht
  have hte : 0 < t ∧ t < D.w (D.G.edgeOf (D.edgeCanonDart e)) := by
    rwa [D.edgeOf_edgeCanonDart e]
  have hval : edgeTraj D (D.edgeCanonDart e) t = GluedSurface.edge e t ht' := by
    dsimp only [edgeTraj]
    rw [dite_eq_left hte, dartEdgePoint_of_eq D (by rw [D.edgeOf_edgeCanonDart])]
    exact edge_congr D (D.edgeOf_edgeCanonDart e) rfl
  refine ⟨by rw [edgeTraj, dite_eq_left hte]; exact dartEdgePoint_mem_criticalSet D _ hte,
    by rw [edgeTraj, dite_eq_left hte]; exact dartEdgePoint_notMem_vertsFinset D _ hte, ?_⟩
  let r : ℝ := min t (D.w e - t)
  have hr_pos : 0 < r := lt_min ht'.1 (sub_pos.mpr ht'.2)
  let ch : OpenPartialHomeomorph (GluedSurface D) ℂ :=
    shiftBallChart (gluedChart D (.edge e)) (t : ℂ) r
  have hball_sub : Metric.ball (t : ℂ) r ⊆ (gluedChart D (.edge e)).target := by
    intro w hw
    rw [gluedChart_target]
    change w ∈ chartDom D (.edge e)
    rw [mem_chartDom_edge]
    have hre : |w.re - t| < r := by
      have h1 : ‖w - (t : ℂ)‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      have h2 := lt_of_le_of_lt (Complex.abs_re_le_norm (w - (t : ℂ))) h1
      simpa using h2
    exact ⟨by linarith [(abs_lt.mp hre).1, min_le_left t (D.w e - t)],
      by linarith [(abs_lt.mp hre).2, min_le_right t (D.w e - t)]⟩
  have ht_dom : (t : ℂ) ∈ chartDom D (.edge e) := by
    rw [mem_chartDom_edge, Complex.ofReal_re]; exact ht'
  have hx_eq : GluedSurface.edge e t ht' = gluedEmbed D (.edge e) ⟨(t : ℂ), ht_dom⟩ := by
    rw [gluedEmbed_edge, edgeEmbed_of_im_zero D e ⟨(t : ℂ), ht_dom⟩ (by simp)]
    exact edge_congr D rfl (by simp)
  have hchtgt : ch.target = Metric.ball 0 r := shiftBallChart_target hball_sub
  have hx_src : GluedSurface.edge e t ht' ∈ ch.source := by
    have h0_tgt : (0 : ℂ) ∈ ch.target := hchtgt.symm ▸ Metric.mem_ball_self hr_pos
    have hsym : ch.symm 0 = GluedSurface.edge e t ht' := by
      rw [shiftBallChart_symm_apply, zero_add, gluedChart_symm_apply D (.edge e) ht_dom, ← hx_eq]
    exact hsym ▸ ch.map_target h0_tgt
  have hx_ch : ch (GluedSurface.edge e t ht') = 0 := by
    rw [shiftBallChart_apply, hx_eq, gluedChart_apply_embed, sub_self]
  refine ⟨r, ch, hr_pos,
    shiftBallChart_mem_maximalAtlas (gluedChart_mem_maximalAtlas D (.edge e)) _ _,
    hval.symm ▸ hx_src, hval.symm ▸ hx_ch, hchtgt, ?_, ?_, ?_⟩
  · intro x hx hp
    have hx_e := shiftBallChart_source_subset _ _ _ hx
    rw [gluedChart_source] at hx_e
    obtain ⟨ζ, rfl⟩ := hx_e
    obtain ⟨f, hf⟩ := (mem_polesFinset_iff D).mp hp
    rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
    · rw [gluedEmbed_edge, edgeEmbed_of_im_neg D e ζ hneg] at hf
      exact D.faceCoord_ne_zero _ _ (GluedSurface.face.inj hf).2
    · rw [gluedEmbed_edge, edgeEmbed_of_im_zero D e ζ hzero] at hf; exact nomatch hf
    · rw [gluedEmbed_edge, edgeEmbed_of_im_pos D e ζ hpos] at hf
      exact D.faceCoord_ne_zero _ _ (GluedSurface.face.inj hf).2
  · intro w hw
    rw [coeff_shiftBallChart (gluedStrebelDiff D) (gluedChart_mem_maximalAtlas D (.edge e))
      (hchtgt.symm ▸ hw)]
    have hwt : w + (t : ℂ) ∈ chartDom D (.edge e) := by
      have h1 : w + (t : ℂ) ∈ Metric.ball (t : ℂ) r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact mem_ball_zero_iff.mp hw
      have h2 := hball_sub h1
      rwa [gluedChart_target] at h2
    exact coeff_gluedStrebelDiff_edge D e hwt
  · intro s _ hts
    have hts' : 0 < t + s ∧ t + s < D.w e := hts
    have hts_e : 0 < t + s ∧ t + s < D.w (D.G.edgeOf (D.edgeCanonDart e)) := by
      rwa [D.edgeOf_edgeCanonDart e]
    have hts_dom : ((t + s : ℝ) : ℂ) ∈ chartDom D (.edge e) := by
      rw [mem_chartDom_edge, Complex.ofReal_re]; exact hts'
    dsimp only [edgeTraj]
    rw [dite_eq_left hts_e, dartEdgePoint_of_eq D (by rw [D.edgeOf_edgeCanonDart]),
      shiftBallChart_symm_apply, show (s : ℂ) + (t : ℂ) = ((t + s : ℝ) : ℂ) by push_cast; ring,
      gluedChart_symm_apply D (.edge e) hts_dom, gluedEmbed_edge,
      edgeEmbed_of_im_zero D e ⟨((t + s : ℝ) : ℂ), hts_dom⟩ (by simp)]
    exact edge_congr D (D.edgeOf_edgeCanonDart e) (by simp)

/-- `edgeTraj D d` is a unit-speed regular critical trajectory on `(0, D.w (edgeOf d))`. -/
theorem edgeTraj_isRegularTraj (d : D.G.D) :
    IsRegularTraj (gluedStrebelWitness D) (vertsFinset D) 0
      (D.w (D.G.edgeOf d)) (edgeTraj D d) := by
  let e := D.G.edgeOf d
  rcases D.eq_edgeCanonDart_or_edgeRev d with hd | hd
  · have h := edgeTraj_isRegularTraj_canon D e
    rwa [← hd] at h
  · have hrev := (edgeTraj_isRegularTraj_canon D e).rev (c := D.w e)
    rw [sub_self, sub_zero] at hrev
    intro t ht
    obtain ⟨hc, hv, r, ch, hr, hmax, hsrc, hch0, htgt, hpol, hcoeff, hloc⟩ := hrev t ht
    have heq_on : ∀ u ∈ Set.Ioo 0 (D.w e),
        edgeTraj D d u = edgeTraj D (D.edgeCanonDart e) (D.w e - u) := by
      intro u hu
      have hu' : 0 < u ∧ u < D.w e := hu
      have hu_rev : 0 < D.w e - u ∧ D.w e - u < D.w (D.G.edgeOf (D.edgeCanonDart e)) := by
        rw [D.edgeOf_edgeCanonDart]; exact ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
      have hd_ne : d ≠ D.edgeCanonDart e := by rw [hd]; exact D.G.edgeRev_ne _
      dsimp only [edgeTraj]
      rw [dite_eq_left hu', dite_eq_left hu_rev, dartEdgePoint_of_ne D hd_ne,
        dartEdgePoint_of_eq D (by rw [D.edgeOf_edgeCanonDart])]
      exact edge_congr D (D.edgeOf_edgeCanonDart e).symm rfl
    rw [heq_on t ht]
    refine ⟨hc, hv, r, ch, hr, hmax, hsrc, hch0, htgt, hpol, hcoeff, fun s hs hts ↦ ?_⟩
    rw [heq_on (t + s) hts]
    exact hloc s hs hts

/-- Map sending each dart `a : (gluedCriticalAtlas D hF).Dart` to its corresponding dart in
`D.G`. -/
def dartToG (hF : 3 ≤ D.G.faceCount) (a : (gluedCriticalAtlas D hF).Dart) : D.G.D :=
  D.vertDart (vertexOfVert D a.1) (finCongr (deg_gluedCriticalAtlas D hF a.1) a.2)

/-- Inverse map sending each dart `d : D.G.D` to the corresponding dart of `gluedCriticalAtlas`. -/
def dartOfG (hF : 3 ≤ D.G.faceCount) (d : D.G.D) : (gluedCriticalAtlas D hF).Dart :=
  let v := D.G.vertexOf d
  let z : vertsFinset D := ⟨GluedSurface.vertex v, mem_vertsFinset D v⟩
  let hdeg : (gluedCriticalAtlas D hF).deg z = D.G.vertexDegree v :=
    (deg_gluedCriticalAtlas D hF z).trans (congrArg D.G.vertexDegree (vertexOfVert_mk D v))
  ⟨z, finCongr hdeg.symm (D.existsUnique_vertDart d).choose⟩

/-- `dartToG` is a left inverse to `dartOfG`. -/
theorem dartToG_dartOfG (hF : 3 ≤ D.G.faceCount) (d : D.G.D) :
    dartToG D hF (dartOfG D hF d) = d := by
  dsimp only [dartToG, dartOfG]
  set v := D.G.vertexOf d
  set z : vertsFinset D := ⟨GluedSurface.vertex v, mem_vertsFinset D v⟩
  have haux : ∀ (v' : D.G.Vertex) (hv : v' = v)
      (h1 : (gluedCriticalAtlas D hF).deg z = D.G.vertexDegree v')
      (h2 : (gluedCriticalAtlas D hF).deg z = D.G.vertexDegree v)
      (j : Fin (D.G.vertexDegree v)),
      D.vertDart v' (finCongr h1 (finCongr h2.symm j)) = D.vertDart v j := by
    rintro _ rfl h1 h2 j
    have : finCongr h1 (finCongr h2.symm j) = j := by ext; rfl
    rw [this]
  rw [haux (vertexOfVert D z) (vertexOfVert_mk D v) (deg_gluedCriticalAtlas D hF z)
    ((deg_gluedCriticalAtlas D hF z).trans (congrArg D.G.vertexDegree (vertexOfVert_mk D v)))]
  exact (D.existsUnique_vertDart d).choose_spec.1

/-- `dartOfG` is a left inverse to `dartToG`. -/
theorem dartOfG_dartToG (hF : 3 ≤ D.G.faceCount)
    (a : (gluedCriticalAtlas D hF).Dart) :
    dartOfG D hF (dartToG D hF a) = a := by
  rcases a with ⟨z, j⟩
  set v := vertexOfVert D z
  set j' : Fin (D.G.vertexDegree v) := finCongr (deg_gluedCriticalAtlas D hF z) j
  have hv_eq : D.G.vertexOf (D.vertDart v j') = v := D.vertexOf_vertDart v j'
  have hj_spec := (D.existsUnique_vertDart (D.vertDart v j')).choose_spec.1
  have haux : ∀ (v₁ : D.G.Vertex) (hv1 : v₁ = v) (j₁ : Fin (D.G.vertexDegree v₁))
      (hd : D.vertDart v₁ j₁ = D.vertDart v j'),
      let z₁ : vertsFinset D := ⟨GluedSurface.vertex v₁, mem_vertsFinset D v₁⟩
      let hdeg₁ : (gluedCriticalAtlas D hF).deg z₁ = D.G.vertexDegree v₁ :=
        (deg_gluedCriticalAtlas D hF z₁).trans (congrArg D.G.vertexDegree (vertexOfVert_mk D v₁))
      (⟨z₁, finCongr hdeg₁.symm j₁⟩ : (gluedCriticalAtlas D hF).Dart) = ⟨z, j⟩ := by
    rintro _ rfl j₁ hd
    have hj1 : j₁ = j' := D.vertDart_injective v hd
    subst hj1
    have hz1 : (⟨GluedSurface.vertex v, mem_vertsFinset D v⟩ : vertsFinset D) = z :=
      Subtype.ext (vertex_vertexOfVert D z)
    refine Sigma.ext hz1 ?_
    have hval : ∀ (z₁ : vertsFinset D) (hz : z₁ = z)
        (hdeg₁ : (gluedCriticalAtlas D hF).deg z₁ = D.G.vertexDegree v),
        HEq (finCongr hdeg₁.symm j') j := by
      rintro _ rfl hdeg₁
      exact heq_of_eq (by ext; rfl)
    exact hval _ hz1
      ((deg_gluedCriticalAtlas D hF _).trans (congrArg D.G.vertexDegree (vertexOfVert_mk D v)))
  exact haux (D.G.vertexOf (D.vertDart v j')) hv_eq _ hj_spec

private theorem finCongr_finRotate {m n : ℕ} (h : m = n) (j : Fin m) :
    finCongr h (finRotate m j) = finRotate n (finCongr h j) := by
  subst h; rfl

/-- `dartToG` intertwines vertex rotations `rotPerm` and `D.G.rot`. -/
theorem dartToG_rotPerm (hF : 3 ≤ D.G.faceCount)
    (a : (gluedCriticalAtlas D hF).Dart) :
    dartToG D hF ((gluedCriticalAtlas D hF).rotPerm a) = D.G.rot (dartToG D hF a) := by
  rcases a with ⟨z, j⟩
  have hrot : (gluedCriticalAtlas D hF).rotPerm ⟨z, j⟩ =
      ⟨z, finRotate ((gluedCriticalAtlas D hF).deg z) j⟩ := rfl
  rw [hrot]
  dsimp only [dartToG]
  rw [finCongr_finRotate, D.rot_vertDart]

private theorem rayMap_gluedCriticalAtlas (hF : 3 ≤ D.G.faceCount)
    (a : (gluedCriticalAtlas D hF).Dart) {t : ℝ} (ht : 0 < t ∧ t < D.flatRad) :
    (gluedCriticalAtlas D hF).rayMap a t =
      dartEdgePoint D (dartToG D hF a) ⟨ht.1, lt_of_lt_of_le ht.2 (D.flatRad_le_w _)⟩ := by
  rcases a with ⟨z, j⟩
  let v := vertexOfVert D z
  have hdeg : (gluedCriticalAtlas D hF).deg z = D.G.vertexDegree v := deg_gluedCriticalAtlas D hF z
  have hsec : sectorCoord ((gluedCriticalAtlas D hF).deg z) j (t : ℂ) =
      sectorCoord (D.G.vertexDegree v) (finCongr hdeg j) (t : ℂ) := by
    have haux : ∀ {m n : ℕ} (h : m = n) (i : Fin m) (w : ℂ),
        sectorCoord m i w = sectorCoord n (finCongr h i) w := by rintro _ _ rfl _ _; rfl
    exact haux hdeg j (t : ℂ)
  have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht.1)
  have ht_vdom : sectorCoord (D.G.vertexDegree v) (finCongr hdeg j) (t : ℂ) ∈
      chartDom D (.vert v) :=
    sectorCoord_mem_vertDom D (finCongr hdeg j) ht_slit (by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2)
  rw [CriticalAtlas.rayMap_def, hsec]
  change (gluedChart D (.vert v)).symm
    (sectorCoord (D.G.vertexDegree v) (finCongr hdeg j) (t : ℂ)) =
    dartEdgePoint D (D.vertDart v (finCongr hdeg j)) _
  rw [gluedChart_symm_apply D (.vert v) ht_vdom, gluedEmbed_vert,
    vertEmbed_ray D v (finCongr hdeg j) ht ht_vdom]

private theorem dartEdgePoint_eq_small_inj {d₁ d₂ : D.G.D} {s : ℝ}
    (hs : 0 < s ∧ s < D.flatRad)
    (h : dartEdgePoint D d₁ ⟨hs.1, lt_of_lt_of_le hs.2 (D.flatRad_le_w _)⟩ =
      dartEdgePoint D d₂ ⟨hs.1, lt_of_lt_of_le hs.2 (D.flatRad_le_w _)⟩) :
    d₁ = d₂ := by
  by_cases hc1 : d₁ = D.edgeCanonDart (D.G.edgeOf d₁) <;>
    by_cases hc2 : d₂ = D.edgeCanonDart (D.G.edgeOf d₂)
  · rw [dartEdgePoint_of_eq D hc1, dartEdgePoint_of_eq D hc2] at h
    rw [hc1, hc2, (GluedSurface.edge.inj h).1]
  · exfalso
    rw [dartEdgePoint_of_eq D hc1, dartEdgePoint_of_ne D hc2] at h
    have hinj := GluedSurface.edge.inj h
    have := D.four_mul_flatRad_le (D.G.edgeOf d₂)
    linarith [hinj.2, hs.2, D.flatRad_pos]
  · exfalso
    rw [dartEdgePoint_of_ne D hc1, dartEdgePoint_of_eq D hc2] at h
    have hinj := GluedSurface.edge.inj h
    have := D.four_mul_flatRad_le (D.G.edgeOf d₁)
    linarith [hinj.2, hs.2, D.flatRad_pos]
  · rw [dartEdgePoint_of_ne D hc1, dartEdgePoint_of_ne D hc2] at h
    have hd1 := (D.eq_edgeCanonDart_or_edgeRev d₁).resolve_left hc1
    have hd2 := (D.eq_edgeCanonDart_or_edgeRev d₂).resolve_left hc2
    rw [hd1, hd2, (GluedSurface.edge.inj h).1]

/-- Exact dart length and edge-reversal identification for `gluedCriticalAtlas D hF`. -/
theorem dartLen_and_dartRev_gluedCriticalAtlas (hF : 3 ≤ D.G.faceCount)
    (a : (gluedCriticalAtlas D hF).Dart) :
    (gluedCriticalAtlas D hF).dartLen a = D.w (D.G.edgeOf (dartToG D hF a)) ∧
    dartToG D hF ((gluedCriticalAtlas D hF).dartRev a) = D.G.edgeRev (dartToG D hF a) := by
  let A := gluedCriticalAtlas D hF
  let d := dartToG D hF a
  let e := D.G.edgeOf d
  have hrad : A.rad a.1 = D.flatRad := rad_gluedCriticalAtlas D hF a.1
  have hEq_ray : Set.EqOn (edgeTraj D d) (A.rayMap a) (Set.Ioo 0 (A.rad a.1)) := by
    intro t ht
    rw [hrad] at ht
    have ht' : 0 < t ∧ t < D.flatRad := ht
    have htw : 0 < t ∧ t < D.w e := ⟨ht'.1, lt_of_lt_of_le ht'.2 (D.flatRad_le_w e)⟩
    rw [rayMap_gluedCriticalAtlas D hF a ht', edgeTraj, dite_eq_left htw]
  obtain ⟨hle, hEq⟩ := A.dartTraj_unique (δ := A.rad a.1) (A.rad_pos a.1)
    (hrad.symm ▸ D.flatRad_le_w e) (le_refl _) (edgeTraj_isRegularTraj D d) hEq_ray
  have hrev_eq : ∀ s (hs : s ∈ Set.Ioo 0 (D.w e)),
      edgeTraj D d (D.w e - s) =
        dartEdgePoint D (D.G.edgeRev d) (by rw [D.G.edgeOf_edgeRev]; exact ⟨hs.1, hs.2⟩) := by
    intro s hs
    have hs' : 0 < s ∧ s < D.w e := hs
    have hsub : 0 < D.w e - s ∧ D.w e - s < D.w e := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    dsimp only [edgeTraj]
    rw [dite_eq_left hsub]
    by_cases hc : d = D.edgeCanonDart e
    · have hne : D.G.edgeRev d ≠ D.edgeCanonDart (D.G.edgeOf (D.G.edgeRev d)) := by
        rw [D.G.edgeOf_edgeRev, hc, D.edgeOf_edgeCanonDart]; exact D.G.edgeRev_ne _
      rw [dartEdgePoint_of_eq D hc, dartEdgePoint_of_ne D hne]
      exact edge_congr D (D.G.edgeOf_edgeRev d).symm (by rw [D.G.edgeOf_edgeRev])
    · have hrev_c : D.G.edgeRev d = D.edgeCanonDart (D.G.edgeOf (D.G.edgeRev d)) := by
        have h1 := (D.eq_edgeCanonDart_or_edgeRev d).resolve_left hc
        rw [D.G.edgeOf_edgeRev]
        conv_lhs => rw [h1, D.G.edgeRev_apply_apply]
      rw [dartEdgePoint_of_ne D hc, dartEdgePoint_of_eq D hrev_c]
      exact edge_congr D (D.G.edgeOf_edgeRev d).symm (by ring)
  have hlen : A.dartLen a = D.w e := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq.symm
    · exfalso
      have hmem : D.w e ∈ Set.Ioo 0 (A.dartLen a) := ⟨D.w_pos e, hlt⟩
      have hcont1 : Tendsto (A.dartTraj a) (𝓝[<] (D.w e)) (𝓝 (A.dartTraj a (D.w e))) :=
        ((A.dartTraj_isRegularTraj a).continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds hmem)).tendsto.mono_left nhdsWithin_le_nhds
      have hsub_t : Tendsto (fun t : ℝ ↦ D.w e - t) (𝓝[<] (D.w e)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hca : ContinuousAt (fun t : ℝ ↦ D.w e - t) (D.w e) :=
            continuousAt_const.sub continuousAt_id
          simpa [sub_self] using hca.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht
      let a' := dartOfG D hF (D.G.edgeRev d)
      have hcont2 : Tendsto (fun t : ℝ ↦ A.rayMap a' (D.w e - t)) (𝓝[<] (D.w e)) (𝓝 a'.1.1) :=
        (A.rayMap_tendsto a').comp hsub_t
      have hev : A.dartTraj a =ᶠ[𝓝[<] (D.w e)] fun t : ℝ ↦ A.rayMap a' (D.w e - t) := by
        filter_upwards [Ioo_mem_nhdsLT (show D.w e - D.flatRad < D.w e by linarith [D.flatRad_pos])]
          with t ht2
        have ht_w : t ∈ Set.Ioo 0 (D.w e) :=
          ⟨by linarith [ht2.1, D.flatRad_le_w e], ht2.2⟩
        have hs_f : 0 < D.w e - t ∧ D.w e - t < D.flatRad :=
          ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
        rw [← hEq ht_w, rayMap_gluedCriticalAtlas D hF a' hs_f, dartToG_dartOfG D hF]
        have h1 := hrev_eq (D.w e - t) ⟨hs_f.1, lt_of_lt_of_le hs_f.2 (D.flatRad_le_w e)⟩
        simpa [sub_sub_cancel] using h1
      have hval : A.dartTraj a (D.w e) = a'.1.1 := tendsto_nhds_unique (hcont1.congr' hev) hcont2
      exact (A.dartTraj_isRegularTraj a (D.w e) hmem).2.1 (hval.symm ▸ a'.1.2)
  refine ⟨hlen, ?_⟩
  obtain ⟨δ, hδ_pos, _, hterm⟩ := A.dartTraj_terminal a
  let s : ℝ := min δ D.flatRad / 2
  have hs_pos : 0 < s := half_pos (lt_min hδ_pos D.flatRad_pos)
  have hs_δ : s < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ_pos D.flatRad_pos)) (min_le_left _ _)
  have hs_flat : s < D.flatRad :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ_pos D.flatRad_pos)) (min_le_right _ _)
  have hs_w : s < D.w e := lt_of_lt_of_le hs_flat (D.flatRad_le_w e)
  have h1 := hterm s ⟨hs_pos, hs_δ⟩
  rw [hlen, ← hEq ⟨by linarith [hs_w], by linarith [hs_pos]⟩,
    hrev_eq s ⟨hs_pos, hs_w⟩, rayMap_gluedCriticalAtlas D hF (A.dartRev a) ⟨hs_pos, hs_flat⟩] at h1
  exact (dartEdgePoint_eq_small_inj D ⟨hs_pos, hs_flat⟩ h1).symm

/-- Canonical ribbon-graph isomorphism between `(gluedCriticalAtlas D hF).toRibbonGraph` and
`D.G`. -/
def gluedCriticalAtlasIso (hF : 3 ≤ D.G.faceCount) :
    (gluedCriticalAtlas D hF).toRibbonGraph.Iso D.G where
  dart :=
    { toFun := fun a ↦ dartToG D hF ((gluedCriticalAtlas D hF).ofD a)
      invFun := fun d ↦ (gluedCriticalAtlas D hF).toD (dartOfG D hF d)
      left_inv := fun a ↦ dartOfG_dartToG D hF ((gluedCriticalAtlas D hF).ofD a)
      right_inv := fun d ↦ dartToG_dartOfG D hF d }
  map_rot := fun a ↦ dartToG_rotPerm D hF ((gluedCriticalAtlas D hF).ofD a)
  map_edgeRev := fun a ↦
    (dartLen_and_dartRev_gluedCriticalAtlas D hF ((gluedCriticalAtlas D hF).ofD a)).2

/-- The critical metric ribbon graph of `gluedCriticalAtlas D hF` is metric-isomorphic to
`(D.G, D.w)`. -/
theorem gluedCriticalAtlas_areMetricIso (hF : 3 ≤ D.G.faceCount) :
    PaperLib.RibbonGraph.AreMetricIso (gluedCriticalAtlas D hF).toRibbonGraph
      (gluedCriticalAtlas D hF).edgeLen D.G D.w := by
  refine (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr ⟨gluedCriticalAtlasIso D hF, ?_⟩
  rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
  intro e
  obtain ⟨a, rfl⟩ := (gluedCriticalAtlas D hF).toRibbonGraph.edgeOf_surjective e
  rw [PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf]
  change D.w (D.G.edgeOf (dartToG D hF ((gluedCriticalAtlas D hF).ofD a))) =
    (gluedCriticalAtlas D hF).edgeLen
      ((gluedCriticalAtlas D hF).toRibbonGraph.edgeOf ((gluedCriticalAtlas D hF).toD
        ((gluedCriticalAtlas D hF).ofD a)))
  rw [CriticalAtlas.edgeLen_edgeOf]
  exact (dartLen_and_dartRev_gluedCriticalAtlas D hF ((gluedCriticalAtlas D hF).ofD a)).1.symm

end GluedSurface

end TauCeti.RiemannSurface
