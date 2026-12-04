module

public import PaperLib.Geometry.StrebelDessinModuli.GluedSurface

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Convex
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Complex Manifold Structure of the Glued Surface

Equips `GluedSurface D` with its coinduced topology, holomorphic (`C^ω`) manifold structure via
`TauCeti.chartedSpaceOfIsOpenEmbedding`, and explicit maximal-atlas charts `gluedChart`.

## Main declarations

* `TauCeti.RiemannSurface.GluedSurface.gluedEmbed_deck`: holomorphic deck transitions between all
  pairs of chart embeddings (`face`, `edge`, `vert`).
* `TauCeti.RiemannSurface.GluedSurface.instTopologicalSpace`,
  `TauCeti.RiemannSurface.GluedSurface.isOpenEmbedding_gluedEmbed`,
  `TauCeti.RiemannSurface.GluedSurface.instChartedSpace`,
  `TauCeti.RiemannSurface.GluedSurface.instIsManifoldOmega`.
* `TauCeti.RiemannSurface.GluedSurface.gluedChart`,
  `TauCeti.RiemannSurface.GluedSurface.gluedChart_mem_maximalAtlas`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold Metric Set Topology
open scoped Manifold ContDiff

namespace TauCeti.RiemannSurface

namespace GluedSurface

variable (D : GluedRibbon)

/-! ### 1. Convenience Helpers and Analytic Deck Transitions -/

/-- Convenience evaluation of `vertEmbed` at a point whose underlying coordinate is `0`. -/
theorem vertEmbed_eq_vertex_of_val_zero {v : D.G.Vertex} {z : chartDom D (.vert v)}
    (hz : z.1 = 0) : vertEmbed D v z = GluedSurface.vertex v := by
  rw [show z = ⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩ from Subtype.ext hz, vertEmbed_zero]

/-- Convenience evaluation of `vertEmbed` along a critical ray. -/
theorem vertEmbed_eq_ray_of_val {v : D.G.Vertex} {z : chartDom D (.vert v)}
    (j : Fin (D.G.vertexDegree v)) {t : ℝ} (ht : 0 < t ∧ t < D.flatRad)
    (hz : z.1 = sectorCoord (D.G.vertexDegree v) j (t : ℂ)) :
    vertEmbed D v z = dartEdgePoint D (D.vertDart v j) ⟨ht.1, lt_of_lt_of_le ht.2
      (D.flatRad_le_w _)⟩ := by
  have hmem : sectorCoord (D.G.vertexDegree v) j (t : ℂ) ∈ chartDom D (.vert v) := hz ▸ z.2
  rw [show z = ⟨sectorCoord (D.G.vertexDegree v) j (t : ℂ), hmem⟩ from Subtype.ext hz,
    vertEmbed_ray D v j ht hmem]

/-- Convenience evaluation of `vertEmbed` on an open sector. -/
theorem vertEmbed_eq_sector_of_val {v : D.G.Vertex} {z : chartDom D (.vert v)}
    (j : Fin (D.G.vertexDegree v)) {ζ : ℂ} (hζ : ζ ∈ upperHalfDisk D.flatRad)
    (hz : z.1 = sectorCoord (D.G.vertexDegree v) j ζ) :
    vertEmbed D v z = GluedSurface.face (D.G.faceOf (D.vertDart v j))
      (D.faceCoord (D.vertDart v j) ζ) (D.norm_faceCoord_lt_one _ hζ.2) := by
  have hmem : sectorCoord (D.G.vertexDegree v) j ζ ∈ chartDom D (.vert v) := hz ▸ z.2
  rw [show z = ⟨sectorCoord (D.G.vertexDegree v) j ζ, hmem⟩ from Subtype.ext hz,
    vertEmbed_sector D v j hζ hmem]

/-- A `dartEdgePoint` is never a `GluedSurface.vertex`. -/
theorem dartEdgePoint_ne_vertex (d : D.G.D) {t : ℝ} (ht : 0 < t ∧ t < D.w (D.G.edgeOf d))
    (v : D.G.Vertex) : dartEdgePoint D d ht ≠ GluedSurface.vertex v := by
  by_cases hc : d = D.edgeCanonDart (D.G.edgeOf d)
  · rw [dartEdgePoint_of_eq D hc]; exact fun h ↦ nomatch h
  · rw [dartEdgePoint_of_ne D hc]; exact fun h ↦ nomatch h

/-- A `dartEdgePoint` is never a `GluedSurface.face`. -/
theorem dartEdgePoint_ne_face (d : D.G.D) {t : ℝ} (ht : 0 < t ∧ t < D.w (D.G.edgeOf d))
    (f : D.G.Face) (z : ℂ) (hz : ‖z‖ < 1) :
    dartEdgePoint D d ht ≠ GluedSurface.face f z hz := by
  by_cases hc : d = D.edgeCanonDart (D.G.edgeOf d)
  · rw [dartEdgePoint_of_eq D hc]; exact fun h ↦ nomatch h
  · rw [dartEdgePoint_of_ne D hc]; exact fun h ↦ nomatch h

/-- Local holomorphic transition predicate between two glued chart embeddings. -/
private def HasAnalyticDeck (j k : GluedChartIdx D.G)
    (x : chartDom D j) (y : chartDom D k) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f x.1 ∧ deriv f x.1 ≠ 0 ∧ f x.1 = y.1 ∧
    ∀ᶠ w in 𝓝 x.1, ∃ (hwj : w ∈ chartDom D j) (hwk : f w ∈ chartDom D k),
      gluedEmbed D k ⟨f w, hwk⟩ = gluedEmbed D j ⟨w, hwj⟩

private theorem hasAnalyticDeck_refl {j : GluedChartIdx D.G} (x : chartDom D j) :
    HasAnalyticDeck D j j x x := by
  refine ⟨id, analyticAt_id, by simp, rfl, ?_⟩
  filter_upwards [(chartDom D j).isOpen.mem_nhds x.2] with w hw
  exact ⟨hw, hw, rfl⟩

private theorem hasAnalyticDeck_symm {j k : GluedChartIdx D.G}
    {x : chartDom D j} {y : chartDom D k} (h : HasAnalyticDeck D j k x y) :
    HasAnalyticDeck D k j y x := by
  obtain ⟨f, hf, hf', hfx, hagree⟩ := h
  set hsd : HasStrictDerivAt f (deriv f x.1) x.1 := hf.hasStrictDerivAt
  set g : ℂ → ℂ := hsd.localInverse f (deriv f x.1) x.1 hf'
  have hg_ana : AnalyticAt ℂ g y.1 := hfx ▸ hf.analyticAt_localInverse hf'
  have hgy : g y.1 = x.1 := hfx ▸ (hsd.eventually_left_inverse hf').self_of_nhds
  have hgd : HasStrictDerivAt g (deriv f x.1)⁻¹ y.1 := hfx ▸ hsd.to_localInverse hf'
  have hg' : deriv g y.1 ≠ 0 := by rw [hgd.hasDerivAt.deriv]; exact inv_ne_zero hf'
  have hright : ∀ᶠ u in 𝓝 y.1, f (g u) = u := hfx ▸ hsd.eventually_right_inverse hf'
  have hpull : ∀ᶠ u in 𝓝 y.1,
      ∃ (hwj : g u ∈ chartDom D j) (hwk : f (g u) ∈ chartDom D k),
        gluedEmbed D k ⟨f (g u), hwk⟩ = gluedEmbed D j ⟨g u, hwj⟩ :=
    hg_ana.continuousAt.eventually (hgy.symm ▸ hagree)
  refine ⟨g, hg_ana, hg', hgy, ?_⟩
  filter_upwards [hpull, hright, (chartDom D k).isOpen.mem_nhds y.2] with u ⟨hwj, hwk, heq⟩ hfg hu
  refine ⟨hu, hwj, ?_⟩
  have hsub : (⟨f (g u), hwk⟩ : chartDom D k) = ⟨u, hu⟩ := Subtype.ext hfg
  rw [← heq, hsub]

private theorem hasAnalyticDeck_to_deck {j k : GluedChartIdx D.G}
    {x : chartDom D j} {y : chartDom D k} (h : HasAnalyticDeck D j k x y) :
    ∃ T : chartDom D j → chartDom D k,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧ gluedEmbed D k ∘ T =ᶠ[𝓝 x] gluedEmbed D j := by
  obtain ⟨f, hf, _, _, hagree⟩ := h
  let T : chartDom D j → chartDom D k := fun z ↦
    @dite _ (f z.1 ∈ chartDom D k) (Classical.propDecidable _)
      (fun hz ↦ ⟨f z.1, hz⟩) (fun _ ↦ y)
  have hagree_sub : ∀ᶠ z : chartDom D j in 𝓝 x,
      ∃ (hwj : z.1 ∈ chartDom D j) (hwk : f z.1 ∈ chartDom D k),
        gluedEmbed D k ⟨f z.1, hwk⟩ = gluedEmbed D j ⟨z.1, hwj⟩ :=
    continuous_subtype_val.continuousAt.eventually hagree
  refine ⟨T, ?_, ?_⟩
  · refine (TauCeti.ContMDiffAt.subtypeVal_comp_iff (chartDom D k) T x).mp ?_
    have hcomp_eq : (Subtype.val ∘ T) =ᶠ[𝓝 x] (f ∘ Subtype.val) := by
      filter_upwards [hagree_sub] with z ⟨_, hwk, _⟩
      dsimp only [Function.comp_apply, T]
      rw [dite_eq_left hwk]
    have hcmd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (f ∘ Subtype.val) x :=
      contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt)
    exact hcmd.congr_of_eventuallyEq hcomp_eq
  · filter_upwards [hagree_sub] with z ⟨_, hwk, heq⟩
    dsimp only [Function.comp_apply, T]
    rw [dite_eq_left hwk]
    exact heq

/-- Derivative of `D.faceCoord d`. -/
theorem hasDerivAt_faceCoord (d : D.G.D) (ζ : ℂ) :
    HasDerivAt (D.faceCoord d)
      (D.faceCoord d ζ * (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) : ℝ) : ℂ)))
      ζ := by
  have h1 : HasDerivAt (fun w ↦ Complex.I *
      ((2 * Real.pi / D.facePerim (D.G.faceOf d) : ℝ) : ℂ) * w)
      (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) : ℝ) : ℂ)) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul
      (Complex.I * ((2 * Real.pi / D.facePerim (D.G.faceOf d) : ℝ) : ℂ))
  refine ((h1.cexp.const_mul (D.dartPhase d)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (faceCoord_eq D d w).symm)).congr_deriv ?_
  rw [faceCoord_eq D d ζ]; ring

private theorem analyticAt_faceCoord (d : D.G.D) (ζ : ℂ) : AnalyticAt ℂ (D.faceCoord d) ζ := by
  have hdiff : DifferentiableOn ℂ (D.faceCoord d) Set.univ :=
    fun w _ ↦ (hasDerivAt_faceCoord D d w).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt Filter.univ_mem

private theorem deriv_faceCoord_ne_zero (d : D.G.D) (ζ : ℂ) :
    deriv (D.faceCoord d) ζ ≠ 0 := by
  rw [(hasDerivAt_faceCoord D d ζ).deriv]
  have hpos : (0 : ℝ) < 2 * Real.pi / D.facePerim (D.G.faceOf d) :=
    div_pos (mul_pos two_pos Real.pi_pos) (D.facePerim_pos _)
  exact mul_ne_zero (D.faceCoord_ne_zero d ζ)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'))

private theorem analyticAt_sectorCoord {k : ℕ} (j : Fin k) {ζ : ℂ}
    (hζ : ζ ∈ Complex.slitPlane) : AnalyticAt ℂ (sectorCoord k j) ζ := by
  have hdiff : DifferentiableOn ℂ (sectorCoord k j) Complex.slitPlane :=
    fun w hw ↦ (hasDerivAt_sectorCoord_of_slitPlane j hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (Complex.isOpen_slitPlane.mem_nhds hζ)

private theorem deriv_sectorCoord_ne_zero {k : ℕ} (hk : k ≠ 0) (j : Fin k) {ζ : ℂ}
    (hζ : ζ ∈ Complex.slitPlane) : deriv (sectorCoord k j) ζ ≠ 0 := by
  rw [(hasDerivAt_sectorCoord_of_slitPlane j hζ).deriv]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hsc_ne : sectorCoord k j ζ ≠ 0 := by
    rw [sectorCoord_def]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  exact div_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero hkC) hsc_ne)
    (Complex.slitPlane_ne_zero hζ)

/-- Norm formula for `sectorCoord` on `Complex.slitPlane`. -/
theorem norm_sectorCoord_of_slitPlane {k : ℕ} (j : Fin k) {ζ : ℂ}
    (hζ : ζ ∈ Complex.slitPlane) :
    ‖sectorCoord k j ζ‖ = ‖ζ‖ ^ ((2 : ℝ) / (k : ℝ)) := by
  rw [sectorCoord_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp]
  have h2k : ((2 : ℂ) / (k : ℂ)) = (((2 : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k, Complex.re_ofReal_mul, Complex.log_re, mul_comm,
    Real.rpow_def_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hζ))]

/-- Image of a point in `slitPlane ∩ B(0, flatRad)` under `sectorCoord` lies in the vertex chart
domain. -/
theorem sectorCoord_mem_vertDom {v : D.G.Vertex} (j : Fin (D.G.vertexDegree v))
    {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) (hnorm : ‖ζ‖ < D.flatRad) :
    sectorCoord (D.G.vertexDegree v) j ζ ∈ chartDom D (.vert v) := by
  rw [mem_chartDom_vert, mem_ball_zero_iff, norm_sectorCoord_of_slitPlane j hζ, vertRad_eq D]
  have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) := by exact_mod_cast D.G.vertexDegree_pos v
  exact Real.rpow_lt_rpow (norm_nonneg ζ) hnorm (by positivity)

private theorem isOpen_upperHalfDisk (R : ℝ) : IsOpen (upperHalfDisk R) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

/-- Predecessor index `j - 1` modulo `k` for `sectorCoord_neg_pred`. -/
private def predFin {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : Fin k :=
  ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩

private theorem finRotate_predFin : ∀ {k : ℕ} (hk : 2 ≤ k) (j : Fin k),
    finRotate k (predFin hk j) = j
  | 0, hk, _ => by omega
  | n + 1, hk, j => by
    apply Fin.ext
    by_cases hj0 : j.1 = 0
    · have hp : predFin hk j = Fin.last n := by
        apply Fin.ext; simp only [predFin, Fin.val_last, hj0, zero_add, Nat.add_sub_cancel]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hp, finRotate_last, hj0]; rfl
    · have hp : (predFin hk j).1 = j.1 - 1 := by
        simp only [predFin]
        have h1 : j.1 + (n + 1) - 1 = (j.1 - 1) + (n + 1) := by omega
        rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      have hlt : (predFin hk j).1 < n := by omega
      rw [finRotate_of_lt hlt]; exact by change (predFin hk j).1 + 1 = j.1; omega

private theorem vertDart_predFin (v : D.G.Vertex) (j : Fin (D.G.vertexDegree v)) :
    D.vertDart v (predFin (D.hdeg v) j) = D.G.rot⁻¹ (D.vertDart v j) := by
  apply D.G.rot.injective
  rw [D.rot_vertDart, finRotate_predFin]
  change D.vertDart v j = D.G.rot (D.G.rot.symm (D.vertDart v j))
  rw [Equiv.apply_symm_apply]

private theorem rot_inv_eq_facePerm_edgeRev (d : D.G.D) :
    D.G.rot⁻¹ d = D.G.facePerm (D.G.edgeRev d) := by
  rw [D.G.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, D.G.edgeRev_apply_apply]

/-- Distinct edge charts have disjoint images. -/
theorem disjoint_range_edgeEmbed {e₁ e₂ : D.G.Edge} (hne : e₁ ≠ e₂) :
    Disjoint (range (edgeEmbed D e₁)) (range (edgeEmbed D e₂)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨ζ₁, rfl⟩ ⟨ζ₂, h⟩
  set d₁ := D.edgeCanonDart e₁; set d₁' := D.G.edgeRev d₁
  set d₂ := D.edgeCanonDart e₂; set d₂' := D.G.edgeRev d₂
  have h1e : D.G.edgeOf d₁ = e₁ := D.edgeOf_edgeCanonDart e₁
  have h1'e : D.G.edgeOf d₁' = e₁ := by rw [D.G.edgeOf_edgeRev, h1e]
  have h2e : D.G.edgeOf d₂ = e₂ := D.edgeOf_edgeCanonDart e₂
  have h2'e : D.G.edgeOf d₂' = e₂ := by rw [D.G.edgeOf_edgeRev, h2e]
  have hζ1 : 0 < ζ₁.1.re ∧ ζ₁.1.re < D.w e₁ := ζ₁.2
  have hζ2 : 0 < ζ₂.1.re ∧ ζ₂.1.re < D.w e₂ := ζ₂.2
  have hζ1d : 0 < ζ₁.1.re ∧ ζ₁.1.re < D.w (D.G.edgeOf d₁) := by rwa [h1e]
  have hζ2d : 0 < ζ₂.1.re ∧ ζ₂.1.re < D.w (D.G.edgeOf d₂) := by rwa [h2e]
  have hζ1' : 0 < ((D.w e₁ : ℂ) - ζ₁.1).re ∧ ((D.w e₁ : ℂ) - ζ₁.1).re < D.w (D.G.edgeOf d₁') := by
    rw [h1'e]; simp only [Complex.sub_re, Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
  have hζ2' : 0 < ((D.w e₂ : ℂ) - ζ₂.1).re ∧ ((D.w e₂ : ℂ) - ζ₂.1).re < D.w (D.G.edgeOf d₂') := by
    rw [h2'e]; simp only [Complex.sub_re, Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
  rcases lt_trichotomy ζ₁.1.im 0 with h1n | h1z | h1p <;>
    rcases lt_trichotomy ζ₂.1.im 0 with h2n | h2z | h2p
  · rw [edgeEmbed_of_im_neg D e₁ ζ₁ h1n, edgeEmbed_of_im_neg D e₂ ζ₂ h2n] at h
    have hinj := GluedSurface.face.inj h
    have hd := (D.faceCoord_eq_on_edgeIntervals hinj.1 hζ2' hζ1' hinj.2).1
    exact hne (by rw [← h1'e, ← h2'e]; exact congrArg D.G.edgeOf hd.symm)
  · rw [edgeEmbed_of_im_neg D e₁ ζ₁ h1n, edgeEmbed_of_im_zero D e₂ ζ₂ h2z] at h
    exact nomatch h
  · rw [edgeEmbed_of_im_neg D e₁ ζ₁ h1n, edgeEmbed_of_im_pos D e₂ ζ₂ h2p] at h
    have hinj := GluedSurface.face.inj h
    have hd := (D.faceCoord_eq_on_edgeIntervals hinj.1 hζ2d hζ1' hinj.2).1
    exact hne (by rw [← h1'e, ← h2e]; exact congrArg D.G.edgeOf hd.symm)
  · rw [edgeEmbed_of_im_zero D e₁ ζ₁ h1z, edgeEmbed_of_im_neg D e₂ ζ₂ h2n] at h
    exact nomatch h
  · rw [edgeEmbed_of_im_zero D e₁ ζ₁ h1z, edgeEmbed_of_im_zero D e₂ ζ₂ h2z] at h
    exact hne (GluedSurface.edge.inj h).1.symm
  · rw [edgeEmbed_of_im_zero D e₁ ζ₁ h1z, edgeEmbed_of_im_pos D e₂ ζ₂ h2p] at h
    exact nomatch h
  · rw [edgeEmbed_of_im_pos D e₁ ζ₁ h1p, edgeEmbed_of_im_neg D e₂ ζ₂ h2n] at h
    have hinj := GluedSurface.face.inj h
    have hd := (D.faceCoord_eq_on_edgeIntervals hinj.1 hζ2' hζ1d hinj.2).1
    exact hne (by rw [← h1e, ← h2'e]; exact congrArg D.G.edgeOf hd.symm)
  · rw [edgeEmbed_of_im_pos D e₁ ζ₁ h1p, edgeEmbed_of_im_zero D e₂ ζ₂ h2z] at h
    exact nomatch h
  · rw [edgeEmbed_of_im_pos D e₁ ζ₁ h1p, edgeEmbed_of_im_pos D e₂ ζ₂ h2p] at h
    have hinj := GluedSurface.face.inj h
    have hd := (D.faceCoord_eq_on_edgeIntervals hinj.1 hζ2d hζ1d hinj.2).1
    exact hne (by rw [← h1e, ← h2e]; exact congrArg D.G.edgeOf hd.symm)

/-- Distinct vertex charts have disjoint images. -/
theorem disjoint_range_vertEmbed {v₁ v₂ : D.G.Vertex} (hne : v₁ ≠ v₂) :
    Disjoint (range (vertEmbed D v₁)) (range (vertEmbed D v₂)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, rfl⟩ ⟨z₂, h⟩
  rcases exists_vert_decomp D v₁ z₁ with hz1 | ⟨j₁, t₁, ht₁, hz1⟩ | ⟨j₁, ζ₁, hζ₁, hz1⟩ <;>
    rcases exists_vert_decomp D v₂ z₂ with hz2 | ⟨j₂, t₂, ht₂, hz2⟩ | ⟨j₂, ζ₂, hζ₂, hz2⟩
  · rw [vertEmbed_eq_vertex_of_val_zero D hz1, vertEmbed_eq_vertex_of_val_zero D hz2] at h
    exact hne (GluedSurface.vertex.inj h).symm
  · rw [vertEmbed_eq_vertex_of_val_zero D hz1, vertEmbed_eq_ray_of_val D j₂ ht₂ hz2] at h
    exact dartEdgePoint_ne_vertex D _ _ v₁ h
  · rw [vertEmbed_eq_vertex_of_val_zero D hz1, vertEmbed_eq_sector_of_val D j₂ hζ₂ hz2] at h
    exact nomatch h
  · rw [vertEmbed_eq_ray_of_val D j₁ ht₁ hz1, vertEmbed_eq_vertex_of_val_zero D hz2] at h
    exact dartEdgePoint_ne_vertex D _ _ v₂ h.symm
  · rw [vertEmbed_eq_ray_of_val D j₁ ht₁ hz1, vertEmbed_eq_ray_of_val D j₂ ht₂ hz2] at h
    set d₁ := D.vertDart v₁ j₁; set d₂ := D.vertDart v₂ j₂
    by_cases hc1 : d₁ = D.edgeCanonDart (D.G.edgeOf d₁) <;>
      by_cases hc2 : d₂ = D.edgeCanonDart (D.G.edgeOf d₂)
    · rw [dartEdgePoint_of_eq D hc1, dartEdgePoint_of_eq D hc2] at h
      have hd : d₂ = d₁ := by rw [hc1, hc2, (GluedSurface.edge.inj h).1]
      exact hne (by rw [← D.vertexOf_vertDart v₁ j₁, ← D.vertexOf_vertDart v₂ j₂]
                    exact congrArg D.G.vertexOf hd.symm)
    · rw [dartEdgePoint_of_eq D hc1, dartEdgePoint_of_ne D hc2] at h
      have hinj := GluedSurface.edge.inj h
      have := D.four_mul_flatRad_le (D.G.edgeOf d₂)
      linarith [hinj.2, ht₁.2, ht₂.2, D.flatRad_pos]
    · rw [dartEdgePoint_of_ne D hc1, dartEdgePoint_of_eq D hc2] at h
      have hinj := GluedSurface.edge.inj h
      have := D.four_mul_flatRad_le (D.G.edgeOf d₁)
      linarith [hinj.2, ht₁.2, ht₂.2, D.flatRad_pos]
    · rw [dartEdgePoint_of_ne D hc1, dartEdgePoint_of_ne D hc2] at h
      have hd1 : d₁ = D.G.edgeRev (D.edgeCanonDart (D.G.edgeOf d₁)) :=
        (D.eq_edgeCanonDart_or_edgeRev d₁).resolve_left hc1
      have hd2 : d₂ = D.G.edgeRev (D.edgeCanonDart (D.G.edgeOf d₂)) :=
        (D.eq_edgeCanonDart_or_edgeRev d₂).resolve_left hc2
      have hd : d₂ = d₁ := by rw [hd1, hd2, (GluedSurface.edge.inj h).1]
      exact hne (by rw [← D.vertexOf_vertDart v₁ j₁, ← D.vertexOf_vertDart v₂ j₂]
                    exact congrArg D.G.vertexOf hd.symm)
  · rw [vertEmbed_eq_ray_of_val D j₁ ht₁ hz1, vertEmbed_eq_sector_of_val D j₂ hζ₂ hz2] at h
    exact dartEdgePoint_ne_face D _ _ _ _ _ h.symm
  · rw [vertEmbed_eq_sector_of_val D j₁ hζ₁ hz1, vertEmbed_eq_vertex_of_val_zero D hz2] at h
    exact nomatch h
  · rw [vertEmbed_eq_sector_of_val D j₁ hζ₁ hz1, vertEmbed_eq_ray_of_val D j₂ ht₂ hz2] at h
    exact dartEdgePoint_ne_face D _ _ _ _ _ h
  · rw [vertEmbed_eq_sector_of_val D j₁ hζ₁ hz1, vertEmbed_eq_sector_of_val D j₂ hζ₂ hz2] at h
    have hinj := GluedSurface.face.inj h
    have hre1 : |ζ₁.re| < D.flatRad := lt_of_le_of_lt (Complex.abs_re_le_norm ζ₁) hζ₁.1
    have hre2 : |ζ₂.re| < D.flatRad := lt_of_le_of_lt (Complex.abs_re_le_norm ζ₂) hζ₂.1
    have hd := (D.faceCoord_eq_on_vertNeighborhoods hinj.1 hre2 hre1 hinj.2).1
    exact hne (by rw [← D.vertexOf_vertDart v₁ j₁, ← D.vertexOf_vertDart v₂ j₂]
                  exact congrArg D.G.vertexOf hd.symm)

/-- Forward deck transition `edge → face`. -/
private theorem deck_edge_face (e : D.G.Edge) (f : D.G.Face)
    (ζ : chartDom D (.edge e)) (z : chartDom D (.face f))
    (h : edgeEmbed D e ζ = faceEmbed D f z) :
    HasAnalyticDeck D (.edge e) (.face f) ζ z := by
  set d := D.edgeCanonDart e
  set d' := D.G.edgeRev d
  rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
  · rw [edgeEmbed_of_im_neg D e ζ hneg, faceEmbed_apply] at h
    obtain ⟨hf, hz⟩ := GluedSurface.face.inj h
    let g : ℂ → ℂ := fun w ↦ D.faceCoord d' ((D.w e : ℂ) - w)
    have hg_ana : AnalyticAt ℂ g ζ.1 :=
      (analyticAt_faceCoord D d' _).comp (analyticAt_const.sub analyticAt_id)
    have hg_der : deriv g ζ.1 ≠ 0 := by
      have h1 : HasDerivAt g (deriv (D.faceCoord d') ((D.w e : ℂ) - ζ.1) * (0 - 1)) ζ.1 := by
        have hfc := (hasDerivAt_faceCoord D d' ((D.w e : ℂ) - ζ.1)).deriv ▸
          hasDerivAt_faceCoord D d' ((D.w e : ℂ) - ζ.1)
        exact hfc.comp ζ.1 ((hasDerivAt_const ζ.1 (D.w e : ℂ)).sub (hasDerivAt_id ζ.1))
      rw [h1.deriv]
      simp only [zero_sub, mul_neg, mul_one, neg_ne_zero]
      exact deriv_faceCoord_ne_zero D d' _
    refine ⟨g, hg_ana, hg_der, hz, ?_⟩
    have hopen : IsOpen ((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | w.im < 0}) :=
      (chartDom D (.edge e)).isOpen.inter (isOpen_lt Complex.continuous_im continuous_const)
    filter_upwards [hopen.mem_nhds ⟨ζ.2, hneg⟩] with w ⟨hw, hw_neg⟩
    have hgw : g w ∈ chartDom D (.face f) := by
      rw [mem_chartDom_face, mem_ball_zero_iff]
      exact D.norm_faceCoord_lt_one d' (by
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_pos]; exact hw_neg)
    refine ⟨hw, hgw, ?_⟩
    simp only [gluedEmbed_face, gluedEmbed_edge, faceEmbed_apply]
    rw [edgeEmbed_of_im_neg D e ⟨w, hw⟩ hw_neg]
    congr 1; exact hf.symm
  · rw [edgeEmbed_of_im_zero D e ζ hzero, faceEmbed_apply] at h; exact nomatch h
  · rw [edgeEmbed_of_im_pos D e ζ hpos, faceEmbed_apply] at h
    obtain ⟨hf, hz⟩ := GluedSurface.face.inj h
    refine ⟨D.faceCoord d, analyticAt_faceCoord D d ζ.1, deriv_faceCoord_ne_zero D d ζ.1, hz, ?_⟩
    have hopen : IsOpen ((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | 0 < w.im}) :=
      (chartDom D (.edge e)).isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [hopen.mem_nhds ⟨ζ.2, hpos⟩] with w ⟨hw, hw_pos⟩
    have hgw : D.faceCoord d w ∈ chartDom D (.face f) := by
      rw [mem_chartDom_face, mem_ball_zero_iff]
      exact D.norm_faceCoord_lt_one d hw_pos
    refine ⟨hw, hgw, ?_⟩
    simp only [gluedEmbed_face, gluedEmbed_edge, faceEmbed_apply]
    rw [edgeEmbed_of_im_pos D e ⟨w, hw⟩ hw_pos]
    congr 1; exact hf.symm

/-- Forward deck transition `vert → face`. -/
private theorem deck_vert_face (v : D.G.Vertex) (f : D.G.Face)
    (z : chartDom D (.vert v)) (w : chartDom D (.face f))
    (h : vertEmbed D v z = faceEmbed D f w) :
    HasAnalyticDeck D (.vert v) (.face f) z w := by
  set k := D.G.vertexDegree v
  have hk_ne : k ≠ 0 := (D.G.vertexDegree_pos v).ne'
  rcases exists_vert_decomp D v z with hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ₀, hζ₀, hzζ⟩
  · rw [vertEmbed_eq_vertex_of_val_zero D hz0, faceEmbed_apply] at h; exact nomatch h
  · rw [vertEmbed_eq_ray_of_val D j ht hzt, faceEmbed_apply] at h
    exact absurd h (dartEdgePoint_ne_face D _ _ f w.1 _)
  · rw [vertEmbed_eq_sector_of_val D j hζ₀ hzζ, faceEmbed_apply] at h
    obtain ⟨hf, hw⟩ := GluedSurface.face.inj h
    have hζ₀_slit : ζ₀ ∈ Complex.slitPlane := Or.inr hζ₀.2.ne'
    have hs_ana : AnalyticAt ℂ (sectorCoord k j) ζ₀ := analyticAt_sectorCoord j hζ₀_slit
    have hs' : deriv (sectorCoord k j) ζ₀ ≠ 0 := deriv_sectorCoord_ne_zero hk_ne j hζ₀_slit
    set hsd := hs_ana.hasStrictDerivAt
    set sInv : ℂ → ℂ := hsd.localInverse (sectorCoord k j) (deriv (sectorCoord k j) ζ₀) ζ₀ hs'
    have hinv_ana : AnalyticAt ℂ sInv z.1 := hzζ.symm ▸ hs_ana.analyticAt_localInverse hs'
    have hinv_z : sInv z.1 = ζ₀ := hzζ.symm ▸ (hsd.eventually_left_inverse hs').self_of_nhds
    have hinv_d : HasStrictDerivAt sInv (deriv (sectorCoord k j) ζ₀)⁻¹ z.1 :=
      hzζ.symm ▸ hsd.to_localInverse hs'
    have hright : ∀ᶠ u in 𝓝 z.1, sectorCoord k j (sInv u) = u :=
      hzζ.symm ▸ hsd.eventually_right_inverse hs'
    set d := D.vertDart v j
    let g : ℂ → ℂ := D.faceCoord d ∘ sInv
    have hg_ana : AnalyticAt ℂ g z.1 := (analyticAt_faceCoord D d (sInv z.1)).comp hinv_ana
    have hg_der : deriv g z.1 ≠ 0 := by
      have h1 := ((hasDerivAt_faceCoord D d (sInv z.1)).comp z.1 hinv_d.hasDerivAt).deriv
      rw [h1, hinv_z, ← (hasDerivAt_faceCoord D d ζ₀).deriv]
      exact mul_ne_zero (deriv_faceCoord_ne_zero D d ζ₀) (inv_ne_zero hs')
    have hmem_uhd : ∀ᶠ u in 𝓝 z.1, sInv u ∈ upperHalfDisk D.flatRad :=
      hinv_ana.continuousAt.eventually ((isOpen_upperHalfDisk D.flatRad).mem_nhds
        (hinv_z.symm ▸ hζ₀))
    refine ⟨g, hg_ana, hg_der, by simp only [g, Function.comp_apply, hinv_z, hw], ?_⟩
    filter_upwards [(chartDom D (.vert v)).isOpen.mem_nhds z.2, hmem_uhd, hright]
      with u hu huhd hsec
    have hgu : g u ∈ chartDom D (.face f) := by
      rw [mem_chartDom_face, mem_ball_zero_iff]
      exact D.norm_faceCoord_lt_one d huhd.2
    refine ⟨hu, hgu, ?_⟩
    simp only [gluedEmbed_face, gluedEmbed_vert, faceEmbed_apply]
    rw [vertEmbed_eq_sector_of_val D j huhd hsec.symm]
    congr 1; exact hf.symm

/-- Helper for `edge → vert` on open upper/lower half-strip overlaps. -/
private theorem deck_edge_vert_sector (e : D.G.Edge) (v : D.G.Vertex)
    (ζ : chartDom D (.edge e)) (z : chartDom D (.vert v))
    (j : Fin (D.G.vertexDegree v)) (c a : ℂ) (ha : a = 1 ∨ a = -1)
    (hmap : a * ζ.1 + c ∈ upperHalfDisk D.flatRad ∧ z.1 = sectorCoord (D.G.vertexDegree v) j
      (a * ζ.1 + c))
    (hagree : ∀ᶠ w in 𝓝 ζ.1, ∃ (hw : w ∈ chartDom D (.edge e))
      (hloc : a * w + c ∈ upperHalfDisk D.flatRad),
        edgeEmbed D e ⟨w, hw⟩ = GluedSurface.face (D.G.faceOf (D.vertDart v j))
          (D.faceCoord (D.vertDart v j) (a * w + c)) (D.norm_faceCoord_lt_one _ hloc.2)) :
    HasAnalyticDeck D (.edge e) (.vert v) ζ z := by
  have hk_ne : D.G.vertexDegree v ≠ 0 := (D.G.vertexDegree_pos v).ne'
  obtain ⟨hloc0, hz0⟩ := hmap
  have hslit0 : a * ζ.1 + c ∈ Complex.slitPlane := Or.inr hloc0.2.ne'
  let aff : ℂ → ℂ := fun w ↦ a * w + c
  let g : ℂ → ℂ := sectorCoord (D.G.vertexDegree v) j ∘ aff
  have haff_d : HasDerivAt aff a ζ.1 := by
    simpa [aff] using ((hasDerivAt_id ζ.1).const_mul a).add_const c
  have haff_ana : AnalyticAt ℂ aff ζ.1 := (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hg_ana : AnalyticAt ℂ g ζ.1 :=
    AnalyticAt.comp (g := sectorCoord (D.G.vertexDegree v) j) (f := aff)
      (analyticAt_sectorCoord j hslit0) haff_ana
  have ha_ne : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have hg_der : deriv g ζ.1 ≠ 0 := by
    have h1 : HasDerivAt g (deriv (sectorCoord (D.G.vertexDegree v) j) (aff ζ.1) * a) ζ.1 := by
      have hs := (hasDerivAt_sectorCoord_of_slitPlane j hslit0).deriv ▸
        hasDerivAt_sectorCoord_of_slitPlane j hslit0
      exact hs.comp ζ.1 haff_d
    rw [h1.deriv]
    exact mul_ne_zero (deriv_sectorCoord_ne_zero hk_ne j hslit0) ha_ne
  refine ⟨g, hg_ana, hg_der, hz0.symm, ?_⟩
  filter_upwards [hagree] with w ⟨hw, hloc, hedge⟩
  have hslit : aff w ∈ Complex.slitPlane := Or.inr hloc.2.ne'
  have hgv : g w ∈ chartDom D (.vert v) := sectorCoord_mem_vertDom D j hslit hloc.1
  refine ⟨hw, hgv, ?_⟩
  simp only [gluedEmbed_vert, gluedEmbed_edge]
  rw [vertEmbed_eq_sector_of_val D j hloc rfl, hedge]

/-- Forward deck transition `edge → vert`. -/
private theorem deck_edge_vert (e : D.G.Edge) (v : D.G.Vertex)
    (ζ : chartDom D (.edge e)) (z : chartDom D (.vert v))
    (h : edgeEmbed D e ζ = vertEmbed D v z) :
    HasAnalyticDeck D (.edge e) (.vert v) ζ z := by
  set d := D.edgeCanonDart e
  set d' := D.G.edgeRev d
  set k := D.G.vertexDegree v
  have hk2 : 2 ≤ k := D.hdeg v
  have hk_ne : k ≠ 0 := by omega
  have hde : D.G.edgeOf d = e := D.edgeOf_edgeCanonDart e
  have hd'e : D.G.edgeOf d' = e := by rw [D.G.edgeOf_edgeRev, hde]
  rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
  · -- Lower half-strip `ζ.im < 0`: `edgeEmbed` maps via `d'` and `w e - ζ`.
    rw [edgeEmbed_of_im_neg D e ζ hneg] at h
    rcases exists_vert_decomp D v z with hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ₂, hζ₂, hzζ⟩
    · rw [vertEmbed_eq_vertex_of_val_zero D hz0] at h; exact nomatch h
    · rw [vertEmbed_eq_ray_of_val D j ht hzt] at h
      exact absurd h.symm (dartEdgePoint_ne_face D _ _ _ _ _)
    · rw [vertEmbed_eq_sector_of_val D j hζ₂ hzζ] at h
      have hinj := GluedSurface.face.inj h
      have hre1 : 0 < ((D.w e : ℂ) - ζ.1).re ∧
          ((D.w e : ℂ) - ζ.1).re < D.w (D.G.edgeOf d') := by
        rw [hd'e]; simp only [Complex.sub_re, Complex.ofReal_re]
        exact ⟨by linarith [ζ.2.2], by linarith [ζ.2.1]⟩
      have hre2 : |ζ₂.re| < D.flatRad := lt_of_le_of_lt (Complex.abs_re_le_norm ζ₂) hζ₂.1
      have hopen : IsOpen ((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | w.im < 0}) :=
        (chartDom D (.edge e)).isOpen.inter (isOpen_lt Complex.continuous_im continuous_const)
      rcases D.faceCoord_eq_edge_vert hinj.1 hre1 hre2 hinj.2 with ⟨hd_eq, hζ_eq⟩ | ⟨hd_eq, hζ_eq⟩
      · have haff : (-1 : ℂ) * ζ.1 + (D.w e : ℂ) = ζ₂ := by rw [hζ_eq]; ring
        have hloc0 : (-1 : ℂ) * ζ.1 + (D.w e : ℂ) ∈ upperHalfDisk D.flatRad := haff.symm ▸ hζ₂
        refine deck_edge_vert_sector D e v ζ z j (D.w e : ℂ) (-1) (Or.inr rfl)
          ⟨hloc0, by rw [hzζ, haff]⟩ ?_
        have hopen2 : IsOpen (((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | w.im < 0}) ∩
            (fun w ↦ (-1 : ℂ) * w + (D.w e : ℂ)) ⁻¹' upperHalfDisk D.flatRad) :=
          hopen.inter ((isOpen_upperHalfDisk D.flatRad).preimage (by fun_prop))
        filter_upwards [hopen2.mem_nhds ⟨⟨ζ.2, hneg⟩, hloc0⟩] with w ⟨⟨hw, hw_neg⟩, hloc⟩
        refine ⟨hw, hloc, ?_⟩
        rw [edgeEmbed_of_im_neg D e ⟨w, hw⟩ hw_neg]
        congr 1
        · exact congrArg D.G.faceOf hd_eq.symm
        · rw [hd_eq]; congr 1; ring
      · have haff : (-1 : ℂ) * ζ.1 + 0 = ζ₂ := by rw [hζ_eq, hd'e]; ring
        have hloc0 : (-1 : ℂ) * ζ.1 + 0 ∈ upperHalfDisk D.flatRad := haff.symm ▸ hζ₂
        refine deck_edge_vert_sector D e v ζ z j 0 (-1) (Or.inr rfl)
          ⟨hloc0, by rw [hzζ, haff]⟩ ?_
        have hopen2 : IsOpen (((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | w.im < 0}) ∩
            (fun w ↦ (-1 : ℂ) * w + 0) ⁻¹' upperHalfDisk D.flatRad) :=
          hopen.inter ((isOpen_upperHalfDisk D.flatRad).preimage (by fun_prop))
        filter_upwards [hopen2.mem_nhds ⟨⟨ζ.2, hneg⟩, hloc0⟩] with w ⟨⟨hw, hw_neg⟩, hloc⟩
        refine ⟨hw, hloc, ?_⟩
        rw [edgeEmbed_of_im_neg D e ⟨w, hw⟩ hw_neg]
        congr 1
        · rw [hd_eq, D.G.faceOf_facePerm]
        · rw [hd_eq, D.faceCoord_facePerm, hd'e]; congr 1; ring
  · -- Real axis `ζ.im = 0`: crossing a positive critical ray of vertex `v`!
    rw [edgeEmbed_of_im_zero D e ζ hzero] at h
    rcases exists_vert_decomp D v z with hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ₂, hζ₂, hzζ⟩
    · rw [vertEmbed_eq_vertex_of_val_zero D hz0] at h; exact nomatch h
    · rw [vertEmbed_eq_ray_of_val D j ht hzt] at h
      set dj := D.vertDart v j
      set jprev := predFin hk2 j
      by_cases hc : dj = D.edgeCanonDart (D.G.edgeOf dj)
      · rw [dartEdgePoint_of_eq D hc] at h
        obtain ⟨he_eq, ht_eq⟩ := GluedSurface.edge.inj h
        have hdj_eq : dj = d := by rw [hc, ← he_eq]
        have hζ_eq : ζ.1 = (t : ℂ) := Complex.ext ht_eq (by simpa using hzero)
        have hslit0 : ζ.1 ∈ Complex.slitPlane := Or.inl (by rw [hζ_eq]; simpa using ht.1)
        refine ⟨sectorCoord k j, analyticAt_sectorCoord j hslit0,
          deriv_sectorCoord_ne_zero hk_ne j hslit0, by rw [hζ_eq, hzt], ?_⟩
        have hopen : IsOpen ((chartDom D (.edge e) : Set ℂ) ∩ Metric.ball (0 : ℂ) D.flatRad) :=
          (chartDom D (.edge e)).isOpen.inter Metric.isOpen_ball
        have hmem0 : ζ.1 ∈ (chartDom D (.edge e) : Set ℂ) ∩ Metric.ball (0 : ℂ) D.flatRad := by
          refine ⟨ζ.2, ?_⟩
          rw [hζ_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          exact ht.2
        filter_upwards [hopen.mem_nhds hmem0] with w ⟨hw, hw_ball⟩
        have hw_norm : ‖w‖ < D.flatRad := mem_ball_zero_iff.mp hw_ball
        have hw_slit : w ∈ Complex.slitPlane := Or.inl hw.1
        have hgv : sectorCoord k j w ∈ chartDom D (.vert v) :=
          sectorCoord_mem_vertDom D j hw_slit hw_norm
        refine ⟨hw, hgv, ?_⟩
        simp only [gluedEmbed_vert, gluedEmbed_edge]
        rcases lt_trichotomy w.im 0 with hw_neg | hw_zero | hw_pos
        · have hneg_sec : sectorCoord k j w = sectorCoord k jprev (-w) :=
            (sectorCoord_neg_pred hk2 j hw_neg).symm
          have hmw_uhd : -w ∈ upperHalfDisk D.flatRad :=
            ⟨by simpa using hw_norm, by simp [hw_neg]⟩
          have hprev_dart : D.vertDart v jprev = D.G.facePerm d' := by
            rw [vertDart_predFin, rot_inv_eq_facePerm_edgeRev, show D.vertDart v j = d from hdj_eq]
          rw [vertEmbed_eq_sector_of_val D jprev hmw_uhd hneg_sec,
            edgeEmbed_of_im_neg D e ⟨w, hw⟩ hw_neg]
          congr 1
          · rw [hprev_dart, D.G.faceOf_facePerm]
          · rw [hprev_dart, D.faceCoord_facePerm, hd'e]
            exact congrArg (D.faceCoord d') (by ring)
        · have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw_zero)
          have hw_re_lt : w.re < D.flatRad :=
            lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_re_le_norm w)) hw_norm
          rw [vertEmbed_eq_ray_of_val D j ⟨hw.1, hw_re_lt⟩ (congrArg (sectorCoord k j) hw_real),
            edgeEmbed_of_im_zero D e ⟨w, hw⟩ hw_zero]
          have hdj_d : D.vertDart v j = d := hdj_eq
          have h1 := dartEdgePoint_congr D (t₁ := w.re) (t₂ := w.re)
            (ht₁ := ⟨hw.1, lt_of_lt_of_le hw_re_lt (D.flatRad_le_w _)⟩)
            (ht₂ := by rw [hde]; exact hw) hdj_d rfl
          rw [h1, dartEdgePoint_of_eq D (by rw [hde])]
          congr 1
        · have hw_uhd : w ∈ upperHalfDisk D.flatRad := ⟨hw_norm, hw_pos⟩
          rw [vertEmbed_sector D v j hw_uhd hgv, edgeEmbed_of_im_pos D e ⟨w, hw⟩ hw_pos]
          congr 1
          · exact congrArg D.G.faceOf hdj_eq
          · exact congrArg (fun d₀ ↦ D.faceCoord d₀ w) hdj_eq
      · rw [dartEdgePoint_of_ne D hc] at h
        obtain ⟨he_eq, ht_eq⟩ := GluedSurface.edge.inj h
        have hdj_eq : dj = d' := by
          have hrev := (D.eq_edgeCanonDart_or_edgeRev dj).resolve_left hc
          rw [hrev, ← he_eq]
        have hsub0 : (D.w e : ℂ) - ζ.1 = (t : ℂ) := by
          apply Complex.ext
          · simp only [Complex.sub_re, Complex.ofReal_re]
            have hw_eq : D.w (D.G.edgeOf dj) = D.w e := congrArg D.w he_eq.symm
            linarith
          · simp [hzero]
        have hslit0 : (D.w e : ℂ) - ζ.1 ∈ Complex.slitPlane :=
          Or.inl (by rw [hsub0]; simpa using ht.1)
        let g : ℂ → ℂ := fun w ↦ sectorCoord k j ((D.w e : ℂ) - w)
        have hg_ana : AnalyticAt ℂ g ζ.1 :=
          (analyticAt_sectorCoord j hslit0).comp (analyticAt_const.sub analyticAt_id)
        have hg_der : deriv g ζ.1 ≠ 0 := by
          have h1 : HasDerivAt g (deriv (sectorCoord k j) ((D.w e : ℂ) - ζ.1) * (0 - 1)) ζ.1 := by
            have hs := (hasDerivAt_sectorCoord_of_slitPlane j hslit0).deriv ▸
              hasDerivAt_sectorCoord_of_slitPlane j hslit0
            exact hs.comp ζ.1 ((hasDerivAt_const ζ.1 (D.w e : ℂ)).sub (hasDerivAt_id ζ.1))
          rw [h1.deriv]
          simp only [zero_sub, mul_neg, mul_one, neg_ne_zero]
          exact deriv_sectorCoord_ne_zero hk_ne j hslit0
        refine ⟨g, hg_ana, hg_der, by dsimp only [g]; rw [hsub0, hzt], ?_⟩
        have hopen : IsOpen ((chartDom D (.edge e) : Set ℂ) ∩
            (fun w ↦ (D.w e : ℂ) - w) ⁻¹' Metric.ball (0 : ℂ) D.flatRad) :=
          (chartDom D (.edge e)).isOpen.inter (Metric.isOpen_ball.preimage (by fun_prop))
        have hmem0 : ζ.1 ∈ (chartDom D (.edge e) : Set ℂ) ∩
            (fun w ↦ (D.w e : ℂ) - w) ⁻¹' Metric.ball (0 : ℂ) D.flatRad := by
          refine ⟨ζ.2, ?_⟩
          change (D.w e : ℂ) - ζ.1 ∈ Metric.ball (0 : ℂ) D.flatRad
          rw [hsub0, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          exact ht.2
        filter_upwards [hopen.mem_nhds hmem0] with w ⟨hw, hw_ball⟩
        have hw_norm : ‖(D.w e : ℂ) - w‖ < D.flatRad := mem_ball_zero_iff.mp hw_ball
        have hw_slit : (D.w e : ℂ) - w ∈ Complex.slitPlane :=
          Or.inl (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hw.2])
        have hgv : g w ∈ chartDom D (.vert v) := sectorCoord_mem_vertDom D j hw_slit hw_norm
        refine ⟨hw, hgv, ?_⟩
        simp only [gluedEmbed_vert, gluedEmbed_edge]
        rcases lt_trichotomy w.im 0 with hw_neg | hw_zero | hw_pos
        · have hw_uhd : (D.w e : ℂ) - w ∈ upperHalfDisk D.flatRad :=
            ⟨hw_norm, by simp [hw_neg]⟩
          rw [vertEmbed_sector D v j hw_uhd hgv, edgeEmbed_of_im_neg D e ⟨w, hw⟩ hw_neg]
          congr 1
          · exact congrArg D.G.faceOf hdj_eq
          · exact congrArg (fun d₀ ↦ D.faceCoord d₀ ((D.w e : ℂ) - w)) hdj_eq
        · have hsub_real : (D.w e : ℂ) - w = ((D.w e - w.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hw_zero]
          have hsub_pos : 0 < D.w e - w.re := by linarith [hw.2]
          have hsub_lt : D.w e - w.re < D.flatRad := by
            have := lt_of_le_of_lt
              (le_trans (le_abs_self _) (Complex.abs_re_le_norm ((D.w e : ℂ) - w))) hw_norm
            simpa using this
          rw [vertEmbed_eq_ray_of_val D j ⟨hsub_pos, hsub_lt⟩
              (congrArg (sectorCoord k j) hsub_real),
            edgeEmbed_of_im_zero D e ⟨w, hw⟩ hw_zero]
          have hdj_d' : D.vertDart v j = d' := hdj_eq
          have h1 := dartEdgePoint_congr D (t₁ := D.w e - w.re) (t₂ := D.w e - w.re)
            (ht₁ := ⟨hsub_pos, lt_of_lt_of_le hsub_lt (D.flatRad_le_w _)⟩)
            (ht₂ := by rw [hd'e]; exact ⟨hsub_pos, by linarith [hw.1]⟩) hdj_d' rfl
          rw [h1, dartEdgePoint_of_ne D (by rw [hd'e]; exact D.G.edgeRev_ne d)]
          have hw_eq : D.w (D.G.edgeOf d') - (D.w e - w.re) = w.re := by rw [hd'e]; ring
          have h_edge_eq : ∀ (e' : D.G.Edge) (s : ℝ) (hs : 0 < s ∧ s < D.w e')
              (he' : e' = e) (hs' : s = w.re),
              GluedSurface.edge e' s hs = GluedSurface.edge e w.re hw := by
            rintro _ _ _ rfl rfl; rfl
          exact h_edge_eq _ _ _ hd'e hw_eq
        · have hsub_neg : ((D.w e : ℂ) - w).im < 0 := by simp [hw_pos]
          have hneg_sec : g w = sectorCoord k jprev (w - (D.w e : ℂ)) := by
            dsimp only [g]
            rw [← sectorCoord_neg_pred hk2 j hsub_neg, neg_sub]
            rfl
          have hwm_uhd : w - (D.w e : ℂ) ∈ upperHalfDisk D.flatRad :=
            ⟨by rw [← norm_neg, neg_sub]; exact hw_norm, by simp [hw_pos]⟩
          have hprev_dart : D.vertDart v jprev = D.G.facePerm d := by
            rw [vertDart_predFin, rot_inv_eq_facePerm_edgeRev, show D.vertDart v j = d' from hdj_eq,
              D.G.edgeRev_apply_apply]
          rw [vertEmbed_eq_sector_of_val D jprev hwm_uhd hneg_sec,
            edgeEmbed_of_im_pos D e ⟨w, hw⟩ hw_pos]
          congr 1
          · rw [hprev_dart, D.G.faceOf_facePerm]
          · rw [hprev_dart, D.faceCoord_facePerm, hde]
            exact congrArg (D.faceCoord d) (by ring)
    · rw [vertEmbed_eq_sector_of_val D j hζ₂ hzζ] at h; exact nomatch h
  · -- Upper half-strip `ζ.im > 0`: `edgeEmbed` maps via `d` and `ζ`.
    rw [edgeEmbed_of_im_pos D e ζ hpos] at h
    rcases exists_vert_decomp D v z with hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ₂, hζ₂, hzζ⟩
    · rw [vertEmbed_eq_vertex_of_val_zero D hz0] at h; exact nomatch h
    · rw [vertEmbed_eq_ray_of_val D j ht hzt] at h
      exact absurd h.symm (dartEdgePoint_ne_face D _ _ _ _ _)
    · rw [vertEmbed_eq_sector_of_val D j hζ₂ hzζ] at h
      have hinj := GluedSurface.face.inj h
      have hre1 : 0 < ζ.1.re ∧ ζ.1.re < D.w (D.G.edgeOf d) := by rw [hde]; exact ζ.2
      have hre2 : |ζ₂.re| < D.flatRad := lt_of_le_of_lt (Complex.abs_re_le_norm ζ₂) hζ₂.1
      have hopen : IsOpen ((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | 0 < w.im}) :=
        (chartDom D (.edge e)).isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)
      rcases D.faceCoord_eq_edge_vert hinj.1 hre1 hre2 hinj.2 with ⟨hd_eq, hζ_eq⟩ | ⟨hd_eq, hζ_eq⟩
      · have haff : (1 : ℂ) * ζ.1 + 0 = ζ₂ := by rw [hζ_eq]; ring
        have hloc0 : (1 : ℂ) * ζ.1 + 0 ∈ upperHalfDisk D.flatRad := haff.symm ▸ hζ₂
        refine deck_edge_vert_sector D e v ζ z j 0 1 (Or.inl rfl)
          ⟨hloc0, by rw [hzζ, haff]⟩ ?_
        have hopen2 : IsOpen (((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | 0 < w.im}) ∩
            (fun w ↦ (1 : ℂ) * w + 0) ⁻¹' upperHalfDisk D.flatRad) :=
          hopen.inter ((isOpen_upperHalfDisk D.flatRad).preimage (by fun_prop))
        filter_upwards [hopen2.mem_nhds ⟨⟨ζ.2, hpos⟩, hloc0⟩] with w ⟨⟨hw, hw_pos⟩, hloc⟩
        refine ⟨hw, hloc, ?_⟩
        rw [edgeEmbed_of_im_pos D e ⟨w, hw⟩ hw_pos]
        congr 1
        · exact congrArg D.G.faceOf hd_eq.symm
        · rw [hd_eq]; congr 1; ring
      · have haff : (1 : ℂ) * ζ.1 + (-(D.w e : ℂ)) = ζ₂ := by rw [hζ_eq, hde]; ring
        have hloc0 : (1 : ℂ) * ζ.1 + (-(D.w e : ℂ)) ∈ upperHalfDisk D.flatRad := haff.symm ▸ hζ₂
        refine deck_edge_vert_sector D e v ζ z j (-(D.w e : ℂ)) 1 (Or.inl rfl)
          ⟨hloc0, by rw [hzζ, haff]⟩ ?_
        have hopen2 : IsOpen (((chartDom D (.edge e) : Set ℂ) ∩ {w : ℂ | 0 < w.im}) ∩
            (fun w ↦ (1 : ℂ) * w + (-(D.w e : ℂ))) ⁻¹' upperHalfDisk D.flatRad) :=
          hopen.inter ((isOpen_upperHalfDisk D.flatRad).preimage (by fun_prop))
        filter_upwards [hopen2.mem_nhds ⟨⟨ζ.2, hpos⟩, hloc0⟩] with w ⟨⟨hw, hw_pos⟩, hloc⟩
        refine ⟨hw, hloc, ?_⟩
        rw [edgeEmbed_of_im_pos D e ⟨w, hw⟩ hw_pos]
        congr 1
        · rw [hd_eq, D.G.faceOf_facePerm]
        · rw [hd_eq, D.faceCoord_facePerm, hde]; congr 1; ring

/-- Master holomorphic deck-transition theorem across all pairs of chart embeddings. -/
theorem gluedEmbed_deck (j k : GluedChartIdx D.G) (x : chartDom D j) (y : chartDom D k)
    (h : gluedEmbed D j x = gluedEmbed D k y) :
    ∃ T : chartDom D j → chartDom D k,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧ gluedEmbed D k ∘ T =ᶠ[𝓝 x] gluedEmbed D j := by
  refine hasAnalyticDeck_to_deck D (y := y) ?_
  cases j with
  | face f₁ =>
    cases k with
    | face f₂ =>
      simp only [gluedEmbed_face, faceEmbed_apply] at h
      obtain ⟨hf, hz⟩ := GluedSurface.face.inj h
      subst hf
      have hxy : x = y := Subtype.ext hz
      subst hxy
      exact hasAnalyticDeck_refl D x
    | edge e =>
      exact hasAnalyticDeck_symm D (deck_edge_face D e f₁ y x h.symm)
    | vert v =>
      exact hasAnalyticDeck_symm D (deck_vert_face D v f₁ y x h.symm)
  | edge e₁ =>
    cases k with
    | face f =>
      exact deck_edge_face D e₁ f x y h
    | edge e₂ =>
      simp only [gluedEmbed_edge] at h
      have he : e₁ = e₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_range_edgeEmbed D hne) ⟨x, rfl⟩ ⟨y, h.symm⟩
      subst he
      have hxy : x = y := edgeEmbed_injective D e₁ h
      subst hxy
      exact hasAnalyticDeck_refl D x
    | vert v =>
      exact deck_edge_vert D e₁ v x y h
  | vert v₁ =>
    cases k with
    | face f =>
      exact deck_vert_face D v₁ f x y h
    | edge e =>
      exact hasAnalyticDeck_symm D (deck_edge_vert D e v₁ y x h.symm)
    | vert v₂ =>
      simp only [gluedEmbed_vert] at h
      have hv : v₁ = v₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_range_vertEmbed D hne) ⟨x, rfl⟩ ⟨y, h.symm⟩
      subst hv
      have hxy : x = y := vertEmbed_injective D v₁ h
      subst hxy
      exact hasAnalyticDeck_refl D x

/-! ### 2. Coinduced Topology, Complex Manifold Atlas, and Explicit Charts -/

/-- Coinduced topology on `GluedSurface D` from the three chart families. -/
instance instTopologicalSpace : TopologicalSpace (GluedSurface D) :=
  ⨆ idx : GluedChartIdx D.G, TopologicalSpace.coinduced (gluedEmbed D idx) inferInstance

/-- Every chart embedding `gluedEmbed D idx` is continuous. -/
theorem continuous_gluedEmbed (idx : GluedChartIdx D.G) : Continuous (gluedEmbed D idx) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup (fun i : GluedChartIdx D.G ↦
    TopologicalSpace.coinduced (gluedEmbed D i) inferInstance) idx

/-- Every chart embedding `gluedEmbed D idx` is an open map. -/
theorem isOpenMap_gluedEmbed (idx : GluedChartIdx D.G) : IsOpenMap (gluedEmbed D idx) := by
  intro V hV
  rw [isOpen_iSup_iff]
  intro k
  rw [isOpen_coinduced, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hxV, hxy⟩ := hy
  obtain ⟨T, hT, hTeq⟩ := gluedEmbed_deck D k idx y x hxy.symm
  have hTy : T y = x := by
    apply gluedEmbed_injective D idx
    exact (hTeq.self_of_nhds).trans hxy.symm
  have hTmem : T ⁻¹' V ∈ 𝓝 y :=
    hT.continuousAt.preimage_mem_nhds (hV.mem_nhds (hTy.symm ▸ hxV))
  filter_upwards [hTmem, hTeq] with z hzV hzeq
  exact ⟨T z, hzV, hzeq⟩

/-- Every chart embedding `gluedEmbed D idx` is an open embedding. -/
theorem isOpenEmbedding_gluedEmbed (idx : GluedChartIdx D.G) :
    IsOpenEmbedding (gluedEmbed D idx) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_gluedEmbed D idx) (gluedEmbed_injective D idx) (isOpenMap_gluedEmbed D idx)

/-- Glued complex charted-space structure on `GluedSurface D`. -/
instance instChartedSpace : ChartedSpace ℂ (GluedSurface D) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_gluedEmbed D)
    (gluedEmbed_jointly_surjective D)

/-- `GluedSurface D` is a `C^ω` complex manifold (Riemann surface). -/
instance instIsManifoldOmega : IsManifold 𝓘(ℂ) ω (GluedSurface D) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_gluedEmbed D)
    (gluedEmbed_jointly_surjective D) (gluedEmbed_deck D)

/-- Every `chartDom D idx` is nonempty. -/
instance instNonemptyChartDom (idx : GluedChartIdx D.G) : Nonempty (chartDom D idx) := by
  cases idx with
  | face f => exact ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩
  | edge e =>
    exact ⟨⟨((D.w e / 2 : ℝ) : ℂ), by
      rw [mem_chartDom_edge, Complex.ofReal_re]
      exact ⟨by linarith [D.w_pos e], by linarith [D.w_pos e]⟩⟩⟩
  | vert v => exact ⟨⟨0, Metric.mem_ball_self (D.vertRad_pos v)⟩⟩

/-- Open partial homeomorphism identifying `chartDom D idx` with its image in `ℂ`. -/
def chartDomSubHomeo (idx : GluedChartIdx D.G) :
    OpenPartialHomeomorph (chartDom D idx) ℂ :=
  ((chartDom D idx).isOpen.isOpenEmbedding_subtypeVal :
    IsOpenEmbedding (Subtype.val : chartDom D idx → ℂ)).toOpenPartialHomeomorph Subtype.val

/-- Explicit complex chart `GluedSurface D → ℂ` associated to `idx : GluedChartIdx D.G`. -/
def gluedChart (idx : GluedChartIdx D.G) : OpenPartialHomeomorph (GluedSurface D) ℂ :=
  ((isOpenEmbedding_gluedEmbed D idx).toOpenPartialHomeomorph (gluedEmbed D idx)).symm.trans
    (chartDomSubHomeo D idx)

/-- Source of `gluedChart D idx` is `range (gluedEmbed D idx)`. -/
@[simp]
theorem gluedChart_source (idx : GluedChartIdx D.G) :
    (gluedChart D idx).source = range (gluedEmbed D idx) := by
  ext x; simp [gluedChart, chartDomSubHomeo]

/-- Target of `gluedChart D idx` is `(chartDom D idx : Set ℂ)`. -/
@[simp]
theorem gluedChart_target (idx : GluedChartIdx D.G) :
    (gluedChart D idx).target = (chartDom D idx : Set ℂ) := by
  ext w; simp [gluedChart, chartDomSubHomeo]

/-- Forward evaluation of `gluedChart D idx` on `gluedEmbed D idx z` equals `z.1`. -/
@[simp]
theorem gluedChart_apply_embed (idx : GluedChartIdx D.G) (z : chartDom D idx) :
    gluedChart D idx (gluedEmbed D idx z) = z.1 := by
  simp [gluedChart, chartDomSubHomeo, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- Inverse evaluation of `gluedChart D idx` on `w ∈ chartDom D idx` equals `gluedEmbed D idx`. -/
theorem gluedChart_symm_apply (idx : GluedChartIdx D.G) {w : ℂ} (hw : w ∈ chartDom D idx) :
    (gluedChart D idx).symm w = gluedEmbed D idx ⟨w, hw⟩ := by
  have hmem : w ∈ (chartDomSubHomeo D idx).target := by
    simpa [chartDomSubHomeo] using hw
  have hval : (chartDomSubHomeo D idx).symm w = ⟨w, hw⟩ :=
    Subtype.ext ((chartDomSubHomeo D idx).right_inv hmem)
  simp only [gluedChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [hval]
  rfl

/-- Every explicit chart `gluedChart D idx` belongs to the holomorphic maximal atlas. -/
theorem gluedChart_mem_maximalAtlas (idx : GluedChartIdx D.G) :
    gluedChart D idx ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) := by
  refine mem_maximalAtlas_one_of_mdifferentiableOn (fun x hx ↦ ?_) (fun w hw ↦ ?_)
  · rw [gluedChart_source] at hx ⊢
    have h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
        ((isOpenEmbedding_gluedEmbed D idx).toOpenPartialHomeomorph (gluedEmbed D idx)).symm
        (range (gluedEmbed D idx)) :=
      TauCeti.contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding
        (isOpenEmbedding_gluedEmbed D) (gluedEmbed_jointly_surjective D) (gluedEmbed_deck D) idx
    have h2 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (gluedChart D idx) (range (gluedEmbed D idx)) :=
      (contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω)).comp_contMDiffOn h1
    exact ((h2 x hx).of_le le_top).mdifferentiableWithinAt one_ne_zero
  · rw [gluedChart_target] at hw
    have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (gluedEmbed D idx) :=
      TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding
        (isOpenEmbedding_gluedEmbed D) (gluedEmbed_jointly_surjective D) (gluedEmbed_deck D) idx
    have hsub : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (gluedChart D idx).symm w := by
      have hid : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ (chartDomSubHomeo D idx).symm) w := by
        refine contMDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [(chartDom D idx).isOpen.mem_nhds hw] with u hu
        exact (chartDomSubHomeo D idx).right_inv (by simpa [chartDomSubHomeo] using hu)
      have hcsymm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartDomSubHomeo D idx).symm w :=
        (TauCeti.ContMDiffAt.subtypeVal_comp_iff (chartDom D idx) _ w).mp hid
      exact (h1 _).comp w hcsymm
    exact (hsub.of_le le_top).mdifferentiableAt one_ne_zero |>.mdifferentiableWithinAt

end GluedSurface

end TauCeti.RiemannSurface
