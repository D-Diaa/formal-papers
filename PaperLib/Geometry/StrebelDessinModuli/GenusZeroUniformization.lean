module

public import PaperLib.Geometry.StrebelDessinModuli.GluedStrebel
public import PaperLib.Geometry.StrebelDessinModuli.SphereCriticalGraph

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import PaperLib.Geometry.StrebelDessinModuli.GenusZeroPrimitive
import PaperLib.Geometry.StrebelDessinModuli.HarmonicDipole
import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.SphereMap

/-!
# Genus-0 Uniformization of Glued Strebel Surfaces and Existence on the Sphere (C3)

Given a connected genus-`0` metric ribbon graph `(G, w)` with vertex degrees at least `2`, its
glued compact connected Riemann surface `GluedSurface D` is biholomorphic to the Riemann sphere
`OnePoint ℂ`.

## Proof outline

1. **Local primitives and cohomological gluing (`exists_simplePole_meromorphic_of_genus_zero`):**
   Fix a marked pole `p₀ = polePoint D f₀` and obtain a meromorphic dipole `1`-form `α` via
   `exists_dipole_oneForm`. Using `GenusZeroPrimitive`, build local primitives `Pv`, `Pe`, `Pf` on
   all vertex, edge, and face charts (with principal part `c₁⁻¹ / w` on `f₀`). Triple overlaps
   around each face boundary yield a `1`-cocycle, which vanishes in `H¹(D.G; ℂ) = 0`, gluing
   `Pv`, `Pe`, `Pf` into a global function `F : GluedSurface D → ℂ` holomorphic away from `p₀` with
   a simple pole at `p₀`.
2. **Degree-`1` sphere map and Conjunct (C3):**
   `FiniteHolomorphicMap.ofMeromorphic` turns `F` into a degree-`1` holomorphic map
   `GluedSurface D → OnePoint ℂ`, hence a biholomorphism by `biholomorphOfDegreeEqOne`. Pulling
   `gluedStrebelDiff D` back to `OnePoint ℂ` proves **Conjunct (C3)**
   (`exists_sphere_strebel_of_genus_zero`).

## Main declarations

* `TauCeti.RiemannSurface.exists_biholomorph_gluedSurface_onePoint`
* `TauCeti.RiemannSurface.exists_sphere_strebel_of_genus_zero`
-/

public noncomputable section

open scoped ContDiff Manifold
open Complex Filter IsManifold Metric Set Topology

namespace TauCeti.RiemannSurface

/-! ### 1. Global Primitive on `GluedSurface D \ {p₀}` via Cohomological Gluing -/

section GlobalPrimitive

private def openStrip (w : ℝ) : Set ℂ :=
  {ζ : ℂ | 0 < ζ.re ∧ ζ.re < w}

private theorem isOpen_openStrip (w : ℝ) : IsOpen (openStrip w) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private theorem upperHalfDisk_eq (R : ℝ) :
    upperHalfDisk R = ball (0 : ℂ) R ∩ {ζ : ℂ | 0 < ζ.im} := by
  ext ζ
  exact ⟨fun h ↦ ⟨mem_ball_zero_iff.mpr h.1, h.2⟩, fun h ↦ ⟨mem_ball_zero_iff.mp h.1, h.2⟩⟩

private theorem edge_congr (D : GluedRibbon) {e₁ e₂ : D.G.Edge} {t₁ t₂ : ℝ}
    {ht₁ : 0 < t₁ ∧ t₁ < D.w e₁} {ht₂ : 0 < t₂ ∧ t₂ < D.w e₂}
    (he : e₁ = e₂) (ht : t₁ = t₂) :
    GluedSurface.edge (D := D) e₁ t₁ ht₁ = GluedSurface.edge (D := D) e₂ t₂ ht₂ := by
  subst he; subst ht; rfl

private def predFin {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : Fin k :=
  ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩

private theorem finRotate_predFin : ∀ {k : ℕ} (hk : 2 ≤ k) (j : Fin k),
    finRotate k (predFin hk j) = j
  | 0, hk, _ => by omega
  | n + 1, hk, j => by
    apply Fin.ext
    by_cases hj0 : j.1 = 0
    · have hp : predFin hk j = Fin.last n := by
        apply Fin.ext
        simp only [predFin, Fin.val_last, hj0, zero_add, Nat.add_sub_cancel]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hp, finRotate_last, hj0]; rfl
    · have hp : (predFin hk j).1 = j.1 - 1 := by
        simp only [predFin]
        have h1 : j.1 + (n + 1) - 1 = (j.1 - 1) + (n + 1) := by omega
        rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      have hlt : (predFin hk j).1 < n := by omega
      rw [finRotate_of_lt hlt]
      exact show (predFin hk j).1 + 1 = j.1 by omega

private theorem vertDart_predFin (D : GluedRibbon) (v : D.G.Vertex)
    (j : Fin (D.G.vertexDegree v)) :
    D.vertDart v (predFin (D.hdeg v) j) = D.G.rot⁻¹ (D.vertDart v j) := by
  apply D.G.rot.injective
  rw [D.rot_vertDart, finRotate_predFin]
  change D.vertDart v j = D.G.rot (D.G.rot.symm (D.vertDart v j))
  rw [Equiv.apply_symm_apply]

private theorem rot_inv_eq_facePerm_edgeRev (D : GluedRibbon) (d : D.G.D) :
    D.G.rot⁻¹ d = D.G.facePerm (D.G.edgeRev d) := by
  rw [D.G.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, D.G.edgeRev_apply_apply]

private def dartVertIdx (D : GluedRibbon) (d : D.G.D) :
    Fin (D.G.vertexDegree (D.G.vertexOf d)) :=
  (D.existsUnique_vertDart d).exists.choose

private theorem vertDart_dartVertIdx (D : GluedRibbon) (d : D.G.D) :
    D.vertDart (D.G.vertexOf d) (dartVertIdx D d) = d :=
  (D.existsUnique_vertDart d).exists.choose_spec

private theorem dartVertIdx_eq_of_vertDart (D : GluedRibbon) {v : D.G.Vertex}
    {j : Fin (D.G.vertexDegree v)} {d : D.G.D} (h : D.vertDart v j = d) :
    HEq (dartVertIdx D d) j := by
  have hv : D.G.vertexOf d = v := by rw [← h, D.vertexOf_vertDart]
  subst hv
  exact heq_of_eq (D.vertDart_injective _ ((vertDart_dartVertIdx D d).trans h.symm))

private theorem sectorCoord_heq {k₁ k₂ : ℕ} {j₁ : Fin k₁} {j₂ : Fin k₂}
    (hk : k₁ = k₂) (hj : HEq j₁ j₂) (ζ : ℂ) :
    sectorCoord k₁ j₁ ζ = sectorCoord k₂ j₂ ζ := by
  subst hk; rw [eq_of_heq hj]

private theorem vertEmbed_congr_dart (D : GluedRibbon) {d₁ d₂ : D.G.D} (hd : d₁ = d₂) {ζ : ℂ}
    (hz₁ : sectorCoord (D.G.vertexDegree (D.G.vertexOf d₁)) (dartVertIdx D d₁) ζ ∈
      GluedSurface.chartDom D (.vert (D.G.vertexOf d₁)))
    (hz₂ : sectorCoord (D.G.vertexDegree (D.G.vertexOf d₂)) (dartVertIdx D d₂) ζ ∈
      GluedSurface.chartDom D (.vert (D.G.vertexOf d₂))) :
    GluedSurface.vertEmbed D (D.G.vertexOf d₁) ⟨_, hz₁⟩ =
      GluedSurface.vertEmbed D (D.G.vertexOf d₂) ⟨_, hz₂⟩ := by
  subst hd; rfl

private theorem edgeEmbed_eq_vertEmbed_start (D : GluedRibbon) (e : D.G.Edge) {w : ℂ}
    (hw : w ∈ GluedSurface.chartDom D (.edge e)) (hnorm : ‖w‖ < D.flatRad) :
    let d := D.edgeCanonDart e
    let v := D.G.vertexOf d
    let j := dartVertIdx D d
    ∃ hz : sectorCoord (D.G.vertexDegree v) j w ∈ GluedSurface.chartDom D (.vert v),
      GluedSurface.edgeEmbed D e ⟨w, hw⟩ =
        GluedSurface.vertEmbed D v ⟨sectorCoord (D.G.vertexDegree v) j w, hz⟩ := by
  intro d v j
  have hk2 : 2 ≤ D.G.vertexDegree v := D.hdeg v
  have hslit : w ∈ Complex.slitPlane := Or.inl hw.1
  have hz : sectorCoord (D.G.vertexDegree v) j w ∈ GluedSurface.chartDom D (.vert v) :=
    GluedSurface.sectorCoord_mem_vertDom D j hslit hnorm
  refine ⟨hz, ?_⟩
  have hdj : D.vertDart v j = d := vertDart_dartVertIdx D d
  have hde : D.G.edgeOf d = e := D.edgeOf_edgeCanonDart e
  rcases lt_trichotomy w.im 0 with hw_neg | hw_zero | hw_pos
  · let jprev := predFin hk2 j
    have hneg_sec : sectorCoord (D.G.vertexDegree v) j w =
        sectorCoord (D.G.vertexDegree v) jprev (-w) :=
      (sectorCoord_neg_pred hk2 j hw_neg).symm
    have hmw_uhd : -w ∈ upperHalfDisk D.flatRad := ⟨by simpa using hnorm, by simp [hw_neg]⟩
    have hprev_dart : D.vertDart v jprev = D.G.facePerm (D.G.edgeRev d) := by
      rw [vertDart_predFin, rot_inv_eq_facePerm_edgeRev, hdj]
    rw [GluedSurface.vertEmbed_eq_sector_of_val D jprev hmw_uhd hneg_sec,
      GluedSurface.edgeEmbed_of_im_neg D e ⟨w, hw⟩ hw_neg]
    congr 1
    · rw [hprev_dart, D.G.faceOf_facePerm]
    · rw [hprev_dart, D.faceCoord_facePerm, D.G.edgeOf_edgeRev, hde]
      exact congrArg (D.faceCoord (D.G.edgeRev d)) (by ring)
  · have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw_zero)
    have hw_re_lt : w.re < D.flatRad :=
      lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_re_le_norm w)) hnorm
    rw [GluedSurface.vertEmbed_eq_ray_of_val D j ⟨hw.1, hw_re_lt⟩
        (congrArg (sectorCoord (D.G.vertexDegree v) j) hw_real),
      GluedSurface.edgeEmbed_of_im_zero D e ⟨w, hw⟩ hw_zero]
    have h1 := GluedSurface.dartEdgePoint_congr D (t₁ := w.re) (t₂ := w.re)
      (ht₁ := ⟨hw.1, lt_of_lt_of_le hw_re_lt (D.flatRad_le_w _)⟩)
      (ht₂ := by rw [hde]; exact hw) hdj rfl
    rw [h1, GluedSurface.dartEdgePoint_of_eq D (by rw [hde])]
    exact edge_congr D hde.symm rfl
  · have hw_uhd : w ∈ upperHalfDisk D.flatRad := ⟨hnorm, hw_pos⟩
    rw [GluedSurface.vertEmbed_sector D v j hw_uhd hz,
      GluedSurface.edgeEmbed_of_im_pos D e ⟨w, hw⟩ hw_pos]
    congr 1
    · exact congrArg D.G.faceOf hdj.symm
    · exact congrArg (fun d₀ ↦ D.faceCoord d₀ w) hdj.symm

private theorem edgeEmbed_eq_vertEmbed_end (D : GluedRibbon) (e : D.G.Edge) {w : ℂ}
    (hw : w ∈ GluedSurface.chartDom D (.edge e)) (hnorm : ‖(D.w e : ℂ) - w‖ < D.flatRad) :
    let d' := D.G.edgeRev (D.edgeCanonDart e)
    let v := D.G.vertexOf d'
    let j := dartVertIdx D d'
    ∃ hz : sectorCoord (D.G.vertexDegree v) j ((D.w e : ℂ) - w) ∈ GluedSurface.chartDom D (.vert v),
      GluedSurface.edgeEmbed D e ⟨w, hw⟩ =
        GluedSurface.vertEmbed D v
          ⟨sectorCoord (D.G.vertexDegree v) j ((D.w e : ℂ) - w), hz⟩ := by
  intro d' v j
  have hk2 : 2 ≤ D.G.vertexDegree v := D.hdeg v
  have hslit : (D.w e : ℂ) - w ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hw.2])
  have hz : sectorCoord (D.G.vertexDegree v) j ((D.w e : ℂ) - w) ∈
      GluedSurface.chartDom D (.vert v) :=
    GluedSurface.sectorCoord_mem_vertDom D j hslit hnorm
  refine ⟨hz, ?_⟩
  have hdj : D.vertDart v j = d' := vertDart_dartVertIdx D d'
  have hd'e : D.G.edgeOf d' = e := by rw [D.G.edgeOf_edgeRev, D.edgeOf_edgeCanonDart]
  rcases lt_trichotomy w.im 0 with hw_neg | hw_zero | hw_pos
  · have hw_uhd : (D.w e : ℂ) - w ∈ upperHalfDisk D.flatRad := ⟨hnorm, by simp [hw_neg]⟩
    rw [GluedSurface.vertEmbed_sector D v j hw_uhd hz,
      GluedSurface.edgeEmbed_of_im_neg D e ⟨w, hw⟩ hw_neg]
    congr 1
    · exact congrArg D.G.faceOf hdj.symm
    · exact congrArg (fun d₀ ↦ D.faceCoord d₀ ((D.w e : ℂ) - w)) hdj.symm
  · have hsub_real : (D.w e : ℂ) - w = ((D.w e - w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hw_zero]
    have hre_lt : D.w e - w.re < D.flatRad := by
      have := Complex.abs_re_le_norm ((D.w e : ℂ) - w)
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith [le_abs_self (D.w e - w.re)]
    rw [GluedSurface.vertEmbed_eq_ray_of_val D j ⟨by linarith [hw.2], hre_lt⟩
        (congrArg (sectorCoord (D.G.vertexDegree v) j) hsub_real),
      GluedSurface.edgeEmbed_of_im_zero D e ⟨w, hw⟩ hw_zero]
    have hne_c : d' ≠ D.edgeCanonDart (D.G.edgeOf d') := by
      rw [hd'e]; exact D.G.edgeRev_ne _
    have h1 := GluedSurface.dartEdgePoint_congr D (t₁ := D.w e - w.re) (t₂ := D.w e - w.re)
      (ht₁ := ⟨by linarith [hw.2], lt_of_lt_of_le hre_lt (D.flatRad_le_w _)⟩)
      (ht₂ := by rw [hd'e]; exact ⟨by linarith [hw.2], by linarith [hw.1]⟩) hdj rfl
    rw [h1, GluedSurface.dartEdgePoint_of_ne D hne_c]
    exact edge_congr D hd'e.symm (by rw [hd'e]; ring)
  · let jprev := predFin hk2 j
    have hneg_sec : sectorCoord (D.G.vertexDegree v) j ((D.w e : ℂ) - w) =
        sectorCoord (D.G.vertexDegree v) jprev (-((D.w e : ℂ) - w)) :=
      (sectorCoord_neg_pred hk2 j (by simp [hw_pos])).symm
    have hmw_uhd : -((D.w e : ℂ) - w) ∈ upperHalfDisk D.flatRad :=
      ⟨by rw [norm_neg]; exact hnorm, by simp [hw_pos]⟩
    have hprev_dart : D.vertDart v jprev = D.G.facePerm (D.edgeCanonDart e) := by
      rw [vertDart_predFin, rot_inv_eq_facePerm_edgeRev, hdj, D.G.edgeRev_apply_apply]
    rw [GluedSurface.vertEmbed_eq_sector_of_val D jprev hmw_uhd hneg_sec,
      GluedSurface.edgeEmbed_of_im_pos D e ⟨w, hw⟩ hw_pos]
    congr 1
    · rw [hprev_dart, D.G.faceOf_facePerm]
    · rw [hprev_dart, D.faceCoord_facePerm, D.edgeOf_edgeCanonDart]
      exact congrArg (D.faceCoord (D.edgeCanonDart e)) (by ring)

/-- Given a connected genus-`0` ribbon graph `D` and a marked face `f₀`, there exists a global
function `F : GluedSurface D → ℂ` holomorphic away from `polePoint D f₀` with a simple pole at
`polePoint D f₀` (`F (faceEmbed D f₀ w) = c₁⁻¹ * w⁻¹ + G w`, `c₁ ≠ 0`, `G` analytic on `ball 0 1`).
-/
private theorem exists_simplePole_meromorphic_of_genus_zero (D : GluedRibbon)
    (hgenus : D.G.genus = 0) (f₀ : D.G.Face) :
    ∃ (F : GluedSurface D → ℂ) (c₁ : ℂ) (G : ℂ → ℂ),
      c₁ ≠ 0 ∧ AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) ∧
      (∀ x : GluedSurface D, x ≠ GluedSurface.polePoint D f₀ →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) ∧
      (∀ w (hw : w ∈ ball (0 : ℂ) 1), w ≠ 0 →
        F (GluedSurface.faceEmbed D f₀ ⟨w, hw⟩) = c₁⁻¹ * w⁻¹ + G w) := by
  classical
  set p₀ : GluedSurface D := GluedSurface.polePoint D f₀
  -- Step 1: Obtain the dipole 1-form `α` at `p₀` and transfer to `gluedChart (.face f₀)`.
  obtain ⟨α, r, g, hr, _, hholo, hg_ana, hprin⟩ := exists_dipole_oneForm p₀
  obtain ⟨c₁, G₀, hc₁_ne, hG₀_ana, hP₀_deriv⟩ :=
    exists_dipole_facePrimitive D f₀ hr hholo hg_ana hprin
  -- Step 2: Construct local primitives `Pv`, `Pe`, `Pf` on every vertex, edge, and face chart.
  have hcoeff_holo_vert (v : D.G.Vertex) :
      DifferentiableOn ℂ (α.coeff (GluedSurface.gluedChart D (.vert v)))
        (ball (0 : ℂ) (D.vertRad v)) := by
    intro z hz
    have hsrc : (GluedSurface.gluedChart D (.vert v)).symm z ∈
        (GluedSurface.gluedChart D (.vert v)).source :=
      (GluedSurface.gluedChart D (.vert v)).map_target (by simpa using hz)
    have hne : (GluedSurface.gluedChart D (.vert v)).symm z ≠ p₀ := by
      rw [GluedSurface.gluedChart_symm_apply D (.vert v) hz, GluedSurface.gluedEmbed_vert]
      intro heq
      rcases GluedSurface.exists_vert_decomp D v ⟨z, hz⟩ with
        h0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzz⟩
      · rw [GluedSurface.vertEmbed_eq_vertex_of_val_zero D h0] at heq; exact nomatch heq
      · rw [GluedSurface.vertEmbed_eq_ray_of_val D j ht hzt] at heq
        exact GluedSurface.dartEdgePoint_ne_face D _ _ _ _ _ heq
      · rw [GluedSurface.vertEmbed_eq_sector_of_val D j hζ hzz] at heq
        exact D.faceCoord_ne_zero _ _ (GluedSurface.face.inj heq).2
    have hana := (OneForm.holomorphicAt_iff_of_mem_maximalAtlas
      (GluedSurface.gluedChart_mem_maximalAtlas D (.vert v)) hsrc).mp (hholo _ hne)
    rw [(GluedSurface.gluedChart D (.vert v)).right_inv (by simpa using hz)] at hana
    exact hana.differentiableAt.differentiableWithinAt
  have hcoeff_holo_edge (e : D.G.Edge) :
      DifferentiableOn ℂ (α.coeff (GluedSurface.gluedChart D (.edge e))) (openStrip (D.w e)) := by
    intro ζ hζ
    have hsrc : (GluedSurface.gluedChart D (.edge e)).symm ζ ∈
        (GluedSurface.gluedChart D (.edge e)).source :=
      (GluedSurface.gluedChart D (.edge e)).map_target (by simpa [openStrip] using hζ)
    have hne : (GluedSurface.gluedChart D (.edge e)).symm ζ ≠ p₀ := by
      rw [GluedSurface.gluedChart_symm_apply D (.edge e) hζ, GluedSurface.gluedEmbed_edge]
      intro heq
      rcases lt_trichotomy ζ.im 0 with hneg | hzero | hpos
      · rw [GluedSurface.edgeEmbed_of_im_neg D e ⟨ζ, hζ⟩ hneg] at heq
        exact D.faceCoord_ne_zero _ _ (GluedSurface.face.inj heq).2
      · rw [GluedSurface.edgeEmbed_of_im_zero D e ⟨ζ, hζ⟩ hzero] at heq
        exact nomatch heq
      · rw [GluedSurface.edgeEmbed_of_im_pos D e ⟨ζ, hζ⟩ hpos] at heq
        exact D.faceCoord_ne_zero _ _ (GluedSurface.face.inj heq).2
    have hana := (OneForm.holomorphicAt_iff_of_mem_maximalAtlas
      (GluedSurface.gluedChart_mem_maximalAtlas D (.edge e)) hsrc).mp (hholo _ hne)
    rw [(GluedSurface.gluedChart D (.edge e)).right_inv (by simpa [openStrip] using hζ)] at hana
    exact hana.differentiableAt.differentiableWithinAt
  have hcoeff_holo_face (f : D.G.Face) (hf : f ≠ f₀) :
      DifferentiableOn ℂ (α.coeff (GluedSurface.gluedChart D (.face f))) (ball (0 : ℂ) 1) := by
    intro z hz
    have hsrc : (GluedSurface.gluedChart D (.face f)).symm z ∈
        (GluedSurface.gluedChart D (.face f)).source :=
      (GluedSurface.gluedChart D (.face f)).map_target (by simpa using hz)
    have hne : (GluedSurface.gluedChart D (.face f)).symm z ≠ p₀ := by
      rw [GluedSurface.gluedChart_symm_apply D (.face f) hz, GluedSurface.gluedEmbed_face]
      intro heq
      exact hf (GluedSurface.face.inj heq).1
    have hana := (OneForm.holomorphicAt_iff_of_mem_maximalAtlas
      (GluedSurface.gluedChart_mem_maximalAtlas D (.face f)) hsrc).mp (hholo _ hne)
    rw [(GluedSurface.gluedChart D (.face f)).right_inv (by simpa using hz)] at hana
    exact hana.differentiableAt.differentiableWithinAt
  choose Pv hPv using fun v : D.G.Vertex ↦ (hcoeff_holo_vert v).isExactOn_ball
  choose Pe hPe using fun e : D.G.Edge ↦ exists_primitive_on_strip (D.w_pos e) (hcoeff_holo_edge e)
  have hex_Pf (f : D.G.Face) :
      ∃ P : ℂ → ℂ,
        (f = f₀ → ∀ w, P w = c₁⁻¹ * w⁻¹ + G₀ w) ∧
        (∀ w ∈ ball (0 : ℂ) 1, (f = f₀ → w ≠ 0) →
          HasDerivAt P (α.coeff (GluedSurface.gluedChart D (.face f)) w) w) := by
    by_cases hf : f = f₀
    · subst hf
      exact ⟨fun w ↦ c₁⁻¹ * w⁻¹ + G₀ w, fun _ _ ↦ rfl, fun w hw hne ↦ hP₀_deriv w ⟨hw, hne rfl⟩⟩
    · obtain ⟨P, hP⟩ := (hcoeff_holo_face f hf).isExactOn_ball
      exact ⟨P, fun h ↦ absurd h hf, fun w hw _ ↦ hP w hw⟩
  choose Pf hPf_f₀ hPf using hex_Pf
  -- Step 3: Constant discrepancy functions `γ`, `δ`, `c` on the three convex overlap families.
  -- 3a. Face–Edge overlap (`γ d`).
  have hγ_const (d : D.G.D) :
      ∃ γ : ℂ,
        (d = D.edgeCanonDart (D.G.edgeOf d) →
          ∀ ζ ∈ openStrip (D.w (D.G.edgeOf d)), 0 < ζ.im →
            Pf (D.G.faceOf d) (D.faceCoord d ζ) - Pe (D.G.edgeOf d) ζ = γ) ∧
        (d ≠ D.edgeCanonDart (D.G.edgeOf d) →
          ∀ ζ ∈ openStrip (D.w (D.G.edgeOf d)), ζ.im < 0 →
            Pf (D.G.faceOf d) (D.faceCoord d ((D.w (D.G.edgeOf d) : ℂ) - ζ)) -
              Pe (D.G.edgeOf d) ζ = γ) := by
    set e := D.G.edgeOf d
    set f := D.G.faceOf d
    by_cases hc : d = D.edgeCanonDart e
    · let U : Set ℂ := openStrip (D.w e) ∩ {ζ : ℂ | 0 < ζ.im}
      have hU_open : IsOpen U :=
        (isOpen_openStrip (D.w e)).inter (isOpen_lt continuous_const Complex.continuous_im)
      have hU_conv : Convex ℝ U :=
        ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (D.w e))).inter
          (convex_halfSpace_im_gt 0)
      let ζ₀ : ℂ := ((D.w e / 2 : ℝ) : ℂ) + Complex.I
      have hζ₀ : ζ₀ ∈ U := by
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [ζ₀] <;> linarith [D.w_pos e]
      have hzero : ∀ ζ ∈ U,
          HasDerivAt (fun u ↦ Pf f (D.faceCoord d u) - Pe e u) 0 ζ := by
        intro ζ hζ
        have hcomp : ∀ᶠ u in 𝓝 ζ,
            (GluedSurface.gluedChart D (.face f)).symm (D.faceCoord d u) =
              (GluedSurface.gluedChart D (.edge e)).symm u := by
          filter_upwards [hU_open.mem_nhds hζ] with u hu
          have hfm : D.faceCoord d u ∈ GluedSurface.chartDom D (.face f) :=
            mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d hu.2)
          rw [GluedSurface.gluedChart_symm_apply D (.face f) hfm,
            GluedSurface.gluedChart_symm_apply D (.edge e) hu.1,
            GluedSurface.gluedEmbed_face, GluedSurface.gluedEmbed_edge,
            GluedSurface.edgeEmbed_of_im_pos D e ⟨u, hu.1⟩ hu.2]
          change GluedSurface.face f (D.faceCoord d u) _ =
            GluedSurface.face (D.G.faceOf (D.edgeCanonDart e)) (D.faceCoord (D.edgeCanonDart e) u) _
          congr 1
          · exact congrArg D.G.faceOf hc
          · exact congrArg (fun d₀ ↦ D.faceCoord d₀ u) hc
        have h1 : HasDerivAt (Pf f ∘ D.faceCoord d)
            (α.coeff (GluedSurface.gluedChart D (.edge e)) ζ) ζ :=
          hasDerivAt_primitive_comp (GluedSurface.gluedChart_mem_maximalAtlas D (.edge e))
            (GluedSurface.gluedChart_mem_maximalAtlas D (.face f))
            (by simpa [openStrip] using hζ.1)
            (by simpa using mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d hζ.2))
            (GluedSurface.hasDerivAt_faceCoord D d ζ).differentiableAt hcomp
            (hPf f _ (mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d hζ.2))
              (fun _ ↦ D.faceCoord_ne_zero d ζ))
        have hsub := h1.fun_sub (hPe e ζ hζ.1.1 hζ.1.2)
        rwa [sub_self] at hsub
      refine ⟨Pf f (D.faceCoord d ζ₀) - Pe e ζ₀,
        fun _ ζ hζ him ↦ eq_const_on_convex hU_conv hzero hζ₀ ζ ⟨hζ, him⟩,
        fun hne ↦ absurd hc hne⟩
    · have hrev : d = D.G.edgeRev (D.edgeCanonDart e) :=
        (D.eq_edgeCanonDart_or_edgeRev d).resolve_left hc
      let U : Set ℂ := openStrip (D.w e) ∩ {ζ : ℂ | ζ.im < 0}
      have hU_open : IsOpen U :=
        (isOpen_openStrip (D.w e)).inter (isOpen_lt Complex.continuous_im continuous_const)
      have hU_conv : Convex ℝ U :=
        ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (D.w e))).inter
          (convex_halfSpace_im_lt 0)
      let ζ₀ : ℂ := ((D.w e / 2 : ℝ) : ℂ) - Complex.I
      have hζ₀ : ζ₀ ∈ U := by
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [ζ₀] <;> linarith [D.w_pos e]
      let T : ℂ → ℂ := fun u ↦ D.faceCoord d ((D.w e : ℂ) - u)
      have hzero : ∀ ζ ∈ U, HasDerivAt (fun u ↦ Pf f (T u) - Pe e u) 0 ζ := by
        intro ζ hζ
        have him_pos : ∀ {u : ℂ}, u ∈ U → 0 < ((D.w e : ℂ) - u).im := fun {u} hu ↦ by
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_pos]
          exact hu.2
        have hcomp : ∀ᶠ u in 𝓝 ζ,
            (GluedSurface.gluedChart D (.face f)).symm (T u) =
              (GluedSurface.gluedChart D (.edge e)).symm u := by
          filter_upwards [hU_open.mem_nhds hζ] with u hu
          have hfm : T u ∈ GluedSurface.chartDom D (.face f) :=
            mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d (him_pos hu))
          rw [GluedSurface.gluedChart_symm_apply D (.face f) hfm,
            GluedSurface.gluedChart_symm_apply D (.edge e) hu.1,
            GluedSurface.gluedEmbed_face, GluedSurface.gluedEmbed_edge,
            GluedSurface.edgeEmbed_of_im_neg D e ⟨u, hu.1⟩ hu.2]
          change GluedSurface.face f (T u) _ =
            GluedSurface.face (D.G.faceOf (D.G.edgeRev (D.edgeCanonDart e)))
              (D.faceCoord (D.G.edgeRev (D.edgeCanonDart e)) ((D.w e : ℂ) - u)) _
          congr 1
          · exact congrArg D.G.faceOf hrev
          · exact congrArg (fun d₀ ↦ D.faceCoord d₀ ((D.w e : ℂ) - u)) hrev
        have hT_diff : DifferentiableAt ℂ T ζ :=
          (GluedSurface.hasDerivAt_faceCoord D d _).differentiableAt.comp ζ
            ((differentiableAt_const _).sub differentiableAt_id)
        have hT_ball : T ζ ∈ ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d (him_pos hζ))
        have h1 : HasDerivAt (Pf f ∘ T) (α.coeff (GluedSurface.gluedChart D (.edge e)) ζ) ζ :=
          hasDerivAt_primitive_comp (GluedSurface.gluedChart_mem_maximalAtlas D (.edge e))
            (GluedSurface.gluedChart_mem_maximalAtlas D (.face f))
            (by simpa [openStrip] using hζ.1) (by simpa using hT_ball)
            hT_diff hcomp (hPf f _ hT_ball (fun _ ↦ D.faceCoord_ne_zero d _))
        have hsub := h1.fun_sub (hPe e ζ hζ.1.1 hζ.1.2)
        rwa [sub_self] at hsub
      refine ⟨Pf f (T ζ₀) - Pe e ζ₀,
        fun heq ↦ absurd heq hc,
        fun _ ζ hζ him ↦ eq_const_on_convex hU_conv hzero hζ₀ ζ ⟨hζ, him⟩⟩
  choose γ hγ_pos hγ_neg using hγ_const
  -- 3b. Face–Vertex overlap (`δ d`).
  have hδ_const (d : D.G.D) :
      ∃ δ : ℂ, ∀ ζ ∈ upperHalfDisk D.flatRad,
        Pf (D.G.faceOf d) (D.faceCoord d ζ) -
          Pv (D.G.vertexOf d) (sectorCoord (D.G.vertexDegree (D.G.vertexOf d))
            (dartVertIdx D d) ζ) = δ := by
    set v := D.G.vertexOf d
    set f := D.G.faceOf d
    set j := dartVertIdx D d
    have hdj : D.vertDart v j = d := vertDart_dartVertIdx D d
    have hU_open : IsOpen (upperHalfDisk D.flatRad) := by
      rw [upperHalfDisk_eq]
      exact isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hU_conv : Convex ℝ (upperHalfDisk D.flatRad) := by
      rw [upperHalfDisk_eq]
      exact (convex_ball (0 : ℂ) D.flatRad).inter (convex_halfSpace_im_gt 0)
    let ζ₀ : ℂ := ((D.flatRad / 2 : ℝ) : ℂ) * Complex.I
    have hζ₀ : ζ₀ ∈ upperHalfDisk D.flatRad := by
      refine ⟨?_, ?_⟩
      · simp only [ζ₀, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (half_pos D.flatRad_pos).le]
        linarith [D.flatRad_pos]
      · simp [ζ₀, half_pos D.flatRad_pos]
    have hzero : ∀ ζ ∈ upperHalfDisk D.flatRad,
        HasDerivAt (fun u ↦ Pf f (D.faceCoord d u) -
          Pv v (sectorCoord (D.G.vertexDegree v) j u)) 0 ζ := by
      intro ζ hζ
      have hslit : ζ ∈ Complex.slitPlane := Or.inr hζ.2.ne'
      have hsc_mem : sectorCoord (D.G.vertexDegree v) j ζ ∈ ball (0 : ℂ) (D.vertRad v) :=
        GluedSurface.sectorCoord_mem_vertDom D j hslit hζ.1
      have hfc_mem : D.faceCoord d ζ ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d hζ.2)
      have hsc_diff := (hasDerivAt_sectorCoord_of_slitPlane j hslit).differentiableAt
      have hfc_diff := (GluedSurface.hasDerivAt_faceCoord D d ζ).differentiableAt
      have hcomp_ev : ∀ᶠ u in 𝓝 ζ,
          (GluedSurface.gluedChart D (.face f)).symm (D.faceCoord d u) =
            (GluedSurface.gluedChart D (.vert v)).symm
              (sectorCoord (D.G.vertexDegree v) j u) := by
        filter_upwards [hU_open.mem_nhds hζ] with u hu
        have hu_sc : sectorCoord (D.G.vertexDegree v) j u ∈ GluedSurface.chartDom D (.vert v) :=
          GluedSurface.sectorCoord_mem_vertDom D j (Or.inr hu.2.ne') hu.1
        have hu_fc : D.faceCoord d u ∈ GluedSurface.chartDom D (.face f) :=
          mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d hu.2)
        rw [GluedSurface.gluedChart_symm_apply D (.face f) hu_fc,
          GluedSurface.gluedChart_symm_apply D (.vert v) hu_sc,
          GluedSurface.gluedEmbed_face, GluedSurface.gluedEmbed_vert,
          GluedSurface.vertEmbed_sector D v j hu hu_sc]
        change GluedSurface.face f (D.faceCoord d u) _ =
          GluedSurface.face (D.G.faceOf (D.vertDart v j)) (D.faceCoord (D.vertDart v j) u) _
        congr 1
        · exact congrArg D.G.faceOf hdj.symm
        · exact congrArg (fun d₀ ↦ D.faceCoord d₀ u) hdj.symm
      have hT_ev : D.faceCoord d =ᶠ[𝓝 ζ]
          ((GluedSurface.gluedChart D (.face f)) ∘
            (GluedSurface.gluedChart D (.vert v)).symm) ∘
              sectorCoord (D.G.vertexDegree v) j := by
        filter_upwards [hcomp_ev, hU_open.mem_nhds hζ] with u hu hmem
        have hu_fc : D.faceCoord d u ∈ (GluedSurface.gluedChart D (.face f)).target := by
          simpa using mem_ball_zero_iff.mpr (D.norm_faceCoord_lt_one d hmem.2)
        simp only [Function.comp_apply, ← hu,
          (GluedSurface.gluedChart D (.face f)).right_inv hu_fc]
      have hy_vert : (GluedSurface.gluedChart D (.vert v)).symm
            (sectorCoord (D.G.vertexDegree v) j ζ) ∈
          (GluedSurface.gluedChart D (.vert v)).source :=
        (GluedSurface.gluedChart D (.vert v)).map_target (by simpa using hsc_mem)
      have hy_face : (GluedSurface.gluedChart D (.vert v)).symm
            (sectorCoord (D.G.vertexDegree v) j ζ) ∈
          (GluedSurface.gluedChart D (.face f)).source := by
        rw [← hcomp_ev.self_of_nhds]
        exact (GluedSurface.gluedChart D (.face f)).map_target (by simpa using hfc_mem)
      have htrans_diff : DifferentiableAt ℂ
          ((GluedSurface.gluedChart D (.face f)) ∘
            (GluedSurface.gluedChart D (.vert v)).symm)
          (sectorCoord (D.G.vertexDegree v) j ζ) := by
        have h := TauCeti.analyticAt_symm_trans
          (GluedSurface.gluedChart_mem_maximalAtlas D (.vert v))
          (GluedSurface.gluedChart_mem_maximalAtlas D (.face f)) hy_vert hy_face
        rw [(GluedSurface.gluedChart D (.vert v)).right_inv (by simpa using hsc_mem)] at h
        exact h.differentiableAt
      have hchain_d : deriv (D.faceCoord d) ζ =
          deriv ((GluedSurface.gluedChart D (.face f)) ∘
            (GluedSurface.gluedChart D (.vert v)).symm)
            (sectorCoord (D.G.vertexDegree v) j ζ) *
            deriv (sectorCoord (D.G.vertexDegree v) j) ζ := by
        rw [hT_ev.deriv_eq, (htrans_diff.hasDerivAt.comp ζ hsc_diff.hasDerivAt).deriv]
      have hcoeff := OneForm.coeff_eq_coeff_mul_deriv α
        (GluedSurface.gluedChart_mem_maximalAtlas D (.face f))
        (GluedSurface.gluedChart_mem_maximalAtlas D (.vert v)) hy_face hy_vert
      rw [(GluedSurface.gluedChart D (.vert v)).right_inv (by simpa using hsc_mem),
        ← hcomp_ev.self_of_nhds,
        (GluedSurface.gluedChart D (.face f)).right_inv (by simpa using hfc_mem)] at hcoeff
      have hP1 := (hPf f _ hfc_mem (fun _ ↦ D.faceCoord_ne_zero d ζ)).comp ζ hfc_diff.hasDerivAt
      have hP2 := (hPv v _ hsc_mem).comp ζ hsc_diff.hasDerivAt
      have hsub := hP1.sub hP2
      have hval :
          α.coeff (GluedSurface.gluedChart D (.face f)) (D.faceCoord d ζ) *
              deriv (D.faceCoord d) ζ -
            α.coeff (GluedSurface.gluedChart D (.vert v))
              (sectorCoord (D.G.vertexDegree v) j ζ) *
              deriv (sectorCoord (D.G.vertexDegree v) j) ζ = 0 := by
        rw [hchain_d, hcoeff]
        ring
      rw [hval] at hsub
      exact hsub
    exact ⟨Pf f (D.faceCoord d ζ₀) - Pv v (sectorCoord (D.G.vertexDegree v) j ζ₀),
      fun ζ hζ ↦ eq_const_on_convex hU_conv hzero hζ₀ ζ hζ⟩
  choose δ hδ using hδ_const
  -- 3c. Edge–Vertex overlap (`c d`).
  have hc_const (d : D.G.D) :
      ∃ c : ℂ,
        (d = D.edgeCanonDart (D.G.edgeOf d) →
          ∀ w ∈ openStrip (D.w (D.G.edgeOf d)), ‖w‖ < D.flatRad →
            Pe (D.G.edgeOf d) w -
              Pv (D.G.vertexOf d) (sectorCoord (D.G.vertexDegree (D.G.vertexOf d))
                (dartVertIdx D d) w) = c) ∧
        (d ≠ D.edgeCanonDart (D.G.edgeOf d) →
          ∀ w ∈ openStrip (D.w (D.G.edgeOf d)), ‖(D.w (D.G.edgeOf d) : ℂ) - w‖ < D.flatRad →
            Pe (D.G.edgeOf d) w -
              Pv (D.G.vertexOf d) (sectorCoord (D.G.vertexDegree (D.G.vertexOf d))
                (dartVertIdx D d) ((D.w (D.G.edgeOf d) : ℂ) - w)) = c) := by
    set e := D.G.edgeOf d
    set v := D.G.vertexOf d
    set j := dartVertIdx D d
    by_cases hc : d = D.edgeCanonDart e
    · let U : Set ℂ := openStrip (D.w e) ∩ ball (0 : ℂ) D.flatRad
      have hU_open : IsOpen U := (isOpen_openStrip (D.w e)).inter isOpen_ball
      have hU_conv : Convex ℝ U :=
        ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (D.w e))).inter
          (convex_ball (0 : ℂ) D.flatRad)
      let w₀ : ℂ := ((D.flatRad / 2 : ℝ) : ℂ)
      have hw₀ : w₀ ∈ U := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [w₀, half_pos D.flatRad_pos]
        · simp only [w₀, Complex.ofReal_re]
          linarith [D.flatRad_le_w e, D.flatRad_pos]
        · simp only [w₀, mem_ball_zero_iff, Complex.norm_real,
            Real.norm_of_nonneg (half_pos D.flatRad_pos).le]
          linarith [D.flatRad_pos]
      have hzero : ∀ w ∈ U,
          HasDerivAt (fun u ↦ Pe e u - Pv v (sectorCoord (D.G.vertexDegree v) j u)) 0 w := by
        intro w hw
        have hw_norm : ‖w‖ < D.flatRad := mem_ball_zero_iff.mp hw.2
        have hslit : w ∈ Complex.slitPlane := Or.inl hw.1.1
        have hsc_mem : sectorCoord (D.G.vertexDegree v) j w ∈ ball (0 : ℂ) (D.vertRad v) :=
          GluedSurface.sectorCoord_mem_vertDom D j hslit hw_norm
        have hcomp : ∀ᶠ u in 𝓝 w,
            (GluedSurface.gluedChart D (.vert v)).symm (sectorCoord (D.G.vertexDegree v) j u) =
              (GluedSurface.gluedChart D (.edge e)).symm u := by
          filter_upwards [hU_open.mem_nhds hw] with u hu
          obtain ⟨hz, heq⟩ := edgeEmbed_eq_vertEmbed_start D e hu.1 (mem_ball_zero_iff.mp hu.2)
          have hz' : sectorCoord (D.G.vertexDegree v) j u ∈ GluedSurface.chartDom D (.vert v) :=
            GluedSurface.sectorCoord_mem_vertDom D j (Or.inl hu.1.1) (mem_ball_zero_iff.mp hu.2)
          have hveq : GluedSurface.vertEmbed D v ⟨sectorCoord (D.G.vertexDegree v) j u, hz'⟩ =
              GluedSurface.vertEmbed D (D.G.vertexOf (D.edgeCanonDart e)) ⟨_, hz⟩ :=
            vertEmbed_congr_dart D hc hz' hz
          rw [GluedSurface.gluedChart_symm_apply D (.vert v) hz',
            GluedSurface.gluedChart_symm_apply D (.edge e) hu.1,
            GluedSurface.gluedEmbed_vert, GluedSurface.gluedEmbed_edge, hveq, ← heq]
        have h1 : HasDerivAt (Pv v ∘ sectorCoord (D.G.vertexDegree v) j)
            (α.coeff (GluedSurface.gluedChart D (.edge e)) w) w :=
          hasDerivAt_primitive_comp (GluedSurface.gluedChart_mem_maximalAtlas D (.edge e))
            (GluedSurface.gluedChart_mem_maximalAtlas D (.vert v))
            (by simpa [openStrip] using hw.1) (by simpa using hsc_mem)
            (hasDerivAt_sectorCoord_of_slitPlane j hslit).differentiableAt hcomp
            (hPv v _ hsc_mem)
        have hsub := (hPe e w hw.1.1 hw.1.2).fun_sub h1
        rwa [sub_self] at hsub
      refine ⟨Pe e w₀ - Pv v (sectorCoord (D.G.vertexDegree v) j w₀),
        fun _ w hw hn ↦ eq_const_on_convex hU_conv hzero hw₀ w ⟨hw, mem_ball_zero_iff.mpr hn⟩,
        fun hne ↦ absurd hc hne⟩
    · have hrev : d = D.G.edgeRev (D.edgeCanonDart e) :=
        (D.eq_edgeCanonDart_or_edgeRev d).resolve_left hc
      let U : Set ℂ := openStrip (D.w e) ∩ ball ((D.w e : ℂ)) D.flatRad
      have hU_open : IsOpen U := (isOpen_openStrip (D.w e)).inter isOpen_ball
      have hU_conv : Convex ℝ U :=
        ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (D.w e))).inter
          (convex_ball ((D.w e : ℂ)) D.flatRad)
      let w₀ : ℂ := ((D.w e - D.flatRad / 2 : ℝ) : ℂ)
      have hw₀ : w₀ ∈ U := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [w₀, Complex.ofReal_re]; linarith [D.flatRad_le_w e, D.flatRad_pos]
        · simp only [w₀, Complex.ofReal_re]; linarith [D.flatRad_pos]
        · rw [mem_ball, dist_eq_norm]
          have : w₀ - (D.w e : ℂ) = -((D.flatRad / 2 : ℝ) : ℂ) := by
            dsimp only [w₀]; push_cast; ring
          rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (half_pos D.flatRad_pos).le]
          linarith [D.flatRad_pos]
      let T : ℂ → ℂ := fun u ↦ sectorCoord (D.G.vertexDegree v) j ((D.w e : ℂ) - u)
      have hzero : ∀ w ∈ U, HasDerivAt (fun u ↦ Pe e u - Pv v (T u)) 0 w := by
        intro w hw
        have hw_norm : ‖(D.w e : ℂ) - w‖ < D.flatRad := by
          simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hw.2
        have hslit : (D.w e : ℂ) - w ∈ Complex.slitPlane :=
          Or.inl (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hw.1.2])
        have hsc_mem : T w ∈ ball (0 : ℂ) (D.vertRad v) :=
          GluedSurface.sectorCoord_mem_vertDom D j hslit hw_norm
        have hT_diff : DifferentiableAt ℂ T w :=
          (hasDerivAt_sectorCoord_of_slitPlane j hslit).differentiableAt.comp w
            ((differentiableAt_const _).sub differentiableAt_id)
        have hcomp : ∀ᶠ u in 𝓝 w,
            (GluedSurface.gluedChart D (.vert v)).symm (T u) =
              (GluedSurface.gluedChart D (.edge e)).symm u := by
          filter_upwards [hU_open.mem_nhds hw] with u hu
          have hun : ‖(D.w e : ℂ) - u‖ < D.flatRad := by
            simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hu.2
          obtain ⟨hz, heq⟩ := edgeEmbed_eq_vertEmbed_end D e hu.1 hun
          have hz' : T u ∈ GluedSurface.chartDom D (.vert v) :=
            GluedSurface.sectorCoord_mem_vertDom D j
              (Or.inl (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hu.1.2])) hun
          have hveq : GluedSurface.vertEmbed D v ⟨T u, hz'⟩ =
              GluedSurface.vertEmbed D (D.G.vertexOf (D.G.edgeRev (D.edgeCanonDart e)))
                ⟨_, hz⟩ :=
            vertEmbed_congr_dart D hrev hz' hz
          rw [GluedSurface.gluedChart_symm_apply D (.vert v) hz',
            GluedSurface.gluedChart_symm_apply D (.edge e) hu.1,
            GluedSurface.gluedEmbed_vert, GluedSurface.gluedEmbed_edge, hveq, ← heq]
        have h1 : HasDerivAt (Pv v ∘ T) (α.coeff (GluedSurface.gluedChart D (.edge e)) w) w :=
          hasDerivAt_primitive_comp (GluedSurface.gluedChart_mem_maximalAtlas D (.edge e))
            (GluedSurface.gluedChart_mem_maximalAtlas D (.vert v))
            (by simpa [openStrip] using hw.1) (by simpa using hsc_mem) hT_diff hcomp
            (hPv v _ hsc_mem)
        have hsub := (hPe e w hw.1.1 hw.1.2).fun_sub h1
        rwa [sub_self] at hsub
      refine ⟨Pe e w₀ - Pv v (T w₀),
        fun heq ↦ absurd heq hc,
        fun _ w hw hn ↦ eq_const_on_convex hU_conv hzero hw₀ w
          ⟨hw, by rwa [mem_ball, dist_eq_norm, norm_sub_rev]⟩⟩
  choose c hc_start hc_end using hc_const
  -- Step 4: Triple-overlap identities `δ d = γ d + c d` and `δ (facePerm d) = γ d + c (edgeRev d)`.
  let ζstar : ℂ := ((D.flatRad / 2 : ℝ) : ℂ) + ((D.flatRad / 2 : ℝ) : ℂ) * Complex.I
  have hζstar_norm : ‖ζstar‖ < D.flatRad := by
    have hsq : ‖ζstar‖ ^ 2 = (D.flatRad ^ 2) / 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [ζstar]; ring
    have hlt : ‖ζstar‖ ^ 2 < D.flatRad ^ 2 := by nlinarith [D.flatRad_pos]
    nlinarith [norm_nonneg ζstar, D.flatRad_pos]
  have hζstar_uhd : ζstar ∈ upperHalfDisk D.flatRad :=
    ⟨hζstar_norm, by simp [ζstar, half_pos D.flatRad_pos]⟩
  have hδ_eq_start (d : D.G.D) : δ d = γ d + c d := by
    set e := D.G.edgeOf d
    by_cases hc : d = D.edgeCanonDart e
    · have hstrip : ζstar ∈ openStrip (D.w e) := by
        refine ⟨?_, ?_⟩
        · simp [ζstar, half_pos D.flatRad_pos]
        · simp only [ζstar, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero]
          linarith [D.flatRad_le_w e, D.flatRad_pos]
      have h1 := hγ_pos d hc ζstar hstrip hζstar_uhd.2
      have h2 := hc_start d hc ζstar hstrip hζstar_norm
      have h3 := hδ d ζstar hζstar_uhd
      linear_combination -h3 + h1 + h2
    · set w := (D.w e : ℂ) - ζstar
      have hstrip : w ∈ openStrip (D.w e) := by
        refine ⟨?_, ?_⟩
        · simp only [w, ζstar, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero]
          linarith [D.flatRad_le_w e, D.flatRad_pos]
        · simp only [w, ζstar, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero]
          linarith [D.flatRad_pos]
      have hw_im : w.im < 0 := by simp [w, ζstar, half_pos D.flatRad_pos]
      have hsub : (D.w e : ℂ) - w = ζstar := by simp [w]
      have h1 := hγ_neg d hc w hstrip hw_im
      have h2 := hc_end d hc w hstrip (by rwa [hsub])
      have h3 := hδ d ζstar hζstar_uhd
      rw [hsub] at h1 h2
      linear_combination -h3 + h1 + h2
  let ηstar : ℂ := -((D.flatRad / 2 : ℝ) : ℂ) + ((D.flatRad / 2 : ℝ) : ℂ) * Complex.I
  have hηstar_norm : ‖ηstar‖ < D.flatRad := by
    have hsq : ‖ηstar‖ ^ 2 = (D.flatRad ^ 2) / 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [ηstar]; ring
    have hlt : ‖ηstar‖ ^ 2 < D.flatRad ^ 2 := by nlinarith [D.flatRad_pos]
    nlinarith [norm_nonneg ηstar, D.flatRad_pos]
  have hηstar_uhd : ηstar ∈ upperHalfDisk D.flatRad :=
    ⟨hηstar_norm, by simp [ηstar, half_pos D.flatRad_pos]⟩
  have hδ_eq_end (d : D.G.D) : δ (D.G.facePerm d) = γ d + c (D.G.edgeRev d) := by
    set e := D.G.edgeOf d
    set d' := D.G.edgeRev d
    set d'' := D.G.facePerm d
    have hv_eq : D.G.vertexOf d'' = D.G.vertexOf d' := by
      have h1 := rot_inv_eq_facePerm_edgeRev D d'
      rw [D.G.edgeRev_apply_apply] at h1
      rw [show d'' = D.G.rot⁻¹ d' from h1.symm]
      have h2 := D.G.vertexOf_rot (D.G.rot⁻¹ d')
      simpa using h2.symm
    have hprev_heq : HEq (dartVertIdx D d'')
        (predFin (D.hdeg (D.G.vertexOf d')) (dartVertIdx D d')) := by
      apply dartVertIdx_eq_of_vertDart D
      rw [vertDart_predFin, rot_inv_eq_facePerm_edgeRev, vertDart_dartVertIdx,
        D.G.edgeRev_apply_apply]
    have hsec_eq :
        sectorCoord (D.G.vertexDegree (D.G.vertexOf d')) (dartVertIdx D d') (-ηstar) =
          sectorCoord (D.G.vertexDegree (D.G.vertexOf d'')) (dartVertIdx D d'') ηstar := by
      have h1 := (sectorCoord_neg_pred (D.hdeg (D.G.vertexOf d')) (dartVertIdx D d')
        (ζ := -ηstar) (by simp [ηstar, half_pos D.flatRad_pos])).symm
      rw [neg_neg] at h1
      exact h1.trans (sectorCoord_heq (congrArg D.G.vertexDegree hv_eq.symm) hprev_heq.symm ηstar)
    have hfc_eq : D.faceCoord d'' ηstar = D.faceCoord d ((D.w e : ℂ) + ηstar) :=
      D.faceCoord_facePerm d ηstar
    have hf_eq : D.G.faceOf d'' = D.G.faceOf d := D.G.faceOf_facePerm d
    have he'_eq : D.G.edgeOf d' = e := D.G.edgeOf_edgeRev d
    by_cases hc : d = D.edgeCanonDart e
    · have hne' : d' ≠ D.edgeCanonDart (D.G.edgeOf d') := by
        rw [he'_eq, ← hc]; exact D.G.edgeRev_ne d
      set w := (D.w e : ℂ) + ηstar
      have hstrip : w ∈ openStrip (D.w e) := by
        refine ⟨?_, ?_⟩
        · simp only [w, ηstar, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero]
          linarith [D.flatRad_le_w e, D.flatRad_pos]
        · simp only [w, ηstar, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero]
          linarith [D.flatRad_pos]
      have hw_im : 0 < w.im := by simp [w, ηstar, half_pos D.flatRad_pos]
      have hsub : (D.w (D.G.edgeOf d') : ℂ) - w = -ηstar := by rw [he'_eq]; simp [w]
      have h1 := hγ_pos d hc w hstrip hw_im
      have h2 := hc_end d' hne' w (by rwa [he'_eq]) (by rw [hsub, norm_neg]; exact hηstar_norm)
      have h3 := hδ d'' ηstar hηstar_uhd
      rw [hsub, he'_eq] at h2
      have hPv_eq :
          Pv (D.G.vertexOf d') (sectorCoord (D.G.vertexDegree (D.G.vertexOf d'))
            (dartVertIdx D d') (-ηstar)) =
          Pv (D.G.vertexOf d'') (sectorCoord (D.G.vertexDegree (D.G.vertexOf d''))
            (dartVertIdx D d'') ηstar) := by
        rw [hsec_eq]
        exact congrArg (fun u ↦ Pv u _) hv_eq.symm
      rw [hPv_eq] at h2
      rw [hf_eq, hfc_eq] at h3
      linear_combination -h3 + h1 + h2
    · have hc' : d' = D.edgeCanonDart (D.G.edgeOf d') := by
        have h := (D.eq_edgeCanonDart_or_edgeRev d).resolve_left hc
        rw [he'_eq]; dsimp only [d']; rw [h, D.G.edgeRev_apply_apply]
      set w := -ηstar
      have hstrip : w ∈ openStrip (D.w e) := by
        refine ⟨?_, ?_⟩
        · simp only [w, ηstar, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero]
          linarith [D.flatRad_pos]
        · simp only [w, ηstar, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero]
          linarith [D.flatRad_le_w e, D.flatRad_pos]
      have hw_im : w.im < 0 := by simp [w, ηstar, half_pos D.flatRad_pos]
      have hsub : (D.w e : ℂ) - w = (D.w e : ℂ) + ηstar := by simp [w]
      have h1 := hγ_neg d hc w hstrip hw_im
      have h2 := hc_start d' hc' w (by rwa [he'_eq]) (by simpa [w] using hηstar_norm)
      have h3 := hδ d'' ηstar hηstar_uhd
      rw [he'_eq] at h2
      have hPv_eq :
          Pv (D.G.vertexOf d') (sectorCoord (D.G.vertexDegree (D.G.vertexOf d'))
            (dartVertIdx D d') w) =
          Pv (D.G.vertexOf d'') (sectorCoord (D.G.vertexDegree (D.G.vertexOf d''))
            (dartVertIdx D d'') ηstar) := by
        dsimp only [w]
        rw [hsec_eq]
        exact congrArg (fun u ↦ Pv u _) hv_eq.symm
      rw [hPv_eq] at h2
      rw [hsub] at h1
      rw [hf_eq, hfc_eq] at h3
      linear_combination -h3 + h1 + h2
  -- Step 5: Solve the coboundary equation via `H¹(D.G; ℂ) = 0`.
  let b : D.G.Edge → ℂ := fun e ↦ c (D.G.edgeRev (D.edgeCanonDart e)) - c (D.edgeCanonDart e)
  have hb_cocycle (f : D.G.Face) :
      ∑ d ∈ Finset.univ.filter (fun d : D.G.D ↦ D.G.faceOf d = f),
        ribbonEdgeSign D.G D.edgeCanonDart d * b (D.G.edgeOf d) = 0 := by
    have hterm (d : D.G.D) :
        ribbonEdgeSign D.G D.edgeCanonDart d * b (D.G.edgeOf d) =
          δ (D.G.facePerm d) - δ d := by
      have hdiff : c (D.G.edgeRev d) - c d = δ (D.G.facePerm d) - δ d := by
        rw [hδ_eq_end d, hδ_eq_start d]; ring
      rw [← hdiff]
      dsimp only [b]
      by_cases hc : d = D.edgeCanonDart (D.G.edgeOf d)
      · rw [ribbonEdgeSign_of_eq hc, one_mul, ← hc]
      · have hrev := (D.eq_edgeCanonDart_or_edgeRev d).resolve_left hc
        rw [ribbonEdgeSign_of_ne hc, ← hrev]
        have h1 : D.edgeCanonDart (D.G.edgeOf d) = D.G.edgeRev d :=
          (D.G.edgeRev_apply_apply _).symm.trans (congrArg D.G.edgeRev hrev.symm)
        rw [h1]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hperm :
        ∑ d ∈ Finset.univ.filter (fun d : D.G.D ↦ D.G.faceOf d = f), δ (D.G.facePerm d) =
        ∑ d ∈ Finset.univ.filter (fun d : D.G.D ↦ D.G.faceOf d = f), δ d := by
      refine Finset.sum_bij (fun d _ ↦ D.G.facePerm d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rwa [D.G.faceOf_facePerm]
      · intro _ _ _ _ h; exact D.G.facePerm.injective h
      · intro d hd
        refine ⟨D.G.facePerm⁻¹ d, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [← D.G.faceOf_facePerm (D.G.facePerm⁻¹ d)]; simpa using hd
    rw [hperm, sub_self]
  obtain ⟨aV, haV⟩ := exists_vertexPotential_of_faceCoboundary_eq_zero D.hconn hgenus
    D.edgeCanonDart D.edgeOf_edgeCanonDart b hb_cocycle
  -- Define shifted edge and face constants `aE`, `aF`.
  let aE : D.G.Edge → ℂ := fun e ↦ aV (D.G.vertexOf (D.edgeCanonDart e)) - c (D.edgeCanonDart e)
  have haE_dart (d : D.G.D) : aE (D.G.edgeOf d) = aV (D.G.vertexOf d) - c d := by
    by_cases hc : d = D.edgeCanonDart (D.G.edgeOf d)
    · dsimp only [aE]; rw [← hc]
    · have hrev := (D.eq_edgeCanonDart_or_edgeRev d).resolve_left hc
      have h1 := haV (D.G.edgeOf d)
      dsimp only [b, aE] at h1 ⊢
      rw [← hrev] at h1
      linear_combination h1
  have hface_const (d : D.G.D) :
      aE (D.G.edgeOf (D.G.facePerm d)) - γ (D.G.facePerm d) = aE (D.G.edgeOf d) - γ d := by
    have hv_eq : D.G.vertexOf (D.G.facePerm d) = D.G.vertexOf (D.G.edgeRev d) := by
      have h := rot_inv_eq_facePerm_edgeRev D (D.G.edgeRev d)
      rw [D.G.edgeRev_apply_apply] at h
      rw [← h]
      have h2 := D.G.vertexOf_rot (D.G.rot⁻¹ (D.G.edgeRev d))
      simpa using h2.symm
    have h1 := haE_dart (D.G.facePerm d)
    have h2 := haE_dart (D.G.edgeRev d)
    have h3 := hδ_eq_start (D.G.facePerm d)
    have h4 := hδ_eq_end d
    rw [hv_eq] at h1
    rw [D.G.edgeOf_edgeRev] at h2
    linear_combination h1 - h2 + h3 - h4
  let aF : D.G.Face → ℂ := fun f ↦
    let d := (D.G.faceOf_surjective f).choose
    aE (D.G.edgeOf d) - γ d
  have haF_dart (d : D.G.D) : aF (D.G.faceOf d) = aE (D.G.edgeOf d) - γ d := by
    set d₀ := (D.G.faceOf_surjective (D.G.faceOf d)).choose
    have hsame : D.G.facePerm.SameCycle d d₀ :=
      D.G.faceOf_eq_faceOf_iff.mp (D.G.faceOf_surjective (D.G.faceOf d)).choose_spec.symm
    obtain ⟨n, hn⟩ := hsame
    have hstep (k : ℤ) (x : D.G.D) :
        aE (D.G.edgeOf ((D.G.facePerm ^ k) x)) - γ ((D.G.facePerm ^ k) x) =
          aE (D.G.edgeOf x) - γ x := by
      induction k using Int.induction_on generalizing x with
      | zero => simp
      | succ i ih =>
        rw [zpow_add_one, Equiv.Perm.mul_apply]
        exact (ih (D.G.facePerm x)).trans (hface_const x)
      | pred i ih =>
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        have hprev := hface_const (D.G.facePerm⁻¹ x)
        have hcancel : D.G.facePerm (D.G.facePerm⁻¹ x) = x := Equiv.apply_symm_apply _ x
        rw [hcancel] at hprev
        exact (ih (D.G.facePerm⁻¹ x)).trans hprev.symm
    dsimp only [aF]
    change aE (D.G.edgeOf d₀) - γ d₀ = aE (D.G.edgeOf d) - γ d
    rw [← hn]
    exact hstep n d
  have haF_vert (d : D.G.D) : aF (D.G.faceOf d) + δ d = aV (D.G.vertexOf d) := by
    rw [haF_dart d, haE_dart d, hδ_eq_start d]
    ring
  -- Step 6: Assemble the global function `F : GluedSurface D → ℂ` and verify chart agreement.
  let F : GluedSurface D → ℂ := fun x ↦
    match x with
    | .face f z _ => if f = f₀ ∧ z = 0 then 0 else Pf f z + aF f
    | .edge e t _ => Pe e (t : ℂ) + aE e
    | .vertex v => Pv v 0 + aV v
  have hF_face (f : D.G.Face) (z : GluedSurface.chartDom D (.face f))
      (hne : ¬(f = f₀ ∧ z.1 = 0)) :
      F (GluedSurface.faceEmbed D f z) = Pf f z.1 + aF f := by
    simp [F, GluedSurface.faceEmbed_apply, hne]
  have hF_edge (e : D.G.Edge) (ζ : GluedSurface.chartDom D (.edge e)) :
      F (GluedSurface.edgeEmbed D e ζ) = Pe e ζ.1 + aE e := by
    rcases lt_trichotomy ζ.1.im 0 with hneg | hzero | hpos
    · rw [GluedSurface.edgeEmbed_of_im_neg D e ζ hneg]
      set d' := D.G.edgeRev (D.edgeCanonDart e)
      have hne0 : D.faceCoord d' ((D.w e : ℂ) - ζ.1) ≠ 0 := D.faceCoord_ne_zero _ _
      have hnot : ¬(D.G.faceOf d' = f₀ ∧ D.faceCoord d' ((D.w e : ℂ) - ζ.1) = 0) :=
        fun h ↦ hne0 h.2
      simp only [F, hnot, ↓reduceIte]
      have hd'e : D.G.edgeOf d' = e := by rw [D.G.edgeOf_edgeRev, D.edgeOf_edgeCanonDart]
      have hne_c : d' ≠ D.edgeCanonDart (D.G.edgeOf d') := by
        rw [hd'e]; exact D.G.edgeRev_ne _
      have h1 := hγ_neg d' hne_c ζ.1
        (by rw [hd'e]; exact (GluedSurface.mem_chartDom_edge D e ζ.1).mp ζ.2) hneg
      rw [hd'e] at h1
      have h2 := haF_dart d'
      rw [hd'e] at h2
      linear_combination h1 + h2
    · rw [GluedSurface.edgeEmbed_of_im_zero D e ζ hzero]
      have hreal : (ζ.1.re : ℂ) = ζ.1 := Complex.ext rfl (by simpa using hzero.symm)
      simp only [F, hreal]
    · rw [GluedSurface.edgeEmbed_of_im_pos D e ζ hpos]
      set d := D.edgeCanonDart e
      have hne0 : D.faceCoord d ζ.1 ≠ 0 := D.faceCoord_ne_zero _ _
      have hnot : ¬(D.G.faceOf d = f₀ ∧ D.faceCoord d ζ.1 = 0) := fun h ↦ hne0 h.2
      simp only [F, hnot, ↓reduceIte]
      have hde : D.G.edgeOf d = e := D.edgeOf_edgeCanonDart e
      have h1 := hγ_pos d (by rw [hde]) ζ.1
        (by rw [hde]; exact (GluedSurface.mem_chartDom_edge D e ζ.1).mp ζ.2) hpos
      rw [hde] at h1
      have h2 := haF_dart d
      rw [hde] at h2
      linear_combination h1 + h2
  have hF_vert (v : D.G.Vertex) (z : GluedSurface.chartDom D (.vert v)) :
      F (GluedSurface.vertEmbed D v z) = Pv v z.1 + aV v := by
    rcases GluedSurface.exists_vert_decomp D v z with hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzz⟩
    · rw [GluedSurface.vertEmbed_eq_vertex_of_val_zero D hz0, hz0]
    · rw [GluedSurface.vertEmbed_eq_ray_of_val D j ht hzt]
      set d := D.vertDart v j
      set e := D.G.edgeOf d
      have hv_eq : D.G.vertexOf d = v := D.vertexOf_vertDart v j
      have hj_heq : HEq (dartVertIdx D d) j := dartVertIdx_eq_of_vertDart D rfl
      have hsec_eq : sectorCoord (D.G.vertexDegree (D.G.vertexOf d)) (dartVertIdx D d) (t : ℂ) =
          z.1 :=
        (sectorCoord_heq (congrArg D.G.vertexDegree hv_eq) hj_heq (t : ℂ)).trans hzt.symm
      by_cases hc : d = D.edgeCanonDart e
      · rw [GluedSurface.dartEdgePoint_of_eq D hc]
        simp only [F]
        have ht_strip : (t : ℂ) ∈ openStrip (D.w e) := by
          simp [openStrip, ht.1, lt_of_lt_of_le ht.2 (D.flatRad_le_w e)]
        have ht_norm : ‖(t : ℂ)‖ < D.flatRad := by
          rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
        have h1 := hc_start d hc (t : ℂ) ht_strip ht_norm
        have h2 := haE_dart d
        rw [hv_eq] at h2
        have hPv_eq :
            Pv (D.G.vertexOf d) (sectorCoord (D.G.vertexDegree (D.G.vertexOf d))
              (dartVertIdx D d) (t : ℂ)) = Pv v z.1 := by
          rw [hsec_eq, hv_eq]
        rw [hPv_eq] at h1
        linear_combination h1 + h2
      · rw [GluedSurface.dartEdgePoint_of_ne D hc]
        simp only [F]
        set w : ℂ := ((D.w e - t : ℝ) : ℂ)
        have hw_strip : w ∈ openStrip (D.w e) :=
          ⟨by simp only [w, Complex.ofReal_re]; linarith [ht.2, D.flatRad_le_w e],
           by simp only [w, Complex.ofReal_re]; linarith [ht.1]⟩
        have hsub : (D.w e : ℂ) - w = (t : ℂ) := by dsimp only [w]; push_cast; ring
        have hw_norm : ‖(D.w e : ℂ) - w‖ < D.flatRad := by
          rw [hsub, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
        have h1 := hc_end d hc w hw_strip hw_norm
        rw [hsub] at h1
        have h2 := haE_dart d
        rw [hv_eq] at h2
        have hPv_eq :
            Pv (D.G.vertexOf d) (sectorCoord (D.G.vertexDegree (D.G.vertexOf d))
              (dartVertIdx D d) (t : ℂ)) = Pv v z.1 := by
          rw [hsec_eq, hv_eq]
        rw [hPv_eq] at h1
        linear_combination h1 + h2
    · rw [GluedSurface.vertEmbed_eq_sector_of_val D j hζ hzz]
      set d := D.vertDart v j
      have hne0 : D.faceCoord d ζ ≠ 0 := D.faceCoord_ne_zero d ζ
      have hnot : ¬(D.G.faceOf d = f₀ ∧ D.faceCoord d ζ = 0) := fun h ↦ hne0 h.2
      simp only [F, hnot, ↓reduceIte]
      have hv_eq : D.G.vertexOf d = v := D.vertexOf_vertDart v j
      have hj_heq : HEq (dartVertIdx D d) j := dartVertIdx_eq_of_vertDart D rfl
      have hsec_eq : sectorCoord (D.G.vertexDegree (D.G.vertexOf d)) (dartVertIdx D d) ζ =
          z.1 :=
        (sectorCoord_heq (congrArg D.G.vertexDegree hv_eq) hj_heq ζ).trans hzz.symm
      have h1 := hδ d ζ hζ
      have h2 := haF_vert d
      rw [hv_eq] at h2
      have hPv_eq :
          Pv (D.G.vertexOf d) (sectorCoord (D.G.vertexDegree (D.G.vertexOf d))
            (dartVertIdx D d) ζ) = Pv v z.1 := by
        rw [hsec_eq, hv_eq]
      rw [hPv_eq] at h1
      linear_combination h1 + h2
  -- Step 7: Package `F`, `c₁`, and `G := fun w ↦ G₀ w + aF f₀`.
  refine ⟨F, c₁, fun w ↦ G₀ w + aF f₀, hc₁_ne, hG₀_ana.add analyticOnNhd_const, ?_, ?_⟩
  · intro x hx
    obtain ⟨idx, z, rfl⟩ := GluedSurface.gluedEmbed_jointly_surjective D x
    have hchart := GluedSurface.gluedChart_mem_maximalAtlas D idx
    have hsrc : GluedSurface.gluedEmbed D idx z ∈ (GluedSurface.gluedChart D idx).source := by
      rw [GluedSurface.gluedChart_source]; exact ⟨z, rfl⟩
    have hmd_chart := (contMDiffAt_of_mem_maximalAtlas hchart hsrc).mdifferentiableAt one_ne_zero
    cases idx with
    | face f =>
      have hnot : ¬(f = f₀ ∧ z.1 = 0) := by
        rintro ⟨rfl, hz0⟩
        apply hx
        have : z = ⟨0, mem_ball_self zero_lt_one⟩ := Subtype.ext hz0
        rw [this]; rfl
      have hval : GluedSurface.gluedChart D (.face f) (GluedSurface.gluedEmbed D (.face f) z) =
          z.1 := GluedSurface.gluedChart_apply_embed D (.face f) z
      have hev : F =ᶠ[𝓝 (GluedSurface.gluedEmbed D (.face f) z)]
          (fun w ↦ Pf f w + aF f) ∘ GluedSurface.gluedChart D (.face f) := by
        have hopen : IsOpen ({w : ℂ | w ∈ ball (0 : ℂ) 1 ∧ ¬(f = f₀ ∧ w = 0)}) := by
          by_cases hf : f = f₀
          · subst hf
            have hEq : {w : ℂ | w ∈ ball (0 : ℂ) 1 ∧ ¬(f = f ∧ w = 0)} =
                ball (0 : ℂ) 1 \ {0} := by
              ext w; simp
            rw [hEq]
            exact isOpen_ball.sdiff isClosed_singleton
          · have hEq : {w : ℂ | w ∈ ball (0 : ℂ) 1 ∧ ¬(f = f₀ ∧ w = 0)} = ball (0 : ℂ) 1 := by
              ext w; simp [hf]
            rw [hEq]
            exact isOpen_ball
        have hmem : GluedSurface.gluedChart D (.face f) (GluedSurface.gluedEmbed D (.face f) z) ∈
            {w : ℂ | w ∈ ball (0 : ℂ) 1 ∧ ¬(f = f₀ ∧ w = 0)} := by
          rw [hval]; exact ⟨z.2, hnot⟩
        filter_upwards [(GluedSurface.gluedChart D (.face f)).open_source.mem_nhds hsrc,
          hmd_chart.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with y hys hyw
        rw [GluedSurface.gluedChart_source] at hys
        obtain ⟨u, rfl⟩ := hys
        simp only [mem_preimage, Function.comp_apply, GluedSurface.gluedChart_apply_embed] at hyw ⊢
        exact hF_face f u hyw.2
      have hdiff : DifferentiableAt ℂ (fun w ↦ Pf f w + aF f)
          (GluedSurface.gluedChart D (.face f) (GluedSurface.gluedEmbed D (.face f) z)) := by
        rw [hval]
        exact ((hPf f z.1 z.2 (fun hf hz0 ↦ hnot ⟨hf, hz0⟩)).differentiableAt).add
          (differentiableAt_const _)
      exact (hdiff.mdifferentiableAt.comp (GluedSurface.gluedEmbed D (.face f) z)
        hmd_chart).congr_of_eventuallyEq hev
    | edge e =>
      have hval : GluedSurface.gluedChart D (.edge e) (GluedSurface.gluedEmbed D (.edge e) z) =
          z.1 := GluedSurface.gluedChart_apply_embed D (.edge e) z
      have hev : F =ᶠ[𝓝 (GluedSurface.gluedEmbed D (.edge e) z)]
          (fun w ↦ Pe e w + aE e) ∘ GluedSurface.gluedChart D (.edge e) := by
        filter_upwards [(GluedSurface.gluedChart D (.edge e)).open_source.mem_nhds hsrc]
          with y hys
        rw [GluedSurface.gluedChart_source] at hys
        obtain ⟨u, rfl⟩ := hys
        simp only [Function.comp_apply, GluedSurface.gluedChart_apply_embed]
        exact hF_edge e u
      have hdiff : DifferentiableAt ℂ (fun w ↦ Pe e w + aE e)
          (GluedSurface.gluedChart D (.edge e) (GluedSurface.gluedEmbed D (.edge e) z)) := by
        rw [hval]
        exact (hPe e z.1 z.2.1 z.2.2).differentiableAt.add (differentiableAt_const _)
      exact (hdiff.mdifferentiableAt.comp (GluedSurface.gluedEmbed D (.edge e) z)
        hmd_chart).congr_of_eventuallyEq hev
    | vert v =>
      have hval : GluedSurface.gluedChart D (.vert v) (GluedSurface.gluedEmbed D (.vert v) z) =
          z.1 := GluedSurface.gluedChart_apply_embed D (.vert v) z
      have hev : F =ᶠ[𝓝 (GluedSurface.gluedEmbed D (.vert v) z)]
          (fun w ↦ Pv v w + aV v) ∘ GluedSurface.gluedChart D (.vert v) := by
        filter_upwards [(GluedSurface.gluedChart D (.vert v)).open_source.mem_nhds hsrc]
          with y hys
        rw [GluedSurface.gluedChart_source] at hys
        obtain ⟨u, rfl⟩ := hys
        simp only [Function.comp_apply, GluedSurface.gluedChart_apply_embed]
        exact hF_vert v u
      have hdiff : DifferentiableAt ℂ (fun w ↦ Pv v w + aV v)
          (GluedSurface.gluedChart D (.vert v) (GluedSurface.gluedEmbed D (.vert v) z)) := by
        rw [hval]
        exact (hPv v z.1 z.2).differentiableAt.add (differentiableAt_const _)
      exact (hdiff.mdifferentiableAt.comp (GluedSurface.gluedEmbed D (.vert v) z)
        hmd_chart).congr_of_eventuallyEq hev
  · intro w hw hw0
    rw [hF_face f₀ ⟨w, hw⟩ (fun h ↦ hw0 h.2), hPf_f₀ f₀ rfl w, add_assoc]

end GlobalPrimitive

/-! ### 2. Genus-`0` Uniformization and Conjunct (C3) -/

section Uniformization

/-- **Genus-`0` uniformization of glued Strebel surfaces.**
Every connected genus-`0` metric ribbon graph `D` produces a compact connected Riemann surface
`GluedSurface D` biholomorphic to the Riemann sphere `OnePoint ℂ`. -/
theorem exists_biholomorph_gluedSurface_onePoint (D : GluedRibbon) (hgenus : D.G.genus = 0) :
    Nonempty (GluedSurface D ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  classical
  obtain ⟨d₀⟩ := D.nonemptyD
  let f₀ : D.G.Face := D.G.faceOf d₀
  set p₀ : GluedSurface D := GluedSurface.polePoint D f₀
  set c₀ := GluedSurface.gluedChart D (.face f₀)
  have hc₀_atlas : c₀ ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) :=
    GluedSurface.gluedChart_mem_maximalAtlas D (.face f₀)
  have hp₀_src : p₀ ∈ c₀.source := by
    rw [GluedSurface.gluedChart_source]; exact ⟨⟨0, mem_ball_self zero_lt_one⟩, rfl⟩
  have hc₀_p₀ : c₀ p₀ = 0 :=
    GluedSurface.gluedChart_apply_embed D (.face f₀) ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨F, c₁, G, hc₁_ne, hG_ana, hF_holo, hF_pole⟩ :=
    exists_simplePole_meromorphic_of_genus_zero D hgenus f₀
  have hF_ev_c₀ : (F ∘ c₀.symm) =ᶠ[𝓝[≠] (0 : ℂ)] fun w ↦ c₁⁻¹ * w⁻¹ + G w := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)),
      self_mem_nhdsWithin] with w hwb hw0
    change F ((GluedSurface.gluedChart D (.face f₀)).symm w) = c₁⁻¹ * w⁻¹ + G w
    rw [GluedSurface.gluedChart_symm_apply D (.face f₀) hwb, GluedSurface.gluedEmbed_face]
    exact hF_pole w hwb hw0
  -- Meromorphicity of `F` everywhere on `GluedSurface D`, with order `-1` at `p₀`.
  have hmero_c₀ : _root_.MeromorphicAt (fun w : ℂ ↦ c₁⁻¹ * w⁻¹ + G w) 0 :=
    ((MeromorphicAt.const c₁⁻¹ 0).mul (MeromorphicAt.id 0).inv).add
      (hG_ana 0 (mem_ball_self zero_lt_one)).meromorphicAt
  have hord_c₀ : _root_.meromorphicOrderAt (fun w : ℂ ↦ c₁⁻¹ * w⁻¹ + G w) 0 = (-1 : ℤ) := by
    have hinv_ord : _root_.meromorphicOrderAt (fun w : ℂ ↦ c₁⁻¹ * w⁻¹) 0 = (-1 : ℤ) := by
      have h1 : _root_.meromorphicOrderAt (fun w : ℂ ↦ c₁⁻¹ • w⁻¹) 0 =
          _root_.meromorphicOrderAt (fun w : ℂ ↦ w⁻¹) 0 :=
        _root_.meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt (inv_ne_zero hc₁_ne)
      simp only [smul_eq_mul] at h1
      rw [h1]
      change _root_.meromorphicOrderAt ((id : ℂ → ℂ)⁻¹) 0 = (-1 : ℤ)
      rw [_root_.meromorphicOrderAt_inv, _root_.meromorphicOrderAt_id]
      rfl
    have hG_ge : (0 : WithTop ℤ) ≤ _root_.meromorphicOrderAt G 0 :=
      (hG_ana 0 (mem_ball_self zero_lt_one)).meromorphicOrderAt_nonneg
    have hlt : _root_.meromorphicOrderAt (fun w : ℂ ↦ c₁⁻¹ * w⁻¹) 0 <
        _root_.meromorphicOrderAt G 0 := by
      rw [hinv_ord]
      exact lt_of_lt_of_le (by decide) hG_ge
    change _root_.meromorphicOrderAt ((fun w : ℂ ↦ c₁⁻¹ * w⁻¹) + G) 0 = (-1 : ℤ)
    rw [_root_.meromorphicOrderAt_add_eq_left_of_lt
      (hG_ana 0 (mem_ball_self zero_lt_one)).meromorphicAt hlt, hinv_ord]
  have hF_mero : ∀ x : GluedSurface D, RiemannSurface.MeromorphicAt F x := by
    intro x
    by_cases hx : x = p₀
    · subst hx
      rw [meromorphicAt_iff_of_mem_maximalAtlas hc₀_atlas hp₀_src, hc₀_p₀]
      exact hmero_c₀.congr hF_ev_c₀.symm
    · exact meromorphicAt_of_eventually_mdifferentiableAt
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) hF_holo)
  have hord_p₀ : RiemannSurface.meromorphicOrderAt F p₀ = (-1 : ℤ) := by
    rw [meromorphicOrderAt_eq_of_mem_maximalAtlas hc₀_atlas hp₀_src, hc₀_p₀,
      _root_.meromorphicOrderAt_congr hF_ev_c₀, hord_c₀]
  have hF_nconst : ¬ EventuallyConst F (𝓝[≠] p₀) := by
    intro hconst
    obtain ⟨a, ha⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
    have h1 := meromorphicOrderAt_congr ha
    rw [hord_p₀] at h1
    have h2 : (0 : WithTop ℤ) ≤
        RiemannSurface.meromorphicOrderAt (fun _ : GluedSurface D ↦ a) p₀ :=
      meromorphicOrderAt_nonneg_of_continuousAt continuousAt_const
    rw [← h1] at h2
    exact absurd h2 (by decide)
  -- Build the finite holomorphic sphere map `Φ := ofMeromorphic F`.
  let Φ : FiniteHolomorphicMap (GluedSurface D) (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMeromorphic hF_mero hF_nconst
  have hΦ_inf_iff (x : GluedSurface D) : Φ x = OnePoint.infty ↔ x = p₀ := by
    rw [FiniteHolomorphicMap.coe_ofMeromorphic, sphereMap_eq_infty_iff (hF_mero x)]
    constructor
    · intro hlt
      by_contra hx
      have hge := meromorphicOrderAt_nonneg_of_continuousAt (hF_holo x hx).continuousAt
      exact not_lt_of_ge hge hlt
    · rintro rfl
      rw [hord_p₀]
      decide
  -- Local multiplicity of `Φ` at `p₀` is `1` via local injectivity of `1 / F` near `w = 0`.
  have hmult_p₀ : localMultiplicity Φ p₀ = 1 := by
    rw [localMultiplicity_eq_one_iff (Filter.Eventually.of_forall Φ.holomorphic)]
    let H : ℂ → ℂ := fun w ↦ w / (c₁⁻¹ + w * G w)
    have hden0 : c₁⁻¹ + (0 : ℂ) * G 0 ≠ 0 := by simpa using inv_ne_zero hc₁_ne
    have hH_ana : AnalyticAt ℂ H 0 :=
      analyticAt_id.div (analyticAt_const.add
        (analyticAt_id.mul (hG_ana 0 (mem_ball_self zero_lt_one)))) hden0
    have hH_deriv : deriv H 0 ≠ 0 := by
      have hden_d : HasDerivAt (fun w : ℂ ↦ c₁⁻¹ + w * G w) (G 0) 0 := by
        have h1 : HasDerivAt (fun w : ℂ ↦ w * G w) (1 * G 0 + 0 * deriv G 0) 0 :=
          (hasDerivAt_id 0).mul
            (hG_ana 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
        simpa using h1.const_add c₁⁻¹
      have hH_d := (hasDerivAt_id 0).div hden_d hden0
      change deriv (id / fun w : ℂ ↦ c₁⁻¹ + w * G w) 0 ≠ 0
      rw [hH_d.deriv]
      simp only [id_eq, zero_mul, add_zero, one_mul, sub_zero]
      exact div_ne_zero (inv_ne_zero hc₁_ne) (pow_ne_zero 2 (inv_ne_zero hc₁_ne))
    obtain ⟨V, hV_nhds, hV_inj⟩ := (exists_injOn_nhds_iff_deriv_ne_zero hH_ana).mpr hH_deriv
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (inter_mem hV_nhds (inter_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        (((continuousAt_const.add (continuousAt_id.mul
          (hG_ana 0 (mem_ball_self zero_lt_one)).continuousAt)).eventually_ne hden0))))
    have hsm_ev := eventually_sphereMap_eq (hF_mero p₀)
    have hpre_sm : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        Φ (c₀.symm w) = ↑(F (c₀.symm w)) := by
      have htend : Tendsto c₀.symm (𝓝[≠] (0 : ℂ)) (𝓝[≠] p₀) := by
        have h0t : (0 : ℂ) ∈ c₀.target := hc₀_p₀ ▸ c₀.map_source hp₀_src
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hsym0 : c₀.symm 0 = p₀ := by rw [← hc₀_p₀, c₀.left_inv hp₀_src]
          have hc_at : Tendsto c₀.symm (𝓝 (0 : ℂ)) (𝓝 p₀) :=
            hsym0 ▸ c₀.symm.continuousAt h0t
          exact hc_at.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds (c₀.open_target.mem_nhds h0t),
            self_mem_nhdsWithin] with w hwt hw0
          intro heq
          have heq' : c₀.symm w = p₀ := Set.mem_singleton_iff.mp heq
          have hw0' : w ≠ 0 := hw0
          exact hw0' (by rw [← c₀.right_inv hwt, heq', hc₀_p₀])
      exact (htend.eventually hsm_ev).mono fun w hw ↦ by
        rw [FiniteHolomorphicMap.coe_ofMeromorphic]; exact hw
    obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (eventually_nhdsWithin_iff.mp hpre_sm)
    set ε := min δ δ'
    have hε_pos : 0 < ε := lt_min hδ_pos hδ'_pos
    refine ⟨c₀.source ∩ c₀ ⁻¹' ball (0 : ℂ) ε,
      inter_mem (c₀.open_source.mem_nhds hp₀_src)
        ((c₀.continuousAt hp₀_src).preimage_mem_nhds
          (by rw [hc₀_p₀]; exact isOpen_ball.mem_nhds (mem_ball_self hε_pos))),
      fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_⟩
    by_cases h1 : x₁ = p₀
    · have h2 : x₂ = p₀ := (hΦ_inf_iff x₂).mp (hEq.symm.trans ((hΦ_inf_iff x₁).mpr h1))
      exact h1.trans h2.symm
    · have h2 : x₂ ≠ p₀ := fun hx₂0 ↦
        h1 ((hΦ_inf_iff x₁).mp (hEq.trans ((hΦ_inf_iff x₂).mpr hx₂0)))
      set w₁ := c₀ x₁
      set w₂ := c₀ x₂
      have hw₁0 : w₁ ≠ 0 := fun hw ↦ h1 (c₀.injOn hx₁.1 hp₀_src (hw.trans hc₀_p₀.symm))
      have hw₂0 : w₂ ≠ 0 := fun hw ↦ h2 (c₀.injOn hx₂.1 hp₀_src (hw.trans hc₀_p₀.symm))
      have hw₁_δ : w₁ ∈ ball (0 : ℂ) δ := (ball_subset_ball (min_le_left _ _)) hx₁.2
      have hw₂_δ : w₂ ∈ ball (0 : ℂ) δ := (ball_subset_ball (min_le_left _ _)) hx₂.2
      have hw₁_δ' : w₁ ∈ ball (0 : ℂ) δ' := (ball_subset_ball (min_le_right _ _)) hx₁.2
      have hw₂_δ' : w₂ ∈ ball (0 : ℂ) δ' := (ball_subset_ball (min_le_right _ _)) hx₂.2
      have hsm1 : Φ x₁ = ↑(F x₁) := by
        have := hδ'_sub hw₁_δ' hw₁0
        rwa [c₀.left_inv hx₁.1] at this
      have hsm2 : Φ x₂ = ↑(F x₂) := by
        have := hδ'_sub hw₂_δ' hw₂0
        rwa [c₀.left_inv hx₂.1] at this
      have hFx_eq : F x₁ = F x₂ := OnePoint.coe_injective (hsm1.symm.trans (hEq.trans hsm2))
      have hF1 : F x₁ = c₁⁻¹ * w₁⁻¹ + G w₁ := by
        have h1b := (hδ_sub hw₁_δ).2.1
        have := hF_pole w₁ h1b hw₁0
        rwa [← GluedSurface.gluedEmbed_face,
          ← GluedSurface.gluedChart_symm_apply D (.face f₀) h1b, c₀.left_inv hx₁.1] at this
      have hF2 : F x₂ = c₁⁻¹ * w₂⁻¹ + G w₂ := by
        have h2b := (hδ_sub hw₂_δ).2.1
        have := hF_pole w₂ h2b hw₂0
        rwa [← GluedSurface.gluedEmbed_face,
          ← GluedSurface.gluedChart_symm_apply D (.face f₀) h2b, c₀.left_inv hx₂.1] at this
      have hH1 : H w₁ = (F x₁)⁻¹ := by
        dsimp only [H]; rw [hF1]
        have hden1 : c₁⁻¹ + w₁ * G w₁ ≠ 0 := (hδ_sub hw₁_δ).2.2
        field_simp [hw₁0, hden1]
      have hH2 : H w₂ = (F x₂)⁻¹ := by
        dsimp only [H]; rw [hF2]
        have hden2 : c₁⁻¹ + w₂ * G w₂ ≠ 0 := (hδ_sub hw₂_δ).2.2
        field_simp [hw₂0, hden2]
      have hw_eq : w₁ = w₂ :=
        hV_inj (hδ_sub hw₁_δ).1 (hδ_sub hw₂_δ).1
          (hH1.trans (congrArg Inv.inv hFx_eq |>.trans hH2.symm))
      exact c₀.injOn hx₁.1 hx₂.1 hw_eq
  -- Degree is `1` because `Φ ⁻¹' {∞} = {p₀}` with local multiplicity `1`.
  have hdeg1 : degree Φ = 1 := by
    rw [degree_eq_fiber_sum Φ OnePoint.infty]
    have hfib : (Φ.finite_fiber OnePoint.infty).toFinset = {p₀} := by
      ext x
      simp only [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_singleton,
        hΦ_inf_iff]
    rw [hfib, Finset.sum_singleton, hmult_p₀]
  exact ⟨biholomorphOfDegreeEqOne Φ hdeg1⟩

/-- **Conjunct (C3)** of `IsSphereStrebelRibbonCorrespondence`: every connected genus-`0` metric
ribbon graph with vertex degrees at least `3` and at least `3` faces is metric-isomorphic to the
critical ribbon graph of a Strebel quadratic differential on `OnePoint ℂ`. -/
theorem exists_sphere_strebel_of_genus_zero
    (G : PaperLib.RibbonGraph.{0}) (w : G.Edge → ℝ)
    (hconn : G.IsConnected) (hgenus : G.genus = 0)
    (hdeg3 : G.HasMinVertexDegreeThree) (hF : 3 ≤ G.faceCount) (hw : G.IsMetric w) :
    ∃ (q : QuadraticDifferential (OnePoint ℂ)) (P : Finset (OnePoint ℂ))
      (L : OnePoint ℂ → ℝ),
      3 ≤ P.card ∧ q.IsStrebelOn P L ∧
      PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q) G w := by
  classical
  let D : GluedRibbon :=
    { G := G
      w := w
      hconn := hconn
      hw := hw
      hdeg := fun v ↦ le_trans (by decide : 2 ≤ 3) ((G.hasMinVertexDegreeThree_iff.mp hdeg3) v) }
  obtain ⟨e0⟩ := exists_biholomorph_gluedSurface_onePoint D hgenus
  let e : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ GluedSurface D := e0.symm
  let q0 : QuadraticDifferential (GluedSurface D) := GluedSurface.gluedStrebelDiff D
  let P0 : Finset (GluedSurface D) := GluedSurface.polesFinset D
  let L0 : GluedSurface D → ℝ := GluedSurface.poleCircum D
  have hst0 : q0.IsStrebelOn P0 L0 := GluedSurface.isStrebelOn_gluedStrebelDiff D
  have hP0_card : 3 ≤ P0.card := by rwa [GluedSurface.card_polesFinset D]
  let q : QuadraticDifferential (OnePoint ℂ) := q0.pullback e
  let P : Finset (OnePoint ℂ) := P0.map e.symm.toEquiv.toEmbedding
  let L : OnePoint ℂ → ℝ := L0 ∘ e
  have hP_card : 3 ≤ P.card := by simpa [P] using hP0_card
  have hst : q.IsStrebelOn P L := hst0.pullback_diffeomorph e
  refine ⟨q, P, L, hP_card, hst, ?_⟩
  let A0 := GluedSurface.gluedCriticalAtlas D hF
  have hV0_eq : GluedSurface.vertsFinset D = q0.zeroFinset :=
    GluedSurface.vertsFinset_eq_zeroFinset D hdeg3
  have hZeq : q.zeroFinset = (GluedSurface.vertsFinset D).map e.symm.toEquiv.toEmbedding := by
    rw [hV0_eq]
    ext y
    rw [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top,
      order_pullback_diffeomorph e (hst0.meromorphicAt (e y)), Finset.mem_map]
    constructor
    · intro hy
      exact ⟨e y, (QuadraticDifferential.mem_zeroFinset_iff hst0.meromorphicAt
        hst0.order_ne_top).mpr hy, e.symm_apply_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      have h1 := (QuadraticDifferential.mem_zeroFinset_iff hst0.meromorphicAt
        hst0.order_ne_top).mp hx
      simpa [e.apply_symm_apply] using h1
  let W : StrebelWitness q P L := hst.nonempty_witness.some
  have hcrit : (q.zeroFinset : Set (OnePoint ℂ)) ⊆ W.criticalSet := fun _ hz ↦
    W.zero_mem_criticalSet hst
      ((QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp hz)
  let A : CriticalAtlas hst hP_card W q.zeroFinset :=
    (CriticalAtlas.nonempty hst hP_card W (Finset.Subset.refl _) hcrit).some
  let A' : CriticalAtlas hst hP_card W
      ((GluedSurface.vertsFinset D).map e.symm.toEquiv.toEmbedding) :=
    (CriticalAtlas.nonempty hst hP_card W hZeq.le (hZeq ▸ hcrit)).some
  have hAA'_aux : ∀ (V : Finset (OnePoint ℂ)) (_hV : V = q.zeroFinset)
      (A₁ : CriticalAtlas hst hP_card W V),
      PaperLib.RibbonGraph.AreMetricIso A.toRibbonGraph A.edgeLen A₁.toRibbonGraph A₁.edgeLen := by
    rintro V rfl A₁
    exact A.areMetricIso_of_criticalAtlas A₁
  have hAA' :
      PaperLib.RibbonGraph.AreMetricIso A.toRibbonGraph A.edgeLen A'.toRibbonGraph A'.edgeLen :=
    hAA'_aux _ hZeq.symm A'
  have hA'A0 :
      PaperLib.RibbonGraph.AreMetricIso A'.toRibbonGraph A'.edgeLen A0.toRibbonGraph A0.edgeLen :=
    A0.areMetricIso_pullback e A'
  have hA0G : PaperLib.RibbonGraph.AreMetricIso A0.toRibbonGraph A0.edgeLen G w :=
    GluedSurface.gluedCriticalAtlas_areMetricIso D hF
  exact (sphereCriticalGraph_areMetricIso_atlas A).trans (hAA'.trans (hA'A0.trans hA0G))

end Uniformization

end TauCeti.RiemannSurface
