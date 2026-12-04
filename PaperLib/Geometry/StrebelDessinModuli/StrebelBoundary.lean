module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelSector

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Continuous Boundary Extension and Radial Retraction onto the Critical Graph

Develops the boundary behavior of the Strebel ring-domain charts `D.φ p : ball 0 1 → D.U p`
and constructs the continuous radial retraction `D.retract` from `(P : Set (OnePoint ℂ))ᶜ` onto
the critical graph `D.critGraph`:

1. **Boundary Extension (`StrebelAtlas.extφ`)**: proves that `D.φ p` admits a limit in
   `D.critGraph` at every boundary point `u ∈ sphere 0 1` (`exists_tendsto_φ`), defines the
   extension `D.extφ p : ℂ → OnePoint ℂ`, establishes its local sector representation in
   every `CriticalChart` (`extφ_criticalChart_eq`, `extφ_criticalChart_circle`,
   `extφ_criticalChart_of_sector`), proves continuity on `closedBall 0 1` (`continuousOn_extφ`),
   and proves surjectivity onto `D.critGraph` (`extφ_sphere_surj`).
2. **Radial Retraction (`StrebelAtlas.retract`)**: defines the radial projection onto
   `D.critGraph` along the ring-domain rays, proves the exact local formula
   `D.retract (C.γ (sectorMap C.k j w)) = C.γ (sectorMap C.k j (w.re : ℂ))`
   (`retract_criticalChart_sector`, specializing to `D.retract (C.γ ζ) = C.γ (ζ.re : ℂ)` at
   regular points `C.k = 0`), and proves continuity on `(P : Set (OnePoint ℂ))ᶜ`
   (`continuousOn_retract`).

## Main declarations

* `TauCeti.RiemannSurface.StrebelAtlas.exists_tendsto_φ`,
  `TauCeti.RiemannSurface.StrebelAtlas.extφ`,
  `TauCeti.RiemannSurface.StrebelAtlas.continuousOn_extφ`,
  `TauCeti.RiemannSurface.StrebelAtlas.extφ_criticalChart_circle`,
  `TauCeti.RiemannSurface.StrebelAtlas.extφ_criticalChart_of_sector`,
  `TauCeti.RiemannSurface.StrebelAtlas.extφ_sphere_surj`.
* `TauCeti.RiemannSurface.StrebelAtlas.retract`,
  `TauCeti.RiemannSurface.StrebelAtlas.retract_criticalChart_sector`,
  `TauCeti.RiemannSurface.StrebelAtlas.retract_criticalChart_regular`,
  `TauCeti.RiemannSurface.StrebelAtlas.continuousOn_retract`.
-/

@[expose] public noncomputable section

open Complex Metric MeasureTheory Set Filter Topology Function OnePoint IsManifold
open scoped Real Manifold

namespace TauCeti.RiemannSurface

namespace StrebelAtlas

/-! ### 1. Local Sector Coordinate Helpers -/

private theorem nhdsWithin_ball_neBot {u : ℂ} (hu : ‖u‖ = 1) :
    (𝓝[ball (0 : ℂ) 1] u).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero,
    mem_closedBall_zero_iff, hu]

private theorem clusterPt_hit {X : Type*} [TopologicalSpace X] {f : ℂ → X} {u : ℂ} {x₀ : X}
    (hcl : ClusterPt x₀ (Filter.map f (𝓝[ball (0 : ℂ) 1] u)))
    {U : Set X} (hU : U ∈ 𝓝 x₀) {T : Set ℂ} (hT : T ∈ 𝓝[ball (0 : ℂ) 1] u) :
    ∃ z ∈ T, f z ∈ U := by
  have hmem : U ∩ f '' T ∈ 𝓝 x₀ ⊓ Filter.map f (𝓝[ball (0 : ℂ) 1] u) :=
    Filter.inter_mem (Filter.mem_inf_of_left hU)
      (Filter.mem_inf_of_right (Filter.image_mem_map hT))
  obtain ⟨y, hyU, z, hzT, rfl⟩ := hcl.nonempty_of_mem hmem
  exact ⟨z, hzT, hyU⟩

private theorem div_mem_slitPlane_of_mem_ball {u z : ℂ} (hu : ‖u‖ = 1)
    (hz : z ∈ ball u 1) : z / u ∈ Complex.slitPlane := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hdist : ‖z / u - 1‖ < 1 := by
    have hsub : z / u - 1 = (z - u) / u := by field_simp [hu0]
    rw [hsub, norm_div, hu, div_one]
    exact mem_ball_iff_norm.mp hz
  have hre : 0 < (z / u).re := by
    have habs : |(z / u).re - 1| ≤ ‖z / u - 1‖ := by
      have : (z / u).re - 1 = (z / u - 1).re := by simp
      rw [this]
      exact Complex.abs_re_le_norm _
    have hlt : |(z / u).re - 1| < 1 := lt_of_le_of_lt habs hdist
    linarith [(abs_lt.mp hlt).1]
  exact Or.inl hre

private theorem ne_zero_of_mem_ball_unit {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ ball u 1) :
    z ≠ 0 := by
  intro h0
  rw [h0, mem_ball_iff_norm, zero_sub, norm_neg, hu] at hz
  exact lt_irrefl 1 hz

private theorem sectorCoord_im {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (_D : StrebelAtlas q P L)
    (p : P) {u z : ℂ} (hu : ‖u‖ = 1) (_hz : z ≠ 0) :
    ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)).im =
      -(L p.1 / (2 * Real.pi)) * Real.log ‖z‖ := by
  have h1 : ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)).im =
      -(L p.1 / (2 * Real.pi)) * (Complex.log (z / u)).re := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, Complex.log_re, norm_div, hu, div_one]

private theorem exp_angle_sectorCoord {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    (p : P) {θ : ℝ} {u z : ℂ} (hθ : Complex.exp (Complex.I * (θ : ℂ)) = u)
    (hu : ‖u‖ = 1) (hz : z ≠ 0) :
    Complex.exp (Complex.I * (θ : ℂ) +
      Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
        ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u))) = z := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hLp : (L p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.L_pos p).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod : Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
      ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)) =
      Complex.log (z / u) := by
    have hcoeff : Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
        ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
      push_cast
      have hI : Complex.I * -Complex.I = 1 := by simp
      calc Complex.I * (2 * ↑Real.pi / ↑(L p.1)) *
            (-Complex.I * (↑(L p.1) / (2 * ↑Real.pi)))
          = (Complex.I * -Complex.I) *
              ((2 * ↑Real.pi / ↑(L p.1)) * (↑(L p.1) / (2 * ↑Real.pi))) := by ring
        _ = 1 := by rw [hI, one_mul]; field_simp [hLp, hpi]
    calc Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
          ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u))
        = (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
            ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ))) * Complex.log (z / u) := by ring
      _ = Complex.log (z / u) := by rw [hcoeff, one_mul]
  rw [hprod, Complex.exp_add, hθ, Complex.exp_log (div_ne_zero hz hu0), mul_div_cancel₀ _ hu0]

private theorem continuousOn_sectorCoord {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (_D : StrebelAtlas q P L)
    (p : P) {u : ℂ} (hu : ‖u‖ = 1) :
    ContinuousOn
      (fun z ↦ (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u))
      (ball u 1) := fun z hz ↦ by
  have hdiv : ContinuousAt (fun w : ℂ ↦ w / u) z := continuousAt_id.div_const u
  have hlog : ContinuousAt (fun w ↦ Complex.log (w / u)) z :=
    ContinuousAt.comp (g := Complex.log) (f := fun w ↦ w / u)
      (Complex.hasStrictDerivAt_log (div_mem_slitPlane_of_mem_ball hu hz)).hasDerivAt.continuousAt
      hdiv
  exact (continuousAt_const.mul hlog).continuousWithinAt

private theorem sector_rep_of_angle {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x₀ : OnePoint ℂ} (C : CriticalChart D x₀) (j : Fin (C.k + 2)) :
    let p := C.pole j
    let u := Complex.exp (Complex.I * (C.angle j : ℂ))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ z ∈ ball u δ ∩ closedBall (0 : ℂ) 1,
        (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u) ∈
          ball (0 : ℂ) C.ρ ∧
        0 ≤ ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)).im) ∧
      (∀ z ∈ ball u δ ∩ ball (0 : ℂ) 1,
        D.φ p z = C.γ (sectorMap C.k j
          ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)))) := by
  intro p u
  have hu : ‖u‖ = 1 := by
    simp only [u, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let wfun : ℂ → ℂ := fun z ↦
    (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)
  have hwfun_u : wfun u = 0 := by simp [wfun, div_self hu0]
  have hwfun_cont : ContinuousAt wfun u :=
    (D.continuousOn_sectorCoord p hu).continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp
    (hwfun_cont.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rw [hwfun_u]; exact mem_ball_self C.hρ_pos)))
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  refine ⟨δ, hδ_pos, hδ_le1, ?_, ?_⟩
  · intro z ⟨hzδ, hzcl⟩
    have hz1 : z ∈ ball u 1 := ball_subset_ball hδ_le1 hzδ
    have hz0 : z ≠ 0 := ne_zero_of_mem_ball_unit hu hz1
    refine ⟨hδ₀_ball (ball_subset_ball hδ_le0 hzδ), ?_⟩
    rw [D.sectorCoord_im p hu hz0]
    have hnorm_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hzcl
    have hlog_le : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) hnorm_le
    have hLp : 0 < L p.1 / (2 * Real.pi) := by have := D.L_pos p; positivity
    nlinarith
  · intro z ⟨hzδ, hzball⟩
    have hz1 : z ∈ ball u 1 := ball_subset_ball hδ_le1 hzδ
    have hz0 : z ≠ 0 := ne_zero_of_mem_ball_unit hu hz1
    have hw_ball : wfun z ∈ ball (0 : ℂ) C.ρ := hδ₀_ball (ball_subset_ball hδ_le0 hzδ)
    have hw_im : 0 < (wfun z).im := by
      rw [D.sectorCoord_im p hu hz0]
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hnorm_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hzball
      have hlog_neg : Real.log ‖z‖ < 0 := Real.log_neg hnorm_pos hnorm_lt
      have hLp : 0 < L p.1 / (2 * Real.pi) := by have := D.L_pos p; positivity
      nlinarith
    obtain ⟨hU, hψ⟩ := C.sector_formula j (wfun z) hw_ball hw_im
    have hψ_eq : D.ψ p (C.γ (sectorMap C.k j (wfun z))) = z := by
      rw [hψ]
      exact D.exp_angle_sectorCoord p rfl hu hz0
    have hφ := D.rightInvOn p hU
    rw [hψ_eq] at hφ
    exact hφ

/-! ### 2. Boundary Extension `extφ` -/

/-- Every ring-domain parametrization `D.φ p` admits a limit in `D.critGraph` at every boundary
point `u ∈ sphere 0 1`. -/
theorem exists_tendsto_φ {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ x ∈ D.critGraph, Tendsto (D.φ p) (𝓝[ball (0 : ℂ) 1] u) (𝓝 x) := by
  have hnb : (Filter.map (D.φ p) (𝓝[ball (0 : ℂ) 1] u)).NeBot :=
    @Filter.map_neBot _ _ _ (D.φ p) (nhdsWithin_ball_neBot hu)
  obtain ⟨x₀, _, hcl⟩ :=
    @IsCompact.exists_clusterPt _ _ univ isCompact_univ _ hnb (le_principal_iff.mpr univ_mem)
  -- Step 1: `x₀ ∈ D.critGraph`.
  have hx₀ : x₀ ∈ D.critGraph := by
    intro hxU
    obtain ⟨p', hxp'⟩ := mem_iUnion.mp hxU
    by_cases hpp' : p' = p
    · subst hpp'
      have hnorm_lt : ‖D.ψ p' x₀‖ < 1 := mem_ball_zero_iff.mp (D.mapsTo_ψ p' hxp')
      let r₀ : ℝ := (‖D.ψ p' x₀‖ + 1) / 2
      have hr₀_gt : ‖D.ψ p' x₀‖ < r₀ := by dsimp only [r₀]; linarith
      have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; linarith
      let W : Set (OnePoint ℂ) := D.U p' ∩ D.ψ p' ⁻¹' ball (0 : ℂ) r₀
      have hW_open : IsOpen W :=
        (D.mdiff_ψ p').continuousOn.isOpen_inter_preimage (D.isOpen_U p') isOpen_ball
      have hx₀W : x₀ ∈ W := ⟨hxp', mem_ball_zero_iff.mpr hr₀_gt⟩
      have hT : ball u (1 - r₀) ∩ ball (0 : ℂ) 1 ∈ 𝓝[ball (0 : ℂ) 1] u := by
        rw [inter_comm]
        exact inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hr₀_lt)))
      obtain ⟨z, ⟨hz_u, hz_ball⟩, hφW⟩ := clusterPt_hit hcl (hW_open.mem_nhds hx₀W) hT
      have hz_lt : ‖z‖ < r₀ := by
        have := mem_ball_zero_iff.mp hφW.2
        rwa [D.leftInvOn p' hz_ball] at this
      have hdist : ‖u - z‖ < 1 - r₀ := by
        rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hz_u
      have htri : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := norm_le_insert' u z
      rw [hu] at htri
      linarith
    · have hT : ball (0 : ℂ) 1 ∈ 𝓝[ball (0 : ℂ) 1] u := self_mem_nhdsWithin
      obtain ⟨z, hz_ball, hφp'⟩ := clusterPt_hit hcl ((D.isOpen_U p').mem_nhds hxp') hT
      exact Set.disjoint_left.mp (D.pairwise_disjoint hpp') hφp' (D.mapsTo_φ p hz_ball)
  -- Step 2: Take a `CriticalChart` at `x₀` and find a sector `(j)` with `pole j = p` and
  -- `exp(I * angle j) = u` by finite pigeonhole.
  obtain ⟨C⟩ := D.exists_criticalChart hx₀
  have hex_j : ∃ j : Fin (C.k + 2), C.pole j = p ∧
      Complex.exp (Complex.I * (C.angle j : ℂ)) = u := by
    by_contra hno
    push Not at hno
    have hsep : ∀ j : Fin (C.k + 2), ∃ (δj ρj : ℝ), 0 < δj ∧ 0 < ρj ∧
        ∀ w ∈ ball (0 : ℂ) ρj, C.pole j = p →
          Complex.exp (Complex.I * (C.angle j : ℂ) +
            Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w) ∉ ball u δj := fun j ↦ by
      by_cases hjp : C.pole j = p
      · have hne : Complex.exp (Complex.I * (C.angle j : ℂ)) ≠ u := hno j hjp
        let dj : ℝ := dist (Complex.exp (Complex.I * (C.angle j : ℂ))) u / 2
        have hdj_pos : 0 < dj := half_pos (dist_pos.mpr hne)
        let f : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (C.angle j : ℂ) +
          Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w)
        have hf_cont : ContinuousAt f 0 :=
          (continuous_const.add (continuous_const.mul continuous_id)).cexp.continuousAt
        have hf0 : f 0 = Complex.exp (Complex.I * (C.angle j : ℂ)) := by simp [f]
        obtain ⟨ρj, hρj, hball_j⟩ := Metric.mem_nhds_iff.mp
          (hf_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hdj_pos)))
        refine ⟨dj, ρj, hdj_pos, hρj, fun w hw _ hmem ↦ ?_⟩
        have h1 : dist (f w) (f 0) < dj := mem_ball.mp (hball_j hw)
        have h2 : dist (f w) u < dj := mem_ball.mp hmem
        have h3 : dist (f 0) u ≤ dist (f 0) (f w) + dist (f w) u := dist_triangle _ _ _
        rw [dist_comm (f 0) (f w), hf0] at h3
        rw [hf0] at h1
        dsimp only [dj] at h1 h2
        linarith
      · exact ⟨1, 1, one_pos, one_pos, fun _ _ h ↦ (hjp h).elim⟩
    choose δj ρj hδj hρj havoid using hsep
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
    let ρ₀ : ℝ := min C.ρ (Finset.univ.inf' Finset.univ_nonempty ρj)
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδj j
    have hρ₀_pos : 0 < ρ₀ :=
      lt_min C.hρ_pos ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hρj j)
    let r₀ : ℝ :=
      min C.R (((((C.k + 2 : ℕ) : ℝ) / 2) * ρ₀) ^ (2 / ((C.k + 2 : ℕ) : ℝ)))
    have hr₀_pos : 0 < r₀ := lt_min C.hR (by positivity)
    let W : Set (OnePoint ℂ) := C.V ∩ C.ζInv ⁻¹' ball (0 : ℂ) r₀
    have hW_open : IsOpen W :=
      C.mdiff_inv.continuousOn.isOpen_inter_preimage C.isOpen_V isOpen_ball
    have hx₀W : x₀ ∈ W := ⟨C.mem_V, by
      have h0 : C.ζInv x₀ = 0 := by
        have h := C.leftInvOn (mem_ball_self C.hR)
        rwa [C.γ_zero] at h
      rw [mem_preimage, h0]
      exact mem_ball_self hr₀_pos⟩
    have hT : ball u δ₀ ∩ ball (0 : ℂ) 1 ∈ 𝓝[ball (0 : ℂ) 1] u := by
      rw [inter_comm]
      exact inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))
    obtain ⟨z, ⟨hz_u, hz_ball⟩, hφW⟩ := clusterPt_hit hcl (hW_open.mem_nhds hx₀W) hT
    let ζ : ℂ := C.ζInv (D.φ p z)
    have hζ_r₀ : ζ ∈ ball (0 : ℂ) r₀ := hφW.2
    have hζ_R : ζ ∈ ball (0 : ℂ) C.R := ball_subset_ball (min_le_left _ _) hζ_r₀
    have hγζ : C.γ ζ = D.φ p z := C.rightInvOn hφW.1
    rcases mem_ball_eq_ray_or_sectorMap C.hR C.hρ hζ_R with
        hray | ⟨j, w, hw_ball, hw_im, hw_eq⟩
    · have hcrit : C.γ ζ ∈ D.critGraph := (C.mem_critGraph_iff hx₀ hζ_R).mpr hray
      rw [hγζ] at hcrit
      exact hcrit (mem_iUnion.mpr ⟨p, D.mapsTo_φ p hz_ball⟩)
    · obtain ⟨hUj, hψj⟩ := C.sector_formula j w hw_ball hw_im
      rw [hw_eq, hγζ] at hUj hψj
      have hjp : C.pole j = p := by
        by_contra hne
        exact Set.disjoint_left.mp (D.pairwise_disjoint hne) hUj (D.mapsTo_φ p hz_ball)
      have hw_norm_lt : ‖w‖ < ρ₀ := by
        have h1 : ‖sectorMap C.k j w‖ <
            ((((C.k + 2 : ℕ) : ℝ) / 2) * ρ₀) ^ (2 / ((C.k + 2 : ℕ) : ℝ)) := by
          rw [hw_eq]
          exact lt_of_lt_of_le (mem_ball_zero_iff.mp hζ_r₀) (min_le_right _ _)
        rw [norm_sectorMap] at h1
        have hexp_pos : (0 : ℝ) < ((C.k + 2 : ℕ) : ℝ) / 2 := by positivity
        have hpow := Real.rpow_lt_rpow (by positivity) h1 hexp_pos
        have hcancel : (2 / ((C.k + 2 : ℕ) : ℝ)) * (((C.k + 2 : ℕ) : ℝ) / 2) = 1 := by
          have hn : ((C.k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hn]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          hcancel, Real.rpow_one, Real.rpow_one] at hpow
        exact lt_of_mul_lt_mul_left hpow (by positivity)
      have hw_ρj : w ∈ ball (0 : ℂ) (ρj j) :=
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hw_norm_lt
          ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))))
      have hz_eq : z = Complex.exp (Complex.I * (C.angle j : ℂ) +
          Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w) := by
        have h2 := D.leftInvOn p hz_ball
        rw [hjp] at hψj
        rw [← h2, hψj]
      have hz_δj : z ∈ ball u (δj j) :=
        ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ j)) hz_u
      rw [hz_eq] at hz_δj
      exact havoid j w hw_ρj hjp hz_δj
  -- Step 3: Use `sector_rep_of_angle` to deduce `Tendsto (D.φ p) (𝓝[ball 0 1] u) (𝓝 x₀)`.
  obtain ⟨j, hjp, hjθ⟩ := hex_j
  obtain ⟨δ, hδ_pos, hδ_le1, hw_props, hφ_eq⟩ := D.sector_rep_of_angle C j
  rw [hjp, hjθ] at hw_props hφ_eq
  refine ⟨x₀, hx₀, ?_⟩
  let wfun : ℂ → ℂ := fun z ↦
    (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hwfun_u : wfun u = 0 := by simp [wfun, div_self hu0]
  have hwfun_t : Tendsto wfun (𝓝[ball (0 : ℂ) 1] u) (𝓝[{w : ℂ | 0 ≤ w.im}] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt wfun u :=
        (D.continuousOn_sectorCoord p hu).continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      rw [← hwfun_u]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [inter_mem_nhdsWithin (ball (0 : ℂ) 1)
        (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))] with z hz
      exact (hw_props z ⟨hz.2, ball_subset_closedBall hz.1⟩).2
  have hsec_t : Tendsto (sectorMap C.k j ∘ wfun) (𝓝[ball (0 : ℂ) 1] u) (𝓝 0) := by
    have h1 := (continuousOn_sectorMap C.k j 0 (by simp)).tendsto
    rw [sectorMap_zero] at h1
    exact h1.comp hwfun_t
  have hγ_c : ContinuousAt C.γ 0 :=
    (C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds (mem_ball_self C.hR))).continuousAt
  have hcomp_t : Tendsto (fun z ↦ C.γ (sectorMap C.k j (wfun z)))
      (𝓝[ball (0 : ℂ) 1] u) (𝓝 x₀) := by
    have h := hγ_c.tendsto.comp hsec_t
    rwa [C.γ_zero] at h
  refine hcomp_t.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (ball (0 : ℂ) 1)
    (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))] with z hz
  exact (hφ_eq z ⟨hz.2, hz.1⟩).symm

/-- Continuous extension `D.extφ p : ℂ → OnePoint ℂ` of `D.φ p` from `ball 0 1` to
`closedBall 0 1` (equal to `D.φ p z` for `‖z‖ < 1` and the radial/interior boundary limit for
`‖z‖ = 1`). -/
def extφ {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) (z : ℂ) : OnePoint ℂ := by
  classical
  exact if h : ‖z‖ = 1 then (D.exists_tendsto_φ p h).choose else D.φ p z

/-- `D.extφ p` agrees with `D.φ p` on `ball 0 1`. -/
@[simp] theorem extφ_of_mem_ball {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    (p : P) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : D.extφ p z = D.φ p z := by
  classical
  have hne : ‖z‖ ≠ 1 := (mem_ball_zero_iff.mp hz).ne
  simp [extφ, hne]

/-- `D.extφ p u` lies in `D.critGraph` for every `u ∈ sphere 0 1`. -/
theorem extφ_mem_critGraph {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) {u : ℂ} (hu : ‖u‖ = 1) :
    D.extφ p u ∈ D.critGraph := by
  classical
  simp only [extφ, hu, ↓reduceDIte]
  exact (D.exists_tendsto_φ p hu).choose_spec.1

/-- `D.φ p` tends to `D.extφ p u` along `𝓝[ball 0 1] u` for every `u ∈ sphere 0 1`. -/
theorem tendsto_φ_extφ {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) {u : ℂ} (hu : ‖u‖ = 1) :
    Tendsto (D.φ p) (𝓝[ball (0 : ℂ) 1] u) (𝓝 (D.extφ p u)) := by
  classical
  simp only [extφ, hu, ↓reduceDIte]
  exact (D.exists_tendsto_φ p hu).choose_spec.2

/-- Identification of `D.extφ p u` from any limit of `D.φ p` along `𝓝[ball 0 1] u`. -/
theorem extφ_eq_of_tendsto {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) {u : ℂ} (hu : ‖u‖ = 1)
    {x : OnePoint ℂ} (ht : Tendsto (D.φ p) (𝓝[ball (0 : ℂ) 1] u) (𝓝 x)) :
    D.extφ p u = x := by
  by_contra hne
  obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := t2_separation hne
  have hmem : D.φ p ⁻¹' U ∩ D.φ p ⁻¹' V ∈ 𝓝[ball (0 : ℂ) 1] u :=
    Filter.inter_mem ((D.tendsto_φ_extφ p hu) (hU.mem_nhds h1)) (ht (hV.mem_nhds h2))
  obtain ⟨z, hzU, hzV⟩ := (nhdsWithin_ball_neBot hu).nonempty_of_mem hmem
  exact Set.disjoint_left.mp hdisj hzU hzV

/-- Given a `CriticalChart` `C` at `x₀ ∈ D.critGraph` and any sector index `j : Fin (C.k + 2)`,
`D.extφ (C.pole j)` maps `ball u δ ∩ closedBall 0 1` by the exact sector formula. -/
theorem extφ_criticalChart_of_sector_ball {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x₀ : OnePoint ℂ} (C : CriticalChart D x₀) (j : Fin (C.k + 2)) :
    let p := C.pole j
    let u := Complex.exp (Complex.I * (C.angle j : ℂ))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ z ∈ ball u δ ∩ closedBall (0 : ℂ) 1,
        (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u) ∈
          ball (0 : ℂ) C.ρ ∧
        0 ≤ ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)).im ∧
        D.extφ p z = C.γ (sectorMap C.k j
          ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)))) := by
  intro p u
  have hu : ‖u‖ = 1 := by
    simp only [u, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  obtain ⟨δ, hδ_pos, hδ_le1, hw_props, hφ_eq⟩ := D.sector_rep_of_angle C j
  let wfun : ℂ → ℂ := fun z ↦
    (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)
  refine ⟨δ, hδ_pos, hδ_le1, fun z hz ↦ ⟨(hw_props z hz).1, (hw_props z hz).2, ?_⟩⟩
  by_cases hz1 : ‖z‖ = 1
  · have hw_t :
        Tendsto wfun (𝓝[ball (0 : ℂ) 1] z) (𝓝[{w : ℂ | 0 ≤ w.im}] (wfun z)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt wfun z :=
          (D.continuousOn_sectorCoord p hu).continuousAt
            (isOpen_ball.mem_nhds (ball_subset_ball hδ_le1 hz.1))
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [inter_mem_nhdsWithin (ball (0 : ℂ) 1)
          (isOpen_ball.mem_nhds hz.1)] with v hv
        exact (hw_props v ⟨hv.2, ball_subset_closedBall hv.1⟩).2
    have hsec_t : Tendsto (sectorMap C.k j ∘ wfun) (𝓝[ball (0 : ℂ) 1] z)
        (𝓝 (sectorMap C.k j (wfun z))) :=
      (continuousOn_sectorMap C.k j (wfun z) (hw_props z hz).2).tendsto.comp hw_t
    have hγ_c : ContinuousAt C.γ (sectorMap C.k j (wfun z)) :=
      (C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds
        (sectorMap_mapsTo_ball j C.hR C.hρ (hw_props z hz).1))).continuousAt
    have hcomp_t : Tendsto (fun v ↦ C.γ (sectorMap C.k j (wfun v)))
        (𝓝[ball (0 : ℂ) 1] z) (𝓝 (C.γ (sectorMap C.k j (wfun z)))) :=
      hγ_c.tendsto.comp hsec_t
    have hφ_t : Tendsto (D.φ p) (𝓝[ball (0 : ℂ) 1] z)
        (𝓝 (C.γ (sectorMap C.k j (wfun z)))) := by
      refine hcomp_t.congr' ?_
      filter_upwards [inter_mem_nhdsWithin (ball (0 : ℂ) 1)
        (isOpen_ball.mem_nhds hz.1)] with v hv
      exact (hφ_eq v ⟨hv.2, hv.1⟩).symm
    exact D.extφ_eq_of_tendsto p hz1 hφ_t
  · have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz.2) hz1
    rw [D.extφ_of_mem_ball p hz_ball]
    exact hφ_eq z ⟨hz.1, hz_ball⟩

/-- For every `u ∈ sphere 0 1` and every `CriticalChart C` at `D.extφ p u`, there exists a sector
index `j : Fin (C.k + 2)` matching `p` and `u` such that `D.extφ p` satisfies the exact sector
formula on a neighborhood `ball u δ ∩ closedBall 0 1`. -/
theorem extφ_criticalChart_eq {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    (p : P) {u : ℂ} (hu : ‖u‖ = 1) (C : CriticalChart D (D.extφ p u)) :
    ∃ (j : Fin (C.k + 2)) (δ : ℝ), C.pole j = p ∧
      Complex.exp (Complex.I * (C.angle j : ℂ)) = u ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ z ∈ ball u δ ∩ closedBall (0 : ℂ) 1,
        (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u) ∈
          ball (0 : ℂ) C.ρ ∧
        0 ≤ ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u)).im ∧
        D.extφ p z = C.γ (sectorMap C.k j
          ((-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (z / u))) := by
  have hx₀ : D.extφ p u ∈ D.critGraph := D.extφ_mem_critGraph p hu
  have ht := D.tendsto_φ_extφ p hu
  have hcl : ClusterPt (D.extφ p u) (Filter.map (D.φ p) (𝓝[ball (0 : ℂ) 1] u)) := by
    change (𝓝 (D.extφ p u) ⊓ Filter.map (D.φ p) (𝓝[ball (0 : ℂ) 1] u)).NeBot
    rw [inf_eq_right.mpr ht]
    exact @Filter.map_neBot _ _ _ (D.φ p) (nhdsWithin_ball_neBot hu)
  have hex_j : ∃ j : Fin (C.k + 2), C.pole j = p ∧
      Complex.exp (Complex.I * (C.angle j : ℂ)) = u := by
    by_contra hno
    push Not at hno
    have hsep : ∀ j : Fin (C.k + 2), ∃ (δj ρj : ℝ), 0 < δj ∧ 0 < ρj ∧
        ∀ w ∈ ball (0 : ℂ) ρj, C.pole j = p →
          Complex.exp (Complex.I * (C.angle j : ℂ) +
            Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w) ∉ ball u δj := fun j ↦ by
      by_cases hjp : C.pole j = p
      · have hne : Complex.exp (Complex.I * (C.angle j : ℂ)) ≠ u := hno j hjp
        let dj : ℝ := dist (Complex.exp (Complex.I * (C.angle j : ℂ))) u / 2
        have hdj_pos : 0 < dj := half_pos (dist_pos.mpr hne)
        let f : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (C.angle j : ℂ) +
          Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w)
        have hf_cont : ContinuousAt f 0 :=
          (continuous_const.add (continuous_const.mul continuous_id)).cexp.continuousAt
        have hf0 : f 0 = Complex.exp (Complex.I * (C.angle j : ℂ)) := by simp [f]
        obtain ⟨ρj, hρj, hball_j⟩ := Metric.mem_nhds_iff.mp
          (hf_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hdj_pos)))
        refine ⟨dj, ρj, hdj_pos, hρj, fun w hw _ hmem ↦ ?_⟩
        have h1 : dist (f w) (f 0) < dj := mem_ball.mp (hball_j hw)
        have h2 : dist (f w) u < dj := mem_ball.mp hmem
        have h3 : dist (f 0) u ≤ dist (f 0) (f w) + dist (f w) u := dist_triangle _ _ _
        rw [dist_comm (f 0) (f w), hf0] at h3
        rw [hf0] at h1
        dsimp only [dj] at h1 h2
        linarith
      · exact ⟨1, 1, one_pos, one_pos, fun _ _ h ↦ (hjp h).elim⟩
    choose δj ρj hδj hρj havoid using hsep
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
    let ρ₀ : ℝ := min C.ρ (Finset.univ.inf' Finset.univ_nonempty ρj)
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδj j
    have hρ₀_pos : 0 < ρ₀ :=
      lt_min C.hρ_pos ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hρj j)
    let r₀ : ℝ :=
      min C.R (((((C.k + 2 : ℕ) : ℝ) / 2) * ρ₀) ^ (2 / ((C.k + 2 : ℕ) : ℝ)))
    have hr₀_pos : 0 < r₀ := lt_min C.hR (by positivity)
    let W : Set (OnePoint ℂ) := C.V ∩ C.ζInv ⁻¹' ball (0 : ℂ) r₀
    have hW_open : IsOpen W :=
      C.mdiff_inv.continuousOn.isOpen_inter_preimage C.isOpen_V isOpen_ball
    have hx₀W : D.extφ p u ∈ W := ⟨C.mem_V, by
      have h0 : C.ζInv (D.extφ p u) = 0 := by
        have h := C.leftInvOn (mem_ball_self C.hR)
        rwa [C.γ_zero] at h
      rw [mem_preimage, h0]
      exact mem_ball_self hr₀_pos⟩
    have hT : ball u δ₀ ∩ ball (0 : ℂ) 1 ∈ 𝓝[ball (0 : ℂ) 1] u := by
      rw [inter_comm]
      exact inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))
    obtain ⟨z, ⟨hz_u, hz_ball⟩, hφW⟩ := clusterPt_hit hcl (hW_open.mem_nhds hx₀W) hT
    let ζ : ℂ := C.ζInv (D.φ p z)
    have hζ_r₀ : ζ ∈ ball (0 : ℂ) r₀ := hφW.2
    have hζ_R : ζ ∈ ball (0 : ℂ) C.R := ball_subset_ball (min_le_left _ _) hζ_r₀
    have hγζ : C.γ ζ = D.φ p z := C.rightInvOn hφW.1
    rcases mem_ball_eq_ray_or_sectorMap C.hR C.hρ hζ_R with
        hray | ⟨j, w, hw_ball, hw_im, hw_eq⟩
    · have hcrit : C.γ ζ ∈ D.critGraph := (C.mem_critGraph_iff hx₀ hζ_R).mpr hray
      rw [hγζ] at hcrit
      exact hcrit (mem_iUnion.mpr ⟨p, D.mapsTo_φ p hz_ball⟩)
    · obtain ⟨hUj, hψj⟩ := C.sector_formula j w hw_ball hw_im
      rw [hw_eq, hγζ] at hUj hψj
      have hjp : C.pole j = p := by
        by_contra hne
        exact Set.disjoint_left.mp (D.pairwise_disjoint hne) hUj (D.mapsTo_φ p hz_ball)
      have hw_norm_lt : ‖w‖ < ρ₀ := by
        have h1 : ‖sectorMap C.k j w‖ <
            ((((C.k + 2 : ℕ) : ℝ) / 2) * ρ₀) ^ (2 / ((C.k + 2 : ℕ) : ℝ)) := by
          rw [hw_eq]
          exact lt_of_lt_of_le (mem_ball_zero_iff.mp hζ_r₀) (min_le_right _ _)
        rw [norm_sectorMap] at h1
        have hexp_pos : (0 : ℝ) < ((C.k + 2 : ℕ) : ℝ) / 2 := by positivity
        have hpow := Real.rpow_lt_rpow (by positivity) h1 hexp_pos
        have hcancel : (2 / ((C.k + 2 : ℕ) : ℝ)) * (((C.k + 2 : ℕ) : ℝ) / 2) = 1 := by
          have hn : ((C.k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hn]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          hcancel, Real.rpow_one, Real.rpow_one] at hpow
        exact lt_of_mul_lt_mul_left hpow (by positivity)
      have hw_ρj : w ∈ ball (0 : ℂ) (ρj j) :=
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hw_norm_lt
          ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))))
      have hz_eq : z = Complex.exp (Complex.I * (C.angle j : ℂ) +
          Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w) := by
        have h2 := D.leftInvOn p hz_ball
        rw [hjp] at hψj
        rw [← h2, hψj]
      have hz_δj : z ∈ ball u (δj j) :=
        ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ j)) hz_u
      rw [hz_eq] at hz_δj
      exact havoid j w hw_ρj hjp hz_δj
  obtain ⟨j, hjp, hjθ⟩ := hex_j
  obtain ⟨δ, hδ_pos, hδ_le1, hprops⟩ := D.extφ_criticalChart_of_sector_ball C j
  rw [hjp, hjθ] at hprops
  exact ⟨j, δ, hjp, hjθ, hδ_pos, hδ_le1, hprops⟩

/-- The boundary extension `D.extφ p` is continuous on `closedBall 0 1`. -/
theorem continuousOn_extφ {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (p : P) :
    ContinuousOn (D.extφ p) (closedBall (0 : ℂ) 1) := by
  intro z hz
  by_cases hz1 : ‖z‖ = 1
  · obtain ⟨C⟩ := D.exists_criticalChart (D.extφ_mem_critGraph p hz1)
    obtain ⟨j, δ, _, _, hδ_pos, _, hprops⟩ := D.extφ_criticalChart_eq p hz1 C
    let wfun : ℂ → ℂ := fun v ↦
      (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.log (v / z)
    have hev : D.extφ p =ᶠ[𝓝[closedBall (0 : ℂ) 1] z]
        fun v ↦ C.γ (sectorMap C.k j (wfun v)) := by
      filter_upwards [inter_mem_nhdsWithin (closedBall (0 : ℂ) 1)
        (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))] with v hv
      exact (hprops v ⟨hv.2, hv.1⟩).2.2
    have hval : D.extφ p z = C.γ (sectorMap C.k j (wfun z)) :=
      (hprops z ⟨mem_ball_self hδ_pos, hz⟩).2.2
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev hval
    have hw_t : Tendsto wfun (𝓝[closedBall (0 : ℂ) 1] z)
        (𝓝[{w : ℂ | 0 ≤ w.im}] (wfun z)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt wfun z :=
          (D.continuousOn_sectorCoord p hz1).continuousAt
            (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [inter_mem_nhdsWithin (closedBall (0 : ℂ) 1)
          (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))] with v hv
        exact (hprops v ⟨hv.2, hv.1⟩).2.1
    have hsec_t : Tendsto (sectorMap C.k j ∘ wfun) (𝓝[closedBall (0 : ℂ) 1] z)
        (𝓝 (sectorMap C.k j (wfun z))) :=
      (continuousOn_sectorMap C.k j (wfun z)
        (hprops z ⟨mem_ball_self hδ_pos, hz⟩).2.1).tendsto.comp hw_t
    have hγ_c : ContinuousAt C.γ (sectorMap C.k j (wfun z)) :=
      (C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds
        (sectorMap_mapsTo_ball j C.hR C.hρ
          (hprops z ⟨mem_ball_self hδ_pos, hz⟩).1))).continuousAt
    exact hγ_c.tendsto.comp hsec_t
  · have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) hz1
    have hφ_c : ContinuousAt (D.φ p) z :=
      ((D.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hz_ball)).continuousAt
    have hev : D.extφ p =ᶠ[𝓝 z] D.φ p :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball) fun v hv ↦
        D.extφ_of_mem_ball p hv
    exact (hφ_c.congr hev.symm).continuousWithinAt

private theorem sectorCoord_circle {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (_D : StrebelAtlas q P L)
    (p : P) {u : ℂ} (hu : ‖u‖ = 1) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    (-Complex.I) * ((L p.1 / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.log (u * Complex.exp (Complex.I * (θ : ℂ)) / u) =
      ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [mul_div_cancel_left₀ _ hu0]
  have hlo : -Real.pi < (Complex.I * (θ : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    linarith [(abs_lt.mp hθ).1, Real.pi_pos]
  have hhi : (Complex.I * (θ : ℂ)).im ≤ Real.pi := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    linarith [(abs_lt.mp hθ).2, Real.pi_pos]
  rw [Complex.log_exp hlo hhi]
  have hI : (-Complex.I) * Complex.I = 1 := by simp
  push_cast
  calc -Complex.I * (↑(L p.1) / (2 * ↑Real.pi)) * (Complex.I * ↑θ)
      = (-Complex.I * Complex.I) * (↑(L p.1) / (2 * ↑Real.pi) * ↑θ) := by ring
    _ = ↑(L p.1) / (2 * ↑Real.pi) * ↑θ := by rw [hI, one_mul]

/-- Angular boundary parametrization formula in a `CriticalChart` at `D.extφ p u`. -/
theorem extφ_criticalChart_circle {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    (p : P) {u : ℂ} (hu : ‖u‖ = 1) (C : CriticalChart D (D.extφ p u)) :
    ∃ (j : Fin (C.k + 2)) (ε : ℝ), C.pole j = p ∧
      Complex.exp (Complex.I * (C.angle j : ℂ)) = u ∧ 0 < ε ∧ ε < Real.pi / 2 ∧
      ∀ θ : ℝ, |θ| < ε →
        ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ) ∈ ball (0 : ℂ) C.ρ ∧
        D.extφ p (u * Complex.exp (Complex.I * (θ : ℂ))) =
          C.γ (sectorMap C.k j ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ)) := by
  obtain ⟨j, δ, hjp, hjθ, hδ_pos, _, hprops⟩ := D.extφ_criticalChart_eq p hu C
  let f : ℝ → ℂ := fun θ ↦ u * Complex.exp (Complex.I * (θ : ℂ))
  have hf_cont : ContinuousAt f 0 :=
    (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp).continuousAt
  have hf0 : f 0 = u := by simp [f]
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.mem_nhds_iff.mp
    (hf_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hf0]; exact mem_ball_self hδ_pos)))
  let ε : ℝ := min ε₀ (Real.pi / 4)
  have hε_pos : 0 < ε := lt_min hε₀ (by positivity)
  have hε_lt : ε < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  refine ⟨j, ε, hjp, hjθ, hε_pos, hε_lt, fun θ hθ ↦ ?_⟩
  have hθ_ball : f θ ∈ ball u δ := hε₀_ball (by
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hθ (min_le_left _ _))
  have hθ_cl : f θ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, hu, one_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  have hsc := D.sectorCoord_circle p hu (lt_trans hθ hε_lt)
  have hp := hprops (f θ) ⟨hθ_ball, hθ_cl⟩
  rw [hsc] at hp
  exact ⟨hp.1, hp.2.2⟩

/-- Converse sector boundary formula: every sector `j : Fin (C.k + 2)` of a `CriticalChart C` at
`x₀ ∈ D.critGraph` satisfies `D.extφ (C.pole j) (exp (I * C.angle j)) = x₀` and the angular
sector parametrization near `0`. -/
theorem extφ_criticalChart_of_sector {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x₀ : OnePoint ℂ} (C : CriticalChart D x₀) (j : Fin (C.k + 2)) :
    let p := C.pole j
    let u := Complex.exp (Complex.I * (C.angle j : ℂ))
    D.extφ p u = x₀ ∧ ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 2 ∧
      ∀ θ : ℝ, |θ| < ε →
        ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ) ∈ ball (0 : ℂ) C.ρ ∧
        D.extφ p (u * Complex.exp (Complex.I * (θ : ℂ))) =
          C.γ (sectorMap C.k j ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ)) := by
  intro p u
  have hu : ‖u‖ = 1 := by
    simp only [u, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  obtain ⟨δ, hδ_pos, _, hprops⟩ := D.extφ_criticalChart_of_sector_ball C j
  have hval0 : D.extφ p u = x₀ := by
    have h0 := (hprops u ⟨mem_ball_self hδ_pos, by rw [mem_closedBall_zero_iff, hu]⟩).2.2
    dsimp only [p, u] at h0 ⊢
    rw [div_self hu0, Complex.log_one, mul_zero, sectorMap_zero, C.γ_zero] at h0
    exact h0
  let f : ℝ → ℂ := fun θ ↦ u * Complex.exp (Complex.I * (θ : ℂ))
  have hf_cont : ContinuousAt f 0 :=
    (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp).continuousAt
  have hf0 : f 0 = u := by simp [f]
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.mem_nhds_iff.mp
    (hf_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hf0]; exact mem_ball_self hδ_pos)))
  let ε : ℝ := min ε₀ (Real.pi / 4)
  have hε_pos : 0 < ε := lt_min hε₀ (by positivity)
  have hε_lt : ε < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  refine ⟨hval0, ε, hε_pos, hε_lt, fun θ hθ ↦ ?_⟩
  have hθ_ball : f θ ∈ ball u δ := hε₀_ball (by
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hθ (min_le_left _ _))
  have hθ_cl : f θ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, hu, one_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  have hsc := D.sectorCoord_circle p hu (lt_trans hθ hε_lt)
  have hp := hprops (f θ) ⟨hθ_ball, hθ_cl⟩
  rw [hsc] at hp
  exact ⟨hp.1, hp.2.2⟩

/-- The boundary images `D.extφ p '' sphere 0 1` cover the entire critical graph `D.critGraph`. -/
theorem extφ_sphere_surj {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) :
    ⋃ p : P, D.extφ p '' sphere (0 : ℂ) 1 = D.critGraph := by
  ext x
  simp only [mem_iUnion, mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨p, u, hu, rfl⟩
    exact D.extφ_mem_critGraph p hu
  · intro hx
    obtain ⟨C⟩ := D.exists_criticalChart hx
    let j0 : Fin (C.k + 2) := ⟨0, by omega⟩
    refine ⟨C.pole j0, Complex.exp (Complex.I * (C.angle j0 : ℂ)), ?_,
      (D.extφ_criticalChart_of_sector C j0).1⟩
    simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num

/-! ### 3. Radial Retraction `retract` -/

/-- Radial retraction `D.retract : OnePoint ℂ → OnePoint ℂ` onto `D.critGraph`, sending every
punctured ring-domain point `D.φ p z` (`0 < ‖z‖ < 1`) to `D.extφ p (z / ‖z‖)` and fixing
`D.critGraph` pointwise. -/
def retract {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (x : OnePoint ℂ) : OnePoint ℂ := by
  classical
  exact if h : ∃ p : P, x ∈ D.U p ∧ x ≠ p.1 then
    D.extφ h.choose (D.ψ h.choose x / (‖D.ψ h.choose x‖ : ℂ))
  else x

/-- Formula for `D.retract` inside a punctured ring domain `D.U p \ {p}`. -/
theorem retract_of_mem_U {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {p : P} {x : OnePoint ℂ} (hx : x ∈ D.U p) (hne : x ≠ p.1) :
    D.retract x = D.extφ p (D.ψ p x / (‖D.ψ p x‖ : ℂ)) := by
  classical
  have hex : ∃ q : P, x ∈ D.U q ∧ x ≠ q.1 := ⟨p, hx, hne⟩
  simp only [retract, hex, ↓reduceDIte]
  have hp_eq : hex.choose = p := by
    by_contra hne'
    exact Set.disjoint_left.mp (D.pairwise_disjoint hne') hex.choose_spec.1 hx
  rw [hp_eq]

/-- Formula for `D.retract` on `D.φ p z` for `z ∈ ball 0 1 \ {0}`. -/
@[simp] theorem retract_φ {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    (p : P) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    D.retract (D.φ p z) = D.extφ p (z / (‖z‖ : ℂ)) := by
  have hU : D.φ p z ∈ D.U p := D.mapsTo_φ p hz
  have hne : D.φ p z ≠ p.1 := fun h ↦ hz0 (by
    have := D.leftInvOn p hz
    rw [h, D.ψ_pole p] at this
    exact this.symm)
  rw [D.retract_of_mem_U hU hne, D.leftInvOn p hz]

/-- `D.retract` fixes every point of `D.critGraph`. -/
@[simp] theorem retract_of_mem_critGraph {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x : OnePoint ℂ} (hx : x ∈ D.critGraph) : D.retract x = x := by
  classical
  have hno : ¬ ∃ p : P, x ∈ D.U p ∧ x ≠ p.1 :=
    fun ⟨p, hp, _⟩ ↦ hx (mem_iUnion.mpr ⟨p, hp⟩)
  simp [retract, hno]

/-- For every `x ∉ P`, `D.retract x` lies in `D.critGraph`. -/
theorem retract_mem_critGraph {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) {x : OnePoint ℂ} (hxP : x ∉ P) :
    D.retract x ∈ D.critGraph := by
  by_cases hU : ∃ p : P, x ∈ D.U p
  · obtain ⟨p, hxp⟩ := hU
    have hne : x ≠ p.1 := fun h ↦ hxP (h ▸ p.2)
    rw [D.retract_of_mem_U hxp hne]
    have hψ0 : D.ψ p x ≠ 0 := fun h0 ↦ hne ((D.ψ_eq_zero_iff hxp).mp h0)
    refine D.extφ_mem_critGraph p ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hψ0)]
  · have hG : x ∈ D.critGraph := fun h ↦ let ⟨p, hp⟩ := mem_iUnion.mp h; hU ⟨p, hp⟩
    rw [D.retract_of_mem_critGraph hG]
    exact hG

/-- Exact local formula for `D.retract` on every closed upper half-disc sector of a
`CriticalChart`. -/
theorem retract_criticalChart_sector {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.critGraph) (C : CriticalChart D x₀)
    (j : Fin (C.k + 2)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) C.ρ) (hw_im : 0 ≤ w.im) :
    D.retract (C.γ (sectorMap C.k j w)) = C.γ (sectorMap C.k j (w.re : ℂ)) := by
  rcases eq_or_lt_of_le hw_im with him0 | him_pos
  · have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [← hw_eq]
    have hζ_R : sectorMap C.k j w ∈ ball (0 : ℂ) C.R := sectorMap_mapsTo_ball j C.hR C.hρ hw
    have hcrit : C.γ (sectorMap C.k j w) ∈ D.critGraph := by
      rw [C.mem_critGraph_iff hx₀ hζ_R]
      rw [hw_eq]
      rcases lt_trichotomy w.re 0 with hneg | hzero | hpos
      · have hneg' : 0 < -w.re := neg_pos.mpr hneg
        refine ⟨⟨(j.1 + 1) % (C.k + 2), Nat.mod_lt _ (by omega)⟩,
          ((((C.k + 2 : ℕ) : ℝ) / 2) * (-w.re)) ^ (2 / ((C.k + 2 : ℕ) : ℝ)),
          by positivity, ?_, ?_⟩
        · have hnorm : ‖sectorMap C.k j (w.re : ℂ)‖ < C.R :=
            mem_ball_zero_iff.mp (hw_eq ▸ hζ_R)
          rw [norm_sectorMap, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg] at hnorm
          exact hnorm
        · rw [sectorMap_ofReal_neg C.k j hneg, C.ray_def]
          congr 1
          by_cases hwrap : j.1 + 1 < C.k + 2
          · simp [Nat.mod_eq_of_lt hwrap]
          · have heq : j.1 + 1 = C.k + 2 := by omega
            have hmod : (j.1 + 1) % (C.k + 2) = 0 := by rw [heq, Nat.mod_self]
            have hne : ((C.k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            simp only [hmod, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
              Complex.exp_zero]
            rw [heq]
            have h2pi : Complex.I *
                ((2 * Real.pi * ((C.k + 2 : ℕ) : ℝ) / ((C.k + 2 : ℕ) : ℝ) : ℝ) : ℂ) =
                2 * Real.pi * Complex.I := by
              rw [mul_div_cancel_right₀ _ hne]; push_cast; ring
            rw [h2pi, Complex.exp_two_pi_mul_I]
      · refine ⟨j, 0, le_rfl, C.hR, ?_⟩
        rw [hzero, Complex.ofReal_zero, sectorMap_zero, C.ray_zero]
      · refine ⟨j, ((((C.k + 2 : ℕ) : ℝ) / 2) * w.re) ^ (2 / ((C.k + 2 : ℕ) : ℝ)),
          by positivity, ?_, ?_⟩
        · have hnorm : ‖sectorMap C.k j (w.re : ℂ)‖ < C.R :=
            mem_ball_zero_iff.mp (hw_eq ▸ hζ_R)
          rw [norm_sectorMap, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hnorm
          exact hnorm
        · rw [sectorMap_ofReal_pos C.k j hpos, C.ray_def]
    exact D.retract_of_mem_critGraph hcrit
  · let p : P := C.pole j
    let α : ℝ := 2 * Real.pi / L p.1
    have hα_pos : 0 < α := by have := D.L_pos p; positivity
    obtain ⟨hU, hψ⟩ := C.sector_formula j w hw him_pos
    have hne : C.γ (sectorMap C.k j w) ≠ p.1 := fun h ↦
      C.V_disj_P _ (C.mapsTo_γ (sectorMap_mapsTo_ball j C.hR C.hρ hw)) (h ▸ p.2)
    rw [D.retract_of_mem_U hU hne, hψ]
    let u : ℂ := Complex.exp (Complex.I * ((C.angle j + α * w.re : ℝ) : ℂ))
    have hu : ‖u‖ = 1 := by
      simp only [u, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    have hsplit : Complex.I * (C.angle j : ℂ) + Complex.I * (α : ℂ) * w =
        ((-(α * w.im) : ℝ) : ℂ) + Complex.I * ((C.angle j + α * w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    have hdiv_u : Complex.exp (Complex.I * (C.angle j : ℂ) + Complex.I * (α : ℂ) * w) /
        (‖Complex.exp (Complex.I * (C.angle j : ℂ) + Complex.I * (α : ℂ) * w)‖ : ℂ) =
        u := by
      rw [hsplit, Complex.exp_add, Complex.norm_mul, Complex.norm_exp_ofReal,
        show ‖Complex.exp (Complex.I * ((C.angle j + α * w.re : ℝ) : ℂ))‖ = 1 from hu,
        mul_one, Complex.ofReal_exp]
      exact mul_div_cancel_left₀ u (Complex.exp_ne_zero _)
    rw [hdiv_u]
    -- Show `D.extφ p u = C.γ (sectorMap C.k j w.re)` by taking `t → 0⁺` along `w.re + i t`.
    have habs_lt : |w.re| < C.ρ :=
      lt_of_le_of_lt (Complex.abs_re_le_norm w) (mem_ball_zero_iff.mp hw)
    have hδ : 0 < C.ρ - |w.re| := sub_pos.mpr habs_lt
    let zt : ℝ → ℂ := fun t ↦ (Real.exp (-(α * t)) : ℂ) * u
    have hzt_tend : Tendsto zt (𝓝[>] (0 : ℝ)) (𝓝[ball (0 : ℂ) 1] u) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt zt 0 :=
          ((Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
            continuous_const).continuousAt
        have h0 : zt 0 = u := by simp [zt]
        rw [← h0]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
        linarith [mul_pos hα_pos ht]
    have hlim_L : Tendsto (fun t ↦ D.φ p (zt t)) (𝓝[>] (0 : ℝ)) (𝓝 (D.extφ p u)) :=
      (D.tendsto_φ_extφ p hu).comp hzt_tend
    let wt : ℝ → ℂ := fun t ↦ (w.re : ℂ) + Complex.I * (t : ℂ)
    have hwt_tend : Tendsto wt (𝓝[>] (0 : ℝ)) (𝓝[{v : ℂ | 0 ≤ v.im}] (w.re : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt wt 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        have h0 : wt 0 = (w.re : ℂ) := by simp [wt]
        rw [← h0]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [wt, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
        exact ht.le
    have hre_ball : (w.re : ℂ) ∈ ball (0 : ℂ) C.ρ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact habs_lt
    have hγ_c : ContinuousAt C.γ (sectorMap C.k j (w.re : ℂ)) :=
      (C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds
        (sectorMap_mapsTo_ball j C.hR C.hρ hre_ball))).continuousAt
    have hlim_R : Tendsto (fun t ↦ C.γ (sectorMap C.k j (wt t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (C.γ (sectorMap C.k j (w.re : ℂ)))) :=
      hγ_c.tendsto.comp
        ((continuousOn_sectorMap C.k j (w.re : ℂ) (by simp)).tendsto.comp hwt_tend)
    have hev : (fun t ↦ D.φ p (zt t)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t ↦ C.γ (sectorMap C.k j (wt t)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have hwt_ball : wt t ∈ ball (0 : ℂ) C.ρ := by
        rw [mem_ball_zero_iff]
        calc ‖wt t‖ ≤ ‖(w.re : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
          _ = |w.re| + t := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          _ < C.ρ := by linarith [ht.2]
      have hwt_im : 0 < (wt t).im := by simp [wt, ht.1]
      obtain ⟨hUt, hψt⟩ := C.sector_formula j (wt t) hwt_ball hwt_im
      have hsplit_t : Complex.I * (C.angle j : ℂ) + Complex.I * (α : ℂ) * wt t =
          ((-(α * t) : ℝ) : ℂ) + Complex.I * ((C.angle j + α * w.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [wt, Complex.mul_re, Complex.mul_im]
      have hψ_zt : D.ψ p (C.γ (sectorMap C.k j (wt t))) = zt t := by
        rw [hψt, hsplit_t, Complex.exp_add, ← Complex.ofReal_exp]
      have hφ := D.rightInvOn p hUt
      rw [hψ_zt] at hφ
      exact hφ
    exact tendsto_nhds_unique hlim_L (hlim_R.congr' hev.symm)

private theorem sectorMap_eq_of_zero {k : ℕ} (hk : k = 0) (w : ℂ) :
    sectorMap k ⟨0, by omega⟩ w = w := by
  subst hk
  exact sectorMap_zero_idx0 w

private theorem sectorMap_eq_neg_of_zero {k : ℕ} (hk : k = 0) (w : ℂ) :
    sectorMap k ⟨1, by omega⟩ w = -w := by
  subst hk
  exact sectorMap_zero_idx1 w

/-- At a regular critical-graph point (`C.k = 0`), `D.retract` is orthogonal projection onto the
real axis in canonical coordinates: `D.retract (C.γ ζ) = C.γ (ζ.re : ℂ)`. -/
theorem retract_criticalChart_regular {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.critGraph) (C : CriticalChart D x₀)
    (hk : C.k = 0) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) C.R) :
    D.retract (C.γ ζ) = C.γ (ζ.re : ℂ) := by
  have hρR : C.ρ = C.R := by
    rw [C.hρ, hk]; norm_num
  have hζρ : ζ ∈ ball (0 : ℂ) C.ρ := hρR.symm ▸ hζ
  by_cases him : 0 ≤ ζ.im
  · have hsec : sectorMap C.k ⟨0, by omega⟩ ζ = ζ := sectorMap_eq_of_zero hk ζ
    have hsec_re : sectorMap C.k ⟨0, by omega⟩ (ζ.re : ℂ) = (ζ.re : ℂ) :=
      sectorMap_eq_of_zero hk (ζ.re : ℂ)
    have h := D.retract_criticalChart_sector hx₀ C ⟨0, by omega⟩ hζρ him
    rwa [hsec, hsec_re] at h
  · push Not at him
    have hneg_ball : -ζ ∈ ball (0 : ℂ) C.ρ := by
      simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hζρ
    have hneg_im : 0 ≤ (-ζ).im := by simp [him.le]
    have hsec : sectorMap C.k ⟨1, by omega⟩ (-ζ) = ζ := by
      rw [sectorMap_eq_neg_of_zero hk, neg_neg]
    have hsec_re : sectorMap C.k ⟨1, by omega⟩ ((-ζ).re : ℂ) = (ζ.re : ℂ) := by
      rw [sectorMap_eq_neg_of_zero hk]; simp
    have h := D.retract_criticalChart_sector hx₀ C ⟨1, by omega⟩ hneg_ball hneg_im
    rwa [hsec, hsec_re] at h

/-- The radial retraction `D.retract` is continuous on `(P : Set (OnePoint ℂ))ᶜ`. -/
theorem continuousOn_retract {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) :
    ContinuousOn D.retract (P : Set (OnePoint ℂ))ᶜ := by
  intro x₀ hx₀P
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hU : ∃ p : P, x₀ ∈ D.U p
  · obtain ⟨p, hx₀p⟩ := hU
    have hne : x₀ ≠ p.1 := fun h ↦ hx₀P (h ▸ p.2)
    have hopen : IsOpen (D.U p \ {p.1}) := (D.isOpen_U p).sdiff isClosed_singleton
    have hev : D.retract =ᶠ[𝓝 x₀] fun x ↦ D.extφ p (D.ψ p x / (‖D.ψ p x‖ : ℂ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hx₀p, hne⟩) fun x hx ↦
        D.retract_of_mem_U hx.1 hx.2
    refine ContinuousAt.congr ?_ hev.symm
    have hψ_c : ContinuousAt (D.ψ p) x₀ :=
      ((D.mdiff_ψ p).mdifferentiableAt ((D.isOpen_U p).mem_nhds hx₀p)).continuousAt
    have hψ0 : D.ψ p x₀ ≠ 0 := fun h0 ↦ hne ((D.ψ_eq_zero_iff hx₀p).mp h0)
    have hnorm_c : ContinuousAt (fun x ↦ D.ψ p x / (‖D.ψ p x‖ : ℂ)) x₀ :=
      hψ_c.div (Complex.continuous_ofReal.continuousAt.comp hψ_c.norm)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψ0))
    have hnorm_unit : ‖D.ψ p x₀ / (‖D.ψ p x₀‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hψ0)]
    have ht_cl : Tendsto (fun x ↦ D.ψ p x / (‖D.ψ p x‖ : ℂ)) (𝓝 x₀)
        (𝓝[closedBall (0 : ℂ) 1] (D.ψ p x₀ / (‖D.ψ p x₀‖ : ℂ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hnorm_c.tendsto, ?_⟩
      filter_upwards [hopen.mem_nhds ⟨hx₀p, hne⟩] with x hx
      have hψx0 : D.ψ p x ≠ 0 := fun h0 ↦ hx.2 ((D.ψ_eq_zero_iff hx.1).mp h0)
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hψx0)]
    exact (D.continuousOn_extφ p _ (by rw [mem_closedBall_zero_iff, hnorm_unit])).tendsto.comp
      ht_cl
  · have hx₀ : x₀ ∈ D.critGraph :=
      fun h ↦ let ⟨p, hp⟩ := mem_iUnion.mp h; hU ⟨p, hp⟩
    obtain ⟨C⟩ := D.exists_criticalChart hx₀
    rw [ContinuousAt, D.retract_of_mem_critGraph hx₀, Filter.tendsto_def]
    intro U_nbhd hU_nbhd
    have hγ_c0 : ContinuousAt C.γ 0 :=
      (C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds (mem_ball_self C.hR))).continuousAt
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
      (hγ_c0.preimage_mem_nhds (C.γ_zero.symm ▸ hU_nbhd))
    let r₁ : ℝ := min r₀ C.R
    have hr₁_pos : 0 < r₁ := lt_min hr₀ C.hR
    let W : Set (OnePoint ℂ) := C.V ∩ C.ζInv ⁻¹' ball (0 : ℂ) r₁
    have hW_open : IsOpen W :=
      C.mdiff_inv.continuousOn.isOpen_inter_preimage C.isOpen_V isOpen_ball
    have hx₀W : x₀ ∈ W := ⟨C.mem_V, by
      have h0 : C.ζInv x₀ = 0 := by
        have h := C.leftInvOn (mem_ball_self C.hR)
        rwa [C.γ_zero] at h
      rw [mem_preimage, h0]
      exact mem_ball_self hr₁_pos⟩
    refine Filter.mem_of_superset (hW_open.mem_nhds hx₀W) fun y hy ↦ ?_
    let ζ : ℂ := C.ζInv y
    have hζ_r₁ : ζ ∈ ball (0 : ℂ) r₁ := hy.2
    have hζ_R : ζ ∈ ball (0 : ℂ) C.R := ball_subset_ball (min_le_right _ _) hζ_r₁
    have hγζ : C.γ ζ = y := C.rightInvOn hy.1
    rw [mem_preimage, ← hγζ]
    rcases mem_ball_eq_ray_or_sectorMap C.hR C.hρ hζ_R with
        hray | ⟨j, w, hw_ball, hw_im, hw_eq⟩
    · have hcrit : C.γ ζ ∈ D.critGraph := (C.mem_critGraph_iff hx₀ hζ_R).mpr hray
      rw [D.retract_of_mem_critGraph hcrit]
      exact hr₀_sub (ball_subset_ball (min_le_left _ _) hζ_r₁)
    · rw [← hw_eq, D.retract_criticalChart_sector hx₀ C j hw_ball hw_im.le]
      refine hr₀_sub ?_
      rw [mem_ball_zero_iff, norm_sectorMap]
      have hre_le : ‖(w.re : ℂ)‖ ≤ ‖w‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm w
      calc ((((C.k + 2 : ℕ) : ℝ) / 2) * ‖(w.re : ℂ)‖) ^ (2 / ((C.k + 2 : ℕ) : ℝ))
          ≤ ((((C.k + 2 : ℕ) : ℝ) / 2) * ‖w‖) ^ (2 / ((C.k + 2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hre_le (by positivity)) (by positivity)
        _ = ‖sectorMap C.k j w‖ := (norm_sectorMap C.k j w).symm
        _ = ‖ζ‖ := by rw [hw_eq]
        _ < r₀ := mem_ball_zero_iff.mp (ball_subset_ball (min_le_left _ _) hζ_r₁)

end StrebelAtlas

end TauCeti.RiemannSurface
