module

public import PaperLib.Geometry.Convex.RadialArea
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereContractionFamily

import PaperLib.Geometry.SpaceForm.Quermassintegral.HyperbolicProfiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Asymptotic Contraction Limits of Spherical Volume, Area, and Curvature Integrals

For a smooth strictly convex spherical domain $K_1 \subset \mathcal{H}(e_{\mathrm{last}}) \subset
\mathbb{S}^{n+1}$ ($n \ge 1$) with $x_0 \in \mathrm{int}(K_1)$ ($y_0 = g(x_0)$), this module
proves under standard Lean axioms the asymptotic limits along the projective gnomonic contraction
$K_t = \mathrm{sphereProjectiveContract}(1 - t, y_0)(K_1)$ as $t \to 1^-$:
- $\mathrm{sphereVol}(K_t) \to 0$, $\mathrm{sphereArea}(K_t) = O((1 - t)^n) \to 0$, and
  $\mathrm{sphereCurvIntegral}\, j(K_t) \to 0$ for all $j < n$;
- $\mathrm{sphereVol}(K_t^*) \to \omega_{n+1} / 2$ and
  $\mathrm{sphereArea}(K_t^*) \to \omega_n = \mathrm{unitSphereArea}(n)$.

## Main declarations

* `SpaceForm.norm_fderiv_radialExt_le`: quantitative gradient bound
  `‖fderiv ℝ (Convex.radialExt K) u‖ ≤ R ^ 2 / r` on the unit sphere when
  `closedBall 0 r ⊆ K ⊆ closedBall 0 R`.
* `SpaceForm.tendsto_sphereProjectiveContract_limits`: primal and polar-dual volume, area, and
  curvature-integral limits as $t \to 1^-$.
-/

@[expose] public section
open PaperLib.Geometry.GeometricFlow
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Quantitative Radial Gradient Bound on the Unit Sphere -/

private lemma radialFun_sub_le_quant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {r R : ℝ} (hr : 0 < r) (hrK : closedBall (0 : E) r ⊆ K) (hKR : K ⊆ closedBall (0 : E) R)
    (u v : sphere (0 : E) 1) :
    Convex.radialFun K (u : E) - Convex.radialFun K (v : E) ≤ (R ^ 2 / r) * dist u v := by
  have h0K : (0 : E) ∈ K := hrK (mem_closedBall_self hr.le)
  have hu_ne : (u : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
  have hv_ne : (v : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v; simp [h0] at h1
  have hru_nn : 0 ≤ Convex.radialFun K (u : E) := Convex.radialFun_nonneg K _
  have hru_le : Convex.radialFun K (u : E) ≤ R := by
    have hm := hKR (Convex.radialFun_smul_mem hK h0K hu_ne)
    rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hru_nn,
      norm_eq_of_mem_sphere u, mul_one] at hm
  by_cases huv : u = v
  · subst huv; simp
  · set d : ℝ := ‖(v : E) - (u : E)‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ huv (Subtype.ext h.symm)))
    have hdist : dist u v = d := by rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
    set ρu : ℝ := Convex.radialFun K (u : E)
    set denom : ℝ := r + ρu * d
    have hdenom_pos : 0 < denom := by positivity
    set α : ℝ := ρu * d / denom
    have hα_nn : 0 ≤ α := by positivity
    have hα_le1 : α ≤ 1 := (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
    have h1_sub_α : 1 - α = r / denom := by dsimp [α, denom]; field_simp [hdenom_pos.ne']; ring
    set y : E := (r / d) • ((v : E) - (u : E))
    have hy_mem : y ∈ K := hrK <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hd_pos.le),
        div_mul_cancel₀ r hd_pos.ne']
    have hxu_mem : ρu • (u : E) ∈ K := Convex.radialFun_smul_mem hK h0K hu_ne
    have hcomb : (1 - α) • (ρu • (u : E)) + α • y ∈ K :=
      hconv hxu_mem hy_mem (sub_nonneg.mpr hα_le1) hα_nn (sub_add_cancel 1 α)
    have hcomb_eq : (1 - α) • (ρu • (u : E)) + α • y = ((1 - α) * ρu) • (v : E) := by
      have hαy : α • y = ((1 - α) * ρu) • ((v : E) - (u : E)) := by
        rw [smul_smul, h1_sub_α]; congr 1; dsimp [α, denom]; field_simp [hd_pos.ne', hdenom_pos.ne']
      rw [hαy, smul_smul, smul_sub, add_sub_cancel]
    rw [hcomb_eq] at hcomb
    have hρv_ge : (1 - α) * ρu ≤ Convex.radialFun K (v : E) :=
      le_csSup (Convex.bddAbove_radialSet hK hv_ne)
        ⟨mul_nonneg (sub_nonneg.mpr hα_le1) hru_nn, hcomb⟩
    have hα_le : α ≤ ρu * d / r :=
      div_le_div_of_nonneg_left (by positivity) hr
        (by dsimp [denom]; linarith [mul_nonneg hru_nn hd_pos.le])
    have hsq : ρu ^ 2 ≤ R ^ 2 := by nlinarith
    calc ρu - Convex.radialFun K (v : E)
        ≤ α * ρu := by linarith
      _ ≤ (ρu * d / r) * ρu := mul_le_mul_of_nonneg_right hα_le hru_nn
      _ = (ρu ^ 2 / r) * d := by ring
      _ ≤ (R ^ 2 / r) * d := by gcongr
      _ = (R ^ 2 / r) * dist u v := by rw [hdist]

/-- Quantitative radial gradient bound on the unit sphere: if `closedBall 0 r ⊆ K ⊆ closedBall 0 R`
(`0 < r`) for a compact convex set `K ⊆ E`, then `‖fderiv ℝ (Convex.radialExt K) u‖ ≤ R ^ 2 / r`
for every `u ∈ sphere 0 1`. -/
theorem norm_fderiv_radialExt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) {r R : ℝ} (hr : 0 < r)
    (hrK : closedBall (0 : E) r ⊆ K) (hKR : K ⊆ closedBall (0 : E) R)
    (u : sphere (0 : E) 1) :
    ‖fderiv ℝ (Convex.radialExt K) (u : E)‖ ≤ R ^ 2 / r := by
  have hC_nn : 0 ≤ R ^ 2 / r := by positivity
  by_cases hd : DifferentiableAt ℝ (Convex.radialExt K) (u : E)
  · refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun w ↦ ?_
    set v : E := w - ⟪(u : E), w⟫ • (u : E)
    have hvu : ⟪(u : E), v⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u, one_pow, mul_one, sub_self]
    have hvu' : ⟪v, (u : E)⟫ = 0 := by rw [real_inner_comm]; exact hvu
    have hw_split : w = v + ⟪(u : E), w⟫ • (u : E) := by simp [v]
    have hfd_w : fderiv ℝ (Convex.radialExt K) (u : E) w =
        fderiv ℝ (Convex.radialExt K) (u : E) v := by
      conv_lhs => rw [hw_split]
      rw [map_add, map_smul, Convex.fderiv_radialExt_apply_self K u, smul_zero, add_zero]
    have hv_norm_le : ‖v‖ ≤ ‖w‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      conv_rhs => rw [hw_split]
      rw [@norm_add_sq_real, real_inner_smul_right, hvu', mul_zero, mul_zero, add_zero]
      linarith [sq_nonneg ‖⟪(u : E), w⟫ • (u : E)‖]
    -- Differentiate `τ ↦ radialExt K (u + τ • v)` at `τ = 0` and bound via Lipschitzness on `S`
    let γ : ℝ → E := fun τ ↦ (u : E) + τ • v
    have hγ_deriv : HasDerivAt γ v 0 := by
      have hd0 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (u : E)
      rwa [one_smul] at hd0
    have hcomp_deriv : HasDerivAt (fun τ : ℝ ↦ Convex.radialExt K (γ τ))
        (fderiv ℝ (Convex.radialExt K) (u : E) v) 0 := by
      have hd0 : HasFDerivAt (Convex.radialExt K)
          (fderiv ℝ (Convex.radialExt K) (u : E)) (γ 0) := by
        dsimp only [γ]; rw [zero_smul, add_zero]; exact hd.hasFDerivAt
      exact hd0.comp_hasDerivAt 0 hγ_deriv
    have hlip_line : ∀ τ : ℝ,
        ‖Convex.radialExt K (γ τ) - Convex.radialExt K (γ 0)‖ ≤
          (R ^ 2 / r) * ‖v‖ * ‖τ‖ := fun τ ↦ by
      have hγ_norm_ge1 : 1 ≤ ‖γ τ‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by
        dsimp only [γ]
        rw [one_pow, @norm_add_sq_real, real_inner_smul_right, hvu, mul_zero, mul_zero, add_zero,
          norm_eq_of_mem_sphere u, one_pow]
        linarith [sq_nonneg ‖τ • v‖])
      have hγ_ne : γ τ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hγ_norm_ge1)
      let uτ : sphere (0 : E) 1 := ⟨‖γ τ‖⁻¹ • γ τ, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hγ_norm_ge1)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hγ_ne)]⟩
      have hext_τ : Convex.radialExt K (γ τ) = Convex.radialFun K (uτ : E) := rfl
      have hext_0 : Convex.radialExt K (γ 0) = Convex.radialFun K (u : E) := by
        dsimp only [γ]
        rw [zero_smul, add_zero, Convex.radialExt_of_mem_sphere K (norm_eq_of_mem_sphere u)]
      have hdist_uτ : dist uτ u ≤ |τ| * ‖v‖ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        -- Since `γ τ = u + τ • v` with `u ⊥ v`, `‖uτ - u‖^2 = 2 (1 - ‖γ τ‖⁻¹) ≤ τ^2 ‖v‖^2`.
        have hpyth : ‖γ τ‖ ^ 2 = 1 + τ ^ 2 * ‖v‖ ^ 2 := by
          dsimp only [γ]
          rw [@norm_add_sq_real, real_inner_smul_right, hvu, mul_zero, mul_zero, add_zero,
            norm_eq_of_mem_sphere u, one_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have huτ_inner : ⟪(uτ : E), (u : E)⟫ = ‖γ τ‖⁻¹ := by
          change ⟪‖γ τ‖⁻¹ • ((u : E) + τ • v), (u : E)⟫ = _
          rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hvu',
            real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, mul_zero, add_zero,
            mul_one]
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [@norm_sub_sq_real, norm_eq_of_mem_sphere uτ, norm_eq_of_mem_sphere u, huτ_inner,
          mul_pow, sq_abs]
        have h1 : 1 ^ 2 - 2 * ‖γ τ‖⁻¹ + 1 ^ 2 = 2 * (‖γ τ‖ - 1) / ‖γ τ‖ := by
          field_simp [(zero_lt_one.trans_le hγ_norm_ge1).ne']; ring
        rw [h1]
        have h2 : 2 * (‖γ τ‖ - 1) ≤ τ ^ 2 * ‖v‖ ^ 2 := by
          nlinarith [hpyth, hγ_norm_ge1, sq_nonneg (‖γ τ‖ - 1)]
        calc 2 * (‖γ τ‖ - 1) / ‖γ τ‖ ≤ 2 * (‖γ τ‖ - 1) :=
              div_le_self (by linarith) hγ_norm_ge1
          _ ≤ τ ^ 2 * ‖v‖ ^ 2 := h2
      rw [hext_τ, hext_0, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_le_iff]
      have hb1 := radialFun_sub_le_quant hK hconv hr hrK hKR uτ u
      have hb2 := radialFun_sub_le_quant hK hconv hr hrK hKR u uτ
      rw [dist_comm] at hb2
      refine ⟨hb1.trans ?_, hb2.trans ?_⟩ <;>
        exact (mul_le_mul_of_nonneg_left hdist_uτ hC_nn).trans_eq (by ring)
    have hnorm_deriv : ‖fderiv ℝ (Convex.radialExt K) (u : E) v‖ ≤ (R ^ 2 / r) * ‖v‖ := by
      -- Standard bound on `‖f' 0‖` from `‖f τ - f 0‖ ≤ L * ‖τ‖`
      by_contra! hgt
      set ε := (‖fderiv ℝ (Convex.radialExt K) (u : E) v‖ - (R ^ 2 / r) * ‖v‖) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr hgt)
      have htend := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hcomp_deriv) ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp htend
      set τ₀ := δ / 2
      have hτ₀_pos : 0 < τ₀ := half_pos hδ
      have hτ₀_lt : dist τ₀ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ₀_pos]; exact half_lt_self hδ
      have hsmall : ‖τ₀‖⁻¹ *
          ‖Convex.radialExt K (γ τ₀) - Convex.radialExt K (γ 0) -
            τ₀ • fderiv ℝ (Convex.radialExt K) (u : E) v‖ < ε := by
        have hs := hδ_spec hτ₀_lt
        rw [Real.dist_eq, sub_zero, sub_zero,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))] at hs
        exact hs
      have htri : ‖τ₀ • fderiv ℝ (Convex.radialExt K) (u : E) v‖ -
          ‖Convex.radialExt K (γ τ₀) - Convex.radialExt K (γ 0)‖ ≤
          ‖Convex.radialExt K (γ τ₀) - Convex.radialExt K (γ 0) -
            τ₀ • fderiv ℝ (Convex.radialExt K) (u : E) v‖ :=
        calc ‖τ₀ • fderiv ℝ (Convex.radialExt K) (u : E) v‖ -
              ‖Convex.radialExt K (γ τ₀) - Convex.radialExt K (γ 0)‖
            ≤ ‖τ₀ • fderiv ℝ (Convex.radialExt K) (u : E) v -
                (Convex.radialExt K (γ τ₀) - Convex.radialExt K (γ 0))‖ :=
              norm_sub_norm_le _ _
          _ = ‖Convex.radialExt K (γ τ₀) - Convex.radialExt K (γ 0) -
                τ₀ • fderiv ℝ (Convex.radialExt K) (u : E) v‖ :=
              norm_sub_rev _ _
      rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg hτ₀_pos.le] at htri
      have hmul := mul_lt_mul_of_pos_left hsmall hτ₀_pos
      rw [Real.norm_of_nonneg hτ₀_pos.le, mul_inv_cancel_left₀ hτ₀_pos.ne'] at hmul
      have hl := hlip_line τ₀
      rw [Real.norm_of_nonneg hτ₀_pos.le] at hl
      dsimp only [ε] at hmul
      simp only [smul_eq_mul, Real.norm_eq_abs] at htri hmul hl hgt
      nlinarith
    rw [hfd_w]
    exact hnorm_deriv.trans (mul_le_mul_of_nonneg_left hv_norm_le hC_nn)
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact hC_nn

/-! ### 2. Geodesic-Ball Sandwiches and Asymptotic Contraction Limits -/

private lemma sphereGeodesicBall_subset_of_gnomonic {n : ℕ} {R : ℝ}
    (hR0 : 0 < R) (hRlt : R < Real.pi / 2) {L : Set (SphereAmbient n)}
    (hL_hemi : L ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n))
    (hsub : closedBall (0 : EuclideanAmbient n) (Real.tan R) ⊆ sphereGnomonicNorth '' L) :
    sphereGeodesicBall SphereSpace.northPole R ⊆ L := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRlt⟩
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR0 hRlt
  intro x hx
  have hdx : dist x SphereSpace.northPole ≤ R := mem_closedBall.mp hx
  have hcos_le : Real.cos R ≤ (x.val : E) (Fin.last (n + 1)) := by
    have h := Real.strictAntiOn_cos.antitoneOn
      ⟨dist_nonneg, hdx.trans (by linarith [Real.pi_pos])⟩ ⟨hR0.le, by linarith [Real.pi_pos]⟩ hdx
    have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x SphereSpace.northPole
    rw [Real.sqrt_one, one_mul, SphereSpace.coe_val_northPole,
      EuclideanSpace.inner_single_right, one_mul] at hdist
    simp only [starRingEnd_apply, star_trivial] at hdist
    rwa [hdist] at h
  have hx_pos : 0 < (x.val : E) (Fin.last (n + 1)) := hcosR.trans_le hcos_le
  have hx_gn_le : ‖sphereGnomonicNorth x‖ ≤ Real.tan R := by
    rw [sphereGnomonicNorth_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    refine (sq_le_sq₀ (by positivity) htanR.le).mp ?_
    have hpyth : ‖WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (x.val : E) i.castSucc)‖ ^ 2 +
        ((x.val : E) (Fin.last (n + 1))) ^ 2 = 1 := by
      have h1 := x.norm_val; have h2 : ‖(x.val : E)‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at h2
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using h2
    rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow,
      show Real.sin R ^ 2 = 1 - Real.cos R ^ 2 by linarith [Real.sin_sq_add_cos_sq R]]
    have hsq_le := pow_le_pow_left₀ hcosR.le hcos_le 2
    field_simp [hx_pos.ne', hcosR.ne']; nlinarith
  obtain ⟨w, hwL, hweq⟩ := hsub (mem_closedBall_zero_iff.mpr hx_gn_le)
  have hx_h : 0 < ⟪(x.val : E), ((SphereSpace.northPole : SphereAmbient n).val : E)⟫ := by
    rw [SphereSpace.coe_val_northPole, EuclideanSpace.inner_single_right]; simpa using hx_pos
  have hw_h : 0 < ⟪(w.val : E), ((SphereSpace.northPole : SphereAmbient n).val : E)⟫ := hL_hemi hwL
  have hxw : x = w := by
    rw [← sphereGnomonicNorthInv_gnomonic hx_h, ← sphereGnomonicNorthInv_gnomonic hw_h, ← hweq]
  rwa [hxw]

private lemma subset_sphereGeodesicBall_of_gnomonic {n : ℕ} {R : ℝ}
    (hR0 : 0 < R) (hRlt : R < Real.pi / 2) {L : Set (SphereAmbient n)}
    (hL_hemi : L ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n))
    (hsub : sphereGnomonicNorth '' L ⊆ closedBall (0 : EuclideanAmbient n) (Real.tan R)) :
    L ⊆ sphereGeodesicBall SphereSpace.northPole R := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRlt⟩
  intro x hxL
  have hx_h := hL_hemi hxL
  have hx_eq := (sphereGnomonicNorthInv_gnomonic hx_h).symm
  set y := sphereGnomonicNorth x
  have hy : ‖y‖ ≤ Real.tan R := mem_closedBall_zero_iff.mp (hsub ⟨x, hxL, rfl⟩)
  rw [sphereGeodesicBall_def, mem_closedBall, hx_eq]
  have hlast : ((sphereGnomonicNorthInv (c := 1) y).val : E) (Fin.last (n + 1)) =
      (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ := by
    rw [coe_sphereGnomonicNorthInv]; simp [sphereEquatorialLift_def]
  have hcos_ge : Real.cos R ≤
      ((sphereGnomonicNorthInv (c := 1) y).val : E) (Fin.last (n + 1)) := by
    rw [hlast]; have hs : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [le_inv_comm₀ hcosR hs]; refine (sq_le_sq₀ hs.le (inv_nonneg.mpr hcosR.le)).mp ?_
    rw [Real.sq_sqrt (by positivity), inv_pow]
    have hy2 : ‖y‖ ^ 2 ≤ Real.tan R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    rw [Real.tan_eq_sin_div_cos, div_pow] at hy2
    have h1 : 1 + Real.sin R ^ 2 / Real.cos R ^ 2 = (Real.cos R ^ 2)⁻¹ := by
      field_simp [hcosR.ne']; linarith [Real.sin_sq_add_cos_sq R]
    linarith
  have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one
    (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole
  rw [Real.sqrt_one, one_mul, SphereSpace.coe_val_northPole,
    EuclideanSpace.inner_single_right, one_mul] at hdist
  simp only [starRingEnd_apply, star_trivial] at hdist
  have hle_pi : dist (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole ≤ Real.pi := by
    simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one
      (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole
  rw [← hdist] at hcos_ge
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨hR0.le, by linarith [Real.pi_pos]⟩
    ⟨dist_nonneg, hle_pi⟩).mp hcos_ge

private lemma sphereDual_antitone {n : ℕ} {A B : Set (SphereAmbient n)} (h : A ⊆ B) :
    sphereDual B ⊆ sphereDual A :=
  fun _ hy x hxA ↦ hy x (h hxA)

private lemma neg_sphereAmbient_isometry {n : ℕ} :
    ∃ U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)),
      ∀ x : SphereAmbient n, SphereSpace.ofLinearIsometryEquiv U x = -x := by
  refine ⟨LinearIsometryEquiv.neg ℝ, fun x ↦ ?_⟩
  apply SphereSpace.ext; apply Subtype.ext
  simp [SphereSpace.coe_val_ofLinearIsometryEquiv]

private lemma sphereAmbient_measure_top_ne_top (n : ℕ) (S : Set (SphereAmbient n)) :
    μHE[n + 1] S ≠ ⊤ := by
  have h := euclideanHausdorffMeasure_sphereSpace_eq (n := n + 1) (c := 1) zero_lt_one (n + 1) S
  rw [← h]
  have huniv : μHE[n + 1]
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / Real.sqrt 1))) <
      ⊤ := by
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / Real.sqrt 1)
    have hiso : Isometry ((↑) : Sph → EuclideanSpace ℝ (Fin (n + 2))) := isometry_subtype_coe
    have hS_eq : Sph = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by simp [Sph]
    rw [← hiso.euclideanHausdorffMeasure_image, Subtype.coe_image_univ, hS_eq]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1 :=
      finrank_euclideanSpace_fin
    rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdim]
    exact ENNReal.ofReal_lt_top
  exact ((measure_mono (subset_univ _)).trans_lt huniv).ne

private lemma normElemSymm_le_pow {n k : ℕ} (hk : k ≤ n) {κ : Fin n → ℝ} {M : ℝ}
    (hκ : ∀ i, 0 ≤ κ i ∧ κ i ≤ M) :
    normElemSymm k κ ≤ M ^ k := by
  rw [← normElemSymm_const (n := n) hk M,
    normElemSymm_def, normElemSymm_def,
    elemSymmCurv_def, elemSymmCurv_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ ↦ ?_) (Nat.cast_nonneg _)
  exact Finset.prod_le_prod₀ (fun i _ ↦ (hκ i).1) (fun i _ ↦ (hκ i).2)

private lemma mul_one_sub_lt_pi_div_four {c t : ℝ} (hc : 0 < c)
    (ht : max 0 (1 - Real.pi / (4 * c)) < t) : c * (1 - t) < Real.pi / 4 := by
  have h1 : 1 - t < Real.pi / (4 * c) :=
    sub_lt_comm.mp (lt_of_le_of_lt (le_max_right _ _) ht)
  calc c * (1 - t) < c * (Real.pi / (4 * c)) := mul_lt_mul_of_pos_left h1 hc
    _ = Real.pi / 4 := by field_simp [hc.ne']

private lemma sphereGeodesicBall_subset_openHemisphere {n : ℕ} {R : ℝ} (hR : 0 < R)
    (hRlt : R < Real.pi / 2) :
    sphereGeodesicBall (SphereSpace.northPole : SphereAmbient n) R ⊆
      sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n) := by
  have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRlt⟩
  intro x hx
  rw [sphereGeodesicBall_def, mem_closedBall] at hx
  have hcos_le : Real.cos R ≤ ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
      ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    have h := Real.strictAntiOn_cos.antitoneOn
      ⟨dist_nonneg, hx.trans (by linarith [Real.pi_pos])⟩ ⟨hR.le, by linarith [Real.pi_pos]⟩ hx
    have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x SphereSpace.northPole
    rw [Real.sqrt_one, one_mul] at hdist
    rwa [hdist] at h
  rw [sphereOpenHemisphere_def, mem_ofPred_eq]
  exact hcosR.trans_le hcos_le

private lemma sphereGnomonicNorth_geodesicBall_eq {n : ℕ} {R : ℝ} (hR : 0 < R)
    (hRlt : R < Real.pi / 2) :
    sphereGnomonicNorth ''
        sphereGeodesicBall (SphereSpace.northPole : SphereAmbient n) R =
      Metric.closedBall (0 : EuclideanAmbient n) (Real.tan R) := by
  let F := EuclideanSpace ℝ (Fin (n + 2))
  have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRlt⟩
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR hRlt
  have hpyth : ∀ x : SphereAmbient n,
      ‖WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (x.val : F) i.castSucc)‖ ^ 2 +
        ((x.val : F) (Fin.last (n + 1))) ^ 2 = 1 := fun x ↦ by
    have h1 := x.norm_val
    have h2 : ‖(x.val : F)‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at h2
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using h2
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    have hdx : dist x SphereSpace.northPole ≤ R := mem_closedBall.mp hx
    have hcos_le : Real.cos R ≤ (x.val : F) (Fin.last (n + 1)) := by
      have h := Real.strictAntiOn_cos.antitoneOn
        ⟨dist_nonneg, hdx.trans (by linarith [Real.pi_pos])⟩ ⟨hR.le, by linarith [Real.pi_pos]⟩ hdx
      have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x SphereSpace.northPole
      rw [Real.sqrt_one, one_mul, SphereSpace.coe_val_northPole,
        EuclideanSpace.inner_single_right, one_mul] at hdist
      simp only [starRingEnd_apply, star_trivial] at hdist
      rwa [hdist] at h
    have hx_pos : 0 < (x.val : F) (Fin.last (n + 1)) := hcosR.trans_le hcos_le
    rw [mem_closedBall_zero_iff, sphereGnomonicNorth_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    refine (sq_le_sq₀ (by positivity) htanR.le).mp ?_
    rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow,
      show Real.sin R ^ 2 = 1 - Real.cos R ^ 2 by linarith [Real.sin_sq_add_cos_sq R]]
    have hsq_le := pow_le_pow_left₀ hcosR.le hcos_le 2
    field_simp [hx_pos.ne', hcosR.ne']; nlinarith [hpyth x, hsq_le]
  · intro hy; rw [mem_closedBall_zero_iff] at hy
    refine ⟨sphereGnomonicNorthInv (c := 1) y, ?_, sphereGnomonicNorth_inv y⟩
    rw [sphereGeodesicBall_def, mem_closedBall]
    have hlast : ((sphereGnomonicNorthInv (c := 1) y).val : F) (Fin.last (n + 1)) =
        (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ := by
      rw [coe_sphereGnomonicNorthInv]; simp [sphereEquatorialLift_def]
    have hcos_ge : Real.cos R ≤
        ((sphereGnomonicNorthInv (c := 1) y).val : F) (Fin.last (n + 1)) := by
      rw [hlast]; have hs : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [le_inv_comm₀ hcosR hs]; refine (sq_le_sq₀ hs.le (inv_nonneg.mpr hcosR.le)).mp ?_
      rw [Real.sq_sqrt (by positivity), inv_pow]
      have hy2 : ‖y‖ ^ 2 ≤ Real.tan R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [Real.tan_eq_sin_div_cos, div_pow] at hy2
      have h1 : 1 + Real.sin R ^ 2 / Real.cos R ^ 2 = (Real.cos R ^ 2)⁻¹ := by
        field_simp [hcosR.ne']; linarith [Real.sin_sq_add_cos_sq R]
      linarith
    have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one
      (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole
    rw [Real.sqrt_one, one_mul, SphereSpace.coe_val_northPole,
      EuclideanSpace.inner_single_right, one_mul] at hdist
    simp only [starRingEnd_apply, star_trivial] at hdist
    have hle_pi : dist (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole ≤ Real.pi := by
      simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one
        (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole
    rw [← hdist] at hcos_ge
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨hR.le, by linarith [Real.pi_pos]⟩
      ⟨dist_nonneg, hle_pi⟩).mp hcos_ge

private lemma isOpen_sphereOpenHemisphere_northPole (n : ℕ) :
    IsOpen (sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) := by
  rw [sphereOpenHemisphere_def]
  exact isOpen_lt continuous_const ((continuous_sphereSpace_val (n + 1) 1).inner continuous_const)

private lemma isClosed_sphereDual {n : ℕ} (K : Set (SphereAmbient n)) :
    IsClosed (sphereDual K) := by
  have heq : sphereDual K = ⋂ x ∈ K, {y : SphereAmbient n |
      ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ ≤ 0} := by
    ext y; simp [mem_sphereDual_iff]
  rw [heq]
  exact isClosed_biInter fun _ _ ↦ isClosed_le
    (continuous_const.inner (continuous_sphereSpace_val (n + 1) 1)) continuous_const

private lemma continuousOn_sphereGnomonicNorth_hemi (n : ℕ) :
    ContinuousOn (sphereGnomonicNorth (n := n + 1) (c := 1))
      (sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) := by
  have hcont_last : Continuous (fun z : SphereAmbient n ↦
      (z.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :=
    (PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp (continuous_sphereSpace_val (n + 1) 1)
  intro x hx
  have hx_pos : (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) ≠ 0 := by
    have h := hx
    rw [sphereOpenHemisphere_def, mem_ofPred_eq, SphereSpace.coe_val_northPole,
      EuclideanSpace.inner_single_right] at h
    simp at h; exact h.ne'
  rw [show (sphereGnomonicNorth (n := n + 1) (c := 1)) = fun z ↦
      ((z.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))⁻¹ • projFirstS z.val from
    funext fun z ↦ sphereGnomonicNorth_def z]
  exact ((hcont_last.continuousAt.inv₀ hx_pos).smul
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin (n + 1) ↦
      (PiLp.continuous_apply 2 _ i.castSucc).comp
        (continuous_sphereSpace_val (n + 1) 1))).continuousAt).continuousWithinAt

private lemma sphereContraction_sandwich_and_area {n : ℕ} {K₁ : Set (SphereAmbient n)}
    (hK₁ : IsSphereStrictConvex K₁) (hK₁_conv : IsSphereConvex K₁)
    (hK₁_hemi : K₁ ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n))
    {x₀ : SphereAmbient n} (hx₀ : x₀ ∈ interior K₁) :
    let y₀ : EuclideanAmbient n := sphereGnomonicNorth x₀
    ∃ c₁ c₂ A : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ A ∧
      ∀ t ∈ Ico (0 : ℝ) 1,
        let K := sphereProjectiveContract (1 - t) y₀ '' K₁
        sphereGeodesicBall x₀ (c₁ * (1 - t)) ⊆ K ∧
          K ⊆ sphereGeodesicBall x₀ (c₂ * (1 - t)) ∧
          μHE[n] (frontier K) < ⊤ ∧
          sphereArea K ≤ A * (1 - t) ^ n := by
  intro y₀
  let H := sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)
  let Ω₁ : Set (EuclideanAmbient n) := sphereGnomonicNorth '' K₁
  have hgn_cont : ContinuousOn (sphereGnomonicNorth (n := n + 1) (c := 1)) H :=
    continuousOn_sphereGnomonicNorth_hemi n
  have hgn_inv_cont : Continuous (sphereGnomonicNorthInv (n := n + 1) (c := 1)) :=
    (lipschitzWith_sphereGnomonicNorthInv n).continuous
  have hK₁_body : IsSphereConvexBody K₁ := isSphereConvexBody_iff.mpr
    ⟨hK₁.1.1, hK₁_conv, ⟨x₀, hx₀⟩, ⟨SphereSpace.northPole, fun x hx ↦ hK₁_hemi hx⟩⟩
  have hhemi' : ∀ x ∈ K₁, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
      ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ :=
    fun x hx ↦ hK₁_hemi hx
  have hΩ₁_cpt : IsCompact Ω₁ := hK₁.1.1.image_of_continuousOn (hgn_cont.mono hK₁_hemi)
  have hΩ₁_conv : Convex ℝ Ω₁ := by
    let projCLM : EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] EuclideanAmbient n :=
      { toFun := projFirstS
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
    have himg : Ω₁ = projCLM '' (sphereGnomonic SphereSpace.northPole '' K₁) := by
      dsimp only [Ω₁]; rw [← image_comp]; refine image_congr fun x _ ↦ ?_
      rw [comp_apply, sphereGnomonicNorth_def, sphereGnomonic_def,
        SphereSpace.coe_val_northPole, EuclideanSpace.inner_single_right]
      simp only [conj_trivial, one_mul, map_smul]; rfl
    rw [himg]
    exact ((isSphereConvex_iff_convex_gnomonic hhemi').mp hK₁_conv).linear_image projCLM
  have hy₀_int : y₀ ∈ interior Ω₁ := by
    have hsub : sphereGnomonicNorthInv (c := 1) ⁻¹' interior K₁ ⊆ Ω₁ := fun y hy ↦
      ⟨sphereGnomonicNorthInv y, interior_subset hy, sphereGnomonicNorth_inv y⟩
    exact interior_maximal hsub (isOpen_interior.preimage hgn_inv_cont)
      (by simpa [y₀, sphereGnomonicNorthInv_gnomonic (hhemi' x₀ (interior_subset hx₀))] using hx₀)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy₀_int)
  let τ : EuclideanAmbient n ≃ᵢ EuclideanAmbient n := IsometryEquiv.vaddConst (-y₀)
  let Ω₀ : Set (EuclideanAmbient n) := τ '' Ω₁
  have hΩ₀_cpt : IsCompact Ω₀ := hΩ₁_cpt.image τ.continuous
  have hΩ₀_conv : Convex ℝ Ω₀ := by
    have heq : Ω₀ = (fun y ↦ -y₀ + y) '' Ω₁ := by
      ext z; simp [Ω₀, τ, vadd_eq_add, add_comm]
    rw [heq]; exact hΩ₁_conv.translate (-y₀)
  have h0_Ω₀ : (0 : EuclideanAmbient n) ∈ interior Ω₀ := by
    rw [show Ω₀ = τ.toHomeomorph '' Ω₁ from rfl, ← τ.toHomeomorph.image_interior]
    exact ⟨y₀, hy₀_int, by simp [τ]⟩
  obtain ⟨R₁, hΩ₀_R₁⟩ := hΩ₀_cpt.isBounded.subset_closedBall (0 : EuclideanAmbient n)
  have hΩ₁_R₁ : Ω₁ ⊆ closedBall y₀ R₁ := fun y hy ↦ by
    have h1 := hΩ₀_R₁ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_closedBall, dist_eq_norm]
    simpa [τ, vadd_eq_add, add_comm, sub_eq_add_neg] using h1
  have hm₀_pos : 0 < (x₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := by
    have h := hhemi' x₀ (interior_subset hx₀)
    rw [SphereSpace.coe_val_northPole, EuclideanSpace.inner_single_right] at h
    simpa using h
  let δ₀ : ℝ := ((x₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hm₀_pos
  have hball_δ₀_m : ∀ x ∈ closedBall x₀ δ₀,
      δ₀ ≤ (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := fun x hx ↦ by
    have hch := SphereSpace.norm_sub_val_eq_two_mul_sin x x₀
    rw [SphereSpace.scale_of_pos zero_lt_one, Real.sqrt_one, one_mul] at hch
    have hsin : ‖(x.val : EuclideanSpace ℝ (Fin (n + 2))) -
        (x₀.val : EuclideanSpace ℝ (Fin (n + 2)))‖ ≤ dist x x₀ := by
      rw [hch]; linarith [Real.sin_le (div_nonneg dist_nonneg zero_le_two : 0 ≤ dist x x₀ / 2)]
    have hcomp : |(x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) -
        (x₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))| ≤
        ‖(x.val : EuclideanSpace ℝ (Fin (n + 2))) -
          (x₀.val : EuclideanSpace ℝ (Fin (n + 2)))‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
        ((x.val : EuclideanSpace ℝ (Fin (n + 2))) - (x₀.val : EuclideanSpace ℝ (Fin (n + 2))))
        (Fin.last (n + 1))
    have hdiff := (hcomp.trans hsin).trans (mem_closedBall.mp hx)
    dsimp only [δ₀] at *
    linarith [(abs_le.mp hdiff).1]
  obtain ⟨L, hL_ne, hL_lip⟩ := sphereGnomonicNorth_lipschitzOn (S := closedBall x₀ δ₀) hδ₀_pos
    hball_δ₀_m
  have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL_ne)
  let c₁ : ℝ := min δ₀ (r₀ / (L : ℝ))
  let c₂ : ℝ := max c₁ (Real.pi * R₁)
  have hc₁_pos : 0 < c₁ := lt_min hδ₀_pos (div_pos hr₀ hL_pos)
  have hc₁_c₂ : c₁ ≤ c₂ := le_max_left _ _
  have hfr_Ω₁_fin : μHE[n] (frontier Ω₁) < ⊤ := by
    obtain ⟨C₀, hC₀⟩ := Convex.lipschitzWith_radialBoundaryMap hΩ₀_cpt hΩ₀_conv h0_Ω₀
    have hfr₀_eq : frontier Ω₀ = range (Convex.radialBoundaryMap Ω₀) :=
      (Convex.range_radialBoundaryMap hΩ₀_cpt hΩ₀_conv h0_Ω₀).symm
    have hsph_fin : μHE[n] (univ : Set (Metric.sphere (0 : EuclideanAmbient n) 1)) < ⊤ := by
      have hiso : Isometry ((↑) : Metric.sphere (0 : EuclideanAmbient n) 1 → EuclideanAmbient n) :=
        isometry_subtype_coe
      rw [← hiso.euclideanHausdorffMeasure_image, Subtype.coe_image_univ]
      have hdim : Module.finrank ℝ (EuclideanAmbient n) = n + 1 := finrank_euclideanSpace_fin
      rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdim]
      exact ENNReal.ofReal_lt_top
    have hfr₀_fin : μHE[n] (frontier Ω₀) < ⊤ := by
      rw [hfr₀_eq, ← image_univ]
      exact (hC₀.lipschitzOnWith.euclideanHausdorffMeasure_image_le n).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hsph_fin)
    have hfr_t : frontier Ω₀ = τ '' frontier Ω₁ := (τ.toHomeomorph.image_frontier Ω₁).symm
    rwa [hfr_t, τ.isometry.euclideanHausdorffMeasure_image] at hfr₀_fin
  let A₁ : ℝ := (μHE[n] (frontier Ω₁)).toReal
  have hA₁_nn : 0 ≤ A₁ := ENNReal.toReal_nonneg
  let A : ℝ := Real.pi ^ n * A₁
  have hA_nn : 0 ≤ A := by positivity
  refine ⟨c₁, c₂, A, hc₁_pos, hc₁_c₂, hA_nn, fun t ht ↦ ?_⟩
  let s : ℝ := 1 - t
  have hs_pos : 0 < s := sub_pos.mpr ht.2
  have hs_le1 : s ≤ 1 := sub_le_self 1 ht.1
  let K : Set (SphereAmbient n) := sphereProjectiveContract s y₀ '' K₁
  let Ts : EuclideanAmbient n → EuclideanAmbient n := fun y ↦ y₀ + s • (y - y₀)
  have hΩ_eq : sphereGnomonicNorth '' K = Ts '' Ω₁ := by
    ext z; constructor
    · rintro ⟨_, ⟨x, hxK₁, rfl⟩, rfl⟩
      refine ⟨sphereGnomonicNorth x, ⟨x, hxK₁, rfl⟩, ?_⟩
      rw [sphereGnomonicNorth_sphereProjectiveContract s y₀ (hK₁_hemi hxK₁)]
      dsimp only [Ts, s]; module
    · rintro ⟨_, ⟨x, hxK₁, rfl⟩, rfl⟩
      refine ⟨sphereProjectiveContract s y₀ x, ⟨x, hxK₁, rfl⟩, ?_⟩
      rw [sphereGnomonicNorth_sphereProjectiveContract s y₀ (hK₁_hemi hxK₁)]
      dsimp only [Ts, s]; module
  have hK_hemi : K ⊆ H := by
    rintro _ ⟨x, hxK₁, rfl⟩; exact sphereProjectiveContract_mem_hemisphere s y₀ (hK₁_hemi hxK₁)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [sphereGeodesicBall_def, mem_closedBall] at hx
    have hdx_le : dist x x₀ ≤ δ₀ := hx.trans
      ((mul_le_of_le_one_right hc₁_pos.le hs_le1).trans (min_le_left _ _))
    have hx_last := hball_δ₀_m x (mem_closedBall.mpr hdx_le)
    have hx_hemi : x ∈ H := by
      change x ∈ sphereOpenHemisphere SphereSpace.northPole
      rw [sphereOpenHemisphere_def, mem_ofPred_eq, SphereSpace.coe_val_northPole,
        EuclideanSpace.inner_single_right]
      simpa using hδ₀_pos.trans_le hx_last
    have hgn_dist : dist (sphereGnomonicNorth x) y₀ ≤ s * r₀ := by
      have hl := hL_lip.dist_le_mul x (mem_closedBall.mpr hdx_le) x₀
        (mem_closedBall_self hδ₀_pos.le)
      calc dist (sphereGnomonicNorth x) y₀ ≤ (L : ℝ) * dist x x₀ := hl
        _ ≤ (L : ℝ) * (c₁ * s) := mul_le_mul_of_nonneg_left hx (NNReal.coe_nonneg L)
        _ ≤ (L : ℝ) * ((r₀ / (L : ℝ)) * s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hs_pos.le)
              (NNReal.coe_nonneg L)
        _ = s * r₀ := by field_simp [hL_pos.ne']
    have hw_mem : y₀ + s⁻¹ • (sphereGnomonicNorth x - y₀) ∈ Ω₁ := hr₀_sub (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      rw [dist_eq_norm] at hgn_dist
      exact (inv_mul_le_iff₀ hs_pos).mpr hgn_dist)
    have hmem_Ts : sphereGnomonicNorth x ∈ Ts '' Ω₁ := ⟨_, hw_mem, by
      dsimp only [Ts]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul,
        add_sub_cancel]⟩
    rw [← hΩ_eq] at hmem_Ts
    rcases hmem_Ts with ⟨w, hwK, hweq⟩
    have hx_eq_w : x = w := by
      have hx_in : 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
          ((SphereSpace.northPole : SphereAmbient n).val :
            EuclideanSpace ℝ (Fin (n + 2)))⟫ := hx_hemi
      have hw_in : 0 < ⟪(w.val : EuclideanSpace ℝ (Fin (n + 2))),
          ((SphereSpace.northPole : SphereAmbient n).val :
            EuclideanSpace ℝ (Fin (n + 2)))⟫ := hK_hemi hwK
      rw [← sphereGnomonicNorthInv_gnomonic hx_in, ← sphereGnomonicNorthInv_gnomonic hw_in, hweq]
    rwa [hx_eq_w]
  · intro x hxK
    rw [sphereGeodesicBall_def, mem_closedBall]
    have hx_hemi := hK_hemi hxK
    have hx_in : 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        ((SphereSpace.northPole : SphereAmbient n).val :
          EuclideanSpace ℝ (Fin (n + 2)))⟫ := hx_hemi
    have hx₀_in : 0 < ⟪(x₀.val : EuclideanSpace ℝ (Fin (n + 2))),
        ((SphereSpace.northPole : SphereAmbient n).val :
          EuclideanSpace ℝ (Fin (n + 2)))⟫ := hhemi' x₀ (interior_subset hx₀)
    have hgn_mem : sphereGnomonicNorth x ∈ Ts '' Ω₁ := hΩ_eq ▸ ⟨x, hxK, rfl⟩
    rcases hgn_mem with ⟨w, hwΩ₁, hweq⟩
    have hw_norm : dist w y₀ ≤ R₁ := mem_closedBall.mp (hΩ₁_R₁ hwΩ₁)
    have hgn_dist : dist (sphereGnomonicNorth x) y₀ ≤ R₁ * s := by
      rw [← hweq, dist_eq_norm]
      dsimp only [Ts]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, ← dist_eq_norm]
      nlinarith
    have hinv := (lipschitzWith_sphereGnomonicNorthInv n).dist_le_mul (sphereGnomonicNorth x) y₀
    rw [sphereGnomonicNorthInv_gnomonic hx_in, sphereGnomonicNorthInv_gnomonic hx₀_in] at hinv
    calc dist x x₀ ≤ Real.pi * dist (sphereGnomonicNorth x) y₀ := hinv
      _ ≤ Real.pi * (R₁ * s) := mul_le_mul_of_nonneg_left hgn_dist Real.pi_pos.le
      _ = (Real.pi * R₁) * s := by ring
      _ ≤ c₂ * s := mul_le_mul_of_nonneg_right (le_max_right _ _) hs_pos.le
  · have hfrK_sub : frontier K ⊆ (sphereGnomonicNorthInv (n := n + 1) (c := 1) ∘ Ts) ''
        frontier Ω₁ := by
      have hfrK_eq := frontier_image_sphereProjectiveContract hs_pos.ne' y₀ hK₁.1.1 hK₁_hemi
      intro q hq
      rw [hfrK_eq] at hq
      rcases hq with ⟨p, hp, rfl⟩
      have hpK₁ : p ∈ K₁ := hK₁.1.1.isClosed.closure_eq ▸ hp.1
      have hgn_p_fr : sphereGnomonicNorth p ∈ frontier Ω₁ := by
        refine ⟨hΩ₁_cpt.isClosed.closure_eq.symm ▸ ⟨p, hpK₁, rfl⟩, fun hp_int ↦ hp.2 ?_⟩
        have hsub : H ∩ sphereGnomonicNorth ⁻¹' interior Ω₁ ⊆ K₁ := fun z hz ↦ by
          rcases interior_subset hz.2 with ⟨w, hw, hweq⟩
          have hz_in : 0 < ⟪(z.val : EuclideanSpace ℝ (Fin (n + 2))),
              ((SphereSpace.northPole : SphereAmbient n).val :
                EuclideanSpace ℝ (Fin (n + 2)))⟫ := hz.1
          have hw_in : 0 < ⟪(w.val : EuclideanSpace ℝ (Fin (n + 2))),
              ((SphereSpace.northPole : SphereAmbient n).val :
                EuclideanSpace ℝ (Fin (n + 2)))⟫ := hK₁_hemi hw
          rwa [← sphereGnomonicNorthInv_gnomonic hz_in, ← hweq,
            sphereGnomonicNorthInv_gnomonic hw_in]
        exact interior_maximal hsub
          (hgn_cont.isOpen_inter_preimage (isOpen_sphereOpenHemisphere_northPole n) isOpen_interior)
          ⟨hK₁_hemi hpK₁, hp_int⟩
      refine ⟨sphereGnomonicNorth p, hgn_p_fr, ?_⟩
      have hsp_in : 0 < ⟪((sphereProjectiveContract s y₀ p).val :
          EuclideanSpace ℝ (Fin (n + 2))),
          ((SphereSpace.northPole : SphereAmbient n).val :
            EuclideanSpace ℝ (Fin (n + 2)))⟫ :=
        sphereProjectiveContract_mem_hemisphere s y₀ (hK₁_hemi hpK₁)
      rw [comp_apply, ← sphereGnomonicNorthInv_gnomonic hsp_in,
        sphereGnomonicNorth_sphereProjectiveContract s y₀ (hK₁_hemi hpK₁)]
      congr 1; dsimp only [Ts, s]; module
    let sNN : ℝ≥0 := ⟨s, hs_pos.le⟩
    let piNN : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩
    have hTs_lip : LipschitzWith sNN Ts :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        dsimp only [Ts]
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
          sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
        rfl
    have hcomp_lip : LipschitzWith (piNN * sNN)
        (sphereGnomonicNorthInv (n := n + 1) (c := 1) ∘ Ts) :=
      (lipschitzWith_sphereGnomonicNorthInv n).comp hTs_lip
    have hle := (measure_mono hfrK_sub).trans
      (hcomp_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le n)
    have hfin_rhs : ((↑(piNN * sNN) : ℝ≥0∞) ^ n * μHE[n] (frontier Ω₁)) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hfr_Ω₁_fin
    refine ⟨hle.trans_lt hfin_rhs, ?_⟩
    have htr := ENNReal.toReal_mono hfin_rhs.ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_mul] at htr
    change sphereArea K ≤ (Real.pi * s) ^ n * A₁ at htr
    rwa [mul_pow, mul_assoc, mul_comm (s ^ n) A₁, ← mul_assoc] at htr

private lemma tendsto_sphereProjectiveContract_dual_area {n : ℕ} (hn : 1 ≤ n)
    {K₁ : Set (SphereAmbient n)} (y₀ : EuclideanAmbient n) {x₀ : SphereAmbient n}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hsw : ∀ t ∈ Ico (0 : ℝ) 1,
      let K := sphereProjectiveContract (1 - t) y₀ '' K₁
      sphereGeodesicBall x₀ (c₁ * (1 - t)) ⊆ K ∧ K ⊆ sphereGeodesicBall x₀ (c₂ * (1 - t))) :
    Tendsto (fun t ↦ sphereArea (sphereDual (sphereProjectiveContract (1 - t) y₀ '' K₁)))
      (𝓝[<] 1) (𝓝 (unitSphereArea n)) := by
  let K : ℝ → Set (SphereAmbient n) := fun t ↦ sphereProjectiveContract (1 - t) y₀ '' K₁
  obtain ⟨U₀, hU₀⟩ := exists_sphereLinearIsometryEquiv_northPole (-x₀)
  let f₀ : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U₀.symm
  have hf₀_nx₀ : f₀ (-x₀) = SphereSpace.northPole := by
    apply SphereSpace.ext; apply Subtype.ext
    rw [SphereSpace.coe_val_ofLinearIsometryEquiv, ← hU₀, U₀.symm_apply_apply]
  let L : ℝ → Set (SphereAmbient n) := fun t ↦ f₀ '' sphereDual (K t)
  have harea_eq : ∀ t, sphereArea (sphereDual (K t)) = sphereArea (L t) := fun t ↦ by
    have hfr : frontier (L t) = f₀ '' frontier (sphereDual (K t)) :=
      (f₀.toHomeomorph.image_frontier (sphereDual (K t))).symm
    rw [sphereArea_def, sphereArea_def, hfr, f₀.isometry.euclideanHausdorffMeasure_image]
  let t₁ : ℝ := max 0 (1 - Real.pi / (4 * c₂))
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have ht₁_lt : t₁ < 1 :=
    max_lt zero_lt_one (by linarith [div_pos Real.pi_pos (by positivity : 0 < 4 * c₂)])
  have hev_Ioo : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo t₁ 1 := Ioo_mem_nhdsLT ht₁_lt
  let g_lo : ℝ → ℝ := fun t ↦ unitSphereArea n *
    Real.sin (Real.pi / 2 - c₂ * (1 - t)) ^ n
  let g_hi : ℝ → ℝ := fun t ↦ unitSphereArea n *
    Real.sqrt (1 + Real.tan (Real.pi / 2 - c₁ * (1 - t)) ^ 4 /
      Real.tan (Real.pi / 2 - c₂ * (1 - t)) ^ 6)
  have hg_lo_tend : Tendsto g_lo (𝓝[<] (1 : ℝ)) (𝓝 (unitSphereArea n)) := by
    have hc : Continuous g_lo := by dsimp [g_lo]; fun_prop
    have h1 : g_lo 1 = unitSphereArea n := by
      simp [g_lo, Real.sin_pi_div_two]
    exact h1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg_hi_tend : Tendsto g_hi (𝓝[<] (1 : ℝ)) (𝓝 (unitSphereArea n)) := by
    let eps : ℝ → ℝ := fun t ↦ Real.tan (Real.pi / 2 - c₁ * (1 - t)) ^ 4 /
      Real.tan (Real.pi / 2 - c₂ * (1 - t)) ^ 6
    have heps_nonneg : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 ≤ eps t := by
      filter_upwards [hev_Ioo] with t ht
      have hs : 0 < 1 - t := sub_pos.mpr ht.2
      have hcs₂ : c₂ * (1 - t) < Real.pi / 4 := mul_one_sub_lt_pi_div_four hc₂ ht.1
      have hr_lo : 0 < Real.pi / 2 - c₂ * (1 - t) ∧ Real.pi / 2 - c₂ * (1 - t) < Real.pi / 2 :=
        ⟨by linarith [Real.pi_pos], by linarith [mul_pos hc₂ hs]⟩
      have hr_hi : 0 < Real.pi / 2 - c₁ * (1 - t) ∧ Real.pi / 2 - c₁ * (1 - t) < Real.pi / 2 :=
        ⟨by linarith [Real.pi_pos, mul_le_mul_of_nonneg_right hc₁₂ hs.le],
          by linarith [mul_pos hc₁ hs]⟩
      exact div_nonneg (pow_nonneg (Real.tan_pos_of_pos_of_lt_pi_div_two hr_hi.1 hr_hi.2).le 4)
        (pow_nonneg (Real.tan_pos_of_pos_of_lt_pi_div_two hr_lo.1 hr_lo.2).le 6)
    have heps_le : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        eps t ≤ (4 * Real.pi ^ 4 * c₂ ^ 6 / c₁ ^ 4) * (1 - t) ^ 2 := by
      filter_upwards [hev_Ioo] with t ht
      have hs : 0 < 1 - t := sub_pos.mpr ht.2
      have hcs₂ : c₂ * (1 - t) < Real.pi / 4 := mul_one_sub_lt_pi_div_four hc₂ ht.1
      have hcs₁_pos : 0 < c₁ * (1 - t) := mul_pos hc₁ hs
      have hcs₂_pos : 0 < c₂ * (1 - t) := mul_pos hc₂ hs
      have hcs₁_lt : c₁ * (1 - t) < Real.pi / 2 :=
        (mul_le_mul_of_nonneg_right hc₁₂ hs.le).trans_lt (hcs₂.trans (by linarith [Real.pi_pos]))
      have hsin₁ : (2 / Real.pi) * (c₁ * (1 - t)) ≤ Real.sin (c₁ * (1 - t)) :=
        Real.mul_le_sin hcs₁_pos.le hcs₁_lt.le
      have htan_hi : Real.tan (Real.pi / 2 - c₁ * (1 - t)) ≤ Real.pi / (2 * c₁ * (1 - t)) := by
        rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
        have hsin₁_pos : 0 < Real.sin (c₁ * (1 - t)) :=
          Real.sin_pos_of_pos_of_lt_pi hcs₁_pos (hcs₁_lt.trans (by linarith [Real.pi_pos]))
        calc Real.cos (c₁ * (1 - t)) / Real.sin (c₁ * (1 - t))
            ≤ 1 / Real.sin (c₁ * (1 - t)) :=
              div_le_div_of_nonneg_right (Real.cos_le_one _) hsin₁_pos.le
          _ ≤ 1 / ((2 / Real.pi) * (c₁ * (1 - t))) :=
              one_div_le_one_div_of_le (by positivity) hsin₁
          _ = Real.pi / (2 * c₁ * (1 - t)) := by field_simp [Real.pi_pos.ne', hc₁.ne', hs.ne']
      have hcos₂ : 1 / 2 ≤ Real.cos (c₂ * (1 - t)) := by
        have hle3 : c₂ * (1 - t) ≤ Real.pi / 3 := by linarith [hcs₂, Real.pi_pos]
        have h := Real.strictAntiOn_cos.antitoneOn
          ⟨hcs₂_pos.le, hle3.trans (by linarith [Real.pi_pos])⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hle3
        rwa [Real.cos_pi_div_three] at h
      have hsin₂_le : Real.sin (c₂ * (1 - t)) ≤ c₂ * (1 - t) := Real.sin_le hcs₂_pos.le
      have hsin₂_pos : 0 < Real.sin (c₂ * (1 - t)) :=
        Real.sin_pos_of_pos_of_lt_pi hcs₂_pos (hcs₂.trans (by linarith [Real.pi_pos]))
      have htan_lo : (1 / (2 * c₂ * (1 - t))) ≤ Real.tan (Real.pi / 2 - c₂ * (1 - t)) := by
        rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
        calc 1 / (2 * c₂ * (1 - t)) = (1 / 2) / (c₂ * (1 - t)) := by
              field_simp [hc₂.ne', hs.ne']
          _ ≤ Real.cos (c₂ * (1 - t)) / (c₂ * (1 - t)) :=
              div_le_div_of_nonneg_right hcos₂ hcs₂_pos.le
          _ ≤ Real.cos (c₂ * (1 - t)) / Real.sin (c₂ * (1 - t)) :=
              div_le_div_of_nonneg_left (by linarith) hsin₂_pos hsin₂_le
      have htan_hi_nn : 0 ≤ Real.tan (Real.pi / 2 - c₁ * (1 - t)) :=
        (Real.tan_pos_of_pos_of_lt_pi_div_two
          (by linarith [Real.pi_pos, hcs₁_lt]) (by linarith [hcs₁_pos])).le
      have hp4 : Real.tan (Real.pi / 2 - c₁ * (1 - t)) ^ 4 ≤
          (Real.pi / (2 * c₁ * (1 - t))) ^ 4 := pow_le_pow_left₀ htan_hi_nn htan_hi 4
      have hp6 : (1 / (2 * c₂ * (1 - t))) ^ 6 ≤
          Real.tan (Real.pi / 2 - c₂ * (1 - t)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) htan_lo 6
      calc eps t ≤ (Real.pi / (2 * c₁ * (1 - t))) ^ 4 / (1 / (2 * c₂ * (1 - t))) ^ 6 :=
            div_le_div₀ (by positivity) hp4 (by positivity) hp6
        _ = (4 * Real.pi ^ 4 * c₂ ^ 6 / c₁ ^ 4) * (1 - t) ^ 2 := by
            field_simp [hc₁.ne', hc₂.ne', hs.ne']; ring
    have heps_tend : Tendsto eps (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := tendsto_const_nhds
      have hsq_tend : Tendsto (fun t : ℝ ↦ (4 * Real.pi ^ 4 * c₂ ^ 6 / c₁ ^ 4) * (1 - t) ^ 2)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ (4 * Real.pi ^ 4 * c₂ ^ 6 / c₁ ^ 4) * (1 - t) ^ 2) := by
          fun_prop
        have h1 : (4 * Real.pi ^ 4 * c₂ ^ 6 / c₁ ^ 4) * (1 - (1 : ℝ)) ^ 2 = 0 := by simp
        exact h1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hsq_tend heps_nonneg heps_le
    have hsqrt_tend : Tendsto (fun t ↦ Real.sqrt (1 + eps t)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add heps_tend)
    simpa [g_hi, eps] using hsqrt_tend.const_mul (unitSphereArea n)
  have hboth : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      g_lo t ≤ sphereArea (sphereDual (K t)) ∧ sphereArea (sphereDual (K t)) ≤ g_hi t := by
    filter_upwards [hev_Ioo] with t ht
    rw [harea_eq t]
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans ht.1.le, ht.2⟩
    have hs : 0 < 1 - t := sub_pos.mpr ht.2
    have hcs₂ : c₂ * (1 - t) < Real.pi / 4 := mul_one_sub_lt_pi_div_four hc₂ ht.1
    have hcs₁_pos : 0 < c₁ * (1 - t) := mul_pos hc₁ hs
    have hcs₂_pos : 0 < c₂ * (1 - t) := mul_pos hc₂ hs
    have hcs₁_lt : c₁ * (1 - t) < Real.pi / 2 :=
      (mul_le_mul_of_nonneg_right hc₁₂ hs.le).trans_lt (hcs₂.trans (by linarith [Real.pi_pos]))
    have hcs₂_lt : c₂ * (1 - t) < Real.pi / 2 := hcs₂.trans (by linarith [Real.pi_pos])
    let r_lo : ℝ := Real.pi / 2 - c₂ * (1 - t)
    let r_hi : ℝ := Real.pi / 2 - c₁ * (1 - t)
    have hr_lo_pos : 0 < r_lo := by dsimp [r_lo]; linarith
    have hr_lo_lt : r_lo < Real.pi / 2 := by dsimp [r_lo]; linarith
    have hr_hi_pos : 0 < r_hi := by dsimp [r_hi]; linarith
    have hr_hi_lt : r_hi < Real.pi / 2 := by dsimp [r_hi]; linarith
    obtain ⟨hsw₁, hsw₂⟩ := hsw t ht_Ico
    have hdual_sw1 : sphereGeodesicBall (-x₀) r_lo ⊆ sphereDual (K t) := by
      rw [← sphereDual_geodesicBall x₀ hcs₂_pos hcs₂_lt]; exact sphereDual_antitone hsw₂
    have hdual_sw2 : sphereDual (K t) ⊆ sphereGeodesicBall (-x₀) r_hi := by
      rw [← sphereDual_geodesicBall x₀ hcs₁_pos hcs₁_lt]; exact sphereDual_antitone hsw₁
    have hLt_sw1 : sphereGeodesicBall SphereSpace.northPole r_lo ⊆ L t := by
      have himg : f₀ '' sphereGeodesicBall (-x₀) r_lo =
          sphereGeodesicBall SphereSpace.northPole r_lo := by
        rw [sphereGeodesicBall_def, sphereGeodesicBall_def, f₀.image_closedBall, hf₀_nx₀]
      rw [← himg]; exact image_mono hdual_sw1
    have hLt_sw2 : L t ⊆ sphereGeodesicBall SphereSpace.northPole r_hi := by
      have himg : f₀ '' sphereGeodesicBall (-x₀) r_hi =
          sphereGeodesicBall SphereSpace.northPole r_hi := by
        rw [sphereGeodesicBall_def, sphereGeodesicBall_def, f₀.image_closedBall, hf₀_nx₀]
      rw [← himg]; exact image_mono hdual_sw2
    have hLt_hemi : L t ⊆ sphereOpenHemisphere SphereSpace.northPole :=
      hLt_sw2.trans (sphereGeodesicBall_subset_openHemisphere hr_hi_pos hr_hi_lt)
    have hLt_cpt : IsCompact (L t) :=
      ((isClosed_sphereDual (K t)).isCompact).image f₀.continuous
    have hLt_conv : IsSphereConvex (L t) :=
      isSphereConvex_of_hemisphere_dual_hemisphere hLt_hemi
        (sphereDual_image_linearIsometry U₀.symm (K t)).symm
    have hLt_int : (SphereSpace.northPole : SphereAmbient n) ∈ interior (L t) :=
      interior_maximal (ball_subset_closedBall.trans hLt_sw1) isOpen_ball
        (mem_ball_self hr_lo_pos)
    have hLt_body : IsSphereConvexBody (L t) :=
      isSphereConvexBody_iff.mpr
        ⟨hLt_cpt, hLt_conv, ⟨SphereSpace.northPole, hLt_int⟩,
          ⟨SphereSpace.northPole, fun x hx ↦ hLt_hemi hx⟩⟩
    have hLt_hemi' : ∀ x ∈ L t, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ :=
      fun x hx ↦ hLt_hemi hx
    have harea_int := euclideanHausdorffMeasure_frontier_sphere_eq_integral_radial
      (by omega : 2 ≤ n + 1) zero_lt_one hLt_body hLt_int hLt_hemi'
    rw [Nat.add_sub_cancel, ← sphereArea_def] at harea_int
    have harea_pos : 0 < sphereArea (L t) :=
      sphereArea_pos_of_hemisphere hn hLt_cpt hLt_conv ⟨SphereSpace.northPole, hLt_int⟩ hLt_hemi
    let φ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ := fun u ↦
      curvatureSine 1 (sphereRadialFun 1 (L t) u) ^ n / sphereRadialCosAngle 1 (L t) u
    have hint_φ : Integrable φ (volume : Measure (EuclideanAmbient n)).toSphere := by
      by_contra hnot
      have h0 : ∫ u, φ u ∂(volume : Measure (EuclideanAmbient n)).toSphere = 0 :=
        MeasureTheory.integral_undef hnot
      rw [harea_int] at harea_pos
      exact harea_pos.ne' h0
    let K't := sphereGnomonicNorth '' L t
    let r'_s := Real.tan r_lo
    let R'_s := Real.tan r_hi
    have hr'_pos : 0 < r'_s := Real.tan_pos_of_pos_of_lt_pi_div_two hr_lo_pos hr_lo_lt
    have hsub_lo : closedBall (0 : EuclideanAmbient n) r'_s ⊆ K't := by
      rw [← sphereGnomonicNorth_geodesicBall_eq hr_lo_pos hr_lo_lt]
      exact image_mono hLt_sw1
    have hsub_hi : K't ⊆ closedBall (0 : EuclideanAmbient n) R'_s := by
      rw [← sphereGnomonicNorth_geodesicBall_eq hr_hi_pos hr_hi_lt]
      exact image_mono hLt_sw2
    have hfin_m : IsFiniteMeasure (volume : Measure (EuclideanAmbient n)).toSphere := by
      refine ⟨?_⟩
      have heq := toSphere_volume_univ_toReal n
      by_contra htop
      rw [top_le_iff.mp (not_lt.mp htop)] at heq
      simp at heq
      exact (TauCeti.roundSphereVolume_pos n).ne' heq.symm
    refine ⟨?_, ?_⟩
    · have hφ_ge : ∀ u : Metric.sphere (0 : EuclideanAmbient n) 1,
          Real.sin r_lo ^ n ≤ φ u := fun u ↦ by
        have hρ := sphereRadialFun_pos_and_lt zero_lt_one hLt_body hLt_int hLt_hemi' u
        have hr_le : r_lo ≤ sphereRadialFun 1 (L t) u := by
          have hmem_b : r'_s • (u : EuclideanAmbient n) ∈
              closedBall (0 : EuclideanAmbient n) r'_s := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr'_pos.le,
              norm_eq_of_mem_sphere u, mul_one]
          have hrad_ge : r'_s ≤ Convex.radialFun K't (u : EuclideanAmbient n) :=
            le_csSup (Convex.bddAbove_radialSet (hLt_cpt.image_of_continuousOn
              (continuousOn_sphereGnomonicNorth_hemi n |>.mono hLt_hemi)) (fun h0 ↦ by
              have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1)) ⟨hr'_pos.le, hsub_lo hmem_b⟩
          rw [sphereRadialFun_def, Real.sqrt_one, div_one]
          calc r_lo = Real.arctan (Real.tan r_lo) :=
                (Real.arctan_tan (by linarith [Real.pi_pos]) hr_lo_lt).symm
            _ ≤ Real.arctan (Convex.radialFun K't (u : EuclideanAmbient n)) :=
                Real.arctan_strictMono.monotone hrad_ge
        have hsin_le : Real.sin r_lo ≤ curvatureSine 1 (sphereRadialFun 1 (L t) u) := by
          rw [curvatureSine_of_pos zero_lt_one, Real.sqrt_one, one_mul, div_one]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], hr_lo_lt.le⟩
            ⟨by linarith [Real.pi_pos, hρ.1], by rw [Real.sqrt_one, mul_one] at hρ; exact hρ.2.le⟩
            hr_le
        have hcos := sphereRadialCosAngle_pos_and_le_one hLt_body hLt_int hLt_hemi' u
        calc Real.sin r_lo ^ n ≤ curvatureSine 1 (sphereRadialFun 1 (L t) u) ^ n :=
              pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hr_lo_pos.le
                (by linarith [Real.pi_pos])) hsin_le n
          _ = curvatureSine 1 (sphereRadialFun 1 (L t) u) ^ n / 1 := (div_one _).symm
          _ ≤ φ u := div_le_div_of_nonneg_left
              (pow_nonneg ((Real.sin_nonneg_of_nonneg_of_le_pi hr_lo_pos.le
                (by linarith [Real.pi_pos])).trans hsin_le) n) hcos.1 hcos.2
      have hint_mono := integral_mono (integrable_const (Real.sin r_lo ^ n)) hint_φ hφ_ge
      rw [integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal,
        roundSphereVolume_eq_unitSphereArea] at hint_mono
      linarith [harea_int]
    · obtain ⟨hK't_cpt, hK't_conv, _⟩ :=
        isCompact_convex_zero_mem_interior_sphereGnomonicNorth hLt_body hLt_int hLt_hemi'
      let eps : ℝ := R'_s ^ 4 / r'_s ^ 6
      have heps_nn : 0 ≤ eps := by positivity
      have hφ_le : ∀ u : Metric.sphere (0 : EuclideanAmbient n) 1,
          φ u ≤ Real.sqrt (1 + eps) := fun u ↦ by
        have hρ := sphereRadialFun_pos_and_lt zero_lt_one hLt_body hLt_int hLt_hemi' u
        have hsin_le1 : curvatureSine 1 (sphereRadialFun 1 (L t) u) ^ n ≤ 1 := by
          rw [curvatureSine_of_pos zero_lt_one, Real.sqrt_one, one_mul, div_one]
          have hsn_nn : 0 ≤ Real.sin (sphereRadialFun 1 (L t) u) := by
            rw [Real.sqrt_one, mul_one] at hρ
            exact Real.sin_nonneg_of_nonneg_of_le_pi hρ.1.le
              (hρ.2.le.trans (by linarith [Real.pi_pos]))
          exact pow_le_one₀ hsn_nn (Real.sin_le_one _)
        have hcos_ge : 1 / Real.sqrt (1 + eps) ≤ sphereRadialCosAngle 1 (L t) u := by
          have hs_ge1 : 1 ≤ Real.sqrt (1 + eps) := Real.one_le_sqrt.mpr (by linarith)
          by_cases hd : DifferentiableAt ℝ (Convex.radialExt K't) (u : EuclideanAmbient n)
          · rw [sphereRadialCosAngle_of_differentiableAt hd]
            set τ := Convex.radialFun K't (u : EuclideanAmbient n)
            set gn := ‖fderiv ℝ (Convex.radialExt K't) (u : EuclideanAmbient n)‖
            have hτ_ge : r'_s ≤ τ := le_csSup (Convex.bddAbove_radialSet hK't_cpt (fun h0 ↦ by
              have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1)) ⟨hr'_pos.le, hsub_lo (by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr'_pos.le,
                norm_eq_of_mem_sphere u, mul_one])⟩
            have hτ_pos : 0 < τ := hr'_pos.trans_le hτ_ge
            have hgn_le : gn ≤ R'_s ^ 2 / r'_s :=
              norm_fderiv_radialExt_le hK't_cpt hK't_conv hr'_pos hsub_lo hsub_hi u
            have hgn_sq : gn ^ 2 ≤ eps * (τ ^ 2 * (1 + τ ^ 2)) := by
              have h1 : gn ^ 2 ≤ (R'_s ^ 2 / r'_s) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hgn_le 2
              have h2 : (R'_s ^ 2 / r'_s) ^ 2 = eps * r'_s ^ 4 := by
                dsimp [eps]; field_simp [hr'_pos.ne']
              have h3 : r'_s ^ 4 ≤ τ ^ 2 * (1 + τ ^ 2) := by
                have hp : r'_s ^ 4 ≤ τ ^ 4 := pow_le_pow_left₀ hr'_pos.le hτ_ge 4
                nlinarith [sq_nonneg τ]
              calc gn ^ 2 ≤ eps * r'_s ^ 4 := h1.trans_eq h2
                _ ≤ eps * (τ ^ 2 * (1 + τ ^ 2)) := mul_le_mul_of_nonneg_left h3 heps_nn
            have hden_pos : 0 < Real.sqrt (τ ^ 2 * (1 + τ ^ 2) + gn ^ 2) :=
              Real.sqrt_pos.mpr (by positivity)
            have hs_pos : 0 < Real.sqrt (1 + eps) := Real.sqrt_pos.mpr (by positivity)
            rw [div_le_div_iff₀ hs_pos hden_pos, one_mul]
            refine (sq_le_sq₀ hden_pos.le (by positivity)).mp ?_
            rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (by positivity)]
            linarith
          · rw [sphereRadialCosAngle_def]
            split_ifs with h
            · exact absurd h hd
            · exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hs_ge1
        have hpos_cos : 0 < sphereRadialCosAngle 1 (L t) u :=
          (sphereRadialCosAngle_pos_and_le_one hLt_body hLt_int hLt_hemi' u).1
        have hsin_nn : 0 ≤ curvatureSine 1 (sphereRadialFun 1 (L t) u) ^ n := by
          rw [curvatureSine_of_pos zero_lt_one, Real.sqrt_one, one_mul, div_one]
          rw [Real.sqrt_one, mul_one] at hρ
          exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hρ.1.le
            (hρ.2.le.trans (by linarith [Real.pi_pos]))) n
        calc φ u ≤ 1 / (1 / Real.sqrt (1 + eps)) :=
              div_le_div₀ zero_le_one hsin_le1 (by positivity) hcos_ge
          _ = Real.sqrt (1 + eps) := one_div_one_div _
      have hint_mono := integral_mono hint_φ (integrable_const (Real.sqrt (1 + eps))) hφ_le
      rw [integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal,
        roundSphereVolume_eq_unitSphereArea] at hint_mono
      linarith [harea_int]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_lo_tend hg_hi_tend
    (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)

/-- **Asymptotic projective gnomonic contraction limits** (under standard Lean axioms):
for any smooth strictly convex geodesically convex spherical domain
$K_1 \subset \mathcal{H}(e_{\mathrm{last}}) \subset \mathbb{S}^{n+1}$ ($n \ge 1$) with
$x_0 \in \mathrm{int}(K_1)$ ($y_0 = g(x_0)$), along
$K_t = \mathrm{sphereProjectiveContract}(1 - t, y_0)(K_1)$ ($t \in [0, 1)$), as $t \to 1^-$:
- $\mathrm{sphereVol}(K_t) \to 0$ and $\mathrm{sphereCurvIntegral}\, j(K_t) \to 0$ for all $j < n$;
- $\mathrm{sphereVol}(K_t^*) \to \omega_{n+1}/2$ and $\mathrm{sphereArea}(K_t^*) \to \omega_n$. -/
theorem tendsto_sphereProjectiveContract_limits {n : ℕ} (hn : 1 ≤ n)
    {K₁ : Set (SphereAmbient n)} (hK₁ : IsSphereStrictConvex K₁)
    (hK₁_conv : IsSphereConvex K₁)
    (hK₁_hemi : K₁ ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n))
    {x₀ : SphereAmbient n} (hx₀ : x₀ ∈ interior K₁) :
    let y₀ : EuclideanAmbient n := sphereGnomonicNorth x₀
    let K : ℝ → Set (SphereAmbient n) := fun t ↦ sphereProjectiveContract (1 - t) y₀ '' K₁
    Tendsto (fun t ↦ sphereVol (K t)) (𝓝[<] 1) (𝓝 0) ∧
      (∀ j, j < n → Tendsto (fun t ↦ sphereCurvIntegral j (K t)) (𝓝[<] 1) (𝓝 0)) ∧
      Tendsto (fun t ↦ sphereVol (sphereDual (K t))) (𝓝[<] 1)
        (𝓝 (unitSphereArea (n + 1) / 2)) ∧
      Tendsto (fun t ↦ sphereArea (sphereDual (K t))) (𝓝[<] 1)
        (𝓝 (unitSphereArea n)) := by
  intro y₀ K
  obtain ⟨c₁, c₂, A, hc₁, hc₁₂, hA_nn, hsw⟩ :=
    sphereContraction_sandwich_and_area hK₁ hK₁_conv hK₁_hemi hx₀
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let t₁ : ℝ := max 0 (1 - Real.pi / (4 * c₂))
  have ht₁_lt : t₁ < 1 :=
    max_lt zero_lt_one (by linarith [div_pos Real.pi_pos (by positivity : 0 < 4 * c₂)])
  have hev_Ioo : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo t₁ 1 := Ioo_mem_nhdsLT ht₁_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · let g_vol : ℝ → ℝ := fun t ↦
      TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..(c₂ * (1 - t)), Real.sin u ^ n
    have hg_tend : Tendsto g_vol (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous g_vol := continuous_const.mul ((intervalIntegral.continuous_primitive
        (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0).comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
      have h1 : g_vol 1 = 0 := by simp [g_vol]
      exact h1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0_le : ∀ᶠ t in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ sphereVol (K t) :=
      Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    have hle_g : ∀ᶠ t in 𝓝[<] (1 : ℝ), sphereVol (K t) ≤ g_vol t := by
      filter_upwards [hev_Ioo] with t ht
      have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans ht.1.le, ht.2⟩
      have hs : 0 < 1 - t := sub_pos.mpr ht.2
      have hcs₂ : c₂ * (1 - t) < Real.pi / 2 :=
        (mul_one_sub_lt_pi_div_four hc₂ ht.1).trans (by linarith [Real.pi_pos])
      dsimp only [g_vol]
      rw [← sphereVol_geodesicBall hn x₀ (mul_pos hc₂ hs) hcs₂, sphereVol_def, sphereVol_def]
      exact ENNReal.toReal_mono (sphereAmbient_measure_top_ne_top n _)
        (measure_mono (hsw t ht_Ico).2.1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tend h0_le hle_g
  · intro j hj
    obtain ⟨B, hB_pos, hB⟩ := exists_upper_bound_spherePrincipalCurvatures hK₁.1
    have hcont_last : Continuous (fun p : SphereAmbient n ↦
        (p.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :=
      (PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp (continuous_sphereSpace_val (n + 1) 1)
    obtain ⟨pmin, hpmin_mem, hpmin_min⟩ :=
      hK₁.1.1.exists_isMinOn ⟨x₀, interior_subset hx₀⟩ hcont_last.continuousOn
    let m₁ : ℝ := (pmin.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
    have hm₁_pos : 0 < m₁ := by
      have h := hK₁_hemi hpmin_mem
      rw [sphereOpenHemisphere_def, mem_ofPred_eq, SphereSpace.coe_val_northPole,
        EuclideanSpace.inner_single_right] at h
      simpa [m₁] using h
    let Cκ : ℝ := ((2 + ‖y₀‖) ^ 3 / m₁) * B
    have hCκ_pos : 0 < Cκ := by positivity
    let g_curv : ℝ → ℝ := fun t ↦ (Cκ ^ j * A) * (1 - t) ^ (n - j)
    have hg_tend : Tendsto g_curv (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous g_curv := by dsimp [g_curv]; fun_prop
      have h1 : g_curv 1 = 0 := by simp [g_curv, show n - j ≠ 0 by omega]
      exact h1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0_le : ∀ᶠ t in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ sphereCurvIntegral j (K t) := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hs : 0 < 1 - t := sub_pos.mpr ht.2
      have hK_strict : IsSphereStrictConvex (K t) :=
        isSphereStrictConvex_image_sphereProjectiveContract hs (sub_le_self 1 ht.1) y₀ hK₁ hK₁_hemi
      rw [sphereCurvIntegral_def]
      exact MeasureTheory.setIntegral_nonneg measurableSet_frontier fun p hp ↦
        normElemSymm_nonneg j fun i ↦ (hK_strict.2 p hp i).le
    have hle_g : ∀ᶠ t in 𝓝[<] (1 : ℝ), sphereCurvIntegral j (K t) ≤ g_curv t := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hs : 0 < 1 - t := sub_pos.mpr ht.2
      have hs1 : 1 - t ≤ 1 := sub_le_self 1 ht.1
      have hfr_eq := frontier_image_sphereProjectiveContract hs.ne' y₀ hK₁.1.1 hK₁_hemi
      have hbound_p : ∀ p ∈ frontier (K t),
          0 ≤ normElemSymm j (spherePrincipalCurvatures (K t) p) ∧
            normElemSymm j (spherePrincipalCurvatures (K t) p) ≤ (Cκ / (1 - t)) ^ j := by
        intro p hp
        rw [show K t = sphereProjectiveContract (1 - t) y₀ '' K₁ from rfl, hfr_eq] at hp
        rcases hp with ⟨p₀, hp₀, rfl⟩
        obtain ⟨φ₀, ν₀, hc₀⟩ := hK₁.1.2.2 p₀ hp₀
        obtain ⟨_, hpos_p, hcurv_le⟩ :=
          isSphereBoundaryChart_and_curv_image_sphereProjectiveContract
            hs hs1 y₀ hK₁_hemi hp₀ hK₁.1.1.isClosed hc₀ (hK₁.2 p₀ hp₀)
        have hpos_i : ∀ i, 0 ≤ spherePrincipalCurvatures (K t)
            (sphereProjectiveContract (1 - t) y₀ p₀) i ∧
            spherePrincipalCurvatures (K t)
              (sphereProjectiveContract (1 - t) y₀ p₀) i ≤ Cκ / (1 - t) := fun i ↦ by
          refine ⟨(hpos_p i).le, ?_⟩
          have hp₀_last : m₁ ≤ (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) :=
            hpmin_min (hK₁.1.1.isClosed.closure_eq ▸ hp₀.1)
          have hsup_le : Finset.univ.sup'
              ⟨⟨0, Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)⟩,
                Finset.mem_univ _⟩
              (fun k ↦ spherePrincipalCurvatures K₁ p₀ k) ≤ B :=
            Finset.sup'_le _ _ fun k _ ↦ hB p₀ hp₀ k
          have hdenom : 0 < (1 - t) * m₁ := mul_pos hs hm₁_pos
          have h1 : (2 + ‖y₀‖) ^ 3 /
              ((1 - t) * (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) ≤
              (2 + ‖y₀‖) ^ 3 / ((1 - t) * m₁) :=
            div_le_div_of_nonneg_left (by positivity) hdenom
              (mul_le_mul_of_nonneg_left hp₀_last hs.le)
          calc spherePrincipalCurvatures (K t)
                  (sphereProjectiveContract (1 - t) y₀ p₀) i
              ≤ ((2 + ‖y₀‖) ^ 3 /
                  ((1 - t) * (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))) *
                  Finset.univ.sup' _ _ := hcurv_le i
            _ ≤ ((2 + ‖y₀‖) ^ 3 / ((1 - t) * m₁)) * B :=
                mul_le_mul h1 hsup_le (Finset.le_sup' _ (Finset.mem_univ i) |>.trans'
                  (hK₁.2 p₀ hp₀ i).le) (by positivity)
            _ = Cκ / (1 - t) := by dsimp [Cκ]; field_simp [hs.ne', hm₁_pos.ne']
        exact ⟨normElemSymm_nonneg j fun i ↦ (hpos_i i).1,
          normElemSymm_le_pow hj.le hpos_i⟩
      have hfin_fr : μHE[n] (frontier (K t)) < ⊤ := (hsw t ht).2.2.1
      have harea_le : sphereArea (K t) ≤ A * (1 - t) ^ n := (hsw t ht).2.2.2
      have hcurv_le : sphereCurvIntegral j (K t) ≤ (Cκ / (1 - t)) ^ j * sphereArea (K t) := by
        rw [sphereCurvIntegral_def]
        by_cases hint : IntegrableOn
            (fun p ↦ normElemSymm j (spherePrincipalCurvatures (K t) p))
            (frontier (K t)) μHE[n]
        · have hint_const : IntegrableOn (fun _ : SphereAmbient n ↦ (Cκ / (1 - t)) ^ j)
              (frontier (K t)) μHE[n] := integrableOn_const hfin_fr.ne
          have hm := MeasureTheory.setIntegral_mono_on hint hint_const measurableSet_frontier
            fun p hp ↦ (hbound_p p hp).2
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, ← sphereArea_def,
            mul_comm] at hm
          exact hm
        · rw [MeasureTheory.integral_undef hint]
          exact mul_nonneg (pow_nonneg (div_pos hCκ_pos hs).le j) ENNReal.toReal_nonneg
      calc sphereCurvIntegral j (K t) ≤ (Cκ / (1 - t)) ^ j * sphereArea (K t) := hcurv_le
        _ ≤ (Cκ / (1 - t)) ^ j * (A * (1 - t) ^ n) :=
            mul_le_mul_of_nonneg_left harea_le (pow_nonneg (div_pos hCκ_pos hs).le j)
        _ = g_curv t := by
            dsimp [g_curv]
            have hpow : (1 - t) ^ n = (1 - t) ^ j * (1 - t) ^ (n - j) := by
              rw [← pow_add, Nat.add_sub_cancel' hj.le]
            rw [div_pow, hpow]
            field_simp [hs.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tend h0_le hle_g
  · let limVal := unitSphereArea (n + 1) / 2
    have hlimVal : TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin u ^ n =
        limVal := by
      rw [integral_sin_pow_zero_pi_div_two]
      have hdiv := roundSphereVolume_succ_div n
      have hω := TauCeti.roundSphereVolume_pos n
      rw [div_eq_iff hω.ne'] at hdiv
      dsimp [limVal]
      rw [← roundSphereVolume_eq_unitSphereArea, hdiv]
      by_cases hn_ev : Even n <;> simp [hn_ev] <;> ring
    let g_lo : ℝ → ℝ := fun t ↦ TauCeti.roundSphereVolume n *
      ∫ u in (0 : ℝ)..(Real.pi / 2 - c₂ * (1 - t)), Real.sin u ^ n
    let g_hi : ℝ → ℝ := fun t ↦ TauCeti.roundSphereVolume n *
      ∫ u in (0 : ℝ)..(Real.pi / 2 - c₁ * (1 - t)), Real.sin u ^ n
    have hg_lo_tend : Tendsto g_lo (𝓝[<] (1 : ℝ)) (𝓝 limVal) := by
      have hc : Continuous g_lo := continuous_const.mul ((intervalIntegral.continuous_primitive
        (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0).comp
        (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))))
      have h1 : g_lo 1 = limVal := by simp [g_lo, hlimVal]
      exact h1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hg_hi_tend : Tendsto g_hi (𝓝[<] (1 : ℝ)) (𝓝 limVal) := by
      have hc : Continuous g_hi := continuous_const.mul ((intervalIntegral.continuous_primitive
        (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0).comp
        (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))))
      have h1 : g_hi 1 = limVal := by simp [g_hi, hlimVal]
      exact h1 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hboth : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        g_lo t ≤ sphereVol (sphereDual (K t)) ∧ sphereVol (sphereDual (K t)) ≤ g_hi t := by
      filter_upwards [hev_Ioo] with t ht
      have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans ht.1.le, ht.2⟩
      have hs : 0 < 1 - t := sub_pos.mpr ht.2
      have hcs₂ : c₂ * (1 - t) < Real.pi / 4 := mul_one_sub_lt_pi_div_four hc₂ ht.1
      have hcs₂_lt : c₂ * (1 - t) < Real.pi / 2 := hcs₂.trans (by linarith [Real.pi_pos])
      have hcs₁_lt : c₁ * (1 - t) < Real.pi / 2 :=
        (mul_le_mul_of_nonneg_right hc₁₂ hs.le).trans_lt hcs₂_lt
      have hdual_lo : sphereGeodesicBall (-x₀) (Real.pi / 2 - c₂ * (1 - t)) ⊆
          sphereDual (K t) := by
        rw [← sphereDual_geodesicBall x₀ (mul_pos hc₂ hs) hcs₂_lt]
        exact sphereDual_antitone (hsw t ht_Ico).2.1
      have hdual_hi : sphereDual (K t) ⊆
          sphereGeodesicBall (-x₀) (Real.pi / 2 - c₁ * (1 - t)) := by
        rw [← sphereDual_geodesicBall x₀ (mul_pos hc₁ hs) hcs₁_lt]
        exact sphereDual_antitone (hsw t ht_Ico).1
      refine ⟨?_, ?_⟩
      · dsimp only [g_lo]
        rw [← sphereVol_geodesicBall hn (-x₀) (by linarith [hcs₂_lt])
          (by linarith [mul_pos hc₂ hs]), sphereVol_def, sphereVol_def]
        exact ENNReal.toReal_mono (sphereAmbient_measure_top_ne_top n _) (measure_mono hdual_lo)
      · dsimp only [g_hi]
        rw [← sphereVol_geodesicBall hn (-x₀) (by linarith [hcs₁_lt])
          (by linarith [mul_pos hc₁ hs]), sphereVol_def, sphereVol_def]
        exact ENNReal.toReal_mono (sphereAmbient_measure_top_ne_top n _) (measure_mono hdual_hi)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_lo_tend hg_hi_tend
      (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)
  · exact tendsto_sphereProjectiveContract_dual_area hn y₀ hc₁ hc₁₂
      (fun t ht ↦ ⟨(hsw t ht).1, (hsw t ht).2.1⟩)

end SpaceForm
