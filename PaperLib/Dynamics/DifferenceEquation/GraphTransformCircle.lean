module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Dynamics.DifferenceEquation.PolarGraphTransform
import PaperLib.Dynamics.DifferenceEquation.PolarLiftEstimates
import PaperLib.Dynamics.DifferenceEquation.PolarRadialContractivity
import PaperLib.Dynamics.DifferenceEquation.PolarRescalingBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contracting Graph Transform Construction of Attracting Invariant Circles

This module implements the invariant-curve persistence and local attraction step of the
supercritical Neimark–Sacker bifurcation via the Hadamard–Sacker contracting graph transform on
`2π`-periodic Lipschitz radial graphs over `ℝ`, under standard Lean axioms.

## Main declarations

- `Dynamics.ns_supercritical_circle_of_normalForm`: given a planar map
  `T w = lam * w + d₁ * ‖w‖ ^ 2 * w + E w` on `Metric.closedBall 0 R₀` with `‖lam‖ = 1 + ε`,
  `-α_max ≤ (lam⁻¹ * d₁).re ≤ -α_min < 0`, `‖lam⁻¹ * d₁‖ ≤ D₁`, and quadratic/quartic remainder
  bounds on `E`, for sufficiently small `ε > 0` there exists a forward-invariant, locally
  attracting closed curve `Γ ⊆ Metric.closedBall 0 (c_out * √ε) \ Metric.ball 0 (c_in * √ε)`
  homeomorphic to `Metric.sphere (0 : ℂ) 1`.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

/-- Given a supercritical Neimark–Sacker cubic normal form
`T w = lam * w + d₁ * ‖w‖^2 * w + E w` on `Metric.closedBall 0 R₀` with `‖lam‖ = 1 + ε`,
`-α_max ≤ (lam⁻¹ * d₁).re ≤ -α_min < 0`, `‖lam⁻¹ * d₁‖ ≤ D₁`, and quadratic/quartic remainder
bounds on `E`, for every sufficiently small `ε > 0` there exists a closed curve `Γ` in the annulus
`Metric.closedBall 0 (c_out * √ε) \ Metric.ball 0 (c_in * √ε)` that is homeomorphic to
`Metric.sphere (0 : ℂ) 1`, forward invariant under `T`, and locally attracting in `Metric.infDist`
while keeping forward orbits inside that annulus. -/
theorem ns_supercritical_circle_of_normalForm
    {R₀ M α_min α_max D₁ : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) (hα_min : 0 < α_min) (hα_le : α_min ≤ α_max)
    (hD₁ : α_max ≤ D₁) :
    ∃ ε₀ > (0 : ℝ), ∃ c_in > (0 : ℝ), ∃ c_out > (0 : ℝ),
      c_in < c_out ∧
      c_out * Real.sqrt ε₀ ≤ R₀ ∧
      ∀ (lam d₁ : ℂ) (E : ℂ → ℂ) (ε : ℝ),
        0 < ε → ε < ε₀ →
        ‖lam‖ = 1 + ε →
        -α_max ≤ (lam⁻¹ * d₁).re → (lam⁻¹ * d₁).re ≤ -α_min →
        ‖lam⁻¹ * d₁‖ ≤ D₁ →
        (∀ w ∈ Metric.closedBall (0 : ℂ) R₀,
          ‖E w‖ ≤ M * (ε * ‖w‖ ^ 2 + ‖w‖ ^ 4)) →
        (∀ r ∈ Set.Icc (0 : ℝ) R₀,
          ∀ w₁ ∈ Metric.closedBall (0 : ℂ) r,
          ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r,
            ‖E w₁ - E w₂‖ ≤ M * (ε * r + r ^ 3) * ‖w₁ - w₂‖) →
        let T : ℂ → ℂ := fun w ↦
          lam * w + d₁ * ((‖w‖ ^ 2 : ℝ) : ℂ) * w + E w
        ∃ Γ : Set ℂ,
          Γ ⊆ Metric.closedBall (0 : ℂ) (c_out * Real.sqrt ε) \
              Metric.ball (0 : ℂ) (c_in * Real.sqrt ε) ∧
          Nonempty (Γ ≃ₜ Metric.sphere (0 : ℂ) 1) ∧
          Set.MapsTo T Γ Γ ∧
          ∃ δ > (0 : ℝ), ∀ w : ℂ, Metric.infDist w Γ < δ →
            (∀ n : ℕ, T^[n] w ∈
              Metric.closedBall (0 : ℂ) (c_out * Real.sqrt ε) \
                Metric.ball (0 : ℂ) (c_in * Real.sqrt ε)) ∧
            Filter.Tendsto (fun n : ℕ ↦ Metric.infDist (T^[n] w) Γ)
              Filter.atTop (nhds 0) := by
  have hα_max : 0 < α_max := lt_of_lt_of_le hα_min hα_le
  have hD₁_nn : 0 ≤ D₁ := (lt_of_lt_of_le hα_max hD₁).le
  have hs₀_pos := sqrtEps0_pos hR₀ hM hα_min hα_le hD₁
  refine ⟨(sqrtEps0 R₀ M α_min α_max D₁) ^ 2, sq_pos_of_pos hs₀_pos,
    cIn α_max, cIn_pos hα_max, cOut α_min, cOut_pos hα_min, cIn_lt_cOut hα_min hα_le, ?_, ?_⟩
  · rw [Real.sqrt_sq hs₀_pos.le]
    have hb : sqrtEps0 R₀ M α_min α_max D₁ ≤ R₀ / cOut α_min := by
      rw [sqrtEps0_def]; exact min_le_of_right_le (min_le_left _ _)
    calc cOut α_min * sqrtEps0 R₀ M α_min α_max D₁
        ≤ cOut α_min * (R₀ / cOut α_min) :=
          mul_le_mul_of_nonneg_left hb (cOut_pos hα_min).le
      _ = R₀ := mul_div_cancel₀ R₀ (cOut_pos hα_min).ne'
  · intro lam d₁ E ε hε hε_lt hlam hq_lo hq_hi hq hE hELip T
    set q := lam⁻¹ * d₁
    set σ := Real.sqrt ε
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hε
    have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    have hspec := sqrtEps0_spec hR₀ hM hα_min hα_le hD₁ hε hε_lt
    dsimp only at hspec
    rcases hspec with ⟨_, hε_q, _, _, _, _, hCθ, hCRθ, _, _, _⟩
    rcases rStar_bounds hα_min hq_lo hq_hi with
      ⟨_, _, _, _, _, hr_pos, hδ₀_pos, _, hc_in_le, hc_out_le, hsub⟩
    set α := -q.re
    set r_star := Real.sqrt α⁻¹
    set δ₀ := r_star / 8
    set L := lipSlope M α_min α_max D₁
    have hL_pos : 0 < L := lipSlope_pos hM hα_min hα_max hD₁_nn
    have hCρ_nn : 0 ≤ constCRho M α_min α_max D₁ :=
      constCRho_nonneg hM hα_min hα_max hD₁_nn
    have hCL : constCRho M α_min α_max D₁ * L ≤ 1 / 4 := by
      have hden : 0 < constCRho M α_min α_max D₁ + 1 := by linarith
      calc constCRho M α_min α_max D₁ * L
          = (constCRho M α_min α_max D₁ / (constCRho M α_min α_max D₁ + 1)) / 4 := by
              dsimp only [L]; rw [lipSlope_def]; field_simp
        _ ≤ 1 / 4 := div_le_div_of_nonneg_right
              ((div_le_one hden).mpr (by linarith)) (by norm_num)
    have hsub_half : Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) ⊆
        Set.Icc (r_star - δ₀) (r_star + δ₀) :=
      fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
    have hFP := exists_fixedPoint_abstract_graphTransform
      (R := nfRad q lam E ε σ) (Θ := nfAng q lam E ε σ)
      hδ₀_pos hL_pos hε hε_q.le hCρ_nn hCL hCθ hCRθ
      (nfRad_per q lam E ε σ)
      (nfAng_per q lam E ε σ)
      (fun θ ρ hρ ↦ nfRad_maps_Icc hR₀ hM hα_min hα_le hD₁ hε hε_lt rfl hlam
        hq_lo hq_hi hq hE hELip le_rfl (by dsimp [δ₀]; linarith) hρ)
      (fun θ ρ₁ ρ₂ h₁ h₂ ↦ nfRad_lip_rho hR₀ hM hα_min hα_le hD₁ hε hε_lt rfl hlam
        hq_lo hq_hi hq hE hELip (hsub_half h₁) (hsub_half h₂))
      (fun θ₁ θ₂ ρ hρ ↦ nfRad_lip_theta hR₀ hM hα_min hα_le hD₁ hε hε_lt rfl hlam
        hE hELip (hsub (hsub_half hρ)))
      (fun θ₁ θ₂ ρ₁ ρ₂ h₁ h₂ ↦ nfAng_lip hR₀ hM hα_min hα_le hD₁ hε hε_lt rfl hlam
        hq hE hELip (hsub (hsub_half h₁)) (hsub (hsub_half h₂)))
    rcases hFP with ⟨φ, hφ_cont, hφ_mem, hφ_per, hφ_lip, hφ_fix⟩
    have hφ_ann : ∀ θ, φ θ ∈ Set.Icc (cIn α_max) (cOut α_min) :=
      fun θ ↦ hsub (hsub_half (hφ_mem θ))
    have hφ_pos : ∀ θ, 0 < φ θ := fun θ ↦ lt_of_lt_of_le (cIn_pos hα_max) (hφ_ann θ).1
    set Γ_u : Set ℂ := Set.range (fun θ : ℝ ↦ (φ θ : ℂ) * rotUnit θ)
    set Γ : Set ℂ := (fun u : ℂ ↦ (σ : ℂ) * u) '' Γ_u
    have hann : ∀ u : ℂ, ‖u‖ ∈ Set.Icc (cIn α_max) (cOut α_min) →
        (σ : ℂ) * u ∈ Metric.closedBall (0 : ℂ) (cOut α_min * σ) \
          Metric.ball (0 : ℂ) (cIn α_max * σ) := by
      intro u hu
      have hnu : ‖(σ : ℂ) * u‖ = σ * ‖u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hnu]
        exact (mul_le_mul_of_nonneg_left hu.2 hσ_pos.le).trans_eq (mul_comm _ _)
      · rw [Metric.mem_ball, dist_zero_right, hnu, not_lt]
        exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hu.1 hσ_pos.le)
    refine ⟨Γ, ?_, ?_, ?_, (δ₀ / 4) * σ, mul_pos (by linarith) hσ_pos, ?_⟩
    · rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
      refine hann _ ?_
      rw [norm_mul_rotUnit, abs_of_pos (hφ_pos θ)]
      exact hφ_ann θ
    · exact homeo_sphere_of_periodic_graph hφ_cont hφ_per hφ_pos hσ_pos
    · rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
      have hpol := nfG_polar (lam := lam) (d₁ := d₁) (E := E) hε rfl hlam (hφ_pos θ) (θ := θ)
      refine ⟨(φ (nfAng q lam E ε σ θ (φ θ)) : ℂ) *
        rotUnit (nfAng q lam E ε σ θ (φ θ)), ⟨_, rfl⟩, ?_⟩
      rw [hφ_fix θ]
      change (σ : ℂ) * ((nfRad q lam E ε σ θ (φ θ) : ℂ) *
        rotUnit (nfAng q lam E ε σ θ (φ θ))) =
        T ((σ : ℂ) * ((φ θ : ℂ) * rotUnit θ))
      rw [← hpol]
      change (σ : ℂ) * ((σ⁻¹ : ℂ) * T ((σ : ℂ) * ((φ θ : ℂ) * rotUnit θ))) = _
      rw [← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul]
    · intro w hw
      have hΓ_ne : Γ.Nonempty := ⟨(σ : ℂ) * ((φ 0 : ℂ) * rotUnit 0), ⟨_, ⟨0, rfl⟩, rfl⟩⟩
      rcases (Metric.infDist_lt_iff hΓ_ne).mp hw with ⟨_, ⟨_, ⟨θ₀, rfl⟩, rfl⟩, hdist⟩
      let G : ℂ → ℂ := fun u ↦ (σ⁻¹ : ℂ) * T ((σ : ℂ) * u)
      set u : ℂ := (σ⁻¹ : ℂ) * w
      have hu_eq : w = (σ : ℂ) * u := by dsimp [u]; field_simp [hσ_ne]
      have hT_iter : ∀ n : ℕ, T^[n] w = (σ : ℂ) * G^[n] u := by
        intro n; induction n with
        | zero => simpa using hu_eq
        | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            dsimp only [G]; field_simp [hσ_ne]
      have hu_close : ‖u - (φ θ₀ : ℂ) * rotUnit θ₀‖ < δ₀ / 4 := by
        have heq : w - (σ : ℂ) * ((φ θ₀ : ℂ) * rotUnit θ₀) =
            (σ : ℂ) * (u - (φ θ₀ : ℂ) * rotUnit θ₀) := by rw [hu_eq, mul_sub]
        rw [dist_eq_norm, heq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hσ_pos.le, mul_comm (δ₀ / 4) σ] at hdist
        exact lt_of_mul_lt_mul_left hdist hσ_pos.le
      have hu_norm_mem : ‖u‖ ∈ Set.Icc (r_star - δ₀) (r_star + δ₀) := by
        have htri := abs_norm_sub_norm_le u ((φ θ₀ : ℂ) * rotUnit θ₀)
        rw [norm_mul_rotUnit, abs_of_pos (hφ_pos θ₀)] at htri
        have h1 : |‖u‖ - φ θ₀| < δ₀ / 4 := htri.trans_lt hu_close
        have h2 := abs_lt.mp h1
        have hφ0 := hφ_mem θ₀
        exact ⟨by linarith [hφ0.1], by linarith [hφ0.2]⟩
      have hG_step : ∀ v : ℂ, ‖v‖ ∈ Set.Icc (r_star - δ₀) (r_star + δ₀) →
          ‖G v‖ ∈ Set.Icc (r_star - δ₀) (r_star + δ₀) ∧
          |‖G v‖ - φ (Complex.arg (G v))| ≤
            (1 - (3 / 4 : ℝ) * ε) * |‖v‖ - φ (Complex.arg v)| := by
        intro v hv
        have hv_ann := hsub hv
        have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (cIn_pos hα_max) hv_ann.1
        set ρ := ‖v‖
        set θ := Complex.arg v
        have hv_polar : v = (ρ : ℂ) * rotUnit θ := by
          rw [rotUnit_def]; exact (Complex.norm_mul_exp_arg_mul_I v).symm
        have hGv_eq : G v = (nfRad q lam E ε σ θ ρ : ℂ) * rotUnit (nfAng q lam E ε σ θ ρ) := by
          dsimp only [G, T]
          have hpol := nfG_polar (lam := lam) (d₁ := d₁) (E := E) hε rfl hlam hv_pos (θ := θ)
          rw [← hv_polar] at hpol
          exact hpol
        set ρ' := nfRad q lam E ε σ θ ρ
        set θ' := nfAng q lam E ε σ θ ρ
        have hρ'_mem : ρ' ∈ Set.Icc (r_star - δ₀) (r_star + δ₀) :=
          nfRad_maps_Icc hR₀ hM hα_min hα_le hD₁ hε hε_lt rfl hlam hq_lo hq_hi hq hE hELip
            (by dsimp [δ₀]; linarith) le_rfl hv
        have hρ'_pos : 0 < ρ' := lt_of_lt_of_le (cIn_pos hα_max) (hsub hρ'_mem).1
        have hGv_norm : ‖G v‖ = ρ' := by
          rw [hGv_eq, norm_mul_rotUnit, abs_of_pos hρ'_pos]
        have hGv_arg : φ (Complex.arg (G v)) = φ θ' := by
          rw [hGv_eq, Complex.arg_real_mul _ hρ'_pos]
          rcases rotUnit_eq_iff (rotUnit_arg_of_norm_one (norm_rotUnit θ')) with ⟨k, hk⟩
          rw [hk, periodic_add_int_two_pi hφ_per]
        refine ⟨hGv_norm ▸ hρ'_mem, ?_⟩
        rw [hGv_norm, hGv_arg]
        set θ_star := nfAng q lam E ε σ θ (φ θ)
        have hrad_part : |ρ' - nfRad q lam E ε σ θ (φ θ)| ≤ (1 - ε) * |ρ - φ θ| :=
          nfRad_lip_rho hR₀ hM hα_min hα_le hD₁ hε hε_lt rfl hlam hq_lo hq_hi hq hE hELip
            hv (hsub_half (hφ_mem θ))
        have hang_diff : |θ_star - θ'| ≤ constCRho M α_min α_max D₁ * ε * |ρ - φ θ| := by
          have h1 := nfAng_lip hR₀ hM hα_min hα_le hD₁ hε hε_lt rfl hlam hq hE hELip
            (θ₁ := θ) (θ₂ := θ) (hφ_ann θ) hv_ann
          simp only [sub_self, abs_zero, mul_zero, zero_add] at h1
          have heq : θ_star - θ' =
              (nfAng q lam E ε σ θ (φ θ) - θ) - (nfAng q lam E ε σ θ ρ - θ) := by
            dsimp [θ_star, θ']; ring
          rwa [← heq, abs_sub_comm (φ θ) ρ] at h1
        have hφ_part : |φ θ_star - φ θ'| ≤ (1 / 4 : ℝ) * ε * |ρ - φ θ| := by
          calc |φ θ_star - φ θ'| ≤ L * |θ_star - θ'| := hφ_lip θ_star θ'
            _ ≤ L * (constCRho M α_min α_max D₁ * ε * |ρ - φ θ|) :=
                mul_le_mul_of_nonneg_left hang_diff hL_pos.le
            _ = (constCRho M α_min α_max D₁ * L) * (ε * |ρ - φ θ|) := by ring
            _ ≤ (1 / 4 : ℝ) * (ε * |ρ - φ θ|) :=
                mul_le_mul_of_nonneg_right hCL (mul_nonneg hε.le (abs_nonneg _))
            _ = (1 / 4 : ℝ) * ε * |ρ - φ θ| := by ring
        have htri : |ρ' - φ θ'| ≤ |ρ' - nfRad q lam E ε σ θ (φ θ)| + |φ θ_star - φ θ'| := by
          have heq : ρ' - φ θ' = (ρ' - nfRad q lam E ε σ θ (φ θ)) + (φ θ_star - φ θ') := by
            rw [hφ_fix θ]; ring
          rw [heq]; exact abs_add_le _ _
        linarith
      have hG_inv : ∀ n : ℕ, ‖G^[n] u‖ ∈ Set.Icc (r_star - δ₀) (r_star + δ₀) := by
        intro n; induction n with
        | zero => exact hu_norm_mem
        | succ n ih => rw [Function.iterate_succ_apply']; exact (hG_step _ ih).1
      refine ⟨fun n ↦ ?_, ?_⟩
      · rw [hT_iter n]
        exact hann _ (hsub (hG_inv n))
      · have herr_decay : ∀ n : ℕ,
            |‖G^[n] u‖ - φ (Complex.arg (G^[n] u))| ≤
              (1 - (3 / 4 : ℝ) * ε) ^ n * |‖u‖ - φ (Complex.arg u)| := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
              rw [Function.iterate_succ_apply', pow_succ']
              have hstep := (hG_step _ (hG_inv n)).2
              have hq_nn : 0 ≤ 1 - (3 / 4 : ℝ) * ε := by linarith
              exact (hstep.trans (mul_le_mul_of_nonneg_left ih hq_nn)).trans_eq (by ring)
        have hinf_le : ∀ n : ℕ, Metric.infDist (T^[n] w) Γ ≤
            (σ * |‖u‖ - φ (Complex.arg u)|) * (1 - (3 / 4 : ℝ) * ε) ^ n := by
          intro n
          set v := G^[n] u
          let y : ℂ := (σ : ℂ) * ((φ (Complex.arg v) : ℂ) * rotUnit (Complex.arg v))
          have hy : y ∈ Γ := ⟨_, ⟨Complex.arg v, rfl⟩, rfl⟩
          have hdist_eq : dist (T^[n] w) y = σ * |‖v‖ - φ (Complex.arg v)| := by
            rw [hT_iter n, dist_eq_norm]
            have hv_pol : v = (‖v‖ : ℂ) * rotUnit (Complex.arg v) := by
              rw [rotUnit_def]; exact (Complex.norm_mul_exp_arg_mul_I v).symm
            have heq : (σ : ℂ) * v - y =
                (σ : ℂ) * (((‖v‖ - φ (Complex.arg v) : ℝ) : ℂ) * rotUnit (Complex.arg v)) := by
              dsimp only [y]; nth_rw 1 [hv_pol]; push_cast; ring
            rw [heq, norm_mul, Complex.norm_real, norm_mul_rotUnit,
              Real.norm_of_nonneg hσ_pos.le]
          have hle : Metric.infDist (T^[n] w) Γ ≤ σ * |‖v‖ - φ (Complex.arg v)| :=
            (Metric.infDist_le_dist_of_mem hy).trans_eq hdist_eq
          calc Metric.infDist (T^[n] w) Γ
              ≤ σ * |‖v‖ - φ (Complex.arg v)| := hle
            _ ≤ σ * ((1 - (3 / 4 : ℝ) * ε) ^ n * |‖u‖ - φ (Complex.arg u)|) :=
                mul_le_mul_of_nonneg_left (herr_decay n) hσ_pos.le
            _ = (σ * |‖u‖ - φ (Complex.arg u)|) * (1 - (3 / 4 : ℝ) * ε) ^ n := by ring
        have htend : Filter.Tendsto
            (fun n : ℕ ↦ (σ * |‖u‖ - φ (Complex.arg u)|) * (1 - (3 / 4 : ℝ) * ε) ^ n)
            Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by linarith : (0 : ℝ) ≤ 1 - (3 / 4 : ℝ) * ε)
            (by linarith : 1 - (3 / 4 : ℝ) * ε < 1)).const_mul
            (σ * |‖u‖ - φ (Complex.arg u)|)
        exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hinf_le htend

end Dynamics
