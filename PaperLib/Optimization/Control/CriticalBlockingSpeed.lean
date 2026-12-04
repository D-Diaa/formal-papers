module

public import PaperLib.Optimization.Control.PlanarObstacleReachability

import PaperLib.Geometry.Euclidean.PlanarPolarLift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Constructive Spiral Blocking for $\sigma > 2$ and Critical-Speed Trichotomy

Building on `PaperLib.Optimization.Control.PlanarObstacleReachability`, this module proves the
following results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main definitions

* `PaperLib.ObstacleReachability.criticalBlockingSpeed`:
  critical isotropic blocking speed $\bar{\sigma}_{\mathrm{iso}}$ on the unit disk $B_1(0)$.

## Main results

* `PaperLib.ObstacleReachability.exists_blocking_of_two_lt`:
  symmetric double logarithmic-spiral construction confining $(B_1(0), \sigma)$ inside a bounded
  ball for every $\sigma > 2$.
* `PaperLib.ObstacleReachability.exists_smaller_speed_of_open_blocking`:
  any nonempty open bounded source set $R_0$ admitting a finite-length blocking barrier at speed
  $\sigma > 0$ also admits one at a strictly smaller speed $\sigma' \in (0, \sigma)$.
* `PaperLib.ObstacleReachability.criticalBlockingSpeed_le_two`,
  `PaperLib.ObstacleReachability.critical_speed_trichotomy`:
  upper bound $\bar{\sigma}_{\mathrm{iso}} \le 2$ and the critical-speed trichotomy.

## References

* A. Bressan, M. Burago, A. Friend, and J. Jou, *Blocking strategies for a fire control problem*,
  Anal. Appl. (Singap.) 6 (2008), 229–246, `doi:10.1142/s0219530508001146`.
* J.-P. Aubin and A. Cellina, *Differential Inclusions*, Grundlehren der mathematischen
  Wissenschaften 264, Springer, 1984, `doi:10.1007/978-3-642-69512-4`.
* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton–Jacobi–Bellman Equations*, Birkhäuser Boston, 1997,
  `doi:10.1007/978-0-8176-4755-1`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.ObstacleReachability

private lemma norm_le_of_mem_burned_ball {Z : Set (EuclideanSpace ℝ (Fin 2))}
    {R t : ℝ} (ht : 0 ≤ t) :
    closure (isotropicBurnedRegion (Metric.ball 0 R) Z t) ⊆
      Metric.closedBall 0 (R + t) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have hed : ENNReal.ofReal (‖x‖ - R) ≤ obstacleMinTimeENN (Metric.ball 0 R) Z x := by
    rw [obstacleMinTimeENN_def]
    refine le_iInf₂ fun γ hγ ↦ ?_
    have hg0 : ‖γ 0‖ < R := by simpa [dist_zero_right] using hγ.2.1
    have htri : ‖x‖ - R ≤ dist (γ 0) x := by
      have h1 : ‖x‖ ≤ ‖γ 0‖ + ‖x - γ 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (γ 0) (x - γ 0)
      rw [dist_comm, dist_eq_norm]
      linarith
    calc
      ENNReal.ofReal (‖x‖ - R)
          ≤ ENNReal.ofReal (dist (γ 0) x) := ENNReal.ofReal_le_ofReal htri
      _ = edist (γ 0) (γ 1) := by rw [hγ.2.2.1, edist_dist]
      _ ≤ eVariationOn γ (Icc 0 1) :=
          eVariationOn.edist_le γ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hle := hed.trans hx.2
  by_cases hxr : ‖x‖ ≤ R
  · simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  · have hxr_gt : R < ‖x‖ := not_le.mp hxr
    have hreal : ‖x‖ - R ≤ t := (ENNReal.ofReal_le_ofReal_iff ht).mp hle
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith

private lemma hasDerivAt_radialLogSpiral {c : ℝ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ s • PlanarConvexCurve.unitDir (c * Real.log (s / 2)))
      (PlanarConvexCurve.unitDir (c * Real.log (r / 2)) +
        c • PlanarConvexCurve.rot90 (PlanarConvexCurve.unitDir (c * Real.log (r / 2)))) r := by
  have hr2 : r / 2 ≠ 0 := div_ne_zero hr.ne' two_ne_zero
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / 2)) r⁻¹ r := by
    have h := ((hasDerivAt_id' r).div_const 2).log hr2
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by field_simp [hr.ne'])
  have hθ : HasDerivAt (fun s : ℝ ↦ c * Real.log (s / 2)) (c * r⁻¹) r := hlog.const_mul c
  have hcos : HasDerivAt (fun s : ℝ ↦ s * Real.cos (c * Real.log (s / 2)))
      (Real.cos (c * Real.log (r / 2)) - c * Real.sin (c * Real.log (r / 2))) r := by
    have h := (hasDerivAt_id' r).mul hθ.cos
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by field_simp [hr.ne']; ring)
  have hsin : HasDerivAt (fun s : ℝ ↦ s * Real.sin (c * Real.log (s / 2)))
      (Real.sin (c * Real.log (r / 2)) + c * Real.cos (c * Real.log (r / 2))) r := by
    have h := (hasDerivAt_id' r).mul hθ.sin
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by field_simp [hr.ne'])
  have heq : (fun s : ℝ ↦ s • PlanarConvexCurve.unitDir (c * Real.log (s / 2))) =
      fun s : ℝ ↦ (s * Real.cos (c * Real.log (s / 2))) • PlanarConvexCurve.e1Vec +
        (s * Real.sin (c * Real.log (s / 2))) • PlanarConvexCurve.e2Vec := by
    funext s
    apply PlanarConvexCurve.ext_coords
    · simp [PlanarConvexCurve.unitDir_zero_coord, PlanarConvexCurve.e1Vec_zero,
        PlanarConvexCurve.e2Vec_zero]
    · simp [PlanarConvexCurve.unitDir_one_coord, PlanarConvexCurve.e1Vec_one,
        PlanarConvexCurve.e2Vec_one]
  have htarget :
      (Real.cos (c * Real.log (r / 2)) - c * Real.sin (c * Real.log (r / 2))) •
          PlanarConvexCurve.e1Vec +
        (Real.sin (c * Real.log (r / 2)) + c * Real.cos (c * Real.log (r / 2))) •
          PlanarConvexCurve.e2Vec =
      PlanarConvexCurve.unitDir (c * Real.log (r / 2)) +
        c • PlanarConvexCurve.rot90 (PlanarConvexCurve.unitDir (c * Real.log (r / 2))) := by
    apply PlanarConvexCurve.ext_coords
    · simp only [PlanarConvexCurve.rot90_unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PlanarConvexCurve.unitDir_zero_coord, PlanarConvexCurve.e1Vec_zero,
        PlanarConvexCurve.e2Vec_zero, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · simp only [PlanarConvexCurve.rot90_unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PlanarConvexCurve.unitDir_one_coord, PlanarConvexCurve.e1Vec_one,
        PlanarConvexCurve.e2Vec_one, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
  rw [heq, ← htarget]
  exact (hcos.smul_const PlanarConvexCurve.e1Vec).add (hsin.smul_const PlanarConvexCurve.e2Vec)

private lemma lipschitzOnWith_radialLogSpiral (c : ℝ) :
    LipschitzOnWith ⟨Real.sqrt (1 + c ^ 2), Real.sqrt_nonneg _⟩
      (fun s : ℝ ↦ s • PlanarConvexCurve.unitDir (c * Real.log (s / 2))) (Ici 2) := by
  let C : ℝ≥0 := ⟨Real.sqrt (1 + c ^ 2), Real.sqrt_nonneg _⟩
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Ici 2)
    (fun r hr ↦ (hasDerivAt_radialLogSpiral (by linarith [mem_Ici.mp hr])).hasDerivWithinAt) ?_
  intro r _
  have hsq : ‖PlanarConvexCurve.unitDir (c * Real.log (r / 2)) +
      c • PlanarConvexCurve.rot90 (PlanarConvexCurve.unitDir (c * Real.log (r / 2)))‖ ^ 2 =
      1 + c ^ 2 := by
    rw [PlanarConvexCurve.norm_sq_eq_coords]
    simp only [PlanarConvexCurve.rot90_unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PlanarConvexCurve.unitDir_zero_coord, PlanarConvexCurve.unitDir_one_coord,
      Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one,
      zero_sub]
    linear_combination Real.cos_sq_add_sin_sq (c * Real.log (r / 2)) +
      c ^ 2 * Real.cos_sq_add_sin_sq (c * Real.log (r / 2))
  have hnorm : ‖PlanarConvexCurve.unitDir (c * Real.log (r / 2)) +
      c • PlanarConvexCurve.rot90 (PlanarConvexCurve.unitDir (c * Real.log (r / 2)))‖ =
      Real.sqrt (1 + c ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  exact NNReal.coe_le_coe.mp (by rw [coe_nnNorm, hnorm]; exact le_rfl)

/-- Constructive existence for $\sigma > 2$: there exists a closed finite-length isotropically
blocking barrier $Z$ for $(B_1(0), \sigma)$ disjoint from $B_1(0)$. -/
theorem exists_blocking_of_two_lt {σ : ℝ} (hσ : 2 < σ) :
    ∃ Z : Set (EuclideanSpace ℝ (Fin 2)),
      IsClosed Z ∧ Z ∩ Metric.ball 0 1 = ∅ ∧ IsIsotropicBlocking (Metric.ball 0 1) Z σ := by
  have hσ2_pos : 0 < σ ^ 2 - 4 := by nlinarith
  let k : ℝ := 2 / Real.sqrt (σ ^ 2 - 4)
  have hk_pos : 0 < k := div_pos zero_lt_two (Real.sqrt_pos.mpr hσ2_pos)
  let Rmax : ℝ := 2 * Real.exp (k * Real.pi)
  let βpos : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ r • PlanarConvexCurve.unitDir (k⁻¹ * Real.log (r / 2))
  let βneg : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ r • PlanarConvexCurve.unitDir ((-k⁻¹) * Real.log (r / 2))
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := βpos '' Icc 2 Rmax ∪ βneg '' Icc 2 Rmax
  have hspeed_sq : 1 + k⁻¹ ^ 2 = (σ / 2) ^ 2 := by
    dsimp [k]
    rw [inv_div, div_pow, Real.sq_sqrt hσ2_pos.le]
    ring
  have hspeed : Real.sqrt (1 + k⁻¹ ^ 2) = σ / 2 := by
    rw [hspeed_sq, Real.sqrt_sq (by linarith)]
  have hspeed_neg : Real.sqrt (1 + (-k⁻¹) ^ 2) = σ / 2 := by
    rw [neg_sq, hspeed]
  let C_half : ℝ≥0 := ⟨σ / 2, by linarith⟩
  have hC_pos : (⟨Real.sqrt (1 + k⁻¹ ^ 2), Real.sqrt_nonneg _⟩ : ℝ≥0) = C_half :=
    Subtype.ext hspeed
  have hC_neg : (⟨Real.sqrt (1 + (-k⁻¹) ^ 2), Real.sqrt_nonneg _⟩ : ℝ≥0) = C_half :=
    Subtype.ext hspeed_neg
  have hlip_pos : LipschitzOnWith C_half βpos (Ici 2) :=
    hC_pos ▸ lipschitzOnWith_radialLogSpiral k⁻¹
  have hlip_neg : LipschitzOnWith C_half βneg (Ici 2) :=
    hC_neg ▸ lipschitzOnWith_radialLogSpiral (-k⁻¹)
  have hZ_compact : IsCompact Z :=
    (isCompact_Icc.image_of_continuousOn
      (hlip_pos.continuousOn.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn
        (hlip_neg.continuousOn.mono Icc_subset_Ici_self))
  have hZ_norm_ge : ∀ z ∈ Z, 2 ≤ ‖z‖ := by
    rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · dsimp [βpos]
      rw [norm_smul, PlanarConvexCurve.norm_unitDir, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hr.1])]
      exact hr.1
    · dsimp [βneg]
      rw [norm_smul, PlanarConvexCurve.norm_unitDir, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hr.1])]
      exact hr.1
  have hZ_disj : Z ∩ Metric.ball 0 1 = ∅ := by
    ext z
    simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_empty_iff_false, iff_false]
    rintro ⟨hzZ, hlt⟩
    linarith [hZ_norm_ge z hzZ]
  have hZ_fin : μH[1] Z < ⊤ := by
    have h1 : μH[1] (βpos '' Icc 2 Rmax) < ⊤ := by
      calc
        μH[1] (βpos '' Icc 2 Rmax)
            ≤ (C_half : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc (2 : ℝ) Rmax) :=
              (hlip_pos.mono Icc_subset_Ici_self).hausdorffMeasure_image_le zero_le_one
        _ < ⊤ := by
              rw [ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
              exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    have h2 : μH[1] (βneg '' Icc 2 Rmax) < ⊤ := by
      calc
        μH[1] (βneg '' Icc 2 Rmax)
            ≤ (C_half : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc (2 : ℝ) Rmax) :=
              (hlip_neg.mono Icc_subset_Ici_self).hausdorffMeasure_image_le zero_le_one
        _ < ⊤ := by
              rw [ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
              exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  -- Trapping via G(x) = ‖x‖ - 2 exp(k arccos(x₀ / max(1, ‖x‖)))
  let G : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ‖x‖ - 2 * Real.exp (k * Real.arccos (x 0 / max 1 ‖x‖))
  have hG_cont : Continuous G := by
    have hcoord0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := by
      have heq0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
          fun x ↦ inner ℝ x PlanarConvexCurve.e1Vec := by
        ext x
        rw [PlanarConvexCurve.inner_eq_coords, PlanarConvexCurve.e1Vec_zero,
          PlanarConvexCurve.e1Vec_one]
        ring
      rw [heq0]
      exact continuous_id.inner continuous_const
    have hmax : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ max (1 : ℝ) ‖x‖ :=
      continuous_const.max continuous_norm
    have hmax_ne : ∀ x : EuclideanSpace ℝ (Fin 2), max (1 : ℝ) ‖x‖ ≠ 0 :=
      fun x ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖))
    have hquot : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / max 1 ‖x‖ :=
      hcoord0.div hmax hmax_ne
    exact continuous_norm.sub
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (Real.continuous_arccos.comp hquot))))
  have hG_zero_mem_Z : ∀ x, G x = 0 → x ∈ Z := by
    intro x hGx
    have hnorm_eq : ‖x‖ = 2 * Real.exp (k * Real.arccos (x 0 / max 1 ‖x‖)) :=
      sub_eq_zero.mp hGx
    have harccos_nn : 0 ≤ Real.arccos (x 0 / max 1 ‖x‖) := Real.arccos_nonneg _
    have harccos_le : Real.arccos (x 0 / max 1 ‖x‖) ≤ Real.pi := Real.arccos_le_pi _
    have hnorm_ge2 : 2 ≤ ‖x‖ := by
      rw [hnorm_eq]
      have hexp : 1 ≤ Real.exp (k * Real.arccos (x 0 / max 1 ‖x‖)) :=
        Real.one_le_exp (mul_nonneg hk_pos.le harccos_nn)
      linarith
    have hnorm_le_R : ‖x‖ ≤ Rmax := by
      rw [hnorm_eq]
      dsimp [Rmax]
      gcongr
    have hmax_eq : max 1 ‖x‖ = ‖x‖ := max_eq_right (by linarith)
    rw [hmax_eq] at hnorm_eq
    let θ := Real.arccos (x 0 / ‖x‖)
    let r := ‖x‖
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hx0_bounds : -r ≤ x 0 ∧ x 0 ≤ r := by
      have hsq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := PlanarConvexCurve.norm_sq_eq_coords x
      have h1_nn : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
      have h0_le : x 0 ^ 2 ≤ r ^ 2 := by linarith
      exact abs_le_of_sq_le_sq' h0_le hr_pos.le
    have hdiv_mem : x 0 / r ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, div_le_iff₀ hr_pos, le_div_iff₀ hr_pos]
      exact ⟨by linarith [hx0_bounds.1], by linarith [hx0_bounds.2]⟩
    have hx0 : x 0 = r * Real.cos θ := by
      have hc := Real.cos_arccos hdiv_mem.1 hdiv_mem.2
      dsimp [θ, r] at hc ⊢
      rw [hc]
      field_simp [hr_pos.ne']
    have hx1_sq : x 1 ^ 2 = (r * Real.sin θ) ^ 2 := by
      have hsq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := PlanarConvexCurve.norm_sq_eq_coords x
      have hcs := Real.cos_sq_add_sin_sq θ
      rw [hx0] at hsq
      calc
        x 1 ^ 2 = r ^ 2 - (r * Real.cos θ) ^ 2 := by linarith
        _ = r ^ 2 * (1 - Real.cos θ ^ 2) := by ring
        _ = r ^ 2 * Real.sin θ ^ 2 := by
              rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [hcs]]
        _ = (r * Real.sin θ) ^ 2 := by ring
    have hlog_r : k⁻¹ * Real.log (r / 2) = θ := by
      have hr2 : r / 2 = Real.exp (k * θ) := by dsimp [r, θ]; linarith [hnorm_eq]
      rw [hr2, Real.log_exp]
      field_simp [hk_pos.ne']
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1_sq with hx1 | hx1
    · left
      refine ⟨r, ⟨hnorm_ge2, hnorm_le_R⟩, ?_⟩
      dsimp [βpos]
      rw [hlog_r]
      apply PlanarConvexCurve.ext_coords
      · simp [PlanarConvexCurve.unitDir_zero_coord, hx0]
      · simp [PlanarConvexCurve.unitDir_one_coord, hx1]
    · right
      refine ⟨r, ⟨hnorm_ge2, hnorm_le_R⟩, ?_⟩
      dsimp [βneg]
      have hneg_log : (-k⁻¹) * Real.log (r / 2) = -θ := by linarith [hlog_r]
      rw [hneg_log]
      apply PlanarConvexCurve.ext_coords
      · simp [PlanarConvexCurve.unitDir_zero_coord, Real.cos_neg, hx0]
      · simp [PlanarConvexCurve.unitDir_one_coord, Real.sin_neg, hx1]
  have hcum_bdd : Bornology.IsBounded (cumulativeBurnedRegion (Metric.ball 0 1) Z) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := Rmax)).subset ?_
    rintro y ⟨_, ⟨t, rfl⟩, _, ⟨_, rfl⟩, hy_notZ, hy_time⟩
    have hy_ne_top : obstacleMinTimeENN (Metric.ball 0 1) Z y < ⊤ :=
      lt_of_le_of_lt hy_time ENNReal.ofReal_lt_top
    have hne : (obstacleOriginCurves (Metric.ball 0 1) Z y).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [obstacleMinTimeENN_def, hemp] at hy_ne_top
    rcases hne with ⟨γ, ⟨K, hlip⟩, hγ0, hγ1, hγ_avoid⟩
    by_contra hy_out
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy_out
    have hG0 : G (γ 0) < 0 := by
      have hg0 : ‖γ 0‖ < 1 := by simpa [dist_zero_right] using hγ0
      have hexp : 1 ≤ Real.exp (k * Real.arccos (γ 0 0 / max 1 ‖γ 0‖)) :=
        Real.one_le_exp (mul_nonneg hk_pos.le (Real.arccos_nonneg _))
      dsimp [G]
      linarith
    have hG1 : 0 < G (γ 1) := by
      rw [hγ1]
      have hexp : Real.exp (k * Real.arccos (y 0 / max 1 ‖y‖)) ≤ Real.exp (k * Real.pi) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) hk_pos.le)
      dsimp [G, Rmax] at hy_out ⊢
      linarith
    have hcont_Gγ : ContinuousOn (G ∘ γ) (Icc 0 1) :=
      hG_cont.comp_continuousOn hlip.continuousOn
    obtain ⟨τ, hτ_Icc, hGτ⟩ :=
      intermediate_value_Icc zero_le_one hcont_Gγ ⟨hG0.le, hG1.le⟩
    have hmemZ : γ τ ∈ Z := hG_zero_mem_Z (γ τ) hGτ
    rcases eq_or_lt_of_le hτ_Icc.2 with rfl | hτ_lt1
    · exact hy_notZ (hγ1 ▸ hmemZ)
    · exact hγ_avoid τ ⟨hτ_Icc.1, hτ_lt1⟩ hmemZ
  have hadm : IsIsotropicAdmissible (Metric.ball 0 1) Z σ := by
    refine ⟨by linarith, fun t ht ↦ ?_⟩
    have hcl := norm_le_of_mem_burned_ball (Z := Z) (R := 1) ht
    by_cases ht1 : t < 1
    · have hemp : Z ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z t) = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hzZ, hzCl⟩
        have hz_le : ‖z‖ ≤ 1 + t := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hcl hzCl
        linarith [hZ_norm_ge z hzZ]
      simp [hemp]
    · have ht1_ge : 1 ≤ t := not_lt.mp ht1
      have hsub : Z ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z t) ⊆
          βpos '' Icc 2 (t + 1) ∪ βneg '' Icc 2 (t + 1) := by
        rintro z ⟨hzZ, hzCl⟩
        have hz_le : ‖z‖ ≤ t + 1 := by
          have h1 := hcl hzCl
          simp only [Metric.mem_closedBall, dist_zero_right] at h1
          linarith
        rcases hzZ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · left
          refine ⟨r, ⟨hr.1, ?_⟩, rfl⟩
          have hnr : ‖βpos r‖ = r := by
            dsimp [βpos]
            rw [norm_smul, PlanarConvexCurve.norm_unitDir, mul_one, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hr.1])]
          linarith
        · right
          refine ⟨r, ⟨hr.1, ?_⟩, rfl⟩
          have hnr : ‖βneg r‖ = r := by
            dsimp [βneg]
            rw [norm_smul, PlanarConvexCurve.norm_unitDir, mul_one, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hr.1])]
          linarith
      have hChalf_enn : (C_half : ℝ≥0∞) = ENNReal.ofReal (σ / 2) :=
        (ENNReal.ofReal_eq_coe_nnreal (by linarith)).symm
      have hb_pos : μH[1] (βpos '' Icc 2 (t + 1)) ≤ ENNReal.ofReal (σ / 2 * (t - 1)) := by
        calc
          μH[1] (βpos '' Icc 2 (t + 1))
              ≤ (C_half : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc (2 : ℝ) (t + 1)) :=
                (hlip_pos.mono Icc_subset_Ici_self).hausdorffMeasure_image_le zero_le_one
          _ = ENNReal.ofReal (σ / 2 * (t - 1)) := by
                rw [ENNReal.rpow_one, hChalf_enn, MeasureTheory.hausdorffMeasure_real,
                  Real.volume_Icc, show t + 1 - 2 = t - 1 by ring,
                  ← ENNReal.ofReal_mul (by linarith)]
      have hb_neg : μH[1] (βneg '' Icc 2 (t + 1)) ≤ ENNReal.ofReal (σ / 2 * (t - 1)) := by
        calc
          μH[1] (βneg '' Icc 2 (t + 1))
              ≤ (C_half : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc (2 : ℝ) (t + 1)) :=
                (hlip_neg.mono Icc_subset_Ici_self).hausdorffMeasure_image_le zero_le_one
          _ = ENNReal.ofReal (σ / 2 * (t - 1)) := by
                rw [ENNReal.rpow_one, hChalf_enn, MeasureTheory.hausdorffMeasure_real,
                  Real.volume_Icc, show t + 1 - 2 = t - 1 by ring,
                  ← ENNReal.ofReal_mul (by linarith)]
      calc
        μH[1] (Z ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z t))
            ≤ μH[1] (βpos '' Icc 2 (t + 1) ∪ βneg '' Icc 2 (t + 1)) := measure_mono hsub
        _ ≤ μH[1] (βpos '' Icc 2 (t + 1)) + μH[1] (βneg '' Icc 2 (t + 1)) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (σ / 2 * (t - 1)) + ENNReal.ofReal (σ / 2 * (t - 1)) :=
            add_le_add hb_pos hb_neg
        _ = ENNReal.ofReal (σ * (t - 1)) := by
            rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
            congr 1
            ring
        _ ≤ ENNReal.ofReal (σ * t) := ENNReal.ofReal_le_ofReal (by nlinarith)
  exact ⟨Z, hZ_compact.isClosed, hZ_disj, hadm, hZ_fin, hcum_bdd⟩

private lemma exists_blocking_iff_unitBall {R₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : R₀.Nonempty) (hopen : IsOpen R₀) (hbdd : Bornology.IsBounded R₀) (σ : ℝ) :
    (∃ Z, IsIsotropicBlocking R₀ Z σ) ↔
      (∃ Z, IsIsotropicBlocking (Metric.ball 0 1) Z σ) := by
  constructor
  · rintro ⟨Z₀, hblk⟩
    rcases hne with ⟨x₀, hx₀⟩
    obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    have hblk_ball := (isIsotropicBlocking_mono_source hball_sub).2 hblk
    have hblk_tr := (isIsotropicBlocking_translate (-x₀)).2 hblk_ball
    have hvadd_ball : (-x₀) +ᵥ Metric.ball x₀ r₀ = Metric.ball 0 r₀ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
        have heq : -x₀ + z = z - x₀ := by abel
        rwa [vadd_eq_add, heq]
      · intro hy
        refine ⟨y + x₀, ?_, by dsimp; abel⟩
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hy ⊢
        simpa using hy
    rw [hvadd_ball] at hblk_tr
    have hblk_sc := (isIsotropicBlocking_scale (inv_pos.mpr hr₀_pos)).2 hblk_tr
    have hsmul_ball : r₀⁻¹ • Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ =
        Metric.ball 0 1 := by
      ext y
      simp only [mem_smul_set, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀_pos),
          inv_mul_lt_iff₀ hr₀_pos, mul_one]
        exact hz
      · intro hy
        refine ⟨r₀ • y, ?_, inv_smul_smul₀ hr₀_pos.ne' y⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
        nlinarith [norm_nonneg y]
    rw [hsmul_ball] at hblk_sc
    exact ⟨_, hblk_sc⟩
  · rintro ⟨Z₁, hblk₁⟩
    obtain ⟨r₁, hr₁_sub⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
    let R := max 1 (r₁ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR₀_sub : R₀ ⊆ Metric.ball 0 R :=
      hr₁_sub.trans (Metric.closedBall_subset_ball (lt_of_lt_of_le (lt_add_one r₁)
        (le_max_right _ _)))
    have hblk_R := (isIsotropicBlocking_scale hR_pos).2 hblk₁
    have hsmul_ball : R • Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = Metric.ball 0 R := by
      ext y
      simp only [mem_smul_set, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        nlinarith [norm_nonneg z]
      · intro hy
        refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR_pos.ne' y⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos),
          inv_mul_lt_iff₀ hR_pos, mul_one]
        exact hy
    rw [hsmul_ball] at hblk_R
    exact ⟨R • Z₁, (isIsotropicBlocking_mono_source hR₀_sub).2 hblk_R⟩

/-- Openness of admissible blocking speeds: if a nonempty open bounded set $R_0 \subseteq
\mathbb{R}^2$ admits a finite-length isotropically blocking barrier at speed $\sigma > 0$, then it
admits one at a strictly smaller speed $\sigma' \in (0, \sigma)$. -/
theorem exists_smaller_speed_of_open_blocking {R₀ Z₀ : Set (EuclideanSpace ℝ (Fin 2))} {σ : ℝ}
    (hne : R₀.Nonempty) (hopen : IsOpen R₀) (hbdd : Bornology.IsBounded R₀)
    (hblk₀ : IsIsotropicBlocking R₀ Z₀ σ) :
    ∃ (σ' : ℝ) (Z' : Set (EuclideanSpace ℝ (Fin 2))),
      0 < σ' ∧ σ' < σ ∧ IsIsotropicBlocking R₀ Z' σ' := by
  have hσ_pos : 0 < σ := hblk₀.1.1
  obtain ⟨Z₁, hblk₁⟩ := (exists_blocking_iff_unitBall hne hopen hbdd σ).mp ⟨Z₀, hblk₀⟩
  -- Step 1: B_1(0) \ Z₁ is dense in B_1(0) because μH[1] Z₁ < ⊤ implies μH[2] Z₁ = 0.
  have hZ₁_meas2 : μH[2] Z₁ = 0 := by
    rcases MeasureTheory.Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2) Z₁
      with h0 | htop
    · exact h0
    · exact absurd htop hblk₁.2.1.ne
  have hball_in_cl0 : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      closure (isotropicBurnedRegion (Metric.ball 0 1) Z₁ 0) := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hx_norm : ‖x‖ < 1 := by simpa [dist_zero_right] using hx
    let δ' := min δ (1 - ‖x‖)
    have hδ'_pos : 0 < δ' := lt_min hδ (sub_pos.mpr hx_norm)
    have hsub_ball : Metric.ball x δ' ⊆ Metric.ball 0 1 := by
      intro y hy
      simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
      have htri : ‖y‖ ≤ ‖x‖ + dist y x := by
        simpa [dist_eq_norm] using norm_add_le x (y - x)
      linarith [min_le_right δ (1 - ‖x‖)]
    have hpos_m2 : 0 < μH[2] (Metric.ball x δ') := by
      have hpos := Metric.isOpen_ball.measure_pos
        μH[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))]
        ⟨x, Metric.mem_ball_self hδ'_pos⟩
      rwa [finrank_euclideanSpace_fin, Nat.cast_two] at hpos
    have hnot_sub : ¬(Metric.ball x δ' ⊆ Z₁) := by
      intro hsubZ
      have hle := measure_mono (μ := μH[2]) hsubZ
      rw [hZ₁_meas2] at hle
      exact not_lt_of_ge hle hpos_m2
    obtain ⟨y, hy_ball, hy_notZ⟩ := Set.not_subset.mp hnot_sub
    refine ⟨y, ⟨hy_notZ, ?_⟩, ?_⟩
    · let γconst : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ y
      have hmem_c : γconst ∈ obstacleOriginCurves (Metric.ball 0 1) Z₁ y :=
        ⟨⟨0, (LipschitzWith.const y).lipschitzOnWith⟩, hsub_ball hy_ball, rfl, fun _ _ ↦ hy_notZ⟩
      have hvar0 : eVariationOn γconst (Icc 0 1) = 0 := by
        simp [γconst, eVariationOn]
      have hle_c : obstacleMinTimeENN (Metric.ball 0 1) Z₁ y ≤ eVariationOn γconst (Icc 0 1) := by
        rw [obstacleMinTimeENN_def]
        exact iInf₂_le γconst hmem_c
      simpa [hvar0] using hle_c
    · rw [dist_comm]
      exact lt_of_lt_of_le hy_ball (min_le_left _ _)
  have hZ₁_ball_zero : μH[1] (Z₁ ∩ Metric.ball 0 1) = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc
      μH[1] (Z₁ ∩ Metric.ball 0 1)
          ≤ μH[1] (Z₁ ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z₁ 0)) :=
            measure_mono (inter_subset_inter_right Z₁ hball_in_cl0)
      _ ≤ ENNReal.ofReal (σ * 0) := hblk₁.1.2 0 le_rfl
      _ = 0 := by simp
  -- Step 2: Dilate to Z₂ = (3/2) • Z₁ so μH[1] (Z₂ ∩ B_{3/2}(0)) = 0.
  let Z₂ : Set (EuclideanSpace ℝ (Fin 2)) := (3 / 2 : ℝ) • Z₁
  have hblk_32 : IsIsotropicBlocking (Metric.ball 0 (3 / 2)) Z₂ σ := by
    have hsc := (isIsotropicBlocking_scale (by norm_num : (0 : ℝ) < 3 / 2)).2 hblk₁
    have hsmul_b : (3 / 2 : ℝ) • Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        Metric.ball 0 (3 / 2) := by
      ext y
      simp only [mem_smul_set, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith
      · intro hy
        refine ⟨(2 / 3 : ℝ) • y, ?_, by module⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith
    rwa [hsmul_b] at hsc
  have hZ₂_ball_zero : μH[1] (Z₂ ∩ Metric.ball 0 (3 / 2)) = 0 := by
    have hset : Z₂ ∩ Metric.ball 0 (3 / 2) = (3 / 2 : ℝ) • (Z₁ ∩ Metric.ball 0 1) := by
      ext y
      simp only [Z₂, mem_inter_iff, mem_smul_set, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hy
        linarith
      · rintro ⟨z, ⟨hz, hz_b⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith
    rw [hset, MeasureTheory.Measure.hausdorffMeasure_smul₀ zero_le_one (by norm_num),
      hZ₁_ball_zero, smul_zero]
  -- Step 3: Every y ∈ R^{Z₂}_{B₁(0)}(t) with ‖y‖ > 5/4 has u^{Z₂}_{B_{3/2}(0)}(y) ≤ t - 1/4.
  have hdelay : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      y ∈ isotropicBurnedRegion (Metric.ball 0 1) Z₂ t → 5 / 4 < ‖y‖ →
        1 / 4 ≤ t ∧ y ∈ isotropicBurnedRegion (Metric.ball 0 (3 / 2)) Z₂ (t - 1 / 4) := by
    intro t y hy hy_norm
    have hadd_le : ENNReal.ofReal (1 / 4) +
        obstacleMinTimeENN (Metric.ball 0 (3 / 2)) Z₂ y ≤
        obstacleMinTimeENN (Metric.ball 0 1) Z₂ y := by
      rw [obstacleMinTimeENN_def (Metric.ball 0 1)]
      refine le_iInf₂ fun γ hγ ↦ ?_
      rcases hγ.1 with ⟨K, hlip⟩
      have hg0 : ‖γ 0‖ < 1 := by simpa [dist_zero_right] using hγ.2.1
      have hg1 : 5 / 4 < ‖γ 1‖ := by rwa [hγ.2.2.1]
      have hcont_n : ContinuousOn (fun τ ↦ ‖γ τ‖) (Icc 0 1) :=
        continuous_norm.comp_continuousOn hlip.continuousOn
      have h54 : (5 / 4 : ℝ) ∈ Icc ‖γ 0‖ ‖γ 1‖ := ⟨by linarith, by linarith⟩
      obtain ⟨τ₁, hτ₁_Icc, hτ₁_norm⟩ :=
        intermediate_value_Icc zero_le_one hcont_n h54
      dsimp at hτ₁_norm
      have hτ₁_lt1 : τ₁ < 1 := by
        rcases eq_or_lt_of_le hτ₁_Icc.2 with rfl | hlt
        · linarith
        · exact hlt
      have hsplit := eVariationOn.Icc_add_Icc γ (s := univ) hτ₁_Icc.1 hτ₁_Icc.2 (mem_univ _)
      simp only [univ_inter] at hsplit
      rw [← hsplit]
      have hpart1 : ENNReal.ofReal (1 / 4) ≤ eVariationOn γ (Icc 0 τ₁) := by
        have htri : 1 / 4 ≤ dist (γ 0) (γ τ₁) := by
          have h1 : ‖γ τ₁‖ ≤ ‖γ 0‖ + ‖γ τ₁ - γ 0‖ := by
            simpa [add_sub_cancel] using norm_add_le (γ 0) (γ τ₁ - γ 0)
          rw [dist_comm, dist_eq_norm]
          linarith
        have hed0 : edist (γ 0) (γ τ₁) ≤ eVariationOn γ (Icc 0 τ₁) :=
          eVariationOn.edist_le γ ⟨le_rfl, hτ₁_Icc.1⟩ ⟨hτ₁_Icc.1, le_rfl⟩
        rw [edist_dist] at hed0
        exact (ENNReal.ofReal_le_ofReal htri).trans hed0
      let φ_reparam : ℝ → ℝ := fun s ↦ τ₁ + (1 - τ₁) * s
      let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := γ ∘ φ_reparam
      let Cφ : ℝ≥0 := ⟨1 - τ₁, by linarith⟩
      have hφ_lip : LipschitzWith Cφ φ_reparam := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a b
        simp only [φ_reparam, Cφ, Real.dist_eq]
        rw [show τ₁ + (1 - τ₁) * a - (τ₁ + (1 - τ₁) * b) = (1 - τ₁) * (a - b) by ring,
          abs_mul, abs_of_nonneg (by linarith)]
        rfl
      have hγ₂_lip : LipschitzOnWith (K * Cφ) γ₂ (Icc 0 1) :=
        hlip.comp hφ_lip.lipschitzOnWith (fun s hs ↦
          ⟨by nlinarith [hτ₁_Icc.1, hs.1], by nlinarith [hτ₁_Icc.1, hs.2]⟩)
      have hγ₂_mem : γ₂ ∈ obstacleOriginCurves (Metric.ball 0 (3 / 2)) Z₂ y := by
        refine ⟨⟨_, hγ₂_lip⟩, ?_, ?_, ?_⟩
        · dsimp [γ₂, φ_reparam]
          simp only [mul_zero, add_zero, Metric.mem_ball, dist_zero_right]
          linarith
        · dsimp [γ₂, φ_reparam]
          rw [show τ₁ + (1 - τ₁) * 1 = 1 by ring, hγ.2.2.1]
        · intro s hs
          exact hγ.2.2.2 (φ_reparam s)
            ⟨by dsimp [φ_reparam]; nlinarith [hτ₁_Icc.1, hs.1],
              by dsimp [φ_reparam]; nlinarith [hτ₁_lt1, hs.2]⟩
      have hφ_mono : MonotoneOn φ_reparam (Icc 0 1) :=
        fun a _ b _ hab ↦ by dsimp [φ_reparam]; nlinarith
      have hφ_img : φ_reparam '' Icc 0 1 = Icc τ₁ 1 := by
        ext u
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨by dsimp [φ_reparam]; nlinarith [hs.1], by dsimp [φ_reparam]; nlinarith [hs.2]⟩
        · intro hu
          refine ⟨(u - τ₁) / (1 - τ₁), ⟨div_nonneg (by linarith [hu.1]) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith [hu.2])⟩, ?_⟩
          dsimp [φ_reparam]
          field_simp [sub_ne_zero.mpr hτ₁_lt1.ne']
          ring
      have hpart2 : obstacleMinTimeENN (Metric.ball 0 (3 / 2)) Z₂ y ≤
          eVariationOn γ (Icc τ₁ 1) := by
        calc
          obstacleMinTimeENN (Metric.ball 0 (3 / 2)) Z₂ y
              ≤ eVariationOn γ₂ (Icc 0 1) := by
                rw [obstacleMinTimeENN_def]
                exact iInf₂_le γ₂ hγ₂_mem
          _ = eVariationOn γ (Icc τ₁ 1) := by
              rw [eVariationOn.comp_eq_of_monotoneOn γ φ_reparam hφ_mono, hφ_img]
      exact add_le_add hpart1 hpart2
    have hcomb := hadd_le.trans hy.2
    have ht_pos : 0 ≤ t := by
      by_contra! ht_neg
      rw [ENNReal.ofReal_of_nonpos ht_neg.le] at hcomb
      have hpos_q : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := by norm_num
      exact not_lt_of_ge hcomb (lt_of_lt_of_le hpos_q le_self_add)
    have ht_ge : 1 / 4 ≤ t := by
      have h1 : ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal t := le_self_add.trans hcomb
      exact (ENNReal.ofReal_le_ofReal_iff ht_pos).mp h1
    refine ⟨ht_ge, hy.1, ?_⟩
    have hsplit_t : ENNReal.ofReal t = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (t - 1 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by linarith)]
      ring_nf
    rw [hsplit_t] at hcomb
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hcomb
  -- Step 4: Choose σ' ∈ (0, σ) and verify IsIsotropicBlocking (Metric.ball 0 1) Z₂ σ'.
  let L : ℝ := (μH[1] Z₂).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hZ₂_eq_L : μH[1] Z₂ = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hblk_32.2.1.ne).symm
  let T : ℝ := (L + 1) / σ + 1
  have hT_gt1 : 1 < T := by
    dsimp [T]
    have hpos : 0 < (L + 1) / σ := div_pos (by linarith) hσ_pos
    linarith
  let σ' : ℝ := σ * (1 - 1 / (4 * T))
  have hσ'_pos : 0 < σ' := by
    dsimp [σ']
    have h4T : 1 < 4 * T := by linarith
    exact mul_pos hσ_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr h4T))
  have hσ'_lt : σ' < σ := by
    dsimp [σ']
    have hpos : 0 < σ * (1 / (4 * T)) := mul_pos hσ_pos (div_pos zero_lt_one (by linarith))
    linarith
  have hblk_Z₂ : IsIsotropicBlocking (Metric.ball 0 1) Z₂ σ' := by
    refine ⟨⟨hσ'_pos, fun t ht ↦ ?_⟩, hblk_32.2.1, ?_⟩
    · by_cases ht_q : t < 1 / 4
      · have hcl := norm_le_of_mem_burned_ball (Z := Z₂) (R := 1) ht
        have hsub : Z₂ ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z₂ t) ⊆
            Z₂ ∩ Metric.ball 0 (3 / 2) :=
          inter_subset_inter_right Z₂ (hcl.trans (Metric.closedBall_subset_ball (by linarith)))
        have hzero : μH[1] (Z₂ ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z₂ t)) = 0 :=
          nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hZ₂_ball_zero)
        simp [hzero]
      · have ht_q_ge : 1 / 4 ≤ t := not_lt.mp ht_q
        by_cases ht_T : t ≤ T
        · have hsub_cl : closure (isotropicBurnedRegion (Metric.ball 0 1) Z₂ t) ⊆
              Metric.ball 0 (3 / 2) ∪
                closure (isotropicBurnedRegion (Metric.ball 0 (3 / 2)) Z₂ (t - 1 / 4)) := by
            intro x hx
            by_cases hx_in : x ∈ Metric.ball 0 (3 / 2)
            · exact Or.inl hx_in
            · right
              have hx_norm : 3 / 2 ≤ ‖x‖ := by
                simpa [Metric.mem_ball, dist_zero_right] using hx_in
              rw [Metric.mem_closure_iff] at hx ⊢
              intro δ hδ
              obtain ⟨y, hy_mem, hy_dist⟩ := hx (min δ (1 / 8)) (lt_min hδ (by norm_num))
              have hy_norm : 5 / 4 < ‖y‖ := by
                have htri : ‖x‖ ≤ ‖y‖ + dist x y := by
                  simpa [dist_eq_norm] using norm_add_le y (x - y)
                linarith [min_le_right δ (1 / 8)]
              exact ⟨y, (hdelay t y hy_mem hy_norm).2,
                lt_of_lt_of_le hy_dist (min_le_left _ _)⟩
          have hsub_inter : Z₂ ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z₂ t) ⊆
              (Z₂ ∩ Metric.ball 0 (3 / 2)) ∪
                (Z₂ ∩ closure (isotropicBurnedRegion (Metric.ball 0 (3 / 2)) Z₂ (t - 1 / 4))) := by
            intro x ⟨hxZ, hxCl⟩
            rcases hsub_cl hxCl with h1 | h2
            · exact Or.inl ⟨hxZ, h1⟩
            · exact Or.inr ⟨hxZ, h2⟩
          have hineq : σ * (t - 1 / 4) ≤ σ' * t := by
            have hdiv_le : t / (4 * T) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]
              linarith
            have ht_factor : t - 1 / 4 ≤ (1 - 1 / (4 * T)) * t := by
              have hexp : (1 - 1 / (4 * T)) * t = t - t / (4 * T) := by ring
              linarith
            calc
              σ * (t - 1 / 4) ≤ σ * ((1 - 1 / (4 * T)) * t) :=
                mul_le_mul_of_nonneg_left ht_factor hσ_pos.le
              _ = σ' * t := by dsimp [σ']; ring
          calc
            μH[1] (Z₂ ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z₂ t))
                ≤ μH[1] (Z₂ ∩ Metric.ball 0 (3 / 2)) +
                    μH[1] (Z₂ ∩ closure (isotropicBurnedRegion (Metric.ball 0 (3 / 2)) Z₂
                      (t - 1 / 4))) :=
                  (measure_mono hsub_inter).trans (measure_union_le _ _)
            _ = μH[1] (Z₂ ∩ closure (isotropicBurnedRegion (Metric.ball 0 (3 / 2)) Z₂
                  (t - 1 / 4))) := by rw [hZ₂_ball_zero, zero_add]
            _ ≤ ENNReal.ofReal (σ * (t - 1 / 4)) := hblk_32.1.2 (t - 1 / 4) (by linarith)
            _ ≤ ENNReal.ofReal (σ' * t) := ENNReal.ofReal_le_ofReal hineq
        · have ht_T_gt : T < t := not_le.mp ht_T
          have hL_le : L ≤ σ' * t := by
            have h1 : σ * (T - 1) = L + 1 := by
              dsimp [T]
              field_simp [hσ_pos.ne']
              ring
            have h2 : σ * (T - 1 / 4) = σ' * T := by
              dsimp [σ']
              field_simp [(by linarith : (4 * T) ≠ 0)]
            have h3 : L < σ' * T := by linarith
            have h4 : σ' * T ≤ σ' * t := mul_le_mul_of_nonneg_left ht_T_gt.le hσ'_pos.le
            linarith
          calc
            μH[1] (Z₂ ∩ closure (isotropicBurnedRegion (Metric.ball 0 1) Z₂ t))
                ≤ μH[1] Z₂ := measure_mono inter_subset_left
            _ = ENNReal.ofReal L := hZ₂_eq_L
            _ ≤ ENNReal.ofReal (σ' * t) := ENNReal.ofReal_le_ofReal hL_le
    · exact (isIsotropicBlocking_mono_source
        (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3 / 2))).2 hblk_32 |>.2.2
  obtain ⟨Z', hblk'⟩ := (exists_blocking_iff_unitBall hne hopen hbdd σ').mpr ⟨Z₂, hblk_Z₂⟩
  exact ⟨σ', Z', hσ'_pos, hσ'_lt, hblk'⟩

/-- Critical isotropic blocking speed $\bar{\sigma}_{\mathrm{iso}} := \inf \{ \sigma > 0 :
\exists Z,\; \mathrm{IsIsotropicBlocking}(B_1(0), Z, \sigma) \}$. -/
noncomputable def criticalBlockingSpeed : ℝ :=
  sInf {σ : ℝ | 0 < σ ∧ ∃ Z, IsIsotropicBlocking (Metric.ball 0 1) Z σ}

theorem criticalBlockingSpeed_def :
    criticalBlockingSpeed =
      sInf {σ : ℝ | 0 < σ ∧ ∃ Z, IsIsotropicBlocking (Metric.ball 0 1) Z σ} := by rfl

/-- Upper bound $\bar{\sigma}_{\mathrm{iso}} \le 2$. -/
theorem criticalBlockingSpeed_le_two : criticalBlockingSpeed ≤ 2 := by
  have hbdd : BddBelow {σ : ℝ | 0 < σ ∧ ∃ Z, IsIsotropicBlocking (Metric.ball 0 1) Z σ} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  by_contra! hgt
  let mid := (criticalBlockingSpeed + 2) / 2
  have h2_lt : 2 < mid := by dsimp [mid]; linarith
  obtain ⟨Z, _, _, hblk⟩ := exists_blocking_of_two_lt h2_lt
  have hle : criticalBlockingSpeed ≤ mid := csInf_le hbdd ⟨by linarith, Z, hblk⟩
  dsimp [mid] at hle
  linarith

/-- Critical-speed trichotomy for nonempty open bounded sets $R_0 \subseteq \mathbb{R}^2$ and the
singleton origin $\{0\}$. -/
theorem critical_speed_trichotomy {R₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : R₀.Nonempty) (hopen : IsOpen R₀) (hbdd : Bornology.IsBounded R₀) :
    (∀ σ : ℝ, 0 < σ → σ < criticalBlockingSpeed →
      (¬∃ Z, IsIsotropicBlocking R₀ Z σ) ∧
      (¬∃ Z, Z ∩ Metric.ball 0 1 = ∅ ∧ IsIsotropicBlocking {0} Z σ)) ∧
    (∀ σ : ℝ, criticalBlockingSpeed < σ →
      (∃ Z, IsIsotropicBlocking R₀ Z σ) ∧
      (∃ Z, IsIsotropicBlocking {0} Z σ)) ∧
    (¬∃ Z, IsIsotropicBlocking R₀ Z criticalBlockingSpeed) := by
  let S_adm := {σ : ℝ | 0 < σ ∧ ∃ Z, IsIsotropicBlocking (Metric.ball 0 1) Z σ}
  have hbdd_S : BddBelow S_adm := ⟨0, fun _ h ↦ h.1.le⟩
  have hne_S : S_adm.Nonempty := by
    obtain ⟨Z, _, _, hblk⟩ := exists_blocking_of_two_lt (by norm_num : (2 : ℝ) < 3)
    exact ⟨3, zero_lt_three, Z, hblk⟩
  have hcrit_nn : 0 ≤ criticalBlockingSpeed := Real.sInf_nonneg fun _ h ↦ h.1.le
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ_pos hσ_lt
    have hcrit_pos : 0 < criticalBlockingSpeed := lt_of_lt_of_le hσ_pos hσ_lt.le
    refine ⟨?_, ?_⟩
    · rintro ⟨Z, hblk⟩
      have hmem : σ ∈ S_adm :=
        ⟨hσ_pos, (exists_blocking_iff_unitBall hne hopen hbdd σ).mp ⟨Z, hblk⟩⟩
      exact not_le_of_gt hσ_lt (csInf_le hbdd_S hmem)
    · rintro ⟨Z, hdisj, hblk0⟩
      let ε := (1 - σ / criticalBlockingSpeed) / 2
      have hdiv_lt1 : σ / criticalBlockingSpeed < 1 := (div_lt_one hcrit_pos).mpr hσ_lt
      have hε_mem : ε ∈ Ioo (0 : ℝ) 1 :=
        ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith [div_pos hσ_pos hcrit_pos]⟩
      have hblk_ε := isIsotropicBlocking_ball_of_origin hdisj hblk0 hε_mem
      have hne_ε : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε).Nonempty :=
        ⟨0, Metric.mem_ball_self hε_mem.1⟩
      obtain ⟨Z₁, hblk₁⟩ :=
        (exists_blocking_iff_unitBall hne_ε Metric.isOpen_ball Metric.isBounded_ball _).mp
          ⟨Z, hblk_ε⟩
      have hmem : σ / (1 - ε) ∈ S_adm := ⟨hblk₁.1.1, Z₁, hblk₁⟩
      have hle_crit : criticalBlockingSpeed ≤ σ / (1 - ε) := csInf_le hbdd_S hmem
      have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_mem.2
      rw [le_div_iff₀ h1mε_pos] at hle_crit
      have hexpand : criticalBlockingSpeed * (1 - ε) = (criticalBlockingSpeed + σ) / 2 := by
        dsimp [ε]
        field_simp [hcrit_pos.ne']
        ring
      linarith
  · intro σ hσ_gt
    have hσ_pos : 0 < σ := lt_of_le_of_lt hcrit_nn hσ_gt
    obtain ⟨σ₁, ⟨_, Z₁, hblk₁⟩, hσ₁_lt⟩ := (csInf_lt_iff hbdd_S hne_S).mp hσ_gt
    have hblk₁_σ : IsIsotropicBlocking (Metric.ball 0 1) Z₁ σ := by
      refine ⟨⟨hσ_pos, fun t ht ↦ ?_⟩, hblk₁.2.1, hblk₁.2.2⟩
      exact (hblk₁.1.2 t ht).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    refine ⟨(exists_blocking_iff_unitBall hne hopen hbdd σ).mpr ⟨Z₁, hblk₁_σ⟩,
      Z₁, (isIsotropicBlocking_mono_source
        (singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))).2 hblk₁_σ⟩
  · rintro ⟨Z, hblk⟩
    obtain ⟨σ', Z', hσ'_pos, hσ'_lt, hblk'⟩ :=
      exists_smaller_speed_of_open_blocking hne hopen hbdd hblk
    have hmem : σ' ∈ S_adm :=
      ⟨hσ'_pos, (exists_blocking_iff_unitBall hne hopen hbdd σ').mp ⟨Z', hblk'⟩⟩
    exact not_le_of_gt hσ'_lt (csInf_le hbdd_S hmem)

end PaperLib.ObstacleReachability
