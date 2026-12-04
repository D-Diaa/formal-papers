module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.OseenEnergy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Critical Kato Bilinear Estimate and Small-Data Well-Posedness for 3D Navier–Stokes

This module proves the full Koch–Tataru / Xiao critical Kato bilinear estimate and the
unconditional Banach fixed-point / Picard contraction small-data well-posedness theorem for the
three-dimensional incompressible mild Navier–Stokes equations on `EuclideanSpace ℝ (Fin 3)` for
every `α ∈ (-1, 0]` and every horizon `T : ℝ≥0∞`:

1. **Far-cylinder Carleson estimate (`|y - x₀| ≥ 2 r`)**: for `x ∈ B(x₀, r)` and `t ∈ (0, r²)`,
   the Oseen kernel satisfies `|K_{jkl}(x - y, t - s)| ≲ r^{-4} (1 + ‖q‖)^{-4}` on every lattice
   ball `B(x₀ + (r / 2) q, r)`, yielding a uniform `L^∞` bound `≲ r^{-1} ‖u‖_X ‖v‖_X` and hence
   an `L²(B(x₀, r) × (0, r²), t^α dy dt)` bound (using `α > -1`).
2. **Near-cylinder Carleson estimate (`|y - x₀| < 2 r`)**: applying
   `bounded_forcing_weighted_energy_le` to the time- and space-truncated forcing
   `F_n(s, y) = 1_{(δ_n, r²)}(s) 1_{B(x₀, 2 r)}(y) u_k v_l`, bounding the heat-Duhamel pairing
   uniformly via `exists_lintegral_heatKernel_mul_le` and `double_ball_weighted_cauchySchwarz_kato`,
   and passing to `n → ∞` by dominated convergence and Fatou's lemma.
3. **Full critical Kato bilinear estimate**:
   `‖ℬ(u, v)‖_{X_{3 + 2α, T}} ≤ C ‖u‖_{X_{3 + 2α, T}} ‖v‖_{X_{3 + 2α, T}}` with `C > 0`
   independent of `T`.
4. **Mild Navier–Stokes equations**: `IsMildNavierStokesSolution`, exact critical parabolic
   scaling invariance (`\label{prop:uhc-ns-scaling}`(ii)), and non-vacuity / non-tautology
   witnesses.
5. **Unconditional small-data well-posedness** (`\label{thm:uhc-ns-well-ill-posed}`(i)):
   Picard iteration in `X_{3 + 2α, T}` yields a jointly measurable mild solution with
   `‖u‖_{X_{3 + 2α, T}} ≤ C ‖a‖_{3 + 2α, -1, T} ≤ R` for all `‖a‖_{3 + 2α, -1, T} ≤ δ`
   (with `δ, R, C > 0` independent of `T`), unique among all jointly measurable mild solutions in
   the closed ball of radius `R`.

## Main declarations

* `MeasureTheory.exists_vecKatoSolutionSeminorm_oseenBilinear_le`: the full critical Kato bilinear
  estimate `‖ℬ(u, v)‖_{X_{3 + 2α, T}} ≤ C ‖u‖_{X_{3 + 2α, T}} ‖v‖_{X_{3 + 2α, T}}` for
  `-1 < α ≤ 0`, with constant `C > 0` independent of `T`.
* `MeasureTheory.IsMildNavierStokesSolution`,
  `MeasureTheory.isMildNavierStokesSolution_criticalRescale_iff`,
  `MeasureTheory.witnesses_isMildNavierStokesSolution`.
* `MeasureTheory.exists_mildNavierStokes_smallData_wellPosedness`: unconditional existence and
  uniqueness of mild 3D Navier–Stokes solutions in `X_{3 + 2α, T}` for small data in
  `((−Δ)^{α/2} ℒ_{2, 3 + 2α})_T^{-1}` (`-1 < α ≤ 0`, all `T : ℝ≥0∞`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise Real

namespace MeasureTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma finrank_fin3 : finrank ℝ E3 = 3 := by simp

/-! ### 1. Far-cylinder pointwise and Carleson estimates -/

/-- On a parabolic box `B(x₀, r) × (0, r²)`, the far-field Oseen integral over `(ball x₀ (2 * r))ᶜ`
is uniformly bounded by `C * r⁻¹ * M_u * M_v` for `α ≤ 0`. -/
private lemma exists_far_oseen_pointwise_le :
    ∃ C > 0, ∀ {α : ℝ}, α ≤ 0 → ∀ {T : ℝ≥0∞} {u v : E3 → ℝ → ℝ},
      AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E3).prod volume) →
      AEStronglyMeasurable (Function.uncurry v) ((volume : Measure E3).prod volume) →
      katoSolutionSeminorm α T u ≠ ⊤ → katoSolutionSeminorm α T v ≠ ⊤ →
      ∀ (j k l : Fin 3) (x₀ : E3) {r : ℝ}, 0 < r → ENNReal.ofReal (r ^ 2) < T →
      ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (0 : ℝ) (r ^ 2),
        |∫ s in Ioo (0 : ℝ) t, ∫ y in (ball x₀ (2 * r))ᶜ,
            oseenTensorKernel j k l (t - s) (x - y) * (u y s * v y s)| ≤
          C * r⁻¹ *
            ((katoSolutionSeminorm α T u).toReal * (katoSolutionSeminorm α T v).toReal) := by
  classical
  obtain ⟨CK, hCK, hK⟩ := exists_abs_oseenTensorKernel_le
  obtain ⟨Slat, hSlat_pos, hlat_sum⟩ := lattice_sum_le_cube
  refine ⟨4096 * CK * Slat, by positivity,
    fun {α} hα {T u v} hu hv huT hvT j k l x₀ {r} hr hrT x hx t ht ↦ ?_⟩
  set Mu : ℝ := (katoSolutionSeminorm α T u).toReal
  set Mv : ℝ := (katoSolutionSeminorm α T v).toReal
  have hMu_nn : 0 ≤ Mu := ENNReal.toReal_nonneg; have hMv_nn : 0 ≤ Mv := ENNReal.toReal_nonneg
  set K : ℝ → E3 → ℝ := fun s y ↦
    if s < t ∧ y ∉ ball x₀ (2 * r) then |oseenTensorKernel j k l (t - s) (x - y)| else 0
  have hKbound (q : Fin 3 → ℤ) (s : ℝ) (_hs : s ∈ Ioo (0 : ℝ) (r ^ 2)) (y : E3)
      (hy : y ∈ ball (x₀ + (r / 2) • WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))) r) :
      K s y ≤ (4096 * CK * r ^ (-4 : ℝ)) *
        (1 + ‖(WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ)) : E3)‖) ^ (-4 : ℝ) := by
    dsimp only [K]
    split_ifs with hcond
    · obtain ⟨hst, hyout⟩ := hcond
      set qv : E3 := WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))
      have hxy_ge_r : r ≤ ‖x - y‖ := by
        have hxlt : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
        have hyle : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hyout
        have htri := norm_sub_le (y - x) (x₀ - x)
        rw [show (y - x) - (x₀ - x) = y - x₀ by abel, norm_sub_rev x₀ x, norm_sub_rev y x] at htri
        linarith
      have hxy_ge_q : (r / 2) * ‖qv‖ - 2 * r ≤ ‖x - y‖ := by
        have hxlt : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
        have hylt : ‖y - (x₀ + (r / 2) • qv)‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
        have h1 : (r / 2) * ‖qv‖ = ‖(y - x + (x - x₀)) - (y - (x₀ + (r / 2) • qv))‖ := by
          rw [show (y - x + (x - x₀)) - (y - (x₀ + (r / 2) • qv)) = (r / 2) • qv by abel,
            norm_smul, Real.norm_of_nonneg (half_pos hr).le]
        have h2 : ‖(y - x + (x - x₀)) - (y - (x₀ + (r / 2) • qv))‖ ≤
            ‖y - x‖ + ‖x - x₀‖ + ‖y - (x₀ + (r / 2) • qv)‖ :=
          (norm_sub_le _ _).trans (by linarith [norm_add_le (y - x) (x - x₀)])
        rw [norm_sub_rev y x] at h2; linarith
      have hcomb : (r / 8) * (1 + ‖qv‖) ≤ ‖x - y‖ + Real.sqrt (t - s) := by
        have hsq : 0 ≤ Real.sqrt (t - s) := Real.sqrt_nonneg _
        linarith
      refine (hK j k l (sub_pos.mpr hst) (x - y)).trans ?_
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hcomb (by norm_num : (-4 : ℝ) ≤ 0)
      refine (mul_le_mul_of_nonneg_left hpow hCK.le).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hr.le (by positivity),
        show (8 : ℝ) ^ (-4 : ℝ) = (4096 : ℝ)⁻¹ by rw [Real.rpow_neg (by positivity)]; norm_num,
        div_eq_mul_inv, inv_inv]
      have hnn : 0 ≤ CK * r ^ (-4 : ℝ) * (1 + ‖qv‖) ^ (-4 : ℝ) := by positivity
      linarith
    · positivity
  have hlat := lintegral_lattice_tail_kato hα hu hv huT hvT x₀ hr hrT
    (A := 4096 * CK * r ^ (-4 : ℝ)) (by positivity) hlat_sum hKbound
  have houter : ENNReal.ofReal |∫ s in Ioo (0 : ℝ) t, ∫ y in (ball x₀ (2 * r))ᶜ,
        oseenTensorKernel j k l (t - s) (x - y) * (u y s * v y s)| ≤
      ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y : E3, ENNReal.ofReal (K s y * (|u y s| * |v y s|)) := by
    have h1 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ioo (0 : ℝ) t))
      (fun s ↦ ∫ y in (ball x₀ (2 * r))ᶜ, oseenTensorKernel j k l (t - s) (x - y) * (u y s * v y s))
    simp only [Real.eNorm_eq_ofReal_abs] at h1
    refine h1.trans ((setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
      (lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le)))
    have h2 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (ball x₀ (2 * r))ᶜ)
      (fun y : E3 ↦ oseenTensorKernel j k l (t - s) (x - y) * (u y s * v y s))
    simp only [Real.eNorm_eq_ofReal_abs] at h2
    refine h2.trans ?_
    rw [← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ (ball x₀ (2 * r))ᶜ
    · rw [indicator_of_mem hy]
      dsimp only [K]; split_ifs with hcond
      · rw [abs_mul, abs_mul]
      · exfalso; exact hcond ⟨hs.2, hy⟩
    · rw [indicator_of_notMem hy]; exact bot_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (mul_nonneg hMu_nn hMv_nn))).mp (houter.trans hlat)
  refine hreal.trans_eq ?_
  have hrpow : r ^ (-4 : ℝ) * r ^ (3 : ℝ) = r⁻¹ := by
    rw [← Real.rpow_add hr, show (-4 : ℝ) + 3 = -1 by norm_num, Real.rpow_neg_one]
  linear_combination (4096 * CK * Slat * (Mu * Mv)) * hrpow

/-- Carleson `L²` bound for the far-cylinder part of the Oseen–Duhamel operator on
`B(x₀, r) × (0, r²)` when `-1 < α ≤ 0`. -/
private lemma exists_far_oseen_carleson_le {α : ℝ} (hα_gt : -1 < α) (hα_le : α ≤ 0) :
    ∃ C > 0, ∀ {T : ℝ≥0∞} {u v : E3 → ℝ → ℝ},
      AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E3).prod volume) →
      AEStronglyMeasurable (Function.uncurry v) ((volume : Measure E3).prod volume) →
      katoSolutionSeminorm α T u ≠ ⊤ → katoSolutionSeminorm α T v ≠ ⊤ →
      ∀ (j k l : Fin 3) (x₀ : E3) {r : ℝ}, 0 < r → ENNReal.ofReal (r ^ 2) < T →
        ENNReal.ofReal (r ^ (-(2 * α + 3))) *
          ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
            ENNReal.ofReal (|∫ s in Ioo (0 : ℝ) t, ∫ y in (ball x₀ (2 * r))ᶜ,
              oseenTensorKernel j k l (t - s) (x - y) * (u y s * v y s)| ^ 2 * t ^ α) ≤
        ENNReal.ofReal (C * ((katoSolutionSeminorm α T u).toReal *
          (katoSolutionSeminorm α T v).toReal) ^ 2) := by
  obtain ⟨Cf, hCf, hfar⟩ := exists_far_oseen_pointwise_le
  set ω₃ : ℝ := volume.real (ball (0 : E3) 1)
  have hω₃ : 0 < ω₃ := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hα1 : 0 < α + 1 := by linarith
  refine ⟨Cf ^ 2 * ω₃ / (α + 1), by positivity,
    fun {T u v} hu hv huT hvT j k l x₀ {r} hr hrT ↦ ?_⟩
  set Mu : ℝ := (katoSolutionSeminorm α T u).toReal
  set Mv : ℝ := (katoSolutionSeminorm α T v).toReal
  have hMu_nn : 0 ≤ Mu := ENNReal.toReal_nonneg; have hMv_nn : 0 ≤ Mv := ENNReal.toReal_nonneg
  have hvol : volume (ball x₀ r) = ENNReal.ofReal (r ^ 3 * ω₃) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_fin3,
      ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [ω₃, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hint_t : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (t ^ α) =
      ENNReal.ofReal (r ^ (2 * α + 2) / (α + 1)) := by
    have hI := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r ^ 2) (r := α) hα_gt
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sq_nonneg r)).mp hI)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
    congr 1
    have hval := integral_rpow (a := 0) (b := r ^ 2) (r := α) (Or.inl hα_gt)
    rw [Real.zero_rpow hα1.ne', sub_zero, show (r ^ 2) ^ (α + 1) = r ^ (2 * α + 2) from by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring] at hval
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sq_nonneg r), hval]
  calc ENNReal.ofReal (r ^ (-(2 * α + 3))) *
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
          ENNReal.ofReal (|∫ s in Ioo (0 : ℝ) t, ∫ y in (ball x₀ (2 * r))ᶜ,
            oseenTensorKernel j k l (t - s) (x - y) * (u y s * v y s)| ^ 2 * t ^ α)
    _ ≤ ENNReal.ofReal (r ^ (-(2 * α + 3))) *
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ _ in ball x₀ r,
          ENNReal.ofReal ((Cf * r⁻¹ * (Mu * Mv)) ^ 2) * ENNReal.ofReal (t ^ α) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
          setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_) _
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.1.le _))
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hfar hα_le hu hv huT hvT j k l x₀ hr hrT x hx t ht) 2
    _ = ENNReal.ofReal (r ^ (-(2 * α + 3))) *
        (ENNReal.ofReal ((Cf * r⁻¹ * (Mu * Mv)) ^ 2) *
          ENNReal.ofReal (r ^ 3 * ω₃) * ENNReal.ofReal (r ^ (2 * α + 2) / (α + 1))) := by
        simp only [setLIntegral_const, hvol]
        rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop), hint_t]
        ring
    _ = ENNReal.ofReal (Cf ^ 2 * ω₃ / (α + 1) * (Mu * Mv) ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hrpow : r ^ (-(2 * α + 3)) * r ^ (-2 : ℝ) * r ^ (3 : ℝ) * r ^ (2 * α + 2) = 1 := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr,
            show -(2 * α + 3) + -2 + 3 + (2 * α + 2) = 0 by ring, Real.rpow_zero]
        have hinv2 : (r⁻¹) ^ 2 = r ^ (-2 : ℝ) := by
          rw [inv_pow, ← Real.rpow_natCast r 2, Real.rpow_neg hr.le]; norm_cast
        have hr3 : r ^ (3 : ℕ) = r ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hlhs : r ^ (-(2 * α + 3)) * ((Cf * r⁻¹ * (Mu * Mv)) ^ 2 * (r ^ 3 * ω₃) *
            (r ^ (2 * α + 2) / (α + 1))) =
            (Cf ^ 2 * ω₃ / (α + 1) * (Mu * Mv) ^ 2) *
              (r ^ (-(2 * α + 3)) * r ^ (-2 : ℝ) * r ^ (3 : ℝ) * r ^ (2 * α + 2)) := by
          rw [mul_pow, mul_pow, hinv2, hr3]; ring
        rw [hlhs, hrpow, mul_one]

/-! ### 2. Near-cylinder Carleson estimate via truncation and Fatou -/

/-- Carleson `L²` bound for the near-cylinder part (`y ∈ ball x₀ (2 * r)`) of the Oseen–Duhamel
operator on `B(x₀, r) × (0, r²)` when `α ≤ 0`. -/
private lemma exists_near_oseen_carleson_le :
    ∃ C > 0, ∀ {α : ℝ}, α ≤ 0 → ∀ {T : ℝ≥0∞} {u v : E3 → ℝ → ℝ},
      AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E3).prod volume) →
      AEStronglyMeasurable (Function.uncurry v) ((volume : Measure E3).prod volume) →
      katoSolutionSeminorm α T u ≠ ⊤ → katoSolutionSeminorm α T v ≠ ⊤ →
      ∀ (j k l : Fin 3) (x₀ : E3) {r : ℝ}, 0 < r → ENNReal.ofReal (r ^ 2) < T →
        ENNReal.ofReal (r ^ (-(2 * α + 3))) *
          ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
            ENNReal.ofReal (|∫ s in Ioo (0 : ℝ) t, ∫ y in ball x₀ (2 * r),
              oseenTensorKernel j k l (t - s) (x - y) * (u y s * v y s)| ^ 2 * t ^ α) ≤
        ENNReal.ofReal (C * ((katoSolutionSeminorm α T u).toReal *
          (katoSolutionSeminorm α T v).toReal) ^ 2) := by
  classical
  obtain ⟨CH, hCH, hheat⟩ := exists_lintegral_heatKernel_mul_le
  refine ⟨729 * CH, by positivity,
    fun {α} hα {T u v} hu hv huT hvT j k l x₀ {r} hr hrT ↦ ?_⟩
  set R : ℝ := r ^ 2
  have hR : 0 < R := sq_pos_of_pos hr
  set Mu : ℝ := (katoSolutionSeminorm α T u).toReal
  set Mv : ℝ := (katoSolutionSeminorm α T v).toReal
  have hMu_nn : 0 ≤ Mu := ENNReal.toReal_nonneg; have hMv_nn : 0 ≤ Mv := ENNReal.toReal_nonneg
  set δ : ℕ → ℝ := fun n ↦ R / ((n : ℝ) + 2)
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  set S_n : ℕ → Set (ℝ × E3) := fun n ↦ {p : ℝ × E3 | δ n < p.1 ∧ p.2 ∈ ball x₀ (2 * r)}
  have hS_n (n : ℕ) : MeasurableSet (S_n n) :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isOpen_ball.preimage continuous_snd).measurableSet
  set fn : ℕ → ℝ → E3 → ℝ := fun n s y ↦
    if δ n < s ∧ y ∈ ball x₀ (2 * r) then u y s * v y s else 0
  set wn : ℕ → ℝ → E3 → ℝ := fun n t x ↦
    ∫ s in Ioo (0 : ℝ) t, ∫ y : E3, oseenTensorKernel j k l (t - s) (x - y) * fn n s y
  set Hn : ℕ → ℝ → E3 → ℝ := fun n t x ↦
    ∫ s in Ioo (0 : ℝ) t, ∫ y : E3, TauCeti.heatKernel (t - s) (x - y) * fn n s y
  set w : ℝ → E3 → ℝ := fun t x ↦
    ∫ s in Ioo (0 : ℝ) t, ∫ y in ball x₀ (2 * r),
      oseenTensorKernel j k l (t - s) (x - y) * (u y s * v y s)
  have hfn_meas (n : ℕ) : AEStronglyMeasurable (fun p : ℝ × E3 ↦ fn n p.1 p.2)
      ((volume.restrict (Ioo (0 : ℝ) R)).prod volume) := by
    have hu_sw : AEStronglyMeasurable (fun p : ℝ × E3 ↦ u p.2 p.1)
        ((volume.restrict (Ioo (0 : ℝ) R)).prod volume) :=
      (hu.comp_measurePreserving Measure.measurePreserving_swap).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hv_sw : AEStronglyMeasurable (fun p : ℝ × E3 ↦ v p.2 p.1)
        ((volume.restrict (Ioo (0 : ℝ) R)).prod volume) :=
      (hv.comp_measurePreserving Measure.measurePreserving_swap).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact ((hu_sw.mul hv_sw).indicator (hS_n n)).congr (.of_forall fun p ↦ by
      by_cases hp : p ∈ S_n n
      · rw [indicator_of_mem hp]; dsimp only [fn]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm
      · rw [indicator_of_notMem hp]; dsimp only [fn]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hp).symm)
  -- Uniform bound on `|u y s * v y s|` for `s ∈ (0, R)`: `≤ (Mu * Mv) / s`.
  have huv_pt (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) R) (y : E3) :
      |u y s * v y s| ≤ (Mu * Mv) / s := by
    have hsT : ENNReal.ofReal s < T := (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hrT
    have hu1 : Real.sqrt s * |u y s| ≤ Mu :=
      (ENNReal.ofReal_le_ofReal_iff hMu_nn).mp
        ((le_katoSolutionSeminorm_sup y hs.1 hsT).trans_eq (ENNReal.ofReal_toReal huT).symm)
    have hv1 : Real.sqrt s * |v y s| ≤ Mv :=
      (ENNReal.ofReal_le_ofReal_iff hMv_nn).mp
        ((le_katoSolutionSeminorm_sup y hs.1 hsT).trans_eq (ENNReal.ofReal_toReal hvT).symm)
    have hmul : s * |u y s * v y s| ≤ Mu * Mv := by
      have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.1.le
      calc s * |u y s * v y s|
        _ = (Real.sqrt s * |u y s|) * (Real.sqrt s * |v y s|) := by
            rw [abs_mul]; linear_combination -(|u y s| * |v y s|) * hsq
        _ ≤ Mu * Mv := mul_le_mul hu1 hv1 (by positivity) hMu_nn
    exact (le_div_iff₀ hs.1).mpr (by linarith)
  -- Uniform energy bound for each `n : ℕ`.
  have hstep_n (n : ℕ) :
      ∫⁻ t in Ioo (0 : ℝ) R, ∫⁻ x : E3, ENNReal.ofReal ((t + ε n) ^ α * |wn n t x| ^ 2) ≤
        ENNReal.ofReal (729 * CH * r ^ (2 * α + 3) * (Mu * Mv) ^ 2) := by
    have hfn_supp (s : ℝ) (y : E3) (hy : y ∉ ball x₀ (2 * r)) : fn n s y = 0 := by
      dsimp only [fn]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy
    have hfn_bdd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) R) (y : E3) :
        |fn n s y| ≤ (Mu * Mv) / δ n := by
      dsimp only [fn]; split_ifs with h
      · exact (huv_pt s hs y).trans (div_le_div_of_nonneg_left (mul_nonneg hMu_nn hMv_nn)
          (hδ_pos n) h.1.le)
      · rw [abs_zero]; positivity
    have henergy := bounded_forcing_weighted_energy_le hα (hε_pos n) hR
      (by positivity : 0 ≤ (Mu * Mv) / δ n) j k l x₀ (hfn_meas n) hfn_supp hfn_bdd
    refine henergy.trans (ENNReal.ofReal_le_ofReal ?_)
    have hHn_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) (x : E3) :
        |Hn n t x| ≤ CH * (Mu * Mv) := by
      have htT : ENNReal.ofReal t < T := (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hrT
      have h1 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ioo (0 : ℝ) t))
        (fun s ↦ ∫ y : E3, TauCeti.heatKernel (t - s) (x - y) * fn n s y)
      simp only [Real.eNorm_eq_ofReal_abs] at h1
      have h2 : ∫⁻ s in Ioo (0 : ℝ) t,
            ENNReal.ofReal |∫ y : E3, TauCeti.heatKernel (t - s) (x - y) * fn n s y| ≤
          ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : E3,
            ENNReal.ofReal (TauCeti.heatKernel (t - s) (x - y) * (|u y s| * |v y s|)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        have hin := eNorm_integral_le_lintegral_eNorm (μ := (volume : Measure E3))
          (fun y : E3 ↦ TauCeti.heatKernel (t - s) (x - y) * fn n s y)
        simp only [Real.eNorm_eq_ofReal_abs] at hin
        refine hin.trans (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_)
        rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos (sub_pos.mpr hs.2) _)]
        refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos (sub_pos.mpr hs.2) _).le
        dsimp only [fn]; split_ifs
        · rw [abs_mul]
        · rw [abs_zero]; positivity
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCH.le (mul_nonneg hMu_nn hMv_nn))).mp
        ((h1.trans h2).trans (hheat hα hu hv huT hvT x ht.1 htT))
    have hbound_RHS : ENNReal.ofReal (∫ t in Ioo (0 : ℝ) R, (t + ε n) ^ α *
          ∫ x : E3, Hn n t x * fn n t x) ≤
        ENNReal.ofReal (729 * CH * r ^ (2 * α + 3) * (Mu * Mv) ^ 2) := by
      refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
      have h1 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ioo (0 : ℝ) R))
        (fun t ↦ (t + ε n) ^ α * ∫ x : E3, Hn n t x * fn n t x)
      simp only [Real.eNorm_eq_ofReal_abs] at h1
      refine h1.trans ?_
      have h2 : ∫⁻ t in Ioo (0 : ℝ) R,
            ENNReal.ofReal |(t + ε n) ^ α * ∫ x : E3, Hn n t x * fn n t x| ≤
          ENNReal.ofReal (CH * (Mu * Mv)) *
            ∫⁻ t in Ioo (0 : ℝ) R, ∫⁻ x in ball x₀ (2 * r),
              ENNReal.ofReal (|u x t| * |v x t| * t ^ α) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have hwt_nn : 0 ≤ (t + ε n) ^ α := Real.rpow_nonneg (by linarith [ht.1, hε_pos n]) _
        have hwt_le : (t + ε n) ^ α ≤ t ^ α :=
          Real.rpow_le_rpow_of_nonpos ht.1 (by linarith [hε_pos n]) hα
        rw [abs_mul, abs_of_nonneg hwt_nn, ENNReal.ofReal_mul hwt_nn]
        have hin := eNorm_integral_le_lintegral_eNorm (μ := (volume : Measure E3))
          (fun x : E3 ↦ Hn n t x * fn n t x)
        simp only [Real.eNorm_eq_ofReal_abs] at hin
        refine (mul_le_mul_right hin _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_ball]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ ball x₀ (2 * r)
        · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul hwt_nn,
            ← ENNReal.ofReal_mul (mul_nonneg hCH.le (mul_nonneg hMu_nn hMv_nn))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul]
          have hfn_le : |fn n t x| ≤ |u x t| * |v x t| := by
            dsimp only [fn]; split_ifs
            · rw [abs_mul]
            · rw [abs_zero]; positivity
          calc (t + ε n) ^ α * (|Hn n t x| * |fn n t x|)
            _ ≤ t ^ α * (CH * (Mu * Mv) * (|u x t| * |v x t|)) :=
                mul_le_mul hwt_le (mul_le_mul (hHn_le t ht x) hfn_le (abs_nonneg _)
                  (mul_nonneg hCH.le (mul_nonneg hMu_nn hMv_nn))) (by positivity)
                  (Real.rpow_nonneg ht.1.le _)
            _ = CH * (Mu * Mv) * (|u x t| * |v x t| * t ^ α) := by ring
        · rw [indicator_of_notMem hx, hfn_supp t x hx, mul_zero, abs_zero, ENNReal.ofReal_zero,
            mul_zero]
      refine h2.trans ?_
      have hdbl := double_ball_weighted_cauchySchwarz_kato (α := α) hu hv huT hvT x₀ hr hrT
      refine (mul_le_mul_right hdbl _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hCH.le (mul_nonneg hMu_nn hMv_nn))]
      congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_RHS
  -- Pointwise convergence `wn n t x → w t x` for every `t ∈ (0, R)` and `x : E3` via DCT.
  have htendsto (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) (x : E3) :
      Tendsto (fun n ↦ wn n t x) atTop (𝓝 (w t x)) := by
    have htT : ENNReal.ofReal t < T := (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hrT
    have hdom := integrable_oseenKernel_mul_of_kato hα hu hv huT hvT j k l x ht.1 htT
    set μt : Measure (ℝ × E3) := (volume.restrict (Ioo (0 : ℝ) t)).prod volume
    have hwn_eq (n : ℕ) : wn n t x = ∫ p : ℝ × E3,
        (S_n n).indicator (fun p : ℝ × E3 ↦
          oseenTensorKernel j k l (t - p.1) (x - p.2) * (u p.2 p.1 * v p.2 p.1)) p ∂μt := by
      have hint_n := hdom.indicator (hS_n n)
      rw [integral_prod _ hint_n]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
        integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hsy : (s, y) ∈ S_n n
      · rw [indicator_of_mem hsy]; dsimp only [fn]
        split_ifs with h
        · rfl
        · exact absurd hsy h
      · rw [indicator_of_notMem hsy]; dsimp only [fn]
        split_ifs with h
        · exact absurd h hsy
        · rw [mul_zero]
    have hw_eq : w t x = ∫ p : ℝ × E3,
        (Set.univ ×ˢ ball x₀ (2 * r)).indicator
          (fun p : ℝ × E3 ↦ oseenTensorKernel j k l (t - p.1) (x - p.2) * (u p.2 p.1 * v p.2 p.1))
          p ∂μt := by
      have hint_w := hdom.indicator
        (MeasurableSet.univ.prod (measurableSet_ball (x := x₀) (ε := 2 * r)))
      rw [integral_prod _ hint_w]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ ball x₀ (2 * r)
      · rw [indicator_of_mem hy, indicator_of_mem (show (s, y) ∈ Set.univ ×ˢ ball x₀ (2 * r) from
          ⟨trivial, hy⟩)]
      · rw [indicator_of_notMem hy,
          indicator_of_notMem (show (s, y) ∉ Set.univ ×ˢ ball x₀ (2 * r) from fun h ↦ hy h.2)]
    simp_rw [hwn_eq, hw_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun p : ℝ × E3 ↦ ‖oseenTensorKernel j k l (t - p.1) (x - p.2) * (u p.2 p.1 * v p.2 p.1)‖)
      (fun n ↦ hdom.aestronglyMeasurable.indicator (hS_n n)) hdom.norm
      (fun n ↦ .of_forall fun p ↦ ?_) ?_
    · by_cases hp : p ∈ S_n n
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
    · have hmem : ∀ᵐ p : ℝ × E3 ∂μt, 0 < p.1 := by
        rw [show μt = volume.restrict (Ioo (0 : ℝ) t ×ˢ Set.univ) from by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
        exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun p hp ↦ hp.1.1
      refine hmem.mono fun p hp ↦ ?_
      have hδ_tend : Tendsto δ atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [δ, div_eq_mul_inv, mul_zero] using h1.const_mul R
      have hev : ∀ᶠ n in atTop, δ n < p.1 := hδ_tend.eventually (gt_mem_nhds hp)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      dsimp only
      by_cases hy : p.2 ∈ ball x₀ (2 * r)
      · rw [indicator_of_mem (show p ∈ S_n n from ⟨hn, hy⟩),
          indicator_of_mem (show p ∈ Set.univ ×ˢ ball x₀ (2 * r) from ⟨trivial, hy⟩)]
      · rw [indicator_of_notMem (show p ∉ S_n n from fun h ↦ hy h.2),
          indicator_of_notMem (show p ∉ Set.univ ×ˢ ball x₀ (2 * r) from fun h ↦ hy h.2)]
  -- Pass to `n → ∞` by Fatou's lemma!
  have hfatou : ∫⁻ t in Ioo (0 : ℝ) R, ∫⁻ x in ball x₀ r,
        ENNReal.ofReal (|w t x| ^ 2 * t ^ α) ≤
      ENNReal.ofReal (729 * CH * r ^ (2 * α + 3) * (Mu * Mv) ^ 2) := by
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [ε, one_div] using h1
    have hlim_pt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) (x : E3) :
        ENNReal.ofReal (|w t x| ^ 2 * t ^ α) =
          liminf (fun n ↦ ENNReal.ofReal ((t + ε n) ^ α * |wn n t x| ^ 2)) atTop := by
      have ht_pow : Tendsto (fun n ↦ (t + ε n) ^ α) atTop (𝓝 (t ^ α)) := by
        have h1 : Tendsto (fun n ↦ t + ε n) atTop (𝓝 (t + 0)) := tendsto_const_nhds.add hε_tend
        rw [add_zero] at h1
        exact (Real.continuousAt_rpow_const t α (Or.inl ht.1.ne')).tendsto.comp h1
      have hsq : Tendsto (fun n ↦ |wn n t x| ^ 2) atTop (𝓝 (|w t x| ^ 2)) :=
        ((continuous_abs.pow 2).tendsto _).comp (htendsto t ht x)
      have hmul : Tendsto (fun n ↦ (t + ε n) ^ α * |wn n t x| ^ 2) atTop
          (𝓝 (|w t x| ^ 2 * t ^ α)) := by
        rw [mul_comm (|w t x| ^ 2)]; exact ht_pow.mul hsq
      exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hmul).liminf_eq.symm
    set μB : Measure (ℝ × E3) :=
      (volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (ball x₀ r))
    have hwn_m (n : ℕ) : AEMeasurable (fun p : ℝ × E3 ↦
        ENNReal.ofReal ((p.1 + ε n) ^ α * |wn n p.1 p.2| ^ 2)) μB := by
      have hwn_aem : AEStronglyMeasurable (fun p : ℝ × E3 ↦ wn n p.1 p.2) μB := by
        have hset : MeasurableSet {q : (ℝ × E3) × (ℝ × E3) | q.2.1 ∈ Ioo (0 : ℝ) q.1.1} :=
          (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet.inter
            (isOpen_lt (continuous_fst.comp continuous_snd)
              (continuous_fst.comp continuous_fst)).measurableSet
        have hK : StronglyMeasurable (fun q : (ℝ × E3) × (ℝ × E3) ↦
            oseenKernelPos j k l (q.1.1 - q.2.1, q.1.2 - q.2.2)) :=
          (stronglyMeasurable_oseenKernelPos j k l).comp_measurable
            (((continuous_fst.comp continuous_fst).sub
              (continuous_fst.comp continuous_snd)).measurable.prodMk
              ((continuous_snd.comp continuous_fst).sub
                (continuous_snd.comp continuous_snd)).measurable)
        have hF := (hfn_meas n).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μB)
            (ν := (volume.restrict (Ioo (0 : ℝ) R)).prod volume))
        have hbig := (hK.aestronglyMeasurable.mul hF).indicator hset
        refine hbig.integral_prod_right'.congr ?_
        have hmem : ∀ᵐ p : ℝ × E3 ∂μB, p.1 ∈ Ioo (0 : ℝ) R := by
          rw [show μB = volume.restrict (Ioo (0 : ℝ) R ×ˢ ball x₀ r) from by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
          exact (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono fun p hp ↦ hp.1
        refine hmem.mono fun p hp ↦ ?_
        have hpT : ENNReal.ofReal p.1 < T := (ENNReal.ofReal_le_ofReal hp.2.le).trans_lt hrT
        have hdom := integrable_oseenKernel_mul_of_kato hα hu hv huT hvT j k l p.2 hp.1 hpT
        have hsub : Ioo (0 : ℝ) p.1 ⊆ Ioo (0 : ℝ) R := Ioo_subset_Ioo_right hp.2.le
        set g_p : ℝ × E3 → ℝ := fun q ↦
          {r : (ℝ × E3) × (ℝ × E3) | r.2.1 ∈ Ioo (0 : ℝ) r.1.1}.indicator
            (fun r ↦ oseenKernelPos j k l (r.1.1 - r.2.1, r.1.2 - r.2.2) * fn n r.2.1 r.2.2)
            (p, q)
        have hint_p : Integrable g_p ((volume.restrict (Ioo (0 : ℝ) R)).prod volume) := by
          have h1 : Integrable (fun q : ℝ × E3 ↦
              oseenTensorKernel j k l (p.1 - q.1) (p.2 - q.2) * fn n q.1 q.2)
              ((volume.restrict (Ioo (0 : ℝ) p.1)).prod volume) :=
            (hdom.indicator (hS_n n)).congr (.of_forall fun q ↦ by
              by_cases hq : q ∈ S_n n
              · rw [indicator_of_mem hq]; dsimp only [fn]
                split_ifs with h
                · rfl
                · exact absurd hq h
              · rw [indicator_of_notMem hq]; dsimp only [fn]
                split_ifs with h
                · exact absurd h hq
                · rw [mul_zero])
          have h2 : IntegrableOn (fun q : ℝ × E3 ↦
              oseenTensorKernel j k l (p.1 - q.1) (p.2 - q.2) * fn n q.1 q.2)
              (Ioo (0 : ℝ) p.1 ×ˢ Set.univ) volume := by
            rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
              Measure.restrict_univ]
          have h3 := (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).mpr h2
          refine (h3.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr
            (.of_forall fun q ↦ ?_)
          dsimp only [g_p]
          by_cases hq : q.1 ∈ Ioo (0 : ℝ) p.1
          · rw [indicator_of_mem (show q ∈ Ioo (0 : ℝ) p.1 ×ˢ Set.univ from ⟨hq, trivial⟩),
              indicator_of_mem (show (p, q) ∈ {r : (ℝ × E3) × (ℝ × E3) | r.2.1 ∈ Ioo (0 : ℝ) r.1.1}
                from hq), oseenKernelPos_eq_of_pos j k l (sub_pos.mpr hq.2)]
          · rw [indicator_of_notMem (show q ∉ Ioo (0 : ℝ) p.1 ×ˢ Set.univ from fun h ↦ hq h.1),
              indicator_of_notMem (show (p, q) ∉ {r : (ℝ × E3) × (ℝ × E3) |
                r.2.1 ∈ Ioo (0 : ℝ) r.1.1} from hq)]
        change ∫ q : ℝ × E3, g_p q ∂((volume.restrict (Ioo (0 : ℝ) R)).prod volume) = wn n p.1 p.2
        rw [integral_prod _ hint_p]
        dsimp only [wn]
        have heq_s (s : ℝ) (_ : s ∈ Ioo (0 : ℝ) R) :
            (∫ y : E3, g_p (s, y)) = (Ioo (0 : ℝ) p.1).indicator (fun s ↦
              ∫ y : E3, oseenTensorKernel j k l (p.1 - s) (p.2 - y) * fn n s y) s := by
          dsimp only [g_p]
          by_cases hs : s ∈ Ioo (0 : ℝ) p.1
          · rw [indicator_of_mem hs]
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [indicator_of_mem (show (p, (s, y)) ∈ {r : (ℝ × E3) × (ℝ × E3) |
              r.2.1 ∈ Ioo (0 : ℝ) r.1.1} from hs),
              oseenKernelPos_eq_of_pos j k l (sub_pos.mpr hs.2)]
          · rw [indicator_of_notMem hs]
            refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
            dsimp only [Pi.zero_apply]
            rw [indicator_of_notMem (show (p, (s, y)) ∉ {r : (ℝ × E3) × (ℝ × E3) |
              r.2.1 ∈ Ioo (0 : ℝ) r.1.1} from hs)]
        rw [setIntegral_congr_fun measurableSet_Ioo heq_s,
          setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
      exact ((((continuous_fst.add continuous_const).measurable.pow_const α).aemeasurable).mul
        ((continuous_abs.pow 2).comp_aestronglyMeasurable hwn_aem).aemeasurable).ennreal_ofReal
    have hw_m : AEMeasurable (fun p : ℝ × E3 ↦ ENNReal.ofReal (|w p.1 p.2| ^ 2 * p.1 ^ α)) μB :=
      (AEMeasurable.liminf hwn_m).congr (by
        rw [show μB = volume.restrict (Ioo (0 : ℝ) R ×ˢ ball x₀ r) from by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
        exact (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono fun p hp ↦
          (hlim_pt p.1 hp.1 p.2).symm)
    rw [← lintegral_prod _ hw_m]
    calc ∫⁻ p : ℝ × E3, ENNReal.ofReal (|w p.1 p.2| ^ 2 * p.1 ^ α) ∂μB
      _ = ∫⁻ p : ℝ × E3,
            liminf (fun n ↦ ENNReal.ofReal ((p.1 + ε n) ^ α * |wn n p.1 p.2| ^ 2)) atTop ∂μB := by
          refine lintegral_congr_ae ?_
          rw [show μB = volume.restrict (Ioo (0 : ℝ) R ×ˢ ball x₀ r) from by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
          exact (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono fun p hp ↦
            hlim_pt p.1 hp.1 p.2
      _ ≤ liminf (fun n ↦ ∫⁻ p : ℝ × E3,
            ENNReal.ofReal ((p.1 + ε n) ^ α * |wn n p.1 p.2| ^ 2) ∂μB) atTop :=
          lintegral_liminf_le' hwn_m
      _ ≤ ENNReal.ofReal (729 * CH * r ^ (2 * α + 3) * (Mu * Mv) ^ 2) := by
          refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun n ↦ ?_))
          rw [lintegral_prod _ (hwn_m n)]
          exact (setLIntegral_mono' measurableSet_Ioo fun t _ ↦
            setLIntegral_le_lintegral _ _).trans (hstep_n n)
  refine (mul_le_mul_right hfatou _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 1
  have hrpow : r ^ (-(2 * α + 3)) * r ^ (2 * α + 3) = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  linear_combination (729 * CH * (Mu * Mv) ^ 2) * hrpow

/-! ### 3. Full critical Kato bilinear estimate -/

/-- **Full critical Kato bilinear estimate** (`\label{thm:uhc-ns-well-ill-posed}`(i)):
for every `-1 < α ≤ 0`, there exists a constant `C > 0` (independent of `T`) such that for every
horizon `T : ℝ≥0∞` and every pair of vector fields `u, v : ℝ³ → ℝ → ℝ³` with jointly measurable
coordinates,
`‖ℬ(u, v)‖_{X_{3 + 2α, T}} ≤ C ‖u‖_{X_{3 + 2α, T}} ‖v‖_{X_{3 + 2α, T}}`. -/
theorem exists_vecKatoSolutionSeminorm_oseenBilinear_le {α : ℝ} (hα_gt : -1 < α) (hα_le : α ≤ 0) :
    ∃ C > 0, ∀ {T : ℝ≥0∞} {u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ k, AEStronglyMeasurable (Function.uncurry fun y s ↦ u y s k)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) →
      (∀ l, AEStronglyMeasurable (Function.uncurry fun y s ↦ v y s l)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) →
      vecKatoSolutionSeminorm α T (oseenBilinear u v) ≤
        ENNReal.ofReal C * vecKatoSolutionSeminorm α T u * vecKatoSolutionSeminorm α T v := by
  obtain ⟨Cpt, hCpt, hpt⟩ := exists_sqrt_mul_norm_oseenBilinear_le
  obtain ⟨Cfar, hCfar, hfar⟩ := exists_far_oseen_carleson_le hα_gt hα_le
  obtain ⟨Cnear, hCnear, hnear⟩ := exists_near_oseen_carleson_le
  set Ccar : ℝ := Real.sqrt (18 * (Cnear + Cfar))
  have hCcar_pos : 0 < Ccar := Real.sqrt_pos.mpr (by positivity)
  set C : ℝ := 3 * (Cpt + Ccar)
  refine ⟨C, by positivity, fun {T u v} hu hv ↦ ?_⟩
  have hvanish (w : E3 → ℝ → E3) (hw0 : vecKatoSolutionSeminorm α T w = 0)
      (y : E3) {s : ℝ} (hs0 : 0 < s) (hsT : ENNReal.ofReal s < T) (i : Fin 3) : w y s i = 0 := by
    have hi0 : katoSolutionSeminorm α T (fun y s ↦ w y s i) = 0 :=
      le_antisymm ((Finset.single_le_sum
        (f := fun j ↦ katoSolutionSeminorm α T (fun y s ↦ w y s j))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans_eq hw0) bot_le
    have hle := le_katoSolutionSeminorm_sup (α := α) (T := T) (u := fun y s ↦ w y s i) y hs0 hsT
    rw [hi0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle (Real.sqrt_pos.mpr hs0))
      (abs_nonneg _))
  have hB0_of_zero_left (hu0 : vecKatoSolutionSeminorm α T u = 0) :
      vecKatoSolutionSeminorm α T (oseenBilinear u v) = 0 := by
    have hcongr := vecKatoSolutionSeminorm_congr_on (α := α) (T := T)
      (u := oseenBilinear u v) (v := (0 : E3 → ℝ → E3)) fun x t ht htT ↦ by
        ext j; rw [oseenBilinear_apply, Pi.zero_apply, Pi.zero_apply, PiLp.zero_apply, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          simp [hvanish u hu0 _ hs.1 ((ENNReal.ofReal_le_ofReal hs.2.le).trans_lt htT)]
    rw [hcongr, vecKatoSolutionSeminorm_zero]
  have hB0_of_zero_right (hv0 : vecKatoSolutionSeminorm α T v = 0) :
      vecKatoSolutionSeminorm α T (oseenBilinear u v) = 0 := by
    have hcongr := vecKatoSolutionSeminorm_congr_on (α := α) (T := T)
      (u := oseenBilinear u v) (v := (0 : E3 → ℝ → E3)) fun x t ht htT ↦ by
        ext j; rw [oseenBilinear_apply, Pi.zero_apply, Pi.zero_apply, PiLp.zero_apply, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          simp [hvanish v hv0 _ hs.1 ((ENNReal.ofReal_le_ofReal hs.2.le).trans_lt htT)]
    rw [hcongr, vecKatoSolutionSeminorm_zero]
  by_cases hu_top : vecKatoSolutionSeminorm α T u = ⊤
  · by_cases hv0 : vecKatoSolutionSeminorm α T v = 0
    · rw [hB0_of_zero_right hv0]; exact bot_le
    · rw [hu_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
        ENNReal.top_mul hv0]; exact le_top
  by_cases hv_top : vecKatoSolutionSeminorm α T v = ⊤
  · by_cases hu0 : vecKatoSolutionSeminorm α T u = 0
    · rw [hB0_of_zero_left hu0]; exact bot_le
    · rw [hv_top, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hu0)]
      exact le_top
  set Mu : Fin 3 → ℝ := fun k ↦ (katoSolutionSeminorm α T (fun y s ↦ u y s k)).toReal
  set Mv : Fin 3 → ℝ := fun l ↦ (katoSolutionSeminorm α T (fun y s ↦ v y s l)).toReal
  have hMu_lt (k : Fin 3) : katoSolutionSeminorm α T (fun y s ↦ u y s k) ≠ ⊤ :=
    ne_top_of_le_ne_top hu_top (Finset.single_le_sum
      (f := fun k' ↦ katoSolutionSeminorm α T (fun y s ↦ u y s k'))
      (fun _ _ ↦ bot_le) (Finset.mem_univ k))
  have hMv_lt (l : Fin 3) : katoSolutionSeminorm α T (fun y s ↦ v y s l) ≠ ⊤ :=
    ne_top_of_le_ne_top hv_top (Finset.single_le_sum
      (f := fun l' ↦ katoSolutionSeminorm α T (fun y s ↦ v y s l'))
      (fun _ _ ↦ bot_le) (Finset.mem_univ l))
  have hMu_sum : ENNReal.ofReal (∑ k : Fin 3, Mu k) = vecKatoSolutionSeminorm α T u := by
    rw [vecKatoSolutionSeminorm_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_toReal (hMu_lt k)
  have hMv_sum : ENNReal.ofReal (∑ l : Fin 3, Mv l) = vecKatoSolutionSeminorm α T v := by
    rw [vecKatoSolutionSeminorm_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun l _ ↦ ENNReal.ofReal_toReal (hMv_lt l)
  set SU : ℝ := ∑ k : Fin 3, Mu k
  set SV : ℝ := ∑ l : Fin 3, Mv l
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hSV_nn : 0 ≤ SV := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hcomp (j : Fin 3) :
      katoSolutionSeminorm α T (fun x t ↦ oseenBilinear u v x t j) ≤
        ENNReal.ofReal (Cpt + Ccar) *
          (vecKatoSolutionSeminorm α T u * vecKatoSolutionSeminorm α T v) := by
    rw [ENNReal.ofReal_add hCpt.le hCcar_pos.le, add_mul]
    refine katoSolutionSeminorm_le_add ?_ ?_
    · intro x t ht htT
      have h1 : Real.sqrt t * |oseenBilinear u v x t j| ≤
          Real.sqrt t * ‖oseenBilinear u v x t‖ :=
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (p := 2) (oseenBilinear u v x t) j)
          (Real.sqrt_nonneg _)
      exact (ENNReal.ofReal_le_ofReal h1).trans (hpt hα_le hu hv x ht htT)
    · intro x₀ r hr hrT
      rw [finrank_fin3, Nat.cast_ofNat]
      set N : Fin 3 → Fin 3 → E3 → ℝ → ℝ := fun k l x t ↦
        ∫ s in Ioo (0 : ℝ) t, ∫ y in ball x₀ (2 * r),
          oseenTensorKernel j k l (t - s) (x - y) * (u y s k * v y s l)
      set F : Fin 3 → Fin 3 → E3 → ℝ → ℝ := fun k l x t ↦
        ∫ s in Ioo (0 : ℝ) t, ∫ y in (ball x₀ (2 * r))ᶜ,
          oseenTensorKernel j k l (t - s) (x - y) * (u y s k * v y s l)
      have hsplit_pt (x : E3) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (r ^ 2)) :
          |oseenBilinear u v x t j| ^ 2 ≤
            18 * ∑ k : Fin 3, ∑ l : Fin 3, (|N k l x t| ^ 2 + |F k l x t| ^ 2) := by
        have htT : ENNReal.ofReal t < T := (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hrT
        have hI_kl (k l : Fin 3) :=
          integrable_oseenKernel_mul_of_kato hα_le (hu k) (hv l) (hMu_lt k) (hMv_lt l)
            j k l x ht.1 htT
        have hB_eq :
            oseenBilinear u v x t j = -∑ k : Fin 3, ∑ l : Fin 3, (N k l x t + F k l x t) := by
          rw [oseenBilinear_apply]
          congr 1
          have hsum_int : Integrable (fun p : ℝ × E3 ↦ ∑ k : Fin 3, ∑ l : Fin 3,
              oseenTensorKernel j k l (t - p.1) (x - p.2) * (u p.2 p.1 k * v p.2 p.1 l))
              ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) :=
            integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hI_kl k l
          rw [← integral_prod _ hsum_int, integral_finsetSum _ fun k _ ↦
            integrable_finsetSum _ fun l _ ↦ hI_kl k l]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum _ fun l _ ↦ hI_kl k l]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hI_near := (hI_kl k l).indicator
            (MeasurableSet.univ.prod (measurableSet_ball (x := x₀) (ε := 2 * r)))
          have hI_far := (hI_kl k l).indicator
            (MeasurableSet.univ.prod (measurableSet_ball (x := x₀) (ε := 2 * r)).compl)
          have hN_eq : N k l x t = ∫ s in Ioo (0 : ℝ) t, ∫ y : E3,
              (Set.univ ×ˢ ball x₀ (2 * r)).indicator
                (fun p : ℝ × E3 ↦ oseenTensorKernel j k l (t - p.1) (x - p.2) *
                  (u p.2 p.1 k * v p.2 p.1 l)) (s, y) :=
            setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
              rw [← integral_indicator measurableSet_ball]
              exact integral_congr_ae (.of_forall fun y ↦ by
                dsimp only
                by_cases hy : y ∈ ball x₀ (2 * r)
                · rw [indicator_of_mem hy,
                    indicator_of_mem (show (s, y) ∈ Set.univ ×ˢ ball x₀ (2 * r) from ⟨trivial, hy⟩)]
                · rw [indicator_of_notMem hy,
                    indicator_of_notMem (show (s, y) ∉ Set.univ ×ˢ ball x₀ (2 * r) from
                      fun h ↦ hy h.2)])
          have hF_eq : F k l x t = ∫ s in Ioo (0 : ℝ) t, ∫ y : E3,
              (Set.univ ×ˢ (ball x₀ (2 * r))ᶜ).indicator
                (fun p : ℝ × E3 ↦ oseenTensorKernel j k l (t - p.1) (x - p.2) *
                  (u p.2 p.1 k * v p.2 p.1 l)) (s, y) :=
            setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
              rw [← integral_indicator measurableSet_ball.compl]
              exact integral_congr_ae (.of_forall fun y ↦ by
                dsimp only
                by_cases hy : y ∈ ball x₀ (2 * r)
                · rw [indicator_of_notMem (show y ∉ (ball x₀ (2 * r))ᶜ from not_not.mpr hy),
                    indicator_of_notMem (show (s, y) ∉ Set.univ ×ˢ (ball x₀ (2 * r))ᶜ from
                      fun h ↦ h.2 hy)]
                · rw [indicator_of_mem (show y ∈ (ball x₀ (2 * r))ᶜ from hy),
                    indicator_of_mem (show (s, y) ∈ Set.univ ×ˢ (ball x₀ (2 * r))ᶜ from
                      ⟨trivial, hy⟩)])
          rw [hN_eq, hF_eq, ← integral_prod _ hI_near, ← integral_prod _ hI_far,
            ← integral_add hI_near hI_far]
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only
          by_cases hy : p.2 ∈ ball x₀ (2 * r)
          · rw [indicator_of_mem (show p ∈ Set.univ ×ˢ ball x₀ (2 * r) from ⟨trivial, hy⟩),
              indicator_of_notMem (show p ∉ Set.univ ×ˢ (ball x₀ (2 * r))ᶜ from fun h ↦ h.2 hy),
              add_zero]
          · rw [indicator_of_notMem (show p ∉ Set.univ ×ˢ ball x₀ (2 * r) from fun h ↦ hy h.2),
              indicator_of_mem (show p ∈ Set.univ ×ˢ (ball x₀ (2 * r))ᶜ from ⟨trivial, hy⟩),
              zero_add]
        rw [hB_eq, abs_neg]
        have habs : |∑ k : Fin 3, ∑ l : Fin 3, (N k l x t + F k l x t)| ≤
            ∑ p : Fin 3 × Fin 3, (|N p.1 p.2 x t| + |F p.1 p.2 x t|) := by
          rw [← Fintype.sum_prod_type']
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _)
        have hcs : (∑ p : Fin 3 × Fin 3, (|N p.1 p.2 x t| + |F p.1 p.2 x t|)) ^ 2 ≤
            9 * ∑ p : Fin 3 × Fin 3, (|N p.1 p.2 x t| + |F p.1 p.2 x t|) ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
            (fun _ ↦ (1 : ℝ)) (fun p ↦ |N p.1 p.2 x t| + |F p.1 p.2 x t|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul, mul_one] at h
          norm_num at h
          exact h
        calc |∑ k : Fin 3, ∑ l : Fin 3, (N k l x t + F k l x t)| ^ 2
          _ ≤ (∑ p : Fin 3 × Fin 3, (|N p.1 p.2 x t| + |F p.1 p.2 x t|)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ ≤ 9 * ∑ p : Fin 3 × Fin 3, (|N p.1 p.2 x t| + |F p.1 p.2 x t|) ^ 2 := hcs
          _ ≤ 9 * ∑ p : Fin 3 × Fin 3, (2 * (|N p.1 p.2 x t| ^ 2 + |F p.1 p.2 x t| ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
              nlinarith [sq_nonneg (|N p.1 p.2 x t| - |F p.1 p.2 x t|)]
          _ = 18 * ∑ k : Fin 3, ∑ l : Fin 3, (|N k l x t| ^ 2 + |F k l x t| ^ 2) := by
              rw [← Finset.mul_sum,
                Fintype.sum_prod_type' (fun k l ↦ |N k l x t| ^ 2 + |F k l x t| ^ 2)]; ring
      have hsum_step :
          ENNReal.ofReal (r ^ (-(2 * α + 3))) *
            ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
              ENNReal.ofReal (|oseenBilinear u v x t j| ^ 2 * t ^ α) ≤
          ENNReal.ofReal 18 * ∑ k : Fin 3, ∑ l : Fin 3,
            (ENNReal.ofReal (r ^ (-(2 * α + 3))) *
              (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
                ENNReal.ofReal (|N k l x t| ^ 2 * t ^ α)) +
             ENNReal.ofReal (r ^ (-(2 * α + 3))) *
              (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
                ENNReal.ofReal (|F k l x t| ^ 2 * t ^ α))) := by
        have h1 : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
              ENNReal.ofReal (|oseenBilinear u v x t j| ^ 2 * t ^ α) ≤
            ENNReal.ofReal 18 * ∑ k : Fin 3, ∑ l : Fin 3,
              ((∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
                  ENNReal.ofReal (|N k l x t| ^ 2 * t ^ α)) +
               (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
                  ENNReal.ofReal (|F k l x t| ^ 2 * t ^ α))) := by
          have hpt_enn (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (r ^ 2)) (x : E3) :
              ENNReal.ofReal (|oseenBilinear u v x t j| ^ 2 * t ^ α) ≤
                ENNReal.ofReal 18 * ∑ k : Fin 3, ∑ l : Fin 3,
                  (ENNReal.ofReal (|N k l x t| ^ 2 * t ^ α) +
                    ENNReal.ofReal (|F k l x t| ^ 2 * t ^ α)) := by
            have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht.1.le α
            have hmul := mul_le_mul_of_nonneg_right (hsplit_pt x t ht) htα
            refine (ENNReal.ofReal_le_ofReal hmul).trans_eq ?_
            rw [mul_assoc, ENNReal.ofReal_mul (by positivity), Finset.sum_mul,
              ENNReal.ofReal_sum_of_nonneg fun k _ ↦
                mul_nonneg (Finset.sum_nonneg fun l _ ↦ by positivity) htα]
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul,
              ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (by positivity) htα]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [add_mul,
              ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) htα) (mul_nonneg (sq_nonneg _) htα)]
          refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
            setLIntegral_mono' measurableSet_ball fun x _ ↦ hpt_enn t ht x).trans ?_
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine mul_le_mul_right ?_ _
          -- Prove `AEStronglyMeasurable` for `N k l` and `F k l` on `Ioo 0 (r^2) × ball x₀ r`
          -- so `lintegral_finsetSum'` and `lintegral_add_left'` apply directly.
          set μB : Measure (ℝ × E3) :=
            (volume.restrict (Ioo (0 : ℝ) (r ^ 2))).prod (volume.restrict (ball x₀ r))
          have haesm_piece (k l : Fin 3) (A : Set E3) (hA : MeasurableSet A) :
              AEStronglyMeasurable (fun p : ℝ × E3 ↦
                ∫ s in Ioo (0 : ℝ) p.1, ∫ y in A,
                  oseenTensorKernel j k l (p.1 - s) (p.2 - y) *
                    (u y s k * v y s l)) μB := by
            have hset : MeasurableSet {q : (ℝ × E3) × (ℝ × E3) |
                q.2.1 ∈ Ioo (0 : ℝ) q.1.1 ∧ q.2.2 ∈ A} :=
              ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet.inter
                (isOpen_lt (continuous_fst.comp continuous_snd)
                  (continuous_fst.comp continuous_fst)).measurableSet).inter
                (hA.preimage (continuous_snd.comp continuous_snd).measurable)
            have hK : StronglyMeasurable (fun q : (ℝ × E3) × (ℝ × E3) ↦
                oseenKernelPos j k l (q.1.1 - q.2.1, q.1.2 - q.2.2)) :=
              (stronglyMeasurable_oseenKernelPos j k l).comp_measurable
                (((continuous_fst.comp continuous_fst).sub
                  (continuous_fst.comp continuous_snd)).measurable.prodMk
                  ((continuous_snd.comp continuous_fst).sub
                    (continuous_snd.comp continuous_snd)).measurable)
            have huv_swap : AEStronglyMeasurable
                (fun q : ℝ × E3 ↦ u q.2 q.1 k * v q.2 q.1 l)
                ((volume.restrict (Ioo (0 : ℝ) (r ^ 2))).prod volume) :=
              (((hu k).comp_quasiMeasurePreserving
                  Measure.measurePreserving_swap.quasiMeasurePreserving).mul
                ((hv l).comp_quasiMeasurePreserving
                  Measure.measurePreserving_swap.quasiMeasurePreserving)).mono_measure
                (Measure.prod_mono Measure.restrict_le_self le_rfl)
            have hF_m := huv_swap.comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_snd (μ := μB)
                (ν := (volume.restrict (Ioo (0 : ℝ) (r ^ 2))).prod volume))
            have hbig := (hK.aestronglyMeasurable.mul hF_m).indicator hset
            refine hbig.integral_prod_right'.congr ?_
            have hmem : ∀ᵐ p : ℝ × E3 ∂μB, p.1 ∈ Ioo (0 : ℝ) (r ^ 2) := by
              rw [show μB = volume.restrict (Ioo (0 : ℝ) (r ^ 2) ×ˢ ball x₀ r) from by
                rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
              exact (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono
                fun p hp ↦ hp.1
            refine hmem.mono fun p hp ↦ ?_
            have hpT : ENNReal.ofReal p.1 < T := (ENNReal.ofReal_le_ofReal hp.2.le).trans_lt hrT
            have hdom := integrable_oseenKernel_mul_of_kato hα_le (hu k) (hv l)
              (hMu_lt k) (hMv_lt l) j k l p.2 hp.1 hpT
            have hsub : Ioo (0 : ℝ) p.1 ⊆ Ioo (0 : ℝ) (r ^ 2) := Ioo_subset_Ioo_right hp.2.le
            set g_p : ℝ × E3 → ℝ := fun q ↦
              {w : (ℝ × E3) × (ℝ × E3) | w.2.1 ∈ Ioo (0 : ℝ) w.1.1 ∧ w.2.2 ∈ A}.indicator
                (fun w ↦ oseenKernelPos j k l (w.1.1 - w.2.1, w.1.2 - w.2.2) *
                  (u w.2.2 w.2.1 k * v w.2.2 w.2.1 l)) (p, q)
            have hint_p : Integrable g_p ((volume.restrict (Ioo (0 : ℝ) (r ^ 2))).prod volume) := by
              have hA_int := hdom.indicator (MeasurableSet.univ.prod hA)
              have h2 : IntegrableOn ((Set.univ ×ˢ A).indicator fun q : ℝ × E3 ↦
                  oseenTensorKernel j k l (p.1 - q.1) (p.2 - q.2) * (u q.2 q.1 k * v q.2 q.1 l))
                  (Ioo (0 : ℝ) p.1 ×ˢ Set.univ) volume := by
                rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
                  Measure.restrict_univ]
              have h3 := (integrable_indicator_iff
                (measurableSet_Ioo.prod MeasurableSet.univ)).mpr h2
              refine (h3.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr
                (.of_forall fun q ↦ ?_)
              dsimp only [g_p]
              by_cases hq1 : q.1 ∈ Ioo (0 : ℝ) p.1
              · rw [indicator_of_mem (show q ∈ Ioo (0 : ℝ) p.1 ×ˢ Set.univ from ⟨hq1, trivial⟩)]
                by_cases hq2 : q.2 ∈ A
                · rw [indicator_of_mem (show q ∈ Set.univ ×ˢ A from ⟨trivial, hq2⟩),
                    indicator_of_mem (show (p, q) ∈ {w : (ℝ × E3) × (ℝ × E3) |
                      w.2.1 ∈ Ioo (0 : ℝ) w.1.1 ∧ w.2.2 ∈ A} from ⟨hq1, hq2⟩),
                    oseenKernelPos_eq_of_pos j k l (sub_pos.mpr hq1.2)]
                · rw [indicator_of_notMem (show q ∉ Set.univ ×ˢ A from fun h ↦ hq2 h.2),
                    indicator_of_notMem (show (p, q) ∉ {w : (ℝ × E3) × (ℝ × E3) |
                      w.2.1 ∈ Ioo (0 : ℝ) w.1.1 ∧ w.2.2 ∈ A} from fun h ↦ hq2 h.2)]
              · rw [indicator_of_notMem (show q ∉ Ioo (0 : ℝ) p.1 ×ˢ Set.univ from
                    fun h ↦ hq1 h.1),
                  indicator_of_notMem (show (p, q) ∉ {w : (ℝ × E3) × (ℝ × E3) |
                    w.2.1 ∈ Ioo (0 : ℝ) w.1.1 ∧ w.2.2 ∈ A} from fun h ↦ hq1 h.1)]
            change ∫ q : ℝ × E3, g_p q ∂((volume.restrict (Ioo (0 : ℝ) (r ^ 2))).prod volume) = _
            rw [integral_prod _ hint_p]
            have heq_s (s : ℝ) (_ : s ∈ Ioo (0 : ℝ) (r ^ 2)) :
                (∫ y : E3, g_p (s, y)) = (Ioo (0 : ℝ) p.1).indicator (fun s ↦
                  ∫ y in A, oseenTensorKernel j k l (p.1 - s) (p.2 - y) *
                    (u y s k * v y s l)) s := by
              dsimp only [g_p]
              by_cases hs : s ∈ Ioo (0 : ℝ) p.1
              · rw [indicator_of_mem hs, ← integral_indicator hA]
                refine integral_congr_ae (.of_forall fun y ↦ ?_)
                dsimp only
                by_cases hy : y ∈ A
                · rw [indicator_of_mem hy,
                    indicator_of_mem (show (p, (s, y)) ∈ {w : (ℝ × E3) × (ℝ × E3) |
                      w.2.1 ∈ Ioo (0 : ℝ) w.1.1 ∧ w.2.2 ∈ A} from ⟨hs, hy⟩),
                    oseenKernelPos_eq_of_pos j k l (sub_pos.mpr hs.2)]
                · rw [indicator_of_notMem hy,
                    indicator_of_notMem (show (p, (s, y)) ∉ {w : (ℝ × E3) × (ℝ × E3) |
                      w.2.1 ∈ Ioo (0 : ℝ) w.1.1 ∧ w.2.2 ∈ A} from fun h ↦ hy h.2)]
              · rw [indicator_of_notMem hs]
                refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
                dsimp only [Pi.zero_apply]
                rw [indicator_of_notMem (show (p, (s, y)) ∉ {w : (ℝ × E3) × (ℝ × E3) |
                  w.2.1 ∈ Ioo (0 : ℝ) w.1.1 ∧ w.2.2 ∈ A} from fun h ↦ hs h.1)]
            rw [setIntegral_congr_fun measurableSet_Ioo heq_s,
              setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
          have hN_m (k l : Fin 3) : AEMeasurable (fun p : ℝ × E3 ↦
              ENNReal.ofReal (|N k l p.2 p.1| ^ 2 * p.1 ^ α)) μB :=
            (((continuous_abs.pow 2).comp_aestronglyMeasurable
              (haesm_piece k l (ball x₀ (2 * r)) measurableSet_ball)).aemeasurable.mul
              (continuous_fst.measurable.pow_const α).aemeasurable).ennreal_ofReal
          have hF_m (k l : Fin 3) : AEMeasurable (fun p : ℝ × E3 ↦
              ENNReal.ofReal (|F k l p.2 p.1| ^ 2 * p.1 ^ α)) μB :=
            (((continuous_abs.pow 2).comp_aestronglyMeasurable
              (haesm_piece k l (ball x₀ (2 * r))ᶜ measurableSet_ball.compl)).aemeasurable.mul
              (continuous_fst.measurable.pow_const α).aemeasurable).ennreal_ofReal
          have hNF_m (k l : Fin 3) : AEMeasurable (fun p : ℝ × E3 ↦
              ENNReal.ofReal (|N k l p.2 p.1| ^ 2 * p.1 ^ α) +
                ENNReal.ofReal (|F k l p.2 p.1| ^ 2 * p.1 ^ α)) μB :=
            (hN_m k l).add (hF_m k l)
          have hkl_m (k : Fin 3) : AEMeasurable (fun p : ℝ × E3 ↦ ∑ l : Fin 3,
              (ENNReal.ofReal (|N k l p.2 p.1| ^ 2 * p.1 ^ α) +
                ENNReal.ofReal (|F k l p.2 p.1| ^ 2 * p.1 ^ α))) μB :=
            Finset.aemeasurable_fun_sum _ fun l _ ↦ hNF_m k l
          have hsum_m : AEMeasurable (fun p : ℝ × E3 ↦ ∑ k : Fin 3, ∑ l : Fin 3,
              (ENNReal.ofReal (|N k l p.2 p.1| ^ 2 * p.1 ^ α) +
                ENNReal.ofReal (|F k l p.2 p.1| ^ 2 * p.1 ^ α))) μB :=
            Finset.aemeasurable_fun_sum _ fun k _ ↦ hkl_m k
          rw [← lintegral_prod _ hsum_m, lintegral_finsetSum' _ fun k _ ↦ hkl_m k]
          refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [lintegral_finsetSum' _ fun l _ ↦ hNF_m k l]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [lintegral_add_left' (hN_m k l), lintegral_prod _ (hN_m k l),
            lintegral_prod _ (hF_m k l)]
        refine (mul_le_mul_right h1 _).trans_eq ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ mul_add _ _ _
      refine hsum_step.trans ?_
      have hkl_le (k l : Fin 3) :
          ENNReal.ofReal (r ^ (-(2 * α + 3))) *
            (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
              ENNReal.ofReal (|N k l x t| ^ 2 * t ^ α)) +
          ENNReal.ofReal (r ^ (-(2 * α + 3))) *
            (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ x in ball x₀ r,
              ENNReal.ofReal (|F k l x t| ^ 2 * t ^ α)) ≤
          ENNReal.ofReal ((Cnear + Cfar) * (Mu k * Mv l) ^ 2) := by
        refine (add_le_add (hnear hα_le (hu k) (hv l) (hMu_lt k) (hMv_lt l) j k l x₀ hr hrT)
          (hfar (hu k) (hv l) (hMu_lt k) (hMv_lt l) j k l x₀ hr hrT)).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      refine (mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
        hkl_le k l) _).trans ?_
      have hsum_ofReal : ∑ k : Fin 3, ∑ l : Fin 3,
            ENNReal.ofReal ((Cnear + Cfar) * (Mu k * Mv l) ^ 2) =
          ENNReal.ofReal (∑ k : Fin 3, ∑ l : Fin 3, (Cnear + Cfar) * (Mu k * Mv l) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ by positivity)]
        exact Finset.sum_congr rfl fun k _ ↦
          (ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ by positivity)).symm
      rw [hsum_ofReal, ← ENNReal.ofReal_mul (by positivity)]
      have hsq_rhs : ENNReal.ofReal (Ccar ^ 2 * (SU * SV) ^ 2) =
          (ENNReal.ofReal Ccar * (vecKatoSolutionSeminorm α T u *
            vecKatoSolutionSeminorm α T v)) ^ 2 := by
        rw [← hMu_sum, ← hMv_sum, ← ENNReal.ofReal_mul hSU_nn,
          ← ENNReal.ofReal_mul hCcar_pos.le, ← ENNReal.ofReal_pow (by positivity)]
        congr 1; ring
      rw [← hsq_rhs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq_sum : ∑ k : Fin 3, ∑ l : Fin 3, (Mu k * Mv l) ^ 2 ≤ (SU * SV) ^ 2 := by
        have h1 : ∑ k : Fin 3, ∑ l : Fin 3, (Mu k * Mv l) ^ 2 =
            (∑ k : Fin 3, Mu k ^ 2) * (∑ l : Fin 3, Mv l ^ 2) := by
          simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        have h2 : ∑ k : Fin 3, Mu k ^ 2 ≤ SU ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        have h3 : ∑ l : Fin 3, Mv l ^ 2 ≤ SV ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        rw [h1, mul_pow]
        exact mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      have hCcar_sq : Ccar ^ 2 = 18 * (Cnear + Cfar) := Real.sq_sqrt (by positivity)
      rw [hCcar_sq]
      calc 18 * ∑ k : Fin 3, ∑ l : Fin 3, (Cnear + Cfar) * (Mu k * Mv l) ^ 2
        _ = 18 * (Cnear + Cfar) * ∑ k : Fin 3, ∑ l : Fin 3, (Mu k * Mv l) ^ 2 := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ 18 * (Cnear + Cfar) * (SU * SV) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_sum (by positivity)
  rw [vecKatoSolutionSeminorm_def]
  calc ∑ j : Fin 3, katoSolutionSeminorm α T (fun x t ↦ oseenBilinear u v x t j)
    _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (Cpt + Ccar) *
          (vecKatoSolutionSeminorm α T u * vecKatoSolutionSeminorm α T v) :=
        Finset.sum_le_sum fun j _ ↦ hcomp j
    _ = ENNReal.ofReal C * vecKatoSolutionSeminorm α T u * vecKatoSolutionSeminorm α T v := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-! ### 4. Mild Navier–Stokes solutions, scaling invariance, and witnesses -/

/-- A velocity field `u : ℝ³ → ℝ → ℝ³` is a **mild solution** of the three-dimensional
incompressible Navier–Stokes equations on `ℝ³ × (0, T)` with initial datum `a : ℝ³ → ℝ³`
(`\label{def:uhc-mild-ns}`(iii)) if `u(x, t) = e^{tΔ} a(x) + ℬ(u, u)(x, t)` for every `x ∈ ℝ³`
and `0 < t < T`. -/
def IsMildNavierStokesSolution (T : ℝ≥0∞)
    (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}, 0 < t → ENNReal.ofReal t < T →
    u x t = vecHeatExtension a x t + oseenBilinear u u x t

theorem isMildNavierStokesSolution_def (T : ℝ≥0∞)
    (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsMildNavierStokesSolution T a u =
      (∀ (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}, 0 < t → ENNReal.ofReal t < T →
        u x t = vecHeatExtension a x t + oseenBilinear u u x t) := rfl

@[simp, grind =] theorem isMildNavierStokesSolution_iff {T : ℝ≥0∞}
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsMildNavierStokesSolution T a u ↔
      ∀ (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}, 0 < t → ENNReal.ofReal t < T →
        u x t = vecHeatExtension a x t + oseenBilinear u u x t := Iff.rfl

/-- The zero velocity field is a mild Navier–Stokes solution for zero initial datum on every
horizon `T : ℝ≥0∞`. -/
theorem isMildNavierStokesSolution_zero (T : ℝ≥0∞) :
    IsMildNavierStokesSolution T 0 0 := fun x {t} _ _ ↦ by simp

/-- Every velocity field is vacuously a mild solution on the empty horizon `T = 0`. -/
theorem isMildNavierStokesSolution_zero_horizon
    (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsMildNavierStokesSolution 0 a u := fun _ {_} _ ht ↦ (not_lt_zero ht).elim

/-- Restricting the time horizon preserves mild Navier–Stokes solutions. -/
theorem IsMildNavierStokesSolution.mono {T₁ T₂ : ℝ≥0∞} (hT : T₁ ≤ T₂)
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsMildNavierStokesSolution T₂ a u) : IsMildNavierStokesSolution T₁ a u :=
  fun x {_} ht ht₁ ↦ hu x ht (lt_of_lt_of_le ht₁ hT)

/-- `IsMildNavierStokesSolution T a` depends only on the values of `u` on `ℝ³ × (0, T)`. -/
theorem isMildNavierStokesSolution_congr_on {T : ℝ≥0∞}
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}, 0 < t → ENNReal.ofReal t < T → u x t = v x t) :
    IsMildNavierStokesSolution T a u ↔ IsMildNavierStokesSolution T a v := by
  have hB (x : E3) {t : ℝ} (htT : ENNReal.ofReal t < T) :
      oseenBilinear u u x t = oseenBilinear v v x t := by
    ext j; simp only [oseenBilinear_apply]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ integral_congr_ae (.of_forall fun y ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [h y hs.1 ((ENNReal.ofReal_le_ofReal hs.2.le).trans_lt htT)]
  exact ⟨fun hu x {t} ht htT ↦ by rw [← h x ht htT, ← hB x htT]; exact hu x ht htT,
    fun hv x {t} ht htT ↦ by rw [h x ht htT, hB x htT]; exact hv x ht htT⟩

/-- **Exact parabolic scaling invariance of mild Navier–Stokes solutions**
(`\label{prop:uhc-ns-scaling}`(ii)): for every `c > 0` and every horizon `T : ℝ≥0∞`, `u_c` is a
mild solution on `(0, T / c²)` with initial datum `a_c` if and only if `u` is a mild solution on
`(0, T)` with initial datum `a`. -/
theorem isMildNavierStokesSolution_criticalRescale_iff {T : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsMildNavierStokesSolution (T / ENNReal.ofReal (c ^ 2))
        (criticalInitialRescale c a) (criticalVelocityRescale c u) ↔
      IsMildNavierStokesSolution T a u := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  constructor
  · intro h x t ht htT
    have ht' : 0 < (c ^ 2)⁻¹ * t := mul_pos (inv_pos.mpr hc2) ht
    have ht'T : ENNReal.ofReal ((c ^ 2)⁻¹ * t) < T / ENNReal.ofReal (c ^ 2) :=
      (ofReal_lt_div_ofReal_iff hc2).mpr (by simpa [mul_inv_cancel_left₀ hc2.ne'] using htT)
    have heq := h (c⁻¹ • x) ht' ht'T
    rw [criticalVelocityRescale_apply, vecHeatExtension_criticalInitialRescale hc ht',
      oseenBilinear_criticalVelocityRescale hc, smul_inv_smul₀ hc.ne',
      mul_inv_cancel_left₀ hc2.ne', ← smul_add] at heq
    exact smul_right_injective E3 hc.ne' heq
  · intro h x t ht htT
    rw [criticalVelocityRescale_apply, vecHeatExtension_criticalInitialRescale hc ht,
      oseenBilinear_criticalVelocityRescale hc, ← smul_add]
    exact congrArg (c • ·) (h (c • x) (mul_pos hc2 ht) ((ofReal_lt_div_ofReal_iff hc2).mp htT))

/-- Non-vacuity and non-tautology witnesses for `IsMildNavierStokesSolution` within the jointly
measurable critical Kato class `MemVecKatoSolution α ⊤`. -/
theorem witnesses_isMildNavierStokesSolution (α : ℝ) :
    (∃ u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) ∧
      MemVecKatoSolution α ⊤ u ∧ IsMildNavierStokesSolution ⊤ 0 u) ∧
    (∃ u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) ∧
      MemVecKatoSolution α ⊤ u ∧ ¬ IsMildNavierStokesSolution ⊤ 0 u) := by
  refine ⟨⟨0, fun _ ↦ aestronglyMeasurable_zero, memVecKatoSolution_zero α ⊤,
      isMildNavierStokesSolution_zero ⊤⟩, ?_⟩
  let u : E3 → ℝ → E3 := fun _ t ↦ if t = 1 then EuclideanSpace.single 0 (1 : ℝ) else 0
  have hu_meas (j : Fin 3) : AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
      ((volume : Measure E3).prod volume) := by
    have hset : MeasurableSet {p : E3 × ℝ | p.2 = 1} :=
      (isClosed_eq continuous_snd continuous_const).measurableSet
    refine ((aestronglyMeasurable_const
        (b := (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j)).indicator hset).congr
      (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, u]
    by_cases hp : p.2 = 1
    · rw [indicator_of_mem hp]; simp [hp]
    · rw [indicator_of_notMem hp]; simp [hp]
  have hu_kato : MemVecKatoSolution α ⊤ u := by
    rw [memVecKatoSolution_iff, vecKatoSolutionSeminorm_def]
    have hcomp (j : Fin 3) : katoSolutionSeminorm α ⊤ (fun x t ↦ u x t j) ≤ 1 := by
      refine (katoSolutionSeminorm_le_add (C₁ := 1) (C₂ := 0) (fun x t ht _ ↦ ?_)
        (fun x₀ r hr _ ↦ ?_)).trans_eq (add_zero 1)
      · dsimp only [u]
        split_ifs with h1
        · subst h1
          have hj : |(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j| ≤ 1 := by
            by_cases h0 : j = 0 <;> simp [h0]
          simpa using ENNReal.ofReal_le_ofReal hj
        · simp
      · have hzero : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
            ENNReal.ofReal (|u y t j| ^ 2 * t ^ α) = 0 := by
          refine (lintegral_eq_zero_iff' ?_).mpr ?_
          · exact AEMeasurable.lintegral_prod_right' (by
              have hsub : AEStronglyMeasurable (fun p : ℝ × E3 ↦ u p.2 p.1 j)
                  ((volume.restrict (Ioo (0 : ℝ) (r ^ 2))).prod (volume.restrict (ball x₀ r))) :=
                ((hu_meas j).comp_measurePreserving Measure.measurePreserving_swap).mono_measure
                  (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
              exact (((continuous_abs.pow 2).comp_aestronglyMeasurable hsub).aemeasurable.mul
                (continuous_fst.measurable.pow_const α).aemeasurable).ennreal_ofReal)
          · have hae : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (0 : ℝ) (r ^ 2)), t ≠ 1 := by
              rw [ae_iff]
              have hle : volume.restrict (Ioo (0 : ℝ) (r ^ 2)) {t : ℝ | ¬ t ≠ 1} ≤
                  volume ({1} : Set ℝ) := by
                simpa only [not_not, Set.ofPred_eq_eq_singleton] using
                  Measure.restrict_apply_le (Ioo (0 : ℝ) (r ^ 2)) ({1} : Set ℝ)
              exact le_antisymm (hle.trans_eq Real.volume_singleton) bot_le
            exact hae.mono fun t ht ↦ by simp [u, ht]
        rw [hzero, mul_zero]; exact bot_le
    exact (Finset.sum_le_sum fun j _ ↦ hcomp j).trans_lt (by simp)
  refine ⟨u, hu_meas, hu_kato, fun hmild ↦ ?_⟩
  have h1 := hmild 0 one_pos ENNReal.ofReal_lt_top
  have hB0 : oseenBilinear u u 0 1 = 0 := by
    ext j; rw [oseenBilinear_apply, PiLp.zero_apply, neg_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [u, ne_of_lt hs.2]
  rw [vecHeatExtension_zero, hB0, add_zero] at h1
  have hcoord := congrArg (fun w : E3 ↦ w 0) h1
  simp [u] at hcoord

/-! ### 5. Unconditional small-data well-posedness via Picard contraction -/

private lemma ofReal_sqrt_mul_norm_le_vecKatoSolutionSeminorm {α : ℝ} {T : ℝ≥0∞}
    {w : E3 → ℝ → E3} (x : E3) {t : ℝ} (ht : 0 < t) (htT : ENNReal.ofReal t < T) :
    ENNReal.ofReal (Real.sqrt t * ‖w x t‖) ≤ vecKatoSolutionSeminorm α T w := by
  have hnorm : ‖w x t‖ ≤ ∑ j : Fin 3, |w x t j| := by
    have hsq : ‖w x t‖ ^ 2 ≤ (∑ j : Fin 3, |w x t j|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs]
      nlinarith [abs_nonneg (w x t 0), abs_nonneg (w x t 1), abs_nonneg (w x t 2)]
    nlinarith [norm_nonneg (w x t),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (w x t j)]
  calc ENNReal.ofReal (Real.sqrt t * ‖w x t‖)
    _ ≤ ENNReal.ofReal (∑ j : Fin 3, Real.sqrt t * |w x t j|) := by
        rw [← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg t))
    _ = ∑ j : Fin 3, ENNReal.ofReal (Real.sqrt t * |w x t j|) :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
    _ ≤ vecKatoSolutionSeminorm α T w :=
        Finset.sum_le_sum fun j _ ↦ le_katoSolutionSeminorm_sup (u := fun y s ↦ w y s j) x ht htT

private lemma norm_apply_le_of_vecKatoSolutionSeminorm_le {α : ℝ} {T : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    {w : E3 → ℝ → E3} (hw : vecKatoSolutionSeminorm α T w ≤ ENNReal.ofReal M)
    (x : E3) {t : ℝ} (ht : 0 < t) (htT : ENNReal.ofReal t < T) :
    ‖w x t‖ ≤ M / Real.sqrt t := by
  have h1 := (ENNReal.ofReal_le_ofReal_iff hM).mp
    ((ofReal_sqrt_mul_norm_le_vecKatoSolutionSeminorm (α := α) x ht htT).trans hw)
  exact (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr (by linarith)

private lemma vecKatoSolutionSeminorm_oseenBilinear_self_sub_self_le {α C₁ : ℝ}
    (hα_le : α ≤ 0) {T : ℝ≥0∞} {u v : E3 → ℝ → E3}
    (hbil : ∀ {u' v' : E3 → ℝ → E3},
      (∀ k, AEStronglyMeasurable (Function.uncurry fun y s ↦ u' y s k)
        ((volume : Measure E3).prod volume)) →
      (∀ l, AEStronglyMeasurable (Function.uncurry fun y s ↦ v' y s l)
        ((volume : Measure E3).prod volume)) →
      vecKatoSolutionSeminorm α T (oseenBilinear u' v') ≤
        ENNReal.ofReal C₁ * vecKatoSolutionSeminorm α T u' * vecKatoSolutionSeminorm α T v')
    (hu : ∀ k, AEStronglyMeasurable (Function.uncurry fun y s ↦ u y s k)
      ((volume : Measure E3).prod volume))
    (hv : ∀ l, AEStronglyMeasurable (Function.uncurry fun y s ↦ v y s l)
      ((volume : Measure E3).prod volume))
    (huT : vecKatoSolutionSeminorm α T u ≠ ⊤) (hvT : vecKatoSolutionSeminorm α T v ≠ ⊤) :
    vecKatoSolutionSeminorm α T (fun x t ↦ oseenBilinear u u x t - oseenBilinear v v x t) ≤
      ENNReal.ofReal C₁ * (vecKatoSolutionSeminorm α T u + vecKatoSolutionSeminorm α T v) *
        vecKatoSolutionSeminorm α T (u - v) := by
  have hsub : ∀ k, AEStronglyMeasurable (Function.uncurry fun y s ↦ (u - v) y s k)
      ((volume : Measure E3).prod volume) := fun k ↦ (hu k).sub (hv k)
  rw [vecKatoSolutionSeminorm_congr_on (v := oseenBilinear u (u - v) + oseenBilinear (u - v) v)
    fun x t ht htT ↦ oseenBilinear_self_sub_self_of_kato hα_le hu hv huT hvT x ht htT]
  refine (vecKatoSolutionSeminorm_add_le (aestronglyMeasurable_oseenBilinear_coord hu hsub)
    (aestronglyMeasurable_oseenBilinear_coord hsub hv)).trans ?_
  exact (add_le_add (hbil hu hsub) (hbil hsub hv)).trans_eq (by ring)

/-- Picard iterates `u₀ = 0`, `u_{n + 1} = e^{tΔ} a + ℬ(u_n, u_n)` for mild Navier–Stokes. -/
private def navierStokesPicard (a : E3 → E3) : ℕ → E3 → ℝ → E3
  | 0 => 0
  | n + 1 => fun x t ↦
      vecHeatExtension a x t + oseenBilinear (navierStokesPicard a n) (navierStokesPicard a n) x t

/-- **Unconditional small-data well-posedness for 3D incompressible mild Navier–Stokes in
`X_{3 + 2α, T}`** (`\label{thm:uhc-ns-well-ill-posed}`(i)):
for every `-1 < α ≤ 0`, there exist constants `δ, R, C > 0` depending only on `α` (independent of
the horizon `T : ℝ≥0∞`) such that:
1. *(Existence and linear-size bound)* For every horizon `T : ℝ≥0∞` and every measurable initial
   velocity field `a : ℝ³ → ℝ³` with `‖a‖_{3 + 2α, -1, T} ≤ δ`, there exists a jointly measurable
   mild solution `u` on `ℝ³ × (0, T)` satisfying
   `‖u‖_{X_{3 + 2α, T}} ≤ C ‖a‖_{3 + 2α, -1, T} ≤ R`.
2. *(Uniqueness in the closed Kato ball of radius `R`)* Any two jointly measurable mild solutions
   `u, v` on `ℝ³ × (0, T)` with `‖u‖_{X_{3 + 2α, T}} ≤ R` and `‖v‖_{X_{3 + 2α, T}} ≤ R` agree
   pointwise for all `x ∈ ℝ³` and `0 < t < T`. -/
theorem exists_mildNavierStokes_smallData_wellPosedness {α : ℝ} (hα_gt : -1 < α) (hα_le : α ≤ 0) :
    ∃ δ > 0, ∃ R > 0, ∃ C > 0,
      (∀ {T : ℝ≥0∞} {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
        AEStronglyMeasurable a volume →
        vecHeatCarlesonInitialSeminorm α T a ≤ ENNReal.ofReal δ →
        ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3),
          (∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
            ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) ∧
          IsMildNavierStokesSolution T a u ∧
          vecKatoSolutionSeminorm α T u ≤
            ENNReal.ofReal C * vecHeatCarlesonInitialSeminorm α T a ∧
          vecKatoSolutionSeminorm α T u ≤ ENNReal.ofReal R) ∧
      (∀ {T : ℝ≥0∞} {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {u v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)},
        (∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) →
        (∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ v x t j)
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume)) →
        IsMildNavierStokesSolution T a u →
        IsMildNavierStokesSolution T a v →
        vecKatoSolutionSeminorm α T u ≤ ENNReal.ofReal R →
        vecKatoSolutionSeminorm α T v ≤ ENNReal.ofReal R →
        ∀ (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ},
          0 < t → ENNReal.ofReal t < T → u x t = v x t) := by
  obtain ⟨C₀, hC₀, hlin⟩ := exists_vecKatoSolutionSeminorm_vecHeatExtension_le (E := E3) (m := 3) α
  obtain ⟨C₁, hC₁, hbil⟩ := exists_vecKatoSolutionSeminorm_oseenBilinear_le hα_gt hα_le
  set δ : ℝ := 1 / (8 * C₀ * C₁)
  set R : ℝ := 1 / (4 * C₁)
  set C : ℝ := 2 * C₀
  have hδ : 0 < δ := by positivity
  have hR : 0 < R := by positivity
  have hC : 0 < C := by positivity
  have hCδ : C * δ = R := by dsimp only [C, δ, R]; field_simp [hC₀.ne', hC₁.ne']; ring
  have hC₁R : C₁ * R = 1 / 4 := by dsimp only [R]; field_simp [hC₁.ne']
  have h2C₁R : C₁ * (R + R) = 1 / 2 := by linarith
  have hcontract {T : ℝ≥0∞} {u v : E3 → ℝ → E3}
      (hu : ∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
        ((volume : Measure E3).prod volume))
      (hv : ∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ v x t j)
        ((volume : Measure E3).prod volume))
      (huR : vecKatoSolutionSeminorm α T u ≤ ENNReal.ofReal R)
      (hvR : vecKatoSolutionSeminorm α T v ≤ ENNReal.ofReal R) :
      vecKatoSolutionSeminorm α T (fun x t ↦ oseenBilinear u u x t - oseenBilinear v v x t) ≤
        ENNReal.ofReal (1 / 2) * vecKatoSolutionSeminorm α T (u - v) := by
    have huT : vecKatoSolutionSeminorm α T u ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top huR
    have hvT : vecKatoSolutionSeminorm α T v ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvR
    refine (vecKatoSolutionSeminorm_oseenBilinear_self_sub_self_le
      hα_le hbil hu hv huT hvT).trans ?_
    refine mul_le_mul_left ((mul_le_mul_right (add_le_add huR hvR) _).trans_eq ?_) _
    rw [← ENNReal.ofReal_add hR.le hR.le, ← ENNReal.ofReal_mul hC₁.le, h2C₁R]
  refine ⟨δ, hδ, R, hR, C, hC, ?_, ?_⟩
  · intro T a ha ha_small
    set un : ℕ → E3 → ℝ → E3 := navierStokesPicard a
    set ra : ℝ≥0∞ := ENNReal.ofReal C * vecHeatCarlesonInitialSeminorm α T a
    have hra_le_R : ra ≤ ENNReal.ofReal R := by
      refine (mul_le_mul_right ha_small _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC.le, hCδ]
    have hmeas : ∀ n j, AEStronglyMeasurable (Function.uncurry fun x t ↦ un n x t j)
        ((volume : Measure E3).prod volume) := by
      intro n
      induction n with
      | zero => exact fun _ ↦ aestronglyMeasurable_zero
      | succ n ih =>
        intro j
        exact (aestronglyMeasurable_vecHeatExtension_coord ha j).add
          (aestronglyMeasurable_oseenBilinear_coord ih ih j)
    have hball : ∀ n, vecKatoSolutionSeminorm α T (un n) ≤ ra := by
      intro n
      induction n with
      | zero => simp [un, navierStokesPicard]
      | succ n ih =>
        have hstep : vecKatoSolutionSeminorm α T (un (n + 1)) ≤
            vecKatoSolutionSeminorm α T (vecHeatExtension a) +
              vecKatoSolutionSeminorm α T (oseenBilinear (un n) (un n)) :=
          vecKatoSolutionSeminorm_add_le (aestronglyMeasurable_vecHeatExtension_coord ha)
            (aestronglyMeasurable_oseenBilinear_coord (hmeas n) (hmeas n))
        refine hstep.trans ?_
        have hquad : vecKatoSolutionSeminorm α T (oseenBilinear (un n) (un n)) ≤
            ENNReal.ofReal (1 / 4) * ra := by
          refine (hbil (hmeas n) (hmeas n)).trans ?_
          refine (mul_le_mul' (mul_le_mul_right (ih.trans hra_le_R) _) ih).trans_eq ?_
          rw [← ENNReal.ofReal_mul hC₁.le, hC₁R]
        refine (add_le_add (hlin T ha) hquad).trans ?_
        rw [show ENNReal.ofReal (1 / 4) * ra =
            ENNReal.ofReal (C₀ / 2) * vecHeatCarlesonInitialSeminorm α T a from by
              dsimp only [ra, C]
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring,
          ← add_mul, ← ENNReal.ofReal_add hC₀.le (by positivity)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)) _
    have hball_R (n : ℕ) : vecKatoSolutionSeminorm α T (un n) ≤ ENNReal.ofReal R :=
      (hball n).trans hra_le_R
    have hdiff : ∀ n, vecKatoSolutionSeminorm α T (un (n + 1) - un n) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n * R) := by
      intro n
      induction n with
      | zero =>
        simpa [un, navierStokesPicard] using hball_R 1
      | succ n ih =>
        have hcongr : vecKatoSolutionSeminorm α T (un (n + 2) - un (n + 1)) =
            vecKatoSolutionSeminorm α T (fun x t ↦
              oseenBilinear (un (n + 1)) (un (n + 1)) x t - oseenBilinear (un n) (un n) x t) :=
          vecKatoSolutionSeminorm_congr_on fun x t _ _ ↦ by
            simp [un, navierStokesPicard, add_sub_add_left_eq_sub]
        rw [hcongr]
        refine (hcontract (hmeas (n + 1)) (hmeas n) (hball_R (n + 1)) (hball_R n)).trans ?_
        refine (mul_le_mul_right ih _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    have hcauchy (x : E3) {t : ℝ} (ht : 0 < t) (htT : ENNReal.ofReal t < T) :
        CauchySeq (fun n ↦ un n x t) := by
      refine cauchySeq_of_le_geometric (1 / 2) (R / Real.sqrt t) (by norm_num) fun n ↦ ?_
      rw [dist_eq_norm_sub']
      refine (norm_apply_le_of_vecKatoSolutionSeminorm_le (by positivity) (hdiff n) x ht htT
        ).trans_eq ?_
      ring
    let u : E3 → ℝ → E3 := fun x t ↦
      if 0 < t ∧ ENNReal.ofReal t < T then limUnder atTop (fun n ↦ un n x t) else 0
    have hlim (x : E3) {t : ℝ} (ht : 0 < t) (htT : ENNReal.ofReal t < T) :
        Tendsto (fun n ↦ un n x t) atTop (𝓝 (u x t)) := by
      have hconv := cauchySeq_tendsto_of_complete (hcauchy x ht htT)
      have hlim_eq : u x t = limUnder atTop (fun n ↦ un n x t) := by simp [u, ht, htT]
      rw [hlim_eq]
      exact tendsto_nhds_limUnder hconv
    have hu_meas : ∀ j, AEStronglyMeasurable (Function.uncurry fun x t ↦ u x t j)
        ((volume : Measure E3).prod volume) := by
      set S : Set (E3 × ℝ) := {p | 0 < p.2 ∧ ENNReal.ofReal p.2 < T}
      have hS : MeasurableSet S :=
        (isOpen_lt continuous_const continuous_snd).measurableSet.inter
          (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_snd) continuous_const).measurableSet
      intro j
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hmeas n j).indicator hS)
        (.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      by_cases hp : p ∈ S
      · simp_rw [indicator_of_mem hp]
        exact ((EuclideanSpace.proj j).continuous.continuousAt.tendsto).comp
          (hlim p.1 hp.1 hp.2)
      · simp_rw [indicator_of_notMem hp]
        have hnot : ¬ (0 < p.2 ∧ ENNReal.ofReal p.2 < T) := hp
        simp [u, hnot]
    have hu_ra : vecKatoSolutionSeminorm α T u ≤ ra :=
      vecKatoSolutionSeminorm_le_of_tendsto hmeas (fun x t ht htT ↦ hlim x ht htT) hball
    have hu_R : vecKatoSolutionSeminorm α T u ≤ ENNReal.ofReal R := hu_ra.trans hra_le_R
    have htail (n : ℕ) :
        vecKatoSolutionSeminorm α T (u - un n) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n * R) := by
      have hpart (m : ℕ) : vecKatoSolutionSeminorm α T (un (n + m) - un n) ≤
          ENNReal.ofReal ((2 - 2 * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ n * R) := by
        induction m with
        | zero => simp
        | succ m ih =>
          have hsplit : un (n + (m + 1)) - un n =
              (un (n + m + 1) - un (n + m)) + (un (n + m) - un n) := by
            ext x t j; simp [Nat.add_assoc]
          rw [hsplit]
          refine (vecKatoSolutionSeminorm_add_le
            (fun j ↦ (hmeas (n + m + 1) j).sub (hmeas (n + m) j))
            (fun j ↦ (hmeas (n + m) j).sub (hmeas n j))).trans ?_
          refine (add_le_add (hdiff (n + m)) ih).trans_eq ?_
          rw [← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (mul_nonneg (by
              have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
              linarith) (by positivity)) hR.le)]
          congr 1; rw [pow_add, pow_succ]; ring
      refine vecKatoSolutionSeminorm_le_of_tendsto (un := fun m ↦ un (n + m) - un n)
        (fun m j ↦ (hmeas (n + m) j).sub (hmeas n j))
        (fun x t ht htT ↦ by
          have hshift : Tendsto (fun m ↦ un (n + m) x t) atTop (𝓝 (u x t)) :=
            ((hlim x ht htT).comp (tendsto_add_atTop_nat n)).congr fun m ↦ by
              simp only [Function.comp_def, Nat.add_comm]
          simpa only [Pi.sub_apply] using hshift.sub tendsto_const_nhds)
        fun m ↦ (hpart m).trans (ENNReal.ofReal_le_ofReal ?_)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ n * R := by positivity
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      nlinarith
    have hu_mild : IsMildNavierStokesSolution T a u := by
      intro x t ht htT
      have hlim_lhs : Tendsto (fun n ↦ un (n + 1) x t) atTop (𝓝 (u x t)) :=
        (hlim x ht htT).comp (tendsto_add_atTop_nat 1)
      have hB_tend : Tendsto (fun n ↦ oseenBilinear (un n) (un n) x t) atTop
          (𝓝 (oseenBilinear u u x t)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hzero : Tendsto (fun n : ℕ ↦ (R / Real.sqrt t) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
              Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0)).const_mul (R / Real.sqrt t)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
        rw [norm_sub_rev]
        have hBn : vecKatoSolutionSeminorm α T
            (fun y s ↦ oseenBilinear u u y s - oseenBilinear (un n) (un n) y s) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ n * R) := by
          refine (hcontract hu_meas (hmeas n) hu_R (hball_R n)).trans ?_
          refine (mul_le_mul_right (htail n) _).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        refine (norm_apply_le_of_vecKatoSolutionSeminorm_le (by positivity) hBn x ht htT
          ).trans_eq ?_
        ring
      have hlim_rhs : Tendsto (fun n ↦ un (n + 1) x t) atTop
          (𝓝 (vecHeatExtension a x t + oseenBilinear u u x t)) :=
        tendsto_const_nhds.add hB_tend
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    exact ⟨u, hu_meas, hu_mild, hu_ra, hu_R⟩
  · intro T a u v hu hv hu_mild hv_mild huR hvR x t ht htT
    have hD_le : vecKatoSolutionSeminorm α T (u - v) ≤
        ENNReal.ofReal (1 / 2) * vecKatoSolutionSeminorm α T (u - v) := by
      have hcongr : vecKatoSolutionSeminorm α T (u - v) =
          vecKatoSolutionSeminorm α T (fun y s ↦ oseenBilinear u u y s - oseenBilinear v v y s) :=
        vecKatoSolutionSeminorm_congr_on fun y s hs hsT ↦ by
          simp only [Pi.sub_apply, hu_mild y hs hsT, hv_mild y hs hsT, add_sub_add_left_eq_sub]
      exact hcongr.trans_le (hcontract hu hv huR hvR)
    have hD_ne_top : vecKatoSolutionSeminorm α T (u - v) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
        ((vecKatoSolutionSeminorm_sub_le hu hv).trans (add_le_add huR hvR))
    have hD_zero : vecKatoSolutionSeminorm α T (u - v) = 0 := by
      have hreal : (vecKatoSolutionSeminorm α T (u - v)).toReal ≤
          (1 / 2 : ℝ) * (vecKatoSolutionSeminorm α T (u - v)).toReal := by
        have h := (ENNReal.toReal_le_toReal hD_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_ne_top)).mpr hD_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
      have h0 : (vecKatoSolutionSeminorm α T (u - v)).toReal = 0 :=
        le_antisymm (by linarith) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hD_ne_top
    have hpt := norm_apply_le_of_vecKatoSolutionSeminorm_le (α := α) (M := 0) le_rfl
      (by rw [ENNReal.ofReal_zero, hD_zero]) x ht htT
    rw [zero_div] at hpt
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hpt (norm_nonneg _)))

end MeasureTheory
