module

public import PaperLib.Analysis.PorousMedium.FiltrationGalerkin1D
public import PaperLib.Analysis.PorousMedium.SineBasis1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Holmgren Galerkin Duality Splitting and Energy Error Bounds in 1D

Reusable splitting identities, interval-integrability lemmas, and `L²`-energy Cauchy–Schwarz error
bounds for the time-frozen backward Fourier–sine Galerkin approximation of the 1D filtration
equation `u_t - (Ψ(u))_{xx} = 0` on `[-2R, 2R] × [0, T]`.

## Main declarations

- `PorousMedium.intervalIntegrable_a_sineBasis_mul`: spatial interval-integrability of
  `a(x) s_k(x) s_j(x)`.
- `PorousMedium.abs_integral_sqrt_a_S_mul_le`: Cauchy–Schwarz bound against `∫ a S^2`.
- `PorousMedium.intervalIntegrable_step_mul_S`: time interval-integrability for piecewise-constant
  diffusivity pairings against `S`.
- `PorousMedium.holmgren_step_splitting_at_t`: pointwise-in-time decomposition into projection,
  time-discretization, diffusivity regularization, and cutoff errors.
- `PorousMedium.holmgren_step_rem_bound`: time-integrated Cauchy–Schwarz remainder bound for step
  discretization and diffusivity regularization errors.
- `PorousMedium.holmgren_B1_bound`: time-integrated Fourier–sine projection remainder bound.
- `PorousMedium.holmgren_B2_bound`: time-integrated `w`-step time-discretization remainder bound.
- `PorousMedium.holmgren_Da_bound`: time-integrated diffusivity regularization remainder bound.
- `PorousMedium.holmgren_B3_bound`: time-integrated `q`-step time-discretization remainder bound.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Splitting Identity and Energy Remainder Bounds -/

section HolmgrenDuality

private lemma intervalIntegrable_a_mul_S_mul {L ε A : ℝ} (Mb : ℝ) (hL_le : -L ≤ L) (hε : 0 < ε)
    (hA : 0 < A) {a S b : ℝ → ℝ} (hS_cont : Continuous S)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ioc (-L) L)))
    (ha_lo : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a x)
    (ha_hi : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), a x ≤ A)
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ioc (-L) L)))
    (hb_bdd : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), |b x| ≤ Mb) :
    IntervalIntegrable (fun x ↦ a x * S x * b x) volume (-L) L := by
  obtain ⟨CS, _, hCS⟩ := continuous_abs_le_on_Ioc hS_cont L
  refine intervalIntegrable_of_ae_abs_le hL_le (C := A * CS * Mb)
    ((ha_meas.mul hS_cont.aestronglyMeasurable.restrict).mul hb_meas) ?_
  filter_upwards [ha_lo, ha_hi, hb_bdd, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hbx hx
  rw [abs_mul, abs_mul, abs_of_nonneg (le_trans hε.le hlo)]
  exact mul_le_mul (mul_le_mul hhi (hCS x hx) (abs_nonneg _) hA.le) hbx (abs_nonneg _)
    (by positivity)

private lemma intervalIntegrable_cutoff_mul_S {R L : ℝ} (Mb : ℝ) (hL_le : -L ≤ L)
    {b S : ℝ → ℝ} (hS_cont : Continuous S)
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ioc (-L) L)))
    (hb_bdd : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), |b x| ≤ Mb) :
    IntervalIntegrable (fun x ↦ smoothCutoff R x * b x * S x) volume (-L) L := by
  obtain ⟨CS, _, hCS⟩ := continuous_abs_le_on_Ioc hS_cont L
  refine intervalIntegrable_of_ae_abs_le hL_le (C := Mb * CS)
    (((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul hb_meas).mul
      hS_cont.aestronglyMeasurable.restrict) ?_
  filter_upwards [hb_bdd, ae_restrict_mem measurableSet_Ioc] with x hbx hx
  rw [abs_mul, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
  exact mul_le_mul ((mul_le_mul (smoothCutoff_le_one R x) hbx (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)) (hCS x hx) (abs_nonneg _) ((abs_nonneg _).trans hbx)

/-- Spatial interval-integrability of `x ↦ a x * sineBasis L k x * sineBasis L j x` for bounded
measurable diffusivity `a` on `(-L, L]`. -/
theorem intervalIntegrable_a_sineBasis_mul {L ε A : ℝ} (hL : -L ≤ L) (hε : 0 < ε)
    (hA : 0 < A) {a : ℝ → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ioc (-L) L)))
    (ha_lo : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a x)
    (ha_hi : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), a x ≤ A) (k j : ℕ) :
    IntervalIntegrable (fun x ↦ a x * sineBasis L k x * sineBasis L j x) volume (-L) L := by
  obtain ⟨Cj, _, hCj⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L j) L
  exact intervalIntegrable_a_mul_S_mul Cj hL hε hA (continuous_sineBasis L k) ha_meas ha_lo ha_hi
    (continuous_sineBasis L j).aestronglyMeasurable.restrict
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hCj x hx)

/-- Cauchy–Schwarz bound for `∫ (√a S) v` in terms of `∫ a S^2` and an upper bound `V` on
`∫ v^2`. -/
theorem abs_integral_sqrt_a_S_mul_le {L ε V : ℝ} (hL : -L ≤ L) (hε : 0 < ε)
    {a S v : ℝ → ℝ} (ha_lo : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a x)
    (haS_sq : IntervalIntegrable (fun x ↦ a x * S x ^ 2) volume (-L) L)
    (hv_sq : IntervalIntegrable (fun x ↦ v x ^ 2) volume (-L) L)
    (hfg : IntervalIntegrable (fun x ↦ (Real.sqrt (a x) * S x) * v x) volume (-L) L)
    (hV_bd : ∫ x in (-L)..L, v x ^ 2 ≤ V) :
    |∫ x in (-L)..L, (Real.sqrt (a x) * S x) * v x| ≤
      Real.sqrt (∫ x in (-L)..L, a x * S x ^ 2) * Real.sqrt V := by
  have ha_u : ∀ᵐ x ∂volume.restrict (uIoc (-L) L), ε ≤ a x := by rwa [uIoc_of_le hL]
  have hf2 : IntervalIntegrable (fun x ↦ (Real.sqrt (a x) * S x) ^ 2) volume (-L) L :=
    haS_sq.congr_ae (ha_u.mono fun x hx ↦ by
      dsimp only; rw [mul_pow, Real.sq_sqrt (le_trans hε.le hx)])
  have ha_ae : ∀ᵐ x, x ∈ uIoc (-L) L → ε ≤ a x :=
    (ae_restrict_iff' measurableSet_uIoc).1 ha_u
  have hf2_eq : ∫ x in (-L)..L, (Real.sqrt (a x) * S x) ^ 2 = ∫ x in (-L)..L, a x * S x ^ 2 :=
    intervalIntegral.integral_congr_ae
      (ha_ae.mono fun x hx hmem ↦ by rw [mul_pow, Real.sq_sqrt (le_trans hε.le (hx hmem))])
  have hcs := abs_intervalIntegral_mul_le_sqrt hL hf2 hv_sq hfg
  rw [hf2_eq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV_bd) (Real.sqrt_nonneg _))

/-- Time interval-integrability on `[0, T]` for piecewise-constant step pairings against
`S(x, t) = ∑ k, λ_k^2 c_k(t) s_k(x)`. -/
theorem intervalIntegrable_step_mul_S {T : ℝ} (hT : 0 < T)
    {K N : ℕ} (hK : 1 ≤ K) {L : ℝ} {c : ℝ → (Fin N → ℝ)} (hc_cont : Continuous c)
    {F : ℕ → ℝ → ℝ → ℝ}
    (hF_cont : ∀ i < K, ∀ k : Fin N,
      ContinuousOn (fun t ↦ ∫ x in (-L)..L, F i x t * sineBasis L k x) (Icc 0 T))
    (hF_ii : ∀ t ∈ Ioo 0 T, ∀ k : Fin N,
      IntervalIntegrable (fun x ↦ F (stepIdx T K t) x t * sineBasis L k x) volume (-L) L) :
    IntervalIntegrable (fun t ↦ ∫ x in (-L)..L,
      F (stepIdx T K t) x t * ∑ k : Fin N, (sineFreq L k) ^ 2 * c t k * sineBasis L k x)
      volume 0 T := by
  refine intervalIntegrable_stepwise hT hK (H := fun i t ↦
    ∑ k : Fin N, (sineFreq L k) ^ 2 * c t k * ∫ x in (-L)..L, F i x t * sineBasis L k x)
    (fun i hi ↦ continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_const.mul ((continuous_apply k).comp hc_cont).continuousOn).mul
        (hF_cont i hi k))
    fun t ht ↦ ?_
  have hfn : (fun x ↦ F (stepIdx T K t) x t *
        ∑ k : Fin N, (sineFreq L k) ^ 2 * c t k * sineBasis L k x) =
      fun x ↦ ∑ k : Fin N, ((sineFreq L k) ^ 2 * c t k) *
        (F (stepIdx T K t) x t * sineBasis L k x) := by
    ext x; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [hfn, (intervalIntegral_finset_sum fun k _ ↦ (hF_ii t ht k).const_mul _).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]

/-- Pointwise-in-time Holmgren Galerkin duality splitting on `[-2R, 2R]`, decomposing the sum of
the backward ODE residual and elliptic pairing into projection (`B₁`), time-discretization (`B₂`,
`B₃`), diffusivity regularization (`D_a`), and spatial cutoff (`B_cut`) terms. -/
theorem holmgren_step_splitting_at_t {R ε A Mw Mq : ℝ} (hR : 0 < R) (hε : 0 < ε) (hA : 0 < A)
    (hMq0 : 0 ≤ Mq) {N : ℕ} (c dc : Fin N → ℝ) {a w q w_node q_node : ℝ → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ioc (-(2 * R)) (2 * R))))
    (ha_lo : ∀ᵐ x ∂volume.restrict (Ioc (-(2 * R)) (2 * R)), ε ≤ a x)
    (ha_hi : ∀ᵐ x ∂volume.restrict (Ioc (-(2 * R)) (2 * R)), a x ≤ A)
    (hw_int : Integrable w) (hw_bdd : ∀ᵐ x, |w x| ≤ Mw)
    (hw_node_int : Integrable w_node) (hw_node_bdd : ∀ᵐ x, |w_node x| ≤ Mw)
    (hq_meas : AEStronglyMeasurable q volume) (hq_bdd : ∀ᵐ x, |q x| ≤ Mq)
    (hq_node_meas : AEStronglyMeasurable q_node volume) (hq_node_bdd : ∀ᵐ x, |q_node x| ≤ Mq)
    (hdc_eq : ∀ j : Fin N, dc j = ∑ k : Fin N, (sineFreq (2 * R) k) ^ 2 *
      (∫ x in (-(2 * R))..(2 * R), a x * sineBasis (2 * R) k x * sineBasis (2 * R) j x) * c k) :
    (∑ k : Fin N, dc k * ∫ x in (-(2 * R))..(2 * R),
        (smoothCutoff R x * w x) * sineBasis (2 * R) k x) +
      ∑ k : Fin N, c k * ∫ x in (-(2 * R))..(2 * R), q x *
        deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis (2 * R) k y)) x =
      (∫ x in (-(2 * R))..(2 * R),
        a x * (∑ k : Fin N, (sineFreq (2 * R) k) ^ 2 * c k * sineBasis (2 * R) k x) *
          (sineProj (2 * R) N (fun y ↦ smoothCutoff R y * w y) x - smoothCutoff R x * w x)) +
      (∫ x in (-(2 * R))..(2 * R),
        smoothCutoff R x * a x * (w x - w_node x) *
          (∑ k : Fin N, (sineFreq (2 * R) k) ^ 2 * c k * sineBasis (2 * R) k x)) +
      (∫ x in (-(2 * R))..(2 * R),
        smoothCutoff R x * (a x * w_node x - q_node x) *
          (∑ k : Fin N, (sineFreq (2 * R) k) ^ 2 * c k * sineBasis (2 * R) k x)) +
      (∫ x in (-(2 * R))..(2 * R),
        smoothCutoff R x * (q_node x - q x) *
          (∑ k : Fin N, (sineFreq (2 * R) k) ^ 2 * c k * sineBasis (2 * R) k x)) +
      ((∫ x in (-(2 * R))..(2 * R), 2 * 1 * q x * deriv (smoothCutoff R) x *
          deriv (fun y ↦ ∑ k : Fin N, c k * sineBasis (2 * R) k y) x) +
        ∫ x in (-(2 * R))..(2 * R), 1 * q x * deriv (deriv (smoothCutoff R)) x *
          ∑ k : Fin N, c k * sineBasis (2 * R) k x) := by
  set L : ℝ := 2 * R
  have hL_le : -L ≤ L := by dsimp [L]; linarith
  let g : ℝ → ℝ := fun x ↦ smoothCutoff R x * w x
  let φ : ℝ → ℝ := fun x ↦ ∑ k : Fin N, c k * sineBasis L k x
  let S : ℝ → ℝ := fun x ↦ ∑ k : Fin N, (sineFreq L k) ^ 2 * c k * sineBasis L k x
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_sineBasis L k)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc (-L) L)) :=
    (contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
      hw_int.aestronglyMeasurable.restrict
  have hg_bdd : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), |g x| ≤ Mw := by
    filter_upwards [ae_restrict_of_ae hw_bdd] with x hwx
    rw [abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (smoothCutoff_le_one R x)).trans hwx
  have hφ_d : ∀ x, deriv φ x = ∑ k : Fin N, c k * deriv (sineBasis L k) x := fun x ↦
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ ↦
      (((contDiff_sineBasis L k).differentiable (by simp) x).hasDerivAt).const_mul (c k)).deriv
  have haS_int_g : IntervalIntegrable (fun x ↦ a x * S x * g x) volume (-L) L :=
    intervalIntegrable_a_mul_S_mul Mw hL_le hε hA hS_cont ha_meas ha_lo ha_hi hg_meas hg_bdd
  have haS_int_proj :
      IntervalIntegrable (fun x ↦ a x * S x * sineProj L N g x) volume (-L) L := by
    obtain ⟨BP, _, hBP⟩ := continuous_abs_le_on_Ioc (contDiff_sineProj L N g).continuous L
    exact intervalIntegrable_a_mul_S_mul BP hL_le hε hA hS_cont ha_meas ha_lo ha_hi
      (contDiff_sineProj L N g).continuous.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hBP x hx)
  have h_sum_dc : ∑ j : Fin N, dc j * ∫ x in (-L)..L, g x * sineBasis L j x =
      (∫ x in (-L)..L, a x * S x * (sineProj L N g x - g x)) +
        ∫ x in (-L)..L, a x * S x * g x := by
    have ha_int_i : ∀ k j : Fin N,
        IntervalIntegrable (fun x ↦ a x * sineBasis L k x * sineBasis L j x) volume (-L) L :=
      fun k j ↦ intervalIntegrable_a_sineBasis_mul hL_le hε hA ha_meas ha_lo ha_hi k j
    have h_lhs_eq : ∑ j : Fin N, dc j * ∫ x in (-L)..L, g x * sineBasis L j x =
        ∫ x in (-L)..L, a x * S x * sineProj L N g x := by
      simp_rw [hdc_eq]
      have hfn : (fun x ↦ a x * S x * sineProj L N g x) =
          fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
            ((sineFreq L k) ^ 2 * c k * ∫ y in (-L)..L, g y * sineBasis L j y) *
              (a x * sineBasis L k x * sineBasis L j x) := by
        ext x
        rw [sineProj_apply, ← Fin.sum_univ_eq_sum_range
          (fun j : ℕ ↦ (∫ y in (-L)..L, g y * sineBasis L j y) * sineBasis L j x) N]
        simp only [S, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
          (fun x ↦ ∑ k : Fin N,
            ((sineFreq L k) ^ 2 * c k * ∫ y in (-L)..L, g y * sineBasis L j y) *
              (a x * sineBasis L k x * sineBasis L j x)) volume (-L) L := fun j _ ↦
        (intervalIntegral_finset_sum (f := fun (k : Fin N) x ↦
          ((sineFreq L k) ^ 2 * c k * ∫ y in (-L)..L, g y * sineBasis L j y) *
            (a x * sineBasis L k x * sineBasis L j x))
          fun k _ ↦ (ha_int_i k j).const_mul _).1
      rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, (intervalIntegral_finset_sum (f := fun (k : Fin N) x ↦
        ((sineFreq L k) ^ 2 * c k * ∫ y in (-L)..L, g y * sineBasis L j y) *
          (a x * sineBasis L k x * sineBasis L j x))
        fun k _ ↦ (ha_int_i k j).const_mul _).2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; ring
    rw [h_lhs_eq, show (∫ x in (-L)..L, a x * S x * (sineProj L N g x - g x)) =
        (∫ x in (-L)..L, a x * S x * sineProj L N g x) - ∫ x in (-L)..L, a x * S x * g x from by
      rw [← intervalIntegral.integral_sub haS_int_proj haS_int_g]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring]
    ring
  have h_sum_q : ∑ k : Fin N, c k * ∫ x in (-L)..L, q x *
        deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x =
      -(∫ x in (-L)..L, smoothCutoff R x * q x * S x) +
        ((∫ x in (-L)..L, 2 * 1 * q x * deriv (smoothCutoff R) x * deriv φ x) +
          ∫ x in (-L)..L, 1 * q x * deriv (deriv (smoothCutoff R)) x * φ x) := by
    have hi_k : ∀ k ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
        (fun x ↦ c k * (q x * deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x))
        volume (-L) L := fun k _ ↦ by
      have hcd_k := (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty
        ((contDiff_smoothCutoff R).mul (contDiff_sineBasis L k)))).continuous
      obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc hcd_k L
      refine intervalIntegrable_of_ae_abs_le hL_le (C := |c k| * (Mq * Ck))
        (aestronglyMeasurable_const.mul
          (hq_meas.restrict.mul hcd_k.aestronglyMeasurable.restrict)) ?_
      filter_upwards [ae_restrict_of_ae hq_bdd, ae_restrict_mem measurableSet_Ioc] with x hqx hx
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hqx (hCk x hx) (abs_nonneg _) hMq0)
        (abs_nonneg _)
    have h_dd_k : ∀ k : Fin N, ∀ x,
        deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x =
          smoothCutoff R x * (-(sineFreq L k) ^ 2 * sineBasis L k x) +
            2 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x +
            deriv (deriv (smoothCutoff R)) x * sineBasis L k x := fun k x ↦ by
      have h1 : deriv (fun y ↦ smoothCutoff R y * sineBasis L k y) = fun y ↦
          deriv (smoothCutoff R) y * sineBasis L k y +
            smoothCutoff R y * deriv (sineBasis L k) y := funext fun y ↦
        (((contDiff_smoothCutoff R).differentiable (by simp) y).hasDerivAt.mul
          ((contDiff_sineBasis L k).differentiable (by simp) y).hasDerivAt).deriv
      rw [h1]
      have ha : HasDerivAt (fun y ↦ deriv (smoothCutoff R) y * sineBasis L k y)
          (deriv (deriv (smoothCutoff R)) x * sineBasis L k x +
            deriv (smoothCutoff R) x * deriv (sineBasis L k) x) x :=
        ((contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)).differentiable
          (by simp) x).hasDerivAt.mul
          ((contDiff_sineBasis L k).differentiable (by simp) x).hasDerivAt
      have hb : HasDerivAt (fun y ↦ smoothCutoff R y * deriv (sineBasis L k) y)
          (deriv (smoothCutoff R) x * deriv (sineBasis L k) x +
            smoothCutoff R x * (-(sineFreq L k) ^ 2 * sineBasis L k x)) x :=
        ((contDiff_smoothCutoff R).differentiable (by simp) x).hasDerivAt.mul
          (hasDerivAt_deriv_sineBasis L k x)
      exact (ha.add hb).deriv.trans (by ring)
    have hi_1 : IntervalIntegrable (fun x ↦ -(smoothCutoff R x * q x * S x)) volume (-L) L :=
      (intervalIntegrable_cutoff_mul_S Mq hL_le hS_cont hq_meas.restrict
        (ae_restrict_of_ae hq_bdd)).neg
    have hcd_dφ : Continuous (deriv φ) := by
      rw [funext hφ_d]
      exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul
        (contDiff_deriv_of_contDiff_infty (contDiff_sineBasis L k)).continuous
    have hcd_φ : Continuous φ :=
      continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_sineBasis L k)
    have hi_2 : IntervalIntegrable
        (fun x ↦ 2 * 1 * q x * deriv (smoothCutoff R) x * deriv φ x) volume (-L) L := by
      have hcd := (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)).continuous.mul hcd_dφ
      obtain ⟨Bc, _, hBc⟩ := continuous_abs_le_on_Ioc hcd L
      refine intervalIntegrable_of_ae_abs_le hL_le (C := 2 * Mq * Bc)
        (((hq_meas.restrict.const_mul (2 * 1)).mul
          (contDiff_deriv_of_contDiff_infty
            (contDiff_smoothCutoff R)).continuous.aestronglyMeasurable.restrict).mul
          hcd_dφ.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_of_ae hq_bdd, ae_restrict_mem measurableSet_Ioc] with x hqx hx
      rw [show 2 * 1 * q x * deriv (smoothCutoff R) x * deriv φ x =
          2 * q x * (deriv (smoothCutoff R) x * deriv φ x) by ring, abs_mul, abs_mul,
        abs_of_pos zero_lt_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hqx zero_le_two) (hBc x hx) (abs_nonneg _)
        (by positivity)
    have hi_3 : IntervalIntegrable
        (fun x ↦ 1 * q x * deriv (deriv (smoothCutoff R)) x * φ x) volume (-L) L := by
      have hcd := (contDiff_deriv_of_contDiff_infty
        (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R))).continuous.mul hcd_φ
      obtain ⟨Bc, _, hBc⟩ := continuous_abs_le_on_Ioc hcd L
      refine intervalIntegrable_of_ae_abs_le hL_le (C := Mq * Bc)
        (((hq_meas.restrict.const_mul 1).mul
          (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty
            (contDiff_smoothCutoff R))).continuous.aestronglyMeasurable.restrict).mul
          hcd_φ.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_of_ae hq_bdd, ae_restrict_mem measurableSet_Ioc] with x hqx hx
      rw [one_mul, mul_assoc (q x), abs_mul]
      exact mul_le_mul hqx (hBc x hx) (abs_nonneg _) hMq0
    have hfn_sum : (fun x ↦ ∑ k : Fin N, c k * (q x *
          deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x)) =
        fun x ↦ -(smoothCutoff R x * q x * S x) +
          (2 * 1 * q x * deriv (smoothCutoff R) x * deriv φ x +
            1 * q x * deriv (deriv (smoothCutoff R)) x * φ x) := by
      ext x
      simp only [h_dd_k, hφ_d x, φ, S, Finset.mul_sum, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_neg_distrib, add_assoc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      · congr 1 <;> (refine Finset.sum_congr rfl fun k _ ↦ ?_; ring)
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← (intervalIntegral_finset_sum hi_k).2, hfn_sum,
      intervalIntegral.integral_add hi_1 (hi_2.add hi_3), intervalIntegral.integral_neg,
      intervalIntegral.integral_add hi_2 hi_3]
  have h_diff_int : (∫ x in (-L)..L, a x * S x * g x) -
      (∫ x in (-L)..L, smoothCutoff R x * q x * S x) =
      (∫ x in (-L)..L, smoothCutoff R x * a x * (w x - w_node x) * S x) +
        (∫ x in (-L)..L, smoothCutoff R x * (a x * w_node x - q_node x) * S x) +
        ∫ x in (-L)..L, smoothCutoff R x * (q_node x - q x) * S x := by
    have hi_B2 : IntervalIntegrable
        (fun x ↦ smoothCutoff R x * a x * (w x - w_node x) * S x) volume (-L) L := by
      have hfn : (fun x ↦ smoothCutoff R x * a x * (w x - w_node x) * S x) =
          fun x ↦ smoothCutoff R x * (a x * (w x - w_node x)) * S x := funext fun _ ↦ by ring
      rw [hfn]
      exact intervalIntegrable_cutoff_mul_S (A * (Mw + Mw)) hL_le hS_cont
        (ha_meas.mul (hw_int.sub hw_node_int).aestronglyMeasurable.restrict) (by
          filter_upwards [ha_lo, ha_hi, ae_restrict_of_ae hw_bdd,
            ae_restrict_of_ae hw_node_bdd] with x hlo hhi hwx hwn
          rw [abs_mul, abs_of_nonneg (le_trans hε.le hlo)]
          exact mul_le_mul hhi ((abs_sub _ _).trans (add_le_add hwx hwn)) (abs_nonneg _) hA.le)
    have hi_Da : IntervalIntegrable
        (fun x ↦ smoothCutoff R x * (a x * w_node x - q_node x) * S x) volume (-L) L :=
      intervalIntegrable_cutoff_mul_S (A * Mw + Mq) hL_le hS_cont
        ((ha_meas.mul hw_node_int.aestronglyMeasurable.restrict).sub hq_node_meas.restrict) (by
          filter_upwards [ha_lo, ha_hi, ae_restrict_of_ae hw_node_bdd,
            ae_restrict_of_ae hq_node_bdd] with x hlo hhi hwn hqn
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (le_trans hε.le hlo)]
          exact add_le_add (mul_le_mul hhi hwn (abs_nonneg _) hA.le) hqn)
    have hi_B3 : IntervalIntegrable
        (fun x ↦ smoothCutoff R x * (q_node x - q x) * S x) volume (-L) L :=
      intervalIntegrable_cutoff_mul_S (Mq + Mq) hL_le hS_cont
        (hq_node_meas.restrict.sub hq_meas.restrict) (by
          filter_upwards [ae_restrict_of_ae hq_node_bdd, ae_restrict_of_ae hq_bdd] with x hq1 hq2
          exact (abs_sub _ _).trans (add_le_add hq1 hq2))
    have hi_qS : IntervalIntegrable (fun x ↦ smoothCutoff R x * q x * S x) volume (-L) L :=
      intervalIntegrable_cutoff_mul_S Mq hL_le hS_cont hq_meas.restrict
        (ae_restrict_of_ae hq_bdd)
    rw [← intervalIntegral.integral_sub haS_int_g hi_qS,
      ← intervalIntegral.integral_add hi_B2 hi_Da,
      ← intervalIntegral.integral_add (hi_B2.add hi_Da) hi_B3]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [g]; ring
  rw [h_sum_dc, h_sum_q]
  linarith [h_diff_int]

/-- Generic time-integrated Cauchy–Schwarz remainder bound for any term `F t = ∫ (√a S) v(t)`
with `∫ v(t)^2 ≤ V` uniformly on `(0, T)`. -/
theorem holmgren_step_rem_bound {L T ε Eθ V η : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hε : 0 < ε) (hV : 0 ≤ V) {K : ℕ} {a_step : ℕ → ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (ha_lo : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a_step i x)
    (haS_sq_int : ∀ s ∈ Ioo 0 T,
      IntervalIntegrable (fun x ↦ a_step (stepIdx T K s) x * S x s ^ 2) volume (-L) L)
    (haS_ii : IntervalIntegrable
      (fun s ↦ ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2) volume 0 T)
    (haS_nonneg : ∀ s ∈ Ioo 0 T, 0 ≤ ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2)
    (hS_energy : ∫ s in (0 : ℝ)..T, ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2 ≤ Eθ / 2)
    {F : ℝ → ℝ} (hF_ii : IntervalIntegrable F volume 0 T) {v : ℝ → ℝ → ℝ}
    (hv_sq : ∀ t ∈ Ioo 0 T, IntervalIntegrable (fun x ↦ v t x ^ 2) volume (-L) L)
    (hfg : ∀ t ∈ Ioo 0 T,
      IntervalIntegrable (fun x ↦ (Real.sqrt (a_step (stepIdx T K t) x) * S x t) * v t x)
        volume (-L) L)
    (hF_eq : ∀ t ∈ Ioo 0 T,
      F t = ∫ x in (-L)..L, (Real.sqrt (a_step (stepIdx T K t) x) * S x t) * v t x)
    (hv_bd : ∀ t ∈ Ioo 0 T, ∫ x in (-L)..L, v t x ^ 2 ≤ V)
    (h_lt : Real.sqrt (Eθ / 2) * Real.sqrt (T * V) < η / 8) :
    |∫ t in (0 : ℝ)..T, F t| < η / 8 := by
  have hpt : ∀ t ∈ Ioo 0 T, |F t| ≤
      Real.sqrt (∫ x in (-L)..L, a_step (stepIdx T K t) x * S x t ^ 2) * Real.sqrt V :=
    fun t ht ↦ by
      rw [hF_eq t ht]
      exact abs_integral_sqrt_a_S_mul_le (by linarith) hε (ha_lo _) (haS_sq_int t ht)
        (hv_sq t ht) (hfg t ht) (hv_bd t ht)
  have hcs_t := abs_integral_le_sqrt_mul_const hT hV hF_ii haS_ii haS_nonneg hpt
  exact hcs_t.trans_lt ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hS_energy)
    (Real.sqrt_nonneg _)).trans_lt h_lt)

/-- Time-integrated bound on the Fourier–sine projection error term `B₁` via `L²`-energy and
Cauchy–Schwarz. -/
theorem holmgren_B1_bound {L T ε A Mw Eθ η : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hε : 0 < ε) (hA : 0 < A) (hMw0 : 0 ≤ Mw) {K N : ℕ} {a_step : ℕ → ℝ → ℝ}
    {S g : ℝ → ℝ → ℝ}
    (ha_meas : ∀ i, AEStronglyMeasurable (a_step i) (volume.restrict (Ioc (-L) L)))
    (ha_lo : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a_step i x)
    (ha_hi : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-L) L), a_step i x ≤ A)
    (hg_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ g x t) volume)
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |g x t| ≤ Mw)
    (hg_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x in Icc (-L) L, |g x t - g x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0))
    (hS_cont : ∀ t, Continuous (fun x ↦ S x t))
    (haS_sq_int : ∀ s ∈ Ioo 0 T,
      IntervalIntegrable (fun x ↦ a_step (stepIdx T K s) x * S x s ^ 2) volume (-L) L)
    (haS_ii : IntervalIntegrable
      (fun s ↦ ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2) volume 0 T)
    (haS_nonneg : ∀ s ∈ Ioo 0 T, 0 ≤ ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2)
    (hS_energy : ∫ s in (0 : ℝ)..T, ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2 ≤ Eθ / 2)
    (hB1_ii : IntervalIntegrable
      (fun t ↦ ∫ x in (-L)..L,
        a_step (stepIdx T K t) x * S x t * (sineProj L N (fun y ↦ g y t) x - g x t)) volume 0 T)
    (hterm1 : Real.sqrt (Eθ / 2) * Real.sqrt (A * ∫ t in (0 : ℝ)..T, ∫ x in (-L)..L,
      (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2) < η / 8) :
    |∫ t in (0 : ℝ)..T, ∫ x in (-L)..L,
        a_step (stepIdx T K t) x * S x t * (sineProj L N (fun y ↦ g y t) x - g x t)| < η / 8 := by
  let B₁ : ℝ → ℝ := fun t ↦
    ∫ x in (-L)..L, a_step (stepIdx T K t) x * S x t * (sineProj L N (fun y ↦ g y t) x - g x t)
  have hV_ii : IntervalIntegrable
      (fun t ↦ A * ∫ x in (-L)..L, (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2) volume 0 T := by
    have hg_sq_cont : ContinuousOn (fun t ↦ ∫ x in (-L)..L, (g x t) ^ 2) (Icc 0 T) :=
      continuousOn_intervalIntegral_sq hL hMw0 hg_meas hg_bdd hg_cont
    have hgk_cont : ∀ k : ℕ,
        ContinuousOn (fun t ↦ ∫ x in (-L)..L, g x t * sineBasis L k x) (Icc 0 T) := fun k ↦ by
      obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
      exact (continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL (B := Ck)
        (continuous_sineBasis L k).aestronglyMeasurable.restrict
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hCk x hx)
        (fun t ht ↦ (integrableOn_const (C := Mw) (hs := measure_Ioc_lt_top.ne)).mono'
          (hg_meas t ht).restrict (ae_restrict_of_ae ((hg_bdd t ht).mono fun x hx ↦ by
            simpa [Real.norm_eq_abs] using hx))) hg_cont).congr
        fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    have hsub_cont : ContinuousOn
        (fun t ↦ A * ∫ x in (-L)..L, (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2) (Icc 0 T) :=
      ((continuousOn_const (c := A)).mul (hg_sq_cont.sub (continuousOn_finsetSum
        (Finset.range N) fun k _ ↦ (hgk_cont k).pow 2))).congr fun t ht ↦ by
        have hg_mem : MemLp (fun x ↦ g x t) 2 (volume.restrict (Ioc (-L) L)) :=
          MemLp.of_bound (hg_meas t ht).restrict Mw (ae_restrict_of_ae (hg_bdd t ht))
        change A * _ = _
        rw [integral_sq_sub_sineProj hL N hg_mem]
        rfl
    exact hsub_cont.intervalIntegrable_of_Icc hT.le
  have hpt : ∀ t ∈ Ioo 0 T, |B₁ t| ≤
      Real.sqrt (∫ x in (-L)..L, a_step (stepIdx T K t) x * S x t ^ 2) *
        Real.sqrt (A * ∫ x in (-L)..L, (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2) :=
    fun t ht_oo ↦ by
      have ht := Ioo_subset_Icc_self ht_oo
      set i := stepIdx T K t
      have hP_cont : Continuous (fun x ↦ sineProj L N (fun y ↦ g y t) x) :=
        (contDiff_sineProj L N _).continuous
      obtain ⟨BP, _, hBP⟩ := continuous_abs_le_on_Ioc hP_cont L
      obtain ⟨CS, _, hCS⟩ := continuous_abs_le_on_Ioc (hS_cont t) L
      have ha_sqrt : AEStronglyMeasurable (fun x ↦ Real.sqrt (a_step i x))
          (volume.restrict (Ioc (-L) L)) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable (ha_meas i)
      have hg_diff_sq : IntervalIntegrable
          (fun x ↦ (Real.sqrt (a_step i x) * (sineProj L N (fun y ↦ g y t) x - g x t)) ^ 2)
          volume (-L) L := by
        refine intervalIntegrable_of_ae_abs_le (by linarith) (C := A * (BP + Mw) ^ 2)
          ((ha_sqrt.mul (hP_cont.aestronglyMeasurable.restrict.sub
            (hg_meas t ht).restrict)).pow 2) ?_
        filter_upwards [ha_lo i, ha_hi i, ae_restrict_of_ae (hg_bdd t ht),
          ae_restrict_mem measurableSet_Ioc] with x hlo hhi hxg hx
        rw [abs_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (le_trans hε.le hlo),
          ← sq_abs (sineProj L N (fun y ↦ g y t) x - g x t)]
        exact mul_le_mul hhi (pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hBP x hx) hxg)) 2) (sq_nonneg _) hA.le
      have hfg : IntervalIntegrable (fun x ↦ (Real.sqrt (a_step i x) * S x t) *
          (Real.sqrt (a_step i x) * (sineProj L N (fun y ↦ g y t) x - g x t))) volume (-L) L := by
        refine intervalIntegrable_of_ae_abs_le (by linarith) (C := A * CS * (BP + Mw))
          ((ha_sqrt.mul (hS_cont t).aestronglyMeasurable.restrict).mul
            (ha_sqrt.mul (hP_cont.aestronglyMeasurable.restrict.sub
              (hg_meas t ht).restrict))) ?_
        filter_upwards [ha_lo i, ha_hi i, ae_restrict_of_ae (hg_bdd t ht),
          ae_restrict_mem measurableSet_Ioc] with x hlo hhi hxg hx
        rw [show (Real.sqrt (a_step i x) * S x t) *
            (Real.sqrt (a_step i x) * (sineProj L N (fun y ↦ g y t) x - g x t)) =
            a_step i x * S x t * (sineProj L N (fun y ↦ g y t) x - g x t) from by
          rw [← mul_assoc, mul_assoc (Real.sqrt _), mul_comm (S x t), ← mul_assoc,
            Real.mul_self_sqrt (le_trans hε.le hlo)],
          abs_mul, abs_mul, abs_of_nonneg (le_trans hε.le hlo)]
        exact mul_le_mul (mul_le_mul hhi (hCS x hx) (abs_nonneg _) hA.le)
          ((abs_sub _ _).trans (add_le_add (hBP x hx) hxg)) (abs_nonneg _) (by positivity)
      have hB1_eq : B₁ t = ∫ x in (-L)..L, (Real.sqrt (a_step i x) * S x t) *
          (Real.sqrt (a_step i x) * (sineProj L N (fun y ↦ g y t) x - g x t)) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le (by linarith), ← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ha_lo i] with x hx
        have hsq := Real.mul_self_sqrt (le_trans hε.le hx)
        calc a_step i x * S x t * (sineProj L N (fun y ↦ g y t) x - g x t)
            = (Real.sqrt (a_step i x) * Real.sqrt (a_step i x)) * S x t *
                (sineProj L N (fun y ↦ g y t) x - g x t) := by rw [hsq]
          _ = (Real.sqrt (a_step i x) * S x t) *
                (Real.sqrt (a_step i x) * (sineProj L N (fun y ↦ g y t) x - g x t)) := by ring
      have hg_le : ∫ x in (-L)..L,
            (Real.sqrt (a_step i x) * (sineProj L N (fun y ↦ g y t) x - g x t)) ^ 2 ≤
          A * ∫ x in (-L)..L, (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        refine integral_mono_ae hg_diff_sq.1 ?_ ?_
        · refine (intervalIntegrable_of_ae_abs_le (by linarith) (C := A * (Mw + BP) ^ 2)
            ((((hg_meas t ht).restrict.sub
              hP_cont.aestronglyMeasurable.restrict).pow 2).const_mul A) ?_).1
          filter_upwards [ae_restrict_of_ae (hg_bdd t ht),
            ae_restrict_mem measurableSet_Ioc] with x hxg hx
          simp only [Pi.sub_apply, Pi.pow_apply]
          rw [abs_mul, abs_of_nonneg hA.le, abs_of_nonneg (sq_nonneg _), ← sq_abs (g x t - _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add hxg (hBP x hx))) 2) hA.le
        · filter_upwards [ha_lo i, ha_hi i] with x hlo hhi
          rw [mul_pow, Real.sq_sqrt (le_trans hε.le hlo), sub_sq_comm]
          exact mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
      rw [hB1_eq]
      exact abs_integral_sqrt_a_S_mul_le (by linarith) hε (ha_lo i) (haS_sq_int t ht_oo)
        hg_diff_sq hfg hg_le
  have hcs_t := abs_integral_le_sqrt_mul_sqrt hT hB1_ii haS_ii hV_ii haS_nonneg
    (fun t _ ↦ mul_nonneg hA.le
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)) hpt
  rw [intervalIntegral.integral_const_mul] at hcs_t
  exact hcs_t.trans_lt ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hS_energy)
    (Real.sqrt_nonneg _)).trans_lt hterm1)

private lemma smoothCutoff_sq_le_one (R x : ℝ) : smoothCutoff R x ^ 2 ≤ 1 := by
  rw [sq]
  exact (mul_le_of_le_one_left (smoothCutoff_nonneg R x) (smoothCutoff_le_one R x)).trans
    (smoothCutoff_le_one R x)

private lemma sqrt_half_mul_sqrt_mul_lt {Eθ T c D η : ℝ} (hEθ : 0 ≤ Eθ) (hT : 0 < T)
    (hc : 0 ≤ c) (hcD : c < D) (hη : 0 < η) :
    Real.sqrt (Eθ / 2) * Real.sqrt (T * (c * ((η / 8) ^ 2 / ((Eθ / 2 + 1) * T * D)))) <
      η / 8 := by
  have hD : 0 < D := lt_of_le_of_lt hc hcD
  have hE1 : 0 < Eθ / 2 + 1 := add_pos_of_nonneg_of_pos (div_nonneg hEθ zero_le_two) zero_lt_one
  have hden : 0 < (Eθ / 2 + 1) * T * D := mul_pos (mul_pos hE1 hT) hD
  have hlt : (Eθ / 2) * (T * (c * ((η / 8) ^ 2 / ((Eθ / 2 + 1) * T * D)))) < (η / 8) ^ 2 := by
    calc (Eθ / 2) * (T * (c * ((η / 8) ^ 2 / ((Eθ / 2 + 1) * T * D))))
        = (η / 8) ^ 2 * ((Eθ / 2 * c) / ((Eθ / 2 + 1) * D)) := by
          field_simp [hT.ne', hden.ne']
      _ < (η / 8) ^ 2 * 1 := by
          gcongr
          rw [div_lt_one (mul_pos hE1 hD)]
          exact (mul_le_mul_of_nonneg_right (by linarith) hc).trans_lt
            (mul_lt_mul_of_pos_left hcD hE1)
      _ = (η / 8) ^ 2 := mul_one _
  rw [← Real.sqrt_mul (div_nonneg hEθ zero_le_two),
    Real.sqrt_lt' (div_pos hη (by norm_num))]
  exact hlt

/-- Time-integrated bound on the `w`-step time-discretization error term `B₂` via `L²`-energy
and uniform `L¹` continuity of `w`. -/
theorem holmgren_B2_bound {R T ε A Mw Eθ D η : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hε : 0 < ε) (hA : 0 < A) (hMw0 : 0 ≤ Mw) (hEθ : 0 ≤ Eθ) (hD : 2 * A * Mw < D) (hη : 0 < η)
    {Kw K : ℕ} (hKw1 : 1 ≤ Kw) (hK1 : 1 ≤ K) (hKwK : Kw ≤ K) {nodeIdx : ℕ → ℝ}
    (hnode_mem : ∀ i, nodeIdx i ∈ Icc 0 T)
    (hstep_node : ∀ t, nodeIdx (stepIdx T K t) = stepNode T K t) {a_step : ℕ → ℝ → ℝ}
    {S w : ℝ → ℝ → ℝ}
    (ha_meas : ∀ i, AEStronglyMeasurable (a_step i) (volume.restrict (Ioc (-(2 * R)) (2 * R))))
    (ha_lo : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-(2 * R)) (2 * R)), ε ≤ a_step i x)
    (ha_hi : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-(2 * R)) (2 * R)), a_step i x ≤ A)
    (hw_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ w x t))
    (hMw : ∀ t ∈ Icc 0 T, ∀ᵐ x, |w x t| ≤ Mw)
    (hKw : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t - s| ≤ T / Kw →
      ∫ x in Icc (-(2 * R)) (2 * R), |w x t - w x s| <
        (η / 8) ^ 2 / ((Eθ / 2 + 1) * T * D))
    (hS_cont : ∀ t, Continuous (fun x ↦ S x t))
    (haS_sq_int : ∀ s ∈ Ioo 0 T,
      IntervalIntegrable (fun x ↦ a_step (stepIdx T K s) x * S x s ^ 2) volume (-(2 * R)) (2 * R))
    (haS_ii : IntervalIntegrable
      (fun s ↦ ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2) volume 0 T)
    (haS_nonneg : ∀ s ∈ Ioo 0 T,
      0 ≤ ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2)
    (hS_energy :
      ∫ s in (0 : ℝ)..T, ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2 ≤
        Eθ / 2)
    (hB2_ii : IntervalIntegrable (fun t ↦ ∫ x in (-(2 * R))..(2 * R),
      smoothCutoff R x * a_step (stepIdx T K t) x * (w x t - w x (nodeIdx (stepIdx T K t))) *
        S x t) volume 0 T) :
    |∫ t in (0 : ℝ)..T, ∫ x in (-(2 * R))..(2 * R),
      smoothCutoff R x * a_step (stepIdx T K t) x * (w x t - w x (nodeIdx (stepIdx T K t))) *
        S x t| < η / 8 := by
  set L : ℝ := 2 * R
  have hL_pos : 0 < L := by positivity
  have hL_le : -L ≤ L := by linarith
  have h2Mw0 : 0 ≤ 2 * Mw := mul_nonneg zero_le_two hMw0
  have h2AMw0 : 0 ≤ 2 * A * Mw := mul_nonneg (mul_nonneg zero_le_two hA.le) hMw0
  set δ : ℝ := (η / 8) ^ 2 / ((Eθ / 2 + 1) * T * D)
  have hD_pos : 0 < D := lt_of_le_of_lt h2AMw0 hD
  have hδ0 : 0 ≤ δ := by positivity
  let v : ℝ → ℝ → ℝ := fun t x ↦
    smoothCutoff R x * Real.sqrt (a_step (stepIdx T K t) x) *
      (w x t - w x (nodeIdx (stepIdx T K t)))
  have hv_sq : ∀ t ∈ Ioo 0 T, IntervalIntegrable (fun x ↦ v t x ^ 2) volume (-L) L := by
    intro t ht_oo
    have ht := Ioo_subset_Icc_self ht_oo
    set i := stepIdx T K t
    refine intervalIntegrable_of_ae_abs_le hL_le (C := A * (2 * Mw) ^ 2)
      ((((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable (ha_meas i))).mul ((hw_int t ht).sub
          (hw_int (nodeIdx i) (hnode_mem i))).aestronglyMeasurable.restrict).pow 2) ?_
    filter_upwards [ha_lo i, ha_hi i, ae_restrict_of_ae (hMw t ht),
      ae_restrict_of_ae (hMw (nodeIdx i) (hnode_mem i))] with x hlo hhi hwt hwi
    rw [abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (le_trans hε.le hlo)]
    have hdw : (w x t - w x (nodeIdx i)) ^ 2 ≤ (2 * Mw) ^ 2 := by
      rw [← sq_abs (w x t - w x (nodeIdx i))]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans ((add_le_add hwt hwi).trans_eq (two_mul Mw).symm)) 2
    exact mul_le_mul ((mul_le_mul (smoothCutoff_sq_le_one R x) hhi (le_trans hε.le hlo)
      zero_le_one).trans_eq (one_mul _)) hdw (sq_nonneg _) hA.le
  refine holmgren_step_rem_bound hL_pos hT hε (mul_nonneg h2AMw0 hδ0)
    ha_lo haS_sq_int haS_ii haS_nonneg hS_energy hB2_ii hv_sq ?_ ?_ ?_ ?_
  · intro t ht_oo
    have ht := Ioo_subset_Icc_self ht_oo
    set i := stepIdx T K t
    obtain ⟨CS, _, hCS⟩ := continuous_abs_le_on_Ioc (hS_cont t) L
    have ha_sqrt := Real.continuous_sqrt.comp_aestronglyMeasurable (ha_meas i)
    refine intervalIntegrable_of_ae_abs_le hL_le (C := A * (2 * Mw) * CS)
      ((ha_sqrt.mul (hS_cont t).aestronglyMeasurable.restrict).mul
        (((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul ha_sqrt).mul
          ((hw_int t ht).sub
            (hw_int (nodeIdx i) (hnode_mem i))).aestronglyMeasurable.restrict)) ?_
    filter_upwards [ha_lo i, ha_hi i, ae_restrict_of_ae (hMw t ht),
      ae_restrict_of_ae (hMw (nodeIdx i) (hnode_mem i)),
      ae_restrict_mem measurableSet_Ioc] with x hlo hhi hwt hwi hx
    rw [show (Real.sqrt (a_step i x) * S x t) * v t x =
        smoothCutoff R x * a_step i x * (w x t - w x (nodeIdx i)) * S x t from by
      rw [show v t x = smoothCutoff R x * Real.sqrt (a_step i x) * (w x t - w x (nodeIdx i))
        from rfl]
      calc (Real.sqrt (a_step i x) * S x t) *
            (smoothCutoff R x * Real.sqrt (a_step i x) * (w x t - w x (nodeIdx i)))
          = smoothCutoff R x * (Real.sqrt (a_step i x) * Real.sqrt (a_step i x)) *
              (w x t - w x (nodeIdx i)) * S x t := by ring
        _ = smoothCutoff R x * a_step i x * (w x t - w x (nodeIdx i)) * S x t := by
              rw [Real.mul_self_sqrt (le_trans hε.le hlo)],
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x),
      abs_of_nonneg (le_trans hε.le hlo)]
    exact mul_le_mul (mul_le_mul ((mul_le_mul (smoothCutoff_le_one R x) hhi
      (le_trans hε.le hlo) zero_le_one).trans_eq (one_mul _))
      ((abs_sub _ _).trans ((add_le_add hwt hwi).trans_eq (two_mul Mw).symm))
      (abs_nonneg _) hA.le) (hCS x hx) (abs_nonneg _) (mul_nonneg hA.le h2Mw0)
  · intro t _
    set i := stepIdx T K t
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hL_le, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ha_lo i] with x hx
    rw [show v t x = smoothCutoff R x * Real.sqrt (a_step i x) * (w x t - w x (nodeIdx i))
      from rfl]
    have hsq := Real.mul_self_sqrt (le_trans hε.le hx)
    calc smoothCutoff R x * a_step i x * (w x t - w x (nodeIdx i)) * S x t
        = smoothCutoff R x * (Real.sqrt (a_step i x) * Real.sqrt (a_step i x)) *
            (w x t - w x (nodeIdx i)) * S x t := by rw [hsq]
      _ = (Real.sqrt (a_step i x) * S x t) *
            (smoothCutoff R x * Real.sqrt (a_step i x) * (w x t - w x (nodeIdx i))) := by ring
  · intro t ht_oo
    have ht := Ioo_subset_Icc_self ht_oo
    set i := stepIdx T K t
    have h_dist : |t - nodeIdx i| ≤ T / Kw := by
      have hle := (hstep_node t).symm ▸ stepNode_dist_le hT hK1 ⟨ht_oo.1.le, ht_oo.2⟩
      exact hle.trans (div_le_div_of_nonneg_left hT.le (by exact_mod_cast hKw1)
        (by exact_mod_cast hKwK))
    have h1 : ∫ x in (-L)..L, v t x ^ 2 ≤
        2 * A * Mw * ∫ x in Icc (-L) L, |w x t - w x (nodeIdx i)| := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hL_le,
        ← MeasureTheory.integral_const_mul]
      refine integral_mono_ae (hv_sq t ht_oo).1
        (((hw_int t ht).sub (hw_int (nodeIdx i) (hnode_mem i))).abs.integrableOn.const_mul _) ?_
      filter_upwards [ha_lo i, ha_hi i, ae_restrict_of_ae (hMw t ht),
        ae_restrict_of_ae (hMw (nodeIdx i) (hnode_mem i))] with x hlo hhi hwt hwi
      rw [show v t x = smoothCutoff R x * Real.sqrt (a_step i x) * (w x t - w x (nodeIdx i))
        from rfl]
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_trans hε.le hlo),
        ← sq_abs (w x t - w x (nodeIdx i)), sq (|w x t - w x (nodeIdx i)|)]
      have hdw : |w x t - w x (nodeIdx i)| ≤ 2 * Mw :=
        (abs_sub _ _).trans ((add_le_add hwt hwi).trans_eq (two_mul Mw).symm)
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul ((mul_le_mul (smoothCutoff_sq_le_one R x) hhi (le_trans hε.le hlo)
          zero_le_one).trans_eq (one_mul _)) hdw (abs_nonneg _) hA.le)
        (abs_nonneg (w x t - w x (nodeIdx i)))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hKw (nodeIdx i) (hnode_mem i) t ht h_dist).le h2AMw0)
  · exact sqrt_half_mul_sqrt_mul_lt hEθ hT h2AMw0 hD hη

/-- Time-integrated bound on the diffusivity regularization error term `D_a` via
`sq_sub_mul_div_regDiffusivityPoint_le` and `L²`-energy. -/
theorem holmgren_Da_bound {R T ε A Mw Mq Eθ η : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hε : 0 < ε) (hε_le1 : ε ≤ 1) (hA : 0 < A) (hMw0 : 0 ≤ Mw) (hMq0 : 0 ≤ Mq) (hEθ : 0 ≤ Eθ)
    (hη : 0 < η) {K : ℕ} {nodeIdx : ℕ → ℝ} (hnode_mem : ∀ i, nodeIdx i ∈ Icc 0 T)
    {a_step : ℕ → ℝ → ℝ} {S w q : ℝ → ℝ → ℝ}
    (ha_meas : ∀ i, AEStronglyMeasurable (a_step i) (volume.restrict (Ioc (-(2 * R)) (2 * R))))
    (ha_lo : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-(2 * R)) (2 * R)), ε ≤ a_step i x)
    (ha_hi : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-(2 * R)) (2 * R)), a_step i x ≤ A)
    (hw_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ w x t))
    (hMw : ∀ t ∈ Icc 0 T, ∀ᵐ x, |w x t| ≤ Mw)
    (hq_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ q x t) volume)
    (hMq : ∀ t ∈ Icc 0 T, ∀ᵐ x, |q x t| ≤ Mq)
    (hmon : ∀ x t, 0 ≤ w x t * q x t) (hzero : ∀ x t, w x t = 0 → q x t = 0)
    (ha_eq : ∀ i x, a_step i x = regDiffusivityPoint (w x (nodeIdx i)) (q x (nodeIdx i)) ε)
    (hS_cont : ∀ t, Continuous (fun x ↦ S x t))
    (haS_sq_int : ∀ s ∈ Ioo 0 T,
      IntervalIntegrable (fun x ↦ a_step (stepIdx T K s) x * S x s ^ 2) volume (-(2 * R)) (2 * R))
    (haS_ii : IntervalIntegrable
      (fun s ↦ ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2) volume 0 T)
    (haS_nonneg : ∀ s ∈ Ioo 0 T,
      0 ≤ ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2)
    (hS_energy :
      ∫ s in (0 : ℝ)..T, ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2 ≤
        Eθ / 2)
    (hε_small : Eθ / 2 * (T * (2 * ε * (2 * (2 * R)) * (Mw ^ 2 + Mq ^ 2))) < (η / 8) ^ 2)
    (hDa_ii : IntervalIntegrable (fun t ↦ ∫ x in (-(2 * R))..(2 * R),
      smoothCutoff R x * (a_step (stepIdx T K t) x * w x (nodeIdx (stepIdx T K t)) -
        q x (nodeIdx (stepIdx T K t))) * S x t) volume 0 T) :
    |∫ t in (0 : ℝ)..T, ∫ x in (-(2 * R))..(2 * R),
      smoothCutoff R x * (a_step (stepIdx T K t) x * w x (nodeIdx (stepIdx T K t)) -
        q x (nodeIdx (stepIdx T K t))) * S x t| < η / 8 := by
  set L : ℝ := 2 * R
  have hL_pos : 0 < L := by positivity
  have hL_le : -L ≤ L := by linarith
  let v : ℝ → ℝ → ℝ := fun t x ↦ smoothCutoff R x *
    (a_step (stepIdx T K t) x * w x (nodeIdx (stepIdx T K t)) -
      q x (nodeIdx (stepIdx T K t))) / Real.sqrt (a_step (stepIdx T K t) x)
  have hv_meas : ∀ t, AEStronglyMeasurable (v t) (volume.restrict (Ioc (-L) L)) := fun t ↦
    (((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
      (((ha_meas (stepIdx T K t)).mul
        (hw_int _ (hnode_mem _)).aestronglyMeasurable.restrict).sub
        (hq_meas _ (hnode_mem _)).restrict)).mul
      ((Real.continuous_sqrt.comp_aestronglyMeasurable
        (ha_meas (stepIdx T K t))).aemeasurable.inv.aestronglyMeasurable))
  have hv2_ae : ∀ t x, ε ≤ a_step (stepIdx T K t) x →
      |w x (nodeIdx (stepIdx T K t))| ≤ Mw → |q x (nodeIdx (stepIdx T K t))| ≤ Mq →
      v t x ^ 2 ≤ 2 * ε * (Mw ^ 2 + Mq ^ 2) := fun t x hlo hwx hqx ↦ by
    set i := stepIdx T K t
    rw [div_pow, Real.sq_sqrt (le_trans hε.le hlo), mul_pow]
    have hsq_le : (q x (nodeIdx i) - a_step i x * w x (nodeIdx i)) ^ 2 / a_step i x ≤
        2 * ε * (w x (nodeIdx i) ^ 2 + q x (nodeIdx i) ^ 2) := by
      rw [ha_eq i x]
      exact sq_sub_mul_div_regDiffusivityPoint_le hε hε_le1 (hmon x (nodeIdx i))
        (hzero x (nodeIdx i))
    have hwq_le : w x (nodeIdx i) ^ 2 + q x (nodeIdx i) ^ 2 ≤ Mw ^ 2 + Mq ^ 2 := by
      rw [← sq_abs (w x (nodeIdx i)), ← sq_abs (q x (nodeIdx i))]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hwx 2)
        (pow_le_pow_left₀ (abs_nonneg _) hqx 2)
    calc smoothCutoff R x ^ 2 * (a_step i x * w x (nodeIdx i) - q x (nodeIdx i)) ^ 2 / a_step i x
        ≤ 1 * (q x (nodeIdx i) - a_step i x * w x (nodeIdx i)) ^ 2 / a_step i x := by
          have h1 := mul_le_mul_of_nonneg_right (smoothCutoff_sq_le_one R x)
            (sq_nonneg (a_step i x * w x (nodeIdx i) - q x (nodeIdx i)))
          conv_rhs at h1 => rw [sub_sq_comm]
          exact div_le_div_of_nonneg_right h1 (le_trans hε.le hlo)
      _ ≤ 2 * ε * (w x (nodeIdx i) ^ 2 + q x (nodeIdx i) ^ 2) := by rwa [one_mul]
      _ ≤ 2 * ε * (Mw ^ 2 + Mq ^ 2) :=
          mul_le_mul_of_nonneg_left hwq_le (mul_nonneg zero_le_two hε.le)
  have hv_sq : ∀ t ∈ Ioo 0 T, IntervalIntegrable (fun x ↦ v t x ^ 2) volume (-L) L := by
    intro t _
    refine intervalIntegrable_of_ae_abs_le hL_le (C := 2 * ε * (Mw ^ 2 + Mq ^ 2))
      ((hv_meas t).pow 2) ?_
    filter_upwards [ha_lo _, ae_restrict_of_ae (hMw _ (hnode_mem _)),
      ae_restrict_of_ae (hMq _ (hnode_mem _))] with x hlo hwx hqx
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hv2_ae t x hlo hwx hqx
  have hV_da : 0 ≤ 2 * ε * (2 * L) * (Mw ^ 2 + Mq ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hε.le) (mul_nonneg zero_le_two hL_pos.le))
      (add_nonneg (pow_nonneg hMw0 2) (pow_nonneg hMq0 2))
  refine holmgren_step_rem_bound hL_pos hT hε hV_da
    ha_lo haS_sq_int haS_ii haS_nonneg hS_energy hDa_ii hv_sq ?_ ?_ ?_ ?_
  · intro t _
    set i := stepIdx T K t
    obtain ⟨CS, _, hCS⟩ := continuous_abs_le_on_Ioc (hS_cont t) L
    refine intervalIntegrable_of_ae_abs_le hL_le (C := (A * Mw + Mq) * CS)
      (((Real.continuous_sqrt.comp_aestronglyMeasurable (ha_meas i)).mul
        (hS_cont t).aestronglyMeasurable.restrict).mul (hv_meas t)) ?_
    filter_upwards [ha_lo i, ha_hi i, ae_restrict_of_ae (hMw _ (hnode_mem i)),
      ae_restrict_of_ae (hMq _ (hnode_mem i)),
      ae_restrict_mem measurableSet_Ioc] with x hlo hhi hwx hqx hx
    have ha_pos : 0 < Real.sqrt (a_step i x) := Real.sqrt_pos.2 (lt_of_lt_of_le hε hlo)
    have heq_p : (Real.sqrt (a_step i x) * S x t) * v t x =
        smoothCutoff R x * (a_step i x * w x (nodeIdx i) - q x (nodeIdx i)) * S x t := by
      rw [show v t x = smoothCutoff R x *
        (a_step i x * w x (nodeIdx i) - q x (nodeIdx i)) / Real.sqrt (a_step i x) from rfl]
      field_simp [ha_pos.ne']
    rw [heq_p, abs_mul, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
    have ha_abs : |a_step i x| ≤ A := by rwa [abs_of_nonneg (le_trans hε.le hlo)]
    have h1 : |a_step i x * w x (nodeIdx i) - q x (nodeIdx i)| ≤ A * Mw + Mq :=
      (abs_sub _ _).trans (by
        rw [abs_mul]; exact add_le_add (mul_le_mul ha_abs hwx (abs_nonneg _) hA.le) hqx)
    exact mul_le_mul ((mul_le_mul (smoothCutoff_le_one R x) h1 (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)) (hCS x hx) (abs_nonneg _)
      (add_nonneg (mul_nonneg hA.le hMw0) hMq0)
  · intro t _
    set i := stepIdx T K t
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hL_le, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ha_lo i] with x hx
    have ha_pos : 0 < Real.sqrt (a_step i x) := Real.sqrt_pos.2 (lt_of_lt_of_le hε hx)
    rw [show v t x = smoothCutoff R x *
      (a_step i x * w x (nodeIdx i) - q x (nodeIdx i)) / Real.sqrt (a_step i x) from rfl]
    field_simp [ha_pos.ne']
  · intro t ht_oo
    set i := stepIdx T K t
    have h1 : ∫ x in (-L)..L, v t x ^ 2 ≤ ∫ _x in (-L)..L, 2 * ε * (Mw ^ 2 + Mq ^ 2) := by
      rw [intervalIntegral.integral_of_le hL_le, intervalIntegral.integral_of_le hL_le]
      refine integral_mono_ae (hv_sq t ht_oo).1 intervalIntegrable_const.1 ?_
      filter_upwards [ha_lo i, ae_restrict_of_ae (hMw _ (hnode_mem i)),
        ae_restrict_of_ae (hMq _ (hnode_mem i))] with x hlo hwx hqx
      exact hv2_ae t x hlo hwx hqx
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, show L - -L = 2 * L by ring]; ring
  · rw [← Real.sqrt_mul (div_nonneg hEθ zero_le_two), Real.sqrt_lt' (div_pos hη (by norm_num))]
    exact hε_small

/-- Time-integrated bound on the `q`-step time-discretization error term `B₃` via `L²`-energy
and uniform `L¹` continuity of `q`. -/
theorem holmgren_B3_bound {R T ε Mq Eθ D η : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hε : 0 < ε) (hMq0 : 0 ≤ Mq) (hEθ : 0 ≤ Eθ) (hD : 2 * Mq / ε < D) (hη : 0 < η)
    {Kq K : ℕ} (hKq1 : 1 ≤ Kq) (hK1 : 1 ≤ K) (hKqK : Kq ≤ K) {nodeIdx : ℕ → ℝ}
    (hnode_mem : ∀ i, nodeIdx i ∈ Icc 0 T)
    (hstep_node : ∀ t, nodeIdx (stepIdx T K t) = stepNode T K t) {a_step : ℕ → ℝ → ℝ}
    {S q : ℝ → ℝ → ℝ}
    (ha_meas : ∀ i, AEStronglyMeasurable (a_step i) (volume.restrict (Ioc (-(2 * R)) (2 * R))))
    (ha_lo : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-(2 * R)) (2 * R)), ε ≤ a_step i x)
    (hq_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ q x t) volume)
    (hMq : ∀ t ∈ Icc 0 T, ∀ᵐ x, |q x t| ≤ Mq)
    (hKq : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t - s| ≤ T / Kq →
      ∫ x in Icc (-(2 * R)) (2 * R), |q x t - q x s| <
        (η / 8) ^ 2 / ((Eθ / 2 + 1) * T * D))
    (hS_cont : ∀ t, Continuous (fun x ↦ S x t))
    (haS_sq_int : ∀ s ∈ Ioo 0 T,
      IntervalIntegrable (fun x ↦ a_step (stepIdx T K s) x * S x s ^ 2) volume (-(2 * R)) (2 * R))
    (haS_ii : IntervalIntegrable
      (fun s ↦ ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2) volume 0 T)
    (haS_nonneg : ∀ s ∈ Ioo 0 T,
      0 ≤ ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2)
    (hS_energy :
      ∫ s in (0 : ℝ)..T, ∫ x in (-(2 * R))..(2 * R), a_step (stepIdx T K s) x * S x s ^ 2 ≤
        Eθ / 2)
    (hB3_ii : IntervalIntegrable (fun t ↦ ∫ x in (-(2 * R))..(2 * R),
      smoothCutoff R x * (q x (nodeIdx (stepIdx T K t)) - q x t) * S x t) volume 0 T) :
    |∫ t in (0 : ℝ)..T, ∫ x in (-(2 * R))..(2 * R),
      smoothCutoff R x * (q x (nodeIdx (stepIdx T K t)) - q x t) * S x t| < η / 8 := by
  set L : ℝ := 2 * R
  have hL_pos : 0 < L := by positivity
  have hL_le : -L ≤ L := by linarith
  have h2Mq0 : 0 ≤ 2 * Mq := mul_nonneg zero_le_two hMq0
  have h2Mqε0 : 0 ≤ 2 * Mq / ε := div_nonneg h2Mq0 hε.le
  set δ : ℝ := (η / 8) ^ 2 / ((Eθ / 2 + 1) * T * D)
  have hD_pos : 0 < D := lt_of_le_of_lt h2Mqε0 hD
  have hδ0 : 0 ≤ δ := by positivity
  let v : ℝ → ℝ → ℝ := fun t x ↦
    smoothCutoff R x * (q x (nodeIdx (stepIdx T K t)) - q x t) /
      Real.sqrt (a_step (stepIdx T K t) x)
  have hv_meas : ∀ t ∈ Ioo 0 T,
      AEStronglyMeasurable (v t) (volume.restrict (Ioc (-L) L)) := fun t ht_oo ↦
    (((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
      ((hq_meas _ (hnode_mem _)).restrict.sub
        (hq_meas t (Ioo_subset_Icc_self ht_oo)).restrict)).mul
      ((Real.continuous_sqrt.comp_aestronglyMeasurable
        (ha_meas (stepIdx T K t))).aemeasurable.inv.aestronglyMeasurable))
  have hv_sq : ∀ t ∈ Ioo 0 T, IntervalIntegrable (fun x ↦ v t x ^ 2) volume (-L) L := by
    intro t ht_oo
    have ht := Ioo_subset_Icc_self ht_oo
    set i := stepIdx T K t
    refine intervalIntegrable_of_ae_abs_le hL_le (C := (2 * Mq) ^ 2 / ε)
      ((hv_meas t ht_oo).pow 2) ?_
    filter_upwards [ha_lo i, ae_restrict_of_ae (hMq (nodeIdx i) (hnode_mem i)),
      ae_restrict_of_ae (hMq t ht)] with x hlo hq1 hq2
    rw [abs_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt (le_trans hε.le hlo), mul_pow]
    have hdq : (q x (nodeIdx i) - q x t) ^ 2 ≤ (2 * Mq) ^ 2 := by
      rw [← sq_abs (q x (nodeIdx i) - q x t)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans ((add_le_add hq1 hq2).trans_eq (two_mul Mq).symm)) 2
    exact (div_le_div_of_nonneg_right
      ((mul_le_mul (smoothCutoff_sq_le_one R x) hdq (sq_nonneg _) zero_le_one).trans_eq
        (one_mul _)) (le_trans hε.le hlo)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hε hlo)
  refine holmgren_step_rem_bound hL_pos hT hε (mul_nonneg h2Mqε0 hδ0)
    ha_lo haS_sq_int haS_ii haS_nonneg hS_energy hB3_ii hv_sq ?_ ?_ ?_ ?_
  · intro t ht_oo
    have ht := Ioo_subset_Icc_self ht_oo
    set i := stepIdx T K t
    obtain ⟨CS, _, hCS⟩ := continuous_abs_le_on_Ioc (hS_cont t) L
    refine intervalIntegrable_of_ae_abs_le hL_le (C := 2 * Mq * CS)
      (((Real.continuous_sqrt.comp_aestronglyMeasurable (ha_meas i)).mul
        (hS_cont t).aestronglyMeasurable.restrict).mul (hv_meas t ht_oo)) ?_
    filter_upwards [ha_lo i, ae_restrict_of_ae (hMq (nodeIdx i) (hnode_mem i)),
      ae_restrict_of_ae (hMq t ht), ae_restrict_mem measurableSet_Ioc] with x hlo hq1 hq2 hx
    have ha_pos : 0 < Real.sqrt (a_step i x) := Real.sqrt_pos.2 (lt_of_lt_of_le hε hlo)
    have heq_p : (Real.sqrt (a_step i x) * S x t) * v t x =
        smoothCutoff R x * (q x (nodeIdx i) - q x t) * S x t := by
      rw [show v t x = smoothCutoff R x * (q x (nodeIdx i) - q x t) / Real.sqrt (a_step i x)
        from rfl]
      field_simp [ha_pos.ne']
    rw [heq_p, abs_mul, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
    exact mul_le_mul ((mul_le_mul (smoothCutoff_le_one R x)
      ((abs_sub _ _).trans ((add_le_add hq1 hq2).trans_eq (two_mul Mq).symm))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (hCS x hx) (abs_nonneg _) h2Mq0
  · intro t _
    set i := stepIdx T K t
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hL_le, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ha_lo i] with x hx
    have ha_pos : 0 < Real.sqrt (a_step i x) := Real.sqrt_pos.2 (lt_of_lt_of_le hε hx)
    rw [show v t x = smoothCutoff R x * (q x (nodeIdx i) - q x t) / Real.sqrt (a_step i x)
      from rfl]
    field_simp [ha_pos.ne']
  · intro t ht_oo
    have ht := Ioo_subset_Icc_self ht_oo
    set i := stepIdx T K t
    have h_dist : |t - nodeIdx i| ≤ T / Kq := by
      have hle := (hstep_node t).symm ▸ stepNode_dist_le hT hK1 ⟨ht_oo.1.le, ht_oo.2⟩
      exact hle.trans (div_le_div_of_nonneg_left hT.le (by exact_mod_cast hKq1)
        (by exact_mod_cast hKqK))
    have h1 : ∫ x in (-L)..L, v t x ^ 2 ≤
        (2 * Mq / ε) * ∫ x in Icc (-L) L, |q x t - q x (nodeIdx i)| := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hL_le,
        ← MeasureTheory.integral_const_mul]
      refine integral_mono_ae (hv_sq t ht_oo).1 ?_ ?_
      · refine (intervalIntegrable_of_ae_abs_le hL_le (C := (2 * Mq / ε) * (2 * Mq))
          ((continuous_abs.comp_aestronglyMeasurable ((hq_meas t ht).restrict.sub
            (hq_meas (nodeIdx i) (hnode_mem i)).restrict)).const_mul (2 * Mq / ε)) ?_).1
        filter_upwards [ae_restrict_of_ae (hMq t ht),
          ae_restrict_of_ae (hMq (nodeIdx i) (hnode_mem i))] with x hq1 hq2
        rw [abs_mul, abs_of_nonneg h2Mqε0, abs_abs]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans ((add_le_add hq1 hq2).trans_eq (two_mul Mq).symm)) h2Mqε0
      · filter_upwards [ha_lo i, ae_restrict_of_ae (hMq (nodeIdx i) (hnode_mem i)),
          ae_restrict_of_ae (hMq t ht)] with x hlo hq1 hq2
        rw [show v t x = smoothCutoff R x * (q x (nodeIdx i) - q x t) / Real.sqrt (a_step i x)
          from rfl]
        rw [div_pow, mul_pow, Real.sq_sqrt (le_trans hε.le hlo)]
        have hdq : |q x (nodeIdx i) - q x t| ≤ 2 * Mq :=
          (abs_sub _ _).trans ((add_le_add hq1 hq2).trans_eq (two_mul Mq).symm)
        calc smoothCutoff R x ^ 2 * (q x (nodeIdx i) - q x t) ^ 2 / a_step i x
            ≤ 1 * (2 * Mq * |q x (nodeIdx i) - q x t|) / ε := by
              refine (div_le_div_of_nonneg_right (mul_le_mul (smoothCutoff_sq_le_one R x) ?_
                (sq_nonneg _) zero_le_one) (le_trans hε.le hlo)).trans
                (div_le_div_of_nonneg_left
                  (mul_nonneg zero_le_one (mul_nonneg h2Mq0 (abs_nonneg _))) hε hlo)
              rw [← sq_abs (q x (nodeIdx i) - q x t), sq]
              exact mul_le_mul_of_nonneg_right hdq (abs_nonneg _)
          _ = (2 * Mq / ε) * |q x t - q x (nodeIdx i)| := by
              rw [one_mul, abs_sub_comm]; ring
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hKq (nodeIdx i) (hnode_mem i) t ht h_dist).le h2Mqε0)
  · exact sqrt_half_mul_sqrt_mul_lt hEθ hT h2Mqε0 hD hη

end HolmgrenDuality

/-! ### 2. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `abs_integral_sqrt_a_S_mul_le`: constant `a = 1`, `S = 1`, `v = 1` on
`[-1, 1]` yields `2 ≤ √2 * √2`. -/
theorem abs_integral_sqrt_a_S_mul_le_unit_witness :
    |∫ _ in (-1 : ℝ)..1, (Real.sqrt 1 * 1) * 1| ≤
      Real.sqrt (∫ _ in (-1 : ℝ)..1, (1 : ℝ) * 1 ^ 2) * Real.sqrt 2 :=
  abs_integral_sqrt_a_S_mul_le (by norm_num) zero_lt_one (Eventually.of_forall fun _ ↦ le_rfl)
    intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const
    (by simp; norm_num)

/-- Negative witness showing the lower bound `0 < ε ≤ a` is sharp for
`abs_integral_sqrt_a_S_mul_le`: with `a(x) = -1` on `[-1, 1]`, `Real.sqrt (-1) = 0` so
`∫ a S^2 = -2 < 0` and the RHS `√(-2) * √2 = 0` does not bound any positive pairing. -/
theorem not_abs_integral_sqrt_a_S_mul_le_neg_diffusivity :
    ∃ a S v : ℝ → ℝ,
      |∫ x in (-1 : ℝ)..1, a x * S x * v x| >
        Real.sqrt (∫ x in (-1 : ℝ)..1, a x * S x ^ 2) * Real.sqrt (∫ x in (-1 : ℝ)..1, v x ^ 2) :=
  ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 1, by
    rw [show (∫ x in (-1 : ℝ)..1, (-1 : ℝ) * 1 * 1) = -2 by simp; norm_num,
      show (∫ x in (-1 : ℝ)..1, (-1 : ℝ) * 1 ^ 2) = -2 by simp; norm_num,
      Real.sqrt_eq_zero_of_nonpos (by norm_num), zero_mul, abs_neg, abs_of_pos zero_lt_two]
    exact zero_lt_two⟩

end Witnesses

end PorousMedium
