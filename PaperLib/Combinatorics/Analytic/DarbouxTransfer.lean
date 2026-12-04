module

public import PaperLib.Combinatorics.Analytic.SingularityTransfer
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Darboux's Algebraic-Singularity Coefficient Transfer Theorem

This module proves Darboux's 1878 algebraic-singularity transfer theorem for functions
holomorphic on an open neighborhood of the closed disc `closedBall 0 ρ` away from finitely many
algebraic singularities `α₁, …, α_τ` on the circle `‖s‖ = ρ` (`τ > 0`, `ρ > 0`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Boundary smoothness of singular powers (`contDiff_one_sub_exp_cpow`)**: for every `K : ℕ` and
   real exponent `p > K`, the boundary profile `θ ↦ (1 - exp (θ * I)) ^ (p : ℂ)` belongs to
   `C^K(ℝ, ℂ)`.
2. **Darboux little-$o$ coefficient transfer (`darboux_isLittleO_iteratedDeriv_div_factorial`,
   `darboux_isLittleO_coeff_complex`, `darboux_isLittleO_coeff_real`)**: subtracting a truncated
   Taylor expansion at each singularity `αᵢ` leaves a `C^K` periodic boundary function whose
   Fourier coefficients decay as `O(n ^ (-K)) = o(n ^ (Ω - 1))`, yielding
   `a n - n⁻¹ * ∑ i, g i (α i) * n ^ ω i / (Γ(ω i) * α i ^ n) = o((ρ ^ n)⁻¹ * n ^ (Ω - 1))`
   where `Ω = sup_i ω i`.
3. **Single-singularity asymptotic equivalence and joint witness
   (`isEquivalent_coeff_real_of_single_algebraicSingularity`,
   `exists_darboux_transfer_witness`)**: specialization to a single real algebraic singularity
   `α = ρ` and a concrete non-degenerate two-singularity witness at `τ = 2`, `ρ = 1`,
   `α = ![1, -1]`, `ω = ![1 / 2, 1 / 3]`.

## Main declarations

- `Combinatorics.Analytic.contDiff_one_sub_exp_cpow`: global `C^K` regularity of
  `θ ↦ (1 - exp (θ * I)) ^ (p : ℂ)` for `K < p`.
- `Combinatorics.Analytic.darboux_isLittleO_iteratedDeriv_div_factorial`,
  `Combinatorics.Analytic.darboux_isLittleO_coeff_complex`,
  `Combinatorics.Analytic.darboux_isLittleO_coeff_real`: multi-singularity Darboux transfer.
- `Combinatorics.Analytic.isEquivalent_coeff_real_of_single_algebraicSingularity`: single real
  algebraic singularity asymptotic equivalence.
- `Combinatorics.Analytic.exists_darboux_transfer_witness`: two-singularity non-vacuity witness.

Companion exposition in Following Darboux (1878), *Mémoire sur
l'approximation des fonctions de très-grands nombres*, J. Math. Pures Appl. (3) 4, 5–56 and
Flajolet–Sedgewick, *Analytic Combinatorics* (Cambridge Univ. Press, 2009), Ch. VI.
-/

public section

open Asymptotics Filter MeasureTheory
open scoped Topology Asymptotics

namespace Combinatorics.Analytic

/-! ### Boundary Smoothness of Singular Powers and Periodic Integration by Parts -/

private lemma one_sub_exp_mul_I_mem_slitPlane_of_ne_zero {θ : ℝ}
    (hne : 1 - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0) :
    1 - Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  refine lt_of_le_of_ne (sub_nonneg.mpr (Real.cos_le_one θ)) fun heq ↦ hne ?_
  have hcos : Real.cos θ = 1 := by linarith
  have hsin : Real.sin θ = 0 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [hcos, one_pow, add_eq_right] at hsq
    exact sq_eq_zero_iff.mp hsq
  exact Complex.ext (by simp [Complex.exp_ofReal_mul_I_re, hcos])
    (by simp [Complex.exp_ofReal_mul_I_im, hsin])

private lemma norm_one_sub_exp_mul_I_le_abs_sub {θ θ₀ : ℝ}
    (h0 : 1 - Complex.exp ((θ₀ : ℂ) * Complex.I) = 0) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ - θ₀| := by
  have hexp0 : Complex.exp ((θ₀ : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h0).symm
  have hfac : 1 - Complex.exp ((θ : ℂ) * Complex.I) =
      -(Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [show (((θ - θ₀ : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I - (θ₀ : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_sub, hexp0, div_one]
    ring
  rw [hfac, norm_neg]
  simpa [mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - θ₀))

private lemma continuous_one_sub_exp_cpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  by_cases h0 : 1 - Complex.exp ((θ₀ : ℂ) * Complex.I) = 0
  · have hf0 : (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ (p : ℂ) = 0 := by
      rw [h0, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [ContinuousAt, hf0, tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ θ : ℝ, ‖(1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)‖ ≤
        |θ - θ₀| ^ p := fun θ ↦ by
      rw [Complex.norm_cpow_real]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_exp_mul_I_le_abs_sub h0) hp.le
    have hz : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
    have hsub : Tendsto (fun θ : ℝ ↦ |θ - θ₀|) (𝓝 θ₀) (𝓝 0) := by
      have hc : ContinuousAt (fun θ : ℝ ↦ |θ - θ₀|) θ₀ := by fun_prop
      simpa [sub_self, abs_zero] using hc.tendsto
    have hlim : Tendsto (fun θ : ℝ ↦ |θ - θ₀| ^ p) (𝓝 θ₀) (𝓝 0) :=
      hz ▸ (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hsub
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim
  · have hslit := one_sub_exp_mul_I_mem_slitPlane_of_ne_zero h0
    have hsub : ContinuousAt (fun θ : ℝ ↦ 1 - Complex.exp ((θ : ℂ) * Complex.I)) θ₀ := by
      fun_prop
    exact ContinuousAt.comp (f := fun θ : ℝ ↦ 1 - Complex.exp ((θ : ℂ) * Complex.I))
      (continuousAt_cpow_const hslit) hsub

private lemma hasDerivAt_one_sub_exp_cpow {p : ℝ} (hp : 1 < p) (θ₀ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ))
      (-Complex.I * (p : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) *
        (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ ((p - 1 : ℝ) : ℂ)) θ₀ := by
  by_cases h0 : 1 - Complex.exp ((θ₀ : ℂ) * Complex.I) = 0
  · have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hp1 : ((p - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hf0 : (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ (p : ℂ) = 0 := by
      rw [h0, Complex.zero_cpow hp0]
    have hd0 : -Complex.I * (p : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) *
        (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ ((p - 1 : ℝ) : ℂ) = 0 := by
      rw [h0, Complex.zero_cpow hp1, mul_zero]
    rw [hd0, hasDerivAt_iff_isLittleO_nhds_zero]
    have hpow_o : (fun h : ℝ ↦ |h| ^ p) =o[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have hz : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith)
      have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun h : ℝ ↦ |h| ^ (p - 1)) :=
          (Real.continuous_rpow_const (by linarith)).comp continuous_abs
        simpa [hz] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with h hh
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _), Real.norm_eq_abs]
      rcases eq_or_ne h 0 with rfl | hne
      · simp [Real.zero_rpow (by linarith : p ≠ 0)]
      · have hmul : |h| ^ p = |h| ^ (p - 1) * |h| := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring]
          rw [Real.rpow_add (abs_pos.mpr hne), Real.rpow_one]
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    refine (Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun h ↦ ?_)).trans_isLittleO hpow_o
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _), hf0, smul_zero,
      sub_zero, sub_zero, Complex.norm_cpow_real]
    have h1 := norm_one_sub_exp_mul_I_le_abs_sub (θ := θ₀ + h) h0
    rw [add_sub_cancel_left] at h1
    exact Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
  · have hslit := one_sub_exp_mul_I_mem_slitPlane_of_ne_zero h0
    have hexp : HasDerivAt (fun θ : ℝ ↦ 1 - Complex.exp ((θ : ℂ) * Complex.I))
        (-(Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I))) θ₀ := by
      have harg : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I θ₀ := by
        simpa using (hasDerivAt_id θ₀).ofReal_comp.mul_const Complex.I
      exact (harg.cexp.const_sub 1).congr_deriv (by ring)
    have hcpow : HasDerivAt (fun z : ℂ ↦ z ^ (p : ℂ))
        ((p : ℂ) * (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) ^ ((p : ℂ) - 1) * 1)
        (1 - Complex.exp ((θ₀ : ℂ) * Complex.I)) :=
      (hasDerivAt_id _).cpow_const hslit
    refine (hcpow.comp θ₀ hexp).congr_deriv ?_
    push_cast; ring

/-- For every `K : ℕ` and `p : ℝ` with `(K : ℝ) < p`, the complex-valued boundary function
`θ ↦ (1 - exp (θ * I)) ^ (p : ℂ)` is `C^K` on all of `ℝ`. -/
theorem contDiff_one_sub_exp_cpow {K : ℕ} {p : ℝ} (hp : (K : ℝ) < p) :
    ContDiff ℝ K (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) := by
  induction K generalizing p with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_one_sub_exp_cpow (by simpa using hp)
  | succ k ih =>
    have hp' : (k : ℝ) + 1 < p := by exact_mod_cast hp
    have hp_gt1 : 1 < p := by linarith
    have hderiv_fun :
        deriv (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) =
          fun θ : ℝ ↦ (-Complex.I * (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((p - 1 : ℝ) : ℂ) := by
      ext θ; exact (hasDerivAt_one_sub_exp_cpow hp_gt1 θ).deriv
    have hdiff : Differentiable ℝ
        (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ)) :=
      fun θ ↦ (hasDerivAt_one_sub_exp_cpow hp_gt1 θ).differentiableAt
    have hsmooth_pre : ContDiff ℝ k
        (fun θ : ℝ ↦ -Complex.I * (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const).cexp
    have hcd_deriv : ContDiff ℝ k
        (deriv (fun θ : ℝ ↦ (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ))) := by
      rw [hderiv_fun]; exact hsmooth_pre.mul (ih (by linarith))
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    exact ⟨hdiff, fun hω ↦ absurd hω (by simp), hcd_deriv⟩

private lemma periodic_deriv_of_periodic {φ : ℝ → ℂ} {T : ℝ} (hper : φ.Periodic T) :
    (deriv φ).Periodic T := fun θ ↦ by
  have heq : deriv (fun t : ℝ ↦ φ (t + T)) θ = deriv φ (θ + T) := by
    simpa using (deriv_comp_add_const φ T θ)
  rw [← heq, show (fun t : ℝ ↦ φ (t + T)) = φ from funext hper]

private lemma periodic_iteratedDeriv {φ : ℝ → ℂ} {T : ℝ} (hper : φ.Periodic T) (j : ℕ) :
    (iteratedDeriv j φ).Periodic T := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hper
  | succ j ih => rw [iteratedDeriv_succ]; exact periodic_deriv_of_periodic ih

private lemma exp_neg_nat_mul_I_periodic (n : ℕ) :
    Function.Periodic (fun θ : ℝ ↦ Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))
      (2 * Real.pi) := fun θ ↦ by
  have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    simpa [Complex.ofReal_add, Complex.ofReal_mul] using Complex.exp_mul_I_periodic θ
  have h2 : ∀ t : ℝ, Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) =
      (Complex.exp ((t : ℂ) * Complex.I) ^ n)⁻¹ := fun t ↦ by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
  dsimp only; rw [h2, h2, h1]

private lemma periodic_fourier_ibp_step {u : ℝ → ℂ} (hu_per : u.Periodic (2 * Real.pi))
    (hu_diff : Differentiable ℝ u) (hu_cont_deriv : Continuous (deriv u))
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) =
      ((n : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv u θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  let c : ℂ := -(n : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    simp [c, Nat.cast_ne_zero.mpr (by omega : n ≠ 0), Complex.I_ne_zero]
  let v : ℝ → ℂ := fun θ ↦ Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) / c
  have hv_deriv : ∀ θ : ℝ,
      HasDerivAt v (Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(n : ℂ) * (t : ℂ) * Complex.I) c θ := by
      simpa [c, mul_assoc] using
        (((hasDerivAt_id θ).ofReal_comp.const_mul (-(n : ℂ))).mul_const Complex.I)
    simpa [v, mul_div_cancel_right₀ _ hc_ne] using hlin.cexp.div_const c
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ (hu_diff θ).hasDerivAt) (fun θ _ ↦ hv_deriv θ)
    (hu_cont_deriv.intervalIntegrable 0 (2 * Real.pi))
    ((by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable 0 (2 * Real.pi))
  have hv_bdry : v (2 * Real.pi) = v 0 := by
    simp only [v]
    congr 1
    simpa using exp_neg_nat_mul_I_periodic n 0
  have hu_bdry : u (2 * Real.pi) = u 0 := by simpa using hu_per 0
  rw [hibp, hu_bdry, hv_bdry, sub_self, zero_sub]
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv u θ * v θ =
      c⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv u θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [v, div_eq_mul_inv]; ring
  rw [hcongr, ← neg_mul]
  congr 1
  simp only [c, neg_mul, inv_neg, neg_neg]

private lemma periodic_fourier_ibp_iterated {φ : ℝ → ℂ} (hper : φ.Periodic (2 * Real.pi))
    {K : ℕ} (hcd : ContDiff ℝ K φ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ j : ℕ, j ≤ K →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) =
        (((n : ℂ) * Complex.I) ^ j)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            iteratedDeriv j φ θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  intro j hj
  induction j with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    have hj_lt : j < K := hj
    rw [ih hj_lt.le]
    have hdiff_j := hcd.differentiable_iteratedDeriv j (Nat.cast_lt.mpr hj_lt)
    have hcont_succ : Continuous (deriv (iteratedDeriv j φ)) := by
      rw [← iteratedDeriv_succ]
      exact hcd.continuous_iteratedDeriv (j + 1) (Nat.cast_le.mpr hj)
    have hstep := periodic_fourier_ibp_step (periodic_iteratedDeriv hper j) hdiff_j hcont_succ hn
    rw [hstep, ← iteratedDeriv_succ, ← mul_assoc, pow_succ, mul_inv]
    ring_nf

private lemma periodic_fourier_ibp_bound {φ : ℝ → ℂ} (hper : φ.Periodic (2 * Real.pi))
    {K : ℕ} (hcd : ContDiff ℝ K φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        C * (n : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcd.continuous_iteratedDeriv K le_rfl).continuousOn :
      ContinuousOn (iteratedDeriv K φ) (Set.Icc 0 (2 * Real.pi)))
  refine ⟨max M 0, le_max_right M 0, fun n hn ↦ ?_⟩
  rw [periodic_fourier_ibp_iterated hper hcd hn K le_rfl]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_pre : ‖(2 * Real.pi : ℂ)⁻¹ * (((n : ℂ) * Complex.I) ^ K)⁻¹‖ =
      (2 * Real.pi)⁻¹ * ((n : ℝ) ^ K)⁻¹ := by
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hnorm_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv K φ θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      max M 0 * (2 * Real.pi) := by
    have hle : ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
        ‖iteratedDeriv K φ θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤ max M 0 := by
      intro θ hθ
      rw [Set.uIoc_of_le (by positivity)] at hθ
      have hexp_norm : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        rw [show -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp_norm, mul_one]
      exact (hM θ ⟨hθ.1.le, hθ.2⟩).trans (le_max_left M 0)
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv K φ θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖
        ≤ max M 0 * |2 * Real.pi - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = max M 0 * (2 * Real.pi) := by rw [sub_zero, abs_of_nonneg (by positivity)]
  rw [← mul_assoc, norm_mul, hnorm_pre]
  calc ((2 * Real.pi)⁻¹ * ((n : ℝ) ^ K)⁻¹) *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv K φ θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖
      ≤ ((2 * Real.pi)⁻¹ * ((n : ℝ) ^ K)⁻¹) * (max M 0 * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = max M 0 * ((n : ℝ) ^ K)⁻¹ := by field_simp [Real.pi_pos.ne']
    _ = max M 0 * (n : ℝ) ^ (-(K : ℝ)) := by rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]


/-! ### Analytic Power Series Factorization and Cauchy Integral Limit -/

private lemma hasFPowerSeriesOnBall_of_hasSum_ball
    {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ y : ℂ, ‖y‖ < R → HasSum (fun n : ℕ ↦ c n * y ^ n) (f y)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
    ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'
      exact hr'
    have hs := hsum (r' : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg r'.2] using hr'_lt)
    have hbd : Tendsto (fun n : ℕ ↦ ‖c n * (r' : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ ‖c n * (r' : ℂ) ^ n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖c n * (r' : ℂ) ^ n‖ ≤ C := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖c k * (r' : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right (1 : ℝ) _)
      · have := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.2] using hle
  · have hy_lt : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hR] at hy
      exact hy
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hsum y hy_lt

private lemma hasFPowerSeriesOnBall_iteratedDeriv_div_factorial {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = c n := by
  have hfac := hf.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

private lemma iteratedDeriv_comp_const_mul_eq {U : Set ℂ} (hU : IsOpen U) {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E U) (ρ : ℂ) :
    ∀ n : ℕ, ∀ w : ℂ, ρ * w ∈ U →
      iteratedDeriv n (fun u ↦ E (ρ * u)) w = ρ ^ n * iteratedDeriv n E (ρ * w) := by
  intro n
  induction n generalizing E with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    have hopen : IsOpen {u : ℂ | ρ * u ∈ U} := hU.preimage (continuous_const.mul continuous_id)
    have hev : deriv (fun u ↦ E (ρ * u)) =ᶠ[𝓝 w] fun u ↦ ρ * deriv E (ρ * u) := by
      filter_upwards [hopen.mem_nhds hw] with u hu
      have hEat := (hE.differentiableAt (hU.mem_nhds hu)).hasDerivAt
      have hmul : HasDerivAt (fun x ↦ ρ * x) ρ u := by simpa using (hasDerivAt_id u).const_mul ρ
      simpa [Function.comp_def, mul_comm] using (hEat.comp u hmul).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_const_mul_field]
    exact (congrArg (ρ * ·) (ih (hE.analyticOnNhd hU).deriv.differentiableOn w hw)).trans
      (by rw [pow_succ']; ring)

private lemma analyticAt_zero_decomp {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (M : ℕ) :
    ∃ (d : ℕ → ℂ) (hrem : ℂ → ℂ) (r : ℝ),
      0 < r ∧ d 0 = G 0 ∧ AnalyticAt ℂ hrem 0 ∧
        ∀ w : ℂ, ‖w‖ < r →
          G w = (∑ k ∈ Finset.range (M + 1), d k * w ^ k) + w ^ (M + 1) * hrem w := by
  obtain ⟨p, r₀, hp⟩ := hG
  let d : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  have hp_eq : ∀ (n : ℕ) (w : ℂ), p n (fun _ ↦ w) = d n * w ^ n := fun n w ↦ by
    have h1 : (fun _ : Fin n ↦ w) = fun _ : Fin n ↦ w • (1 : ℂ) := by simp [smul_eq_mul]
    rw [h1, (p n).map_smul_univ, Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_comm]
  have hd0 : d 0 = G 0 := by
    simpa [hp_eq, zero_pow] using (hp.coeff_zero _).symm ▸ rfl
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ENNReal.ofReal r₁ < r₀ := by
    rcases eq_or_ne r₀ ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, by simp⟩
    · have hr₀_pos : 0 < r₀.toReal := ENNReal.toReal_pos hp.r_pos.ne' htop
      refine ⟨r₀.toReal / 2, half_pos hr₀_pos, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr (half_lt_self hr₀_pos)
  have hr₁_summable : Summable (fun n : ℕ ↦ ‖d n * (r₁ : ℂ) ^ n‖) := by
    have hr₁_eb : (r₁ : ℂ) ∈ Metric.eball (0 : ℂ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hr₁_pos.le]
      exact hr₁_lt
    exact ((hp.hasSum hr₁_eb).summable.congr fun n ↦ hp_eq n (r₁ : ℂ)).norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr₁_summable.tendsto_atTop_zero) 1 zero_lt_one
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ ‖d n * (r₁ : ℂ) ^ n‖)
  have hC_bd : ∀ n : ℕ, ‖d n‖ * r₁ ^ n ≤ C := fun n ↦ by
    rw [← show ‖d n * (r₁ : ℂ) ^ n‖ = ‖d n‖ * r₁ ^ n by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]]
    rcases lt_or_ge n (N + 1) with hn | hn
    · exact (Finset.le_sup' (fun k ↦ ‖d k * (r₁ : ℂ) ^ k‖)
        (Finset.mem_range.mpr hn)).trans (le_max_right 1 _)
    · have := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      exact this.le.trans (le_max_left 1 _)
  let q : FormalMultilinearSeries ℂ ℂ ℂ := .ofScalars ℂ fun m ↦ d (m + (M + 1))
  have hq_rad : ENNReal.ofReal r₁ ≤ q.radius := by
    refine q.le_radius_of_bound (C / r₁ ^ (M + 1)) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hr₁_pos.le,
      le_div_iff₀ (pow_pos hr₁_pos (M + 1))]
    have h1 := hC_bd (m + (M + 1))
    rw [pow_add] at h1
    calc ‖d (m + (M + 1))‖ * r₁ ^ m * r₁ ^ (M + 1)
        = ‖d (m + (M + 1))‖ * (r₁ ^ m * r₁ ^ (M + 1)) := by ring
      _ ≤ C := h1
  have hq_rad_pos : 0 < q.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr₁_pos) hq_rad
  have hq_fps : HasFPowerSeriesOnBall q.sum q 0 (ENNReal.ofReal r₁) :=
    (q.hasFPowerSeriesOnBall hq_rad_pos).mono (ENNReal.ofReal_pos.mpr hr₁_pos) hq_rad
  refine ⟨d, q.sum, r₁, hr₁_pos, hd0, hq_fps.analyticAt, fun w hw ↦ ?_⟩
  have hw_eb : w ∈ Metric.eball (0 : ℂ) r₀ := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos |>.mpr hw).trans hr₁_lt
  have hw_eb_q : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r₁) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_ofReal_iff hr₁_pos |>.mpr hw
  have hsum_G : Summable (fun n : ℕ ↦ d n * w ^ n) :=
    (hp.hasSum hw_eb).summable.congr fun n ↦ hp_eq n w
  have htsum_G : G w = ∑' n : ℕ, d n * w ^ n := by
    simpa [hp_eq] using (hp.hasSum hw_eb).tsum_eq.symm
  have htsum_q : q.sum w = ∑' m : ℕ, d (m + (M + 1)) * w ^ m := by
    simpa [q, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      (hq_fps.hasSum hw_eb_q).tsum_eq.symm
  rw [htsum_G, ← hsum_G.sum_add_tsum_nat_add (M + 1)]
  congr 1
  rw [htsum_q, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [pow_add]; ring

private lemma hasFPowerSeriesOnBall_one_sub_div_cpow {ζ : ℂ} (hζ : ‖ζ‖ = 1) (β : ℂ) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ (1 - w / ζ) ^ (-β))
      (.ofScalars ℂ fun n : ℕ ↦ Ring.multichoose β n * (ζ ^ n)⁻¹) 0 1 := by
  have hball := Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose β
  simpa only [ENNReal.ofReal_one] using
    hasFPowerSeriesOnBall_of_hasSum_ball zero_lt_one fun y hy ↦ by
      have hyζ : ‖y / ζ‖ < 1 := by simpa [norm_div, hζ] using hy
      have hyζ_eb : y / ζ ∈ Metric.eball (0 : ℂ) 1 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
        exact hyζ
      have hsum1 := hball.hasSum hyζ_eb
      rw [zero_add, show 1 / (1 - y / ζ) ^ β = (1 - y / ζ) ^ (-β) by
        rw [one_div, Complex.cpow_neg]] at hsum1
      refine hsum1.congr_fun fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_pow, inv_eq_one_div]
      ring

private lemma unit_circle_slitPlane_of_ne {ζ w : ℂ} (hζ : ‖ζ‖ = 1)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) (hne : w ≠ ζ) :
    1 - w / ζ ∈ Complex.slitPlane := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  have hnorm : ‖w / ζ‖ ≤ 1 := by
    rw [norm_div, hζ, div_one]
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hne1 : w / ζ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hζ_ne).mp h)
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  rcases ((Complex.re_le_norm _).trans hnorm).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have him0 : (w / ζ).im = 0 := by
      have hsq : ‖w / ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w / ζ)]
      rw [Complex.sq_norm, Complex.normSq_apply, heq, one_mul] at hsq
      nlinarith [sq_nonneg (w / ζ).im]
    exact hne1 (Complex.ext (by simp [heq]) (by simp [him0]))

private lemma ball_slitPlane {ζ w : ℂ} (hζ : ‖ζ‖ = 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - w / ζ ∈ Complex.slitPlane :=
  unit_circle_slitPlane_of_ne hζ (Metric.ball_subset_closedBall hw) fun h ↦ by
    rw [Metric.mem_ball, dist_zero_right, h, hζ] at hw; exact lt_irrefl 1 hw

private lemma cauchy_coeff_eq_boundary_integral {R R_ext : ℂ → ℂ}
    (hR_diff : DifferentiableOn ℂ R (Metric.ball (0 : ℂ) 1))
    (hR_ext_cont : ContinuousOn R_ext (Metric.closedBall (0 : ℂ) 1))
    (hR_eq : Set.EqOn R R_ext (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv n R 0 / (n.factorial : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        R_ext (Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by
    have : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp only [r]; linarith
  have hr_lt1 : ∀ m : ℕ, r m < 1 := fun m ↦ by
    have : 0 < 1 / ((m : ℝ) + 2) := by positivity
    dsimp only [r]; linarith
  have hr_mem : ∀ m θ : ℝ, 0 < m → m < 1 →
      (m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun m θ hm0 hm1 ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hm0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hm1
  have hr_tend : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub hinv
  have hrC : Tendsto (fun m : ℕ ↦ (r m : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend).congr fun _ ↦ rfl
  have hpre_tend : Tendsto (fun m : ℕ ↦ (2 * Real.pi * (r m : ℂ) ^ n)⁻¹) atTop
      (𝓝 ((2 * Real.pi : ℂ)⁻¹)) := by
    have hpow : Tendsto (fun m : ℕ ↦ (r m : ℂ) ^ n) atTop (𝓝 (1 : ℂ)) := by
      simpa only [one_pow] using hrC.pow n
    have hmul : Tendsto (fun m : ℕ ↦ (2 * Real.pi : ℂ) * (r m : ℂ) ^ n) atTop
        (𝓝 (2 * Real.pi : ℂ)) := by
      simpa only [mul_one] using tendsto_const_nhds.mul hpow
    exact hmul.inv₀ (by simp [Real.pi_ne_zero])
  have hformula : ∀ m : ℕ,
      iteratedDeriv n R 0 / (n.factorial : ℂ) =
        (2 * Real.pi * (r m : ℂ) ^ n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          R_ext ((r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := fun m ↦ by
    have hcauchy :=
      (hR_diff.mono (Metric.closedBall_subset_ball
        (hr_lt1 m))).circleIntegral_one_div_sub_center_pow_smul (hr_pos m) n
    have hcongr : (∮ w in C(0, r m), (1 / (w - 0) ^ (n + 1)) • R w) =
        (Complex.I / (r m : ℂ) ^ n) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          R_ext ((r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [circleMap, deriv_circleMap, zero_add, sub_zero, smul_eq_mul]
      rw [hR_eq (hr_mem (r m) θ (hr_pos m) (hr_lt1 m))]
      have hr_ne : (r m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos m).ne'
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hexp_inv : Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) =
          (Complex.exp ((θ : ℂ) * Complex.I) ^ n)⁻¹ := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
      rw [hexp_inv, mul_pow, pow_succ]; field_simp [hr_ne, hexp_ne]; ring
    rw [hcongr, smul_eq_mul] at hcauchy
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrn_ne : (r m : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (hr_pos m).ne')
    calc iteratedDeriv n R 0 / (n.factorial : ℂ)
        = (2 * Real.pi * Complex.I)⁻¹ *
            ((2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n R 0) := by
          field_simp [h2piI]
      _ = (2 * Real.pi * (r m : ℂ) ^ n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            R_ext ((r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← hcauchy, ← mul_assoc]; congr 1; field_simp [h2piI, hrn_ne]
  obtain ⟨B, hB⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn hR_ext_cont
  let Fseq : ℕ → ℝ → ℂ := fun m θ ↦
    R_ext ((r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
  let Flim : ℝ → ℂ := fun θ ↦
    R_ext (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (Fseq m) μ := fun m ↦ by
    have hcongr : (fun θ : ℝ ↦ R_ext ((r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        fun θ : ℝ ↦ R ((r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      funext fun θ ↦ (hR_eq (hr_mem (r m) θ (hr_pos m) (hr_lt1 m))).symm
    have hR_m_cont : Continuous fun θ : ℝ ↦ R ((r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      hR_diff.continuousOn.comp_continuous (by fun_prop)
        fun θ ↦ hr_mem (r m) θ (hr_pos m) (hr_lt1 m)
    exact (Continuous.mul (by rw [hcongr]; exact hR_m_cont) (by fun_prop)).aestronglyMeasurable
  have hbound_int : Integrable (fun _ : ℝ ↦ max B 0) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).mp
      (continuous_const.intervalIntegrable 0 (2 * Real.pi))
  have h_bound : ∀ m : ℕ, ∀ᵐ θ ∂μ, ‖Fseq m θ‖ ≤ max B 0 := fun m ↦
    Eventually.of_forall fun θ ↦ by
      have hexp_norm : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        rw [show -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp only [Fseq, norm_mul, hexp_norm, mul_one]
      exact (hB _ (Metric.ball_subset_closedBall (hr_mem (r m) θ (hr_pos m) (hr_lt1 m)))).trans
        (le_max_left B 0)
  have h_lim : ∀ᵐ θ ∂μ, Tendsto (fun m : ℕ ↦ Fseq m θ) atTop (𝓝 (Flim θ)) :=
    Eventually.of_forall fun θ ↦ by
      have hmem_lim : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
      have hmap_tend : Tendsto (fun m : ℕ ↦ (r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) atTop
          (𝓝[Metric.closedBall (0 : ℂ) 1] (Complex.exp ((θ : ℂ) * Complex.I))) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using hrC.mul_const (Complex.exp ((θ : ℂ) * Complex.I)),
            Eventually.of_forall fun m ↦
              Metric.ball_subset_closedBall (hr_mem (r m) θ (hr_pos m) (hr_lt1 m))⟩
      exact ((hR_ext_cont _ hmem_lim).tendsto.comp hmap_tend).mul tendsto_const_nhds
  have hint_tend : Tendsto (fun m : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), Fseq m θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), Flim θ)) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ max B 0)
      hF_meas hbound_int h_bound h_lim
    simpa only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), μ]
      using hdom
  exact tendsto_const_nhds_iff.mp
    ((hpre_tend.mul hint_tend).congr' (Eventually.of_forall fun m ↦ (hformula m).symm))

/-! ### Asymptotic Estimates and Darboux's Transfer Theorems -/

private lemma isLittleO_natCast_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
        tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Function.comp_apply, ← Real.rpow_sub (Nat.cast_pos.mpr hn), neg_sub]
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) b).ne' h0).elim

private lemma isLittleO_inv_pow_mul {γ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hγ : ‖γ‖ = ρ)
    {u : ℕ → ℂ} {v : ℕ → ℝ} (hv : ∀ᶠ n : ℕ in atTop, 0 ≤ v n) (huv : u =o[atTop] v) :
    (fun n : ℕ ↦ (γ ^ n)⁻¹ * u n) =o[atTop] (fun n : ℕ ↦ (ρ ^ n)⁻¹ * v n) := by
  rw [Asymptotics.isLittleO_iff] at huv ⊢
  intro c hc
  filter_upwards [huv hc, hv] with n hn hvn
  have hnorm_γ : ‖(γ ^ n)⁻¹‖ = (ρ ^ n)⁻¹ := by rw [norm_inv, norm_pow, hγ]
  have hrhs_nn : 0 ≤ (ρ ^ n)⁻¹ * v n := mul_nonneg (by positivity) hvn
  rw [Real.norm_of_nonneg hvn] at hn
  rw [norm_mul, hnorm_γ, Real.norm_of_nonneg hrhs_nn]
  calc (ρ ^ n)⁻¹ * ‖u n‖ ≤ (ρ ^ n)⁻¹ * (c * v n) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = c * ((ρ ^ n)⁻¹ * v n) := by ring

private lemma isBigO_cpow_div_gamma_le {β Ω : ℝ} (hβ : β ≤ Ω) :
    (fun n : ℕ ↦ (n : ℂ) ^ ((β : ℂ) - 1) / Complex.Gamma (β : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (Ω - 1)) := by
  refine Asymptotics.IsBigO.of_bound ‖(Complex.Gamma (β : ℂ))⁻¹‖ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_cpow : ‖(n : ℂ) ^ ((β : ℂ) - 1)‖ = (n : ℝ) ^ (β - 1) := by
    simpa [Complex.sub_re, Complex.one_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos ((β : ℂ) - 1)
  have hrpow_le : (n : ℝ) ^ (β - 1) ≤ (n : ℝ) ^ (Ω - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  rw [div_eq_mul_inv, mul_comm _ _⁻¹, norm_mul, hnorm_cpow,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  exact mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)

private lemma isLittleO_sub_singular_sum_term {α : ℂ} {ρ Ω : ℝ} (hρ : 0 < ρ)
    (hα_norm : ‖α‖ = ρ) (d : ℂ) {ω : ℝ} (hω_le : ω ≤ Ω) (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ ↦ d * Ring.multichoose ((ω - k : ℝ) : ℂ) n * (α ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ * (n : ℝ) ^ (Ω - 1)) := by
  by_cases hneg : ∃ m : ℕ, (ω - k : ℝ) = -(m : ℝ)
  · obtain ⟨m, hm⟩ := hneg
    have hev0 : ∀ᶠ n : ℕ in atTop,
        d * Ring.multichoose ((ω - k : ℝ) : ℂ) n * (α ^ n)⁻¹ = 0 := by
      filter_upwards [eventually_gt_atTop m] with n hn
      have hmc : Ring.multichoose ((ω - k : ℝ) : ℂ) n = 0 := by
        rw [Ring.multichoose_eq_prod_range_div_factorial, hm, Complex.ofReal_neg,
          Complex.ofReal_natCast,
          Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp), zero_div]
      rw [hmc, mul_zero, zero_mul]
    exact (Asymptotics.isLittleO_zero _ _).congr'
      (hev0.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  · have hβ : ∀ m : ℕ, ((ω - k : ℝ) : ℂ) ≠ -(m : ℂ) := fun m hm ↦
      hneg ⟨m, by exact_mod_cast hm⟩
    have hmc_O : (fun n : ℕ ↦ Ring.multichoose ((ω - k : ℝ) : ℂ) n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (ω - k - 1)) :=
      (Complex.isEquivalent_multichoose hβ).isBigO.trans (isBigO_cpow_div_gamma_le le_rfl)
    have hlt : ω - k - 1 < Ω - 1 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have ho_rpow : (fun n : ℕ ↦ d * Ring.multichoose ((ω - k : ℝ) : ℂ) n) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (Ω - 1)) :=
      (hmc_O.const_mul_left d).trans_isLittleO (isLittleO_natCast_rpow_of_lt hlt)
    have hv_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ (Ω - 1) :=
      eventually_ge_atTop 1 |>.mono fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
    refine (isLittleO_inv_pow_mul hρ hα_norm hv_nn ho_rpow).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun n ↦ by ring

private lemma isLittleO_main_singular_diff {α : ℂ} {ρ Ω : ℝ} (hρ : 0 < ρ)
    (hα_norm : ‖α‖ = ρ) (c : ℂ) {ω : ℝ} (hω : ∀ k : ℕ, ω ≠ -(k : ℝ)) (hω_le : ω ≤ Ω) :
    (fun n : ℕ ↦ c * Ring.multichoose (ω : ℂ) n * (α ^ n)⁻¹ -
      (n : ℂ)⁻¹ * (c * (n : ℂ) ^ (ω : ℂ) / (Complex.Gamma (ω : ℂ) * α ^ n))) =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ * (n : ℝ) ^ (Ω - 1)) := by
  have hωC : ∀ k : ℕ, (ω : ℂ) ≠ -(k : ℂ) := fun k hk ↦ hω k (by exact_mod_cast hk)
  have hc_o : (fun n : ℕ ↦ c * (Ring.multichoose (ω : ℂ) n -
      (n : ℂ) ^ ((ω : ℂ) - 1) / Complex.Gamma (ω : ℂ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (Ω - 1)) :=
    ((Complex.isEquivalent_multichoose hωC).isLittleO.trans_isBigO
      (isBigO_cpow_div_gamma_le hω_le)).const_mul_left c
  have hv_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ (Ω - 1) :=
    eventually_ge_atTop 1 |>.mono fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine (isLittleO_inv_pow_mul hρ hα_norm hv_nn hc_o).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (n : ℂ)⁻¹ * (n : ℂ) ^ (ω : ℂ) = (n : ℂ) ^ ((ω : ℂ) - 1) := by
    conv_lhs => rw [show (ω : ℂ) = ((ω : ℂ) - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ hn_ne, Complex.cpow_one, mul_left_comm, inv_mul_cancel₀ hn_ne, mul_one]
  change (α ^ n)⁻¹ * (c * (Ring.multichoose (ω : ℂ) n -
      (n : ℂ) ^ ((ω : ℂ) - 1) / Complex.Gamma (ω : ℂ))) =
    c * Ring.multichoose (ω : ℂ) n * (α ^ n)⁻¹ -
      (n : ℂ)⁻¹ * (c * (n : ℂ) ^ (ω : ℂ) / (Complex.Gamma (ω : ℂ) * α ^ n))
  rw [← hcpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private lemma extend_expansion_to_closedBall {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ}
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ Set.range α ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ}
    (hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i)) (hg : ∀ i, AnalyticAt ℂ (g i) (α i))
    (hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ)) (i : Fin τ) :
    let ζ : Fin τ → ℂ := fun j ↦ α j / (ρ : ℂ)
    ∀ᶠ w in 𝓝[Metric.closedBall (0 : ℂ) 1 \ {ζ i}] (ζ i),
      f ((ρ : ℂ) * w) =
        f₀ i ((ρ : ℂ) * w) + g i ((ρ : ℂ) * w) / (1 - w / ζ i) ^ (ω i : ℂ) := by
  intro ζ
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hζ_inj : Function.Injective ζ := fun a b h ↦ hα_inj (by
    have h' := congrArg (· * (ρ : ℂ)) h
    dsimp [ζ] at h'
    rwa [div_mul_cancel₀ _ hρC, div_mul_cancel₀ _ hρC] at h')
  have hζ_norm : ∀ j, ‖ζ j‖ = 1 := fun j ↦ by
    rw [norm_div, hα_norm j, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_self hρ.ne']
  have hζ_ne : ∀ j, ζ j ≠ 0 := fun j ↦ norm_ne_zero_iff.mp (by rw [hζ_norm j]; exact one_ne_zero)
  have hexp_i := hexp i
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hexp_i
  obtain ⟨δ₀, hδ₀_pos, hδ₀_eq⟩ := hexp_i
  obtain ⟨δ₁, hδ₁, hf₀_c⟩ := Metric.eventually_nhds_iff.mp (hf₀ i).eventually_continuousAt
  obtain ⟨δ₂, hδ₂, hg_c⟩ := Metric.eventually_nhds_iff.mp (hg i).eventually_continuousAt
  obtain ⟨δ_sep, hδ_sep_pos, hsep_le⟩ :
      ∃ δ_sep > 0, ∀ j : Fin τ, j ≠ i → δ_sep ≤ dist (ζ j) (ζ i) := by
    rcases (Finset.univ.erase i).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun j hj ↦
        absurd (hemp ▸ Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (by simp)⟩
    · refine ⟨(Finset.univ.erase i).inf' hne fun j ↦ dist (ζ j) (ζ i), ?_, fun j hj ↦
        Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩
      change 0 < _; rw [Finset.lt_inf'_iff]
      exact fun j hj ↦ dist_pos.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hζ_inj h)
  let δ := min (min (δ₀ / ρ) (min δ₁ δ₂ / ρ)) δ_sep
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (div_pos hδ₀_pos hρ) (div_pos (lt_min hδ₁ hδ₂) hρ)) hδ_sep_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun w hw_ball hw_cb ↦ ?_⟩
  have hw_not_range : w ∉ Set.range ζ := by
    rintro ⟨j, hj⟩
    rcases eq_or_ne j i with rfl | hji
    · exact hw_cb.2 hj.symm
    · have h1 : δ_sep ≤ dist (ζ j) (ζ i) := hsep_le j hji
      have h2 : dist w (ζ i) < δ_sep := hw_ball.trans_le (min_le_right _ _)
      rw [hj] at h1; linarith
  have hw_U : (ρ : ℂ) * w ∈ U := by
    refine hU_sub ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
      have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_cb.1
      exact mul_le_of_le_one_right hρ.le hw1
    · rintro ⟨j, hj⟩
      exact hw_not_range ⟨j, by dsimp [ζ]; rw [hj, mul_div_cancel_left₀ _ hρC]⟩
  have hF_cont : ContinuousAt (fun u : ℂ ↦ f ((ρ : ℂ) * u)) w :=
    (hf_diff.differentiableAt (hU_open.mem_nhds hw_U)).continuousAt.comp (by fun_prop)
  have hdist_an : dist ((ρ : ℂ) * w) (α i) < min δ₁ δ₂ := by
    have h1 : dist w (ζ i) < min δ₁ δ₂ / ρ :=
      hw_ball.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [dist_eq_norm, show (ρ : ℂ) * w - α i = (ρ : ℂ) * (w - ζ i) by
      simp only [ζ]; field_simp [hρC], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, ← dist_eq_norm]
    exact (lt_div_iff₀' hρ).mp h1
  have hf₀_at : ContinuousAt (f₀ i) ((ρ : ℂ) * w) :=
    hf₀_c (hdist_an.trans_le (min_le_left _ _))
  have hg_at : ContinuousAt (g i) ((ρ : ℂ) * w) :=
    hg_c (hdist_an.trans_le (min_le_right _ _))
  have hf₀_cont : ContinuousAt (fun u : ℂ ↦ f₀ i ((ρ : ℂ) * u)) w :=
    hf₀_at.comp (by fun_prop)
  have hg_cont : ContinuousAt (fun u : ℂ ↦ g i ((ρ : ℂ) * u)) w :=
    hg_at.comp (by fun_prop)
  have hslit_w : 1 - w / ζ i ∈ Complex.slitPlane :=
    unit_circle_slitPlane_of_ne (hζ_norm i) hw_cb.1 hw_cb.2
  have hsub_cont : ContinuousAt (fun u : ℂ ↦ 1 - u / ζ i) w := by fun_prop
  have hcpow_cont : ContinuousAt (fun u : ℂ ↦ (1 - u / ζ i) ^ (ω i : ℂ)) w :=
    ContinuousAt.comp (f := fun u : ℂ ↦ 1 - u / ζ i) (continuousAt_cpow_const hslit_w) hsub_cont
  have hcpow_ne : (1 - w / ζ i) ^ (ω i : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hslit_w))
  have hrhs_cont : ContinuousAt
      (fun u : ℂ ↦ f₀ i ((ρ : ℂ) * u) + g i ((ρ : ℂ) * u) / (1 - u / ζ i) ^ (ω i : ℂ)) w :=
    hf₀_cont.add (hg_cont.div hcpow_cont hcpow_ne)
  let seq : ℕ → ℂ := fun m ↦ ((1 - 1 / ((m : ℝ) + 2) : ℝ) : ℂ) * w
  have hseq_tend : Tendsto seq atTop (𝓝 w) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have ht : Tendsto (fun m : ℕ ↦ ((1 - 1 / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    simpa [seq] using ht.mul_const w
  have hev_eq : ∀ᶠ m : ℕ in atTop,
      f ((ρ : ℂ) * seq m) =
        f₀ i ((ρ : ℂ) * seq m) + g i ((ρ : ℂ) * seq m) / (1 - seq m / ζ i) ^ (ω i : ℂ) := by
    have hdist_ball : dist w (ζ i) < δ₀ / ρ :=
      hw_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    filter_upwards [(hseq_tend.dist tendsto_const_nhds).eventually (gt_mem_nhds hdist_ball)]
      with m hm
    have ht_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
      have : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have ht_lt1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    have hρseq_ball : (ρ : ℂ) * seq m ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg ht_pos.le]
      have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_cb.1
      exact mul_lt_of_lt_one_right hρ ((mul_le_of_le_one_right ht_pos.le hw1).trans_lt ht_lt1)
    have hρseq_near : dist ((ρ : ℂ) * seq m) (α i) < δ₀ := by
      rw [dist_eq_norm, show (ρ : ℂ) * seq m - α i = (ρ : ℂ) * (seq m - ζ i) by
        simp only [ζ]; field_simp [hρC], norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, ← dist_eq_norm]
      exact (lt_div_iff₀' hρ).mp hm
    have hdiv_eq : ((ρ : ℂ) * seq m) / α i = seq m / ζ i := by
      simp only [ζ]; field_simp [hρC, hζ_ne i]
    simpa [hdiv_eq] using hδ₀_eq hρseq_near hρseq_ball
  exact tendsto_nhds_unique (hF_cont.tendsto.comp hseq_tend)
    ((hrhs_cont.tendsto.comp hseq_tend).congr' (hev_eq.mono fun m hm ↦ hm.symm))

private lemma boundary_remainder_regularity {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ}
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ Set.range α ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ}
    (hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i)) (hg : ∀ i, AnalyticAt ℂ (g i) (α i))
    (hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ))
    {K : ℕ} {M : Fin τ → ℕ} (hM_gt : ∀ i, (K : ℝ) < (M i : ℝ) + 1 - ω i)
    {d : Fin τ → ℕ → ℂ} {hrem : Fin τ → ℂ → ℂ} {r_loc : Fin τ → ℝ}
    (hr_loc_pos : ∀ i, 0 < r_loc i) (hhrem_an : ∀ i, AnalyticAt ℂ (hrem i) 0)
    (hg_eq : ∀ i : Fin τ, ∀ z : ℂ, ‖z‖ < r_loc i →
      g i (α i * (1 - z)) =
        (∑ k ∈ Finset.range (M i + 1), d i k * z ^ k) + z ^ (M i + 1) * hrem i z) :
    let ζ : Fin τ → ℂ := fun i ↦ α i / (ρ : ℂ)
    let S : Fin τ → ℂ → ℂ := fun i w ↦
      ∑ k ∈ Finset.range (M i + 1), d i k * (1 - w / ζ i) ^ (-((ω i - k : ℝ) : ℂ))
    let R : ℂ → ℂ := fun w ↦ f ((ρ : ℂ) * w) - ∑ i : Fin τ, S i w
    let R_ext : ℂ → ℂ := fun w ↦
      if h : ∃ i, w = ζ i then
        f₀ h.choose (α h.choose) - ∑ j ∈ Finset.univ.erase h.choose, S j (ζ h.choose)
      else R w
    DifferentiableOn ℂ R (Metric.ball (0 : ℂ) 1) ∧
    ContinuousOn R_ext (Metric.closedBall (0 : ℂ) 1) ∧
    Set.EqOn R R_ext (Metric.ball (0 : ℂ) 1) ∧
    ContDiff ℝ K (fun θ : ℝ ↦ R_ext (Complex.exp ((θ : ℂ) * Complex.I))) ∧
    (∀ i : Fin τ, AnalyticAt ℂ (S i) 0) := by
  classical
  intro ζ S R R_ext
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hζ_inj : Function.Injective ζ := fun a b h ↦ hα_inj (by
    have h' := congrArg (· * (ρ : ℂ)) h
    dsimp [ζ] at h'
    rwa [div_mul_cancel₀ _ hρC, div_mul_cancel₀ _ hρC] at h')
  have hζ_norm : ∀ i, ‖ζ i‖ = 1 := fun i ↦ by
    rw [norm_div, hα_norm i, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_self hρ.ne']
  have hζ_ne : ∀ i, ζ i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (by rw [hζ_norm i]; exact one_ne_zero)
  let U₁ : Set ℂ := {w : ℂ | (ρ : ℂ) * w ∈ U}
  have hU₁_open : IsOpen U₁ := hU_open.preimage (continuous_const.mul continuous_id)
  have hU₁_sub : Metric.closedBall (0 : ℂ) 1 \ Set.range ζ ⊆ U₁ := fun w hw ↦ by
    refine hU_sub ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
      have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
      exact mul_le_of_le_one_right hρ.le hw1
    · rintro ⟨i, hi⟩
      exact hw.2 ⟨i, by dsimp [ζ]; rw [hi, mul_div_cancel_left₀ _ hρC]⟩
  have hF_diff : DifferentiableOn ℂ (fun w ↦ f ((ρ : ℂ) * w)) U₁ :=
    hf_diff.comp (differentiableOn_const (ρ : ℂ) |>.mul differentiableOn_id) fun _ hw ↦ hw
  let V : Fin τ → Set ℂ := fun i ↦ {w : ℂ | 1 - w / ζ i ∈ Complex.slitPlane}
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦ Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hV_sub : ∀ i, Metric.closedBall (0 : ℂ) 1 \ {ζ i} ⊆ V i :=
    fun i _ hw ↦ unit_circle_slitPlane_of_ne (hζ_norm i) hw.1 hw.2
  have hV_ball : ∀ i, Metric.ball (0 : ℂ) 1 ⊆ V i :=
    fun i _ hw ↦ ball_slitPlane (hζ_norm i) hw
  have hS_diff : ∀ i, DifferentiableOn ℂ (S i) (V i) := fun i ↦
    DifferentiableOn.fun_sum fun k _ ↦
      ((differentiableOn_const 1 |>.sub (differentiableOn_id.div_const (ζ i))).cpow_const
        (s := V i) fun _ hw ↦ hw).const_mul (d i k)
  have hS_an0 : ∀ i : Fin τ, AnalyticAt ℂ (S i) 0 := fun i ↦
    (hS_diff i).analyticAt ((hV_open i).mem_nhds (hV_ball i (Metric.mem_ball_self zero_lt_one)))
  let W : Set ℂ := U₁ ∩ (⋂ i, V i) ∩ (Set.range ζ)ᶜ
  have hW_open : IsOpen W :=
    ((hU₁_open.inter (isOpen_iInter_of_finite hV_open)).inter
      (Set.finite_range ζ).isClosed.isOpen_compl)
  have hW_mem : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, w ∉ Set.range ζ → w ∈ W := fun w hw hr ↦
    ⟨⟨hU₁_sub ⟨hw, hr⟩, Set.mem_iInter.mpr fun i ↦
      hV_sub i ⟨hw, fun h ↦ hr ⟨i, h.symm⟩⟩⟩, hr⟩
  have hR_W_diff : DifferentiableOn ℂ R W :=
    (hF_diff.mono (Set.inter_subset_left.trans Set.inter_subset_left)).sub
      (DifferentiableOn.fun_sum fun i _ ↦ (hS_diff i).mono
        (Set.inter_subset_left.trans (Set.inter_subset_right.trans (Set.iInter_subset V i))))
  have hball_W : Metric.ball (0 : ℂ) 1 ⊆ W := fun w hw ↦
    hW_mem w (Metric.ball_subset_closedBall hw) fun ⟨i, hi⟩ ↦ by
      rw [Metric.mem_ball, dist_zero_right, ← hi, hζ_norm i] at hw
      exact lt_irrefl 1 hw
  have hR_ball_diff : DifferentiableOn ℂ R (Metric.ball (0 : ℂ) 1) := hR_W_diff.mono hball_W
  have hR_eq_ball : Set.EqOn R R_ext (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hnot : ¬ ∃ i, w = ζ i := fun ⟨i, hi⟩ ↦ by
      rw [Metric.mem_ball, dist_zero_right, hi, hζ_norm i] at hw
      exact lt_irrefl 1 hw
    simp only [R_ext, hnot, ↓reduceDIte]
  have hR_ext_local : ∀ i : Fin τ, ∀ᶠ w in 𝓝[Metric.closedBall (0 : ℂ) 1] (ζ i),
      R_ext w = (f₀ i ((ρ : ℂ) * w) - ∑ j ∈ Finset.univ.erase i, S j w) +
        hrem i (1 - w / ζ i) * (1 - w / ζ i) ^ (((M i : ℝ) + 1 - ω i : ℝ) : ℂ) := fun i ↦ by
    have hF_ev := extend_expansion_to_closedBall hρ hα_inj hα_norm hU_open hU_sub hf_diff
      hf₀ hg hexp i
    rw [eventually_nhdsWithin_iff] at hF_ev ⊢
    have hnear_ball : ∀ᶠ w in 𝓝 (ζ i), ‖1 - w / ζ i‖ < r_loc i := by
      have hcont : ContinuousAt (fun w : ℂ ↦ ‖1 - w / ζ i‖) (ζ i) := by fun_prop
      exact hcont.tendsto.eventually
        (gt_mem_nhds (by simpa [div_self (hζ_ne i)] using hr_loc_pos i))
    have hnear_other : ∀ᶠ w in 𝓝 (ζ i), ∀ j : Fin τ, j ≠ i → w ≠ ζ j :=
      eventually_all.mpr fun j ↦ by
        by_cases hji : j = i
        · exact Eventually.of_forall fun _ h ↦ absurd hji h
        · exact (isOpen_ne.eventually_mem (fun h ↦ hji (hζ_inj h.symm))).mono fun _ hw _ ↦ hw
    filter_upwards [hF_ev, hnear_ball, hnear_other] with w hwF hw_r hw_other hw_cb
    by_cases hwi : w = ζ i
    · subst hwi
      have hex : ∃ j, ζ i = ζ j := ⟨i, rfl⟩
      have hch : hex.choose = i := hζ_inj hex.choose_spec.symm
      have hp_pos : 0 < (M i : ℝ) + 1 - ω i := by
        have : (0 : ℝ) ≤ K := by positivity
        linarith [hM_gt i]
      have hR_val : R_ext (ζ i) =
          f₀ i (α i) - ∑ j ∈ Finset.univ.erase i, S j (ζ i) := by
        dsimp only [R_ext]
        rw [dite_eq_left_of_eq_true (eq_true hex), hch]
      rw [hR_val]
      dsimp only [ζ]
      rw [mul_div_cancel₀ _ hρC, div_self (hζ_ne i), sub_self,
        Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp_pos.ne'), mul_zero, add_zero]
    · have hnot : ¬ ∃ j, w = ζ j := fun ⟨j, hj⟩ ↦
        if hji : j = i then hwi (hj.trans (congrArg ζ hji)) else hw_other j hji hj
      have hα_ne : α i ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm i]; exact hρ.ne')
      have hz_ne : 1 - w / ζ i ≠ 0 :=
        Complex.slitPlane_ne_zero (unit_circle_slitPlane_of_ne (hζ_norm i) hw_cb hwi)
      have hα_prod : α i * (1 - (1 - w / ζ i)) = (ρ : ℂ) * w := by
        simp only [ζ]; field_simp [hρC, hα_ne]; ring
      have hg_w := hg_eq i (1 - w / ζ i) hw_r
      rw [hα_prod] at hg_w
      have hsum_split : ∑ j : Fin τ, S j w = S i w + ∑ j ∈ Finset.univ.erase i, S j w :=
        (Finset.add_sum_erase Finset.univ (fun j ↦ S j w) (Finset.mem_univ i)).symm
      have hS_match : ∑ k ∈ Finset.range (M i + 1),
          d i k * (1 - w / ζ i) ^ k / (1 - w / ζ i) ^ (ω i : ℂ) = S i w :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_div_assoc, ← Complex.cpow_natCast, ← Complex.cpow_sub _ _ hz_ne]
          congr 2; push_cast; ring
      have hsing_eq : g i ((ρ : ℂ) * w) / (1 - w / ζ i) ^ (ω i : ℂ) - S i w =
          hrem i (1 - w / ζ i) * (1 - w / ζ i) ^ (((M i : ℝ) + 1 - ω i : ℝ) : ℂ) := by
        rw [hg_w, add_div, Finset.sum_div, hS_match, add_sub_cancel_left, mul_comm,
          mul_div_assoc, ← Complex.cpow_natCast, ← Complex.cpow_sub _ _ hz_ne]
        congr 2; push_cast; ring
      simp only [R_ext, hnot, ↓reduceDIte, R]
      rw [hwF ⟨hw_cb, hwi⟩, hsum_split,
        show f₀ i ((ρ : ℂ) * w) + g i ((ρ : ℂ) * w) / (1 - w / ζ i) ^ (ω i : ℂ) -
          (S i w + ∑ j ∈ Finset.univ.erase i, S j w) =
          (f₀ i ((ρ : ℂ) * w) - ∑ j ∈ Finset.univ.erase i, S j w) +
            (g i ((ρ : ℂ) * w) / (1 - w / ζ i) ^ (ω i : ℂ) - S i w) by ring, hsing_eq]
  have hR_ext_cont : ContinuousOn R_ext (Metric.closedBall (0 : ℂ) 1) := by
    intro w₀ hw₀
    by_cases hw₀_range : w₀ ∈ Set.range ζ
    · obtain ⟨i, rfl⟩ := hw₀_range
      have hf₀_c : ContinuousAt (fun w : ℂ ↦ f₀ i ((ρ : ℂ) * w)) (ζ i) :=
        ContinuousAt.comp (by simpa only [ζ, mul_div_cancel₀ _ hρC] using (hf₀ i).continuousAt)
          (by fun_prop)
      have hS_other_c : ContinuousAt (fun w : ℂ ↦ ∑ j ∈ Finset.univ.erase i, S j w) (ζ i) := by
        have hcd : ContDiffAt ℂ 1 (fun w : ℂ ↦ ∑ j ∈ Finset.univ.erase i, S j w) (ζ i) := by
          have hterm : ∀ j ∈ Finset.univ.erase i, ContDiffAt ℂ 1 (S j) (ζ i) := fun j hj ↦
            ((hS_diff j).analyticAt ((hV_open j).mem_nhds
              (hV_sub j ⟨hw₀, fun h ↦ (Finset.mem_erase.mp hj).1 (hζ_inj h).symm⟩))).contDiffAt
          exact ContDiffAt.sum hterm
        exact hcd.continuousAt
      have hhrem_c : ContinuousAt (fun w : ℂ ↦ hrem i (1 - w / ζ i)) (ζ i) :=
        ContinuousAt.comp (by simpa [div_self (hζ_ne i)] using (hhrem_an i).continuousAt)
          (by fun_prop)
      have hcpow_c : ContinuousAt
          (fun w : ℂ ↦ (1 - w / ζ i) ^ (((M i : ℝ) + 1 - ω i : ℝ) : ℂ)) (ζ i) := by
        have hpos : 0 < (M i : ℝ) + 1 - ω i := by
          have : (0 : ℝ) ≤ K := by positivity
          linarith [hM_gt i]
        have h0 : (1 - ζ i / ζ i) ^ (((M i : ℝ) + 1 - ω i : ℝ) : ℂ) = 0 := by
          rw [div_self (hζ_ne i), sub_self,
            Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hpos.ne')]
        rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_tend : Tendsto (fun w : ℂ ↦ ‖1 - w / ζ i‖ ^ ((M i : ℝ) + 1 - ω i))
            (𝓝 (ζ i)) (𝓝 0) := by
          rw [← Real.zero_rpow hpos.ne']
          exact (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.comp (by
            have hc : ContinuousAt (fun w : ℂ ↦ ‖1 - w / ζ i‖) (ζ i) := by fun_prop
            simpa [div_self (hζ_ne i)] using hc.tendsto)
        exact hnorm_tend.congr fun w ↦ (Complex.norm_cpow_real _ _).symm
      exact ((hf₀_c.sub hS_other_c).add
        (hhrem_c.mul hcpow_c)).continuousWithinAt.congr_of_eventuallyEq_of_mem
        (hR_ext_local i) hw₀
    · have hR_at : ContinuousAt R w₀ :=
        (hR_W_diff.differentiableAt (hW_open.mem_nhds (hW_mem w₀ hw₀ hw₀_range))).continuousAt
      have hev_eq : R_ext =ᶠ[𝓝 w₀] R := by
        filter_upwards [((Set.finite_range ζ).isClosed.isOpen_compl).mem_nhds hw₀_range]
          with w hw
        have hnot : ¬ ∃ i, w = ζ i := fun ⟨i, hi⟩ ↦ hw ⟨i, hi.symm⟩
        simp only [R_ext, hnot, ↓reduceDIte]
      exact (hR_at.congr hev_eq.symm).continuousWithinAt
  have hφ_cd : ContDiff ℝ K (fun θ : ℝ ↦ R_ext (Complex.exp ((θ : ℂ) * Complex.I))) := by
    have hexp_mem : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 :=
      fun θ ↦ by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    have hexp_cd : ContDiff ℝ K (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) :=
      ((Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const).cexp
    rw [contDiff_iff_contDiffAt]
    intro θ₀
    by_cases hrange : Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Set.range ζ
    · obtain ⟨i, hi⟩ := hrange
      have hi' : Complex.exp ((θ₀ : ℂ) * Complex.I) = ζ i := hi.symm
      have hev_R : (fun θ : ℝ ↦ R_ext (Complex.exp ((θ : ℂ) * Complex.I))) =ᶠ[𝓝 θ₀]
          fun θ : ℝ ↦
            (f₀ i ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
              ∑ j ∈ Finset.univ.erase i, S j (Complex.exp ((θ : ℂ) * Complex.I))) +
            hrem i (1 - Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I)) *
              (1 - Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I)) ^
                (((M i : ℝ) + 1 - ω i : ℝ) : ℂ) := by
        have hloc := hR_ext_local i
        rw [eventually_nhdsWithin_iff] at hloc
        have htend : Tendsto (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (𝓝 θ₀)
            (𝓝 (ζ i)) := hi' ▸ hexp_cd.continuous.continuousAt.tendsto
        filter_upwards [htend.eventually hloc] with θ hθ
        have hsub_exp : Complex.exp ((θ : ℂ) * Complex.I) / ζ i =
            Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I) := by
          rw [← hi', ← Complex.exp_sub]; congr 1; push_cast; ring
        simpa [hsub_exp] using hθ (hexp_mem θ)
      have hf₀_at : ContDiffAt ℝ K (f₀ i) ((ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) := by
        have hval : (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) = α i := by
          rw [hi']; simp only [ζ]; exact mul_div_cancel₀ _ hρC
        rw [hval]
        exact ((hf₀ i).contDiffAt (n := (K : WithTop ℕ∞))).restrict_scalars ℝ
      have hf₀_cd : ContDiffAt ℝ K
          (fun θ : ℝ ↦ f₀ i ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ₀ :=
        hf₀_at.comp θ₀ ((contDiff_const (c := (ρ : ℂ))).mul hexp_cd).contDiffAt
      have hS_other_cd : ContDiffAt ℝ K
          (fun θ : ℝ ↦
            ∑ j ∈ Finset.univ.erase i, S j (Complex.exp ((θ : ℂ) * Complex.I))) θ₀ := by
        have hterm : ∀ j ∈ Finset.univ.erase i,
            ContDiffAt ℝ K (fun θ : ℝ ↦ S j (Complex.exp ((θ : ℂ) * Complex.I))) θ₀ := by
          intro j hj
          have hmem_Vj : Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ V j := by
            rw [hi']
            exact hV_sub j ⟨by rw [Metric.mem_closedBall, dist_zero_right, hζ_norm i],
              fun h ↦ (Finset.mem_erase.mp hj).1 (hζ_inj h).symm⟩
          have hSj_r : ContDiffAt ℝ K (S j) (Complex.exp ((θ₀ : ℂ) * Complex.I)) :=
            (((hS_diff j).analyticAt ((hV_open j).mem_nhds hmem_Vj)).contDiffAt
              (n := (K : WithTop ℕ∞))).restrict_scalars ℝ
          exact ContDiffAt.comp (g := S j) θ₀ hSj_r hexp_cd.contDiffAt
        exact ContDiffAt.sum hterm
      have hhrem_at : ContDiffAt ℝ K (hrem i)
          (1 - Complex.exp (((θ₀ - θ₀ : ℝ) : ℂ) * Complex.I)) := by
        have hval : (1 - Complex.exp (((θ₀ - θ₀ : ℝ) : ℂ) * Complex.I)) = 0 := by simp
        rw [hval]
        exact ((hhrem_an i).contDiffAt (n := (K : WithTop ℕ∞))).restrict_scalars ℝ
      have hhrem_cd : ContDiffAt ℝ K
          (fun θ : ℝ ↦ hrem i (1 - Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I))) θ₀ :=
        hhrem_at.comp θ₀ ((contDiff_const (c := (1 : ℂ))).sub
          (hexp_cd.comp (contDiff_id.sub contDiff_const))).contDiffAt
      have hpow_cd : ContDiffAt ℝ K
          (fun θ : ℝ ↦ (1 - Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I)) ^
            (((M i : ℝ) + 1 - ω i : ℝ) : ℂ)) θ₀ :=
        (contDiff_one_sub_exp_cpow (hM_gt i)).contDiffAt.comp θ₀
          (contDiff_id.sub contDiff_const).contDiffAt
      exact ((hf₀_cd.sub hS_other_cd).add (hhrem_cd.mul hpow_cd)).congr_of_eventuallyEq hev_R
    · have hR_cd : ContDiffAt ℝ K R (Complex.exp ((θ₀ : ℂ) * Complex.I)) :=
        ((hR_W_diff.analyticAt (hW_open.mem_nhds
          (hW_mem _ (hexp_mem θ₀) hrange))).contDiffAt
          (n := (K : WithTop ℕ∞))).restrict_scalars ℝ
      have hev_R : (fun θ : ℝ ↦ R_ext (Complex.exp ((θ : ℂ) * Complex.I))) =ᶠ[𝓝 θ₀]
          R ∘ fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) := by
        filter_upwards [hexp_cd.continuous.continuousAt.tendsto.eventually
          (((Set.finite_range ζ).isClosed.isOpen_compl).mem_nhds hrange)] with θ hθ
        have hnot : ¬ ∃ i, Complex.exp ((θ : ℂ) * Complex.I) = ζ i :=
          fun ⟨i, hi⟩ ↦ hθ ⟨i, hi.symm⟩
        simp only [Function.comp_apply, R_ext, hnot, ↓reduceDIte]
      exact (hR_cd.comp θ₀ hexp_cd.contDiffAt).congr_of_eventuallyEq hev_R
  exact ⟨hR_ball_diff, hR_ext_cont, hR_eq_ball, hφ_cd, hS_an0⟩

/-- **Darboux's algebraic-singularity transfer theorem (Taylor coefficients).**
Suppose `ρ > 0`, `τ > 0`, and `α : Fin τ → ℂ` are pairwise distinct points on the circle
`‖α i‖ = ρ`. Let `f : ℂ → ℂ` be holomorphic on an open set `U` containing
`closedBall 0 ρ \ range α` such that near each `α i` inside `ball 0 ρ`,
`f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ)` with `f₀ i`, `g i` analytic at `α i` and
`ω i ∉ -ℕ`. Setting `Ω = sup_i ω i`, the Taylor coefficients `iteratedDeriv n f 0 / n!` satisfy
```
iteratedDeriv n f 0 / n! -
  n⁻¹ * ∑ i, g i (α i) * n ^ (ω i) / (Γ(ω i) * α i ^ n)
= o((ρ ^ n)⁻¹ * n ^ (Ω - 1))
```
as `n → ∞`. -/
theorem darboux_isLittleO_iteratedDeriv_div_factorial
    {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 0 < τ)
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ Set.range α ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ} (hω : ∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ))
    (hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i)) (hg : ∀ i, AnalyticAt ℂ (g i) (α i))
    (hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ)) :
    (fun n : ℕ ↦
      iteratedDeriv n f 0 / (n.factorial : ℂ) - (n : ℂ)⁻¹ * ∑ i : Fin τ,
        g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
      =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ *
        (n : ℝ) ^ (Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω - 1)) := by
  classical
  let Ω : ℝ := Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω
  have hω_le : ∀ i : Fin τ, ω i ≤ Ω := fun i ↦ Finset.le_sup' ω (Finset.mem_univ i)
  let K : ℕ := max 2 (Nat.ceil (2 - Ω))
  have hK_gt : 1 - Ω < (K : ℝ) := by
    have hceil : 2 - Ω ≤ (Nat.ceil (2 - Ω) : ℝ) := Nat.le_ceil _
    have hk : (Nat.ceil (2 - Ω) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (2 - Ω))
    linarith
  let M : Fin τ → ℕ := fun i ↦ K + 2 + Nat.ceil (max 0 (ω i))
  have hM_gt : ∀ i : Fin τ, (K : ℝ) < (M i : ℝ) + 1 - ω i := fun i ↦ by
    have h1 : ω i ≤ max 0 (ω i) := le_max_right _ _
    have h2 : max 0 (ω i) ≤ (Nat.ceil (max 0 (ω i)) : ℝ) := Nat.le_ceil _
    have h3 : (M i : ℝ) = (K : ℝ) + 2 + (Nat.ceil (max 0 (ω i)) : ℝ) := by
      dsimp only [M]; push_cast; ring
    linarith
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  let ζ : Fin τ → ℂ := fun i ↦ α i / (ρ : ℂ)
  have hζ_norm : ∀ i, ‖ζ i‖ = 1 := fun i ↦ by
    rw [norm_div, hα_norm i, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_self hρ.ne']
  have hG_an : ∀ i : Fin τ, AnalyticAt ℂ (fun z : ℂ ↦ g i (α i * (1 - z))) 0 := fun i ↦
    (hg i).comp_of_eq (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)) (by simp)
  have hdecomp := fun i : Fin τ ↦ analyticAt_zero_decomp (hG_an i) (M i)
  let d : Fin τ → ℕ → ℂ := fun i ↦ (hdecomp i).choose
  let hrem : Fin τ → ℂ → ℂ := fun i ↦ (hdecomp i).choose_spec.choose
  let r_loc : Fin τ → ℝ := fun i ↦ (hdecomp i).choose_spec.choose_spec.choose
  have hr_loc_pos : ∀ i, 0 < r_loc i := fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.1
  have hd0 : ∀ i, d i 0 = g i (α i) := fun i ↦ by
    simpa using (hdecomp i).choose_spec.choose_spec.choose_spec.2.1
  have hhrem_an : ∀ i, AnalyticAt ℂ (hrem i) 0 :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.1
  have hg_eq : ∀ i : Fin τ, ∀ z : ℂ, ‖z‖ < r_loc i →
      g i (α i * (1 - z)) =
        (∑ k ∈ Finset.range (M i + 1), d i k * z ^ k) + z ^ (M i + 1) * hrem i z :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.2
  let S : Fin τ → ℂ → ℂ := fun i w ↦
    ∑ k ∈ Finset.range (M i + 1), d i k * (1 - w / ζ i) ^ (-((ω i - k : ℝ) : ℂ))
  let R : ℂ → ℂ := fun w ↦ f ((ρ : ℂ) * w) - ∑ i : Fin τ, S i w
  let R_ext : ℂ → ℂ := fun w ↦
    if h : ∃ i, w = ζ i then
      f₀ h.choose (α h.choose) - ∑ j ∈ Finset.univ.erase h.choose, S j (ζ h.choose)
    else R w
  obtain ⟨hR_ball_diff, hR_ext_cont, hR_eq_ball, hφ_cd, hS_an0⟩ :=
    boundary_remainder_regularity hρ hα_inj hα_norm hU_open hU_sub hf_diff hf₀ hg hexp
      hM_gt hr_loc_pos hhrem_an hg_eq
  let φ : ℝ → ℂ := fun θ ↦ R_ext (Complex.exp ((θ : ℂ) * Complex.I))
  have hφ_per : φ.Periodic (2 * Real.pi) := fun θ ↦ by
    dsimp only [φ]
    have hexp' : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      simpa [Complex.ofReal_add, Complex.ofReal_mul] using Complex.exp_mul_I_periodic θ
    rw [hexp']
  obtain ⟨C_bd, _, hC_bd⟩ := periodic_fourier_ibp_bound hφ_per hφ_cd
  have hR_o : (fun n : ℕ ↦ (ρ ^ n)⁻¹ * (iteratedDeriv n R 0 / (n.factorial : ℂ))) =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ * (n : ℝ) ^ (Ω - 1)) := by
    have hR_unit_o : (fun n : ℕ ↦ iteratedDeriv n R 0 / (n.factorial : ℂ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (Ω - 1)) := by
      have hR_O : (fun n : ℕ ↦ iteratedDeriv n R 0 / (n.factorial : ℂ)) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-(K : ℝ))) := by
        refine Asymptotics.IsBigO.of_bound C_bd ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_pos.mpr hn).le _),
          cauchy_coeff_eq_boundary_integral hR_ball_diff hR_ext_cont hR_eq_ball n]
        exact hC_bd n hn
      exact hR_O.trans_isLittleO (isLittleO_natCast_rpow_of_lt (by linarith : -(K : ℝ) < Ω - 1))
    have hv_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ (Ω - 1) :=
      eventually_ge_atTop 1 |>.mono fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
    refine (isLittleO_inv_pow_mul (γ := (ρ : ℂ)) hρ
      (by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]) hv_nn hR_unit_o).congr'
      (Eventually.of_forall fun n ↦ by dsimp only; push_cast; rfl) EventuallyEq.rfl
  have hS_coeff : ∀ i : Fin τ, ∀ n : ℕ,
      iteratedDeriv n (S i) 0 / (n.factorial : ℂ) =
        ∑ k ∈ Finset.range (M i + 1),
          d i k * Ring.multichoose ((ω i - k : ℝ) : ℂ) n * (ζ i ^ n)⁻¹ := fun i n ↦ by
    have hfps : HasFPowerSeriesOnBall (S i)
        (.ofScalars ℂ fun m ↦ ∑ k ∈ Finset.range (M i + 1),
          d i k * Ring.multichoose ((ω i - k : ℝ) : ℂ) m * (ζ i ^ m)⁻¹) 0 1 := by
      simpa only [ENNReal.ofReal_one] using
        hasFPowerSeriesOnBall_of_hasSum_ball zero_lt_one fun y hy ↦ by
          have hterm : ∀ k ∈ Finset.range (M i + 1),
              HasSum (fun m : ℕ ↦ (d i k * Ring.multichoose ((ω i - k : ℝ) : ℂ) m *
                (ζ i ^ m)⁻¹) * y ^ m)
                (d i k * (1 - y / ζ i) ^ (-((ω i - k : ℝ) : ℂ))) := fun k _ ↦ by
            have hy_eb : y ∈ Metric.eball (0 : ℂ) 1 := by
              rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
              exact hy
            have hb := ((hasFPowerSeriesOnBall_one_sub_div_cpow (hζ_norm i)
              ((ω i - k : ℝ) : ℂ)).hasSum hy_eb).mul_left (d i k)
            rw [zero_add] at hb
            refine hb.congr_fun fun m ↦ ?_
            rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring
          simpa only [Finset.sum_mul] using hasSum_sum hterm
    exact hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hfps n
  have hF_split : ∀ n : ℕ,
      iteratedDeriv n f 0 / (n.factorial : ℂ) =
        ((ρ : ℂ) ^ n)⁻¹ * (iteratedDeriv n R 0 / (n.factorial : ℂ)) +
          ∑ i : Fin τ, ∑ k ∈ Finset.range (M i + 1),
            d i k * Ring.multichoose ((ω i - k : ℝ) : ℂ) n * (α i ^ n)⁻¹ := fun n ↦ by
    have hzero_U : (0 : ℂ) ∈ U := by
      refine hU_sub ⟨Metric.mem_closedBall_self hρ.le, ?_⟩
      rintro ⟨i, hi⟩
      have h0 : ‖α i‖ = 0 := by rw [hi, norm_zero]
      rw [hα_norm i] at h0; exact hρ.ne' h0
    have hR_an0 : AnalyticAt ℂ R 0 :=
      hR_ball_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have hsum_an0 : AnalyticAt ℂ (∑ i : Fin τ, S i) 0 :=
      Finset.analyticAt_sum Finset.univ fun i _ ↦ hS_an0 i
    have hid_F : iteratedDeriv n (fun w ↦ f ((ρ : ℂ) * w)) 0 =
        iteratedDeriv n R 0 + ∑ i : Fin τ, iteratedDeriv n (S i) 0 := by
      have hF_eq : (fun w ↦ f ((ρ : ℂ) * w)) = R + ∑ i : Fin τ, S i :=
        funext fun w ↦ by simp [R, sub_add_cancel]
      rw [hF_eq, iteratedDeriv_add hR_an0.contDiffAt hsum_an0.contDiffAt,
        iteratedDeriv_sum fun i _ ↦ (hS_an0 i).contDiffAt]
    have hcomp := iteratedDeriv_comp_const_mul_eq hU_open hf_diff (ρ : ℂ) n 0
      (by simpa using hzero_U)
    have hcomp' : iteratedDeriv n f 0 =
        ((ρ : ℂ) ^ n)⁻¹ * iteratedDeriv n (fun w ↦ f ((ρ : ℂ) * w)) 0 := by
      rw [hcomp, mul_zero, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hρC), one_mul]
    rw [hcomp', hid_F, mul_add, add_div, mul_div_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, hS_coeff i n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow_α : ((ρ : ℂ) ^ n)⁻¹ * (ζ i ^ n)⁻¹ = (α i ^ n)⁻¹ := by
      rw [← mul_inv, ← mul_pow]; congr 2; simp only [ζ]; exact mul_div_cancel₀ _ hρC
    rw [show ((ρ : ℂ) ^ n)⁻¹ * (d i k * Ring.multichoose ((ω i - k : ℝ) : ℂ) n *
        (ζ i ^ n)⁻¹) =
        d i k * Ring.multichoose ((ω i - k : ℝ) : ℂ) n * (((ρ : ℂ) ^ n)⁻¹ * (ζ i ^ n)⁻¹) by
          ring, hpow_α]
  have hS_o : ∀ i : Fin τ,
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (M i + 1),
        d i k * Ring.multichoose ((ω i - k : ℝ) : ℂ) n * (α i ^ n)⁻¹) -
        (n : ℂ)⁻¹ * (g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n)))
        =o[atTop] (fun n : ℕ ↦ (ρ ^ n)⁻¹ * (n : ℝ) ^ (Ω - 1)) := fun i ↦ by
    have hsplit_sum : ∀ n : ℕ,
        ∑ k ∈ Finset.range (M i + 1),
          d i k * Ring.multichoose ((ω i - k : ℝ) : ℂ) n * (α i ^ n)⁻¹ =
        g i (α i) * Ring.multichoose (ω i : ℂ) n * (α i ^ n)⁻¹ +
          ∑ k ∈ Finset.range (M i),
            d i (k + 1) * Ring.multichoose ((ω i - (k + 1 : ℕ) : ℝ) : ℂ) n * (α i ^ n)⁻¹ :=
      fun n ↦ by rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, sub_zero, hd0 i]; ring
    have h0 := isLittleO_main_singular_diff hρ (hα_norm i) (g i (α i)) (hω i) (hω_le i)
    have htail :
        (fun n : ℕ ↦ ∑ k ∈ Finset.range (M i),
          d i (k + 1) * Ring.multichoose ((ω i - (k + 1 : ℕ) : ℝ) : ℂ) n * (α i ^ n)⁻¹)
          =o[atTop] (fun n : ℕ ↦ (ρ ^ n)⁻¹ * (n : ℝ) ^ (Ω - 1)) :=
      (Asymptotics.IsLittleO.sum fun k (_ : k ∈ Finset.range (M i)) ↦
        isLittleO_sub_singular_sum_term hρ (hα_norm i) (d i (k + 1)) (hω_le i) (k + 1)
          (Nat.succ_pos k)).congr' (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)
        EventuallyEq.rfl
    refine (h0.add htail).congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hsplit_sum n]; ring
  have hsum_o := Asymptotics.IsLittleO.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin τ))) ↦ hS_o i
  refine (hR_o.add hsum_o).congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_apply, hF_split n, Finset.mul_sum, Finset.sum_sub_distrib]
  have hpow_ρ : (((ρ ^ n)⁻¹ : ℝ) : ℂ) = ((ρ : ℂ) ^ n)⁻¹ := by push_cast; rfl
  rw [hpow_ρ]; ring

/-- **Darboux's algebraic-singularity transfer theorem (complex power series coefficients).**
Under the hypotheses of `darboux_isLittleO_iteratedDeriv_div_factorial`, if `a : ℕ → ℂ` satisfies
`HasSum (fun n ↦ a n * s ^ n) (f s)` in a neighborhood of `0`, then
```
a n - n⁻¹ * ∑ i, g i (α i) * n ^ (ω i) / (Γ(ω i) * α i ^ n) = o((ρ ^ n)⁻¹ * n ^ (Ω - 1))
```
as `n → ∞`. -/
theorem darboux_isLittleO_coeff_complex
    {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 0 < τ)
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ Set.range α ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ} (hω : ∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ))
    (hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i)) (hg : ∀ i, AnalyticAt ℂ (g i) (α i))
    (hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ))
    {a : ℕ → ℂ} (ha : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ a n * s ^ n) (f s)) :
    (fun n : ℕ ↦
      a n - (n : ℂ)⁻¹ * ∑ i : Fin τ,
        g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
      =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ *
        (n : ℝ) ^ (Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω - 1)) := by
  rw [Metric.eventually_nhds_iff] at ha
  obtain ⟨r₀, hr₀, hsum_ball⟩ := ha
  have hfps : HasFPowerSeriesOnBall f (.ofScalars ℂ a) 0 (ENNReal.ofReal (r₀ / 2)) :=
    hasFPowerSeriesOnBall_of_hasSum_ball (half_pos hr₀) fun y hy ↦
      hsum_ball (by simpa [dist_zero_right] using hy.trans (half_lt_self hr₀))
  have ha_eq : ∀ n : ℕ, iteratedDeriv n f 0 / (n.factorial : ℂ) = a n :=
    fun n ↦ hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hfps n
  exact (darboux_isLittleO_iteratedDeriv_div_factorial hρ hτ hα_inj hα_norm hU_open hU_sub
    hf_diff hω hf₀ hg hexp).congr'
    (Eventually.of_forall fun n ↦ by dsimp only; rw [ha_eq n]) EventuallyEq.rfl

/-- **Darboux's algebraic-singularity transfer theorem (real power series coefficients).**
Real-coefficient specialization of `darboux_isLittleO_coeff_complex`. -/
theorem darboux_isLittleO_coeff_real
    {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 0 < τ)
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ Set.range α ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ} (hω : ∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ))
    (hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i)) (hg : ∀ i, AnalyticAt ℂ (g i) (α i))
    (hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ))
    {a : ℕ → ℝ} (ha : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (a n : ℂ) * s ^ n) (f s)) :
    (fun n : ℕ ↦
      (a n : ℂ) - (n : ℂ)⁻¹ * ∑ i : Fin τ,
        g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
      =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ *
        (n : ℝ) ^ (Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω - 1)) :=
  darboux_isLittleO_coeff_complex hρ hτ hα_inj hα_norm hU_open hU_sub hf_diff hω hf₀ hg hexp ha

/-- **Single-singularity real algebraic transfer.** When `f` is holomorphic on an open
neighborhood of `closedBall 0 ρ \ {(ρ : ℂ)}` (`ρ > 0`) with local singular expansion
`f s = f₀ s + g s / (1 - s / ρ) ^ (ω : ℂ)` inside `ball 0 ρ`, `g ρ = c ≠ 0`, and `ω ∉ -ℕ`,
the real Taylor coefficients `a n` satisfy
`a ~[atTop] (fun n ↦ c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹)`. -/
theorem isEquivalent_coeff_real_of_single_algebraicSingularity
    {ρ : ℝ} (hρ : 0 < ρ) {f f₀ g : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall 0 ρ \ {(ρ : ℂ)} ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {ω c : ℝ} (hc : c ≠ 0) (hω : ∀ k : ℕ, ω ≠ -(k : ℝ))
    (hf₀ : AnalyticAt ℂ f₀ (ρ : ℂ)) (hg : AnalyticAt ℂ g (ρ : ℂ)) (hg_val : g (ρ : ℂ) = (c : ℂ))
    (hexp : ∀ᶠ s in 𝓝[Metric.ball 0 ρ] (ρ : ℂ), f s = f₀ s + g s / (1 - s / (ρ : ℂ)) ^ (ω : ℂ))
    {a : ℕ → ℝ} (ha : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (a n : ℂ) * s ^ n) (f s)) :
    a ~[atTop] (fun n : ℕ ↦ c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹) := by
  let α : Fin 1 → ℂ := fun _ ↦ (ρ : ℂ)
  have hα_inj : Function.Injective α := fun i j _ ↦ Subsingleton.elim i j
  have hα_norm : ∀ i, ‖α i‖ = ρ := fun _ ↦ by
    simp [α, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hU_sub' : Metric.closedBall 0 ρ \ Set.range α ⊆ U := by
    simpa [α, Set.range_const] using hU_sub
  have ho := darboux_isLittleO_coeff_real hρ zero_lt_one hα_inj hα_norm hU_open hU_sub' hf_diff
    (fun _ ↦ hω) (fun _ ↦ hf₀) (fun _ ↦ hg) (fun _ ↦ hexp) ha
  have hsup : Finset.univ.sup' ⟨⟨0, zero_lt_one⟩, Finset.mem_univ _⟩ (fun _ : Fin 1 ↦ ω) = ω := by
    simp [Finset.univ_unique]
  rw [hsup] at ho
  have hcΓ : c / Real.Gamma ω ≠ 0 := div_ne_zero hc (Real.Gamma_ne_zero hω)
  have hho : (fun n : ℕ ↦ a n - c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ * (n : ℝ) ^ (ω - 1)) := by
    rw [Asymptotics.isLittleO_iff] at ho ⊢
    intro ε hε
    filter_upwards [ho hε, eventually_ge_atTop 1] with n hn hge1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm_eq : (n : ℂ)⁻¹ * ∑ i : Fin 1,
          g (α i) * (n : ℂ) ^ (ω : ℂ) / (Complex.Gamma (ω : ℂ) * α i ^ n) =
        ((c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹ : ℝ) : ℂ) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, α, hg_val]
      have hcpow : (n : ℂ)⁻¹ * (n : ℂ) ^ (ω : ℂ) = (((n : ℝ) ^ (ω - 1) : ℝ) : ℂ) := by
        conv_lhs => rw [show (ω : ℂ) = ((ω - 1 : ℝ) : ℂ) + 1 by push_cast; ring]
        rw [Complex.cpow_add _ _ hn_ne, Complex.cpow_one, mul_left_comm,
          inv_mul_cancel₀ hn_ne, mul_one]
        simpa using (Complex.ofReal_cpow hn_pos.le (ω - 1)).symm
      push_cast
      rw [← Complex.Gamma_ofReal, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      calc (n : ℂ)⁻¹ * ((c : ℂ) * (n : ℂ) ^ (ω : ℂ) * ((Complex.Gamma (ω : ℂ))⁻¹ *
            ((ρ : ℂ) ^ n)⁻¹))
          = (c : ℂ) * (Complex.Gamma (ω : ℂ))⁻¹ * ((n : ℂ)⁻¹ * (n : ℂ) ^ (ω : ℂ)) *
              ((ρ : ℂ) ^ n)⁻¹ := by ring
        _ = (c : ℂ) * (Complex.Gamma (ω : ℂ))⁻¹ * (((n : ℝ) ^ (ω - 1) : ℝ) : ℂ) *
              ((ρ : ℂ) ^ n)⁻¹ := by rw [hcpow]
    rw [hterm_eq, ← Complex.ofReal_sub, Complex.norm_real] at hn
    exact hn
  refine hho.trans_isBigO (Asymptotics.IsBigO.of_bound ‖(c / Real.Gamma ω)⁻¹‖ ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrhs_nn : 0 ≤ (ρ ^ n)⁻¹ * (n : ℝ) ^ (ω - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [Real.norm_of_nonneg hrhs_nn,
    show c / Real.Gamma ω * (n : ℝ) ^ (ω - 1) * (ρ ^ n)⁻¹ =
      (c / Real.Gamma ω) * ((ρ ^ n)⁻¹ * (n : ℝ) ^ (ω - 1)) by ring,
    norm_mul, Real.norm_of_nonneg hrhs_nn, ← mul_assoc, ← norm_mul,
    inv_mul_cancel₀ hcΓ, norm_one, one_mul]

/-- **Non-vacuity witness for multi-singularity Darboux transfer.** For `τ = 2`, `ρ = 1`,
`α = ![1, -1]`, `ω = ![1 / 2, 1 / 3]`, and
`f s = (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ))`,
all hypotheses and the conclusion of `darboux_isLittleO_iteratedDeriv_div_factorial` hold
simultaneously. -/
theorem exists_darboux_transfer_witness :
    let α : Fin 2 → ℂ := ![1, -1]
    let ω : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    let f : ℂ → ℂ := fun s ↦ (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ))
    ∃ (U : Set ℂ) (f₀ g : Fin 2 → ℂ → ℂ),
      IsOpen U ∧ Metric.closedBall (0 : ℂ) 1 \ Set.range α ⊆ U ∧
      DifferentiableOn ℂ f U ∧
      Function.Injective α ∧ (∀ i, ‖α i‖ = 1) ∧
      (∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ)) ∧
      (∀ i, AnalyticAt ℂ (f₀ i) (α i)) ∧ (∀ i, AnalyticAt ℂ (g i) (α i)) ∧
      (∀ i, ∀ᶠ s in 𝓝[Metric.ball (0 : ℂ) 1] (α i),
        f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ)) ∧
      ((fun n : ℕ ↦
        iteratedDeriv n f 0 / (n.factorial : ℂ) - (n : ℂ)⁻¹ * ∑ i : Fin 2,
          g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
        =o[atTop]
        (fun n : ℕ ↦ ((1 : ℝ) ^ n)⁻¹ *
          (n : ℝ) ^ (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ ω - 1))) := by
  dsimp only
  let α : Fin 2 → ℂ := ![1, -1]
  let ω : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  let f : ℂ → ℂ := fun s ↦ (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ))
  let U : Set ℂ := {s : ℂ | 1 - s ∈ Complex.slitPlane ∧ 1 + s ∈ Complex.slitPlane}
  let f₀ : Fin 2 → ℂ → ℂ :=
    ![fun s ↦ 2 * (1 + s) ^ (-(1 / 3 : ℂ)), fun s ↦ (1 - s) ^ (-(1 / 2 : ℂ))]
  let g : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]
  have hU_open : IsOpen U := (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
    (Complex.isOpen_slitPlane.preimage (by fun_prop))
  have hU_sub : Metric.closedBall (0 : ℂ) 1 \ Set.range α ⊆ U := fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · simpa using unit_circle_slitPlane_of_ne (by simp : ‖(1 : ℂ)‖ = 1) hs.1
        (fun h ↦ hs.2 ⟨0, by simp [α, h]⟩)
    · simpa [div_neg, div_one, sub_neg_eq_add] using
        unit_circle_slitPlane_of_ne (by simp : ‖(-1 : ℂ)‖ = 1) hs.1
          (fun h ↦ hs.2 ⟨1, by simp [α, h]⟩)
  have hf_diff : DifferentiableOn ℂ f U :=
    (((differentiableOn_const 1).sub differentiableOn_id).cpow_const (s := U)
      fun _ hs ↦ hs.1).add
      ((((differentiableOn_const 1).add differentiableOn_id).cpow_const (s := U)
        fun _ hs ↦ hs.2).const_mul 2)
  have hα_inj : Function.Injective α := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [α] at h)
  have hα_norm : ∀ i, ‖α i‖ = 1 := fun i ↦ by fin_cases i <;> simp [α]
  have hω : ∀ i, ∀ k : ℕ, ω i ≠ -(k : ℝ) := fun i k hk ↦ by
    fin_cases i <;> simp [ω] at hk <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf₀ : ∀ i, AnalyticAt ℂ (f₀ i) (α i) := fun i ↦ by
    fin_cases i
    · refine ((((differentiableOn_const 1).add differentiableOn_id).cpow_const
        (s := Metric.ball (1 : ℂ) 1) fun s hs ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ?_)).const_mul
          2).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hre : |(s - 1).re| < 1 :=
        (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hs)
      change 0 < (1 + s).re; have : (1 + s).re = 2 + (s - 1).re := by simp; ring
      linarith [neg_lt_of_abs_lt hre]
    · refine (((differentiableOn_const 1).sub differentiableOn_id).cpow_const
        (s := Metric.ball (-1 : ℂ) 1) fun s hs ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
          ).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hre : |(s - (-1)).re| < 1 :=
        (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hs)
      change 0 < (1 - s).re; have : (1 - s).re = 2 - (s - (-1)).re := by simp; ring
      linarith [lt_of_abs_lt hre]
  have hg : ∀ i, AnalyticAt ℂ (g i) (α i) := fun i ↦ by fin_cases i <;> exact analyticAt_const
  have hexp : ∀ i, ∀ᶠ s in 𝓝[Metric.ball (0 : ℂ) 1] (α i),
      f s = f₀ i s + g i s / (1 - s / α i) ^ (ω i : ℂ) := fun i ↦ Eventually.of_forall fun s ↦ by
    fin_cases i
    · change (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ)) =
        2 * (1 + s) ^ (-(1 / 3 : ℂ)) + 1 / (1 - s / 1) ^ ((1 / 2 : ℝ) : ℂ)
      rw [div_one, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring, Complex.cpow_neg, one_div]
      ring
    · change (1 - s) ^ (-(1 / 2 : ℂ)) + 2 * (1 + s) ^ (-(1 / 3 : ℂ)) =
        (1 - s) ^ (-(1 / 2 : ℂ)) + 2 / (1 - s / (-1)) ^ ((1 / 3 : ℝ) : ℂ)
      rw [div_neg, div_one, sub_neg_eq_add, show ((1 / 3 : ℝ) : ℂ) = 1 / 3 by push_cast; ring]
      congr 1; rw [Complex.cpow_neg, ← div_eq_mul_inv]
  exact ⟨U, f₀, g, hU_open, hU_sub, hf_diff, hα_inj, hα_norm, hω, hf₀, hg, hexp,
    darboux_isLittleO_iteratedDeriv_div_factorial zero_lt_one (by norm_num) hα_inj hα_norm
      hU_open hU_sub hf_diff hω hf₀ hg hexp⟩

end Combinatorics.Analytic
