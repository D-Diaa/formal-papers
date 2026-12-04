module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation
public import PaperLib.Analysis.Asymptotics.GevreyBorel.SokalDisk

import PaperLib.Analysis.Asymptotics.GevreyBorel.BromwichInversion
import PaperLib.Analysis.Asymptotics.GevreyBorel.StripBorel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Nevanlinna–Sokal Theorem and Quasianalytic Uniqueness

This module proves the uniform-in-parameter and single-function Nevanlinna–Sokal theorems
(`nevanlinna_sokal_uniform`, `nevanlinna_sokal`) under standard Lean axioms by gluing local Taylor
series of the regularized Bromwich transform along $[0, \infty)$ across `borelSausage K⁻¹` and
invoking exact Borel–Laplace reconstruction on `sokalDisk R`, together with quasianalytic
uniqueness and geometric/Euler sharpness witnesses.

## Main declarations

- `Asymptotics.nevanlinna_sokal_uniform`: uniform-in-parameter analytic Borel continuation to
  `borelSausage K⁻¹`, sub-sausage exponential bounds, strip Borel representations, and exact
  Borel–Laplace reconstruction on `sokalDisk R`.
- `Asymptotics.nevanlinna_sokal`: single-function Nevanlinna–Sokal theorem on `sokalDisk R`.
- `Asymptotics.eqOn_zero_sokalDisk_of_hasSokalRemainderBound_zero`,
  `Asymptotics.eqOn_sokalDisk_of_hasSokalRemainderBound`: quasianalytic vanishing and uniqueness of
  Gevrey-$1$ Borel sums on `sokalDisk R`.
- `Asymptotics.hasSokalRemainderBound_inv_one_add`,
  `Asymptotics.hasSokalRemainderBound_borelLaplaceSumℂ_euler`,
  `Asymptotics.euler_sharpness_borelSausage`: base-case witness and Euler sharpness showing
  optimality of `borelSausage K⁻¹`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-! ### 1. Analytic Gluing of the Bromwich Transform on the Borel Sausage -/

private abbrev BHyp (R C K : ℝ) (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  0 < R ∧ 0 ≤ C ∧ 0 < K ∧ DifferentiableOn ℂ f (sokalDisk R) ∧
    HasSokalRemainderBound R C K 0 f c

section BorelGluing
variable {R C K : ℝ} {f : ℂ → ℂ} {c : ℕ → ℂ}

private lemma re_le_norm (ζ : ℂ) : ζ.re ≤ ‖ζ‖ :=
  (le_abs_self _).trans (Complex.abs_re_le_norm ζ)

private lemma frequently_ofReal_add_nhdsWithin (xm δ₀ : ℝ) (hδ₀ : 0 < δ₀) (P : ℂ → Prop)
    (hP : ∀ η : ℝ, 0 < η → η < δ₀ → P (((xm + η : ℝ) : ℂ))) :
    ∃ᶠ w in 𝓝[≠] (xm : ℂ), P w := by
  rw [Filter.frequently_iff]; intro S hS
  obtain ⟨ε, hε, hS_sub⟩ := Metric.mem_nhdsWithin_iff.mp hS
  let η : ℝ := min (ε / 2) (δ₀ / 2); have hη : 0 < η := lt_min (half_pos hε) (half_pos hδ₀)
  refine ⟨((xm + η : ℝ) : ℂ), hS_sub ⟨?_, by simp [hη.ne']⟩,
    hP η hη (by linarith [min_le_right (ε / 2) (δ₀ / 2)])⟩
  rw [Metric.mem_ball, Complex.dist_eq, show ((xm + η : ℝ) : ℂ) - (xm : ℂ) = (η : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hη.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

private noncomputable def borelCoeffConst (C K a : ℝ) : ℝ :=
  C * (1 + K / a + K ^ 2 / (2 * a ^ 2))

private noncomputable def borelCoeff (f : ℂ → ℂ) (c : ℕ → ℂ) (a x₀ : ℝ) (m : ℕ) : ℂ :=
  if x₀ ≤ 0 then c m / (m.factorial : ℂ)
  else iteratedDeriv m (bromwichBorel f c a) x₀ / (m.factorial : ℂ)

private lemma norm_borelCoeff_le (h : BHyp R C K f c)
    {a x₀ : ℝ} (ha : R⁻¹ < a) (hx₀ : 0 ≤ x₀) (m : ℕ) : ‖borelCoeff f c a x₀ m‖ ≤
      borelCoeffConst C K a * ((m + 1 : ℝ) * (m + 2 : ℝ)) * K ^ m * Real.exp (a * x₀) := by
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h
  have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  rcases hx₀.eq_or_lt with rfl | hx_pos
  · unfold borelCoeff borelCoeffConst
    simp only [le_refl, ↓reduceIte, norm_div, Complex.norm_natCast, mul_zero, Real.exp_zero,
      mul_one]
    have hc := coeff_bound_of_hasSokalRemainderBound hR hC hK hf_rem (Nat.zero_le m)
    have h1a : (1 : ℝ) ≤ 1 + K / a + K ^ 2 / (2 * a ^ 2) := by
      have : 0 ≤ K / a + K ^ 2 / (2 * a ^ 2) := by positivity
      linarith
    have hm12 : (1 : ℝ) ≤ (m + 1 : ℝ) * (m + 2 : ℝ) := by nlinarith
    exact ((div_le_iff₀ hm_fac).mpr hc).trans (mul_le_mul_of_nonneg_right
      (mul_assoc C _ _ ▸ le_mul_of_one_le_right hC (one_le_mul_of_one_le_of_one_le h1a hm12))
      (by positivity))
  · unfold borelCoeff borelCoeffConst
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_pos), norm_div,
      Complex.norm_natCast, div_le_iff₀ hm_fac]
    exact (norm_iteratedDeriv_bromwichBorel_le hR hC hK hf_holo hf_rem ha hx₀ m).trans_eq
      (by ring)

private lemma norm_sub_taylor_sum_le_of_lt {g : ℝ → ℂ} {U : Set ℝ} {u₀ u B : ℝ} (hU : IsOpen U)
    (hsub : Icc u₀ u ⊆ U) (hlt : u₀ < u) (n : ℕ) (hcd : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) g U)
    (hbd : ∀ y ∈ Icc u₀ u, ‖iteratedDeriv (n + 1) g y‖ ≤ B) :
    ‖g u - ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k g u₀ / (k.factorial : ℂ)) * ((u - u₀ : ℝ) : ℂ) ^ k‖ ≤
      B * (u - u₀) ^ (n + 1) / (n.factorial : ℝ) := by
  have hud : UniqueDiffOn ℝ (Icc u₀ u) := uniqueDiffOn_Icc hlt
  have hit : ∀ k ≤ n + 1, ∀ y ∈ Icc u₀ u,
      iteratedDerivWithin k g (Icc u₀ u) y = iteratedDeriv k g y := fun k hk y hy ↦
    iteratedDerivWithin_eq_iteratedDeriv hud
      ((hcd.of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds (hsub hy))) hy
  have hrem := taylor_mean_remainder_bound (by simpa using hcd.mono hsub)
    (right_mem_Icc.mpr hlt.le) fun y hy ↦ by rw [hit (n + 1) le_rfl y hy]; exact hbd y hy
  refine (le_of_eq ?_).trans hrem
  congr 2; rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hit k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (Nat.le_succ n)) u₀
    (left_mem_Icc.mpr hlt.le), Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_pow, div_eq_mul_inv]; ring

private lemma summable_quad_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℝ) * (m + 2 : ℝ)) * r ^ m) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((m : ℝ) - 1 / 2)] :
      (m + 1 : ℝ) * (m + 2 : ℝ) ≤ 4 * (m : ℝ) ^ 2 + 4) (by positivity))
    ((((summable_pow_mul_geometric_of_norm_lt_one 2 (r := r)
      (by rwa [Real.norm_of_nonneg hr0])).mul_left 4).add
        ((summable_geometric_of_lt_one hr0 hr1).mul_left 4)).congr fun m ↦ by ring)

private lemma hasSum_taylor_bromwichBorel (h : BHyp R C K f c)
    {a x₀ x : ℝ} (ha : R⁻¹ < a) (hx₀ : 0 < x₀) (hx : 0 < x) (hdist : |x - x₀| < K⁻¹) :
    HasSum (fun m : ℕ ↦ borelCoeff f c a x₀ m * ((x : ℂ) - (x₀ : ℂ)) ^ m)
      (bromwichBorel f c a x) := by
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h; have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  let r : ℝ := K * |x - x₀|; have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (mul_lt_mul_of_pos_left hdist hK).trans_eq (mul_inv_cancel₀ hK.ne')
  have hcoeff (m : ℕ) :
      borelCoeff f c a x₀ m = iteratedDeriv m (bromwichBorel f c a) x₀ / (m.factorial : ℂ) := by
    simp [borelCoeff, not_le.mpr hx₀]
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · let M₁ : ℝ := borelCoeffConst C K a * Real.exp (a * max x x₀)
    have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; unfold borelCoeffConst; positivity
    have hbound_succ (n : ℕ) : ‖bromwichBorel f c a x - ∑ k ∈ Finset.range (n + 1),
          borelCoeff f c a x₀ k * ((x : ℂ) - (x₀ : ℂ)) ^ k‖ ≤
        6 * M₁ * (((n + 1 : ℕ) : ℝ) ^ 3 * r ^ (n + 1)) := by
      let B : ℝ := M₁ * ((n + 2 : ℝ) * (n + 3 : ℝ)) * K ^ (n + 1) * ((n + 1).factorial : ℝ)
      have hderiv_bd : ∀ y ∈ Icc (min x x₀) (max x x₀),
          ‖iteratedDeriv (n + 1) (bromwichBorel f c a) y‖ ≤ B := fun y hy ↦ by
        have hy_pos : 0 < y := (lt_min hx hx₀).trans_le hy.1
        refine (norm_iteratedDeriv_bromwichBorel_le hR hC hK hf_holo hf_rem ha hy_pos.le
          (n + 1)).trans ?_
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hy.2 ha_pos.le)) (by positivity)).trans_eq ?_
        dsimp [B, M₁, borelCoeffConst]; push_cast; ring
      have hstep : ‖bromwichBorel f c a x - ∑ k ∈ Finset.range (n + 1),
            (iteratedDeriv k (bromwichBorel f c a) x₀ / (k.factorial : ℂ)) *
              ((x - x₀ : ℝ) : ℂ) ^ k‖ ≤ B * |x - x₀| ^ (n + 1) / (n.factorial : ℝ) := by
        rcases lt_trichotomy x₀ x with hlt | rfl | hgt
        · rw [abs_of_pos (sub_pos.mpr hlt)]
          exact norm_sub_taylor_sum_le_of_lt isOpen_Ioi (fun y hy ↦ hx₀.trans_le hy.1) hlt n
            (contDiffOn_bromwichBorel hR hC hK hf_holo hf_rem ha (n + 1)) fun y hy ↦
              hderiv_bd y ⟨(min_le_right _ _).trans hy.1, hy.2.trans (by rw [max_eq_left hlt.le])⟩
        · have hB_nn : 0 ≤ B := by dsimp [B]; positivity
          simp [sub_self, zero_pow (Nat.succ_ne_zero n), Finset.sum_range_succ']
        · have hcd_neg : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
              (fun u : ℝ ↦ bromwichBorel f c a (-u)) {u : ℝ | -u ∈ Ioi (0 : ℝ)} :=
            (contDiffOn_bromwichBorel hR hC hK hf_holo hf_rem ha (n + 1)).comp
              contDiff_neg.contDiffOn fun _ hu ↦ hu
          have h1 := norm_sub_taylor_sum_le_of_lt (isOpen_Ioi.preimage continuous_neg)
            (fun u hu ↦ show 0 < -u by linarith [hu.2]) (neg_lt_neg hgt) n hcd_neg fun u hu ↦ by
              rw [iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              exact hderiv_bd (-u) ⟨by rw [min_eq_left hgt.le]; linarith [hu.2],
                by rw [max_eq_right hgt.le]; linarith [hu.1]⟩
          have hsum_eq : (∑ k ∈ Finset.range (n + 1),
              (iteratedDeriv k (fun u : ℝ ↦ bromwichBorel f c a (-u)) (-x₀) /
                (k.factorial : ℂ)) * ((-x - -x₀ : ℝ) : ℂ) ^ k) =
              ∑ k ∈ Finset.range (n + 1),
                (iteratedDeriv k (bromwichBorel f c a) x₀ / (k.factorial : ℂ)) *
                  ((x - x₀ : ℝ) : ℂ) ^ k := Finset.sum_congr rfl fun k _ ↦ by
            rw [iteratedDeriv_comp_neg, neg_neg, Complex.real_smul]; push_cast
            have hneg :
                (-(x : ℂ) - -(x₀ : ℂ)) ^ k = (-1 : ℂ) ^ k * ((x : ℂ) - (x₀ : ℂ)) ^ k := by
              rw [← mul_pow]; congr 1; ring
            have h1k : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
            rw [hneg]; linear_combination (iteratedDeriv k (bromwichBorel f c a) x₀ /
              (k.factorial : ℂ)) * ((x : ℂ) - (x₀ : ℂ)) ^ k * h1k
          rwa [neg_neg, hsum_eq, show -x - -x₀ = |x - x₀| by
            rw [abs_of_neg (sub_neg.mpr hgt)]; ring] at h1
      rw [show (∑ k ∈ Finset.range (n + 1),
          borelCoeff f c a x₀ k * ((x : ℂ) - (x₀ : ℂ)) ^ k) =
        ∑ k ∈ Finset.range (n + 1),
          (iteratedDeriv k (bromwichBorel f c a) x₀ / (k.factorial : ℂ)) *
            ((x - x₀ : ℝ) : ℂ) ^ k from
        Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k, Complex.ofReal_sub]]
      refine hstep.trans <| (le_of_eq (by
        dsimp [B, r]; rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast
        field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero])).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (n : ℝ)] :
          (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) ≤ 6 * (n + 1 : ℝ) ^ 3) hM₁_nn)
          (pow_nonneg hr_nn (n + 1))).trans_eq (by push_cast; ring)
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by rw [norm_sub_rev]; exact hbound_succ n)
      (((summable_pow_mul_geometric_of_norm_lt_one 3 (r := r)
        (by rwa [Real.norm_of_nonneg hr_nn])).mul_left (6 * M₁)).tendsto_atTop_zero.comp
        (tendsto_add_atTop_nat 1))
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_quad_mul_pow hr_nn hr_lt).mul_left (borelCoeffConst C K a * Real.exp (a * x₀)))
    rw [norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (norm_borelCoeff_le h ha hx₀.le m)
      (by positivity)).trans_eq (by dsimp [r]; rw [mul_pow]; ring)

private lemma borelCoeff_eq_of_gt (h : BHyp R C K f c)
    {a₁ a₂ : ℝ} (ha₁ : R⁻¹ < a₁) (ha₂ : R⁻¹ < a₂) (x₀ : ℝ) (m : ℕ) :
    borelCoeff f c a₁ x₀ m = borelCoeff f c a₂ x₀ m := by
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h
  unfold borelCoeff; split_ifs with hlt; · rfl
  · rw [show bromwichBorel f c a₁ = bromwichBorel f c a₂ from
      funext fun x ↦ bromwichBorel_eq_of_gt hR hC hK hf_holo hf_rem ha₁ ha₂ x]

private lemma tsum_quad_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℕ, ((m + 1 : ℝ) * (m + 2 : ℝ)) * r ^ m) ≤ 2 / (1 - r) ^ 3 := by
  have hpos : 0 < (1 - r) ^ 3 := pow_pos (sub_pos.mpr hr1) 3
  refine (summable_quad_mul_pow hr0 hr1).tsum_le_of_sum_range_le fun N ↦ ?_
  rw [le_div_iff₀ hpos, Finset.sum_mul]
  let P : ℕ → ℝ := fun m ↦ ((1 - r) ^ 2 * (m : ℝ) ^ 2 + (1 - r) * (3 - r) * (m : ℝ) + 2) * r ^ m
  have hstep : ∀ m : ℕ, ((m + 1 : ℝ) * (m + 2 : ℝ)) * r ^ m * (1 - r) ^ 3 = P m - P (m + 1) :=
    fun m ↦ by dsimp [P]; rw [pow_succ r m]; push_cast; ring
  have hPN : 0 ≤ P N := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _)
    (sq_nonneg _)) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg N)))
      zero_le_two) (pow_nonneg hr0 N)
  rw [Finset.sum_congr rfl fun m _ ↦ hstep m, Finset.sum_range_sub']
  have hP0 : P 0 = 2 := by simp [P]
  linarith

private noncomputable def localBorelSeries (R : ℝ) (f : ℂ → ℂ) (c : ℕ → ℂ) (x₀ : ℝ) (t : ℂ) : ℂ :=
  ∑' m : ℕ, borelCoeff f c (R⁻¹ + 1) x₀ m * (t - (x₀ : ℂ)) ^ m

private lemma summable_norm_localBorelSeries (h : BHyp R C K f c)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {t : ℂ} (ht : t ∈ Metric.ball (x₀ : ℂ) K⁻¹) :
    Summable fun m : ℕ ↦ ‖borelCoeff f c (R⁻¹ + 1) x₀ m * (t - (x₀ : ℂ)) ^ m‖ := by
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h; rw [Metric.mem_ball, Complex.dist_eq] at ht
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_quad_mul_pow (by positivity)
      ((mul_lt_mul_of_pos_left ht hK).trans_eq (mul_inv_cancel₀ hK.ne'))).mul_left
        (borelCoeffConst C K (R⁻¹ + 1) * Real.exp ((R⁻¹ + 1) * x₀)))
  rw [norm_mul, norm_pow]; exact (mul_le_mul_of_nonneg_right (norm_borelCoeff_le h
    (lt_add_of_pos_right R⁻¹ zero_lt_one) hx₀ m) (by positivity)).trans_eq (by rw [mul_pow]; ring)

private lemma differentiableOn_localBorelSeries (h : BHyp R C K f c) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    DifferentiableOn ℂ (localBorelSeries R f c x₀) (Metric.ball (x₀ : ℂ) K⁻¹) := by
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h; intro t₀ ht₀
  have ht₀_lt : ‖t₀ - (x₀ : ℂ)‖ < K⁻¹ := by simpa [Metric.mem_ball, Complex.dist_eq] using ht₀
  let ρ : ℝ := (‖t₀ - (x₀ : ℂ)‖ + K⁻¹) / 2
  have hρ_lt : ρ < K⁻¹ := by dsimp [ρ]; linarith
  have hdiff_ρ : DifferentiableOn ℂ (localBorelSeries R f c x₀) (Metric.ball (x₀ : ℂ) ρ) :=
    Complex.differentiableOn_tsum_of_summable_norm ((summable_quad_mul_pow (by positivity)
      ((mul_lt_mul_of_pos_left hρ_lt hK).trans_eq (mul_inv_cancel₀ hK.ne'))).mul_left
        (borelCoeffConst C K (R⁻¹ + 1) * Real.exp ((R⁻¹ + 1) * x₀)))
      (fun m ↦ by fun_prop) Metric.isOpen_ball fun m w hw ↦ by
        rw [Metric.mem_ball, Complex.dist_eq] at hw; rw [norm_mul, norm_pow]
        exact (mul_le_mul (norm_borelCoeff_le h
          (lt_add_of_pos_right R⁻¹ zero_lt_one) hx₀ m) (pow_le_pow_left₀ (norm_nonneg _) hw.le m)
            (by positivity) (by unfold borelCoeffConst; positivity)).trans_eq
          (by rw [mul_pow]; ring)
  exact (hdiff_ρ.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, Complex.dist_eq]; dsimp [ρ]; linarith))).differentiableWithinAt

private lemma localBorelSeries_ofReal_eq (h : BHyp R C K f c)
    {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : 0 < x) (hdist : |x - x₀| < K⁻¹) :
    localBorelSeries R f c x₀ (x : ℂ) = bromwichBorel f c (R⁻¹ + 1) x := by
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h
  have ha₀ : R⁻¹ < R⁻¹ + 1 := lt_add_of_pos_right R⁻¹ zero_lt_one
  rcases hx₀.eq_or_lt with rfl | hx₀_pos
  · refine HasSum.tsum_eq ?_
    convert bromwichBorel_hasSum_on_Ico hR hC hK hf_holo hf_rem ha₀ hx.le
      (by rwa [sub_zero, abs_of_pos hx] at hdist) using 1
    ext m; simp only [borelCoeff, le_refl, ↓reduceIte, Complex.ofReal_zero, sub_zero]; ring
  · exact (hasSum_taylor_bromwichBorel h ha₀ hx₀_pos hx hdist).tsum_eq

private lemma eqOn_localBorelSeries (h : BHyp R C K f c)
    {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) :
    EqOn (localBorelSeries R f c x₀) (localBorelSeries R f c x₁)
      (Metric.ball (x₀ : ℂ) K⁻¹ ∩ Metric.ball (x₁ : ℂ) K⁻¹) := by
  by_cases hxx : x₀ = x₁; · subst hxx; exact fun _ _ ↦ rfl
  let U : Set ℂ := Metric.ball (x₀ : ℂ) K⁻¹ ∩ Metric.ball (x₁ : ℂ) K⁻¹
  rcases U.eq_empty_or_nonempty with hemp | ⟨w, hw₀, hw₁⟩
  · change EqOn _ _ U; rw [hemp]; exact eqOn_empty _ _
  have hsum_pos : 0 < x₀ + x₁ := by by_contra! h; exact hxx (by linarith)
  rw [Metric.mem_ball, Complex.dist_eq] at hw₀ hw₁
  have hgap : |x₀ - x₁| / 2 < K⁻¹ := by
    have htri : |x₀ - x₁| ≤ ‖w - (x₀ : ℂ)‖ + ‖w - (x₁ : ℂ)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
        show (x₀ : ℂ) - (x₁ : ℂ) = (w - (x₁ : ℂ)) - (w - (x₀ : ℂ)) by ring]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith
  let xm : ℝ := (x₀ + x₁) / 2
  have hxm0 : |xm - x₀| = |x₀ - x₁| / 2 := by
    rw [show xm - x₀ = -(x₀ - x₁) / 2 by dsimp [xm]; ring, abs_div, abs_neg, abs_two]
  have hxm1 : |xm - x₁| = |x₀ - x₁| / 2 := by
    rw [show xm - x₁ = (x₀ - x₁) / 2 by dsimp [xm]; ring, abs_div, abs_two]
  have hmem_ball : ∀ y : ℝ, |xm - y| = |x₀ - x₁| / 2 → (xm : ℂ) ∈ Metric.ball (y : ℂ) K⁻¹ :=
    fun y hy ↦ by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, hy]; exact hgap
  have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (((differentiableOn_localBorelSeries h hx₀).mono inter_subset_left).analyticOnNhd hU_open)
    (((differentiableOn_localBorelSeries h hx₁).mono inter_subset_right).analyticOnNhd hU_open)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ⟨hmem_ball _ hxm0,
      hmem_ball _ hxm1⟩ (frequently_ofReal_add_nhdsWithin xm (K⁻¹ - |x₀ - x₁| / 2) (by linarith) _
      fun η hη hη_lt ↦ ?_)
  have hy_bd : ∀ y : ℝ, |xm - y| = |x₀ - x₁| / 2 → |xm + η - y| < K⁻¹ := fun y hy ↦ by
    rw [show xm + η - y = (xm - y) + η by ring]
    linarith [abs_add_le (xm - y) η, hy, abs_of_pos hη]
  rw [localBorelSeries_ofReal_eq h hx₀ (add_pos (half_pos hsum_pos) hη) (hy_bd _ hxm0),
    localBorelSeries_ofReal_eq h hx₁ (add_pos (half_pos hsum_pos) hη) (hy_bd _ hxm1)]

private noncomputable def nevanlinnaBorel (R : ℝ) (f : ℂ → ℂ) (c : ℕ → ℂ) (t : ℂ) : ℂ :=
  localBorelSeries R f c (max t.re 0) t

private lemma nevanlinnaBorel_eq_localBorelSeries (h : BHyp R C K f c)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {t : ℂ} (ht : t ∈ Metric.ball (x₀ : ℂ) K⁻¹) :
    nevanlinnaBorel R f c t = localBorelSeries R f c x₀ t := by
  have hmax : t ∈ Metric.ball ((max t.re 0 : ℝ) : ℂ) K⁻¹ := by
    rw [Metric.mem_ball, Complex.dist_eq] at ht ⊢
    exact (mem_borelSausage_iff_norm_sub_max.mp (mem_borelSausage_iff.mpr ⟨x₀, hx₀, ht⟩)).2
  exact eqOn_localBorelSeries h (le_max_right _ _) hx₀ ⟨hmax, ht⟩

private lemma differentiableOn_nevanlinnaBorel (h : BHyp R C K f c) :
    DifferentiableOn ℂ (nevanlinnaBorel R f c) (borelSausage K⁻¹) := by
  intro t ht
  obtain ⟨x₀, hx₀, ht'⟩ := mem_borelSausage_iff.mp ht
  have hmem : t ∈ Metric.ball (x₀ : ℂ) K⁻¹ := by rwa [Metric.mem_ball, Complex.dist_eq]
  have hd := (differentiableOn_localBorelSeries h hx₀).differentiableAt
    (Metric.isOpen_ball.mem_nhds hmem)
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw using
    nevanlinnaBorel_eq_localBorelSeries h hx₀ hw

private lemma hasSum_nevanlinnaBorel_ball (h : BHyp R C K f c)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) K⁻¹) :
    HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℂ)) * c k) (nevanlinnaBorel R f c t) := by
  have ht0 : t ∈ Metric.ball ((0 : ℝ) : ℂ) K⁻¹ := by simpa using ht
  rw [nevanlinnaBorel_eq_localBorelSeries h le_rfl ht0]; unfold localBorelSeries
  convert (summable_norm_localBorelSeries h le_rfl ht0).of_norm.hasSum using 1
  ext k; simp only [borelCoeff, le_refl, ↓reduceIte, Complex.ofReal_zero, sub_zero]; ring

private lemma nevanlinnaBorel_ofReal (h : BHyp R C K f c)
    {a x : ℝ} (ha : R⁻¹ < a) (hx : 0 ≤ x) :
    nevanlinnaBorel R f c (x : ℂ) = bromwichBorel f c a x := by
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h
  unfold nevanlinnaBorel localBorelSeries
  rw [Complex.ofReal_re, max_eq_left hx, sub_self, tsum_eq_single 0 fun m hm ↦ by simp [hm],
    pow_zero, mul_one, borelCoeff_eq_of_gt h (lt_add_of_pos_right R⁻¹ zero_lt_one) ha x 0]
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [borelCoeff, bromwichBorel_zero hR hC hK hf_holo hf_rem ha]
  · simp [borelCoeff, not_le.mpr hx_pos]

private lemma norm_nevanlinnaBorel_le (h : BHyp R C K f c)
    {δ a : ℝ} (hδ0 : 0 < δ) (hδK : δ < K⁻¹) (ha : R⁻¹ < a) {t : ℂ} (ht : t ∈ borelSausage δ) :
    ‖nevanlinnaBorel R f c t‖ ≤
      (2 * borelCoeffConst C K a / (1 - K * δ) ^ 3) * Real.exp (a * max t.re 0) := by
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h; have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  have hmax_lt : ‖t - ((max t.re 0 : ℝ) : ℂ)‖ < δ := (mem_borelSausage_iff_norm_sub_max.mp ht).2
  have hs := summable_norm_localBorelSeries h (le_max_right _ _)
    (by rw [Metric.mem_ball, Complex.dist_eq]; exact hmax_lt.trans hδK)
  have hr_lt : K * δ < 1 := (mul_lt_mul_of_pos_left hδK hK).trans_eq (mul_inv_cancel₀ hK.ne')
  let M₀ : ℝ := borelCoeffConst C K a * Real.exp (a * max t.re 0)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; unfold borelCoeffConst; positivity
  unfold nevanlinnaBorel localBorelSeries
  refine (norm_tsum_le_tsum_norm hs).trans <|
    (Summable.tsum_le_tsum (fun m ↦ ?_) hs ((summable_quad_mul_pow (by positivity) hr_lt).mul_left
      M₀)).trans <| by
    rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left
      (tsum_quad_mul_pow_le (by positivity) hr_lt) hM₀).trans_eq (by dsimp [M₀]; ring)
  rw [borelCoeff_eq_of_gt h (lt_add_of_pos_right R⁻¹ zero_lt_one) ha (max t.re 0) m, norm_mul,
    norm_pow]
  exact (mul_le_mul (norm_borelCoeff_le h ha (le_max_right _ _) m)
    (pow_le_pow_left₀ (norm_nonneg _) hmax_lt.le m) (by positivity)
    (by unfold borelCoeffConst; positivity)).trans_eq (by dsimp [M₀]; rw [mul_pow]; ring)

private lemma borelLaplaceSumℂ_nevanlinnaBorel_eq (h : BHyp R C K f c)
    {z : ℂ} (hz : z ∈ sokalDisk R) : borelLaplaceSumℂ (nevanlinnaBorel R f c) z = f z :=
  have ⟨hR, hC, hK, hf_holo, hf_rem⟩ := h
  borelLaplaceSumℂ_bromwichBorel_eq hR hC hK hf_holo hf_rem
    (lt_add_of_pos_right R⁻¹ zero_lt_one)
    (fun _ hξ ↦ nevanlinnaBorel_ofReal h (lt_add_of_pos_right R⁻¹ zero_lt_one) hξ) hz

end BorelGluing

/-! ### 2. Main Nevanlinna–Sokal Theorems, Uniqueness, and Euler Sharpness -/

/-- Uniform-in-parameter Nevanlinna–Sokal theorem: a family $f(\cdot, w)$ ($w \in D$) holomorphic
on `sokalDisk R` with uniform Gevrey-$1$ remainder bounds admits an analytic Borel transform
$B(\cdot, w)$ on `borelSausage K⁻¹` with $w$-uniform exponential bounds on every sub-sausage and
exact Borel–Laplace reconstruction $f(z, w) = (\mathcal{L}B(\cdot, w))(z)$ on `sokalDisk R`. -/
theorem nevanlinna_sokal_uniform {W : Type*} {D : Set W} {R C K B₀ : ℝ} {q₀ : ℕ}
    {f : ℂ → W → ℂ} {c : ℕ → W → ℂ} (hR : 0 < R) (hC : 0 ≤ C) (hK : 0 < K) (hB₀ : 0 ≤ B₀)
    (hf_holo : ∀ w ∈ D, DifferentiableOn ℂ (fun z ↦ f z w) (sokalDisk R))
    (hf_rem : ∀ w ∈ D, HasSokalRemainderBound R C K q₀ (fun z ↦ f z w) (fun k ↦ c k w))
    (hc_init : ∀ w ∈ D, ∀ k < q₀, ‖c k w‖ ≤ B₀) :
    ∃ B : ℂ → W → ℂ,
      (∀ w ∈ D, DifferentiableOn ℂ (fun t ↦ B t w) (borelSausage K⁻¹)) ∧
      (∀ w ∈ D, ∀ t ∈ Metric.ball (0 : ℂ) K⁻¹,
        HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℂ)) * c k w) (B t w)) ∧
      (∀ δ : ℝ, 0 < δ → δ < K⁻¹ → ∀ a : ℝ, R⁻¹ < a →
        ∃ M ≥ 0, ∀ w ∈ D, ∀ t ∈ borelSausage δ, ‖B t w‖ ≤ M * Real.exp (a * max t.re 0)) ∧
      (∀ δ : ℝ, 0 < δ → Real.sqrt 2 * δ < K⁻¹ → ∀ a : ℝ, R⁻¹ < a →
        ∃ M ≥ 0, ∀ w ∈ D, IsStripBorelRep (fun k ↦ c k w) (fun t ↦ B t w) δ M a) ∧
      (∀ w ∈ D, ∀ z ∈ sokalDisk R, f z w = borelLaplaceSumℂ (fun t ↦ B t w) z) := by
  let C' : ℝ := sokalZeroConst R C K B₀ q₀; have hC' : 0 ≤ C' := (sokalZeroConst_pos hC hB₀).le
  have hhyp : ∀ w ∈ D, BHyp R C' K (fun z ↦ f z w) (fun k ↦ c k w) := fun w hw ↦
    ⟨hR, hC', hK, hf_holo w hw,
      hasSokalRemainderBound_zero_of_ge_explicit hR hC hK hB₀ (hf_rem w hw) (hc_init w hw)⟩
  refine ⟨fun t w ↦ nevanlinnaBorel R (fun z ↦ f z w) (fun k ↦ c k w) t,
    fun w hw ↦ differentiableOn_nevanlinnaBorel (hhyp w hw),
    fun w hw t ht ↦ hasSum_nevanlinnaBorel_ball (hhyp w hw) ht,
    fun δ hδ0 hδK a ha ↦ ?_, fun δ hδ0 hδsqrt a ha ↦ ?_,
    fun w hw z hz ↦ (borelLaplaceSumℂ_nevanlinnaBorel_eq (hhyp w hw) hz).symm⟩
  · have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
    have hsub : 0 < 1 - K * δ :=
      sub_pos.mpr ((mul_lt_mul_of_pos_left hδK hK).trans_eq (mul_inv_cancel₀ hK.ne'))
    exact ⟨2 * borelCoeffConst C' K a / (1 - K * δ) ^ 3, by unfold borelCoeffConst; positivity,
      fun w hw t ht ↦ norm_nevanlinnaBorel_le (hhyp w hw) hδ0 hδK ha ht⟩
  · have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
    have hsqrt1 : (1 : ℝ) < Real.sqrt 2 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    let δ₁ : ℝ := Real.sqrt 2 * δ; have hδK : δ < K⁻¹ := by nlinarith
    have hsub : 0 < 1 - K * δ₁ :=
      sub_pos.mpr ((mul_lt_mul_of_pos_left hδsqrt hK).trans_eq (mul_inv_cancel₀ hK.ne'))
    let M : ℝ := 2 * borelCoeffConst C' K a / (1 - K * δ₁) ^ 3
    have hM : 0 ≤ M := by dsimp [M]; unfold borelCoeffConst; positivity
    refine ⟨M, hM, fun w hw ↦ isStripBorelRep_iff.mpr ⟨hδ0, hM, ha_pos.le,
      (differentiableOn_nevanlinnaBorel (hhyp w hw)).mono
        ((borelStrip_subset_borelSausage hδ0 le_rfl).trans (borelSausage_mono hδsqrt.le)),
      fun u hu ↦ hasSum_nevanlinnaBorel_ball (hhyp w hw) (Metric.ball_subset_ball hδK.le hu),
      fun u hu ↦ (norm_nevanlinnaBorel_le (hhyp w hw) (by positivity) hδsqrt ha
        (borelStrip_subset_borelSausage hδ0 le_rfl hu)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (max_le (re_le_norm u) (norm_nonneg u)) ha_pos.le)) hM)⟩⟩

/-- Single-function Nevanlinna–Sokal theorem on `sokalDisk R`. -/
theorem nevanlinna_sokal {R C K : ℝ} {q₀ : ℕ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hR : 0 < R) (hC : 0 ≤ C) (hK : 0 < K) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (hf_rem : HasSokalRemainderBound R C K q₀ f c) :
    ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B (borelSausage K⁻¹) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) K⁻¹,
        HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℂ)) * c k) (B t)) ∧
      (∀ δ : ℝ, 0 < δ → δ < K⁻¹ → ∀ a : ℝ, R⁻¹ < a →
        ∃ M ≥ 0, ∀ t ∈ borelSausage δ, ‖B t‖ ≤ M * Real.exp (a * max t.re 0)) ∧
      (∀ δ : ℝ, 0 < δ → Real.sqrt 2 * δ < K⁻¹ → ∀ a : ℝ, R⁻¹ < a →
        ∃ M ≥ 0, IsStripBorelRep c B δ M a) ∧
      (∀ z ∈ sokalDisk R, f z = borelLaplaceSumℂ B z) := by
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := nevanlinna_sokal_uniform (W := PUnit.{1}) (D := Set.univ)
    (B₀ := ∑ k ∈ Finset.range q₀, ‖c k‖) (f := fun z _ ↦ f z) (c := fun k _ ↦ c k) hR hC hK
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hf_holo) (fun _ _ ↦ hf_rem)
    (fun _ _ k hk ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk))
  exact ⟨fun t ↦ B t PUnit.unit, h1 _ trivial, h2 _ trivial,
    fun δ hδ0 hδK a ha ↦ let ⟨M, hM, hb⟩ := h3 δ hδ0 hδK a ha; ⟨M, hM, hb _ trivial⟩,
    fun δ hδ0 hδs a ha ↦ let ⟨M, hM, hb⟩ := h4 δ hδ0 hδs a ha; ⟨M, hM, hb _ trivial⟩,
    h5 _ trivial⟩

/-- Quasianalytic vanishing on `sokalDisk R` for holomorphic functions with zero Gevrey-$1$
expansion. -/
theorem eqOn_zero_sokalDisk_of_hasSokalRemainderBound_zero {R C K : ℝ} {q₀ : ℕ} {f : ℂ → ℂ}
    (hR : 0 < R) (hC : 0 ≤ C) (hK : 0 < K) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (hf_rem : HasSokalRemainderBound R C K q₀ f 0) : EqOn f 0 (sokalDisk R) := by
  obtain ⟨B, _, _, _, hstrip, hrec⟩ := nevanlinna_sokal hR hC hK hf_holo hf_rem
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hδ0 : 0 < K⁻¹ / 2 := half_pos (inv_pos.mpr hK)
  obtain ⟨M, _, hrep⟩ := hstrip (K⁻¹ / 2) hδ0 (by nlinarith [inv_pos.mpr hK])
    (R⁻¹ + 1) (lt_add_of_pos_right _ zero_lt_one)
  have hB0 := hrep.eqOn_zero_of_coeff_eq_zero (fun _ ↦ rfl)
  intro z hz; rw [hrec z hz, borelLaplaceSumℂ_apply, setIntegral_congr_fun measurableSet_Ioi
    (g := fun _ : ℝ ↦ (0 : ℂ)) fun ξ (hξ : 0 < ξ) ↦ by
      dsimp only; rw [hB0 (ofReal_mem_borelStrip hδ0 hξ.le), Pi.zero_apply, mul_zero]]; simp

/-- Uniqueness of Borel sums on `sokalDisk R`: two holomorphic functions on `sokalDisk R` sharing
the same Gevrey-$1$ asymptotic expansion coincide throughout `sokalDisk R`. -/
theorem eqOn_sokalDisk_of_hasSokalRemainderBound {R C₁ C₂ K₁ K₂ : ℝ} {q₁ q₂ : ℕ}
    {f₁ f₂ : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hf₁_holo : DifferentiableOn ℂ f₁ (sokalDisk R))
    (hf₂_holo : DifferentiableOn ℂ f₂ (sokalDisk R))
    (hf₁_rem : HasSokalRemainderBound R C₁ K₁ q₁ f₁ c)
    (hf₂_rem : HasSokalRemainderBound R C₂ K₂ q₂ f₂ c) : EqOn f₁ f₂ (sokalDisk R) := fun z hz ↦
  sub_eq_zero.mp <| eqOn_zero_sokalDisk_of_hasSokalRemainderBound_zero hR (add_nonneg hC₁ hC₂)
    (lt_max_of_lt_left hK₁) (hf₁_holo.sub hf₂_holo) (q₀ := max q₁ q₂)
    (hasSokalRemainderBound_iff.mpr fun q hq z hz ↦ by
      simp only [Pi.sub_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      rw [show f₁ z - f₂ z = (f₁ z - ∑ k ∈ Finset.range q, c k * z ^ k) -
        (f₂ z - ∑ k ∈ Finset.range q, c k * z ^ k) by ring]
      have h1 := (hasSokalRemainderBound_iff.mp hf₁_rem q ((le_max_left _ _).trans hq) z hz).trans
        (by gcongr; exact le_max_left K₁ K₂ : _ ≤ C₁ * (max K₁ K₂) ^ q * ‖z‖ ^ q * _)
      have h2 :=
        (hasSokalRemainderBound_iff.mp hf₂_rem q ((le_max_right _ _).trans hq) z hz).trans
          (by gcongr; exact le_max_right K₁ K₂ : _ ≤ C₂ * (max K₁ K₂) ^ q * ‖z‖ ^ q * _)
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))) hz

private lemma inv_one_add_sub_geom_sum {w : ℂ} (hw : 1 + w ≠ 0) (q : ℕ) :
    (1 + w)⁻¹ - ∑ k ∈ Finset.range q, (-1 : ℂ) ^ k * w ^ k = (-w) ^ q / (1 + w) := by
  induction q with
  | zero => simp [one_div]
  | succ q ih => rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ]; field_simp [hw]; ring

/-- Base-case witness: for every $R > 0$, $(1 + z)^{-1}$ is holomorphic on `sokalDisk R` and
satisfies `HasSokalRemainderBound R 1 1 0` with $c_k = (-1)^k$. -/
theorem hasSokalRemainderBound_inv_one_add {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z)⁻¹) (sokalDisk R) ∧
      HasSokalRemainderBound R 1 1 0 (fun z : ℂ ↦ (1 + z)⁻¹) (fun k : ℕ ↦ (-1 : ℂ) ^ k) := by
  have hnorm : ∀ z ∈ sokalDisk R, 1 < ‖(1 : ℂ) + z‖ := fun z hz ↦
    (by simp [re_pos_of_mem_sokalDisk hR hz] : (1 : ℝ) < ((1 : ℂ) + z).re).trans_le (re_le_norm _)
  refine ⟨fun z hz ↦ ((differentiableAt_id.const_add 1).inv fun h0 ↦ by
    have := hnorm z hz; simp [h0] at this; linarith).differentiableWithinAt,
    hasSokalRemainderBound_iff.mpr fun q _ z hz ↦ ?_⟩
  have h1 := hnorm z hz
  rw [inv_one_add_sub_geom_sum (fun h0 ↦ by simp [h0] at h1; linarith) q, norm_div, norm_pow,
    norm_neg]; simp only [one_mul, one_pow]
  exact (div_le_self (by positivity) h1.le).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast q.factorial_pos))

/-- Divergent Gevrey-$1$ witness: for every $R > 0$, Euler's Borel–Laplace sum
`borelLaplaceSumℂ (fun w ↦ (1 + w)⁻¹)` is holomorphic on `sokalDisk R` and satisfies
`HasSokalRemainderBound R 1 1 0` for the divergent alternating factorial series $(-1)^k k!$. -/
theorem hasSokalRemainderBound_borelLaplaceSumℂ_euler {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (borelLaplaceSumℂ fun w : ℂ ↦ (1 + w)⁻¹) (sokalDisk R) ∧
      HasSokalRemainderBound R 1 1 0 (borelLaplaceSumℂ fun w : ℂ ↦ (1 + w)⁻¹)
        (fun k : ℕ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ)) := by
  have hdiff_BL : DifferentiableOn ℂ (borelLaplaceSumℂ fun w : ℂ ↦ (1 + w)⁻¹) (sokalDisk R) :=
    isStripBorelRep_eulerSeries.differentiableOn_borelLaplaceSumℂ.mono
      (by rw [sokalDisk_def]; exact laplaceHalfPlane_mono (inv_nonneg.mpr hR.le))
  have hexp_int : Integrable (fun u : ℝ ↦ Real.exp (-u)) (volume.restrict (Ioi 0)) :=
    ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).integrable).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have h1_ge : ∀ {z : ℂ} {u : ℝ}, 0 < z.re → 0 ≤ u → 1 ≤ ‖1 + z * (u : ℂ)‖ := fun {z u} hz hu ↦
    (by simp; nlinarith : 1 ≤ (1 + z * _).re).trans (re_le_norm _)
  have hne_zu : ∀ {z : ℂ} {u : ℝ}, 0 < z.re → 0 ≤ u → 1 + z * (u : ℂ) ≠ 0 :=
    fun hz hu h0 ↦ by have := h1_ge hz hu; simp [h0] at this; linarith
  have hE_int : ∀ z : ℂ, 0 < z.re → Integrable
      (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (1 + z * (u : ℂ))⁻¹) (volume.restrict (Ioi 0)) :=
    fun z hz ↦ hexp_int.mono' (((by fun_prop : Continuous _).continuousOn.mul
      (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦ hne_zu hz (le_of_lt hu))).aestronglyMeasurable
        measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_inv]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (h1_ge hz hu.le)))
  let E : ℂ → ℂ := fun z ↦ ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (1 + z * (u : ℂ))⁻¹
  have hE_diff : DifferentiableOn ℂ E {z : ℂ | 0 < z.re} := fun z₀ (hz₀ : 0 < z₀.re) ↦ by
    let r : ℝ := z₀.re / 2; have hr : 0 < r := half_pos hz₀
    have hball_re : ∀ z ∈ Metric.ball z₀ r, r < z.re := fun z hz ↦ by
      have := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by simpa [Complex.dist_eq] using hz)
      rw [Complex.sub_re, abs_lt] at this; dsimp [r] at this ⊢; linarith
    let F' : ℂ → ℝ → ℂ := fun z u ↦ -(Real.exp (-u) : ℂ) * (u : ℂ) / (1 + z * (u : ℂ)) ^ 2
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) :=
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun u (hu : 0 < u) ↦ pow_ne_zero 2
        fun h0 ↦ by have := congrArg Complex.re h0; simp at this; nlinarith).aestronglyMeasurable
        measurableSet_Ioi
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ r)
      (bound := fun u ↦ r⁻¹ * Real.exp (-u)) (Metric.ball_mem_nhds z₀ hr)
      (by filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz using
        (hE_int z (hr.trans (hball_re z hz))).aestronglyMeasurable) (hE_int z₀ hz₀) hF'_meas
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) z hz ↦ by
        have hzr := hball_re z hz; have hre_ge : 1 + r * u ≤ ‖1 + z * (u : ℂ)‖ :=
          (by simp; nlinarith : 1 + r * u ≤ (1 + z * (u : ℂ)).re).trans (re_le_norm _)
        have hdiv : u / ‖1 + z * (u : ℂ)‖ ^ 2 ≤ r⁻¹ :=
          (div_le_iff₀ (sq_pos_of_pos ((by positivity : 0 < 1 + r * u).trans_le hre_ge))).mpr
            ((le_inv_mul_iff₀ hr).mpr (by nlinarith))
        dsimp [F']; rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hu.le, norm_pow,
          mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le).trans_eq (mul_comm _ _))
      (hexp_int.const_mul r⁻¹)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) z hz ↦
        let hne := hne_zu (hr.trans (hball_re z hz)) hu.le
        ((((hasDerivAt_id z).mul_const (u : ℂ)).const_add 1).inv hne |>.const_mul
          (Real.exp (-u) : ℂ)).congr_deriv (by dsimp [F']; field_simp [hne]))).2
      ).differentiableAt.differentiableWithinAt
  have hBL_eq_E : EqOn (borelLaplaceSumℂ fun w : ℂ ↦ (1 + w)⁻¹) E (sokalDisk R) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (hdiff_BL.analyticOnNhd (isOpen_sokalDisk R)) ((hE_diff.mono fun z hz ↦
        re_pos_of_mem_sokalDisk hR hz).analyticOnNhd (isOpen_sokalDisk R))
      (isPreconnected_sokalDisk R) (ofReal_mem_sokalDisk (half_pos hR) (half_lt_self hR))
      (frequently_ofReal_add_nhdsWithin (R / 2) (R / 2) (half_pos hR) _ fun η hη _ ↦ ?_)
    have hx0 : 0 < R / 2 + η := add_pos (half_pos hR) hη; rw [borelLaplaceSumℂ_apply]; dsimp [E]
    have hsub := integral_comp_mul_left_Ioi
      (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / ((R / 2 + η : ℝ) : ℂ))) * (1 + (ξ : ℂ))⁻¹) 0 hx0
    rw [mul_zero, Complex.real_smul, Complex.ofReal_inv] at hsub; rw [← hsub]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),
        ← Complex.ofReal_neg, Complex.ofReal_exp]
  refine ⟨hdiff_BL, hasSokalRemainderBound_iff.mpr fun q _ z hz ↦ ?_⟩
  rw [hBL_eq_E hz]; have hz_re : 0 < z.re := re_pos_of_mem_sokalDisk hR hz
  have hgamma_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ Real.exp (-u) * u ^ k)
      (volume.restrict (Ioi 0)) := fun k ↦ ((Real.GammaIntegral_convergent (s := (k : ℝ) + 1)
        (by positivity)).integrable).congr (Eventually.of_forall fun _ ↦ by simp)
  have hgamma_eq : ∀ k : ℕ, (k.factorial : ℝ) = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ k :=
    fun k ↦ by rw [← Real.Gamma_nat_eq_factorial k, Real.Gamma_eq_integral (by positivity)]; simp
  have hsum_int : ∀ k : ℕ, Integrable (fun u : ℝ ↦ (Real.exp (-u) : ℂ) *
      ((-1 : ℂ) ^ k * (z * (u : ℂ)) ^ k)) (volume.restrict (Ioi 0)) := fun k ↦
    ((Complex.ofRealCLM.integrable_comp (hgamma_int k)).mul_const ((-1 : ℂ) ^ k * z ^ k)).congr
      (Eventually.of_forall fun _ ↦ by
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow]; ring)
  have hterm_eq : ∀ k : ℕ, (-1 : ℂ) ^ k * (k.factorial : ℂ) * z ^ k =
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((-1 : ℂ) ^ k * (z * (u : ℂ)) ^ k) := fun k ↦ by
    have hc := Complex.ofRealCLM.integral_comp_comm (hgamma_int k)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] at hc
    rw [show (-1 : ℂ) ^ k * (k.factorial : ℂ) * z ^ k = ((k.factorial : ℝ) : ℂ) *
      ((-1 : ℂ) ^ k * z ^ k) by push_cast; ring, hgamma_eq k, ← hc, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hsum_range_int := integrable_finsetSum (Finset.range q) fun k _ ↦ hsum_int k
  have hrem_int : EqOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (1 + z * (u : ℂ))⁻¹ -
      ∑ k ∈ Finset.range q, (Real.exp (-u) : ℂ) * ((-1 : ℂ) ^ k * (z * (u : ℂ)) ^ k))
      (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((-(z * (u : ℂ))) ^ q / (1 + z * (u : ℂ)))) (Ioi 0) :=
    fun u (hu : 0 < u) ↦ by
      dsimp only; rw [← Finset.mul_sum, ← mul_sub]
      exact congrArg _ (inv_one_add_sub_geom_sum (hne_zu hz_re hu.le) q)
  rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k, ← integral_finsetSum _ fun k _ ↦ hsum_int k]
  dsimp [E]; rw [← integral_sub (hE_int z hz_re) hsum_range_int,
    setIntegral_congr_fun measurableSet_Ioi hrem_int]
  exact ((norm_integral_le_integral_norm _).trans (integral_mono_ae (((hE_int z hz_re).sub
    hsum_range_int).congr ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hrem_int hu)).norm
    ((hgamma_int q).const_mul (‖z‖ ^ q)) ((ae_restrict_mem measurableSet_Ioi).mono
      fun u (hu : 0 < u) ↦ by
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le,
          mul_pow]
        exact (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (h1_ge hz_re hu.le))
          (Real.exp_pos _).le).trans_eq (by ring)))).trans_eq
    (by rw [integral_const_mul, ← hgamma_eq q]; ring)

/-- Sharpness of `borelSausage`: $-1$ lies in the two-sided strip $\{w \in \mathbb{C} \mid
|\mathrm{Im}\, w| < 1\}$ outside `borelSausage 1`, and Euler's Borel series
$\sum_{k=0}^\infty \frac{w^k}{k!}(-1)^k k!$ admits no analytic continuation to
$\{w \in \mathbb{C} \mid |\mathrm{Im}\, w| < 1\}$. -/
theorem euler_sharpness_borelSausage :
    (-1 : ℂ) ∈ {w : ℂ | |w.im| < 1} ∧
      (-1 : ℂ) ∉ borelSausage 1 ∧
      ¬ ∃ B : ℂ → ℂ, DifferentiableOn ℂ B {w : ℂ | |w.im| < 1} ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1,
          HasSum (fun k : ℕ ↦ (w ^ k / (k.factorial : ℂ)) *
            ((-1 : ℂ) ^ k * (k.factorial : ℂ))) (B w) := by
  refine ⟨by simp, fun hmem ↦ ?_, fun ⟨B, hB_diff, hB_sum⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hlt⟩ := mem_borelSausage_iff.mp hmem
    rw [show (-1 : ℂ) - (x : ℂ) = ((-1 - x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hlt; linarith
  · let wseq : ℕ → ℂ := fun n ↦ ((-1 + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
    have hprod : ∀ n : ℕ, (1 + wseq n) * B (wseq n) = 1 := fun n ↦ by
      have hinv : ((n : ℝ) + 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ zero_lt_two (by linarith : (2 : ℝ) ≤ n + 2)
      have hp : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have hball : wseq n ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hsum_eq : (fun k : ℕ ↦ (wseq n ^ k / (k.factorial : ℂ)) *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ))) = fun k : ℕ ↦ (-wseq n) ^ k := funext fun k ↦ by
        rw [neg_eq_neg_one_mul, mul_pow]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
        ring
      have hB_eq : B (wseq n) = (1 + wseq n)⁻¹ := by
        have hu := (hB_sum (wseq n) hball).unique
          (hsum_eq ▸ hasSum_geometric_of_norm_lt_one (by simpa using hball))
        rwa [sub_neg_eq_add] at hu
      rw [hB_eq, mul_inv_cancel₀ (by
        dsimp [wseq]; rw [show (1 : ℂ) + ((-1 + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) =
          ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by positivity))]
    have hcont : ContinuousAt B (-1 : ℂ) := hB_diff.continuousOn.continuousAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by simp))
    have hlim_w : Tendsto wseq atTop (𝓝 (-1 : ℂ)) := by
      have hr : Tendsto (fun n : ℕ ↦ -1 + ((n : ℝ) + 2)⁻¹) atTop (𝓝 ((-1 + 0 : ℝ))) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at hr
      have hc := (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp hr
      rw [Complex.ofReal_neg, Complex.ofReal_one] at hc; exact hc.congr fun _ ↦ rfl
    have hlp := ((tendsto_const_nhds.add hlim_w).mul (hcont.tendsto.comp hlim_w) :
      Tendsto (fun n : ℕ ↦ (1 + wseq n) * B (wseq n)) atTop (𝓝 ((1 + (-1 : ℂ)) * B (-1 : ℂ))))
    simp only [add_neg_cancel, zero_mul] at hlp
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hprod n).symm) hlp)

end Asymptotics
