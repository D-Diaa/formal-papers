module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Archimedean Whittaker Special Values and Asymptotics

Positive-index and negative-index archimedean Whittaker functions $\mathcal{W}_m(s, v)$, upper
incomplete Gamma special values, differentiability at the central point $s_0 = (n - 1) / 2$, and
large-$v$ asymptotic bounds arising in the archimedean Fourier expansion of incoherent Eisenstein
series on unitary groups of signature $(n - 1, 1)$.

## Main declarations

* `UnitaryShimura.whittakerW`, `UnitaryShimura.whittakerW_at_s0`,
  `UnitaryShimura.differentiableAt_whittakerW_at_s0`, `UnitaryShimura.deriv_whittakerW_at_s0`,
  `UnitaryShimura.isBigO_deriv_whittakerW_at_s0`, `UnitaryShimura.tendsto_deriv_whittakerW_at_s0`:
  the positive-index archimedean Whittaker function ($m > 0$), its value $1$ and derivative
  expansion at $s_0 = (n - 1) / 2$, and its $O(v^{-1})$ decay as $v \to \infty$.
* `UnitaryShimura.upperIncompleteGamma`, `UnitaryShimura.abs_upperIncompleteGamma_le`,
  `UnitaryShimura.tendsto_upperIncompleteGamma_atTop`:
  the upper incomplete Gamma integral $\Gamma(a, x) = \int_x^\infty u^{a - 1} e^{-u} \, du$ and its
  exponential decay for $a \le 1$.
* `UnitaryShimura.whittakerWNeg`, `UnitaryShimura.whittakerWNeg_at_s0`,
  `UnitaryShimura.differentiableAt_whittakerWNeg_at_s0`,
  `UnitaryShimura.isBigO_whittakerWNeg_at_s0`, `UnitaryShimura.tendsto_whittakerWNeg_at_s0`:
  the negative-index archimedean Whittaker function ($m < 0$), its evaluation at
  $s_0 = (n - 1) / 2$ in terms of $\Gamma(1 - n, 4\pi |m| v)$, holomorphy at $s_0$, and
  $O(e^{-4\pi |m| v})$ decay as $v \to \infty$.
* `UnitaryShimura.archWhittaker`, `UnitaryShimura.archWhittaker_of_nonneg`,
  `UnitaryShimura.archWhittaker_of_neg`, `UnitaryShimura.whittakerW_two_one_half_one`,
  `UnitaryShimura.whittakerWNeg_one_neg_one_zero_one`:
  the unified archimedean Whittaker function for nonzero index $m$ and concrete evaluations.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real Nat

namespace UnitaryShimura

private lemma tendsto_zero_of_isBigO {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {g : ℝ → ℝ}
    (hfg : f =O[Filter.atTop] g) (hg : Tendsto g Filter.atTop (𝓝 0)) :
    Tendsto f Filter.atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hfg.bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hc ?_
  simpa using hg.norm.const_mul c

private lemma integrableOn_exp_mul_rpow_Ioi {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t) * t ^ r) (Set.Ioi (0 : ℝ)) := by
  have hG : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ r) (Set.Ioi 0) := by
    simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent (s := r + 1) (by linarith)
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t)) * (c * t) ^ r) (Set.Ioi 0) := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ r) 0 hc).mpr
    rw [mul_zero] at h
    exact h hG
  have heq : EqOn (fun t : ℝ ↦ Real.exp (-c * t) * t ^ r)
      (fun t : ℝ ↦ (c ^ r)⁻¹ * (Real.exp (-(c * t)) * (c * t) ^ r)) (Set.Ioi 0) := by
    intro t ht; dsimp only
    rw [Real.mul_rpow hc.le (Set.mem_Ioi.mp ht).le, neg_mul]
    have hc0 : c ^ r ≠ 0 := (Real.rpow_pos_of_pos hc r).ne'
    field_simp
  exact IntegrableOn.congr_fun (hcomp.const_mul (c ^ r)⁻¹) heq.symm measurableSet_Ioi

/-! ### Positive-index archimedean Whittaker function ($m > 0$) -/

section PositiveWhittaker

/-- The archimedean Whittaker function $\mathcal{W}_m(s, v)$ for positive index $m > 0$ in its
analytically continued integral form valid for $\mathrm{Re}(s) > (n - 1) / 2 - 1$. -/
noncomputable def whittakerW (n : ℕ) (m : ℝ) (s : ℂ) (v : ℝ) : ℂ :=
  1 + (4 * Real.pi * m * v : ℂ) ^ (s - ((n : ℂ) - 1) / 2) /
      Complex.Gamma (s - ((n : ℂ) - 1) / 2) *
    ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(4 * Real.pi * m * v : ℂ) * t) *
        (t : ℂ) ^ (s - ((n : ℂ) - 1) / 2 - 1) *
        ((1 + (t : ℂ)) ^ (s + ((n : ℂ) - 1) / 2) - 1)

/-- Defining formula for `UnitaryShimura.whittakerW`. -/
theorem whittakerW_def (n : ℕ) (m : ℝ) (s : ℂ) (v : ℝ) :
    whittakerW n m s v =
      1 + (4 * Real.pi * m * v : ℂ) ^ (s - ((n : ℂ) - 1) / 2) /
          Complex.Gamma (s - ((n : ℂ) - 1) / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-(4 * Real.pi * m * v : ℂ) * t) *
            (t : ℂ) ^ (s - ((n : ℂ) - 1) / 2 - 1) *
            ((1 + (t : ℂ)) ^ (s + ((n : ℂ) - 1) / 2) - 1) := by
  rw [whittakerW]

/-- Special value of the positive-index archimedean Whittaker function at $s_0 = (n - 1) / 2$:
$\mathcal{W}_m((n - 1)/2, v) = 1$. -/
theorem whittakerW_at_s0 (n : ℕ) (m v : ℝ) :
    whittakerW n m (((n : ℂ) - 1) / 2) v = 1 := by
  rw [whittakerW_def, sub_self, Complex.Gamma_zero, div_zero, zero_mul, add_zero]

private lemma norm_one_add_cpow_sub_one_le {t : ℝ} (ht : 0 < t) {w : ℂ} {M : ℝ} (hM : ‖w‖ ≤ M) :
    ‖(1 + (t : ℂ)) ^ w - 1‖ ≤ M * (1 + t) ^ M * t := by
  have hpath : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun x : ℝ ↦ (1 + (x : ℂ)) ^ w)
        (w * (1 + (u : ℂ)) ^ (w - 1)) (Set.Icc 0 t) u := by
    intro u hu
    have h1u : (1 + (u : ℂ)) ∈ Complex.slitPlane := Or.inl (by
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith [hu.1])
    have hg : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ)) 1 u := by
      simpa [Pi.add_def] using (hasDerivAt_const u (1 : ℂ)).add Complex.ofRealCLM.hasDerivAt
    have hf : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (1 + (u : ℂ)) ^ (w - 1)) (1 + (u : ℂ)) :=
      (Complex.hasStrictDerivAt_cpow_const (x := 1 + (u : ℂ)) (c := w) h1u).hasDerivAt
    simpa [Function.comp_def] using (hf.comp u hg).hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) t, ‖w * (1 + (u : ℂ)) ^ (w - 1)‖ ≤ M * (1 + t) ^ M := by
    intro u hu
    have h1u : (0 : ℝ) < 1 + u := by linarith [hu.1]
    have hre : (w - 1).re ≤ M := by
      rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm w]
    rw [norm_mul, show (1 : ℂ) + (u : ℂ) = ((1 + u : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos h1u]
    have h1 : (1 + u) ^ (w - 1).re ≤ (1 + u) ^ M :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hu.1]) hre
    have h2 : (1 + u) ^ M ≤ (1 + t) ^ M :=
      Real.rpow_le_rpow h1u.le (by linarith [hu.2]) (le_trans (norm_nonneg w) hM)
    exact mul_le_mul hM (h1.trans h2) (by positivity) (le_trans (norm_nonneg w) hM)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hpath hbound (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le)
  simpa [sub_zero, Real.norm_of_nonneg ht.le] using hmv

private lemma continuousAt_whittakerIntegral (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ContinuousAt (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(c : ℂ) * t) * (t : ℂ) ^ (s - ((n : ℂ) - 1) / 2 - 1) *
        ((1 + (t : ℂ)) ^ (s + ((n : ℂ) - 1) / 2) - 1)) (((n : ℂ) - 1) / 2) := by
  set s₀ : ℂ := ((n : ℂ) - 1) / 2
  set M : ℝ := ‖s₀ + s₀‖ + 1
  have hMpos : 0 < M := by positivity
  let bound : ℝ → ℝ := fun t ↦
    Real.exp (-c * t) * (t ^ (-1 / 2 : ℝ) + t ^ (1 / 2 : ℝ)) * (M * (1 + t) ^ M)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    obtain ⟨K, hK⟩ : ∃ K : ℕ, M ≤ K := exists_nat_ge M
    have hpow : ∀ t ∈ Set.Ioi (0 : ℝ), (1 + t) ^ M ≤ (2 : ℝ) ^ K * (1 + t ^ K) := by
      intro t ht
      have h1 : (1 + t) ^ M ≤ (1 + t) ^ (K : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Set.mem_Ioi.mp ht]) hK
      rw [Real.rpow_natCast] at h1
      have h2 : (1 + t) ^ K ≤ (2 * max 1 t) ^ K :=
        pow_le_pow_left₀ (by linarith [Set.mem_Ioi.mp ht])
          (by linarith [le_max_left (1 : ℝ) t, le_max_right (1 : ℝ) t]) K
      have h3 : (max 1 t) ^ K ≤ 1 + t ^ K := by
        rcases le_total 1 t with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (Set.mem_Ioi.mp ht).le K]
      calc (1 + t) ^ M ≤ (1 + t) ^ K := h1
        _ ≤ (2 * max 1 t) ^ K := h2
        _ = 2 ^ K * (max 1 t) ^ K := mul_pow 2 _ K
        _ ≤ 2 ^ K * (1 + t ^ K) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hdom_int : IntegrableOn (fun t : ℝ ↦
        M * (2 : ℝ) ^ K * ((Real.exp (-c * t) * t ^ (-1 / 2 : ℝ) +
          Real.exp (-c * t) * t ^ (1 / 2 : ℝ)) +
          (Real.exp (-c * t) * t ^ ((K : ℝ) - 1 / 2) +
            Real.exp (-c * t) * t ^ ((K : ℝ) + 1 / 2)))) (Set.Ioi 0) :=
      (((integrableOn_exp_mul_rpow_Ioi hc (by norm_num)).add
        (integrableOn_exp_mul_rpow_Ioi hc (by norm_num))).add
        ((integrableOn_exp_mul_rpow_Ioi hc (by linarith)).add
          (integrableOn_exp_mul_rpow_Ioi hc (by linarith)))).const_mul _
    refine hdom_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hle := hpow t ht
    have hsplit : t ^ (-1 / 2 : ℝ) * t ^ K = t ^ ((K : ℝ) - 1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; ring_nf
    have hsplit2 : t ^ (1 / 2 : ℝ) * t ^ K = t ^ ((K : ℝ) + 1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; ring_nf
    have hstep := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ Real.exp (-c * t) * (t ^ (-1 / 2 : ℝ) + t ^ (1 / 2 : ℝ)) * M by positivity)
    calc bound t = Real.exp (-c * t) * (t ^ (-1 / 2 : ℝ) + t ^ (1 / 2 : ℝ)) * M * (1 + t) ^ M := by
          dsimp [bound]; ring
      _ ≤ Real.exp (-c * t) * (t ^ (-1 / 2 : ℝ) + t ^ (1 / 2 : ℝ)) * M * (2 ^ K * (1 + t ^ K)) :=
          hstep
      _ = M * 2 ^ K *
            ((Real.exp (-c * t) * t ^ (-1 / 2 : ℝ) + Real.exp (-c * t) * t ^ (1 / 2 : ℝ)) +
              (Real.exp (-c * t) * (t ^ (-1 / 2 : ℝ) * t ^ K) +
                Real.exp (-c * t) * (t ^ (1 / 2 : ℝ) * t ^ K))) := by ring
      _ = _ := by rw [hsplit, hsplit2]
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := Set.mem_Ioi.mp ht
    have h1t : (1 : ℂ) + (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa)
    have hc1 : ContinuousAt (fun x : ℝ ↦ Complex.exp (-(c : ℂ) * x)) t :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    have hc2 : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (s - s₀ - 1)) t :=
      Complex.continuous_ofReal.continuousAt.cpow continuousAt_const ht_slit
    have hc3 : ContinuousAt (fun x : ℝ ↦ (1 + (x : ℂ)) ^ (s + s₀) - 1) t :=
      ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).cpow
        continuousAt_const h1t).sub continuousAt_const
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  · filter_upwards [Metric.ball_mem_nhds s₀ (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hdist : ‖s - s₀‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hre_lo : -1 / 2 ≤ (s - s₀).re := by
      have := neg_abs_le (s - s₀).re
      have := (Complex.abs_re_le_norm (s - s₀)).trans hdist.le
      linarith
    have hre_hi : (s - s₀).re ≤ 1 / 2 := (Complex.re_le_norm _).trans hdist.le
    have hM_s : ‖s + s₀‖ ≤ M := by
      calc ‖s + s₀‖ = ‖(s - s₀) + (s₀ + s₀)‖ := by congr 1; ring
        _ ≤ ‖s - s₀‖ + ‖s₀ + s₀‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    have hexp_norm : ‖Complex.exp (-(c : ℂ) * t)‖ = Real.exp (-c * t) := by
      rw [Complex.norm_exp]; congr 1; simp
    have ht_norm : ‖(t : ℂ) ^ (s - s₀ - 1)‖ = t ^ ((s - s₀).re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]; simp
    have hpow_le : t ^ ((s - s₀).re) ≤ t ^ (-1 / 2 : ℝ) + t ^ (1 / 2 : ℝ) := by
      rcases le_or_gt 1 t with h1 | h1
      · calc t ^ (s - s₀).re ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hre_hi
          _ ≤ t ^ (-1 / 2 : ℝ) + t ^ (1 / 2 : ℝ) := by linarith [Real.rpow_nonneg ht0.le (-1 / 2)]
      · calc t ^ (s - s₀).re ≤ t ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 h1.le hre_lo
          _ ≤ t ^ (-1 / 2 : ℝ) + t ^ (1 / 2 : ℝ) := by linarith [Real.rpow_nonneg ht0.le (1 / 2)]
    rw [norm_mul, norm_mul, hexp_norm, ht_norm]
    calc Real.exp (-c * t) * t ^ ((s - s₀).re - 1) * ‖(1 + (t : ℂ)) ^ (s + s₀) - 1‖
        ≤ Real.exp (-c * t) * t ^ ((s - s₀).re - 1) * (M * (1 + t) ^ M * t) :=
          mul_le_mul_of_nonneg_left (norm_one_add_cpow_sub_one_le ht0 hM_s) (by positivity)
      _ = Real.exp (-c * t) * (t ^ ((s - s₀).re - 1) * t) * (M * (1 + t) ^ M) := by ring
      _ = Real.exp (-c * t) * t ^ (s - s₀).re * (M * (1 + t) ^ M) := by
          rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
      _ ≤ bound t := by
          dsimp [bound]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg _)) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := Set.mem_Ioi.mp ht
    have h1t : (1 : ℂ) + (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa)
    have hc1 : ContinuousAt (fun s : ℂ ↦ (t : ℂ) ^ (s - s₀ - 1)) s₀ :=
      continuousAt_const.cpow
        ((continuousAt_id.sub continuousAt_const).sub continuousAt_const) ht_slit
    have hc2 : ContinuousAt (fun s : ℂ ↦ (1 + (t : ℂ)) ^ (s + s₀) - 1) s₀ :=
      (continuousAt_const.cpow (continuousAt_id.add continuousAt_const) h1t).sub
        continuousAt_const
    exact (continuousAt_const.mul hc1).mul hc2

private lemma hasDerivAt_whittakerW_at_s0 {n : ℕ} {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    HasDerivAt (fun s ↦ whittakerW n m s v)
      (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(4 * Real.pi * m * v : ℂ) * t) *
          (t : ℂ) ^ (((n : ℂ) - 1) / 2 - ((n : ℂ) - 1) / 2 - 1) *
          ((1 + (t : ℂ)) ^ (((n : ℂ) - 1) / 2 + ((n : ℂ) - 1) / 2) - 1))
      (((n : ℂ) - 1) / 2) := by
  set c : ℝ := 4 * Real.pi * m * v
  have hc : 0 < c := by positivity
  set s₀ : ℂ := ((n : ℂ) - 1) / 2
  set I : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi (0 : ℝ),
    Complex.exp (-(c : ℂ) * t) * (t : ℂ) ^ (s - s₀ - 1) * ((1 + (t : ℂ)) ^ (s + s₀) - 1)
  have hcont : ContinuousAt I s₀ := continuousAt_whittakerIntegral n hc
  have hslope : HasDerivAt (fun s ↦ whittakerW n m s v) (I s₀) s₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hpow : Tendsto (fun s : ℂ ↦ (c : ℂ) ^ (s - s₀)) (𝓝[≠] s₀) (𝓝 1) := by
      have h : ContinuousAt (fun s : ℂ ↦ (c : ℂ) ^ (s - s₀)) s₀ :=
        (continuousAt_id.sub continuousAt_const).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hgam : Tendsto (fun s : ℂ ↦ ((s - s₀) * Complex.Gamma (s - s₀))⁻¹) (𝓝[≠] s₀) (𝓝 1) := by
      have h1 : Tendsto (fun s : ℂ ↦ (Complex.Gamma (s - s₀ + 1))⁻¹) (𝓝[≠] s₀) (𝓝 1) := by
        have hg : ContinuousAt (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) 1 :=
          (Complex.differentiableAt_Gamma 1 (fun k h ↦ by
            have hre := congrArg Complex.re h; simp at hre
            linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])).continuousAt.inv₀ (by simp)
        have hc' : ContinuousAt (fun s : ℂ ↦ (Complex.Gamma (s - s₀ + 1))⁻¹) s₀ :=
          ContinuousAt.comp (g := fun z : ℂ ↦ (Complex.Gamma z)⁻¹)
            (f := fun s : ℂ ↦ s - s₀ + 1) (by simpa using hg)
            ((continuousAt_id.sub continuousAt_const).add continuousAt_const)
        simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Complex.Gamma_add_one _ (sub_ne_zero.mpr hs)]
    have hlim := (hpow.mul hgam).mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    rw [one_mul, one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, whittakerW_def, whittakerW_at_s0, add_sub_cancel_left]
    simp only [c, s₀, I, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  simpa only [I, c, s₀, Complex.ofReal_mul, Complex.ofReal_ofNat] using hslope

/-- The positive-index archimedean Whittaker function is complex-differentiable at
$s_0 = (n - 1) / 2$ for $m > 0$ and $v > 0$. -/
theorem differentiableAt_whittakerW_at_s0 {n : ℕ} {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    DifferentiableAt ℂ (fun s ↦ whittakerW n m s v) (((n : ℂ) - 1) / 2) :=
  (hasDerivAt_whittakerW_at_s0 hm hv).differentiableAt

/-- Derivative of the positive-index archimedean Whittaker function at $s_0 = (n - 1) / 2$:
for $n \ge 1$, $m > 0$, and $v > 0$,
$\mathcal{W}_m'((n - 1)/2, v) = \sum_{j = 1}^{n - 1} \binom{n - 1}{j}
\frac{\Gamma(j)}{(4\pi m v)^j}$. -/
theorem deriv_whittakerW_at_s0 {n : ℕ} (hn : 1 ≤ n) {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    deriv (fun s ↦ whittakerW n m s v) (((n : ℂ) - 1) / 2) =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (Nat.choose (n - 1) j : ℂ) * Complex.Gamma j / (4 * Real.pi * m * v : ℂ) ^ j := by
  rw [(hasDerivAt_whittakerW_at_s0 hm hv).deriv]
  set c : ℝ := 4 * Real.pi * m * v
  have hc : 0 < c := by positivity
  set s₀ : ℂ := ((n : ℂ) - 1) / 2
  have hexp_s0 : s₀ + s₀ = ((n - 1 : ℕ) : ℂ) := by
    simp only [s₀]; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hbinom (t : ℝ) (ht : 0 < t) :
      Complex.exp (-(4 * Real.pi * m * v : ℂ) * t) * (t : ℂ) ^ (s₀ - s₀ - 1) *
          ((1 + (t : ℂ)) ^ (s₀ + s₀) - 1) =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose (n - 1) j : ℂ) * (Complex.exp (-(c : ℂ) * t) * (t : ℂ) ^ (j - 1)) := by
    rw [show (4 * (Real.pi : ℂ) * m * v) = (c : ℂ) by simp [c],
      sub_self, zero_sub, Complex.cpow_neg_one, hexp_s0, Complex.cpow_natCast,
      add_comm 1 (t : ℂ), add_pow, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one,
      pow_zero, one_pow, mul_one, mul_one, add_sub_cancel_right]
    simp_rw [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun i _ ↦ ?_)
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  have hterm_int (j : ℕ) (hj : j ∈ Finset.Icc 1 (n - 1)) :
      IntegrableOn (fun t : ℝ ↦ (Nat.choose (n - 1) j : ℂ) *
        (Complex.exp (-(c : ℂ) * t) * (t : ℂ) ^ (j - 1))) (Set.Ioi 0) := by
    have hreal := integrableOn_exp_mul_rpow_Ioi hc (r := ((j - 1 : ℕ) : ℝ))
      (by linarith [show (0 : ℝ) ≤ (j - 1 : ℕ) from Nat.cast_nonneg _])
    have hcomp : IntegrableOn (fun t : ℝ ↦ (((Real.exp (-c * t) * t ^ ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ)))
        (Set.Ioi 0) := hreal.ofReal
    exact IntegrableOn.congr_fun (hcomp.const_mul (Nat.choose (n - 1) j : ℂ)) (fun t _ ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Real.rpow_natCast, Complex.ofReal_pow]
      push_cast; rfl) measurableSet_Ioi
  have hterm_val (j : ℕ) (hj : j ∈ Finset.Icc 1 (n - 1)) :
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(c : ℂ) * t) * (t : ℂ) ^ (j - 1)) =
        Complex.Gamma j / (c : ℂ) ^ j := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hreal : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(c : ℂ) * t) * (t : ℂ) ^ (j - 1)) =
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (j - 1) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [c]; push_cast; ring
    have hG_real : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (j - 1)) =
        Real.Gamma j / c ^ j := by
      have hG := Real.Gamma_eq_integral (s := (j : ℝ)) (by exact_mod_cast (by omega : 0 < j))
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ Real.exp (-u) * u ^ ((j : ℝ) - 1)) 0 hc
      rw [mul_zero, ← hG, smul_eq_mul] at hsub
      have heq : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * (c * t) ^ ((j : ℝ) - 1)) =
          c ^ (j - 1) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (j - 1) := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [show ((j : ℝ) - 1) = ((j - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hj1, Nat.cast_one],
          Real.rpow_natCast, mul_pow, neg_mul]; ring
      rw [heq] at hsub
      have hpow : c * c ^ (j - 1) = c ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj1]
      have hc0 : c ^ (j - 1) ≠ 0 := pow_ne_zero _ hc.ne'
      have := congrArg (fun x : ℝ ↦ (c ^ (j - 1))⁻¹ * x) hsub
      rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
      have hc_ne : c ≠ 0 := hc.ne'
      rw [this, ← hpow]; field_simp
    rw [hreal, hG_real, Complex.ofReal_div, ← Complex.Gamma_ofReal, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  calc (∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-(4 * Real.pi * m * v : ℂ) * t) * (t : ℂ) ^ (s₀ - s₀ - 1) *
            ((1 + (t : ℂ)) ^ (s₀ + s₀) - 1))
      = ∫ t in Set.Ioi (0 : ℝ), ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose (n - 1) j : ℂ) * (Complex.exp (-(c : ℂ) * t) * (t : ℂ) ^ (j - 1)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hbinom t (Set.mem_Ioi.mp ht)
    _ = ∑ j ∈ Finset.Icc 1 (n - 1), ∫ t in Set.Ioi (0 : ℝ),
          (Nat.choose (n - 1) j : ℂ) * (Complex.exp (-(c : ℂ) * t) * (t : ℂ) ^ (j - 1)) :=
        MeasureTheory.integral_finsetSum _ hterm_int
    _ = ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose (n - 1) j : ℂ) * Complex.Gamma j / (4 * Real.pi * m * v : ℂ) ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [MeasureTheory.integral_const_mul, hterm_val j hj, mul_div_assoc]
        simp [c]

/-- Large-$v$ asymptotic bound for the derivative of the positive-index archimedean Whittaker
function: for $n \ge 1$ and $m > 0$, $\mathcal{W}_m'((n - 1)/2, v) = O(v^{-1})$ as
$v \to \infty$. -/
theorem isBigO_deriv_whittakerW_at_s0 {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    (fun v : ℝ ↦ deriv (fun s ↦ whittakerW n m s v) (((n : ℂ) - 1) / 2))
      =O[Filter.atTop] fun v : ℝ ↦ v⁻¹ := by
  let C : ℝ := ∑ j ∈ Finset.Icc 1 (n - 1),
    ‖(Nat.choose (n - 1) j : ℂ) * Complex.Gamma j / (4 * Real.pi * m : ℂ) ^ j‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with v hv
  have hvpos : 0 < v := by linarith
  rw [deriv_whittakerW_at_s0 hn hm hvpos, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le)]
  calc ‖∑ j ∈ Finset.Icc 1 (n - 1),
        (Nat.choose (n - 1) j : ℂ) * Complex.Gamma j / (4 * Real.pi * m * v : ℂ) ^ j‖
      ≤ ∑ j ∈ Finset.Icc 1 (n - 1),
          ‖(Nat.choose (n - 1) j : ℂ) * Complex.Gamma j / (4 * Real.pi * m * v : ℂ) ^ j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1),
          ‖(Nat.choose (n - 1) j : ℂ) * Complex.Gamma j / (4 * Real.pi * m : ℂ) ^ j‖ * v⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [mul_pow, ← div_div, norm_div, Complex.norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hvpos.le, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact inv_anti₀ hvpos (le_self_pow₀ hv (by omega))
    _ = C * v⁻¹ := (Finset.sum_mul _ _ _).symm

/-- For $n \ge 1$ and $m > 0$, $\mathcal{W}_m'((n - 1)/2, v) \to 0$ as $v \to \infty$. -/
theorem tendsto_deriv_whittakerW_at_s0 {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun v : ℝ ↦ deriv (fun s ↦ whittakerW n m s v) (((n : ℂ) - 1) / 2))
      Filter.atTop (𝓝 0) :=
  tendsto_zero_of_isBigO (isBigO_deriv_whittakerW_at_s0 hn hm) tendsto_inv_atTop_zero

end PositiveWhittaker

/-! ### Upper incomplete Gamma function on $(x, \infty)$ -/

section UpperIncompleteGamma

/-- The upper incomplete Gamma function $\Gamma(a, x) = \int_x^\infty u^{a - 1} e^{-u} \, du$. -/
noncomputable def upperIncompleteGamma (a x : ℝ) : ℝ :=
  ∫ u in Set.Ioi x, u ^ (a - 1) * Real.exp (-u)

/-- Defining formula for `UnitaryShimura.upperIncompleteGamma`. -/
theorem upperIncompleteGamma_def (a x : ℝ) :
    upperIncompleteGamma a x = ∫ u in Set.Ioi x, u ^ (a - 1) * Real.exp (-u) := by
  rw [upperIncompleteGamma]

/-- Exponential upper bound $|\Gamma(a, x)| \le x^{a - 1} e^{-x}$ for $a \le 1$ and $x > 0$. -/
theorem abs_upperIncompleteGamma_le {a x : ℝ} (ha : a ≤ 1) (hx : 0 < x) :
    |upperIncompleteGamma a x| ≤ x ^ (a - 1) * Real.exp (-x) := by
  rw [upperIncompleteGamma_def]
  have hnonneg : 0 ≤ ∫ u in Set.Ioi x, u ^ (a - 1) * Real.exp (-u) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
      have hu0 : 0 < u := hx.trans (Set.mem_Ioi.mp hu)
      positivity
  rw [abs_of_nonneg hnonneg]
  have hdom : IntegrableOn (fun u : ℝ ↦ x ^ (a - 1) * Real.exp (-u)) (Set.Ioi x) :=
    (integrableOn_exp_neg_Ioi x).const_mul (x ^ (a - 1))
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u))
      (volume.restrict (Set.Ioi x)) := by
    refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := hx.trans (Set.mem_Ioi.mp hu)
    exact ((continuousAt_id.rpow_const (Or.inl hu0.ne')).mul
      (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hle : ∀ u ∈ Set.Ioi x, u ^ (a - 1) * Real.exp (-u) ≤ x ^ (a - 1) * Real.exp (-u) := by
    intro u hu
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx (Set.mem_Ioi.mp hu).le (by linarith)) (Real.exp_nonneg _)
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (Set.Ioi x) := by
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hx.trans (Set.mem_Ioi.mp hu)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle u hu
  calc (∫ u in Set.Ioi x, u ^ (a - 1) * Real.exp (-u))
      ≤ ∫ u in Set.Ioi x, x ^ (a - 1) * Real.exp (-u) :=
        setIntegral_mono_on hint hdom measurableSet_Ioi hle
    _ = x ^ (a - 1) * ∫ u in Set.Ioi x, Real.exp (-u) := integral_const_mul _ _
    _ = x ^ (a - 1) * Real.exp (-x) := by rw [integral_exp_neg_Ioi]

/-- For $a \le 1$, $\Gamma(a, x) \to 0$ as $x \to \infty$. -/
theorem tendsto_upperIncompleteGamma_atTop {a : ℝ} (ha : a ≤ 1) :
    Tendsto (upperIncompleteGamma a) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs]
  calc |upperIncompleteGamma a x|
      ≤ x ^ (a - 1) * Real.exp (-x) := abs_upperIncompleteGamma_le ha (by linarith)
    _ ≤ (1 : ℝ) ^ (a - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos zero_lt_one hx (by linarith)) (Real.exp_nonneg _)
    _ = Real.exp (-x) := by rw [Real.one_rpow, one_mul]

end UpperIncompleteGamma

/-! ### Negative-index archimedean Whittaker function ($m < 0$) -/

section NegativeWhittaker

/-- The archimedean Whittaker function $\mathcal{W}_m(s, v)$ for negative index $m < 0$ and
$v > 0$, defined by the confluent hypergeometric integral valid for
$\mathrm{Re}(s + (n - 1) / 2) > -1$. -/
noncomputable def whittakerWNeg (n : ℕ) (m : ℝ) (s : ℂ) (v : ℝ) : ℂ :=
  (4 * Real.pi * |m| * v : ℂ) ^ (s + (1 - (n : ℂ)) / 2) *
      Complex.exp (-(4 * Real.pi * |m| * v : ℂ)) /
      Complex.Gamma (s + ((n : ℂ) + 1) / 2) *
    ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(4 * Real.pi * |m| * v : ℂ) * t) *
        (t : ℂ) ^ (s + ((n : ℂ) - 1) / 2) *
        (1 + (t : ℂ)) ^ (s - ((n : ℂ) + 1) / 2)

/-- Defining formula for `UnitaryShimura.whittakerWNeg`. -/
theorem whittakerWNeg_def (n : ℕ) (m : ℝ) (s : ℂ) (v : ℝ) :
    whittakerWNeg n m s v =
      (4 * Real.pi * |m| * v : ℂ) ^ (s + (1 - (n : ℂ)) / 2) *
          Complex.exp (-(4 * Real.pi * |m| * v : ℂ)) /
          Complex.Gamma (s + ((n : ℂ) + 1) / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-(4 * Real.pi * |m| * v : ℂ) * t) *
            (t : ℂ) ^ (s + ((n : ℂ) - 1) / 2) *
            (1 + (t : ℂ)) ^ (s - ((n : ℂ) + 1) / 2) := by
  rw [whittakerWNeg]

private lemma integral_Ioi_add_right (g : ℝ → ℝ) (z : ℝ) :
    (∫ w in Set.Ioi (0 : ℝ), g (w + z)) = ∫ u in Set.Ioi z, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun u ↦ (Set.Ioi z).indicator g u) z]
  congr 1; ext w
  by_cases hw : 0 < w
  · rw [indicator_of_mem (Set.mem_Ioi.mpr hw), indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
  · rw [indicator_of_notMem (by simpa using hw),
      indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith)]

private lemma integral_exp_neg_mul_Ioi {b : ℝ} (hb : 0 < b) :
    (∫ w in Set.Ioi (0 : ℝ), Real.exp (-b * w)) = b⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one neg_one_lt_zero hb
  have heq : EqOn (fun w : ℝ ↦ Real.exp (-b * w))
      (fun w : ℝ ↦ w ^ (0 : ℝ) * Real.exp (-b * w ^ (1 : ℝ))) (Set.Ioi 0) :=
    fun w _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul, Real.rpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, h]
  norm_num [Real.Gamma_one, Real.rpow_neg_one]

/-- Special value of the negative-index archimedean Whittaker function at $s_0 = (n - 1) / 2$:
for $n \ge 1$, $m < 0$, and $v > 0$,
$\mathcal{W}_m((n - 1)/2, v) = \Gamma(1 - n, 4\pi |m| v)$. -/
theorem whittakerWNeg_at_s0 {n : ℕ} (hn : 1 ≤ n) {m v : ℝ} (hm : m < 0) (hv : 0 < v) :
    whittakerWNeg n m (((n : ℂ) - 1) / 2) v =
      (upperIncompleteGamma (1 - (n : ℝ)) (4 * Real.pi * |m| * v) : ℂ) := by
  set z : ℝ := 4 * Real.pi * |m| * v
  have hm_abs : 0 < |m| := abs_pos.mpr hm.ne
  have hz : 0 < z := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hΓ_pos : 0 < Real.Gamma n := Real.Gamma_pos_of_pos hn_pos
  have hlhs : whittakerWNeg n m (((n : ℂ) - 1) / 2) v =
      ((Real.exp (-z) / Real.Gamma n *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-z * y) * y ^ (n - 1) * (1 + y)⁻¹ : ℝ) : ℂ) := by
    rw [whittakerWNeg_def,
      show (4 * (Real.pi : ℂ) * ((|m| : ℝ) : ℂ) * (v : ℂ)) = (z : ℂ) by simp [z],
      show ((n : ℂ) - 1) / 2 + (1 - (n : ℂ)) / 2 = 0 by ring, Complex.cpow_zero, one_mul,
      show ((n : ℂ) - 1) / 2 + ((n : ℂ) + 1) / 2 = (n : ℂ) by ring,
      show ((n : ℂ) - 1) / 2 + ((n : ℂ) - 1) / 2 = ((n - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring,
      show ((n : ℂ) - 1) / 2 - ((n : ℂ) + 1) / 2 = (-1 : ℂ) by ring]
    have hint_eq : (∫ y in Set.Ioi (0 : ℝ),
          Complex.exp (-(z : ℂ) * y) * (y : ℂ) ^ ((n - 1 : ℕ) : ℂ) *
            (1 + (y : ℂ)) ^ (-1 : ℂ)) =
        ((∫ y in Set.Ioi (0 : ℝ), Real.exp (-z * y) * y ^ (n - 1) * (1 + y)⁻¹ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [Complex.cpow_natCast, Complex.cpow_neg_one]
      simp only [z]; push_cast; ring
    rw [hint_eq, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      show Complex.Gamma (n : ℂ) = (Real.Gamma n : ℂ) by
        rw [← Complex.ofReal_natCast, Complex.Gamma_ofReal]]
    push_cast; rfl
  rw [hlhs]
  congr 1
  symm
  rw [upperIncompleteGamma_def,
    ← integral_Ioi_add_right (fun u ↦ u ^ (1 - (n : ℝ) - 1) * Real.exp (-u)) z]
  have hshift : (∫ w in Set.Ioi (0 : ℝ),
        (w + z) ^ (1 - (n : ℝ) - 1) * Real.exp (-(w + z))) =
      Real.exp (-z) * ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) * (w + z) ^ (-(n : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [show (1 - (n : ℝ) - 1) = -(n : ℝ) by ring,
      show -(w + z) = -z + -w by ring, Real.exp_add]; ring
  rw [hshift]
  let F : ℝ → ℝ → ℝ := fun w y ↦ Real.exp (-(1 + y) * w) * (Real.exp (-z * y) * y ^ (n - 1))
  have hlaplace (w : ℝ) (hw : w ∈ Set.Ioi (0 : ℝ)) :
      Real.exp (-w) * (w + z) ^ (-(n : ℝ)) =
        (Real.Gamma n)⁻¹ * ∫ y in Set.Ioi (0 : ℝ), F w y := by
    have hwz : 0 < w + z := by linarith [Set.mem_Ioi.mp hw]
    have hq : -1 < ((n - 1 : ℕ) : ℝ) := by
      linarith [show (0 : ℝ) ≤ (n - 1 : ℕ) from Nat.cast_nonneg _]
    have hG := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one hq hwz
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    rw [hn1, div_one, div_one, mul_one] at hG
    have hcongr : (∫ y in Set.Ioi (0 : ℝ), F w y) =
        Real.exp (-w) * ∫ y in Set.Ioi (0 : ℝ),
          y ^ ((n - 1 : ℕ) : ℝ) * Real.exp (-(w + z) * y ^ (1 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      dsimp only [F]
      rw [Real.rpow_natCast, Real.rpow_one, mul_left_comm (Real.exp (-(1 + y) * w)),
        ← mul_assoc, ← Real.exp_add, show -z * y + -(1 + y) * w = -w + -(w + z) * y by ring,
        Real.exp_add]
      ring
    rw [hcongr, hG]
    have : Real.Gamma n ≠ 0 := hΓ_pos.ne'
    field_simp
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦
          Real.exp (-(1 + p.2) * p.1) * (Real.exp (-z * p.2) * p.2 ^ (n - 1))) := by fun_prop
      exact hc.aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      dsimp only [Function.uncurry, F]
      exact (integrableOn_exp_mul_Ioi (by linarith : -(1 + y) < 0) 0).mul_const _
    · have hdom : IntegrableOn (fun y : ℝ ↦ Real.exp (-z * y) * y ^ ((n - 1 : ℕ) : ℝ))
          (Set.Ioi 0) :=
        integrableOn_exp_mul_rpow_Ioi hz
          (by linarith [show (0 : ℝ) ≤ (n - 1 : ℕ) from Nat.cast_nonneg _])
      have hval_int : IntegrableOn
          (fun y : ℝ ↦ (1 + y)⁻¹ * (Real.exp (-z * y) * y ^ (n - 1))) (Set.Ioi 0) := by
        have hm_val : AEStronglyMeasurable
            (fun y : ℝ ↦ (1 + y)⁻¹ * (Real.exp (-z * y) * y ^ (n - 1)))
            (volume.restrict (Set.Ioi 0)) := by
          refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioi
          have hy0 : 0 < y := Set.mem_Ioi.mp hy
          exact (((continuousAt_const.add continuousAt_id).inv₀ (by simp; linarith)).mul
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
              (continuousAt_id.pow _))).continuousWithinAt
        refine hdom.mono' hm_val ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy0 : 0 < y := Set.mem_Ioi.mp hy
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_natCast]
        have hinv_le : (1 + y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        nlinarith [show 0 ≤ Real.exp (-z * y) * y ^ (n - 1) by positivity]
      refine IntegrableOn.congr_fun hval_int (fun y hy ↦ ?_) measurableSet_Ioi
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      have h1y : 0 < 1 + y := by linarith
      dsimp only [Function.uncurry]
      have heq : EqOn (fun w : ℝ ↦ ‖F w y‖)
          (fun w : ℝ ↦ Real.exp (-(1 + y) * w) * (Real.exp (-z * y) * y ^ (n - 1)))
          (Set.Ioi 0) :=
        fun w _ ↦ Real.norm_of_nonneg (by positivity)
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_mul_const,
        integral_exp_neg_mul_Ioi h1y]
  calc Real.exp (-z) * ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) * (w + z) ^ (-(n : ℝ))
      = Real.exp (-z) * ∫ w in Set.Ioi (0 : ℝ),
          (Real.Gamma n)⁻¹ * ∫ y in Set.Ioi (0 : ℝ), F w y := by
        rw [setIntegral_congr_fun measurableSet_Ioi hlaplace]
    _ = Real.exp (-z) / Real.Gamma n *
          ∫ w in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F w y := by
        rw [integral_const_mul, ← mul_assoc, div_eq_mul_inv]
    _ = Real.exp (-z) / Real.Gamma n *
          ∫ y in Set.Ioi (0 : ℝ), ∫ w in Set.Ioi (0 : ℝ), F w y := by
        rw [integral_integral_swap hF_int]
    _ = Real.exp (-z) / Real.Gamma n *
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-z * y) * y ^ (n - 1) * (1 + y)⁻¹ := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have hy0 : 0 < y := Set.mem_Ioi.mp hy
        dsimp only [F]
        rw [integral_mul_const, integral_exp_neg_mul_Ioi (by linarith : 0 < 1 + y)]; ring

private lemma abs_log_le_add_rpow_neg_quarter {t : ℝ} (ht : 0 < t) :
    |Real.log t| ≤ t + 4 * t ^ (-1 / 4 : ℝ) := by
  rcases le_or_gt 1 t with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hlog : Real.log t ≤ t - 1 := by
      linarith [Real.add_one_le_exp (Real.log t), Real.exp_log ht]
    linarith [Real.rpow_nonneg ht.le (-1 / 4)]
  · rw [abs_of_neg (Real.log_neg ht h1)]
    have hq_pos : 0 < t ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
    have hlog_q : Real.log (t ^ (-1 / 4 : ℝ)) ≤ t ^ (-1 / 4 : ℝ) - 1 := by
      linarith [Real.add_one_le_exp (Real.log (t ^ (-1 / 4 : ℝ))), Real.exp_log hq_pos]
    rw [Real.log_rpow ht] at hlog_q
    linarith

/-- The negative-index archimedean Whittaker function is complex-differentiable at
$s_0 = (n - 1) / 2$ for $n \ge 1$, $m < 0$, and $v > 0$. -/
theorem differentiableAt_whittakerWNeg_at_s0 {n : ℕ} (hn : 1 ≤ n) {m v : ℝ} (hm : m < 0)
    (hv : 0 < v) :
    DifferentiableAt ℂ (fun s ↦ whittakerWNeg n m s v) (((n : ℂ) - 1) / 2) := by
  set z : ℝ := 4 * Real.pi * |m| * v
  have hm_abs : 0 < |m| := abs_pos.mpr hm.ne
  have hz : 0 < z := by positivity
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  set s₀ : ℂ := ((n : ℂ) - 1) / 2
  have hΓ_ne : ∀ k : ℕ, s₀ + ((n : ℂ) + 1) / 2 ≠ -(k : ℂ) := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [s₀] at hre; simp at hre
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn, show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hd_pre : DifferentiableAt ℂ
      (fun s : ℂ ↦ (z : ℂ) ^ (s + (1 - (n : ℂ)) / 2) * Complex.exp (-(z : ℂ)) /
        Complex.Gamma (s + ((n : ℂ) + 1) / 2)) s₀ := by
    have hd1 : DifferentiableAt ℂ (fun s : ℂ ↦ (z : ℂ) ^ (s + (1 - (n : ℂ)) / 2)) s₀ :=
      ((hasDerivAt_id' s₀).add_const _).differentiableAt.const_cpow (Or.inl hz_ne)
    have hd2 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s + ((n : ℂ) + 1) / 2)) s₀ :=
      DifferentiableAt.fun_comp' s₀ (g := Complex.Gamma) (f := fun s ↦ s + ((n : ℂ) + 1) / 2)
        (Complex.differentiableAt_Gamma _ hΓ_ne)
        ((hasDerivAt_id' s₀).add_const _).differentiableAt
    exact (hd1.mul (differentiableAt_const _)).div hd2 (Complex.Gamma_ne_zero hΓ_ne)
  let F : ℂ → ℝ → ℂ := fun s t ↦
    Complex.exp (-(z : ℂ) * t) * (t : ℂ) ^ (s + ((n : ℂ) - 1) / 2) *
      (1 + (t : ℂ)) ^ (s - ((n : ℂ) + 1) / 2)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    F s t * (Complex.log (t : ℂ) + Complex.log (1 + (t : ℂ)))
  let bound : ℝ → ℝ := fun t ↦
    Real.exp (-z * t) *
      ((2 * t ^ (3 / 4 : ℝ) + 4 * t ^ (-1 / 2 : ℝ)) +
        (2 * t ^ ((n : ℝ) + 1) + 4 * t ^ ((n : ℝ) - 1 / 4)))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdom : IntegrableOn (fun t : ℝ ↦
        (2 * (Real.exp (-z * t) * t ^ (3 / 4 : ℝ)) +
          4 * (Real.exp (-z * t) * t ^ (-1 / 2 : ℝ))) +
        (2 * (Real.exp (-z * t) * t ^ ((n : ℝ) + 1)) +
          4 * (Real.exp (-z * t) * t ^ ((n : ℝ) - 1 / 4)))) (Set.Ioi 0) :=
      (((integrableOn_exp_mul_rpow_Ioi hz (by norm_num)).const_mul 2).add
        ((integrableOn_exp_mul_rpow_Ioi hz (by norm_num)).const_mul 4)).add
        (((integrableOn_exp_mul_rpow_Ioi hz (by linarith)).const_mul 2).add
          ((integrableOn_exp_mul_rpow_Ioi hz (by linarith)).const_mul 4))
    exact hdom.congr_fun (fun t _ ↦ by dsimp [bound]; ring) measurableSet_Ioi
  have hmeas_all : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro s
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa)
    have h1t_slit : (1 : ℂ) + (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have hc1 : ContinuousAt (fun x : ℝ ↦ Complex.exp (-(z : ℂ) * x)) t :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    have hc2 : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (s + ((n : ℂ) - 1) / 2)) t :=
      Complex.continuous_ofReal.continuousAt.cpow continuousAt_const ht_slit
    have hc3 : ContinuousAt (fun x : ℝ ↦ (1 + (x : ℂ)) ^ (s - ((n : ℂ) + 1) / 2)) t :=
      (continuousAt_const.add Complex.continuous_ofReal.continuousAt).cpow
        continuousAt_const h1t_slit
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  have hFs0_int : IntegrableOn (F s₀) (Set.Ioi (0 : ℝ)) := by
    have hdom := integrableOn_exp_mul_rpow_Ioi hz
      (r := ((n - 1 : ℕ) : ℝ)) (by linarith [show (0 : ℝ) ≤ (n - 1 : ℕ) from Nat.cast_nonneg _])
    refine hdom.mono' (hmeas_all s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1t : 0 < 1 + t := by linarith
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show (-(z : ℂ) * (t : ℂ)).re = -z * t by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos h1t,
      show (s₀ + ((n : ℂ) - 1) / 2).re = ((n - 1 : ℕ) : ℝ) by
        simp only [s₀]; rw [Nat.cast_sub hn]; simp,
      show (s₀ - ((n : ℂ) + 1) / 2).re = -1 by simp [s₀]; ring,
      Real.rpow_neg_one]
    have hinv : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [show 0 ≤ Real.exp (-z * t) * t ^ ((n - 1 : ℕ) : ℝ) by positivity]
  have hF's0_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine (hmeas_all s₀).mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa)
    have h1t_slit : (1 : ℂ) + (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have hlog1 : ContinuousAt (fun x : ℝ ↦ Complex.log (x : ℂ)) t :=
      ContinuousAt.comp (g := Complex.log) (f := fun x : ℝ ↦ (x : ℂ))
        (continuousAt_clog ht_slit) Complex.continuous_ofReal.continuousAt
    have hlog2 : ContinuousAt (fun x : ℝ ↦ Complex.log (1 + (x : ℂ))) t :=
      ContinuousAt.comp (g := Complex.log) (f := fun x : ℝ ↦ (1 : ℂ) + (x : ℂ))
        (continuousAt_clog h1t_slit)
        (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
    exact (hlog1.add hlog2).continuousWithinAt
  have hd_int : HasDerivAt (fun s ↦ ∫ t in Set.Ioi (0 : ℝ), F s t)
      (∫ t in Set.Ioi (0 : ℝ), F' s₀ t) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 4))
      (Eventually.of_forall hmeas_all) hFs0_int hF's0_meas ?_ hbound_int ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have h1t : 0 < 1 + t := by linarith
      have hdist : ‖s - s₀‖ < 1 / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      have hre_diff_lo : -1 / 4 ≤ (s - s₀).re := by
        have := neg_abs_le (s - s₀).re
        have := (Complex.abs_re_le_norm (s - s₀)).trans hdist.le
        linarith
      have hre_diff_hi : (s - s₀).re ≤ 1 / 4 := (Complex.re_le_norm _).trans hdist.le
      have ha_lo : -1 / 4 ≤ (s + ((n : ℂ) - 1) / 2).re := by
        have heq : (s + ((n : ℂ) - 1) / 2).re = (s - s₀).re + ((n : ℝ) - 1) := by
          simp [s₀]; ring
        linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
      have ha_hi : (s + ((n : ℂ) - 1) / 2).re ≤ n := by
        have heq : (s + ((n : ℂ) - 1) / 2).re = (s - s₀).re + ((n : ℝ) - 1) := by
          simp [s₀]; ring
        linarith
      have hb_hi : (s - ((n : ℂ) + 1) / 2).re ≤ 0 := by
        have heq : (s - ((n : ℂ) + 1) / 2).re = (s - s₀).re - 1 := by simp [s₀]; ring
        linarith
      have ht_pow : t ^ (s + ((n : ℂ) - 1) / 2).re ≤ t ^ (-1 / 4 : ℝ) + t ^ (n : ℝ) := by
        rcases le_or_gt 1 t with h1 | h1
        · calc t ^ (s + ((n : ℂ) - 1) / 2).re ≤ t ^ (n : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 ha_hi
            _ ≤ t ^ (-1 / 4 : ℝ) + t ^ (n : ℝ) := by linarith [Real.rpow_nonneg ht0.le (-1 / 4)]
        · calc t ^ (s + ((n : ℂ) - 1) / 2).re ≤ t ^ (-1 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge ht0 h1.le ha_lo
            _ ≤ t ^ (-1 / 4 : ℝ) + t ^ (n : ℝ) := by linarith [Real.rpow_nonneg ht0.le n]
      have h1t_pow : (1 + t) ^ (s - ((n : ℂ) + 1) / 2).re ≤ 1 := by
        calc (1 + t) ^ (s - ((n : ℂ) + 1) / 2).re ≤ (1 + t) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hb_hi
          _ = 1 := Real.rpow_zero _
      have hlog_bd : ‖Complex.log (t : ℂ) + Complex.log (1 + (t : ℂ))‖ ≤
          2 * t + 4 * t ^ (-1 / 4 : ℝ) := by
        rw [← Complex.ofReal_log ht0.le,
          show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log h1t.le, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
        have h1t_log : |Real.log (1 + t)| ≤ t := by
          rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
          linarith [Real.add_one_le_exp (Real.log (1 + t)), Real.exp_log h1t]
        linarith [abs_add_le (Real.log t) (Real.log (1 + t)),
          abs_log_le_add_rpow_neg_quarter ht0]
      have h1t_norm : ‖(1 + (t : ℂ)) ^ (s - ((n : ℂ) + 1) / 2)‖ =
          (1 + t) ^ (s - ((n : ℂ) + 1) / 2).re := by
        rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos h1t]
      dsimp only [F', F]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
        show (-(z : ℂ) * (t : ℂ)).re = -z * t by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, h1t_norm]
      have hF_le : Real.exp (-z * t) * t ^ (s + ((n : ℂ) - 1) / 2).re *
            (1 + t) ^ (s - ((n : ℂ) + 1) / 2).re ≤
          Real.exp (-z * t) * (t ^ (-1 / 4 : ℝ) + t ^ (n : ℝ)) := by
        calc Real.exp (-z * t) * t ^ (s + ((n : ℂ) - 1) / 2).re *
              (1 + t) ^ (s - ((n : ℂ) + 1) / 2).re
            ≤ Real.exp (-z * t) * t ^ (s + ((n : ℂ) - 1) / 2).re * 1 :=
              mul_le_mul_of_nonneg_left h1t_pow (by positivity)
          _ = Real.exp (-z * t) * t ^ (s + ((n : ℂ) - 1) / 2).re := mul_one _
          _ ≤ Real.exp (-z * t) * (t ^ (-1 / 4 : ℝ) + t ^ (n : ℝ)) :=
              mul_le_mul_of_nonneg_left ht_pow (Real.exp_nonneg _)
      have hprod_eq : Real.exp (-z * t) * (t ^ (-1 / 4 : ℝ) + t ^ (n : ℝ)) *
          (2 * t + 4 * t ^ (-1 / 4 : ℝ)) = bound t := by
        have hp1 : t ^ (-1 / 4 : ℝ) * t = t ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add_one ht0.ne']; ring_nf
        have hp2 : t ^ (-1 / 4 : ℝ) * t ^ (-1 / 4 : ℝ) = t ^ (-1 / 2 : ℝ) := by
          rw [← Real.rpow_add ht0]; ring_nf
        have hp3 : t ^ (n : ℝ) * t = t ^ ((n : ℝ) + 1) :=
          (Real.rpow_add_one ht0.ne' (n : ℝ)).symm
        have hp4 : t ^ (n : ℝ) * t ^ (-1 / 4 : ℝ) = t ^ ((n : ℝ) - 1 / 4) := by
          rw [← Real.rpow_add ht0]; ring_nf
        dsimp only [bound]
        calc Real.exp (-z * t) * (t ^ (-1 / 4 : ℝ) + t ^ (n : ℝ)) *
              (2 * t + 4 * t ^ (-1 / 4 : ℝ))
            = Real.exp (-z * t) *
                ((2 * (t ^ (-1 / 4 : ℝ) * t) + 4 * (t ^ (-1 / 4 : ℝ) * t ^ (-1 / 4 : ℝ))) +
                  (2 * (t ^ (n : ℝ) * t) + 4 * (t ^ (n : ℝ) * t ^ (-1 / 4 : ℝ)))) := by ring
          _ = _ := by rw [hp1, hp2, hp3, hp4]
      rw [← hprod_eq]
      exact mul_le_mul hF_le hlog_bd (norm_nonneg _) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have h1t_ne : (1 : ℂ) + (t : ℂ) ≠ 0 := by
        rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hd1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w + ((n : ℂ) - 1) / 2))
          ((t : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Complex.log (t : ℂ) * 1) s :=
        ((hasDerivAt_id' s).add_const _).const_cpow (Or.inl ht_ne)
      have hd2 : HasDerivAt (fun w : ℂ ↦ (1 + (t : ℂ)) ^ (w - ((n : ℂ) + 1) / 2))
          ((1 + (t : ℂ)) ^ (s - ((n : ℂ) + 1) / 2) * Complex.log (1 + (t : ℂ)) * 1) s :=
        ((hasDerivAt_id' s).sub_const _).const_cpow (Or.inl h1t_ne)
      have hd := (hd1.const_mul (Complex.exp (-(z : ℂ) * t))).mul hd2
      refine hd.congr_deriv ?_
      dsimp only [F', F]; ring
  have hfun : (fun s ↦ whittakerWNeg n m s v) = fun s ↦
      ((z : ℂ) ^ (s + (1 - (n : ℂ)) / 2) * Complex.exp (-(z : ℂ)) /
        Complex.Gamma (s + ((n : ℂ) + 1) / 2)) * ∫ t in Set.Ioi (0 : ℝ), F s t := by
    ext s; simp [whittakerWNeg_def, z, F]
  rw [hfun]
  exact hd_pre.mul hd_int.differentiableAt

/-- Exponential decay bound for the negative-index archimedean Whittaker function at
$s_0 = (n - 1) / 2$: for $n \ge 1$ and $m < 0$,
$\mathcal{W}_m((n - 1)/2, v) = O(e^{-4\pi |m| v})$ as $v \to \infty$. -/
theorem isBigO_whittakerWNeg_at_s0 {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : m < 0) :
    (fun v : ℝ ↦ whittakerWNeg n m (((n : ℂ) - 1) / 2) v)
      =O[Filter.atTop] fun v : ℝ ↦ Real.exp (-(4 * Real.pi * |m| * v)) := by
  have hm_abs : 0 < |m| := abs_pos.mpr hm.ne
  have hc : 0 < 4 * Real.pi * |m| := by positivity
  refine Asymptotics.IsBigO.of_bound ((4 * Real.pi * |m|) ^ (-(n : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with v hv
  have hv0 : 0 < v := by linarith
  rw [whittakerWNeg_at_s0 hn hm hv0, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hz : 0 < 4 * Real.pi * |m| * v := by positivity
  have hle := abs_upperIncompleteGamma_le (a := 1 - (n : ℝ)) (x := 4 * Real.pi * |m| * v)
    (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]) hz
  rw [show (1 - (n : ℝ) - 1) = -(n : ℝ) by ring] at hle
  have hpow : (4 * Real.pi * |m| * v) ^ (-(n : ℝ)) ≤ (4 * Real.pi * |m|) ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hc (by nlinarith)
      (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  exact hle.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _))

/-- For $n \ge 1$ and $m < 0$, $\mathcal{W}_m((n - 1)/2, v) \to 0$ as $v \to \infty$. -/
theorem tendsto_whittakerWNeg_at_s0 {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : m < 0) :
    Tendsto (fun v : ℝ ↦ whittakerWNeg n m (((n : ℂ) - 1) / 2) v) Filter.atTop (𝓝 0) := by
  have hm_abs : 0 < |m| := abs_pos.mpr hm.ne
  have hc : 0 < 4 * Real.pi * |m| := by positivity
  refine tendsto_zero_of_isBigO (isBigO_whittakerWNeg_at_s0 hn hm) ?_
  have hlin : Tendsto (fun v : ℝ ↦ 4 * Real.pi * |m| * v) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin

end NegativeWhittaker

/-! ### Unified archimedean Whittaker function and concrete evaluations -/

section UnifiedWhittaker

/-- Unified archimedean Whittaker function $\mathcal{W}_m(s, v)$ dispatching between the
positive-index ($m \ge 0$) and negative-index ($m < 0$) integral representations. -/
noncomputable def archWhittaker (n : ℕ) (m : ℝ) (s : ℂ) (v : ℝ) : ℂ :=
  if 0 ≤ m then whittakerW n m s v else whittakerWNeg n m s v

/-- Defining formula for `UnitaryShimura.archWhittaker`. -/
theorem archWhittaker_def (n : ℕ) (m : ℝ) (s : ℂ) (v : ℝ) :
    archWhittaker n m s v = if 0 ≤ m then whittakerW n m s v else whittakerWNeg n m s v := by
  rw [archWhittaker]

/-- For $m \ge 0$, `archWhittaker n m s v` agrees with `whittakerW n m s v`. -/
@[simp] theorem archWhittaker_of_nonneg (n : ℕ) {m : ℝ} (hm : 0 ≤ m) (s : ℂ) (v : ℝ) :
    archWhittaker n m s v = whittakerW n m s v := by
  rw [archWhittaker_def, ite_eq_left hm]

/-- For $m < 0$, `archWhittaker n m s v` agrees with `whittakerWNeg n m s v`. -/
@[simp] theorem archWhittaker_of_neg (n : ℕ) {m : ℝ} (hm : m < 0) (s : ℂ) (v : ℝ) :
    archWhittaker n m s v = whittakerWNeg n m s v := by
  rw [archWhittaker_def, ite_eq_right (not_le.mpr hm)]

/-- Concrete evaluation at $n = 2, m = 1, s_0 = 1/2, v = 1$: $\mathcal{W}_1(1/2, 1) = 1$. -/
theorem whittakerW_two_one_half_one : whittakerW 2 1 (1 / 2) 1 = 1 := by
  simpa [show ((2 : ℂ) - 1) / 2 = 1 / 2 by norm_num] using whittakerW_at_s0 2 1 1

/-- Concrete evaluation at $n = 1, m = -1, s_0 = 0, v = 1$:
$\mathcal{W}_{-1}(0, 1) = \Gamma(0, 4\pi)$. -/
theorem whittakerWNeg_one_neg_one_zero_one :
    whittakerWNeg 1 (-1) 0 1 = (upperIncompleteGamma 0 (4 * Real.pi) : ℂ) := by
  have h := whittakerWNeg_at_s0 (n := 1) le_rfl (m := -1) (v := 1) (by norm_num) zero_lt_one
  simpa [abs_neg, abs_one] using h

end UnifiedWhittaker

end UnitaryShimura
