module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FinitePrimeCert
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp

/-!
# Rosser–Schoenfeld $n$-th Prime Upper Bound for $n > 20000$

This module converts the explicit lower bounds on Chebyshev's $\theta(x)$ from `ExplicitPsiBound`
into a lower bound on the prime counting function $\pi(x)$ via Abel summation
(`Chebyshev.primeCounting_eq_theta_div_log_add_integral`), anchored at
$\pi(200000) = 17984$ and $\theta(200000) \le 200000$ (`FinitePrimeCert`), and deduces the
Rosser–Schoenfeld upper bound
$$p_{n - 1} \le n (\log n + \log \log n)$$
for every natural number $n > 20000$.
-/

open Real Set MeasureTheory

namespace Nat.ExplicitPrimeAbundancy

/-! ### Certified Logarithm Bounds -/

private lemma log_ge_of_fix {a b : ℕ} {x y : ℝ}
    (ha1 : 1000000000 ≤ a) (ha2 : a ≤ 500000000000000) (hb : b ≤ logFix a)
    (hx : (a : ℝ) / 1000000000 = x) (hy : y + 2 / 1000000000 ≤ (b : ℝ) / 1000000000) :
    y ≤ Real.log x := by
  have h := (abs_le.mp (logFix_sound ha1 ha2)).2
  have hbR : (b : ℝ) ≤ (logFix a : ℝ) := by exact_mod_cast hb
  rw [hx] at h
  linarith

private lemma log_le_of_fix {a b : ℕ} {x y : ℝ}
    (ha1 : 1000000000 ≤ a) (ha2 : a ≤ 500000000000000) (hb : logFix a ≤ b)
    (hx : (a : ℝ) / 1000000000 = x) (hy : (b : ℝ) / 1000000000 + 2 / 1000000000 ≤ y) :
    Real.log x ≤ y := by
  have h := (abs_le.mp (logFix_sound ha1 ha2)).1
  have hbR : (logFix a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [hx] at h
  linarith

private lemma log_div_self_anti {a L : ℝ} (ha : 0 < a) (hla : 1 ≤ Real.log a) (hLe : a ≤ L) :
    Real.log L / L ≤ Real.log a / a := by
  have hLpos : 0 < L := lt_of_lt_of_le ha hLe
  have hdiv : Real.log (L / a) ≤ L / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hLpos.ne' ha.ne'] at hdiv
  rw [div_le_div_iff₀ hLpos ha]
  have h1 : a * Real.log L ≤ a * Real.log a + L - a := by
    have := mul_le_mul_of_nonneg_left hdiv ha.le
    have hmul : a * (L / a - 1) = L - a := by field_simp [ha.ne']
    linarith
  nlinarith

/-! ### Abel Summation Lower Bound on $\pi(x)$ -/

private lemma hasDerivAt_antideriv {c t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u ↦ u / Real.log u ^ 2 + (2 - c) * u / Real.log u ^ 3)
      (1 / Real.log t ^ 2 - c / Real.log t ^ 3 - 3 * (2 - c) / Real.log t ^ 4) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hlog0 : Real.log t ≠ 0 := hlog_pos.ne'
  have hd1 := (hasDerivAt_id t).div ((Real.hasDerivAt_log ht0).pow 2) (pow_ne_zero 2 hlog0)
  have hd2 := ((hasDerivAt_id t).const_mul (2 - c)).div
    ((Real.hasDerivAt_log ht0).pow 3) (pow_ne_zero 3 hlog0)
  have hadd := hd1.add hd2
  have hfn : (id / Real.log ^ 2 + (fun y ↦ (2 - c) * id y) / Real.log ^ 3 : ℝ → ℝ) =
      fun u ↦ u / Real.log u ^ 2 + (2 - c) * u / Real.log u ^ 3 := by
    ext u
    simp [Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  rw [hfn] at hadd
  refine hadd.congr_deriv ?_
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [ht0, hlog0]
  ring

private lemma primeCounting_ge_of_theta_ge {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hx : 200000 ≤ x)
    (hθ : ∀ t ∈ Set.Icc (200000 : ℝ) x, t * (1 - c / Real.log t) ≤ Chebyshev.theta t) :
    x / Real.log x + (1 - c) * x / Real.log x ^ 2 + (2 - c) * x / Real.log x ^ 3 ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hpi_x := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  have hpi_0 := Chebyshev.primeCounting_eq_theta_div_log_add_integral
    (by norm_num : (2 : ℝ) ≤ 200000)
  have hfl0 : ⌊(200000 : ℝ)⌋₊ = 200000 := by norm_num
  rw [hfl0, primeCounting_200000] at hpi_0
  let g : ℝ → ℝ := fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2)
  have hg_int_all : IntegrableOn g (Set.Icc 2 x) volume :=
    Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hg_int_1 : IntervalIntegrable g volume 2 200000 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact hg_int_all.mono_set (Set.Icc_subset_Icc_right hx)
  have hg_int_2 : IntervalIntegrable g volume 200000 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact hg_int_all.mono_set (Set.Icc_subset_Icc_left (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hg_int_1 hg_int_2
  let F : ℝ → ℝ := fun u ↦ u / Real.log u ^ 2 + (2 - c) * u / Real.log u ^ 3
  let F' : ℝ → ℝ := fun u ↦
    1 / Real.log u ^ 2 - c / Real.log u ^ 3 - 3 * (2 - c) / Real.log u ^ 4
  have hF_deriv : ∀ t ∈ Set.uIcc (200000 : ℝ) x, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact hasDerivAt_antideriv (by linarith [ht.1])
  have hF'_cont : ContinuousOn F' (Set.Icc (200000 : ℝ) x) := by
    have hlog_c : ContinuousOn Real.log (Set.Icc (200000 : ℝ) x) :=
      Real.continuousOn_log.mono fun t ht ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [ht.1]
    have hlog_ne : ∀ t ∈ Set.Icc (200000 : ℝ) x, Real.log t ≠ 0 := fun t ht ↦
      (Real.log_pos (by linarith [ht.1])).ne'
    have h1 : ContinuousOn (fun u ↦ (1 : ℝ) / Real.log u ^ 2) (Set.Icc 200000 x) :=
      continuousOn_const.div (hlog_c.pow 2) fun t ht ↦ pow_ne_zero 2 (hlog_ne t ht)
    have h2 : ContinuousOn (fun u ↦ c / Real.log u ^ 3) (Set.Icc 200000 x) :=
      continuousOn_const.div (hlog_c.pow 3) fun t ht ↦ pow_ne_zero 3 (hlog_ne t ht)
    have h3 : ContinuousOn (fun u ↦ 3 * (2 - c) / Real.log u ^ 4) (Set.Icc 200000 x) :=
      continuousOn_const.div (hlog_c.pow 4) fun t ht ↦ pow_ne_zero 4 (hlog_ne t ht)
    exact (h1.sub h2).sub h3
  have hF'_int : IntervalIntegrable F' volume 200000 x :=
    hF'_cont.intervalIntegrable_of_Icc hx
  have hftc : (∫ t in (200000 : ℝ)..x, F' t) = F x - F 200000 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
  have hpt : ∀ t ∈ Set.Icc (200000 : ℝ) x, F' t ≤ g t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hθt := hθ t ht
    have hstep1 : t * (1 - c / Real.log t) / (t * Real.log t ^ 2) ≤ g t :=
      div_le_div_of_nonneg_right hθt (by positivity)
    have hrew : t * (1 - c / Real.log t) / (t * Real.log t ^ 2) =
        1 / Real.log t ^ 2 - c / Real.log t ^ 3 := by
      field_simp [ht_pos.ne', hlt_pos.ne']
    have htail_nn : 0 ≤ 3 * (2 - c) / Real.log t ^ 4 := by
      have : 0 ≤ 2 - c := by linarith
      positivity
    dsimp [F']
    linarith
  have hint_le : F x - F 200000 ≤ ∫ t in (200000 : ℝ)..x, g t := by
    rw [← hftc]
    exact intervalIntegral.integral_mono_on hx hF'_int hg_int_2 hpt
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog0_pos : 0 < Real.log 200000 := Real.log_pos (by norm_num)
  have hθx_div : x / Real.log x - c * x / Real.log x ^ 2 ≤ Chebyshev.theta x / Real.log x := by
    have h1 := div_le_div_of_nonneg_right (hθ x ⟨hx, le_rfl⟩) hlogx_pos.le
    have hrew : x * (1 - c / Real.log x) / Real.log x =
        x / Real.log x - c * x / Real.log x ^ 2 := by
      field_simp [hlogx_pos.ne']
    linarith
  have hθ0_div : Chebyshev.theta 200000 / Real.log 200000 ≤ 200000 / Real.log 200000 :=
    div_le_div_of_nonneg_right theta_200000_le hlog0_pos.le
  have hC0 : (200000 : ℝ) / Real.log 200000 + F 200000 ≤ 17984 := by
    have hl0 : (122 : ℝ) / 10 ≤ Real.log 200000 := log_200000_ge
    have h1 : (200000 : ℝ) / Real.log 200000 ≤ 200000 / (122 / 10) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl0
    have h2 : (200000 : ℝ) / Real.log 200000 ^ 2 ≤ 200000 / (122 / 10) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hl0 2)
    have h3 : (2 - c) * 200000 / Real.log 200000 ^ 3 ≤ 2 * 200000 / (122 / 10) ^ 3 := by
      have hnum : (2 - c) * 200000 ≤ 2 * 200000 := by linarith
      calc (2 - c) * 200000 / Real.log 200000 ^ 3
          ≤ 2 * 200000 / Real.log 200000 ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 2 * 200000 / (122 / 10) ^ 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (pow_le_pow_left₀ (by norm_num) hl0 3)
    dsimp [F]
    linarith
  have hmain_eq : x / Real.log x - c * x / Real.log x ^ 2 + F x =
      x / Real.log x + (1 - c) * x / Real.log x ^ 2 + (2 - c) * x / Real.log x ^ 3 := by
    dsimp [F]; ring
  have h17984 : ((17984 : ℕ) : ℝ) = 17984 := by norm_num
  rw [h17984] at hpi_0
  linarith

/-! ### Algebraic Step from $\pi(x)$ Lower Bound to $p_{n - 1} \le n (\log n + \log \log n)$ -/

private lemma poly_step_small {L ll : ℝ} (hL : 99 / 10 ≤ L) (hll_lo : 229 / 100 ≤ ll)
    (hll_hi : ll ≤ 1485 / 1000 + L / 12) :
    (L + ll + ll / L) ^ 3 ≤
      (L + ll) * ((L + ll + ll / L) ^ 2 + (3 / 20 : ℝ) * (L + ll + ll / L) + 23 / 20) := by
  have hLpos : 0 < L := by linarith
  set u : ℝ := ll / L
  set Y : ℝ := L + ll + u
  have hll_nn : 0 ≤ ll := by linarith
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hu_hi : u ≤ 24 / 100 := by
    dsimp [u]
    rw [div_le_iff₀ hLpos]
    linarith
  have hY_ge : (12 : ℝ) ≤ Y := by dsimp [Y]; linarith
  have hY_pos : 0 < Y := by linarith
  set a : ℝ := 1485 / 1000 + L / 12
  have ha_nn : 0 ≤ a := by dsimp [a]; linarith
  have hinner_ge : (3 / 100 : ℝ) ≤
      (3 / 20 - u) * Y + (23 / 20 - 3 / 20 * u) := by
    have hid : (3 / 20 - u) * Y + (23 / 20 - 3 / 20 * u) =
        3 / 20 * L + 23 / 20 - 17 / 20 * ll - ll ^ 2 / L - ll ^ 2 / L ^ 2 := by
      dsimp [u, Y]; field_simp [hLpos.ne']; ring
    rw [hid]
    have hsq : ll ^ 2 ≤ a ^ 2 := by nlinarith
    have hdiv1 : ll ^ 2 / L ≤ a ^ 2 / L := div_le_div_of_nonneg_right hsq hLpos.le
    have hdiv2 : ll ^ 2 / L ^ 2 ≤ a ^ 2 / L ^ 2 := div_le_div_of_nonneg_right hsq (by positivity)
    have hmono : 3 / 20 * L + 23 / 20 - 17 / 20 * a - a ^ 2 / L - a ^ 2 / L ^ 2 ≤
        3 / 20 * L + 23 / 20 - 17 / 20 * ll - ll ^ 2 / L - ll ^ 2 / L ^ 2 := by linarith
    have hpoly : (3 / 100 : ℝ) ≤
        3 / 20 * L + 23 / 20 - 17 / 20 * a - a ^ 2 / L - a ^ 2 / L ^ 2 := by
      set t : ℝ := L - 99 / 10
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have hnum : 0 ≤ (188397 / 40000 : ℝ) + 437129 / 40000 * t +
          62939 / 36000 * t ^ 2 + 13 / 180 * t ^ 3 := by positivity
      have hrew : 3 / 20 * L + 23 / 20 - 17 / 20 * a - a ^ 2 / L - a ^ 2 / L ^ 2 - 3 / 100 =
          ((188397 / 40000 : ℝ) + 437129 / 40000 * t +
            62939 / 36000 * t ^ 2 + 13 / 180 * t ^ 3) / L ^ 2 := by
        have hLt : L = 99 / 10 + t := by dsimp [t]; ring
        dsimp [a]; rw [hLt]; field_simp [hLpos.ne']; ring
      have hdiv_nn : 0 ≤ ((188397 / 40000 : ℝ) + 437129 / 40000 * t +
          62939 / 36000 * t ^ 2 + 13 / 180 * t ^ 3) / L ^ 2 := by positivity
      linarith
    exact hpoly.trans hmono
  have hY_mul : (23 / 20 : ℝ) * u ≤ Y * ((3 / 20 - u) * Y + (23 / 20 - 3 / 20 * u)) := by
    have h1 : Y * (3 / 100 : ℝ) ≤ Y * ((3 / 20 - u) * Y + (23 / 20 - 3 / 20 * u)) :=
      mul_le_mul_of_nonneg_left hinner_ge hY_pos.le
    nlinarith
  have hexp : (L + ll) * (Y ^ 2 + 3 / 20 * Y + 23 / 20) - Y ^ 3 =
      Y * ((3 / 20 - u) * Y + (23 / 20 - 3 / 20 * u)) - 23 / 20 * u := by
    have hLll : L + ll = Y - u := by dsimp [Y]; ring
    rw [hLll]; ring
  linarith

private lemma poly_step_large {L ll : ℝ} (hL : 114 ≤ L) (hll_nn : 0 ≤ ll)
    (hu_hi : ll / L ≤ 42 / 1000) :
    (L + ll + ll / L) ^ 3 ≤
      (L + ll) * ((L + ll + ll / L) ^ 2 + (1 / 20 : ℝ) * (L + ll + ll / L) + 21 / 20) := by
  set u : ℝ := ll / L
  set Y : ℝ := L + ll + u
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hY_ge : (114 : ℝ) ≤ Y := by dsimp [Y]; linarith
  have hexp : (L + ll) * (Y ^ 2 + 1 / 20 * Y + 21 / 20) - Y ^ 3 =
      (1 / 20 - u) * Y ^ 2 + (21 / 20 - 1 / 20 * u) * Y - 21 / 20 * u := by
    have hLll : L + ll = Y - u := by dsimp [Y]; ring
    rw [hLll]; ring
  have h1 : 0 ≤ (1 / 20 - u) * Y ^ 2 := by
    have : 0 ≤ 1 / 20 - u := by linarith
    positivity
  have h2 : (21 / 20 : ℝ) * u ≤ (21 / 20 - 1 / 20 * u) * Y := by nlinarith
  linarith

private lemma n_le_primeCounting_of_poly {c n : ℕ} {x Y : ℝ}
    (hc0 : 0 < (c : ℝ) / 20) (hc1 : (c : ℝ) / 20 < 1)
    (hn : 0 < n) (hx_eq : x = (n : ℝ) * (Real.log n + Real.log (Real.log n)))
    (hx_ge : 200000 ≤ x) (hY_ge : Real.log x ≤ Y)
    (hθ : ∀ t ∈ Set.Icc (200000 : ℝ) x, t * (1 - ((c : ℝ) / 20) / Real.log t) ≤ Chebyshev.theta t)
    (hpoly : Y ^ 3 ≤ (Real.log n + Real.log (Real.log n)) *
      (Y ^ 2 + (1 - (c : ℝ) / 20) * Y + (2 - (c : ℝ) / 20))) :
    n ≤ Nat.primeCounting ⌊x⌋₊ := by
  have hpi := primeCounting_ge_of_theta_ge hc0 hc1 hx_ge hθ
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hY_pos : 0 < Y := lt_of_lt_of_le hlogx_pos hY_ge
  have h1c_nn : 0 ≤ 1 - (c : ℝ) / 20 := by linarith
  have h2c_nn : 0 ≤ 2 - (c : ℝ) / 20 := by linarith
  have hdec1 : x / Y ≤ x / Real.log x := div_le_div_of_nonneg_left hx_pos.le hlogx_pos hY_ge
  have hdec2 : (1 - (c : ℝ) / 20) * x / Y ^ 2 ≤ (1 - (c : ℝ) / 20) * x / Real.log x ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hlogx_pos.le hY_ge 2)
  have hdec3 : (2 - (c : ℝ) / 20) * x / Y ^ 3 ≤ (2 - (c : ℝ) / 20) * x / Real.log x ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hlogx_pos.le hY_ge 3)
  have hn_le : (n : ℝ) ≤
      x / Y + (1 - (c : ℝ) / 20) * x / Y ^ 2 + (2 - (c : ℝ) / 20) * x / Y ^ 3 := by
    have hrhs : x / Y + (1 - (c : ℝ) / 20) * x / Y ^ 2 + (2 - (c : ℝ) / 20) * x / Y ^ 3 =
        (n : ℝ) * ((Real.log n + Real.log (Real.log n)) *
          (Y ^ 2 + (1 - (c : ℝ) / 20) * Y + (2 - (c : ℝ) / 20))) / Y ^ 3 := by
      rw [hx_eq]; field_simp [hY_pos.ne']
    rw [hrhs, le_div_iff₀ (by positivity)]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hcast : (n : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by linarith
  exact_mod_cast hcast

/-! ### Public Main Theorem for $n > 20000$ -/

/-- For every natural number $n > 20000$, the one-indexed $n$-th prime satisfies
$p_{n - 1} \le n (\log n + \log \log n)$. -/
public theorem rosserSchoenfeld_gt_20000 {n : ℕ} (hn : 20000 < n) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)) := by
  have hn20001 : (20001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20001 ≤ n)
  set L : ℝ := Real.log (n : ℝ)
  set ll : ℝ := Real.log L
  have hlog20001 : (99 : ℝ) / 10 ≤ Real.log 20001 :=
    log_ge_of_fix (a := 20001000000000) (b := 9903000000)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have hL_ge : (99 : ℝ) / 10 ≤ L :=
    hlog20001.trans (Real.log_le_log (by norm_num) hn20001)
  have hLpos : 0 < L := by linarith
  have hlog99 : (229 : ℝ) / 100 ≤ Real.log (99 / 10) :=
    log_ge_of_fix (a := 9900000000) (b := 2292000000)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have hll_ge : (229 : ℝ) / 100 ≤ ll :=
    hlog99.trans (Real.log_le_log (by norm_num) hL_ge)
  set u : ℝ := ll / L
  set Y : ℝ := L + ll + u
  set x : ℝ := (n : ℝ) * (L + ll)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hx_ge : (200000 : ℝ) ≤ x := by dsimp [x]; nlinarith
  have hlogx_le_Y : Real.log x ≤ Y := by
    have hx_fac : x = (n : ℝ) * L * (1 + u) := by
      dsimp [x, u]; field_simp [hLpos.ne']
    have hlogx : Real.log x = L + ll + Real.log (1 + u) := by
      rw [hx_fac, Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) hLpos.ne']
    have hlog1u : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    dsimp [Y]
    linarith
  have hpi_ge : n ≤ Nat.primeCounting ⌊x⌋₊ := by
    by_cases hx120 : Real.log x ≤ 120
    · have hlog12 : Real.log 12 ≤ 2485 / 1000 :=
        log_le_of_fix (a := 12000000000) (b := 2484950000)
          (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
      have hll_hi : ll ≤ 1485 / 1000 + L / 12 := by
        have hdiv : Real.log (L / 12) ≤ L / 12 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        rw [Real.log_div hLpos.ne' (by norm_num)] at hdiv
        linarith
      refine n_le_primeCounting_of_poly (c := 17) (by norm_num) (by norm_num) (by omega)
        rfl hx_ge hlogx_le_Y ?_ ?_
      · intro t ht
        have hlt120 : Real.log t ≤ 120 :=
          (Real.log_le_log (by linarith [ht.1]) ht.2).trans hx120
        have h := theta_ge_of_ge_200000_le ht.1 hlt120
        norm_num at h ⊢
        exact h
      · have h := poly_step_small hL_ge hll_ge hll_hi
        norm_num at h ⊢
        exact h
    · have hlog114 : Real.log 114 ≤ 474 / 100 :=
        log_le_of_fix (a := 114000000000) (b := 4737000000)
          (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
      have hL114 : (114 : ℝ) ≤ L := by
        by_contra hlt
        have hlt' : L < 114 := lt_of_not_ge hlt
        have hll_114 : ll ≤ 474 / 100 :=
          (Real.log_le_log hLpos hlt'.le).trans hlog114
        have hu_114 : u ≤ 474 / 990 := by
          dsimp [u]
          rw [div_le_iff₀ hLpos]
          nlinarith
        have hY_lt : Y < 120 := by dsimp [Y]; linarith
        linarith [not_le.mp hx120]
      have hu_hi : u ≤ 42 / 1000 := by
        have hl114_ge : (1 : ℝ) ≤ Real.log 114 := by
          have h4 : (4 : ℝ) ≤ 114 := by norm_num
          have hl4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
          linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
        have hanti := log_div_self_anti (by norm_num : (0 : ℝ) < 114) hl114_ge hL114
        have h1 : Real.log 114 / 114 ≤ (474 / 100 : ℝ) / 114 :=
          div_le_div_of_nonneg_right hlog114 (by norm_num)
        dsimp [u]
        linarith
      refine n_le_primeCounting_of_poly (c := 19) (by norm_num) (by norm_num) (by omega)
        rfl hx_ge hlogx_le_Y ?_ ?_
      · intro t ht
        have h := theta_ge_of_ge_200000 ht.1
        norm_num at h ⊢
        exact h
      · have h := poly_step_large hL114 (by linarith) hu_hi
        norm_num at h ⊢
        exact h
  have hnth_le : Nat.nth Nat.Prime (n - 1) ≤ ⌊x⌋₊ := by
    have hlt : n - 1 < Nat.count Nat.Prime (⌊x⌋₊ + 1) := by
      have : Nat.primeCounting ⌊x⌋₊ = Nat.count Nat.Prime (⌊x⌋₊ + 1) := rfl
      omega
    have hlt' : Nat.nth Nat.Prime (n - 1) < ⌊x⌋₊ + 1 :=
      (Nat.gc_count_nth Nat.infinite_setOfPred_prime).lt_iff_lt.mp hlt
    omega
  have hcast : (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnth_le
  exact hcast.trans (Nat.floor_le (by linarith))

end Nat.ExplicitPrimeAbundancy
