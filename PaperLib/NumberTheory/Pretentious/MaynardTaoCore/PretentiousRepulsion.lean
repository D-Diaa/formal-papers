module

public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.PretentiousTriangle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
import TauCeti.NumberTheory.LSeries.DirichletEulerLog

/-!
# Pretentious Repulsion, Vertical $L$-Function Bounds, and Uniqueness

Elementary vertical and real-axis upper bounds for `riemannZeta` and nonprincipal Dirichlet
$L$-functions, combined with the Euler-log pretentious distance bridges from `PretentiousTriangle`
to prove:

* **Elementary vertical and real-axis upper bounds**:
  `norm_riemannZeta_le_log_add_inv`, `norm_riemannZeta_two_add_I_le`, and
  `norm_LFunction_real_le_log_level`.
* **Archimedean pretentious repulsion**: `exists_archimedean_pretentious_repulsion`,
  `exists_archimedean_pretentious_repulsion_max`, and the real-valued unimodular lower bound
  `exists_real_unimodular_distanceSq_archTwist_ge`.
* **Character repulsion and uniqueness**: `exists_lifted_character_pretentious_repulsion`,
  `exists_distinct_character_pretentious_repulsion`,
  `eq_and_heq_of_isPretentious_dirichletTwist`, and `eq_of_isPretentious_dirichletTwist`.

All results are proved unconditionally from standard Lean axioms.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Pretentious

/-! ### Elementary vertical and real-axis upper bounds -/

section VerticalBounds

private lemma sum_Ico_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; abel

private lemma harmonic_sum_le_one_add_log (U : ℕ) (hU : 1 ≤ U) :
    ∑ n ∈ Finset.Icc 1 U, (1 : ℝ) / n ≤ 1 + Real.log U := by
  induction U with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', show (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 =
        -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) by push_cast; field_simp; ring] at h1
      linarith [ih hm1]

private lemma sum_inv_sq_Ico_le {U N : ℕ} (hU : 1 ≤ U) (hN : U + 1 ≤ N) :
    ∑ n ∈ Finset.Ico (U + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (U : ℝ) := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n - 1 : ℕ) : ℝ)
  refine (Finset.sum_le_sum fun n hn ↦ ?_ :
      _ ≤ ∑ n ∈ Finset.Ico (U + 1) N, (g n - g (n + 1))).trans
    (by rw [sum_Ico_sub g hN]; dsimp only [g]; rw [Nat.add_sub_cancel]
        linarith [show (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) by positivity])
  have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
  have hnr2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  dsimp only [g]
  rw [Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) by
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring]
  exact div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)

private lemma hasDerivAt_ofReal_cpow {s : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x :=
  HasDerivAt.comp_ofReal (by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (x : ℂ)).cpow_const (c := s)
      (Or.inl (by exact_mod_cast hx : 0 < (x : ℂ).re)))

private lemma norm_cpow_neg_sub_le {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu1 : (n : ℝ) ≤ u) (hu2 : u ≤ (n : ℝ) + 1) :
    ‖(u : ℂ) ^ (-s) - (n : ℂ) ^ (-s)‖ ≤ ‖s‖ / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbd : ∀ x ∈ Set.Icc (n : ℝ) (n + 1),
      ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ / (n : ℝ) ^ 2 := fun x hx ↦ by
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hn_pos.trans_le hx.1),
      show (-s - 1).re = -(s.re + 1) by simp; ring]
    have hpow : x ^ (-(s.re + 1)) ≤ (n : ℝ) ^ (-2 : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith))
    exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg s)).trans_eq (by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, div_eq_mul_inv])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ ↦ (r : ℂ) ^ (-s)) (s := Set.Icc (n : ℝ) (n + 1))
    (fun x hx ↦ (hasDerivAt_ofReal_cpow (hn_pos.trans_le hx.1)).hasDerivWithinAt) hbd
    (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ⟨hu1, hu2⟩
  rw [Complex.ofReal_natCast] at hmvt
  have hdist : ‖u - (n : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu1)]; linarith
  exact hmvt.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ ‖s‖ / (n : ℝ) ^ 2))

private lemma tendsto_norm_nat_cpow_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun N : ℕ ↦ ‖(N : ℂ) ^ z‖) atTop (𝓝 0) :=
  ((tendsto_rpow_neg_atTop (by linarith : 0 < -z.re)).comp tendsto_natCast_atTop_atTop).congr'
    (by filter_upwards [eventually_ge_atTop 1] with N hN
        rw [Function.comp_apply, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hN), neg_neg])

/-- **Elementary vertical upper bound for `riemannZeta`**: for all $1 < \sigma \le 2$ and
$t \ne 0$, $\|\zeta(\sigma + it)\| \le 2 + \log(3 + |t|) + |t|^{-1}$. -/
theorem norm_riemannZeta_le_log_add_inv {σ t : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ht : t ≠ 0) :
    ‖riemannZeta ((σ : ℂ) + Complex.I * t)‖ ≤ 2 + Real.log (3 + |t|) + 1 / |t| := by
  set s : ℂ := (σ : ℂ) + Complex.I * t
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_gt1 : 1 < s.re := by rwa [hs_re]
  have hs_norm : ‖s‖ ≤ 2 + |t| := by
    have h1 := norm_add_le (σ : ℂ) (Complex.I * (t : ℂ))
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at h1; linarith
  have h1ms_norm : |t| ≤ ‖1 - s‖ := by
    rw [← show |(1 - s).im| = |t| by simp [hs_im]]; exact Complex.abs_im_le_norm (1 - s)
  have h1ms_ne : (1 : ℂ) - s ≠ 0 := fun h0 ↦
    ht (by
      have h := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.one_im, hs_im, zero_sub, Complex.zero_im,
        neg_eq_zero] at h
      exact h)
  set U : ℕ := ⌈2 + |t|⌉₊
  have hU_ge : 2 + |t| ≤ (U : ℝ) := Nat.le_ceil _
  have hU1 : 1 ≤ U := by exact_mod_cast (by linarith [abs_nonneg t] : (1 : ℝ) ≤ (U : ℝ))
  have hU_le : (U : ℝ) ≤ 3 + |t| := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 + |t| by positivity)]
  have hU_pos : (0 : ℝ) < U := Nat.cast_pos.mpr hU1
  have hs_ne0 : s ≠ 0 := fun h0 ↦ by
    have h := congrArg Complex.re h0
    simp only [hs_re, Complex.zero_re] at h
    linarith
  have htend_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    have htsum : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) (riemannZeta s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs_gt1]
      refine ((LSeriesSummable_of_bounded_of_one_lt_re (f := fun _ ↦ (1 : ℂ)) (m := 1)
        (fun _ _ ↦ norm_one.le) hs_gt1).congr fun n ↦ ?_).hasSum
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term, Complex.zero_cpow hs_ne0]
      · simp [LSeries.term_of_ne_zero hn]
    refine (htsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    rw [Function.comp_apply, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), Nat.cast_zero,
      Complex.zero_cpow hs_ne0, div_zero, zero_add,
      show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext k; simp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.cpow_neg, one_div]
  have hint_id : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      ∫ u in (a : ℝ)..(b : ℝ), (u : ℂ) ^ (-s) =
        ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := fun a b ha hab ↦ by
    have hderiv : ∀ x ∈ Set.uIcc (a : ℝ) (b : ℝ),
        HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := fun x hx ↦ by
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hab)] at hx
      convert (hasDerivAt_ofReal_cpow ((Nat.cast_pos.mpr ha).trans_le hx.1)).div_const
        (1 - s) using 1
      rw [show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ h1ms_ne]
    have hcont : IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) ^ (-s)) MeasureTheory.volume
        (a : ℝ) (b : ℝ) := ContinuousOn.intervalIntegrable fun x hx ↦ by
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hab)] at hx
      exact (hasDerivAt_ofReal_cpow
        ((Nat.cast_pos.mpr ha).trans_le hx.1)).continuousAt.continuousWithinAt
    simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  have hbd_N : ∀ N : ℕ, U + 1 ≤ N →
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
        (1 + Real.log (U : ℝ)) + ‖(N : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s)‖ / |t| +
          1 / |t| + ‖s‖ / (U : ℝ) := fun N hN ↦ by
    rw [show Finset.Icc 1 N = Finset.Icc 1 U ∪ Finset.Icc (U + 1) N by ext k; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
    have hhead : ‖∑ n ∈ Finset.Icc 1 U, (n : ℂ) ^ (-s)‖ ≤ 1 + Real.log (U : ℝ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ ?_).trans
        (harmonic_sum_le_one_add_log U hU1))
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1),
        Complex.neg_re, hs_re]
      exact (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) (Nat.one_le_cast.mpr hn1)
        (by linarith)).trans_eq (by rw [Real.rpow_neg_one, one_div])
    have hsum_int : ∫ u in ((U + 1 : ℕ) : ℝ)..(N : ℝ), (u : ℂ) ^ (-s) =
        ∑ n ∈ Finset.Ico (U + 1) N, ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s) := by
      have htele := sum_Ico_sub (fun n : ℕ ↦ -((n : ℂ) ^ (1 - s) / (1 - s))) hN
      rw [hint_id (U + 1) N (by omega) hN]
      refine (by ring : (((N : ℂ) ^ (1 - s) - ((U + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s)) =
        -(((U + 1 : ℕ) : ℂ) ^ (1 - s) / (1 - s)) - -((N : ℂ) ^ (1 - s) / (1 - s))).trans
        (htele.symm.trans (Finset.sum_congr rfl fun n hn ↦ ?_))
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      rw [hint_id n (n + 1) hn1 (Nat.le_succ n)]; ring
    have hsplitN : ∑ n ∈ Finset.Icc (U + 1) N, (n : ℂ) ^ (-s) =
        (N : ℂ) ^ (-s) + (∫ u in ((U + 1 : ℕ) : ℝ)..(N : ℝ), (u : ℂ) ^ (-s)) +
          ∑ n ∈ Finset.Ico (U + 1) N,
            ((n : ℂ) ^ (-s) - ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)) := by
      rw [show Finset.Icc (U + 1) N = insert N (Finset.Ico (U + 1) N) by ext k; simp; omega,
        Finset.sum_insert (by simp), hsum_int, Finset.sum_sub_distrib]; ring
    have htail_err : ‖∑ n ∈ Finset.Ico (U + 1) N,
        ((n : ℂ) ^ (-s) - ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s))‖ ≤
          ‖s‖ / (U : ℝ) := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum
          (g := fun n : ℕ ↦ ‖s‖ * ((1 : ℝ) / (n : ℝ) ^ 2)) fun n hn ↦ ?_)).trans ?_
      · have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        have hconst : (n : ℂ) ^ (-s) = ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℂ) ^ (-s) := by
          rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
        have hcont : IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) ^ (-s)) MeasureTheory.volume
            (n : ℝ) ((n + 1 : ℕ) : ℝ) := ContinuousOn.intervalIntegrable fun x hx ↦ by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          exact (hasDerivAt_ofReal_cpow
            ((Nat.cast_pos.mpr hn1).trans_le hx.1)).continuousAt.continuousWithinAt
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hcont]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u : ℝ ↦ (n : ℂ) ^ (-s) - (u : ℂ) ^ (-s))
          (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ)) (C := ‖s‖ / (n : ℝ) ^ 2) fun u hu ↦ by
            rw [Set.uIoc_of_le (by push_cast; linarith)] at hu; rw [norm_sub_rev]
            exact norm_cpow_neg_sub_le hs_gt1 hn1 hu.1.le (by push_cast at hu; exact hu.2)
        rw [show |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 by push_cast; norm_num, mul_one] at hle
        exact hle.trans_eq (by ring)
      · rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le hU1 hN) (norm_nonneg s)).trans_eq
          (by ring)
    have hint_norm : ‖∫ u in ((U + 1 : ℕ) : ℝ)..(N : ℝ), (u : ℂ) ^ (-s)‖ ≤
        ‖(N : ℂ) ^ (1 - s)‖ / |t| + 1 / |t| := by
      rw [hint_id (U + 1) N (by omega) hN, norm_div]
      have hU1_norm : ‖((U + 1 : ℕ) : ℂ) ^ (1 - s)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.succ_pos U)),
          show (1 - s).re = 1 - σ by simp [hs_re]]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos U) (by linarith)
      exact (div_le_div₀ (by positivity)
        (by linarith [norm_sub_le ((N : ℂ) ^ (1 - s)) (((U + 1 : ℕ) : ℂ) ^ (1 - s))])
        (abs_pos.mpr ht) h1ms_norm).trans_eq (add_div _ _ _)
    have htailN : ‖∑ n ∈ Finset.Icc (U + 1) N, (n : ℂ) ^ (-s)‖ ≤
        ‖(N : ℂ) ^ (-s)‖ + (‖(N : ℂ) ^ (1 - s)‖ / |t| + 1 / |t|) + ‖s‖ / (U : ℝ) := by
      rw [hsplitN]; exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl hint_norm)) htail_err)
    linarith [norm_add_le (∑ n ∈ Finset.Icc 1 U, (n : ℂ) ^ (-s))
      (∑ n ∈ Finset.Icc (U + 1) N, (n : ℂ) ^ (-s))]
  have htend_rhs : Tendsto (fun N : ℕ ↦ (1 + Real.log (U : ℝ)) + ‖(N : ℂ) ^ (-s)‖ +
      ‖(N : ℂ) ^ (1 - s)‖ / |t| + 1 / |t| + ‖s‖ / (U : ℝ)) atTop
      (𝓝 ((1 + Real.log (U : ℝ)) + 0 + 0 / |t| + 1 / |t| + ‖s‖ / (U : ℝ))) :=
    ((((tendsto_const_nhds.add (tendsto_norm_nat_cpow_zero (by simp [hs_re]; linarith))).add
      ((tendsto_norm_nat_cpow_zero (by simp [hs_re]; linarith)).div_const |t|)).add
        tendsto_const_nhds).add tendsto_const_nhds)
  have hlim := le_of_tendsto_of_tendsto htend_sum.norm htend_rhs
    (eventually_atTop.mpr ⟨U + 1, hbd_N⟩)
  rw [zero_div] at hlim
  linarith [Real.log_le_log hU_pos hU_le, (div_le_one hU_pos).mpr (hs_norm.trans hU_ge)]

/-- Specialization of `norm_riemannZeta_le_log_add_inv` at $s = 2 + i$:
$\|\zeta(2 + i)\| \le 3 + \log 4$. -/
theorem norm_riemannZeta_two_add_I_le :
    ‖riemannZeta (2 + Complex.I)‖ ≤ 3 + Real.log 4 := by
  have h := norm_riemannZeta_le_log_add_inv (σ := 2) (t := 1) (by norm_num) le_rfl one_ne_zero
  norm_num at h
  linarith

/-- **Elementary real-axis upper bound for nonprincipal Dirichlet $L$-functions**: for every
modulus $M \ge 1$, every nonprincipal character $\chi \pmod{M}$, and every real $\sigma > 1$,
$\|L(\chi, \sigma)\| \le 3 + \log M$. -/
theorem norm_LFunction_real_le_log_level {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ1 : 1 < σ) :
    ‖χ.LFunction (σ : ℂ)‖ ≤ 3 + Real.log M := by
  have hM1 : 1 ≤ M := NeZero.one_le; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let A : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, χ k
  have hA_bd : ∀ n : ℕ, ‖A n‖ ≤ (M : ℝ) := fun n ↦ χ.norm_sum_Icc_le_level hχ n
  have hs_gt1 : 1 < (σ : ℂ).re := by simpa using hσ1
  have htend_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, χ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ))
      atTop (𝓝 (χ.LFunction (σ : ℂ))) := by
    have htsum : HasSum (fun n : ℕ ↦ LSeries.term (fun k ↦ χ k) (σ : ℂ) n)
        (χ.LFunction (σ : ℂ)) := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs_gt1]
      exact (χ.LSeriesSummable_of_one_lt_re hs_gt1).hasSum
    refine (htsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    rw [Function.comp_apply, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), LSeries.term_zero,
      zero_add, show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext k; simp]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n),
        Complex.ofReal_inv, div_eq_mul_inv]
  have habel : ∀ N : ℕ, M + 1 ≤ N →
      ∑ n ∈ Finset.Icc (M + 1) N, χ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
        A N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ) - A M * ((((M + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
          ∑ n ∈ Finset.Ico (M + 1) N,
            A n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) := fun N hN ↦ by
    induction N, hN using Nat.le_induction with
    | base =>
      have hAM : A (M + 1) = A M + χ ((M + 1 : ℕ) : ZMod M) := by
        dsimp only [A]; rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
      rw [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero, hAM]
      ring
    | succ k hk ih =>
      have hAk : A (k + 1) = A k + χ ((k + 1 : ℕ) : ZMod M) := by
        dsimp only [A]; rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      rw [Finset.sum_Icc_succ_top (by omega : M + 1 ≤ k + 1), ih, Finset.sum_Ico_succ_top hk,
        hAk, Complex.ofReal_sub]; ring
  refine le_of_tendsto htend_sum.norm (eventually_atTop.mpr ⟨M + 1, fun N hN ↦ ?_⟩)
  rw [show Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N by ext k; simp; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega), habel N hN]
  have hhead : ‖∑ n ∈ Finset.Icc 1 M, χ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤ 1 + Real.log M := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ ?_).trans
      (harmonic_sum_le_one_add_log M hM1))
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact (mul_le_mul (χ.norm_le_one _)
      (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) (Nat.one_le_cast.mpr hn1) (by linarith))
      (by positivity) zero_le_one).trans_eq (by rw [one_mul, Real.rpow_neg_one, one_div])
  have htail : ‖∑ n ∈ Finset.Ico (M + 1) N,
      A n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))‖ ≤
      (M : ℝ) * (((M + 1 : ℕ) : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ)) := by
    rw [← sum_Ico_sub (fun n : ℕ ↦ (n : ℝ) ^ (-σ)) hN, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hdiff_nn : 0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := sub_nonneg.mpr <|
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn1) (by push_cast; linarith) (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_right (hA_bd n) hdiff_nn
  have hbdA : ∀ k m : ℕ, ‖A k * (((m : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤ (M : ℝ) * (m : ℝ) ^ (-σ) :=
    fun k m ↦ by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
      exact mul_le_mul_of_nonneg_right (hA_bd k) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hM_rpow : (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_nonpos hM_pos (by push_cast; linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) (Nat.one_le_cast.mpr hM1) (by linarith)))
      hM_pos.le).trans_eq (by rw [Real.rpow_neg_one, mul_inv_cancel₀ hM_pos.ne'])
  have htail_all := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le (A N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ))
      (A M * ((((M + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))).trans
        (add_le_add (hbdA N N) (hbdA M (M + 1)))) htail)
  linarith [norm_add_le (∑ n ∈ Finset.Icc 1 M, χ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ))
    (A N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ) - A M * ((((M + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
      ∑ n ∈ Finset.Ico (M + 1) N,
        A n * ((((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)))]

end VerticalBounds

/-! ### Pretentious repulsion and uniqueness of primitive pretentious character -/

section RepulsionAndUniqueness

private lemma norm_mul_conj_le_one' {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u * starRingEnd ℂ v‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  simpa only [mul_one] using mul_le_mul hu hv (norm_nonneg v) zero_le_one

private lemma one_sub_re_mul_conj_nonneg' {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    0 ≤ 1 - (u * starRingEnd ℂ v).re := by
  linarith [(Complex.re_le_norm _).trans (norm_mul_conj_le_one' hu hv)]

private lemma mul_conj_self_eq_one' {z : ℂ} (hz : ‖z‖ = 1) : z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma conj_dirichletCharacter_eq_inv' {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (a : ZMod Q) :
    starRingEnd ℂ (ψ a) = ψ⁻¹ a := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · exact eq_inv_of_mul_eq_one_right (mul_conj_self_eq_one' <| by
      simpa only [IsUnit.unit_spec] using ψ.unit_norm_eq_one ha.unit)
  · rw [MulChar.map_nonunit ψ ha, map_zero, inv_zero]

private lemma distanceSq_one_dirichletTwist_one (τ x : ℝ) :
    distanceSq (fun _ ↦ 1) (dirichletTwist (1 : DirichletCharacter ℂ 1) τ) x =
      distanceSq (fun _ ↦ 1) (archTwist τ) x := by
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hne : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
  rw [dirichletTwist_apply_of_ne_zero _ τ hne, archTwist_apply_of_ne_zero τ hne,
    show (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 by
      rw [Subsingleton.elim (p : ZMod 1) 1, map_one], one_mul, one_mul, one_mul]

private lemma exp_exp_props {B : ℝ} (hB : 2 ≤ B) {x : ℝ} (hx : Real.exp (Real.exp B) ≤ x) :
    3 ≤ x ∧ (2 : ℝ) < Real.log x ∧ B ≤ Real.log (Real.log x) := by
  have h2e : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h3e : (3 : ℝ) ≤ Real.exp (Real.exp 2) := by linarith [Real.add_one_le_exp (Real.exp 2)]
  have hlogx : Real.exp B ≤ Real.log x :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx)
  exact ⟨h3e.trans ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hB)).trans hx),
    h2e.trans_le ((Real.exp_le_exp.mpr hB).trans hlogx),
    (Real.log_exp B).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogx)⟩

private lemma distance_triangle_symm {f g h : ℕ → ℂ} {x : ℝ}
    (hf : ∀ p ∈ primesInRange 0 x, ‖f p‖ ≤ 1) (hg : ∀ p ∈ primesInRange 0 x, ‖g p‖ ≤ 1)
    (hh : ∀ p ∈ primesInRange 0 x, ‖h p‖ ≤ 1) :
    distance g h x ≤ distance f g x + distance f h x := by
  have htri := distance_triangle (x := x) hg hf hh
  simp only [distance_def] at htri ⊢; rwa [distanceOn_symm g f] at htri

private lemma re_one_add_inv_log_add_I {x t : ℝ} (hx : 1 < x) :
    1 < (((1 + 1 / Real.log x : ℝ) : ℂ) + Complex.I * (t : ℂ)).re := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hlog : 0 < Real.log x := Real.log_pos hx
  linarith [show (0 : ℝ) < 1 / Real.log x by positivity]

private lemma exists_quarter_log_log_le_distanceSq_one_archTwist_exp :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x t : ℝ}, X₀ ≤ x → 1 ≤ |t| →
      |t| ≤ Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) →
        (1 / 4 : ℝ) * Real.log (Real.log x) ≤ distanceSq (fun _ ↦ 1) (archTwist t) x := by
  obtain ⟨C₁, _, hbridge⟩ := exists_log_log_sub_log_norm_riemannZeta_le_distanceSq
  let B : ℝ := max 2 (12 * (C₁ + 3))
  refine ⟨Real.exp (Real.exp B), (exp_exp_props (le_max_left _ _) le_rfl).1,
    fun {x t} hx ht1 htexp ↦ ?_⟩
  obtain ⟨hx3, hlogx_gt2, hllx_ge⟩ := exp_exp_props (le_max_left _ _) hx
  set σ : ℝ := 1 + 1 / Real.log x
  have hσ1 : 1 < σ := by
    dsimp only [σ]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]
    linarith [(div_le_one (by linarith)).mpr (by linarith : (1 : ℝ) ≤ Real.log x)]
  have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht1; linarith
  have hζ := norm_riemannZeta_le_log_add_inv hσ1 hσ2 ht_ne
  have hζ_pos : 0 < ‖riemannZeta ((σ : ℂ) + Complex.I * t)‖ := norm_pos_iff.mpr
    (riemannZeta_ne_zero_of_one_le_re (re_one_add_inv_log_add_I (by linarith)).le)
  have hinv_le : 1 / |t| ≤ 1 := (div_le_one (by linarith)).mpr ht1
  have hrpow_ge1 : (1 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hlog3t : Real.log (3 + |t|) ≤ 2 + (Real.log x) ^ (2 / 3 : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show 3 + |t| ≤ 4 * Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) by
        linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ))])
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_log (by norm_num) (by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq (Real.log_exp 2)
    linarith
  have hlog_ζ : Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * t)‖ ≤
      3 + (2 / 3 : ℝ) * Real.log (Real.log x) := by
    have h1 := Real.log_le_log hζ_pos (show ‖riemannZeta ((σ : ℂ) + Complex.I * t)‖ ≤
      6 * (Real.log x) ^ (2 / 3 : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)] at h1
    have hlog6 : Real.log 6 ≤ 3 := (Real.log_le_log (by norm_num) (by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq (Real.log_exp 3)
    linarith
  have hbr := hbridge t hx3
  rw [show (1 : ℂ) + 1 / (Real.log x : ℂ) + Complex.I * (t : ℂ) =
      (σ : ℂ) + Complex.I * (t : ℂ) by dsimp only [σ]; push_cast; ring] at hbr
  linarith [(le_max_right 2 (12 * (C₁ + 3))).trans hllx_ge]

/-- **Archimedean pretentious repulsion**: for any $A \in \mathbb{R}$, there exists $X_0 \ge 3$
such that for all $x \ge X_0$, any $1$-bounded $f$ on primes $\le x$, and all
$t_1, t_2 \in \mathbb{R}$ with $1 \le |t_1 - t_2| \le (\log x)^A$,
$\frac{1}{2}\sqrt{\log\log x} \le \mathbb{D}(f, n^{it_1}; x) + \mathbb{D}(f, n^{it_2}; x)$. -/
theorem exists_archimedean_pretentious_repulsion (A : ℝ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x →
      ∀ {f : ℕ → ℂ}, (∀ p ∈ primesInRange 0 x, ‖f p‖ ≤ 1) →
      ∀ {t₁ t₂ : ℝ}, 1 ≤ |t₁ - t₂| → |t₁ - t₂| ≤ (Real.log x) ^ A →
        (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.log x)) ≤
          distance f (archTwist t₁) x + distance f (archTwist t₂) x := by
  obtain ⟨X₁, hX₁, hlb⟩ := exists_quarter_log_log_le_distanceSq_one_archTwist_exp
  let K : ℝ := max 1 A
  refine ⟨max X₁ (Real.exp ((3 * K) ^ 3)), hX₁.trans (le_max_left _ _),
    fun {x} hx {f} hf {t₁ t₂} hlo hhi ↦ ?_⟩
  have hlogx_ge : (3 * K) ^ 3 ≤ Real.log x :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx))
  have hK1 : 1 ≤ K := le_max_left 1 A
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x :=
    (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ _).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans_le hlogx_ge1
  have hrpow_le_exp : (Real.log x) ^ A ≤ Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) := by
    set w : ℝ := (Real.log x) ^ (1 / 3 : ℝ)
    have hw_ge : 3 * K ≤ w := by
      have h1 := Real.rpow_le_rpow (by positivity) hlogx_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (3 * K) 3, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1; exact h1
    have hw_sq : w ^ 2 = (Real.log x) ^ (2 / 3 : ℝ) := by
      dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; norm_num
    have hlogw : Real.log (Real.log x) = 3 * Real.log w := by
      dsimp only [w]; rw [Real.log_rpow hlogx_pos]; ring
    have hlw : Real.log w ≤ w := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < w)]
    rw [Real.rpow_def_of_pos hlogx_pos, mul_comm]
    exact Real.exp_le_exp.mpr (by nlinarith [le_max_right 1 A, Real.log_nonneg hlogx_ge1])
  have hsq : (1 / 4 : ℝ) * Real.log (Real.log x) ≤ distanceSq (archTwist t₁) (archTwist t₂) x := by
    rw [distanceSq_def, distanceSqOn_archTwist_eq_one_sub, ← distanceSq_def]
    exact hlb ((le_max_left _ _).trans hx) (by rwa [abs_sub_comm])
      ((by rwa [abs_sub_comm] : |t₂ - t₁| ≤ (Real.log x) ^ A).trans hrpow_le_exp)
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.log x)) ≤
      distance (archTwist t₁) (archTwist t₂) x := by
    rw [show (1 / 2 : ℝ) * Real.sqrt (Real.log (Real.log x)) =
      Real.sqrt ((1 / 4 : ℝ) * Real.log (Real.log x)) by
        rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hsq
  exact hsqrt.trans (distance_triangle_symm hf (fun p _ ↦ norm_archTwist_le_one t₁ p)
    (fun p _ ↦ norm_archTwist_le_one t₂ p))

/-- Max-form corollary of Archimedean pretentious repulsion. -/
theorem exists_archimedean_pretentious_repulsion_max (A : ℝ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x →
      ∀ {f : ℕ → ℂ}, (∀ p ∈ primesInRange 0 x, ‖f p‖ ≤ 1) →
      ∀ {t₁ t₂ : ℝ}, 1 ≤ |t₁ - t₂| → |t₁ - t₂| ≤ (Real.log x) ^ A →
        (1 / 4 : ℝ) * Real.sqrt (Real.log (Real.log x)) ≤
          max (distance f (archTwist t₁) x) (distance f (archTwist t₂) x) := by
  obtain ⟨X₀, hX₀, hrep⟩ := exists_archimedean_pretentious_repulsion A
  refine ⟨X₀, hX₀, fun {x} hx {f} hf {t₁ t₂} hlo hhi ↦ ?_⟩
  linarith [hrep hx hf hlo hhi,
    le_max_left (distance f (archTwist t₁) x) (distance f (archTwist t₂) x),
    le_max_right (distance f (archTwist t₁) x) (distance f (archTwist t₂) x)]

/-- **Real-valued unimodular Archimedean lower bound**: for any function `f` taking values in
$\{-1, 1\}$ on primes, $x \ge X_0$, and $1 \le |t| \le \frac{1}{2}\exp((\log x)^{2/3})$,
$\frac{1}{16}\log\log x \le \mathbb{D}^2(f, n^{it}; x)$. -/
theorem exists_real_unimodular_distanceSq_archTwist_ge :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x →
      ∀ {f : ℕ → ℂ}, (∀ p : ℕ, p.Prime → (f p).im = 0 ∧ ‖f p‖ = 1) →
      ∀ {t : ℝ}, 1 ≤ |t| → |t| ≤ (1 / 2 : ℝ) * Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) →
        (1 / 16 : ℝ) * Real.log (Real.log x) ≤ distanceSq f (archTwist t) x := by
  obtain ⟨X₀, hX₀, hlb⟩ := exists_quarter_log_log_le_distanceSq_one_archTwist_exp
  refine ⟨X₀, hX₀, fun {x} hx {f} hf {t} hlo hhi ↦ ?_⟩
  have hq := hlb (t := 2 * t) hx (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
    (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
  have hf_le : ∀ p ∈ primesInRange 0 x, ‖f p‖ ≤ 1 := fun p hp ↦
    (hf p (mem_primesInRange.mp hp).1).2.le
  have hmul := distanceOn_mul_le hf_le hf_le (fun p _ ↦ norm_archTwist_le_one t p)
    (fun p _ ↦ norm_archTwist_le_one t p)
  have hsq_eq : distanceSq (fun n ↦ f n * f n) (fun n ↦ archTwist t n * archTwist t n) x =
      distanceSq (fun _ ↦ 1) (archTwist (2 * t)) x := by
    rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨him, hnorm⟩ := hf p (mem_primesInRange.mp hp).1
    have hff : f p * f p = 1 := by
      have hns : Complex.normSq (f p) = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rw [Complex.normSq_apply, him, mul_zero, add_zero] at hns
      exact Complex.ext (by simp [Complex.mul_re, him]; nlinarith) (by simp [Complex.mul_im, him])
    rw [hff, ← archTwist_add, two_mul]
  have hdist_le : distance (fun _ ↦ 1) (archTwist (2 * t)) x ≤ 2 * distance f (archTwist t) x := by
    rw [distance_def, distanceOn_def, ← distanceSq_def, ← hsq_eq, distanceSq_def, ← distanceOn_def]
    linarith [show distanceOn f (archTwist t) 0 x = distance f (archTwist t) x from rfl]
  have hpow := pow_le_pow_left₀ (distance_nonneg _ _ _) hdist_le 2
  rw [distance_def, sq_distanceOn (fun _ _ ↦ norm_one.le)
    (fun p _ ↦ norm_archTwist_le_one (2 * t) p), ← distanceSq_def, mul_pow,
    distance_def, sq_distanceOn hf_le (fun p _ ↦ norm_archTwist_le_one t p),
    ← distanceSq_def] at hpow
  linarith

private lemma exists_mul_log_log_le_distanceSq_nonprincipal {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x → ∀ {M : ℕ} [NeZero M], (M : ℝ) ≤ (Real.log x) ^ A →
      ∀ (ξ : DirichletCharacter ℂ M), ξ ≠ 1 →
        (1 - ε) * Real.log (Real.log x) ≤ distanceSq (fun _ ↦ 1) (dirichletTwist ξ 0) x := by
  obtain ⟨C₁, _, hbridge⟩ := exists_log_log_sub_log_norm_LFunction_le_distanceSq
  let K : ℝ := 3 + A; let c : ℝ := 2 / ε
  let B : ℝ := max 2 (2 * (C₁ + Real.log K + |Real.log c| + 1) / ε)
  refine ⟨Real.exp (Real.exp B), (exp_exp_props (le_max_left _ _) le_rfl).1,
    fun {x} hx {M} _ hM ξ hξ_ne ↦ ?_⟩
  obtain ⟨hx3, hlogx_gt2, hllx_ge⟩ := exp_exp_props (le_max_left _ _) hx
  have hllx_ge2 : (2 : ℝ) ≤ Real.log (Real.log x) := (le_max_left 2 _).trans hllx_ge
  set σ : ℝ := 1 + 1 / Real.log x
  have hσ1 : 1 < σ := by
    dsimp only [σ]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
  have hξinv_ne : ξ⁻¹ ≠ 1 := fun h ↦ hξ_ne (by simpa using congrArg Inv.inv h)
  have hL := norm_LFunction_real_le_log_level hξinv_ne hσ1
  have hL_pos : 0 < ‖ξ⁻¹.LFunction (σ : ℂ)‖ := norm_pos_iff.mpr <| by
    rw [← ξ⁻¹.exp_LSeries_eulerLogCoeff (by simpa using hσ1)]; exact Complex.exp_ne_zero _
  have hlogM : Real.log (M : ℝ) ≤ A * Real.log (Real.log x) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos M)) hM
    rwa [Real.log_rpow (by linarith)] at h1
  have hlog_L : Real.log ‖ξ⁻¹.LFunction (σ : ℂ)‖ ≤
      Real.log K + Real.log (Real.log (Real.log x)) := by
    have h1 := Real.log_le_log hL_pos (show ‖ξ⁻¹.LFunction (σ : ℂ)‖ ≤
      K * Real.log (Real.log x) by dsimp only [K]; nlinarith)
    rwa [Real.log_mul (by positivity : (0 : ℝ) < K).ne' (by linarith)] at h1
  have hlllx : Real.log (Real.log (Real.log x)) ≤
      (ε / 2) * Real.log (Real.log x) + Real.log c := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log (Real.log x) / c by positivity)
    rw [Real.log_div (by linarith) (by positivity)] at h1
    have hdiv : Real.log (Real.log x) / c = (ε / 2) * Real.log (Real.log x) := by
      dsimp only [c]; field_simp
    linarith
  have hbr := hbridge ξ 0 hx3
  rw [show (1 : ℂ) + 1 / (Real.log x : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = (σ : ℂ) by
    dsimp only [σ]; push_cast; ring] at hbr
  have hB1 := (div_le_iff₀ hε).mp ((le_max_right 2 _).trans hllx_ge)
  linarith [le_abs_self (Real.log c)]

private lemma distanceSq_dirichletTwist_sameLevel {M : ℕ}
    (ψ₁ ψ₂ : DirichletCharacter ℂ M) (t x : ℝ) :
    distanceSq (dirichletTwist ψ₁ t) (dirichletTwist ψ₂ t) x =
      distanceSq (fun _ ↦ 1) (dirichletTwist (ψ₁⁻¹ * ψ₂) 0) x := by
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp0 : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
  have hprod : dirichletTwist ψ₁ t p * starRingEnd ℂ (dirichletTwist ψ₂ t p) =
      1 * starRingEnd ℂ (dirichletTwist (ψ₁⁻¹ * ψ₂) 0 p) := by
    rw [dirichletTwist_apply_of_ne_zero ψ₁ t hp0, dirichletTwist_apply_of_ne_zero ψ₂ t hp0,
      dirichletTwist_apply_of_ne_zero (ψ₁⁻¹ * ψ₂) 0 hp0, Complex.ofReal_zero, mul_zero,
      Complex.cpow_zero, mul_one, one_mul, ← archTwist_apply_of_ne_zero t hp0, map_mul,
      show (ψ₁⁻¹ * ψ₂) (p : ZMod M) = ψ₁⁻¹ (p : ZMod M) * ψ₂ (p : ZMod M) from rfl,
      map_mul, conj_dirichletCharacter_eq_inv' ψ₂, conj_dirichletCharacter_eq_inv' ψ₁⁻¹, inv_inv]
    rw [show ψ₁ (p : ZMod M) * archTwist t p *
        (ψ₂⁻¹ (p : ZMod M) * starRingEnd ℂ (archTwist t p)) =
      (ψ₁ (p : ZMod M) * ψ₂⁻¹ (p : ZMod M)) *
        (archTwist t p * starRingEnd ℂ (archTwist t p)) by ring,
      mul_conj_self_eq_one' (norm_archTwist_of_ne_zero t hp0), mul_one]
  rw [hprod]

/-- **Distinct same-modulus character pretentious repulsion**. -/
theorem exists_lifted_character_pretentious_repulsion {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x →
      ∀ {M : ℕ} [NeZero M], (M : ℝ) ≤ (Real.log x) ^ A →
      ∀ {ψ₁ ψ₂ : DirichletCharacter ℂ M}, ψ₁ ≠ ψ₂ →
      ∀ (t : ℝ) {f : ℕ → ℂ}, (∀ p ∈ primesInRange 0 x, ‖f p‖ ≤ 1) →
        Real.sqrt ((1 - ε) * Real.log (Real.log x)) ≤
          distance f (dirichletTwist ψ₁ t) x + distance f (dirichletTwist ψ₂ t) x := by
  obtain ⟨X₀, hX₀, hSW⟩ := exists_mul_log_log_le_distanceSq_nonprincipal hA hε
  refine ⟨X₀, hX₀, fun {x} hx {M} _ hM {ψ₁ ψ₂} hne t {f} hf ↦ ?_⟩
  have hξ_ne : ψ₁⁻¹ * ψ₂ ≠ 1 := fun h1 ↦ hne <| by
    simpa only [mul_one, ← mul_assoc, mul_inv_cancel, one_mul] using (congrArg (ψ₁ * ·) h1).symm
  have hlb := hSW hx hM (ψ₁⁻¹ * ψ₂) hξ_ne
  rw [← distanceSq_dirichletTwist_sameLevel ψ₁ ψ₂ t x] at hlb
  exact (Real.sqrt_le_sqrt hlb).trans (distance_triangle_symm hf
    (fun p _ ↦ norm_dirichletTwist_le_one ψ₁ t p) (fun p _ ↦ norm_dirichletTwist_le_one ψ₂ t p))

private lemma distanceSq_le_add_primeFactors_of_dvd' {f₁ g₁ f₂ g₂ : ℕ → ℂ} {Q : ℕ} [NeZero Q]
    {x : ℝ} (hf₂ : ∀ p ∈ primesInRange 0 x, ‖f₂ p‖ ≤ 1)
    (hg₂ : ∀ p ∈ primesInRange 0 x, ‖g₂ p‖ ≤ 1)
    (hdvd : ∀ p ∈ primesInRange 0 x, p ∣ Q → f₁ p * starRingEnd ℂ (g₁ p) = 0)
    (hcop : ∀ p ∈ primesInRange 0 x, ¬ p ∣ Q →
      f₁ p * starRingEnd ℂ (g₁ p) = f₂ p * starRingEnd ℂ (g₂ p)) :
    distanceSq f₁ g₁ x ≤ distanceSq f₂ g₂ x + ∑ p ∈ Q.primeFactors, (1 : ℝ) / p := by
  suffices hsub : distanceSq f₁ g₁ x - distanceSq f₂ g₂ x ≤ ∑ p ∈ Q.primeFactors, (1 : ℝ) / p by
    linarith
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def, ← Finset.sum_sub_distrib]
  refine le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (s := (primesInRange 0 x).filter (· ∣ Q))
      (fun p hp ↦ Nat.mem_primeFactors.mpr
        ⟨(mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_filter.mp hp).2, NeZero.ne Q⟩)
      (fun _ _ _ ↦ by positivity))
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  split_ifs with hpQ
  · rw [hdvd p hp hpQ, Complex.zero_re, sub_zero]
    linarith [div_nonneg (one_sub_re_mul_conj_nonneg' (hf₂ p hp) (hg₂ p hp)) (Nat.cast_nonneg p)]
  · rw [hcop p hp hpQ, sub_self]

/-- **Distinct character pretentious repulsion**. -/
theorem exists_distinct_character_pretentious_repulsion {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x →
      ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂],
      (Nat.lcm q₁ q₂ : ℝ) ≤ (Real.log x) ^ A →
      ∀ {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂},
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ ≠
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ →
      ∀ (t : ℝ) {f : ℕ → ℂ}, (∀ p ∈ primesInRange 0 x, ‖f p‖ ≤ 1) →
        Real.sqrt ((1 - ε) * Real.log (Real.log x)) ≤
          distance f (dirichletTwist χ₁ t) x + distance f (dirichletTwist χ₂ t) x +
            Real.sqrt (∑ p ∈ (Nat.lcm q₁ q₂).primeFactors, (1 : ℝ) / p) := by
  obtain ⟨X₀, hX₀, hSW⟩ := exists_mul_log_log_le_distanceSq_nonprincipal hA hε
  refine ⟨X₀, hX₀, fun {x} hx {q₁ q₂} _ _ hM {χ₁ χ₂} hne t {f} hf ↦ ?_⟩
  let M := Nat.lcm q₁ q₂
  have : NeZero M := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let ψ₁ : DirichletCharacter ℂ M := DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁
  let ψ₂ : DirichletCharacter ℂ M := DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂
  have hξ_ne : ψ₁⁻¹ * ψ₂ ≠ 1 := fun h1 ↦ hne <| by
    simpa only [ψ₁, ψ₂, mul_one, ← mul_assoc, mul_inv_cancel, one_mul] using
      (congrArg (ψ₁ * ·) h1).symm
  have hlb := hSW hx hM (ψ₁⁻¹ * ψ₂) hξ_ne
  rw [← distanceSq_dirichletTwist_sameLevel ψ₁ ψ₂ t x] at hlb
  have hpair : distanceSq (dirichletTwist ψ₁ t) (dirichletTwist ψ₂ t) x ≤
      distanceSq (dirichletTwist χ₁ t) (dirichletTwist χ₂ t) x +
        ∑ p ∈ M.primeFactors, (1 : ℝ) / p :=
    distanceSq_le_add_primeFactors_of_dvd' (Q := M)
      (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t p) (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t p)
      (fun p hp hpM ↦ by
        have hpr := (mem_primesInRange.mp hp).1
        have hnu : ¬ IsUnit (p : ZMod M) := by
          rw [ZMod.isUnit_iff_coprime, hpr.coprime_iff_not_dvd]; exact not_not.mpr hpM
        rw [dirichletTwist_apply_of_ne_zero ψ₁ t hpr.ne_zero, MulChar.map_nonunit ψ₁ hnu,
          zero_mul, zero_mul])
      (fun p hp hpM ↦ by
        have hcop := (mem_primesInRange.mp hp).1.coprime_iff_not_dvd.mpr hpM
        rw [dirichletTwist_changeLevel_eq_of_coprime (Nat.dvd_lcm_left q₁ q₂) χ₁ t hcop,
          dirichletTwist_changeLevel_eq_of_coprime (Nat.dvd_lcm_right q₁ q₂) χ₂ t hcop])
  have hdist_le : Real.sqrt ((1 - ε) * Real.log (Real.log x)) ≤
      distance (dirichletTwist χ₁ t) (dirichletTwist χ₂ t) x +
        Real.sqrt (∑ p ∈ M.primeFactors, (1 : ℝ) / p) := by
    have ha : 0 ≤ distanceSq (dirichletTwist χ₁ t) (dirichletTwist χ₂ t) x :=
      distanceSqOn_nonneg (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t p)
        (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t p)
    have hb : 0 ≤ ∑ p ∈ M.primeFactors, (1 : ℝ) / p :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    refine (Real.sqrt_le_sqrt (hlb.trans hpair)).trans ((Real.sqrt_le_sqrt ?_).trans_eq
      (Real.sqrt_sq (add_nonneg (distance_nonneg _ _ _) (Real.sqrt_nonneg _))))
    rw [distance_def, distanceOn_def, ← distanceSq_def]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (distanceSq (dirichletTwist χ₁ t)
      (dirichletTwist χ₂ t) x), Real.sqrt_nonneg (∑ p ∈ M.primeFactors, (1 : ℝ) / p)]
  linarith [distance_triangle_symm hf (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t p)
    (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t p)]

/-- **Uniqueness of the primitive pretentious character and twist** (dependent equality form). -/
theorem eq_and_heq_of_isPretentious_dirichletTwist {f : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂} {t₁ t₂ : ℝ}
    (hprim₁ : χ₁.IsPrimitive) (hprim₂ : χ₂.IsPrimitive)
    (h₁ : IsPretentious f (dirichletTwist χ₁ t₁))
    (h₂ : IsPretentious f (dirichletTwist χ₂ t₂)) :
    q₁ = q₂ ∧ HEq χ₁ χ₂ ∧ t₁ = t₂ := by
  obtain ⟨R₁, hR₁⟩ := (isPretentious_iff_bddAbove_distance hf
    (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t₁ p)).mp h₁
  obtain ⟨R₂, hR₂⟩ := (isPretentious_iff_bddAbove_distance hf
    (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t₂ p)).mp h₂
  have hdsq_bd : ∀ x : ℝ, distanceSq (dirichletTwist χ₁ t₁) (dirichletTwist χ₂ t₂) x ≤
      (R₁ + R₂) ^ 2 := fun x ↦ by
    have htri := distance_triangle_symm (x := x) (fun p hp ↦ hf p (mem_primesInRange.mp hp).1)
      (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t₁ p)
      (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t₂ p)
    rw [distanceSq_def, ← sq_distanceOn (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t₁ p)
      (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t₂ p)]
    exact pow_le_pow_left₀ (distance_nonneg _ _ _) (by linarith [hR₁ ⟨x, rfl⟩, hR₂ ⟨x, rfl⟩]) 2
  let M : ℕ := Nat.lcm q₁ q₂
  have : NeZero M := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let h1 : q₁ ∣ M := Nat.dvd_lcm_left q₁ q₂; let h2 : q₂ ∣ M := Nat.dvd_lcm_right q₁ q₂
  let ψ : DirichletCharacter ℂ M :=
    (DirichletCharacter.changeLevel h1 χ₁)⁻¹ * DirichletCharacter.changeLevel h2 χ₂
  let τ : ℝ := t₂ - t₁; let S₀ : ℝ := ∑ p ∈ M.primeFactors, (1 : ℝ) / p
  have hψ_bd : ∀ x : ℝ, distanceSq (fun _ ↦ 1) (dirichletTwist ψ τ) x ≤ (R₁ + R₂) ^ 2 + S₀ :=
    fun x ↦ (distanceSq_le_add_primeFactors_of_dvd' (Q := M)
      (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t₁ p)
      (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t₂ p)
      (fun p hp hpM ↦ by
        have hpr := (mem_primesInRange.mp hp).1
        have hnu : ¬ IsUnit (p : ZMod M) := by
          rw [ZMod.isUnit_iff_coprime, hpr.coprime_iff_not_dvd]; exact not_not.mpr hpM
        rw [dirichletTwist_apply_of_ne_zero ψ τ hpr.ne_zero, MulChar.map_nonunit ψ hnu,
          zero_mul, map_zero, mul_zero])
      (fun p hp hpM ↦ by
        have hpr := (mem_primesInRange.mp hp).1
        have hcop := Nat.isCoprime_iff_coprime.mpr (hpr.coprime_iff_not_dvd.mpr hpM)
        have hc1 : (DirichletCharacter.changeLevel h1 χ₁) (p : ZMod M) = χ₁ (p : ZMod q₁) := by
          simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ h1 hcop
        have hc2 : (DirichletCharacter.changeLevel h2 χ₂) (p : ZMod M) = χ₂ (p : ZMod q₂) := by
          simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ h2 hcop
        rw [one_mul, dirichletTwist_apply_of_ne_zero ψ τ hpr.ne_zero,
          dirichletTwist_apply_of_ne_zero χ₁ t₁ hpr.ne_zero,
          dirichletTwist_apply_of_ne_zero χ₂ t₂ hpr.ne_zero, map_mul, map_mul,
          show ψ (p : ZMod M) = (DirichletCharacter.changeLevel h1 χ₁)⁻¹ (p : ZMod M) *
            (DirichletCharacter.changeLevel h2 χ₂) (p : ZMod M) from rfl,
          map_mul, conj_dirichletCharacter_eq_inv', inv_inv, hc1, hc2,
          ← archTwist_apply_of_ne_zero τ hpr.ne_zero, star_archTwist,
          ← archTwist_apply_of_ne_zero t₁ hpr.ne_zero,
          ← archTwist_apply_of_ne_zero t₂ hpr.ne_zero,
          star_archTwist, show -τ = t₁ + (-t₂) by dsimp only [τ]; ring, archTwist_add]; ring)).trans
      (by linarith [hdsq_bd x])
  obtain ⟨C₁, _, hbridge⟩ := exists_log_log_sub_log_norm_LFunction_le_distanceSq
  have hψ1 : ψ = 1 := by
    by_contra hne
    have hψinv_ne : ψ⁻¹ ≠ 1 := fun h ↦ hne (by simpa using congrArg Inv.inv h)
    let K : ℝ := (M : ℝ) * (2 + |τ|)
    let x : ℝ := Real.exp (Real.exp (max 2 (Real.log K + C₁ + (R₁ + R₂) ^ 2 + S₀ + 1)))
    obtain ⟨hx3, hlogx_gt2, hllx_ge⟩ := exp_exp_props (le_max_left _ _) le_rfl (x := x)
    have hllx : Real.log K + C₁ + (R₁ + R₂) ^ 2 + S₀ + 1 ≤ Real.log (Real.log x) :=
      (le_max_right _ _).trans hllx_ge
    set σ : ℝ := 1 + 1 / Real.log x; set s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
    have hs_eq : (1 : ℂ) + 1 / (Real.log x : ℂ) + Complex.I * (τ : ℂ) = s := by
      dsimp only [s, σ]; push_cast; ring
    have hs_re : 1 < s.re := re_one_add_inv_log_add_I (by linarith)
    have hσ_le : σ ≤ 2 := by
      dsimp only [σ]
      linarith [(div_le_one (by linarith)).mpr (by linarith : (1 : ℝ) ≤ Real.log x)]
    have hL_pos : 0 < ‖ψ⁻¹.LFunction s‖ := norm_pos_iff.mpr <| by
      rw [← ψ⁻¹.exp_LSeries_eulerLogCoeff hs_re]; exact Complex.exp_ne_zero _
    have hL_bd : ‖ψ⁻¹.LFunction s‖ ≤ K := by
      have hs_norm : ‖s‖ ≤ 2 + |τ| := by
        have h1 := norm_add_le (σ : ℂ) (Complex.I * (τ : ℂ))
        rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp only [σ]; positivity), norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1; linarith
      calc ‖ψ⁻¹.LFunction s‖ ≤ (M : ℝ) * ‖s‖ / s.re :=
            DirichletCharacter.norm_LFunction_le_level_mul_norm_div_re ψ⁻¹ hψinv_ne
              (zero_lt_one.trans hs_re)
        _ ≤ (M : ℝ) * ‖s‖ / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hs_re.le
        _ ≤ K := by rw [div_one]; exact mul_le_mul_of_nonneg_left hs_norm (Nat.cast_nonneg M)
    have hbr := hbridge ψ τ hx3; rw [hs_eq] at hbr
    linarith [Real.log_le_log hL_pos hL_bd, hψ_bd x]
  have hcl_eq : DirichletCharacter.changeLevel h1 χ₁ = DirichletCharacter.changeLevel h2 χ₂ := by
    simpa only [ψ, mul_one, ← mul_assoc, mul_inv_cancel, one_mul] using
      (congrArg (DirichletCharacter.changeLevel h1 χ₁ * ·) hψ1).symm
  have hev : ∀ᶠ p : ℕ in Filter.cofinite, p.Prime → χ₁ (p : ZMod q₁) = χ₂ (p : ZMod q₂) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop M] with p hpM hprime
    have hcop : IsCoprime (p : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr <|
      hprime.coprime_iff_not_dvd.mpr fun hdvd ↦ (Nat.le_of_dvd (NeZero.pos M) hdvd).not_gt hpM
    have hc1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ h1 hcop
    have hc2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ h2 hcop
    simp only [Int.cast_natCast] at hc1 hc2; rw [← hc1, ← hc2, hcl_eq]
  have hqeq : q₁ = q₂ := hprim₁.level_eq_of_eventually_apply_prime_eq hprim₂ hev
  refine ⟨hqeq, by subst hqeq; exact heq_of_eq (DirichletCharacter.eq_of_eventually_apply_prime_eq
    hev), ?_⟩
  by_contra htne
  have hτ_ne : τ ≠ 0 := sub_ne_zero.mpr (Ne.symm htne)
  have harch_bd : ∀ x : ℝ, distanceSq (fun _ ↦ 1) (archTwist τ) x ≤
      2 * ((R₁ + R₂) ^ 2 + S₀) := fun x ↦ by
    have hcl := distanceSqOn_dirichletTwist_changeLevel_le (one_dvd M)
      (1 : DirichletCharacter ℂ 1) τ (y := 0) (x := x) (f := fun _ ↦ 1) (fun _ _ ↦ norm_one.le)
    rw [show DirichletCharacter.changeLevel (one_dvd M) (1 : DirichletCharacter ℂ 1) =
        (1 : DirichletCharacter ℂ M) from map_one _, ← hψ1, ← distanceSq_def, ← distanceSq_def,
      distanceSq_one_dirichletTwist_one] at hcl
    exact hcl.trans (by linarith [hψ_bd x])
  obtain ⟨C₂, _, hζbridge⟩ := exists_log_log_sub_log_norm_riemannZeta_le_distanceSq
  let Kζ : ℝ := 2 + Real.log (3 + |τ|) + 1 / |τ|
  let x : ℝ := Real.exp (Real.exp (max 2 (Real.log Kζ + C₂ + 2 * ((R₁ + R₂) ^ 2 + S₀) + 1)))
  obtain ⟨hx3, hlogx_gt2, hllx_ge⟩ := exp_exp_props (le_max_left _ _) le_rfl (x := x)
  have hllx : Real.log Kζ + C₂ + 2 * ((R₁ + R₂) ^ 2 + S₀) + 1 ≤ Real.log (Real.log x) :=
    (le_max_right _ _).trans hllx_ge
  set σ : ℝ := 1 + 1 / Real.log x
  have hσ1 : 1 < σ := by
    dsimp only [σ]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]
    linarith [(div_le_one (by linarith)).mpr (by linarith : (1 : ℝ) ≤ Real.log x)]
  have hζ_pos : 0 < ‖riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ))‖ := norm_pos_iff.mpr
    (riemannZeta_ne_zero_of_one_le_re (re_one_add_inv_log_add_I (by linarith)).le)
  have hbr := hζbridge τ hx3
  rw [show (1 : ℂ) + 1 / (Real.log x : ℂ) + Complex.I * (τ : ℂ) =
      (σ : ℂ) + Complex.I * (τ : ℂ) by dsimp only [σ]; push_cast; ring] at hbr
  linarith [Real.log_le_log hζ_pos (norm_riemannZeta_le_log_add_inv hσ1 hσ2 hτ_ne), harch_bd x]

/-- **Uniqueness of primitive pretentious character**. -/
theorem eq_of_isPretentious_dirichletTwist {f : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂} {t₁ t₂ : ℝ}
    (hprim₁ : χ₁.IsPrimitive) (hprim₂ : χ₂.IsPrimitive)
    (h₁ : IsPretentious f (dirichletTwist χ₁ t₁))
    (h₂ : IsPretentious f (dirichletTwist χ₂ t₂)) :
    q₁ = q₂ ∧ t₁ = t₂ ∧ (∀ n : ℕ, n.Coprime q₁ → χ₁ (n : ZMod q₁) = χ₂ (n : ZMod q₂)) := by
  obtain ⟨hq, hχ, ht⟩ := eq_and_heq_of_isPretentious_dirichletTwist hf hprim₁ hprim₂ h₁ h₂
  refine ⟨hq, ht, fun n _ ↦ ?_⟩; subst hq; cases hχ; rfl

end RepulsionAndUniqueness

end Pretentious
