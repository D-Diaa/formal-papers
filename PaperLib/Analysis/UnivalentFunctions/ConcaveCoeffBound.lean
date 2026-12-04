module

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Meromorphic.Order

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.UnivalentFunctions.Nunokawa
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Coefficient Bounds for Concave Univalent Functions via Jack's Lemma and Wiener's Inequality

This module proves the analytic-concavity-to-coefficient-bound half of the
Avkhadiev--Pommerenke--Wirths theorem for concave univalent functions on the unit disc with a
simple pole at `p ∈ (0, 1)`.

## Main results

- `Complex.norm_one_sub_add_wiener_le`: Wiener--Fejér algebraic bound on `[0, 1)`.
- `Complex.two_mul_fejer_geom_sum_le`: Fejér-weighted geometric sum estimate via Chebyshev's
  sum inequality.
- `Complex.norm_taylorCoeffZero_le_of_deriv_eq_diskSchur`: sharp Taylor coefficient bound from
  the Schur-function derivative representation on `Metric.ball 0 p`.
- `Complex.exists_isDiskSchur_repr_of_exterior_concave`: second-order Jack's lemma derivation
  of the Schur representation for an exterior-concave map with a simple pole at `0`.
- `Complex.norm_taylorCoeffZero_le_of_exterior_concave`: sharp Taylor coefficient bound for
  normalized exterior-concave univalent functions with a simple pole at `p ∈ (0, 1)`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Part 1: Wiener–Fejér algebraic bounds and Taylor coefficient estimate -/

/-- Auxiliary polynomial factorization for the Wiener monotonicity argument on `[0, 1)`. -/
private lemma wiener_deriv_sq_diff_nonneg {t r x : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hxr : x ≤ r) :
    0 ≤ 4 * (1 - x - t * x + t * r ^ 2) ^ 2 -
      (1 - r ^ 2) ^ 2 * (1 - 2 * t * x + t ^ 2 * r ^ 2) := by
  set u : ℝ := r - x
  set v : ℝ := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hxr
  have hv0 : 0 ≤ v := sub_nonneg.mpr hr1
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have h4v : 0 ≤ 4 - v := by linarith
  have hid :
      4 * (1 - x - t * x + t * r ^ 2) ^ 2 -
        (1 - r ^ 2) ^ 2 * (1 - 2 * t * x + t ^ 2 * r ^ 2) =
      v ^ 3 * (4 - v) * (1 - t + t * v) ^ 2 +
        2 * v * (4 * (1 - t ^ 2) + 4 * t ^ 2 * v + t * v ^ 2 * (4 - v)) * u +
        4 * (t + 1) ^ 2 * u ^ 2 := by dsimp only [u, v]; ring
  rw [hid]
  positivity

/-- Algebraic inequality combining Wiener's coefficient bound for Schur functions with the
Fejér-weighted geometric majorant in the Avkhadiev--Pommerenke--Wirths coefficient proof. -/
theorem norm_one_sub_add_wiener_le {a b : ℝ} (hb0 : 0 < b) (hba : b ≤ a) (ha1 : a < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 - a) * ‖1 - (b : ℂ) * z‖ + ((a - b) / 2) * (1 - ‖z‖ ^ 2) ≤
      (1 - b) * ‖1 - (a : ℂ) * z‖ := by
  set r : ℝ := ‖z‖
  set x : ℝ := z.re
  have hr0 : 0 ≤ r := norm_nonneg z
  have hxr : x ≤ r := Complex.re_le_norm z
  let q : ℝ → ℝ := fun t ↦ 1 - 2 * t * x + t ^ 2 * r ^ 2
  have hsq_eq : ∀ t : ℝ, ‖1 - (t : ℂ) * z‖ ^ 2 = q t := by
    intro t
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 - (t : ℂ) * z).re = 1 - t * x := by simp [x]
    have him : (1 - (t : ℂ) * z).im = -t * z.im := by simp
    have hr2 : r ^ 2 = x ^ 2 + z.im ^ 2 := by
      simpa [r, x, Complex.sq_norm, Complex.normSq_apply, sq] using (Complex.sq_norm z)
    rw [hre, him]; dsimp only [q]; nlinarith
  have hnorm_eq : ∀ t : ℝ, ‖1 - (t : ℂ) * z‖ = Real.sqrt (q t) := fun t ↦ by
    rw [← hsq_eq t, Real.sqrt_sq (norm_nonneg _)]
  have hq_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < q t := by
    intro t ht
    have hlt : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.1, ht.2]
    have hpos : 0 < ‖1 - (t : ℂ) * z‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z); rw [norm_one] at this; linarith
    rw [← hsq_eq t]; positivity
  let g : ℝ → ℝ := fun t ↦ (2 * Real.sqrt (q t) - (1 - r ^ 2)) / (1 - t)
  have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g
        ((2 * (1 - x - t * x + t * r ^ 2) - (1 - r ^ 2) * Real.sqrt (q t)) /
          (Real.sqrt (q t) * (1 - t) ^ 2)) t := by
    intro t ht
    have hqt : 0 < q t := hq_pos t ht
    have hsqrt_pos : 0 < Real.sqrt (q t) := Real.sqrt_pos.mpr hqt
    have h1t : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hq_hd : HasDerivAt q (-2 * x + 2 * t * r ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * x) (-(2 * x)) t := by
        simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const x).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * r ^ 2) (2 * t * r ^ 2) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).mul_const (r ^ 2)
      simpa [q] using h1.fun_add h2
    have hsq_hd : HasDerivAt (fun s ↦ Real.sqrt (q s))
        ((-2 * x + 2 * t * r ^ 2) / (2 * Real.sqrt (q t))) t := hq_hd.sqrt hqt.ne'
    have hnum_hd : HasDerivAt (fun s ↦ 2 * Real.sqrt (q s) - (1 - r ^ 2))
        (2 * ((-2 * x + 2 * t * r ^ 2) / (2 * Real.sqrt (q t)))) t :=
      (hsq_hd.const_mul 2).sub_const (1 - r ^ 2)
    have hden_hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert hnum_hd.fun_div hden_hd h1t using 1
    have hsq2 : Real.sqrt (q t) ^ 2 = q t := Real.sq_sqrt hqt.le
    field_simp [hsqrt_pos.ne', h1t]; dsimp only [q] at hsq2 ⊢; nlinarith [hsq2]
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        exact (hg_deriv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Ico] at ht
    have hmem : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [(hg_deriv t hmem).deriv]
    have hqt : 0 < q t := hq_pos t hmem
    have hsqrt_pos : 0 < Real.sqrt (q t) := Real.sqrt_pos.mpr hqt
    have hden_pos : 0 < Real.sqrt (q t) * (1 - t) ^ 2 := by
      have : 0 < 1 - t := by linarith [ht.2]
      positivity
    apply div_nonneg _ hden_pos.le
    have hlin_nonneg : 0 ≤ 1 - x - t * x + t * r ^ 2 := by
      have hu : 0 ≤ r - x := sub_nonneg.mpr hxr
      have hv : 0 ≤ 1 - r := sub_nonneg.mpr hz
      have h1tv : 0 ≤ 1 - t + t * (1 - r) := by nlinarith [ht.1, ht.2]
      have hid : 1 - x - t * x + t * r ^ 2 =
          (1 - r) * (1 - t + t * (1 - r)) + (1 + t) * (r - x) := by ring
      rw [hid]; nlinarith [ht.1]
    have hsq_le :
        ((1 - r ^ 2) * Real.sqrt (q t)) ^ 2 ≤ (2 * (1 - x - t * x + t * r ^ 2)) ^ 2 := by
      have hdiff := wiener_deriv_sq_diff_nonneg ht.1.le ht.2 hr0 hz hxr
      rw [mul_pow, Real.sq_sqrt hqt.le]; dsimp only [q]; linarith
    nlinarith [hsq_le, hlin_nonneg]
  have hgb_le_ga : g b ≤ g a := hg_mono ⟨hb0.le, hba.trans_lt ha1⟩ ⟨hb0.le.trans hba, ha1⟩ hba
  dsimp only [g] at hgb_le_ga
  rw [← hnorm_eq b, ← hnorm_eq a] at hgb_le_ga
  rw [div_le_div_iff₀ (by linarith : 0 < 1 - b) (by linarith : 0 < 1 - a)] at hgb_le_ga
  linarith

/-- Fejér-weighted geometric sum estimate on `Finset.Ico 1 n` for `p ∈ (0, 1)`. -/
theorem two_mul_fejer_geom_sum_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (n : ℝ)) * p ^ (2 * n - k) ≤
      (p ^ 2 - p ^ (2 * n)) / (1 - p ^ 2) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hn1 : n = 1
  · subst hn1; simp
  have hn2 : 2 ≤ n := by omega
  have hreindex :
      2 * ∑ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (n : ℝ)) * p ^ (2 * n - k) =
        (2 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 n, (j : ℝ) * p ^ (n + j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Ico] at hk
    rw [show 2 * n - k = n + (n - k) by omega, Nat.cast_sub hk.2.le]
    field_simp [hn_pos.ne']
  have hcheb :
      (2 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 n, (j : ℝ) * p ^ (n + j) ≤
        ∑ j ∈ Finset.Ico 1 n, p ^ (n + j) := by
    set s := Finset.Ico 1 n
    have hdbl : ∑ i ∈ s, ∑ j ∈ s, ((j : ℝ) - (i : ℝ)) * (p ^ (n + j) - p ^ (n + i)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      rcases le_total i j with hij | hji
      · have h1 : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hij)
        have h2 : p ^ (n + j) ≤ p ^ (n + i) :=
          pow_le_pow_of_le_one hp0.le hp1.le (Nat.add_le_add_left hij n)
        nlinarith
      · have h1 : (j : ℝ) - (i : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hji)
        have h2 : p ^ (n + i) ≤ p ^ (n + j) :=
          pow_le_pow_of_le_one hp0.le hp1.le (Nat.add_le_add_left hji n)
        nlinarith
    have hcard : (s.card : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.card_Ico, Nat.cast_sub hn, Nat.cast_one]
    have hsum_id : ∑ i ∈ s, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have h0 : ∑ i ∈ s, (i : ℝ) = ∑ i ∈ Finset.range n, (i : ℝ) := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn]; simp [s]
      have hnat : (∑ i ∈ Finset.range n, i) * 2 = n * (n - 1) := Finset.sum_range_id_mul_two n
      have hreal : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        have := congrArg (fun m : ℕ ↦ (m : ℝ)) hnat
        push_cast [Nat.cast_sub hn] at this; exact this
      linarith
    have h1 : ∑ i ∈ s, ∑ j ∈ s, (j : ℝ) * p ^ (n + j) =
        (s.card : ℝ) * ∑ j ∈ s, (j : ℝ) * p ^ (n + j) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, ∑ j ∈ s, (j : ℝ) * p ^ (n + i) =
        (∑ j ∈ s, (j : ℝ)) * ∑ i ∈ s, p ^ (n + i) := by
      simp_rw [← Finset.sum_mul]; rw [← Finset.mul_sum, mul_comm]
    have h3 : ∑ i ∈ s, ∑ j ∈ s, (i : ℝ) * p ^ (n + j) =
        (∑ i ∈ s, (i : ℝ)) * ∑ j ∈ s, p ^ (n + j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h4 : ∑ i ∈ s, ∑ j ∈ s, (i : ℝ) * p ^ (n + i) =
        (s.card : ℝ) * ∑ i ∈ s, (i : ℝ) * p ^ (n + i) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hexpand :
        ∑ i ∈ s, ∑ j ∈ s, ((j : ℝ) - (i : ℝ)) * (p ^ (n + j) - p ^ (n + i)) =
          2 * ((n : ℝ) - 1) * (∑ j ∈ s, (j : ℝ) * p ^ (n + j)) -
            (n : ℝ) * ((n : ℝ) - 1) * (∑ j ∈ s, p ^ (n + j)) := by
      have hsplit : ∀ i j : ℕ, ((j : ℝ) - (i : ℝ)) * (p ^ (n + j) - p ^ (n + i)) =
          (j : ℝ) * p ^ (n + j) - (j : ℝ) * p ^ (n + i) -
            (i : ℝ) * p ^ (n + j) + (i : ℝ) * p ^ (n + i) := fun _ _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4, hcard,
        hsum_id]
      ring
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith
    have hmul : 2 * ∑ j ∈ s, (j : ℝ) * p ^ (n + j) ≤ (n : ℝ) * ∑ j ∈ s, p ^ (n + j) := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]; linarith
  have hterm_le : ∑ j ∈ Finset.Ico 1 n, p ^ (n + j) ≤ ∑ j ∈ Finset.Ico 1 n, p ^ (2 * j) :=
    Finset.sum_le_sum fun j hj ↦
      pow_le_pow_of_le_one hp0.le hp1.le (by rw [Finset.mem_Ico] at hj; omega)
  have hgeom : ∑ j ∈ Finset.Ico 1 n, p ^ (2 * j) = (p ^ 2 - p ^ (2 * n)) / (1 - p ^ 2) := by
    have hsplit : ∑ j ∈ Finset.range n, (p ^ 2) ^ j = 1 + ∑ j ∈ Finset.Ico 1 n, p ^ (2 * j) := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn]
      simp [pow_mul]
    have hne : p ^ 2 ≠ 1 := by nlinarith
    have hsum_rng : ∑ j ∈ Finset.range n, (p ^ 2) ^ j = (1 - p ^ (2 * n)) / (1 - p ^ 2) := by
      rw [geom_sum_eq hne, ← pow_mul]; field_simp [h1p2.ne', sub_ne_zero.mpr hne]; ring
    have : ∑ j ∈ Finset.Ico 1 n, p ^ (2 * j) = (1 - p ^ (2 * n)) / (1 - p ^ 2) - 1 := by linarith
    rw [this]; field_simp [h1p2.ne']; ring
  rw [hreindex]; linarith

/-- Explicit `m`-th iterated derivative of `w ↦ (1 - c * w)⁻¹ ^ 2` away from `1 - c * w = 0`. -/
private lemma iteratedDeriv_inv_sub_mul_sq (c : ℂ) :
    ∀ (m : ℕ) {z : ℂ}, 1 - c * z ≠ 0 →
      iteratedDeriv m (fun w : ℂ ↦ (1 - c * w)⁻¹ ^ 2) z =
        ((m + 1).factorial : ℂ) * c ^ m * (1 - c * z)⁻¹ ^ (m + 2)
  | 0, _, _ => by simp
  | m + 1, z, hz => by
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | 1 - c * w ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hev : iteratedDeriv m (fun w : ℂ ↦ (1 - c * w)⁻¹ ^ 2) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ((m + 1).factorial : ℂ) * c ^ m * (1 - c * w)⁻¹ ^ (m + 2) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact iteratedDeriv_inv_sub_mul_sq c m hw
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id z).const_mul c).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 - c * w)⁻¹) (c / (1 - c * z) ^ 2) z := by
      simpa [neg_neg] using h1.fun_inv hz
    have h3 : HasDerivAt (fun w : ℂ ↦ (1 - c * w)⁻¹ ^ (m + 2))
        (((m + 2 : ℕ) : ℂ) * (1 - c * z)⁻¹ ^ (m + 1) * (c / (1 - c * z) ^ 2)) z := by
      simpa [Nat.add_sub_cancel] using h2.fun_pow (m + 2)
    rw [((h3.const_mul (((m + 1).factorial : ℂ) * c ^ m)).congr_of_eventuallyEq hev).deriv]
    have hfac : ((m + 1 + 1).factorial : ℂ) = ((m + 2 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    have hpow_inv : (1 - c * z)⁻¹ ^ (m + 1 + 2) =
        (1 - c * z)⁻¹ ^ (m + 1) * ((1 - c * z) ^ 2)⁻¹ := by
      rw [show m + 1 + 2 = (m + 1) + 2 by omega, pow_add]; congr 1; rw [inv_pow]
    rw [hfac, hpow_inv, pow_succ, div_eq_mul_inv]
    ring

/-- Taylor coefficient of `w ↦ (1 - c * w)⁻¹ ^ 2` at `0`. -/
private lemma taylorCoeffZero_inv_sub_mul_sq (c : ℂ) (m : ℕ) :
    taylorCoeffZero (fun w : ℂ ↦ (1 - c * w)⁻¹ ^ 2) m = ((m + 1 : ℕ) : ℂ) * c ^ m := by
  rw [taylorCoeffZero_def, iteratedDeriv_inv_sub_mul_sq c m (by simp)]
  simp only [mul_zero, sub_zero, inv_one, one_pow, mul_one, Nat.factorial_succ]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast; field_simp [hfac]

/-- Cauchy product formula for `taylorCoeffZero` of a product of two functions analytic at `0`. -/
private lemma taylorCoeffZero_mul_of_analyticAt {g h : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0) (m : ℕ) :
    taylorCoeffZero (fun z ↦ g z * h z) m =
      ∑ k ∈ Finset.range (m + 1), taylorCoeffZero g k * taylorCoeffZero h (m - k) := by
  rw [taylorCoeffZero_def]
  have hmul := iteratedDeriv_mul (n := m) (x := (0 : ℂ))
    (hg.contDiffAt.of_le (le_top : (m : WithTop ℕ∞) ≤ ⊤))
    (hh.contDiffAt.of_le (le_top : (m : WithTop ℕ∞) ≤ ⊤))
  change iteratedDeriv m (g * h) 0 / (m.factorial : ℂ) = _
  rw [hmul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [taylorCoeffZero_def, taylorCoeffZero_def]
  have hch : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
      (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp [hm_ne, hk_ne, hmk_ne]; rw [← hch]; ring

/-- Sharp Taylor coefficient bound for any function whose derivative on `Metric.ball 0 p`
satisfies the Avkhadiev--Pommerenke--Wirths Schur-function representation. -/
theorem norm_taylorCoeffZero_le_of_deriv_eq_diskSchur {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {f φ : ℂ → ℂ} (hφ : IsDiskSchur φ)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) p,
      deriv f z = (1 - (p : ℂ) ^ 2 * φ 0)⁻¹ *
        ((1 - z / (p : ℂ))⁻¹ ^ 2 - (p : ℂ) ^ 2 * (1 - (p : ℂ) * z)⁻¹ ^ 2 * φ z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ (1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1)) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hφ0_norm : ‖φ 0‖ ≤ 1 := hφ.norm_le_one (by simp)
  have h1p2φ_pos : 0 < ‖1 - (p : ℂ) ^ 2 * φ 0‖ := by
    have hlt : ‖(p : ℂ) ^ 2 * φ 0‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp0.le]; nlinarith
    have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ 2 * φ 0)
    rw [norm_one] at htri; linarith
  have h1p2φ_ne : 1 - (p : ℂ) ^ 2 * φ 0 ≠ 0 := norm_pos_iff.mp h1p2φ_pos
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g₁ : ℂ → ℂ := fun z ↦ (1 - (p : ℂ)⁻¹ * z)⁻¹ ^ 2
  let g₂ : ℂ → ℂ := fun z ↦ (1 - (p : ℂ) * z)⁻¹ ^ 2
  have hg₁_an : AnalyticAt ℂ g₁ 0 :=
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)).pow 2
  have hg₂_an : AnalyticAt ℂ g₂ 0 :=
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)).pow 2
  have hφ_an : AnalyticAt ℂ φ 0 :=
    hφ.differentiableOn.analyticAt (isOpen_ball.mem_nhds (by simp))
  have hev_deriv : deriv f =ᶠ[𝓝 0]
      fun z ↦ (1 - (p : ℂ) ^ 2 * φ 0)⁻¹ * (g₁ z - (p : ℂ) ^ 2 * (φ z * g₂ z)) := by
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hp0)] with z hz
    rw [hderiv z hz]; dsimp only [g₁, g₂]; rw [div_eq_inv_mul]; ring
  have htc_deriv : taylorCoeffZero (deriv f) (n - 1) = (n : ℂ) * taylorCoeffZero f n := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.sub_add_cancel hn]
    have hfac_nat : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => exact Nat.factorial_succ m
    have hfac : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by exact_mod_cast hfac_nat
    have hne : ((n - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    rw [hfac]; field_simp [hn_ne, hne]
  have hit_eq :
      iteratedDeriv (n - 1) (deriv f) 0 =
        (1 - (p : ℂ) ^ 2 * φ 0)⁻¹ *
          (iteratedDeriv (n - 1) g₁ 0 -
            (p : ℂ) ^ 2 * iteratedDeriv (n - 1) (fun z ↦ φ z * g₂ z) 0) := by
    rw [(hev_deriv.iteratedDeriv (n - 1)).self_of_nhds, iteratedDeriv_const_mul_field]
    have hsub := iteratedDeriv_sub (n := n - 1) (x := (0 : ℂ))
      (hg₁_an.contDiffAt.of_le le_top)
      (((analyticAt_const (v := (p : ℂ) ^ 2)).mul (hφ_an.mul hg₂_an)).contDiffAt.of_le le_top)
    change (1 - (p : ℂ) ^ 2 * φ 0)⁻¹ *
      iteratedDeriv (n - 1) (g₁ - (fun _ ↦ (p : ℂ) ^ 2) * (φ * g₂)) 0 = _
    rw [hsub]
    congr 2
    exact iteratedDeriv_const_mul_field (c := (p : ℂ) ^ 2) (f := fun z ↦ φ z * g₂ z)
  have htc_eq :
      (n : ℂ) * taylorCoeffZero f n =
        (1 - (p : ℂ) ^ 2 * φ 0)⁻¹ *
          (taylorCoeffZero g₁ (n - 1) -
            (p : ℂ) ^ 2 * taylorCoeffZero (fun z ↦ φ z * g₂ z) (n - 1)) := by
    rw [← htc_deriv, taylorCoeffZero_def, hit_eq, taylorCoeffZero_def, taylorCoeffZero_def]; ring
  have htc_g₁ : taylorCoeffZero g₁ (n - 1) = (n : ℂ) * (p : ℂ)⁻¹ ^ (n - 1) := by
    rw [taylorCoeffZero_inv_sub_mul_sq, Nat.sub_add_cancel hn]
  have htc_prod :
      taylorCoeffZero (fun z ↦ φ z * g₂ z) (n - 1) =
        φ 0 * ((n : ℂ) * (p : ℂ) ^ (n - 1)) +
          ∑ k ∈ Finset.Ico 1 n,
            taylorCoeffZero φ k * (((n - k : ℕ) : ℂ) * (p : ℂ) ^ (n - 1 - k)) := by
    rw [taylorCoeffZero_mul_of_analyticAt hφ_an hg₂_an, Nat.sub_add_cancel hn,
      Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn]
    have h0 : ∑ k ∈ Finset.Ico 0 1, taylorCoeffZero φ k * taylorCoeffZero g₂ (n - 1 - k) =
        φ 0 * ((n : ℂ) * (p : ℂ) ^ (n - 1)) := by
      simp only [Nat.Ico_zero_eq_range, Finset.sum_range_one, Nat.sub_zero, taylorCoeffZero_zero]
      dsimp only [g₂]
      rw [taylorCoeffZero_inv_sub_mul_sq, Nat.sub_add_cancel hn]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [taylorCoeffZero_inv_sub_mul_sq, show n - 1 - k + 1 = n - k by
      rw [Finset.mem_Ico] at hk; omega]
  have hmain_id :
      (1 - (p : ℂ) ^ 2 * φ 0) * (p : ℂ) ^ (n - 1) * taylorCoeffZero f n =
        (1 - (p : ℂ) ^ (2 * n) * φ 0) -
          ∑ k ∈ Finset.Ico 1 n,
            (((1 - (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (2 * n - k) * taylorCoeffZero φ k := by
    apply mul_left_cancel₀ hn_ne
    have hstep1 : (1 - (p : ℂ) ^ 2 * φ 0) * ((n : ℂ) * taylorCoeffZero f n) =
        (n : ℂ) * (p : ℂ)⁻¹ ^ (n - 1) - (p : ℂ) ^ 2 * (φ 0 * ((n : ℂ) * (p : ℂ) ^ (n - 1)) +
          ∑ k ∈ Finset.Ico 1 n,
            taylorCoeffZero φ k * (((n - k : ℕ) : ℂ) * (p : ℂ) ^ (n - 1 - k))) := by
      rw [htc_eq, htc_g₁, htc_prod, mul_inv_cancel_left₀ h1p2φ_ne]
    have hinv : (p : ℂ) ^ (n - 1) * (p : ℂ)⁻¹ ^ (n - 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hp_ne, one_pow]
    have hpow2n : (p : ℂ) ^ (n - 1) * (p : ℂ) ^ 2 * (p : ℂ) ^ (n - 1) = (p : ℂ) ^ (2 * n) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hsum_eq :
        (p : ℂ) ^ (n - 1) * ((p : ℂ) ^ 2 * ∑ k ∈ Finset.Ico 1 n,
          taylorCoeffZero φ k * (((n - k : ℕ) : ℂ) * (p : ℂ) ^ (n - 1 - k))) =
        (n : ℂ) * ∑ k ∈ Finset.Ico 1 n,
          (((1 - (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (2 * n - k) * taylorCoeffZero φ k := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hpowk : (p : ℂ) ^ (n - 1) * (p : ℂ) ^ 2 * (p : ℂ) ^ (n - 1 - k) =
        (p : ℂ) ^ (2 * n - k) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hcoeff : ((n - k : ℕ) : ℂ) = (n : ℂ) * (((1 - (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
        rw [Nat.cast_sub hk.2.le]; push_cast; field_simp [hn_ne]
      calc
        (p : ℂ) ^ (n - 1) * ((p : ℂ) ^ 2 *
            (taylorCoeffZero φ k * (((n - k : ℕ) : ℂ) * (p : ℂ) ^ (n - 1 - k))))
            = ((p : ℂ) ^ (n - 1) * (p : ℂ) ^ 2 * (p : ℂ) ^ (n - 1 - k)) *
                ((n - k : ℕ) : ℂ) * taylorCoeffZero φ k := by ring
        _ = (n : ℂ) * ((((1 - (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (2 * n - k) *
              taylorCoeffZero φ k) := by rw [hpowk, hcoeff]; ring
    calc
      (n : ℂ) * ((1 - (p : ℂ) ^ 2 * φ 0) * (p : ℂ) ^ (n - 1) * taylorCoeffZero f n)
          = (p : ℂ) ^ (n - 1) * ((1 - (p : ℂ) ^ 2 * φ 0) * ((n : ℂ) * taylorCoeffZero f n)) := by
            ring
      _ = (n : ℂ) * ((p : ℂ) ^ (n - 1) * (p : ℂ)⁻¹ ^ (n - 1)) -
            (n : ℂ) * (((p : ℂ) ^ (n - 1) * (p : ℂ) ^ 2 * (p : ℂ) ^ (n - 1)) * φ 0) -
            (p : ℂ) ^ (n - 1) * ((p : ℂ) ^ 2 * ∑ k ∈ Finset.Ico 1 n,
              taylorCoeffZero φ k * (((n - k : ℕ) : ℂ) * (p : ℂ) ^ (n - 1 - k))) := by
            rw [hstep1]; ring
      _ = _ := by rw [hinv, hpow2n, hsum_eq]; ring
  have hnorm_lhs :
      ‖1 - (p : ℂ) ^ 2 * φ 0‖ * p ^ (n - 1) * ‖taylorCoeffZero f n‖ ≤
        ‖1 - (p : ℂ) ^ (2 * n) * φ 0‖ +
          (1 - ‖φ 0‖ ^ 2) *
            ∑ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (n : ℝ)) * p ^ (2 * n - k) := by
    have h1 := congrArg norm hmain_id
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp0.le] at h1
    rw [h1]
    calc
      ‖(1 - (p : ℂ) ^ (2 * n) * φ 0) -
          ∑ k ∈ Finset.Ico 1 n,
            (((1 - (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (2 * n - k) * taylorCoeffZero φ k‖
          ≤ ‖1 - (p : ℂ) ^ (2 * n) * φ 0‖ +
              ∑ k ∈ Finset.Ico 1 n,
                ‖(((1 - (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (2 * n - k) *
                  taylorCoeffZero φ k‖ :=
            (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ ‖1 - (p : ℂ) ^ (2 * n) * φ 0‖ +
            ∑ k ∈ Finset.Ico 1 n,
              (1 - (k : ℝ) / (n : ℝ)) * p ^ (2 * n - k) * (1 - ‖φ 0‖ ^ 2) := by
            gcongr with k hk
            rw [Finset.mem_Ico] at hk
            rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hp0.le]
            have hnonneg : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
              rw [sub_nonneg, div_le_one (by positivity)]; exact Nat.cast_le.mpr hk.2.le
            rw [Real.norm_of_nonneg hnonneg]
            have hwiener : ‖taylorCoeffZero φ k‖ ≤ 1 - ‖φ 0‖ ^ 2 := by
              simpa [taylorCoeffZero_zero] using hφ.norm_taylorCoeffZero_le hk.1
            gcongr
      _ = ‖1 - (p : ℂ) ^ (2 * n) * φ 0‖ +
            (1 - ‖φ 0‖ ^ 2) *
              ∑ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (n : ℝ)) * p ^ (2 * n - k) := by
            rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1p2_pos : 0 < 1 - p ^ 2 := by nlinarith
  have hfejer := two_mul_fejer_geom_sum_le hp hn
  rw [le_div_iff₀ h1p2_pos] at hfejer
  have hwiener_alg := norm_one_sub_add_wiener_le (b := p ^ (2 * n)) (a := p ^ 2)
    (by positivity) (pow_le_pow_of_le_one hp0.le hp1.le (by omega)) (by nlinarith) hφ0_norm
  have hcast2 : (((p ^ 2 : ℝ) : ℂ)) = (p : ℂ) ^ 2 := by push_cast; rfl
  have hcast2n : (((p ^ (2 * n) : ℝ) : ℂ)) = (p : ℂ) ^ (2 * n) := by push_cast; rfl
  rw [hcast2, hcast2n] at hwiener_alg
  have h1φ2 : 0 ≤ 1 - ‖φ 0‖ ^ 2 := by nlinarith [norm_nonneg (φ 0)]
  have hcomb :
      ‖1 - (p : ℂ) ^ 2 * φ 0‖ * (‖taylorCoeffZero f n‖ * ((1 - p ^ 2) * p ^ (n - 1))) ≤
        ‖1 - (p : ℂ) ^ 2 * φ 0‖ * (1 - p ^ (2 * n)) := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_lhs h1p2_pos.le
    have h2 : (1 - ‖φ 0‖ ^ 2) *
        ((1 - p ^ 2) * ∑ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (n : ℝ)) * p ^ (2 * n - k)) ≤
        ((p ^ 2 - p ^ (2 * n)) / 2) * (1 - ‖φ 0‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left (show (1 - p ^ 2) *
        ∑ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (n : ℝ)) * p ^ (2 * n - k) ≤
        (p ^ 2 - p ^ (2 * n)) / 2 by linarith) h1φ2
      linarith
    linarith
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left hcomb h1p2φ_pos

/-! ### Part 2: Jack's lemma of order 2 on exterior-concave maps -/

/-- If `‖u‖ = 1` and `u ≠ 1`, then `(u / (1 - u)).re = -1 / 2`. -/
private lemma re_div_one_sub_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    (u / (1 - u)).re = -1 / 2 := by
  have hu_sq : u.re * u.re + u.im * u.im = 1 := by
    have : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
    simpa [Complex.normSq_apply] using this
  have hnsq : Complex.normSq (1 - u) = 2 * (1 - u.re) := by
    rw [Complex.normSq_apply]; simp only [sub_re, one_re, sub_im, one_im, zero_sub]; linarith
  have hnum : (u * starRingEnd ℂ (1 - u)).re = u.re - 1 := by
    simp only [mul_re, conj_re, conj_im, sub_re, one_re, sub_im, one_im, zero_sub, neg_neg]
    linarith
  have h1u_re : 1 - u.re ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hu1.symm
    (Complex.normSq_eq_zero.mp (by rw [hnsq, h0, mul_zero]))
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hnum, hnsq]
  field_simp [h1u_re]; ring

/-- Minimal radius achieving modulus `1` for a holomorphic map `ω` on `Metric.ball 0 1` with
`ω 0 = 0` that exceeds or meets modulus `1` somewhere in the unit disc. -/
private lemma exists_min_radius_max_norm_eq_one {ω : ℂ → ℂ}
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hw1 : 1 ≤ ‖ω w‖) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ z₀ : ℂ, ‖z₀‖ = r₀ ∧ ‖ω z₀‖ = 1 ∧
      IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r₀) z₀ := by
  let S : Set ℝ := {r ∈ Set.Ioo (0 : ℝ) 1 | ∃ z ∈ Metric.closedBall (0 : ℂ) r, 1 ≤ ‖ω z‖}
  have hw_ne : w ≠ 0 := by intro h0; subst h0; simp [hω0] at hw1; linarith
  have hw_mem : ‖w‖ ∈ S := ⟨⟨norm_pos_iff.mpr hw_ne, mem_ball_zero_iff.mp hw⟩, w, by simp, hw1⟩
  have hS_ne : S.Nonempty := ⟨‖w‖, hw_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.1.le⟩
  set r₀ : ℝ := sInf S
  have hr₀_pos : 0 < r₀ := by
    have hcont0 :=
      (hω.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont0 (1 / 2) (by norm_num)
    have hle : min (δ / 2) (1 / 2) ≤ r₀ := le_csInf hS_ne fun r hr ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨z, hz_cb, hz1⟩ := hr.2
      have := hδ (by
        rw [dist_zero_right]
        exact (mem_closedBall_zero_iff.mp hz_cb).trans_lt
          (hlt.trans_le (min_le_left _ _) |>.trans (by linarith)))
      rw [hω0, dist_zero_right] at this; linarith
    have : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    linarith
  have hr₀_lt : r₀ < 1 := (csInf_le hS_bdd hw_mem).trans_lt (mem_ball_zero_iff.mp hw)
  have hlt_ball : ∀ z ∈ Metric.ball (0 : ℂ) r₀, ‖ω z‖ < 1 := fun z hz ↦ by
    by_contra hge; push Not at hge
    have hz_ne : z ≠ 0 := by intro h0; subst h0; simp [hω0] at hge; linarith
    have := csInf_le hS_bdd (show ‖z‖ ∈ S from
      ⟨⟨norm_pos_iff.mpr hz_ne, (mem_ball_zero_iff.mp hz).trans hr₀_lt⟩, z, by simp, hge⟩)
    linarith [mem_ball_zero_iff.mp hz]
  have hle_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖ω z‖ ≤ 1 := fun z hz ↦ by
    have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr₀_lt)
    have hcont : ContinuousAt (fun ζ ↦ ‖ω ζ‖) z :=
      (hω.differentiableAt (isOpen_ball.mem_nhds hz_ball1)).continuousAt.norm
    have htend : Tendsto (fun n : ℕ ↦ ((1 - (1 : ℝ) / ((n : ℝ) + 1 + 1) : ℝ) : ℂ) * z)
        atTop (𝓝 z) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds
    refine le_of_tendsto (hcont.tendsto.comp htend)
      (Eventually.of_forall fun n ↦ (hlt_ball _ ?_).le)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real]
    have hpos : 0 < 1 - 1 / ((n : ℝ) + 1 + 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) + 1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have := one_div_le_one_div_of_le (by norm_num) this; linarith
    have hlt1 : 1 - 1 / ((n : ℝ) + 1 + 1) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 1 + 1) := by positivity
      linarith
    rw [Real.norm_of_nonneg hpos.le]; nlinarith [mem_closedBall_zero_iff.mp hz]
  have hex_ge : ∃ z₀ ∈ Metric.closedBall (0 : ℂ) r₀, 1 ≤ ‖ω z₀‖ := by
    by_contra hall; push Not at hall
    have hopen : IsOpen {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ‖ω z‖ < 1} :=
      hω.continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
    have hsub : Metric.closedBall (0 : ℂ) r₀ ⊆ {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ‖ω z‖ < 1} :=
      fun z hz ↦ ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr₀_lt),
        hall z hz⟩
    obtain ⟨δ, hδ_pos, hthick⟩ :=
      (isCompact_closedBall (0 : ℂ) r₀).exists_thickening_subset_open hopen hsub
    set r₁ : ℝ := min ((r₀ + 1) / 2) (r₀ + δ / 2)
    have hr₁_gt : r₀ < r₁ := lt_min (by linarith) (by linarith)
    have hle_S : r₁ ≤ r₀ := le_csInf hS_ne fun r hr ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨z, hz_cb, hz1⟩ := hr.2
      have hz_le : ‖z‖ ≤ r₁ := (mem_closedBall_zero_iff.mp hz_cb).trans hlt.le
      have hz_thick : z ∈ Metric.thickening δ (Metric.closedBall (0 : ℂ) r₀) := by
        rw [Metric.mem_thickening_iff]
        by_cases hzr : ‖z‖ ≤ r₀
        · exact ⟨z, mem_closedBall_zero_iff.mpr hzr, by simp [hδ_pos]⟩
        · push Not at hzr
          refine ⟨((r₀ / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
          · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
          · rw [dist_eq_norm, show z - ((r₀ / ‖z‖ : ℝ) : ℂ) * z =
              (((1 - r₀ / ‖z‖ : ℝ) : ℂ)) * z by push_cast; ring, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; exact hzr.le),
              show (1 - r₀ / ‖z‖) * ‖z‖ = ‖z‖ - r₀ by field_simp [(by linarith : ‖z‖ ≠ 0)]]
            linarith [min_le_right ((r₀ + 1) / 2) (r₀ + δ / 2)]
      exact absurd hz1 (not_le.mpr (hthick hz_thick).2)
    linarith
  obtain ⟨z₀, hz₀_cb, hz₀_ge⟩ := hex_ge
  have hz₀_eq1 : ‖ω z₀‖ = 1 := le_antisymm (hle_cb z₀ hz₀_cb) hz₀_ge
  have hz₀_norm : ‖z₀‖ = r₀ := le_antisymm (mem_closedBall_zero_iff.mp hz₀_cb) (by
    by_contra hlt; push Not at hlt; linarith [hlt_ball z₀ (mem_ball_zero_iff.mpr hlt)])
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, z₀, hz₀_norm, hz₀_eq1, fun z hz ↦ ?_⟩
  change ‖ω z‖ ≤ ‖ω z₀‖
  rw [hz₀_eq1]; exact hle_cb z hz

/-- Second-order Jack's lemma derivation of the Schur representation for an exterior-concave
meromorphic univalent function with a simple pole at `0`. -/
theorem exists_isDiskSchur_repr_of_exterior_concave {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1 \ {0}))
    (hF_inj : Set.InjOn F (Metric.ball 0 1 \ {0}))
    (hF_mero : MeromorphicAt F 0)
    (hF_ord : meromorphicOrderAt F 0 = (-1 : ℤ))
    (hconc : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0},
      0 ≤ (-(1 + w * deriv (deriv F) w / deriv F w)).re) :
    ∃ (A : ℂ) (φ : ℂ → ℂ), A ≠ 0 ∧ IsDiskSchur φ ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0}, deriv F w = (-A / w ^ 2) * (1 - w ^ 2 * φ w) := by
  obtain ⟨h, hh_an, hh0, hF_ev⟩ := (meromorphicOrderAt_eq_int_iff hF_mero).mp hF_ord
  set A : ℂ := h 0
  have hA : A ≠ 0 := hh0
  let H : ℂ → ℂ := fun w ↦ if w = 0 then 1 else -(w ^ 2) * deriv F w / A
  have hH_ev0 : H =ᶠ[𝓝 0] fun w ↦ (h w - w * deriv h w) / A := by
    have hF_ev' : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → F w = w⁻¹ * h w := by
      rw [eventually_nhdsWithin_iff] at hF_ev
      filter_upwards [hF_ev] with w hw hne
      simpa [sub_zero, zpow_neg_one, smul_eq_mul] using hw hne
    obtain ⟨U, hU_sub, hU_open, h0U⟩ :=
      _root_.mem_nhds_iff.mp (hh_an.eventually_analyticAt.and hF_ev')
    filter_upwards [hU_open.mem_nhds h0U] with w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [H, A, hA]
    · have hFw_ev : F =ᶠ[𝓝 w] fun ζ ↦ ζ⁻¹ * h ζ := by
        filter_upwards [(hU_open.sdiff isClosed_singleton).mem_nhds ⟨hw, hw0⟩] with ζ hζ
        exact (hU_sub hζ.1).2 hζ.2
      have hF_hd : HasDerivAt F (-(w ^ 2)⁻¹ * h w + w⁻¹ * deriv h w) w :=
        ((hasDerivAt_inv hw0).fun_mul
          (hU_sub hw).1.differentiableAt.hasDerivAt).congr_of_eventuallyEq hFw_ev
      dsimp only [H]; simp only [hw0, ↓reduceIte, hF_hd.deriv]; field_simp [hw0, hA]; ring
  have hH_an0 : AnalyticAt ℂ H 0 :=
    ((hh_an.sub (analyticAt_id.mul hh_an.deriv)).div analyticAt_const hA).congr hH_ev0.symm
  have hH_deriv0 : deriv H 0 = 0 := by
    rw [hH_ev0.deriv_eq]
    have hsub : HasDerivAt (fun w : ℂ ↦ h w - w * deriv h w) 0 0 := by
      simpa using hh_an.differentiableAt.hasDerivAt.fun_sub
        ((hasDerivAt_id 0).fun_mul hh_an.deriv.differentiableAt.hasDerivAt)
    have hdiv : HasDerivAt (fun w ↦ (h w - w * deriv h w) / A) 0 0 := by
      simpa using hsub.div_const A
    exact hdiv.deriv
  have hopen_punc : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) :=
    isOpen_ball.sdiff isClosed_singleton
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; exact hH_an0.differentiableAt.differentiableWithinAt
    · have hF_anw : AnalyticAt ℂ F w := hF_diff.analyticAt (hopen_punc.mem_nhds ⟨hw, hw0⟩)
      have hev : H =ᶠ[𝓝 w] fun ζ ↦ -(ζ ^ 2) * deriv F ζ / A := by
        filter_upwards [isOpen_ne.mem_nhds hw0] with ζ hζ; simp [H, hζ]
      have hd := (((differentiableAt_id.pow 2).neg.mul
        hF_anw.deriv.differentiableAt).div_const A).congr_of_eventuallyEq hev
      exact hd.differentiableWithinAt
  have hH_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, H w ≠ 0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; simp [H]
    · have hdF := TauCeti.deriv_ne_zero_of_injOn hF_diff hopen_punc hF_inj ⟨hw, hw0⟩
      simp only [H, hw0, ↓reduceIte]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hw0)) hdF) hA
  let Q : ℂ → ℂ := fun w ↦ 1 - w * deriv H w / H w
  have hQ_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0},
      Q w = -(1 + w * deriv (deriv F) w / deriv F w) := fun w hw ↦ by
    have hw0 : w ≠ 0 := hw.2
    have hF_anw : AnalyticAt ℂ F w := hF_diff.analyticAt (hopen_punc.mem_nhds hw)
    have hdF_ne := TauCeti.deriv_ne_zero_of_injOn hF_diff hopen_punc hF_inj hw
    have hev : H =ᶠ[𝓝 w] fun ζ ↦ -(ζ ^ 2) * deriv F ζ / A := by
      filter_upwards [isOpen_ne.mem_nhds hw0] with ζ hζ; simp [H, hζ]
    have h1 : HasDerivAt (fun ζ : ℂ ↦ -(ζ ^ 2)) (-(2 * w)) w := by
      simpa [pow_one] using (hasDerivAt_pow 2 w).fun_neg
    have hH_hd :=
      ((h1.fun_mul hF_anw.deriv.differentiableAt.hasDerivAt).div_const A).congr_of_eventuallyEq hev
    dsimp only [Q]
    rw [hH_hd.deriv]
    dsimp only [H]
    simp only [hw0, ↓reduceIte]
    field_simp [hw0, hA, hdF_ne]; ring
  have hQ_car : IsNormalizedCaratheodory Q := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩, by simp [Q]⟩
    · have hH_anw := hH_diff.analyticAt (isOpen_ball.mem_nhds hw)
      exact ((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_id.mul hH_anw.deriv.differentiableAt).div
          hH_anw.differentiableAt (hH_ne w hw))).differentiableWithinAt
    · by_cases hw0 : w = 0
      · subst hw0; simp [Q]
      · rw [hQ_eq w ⟨hw, hw0⟩]; exact hconc w ⟨hw, hw0⟩
  let ω : ℂ → ℂ := fun w ↦ 1 - H w
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := (differentiableOn_const 1).sub hH_diff
  have hω0 : ω 0 = 0 := by simp [ω, H]
  have hω'_0 : deriv ω 0 = 0 := by
    have hH_hd : HasDerivAt H 0 0 := by simpa [hH_deriv0] using hH_an0.differentiableAt.hasDerivAt
    exact (by simpa using hH_hd.const_sub (1 : ℂ) : HasDerivAt ω 0 0).deriv
  have hω_zero : ∀ k < 2, iteratedDeriv k ω 0 = 0 := fun k hk ↦ by
    interval_cases k
    · simpa using hω0
    · simpa [iteratedDeriv_one] using hω'_0
  have hω_lt1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ω w‖ < 1 := fun w hw ↦ by
    by_contra hge; push Not at hge
    obtain ⟨r₀, hr₀, z₀, hz₀_norm, hz₀_eq1, hmax⟩ :=
      exists_min_radius_max_norm_eq_one hω_diff hω0 hw hge
    have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz₀_norm]; exact hr₀.2
    have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
    obtain ⟨k, hk2, hk_eq⟩ := jacks_lemma_of_order hr₀.1 hr₀.2 (by norm_num : 1 ≤ 2)
      hω_diff hω_zero hz₀_norm hmax hωz₀_ne
    have hHz₀_ne : H z₀ ≠ 0 := hH_ne z₀ hz₀_mem
    have hωz₀_ne1 : ω z₀ ≠ 1 := fun h1 ↦ hHz₀_ne (by simpa [ω] using h1)
    have hderiv_ω : deriv ω z₀ = -deriv H z₀ :=
      ((hH_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_mem)).hasDerivAt.const_sub 1).deriv
    have hQz₀ : Q z₀ = 1 + (k : ℂ) * (ω z₀ / (1 - ω z₀)) := by
      have hHz₀_eq : H z₀ = 1 - ω z₀ := by simp [ω]
      have h1ω_ne : 1 - ω z₀ ≠ 0 := by rwa [← hHz₀_eq]
      have hneg : -(z₀ * deriv H z₀) = (k : ℂ) * ω z₀ := by
        rw [← mul_neg, ← hderiv_ω, ← hk_eq, div_mul_cancel₀ _ hωz₀_ne]
      dsimp only [Q]; rw [hHz₀_eq]; field_simp [h1ω_ne]; linear_combination hneg
    have hre_pos : 0 < (Q z₀).re := hQ_car.re_pos hz₀_mem
    have hre_val : (Q z₀).re = 1 - k / 2 := by
      rw [hQz₀, add_re, one_re, Complex.re_ofReal_mul,
        re_div_one_sub_of_norm_eq_one hz₀_eq1 hωz₀_ne1]
      ring
    norm_cast at hk2; linarith
  have hω_schur : IsDiskSchur ω := isDiskSchur_iff.mpr ⟨hω_diff, fun w hw ↦ (hω_lt1 w hw).le⟩
  let φ : ℂ → ℂ := dslope (dslope ω 0) 0
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    (((hω_diff.analyticOnNhd isOpen_ball).dslope 0).dslope 0).differentiableOn
  have hφ_ne0 : ∀ w : ℂ, w ≠ 0 → φ w = ω w / w ^ 2 := fun w hw0 ↦ by
    dsimp only [φ]
    rw [dslope_of_ne _ hw0, slope_def_field, dslope_same, hω'_0, sub_zero, sub_zero,
      dslope_of_ne _ hw0, slope_def_field, hω0, sub_zero, sub_zero, div_div, sq]
  have hφ_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖φ w‖ ≤ 1 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      have h0b : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
      have hcont : ContinuousAt (fun ζ ↦ ‖φ ζ‖) 0 :=
        (hφ_diff.differentiableAt (isOpen_ball.mem_nhds h0b)).continuousAt.norm
      have htend : Tendsto (fun ζ ↦ ‖φ ζ‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖φ 0‖) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0b),
        self_mem_nhdsWithin] with ζ hζ hζ0
      rw [hφ_ne0 ζ hζ0, norm_div, norm_pow]
      exact div_le_one_of_le₀
        (hω_schur.norm_le_pow_of_iteratedDeriv_zero_eq_zero hω_zero hζ) (by positivity)
    · rw [hφ_ne0 w hw0, norm_div, norm_pow]
      exact div_le_one_of_le₀
        (hω_schur.norm_le_pow_of_iteratedDeriv_zero_eq_zero hω_zero hw) (by positivity)
  refine ⟨A, φ, hA, isDiskSchur_iff.mpr ⟨hφ_diff, hφ_norm⟩, fun w hw ↦ ?_⟩
  have hw0 : w ≠ 0 := hw.2
  have h1 : 1 - w ^ 2 * φ w = H w := by
    rw [hφ_ne0 w hw0, mul_div_cancel₀ _ (pow_ne_zero 2 hw0)]; simp [ω]
  rw [h1]; simp only [H, hw0, ↓reduceIte]; field_simp [hw0, hA]

/-! ### Part 3: Main bridge theorem via Möbius shift -/

/-- Sharp Taylor coefficient bound for normalized exterior-concave univalent functions on the unit
disc with a simple pole at `p ∈ (0, 1)`. -/
theorem norm_taylorCoeffZero_le_of_exterior_concave {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1 \ {(p : ℂ)}))
    (hf_inj : Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)}))
    (hf_mero : MeromorphicAt f (p : ℂ))
    (hf_ord : meromorphicOrderAt f (p : ℂ) = (-1 : ℤ))
    (hf'0 : deriv f 0 = 1)
    (hconc : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0},
      0 ≤ (-(1 + w * deriv (deriv (fun ζ ↦ f ((ζ + (p : ℂ)) / (1 + (p : ℂ) * ζ)))) w /
        deriv (fun ζ ↦ f ((ζ + (p : ℂ)) / (1 + (p : ℂ) * ζ))) w)).re)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ (1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1)) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hp_Ioo : p ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hp1⟩
  have hp_Icc : p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hp1.le⟩
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have h1p2_ne : (1 : ℂ) - (p : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - p ^ 2 ≠ 0 by nlinarith)
  let μ₁ : ℂ → ℂ := fun ζ ↦ (ζ + (p : ℂ)) / (1 + (p : ℂ) * ζ)
  let μ₂ : ℂ → ℂ := fun z ↦ (z - (p : ℂ)) / (1 - (p : ℂ) * z)
  let F : ℂ → ℂ := fun ζ ↦ f (μ₁ ζ)
  have hμ₁_eq : μ₁ = diskMoebiusAdd p := funext fun ζ ↦ by simp [μ₁, diskMoebiusAdd_apply, add_comm]
  have hμ₂_eq : μ₂ = -diskMoebiusSub p := funext fun z ↦ by
    simp [μ₂, diskMoebiusSub_apply]; ring
  have hden₁_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 + (p : ℂ) * ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have hlt : ‖(p : ℂ) * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le]
      nlinarith [mem_ball_zero_iff.mp hζ]
    have : ‖(p : ℂ) * ζ‖ = 1 := by rw [show (p : ℂ) * ζ = -1 by linear_combination h0]; simp
    linarith
  have hden₂_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (p : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hlt : ‖(p : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le]
      nlinarith [mem_ball_zero_iff.mp hz]
    have : ‖(p : ℂ) * z‖ = 1 := by rw [show (p : ℂ) * z = 1 by linear_combination -h0]; simp
    linarith
  have hμ₁_maps : Set.MapsTo μ₁ (Metric.ball 0 1) (Metric.ball 0 1) := by
    rw [hμ₁_eq]; exact mapsTo_ball_diskMoebiusAdd hp_Ioo
  have hμ₂_maps : Set.MapsTo μ₂ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [hμ₂_eq, Pi.neg_apply, mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp (mapsTo_ball_diskMoebiusSub hp_Ioo hz)
  have hμ₁_diff : DifferentiableOn ℂ μ₁ (Metric.ball 0 1) := by
    rw [hμ₁_eq]; exact (isDiskSchur_diskMoebiusAdd hp_Icc).differentiableOn
  have hμ₂_diff : DifferentiableOn ℂ μ₂ (Metric.ball 0 1) := by
    rw [hμ₂_eq]; exact (isDiskSchur_diskMoebiusSub hp_Icc).differentiableOn.neg
  have hμ₁_ne_p : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, μ₁ ζ ≠ (p : ℂ) := fun ζ hζ hEq ↦ by
    dsimp only [μ₁] at hEq
    rw [div_eq_iff (hden₁_ne ζ hζ.1)] at hEq
    exact hζ.2 ((mul_eq_zero.mp (show ζ * (1 - (p : ℂ) ^ 2) =
      0 by linear_combination hEq)).resolve_right h1p2_ne)
  have hμ₂_μ₁ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ₂ (μ₁ ζ) = ζ := fun ζ hζ ↦ by
    have h1 := hden₁_ne ζ hζ
    have hnum : μ₁ ζ - (p : ℂ) = ζ * (1 - (p : ℂ) ^ 2) / (1 + (p : ℂ) * ζ) := by
      dsimp only [μ₁]; rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
    have hden : 1 - (p : ℂ) * μ₁ ζ = (1 - (p : ℂ) ^ 2) / (1 + (p : ℂ) * ζ) := by
      dsimp only [μ₁]; rw [eq_div_iff h1, sub_mul, mul_div_assoc', div_mul_cancel₀ _ h1]; ring
    dsimp only [μ₂]; rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h1p2_ne]
  have hμ₁_μ₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, μ₁ (μ₂ z) = z := fun z hz ↦ by
    have h1 := hden₂_ne z hz
    have hnum : μ₂ z + (p : ℂ) = z * (1 - (p : ℂ) ^ 2) / (1 - (p : ℂ) * z) := by
      dsimp only [μ₂]; rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring
    have hden : 1 + (p : ℂ) * μ₂ z = (1 - (p : ℂ) ^ 2) / (1 - (p : ℂ) * z) := by
      dsimp only [μ₂]; rw [eq_div_iff h1, add_mul, mul_div_assoc', div_mul_cancel₀ _ h1]; ring
    dsimp only [μ₁]; rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h1p2_ne]
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1 \ {0}) :=
    hf_diff.comp (hμ₁_diff.mono Set.sdiff_subset) fun ζ hζ ↦ ⟨hμ₁_maps hζ.1, hμ₁_ne_p ζ hζ⟩
  have hF_inj : Set.InjOn F (Metric.ball 0 1 \ {0}) := fun ζ₁ hζ₁ ζ₂ hζ₂ hEq ↦ by
    have h1 := hf_inj ⟨hμ₁_maps hζ₁.1, hμ₁_ne_p ζ₁ hζ₁⟩ ⟨hμ₁_maps hζ₂.1, hμ₁_ne_p ζ₂ hζ₂⟩ hEq
    simpa [hμ₂_μ₁ ζ₁ hζ₁.1, hμ₂_μ₁ ζ₂ hζ₂.1] using congrArg μ₂ h1
  obtain ⟨g, hg_an, hgp, hf_ev⟩ := (meromorphicOrderAt_eq_int_iff hf_mero).mp hf_ord
  let G : ℂ → ℂ := fun ζ ↦ ((1 + (p : ℂ) * ζ) / (1 - (p : ℂ) ^ 2)) * g (μ₁ ζ)
  have hμ₁_an0 : AnalyticAt ℂ μ₁ 0 := hμ₁_diff.analyticAt (isOpen_ball.mem_nhds (by simp))
  have hμ₁_0 : μ₁ 0 = (p : ℂ) := by simp [μ₁]
  have hG_an0 : AnalyticAt ℂ G 0 :=
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div analyticAt_const h1p2_ne).mul
      ((hμ₁_0 ▸ hg_an).comp hμ₁_an0)
  have hG0_ne : G 0 ≠ 0 := by
    dsimp only [G]; rw [hμ₁_0, mul_zero, add_zero]
    exact mul_ne_zero (div_ne_zero one_ne_zero h1p2_ne) hgp
  have hF_ev0 : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), F ζ = (ζ - 0) ^ (-1 : ℤ) • G ζ := by
    have h0b : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
    have hμ₁_tend : Tendsto μ₁ (𝓝[≠] (0 : ℂ)) (𝓝[≠] (p : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hμ₁_0 ▸ hμ₁_an0.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0b),
        self_mem_nhdsWithin] with ζ hζ hζ0
      exact hμ₁_ne_p ζ ⟨hζ, hζ0⟩
    filter_upwards [hμ₁_tend.eventually hf_ev,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0b),
      self_mem_nhdsWithin] with ζ hζ_eq hζ_ball hζ0
    have hden := hden₁_ne ζ hζ_ball
    have hsub : μ₁ ζ - (p : ℂ) = ζ * (1 - (p : ℂ) ^ 2) / (1 + (p : ℂ) * ζ) := by
      dsimp only [μ₁]; rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]; ring
    dsimp only [F, G]; rw [hζ_eq, hsub]
    simp only [sub_zero, zpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hF_mero : MeromorphicAt F 0 := by
    have h1 : MeromorphicAt (fun ζ : ℂ ↦ (ζ - 0) ^ (-1 : ℤ)) 0 :=
      ((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow (-1)
    exact (h1.fun_mul hG_an0.meromorphicAt).congr (by
      filter_upwards [hF_ev0] with ζ hζ; simpa [smul_eq_mul] using hζ.symm)
  have hF_ord : meromorphicOrderAt F 0 = (-1 : ℤ) :=
    (meromorphicOrderAt_eq_int_iff hF_mero).mpr ⟨G, hG_an0, hG0_ne, hF_ev0⟩
  obtain ⟨A, φ, _, hφ, hF_deriv⟩ :=
    exists_isDiskSchur_repr_of_exterior_concave hF_diff hF_inj hF_mero hF_ord hconc
  let ψ : ℂ → ℂ := φ ∘ μ₂
  have hψ : IsDiskSchur ψ := hφ.comp_mapsTo hμ₂_diff hμ₂_maps
  have hderiv_f_raw : ∀ z ∈ Metric.ball (0 : ℂ) p,
      deriv f z = (-A * (1 - (p : ℂ) ^ 2) / (p : ℂ) ^ 2) *
        ((1 - z / (p : ℂ))⁻¹ ^ 2 - (p : ℂ) ^ 2 * (1 - (p : ℂ) * z)⁻¹ ^ 2 * ψ z) := fun z hz ↦ by
    have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans hp1)
    have hzp : z ≠ (p : ℂ) := fun hEq ↦ by
      subst hEq; have := mem_ball_zero_iff.mp hz
      rw [Complex.norm_real, Real.norm_of_nonneg hp0.le] at this; exact lt_irrefl p this
    have hden2 : 1 - (p : ℂ) * z ≠ 0 := hden₂_ne z hz_ball1
    have hμ₂z_mem : μ₂ z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
      ⟨hμ₂_maps hz_ball1, div_ne_zero (sub_ne_zero.mpr hzp) hden2⟩
    have hf_ev_z : f =ᶠ[𝓝 z] F ∘ μ₂ := by
      filter_upwards [isOpen_ball.mem_nhds hz_ball1] with ζ hζ
      dsimp only [Function.comp_apply, F]; rw [hμ₁_μ₂ ζ hζ]
    have hF_at : DifferentiableAt ℂ F (μ₂ z) :=
      hF_diff.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hμ₂z_mem)
    have hμ₂_hd : HasDerivAt μ₂ ((1 - (p : ℂ) ^ 2) / (1 - (p : ℂ) * z) ^ 2) z := by
      have hsub : HasDerivAt (diskMoebiusSub p)
          (-(((1 - p ^ 2 : ℝ) : ℂ)) / (1 - (p : ℂ) * z) ^ 2) z := by
        simpa [deriv_diskMoebiusSub hden2] using
          ((isDiskSchur_diskMoebiusSub hp_Icc).differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds hz_ball1)).hasDerivAt
      have hneg := hsub.neg
      rw [← hμ₂_eq] at hneg
      convert hneg using 1; push_cast; ring
    rw [((hF_at.hasDerivAt.comp z hμ₂_hd).congr_of_eventuallyEq hf_ev_z).deriv,
      hF_deriv (μ₂ z) hμ₂z_mem]
    have hzp_sub : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hzp
    have hzp_eq : (z - (p : ℂ)) ^ 2 = (p : ℂ) ^ 2 * (1 - z / (p : ℂ)) ^ 2 := by
      have h1 : (p : ℂ) * (1 - z / (p : ℂ)) = (p : ℂ) - z := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_ne]
      calc (z - (p : ℂ)) ^ 2 = ((p : ℂ) - z) ^ 2 := by ring
        _ = ((p : ℂ) * (1 - z / (p : ℂ))) ^ 2 := by rw [h1]
        _ = (p : ℂ) ^ 2 * (1 - z / (p : ℂ)) ^ 2 := mul_pow _ _ _
    dsimp only [ψ, Function.comp_apply]
    have hmul_w : (-A / (μ₂ z) ^ 2) * (1 - (μ₂ z) ^ 2 * φ (μ₂ z)) *
        ((1 - (p : ℂ) ^ 2) / (1 - (p : ℂ) * z) ^ 2) =
        (-A * (1 - (p : ℂ) ^ 2)) * ((z - (p : ℂ))⁻¹ ^ 2 - (1 - (p : ℂ) * z)⁻¹ ^ 2 * φ (μ₂ z)) := by
      have hw : (μ₂ z) ^ 2 = (z - (p : ℂ)) ^ 2 / (1 - (p : ℂ) * z) ^ 2 := by
        dsimp only [μ₂]; rw [div_pow]
      have hw_ne : (μ₂ z) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hzp_sub hden2)
      have h1 : (μ₂ z) ^ 2 * (1 - (p : ℂ) * z) ^ 2 = (z - (p : ℂ)) ^ 2 := by
        rw [hw, div_mul_cancel₀ _ (pow_ne_zero 2 hden2)]
      have h2 : ((μ₂ z) ^ 2)⁻¹ * ((1 - (p : ℂ) * z) ^ 2)⁻¹ = (z - (p : ℂ))⁻¹ ^ 2 := by
        rw [← mul_inv, h1, ← inv_pow]
      calc
        (-A / (μ₂ z) ^ 2) * (1 - (μ₂ z) ^ 2 * φ (μ₂ z)) *
            ((1 - (p : ℂ) ^ 2) / (1 - (p : ℂ) * z) ^ 2)
            = (-A * (1 - (p : ℂ) ^ 2)) *
                (((μ₂ z) ^ 2)⁻¹ * ((1 - (p : ℂ) * z) ^ 2)⁻¹ -
                  (((μ₂ z) ^ 2)⁻¹ * (μ₂ z) ^ 2) * ((1 - (p : ℂ) * z) ^ 2)⁻¹ * φ (μ₂ z)) := by
              simp only [div_eq_mul_inv]; ring
        _ = _ := by rw [h2, inv_mul_cancel₀ hw_ne, one_mul, ← inv_pow]
    have hinv_sq : (z - (p : ℂ))⁻¹ ^ 2 = (p : ℂ)⁻¹ ^ 2 * (1 - z / (p : ℂ))⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow, inv_pow, hzp_eq, mul_inv]
    have hp2 : (p : ℂ)⁻¹ ^ 2 * (p : ℂ) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hp_ne, one_pow]
    rw [hmul_w, hinv_sq, div_eq_mul_inv (-A * (1 - (p : ℂ) ^ 2)), ← inv_pow]
    linear_combination -(A * (1 - (p : ℂ) ^ 2) * (1 - (p : ℂ) * z)⁻¹ ^ 2 * φ (μ₂ z)) * hp2
  have hconst_eq : -A * (1 - (p : ℂ) ^ 2) / (p : ℂ) ^ 2 = (1 - (p : ℂ) ^ 2 * ψ 0)⁻¹ := by
    have h0 := hderiv_f_raw 0 (Metric.mem_ball_self hp0)
    rw [hf'0] at h0
    simp only [zero_div, sub_zero, inv_one, one_pow, mul_zero, mul_one] at h0
    rw [mul_comm] at h0
    exact eq_inv_of_mul_eq_one_right h0.symm
  exact norm_taylorCoeffZero_le_of_deriv_eq_diskSchur hp hψ
    (fun z hz ↦ by rw [hderiv_f_raw z hz, hconst_eq]) hn

end Complex
