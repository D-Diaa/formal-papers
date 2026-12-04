module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import Mathlib.Algebra.Polynomial.Basic

import PaperLib.Analysis.ScatteringDispersionEstimates.VanDerCorput
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Sort

/-!
# Polynomial Oscillatory Integrals and Log-Factor 1D/2D Weyl Bounds

Self-contained analytic and exponential-sum engines supporting major/minor-arc analysis of
polynomial and prime Weyl sums without $N^\varepsilon$ losses:

- **Polynomial Van der Corput oscillatory integral decay**
  (`exists_poly_stdExp_integral_decay`): for $d \ge 1$ and $c : \mathrm{Fin}\, d \to \mathbb{R}$,
  $\|\int_0^1 e(\sum_{j=0}^{d-1} c_j s^{j+1})\,ds\| \le C_d (1 + \sum_j |c_j|)^{-1/d}$.
- **Log-factor 1D Weyl inequality** (`exists_log_weyl_bound`, `exists_log_weyl_Icc_bound`):
  replaces the $N^\varepsilon$ divisor-bound loss by an explicit polylogarithmic factor via
  Cauchy--Schwarz and the divisor-power moment bound.
- **2D iterated Weyl differencing and bilinear rectangle exponential-sum bound**
  (`exists_bilinear_rect_poly_bound`): bounds bilinear sums
  $\sum_{m \in I} a_m \sum_{r \in J} b_r e(P(mr))$ with zero $N^\varepsilon$ loss.
-/

@[expose] public section

open Finset Polynomial

namespace MeasureTheory.WeylPrimeArcs

/-! ### 1. Polynomial Van der Corput Oscillatory Integral Decay -/

section PolyVanDerCorput

private lemma eval_iterate_derivative_eq_sum (P : ℝ[X]) (d k : ℕ) (hP : P.natDegree ≤ d) (s : ℝ) :
    (Polynomial.derivative^[k] P).eval s =
      ∑ j ∈ Icc k d, ((Nat.descFactorial j k : ℕ) : ℝ) * P.coeff j * s ^ (j - k) := by
  induction k generalizing s with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.descFactorial_zero, Nat.cast_one, one_mul,
      Nat.sub_zero]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [mem_range, mem_Icc]; omega
  | succ k ih =>
    have hstep : Polynomial.derivative^[k + 1] P =
        Polynomial.derivative (Polynomial.derivative^[k] P) :=
      Function.iterate_succ_apply' Polynomial.derivative k P
    rw [hstep]
    have hfun : (fun x : ℝ ↦ (Polynomial.derivative^[k] P).eval x) =
        fun x : ℝ ↦ ∑ j ∈ Icc k d, ((Nat.descFactorial j k : ℕ) : ℝ) * P.coeff j * x ^ (j - k) :=
      funext ih
    have hder1 : HasDerivAt (fun x : ℝ ↦ (Polynomial.derivative^[k] P).eval x)
        ((Polynomial.derivative (Polynomial.derivative^[k] P)).eval s) s :=
      Polynomial.hasDerivAt (Polynomial.derivative^[k] P) s
    have hder2 : HasDerivAt
        (fun x : ℝ ↦ ∑ j ∈ Icc k d, ((Nat.descFactorial j k : ℕ) : ℝ) * P.coeff j * x ^ (j - k))
        (∑ j ∈ Icc k d, ((Nat.descFactorial j k : ℕ) : ℝ) * P.coeff j *
          (((j - k : ℕ) : ℝ) * s ^ (j - k - 1))) s := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      exact (hasDerivAt_pow (j - k) s).const_mul _
    rw [hfun] at hder1
    have heq := hder1.unique hder2
    rw [heq]
    have hsub : Icc (k + 1) d ⊆ Icc k d := Icc_subset_Icc_left (Nat.le_succ k)
    refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm.trans ?_
    · rw [mem_Icc] at hj hnot
      have hjk : j = k := by omega
      subst hjk; simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k + 1 ≤ j := (mem_Icc.mp hj).1
      have hsub1 : j - k - 1 = j - (k + 1) := by omega
      have hdf : Nat.descFactorial j (k + 1) = (j - k) * Nat.descFactorial j k :=
        Nat.descFactorial_succ j k
      rw [hsub1, hdf, Nat.cast_mul]; ring

private lemma exists_poly_deriv_lower_bound {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℝ)
    (hpos : 0 < ∑ j : Fin d, |c j|) :
    let P : ℝ[X] := ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j.1 + 1)
    let B : ℝ := 2 * (d : ℝ) * (d.factorial : ℝ) + 2
    ∃ k ∈ Icc 1 d, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * B ^ (-(d : ℤ)) * (∑ j : Fin d, |c j|) ≤
        |(Polynomial.derivative^[k] P).eval s| := by
  intro P B
  set Λ : ℝ := ∑ j : Fin d, |c j|
  have hB_ge : (4 : ℝ) ≤ B := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hfac1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
    dsimp [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hP_deg : P.natDegree ≤ d := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (c j) (j.1 + 1)).trans (by omega)
  have hP_coeff : ∀ (m : ℕ) (_ : 1 ≤ m) (hmd : m ≤ d), P.coeff m = c ⟨m - 1, by omega⟩ := by
    intro m hm1 hmd
    dsimp [P]
    have hcoeff : (∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j.1 + 1)).coeff m =
        ∑ j : Fin d, (Polynomial.C (c j) * Polynomial.X ^ (j.1 + 1)).coeff m :=
      map_sum (Polynomial.lcoeff ℝ m) _ _
    rw [hcoeff, Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · rw [Polynomial.coeff_C_mul_X_pow]
      simp [show m - 1 + 1 = m by omega]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne' : m ≠ j.1 + 1 := fun heq ↦ hne (Fin.ext (by dsimp; omega))
      simp [hne']
    · intro hnot; exact absurd (mem_univ _) hnot
  set S : Finset ℕ := (Icc 1 d).filter (fun k ↦ B ^ (-(k : ℤ)) * Λ ≤ |P.coeff k|)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hlt : ∀ j : Fin d, |c j| < B ^ (-((j.1 + 1 : ℕ) : ℤ)) * Λ := by
      intro j
      have hmem : j.1 + 1 ∉ S := by rw [hemp]; simp
      have h1 : j.1 + 1 ∈ Icc 1 d := mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [S, mem_filter, h1, true_and, not_le] at hmem
      have hc := hP_coeff (j.1 + 1) (by omega) (by omega)
      have hfin : (⟨j.1 + 1 - 1, by omega⟩ : Fin d) = j := by ext; simp
      rw [hfin] at hc
      rwa [← hc]
    have hsum_lt : Λ < ∑ j : Fin d, B ^ (-((j.1 + 1 : ℕ) : ℤ)) * Λ :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun j _ ↦ hlt j
    have hgeom : ∑ j : Fin d, B ^ (-((j.1 + 1 : ℕ) : ℤ)) ≤ 1 / 2 := by
      have hle : ∀ j : Fin d, B ^ (-((j.1 + 1 : ℕ) : ℤ)) ≤ (1 / 4 : ℝ) ^ (j.1 + 1) := by
        intro j
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity)
          (by rw [one_div]; exact inv_anti₀ (by norm_num) hB_ge) _
      calc ∑ j : Fin d, B ^ (-((j.1 + 1 : ℕ) : ℤ))
          ≤ ∑ j : Fin d, (1 / 4 : ℝ) ^ (j.1 + 1) := Finset.sum_le_sum fun j _ ↦ hle j
        _ = ∑ i ∈ range d, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i := by
            rw [Fin.sum_univ_eq_sum_range (fun i ↦ (1 / 4 : ℝ) ^ (i + 1))]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (1 / 4 : ℝ) * ∑ i ∈ range d, (1 / 4 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
        _ = (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ d - 1) / ((1 / 4 : ℝ) - 1)) := by
            rw [geom_sum_eq (by norm_num)]
        _ = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ d) := by ring
        _ ≤ 1 / 2 := by
            have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ d := by positivity
            linarith
    rw [← Finset.sum_mul] at hsum_lt
    have hmul : (∑ j : Fin d, B ^ (-((j.1 + 1 : ℕ) : ℤ))) * Λ ≤ (1 / 2) * Λ :=
      mul_le_mul_of_nonneg_right hgeom hpos.le
    linarith
  set k : ℕ := S.max' hS_ne
  have hk_S : k ∈ S := Finset.max'_mem S hS_ne
  have hk_Icc : k ∈ Icc 1 d := (mem_filter.mp hk_S).1
  have hk_ge : B ^ (-(k : ℤ)) * Λ ≤ |P.coeff k| := (mem_filter.mp hk_S).2
  refine ⟨k, hk_Icc, fun s hs ↦ ?_⟩
  rw [eval_iterate_derivative_eq_sum P d k hP_deg s]
  have hk_in : k ∈ Icc k d := mem_Icc.mpr ⟨le_rfl, (mem_Icc.mp hk_Icc).2⟩
  rw [← Finset.add_sum_erase _ _ hk_in]
  have hlead : ((Nat.descFactorial k k : ℕ) : ℝ) * P.coeff k * s ^ (k - k) =
      (k.factorial : ℝ) * P.coeff k := by
    rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  rw [hlead]
  have hmain : B ^ (-(k : ℤ)) * Λ ≤ |(k.factorial : ℝ) * P.coeff k| := by
    rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    have hfac1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    calc B ^ (-(k : ℤ)) * Λ ≤ |P.coeff k| := hk_ge
      _ = 1 * |P.coeff k| := (one_mul _).symm
      _ ≤ (k.factorial : ℝ) * |P.coeff k| := mul_le_mul_of_nonneg_right hfac1 (abs_nonneg _)
  have htail : |∑ j ∈ (Icc k d).erase k,
      ((Nat.descFactorial j k : ℕ) : ℝ) * P.coeff j * s ^ (j - k)| ≤
      (1 / 2 : ℝ) * B ^ (-(k : ℤ)) * Λ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ (Icc k d).erase k,
        |((Nat.descFactorial j k : ℕ) : ℝ) * P.coeff j * s ^ (j - k)| ≤
          (d.factorial : ℝ) * (B ^ (-((k + 1 : ℕ) : ℤ)) * Λ) := by
      intro j hj
      rw [mem_erase, mem_Icc] at hj
      have hkj : k < j := by omega
      have hj_Icc : j ∈ Icc 1 d := mem_Icc.mpr ⟨by omega, hj.2.2⟩
      have hj_notS : j ∉ S := fun h ↦ by
        have := Finset.le_max' S j h
        omega
      have hj_lt : |P.coeff j| < B ^ (-(j : ℤ)) * Λ := by
        simpa only [S, mem_filter, hj_Icc, true_and, not_le] using hj_notS
      have hpow_le : B ^ (-(j : ℤ)) ≤ B ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
      have hs_pow : |s ^ (j - k)| ≤ 1 := by
        rw [abs_pow, abs_of_nonneg hs.1]
        exact pow_le_one₀ hs.1 hs.2
      have hdf_le : (Nat.descFactorial j k : ℝ) ≤ (d.factorial : ℝ) := by
        have h1 : Nat.descFactorial j k ≤ j.factorial := by
          have := Nat.factorial_mul_descFactorial (n := j) (k := k) (by omega)
          calc Nat.descFactorial j k ≤ (j - k).factorial * Nat.descFactorial j k :=
                Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
            _ = j.factorial := this
        exact_mod_cast h1.trans (Nat.factorial_le hj.2.2)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc ((Nat.descFactorial j k : ℕ) : ℝ) * |P.coeff j| * |s ^ (j - k)|
          ≤ (d.factorial : ℝ) * (B ^ (-((k + 1 : ℕ) : ℤ)) * Λ) * 1 := by
            gcongr
            exact hj_lt.le.trans (mul_le_mul_of_nonneg_right hpow_le hpos.le)
        _ = (d.factorial : ℝ) * (B ^ (-((k + 1 : ℕ) : ℤ)) * Λ) := mul_one _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (#((Icc k d).erase k) : ℝ) ≤ d := by
      have hsub : (Icc k d).erase k ⊆ Icc 1 d := fun j hj ↦ by
        rw [mem_erase, mem_Icc] at hj; exact mem_Icc.mpr ⟨by omega, hj.2.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hB_step : B ^ (-((k + 1 : ℕ) : ℤ)) = B⁻¹ * B ^ (-(k : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hB_pos.ne', zpow_neg_one, mul_comm]
    calc (#((Icc k d).erase k) : ℝ) * ((d.factorial : ℝ) * (B ^ (-((k + 1 : ℕ) : ℤ)) * Λ))
        ≤ (d : ℝ) * ((d.factorial : ℝ) * (B⁻¹ * B ^ (-(k : ℤ)) * Λ)) := by
          rw [hB_step]; gcongr
      _ = ((d : ℝ) * (d.factorial : ℝ) / B) * (B ^ (-(k : ℤ)) * Λ) := by ring
      _ ≤ (1 / 2 : ℝ) * (B ^ (-(k : ℤ)) * Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (zpow_pos hB_pos _).le hpos.le)
          rw [div_le_div_iff₀ hB_pos two_pos]
          dsimp [B]; linarith
      _ = (1 / 2 : ℝ) * B ^ (-(k : ℤ)) * Λ := by ring
  have hBk_ge : B ^ (-(d : ℤ)) ≤ B ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (mem_Icc.mp hk_Icc).2)
  have habs_sub := abs_sub_abs_le_abs_add ((k.factorial : ℝ) * P.coeff k)
    (∑ j ∈ (Icc k d).erase k, ((Nat.descFactorial j k : ℕ) : ℝ) * P.coeff j * s ^ (j - k))
  have h1 : (1 / 2 : ℝ) * B ^ (-(k : ℤ)) * Λ ≤
      |(k.factorial : ℝ) * P.coeff k +
        ∑ j ∈ (Icc k d).erase k, ((Nat.descFactorial j k : ℕ) : ℝ) * P.coeff j * s ^ (j - k)| := by
    linarith
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hBk_ge (by positivity)) hpos.le).trans h1

private lemma norm_integral_stdExp_poly_first_deriv_const_sign {P : ℝ[X]} {a b μ : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ)
    (hge : ∀ x ∈ Set.Icc a b, μ ≤ |(Polynomial.derivative P).eval x|)
    (hsign : (∀ x ∈ Set.Icc a b, 0 ≤ (Polynomial.derivative (Polynomial.derivative P)).eval x) ∨
      (∀ x ∈ Set.Icc a b, (Polynomial.derivative (Polynomial.derivative P)).eval x ≤ 0)) :
    ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤ 1 / (Real.pi * μ) := by
  have heq : (∫ x in a..b, CircleMethod.stdExp (P.eval x)) =
      MeasureTheory.oscillatoryIntervalIntegral (fun x ↦ P.eval x) (fun _ ↦ (1 : ℂ))
        (2 * Real.pi) a b := by
    rw [MeasureTheory.oscillatoryIntervalIntegral_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [CircleMethod.stdExp_def, smul_eq_mul, mul_one]
    congr 1; push_cast; ring
  rw [heq]
  have hbound := MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_deriv_ge
    (ϕ := fun x ↦ P.eval x) (ϕ' := fun x ↦ (Polynomial.derivative P).eval x)
    (ϕ'' := fun x ↦ (Polynomial.derivative (Polynomial.derivative P)).eval x)
    (ξ := 2 * Real.pi) (m := μ) hab (by positivity) hμ
    (fun x _ ↦ Polynomial.hasDerivAt P x)
    (fun x _ ↦ Polynomial.hasDerivAt (Polynomial.derivative P) x)
    ((Polynomial.continuous _).intervalIntegrable a b) hge hsign
  refine hbound.trans_eq ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  field_simp

private lemma poly_const_sign_of_no_roots_Ioo {Q : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ x ∈ Set.Ioo a b, Q.eval x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 ≤ Q.eval x) ∨ (∀ x ∈ Set.Icc a b, Q.eval x ≤ 0) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rcases le_total 0 (Q.eval a) with h | h
    · left; intro x hx; rw [Set.Icc_self, Set.mem_singleton_iff] at hx; rwa [hx]
    · right; intro x hx; rw [Set.Icc_self, Set.mem_singleton_iff] at hx; rwa [hx]
  · set m : ℝ := (a + b) / 2
    have hm_Ioo : m ∈ Set.Ioo a b := by dsimp [m]; constructor <;> linarith
    have hm_ne : Q.eval m ≠ 0 := hno m hm_Ioo
    have hcont : ContinuousOn (fun x ↦ Q.eval x) (Set.Icc a b) := Q.continuous.continuousOn
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · right
      have hIoo : ∀ x ∈ Set.Ioo a b, Q.eval x ≤ 0 := by
        intro x hx
        by_contra! hx_pos
        rcases lt_trichotomy x m with hxm | rfl | hmx
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxm.le
            (hcont.mono (Set.Icc_subset_Icc hx.1.le hm_Ioo.2.le)) ⟨hm_neg.le, hx_pos.le⟩
          have hc_Ioo : c ∈ Set.Ioo a b :=
            ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hm_Ioo.2⟩
          exact hno c hc_Ioo hc0
        · linarith
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hmx.le
            (hcont.mono (Set.Icc_subset_Icc hm_Ioo.1.le hx.2.le)) ⟨hm_neg.le, hx_pos.le⟩
          have hc_Ioo : c ∈ Set.Ioo a b :=
            ⟨lt_of_lt_of_le hm_Ioo.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩
          exact hno c hc_Ioo hc0
      intro x hx
      rcases eq_or_lt_of_le hx.1 with hxa | hax
      · rw [← hxa]
        exact le_of_tendsto (Q.continuous.tendsto a |>.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt) hIoo)
      · rcases eq_or_lt_of_le hx.2 with hxb | hxb
        · rw [hxb]
          exact le_of_tendsto (Q.continuous.tendsto b |>.mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) hIoo)
        · exact hIoo x ⟨hax, hxb⟩
    · left
      have hIoo : ∀ x ∈ Set.Ioo a b, 0 ≤ Q.eval x := by
        intro x hx
        by_contra! hx_neg
        rcases lt_trichotomy x m with hxm | rfl | hmx
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hxm.le
            (hcont.mono (Set.Icc_subset_Icc hx.1.le hm_Ioo.2.le)) ⟨hx_neg.le, hm_pos.le⟩
          have hc_Ioo : c ∈ Set.Ioo a b :=
            ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hm_Ioo.2⟩
          exact hno c hc_Ioo hc0
        · linarith
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hmx.le
            (hcont.mono (Set.Icc_subset_Icc hm_Ioo.1.le hx.2.le)) ⟨hx_neg.le, hm_pos.le⟩
          have hc_Ioo : c ∈ Set.Ioo a b :=
            ⟨lt_of_lt_of_le hm_Ioo.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩
          exact hno c hc_Ioo hc0
      intro x hx
      rcases eq_or_lt_of_le hx.1 with hxa | hax
      · rw [← hxa]
        exact ge_of_tendsto (Q.continuous.tendsto a |>.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt) hIoo)
      · rcases eq_or_lt_of_le hx.2 with hxb | hxb
        · rw [hxb]
          exact ge_of_tendsto (Q.continuous.tendsto b |>.mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) hIoo)
        · exact hIoo x ⟨hax, hxb⟩

private lemma norm_integral_stdExp_poly_first_deriv {P : ℝ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.natDegree ≤ d) {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hge : ∀ x ∈ Set.Icc a b, μ ≤ |(Polynomial.derivative P).eval x|) :
    ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤ (d : ℝ) / μ := by
  classical
  set Q : ℝ[X] := Polynomial.derivative (Polynomial.derivative P)
  by_cases hQ0 : Q = 0
  · have hsign : ∀ x ∈ Set.Icc a b, 0 ≤ Q.eval x := fun x _ ↦ by simp [hQ0]
    refine (norm_integral_stdExp_poly_first_deriv_const_sign hab hμ hge (Or.inl hsign)).trans ?_
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    rw [div_le_div_iff₀ (by positivity) hμ]
    have hmul : (1 : ℝ) ≤ (d : ℝ) * Real.pi := by nlinarith
    nlinarith
  · set R : Finset ℝ := Q.roots.toFinset.filter (fun x ↦ a < x ∧ x < b)
    have hR_card : R.card ≤ d - 1 := by
      have h1 : R.card ≤ Q.roots.toFinset.card := Finset.card_filter_le _ _
      have h2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
      have h3 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      have hQ_deg : Q.natDegree ≤ d - 2 := by
        have hd1 : (Polynomial.derivative P).natDegree ≤ d - 1 :=
          (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
        exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd1 1)
      omega
    set m : ℕ := R.card
    let emb : Fin m ↪o ℝ := R.orderEmbOfFin rfl
    let pts : ℕ → ℝ := fun i ↦
      if i = 0 then a
      else if h : i - 1 < m then emb ⟨i - 1, h⟩
      else b
    have hpts0 : pts 0 = a := by simp [pts]
    have hptsm : pts (m + 1) = b := by simp [pts]
    have hpts_mono : ∀ i ≤ m, pts i ≤ pts (i + 1) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hm0 : 0 < m
        · simp only [pts, ↓reduceIte, zero_add, hm0, ↓reduceDIte]
          have hmem : emb ⟨0, hm0⟩ ∈ R := R.orderEmbOfFin_mem rfl ⟨0, hm0⟩
          exact (mem_filter.mp hmem).2.1.le
        · simp [pts, hm0, hab]
      · have him : i - 1 < m := by omega
        by_cases hi1 : i < m
        · simp only [pts, hi0, ↓reduceIte, him, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
            hi1]
          exact (emb.strictMono (Fin.mk_lt_mk.mpr (by omega))).le
        · simp only [pts, hi0, ↓reduceIte, him, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
            hi1]
          have hmem : emb ⟨i - 1, him⟩ ∈ R := R.orderEmbOfFin_mem rfl ⟨i - 1, him⟩
          exact (mem_filter.mp hmem).2.2.le
    have hpts_in : ∀ i ≤ m + 1, pts i ∈ Set.Icc a b := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [pts, hab]
      · by_cases him : i - 1 < m
        · simp only [pts, hi0, ↓reduceIte, him, ↓reduceDIte]
          have hmem := (mem_filter.mp (R.orderEmbOfFin_mem rfl ⟨i - 1, him⟩)).2
          exact ⟨hmem.1.le, hmem.2.le⟩
        · simp [pts, hi0, him, hab]
    have hpts_no_root : ∀ i < m + 1, ∀ x ∈ Set.Ioo (pts i) (pts (i + 1)), Q.eval x ≠ 0 := by
      intro i hi x hx hQx
      have hx_ab : a < x ∧ x < b :=
        ⟨lt_of_le_of_lt (hpts_in i (by omega)).1 hx.1,
          lt_of_lt_of_le hx.2 (hpts_in (i + 1) (by omega)).2⟩
      have hx_R : x ∈ R := by
        rw [mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
        exact ⟨hQx, hx_ab⟩
      have hx_img : x ∈ Finset.image emb Finset.univ := by
        rwa [Finset.image_orderEmbOfFin_univ]
      rcases mem_image.mp hx_img with ⟨j, _, hjx⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hm0 : 0 < m := Nat.zero_lt_of_lt j.2
        have hlt : emb j < emb ⟨0, hm0⟩ := by
          have := hx.2
          simp only [pts, zero_add, Nat.succ_ne_zero, ↓reduceIte, hm0, ↓reduceDIte] at this
          rwa [hjx]
        have := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hlt)
        omega
      · have him : i - 1 < m := by omega
        have hgt : emb ⟨i - 1, him⟩ < emb j := by
          have := hx.1
          simp only [pts, hi0, ↓reduceIte, him, ↓reduceDIte] at this
          rwa [hjx]
        have hj_gt : i - 1 < j.1 := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hgt)
        by_cases hi1 : i < m
        · have hlt : emb j < emb ⟨i, hi1⟩ := by
            have := hx.2
            simp only [pts, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hi1,
              ↓reduceDIte] at this
            rwa [hjx]
          have hj_lt : j.1 < i := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hlt)
          omega
        · omega
    have hcont : Continuous fun x : ℝ ↦ CircleMethod.stdExp (P.eval x) :=
      CircleMethod.continuous_stdExp.comp P.continuous
    have hsplit : ∀ k ≤ m + 1,
        ∫ x in a..pts k, CircleMethod.stdExp (P.eval x) =
          ∑ i ∈ range k, ∫ x in pts i..pts (i + 1), CircleMethod.stdExp (P.eval x) := by
      intro k hk
      induction k with
      | zero => simp [hpts0]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have htot := hsplit (m + 1) le_rfl
    rw [hptsm] at htot
    rw [htot]
    refine (norm_sum_le _ _).trans ?_
    have hpiece : ∀ i ∈ range (m + 1),
        ‖∫ x in pts i..pts (i + 1), CircleMethod.stdExp (P.eval x)‖ ≤ 1 / (Real.pi * μ) := by
      intro i hi
      have hi_lt : i < m + 1 := mem_range.mp hi
      have hle : pts i ≤ pts (i + 1) := hpts_mono i (by omega)
      refine norm_integral_stdExp_poly_first_deriv_const_sign hle hμ (fun x hx ↦ ?_)
        (poly_const_sign_of_no_roots_Ioo hle (hpts_no_root i hi_lt))
      exact hge x ⟨(hpts_in i (by omega)).1.trans hx.1, hx.2.trans (hpts_in (i + 1) (by omega)).2⟩
    refine (Finset.sum_le_sum hpiece).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : m + 1 ≤ d)
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    calc ((m + 1 : ℕ) : ℝ) * (1 / (Real.pi * μ))
        ≤ (d : ℝ) * (1 / (1 * μ)) := by gcongr
      _ = (d : ℝ) / μ := by ring

private lemma norm_integral_stdExp_poly_kth_deriv (d : ℕ) (hd : 1 ≤ d) :
    ∀ (k : ℕ), 1 ≤ k → ∃ C > 0, ∀ (P : ℝ[X]), P.natDegree ≤ d → ∀ (a b μ : ℝ),
      a ≤ b → 0 < μ →
      (∀ x ∈ Set.Icc a b, μ ≤ |(Polynomial.derivative^[k] P).eval x|) →
      ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤ C * μ ^ (-(1 / (k : ℝ))) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨d, by positivity, fun P hP a b μ hab hμ hge ↦ ?_⟩
    have h := norm_integral_stdExp_poly_first_deriv hd hP hab hμ (by simpa using hge)
    refine h.trans_eq ?_
    rw [Nat.cast_one, div_one, Real.rpow_neg_one, div_eq_mul_inv]
  | succ k hk ih =>
    rcases ih with ⟨C, hC, hIH⟩
    refine ⟨2 + 2 * C, by positivity, fun P hP a b μ hab hμ hge ↦ ?_⟩
    set Q : ℝ[X] := Polynomial.derivative^[k] P
    have hQd : Polynomial.derivative Q = Polynomial.derivative^[k + 1] P :=
      (Function.iterate_succ_apply' Polynomial.derivative k P).symm
    have hge' : ∀ x ∈ Set.Icc a b, μ ≤ |(Polynomial.derivative Q).eval x| := by
      rwa [hQd]
    have hno : ∀ x ∈ Set.Ioo a b, (Polynomial.derivative Q).eval x ≠ 0 := fun x hx h0 ↦ by
      have := hge' x (Set.Ioo_subset_Icc_self hx)
      rw [h0, abs_zero] at this; linarith
    have hsign := poly_const_sign_of_no_roots_Ioo hab hno
    have hderiv_sign : (∀ x ∈ Set.Icc a b, μ ≤ (Polynomial.derivative Q).eval x) ∨
        (∀ x ∈ Set.Icc a b, (Polynomial.derivative Q).eval x ≤ -μ) := by
      rcases hsign with hpos | hneg
      · left; intro x hx
        have h1 := hge' x hx
        rwa [abs_of_nonneg (hpos x hx)] at h1
      · right; intro x hx
        have h1 := hge' x hx
        rw [abs_of_nonpos (hneg x hx)] at h1; linarith
    set δ : ℝ := μ ^ (-(1 / ((k + 1 : ℕ) : ℝ)))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hμ _
    have hcont : Continuous fun x : ℝ ↦ CircleMethod.stdExp (P.eval x) :=
      CircleMethod.continuous_stdExp.comp P.continuous
    have htriv : ∀ u v : ℝ, u ≤ v → ‖∫ x in u..v, CircleMethod.stdExp (P.eval x)‖ ≤ v - u := by
      intro u v huv
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := u) (b := v) (f := fun x ↦ CircleMethod.stdExp (P.eval x))
        fun x _ ↦ (CircleMethod.norm_stdExp _).le
      simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using h1
    have hsplit3 : ∀ c : ℝ, c ∈ Set.Icc a b →
        (a < max a (c - δ) → ∀ x ∈ Set.Icc a (max a (c - δ)), μ * δ ≤ |Q.eval x|) →
        (min b (c + δ) < b → ∀ x ∈ Set.Icc (min b (c + δ)) b, μ * δ ≤ |Q.eval x|) →
        ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤ (2 + 2 * C) * δ := by
      intro c hc hleft hright
      set u : ℝ := max a (c - δ)
      set v : ℝ := min b (c + δ)
      have hau : a ≤ u := le_max_left _ _
      have hub : u ≤ b := max_le hab (by linarith [hc.2])
      have huv : u ≤ v := max_le (le_min hab (by linarith [hc.1]))
        (le_min (by linarith [hc.2]) (by linarith))
      have hvb : v ≤ b := min_le_left _ _
      have h1 : ∫ x in a..b, CircleMethod.stdExp (P.eval x) =
          (∫ x in a..u, CircleMethod.stdExp (P.eval x)) +
            ((∫ x in u..v, CircleMethod.stdExp (P.eval x)) +
              (∫ x in v..b, CircleMethod.stdExp (P.eval x))) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable u v)
            (hcont.intervalIntegrable v b),
          intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a u)
            (hcont.intervalIntegrable u b)]
      rw [h1]
      have hmid : ‖∫ x in u..v, CircleMethod.stdExp (P.eval x)‖ ≤ 2 * δ :=
        (htriv u v huv).trans (by
          dsimp [u, v]; linarith [le_max_right a (c - δ), min_le_right b (c + δ)])
      have hμδ_eq : (μ * δ) ^ (-(1 / (k : ℝ))) = δ := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        dsimp [δ]
        rw [Real.mul_rpow hμ.le (Real.rpow_pos_of_pos hμ _).le, ← Real.rpow_mul hμ.le,
          ← Real.rpow_add hμ]
        congr 1
        push_cast
        field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]
        ring
      have hL : ‖∫ x in a..u, CircleMethod.stdExp (P.eval x)‖ ≤ C * δ := by
        rcases eq_or_lt_of_le hau with heq | hlt
        · rw [← heq, intervalIntegral.integral_same, norm_zero]; positivity
        · exact (hIH P hP a u (μ * δ) hau (mul_pos hμ hδ_pos) (hleft hlt)).trans_eq
            (by rw [hμδ_eq])
      have hR : ‖∫ x in v..b, CircleMethod.stdExp (P.eval x)‖ ≤ C * δ := by
        rcases eq_or_lt_of_le hvb with heq | hlt
        · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
        · exact (hIH P hP v b (μ * δ) hvb (mul_pos hμ hδ_pos) (hright hlt)).trans_eq
            (by rw [hμδ_eq])
      have htri : ‖(∫ x in a..u, CircleMethod.stdExp (P.eval x)) +
          ((∫ x in u..v, CircleMethod.stdExp (P.eval x)) +
            (∫ x in v..b, CircleMethod.stdExp (P.eval x)))‖ ≤
          ‖∫ x in a..u, CircleMethod.stdExp (P.eval x)‖ +
            ‖∫ x in u..v, CircleMethod.stdExp (P.eval x)‖ +
            ‖∫ x in v..b, CircleMethod.stdExp (P.eval x)‖ := by
        linarith [norm_add_le (∫ x in a..u, CircleMethod.stdExp (P.eval x))
          ((∫ x in u..v, CircleMethod.stdExp (P.eval x)) +
            (∫ x in v..b, CircleMethod.stdExp (P.eval x))),
          norm_add_le (∫ x in u..v, CircleMethod.stdExp (P.eval x))
            (∫ x in v..b, CircleMethod.stdExp (P.eval x))]
      linarith
    have hmono_bound : ∀ (R : ℝ[X]),
        (∀ x, |R.eval x| = |Q.eval x|) →
        (∀ x y, a ≤ x → x ≤ y → y ≤ b → μ * (y - x) ≤ R.eval y - R.eval x) →
        ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤ (2 + 2 * C) * δ := by
      intro R hRabs hmvt
      have hmin_eq : ∀ c : ℝ, min b (c + δ) < b → min b (c + δ) = c + δ := fun c hlt ↦
        min_eq_right (by by_contra! h; rw [min_eq_left h.le] at hlt; exact lt_irrefl _ hlt)
      have hmax_eq : ∀ c : ℝ, a < max a (c - δ) → max a (c - δ) = c - δ := fun c hlt ↦
        max_eq_right (by by_contra! h; rw [max_eq_left h.le] at hlt; exact lt_irrefl _ hlt)
      by_cases ha0 : 0 ≤ R.eval a
      · refine hsplit3 a ⟨le_rfl, hab⟩
          (fun hlt ↦ by exfalso; linarith [max_eq_left (by linarith : a - δ ≤ a)])
          (fun hlt x hx ↦ ?_)
        rw [hmin_eq a hlt] at hx
        have hm := hmvt a x le_rfl (by linarith [hx.1]) hx.2
        rw [← hRabs x]
        exact (by nlinarith [hx.1] : μ * δ ≤ R.eval x).trans (le_abs_self _)
      · by_cases hb0 : R.eval b ≤ 0
        · refine hsplit3 b ⟨hab, le_rfl⟩ (fun hlt x hx ↦ ?_)
            (fun hlt ↦ by exfalso; linarith [min_eq_left (by linarith : b ≤ b + δ)])
          rw [hmax_eq b hlt] at hx
          have hm := hmvt x b hx.1 (by linarith [hx.2]) le_rfl
          rw [← hRabs x]
          exact (by nlinarith [hx.2] : μ * δ ≤ -R.eval x).trans (neg_le_abs _)
        · push Not at ha0 hb0
          obtain ⟨c, hc, hc0⟩ :=
            intermediate_value_Icc hab R.continuous.continuousOn ⟨ha0.le, hb0.le⟩
          dsimp only at hc0
          refine hsplit3 c hc (fun hlt x hx ↦ ?_) (fun hlt x hx ↦ ?_)
          · rw [hmax_eq c hlt] at hx
            have hm := hmvt x c hx.1 (by linarith [hx.2]) hc.2
            rw [← hRabs x]
            exact (by rw [hc0] at hm; nlinarith [hx.2] : μ * δ ≤ -R.eval x).trans (neg_le_abs _)
          · rw [hmin_eq c hlt] at hx
            have hm := hmvt c x hc.1 (by linarith [hx.1]) hx.2
            rw [← hRabs x]
            exact (by rw [hc0] at hm; nlinarith [hx.1] : μ * δ ≤ R.eval x).trans (le_abs_self _)
    have hmvt_of_deriv : ∀ (R : ℝ[X]),
        (∀ x ∈ Set.Icc a b, μ ≤ (Polynomial.derivative R).eval x) →
        ∀ x y, a ≤ x → x ≤ y → y ≤ b → μ * (y - x) ≤ R.eval y - R.eval x := by
      intro R hpos x y hax hxy hyb
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ R.eval t)
          (fun t ↦ (Polynomial.derivative R).eval t) hlt R.continuous.continuousOn
          (fun t _ ↦ Polynomial.hasDerivAt R t)
        have hslope := hpos ξ ⟨hax.trans hξ.1.le, hξ.2.le.trans hyb⟩
        rwa [hξeq, le_div_iff₀ (sub_pos.mpr hlt)] at hslope
    rcases hderiv_sign with hpos | hneg
    · exact hmono_bound Q (fun _ ↦ rfl) (hmvt_of_deriv Q hpos)
    · refine hmono_bound (-Q) (fun x ↦ by simp) (hmvt_of_deriv (-Q) fun x hx ↦ ?_)
      simp only [map_neg, Polynomial.eval_neg]
      linarith [hneg x hx]

/-- **Polynomial Van der Corput oscillatory integral decay**: for every $d \ge 1$, there exists
$C > 0$ such that for all coefficient vectors $c : \mathrm{Fin}\, d \to \mathbb{R}$,
$\|\int_0^1 e(\sum_{j=0}^{d-1} c_j s^{j+1})\,ds\| \le C (1 + \sum_j |c_j|)^{-1/d}$. -/
theorem exists_poly_stdExp_integral_decay (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Fin d → ℝ),
      ‖∫ s in (0 : ℝ)..1, CircleMethod.stdExp (∑ j : Fin d, c j * s ^ (j.1 + 1))‖ ≤
        C * (1 + ∑ j : Fin d, |c j|) ^ (-(1 / (d : ℝ))) := by
  classical
  have hK : ∀ k ∈ Icc 1 d, ∃ C > 0, ∀ (P : ℝ[X]), P.natDegree ≤ d → ∀ (a b μ : ℝ),
      a ≤ b → 0 < μ →
      (∀ x ∈ Set.Icc a b, μ ≤ |(Polynomial.derivative^[k] P).eval x|) →
      ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤ C * μ ^ (-(1 / (k : ℝ))) :=
    fun k hk ↦ norm_integral_stdExp_poly_kth_deriv d hd k (mem_Icc.mp hk).1
  choose Ck hCk_pos hCk_bound using hK
  set Cmax : ℝ := ∑ k ∈ (Icc 1 d).attach, Ck k.1 k.2
  have hCmax_pos : 0 < Cmax := by
    refine Finset.sum_pos (fun k _ ↦ hCk_pos k.1 k.2) ?_
    exact ⟨⟨1, mem_Icc.mpr ⟨le_rfl, hd⟩⟩, mem_univ _⟩
  set B : ℝ := 2 * (d : ℝ) * (d.factorial : ℝ) + 2
  have hB_ge : (4 : ℝ) ≤ B := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hfac1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
    dsimp [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  set c₀ : ℝ := (1 / 2 : ℝ) * B ^ (-(d : ℤ))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    have h1 : B ^ (-(d : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    dsimp [c₀]; linarith
  refine ⟨max 2 (2 * Cmax * c₀ ^ (-(1 : ℝ))), by positivity, fun c ↦ ?_⟩
  set Λ : ℝ := ∑ j : Fin d, |c j|
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have htriv : ‖∫ s in (0 : ℝ)..1, CircleMethod.stdExp (∑ j : Fin d, c j * s ^ (j.1 + 1))‖ ≤ 1 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ CircleMethod.stdExp (∑ j : Fin d, c j * s ^ (j.1 + 1)))
      fun s _ ↦ (CircleMethod.norm_stdExp _).le
    simpa using h1
  rcases le_or_gt Λ 1 with hΛ1 | hΛ1
  · have hpow : (1 / 2 : ℝ) ≤ (1 + Λ) ^ (-(1 / (d : ℝ))) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / (d : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
            have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 hd_pos.le
            linarith
        _ ≤ (1 + Λ) ^ (-(1 / (d : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
    calc ‖∫ s in (0 : ℝ)..1, CircleMethod.stdExp (∑ j : Fin d, c j * s ^ (j.1 + 1))‖
        ≤ 1 := htriv
      _ = 2 * (1 / 2) := by norm_num
      _ ≤ max 2 (2 * Cmax * c₀ ^ (-(1 : ℝ))) * (1 + Λ) ^ (-(1 / (d : ℝ))) :=
          mul_le_mul (le_max_left _ _) hpow (by norm_num) (by positivity)
  · set P : ℝ[X] := ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j.1 + 1)
    have hP_deg : P.natDegree ≤ d := by
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      exact (Polynomial.natDegree_C_mul_X_pow_le (c j) (j.1 + 1)).trans (by omega)
    have hP_eval : ∀ s : ℝ, P.eval s = ∑ j : Fin d, c j * s ^ (j.1 + 1) := fun s ↦ by
      dsimp [P]
      have hmap : (∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j.1 + 1)).eval s =
          ∑ j : Fin d, (Polynomial.C (c j) * Polynomial.X ^ (j.1 + 1)).eval s :=
        map_sum (Polynomial.evalRingHom s) _ _
      rw [hmap]
      simp
    have hΛ_pos : 0 < Λ := by linarith
    obtain ⟨k, hk, hderiv⟩ := exists_poly_deriv_lower_bound hd c hΛ_pos
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkd : k ≤ d := (mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hint := hCk_bound k hk P hP_deg 0 1 (c₀ * Λ) zero_le_one (mul_pos hc₀_pos hΛ_pos) hderiv
    simp_rw [hP_eval] at hint
    have hCk_le : Ck k hk ≤ Cmax :=
      Finset.single_le_sum (f := fun x : {x // x ∈ Icc 1 d} ↦ Ck x.1 x.2)
        (fun x _ ↦ (hCk_pos x.1 x.2).le) (mem_univ ⟨k, hk⟩)
    have hc₀_pow : c₀ ^ (-(1 / (k : ℝ))) ≤ c₀ ^ (-(1 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_ge hc₀_pos hc₀_le1 ?_
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1' hk_pos.le
      linarith
    have hΛ_pow : Λ ^ (-(1 / (k : ℝ))) ≤ 2 * (1 + Λ) ^ (-(1 / (d : ℝ))) := by
      have h1 : Λ ^ (-(1 / (k : ℝ))) ≤ Λ ^ (-(1 / (d : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le hΛ1.le ?_
        have : 1 / (d : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos (by exact_mod_cast hkd)
        linarith
      have h2 : (1 + Λ) ^ (-(1 / (d : ℝ))) ≥ (2 * Λ) ^ (-(1 / (d : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
      have h3 : (2 * Λ) ^ (-(1 / (d : ℝ))) = (2 : ℝ) ^ (-(1 / (d : ℝ))) * Λ ^ (-(1 / (d : ℝ))) :=
        Real.mul_rpow (by norm_num) hΛ_pos.le
      have h4 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (d : ℝ))) := by
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
          _ ≤ (2 : ℝ) ^ (-(1 / (d : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 hd_pos.le
              linarith
      have h5 : (1 / 2 : ℝ) * Λ ^ (-(1 / (d : ℝ))) ≤ (1 + Λ) ^ (-(1 / (d : ℝ))) := by
        calc (1 / 2 : ℝ) * Λ ^ (-(1 / (d : ℝ)))
            ≤ (2 : ℝ) ^ (-(1 / (d : ℝ))) * Λ ^ (-(1 / (d : ℝ))) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (2 * Λ) ^ (-(1 / (d : ℝ))) := h3.symm
          _ ≤ (1 + Λ) ^ (-(1 / (d : ℝ))) := h2
      linarith
    calc ‖∫ s in (0 : ℝ)..1, CircleMethod.stdExp (∑ j : Fin d, c j * s ^ (j.1 + 1))‖
        ≤ Ck k hk * (c₀ * Λ) ^ (-(1 / (k : ℝ))) := hint
      _ = Ck k hk * (c₀ ^ (-(1 / (k : ℝ))) * Λ ^ (-(1 / (k : ℝ)))) := by
          rw [Real.mul_rpow hc₀_pos.le hΛ_pos.le]
      _ ≤ Cmax * (c₀ ^ (-(1 : ℝ)) * (2 * (1 + Λ) ^ (-(1 / (d : ℝ))))) := by
          gcongr
      _ = (2 * Cmax * c₀ ^ (-(1 : ℝ))) * (1 + Λ) ^ (-(1 / (d : ℝ))) := by ring
      _ ≤ max 2 (2 * Cmax * c₀ ^ (-(1 : ℝ))) * (1 + Λ) ^ (-(1 / (d : ℝ))) := by
          gcongr; exact le_max_right _ _

end PolyVanDerCorput

/-! ### 2. Divisor Moment and Log-Factor 1D Weyl Inequality -/

section LogWeyl1D

/-- Unweighted $k$-th divisor moment bound from `Nat.sum_Icc_card_divisors_pow_div_le`:
$\sum_{m=1}^M \tau(m)^k \le M (\log M + 1)^{2^k}$ for every $M \ge 1$ and $k \in \mathbb{N}$. -/
theorem sum_Icc_card_divisors_pow_le {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ∑ m ∈ Icc 1 M, (#m.divisors : ℝ) ^ k ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) := by
  have h1 := Nat.sum_Icc_card_divisors_pow_div_le hM k
  calc ∑ m ∈ Icc 1 M, (#m.divisors : ℝ) ^ k
      ≤ ∑ m ∈ Icc 1 M, (M : ℝ) * ((#m.divisors : ℝ) ^ k / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rcases mem_Icc.mp hm with ⟨hm1, hmM⟩
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        rw [mul_div_assoc', le_div_iff₀ hm_pos, mul_comm (M : ℝ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmM) (by positivity)
    _ = (M : ℝ) * ∑ m ∈ Icc 1 M, (#m.divisors : ℝ) ^ k / (m : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)

private lemma log_factor_rat_bound {d N q : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    ((d.factorial : ℝ) * (N : ℝ) ^ (d - 1) / (q : ℝ) + 1) *
        (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      6 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) * (N : ℝ) ^ d *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hfac : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ (d - 1) := by
    simpa using (by exact_mod_cast Nat.pow_le_pow_right hN (by omega : 1 ≤ d - 1) :
      ((N ^ 1 : ℕ) : ℝ) ≤ ((N ^ (d - 1) : ℕ) : ℝ))
  have hexp : (N : ℝ) ^ (d - 1) * (N : ℝ) = (N : ℝ) ^ d := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hs1 : (d.factorial : ℝ) * (N : ℝ) ^ (d - 1) / (q : ℝ) + 1 ≤
      (d.factorial : ℝ) * ((N : ℝ) ^ (d - 1) / (q : ℝ) + 1) := by rw [mul_div_assoc]; linarith
  have hs2 : 3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
      3 * (1 + Real.log (q : ℝ)) * ((N : ℝ) + (q : ℝ)) := by nlinarith
  have hs3 : ((N : ℝ) ^ (d - 1) / (q : ℝ) + 1) * ((N : ℝ) + (q : ℝ)) ≤
      2 * (N : ℝ) ^ d * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by
    have hp1 : ((N : ℝ) ^ (d - 1) / (q : ℝ) + 1) * ((N : ℝ) + (q : ℝ)) =
        (N : ℝ) ^ d / (q : ℝ) + (N : ℝ) ^ (d - 1) + (N : ℝ) + (q : ℝ) := by
      rw [← hexp]; field_simp; ring
    have hp2 : (N : ℝ) ^ d * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) =
        (N : ℝ) ^ d / (q : ℝ) + (N : ℝ) ^ (d - 1) + (q : ℝ) := by
      rw [← hexp]; field_simp
    rw [hp1, mul_assoc, hp2]
    linarith [show 0 ≤ (N : ℝ) ^ d / (q : ℝ) + (q : ℝ) by positivity]
  calc ((d.factorial : ℝ) * (N : ℝ) ^ (d - 1) / (q : ℝ) + 1) *
          (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))
      ≤ ((d.factorial : ℝ) * ((N : ℝ) ^ (d - 1) / (q : ℝ) + 1)) *
          (3 * (1 + Real.log (q : ℝ)) * ((N : ℝ) + (q : ℝ))) :=
        mul_le_mul hs1 hs2 (by positivity) (by positivity)
    _ = 3 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) *
          (((N : ℝ) ^ (d - 1) / (q : ℝ) + 1) * ((N : ℝ) + (q : ℝ))) := by ring
    _ ≤ 3 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) *
          (2 * (N : ℝ) ^ d * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_left hs3 (by positivity)
    _ = 6 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) * (N : ℝ) ^ d *
          (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by ring

private lemma log_weyl_S_pi_le {d N q : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N ^ d) {P : ℝ[X]} {a : ℤ} (hcop : Nat.Coprime a.natAbs q)
    (hap : |P.coeff d - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let E_div : ℕ := 2 ^ (2 * (d - 2))
    let K_nat : ℕ := E_div + 1
    let A_log : ℝ := max 1 (Real.log (d.factorial : ℝ) + (d : ℝ))
    let W : ℝ := 1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d
    ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 N),
        Real.linearExpBound N (((d.factorial * ∏ i, h i : ℕ) : ℝ) * P.coeff d) ≤
      3 * (d.factorial : ℝ) * A_log ^ K_nat * (d : ℝ) *
        (1 + Real.log (N : ℝ)) ^ K_nat * (N : ℝ) ^ d * W ^ (1 / 2 : ℝ) := by
  intro E_div K_nat A_log W
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hA_ge1 : 1 ≤ A_log := le_max_left _ _
  have hL_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
  have hW_pos : 0 < W := by dsimp [W]; positivity
  set M : ℕ := d.factorial * N ^ (d - 1)
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.factorial_pos d) (Nat.pow_pos hN)
  have hlogM : Real.log (M : ℝ) + 1 ≤ A_log * (1 + Real.log (N : ℝ)) := by
    have hMeq : Real.log (M : ℝ) =
        Real.log (d.factorial : ℝ) + ((d - 1 : ℕ) : ℝ) * Real.log N := by
      dsimp [M]
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (pow_ne_zero _ hNp.ne'), Real.log_pow]
    rw [hMeq]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    have hfac_nn : 0 ≤ Real.log (d.factorial : ℝ) := Real.log_natCast_nonneg _
    have hd1 : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have hA1 : Real.log (d.factorial : ℝ) + (d : ℝ) ≤ A_log := le_max_right _ _
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hlogq : 1 + Real.log (q : ℝ) ≤ (d : ℝ) * (1 + Real.log (N : ℝ)) := by
    have h1 : Real.log (q : ℝ) ≤ (d : ℝ) * Real.log (N : ℝ) :=
      (Real.log_le_log hqp (by exact_mod_cast hqN : (q : ℝ) ≤ ((N ^ d : ℕ) : ℝ))).trans_eq
        (by rw [Nat.cast_pow, Real.log_pow])
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith [Real.log_natCast_nonneg N]
  set S_pi : ℝ := ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 N),
    Real.linearExpBound N (((d.factorial * ∏ i, h i : ℕ) : ℝ) * P.coeff d)
  have hS_pi_nn : 0 ≤ S_pi := Finset.sum_nonneg fun _ _ ↦ Real.linearExpBound_nonneg N _
  have hpi_le : S_pi ≤ ∑ m ∈ Icc 1 M, ((#m.divisors : ℝ) ^ (d - 2)) *
      Real.linearExpBound N ((m : ℝ) * P.coeff d) := by
    have hfib :=
      PaperLib.Nat.sum_piFinset_Ico_le_sum_Icc_card_divisors_pow_pred (r := d - 1) (H := N)
      (k := d.factorial) (by omega) (Nat.factorial_pos d)
      (fun m ↦ Real.linearExpBound_nonneg N ((m : ℝ) * P.coeff d))
    simpa [S_pi, M, show d - 1 - 1 = d - 2 by omega] using hfib
  have hcs : S_pi ^ 2 ≤
      (∑ m ∈ Icc 1 M, (#m.divisors : ℝ) ^ (2 * (d - 2))) *
      (∑ m ∈ Icc 1 M, (Real.linearExpBound N ((m : ℝ) * P.coeff d)) ^ 2) := by
    have h1 := pow_le_pow_left₀ hS_pi_nn hpi_le 2
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 M)
      (fun m ↦ (#m.divisors : ℝ) ^ (d - 2))
      (fun m ↦ Real.linearExpBound N ((m : ℝ) * P.coeff d))
    refine h1.trans (h2.trans_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← pow_mul, mul_comm (d - 2) 2]
  have hdiv_mom : ∑ m ∈ Icc 1 M, (#m.divisors : ℝ) ^ (2 * (d - 2)) ≤
      (M : ℝ) * (A_log * (1 + Real.log (N : ℝ))) ^ E_div :=
    (sum_Icc_card_divisors_pow_le hM1 (2 * (d - 2))).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg M]) hlogM E_div) (by positivity))
  have hlin_sq : ∑ m ∈ Icc 1 M, (Real.linearExpBound N ((m : ℝ) * P.coeff d)) ^ 2 ≤
      (N : ℝ) * (6 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) * (N : ℝ) ^ d * W) := by
    have hsq_le : ∑ m ∈ Icc 1 M, (Real.linearExpBound N ((m : ℝ) * P.coeff d)) ^ 2 ≤
        (N : ℝ) * ∑ m ∈ Icc 1 M, Real.linearExpBound N ((m : ℝ) * P.coeff d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Real.linearExpBound_le N _)
        (Real.linearExpBound_nonneg N _)
    have hsum_m := PaperLib.Real.sum_Icc_linearExpBound_le (M := M) (N := N) hq hcop hap
    have hrat := log_factor_rat_bound hd hN hq
    have hMcast : (M : ℝ) = (d.factorial : ℝ) * (N : ℝ) ^ (d - 1) := by dsimp [M]; push_cast; rfl
    rw [hMcast] at hsum_m
    exact hsq_le.trans (mul_le_mul_of_nonneg_left (hsum_m.trans hrat) hNp.le)
  have hMN : (M : ℝ) * (N : ℝ) * (N : ℝ) ^ d = (d.factorial : ℝ) * (N : ℝ) ^ (2 * d) := by
    dsimp [M]; push_cast
    have hexp : (N : ℝ) ^ (d - 1) * (N : ℝ) = (N : ℝ) ^ d := by
      rw [← pow_succ, show d - 1 + 1 = d by omega]
    calc (d.factorial : ℝ) * (N : ℝ) ^ (d - 1) * (N : ℝ) * (N : ℝ) ^ d
        = (d.factorial : ℝ) * ((N : ℝ) ^ (d - 1) * (N : ℝ)) * (N : ℝ) ^ d := by ring
      _ = (d.factorial : ℝ) * ((N : ℝ) ^ d * (N : ℝ) ^ d) := by rw [hexp]; ring
      _ = (d.factorial : ℝ) * (N : ℝ) ^ (2 * d) := by rw [← pow_add, two_mul]
  have hpow_le : (A_log * (1 + Real.log (N : ℝ))) ^ E_div * (1 + Real.log (q : ℝ)) ≤
      (d : ℝ) ^ 2 * A_log ^ (2 * K_nat) * (1 + Real.log (N : ℝ)) ^ (2 * K_nat) := by
    have h1 : (A_log * (1 + Real.log (N : ℝ))) ^ E_div * (1 + Real.log (q : ℝ)) ≤
        (d : ℝ) * A_log ^ E_div * (1 + Real.log (N : ℝ)) ^ K_nat := by
      calc (A_log * (1 + Real.log (N : ℝ))) ^ E_div * (1 + Real.log (q : ℝ))
          ≤ (A_log * (1 + Real.log (N : ℝ))) ^ E_div * ((d : ℝ) * (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hlogq (by positivity)
        _ = (d : ℝ) * A_log ^ E_div * (1 + Real.log (N : ℝ)) ^ (E_div + 1) := by
            rw [mul_pow, pow_succ]; ring
        _ = (d : ℝ) * A_log ^ E_div * (1 + Real.log (N : ℝ)) ^ K_nat := rfl
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hA_pow : A_log ^ E_div ≤ A_log ^ (2 * K_nat) :=
      pow_le_pow_right₀ hA_ge1 (by dsimp [K_nat]; omega)
    have hL_pow : (1 + Real.log (N : ℝ)) ^ K_nat ≤ (1 + Real.log (N : ℝ)) ^ (2 * K_nat) :=
      pow_le_pow_right₀ hL_ge1 (by omega)
    exact h1.trans (by gcongr)
  have hW_sq : (W ^ (1 / 2 : ℝ)) ^ 2 = W := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW_pos.le]; norm_num
  have hS_pi_sq : S_pi ^ 2 ≤
      (3 * (d.factorial : ℝ) * A_log ^ K_nat * (d : ℝ) *
        (1 + Real.log (N : ℝ)) ^ K_nat * (N : ℝ) ^ d * W ^ (1 / 2 : ℝ)) ^ 2 := by
    have hprod := hcs.trans (mul_le_mul hdiv_mom hlin_sq
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    calc S_pi ^ 2
        ≤ (M : ℝ) * (A_log * (1 + Real.log (N : ℝ))) ^ E_div *
            ((N : ℝ) * (6 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) * (N : ℝ) ^ d * W)) := hprod
      _ = 6 * (d.factorial : ℝ) * ((M : ℝ) * (N : ℝ) * (N : ℝ) ^ d) *
            ((A_log * (1 + Real.log (N : ℝ))) ^ E_div * (1 + Real.log (q : ℝ))) * W := by ring
      _ ≤ 9 * (d.factorial : ℝ) ^ 2 * (N : ℝ) ^ (2 * d) *
            ((d : ℝ) ^ 2 * A_log ^ (2 * K_nat) * (1 + Real.log (N : ℝ)) ^ (2 * K_nat)) * W := by
          rw [hMN]
          have h69 : 6 * (d.factorial : ℝ) * ((d.factorial : ℝ) * (N : ℝ) ^ (2 * d)) ≤
              9 * (d.factorial : ℝ) ^ 2 * (N : ℝ) ^ (2 * d) := by
            have : 0 ≤ (d.factorial : ℝ) ^ 2 * (N : ℝ) ^ (2 * d) := by positivity
            nlinarith
          gcongr
      _ = (3 * (d.factorial : ℝ) * A_log ^ K_nat * (d : ℝ) *
            (1 + Real.log (N : ℝ)) ^ K_nat * (N : ℝ) ^ d * W ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [mul_pow, hW_sq]; ring
  have hR_nn : 0 ≤ 3 * (d.factorial : ℝ) * A_log ^ K_nat * (d : ℝ) *
      (1 + Real.log (N : ℝ)) ^ K_nat * (N : ℝ) ^ d * W ^ (1 / 2 : ℝ) := by positivity
  nlinarith

/-- **Log-factor 1D Weyl inequality** (zero $N^\varepsilon$ loss): for every $d \ge 2$, there exist
constants $C, K > 0$ such that for every $P \in \mathbb{R}[X]$ of degree $\le d$, every $N \ge 1$,
and every coprime approximation $|P_d - a/q| \le 1/q^2$ ($q \ge 1$),
$\|\sum_{j=0}^{N-1} e(P(j))\| \le C N (1 + \log N)^K (1/q + 1/N + q/N^d)^{1/2^d}$. -/
theorem exists_log_weyl_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
      ∀ (P : ℝ[X]), P.natDegree ≤ d → ∀ (N : ℕ), 1 ≤ N →
        ∀ (a : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime a.natAbs q →
          |P.coeff d - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
          ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤
            C * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K *
              (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ d) := by
  set E_div : ℕ := 2 ^ (2 * (d - 2))
  set K_nat : ℕ := E_div + 1
  set A_log : ℝ := max 1 (Real.log (d.factorial : ℝ) + (d : ℝ))
  set C₀ : ℝ := (2 : ℝ) ^ (2 ^ (d - 1)) *
    ((d - 1 : ℕ) + 3 * (d.factorial : ℝ) * A_log ^ K_nat * (d : ℝ))
  set C_fin : ℝ := max 1 (C₀ ^ (1 / (2 : ℝ) ^ (d - 1)))
  have hC₀_pos : 0 < C₀ := by
    have hd1 : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hfac : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hd_pos : (0 : ℝ) < d := by positivity
    dsimp [C₀]; positivity
  have hK_pos : (0 : ℝ) < (K_nat : ℝ) := by positivity
  refine ⟨C_fin, (K_nat : ℝ), by positivity, hK_pos, fun P hP N hN a q hq hcop hap ↦ ?_⟩
  set W : ℝ := 1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
  have hW_pos : 0 < W := by dsimp [W]; positivity
  rcases le_or_gt 1 W with hW1 | hW1
  · have htriv : ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤ (N : ℝ) := by
      simpa [Int.card_Ico] using CircleMethod.norm_sum_stdExp_le_card (Ico (0 : ℤ) N)
        (fun j : ℤ ↦ P.eval (j : ℝ))
    have hC1 : 1 ≤ C_fin := le_max_left _ _
    have hLK : 1 ≤ (1 + Real.log (N : ℝ)) ^ (K_nat : ℝ) := Real.one_le_rpow hL_ge1 hK_pos.le
    have hWr : 1 ≤ W ^ (1 / (2 : ℝ) ^ d) := Real.one_le_rpow hW1 (by positivity)
    calc ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖
        ≤ (N : ℝ) := htriv
      _ = 1 * (N : ℝ) * 1 * 1 := by ring
      _ ≤ C_fin * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (K_nat : ℝ) * W ^ (1 / (2 : ℝ) ^ d) := by
          gcongr
  · have hqN : q ≤ N ^ d := by
      by_contra! hlt
      have h1 : 1 < (q : ℝ) / (N : ℝ) ^ d :=
        (one_lt_div (by positivity)).mpr (by exact_mod_cast hlt)
      have : 1 < W := by dsimp [W]; linarith [show 0 < 1 / (q : ℝ) + 1 / (N : ℝ) by positivity]
      linarith
    have hS_pi_le := log_weyl_S_pi_le hd hN hq hqN hcop hap
    have hsharp := P.norm_sum_stdExp_pow_le_sharp hd hN hP
    have hzero : ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (N : ℝ) ^ (d - 1) ≤
        (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d * ((d - 1 : ℕ) : ℝ) *
          (1 + Real.log (N : ℝ)) ^ K_nat * W ^ (1 / 2 : ℝ) := by
      have hNd : (N : ℝ) ^ (d - 1) = (N : ℝ) ^ d * (1 / (N : ℝ)) := by
        rw [show (N : ℝ) ^ d = (N : ℝ) ^ (d - 1) * (N : ℝ) by
          rw [← pow_succ, show d - 1 + 1 = d by omega]]
        field_simp
      have h1N_le : 1 / (N : ℝ) ≤ W ^ (1 / 2 : ℝ) := by
        have h1 : 1 / (N : ℝ) ≤ W := by
          dsimp [W]; linarith [show 0 ≤ 1 / (q : ℝ) + (q : ℝ) / (N : ℝ) ^ d by positivity]
        calc 1 / (N : ℝ) ≤ W := h1
          _ = W ^ (1 : ℝ) := (Real.rpow_one W).symm
          _ ≤ W ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hW_pos hW1.le (by norm_num)
      have hpow2 : (2 : ℝ) ^ (d - 2) ≤ (2 : ℝ) ^ (d - 1) :=
        pow_le_pow_right₀ one_le_two (by omega)
      have hLK1 : 1 ≤ (1 + Real.log (N : ℝ)) ^ K_nat := one_le_pow₀ hL_ge1
      calc ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (N : ℝ) ^ (d - 1)
          = ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * ((N : ℝ) ^ d * (1 / (N : ℝ))) * 1 := by
            rw [← hNd, mul_one]
        _ ≤ ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 1) * ((N : ℝ) ^ d * W ^ (1 / 2 : ℝ)) *
              (1 + Real.log (N : ℝ)) ^ K_nat := by gcongr
        _ = (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d * ((d - 1 : ℕ) : ℝ) *
              (1 + Real.log (N : ℝ)) ^ K_nat * W ^ (1 / 2 : ℝ) := by ring
    have hpow2N : (2 * (N : ℝ)) ^ (2 ^ (d - 1) - d) * ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d) ≤
        (2 : ℝ) ^ (2 ^ (d - 1)) * (N : ℝ) ^ (2 ^ (d - 1)) := by
      have hd_le : d ≤ 2 ^ (d - 1) := by have := Nat.lt_two_pow_self (n := d - 1); omega
      calc (2 * (N : ℝ)) ^ (2 ^ (d - 1) - d) * ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d)
          = (2 : ℝ) ^ ((2 ^ (d - 1) - d) + (d - 1)) * (N : ℝ) ^ ((2 ^ (d - 1) - d) + d) := by
            rw [mul_pow, pow_add, pow_add]; ring
        _ ≤ (2 : ℝ) ^ (2 ^ (d - 1)) * (N : ℝ) ^ (2 ^ (d - 1)) := by
            rw [Nat.sub_add_cancel hd_le]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega))
              (by positivity)
    have hcomb : ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ^ (2 ^ (d - 1)) ≤
        C₀ * (N : ℝ) ^ (2 ^ (d - 1)) * (1 + Real.log (N : ℝ)) ^ K_nat * W ^ (1 / 2 : ℝ) := by
      have hinner : ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (N : ℝ) ^ (d - 1) +
          (2 : ℝ) ^ (d - 1) * ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 N),
            Real.linearExpBound N (((d.factorial * ∏ i, h i : ℕ) : ℝ) * P.coeff d) ≤
          ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d) *
            (((d - 1 : ℕ) + 3 * (d.factorial : ℝ) * A_log ^ K_nat * (d : ℝ)) *
              (1 + Real.log (N : ℝ)) ^ K_nat * W ^ (1 / 2 : ℝ)) := by
        have hnz := mul_le_mul_of_nonneg_left hS_pi_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1))
        linarith
      refine hsharp.trans ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans ?_)
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hpow2N (by positivity)).trans_eq ?_
      dsimp [C₀]; ring
    set δ : ℝ := 1 / (2 : ℝ) ^ (d - 1)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_le1 : δ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
    have hroot := Real.rpow_le_rpow (by positivity) hcomb hδ_pos.le
    have hKδ : ((2 ^ (d - 1) : ℕ) : ℝ) * δ = 1 := by
      dsimp [δ]; push_cast; exact mul_one_div_cancel (by positivity)
    have hWexp : (W ^ (1 / 2 : ℝ)) ^ δ = W ^ (1 / (2 : ℝ) ^ d) := by
      rw [← Real.rpow_mul hW_pos.le]
      congr 1
      dsimp [δ]
      rw [show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) by
        rw [← pow_succ', show d - 1 + 1 = d by omega]]
      ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hKδ, Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (N : ℝ), ← Real.rpow_mul hNp.le, hKδ, Real.rpow_one,
      hWexp] at hroot
    have hL_root : ((1 + Real.log (N : ℝ)) ^ K_nat) ^ δ ≤
        (1 + Real.log (N : ℝ)) ^ (K_nat : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by nlinarith)
    calc ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖
        ≤ C₀ ^ δ * (N : ℝ) * ((1 + Real.log (N : ℝ)) ^ K_nat) ^ δ * W ^ (1 / (2 : ℝ) ^ d) := hroot
      _ ≤ C_fin * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (K_nat : ℝ) * W ^ (1 / (2 : ℝ) ^ d) := by
          gcongr
          exact le_max_right _ _

/-- **Log-factor 1D Weyl inequality on `Finset.Icc 1 N`** (shifted version of
`exists_log_weyl_bound`). -/
theorem exists_log_weyl_Icc_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
      ∀ (P : ℝ[X]), P.natDegree ≤ d → ∀ (N : ℕ), 1 ≤ N →
        ∀ (a : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime a.natAbs q →
          |P.coeff d - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
          ‖∑ n ∈ Icc 1 N, CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
            C * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K *
              (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ d) := by
  obtain ⟨C, K, hC, hK, hbound⟩ := exists_log_weyl_bound d hd
  refine ⟨C, K, hC, hK, fun P hP N hN a q hq hcop hap ↦ ?_⟩
  set Q : ℝ[X] := P.comp (Polynomial.X + 1)
  have hX1 : (Polynomial.X + (1 : ℝ[X])).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have hQ_deg : Q.natDegree ≤ d := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [hX1, mul_one]; exact hP
  have hQ_coeff : Q.coeff d = P.coeff d := by
    have hQsum : Q = ∑ k ∈ range (d + 1), Polynomial.C (P.coeff k) * (Polynomial.X + 1) ^ k :=
      Polynomial.eval₂_eq_sum_range' (f := Polynomial.C) (x := Polynomial.X + 1) (p := P)
        (Nat.lt_succ_of_le hP)
    rw [hQsum]
    have hcoeff : (∑ k ∈ range (d + 1), Polynomial.C (P.coeff k) * (Polynomial.X + 1) ^ k).coeff d =
        ∑ k ∈ range (d + 1), (Polynomial.C (P.coeff k) * (Polynomial.X + 1) ^ k).coeff d :=
      map_sum (Polynomial.lcoeff ℝ d) _ _
    rw [hcoeff, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_C_mul]
      have hmon : ((Polynomial.X + (1 : ℝ[X])) ^ d).coeff d = 1 := by
        have hm : (Polynomial.X + (1 : ℝ[X])).Monic := Polynomial.monic_X_add_C 1
        have hdeg : ((Polynomial.X + (1 : ℝ[X])) ^ d).natDegree = d := by
          rw [hm.natDegree_pow, hX1, mul_one]
        have hlc := (hm.pow d).leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg] at hlc
      rw [hmon, mul_one]
    · intro k hk hkd
      have hklt : k < d := by have := mem_range.mp hk; omega
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      have hdeg : ((Polynomial.X + (1 : ℝ[X])) ^ k).natDegree ≤ k :=
        (Polynomial.natDegree_pow_le).trans (by rw [hX1, mul_one])
      exact hdeg.trans_lt hklt
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hsum_eq : (∑ n ∈ Icc 1 N, CircleMethod.stdExp (P.eval (n : ℝ))) =
      ∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (Q.eval (j : ℝ)) := by
    refine Finset.sum_bij' (fun n _ ↦ (n : ℤ) - 1) (fun j _ ↦ (j + 1).toNat)
      (fun n hn ↦ by rw [mem_Icc] at hn; rw [mem_Ico]; omega)
      (fun j hj ↦ by rw [mem_Ico] at hj; rw [mem_Icc]; omega)
      (fun n hn ↦ by rw [mem_Icc] at hn; omega)
      (fun j hj ↦ by rw [mem_Ico] at hj; omega)
      (fun n hn ↦ ?_)
    dsimp [Q]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    congr 2
    push_cast; ring
  rw [hsum_eq]
  exact hbound Q hQ_deg N hN a q hq hcop (hQ_coeff.symm ▸ hap)

end LogWeyl1D

end MeasureTheory.WeylPrimeArcs
