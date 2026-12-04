/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.NormRepHyperbola
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.RamanujanTailBound

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LFunction

/-!
# Reciprocal-Weighted Hyperbola Asymptotics and Incoherent Eisenstein–Stirling Matching

Establishes the sharp log-free reciprocal-weighted hyperbola asymptotic via discrete Abel summation
of `∑_{n=1}^M normRepCount(n) / n`, the golden-ratio / class-number lower bound
`((quadChar D hD).LFunction 1).re⁻¹ ≤ 2 √D`, tower discriminant level dominance, and the polydisc
Cauchy–Bergman Eisenstein–Stirling matching bound (`abs_normRepCycleSum_div_sub_stirling_le`),
  following Sarvadaman
Chowla and Atle Selberg (*J. Reine Angew. Math.* **227**, 1967, pp. 86–110) and Jan Hendrik
Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and Tonghai Yang (*Astérisque*
**421**, 2020, Theorem B).

## Main declarations

* `EisensteinStirlingMatch.normRepCount_div_sum_bound`:
  sharp log-free reciprocal-weighted hyperbola asymptotic
  `|∑_{n=1}^M normRepCount(n)/n - (L₁ (log M + γ) + Re L'(1, χ_{-D}))| ≤ 24 * D / √M`.
* `EisensteinStirlingMatch.abs_normRepCycleSum_div_sub_stirling_le`:
  polydisc Cauchy–Bergman matching between `normRepCycleSum / R_ten` and `stirlingNormFunctional`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.NormRepHyperbola
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.RamanujanTailBound
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EisensteinStirlingMatch

/-! ### 1. Log-Free Reciprocal-Weighted Hyperbola via Discrete Abel Summation -/

private noncomputable def normRepDelta (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (m : ℕ) : ℝ :=
  let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  (∑ n ∈ Finset.Icc 1 m, normRepCount D hD n) -
    (m : ℝ) * ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re

private noncomputable def normRepAbelTerm (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (k : ℕ) : ℝ :=
  normRepDelta D hD (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))

private lemma sum_normRepCount_div_abel_eq (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {M : ℕ} (hM : 1 ≤ M) :
    let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (∑ n ∈ Finset.Icc 1 M, normRepCount D hD n / (n : ℝ)) -
        ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re *
          (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) =
      normRepDelta D hD M / (M : ℝ) +
        ∑ k ∈ Finset.range (M - 1), normRepAbelTerm D hD k := by
  intro _inst
  refine Nat.le_induction ?_ ?_ M hM
  · simp [normRepDelta]
  · intro r hr ih
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc]; omega
    have hr_sub : r + 1 - 1 = (r - 1) + 1 := by omega
    have hr_succ : (r - 1) + 1 = r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hstep_delta : normRepCount D hD (r + 1) -
        ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re =
        normRepDelta D hD (r + 1) - normRepDelta D hD r := by
      unfold normRepDelta
      rw [hIcc, Finset.sum_insert hnot]
      push_cast
      ring
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, mul_add]
    have hlhs : (normRepCount D hD (r + 1) / ((r + 1 : ℕ) : ℝ) +
          ∑ n ∈ Finset.Icc 1 r, normRepCount D hD n / (n : ℝ)) -
        (((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re * (1 / ((r + 1 : ℕ) : ℝ)) +
          ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re *
            ∑ n ∈ Finset.Icc 1 r, (1 : ℝ) / (n : ℝ)) =
        ((∑ n ∈ Finset.Icc 1 r, normRepCount D hD n / (n : ℝ)) -
          ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re *
            ∑ n ∈ Finset.Icc 1 r, (1 : ℝ) / (n : ℝ)) +
          (normRepCount D hD (r + 1) -
            ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re) / ((r + 1 : ℕ) : ℝ) := by
      ring
    rw [hlhs, ih, hstep_delta, hr_sub, Finset.sum_range_succ]
    unfold normRepAbelTerm
    rw [hr_succ, show r - 1 + 2 = r + 1 by omega]
    field_simp [hr_pos.ne', hr1_pos.ne']
    push_cast
    ring

private lemma sqrt_div_mul_succ_le (k : ℕ) :
    Real.sqrt ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) ≤
      2 * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
  set a : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
  set b : ℝ := Real.sqrt ((k + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (k + 1))
  have ha_sq : a ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = ((k + 2 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by rw [ha_sq, hb_sq]; push_cast; ring
  have h1_le : 1 ≤ 2 * (b - a) * b := by nlinarith
  rw [← ha_sq, ← hb_sq]
  have hlhs : a / (a ^ 2 * b ^ 2) = 1 / (a * b ^ 2) := by field_simp [ha_pos.ne', hb_pos.ne']
  have hrhs : 2 * (1 / a - 1 / b) = (2 * (b - a) * b) / (a * b ^ 2) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right h1_le (by positivity)

private lemma normRepAbelTerm_summable_and_tail_le (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    Summable (normRepAbelTerm D hD) ∧
      ∀ {M : ℕ}, 1 ≤ M →
        |(∑ k ∈ Finset.range (M - 1), normRepAbelTerm D hD k) -
            ∑' k : ℕ, normRepAbelTerm D hD k| ≤
          14 * (D : ℝ) / Real.sqrt (M : ℝ) := by
  let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hpt : ∀ k : ℕ, |normRepAbelTerm D hD k| ≤
      14 * (D : ℝ) * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
    intro k
    unfold normRepAbelTerm
    have hden_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) :=
      mul_pos (by positivity) (by positivity)
    rw [abs_div, abs_of_pos hden_pos]
    have h1 := normRepCount_sum_hyperbola_bound D hD (k + 1)
    have h2 := sqrt_div_mul_succ_le k
    calc |normRepDelta D hD (k + 1)| / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
        ≤ (7 * (D : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) /
            (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 7 * (D : ℝ) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by ring
      _ ≤ 7 * (D : ℝ) *
            (2 * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 14 * (D : ℝ) *
            (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 2 : ℕ) : ℝ)) := by ring
  have htele : ∀ (A N : ℕ),
      (∑ m ∈ Finset.range N,
        (1 / Real.sqrt ((A + m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((A + m + 2 : ℕ) : ℝ))) =
      1 / Real.sqrt ((A + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((A + N + 1 : ℕ) : ℝ) := by
    intro A N
    induction N with
    | zero => simp
    | succ r ih =>
        rw [Finset.sum_range_succ, ih, show A + (r + 1) + 1 = A + r + 2 by omega]
        ring
  have hmaj_sum : ∀ A : ℕ,
      Summable (fun m : ℕ ↦
        14 * (D : ℝ) *
          (1 / Real.sqrt ((A + m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((A + m + 2 : ℕ) : ℝ))) ∧
      (∑' m : ℕ,
        14 * (D : ℝ) *
          (1 / Real.sqrt ((A + m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((A + m + 2 : ℕ) : ℝ))) ≤
        14 * (D : ℝ) / Real.sqrt ((A + 1 : ℕ) : ℝ) := by
    intro A
    have hnn : ∀ m : ℕ, 0 ≤ 14 * (D : ℝ) *
        (1 / Real.sqrt ((A + m + 1 : ℕ) : ℝ) -
          1 / Real.sqrt ((A + m + 2 : ℕ) : ℝ)) := fun m ↦ by
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      rw [one_div, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (A + m + 1)))
    have hbd : ∀ N : ℕ,
        (∑ m ∈ Finset.range N,
          14 * (D : ℝ) *
            (1 / Real.sqrt ((A + m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((A + m + 2 : ℕ) : ℝ))) ≤
        14 * (D : ℝ) / Real.sqrt ((A + 1 : ℕ) : ℝ) := fun N ↦ by
      rw [← Finset.mul_sum, htele A N]
      have hpos : 0 ≤ 1 / Real.sqrt ((A + N + 1 : ℕ) : ℝ) := by positivity
      have hsub_le : 1 / Real.sqrt ((A + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((A + N + 1 : ℕ) : ℝ) ≤
          1 / Real.sqrt ((A + 1 : ℕ) : ℝ) := by linarith
      exact (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring)
    exact ⟨summable_of_sum_range_le hnn hbd, Real.tsum_le_of_sum_range_le hnn hbd⟩
  have hsum_abs : Summable (fun k : ℕ ↦ |normRepAbelTerm D hD k|) :=
    (hmaj_sum 0).1.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ by
      simpa using hpt k
  have hsum_f : Summable (normRepAbelTerm D hD) := hsum_abs.of_abs
  refine ⟨hsum_f, fun {M} hM ↦ ?_⟩
  rw [← hsum_f.sum_add_tsum_nat_add (M - 1)]
  simp only [sub_add_cancel_left, abs_neg]
  have htail_abs : Summable (fun m : ℕ ↦ |normRepAbelTerm D hD (m + (M - 1))|) :=
    (summable_nat_add_iff (M - 1)).mpr hsum_abs
  have hc1 : |∑' m : ℕ, normRepAbelTerm D hD (m + (M - 1))| ≤
      ∑' m : ℕ, |normRepAbelTerm D hD (m + (M - 1))| := by
    simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm ((summable_nat_add_iff (M - 1)).mpr hsum_f).norm
  have hle_maj : ∀ m : ℕ, |normRepAbelTerm D hD (m + (M - 1))| ≤
      14 * (D : ℝ) *
        (1 / Real.sqrt (((M - 1) + m + 1 : ℕ) : ℝ) -
          1 / Real.sqrt (((M - 1) + m + 2 : ℕ) : ℝ)) := fun m ↦ by
    simpa [show m + (M - 1) + 1 = (M - 1) + m + 1 by omega,
      show m + (M - 1) + 2 = (M - 1) + m + 2 by omega] using hpt (m + (M - 1))
  have hc2 := htail_abs.tsum_le_tsum hle_maj (hmaj_sum (M - 1)).1
  have hc3 := (hmaj_sum (M - 1)).2
  rw [show M - 1 + 1 = M by omega] at hc3
  linarith

private lemma eulerMascheroni_zero_one :
    0 < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 1 := by
  have h2 := HarmonicStirlingRem.harmonic_defect_bounds (n := 2) (by norm_num)
  have hsum2 : (∑ k ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (k : ℝ)) = 3 / 2 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  rw [hsum2, Nat.cast_ofNat] at h2
  have hlog2_lt1 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  have hlog2_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 ≠ 1)
    rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv] at h
    linarith
  exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

private lemma complex_div_nat_re (z : ℂ) (a : ℕ) :
    (z / (a : ℂ)).re = z.re / (a : ℝ) := by
  rw [← Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

private lemma direct_hyperbola_div_log_bound (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {M : ℕ} (hM : 1 ≤ M) :
    let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    |(∑ n ∈ Finset.Icc 1 M, normRepCount D hD n / (n : ℝ)) -
        (((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re *
            (Real.log (M : ℝ) + Real.eulerMascheroniConstant) +
          (deriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re)| ≤
      60 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
  intro _inst
  have hχ := _root_.UnitaryShimura.quadChar_ne_one D hD
  set χ := _root_.UnitaryShimura.quadChar D hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr (NeZero.pos D)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  obtain ⟨hU1, hU_le, hMU_le⟩ := nat_sqrt_div_bounds hM
  set U : ℕ := Nat.sqrt M
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU1
  have hinvU_le : 1 / (U : ℝ) ≤ 2 / Real.sqrt (M : ℝ) := by
    rw [div_le_div_iff₀ hU_pos (Real.sqrt_pos.mpr hM_pos), one_mul]
    have hm := (div_le_iff₀ hU_pos).mp hMU_le
    have hsq : (M : ℝ) = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
      (Real.mul_self_sqrt hM_pos.le).symm
    nlinarith [Real.sqrt_pos.mpr hM_pos]
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hU_pos (Nat.cast_le.mpr (Nat.sqrt_le_self M))
  have hgam_lt : Real.eulerMascheroniConstant < 1 ∧ 0 < Real.eulerMascheroniConstant :=
    ⟨eulerMascheroni_zero_one.2, eulerMascheroni_zero_one.1⟩
  have hsplit_hyp :
      (∑ n ∈ Finset.Icc 1 M, normRepCount D hD n / (n : ℝ)) =
        (∑ a ∈ Finset.Icc 1 U,
          ((χ (a : ZMod D)).re / (a : ℝ)) *
            (∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ))) +
        (∑ b ∈ Finset.Icc 1 U,
          ((1 : ℝ) / (b : ℝ)) *
            (∑ a ∈ Finset.Icc (U + 1) (M / b), (χ (a : ZMod D)).re / (a : ℝ))) := by
    have hrew : (∑ n ∈ Finset.Icc 1 M, normRepCount D hD n / (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors,
          ((χ (d : ZMod D)).re / (d : ℝ)) * ((1 : ℝ) / ((n / d : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [normRepCount_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hn_eq : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
      rw [hn_eq]
      ring
    rw [hrew, sum_Icc_divisors_hyperbola_eq M
      (fun a b ↦ ((χ (a : ZMod D)).re / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)))]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
  set T₁ : ℝ := ∑ a ∈ Finset.Icc 1 U,
    ((χ (a : ZMod D)).re / (a : ℝ)) * (∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ))
  set T₂ : ℝ := ∑ b ∈ Finset.Icc 1 U,
    ((1 : ℝ) / (b : ℝ)) * (∑ a ∈ Finset.Icc (U + 1) (M / b), (χ (a : ZMod D)).re / (a : ℝ))
  have hT₂_le : |T₂| ≤ 16 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
    have hinner_b : ∀ b ∈ Finset.Icc 1 U,
        |∑ a ∈ Finset.Icc (U + 1) (M / b), (χ (a : ZMod D)).re / (a : ℝ)| ≤
          4 * (D : ℝ) / (U : ℝ) := fun b _ ↦ by
      by_cases hle : U + 1 ≤ M / b
      · have hsplit_a :
            (∑ a ∈ Finset.Icc 1 (M / b), (χ (a : ZMod D)).re / (a : ℝ)) =
            (∑ a ∈ Finset.Icc 1 U, (χ (a : ZMod D)).re / (a : ℝ)) +
              (∑ a ∈ Finset.Icc (U + 1) (M / b), (χ (a : ZMod D)).re / (a : ℝ)) := by
          have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Icc (U + 1) (M / b)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
          have hunion : Finset.Icc 1 U ∪ Finset.Icc (U + 1) (M / b) = Finset.Icc 1 (M / b) := by
            ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          rw [← hunion, Finset.sum_union hdisj]
        have hp_re : ∀ K : ℕ, 1 ≤ K →
            |(∑ a ∈ Finset.Icc 1 K, (χ (a : ZMod D)).re / (a : ℝ)) - (χ.LFunction 1).re| ≤
              2 * (D : ℝ) / (K : ℝ) := fun K hK ↦ by
          have h1 := norm_LFunction_one_sub_partial_le hχ hK
          have hre_eq : (χ.LFunction 1).re -
              (∑ a ∈ Finset.Icc 1 K, (χ (a : ZMod D)).re / (a : ℝ)) =
              (χ.LFunction 1 - ∑ a ∈ Finset.Icc 1 K, χ a / (a : ℂ)).re := by
            rw [Complex.sub_re, Complex.re_sum]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            exact (complex_div_nat_re (χ a) a).symm
          rw [abs_sub_comm, hre_eq]
          exact (Complex.abs_re_le_norm _).trans h1
        have hb1 := hp_re U hU1
        have hb2 := hp_re (M / b) (by omega)
        have hMb_ge : (U : ℝ) ≤ ((M / b : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hb2' : 2 * (D : ℝ) / ((M / b : ℕ) : ℝ) ≤ 2 * (D : ℝ) / (U : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hU_pos hMb_ge
        have hdiff_eq :
            (∑ a ∈ Finset.Icc (U + 1) (M / b), (χ (a : ZMod D)).re / (a : ℝ)) =
            ((∑ a ∈ Finset.Icc 1 (M / b), (χ (a : ZMod D)).re / (a : ℝ)) - (χ.LFunction 1).re) -
              ((∑ a ∈ Finset.Icc 1 U, (χ (a : ZMod D)).re / (a : ℝ)) -
                (χ.LFunction 1).re) := by
          linarith [hsplit_a]
        rw [hdiff_eq]
        exact (abs_sub _ _).trans ((add_le_add (hb2.trans hb2') hb1).trans_eq (by ring))
      · rw [Finset.Icc_eq_empty hle, Finset.sum_empty, abs_zero]
        positivity
    have hharm_U : (∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ)) ≤ 2 * (1 + Real.log (M : ℝ)) := by
      have hd := (HarmonicStirlingRem.harmonic_defect_bounds hU1).2
      have h1U : (1 : ℝ) / (U : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hU1) hU_pos.le
      linarith [hgam_lt.1, hlogU_le]
    calc |T₂|
        ≤ ∑ b ∈ Finset.Icc 1 U,
            ((1 : ℝ) / (b : ℝ)) * (4 * (D : ℝ) / (U : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hinner_b b hb) (by positivity)
      _ = (∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ)) * (4 * (D : ℝ) * (1 / (U : ℝ))) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (2 * (1 + Real.log (M : ℝ))) * (4 * (D : ℝ) * (2 / Real.sqrt (M : ℝ))) :=
          mul_le_mul hharm_U (mul_le_mul_of_nonneg_left hinvU_le (by positivity))
            (by positivity) (by positivity)
      _ = 16 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by ring
  set P₀ : ℝ := ∑ a ∈ Finset.Icc 1 U, (χ (a : ZMod D)).re / (a : ℝ)
  set P₁ : ℝ := ∑ a ∈ Finset.Icc 1 U, (χ (a : ZMod D)).re * Real.log (a : ℝ) / (a : ℝ)
  set MainU : ℝ := (Real.log (M : ℝ) + Real.eulerMascheroniConstant) * P₀ - P₁
  have hT₁_sub : |T₁ - MainU| ≤ 6 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
    have hrew : T₁ - MainU =
        ∑ a ∈ Finset.Icc 1 U, ((χ (a : ZMod D)).re / (a : ℝ)) *
          ((∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) -
            (Real.log (M : ℝ) - Real.log (a : ℝ) + Real.eulerMascheroniConstant)) := by
      dsimp only [T₁, MainU, P₀, P₁]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hrew]
    have ha_term : ∀ a ∈ Finset.Icc 1 U,
        |((χ (a : ZMod D)).re / (a : ℝ)) *
            ((∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) -
              (Real.log (M : ℝ) - Real.log (a : ℝ) + Real.eulerMascheroniConstant))| ≤
          6 / (M : ℝ) := fun a ha ↦ by
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have haU : a ≤ U := (Finset.mem_Icc.mp ha).2
      have haM : a ≤ M := haU.trans (Nat.sqrt_le_self M)
      set Q : ℕ := M / a
      have hQ1 : 1 ≤ Q := Nat.div_pos haM ha1
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
      have hd := HarmonicStirlingRem.harmonic_defect_bounds hQ1
      have hQ_le_q : (Q : ℝ) ≤ (M : ℝ) / (a : ℝ) :=
        (le_div_iff₀ ha_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M a)
      have hq_le_Q1 : (M : ℝ) / (a : ℝ) ≤ (Q : ℝ) + 1 := by
        rw [div_le_iff₀ ha_pos]
        have hlt : M < a * (Q + 1) := by
          have hmod := Nat.div_add_mod M a
          have hm := Nat.mod_lt M ha1
          change a * Q + M % a = M at hmod
          nlinarith
        have hc : (M : ℝ) ≤ ((a * (Q + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
        push_cast at hc
        linarith
      have hlog_diff : |(Real.log (M : ℝ) - Real.log (a : ℝ)) - Real.log (Q : ℝ)| ≤
          1 / (Q : ℝ) := by
        rw [← Real.log_div hM_pos.ne' ha_pos.ne']
        have hnn : 0 ≤ Real.log ((M : ℝ) / (a : ℝ)) - Real.log (Q : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hQ_pos hQ_le_q)
        rw [abs_of_nonneg hnn, ← Real.log_div (div_pos hM_pos ha_pos).ne' hQ_pos.ne']
        have hlo := Real.log_le_sub_one_of_pos (div_pos (div_pos hM_pos ha_pos) hQ_pos)
        have hbound : ((M : ℝ) / (a : ℝ)) / (Q : ℝ) - 1 ≤ 1 / (Q : ℝ) := by
          have hfr : ((M : ℝ) / (a : ℝ)) / (Q : ℝ) - 1 =
              ((M : ℝ) / (a : ℝ) - (Q : ℝ)) / (Q : ℝ) := by field_simp [hQ_pos.ne']
          rw [hfr]
          exact div_le_div_of_nonneg_right (by linarith) hQ_pos.le
        linarith
      have hH_diff : |(∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ)) -
          (Real.log (M : ℝ) - Real.log (a : ℝ) + Real.eulerMascheroniConstant)| ≤
          2 / (Q : ℝ) := by
        have h1 : (∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ)) -
            (Real.log (M : ℝ) - Real.log (a : ℝ) + Real.eulerMascheroniConstant) =
            ((∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ)) -
              Real.log (Q : ℝ) - Real.eulerMascheroniConstant) -
            ((Real.log (M : ℝ) - Real.log (a : ℝ)) - Real.log (Q : ℝ)) := by ring
        rw [h1]
        have h2 : |(∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ)) -
            Real.log (Q : ℝ) - Real.eulerMascheroniConstant| ≤ 1 / (Q : ℝ) :=
          abs_le.mpr ⟨by linarith [hd.1, show (0 : ℝ) ≤ 1 / (Q : ℝ) by positivity], hd.2⟩
        exact (abs_sub _ _).trans ((add_le_add h2 hlog_diff).trans_eq (by ring))
      have haQ_ge : M ≤ 3 * (a * Q) := by
        by_cases h2a : 2 * a ≤ M
        · have hmod := Nat.div_add_mod M a
          have hlt := Nat.mod_lt M ha1
          change a * Q + M % a = M at hmod
          omega
        · have hU_sq : U * U ≤ M := Nat.sqrt_le M
          have ha_sq : a * a ≤ M := (Nat.mul_le_mul haU haU).trans hU_sq
          have haQ1 : 1 ≤ a * Q := Nat.mul_pos ha1 hQ1
          nlinarith
      have h2_aQ : (1 / (a : ℝ)) * (2 / (Q : ℝ)) ≤ 6 / (M : ℝ) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (mul_pos ha_pos hQ_pos) hM_pos]
        have hc : (M : ℝ) ≤ ((3 * (a * Q) : ℕ) : ℝ) := Nat.cast_le.mpr haQ_ge
        push_cast at hc
        linarith
      have hχ_le : |(χ (a : ZMod D)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
      rw [abs_mul, abs_div, abs_of_pos ha_pos]
      calc |(χ (a : ZMod D)).re| / (a : ℝ) * _
          ≤ (1 / (a : ℝ)) * (2 / (Q : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hχ_le ha_pos.le) hH_diff
              (abs_nonneg _) (by positivity)
        _ ≤ 6 / (M : ℝ) := h2_aQ
    calc |∑ a ∈ Finset.Icc 1 U, _|
        ≤ ∑ _a ∈ Finset.Icc 1 U, 6 / (M : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ha_term)
      _ = (U : ℝ) * (6 / (M : ℝ)) := by simp [Nat.card_Icc, show U + 1 - 1 = U by omega]
      _ ≤ Real.sqrt (M : ℝ) * (6 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hU_le (by positivity)
      _ = 6 / Real.sqrt (M : ℝ) := by
          have hs_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
          rw [eq_div_iff hs_ne, show Real.sqrt (M : ℝ) * (6 / (M : ℝ)) * Real.sqrt (M : ℝ) =
            (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * (6 / (M : ℝ)) by ring,
            Real.mul_self_sqrt hM_pos.le, mul_div_cancel₀ _ hM_pos.ne']
      _ ≤ 6 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          nlinarith [hD1, hlogM_nn]
  have hMain_sub :
      |MainU - ((χ.LFunction 1).re * (Real.log (M : ℝ) + Real.eulerMascheroniConstant) +
          (deriv χ.LFunction 1).re)| ≤
        38 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
    have hp0 : |P₀ - (χ.LFunction 1).re| ≤ 2 * (D : ℝ) / (U : ℝ) := by
      have h1 := norm_LFunction_one_sub_partial_le hχ hU1
      have hre : (χ.LFunction 1).re - P₀ =
          (χ.LFunction 1 - ∑ a ∈ Finset.Icc 1 U, χ a / (a : ℂ)).re := by
        dsimp only [P₀]
        rw [Complex.sub_re, Complex.re_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ ↦ (complex_div_nat_re (χ a) a).symm
      rw [abs_sub_comm, hre]
      exact (Complex.abs_re_le_norm _).trans h1
    have hp1 : |(deriv χ.LFunction 1).re + P₁| ≤
        16 * (D : ℝ) * (1 + Real.log (M : ℝ)) / (U : ℝ) := by
      have h1 := norm_deriv_LFunction_one_add_partial_le hχ hU1
      have hre : (deriv χ.LFunction 1).re + P₁ =
          (deriv χ.LFunction 1 +
            ∑ a ∈ Finset.Icc 1 U, χ a * (Real.log (a : ℝ) : ℂ) / (a : ℂ)).re := by
        dsimp only [P₁]
        rw [Complex.add_re, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [complex_div_nat_re (χ a * (Real.log (a : ℝ) : ℂ)) a]
        congr 1
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre]
      exact ((Complex.abs_re_le_norm _).trans h1).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hlogU_le]) (by positivity)) hU_pos.le)
    have hsplit_m :
        MainU - ((χ.LFunction 1).re * (Real.log (M : ℝ) + Real.eulerMascheroniConstant) +
          (deriv χ.LFunction 1).re) =
        (Real.log (M : ℝ) + Real.eulerMascheroniConstant) * (P₀ - (χ.LFunction 1).re) -
          ((deriv χ.LFunction 1).re + P₁) := by
      dsimp only [MainU]; ring
    rw [hsplit_m]
    have hlg_pos : 0 ≤ Real.log (M : ℝ) + Real.eulerMascheroniConstant := by
      linarith [hlogM_nn, hgam_lt.2]
    have hlg_le : Real.log (M : ℝ) + Real.eulerMascheroniConstant ≤ 1 + Real.log (M : ℝ) := by
      linarith [hgam_lt.1]
    have ht0 :
        |(Real.log (M : ℝ) + Real.eulerMascheroniConstant) * (P₀ - (χ.LFunction 1).re)| ≤
          4 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
      rw [abs_mul, abs_of_nonneg hlg_pos]
      calc (Real.log (M : ℝ) + Real.eulerMascheroniConstant) * |P₀ - (χ.LFunction 1).re|
          ≤ (1 + Real.log (M : ℝ)) * (2 * (D : ℝ) * (1 / (U : ℝ))) :=
            mul_le_mul hlg_le (hp0.trans_eq (by ring)) (abs_nonneg _) (by positivity)
        _ ≤ (1 + Real.log (M : ℝ)) * (2 * (D : ℝ) * (2 / Real.sqrt (M : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinvU_le (by positivity)) (by positivity)
        _ = 4 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by ring
    have ht1 : |(deriv χ.LFunction 1).re + P₁| ≤
        32 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
      calc |(deriv χ.LFunction 1).re + P₁|
          ≤ (16 * (D : ℝ) * (1 + Real.log (M : ℝ))) * (1 / (U : ℝ)) :=
            hp1.trans_eq (by ring)
        _ ≤ (16 * (D : ℝ) * (1 + Real.log (M : ℝ))) * (2 / Real.sqrt (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hinvU_le (by positivity)
        _ = 32 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by ring
    have h36_le : 36 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) ≤
        38 * (D : ℝ) * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [hD1, hlogM_nn]) (Real.sqrt_nonneg _)
    exact ((abs_sub _ _).trans ((add_le_add ht0 ht1).trans_eq (by ring))).trans h36_le
  rw [hsplit_hyp, show T₁ + T₂ -
      ((χ.LFunction 1).re * (Real.log (M : ℝ) + Real.eulerMascheroniConstant) +
        (deriv χ.LFunction 1).re) =
    (T₁ - MainU) +
      (MainU - ((χ.LFunction 1).re * (Real.log (M : ℝ) + Real.eulerMascheroniConstant) +
        (deriv χ.LFunction 1).re)) + T₂ by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hT₁_sub hMain_sub) hT₂_le).trans_eq (by ring))

/-- **Sharp Log-Free Reciprocal-Weighted Hyperbola Asymptotic**: for every fundamental negative
discriminant `-D` and `1 ≤ M`,
`|∑_{n=1}^M normRepCount(n)/n - (L₁ (log M + γ) + Re L'(1, χ_{-D}))| ≤ 24 * D / √M`. -/
theorem normRepCount_div_sum_bound (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {M : ℕ} (hM : 1 ≤ M) :
    let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    |(∑ n ∈ Finset.Icc 1 M, normRepCount D hD n / (n : ℝ)) -
        (((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re *
            (Real.log (M : ℝ) + Real.eulerMascheroniConstant) +
          (deriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re)| ≤
      24 * (D : ℝ) / Real.sqrt (M : ℝ) := by
  intro _inst
  set χ := _root_.UnitaryShimura.quadChar D hD
  have hχ := _root_.UnitaryShimura.quadChar_ne_one D hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr (NeZero.pos D)
  obtain ⟨_, htail⟩ := normRepAbelTerm_summable_and_tail_le D hD
  set C_Δ : ℝ := ∑' k : ℕ, normRepAbelTerm D hD k
  have hL1_le : |(χ.LFunction 1).re| ≤ 3 * (D : ℝ) := by
    have h1 := norm_LFunction_one_sub_partial_le hχ (U := 1) le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, map_one] at h1
    have htri : ‖χ.LFunction 1‖ ≤ ‖χ.LFunction 1 - 1‖ + ‖(1 : ℂ)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (χ.LFunction 1 - 1) 1
    rw [norm_one] at htri
    exact (Complex.abs_re_le_norm _).trans (by linarith)
  have habel_C : ∀ {N : ℕ}, 1 ≤ N →
      |(∑ n ∈ Finset.Icc 1 N, normRepCount D hD n / (n : ℝ)) -
          ((χ.LFunction 1).re * (Real.log (N : ℝ) + Real.eulerMascheroniConstant) + C_Δ)| ≤
        24 * (D : ℝ) / Real.sqrt (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hid := sum_normRepCount_div_abel_eq D hD hN
    have hdN := normRepCount_sum_hyperbola_bound D hD N
    have hdelN : |normRepDelta D hD N / (N : ℝ)| ≤ 7 * (D : ℝ) / Real.sqrt (N : ℝ) := by
      rw [abs_div, abs_of_pos hN_pos]
      calc |normRepDelta D hD N| / (N : ℝ)
          ≤ (7 * (D : ℝ) * Real.sqrt (N : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hdN hN_pos.le
        _ = 7 * (D : ℝ) / Real.sqrt (N : ℝ) := by
            rw [div_eq_div_iff hN_pos.ne' hsN_pos.ne',
              show 7 * (D : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) =
                7 * (D : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) by ring,
              Real.mul_self_sqrt hN_pos.le]
    have htN := htail hN
    have hharm := HarmonicStirlingRem.harmonic_defect_bounds hN
    have hharm_abs : |(∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) -
        (Real.log (N : ℝ) + Real.eulerMascheroniConstant)| ≤ 1 / Real.sqrt (N : ℝ) := by
      have h1N : 1 / (N : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by
        rw [one_div, one_div]
        refine inv_anti₀ hsN_pos ?_
        have h1_le_s : 1 ≤ Real.sqrt (N : ℝ) := by
          simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hN)
        calc Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) * 1 := (mul_one _).symm
          _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              mul_le_mul_of_nonneg_left h1_le_s hsN_pos.le
          _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have heq_h : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) -
          (Real.log (N : ℝ) + Real.eulerMascheroniConstant) =
          (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) -
            Real.log (N : ℝ) - Real.eulerMascheroniConstant := by ring
      rw [heq_h, abs_of_nonneg hharm.1]
      exact hharm.2.trans h1N
    have hL_harm : |(χ.LFunction 1).re *
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) -
          (Real.log (N : ℝ) + Real.eulerMascheroniConstant))| ≤
        3 * (D : ℝ) / Real.sqrt (N : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hL1_le hharm_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcomb : (∑ n ∈ Finset.Icc 1 N, normRepCount D hD n / (n : ℝ)) -
        ((χ.LFunction 1).re * (Real.log (N : ℝ) + Real.eulerMascheroniConstant) + C_Δ) =
        normRepDelta D hD N / (N : ℝ) +
          ((∑ k ∈ Finset.range (N - 1), normRepAbelTerm D hD k) - C_Δ) +
          (χ.LFunction 1).re *
            ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) -
              (Real.log (N : ℝ) + Real.eulerMascheroniConstant)) := by
      linarith [hid]
    rw [hcomb]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hdelN htN) hL_harm).trans_eq (by ring))
  have hC_eq : C_Δ = (deriv χ.LFunction 1).re := by
    by_contra hne
    set δ : ℝ := |C_Δ - (deriv χ.LFunction 1).re|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    set K : ℕ := Nat.ceil (421 * (D : ℝ) / δ) + 1
    have hK1 : 1 ≤ K := by omega
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hK_gt : 420 * (D : ℝ) / δ < (K : ℝ) := by
      have hceil : 421 * (D : ℝ) / δ ≤ (Nat.ceil (421 * (D : ℝ) / δ) : ℝ) :=
        Nat.le_ceil _
      have hc : (K : ℝ) = (Nat.ceil (421 * (D : ℝ) / δ) : ℝ) + 1 := by
        dsimp only [K]; push_cast; rfl
      have hpos : 0 < (D : ℝ) / δ := div_pos (by positivity) hδ_pos
      have h420 : 420 * (D : ℝ) / δ < 421 * (D : ℝ) / δ := by
        rw [mul_div_assoc, mul_div_assoc]
        linarith [hpos]
      linarith
    set N : ℕ := K ^ 4
    have hN1 : 1 ≤ N := Nat.one_le_pow 4 K hK1
    have hb1 := habel_C hN1
    have hb2 := direct_hyperbola_div_log_bound D hD hN1
    have htri : δ ≤
        24 * (D : ℝ) / Real.sqrt (N : ℝ) +
          60 * (D : ℝ) * (1 + Real.log (N : ℝ)) / Real.sqrt (N : ℝ) := by
      have heq_d : C_Δ - (deriv χ.LFunction 1).re =
          ((∑ n ∈ Finset.Icc 1 N, normRepCount D hD n / (n : ℝ)) -
            ((χ.LFunction 1).re * (Real.log (N : ℝ) + Real.eulerMascheroniConstant) +
              (deriv χ.LFunction 1).re)) -
          ((∑ n ∈ Finset.Icc 1 N, normRepCount D hD n / (n : ℝ)) -
            ((χ.LFunction 1).re *
              (Real.log (N : ℝ) + Real.eulerMascheroniConstant) + C_Δ)) := by
        ring
      dsimp only [δ]
      rw [heq_d]
      exact (abs_sub _ _).trans ((add_le_add hb2 hb1).trans_eq (add_comm _ _))
    have hsqrtN : Real.sqrt (N : ℝ) = (K : ℝ) ^ 2 := by
      have hN_cast : (N : ℝ) = ((K : ℝ) ^ 2) ^ 2 := by
        dsimp only [N]; push_cast; ring
      rw [hN_cast, Real.sqrt_sq (by positivity)]
    have hlogN : 1 + Real.log (N : ℝ) ≤ 5 * (K : ℝ) := by
      have hN_cast : (N : ℝ) = (K : ℝ) ^ 4 := by dsimp only [N]; push_cast; rfl
      rw [hN_cast, Real.log_pow, Nat.cast_ofNat]
      have hlogK := Real.log_le_sub_one_of_pos hK_pos
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
      linarith
    have hrhs_le :
        24 * (D : ℝ) / Real.sqrt (N : ℝ) +
          60 * (D : ℝ) * (1 + Real.log (N : ℝ)) / Real.sqrt (N : ℝ) ≤
        420 * (D : ℝ) / (K : ℝ) := by
      rw [hsqrtN]
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
      have h1 : 24 * (D : ℝ) + 60 * (D : ℝ) * (1 + Real.log (N : ℝ)) ≤
          420 * (D : ℝ) * (K : ℝ) := by nlinarith [hD1, hlogN, hK_ge1]
      calc 24 * (D : ℝ) / (K : ℝ) ^ 2 +
              60 * (D : ℝ) * (1 + Real.log (N : ℝ)) / (K : ℝ) ^ 2
          = (24 * (D : ℝ) + 60 * (D : ℝ) * (1 + Real.log (N : ℝ))) / (K : ℝ) ^ 2 :=
            (add_div _ _ _).symm
        _ ≤ (420 * (D : ℝ) * (K : ℝ)) / (K : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = 420 * (D : ℝ) / (K : ℝ) := by field_simp [hK_pos.ne']
    have hlt_δ : 420 * (D : ℝ) / (K : ℝ) < δ :=
      (div_lt_iff₀ hK_pos).mpr (by have hm := (div_lt_iff₀ hδ_pos).mp hK_gt; linarith)
    linarith
  rw [← hC_eq]
  exact habel_C hM

/-! ### 2. Class-Number Lower Bound on `L(1, χ_{-D})` and Tower Discriminant Level Dominance -/

private lemma inv_quadChar_LFunction_one_le (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re)⁻¹ ≤ 2 * Real.sqrt (D : ℝ) := by
  intro _inst
  have _ : NeZero (-(D : ℤ)).natAbs := hD.neZero_natAbs
  have hlo := TauCeti.Multiquadratic.two_mul_log_goldenRatio_div_sqrt_le_LFunction_one_re hD
    (by omega : -(D : ℤ) ≠ 1)
  have haux : ∀ (m : ℕ) [NeZero m] (hm : m = D) (χ : DirichletCharacter ℂ m),
      (DirichletCharacter.changeLevel (dvd_of_eq hm) χ).LFunction 1 = χ.LFunction 1 := by
    rintro m _ rfl χ; rw [DirichletCharacter.changeLevel_self]
  have heq_L : (_root_.UnitaryShimura.quadChar D hD).LFunction 1 =
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(D : ℤ)) hD).LFunction 1 := by
    rw [_root_.UnitaryShimura.quadChar_def, haux _ (by simp)]
  rw [← heq_L] at hlo
  have habs_D : |((-(D : ℤ) : ℤ) : ℝ)| = (D : ℝ) := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg D)]
  rw [habs_D] at hlo
  have hphi_gt : Real.sqrt 2 < Real.goldenRatio := by
    have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt 2 < (3 : ℝ) / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold Real.goldenRatio
    linarith
  have h2log_phi : (1 : ℝ) / 2 ≤ 2 * Real.log Real.goldenRatio := by
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hlog_sq : Real.log 2 ≤ 2 * Real.log Real.goldenRatio := by
      have hsq : (2 : ℝ) ≤ Real.goldenRatio ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hphi_gt.le 2
        rwa [Real.sq_sqrt (by norm_num)] at h1
      have hl := Real.log_le_log (by norm_num) hsq
      rw [Real.log_pow, Nat.cast_ofNat] at hl
      exact hl
    linarith
  have hsD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))
  have hhalf_le : ((1 : ℝ) / 2) / Real.sqrt (D : ℝ) ≤
      ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re :=
    (div_le_div_of_nonneg_right h2log_phi hsD_pos.le).trans hlo
  have hpos_half : 0 < ((1 : ℝ) / 2) / Real.sqrt (D : ℝ) := by positivity
  calc (((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re)⁻¹
      ≤ (((1 : ℝ) / 2) / Real.sqrt (D : ℝ))⁻¹ := inv_anti₀ hpos_half hhalf_le
    _ = 2 * Real.sqrt (D : ℝ) := by field_simp [hsD_pos.ne']

private lemma discr_pow_le_level_sq.{u}
    {K E : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {N_lvl : ℕ} (hN_lvl : 1 ≤ N_lvl) (hdisc_dvd : (NumberField.discr E).natAbs ∣ N_lvl) :
    (D : ℝ) * Real.sqrt (D : ℝ) ≤ (N_lvl : ℝ) ^ 2 := by
  let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hD_dvd_E : D ∣ (NumberField.discr E).natAbs := by
    let K_im : IntermediateField ℚ E := ιK.fieldRange
    have heq_alg : (K_im : Type u) ≃ₐ[ℚ] K := (AlgEquiv.ofInjectiveField ιK).symm
    let _ : NumberField K_im := NumberField.of_intermediateField K_im
    have hdiscr_im : NumberField.discr K_im = -(D : ℤ) :=
      (NumberField.discr_eq_discr_of_algEquiv K_im heq_alg).trans hdiscr
    let B : Type u := K_im
    let _ : Field B := inferInstanceAs (Field K_im)
    let _ : NumberField B := inferInstanceAs (NumberField K_im)
    let _ : Algebra B E := RingHom.toAlgebra K_im.val.toRingHom
    have _ : IsScalarTower ℚ B E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : FiniteDimensional B E := Module.Finite.of_restrictScalars_finite ℚ B E
    have htower :=
      NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow B (𝓞 B) E (𝓞 E)
    have habs_B : (NumberField.discr B).natAbs = D := by
      change (NumberField.discr K_im).natAbs = D
      rw [hdiscr_im, Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs_B] at htower
    rw [htower]
    exact dvd_mul_of_dvd_right (dvd_pow_self D (Module.finrank_pos (R := B) (M := E)).ne') _
  have hD_le_N : (D : ℝ) ≤ (N_lvl : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd hN_lvl (hD_dvd_E.trans hdisc_dvd))
  have hsD_le_D : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr (NeZero.pos D)
    have hs1 : 1 ≤ Real.sqrt (D : ℝ) := by simpa using Real.sqrt_le_sqrt hD1
    calc Real.sqrt (D : ℝ) = Real.sqrt (D : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) :=
          mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
      _ = (D : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D)
  calc (D : ℝ) * Real.sqrt (D : ℝ)
      ≤ (D : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_left hsD_le_D (Nat.cast_nonneg D)
    _ = (D : ℝ) ^ 2 := (sq (D : ℝ)).symm
    _ ≤ (N_lvl : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le_N 2

/-! ### 3. Incoherent Eisenstein–Stirling Polydisc Matching
(`abs_normRepCycleSum_div_sub_stirling_le`) -/

private lemma normRep_case_le
    {D R_ten K_ord ν_val N_lvl : ℕ} (hR : 1 ≤ R_ten) (hK1 : 1 ≤ K_ord) (hν1 : 1 ≤ ν_val)
    (hle_K : ν_val ≤ K_ord) (hN_lvl : 1 ≤ N_lvl)
    (hD_N2 : (D : ℝ) * Real.sqrt (D : ℝ) ≤ (N_lvl : ℝ) ^ 2)
    {S_arch L₁ Λ₁ γ sumDiv sumCnt : ℝ} (hS1 : 1 ≤ S_arch) (hgam : 0 < γ ∧ γ < 1)
    (hL1_pos : 0 < L₁) (hL1_inv_le : L₁⁻¹ ≤ 2 * Real.sqrt (D : ℝ))
    (hE₁_bd : |sumDiv - (L₁ * (Real.log ((K_ord / ν_val : ℕ) : ℝ) + γ) + L₁ * Λ₁)| ≤
      24 * (D : ℝ) / Real.sqrt ((K_ord / ν_val : ℕ) : ℝ))
    (hE₀_bd : |sumCnt - ((K_ord / ν_val : ℕ) : ℝ) * L₁| ≤
      7 * (D : ℝ) * Real.sqrt ((K_ord / ν_val : ℕ) : ℝ)) :
    |(L₁⁻¹ / (R_ten : ℝ)) * ((K_ord : ℝ) * sumDiv - (1 + 2 * γ) * (ν_val : ℝ) * sumCnt) -
      ((K_ord : ℝ) / (R_ten : ℝ)) *
        (Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - 1 - γ + Λ₁)| ≤
      160 * ((N_lvl : ℝ) ^ 2 * S_arch) *
        (Real.sqrt ((K_ord : ℝ) * (ν_val : ℝ)) / (R_ten : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hK_pos : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr hK1
  have hν_pos_r : (0 : ℝ) < (ν_val : ℝ) := Nat.cast_pos.mpr hν1
  have hN1_r : (1 : ℝ) ≤ (N_lvl : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hN_lvl)
  set M : ℕ := K_ord / ν_val
  change |sumDiv - (L₁ * (Real.log (M : ℝ) + γ) + L₁ * Λ₁)| ≤
    24 * (D : ℝ) / Real.sqrt (M : ℝ) at hE₁_bd
  change |sumCnt - (M : ℝ) * L₁| ≤ 7 * (D : ℝ) * Real.sqrt (M : ℝ) at hE₀_bd
  have hM1 : 1 ≤ M := Nat.div_pos hle_K hν1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hM_le_q : (M : ℝ) ≤ (K_ord : ℝ) / (ν_val : ℝ) :=
    (le_div_iff₀ hν_pos_r).mpr (by exact_mod_cast Nat.div_mul_le_self K_ord ν_val)
  have hq_le_M1 : (K_ord : ℝ) / (ν_val : ℝ) ≤ (M : ℝ) + 1 := by
    rw [div_le_iff₀ hν_pos_r]
    have hlt : K_ord < (M + 1) * ν_val := calc
      K_ord = ν_val * M + K_ord % ν_val := (Nat.div_add_mod K_ord ν_val).symm
      _ < ν_val * M + ν_val := Nat.add_lt_add_left (Nat.mod_lt K_ord hν1) _
      _ = (M + 1) * ν_val := by ring
    have hc : (K_ord : ℝ) ≤ (((M + 1) * ν_val : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
    push_cast at hc; linarith
  have hq_le_2M : (K_ord : ℝ) / (ν_val : ℝ) ≤ 2 * (M : ℝ) := by
    have hM1_r : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1; linarith
  generalize hrad_eq : Real.sqrt ((K_ord : ℝ) * (ν_val : ℝ)) = rad
  have hrad_nn : 0 ≤ rad := by rw [← hrad_eq]; exact Real.sqrt_nonneg _
  have hK_div_sM : (K_ord : ℝ) / Real.sqrt (M : ℝ) ≤ 2 * rad := by
    rw [← hrad_eq, div_le_iff₀ hsM_pos]
    have hsq : (K_ord : ℝ) ^ 2 ≤
        (2 * Real.sqrt ((K_ord : ℝ) * (ν_val : ℝ)) * Real.sqrt (M : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hM_pos.le]
      have hm := (div_le_iff₀ hν_pos_r).mp hq_le_2M
      calc (K_ord : ℝ) ^ 2 = (K_ord : ℝ) * (K_ord : ℝ) := sq _
        _ ≤ (K_ord : ℝ) * (2 * (M : ℝ) * (ν_val : ℝ)) :=
            mul_le_mul_of_nonneg_left hm hK_pos.le
        _ = 2 * ((K_ord : ℝ) * (ν_val : ℝ) * (M : ℝ)) := by ring
        _ ≤ 2 ^ 2 * ((K_ord : ℝ) * (ν_val : ℝ)) * (M : ℝ) := by
            have hnn : 0 ≤ (K_ord : ℝ) * (ν_val : ℝ) * (M : ℝ) := by positivity
            linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_pos hK_pos, abs_of_nonneg (by positivity)] at habs
  have hν_sM : (ν_val : ℝ) * Real.sqrt (M : ℝ) ≤ rad := by
    rw [← hrad_eq]
    have hsq : ((ν_val : ℝ) * Real.sqrt (M : ℝ)) ^ 2 ≤ (K_ord : ℝ) * (ν_val : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]
      have hm := (le_div_iff₀ hν_pos_r).mp hM_le_q
      calc (ν_val : ℝ) ^ 2 * (M : ℝ) = ((M : ℝ) * (ν_val : ℝ)) * (ν_val : ℝ) := by ring
        _ ≤ (K_ord : ℝ) * (ν_val : ℝ) := mul_le_mul_of_nonneg_right hm hν_pos_r.le
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (ν_val : ℝ) * Real.sqrt (M : ℝ))]
    exact Real.sqrt_le_sqrt hsq
  have hν_le_sqrt : (ν_val : ℝ) ≤ rad := by
    rw [← hrad_eq]
    conv_lhs => rw [← Real.sqrt_sq hν_pos_r.le]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_K) hν_pos_r.le
  have hlog_qM : (K_ord : ℝ) * |Real.log (M : ℝ) - Real.log ((K_ord : ℝ) / (ν_val : ℝ))| ≤
      2 * rad := by
    have hnn : 0 ≤ Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - Real.log (M : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hM_pos hM_le_q)
    rw [abs_sub_comm, abs_of_nonneg hnn, ← Real.log_div (div_pos hK_pos hν_pos_r).ne' hM_pos.ne']
    have hlo := Real.log_le_sub_one_of_pos (div_pos (div_pos hK_pos hν_pos_r) hM_pos)
    have h1M : ((K_ord : ℝ) / (ν_val : ℝ)) / (M : ℝ) - 1 ≤ 1 / Real.sqrt (M : ℝ) := by
      have hfr : ((K_ord : ℝ) / (ν_val : ℝ)) / (M : ℝ) - 1 =
          ((K_ord : ℝ) / (ν_val : ℝ) - (M : ℝ)) / (M : ℝ) := by field_simp [hM_pos.ne']
      rw [hfr]
      have h1 : ((K_ord : ℝ) / (ν_val : ℝ) - (M : ℝ)) / (M : ℝ) ≤ 1 / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hM_pos.le
      have hs1 : 1 ≤ Real.sqrt (M : ℝ) := by
        simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hM1)
      have hs_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) := calc
        Real.sqrt (M : ℝ) = Real.sqrt (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
            mul_le_mul_of_nonneg_left hs1 hsM_pos.le
        _ = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      exact h1.trans (by rw [one_div, one_div]; exact inv_anti₀ hsM_pos hs_le)
    calc (K_ord : ℝ) * Real.log (((K_ord : ℝ) / (ν_val : ℝ)) / (M : ℝ))
        ≤ (K_ord : ℝ) * (1 / Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (hlo.trans h1M) hK_pos.le
      _ = (K_ord : ℝ) / Real.sqrt (M : ℝ) := by ring
      _ ≤ 2 * rad := hK_div_sM
  generalize hE1_eq : sumDiv - (L₁ * (Real.log (M : ℝ) + γ) + L₁ * Λ₁) = E₁ at hE₁_bd
  generalize hE0_eq : sumCnt - (M : ℝ) * L₁ = E₀ at hE₀_bd
  generalize hS_col_eq : (N_lvl : ℝ) ^ 2 * S_arch = S_col
  have hS_col_ge1 : 1 ≤ S_col := by
    rw [← hS_col_eq]; simpa using mul_le_mul hN1_r hS1 zero_le_one (le_trans zero_le_one hN1_r)
  have hsc : (N_lvl : ℝ) ^ 2 ≤ S_col := by
    rw [← hS_col_eq]; exact le_mul_of_one_le_right (by positivity) hS1
  have hrad_sc : rad ≤ S_col * rad := by simpa using mul_le_mul_of_nonneg_right hS_col_ge1 hrad_nn
  have hterm1 : |L₁⁻¹ * (K_ord : ℝ) * E₁| ≤ 96 * S_col * rad := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hL1_pos), abs_of_pos hK_pos]
    calc L₁⁻¹ * (K_ord : ℝ) * |E₁|
        ≤ (2 * Real.sqrt (D : ℝ)) * (K_ord : ℝ) * (24 * (D : ℝ) / Real.sqrt (M : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hL1_inv_le hK_pos.le) hE₁_bd
            (abs_nonneg _) (by positivity)
      _ = 48 * ((D : ℝ) * Real.sqrt (D : ℝ)) * ((K_ord : ℝ) / Real.sqrt (M : ℝ)) := by ring
      _ ≤ 48 * ((N_lvl : ℝ) ^ 2) * (2 * rad) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_N2 (by norm_num)) hK_div_sM
            (by positivity) (by positivity)
      _ = 96 * ((N_lvl : ℝ) ^ 2) * rad := by ring
      _ ≤ 96 * S_col * rad :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (by norm_num)) hrad_nn
  have hterm2 : |L₁⁻¹ * (1 + 2 * γ) * (ν_val : ℝ) * E₀| ≤ 42 * S_col * rad := by
    have h12g : 0 ≤ 1 + 2 * γ ∧ 1 + 2 * γ ≤ 3 := ⟨by linarith [hgam.1], by linarith [hgam.2]⟩
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hL1_pos),
      abs_of_nonneg h12g.1, abs_of_pos hν_pos_r]
    calc L₁⁻¹ * (1 + 2 * γ) * (ν_val : ℝ) * |E₀|
        ≤ (2 * Real.sqrt (D : ℝ)) * 3 * (ν_val : ℝ) * (7 * (D : ℝ) * Real.sqrt (M : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul hL1_inv_le h12g.2 h12g.1 (by positivity)) hν_pos_r.le)
            hE₀_bd (abs_nonneg _) (by positivity)
      _ = 42 * ((D : ℝ) * Real.sqrt (D : ℝ)) * ((ν_val : ℝ) * Real.sqrt (M : ℝ)) := by ring
      _ ≤ 42 * ((N_lvl : ℝ) ^ 2) * rad :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_N2 (by norm_num)) hν_sM
            (by positivity) (by positivity)
      _ ≤ 42 * S_col * rad :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (by norm_num)) hrad_nn
  have hterm3 : |(K_ord : ℝ) * (Real.log (M : ℝ) - Real.log ((K_ord : ℝ) / (ν_val : ℝ)))| ≤
      2 * S_col * rad := by
    rw [abs_mul, abs_of_pos hK_pos]; linarith [hlog_qM, hrad_sc]
  have hterm4 : |(1 + 2 * γ) * ((K_ord : ℝ) - (M : ℝ) * (ν_val : ℝ))| ≤ 3 * S_col * rad := by
    have hrem_nn : 0 ≤ (K_ord : ℝ) - (M : ℝ) * (ν_val : ℝ) :=
      sub_nonneg.mpr ((le_div_iff₀ hν_pos_r).mp hM_le_q)
    have hrem_le : (K_ord : ℝ) - (M : ℝ) * (ν_val : ℝ) ≤ (ν_val : ℝ) := by
      have hm := (div_le_iff₀ hν_pos_r).mp hq_le_M1; linarith
    rw [abs_mul, abs_of_nonneg (by linarith [hgam.1]), abs_of_nonneg hrem_nn]
    have h1 := mul_le_mul (by linarith [hgam.2] : 1 + 2 * γ ≤ 3) hrem_le hrem_nn (by norm_num)
    linarith [h1, hν_le_sqrt, hrad_sc]
  set diff_v : ℝ :=
    (L₁⁻¹ / (R_ten : ℝ)) * ((K_ord : ℝ) * sumDiv - (1 + 2 * γ) * (ν_val : ℝ) * sumCnt) -
      ((K_ord : ℝ) / (R_ten : ℝ)) * (Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - 1 - γ + Λ₁)
  have hdecomp_diff : diff_v * (R_ten : ℝ) =
      L₁⁻¹ * (K_ord : ℝ) * E₁ - L₁⁻¹ * (1 + 2 * γ) * (ν_val : ℝ) * E₀ +
        (K_ord : ℝ) * (Real.log (M : ℝ) - Real.log ((K_ord : ℝ) / (ν_val : ℝ))) +
        (1 + 2 * γ) * ((K_ord : ℝ) - (M : ℝ) * (ν_val : ℝ)) := by
    have hE1_rep : sumDiv = E₁ + L₁ * (Real.log (M : ℝ) + γ) + L₁ * Λ₁ := by linarith [hE1_eq]
    have hE0_rep : sumCnt = E₀ + (M : ℝ) * L₁ := by linarith [hE0_eq]
    dsimp only [diff_v]; rw [hE1_rep, hE0_rep]; field_simp [hR_pos.ne', hL1_pos.ne']; ring
  rw [← mul_div_assoc, le_div_iff₀ hR_pos,
    show |diff_v| * (R_ten : ℝ) = |diff_v * (R_ten : ℝ)| by rw [abs_mul, abs_of_pos hR_pos],
    hdecomp_diff]
  calc |L₁⁻¹ * (K_ord : ℝ) * E₁ - L₁⁻¹ * (1 + 2 * γ) * (ν_val : ℝ) * E₀ +
          (K_ord : ℝ) * (Real.log (M : ℝ) - Real.log ((K_ord : ℝ) / (ν_val : ℝ))) +
          (1 + 2 * γ) * ((K_ord : ℝ) - (M : ℝ) * (ν_val : ℝ))|
      ≤ |L₁⁻¹ * (K_ord : ℝ) * E₁| + |L₁⁻¹ * (1 + 2 * γ) * (ν_val : ℝ) * E₀| +
          |(K_ord : ℝ) * (Real.log (M : ℝ) - Real.log ((K_ord : ℝ) / (ν_val : ℝ)))| +
          |(1 + 2 * γ) * ((K_ord : ℝ) - (M : ℝ) * (ν_val : ℝ))| :=
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl)
    _ ≤ 96 * S_col * rad + 42 * S_col * rad + 2 * S_col * rad + 3 * S_col * rad :=
        add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
    _ = 143 * (S_col * rad) := by ring
    _ ≤ 160 * (S_col * rad) :=
        mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (le_trans zero_le_one hS_col_ge1) hrad_nn)
    _ = 160 * S_col * rad := by ring

private lemma normRep_case_gt
    {R_ten K_ord ν_val N_lvl : ℕ} (hR : 1 ≤ R_ten) (hK1 : 1 ≤ K_ord) (hν1 : 1 ≤ ν_val)
    (hgt_K : K_ord < ν_val) (hN_lvl : 1 ≤ N_lvl)
    {S_arch Λ₁ γ : ℝ} (hS1 : 1 ≤ S_arch) (hgam : 0 < γ ∧ γ < 1) (hΛ : |Λ₁| ≤ S_arch) :
    |(0 : ℝ) - ((K_ord : ℝ) / (R_ten : ℝ)) *
        (Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - 1 - γ + Λ₁)| ≤
      160 * ((N_lvl : ℝ) ^ 2 * S_arch) *
        (Real.sqrt ((K_ord : ℝ) * (ν_val : ℝ)) / (R_ten : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hK_pos : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr hK1
  have hν_pos_r : (0 : ℝ) < (ν_val : ℝ) := Nat.cast_pos.mpr hν1
  have hgt_r : (K_ord : ℝ) < (ν_val : ℝ) := Nat.cast_lt.mpr hgt_K
  have hN1_r : (1 : ℝ) ≤ (N_lvl : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hN_lvl)
  generalize hrad_eq : Real.sqrt ((K_ord : ℝ) * (ν_val : ℝ)) = rad
  have hrad_nn : 0 ≤ rad := by rw [← hrad_eq]; exact Real.sqrt_nonneg _
  generalize hS_col_eq : (N_lvl : ℝ) ^ 2 * S_arch = S_col
  have hS_col_ge1 : 1 ≤ S_col := by
    rw [← hS_col_eq]; simpa using mul_le_mul hN1_r hS1 zero_le_one (le_trans zero_le_one hN1_r)
  have hrad_sc : rad ≤ S_col * rad := by simpa using mul_le_mul_of_nonneg_right hS_col_ge1 hrad_nn
  have hΛ_le : |Λ₁| ≤ S_col := by
    rw [← hS_col_eq]; exact hΛ.trans (le_mul_of_one_le_left (le_trans zero_le_one hS1) hN1_r)
  have hK_le_sqrt : (K_ord : ℝ) ≤ rad := by
    rw [← hrad_eq]; conv_lhs => rw [← Real.sqrt_sq hK_pos.le]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left hgt_r.le hK_pos.le)
  have hK_log_le : (K_ord : ℝ) * |Real.log ((K_ord : ℝ) / (ν_val : ℝ))| ≤ 2 * rad := by
    rw [← hrad_eq]
    have hinv_eq : (K_ord : ℝ) / (ν_val : ℝ) = ((ν_val : ℝ) / (K_ord : ℝ))⁻¹ := by
      field_simp [hK_pos.ne', hν_pos_r.ne']
    have hq_gt1 : 1 < (ν_val : ℝ) / (K_ord : ℝ) := (one_lt_div hK_pos).mpr hgt_r
    rw [hinv_eq, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg hq_gt1.le)]
    set s : ℝ := Real.sqrt ((ν_val : ℝ) / (K_ord : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hν_pos_r hK_pos)
    have hlog_s : Real.log ((ν_val : ℝ) / (K_ord : ℝ)) ≤ 2 * s := by
      rw [(Real.sq_sqrt (div_nonneg hν_pos_r.le hK_pos.le)).symm, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hmul_s : (K_ord : ℝ) * s = Real.sqrt ((K_ord : ℝ) * (ν_val : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.sqrt_sq hK_pos.le]
      dsimp only [s]; rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hK_pos.ne']
    calc (K_ord : ℝ) * Real.log ((ν_val : ℝ) / (K_ord : ℝ))
        ≤ (K_ord : ℝ) * (2 * s) := mul_le_mul_of_nonneg_left hlog_s hK_pos.le
      _ = 2 * ((K_ord : ℝ) * s) := by ring
      _ = 2 * Real.sqrt ((K_ord : ℝ) * (ν_val : ℝ)) := by rw [hmul_s]
  rw [zero_sub, abs_neg, ← mul_div_assoc, le_div_iff₀ hR_pos]
  have hSR : |((K_ord : ℝ) / (R_ten : ℝ)) *
      (Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - 1 - γ + Λ₁)| * (R_ten : ℝ) =
      (K_ord : ℝ) * |Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - (1 + γ) + Λ₁| := by
    rw [abs_mul, abs_div, abs_of_pos hK_pos, abs_of_pos hR_pos,
      show Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - 1 - γ + Λ₁ =
        Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - (1 + γ) + Λ₁ by ring]
    field_simp [hR_pos.ne']
  rw [hSR]
  have htri : |Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - (1 + γ) + Λ₁| ≤
      |Real.log ((K_ord : ℝ) / (ν_val : ℝ))| + (1 + γ) + |Λ₁| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (abs_sub _ _).trans (add_le_add le_rfl (le_of_eq (abs_of_pos (by linarith [hgam.1]))))
  have hmul_tri := mul_le_mul_of_nonneg_left htri hK_pos.le
  rw [mul_add, mul_add] at hmul_tri
  have hb1 : (K_ord : ℝ) * |Real.log ((K_ord : ℝ) / (ν_val : ℝ))| ≤ 2 * S_col * rad := by
    linarith [hK_log_le, hrad_sc]
  have hb2 : (K_ord : ℝ) * (1 + γ) ≤ 2 * S_col * rad := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith [hgam.2] : 1 + γ ≤ 2) hK_pos.le
    linarith [h1, hK_le_sqrt, hrad_sc]
  have hb3 : (K_ord : ℝ) * |Λ₁| ≤ S_col * rad :=
    (mul_le_mul hK_le_sqrt hΛ_le (abs_nonneg _) hrad_nn).trans_eq (mul_comm _ _)
  calc (K_ord : ℝ) * |Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - (1 + γ) + Λ₁|
      ≤ (K_ord : ℝ) * |Real.log ((K_ord : ℝ) / (ν_val : ℝ))| +
          (K_ord : ℝ) * (1 + γ) + (K_ord : ℝ) * |Λ₁| := hmul_tri
    _ ≤ 2 * S_col * rad + 2 * S_col * rad + S_col * rad :=
        add_le_add (add_le_add hb1 hb2) hb3
    _ = 5 * (S_col * rad) := by ring
    _ ≤ 160 * (S_col * rad) :=
        mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (le_trans zero_le_one hS_col_ge1) hrad_nn)
    _ = 160 * S_col * rad := by ring

private lemma normRep_stirling_single_bound
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {R_ten K_ord ν_val N_lvl : ℕ} (hR : 1 ≤ R_ten) (hK1 : 1 ≤ K_ord) (hν1 : 1 ≤ ν_val)
    (hN_lvl : 1 ≤ N_lvl) (hD_N2 : (D : ℝ) * Real.sqrt (D : ℝ) ≤ (N_lvl : ℝ) ^ 2)
    {S_arch : ℝ} (hS1 : 1 ≤ S_arch)
    (hΛ :
      let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      |(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re| ≤ S_arch) :
    let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    let L₁ : ℝ := ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re
    let Λ₁ : ℝ := (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re
    |(L₁⁻¹ / (R_ten : ℝ)) *
        (∑ n ∈ Finset.Icc 1 K_ord,
          if n * ν_val ≤ K_ord then
            normRepCount D hD n *
              ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν_val : ℝ))
          else 0) -
      ((K_ord : ℝ) / (R_ten : ℝ)) *
        (Real.log ((K_ord : ℝ) / (ν_val : ℝ)) - 1 - Real.eulerMascheroniConstant + Λ₁)| ≤
      160 * ((N_lvl : ℝ) ^ 2 * S_arch) *
        (Real.sqrt ((K_ord : ℝ) * (ν_val : ℝ)) / (R_ten : ℝ)) := by
  intro _inst L₁ Λ₁
  have hL1_pos_im := _root_.UnitaryShimura.quadChar_LFunction_pos D hD (x := 1) le_rfl
  simp only [Complex.ofReal_one] at hL1_pos_im
  have hL1_pos : 0 < L₁ := hL1_pos_im.1
  have hL1_inv_le : L₁⁻¹ ≤ 2 * Real.sqrt (D : ℝ) := inv_quadChar_LFunction_one_le D hD
  have hL1_deriv_eq : (deriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re = L₁ * Λ₁ := by
    have hL_real : (_root_.UnitaryShimura.quadChar D hD).LFunction 1 = (L₁ : ℂ) :=
      Complex.ext rfl (by rw [hL1_pos_im.2, Complex.ofReal_im])
    have hld_re : Λ₁ = (deriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re / L₁ := by
      dsimp only [Λ₁]
      rw [logDeriv_apply, hL_real, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hld_re]; field_simp [hL1_pos.ne']
  by_cases hle_K : ν_val ≤ K_ord
  · have hM1 : 1 ≤ K_ord / ν_val := Nat.div_pos hle_K hν1
    have hIcc_red :
        (∑ n ∈ Finset.Icc 1 K_ord,
          if n * ν_val ≤ K_ord then
            normRepCount D hD n *
              ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν_val : ℝ))
          else 0) =
        (K_ord : ℝ) * (∑ n ∈ Finset.Icc 1 (K_ord / ν_val), normRepCount D hD n / (n : ℝ)) -
          (1 + 2 * Real.eulerMascheroniConstant) * (ν_val : ℝ) *
            (∑ n ∈ Finset.Icc 1 (K_ord / ν_val), normRepCount D hD n) := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self K_ord ν_val))
        (fun n hnK hnM ↦ by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnK).1
          have hn_gt : K_ord / ν_val < n := by
            by_contra hle; exact hnM (Finset.mem_Icc.mpr ⟨hn1, Nat.le_of_not_lt hle⟩)
          exact ite_eq_right
            (fun hmul ↦ not_le_of_gt hn_gt ((Nat.le_div_iff_mul_le hν1).mpr hmul)))]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [ite_eq_left ((Nat.mul_le_mul_right ν_val (Finset.mem_Icc.mp hn).2).trans
        (Nat.div_mul_le_self K_ord ν_val))]
      ring
    rw [hIcc_red]
    have hraw1 := normRepCount_div_sum_bound D hD hM1
    dsimp only at hraw1; rw [hL1_deriv_eq] at hraw1
    exact normRep_case_le hR hK1 hν1 hle_K hN_lvl hD_N2 hS1 eulerMascheroni_zero_one
      hL1_pos hL1_inv_le hraw1 (normRepCount_sum_hyperbola_bound D hD (K_ord / ν_val))
  · have hgt_K : K_ord < ν_val := Nat.lt_of_not_ge hle_K
    have hsum0 : (∑ n ∈ Finset.Icc 1 K_ord,
        if n * ν_val ≤ K_ord then
          normRepCount D hD n *
            ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν_val : ℝ))
        else 0) = 0 := Finset.sum_eq_zero fun n hn ↦
      ite_eq_right (not_le_of_gt (lt_of_lt_of_le hgt_K
        (by simpa using Nat.mul_le_mul_right ν_val (Finset.mem_Icc.mp hn).1)))
    rw [hsum0, mul_zero]
    exact normRep_case_gt hR hK1 hν1 hgt_K hN_lvl hS1 eulerMascheroni_zero_one hΛ

/-- **Eisenstein Main-Term Stirling Match**: matches the divisor-convolved
special-cycle finite-place pairing `normRepCycleSum D hD ιK K_ord K_ord ν / R_ten` against
`stirlingNormFunctional D hD ιK R_ten K_ord ν` up to
`160 * ((N_lvl : ℝ) ^ 2 * archColmezQuadScale) * √(cauchyTaylorRemainder * bergmanCurvatureScale)`.
-/
theorem abs_normRepCycleSum_div_sub_stirling_le.{u}
    {K E : Type u} [Field K] [NumberField K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (_hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ))
    (ιK : K →ₐ[ℚ] E) (_hunram : IsCMUnramifiedExtension E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (_hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (archHeight : ℝ)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1)
    {N_lvl : ℕ} (hN_lvl : 1 ≤ N_lvl)
    (hdisc_dvd : (NumberField.discr E).natAbs ∣ N_lvl)
    (hcol_dom : 1 ≤ archColmezQuadScale ιK H_sub archHeight N_lvl ∧
      (let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      |(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re| ≤
        archColmezQuadScale ιK H_sub archHeight N_lvl)) :
    |normRepCycleSum D hD ιK K_ord K_ord ν / (R_ten : ℝ) -
        stirlingNormFunctional D hD ιK R_ten K_ord ν| ≤
      160 * ((N_lvl : ℝ) ^ 2 * archColmezQuadScale ιK H_sub archHeight N_lvl) *
        Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
          bergmanCurvatureScale ιK R_ten K_ord ν rad) := by
  let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hK1 : 1 ≤ K_ord := le_trans hR hRK
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hK_pos : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr hK1
  have hD_N2 : (D : ℝ) * Real.sqrt (D : ℝ) ≤ (N_lvl : ℝ) ^ 2 :=
    discr_pow_le_level_sq hD hdiscr ιK hN_lvl hdisc_dvd
  set S_col : ℝ := (N_lvl : ℝ) ^ 2 * archColmezQuadScale ιK H_sub archHeight N_lvl
  set L₁ : ℝ := ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re
  set Λ₁ : ℝ := (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  set J_pt : (E ≃ₐ[ℚ] E) → ℝ := fun σ ↦
    (L₁⁻¹ / (R_ten : ℝ)) *
      ∑ n ∈ Finset.Icc 1 K_ord,
        if n * ν σ ≤ K_ord then
          normRepCount D hD n *
            ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν σ : ℝ))
        else 0
  set S_pt : (E ≃ₐ[ℚ] E) → ℝ := fun σ ↦
    ((K_ord : ℝ) / (R_ten : ℝ)) *
      (Real.log ((K_ord : ℝ) / (ν σ : ℝ)) - 1 - Real.eulerMascheroniConstant + Λ₁)
  have hJ_avg : normRepCycleSum D hD ιK K_ord K_ord ν / (R_ten : ℝ) =
      ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK, J_pt σ := by
    have hcs : normRepCycleSum D hD ιK K_ord K_ord ν =
        L₁⁻¹ * (((cmSet ιK).card : ℝ)⁻¹ *
          ∑ σ ∈ cmSet ιK, ∑ n ∈ Finset.Icc 1 K_ord,
            if n * ν σ ≤ K_ord then
              normRepCount D hD n *
                ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν σ : ℝ))
            else 0) := rfl
    rw [hcs]; dsimp only [J_pt]; rw [← Finset.mul_sum]; ring
  have hS_avg : stirlingNormFunctional D hD ιK R_ten K_ord ν =
      ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK, S_pt σ := by
    have hsn : stirlingNormFunctional D hD ιK R_ten K_ord ν =
        ((K_ord : ℝ) / (R_ten : ℝ)) * Real.log ((K_ord : ℝ) / (R_ten : ℝ)) -
          ((K_ord : ℝ) / (R_ten : ℝ)) -
          ((K_ord : ℝ) / (R_ten : ℝ)) *
            (((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ))) -
          ((K_ord : ℝ) / (R_ten : ℝ)) * Real.eulerMascheroniConstant +
          ((K_ord : ℝ) / (R_ten : ℝ)) * Λ₁ := rfl
    rw [hsn]; dsimp only [S_pt]
    have hlog_eq : ∀ σ ∈ cmSet ιK,
        Real.log ((K_ord : ℝ) / (R_ten : ℝ)) - Real.log ((ν σ : ℝ) / (R_ten : ℝ)) =
          Real.log ((K_ord : ℝ) / (ν σ : ℝ)) := fun σ hσ ↦ by
      have hν_p : (0 : ℝ) < (ν σ : ℝ) := Nat.cast_pos.mpr (hν_pos σ ((mem_cmSet ιK σ).mp hσ))
      rw [Real.log_div hK_pos.ne' hR_pos.ne', Real.log_div hν_p.ne' hR_pos.ne',
        Real.log_div hK_pos.ne' hν_p.ne']
      ring
    have hsum_s : (∑ σ ∈ cmSet ιK, ((K_ord : ℝ) / (R_ten : ℝ)) *
          (Real.log ((K_ord : ℝ) / (ν σ : ℝ)) - 1 - Real.eulerMascheroniConstant + Λ₁)) =
        ∑ σ ∈ cmSet ιK, (((K_ord : ℝ) / (R_ten : ℝ)) *
            (Real.log ((K_ord : ℝ) / (R_ten : ℝ)) - 1 - Real.eulerMascheroniConstant + Λ₁) -
          ((K_ord : ℝ) / (R_ten : ℝ)) * Real.log ((ν σ : ℝ) / (R_ten : ℝ))) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [← hlog_eq σ hσ]; ring
    rw [hsum_s, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hcard_pos.ne']; ring
  have hpt_bound : ∀ σ ∈ cmSet ιK,
      |J_pt σ - S_pt σ| ≤
        160 * S_col * (Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) := fun σ hσ ↦
    normRep_stirling_single_bound hD hR hK1 (hν_pos σ ((mem_cmSet ιK σ).mp hσ)) hN_lvl hD_N2
      hcol_dom.1 hcol_dom.2
  rw [hJ_avg, hS_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hcard_pos)]
  calc ((cmSet ιK).card : ℝ)⁻¹ * |∑ σ ∈ cmSet ιK, (J_pt σ - S_pt σ)|
      ≤ ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK, |J_pt σ - S_pt σ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hcard_pos).le
    _ ≤ ((cmSet ιK).card : ℝ)⁻¹ *
          ∑ σ ∈ cmSet ιK, 160 * S_col * (Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_bound) (inv_pos.mpr hcard_pos).le
    _ = 160 * S_col *
          (((cmSet ιK).card : ℝ)⁻¹ *
            ∑ σ ∈ cmSet ιK, Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 160 * S_col *
          Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            bergmanCurvatureScale ιK R_ten K_ord ν rad) :=
        mul_le_mul_of_nonneg_left
          (RamanujanTailBound.cm_avg_sqrt_mul_div_le_sqrt_cauchy_bergman ιK
            (K_ord := K_ord) hR ν hrad)
          (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (le_trans zero_le_one hcol_dom.1)))

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EisensteinStirlingMatch
