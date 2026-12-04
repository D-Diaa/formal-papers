module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliIdeal
public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliUnivar

import Mathlib.Analysis.Calculus.DSlope

/-!
# Discrete Root-of-Unity Averages and Homogenized Puiseux Family at Infinity

Provides the two technical engines used by `BharaliCurves`:
1. Finite Taylor remainder via `AnalyticAt.dslope` (`analyticAt_taylor_rem`) and discrete
   `N`-th root-of-unity averages via `BharaliAverage.geom_sum_exp_root` (`discrete_avg_w0_bound`,
   `discrete_avg_univarMixedEval_exact`), together with elementary Lipschitz and asymptotic
   polynomial bounds (`abs_univarMixedEval_sub_le`, `poly_eval_norm_ge_half_leadingCoeff`).
2. The monic homogenized polynomial family at infinity `homogFamilyInf g' d s`, its exact
   scaling identities at `s ≠ 0` and `s = 0`, coefficient analyticity, and direct separability
   from the Bézout identity (`separable_homogFamilyInf_of_bezout`).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ComplexConjugate ContDiff Polynomial Topology

namespace Complex

/-! ### Section 1: Analytic Taylor Remainder via `dslope` and Discrete Averages -/

section DiscreteAverages

/-- Finite Taylor expansion with analytic remainder at `0`, proved by induction on `M` via
`AnalyticAt.dslope`. -/
theorem analyticAt_taylor_rem {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (M : ℕ) :
    ∃ (a : ℕ → ℂ) (rem : ℂ → ℂ),
      AnalyticAt ℂ rem 0 ∧
      ∀ t : ℂ, F t = (∑ m ∈ Finset.range (M + 1), a m * t ^ m) + t ^ (M + 1) * rem t := by
  induction M with
  | zero =>
    refine ⟨fun _ ↦ F 0, dslope F 0, hF.dslope 0, fun t ↦ ?_⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
    have h := sub_smul_dslope F 0 t
    simp only [sub_zero, smul_eq_mul] at h
    linear_combination -h
  | succ M ih =>
    obtain ⟨a, rem, hrem, heq⟩ := ih
    let a' : ℕ → ℂ := fun m ↦ if m ≤ M then a m else rem 0
    refine ⟨a', dslope rem 0, hrem.dslope 0, fun t ↦ ?_⟩
    have hds := sub_smul_dslope rem 0 t
    simp only [sub_zero, smul_eq_mul] at hds
    have hrem_t : rem t = rem 0 + t * dslope rem 0 t := by linear_combination -hds
    have hsum : ∑ m ∈ Finset.range (M + 1), a' m * t ^ m =
        ∑ m ∈ Finset.range (M + 1), a m * t ^ m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [a', ite_eq_left hle]
    have ha'_top : a' (M + 1) = rem 0 := by
      simp only [a', ite_eq_right (by omega : ¬ M + 1 ≤ M)]
    rw [heq t, hrem_t]
    conv_rhs => rw [Finset.sum_range_succ, hsum, ha'_top]
    ring

/-- The `s`-th point on the circle of radius `ρ` at `N`-th roots of unity. -/
noncomputable def rootPt (N : ℕ) (ρ : ℝ) (s : ℕ) : ℂ :=
  (ρ : ℂ) * Complex.exp ((((s : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I)

theorem norm_rootPt (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ) : ‖rootPt N ρ s‖ = ρ := by
  rw [rootPt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem rootPt_ne_zero (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℕ) : rootPt N ρ s ≠ 0 := by
  intro h0
  have := norm_rootPt N hρ.le s
  rw [h0, norm_zero] at this
  linarith

private lemma exp_rootPt_pow (N : ℕ) (d : ℤ) (s : ℕ) :
    Complex.exp ((((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) ^ s =
      Complex.exp (((((d : ℝ) * (s : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Discrete average upper bound for `((t ^ M)⁻¹ * F t).re` where `F` is analytic at `0`. -/
theorem discrete_avg_w0_bound {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (M N : ℕ)
    (hMN : M < N) :
    ∃ δ > 0, ∃ C_up : ℝ, 0 ≤ C_up ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        |(N : ℝ)⁻¹ * ∑ s ∈ Finset.range N,
          ((rootPt N ρ s ^ M)⁻¹ * F (rootPt N ρ s)).re| ≤ C_up := by
  obtain ⟨a, rem, hrem, hF_eq⟩ := analyticAt_taylor_rem hF M
  have hcont : ContinuousAt rem 0 := hrem.continuousAt
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  let B : ℝ := ‖rem 0‖ + 1
  have hB : 0 ≤ B := by positivity
  refine ⟨δ, hδ, |(a M).re| + B, by positivity, fun ρ hρ hρδ ↦ ?_⟩
  have hρ_le_1 : ρ ≤ 1 := (hρδ.le).trans (min_le_right _ _)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : 1 ≤ N := by omega
  have hsplit : ∀ s ∈ Finset.range N,
      (rootPt N ρ s ^ M)⁻¹ * F (rootPt N ρ s) =
        (∑ m ∈ Finset.range M, a m * (rootPt N ρ s ^ (M - m))⁻¹) +
          a M + rootPt N ρ s * rem (rootPt N ρ s) := by
    intro s _
    have ht0 : rootPt N ρ s ≠ 0 := rootPt_ne_zero N hρ s
    rw [hF_eq (rootPt N ρ s), mul_add, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have htail : (rootPt N ρ s ^ M)⁻¹ * (rootPt N ρ s ^ (M + 1) * rem (rootPt N ρ s)) =
        rootPt N ρ s * rem (rootPt N ρ s) := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero M ht0), one_mul]
    have htop : (rootPt N ρ s ^ M)⁻¹ * (a M * rootPt N ρ s ^ M) = a M := by
      have : (rootPt N ρ s ^ M)⁻¹ * (a M * rootPt N ρ s ^ M) =
          a M * ((rootPt N ρ s ^ M)⁻¹ * rootPt N ρ s ^ M) := by ring
      rw [this, inv_mul_cancel₀ (pow_ne_zero M ht0), mul_one]
    have hlow : ∑ m ∈ Finset.range M,
        (rootPt N ρ s ^ M)⁻¹ * (a m * rootPt N ρ s ^ m) =
        ∑ m ∈ Finset.range M, a m * (rootPt N ρ s ^ (M - m))⁻¹ := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hm_pow : rootPt N ρ s ^ M = rootPt N ρ s ^ (M - m) * rootPt N ρ s ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm_lt.le]
      rw [hm_pow, mul_inv]
      have hnz : rootPt N ρ s ^ m ≠ 0 := pow_ne_zero m ht0
      calc (rootPt N ρ s ^ (M - m))⁻¹ * (rootPt N ρ s ^ m)⁻¹ * (a m * rootPt N ρ s ^ m)
          = a m * (rootPt N ρ s ^ (M - m))⁻¹ * ((rootPt N ρ s ^ m)⁻¹ * rootPt N ρ s ^ m) := by
              ring
        _ = a m * (rootPt N ρ s ^ (M - m))⁻¹ := by rw [inv_mul_cancel₀ hnz, mul_one]
    rw [htail, htop, hlow]
  have hsum_low : ∑ s ∈ Finset.range N,
      ∑ m ∈ Finset.range M, a m * (rootPt N ρ s ^ (M - m))⁻¹ = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt : m < M := Finset.mem_range.mp hm
    let e : ℕ := M - m
    have he_pos : 1 ≤ e := by omega
    let d : ℤ := -(e : ℤ)
    have hterm : ∀ s : ℕ, a m * (rootPt N ρ s ^ (M - m))⁻¹ =
        (a m * ((ρ : ℂ) ^ e)⁻¹) *
          Complex.exp ((((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) ^ s := by
      intro s
      rw [exp_rootPt_pow N d s]
      change a m * (rootPt N ρ s ^ e)⁻¹ = _
      rw [rootPt, mul_pow, mul_inv, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      have hexp : -((e : ℂ) * ((((s : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I)) =
          ((((d : ℝ) * (s : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) := by
        simp only [d]; push_cast; ring
      rw [hexp]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hd_lt : |d| < (N : ℤ) := by
      simp only [d, abs_neg, abs_of_nonneg (Int.natCast_nonneg e)]; omega
    have hd_ne : d ≠ 0 := by simp only [d]; omega
    rw [geom_sum_exp_root hN1 d hd_lt, ite_eq_right hd_ne, mul_zero]
  have hsum_c : ∑ s ∈ Finset.range N, ((rootPt N ρ s ^ M)⁻¹ * F (rootPt N ρ s)) =
      (N : ℂ) * a M + ∑ s ∈ Finset.range N, rootPt N ρ s * rem (rootPt N ρ s) := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_low,
      zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_re : ∑ s ∈ Finset.range N, ((rootPt N ρ s ^ M)⁻¹ * F (rootPt N ρ s)).re =
      (N : ℝ) * (a M).re +
        ∑ s ∈ Finset.range N, (rootPt N ρ s * rem (rootPt N ρ s)).re := by
    have := congrArg Complex.re hsum_c
    simpa [Complex.re_sum, Complex.mul_re] using this
  rw [hsum_re, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hrem_bd : ∀ s ∈ Finset.range N, |(rootPt N ρ s * rem (rootPt N ρ s)).re| ≤ B := by
    intro s _
    have hnt : ‖rootPt N ρ s‖ = ρ := norm_rootPt N hρ.le s
    have hlt : dist (rootPt N ρ s) 0 < δ₀ := by
      rw [dist_zero_right, hnt]; exact hρδ.trans_le (min_le_left _ _)
    have hrm : ‖rem (rootPt N ρ s)‖ ≤ B := by
      have h1 : ‖rem (rootPt N ρ s) - rem 0‖ < 1 := by simpa [dist_eq_norm] using hball hlt
      have h2 := norm_sub_norm_le (rem (rootPt N ρ s)) (rem 0)
      linarith
    calc |(rootPt N ρ s * rem (rootPt N ρ s)).re|
        ≤ ‖rootPt N ρ s * rem (rootPt N ρ s)‖ := Complex.abs_re_le_norm _
      _ = ρ * ‖rem (rootPt N ρ s)‖ := by rw [norm_mul, hnt]
      _ ≤ 1 * B := mul_le_mul hρ_le_1 hrm (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have htail_bd : |(N : ℝ)⁻¹ * ∑ s ∈ Finset.range N,
      (rootPt N ρ s * rem (rootPt N ρ s)).re| ≤ B := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * |∑ s ∈ Finset.range N, (rootPt N ρ s * rem (rootPt N ρ s)).re|
        ≤ (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N, |(rootPt N ρ s * rem (rootPt N ρ s)).re| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ _s ∈ Finset.range N, B := by
            gcongr with s hs; exact hrem_bd s hs
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * B) := by simp [nsmul_eq_mul]
      _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  linarith [abs_add_le (a M).re
    ((N : ℝ)⁻¹ * ∑ s ∈ Finset.range N, (rootPt N ρ s * rem (rootPt N ρ s)).re)]

/-- Exact discrete root-of-unity average of `univarMixedEval (2 * l) c ((t ^ E)⁻¹ * w)`. -/
theorem discrete_avg_univarMixedEval_exact {l E N : ℕ} (hl : 1 ≤ l) (hE : 1 ≤ E)
    (hEN : 2 * l * E < N) (c : ℕ → ℂ) (w : ℂ) (ρ : ℝ) :
    (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N,
        univarMixedEval (2 * l) c ((rootPt N ρ s ^ E)⁻¹ * w) =
      (c l).re * ‖w‖ ^ (2 * l) * (ρ⁻¹) ^ (2 * l * E) := by
  have hN1 : 1 ≤ N := by nlinarith
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_c : ∑ s ∈ Finset.range N,
      ∑ m ∈ Finset.Ico 1 (2 * l),
        c m * ((rootPt N ρ s ^ E)⁻¹ * w) ^ m *
          conj ((rootPt N ρ s ^ E)⁻¹ * w) ^ (2 * l - m) =
      (N : ℂ) * c l * ((‖w‖ ^ (2 * l) * (ρ⁻¹) ^ (2 * l * E) : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    have hterm : ∀ m ∈ Finset.Ico 1 (2 * l),
        ∑ s ∈ Finset.range N,
          c m * ((rootPt N ρ s ^ E)⁻¹ * w) ^ m *
            conj ((rootPt N ρ s ^ E)⁻¹ * w) ^ (2 * l - m) =
        if m = l then
          (N : ℂ) * c l * ((‖w‖ ^ (2 * l) * (ρ⁻¹) ^ (2 * l * E) : ℝ) : ℂ)
        else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm2 : m < 2 * l := (Finset.mem_Ico.mp hm).2
      let freq : ℤ := (2 * (l : ℤ) - 2 * (m : ℤ)) * (E : ℤ)
      have hfactor : ∀ s : ℕ,
          c m * ((rootPt N ρ s ^ E)⁻¹ * w) ^ m *
            conj ((rootPt N ρ s ^ E)⁻¹ * w) ^ (2 * l - m) =
          (c m * w ^ m * conj w ^ (2 * l - m) * (((ρ⁻¹) ^ (2 * l * E) : ℝ) : ℂ)) *
            Complex.exp ((((freq : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) ^ s := by
        intro s
        rw [exp_rootPt_pow]
        set θ : ℝ := (s : ℝ) * (2 * Real.pi / (N : ℝ))
        set u : ℂ := rootPt N ρ s ^ E
        have h1 : u⁻¹ = ((ρ⁻¹ ^ E : ℝ) : ℂ) * Complex.exp (((-((E : ℝ) * θ) : ℝ) : ℂ) * I) := by
          change (((ρ : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ E)⁻¹ = _
          rw [mul_pow, mul_inv, ← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_pow,
            Complex.ofReal_inv, inv_pow]
          congr 2
          push_cast; ring
        have h1c : conj u⁻¹ =
            ((ρ⁻¹ ^ E : ℝ) : ℂ) * Complex.exp ((((E : ℝ) * θ : ℝ) : ℂ) * I) := by
          rw [h1, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          congr 2
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        have hp1 : (u⁻¹ * w) ^ m = (u⁻¹) ^ m * w ^ m := mul_pow _ _ _
        have hp2 : conj (u⁻¹ * w) ^ (2 * l - m) =
            (conj u⁻¹) ^ (2 * l - m) * conj w ^ (2 * l - m) := by
          rw [map_mul, mul_pow]
        change c m * (u⁻¹ * w) ^ m * conj (u⁻¹ * w) ^ (2 * l - m) = _
        rw [hp1, hp2, h1c, h1, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have hr_pow : ((ρ⁻¹ ^ E : ℝ) : ℂ) ^ m * ((ρ⁻¹ ^ E : ℝ) : ℂ) ^ (2 * l - m) =
            ((ρ⁻¹ ^ (2 * l * E) : ℝ) : ℂ) := by
          rw [← pow_add, Nat.add_sub_of_le hm2.le, ← Complex.ofReal_pow, ← pow_mul, mul_comm E]
        have he_pow : Complex.exp ((m : ℂ) * (((-((E : ℝ) * θ) : ℝ) : ℂ) * I)) *
            Complex.exp (((2 * l - m : ℕ) : ℂ) * ((((E : ℝ) * θ : ℝ) : ℂ) * I)) =
            Complex.exp (((((freq : ℝ) * (s : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
          congr 1
          have hsub : ((2 * l - m : ℕ) : ℂ) = (2 * l : ℂ) - (m : ℂ) := by
            rw [Nat.cast_sub hm2.le]; push_cast; rfl
          rw [hsub]
          simp only [freq, θ]
          push_cast; ring
        calc c m * (((ρ⁻¹ ^ E : ℝ) : ℂ) ^ m *
              Complex.exp ((m : ℂ) * (((-((E : ℝ) * θ) : ℝ) : ℂ) * I)) * w ^ m) *
              (((ρ⁻¹ ^ E : ℝ) : ℂ) ^ (2 * l - m) *
                Complex.exp (((2 * l - m : ℕ) : ℂ) * ((((E : ℝ) * θ : ℝ) : ℂ) * I)) *
                conj w ^ (2 * l - m))
            = c m * w ^ m * conj w ^ (2 * l - m) *
                (((ρ⁻¹ ^ E : ℝ) : ℂ) ^ m * ((ρ⁻¹ ^ E : ℝ) : ℂ) ^ (2 * l - m)) *
                (Complex.exp ((m : ℂ) * (((-((E : ℝ) * θ) : ℝ) : ℂ) * I)) *
                  Complex.exp (((2 * l - m : ℕ) : ℂ) *
                    ((((E : ℝ) * θ : ℝ) : ℂ) * I))) := by ring
          _ = _ := by rw [hr_pow, he_pow]
      simp_rw [hfactor]
      rw [← Finset.mul_sum]
      have hfreq_lt : |freq| < (N : ℤ) := by
        have h1 : |2 * (l : ℤ) - 2 * (m : ℤ)| < 2 * (l : ℤ) := by
          rw [abs_lt]; omega
        calc |freq| = |2 * (l : ℤ) - 2 * (m : ℤ)| * |(E : ℤ)| := abs_mul _ _
          _ = |2 * (l : ℤ) - 2 * (m : ℤ)| * (E : ℤ) := by
                rw [abs_of_nonneg (Int.natCast_nonneg E)]
          _ < (2 * (l : ℤ)) * (E : ℤ) := mul_lt_mul_of_pos_right h1 (by omega)
          _ < (N : ℤ) := by exact_mod_cast hEN
      rw [geom_sum_exp_root hN1 freq hfreq_lt]
      by_cases hml : m = l
      · subst m
        have hf0 : freq = 0 := by simp [freq]
        rw [ite_eq_left hf0, ite_eq_left rfl]
        have h2ll : 2 * l - l = l := by omega
        rw [h2ll]
        have hwc : w ^ l * conj w ^ l = ((‖w‖ ^ (2 * l) : ℝ) : ℂ) := by
          rw [← mul_pow, Complex.mul_conj']
          norm_cast
          rw [← pow_mul]
        calc c l * w ^ l * conj w ^ l * ((ρ⁻¹ ^ (2 * l * E) : ℝ) : ℂ) * (N : ℂ)
            = (N : ℂ) * c l * ((w ^ l * conj w ^ l) * ((ρ⁻¹ ^ (2 * l * E) : ℝ) : ℂ)) := by ring
          _ = (N : ℂ) * c l * ((‖w‖ ^ (2 * l) * (ρ⁻¹) ^ (2 * l * E) : ℝ) : ℂ) := by
              rw [hwc, ← Complex.ofReal_mul]
      · have hfn0 : freq ≠ 0 := by
          intro h0
          rcases mul_eq_zero.mp h0 with _ | _ <;> omega
        rw [ite_eq_right hfn0, ite_eq_right hml, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hl_mem : l ∈ Finset.Ico 1 (2 * l) := Finset.mem_Ico.mpr ⟨hl, by omega⟩
    rw [ite_eq_left hl_mem]
  have hre := congrArg Complex.re hsum_c
  have hlhs : (∑ s ∈ Finset.range N,
      univarMixedEval (2 * l) c ((rootPt N ρ s ^ E)⁻¹ * w)) =
      (∑ s ∈ Finset.range N,
        ∑ m ∈ Finset.Ico 1 (2 * l),
          c m * ((rootPt N ρ s ^ E)⁻¹ * w) ^ m *
            conj ((rootPt N ρ s ^ E)⁻¹ * w) ^ (2 * l - m)).re := by
    simp only [univarMixedEval_def, Complex.re_sum]
  rw [hlhs, hre]
  have hrc : ((N : ℂ) * c l * ((‖w‖ ^ (2 * l) * (ρ⁻¹) ^ (2 * l * E) : ℝ) : ℂ)).re =
      (N : ℝ) * ((c l).re * ‖w‖ ^ (2 * l) * (ρ⁻¹) ^ (2 * l * E)) := by
    have : (N : ℂ) * c l * ((‖w‖ ^ (2 * l) * (ρ⁻¹) ^ (2 * l * E) : ℝ) : ℂ) =
        (((N : ℝ) * (‖w‖ ^ (2 * l) * (ρ⁻¹) ^ (2 * l * E)) : ℝ) : ℂ) * c l := by
      push_cast; ring
    rw [this, Complex.re_ofReal_mul]; ring
  rw [hrc, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- Elementary Lipschitz bound for complex powers on the disc of radius `B`. -/
theorem norm_pow_sub_pow_le {B : ℝ} (hB : 0 ≤ B) {u v : ℂ}
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ∀ n : ℕ, ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * B ^ (n - 1) * ‖u - v‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsp : u ^ (n + 1) - v ^ (n + 1) = u * (u ^ n - v ^ n) + (u - v) * v ^ n := by ring
    rw [hsp]
    have h1 : ‖u * (u ^ n - v ^ n)‖ ≤ B * ((n : ℝ) * B ^ (n - 1) * ‖u - v‖) := by
      rw [norm_mul]
      exact mul_le_mul hu ih (norm_nonneg _) hB
    have h2 : ‖(u - v) * v ^ n‖ ≤ ‖u - v‖ * B ^ n := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv n) (norm_nonneg _)
    have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
    cases n with
    | zero => simp
    | succ m =>
      have hB_pow : B * B ^ m = B ^ (m + 1) := by rw [pow_succ']
      calc ‖u * (u ^ (m + 1) - v ^ (m + 1)) + (u - v) * v ^ (m + 1)‖
          ≤ B * (((m + 1 : ℕ) : ℝ) * B ^ m * ‖u - v‖) + ‖u - v‖ * B ^ (m + 1) := by
              simpa using hsum
        _ = ((m + 1 : ℕ) : ℝ) * (B * B ^ m) * ‖u - v‖ + B ^ (m + 1) * ‖u - v‖ := by ring
        _ = (((m + 1 + 1 : ℕ) : ℝ)) * B ^ (m + 1) * ‖u - v‖ := by
              rw [hB_pow]; push_cast; ring

/-- Lipschitz bound for `univarMixedEval d c` on the disc of radius `B`. -/
theorem abs_univarMixedEval_sub_le {d : ℕ} (hd : 1 ≤ d) (c : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ B) (hz₂ : ‖z₂‖ ≤ B) :
    |univarMixedEval d c z₁ - univarMixedEval d c z₂| ≤
      (∑ m ∈ Finset.Ico 1 d, ‖c m‖) * (d : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ := by
  rw [univarMixedEval_def, univarMixedEval_def]
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hle : ∀ m ∈ Finset.Ico 1 d,
      ‖c m * z₁ ^ m * conj z₁ ^ (d - m) - c m * z₂ ^ m * conj z₂ ^ (d - m)‖ ≤
        ‖c m‖ * ((d : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm2 : m < d := (Finset.mem_Ico.mp hm).2
    have hfac : c m * z₁ ^ m * conj z₁ ^ (d - m) - c m * z₂ ^ m * conj z₂ ^ (d - m) =
        c m * ((z₁ ^ m - z₂ ^ m) * conj z₁ ^ (d - m) +
          z₂ ^ m * (conj z₁ ^ (d - m) - conj z₂ ^ (d - m))) := by ring
    rw [hfac, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : ‖(z₁ ^ m - z₂ ^ m) * conj z₁ ^ (d - m)‖ ≤
        (m : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ := by
      rw [norm_mul, norm_pow, Complex.norm_conj]
      have ha := norm_pow_sub_pow_le hB hz₁ hz₂ m
      have hb : ‖z₁‖ ^ (d - m) ≤ B ^ (d - m) := pow_le_pow_left₀ (norm_nonneg _) hz₁ _
      calc ‖z₁ ^ m - z₂ ^ m‖ * ‖z₁‖ ^ (d - m)
          ≤ ((m : ℝ) * B ^ (m - 1) * ‖z₁ - z₂‖) * B ^ (d - m) :=
              mul_le_mul ha hb (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = (m : ℝ) * (B ^ (m - 1) * B ^ (d - m)) * ‖z₁ - z₂‖ := by ring
        _ = (m : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ := by
              rw [← pow_add, show m - 1 + (d - m) = d - 1 by omega]
    have h2 : ‖z₂ ^ m * (conj z₁ ^ (d - m) - conj z₂ ^ (d - m))‖ ≤
        ((d - m : ℕ) : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ := by
      rw [norm_mul, norm_pow]
      have ha : ‖z₂‖ ^ m ≤ B ^ m := pow_le_pow_left₀ (norm_nonneg _) hz₂ _
      have hcz₁ : ‖conj z₁‖ ≤ B := by simpa [Complex.norm_conj] using hz₁
      have hcz₂ : ‖conj z₂‖ ≤ B := by simpa [Complex.norm_conj] using hz₂
      have hb := norm_pow_sub_pow_le hB hcz₁ hcz₂ (d - m)
      have hcn : ‖conj z₁ - conj z₂‖ = ‖z₁ - z₂‖ := by rw [← map_sub, Complex.norm_conj]
      rw [hcn] at hb
      calc ‖z₂‖ ^ m * ‖conj z₁ ^ (d - m) - conj z₂ ^ (d - m)‖
          ≤ B ^ m * (((d - m : ℕ) : ℝ) * B ^ (d - m - 1) * ‖z₁ - z₂‖) :=
              mul_le_mul ha hb (norm_nonneg _) (pow_nonneg hB _)
        _ = ((d - m : ℕ) : ℝ) * (B ^ m * B ^ (d - m - 1)) * ‖z₁ - z₂‖ := by ring
        _ = ((d - m : ℕ) : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ := by
              rw [← pow_add, show m + (d - m - 1) = d - 1 by omega]
    calc ‖(z₁ ^ m - z₂ ^ m) * conj z₁ ^ (d - m) +
            z₂ ^ m * (conj z₁ ^ (d - m) - conj z₂ ^ (d - m))‖
        ≤ (m : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ +
            ((d - m : ℕ) : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = ((m : ℝ) + ((d - m : ℕ) : ℝ)) * B ^ (d - 1) * ‖z₁ - z₂‖ := by ring
      _ = (d : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ := by
            have : (m : ℝ) + ((d - m : ℕ) : ℝ) = (d : ℝ) := by
              exact_mod_cast Nat.add_sub_of_le hm2.le
            rw [this]
  calc ∑ m ∈ Finset.Ico 1 d,
          ‖c m * z₁ ^ m * conj z₁ ^ (d - m) - c m * z₂ ^ m * conj z₂ ^ (d - m)‖
      ≤ ∑ m ∈ Finset.Ico 1 d, ‖c m‖ * ((d : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖) :=
          Finset.sum_le_sum hle
    _ = (∑ m ∈ Finset.Ico 1 d, ‖c m‖) * (d : ℝ) * B ^ (d - 1) * ‖z₁ - z₂‖ := by
          rw [← Finset.sum_mul]; ring

/-- Elementary polynomial equality from pointwise agreement over `ℂ`. -/
theorem poly_eq_of_eval_eq {p q : Polynomial ℂ} (h : ∀ z : ℂ, p.eval z = q.eval z) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (p - q).roots.toFinset
  have hnz : (p - q).eval z ≠ 0 := fun h0 ↦ hz (by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub]; exact h0)
  exact hnz (by rw [Polynomial.eval_sub, h z, sub_self])

/-- Lower bound for a nonzero polynomial at large norm: `‖P.eval W‖ ≥ ‖P.leadingCoeff‖ / 2`. -/
theorem poly_eval_norm_ge_half_leadingCoeff {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ R_big : ℝ, 1 ≤ R_big ∧
      ∀ W : ℂ, R_big ≤ ‖W‖ → ‖P.leadingCoeff‖ / 2 ≤ ‖P.eval W‖ := by
  let m := P.natDegree
  let L := P.leadingCoeff
  have hL : 0 < ‖L‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  let S : ℝ := ∑ r ∈ Finset.range m, ‖P.coeff r‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let R_big : ℝ := max 1 (2 * (S + 1) / ‖L‖)
  refine ⟨R_big, le_max_left _ _, fun W hW ↦ ?_⟩
  have hW1 : 1 ≤ ‖W‖ := (le_max_left _ _).trans hW
  have hW_pos : 0 < ‖W‖ := by linarith
  have hexp : P.eval W = L * W ^ m + ∑ r ∈ Finset.range m, P.coeff r * W ^ r := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.coeff_natDegree]
  rw [hexp]
  cases hm : m with
  | zero =>
    rw [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
    linarith
  | succ m' =>
    have hlow : ‖∑ r ∈ Finset.range (m' + 1), P.coeff r * W ^ r‖ ≤ S * ‖W‖ ^ m' := by
      calc ‖∑ r ∈ Finset.range (m' + 1), P.coeff r * W ^ r‖
          ≤ ∑ r ∈ Finset.range (m' + 1), ‖P.coeff r * W ^ r‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range (m' + 1), ‖P.coeff r‖ * ‖W‖ ^ m' := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            rw [norm_mul, norm_pow]
            have hle : r ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 hle) (norm_nonneg _)
        _ = S * ‖W‖ ^ m' := by simp [S, m, hm, Finset.sum_mul]
    have hRL : 2 * (S + 1) ≤ ‖L‖ * ‖W‖ := by
      have h1 : 2 * (S + 1) / ‖L‖ ≤ ‖W‖ := (le_max_right _ _).trans hW
      have h2 := (div_le_iff₀ hL).mp h1
      linarith
    have hSW : S ≤ (‖L‖ / 2) * ‖W‖ := by linarith
    have hpow : 1 ≤ ‖W‖ ^ m' := one_le_pow₀ hW1
    have hlead : ‖L * W ^ (m' + 1)‖ = ‖L‖ * ‖W‖ * ‖W‖ ^ m' := by
      rw [norm_mul, norm_pow, pow_succ']; ring
    have hsub := norm_sub_norm_le (L * W ^ (m' + 1)) (-(∑ r ∈ Finset.range (m' + 1),
      P.coeff r * W ^ r))
    rw [sub_neg_eq_add, norm_neg, hlead] at hsub
    have h1 : (‖L‖ / 2) * ‖W‖ * ‖W‖ ^ m' ≤
        ‖L * W ^ (m' + 1) + ∑ r ∈ Finset.range (m' + 1), P.coeff r * W ^ r‖ := by
      have hmul : S * ‖W‖ ^ m' ≤ (‖L‖ / 2) * ‖W‖ * ‖W‖ ^ m' :=
        mul_le_mul_of_nonneg_right hSW (pow_nonneg hW_pos.le _)
      linarith
    have h2 : ‖L‖ / 2 ≤ (‖L‖ / 2) * ‖W‖ * ‖W‖ ^ m' := by
      have : 1 ≤ ‖W‖ * ‖W‖ ^ m' := by nlinarith
      nlinarith
    exact h2.trans h1

end DiscreteAverages

/-! ### Section 2: Homogenized Family at Infinity and Bézout Separability -/

section HomogFamily

/-- Homogenized polynomial family at infinity `G_inf s = s ^ d * g' (X / s, s⁻¹)` of degree `d`,
always monic of `natDegree = d` with polynomial (hence entire analytic) coefficients in `s`. -/
noncomputable def homogFamilyInf (g' : MvPolynomial (Fin 2) ℂ) (d : ℕ) (s : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ d + ∑ i ∈ Finset.range d,
    Polynomial.C (∑ j ∈ Finset.range (d - i + 1),
      ((mvPolyFin2Equiv g').coeff i).coeff j * s ^ (d - i - j)) * Polynomial.X ^ i

/-- Unified coefficient extraction for `homogFamilyInf g' d s`. -/
theorem coeff_homogFamilyInf (g' : MvPolynomial (Fin 2) ℂ) (d : ℕ) (s : ℂ) (m : ℕ) :
    (homogFamilyInf g' d s).coeff m =
      if m = d then 1
      else if m < d then
        ∑ j ∈ Finset.range (d - m + 1),
          ((mvPolyFin2Equiv g').coeff m).coeff j * s ^ (d - m - j)
      else 0 := by
  unfold homogFamilyInf
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have hsum : (∑ i ∈ Finset.range d,
      Polynomial.C (∑ j ∈ Finset.range (d - i + 1),
        ((mvPolyFin2Equiv g').coeff i).coeff j * s ^ (d - i - j)) * Polynomial.X ^ i).coeff m =
      ∑ i ∈ Finset.range d,
        (Polynomial.C (∑ j ∈ Finset.range (d - i + 1),
          ((mvPolyFin2Equiv g').coeff i).coeff j * s ^ (d - i - j)) * Polynomial.X ^ i).coeff m :=
    map_sum (Polynomial.lcoeff ℂ m) _ _
  rw [hsum]
  by_cases hmd : m = d
  · subst hmd
    rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
    intro i hi
    have hne : m ≠ i := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
  · rw [ite_eq_right hmd, ite_eq_right hmd, zero_add]
    by_cases hlt : m < d
    · rw [ite_eq_left hlt, Finset.sum_eq_single m]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro i _ hne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · rw [ite_eq_right hlt, Finset.sum_eq_zero]
      intro i hi
      have hne : m ≠ i := by have := Finset.mem_range.mp hi; omega
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]

theorem coeff_homogFamilyInf_lt (g' : MvPolynomial (Fin 2) ℂ) (d : ℕ) (s : ℂ)
    {m : ℕ} (hm : m < d) :
    (homogFamilyInf g' d s).coeff m =
      ∑ j ∈ Finset.range (d - m + 1),
        ((mvPolyFin2Equiv g').coeff m).coeff j * s ^ (d - m - j) := by
  rw [coeff_homogFamilyInf, ite_eq_right hm.ne, ite_eq_left hm]

theorem natDegree_homogFamilyInf (g' : MvPolynomial (Fin 2) ℂ) (d : ℕ) (s : ℂ) :
    (homogFamilyInf g' d s).natDegree = d := by
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_homogFamilyInf, ite_eq_right hm.ne', ite_eq_right (by omega : ¬ m < d)]
  · exact Polynomial.le_natDegree_of_ne_zero
      (by rw [coeff_homogFamilyInf, ite_eq_left rfl]; exact one_ne_zero)

theorem monic_homogFamilyInf (g' : MvPolynomial (Fin 2) ℂ) (d : ℕ) (s : ℂ) :
    (homogFamilyInf g' d s).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_homogFamilyInf,
    coeff_homogFamilyInf, ite_eq_left rfl]

theorem analyticAt_coeff_homogFamilyInf (g' : MvPolynomial (Fin 2) ℂ) (d i : ℕ)
    (hi : i < d) (s : ℂ) :
    AnalyticAt ℂ (fun w ↦ (homogFamilyInf g' d w).coeff i) s := by
  have heq : (fun w ↦ (homogFamilyInf g' d w).coeff i) = fun w ↦
      ∑ j ∈ Finset.range (d - i + 1),
        ((mvPolyFin2Equiv g').coeff i).coeff j * w ^ (d - i - j) :=
    funext fun w ↦ coeff_homogFamilyInf_lt g' d w hi
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun j _ ↦
    analyticAt_const.fun_mul (analyticAt_id.pow (d - i - j))

theorem eval_homogFamilyInf_ne_zero {g' : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hd : g'.totalDegree ≤ d) (htop : ((mvPolyFin2Equiv g').coeff d).coeff 0 = 1)
    {s : ℂ} (hs : s ≠ 0) (Z : ℂ) :
    (homogFamilyInf g' d s).eval Z = s ^ d * MvPolynomial.eval ![Z * s⁻¹, s⁻¹] g' := by
  rw [← eval_map_mvPolyFin2Equiv]
  let G' := mvPolyFin2Equiv g'
  have hdeg : (G'.map (Polynomial.evalRingHom s⁻¹)).natDegree ≤ d :=
    (Polynomial.natDegree_map_le (f := Polynomial.evalRingHom s⁻¹)).trans
      ((natDegree_mvPolyFin2Equiv_le g').trans hd)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, mul_add,
    Finset.mul_sum]
  have heval_lhs : (homogFamilyInf g' d s).eval Z = Z ^ d +
      ∑ i ∈ Finset.range d,
        (∑ j ∈ Finset.range (d - i + 1),
          (G'.coeff i).coeff j * s ^ (d - i - j)) * Z ^ i := by
    unfold homogFamilyInf
    rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      show Polynomial.eval Z _ = (Polynomial.evalRingHom Z) _ from rfl, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Polynomial.eval Z _ = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [heval_lhs]
  conv_rhs => rw [add_comm]
  congr 1
  · have hcd : (G'.coeff d).natDegree ≤ 0 :=
      (natDegree_coeff_mvPolyFin2Equiv_le g' d).trans (by omega)
    have hcoeff_d : (G'.map (Polynomial.evalRingHom s⁻¹)).coeff d = 1 := by
      rw [Polynomial.coeff_map]
      change (G'.coeff d).eval s⁻¹ = 1
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hcd), Finset.range_one,
        Finset.sum_singleton, pow_zero, mul_one]
      exact htop
    rw [hcoeff_d, one_mul, mul_pow, inv_pow, ← mul_assoc]
    calc Z ^ d = Z ^ d * (s ^ d * (s ^ d)⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero d hs), mul_one]
      _ = s ^ d * Z ^ d * (s ^ d)⁻¹ := by ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hci_deg : (G'.coeff i).natDegree ≤ d - i :=
      (natDegree_coeff_mvPolyFin2Equiv_le g' i).trans (by omega)
    rw [Polynomial.coeff_map]
    change (∑ j ∈ Finset.range (d - i + 1), (G'.coeff i).coeff j * s ^ (d - i - j)) * Z ^ i =
      s ^ d * ((G'.coeff i).eval s⁻¹ * (Z * s⁻¹) ^ i)
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hci_deg),
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsp : s ^ d = s ^ (d - i - j) * s ^ j * s ^ i := by
      rw [← pow_add, ← pow_add, show d - i - j + j + i = d by omega]
    rw [mul_pow, inv_pow, inv_pow, hsp]
    have hsj : s ^ j ≠ 0 := pow_ne_zero j hs
    have hsi : s ^ i ≠ 0 := pow_ne_zero i hs
    calc (G'.coeff i).coeff j * s ^ (d - i - j) * Z ^ i
        = (G'.coeff i).coeff j * s ^ (d - i - j) * (s ^ j * (s ^ j)⁻¹) *
            (s ^ i * (s ^ i)⁻¹) * Z ^ i := by
            rw [mul_inv_cancel₀ hsj, mul_inv_cancel₀ hsi, mul_one, mul_one]
      _ = s ^ (d - i - j) * s ^ j * s ^ i *
            ((G'.coeff i).coeff j * (s ^ j)⁻¹ * (Z ^ i * (s ^ i)⁻¹)) := by ring

theorem eval_homogFamilyInf_zero {g' : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (htop : ((mvPolyFin2Equiv g').coeff d).coeff 0 = 1) (Z : ℂ) :
    (homogFamilyInf g' d 0).eval Z =
      MvPolynomial.eval ![Z, 1] (MvPolynomial.homogeneousComponent d g') := by
  rw [eval_homogeneousComponent_z_one, Finset.sum_range_succ, Nat.sub_self, htop, one_mul]
  unfold homogFamilyInf
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    show Polynomial.eval Z _ = (Polynomial.evalRingHom Z) _ from rfl, map_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < d := Finset.mem_range.mp hi
  change Polynomial.eval Z _ = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  rw [Finset.sum_eq_single (d - i)]
  · rw [Nat.sub_self, pow_zero, mul_one]
  · intro j hj hne
    have hj_le : j ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [zero_pow (by omega), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

theorem separable_homogFamilyInf_of_bezout {g' : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hd : g'.totalDegree ≤ d) (htop : ((mvPolyFin2Equiv g').coeff d).coeff 0 = 1)
    {u v : (Polynomial ℂ)[X]} {s_sep : Polynomial ℂ}
    (hbez : u * mvPolyFin2Equiv g' + v * (mvPolyFin2Equiv g').derivative = Polynomial.C s_sep)
    {s : ℂ} (hs : s ≠ 0) (hs_eval : s_sep.eval s⁻¹ ≠ 0) :
    (homogFamilyInf g' d s).Separable := by
  let f : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom s⁻¹
  let H : Polynomial ℂ := (mvPolyFin2Equiv g').map f
  let L : Polynomial ℂ := Polynomial.C s⁻¹ * Polynomial.X
  have hG_eq : homogFamilyInf g' d s = Polynomial.C (s ^ d) * H.comp L := by
    apply poly_eq_of_eval_eq
    intro Z
    rw [eval_homogFamilyInf_ne_zero hd htop hs Z, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp]
    have hLZ : L.eval Z = Z * s⁻¹ := by
      simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
    rw [hLZ, ← eval_map_mvPolyFin2Equiv]
  have hGd_eq : (homogFamilyInf g' d s).derivative =
      Polynomial.C (s ^ d * s⁻¹) * H.derivative.comp L := by
    rw [hG_eq, Polynomial.derivative_C_mul, Polynomial.derivative_comp]
    have hLd : L.derivative = Polynomial.C s⁻¹ := by simp [L]
    rw [hLd, Polynomial.C_mul]; ring
  have hbez_s : u.map f * H + v.map f * H.derivative = Polynomial.C (s_sep.eval s⁻¹) := by
    have hm := congrArg (Polynomial.map f) hbez
    simpa [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.derivative_map, f] using hm
  have hbez_L : (u.map f).comp L * H.comp L + (v.map f).comp L * H.derivative.comp L =
      Polynomial.C (s_sep.eval s⁻¹) := by
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.comp L) hbez_s
    simpa [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp] using hc
  let a_c : ℂ := (s_sep.eval s⁻¹)⁻¹
  have hsd_ne : s ^ d ≠ 0 := pow_ne_zero d hs
  have hsd1_ne : s ^ d * s⁻¹ ≠ 0 := mul_ne_zero hsd_ne (inv_ne_zero hs)
  refine ⟨Polynomial.C (a_c * (s ^ d)⁻¹) * (u.map f).comp L,
    Polynomial.C (a_c * (s ^ d * s⁻¹)⁻¹) * (v.map f).comp L, ?_⟩
  rw [hGd_eq, hG_eq]
  have h1 : Polynomial.C (a_c * (s ^ d)⁻¹) * (u.map f).comp L *
      (Polynomial.C (s ^ d) * H.comp L) =
      Polynomial.C a_c * ((u.map f).comp L * H.comp L) := by
    calc _ = (Polynomial.C (a_c * (s ^ d)⁻¹) * Polynomial.C (s ^ d)) *
              ((u.map f).comp L * H.comp L) := by ring
      _ = Polynomial.C (a_c * ((s ^ d)⁻¹ * s ^ d)) * ((u.map f).comp L * H.comp L) := by
            rw [← map_mul]; congr 2; ring
      _ = Polynomial.C a_c * ((u.map f).comp L * H.comp L) := by
            rw [inv_mul_cancel₀ hsd_ne, mul_one]
  have h2 : Polynomial.C (a_c * (s ^ d * s⁻¹)⁻¹) * (v.map f).comp L *
      (Polynomial.C (s ^ d * s⁻¹) * H.derivative.comp L) =
      Polynomial.C a_c * ((v.map f).comp L * H.derivative.comp L) := by
    calc _ = (Polynomial.C (a_c * (s ^ d * s⁻¹)⁻¹) * Polynomial.C (s ^ d * s⁻¹)) *
              ((v.map f).comp L * H.derivative.comp L) := by ring
      _ = Polynomial.C (a_c * ((s ^ d * s⁻¹)⁻¹ * (s ^ d * s⁻¹))) *
            ((v.map f).comp L * H.derivative.comp L) := by
            rw [← map_mul]; congr 2; ring
      _ = Polynomial.C a_c * ((v.map f).comp L * H.derivative.comp L) := by
            rw [inv_mul_cancel₀ hsd1_ne, mul_one]
  rw [h1, h2, ← mul_add, hbez_L, ← map_mul, inv_mul_cancel₀ hs_eval, map_one]

end HomogFamily

end Complex
