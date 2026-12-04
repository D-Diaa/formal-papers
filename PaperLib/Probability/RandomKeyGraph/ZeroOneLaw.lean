/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomKeyGraph.MediumCuts

/-!
# Large-Range Cut Bounds and the Yağan–Makowski Connectivity Zero–One Law

This module completes the large-component (`keyCutCutoff n K_n P_n + 1 ≤ r ≤ n / 2`) cut estimates
and assembles the full connectivity zero–one law for uniform random key graphs
$\mathbb{K}(\mathrm{Fin}\,n, \mathrm{Fin}\,P_n, K_n)$:

1. **Large-range cut bounds and limits**:
   - `SimpleGraph.largeCutFactor μ = √μ * (exp 1 / μ) ^ μ` and parameter existence
     `SimpleGraph.exists_largeCut_param`;
   - `SimpleGraph.large_cut_keyUnion_sum_le`: uniform exponential bound
     `≤ (2 * exp (-K^2 / (2 P))) ^ n * (largeCutFactor μ) ^ P`;
   - `SimpleGraph.tendsto_large_cut_keyUnion_sum_zero`,
     `SimpleGraph.tendsto_large_cut_connected_sum_zero`, and
     `SimpleGraph.tendsto_large_cuts_sum_zero`.
2. **Connectivity zero–one laws**:
   - `SimpleGraph.tendsto_not_connected_inter_hasNoIsolatedVertices_zero`: vanishing of
     `ℙ[¬ Connected ∧ HasNoIsolatedVertices]` for strongly admissible scalings with `α_n → +∞`
     and `P_n ≥ σ * n`;
   - `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_one` and
     `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_zero_one`: the **Yağan–Makowski
     Connectivity Zero–One Law**;
   - `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_one_key`: single-key (`K = 1`)
     connectivity dichotomy;
   - `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_blackburn_gerke`: multiplicative
     threshold corollary when `n K_n^2 / (P_n log n) → c ≠ 1`.

## Main declarations

* `SimpleGraph.largeCutFactor`, `SimpleGraph.exists_largeCut_param`,
  `SimpleGraph.large_cut_keyUnion_sum_le`.
* `SimpleGraph.tendsto_large_cut_keyUnion_sum_zero`,
  `SimpleGraph.tendsto_large_cut_connected_sum_zero`,
  `SimpleGraph.tendsto_large_cuts_sum_zero`.
* `SimpleGraph.tendsto_not_connected_inter_hasNoIsolatedVertices_zero`.
* `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_one`,
  `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_zero_one`,
  `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_one_key`,
  `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_blackburn_gerke`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

namespace SimpleGraph

/-! ### 1. Large-Range Cut Bounds (`keyCutCutoff n K P + 1 ≤ r ≤ n / 2`) -/

section LargeCuts

/-- Large-cut entropy factor `largeCutFactor μ = √μ * (exp 1 / μ) ^ μ`. -/
noncomputable def largeCutFactor (μ : ℝ) : ℝ :=
  Real.sqrt μ * (Real.exp 1 / μ) ^ μ

/-- Definitional unfolding of `SimpleGraph.largeCutFactor`. -/
theorem largeCutFactor_def (μ : ℝ) :
    largeCutFactor μ = Real.sqrt μ * (Real.exp 1 / μ) ^ μ := rfl

/-- For every `σ > 0`, there exists `μ ∈ (0, 1 / 2)` such that
`max (2 * (largeCutFactor μ) ^ σ) (largeCutFactor μ) < 1`. -/
theorem exists_largeCut_param {σ : ℝ} (hσ : 0 < σ) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 / 2 ∧
      max (2 * (largeCutFactor μ) ^ σ) (largeCutFactor μ) < 1 := by
  have hpow1 : Tendsto (fun μ : ℝ ↦ (Real.exp 1 / μ) ^ μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlog0 : Tendsto (fun μ : ℝ ↦ μ * Real.log (Real.exp 1 / μ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hmul_log : Tendsto (fun μ : ℝ ↦ μ * (-Real.log μ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hneg_log : Tendsto (fun μ : ℝ ↦ -Real.log μ)
            (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp
          hneg_log
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
        simp only [Function.comp_def, Real.rpow_one, neg_one_mul, neg_neg, Real.exp_log hμ]
        ring
      have hid0 : Tendsto (fun μ : ℝ ↦ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      have hsum := hid0.add hmul_log
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      rw [Real.log_div (Real.exp_pos 1).ne' hμ.ne', Real.log_exp]
      ring
    have hexp1 : Tendsto (fun μ : ℝ ↦ Real.exp (μ * Real.log (Real.exp 1 / μ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog0
    refine hexp1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos 1) hμ), mul_comm]
  have hfac0 : Tendsto largeCutFactor (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq0 : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul0 : Tendsto (fun μ : ℝ ↦ Real.sqrt μ * (Real.exp 1 / μ) ^ μ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hsq0.mul hpow1
    exact hmul0.congr fun μ ↦ (largeCutFactor_def μ).symm
  have hfacσ0 : Tendsto (fun μ : ℝ ↦ 2 * (largeCutFactor μ) ^ σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hrp := (Real.continuous_rpow_const hσ.le).tendsto 0 |>.comp hfac0
    rw [Real.zero_rpow hσ.ne'] at hrp
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hrp
  have hev : ∀ᶠ μ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < μ ∧ μ < 1 / 2 ∧ 2 * (largeCutFactor μ) ^ σ < 1 ∧ largeCutFactor μ < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hfacσ0.eventually (Iio_mem_nhds zero_lt_one),
      hfac0.eventually (Iio_mem_nhds zero_lt_one)] with μ hμ hc1 hc2
    exact ⟨hμ.1, hμ.2, hc1, hc2⟩
  obtain ⟨μ, hμ0, hμ_half, hc1, hc2⟩ := hev.exists
  exact ⟨μ, hμ0, hμ_half, max_lt hc1 hc2⟩

private lemma large_cut_keyUnion_prod_le {r K P x : ℕ} {μ : ℝ}
    (hK2 : 2 ≤ K) (h2K : 2 * K ≤ P) (hμ0 : 0 < μ) (hμ_half : μ < 1 / 2)
    (hx_pos : 1 ≤ x) (hx_le_μP : (x : ℝ) ≤ μ * (P : ℝ)) (hr_ge_PK : P / K ≤ r) :
    (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K) ≤ (largeCutFactor μ) ^ P := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_posR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  have hrK_ge_halfP : (P : ℝ) / 2 ≤ (r : ℝ) * (K : ℝ) := by
    have hdiv_le : P ≤ P / K * K + K := by
      have := Nat.div_add_mod P K
      have hmod := Nat.mod_lt P (show 0 < K by omega)
      nlinarith
    have h1 : (P : ℝ) ≤ ((P / K : ℕ) : ℝ) * (K : ℝ) + (K : ℝ) := by exact_mod_cast hdiv_le
    have h2 : ((P / K : ℕ) : ℝ) * (K : ℝ) ≤ (r : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr_ge_PK) (Nat.cast_nonneg K)
    have h3 : 2 * (K : ℝ) ≤ (P : ℝ) := by exact_mod_cast h2K
    linarith
  have hx_le_rK : x ≤ r * K :=
    le_of_lt (by exact_mod_cast (show (x : ℝ) < (r : ℝ) * (K : ℝ) by nlinarith))
  have hbP := choose_le_exp_mul_div_pow P hx_pos
  have hxP_le_μ : (x : ℝ) / (P : ℝ) ≤ μ := (div_le_iff₀ hP_pos).mpr hx_le_μP
  have heμ_ge1 : 1 ≤ Real.exp 1 / μ := by
    rw [one_le_div hμ0]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfac_pow : (Real.exp 1 / μ) ^ (μ * (P : ℝ)) * μ ^ ((P : ℝ) / 2) =
      (largeCutFactor μ) ^ P := by
    rw [largeCutFactor_def, mul_pow, ← Real.rpow_natCast (Real.sqrt μ),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hμ0.le,
      ← Real.rpow_natCast ((Real.exp 1 / μ) ^ μ),
      ← Real.rpow_mul (by positivity)]
    ring_nf
  calc (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K)
      ≤ (Real.exp 1 * (P : ℝ) / (x : ℝ)) ^ x * ((x : ℝ) / (P : ℝ)) ^ (r * K) :=
        mul_le_mul_of_nonneg_right hbP (by positivity)
    _ = (Real.exp 1) ^ x * ((x : ℝ) / (P : ℝ)) ^ (r * K - x) := by
        conv_lhs => rw [show r * K = x + (r * K - x) by omega, pow_add]
        rw [mul_div_assoc, mul_pow, mul_assoc]
        congr 1
        rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hx_posR.ne',
          div_self hP_pos.ne', one_pow, one_mul]
    _ ≤ (Real.exp 1) ^ x * μ ^ (r * K - x) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxP_le_μ _) (by positivity)
    _ = (Real.exp 1 / μ) ^ x * μ ^ (r * K) := by
        conv_rhs => rw [show r * K = x + (r * K - x) by omega, pow_add]
        rw [div_pow]
        field_simp [pow_ne_zero x hμ0.ne']
    _ = (Real.exp 1 / μ) ^ (x : ℝ) * μ ^ (((r * K : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ (Real.exp 1 / μ) ^ (μ * (P : ℝ)) * μ ^ ((P : ℝ) / 2) := by
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le heμ_ge1 hx_le_μP) ?_
          (by positivity) (by positivity)
        refine Real.rpow_le_rpow_of_exponent_ge hμ0 (by linarith) ?_
        rw [Nat.cast_mul]
        exact hrK_ge_halfP
    _ = (largeCutFactor μ) ^ P := hfac_pow

/-- **Uniform Large-Cut Key-Union Sum Bound**: for `2 ≤ n`, `2 ≤ K`, `2 * K ≤ P`, and
`0 < μ < 1 / 2`,
`∑ r ∈ Finset.Icc (keyCutCutoff n K P + 1) (n / 2), n.choose r *
ℙ[|keyUnion (prefixVertFinset n r)| ≤ ⌊μ P⌋₊] * exp (-(n - r) * K^2 / P)`
is at most `(2 * exp (-K^2 / (2 * P))) ^ n * (largeCutFactor μ) ^ P`.
-/
theorem large_cut_keyUnion_sum_le {n K P : ℕ} {μ : ℝ}
    (hn2 : 2 ≤ n) (hK2 : 2 ≤ K) (h2K : 2 * K ≤ P)
    (hμ0 : 0 < μ) (hμ_half : μ < 1 / 2) :
    (∑ r ∈ Finset.Icc (keyCutCutoff n K P + 1) (n / 2),
      (n.choose r : ℝ) *
        (keyRingAssignmentMeasure (Fin n) (Fin P) K).real
          {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ Nat.floor (μ * (P : ℝ))} *
        Real.exp (-((n - r : ℕ) : ℝ) * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ)))) ≤
      (2 * Real.exp (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ))))) ^ n *
        (largeCutFactor μ) ^ P := by
  have hfac_pos : 0 < largeCutFactor μ := by
    rw [largeCutFactor_def]
    exact mul_pos (Real.sqrt_pos.mpr hμ0) (Real.rpow_pos_of_pos (div_pos (Real.exp_pos 1) hμ0) _)
  set x : ℕ := Nat.floor (μ * (P : ℝ))
  by_cases hxK : x < K
  · have hzero : ∀ r ∈ Finset.Icc (keyCutCutoff n K P + 1) (n / 2),
        (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin P) K).real
            {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ x} *
          Real.exp (-((n - r : ℕ) : ℝ) * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ))) = 0 := by
      intro r hr
      obtain ⟨hr1, hr_half⟩ := Finset.mem_Icc.mp hr
      have hrn : r ≤ n := hr_half.trans (Nat.div_le_self n 2)
      have hpref_ne : (prefixVertFinset n r).Nonempty := by
        rw [← Finset.card_pos, card_prefixVertFinset hrn]; omega
      rw [keyRingAssignmentMeasure_real_card_keyUnion_le_eq_zero_of_lt
        (by simpa using (show K ≤ P by omega)) hpref_ne hxK, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero hzero]
    exact mul_nonneg (by positivity) (pow_nonneg hfac_pos.le P)
  push Not at hxK
  by_cases hempty : n / 2 < keyCutCutoff n K P + 1
  · rw [Finset.Icc_eq_empty (not_le.mpr hempty), Finset.sum_empty]
    exact mul_nonneg (by positivity) (pow_nonneg hfac_pos.le P)
  push Not at hempty
  have hcut_eq : keyCutCutoff n K P = P / K - 1 := by
    rw [keyCutCutoff_def] at hempty ⊢
    exact min_eq_left (by omega)
  have hPK_ge2 : 2 ≤ P / K := (Nat.le_div_iff_mul_le (by omega)).mpr h2K
  have hx_pos : 1 ≤ x := by omega
  have hx_le_μP : (x : ℝ) ≤ μ * (P : ℝ) := Nat.floor_le (by positivity)
  have hx_le_P : x ≤ P := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
    exact le_of_lt (by exact_mod_cast (show (x : ℝ) < (P : ℝ) by nlinarith))
  have hterm : ∀ r ∈ Finset.Icc (keyCutCutoff n K P + 1) (n / 2),
      (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin P) K).real
            {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ x} *
          Real.exp (-((n - r : ℕ) : ℝ) * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ))) ≤
        (n.choose r : ℝ) *
          ((Real.exp (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ))))) ^ n *
            (largeCutFactor μ) ^ P) := by
    intro r hr
    obtain ⟨hr_lo, hr_half⟩ := Finset.mem_Icc.mp hr
    have hrn : r ≤ n := hr_half.trans (Nat.div_le_self n 2)
    have hr_ge_PK : P / K ≤ r := by omega
    have hu := keyRingAssignmentMeasure_real_card_keyUnion_le
      (V := Fin n) (W := Fin P) (K := K) (x := x)
      (by simpa using (show 1 ≤ P by omega))
      (by simpa using (show K ≤ P by omega))
      (prefixVertFinset n r) (by simpa using hx_le_P)
    rw [Fintype.card_fin, card_prefixVertFinset hrn] at hu
    have hu_fac := large_cut_keyUnion_prod_le hK2 h2K hμ0 hμ_half hx_pos hx_le_μP hr_ge_PK
    have hexp_n : Real.exp (-((n - r : ℕ) : ℝ) * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ))) ≤
        (Real.exp (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ))))) ^ n := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub hrn]
      have hnr : (n : ℝ) / 2 ≤ (n : ℝ) - (r : ℝ) := by
        have : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
        linarith
      have h1 := mul_le_mul_of_nonneg_right hnr
        (show 0 ≤ (K : ℝ) ^ (2 : ℕ) / (P : ℝ) by positivity)
      have hrw : (n : ℝ) * (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ)))) =
          -((n : ℝ) / 2 * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ))) := by ring
      linarith
    calc (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin P) K).real
              {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ x} *
            Real.exp (-((n - r : ℕ) : ℝ) * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ)))
        = (n.choose r : ℝ) *
            (Real.exp (-((n - r : ℕ) : ℝ) * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ))) *
              (keyRingAssignmentMeasure (Fin n) (Fin P) K).real
                {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ x}) := by ring
      _ ≤ (n.choose r : ℝ) *
            ((Real.exp (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ))))) ^ n *
              (largeCutFactor μ) ^ P) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_n (hu.trans hu_fac) measureReal_nonneg (by positivity))
            (Nat.cast_nonneg _)
  calc (∑ r ∈ Finset.Icc (keyCutCutoff n K P + 1) (n / 2),
          (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin P) K).real
              {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ x} *
            Real.exp (-((n - r : ℕ) : ℝ) * ((K : ℝ) ^ (2 : ℕ) / (P : ℝ))))
      ≤ ∑ r ∈ Finset.Icc (keyCutCutoff n K P + 1) (n / 2),
          (n.choose r : ℝ) *
            ((Real.exp (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ))))) ^ n *
              (largeCutFactor μ) ^ P) :=
        Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.Icc (keyCutCutoff n K P + 1) (n / 2), (n.choose r : ℝ)) *
          ((Real.exp (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ))))) ^ n *
            (largeCutFactor μ) ^ P) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ n *
          ((Real.exp (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ))))) ^ n *
            (largeCutFactor μ) ^ P) :=
        mul_le_mul_of_nonneg_right
          (sum_choose_le_two_pow fun r hr ↦
            (Finset.mem_Icc.mp hr).2.trans (Nat.div_le_self n 2))
          (mul_nonneg (by positivity) (pow_nonneg hfac_pos.le P))
    _ = (2 * Real.exp (-((K : ℝ) ^ (2 : ℕ) / (2 * (P : ℝ))))) ^ n *
          (largeCutFactor μ) ^ P := by
        rw [mul_pow, mul_assoc]

/-- **Large-Cut Key-Union Sum Vanishing**: for any strongly admissible scaling `(K, P)`,
real constant `σ` with `∀ᶠ n, σ * n ≤ P_n`, and `μ ∈ (0, 1 / 2)` satisfying
`max (2 * (largeCutFactor μ) ^ σ) (largeCutFactor μ) < 1`,
`∑ r ∈ Finset.Icc (keyCutCutoff n K_n P_n + 1) (n / 2), n.choose r *
ℙ[|keyUnion| ≤ ⌊μ P_n⌋₊] * exp (-(n - r) * K_n^2 / P_n) → 0`. -/
theorem tendsto_large_cut_keyUnion_sum_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    {σ : ℝ} (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ))
    {μ : ℝ} (hμ0 : 0 < μ) (hμ_half : μ < 1 / 2)
    (hcond : max (2 * (largeCutFactor μ) ^ σ) (largeCutFactor μ) < 1) :
    Tendsto (fun n : ℕ ↦
      ∑ r ∈ Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2),
        (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
            {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ Nat.floor (μ * (P n : ℝ))} *
          Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))))
      atTop (nhds 0) := by
  obtain ⟨_, _, _, h2K_ev⟩ := IsStronglyAdmissibleKeyScaling.consequences hS
  have hfac_pos : 0 < largeCutFactor μ := by
    rw [largeCutFactor_def]
    exact mul_pos (Real.sqrt_pos.mpr hμ0) (Real.rpow_pos_of_pos (div_pos (Real.exp_pos 1) hμ0) _)
  have hc1 : 2 * (largeCutFactor μ) ^ σ < 1 := (le_max_left _ _).trans_lt hcond
  have hc2 : largeCutFactor μ < 1 := (le_max_right _ _).trans_lt hcond
  have hfacσ_pos : 0 < (largeCutFactor μ) ^ σ := Real.rpow_pos_of_pos hfac_pos σ
  have hgeom0 : Tendsto (fun n : ℕ ↦ (2 * (largeCutFactor μ) ^ σ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg zero_le_two hfacσ_pos.le) hc1
  refine squeeze_zero' ?_ ?_ hgeom0
  · filter_upwards with n
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2, hS.1.2, h2K_ev, hP_lin] with n hn2 hK2 h2Kn hPn
    have haux := large_cut_keyUnion_sum_le hn2 hK2 h2Kn hμ0 hμ_half
    refine haux.trans ?_
    have hexp_le1 : Real.exp (-((K n : ℝ) ^ (2 : ℕ) / (2 * (P n : ℝ)))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hnn : 0 ≤ (K n : ℝ) ^ (2 : ℕ) / (2 * (P n : ℝ)) := by positivity
      linarith
    have hpow_P : (largeCutFactor μ) ^ (P n) ≤ ((largeCutFactor μ) ^ σ) ^ n := by
      rw [← Real.rpow_natCast (largeCutFactor μ) (P n),
        ← Real.rpow_natCast ((largeCutFactor μ) ^ σ) n,
        ← Real.rpow_mul hfac_pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hfac_pos hc2.le hPn
    calc (2 * Real.exp (-((K n : ℝ) ^ (2 : ℕ) / (2 * (P n : ℝ))))) ^ n *
            (largeCutFactor μ) ^ (P n)
        ≤ (2 * 1) ^ n * ((largeCutFactor μ) ^ σ) ^ n :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) n) hpow_P
            (pow_nonneg hfac_pos.le _) (by positivity)
      _ = (2 * (largeCutFactor μ) ^ σ) ^ n := by rw [mul_one, ← mul_pow]

/-- **Large-Cut Connected-Component Sum Vanishing**: for any admissible scaling `(K, P)` with
`keyDeviationSeq K P → +∞`, `σ > 0` with `∀ᶠ n, σ * n ≤ P_n`, and any `μ > 0`,
`∑ r ∈ Finset.Icc (keyCutCutoff n K_n P_n + 1) (n / 2), n.choose r *
ℙ[inducedConnectedEvent] * exp (-(n - r) * (K_n / P_n) * (⌊μ P_n⌋₊ + 1)) → 0`. -/
theorem tendsto_large_cut_connected_sum_zero {K P : ℕ → ℕ}
    (hAdm : IsAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ))
    {μ : ℝ} (hμ0 : 0 < μ) :
    Tendsto (fun n : ℕ ↦
      ∑ r ∈ Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2),
        (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
            (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
          Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
            ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1)))
      atTop (nhds 0) := by
  have hK_top := tendsto_keySize_atTop_of_linear_pool hα hσ hP_lin
  have hgeom0 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' ?_ ?_ hgeom0
  · filter_upwards with n
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2,
      hK_top.eventually (eventually_ge_atTop (2 * Real.log 4 / μ))] with n hn2 hKn_big
    obtain ⟨hK1, hKP⟩ := hAdm.1 n (by omega)
    let _ := isProbabilityMeasure_keyRingAssignmentMeasure (Fin n)
      (W := Fin (P n)) (K := K n) (by simpa using hKP)
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprob_le1 : ∀ r : ℕ,
        (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
          (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) ≤ 1 := fun r ↦ by
      rw [← probReal_univ (μ := keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n))]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
    have hterm : ∀ r ∈ Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2),
        (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
            Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
              ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1)) ≤
          (n.choose r : ℝ) * (Real.exp (-μ * (K n : ℝ) / 2)) ^ n := by
      intro r hr
      have hr_half : r ≤ n / 2 := (Finset.mem_Icc.mp hr).2
      have hrn : r ≤ n := hr_half.trans (Nat.div_le_self n 2)
      have hf : μ * (P n : ℝ) ≤ (Nat.floor (μ * (P n : ℝ)) : ℝ) + 1 :=
        (Nat.lt_floor_add_one _).le
      have hexp_le : Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
            ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1)) ≤
          (Real.exp (-μ * (K n : ℝ) / 2)) ^ n := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub hrn]
        have hnr : (n : ℝ) / 2 ≤ (n : ℝ) - (r : ℝ) := by
          have : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
          linarith
        have h1 : ((n : ℝ) / 2) * (μ * (K n : ℝ)) ≤
            ((n : ℝ) - (r : ℝ)) * (((K n : ℝ) / (P n : ℝ)) *
              ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1)) := by
          have hm1 : μ * (K n : ℝ) ≤
              ((K n : ℝ) / (P n : ℝ)) * ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1) := by
            calc μ * (K n : ℝ) = ((K n : ℝ) / (P n : ℝ)) * (μ * (P n : ℝ)) := by
                  field_simp [hP_pos.ne']
              _ ≤ ((K n : ℝ) / (P n : ℝ)) * ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left hf (by positivity)
          exact mul_le_mul hnr hm1 (by positivity) (sub_nonneg.mpr (by exact_mod_cast hrn))
        linarith
      calc (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
                ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1))
          ≤ ((n.choose r : ℝ) * 1) * (Real.exp (-μ * (K n : ℝ) / 2)) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hprob_le1 r) (Nat.cast_nonneg _)) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ = (n.choose r : ℝ) * (Real.exp (-μ * (K n : ℝ) / 2)) ^ n := by ring
    have hbase_le : 2 * Real.exp (-μ * (K n : ℝ) / 2) ≤ 1 / 2 := by
      have hlog4 : Real.log 4 ≤ μ * (K n : ℝ) / 2 := by
        have := (div_le_iff₀ hμ0).mp hKn_big
        linarith
      have hexp_le4 : Real.exp (-μ * (K n : ℝ) / 2) ≤ (4 : ℝ)⁻¹ := by
        have h1 : -μ * (K n : ℝ) / 2 ≤ -Real.log 4 := by linarith
        calc Real.exp (-μ * (K n : ℝ) / 2)
            ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr h1
          _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
          _ = (4 : ℝ)⁻¹ := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc (∑ r ∈ Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2),
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
                ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1)))
        ≤ (∑ r ∈ Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2), (n.choose r : ℝ)) *
            (Real.exp (-μ * (K n : ℝ) / 2)) ^ n :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ n * (Real.exp (-μ * (K n : ℝ) / 2)) ^ n :=
          mul_le_mul_of_nonneg_right
            (sum_choose_le_two_pow fun r hr ↦
              (Finset.mem_Icc.mp hr).2.trans (Nat.div_le_self n 2))
            (by positivity)
      _ = (2 * Real.exp (-μ * (K n : ℝ) / 2)) ^ n := (mul_pow _ _ _).symm
      _ ≤ ((1 / 2 : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hbase_le n

/-- **Large-Component Cut Sum Vanishing (`keyCutCutoff n K_n P_n + 1 ≤ r ≤ n / 2`)**: under any
strongly admissible scaling `(K, P)` with `keyDeviationSeq K P → +∞` and `∀ᶠ n, σ * n ≤ P_n`
(`σ > 0`),
`∑ r ∈ Finset.Icc (keyCutCutoff n K_n P_n + 1) (n / 2), n.choose r *
ℙ[isolatedComponentEvent (prefixVertFinset n r)] → 0`. -/
theorem tendsto_large_cuts_sum_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      ∑ r ∈ Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2),
        (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
            (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)))
      atTop (nhds 0) := by
  obtain ⟨μ, hμ0, hμ_half, hcond⟩ := exists_largeCut_param hσ
  have hpD := tendsto_large_cut_keyUnion_sum_zero hS hP_lin hμ0 hμ_half hcond
  have hpC := tendsto_large_cut_connected_sum_zero hS.1 hα hσ hP_lin hμ0
  have hsum := hpD.add hpC
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards with n
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    obtain ⟨hK1, hKP⟩ := hS.1.1 n (by omega)
    have hpt : ∀ r ∈ Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2),
        (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)) ≤
          (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ Nat.floor (μ * (P n : ℝ))} *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) +
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
                ((Nat.floor (μ * (P n : ℝ)) : ℝ) + 1)) := by
      intro r hr
      have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2.trans (Nat.div_le_self n 2)
      have hpref_ne : (prefixVertFinset n r).Nonempty := by
        rw [← Finset.card_pos, card_prefixVertFinset hrn]
        have := (Finset.mem_Icc.mp hr).1
        omega
      have htwo := keyRingAssignmentMeasure_real_isolatedComponentEvent_le_two_piece
        (V := Fin n) (W := Fin (P n)) (K := K n)
        (by simpa using (show 1 ≤ P n by omega)) (by simpa using hKP)
        hpref_ne (Nat.floor (μ * (P n : ℝ)))
      rw [Fintype.card_fin, Fintype.card_fin, card_prefixVertFinset hrn] at htwo
      have hm := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (n.choose r))
      linarith
    exact (Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib

end LargeCuts

/-! ### 2. The Yağan–Makowski Connectivity Zero–One Law and Corollaries -/

section ConnectivityZeroOneLaw

/-- **Post-Reduction Disconnected-Without-Isolates Vanishing**: for any strongly admissible
key-ring scaling `(K, P)` with `keyDeviationSeq K P → +∞` and `∀ᶠ n, σ * n ≤ P_n` (`σ > 0`),
`(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
{G | ¬ G.Connected ∧ G.HasNoIsolatedVertices} → 0`.
-/
theorem tendsto_not_connected_inter_hasNoIsolatedVertices_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
        {G : SimpleGraph (Fin n) | ¬ G.Connected ∧ G.HasNoIsolatedVertices})
      atTop (nhds 0) := by
  obtain ⟨R, hR2, hmed⟩ := tendsto_medium_cuts_sum_zero hS hα hσ hP_lin
  have hsmall := tendsto_small_cuts_sum_zero hS hα R
  have hlarge := tendsto_large_cuts_sum_zero hS hα hσ hP_lin
  have hcut_top := tendsto_keyCutCutoff_atTop hS
  have h3 := (hsmall.add hmed).add hlarge
  rw [add_zero, add_zero] at h3
  refine squeeze_zero' (by filter_upwards with n; exact measureReal_nonneg) ?_ h3
  filter_upwards [eventually_ge_atTop 2,
    hcut_top.eventually (eventually_gt_atTop R)] with n hn2 hR_lt
  obtain ⟨_, hKP⟩ := hS.1.1 n (by omega)
  have hub := randomKeyGraphMeasure_real_not_connected_inter_hasNoIsolatedVertices_le
    (W := Fin (P n)) hn2 (by simpa using hKP)
  have hsub : Finset.Icc 2 (n / 2) ⊆
      (Finset.Icc 2 R ∪ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n))) ∪
        Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2) := by
    intro r hr
    obtain ⟨hr2, hr_half⟩ := Finset.mem_Icc.mp hr
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  refine hub.trans ?_
  calc (∑ r ∈ Finset.Icc 2 (n / 2), (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
            (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)))
      ≤ ∑ r ∈ (Finset.Icc 2 R ∪ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n))) ∪
          Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2),
          (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ((∑ r ∈ Finset.Icc 2 R,
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r))) +
          ∑ r ∈ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)),
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r))) +
          ∑ r ∈ Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2),
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)) := by
        have hd1 : Disjoint (Finset.Icc 2 R)
            (Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n))) :=
          Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
            have := (Finset.mem_Icc.mp hr1).2
            have := (Finset.mem_Icc.mp hr2).1
            omega
        have hd2 : Disjoint
            (Finset.Icc 2 R ∪ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)))
            (Finset.Icc (keyCutCutoff n (K n) (P n) + 1) (n / 2)) :=
          Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
            simp only [Finset.mem_union, Finset.mem_Icc] at hr1 hr2
            omega
        rw [Finset.sum_union hd2, Finset.sum_union hd1]

/-- **One-Law for Connectivity in Random Key Graphs**: for any admissible key-ring scaling
`(K, P)` with `keyDeviationSeq K P → +∞` and linear pool lower bound `∀ᶠ n, σ * n ≤ P_n`
(`σ > 0`),
`(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real {G | G.Connected} → 1`. -/
theorem tendsto_randomKeyGraphMeasure_connected_one {K P : ℕ → ℕ}
    (hAdm : IsAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
        {G : SimpleGraph (Fin n) | G.Connected})
      atTop (nhds 1) := by
  obtain ⟨K', P', hS', hle, hα'⟩ := exists_stronglyAdmissibleKeyScaling_le hAdm hα hσ hP_lin
  have hP'_eq : ∀ᶠ n : ℕ in atTop, P' n = P n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    exact (hle n hn1).2
  have hP'_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P' n : ℝ) := by
    filter_upwards [hP_lin, hP'_eq] with n hPn heq
    rwa [heq]
  have hiso1 := tendsto_randomKeyGraphMeasure_hasNoIsolatedVertices_one hS'.1.1 hα'
  have hgap0 := tendsto_not_connected_inter_hasNoIsolatedVertices_zero hS' hα' hσ hP'_lin
  have hconn_K' : Tendsto (fun n : ℕ ↦
      (randomKeyGraphMeasure (Fin n) (Fin (P' n)) (K' n)).real
        {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 1) := by
    have h1_sub : Tendsto (fun n : ℕ ↦
        1 - (randomKeyGraphMeasure (Fin n) (Fin (P' n)) (K' n)).real
          {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 0) := by
      have h1_iso : Tendsto (fun n : ℕ ↦
          1 - (randomKeyGraphMeasure (Fin n) (Fin (P' n)) (K' n)).real
            {G : SimpleGraph (Fin n) | G.HasNoIsolatedVertices}) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hiso1
      have hsum0 := hgap0.add h1_iso
      rw [add_zero] at hsum0
      refine hsum0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      obtain ⟨_, hK'P'⟩ := hS'.1.1 n (by omega)
      exact (one_sub_randomKeyGraphMeasure_real_connected_eq
        (V := Fin n) (W := Fin (P' n)) (K := K' n) (by simpa using hn2)
        (by simpa using hK'P')).symm
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconn_K' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    obtain ⟨hK'le, hP'eq⟩ := hle n hn1
    obtain ⟨_, hKP⟩ := hAdm.1 n hn1
    rw [hP'eq]
    exact randomKeyGraphMeasure_real_mono_of_isUpperSet hK'le (by simpa using hKP)
      fun _ _ hleG hconn ↦ hconn.mono hleG
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    obtain ⟨_, hKP⟩ := hAdm.1 n hn1
    let _ := isProbabilityMeasure_randomKeyGraphMeasure (Fin n)
      (W := Fin (P n)) (K := K n) (by simpa using hKP)
    rw [← probReal_univ (μ := randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n))]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)

/-- **Yağan–Makowski Connectivity Zero–One Law**: for any admissible key-ring scaling `(K, P)`:
1. (**Zero-law**) if `keyDeviationSeq K P → -∞`, then
   `(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real {G | G.Connected} → 0`;
2. (**One-law**) if `keyDeviationSeq K P → +∞` and `∃ σ > 0, ∀ᶠ n, σ * n ≤ P_n`, then
   `(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real {G | G.Connected} → 1`. -/
theorem tendsto_randomKeyGraphMeasure_connected_zero_one {K P : ℕ → ℕ}
    (hAdm : IsAdmissibleKeyScaling K P) :
    (Tendsto (keyDeviationSeq K P) atTop atBot →
      Tendsto (fun n : ℕ ↦
        (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
          {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 0)) ∧
    ((∃ σ : ℝ, 0 < σ ∧ ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) →
      Tendsto (keyDeviationSeq K P) atTop atTop →
      Tendsto (fun n : ℕ ↦
        (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
          {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 1)) :=
  ⟨tendsto_randomKeyGraphMeasure_connected_zero hAdm.1,
    fun ⟨_, hσ, hP_lin⟩ hα ↦ tendsto_randomKeyGraphMeasure_connected_one hAdm hα hσ hP_lin⟩

/-- **Single-Key (`K = 1`) Strong Connectivity Zero–One Law**: for any pool sequence `P : ℕ → ℕ`
with `∀ n ≥ 1, 1 ≤ P n`:
1. if `∀ᶠ n, P n = 1`, then
   `(randomKeyGraphMeasure (Fin n) (Fin (P n)) 1).real {G | G.Connected} → 1`;
2. if `∀ᶠ n, 2 ≤ P n`, then
   `(randomKeyGraphMeasure (Fin n) (Fin (P n)) 1).real {G | G.Connected} → 0`.
-/
theorem tendsto_randomKeyGraphMeasure_connected_one_key {P : ℕ → ℕ} :
    ((∀ᶠ n : ℕ in atTop, P n = 1) →
      Tendsto (fun n : ℕ ↦
        (randomKeyGraphMeasure (Fin n) (Fin (P n)) 1).real
          {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 1)) ∧
    ((∀ᶠ n : ℕ in atTop, 2 ≤ P n) →
      Tendsto (fun n : ℕ ↦
        (randomKeyGraphMeasure (Fin n) (Fin (P n)) 1).real
          {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 0)) := by
  refine ⟨fun h1 ↦ tendsto_const_nhds.congr' ?_, fun h2 ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1, h1] with n hn1 hPn
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [randomKeyGraphMeasure_real_connected_one (by simp [hPn])]
    simp [hPn]
  · have hhalf0 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ (n - 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ)) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B ↦ by
          filter_upwards [eventually_ge_atTop (B + 1)] with n hn; omega
      exact h1.comp hsub
    refine squeeze_zero' (by filter_upwards with n; exact measureReal_nonneg) ?_ hhalf0
    filter_upwards [eventually_ge_atTop 1, h2] with n hn1 hPn2
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [randomKeyGraphMeasure_real_connected_one (by simp; omega), Fintype.card_fin,
      Fintype.card_fin, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hPn2)) _

/-- **Blackburn–Gerke Multiplicative-Threshold Corollary**: for any admissible scaling `(K, P)`
whose scaled edge-density ratio `n * K_n^2 / (P_n * log n)` converges to `c : ℝ`:
1. if `c < 1`, then `(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real {G | G.Connected} → 0`;
2. if `1 < c` and `∃ σ > 0, ∀ᶠ n, σ * n ≤ P_n`, then
   `(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real {G | G.Connected} → 1`. -/
theorem tendsto_randomKeyGraphMeasure_connected_blackburn_gerke {K P : ℕ → ℕ} {c : ℝ}
    (hAdm : IsAdmissibleKeyScaling K P)
    (hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (K n : ℝ) ^ (2 : ℕ) / ((P n : ℝ) * Real.log (n : ℝ))) atTop (nhds c)) :
    (c < 1 →
      Tendsto (fun n : ℕ ↦
        (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
          {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 0)) ∧
    (1 < c → (∃ σ : ℝ, 0 < σ ∧ ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) →
      Tendsto (fun n : ℕ ↦
        (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
          {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 1)) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun hc1 ↦ ?_, fun hc1 ⟨σ, hσ, hP_lin⟩ ↦ ?_⟩
  · refine tendsto_randomKeyGraphMeasure_connected_zero hAdm.1 ?_
    let mid : ℝ := (c + 1) / 2
    have hmid_lt1 : mid < 1 := by dsimp only [mid]; linarith
    have hmid_gt : c < mid := by dsimp only [mid]; linarith
    refine Filter.tendsto_atBot.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop 2,
      hlim.eventually (Iio_mem_nhds hmid_gt),
      hlog_top.eventually (eventually_ge_atTop (max 1 (B / (mid - 1))))]
      with n hn2 hrat hlogB
    obtain ⟨hK1, hKP⟩ := hAdm.1 n (by omega)
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one
      ((le_max_left _ _).trans hlogB)
    have hlog_ge : B / (mid - 1) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlogB
    have h1 : (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) < mid * Real.log (n : ℝ) := by
      have := (div_lt_iff₀ (mul_pos hP_pos hlog_pos)).mp hrat
      calc (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))
          = ((n : ℝ) * (K n : ℝ) ^ (2 : ℕ)) / (P n : ℝ) := ( mul_div_assoc _ _ _ ).symm
        _ < (mid * ((P n : ℝ) * Real.log (n : ℝ))) / (P n : ℝ) :=
            div_lt_div_of_pos_right this hP_pos
        _ = mid * Real.log (n : ℝ) := by field_simp [hP_pos.ne']
    have h2 : (mid - 1) * Real.log (n : ℝ) ≤ B := by
      have hneg : mid - 1 < 0 := by linarith
      have hm := mul_le_mul_of_nonpos_left hlog_ge hneg.le
      rw [mul_div_cancel₀ _ hneg.ne] at hm
      exact hm
    rw [keyDeviationSeq_def]
    linarith
  · refine tendsto_randomKeyGraphMeasure_connected_one hAdm ?_ hσ hP_lin
    let mid : ℝ := (c + 1) / 2
    have hmid_gt1 : 1 < mid := by dsimp only [mid]; linarith
    have hmid_lt : mid < c := by dsimp only [mid]; linarith
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop 2,
      hlim.eventually (Ioi_mem_nhds hmid_lt),
      hlog_top.eventually (eventually_ge_atTop (max 1 (B / (mid - 1))))]
      with n hn2 hrat hlogB
    obtain ⟨hK1, hKP⟩ := hAdm.1 n (by omega)
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one
      ((le_max_left _ _).trans hlogB)
    have hlog_ge : B / (mid - 1) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlogB
    have h1 : mid * Real.log (n : ℝ) < (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) := by
      have := (lt_div_iff₀ (mul_pos hP_pos hlog_pos)).mp hrat
      calc mid * Real.log (n : ℝ)
          = (mid * ((P n : ℝ) * Real.log (n : ℝ))) / (P n : ℝ) := by field_simp [hP_pos.ne']
        _ < ((n : ℝ) * (K n : ℝ) ^ (2 : ℕ)) / (P n : ℝ) :=
            div_lt_div_of_pos_right this hP_pos
        _ = (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) := mul_div_assoc _ _ _
    have h2 : B ≤ (mid - 1) * Real.log (n : ℝ) := by
      have hpos : 0 < mid - 1 := by linarith
      have hm := mul_le_mul_of_nonneg_left hlog_ge hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at hm
    rw [keyDeviationSeq_def]
    linarith

end ConnectivityZeroOneLaw

end SimpleGraph
