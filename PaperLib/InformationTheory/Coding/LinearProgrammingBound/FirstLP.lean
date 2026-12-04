module

public import PaperLib.InformationTheory.Coding.KrawtchoukPositivity
public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.PlotkinRate
public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.TridiagonalPerron

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# The Navon–Samorodnitsky / MRRW1 / Aaltonen First Linear Programming Bound

This module completes the Navon–Samorodnitsky / McEliece–Rodemich–Rumsey–Welch / Aaltonen first
linear-programming bound for arbitrary real alphabet parameters $q \ge 2$ and specializes it to
finite alphabets via `TauCeti.hamming_krawtchouk_positivity` and `CodingTheory.plotkin_rate_bound`.

## Main declarations

* `Real.exists_krawtchouk_lp1_poly`: Navon–Samorodnitsky polynomial with nonnegative Krawtchouk
  coefficients (`c 0 = 1`, `0 ≤ c r`), uniform flat-window Rayleigh bound
  `x₁ / n ≤ lp1Arg q (t / n) + 5 / √n`, and Cauchy–Schwarz zero-evaluation bound.
* `Real.exists_krawtchouk_lp1_asymptotic`: asymptotic first LP feasible polynomial family for every
  real `q ≥ 2` and `0 < δ < (q - 1) / q`.
* `CodingTheory.card_le_of_krawtchouk_lp`, `CodingTheory.natCard_le_of_krawtchouk_lp`:
  finite-length Delsarte linear-programming cardinality bounds via
  `TauCeti.hamming_krawtchouk_positivity`.
* `CodingTheory.aaltonen_lp1_rate_bound`: Aaltonen's asymptotic first LP rate bound for every
  finite alphabet (`2 ≤ Fintype.card α`) across all `0 ≤ δ ≤ (q - 1) / q`.
* `CodingTheory.card_singleParityCheckCode_fin_three_eq_krawtchouk_lp`,
  `CodingTheory.aaltonen_lp1_rate_bound_binary_repetition_witness`,
  `CodingTheory.aaltonen_lp1_rate_bound_univ_zero_witness`: tightness and non-vacuity witnesses.
-/

@[expose] public section

open Filter Finset Set

namespace Real

/-! ### 1. Navon–Samorodnitsky LP1 Polynomial -/

section NavonSamorodnitskyPoly

/-- **Navon–Samorodnitsky first LP polynomial**: for every real `q ≥ 2`, `1 ≤ n`, and `t < n`,
there exist a cutoff `x₁ ≤ (lp1Arg q (t / n) + 5 / √n) * n` and nonnegative Krawtchouk
coefficients `c : Fin (n + 1) → ℝ` with `c 0 = 1` such that `∑ r, c r * K_r(w) ≤ 0` for all
`x₁ + 1 ≤ w ≤ n` and `∑ r, c r * K_r(0) ≤ (n + 1) * ∑ k ≤ t, n.choose k * (q - 1)^k`. -/
theorem exists_krawtchouk_lp1_poly {q : ℝ} (hq : 2 ≤ q) {n t : ℕ} (hn : 1 ≤ n) (htn : t < n) :
    ∃ x₁ : ℝ, x₁ / (n : ℝ) ≤ lp1Arg q ((t : ℝ) / n) + 5 / sqrt n ∧
      ∃ c : Fin (n + 1) → ℝ, c 0 = 1 ∧ (∀ r, 0 ≤ c r) ∧
        (∀ w : ℕ, x₁ + 1 ≤ (w : ℝ) → w ≤ n →
          ∑ r : Fin (n + 1), c r * krawtchoukEval q n r.val w ≤ 0) ∧
        ∑ r : Fin (n + 1), c r * krawtchoukEval q n r.val 0 ≤
          ((n : ℝ) + 1) * ∑ k ∈ Finset.range (t + 1), (n.choose k : ℝ) * (q - 1) ^ k := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨v, lam, hv_pos, hv_norm, hlam_nn, heig, hlam_max⟩ :=
    exists_pos_eigenvector_krawtchoukTruncMatrix hq htn
  set x₁ : ℝ := ((q - 1) * (n : ℝ) - lam) / q
  have hx1_bound : x₁ / (n : ℝ) ≤ lp1Arg q ((t : ℝ) / n) + 5 / sqrt n :=
    x1_div_le_lp1Arg_add_five_div_sqrt hq hn htn hlam_nn hlam_max
  set b_t : ℝ := sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ) * (q - 1))
  have hbt_pos : 0 < b_t := by
    refine sqrt_pos.mpr ?_
    have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htn
    have hq_sub : 0 < q - 1 := by linarith
    positivity
  have hwt1_pos : 0 < krawtchoukNormWeight q n (t + 1) := krawtchoukNormWeight_pos hq1 htn
  let α : ℝ := v ⟨t, Nat.lt_succ_self t⟩ * b_t / (q * krawtchoukNormWeight q n (t + 1))
  have hα_nn : 0 ≤ α := div_nonneg (mul_nonneg (hv_pos _).le hbt_pos.le)
    (mul_pos hq0 hwt1_pos).le
  let a : Fin (t + 1) → ℝ := fun k ↦ v k / krawtchoukNormWeight q n k.val
  have ha_nn : ∀ k : Fin (t + 1), 0 ≤ a k := fun k ↦
    div_nonneg (hv_pos k).le (krawtchoukNormWeight_pos hq1 (by omega)).le
  let c : Fin (n + 1) → ℝ := fun r ↦
    α * (∑ k : Fin (t + 1), a k * krawtchoukKreinCoeff q n k.val (t + 1) r.val) +
      ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), a i * a j * krawtchoukKreinCoeff q n i.val j.val r.val
  have hc_nn : ∀ r, 0 ≤ c r := fun r ↦ by
    refine add_nonneg (mul_nonneg hα_nn (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (ha_nn k) (krawtchoukKreinCoeff_nonneg hq _ _ _ _)))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (ha_nn i) (ha_nn j)) (krawtchoukKreinCoeff_nonneg hq _ _ _ _))
  have hc0 : c 0 = 1 := by
    dsimp [c]
    have hfirst : ∑ k : Fin (t + 1), a k * krawtchoukKreinCoeff q n k.val (t + 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.val ≠ t + 1 := by omega
      rw [krawtchoukKreinCoeff_zero_right, ite_eq_right hne, mul_zero]
    have hsecond :
        ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), a i * a j * krawtchoukKreinCoeff q n i.val j.val 0 =
          1 := by
      have hdiag : ∀ i : Fin (t + 1),
          (∑ j : Fin (t + 1), a i * a j * krawtchoukKreinCoeff q n i.val j.val 0) = v i ^ 2 := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [krawtchoukKreinCoeff_zero_right, ite_eq_left rfl,
            ← krawtchoukNormWeight_sq hq1.le n i.val]
          have hwi : krawtchoukNormWeight q n i.val ≠ 0 :=
            (krawtchoukNormWeight_pos hq1 (by omega)).ne'
          dsimp [a]; field_simp [hwi]
        · intro j _ hji
          have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
          rw [krawtchoukKreinCoeff_zero_right, ite_eq_right hne, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hdiag]; exact hv_norm
    rw [hfirst, mul_zero, zero_add, hsecond]
  let g : ℕ → ℝ := fun w ↦ ∑ k : Fin (t + 1), v k * krawtchoukOrtho q n k.val w
  have hexpand : ∀ w : ℕ, w ≤ n →
      ∑ r : Fin (n + 1), c r * krawtchoukEval q n r.val w = (x₁ + 1 - (w : ℝ)) * g w ^ 2 := by
    intro w hw
    have hg_eval : g w = ∑ k : Fin (t + 1), a k * krawtchoukEval q n k.val w := by
      dsimp [g, a]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [krawtchoukOrtho_def]; ring
    have hlin := krawtchoukOrtho_weighted_linear_eq hq1 htn heig hw
    change (x₁ - (w : ℝ)) * g w =
      (v ⟨t, Nat.lt_succ_self t⟩ * b_t / q) * krawtchoukOrtho q n (t + 1) w at hlin
    have hF_split : (x₁ + 1 - (w : ℝ)) * g w ^ 2 =
        (v ⟨t, Nat.lt_succ_self t⟩ * b_t / q) * g w * krawtchoukOrtho q n (t + 1) w +
          g w ^ 2 := by
      calc
        (x₁ + 1 - (w : ℝ)) * g w ^ 2 = ((x₁ - (w : ℝ)) * g w) * g w + g w ^ 2 := by ring
        _ = ((v ⟨t, Nat.lt_succ_self t⟩ * b_t / q) * krawtchoukOrtho q n (t + 1) w) * g w +
              g w ^ 2 := by rw [hlin]
        _ = (v ⟨t, Nat.lt_succ_self t⟩ * b_t / q) * g w * krawtchoukOrtho q n (t + 1) w +
              g w ^ 2 := by ring
    have hpart1 :
        ∑ r : Fin (n + 1),
            (α * ∑ k : Fin (t + 1), a k * krawtchoukKreinCoeff q n k.val (t + 1) r.val) *
              krawtchoukEval q n r.val w =
          (v ⟨t, Nat.lt_succ_self t⟩ * b_t / q) * g w * krawtchoukOrtho q n (t + 1) w := by
      calc
        ∑ r : Fin (n + 1),
            (α * ∑ k : Fin (t + 1), a k * krawtchoukKreinCoeff q n k.val (t + 1) r.val) *
              krawtchoukEval q n r.val w
            = α * ∑ k : Fin (t + 1), a k *
                ∑ r ∈ Finset.range (n + 1),
                  krawtchoukKreinCoeff q n k.val (t + 1) r * krawtchoukEval q n r w := by
                simp_rw [mul_assoc, ← Finset.mul_sum]
                congr 1
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp_rw [mul_assoc, ← Finset.mul_sum]
                congr 1
                exact Fin.sum_univ_eq_sum_range (fun r ↦
                  krawtchoukKreinCoeff q n k.val (t + 1) r * krawtchoukEval q n r w) (n + 1)
        _ = α * ∑ k : Fin (t + 1), a k *
              (krawtchoukEval q n k.val w * krawtchoukEval q n (t + 1) w) := by
              refine congrArg (α * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
              rw [← krawtchoukEval_mul_krawtchoukEval q k.val (t + 1) hw]
        _ = (v ⟨t, Nat.lt_succ_self t⟩ * b_t / q) * g w * krawtchoukOrtho q n (t + 1) w := by
              rw [hg_eval, krawtchoukOrtho_def]; dsimp [α]
              simp_rw [← mul_assoc, ← Finset.sum_mul]; ring
    have hpart2 :
        ∑ r : Fin (n + 1),
            (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
              a i * a j * krawtchoukKreinCoeff q n i.val j.val r.val) *
              krawtchoukEval q n r.val w = g w ^ 2 := by
      calc
        ∑ r : Fin (n + 1),
            (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
              a i * a j * krawtchoukKreinCoeff q n i.val j.val r.val) *
              krawtchoukEval q n r.val w
            = ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), a i * a j *
                ∑ r ∈ Finset.range (n + 1),
                  krawtchoukKreinCoeff q n i.val j.val r * krawtchoukEval q n r w := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Fin.sum_univ_eq_sum_range (fun r ↦
                  a i * a j * krawtchoukKreinCoeff q n i.val j.val r * krawtchoukEval q n r w),
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
              (a i * krawtchoukEval q n i.val w) * (a j * krawtchoukEval q n j.val w) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← krawtchoukEval_mul_krawtchoukEval q i.val j.val hw]; ring
        _ = g w ^ 2 := by rw [← Finset.sum_mul_sum, hg_eval, sq]
    dsimp [c]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hpart1, hpart2, ← hF_split]
  refine ⟨x₁, hx1_bound, c, hc0, hc_nn, fun w hwx hwn ↦ ?_, ?_⟩
  · rw [hexpand w hwn]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · have h0_eq := hexpand 0 (Nat.zero_le n)
    rw [Nat.cast_zero, sub_zero] at h0_eq
    have hx1_lt_n : x₁ + 1 ≤ (n : ℝ) + 1 := by
      have : x₁ ≤ (n : ℝ) := by
        dsimp [x₁]
        have hq2' : (q - 1) * (n : ℝ) ≤ q * (n : ℝ) := by nlinarith
        rw [div_le_iff₀ hq0]; linarith
      linarith
    have hg0_eq : g 0 = ∑ k : Fin (t + 1), v k * krawtchoukNormWeight q n k.val := by
      dsimp [g]; exact Finset.sum_congr rfl fun k _ ↦ by rw [krawtchoukOrtho_zero_wt hq1.le]
    have hcs : g 0 ^ 2 ≤ ∑ k ∈ Finset.range (t + 1), (n.choose k : ℝ) * (q - 1) ^ k := by
      rw [hg0_eq]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v
        (fun k : Fin (t + 1) ↦ krawtchoukNormWeight q n k.val)
      rw [hv_norm, one_mul] at hsq
      refine hsq.trans_eq ?_
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ krawtchoukNormWeight q n k ^ 2)]
      exact Finset.sum_congr rfl fun k _ ↦ krawtchoukNormWeight_sq hq1.le n k
    have hF0_ge1 : 1 ≤ (x₁ + 1) * g 0 ^ 2 := by
      rw [← h0_eq]
      calc
        (1 : ℝ) = c 0 * krawtchoukEval q n (0 : Fin (n + 1)).val 0 := by simp [hc0]
        _ ≤ ∑ r : Fin (n + 1), c r * krawtchoukEval q n r.val 0 :=
          Finset.single_le_sum
            (f := fun r : Fin (n + 1) ↦ c r * krawtchoukEval q n r.val 0)
            (fun r _ ↦ mul_nonneg (hc_nn r) (by rw [krawtchoukEval_zero_wt]; positivity))
            (Finset.mem_univ 0)
    have hx1_pos : 0 < x₁ + 1 := by
      by_contra hle
      push Not at hle
      have hprod : (x₁ + 1) * g 0 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
      linarith
    rw [h0_eq]
    exact (mul_le_mul_of_nonneg_left hcs hx1_pos.le).trans
      (mul_le_mul_of_nonneg_right hx1_lt_n (Finset.sum_nonneg fun k _ ↦ by positivity))

end NavonSamorodnitskyPoly

/-! ### 2. Asymptotic First LP Feasible Polynomial Family -/

section AsymptoticLP1

private lemma tendsto_logb_add_one_div {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ logb q ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
  have hlogq : 0 < log q := log_pos hq
  have hsqrt : Tendsto (fun n : ℕ ↦ (2 / log q) * sqrt ((n : ℝ) + 1) / (n : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 / log q) * sqrt (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2))
        atTop (nhds ((2 / log q) * sqrt (0 + 0))) := by
      refine tendsto_const_nhds.mul (Continuous.tendsto continuous_sqrt _ |>.comp ?_)
      exact ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide) |>.comp
          tendsto_natCast_atTop_atTop)))
    simp only [add_zero, sqrt_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hid : 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 = ((n : ℝ) + 1) / (n : ℝ) ^ 2 := by
      field_simp [hn0.ne']
    rw [hid, sqrt_div (by positivity), sqrt_sq hn0.le]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (logb_nonneg hq (by linarith)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hy : 0 < sqrt ((n : ℝ) + 1) := sqrt_pos.mpr (by positivity)
    have hlog_le : log ((n : ℝ) + 1) ≤ 2 * sqrt ((n : ℝ) + 1) := by
      have hsq : ((n : ℝ) + 1) = sqrt ((n : ℝ) + 1) ^ 2 := (sq_sqrt (by positivity)).symm
      have hlog_eq : log ((n : ℝ) + 1) = 2 * log (sqrt ((n : ℝ) + 1)) := by
        nth_rw 1 [hsq]; rw [log_pow]; push_cast; ring
      linarith [log_le_sub_one_of_pos hy]
    rw [logb]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    calc
      log ((n : ℝ) + 1) / log q ≤ (2 * sqrt ((n : ℝ) + 1)) / log q :=
        div_le_div_of_nonneg_right hlog_le hlogq.le
      _ = (2 / log q) * sqrt ((n : ℝ) + 1) := by ring

/-- **Asymptotic first LP feasible polynomial family**: for every real `q ≥ 2`, every
`0 < δ < (q - 1) / q`, and every `ε > 0`, for all sufficiently large `n` there exist nonnegative
Krawtchouk coefficients `c : Fin (n + 1) → ℝ` with `0 < c 0`, nonpositive polynomial values on
`[δ n, n]`, and `logb q (f(0) / c 0) / n ≤ Real.lp1Bound q δ + ε`. -/
theorem exists_krawtchouk_lp1_asymptotic {q δ : ℝ} (hq : 2 ≤ q) (hδ0 : 0 < δ)
    (hδq : δ < (q - 1) / q) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∃ c : Fin (n + 1) → ℝ, 0 < c 0 ∧ (∀ j, 0 ≤ c j) ∧
        (∀ w : ℕ, δ * (n : ℝ) ≤ (w : ℝ) → w ≤ n →
          ∑ j : Fin (n + 1), c j * krawtchoukEval q n j.val w ≤ 0) ∧
        logb q ((∑ j : Fin (n + 1), c j * krawtchoukEval q n j.val 0) / c 0) / (n : ℝ) ≤
          lp1Bound q δ + ε := by
  intro ε hε
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hthresh_lt1 : (q - 1) / q < 1 := (div_lt_one hq0).mpr (by linarith)
  have hthresh_eq : (q - 1) / q = 1 - 1 / q := by field_simp [hq0.ne']
  set ρ₀ : ℝ := lp1Arg q δ
  have hδ_mem : δ ∈ Icc 0 ((q - 1) / q) := ⟨hδ0.le, hδq.le⟩
  have hρ₀_lt : ρ₀ < (q - 1) / q := by
    rw [← lp1Arg_zero q]
    exact lp1Arg_strictAntiOn hq1 ⟨le_rfl, (div_nonneg (by linarith) hq0.le)⟩ hδ_mem hδ0
  have hρ₀_pos : 0 < ρ₀ := by
    rw [← lp1Arg_plotkinThreshold hq1.le]
    exact lp1Arg_strictAntiOn hq1 hδ_mem ⟨div_nonneg (by linarith) hq0.le, le_rfl⟩ hδq
  have hcont_H : ContinuousAt (qaryEntropyReal q) ρ₀ :=
    (qaryEntropyReal_continuous q).continuousAt
  obtain ⟨η, hη_pos, hη_spec⟩ := Metric.continuousAt_iff.mp hcont_H (ε / 2) (by positivity)
  set ρ'' : ℝ := min ((ρ₀ + (q - 1) / q) / 2) (ρ₀ + η / 2)
  have hρ₀_lt_ρ'' : ρ₀ < ρ'' := lt_min (by linarith) (by linarith)
  have hρ''_lt_thresh : ρ'' < (q - 1) / q := (min_le_left _ _).trans_lt (by linarith)
  have hH_ρ'' : qaryEntropyReal q ρ'' < lp1Bound q δ + ε / 2 := by
    have hle_eta : ρ'' ≤ ρ₀ + η / 2 := min_le_right _ _
    have hdist : dist ρ'' ρ₀ < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hρ₀_lt_ρ'')]; linarith
    have hd := hη_spec hdist
    rw [Real.dist_eq, abs_lt] at hd
    rw [lp1Bound_def]; linarith
  set ρ' : ℝ := (ρ₀ + ρ'') / 2
  have hρ₀_lt_ρ' : ρ₀ < ρ' := by dsimp [ρ']; linarith
  have hρ'_lt_ρ'' : ρ' < ρ'' := by dsimp [ρ']; linarith
  have hgap_pos : 0 < δ - lp1Arg q ρ' := by
    have hinvol : lp1Arg q ρ₀ = δ := lp1Arg_invol hq1 hδ_mem
    rw [← hinvol, sub_pos]
    exact lp1Arg_strictAntiOn hq1 ⟨hρ₀_pos.le, hρ₀_lt.le⟩
      ⟨by linarith, hρ'_lt_ρ''.le.trans hρ''_lt_thresh.le⟩ hρ₀_lt_ρ'
  set gap : ℝ := δ - lp1Arg q ρ'
  have hsqrt_tend : Tendsto (fun n : ℕ ↦ 6 / sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_tend : Tendsto (fun n : ℕ ↦ logb q ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_logb_add_one_div hq1
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hsqrt_tend (Iio_mem_nhds hgap_pos),
    hlog_tend (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
    hinv_tend (Iic_mem_nhds (sub_pos.mpr hρ'_lt_ρ''))] with
    n hn1 hgap_n hlog_n hinv_n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt_le : 1 / (n : ℝ) ≤ 1 / sqrt n := by
    refine div_le_div_of_nonneg_left zero_le_one (sqrt_pos.mpr hn0) ?_
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hsq : (sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [sq_sqrt hn0.le]; nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) hn0.le hsq
  set t : ℕ := Nat.floor (ρ' * (n : ℝ)) + 1
  have ht_ge : ρ' ≤ (t : ℝ) / n := by
    rw [le_div_iff₀ hn0]
    exact_mod_cast (Nat.lt_floor_add_one (ρ' * (n : ℝ))).le
  have ht_le : (t : ℝ) / n ≤ ρ'' := by
    have hfl : (Nat.floor (ρ' * (n : ℝ)) : ℝ) ≤ ρ' * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hn0.le)
    have hdiv : (t : ℝ) / n ≤ ρ' + 1 / (n : ℝ) := by
      dsimp [t]; push_cast
      calc
        ((Nat.floor (ρ' * (n : ℝ)) : ℝ) + 1) / n ≤ (ρ' * (n : ℝ) + 1) / n :=
          div_le_div_of_nonneg_right (by linarith) hn0.le
        _ = ρ' + 1 / (n : ℝ) := by field_simp [hn0.ne']
    exact hdiv.trans (by linarith [Set.mem_Iic.mp hinv_n])
  have ht_lt_n : t < n := by
    have hlt1 : (t : ℝ) / n < 1 := ht_le.trans_lt (hρ''_lt_thresh.trans hthresh_lt1)
    exact_mod_cast (div_lt_one hn0).mp hlt1
  obtain ⟨x₁, hx1_bound, c, hc0, hc_nn, hpoly_le, hpoly_0⟩ :=
    exists_krawtchouk_lp1_poly hq hn1 ht_lt_n
  have harg_le : lp1Arg q ((t : ℝ) / n) ≤ lp1Arg q ρ' :=
    (lp1Arg_strictAntiOn hq1).antitoneOn
      ⟨by linarith, hρ'_lt_ρ''.le.trans hρ''_lt_thresh.le⟩
      ⟨by positivity, ht_le.trans hρ''_lt_thresh.le⟩ ht_ge
  have hx1_le_delta : x₁ + 1 ≤ δ * (n : ℝ) := by
    have h56 : (x₁ + 1) / (n : ℝ) ≤ lp1Arg q ((t : ℝ) / n) + 6 / sqrt n := by
      calc
        (x₁ + 1) / (n : ℝ) = x₁ / (n : ℝ) + 1 / (n : ℝ) := by ring
        _ ≤ lp1Arg q ((t : ℝ) / n) + 5 / sqrt n + 1 / sqrt n :=
          add_le_add hx1_bound hsqrt_le
        _ = lp1Arg q ((t : ℝ) / n) + 6 / sqrt n := by ring
    have hlt_delta : (x₁ + 1) / (n : ℝ) ≤ δ := by
      have h6_lt : 6 / sqrt (n : ℝ) < gap := Set.mem_Iio.mp hgap_n
      dsimp [gap] at h6_lt; linarith
    exact (div_le_iff₀ hn0).mp hlt_delta
  refine ⟨c, by linarith, hc_nn, fun w hdw hwn ↦ hpoly_le w (hx1_le_delta.trans hdw) hwn, ?_⟩
  have hball := sum_choose_mul_rpow_le_qaryEntropyReal hq1 hn1 ht_lt_n.le
    (by rw [← hthresh_eq]; exact ht_le.trans hρ''_lt_thresh.le)
  have hH_le : qaryEntropyReal q ((t : ℝ) / n) ≤ qaryEntropyReal q ρ'' := by
    refine (qaryEntropyReal_strictMonoOn hq1).monotoneOn ?_ ?_ ht_le
    · rw [← hthresh_eq]; exact ⟨by positivity, ht_le.trans hρ''_lt_thresh.le⟩
    · rw [← hthresh_eq]; exact ⟨by linarith, hρ''_lt_thresh.le⟩
  have hrpow_le : q ^ ((n : ℝ) * qaryEntropyReal q ((t : ℝ) / n)) ≤
      q ^ ((n : ℝ) * qaryEntropyReal q ρ'') :=
    rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_left hH_le hn0.le)
  have hf0_pos : 0 < ∑ j : Fin (n + 1), c j * krawtchoukEval q n j.val 0 := by
    have h0 : 1 ≤ ∑ j : Fin (n + 1), c j * krawtchoukEval q n j.val 0 := by
      calc
        (1 : ℝ) = c 0 * krawtchoukEval q n (0 : Fin (n + 1)).val 0 := by simp [hc0]
        _ ≤ ∑ j : Fin (n + 1), c j * krawtchoukEval q n j.val 0 :=
          Finset.single_le_sum
            (f := fun j : Fin (n + 1) ↦ c j * krawtchoukEval q n j.val 0)
            (fun j _ ↦ mul_nonneg (hc_nn j) (by rw [krawtchoukEval_zero_wt]; positivity))
            (Finset.mem_univ 0)
    linarith
  have hf0_ub : (∑ j : Fin (n + 1), c j * krawtchoukEval q n j.val 0) / c 0 ≤
      ((n : ℝ) + 1) * q ^ ((n : ℝ) * qaryEntropyReal q ρ'') := by
    rw [hc0, div_one]
    exact hpoly_0.trans (mul_le_mul_of_nonneg_left (hball.trans hrpow_le) (by positivity))
  have hlog := logb_le_logb_of_le hq1 (div_pos hf0_pos (by linarith)) hf0_ub
  rw [logb_mul (by positivity) (by positivity), logb_rpow hq0 hq1.ne'] at hlog
  have hlog_div := div_le_div_of_nonneg_right hlog hn0.le
  rw [add_div, mul_div_cancel_left₀ _ hn0.ne'] at hlog_div
  have hlog_n' : logb q ((n : ℝ) + 1) / (n : ℝ) ≤ ε / 2 := Set.mem_Iic.mp hlog_n
  linarith

end AsymptoticLP1

end Real

namespace CodingTheory

/-! ### 3. Finite-Length LP Bounds, Aaltonen's Rate Bound, and Witnesses -/

section AaltonenLP1

/-- **Finite-length Delsarte linear-programming cardinality bound** via
`TauCeti.hamming_krawtchouk_positivity`: if `c : Fin (Fintype.card ι + 1) → ℝ` has `0 < c 0`,
`∀ j, 0 ≤ c j`, and `∑ j, c j * K_j(w) ≤ 0` for all `d ≤ w ≤ Fintype.card ι`, then every code
`C : Finset (ι → α)` (`1 ≤ Fintype.card α`) with pairwise distances `≥ d` satisfies
`C.card ≤ (∑ j, c j * K_j(0)) / c 0`. -/
theorem card_le_of_krawtchouk_lp {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) (d : ℕ) (C : Finset (ι → α))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    {c : Fin (Fintype.card ι + 1) → ℝ} (hc0 : 0 < c 0) (hc_nn : ∀ j, 0 ≤ c j)
    (hc_le : ∀ w : ℕ, d ≤ w → w ≤ Fintype.card ι →
      ∑ j : Fin (Fintype.card ι + 1),
        c j * Real.krawtchoukEval (Fintype.card α) (Fintype.card ι) j.val w ≤ 0) :
    (C.card : ℝ) ≤
      (∑ j : Fin (Fintype.card ι + 1),
        c j * Real.krawtchoukEval (Fintype.card α) (Fintype.card ι) j.val 0) / c 0 := by
  let q : ℕ := Fintype.card α
  let n : ℕ := Fintype.card ι
  let f : ℕ → ℝ := fun w ↦ ∑ j : Fin (n + 1), c j * Real.krawtchoukEval q n j.val w
  have hf0_nn : 0 ≤ f 0 := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_nn j) ?_
    rw [Real.krawtchoukEval_zero_wt]
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hα
      linarith
    positivity
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · rw [Finset.card_empty, Nat.cast_zero]; exact div_nonneg hf0_nn hc0.le
  · have hpos_j : ∀ j : Fin (n + 1), 0 ≤
        ∑ x ∈ C, ∑ y ∈ C, Real.krawtchoukEval q n j.val (hammingDist x y) := fun j ↦ by
      have hcast :
          ∑ x ∈ C, ∑ y ∈ C, Real.krawtchoukEval q n j.val (hammingDist x y) =
            ((∑ x ∈ C, ∑ y ∈ C, TauCeti.krawtchouk q n j.val (hammingDist x y) : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Real.krawtchoukEval_natCast q n j.val (hammingDist x y)
      rw [hcast]
      exact_mod_cast TauCeti.hamming_krawtchouk_positivity C j.val
    have hlower : c 0 * (C.card : ℝ) ^ 2 ≤ ∑ x ∈ C, ∑ y ∈ C, f (hammingDist x y) := by
      have hswap : ∑ x ∈ C, ∑ y ∈ C, f (hammingDist x y) =
          ∑ j : Fin (n + 1),
            c j * ∑ x ∈ C, ∑ y ∈ C, Real.krawtchoukEval q n j.val (hammingDist x y) := by
        dsimp [f]
        calc
          ∑ x ∈ C, ∑ y ∈ C, ∑ j : Fin (n + 1),
              c j * Real.krawtchoukEval q n j.val (hammingDist x y)
              = ∑ x ∈ C, ∑ j : Fin (n + 1), ∑ y ∈ C,
                  c j * Real.krawtchoukEval q n j.val (hammingDist x y) :=
                Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          _ = ∑ j : Fin (n + 1), ∑ x ∈ C, ∑ y ∈ C,
                c j * Real.krawtchoukEval q n j.val (hammingDist x y) := Finset.sum_comm
          _ = ∑ j : Fin (n + 1),
                c j * ∑ x ∈ C, ∑ y ∈ C, Real.krawtchoukEval q n j.val (hammingDist x y) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have h0_term :
          c 0 * ∑ x ∈ C, ∑ y ∈ C,
              Real.krawtchoukEval q n (0 : Fin (n + 1)).val (hammingDist x y) =
            c 0 * (C.card : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, sq]
      rw [← h0_term]
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc_nn j) (hpos_j j)) (Finset.mem_univ 0)
    have hupper : ∑ x ∈ C, ∑ y ∈ C, f (hammingDist x y) ≤ (C.card : ℝ) * f 0 := by
      have hrow : ∀ x ∈ C, ∑ y ∈ C, f (hammingDist x y) ≤ f 0 := fun x hx ↦ by
        rw [← Finset.add_sum_erase C _ hx, hammingDist_self]
        refine add_le_of_nonpos_right (Finset.sum_nonpos fun y hy ↦ ?_)
        have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        exact hc_le (hammingDist x y) (hC x hx y (Finset.mem_erase.mp hy).2 hne)
          hammingDist_le_card_fintype
      calc
        ∑ x ∈ C, ∑ y ∈ C, f (hammingDist x y) ≤ ∑ _x ∈ C, f 0 := Finset.sum_le_sum hrow
        _ = (C.card : ℝ) * f 0 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_ne.card_pos
    have hmul : (C.card : ℝ) * c 0 ≤ f 0 := by nlinarith
    exact (le_div_iff₀ hc0).mpr hmul

/-- Set-code version of `CodingTheory.card_le_of_krawtchouk_lp` on `Fin n → α`. -/
theorem natCard_le_of_krawtchouk_lp {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) {n : ℕ} (d : ℕ) (C : Set (Fin n → α))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    {c : Fin (n + 1) → ℝ} (hc0 : 0 < c 0) (hc_nn : ∀ j, 0 ≤ c j)
    (hc_le : ∀ w : ℕ, d ≤ w → w ≤ n →
      ∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Fintype.card α) n j.val w ≤ 0) :
    (Nat.card C : ℝ) ≤
      (∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Fintype.card α) n j.val 0) / c 0 := by
  classical
  have hcard_eq : Fintype.card (Fin n) + 1 = n + 1 := by simp
  let c' : Fin (Fintype.card (Fin n) + 1) → ℝ := fun j ↦ c (Fin.cast hcard_eq j)
  have hc'0 : c' 0 = c 0 := by simp [c']
  have hsum_eq : ∀ w : ℕ,
      (∑ j : Fin (Fintype.card (Fin n) + 1),
          c' j * Real.krawtchoukEval (Fintype.card α) (Fintype.card (Fin n)) j.val w) =
        ∑ j : Fin (n + 1), c j * Real.krawtchoukEval (Fintype.card α) n j.val w := fun w ↦
    Finset.sum_bij (fun j _ ↦ Fin.cast hcard_eq j) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨Fin.cast hcard_eq.symm j, Finset.mem_univ _, by simp⟩)
      (fun j _ ↦ by simp only [c', Fin.val_cast, Fintype.card_fin])
  have hfin := card_le_of_krawtchouk_lp hα d C.toFinset
    (fun x hx y hy hxy ↦ hC x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hxy)
    (hc'0.symm ▸ hc0) (fun j ↦ hc_nn _)
    (fun w hdw hwn ↦ (hsum_eq w).symm ▸ hc_le w hdw (by simpa using hwn))
  simp only [Fin.cast_zero] at hfin
  rw [hsum_eq 0, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hfin
  exact hfin

/-- **Aaltonen's first linear programming rate bound**: for any finite alphabet `α` with
`2 ≤ Fintype.card α`, any `δ ∈ [0, (q - 1) / q]`, and any code family `C n : Set (Fin n → α)`
eventually satisfying `δ * n ≤ (C n).hammingMinDist`, the asymptotic rate satisfies
`logb q |C n| / n ≤ Real.lp1Bound q δ + ε` for every `ε > 0`. -/
theorem aaltonen_lp1_rate_bound {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {δ : ℝ}
    (hδ : δ ∈ Set.Icc 0 (((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)))
    (C : ∀ n : ℕ, Set (Fin n → α))
    (hdist : ∀ᶠ (n : ℕ) in Filter.atTop, δ * (n : ℝ) ≤ ((C n).hammingMinDist : ℝ)) :
    ∀ ε > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
      Real.logb (Fintype.card α) (Nat.card (C n)) / (n : ℝ) ≤
        Real.lp1Bound (Fintype.card α) δ + ε := by
  intro ε hε
  set q : ℕ := Fintype.card α
  have hq_real : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1_real : (1 : ℝ) < q := by linarith
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.lp1Bound_zero hq1_real]
    by_cases hC0 : Nat.card (C n) = 0
    · simp only [hC0, Nat.cast_zero, Real.logb_zero, zero_div]; linarith
    · have hC_pos : 0 < Nat.card (C n) := Nat.pos_of_ne_zero hC0
      have hC_le : Nat.card (C n) ≤ q ^ n := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
          Nat.card_mono (Set.finite_univ) (Set.subset_univ (C n))
      have hlog := Real.logb_le_logb_of_le hq1_real (by exact_mod_cast hC_pos)
        (by exact_mod_cast hC_le : (Nat.card (C n) : ℝ) ≤ (q : ℝ) ^ n)
      rw [Real.logb_pow, Real.logb_self_eq_one hq1_real, mul_one] at hlog
      have hrate : Real.logb q (Nat.card (C n)) / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hlog
      linarith
  · rcases eq_or_lt_of_le hδ.2 with hδ_eq | hδ_lt
    · have hlog_tend :
          Tendsto (fun n : ℕ ↦ (2 + Real.logb q (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) + Real.logb q ((n : ℝ) + 1) / (n : ℝ))
            atTop (nhds (0 + 0)) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
            (Real.tendsto_logb_add_one_div hq1_real)
        rw [add_zero] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hlog_nn : 0 ≤ Real.logb q n := Real.logb_nonneg hq1_real (by exact_mod_cast hn)
          exact div_nonneg (by linarith) (Nat.cast_nonneg n)
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          have hlog_mono : Real.logb q n ≤ Real.logb q ((n : ℝ) + 1) :=
            Real.logb_le_logb_of_le hq1_real hn0 (by linarith)
          rw [add_div]
          exact add_le_add_right (div_le_div_of_nonneg_right hlog_mono hn0.le) _
      filter_upwards [Filter.eventually_ge_atTop 1, hdist,
        hlog_tend (Iic_mem_nhds hε)] with n hn hdn hrem
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hdn' : (((q : ℝ) - 1) / q) * (n : ℝ) ≤ ((C n).hammingMinDist : ℝ) := by
        rwa [hδ_eq] at hdn
      have hd1 : 1 ≤ (C n).hammingMinDist := by
        have hpos : (0 : ℝ) < ((C n).hammingMinDist : ℝ) := by
          have hnum : (0 : ℝ) < (((q : ℝ) - 1) / q) * (n : ℝ) := by
            have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
            positivity
          linarith
        exact Nat.cast_pos.mp hpos
      have hplot := plotkin_rate_bound hq hn (C n) hd1
      have hmax0 :
          max 0 (1 - ((q : ℝ) / ((q : ℝ) - 1)) * (((C n).hammingMinDist : ℝ) / n)) = 0 := by
        refine max_eq_left ?_
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have hdiv : ((q : ℝ) - 1) / q ≤ ((C n).hammingMinDist : ℝ) / n :=
          (le_div_iff₀ hn0).mpr hdn'
        have hmul := mul_le_mul_of_nonneg_left hdiv
          (div_nonneg (by positivity) hq1_pos.le : 0 ≤ (q : ℝ) / ((q : ℝ) - 1))
        rw [show (q : ℝ) / ((q : ℝ) - 1) * (((q : ℝ) - 1) / q) = 1 by
          field_simp [hq1_pos.ne', (show (q : ℝ) ≠ 0 by positivity)]] at hmul
        linarith
      rw [hmax0, zero_add] at hplot
      have hlp_thresh : Real.lp1Bound q δ = 0 := by
        rw [hδ_eq]; exact Real.lp1Bound_plotkinThreshold hq1_real.le
      rw [hlp_thresh, zero_add]
      exact hplot.trans (Set.mem_Iic.mp hrem)
    · filter_upwards [Filter.eventually_ge_atTop 1, hdist,
        Real.exists_krawtchouk_lp1_asymptotic hq_real hδ_pos hδ_lt ε hε] with n hn hdn hpoly
      obtain ⟨c, hc0, hc_nn, hc_le, hrate⟩ := hpoly
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hd_pos : 0 < (C n).hammingMinDist := by
        have : (0 : ℝ) < ((C n).hammingMinDist : ℝ) := lt_of_lt_of_le (by positivity) hdn
        exact Nat.cast_pos.mp this
      have hC_nt : (C n).Nontrivial := Set.hammingMinDist_pos_iff.mp hd_pos
      have hd_nat : Nat.ceil (δ * (n : ℝ)) ≤ (C n).hammingMinDist := Nat.ceil_le.mpr hdn
      have hC_dist : ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → Nat.ceil (δ * (n : ℝ)) ≤ hammingDist x y :=
        fun x hx y hy hxy ↦ hd_nat.trans (Set.hammingMinDist_le hx hy hxy)
      have hcard_le := natCard_le_of_krawtchouk_lp (by omega : 1 ≤ q)
        (Nat.ceil (δ * (n : ℝ))) (C n) hC_dist hc0 hc_nn
        (fun w hdw hwn ↦ hc_le w ((Nat.le_ceil _).trans (by exact_mod_cast hdw)) hwn)
      have hC_pos : 0 < Nat.card (C n) := by
        obtain ⟨x, hx, _, _, _⟩ := hC_nt
        exact Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, Set.toFinite (C n)⟩
      have hlog := Real.logb_le_logb_of_le hq1_real (by exact_mod_cast hC_pos) hcard_le
      exact (div_le_div_of_nonneg_right hlog hn0.le).trans hrate

end AaltonenLP1

/-! ### 4. Tightness and Non-Vacuity Witnesses -/

section Witnesses

/-- **Finite-`n` LP tightness witness**: the `[3, 2, 2]_2` single parity-check code attains the
Delsarte linear-programming bound `Nat.card C = 4 = f 0 / c 0` for `c = ![1, 1, 0, 0]` (`d = 2`). -/
theorem card_singleParityCheckCode_fin_three_eq_krawtchouk_lp :
    let C : Set (Fin 3 → ZMod 2) :=
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
    let c : Fin 4 → ℝ := ![1, 1, 0, 0]
    (∀ w : ℕ, 2 ≤ w → w ≤ 3 →
      ∑ j : Fin 4, c j * Real.krawtchoukEval (Fintype.card (ZMod 2)) 3 j.val w ≤ 0) ∧
    (Nat.card C : ℝ) =
      (∑ j : Fin 4, c j * Real.krawtchoukEval (Fintype.card (ZMod 2)) 3 j.val 0) / c 0 := by
  let C : Set (Fin 3 → ZMod 2) :=
    (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
  let c : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hcard : Nat.card C = 4 := by
    change Nat.card (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) = 4
    rw [TauCeti.natCard_singleParityCheckCode, Nat.card_zmod, Fintype.card_fin]
    decide
  have hf0 : (∑ j : Fin 4, c j * Real.krawtchoukEval (Fintype.card (ZMod 2)) 3 j.val 0) / c 0 =
      4 := by
    simp [c, Fin.sum_univ_four, Real.krawtchoukEval_def, Finset.sum_range_succ]
    norm_num
  have hle : ∀ w : ℕ, 2 ≤ w → w ≤ 3 →
      ∑ j : Fin 4, c j * Real.krawtchoukEval (Fintype.card (ZMod 2)) 3 j.val w ≤ 0 := by
    intro w hw2 hw3
    have hw_cases : w = 2 ∨ w = 3 := by omega
    rcases hw_cases with rfl | rfl
    · simp [c, Fin.sum_univ_four, Real.krawtchoukEval_def, Finset.sum_range_succ]; norm_num
    · simp [c, Fin.sum_univ_four, Real.krawtchoukEval_def, Finset.sum_range_succ]
  exact ⟨hle, by rw [hcard, hf0]; norm_num⟩

/-- **Asymptotic LP1 rate bound witness at the Plotkin threshold (`δ = 1 / 2`)**: the binary
repetition code family satisfies `δ * n ≤ hammingMinDist` and hence rate
`≤ lp1Bound 2 (1 / 2) + ε`. -/
theorem aaltonen_lp1_rate_bound_binary_repetition_witness :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      Real.logb 2
          (Nat.card (TauCeti.repetitionCode (ZMod 2) (Fin n) : Set (Fin n → ZMod 2))) /
          (n : ℝ) ≤
        Real.lp1Bound 2 (1 / 2) + ε := by
  have hbound := aaltonen_lp1_rate_bound (α := ZMod 2) (by rw [ZMod.card])
    (δ := 1 / 2) (by rw [ZMod.card]; norm_num)
    (fun n ↦ (TauCeti.repetitionCode (ZMod 2) (Fin n) : Set (Fin n → ZMod 2))) ?_
  · simpa [ZMod.card] using hbound
  · filter_upwards with m
    rw [TauCeti.hammingMinDist_repetitionCode, Fintype.card_fin]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-- **Asymptotic LP1 rate bound tightness witness at `δ = 0`**: `Set.univ : Set (Fin n → Fin 2)`
attains `logb 2 |C n| / n = 1 = Real.lp1Bound 2 0`. -/
theorem aaltonen_lp1_rate_bound_univ_zero_witness :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      Real.logb (Fintype.card (Fin 2)) (Nat.card (Set.univ : Set (Fin n → Fin 2))) / (n : ℝ) =
        Real.lp1Bound (Fintype.card (Fin 2)) 0 ∧
      Real.logb (Fintype.card (Fin 2)) (Nat.card (Set.univ : Set (Fin n → Fin 2))) / (n : ℝ) ≤
        Real.lp1Bound (Fintype.card (Fin 2)) 0 + ε := by
  intro ε hε
  have hbound := aaltonen_lp1_rate_bound (α := Fin 2) (by decide) (δ := 0)
    ⟨le_rfl, by norm_num⟩ (fun n ↦ (Set.univ : Set (Fin n → Fin 2))) (by simp) ε hε
  filter_upwards [Filter.eventually_ge_atTop 1, hbound] with n hn hle
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : Nat.card (Set.univ : Set (Fin n → Fin 2)) = 2 ^ n := by
    simp [Nat.card_eq_fintype_card]
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have heq :
      Real.logb (Fintype.card (Fin 2)) (Nat.card (Set.univ : Set (Fin n → Fin 2))) / (n : ℝ) =
        Real.lp1Bound (Fintype.card (Fin 2)) 0 := by
    rw [Fintype.card_fin, hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one h2_gt1, mul_one, div_self hn0.ne',
      Real.lp1Bound_zero (by norm_num)]
  exact ⟨heq, hle⟩

end Witnesses

end CodingTheory
