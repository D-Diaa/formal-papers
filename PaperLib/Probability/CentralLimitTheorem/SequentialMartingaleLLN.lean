module

public import PaperLib.Probability.Martingale.ContinuousMartingaleAsymptotics

import PaperLib.Probability.BorelCantelli.Conditional
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Process.HittingTime

/-!
# Sequential Strong and Weak Laws of Large Numbers for Continuous Martingales

This module develops triangular-array strong and weak laws of large numbers for sequences of
continuous square-integrable real martingales `M n` equipped with continuous nondecreasing adapted
quadratic variation brackets `A n` (`ProbabilityTheory.IsContinuousBracketMartingale`):

1. **Triangular-array and deterministic-bracket strong laws**:
   - `ProbabilityTheory.tendsto_div_bracket_ae_zero_seq`: when `A n (T n) ω ≤ v n` and
     `∑_n v n / w n ^ 2 < ∞` with `w n > 0`, `M n (T n) ω / w n → 0` almost surely.
   - `ProbabilityTheory.tendsto_div_deterministic_bracket_ae_zero`: specialization to
     deterministic brackets `V n` satisfying `0 < V n (T n)` and `∑_n 1 / V n (T n) < ∞`.
2. **Dyadic-shell tail bound, weak law in probability, and summable-tail strong law**:
   - `ProbabilityTheory.measureReal_abs_div_bracket_ge_le`:
     `P.real {ω | ε ≤ |M T ω / A T ω|} ≤ P.real {ω | A T ω ≤ K} + 8 / (ε ^ 2 * K)` for
     `ε > 0`, `K > 0`.
   - `ProbabilityTheory.tendstoInMeasure_div_bracket_zero`: weak law `M n (T n) / A n (T n) → 0`
     in probability whenever `A n (T n) → ∞` in probability.
   - `ProbabilityTheory.tendsto_div_ae_zero_of_tendstoInProbability_bracket`: strong law
     `M n (T n) / A n (T n) → 0` almost surely when positive levels `v n > 0` satisfy
     `∑_n 1 / v n < ∞` and `∑_n P.real {A n (T n) ≤ v n} < ∞`.

## Main declarations

* `ProbabilityTheory.tendsto_div_bracket_ae_zero_seq`,
  `ProbabilityTheory.tendsto_div_deterministic_bracket_ae_zero`,
  `ProbabilityTheory.measureReal_abs_div_bracket_ge_le`,
  `ProbabilityTheory.tendstoInMeasure_div_bracket_zero`,
  `ProbabilityTheory.tendsto_div_ae_zero_of_tendstoInProbability_bracket`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

section PrivateHelpers

private lemma ae_tendsto_zero_of_ae_eventually_abs_lt_inv_succ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (h : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, |f n ω| < 1 / ((m : ℝ) + 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := by
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  refine (hN n hn).trans ?_
  rw [one_div_lt (by positivity : (0 : ℝ) < (m : ℝ) + 1) hε]
  linarith [show (m : ℝ) < (m : ℝ) + 1 by linarith]

private lemma le_hittingAfter_Ici_of_lt {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun r ↦ A r ω)) (hmono : Monotone (fun r ↦ A r ω))
    {T : ℝ≥0} {L : ℝ} (hLT : A T ω < L) :
    (T : WithTop ℝ≥0) ≤ hittingAfter A (Set.Ici L) 0 ω := by
  by_contra! hlt
  cases hτ : hittingAfter A (Set.Ici L) 0 ω with
  | top => rw [hτ] at hlt; exact not_top_lt hlt
  | coe c =>
    have hc_le : hittingAfter A (Set.Ici L) 0 ω ≤ (c : WithTop ℝ≥0) := hτ.le
    rw [isClosed_Ici.hittingAfter_le_iff hcont] at hc_le
    obtain ⟨u, huc, huk⟩ := hc_le
    exact not_lt_of_ge
      (huk.trans (hmono (huc.2.trans (WithTop.coe_le_coe.mp ((hτ ▸ hlt).le))))) hLT

private lemma measureReal_abs_ge_le_of_bracket_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) (T : ℝ≥0) {a B : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hAB : ∀ ω, A T ω ≤ B) :
    P.real {ω | a ≤ |M T ω|} ≤ B / a ^ 2 := by
  have h_markov := mul_meas_ge_le_lintegral₀
    ((h.memLp_two T).integrable_sq.aemeasurable.ennreal_ofReal)
    (ε := ENNReal.ofReal (a ^ 2))
  have hsub : {ω | a ≤ |M T ω|} ⊆ {ω | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (M T ω ^ 2)} :=
    fun _ hω ↦ ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ ha.le hω 2).trans_eq (sq_abs _))
  have h_int_sq : ∫⁻ ω, ENNReal.ofReal (M T ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h.memLp_two T).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _), h.integral_sq_eq_integral_bracket T]
    exact ENNReal.ofReal_le_ofReal
      ((integral_mono (h.integrable_right T) (integrable_const _) hAB).trans_eq (by simp))
  have hm1 : P {ω | a ≤ |M T ω|} * ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal B := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (h_markov.trans h_int_sq)
  have hne_zero : ENNReal.ofReal (a ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne'
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hne_zero) (Or.inl ENNReal.ofReal_ne_top)] at hm1
  have h1 := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top hne_zero) hm1
  rwa [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ha),
    ENNReal.toReal_ofReal (div_nonneg hB (sq_nonneg _))] at h1

end PrivateHelpers

/-! ### Sequential Strong and Weak Laws of Large Numbers -/

namespace ProbabilityTheory

section SequentialLawsOfLargeNumbers

/-- **Sequential strong law for triangular arrays of continuous bracket martingales**: if
`(M n, A n)` are continuous bracket martingales evaluated at horizons `T n : ℝ≥0` with
`A n (T n) ω ≤ v n` and positive normalizers `w n > 0` satisfying `∑_n v n / w n ^ 2 < ∞`, then
`M n (T n) ω / w n → 0` almost surely. -/
theorem tendsto_div_bracket_ae_zero_seq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0}
    {v w : ℕ → ℝ} (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hv_nonneg : ∀ n, 0 ≤ v n) (hw_pos : ∀ n, 0 < w n)
    (hA_le : ∀ n ω, A n (T n) ω ≤ v n)
    (hsumm : Summable (fun n : ℕ ↦ v n / w n ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n (T n) ω / w n) atTop (𝓝 0) := by
  refine ae_tendsto_zero_of_ae_eventually_abs_lt_inv_succ ?_
  rw [ae_all_iff]; intro m
  let c : ℝ := 1 / ((m : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  let E (n : ℕ) : Set Ω := {ω | c * w n ≤ |M n (T n) ω|}
  have hE_le (n : ℕ) : P (E n) ≤ ENNReal.ofReal (c⁻¹ ^ 2 * (v n / w n ^ 2)) := by
    rw [← MeasureTheory.ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal
      ((measureReal_abs_ge_le_of_bracket_le (h n) (T n) (mul_pos hc_pos (hw_pos n))
        (hv_nonneg n) (hA_le n)).trans (le_of_eq ?_))
    have hwn : w n ≠ 0 := (hw_pos n).ne'
    field_simp [hc_pos.ne', hwn]
  have h_summ_P : ∑' n : ℕ, P (E n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := ∑' n : ℕ, c⁻¹ ^ 2 * (v n / w n ^ 2))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (sq_nonneg _) (div_nonneg (hv_nonneg n) (sq_nonneg _)))
      (hsumm.mul_left _)]
    exact tsum_le_tsum hE_le
  filter_upwards [ae_eventually_notMem h_summ_P] with ω hω
  refine hω.mono fun n hn ↦ ?_
  rw [abs_div, abs_of_pos (hw_pos n), div_lt_iff₀ (hw_pos n)]
  exact not_le.mp hn

/-- **Deterministic-bracket strong law of large numbers**: if `(M n, fun t _ ↦ V n t)` are
continuous bracket martingales with deterministic brackets `V n : ℝ≥0 → ℝ` satisfying
`0 < V n (T n)` and `∑_n 1 / V n (T n) < ∞`, then `M n (T n) ω / V n (T n) → 0` almost surely. -/
theorem tendsto_div_deterministic_bracket_ae_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M : ℕ → ℝ≥0 → Ω → ℝ} {V : ℕ → ℝ≥0 → ℝ} {T : ℕ → ℝ≥0}
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (fun t _ ↦ V n t) P)
    (hV_pos : ∀ n, 0 < V n (T n))
    (hsumm : Summable (fun n : ℕ ↦ 1 / V n (T n))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n (T n) ω / V n (T n)) atTop (𝓝 0) := by
  refine tendsto_div_bracket_ae_zero_seq h (fun n ↦ (hV_pos n).le) hV_pos
    (fun _ _ ↦ le_rfl) (hsumm.congr fun n ↦ ?_)
  have hne : V n (T n) ≠ 0 := (hV_pos n).ne'
  field_simp [hne]

/-- **Dyadic-shell tail bound for self-normalized continuous bracket martingales**: for any
continuous bracket martingale `(M, A)` at horizon `T : ℝ≥0` and any `ε > 0`, `K > 0`,
`P.real {ω | ε ≤ |M T ω / A T ω|} ≤ P.real {ω | A T ω ≤ K} + 8 / (ε ^ 2 * K)`. -/
theorem measureReal_abs_div_bracket_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) (T : ℝ≥0) {ε K : ℝ}
    (hε : 0 < ε) (hK : 0 < K) :
    P.real {ω | ε ≤ |M T ω / A T ω|} ≤ P.real {ω | A T ω ≤ K} + 8 / (ε ^ 2 * K) := by
  let shell (j : ℕ) : Set Ω :=
    {ω | (2 : ℝ) ^ j * K < A T ω ∧ A T ω ≤ (2 : ℝ) ^ (j + 1) * K ∧ ε ≤ |M T ω / A T ω|}
  have h_sub : {ω | ε ≤ |M T ω / A T ω|} ⊆ {ω | A T ω ≤ K} ∪ ⋃ j : ℕ, shell j := by
    intro ω hω
    by_cases hAK : A T ω ≤ K
    · exact Or.inl hAK
    · push Not at hAK; right; rw [Set.mem_iUnion]
      obtain ⟨N, hN⟩ := exists_nat_gt (A T ω / K)
      let S := (Finset.range (N + 1)).filter fun j ↦ (2 : ℝ) ^ j * K < A T ω
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), by simpa using hAK⟩⟩
      let j := S.max' hS_ne
      have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
      refine ⟨j, hj_mem.2, ?_, hω⟩
      by_contra! hgt
      have hj1_lt : j + 1 < N + 1 := by
        have h1 : ((j + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast Nat.lt_two_pow_self (n := j + 1)
        have h2 : ((j + 1 : ℕ) : ℝ) * K < A T ω := by nlinarith
        have h3 : ((j + 1 : ℕ) : ℝ) < A T ω / K := by rwa [lt_div_iff₀ hK]
        exact Nat.lt_succ_of_lt (Nat.cast_lt.mp (h3.trans hN))
      exact Nat.not_lt_of_ge (Finset.le_max' S (j + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt, hgt⟩)) (Nat.lt_succ_self j)
  have h_shell_le (j : ℕ) : P.real (shell j) ≤ 4 / (ε ^ 2 * K) * (1 / 2 : ℝ) ^ j := by
    let Kj : ℝ := (2 : ℝ) ^ j * K
    let Kj2 : ℝ := 2 * ((2 : ℝ) ^ (j + 1) * K)
    have hKj_pos : 0 < Kj := by positivity
    have hKj2_pos : 0 < Kj2 := by positivity
    let τ := hittingAfter A (Set.Ici Kj2) 0
    have hstop := h.stoppedProcess_hittingAfter_Ici hKj2_pos.le
    have h_on_shell : shell j ⊆ {ω | ε * Kj ≤ |stoppedProcess M τ T ω|} := by
      intro ω hω
      have hAT_lt : A T ω < Kj2 := by
        dsimp only [Kj2]; linarith [hω.2.1, show (0 : ℝ) < (2 : ℝ) ^ (j + 1) * K by positivity]
      rw [Set.mem_ofPred_eq, stoppedProcess_eq_of_le
        (le_hittingAfter_Ici_of_lt (h.continuous_right ω) (h.monotone_right ω) hAT_lt)]
      have hAT_pos : 0 < A T ω := hKj_pos.trans hω.1
      have hdiv := hω.2.2
      rw [abs_div, abs_of_pos hAT_pos, le_div_iff₀ hAT_pos] at hdiv
      exact (mul_le_mul_of_nonneg_left hω.1.le hε.le).trans hdiv
    refine (measureReal_mono h_on_shell).trans
      ((measureReal_abs_ge_le_of_bracket_le hstop T (mul_pos hε hKj_pos) hKj2_pos.le
        fun ω ↦ (h.stoppedProcess_bracket_le hKj2_pos.le T ω).2).trans (le_of_eq ?_))
    dsimp only [Kj2, Kj]
    have h2j_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    rw [pow_succ, one_div, inv_pow]; field_simp [hε.ne', hK.ne', h2j_ne]; norm_num
  have h_union_le : P.real (⋃ j : ℕ, shell j) ≤ 8 / (ε ^ 2 * K) := by
    have hser : Summable (fun j : ℕ ↦ 4 / (ε ^ 2 * K) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h_tsum : ∑' j : ℕ, P (shell j) ≤ ENNReal.ofReal (8 / (ε ^ 2 * K)) := by
      have hsum_val : ∑' j : ℕ, 4 / (ε ^ 2 * K) * (1 / 2 : ℝ) ^ j = 8 / (ε ^ 2 * K) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      rw [← hsum_val, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hser]
      refine tsum_le_tsum fun j ↦ ?_
      have h1 := ENNReal.ofReal_le_ofReal (h_shell_le j)
      rwa [MeasureTheory.ofReal_measureReal] at h1
    have h2 := (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr
      ((measure_iUnion_le shell).trans h_tsum)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  calc P.real {ω | ε ≤ |M T ω / A T ω|}
      ≤ P.real ({ω | A T ω ≤ K} ∪ ⋃ j : ℕ, shell j) := measureReal_mono h_sub
    _ ≤ P.real {ω | A T ω ≤ K} + P.real (⋃ j : ℕ, shell j) := measureReal_union_le _ _
    _ ≤ P.real {ω | A T ω ≤ K} + 8 / (ε ^ 2 * K) := add_le_add_right h_union_le _

/-- **Weak law of large numbers for continuous bracket martingales**: if `(M n, A n)` are
continuous bracket martingales evaluated at horizons `T n : ℝ≥0` and `A n (T n) → ∞` in
probability (`∀ K > 0, P.real {A n (T n) ≤ K} → 0`), then `M n (T n) / A n (T n) → 0` in
`P`-measure. -/
theorem tendstoInMeasure_div_bracket_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0}
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hA_atTop : ∀ K : ℝ, 0 < K → Tendsto (fun n ↦ P.real {ω | A n (T n) ω ≤ K}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ M n (T n) ω / A n (T n) ω) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  have hreal : Tendsto (fun n ↦ P.real {ω | ε ≤ |M n (T n) ω / A n (T n) ω|}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    let K : ℝ := 16 / (ε ^ 2 * η)
    have hK : 0 < K := by positivity
    have h_shell_val : 8 / (ε ^ 2 * K) = η / 2 := by
      dsimp only [K]; field_simp [hε.ne', hη.ne']; ring
    filter_upwards [(hA_atTop K hK).eventually (gt_mem_nhds (half_pos hη))] with n hn
    have h1 := measureReal_abs_div_bracket_ge_le (h n) (T n) hε hK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith
  refine (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal :
      Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ |M n (T n) ω / A n (T n) ω|}))
        atTop (𝓝 0)).congr fun n ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]; congr 1; ext ω; simp [abs_div]

/-- **Sequential self-normalized martingale strong law from summable bracket lower tails**:
if `(M n, A n)` are continuous bracket martingales at horizons `T n : ℝ≥0` and positive levels
`v n > 0` satisfy `∑_n 1 / v n < ∞` and `∑_n P.real {A n (T n) ≤ v n} < ∞`, then
`M n (T n) ω / A n (T n) ω → 0` almost surely. -/
theorem tendsto_div_ae_zero_of_tendstoInProbability_bracket
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ} {T : ℕ → ℝ≥0} {v : ℕ → ℝ}
    (h : ∀ n, IsContinuousBracketMartingale (ℱ n) (M n) (A n) P)
    (hv_pos : ∀ n, 0 < v n)
    (hsumm_inv : Summable (fun n : ℕ ↦ 1 / v n))
    (hsumm_tail : Summable (fun n : ℕ ↦ P.real {ω | A n (T n) ω ≤ v n})) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n (T n) ω / A n (T n) ω) atTop (𝓝 0) := by
  refine ae_tendsto_zero_of_ae_eventually_abs_lt_inv_succ ?_
  rw [ae_all_iff]; intro m
  let c : ℝ := 1 / ((m : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  let E (n : ℕ) : Set Ω := {ω | c ≤ |M n (T n) ω / A n (T n) ω|}
  have h_summ_bound : Summable (fun n : ℕ ↦
      P.real {ω | A n (T n) ω ≤ v n} + (8 / c ^ 2) * (1 / v n)) :=
    hsumm_tail.add (hsumm_inv.mul_left _)
  have h_summ_P : ∑' n : ℕ, P (E n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n : ℕ,
      (P.real {ω | A n (T n) ω ≤ v n} + (8 / c ^ 2) * (1 / v n)))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ by have := hv_pos n; exact add_nonneg measureReal_nonneg (by positivity))
      h_summ_bound]
    refine tsum_le_tsum fun n ↦ ?_
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      ((measureReal_abs_div_bracket_ge_le (h n) (T n) hc_pos (hv_pos n)).trans
        (le_of_eq (by ring)))
  filter_upwards [ae_eventually_notMem h_summ_P] with ω hω
  exact hω.mono fun n hn ↦ not_le.mp hn

end SequentialLawsOfLargeNumbers

end ProbabilityTheory
