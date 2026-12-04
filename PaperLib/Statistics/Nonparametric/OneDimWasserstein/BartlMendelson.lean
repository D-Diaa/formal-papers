module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Statistics.Nonparametric.OneDimWasserstein.UniformCoupling
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bartl–Mendelson Variance-Weighted Dvoretzky–Kiefer–Wolfowitz Inequality

This module proves the Bartl–Mendelson variance-weighted Dvoretzky–Kiefer–Wolfowitz (DKW)
concentration inequality for arbitrary Borel probability measures $\mu$ on $\mathbb{R}$, together
with its supremum-ratio and logarithmic high-probability specializations under standard Lean
axioms: for $n \ge 1$ i.i.d. observations $X_1, \dots, X_n$ with law $\mu$ and any
$\Delta > 0$ with $\max(30000, 9216 \log \log n) \le \Delta n$,
$$\mathbb{P}\Bigl(\exists t \in \mathbb{R},\; \Delta \le F_\mu(t)(1 - F_\mu(t)) \;\wedge\;
\sqrt{\Delta F_\mu(t)(1 - F_\mu(t))} \le |F_\mu(t) - \hat{F}_n(t)|\Bigr) \le
c_0 \exp(-c_1 \Delta n),$$
with $c_0 = 8$ (`ProbabilityTheory.bartlMendelsonC0`) and $c_1 = 1 / 4608$
(`ProbabilityTheory.bartlMendelsonC1`).

## Main declarations

- `ProbabilityTheory.bartlMendelsonC0`, `ProbabilityTheory.bartlMendelsonC1`: explicit universal
  constants ($c_0 = 8$, $c_1 = 1 / 4608$) in the Bartl–Mendelson variance-weighted DKW inequality
  (with `_def` and `_pos` theorems).
- `ProbabilityTheory.measureReal_exists_abs_cdf_sub_empiricalCdf_ge_le`: Bartl–Mendelson
  variance-weighted uniform empirical CDF concentration inequality for arbitrary Borel probability
  measures $\mu$ on $\mathbb{R}$.
- `ProbabilityTheory.measureReal_sSup_abs_cdf_sub_empiricalCdf_ge_le`: supremum-ratio form of the
  Bartl–Mendelson variance-weighted DKW inequality.
- `ProbabilityTheory.measureReal_exists_abs_cdf_sub_empiricalCdf_ge_log_le`,
  `ProbabilityTheory.measureReal_sup_abs_cdf_sub_empiricalCdf_ge_log_le`: logarithmic
  high-probability specializations at level $u \ge 1$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 3. Bartl–Mendelson Variance-Weighted DKW Inequality -/

section BartlMendelsonDKW

/-- Leading prefactor $c_0 = 8$ in the Bartl–Mendelson variance-weighted DKW inequality. -/
def bartlMendelsonC0 : ℝ := 8

/-- Definitional unfolding of `bartlMendelsonC0`. -/
theorem bartlMendelsonC0_def : bartlMendelsonC0 = 8 :=
  rfl

/-- Positivity of `bartlMendelsonC0`. -/
theorem bartlMendelsonC0_pos : 0 < bartlMendelsonC0 := by
  rw [bartlMendelsonC0_def]
  norm_num

/-- Exponential rate constant $c_1 = 1 / 4608$ in the Bartl–Mendelson variance-weighted DKW
inequality. -/
def bartlMendelsonC1 : ℝ := 1 / 4608

/-- Definitional unfolding of `bartlMendelsonC1`. -/
theorem bartlMendelsonC1_def : bartlMendelsonC1 = 1 / 4608 :=
  rfl

/-- Positivity of `bartlMendelsonC1`. -/
theorem bartlMendelsonC1_pos : 0 < bartlMendelsonC1 := by
  rw [bartlMendelsonC1_def]
  norm_num

private lemma measureReal_union_le_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s t : Set α) : μ.real (s ∪ t) ≤ μ.real s + μ.real t :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)).trans ENNReal.toReal_add_le

private lemma measureReal_abs_mean_indicator_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n : ℕ} [NeZero n] {W : Fin n → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) ν P) {S : Set ℝ} (hS : MeasurableSet S)
    {v_max η : ℝ} (hv_max : 0 < v_max) (hvar : ν.real S * (1 - ν.real S) ≤ v_max)
    (hη : 0 < η) :
    P.real {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, S.indicator (1 : ℝ → ℝ) (W i ω) - ν.real S|} ≤
      2 * Real.exp (-(n : ℝ) * η ^ 2 / (2 * (v_max + η / 3))) := by
  set q : ℝ := ν.real S
  let Y : Fin n → Ω → ℝ := fun i ω ↦ S.indicator (1 : ℝ → ℝ) (W i ω) - q
  have hindY : iIndepFun Y P :=
    hindep.comp (fun _ x ↦ S.indicator (1 : ℝ → ℝ) x - q)
      (fun _ ↦ (measurable_const.indicator hS).sub_const q)
  have hYm : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Y i) P :=
    fun i _ ↦ ((measurable_const.indicator hS).sub_const q).comp_aemeasurable (hW i).aemeasurable
  have hYmean : ∀ i ∈ (Finset.univ : Finset (Fin n)), P[Y i] = 0 := by
    intro i _
    have hi : Integrable (fun x : ℝ ↦ S.indicator (1 : ℝ → ℝ) x - q) ν :=
      ((integrable_const (1 : ℝ)).indicator hS).sub (integrable_const q)
    have hi1 : Integrable (S.indicator (1 : ℝ → ℝ)) ν :=
      (integrable_const (1 : ℝ)).indicator hS
    change ∫ ω, ((fun x : ℝ ↦ S.indicator (1 : ℝ → ℝ) x - q) ∘ W i) ω ∂P = 0
    rw [(hW i).integral_comp hi.aestronglyMeasurable, integral_sub hi1 (integrable_const q),
      integral_indicator_one hS, integral_const, smul_eq_mul]
    simp [q]
  have hYb : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, |Y i ω| ≤ 1 := by
    intro i _
    refine ae_of_all _ fun ω ↦ ?_
    have hq0 : 0 ≤ q := measureReal_nonneg
    have hq1 : q ≤ 1 := measureReal_le_one
    dsimp only [Y]
    rw [abs_sub_le_iff]
    by_cases h : W i ω ∈ S
    · simp only [Set.indicator_of_mem h, Pi.one_apply]
      constructor <;> linarith
    · simp only [Set.indicator_of_notMem h]
      constructor <;> linarith
  have hYsq : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Y i ω ^ 2 ∂P = q * (1 - q) := by
    intro i _
    have hcongr : ∀ x : ℝ, (S.indicator (1 : ℝ → ℝ) x - q) ^ 2 =
        (1 - 2 * q) * S.indicator (1 : ℝ → ℝ) x + q ^ 2 := fun x ↦ by
      by_cases h : x ∈ S
      · simp [h]; ring
      · simp [h]
    have hi : Integrable (fun x : ℝ ↦ (S.indicator (1 : ℝ → ℝ) x - q) ^ 2) ν := by
      have hq0 : 0 ≤ q := measureReal_nonneg
      have hq1 : q ≤ 1 := measureReal_le_one
      refine (MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)).integrable one_le_two
      rw [Real.norm_eq_abs, abs_sq]
      by_cases h : x ∈ S
      · simp only [Set.indicator_of_mem h, Pi.one_apply]
        nlinarith
      · simp only [Set.indicator_of_notMem h]
        nlinarith
    have hi1' : Integrable (fun x : ℝ ↦ (1 - 2 * q) * S.indicator (1 : ℝ → ℝ) x) ν :=
      ((integrable_const (1 : ℝ)).indicator hS).const_mul (1 - 2 * q)
    change ∫ ω, ((fun x : ℝ ↦ (S.indicator (1 : ℝ → ℝ) x - q) ^ 2) ∘ W i) ω ∂P = q * (1 - q)
    rw [(hW i).integral_comp hi.aestronglyMeasurable]
    simp_rw [hcongr]
    rw [integral_add hi1' (integrable_const (q ^ 2)), integral_const_mul,
      integral_indicator_one hS, integral_const, smul_eq_mul]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, q]
    ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hset_eq : {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, S.indicator (1 : ℝ → ℝ) (W i ω) - q|} =
      {ω | (n : ℝ) * η ≤ |∑ i : Fin n, Y i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    have hdiff : (n : ℝ)⁻¹ * ∑ i : Fin n, S.indicator (1 : ℝ → ℝ) (W i ω) - q =
        (n : ℝ)⁻¹ * (∑ i : Fin n, S.indicator (1 : ℝ → ℝ) (W i ω) - (n : ℝ) * q) := by
      field_simp
    have h1 : η ≤ (n : ℝ)⁻¹ * |∑ i : Fin n, S.indicator (1 : ℝ → ℝ) (W i ω) - (n : ℝ) * q| ↔
        (n : ℝ) * η ≤ |∑ i : Fin n, S.indicator (1 : ℝ → ℝ) (W i ω) - (n : ℝ) * q| := by
      rw [inv_mul_eq_div, le_div_iff₀' hn_pos]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    exact h1
  rw [hset_eq]
  have hq_nonneg : 0 ≤ q * (1 - q) :=
    mul_nonneg measureReal_nonneg (sub_nonneg.mpr measureReal_le_one)
  rcases hq_nonneg.eq_or_lt with hq0' | hq_pos
  · have hL2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (Y i) 2 P :=
      fun i hi ↦ MemLp.of_bound (hYm i hi).aestronglyMeasurable 1 (hYb i hi)
    have hvar0 : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Y i ω ^ 2 ∂P = 0 := by
      rw [Finset.sum_congr rfl hYsq, ← hq0', Finset.sum_const_zero]
    have hpos_zero := hindY.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      hL2 hvar0 (mul_pos hn_pos hη)
    have hind_neg : iIndepFun (fun i ω ↦ -Y i ω) P :=
      hindY.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
    have hL2_neg : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (fun ω ↦ -Y i ω) 2 P :=
      fun i hi ↦ (hL2 i hi).neg
    have hvar0_neg : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (-Y i ω) ^ 2 ∂P = 0 := by
      simpa using hvar0
    have hneg_zero := hind_neg.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      hL2_neg hvar0_neg (mul_pos hn_pos hη)
    have hsub : {ω | (n : ℝ) * η ≤ |∑ i : Fin n, Y i ω|} ⊆
        {ω | (n : ℝ) * η ≤ ∑ i : Fin n, Y i ω} ∪
          {ω | (n : ℝ) * η ≤ ∑ i : Fin n, -Y i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hω ⊢
      exact le_abs.mp hω
    have hmeas0 : P.real {ω | (n : ℝ) * η ≤ |∑ i : Fin n, Y i ω|} = 0 :=
      le_antisymm ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (by rw [hpos_zero, hneg_zero, add_zero]))) measureReal_nonneg
    rw [hmeas0]
    positivity
  · have hv_sum_pos : 0 < ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Y i ω ^ 2 ∂P := by
      rw [Finset.sum_congr rfl hYsq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_pos hn_pos hq_pos
    have hben := hindY.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      hYm hYmean hYb one_pos hv_sum_pos (mul_pos hn_pos hη).le
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein one_pos hv_sum_pos (mul_pos hn_pos hη).le
    have hexp_mono : Real.exp (-((n : ℝ) * η) ^ 2 /
        (2 * (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Y i ω ^ 2 ∂P + 1 * ((n : ℝ) * η) / 3))) ≤
        Real.exp (-(n : ℝ) * η ^ 2 / (2 * (v_max + η / 3))) := by
      rw [Finset.sum_congr rfl hYsq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hden_pos : 0 < (n : ℝ) * (q * (1 - q)) + 1 * ((n : ℝ) * η) / 3 := by positivity
      have hden_le : (n : ℝ) * (q * (1 - q)) + 1 * ((n : ℝ) * η) / 3 ≤
          (n : ℝ) * (v_max + η / 3) := by
        have h1 : (n : ℝ) * (q * (1 - q)) ≤ (n : ℝ) * v_max :=
          mul_le_mul_of_nonneg_left hvar hn_pos.le
        linarith
      have hdiv : ((n : ℝ) * η) ^ 2 / ((n : ℝ) * (v_max + η / 3)) ≤
          ((n : ℝ) * η) ^ 2 / ((n : ℝ) * (q * (1 - q)) + 1 * ((n : ℝ) * η) / 3) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      have hsimp : ((n : ℝ) * η) ^ 2 / ((n : ℝ) * (v_max + η / 3)) =
          (n : ℝ) * η ^ 2 / (v_max + η / 3) := by field_simp
      rw [hsimp] at hdiv
      refine Real.exp_le_exp.mpr ?_
      simpa [neg_div, div_div, mul_comm _ (2 : ℝ)] using
        neg_le_neg (div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 2))
    exact hben.trans (mul_le_mul_of_nonneg_left (hbern.trans hexp_mono) (by norm_num))

private def dyadicPt (A W : ℝ) (m k : ℕ) : ℝ :=
  A + (k : ℝ) * W / (2 ^ m : ℝ)

private lemma dyadicPt_zero_zero (A W : ℝ) : dyadicPt A W 0 0 = A := by
  simp [dyadicPt]

private lemma dyadicPt_even (A W : ℝ) (m ℓ : ℕ) :
    dyadicPt A W (m + 1) (2 * ℓ) = dyadicPt A W m ℓ := by
  simp only [dyadicPt]
  push_cast
  rw [pow_succ]
  ring

private lemma dyadicPt_mono_k (A W : ℝ) (hW : 0 ≤ W) (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dyadicPt A W m k₁ ≤ dyadicPt A W m k₂ := by
  simp only [dyadicPt]
  gcongr

private lemma dyadicPt_mem_Icc {A B : ℝ} (hAB : A ≤ B) (m k : ℕ) (hk : k ≤ 2 ^ m) :
    dyadicPt A (B - A) m k ∈ Set.Icc A B := by
  have h0' : dyadicPt A (B - A) m 0 = A := by simp [dyadicPt]
  have h1' : dyadicPt A (B - A) m (2 ^ m) = B := by
    simp only [dyadicPt]
    push_cast
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
    ring
  have h0 := dyadicPt_mono_k A (B - A) (sub_nonneg.mpr hAB) m (Nat.zero_le k)
  have h1 := dyadicPt_mono_k A (B - A) (sub_nonneg.mpr hAB) m hk
  exact ⟨h0'.symm.trans_le h0, h1.trans_eq h1'⟩

private lemma exists_dyadic_bracket {A B p : ℝ} (_hAB : A ≤ B) (hp : p ∈ Set.Icc A B) (M : ℕ) :
    ∃ k < 2 ^ M,
      dyadicPt A (B - A) M k ≤ p ∧ p ≤ dyadicPt A (B - A) M (k + 1) := by
  induction M with
  | zero =>
    refine ⟨0, by norm_num, ?_, ?_⟩
    · simpa [dyadicPt] using hp.1
    · simpa [dyadicPt] using hp.2
  | succ M ih =>
    rcases ih with ⟨k, hk, hL, hR⟩
    set mid : ℝ := dyadicPt A (B - A) (M + 1) (2 * k + 1)
    rcases le_total p mid with hpm | hmp
    · refine ⟨2 * k, by omega, ?_, hpm⟩
      rwa [dyadicPt_even]
    · refine ⟨2 * k + 1, by omega, hmp, ?_⟩
      rwa [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, dyadicPt_even]

private lemma dyadic_chaining_bound (g : ℝ → ℝ) {A B : ℝ} (_hAB : A ≤ B) (M : ℕ)
    {η₀ : ℝ} {η : ℕ → ℝ}
    (hA : |g A| < η₀) (hB : |g B| < η₀)
    (hstep : ∀ m < M, ∀ ℓ < 2 ^ m,
      |g (dyadicPt A (B - A) (m + 1) (2 * ℓ + 1)) -
        g (dyadicPt A (B - A) (m + 1) (2 * ℓ))| < η m) :
    ∀ k ≤ 2 ^ M, |g (dyadicPt A (B - A) M k)| < η₀ + ∑ m ∈ Finset.range M, η m := by
  induction M with
  | zero =>
    intro k hk
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa [dyadicPt] using hA
    · simpa [dyadicPt] using hB
  | succ M ih =>
    have hstep' : ∀ m < M, ∀ ℓ < 2 ^ m,
        |g (dyadicPt A (B - A) (m + 1) (2 * ℓ + 1)) -
          g (dyadicPt A (B - A) (m + 1) (2 * ℓ))| < η m :=
      fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)
    have ih' := ih hstep'
    intro k hk
    rw [Finset.sum_range_succ, ← add_assoc]
    rcases Nat.even_or_odd' k with ⟨ℓ, rfl | rfl⟩
    · rw [dyadicPt_even]
      have hℓ : ℓ ≤ 2 ^ M := by omega
      have hηM : 0 < η M :=
        lt_of_le_of_lt (abs_nonneg _) (hstep M (Nat.lt_succ_self M) 0 (by positivity))
      linarith [ih' ℓ hℓ]
    · have hℓ : ℓ < 2 ^ M := by omega
      have hprev := ih' ℓ hℓ.le
      have hinc := hstep M (Nat.lt_succ_self M) ℓ hℓ
      have htri : |g (dyadicPt A (B - A) (M + 1) (2 * ℓ + 1))| ≤
          |g (dyadicPt A (B - A) (M + 1) (2 * ℓ + 1)) -
            g (dyadicPt A (B - A) (M + 1) (2 * ℓ))| +
          |g (dyadicPt A (B - A) (M + 1) (2 * ℓ))| := by
        calc
          |g (dyadicPt A (B - A) (M + 1) (2 * ℓ + 1))|
            = |(g (dyadicPt A (B - A) (M + 1) (2 * ℓ + 1)) -
                g (dyadicPt A (B - A) (M + 1) (2 * ℓ))) +
                g (dyadicPt A (B - A) (M + 1) (2 * ℓ))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [dyadicPt_even] at htri hinc
      linarith

private lemma uniform_shell_dyadic_chaining {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {W : Fin n → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    {Δ A B b : ℝ} (hΔ_pos : 0 < Δ) (hΔn : 9216 ≤ Δ * n)
    (hA0 : 0 < A) (hB1 : B < 1) (hAB : A < B) (hb_pos : 0 < b)
    (hW_len : B - A = b / 2)
    (hA_var : A * (1 - A) ≤ b) (hB_var : B * (1 - B) ≤ b)
    (hΔ_le_b : Δ ≤ b) :
    P.real {ω | ∃ p ∈ Set.Icc A B,
      (1 / 2 : ℝ) * Real.sqrt (Δ * b) ≤ |empiricalCdfOfFintype (fun i ↦ W i ω) p - p|} ≤
      8 * Real.exp (-Δ * n / 2304) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨by simp [ν, Real.volume_Ioo]⟩
  have hν_Iic : ∀ r ∈ Set.Icc (0 : ℝ) 1, ν.real (Set.Iic r) = r := by
    intro r ⟨hr0, hr1⟩
    rcases hr1.eq_or_lt with rfl | hr_lt1
    · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic 1 = Set.Ioo 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic]
        exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h ↦ ⟨h, h.2.le⟩⟩
      rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hinter,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic r = Set.Ioc 0 r := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hr_lt1⟩, h2⟩⟩
      rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hinter,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr0]
  have hν_Ioc : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ν.real (Set.Ioc u v) = v - u := by
    intro u v hu0 huv hv1
    have hdiff : Set.Iic v \ Set.Iic u = Set.Ioc u v := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le, and_comm]
    rw [← hdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr huv) measurableSet_Iic,
      hν_Iic v ⟨hu0.trans huv, hv1⟩, hν_Iic u ⟨hu0, huv.trans hv1⟩]
  set T : ℝ := 8 * Real.sqrt (b / Δ)
  let S_M : Finset ℕ := (Finset.range (Nat.ceil T + 1)).filter fun M ↦ T ≤ (2 ^ M : ℝ)
  have hS_ne : S_M.Nonempty := by
    refine ⟨Nat.ceil T, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
    exact (Nat.le_ceil T).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil T)).le)
  set M : ℕ := S_M.min' hS_ne
  have hM_mem := Finset.min'_mem S_M hS_ne
  have hM_le_ceil : M ≤ Nat.ceil T :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1)
  have hM_spec : T ≤ (2 ^ M : ℝ) := (Finset.mem_filter.mp hM_mem).2
  have hM_min : ∀ m < M, (2 ^ m : ℝ) < T := by
    intro m hm
    by_contra! hge
    exact absurd (Finset.min'_le S_M m (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hm.trans (Nat.lt_succ_of_le hM_le_ceil)), hge⟩)) (not_le_of_gt hm)
  set sΔb : ℝ := Real.sqrt (Δ * b)
  have hsΔb_pos : 0 < sΔb := Real.sqrt_pos.mpr (mul_pos hΔ_pos hb_pos)
  set η_base : ℝ := (1 / 4 : ℝ) * sΔb
  let η_level : ℕ → ℝ := fun m ↦ (1 / 48 : ℝ) * Real.sqrt ((3 / 4 : ℝ) ^ m) * sΔb
  have hdisc_le : (B - A) / ((2 ^ M : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * sΔb := by
    have hT_pos : 0 < T := by positivity
    have h1 : (B - A) / ((2 ^ M : ℕ) : ℝ) ≤ (b / 2) / T := by
      rw [hW_len]
      exact div_le_div_of_nonneg_left (by positivity) hT_pos (by exact_mod_cast hM_spec)
    have h2 : (b / 2) / T = (1 / 16 : ℝ) * sΔb := by
      have hsq : Real.sqrt (b / Δ) * Real.sqrt (Δ * b) = b := by
        rw [← Real.sqrt_mul (by positivity)]
        have hmul : (b / Δ) * (Δ * b) = b ^ 2 := by field_simp
        rw [hmul, Real.sqrt_sq hb_pos.le]
      have hrt : 0 < Real.sqrt (b / Δ) := Real.sqrt_pos.mpr (div_pos hb_pos hΔ_pos)
      have hrt_ne : Real.sqrt (b / Δ) ≠ 0 := hrt.ne'
      dsimp only [T, sΔb]
      calc
        (b / 2) / (8 * Real.sqrt (b / Δ))
          = (Real.sqrt (b / Δ) * Real.sqrt (Δ * b)) / (16 * Real.sqrt (b / Δ)) := by
              rw [hsq]; ring
        _ = (1 / 16 : ℝ) * Real.sqrt (Δ * b) := by
              field_simp
    exact h1.trans_eq h2
  have hsum_level_le : ∑ m ∈ Finset.range M, η_level m ≤ (3 / 16 : ℝ) * sΔb := by
    have h34 : ∀ m : ℕ, Real.sqrt ((3 / 4 : ℝ) ^ m) ≤ (8 / 9 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Real.sqrt_mul (by positivity), pow_succ]
        have hstep : Real.sqrt (3 / 4) ≤ 8 / 9 :=
          (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
        exact mul_le_mul ih hstep (Real.sqrt_nonneg _) (by positivity)
    have hterm : ∀ m : ℕ, η_level m ≤ (1 / 48 : ℝ) * sΔb * (8 / 9 : ℝ) ^ m := fun m ↦ by
      dsimp only [η_level]
      have h1 := mul_le_mul_of_nonneg_left (h34 m) (by norm_num : (0 : ℝ) ≤ 1 / 48)
      have h2 := mul_le_mul_of_nonneg_right h1 hsΔb_pos.le
      linarith
    have hgeom : ∑ m ∈ Finset.range M, (8 / 9 : ℝ) ^ m ≤ 9 := by
      have h9 := geom_sum_eq (show (8 / 9 : ℝ) ≠ 1 by norm_num) M
      have h9' : ∑ m ∈ Finset.range M, (8 / 9 : ℝ) ^ m = 9 - 9 * (8 / 9 : ℝ) ^ M := by
        rw [h9]; ring
      have hpos : 0 ≤ (8 / 9 : ℝ) ^ M := by positivity
      linarith
    calc
      ∑ m ∈ Finset.range M, η_level m
        ≤ ∑ m ∈ Finset.range M, (1 / 48 : ℝ) * sΔb * (8 / 9 : ℝ) ^ m :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (1 / 48 : ℝ) * sΔb * ∑ m ∈ Finset.range M, (8 / 9 : ℝ) ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 48 : ℝ) * sΔb * 9 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (3 / 16 : ℝ) * sΔb := by ring
  let ShellEvent : Set Ω := {ω | ∃ p ∈ Set.Icc A B,
    (1 / 2 : ℝ) * sΔb ≤ |empiricalCdfOfFintype (fun i ↦ W i ω) p - p|}
  let BadA : Set Ω := {ω | η_base ≤ |empiricalCdfOfFintype (fun i ↦ W i ω) A - A|}
  let BadB : Set Ω := {ω | η_base ≤ |empiricalCdfOfFintype (fun i ↦ W i ω) B - B|}
  let BadInc : ℕ → ℕ → Set Ω := fun m ℓ ↦
    {ω | η_level m ≤
      |(empiricalCdfOfFintype (fun i ↦ W i ω) (dyadicPt A (B - A) (m + 1) (2 * ℓ + 1)) -
          dyadicPt A (B - A) (m + 1) (2 * ℓ + 1)) -
       (empiricalCdfOfFintype (fun i ↦ W i ω) (dyadicPt A (B - A) (m + 1) (2 * ℓ)) -
          dyadicPt A (B - A) (m + 1) (2 * ℓ))|}
  have hShell_sub : ShellEvent ⊆
      BadA ∪ BadB ∪ ⋃ m ∈ Finset.range M, ⋃ ℓ ∈ Finset.range (2 ^ m), BadInc m ℓ := by
    intro ω hω
    rcases hω with ⟨p, hp, hp_ge⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨hA_lt, hB_lt⟩, hinc_lt⟩
    simp only [BadA, BadB, BadInc, Set.mem_ofPred_eq, not_le] at hA_lt hB_lt hinc_lt
    let g : ℝ → ℝ := fun r ↦ empiricalCdfOfFintype (fun i ↦ W i ω) r - r
    have hchain := dyadic_chaining_bound g hAB.le M hA_lt hB_lt
      fun m hm ℓ hℓ ↦ hinc_lt m hm ℓ hℓ
    have h716 : η_base + ∑ m ∈ Finset.range M, η_level m ≤ (7 / 16 : ℝ) * sΔb := by
      dsimp only [η_base]
      linarith
    rcases exists_dyadic_bracket hAB.le hp M with ⟨k, hk, hxL, hxR⟩
    set xL : ℝ := dyadicPt A (B - A) M k
    set xR : ℝ := dyadicPt A (B - A) M (k + 1)
    have hxL_lt : |g xL| < (7 / 16 : ℝ) * sΔb :=
      (hchain k hk.le).trans_le h716
    have hxR_lt : |g xR| < (7 / 16 : ℝ) * sΔb :=
      (hchain (k + 1) hk).trans_le h716
    have hwidth : xR - xL ≤ (1 / 16 : ℝ) * sΔb := by
      have heq : xR - xL = (B - A) / ((2 ^ M : ℕ) : ℝ) := by
        simp only [xL, xR, dyadicPt]
        push_cast
        ring
      rwa [heq]
    have hemp_mono : Monotone (empiricalCdfOfFintype (fun i ↦ W i ω)) :=
      fun r₁ r₂ hr ↦ monotone_empiricalCdfOfFintype (fun i ↦ W i ω) hr
    have hup : g p < (1 / 2 : ℝ) * sΔb := by
      have h1 : g p ≤ g xR + (xR - xL) := by
        have hmono1 := hemp_mono hxR
        dsimp only [g]
        linarith
      have h2 : g xR ≤ |g xR| := le_abs_self _
      linarith
    have hlow : -((1 / 2 : ℝ) * sΔb) < g p := by
      have h1 : g xL - (xR - xL) ≤ g p := by
        have hmono2 := hemp_mono hxL
        dsimp only [g]
        linarith
      have h2 : -|g xL| ≤ g xL := neg_abs_le _
      linarith
    have habs_lt : |g p| < (1 / 2 : ℝ) * sΔb := abs_lt.mpr ⟨hlow, hup⟩
    exact absurd hp_ge (not_le_of_gt habs_lt)
  have hBadA_le : P.real BadA ≤ 2 * Real.exp (-Δ * n / 2304) := by
    have hBadA_eq : BadA = {ω | η_base ≤
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic A).indicator (1 : ℝ → ℝ) (W i ω) -
          ν.real (Set.Iic A)|} := by
      ext ω
      simp only [BadA, Set.mem_ofPred_eq, empiricalCdfOfFintype_apply, Fintype.card_fin,
        hν_Iic A ⟨hA0.le, hAB.le.trans hB1.le⟩]
    rw [hBadA_eq]
    have hvarA : ν.real (Set.Iic A) * (1 - ν.real (Set.Iic A)) ≤ b := by
      rwa [hν_Iic A ⟨hA0.le, hAB.le.trans hB1.le⟩]
    have hbase := measureReal_abs_mean_indicator_sub_ge_le hindep hW measurableSet_Iic
      hb_pos hvarA (by positivity : 0 < η_base)
    have hexp_le : Real.exp (-(n : ℝ) * η_base ^ 2 / (2 * (b + η_base / 3))) ≤
        Real.exp (-Δ * n / 2304) := by
      refine Real.exp_le_exp.mpr ?_
      have hη_le_b : η_base / 3 ≤ b := by
        have hsq : sΔb ≤ b := by
          calc
            sΔb = Real.sqrt (Δ * b) := rfl
            _ ≤ Real.sqrt (b * b) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΔ_le_b hb_pos.le)
            _ = b := Real.sqrt_mul_self hb_pos.le
        dsimp only [η_base]
        linarith
      have hη_sq : η_base ^ 2 = (1 / 16 : ℝ) * (Δ * b) := by
        dsimp only [η_base, sΔb]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hnum : (n : ℝ) * η_base ^ 2 = ((Δ * n) / 16) * b := by
        rw [hη_sq]
        ring
      have hden_pos : 0 < 2 * (b + η_base / 3) := by positivity
      have hden_le : 2 * (b + η_base / 3) ≤ 4 * b := by linarith
      have hdiv : ((Δ * n) / 16) * b / (4 * b) ≤ (n : ℝ) * η_base ^ 2 / (2 * (b + η_base / 3)) := by
        rw [hnum]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hsimp : ((Δ * n) / 16) * b / (4 * b) = Δ * n / 64 := by
        have hb_ne : b ≠ 0 := hb_pos.ne'
        field_simp
        ring
      rw [hsimp] at hdiv
      have hneg : Δ * n / 2304 ≤ (n : ℝ) * η_base ^ 2 / (2 * (b + η_base / 3)) := by
        linarith [show (0 : ℝ) ≤ Δ * n by positivity]
      simpa [neg_div] using neg_le_neg hneg
    exact hbase.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have hBadB_le : P.real BadB ≤ 2 * Real.exp (-Δ * n / 2304) := by
    have hBadB_eq : BadB = {ω | η_base ≤
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic B).indicator (1 : ℝ → ℝ) (W i ω) -
          ν.real (Set.Iic B)|} := by
      ext ω
      simp only [BadB, Set.mem_ofPred_eq, empiricalCdfOfFintype_apply, Fintype.card_fin,
        hν_Iic B ⟨hA0.le.trans hAB.le, hB1.le⟩]
    rw [hBadB_eq]
    have hvarB : ν.real (Set.Iic B) * (1 - ν.real (Set.Iic B)) ≤ b := by
      rwa [hν_Iic B ⟨hA0.le.trans hAB.le, hB1.le⟩]
    have hbase := measureReal_abs_mean_indicator_sub_ge_le hindep hW measurableSet_Iic
      hb_pos hvarB (by positivity : 0 < η_base)
    have hexp_le : Real.exp (-(n : ℝ) * η_base ^ 2 / (2 * (b + η_base / 3))) ≤
        Real.exp (-Δ * n / 2304) := by
      refine Real.exp_le_exp.mpr ?_
      have hη_le_b : η_base / 3 ≤ b := by
        have hsq : sΔb ≤ b := by
          calc
            sΔb = Real.sqrt (Δ * b) := rfl
            _ ≤ Real.sqrt (b * b) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΔ_le_b hb_pos.le)
            _ = b := Real.sqrt_mul_self hb_pos.le
        dsimp only [η_base]
        linarith
      have hη_sq : η_base ^ 2 = (1 / 16 : ℝ) * (Δ * b) := by
        dsimp only [η_base, sΔb]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hnum : (n : ℝ) * η_base ^ 2 = ((Δ * n) / 16) * b := by
        rw [hη_sq]
        ring
      have hden_pos : 0 < 2 * (b + η_base / 3) := by positivity
      have hden_le : 2 * (b + η_base / 3) ≤ 4 * b := by linarith
      have hdiv : ((Δ * n) / 16) * b / (4 * b) ≤ (n : ℝ) * η_base ^ 2 / (2 * (b + η_base / 3)) := by
        rw [hnum]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hsimp : ((Δ * n) / 16) * b / (4 * b) = Δ * n / 64 := by
        have hb_ne : b ≠ 0 := hb_pos.ne'
        field_simp
        ring
      rw [hsimp] at hdiv
      have hneg : Δ * n / 2304 ≤ (n : ℝ) * η_base ^ 2 / (2 * (b + η_base / 3)) := by
        linarith [show (0 : ℝ) ≤ Δ * n by positivity]
      simpa [neg_div] using neg_le_neg hneg
    exact hbase.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have hInc_le : ∀ m < M, ∀ ℓ < 2 ^ m,
      P.real (BadInc m ℓ) ≤ 2 * Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304))) := by
    intro m hm ℓ hℓ
    set u : ℝ := dyadicPt A (B - A) (m + 1) (2 * ℓ)
    set v : ℝ := dyadicPt A (B - A) (m + 1) (2 * ℓ + 1)
    have hu_mem : u ∈ Set.Icc A B := dyadicPt_mem_Icc hAB.le (m + 1) (2 * ℓ) (by omega)
    have hv_mem : v ∈ Set.Icc A B := dyadicPt_mem_Icc hAB.le (m + 1) (2 * ℓ + 1) (by omega)
    have hu0 : 0 ≤ u := hA0.le.trans hu_mem.1
    have huv_le : u ≤ v := dyadicPt_mono_k A (B - A) (sub_nonneg.mpr hAB.le) (m + 1) (by omega)
    have hv1 : v ≤ 1 := hv_mem.2.trans hB1.le
    set wm : ℝ := b / (2 ^ (m + 2) : ℝ)
    have hwm_pos : 0 < wm := by positivity
    have hvu_eq : v - u = wm := by
      simp only [u, v, dyadicPt, wm]
      rw [hW_len]
      push_cast
      rw [pow_add]
      ring
    have hset_ind : BadInc m ℓ = {ω | η_level m ≤
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Ioc u v).indicator (1 : ℝ → ℝ) (W i ω) -
          ν.real (Set.Ioc u v)|} := by
      ext ω
      change η_level m ≤
        |(empiricalCdfOfFintype (fun i ↦ W i ω) v - v) -
         (empiricalCdfOfFintype (fun i ↦ W i ω) u - u)| ↔
        η_level m ≤
          |(n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Ioc u v).indicator (1 : ℝ → ℝ) (W i ω) -
            ν.real (Set.Ioc u v)|
      simp only [empiricalCdfOfFintype_apply, Fintype.card_fin, hν_Ioc u v hu0 huv_le hv1]
      have hsum_ioc : ∑ i : Fin n, (Set.Ioc u v).indicator (1 : ℝ → ℝ) (W i ω) =
          ∑ i : Fin n, (Set.Iic v).indicator (1 : ℝ → ℝ) (W i ω) -
          ∑ i : Fin n, (Set.Iic u).indicator (1 : ℝ → ℝ) (W i ω) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : W i ω ≤ u
        · have h2 : W i ω ≤ v := h1.trans huv_le
          have hnot_ioc : W i ω ∉ Set.Ioc u v := fun h ↦ not_lt_of_ge h1 h.1
          rw [Set.indicator_of_notMem hnot_ioc, Set.indicator_of_mem h2,
            Set.indicator_of_mem h1, sub_self]
        · have hlt : u < W i ω := lt_of_not_ge h1
          by_cases h2 : W i ω ≤ v
          · have hioc : W i ω ∈ Set.Ioc u v := ⟨hlt, h2⟩
            rw [Set.indicator_of_mem hioc, Set.indicator_of_mem h2,
              Set.indicator_of_notMem h1, sub_zero]
          · have hnot_ioc : W i ω ∉ Set.Ioc u v := fun h ↦ h2 h.2
            rw [Set.indicator_of_notMem hnot_ioc, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem h1, sub_self]
      have hrearr : ((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic v).indicator (1 : ℝ → ℝ) (W i ω) - v) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic u).indicator (1 : ℝ → ℝ) (W i ω) - u) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Ioc u v).indicator (1 : ℝ → ℝ) (W i ω) - (v - u) := by
        rw [hsum_ioc]
        ring
      rw [hrearr]
    rw [hset_ind]
    have hvar_uv : ν.real (Set.Ioc u v) * (1 - ν.real (Set.Ioc u v)) ≤ wm := by
      rw [hν_Ioc u v hu0 huv_le hv1, hvu_eq]
      have hwm1 : 0 ≤ 1 - wm := by
        have h4 : (4 : ℝ) ≤ (2 ^ (m + 2) : ℝ) := by
          calc
            (4 : ℝ) = 1 * 4 := (one_mul 4).symm
            _ ≤ (2 ^ m : ℝ) * 4 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.one_le_two_pow) (by norm_num)
            _ = (2 ^ (m + 2) : ℝ) := by rw [pow_add]; ring
        have hwm_le : wm ≤ b / 4 := div_le_div_of_nonneg_left hb_pos.le (by norm_num) h4
        have hb2 : b ≤ 2 := by linarith
        linarith
      nlinarith
    have hconc := measureReal_abs_mean_indicator_sub_ge_le hindep hW measurableSet_Ioc
      hwm_pos hvar_uv (by positivity : 0 < η_level m)
    have hexp_le : Real.exp (-(n : ℝ) * η_level m ^ 2 / (2 * (wm + η_level m / 3))) ≤
        Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304))) := by
      refine Real.exp_le_exp.mpr ?_
      have hη_sq : η_level m ^ 2 = (1 / 2304 : ℝ) * (3 / 4 : ℝ) ^ m * (Δ * b) := by
        dsimp only [η_level, sΔb]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have hden_pos : 0 < 2 * (wm + η_level m / 3) := by positivity
      have hden_le : 2 * (wm + η_level m / 3) ≤ 4 * max wm (η_level m / 3) := by
        linarith [le_max_left wm (η_level m / 3), le_max_right wm (η_level m / 3)]
      have hdiv_max : (n : ℝ) * η_level m ^ 2 / (4 * max wm (η_level m / 3)) ≤
          (n : ℝ) * η_level m ^ 2 / (2 * (wm + η_level m / 3)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have htarget_le : (3 / 2 : ℝ) ^ m * (Δ * n / 2304) ≤
          (n : ℝ) * η_level m ^ 2 / (4 * max wm (η_level m / 3)) := by
        rcases le_total wm (η_level m / 3) with hle | hle
        · rw [max_eq_right hle]
          have h2m_lt_T : (2 ^ m : ℝ) < T := hM_min m hm
          have hlin_part : (3 / 2 : ℝ) ^ m * (Δ * n / 2304) ≤
              (n : ℝ) * η_level m ^ 2 / (4 * (η_level m / 3)) := by
            have hsimp : (n : ℝ) * η_level m ^ 2 / (4 * (η_level m / 3)) =
                (3 / 4 : ℝ) * ((n : ℝ) * η_level m) := by
              have hη_ne : η_level m ≠ 0 := by positivity
              field_simp
            rw [hsimp]
            have h32_le : (3 / 2 : ℝ) ^ m * Real.sqrt Δ ≤
                36 * Real.sqrt ((3 / 4 : ℝ) ^ m) * Real.sqrt b := by
              have hprod : (3 / 2 : ℝ) ^ m = (2 ^ m : ℝ) * (3 / 4 : ℝ) ^ m := by
                rw [← mul_pow]; norm_num
              have h34_le_sqrt : (3 / 4 : ℝ) ^ m ≤ Real.sqrt ((3 / 4 : ℝ) ^ m) := by
                refine Real.le_sqrt_of_sq_le ?_
                rw [sq]
                exact mul_le_of_le_one_right (by positivity)
                  (pow_le_one₀ (by positivity) (by norm_num))
              have hrt_mul : Real.sqrt (b / Δ) * Real.sqrt Δ = Real.sqrt b := by
                rw [← Real.sqrt_mul (by positivity)]
                have hdiv_eq : (b / Δ) * Δ = b := by field_simp
                rw [hdiv_eq]
              calc
                (3 / 2 : ℝ) ^ m * Real.sqrt Δ
                  = (2 ^ m : ℝ) * (3 / 4 : ℝ) ^ m * Real.sqrt Δ := by rw [hprod]
                _ ≤ (8 * Real.sqrt (b / Δ)) * Real.sqrt ((3 / 4 : ℝ) ^ m) * Real.sqrt Δ := by
                    gcongr
                _ = 8 * Real.sqrt ((3 / 4 : ℝ) ^ m) * (Real.sqrt (b / Δ) * Real.sqrt Δ) := by ring
                _ = 8 * Real.sqrt ((3 / 4 : ℝ) ^ m) * Real.sqrt b := by rw [hrt_mul]
                _ ≤ 36 * Real.sqrt ((3 / 4 : ℝ) ^ m) * Real.sqrt b :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
                      (Real.sqrt_nonneg _)
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
            have hmul_rt :=
              mul_le_mul_of_nonneg_left h32_le (mul_nonneg hn_pos.le (Real.sqrt_nonneg Δ))
            have hsqΔ : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
            have hsqΔb : Real.sqrt Δ * Real.sqrt b = sΔb := (Real.sqrt_mul hΔ_pos.le b).symm
            dsimp only [η_level]
            calc
              (3 / 2 : ℝ) ^ m * (Δ * n / 2304)
                = ((n : ℝ) * Real.sqrt Δ * ((3 / 2 : ℝ) ^ m * Real.sqrt Δ)) / 2304 := by
                    rw [show ((n : ℝ) * Real.sqrt Δ * ((3 / 2 : ℝ) ^ m * Real.sqrt Δ)) =
                        (3 / 2 : ℝ) ^ m * ((Real.sqrt Δ * Real.sqrt Δ) * n) by ring, hsqΔ]
                    ring
              _ ≤ ((n : ℝ) * Real.sqrt Δ *
                    (36 * Real.sqrt ((3 / 4 : ℝ) ^ m) * Real.sqrt b)) / 2304 :=
                    div_le_div_of_nonneg_right hmul_rt (by norm_num)
              _ = (3 / 4 : ℝ) * ((n : ℝ) * ((1 / 48 : ℝ) * Real.sqrt ((3 / 4 : ℝ) ^ m) *
                    (Real.sqrt Δ * Real.sqrt b))) := by ring
              _ = (3 / 4 : ℝ) * ((n : ℝ) * ((1 / 48 : ℝ) * Real.sqrt ((3 / 4 : ℝ) ^ m) * sΔb)) := by
                    rw [hsqΔb]
          exact hlin_part
        · rw [max_eq_left hle]
          have hvar_part : (n : ℝ) * η_level m ^ 2 / (4 * wm) =
              (3 / 2 : ℝ) ^ m * (Δ * n / 2304) := by
            rw [hη_sq]
            dsimp only [wm]
            have h2m : (2 ^ m : ℝ) ≠ 0 := by positivity
            have hb_ne : b ≠ 0 := hb_pos.ne'
            have hpow_mul : (3 / 4 : ℝ) ^ m * (2 ^ m : ℝ) = (3 / 2 : ℝ) ^ m := by
              rw [← mul_pow]; norm_num
            have hlhs : (n : ℝ) * ((1 / 2304 : ℝ) * (3 / 4 : ℝ) ^ m * (Δ * b)) /
                (4 * (b / (2 ^ (m + 2) : ℝ))) =
                ((3 / 4 : ℝ) ^ m * (2 ^ m : ℝ)) * (Δ * n / 2304) := by
              rw [pow_add]
              norm_num
              field_simp
            rw [hlhs, hpow_mul]
          exact hvar_part.ge
      have hneg := neg_le_neg (htarget_le.trans hdiv_max)
      simpa [neg_div] using hneg
    exact hconc.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have hM_sum : ∑ m ∈ Finset.range M, ∑ _ℓ ∈ Finset.range (2 ^ m),
      (2 * Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304)))) ≤ 4 * Real.exp (-Δ * n / 2304) := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hexp_m : ∀ m : ℕ, (2 ^ m : ℝ) * Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304))) ≤
        (1 / 2 : ℝ) ^ m * Real.exp (-Δ * n / 2304) := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [← neg_div]
      · have hbern : 1 + (m : ℝ) * (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ m := by
          have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) m
          have h1 : (1 + (1 / 2 : ℝ)) ^ m = (3 / 2 : ℝ) ^ m := by norm_num
          linarith
        have hdiff_ge : 2 * (m : ℝ) ≤ ((3 / 2 : ℝ) ^ m - 1) * (Δ * n / 2304) := by
          have h1 : (m : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ m - 1 := by linarith
          have h2 : (4 : ℝ) ≤ Δ * n / 2304 := by linarith
          nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
        have hexp_le : Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304))) ≤
            Real.exp (-2 * (m : ℝ)) * Real.exp (-Δ * n / 2304) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hneg : -((3 / 2 : ℝ) ^ m * (Δ * n / 2304)) ≤ -2 * (m : ℝ) + -(Δ * n / 2304) := by
            linarith
          simpa [neg_div] using hneg
        have h2e : (2 : ℝ) * Real.exp (-2) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          have hpos : 0 < Real.exp 2 := Real.exp_pos 2
          rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num)]
          linarith
        have hpow_le : (2 ^ m : ℝ) * Real.exp (-2 * (m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
          have he_pow : Real.exp (-2 * (m : ℝ)) = (Real.exp (-2)) ^ m := by
            rw [← Real.exp_nat_mul]
            ring_nf
          rw [he_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h2e m
        calc
          (2 ^ m : ℝ) * Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304)))
            ≤ (2 ^ m : ℝ) * (Real.exp (-2 * (m : ℝ)) * Real.exp (-Δ * n / 2304)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = ((2 ^ m : ℝ) * Real.exp (-2 * (m : ℝ))) * Real.exp (-Δ * n / 2304) := by ring
          _ ≤ (1 / 2 : ℝ) ^ m * Real.exp (-Δ * n / 2304) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    have hgeom2 : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m ≤ 2 := by
      have h := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) M
      have h2 : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ M := by
        rw [h]; ring
      have hpos : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
      linarith
    calc
      ∑ m ∈ Finset.range M, ∑ _ℓ ∈ Finset.range (2 ^ m),
          (2 * Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304))))
        = ∑ m ∈ Finset.range M,
            (2 ^ m : ℝ) * (2 * Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304)))) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; rfl
      _ ≤ ∑ m ∈ Finset.range M, 2 * ((1 / 2 : ℝ) ^ m * Real.exp (-Δ * n / 2304)) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hm := mul_le_mul_of_nonneg_left (hexp_m m) (by norm_num : (0 : ℝ) ≤ 2)
          nlinarith [hm]
      _ = (2 * Real.exp (-Δ * n / 2304)) * ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ ≤ (2 * Real.exp (-Δ * n / 2304)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom2 (by positivity)
      _ = 4 * Real.exp (-Δ * n / 2304) := by ring
  have hunion_bound : P.real (⋃ m ∈ Finset.range M, ⋃ ℓ ∈ Finset.range (2 ^ m), BadInc m ℓ) ≤
      4 * Real.exp (-Δ * n / 2304) := by
    have h1 := measureReal_biUnion_finset_le (μ := P) (Finset.range M)
      (fun m ↦ ⋃ ℓ ∈ Finset.range (2 ^ m), BadInc m ℓ)
    have h2 : ∑ m ∈ Finset.range M, P.real (⋃ ℓ ∈ Finset.range (2 ^ m), BadInc m ℓ) ≤
        ∑ m ∈ Finset.range M, ∑ ℓ ∈ Finset.range (2 ^ m), P.real (BadInc m ℓ) :=
      Finset.sum_le_sum fun m _ ↦ measureReal_biUnion_finset_le (μ := P) (Finset.range (2 ^ m))
        (BadInc m)
    have h3 : ∑ m ∈ Finset.range M, ∑ ℓ ∈ Finset.range (2 ^ m), P.real (BadInc m ℓ) ≤
        ∑ m ∈ Finset.range M, ∑ _ℓ ∈ Finset.range (2 ^ m),
          (2 * Real.exp (-((3 / 2 : ℝ) ^ m * (Δ * n / 2304)))) :=
      Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun ℓ hℓ ↦
        hInc_le m (Finset.mem_range.mp hm) ℓ (Finset.mem_range.mp hℓ)
    exact h1.trans (h2.trans (h3.trans hM_sum))
  have htotal : P.real ShellEvent ≤
      P.real BadA + P.real BadB +
        P.real (⋃ m ∈ Finset.range M, ⋃ ℓ ∈ Finset.range (2 ^ m), BadInc m ℓ) := by
    have hu0 : P.real ShellEvent ≤
        P.real (BadA ∪ BadB ∪ ⋃ m ∈ Finset.range M, ⋃ ℓ ∈ Finset.range (2 ^ m), BadInc m ℓ) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hShell_sub)
    have hu1 : P.real (BadA ∪ BadB ∪ ⋃ m ∈ Finset.range M, ⋃ ℓ ∈ Finset.range (2 ^ m), BadInc m ℓ) ≤
        P.real (BadA ∪ BadB) +
          P.real (⋃ m ∈ Finset.range M, ⋃ ℓ ∈ Finset.range (2 ^ m), BadInc m ℓ) :=
      measureReal_union_le_add P _ _
    have hu2 : P.real (BadA ∪ BadB) ≤ P.real BadA + P.real BadB :=
      measureReal_union_le_add P _ _
    linarith
  linarith

private lemma uniform_dyadic_shell_prob_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {W : Fin n → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔn : 9216 ≤ Δ * n)
    {A B : ℝ} (hA0 : 0 < A) (hB1 : B < 1) (hAB : A < B) (_hb_pos : 0 < B - A)
    (hvar_up : A * (1 - A) ≤ 2 * (B - A) ∧ B * (1 - B) ≤ 2 * (B - A))
    (hvar_low : ∀ p ∈ Set.Icc A B, (B - A) / 2 ≤ p * (1 - p))
    (hΔ_le : Δ ≤ 2 * (B - A)) :
    P.real {ω | ∃ p ∈ Set.Icc A B,
      Δ ≤ p * (1 - p) ∧
        Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|} ≤
      8 * Real.exp (-Δ * n / 2304) := by
  set b : ℝ := 2 * (B - A)
  have hb_pos' : 0 < b := by positivity
  have hsub : {ω | ∃ p ∈ Set.Icc A B, Δ ≤ p * (1 - p) ∧
      Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|} ⊆
      {ω | ∃ p ∈ Set.Icc A B,
        (1 / 2 : ℝ) * Real.sqrt (Δ * b) ≤ |empiricalCdfOfFintype (fun i ↦ W i ω) p - p|} := by
    rintro ω ⟨p, hp, _, hp_diff⟩
    refine ⟨p, hp, ?_⟩
    have hlow : (1 / 2 : ℝ) * Real.sqrt (Δ * b) ≤ Real.sqrt (Δ * (p * (1 - p))) := by
      have h14 : (1 / 4 : ℝ) * b ≤ p * (1 - p) := by
        have := hvar_low p hp
        dsimp only [b]
        linarith
      calc
        (1 / 2 : ℝ) * Real.sqrt (Δ * b)
          = Real.sqrt (1 / 4) * Real.sqrt (Δ * b) := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (Δ * ((1 / 4 : ℝ) * b)) := by
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4) (Δ * b)]
            ring_nf
        _ ≤ Real.sqrt (Δ * (p * (1 - p))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h14 hΔ_pos.le)
    rw [abs_sub_comm]
    exact hlow.trans hp_diff
  exact (measureReal_mono hsub).trans (uniform_shell_dyadic_chaining hindep hW hΔ_pos hΔn
    hA0 hB1 hAB hb_pos' (by dsimp only [b]; ring) hvar_up.1 hvar_up.2 hΔ_le)

private lemma two_pow_le_of_mul_log {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : (k : ℝ) * Real.log 2 ≤ Real.log x) : (2 : ℝ) ^ k ≤ x := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
  exact (Real.exp_le_exp.mpr hk).trans_eq (Real.exp_log hx)

private lemma le_two_pow_of_log_lt {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : Real.log x < (k : ℝ) * Real.log 2) : x ≤ (2 : ℝ) ^ k := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
  exact (Real.exp_log hx).symm.trans_le (Real.exp_lt_exp.mpr hk).le

private lemma exists_dyadic_subinterval {q Δ : ℝ} (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    (hΔ_pos : 0 < Δ) (hΔ_le_q : Δ ≤ q) :
    ∃ j ≤ Nat.floor (Real.log (1 / (2 * Δ)) / Real.log 2),
      q ∈ Set.Icc ((1 / 2 : ℝ) ^ (j + 2)) ((1 / 2 : ℝ) ^ (j + 1)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set j : ℕ := Nat.floor (Real.log (1 / (2 * q)) / Real.log 2)
  have h12q_ge1 : 1 ≤ 1 / (2 * q) := (one_le_div (by positivity)).mpr (by linarith)
  have hj_nonneg : 0 ≤ Real.log (1 / (2 * q)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg h12q_ge1) hlog2_pos.le
  have hj_le_K : j ≤ Nat.floor (Real.log (1 / (2 * Δ)) / Real.log 2) :=
    Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity) (by linarith)))
      hlog2_pos.le)
  have hj_le_real : (j : ℝ) ≤ Real.log (1 / (2 * q)) / Real.log 2 := Nat.floor_le hj_nonneg
  have hreal_lt_j1 : Real.log (1 / (2 * q)) / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_upper : q ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    have h2 := two_pow_le_of_mul_log (by positivity) ((le_div_iff₀ hlog2_pos).mp hj_le_real)
    have h2' : (2 : ℝ) ^ j ≤ (2 * q)⁻¹ := by simpa [one_div] using h2
    have h2'' : 2 * q ≤ ((2 : ℝ) ^ j)⁻¹ :=
      (le_inv_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) (by positivity)).mp h2'
    rw [one_div, inv_pow, pow_succ, mul_inv, le_mul_inv_iff₀ (by positivity : (0 : ℝ) < 2)]
    linarith
  have hq_lower : (1 / 2 : ℝ) ^ (j + 2) ≤ q := by
    have h1 : Real.log (1 / (2 * q)) < (((j + 1 : ℕ) : ℝ)) * Real.log 2 := by
      push_cast; exact (div_lt_iff₀ hlog2_pos).mp hreal_lt_j1
    have h2 := le_two_pow_of_log_lt (by positivity) h1
    have h2' : (2 * q)⁻¹ ≤ (2 : ℝ) ^ (j + 1) := by simpa [one_div] using h2
    have h2'' : ((2 : ℝ) ^ (j + 1))⁻¹ ≤ 2 * q := by
      rw [inv_le_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1)) (by positivity)]
      exact h2'
    have hq_ge : ((2 : ℝ) ^ (j + 1))⁻¹ / 2 ≤ q :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    have hpow_eq : (1 / 2 : ℝ) ^ (j + 2) = ((2 : ℝ) ^ (j + 1))⁻¹ / 2 := by
      rw [one_div, inv_pow, pow_succ]
      ring
    exact hpow_eq.trans_le hq_ge
  exact ⟨j, hj_le_K, hq_lower, hq_upper⟩

private lemma uniform_bartlMendelson_dkw_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {W : Fin n → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ9216 : 9216 ≤ Δ * n)
    (hpoly_exp : 4 * Real.log n + 2 ≤ Real.exp (Δ * n / 4608)) :
    P.real {ω | ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      Δ ≤ p * (1 - p) ∧
        Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|} ≤
      bartlMendelsonC0 * Real.exp (-bartlMendelsonC1 * Δ * n) := by
  rcases lt_or_ge (1 / 4 : ℝ) Δ with hΔ_gt | hΔ_le
  · have hempty : {ω | ∃ p ∈ Set.Ioo (0 : ℝ) 1, Δ ≤ p * (1 - p) ∧
        Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p _ hpΔ
      linarith [sq_nonneg (p - 1 / 2)]
    rw [hempty, measureReal_empty]
    exact mul_nonneg bartlMendelsonC0_pos.le (Real.exp_pos _).le
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have h12Δ_ge2 : (2 : ℝ) ≤ 1 / (2 * Δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hlog12Δ_nonneg : 0 ≤ Real.log (1 / (2 * Δ)) := Real.log_nonneg (by linarith)
    set K : ℕ := Nat.floor (Real.log (1 / (2 * Δ)) / Real.log 2)
    let LeftShell : ℕ → Set Ω := fun j ↦
      {ω | ∃ p ∈ Set.Icc ((1 / 2 : ℝ) ^ (j + 2)) ((1 / 2 : ℝ) ^ (j + 1)),
        Δ ≤ p * (1 - p) ∧
          Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|}
    let RightShell : ℕ → Set Ω := fun j ↦
      {ω | ∃ p ∈ Set.Icc (1 - (1 / 2 : ℝ) ^ (j + 1)) (1 - (1 / 2 : ℝ) ^ (j + 2)),
        Δ ≤ p * (1 - p) ∧
          Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|}
    have hcover : {ω | ∃ p ∈ Set.Ioo (0 : ℝ) 1, Δ ≤ p * (1 - p) ∧
        Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|} ⊆
        (⋃ j ∈ Finset.range (K + 1), LeftShell j) ∪
          (⋃ j ∈ Finset.range (K + 1), RightShell j) := by
      intro ω ⟨p, ⟨hp0, hp1⟩, hpΔ, hp_diff⟩
      rcases le_or_gt p (1 / 2) with hp_half | hp_half
      · have hp_ge_Δ : Δ ≤ p := hpΔ.trans (mul_le_of_le_one_right hp0.le (by linarith))
        rcases exists_dyadic_subinterval hp0 hp_half hΔ_pos hp_ge_Δ with ⟨j, hjK, hp_mem⟩
        exact Set.mem_union_left _
          (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hjK))
            ⟨p, hp_mem, hpΔ, hp_diff⟩)
      · set q : ℝ := 1 - p
        have hq0 : 0 < q := by linarith
        have hq_ge_Δ : Δ ≤ q := by
          have hqp : q * (1 - q) = p * (1 - p) := by ring
          exact (hqp ▸ hpΔ).trans (mul_le_of_le_one_right hq0.le (by linarith))
        rcases exists_dyadic_subinterval hq0 (by linarith) hΔ_pos hq_ge_Δ with ⟨j, hjK, hq_mem⟩
        exact Set.mem_union_right _
          (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hjK))
            ⟨p, ⟨by linarith [hq_mem.2], by linarith [hq_mem.1]⟩, hpΔ, hp_diff⟩)
    have hΔ_le_pow : ∀ j ≤ K, Δ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
      intro j hj
      have hj_le : (j : ℝ) ≤ Real.log (1 / (2 * Δ)) / Real.log 2 :=
        (Nat.cast_le.mpr hj).trans (Nat.floor_le (div_nonneg hlog12Δ_nonneg hlog2_pos.le))
      have h2 := two_pow_le_of_mul_log (by positivity) ((le_div_iff₀ hlog2_pos).mp hj_le)
      have h2' : (2 : ℝ) ^ j ≤ (2 * Δ)⁻¹ := by simpa [one_div] using h2
      have h2'' : 2 * Δ ≤ ((2 : ℝ) ^ j)⁻¹ :=
        (le_inv_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) (by positivity)).mp h2'
      rw [one_div, inv_pow, pow_succ, mul_inv, le_mul_inv_iff₀ (by positivity : (0 : ℝ) < 2)]
      linarith
    have hLeft_bound : ∀ j ≤ K, P.real (LeftShell j) ≤ 8 * Real.exp (-Δ * n / 2304) := by
      intro j hj
      set A : ℝ := (1 / 2 : ℝ) ^ (j + 2)
      set B : ℝ := (1 / 2 : ℝ) ^ (j + 1)
      have hA0 : 0 < A := by positivity
      have hB1 : B < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
      have hAB : A < B := by
        dsimp only [A, B]; rw [pow_succ (1 / 2 : ℝ) (j + 1)]
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) by positivity]
      have hBA_eq : B - A = (1 / 2 : ℝ) ^ (j + 2) := by
        dsimp only [A, B]; rw [pow_succ (1 / 2 : ℝ) (j + 1)]; ring
      have h2BA_eq : 2 * (B - A) = B := by rw [hBA_eq, pow_succ (1 / 2 : ℝ) (j + 1)]; ring
      have hvar_up : A * (1 - A) ≤ 2 * (B - A) ∧ B * (1 - B) ≤ 2 * (B - A) := by
        rw [h2BA_eq]
        exact ⟨(mul_le_of_le_one_right hA0.le (by linarith)).trans hAB.le,
          mul_le_of_le_one_right (by positivity) (by linarith)⟩
      have hvar_low : ∀ p ∈ Set.Icc A B, (B - A) / 2 ≤ p * (1 - p) := by
        intro p hp
        have hB12 : B ≤ 1 / 2 :=
          pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero j)
        have hp12 : 1 / 2 ≤ 1 - p := by linarith [hp.2, hB12]
        have h1 : (B - A) / 2 ≤ A / 2 := by rw [hBA_eq]
        nlinarith [hp.1]
      exact uniform_dyadic_shell_prob_le hindep hW hΔ_pos hΔ9216 hA0 hB1 hAB (by linarith)
        hvar_up hvar_low (h2BA_eq ▸ hΔ_le_pow j hj)
    have hRight_bound : ∀ j ≤ K, P.real (RightShell j) ≤ 8 * Real.exp (-Δ * n / 2304) := by
      intro j hj
      set A : ℝ := 1 - (1 / 2 : ℝ) ^ (j + 1)
      set B : ℝ := 1 - (1 / 2 : ℝ) ^ (j + 2)
      have hpow1_lt1 : (1 / 2 : ℝ) ^ (j + 1) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
      have hA0 : 0 < A := by linarith
      have hB1 : B < 1 := by
        dsimp only [B]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2) by positivity]
      have hAB : A < B := by
        dsimp only [A, B]; rw [pow_succ (1 / 2 : ℝ) (j + 1)]
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) by positivity]
      have hBA_eq : B - A = (1 / 2 : ℝ) ^ (j + 2) := by
        dsimp only [A, B]; rw [pow_succ (1 / 2 : ℝ) (j + 1)]; ring
      have h2BA_eq : 2 * (B - A) = (1 / 2 : ℝ) ^ (j + 1) := by
        rw [hBA_eq, pow_succ (1 / 2 : ℝ) (j + 1)]; ring
      have hvar_up : A * (1 - A) ≤ 2 * (B - A) ∧ B * (1 - B) ≤ 2 * (B - A) := by
        rw [h2BA_eq]
        have h1A : 1 - A = (1 / 2 : ℝ) ^ (j + 1) := by dsimp only [A]; ring
        have h1B : 1 - B = (1 / 2 : ℝ) ^ (j + 2) := by dsimp only [B]; ring
        refine ⟨?_, ?_⟩
        · rw [h1A]; exact mul_le_of_le_one_left (by positivity) (by linarith)
        · rw [h1B, pow_succ (1 / 2 : ℝ) (j + 1)]
          exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans (by linarith)
      have hvar_low : ∀ p ∈ Set.Icc A B, (B - A) / 2 ≤ p * (1 - p) := by
        intro p hp
        have hp_ge12 : 1 / 2 ≤ p := by
          linarith [hp.1, show (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 from
            pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero j)]
        have h1p : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 - p := by dsimp only [B] at hp; linarith [hp.2]
        have h1 : (B - A) / 2 ≤ (1 / 2 : ℝ) ^ (j + 2) / 2 := by rw [hBA_eq]
        nlinarith
      have hΔ_le' : Δ ≤ 2 * (B - A) := by rw [h2BA_eq]; exact hΔ_le_pow j hj
      exact uniform_dyadic_shell_prob_le hindep hW hΔ_pos hΔ9216 hA0 hB1 hAB (by linarith)
        hvar_up hvar_low hΔ_le'
    have hK_exp : 2 * ((K : ℝ) + 1) ≤ Real.exp (Δ * n / 4608) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hK_le : (K : ℝ) ≤ 2 * Real.log n := by
        have h1 : (K : ℝ) ≤ Real.log (1 / (2 * Δ)) / Real.log 2 :=
          Nat.floor_le (div_nonneg hlog12Δ_nonneg hlog2_pos.le)
        have h12Δ_le_n : 1 / (2 * Δ) ≤ n := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hlog_le : Real.log (1 / (2 * Δ)) ≤ Real.log n :=
          Real.log_le_log (by positivity) h12Δ_le_n
        have hdiv_le : Real.log (1 / (2 * Δ)) / Real.log 2 ≤ 2 * Real.log n := by
          have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
          rw [div_le_iff₀ hlog2_pos]
          nlinarith
        exact h1.trans hdiv_le
      exact (by linarith : 2 * ((K : ℝ) + 1) ≤ 4 * Real.log n + 2).trans hpoly_exp
    have hunion1 : P.real (⋃ j ∈ Finset.range (K + 1), LeftShell j) ≤
        ((K : ℝ) + 1) * (8 * Real.exp (-Δ * n / 2304)) := by
      have h1 := measureReal_biUnion_finset_le (μ := P) (Finset.range (K + 1)) LeftShell
      have h2 : ∑ j ∈ Finset.range (K + 1), P.real (LeftShell j) ≤
          ∑ _j ∈ Finset.range (K + 1), (8 * Real.exp (-Δ * n / 2304)) :=
        Finset.sum_le_sum fun j hj ↦ hLeft_bound j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      refine h1.trans (h2.trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    have hunion2 : P.real (⋃ j ∈ Finset.range (K + 1), RightShell j) ≤
        ((K : ℝ) + 1) * (8 * Real.exp (-Δ * n / 2304)) := by
      have h1 := measureReal_biUnion_finset_le (μ := P) (Finset.range (K + 1)) RightShell
      have h2 : ∑ j ∈ Finset.range (K + 1), P.real (RightShell j) ≤
          ∑ _j ∈ Finset.range (K + 1), (8 * Real.exp (-Δ * n / 2304)) :=
        Finset.sum_le_sum fun j hj ↦ hRight_bound j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      refine h1.trans (h2.trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    have htotal : P.real {ω | ∃ p ∈ Set.Ioo (0 : ℝ) 1, Δ ≤ p * (1 - p) ∧
        Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|} ≤
        (2 * ((K : ℝ) + 1)) * (8 * Real.exp (-Δ * n / 2304)) := by
      have h1 := (measureReal_mono hcover).trans (measureReal_union_le_add P _ _)
      linarith
    have hexp_comb : Real.exp (Δ * n / 4608) * (8 * Real.exp (-Δ * n / 2304)) =
        bartlMendelsonC0 * Real.exp (-bartlMendelsonC1 * Δ * n) := by
      rw [bartlMendelsonC0_def, bartlMendelsonC1_def,
        show Real.exp (Δ * n / 4608) * (8 * Real.exp (-Δ * n / 2304)) =
          8 * (Real.exp (Δ * n / 4608) * Real.exp (-Δ * n / 2304)) by ring,
        ← Real.exp_add]
      congr 2
      ring
    exact htotal.trans ((mul_le_mul_of_nonneg_right hK_exp (by positivity)).trans_eq hexp_comb)

private lemma poly_log_le_exp_of_delta_n {n : ℕ} {Δ : ℝ}
    (hΔ28000 : 28000 ≤ Δ * n)
    (hΔlog : 9216 * Real.log (Real.log n) + 4608 * Real.log (13 / 18) ≤ Δ * n) :
    4 * Real.log n + 2 ≤ Real.exp (Δ * n / 4608) := by
  rcases le_or_gt (Real.log n) 6 with hlog_le6 | hlog_gt6
  · have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (7 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have he6 : (28 : ℝ) ≤ Real.exp 6 := by
      rw [show (6 : ℝ) = 2 + (2 + 2) by norm_num, Real.exp_add, Real.exp_add]; nlinarith
    exact (by linarith : 4 * Real.log n + 2 ≤ 28).trans
      (he6.trans (Real.exp_le_exp.mpr (by linarith)))
  · have hlog_pos : 0 < Real.log n := by linarith
    have h2ll : 2 * Real.log (Real.log n) + Real.log (13 / 18) ≤ Δ * n / 4608 := by linarith
    have hexp_ll : (13 / 18 : ℝ) * (Real.log n) ^ 2 ≤ Real.exp (Δ * n / 4608) := by
      have hsq : Real.exp (2 * Real.log (Real.log n) + Real.log (13 / 18)) =
          (13 / 18 : ℝ) * (Real.log n) ^ 2 := by
        rw [Real.exp_add, show (2 : ℝ) * Real.log (Real.log n) =
          ((2 : ℕ) : ℝ) * Real.log (Real.log n) by norm_num, Real.exp_nat_mul,
          Real.exp_log hlog_pos, Real.exp_log (by norm_num)]
        ring
      exact hsq ▸ Real.exp_le_exp.mpr h2ll
    have hpoly : 4 * Real.log n + 2 ≤ (13 / 18 : ℝ) * (Real.log n) ^ 2 := by
      have hfac : 0 < (Real.log n - 6) * (13 * Real.log n + 6) :=
        mul_pos (by linarith) (by linarith)
      linarith
    exact hpoly.trans hexp_ll

private lemma uniform_bartlMendelson_dkw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {W : Fin n → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔn : max 30000 (9216 * Real.log (Real.log n)) ≤ Δ * n) :
    P.real {ω | ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      Δ ≤ p * (1 - p) ∧
        Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i ω) p|} ≤
      bartlMendelsonC0 * Real.exp (-bartlMendelsonC1 * Δ * n) := by
  have hΔ30000 : 30000 ≤ Δ * n := (le_max_left _ _).trans hΔn
  have hΔlog : 9216 * Real.log (Real.log n) ≤ Δ * n := (le_max_right _ _).trans hΔn
  have hlog13 : Real.log (13 / 18) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  exact uniform_bartlMendelson_dkw_of_pos hindep hW hΔ_pos (by linarith)
    (poly_log_le_exp_of_delta_n (by linarith) (by linarith))

/-- **Bartl–Mendelson Variance-Weighted DKW Inequality**: for any Borel probability measure $\mu$
on $\mathbb{R}$, $n \ge 1$ i.i.d. observations $X_1, \dots, X_n$ with law $\mu$, and any
$\Delta > 0$ with $\max(30000, 9216 \log \log n) \le \Delta n$,
$$\mathbb{P}\Bigl(\exists t \in \mathbb{R},\; \Delta \le F_\mu(t)(1 - F_\mu(t)) \;\wedge\;
\sqrt{\Delta F_\mu(t)(1 - F_\mu(t))} \le |F_\mu(t) - \hat{F}_n(t)|\Bigr) \le
c_0 \exp(-c_1 \Delta n),$$
with $c_0 = 8$ and $c_1 = 1 / 4608$. -/
theorem measureReal_exists_abs_cdf_sub_empiricalCdf_ge_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔn : max 30000 (9216 * Real.log (Real.log n)) ≤ Δ * n) :
    P.real {ω | ∃ t : ℝ, Δ ≤ cdf μ t * (1 - cdf μ t) ∧
      Real.sqrt (Δ * (cdf μ t * (1 - cdf μ t))) ≤
        |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t|} ≤
      bartlMendelsonC0 * Real.exp (-bartlMendelsonC1 * Δ * n) := by
  have hν_prob : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  rcases exists_uniform_coupling_reduction μ n hindep hX hΔ_pos with
    ⟨W, hindW, hW_law, hred⟩
  exact hred.trans (uniform_bartlMendelson_dkw hindW hW_law hΔ_pos hΔn)

/-- Supremum-ratio form of the Bartl–Mendelson variance-weighted DKW inequality: for any
$\Delta > 0$ with $\max(30000, 9216 \log \log n) \le \Delta n$,
$$\mathbb{P}\Bigl(\sqrt{\Delta} \le \sup_{t : F_\mu(t)(1 - F_\mu(t)) \ge \Delta}
\frac{|F_\mu(t) - \hat{F}_n(t)|}{\sqrt{F_\mu(t)(1 - F_\mu(t))}}\Bigr) \le
c_0 \exp(-c_1 \Delta n).$$ -/
theorem measureReal_sSup_abs_cdf_sub_empiricalCdf_ge_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔn : max 30000 (9216 * Real.log (Real.log n)) ≤ Δ * n) :
    P.real {ω | Real.sqrt Δ ≤
      sSup ((fun t : ℝ ↦ |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t| /
        Real.sqrt (cdf μ t * (1 - cdf μ t))) ''
        {t : ℝ | Δ ≤ cdf μ t * (1 - cdf μ t)})} ≤
      bartlMendelsonC0 * Real.exp (-bartlMendelsonC1 * Δ * n) := by
  have hν_prob : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hΔ30000 : 30000 ≤ Δ * n := (le_max_left _ _).trans hΔn
  have hΔlog : 9216 * Real.log (Real.log n) ≤ Δ * n := (le_max_right _ _).trans hΔn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hneg_log_pos : 0 < -Real.log (13 / 18) :=
    neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  set ε₀ : ℝ := min (Δ / 2) (min (2000 / n) (4608 * (-Real.log (13 / 18)) / n))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hseq_bound : ∀ k : ℕ,
      P.real {ω | Real.sqrt Δ ≤
        sSup ((fun t : ℝ ↦ |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t| /
          Real.sqrt (cdf μ t * (1 - cdf μ t))) ''
          {t : ℝ | Δ ≤ cdf μ t * (1 - cdf μ t)})} ≤
        bartlMendelsonC0 * Real.exp (-bartlMendelsonC1 * (Δ - ε₀ / ((k : ℝ) + 1)) * n) := by
    intro k
    set Δ_k : ℝ := Δ - ε₀ / ((k : ℝ) + 1)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    have hε_le : ε₀ / ((k : ℝ) + 1) ≤ ε₀ := div_le_self hε₀_pos.le hk1
    have hΔk_pos : 0 < Δ_k := by
      have h1 : ε₀ ≤ Δ / 2 := min_le_left _ _
      dsimp only [Δ_k]
      linarith
    have hΔk_lt : Δ_k < Δ := by
      have h1 : 0 < ε₀ / ((k : ℝ) + 1) := div_pos hε₀_pos (by linarith)
      dsimp only [Δ_k]
      linarith
    have hΔkn_28000 : 28000 ≤ Δ_k * n := by
      have h1 : ε₀ ≤ 2000 / n := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : ε₀ * n ≤ 2000 := (le_div_iff₀ hn_pos).mp h1
      have h3 : (ε₀ / ((k : ℝ) + 1)) * n ≤ 2000 :=
        (mul_le_mul_of_nonneg_right hε_le hn_pos.le).trans h2
      dsimp only [Δ_k]
      linarith
    have hΔkn_log : 9216 * Real.log (Real.log n) + 4608 * Real.log (13 / 18) ≤ Δ_k * n := by
      have h1 : ε₀ ≤ 4608 * (-Real.log (13 / 18)) / n :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : ε₀ * n ≤ 4608 * (-Real.log (13 / 18)) := (le_div_iff₀ hn_pos).mp h1
      have h3 : (ε₀ / ((k : ℝ) + 1)) * n ≤ 4608 * (-Real.log (13 / 18)) :=
        (mul_le_mul_of_nonneg_right hε_le hn_pos.le).trans h2
      dsimp only [Δ_k]
      linarith
    have hsub : {ω | Real.sqrt Δ ≤
        sSup ((fun t : ℝ ↦ |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t| /
          Real.sqrt (cdf μ t * (1 - cdf μ t))) ''
          {t : ℝ | Δ ≤ cdf μ t * (1 - cdf μ t)})} ⊆
        {ω | ∃ t : ℝ, Δ_k ≤ cdf μ t * (1 - cdf μ t) ∧
          Real.sqrt (Δ_k * (cdf μ t * (1 - cdf μ t))) ≤
            |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t|} := by
      intro ω hω
      set S : Set ℝ := (fun t : ℝ ↦ |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t| /
        Real.sqrt (cdf μ t * (1 - cdf μ t))) '' {t : ℝ | Δ ≤ cdf μ t * (1 - cdf μ t)}
      rcases Set.eq_empty_or_nonempty S with hS_empty | hS_ne
      · change Real.sqrt Δ ≤ sSup S at hω
        rw [hS_empty, Real.sSup_empty] at hω
        exact False.elim (lt_irrefl (0 : ℝ) ((Real.sqrt_pos.mpr hΔ_pos).trans_le hω))
      · have hS_bdd : BddAbove S := by
          refine ⟨1 / Real.sqrt Δ, ?_⟩
          rintro y ⟨t, ht, rfl⟩
          have hdiff_le1 : |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t| ≤ 1 := by
            rw [abs_sub_le_iff]
            constructor <;> linarith [cdf_nonneg μ t, cdf_le_one μ t,
              empiricalCdfOfFintype_nonneg (fun i ↦ X i ω) t,
              empiricalCdfOfFintype_le_one (fun i ↦ X i ω) t]
          have hrt_le : Real.sqrt Δ ≤ Real.sqrt (cdf μ t * (1 - cdf μ t)) := Real.sqrt_le_sqrt ht
          exact div_le_div₀ zero_le_one hdiff_le1 (Real.sqrt_pos.mpr hΔ_pos) hrt_le
        have hlt_sup : Real.sqrt Δ_k < sSup S :=
          lt_of_lt_of_le (Real.sqrt_lt_sqrt hΔk_pos.le hΔk_lt) hω
        rcases (lt_csSup_iff hS_bdd hS_ne).mp hlt_sup with ⟨y, ⟨t, htΔ, rfl⟩, hy_gt⟩
        have hΔk_le_t : Δ_k ≤ cdf μ t * (1 - cdf μ t) := hΔk_lt.le.trans htΔ
        have hrt_pos : 0 < Real.sqrt (cdf μ t * (1 - cdf μ t)) :=
          Real.sqrt_pos.mpr (hΔk_pos.trans_le hΔk_le_t)
        have hy_gt' : Real.sqrt Δ_k <
            |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t| /
              Real.sqrt (cdf μ t * (1 - cdf μ t)) := hy_gt
        rw [lt_div_iff₀ hrt_pos, ← Real.sqrt_mul hΔk_pos.le] at hy_gt'
        exact ⟨t, hΔk_le_t, hy_gt'.le⟩
    rcases exists_uniform_coupling_reduction μ n hindep hX hΔk_pos with
      ⟨W, hindW, hW_law, hred⟩
    have hdkw := uniform_bartlMendelson_dkw_of_pos hindW hW_law hΔk_pos (by linarith)
      (poly_log_le_exp_of_delta_n hΔkn_28000 hΔkn_log)
    exact (measureReal_mono hsub).trans (hred.trans hdkw)
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ bartlMendelsonC0 * Real.exp (-bartlMendelsonC1 * (Δ - ε₀ / ((k : ℝ) + 1)) * n))
      Filter.atTop (nhds (bartlMendelsonC0 * Real.exp (-bartlMendelsonC1 * Δ * n))) := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ Δ - ε₀ / ((k : ℝ) + 1)) Filter.atTop (nhds Δ) := by
      have hk : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ε₀ / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hk
      simpa using tendsto_const_nhds.sub h0
    have hexp : Filter.Tendsto
        (fun k : ℕ ↦ Real.exp (-bartlMendelsonC1 * (Δ - ε₀ / ((k : ℝ) + 1)) * n))
        Filter.atTop (nhds (Real.exp (-bartlMendelsonC1 * Δ * n))) :=
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul hlim).mul tendsto_const_nhds)
    exact tendsto_const_nhds.mul hexp
  exact ge_of_tendsto' htend hseq_bound

/-- Logarithmic high-probability specialization of
`measureReal_exists_abs_cdf_sub_empiricalCdf_ge_le`: for any $n \ge 1$ and $u \ge 1$, setting
$\Delta = \max(30000, 9216 \log \log n) u / n$ gives
$$\mathbb{P}\Bigl(\exists t \in \mathbb{R},\; \Delta \le F_\mu(t)(1 - F_\mu(t)) \;\wedge\;
\sqrt{\Delta F_\mu(t)(1 - F_\mu(t))} \le |F_\mu(t) - \hat{F}_n(t)|\Bigr) \le 8 e^{-u}.$$ -/
theorem measureReal_exists_abs_cdf_sub_empiricalCdf_ge_log_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {u : ℝ} (hu : 1 ≤ u) :
    let Δ : ℝ := max 30000 (9216 * Real.log (Real.log n)) * u / n
    P.real {ω | ∃ t : ℝ, Δ ≤ cdf μ t * (1 - cdf μ t) ∧
      Real.sqrt (Δ * (cdf μ t * (1 - cdf μ t))) ≤
        |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t|} ≤
      bartlMendelsonC0 * Real.exp (-u) := by
  intro Δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hM_ge : 30000 ≤ max 30000 (9216 * Real.log (Real.log n)) := le_max_left _ _
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔn_eq : Δ * n = max 30000 (9216 * Real.log (Real.log n)) * u := by
    dsimp only [Δ]; field_simp
  have hΔn : max 30000 (9216 * Real.log (Real.log n)) ≤ Δ * n := by
    rw [hΔn_eq]
    exact le_mul_of_one_le_right (by positivity) hu
  have hconc := measureReal_exists_abs_cdf_sub_empiricalCdf_ge_le μ n hindep hX hΔ_pos hΔn
  have hu_le : u ≤ bartlMendelsonC1 * Δ * n := by
    rw [bartlMendelsonC1_def, mul_assoc, hΔn_eq]
    nlinarith [show (0 : ℝ) ≤ u by positivity]
  refine hconc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) bartlMendelsonC0_pos.le)
  linarith

/-- Pointwise-supremum logarithmic specialization of
`measureReal_exists_abs_cdf_sub_empiricalCdf_ge_log_le`. -/
theorem measureReal_sup_abs_cdf_sub_empiricalCdf_ge_log_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {u : ℝ} (hu : 1 ≤ u) :
    let Δ : ℝ := max 30000 (9216 * Real.log (Real.log n)) * u / n
    P.real {ω | Real.sqrt Δ ≤
      sSup ((fun t : ℝ ↦ |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t| /
        Real.sqrt (cdf μ t * (1 - cdf μ t))) ''
        {t : ℝ | Δ ≤ cdf μ t * (1 - cdf μ t)})} ≤
      bartlMendelsonC0 * Real.exp (-u) := by
  intro Δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hM_ge : 30000 ≤ max 30000 (9216 * Real.log (Real.log n)) := le_max_left _ _
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔn_eq : Δ * n = max 30000 (9216 * Real.log (Real.log n)) * u := by
    dsimp only [Δ]; field_simp
  have hΔn : max 30000 (9216 * Real.log (Real.log n)) ≤ Δ * n := by
    rw [hΔn_eq]
    exact le_mul_of_one_le_right (by positivity) hu
  have hconc := measureReal_sSup_abs_cdf_sub_empiricalCdf_ge_le μ n hindep hX hΔ_pos hΔn
  have hu_le : u ≤ bartlMendelsonC1 * Δ * n := by
    rw [bartlMendelsonC1_def, mul_assoc, hΔn_eq]
    nlinarith [show (0 : ℝ) ≤ u by positivity]
  refine hconc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) bartlMendelsonC0_pos.le)
  linarith

end BartlMendelsonDKW

end ProbabilityTheory

