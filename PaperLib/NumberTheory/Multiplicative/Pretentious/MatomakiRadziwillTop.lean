module

public import PaperLib.NumberTheory.Multiplicative.Pretentious.PrimeZetaBound
public import PaperLib.NumberTheory.Multiplicative.Pretentious.TopFreqCard
public import PaperLib.NumberTheory.Multiplicative.Pretentious.TopFreqErr

/-!
# Matomäki–Radziwiłł Top-Frequency (`S_rem`) Mean-Square Estimate

This module proves the top-frequency mean-square bound for `Pretentious.dyadicDirichletPoly f X`
on any measurable remainder set `S_rem ⊆ [-T, T]` (`1 ≤ T ≤ X`) whose 1-well-spaced subsets have
cardinality at most `X ^ (1 / 5 : ℝ)` (in particular covering `X ^ (11 / 100 : ℝ)` from
`MatomakiRadziwillIteration`), under the non-pretentiousness hypothesis
`∀ t, |t| ≤ 2 * X → B ≤ Pretentious.distance f (Pretentious.archTwist t) X`.

## Main results

- `PaperLib.Pretentious.exists_sum_dyadicDirichletPoly_top_T3_le`:
  mean-square bound over the large-values set `𝒯₃`.
- `PaperLib.Pretentious.exists_integral_dyadicDirichletPoly_top_le`:
  full integral mean-square bound `∫ t in S_rem, ‖dyadicDirichletPoly f X t‖ ^ 2 ≤ ε`.
-/

open Filter Topology Complex Real MeasureTheory ArithmeticFunction
open scoped FourierTransform BigOperators

public section

namespace PaperLib.Pretentious

private lemma integrable_finset_sum_of {ι E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_of s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum' {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 3: Exact Fourier Decomposition of `dyadicDirichletPoly` -/

private lemma top_T3_smooth_fourier_decomp {X δ₀ η_t : ℝ} (hX1000 : 1000 ≤ X)
    (hlog10 : 10 ≤ Real.log X) (hη_pos : 0 < η_t) (hη_le : η_t ≤ 1 / 10)
    {f : ArithmeticFunction ℂ} (hf_cm : f.IsCompletelyMultiplicative) (t : ℝ) :
    Pretentious.dyadicDirichletPoly f X t =
      (∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊,
        topBErr X δ₀ η_t f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
      ∫ ξ : ℝ,
        (𝓕 (fun x : ℝ ↦ (trapTent (Real.log X) (Real.log (4 * X)) η_t x : ℂ)) ξ) *
          topG X δ₀ η_t f t ξ := by
  classical
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  set I_big := Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊
  set I_dyad := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  set L₁ := Real.log X
  set L₂ := Real.log (4 * X)
  have hL12 : L₁ ≤ L₂ := Real.log_le_log hX_pos (by linarith)
  have hIdyad_sub : I_dyad ⊆ I_big := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn ⊢
    exact ⟨(Nat.floor_mono (by linarith)).trans_lt hn.1,
      hn.2.trans (Nat.floor_mono (by linarith))⟩
  have hdyad_eq : Pretentious.dyadicDirichletPoly f X t =
      (∑ n ∈ I_big, topBErr X δ₀ η_t f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) +
      (∑ n ∈ I_big, (f n * (topWSmooth X δ₀ η_t n : ℂ)) *
        (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
    rw [← Finset.sum_add_distrib]
    have hrew : ∀ n ∈ I_big,
        topBErr X δ₀ η_t f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) +
          (f n * (topWSmooth X δ₀ η_t n : ℂ)) * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        if n ∈ I_dyad then f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) else 0 := fun n _ ↦ by
      rw [topBErr_def]
      by_cases hn : n ∈ I_dyad
      · have hn' : n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ := hn
        simp only [hn, hn', ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one]; ring
      · have hn' : n ∉ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ := hn
        simp only [hn, hn', ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_zero]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter,
      show I_big.filter (· ∈ I_dyad) = I_dyad from
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hIdyad_sub)]
    exact Pretentious.dyadicDirichletPoly_def f X t
  rw [hdyad_eq]
  congr 1
  -- Show the smoothed weighted sum equals the `k`-sum of smoothed bilinear sums
  set Pmid := Pretentious.primesInRange (topT3Pcut X) (topT3Phi X δ₀)
  have hsmooth_eq : ∑ n ∈ I_big, (f n * (topWSmooth X δ₀ η_t n : ℂ)) *
        (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
      ((1 / Real.log X : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (topT3K X δ₀),
          ∑ p ∈ topT3Pset X δ₀ k,
            ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
              (trapTent L₁ L₂ η_t (Real.log ((p * m : ℕ) : ℝ)) : ℂ) *
                (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                  (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
                (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
    have hstep1 : ∑ n ∈ I_big, (f n * (topWSmooth X δ₀ η_t n : ℂ)) *
          (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        ((1 / Real.log X : ℝ) : ℂ) *
          ∑ p ∈ Pmid, ∑ n ∈ I_big.filter (p ∣ ·),
            (trapTent L₁ L₂ η_t (Real.log (n : ℝ)) : ℂ) *
              ((Real.log (p : ℝ) : ℝ) : ℂ) * f n *
              (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
      rw [Finset.mul_sum]
      have hlhs : ∀ n ∈ I_big,
          (f n * (topWSmooth X δ₀ η_t n : ℂ)) * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
            ∑ p ∈ Pmid.filter (· ∣ n),
              ((1 / Real.log X : ℝ) : ℂ) *
                ((trapTent L₁ L₂ η_t (Real.log (n : ℝ)) : ℂ) *
                  ((Real.log (p : ℝ) : ℝ) : ℂ) * f n *
                  (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := fun n _ ↦ by
        rw [topWSmooth_def]
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum,
          div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ by
          rw [Complex.ofReal_div, Complex.ofReal_one, one_div]; ring
      rw [Finset.sum_congr rfl hlhs]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    rw [hstep1]
    dsimp only [Pmid]
    rw [← topT3Pset_biUnion_eq X δ₀, Finset.sum_biUnion (topT3Pset_disjoint_range X δ₀)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem := Pretentious.mem_primesInRange.mp (by rwa [← topT3Pset_def])
    rw [topT3Qk_def] at hp_mem
    have hp_pos : 0 < p := hp_mem.1.pos
    have hp_gt : topT3Pk X k < (p : ℝ) := hp_mem.2.1
    have hp_le : (p : ℝ) ≤ 2 * topT3Pk X k := hp_mem.2.2.trans (min_le_left _ _)
    have hexp_lo : (1 / 2 : ℝ) < Real.exp (-η_t) := by
      have := Real.add_one_le_exp (-η_t); linarith
    have hexp_hi : Real.exp η_t < 2 := by
      have h1 : (1 - η_t : ℝ) ≤ Real.exp (-η_t) := by linarith [Real.add_one_le_exp (-η_t)]
      have h2 : Real.exp η_t ≤ (1 - η_t)⁻¹ := by
        have hinv : (Real.exp (-η_t))⁻¹ = Real.exp η_t := by rw [Real.exp_neg, inv_inv]
        rw [← hinv, inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) h1
      have h3 : (1 - η_t)⁻¹ < 2 := by
        rw [inv_eq_one_div, div_lt_iff₀ (by linarith)]; linarith
      exact h2.trans_lt h3
    set J_m := Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊
    set A_n := (I_big.filter (p ∣ ·)).filter
      (fun n : ℕ ↦ trapTent L₁ L₂ η_t (Real.log (n : ℝ)) ≠ 0)
    set B_m := J_m.filter
      (fun m : ℕ ↦ trapTent L₁ L₂ η_t (Real.log ((p * m : ℕ) : ℝ)) ≠ 0)
    have hA_eq : ∑ n ∈ I_big.filter (p ∣ ·),
          (trapTent L₁ L₂ η_t (Real.log (n : ℝ)) : ℂ) *
            ((Real.log (p : ℝ) : ℝ) : ℂ) * f n *
            (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        ∑ n ∈ A_n,
          (trapTent L₁ L₂ η_t (Real.log (n : ℝ)) : ℂ) *
            ((Real.log (p : ℝ) : ℝ) : ℂ) * f n *
            (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_
      have ht0 : trapTent L₁ L₂ η_t (Real.log (n : ℝ)) = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
      rw [ht0, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
    have hB_eq : ∑ m ∈ J_m,
          (trapTent L₁ L₂ η_t (Real.log ((p * m : ℕ) : ℝ)) : ℂ) *
            (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
              (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        ∑ m ∈ B_m,
          (trapTent L₁ L₂ η_t (Real.log ((p * m : ℕ) : ℝ)) : ℂ) *
            (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
              (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
      have ht0 : trapTent L₁ L₂ η_t (Real.log ((p * m : ℕ) : ℝ)) = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hm, hne⟩)
      rw [ht0, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [hA_eq, hB_eq]
    have htent_supp : ∀ {n : ℕ}, 0 < n → trapTent L₁ L₂ η_t (Real.log (n : ℝ)) ≠ 0 →
        X * Real.exp (-η_t) < (n : ℝ) ∧ (n : ℝ) < 4 * X * Real.exp η_t := fun {n} hn hne ↦ by
      have hgt : L₁ - η_t < Real.log (n : ℝ) := by
        by_contra hle; push Not at hle; exact hne (trapTent_eq_zero_of_le hη_pos hle)
      have hlt : Real.log (n : ℝ) < L₂ + η_t := by
        by_contra hge; push Not at hge; exact hne (trapTent_eq_zero_of_ge hη_pos hge)
      constructor
      · have he := Real.exp_lt_exp.mpr hgt
        rw [Real.exp_sub, Real.exp_log hX_pos, Real.exp_log (Nat.cast_pos.mpr hn),
          div_eq_mul_inv, ← Real.exp_neg] at he
        exact he
      · have he := Real.exp_lt_exp.mpr hlt
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < 4 * X),
          Real.exp_log (Nat.cast_pos.mpr hn)] at he
        exact he
    refine Finset.sum_bij (fun n _ ↦ n / p) ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn1, hne⟩
      rcases Finset.mem_filter.mp hn1 with ⟨hnI, hpn⟩
      have hn_pos : 0 < n := by
        have := (Finset.mem_Ioc.mp hnI).1
        have : 1 ≤ ⌊X / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
        omega
      have hpm : p * (n / p) = n := Nat.mul_div_cancel' hpn
      have hsupp := htent_supp hn_pos hne
      have hdiv_cast : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) := by
        rw [Nat.cast_div hpn (Nat.cast_ne_zero.mpr hp_pos.ne')]
      have hm_gt : topT3Y1 X η_t k < ((n / p : ℕ) : ℝ) := by
        rw [hdiv_cast]; rw [topT3Y1_def]
        have hPk_pos : 0 < topT3Pk X k := by rw [topT3Pk_def, topT3Pcut_def]; positivity
        calc X * Real.exp (-η_t) / (2 * topT3Pk X k)
            ≤ X * Real.exp (-η_t) / (p : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hp_pos) hp_le
          _ < (n : ℝ) / (p : ℝ) := div_lt_div_of_pos_right hsupp.1 (Nat.cast_pos.mpr hp_pos)
      have hm_le : ((n / p : ℕ) : ℝ) ≤ topT3Y2 X η_t k := by
        rw [hdiv_cast]; rw [topT3Y2_def]
        have hPk_pos : 0 < topT3Pk X k := by rw [topT3Pk_def, topT3Pcut_def]; positivity
        calc (n : ℝ) / (p : ℝ) ≤ (4 * X * Real.exp η_t) / (p : ℝ) :=
              div_le_div_of_nonneg_right hsupp.2.le (Nat.cast_pos.mpr hp_pos).le
          _ ≤ (4 * X * Real.exp η_t) / topT3Pk X k :=
              div_le_div_of_nonneg_left (by positivity) hPk_pos hp_gt.le
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, by rwa [hpm]⟩
      · exact (Nat.floor_lt
          (by rw [topT3Y1_def, topT3Pk_def, topT3Pcut_def]; positivity)).mpr hm_gt
      · exact (Nat.le_floor_iff
          (by rw [topT3Y2_def, topT3Pk_def, topT3Pcut_def]; positivity)).mpr hm_le
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmJ, hne⟩
      have hm_pos : 0 < m := by
        have hgt := (Finset.mem_Ioc.mp hmJ).1
        omega
      have hpm_pos : 0 < p * m := Nat.mul_pos hp_pos hm_pos
      have hsupp := htent_supp hpm_pos hne
      have hpm_gt : X / 2 < ((p * m : ℕ) : ℝ) := by
        calc X / 2 = X * (1 / 2) := by ring
          _ < X * Real.exp (-η_t) := mul_lt_mul_of_pos_left hexp_lo hX_pos
          _ < ((p * m : ℕ) : ℝ) := hsupp.1
      have hpm_le : ((p * m : ℕ) : ℝ) ≤ 8 * X := by
        calc ((p * m : ℕ) : ℝ) ≤ 4 * X * Real.exp η_t := hsupp.2.le
          _ ≤ 4 * X * 2 := mul_le_mul_of_nonneg_left hexp_hi.le (by linarith)
          _ = 8 * X := by ring
      refine ⟨p * m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨
        (Nat.floor_lt (by linarith)).mpr hpm_gt,
        (Nat.le_floor_iff (by linarith)).mpr hpm_le⟩, dvd_mul_right p m⟩, hne⟩,
        Nat.mul_div_cancel_left m hp_pos⟩
    · intro n hn
      have hpn := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hpm : p * (n / p) = n := Nat.mul_div_cancel' hpn
      have hmul_f : f n = f p * f (n / p) := by nth_rw 1 [← hpm]; exact hf_cm.map_mul _ _
      have hcpow : (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
          (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) *
            ((n / p : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
        nth_rw 1 [← hpm]
        rw [Nat.cast_mul, ← Complex.ofReal_natCast p, ← Complex.ofReal_natCast (n / p),
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      rw [hpm, hmul_f, hcpow]; ring
  rw [hsmooth_eq]
  -- Apply `trapTent_eq_integral_fourier` inside the finite sum and swap `∑` and `∫`
  set φ_hat : ℝ → ℂ := 𝓕 (fun x : ℝ ↦ (trapTent L₁ L₂ η_t x : ℂ))
  have hφ_int : Integrable φ_hat volume := integrable_fourier_trapTent hL12 hη_pos
  have hterm_int : ∀ (k p m : ℕ), 0 < p → 0 < m →
      Integrable (fun ξ : ℝ ↦
        φ_hat ξ *
          (Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log ((p * m : ℕ) : ℝ) : ℂ)) *
            (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
              (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))))) volume := by
    intro k p m _ _
    set C₀ : ℂ := (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
        (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
      (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
    have hcont : Continuous fun ξ : ℝ ↦
        Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log ((p * m : ℕ) : ℝ) : ℂ)) := by
      fun_prop
    have hbd : ∀ ξ : ℝ,
        ‖Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log ((p * m : ℕ) : ℝ) : ℂ)) *
          C₀‖ ≤ ‖C₀‖ := fun ξ ↦ by
      rw [norm_mul,
        show 2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log ((p * m : ℕ) : ℝ) : ℂ) =
          (((2 * π * ξ * Real.log ((p * m : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦
        φ_hat ξ * (Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) *
          (Real.log ((p * m : ℕ) : ℝ) : ℂ)) * C₀)) volume :=
      hφ_int.aestronglyMeasurable.mul (hcont.mul continuous_const).aestronglyMeasurable
    have hdom : Integrable (fun ξ : ℝ ↦ ‖φ_hat ξ‖ * ‖C₀‖) volume := hφ_int.norm.mul_const ‖C₀‖
    have hint := hdom.mono' hmeas (Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbd ξ) (norm_nonneg _))
    exact hint.congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [C₀]; ring)
  have hterm_eq : ∀ k ∈ Finset.range (topT3K X δ₀),
      ∀ p ∈ topT3Pset X δ₀ k,
      ∀ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
      (trapTent L₁ L₂ η_t (Real.log ((p * m : ℕ) : ℝ)) : ℂ) *
        (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
        (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
      ∫ ξ : ℝ,
        φ_hat ξ *
          ((f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
              (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))) *
            (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)))) := by
    intro k _ p hp m hm
    have hp_pos : 0 < p := (Pretentious.mem_primesInRange.mp (by rwa [← topT3Pset_def])).1.pos
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    rw [trapTent_eq_integral_fourier hL12 hη_pos, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hcpow_shift : ∀ {a : ℕ}, 0 < a →
        (a : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) *
          Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (a : ℝ) : ℂ)) =
        (a : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)) := fun {a} ha ↦ by
      have hac : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      rw [Complex.cpow_def_of_ne_zero hac, Complex.cpow_def_of_ne_zero hac, ← Complex.exp_add,
        ← Complex.ofReal_natCast a, Complex.ofReal_log (Nat.cast_nonneg a)]
      congr 1; push_cast; ring
    have hlog_mul : Real.log ((p * m : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (m : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp_pos.ne')
        (Nat.cast_ne_zero.mpr hm_pos.ne')]
    have hexp_split :
        Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log ((p * m : ℕ) : ℝ) : ℂ)) =
          Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (p : ℝ) : ℂ)) *
          Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
      rw [hlog_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
    calc φ_hat ξ *
            Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log ((p * m : ℕ) : ℝ) : ℂ)) *
            (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
        = φ_hat ξ *
            ((f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) *
                  Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (p : ℝ) : ℂ)))) *
              (f m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) *
                  Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (m : ℝ) : ℂ))))) := by
            rw [hexp_split]; ring
      _ = _ := by rw [hcpow_shift hp_pos, hcpow_shift hm_pos]
  have hint_shift : ∀ k ∈ Finset.range (topT3K X δ₀),
      ∀ p ∈ topT3Pset X δ₀ k,
      ∀ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
      Integrable (fun ξ : ℝ ↦
        φ_hat ξ *
          ((f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
              (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))) *
            (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))))) volume := by
    intro k _ p hp m hm
    have hp_pos : 0 < p := (Pretentious.mem_primesInRange.mp (by rwa [← topT3Pset_def])).1.pos
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    refine (hterm_int k p m hp_pos hm_pos).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hcpow_shift : ∀ {a : ℕ}, 0 < a →
        (a : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) *
          Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (a : ℝ) : ℂ)) =
        (a : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)) := fun {a} ha ↦ by
      have hac : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      rw [Complex.cpow_def_of_ne_zero hac, Complex.cpow_def_of_ne_zero hac, ← Complex.exp_add,
        ← Complex.ofReal_natCast a, Complex.ofReal_log (Nat.cast_nonneg a)]
      congr 1; push_cast; ring
    have hlog_mul : Real.log ((p * m : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (m : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp_pos.ne')
        (Nat.cast_ne_zero.mpr hm_pos.ne')]
    have hexp_split :
        Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log ((p * m : ℕ) : ℝ) : ℂ)) =
          Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (p : ℝ) : ℂ)) *
          Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
      rw [hlog_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
    dsimp only
    rw [hexp_split]
    calc φ_hat ξ *
          (Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (p : ℝ) : ℂ)) *
            Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (m : ℝ) : ℂ)) *
            (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))))
        = φ_hat ξ *
            ((f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                ((p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) *
                  Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (p : ℝ) : ℂ)))) *
              (f m * ((m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) *
                  Complex.exp (2 * (π : ℂ) * Complex.I * (ξ : ℂ) * (Real.log (m : ℝ) : ℂ))))) := by
            ring
      _ = _ := by rw [hcpow_shift hp_pos, hcpow_shift hm_pos]
  calc ((1 / Real.log X : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (topT3K X δ₀),
          ∑ p ∈ topT3Pset X δ₀ k,
            ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
              (trapTent L₁ L₂ η_t (Real.log ((p * m : ℕ) : ℝ)) : ℂ) *
                (f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                  (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
                (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
      = ((1 / Real.log X : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (topT3K X δ₀),
            ∑ p ∈ topT3Pset X δ₀ k,
              ∫ ξ : ℝ,
                ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
                  φ_hat ξ *
                    ((f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                        (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))) *
                      (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)))) := by
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.sum_congr rfl fun m hm ↦ hterm_eq k hk p hp m hm,
          ← integral_finset_sum_eq _ fun m hm ↦ hint_shift k hk p hp m hm]
    _ = ((1 / Real.log X : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (topT3K X δ₀),
            ∫ ξ : ℝ,
              ∑ p ∈ topT3Pset X δ₀ k,
                ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
                  φ_hat ξ *
                    ((f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                        (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))) *
                      (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)))) := by
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← integral_finset_sum_eq _ fun p hp ↦
          integrable_finset_sum_of _ fun m hm ↦ hint_shift k hk p hp m hm]
    _ = ((1 / Real.log X : ℝ) : ℂ) *
          ∫ ξ : ℝ,
            ∑ k ∈ Finset.range (topT3K X δ₀),
              ∑ p ∈ topT3Pset X δ₀ k,
                ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
                  φ_hat ξ *
                    ((f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                        (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))) *
                      (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)))) := by
        rw [← integral_finset_sum_eq _ fun k hk ↦
          integrable_finset_sum_of _ fun p hp ↦
            integrable_finset_sum_of _ fun m hm ↦ hint_shift k hk p hp m hm]
    _ = ∫ ξ : ℝ, φ_hat ξ * topG X δ₀ η_t f t ξ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [topG_def]
        simp_rw [topPlog_def, topMk_def]
        rw [Finset.mul_sum, Finset.mul_sum]
        have hrew : ∀ k ∈ Finset.range (topT3K X δ₀),
            ((1 / Real.log X : ℝ) : ℂ) *
              ∑ p ∈ topT3Pset X δ₀ k,
                ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
                  φ_hat ξ *
                    ((f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                        (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))) *
                      (f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)))) =
            φ_hat ξ * (((1 / Real.log X : ℝ) : ℂ) *
              ((∑ p ∈ topT3Pset X δ₀ k, f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                  (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))) *
                (∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
                  f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))))) := by
          intro k _
          rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ### Section 4: `𝒯₃` Mean-Square Bound -/

/-- Uniform trivial bound on `‖topG X δ₀ η_t f t ξ‖` for tail truncation. -/
private lemma norm_topG_le {X δ₀ η_t : ℝ} (hX1000 : 1000 ≤ X) (hlog10 : 10 ≤ Real.log X)
    (hδ₀_pos : 0 < δ₀) (hη_pos : 0 < η_t) (hη_le : η_t ≤ 1 / 10)
    (hPcut4 : 4 ≤ topT3Pcut X) (hK_le : (topT3K X δ₀ : ℝ) ≤ 2 * Real.log X)
    (hY1_ge1 : ∀ k < topT3K X δ₀, 1 ≤ topT3Y1 X η_t k)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (t ξ : ℝ) :
    ‖topG X δ₀ η_t f t ξ‖ ≤ 256 * Real.log X := by
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hPk_ge4 : ∀ k : ℕ, 4 ≤ topT3Pk X k := fun k ↦ by
    rw [topT3Pk_def]
    calc (4 : ℝ) ≤ topT3Pcut X := hPcut4
      _ = topT3Pcut X * 1 := (mul_one _).symm
      _ ≤ topT3Pcut X * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ one_le_two) (by linarith)
  have hPlog_bd : ∀ k < topT3K X δ₀, ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ≤ 4 * Real.log X := by
    intro k _
    rw [topPlog_def]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ topT3Pset X δ₀ k,
        ‖f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
          (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))‖ ≤
        Real.log X / topT3Pk X k := fun p hp ↦ by
      rcases Pretentious.mem_primesInRange.mp (by rwa [← topT3Pset_def]) with ⟨hpr, hgt, hle⟩
      rw [topT3Qk_def] at hle
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hcpow : ‖(p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))‖ =
          (p : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        have hre : (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)).re = -1 := by simp
        rw [hre, Real.rpow_neg_one]
      have hp_leX : (p : ℝ) ≤ X := by
        refine (hle.trans (min_le_right _ _)).trans ?_
        rw [topT3Phi_def]
        calc X ^ (1 - δ₀) ≤ X ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = X := Real.rpow_one X
      have hlog_le : Real.log (p : ℝ) ≤ Real.log X := Real.log_le_log hp_pos hp_leX
      rw [norm_mul, norm_mul, hcpow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le))]
      calc ‖f p‖ * Real.log (p : ℝ) * (p : ℝ)⁻¹
          ≤ 1 * Real.log X * (topT3Pk X k)⁻¹ := by
            have hinv : (p : ℝ)⁻¹ ≤ (topT3Pk X k)⁻¹ :=
              inv_anti₀ (by linarith [hPk_ge4 k]) hgt.le
            have h1 : ‖f p‖ * Real.log (p : ℝ) ≤ 1 * Real.log X :=
              mul_le_mul (hf p) hlog_le (Real.log_nonneg (by exact_mod_cast hpr.one_le)) zero_le_one
            exact mul_le_mul h1 hinv (inv_nonneg.mpr hp_pos.le) (by linarith)
        _ = Real.log X / topT3Pk X k := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((topT3Pset X δ₀ k).card : ℝ) ≤ 4 * topT3Pk X k := by
      have hsub : topT3Pset X δ₀ k ⊆ Finset.Ioc ⌊topT3Pk X k⌋₊ ⌊2 * topT3Pk X k⌋₊ := fun p hp ↦ by
        rcases Pretentious.mem_primesInRange.mp (by rwa [← topT3Pset_def]) with ⟨_, hgt, hle⟩
        rw [topT3Qk_def] at hle
        exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith [hPk_ge4 k])).mpr hgt,
          (Nat.le_floor_iff (by linarith [hPk_ge4 k])).mpr (hle.trans (min_le_left _ _))⟩
      have h1 : ((topT3Pset X δ₀ k).card : ℝ) ≤ (⌊2 * topT3Pk X k⌋₊ : ℝ) := by
        have := (Finset.card_le_card hsub).trans_eq (Nat.card_Ioc _ _)
        exact_mod_cast this.trans (Nat.sub_le _ _)
      exact h1.trans ((Nat.floor_le (by linarith [hPk_ge4 k])).trans (by linarith [hPk_ge4 k]))
    calc ((topT3Pset X δ₀ k).card : ℝ) * (Real.log X / topT3Pk X k)
        ≤ (4 * topT3Pk X k) * (Real.log X / topT3Pk X k) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hlog_pos.le (by linarith [hPk_ge4 k]))
      _ = 4 * Real.log X := by field_simp [(show topT3Pk X k ≠ 0 by linarith [hPk_ge4 k])]
  have hMk_bd : ∀ k < topT3K X δ₀, ‖topMk X η_t f k (t - 2 * π * ξ)‖ ≤ 32 := by
    intro k hk
    rw [topMk_def]
    refine (norm_sum_le _ _).trans ?_
    have hy1_ge : 1 ≤ topT3Y1 X η_t k := hY1_ge1 k hk
    have hpt : ∀ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
        ‖f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))‖ ≤
        1 / topT3Y1 X η_t k := fun m hm ↦ by
      have hm_gt : topT3Y1 X η_t k < (m : ℝ) :=
        (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hcpow : ‖(m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ))‖ =
          (m : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
        have hre : (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)).re = -1 := by simp
        rw [hre, Real.rpow_neg_one]
      rw [norm_mul, hcpow]
      calc ‖f m‖ * (m : ℝ)⁻¹ ≤ 1 * (topT3Y1 X η_t k)⁻¹ :=
            mul_le_mul (hf m) (inv_anti₀ (by linarith) hm_gt.le) (inv_nonneg.mpr hm_pos.le)
              zero_le_one
        _ = 1 / topT3Y1 X η_t k := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊).card : ℝ) ≤
        topT3Y2 X η_t k := by
      rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
        (Nat.floor_le (by rw [topT3Y2_def, topT3Pk_def, topT3Pcut_def]; positivity))
    have hrat : topT3Y2 X η_t k / topT3Y1 X η_t k ≤ 32 := by
      rw [topT3Y1_def, topT3Y2_def]
      have hPk_pos : 0 < topT3Pk X k := by linarith [hPk_ge4 k]
      have hsimp : (4 * X * Real.exp η_t / topT3Pk X k) /
          (X * Real.exp (-η_t) / (2 * topT3Pk X k)) = 8 * Real.exp (2 * η_t) := by
        rw [Real.exp_neg, show 2 * η_t = η_t + η_t by ring, Real.exp_add]
        field_simp [hX_pos.ne', hPk_pos.ne', (Real.exp_pos η_t).ne']; ring
      rw [hsimp]
      have h2η : Real.exp (2 * η_t) ≤ 4 := by
        have h1 : (1 - 2 * η_t : ℝ) ≤ Real.exp (-(2 * η_t)) := by
          linarith [Real.add_one_le_exp (-(2 * η_t))]
        have h2 : Real.exp (2 * η_t) ≤ (1 - 2 * η_t)⁻¹ := by
          have hinv : (Real.exp (-(2 * η_t)))⁻¹ = Real.exp (2 * η_t) := by
            rw [Real.exp_neg, inv_inv]
          rw [← hinv, inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by linarith) h1
        have h3 : (1 - 2 * η_t)⁻¹ ≤ 4 := by
          rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
        exact h2.trans h3
      linarith
    calc ((Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊).card : ℝ) *
          (1 / topT3Y1 X η_t k)
        ≤ topT3Y2 X η_t k * (1 / topT3Y1 X η_t k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = topT3Y2 X η_t k / topT3Y1 X η_t k := by ring
      _ ≤ 32 := hrat
  rw [topG_def]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsum_k : ‖∑ k ∈ Finset.range (topT3K X δ₀),
        topPlog X δ₀ f k (t - 2 * π * ξ) * topMk X η_t f k (t - 2 * π * ξ)‖ ≤
      ∑ _k ∈ Finset.range (topT3K X δ₀), (4 * Real.log X * 32) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hPlog_bd k (Finset.mem_range.mp hk)) (hMk_bd k (Finset.mem_range.mp hk))
      (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hsum_k (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc 1 / Real.log X * ((topT3K X δ₀ : ℝ) * (4 * Real.log X * 32))
      ≤ 1 / Real.log X * ((2 * Real.log X) * (4 * Real.log X * 32)) := by gcongr
    _ = 256 * Real.log X := by field_simp [hlog_pos.ne']; ring

/-- Pointwise-in-`ξ` mean-square bound `∑ t ∈ 𝒯₃, ‖topG X δ₀ η_t f t ξ‖ ^ 2 ≤ 8 * C_PZ * η_tgt ^ 2`
combining twisted Halász–Montgomery–Tenenbaum (`hHMT_inst`) with the dyadic prime zeta bound
(`hPZ_inst`). -/
private lemma top_T3_xi_slice_le {X δ₀ η_t c η_tgt B C_PZ c₀ C_HMT : ℝ}
    (hX1 : 1 ≤ X) (hlog_pos : 0 < Real.log X)
    (hδ₀_pos : 0 < δ₀) (hη_pos : 0 < η_t) (hη_le : η_t ≤ 1 / 10)
    (hPcut4 : 4 ≤ topT3Pcut X) (hK_le : (topT3K X δ₀ : ℝ) ≤ 2 * Real.log X)
    (hY1_ge : ∀ k < topT3K X δ₀, X ^ c ≤ topT3Y1 X η_t k)
    (hC_PZ : 0 < C_PZ) (hC_HMT : 0 < C_HMT) (hη_tgt_pos : 0 < η_tgt)
    (hM₀_ge : 12 * C_HMT / η_tgt ≤ max 0 (B ^ 2 - (2 * Real.log (1 / c) + 20)))
    (hhmt_tail : C_HMT * (2 / X + Real.log (Real.log (X ^ c)) / Real.log (X ^ c)) ≤
      (2 / 3) * η_tgt)
    {f : ArithmeticFunction ℂ}
    {𝒯₃ : Finset ℝ} (h𝒯_bd : ∀ t ∈ 𝒯₃, |t| ≤ X)
    (h𝒯_sep : ∀ t₁ ∈ 𝒯₃, ∀ t₂ ∈ 𝒯₃, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (hcard_T3 : (𝒯₃.card : ℝ) ≤ Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)))
    (hexp_neg_le1 : Real.exp (-(c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) ≤ 1)
    (hHMT_inst : ∀ {Y₁ Y₂ τ : ℝ},
      X ^ c ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 16 * Y₁ → Y₂ ≤ 16 * X → |τ| ≤ (3 / 2 : ℝ) * X →
        ‖∑ m ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ))‖ ≤
          C_HMT * ((1 + max 0 (B ^ 2 - (2 * Real.log (1 / c) + 20))) *
            Real.exp (-max 0 (B ^ 2 - (2 * Real.log (1 / c) + 20))) +
            2 / X + Real.log (Real.log (X ^ c)) / Real.log (X ^ c)))
    (hPZ_inst : ∀ {P Q : ℝ},
      Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ P → P ≤ Q → Q ≤ 2 * P → Q ≤ X →
        ∀ (τ : ℝ → ℝ), (∀ t ∈ 𝒯₃, |τ t| ≤ 2 * X) →
          (𝒯₃ : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |τ t₁ - τ t₂|) →
          ∑ t ∈ 𝒯₃, ‖∑ p ∈ Pretentious.primesInRange P Q,
              f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
                (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ t : ℂ))‖ ^ 2 ≤
            C_PZ * (1 + (𝒯₃.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ))))
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-(X / (4 * π))) (X / (4 * π))) :
    ∑ t ∈ 𝒯₃, ‖topG X δ₀ η_t f t ξ‖ ^ 2 ≤ 8 * C_PZ * η_tgt ^ 2 := by
  have hX_pos : 0 < X := by linarith
  set R_ξ : ℝ := X / (4 * π)
  have hMk_hmt : ∀ t ∈ 𝒯₃, ∀ k < topT3K X δ₀,
      ‖topMk X η_t f k (t - 2 * π * ξ)‖ ≤ η_tgt := by
    intro t ht k hk
    have hτ_bd : |t - 2 * π * ξ| ≤ (3 / 2 : ℝ) * X := by
      have ht_le := h𝒯_bd t ht
      have hξ_le : |ξ| ≤ R_ξ := abs_le.mpr hξ
      calc |t - 2 * π * ξ| ≤ |t| + |2 * π * ξ| := abs_sub _ _
        _ = |t| + (2 * π) * |ξ| := by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * π by positivity)]
        _ ≤ X + (2 * π) * R_ξ := by gcongr
        _ = (3 / 2 : ℝ) * X := by dsimp only [R_ξ]; field_simp [Real.pi_ne_zero]; ring
    have hy1_le_y2 : topT3Y1 X η_t k ≤ topT3Y2 X η_t k := by
      rw [topT3Y1_def, topT3Y2_def]
      have hPk_pos : 0 < topT3Pk X k := by rw [topT3Pk_def, topT3Pcut_def]; positivity
      have h1 : Real.exp (-η_t) ≤ Real.exp η_t := Real.exp_le_exp.mpr (by linarith)
      rw [div_le_div_iff₀ (by positivity) hPk_pos]
      have hXPk : 0 < X * topT3Pk X k := mul_pos hX_pos hPk_pos
      nlinarith [Real.exp_pos η_t]
    have hy2_16y1 : topT3Y2 X η_t k ≤ 16 * topT3Y1 X η_t k := by
      rw [topT3Y1_def, topT3Y2_def]
      have hPk_pos : 0 < topT3Pk X k := by rw [topT3Pk_def, topT3Pcut_def]; positivity
      have h2η : Real.exp (2 * η_t) ≤ 2 := by
        have h1 : 1 - 2 * η_t ≤ Real.exp (-(2 * η_t)) := by
          linarith [Real.add_one_le_exp (-(2 * η_t))]
        have h2 : Real.exp (2 * η_t) ≤ (1 - 2 * η_t)⁻¹ := by
          have hinv : (Real.exp (-(2 * η_t)))⁻¹ = Real.exp (2 * η_t) := by
            rw [Real.exp_neg, inv_inv]
          rw [← hinv, inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by linarith) h1
        have h3 : (1 - 2 * η_t)⁻¹ ≤ 2 := by
          rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
        exact h2.trans h3
      have hrew : 16 * (X * Real.exp (-η_t) / (2 * topT3Pk X k)) =
          8 * X * Real.exp (-η_t) / topT3Pk X k := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hPk_pos.le
      have hmul := mul_le_mul_of_nonneg_left h2η (Real.exp_pos (-η_t)).le
      rw [← Real.exp_add, show -η_t + 2 * η_t = η_t by ring] at hmul
      nlinarith
    have hy2_16X : topT3Y2 X η_t k ≤ 16 * X := by
      rw [topT3Y2_def]
      have hPk4 : 4 ≤ topT3Pk X k := by
        rw [topT3Pk_def]
        calc (4 : ℝ) ≤ topT3Pcut X := hPcut4
          _ = topT3Pcut X * 1 := (mul_one _).symm
          _ ≤ topT3Pcut X * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ one_le_two) (by linarith)
      have hexp2 : Real.exp η_t ≤ 2 := by
        have h1 : 1 - η_t ≤ Real.exp (-η_t) := by linarith [Real.add_one_le_exp (-η_t)]
        have h2 : Real.exp η_t ≤ (1 - η_t)⁻¹ := by
          have hinv : (Real.exp (-η_t))⁻¹ = Real.exp η_t := by rw [Real.exp_neg, inv_inv]
          rw [← hinv, inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by linarith) h1
        exact h2.trans (by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith)
      calc 4 * X * Real.exp η_t / topT3Pk X k ≤ (4 * X * 2) / 4 :=
            div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hPk4
        _ ≤ 16 * X := by linarith
    have hbd := hHMT_inst (hY1_ge k hk) hy1_le_y2 hy2_16y1 hy2_16X hτ_bd
    set M₀ := max 0 (B ^ 2 - (2 * Real.log (1 / c) + 20))
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) hM₀_ge
    have h1M_exp : (1 + M₀) * Real.exp (-M₀) ≤ 4 / M₀ := by
      have hprod : (1 + M₀) * (M₀ / 2) ≤ 2 * Real.exp M₀ := by
        have h1 : 1 + M₀ ≤ 2 * Real.exp (M₀ / 2) := by linarith [Real.add_one_le_exp (M₀ / 2)]
        have h2 : M₀ / 2 ≤ Real.exp (M₀ / 2) := by linarith [Real.add_one_le_exp (M₀ / 2)]
        have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
        rwa [show 2 * Real.exp (M₀ / 2) * Real.exp (M₀ / 2) = 2 * Real.exp M₀ by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring] at hm
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos M₀) hM₀_pos]
      linarith
    have hterm1 : C_HMT * ((1 + M₀) * Real.exp (-M₀)) ≤ (1 / 3) * η_tgt := by
      calc C_HMT * ((1 + M₀) * Real.exp (-M₀)) ≤ C_HMT * (4 / M₀) :=
            mul_le_mul_of_nonneg_left h1M_exp hC_HMT.le
        _ ≤ C_HMT * (4 / (12 * C_HMT / η_tgt)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hM₀_ge) hC_HMT.le
        _ = (1 / 3) * η_tgt := by field_simp [hC_HMT.ne', hη_tgt_pos.ne']; ring
    rw [topMk_def]
    refine hbd.trans ?_
    linarith
  have hG_sq : ∀ t ∈ 𝒯₃, ‖topG X δ₀ η_t f t ξ‖ ^ 2 ≤
      (2 / Real.log X) * η_tgt ^ 2 *
        ∑ k ∈ Finset.range (topT3K X δ₀), ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ^ 2 := by
    intro t ht
    rw [topG_def]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
    have htri : ‖∑ k ∈ Finset.range (topT3K X δ₀),
          topPlog X δ₀ f k (t - 2 * π * ξ) * topMk X η_t f k (t - 2 * π * ξ)‖ ≤
        η_tgt * ∑ k ∈ Finset.range (topT3K X δ₀), ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hMk_hmt t ht k (Finset.mem_range.mp hk)) (norm_nonneg _)
    have hcs_k : (∑ k ∈ Finset.range (topT3K X δ₀),
          ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖) ^ 2 ≤
        (topT3K X δ₀ : ℝ) * ∑ k ∈ Finset.range (topT3K X δ₀),
          ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (topT3K X δ₀))
        (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] using h
    calc (1 / Real.log X) ^ 2 *
          ‖∑ k ∈ Finset.range (topT3K X δ₀),
            topPlog X δ₀ f k (t - 2 * π * ξ) * topMk X η_t f k (t - 2 * π * ξ)‖ ^ 2
        ≤ (1 / Real.log X) ^ 2 *
            (η_tgt ^ 2 * (∑ k ∈ Finset.range (topT3K X δ₀),
              ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖) ^ 2) := by
          have hsq_le : ‖∑ k ∈ Finset.range (topT3K X δ₀),
                topPlog X δ₀ f k (t - 2 * π * ξ) * topMk X η_t f k (t - 2 * π * ξ)‖ ^ 2 ≤
              η_tgt ^ 2 * (∑ k ∈ Finset.range (topT3K X δ₀),
                ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖) ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) htri 2
          exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ ≤ (1 / Real.log X) ^ 2 *
            (η_tgt ^ 2 * ((topT3K X δ₀ : ℝ) * ∑ k ∈ Finset.range (topT3K X δ₀),
              ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ^ 2)) := by gcongr
      _ ≤ (1 / Real.log X) ^ 2 *
            (η_tgt ^ 2 * ((2 * Real.log X) * ∑ k ∈ Finset.range (topT3K X δ₀),
              ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ^ 2)) := by
          have hnn : 0 ≤ ∑ k ∈ Finset.range (topT3K X δ₀),
              ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          gcongr
      _ = (2 / Real.log X) * η_tgt ^ 2 * ∑ k ∈ Finset.range (topT3K X δ₀),
            ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ^ 2 := by
          field_simp [hlog_pos.ne']
  refine (Finset.sum_le_sum hG_sq).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hper_k : ∀ k ∈ Finset.range (topT3K X δ₀),
      ∑ t ∈ 𝒯₃, ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ^ 2 ≤ 2 * C_PZ := by
    intro k hk
    have hk_lt : k < topT3K X δ₀ := Finset.mem_range.mp hk
    have hP_ge : Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ topT3Pk X k := by
      rw [topT3Pk_def, topT3Pcut_def]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ one_le_two)
    have hPk_le_Qk : topT3Pk X k ≤ topT3Qk X δ₀ k := by
      rw [topT3Qk_def]
      refine le_min (by
        rw [topT3Pk_def, topT3Pcut_def]
        have : 0 ≤ Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) * (2 : ℝ) ^ k := by positivity
        linarith) ?_
      have hkl' : (k : ℝ) ≤ Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2 := by
        by_contra hgt; push Not at hgt
        have : topT3K X δ₀ ≤ k := by rw [topT3K_def]; exact Nat.ceil_le.mpr hgt.le
        omega
      have h2k : (2 : ℝ) ^ k ≤ topT3Phi X δ₀ / topT3Pcut X := by
        have h1' : (k : ℝ) * Real.log 2 ≤ Real.log (topT3Phi X δ₀ / topT3Pcut X) :=
          (le_div_iff₀ (Real.log_pos one_lt_two)).mp hkl'
        rw [← Real.log_pow] at h1'
        have h2' := Real.exp_le_exp.mpr h1'
        rwa [Real.exp_log (pow_pos two_pos _),
          Real.exp_log (div_pos (by rw [topT3Phi_def]; positivity) (by linarith))] at h2'
      rw [topT3Pk_def]
      have h3' := mul_le_mul_of_nonneg_left h2k (show 0 ≤ topT3Pcut X by linarith)
      rwa [mul_div_cancel₀ _ (by linarith)] at h3'
    have hQk_2Pk : topT3Qk X δ₀ k ≤ 2 * topT3Pk X k := by rw [topT3Qk_def]; exact min_le_left _ _
    have hQk_X : topT3Qk X δ₀ k ≤ X := by
      rw [topT3Qk_def]
      refine (min_le_right _ _).trans ?_
      rw [topT3Phi_def]
      calc X ^ (1 - δ₀) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X
    have hτ_2X : ∀ t ∈ 𝒯₃, |t - 2 * π * ξ| ≤ 2 * X := fun t ht ↦ by
      have ht_le := h𝒯_bd t ht
      have hξ_le : |ξ| ≤ R_ξ := abs_le.mpr hξ
      calc |t - 2 * π * ξ| ≤ |t| + |2 * π * ξ| := abs_sub _ _
        _ = |t| + (2 * π) * |ξ| := by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * π by positivity)]
        _ ≤ X + (2 * π) * R_ξ := by gcongr
        _ ≤ 2 * X := by dsimp only [R_ξ]; field_simp [Real.pi_ne_zero]; linarith
    have hpair : (𝒯₃ : Set ℝ).Pairwise (fun t₁ t₂ ↦
        1 ≤ |(t₁ - 2 * π * ξ) - (t₂ - 2 * π * ξ)|) := fun t₁ ht₁ t₂ ht₂ hne ↦ by
      dsimp only
      rw [show (t₁ - 2 * π * ξ) - (t₂ - 2 * π * ξ) = t₁ - t₂ by ring]
      exact h𝒯_sep t₁ ht₁ t₂ ht₂ hne
    have hpz := hPZ_inst hP_ge hPk_le_Qk hQk_2Pk hQk_X (fun t ↦ t - 2 * π * ξ) hτ_2X hpair
    have hcard_exp : (𝒯₃.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) ≤ 1 := by
      calc (𝒯₃.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ))
          ≤ Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) *
              Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_T3 (Real.exp_pos _).le
        _ = Real.exp (-(c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := hexp_neg_le1
    simp_rw [topPlog_def, topT3Pset_def]
    exact hpz.trans (by nlinarith)
  calc (2 / Real.log X) * η_tgt ^ 2 *
        ∑ k ∈ Finset.range (topT3K X δ₀), ∑ t ∈ 𝒯₃, ‖topPlog X δ₀ f k (t - 2 * π * ξ)‖ ^ 2
      ≤ (2 / Real.log X) * η_tgt ^ 2 * ∑ _k ∈ Finset.range (topT3K X δ₀), (2 * C_PZ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_k) (by positivity)
    _ = (2 / Real.log X) * η_tgt ^ 2 * ((topT3K X δ₀ : ℝ) * (2 * C_PZ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 / Real.log X) * η_tgt ^ 2 * ((2 * Real.log X) * (2 * C_PZ)) := by gcongr
    _ = 8 * C_PZ * η_tgt ^ 2 := by field_simp [hlog_pos.ne']; ring

/-- **`𝒯₃` mean-square bound**: for every `ε > 0`, there exist `B ≥ 1` and `X₀ ≥ 10` such that
for all `X ≥ X₀`, every 1-bounded completely multiplicative `f` with
`∀ t, |t| ≤ 2 * X → B ≤ Pretentious.distance f (Pretentious.archTwist t) X`, and every
1-well-spaced `𝒯₃ ⊆ [-X, X]` where each `t ∈ 𝒯₃` has some `v < topV X` with
`‖P_v(t)‖ > (log X)^{-10}`, we have `∑ t ∈ 𝒯₃, ‖dyadicDirichletPoly f X t‖ ^ 2 ≤ ε`. -/
theorem exists_sum_dyadicDirichletPoly_top_T3_le {ε : ℝ} (hε : 0 < ε) :
    ∃ B X₀ : ℝ, 1 ≤ B ∧ 10 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
          (∀ t : ℝ, |t| ≤ 2 * X → B ≤ Pretentious.distance f (Pretentious.archTwist t) X) →
          ∀ {𝒯₃ : Finset ℝ},
            (∀ t ∈ 𝒯₃, |t| ≤ X) →
            (∀ t₁ ∈ 𝒯₃, ∀ t₂ ∈ 𝒯₃, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
            (∀ t ∈ 𝒯₃, ∃ v < topV X,
              (Real.log X) ^ (-10 : ℝ) < ‖Pretentious.primeDirichletPoly (topPset X v) f t‖) →
            ∑ t ∈ 𝒯₃, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ ε := by
  obtain ⟨C_PZ, c₀, X_PZ, hC_PZ, hc₀, hX_PZ, hPZ⟩ :=
    exists_sum_primeLogDirichletPoly_dyadic_sq_le
  obtain ⟨C_HM, X_HM, hC_HM, hX_HM, hHM⟩ := exists_hm_half_eight_le
  obtain ⟨C_HMT, hC_HMT, hHMT⟩ := exists_twisted_hmt_dyadic_le
  obtain ⟨X_T3, hX_T3, hT3_card⟩ := exists_card_top_T3_le hc₀
  set δ₀ : ℝ := min (1 / 4) (ε / (3000 * C_HM))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_left _ _
  set η_t : ℝ := min (1 / 10) (ε / (3000 * C_HM))
  have hη_pos : 0 < η_t := lt_min (by norm_num) (by positivity)
  have hη_le : η_t ≤ 1 / 10 := min_le_left _ _
  set C_tent : ℝ := 5 + 1 / η_t
  have hC_tent_pos : 0 < C_tent := by positivity
  set c : ℝ := δ₀ / 2
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by dsimp only [c]; linarith
  set η_tgt : ℝ := Real.sqrt (ε / (100 * C_tent ^ 2 * C_PZ))
  have hη_tgt_pos : 0 < η_tgt := Real.sqrt_pos.mpr (by positivity)
  set B : ℝ := max 1 (Real.sqrt (2 * Real.log (1 / c) + 20 + 12 * C_HMT / η_tgt))
  have hB1 : 1 ≤ B := le_max_left _ _
  rcases eventually_atTop.mp (top_T3_eventually hε hc₀ hC_HM hC_HMT hη_tgt_pos) with ⟨X_ev, hX_ev⟩
  set X₀ : ℝ := max (max X_ev X_PZ) (max X_HM X_T3)
  refine ⟨B, X₀, hB1,
    hX_PZ.trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun {X} hX {f} hf_cm hf hdist {𝒯₃} h𝒯_bd h𝒯_sep hlarge ↦ ?_⟩
  have hX_ev_le : X_ev ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_PZ_le : X_PZ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_HM_le : X_HM ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_T3_le : X_T3 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  rcases hX_ev X hX_ev_le with ⟨hX1000, hlog10, hX_c_exp, hPcut4, hPQ, hK_le,
    hexp_le_X15, hexp_neg_le1, hY1_ge, herr_eps, htail_eps, hhmt_tail⟩
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hL12 : Real.log X ≤ Real.log (4 * X) := Real.log_le_log hX_pos (by linarith)
  have hcard_T3 : (𝒯₃.card : ℝ) ≤ Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) :=
    hT3_card hX_T3_le hf h𝒯_bd h𝒯_sep hlarge
  have hcard_X15 : (𝒯₃.card : ℝ) ≤ X ^ (1 / 5 : ℝ) := hcard_T3.trans hexp_le_X15
  set φ_hat : ℝ → ℂ := 𝓕 (fun x : ℝ ↦ (trapTent (Real.log X) (Real.log (4 * X)) η_t x : ℂ))
  have hφ_int : Integrable φ_hat volume := integrable_fourier_trapTent hL12 hη_pos
  set R_ξ : ℝ := X / (4 * π)
  have hR_pos : 0 < R_ξ := by positivity
  set D_err : ℝ → ℂ := fun t ↦
    ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊,
      topBErr X δ₀ η_t f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
  set D_body : ℝ → ℂ := fun t ↦
    ∫ ξ in Set.Icc (-R_ξ) R_ξ, φ_hat ξ * topG X δ₀ η_t f t ξ
  set D_tail : ℝ → ℂ := fun t ↦
    ∫ ξ in {ξ : ℝ | R_ξ < |ξ|}, φ_hat ξ * topG X δ₀ η_t f t ξ
  have hG_bd : ∀ t ξ : ℝ, ‖topG X δ₀ η_t f t ξ‖ ≤ 256 * Real.log X := fun t ξ ↦
    norm_topG_le hX1000 hlog10 hδ₀_pos hη_pos hη_le hPcut4 hK_le
      (fun k hk ↦ (Real.one_le_rpow (by linarith) hc_pos.le).trans (hY1_ge k hk)) hf t ξ
  have hG_cont : ∀ t : ℝ, Continuous (fun ξ : ℝ ↦ topG X δ₀ η_t f t ξ) := fun t ↦ by
    have hfun : (fun ξ : ℝ ↦ topG X δ₀ η_t f t ξ) = fun ξ ↦
        ((1 / Real.log X : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (topT3K X δ₀),
            topPlog X δ₀ f k (t - 2 * π * ξ) * topMk X η_t f k (t - 2 * π * ξ) :=
      funext fun ξ ↦ topG_def X δ₀ η_t f t ξ
    rw [hfun]
    refine continuous_const.mul (continuous_finset_sum' _ fun k _ ↦ Continuous.mul ?_ ?_)
    · have hP : (fun ξ : ℝ ↦ topPlog X δ₀ f k (t - 2 * π * ξ)) = fun ξ ↦
          ∑ p ∈ topT3Pset X δ₀ k, f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
            (p : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)) :=
        funext fun ξ ↦ topPlog_def X δ₀ f k (t - 2 * π * ξ)
      rw [hP]
      refine continuous_finset_sum' _ fun p hp ↦ continuous_const.mul ?_
      have hne : (p : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Pretentious.mem_primesInRange.mp (by rwa [← topT3Pset_def])).1.ne_zero
      exact Continuous.const_cpow (by fun_prop) (Or.inl hne)
    · have hM : (fun ξ : ℝ ↦ topMk X η_t f k (t - 2 * π * ξ)) = fun ξ ↦
          ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
            f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * ((t - 2 * π * ξ : ℝ) : ℂ)) :=
        funext fun ξ ↦ topMk_def X η_t f k (t - 2 * π * ξ)
      rw [hM]
      refine continuous_finset_sum' _ fun m hm ↦ continuous_const.mul ?_
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      exact Continuous.const_cpow (by fun_prop) (Or.inl hne)
  have hφG_int : ∀ t : ℝ, Integrable (fun ξ : ℝ ↦ φ_hat ξ * topG X δ₀ η_t f t ξ) volume := fun t ↦
    (hφ_int.norm.mul_const (256 * Real.log X)).mono'
      (hφ_int.aestronglyMeasurable.mul (hG_cont t).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG_bd t ξ) (norm_nonneg _))
  have hsplit3 : ∀ t : ℝ, Pretentious.dyadicDirichletPoly f X t =
      D_err t + D_body t + D_tail t := fun t ↦ by
    rw [top_T3_smooth_fourier_decomp hX1000 hlog10 hη_pos hη_le hf_cm t, add_assoc]
    congr 1
    have hpart : Set.Icc (-R_ξ) R_ξ ∪ {ξ : ℝ | R_ξ < |ξ|} = Set.univ := by
      ext ξ
      simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true, ← abs_le]
      exact le_or_gt |ξ| R_ξ
    have hdisj : Disjoint (Set.Icc (-R_ξ) R_ξ) {ξ : ℝ | R_ξ < |ξ|} :=
      Set.disjoint_left.mpr fun ξ h1 h2 ↦ by
        have := abs_le.mpr h1; linarith [Set.mem_ofPred_eq.mp h2]
    have hmeas_tail : MeasurableSet {ξ : ℝ | R_ξ < |ξ|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [← setIntegral_univ, ← hpart,
      setIntegral_union hdisj hmeas_tail (hφG_int t).integrableOn (hφG_int t).integrableOn]
  have h3sq : ∑ t ∈ 𝒯₃, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤
      3 * ∑ t ∈ 𝒯₃, ‖D_err t‖ ^ 2 + 3 * ∑ t ∈ 𝒯₃, ‖D_body t‖ ^ 2 +
      3 * ∑ t ∈ 𝒯₃, ‖D_tail t‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [hsplit3 t]
    have htri : ‖D_err t + D_body t + D_tail t‖ ≤ ‖D_err t‖ + ‖D_body t‖ + ‖D_tail t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖D_err t + D_body t + D_tail t‖ ^ 2 ≤ (‖D_err t‖ + ‖D_body t‖ + ‖D_tail t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 3 * ‖D_err t‖ ^ 2 + 3 * ‖D_body t‖ ^ 2 + 3 * ‖D_tail t‖ ^ 2 := by
          nlinarith [sq_nonneg (‖D_err t‖ - ‖D_body t‖), sq_nonneg (‖D_body t‖ - ‖D_tail t‖),
            sq_nonneg (‖D_tail t‖ - ‖D_err t‖)]
  -- Part 1: Error term via `exists_hm_half_eight_le`
  have hpart1 : 3 * ∑ t ∈ 𝒯₃, ‖D_err t‖ ^ 2 ≤ ε / 3 := by
    have h1 := hHM hX_HM_le (topBErr X δ₀ η_t f) 𝒯₃ h𝒯_bd h𝒯_sep hcard_X15
    have h2 := top_T3_err_l2_le hX1000 hlog10 hδ₀_pos hδ₀_le hη_pos hη_le hPcut4 hPQ hf
    calc 3 * ∑ t ∈ 𝒯₃, ‖D_err t‖ ^ 2
        ≤ 3 * ((C_HM / X) * ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊, ‖topBErr X δ₀ η_t f n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 zero_le_three
      _ ≤ 3 * ((C_HM / X) * (X * (36 * η_t + 64 * δ₀ + 2000 / Real.log X +
            16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60) +
            64 * Real.log (Real.log X) / Real.log X + 16 / X))) := by gcongr
      _ = 3 * C_HM * (36 * η_t + 64 * δ₀ + 2000 / Real.log X +
            16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60) +
            64 * Real.log (Real.log X) / Real.log X + 16 / X) := by
          field_simp [hX_pos.ne']
      _ ≤ ε / 3 := herr_eps
  -- Part 3: Fourier tail via `integral_norm_fourier_trapTent_tail_le`
  have hpart3 : 3 * ∑ t ∈ 𝒯₃, ‖D_tail t‖ ^ 2 ≤ ε / 3 := by
    have hpt : ∀ t ∈ 𝒯₃, ‖D_tail t‖ ≤ (256 * Real.log X) / (η_t * R_ξ) := fun t _ ↦ by
      have h1 : ‖D_tail t‖ ≤ ∫ ξ in {ξ : ℝ | R_ξ < |ξ|}, ‖φ_hat ξ * topG X δ₀ η_t f t ξ‖ :=
        norm_integral_le_integral_norm _
      have h2 : ∫ ξ in {ξ : ℝ | R_ξ < |ξ|}, ‖φ_hat ξ * topG X δ₀ η_t f t ξ‖ ≤
          ∫ ξ in {ξ : ℝ | R_ξ < |ξ|}, (256 * Real.log X) * ‖φ_hat ξ‖ := by
        refine setIntegral_mono_on (hφG_int t).norm.integrableOn
          (hφ_int.norm.const_mul (256 * Real.log X)).integrableOn
          (measurableSet_lt measurable_const continuous_abs.measurable) fun ξ _ ↦ ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hG_bd t ξ) (norm_nonneg _)
      have h3 := integral_norm_fourier_trapTent_tail_le hL12 hη_pos hR_pos
      rw [integral_const_mul] at h2
      calc ‖D_tail t‖ ≤ (256 * Real.log X) * ∫ ξ in {ξ : ℝ | R_ξ < |ξ|}, ‖φ_hat ξ‖ := h1.trans h2
        _ ≤ (256 * Real.log X) * (1 / (η_t * R_ξ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (256 * Real.log X) / (η_t * R_ξ) := by ring
    calc 3 * ∑ t ∈ 𝒯₃, ‖D_tail t‖ ^ 2
        ≤ 3 * ∑ _t ∈ 𝒯₃, ((256 * Real.log X) / (η_t * R_ξ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
            pow_le_pow_left₀ (norm_nonneg _) (hpt t ht) 2) zero_le_three
      _ = 3 * (𝒯₃.card : ℝ) * ((256 * Real.log X) / (η_t * R_ξ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 3 * X ^ (1 / 5 : ℝ) * ((256 * Real.log X) / (η_t * R_ξ)) ^ 2 := by gcongr
      _ ≤ ε / 3 := htail_eps
  -- Part 2: Main body via weighted Cauchy–Schwarz + HMT + PrimeZetaBound
  have hpart2 : 3 * ∑ t ∈ 𝒯₃, ‖D_body t‖ ^ 2 ≤ ε / 3 := by
    have htent_L1 : ∫ ξ in Set.Icc (-R_ξ) R_ξ, ‖φ_hat ξ‖ ≤ C_tent := by
      have h1 : ∫ ξ in Set.Icc (-R_ξ) R_ξ, ‖φ_hat ξ‖ ≤ ∫ ξ : ℝ, ‖φ_hat ξ‖ :=
        setIntegral_le_integral hφ_int.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      have h2 := integral_norm_fourier_trapTent_le hL12 hη_pos
      have hLdiff : Real.log (4 * X) - Real.log X ≤ 2 := by
        rw [Real.log_mul (by norm_num) hX_pos.ne']
        have : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
          linarith [Real.log_two_lt_d9]
        linarith
      dsimp only [C_tent]; linarith
    have hcs_t : ∀ t ∈ 𝒯₃, ‖D_body t‖ ^ 2 ≤
        C_tent * ∫ ξ in Set.Icc (-R_ξ) R_ξ, ‖φ_hat ξ‖ * ‖topG X δ₀ η_t f t ξ‖ ^ 2 := fun t _ ↦ by
      have h1 : ‖D_body t‖ ≤ ∫ ξ in Set.Icc (-R_ξ) R_ξ, ‖φ_hat ξ‖ * ‖topG X δ₀ η_t f t ξ‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        exact setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ norm_mul _ _
      have hint1 : IntegrableOn (fun ξ : ℝ ↦ ‖φ_hat ξ‖ * ‖topG X δ₀ η_t f t ξ‖)
          (Set.Icc (-R_ξ) R_ξ) volume := by
        refine ((hφ_int.norm.mul_const (256 * Real.log X)).mono'
          (hφ_int.norm.aestronglyMeasurable.mul (hG_cont t).norm.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ξ ↦ by
            simp only [Pi.mul_apply]
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_left (hG_bd t ξ) (norm_nonneg _))).integrableOn
      have hint2 : IntegrableOn (fun ξ : ℝ ↦ ‖φ_hat ξ‖ * ‖topG X δ₀ η_t f t ξ‖ ^ 2)
          (Set.Icc (-R_ξ) R_ξ) volume := by
        refine ((hφ_int.norm.mul_const ((256 * Real.log X) ^ 2)).mono'
          (hφ_int.norm.aestronglyMeasurable.mul ((hG_cont t).norm.pow 2).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ξ ↦ by
            simp only [Pi.mul_apply, Pi.pow_apply]
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hG_bd t ξ) 2) (norm_nonneg _))).integrableOn
      have h2 := weighted_cs_integral_sq_le hC_tent_pos (fun _ ↦ norm_nonneg _)
        hφ_int.norm.integrableOn hint1 hint2 htent_L1
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    -- Uniform twisted HMT bound on `topMk` for `|ξ| ≤ R_ξ` and `t ∈ 𝒯₃`
    have hM₀_ge : 12 * C_HMT / η_tgt ≤ max 0 (B ^ 2 - (2 * Real.log (1 / c) + 20)) := by
      have hB_sq : 2 * Real.log (1 / c) + 20 + 12 * C_HMT / η_tgt ≤ B ^ 2 := by
        have harg_nn : 0 ≤ 2 * Real.log (1 / c) + 20 + 12 * C_HMT / η_tgt := by
          have : 0 ≤ Real.log (1 / c) := Real.log_nonneg ((one_le_div hc_pos).mpr hc_le1)
          positivity
        calc 2 * Real.log (1 / c) + 20 + 12 * C_HMT / η_tgt
            = (Real.sqrt (2 * Real.log (1 / c) + 20 + 12 * C_HMT / η_tgt)) ^ 2 :=
              (Real.sq_sqrt harg_nn).symm
          _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
      exact le_max_of_le_right (by linarith)
    have hxi_sum : ∀ ξ ∈ Set.Icc (-R_ξ) R_ξ,
        ∑ t ∈ 𝒯₃, ‖topG X δ₀ η_t f t ξ‖ ^ 2 ≤ 8 * C_PZ * η_tgt ^ 2 := fun ξ hξ ↦
      top_T3_xi_slice_le (by linarith : 1 ≤ X) hlog_pos hδ₀_pos hη_pos hη_le
        hPcut4 hK_le hY1_ge hC_PZ hC_HMT hη_tgt_pos hM₀_ge hhmt_tail
        h𝒯_bd h𝒯_sep hcard_T3 hexp_neg_le1
        (fun h1 h2 h3 h4 h5 ↦
          hHMT hc_pos hc_le1 hX_c_exp (by linarith : 0 ≤ B) hf_cm hf hdist h1 h2 h3 h4 h5)
        (fun h1 h2 h3 h4 τ hτ hp ↦ hPZ hX_PZ_le h1 h2 h3 h4 f hf 𝒯₃ τ hτ hp) hξ
    have hint_t : ∀ t ∈ 𝒯₃, IntegrableOn (fun ξ : ℝ ↦ ‖φ_hat ξ‖ * ‖topG X δ₀ η_t f t ξ‖ ^ 2)
        (Set.Icc (-R_ξ) R_ξ) volume := fun t _ ↦
      ((hφ_int.norm.mul_const ((256 * Real.log X) ^ 2)).mono'
        (hφ_int.norm.aestronglyMeasurable.mul ((hG_cont t).norm.pow 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ ↦ by
          simp only [Pi.mul_apply, Pi.pow_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hG_bd t ξ) 2) (norm_nonneg _))).integrableOn
    have hsum_body : ∑ t ∈ 𝒯₃, ‖D_body t‖ ^ 2 ≤ C_tent ^ 2 * (8 * C_PZ * η_tgt ^ 2) := by
      calc ∑ t ∈ 𝒯₃, ‖D_body t‖ ^ 2
          ≤ ∑ t ∈ 𝒯₃, (C_tent * ∫ ξ in Set.Icc (-R_ξ) R_ξ,
              ‖φ_hat ξ‖ * ‖topG X δ₀ η_t f t ξ‖ ^ 2) := Finset.sum_le_sum hcs_t
        _ = C_tent * ∑ t ∈ 𝒯₃, ∫ ξ in Set.Icc (-R_ξ) R_ξ,
              ‖φ_hat ξ‖ * ‖topG X δ₀ η_t f t ξ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = C_tent * ∫ ξ in Set.Icc (-R_ξ) R_ξ,
              ∑ t ∈ 𝒯₃, ‖φ_hat ξ‖ * ‖topG X δ₀ η_t f t ξ‖ ^ 2 := by
            rw [← integral_finset_sum_eq _ hint_t]
        _ ≤ C_tent * ∫ ξ in Set.Icc (-R_ξ) R_ξ, ‖φ_hat ξ‖ * (8 * C_PZ * η_tgt ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_tent_pos.le
            refine setIntegral_mono_on (integrable_finset_sum_of _ hint_t)
              (hφ_int.norm.mul_const _).integrableOn measurableSet_Icc fun ξ hξ ↦ ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hxi_sum ξ hξ) (norm_nonneg _)
        _ = C_tent * ((∫ ξ in Set.Icc (-R_ξ) R_ξ, ‖φ_hat ξ‖) * (8 * C_PZ * η_tgt ^ 2)) := by
            rw [integral_mul_const]
        _ ≤ C_tent * (C_tent * (8 * C_PZ * η_tgt ^ 2)) := by gcongr
        _ = C_tent ^ 2 * (8 * C_PZ * η_tgt ^ 2) := by ring
    have hη_sq : η_tgt ^ 2 = ε / (100 * C_tent ^ 2 * C_PZ) :=
      Real.sq_sqrt (by positivity)
    calc 3 * ∑ t ∈ 𝒯₃, ‖D_body t‖ ^ 2
        ≤ 3 * (C_tent ^ 2 * (8 * C_PZ * η_tgt ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_body zero_le_three
      _ = 24 / 100 * ε := by
          rw [hη_sq]; field_simp [hC_tent_pos.ne', hC_PZ.ne']; ring
      _ ≤ ε / 3 := by linarith
  linarith

/-! ### Section 5: Full Top-Frequency Integral Bound on `S_rem` -/

/-- **Matomäki–Radziwiłł top-frequency (`S_rem`) mean-square estimate**:
for every `ε > 0`, there exist `B ≥ 1` and `X₀ ≥ 10` such that for all `X ≥ X₀`, `1 ≤ T ≤ X`,
every 1-bounded completely multiplicative `f : ArithmeticFunction ℂ` with
`∀ t, |t| ≤ 2 * X → B ≤ Pretentious.distance f (Pretentious.archTwist t) X`, and every
measurable set `S_rem ⊆ [-T, T]` whose 1-well-spaced finite subsets satisfy
`𝒯.card ≤ X ^ (1 / 5 : ℝ)` (in particular covering `X ^ (11 / 100 : ℝ)` from
`MatomakiRadziwillIteration`), we have
`∫ t in S_rem, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ ε`. -/
theorem exists_integral_dyadicDirichletPoly_top_le {ε : ℝ} (hε : 0 < ε) :
    ∃ B X₀ : ℝ, 1 ≤ B ∧ 10 ≤ X₀ ∧
      ∀ {X T : ℝ}, X₀ ≤ X → 1 ≤ T → T ≤ X →
        ∀ {f : ArithmeticFunction ℂ},
          f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
          (∀ t : ℝ, |t| ≤ 2 * X → B ≤ Pretentious.distance f (Pretentious.archTwist t) X) →
          ∀ {S_rem : Set ℝ}, MeasurableSet S_rem → S_rem ⊆ Set.Icc (-T) T →
            (∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ S_rem) →
              (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
              (𝒯.card : ℝ) ≤ X ^ (1 / 5 : ℝ)) →
            (∫ t in S_rem, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤ ε := by
  obtain ⟨X₂, hX₂, hT2⟩ := exists_sum_dyadicDirichletPoly_top_T2_le (show 0 < ε / 6 by positivity)
  obtain ⟨B, X₃, hB1, hX₃, hT3⟩ :=
    exists_sum_dyadicDirichletPoly_top_T3_le (show 0 < ε / 6 by positivity)
  refine ⟨B, max X₂ X₃, hB1, hX₂.trans (le_max_left _ _),
    fun {X T} hX hT1 hTX {f} hf_cm hf hdist {S_rem} hS_meas hS_sub hS_card ↦ ?_⟩
  classical
  have hcont : Continuous fun t : ℝ ↦ ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 := by
    have hD : Continuous (Pretentious.dyadicDirichletPoly f X) := by
      rw [show Pretentious.dyadicDirichletPoly f X = fun t : ℝ ↦
        ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) from
        funext (Pretentious.dyadicDirichletPoly_def f X)]
      refine continuous_finset_sum' _ fun n hn ↦ continuous_const.mul ?_
      have hn_pos : 0 < n := by
        have := (Finset.mem_Ioc.mp hn).1
        have hX10 : 10 ≤ X := hX₂.trans ((le_max_left _ _).trans hX)
        have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
        omega
      exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn_pos.ne'))
    exact hD.norm.pow 2
  obtain ⟨𝒯_e, 𝒯_o, hTe_mem, hTo_mem, hTe_sep, hTo_sep, hint_le⟩ :=
    integral_set_le_sum_even_odd_wellSpaced hS_meas hT1 hS_sub hcont
      (fun _ ↦ sq_nonneg _) (show 0 < ε / 3 by positivity)
  have hws_bound : ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ S_rem) →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ ε / 3 := by
    intro 𝒯 h𝒯_mem h𝒯_sep
    have h𝒯_bd : ∀ t ∈ 𝒯, |t| ≤ X := fun t ht ↦ by
      have h1 := hS_sub (h𝒯_mem t ht)
      exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    set 𝒯₂ := 𝒯.filter (fun t ↦ ∀ v < topV X,
      ‖Pretentious.primeDirichletPoly (topPset X v) f t‖ ≤ (Real.log X) ^ (-10 : ℝ))
    set 𝒯₃ := 𝒯.filter (fun t ↦ ¬ ∀ v < topV X,
      ‖Pretentious.primeDirichletPoly (topPset X v) f t‖ ≤ (Real.log X) ^ (-10 : ℝ))
    have hsplit : ∑ t ∈ 𝒯, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 =
        (∑ t ∈ 𝒯₂, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) +
        (∑ t ∈ 𝒯₃, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not 𝒯 _ _).symm
    rw [hsplit]
    have h2 : ∑ t ∈ 𝒯₂, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ ε / 6 :=
      hT2 ((le_max_left X₂ X₃).trans hX) hf_cm hf
        (fun t ht ↦ h𝒯_bd t (Finset.mem_filter.mp ht).1)
        (fun t₁ ht₁ t₂ ht₂ hne ↦ h𝒯_sep t₁ (Finset.mem_filter.mp ht₁).1 t₂
          (Finset.mem_filter.mp ht₂).1 hne)
        (hS_card 𝒯₂ (fun t ht ↦ h𝒯_mem t (Finset.mem_filter.mp ht).1)
          (fun t₁ ht₁ t₂ ht₂ hne ↦ h𝒯_sep t₁ (Finset.mem_filter.mp ht₁).1 t₂
            (Finset.mem_filter.mp ht₂).1 hne))
        (fun t ht ↦ (Finset.mem_filter.mp ht).2)
    have h3 : ∑ t ∈ 𝒯₃, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤ ε / 6 :=
      hT3 ((le_max_right X₂ X₃).trans hX) hf_cm hf hdist
        (fun t ht ↦ h𝒯_bd t (Finset.mem_filter.mp ht).1)
        (fun t₁ ht₁ t₂ ht₂ hne ↦ h𝒯_sep t₁ (Finset.mem_filter.mp ht₁).1 t₂
          (Finset.mem_filter.mp ht₂).1 hne)
        (fun t ht ↦ by
          have hnot := (Finset.mem_filter.mp ht).2
          push Not at hnot; exact hnot)
    linarith
  have he := hws_bound 𝒯_e hTe_mem hTe_sep
  have ho := hws_bound 𝒯_o hTo_mem hTo_sep
  linarith

end PaperLib.Pretentious
