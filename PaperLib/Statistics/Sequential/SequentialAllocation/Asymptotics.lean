/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Measure.Real
public import PaperLib.Statistics.Sequential.SequentialAllocation.Basic

/-!
# Asymptotic Theory for Response-Adaptive Sequential Allocation

Asymptotic sampling, limiting allocation proportions, and ranking consistency for score-based
response-adaptive multi-arm sequential allocation processes over a general additive commutative
monoid response space `R` with real scalar multiplication and topology (specializing to `R = ℝ`
for Gaussian product models):

1. **Deterministic and Almost-Sure Infinite Sampling**:
   - `PaperLib.ProbabilityTheory.tendsto_adaptiveArmCount_atTop_of_tendsto_atBot`: if every arm's
     scaled sample average `(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i` converges to `μ j : R` and
     every arm's index score `score j m : R → ℝ` diverges to `-∞` along sequences in `R` converging
     to `μ j`, then every arm `j : Fin K` is pulled infinitely often (`N_j(t) → ∞`).
   - `PaperLib.ProbabilityTheory.tendsto_adaptiveArmMean_of_tendsto_atBot`: under the same
     hypotheses, every arm's empirical sample mean `adaptiveArmMean` converges to `μ j`.
   - `PaperLib.ProbabilityTheory.ae_tendsto_adaptiveArmCount_atTop_gaussianArmProductMeasure` and
     `PaperLib.ProbabilityTheory.ae_tendsto_adaptiveArmCount_atTop_of_hasLaw`: almost-sure infinite
     sampling on canonical Gaussian product spaces and general probability spaces (`R = ℝ`).

2. **Deterministic and Almost-Sure Limiting Allocation Proportions**:
   - `PaperLib.ProbabilityTheory.limitingAllocRatio`: canonical inverse-power limiting allocation
     ratio `limitingAllocRatio c ω j = (c j) ^ (-ω⁻¹) / ∑ l, (c l) ^ (-ω⁻¹)` with positivity,
     normalization (`sum_limitingAllocRatio`), and pairwise ratio (`limitingAllocRatio_div_eq`)
     identities.
   - `PaperLib.ProbabilityTheory.tendsto_adaptiveArmCount_div_of_isEquivalent`: when arm scores
     satisfy `score j m (u m) ~[atTop] -(c j) * (m : ℝ) ^ ω` along `u : ℕ → R` converging to `μ j`
     with `0 < ω` and `0 < c j`, pairwise pull ratios `N_i(t) / N_j(t)` converge to
     `(c j / c i) ^ ω⁻¹`.
   - `PaperLib.ProbabilityTheory.tendsto_adaptiveAllocRatio_of_isEquivalent`: empirical allocation
     ratios `adaptiveAllocRatio hK B score x t j` converge to `limitingAllocRatio c ω j`, with
     almost-sure `R = ℝ` counterparts
     `PaperLib.ProbabilityTheory.ae_tendsto_adaptiveAllocRatio_gaussianArmProductMeasure` and
     `PaperLib.ProbabilityTheory.ae_tendsto_adaptiveAllocRatio_of_hasLaw`.

3. **Arm Ranking Consistency**:
   - `PaperLib.ProbabilityTheory.empiricalArmRank`,
     `PaperLib.ProbabilityTheory.empiricalArmRankEquiv`, `PaperLib.ProbabilityTheory.bestArm`, and
     `PaperLib.ProbabilityTheory.secondBestArm`: deterministic tie-broken arm ranking, `argmin`
     best arm, and second-best arm, with strict order preservation
     (`PaperLib.ProbabilityTheory.strictMono_rank_of_distinct`) when target values are distinct.
   - `PaperLib.ProbabilityTheory.eventually_empiricalArmRank_eq`,
     `PaperLib.ProbabilityTheory.eventually_bestArm_eq`,
     `PaperLib.ProbabilityTheory.eventually_secondBestArm_eq`,
     `PaperLib.ProbabilityTheory.tendsto_empiricalRank_of_tendsto_count` (for continuous statistics
     `g j : R → ℝ` at `μ j : R`), and
     `PaperLib.ProbabilityTheory.tendsto_measureReal_empiricalArmRank_eq_one`: eventual rank
     stabilization along convergent sequences and convergence of empirical rank-recovery
     probability to `1`.

## References

- Tze Leung Lai and Herbert Robbins, *Asymptotically efficient adaptive allocation rules*, Adv. in
  Appl. Math. **6** (1985), 4–22.
- Emilie Kaufmann, Olivier Cappé, and Aurélien Garivier, *On the complexity of best-arm
  identification in multi-armed bandit models*, J. Mach. Learn. Res. **17** (2016), 1–42.
- Aurélien Garivier and Emilie Kaufmann, *Optimal best arm identification with fixed confidence*,
  Conf. Learn. Theory (COLT), PMLR **49** (2016), 998–1027.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Function

namespace PaperLib.ProbabilityTheory

/-! ### 1. Deterministic and Almost-Sure Infinite Sampling -/

section InfiniteSampling

/-- Deterministic sample-path infinite-sampling theorem: if every arm's scaled sample average
`(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i` converges to `μ j : R` and every arm's score function
diverges to `-∞` along sequences in `R` converging to `μ j`, then every arm `j : Fin K` is pulled
infinitely often along the adaptive trajectory. -/
theorem tendsto_adaptiveArmCount_atTop_of_tendsto_atBot {K : ℕ} {R : Type*}
    [AddCommMonoid R] [SMul ℝ R] [TopologicalSpace R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (μ : Fin K → R)
    (hx : ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop (𝓝 (μ j)))
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → R),
      Tendsto u atTop (𝓝 (μ j)) → Tendsto (fun m : ℕ ↦ score j m (u m)) atTop atBot) :
    ∀ j : Fin K, Tendsto (adaptiveArmCount hK B score x · j) atTop atTop := by
  intro j₀
  by_contra hnot
  rw [tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨U, hU⟩ := hnot
  have hbdd : ∀ t : ℕ, adaptiveArmCount hK B score x t j₀ ≤ U := by
    intro t
    obtain ⟨a, hta, haU⟩ := hU t
    exact le_trans (monotone_adaptiveArmCount hK B score x j₀ hta) haU.le
  let f₀ : ℕ → ℝ := fun m ↦ score j₀ m ((m : ℝ)⁻¹ • ∑ r ∈ Finset.range m, x j₀ r)
  let S : Finset ℝ := (Finset.range (U + 1)).image f₀
  have hS_ne : S.Nonempty :=
    ⟨f₀ 0, Finset.mem_image_of_mem f₀ (Finset.mem_range.mpr (Nat.zero_lt_succ U))⟩
  let M : ℝ := S.min' hS_ne
  have hM_le : ∀ t : ℕ,
      M ≤ score j₀ (adaptiveArmCount hK B score x t j₀)
        (adaptiveArmMean hK B score x t j₀) := by
    intro t
    rw [adaptiveArmMean_eq_inv_smul_sum_range]
    refine Finset.min'_le S _ (Finset.mem_image_of_mem f₀ ?_)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd t))
  obtain ⟨i, hi_top⟩ := exists_arm_tendsto_atTop hK B score x
  let ui : ℕ → R := fun m ↦ (m : ℝ)⁻¹ • ∑ r ∈ Finset.range m, x i r
  have hi_bot : Tendsto (fun m : ℕ ↦ score i m (ui m)) atTop atBot :=
    hscore i ui (hx i)
  obtain ⟨Mcount, hMcount⟩ := eventually_atTop.mp (tendsto_atBot.mp hi_bot (M - 1))
  have hev_KB : ∀ᶠ t : ℕ in atTop, K * B ≤ t := eventually_ge_atTop (K * B)
  have hev_cnt : ∀ᶠ t : ℕ in atTop,
      max B Mcount + 1 ≤ adaptiveArmCount hK B score x t i :=
    hi_top.eventually_ge_atTop (max B Mcount + 1)
  obtain ⟨t, ht_KB, ht_cnt⟩ := (hev_KB.and hev_cnt).exists
  have ht_B : B < adaptiveArmCount hK B score x t i :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left B Mcount)) ht_cnt
  obtain ⟨s, _, _, hs_succ, hs_score⟩ :=
    exists_last_visit_score_le hK B score x ht_KB ht_B
  have hs_ge_Mcount : Mcount ≤ adaptiveArmCount hK B score x s i := by
    have h1 : max B Mcount + 1 ≤ adaptiveArmCount hK B score x s i + 1 :=
      hs_succ ▸ ht_cnt
    exact le_trans (le_max_right B Mcount) (Nat.succ_le_succ_iff.mp h1)
  have hi_lt :
      score i (adaptiveArmCount hK B score x s i) (adaptiveArmMean hK B score x s i) < M := by
    rw [adaptiveArmMean_eq_inv_smul_sum_range]
    have hle := hMcount (adaptiveArmCount hK B score x s i) hs_ge_Mcount
    linarith
  have hcontra : M < M :=
    lt_of_le_of_lt (le_trans (hM_le s) (hs_score j₀)) hi_lt
  exact lt_irrefl M hcontra

/-- Deterministic empirical-mean convergence along all arms when scaled sample averages
converge to `μ j : R` and arm scores diverge to `-∞` along sequences in `R` converging to
`μ j`. -/
theorem tendsto_adaptiveArmMean_of_tendsto_atBot {K : ℕ} {R : Type*}
    [AddCommMonoid R] [SMul ℝ R] [TopologicalSpace R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (μ : Fin K → R)
    (hx : ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop (𝓝 (μ j)))
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → R),
      Tendsto u atTop (𝓝 (μ j)) → Tendsto (fun m : ℕ ↦ score j m (u m)) atTop atBot) :
    ∀ j : Fin K, Tendsto (adaptiveArmMean hK B score x · j) atTop (𝓝 (μ j)) := by
  have hcount := tendsto_adaptiveArmCount_atTop_of_tendsto_atBot hK B score x μ hx hscore
  exact fun j ↦ tendsto_adaptiveArmMean_of_tendsto_count hK B score x (hx j) (hcount j)

/-- Almost-sure infinite sampling of every arm under the canonical multi-arm Gaussian product
measure `gaussianArmProductMeasure μ v`. -/
theorem ae_tendsto_adaptiveArmCount_atTop_gaussianArmProductMeasure {K : ℕ} (hK : 0 < K)
    (B : ℕ) (score : Fin K → ℕ → ℝ → ℝ) (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → ℝ),
      Tendsto u atTop (𝓝 (μ j)) → Tendsto (fun m : ℕ ↦ score j m (u m)) atTop atBot) :
    ∀ᵐ ω ∂gaussianArmProductMeasure μ v,
      ∀ j : Fin K, Tendsto (adaptiveArmCount hK B score ω · j) atTop atTop := by
  filter_upwards [ae_tendsto_sampleMean_gaussianArmProductMeasure μ v] with ω hω
  exact tendsto_adaptiveArmCount_atTop_of_tendsto_atBot hK B score ω μ
    (fun j ↦ by simpa only [smul_eq_mul, inv_mul_eq_div] using hω j) hscore

/-- Almost-sure infinite sampling of every arm on any probability space `(Ω, P)` for arm-wise
pairwise independent Gaussian reward sequences. -/
theorem ae_tendsto_adaptiveArmCount_atTop_of_hasLaw {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → ℝ → ℝ) (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (X : Fin K → ℕ → Ω → ℝ)
    (hindep : ∀ j : Fin K, Pairwise ((· ⟂ᵢ[P] ·) on X j))
    (hX : ∀ j : Fin K, ∀ m : ℕ, HasLaw (X j m) (gaussianReal (μ j) (v j)) P)
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → ℝ),
      Tendsto u atTop (𝓝 (μ j)) → Tendsto (fun m : ℕ ↦ score j m (u m)) atTop atBot) :
    ∀ᵐ ω ∂P, ∀ j : Fin K,
      Tendsto (adaptiveArmCount hK B score (fun j m ↦ X j m ω) · j) atTop atTop := by
  filter_upwards [ae_tendsto_sampleMean_of_hasLaw μ v X hindep hX] with ω hω
  exact tendsto_adaptiveArmCount_atTop_of_tendsto_atBot hK B score (fun j m ↦ X j m ω) μ
    (fun j ↦ by simpa only [smul_eq_mul, inv_mul_eq_div] using hω j) hscore

/-- Almost-sure empirical-mean convergence across all arms under
`gaussianArmProductMeasure μ v`. -/
theorem ae_tendsto_adaptiveArmMean_gaussianArmProductMeasure {K : ℕ} (hK : 0 < K)
    (B : ℕ) (score : Fin K → ℕ → ℝ → ℝ) (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → ℝ),
      Tendsto u atTop (𝓝 (μ j)) → Tendsto (fun m : ℕ ↦ score j m (u m)) atTop atBot) :
    ∀ᵐ ω ∂gaussianArmProductMeasure μ v,
      ∀ j : Fin K, Tendsto (adaptiveArmMean hK B score ω · j) atTop (𝓝 (μ j)) := by
  filter_upwards [ae_tendsto_sampleMean_gaussianArmProductMeasure μ v] with ω hω
  exact tendsto_adaptiveArmMean_of_tendsto_atBot hK B score ω μ
    (fun j ↦ by simpa only [smul_eq_mul, inv_mul_eq_div] using hω j) hscore

/-- Almost-sure empirical-mean convergence across all arms on any probability space `(Ω, P)` for
arm-wise pairwise independent Gaussian reward sequences. -/
theorem ae_tendsto_adaptiveArmMean_of_hasLaw {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → ℝ → ℝ) (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (X : Fin K → ℕ → Ω → ℝ)
    (hindep : ∀ j : Fin K, Pairwise ((· ⟂ᵢ[P] ·) on X j))
    (hX : ∀ j : Fin K, ∀ m : ℕ, HasLaw (X j m) (gaussianReal (μ j) (v j)) P)
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → ℝ),
      Tendsto u atTop (𝓝 (μ j)) → Tendsto (fun m : ℕ ↦ score j m (u m)) atTop atBot) :
    ∀ᵐ ω ∂P, ∀ j : Fin K,
      Tendsto (adaptiveArmMean hK B score (fun j m ↦ X j m ω) · j) atTop (𝓝 (μ j)) := by
  filter_upwards [ae_tendsto_sampleMean_of_hasLaw μ v X hindep hX] with ω hω
  exact tendsto_adaptiveArmMean_of_tendsto_atBot hK B score (fun j m ↦ X j m ω) μ
    (fun j ↦ by simpa only [smul_eq_mul, inv_mul_eq_div] using hω j) hscore

end InfiniteSampling

/-! ### 2. Deterministic and Almost-Sure Limiting Allocation Proportions -/

section LimitingAllocation

/-- Canonical inverse-power limiting allocation proportion vector
`limitingAllocRatio c ω j = (c j) ^ (-ω⁻¹) / ∑ l, (c l) ^ (-ω⁻¹)`. -/
def limitingAllocRatio {K : ℕ} (c : Fin K → ℝ) (ω : ℝ) (j : Fin K) : ℝ :=
  (c j) ^ (-ω⁻¹) / ∑ l : Fin K, (c l) ^ (-ω⁻¹)

/-- Definitional unfolding of `limitingAllocRatio`. -/
theorem limitingAllocRatio_def {K : ℕ} (c : Fin K → ℝ) (ω : ℝ) (j : Fin K) :
    limitingAllocRatio c ω j = (c j) ^ (-ω⁻¹) / ∑ l : Fin K, (c l) ^ (-ω⁻¹) := by
  rfl

/-- Evaluation of `limitingAllocRatio` at arm `j`. -/
@[simp, grind =]
theorem limitingAllocRatio_apply {K : ℕ} (c : Fin K → ℝ) (ω : ℝ) (j : Fin K) :
    limitingAllocRatio c ω j = (c j) ^ (-ω⁻¹) / ∑ l : Fin K, (c l) ^ (-ω⁻¹) := by
  rfl

/-- Nonnegativity of `limitingAllocRatio c ω j` when all scale parameters `c l` are
nonnegative. -/
theorem limitingAllocRatio_nonneg {K : ℕ} {c : Fin K → ℝ} (hc : ∀ l : Fin K, 0 ≤ c l)
    (ω : ℝ) (j : Fin K) :
    0 ≤ limitingAllocRatio c ω j := by
  rw [limitingAllocRatio_apply]
  exact div_nonneg (Real.rpow_nonneg (hc j) _)
    (Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (hc l) _)

/-- Strict positivity of `limitingAllocRatio c ω j` when all scale parameters `c l` are
positive. -/
theorem limitingAllocRatio_pos {K : ℕ} {c : Fin K → ℝ} (hc : ∀ l : Fin K, 0 < c l)
    (ω : ℝ) (j : Fin K) :
    0 < limitingAllocRatio c ω j := by
  rw [limitingAllocRatio_apply]
  refine div_pos (Real.rpow_pos_of_pos (hc j) _) ?_
  exact Finset.sum_pos' (fun l _ ↦ Real.rpow_nonneg (hc l).le _)
    ⟨j, Finset.mem_univ j, Real.rpow_pos_of_pos (hc j) _⟩

/-- Upper bound `limitingAllocRatio c ω j ≤ 1` when all scale parameters `c l` are positive. -/
theorem limitingAllocRatio_le_one {K : ℕ} {c : Fin K → ℝ} (hc : ∀ l : Fin K, 0 < c l)
    (ω : ℝ) (j : Fin K) :
    limitingAllocRatio c ω j ≤ 1 := by
  rw [limitingAllocRatio_apply]
  have hsum_pos : 0 < ∑ l : Fin K, (c l) ^ (-ω⁻¹) :=
    Finset.sum_pos' (fun l _ ↦ Real.rpow_nonneg (hc l).le _)
      ⟨j, Finset.mem_univ j, Real.rpow_pos_of_pos (hc j) _⟩
  rw [div_le_one hsum_pos]
  exact Finset.single_le_sum (fun l _ ↦ Real.rpow_nonneg (hc l).le _) (Finset.mem_univ j)

/-- Normalization of `limitingAllocRatio`: the entries sum to `1` when `0 < K` and
`∀ l, 0 < c l`. -/
theorem sum_limitingAllocRatio {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ} (hc : ∀ l : Fin K, 0 < c l)
    (ω : ℝ) :
    ∑ j : Fin K, limitingAllocRatio c ω j = 1 := by
  simp_rw [limitingAllocRatio_apply, ← Finset.sum_div]
  have hsum_pos : 0 < ∑ l : Fin K, (c l) ^ (-ω⁻¹) :=
    Finset.sum_pos' (fun l _ ↦ Real.rpow_nonneg (hc l).le _)
      ⟨⟨0, hK⟩, Finset.mem_univ _, Real.rpow_pos_of_pos (hc ⟨0, hK⟩) _⟩
  exact div_self hsum_pos.ne'

/-- Pairwise ratio formula for `limitingAllocRatio`:
`limitingAllocRatio c ω i / limitingAllocRatio c ω j = (c j / c i) ^ ω⁻¹`. -/
theorem limitingAllocRatio_div_eq {K : ℕ} {c : Fin K → ℝ} (hc : ∀ l : Fin K, 0 < c l)
    (ω : ℝ) (i j : Fin K) :
    limitingAllocRatio c ω i / limitingAllocRatio c ω j = (c j / c i) ^ ω⁻¹ := by
  simp only [limitingAllocRatio_apply]
  have hsum_pos : 0 < ∑ l : Fin K, (c l) ^ (-ω⁻¹) :=
    Finset.sum_pos' (fun l _ ↦ Real.rpow_nonneg (hc l).le _)
      ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (hc i) _⟩
  rw [div_div_div_cancel_right₀ hsum_pos.ne', Real.rpow_neg (hc i).le,
    Real.rpow_neg (hc j).le, inv_div_inv, ← Real.div_rpow (hc j).le (hc i).le]

private lemma inv_sum_div_rpow_eq_limitingAllocRatio {K : ℕ} {c : Fin K → ℝ}
    (hc : ∀ l : Fin K, 0 < c l) (ω : ℝ) (j : Fin K) :
    (∑ i : Fin K, (c j / c i) ^ ω⁻¹)⁻¹ = limitingAllocRatio c ω j := by
  have hterm : ∀ i : Fin K, (c j / c i) ^ ω⁻¹ = (c j) ^ ω⁻¹ * (c i) ^ (-ω⁻¹) := by
    intro i
    rw [div_eq_mul_inv, Real.mul_rpow (hc j).le (inv_nonneg.mpr (hc i).le),
      Real.inv_rpow (hc i).le, ← Real.rpow_neg (hc i).le]
  simp_rw [hterm, ← Finset.mul_sum, mul_inv, ← Real.rpow_neg (hc j).le, ← div_eq_mul_inv,
    limitingAllocRatio_apply]

/-- Infinite-sampling corollary for asymptotically power-law scores: if `0 < ω`, `0 < c j`, and
`score j m (u m) ~[atTop] -(c j) * (m : ℝ) ^ ω` along sequences `u : ℕ → R` converging to
`μ j : R`, then every arm is pulled infinitely often. -/
theorem tendsto_adaptiveArmCount_atTop_of_isEquivalent {K : ℕ} {R : Type*}
    [AddCommMonoid R] [SMul ℝ R] [TopologicalSpace R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (μ : Fin K → R) (c : Fin K → ℝ)
    (ω : ℝ) (hω : 0 < ω) (hc : ∀ j : Fin K, 0 < c j)
    (hx : ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop (𝓝 (μ j)))
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → R),
      Tendsto u atTop (𝓝 (μ j)) →
        (fun m : ℕ ↦ score j m (u m)) ~[atTop] fun m : ℕ ↦ -(c j) * (m : ℝ) ^ ω) :
    ∀ j : Fin K, Tendsto (adaptiveArmCount hK B score x · j) atTop atTop := by
  refine tendsto_adaptiveArmCount_atTop_of_tendsto_atBot hK B score x μ hx fun j u hu ↦ ?_
  have hrpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ω) atTop atTop :=
    (tendsto_rpow_atTop hω).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun m : ℕ ↦ c j * (m : ℝ) ^ ω) atTop atTop :=
    hrpow.const_mul_atTop (hc j)
  have hneg : Tendsto (fun m : ℕ ↦ -(c j) * (m : ℝ) ^ ω) atTop atBot := by
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hmul
  exact (hscore j u hu).tendsto_atBot_iff.mpr hneg

private lemma eventually_score_sandwich_of_isEquivalent {R : Type*}
    {score : ℕ → R → ℝ} {u : ℕ → R} {c ω δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (heq : (fun m : ℕ ↦ score m (u m)) ~[atTop] fun m : ℕ ↦ -c * (m : ℝ) ^ ω) :
    ∀ᶠ m : ℕ in atTop,
      -(1 + δ) * c * (m : ℝ) ^ ω ≤ score m (u m) ∧
      score m (u m) ≤ -(1 - δ) * c * (m : ℝ) ^ ω := by
  obtain ⟨φ, hφ, hmul⟩ := heq.exists_eq_mul
  have hφ_gt : ∀ᶠ m : ℕ in atTop, 1 - δ < φ m :=
    hφ.eventually_const_lt (sub_lt_self 1 hδ)
  have hφ_lt : ∀ᶠ m : ℕ in atTop, φ m < 1 + δ :=
    hφ.eventually_lt_const (lt_add_of_pos_right 1 hδ)
  filter_upwards [hmul, hφ_gt, hφ_lt] with m hm hgt hlt
  have hnonneg : 0 ≤ c * (m : ℝ) ^ ω :=
    mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg m) ω)
  have hm_eq : score m (u m) = -(φ m * (c * (m : ℝ) ^ ω)) := by
    calc
      score m (u m) = φ m * (-c * (m : ℝ) ^ ω) := hm
      _ = -(φ m * (c * (m : ℝ) ^ ω)) := by ring
  rw [hm_eq]
  refine ⟨?_, ?_⟩
  · have h1 : φ m * (c * (m : ℝ) ^ ω) ≤ (1 + δ) * (c * (m : ℝ) ^ ω) :=
      mul_le_mul_of_nonneg_right hlt.le hnonneg
    linarith
  · have h2 : (1 - δ) * (c * (m : ℝ) ^ ω) ≤ φ m * (c * (m : ℝ) ^ ω) :=
      mul_le_mul_of_nonneg_right hgt.le hnonneg
    linarith

private lemma eventually_adaptiveArmCount_div_le_of_isEquivalent {K : ℕ} {R : Type*}
    [AddCommMonoid R] [SMul ℝ R] [TopologicalSpace R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (μ : Fin K → R) (c : Fin K → ℝ)
    (ω : ℝ) (hω : 0 < ω) (hc : ∀ j : Fin K, 0 < c j)
    (hx : ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop (𝓝 (μ j)))
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → R),
      Tendsto u atTop (𝓝 (μ j)) →
        (fun m : ℕ ↦ score j m (u m)) ~[atTop] fun m : ℕ ↦ -(c j) * (m : ℝ) ^ ω)
    (i j : Fin K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop,
      (adaptiveArmCount hK B score x t i : ℝ) / adaptiveArmCount hK B score x t j ≤
        (1 + η) * (c j / c i) ^ ω⁻¹ := by
  have hcount := tendsto_adaptiveArmCount_atTop_of_isEquivalent hK B score x μ c ω hω hc hx hscore
  let g : ℝ → ℝ := fun r ↦ ((1 + r) / (1 - r)) ^ ω⁻¹
  have hg_cont : ContinuousAt g 0 := by
    refine ContinuousAt.rpow_const ?_ (Or.inl (by norm_num))
    exact ContinuousAt.div (continuousAt_const.add continuousAt_id)
      (continuousAt_const.sub continuousAt_id) (by norm_num)
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp hg_cont.tendsto (η / 2) (half_pos hη)
  set δ : ℝ := min (1 / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
  have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_dist : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  have hg_le : g δ ≤ 1 + η / 2 := by
    have hdist := hr hδ_dist
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg0, Real.dist_eq, abs_lt] at hdist
    linarith
  let ui : ℕ → R := fun m ↦ (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, x i k
  let uj : ℕ → R := fun m ↦ (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, x j k
  have hi_sand := eventually_score_sandwich_of_isEquivalent (hc i) hδ_pos (hscore i ui (hx i))
  have hj_sand := eventually_score_sandwich_of_isEquivalent (hc j) hδ_pos (hscore j uj (hx j))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hi_sand.and hj_sand))
  obtain ⟨S₀, hS₀⟩ := tendsto_atTop_atTop.mp (hcount j) M₀
  have hL_nonneg : 0 ≤ (c j / c i) ^ ω⁻¹ :=
    Real.rpow_nonneg (div_nonneg (hc j).le (hc i).le) _
  have hL_pos : 0 < (c j / c i) ^ ω⁻¹ :=
    Real.rpow_pos_of_pos (div_pos (hc j) (hc i)) _
  have hinv_tendsto :
      Tendsto (fun t : ℕ ↦ (1 : ℝ) / (adaptiveArmCount hK B score x t j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hcount j))
  have hev_inv : ∀ᶠ t : ℕ in atTop,
      (1 : ℝ) / (adaptiveArmCount hK B score x t j : ℝ) ≤ (η / 2) * (c j / c i) ^ ω⁻¹ :=
    (hinv_tendsto.eventually_lt_const (mul_pos (half_pos hη) hL_pos)).mono fun _ h ↦ h.le
  have hev_KB : ∀ᶠ t : ℕ in atTop, K * B ≤ t := eventually_ge_atTop (K * B)
  have hev_i1 : ∀ᶠ t : ℕ in atTop, max B M₀ + 1 ≤ adaptiveArmCount hK B score x t i :=
    (hcount i).eventually_ge_atTop (max B M₀ + 1)
  have hev_i2 : ∀ᶠ t : ℕ in atTop,
      adaptiveArmCount hK B score x S₀ i + 2 ≤ adaptiveArmCount hK B score x t i :=
    (hcount i).eventually_ge_atTop (adaptiveArmCount hK B score x S₀ i + 2)
  filter_upwards [hev_KB, hev_i1, hev_i2, hev_inv] with t ht_KB ht_i1 ht_i2 ht_inv
  have ht_B : B < adaptiveArmCount hK B score x t i :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left B M₀)) ht_i1
  obtain ⟨s, _, hs_lt, hs_succ, hs_score⟩ :=
    exists_last_visit_score_le hK B score x ht_KB ht_B
  have hNi_ge : M₀ ≤ adaptiveArmCount hK B score x s i := by
    have h1 : max B M₀ + 1 ≤ adaptiveArmCount hK B score x s i + 1 := hs_succ ▸ ht_i1
    exact le_trans (le_max_right B M₀) (Nat.succ_le_succ_iff.mp h1)
  have hS₀_lt_s : S₀ < s := by
    by_contra hs_le
    rw [Nat.not_lt] at hs_le
    have hmono := monotone_adaptiveArmCount hK B score x i hs_le
    have hlt : adaptiveArmCount hK B score x S₀ i < adaptiveArmCount hK B score x s i := by
      have h1 : adaptiveArmCount hK B score x S₀ i + 2 ≤ adaptiveArmCount hK B score x s i + 1 :=
        hs_succ ▸ ht_i2
      omega
    exact lt_irrefl _ (lt_of_le_of_lt hmono hlt)
  have hNj_ge : M₀ ≤ adaptiveArmCount hK B score x s j := hS₀ s hS₀_lt_s.le
  have hNj_le_t : adaptiveArmCount hK B score x s j ≤ adaptiveArmCount hK B score x t j :=
    monotone_adaptiveArmCount hK B score x j hs_lt.le
  have hNj_pos : (0 : ℝ) < adaptiveArmCount hK B score x t j := by
    have h1 : 1 ≤ adaptiveArmCount hK B score x t j :=
      le_trans (hM₀ (adaptiveArmCount hK B score x s j) hNj_ge).1 hNj_le_t
    exact Nat.cast_pos.mpr h1
  have hi_ub : score i (adaptiveArmCount hK B score x s i) (adaptiveArmMean hK B score x s i) ≤
      -(1 - δ) * c i * (adaptiveArmCount hK B score x s i : ℝ) ^ ω := by
    rw [adaptiveArmMean_eq_inv_smul_sum_range]
    exact (hM₀ (adaptiveArmCount hK B score x s i) hNi_ge).2.1.2
  have hj_lb : -(1 + δ) * c j * (adaptiveArmCount hK B score x s j : ℝ) ^ ω ≤
      score j (adaptiveArmCount hK B score x s j) (adaptiveArmMean hK B score x s j) := by
    rw [adaptiveArmMean_eq_inv_smul_sum_range]
    exact (hM₀ (adaptiveArmCount hK B score x s j) hNj_ge).2.2.1
  have hrpow_le : (adaptiveArmCount hK B score x s j : ℝ) ^ ω ≤
      (adaptiveArmCount hK B score x t j : ℝ) ^ ω :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNj_le_t) hω.le
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have h1add_pos : 0 < 1 + δ := by linarith
  have hpow_ineq :
      (1 - δ) * c i * (adaptiveArmCount hK B score x s i : ℝ) ^ ω ≤
        (1 + δ) * c j * (adaptiveArmCount hK B score x t j : ℝ) ^ ω := by
    have hchain := le_trans hj_lb (le_trans (hs_score j) hi_ub)
    have hmul_le : (1 + δ) * c j * (adaptiveArmCount hK B score x s j : ℝ) ^ ω ≤
        (1 + δ) * c j * (adaptiveArmCount hK B score x t j : ℝ) ^ ω :=
      mul_le_mul_of_nonneg_left hrpow_le (mul_pos h1add_pos (hc j)).le
    linarith
  have hNjt_rpow_pos : (0 : ℝ) < (adaptiveArmCount hK B score x t j : ℝ) ^ ω :=
    Real.rpow_pos_of_pos hNj_pos ω
  have hdiv_pow :
      ((adaptiveArmCount hK B score x s i : ℝ) /
        (adaptiveArmCount hK B score x t j : ℝ)) ^ ω ≤
        ((1 + δ) / (1 - δ)) * (c j / c i) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) hNj_pos.le, div_le_iff₀ hNjt_rpow_pos]
    have h1sub_ne : 1 - δ ≠ 0 := h1sub_pos.ne'
    have hci_ne : c i ≠ 0 := (hc i).ne'
    have hne : (1 - δ) * c i ≠ 0 := mul_ne_zero h1sub_ne hci_ne
    calc
      (adaptiveArmCount hK B score x s i : ℝ) ^ ω
        = ((1 - δ) * c i * (adaptiveArmCount hK B score x s i : ℝ) ^ ω) /
            ((1 - δ) * c i) := (mul_div_cancel_left₀ _ hne).symm
      _ ≤ ((1 + δ) * c j * (adaptiveArmCount hK B score x t j : ℝ) ^ ω) /
            ((1 - δ) * c i) :=
          div_le_div_of_nonneg_right hpow_ineq (mul_pos h1sub_pos (hc i)).le
      _ = ((1 + δ) / (1 - δ)) * (c j / c i) *
            (adaptiveArmCount hK B score x t j : ℝ) ^ ω := by
          field_simp [h1sub_ne, hci_ne]
  have hNis_div_le :
      (adaptiveArmCount hK B score x s i : ℝ) / (adaptiveArmCount hK B score x t j : ℝ) ≤
        g δ * (c j / c i) ^ ω⁻¹ := by
    have hbase : 0 ≤ (adaptiveArmCount hK B score x s i : ℝ) /
        (adaptiveArmCount hK B score x t j : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hNj_pos.le
    have hrpow_inv := Real.rpow_le_rpow (Real.rpow_nonneg hbase ω) hdiv_pow
      (inv_nonneg.mpr hω.le)
    rw [Real.rpow_rpow_inv hbase hω.ne',
      Real.mul_rpow (div_nonneg h1add_pos.le h1sub_pos.le) (div_nonneg (hc j).le (hc i).le)]
      at hrpow_inv
    exact hrpow_inv
  have hNit_eq : (adaptiveArmCount hK B score x t i : ℝ) /
      (adaptiveArmCount hK B score x t j : ℝ) =
      (adaptiveArmCount hK B score x s i : ℝ) / (adaptiveArmCount hK B score x t j : ℝ) +
        1 / (adaptiveArmCount hK B score x t j : ℝ) := by
    rw [← hs_succ, Nat.cast_add, Nat.cast_one, add_div]
  calc
    (adaptiveArmCount hK B score x t i : ℝ) / (adaptiveArmCount hK B score x t j : ℝ)
      = (adaptiveArmCount hK B score x s i : ℝ) / (adaptiveArmCount hK B score x t j : ℝ) +
          1 / (adaptiveArmCount hK B score x t j : ℝ) := hNit_eq
    _ ≤ g δ * (c j / c i) ^ ω⁻¹ + (η / 2) * (c j / c i) ^ ω⁻¹ :=
        add_le_add hNis_div_le ht_inv
    _ ≤ (1 + η / 2) * (c j / c i) ^ ω⁻¹ + (η / 2) * (c j / c i) ^ ω⁻¹ := by
        gcongr
    _ = (1 + η) * (c j / c i) ^ ω⁻¹ := by ring

/-- Pairwise pull-count ratio convergence: under power-law score asymptotics
`score j m (u m) ~[atTop] -(c j) * (m : ℝ) ^ ω` along sequences `u : ℕ → R` converging to
`μ j : R` with `0 < ω` and `0 < c j`, the ratio `N_i(t) / N_j(t)` converges to `(c j / c i) ^ ω⁻¹`
for every pair of arms `i, j : Fin K`. -/
theorem tendsto_adaptiveArmCount_div_of_isEquivalent {K : ℕ} {R : Type*}
    [AddCommMonoid R] [SMul ℝ R] [TopologicalSpace R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (μ : Fin K → R) (c : Fin K → ℝ)
    (ω : ℝ) (hω : 0 < ω) (hc : ∀ j : Fin K, 0 < c j)
    (hx : ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop (𝓝 (μ j)))
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → R),
      Tendsto u atTop (𝓝 (μ j)) →
        (fun m : ℕ ↦ score j m (u m)) ~[atTop] fun m : ℕ ↦ -(c j) * (m : ℝ) ^ ω) :
    ∀ i j : Fin K,
      Tendsto (fun t : ℕ ↦
        (adaptiveArmCount hK B score x t i : ℝ) / adaptiveArmCount hK B score x t j)
        atTop (𝓝 ((c j / c i) ^ ω⁻¹)) := by
  intro i j
  have hcount := tendsto_adaptiveArmCount_atTop_of_isEquivalent hK B score x μ c ω hω hc hx hscore
  set L : ℝ := (c j / c i) ^ ω⁻¹
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos (hc j) (hc i)) _
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set aPos : ℝ := max a (L / 2)
    have ha_le : a ≤ aPos := le_max_left a (L / 2)
    have haPos_pos : 0 < aPos := lt_of_lt_of_le (half_pos hL_pos) (le_max_right a (L / 2))
    have haPos_lt : aPos < L := max_lt ha (half_lt_self hL_pos)
    set η : ℝ := (L - aPos) / (2 * aPos)
    have hη_pos : 0 < η := div_pos (sub_pos.mpr haPos_lt) (mul_pos zero_lt_two haPos_pos)
    have h1η_pos : 0 < 1 + η := by linarith
    have hprod_lt : (1 + η) * aPos < L := by
      have hcalc : (1 + η) * aPos = (aPos + L) / 2 := by
        dsimp [η]
        have haPos_ne : aPos ≠ 0 := haPos_pos.ne'
        field_simp [haPos_ne]
        ring
      rw [hcalc]
      linarith
    have ha_lt_div : a < L / (1 + η) := lt_of_le_of_lt ha_le ((lt_div_iff₀' h1η_pos).mpr hprod_lt)
    have hL_inv : (c i / c j) ^ ω⁻¹ = L⁻¹ := by
      dsimp [L]
      rw [← inv_div (c j) (c i), Real.inv_rpow (div_nonneg (hc j).le (hc i).le)]
    have hev_ji := eventually_adaptiveArmCount_div_le_of_isEquivalent
      hK B score x μ c ω hω hc hx hscore j i hη_pos
    have hev_i : ∀ᶠ t : ℕ in atTop, 1 ≤ adaptiveArmCount hK B score x t i :=
      (hcount i).eventually_ge_atTop 1
    have hev_j : ∀ᶠ t : ℕ in atTop, 1 ≤ adaptiveArmCount hK B score x t j :=
      (hcount j).eventually_ge_atTop 1
    filter_upwards [hev_ji, hev_i, hev_j] with t ht_ji ht_i ht_j
    have hNi_pos : (0 : ℝ) < adaptiveArmCount hK B score x t i := Nat.cast_pos.mpr ht_i
    have hNj_pos : (0 : ℝ) < adaptiveArmCount hK B score x t j := Nat.cast_pos.mpr ht_j
    have hji_pos : (0 : ℝ) <
        (adaptiveArmCount hK B score x t j : ℝ) / adaptiveArmCount hK B score x t i :=
      div_pos hNj_pos hNi_pos
    have hji_le : (adaptiveArmCount hK B score x t j : ℝ) /
        adaptiveArmCount hK B score x t i ≤ (1 + η) * L⁻¹ := by
      simpa [hL_inv] using ht_ji
    have hinv_le : ((1 + η) * L⁻¹)⁻¹ ≤
        ((adaptiveArmCount hK B score x t j : ℝ) / adaptiveArmCount hK B score x t i)⁻¹ :=
      inv_anti₀ hji_pos hji_le
    have hinv_eq1 : ((1 + η) * L⁻¹)⁻¹ = L / (1 + η) := by
      rw [mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    have hinv_eq2 :
        ((adaptiveArmCount hK B score x t j : ℝ) / adaptiveArmCount hK B score x t i)⁻¹ =
          (adaptiveArmCount hK B score x t i : ℝ) / adaptiveArmCount hK B score x t j :=
      inv_div _ _
    rw [hinv_eq1, hinv_eq2] at hinv_le
    exact lt_of_lt_of_le ha_lt_div hinv_le
  · set η : ℝ := (b - L) / (2 * L)
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hb) (mul_pos zero_lt_two hL_pos)
    have hprod_lt : (1 + η) * L < b := by
      have hcalc : (1 + η) * L = (L + b) / 2 := by
        dsimp [η]
        have hL_ne : L ≠ 0 := hL_pos.ne'
        field_simp [hL_ne]
        ring
      rw [hcalc]
      linarith
    have hev_ij := eventually_adaptiveArmCount_div_le_of_isEquivalent
      hK B score x μ c ω hω hc hx hscore i j hη_pos
    exact hev_ij.mono fun t ht_ij ↦ lt_of_le_of_lt ht_ij hprod_lt

/-- Deterministic limiting allocation ratio theorem: when arm scores satisfy
`score j m (u m) ~[atTop] -(c j) * (m : ℝ) ^ ω` along sequences `u : ℕ → R` converging to
`μ j : R` with `0 < ω` and `0 < c j`, the empirical allocation fraction
`adaptiveAllocRatio hK B score x t j` converges to `limitingAllocRatio c ω j` for every arm
`j : Fin K`. -/
theorem tendsto_adaptiveAllocRatio_of_isEquivalent {K : ℕ} {R : Type*}
    [AddCommMonoid R] [SMul ℝ R] [TopologicalSpace R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (μ : Fin K → R) (c : Fin K → ℝ)
    (ω : ℝ) (hω : 0 < ω) (hc : ∀ j : Fin K, 0 < c j)
    (hx : ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop (𝓝 (μ j)))
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → R),
      Tendsto u atTop (𝓝 (μ j)) →
        (fun m : ℕ ↦ score j m (u m)) ~[atTop] fun m : ℕ ↦ -(c j) * (m : ℝ) ^ ω) :
    ∀ j : Fin K,
      Tendsto (adaptiveAllocRatio hK B score x · j) atTop (𝓝 (limitingAllocRatio c ω j)) := by
  intro j
  have hcount := tendsto_adaptiveArmCount_atTop_of_isEquivalent hK B score x μ c ω hω hc hx hscore
  have hdiv := tendsto_adaptiveArmCount_div_of_isEquivalent hK B score x μ c ω hω hc hx hscore
  have hsum_tendsto :
      Tendsto (fun t : ℕ ↦ ∑ i : Fin K,
        (adaptiveArmCount hK B score x t i : ℝ) / adaptiveArmCount hK B score x t j)
        atTop (𝓝 (∑ i : Fin K, (c j / c i) ^ ω⁻¹)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hdiv i j
  have hsum_pos : 0 < ∑ i : Fin K, (c j / c i) ^ ω⁻¹ :=
    Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (div_nonneg (hc j).le (hc i).le) _)
      ⟨j, Finset.mem_univ j, Real.rpow_pos_of_pos (div_pos (hc j) (hc j)) _⟩
  have hinv_tendsto :
      Tendsto (fun t : ℕ ↦ (∑ i : Fin K,
        (adaptiveArmCount hK B score x t i : ℝ) / adaptiveArmCount hK B score x t j)⁻¹)
        atTop (𝓝 (limitingAllocRatio c ω j)) := by
    rw [← inv_sum_div_rpow_eq_limitingAllocRatio hc ω j]
    exact hsum_tendsto.inv₀ hsum_pos.ne'
  have hev_eq :
      (fun t : ℕ ↦ (∑ i : Fin K,
        (adaptiveArmCount hK B score x t i : ℝ) / adaptiveArmCount hK B score x t j)⁻¹) =ᶠ[atTop]
        (adaptiveAllocRatio hK B score x · j) := by
    filter_upwards [(hcount j).eventually_ge_atTop 1] with t ht_j
    have ht_ge : 1 ≤ t := le_trans ht_j (adaptiveArmCount_le_self hK B score x t j)
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNj_ne : (adaptiveArmCount hK B score x t j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have hratio : adaptiveAllocRatio hK B score x t j =
        (adaptiveArmCount hK B score x t j : ℝ) / t :=
      adaptiveAllocRatio_def hK B score x t j
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_adaptiveArmCount, inv_div, hratio]
  exact hinv_tendsto.congr' hev_eq

/-- Almost-sure limiting allocation ratio convergence under the canonical Gaussian product
measure `gaussianArmProductMeasure μ v`. -/
theorem ae_tendsto_adaptiveAllocRatio_gaussianArmProductMeasure {K : ℕ} (hK : 0 < K)
    (B : ℕ) (score : Fin K → ℕ → ℝ → ℝ) (μ c : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (ω : ℝ) (hω : 0 < ω) (hc : ∀ j : Fin K, 0 < c j)
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → ℝ),
      Tendsto u atTop (𝓝 (μ j)) →
        (fun m : ℕ ↦ score j m (u m)) ~[atTop] fun m : ℕ ↦ -(c j) * (m : ℝ) ^ ω) :
    ∀ᵐ x ∂gaussianArmProductMeasure μ v,
      ∀ j : Fin K, Tendsto (adaptiveAllocRatio hK B score x · j) atTop
        (𝓝 (limitingAllocRatio c ω j)) := by
  filter_upwards [ae_tendsto_sampleMean_gaussianArmProductMeasure μ v] with x hx
  exact tendsto_adaptiveAllocRatio_of_isEquivalent hK B score x μ c ω hω hc
    (fun j ↦ by simpa only [smul_eq_mul, inv_mul_eq_div] using hx j) hscore

/-- Almost-sure limiting allocation ratio convergence on any probability space `(Ω, P)` for
arm-wise pairwise independent Gaussian reward sequences. -/
theorem ae_tendsto_adaptiveAllocRatio_of_hasLaw {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → ℝ → ℝ) (μ c : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (ω : ℝ) (hω : 0 < ω) (hc : ∀ j : Fin K, 0 < c j)
    (X : Fin K → ℕ → Ω → ℝ)
    (hindep : ∀ j : Fin K, Pairwise ((· ⟂ᵢ[P] ·) on X j))
    (hX : ∀ j : Fin K, ∀ m : ℕ, HasLaw (X j m) (gaussianReal (μ j) (v j)) P)
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → ℝ),
      Tendsto u atTop (𝓝 (μ j)) →
        (fun m : ℕ ↦ score j m (u m)) ~[atTop] fun m : ℕ ↦ -(c j) * (m : ℝ) ^ ω) :
    ∀ᵐ ξ ∂P, ∀ j : Fin K,
      Tendsto (adaptiveAllocRatio hK B score (fun j m ↦ X j m ξ) · j) atTop
        (𝓝 (limitingAllocRatio c ω j)) := by
  filter_upwards [ae_tendsto_sampleMean_of_hasLaw μ v X hindep hX] with ξ hξ
  exact tendsto_adaptiveAllocRatio_of_isEquivalent
    hK B score (fun j m ↦ X j m ξ) μ c ω hω hc
    (fun j ↦ by simpa only [smul_eq_mul, inv_mul_eq_div] using hξ j) hscore

end LimitingAllocation

/-! ### 3. Arm Ranking Consistency -/

section RankingConsistency

/-- Deterministic zero-indexed empirical rank of arm `j : Fin K` under score/distance vector
`d : Fin K → ℝ`, breaking ties by smaller arm index:
`empiricalArmRank d j = #{i | d i < d j} + #{i | d i = d j ∧ i < j}`. -/
def empiricalArmRank {K : ℕ} (d : Fin K → ℝ) (j : Fin K) : ℕ :=
  (Finset.univ.filter fun i : Fin K ↦ d i < d j).card +
    (Finset.univ.filter fun i : Fin K ↦ d i = d j ∧ i < j).card

/-- Definitional unfolding of `empiricalArmRank`. -/
theorem empiricalArmRank_def {K : ℕ} (d : Fin K → ℝ) (j : Fin K) :
    empiricalArmRank d j =
      (Finset.univ.filter fun i : Fin K ↦ d i < d j).card +
        (Finset.univ.filter fun i : Fin K ↦ d i = d j ∧ i < j).card := by
  rfl

private abbrev armLexLt {K : ℕ} (d : Fin K → ℝ) (i j : Fin K) : Prop :=
  d i < d j ∨ (d i = d j ∧ i < j)

private lemma armLexLt_irrefl {K : ℕ} (d : Fin K → ℝ) (i : Fin K) : ¬ armLexLt d i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma armLexLt_trans {K : ℕ} (d : Fin K → ℝ) {i j k : Fin K}
    (hij : armLexLt d i j) (hjk : armLexLt d j k) : armLexLt d i k := by
  rcases hij with hij | ⟨hij_eq, hij_lt⟩ <;> rcases hjk with hjk | ⟨hjk_eq, hjk_lt⟩
  · exact Or.inl (lt_trans hij hjk)
  · exact Or.inl (hjk_eq ▸ hij)
  · exact Or.inl (hij_eq ▸ hjk)
  · exact Or.inr ⟨hij_eq.trans hjk_eq, lt_trans hij_lt hjk_lt⟩

private lemma armLexLt_trichotomous {K : ℕ} (d : Fin K → ℝ) (i j : Fin K) :
    armLexLt d i j ∨ i = j ∨ armLexLt d j i := by
  rcases lt_trichotomy (d i) (d j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl (Or.inr ⟨h, hij⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hij⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private lemma empiricalArmRank_eq_card_armLexLt {K : ℕ} (d : Fin K → ℝ) (j : Fin K) :
    empiricalArmRank d j = (Finset.univ.filter fun i : Fin K ↦ armLexLt d i j).card := by
  rw [empiricalArmRank, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp [armLexLt]
  · rw [Finset.disjoint_filter]
    intro i _ hi1 hi2
    exact ne_of_lt hi1 hi2.1

private lemma armLexLt_iff_empiricalArmRank_lt {K : ℕ} (d : Fin K → ℝ) (i j : Fin K) :
    armLexLt d i j ↔ empiricalArmRank d i < empiricalArmRank d j := by
  constructor
  · intro hij
    rw [empiricalArmRank_eq_card_armLexLt, empiricalArmRank_eq_card_armLexLt]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ a, armLexLt_trans d ha.2 hij⟩
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, ?_⟩
      rw [Finset.mem_filter]
      rintro ⟨_, hii⟩
      exact armLexLt_irrefl d i hii
  · intro hlt
    rcases armLexLt_trichotomous d i j with hij | rfl | hji
    · exact hij
    · exact False.elim (lt_irrefl _ hlt)
    · have hji_lt : empiricalArmRank d j < empiricalArmRank d i :=
        (armLexLt_iff_empiricalArmRank_lt d j i).mp hji
      exact False.elim (lt_asymm hlt hji_lt)

/-- Every arm rank `empiricalArmRank d j` is strictly less than `K`. -/
theorem empiricalArmRank_lt {K : ℕ} (d : Fin K → ℝ) (j : Fin K) :
    empiricalArmRank d j < K := by
  rw [empiricalArmRank_eq_card_armLexLt]
  have hsub : (Finset.univ.filter fun i : Fin K ↦ armLexLt d i j) ⊆ Finset.univ.erase j := by
    intro i hi
    rw [Finset.mem_filter] at hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
    rintro rfl
    exact armLexLt_irrefl d i hi.2
  have hle : (Finset.univ.filter fun i : Fin K ↦ armLexLt d i j).card ≤
      (Finset.univ.erase j).card :=
    Finset.card_le_card hsub
  have hcard : (Finset.univ.erase j).card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hK : 0 < K := Fin.pos j
  omega

/-- `empiricalArmRank d : Fin K → ℕ` is injective for every vector `d : Fin K → ℝ`. -/
theorem empiricalArmRank_injective {K : ℕ} (d : Fin K → ℝ) :
    Function.Injective (empiricalArmRank d) := by
  intro i j hij
  rcases armLexLt_trichotomous d i j with h | rfl | h
  · exact False.elim (ne_of_lt ((armLexLt_iff_empiricalArmRank_lt d i j).mp h) hij)
  · rfl
  · exact False.elim (ne_of_gt ((armLexLt_iff_empiricalArmRank_lt d j i).mp h) hij)

/-- Bijection `Fin K ≃ Fin K` induced by `empiricalArmRank d`. -/
def empiricalArmRankEquiv {K : ℕ} (d : Fin K → ℝ) : Fin K ≃ Fin K :=
  Equiv.ofBijective
    (fun j : Fin K ↦ ⟨empiricalArmRank d j, empiricalArmRank_lt d j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ empiricalArmRank_injective d (congrArg Fin.val h), rfl⟩)

/-- Value of `empiricalArmRankEquiv d j` in `ℕ` equals `empiricalArmRank d j`. -/
@[simp, grind =]
theorem empiricalArmRankEquiv_apply {K : ℕ} (d : Fin K → ℝ) (j : Fin K) :
    (empiricalArmRankEquiv d j : ℕ) = empiricalArmRank d j := by
  rfl

/-- When all entries of `d` are pairwise distinct, `empiricalArmRank d j` simplifies to the count
of arms `i` with `d i < d j`. -/
theorem empiricalArmRank_eq_card_lt_of_distinct {K : ℕ} {d : Fin K → ℝ}
    (hd : ∀ i j : Fin K, i ≠ j → d i ≠ d j) (j : Fin K) :
    empiricalArmRank d j = (Finset.univ.filter fun i : Fin K ↦ d i < d j).card := by
  have hempty : (Finset.univ.filter fun i : Fin K ↦ d i = d j ∧ i < j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro i _ ⟨heq, hlt⟩
    exact hd i j (ne_of_lt hlt) heq
  rw [empiricalArmRank, hempty, Finset.card_empty, add_zero]

/-- Strict order preservation of `empiricalArmRank d` when all entries of `d` are distinct:
`d i < d j ↔ empiricalArmRank d i < empiricalArmRank d j`. -/
theorem strictMono_rank_of_distinct {K : ℕ} {d : Fin K → ℝ}
    (hd : ∀ i j : Fin K, i ≠ j → d i ≠ d j) (i j : Fin K) :
    d i < d j ↔ empiricalArmRank d i < empiricalArmRank d j := by
  rw [← armLexLt_iff_empiricalArmRank_lt]
  refine ⟨Or.inl, ?_⟩
  rintro (h | ⟨heq, hlt⟩)
  · exact h
  · exact False.elim (hd i j (ne_of_lt hlt) heq)

/-- Strict order preservation of `empiricalArmRankEquiv d : Fin K ≃ Fin K` when all entries of
`d` are distinct: `d i < d j ↔ empiricalArmRankEquiv d i < empiricalArmRankEquiv d j`. -/
theorem empiricalArmRankEquiv_lt_iff_of_distinct {K : ℕ} {d : Fin K → ℝ}
    (hd : ∀ i j : Fin K, i ≠ j → d i ≠ d j) (i j : Fin K) :
    d i < d j ↔ empiricalArmRankEquiv d i < empiricalArmRankEquiv d j := by
  rw [Fin.lt_def, empiricalArmRankEquiv_apply, empiricalArmRankEquiv_apply]
  exact strictMono_rank_of_distinct hd i j

/-- Constructive `argmin` best arm under `d : Fin K → ℝ`, breaking ties by smallest arm index. -/
def bestArm {K : ℕ} (hK : 0 < K) (d : Fin K → ℝ) : Fin K :=
  chooseMaxArm hK (-d)

/-- Definitional unfolding of `bestArm`. -/
theorem bestArm_def {K : ℕ} (hK : 0 < K) (d : Fin K → ℝ) :
    bestArm hK d = chooseMaxArm hK (-d) := by
  rfl

/-- Optimality of `bestArm`: `d (bestArm hK d) ≤ d i` for every arm `i : Fin K`. -/
theorem bestArm_spec {K : ℕ} (hK : 0 < K) (d : Fin K → ℝ) (i : Fin K) :
    d (bestArm hK d) ≤ d i := by
  have h := chooseMaxArm_spec hK (-d) i
  simpa [bestArm] using h

/-- Tie-breaking property of `bestArm`: `bestArm hK d` is at most any arm `j` minimizing `d`. -/
theorem bestArm_le {K : ℕ} (hK : 0 < K) (d : Fin K → ℝ) {j : Fin K}
    (hj : ∀ i : Fin K, d j ≤ d i) : bestArm hK d ≤ j :=
  chooseMaxArm_le hK (-d) fun i ↦ neg_le_neg (hj i)

/-- Characterization of `bestArm hK d = j` as the smallest index minimizing `d`. -/
theorem bestArm_eq_iff {K : ℕ} (hK : 0 < K) (d : Fin K → ℝ) (j : Fin K) :
    bestArm hK d = j ↔
      (∀ i : Fin K, d j ≤ d i) ∧ ∀ k : Fin K, (∀ i : Fin K, d k ≤ d i) → j ≤ k := by
  rw [bestArm, chooseMaxArm_eq_iff]
  simp

/-- `bestArm hK d` has rank `0` under `empiricalArmRank d`. -/
@[simp]
theorem empiricalArmRank_bestArm {K : ℕ} (hK : 0 < K) (d : Fin K → ℝ) :
    empiricalArmRank d (bestArm hK d) = 0 := by
  rw [empiricalArmRank_eq_card_armLexLt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ (hlt | ⟨heq, hidx⟩)
  · exact not_lt_of_ge (bestArm_spec hK d i) hlt
  · have hmin : ∀ k : Fin K, d i ≤ d k := fun k ↦ heq ▸ bestArm_spec hK d k
    exact not_lt_of_ge (bestArm_le hK d hmin) hidx

/-- Constructive second-best arm under `d : Fin K → ℝ`, returning the smallest index minimizing
`d` over `Finset.univ.erase (bestArm hK d)` when `1 < K` (and `⟨0, hK⟩` when `K = 1`). -/
def secondBestArm {K : ℕ} (hK : 0 < K) (d : Fin K → ℝ) : Fin K :=
  if hK2 : 1 < K then
    Finset.min'
      ((Finset.univ.erase (bestArm hK d)).filter fun j ↦
        ∀ i ∈ Finset.univ.erase (bestArm hK d), d j ≤ d i)
      (by
        have hne : (Finset.univ.erase (bestArm hK d)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          omega
        obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image _ d hne
        exact ⟨j, Finset.mem_filter.mpr ⟨hj_mem, hj_min⟩⟩)
  else ⟨0, hK⟩

/-- When `1 < K`, `secondBestArm hK d` is distinct from `bestArm hK d`. -/
theorem secondBestArm_ne_bestArm {K : ℕ} (hK : 0 < K) (hK2 : 1 < K) (d : Fin K → ℝ) :
    secondBestArm hK d ≠ bestArm hK d := by
  have hmem : secondBestArm hK d ∈
      (Finset.univ.erase (bestArm hK d)).filter fun j ↦
        ∀ i ∈ Finset.univ.erase (bestArm hK d), d j ≤ d i := by
    rw [secondBestArm]
    split_ifs
    exact Finset.min'_mem _ _
  exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1

/-- When `1 < K`, `secondBestArm hK d` minimizes `d` among all arms other than `bestArm hK d`. -/
theorem secondBestArm_spec {K : ℕ} (hK : 0 < K) (hK2 : 1 < K) (d : Fin K → ℝ)
    {i : Fin K} (hi : i ≠ bestArm hK d) :
    d (secondBestArm hK d) ≤ d i := by
  have hmem : secondBestArm hK d ∈
      (Finset.univ.erase (bestArm hK d)).filter fun j ↦
        ∀ l ∈ Finset.univ.erase (bestArm hK d), d j ≤ d l := by
    rw [secondBestArm]
    split_ifs
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

/-- Tie-breaking property of `secondBestArm`: when `1 < K`, `secondBestArm hK d` is at most any
arm `j ≠ bestArm hK d` that minimizes `d` among arms distinct from `bestArm hK d`. -/
theorem secondBestArm_le {K : ℕ} (hK : 0 < K) (hK2 : 1 < K) (d : Fin K → ℝ)
    {j : Fin K} (hj_ne : j ≠ bestArm hK d)
    (hj_min : ∀ i : Fin K, i ≠ bestArm hK d → d j ≤ d i) :
    secondBestArm hK d ≤ j := by
  have hmem : j ∈
      (Finset.univ.erase (bestArm hK d)).filter fun l ↦
        ∀ i ∈ Finset.univ.erase (bestArm hK d), d l ≤ d i :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩,
      fun i hi ↦ hj_min i (Finset.mem_erase.mp hi).1⟩
  rw [secondBestArm]
  split_ifs
  exact Finset.min'_le _ j hmem

/-- When `1 < K`, `secondBestArm hK d` has rank `1` under `empiricalArmRank d`. -/
@[simp]
theorem empiricalArmRank_secondBestArm {K : ℕ} {hK : 0 < K} (hK2 : 1 < K) (d : Fin K → ℝ) :
    empiricalArmRank d (secondBestArm hK d) = 1 := by
  rw [empiricalArmRank_eq_card_armLexLt]
  have hset :
      (Finset.univ.filter fun i : Fin K ↦ armLexLt d i (secondBestArm hK d)) =
        {bestArm hK d} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hi⟩ ↦ ?_, ?_⟩
    · by_contra hi_ne
      have hspec := secondBestArm_spec hK hK2 d hi_ne
      rcases hi with hlt | ⟨heq, hidx⟩
      · exact not_lt_of_ge hspec hlt
      · have hmin : ∀ l : Fin K, l ≠ bestArm hK d → d i ≤ d l :=
          fun l hl ↦ heq ▸ secondBestArm_spec hK hK2 d hl
        exact not_lt_of_ge (secondBestArm_le hK hK2 d hi_ne hmin) hidx
    · rintro rfl
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases lt_or_eq_of_le (bestArm_spec hK d (secondBestArm hK d)) with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, lt_of_le_of_ne ?_ (secondBestArm_ne_bestArm hK hK2 d).symm⟩
        exact bestArm_le hK d fun l ↦ heq ▸ bestArm_spec hK d l
  rw [hset, Finset.card_singleton]

/-- Equality of empirical ranks implies equality of `bestArm`. -/
theorem bestArm_eq_of_empiricalArmRank_eq {K : ℕ} (hK : 0 < K) {d₁ d₂ : Fin K → ℝ}
    (h : empiricalArmRank d₁ = empiricalArmRank d₂) :
    bestArm hK d₁ = bestArm hK d₂ := by
  refine empiricalArmRank_injective d₁ ?_
  have h1 : empiricalArmRank d₁ (bestArm hK d₁) = 0 := empiricalArmRank_bestArm hK d₁
  have h2 : empiricalArmRank d₂ (bestArm hK d₂) = 0 := empiricalArmRank_bestArm hK d₂
  rw [h1, ← h2, h]

/-- Equality of empirical ranks implies equality of `secondBestArm`. -/
theorem secondBestArm_eq_of_empiricalArmRank_eq {K : ℕ} (hK : 0 < K) {d₁ d₂ : Fin K → ℝ}
    (h : empiricalArmRank d₁ = empiricalArmRank d₂) :
    secondBestArm hK d₁ = secondBestArm hK d₂ := by
  by_cases hK2 : 1 < K
  · refine empiricalArmRank_injective d₁ ?_
    have h1 : empiricalArmRank d₁ (secondBestArm hK d₁) = 1 :=
      empiricalArmRank_secondBestArm hK2 d₁
    have h2 : empiricalArmRank d₂ (secondBestArm hK d₂) = 1 :=
      empiricalArmRank_secondBestArm hK2 d₂
    rw [h1, ← h2, h]
  · simp only [secondBestArm]
    split_ifs
    rfl

/-- Eventual rank recovery: if `dhat t j → d j` for all `j : Fin K` and `d` has pairwise
distinct entries, then `empiricalArmRank (dhat t) = empiricalArmRank d` for all sufficiently
large `t`. -/
theorem eventually_empiricalArmRank_eq {K : ℕ} {dhat : ℕ → Fin K → ℝ} {d : Fin K → ℝ}
    (htend : ∀ j : Fin K, Tendsto (dhat · j) atTop (𝓝 (d j)))
    (hd : ∀ i j : Fin K, i ≠ j → d i ≠ d j) :
    ∀ᶠ t in atTop, empiricalArmRank (dhat t) = empiricalArmRank d := by
  have hpair : ∀ i j : Fin K, ∀ᶠ t in atTop, d i < d j → dhat t i < dhat t j := by
    intro i j
    by_cases hij : d i < d j
    · exact ((htend i).eventually_lt (htend j) hij).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ False.elim (hij h)
  have hall : ∀ᶠ t in atTop, ∀ i j : Fin K, d i < d j → dhat t i < dhat t j :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hpair i j
  filter_upwards [hall] with t ht
  have hdhat_distinct : ∀ i j : Fin K, i ≠ j → dhat t i ≠ dhat t j := by
    intro i j hij
    rcases lt_or_gt_of_ne (hd i j hij) with hlt | hgt
    · exact ne_of_lt (ht i j hlt)
    · exact ne_of_gt (ht j i hgt)
  have hlt_iff : ∀ i j : Fin K, dhat t i < dhat t j ↔ d i < d j := by
    intro i j
    refine ⟨fun hlt ↦ ?_, ht i j⟩
    by_contra hnot
    rcases le_iff_lt_or_eq.mp (not_lt.mp hnot) with hgt | heq
    · exact lt_asymm hlt (ht j i hgt)
    · obtain rfl : j = i := by
        by_contra hne
        exact hd j i hne heq
      exact lt_irrefl _ hlt
  ext j
  rw [empiricalArmRank_eq_card_lt_of_distinct hdhat_distinct j,
    empiricalArmRank_eq_card_lt_of_distinct hd j]
  congr 1
  ext i
  simp [hlt_iff i j]

/-- Eventual best-arm identification: if `dhat t j → d j` for all `j : Fin K` and `d` has
pairwise distinct entries, then `bestArm hK (dhat t) = bestArm hK d` eventually. -/
theorem eventually_bestArm_eq {K : ℕ} (hK : 0 < K) {dhat : ℕ → Fin K → ℝ} {d : Fin K → ℝ}
    (htend : ∀ j : Fin K, Tendsto (dhat · j) atTop (𝓝 (d j)))
    (hd : ∀ i j : Fin K, i ≠ j → d i ≠ d j) :
    ∀ᶠ t in atTop, bestArm hK (dhat t) = bestArm hK d :=
  (eventually_empiricalArmRank_eq htend hd).mono fun _ ht ↦
    bestArm_eq_of_empiricalArmRank_eq hK ht

/-- Eventual second-best-arm identification: if `dhat t j → d j` for all `j : Fin K` and `d` has
pairwise distinct entries, then `secondBestArm hK (dhat t) = secondBestArm hK d` eventually. -/
theorem eventually_secondBestArm_eq {K : ℕ} (hK : 0 < K) {dhat : ℕ → Fin K → ℝ} {d : Fin K → ℝ}
    (htend : ∀ j : Fin K, Tendsto (dhat · j) atTop (𝓝 (d j)))
    (hd : ∀ i j : Fin K, i ≠ j → d i ≠ d j) :
    ∀ᶠ t in atTop, secondBestArm hK (dhat t) = secondBestArm hK d :=
  (eventually_empiricalArmRank_eq htend hd).mono fun _ ht ↦
    secondBestArm_eq_of_empiricalArmRank_eq hK ht

/-- Arm ranking consistency along adaptive allocation trajectories: if every arm's scaled sample
average converges to `μ j : R`, every arm is pulled infinitely often, and `g j : R → ℝ` is
continuous at `μ j` with pairwise distinct target scores `g i (μ i) ≠ g j (μ j)`, then the
empirical ranking of `j ↦ g j (adaptiveArmMean hK B score x t j)` stabilizes to
`empiricalArmRank (fun j ↦ g j (μ j))`. -/
theorem tendsto_empiricalRank_of_tendsto_count {K : ℕ} {R : Type*}
    [AddCommMonoid R] [SMul ℝ R] [TopologicalSpace R] (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → R → ℝ) (x : Fin K → ℕ → R) (μ : Fin K → R)
    (g : Fin K → R → ℝ)
    (hg : ∀ j : Fin K, ContinuousAt (g j) (μ j))
    (hx : ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop (𝓝 (μ j)))
    (hcount : ∀ j : Fin K, Tendsto (adaptiveArmCount hK B score x · j) atTop atTop)
    (hd : ∀ i j : Fin K, i ≠ j → g i (μ i) ≠ g j (μ j)) :
    ∀ᶠ t in atTop,
      empiricalArmRank (fun j ↦ g j (adaptiveArmMean hK B score x t j)) =
        empiricalArmRank (fun j ↦ g j (μ j)) := by
  refine eventually_empiricalArmRank_eq (fun j ↦ ?_) hd
  exact (hg j).tendsto.comp
    (tendsto_adaptiveArmMean_of_tendsto_count hK B score x (hx j) (hcount j))

/-- Convergence of empirical rank-recovery probability to `1`: if `P`-almost surely
`empiricalArmRank (dhat ω t) = empiricalArmRank d` for all sufficiently large `t`, then
`P.real {ω | empiricalArmRank (dhat ω t) = empiricalArmRank d} → 1` as `t → ∞`. -/
theorem tendsto_measureReal_empiricalArmRank_eq_one {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (dhat : Ω → ℕ → Fin K → ℝ) (d : Fin K → ℝ)
    (hae : ∀ᵐ ω ∂P, ∀ᶠ t in atTop, empiricalArmRank (dhat ω t) = empiricalArmRank d) :
    Tendsto (fun t ↦ P.real {ω | empiricalArmRank (dhat ω t) = empiricalArmRank d})
      atTop (𝓝 1) := by
  let B : ℕ → Set Ω := fun N ↦ {ω | ∀ t ≥ N, empiricalArmRank (dhat ω t) = empiricalArmRank d}
  have hB_mono : Monotone B := by
    intro M N hMN ω hω t ht
    exact hω t (le_trans hMN ht)
  have hB_tendsto : Tendsto (fun N ↦ P (B N)) atTop (𝓝 (P (⋃ N : ℕ, B N))) :=
    tendsto_measure_iUnion_atTop hB_mono
  have hU_compl : (⋃ N : ℕ, B N)ᶜ =
      {ω | ¬ ∀ᶠ t : ℕ in atTop, empiricalArmRank (dhat ω t) = empiricalArmRank d} := by
    ext ω
    simp [B, eventually_atTop]
  have hU_compl_zero : P (⋃ N : ℕ, B N)ᶜ = 0 := by
    rw [hU_compl]
    exact ae_iff.mp hae
  have hU_one : P (⋃ N : ℕ, B N) = 1 := by
    refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ((⋃ N : ℕ, B N) ∪ (⋃ N : ℕ, B N)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ P (⋃ N : ℕ, B N) + P (⋃ N : ℕ, B N)ᶜ := measure_union_le _ _
      _ = P (⋃ N : ℕ, B N) := by rw [hU_compl_zero, add_zero]
  rw [hU_one] at hB_tendsto
  have hA_tendsto :
      Tendsto (fun t ↦ P {ω | empiricalArmRank (dhat ω t) = empiricalArmRank d})
        atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hB_tendsto tendsto_const_nhds
      (fun t ↦ measure_mono fun ω hω ↦ hω t le_rfl)
      (fun t ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  have hcont : ContinuousAt ENNReal.toReal (1 : ℝ≥0∞) :=
    ENNReal.continuousAt_toReal (by simp)
  exact (hcont.tendsto.comp hA_tendsto).congr fun t ↦ (measureReal_def P _).symm

/-- Almost-sure ranking consistency and rank-recovery probability convergence on the canonical
multi-arm Gaussian product space `gaussianArmProductMeasure μ v`. -/
theorem ae_tendsto_empiricalRank_gaussianArmProductMeasure {K : ℕ} (hK : 0 < K) (B : ℕ)
    (score : Fin K → ℕ → ℝ → ℝ) (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (g : Fin K → ℝ → ℝ)
    (hg : ∀ j : Fin K, ContinuousAt (g j) (μ j))
    (hscore : ∀ j : Fin K, ∀ (u : ℕ → ℝ),
      Tendsto u atTop (𝓝 (μ j)) → Tendsto (fun m : ℕ ↦ score j m (u m)) atTop atBot)
    (hd : ∀ i j : Fin K, i ≠ j → g i (μ i) ≠ g j (μ j)) :
    (∀ᵐ ω ∂gaussianArmProductMeasure μ v, ∀ᶠ t in atTop,
      empiricalArmRank (fun j ↦ g j (adaptiveArmMean hK B score ω t j)) =
        empiricalArmRank (fun j ↦ g j (μ j))) ∧
    Tendsto (fun t ↦ (gaussianArmProductMeasure μ v).real
      {ω | empiricalArmRank (fun j ↦ g j (adaptiveArmMean hK B score ω t j)) =
        empiricalArmRank (fun j ↦ g j (μ j))}) atTop (𝓝 1) := by
  have hae : ∀ᵐ ω ∂gaussianArmProductMeasure μ v, ∀ᶠ t in atTop,
      empiricalArmRank (fun j ↦ g j (adaptiveArmMean hK B score ω t j)) =
        empiricalArmRank (fun j ↦ g j (μ j)) := by
    filter_upwards [ae_tendsto_sampleMean_gaussianArmProductMeasure μ v] with ω hω
    have hω' : ∀ j : Fin K,
        Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, ω j i) atTop (𝓝 (μ j)) :=
      fun j ↦ by simpa only [smul_eq_mul, inv_mul_eq_div] using hω j
    have hcount := tendsto_adaptiveArmCount_atTop_of_tendsto_atBot hK B score ω μ hω' hscore
    exact tendsto_empiricalRank_of_tendsto_count hK B score ω μ g hg hω' hcount hd
  exact ⟨hae, tendsto_measureReal_empiricalArmRank_eq_one _ _ hae⟩

end RankingConsistency

/-! ### 4. Sanity Benchmarks on Concrete Multi-Arm Models -/

section Benchmarks

/-- Two-arm inverse-power allocation benchmark (`K = 2`, burn-in `B = 1`, exponent `ω = 2`,
scale vector `c = ![1, 4]`): the limiting allocation ratios are `2 / 3` and `1 / 3`, and the
empirical allocation proportions converge to `![2 / 3, 1 / 3]`. -/
theorem twoArmInversePower_limitingRatio_benchmark :
    let hK : 0 < 2 := by decide
    let c : Fin 2 → ℝ := ![1, 4]
    let ω : ℝ := 2
    let score : Fin 2 → ℕ → ℝ → ℝ := fun j m _ ↦ -(c j) * (m : ℝ) ^ ω
    let x : Fin 2 → ℕ → ℝ := fun _ _ ↦ 0
    limitingAllocRatio c ω 0 = 2 / 3 ∧
      limitingAllocRatio c ω 1 = 1 / 3 ∧
      Tendsto (adaptiveAllocRatio hK 1 score x · 0) atTop (𝓝 (2 / 3)) ∧
      Tendsto (adaptiveAllocRatio hK 1 score x · 1) atTop (𝓝 (1 / 3)) := by
  intro hK c ω score x
  have hc0 : (c 0) ^ (-ω⁻¹) = 1 := by
    simp [c]
  have hc1 : (c 1) ^ (-ω⁻¹) = 1 / 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [show c 1 = (4 : ℝ) from rfl, h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [ω]
  have hsum : ∑ l : Fin 2, (c l) ^ (-ω⁻¹) = 3 / 2 := by
    rw [Fin.sum_univ_two, hc0, hc1]
    norm_num
  have hlim0 : limitingAllocRatio c ω 0 = 2 / 3 := by
    rw [limitingAllocRatio_apply, hc0, hsum]
    norm_num
  have hlim1 : limitingAllocRatio c ω 1 = 1 / 3 := by
    rw [limitingAllocRatio_apply, hc1, hsum]
    norm_num
  have hc_pos : ∀ j : Fin 2, 0 < c j := by
    intro j
    fin_cases j <;> norm_num [c]
  have hx : ∀ j : Fin 2,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, x j i) atTop
        (𝓝 ((0 : Fin 2 → ℝ) j)) := by
    intro j
    simp [x]
  have hscore : ∀ j : Fin 2, ∀ (u : ℕ → ℝ),
      Tendsto u atTop (𝓝 ((0 : Fin 2 → ℝ) j)) →
        (fun m : ℕ ↦ score j m (u m)) ~[atTop] fun m : ℕ ↦ -(c j) * (m : ℝ) ^ ω :=
    fun _ _ _ ↦ IsEquivalent.refl
  have htend := tendsto_adaptiveAllocRatio_of_isEquivalent
    hK 1 score x 0 c ω (by norm_num [ω]) hc_pos hx hscore
  have ht0 := htend 0
  have ht1 := htend 1
  rw [hlim0] at ht0
  rw [hlim1] at ht1
  exact ⟨hlim0, hlim1, ht0, ht1⟩

/-- Three-arm deterministic ranking benchmark (`K = 3`, `d = ![3, 1, 2]`): `bestArm` selects arm
`1` (rank `0`), `secondBestArm` selects arm `2` (rank `1`), and arm `0` receives rank `2`. -/
theorem threeArmRanking_benchmark :
    let hK : 0 < 3 := by decide
    let d : Fin 3 → ℝ := ![3, 1, 2]
    bestArm hK d = 1 ∧
      secondBestArm hK d = 2 ∧
      empiricalArmRank d 1 = 0 ∧
      empiricalArmRank d 2 = 1 ∧
      empiricalArmRank d 0 = 2 := by
  intro hK d
  have hbest : bestArm hK d = 1 := by
    rw [bestArm_eq_iff]
    refine ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩
    · fin_cases i <;> norm_num [d]
    · fin_cases k
      · have h := hk 1
        norm_num [d] at h
      · exact le_rfl
      · exact by decide
  have hsecond : secondBestArm hK d = 2 := by
    have hle : secondBestArm hK d ≤ 2 := by
      refine secondBestArm_le hK (by decide) d (by rw [hbest]; decide) fun i hi ↦ ?_
      fin_cases i
      · norm_num [d]
      · exact False.elim (hi (by rw [hbest]; rfl))
      · exact le_rfl
    have hne1 : secondBestArm hK d ≠ 1 := hbest ▸ secondBestArm_ne_bestArm hK (by decide) d
    have hne0 : secondBestArm hK d ≠ 0 := by
      intro h0
      have hspec := secondBestArm_spec hK (by decide) d (i := 2) (by rw [hbest]; decide)
      rw [h0] at hspec
      norm_num [d] at hspec
    have hval : (secondBestArm hK d : ℕ) = 2 := by
      have hlt : (secondBestArm hK d : ℕ) < 3 := (secondBestArm hK d).isLt
      have hne0' : (secondBestArm hK d : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have hne1' : (secondBestArm hK d : ℕ) ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      omega
    exact Fin.ext hval
  have hr1 : empiricalArmRank d 1 = 0 := hbest ▸ empiricalArmRank_bestArm hK d
  have hr2 : empiricalArmRank d 2 = 1 := hsecond ▸ empiricalArmRank_secondBestArm (by decide) d
  have hr0 : empiricalArmRank d 0 = 2 := by
    have hlt : empiricalArmRank d 0 < 3 := empiricalArmRank_lt d 0
    have hne1 : empiricalArmRank d 0 ≠ empiricalArmRank d 1 :=
      fun heq ↦ absurd (empiricalArmRank_injective d heq) (by decide)
    have hne2 : empiricalArmRank d 0 ≠ empiricalArmRank d 2 :=
      fun heq ↦ absurd (empiricalArmRank_injective d heq) (by decide)
    omega
  exact ⟨hbest, hsecond, hr1, hr2, hr0⟩

end Benchmarks

end PaperLib.ProbabilityTheory
