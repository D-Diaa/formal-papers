module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Cesàro Series Means, Hardy–Landau Tauberian Theorems, and Frobenius's Theorem

Given a series $\sum_{k=0}^{\infty} a_k$ in a real seminormed vector space $E$ with $N$-term
partial sums $S_N = \sum_{k=0}^{N-1} a_k$, the order-one Cesàro series mean $\sigma_N(a)$ averages
the inclusive partial sums $\sum_{k=0}^{m} a_k$ over $0 \le m < N$. Because `HasSum` over `ℕ` in
Mathlib expresses unconditional summability, ordinary series convergence is formulated directly via
partial sums `Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L)`, and infinite power
series `∑'` are paired with explicit summability lemmas on `(-1, 1)`.

This file develops the algebraic API for `Filter.cesaroSeriesMean`, the Kronecker–Cesàro defect
identity and $o(1/n)$ convergence equivalence, Hardy's vector-valued $O(1/n)$ and Landau's
one-sided real $O(1/n)$ Cesàro Tauberian theorems via forward and backward block averages, and
Abelian power-series continuity culminating in Frobenius's theorem in complete real seminormed
spaces.

## Main declarations

* `Filter.cesaroSeriesMean`: order-one Cesàro series mean
  `N⁻¹ • ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), a k`, with `_def` and `@[simp, grind =]`
  evaluation and linearity lemmas (`_zero`, `_one`, `_const_zero`, `_add`, `_smul`, `_neg`, `_sub`).
* `Filter.sum_range_sum_range_succ`, `Filter.sum_range_sub_cesaroSeriesMean`: double-sum linear
  multiplicity identity and Kronecker–Cesàro defect formula
  `(∑ k ∈ Finset.range N, a k) - cesaroSeriesMean a N = N⁻¹ • ∑ k ∈ Finset.range N, (k : ℝ) • a k`.
* `Filter.tendsto_inv_smul_sum_range`,
  `Filter.tendsto_sum_range_iff_tendsto_cesaroSeriesMean_and_zero`,
  `Filter.tendsto_sum_range_iff_tendsto_cesaroSeriesMean_of_tendsto_nsmul_zero`: Cesàro regularity
  in real seminormed spaces, Kronecker–Cesàro convergence criterion, and $o(1/n)$ Cesàro
  equivalence.
* `Filter.tendsto_sum_range_of_tendsto_cesaroSeriesMean_of_neg_div_le`,
  `Filter.tendsto_sum_range_of_tendsto_cesaroSeriesMean_of_norm_le_div`: Landau's one-sided real
  $O(1/n)$ and Hardy's vector-valued $O(1/n)$ Cesàro Tauberian theorems.
* `Filter.hasSum_pow_smul_of_sum_range_succ`,
  `Filter.summable_norm_pow_smul_of_tendsto_cesaro`,
  `Filter.tendsto_one_sub_smul_tsum_pow_of_tendsto_cesaro`,
  `Filter.summable_norm_pow_smul_of_tendsto_cesaroSeriesMean`,
  `Filter.tendsto_tsum_pow_of_tendsto_cesaroSeriesMean`: Abel summation-by-parts identity for power
  series, absolute summability on `(-1, 1)`, Abelian power-series limit theorem for Cesàro averages,
  and Frobenius's Cesàro-to-Abel theorem in complete real seminormed spaces.
-/

public section

open scoped Topology

namespace Filter

/-! ### Cesàro series means and the Kronecker–Cesàro defect identity -/

section AddCommMonoid

variable {E : Type*} [AddCommMonoid E]

/-- Reindexing the sum of inclusive partial sums yields linear multiplicity weights `N - k`. -/
theorem sum_range_sum_range_succ (a : ℕ → E) (N : ℕ) :
    ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), a k =
      ∑ k ∈ Finset.range N, (N - k) • a k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_range_succ (fun k ↦ (N + 1 - k) • a k) N]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < N := Finset.mem_range.1 hk
      rw [show N + 1 - k = (N - k) + 1 by omega, succ_nsmul]
    · simp

variable [Module ℝ E]

/-- For a sequence `a : ℕ → E` in a real module `E`, the order-one Cesàro series mean is
`cesaroSeriesMean a N = N⁻¹ • ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), a k`, equal to
`0` at `N = 0`. -/
noncomputable def cesaroSeriesMean (a : ℕ → E) (N : ℕ) : E :=
  (N : ℝ)⁻¹ • ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), a k

/-- Definitional expansion of `Filter.cesaroSeriesMean`. -/
theorem cesaroSeriesMean_def (a : ℕ → E) (N : ℕ) :
    cesaroSeriesMean a N =
      (N : ℝ)⁻¹ • ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), a k := by rfl

/-- At `N = 0`, the Cesàro series mean vanishes. -/
@[simp, grind =]
theorem cesaroSeriesMean_zero (a : ℕ → E) : cesaroSeriesMean a 0 = 0 := by simp [cesaroSeriesMean]

/-- At `N = 1`, the Cesàro series mean equals the initial term `a 0`. -/
@[simp, grind =]
theorem cesaroSeriesMean_one (a : ℕ → E) : cesaroSeriesMean a 1 = a 0 := by simp [cesaroSeriesMean]

/-- The Cesàro series mean of the identically zero sequence vanishes. -/
@[simp, grind =]
theorem cesaroSeriesMean_const_zero (N : ℕ) : cesaroSeriesMean (0 : ℕ → E) N = 0 := by
  simp [cesaroSeriesMean]

/-- `Filter.cesaroSeriesMean` distributes over sequence addition. -/
@[simp, grind =]
theorem cesaroSeriesMean_add (a b : ℕ → E) (N : ℕ) :
    cesaroSeriesMean (a + b) N = cesaroSeriesMean a N + cesaroSeriesMean b N := by
  simp only [cesaroSeriesMean, Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- `Filter.cesaroSeriesMean` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem cesaroSeriesMean_smul (c : ℝ) (a : ℕ → E) (N : ℕ) :
    cesaroSeriesMean (c • a) N = c • cesaroSeriesMean a N := by
  rw [cesaroSeriesMean_def, cesaroSeriesMean_def, smul_comm]
  congr 1; simp only [Pi.smul_apply, Finset.smul_sum]

end AddCommMonoid

section AddCommGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `Filter.cesaroSeriesMean` commutes with sequence negation. -/
@[simp, grind =]
theorem cesaroSeriesMean_neg (a : ℕ → E) (N : ℕ) :
    cesaroSeriesMean (-a) N = -cesaroSeriesMean a N := by
  simp only [cesaroSeriesMean, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

/-- `Filter.cesaroSeriesMean` distributes over sequence subtraction. -/
@[simp, grind =]
theorem cesaroSeriesMean_sub (a b : ℕ → E) (N : ℕ) :
    cesaroSeriesMean (a - b) N = cesaroSeriesMean a N - cesaroSeriesMean b N := by
  simp only [cesaroSeriesMean, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- **Kronecker–Cesàro defect identity.** The difference between the `N`-term partial sum of `a`
and its Cesàro series mean equals `N⁻¹ • ∑ k ∈ Finset.range N, (k : ℝ) • a k` for every `N : ℕ`. -/
theorem sum_range_sub_cesaroSeriesMean (a : ℕ → E) (N : ℕ) :
    (∑ k ∈ Finset.range N, a k) - cesaroSeriesMean a N =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (k : ℝ) • a k := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [cesaroSeriesMean_def, sum_range_sum_range_succ]
  have hlin : ∑ k ∈ Finset.range N, (N - k) • a k =
      (N : ℝ) • (∑ k ∈ Finset.range N, a k) - ∑ k ∈ Finset.range N, (k : ℝ) • a k := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (Finset.mem_range.1 hk).le, sub_smul]
  rw [hlin, smul_sub, smul_smul, inv_mul_cancel₀ hN', one_smul, sub_sub_cancel]

private lemma cast_smul_cesaroSeriesMean (a : ℕ → E) (n : ℕ) :
    (n : ℝ) • cesaroSeriesMean a n = ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), a k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [cesaroSeriesMean_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

private lemma blockAvg_sum_range_eq (a : ℕ → E) (M : ℕ) {K : ℕ} (hK : K ≠ 0) :
    (K : ℝ)⁻¹ • ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (M + 1 + j), a k =
      cesaroSeriesMean a (M + K) +
        ((M : ℝ) / (K : ℝ)) • (cesaroSeriesMean a (M + K) - cesaroSeriesMean a M) := by
  have hsum : ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (M + 1 + j), a k =
      ((M + K : ℕ) : ℝ) • cesaroSeriesMean a (M + K) - (M : ℝ) • cesaroSeriesMean a M := by
    rw [cast_smul_cesaroSeriesMean, cast_smul_cesaroSeriesMean,
      Finset.sum_range_add (fun m ↦ ∑ k ∈ Finset.range (m + 1), a k) M K, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_right_comm M j 1]
  rw [hsum, Nat.cast_add, add_smul, add_comm ((M : ℝ) • cesaroSeriesMean a (M + K)),
    add_sub_assoc, ← smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hK),
    one_smul, smul_smul, div_eq_inv_mul]

end AddCommGroup

section SeminormedGroupOnly

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma norm_tsum_sub_eq_zero_of_hasSum {f : ℕ → E} {a : E} (h : HasSum f a) :
    ‖(∑' n, f n) - a‖ = 0 :=
  le_antisymm
    (by simpa using (h.summable.hasSum.sub h).norm_le_of_bounded hasSum_zero (by simp))
    (norm_nonneg _)

end SeminormedGroupOnly

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_inv_smul_sum_range_zero {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hu (ε / 2) (half_pos hε))
  set M : ℝ := ∑ k ∈ Finset.range K, ‖u k‖
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * M) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_nhds_zero_nat.mul_const M; rwa [zero_mul] at h
  filter_upwards [eventually_ge_atTop (max K 1),
    hlim.eventually (gt_mem_nhds (half_pos hε))] with N hN hNM
  have hKN : K ≤ N := (le_max_left K 1).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 ((le_max_right K 1).trans hN)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hNpos.le),
    ← Finset.sum_range_add_sum_Ico u hKN]
  have htail : ‖∑ k ∈ Finset.Ico K N, u k‖ ≤ (N : ℝ) * (ε / 2) := by
    calc ‖∑ k ∈ Finset.Ico K N, u k‖
        ≤ ∑ k ∈ Finset.Ico K N, ‖u k‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Ico K N, (ε / 2) := Finset.sum_le_sum fun k hk ↦ by
          simpa only [dist_zero_right] using (hK k (Finset.mem_Ico.1 hk).1).le
      _ = ((N - K : ℕ) : ℝ) * (ε / 2) := by simp
      _ ≤ (N : ℝ) * (ε / 2) := by gcongr; exact_mod_cast Nat.sub_le N K
  calc (N : ℝ)⁻¹ * ‖(∑ k ∈ Finset.range K, u k) + ∑ k ∈ Finset.Ico K N, u k‖
      ≤ (N : ℝ)⁻¹ * (M + (N : ℝ) * (ε / 2)) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) htail)
    _ = (N : ℝ)⁻¹ * M + ((N : ℝ)⁻¹ * (N : ℝ)) * (ε / 2) := by ring
    _ = (N : ℝ)⁻¹ * M + ε / 2 := by rw [inv_mul_cancel₀ hNpos.ne', one_mul]
    _ < ε := by linarith

/-- **Cesàro regularity in real seminormed spaces.** If `u : ℕ → E` converges to `L` in a real
seminormed space, then its arithmetic means `N⁻¹ • ∑ k ∈ Finset.range N, u k` converge to `L`. -/
theorem tendsto_inv_smul_sum_range {u : ℕ → E} {L : E} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u k) atTop (𝓝 L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine (tendsto_inv_smul_sum_range_zero (tendsto_sub_nhds_zero_iff.2 hu)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)),
    one_smul]

/-- **Kronecker–Cesàro convergence equivalence.** The partial sums of `a : ℕ → E` in a real
seminormed space converge to `L` if and only if the Cesàro series means converge to `L` and the
Kronecker defect `N⁻¹ • ∑ k ∈ Finset.range N, (k : ℝ) • a k` converges to `0`. -/
theorem tendsto_sum_range_iff_tendsto_cesaroSeriesMean_and_zero {a : ℕ → E} {L : E} :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) ↔
      Tendsto (cesaroSeriesMean a) atTop (𝓝 L) ∧
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (k : ℝ) • a k) atTop (𝓝 0) := by
  constructor
  · intro hS
    have hσ : Tendsto (cesaroSeriesMean a) atTop (𝓝 L) :=
      tendsto_inv_smul_sum_range (hS.comp (tendsto_add_atTop_nat 1))
    have hsub := hS.sub hσ; rw [sub_self] at hsub
    exact ⟨hσ, hsub.congr (fun N ↦ sum_range_sub_cesaroSeriesMean a N)⟩
  · rintro ⟨hσ, hd⟩
    have hadd := hσ.add hd; rw [add_zero] at hadd
    exact hadd.congr fun N ↦ by rw [← sum_range_sub_cesaroSeriesMean, add_sub_cancel]

/-- **$o(1/n)$ Cesàro Tauberian equivalence.** If `(k : ℝ) • a k` tends to `0` in a real seminormed
space, then the partial sums of `a` converge to `L` if and only if its Cesàro series means converge
to `L`. -/
theorem tendsto_sum_range_iff_tendsto_cesaroSeriesMean_of_tendsto_nsmul_zero {a : ℕ → E} {L : E}
    (ha : Tendsto (fun k : ℕ ↦ (k : ℝ) • a k) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) ↔
      Tendsto (cesaroSeriesMean a) atTop (𝓝 L) := by
  rw [tendsto_sum_range_iff_tendsto_cesaroSeriesMean_and_zero]
  exact and_iff_left (tendsto_inv_smul_sum_range ha)

/-! ### Hardy–Landau $O(1/n)$ Cesàro Tauberian theorems -/

private lemma tendsto_blockAvg_of_tendsto_cesaroSeriesMean {a : ℕ → E} {L : E}
    (hσ : Tendsto (cesaroSeriesMean a) atTop (𝓝 L)) {M K : ℕ → ℕ} {B : ℝ}
    (hM : Tendsto M atTop atTop) (hK : ∀ᶠ N in atTop, K N ≠ 0)
    (hMK : ∀ᶠ N in atTop, (M N : ℝ) / (K N : ℝ) ≤ B) :
    Tendsto (fun N ↦ (K N : ℝ)⁻¹ • ∑ j ∈ Finset.range (K N),
      ∑ k ∈ Finset.range (M N + 1 + j), a k) atTop (𝓝 L) := by
  have hσMK : Tendsto (fun N ↦ cesaroSeriesMean a (M N + K N)) atTop (𝓝 L) :=
    hσ.comp (tendsto_atTop_mono (fun N ↦ Nat.le_add_right (M N) (K N)) hM)
  have hσM : Tendsto (fun N ↦ cesaroSeriesMean a (M N)) atTop (𝓝 L) := hσ.comp hM
  have hdiff : Tendsto (fun N ↦ cesaroSeriesMean a (M N + K N) - cesaroSeriesMean a (M N))
      atTop (𝓝 0) := by have h := hσMK.sub hσM; rwa [sub_self] at h
  have hrem : Tendsto (fun N ↦ ((M N : ℝ) / (K N : ℝ)) •
      (cesaroSeriesMean a (M N + K N) - cesaroSeriesMean a (M N))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set B' : ℝ := max B 0 + 1
    have hB' : 0 < B' := by positivity
    filter_upwards [hMK, (Metric.tendsto_nhds.1 hdiff) (ε / B') (div_pos hε hB')] with N hle hlt
    rw [dist_zero_right] at hlt ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ((M N : ℝ) / (K N : ℝ)) * ‖cesaroSeriesMean a (M N + K N) - cesaroSeriesMean a (M N)‖
        ≤ B' * ‖cesaroSeriesMean a (M N + K N) - cesaroSeriesMean a (M N)‖ := by
          gcongr; exact hle.trans ((le_max_left B 0).trans (by linarith))
      _ < B' * (ε / B') := mul_lt_mul_of_pos_left hlt hB'
      _ = ε := mul_div_cancel₀ ε hB'.ne'
  have htot := hσMK.add hrem; rw [add_zero] at htot
  exact htot.congr' (hK.mono fun N hKN ↦ (blockAvg_sum_range_eq a (M N) hKN).symm)

private lemma nat_div_floor_succ_le_inv {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    (N : ℝ) / ((⌊θ * (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ θ⁻¹ := by
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hθ]
  have hlt : θ * (N : ℝ) < ((⌊θ * (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one (θ * (N : ℝ))
  linarith

private lemma floor_succ_le_two_mul {θ : ℝ} (hθ : 0 < θ) {N : ℕ} (hN : ⌈θ⁻¹⌉₊ + 1 ≤ N) :
    ((⌊θ * (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * θ * (N : ℝ) := by
  have h1 : θ⁻¹ ≤ (N : ℝ) :=
    (Nat.le_ceil θ⁻¹).trans (by exact_mod_cast (Nat.le_succ ⌈θ⁻¹⌉₊).trans hN)
  have hθN : 1 ≤ θ * (N : ℝ) := (inv_le_iff_one_le_mul₀' hθ).1 h1
  have hfl : (⌊θ * (N : ℝ)⌋₊ : ℝ) ≤ θ * (N : ℝ) := Nat.floor_le (by positivity)
  push_cast; linarith

/-- **Hardy's vector-valued $O(1/n)$ Cesàro Tauberian theorem.** In a real seminormed space `E`, if
the Cesàro series means of `a : ℕ → E` converge to `L` and `‖a n‖ ≤ C / (n + 1)` for all `n : ℕ`,
then the partial sums `∑ k ∈ Finset.range N, a k` converge to `L`. -/
theorem tendsto_sum_range_of_tendsto_cesaroSeriesMean_of_norm_le_div {a : ℕ → E} {L : E}
    (hσ : Tendsto (cesaroSeriesMean a) atTop (𝓝 L))
    (ha : ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C / (n + 1 : ℝ)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := ha
  set C' : ℝ := max C 0
  have hC' (n : ℕ) : ‖a n‖ ≤ C' / (n + 1 : ℝ) :=
    (hC n).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
  rw [Metric.tendsto_nhds]; intro ε hε
  set θ : ℝ := min (1 / 4) (ε / (8 * (C' + 1)))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hC'θ : 2 * C' * θ < ε / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 2 * C')).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [le_max_right C 0])
  have hA := tendsto_blockAvg_of_tendsto_cesaroSeriesMean hσ (M := fun N ↦ N)
    (K := fun N ↦ ⌊θ * (N : ℝ)⌋₊ + 1) tendsto_id
    (Eventually.of_forall fun _ ↦ Nat.succ_ne_zero _)
    (Eventually.of_forall (nat_div_floor_succ_le_inv hθ))
  filter_upwards [eventually_ge_atTop (⌈θ⁻¹⌉₊ + 1),
    (Metric.tendsto_nhds.1 hA) (ε / 2) (half_pos hε)] with N hN hAN
  rw [dist_eq_norm] at hAN ⊢
  set kN : ℕ := ⌊θ * (N : ℝ)⌋₊ + 1
  change ‖(kN : ℝ)⁻¹ • (∑ j ∈ Finset.range kN, ∑ k ∈ Finset.range (N + 1 + j), a k) - L‖ <
    ε / 2 at hAN
  have hKN_le : (kN : ℝ) ≤ 2 * θ * (N : ℝ) := floor_succ_le_two_mul hθ hN
  have hKpos : (0 : ℝ) < kN := by positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hdiff : ‖(kN : ℝ)⁻¹ • (∑ j ∈ Finset.range kN, ∑ k ∈ Finset.range (N + 1 + j), a k) -
      ∑ k ∈ Finset.range N, a k‖ ≤ 2 * C' * θ := by
    have hrew : (kN : ℝ)⁻¹ • (∑ j ∈ Finset.range kN, ∑ k ∈ Finset.range (N + 1 + j), a k) -
        ∑ k ∈ Finset.range N, a k =
        (kN : ℝ)⁻¹ • ∑ j ∈ Finset.range kN, ∑ i ∈ Finset.Ico N (N + 1 + j), a i := by
      have hconst : ∑ k ∈ Finset.range N, a k =
          (kN : ℝ)⁻¹ • ∑ _ ∈ Finset.range kN, ∑ k ∈ Finset.range N, a k := by
        simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hKpos.ne', one_smul]
      conv_lhs => rhs; rw [hconst]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((kN : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_range_add_sum_Ico a (by omega : N ≤ N + 1 + j), add_sub_cancel_left])
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hKpos.le)]
    have hsum_le : ‖∑ j ∈ Finset.range kN, ∑ i ∈ Finset.Ico N (N + 1 + j), a i‖ ≤
        (kN : ℝ) * ((kN : ℝ) * (C' / (N + 1 : ℝ))) := by
      calc ‖∑ j ∈ Finset.range kN, ∑ i ∈ Finset.Ico N (N + 1 + j), a i‖
          ≤ ∑ j ∈ Finset.range kN, ‖∑ i ∈ Finset.Ico N (N + 1 + j), a i‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range kN, (kN : ℝ) * (C' / (N + 1 : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hjlt : j < kN := Finset.mem_range.1 hj
              calc ‖∑ i ∈ Finset.Ico N (N + 1 + j), a i‖
                  ≤ ∑ i ∈ Finset.Ico N (N + 1 + j), ‖a i‖ := norm_sum_le _ _
                _ ≤ ∑ _ ∈ Finset.Ico N (N + 1 + j), C' / (N + 1 : ℝ) :=
                    Finset.sum_le_sum fun i hi ↦ (hC' i).trans
                      (by gcongr; exact_mod_cast (Finset.mem_Ico.1 hi).1)
                _ = ((N + 1 + j - N : ℕ) : ℝ) * (C' / (N + 1 : ℝ)) := by simp
                _ ≤ (kN : ℝ) * (C' / (N + 1 : ℝ)) := by
                    have : (0 : ℝ) ≤ C' := le_max_right C 0
                    gcongr; exact_mod_cast (by omega : N + 1 + j - N ≤ kN)
        _ = (kN : ℝ) * ((kN : ℝ) * (C' / (N + 1 : ℝ))) := by simp
    calc (kN : ℝ)⁻¹ * ‖∑ j ∈ Finset.range kN, ∑ i ∈ Finset.Ico N (N + 1 + j), a i‖
        ≤ (kN : ℝ)⁻¹ * ((kN : ℝ) * ((kN : ℝ) * (C' / (N + 1 : ℝ)))) := by gcongr
      _ = C' * ((kN : ℝ) / (N + 1 : ℝ)) := by field_simp [hKpos.ne']
      _ ≤ C' * ((2 * θ * (N : ℝ)) / (N : ℝ)) := by
          have : (0 : ℝ) ≤ C' := le_max_right C 0
          gcongr; linarith
      _ = 2 * C' * θ := by field_simp [hNpos.ne']
  have htri := norm_sub_le_norm_sub_add_norm_sub (∑ k ∈ Finset.range N, a k)
    ((kN : ℝ)⁻¹ • ∑ j ∈ Finset.range kN, ∑ k ∈ Finset.range (N + 1 + j), a k) L
  rw [norm_sub_rev (∑ k ∈ Finset.range N, a k)
    ((kN : ℝ)⁻¹ • ∑ j ∈ Finset.range kN, ∑ k ∈ Finset.range (N + 1 + j), a k)] at htri
  linarith

private lemma eventually_lt_sum_range_of_neg_div_le {a : ℕ → ℝ} {L C' : ℝ} (hC'0 : 0 ≤ C')
    (hσ : Tendsto (cesaroSeriesMean a) atTop (𝓝 L))
    (hC' : ∀ n : ℕ, -(C' / (n + 1 : ℝ)) ≤ a n) {c : ℝ} (hc : c < L) :
    ∀ᶠ N in atTop, c < ∑ k ∈ Finset.range N, a k := by
  set η : ℝ := L - c
  have hη : 0 < η := sub_pos.2 hc
  set θ : ℝ := min (1 / 8) (η / (16 * (C' + 1)))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hθ8 : θ ≤ 1 / 8 := min_le_left _ _
  have hC'θ : 4 * C' * θ < η / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 4 * C')).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)
  let K : ℕ → ℕ := fun N ↦ ⌊θ * (N : ℝ)⌋₊ + 1
  let M : ℕ → ℕ := fun N ↦ N - K N
  have hK_half (N : ℕ) (hN8 : 8 ≤ N) : 2 * K N ≤ N := by
    have hfl : (⌊θ * (N : ℝ)⌋₊ : ℝ) ≤ θ * (N : ℝ) := Nat.floor_le (by positivity)
    have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
    exact_mod_cast (show (2 * K N : ℝ) ≤ N by simp only [K, Nat.cast_add, Nat.cast_one]; nlinarith)
  have hM_top : Tendsto M atTop atTop := tendsto_atTop_atTop.2 fun m ↦
    ⟨max 8 (2 * m), fun N hN ↦ by
      have := hK_half N ((le_max_left 8 (2 * m)).trans hN)
      have := (le_max_right 8 (2 * m)).trans hN
      dsimp only [M]; omega⟩
  have hMK : ∀ᶠ N : ℕ in atTop, (M N : ℝ) / (K N : ℝ) ≤ θ⁻¹ := Eventually.of_forall fun N ↦
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N (K N)) (by positivity)).trans
      (nat_div_floor_succ_le_inv hθ N)
  have hA := tendsto_blockAvg_of_tendsto_cesaroSeriesMean hσ hM_top
    (Eventually.of_forall fun _ ↦ Nat.succ_ne_zero _) hMK
  filter_upwards [eventually_ge_atTop (max 8 (⌈θ⁻¹⌉₊ + 1)),
    hA.eventually (lt_mem_nhds (by linarith : L - η / 2 < L))] with N hN hAN
  have h2K : 2 * K N ≤ N := hK_half N ((le_max_left _ _).trans hN)
  have hKN_le : (K N : ℝ) ≤ 2 * θ * (N : ℝ) :=
    floor_succ_le_two_mul hθ ((le_max_right _ _).trans hN)
  have hKpos : (0 : ℝ) < K N := by positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hlow_j (j : ℕ) (hj : j ∈ Finset.range (K N)) :
      (∑ k ∈ Finset.range (M N + 1 + j), a k) - 2 * C' * (K N : ℝ) / (N : ℝ) ≤
        ∑ k ∈ Finset.range N, a k := by
    have hjlt : j < K N := Finset.mem_range.1 hj
    rw [← Finset.sum_range_add_sum_Ico a (by dsimp only [M]; omega : M N + 1 + j ≤ N)]
    have hico : -(2 * C' * (K N : ℝ) / (N : ℝ)) ≤ ∑ i ∈ Finset.Ico (M N + 1 + j) N, a i := by
      calc -(2 * C' * (K N : ℝ) / (N : ℝ))
          = (K N : ℝ) * (-(2 * C' / (N : ℝ))) := by ring
        _ ≤ ((N - (M N + 1 + j) : ℕ) : ℝ) * (-(2 * C' / (N : ℝ))) := by
            have hcard : ((N - (M N + 1 + j) : ℕ) : ℝ) ≤ K N := by
              exact_mod_cast (by dsimp only [M]; omega : N - (M N + 1 + j) ≤ K N)
            nlinarith [div_nonneg (mul_nonneg zero_le_two hC'0) hNpos.le]
        _ = ∑ _ ∈ Finset.Ico (M N + 1 + j) N, -(2 * C' / (N : ℝ)) := by simp
        _ ≤ ∑ i ∈ Finset.Ico (M N + 1 + j) N, a i := Finset.sum_le_sum fun i hi ↦ by
            have hiM := (Finset.mem_Ico.1 hi).1
            have hNi : (N : ℝ) ≤ 2 * ((i : ℝ) + 1) := by
              exact_mod_cast (by dsimp only [M] at hiM ⊢; omega : N ≤ 2 * (i + 1))
            have hdiv : C' / ((i : ℝ) + 1) ≤ 2 * C' / (N : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith
            linarith [hC' i]
    linarith
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlow_j) (inv_nonneg.2 hKpos.le)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hKpos.ne'] at hsum
  have herr : 2 * C' * (K N : ℝ) / (N : ℝ) ≤ 4 * C' * θ := by rw [div_le_iff₀ hNpos]; nlinarith
  simp only [smul_eq_mul] at hAN
  linarith

private lemma eventually_sum_range_lt_of_neg_div_le {a : ℕ → ℝ} {L C' : ℝ} (hC'0 : 0 ≤ C')
    (hσ : Tendsto (cesaroSeriesMean a) atTop (𝓝 L))
    (hC' : ∀ n : ℕ, -(C' / (n + 1 : ℝ)) ≤ a n) {b : ℝ} (hb : L < b) :
    ∀ᶠ N in atTop, ∑ k ∈ Finset.range N, a k < b := by
  set η : ℝ := b - L
  have hη : 0 < η := sub_pos.2 hb
  set θ : ℝ := min (1 / 8) (η / (8 * (C' + 1)))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hC'θ : 2 * C' * θ < η / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 2 * C')).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)
  let K : ℕ → ℕ := fun N ↦ ⌊θ * (N : ℝ)⌋₊ + 1
  have hA := tendsto_blockAvg_of_tendsto_cesaroSeriesMean hσ (M := fun N ↦ N) tendsto_id
    (Eventually.of_forall fun _ ↦ Nat.succ_ne_zero _)
    (Eventually.of_forall (nat_div_floor_succ_le_inv hθ))
  filter_upwards [eventually_ge_atTop (⌈θ⁻¹⌉₊ + 1),
    hA.eventually (gt_mem_nhds (by linarith : L < L + η / 2))] with N hN hAN
  have hKN_le : (K N : ℝ) ≤ 2 * θ * (N : ℝ) := floor_succ_le_two_mul hθ hN
  have hKpos : (0 : ℝ) < K N := by positivity
  have hup_j (j : ℕ) (hj : j ∈ Finset.range (K N)) :
      ∑ k ∈ Finset.range N, a k ≤
        (∑ k ∈ Finset.range (N + 1 + j), a k) + C' * (K N : ℝ) / (N + 1 : ℝ) := by
    have hjlt : j < K N := Finset.mem_range.1 hj
    rw [← Finset.sum_range_add_sum_Ico a (by omega : N ≤ N + 1 + j)]
    have hico : -(C' * (K N : ℝ) / (N + 1 : ℝ)) ≤ ∑ i ∈ Finset.Ico N (N + 1 + j), a i := by
      calc -(C' * (K N : ℝ) / (N + 1 : ℝ))
          = (K N : ℝ) * (-(C' / (N + 1 : ℝ))) := by ring
        _ ≤ ((N + 1 + j - N : ℕ) : ℝ) * (-(C' / (N + 1 : ℝ))) := by
            have hcard : ((N + 1 + j - N : ℕ) : ℝ) ≤ K N := by
              exact_mod_cast (by omega : N + 1 + j - N ≤ K N)
            nlinarith [div_nonneg hC'0 (by positivity : (0 : ℝ) ≤ N + 1)]
        _ = ∑ _ ∈ Finset.Ico N (N + 1 + j), -(C' / (N + 1 : ℝ)) := by simp
        _ ≤ ∑ i ∈ Finset.Ico N (N + 1 + j), a i := Finset.sum_le_sum fun i hi ↦ by
            have hdiv : C' / ((i : ℝ) + 1) ≤ C' / (N + 1 : ℝ) := by
              gcongr; exact_mod_cast (Finset.mem_Ico.1 hi).1
            linarith [hC' i]
    linarith
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hup_j) (inv_nonneg.2 hKpos.le)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add,
    inv_mul_cancel_left₀ hKpos.ne'] at hsum
  have herr : C' * (K N : ℝ) / (N + 1 : ℝ) ≤ 2 * C' * θ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  simp only [smul_eq_mul] at hAN
  linarith

/-- **Landau's one-sided real Cesàro Tauberian theorem.** If the Cesàro series means of
`a : ℕ → ℝ` converge to `L` and `-(C / (n + 1)) ≤ a n` for all `n : ℕ`, then the partial sums
`∑ k ∈ Finset.range N, a k` converge to `L`. -/
theorem tendsto_sum_range_of_tendsto_cesaroSeriesMean_of_neg_div_le {a : ℕ → ℝ} {L : ℝ}
    (hσ : Tendsto (cesaroSeriesMean a) atTop (𝓝 L))
    (ha : ∃ C : ℝ, ∀ n : ℕ, -(C / (n + 1 : ℝ)) ≤ a n) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := ha
  have hC' (n : ℕ) : -(max C 0 / (n + 1 : ℝ)) ≤ a n := by
    have := div_le_div_of_nonneg_right (le_max_left C 0) (by positivity : (0 : ℝ) ≤ n + 1)
    linarith [hC n]
  exact tendsto_order.2 ⟨fun _ hc ↦ eventually_lt_sum_range_of_neg_div_le (le_max_right C 0) hσ
    hC' hc, fun _ hb ↦ eventually_sum_range_lt_of_neg_div_le (le_max_right C 0) hσ hC' hb⟩

/-! ### Abelian power-series means and Frobenius's theorem -/

private lemma hasSum_succ_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) ((1 - r) ^ 2)⁻¹ := by
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs]
  have h1m : 1 - r ≠ 0 := sub_ne_zero.2 fun h ↦ lt_irrefl (1 : ℝ) (by rwa [← h, abs_one] at hr)
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hr').add
    (hasSum_geometric_of_norm_lt_one hr') using 1
  · ext n; push_cast; ring
  · field_simp [h1m]; ring

/-- **Abel summation by parts for power series.** In a real seminormed space `E`, if the weighted
inclusive partial-sum series `∑' n, r ^ n • ∑ k ∈ Finset.range (n + 1), f k` is summable, then
`∑' n, r ^ n • f n` has sum `(1 - r) • ∑' n, r ^ n • ∑ k ∈ Finset.range (n + 1), f k`. -/
theorem hasSum_pow_smul_of_sum_range_succ {f : ℕ → E} {r : ℝ}
    (hF : Summable (fun n : ℕ ↦ r ^ n • ∑ k ∈ Finset.range (n + 1), f k)) :
    HasSum (fun n : ℕ ↦ r ^ n • f n)
      ((1 - r) • ∑' n : ℕ, r ^ n • ∑ k ∈ Finset.range (n + 1), f k) := by
  let F : ℕ → E := fun n ↦ ∑ k ∈ Finset.range (n + 1), f k
  have h1 : HasSum (fun n : ℕ ↦ r ^ (n + 1) • F (n + 1)) ((∑' n : ℕ, r ^ n • F n) - F 0) := by
    simpa [F] using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ r ^ n • F n) 1).2 hF.hasSum
  have h2 : HasSum (fun n : ℕ ↦ r ^ (n + 1) • F n) (r • ∑' n : ℕ, r ^ n • F n) := by
    simpa [pow_succ', mul_smul] using HasSum.const_smul r hF.hasSum
  have hfun : (fun n : ℕ ↦ r ^ (n + 1) • F (n + 1) - r ^ (n + 1) • F n) =
      (fun n : ℕ ↦ r ^ (n + 1) • f (n + 1)) := funext fun n ↦ by
    simp only [F, ← smul_sub, Finset.sum_range_succ (f := f) (n + 1), add_sub_cancel_left]
  refine (hasSum_nat_add_iff' (f := fun n : ℕ ↦ r ^ n • f n) 1).1 ?_
  convert (hfun ▸ h1.sub h2) using 1
  simp only [F, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, sub_smul]
  abel

/-- If the Cesàro averages `N⁻¹ • ∑ n ∈ Finset.range N, u n` converge in a real seminormed space,
then `∑' n, ‖r ^ n • u n‖` is summable for every `r ∈ (-1, 1)`. -/
theorem summable_norm_pow_smul_of_tendsto_cesaro {u : ℕ → E} {L : E}
    (hu : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, u n) atTop (𝓝 L))
    {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ ‖r ^ n • u n‖) := by
  obtain ⟨B, hB⟩ :=
    (Metric.isBounded_range_of_tendsto _ (hu.comp (tendsto_add_atTop_nat 1))).exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have hU (n : ℕ) : ‖∑ k ∈ Finset.range (n + 1), u k‖ ≤ B * (n + 1 : ℝ) := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : ∑ k ∈ Finset.range (n + 1), u k =
        ((n + 1 : ℕ) : ℝ) • (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), u k) := by
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hB _ ⟨n, rfl⟩) (by positivity)).trans_eq (by push_cast; ring)
  have hu_le (n : ℕ) : ‖u n‖ ≤ 2 * B * (n + 1 : ℝ) := by
    cases n with
    | zero =>
      have h0 := hU 0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_one] at h0 ⊢
      linarith
    | succ m =>
      have heq : u (m + 1) =
          (∑ k ∈ Finset.range (m + 2), u k) - ∑ k ∈ Finset.range (m + 1), u k := by
        rw [Finset.sum_range_succ (f := u) (m + 1), add_sub_cancel_left]
      have h1 := hU (m + 1); have h2 := hU m
      have htri := norm_sub_le (∑ k ∈ Finset.range (m + 2), u k) (∑ k ∈ Finset.range (m + 1), u k)
      rw [heq]; push_cast at h1 ⊢; linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hasSum_succ_mul_pow (by rwa [abs_abs])).summable.mul_left (2 * B))
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact (mul_le_mul_of_nonneg_left (hu_le n) (pow_nonneg (abs_nonneg r) n)).trans_eq
    (by push_cast; ring)

/-- **Abelian theorem for Cesàro averages.** In a complete real seminormed space `E`, if the Cesàro
averages `N⁻¹ • ∑ n ∈ Finset.range N, u n` converge to `L`, then `(1 - r) • ∑' n, r ^ n • u n`
converges to `L` as `r → 1⁻`. -/
theorem tendsto_one_sub_smul_tsum_pow_of_tendsto_cesaro [CompleteSpace E] {u : ℕ → E} {L : E}
    (hu : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, u n) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ (1 - r) • ∑' n : ℕ, r ^ n • u n) (𝓝[<] 1) (𝓝 L) := by
  let μ : ℕ → E := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), u k
  let U : ℕ → E := fun n ↦ ∑ k ∈ Finset.range (n + 1), u k
  have hμ : Tendsto μ atTop (𝓝 L) := hu.comp (tendsto_add_atTop_nat 1)
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hμ).exists_norm_le
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hμ) (ε / 2) (half_pos hε))
  set C : ℝ := ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖μ n - L‖
  have hClim : Tendsto (fun r : ℝ ↦ (1 - r) ^ 2 * C) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ (1 - r) ^ 2 * C) := by fun_prop
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    hClim.eventually (gt_mem_nhds (half_pos hε))] with r hr hrC
  rw [dist_eq_norm]
  have hr0 : 0 ≤ r := hr.1.le
  have hr_abs : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
  have h1mr : 0 < 1 - r := sub_pos.2 hr.2
  have hU_eq (n : ℕ) : U n = ((n + 1 : ℕ) : ℝ) • μ n := by
    simp only [U, μ, smul_smul, mul_inv_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), one_smul]
  have hsum_U : Summable (fun n : ℕ ↦ r ^ n • U n) := by
    refine Summable.of_norm_bounded ((hasSum_succ_mul_pow hr_abs).summable.mul_left B) fun n ↦ ?_
    rw [hU_eq n, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr0 n), abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _ ⟨n, rfl⟩) (by positivity))
      (pow_nonneg hr0 n)).trans_eq (by ring)
  have hzero : ‖(1 - r) • (∑' n : ℕ, r ^ n • u n) -
      (1 - r) ^ 2 • ∑' n : ℕ, r ^ n • U n‖ = 0 := by
    rw [sq, ← smul_smul, ← smul_sub, norm_smul,
      norm_tsum_sub_eq_zero_of_hasSum (hasSum_pow_smul_of_sum_range_succ hsum_U), mul_zero]
  have herr_sum : HasSum
      (fun n : ℕ ↦ ((1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n)) • (μ n - L))
      ((1 - r) ^ 2 • (∑' n : ℕ, r ^ n • U n) - L) := by
    have hU_sum : HasSum (fun n : ℕ ↦ ((1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n)) • μ n)
        ((1 - r) ^ 2 • ∑' n : ℕ, r ^ n • U n) := by
      have hfun : (fun n : ℕ ↦ (1 - r) ^ 2 • (r ^ n • U n)) =
          (fun n : ℕ ↦ ((1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n)) • μ n) :=
        funext fun n ↦ by rw [hU_eq n, smul_smul, smul_smul]; congr 1; ring
      exact hfun ▸ HasSum.const_smul ((1 - r) ^ 2) hsum_U.hasSum
    have hL_sum : HasSum (fun n : ℕ ↦ ((1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n)) • L) L := by
      convert HasSum.smul_const ((hasSum_succ_mul_pow hr_abs).mul_left ((1 - r) ^ 2)) L using 1
      rw [mul_inv_cancel₀ (pow_ne_zero 2 h1mr.ne'), one_smul]
    convert hU_sum.sub hL_sum using 1; ext n; exact smul_sub _ (μ n) L
  have hreal_summ : Summable
      (fun n : ℕ ↦ (1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n) * ‖μ n - L‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hasSum_succ_mul_pow hr_abs).summable.mul_left ((1 - r) ^ 2 * (B + ‖L‖)))
    have hμL : ‖μ n - L‖ ≤ B + ‖L‖ := (norm_sub_le _ _).trans (add_le_add_left (hB _ ⟨n, rfl⟩) _)
    exact (mul_le_mul_of_nonneg_left hμL (by positivity)).trans_eq (by ring)
  have hnorm_le : ‖(1 - r) ^ 2 • (∑' n : ℕ, r ^ n • U n) - L‖ ≤
      ∑' n : ℕ, (1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n) * ‖μ n - L‖ :=
    herr_sum.norm_le_of_bounded hreal_summ.hasSum fun n ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htsum_le : (∑' n : ℕ, (1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n) * ‖μ n - L‖) ≤
      (1 - r) ^ 2 * C + ε / 2 := by
    rw [← hreal_summ.sum_add_tsum_nat_add N]
    have hhead : ∑ n ∈ Finset.range N, (1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n) * ‖μ n - L‖ ≤
        (1 - r) ^ 2 * C := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
      have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0 hr.2.le
      exact (by gcongr : _ ≤ (1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * 1) * ‖μ n - L‖).trans_eq (by ring)
    have hdom_all := (hasSum_succ_mul_pow hr_abs).mul_left ((ε / 2) * (1 - r) ^ 2)
    have htail1 : (∑' k : ℕ, (1 - r) ^ 2 * (((k + N + 1 : ℕ) : ℝ) * r ^ (k + N)) *
        ‖μ (k + N) - L‖) ≤
        ∑' k : ℕ, (ε / 2) * (1 - r) ^ 2 * (((k + N + 1 : ℕ) : ℝ) * r ^ (k + N)) :=
      ((summable_nat_add_iff N).2 hreal_summ).tsum_le_tsum (fun k ↦ by
        have hμk : ‖μ (k + N) - L‖ ≤ ε / 2 :=
          by simpa only [dist_eq_norm] using (hN (k + N) (Nat.le_add_left N k)).le
        exact (mul_le_mul_of_nonneg_left hμk (by positivity)).trans_eq (by ring))
        ((summable_nat_add_iff N).2 hdom_all.summable)
    have htail2 : (∑' k : ℕ, (ε / 2) * (1 - r) ^ 2 * (((k + N + 1 : ℕ) : ℝ) * r ^ (k + N))) ≤
        ε / 2 := by
      have htot : (∑' n : ℕ, (ε / 2) * (1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n)) = ε / 2 := by
        rw [hdom_all.tsum_eq]; field_simp [h1mr.ne']
      rw [← hdom_all.summable.sum_add_tsum_nat_add N] at htot
      linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.range N) ↦
        (by positivity : 0 ≤ (ε / 2) * (1 - r) ^ 2 * (((n + 1 : ℕ) : ℝ) * r ^ n))]
    linarith
  linarith [norm_sub_le_norm_sub_add_norm_sub
    ((1 - r) • ∑' n : ℕ, r ^ n • u n) ((1 - r) ^ 2 • ∑' n : ℕ, r ^ n • U n) L]

/-- If the Cesàro series means of `a : ℕ → E` converge in a real seminormed space, then
`∑' n, ‖r ^ n • a n‖` is summable for every `r ∈ (-1, 1)`. -/
theorem summable_norm_pow_smul_of_tendsto_cesaroSeriesMean {a : ℕ → E} {L : E}
    (hσ : Tendsto (cesaroSeriesMean a) atTop (𝓝 L)) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ ‖r ^ n • a n‖) := by
  let u : ℕ → E := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k
  have hu : Summable (fun n : ℕ ↦ ‖r ^ n • u n‖) := summable_norm_pow_smul_of_tendsto_cesaro hσ hr
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((summable_nat_add_iff 1).2 hu).add (hu.mul_left |r|))
  have heq : a (n + 1) = u (n + 1) - u n := by
    simp only [u, Finset.sum_range_succ (f := a) (n + 1), add_sub_cancel_left]
  rw [heq, smul_sub]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  congr 1; rw [pow_succ', mul_smul, norm_smul, Real.norm_eq_abs]

/-- **Frobenius's theorem.** In a complete real seminormed space `E`, if the Cesàro series means of
`a : ℕ → E` converge to `L`, then the power series `∑' n, r ^ n • a n` converges to `L` as
`r → 1⁻`. -/
theorem tendsto_tsum_pow_of_tendsto_cesaroSeriesMean [CompleteSpace E] {a : ℕ → E} {L : E}
    (hσ : Tendsto (cesaroSeriesMean a) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ, r ^ n • a n) (𝓝[<] 1) (𝓝 L) := by
  let u : ℕ → E := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k
  have hab := tendsto_one_sub_smul_tsum_pow_of_tendsto_cesaro (u := u) hσ
  rw [Metric.tendsto_nhds] at hab ⊢; intro ε hε
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1), hab ε hε] with r hr hlt
  rw [dist_eq_norm] at hlt ⊢
  have hu_sum := (summable_norm_pow_smul_of_tendsto_cesaro (u := u) hσ (abs_lt.2 hr)).of_norm
  have hzero := norm_tsum_sub_eq_zero_of_hasSum (hasSum_pow_smul_of_sum_range_succ hu_sum)
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (∑' n : ℕ, r ^ n • a n) ((1 - r) • ∑' n : ℕ, r ^ n • u n) L]

end Seminormed

end Filter
