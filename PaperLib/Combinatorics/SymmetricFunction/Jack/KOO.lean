/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.ShiftedJack

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-!
# Kerov–Okounkov–Olshanski Classification of Jack-Positive Specializations

For $\theta > 0$, this module proves the Kerov–Okounkov–Olshanski classification theorem
(`thm:KOO`) under standard Lean axioms: a specialization $\rho : \Lambda_{\mathbb{R}} \to
\mathbb{R}$ is
Jack-positive ($P_\lambda(\rho; \theta) \ge 0$ for all partitions $\lambda$) if and only if
$\rho = \rho_\omega$ for a unique point $\omega \in \Omega$ of the Thoma cone.

Building on `PaperLib.Combinatorics.SymmetricFunction.Jack.ShiftedJack` (Plancherel–Jack
measures, stabilized Cherednik shift calculus, and uniform Frobenius approximation), this module
establishes:
1. **Concentration and compactness**: variance vanishing and sequential compactness of
   $[0, 1]^{\mathbb{N}} \times [0, 1]^{\mathbb{N}}$ with uniform tail bounds give
   $\rho = \rho_\omega$.
2. **Consequences and witnesses**: bijection
   $\Omega \simeq \{\rho \mid \mathrm{IsJackPositive}\,\rho\}$,
   equivalence with skew-Jack-positivity, union closure, Cauchy series positivity, and explicit
   positive/negative witnesses.

## Main declarations

- `TauCeti.SymmetricFunction.exists_thomaCone_of_isJackPositive`,
  `TauCeti.SymmetricFunction.koo_classification`,
  `TauCeti.SymmetricFunction.thomaSpecEquivIsJackPositive`:
  Kerov–Okounkov–Olshanski classification and bijection with `ThomaCone`.
- `TauCeti.SymmetricFunction.IsJackPositive.isSkewJackPositive`,
  `TauCeti.SymmetricFunction.isJackPositive_iff_isSkewJackPositive`,
  `TauCeti.SymmetricFunction.IsJackPositive.specUnion`,
  `TauCeti.SymmetricFunction.IsJackPositive.specNSmul`:
  skew-Jack-positivity equivalence and union closure.
- `TauCeti.SymmetricFunction.IsJackPositive.cauchyKernelDeg_nonneg`,
  `TauCeti.SymmetricFunction.IsJackPositive.cauchySeries_ge_one`,
  `TauCeti.SymmetricFunction.IsJackPositive.cauchySeries_pos`:
  Cauchy kernel nonnegativity and strict positivity of the Jack Cauchy series.
- `TauCeti.SymmetricFunction.exists_koo_classification_witnesses`:
  nontrivial mixed-Thoma positive and negative classification witnesses.
-/

public section

namespace TauCeti

open DirectSum Finset MvPolynomial

namespace SymmetricFunction

open PaperLib.SymmetricFunction

/-! ### 4. Variance Vanishing, Compactness on the Thoma Simplex, and Main Classification -/

section Classification

private lemma tendsto_variance_frobThoma {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsJackPositive hθ ρ)
    (hp1 : ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 1)
    {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ lam : (n + 1).Partition,
        planchWeight hθ ρ (n + 1) lam *
          (thomaSpec θ (frobThoma (Nat.succ_pos n) lam)
            (DirectSum.of _ k (stablePsum ℝ (by omega))) -
            ρ (DirectSum.of _ k (stablePsum ℝ (by omega)))) ^ 2)
      Filter.atTop (nhds 0) := by
  have hk0 : k ≠ 0 := by omega
  let c := ρ (DirectSum.of _ k (stablePsum ℝ hk0))
  obtain ⟨C, hC_nn, hC⟩ := uniform_frobenius_approx hθ hk
  have hvarX : Filter.Tendsto
      (fun n : ℕ ↦ ∑ lam : (n + 1).Partition,
        planchWeight hθ ρ (n + 1) lam *
          (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k - c) ^ 2)
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_expectation_shiftedPartPow hθ ρ hp1 hk0).comp
      (Filter.tendsto_add_atTop_nat 1)
    have h2 := (tendsto_expectation_shiftedPartPow_sq hθ ρ hp1 hk0).comp
      (Filter.tendsto_add_atTop_nat 1)
    have hcomb := (h2.sub (h1.const_mul (2 * c))).add (tendsto_const_nhds (x := c ^ 2))
    rw [show c ^ 2 - 2 * c * c + c ^ 2 = 0 by ring] at hcomb
    refine hcomb.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hexp : ∑ lam : (n + 1).Partition,
          planchWeight hθ ρ (n + 1) lam *
            (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k - c) ^ 2 =
        (∑ lam : (n + 1).Partition,
          planchWeight hθ ρ (n + 1) lam *
            (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k) ^ 2) -
        2 * c * (∑ lam : (n + 1).Partition,
          planchWeight hθ ρ (n + 1) lam *
            (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k)) +
        c ^ 2 * ∑ lam : (n + 1).Partition, planchWeight hθ ρ (n + 1) lam := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, sum_planchWeight_eq_one hp1, mul_one]
  have hCsq : Filter.Tendsto (fun n : ℕ ↦ 2 * (C ^ 2 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ C ^ 2 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := C ^ 2)).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
    simpa only [mul_zero] using h0.const_mul (2 : ℝ)
  have hdom := (hvarX.const_mul 2).add hCsq
  rw [mul_zero, add_zero] at hdom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
    (fun n ↦ Finset.sum_nonneg fun lam _ ↦ mul_nonneg (planchWeight_nonneg hρ _ _) (sq_nonneg _))
    (fun n ↦ ?_)
  have hbound : ∀ lam : (n + 1).Partition,
      (thomaSpec θ (frobThoma (Nat.succ_pos n) lam)
        (DirectSum.of _ k (stablePsum ℝ hk0)) - c) ^ 2 ≤
        2 * (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k - c) ^ 2 +
          2 * (C ^ 2 / ((n + 1 : ℕ) : ℝ)) := fun lam ↦ by
    have hsq : (thomaSpec θ (frobThoma (Nat.succ_pos n) lam) (DirectSum.of _ k (stablePsum ℝ hk0)) -
          shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k) ^ 2 ≤
        C ^ 2 / ((n + 1 : ℕ) : ℝ) := by
      rw [← sq_abs, abs_sub_comm]
      calc |shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k - _| ^ 2
          ≤ (C / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hC (Nat.succ_pos n) lam) 2
        _ = C ^ 2 / ((n + 1 : ℕ) : ℝ) := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [sq_nonneg ((thomaSpec θ (frobThoma (Nat.succ_pos n) lam)
          (DirectSum.of _ k (stablePsum ℝ hk0)) -
        shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k) -
      (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k - c))]
  calc ∑ lam : (n + 1).Partition, planchWeight hθ ρ (n + 1) lam *
          (thomaSpec θ (frobThoma (Nat.succ_pos n) lam)
            (DirectSum.of _ k (stablePsum ℝ hk0)) - c) ^ 2
      ≤ ∑ lam : (n + 1).Partition, planchWeight hθ ρ (n + 1) lam *
          (2 * (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k - c) ^ 2 +
            2 * (C ^ 2 / ((n + 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun lam _ ↦ mul_le_mul_of_nonneg_left (hbound lam)
          (planchWeight_nonneg hρ _ _)
    _ = 2 * (∑ lam : (n + 1).Partition, planchWeight hθ ρ (n + 1) lam *
          (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k - c) ^ 2) +
        (2 * (C ^ 2 / ((n + 1 : ℕ) : ℝ))) *
          ∑ lam : (n + 1).Partition, planchWeight hθ ρ (n + 1) lam := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * (∑ lam : (n + 1).Partition, planchWeight hθ ρ (n + 1) lam *
          (shiftedPartPow θ k lam / ((n + 1 : ℕ) : ℝ) ^ k - c) ^ 2) +
        2 * (C ^ 2 / ((n + 1 : ℕ) : ℝ)) := by rw [sum_planchWeight_eq_one hp1, mul_one]

private lemma tsum_tail_pow_le {u : ℕ → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_anti : Antitone u)
    (hu_sum : Summable u) (hu_le : ∑' i, u i ≤ 1) {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    ∑' j : ℕ, u (M + j) ^ k ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
  have huM : u M ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
    have h1 : ((M + 1 : ℕ) : ℝ) * u M ≤ ∑ j ∈ Finset.range (M + 1), u j :=
      (by simp : ((M + 1 : ℕ) : ℝ) * u M = ∑ _j ∈ Finset.range (M + 1), u M).trans_le
        (Finset.sum_le_sum fun j hj ↦ hu_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos M)), mul_comm]
    exact h1.trans ((hu_sum.sum_le_tsum (Finset.range (M + 1)) fun _ _ ↦ hu_nn _).trans hu_le)
  have huM_le1 : u M ≤ 1 := huM.trans (div_le_one_of_le₀ (by norm_cast; omega) (by positivity))
  have hshift : Summable fun j ↦ u (M + j) :=
    ((summable_nat_add_iff M).mpr hu_sum).congr fun j ↦ congrArg u (Nat.add_comm j M)
  have hle : ∀ j, u (M + j) ^ k ≤ (1 / ((M + 1 : ℕ) : ℝ)) * u (M + j) := fun j ↦ by
    have hpow : u (M + j) ^ (k - 1) ≤ u M :=
      (pow_le_pow_left₀ (hu_nn _) (hu_anti (Nat.le_add_right M j)) _).trans
        ((pow_le_pow_of_le_one (hu_nn M) huM_le1 (by omega)).trans_eq (pow_one _))
    rw [show k = (k - 1) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_right (hpow.trans huM) (hu_nn _)
  have hdom : Summable fun j ↦ (1 / ((M + 1 : ℕ) : ℝ)) * u (M + j) := hshift.mul_left _
  have hsum_tail : ∑' j, u (M + j) ≤ 1 := by
    have h := hu_sum.sum_add_tsum_nat_add M
    have hfin_nn : 0 ≤ ∑ j ∈ Finset.range M, u j := Finset.sum_nonneg fun j _ ↦ hu_nn j
    rw [show ∑' j, u (M + j) = ∑' j, u (j + M) from tsum_congr fun j ↦ by rw [Nat.add_comm]]
    linarith
  calc ∑' j, u (M + j) ^ k
      ≤ ∑' j, (1 / ((M + 1 : ℕ) : ℝ)) * u (M + j) :=
        (Summable.of_nonneg_of_le (fun j ↦ pow_nonneg (hu_nn _) k) hle hdom).tsum_le_tsum hle hdom
    _ = (1 / ((M + 1 : ℕ) : ℝ)) * ∑' j, u (M + j) := tsum_mul_left
    _ ≤ (1 / ((M + 1 : ℕ) : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsum_tail (by positivity)
    _ = 1 / ((M + 1 : ℕ) : ℝ) := mul_one _

private lemma tendsto_thomaSpec_of_coordwise {θ : ℝ} (hθ : 0 < θ)
    {ωs : ℕ → ThomaCone} {ω : ThomaCone}
    (hδs : ∀ j, (ωs j).delta = 1) (hδ : ω.delta = 1)
    (hα : ∀ i, Filter.Tendsto (fun j ↦ (ωs j).alpha i) Filter.atTop (nhds (ω.alpha i)))
    (hβ : ∀ i, Filter.Tendsto (fun j ↦ (ωs j).beta i) Filter.atTop (nhds (ω.beta i)))
    {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun j ↦ thomaSpec θ (ωs j) (DirectSum.of _ k (stablePsum ℝ (by omega))))
      Filter.atTop (nhds (thomaSpec θ ω (DirectSum.of _ k (stablePsum ℝ (by omega))))) := by
  have hsum_alpha_le : ∀ τ : ThomaCone, τ.delta = 1 → ∑' i, τ.alpha i ≤ 1 := fun τ hτ ↦
    (τ.summable_alpha.tsum_le_tsum (fun i ↦ le_add_of_nonneg_right (τ.beta_nonneg i))
      (τ.summable_alpha.add τ.summable_beta)).trans (hτ ▸ τ.tsum_add_le_delta)
  have hsum_beta_le : ∀ τ : ThomaCone, τ.delta = 1 → ∑' i, τ.beta i ≤ 1 := fun τ hτ ↦
    (τ.summable_beta.tsum_le_tsum (fun i ↦ le_add_of_nonneg_left (τ.alpha_nonneg i))
      (τ.summable_alpha.add τ.summable_beta)).trans (hτ ▸ τ.tsum_add_le_delta)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := 1 + θ ^ (k - 1)
  obtain ⟨M, hM⟩ := exists_nat_gt (3 * B / ε)
  have hM_bound : B / ((M + 1 : ℕ) : ℝ) < ε / 3 := by
    have hM1 : 3 * B / ε < ((M + 1 : ℕ) : ℝ) := lt_trans hM (by push_cast; linarith)
    rw [div_lt_iff₀ hε] at hM1
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos M)) (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hfin_tend : Filter.Tendsto
      (fun j ↦ ∑ i ∈ Finset.range M,
        ((ωs j).alpha i ^ k + (-θ) ^ (k - 1) * (ωs j).beta i ^ k))
      Filter.atTop (nhds (∑ i ∈ Finset.range M,
        (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k))) :=
    tendsto_finsetSum _ fun i _ ↦ ((hα i).pow k).add (((hβ i).pow k).const_mul _)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hfin_tend (ε / 3) (by linarith)
  refine ⟨J, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, thomaSpec_of_stablePsum_of_two_le θ (ωs j) hk,
    thomaSpec_of_stablePsum_of_two_le θ ω hk]
  have hsplit : ∀ τ : ThomaCone, τ.delta = 1 →
      |(∑' i, (τ.alpha i ^ k + (-θ) ^ (k - 1) * τ.beta i ^ k)) -
        ∑ i ∈ Finset.range M, (τ.alpha i ^ k + (-θ) ^ (k - 1) * τ.beta i ^ k)| ≤
      B / ((M + 1 : ℕ) : ℝ) := fun τ hτ ↦ by
    have hsub := (summable_thomaSpec_term θ τ (by omega : 1 ≤ k)).sum_add_tsum_nat_add M
    have hdiff : (∑' i, (τ.alpha i ^ k + (-θ) ^ (k - 1) * τ.beta i ^ k)) -
        ∑ i ∈ Finset.range M, (τ.alpha i ^ k + (-θ) ^ (k - 1) * τ.beta i ^ k) =
        ∑' i, (τ.alpha (M + i) ^ k + (-θ) ^ (k - 1) * τ.beta (M + i) ^ k) := by
      have hcomm : ∑' i, (τ.alpha (M + i) ^ k + (-θ) ^ (k - 1) * τ.beta (M + i) ^ k) =
          ∑' i, (τ.alpha (i + M) ^ k + (-θ) ^ (k - 1) * τ.beta (i + M) ^ k) :=
        tsum_congr fun i ↦ by rw [Nat.add_comm]
      rw [hcomm]; linarith
    rw [hdiff]
    have hpow_summ : ∀ {u : ℕ → ℝ}, (∀ i, 0 ≤ u i) → Antitone u → Summable u →
        Summable fun i ↦ u (M + i) ^ k := fun {u} hun hua hus ↦
      ((summable_nat_add_iff M).mpr (Summable.of_nonneg_of_le (fun i ↦ pow_nonneg (hun i) k)
        (fun i ↦ by
          rw [show k = (k - 1) + 1 by omega, pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hun i) (hua (Nat.zero_le i)) _)
            (hun i))
        (hus.mul_left (u 0 ^ (k - 1))))).congr fun i ↦ by rw [Nat.add_comm]
    rw [(hpow_summ τ.alpha_nonneg τ.alpha_antitone τ.summable_alpha).tsum_add
      ((hpow_summ τ.beta_nonneg τ.beta_antitone τ.summable_beta).mul_left _), tsum_mul_left]
    calc |(∑' i, τ.alpha (M + i) ^ k) + (-θ) ^ (k - 1) * ∑' i, τ.beta (M + i) ^ k|
        ≤ (∑' i, τ.alpha (M + i) ^ k) + θ ^ (k - 1) * (∑' i, τ.beta (M + i) ^ k) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_of_nonneg (tsum_nonneg fun i ↦ pow_nonneg (τ.alpha_nonneg _) k),
            abs_mul, abs_pow, abs_neg, abs_of_pos hθ,
            abs_of_nonneg (tsum_nonneg fun i ↦ pow_nonneg (τ.beta_nonneg _) k)]
      _ ≤ 1 / ((M + 1 : ℕ) : ℝ) + θ ^ (k - 1) * (1 / ((M + 1 : ℕ) : ℝ)) := by
          gcongr
          · exact tsum_tail_pow_le τ.alpha_nonneg τ.alpha_antitone τ.summable_alpha
              (hsum_alpha_le τ hτ) hk M
          · exact tsum_tail_pow_le τ.beta_nonneg τ.beta_antitone τ.summable_beta
              (hsum_beta_le τ hτ) hk M
      _ = B / ((M + 1 : ℕ) : ℝ) := by dsimp [B]; ring
  have h1 := hsplit (ωs j) (hδs j)
  have h2 := hsplit ω hδ
  have h3 :
      |(∑ i ∈ Finset.range M, ((ωs j).alpha i ^ k + (-θ) ^ (k - 1) * (ωs j).beta i ^ k)) -
        (∑ i ∈ Finset.range M, (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k))| < ε / 3 := by
    simpa [Real.dist_eq] using hJ j hj
  set s₁ := ∑' i, ((ωs j).alpha i ^ k + (-θ) ^ (k - 1) * (ωs j).beta i ^ k)
  set s₂ := ∑' i, (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k)
  set f₁ := ∑ i ∈ Finset.range M, ((ωs j).alpha i ^ k + (-θ) ^ (k - 1) * (ωs j).beta i ^ k)
  set f₂ := ∑ i ∈ Finset.range M, (ω.alpha i ^ k + (-θ) ^ (k - 1) * ω.beta i ^ k)
  have htri : |s₁ - s₂| ≤ |s₁ - f₁| + |f₁ - f₂| + |s₂ - f₂| := by
    rw [show s₁ - s₂ = (s₁ - f₁) + (f₁ - f₂) - (s₂ - f₂) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma exists_small_weighted_sum {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {w : ∀ n, ι n → ℝ} (hw_nn : ∀ n x, 0 ≤ w n x) (hw_sum : ∀ n, ∑ x, w n x = 1)
    {E : ∀ n, ι n → ℕ → ℝ} (hE_nn : ∀ n x r, 0 ≤ E n x r)
    (hE_tend : ∀ r, Filter.Tendsto (fun n ↦ ∑ x, w n x * E n x r) Filter.atTop (nhds 0))
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ x : ι n, ∀ r < K + 1, E n x r < ε := by
  have hsum : Filter.Tendsto
      (fun n ↦ ∑ r ∈ Finset.range (K + 1), ∑ x, w n x * E n x r) Filter.atTop (nhds 0) := by
    have h0 := tendsto_finsetSum (Finset.range (K + 1)) fun r _ ↦ hE_tend r
    rwa [Finset.sum_const_zero] at h0
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hsum ε hε
  have hlt : ∑ x, w n x * ∑ r ∈ Finset.range (K + 1), E n x r < ε := by
    have hspec := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun r _ ↦
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw_nn n x) (hE_nn n x r)), Finset.sum_comm] at hspec
    simpa only [Finset.mul_sum] using hspec
  have hex : ∃ x : ι n, ∑ r ∈ Finset.range (K + 1), E n x r < ε := by
    by_contra hno; push Not at hno
    have hge : ε ≤ ∑ x, w n x * ∑ r ∈ Finset.range (K + 1), E n x r := by
      calc ε = (∑ x, w n x) * ε := by rw [hw_sum n, one_mul]
        _ = ∑ x, w n x * ε := Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hno x) (hw_nn n x)
    linarith
  obtain ⟨x, hx⟩ := hex
  exact ⟨n, x, fun r hr ↦ lt_of_le_of_lt
    (Finset.single_le_sum (f := E n x) (fun _ _ ↦ hE_nn n x _) (Finset.mem_range.mpr hr)) hx⟩

private lemma exists_thomaCone_of_isJackPositive_unit {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsJackPositive hθ ρ)
    (hp1 : ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 1) :
    ∃ ω : ThomaCone, ρ = thomaSpec θ ω := by
  have hex_seq : ∀ K : ℕ, ∃ ω : ThomaCone, ω.delta = 1 ∧
      ∀ k : ℕ, (hk : 2 ≤ k) → k ≤ K + 2 →
        (thomaSpec θ ω (DirectSum.of _ k (stablePsum ℝ (by omega))) -
          ρ (DirectSum.of _ k (stablePsum ℝ (by omega)))) ^ 2 < 1 / ((K + 1 : ℕ) : ℝ) := by
    intro K
    obtain ⟨n, lam, hlam⟩ := exists_small_weighted_sum
      (ι := fun n ↦ (n + 1).Partition)
      (w := fun n lam ↦ planchWeight hθ ρ (n + 1) lam)
      (fun n lam ↦ planchWeight_nonneg hρ _ _)
      (fun n ↦ sum_planchWeight_eq_one hp1 _)
      (E := fun n lam r ↦ (thomaSpec θ (frobThoma (Nat.succ_pos n) lam)
        (DirectSum.of _ (r + 2) (stablePsum ℝ (by omega))) -
        ρ (DirectSum.of _ (r + 2) (stablePsum ℝ (by omega)))) ^ 2)
      (fun _ _ _ ↦ sq_nonneg _)
      (fun r ↦ tendsto_variance_frobThoma hρ hp1 (k := r + 2) (by omega))
      K (by positivity : (0 : ℝ) < 1 / ((K + 1 : ℕ) : ℝ))
    refine ⟨frobThoma (Nat.succ_pos n) lam, frobThoma_delta _ _, fun k hk2 hkK ↦ ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    exact hlam r (by omega)
  choose ωs hωs_δ hωs_err using hex_seq
  have hα_le1 : ∀ K i, (ωs K).alpha i ≤ 1 := fun K i ↦
    ((le_add_of_nonneg_right ((ωs K).beta_nonneg i)).trans
      (((ωs K).summable_alpha.add (ωs K).summable_beta).le_tsum i
        fun j _ ↦ add_nonneg ((ωs K).alpha_nonneg j) ((ωs K).beta_nonneg j))).trans
      ((hωs_δ K) ▸ (ωs K).tsum_add_le_delta)
  have hβ_le1 : ∀ K i, (ωs K).beta i ≤ 1 := fun K i ↦
    ((le_add_of_nonneg_left ((ωs K).alpha_nonneg i)).trans
      (((ωs K).summable_alpha.add (ωs K).summable_beta).le_tsum i
        fun j _ ↦ add_nonneg ((ωs K).alpha_nonneg j) ((ωs K).beta_nonneg j))).trans
      ((hωs_δ K) ▸ (ωs K).tsum_add_le_delta)
  let seq : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) × (ℕ → Set.Icc (0 : ℝ) 1) := fun K ↦
    (fun i ↦ ⟨(ωs K).alpha i, (ωs K).alpha_nonneg i, hα_le1 K i⟩,
     fun i ↦ ⟨(ωs K).beta i, (ωs K).beta_nonneg i, hβ_le1 K i⟩)
  obtain ⟨⟨aLim, bLim⟩, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.isSeqCompact (fun K ↦ Set.mem_univ (seq K))
  let α : ℕ → ℝ := fun i ↦ (aLim i).1
  let β : ℕ → ℝ := fun i ↦ (bLim i).1
  have hα_tend : ∀ i, Filter.Tendsto (fun j ↦ (ωs (φ j)).alpha i) Filter.atTop (nhds (α i)) :=
    fun i ↦ (continuous_subtype_val.tendsto _).comp
      ((continuous_apply i).tendsto _ |>.comp (continuous_fst.tendsto _ |>.comp hφ_tend))
  have hβ_tend : ∀ i, Filter.Tendsto (fun j ↦ (ωs (φ j)).beta i) Filter.atTop (nhds (β i)) :=
    fun i ↦ (continuous_subtype_val.tendsto _).comp
      ((continuous_apply i).tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hφ_tend))
  have hpart_le : ∀ M : ℕ, ∑ i ∈ Finset.range M, (α i + β i) ≤ 1 := fun M ↦
    le_of_tendsto (tendsto_finsetSum _ fun i _ ↦ (hα_tend i).add (hβ_tend i))
      (Filter.Eventually.of_forall fun j ↦
        (((ωs (φ j)).summable_alpha.add (ωs (φ j)).summable_beta).sum_le_tsum (Finset.range M)
          fun i _ ↦ add_nonneg ((ωs (φ j)).alpha_nonneg i) ((ωs (φ j)).beta_nonneg i)).trans
          ((hωs_δ (φ j)) ▸ (ωs (φ j)).tsum_add_le_delta))
  have hsum_ab : Summable fun i ↦ α i + β i :=
    summable_of_sum_range_le (fun i ↦ add_nonneg (aLim i).2.1 (bLim i).2.1) hpart_le
  let ω : ThomaCone :=
    { alpha := α
      beta := β
      alpha_nonneg := fun i ↦ (aLim i).2.1
      beta_nonneg := fun i ↦ (bLim i).2.1
      alpha_antitone := fun _ _ hle ↦ le_of_tendsto_of_tendsto (hα_tend _) (hα_tend _)
        (Filter.Eventually.of_forall fun j ↦ (ωs (φ j)).alpha_antitone hle)
      beta_antitone := fun _ _ hle ↦ le_of_tendsto_of_tendsto (hβ_tend _) (hβ_tend _)
        (Filter.Eventually.of_forall fun j ↦ (ωs (φ j)).beta_antitone hle)
      delta := 1
      delta_nonneg := zero_le_one
      summable_alpha := Summable.of_nonneg_of_le (fun i ↦ (aLim i).2.1)
        (fun i ↦ le_add_of_nonneg_right (bLim i).2.1) hsum_ab
      summable_beta := Summable.of_nonneg_of_le (fun i ↦ (bLim i).2.1)
        (fun i ↦ le_add_of_nonneg_left (aLim i).2.1) hsum_ab
      tsum_add_le_delta :=
        Real.tsum_le_of_sum_range_le (fun i ↦ add_nonneg (aLim i).2.1 (bLim i).2.1) hpart_le }
  refine ⟨ω, algHom_ext_psum.mpr fun k hk ↦ ?_⟩
  by_cases hk1 : k = 1
  · subst hk1; rw [hp1, thomaSpec_of_stablePsum_one]
  · have hk2 : 2 ≤ k := by omega
    have ht1 := tendsto_thomaSpec_of_coordwise (ω := ω) hθ
      (fun j ↦ hωs_δ (φ j)) rfl hα_tend hβ_tend hk2
    have ht2 : Filter.Tendsto
        (fun j ↦ thomaSpec θ (ωs (φ j)) (DirectSum.of _ k (stablePsum ℝ hk)))
        Filter.atTop (nhds (ρ (DirectSum.of _ k (stablePsum ℝ hk)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε ^ 2)
      refine ⟨max J k, fun j hj ↦ ?_⟩
      have hφj : j ≤ φ j := hφ_mono.id_le j
      have herr := hωs_err (φ j) k hk2 (by have := (le_max_right J k).trans hj; omega)
      have hε2 : 1 / ((φ j + 1 : ℕ) : ℝ) < ε ^ 2 := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]
        have hgt : 1 / ε ^ 2 < ((φ j + 1 : ℕ) : ℝ) := by
          calc 1 / ε ^ 2 < (J : ℝ) := hJ
            _ ≤ (j : ℝ) := Nat.cast_le.mpr ((le_max_left J k).trans hj)
            _ ≤ (φ j : ℝ) := Nat.cast_le.mpr hφj
            _ < ((φ j + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hgt; linarith
      rw [Real.dist_eq]
      have hsq_lt : |thomaSpec θ (ωs (φ j)) (DirectSum.of _ k (stablePsum ℝ hk)) -
          ρ (DirectSum.of _ k (stablePsum ℝ hk))| ^ 2 < ε ^ 2 := by
        rw [sq_abs]; exact herr.trans hε2
      nlinarith [abs_nonneg (thomaSpec θ (ωs (φ j)) (DirectSum.of _ k (stablePsum ℝ hk)) -
        ρ (DirectSum.of _ k (stablePsum ℝ hk)))]
    exact tendsto_nhds_unique ht2 ht1

/-- **Forward direction of Kerov–Okounkov–Olshanski (`thm:KOO`)**: for $\theta > 0$, every
Jack-positive specialization $\rho : \Lambda_{\mathbb{R}} \to \mathbb{R}$ arises from a point
$\omega \in \Omega$ of the Thoma cone. -/
theorem exists_thomaCone_of_isJackPositive {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsJackPositive hθ ρ) :
    ∃ ω : ThomaCone, ρ = thomaSpec θ ω := by
  have hδ_nn := psum_one_nonneg_of_isJackPositive hρ
  rcases hδ_nn.eq_or_lt with h0 | hpos
  · exact ⟨ThomaCone.zero, eq_thomaSpec_zero_of_psum_one_eq_zero hρ h0.symm⟩
  · let δ := ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))
    let ρ' : SymmetricFunction ℝ →ₐ[ℝ] ℝ := ρ.comp (scaleHom δ⁻¹)
    have hρ' : IsJackPositive hθ ρ' := (isJackPositive_iff hθ ρ').mpr fun {n} lam ↦ by
      rw [AlgHom.comp_apply, SymmetricFunction.stableJackP_def, scaleHom_of_deg, map_smul,
        smul_eq_mul]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) n)
        ((isJackPositive_iff hθ ρ).mp hρ lam)
    have hp1' : ρ' (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 1 := by
      rw [AlgHom.comp_apply, scaleHom_of_stablePsum, map_smul, smul_eq_mul, pow_one]
      exact inv_mul_cancel₀ hpos.ne'
    obtain ⟨ω', hω'⟩ := exists_thomaCone_of_isJackPositive_unit hρ' hp1'
    refine ⟨scaleThomaCone hpos.le ω', algHom_ext_psum.mpr fun k hk ↦ ?_⟩
    rw [thomaSpec_scaleThomaCone, AlgHom.comp_apply, scaleHom_of_stablePsum, map_smul,
      smul_eq_mul, ← hω', AlgHom.comp_apply, scaleHom_of_stablePsum, map_smul, smul_eq_mul,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul]

/-- **Kerov–Okounkov–Olshanski classification (`thm:KOO`)**: for $\theta > 0$, a specialization
$\rho : \Lambda_{\mathbb{R}} \to \mathbb{R}$ is Jack-positive if and only if $\rho = \rho_\omega$
for a unique point $\omega \in \Omega$ of the Thoma cone. -/
theorem koo_classification {θ : ℝ} (hθ : 0 < θ) (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) :
    IsJackPositive hθ ρ ↔ ∃! ω : ThomaCone, ρ = thomaSpec θ ω :=
  ⟨fun hρ ↦ let ⟨ω, hω⟩ := exists_thomaCone_of_isJackPositive hρ
    ⟨ω, hω, fun _ hω' ↦ thomaSpec_injective hθ (hω'.symm.trans hω)⟩,
   fun ⟨_, hω, _⟩ ↦ hω ▸ isJackPositive_thomaSpec hθ _⟩

/-- Bijective equivalence between the Thoma cone $\Omega$ and the subtype of Jack-positive
specializations of $\Lambda_{\mathbb{R}}$ for $\theta > 0$. -/
@[expose] noncomputable def thomaSpecEquivIsJackPositive {θ : ℝ} (hθ : 0 < θ) :
    ThomaCone ≃ {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ // IsJackPositive hθ ρ} :=
  Equiv.ofBijective (fun ω ↦ ⟨thomaSpec θ ω, isJackPositive_thomaSpec hθ ω⟩)
    ⟨fun _ _ h ↦ thomaSpec_injective hθ (congrArg Subtype.val h),
     fun ⟨_, hρ⟩ ↦ let ⟨ω, hω⟩ := exists_thomaCone_of_isJackPositive hρ; ⟨ω, Subtype.ext hω.symm⟩⟩

@[simp, grind =]
theorem thomaSpecEquivIsJackPositive_apply {θ : ℝ} (hθ : 0 < θ) (ω : ThomaCone) :
    (thomaSpecEquivIsJackPositive hθ ω : SymmetricFunction ℝ →ₐ[ℝ] ℝ) = thomaSpec θ ω :=
  rfl

/-- Every Jack-positive specialization is automatically skew-Jack-positive. -/
theorem IsJackPositive.isSkewJackPositive {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsJackPositive hθ ρ) :
    IsSkewJackPositive hθ ρ := by
  obtain ⟨ω, rfl⟩ := exists_thomaCone_of_isJackPositive hρ
  exact isSkewJackPositive_thomaSpec hθ ω

/-- Equivalence of Jack-positivity and skew-Jack-positivity for $\theta > 0$. -/
theorem isJackPositive_iff_isSkewJackPositive {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) :
    IsJackPositive hθ ρ ↔ IsSkewJackPositive hθ ρ :=
  ⟨IsJackPositive.isSkewJackPositive, IsSkewJackPositive.isJackPositive⟩

/-- Closure of Jack-positivity under specialization union `specUnion`. -/
theorem IsJackPositive.specUnion {θ : ℝ} {hθ : 0 < θ}
    {ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    (h₁ : IsJackPositive hθ ρ₁) (h₂ : IsJackPositive hθ ρ₂) :
    IsJackPositive hθ (PaperLib.SymmetricFunction.specUnion ρ₁ ρ₂) :=
  (isSkewJackPositive_specUnion h₁.isSkewJackPositive h₂.isSkewJackPositive).isJackPositive

/-- Closure of Jack-positivity under $k$-fold specialization union `specNSmul`. -/
theorem IsJackPositive.specNSmul {θ : ℝ} {hθ : 0 < θ} (k : ℕ)
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsJackPositive hθ ρ) :
    IsJackPositive hθ (PaperLib.SymmetricFunction.specNSmul k ρ) :=
  (isSkewJackPositive_specNSmul k hρ.isSkewJackPositive).isJackPositive

/-- Nonnegativity of every degree-$n$ Cauchy kernel slice $H_{\theta, n}(\rho_1; \rho_2) \ge 0$ for
Jack-positive specializations $\rho_1, \rho_2$. -/
theorem IsJackPositive.cauchyKernelDeg_nonneg {θ : ℝ} {hθ : 0 < θ}
    {ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    (h₁ : IsJackPositive hθ ρ₁) (h₂ : IsJackPositive hθ ρ₂) (n : ℕ) :
    0 ≤ cauchyKernelDeg θ ρ₁ ρ₂ n := by
  rw [cauchyKernelDeg_eq_sum_jack hθ]
  exact Finset.sum_nonneg fun lam _ ↦
    mul_nonneg ((isJackPositive_iff hθ ρ₁).mp h₁ lam)
      ((isJackPositive_iff_stableJackQ hθ ρ₂).mp h₂ lam)

/-- Lower bound $H_\theta(\rho_1; \rho_2) \ge 1$ on the Jack Cauchy series for Jack-positive
specializations $\rho_1, \rho_2$ whenever the series is summable. -/
theorem IsJackPositive.cauchySeries_ge_one {θ : ℝ} {hθ : 0 < θ}
    {ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    (h₁ : IsJackPositive hθ ρ₁) (h₂ : IsJackPositive hθ ρ₂)
    (hsumm : Summable fun p : Σ n : ℕ, n.Partition ↦
      ρ₁ (SymmetricFunction.stableJackP hθ p.2) * ρ₂ (SymmetricFunction.stableJackQ hθ p.2)) :
    1 ≤ ∑' p : Σ n : ℕ, n.Partition,
      ρ₁ (SymmetricFunction.stableJackP hθ p.2) * ρ₂ (SymmetricFunction.stableJackQ hθ p.2) := by
  have hnn : ∀ p : Σ n : ℕ, n.Partition,
      0 ≤ ρ₁ (SymmetricFunction.stableJackP hθ p.2) *
        ρ₂ (SymmetricFunction.stableJackQ hθ p.2) := fun p ↦
    mul_nonneg ((isJackPositive_iff hθ ρ₁).mp h₁ p.2)
      ((isJackPositive_iff_stableJackQ hθ ρ₂).mp h₂ p.2)
  have h0 : ρ₁ (SymmetricFunction.stableJackP hθ (Nat.Partition.indiscrete 0)) *
      ρ₂ (SymmetricFunction.stableJackQ hθ (Nat.Partition.indiscrete 0)) = 1 := by
    have hdeg0 := cauchyKernelDeg_eq_sum_jack hθ ρ₁ ρ₂ 0
    rw [cauchyKernelDeg_zero, Finset.sum_eq_single (Nat.Partition.indiscrete 0)
      (fun μ _ hμ ↦ absurd (Subsingleton.elim μ _) hμ) (fun h ↦ absurd (mem_univ _) h)] at hdeg0
    exact hdeg0.symm
  calc (1 : ℝ)
      = ρ₁ (SymmetricFunction.stableJackP hθ (Nat.Partition.indiscrete 0)) *
          ρ₂ (SymmetricFunction.stableJackQ hθ (Nat.Partition.indiscrete 0)) := h0.symm
    _ ≤ ∑' p : Σ n : ℕ, n.Partition,
          ρ₁ (SymmetricFunction.stableJackP hθ p.2) *
            ρ₂ (SymmetricFunction.stableJackQ hθ p.2) :=
        hsumm.le_tsum ⟨0, Nat.Partition.indiscrete 0⟩ fun p _ ↦ hnn p

/-- Strict positivity $H_\theta(\rho_1; \rho_2) > 0$ of the Jack Cauchy series for Jack-positive
specializations $\rho_1, \rho_2$ whenever the series is summable. -/
theorem IsJackPositive.cauchySeries_pos {θ : ℝ} {hθ : 0 < θ}
    {ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    (h₁ : IsJackPositive hθ ρ₁) (h₂ : IsJackPositive hθ ρ₂)
    (hsumm : Summable fun p : Σ n : ℕ, n.Partition ↦
      ρ₁ (SymmetricFunction.stableJackP hθ p.2) * ρ₂ (SymmetricFunction.stableJackQ hθ p.2)) :
    0 < ∑' p : Σ n : ℕ, n.Partition,
      ρ₁ (SymmetricFunction.stableJackP hθ p.2) * ρ₂ (SymmetricFunction.stableJackQ hθ p.2) :=
  lt_of_lt_of_le zero_lt_one (h₁.cauchySeries_ge_one h₂ hsumm)

/-! ### 5. Nontrivial Positive and Negative Classification Witnesses -/

/-- Nontrivial positive and negative witnesses for `koo_classification`: for every $\theta > 0$,
a mixed Thoma specialization with simultaneously positive $\alpha_0$, $\beta_0$, and Plancherel
excess $\delta - \sum_i (\alpha_i + \beta_i) > 0$ satisfies both sides of `koo_classification` and
its equivalence with `IsSkewJackPositive`, whereas a specialization positive on all power sums
$p_k$ fails to lie in the image of `thomaSpec θ`. -/
theorem exists_koo_classification_witnesses {θ : ℝ} (hθ : 0 < θ) :
    (∃ ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ, ∃ ω : ThomaCone,
      0 < ω.alpha 0 ∧ 0 < ω.beta 0 ∧ ∑' i, (ω.alpha i + ω.beta i) < ω.delta ∧
      ρ = thomaSpec θ ω ∧ IsJackPositive hθ ρ ∧ IsSkewJackPositive hθ ρ ∧
      (thomaSpecEquivIsJackPositive hθ).symm ⟨thomaSpec θ ω, isJackPositive_thomaSpec hθ ω⟩ = ω) ∧
    (∃ ρ' : SymmetricFunction ℝ →ₐ[ℝ] ℝ,
      (∀ {k : ℕ} (hk : k ≠ 0), 0 < ρ' (DirectSum.of _ k (stablePsum ℝ hk))) ∧
      ¬ ∃ ω : ThomaCone, ρ' = thomaSpec θ ω) := by
  obtain ⟨ω, hα, hβ, hδ, hskew, hpos⟩ := exists_mixed_thomaCone_isSkewJackPositive hθ
  obtain ⟨ρ', hp_pos, hnot_pos, -⟩ := exists_not_isJackPositive hθ
  exact ⟨⟨thomaSpec θ ω, ω, hα, hβ, hδ, rfl, hpos, hskew,
      (thomaSpecEquivIsJackPositive hθ).symm_apply_apply ω⟩,
    ⟨ρ', fun hk ↦ hp_pos hk, fun ⟨ω', hω'⟩ ↦ hnot_pos (hω' ▸ isJackPositive_thomaSpec hθ ω')⟩⟩

end Classification

end SymmetricFunction
end TauCeti
