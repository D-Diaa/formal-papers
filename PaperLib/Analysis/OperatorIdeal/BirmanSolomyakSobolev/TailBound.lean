module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Abstract Birman–Solomyak Singular-Value Tail Bounds

Abstract finite-rank Hilbert–Schmidt tail criteria converting polynomial or dyadic-summable
finite-rank approximation errors into pointwise weak-$\ell^p$ singular-value decay, weighted
$\ell^2$ singular-value summability, and little-$o$ decay for antitone sequences.

## Main declarations

- `ContinuousLinearMap.singularValue_le_hilbertSchmidtNorm_div_sqrt`: Chebyshev bound
  $s_n(T) \le \|T\|_{\mathrm{HS}} / \sqrt{n + 1}$.
- `ContinuousLinearMap.singularValue_le_of_rank_pow_hilbertSchmidt_tail`: pointwise polynomial
  singular-value bound $(n + 1)^{-(1/2 + \beta / d)}$ from rank-$\le (2N + 1)^d$ approximants for
  $N \ge 1$.
- `ContinuousLinearMap.singularValue_le_of_rank_pow_hilbertSchmidt_tail_of_pos`: homogeneous
  singular-value bound for $n \ge 1$ when the $N = 0$ rank-$1$ approximant is included.
- `ContinuousLinearMap.summable_rpow_mul_singularValue_sq_of_dyadic_hilbertSchmidt`: weighted
  $\ell^2$ summability $\sum_k (k + 1)^{2\beta/d} s_k(T)^2 < \infty$ from dyadic tail errors.
- `ContinuousLinearMap.tendsto_rpow_mul_antitone_zero_of_summable_sq`: little-$o$ decay
  $(k + 1)^{1/2 + \gamma / 2} s_k \to 0$ and quantitative sup bound from weighted $\ell^2$
  summability.
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace ContinuousLinearMap

section AbstractBirmanSolomyakTail

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- **Hilbert–Schmidt Chebyshev bound on singular values**: for any bounded linear operator
$T \colon H_1 \to H_2$ with finite Hilbert–Schmidt energy in a Hilbert basis $b$,
$s_n(T) \le \|T\|_{\mathrm{HS}} / \sqrt{n + 1}$ for every $n \in \mathbb{N}$. -/
theorem singularValue_le_hilbertSchmidtNorm_div_sqrt
    (T : H₁ →L[𝕜] H₂) {ι : Type*} (b : HilbertBasis ι 𝕜 H₁) (hT : T.hilbertSchmidtEnergy b ≠ ⊤)
    (n : ℕ) :
    (T.singularValue n : ℝ) ≤ T.hilbertSchmidtNorm / Real.sqrt ((n : ℝ) + 1) := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  refine le_of_sq_le_sq ?_ T.hilbertSchmidtNorm_nonneg
  rw [mul_pow, Real.sq_sqrt (by positivity), hilbertSchmidtNorm_eq_sqrt _ b,
    Real.sq_sqrt ENNReal.toReal_nonneg]
  have hle_enn : ENNReal.ofReal ((T.singularValue n : ℝ) ^ 2 * ((n : ℝ) + 1)) ≤
      T.hilbertSchmidtEnergy b := by
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ← T.tsum_singularValue_sq_eq_hilbertSchmidtEnergy b]
    calc ENNReal.ofReal ((n : ℝ) + 1) * (T.singularValue n : ℝ≥0∞) ^ 2
        = ∑ _j ∈ Finset.range (n + 1), (T.singularValue n : ℝ≥0∞) ^ 2 := by
          rw [← Nat.cast_add_one, ENNReal.ofReal_natCast, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (n + 1), (T.singularValue j : ℝ≥0∞) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ zero_le (ENNReal.coe_le_coe.mpr
            (T.antitone_singularValue (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) 2
      _ ≤ ∑' j : ℕ, (T.singularValue j : ℝ≥0∞) ^ 2 := sum_le_tsum _
  rw [← ENNReal.ofReal_toReal hT] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn

private theorem sum_singularValue_sq_le_sq_hilbertSchmidtNorm
    (T : H₁ →L[𝕜] H₂) {ι : Type*} (b : HilbertBasis ι 𝕜 H₁)
    (hE : T.hilbertSchmidtEnergy b ≠ ⊤) (s : Finset ℕ) :
    ∑ j ∈ s, (T.singularValue j : ℝ) ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
  rw [hilbertSchmidtNorm_eq_sqrt _ b, Real.sq_sqrt ENNReal.toReal_nonneg]
  have henn : ENNReal.ofReal (∑ j ∈ s, (T.singularValue j : ℝ) ^ 2) ≤ T.hilbertSchmidtEnergy b := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      ← T.tsum_singularValue_sq_eq_hilbertSchmidtEnergy b]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (sum_le_tsum _)
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_toReal hE] at henn
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp henn

omit [CompleteSpace H₁] in
private theorem singularValue_add_le_of_rank_le (T R : H₁ →L[𝕜] H₂) {M : ℕ} (hR : R.rank ≤ M)
    (j : ℕ) : (T.singularValue (M + j) : ℝ) ≤ ((T - R).singularValue j : ℝ) := by
  have hadd : (T.singularValue (M + j) : ℝ) ≤
      (R.singularValue M : ℝ) + ((T - R).singularValue j : ℝ) := by
    conv_lhs => rw [(add_sub_cancel R T).symm]
    exact_mod_cast singularValue_add_index_le R (T - R) M j
  rwa [singularValue_eq_zero_of_rank_le hR, NNReal.coe_zero, zero_add] at hadd

private theorem singularValue_le_of_rank_le_and_hilbertSchmidtNorm_sub
    (T R : H₁ →L[𝕜] H₂) {M m : ℕ} (hR : R.rank ≤ M) (hm : 1 ≤ m)
    {ι : Type*} (b : HilbertBasis ι 𝕜 H₁) (hE : (T - R).hilbertSchmidtEnergy b ≠ ⊤) :
    (T.singularValue (M + (m - 1)) : ℝ) ≤ (T - R).hilbertSchmidtNorm * (m : ℝ) ^ (-1 / 2 : ℝ) := by
  refine (singularValue_add_le_of_rank_le T R hR (m - 1)).trans <|
    (singularValue_le_hilbertSchmidtNorm_div_sqrt (T - R) b hE (m - 1)).trans_eq ?_
  rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel],
    Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg m), ← neg_div]

private theorem rpow_neg_one_half_le_five_pow {d n : ℕ} {α : ℝ} (hα : 1 / 2 ≤ α)
    (hn : n + 1 < 2 * 3 ^ d) :
    ((n : ℝ) + 1) ^ (-1 / 2 : ℝ) ≤ ((2 * (5 : ℝ) ^ d) ^ α) * ((n : ℝ) + 1) ^ (-α) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_le_5 : (n : ℝ) + 1 ≤ 2 * (5 : ℝ) ^ d := by
    exact_mod_cast hn.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by norm_num) d))
  have h2 : ((n : ℝ) + 1) ^ (α - 1 / 2) ≤ (2 * (5 : ℝ) ^ d) ^ α :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
      |>.trans (Real.rpow_le_rpow hn1_pos.le hn_le_5 (by linarith))
  calc ((n : ℝ) + 1) ^ (-1 / 2 : ℝ)
      = ((n : ℝ) + 1) ^ (α - 1 / 2) * ((n : ℝ) + 1) ^ (-α) := by
        rw [← Real.rpow_add hn1_pos]; congr 1; ring
    _ ≤ ((2 * (5 : ℝ) ^ d) ^ α) * ((n : ℝ) + 1) ^ (-α) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn1_pos.le _)

private theorem nat_exists_pow_two_mul_three_pow_le {d n : ℕ} (hd : 1 ≤ d)
    (hn : 2 * 3 ^ d ≤ n + 1) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * (2 * N + 1) ^ d ≤ n + 1 ∧ n + 1 < 2 * (2 * (N + 1) + 1) ^ d := by
  classical
  have hex : ∃ m : ℕ, n + 1 < 2 * (2 * m + 1) ^ d := ⟨n + 1, by
    have h2 := Nat.pow_le_pow_right (n := 2 * (n + 1) + 1) (by omega) hd
    rw [pow_one] at h2; nlinarith⟩
  let M := Nat.find hex
  have hM_spec : n + 1 < 2 * (2 * M + 1) ^ d := Nat.find_spec hex
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    rcases show M = 0 ∨ M = 1 by omega with h0 | h1
    · rw [h0] at hM_spec; simp only [mul_zero, zero_add, one_pow, mul_one] at hM_spec
      have : 3 ≤ 3 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hd
      omega
    · rw [h1] at hM_spec; norm_num at hM_spec; omega
  refine ⟨M - 1, by omega, ?_, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using hM_spec⟩
  by_contra hgt; exact Nat.find_min hex (by omega : M - 1 < M) (not_le.mp hgt)

private theorem singularValue_le_of_large_index {d N n : ℕ} (hd : 1 ≤ d) (hN1 : 1 ≤ N)
    {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (T R : H₁ →L[𝕜] H₂) {ι : Type*} (b : HilbertBasis ι 𝕜 H₁)
    (hlow : 2 * (2 * N + 1) ^ d ≤ n + 1) (hhigh : n + 1 < 2 * (2 * (N + 1) + 1) ^ d)
    (hR_rank : R.rank ≤ ((2 * N + 1) ^ d : ℕ)) (hR_E : (T - R).hilbertSchmidtEnergy b ≠ ⊤)
    (hR_HS : (T - R).hilbertSchmidtNorm ≤ B * (N : ℝ) ^ (-β)) :
    (T.singularValue n : ℝ) ≤
      ((2 * (5 : ℝ) ^ d) ^ (1 / 2 + β / (d : ℝ))) * B *
        ((n : ℝ) + 1) ^ (-(1 / 2 + β / (d : ℝ))) := by
  set α : ℝ := 1 / 2 + β / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα_pos : 0 < α := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set K : ℕ := (2 * N + 1) ^ d
  set m : ℕ := n + 1 - K
  have hm_ge : K ≤ m := by omega
  have hm1 : 1 ≤ m := (Nat.one_le_pow d (2 * N + 1) (by omega)).trans hm_ge
  have hsv := singularValue_le_of_rank_le_and_hilbertSchmidtNorm_sub T R hR_rank hm1 b hR_E
  rw [show K + (m - 1) = n by omega] at hsv
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hm_rpow : (m : ℝ) ^ (-1 / 2 : ℝ) ≤ (N : ℝ) ^ (-(d : ℝ) / 2) := by
    have hK_real_ge : (N : ℝ) ^ d ≤ (m : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega) d).trans hm_ge
    refine (Real.rpow_le_rpow_of_nonpos (pow_pos hN_pos d) hK_real_ge (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_mul hN_pos.le]; congr 1; ring
  have hn_upper : (n : ℝ) + 1 ≤ 2 * (5 : ℝ) ^ d * (N : ℝ) ^ d := by
    calc (n : ℝ) + 1 ≤ (2 * (5 * N) ^ d : ℕ) := by
          exact_mod_cast hhigh.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) d))
      _ = 2 * (5 : ℝ) ^ d * (N : ℝ) ^ d := by push_cast; rw [mul_pow]; ring
  have hN_decay : (N : ℝ) ^ (-(d * α)) ≤ ((2 * (5 : ℝ) ^ d) ^ α) * ((n : ℝ) + 1) ^ (-α) := by
    have h1 := Real.rpow_le_rpow hn1_pos.le hn_upper hα_pos.le
    rw [Real.mul_rpow (by positivity) (pow_nonneg hN_pos.le d),
      ← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_mul hN_pos.le] at h1
    have hinv := Real.rpow_le_rpow_of_nonpos
      (by positivity : 0 < ((2 * (5 : ℝ) ^ d) ^ α)⁻¹ * ((n : ℝ) + 1) ^ α)
      ((inv_mul_le_iff₀ (by positivity)).mpr h1) (by norm_num : (-1 : ℝ) ≤ 0)
    rwa [Real.rpow_neg_one, Real.rpow_neg_one, mul_inv, inv_inv,
      ← Real.rpow_neg hn1_pos.le, ← Real.rpow_neg hN_pos.le] at hinv
  have hexp_eq : -(d : ℝ) / 2 + (-β) = -(d * α) := by dsimp only [α]; field_simp [hd_pos.ne']; ring
  calc (T.singularValue n : ℝ)
      ≤ (B * (N : ℝ) ^ (-β)) * ((N : ℝ) ^ (-(d : ℝ) / 2)) :=
        hsv.trans (mul_le_mul hR_HS hm_rpow (by positivity) (by positivity))
    _ = B * (N : ℝ) ^ (-(d * α)) := by
        rw [mul_assoc, ← Real.rpow_add hN_pos, add_comm (-β), hexp_eq]
    _ ≤ ((2 * (5 : ℝ) ^ d) ^ α) * B * ((n : ℝ) + 1) ^ (-α) := by
        linarith [mul_le_mul_of_nonneg_left hN_decay hB]

/-- **Quantitative singular-value decay from polynomial finite-rank Hilbert–Schmidt tails**:
if $T \colon H_1 \to H_2$ has Hilbert–Schmidt norm $\le B_0$ and for every $N \ge 1$ admits an
approximant $R_N$ of rank $\le (2N + 1)^d$ ($d \ge 1$) with
$\|T - R_N\|_{\mathrm{HS}} \le B N^{-\beta}$ ($\beta \ge 0$), then for every $n \in \mathbb{N}$,
$s_n(T) \le (2 \cdot 5^d)^{1/2 + \beta / d} (B_0 + B) (n + 1)^{-(1/2 + \beta / d)}$. -/
theorem singularValue_le_of_rank_pow_hilbertSchmidt_tail
    {d : ℕ} (hd : 1 ≤ d) {β B₀ B : ℝ} (hβ : 0 ≤ β) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (T : H₁ →L[𝕜] H₂) {ι : Type*} (b : HilbertBasis ι 𝕜 H₁)
    (hT_E : T.hilbertSchmidtEnergy b ≠ ⊤) (hT_HS : T.hilbertSchmidtNorm ≤ B₀)
    (happrox : ∀ N : ℕ, 1 ≤ N → ∃ R : H₁ →L[𝕜] H₂,
      R.rank ≤ ((2 * N + 1) ^ d : ℕ) ∧ (T - R).hilbertSchmidtEnergy b ≠ ⊤ ∧
        (T - R).hilbertSchmidtNorm ≤ B * (N : ℝ) ^ (-β))
    (n : ℕ) :
    (T.singularValue n : ℝ) ≤
      ((2 * (5 : ℝ) ^ d) ^ (1 / 2 + β / (d : ℝ))) * (B₀ + B) *
        ((n : ℝ) + 1) ^ (-(1 / 2 + β / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hn_small : n + 1 < 2 * 3 ^ d
  · have hsv_B₀ : (T.singularValue n : ℝ) ≤ B₀ * ((n : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
      refine (singularValue_le_hilbertSchmidtNorm_div_sqrt T b hT_E n).trans ?_
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn1_pos.le, ← neg_div]
      exact mul_le_mul_of_nonneg_right hT_HS (Real.rpow_nonneg hn1_pos.le _)
    have hpow_cmp := rpow_neg_one_half_le_five_pow
      (le_add_of_nonneg_right (div_nonneg hβ hd_pos.le)) hn_small
    exact (hsv_B₀.trans (mul_le_mul (le_add_of_nonneg_right hB) hpow_cmp (by positivity)
      (add_nonneg hB₀ hB))).trans_eq (by ring)
  · obtain ⟨N, hN1, hlow, hhigh⟩ := nat_exists_pow_two_mul_three_pow_le hd (not_lt.mp hn_small)
    obtain ⟨R, hR_rank, hR_E, hR_HS⟩ := happrox N hN1
    refine (singularValue_le_of_large_index hd hN1 hβ hB T R b hlow hhigh hR_rank hR_E hR_HS).trans
      ?_
    have : B ≤ B₀ + B := le_add_of_nonneg_left hB₀; gcongr

/-- **Homogeneous singular-value decay for $n \ge 1$ when rank-$1$ constant mode is separated**:
if for every $N \in \mathbb{N}$ (including $N = 0$) there exists $R_N$ of rank $\le (2N + 1)^d$
with $\|T - R_N\|_{\mathrm{HS}} \le B (N + 1)^{-\beta}$, then for every $n \ge 1$,
$s_n(T) \le \sqrt{2}\, (2 \cdot 5^d)^{1/2 + \beta / d} B (n + 1)^{-(1/2 + \beta / d)}$. -/
theorem singularValue_le_of_rank_pow_hilbertSchmidt_tail_of_pos
    {d : ℕ} (hd : 1 ≤ d) {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (T : H₁ →L[𝕜] H₂) {ι : Type*} (b : HilbertBasis ι 𝕜 H₁)
    (happrox : ∀ N : ℕ, ∃ R : H₁ →L[𝕜] H₂,
      R.rank ≤ ((2 * N + 1) ^ d : ℕ) ∧ (T - R).hilbertSchmidtEnergy b ≠ ⊤ ∧
        (T - R).hilbertSchmidtNorm ≤ B * ((N : ℝ) + 1) ^ (-β))
    {n : ℕ} (hn : 1 ≤ n) :
    (T.singularValue n : ℝ) ≤
      Real.sqrt 2 * ((2 * (5 : ℝ) ^ d) ^ (1 / 2 + β / (d : ℝ))) * B *
        ((n : ℝ) + 1) ^ (-(1 / 2 + β / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hn_small : n + 1 < 2 * 3 ^ d
  · obtain ⟨R₀, hR₀_rank, hR₀_E, hR₀_HS⟩ := happrox 0
    simp only [mul_zero, zero_add, one_pow, Nat.cast_zero, Real.one_rpow, mul_one]
      at hR₀_rank hR₀_HS
    have hsv := singularValue_le_of_rank_le_and_hilbertSchmidtNorm_sub T R₀ hR₀_rank hn b hR₀_E
    rw [show 1 + (n - 1) = n by omega] at hsv
    have hsqrt : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ Real.sqrt 2 * ((n : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
      have hn_ge_half : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hn_ge_half (by norm_num)).trans_eq ?_
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div, Real.div_rpow zero_le_two hn1_pos.le,
        ← Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn1_pos.le, ← neg_div]
    have hpow_cmp := rpow_neg_one_half_le_five_pow
      (le_add_of_nonneg_right (div_nonneg hβ hd_pos.le)) hn_small
    exact (hsv.trans ((mul_le_mul hR₀_HS hsqrt (by positivity) hB).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_cmp (Real.sqrt_nonneg _)) hB)))
      |>.trans_eq (by ring)
  · obtain ⟨N, hN1, hlow, hhigh⟩ := nat_exists_pow_two_mul_three_pow_le hd (not_lt.mp hn_small)
    obtain ⟨R, hR_rank, hR_E, hR_HS⟩ := happrox N
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hR_HS' : (T - R).hilbertSchmidtNorm ≤ B * (N : ℝ) ^ (-β) :=
      hR_HS.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hN_pos (by linarith) (by linarith)) hB)
    have hlarge := singularValue_le_of_large_index hd hN1 hβ hB T R b hlow hhigh hR_rank hR_E hR_HS'
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt one_le_two
    exact (hlarge.trans ((one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right hsqrt2_ge1 (by positivity)))).trans_eq (by ring)

private theorem sum_dyadic_block_rpow_mul_singularValue_sq_le
    {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (T : H₁ →L[𝕜] H₂) {ι : Type*}
    (b : HilbertBasis ι 𝕜 H₁) (r : ℕ) (R : H₁ →L[𝕜] H₂)
    (hR_rank : R.rank ≤ (((2 * 2 ^ r + 1) ^ d : ℕ) : Cardinal))
    (hR_E : (T - R).hilbertSchmidtEnergy b ≠ ⊤) :
    ∑ k ∈ Finset.Ico ((2 * 2 ^ r + 1) ^ d : ℕ) ((2 * 2 ^ (r + 1) + 1) ^ d : ℕ),
        ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 ≤
      ((5 : ℝ) ^ d) ^ γ * (((2 : ℝ) ^ r) ^ (d : ℝ)) ^ γ * (T - R).hilbertSchmidtNorm ^ 2 := by
  set M : ℕ := (2 * 2 ^ r + 1) ^ d
  set M' : ℕ := (2 * 2 ^ (r + 1) + 1) ^ d
  have hupper_k : ∀ k ∈ Finset.Ico M M',
      ((k : ℝ) + 1) ^ γ ≤ ((5 : ℝ) ^ d) ^ γ * (((2 : ℝ) ^ r) ^ (d : ℝ)) ^ γ := fun k hk ↦ by
    have h5 : 2 * 2 ^ (r + 1) + 1 ≤ 5 * 2 ^ r := by
      have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      rw [pow_succ]; omega
    have hk_le : (k : ℝ) + 1 ≤ (5 : ℝ) ^ d * ((2 : ℝ) ^ r) ^ (d : ℝ) := by
      calc (k : ℝ) + 1 ≤ (M' : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
        _ ≤ ((5 * 2 ^ r) ^ d : ℕ) := by exact_mod_cast Nat.pow_le_pow_left h5 d
        _ = (5 : ℝ) ^ d * ((2 : ℝ) ^ r) ^ (d : ℝ) := by push_cast; rw [mul_pow, Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) hk_le hγ).trans_eq
      (Real.mul_rpow (by positivity) (by positivity))
  calc ∑ k ∈ Finset.Ico M M', ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2
      ≤ (((5 : ℝ) ^ d) ^ γ * (((2 : ℝ) ^ r) ^ (d : ℝ)) ^ γ) *
          ∑ j ∈ Finset.range (M' - M), (T.singularValue (M + j) : ℝ) ^ 2 := by
        rw [← Finset.sum_Ico_eq_sum_range (fun k ↦ (T.singularValue k : ℝ) ^ 2), Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hupper_k k hk) (sq_nonneg _)
    _ ≤ (((5 : ℝ) ^ d) ^ γ * (((2 : ℝ) ^ r) ^ (d : ℝ)) ^ γ) *
          ∑ j ∈ Finset.range (M' - M), ((T - R).singularValue j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀
          (T.singularValue _).coe_nonneg (singularValue_add_le_of_rank_le T R hR_rank j) 2)
          (by positivity)
    _ ≤ ((5 : ℝ) ^ d) ^ γ * (((2 : ℝ) ^ r) ^ (d : ℝ)) ^ γ * (T - R).hilbertSchmidtNorm ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_singularValue_sq_le_sq_hilbertSchmidtNorm (T - R) b hR_E _) (by positivity)

/-- **Weighted $\ell^2$ singular-value summability from dyadic Hilbert–Schmidt tails**:
if $T \colon H_1 \to H_2$ has finite Hilbert–Schmidt energy and for every $r \in \mathbb{N}$
admits an approximant $R_r$ of rank $\le (2 \cdot 2^r + 1)^d$ ($d \ge 1$) such that
$\sum_{r=0}^\infty 2^{2 r \beta} \|T - R_r\|_{\mathrm{HS}}^2 < \infty$ ($\beta \ge 0$), then
$\sum_{k=0}^\infty (k + 1)^{2 \beta / d} s_k(T)^2 < \infty$ with explicit quantitative bound. -/
theorem summable_rpow_mul_singularValue_sq_of_dyadic_hilbertSchmidt
    {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (T : H₁ →L[𝕜] H₂) {ι : Type*} (b : HilbertBasis ι 𝕜 H₁)
    (hT_E : T.hilbertSchmidtEnergy b ≠ ⊤)
    {E_tail : ℕ → ℝ} (hE_nonneg : ∀ r, 0 ≤ E_tail r)
    (hE_sum : Summable fun r : ℕ ↦ ((2 : ℝ) ^ r) ^ (2 * β) * E_tail r)
    (happrox : ∀ r : ℕ, ∃ R : H₁ →L[𝕜] H₂,
      R.rank ≤ ((2 * 2 ^ r + 1) ^ d : ℕ) ∧ (T - R).hilbertSchmidtEnergy b ≠ ⊤ ∧
        (T - R).hilbertSchmidtNorm ^ 2 ≤ E_tail r) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * β / (d : ℝ)) * (T.singularValue k : ℝ) ^ 2) ∧
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * β / (d : ℝ)) * (T.singularValue k : ℝ) ^ 2) ≤
        ((3 : ℝ) ^ d) ^ (2 * β / (d : ℝ)) * T.hilbertSchmidtNorm ^ 2 +
          ((5 : ℝ) ^ d) ^ (2 * β / (d : ℝ)) *
            ∑' r : ℕ, ((2 : ℝ) ^ r) ^ (2 * β) * E_tail r := by
  set γ : ℝ := 2 * β / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hγ : 0 ≤ γ := div_nonneg (mul_nonneg zero_le_two hβ) hd_pos.le
  set M : ℕ → ℕ := fun r ↦ (2 * 2 ^ r + 1) ^ d
  have hM_mono : StrictMono M := fun r s hrs ↦ by
    have := Nat.pow_lt_pow_right one_lt_two hrs
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  have hhead_le : ∑ k ∈ Finset.range (M 0), ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 ≤
      ((3 : ℝ) ^ d) ^ γ * T.hilbertSchmidtNorm ^ 2 := by
    refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left
        (sum_singularValue_sq_le_sq_hilbertSchmidtNorm T b hT_E _) (by positivity)))
    have hk_le : (k : ℝ) + 1 ≤ (3 : ℝ) ^ d := by
      have := Finset.mem_range.mp hk; simp only [M, pow_zero, mul_one] at this; exact_mod_cast this
    exact Real.rpow_le_rpow (by positivity) hk_le hγ
  have hblock_le : ∀ r : ℕ,
      ∑ k ∈ Finset.Ico (M r) (M (r + 1)), ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 ≤
        ((5 : ℝ) ^ d) ^ γ * (((2 : ℝ) ^ r) ^ (2 * β) * E_tail r) := fun r ↦ by
    obtain ⟨R, hR_rank, hR_E, hR_HS⟩ := happrox r
    have hexp : (((2 : ℝ) ^ r) ^ (d : ℝ)) ^ γ = ((2 : ℝ) ^ r) ^ (2 * β) := by
      rw [← Real.rpow_mul (by positivity), show (d : ℝ) * γ = 2 * β by
        dsimp only [γ]; field_simp [hd_pos.ne']]
    refine (sum_dyadic_block_rpow_mul_singularValue_sq_le hγ T b r R hR_rank hR_E).trans ?_
    rw [hexp, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hR_HS (by positivity)
  set B_tot : ℝ := ((3 : ℝ) ^ d) ^ γ * T.hilbertSchmidtNorm ^ 2 +
    ((5 : ℝ) ^ d) ^ γ * ∑' r : ℕ, ((2 : ℝ) ^ r) ^ (2 * β) * E_tail r
  have hpartial : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 ≤ B_tot := fun K ↦ by
    have htel : ∑ k ∈ Finset.range (M K), ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.range (M 0), ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 +
          ∑ r ∈ Finset.range K, ∑ k ∈ Finset.Ico (M r) (M (r + 1)),
            ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 := by
      induction K with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.range (M (m + 1)) =
            Finset.range (M m) ∪ Finset.Ico (M m) (M (m + 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          exact ⟨fun h ↦ (lt_or_ge x (M m)).imp_right fun hge ↦ ⟨hge, h⟩,
            fun h ↦ h.elim (fun hlt ↦ hlt.trans (hM_mono (Nat.lt_succ_self m))) And.right⟩
        have hdisj : Disjoint (Finset.range (M m)) (Finset.Ico (M m) (M (m + 1))) :=
          Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
            (Finset.mem_range.mp hx1).not_ge (Finset.mem_Ico.mp hx2).1
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ, ← add_assoc]
        exact add_le_add_left ih _
    have htsum_le := hE_sum.sum_le_tsum (Finset.range K) fun r _ ↦
      mul_nonneg (by positivity) (hE_nonneg r)
    calc ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.range (M K), ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hM_mono.id_le K))
            fun _ _ _ ↦ by positivity
      _ ≤ ((3 : ℝ) ^ d) ^ γ * T.hilbertSchmidtNorm ^ 2 +
            ∑ r ∈ Finset.range K, ((5 : ℝ) ^ d) ^ γ * (((2 : ℝ) ^ r) ^ (2 * β) * E_tail r) :=
          htel.trans (add_le_add hhead_le (Finset.sum_le_sum fun r _ ↦ hblock_le r))
      _ ≤ B_tot := by dsimp only [B_tot]; rw [← Finset.mul_sum]; gcongr
  have hsumm : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ γ * (T.singularValue k : ℝ) ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hpartial
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpartial⟩

/-- **Little-$o$ singular-value decay from weighted $\ell^2$ summability**: if $s_k \ge 0$ is
antitone and $\sum_{k=0}^\infty (k + 1)^\gamma s_k^2 < \infty$ ($\gamma \ge 0$), then
$(k + 1)^{1/2 + \gamma / 2} s_k \to 0$ as $k \to \infty$ AND for every $k \in \mathbb{N}$,
$(k + 1)^{1/2 + \gamma / 2} s_k \le 2^{(1 + \gamma) / 2}
  \bigl(\sum_{j=0}^\infty (j + 1)^\gamma s_j^2\bigr)^{1/2}$. -/
theorem tendsto_rpow_mul_antitone_zero_of_summable_sq {s : ℕ → ℝ}
    (hs_nonneg : ∀ k, 0 ≤ s k) (hs_anti : Antitone s) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsum : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ γ * s k ^ 2) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 / 2 + γ / 2) * s k) atTop (𝓝 0) ∧
      ∀ k : ℕ, ((k : ℝ) + 1) ^ (1 / 2 + γ / 2) * s k ≤
        (2 : ℝ) ^ ((1 + γ) / 2) *
          Real.sqrt (∑' j : ℕ, ((j : ℝ) + 1) ^ γ * s j ^ 2) := by
  have hblock : ∀ k : ℕ,
      (((k : ℝ) + 1) ^ (1 / 2 + γ / 2) * s k) ^ 2 ≤
        (2 : ℝ) ^ (1 + γ) * ∑ j ∈ Finset.Ico (k / 2) (k + 1), ((j : ℝ) + 1) ^ γ * s j ^ 2 := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcard : ((k : ℝ) + 1) / 2 ≤ (((k + 1) - k / 2 : ℕ) : ℝ) := by
      have : (k : ℝ) + 1 ≤ 2 * (((k + 1) - k / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ 2 * (k + 1 - k / 2))
      linarith
    have hj_low : ∀ j ∈ Finset.Ico (k / 2) (k + 1),
        (((k : ℝ) + 1) / 2) ^ γ * s k ^ 2 ≤ ((j : ℝ) + 1) ^ γ * s j ^ 2 := fun j hj ↦ by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have hj_real : ((k : ℝ) + 1) / 2 ≤ (j : ℝ) + 1 := by
        have : (k : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by
          exact_mod_cast (by omega : k + 1 ≤ 2 * (j + 1))
        linarith
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hj_real hγ)
        (pow_le_pow_left₀ (hs_nonneg k) (hs_anti (by omega)) 2) (sq_nonneg _) (by positivity)
    have hpow_split : (((k : ℝ) + 1) ^ (1 / 2 + γ / 2) * s k) ^ 2 =
        (2 : ℝ) ^ (1 + γ) * (((((k : ℝ) + 1) / 2) * (((k : ℝ) + 1) / 2) ^ γ) * s k ^ 2) := by
      have hdiv_pos : 0 < ((k : ℝ) + 1) / 2 := by positivity
      have hexp2 : (1 / 2 + γ / 2) * ((2 : ℕ) : ℝ) = 1 + γ := by push_cast; ring
      have h2mul : (k : ℝ) + 1 = 2 * (((k : ℝ) + 1) / 2) := (mul_div_cancel₀ _ two_ne_zero).symm
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hk1.le, hexp2]
      conv_lhs => rw [h2mul]
      rw [Real.mul_rpow zero_le_two hdiv_pos.le, Real.rpow_add hdiv_pos, Real.rpow_one, mul_assoc]
    calc (((k : ℝ) + 1) ^ (1 / 2 + γ / 2) * s k) ^ 2
        = (2 : ℝ) ^ (1 + γ) * (((((k : ℝ) + 1) / 2) * (((k : ℝ) + 1) / 2) ^ γ) * s k ^ 2) :=
          hpow_split
      _ ≤ (2 : ℝ) ^ (1 + γ) *
            ∑ _j ∈ Finset.Ico (k / 2) (k + 1), (((k : ℝ) + 1) / 2) ^ γ * s k ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc (((k : ℝ) + 1) / 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
      _ ≤ (2 : ℝ) ^ (1 + γ) * ∑ j ∈ Finset.Ico (k / 2) (k + 1), ((j : ℝ) + 1) ^ γ * s j ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj_low) (by positivity)
  constructor
  · set g : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (1 + γ) *
      ∑' i : ℕ, (((i + k / 2 : ℕ) : ℝ) + 1) ^ γ * s (i + k / 2) ^ 2
    have hsq_zero : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (1 / 2 + γ / 2) * s k) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (g := g) (fun _ ↦ sq_nonneg _) (fun k ↦ (hblock k).trans ?_) ?_
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hshift := hsum.comp_injective (add_left_injective (k / 2))
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl fun i _ ↦ by rw [add_comm (k / 2) i]]
        exact hshift.sum_le_tsum (Finset.range (k + 1 - k / 2)) fun _ _ ↦
          mul_nonneg (by positivity) (sq_nonneg _)
      · have hdiv2 : Tendsto (fun k : ℕ ↦ k / 2) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun a ha ↦ by omega⟩
        simpa [g, mul_zero] using
          ((tendsto_sum_nat_add (fun j : ℕ ↦ ((j : ℝ) + 1) ^ γ * s j ^ 2)).comp hdiv2).const_mul
            ((2 : ℝ) ^ (1 + γ))
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq_zero).congr fun k ↦
      Real.sqrt_sq (mul_nonneg (by positivity) (hs_nonneg k))
  · intro k
    have htsum_nonneg : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ γ * s j ^ 2 :=
      tsum_nonneg fun j ↦ mul_nonneg (by positivity) (sq_nonneg _)
    have hrhs_sq : ((2 : ℝ) ^ ((1 + γ) / 2) *
        Real.sqrt (∑' j : ℕ, ((j : ℝ) + 1) ^ γ * s j ^ 2)) ^ 2 =
        (2 : ℝ) ^ (1 + γ) * ∑' j : ℕ, ((j : ℝ) + 1) ^ γ * s j ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htsum_nonneg, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
        ← Real.rpow_mul zero_le_two]
      congr 2; push_cast; ring
    exact le_of_sq_le_sq (hrhs_sq ▸ (hblock k).trans (mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum (Finset.Ico (k / 2) (k + 1)) fun _ _ ↦
        mul_nonneg (by positivity) (sq_nonneg _)) (by positivity))) (by positivity)

end AbstractBirmanSolomyakTail

end ContinuousLinearMap

end
