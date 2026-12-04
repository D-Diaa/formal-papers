module

public import PaperLib.NumberTheory.Kloosterman.HyperKloosterman
public import PaperLib.NumberTheory.LanglandsTrace.KloostermanZeta.DirichletSeries

import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Kloosterman Zeta Sharpness and Plancherel Hyper-Kloosterman Optimality

Counterexamples, separation witnesses, and exponent sharpness for Kloosterman zeta continuation and
Deligne's hyper-Kloosterman bound:

- Uncancelled divergence at $s = 3/4$ for $a(j) = j$, quadratic failure of linear modulus growth
  for $a(j) = j^2$, pointwise-vs-uniform separation via $a_k^{\mathrm{exp}}(j) = 2^{|k|}(-1)^j$,
  and an active positive witness $a_k^{\mathrm{poly}}(j) = (k + 1)(-1)^j$ satisfying polynomially
  uniform continuation.
- Maximum hyper-Kloosterman norm `AddChar.maxHyperKloostermanNorm`, Deligne's hyper-Kloosterman
  bound predicate `AddChar.SatisfiesDeligneHyperKloostermanBound`, Plancherel root-mean-square
  lower bounds, and prime-field optimality of the exponent $(k - 1)/2$.

## Main declarations

- `AutomorphicForm.hasLinearModulusGrowth_natCast`, `AutomorphicForm.not_hasLinearModulusGrowth_sq`,
  `AutomorphicForm.not_hasSubconvexKloostermanCancellation_natCast`,
  `AutomorphicForm.not_hasKloostermanZetaContinuation_natCast`,
  `AutomorphicForm.expAltKloostermanSeq`,
  `AutomorphicForm.hasSubconvexKloostermanCancellation_expAltKloostermanSeq`,
  `AutomorphicForm.hasKloostermanZetaContinuation_expAltKloostermanSeq`,
  `AutomorphicForm.not_hasPolyUniformKloostermanContinuation_expAltKloostermanSeq`,
  `AutomorphicForm.not_hasPolyUniformModulusGrowth_expAltKloostermanSeq`,
  `AutomorphicForm.not_hasPolyUniformSubconvexCancellation_expAltKloostermanSeq`,
  `AutomorphicForm.hasPolyUniformModulusGrowth_const_natCast`,
  `AutomorphicForm.not_hasPolyUniformSubconvexCancellation_const_natCast`,
  `AutomorphicForm.not_hasPolyUniformKloostermanContinuation_const_natCast`,
  `AutomorphicForm.polyAltKloostermanSeq`,
  `AutomorphicForm.hasPolyUniformKloostermanContinuation_polyAltKloostermanSeq`.
- `AddChar.maxHyperKloostermanNorm`, `AddChar.norm_hyperKloostermanSum_le_maxHyperKloostermanNorm`,
  `AddChar.maxHyperKloostermanNorm_nonneg`,
  `AddChar.exists_norm_hyperKloostermanSum_eq_maxHyperKloostermanNorm`,
  `AddChar.SatisfiesDeligneHyperKloostermanBound`,
  `AddChar.maxHyperKloostermanNorm_le_iff_satisfiesDeligne`,
  `AddChar.sqrt_three_div_two_mul_rpow_lt_sqrt_avg`, `AddChar.sqrt_avg_le_maxHyperKloostermanNorm`,
  `AddChar.sqrt_three_div_two_mul_rpow_lt_maxHyperKloostermanNorm`,
  `AddChar.sqrt_three_div_two_mul_rpow_lt_sqrt_avg_and_le_maxHyperKloostermanNorm`,
  `AddChar.exists_prime_gt_mul_rpow_maxHyperKloostermanNorm`.
-/

public section

open Complex Filter Finset
open scoped Topology

/-! ### 1. Uncancelled divergence, pointwise-vs-uniform separation, and positive witnesses -/

namespace AutomorphicForm

/-- The uncancelled sequence $a(j) = j$ satisfies `AutomorphicForm.HasLinearModulusGrowth`. -/
theorem hasLinearModulusGrowth_natCast : HasLinearModulusGrowth (fun j : ℕ ↦ (j : ℂ)) :=
  (hasLinearModulusGrowth_iff _).mpr ⟨1, zero_le_one, fun j _ ↦ by simp⟩

/-- The quadratic sequence $a(j) = j^2$ fails `AutomorphicForm.HasLinearModulusGrowth`. -/
theorem not_hasLinearModulusGrowth_sq : ¬ HasLinearModulusGrowth (fun j : ℕ ↦ ((j : ℂ) ^ 2)) := by
  rw [hasLinearModulusGrowth_iff]
  rintro ⟨B, -, hB⟩
  let j : ℕ := Nat.ceil B + 1
  have hj := hB j (by omega)
  rw [norm_pow, Complex.norm_natCast] at hj
  have hceil : B < (j : ℝ) := by dsimp only [j]; push_cast; linarith [Nat.le_ceil B]
  nlinarith [show (0 : ℝ) < (j : ℝ) by positivity]

/-- The uncancelled sequence $a(j) = j$ fails sub-convex Kloosterman cancellation. -/
theorem not_hasSubconvexKloostermanCancellation_natCast :
    ¬ HasSubconvexKloostermanCancellation (fun j : ℕ ↦ (j : ℂ)) := by
  rw [hasSubconvexKloostermanCancellation_iff]
  rintro ⟨δ, C, hδ0, _, hC, hsum⟩
  let m : ℕ := Nat.ceil (2 * C) + 2; let M : ℕ := m ^ 2
  have hm_pos : 0 < m := by omega
  have hM_pos : 0 < M := pow_pos hm_pos 2
  have hle := hsum M
  have hgauss : ((M : ℝ) ^ 2) / 2 ≤ ‖∑ j ∈ range M, ((j + 1 : ℕ) : ℂ)‖ := by
    rw [show ∑ j ∈ range M, ((j + 1 : ℕ) : ℂ) =
      ((∑ j ∈ range M, (j + 1) : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
    have hsum_nat : 2 * ∑ j ∈ range M, (j + 1) = M * (M + 1) := by
      clear hle hM_pos; induction M with | zero => simp | succ k ih => rw [sum_range_succ]; linarith
    have hsum_real : (2 : ℝ) * (∑ j ∈ range M, (j + 1) : ℕ) = (M : ℝ) * ((M : ℝ) + 1) := by
      exact_mod_cast hsum_nat
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hrpow : (M : ℝ) ^ ((3 : ℝ) / 2 - δ) ≤ (m : ℝ) ^ 3 := by
    calc (M : ℝ) ^ ((3 : ℝ) / 2 - δ)
      _ ≤ (M : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM_pos) (by linarith)
      _ = (m : ℝ) ^ 3 := by
          dsimp only [M]; rw [Nat.cast_pow, ← Real.rpow_two (m : ℝ),
            ← Real.rpow_mul (Nat.cast_nonneg m),
            show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hmC : 2 * C + 1 < (m : ℝ) := by
    have := Nat.le_ceil (2 * C); dsimp only [m]; push_cast; linarith
  have hM_eq : (M : ℝ) ^ 2 = (m : ℝ) ^ 4 := by dsimp only [M]; push_cast; ring
  have hcub : 0 < (m : ℝ) ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hrpow hC.le]

/-- The uncancelled sequence $a(j) = j$ fails `AutomorphicForm.HasKloostermanZetaContinuation` at
level $N = 1$. -/
theorem not_hasKloostermanZetaContinuation_natCast :
    ¬ HasKloostermanZetaContinuation 1 (fun j : ℕ ↦ (j : ℂ)) := by
  rw [hasKloostermanZetaContinuation_iff]
  rintro ⟨_, F, _, _, _, htend⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Metric.ball_mem_nhds (F (3 / 4)) zero_lt_one))
  let m : ℕ := max M₀ (Nat.ceil (‖F (3 / 4)‖ + 2) + 1); let M : ℕ := m ^ 2
  have hm_pos : 0 < m := by omega
  have hball : ‖kloostermanZetaPartialSum 1 (fun j ↦ (j : ℂ)) (3 / 4) M‖ < ‖F (3 / 4)‖ + 1 := by
    have hd := mem_ball_iff_norm.mp (hM₀ M (le_trans (le_max_left _ _)
      (Nat.le_self_pow two_ne_zero m)))
    linarith [norm_sub_norm_le
      (kloostermanZetaPartialSum 1 (fun j ↦ (j : ℂ)) (3 / 4) M) (F (3 / 4))]
  have hlower : (m : ℝ) ≤ (kloostermanZetaPartialSum 1 (fun j ↦ (j : ℂ)) (3 / 4) M).re := by
    rw [kloostermanZetaPartialSum_def, Complex.re_sum]
    have hre_sum : (∑ j ∈ range M, (kloostermanZetaTerm 1 (fun i ↦ (i : ℂ)) (3 / 4) j).re) =
        ∑ j ∈ range M, ((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := sum_congr rfl fun j _ ↦ by
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      rw [kloostermanZetaTerm_def, mul_one,
        show (-2 : ℂ) * (3 / 4 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hj_pos.le, ← Complex.ofReal_mul,
        Complex.ofReal_re, ← Real.rpow_add_one hj_pos.ne' (-3 / 2)]; congr 1; ring
    rw [hre_sum]
    calc (m : ℝ)
      _ = (M : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [M]; rw [Nat.cast_pow, ← Real.rpow_two (m : ℝ),
            ← Real.rpow_mul (Nat.cast_nonneg m), show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
            Real.rpow_two, Real.rpow_neg_one, sq, mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), mul_one]
      _ = ∑ _j ∈ range M, (M : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range M, ((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := sum_le_sum fun j hj ↦
          Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.succ_pos j))
            (by exact_mod_cast mem_range.mp hj) (by norm_num)
  have hm_gt : ‖F (3 / 4)‖ + 2 ≤ (m : ℝ) := by
    have h1 : ((Nat.ceil (‖F (3 / 4)‖ + 2) + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h1; linarith [Nat.le_ceil (‖F (3 / 4)‖ + 2)]
  linarith [Complex.re_le_norm (kloostermanZetaPartialSum 1 (fun j ↦ (j : ℂ)) (3 / 4) M)]

private lemma sum_neg_one_pow_succ_eq (n : ℕ) :
    ∑ m ∈ range n, (-1 : ℂ) ^ (m + 1) = if Even n then 0 else (-1 : ℂ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n'
    · simp
    · simp
    · have hpair : ∑ m ∈ range (n' + 2), (-1 : ℂ) ^ (m + 1) =
          ∑ m ∈ range n', (-1 : ℂ) ^ (m + 1) := by
        rw [sum_range_succ, sum_range_succ, pow_succ (-1 : ℂ) (n' + 1)]; ring
      have hev : Even (n' + 2) ↔ Even n' := by simp only [Nat.even_iff]; omega
      rw [hpair, ih n' (by omega), if_congr hev rfl rfl]

private lemma norm_sum_neg_one_pow_le_one (M : ℕ) : ‖∑ j ∈ range M, (-1 : ℂ) ^ (j + 1)‖ ≤ 1 := by
  rw [sum_neg_one_pow_succ_eq]; split_ifs <;> simp

private lemma norm_sum_alt_le_subconvex (M : ℕ) :
    ‖∑ m ∈ range M, (-1 : ℂ) ^ (m + 1)‖ ≤ 1 * (M : ℝ) ^ ((3 : ℝ) / 2 - 1 / 2) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [sum_range_zero, norm_zero]; positivity
  · rw [show ((3 : ℝ) / 2 - 1 / 2) = 1 by norm_num, Real.rpow_one, one_mul]
    exact (norm_sum_neg_one_pow_le_one M).trans (by exact_mod_cast Nat.pos_of_ne_zero hM0)

/-- Exponentially weighted alternating sequence $a_k^{\mathrm{exp}}(j) = 2^{|k|} (-1)^j$. -/
def expAltKloostermanSeq (k : ℤ) (j : ℕ) : ℂ := ((2 : ℂ) ^ k.natAbs) * (-1 : ℂ) ^ j

/-- Evaluation formula for `AutomorphicForm.expAltKloostermanSeq`. -/
@[simp, grind =]
theorem expAltKloostermanSeq_apply (k : ℤ) (j : ℕ) :
    expAltKloostermanSeq k j = ((2 : ℂ) ^ k.natAbs) * (-1 : ℂ) ^ j := by rfl

private lemma not_two_pow_le_poly {C A : ℝ}
    (h : ∀ m : ℕ, (2 : ℝ) ^ m ≤ C * (1 + (m : ℝ)) ^ A) : False := by
  have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ A / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    have hbase := tendsto_pow_const_div_const_pow_of_one_lt ⌈max A 0⌉₊ (by norm_num : (1 : ℝ) < 2)
    have hmul : Tendsto
        (fun m : ℕ ↦ (2 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ ⌈max A 0⌉₊ / (2 : ℝ) ^ (m + 1)))
        atTop (𝓝 0) := by simpa using (hbase.comp (tendsto_add_atTop_nat 1)).const_mul 2
    refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hmul
    have hrpow : ((m : ℝ) + 1) ^ A ≤ (((m + 1 : ℕ) : ℝ)) ^ ⌈max A 0⌉₊ := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
        ((le_max_left A 0).trans (Nat.le_ceil _))
    rw [_root_.pow_succ (2 : ℝ) m]
    exact (div_le_div_of_nonneg_right hrpow (by positivity)).trans_eq (by field_simp)
  let B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (inv_pos.mpr (mul_pos two_pos hB_pos))))
  have hdiv_ge : (1 : ℝ) ≤ B * (((m : ℝ) + 1) ^ A / (2 : ℝ) ^ m) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul, add_comm (m : ℝ) 1]
    exact (h m).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  have hdiv_lt : B * (((m : ℝ) + 1) ^ A / (2 : ℝ) ^ m) < 1 / 2 :=
    (mul_lt_mul_of_pos_left (hm m le_rfl) hB_pos).trans_eq (by field_simp [hB_pos.ne'])
  linarith

private lemma kloostermanZetaAbelSeries_alt_three_fourths_ne_zero :
    kloostermanZetaAbelSeries 1 (fun j : ℕ ↦ (-1 : ℂ) ^ j) (3 / 4) ≠ 0 := by
  let alt : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j
  have hsum_alt : Summable (kloostermanZetaAbelTerm alt (3 / 4)) :=
    (summable_kloostermanZetaAbelTerm (by norm_num) zero_lt_one norm_sum_alt_le_subconvex
      (by norm_num : (3 : ℝ) / 4 - (1 / 2) / 2 < (3 / 4 : ℂ).re)).of_norm
  have hcpow : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-2 * (3 / 4 : ℂ)) =
      ((((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := fun n ↦ by
    rw [show (-2 : ℂ) * (3 / 4 : ℂ) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
  have hre_nonpos : ∀ j : ℕ, (kloostermanZetaAbelTerm alt (3 / 4) j).re ≤ 0 := fun j ↦ by
    have hj_diff : 0 < ((j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) - ((j + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by positivity)
        (by exact_mod_cast Nat.lt_succ_self _) (by norm_num))
    rw [kloostermanZetaAbelTerm_def, sum_neg_one_pow_succ_eq (j + 1), hcpow j, hcpow (j + 1),
      ← Complex.ofReal_sub]
    split_ifs
    · simp
    · simp only [neg_one_mul, Complex.neg_re, Complex.ofReal_re]; linarith
  have hre0_neg : (kloostermanZetaAbelTerm alt (3 / 4) 0).re < 0 := by
    have hlt2 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(3 / 2 : ℝ) < 0)
    rw [kloostermanZetaAbelTerm_def, sum_range_one, hcpow 0, hcpow 1]
    dsimp only [alt]; norm_num at hlt2 ⊢; linarith
  intro h0; rw [kloostermanZetaAbelSeries_def, Nat.cast_one, Complex.one_cpow, one_mul] at h0
  have hre_sum : Summable (fun j : ℕ ↦ (kloostermanZetaAbelTerm alt (3 / 4) j).re) :=
    Complex.reCLM.summable hsum_alt
  have hre_eq := (Complex.re_tsum hsum_alt).symm.trans (by rw [h0, Complex.zero_re])
  rw [hre_sum.tsum_eq_zero_add] at hre_eq
  have htail : (∑' j : ℕ, (kloostermanZetaAbelTerm alt (3 / 4) (j + 1)).re) ≤ 0 :=
    tsum_nonpos fun j ↦ hre_nonpos (j + 1)
  linarith

/-- Positive witness: for every $k \in \mathbb{Z}$, $a_k^{\mathrm{exp}}(j) = 2^{|k|} (-1)^j$
satisfies `AutomorphicForm.HasSubconvexKloostermanCancellation`. -/
theorem hasSubconvexKloostermanCancellation_expAltKloostermanSeq (k : ℤ) :
    HasSubconvexKloostermanCancellation (expAltKloostermanSeq k) := by
  refine (hasSubconvexKloostermanCancellation_iff _).mpr
    ⟨1 / 2, (2 : ℝ) ^ k.natAbs, by norm_num, by norm_num, by positivity, fun M ↦ ?_⟩
  simp only [expAltKloostermanSeq_apply]
  rw [← mul_sum, norm_mul, norm_pow, Complex.norm_ofNat]
  simpa using mul_le_mul_of_nonneg_left (norm_sum_alt_le_subconvex M)
    (by positivity : (0 : ℝ) ≤ 2 ^ k.natAbs)

/-- For every $k \in \mathbb{Z}$, $a_k^{\mathrm{exp}}(j) = 2^{|k|} (-1)^j$ satisfies pointwise
`AutomorphicForm.HasKloostermanZetaContinuation` at $N = 1$. -/
theorem hasKloostermanZetaContinuation_expAltKloostermanSeq (k : ℤ) :
    HasKloostermanZetaContinuation 1 (expAltKloostermanSeq k) := by
  refine hasKloostermanZetaContinuation_of_subconvex zero_lt_one
    (hasLinearModulusGrowth_iff _ |>.mpr ⟨(2 : ℝ) ^ k.natAbs, by positivity, fun j hj ↦ ?_⟩)
    (hasSubconvexKloostermanCancellation_expAltKloostermanSeq k)
  rw [expAltKloostermanSeq_apply, norm_mul, norm_pow, Complex.norm_ofNat, norm_pow, norm_neg,
    norm_one, one_pow, mul_one]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hj)

/-- `AutomorphicForm.expAltKloostermanSeq` violates
`AutomorphicForm.HasPolyUniformKloostermanContinuation` at $N = 1$. -/
theorem not_hasPolyUniformKloostermanContinuation_expAltKloostermanSeq :
    ¬ HasPolyUniformKloostermanContinuation 1 expAltKloostermanSeq := by
  rw [hasPolyUniformKloostermanContinuation_iff]
  rintro ⟨_, C₁, A₁, F, _, _, _, _, _, htend, hpoly⟩
  let alt : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j; let L₀ : ℂ := kloostermanZetaAbelSeries 1 alt (3 / 4)
  have hL₀_pos : 0 < ‖L₀‖ := norm_pos_iff.mpr kloostermanZetaAbelSeries_alt_three_fourths_ne_zero
  have htend_alt : Tendsto (kloostermanZetaPartialSum 1 alt (3 / 4)) atTop (𝓝 L₀) :=
    tendsto_kloostermanZetaPartialSum_kloostermanZetaAbelSeries 1 (by norm_num) zero_lt_one
      norm_sum_alt_le_subconvex (by norm_num : (3 : ℝ) / 4 - (1 / 2) / 2 < (3 / 4 : ℂ).re)
  refine not_two_pow_le_poly (C := C₁ / ‖L₀‖) (A := A₁) fun m ↦ ?_
  have hpart : kloostermanZetaPartialSum 1 (expAltKloostermanSeq (m : ℤ)) (3 / 4) =
      fun M ↦ ((2 : ℂ) ^ m) * kloostermanZetaPartialSum 1 alt (3 / 4) M := by
    ext M; rw [kloostermanZetaPartialSum_def, kloostermanZetaPartialSum_def, mul_sum]
    exact sum_congr rfl fun j _ ↦ by
      rw [kloostermanZetaTerm_def, kloostermanZetaTerm_def, expAltKloostermanSeq_apply]
      dsimp only [alt]; rw [Int.natAbs_natCast]; ring
  have hFm : F (m : ℤ) (3 / 4) = ((2 : ℂ) ^ m) * L₀ :=
    tendsto_nhds_unique (hpart ▸ htend (m : ℤ)) (htend_alt.const_mul ((2 : ℂ) ^ m))
  have hb := hpoly (m : ℤ)
  rw [hFm, norm_mul, norm_pow, Complex.norm_ofNat, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hb
  rwa [div_mul_eq_mul_div, le_div_iff₀ hL₀_pos]

/-- `AutomorphicForm.expAltKloostermanSeq` fails `AutomorphicForm.HasPolyUniformModulusGrowth`. -/
theorem not_hasPolyUniformModulusGrowth_expAltKloostermanSeq :
    ¬ HasPolyUniformModulusGrowth expAltKloostermanSeq := by
  rw [hasPolyUniformModulusGrowth_iff]; rintro ⟨B, A₀, _, _, hB⟩
  exact not_two_pow_le_poly (C := B) (A := A₀) fun m ↦ by
    simpa [Int.natAbs_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using hB (m : ℤ) 1 le_rfl

/-- `AutomorphicForm.expAltKloostermanSeq` fails
`AutomorphicForm.HasPolyUniformSubconvexCancellation`. -/
theorem not_hasPolyUniformSubconvexCancellation_expAltKloostermanSeq :
    ¬ HasPolyUniformSubconvexCancellation expAltKloostermanSeq := by
  rw [hasPolyUniformSubconvexCancellation_iff]; rintro ⟨_, C, A, _, _, _, _, hsum⟩
  exact not_two_pow_le_poly (C := C) (A := A) fun m ↦ by
    simpa [Int.natAbs_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using hsum (m : ℤ) 1

/-- The frequency-constant linear family $a_k(j) = j$ satisfies
`AutomorphicForm.HasPolyUniformModulusGrowth`. -/
theorem hasPolyUniformModulusGrowth_const_natCast :
    HasPolyUniformModulusGrowth (fun (_ : ℤ) (j : ℕ) ↦ (j : ℂ)) :=
  (hasPolyUniformModulusGrowth_iff _).mpr ⟨1, 0, zero_le_one, le_rfl, fun _ j _ ↦ by simp⟩

/-- Separation witness: the frequency-constant linear family $a_k(j) = j$ satisfies
`AutomorphicForm.HasPolyUniformModulusGrowth` yet fails
`AutomorphicForm.HasPolyUniformSubconvexCancellation`. -/
theorem not_hasPolyUniformSubconvexCancellation_const_natCast :
    ¬ HasPolyUniformSubconvexCancellation (fun (_ : ℤ) (j : ℕ) ↦ (j : ℂ)) := by
  rw [hasPolyUniformSubconvexCancellation_iff]
  rintro ⟨δ, C, A, hδ0, hδ32, hC, _, hsum⟩
  exact not_hasSubconvexKloostermanCancellation_natCast
    ((hasSubconvexKloostermanCancellation_iff _).mpr
      ⟨δ, C, hδ0, hδ32, hC, fun M ↦ by simpa using hsum 0 M⟩)

/-- Separation witness: the frequency-constant linear family $a_k(j) = j$ satisfies
`AutomorphicForm.HasPolyUniformModulusGrowth` yet fails
`AutomorphicForm.HasPolyUniformKloostermanContinuation` at $N = 1$. -/
theorem not_hasPolyUniformKloostermanContinuation_const_natCast :
    ¬ HasPolyUniformKloostermanContinuation 1 (fun (_ : ℤ) (j : ℕ) ↦ (j : ℂ)) := by
  rw [hasPolyUniformKloostermanContinuation_iff]
  rintro ⟨σ₀, _, _, F, hσ₀, _, _, hdiff, heq, htend, _⟩
  exact not_hasKloostermanZetaContinuation_natCast
    ((hasKloostermanZetaContinuation_iff _ _).mpr ⟨σ₀, F 0, hσ₀, hdiff 0, heq 0, htend 0⟩)

/-- Polynomially weighted alternating sequence $a_k^{\mathrm{poly}}(j) = (k + 1)(-1)^j$. -/
def polyAltKloostermanSeq (k : ℤ) (j : ℕ) : ℂ := ((k : ℂ) + 1) * (-1 : ℂ) ^ j

/-- Evaluation formula for `AutomorphicForm.polyAltKloostermanSeq`. -/
@[simp, grind =]
theorem polyAltKloostermanSeq_apply (k : ℤ) (j : ℕ) :
    polyAltKloostermanSeq k j = ((k : ℂ) + 1) * (-1 : ℂ) ^ j := by rfl

/-- Active positive witness: `AutomorphicForm.polyAltKloostermanSeq` satisfies polynomially
uniform modulus growth, sub-convex cancellation, and continuation at $N = 1$. -/
theorem hasPolyUniformKloostermanContinuation_polyAltKloostermanSeq :
    HasPolyUniformModulusGrowth polyAltKloostermanSeq ∧
      HasPolyUniformSubconvexCancellation polyAltKloostermanSeq ∧
      HasPolyUniformKloostermanContinuation 1 polyAltKloostermanSeq := by
  have hlin : HasPolyUniformModulusGrowth polyAltKloostermanSeq := by
    rw [hasPolyUniformModulusGrowth_iff]
    refine ⟨1, 1, zero_le_one, zero_le_one, fun k j hj ↦ ?_⟩
    rw [polyAltKloostermanSeq_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Real.rpow_one, one_mul, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    have hk : |(k : ℝ) + 1| ≤ 1 + |(k : ℝ)| := (abs_add_le (k : ℝ) 1).trans_eq (by norm_num; ring)
    exact (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hj)).trans
      (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg j))
  have hsub : HasPolyUniformSubconvexCancellation polyAltKloostermanSeq := by
    rw [hasPolyUniformSubconvexCancellation_iff]
    refine ⟨1 / 2, 1, 1, by norm_num, by norm_num, zero_lt_one, zero_le_one, fun k M ↦ ?_⟩
    simp only [polyAltKloostermanSeq_apply]
    rw [← mul_sum, norm_mul, Real.rpow_one, one_mul,
      show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne M 0 with rfl | hM0
    · rw [sum_range_zero, norm_zero, mul_zero]; positivity
    · rw [show ((3 : ℝ) / 2 - 1 / 2) = 1 by norm_num, Real.rpow_one]
      have hk : |(k : ℝ) + 1| ≤ 1 + |(k : ℝ)| := (abs_add_le (k : ℝ) 1).trans_eq (by norm_num; ring)
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
      exact (mul_le_mul hk (norm_sum_neg_one_pow_le_one M) (norm_nonneg _) (by positivity)).trans
        (by rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hM1)
  exact ⟨hlin, hsub, hasPolyUniformKloostermanContinuation_of_subconvex zero_lt_one hlin hsub⟩

end AutomorphicForm

/-! ### 2. Plancherel $(k - 1)/2$ exponent sharpness for hyper-Kloosterman sums -/

namespace AddChar

section MaxHyperNormBasic

/-- Maximum hyper-Kloosterman norm
$M_k(E, \psi) = \max_{a \in E^\times} \|\mathrm{Kl}_k(\psi; a)\|$. -/
noncomputable def maxHyperKloostermanNorm (E : Type*) [Field E] [Fintype Eˣ]
    (k : ℕ) (ψ : AddChar E ℂ) : ℝ :=
  univ.sup' univ_nonempty fun a : Eˣ ↦ ‖hyperKloostermanSum ψ k a‖

/-- Defining supremum formula for `AddChar.maxHyperKloostermanNorm`. -/
theorem maxHyperKloostermanNorm_def (E : Type*) [Field E] [Fintype Eˣ] (k : ℕ) (ψ : AddChar E ℂ) :
    maxHyperKloostermanNorm E k ψ =
      univ.sup' univ_nonempty fun a : Eˣ ↦ ‖hyperKloostermanSum ψ k a‖ := by rfl

variable {E : Type*} [Field E] [Fintype Eˣ]

/-- Pointwise bound $\|\mathrm{Kl}_k(\psi; a)\| \le M_k(E, \psi)$ for every $a \in E^\times$. -/
theorem norm_hyperKloostermanSum_le_maxHyperKloostermanNorm (k : ℕ) (ψ : AddChar E ℂ) (a : Eˣ) :
    ‖hyperKloostermanSum ψ k a‖ ≤ maxHyperKloostermanNorm E k ψ := by
  rw [maxHyperKloostermanNorm_def]
  exact le_sup' (fun b : Eˣ ↦ ‖hyperKloostermanSum ψ k b‖) (mem_univ a)

/-- Nonnegativity $0 \le M_k(E, \psi)$ of `AddChar.maxHyperKloostermanNorm`. -/
theorem maxHyperKloostermanNorm_nonneg (k : ℕ) (ψ : AddChar E ℂ) :
    0 ≤ maxHyperKloostermanNorm E k ψ :=
  (norm_nonneg _).trans (norm_hyperKloostermanSum_le_maxHyperKloostermanNorm k ψ 1)

/-- Attainment of `AddChar.maxHyperKloostermanNorm` at some unit $a \in E^\times$. -/
theorem exists_norm_hyperKloostermanSum_eq_maxHyperKloostermanNorm (k : ℕ) (ψ : AddChar E ℂ) :
    ∃ a : Eˣ, ‖hyperKloostermanSum ψ k a‖ = maxHyperKloostermanNorm E k ψ := by
  rw [maxHyperKloostermanNorm_def]
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (fun b : Eˣ ↦ ‖hyperKloostermanSum ψ k b‖)
  exact ⟨a, ha.symm⟩

end MaxHyperNormBasic

section FiniteFieldCard

variable {E : Type*} [Field E] [Fintype E]

/-- Strict algebraic lower bound
$\frac{\sqrt{3}}{2}|E|^{(k - 1)/2} < \sqrt{((|E| - 2)|E|^k + 1) / (|E| - 1)^2}$ when $|E| \ge 3$
and $k \ge 1$. -/
theorem sqrt_three_div_two_mul_rpow_lt_sqrt_avg (hcard : 3 ≤ Fintype.card E) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt 3 / 2 * (Fintype.card E : ℝ) ^ (((k : ℝ) - 1) / 2) <
      Real.sqrt ((((Fintype.card E : ℝ) - 2) * (Fintype.card E : ℝ) ^ k + 1) /
        ((Fintype.card E : ℝ) - 1) ^ 2) := by
  let Q : ℝ := (Fintype.card E : ℝ)
  have hQ : (3 : ℝ) ≤ Q := by simpa [Q] using (Nat.cast_le (α := ℝ)).mpr hcard
  have hQ0 : 0 < Q := by linarith
  have hpow_sq : (Q ^ (((k : ℝ) - 1) / 2)) ^ 2 = Q ^ (k - 1) := by
    rw [← Real.rpow_natCast (Q ^ _) 2, ← Real.rpow_mul hQ0.le,
      show ((k : ℝ) - 1) / 2 * (2 : ℕ) = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk]; push_cast; ring,
      Real.rpow_natCast]
  have hlt : (3 / 4 : ℝ) * Q ^ (k - 1) < ((Q - 2) * Q ^ k + 1) / (Q - 1) ^ 2 := by
    rw [lt_div_iff₀ (by nlinarith : 0 < (Q - 1) ^ 2)]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ' Q m]
    have hmul : (3 / 4 : ℝ) * Q ^ m * (Q - 1) ^ 2 ≤ (Q - 2) * (Q * Q ^ m) := by
      calc (3 / 4 : ℝ) * Q ^ m * (Q - 1) ^ 2
        _ = Q ^ m * ((3 / 4 : ℝ) * (Q - 1) ^ 2) := by ring
        _ ≤ Q ^ m * ((Q - 2) * Q) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hQ0.le m)
        _ = (Q - 2) * (Q * Q ^ m) := by ring
    linarith
  change Real.sqrt 3 / 2 * Q ^ (((k : ℝ) - 1) / 2) < Real.sqrt (((Q - 2) * Q ^ k + 1) / (Q - 1) ^ 2)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 / 2 * Q ^ (((k : ℝ) - 1) / 2))]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rwa [mul_pow, div_pow, Real.sq_sqrt (by norm_num), hpow_sq,
    show (3 : ℝ) / 2 ^ 2 = 3 / 4 by norm_num]

end FiniteFieldCard

section MaxHyperKloostermanNorm

/-- Predicate asserting that $(E, k, \psi)$ satisfies Deligne's hyper-Kloosterman bound
$\|\mathrm{Kl}_k(\psi; a)\| \le k\,|E|^{(k - 1)/2}$ for all $a \in E^\times$. -/
def SatisfiesDeligneHyperKloostermanBound (E : Type*) [Field E] [Fintype E] [Fintype Eˣ]
    (k : ℕ) (ψ : AddChar E ℂ) : Prop :=
  ∀ a : Eˣ, ‖hyperKloostermanSum ψ k a‖ ≤ (k : ℝ) * (Fintype.card E : ℝ) ^ (((k : ℝ) - 1) / 2)

/-- Defining equality for `AddChar.SatisfiesDeligneHyperKloostermanBound`. -/
theorem satisfiesDeligneHyperKloostermanBound_def (E : Type*) [Field E] [Fintype E] [Fintype Eˣ]
    (k : ℕ) (ψ : AddChar E ℂ) :
    SatisfiesDeligneHyperKloostermanBound E k ψ =
      ∀ a : Eˣ, ‖hyperKloostermanSum ψ k a‖ ≤
        (k : ℝ) * (Fintype.card E : ℝ) ^ (((k : ℝ) - 1) / 2) := by rfl

variable {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]

/-- Equivalence characterization of `AddChar.SatisfiesDeligneHyperKloostermanBound`. -/
@[simp, grind =]
theorem satisfiesDeligneHyperKloostermanBound_iff (k : ℕ) (ψ : AddChar E ℂ) :
    SatisfiesDeligneHyperKloostermanBound E k ψ ↔
      ∀ a : Eˣ, ‖hyperKloostermanSum ψ k a‖ ≤
        (k : ℝ) * (Fintype.card E : ℝ) ^ (((k : ℝ) - 1) / 2) := by rfl

/-- Characterization of `AddChar.SatisfiesDeligneHyperKloostermanBound` via
`AddChar.maxHyperKloostermanNorm`. -/
theorem maxHyperKloostermanNorm_le_iff_satisfiesDeligne (k : ℕ) (ψ : AddChar E ℂ) :
    maxHyperKloostermanNorm E k ψ ≤ (k : ℝ) * (Fintype.card E : ℝ) ^ (((k : ℝ) - 1) / 2) ↔
      SatisfiesDeligneHyperKloostermanBound E k ψ := by
  rw [maxHyperKloostermanNorm_def, sup'_le_iff, satisfiesDeligneHyperKloostermanBound_iff]
  exact ⟨fun h a ↦ h a (mem_univ a), fun h a _ ↦ h a⟩

/-- Plancherel root-mean-square lower bound
$\sqrt{((|E| - 2)|E|^k + 1) / (|E| - 1)^2} \le M_k(E, \psi)$ for nontrivial $\psi \ne 1$. -/
theorem sqrt_avg_le_maxHyperKloostermanNorm {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (k : ℕ) :
    Real.sqrt ((((Fintype.card E : ℝ) - 2) * (Fintype.card E : ℝ) ^ k + 1) /
      ((Fintype.card E : ℝ) - 1) ^ 2) ≤ maxHyperKloostermanNorm E k ψ := by
  have hQ2 : (2 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := E)
  have hQm1 : (0 : ℝ) < (Fintype.card E : ℝ) - 1 := by linarith
  have hcard_u : Fintype.card Eˣ = Fintype.card E - 1 := by
    classical convert Fintype.card_units (α := E)
  have hsum_le : (∑ a : Eˣ, ‖hyperKloostermanSum ψ k a‖ ^ 2) ≤
      ((Fintype.card E : ℝ) - 1) * maxHyperKloostermanNorm E k ψ ^ 2 := by
    calc (∑ a : Eˣ, ‖hyperKloostermanSum ψ k a‖ ^ 2)
      _ ≤ ∑ _a : Eˣ, maxHyperKloostermanNorm E k ψ ^ 2 := sum_le_sum fun a _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_hyperKloostermanSum_le_maxHyperKloostermanNorm k ψ a) 2
      _ = ((Fintype.card E : ℝ) - 1) * maxHyperKloostermanNorm E k ψ ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul, hcard_u, Nat.cast_sub Fintype.card_pos,
            Nat.cast_one]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hQm1.le,
    ← sqrt_avg_norm_hyperKloostermanSum_sq_eq hψ k]
  exact Real.sqrt_le_iff.mpr ⟨maxHyperKloostermanNorm_nonneg k ψ,
    (div_le_iff₀ hQm1).mpr (mul_comm _ ((Fintype.card E : ℝ) - 1) ▸ hsum_le)⟩

/-- Strict Plancherel lower bound $\frac{\sqrt{3}}{2}|E|^{(k - 1)/2} < M_k(E, \psi)$ for any finite
field $E$ with $|E| \ge 3$, $k \ge 1$, and nontrivial $\psi \ne 1$. -/
theorem sqrt_three_div_two_mul_rpow_lt_maxHyperKloostermanNorm (hcard : 3 ≤ Fintype.card E)
    {k : ℕ} (hk : 1 ≤ k) {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) :
    Real.sqrt 3 / 2 * (Fintype.card E : ℝ) ^ (((k : ℝ) - 1) / 2) <
      maxHyperKloostermanNorm E k ψ :=
  (sqrt_three_div_two_mul_rpow_lt_sqrt_avg hcard hk).trans_le
    (sqrt_avg_le_maxHyperKloostermanNorm hψ k)

/-- Combined two-step Plancherel sharpness chain for $|E| \ge 3$, $k \ge 1$, and $\psi \ne 1$. -/
theorem sqrt_three_div_two_mul_rpow_lt_sqrt_avg_and_le_maxHyperKloostermanNorm
    (hcard : 3 ≤ Fintype.card E) {k : ℕ} (hk : 1 ≤ k) {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) :
    Real.sqrt 3 / 2 * (Fintype.card E : ℝ) ^ (((k : ℝ) - 1) / 2) <
        Real.sqrt ((((Fintype.card E : ℝ) - 2) * (Fintype.card E : ℝ) ^ k + 1) /
          ((Fintype.card E : ℝ) - 1) ^ 2) ∧
      Real.sqrt ((((Fintype.card E : ℝ) - 2) * (Fintype.card E : ℝ) ^ k + 1) /
          ((Fintype.card E : ℝ) - 1) ^ 2) ≤
        maxHyperKloostermanNorm E k ψ :=
  ⟨sqrt_three_div_two_mul_rpow_lt_sqrt_avg hcard hk, sqrt_avg_le_maxHyperKloostermanNorm hψ k⟩

end MaxHyperKloostermanNorm

/-- Prime-field optimality of $(k - 1)/2$: for every $k \ge 1$, $\theta < (k - 1)/2$, and
$C \in \mathbb{R}$, there exists a prime $p$ with $M_k(\mathbb{F}_p, \psi_p) > C p^\theta$. -/
theorem exists_prime_gt_mul_rpow_maxHyperKloostermanNorm {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ < ((k : ℝ) - 1) / 2) (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      C * (p : ℝ) ^ θ < maxHyperKloostermanNorm (ZMod p) k ZMod.stdAddChar := by
  let δ : ℝ := ((k : ℝ) - 1) / 2 - θ
  have hδ : 0 < δ := sub_pos.mpr hθ
  let B : ℝ := max 1 (C / (Real.sqrt 3 / 2))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 3 (B ^ (1 / δ)))
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes N
  let hp : Fact p.Prime := ⟨hp_prime⟩
  have hp3 : 3 ≤ p := by
    have : 3 ≤ N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN).le
    omega
  have hpl := sqrt_three_div_two_mul_rpow_lt_maxHyperKloostermanNorm (E := ZMod p)
    (by rw [ZMod.card p]; exact hp3) hk (IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar p))
  rw [ZMod.card p] at hpl
  have hs3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hp_rpow : C / (Real.sqrt 3 / 2) < (p : ℝ) ^ δ := by
    have hlt_p : B ^ (1 / δ) < (p : ℝ) :=
      (lt_of_le_of_lt (le_max_right _ _) hN).trans_le (by exact_mod_cast hpN)
    calc C / (Real.sqrt 3 / 2)
      _ ≤ B := le_max_right _ _
      _ = (B ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ < (p : ℝ) ^ δ := Real.rpow_lt_rpow (by positivity) hlt_p hδ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hdom : C * (p : ℝ) ^ θ < Real.sqrt 3 / 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    calc C * (p : ℝ) ^ θ
      _ < (Real.sqrt 3 / 2 * (p : ℝ) ^ δ) * (p : ℝ) ^ θ :=
          mul_lt_mul_of_pos_right (by linarith [(div_lt_iff₀ hs3).mp hp_rpow])
            (Real.rpow_pos_of_pos hp_pos θ)
      _ = Real.sqrt 3 / 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hp_pos, show δ + θ = ((k : ℝ) - 1) / 2 by dsimp [δ]; ring]
  exact ⟨p, hp, hdom.trans hpl⟩

end AddChar

end
