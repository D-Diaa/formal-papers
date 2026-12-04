module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.TransferOperator

/-!
# Generalised Gauss–Kuzmin Rate Bounds and Explicit Lipschitz Contraction

This module defines the explicit rational Kuzmin–Lipschitz contraction constant
`GenContFract.genKuzminRate` (`θ_N`) for the normalized generalised Gauss–Kuzmin Markov operator
`GenContFract.genGaussMarkovOp N` (`N ≥ 1`) and proves sharp `1 / N`-scaling and Lipschitz
contraction estimates on `[0, 1]`:

- The rational contraction rate
  `θ_N = (N + 2) / (2 N (N + 1)) + 1 / (N + 1) ^ 3 + N / (2 (N + 1) (N + 2))` in `ℝ`
  (`GenContFract.genKuzminRate`) and bundled in `ℝ≥0` (`GenContFract.genKuzminRateNNReal`).
- Classical specialization `θ_1 = 23 / 24`, strict positivity `0 < θ_N`, strict `1 / N` scaling
  `θ_N < 1 / N`, and uniform sub-unit contraction `θ_N ≤ 23 / 24 < 1` for every `N ≥ 1`.
- Explicit one-step and `n`-fold Lipschitz contraction on `[0, 1]`, showing via Abel summation by
  parts and telescoping rational series majorants that `genGaussMarkovOp N` maps `K`-Lipschitz
  functions on `[0, 1]` to `(θ_N * K)`-Lipschitz functions on `[0, 1]`.

## Main declarations

- `GenContFract.genKuzminRate`, `GenContFract.genKuzminRateNNReal`: explicit Lipschitz contraction
  factor `θ_N` in `ℝ` and `ℝ≥0`.
- `GenContFract.genKuzminRate_one`, `GenContFract.genKuzminRateNNReal_one`: classical value
  `θ_1 = 23 / 24`.
- `GenContFract.genKuzminRate_lt_inv_natCast`,
  `GenContFract.genKuzminRate_le_twentyThree_div_twentyFour`,
  `GenContFract.genKuzminRate_lt_one`: strict `1 / N` scaling and uniform sub-unit bounds for
  `N ≥ 1`.
- `GenContFract.lipschitzOnWith_genGaussMarkovOp`,
  `GenContFract.lipschitzOnWith_iterate_genGaussMarkovOp`: explicit one-step and iterated Lipschitz
  contraction of `genGaussMarkovOp N` on `[0, 1]`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GenContFract

section Definitions

/-- Explicit rational Lipschitz contraction rate
`θ_N = (N + 2) / (2 N (N + 1)) + 1 / (N + 1) ^ 3 + N / (2 (N + 1) (N + 2))` of `genGaussMarkovOp N`
on `[0, 1]`. -/
noncomputable def genKuzminRate (N : ℕ) : ℝ :=
  ((N : ℝ) + 2) / (2 * (N : ℝ) * ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 1) ^ 3 +
    (N : ℝ) / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2))

/-- Definitional unfolding of `GenContFract.genKuzminRate`. -/
theorem genKuzminRate_def (N : ℕ) :
    genKuzminRate N =
      ((N : ℝ) + 2) / (2 * (N : ℝ) * ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 1) ^ 3 +
        (N : ℝ) / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by rfl

/-- Strict positivity of `genKuzminRate N` for every `N : ℕ`. -/
theorem genKuzminRate_pos (N : ℕ) : 0 < genKuzminRate N := by
  rw [genKuzminRate_def]
  have hpos : 0 < 1 / ((N : ℝ) + 1) ^ 3 := by positivity
  have h1 : 0 ≤ ((N : ℝ) + 2) / (2 * (N : ℝ) * ((N : ℝ) + 1)) := by positivity
  have h3 : 0 ≤ (N : ℝ) / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
  linarith

/-- Nonnegativity of `genKuzminRate N` for every `N : ℕ`. -/
theorem genKuzminRate_nonneg (N : ℕ) : 0 ≤ genKuzminRate N := (genKuzminRate_pos N).le

/-- Bundled `ℝ≥0` Lipschitz contraction constant `⟨genKuzminRate N, genKuzminRate_nonneg N⟩`. -/
noncomputable def genKuzminRateNNReal (N : ℕ) : ℝ≥0 :=
  ⟨genKuzminRate N, genKuzminRate_nonneg N⟩

/-- Definitional unfolding of `GenContFract.genKuzminRateNNReal`. -/
theorem genKuzminRateNNReal_def (N : ℕ) :
    genKuzminRateNNReal N = ⟨genKuzminRate N, genKuzminRate_nonneg N⟩ := by rfl

/-- Coercion of `genKuzminRateNNReal N` to `ℝ` equals `genKuzminRate N`. -/
@[simp, grind =]
theorem coe_genKuzminRateNNReal (N : ℕ) : (genKuzminRateNNReal N : ℝ) = genKuzminRate N := by rfl

end Definitions

section LipschitzContraction

/-- At `N = 1`, the explicit Lipschitz contraction constant equals `23 / 24`. -/
@[simp, grind =]
theorem genKuzminRate_one : genKuzminRate 1 = 23 / 24 := by rw [genKuzminRate_def]; norm_num

/-- At unit scale `N = 1`, `genKuzminRateNNReal 1 = 23 / 24`. -/
@[simp, grind =]
theorem genKuzminRateNNReal_one : genKuzminRateNNReal 1 = 23 / 24 := by ext; simp

/-- **Strict `1 / N` scaling bound**: for every integer `N ≥ 1`, `genKuzminRate N < 1 / N`. -/
theorem genKuzminRate_lt_inv_natCast {N : ℕ} (hN : 1 ≤ N) : genKuzminRate N < 1 / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsub : 1 / (N : ℝ) - genKuzminRate N =
      (2 * (N : ℝ) * ((N : ℝ) ^ 2 + (N : ℝ) - 1)) /
        (2 * (N : ℝ) * ((N : ℝ) + 1) ^ 3 * ((N : ℝ) + 2)) := by
    rw [genKuzminRate_def]; field_simp; ring
  have hdiff : 0 < 1 / (N : ℝ) - genKuzminRate N := by
    rw [hsub]; exact div_pos (by nlinarith) (by positivity)
  linarith

/-- Uniform sub-`23/24` contraction bound `genKuzminRate N ≤ 23 / 24` for all `N ≥ 1`. -/
theorem genKuzminRate_le_twentyThree_div_twentyFour {N : ℕ} (hN : 1 ≤ N) :
    genKuzminRate N ≤ 23 / 24 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · exact genKuzminRate_one.le
  · have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hinv : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2'
    linarith [genKuzminRate_lt_inv_natCast hN]

/-- Strict sub-unit contraction `genKuzminRate N < 1` for every `N ≥ 1`. -/
theorem genKuzminRate_lt_one {N : ℕ} (hN : 1 ≤ N) : genKuzminRate N < 1 :=
  (genKuzminRate_le_twentyThree_div_twentyFour hN).trans_lt (by norm_num)

private lemma sum_range_inv_mul_three_le {m : ℝ} (hm : 0 < m) (L : ℕ) :
    (∑ i ∈ Finset.range L, 1 / ((m + i) * (m + i + 1) * (m + i + 2))) ≤
      1 / (2 * m * (m + 1)) := by
  have hterm : ∀ i : ℕ, 1 / ((m + i) * (m + i + 1) * (m + i + 2)) =
      (1 / 2) * (1 / ((m + i) * (m + i + 1)) -
        1 / ((m + ((i + 1 : ℕ) : ℝ)) * (m + ((i + 1 : ℕ) : ℝ) + 1))) := fun i ↦ by
    have h1 : 0 < m + i := by positivity
    have h2 : 0 < m + i + 1 := by positivity
    have h3 : 0 < m + i + 2 := by positivity
    push_cast; field_simp; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_range_sub' (fun i : ℕ ↦ 1 / ((m + i) * (m + i + 1))) L, Nat.cast_zero, add_zero]
  have hnonneg : 0 ≤ 1 / ((m + L) * (m + L + 1)) := by positivity
  have hring : (1 / 2 : ℝ) * (1 / (m * (m + 1))) = 1 / (2 * m * (m + 1)) := by field_simp
  linarith

private lemma sum_range_abel_zero_head (δ v : ℕ → ℝ) (hδ0 : δ 0 = 0) :
    ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), (δ j - δ (j + 1)) * v j) =
      (∑ k ∈ Finset.range m, δ (k + 1) * (v (k + 1) - v k)) - δ (m + 1) * v m
  | 0 => by simp [hδ0]
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_abel_zero_head δ v hδ0 m, Finset.sum_range_succ]; ring

private lemma lipschitz_abs_sub_le {K : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzOnWith K u (Icc 0 1))
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    |u s - u t| ≤ (K : ℝ) * |s - t| := by
  simpa only [Real.dist_eq] using hu.dist_le_mul s hs t ht

private lemma lipschitz_first_sum_le {N : ℕ} (hN : 1 ≤ N) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1)) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (L : ℕ) :
    |∑ j ∈ Finset.range (L + 2),
        (((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) *
          (u ((N : ℝ) / ((N : ℝ) + j + x)) - u ((N : ℝ) / ((N : ℝ) + j + y)))| ≤
      (((N : ℝ) + 2) / (2 * (N : ℝ) * ((N : ℝ) + 1))) * (K : ℝ) * |x - y| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let z : ℕ → ℝ → ℝ := fun j t ↦ (N : ℝ) / ((N : ℝ) + j + t)
  let w : ℕ → ℝ := fun j ↦ ((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))
  have hz_diff : ∀ j : ℕ,
      |z j x - z j y| = (N : ℝ) * |x - y| / (((N : ℝ) + j + x) * ((N : ℝ) + j + y)) := fun j ↦ by
    have h1 : 0 < (N : ℝ) + j + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
    have h2 : 0 < (N : ℝ) + j + y := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) j]
    have hsub : z j x - z j y = (N : ℝ) * (y - x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + y)) := by
      dsimp only [z]; field_simp; ring
    rw [hsub, abs_div, abs_mul, abs_of_pos hNpos, abs_sub_comm, abs_of_pos (mul_pos h1 h2)]
  have hw0_term :
      |w 0 * (u (z 0 x) - u (z 0 y))| ≤ (1 / ((N : ℝ) * ((N : ℝ) + 1))) * ((K : ℝ) * |x - y|) := by
    have hw0 : 0 ≤ w 0 := div_nonneg (by linarith [hx.1])
      (mul_pos (by linarith [hx.1]) (by linarith [hx.1])).le
    have hlip0 := lipschitz_abs_sub_le hu (div_add_natCast_add_mem_Icc hN 0 hx)
      (div_add_natCast_add_mem_Icc hN 0 hy)
    rw [hz_diff 0] at hlip0
    have hw0_coef :
        w 0 * ((N : ℝ) / (((N : ℝ) + (0 : ℕ) + x) * ((N : ℝ) + (0 : ℕ) + y))) ≤
          1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      dsimp only [w]; push_cast; rw [add_zero]
      have hNx : 0 < (N : ℝ) + x := by linarith [hx.1]
      have hNy : 0 < (N : ℝ) + y := by linarith [hy.1]
      have hN1x : 0 < (N : ℝ) + 1 + x := by linarith [hx.1]
      have heq : (((N : ℝ) + x) / (((N : ℝ) + x) * ((N : ℝ) + 1 + x))) *
          ((N : ℝ) / (((N : ℝ) + x) * ((N : ℝ) + y))) =
            (N : ℝ) / (((N : ℝ) + x) * ((N : ℝ) + 1 + x) * ((N : ℝ) + y)) := by field_simp
      rw [heq, div_le_div_iff₀ (mul_pos (mul_pos hNx hN1x) hNy) (by positivity)]
      have hp : (N : ℝ) * ((N : ℝ) + 1) * (N : ℝ) ≤
          ((N : ℝ) + x) * ((N : ℝ) + 1 + x) * ((N : ℝ) + y) :=
        mul_le_mul (mul_le_mul (by linarith [hx.1]) (by linarith [hx.1]) (by positivity) hNx.le)
          (by linarith [hy.1]) (by positivity) (mul_nonneg hNx.le hN1x.le)
      linarith
    rw [abs_mul, abs_of_nonneg hw0]
    calc
      w 0 * |u (z 0 x) - u (z 0 y)|
          ≤ w 0 * ((K : ℝ) * ((N : ℝ) * |x - y| /
              (((N : ℝ) + (0 : ℕ) + x) * ((N : ℝ) + (0 : ℕ) + y)))) :=
            mul_le_mul_of_nonneg_left hlip0 hw0
      _ = (w 0 * ((N : ℝ) / (((N : ℝ) + (0 : ℕ) + x) * ((N : ℝ) + (0 : ℕ) + y)))) *
            ((K : ℝ) * |x - y|) := by ring
      _ ≤ (1 / ((N : ℝ) * ((N : ℝ) + 1))) * ((K : ℝ) * |x - y|) :=
            mul_le_mul_of_nonneg_right hw0_coef (mul_nonneg K.coe_nonneg (abs_nonneg _))
  have hwi_term : ∀ i : ℕ,
      |w (i + 1) * (u (z (i + 1) x) - u (z (i + 1) y))| ≤
        ((N : ℝ) * (1 / (((N : ℝ) + i) * ((N : ℝ) + i + 1) * ((N : ℝ) + i + 2)))) *
          ((K : ℝ) * |x - y|) := fun i ↦ by
    have hwi : 0 ≤ w (i + 1) := by
      dsimp only [w]; push_cast
      exact div_nonneg (by linarith [hx.1])
        (mul_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) i])
          (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) i])).le
    have hlipi := lipschitz_abs_sub_le hu (div_add_natCast_add_mem_Icc hN (i + 1) hx)
      (div_add_natCast_add_mem_Icc hN (i + 1) hy)
    rw [hz_diff (i + 1)] at hlipi
    have hwi_coef :
        w (i + 1) * ((N : ℝ) / (((N : ℝ) + (i + 1 : ℕ) + x) * ((N : ℝ) + (i + 1 : ℕ) + y))) ≤
          (N : ℝ) * (1 / (((N : ℝ) + i) * ((N : ℝ) + i + 1) * ((N : ℝ) + i + 2))) := by
      dsimp only [w]; push_cast
      have hd1 : 0 < (N : ℝ) + (i + 1) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) i]
      have hd2 : 0 < (N : ℝ) + (i + 1) + 1 + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) i]
      have hd3 : 0 < (N : ℝ) + (i + 1) + y := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) i]
      rw [mul_one_div, div_mul_div_comm,
        div_le_div_iff₀ (mul_pos (mul_pos hd1 hd2) (mul_pos hd1 hd3)) (by positivity)]
      have hp : ((N : ℝ) + x) * (((N : ℝ) + i) * ((N : ℝ) + i + 1) * ((N : ℝ) + i + 2)) ≤
          ((N : ℝ) + (i + 1) + x) * (((N : ℝ) + (i + 1) + y) *
            ((N : ℝ) + (i + 1) + x) * ((N : ℝ) + (i + 1) + 1 + x)) :=
        mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) i])
          (mul_le_mul (mul_le_mul (by linarith [hy.1]) (by linarith [hx.1])
            (by positivity) (by positivity)) (by linarith [hx.1]) (by positivity) (by positivity))
          (by positivity) (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) i])
      linarith [mul_le_mul_of_nonneg_left hp hNpos.le]
    rw [abs_mul, abs_of_nonneg hwi]
    calc
      w (i + 1) * |u (z (i + 1) x) - u (z (i + 1) y)|
          ≤ w (i + 1) * ((K : ℝ) * ((N : ℝ) * |x - y| /
              (((N : ℝ) + (i + 1 : ℕ) + x) * ((N : ℝ) + (i + 1 : ℕ) + y)))) :=
            mul_le_mul_of_nonneg_left hlipi hwi
      _ = (w (i + 1) * ((N : ℝ) / (((N : ℝ) + (i + 1 : ℕ) + x) * ((N : ℝ) + (i + 1 : ℕ) + y)))) *
            ((K : ℝ) * |x - y|) := by ring
      _ ≤ ((N : ℝ) * (1 / (((N : ℝ) + i) * ((N : ℝ) + i + 1) * ((N : ℝ) + i + 2)))) *
            ((K : ℝ) * |x - y|) :=
            mul_le_mul_of_nonneg_right hwi_coef (mul_nonneg K.coe_nonneg (abs_nonneg _))
  calc
    |∑ j ∈ Finset.range (L + 2), w j * (u (z j x) - u (z j y))|
        ≤ ∑ j ∈ Finset.range (L + 2), |w j * (u (z j x) - u (z j y))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = |w 0 * (u (z 0 x) - u (z 0 y))| +
          ∑ i ∈ Finset.range (L + 1), |w (i + 1) * (u (z (i + 1) x) - u (z (i + 1) y))| := by
          rw [Finset.sum_range_succ']; ring
    _ ≤ (1 / ((N : ℝ) * ((N : ℝ) + 1))) * ((K : ℝ) * |x - y|) +
          ((N : ℝ) * ∑ i ∈ Finset.range (L + 1),
            1 / (((N : ℝ) + i) * ((N : ℝ) + i + 1) * ((N : ℝ) + i + 2))) *
              ((K : ℝ) * |x - y|) := by
          refine add_le_add hw0_term ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ hwi_term i
    _ ≤ (1 / ((N : ℝ) * ((N : ℝ) + 1))) * ((K : ℝ) * |x - y|) +
          ((N : ℝ) * (1 / (2 * (N : ℝ) * ((N : ℝ) + 1)))) * ((K : ℝ) * |x - y|) := by
          gcongr; exact sum_range_inv_mul_three_le hNpos (L + 1)
    _ = (((N : ℝ) + 2) / (2 * (N : ℝ) * ((N : ℝ) + 1))) * (K : ℝ) * |x - y| := by field_simp; ring

private lemma lipschitz_second_sum_le {N : ℕ} (hN : 1 ≤ N) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1)) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (L : ℕ) :
    |∑ k ∈ Finset.range (L + 1),
        (((N : ℝ) + x) / ((N : ℝ) + (k + 1 : ℕ) + x) -
          ((N : ℝ) + y) / ((N : ℝ) + (k + 1 : ℕ) + y)) *
          (u ((N : ℝ) / ((N : ℝ) + (k + 1 : ℕ) + y)) - u ((N : ℝ) / ((N : ℝ) + k + y)))| ≤
      (1 / ((N : ℝ) + 1) ^ 3 + (N : ℝ) / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2))) *
        (K : ℝ) * |x - y| := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  let z : ℕ → ℝ := fun j ↦ (N : ℝ) / ((N : ℝ) + j + y)
  let δ : ℕ → ℝ := fun j ↦ ((N : ℝ) + x) / ((N : ℝ) + j + x) - ((N : ℝ) + y) / ((N : ℝ) + j + y)
  have hterm_le : ∀ k : ℕ,
      |δ (k + 1) * (u (z (k + 1)) - u (z k))| ≤
        (((k + 1 : ℕ) : ℝ) * (N : ℝ) / (((N : ℝ) + (k + 1 : ℕ)) ^ 3 * ((N : ℝ) + k))) *
          ((K : ℝ) * |x - y|) := fun k ↦ by
    have h1 : 0 < (N : ℝ) + (k + 1 : ℕ) + x := by
      push_cast; linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have h2 : 0 < (N : ℝ) + (k + 1 : ℕ) + y := by
      push_cast; linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
    have h3 : 0 < (N : ℝ) + k + y := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
    have hδ_abs : |δ (k + 1)| =
        ((k + 1 : ℕ) : ℝ) * |x - y| /
          (((N : ℝ) + (k + 1 : ℕ) + x) * ((N : ℝ) + (k + 1 : ℕ) + y)) := by
      have hδ_eq : δ (k + 1) =
          ((k + 1 : ℕ) : ℝ) * (x - y) /
            (((N : ℝ) + (k + 1 : ℕ) + x) * ((N : ℝ) + (k + 1 : ℕ) + y)) := by
        dsimp only [δ]; field_simp; ring
      rw [hδ_eq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (mul_pos h1 h2)]
    have hz_step :
        |z (k + 1) - z k| = (N : ℝ) / (((N : ℝ) + k + y) * ((N : ℝ) + (k + 1 : ℕ) + y)) := by
      have hsub : z (k + 1) - z k =
          -(N : ℝ) / (((N : ℝ) + k + y) * ((N : ℝ) + (k + 1 : ℕ) + y)) := by
        dsimp only [z]
        have h2' : (N : ℝ) + ((k : ℝ) + 1) + y ≠ 0 := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
        push_cast; field_simp; ring
      rw [hsub, abs_div, abs_neg, abs_of_pos hNpos, abs_of_pos (mul_pos h3 h2)]
    have hlipk := lipschitz_abs_sub_le hu (div_add_natCast_add_mem_Icc hN (k + 1) hy)
      (div_add_natCast_add_mem_Icc hN k hy)
    rw [hz_step] at hlipk
    have hden_le : (((N : ℝ) + (k + 1 : ℕ)) ^ 3 * ((N : ℝ) + k)) ≤
        (((N : ℝ) + (k + 1 : ℕ) + x) * ((N : ℝ) + (k + 1 : ℕ) + y)) *
          (((N : ℝ) + k + y) * ((N : ℝ) + (k + 1 : ℕ) + y)) := by
      have hpow : ((N : ℝ) + (k + 1 : ℕ)) ^ 3 * ((N : ℝ) + k) =
          (((N : ℝ) + (k + 1 : ℕ)) * ((N : ℝ) + (k + 1 : ℕ))) *
            (((N : ℝ) + k) * ((N : ℝ) + (k + 1 : ℕ))) := by ring
      rw [hpow]
      exact mul_le_mul
        (mul_le_mul (by linarith [hx.1]) (by linarith [hy.1]) (by positivity) (by positivity))
        (mul_le_mul (by linarith [hy.1]) (by linarith [hy.1]) (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hcoef :
        (((k + 1 : ℕ) : ℝ) * (N : ℝ)) /
            ((((N : ℝ) + (k + 1 : ℕ) + x) * ((N : ℝ) + (k + 1 : ℕ) + y)) *
              (((N : ℝ) + k + y) * ((N : ℝ) + (k + 1 : ℕ) + y))) ≤
          (((k + 1 : ℕ) : ℝ) * (N : ℝ)) / (((N : ℝ) + (k + 1 : ℕ)) ^ 3 * ((N : ℝ) + k)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    calc
      |δ (k + 1) * (u (z (k + 1)) - u (z k))|
          = |δ (k + 1)| * |u (z (k + 1)) - u (z k)| := abs_mul _ _
      _ ≤ |δ (k + 1)| *
            ((K : ℝ) * ((N : ℝ) / (((N : ℝ) + k + y) * ((N : ℝ) + (k + 1 : ℕ) + y)))) :=
            mul_le_mul_of_nonneg_left hlipk (abs_nonneg _)
      _ = ((((k + 1 : ℕ) : ℝ) * (N : ℝ)) /
            ((((N : ℝ) + (k + 1 : ℕ) + x) * ((N : ℝ) + (k + 1 : ℕ) + y)) *
              (((N : ℝ) + k + y) * ((N : ℝ) + (k + 1 : ℕ) + y)))) * ((K : ℝ) * |x - y|) := by
            rw [hδ_abs]; field_simp
      _ ≤ (((k + 1 : ℕ) : ℝ) * (N : ℝ) / (((N : ℝ) + (k + 1 : ℕ)) ^ 3 * ((N : ℝ) + k))) *
            ((K : ℝ) * |x - y|) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg K.coe_nonneg (abs_nonneg _))
  calc
    |∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1)) - u (z k))|
        ≤ ∑ k ∈ Finset.range (L + 1), |δ (k + 1) * (u (z (k + 1)) - u (z k))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (L + 1),
          (((k + 1 : ℕ) : ℝ) * (N : ℝ) / (((N : ℝ) + (k + 1 : ℕ)) ^ 3 * ((N : ℝ) + k))) *
            ((K : ℝ) * |x - y|) := Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = (1 / ((N : ℝ) + 1) ^ 3) * ((K : ℝ) * |x - y|) +
          ∑ i ∈ Finset.range L,
            (((i + 1 + 1 : ℕ) : ℝ) * (N : ℝ) /
              (((N : ℝ) + (i + 1 + 1 : ℕ)) ^ 3 * ((N : ℝ) + (i + 1 : ℕ)))) *
                ((K : ℝ) * |x - y|) := by
          rw [Finset.sum_range_succ', add_comm]
          congr 1; push_cast; field_simp; ring
    _ ≤ (1 / ((N : ℝ) + 1) ^ 3) * ((K : ℝ) * |x - y|) +
          ((N : ℝ) * ∑ i ∈ Finset.range L,
            1 / ((((N : ℝ) + 1) + i) * (((N : ℝ) + 1) + i + 1) * (((N : ℝ) + 1) + i + 2))) *
              ((K : ℝ) * |x - y|) := by
          refine add_le_add le_rfl ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg K.coe_nonneg (abs_nonneg _))
          push_cast
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hquad : ((i : ℝ) + 1 + 1) * ((N : ℝ) + 1 + i + 2) ≤ ((N : ℝ) + (i + 1 + 1)) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) i]
          have hcommon : 0 ≤ (N : ℝ) * (((N : ℝ) + (i + 1)) * ((N : ℝ) + (i + 1 + 1))) := by
            positivity
          linarith [mul_le_mul_of_nonneg_left hquad hcommon]
    _ ≤ (1 / ((N : ℝ) + 1) ^ 3) * ((K : ℝ) * |x - y|) +
          ((N : ℝ) * (1 / (2 * ((N : ℝ) + 1) * (((N : ℝ) + 1) + 1)))) * ((K : ℝ) * |x - y|) := by
          gcongr; exact sum_range_inv_mul_three_le (by positivity) L
    _ = (1 / ((N : ℝ) + 1) ^ 3 + (N : ℝ) / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2))) *
          (K : ℝ) * |x - y| := by ring

/-- **Explicit Lipschitz Contraction Theorem**: for every `N ≥ 1` and every `K`-Lipschitz function
`u : ℝ → ℝ` on `[0, 1]`, `genGaussMarkovOp N u` is `(genKuzminRateNNReal N * K)`-Lipschitz on
`[0, 1]`. -/
theorem lipschitzOnWith_genGaussMarkovOp {N : ℕ} (hN : 1 ≤ N) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc 0 1)) :
    LipschitzOnWith (genKuzminRateNNReal N * K) (genGaussMarkovOp N u) (Icc 0 1) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ |u 0| + K := fun t ht ↦ by
    have hlip := lipschitz_abs_sub_le hu ht ⟨le_rfl, zero_le_one⟩
    have ht1 : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    have hKt : (K : ℝ) * |t - 0| ≤ K := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 K.coe_nonneg
    linarith [abs_sub_abs_le_abs_sub (u t) (u 0)]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mul, coe_genKuzminRateNNReal]
  let z : ℕ → ℝ → ℝ := fun j t ↦ (N : ℝ) / ((N : ℝ) + j + t)
  let R : ℕ → ℝ → ℝ := fun j t ↦ ((N : ℝ) + t) / ((N : ℝ) + j + t)
  let w : ℕ → ℝ → ℝ := fun j t ↦ ((N : ℝ) + t) / (((N : ℝ) + j + t) * ((N : ℝ) + j + 1 + t))
  let δ : ℕ → ℝ := fun j ↦ R j x - R j y
  have hw_eq : ∀ (j : ℕ) {t : ℝ}, t ∈ Icc 0 1 → w j t = R j t - R (j + 1) t := fun j {t} ht ↦ by
    have h1 : 0 < (N : ℝ) + j + t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j]
    have h2 : (N : ℝ) + ((j : ℝ) + 1) + t ≠ 0 := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j]
    have h3 : (N : ℝ) + j + 1 + t ≠ 0 := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j]
    dsimp only [w, R]; push_cast; field_simp; ring
  have hδ0 : δ 0 = 0 := by
    have hNx : (N : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hNy : (N : ℝ) + y ≠ 0 := by linarith [hy.1]
    dsimp only [δ, R]; simp [div_self hNx, div_self hNy]
  set B : ℝ := |u 0| + K
  have hpart_bound : ∀ L : ℕ,
      |∑ j ∈ Finset.range (L + 2), (w j x * u (z j x) - w j y * u (z j y))| ≤
        (genKuzminRate N * (K : ℝ)) * |x - y| + (|x - y| * B) / ((L : ℝ) + 2) := fun L ↦ by
    have hsplit :
        (∑ j ∈ Finset.range (L + 2), (w j x * u (z j x) - w j y * u (z j y))) =
          (∑ j ∈ Finset.range (L + 2), w j x * (u (z j x) - u (z j y))) +
            ∑ j ∈ Finset.range (L + 2), (w j x - w j y) * u (z j y) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hw_diff : ∀ j : ℕ, w j x - w j y = δ j - δ (j + 1) := fun j ↦ by
      rw [hw_eq j hx, hw_eq j hy]; dsimp only [δ]; ring
    have habel : (∑ j ∈ Finset.range (L + 2), (w j x - w j y) * u (z j y)) =
        (∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1) y) - u (z k y))) -
          δ (L + 2) * u (z (L + 1) y) := by
      simp_rw [hw_diff]; exact sum_range_abel_zero_head δ (fun j ↦ u (z j y)) hδ0 (L + 1)
    have hS1 := lipschitz_first_sum_le hN hu hx hy L
    have hS2 := lipschitz_second_sum_le hN hu hx hy L
    have hbnd_rem : |δ (L + 2) * u (z (L + 1) y)| ≤ (|x - y| * B) / ((L : ℝ) + 2) := by
      have h1 : 0 < (N : ℝ) + (L + 2 : ℕ) + x := by
        push_cast; linarith [hx.1, Nat.cast_nonneg (α := ℝ) L]
      have h2 : 0 < (N : ℝ) + (L + 2 : ℕ) + y := by
        push_cast; linarith [hy.1, Nat.cast_nonneg (α := ℝ) L]
      have hδL : |δ (L + 2)| ≤ |x - y| / ((L : ℝ) + 2) := by
        have hδ_eq : δ (L + 2) =
            ((L + 2 : ℕ) : ℝ) * (x - y) /
              (((N : ℝ) + (L + 2 : ℕ) + x) * ((N : ℝ) + (L + 2 : ℕ) + y)) := by
          dsimp only [δ, R]; field_simp; ring
        have hL2 : 0 < (L : ℝ) + 2 := by positivity
        rw [hδ_eq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (mul_pos h1 h2),
          div_le_div_iff₀ (mul_pos h1 h2) hL2]
        push_cast
        have hp : ((L : ℝ) + 2) * ((L : ℝ) + 2) ≤
            ((N : ℝ) + ((L : ℝ) + 2) + x) * ((N : ℝ) + ((L : ℝ) + 2) + y) :=
          mul_le_mul (by linarith [hx.1]) (by linarith [hy.1]) hL2.le
            (by linarith [hx.1, hL2, hN1])
        linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (x - y))]
      calc
        |δ (L + 2) * u (z (L + 1) y)|
            = |δ (L + 2)| * |u (z (L + 1) y)| := abs_mul _ _
        _ ≤ (|x - y| / ((L : ℝ) + 2)) * B :=
              mul_le_mul hδL (hB _ (div_add_natCast_add_mem_Icc hN (L + 1) hy)) (abs_nonneg _)
                (div_nonneg (abs_nonneg _) (by positivity))
        _ = (|x - y| * B) / ((L : ℝ) + 2) := by ring
    rw [hsplit, habel, ← add_sub_assoc]
    have htri1 := abs_sub
      ((∑ j ∈ Finset.range (L + 2), w j x * (u (z j x) - u (z j y))) +
        ∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1) y) - u (z k y)))
      (δ (L + 2) * u (z (L + 1) y))
    have htri2 := abs_add_le
      (∑ j ∈ Finset.range (L + 2), w j x * (u (z j x) - u (z j y)))
      (∑ k ∈ Finset.range (L + 1), δ (k + 1) * (u (z (k + 1) y) - u (z k y)))
    have hrate_eq :
        (((N : ℝ) + 2) / (2 * (N : ℝ) * ((N : ℝ) + 1))) * (K : ℝ) * |x - y| +
          (1 / ((N : ℝ) + 1) ^ 3 + (N : ℝ) / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2))) *
            (K : ℝ) * |x - y| = (genKuzminRate N * (K : ℝ)) * |x - y| := by
      rw [genKuzminRate_def]; ring
    linarith
  have hconv_lhs :
      Tendsto (fun L : ℕ ↦ |∑ j ∈ Finset.range (L + 2), (w j x * u (z j x) - w j y * u (z j y))|)
        atTop (𝓝 |genGaussMarkovOp N u x - genGaussMarkovOp N u y|) := by
    rw [genGaussMarkovOp_apply, genGaussMarkovOp_apply]
    exact (((summable_genGaussMarkovOp_term hN hB hx).hasSum.sub
      (summable_genGaussMarkovOp_term hN hB hy).hasSum).tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 2)).abs
  have hconv_rhs :
      Tendsto (fun L : ℕ ↦ (genKuzminRate N * (K : ℝ)) * |x - y| + (|x - y| * B) / ((L : ℝ) + 2))
        atTop (𝓝 ((genKuzminRate N * (K : ℝ)) * |x - y|)) := by
    have hrem0 : Tendsto (fun L : ℕ ↦ (|x - y| * B) / ((L : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (genKuzminRate N * (K : ℝ)) * |x - y|)).add hrem0
  exact le_of_tendsto_of_tendsto hconv_lhs hconv_rhs (Eventually.of_forall hpart_bound)

/-- Geometric Lipschitz contraction for the `n`-th iterate `(genGaussMarkovOp N)^[n] u` on `[0, 1]`
(`1 ≤ N`). -/
theorem lipschitzOnWith_iterate_genGaussMarkovOp {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {K : ℝ≥0}
    {u : ℝ → ℝ} (hu : LipschitzOnWith K u (Icc 0 1)) :
    LipschitzOnWith (genKuzminRateNNReal N ^ n * K) ((genGaussMarkovOp N)^[n] u) (Icc 0 1) :=
  lipschitzOnWith_iterate_of_contract (fun _ _ hv ↦ lipschitzOnWith_genGaussMarkovOp hN hv) n hu

end LipschitzContraction

end GenContFract
