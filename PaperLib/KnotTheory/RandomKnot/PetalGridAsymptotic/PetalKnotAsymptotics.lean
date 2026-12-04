module

public import PaperLib.KnotTheory.RandomKnot.PetalGridAsymptotic.PetalGridKnotting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Petal Symmetries, Minimal Petal-Number Obstructions, and WLLN Asymptotics

This module extends the combinatorial Even-Zohar–Hass–Linial–Nowik petal permutation model and
planar grid diagram asymptotics with:

1. **Petal permutation symmetries**: height-reversal mirror reflection `mirrorPetal` and
   strand-index orientation reversal `reversePetal`, their involutive equivalences
   `mirrorPetalEquiv` and `reversePetalEquiv`, exact crossing-sign transformations
   `petalCrossingSign_mirrorPetal` and `petalCrossingSign_reversePetal`, and exact minimal
   petal-number obstructions (`no_nonzero_c2_petal_of_le_one`,
   `no_neg_or_ge_two_c2_petal_of_le_two`, and minimal strand counts `5` for the trefoil and `7`
   for the figure-eight and `(3, 4)` torus knots).
2. **Second moments and Weak Law of Large Numbers**: the uniform second moment
   `uniformPetalSecondMomentC2`, variance decomposition
   `uniformPetalVarC2_eq_secondMoment_sub_mean_sq`, exact values at `n = 0, 1, 2`, the Weak Law of
   Large Numbers `petalBandSum_wlln` for arbitrary order `n`, and strict asymptotic positivity of
   `chainVassilievC2` (`petalBandSum_nonposC2_tendsto_zero`, `petalBandSum_posC2_tendsto_one`).
3. **Unified Frisch–Wasserman–Delbrück / Kesten exponential decay limits**: convergence
   `Tendsto ... atTop (𝓝 0)` across general random crossing chains, binary crossing chains,
   petal band-sum chains, and planar grid chains.

All proofs rely solely on standard Lean axioms.
-/

namespace PaperLib.KnotTheory.RandomKnot

open scoped PaperLib.KnotTheory.RandomKnot

public section

/-! ### Section 1: Petal Permutation Symmetries and Minimal Petal-Number Obstructions -/

/-- Mirror reflection of a `(2 * n + 1)`-strand petal permutation knot, reversing the vertical
height ordering of the strands via `Fin.revPerm`. -/
def mirrorPetal {n : ℕ} (K : PetalPermutationKnot n) : PetalPermutationKnot n :=
  ⟨Fin.revPerm * K.perm⟩

theorem mirrorPetal_def {n : ℕ} (K : PetalPermutationKnot n) :
    mirrorPetal K = ⟨Fin.revPerm * K.perm⟩ := by rfl

@[simp]
theorem mirrorPetal_perm_apply {n : ℕ} (K : PetalPermutationKnot n) (i : Fin (2 * n + 1)) :
    (mirrorPetal K).perm i = (K.perm i).rev := by
  rw [mirrorPetal_def]
  simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]

@[simp]
theorem mirrorPetal_mirrorPetal {n : ℕ} (K : PetalPermutationKnot n) :
    mirrorPetal (mirrorPetal K) = K := by
  ext i
  simp [mirrorPetal_perm_apply, Fin.rev_rev]

/-- Orientation reversal of a `(2 * n + 1)`-strand petal permutation knot, reversing the cyclic
strand ordering via `Fin.revPerm`. -/
def reversePetal {n : ℕ} (K : PetalPermutationKnot n) : PetalPermutationKnot n :=
  ⟨K.perm * Fin.revPerm⟩

theorem reversePetal_def {n : ℕ} (K : PetalPermutationKnot n) :
    reversePetal K = ⟨K.perm * Fin.revPerm⟩ := by rfl

@[simp]
theorem reversePetal_perm_apply {n : ℕ} (K : PetalPermutationKnot n) (i : Fin (2 * n + 1)) :
    (reversePetal K).perm i = K.perm i.rev := by
  rw [reversePetal_def]
  simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]

@[simp]
theorem reversePetal_reversePetal {n : ℕ} (K : PetalPermutationKnot n) :
    reversePetal (reversePetal K) = K := by
  ext i
  simp [reversePetal_perm_apply, Fin.rev_rev]

/-- Mirror reflection and orientation reversal commute on `PetalPermutationKnot n`. -/
theorem mirrorPetal_reversePetal {n : ℕ} (K : PetalPermutationKnot n) :
    mirrorPetal (reversePetal K) = reversePetal (mirrorPetal K) := by
  ext i
  simp [mirrorPetal_perm_apply, reversePetal_perm_apply]

/-- Mirror reflection as an involutive equivalence on `PetalPermutationKnot n`. -/
def mirrorPetalEquiv (n : ℕ) : PetalPermutationKnot n ≃ PetalPermutationKnot n where
  toFun := mirrorPetal
  invFun := mirrorPetal
  left_inv := mirrorPetal_mirrorPetal
  right_inv := mirrorPetal_mirrorPetal

@[simp]
theorem mirrorPetalEquiv_apply {n : ℕ} (K : PetalPermutationKnot n) :
    mirrorPetalEquiv n K = mirrorPetal K := by rfl

@[simp]
theorem mirrorPetalEquiv_symm_apply {n : ℕ} (K : PetalPermutationKnot n) :
    (mirrorPetalEquiv n).symm K = mirrorPetal K := by rfl

/-- Orientation reversal as an involutive equivalence on `PetalPermutationKnot n`. -/
def reversePetalEquiv (n : ℕ) : PetalPermutationKnot n ≃ PetalPermutationKnot n where
  toFun := reversePetal
  invFun := reversePetal
  left_inv := reversePetal_reversePetal
  right_inv := reversePetal_reversePetal

@[simp]
theorem reversePetalEquiv_apply {n : ℕ} (K : PetalPermutationKnot n) :
    reversePetalEquiv n K = reversePetal K := by rfl

@[simp]
theorem reversePetalEquiv_symm_apply {n : ℕ} (K : PetalPermutationKnot n) :
    (reversePetalEquiv n).symm K = reversePetal K := by rfl

/-- Mirror reflection negates every petal crossing sign. -/
theorem petalCrossingSign_mirrorPetal {n : ℕ} (K : PetalPermutationKnot n)
    (i j : Fin (2 * n + 1)) :
    petalCrossingSign (mirrorPetal K) i j = -petalCrossingSign K i j := by
  rw [petalCrossingSign_def, petalCrossingSign_def]
  by_cases hij : i < j
  · have hne : K.perm j ≠ K.perm i := K.perm.injective.ne (ne_of_gt hij)
    simp only [hij, ↓reduceIte, mirrorPetal_perm_apply, Fin.rev_lt_rev]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, not_lt_of_gt hlt, ↓reduceIte]
    · simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, neg_neg]
  · simp [hij]

private theorem neg_one_pow_rev_add_rev (n : ℕ) (i j : Fin (2 * n + 1)) :
    (-1 : ℤ) ^ (j.rev.1 + i.rev.1) = (-1 : ℤ) ^ (i.1 + j.1) := by
  have hi : i.1 < 2 * n + 1 := i.isLt
  have hj : j.1 < 2 * n + 1 := j.isLt
  have hsum : j.rev.1 + i.rev.1 + (i.1 + j.1) = 4 * n := by
    simp only [Fin.val_rev]
    omega
  have h1 : (-1 : ℤ) ^ (j.rev.1 + i.rev.1) * (-1 : ℤ) ^ (i.1 + j.1) = 1 := by
    rw [← pow_add, hsum, show 4 * n = 2 * (2 * n) by omega, pow_mul]
    norm_num
  have h2 : (-1 : ℤ) ^ (i.1 + j.1) * (-1 : ℤ) ^ (i.1 + j.1) = 1 := by
    rw [← pow_add, show i.1 + j.1 + (i.1 + j.1) = 2 * (i.1 + j.1) by omega, pow_mul]
    norm_num
  have hne : (-1 : ℤ) ^ (i.1 + j.1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Orientation reversal reflects and negates the petal crossing sign via `(i, j) ↦ (j.rev, i.rev)`.
-/
theorem petalCrossingSign_reversePetal {n : ℕ} (K : PetalPermutationKnot n)
    (i j : Fin (2 * n + 1)) :
    petalCrossingSign (reversePetal K) i j = -petalCrossingSign K j.rev i.rev := by
  rw [petalCrossingSign_def, petalCrossingSign_def]
  by_cases hij : i < j
  · have hij' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hne : K.perm j.rev ≠ K.perm i.rev :=
      K.perm.injective.ne (Fin.rev_inj.ne.mpr (ne_of_gt hij))
    simp only [hij, hij', ↓reduceIte, reversePetal_perm_apply, neg_one_pow_rev_add_rev]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, not_lt_of_gt hlt, ↓reduceIte, neg_neg]
    · simp only [hgt, not_lt_of_gt hgt, ↓reduceIte]
  · have hij' : ¬ j.rev < i.rev := fun h => hij (Fin.rev_lt_rev.mp h)
    simp [hij, hij']

/-- Every petal permutation knot of order `n ≤ 1` (`2n + 1 ≤ 3` strands) has `c₂ = 0`. -/
theorem no_nonzero_c2_petal_of_le_one {n : ℕ} (hn : n ≤ 1) (K : PetalPermutationKnot n) :
    petalVassilievC2 K = 0 := by
  interval_cases n
  · have hK : K = unknotPetal 0 := by
      ext i
      have hi1 := (K.perm i).isLt
      have hi2 := ((unknotPetal 0).perm i).isLt
      omega
    rw [hK, petalVassilievC2_unknotPetal]
  · exact petalVassilievC2_eq_zero_of_n_eq_one K

/-- Every petal permutation knot of order `n ≤ 2` (`2n + 1 ≤ 5` strands) satisfies `c₂ ∈ {0, 1}`,
ruling out negative `c₂` and `c₂ ≥ 2` at five or fewer strands. -/
theorem no_neg_or_ge_two_c2_petal_of_le_two {n : ℕ} (hn : n ≤ 2) (K : PetalPermutationKnot n) :
    petalVassilievC2 K = 0 ∨ petalVassilievC2 K = 1 := by
  interval_cases n
  · exact Or.inl (no_nonzero_c2_petal_of_le_one (by omega) K)
  · exact Or.inl (no_nonzero_c2_petal_of_le_one (by omega) K)
  · exact petalVassilievC2_mem_zero_one_of_n_eq_two K

/-- For `n ≤ 1`, mirror reflection preserves `petalVassilievC2` identically. -/
theorem petalVassilievC2_mirrorPetal_of_le_one {n : ℕ} (hn : n ≤ 1)
    (K : PetalPermutationKnot n) :
    petalVassilievC2 (mirrorPetal K) = petalVassilievC2 K := by
  rw [no_nonzero_c2_petal_of_le_one hn (mirrorPetal K), no_nonzero_c2_petal_of_le_one hn K]

/-- For `n ≤ 1`, orientation reversal preserves `petalVassilievC2` identically. -/
theorem petalVassilievC2_reversePetal_of_le_one {n : ℕ} (hn : n ≤ 1)
    (K : PetalPermutationKnot n) :
    petalVassilievC2 (reversePetal K) = petalVassilievC2 K := by
  rw [no_nonzero_c2_petal_of_le_one hn (reversePetal K), no_nonzero_c2_petal_of_le_one hn K]

/-- On `5`-strand petal diagrams (`n = 2`), mirror reflection and orientation reversal preserve the
exact `c₂ ∈ {0, 1}` value range. -/
theorem petalVassilievC2_symmetries_mem_zero_one_of_n_eq_two (K : PetalPermutationKnot 2) :
    (petalVassilievC2 (mirrorPetal K) = 0 ∨ petalVassilievC2 (mirrorPetal K) = 1) ∧
      (petalVassilievC2 (reversePetal K) = 0 ∨ petalVassilievC2 (reversePetal K) = 1) :=
  ⟨petalVassilievC2_mem_zero_one_of_n_eq_two (mirrorPetal K),
    petalVassilievC2_mem_zero_one_of_n_eq_two (reversePetal K)⟩

/-- Exact minimal petal-number obstruction for the trefoil (`p = 5` strands, `n = 2`): no petal
diagram with `≤ 3` strands (`n ≤ 1`) has `c₂ = 1`, while `trefoilPetal` realizes `c₂ = 1` at
`n = 2`. -/
theorem trefoil_minimal_petal_obstruction :
    (∀ {n : ℕ}, n ≤ 1 → ∀ K : PetalPermutationKnot n,
      petalVassilievC2 K ≠ petalVassilievC2 trefoilPetal) ∧
      (2 * 2 + 1 = 5 ∧ petalVassilievC2 trefoilPetal = 1) := by
  refine ⟨fun hn K h => ?_, rfl, petalVassilievC2_trefoilPetal⟩
  rw [no_nonzero_c2_petal_of_le_one hn K, petalVassilievC2_trefoilPetal] at h
  exact absurd h (by decide)

/-- Exact minimal petal-number obstruction for the figure-eight knot (`p = 7` strands, `n = 3`):
no petal diagram with `≤ 5` strands (`n ≤ 2`) has `c₂ = -1`, while `figureEightPetal` realizes
`c₂ = -1` at `n = 3`. -/
theorem figureEight_minimal_petal_obstruction :
    (∀ {n : ℕ}, n ≤ 2 → ∀ K : PetalPermutationKnot n,
      petalVassilievC2 K ≠ petalVassilievC2 figureEightPetal) ∧
      (2 * 3 + 1 = 7 ∧ petalVassilievC2 figureEightPetal = -1) := by
  refine ⟨fun hn K h => ?_, rfl, petalVassilievC2_figureEightPetal⟩
  rw [petalVassilievC2_figureEightPetal] at h
  rcases no_neg_or_ge_two_c2_petal_of_le_two hn K with h0 | h1 <;> omega

/-- Exact minimal petal-number obstruction for the `(3, 4)` torus knot (`p = 7` strands, `n = 3`):
no petal diagram with `≤ 5` strands (`n ≤ 2`) has `c₂ = 5`, while `torus34Petal` realizes `c₂ = 5`
at `n = 3`. -/
theorem torus34_minimal_petal_obstruction :
    (∀ {n : ℕ}, n ≤ 2 → ∀ K : PetalPermutationKnot n,
      petalVassilievC2 K ≠ petalVassilievC2 torus34Petal) ∧
      (2 * 3 + 1 = 7 ∧ petalVassilievC2 torus34Petal = 5) := by
  refine ⟨fun hn K h => ?_, rfl, petalVassilievC2_torus34Petal⟩
  rw [petalVassilievC2_torus34Petal] at h
  rcases no_neg_or_ge_two_c2_petal_of_le_two hn K with h0 | h1 <;> omega

/-! ### Section 2: Second Moment, WLLN, and Asymptotic Positivity on Petal Chains -/

/-- Uniform second moment `𝔼ₙ[c₂²]` of the second Vassiliev invariant over `PetalPermutationKnot n`.
-/
noncomputable def uniformPetalSecondMomentC2 (n : ℕ) : ℝ :=
  (∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ) ^ 2) /
    (Fintype.card (PetalPermutationKnot n) : ℝ)

theorem uniformPetalSecondMomentC2_def (n : ℕ) :
    uniformPetalSecondMomentC2 n =
      (∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ) ^ 2) /
        (Fintype.card (PetalPermutationKnot n) : ℝ) := by rfl

private theorem petal_card_pos (n : ℕ) :
    (0 : ℝ) < (Fintype.card (PetalPermutationKnot n) : ℝ) := by
  rw [petalPermutationKnot_card]
  exact_mod_cast Nat.factorial_pos (2 * n + 1)

/-- Exact variance decomposition `Varₙ(c₂) = 𝔼ₙ[c₂²] - (𝔼ₙ[c₂])²` for all `n : ℕ`. -/
theorem uniformPetalVarC2_eq_secondMoment_sub_mean_sq (n : ℕ) :
    uniformPetalVarC2 n = uniformPetalSecondMomentC2 n - (uniformPetalMeanC2 n) ^ 2 := by
  rw [uniformPetalVarC2_def, uniformPetalSecondMomentC2_def]
  set N : ℝ := (Fintype.card (PetalPermutationKnot n) : ℝ)
  set μ : ℝ := uniformPetalMeanC2 n
  have hNpos : 0 < N := petal_card_pos n
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hsum : ∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ) = N * μ := by
    have hμ : μ = (∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ)) / N :=
      uniformPetalMeanC2_def n
    rw [hμ]
    field_simp [hNne]
  have hexp :
      ∑ K : PetalPermutationKnot n, ((petalVassilievC2 K : ℝ) - μ) ^ 2 =
        (∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ) ^ 2) - N * μ ^ 2 := by
    have hpt :
        ∀ K : PetalPermutationKnot n,
          ((petalVassilievC2 K : ℝ) - μ) ^ 2 =
            (petalVassilievC2 K : ℝ) ^ 2 + (-2 * μ * (petalVassilievC2 K : ℝ) + μ ^ 2) := by
      intro K; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hsum]
    change (∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ) ^ 2) +
        (-2 * μ * (N * μ) + N * μ ^ 2) = _
    ring
  rw [hexp, sub_div]
  have hdiv : N * μ ^ 2 / N = μ ^ 2 := by field_simp [hNne]
  rw [hdiv]

/-- The uniform variance never exceeds the second moment: `Varₙ(c₂) ≤ 𝔼ₙ[c₂²]`. -/
theorem uniformPetalVarC2_le_secondMoment (n : ℕ) :
    uniformPetalVarC2 n ≤ uniformPetalSecondMomentC2 n := by
  rw [uniformPetalVarC2_eq_secondMoment_sub_mean_sq]
  linarith [sq_nonneg (uniformPetalMeanC2 n)]

/-- At `n = 0` (`S₁`), the second moment of `c₂` vanishes. -/
theorem uniformPetalSecondMomentC2_zero : uniformPetalSecondMomentC2 0 = 0 := by
  rw [uniformPetalSecondMomentC2_def]
  rw [Finset.sum_eq_zero fun K _ => by
    rw [no_nonzero_c2_petal_of_le_one (by omega) K]; norm_num, zero_div]

/-- At `n = 0` (`S₁`), the variance of `c₂` vanishes. -/
theorem uniformPetalVarC2_zero : uniformPetalVarC2 0 = 0 := by
  rw [uniformPetalVarC2_eq_secondMoment_sub_mean_sq, uniformPetalSecondMomentC2_zero,
    uniformPetalMeanC2_eq]
  norm_num

/-- At `n = 1` (`S₃`), the second moment of `c₂` vanishes. -/
theorem uniformPetalSecondMomentC2_one : uniformPetalSecondMomentC2 1 = 0 := by
  have h := uniformPetalVarC2_eq_secondMoment_sub_mean_sq 1
  rw [uniformPetalVarC2_one, uniformPetalMeanC2_eq] at h
  linarith [show ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 24 = 0 by norm_num]

/-- At `n = 2` (`S₅`), the exact second moment of `c₂` is `1 / 12`. -/
theorem uniformPetalSecondMomentC2_two : uniformPetalSecondMomentC2 2 = 1 / 12 := by
  have h := uniformPetalVarC2_eq_secondMoment_sub_mean_sq 2
  rw [uniformPetalVarC2_two, uniformPetalMeanC2_eq] at h
  norm_num at h
  linarith

/-- For every `n ≥ 2`, the uniform second moment of `c₂` is strictly positive. -/
theorem uniformPetalSecondMomentC2_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < uniformPetalSecondMomentC2 n :=
  lt_of_lt_of_le (uniformPetalVarC2_pos n hn) (uniformPetalVarC2_le_secondMoment n)

/-- On every petal diagram of order `n ≤ 2`, `|c₂(K)| ≤ 1`. -/
theorem abs_petalVassilievC2_le_one_of_le_two {n : ℕ} (hn : n ≤ 2)
    (K : PetalPermutationKnot n) : |petalVassilievC2 K| ≤ 1 := by
  rcases no_neg_or_ge_two_c2_petal_of_le_two hn K with h | h <;> rw [h] <;> norm_num

/-- For `n ≤ 2`, the uniform variance satisfies `Varₙ(c₂) ≤ 11 / 144`. -/
theorem uniformPetalVarC2_le_of_le_two {n : ℕ} (hn : n ≤ 2) :
    uniformPetalVarC2 n ≤ 11 / 144 := by
  interval_cases n
  · rw [uniformPetalVarC2_zero]; norm_num
  · rw [uniformPetalVarC2_one]; norm_num
  · rw [uniformPetalVarC2_two]

/-- Weak Law of Large Numbers (WLLN) for `PetalBandSumChain n m`: for every order `n : ℕ` and
`ε > 0`, the uniform probability that `|(chainVassilievC2 C : ℝ) / m - uniformPetalMeanC2 n| ≥ ε`
tends to `0` as `m → ∞`. -/
theorem petalBandSum_wlln (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun m : ℕ =>
        ((Finset.univ.filter fun C : PetalBandSumChain n m =>
          ε ≤ |(chainVassilievC2 C : ℝ) / (m : ℝ) - uniformPetalMeanC2 n|).card : ℝ) /
        (Fintype.card (PetalBandSumChain n m) : ℝ))
      Filter.atTop (nhds 0) := by
  have hlow : ∀ m : ℕ, (0 : ℝ) ≤
      ((Finset.univ.filter fun C : PetalBandSumChain n m =>
        ε ≤ |(chainVassilievC2 C : ℝ) / (m : ℝ) - uniformPetalMeanC2 n|).card : ℝ) /
      (Fintype.card (PetalBandSumChain n m) : ℝ) := fun m => by positivity
  have hup : ∀ᶠ m : ℕ in Filter.atTop,
      ((Finset.univ.filter fun C : PetalBandSumChain n m =>
        ε ≤ |(chainVassilievC2 C : ℝ) / (m : ℝ) - uniformPetalMeanC2 n|).card : ℝ) /
      (Fintype.card (PetalBandSumChain n m) : ℝ) ≤
        (uniformPetalVarC2 n / ε ^ 2) / (m : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    have : Nonempty (PetalBandSumChain n m) := ⟨fun _ => unknotPetal n⟩
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
    have hεne : ε ≠ 0 := ne_of_gt hε
    have ht : 0 < (m : ℝ) * ε := mul_pos hmpos hε
    have hcheb := finite_chebyshev_le (α := PetalBandSumChain n m)
      (fun C => (chainVassilievC2 C : ℝ)) ht
    dsimp only at hcheb
    rw [← uniformChainMeanC2_def n m, ← uniformChainVarC2_def n m] at hcheb
    have hμeq : uniformChainMeanC2 n m = (m : ℝ) * uniformPetalMeanC2 n := by
      rw [uniformChainMeanC2_eq, uniformPetalMeanC2_eq]
    have hfilt :
        (Finset.univ.filter fun C : PetalBandSumChain n m =>
          ε ≤ |(chainVassilievC2 C : ℝ) / (m : ℝ) - uniformPetalMeanC2 n|) =
        (Finset.univ.filter fun C : PetalBandSumChain n m =>
          (m : ℝ) * ε ≤ |(chainVassilievC2 C : ℝ) - uniformChainMeanC2 n m|) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hid :
          |(chainVassilievC2 C : ℝ) / (m : ℝ) - uniformPetalMeanC2 n| =
            |(chainVassilievC2 C : ℝ) - uniformChainMeanC2 n m| / (m : ℝ) := by
        rw [hμeq, show (chainVassilievC2 C : ℝ) / (m : ℝ) - uniformPetalMeanC2 n =
          ((chainVassilievC2 C : ℝ) - (m : ℝ) * uniformPetalMeanC2 n) / (m : ℝ) by
            field_simp [hmne],
          abs_div, abs_of_pos hmpos]
      rw [hid, le_div_iff₀ hmpos, mul_comm]
    rw [hfilt]
    refine le_trans hcheb (le_of_eq ?_)
    rw [uniformChainVarC2_eq]
    field_simp [hmne, hεne]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (uniformPetalVarC2 n / ε ^ 2))
    (Filter.Eventually.of_forall hlow) hup

/-- General-`n` Chebyshev `O(1 / m)` bound for `chainVassilievC2 C ≤ 0` on band-sum petal chains
for `n ≥ 2` and `m ≥ 1`. -/
theorem petalBandSum_chebyshev_nonposC2_le (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C ≤ 0).card : ℝ) /
      (Fintype.card (PetalBandSumChain n m) : ℝ) ≤
      uniformPetalVarC2 n / ((m : ℝ) * (uniformPetalMeanC2 n) ^ 2) := by
  have : Nonempty (PetalBandSumChain n m) := ⟨fun _ => unknotPetal n⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hμ1 : 0 < uniformPetalMeanC2 n := by
    rw [uniformPetalMeanC2_eq]
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hμeq : uniformChainMeanC2 n m = (m : ℝ) * uniformPetalMeanC2 n := by
    rw [uniformChainMeanC2_eq, uniformPetalMeanC2_eq]
  have hμpos : 0 < uniformChainMeanC2 n m := by rw [hμeq]; exact mul_pos hmpos hμ1
  have hcheb := finite_chebyshev_le (α := PetalBandSumChain n m)
    (fun C => (chainVassilievC2 C : ℝ)) hμpos
  dsimp only at hcheb
  rw [← uniformChainMeanC2_def n m, ← uniformChainVarC2_def n m] at hcheb
  have hsub :
      (Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C ≤ 0) ⊆
      (Finset.univ.filter fun C : PetalBandSumChain n m =>
        uniformChainMeanC2 n m ≤ |(chainVassilievC2 C : ℝ) - uniformChainMeanC2 n m|) := by
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    have hC' : (chainVassilievC2 C : ℝ) ≤ 0 := by exact_mod_cast hC
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hle := le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)) hcheb
  refine le_trans hle (le_of_eq ?_)
  rw [uniformChainVarC2_eq, hμeq]
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hμne : uniformPetalMeanC2 n ≠ 0 := ne_of_gt hμ1
  field_simp [hmne, hμne]

/-- Strict asymptotic positivity of `chainVassilievC2` (WLLN corollary): for every `n ≥ 2`, the
uniform probability that `chainVassilievC2 C ≤ 0` converges to `0` as `m → ∞` (in fact at an
exponential rate). -/
theorem petalBandSum_nonposC2_tendsto_zero (n : ℕ) (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun m : ℕ =>
        ((Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C ≤ 0).card : ℝ) /
          (Fintype.card (PetalBandSumChain n m) : ℝ))
      Filter.atTop (nhds 0) := by
  rcases petalBandSum_nonposC2_expDecay n hn with ⟨ε, hε0, hε1, hbd⟩
  have hlow : ∀ m : ℕ, (0 : ℝ) ≤
      ((Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C ≤ 0).card : ℝ) /
        (Fintype.card (PetalBandSumChain n m) : ℝ) := fun m => by positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)) hlow hbd

/-- Complementary WLLN corollary: for every `n ≥ 2`, the uniform probability that
`0 < chainVassilievC2 C` converges to `1` as `m → ∞`. -/
theorem petalBandSum_posC2_tendsto_one (n : ℕ) (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun m : ℕ =>
        ((Finset.univ.filter fun C : PetalBandSumChain n m => 0 < chainVassilievC2 C).card : ℝ) /
          (Fintype.card (PetalBandSumChain n m) : ℝ))
      Filter.atTop (nhds 1) := by
  have heq :
      (fun m : ℕ =>
        ((Finset.univ.filter fun C : PetalBandSumChain n m => 0 < chainVassilievC2 C).card : ℝ) /
          (Fintype.card (PetalBandSumChain n m) : ℝ)) =
      (fun m : ℕ =>
        1 - ((Finset.univ.filter fun C : PetalBandSumChain n m =>
          chainVassilievC2 C ≤ 0).card : ℝ) /
          (Fintype.card (PetalBandSumChain n m) : ℝ)) := by
    funext m
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ :
      Finset (PetalBandSumChain n m))) (fun C => chainVassilievC2 C ≤ 0)
    have hcomp :
        (Finset.univ.filter fun C : PetalBandSumChain n m => ¬ chainVassilievC2 C ≤ 0) =
        (Finset.univ.filter fun C : PetalBandSumChain n m => 0 < chainVassilievC2 C) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hcomp, Finset.card_univ] at htot
    have hN : (Fintype.card (PetalBandSumChain n m) : ℝ) ≠ 0 := by
      have : Nonempty (PetalBandSumChain n m) := ⟨fun _ => unknotPetal n⟩
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
    have htotR :
        ((Finset.univ.filter fun C : PetalBandSumChain n m => chainVassilievC2 C ≤ 0).card : ℝ) +
        ((Finset.univ.filter fun C : PetalBandSumChain n m => 0 < chainVassilievC2 C).card : ℝ) =
        (Fintype.card (PetalBandSumChain n m) : ℝ) := by exact_mod_cast htot
    field_simp [hN]
    linarith
  rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub (petalBandSum_nonposC2_tendsto_zero n hn)

/-! ### Section 3: Unified Frisch–Wasserman–Delbrück / Kesten Exponential Asymptotics -/

/-- Any nonnegative probability sequence obeying an exponential envelope `p m ≤ C * (1 - δ) ^ m`
with `0 < δ < 1` converges to `0` as `m → ∞`. -/
theorem randomKnotting_expDecay_tendsto_zero {p : ℕ → ℝ} {C δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp0 : ∀ m : ℕ, 0 ≤ p m)
    (hp_le : ∀ m : ℕ, p m ≤ C * (1 - δ) ^ m) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ => C * (1 - δ) ^ m) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow hp0 hp_le

private theorem randomKnotEventProb_nonneg {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (n : ℕ)
    (E : RandomCrossingChain α n → Prop) [DecidablePred E] :
    0 ≤ randomKnotEventProb w E := by
  rw [randomKnotEventProb_def]
  refine Finset.sum_nonneg fun C _ => ?_
  split_ifs
  · rw [randomKnotChainWeight_def]
    exact Finset.prod_nonneg fun i _ => hw_nonneg (C i)
  · exact le_rfl

/-- Instantiation 1 (general random crossing chains): any event family excluding a positive-weight
local pattern `P` of length `L ≥ 1` has probability converging exponentially to `0`. -/
theorem randomKnotting_unknotProb_tendsto_zero {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin L → α) (hε : 0 < randomKnotBlockProb w P)
    (IsUnknotted : ∀ n : ℕ, RandomCrossingChain α n → Prop)
    [∀ n, DecidablePred (IsUnknotted n)]
    (havoid : ∀ n (C : RandomCrossingChain α n),
      IsUnknotted n C → ¬ randomKnotContainsBlock P C) :
    Filter.Tendsto (fun n : ℕ => randomKnotEventProb w (IsUnknotted n))
      Filter.atTop (nhds 0) := by
  rcases randomKnotting_expDecay_unknotProb w hw_nonneg hw_sum hL P hε IsUnknotted havoid with
    ⟨C, _, δ, hδ0, hδ1, hbd⟩
  exact randomKnotting_expDecay_tendsto_zero hδ0 hδ1
    (fun n => randomKnotEventProb_nonneg w hw_nonneg n (IsUnknotted n)) hbd

/-- Instantiation 2 (uniform binary crossing chains): any event family avoiding
`randomKnotBinaryTrefoilBlock` (`(true, true, true)`) has probability converging to `0`. -/
theorem randomKnot_binaryTrefoilFree_tendsto_zero
    (IsUnknotted : ∀ n : ℕ, RandomCrossingChain Bool n → Prop)
    [∀ n, DecidablePred (IsUnknotted n)]
    (havoid : ∀ n (C : RandomCrossingChain Bool n),
      IsUnknotted n C → ¬ randomKnotContainsBlock randomKnotBinaryTrefoilBlock C) :
    Filter.Tendsto
      (fun n : ℕ => randomKnotEventProb (fun _ : Bool => (1 / 2 : ℝ)) (IsUnknotted n))
      Filter.atTop (nhds 0) := by
  rcases randomKnot_blockPower_expDecay (ε := 1 / 8) (by norm_num) (by norm_num)
      (by decide : 1 ≤ 3) with ⟨C, _, δ, hδ0, hδ1, hpow⟩
  refine randomKnotting_expDecay_tendsto_zero (C := C) hδ0 hδ1
    (fun n => randomKnotEventProb_nonneg (fun _ : Bool => (1 / 2 : ℝ))
      (fun _ => by norm_num) n (IsUnknotted n))
    fun n => le_trans (randomKnot_binaryTrefoilFree_prob_le n (IsUnknotted n) (havoid n)) ?_
  simpa only [show (1 - 1 / 8 : ℝ) = 7 / 8 by norm_num] using hpow n

/-- Instantiation 3 (general-`n` petal band-sum chains): for every `n ≥ 2`, any `c₂`-detected
unknot predicate has uniform probability converging exponentially to `0` as `m → ∞`. -/
theorem petalBandSum_unknotProb_tendsto_zero (n : ℕ) (hn : 2 ≤ n)
    (IsUnknot : ∀ m : ℕ, PetalBandSumChain n m → Prop) [∀ m, DecidablePred (IsUnknot m)]
    (hU : ∀ m (C : PetalBandSumChain n m), IsUnknot m C → chainVassilievC2 C = 0) :
    Filter.Tendsto
      (fun m : ℕ =>
        ((Finset.univ.filter (IsUnknot m)).card : ℝ) /
          (Fintype.card (PetalBandSumChain n m) : ℝ))
      Filter.atTop (nhds 0) := by
  rcases petalBandSum_unknotProb_expDecay n hn with ⟨ε, hε0, hε1, hbd⟩
  by_cases h1 : ε = 1
  · subst h1
    refine randomKnotting_expDecay_tendsto_zero (C := 1) (δ := 1 / 2)
      (by norm_num) (by norm_num) (fun m => by positivity) fun m => ?_
    refine le_trans (hbd m (IsUnknot m) (hU m)) ?_
    rw [sub_self]
    cases m with
    | zero => norm_num
    | succ m => rw [zero_pow (Nat.succ_ne_zero m)]; positivity
  · exact randomKnotting_expDecay_tendsto_zero (C := 1) hε0 (lt_of_le_of_ne hε1 h1)
      (fun m => by positivity) fun m => by simpa only [one_mul] using hbd m (IsUnknot m) (hU m)

/-- Instantiation 4 (uniform planar grid chains of index `n ≥ 5`): any unknot predicate forcing
every factor grid diagram to represent `GridLink.unknot` has probability converging to `0`. -/
theorem randomGridChain_unknotProb_tendsto_zero (n : ℕ) (hn : 5 ≤ n)
    (IsUnknot : ∀ m : ℕ, RandomGridChain n m → Prop) [∀ m, DecidablePred (IsUnknot m)]
    (hU : ∀ m (C : RandomGridChain n m),
      IsUnknot m C → ∀ r : Fin m, (C r).toGridLink = TauCeti.GridLink.unknot) :
    Filter.Tendsto
      (fun m : ℕ => randomKnotEventProb (uniformGridWeight n) (IsUnknot m))
      Filter.atTop (nhds 0) := by
  rcases randomGridChain_unknotProb_expDecay n hn with ⟨hε0, hε1, hbd⟩
  set ε : ℝ := 1 / (Fintype.card (TauCeti.GridDiagram n) : ℝ)
  have hnonneg : ∀ m : ℕ, 0 ≤ randomKnotEventProb (uniformGridWeight n) (IsUnknot m) :=
    fun m => randomKnotEventProb_nonneg (uniformGridWeight n) (uniformGridWeight_nonneg n) m _
  by_cases h1 : ε = 1
  · refine randomKnotting_expDecay_tendsto_zero (C := 1) (δ := 1 / 2)
      (by norm_num) (by norm_num) hnonneg fun m => ?_
    refine le_trans (hbd m (IsUnknot m) (hU m)) ?_
    rw [show 1 - ε = 0 by linarith]
    cases m with
    | zero => norm_num
    | succ m => rw [zero_pow (Nat.succ_ne_zero m)]; positivity
  · exact randomKnotting_expDecay_tendsto_zero (C := 1) hε0 (lt_of_le_of_ne hε1 h1) hnonneg
      fun m => by simpa only [one_mul] using hbd m (IsUnknot m) (hU m)

/-- General multi-site Kesten pattern decay limit on uniform random grid chains of index `n ≥ 2`.
-/
theorem randomGridChain_blockPattern_tendsto_zero {n L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (P : Fin L → TauCeti.GridDiagram n)
    (IsUnknot : ∀ m : ℕ, RandomGridChain n m → Prop) [∀ m, DecidablePred (IsUnknot m)]
    (havoid : ∀ m (C : RandomGridChain n m), IsUnknot m C → ¬ randomKnotContainsBlock P C) :
    Filter.Tendsto
      (fun m : ℕ => randomKnotEventProb (uniformGridWeight n) (IsUnknot m))
      Filter.atTop (nhds 0) := by
  rcases randomGridChain_blockPattern_expDecay hn hL P IsUnknot havoid with
    ⟨C, _, δ, hδ0, hδ1, hbd⟩
  exact randomKnotting_expDecay_tendsto_zero hδ0 hδ1
    (fun m => randomKnotEventProb_nonneg (uniformGridWeight n) (uniformGridWeight_nonneg n) m _)
    hbd

/-- Unified concrete petal-and-grid realization witness theorem combining explicit canonical
trefoil, figure-eight, and `(3, 4)` torus diagrams with exact petal and grid base counts. -/
private theorem trefoil_figureEight_petal_grid_witnesses :
    (petalVassilievC2 trefoilPetal = 1 ∧
      petalVassilievC2 leftTrefoilPetal = 1 ∧
      petalVassilievC2 figureEightPetal = -1 ∧
      petalVassilievC2 torus34Petal = 5) ∧
    (rightTrefoilGrid.IsKnot ∧ rightTrefoilGrid.crossings.card = 3 ∧
      rightTrefoilGrid.writhe = 3) ∧
    (figureEightGrid.IsKnot ∧ figureEightGrid.transpose = figureEightGrid ∧
      figureEightGrid.rotate = figureEightGrid ∧
      figureEightGrid.crossings.card = 4 ∧ figureEightGrid.writhe = 0) ∧
    (∀ (n : ℕ) (hn : 5 ≤ n),
      (trefoilGridAt n hn).IsKnot ∧
        (trefoilGridAt n hn).toGridLink ≠ TauCeti.GridLink.unknot) ∧
    (Fintype.card (PetalPermutationKnot 0) = 1 ∧
      Fintype.card (PetalPermutationKnot 1) = 6 ∧
      Fintype.card (PetalPermutationKnot 2) = 120 ∧
      Fintype.card (PetalPermutationKnot 3) = 5040) ∧
    (Fintype.card (TauCeti.GridDiagram 0) = 1 ∧
      Fintype.card (TauCeti.GridDiagram 1) = 0 ∧
      Fintype.card (TauCeti.GridDiagram 2) = 2 ∧
      Fintype.card (TauCeti.GridDiagram 3) = 12 ∧
      Fintype.card (TauCeti.GridDiagram 4) = 216 ∧
      Fintype.card (TauCeti.GridDiagram 5) = 5280) := by
  refine ⟨⟨petalVassilievC2_trefoilPetal, petalVassilievC2_leftTrefoilPetal,
      petalVassilievC2_figureEightPetal, petalVassilievC2_torus34Petal⟩,
    ⟨isKnot_rightTrefoilGrid, card_crossings_rightTrefoilGrid, writhe_rightTrefoilGrid⟩,
    ⟨isKnot_figureEightGrid, figureEightGrid_transpose, figureEightGrid_rotate,
      card_crossings_figureEightGrid, writhe_figureEightGrid⟩,
    fun n hn => ⟨isKnot_trefoilGridAt n hn, toGridLink_trefoilGridAt_ne_unknot n hn⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    ⟨gridDiagram_card_zero, gridDiagram_card_one, gridDiagram_card_two,
      gridDiagram_card_three, gridDiagram_card_four, gridDiagram_card_five⟩⟩ <;>
  · rw [petalPermutationKnot_card]; decide

end

end PaperLib.KnotTheory.RandomKnot
