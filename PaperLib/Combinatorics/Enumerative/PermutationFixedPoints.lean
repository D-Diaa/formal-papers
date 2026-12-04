module

public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Combinatorics.Derangements.Exponential

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum

/-!
# Permutation Fixed-Point Generating Moments and Exponential Bounds

Extends the finite-type fixed-point enumerator `Equiv.Perm.fixedPointCount` and rencontre
enumeration of `PaperLib.Combinatorics.Derangements.Rencontre` with:
- the cardinality bridge to `Function.fixedPoints`
  (`Equiv.Perm.fixedPointCount_eq_card_fixedPoints`) and the zero-fixed-point characterization
  of derangements (`Equiv.Perm.fixedPointCount_eq_zero_iff_mem_derangements`),
- the factorial-normalized alternating series formula for `numDerangements n` over any field of
  characteristic zero (`Equiv.Perm.numDerangements_div_factorial_eq_sum`),
- the binomial-derangement expansion `Equiv.Perm.sum_pow_fixedPointCount_eq_sum_choose` and the
  exact truncated exponential generating moment identity `Equiv.Perm.sum_pow_fixedPointCount`,
- the real exponential upper bound `Equiv.Perm.inv_factorial_mul_sum_pow_fixedPointCount_le_exp`
  for `1 ≤ t`, together with concrete witnesses on `Fin 0`, `Fin 2`, and `Fin 3`.

## Main declarations

- **Fixed-point count bridges**: `Equiv.Perm.fixedPointCount_eq_card_fixedPoints`,
  `Equiv.Perm.fixedPointCount_eq_zero_iff_mem_derangements`.
- **Derangement sum and generating moment identities**:
  `Equiv.Perm.numDerangements_div_factorial_eq_sum`,
  `Equiv.Perm.sum_pow_fixedPointCount_eq_sum_choose`, `Equiv.Perm.sum_pow_fixedPointCount`,
  `Equiv.Perm.inv_factorial_mul_sum_pow_fixedPointCount_le_exp`.
- **Concrete witnesses**: `Equiv.Perm.fixedPointCount_swap_fin_three`,
  `Equiv.Perm.sum_pow_fixedPointCount_fin_zero`, `Equiv.Perm.sum_pow_fixedPointCount_fin_two`,
  `Equiv.Perm.inv_factorial_mul_sum_pow_fixedPointCount_fin_three_two`.
-/

public section

open scoped BigOperators

namespace Equiv.Perm

/-! ### 1. Fixed-Point Bridges -/

section FixedPointBridges

/-- `σ.fixedPointCount` equals `Fintype.card (Function.fixedPoints σ)`. -/
theorem fixedPointCount_eq_card_fixedPoints {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    σ.fixedPointCount = Fintype.card (Function.fixedPoints σ) := by
  rw [fixedPointCount_def, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun x ↦ ⟨x.1, (mem_fixedPointFinset_iff.mp x.2)⟩
      invFun := fun x ↦ ⟨x.1, mem_fixedPointFinset_iff.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A permutation has `0` fixed points if and only if it belongs to `derangements α`. -/
theorem fixedPointCount_eq_zero_iff_mem_derangements {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : σ.fixedPointCount = 0 ↔ σ ∈ derangements α :=
  mem_derangements_iff_fixedPointCount_eq_zero.symm

end FixedPointBridges

/-! ### 2. Derangement Sum and Fixed-Point Generating Moments -/

section GeneratingMoments

/-- Over any field `𝕂` of characteristic zero, the normalized derangement count
`(numDerangements n : 𝕂) / n!` equals the truncated alternating exponential series
`∑ k ∈ Finset.range (n + 1), (-1 : 𝕂) ^ k / k!`. -/
theorem numDerangements_div_factorial_eq_sum {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (n : ℕ) :
    (numDerangements n : 𝕂) / (n.factorial : 𝕂) =
      ∑ k ∈ Finset.range (n + 1), (-1 : 𝕂) ^ k / (k.factorial : 𝕂) := by
  have hnf : (n.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.numDerangements_eq_factorial_mul_altSum_of_charZero 𝕂 n, mul_div_cancel_left₀ _ hnf]

/-- Exact fixed-point moment identity over any commutative semiring `R`:
`∑ σ : Equiv.Perm α, t ^ σ.fixedPointCount` equals
`∑ k ∈ Finset.range (Fintype.card α + 1), C(n, k) * D_{n - k} * t ^ k` with `n = Fintype.card α`.
-/
theorem sum_pow_fixedPointCount_eq_sum_choose {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (t : R) :
    ∑ σ : Equiv.Perm α, t ^ σ.fixedPointCount =
      ∑ k ∈ Finset.range (Fintype.card α + 1),
        ((Fintype.card α).choose k : R) *
          (numDerangements (Fintype.card α - k) : R) * t ^ k := by
  have hmaps :
      ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm α)),
        σ.fixedPointCount ∈ Finset.range (Fintype.card α + 1) :=
    fun σ _ ↦ Finset.mem_range_succ_iff.mpr (fixedPointCount_le_card σ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun σ ↦ t ^ σ.fixedPointCount)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm α)).filter (fun σ ↦ σ.fixedPointCount = k),
        t ^ σ.fixedPointCount = t ^ k := by
    intro σ hσ
    rw [(Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ : Finset (Equiv.Perm α)).filter (fun σ ↦ σ.fixedPointCount = k) =
      rencontres α k from rfl,
    card_rencontres_eq_choose_mul_numDerangements]
  push_cast
  ring

private lemma sum_range_sub_eq_sum_range {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1), f k j =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), f k (m - k) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h
    injection h with h1 h2
    have hk : k₁ = k₂ := h2
    subst hk
    have hj : j₁ = j₂ := Nat.add_left_cancel h1
    subst hj
    rfl
  · rintro ⟨m, k⟩ hm
    simp only [Finset.mem_sigma, Finset.mem_range] at hm
    refine ⟨⟨k, m - k⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · ext
      · dsimp; omega
      · rfl
  · rintro ⟨k, j⟩ _
    simp

/-- Over any field `𝕂` of characteristic zero, the factorial-normalized generating polynomial of
permutation fixed points equals the truncated exponential series at `t - 1`:
`(n!)⁻¹ * ∑ σ : Equiv.Perm α, t ^ σ.fixedPointCount =
  ∑ k ∈ Finset.range (n + 1), (t - 1) ^ k / k!`,
where `n = Fintype.card α`. -/
theorem sum_pow_fixedPointCount {α 𝕂 : Type*} [Fintype α] [DecidableEq α]
    [Field 𝕂] [CharZero 𝕂] (t : 𝕂) :
    ((Fintype.card α).factorial : 𝕂)⁻¹ * ∑ σ : Equiv.Perm α, t ^ σ.fixedPointCount =
      ∑ k ∈ Finset.range (Fintype.card α + 1), (t - 1) ^ k / (k.factorial : 𝕂) := by
  set n : ℕ := Fintype.card α
  rw [sum_pow_fixedPointCount_eq_sum_choose, Finset.mul_sum]
  have hterm :
      ∑ k ∈ Finset.range (n + 1),
        ((n.factorial : 𝕂)⁻¹ *
          ((n.choose k : 𝕂) * (numDerangements (n - k) : 𝕂) * t ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        (t ^ k / (k.factorial : 𝕂)) *
          ((numDerangements (n - k) : 𝕂) / ((n - k).factorial : 𝕂)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hch : (n.choose k : 𝕂) * (k.factorial : 𝕂) * ((n - k).factorial : 𝕂) =
        (n.factorial : 𝕂) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hnf : (n.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkf : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((n - k).factorial : 𝕂) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp
    rw [← hch]
    ring
  rw [hterm]
  have hexp :
      ∑ k ∈ Finset.range (n + 1),
        (t ^ k / (k.factorial : 𝕂)) *
          ((numDerangements (n - k) : 𝕂) / ((n - k).factorial : 𝕂)) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
        (t ^ k / (k.factorial : 𝕂)) * ((-1 : 𝕂) ^ j / (j.factorial : 𝕂)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [numDerangements_div_factorial_eq_sum, Finset.mul_sum]
  rw [hexp, sum_range_sub_eq_sum_range n
    (fun k j ↦ (t ^ k / (k.factorial : 𝕂)) * ((-1 : 𝕂) ^ j / (j.factorial : 𝕂)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hbinom : (t - 1) ^ m =
      ∑ k ∈ Finset.range (m + 1), t ^ k * (-1 : 𝕂) ^ (m - k) * (m.choose k : 𝕂) := by
    rw [sub_eq_add_neg, add_pow]
  rw [hbinom, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ m := Finset.mem_range_succ_iff.mp hk
  have hch : (m.choose k : 𝕂) * (k.factorial : 𝕂) * ((m - k).factorial : 𝕂) =
      (m.factorial : 𝕂) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hmf : (m.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hkf : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf : ((m - k).factorial : 𝕂) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp
  rw [← hch]
  ring

/-- For real `t ≥ 1`, the factorial-normalized fixed-point moment on any finite type `α` is
bounded above by `Real.exp (t - 1)`. -/
theorem inv_factorial_mul_sum_pow_fixedPointCount_le_exp {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 1 ≤ t) :
    ((Fintype.card α).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm α, t ^ σ.fixedPointCount ≤
      Real.exp (t - 1) := by
  rw [sum_pow_fixedPointCount]
  exact Real.sum_le_exp_of_nonneg (sub_nonneg.mpr ht) (Fintype.card α + 1)

end GeneratingMoments

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- The transposition swapping `0` and `1` in `Equiv.Perm (Fin 3)` has exactly `1` fixed point. -/
theorem fixedPointCount_swap_fin_three :
    (Equiv.swap (0 : Fin 3) 1).fixedPointCount = 1 := by
  rw [fixedPointCount_eq_card_filter]
  decide

/-- On `Fin 0`, the generating polynomial `∑ σ : Equiv.Perm (Fin 0), t ^ σ.fixedPointCount` equals
`1`. -/
theorem sum_pow_fixedPointCount_fin_zero {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (t : 𝕂) :
    ∑ σ : Equiv.Perm (Fin 0), t ^ σ.fixedPointCount = 1 := by
  have h := sum_pow_fixedPointCount (α := Fin 0) t
  simp only [Fintype.card_fin, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    zero_add, Finset.sum_range_one, pow_zero, div_one] at h
  exact h

/-- On `Fin 2`, `((2 : ℕ).factorial : 𝕂)⁻¹ * ∑ σ : Equiv.Perm (Fin 2), t ^ σ.fixedPointCount`
equals `(t ^ 2 + 1) / 2`. -/
theorem sum_pow_fixedPointCount_fin_two {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (t : 𝕂) :
    ((Fintype.card (Fin 2)).factorial : 𝕂)⁻¹ * ∑ σ : Equiv.Perm (Fin 2), t ^ σ.fixedPointCount =
      (t ^ 2 + 1) / 2 := by
  rw [sum_pow_fixedPointCount]
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat]
  ring

/-- On `Fin 3` at `t = 2`, the normalized fixed-point generating moment equals `8 / 3` and is at
most `Real.exp 1`. -/
theorem inv_factorial_mul_sum_pow_fixedPointCount_fin_three_two :
    ((Fintype.card (Fin 3)).factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin 3), (2 : ℝ) ^ σ.fixedPointCount = 8 / 3 ∧
      ((Fintype.card (Fin 3)).factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin 3), (2 : ℝ) ^ σ.fixedPointCount ≤ Real.exp 1 := by
  have hval :
      ((Fintype.card (Fin 3)).factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin 3), (2 : ℝ) ^ σ.fixedPointCount = 8 / 3 := by
    rw [sum_pow_fixedPointCount]
    simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]
    norm_num [Nat.factorial]
  have hle := inv_factorial_mul_sum_pow_fixedPointCount_le_exp (α := Fin 3) (t := 2) (by norm_num)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hle
  exact ⟨hval, hle⟩

end Witnesses

end Equiv.Perm
