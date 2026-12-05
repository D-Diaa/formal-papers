/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.EvenOrthogonal
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.OddOrthogonal
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Symplectic

/-!
# Classical Weyl Shift Vectors, Dominant Weights, and Weyl Dimensions

Classical half-sum shift vectors `ρ`, dominant-weight predicates, `YoungDiagram` bridges, and
natural-number Weyl dimension formulas for types `Cₙ` (`Sp 2n`), `Bₙ` (`SO (2n + 1)`), `Dₙ`
(`SO (2n)`), and the doubled-weight spin cover `Spin (2n)`.

## Main declarations

* Shift vectors: `TauCeti.spRho`, `TauCeti.soEvenRho`, `TauCeti.spinEvenDoubledRho`,
  `TauCeti.spinOddDoubledRho`, `TauCeti.soOddHalfRho`.
* Dominant weights: `TauCeti.IsSpDominantWeight`, `TauCeti.IsSOOddDominantWeight`,
  `TauCeti.IsSOEvenDominantWeight`, `TauCeti.IsSpinEvenDominantWeight`.
* `YoungDiagram` conversions: `TauCeti.youngDiagramOfFin`, `TauCeti.youngDiagramOfNonnegAntitone`,
  `TauCeti.youngDiagramOfAbsAntitone`.
* Dimensions: `TauCeti.spWeylDim`, `TauCeti.soOddWeylDim`, `TauCeti.soEvenWeylDim`,
  `TauCeti.spinEvenWeylDimNumerator`, `TauCeti.spinEvenWeylDimDenom`, `TauCeti.spinEvenWeylDim`.
-/

@[expose] public section

namespace TauCeti

open Finset

/-! ### Helper product-indexing identities -/

private theorem prod_fin_mul_Ioi_eq_prod_range_Ico {R : Type*} [CommMonoid R] (n : ℕ)
    (g : ℕ → R) (f : ℕ → ℕ → R) : (∏ i : Fin n, g i * ∏ j ∈ Ioi i, f i j) =
      ∏ i ∈ range n, g i * ∏ j ∈ Ico (i + 1) n, f i j := by
  have hi (i : Fin n) : (∏ j ∈ Ioi i, f i j) = ∏ l ∈ Ico ((i : ℕ) + 1) n, f i l := by
    have h := Finset.prod_map (Ioi i) Fin.valEmbedding (f i)
    rw [Fin.map_valEmbedding_Ioi, ← Ico_add_one_left_eq_Ioo] at h; exact h.symm
  simp_rw [hi]; exact Fin.prod_univ_eq_prod_range (fun i ↦ g i * ∏ j ∈ Ico (i + 1) n, f i j) n

private theorem prod_fin_Ioi_eq_prod_range_Ico {R : Type*} [CommMonoid R] (n : ℕ)
    (f : ℕ → ℕ → R) : (∏ i : Fin n, ∏ j ∈ Ioi i, f i j) =
      ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n, f i j := by
  simpa only [one_mul] using prod_fin_mul_Ioi_eq_prod_range_Ico n (fun _ ↦ (1 : R)) f

private theorem prod_fin_Ioi_const_mul {R : Type*} [CommMonoid R] (n : ℕ) (c : R)
    (f : Fin n → Fin n → R) : (∏ i : Fin n, ∏ j ∈ Ioi i, (c * f i j)) =
      c ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Ioi i, f i j := by
  have hsum : ∑ i : Fin n, (Ioi i).card = n * (n - 1) / 2 := by
    have hc (i : Fin n) : (Ioi i).card = n - 1 - i := by
      have h := Finset.card_map (s := Ioi i) (f := Fin.valEmbedding)
      rw [Fin.map_valEmbedding_Ioi, ← Ico_add_one_left_eq_Ioo, Nat.card_Ico] at h; omega
    simp_rw [hc]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n, sum_range_reflect (fun k ↦ k) n,
      sum_range_id]
  simp_rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, hsum]

private theorem eq_prod_mul_Ioi_div_of_mul {K : Type*} [Field K] [CharZero K] {n d : ℕ} {den : ℤ}
    (hden0 : 0 < den) {a b : Fin n → K} {f g : Fin n → Fin n → K}
    (hnum : ((d : ℤ) * den : K) = ∏ i : Fin n, a i * ∏ j ∈ Ioi i, f i j)
    (hden : (den : K) = ∏ i : Fin n, b i * ∏ j ∈ Ioi i, g i j) :
    (d : K) = ∏ i : Fin n, (a i / b i * ∏ j ∈ Ioi i, (f i j / g i j)) := by
  have h0 : (den : K) ≠ 0 := by exact_mod_cast hden0.ne'
  simp only [prod_div_distrib, div_mul_div_comm]; rw [← hnum, ← hden, eq_div_iff h0]; push_cast; rfl

private theorem eq_prod_Ioi_div_of_mul {K : Type*} [Field K] [CharZero K] {n d : ℕ} {den : ℤ}
    (hden0 : 0 < den) {f g : Fin n → Fin n → ℤ}
    (hnum : (d : ℤ) * den = ∏ i : Fin n, ∏ j ∈ Ioi i, f i j)
    (hden : den = ∏ i : Fin n, ∏ j ∈ Ioi i, g i j) :
    (d : K) = ∏ i : Fin n, ∏ j ∈ Ioi i, ((f i j : K) / (g i j : K)) := by
  have h0 : (den : K) ≠ 0 := by exact_mod_cast hden0.ne'
  have hN : (d : K) * (den : K) = ∏ i : Fin n, ∏ j ∈ Ioi i, (f i j : K) := by exact_mod_cast hnum
  have hD : (den : K) = ∏ i : Fin n, ∏ j ∈ Ioi i, (g i j : K) := by exact_mod_cast hden
  simp only [prod_div_distrib]; rw [← hN, ← hD, eq_div_iff h0]

/-! ### Classical Weyl shift vectors -/

/-- The half-sum `ρ` of positive roots for type `Cₙ` (`Sp (2n)`): `(n, n - 1, …, 1)`. -/
def spRho (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - i

@[simp, grind =] theorem spRho_apply (n : ℕ) (i : Fin n) : spRho n i = (n : ℤ) - i := rfl

/-- `TauCeti.spRho n` is strictly decreasing. -/
theorem strictAnti_spRho (n : ℕ) : StrictAnti (spRho n) :=
  fun _ _ hij ↦ by simp only [spRho_apply]; omega

/-- Every entry of `TauCeti.spRho n` is strictly positive. -/
theorem spRho_pos (n : ℕ) (i : Fin n) : 0 < spRho n i := by simp only [spRho_apply]; omega

/-- The half-sum `ρ` of positive roots for type `Dₙ` (`SO (2n)`): `(n - 1, n - 2, …, 0)`. -/
def soEvenRho (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - i

@[simp, grind =] theorem soEvenRho_apply (n : ℕ) (i : Fin n) :
    soEvenRho n i = (n : ℤ) - 1 - i := rfl

/-- `TauCeti.soEvenRho n` is strictly decreasing. -/
theorem strictAnti_soEvenRho (n : ℕ) : StrictAnti (soEvenRho n) :=
  fun _ _ hij ↦ by simp only [soEvenRho_apply]; omega

/-- Every entry of `TauCeti.soEvenRho n` is nonnegative. -/
theorem soEvenRho_nonneg (n : ℕ) (i : Fin n) : 0 ≤ soEvenRho n i := by
  simp only [soEvenRho_apply]; omega

/-- Doubled half-sum `2ρ` of positive roots for `Spin (2n)`: `(2n - 2, 2n - 4, …, 0)`. -/
def spinEvenDoubledRho (n : ℕ) (i : Fin n) : ℤ := 2 * ((n : ℤ) - 1 - i)

@[simp, grind =] theorem spinEvenDoubledRho_apply (n : ℕ) (i : Fin n) :
    spinEvenDoubledRho n i = 2 * ((n : ℤ) - 1 - i) := rfl

/-- `TauCeti.spinEvenDoubledRho` is twice `TauCeti.soEvenRho`. -/
theorem spinEvenDoubledRho_eq_two_mul_soEvenRho (n : ℕ) (i : Fin n) :
    spinEvenDoubledRho n i = 2 * soEvenRho n i := rfl

/-- `TauCeti.spinEvenDoubledRho n` is strictly decreasing. -/
theorem strictAnti_spinEvenDoubledRho (n : ℕ) : StrictAnti (spinEvenDoubledRho n) :=
  fun _ _ hij ↦ by simp only [spinEvenDoubledRho_apply]; omega

/-- Every entry of `TauCeti.spinEvenDoubledRho n` is nonnegative. -/
theorem spinEvenDoubledRho_nonneg (n : ℕ) (i : Fin n) : 0 ≤ spinEvenDoubledRho n i := by
  simp only [spinEvenDoubledRho_apply]; omega

/-- Doubled half-sum `2ρ` of positive roots for `Spin (2n + 1)`: `(2n - 1, 2n - 3, …, 1)`. -/
def spinOddDoubledRho (n : ℕ) (i : Fin n) : ℤ := 2 * ((n : ℤ) - 1 - i) + 1

@[simp, grind =] theorem spinOddDoubledRho_apply (n : ℕ) (i : Fin n) :
    spinOddDoubledRho n i = 2 * ((n : ℤ) - 1 - i) + 1 := rfl

/-- `TauCeti.spinOddDoubledRho n` is strictly decreasing. -/
theorem strictAnti_spinOddDoubledRho (n : ℕ) : StrictAnti (spinOddDoubledRho n) :=
  fun _ _ hij ↦ by simp only [spinOddDoubledRho_apply]; omega

/-- Every entry of `TauCeti.spinOddDoubledRho n` is strictly positive. -/
theorem spinOddDoubledRho_pos (n : ℕ) (i : Fin n) : 0 < spinOddDoubledRho n i := by
  simp only [spinOddDoubledRho_apply]; omega

/-- Half-sum `ρ` of positive roots for `SO (2n + 1)` (`Bₙ`) in `K`: `(n - 1/2, …, 1/2)`. -/
def soOddHalfRho (K : Type*) [Field K] (n : ℕ) (i : Fin n) : K :=
  (2 * ((n : K) - 1 - i) + 1) / 2

@[simp, grind =] theorem soOddHalfRho_apply (K : Type*) [Field K] (n : ℕ)
    (i : Fin n) : soOddHalfRho K n i = (2 * ((n : K) - 1 - i) + 1) / 2 := rfl

/-- `TauCeti.soOddHalfRho` equals `spinOddDoubledRho / 2` in `K`. -/
theorem soOddHalfRho_eq_div_two (K : Type*) [Field K] (n : ℕ) (i : Fin n) :
    soOddHalfRho K n i = (spinOddDoubledRho n i : K) / 2 := by
  simp only [soOddHalfRho_apply, spinOddDoubledRho_apply]; push_cast; ring

/-- `TauCeti.soOddHalfRho` equals `(n - 1 - i) + 1 / 2` in `K`. -/
theorem soOddHalfRho_eq_add_half (K : Type*) [Field K] [CharZero K] (n : ℕ) (i : Fin n) :
    soOddHalfRho K n i = ((n : K) - 1 - i) + 1 / 2 := by rw [soOddHalfRho_apply]; ring

/-- Every entry of `TauCeti.soOddHalfRho` is nonzero in a characteristic-zero field. -/
theorem soOddHalfRho_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) (i : Fin n) :
    soOddHalfRho K n i ≠ 0 :=
  (soOddHalfRho_eq_div_two K n i).symm ▸
    div_ne_zero (by exact_mod_cast (spinOddDoubledRho_pos n i).ne') two_ne_zero

/-! ### Dominant weight predicates -/

/-- Dominant integral weights for `Sp (2n)` (`Cₙ`): `λ₀ ≥ ⋯ ≥ λₙ₋₁ ≥ 0`. -/
def IsSpDominantWeight (n : ℕ) (lam : Fin n → ℤ) : Prop := Antitone lam ∧ ∀ i, 0 ≤ lam i

@[simp, grind =] theorem isSpDominantWeight_iff {n : ℕ} {lam : Fin n → ℤ} :
    IsSpDominantWeight n lam ↔ Antitone lam ∧ ∀ i, 0 ≤ lam i := Iff.rfl

/-- The zero weight is symplectic dominant. -/
theorem isSpDominantWeight_zero (n : ℕ) : IsSpDominantWeight n 0 :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Dominant vector weights for `SO (2n + 1)` (`Bₙ`): `λ₀ ≥ ⋯ ≥ λₙ₋₁ ≥ 0`. -/
def IsSOOddDominantWeight (n : ℕ) (lam : Fin n → ℤ) : Prop := Antitone lam ∧ ∀ i, 0 ≤ lam i

@[simp, grind =] theorem isSOOddDominantWeight_iff {n : ℕ} {lam : Fin n → ℤ} :
    IsSOOddDominantWeight n lam ↔ Antitone lam ∧ ∀ i, 0 ≤ lam i := Iff.rfl

/-- Symplectic (`Cₙ`) and odd orthogonal (`Bₙ`) vector dominant weights coincide. -/
theorem isSpDominantWeight_iff_isSOOddDominantWeight {n : ℕ} {lam : Fin n → ℤ} :
    IsSpDominantWeight n lam ↔ IsSOOddDominantWeight n lam := Iff.rfl

/-- The zero weight is odd-orthogonal dominant. -/
theorem isSOOddDominantWeight_zero (n : ℕ) : IsSOOddDominantWeight n 0 :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Dominant vector weights for `SO (2n)` (`Dₙ`): `|λⱼ| ≤ λᵢ` for all `i < j`. -/
def IsSOEvenDominantWeight (n : ℕ) (lam : Fin n → ℤ) : Prop :=
  ∀ i j : Fin n, i < j → |lam j| ≤ lam i

@[simp, grind =] theorem isSOEvenDominantWeight_iff {n : ℕ} {lam : Fin n → ℤ} :
    IsSOEvenDominantWeight n lam ↔ ∀ i j : Fin n, i < j → |lam j| ≤ lam i := Iff.rfl

/-- The zero weight is even-orthogonal dominant. -/
theorem isSOEvenDominantWeight_zero (n : ℕ) : IsSOEvenDominantWeight n 0 := fun _ _ _ ↦ by simp

section DominantProps
variable {n : ℕ} {lam : Fin n → ℤ}
/-- Every even-orthogonal dominant weight is weakly decreasing. -/
theorem IsSOEvenDominantWeight.antitone (h : IsSOEvenDominantWeight n lam) : Antitone lam :=
  fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun e ↦ e ▸ le_rfl)
    fun hlt ↦ (le_abs_self (lam j)).trans (h i j hlt)

/-- Every coordinate strictly before the last in an `SO (2n)` dominant weight is nonnegative. -/
theorem IsSOEvenDominantWeight.nonneg_of_lt (h : IsSOEvenDominantWeight n lam) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) : 0 ≤ lam i :=
  (abs_nonneg _).trans (h i ⟨(i : ℕ) + 1, hi⟩ (by simp [Fin.lt_def]))

/-- In an `SO (2n + 2)` dominant weight, `|λₙ|` is bounded by every earlier coordinate `λᵢ`. -/
theorem IsSOEvenDominantWeight.abs_last_le {lam : Fin (n + 1) → ℤ}
    (h : IsSOEvenDominantWeight (n + 1) lam) {i : Fin (n + 1)} (hi : i < Fin.last n) :
    |lam (Fin.last n)| ≤ lam i := h i (Fin.last n) hi

/-- Coordinatewise absolute values of an `SO (2n)` dominant weight are weakly decreasing. -/
theorem IsSOEvenDominantWeight.abs_antitone (h : IsSOEvenDominantWeight n lam) :
    Antitone (fun i ↦ (lam i).natAbs) := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact_mod_cast (show ((lam j).natAbs : ℤ) ≤ ((lam i).natAbs : ℤ) by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg ((abs_nonneg _).trans (h i j hlt))]
      exact h i j hlt)

/-- Negating the last coordinate preserves `SO (2n)` dominance. -/
theorem IsSOEvenDominantWeight.neg_last {lam : Fin (n + 1) → ℤ}
    (h : IsSOEvenDominantWeight (n + 1) lam) :
    IsSOEvenDominantWeight (n + 1) (Function.update lam (Fin.last n) (-lam (Fin.last n))) := by
  classical
  intro i j hij
  rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j)))]
  by_cases hj : j = Fin.last n
  · subst hj; simpa only [Function.update_self, abs_neg] using h i (Fin.last n) hij
  · rw [Function.update_of_ne hj]; exact h i j hij

/-- Every symplectic dominant weight is also even-orthogonal dominant. -/
theorem IsSpDominantWeight.isSOEvenDominantWeight (h : IsSpDominantWeight n lam) :
    IsSOEvenDominantWeight n lam := fun i j hij ↦ by rw [abs_of_nonneg (h.2 j)]; exact h.1 hij.le
end DominantProps

/-- Dominant doubled weights for `Spin (2n)`: `|Lⱼ| ≤ Lᵢ` for `i < j` and uniform parity
`Lᵢ % 2 = Lⱼ % 2` (`L = 2 • λ` for vector weights, odd `L` for half-integer spin weights). -/
def IsSpinEvenDominantWeight (n : ℕ) (L : Fin n → ℤ) : Prop :=
  (∀ i j : Fin n, i < j → |L j| ≤ L i) ∧ ∀ i j : Fin n, L i % 2 = L j % 2

@[simp, grind =] theorem isSpinEvenDominantWeight_iff {n : ℕ} {L : Fin n → ℤ} :
    IsSpinEvenDominantWeight n L ↔
      (∀ i j : Fin n, i < j → |L j| ≤ L i) ∧ ∀ i j : Fin n, L i % 2 = L j % 2 := Iff.rfl

/-- Every `Spin (2n)` dominant doubled weight is an `SO (2n)` dominant weight. -/
theorem IsSpinEvenDominantWeight.isSOEvenDominantWeight {n : ℕ} {L : Fin n → ℤ}
    (h : IsSpinEvenDominantWeight n L) : IsSOEvenDominantWeight n L := h.1

/-- The zero weight is a `Spin (2n)` dominant doubled weight. -/
theorem isSpinEvenDominantWeight_zero (n : ℕ) : IsSpinEvenDominantWeight n 0 :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩

private theorem even_or_odd_of_parity {n : ℕ} {L : Fin n → ℤ}
    (hpar : ∀ i j : Fin n, L i % 2 = L j % 2) : (∀ i, Even (L i)) ∨ (∀ i, Odd (L i)) := by
  cases n with
  | zero => exact Or.inl fun i ↦ i.elim0
  | succ _ =>
    rcases Int.even_or_odd (L 0) with h0 | h0
    · exact Or.inl fun i ↦ Int.even_iff.mpr ((hpar i 0).trans (Int.even_iff.mp h0))
    · exact Or.inr fun i ↦ Int.odd_iff.mpr ((hpar i 0).trans (Int.odd_iff.mp h0))

/-- A `Spin (2n)` dominant doubled weight has either all even or all odd coordinates. -/
theorem IsSpinEvenDominantWeight.even_or_odd {n : ℕ} {L : Fin n → ℤ}
    (h : IsSpinEvenDominantWeight n L) : (∀ i, Even (L i)) ∨ (∀ i, Odd (L i)) :=
  even_or_odd_of_parity h.2

/-- Doubling an `SO (2n)` dominant weight yields an even `Spin (2n)` dominant weight. -/
theorem IsSOEvenDominantWeight.two_smul_isSpinEvenDominantWeight {n : ℕ} {lam : Fin n → ℤ}
    (h : IsSOEvenDominantWeight n lam) : IsSpinEvenDominantWeight n (2 • lam) := by
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, abs_mul,
      abs_of_nonneg (zero_le_two : (0 : ℤ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (h i j hij) (zero_le_two : (0 : ℤ) ≤ 2)
  · simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Int.mul_emod_right]

/-- Witness that `![2, 1]` is symplectic (and odd-orthogonal) dominant. -/
theorem isSpDominantWeight_witness : IsSpDominantWeight 2 ![2, 1] :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun i ↦ by fin_cases i <;> decide⟩

/-- Witness that `![1, 2]` fails symplectic dominance. -/
theorem not_isSpDominantWeight_nonantitone : ¬ IsSpDominantWeight 2 ![1, 2] := fun h ↦ by
  have hle : (![1, 2] : Fin 2 → ℤ) 1 ≤ (![1, 2] : Fin 2 → ℤ) 0 := h.1 (by decide); norm_num at hle

/-- Witness that `![2, -1]` is `SO (4)` dominant while failing `Sp (4)` dominance. -/
theorem isSOEvenDominantWeight_witness_neg :
    IsSOEvenDominantWeight 2 ![2, -1] ∧ ¬ IsSpDominantWeight 2 ![2, -1] :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun h ↦ by have hnn : (0 : ℤ) ≤ (![2, -1] : Fin 2 → ℤ) 1 := h.2 1; norm_num at hnn⟩

/-- Witness that `![1, -2]` fails `SO (4)` dominance (`|-2| > 1`). -/
theorem not_isSOEvenDominantWeight_witness : ¬ IsSOEvenDominantWeight 2 ![1, -2] := fun h ↦ by
  have hle := h 0 1 (by decide); norm_num at hle

/-- Witness that `![1, -1]` is a half-spin `Spin (4)` dominant doubled weight. -/
theorem isSpinEvenDominantWeight_witness_odd : IsSpinEvenDominantWeight 2 ![1, -1] := by
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp_all

/-- Witness that `![2, 1]` fails `Spin (4)` dominance (mixed parity). -/
theorem not_isSpinEvenDominantWeight_mixed_parity : ¬ IsSpinEvenDominantWeight 2 ![2, 1] :=
  fun h ↦ by have hp := h.2 0 1; norm_num at hp

/-! ### `YoungDiagram` conversions -/

/-- Totalized `YoungDiagram.ofRowLensFin`: `ofRowLensFin f h` if `Antitone f`, else `⊥`. -/
noncomputable def youngDiagramOfFin (n : ℕ) (f : Fin n → ℕ) : YoungDiagram := by
  classical exact if h : Antitone f then YoungDiagram.ofRowLensFin f h else ⊥

theorem youngDiagramOfFin_eq_ofRowLensFin {n : ℕ} {f : Fin n → ℕ} (h : Antitone f) :
    youngDiagramOfFin n f = YoungDiagram.ofRowLensFin f h := by
  classical simp only [youngDiagramOfFin, h, ↓reduceDIte]

@[simp] theorem rowLen_youngDiagramOfFin_eq_zero_of_le (n : ℕ) (f : Fin n → ℕ) {i : ℕ}
    (hi : n ≤ i) : (youngDiagramOfFin n f).rowLen i = 0 := by
  classical rw [youngDiagramOfFin]; split_ifs with h
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ h hi
  · exact YoungDiagram.rowLen_bot i

@[simp] theorem youngDiagramOfFin_zero (n : ℕ) : youngDiagramOfFin n 0 = ⊥ := by
  have ha : Antitone (0 : Fin n → ℕ) := fun _ _ _ ↦ le_rfl
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < n
  · rw [youngDiagramOfFin_eq_ofRowLensFin ha]
    simpa using YoungDiagram.rowLen_ofRowLensFin (0 : Fin n → ℕ) ha ⟨i, hi⟩
  · rw [rowLen_youngDiagramOfFin_eq_zero_of_le n 0 (Nat.le_of_not_lt hi), YoungDiagram.rowLen_bot]

/-- Convert `lam : Fin n → ℤ` to a `YoungDiagram` with rows `(lam i).toNat` (defaulting to `⊥`). -/
noncomputable def youngDiagramOfNonnegAntitone (n : ℕ) (lam : Fin n → ℤ) : YoungDiagram :=
  youngDiagramOfFin n fun i ↦ (lam i).toNat

/-- Row lengths of `youngDiagramOfNonnegAntitone` on weakly decreasing tuples. -/
theorem rowLen_youngDiagramOfNonnegAntitone {n : ℕ} {lam : Fin n → ℤ} (h : Antitone lam)
    (i : Fin n) : (youngDiagramOfNonnegAntitone n lam).rowLen i = (lam i).toNat := by
  have hnat : Antitone (fun k : Fin n ↦ (lam k).toNat) := fun _ _ hkl ↦ Int.toNat_le_toNat (h hkl)
  rw [youngDiagramOfNonnegAntitone, youngDiagramOfFin_eq_ofRowLensFin hnat,
    YoungDiagram.rowLen_ofRowLensFin]

/-- Integer-cast row lengths recover `lam` on nonnegative weakly decreasing tuples. -/
theorem intCast_rowLen_youngDiagramOfNonnegAntitone {n : ℕ} {lam : Fin n → ℤ}
    (h : IsSpDominantWeight n lam) (i : Fin n) :
    ((youngDiagramOfNonnegAntitone n lam).rowLen i : ℤ) = lam i := by
  rw [rowLen_youngDiagramOfNonnegAntitone h.1 i, Int.toNat_of_nonneg (h.2 i)]

@[simp] theorem rowLen_youngDiagramOfNonnegAntitone_eq_zero_of_le (n : ℕ) (lam : Fin n → ℤ)
    {i : ℕ} (hi : n ≤ i) : (youngDiagramOfNonnegAntitone n lam).rowLen i = 0 :=
  rowLen_youngDiagramOfFin_eq_zero_of_le n _ hi

@[simp] theorem youngDiagramOfNonnegAntitone_zero (n : ℕ) :
    youngDiagramOfNonnegAntitone n 0 = ⊥ := youngDiagramOfFin_zero n

/-- Convert `lam : Fin n → ℤ` to a `YoungDiagram` with rows `|lam i|` (defaulting to `⊥`). -/
noncomputable def youngDiagramOfAbsAntitone (n : ℕ) (lam : Fin n → ℤ) : YoungDiagram :=
  youngDiagramOfFin n fun i ↦ (lam i).natAbs

/-- Row lengths of `youngDiagramOfAbsAntitone` when `|lam|` is weakly decreasing. -/
theorem rowLen_youngDiagramOfAbsAntitone {n : ℕ} {lam : Fin n → ℤ}
    (h : Antitone (fun i : Fin n ↦ (lam i).natAbs)) (i : Fin n) :
    (youngDiagramOfAbsAntitone n lam).rowLen i = (lam i).natAbs := by
  rw [youngDiagramOfAbsAntitone, youngDiagramOfFin_eq_ofRowLensFin h,
    YoungDiagram.rowLen_ofRowLensFin]

/-- Row lengths of `youngDiagramOfAbsAntitone` on `SO (2n)` dominant weights. -/
theorem rowLen_youngDiagramOfAbsAntitone_of_isSOEven {n : ℕ} {lam : Fin n → ℤ}
    (h : IsSOEvenDominantWeight n lam) (i : Fin n) :
    (youngDiagramOfAbsAntitone n lam).rowLen i = (lam i).natAbs :=
  rowLen_youngDiagramOfAbsAntitone h.abs_antitone i

@[simp] theorem rowLen_youngDiagramOfAbsAntitone_eq_zero_of_le (n : ℕ) (lam : Fin n → ℤ)
    {i : ℕ} (hi : n ≤ i) : (youngDiagramOfAbsAntitone n lam).rowLen i = 0 :=
  rowLen_youngDiagramOfFin_eq_zero_of_le n _ hi

@[simp] theorem youngDiagramOfAbsAntitone_zero (n : ℕ) :
    youngDiagramOfAbsAntitone n 0 = ⊥ := youngDiagramOfFin_zero n

/-- Negating the last coordinate does not change `youngDiagramOfAbsAntitone`. -/
theorem youngDiagramOfAbsAntitone_neg_last {n : ℕ} (lam : Fin (n + 1) → ℤ) :
    youngDiagramOfAbsAntitone (n + 1) (Function.update lam (Fin.last n) (-lam (Fin.last n))) =
      youngDiagramOfAbsAntitone (n + 1) lam := by
  classical refine congrArg (youngDiagramOfFin (n + 1)) (funext fun i ↦ ?_)
  by_cases hi : i = Fin.last n
  · subst hi; simp
  · rw [Function.update_of_ne hi]

/-! ### Symplectic (`Cₙ`) Weyl dimension -/

/-- Natural-number Weyl dimension for `Sp (2n)` bridged to `TauCeti.symplecticWeylDimension`. -/
noncomputable def spWeylDim (n : ℕ) (lam : Fin n → ℤ) : ℕ :=
  symplecticWeylDimension n (youngDiagramOfNonnegAntitone n lam)

theorem spWeylDim_def (n : ℕ) (lam : Fin n → ℤ) :
    spWeylDim n lam = symplecticWeylDimension n (youngDiagramOfNonnegAntitone n lam) := rfl

/-- `TauCeti.spWeylDim` is strictly positive. -/
theorem spWeylDim_pos (n : ℕ) (lam : Fin n → ℤ) : 0 < spWeylDim n lam :=
  symplecticWeylDimension_pos n _

@[simp] theorem spWeylDim_zero (lam : Fin 0 → ℤ) : spWeylDim 0 lam = 1 :=
  symplecticWeylDimension_zero _

@[simp] theorem spWeylDim_trivial (n : ℕ) : spWeylDim n 0 = 1 := by
  rw [spWeylDim_def, youngDiagramOfNonnegAntitone_zero, symplecticWeylDimension_bot]

/-- Bridge `spWeylDim` to `symplecticWeylDimension` on a matching `YoungDiagram`. -/
theorem spWeylDim_eq_symplecticWeylDimension {n : ℕ} {lam : Fin n → ℤ} {μ : YoungDiagram}
    (hμ : ∀ i : Fin n, lam i = μ.rowLen i) : spWeylDim n lam = symplecticWeylDimension n μ :=
  symplecticWeylDimension_congr fun i hi ↦ by
    rw [rowLen_youngDiagramOfNonnegAntitone (fun a b h ↦ by
      rw [hμ a, hμ b]; exact_mod_cast μ.rowLen_anti a b h) ⟨i, hi⟩, hμ ⟨i, hi⟩, Int.toNat_natCast]

/-- Division-free defining identity for `TauCeti.spWeylDim` in `ℤ`. -/
theorem spWeylDim_mul_denom {n : ℕ} {lam : Fin n → ℤ} (hlam : IsSpDominantWeight n lam) :
    (spWeylDim n lam : ℤ) * ∏ k ∈ range n, ((2 * k + 1).factorial : ℤ) =
      ∏ i : Fin n, (lam i + spRho n i) *
        ∏ j ∈ Ioi i, ((lam i + spRho n i) ^ 2 - (lam j + spRho n j) ^ 2) := by
  set μ := youngDiagramOfNonnegAntitone n lam
  have h := symplecticWeylDimension_mul_prod_factorial n μ
  rw [symplecticWeylDimensionNumerator_eq_prod_prod] at h
  rw [spWeylDim_def, h, ← prod_fin_mul_Ioi_eq_prod_range_Ico]
  have hs (k : Fin n) : symplecticRhoShift n μ k = lam k + spRho n k := by
    rw [symplecticRhoShift_apply, intCast_rowLen_youngDiagramOfNonnegAntitone hlam k, spRho_apply]
    ring
  exact prod_congr rfl fun i _ ↦ by
    rw [hs i]; exact congrArg _ (prod_congr rfl fun j _ ↦ by rw [hs j])

/-- Product form of the symplectic Weyl dimension formula over any characteristic-zero field. -/
theorem spWeylDim_eq_prod_div {K : Type*} [Field K] [CharZero K] {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) : (spWeylDim n lam : K) =
      ∏ i : Fin n, (((lam i : K) + (spRho n i : K)) / (spRho n i : K) *
        ∏ j ∈ Ioi i, ((((lam i : K) + (spRho n i : K)) ^ 2 -
            ((lam j : K) + (spRho n j : K)) ^ 2) /
          ((spRho n i : K) ^ 2 - (spRho n j : K) ^ 2))) := by
  have hdenZ := spWeylDim_mul_denom (isSpDominantWeight_zero n)
  simp only [spWeylDim_trivial, Nat.cast_one, one_mul, Pi.zero_apply, zero_add] at hdenZ
  exact eq_prod_mul_Ioi_div_of_mul (prod_factorial_two_mul_add_one_pos n)
    (by exact_mod_cast spWeylDim_mul_denom hlam) (by exact_mod_cast hdenZ)

/-! ### Odd orthogonal (`Bₙ`) Weyl dimension -/

/-- Natural-number Weyl dimension for `SO (2n + 1)` bridged to `oddOrthogonalWeylDimension`. -/
noncomputable def soOddWeylDim (n : ℕ) (lam : Fin n → ℤ) : ℕ :=
  oddOrthogonalWeylDimension n (youngDiagramOfNonnegAntitone n lam)

theorem soOddWeylDim_def (n : ℕ) (lam : Fin n → ℤ) :
    soOddWeylDim n lam = oddOrthogonalWeylDimension n (youngDiagramOfNonnegAntitone n lam) := rfl

/-- `TauCeti.soOddWeylDim` is strictly positive. -/
theorem soOddWeylDim_pos (n : ℕ) (lam : Fin n → ℤ) : 0 < soOddWeylDim n lam :=
  oddOrthogonalWeylDimension_pos n _

@[simp] theorem soOddWeylDim_zero (lam : Fin 0 → ℤ) : soOddWeylDim 0 lam = 1 :=
  oddOrthogonalWeylDimension_zero _

@[simp] theorem soOddWeylDim_trivial (n : ℕ) : soOddWeylDim n 0 = 1 := by
  rw [soOddWeylDim_def, youngDiagramOfNonnegAntitone_zero, oddOrthogonalWeylDimension_bot]

/-- Bridge `soOddWeylDim` to `oddOrthogonalWeylDimension` on a matching `YoungDiagram`. -/
theorem soOddWeylDim_eq_oddOrthogonalWeylDimension {n : ℕ} {lam : Fin n → ℤ} {μ : YoungDiagram}
    (hμ : ∀ i : Fin n, lam i = μ.rowLen i) :
    soOddWeylDim n lam = oddOrthogonalWeylDimension n μ :=
  oddOrthogonalWeylDimension_congr fun i hi ↦ by
    rw [rowLen_youngDiagramOfNonnegAntitone (fun a b h ↦ by
      rw [hμ a, hμ b]; exact_mod_cast μ.rowLen_anti a b h) ⟨i, hi⟩, hμ ⟨i, hi⟩, Int.toNat_natCast]

/-- Division-free defining identity for `TauCeti.soOddWeylDim` in `ℤ`. -/
theorem soOddWeylDim_mul_denom {n : ℕ} {lam : Fin n → ℤ} (hlam : IsSOOddDominantWeight n lam) :
    (soOddWeylDim n lam : ℤ) * ∏ k ∈ range n, ((2 * k + 1).factorial : ℤ) =
      ∏ i : Fin n, (2 * (lam i + soEvenRho n i) + 1) *
        ∏ j ∈ Ioi i, ((lam i + soEvenRho n i) - (lam j + soEvenRho n j)) *
          ((lam i + soEvenRho n i) + (lam j + soEvenRho n j) + 1) := by
  set μ := youngDiagramOfNonnegAntitone n lam
  have h := oddOrthogonalWeylDimension_mul_prod_factorial n μ
  rw [oddOrthogonalWeylDimensionNumerator_eq_prod_prod] at h
  rw [soOddWeylDim_def, h, ← prod_fin_mul_Ioi_eq_prod_range_Ico]
  have hs (k : Fin n) : orthogonalRhoShift n μ k = lam k + soEvenRho n k := by
    rw [orthogonalRhoShift_apply, intCast_rowLen_youngDiagramOfNonnegAntitone hlam k,
      soEvenRho_apply]; ring
  exact prod_congr rfl fun i _ ↦ by
    rw [hs i]; exact congrArg _ (prod_congr rfl fun j _ ↦ by rw [hs j])

/-- Product form of the odd-orthogonal Weyl dimension formula over a characteristic-zero field. -/
theorem soOddWeylDim_eq_prod_div {K : Type*} [Field K] [CharZero K] {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) : (soOddWeylDim n lam : K) =
      ∏ i : Fin n, ((((lam i : K) + soOddHalfRho K n i) / soOddHalfRho K n i) *
        ∏ j ∈ Ioi i, ((((lam i : K) + soOddHalfRho K n i) ^ 2 -
            ((lam j : K) + soOddHalfRho K n j) ^ 2) /
          (soOddHalfRho K n i ^ 2 - soOddHalfRho K n j ^ 2))) := by
  have hcast (w : Fin n → ℤ) : ((∏ i : Fin n, (2 * (w i + soEvenRho n i) + 1) *
      ∏ j ∈ Ioi i, ((w i + soEvenRho n i) - (w j + soEvenRho n j)) *
        ((w i + soEvenRho n i) + (w j + soEvenRho n j) + 1) : ℤ) : K) =
      ∏ i : Fin n, (2 * ((w i : K) + soOddHalfRho K n i) * ∏ j ∈ Ioi i,
        (((w i : K) + soOddHalfRho K n i) ^ 2 - ((w j : K) + soOddHalfRho K n j) ^ 2)) := by
    push_cast; refine prod_congr rfl fun i _ ↦ ?_
    rw [show 2 * ((w i : K) + soOddHalfRho K n i) = 2 * ((w i : K) + (soEvenRho n i : K)) + 1 by
      rw [soOddHalfRho_eq_add_half, soEvenRho_apply]; push_cast; ring]
    exact congrArg _ (prod_congr rfl fun j _ ↦ by
      simp only [soOddHalfRho_eq_add_half, soEvenRho_apply]; push_cast; ring)
  have hdenZ := soOddWeylDim_mul_denom (isSOOddDominantWeight_zero n)
  rw [soOddWeylDim_trivial, Nat.cast_one, one_mul] at hdenZ
  have hden := hcast 0; rw [← hdenZ] at hden
  simp only [Pi.zero_apply, Int.cast_zero, zero_add] at hden
  have hnum := hcast lam; rw [← soOddWeylDim_mul_denom hlam] at hnum
  have htwo (a b : K) : a / b = (2 * a) / (2 * b) := (mul_div_mul_left a b two_ne_zero).symm
  simp only [htwo ((lam _ : K) + soOddHalfRho K n _)]
  exact eq_prod_mul_Ioi_div_of_mul (prod_factorial_two_mul_add_one_pos n)
    (by simpa only [Int.cast_mul] using hnum) hden

/-! ### Even orthogonal (`Dₙ`) Weyl dimension -/

/-- Weyl dimension for `SO (2n)` (via `|λₙ₋₁|`), bridged to `evenOrthogonalWeylDimension`. -/
noncomputable def soEvenWeylDim (n : ℕ) (lam : Fin n → ℤ) : ℕ :=
  evenOrthogonalWeylDimension n (youngDiagramOfAbsAntitone n lam)

theorem soEvenWeylDim_def (n : ℕ) (lam : Fin n → ℤ) :
    soEvenWeylDim n lam = evenOrthogonalWeylDimension n (youngDiagramOfAbsAntitone n lam) := rfl

/-- `TauCeti.soEvenWeylDim` is strictly positive. -/
theorem soEvenWeylDim_pos (n : ℕ) (lam : Fin n → ℤ) : 0 < soEvenWeylDim n lam :=
  evenOrthogonalWeylDimension_pos n _

@[simp] theorem soEvenWeylDim_zero (lam : Fin 0 → ℤ) : soEvenWeylDim 0 lam = 1 :=
  evenOrthogonalWeylDimension_zero _

@[simp] theorem soEvenWeylDim_one (lam : Fin 1 → ℤ) : soEvenWeylDim 1 lam = 1 :=
  evenOrthogonalWeylDimension_one _

@[simp] theorem soEvenWeylDim_trivial (n : ℕ) : soEvenWeylDim n 0 = 1 := by
  rw [soEvenWeylDim_def, youngDiagramOfAbsAntitone_zero, evenOrthogonalWeylDimension_bot]

/-- Bridge `soEvenWeylDim` to `evenOrthogonalWeylDimension` on a matching `YoungDiagram`. -/
theorem soEvenWeylDim_eq_evenOrthogonalWeylDimension {n : ℕ} {lam : Fin n → ℤ}
    {μ : YoungDiagram} (hμ : ∀ i : Fin n, (lam i).natAbs = μ.rowLen i) :
    soEvenWeylDim n lam = evenOrthogonalWeylDimension n μ :=
  evenOrthogonalWeylDimension_congr fun i hi ↦ by
    rw [rowLen_youngDiagramOfAbsAntitone (fun a b h ↦ by
      dsimp only; rw [hμ a, hμ b]; exact μ.rowLen_anti a b h) ⟨i, hi⟩, hμ ⟨i, hi⟩]

/-- `TauCeti.soEvenWeylDim` is invariant under negating the last coordinate `λₙ₋₁`. -/
theorem soEvenWeylDim_neg_last {n : ℕ} (lam : Fin (n + 1) → ℤ) :
    soEvenWeylDim (n + 1) (Function.update lam (Fin.last n) (-lam (Fin.last n))) =
      soEvenWeylDim (n + 1) lam := by
  rw [soEvenWeylDim_def, soEvenWeylDim_def, youngDiagramOfAbsAntitone_neg_last]

/-- Rank-`2` (`SO 4`) even-orthogonal Weyl dimension formula, valid for both signs of `λ₁`. -/
theorem soEvenWeylDim_two {lam : Fin 2 → ℤ} (hlam : IsSOEvenDominantWeight 2 lam) :
    (soEvenWeylDim 2 lam : ℤ) = (lam 0 - lam 1 + 1) * (lam 0 + lam 1 + 1) := by
  have h0 : (youngDiagramOfAbsAntitone 2 lam).rowLen 0 = (lam 0).natAbs := by
    simpa using rowLen_youngDiagramOfAbsAntitone_of_isSOEven hlam 0
  have h1 : (youngDiagramOfAbsAntitone 2 lam).rowLen 1 = (lam 1).natAbs := by
    simpa using rowLen_youngDiagramOfAbsAntitone_of_isSOEven hlam 1
  rw [soEvenWeylDim_def, evenOrthogonalWeylDimension_two, h0, h1]
  have hle : (lam 1).natAbs ≤ (lam 0).natAbs := hlam.abs_antitone zero_le_one
  have h0a : ((lam 0).natAbs : ℤ) = lam 0 := by
    rw [Int.natCast_natAbs, abs_of_nonneg (hlam.nonneg_of_lt (i := 0) (by decide))]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, h0a]
  rw [show (lam 0 - ((lam 1).natAbs : ℤ) + 1) * (lam 0 + ((lam 1).natAbs : ℤ) + 1) =
    (lam 0 + 1) ^ 2 - ((lam 1).natAbs : ℤ) ^ 2 by ring, Int.natCast_natAbs, sq_abs]; ring

/-- Division-free identity for `TauCeti.soEvenWeylDim` in `ℤ` (including `λₙ₋₁ < 0`). -/
theorem soEvenWeylDim_mul_denom {n : ℕ} {lam : Fin n → ℤ} (hlam : IsSOEvenDominantWeight n lam) :
    (soEvenWeylDim n lam : ℤ) * ∏ k ∈ range (n - 1), ((k + 1) * (2 * k + 1).factorial : ℤ) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((lam i + soEvenRho n i) ^ 2 - (lam j + soEvenRho n j) ^ 2) := by
  set μ := youngDiagramOfAbsAntitone n lam
  have h := evenOrthogonalWeylDimension_mul_prod_add_one_mul_factorial n μ
  rw [evenOrthogonalWeylDimensionNumerator_eq_prod_prod] at h
  rw [soEvenWeylDim_def, h, ← prod_fin_Ioi_eq_prod_range_Ico]
  have hsq (k : Fin n) : orthogonalRhoShift n μ k ^ 2 = (lam k + soEvenRho n k) ^ 2 := by
    rw [orthogonalRhoShift_apply, rowLen_youngDiagramOfAbsAntitone_of_isSOEven hlam k,
      soEvenRho_apply, Int.natCast_natAbs]
    by_cases hk : (k : ℕ) + 1 < n
    · rw [abs_of_nonneg (hlam.nonneg_of_lt hk)]; ring
    · rw [show (n : ℤ) - 1 - k = 0 by omega, add_zero,
        show |lam k| + (n : ℤ) - 1 - k = |lam k| by omega, sq_abs]
  exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by rw [← hsq i, ← hsq j]; ring

/-- Product form of the even-orthogonal Weyl dimension formula over a characteristic-zero field. -/
theorem soEvenWeylDim_eq_prod_div {K : Type*} [Field K] [CharZero K] {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOEvenDominantWeight n lam) : (soEvenWeylDim n lam : K) =
      ∏ i : Fin n, ∏ j ∈ Ioi i,
        ((((lam i : K) + (soEvenRho n i : K)) ^ 2 - ((lam j : K) + (soEvenRho n j : K)) ^ 2) /
          ((soEvenRho n i : K) ^ 2 - (soEvenRho n j : K) ^ 2)) := by
  have hdenZ := soEvenWeylDim_mul_denom (isSOEvenDominantWeight_zero n)
  simp only [soEvenWeylDim_trivial, Nat.cast_one, one_mul, Pi.zero_apply, zero_add] at hdenZ
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_add] using eq_prod_Ioi_div_of_mul (K := K)
    (prod_add_one_mul_factorial_two_mul_add_one_pos (n - 1)) (soEvenWeylDim_mul_denom hlam) hdenZ

/-! ### Even spin (`Spin (2n)`) doubled-weight Weyl dimension -/

/-- Numerator of the `Spin (2n)` Weyl dimension: `∏_{i < j} ((Lᵢ + 2ρᵢ)² - (Lⱼ + 2ρⱼ)²)`. -/
def spinEvenWeylDimNumerator (n : ℕ) (L : Fin n → ℤ) : ℤ :=
  ∏ i : Fin n, ∏ j ∈ Ioi i,
    ((L i + spinEvenDoubledRho n i) ^ 2 - (L j + spinEvenDoubledRho n j) ^ 2)

theorem spinEvenWeylDimNumerator_def (n : ℕ) (L : Fin n → ℤ) :
    spinEvenWeylDimNumerator n L = ∏ i : Fin n, ∏ j ∈ Ioi i,
      ((L i + spinEvenDoubledRho n i) ^ 2 - (L j + spinEvenDoubledRho n j) ^ 2) := rfl

/-- Denominator of the `Spin (2n)` Weyl dimension: `4^(n(n-1)/2) * ∏_{k<n-1} (k+1)(2k+1)!`. -/
def spinEvenWeylDimDenom (n : ℕ) : ℤ :=
  4 ^ (n * (n - 1) / 2) * ∏ k ∈ range (n - 1), ((k + 1) * (2 * k + 1).factorial : ℤ)

theorem spinEvenWeylDimDenom_def (n : ℕ) : spinEvenWeylDimDenom n =
    4 ^ (n * (n - 1) / 2) * ∏ k ∈ range (n - 1), ((k + 1) * (2 * k + 1).factorial : ℤ) := rfl

/-- The `Spin (2n)` Weyl dimension denominator is strictly positive. -/
theorem spinEvenWeylDimDenom_pos (n : ℕ) : 0 < spinEvenWeylDimDenom n :=
  mul_pos (by positivity) (prod_add_one_mul_factorial_two_mul_add_one_pos (n - 1))

private theorem spinEvenWeylDimNumerator_eq_four_pow_mul {n : ℕ} {L : Fin n → ℤ} {f : ℕ → ℕ → ℤ}
    (hdiff : ∀ i j : Fin n, (L i + spinEvenDoubledRho n i) ^ 2 -
      (L j + spinEvenDoubledRho n j) ^ 2 = 4 * f i j) :
    spinEvenWeylDimNumerator n L =
      4 ^ (n * (n - 1) / 2) * ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n, f i j := by
  rw [spinEvenWeylDimNumerator_def, prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ hdiff i j,
    prod_fin_Ioi_const_mul, prod_fin_Ioi_eq_prod_range_Ico n f]

private theorem spinEvenWeylDimNumerator_two_smul {n : ℕ} (lam : Fin n → ℤ) :
    spinEvenWeylDimNumerator n (2 • lam) = 4 ^ (n * (n - 1) / 2) *
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((lam i + soEvenRho n i) ^ 2 - (lam j + soEvenRho n j) ^ 2) := by
  rw [spinEvenWeylDimNumerator_def,
    prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ show ((2 • lam) i +
      spinEvenDoubledRho n i) ^ 2 - ((2 • lam) j + spinEvenDoubledRho n j) ^ 2 =
      4 * ((lam i + soEvenRho n i) ^ 2 - (lam j + soEvenRho n j) ^ 2) by
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
        spinEvenDoubledRho_eq_two_mul_soEvenRho]; ring,
    prod_fin_Ioi_const_mul]

/-- The `Spin (2n)` denominator equals the numerator evaluated at `L = 0`. -/
theorem spinEvenWeylDimDenom_eq_numerator_zero (n : ℕ) :
    spinEvenWeylDimDenom n = spinEvenWeylDimNumerator n 0 := by
  have h := spinEvenWeylDimNumerator_two_smul (0 : Fin n → ℤ)
  rw [smul_zero] at h; rw [h, spinEvenWeylDimDenom_def]
  exact congrArg _ (by simpa only [soEvenWeylDim_trivial, Nat.cast_one, one_mul] using
    soEvenWeylDim_mul_denom (isSOEvenDominantWeight_zero n))

/-- Negating the last coordinate preserves `TauCeti.spinEvenWeylDimNumerator`. -/
theorem spinEvenWeylDimNumerator_neg_last {n : ℕ} (L : Fin (n + 1) → ℤ) :
    spinEvenWeylDimNumerator (n + 1) (Function.update L (Fin.last n) (-L (Fin.last n))) =
      spinEvenWeylDimNumerator (n + 1) L := by
  classical
  have hsq (k : Fin (n + 1)) : (Function.update L (Fin.last n) (-L (Fin.last n)) k +
      spinEvenDoubledRho (n + 1) k) ^ 2 = (L k + spinEvenDoubledRho (n + 1) k) ^ 2 := by
    by_cases hk : k = Fin.last n
    · subst hk; rw [Function.update_self, show spinEvenDoubledRho (n + 1) (Fin.last n) = 0 by
        simp only [spinEvenDoubledRho_apply, Fin.val_last]; omega, add_zero, add_zero, neg_sq]
    · rw [Function.update_of_ne hk]
  exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by rw [hsq i, hsq j]

/-- For every `SO (2n)` dominant doubled weight `L`, `spinEvenWeylDimNumerator n L` is positive. -/
theorem spinEvenWeylDimNumerator_pos {n : ℕ} {L : Fin n → ℤ}
    (hL : IsSOEvenDominantWeight n L) : 0 < spinEvenWeylDimNumerator n L := by
  refine prod_pos fun i _ ↦ prod_pos fun j hj ↦ ?_
  have hij : i < j := mem_Ioi.mp hj; have habs : |L j| ≤ L i := hL i j hij
  have hsub : 0 < (L i + spinEvenDoubledRho n i) - (L j + spinEvenDoubledRho n j) := by
    have := (le_abs_self (L j)).trans habs; simp only [spinEvenDoubledRho_apply]; omega
  have hadd : 0 < (L i + spinEvenDoubledRho n i) + (L j + spinEvenDoubledRho n j) := by
    have := (neg_le_abs (L j)).trans habs; simp only [spinEvenDoubledRho_apply]; omega
  nlinarith

private theorem prod_two_mul_factorial_eq (n : ℕ) : (∏ k ∈ range n, ((2 * k).factorial : ℤ)) =
    2 ^ (n - 1) * ∏ k ∈ range (n - 1), ((k + 1) * (2 * k + 1).factorial : ℤ) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [prod_range_succ', mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.add_sub_cancel]
    have ht (k : ℕ) : ((2 * (k + 1)).factorial : ℤ) = 2 * ((k + 1) * (2 * k + 1).factorial : ℤ) :=
      by rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    simp_rw [ht, prod_mul_distrib, prod_const, card_range]

private theorem prod_two_mul_factorial_dvd_prod_sub_mul_add_add_one (m : ℕ) (y : ℕ → ℤ) :
    (∏ k ∈ range m, ((2 * k).factorial : ℤ)) ∣
      ∏ k ∈ range m, ∏ l ∈ Ico (k + 1) m, (y k * (y k + 1) - y l * (y l + 1)) := by
  simpa only [one_mul] using prod_dvd_prod_mul_prod_sub m (fun k ↦ y k * (y k + 1)) (fun _ ↦ 1)
    (fun j ↦ ((2 * j).factorial : ℤ))
    (fun j ↦ ∏ c ∈ range j, (Polynomial.X - Polynomial.C ((c : ℤ) * (c + 1))))
    (fun j _ ↦ by rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_range])
    (fun j _ ↦ Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
    (fun i _ j _ ↦ by
      rw [one_mul, Polynomial.eval_prod,
        prod_congr (s₁ := range j) rfl fun c _ ↦ show
          (Polynomial.X - Polynomial.C ((c : ℤ) * (c + 1))).eval (y i * (y i + 1)) =
            (y i - c) * (y i + c + 1) by
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring,
        prod_sub_mul_add_add_one_eq_descPochhammer_eval]
      exact factorial_dvd_descPochhammer_eval (2 * j) (y i + j))

/-- For all-odd doubled weights `L`, `2^(n-1) * spinEvenWeylDimDenom n` divides the numerator. -/
theorem two_pow_mul_spinEvenWeylDimDenom_dvd_numerator_of_odd {n : ℕ} {L : Fin n → ℤ}
    (hodd : ∀ i, Odd (L i)) :
    2 ^ (n - 1) * spinEvenWeylDimDenom n ∣ spinEvenWeylDimNumerator n L := by
  choose a ha using hodd
  let y : ℕ → ℤ := fun k ↦ if hk : k < n then a ⟨k, hk⟩ + soEvenRho n ⟨k, hk⟩ else 0
  have hnum := spinEvenWeylDimNumerator_eq_four_pow_mul (L := L)
    (f := fun k l ↦ y k * (y k + 1) - y l * (y l + 1)) fun i j ↦ by
      have hy (k : Fin n) : y k = a k + soEvenRho n k := by simp only [y, k.isLt, ↓reduceDIte]
      rw [hy i, hy j, ha i, ha j, spinEvenDoubledRho_eq_two_mul_soEvenRho,
        spinEvenDoubledRho_eq_two_mul_soEvenRho]; ring
  rw [hnum, spinEvenWeylDimDenom_def, mul_left_comm (2 ^ (n - 1) : ℤ)]
  have hdvd := prod_two_mul_factorial_dvd_prod_sub_mul_add_add_one n y
  rw [prod_two_mul_factorial_eq] at hdvd; exact mul_dvd_mul_left _ hdvd

/-- Exact divisibility of `spinEvenWeylDimNumerator` whenever `L` has uniform parity. -/
theorem spinEvenWeylDimDenom_dvd_numerator_of_parity {n : ℕ} {L : Fin n → ℤ}
    (hpar : ∀ i j : Fin n, L i % 2 = L j % 2) :
    spinEvenWeylDimDenom n ∣ spinEvenWeylDimNumerator n L := by
  rcases even_or_odd_of_parity hpar with heven | hodd
  · choose a ha using heven
    let b : ℕ → ℤ := fun k ↦ if hk : k < n then a ⟨k, hk⟩ + soEvenRho n ⟨k, hk⟩ else 0
    have hnum := spinEvenWeylDimNumerator_eq_four_pow_mul (L := L)
      (f := fun k l ↦ b k ^ 2 - b l ^ 2) fun i j ↦ by
        have hb (k : Fin n) : b k = a k + soEvenRho n k := by simp only [b, k.isLt, ↓reduceDIte]
        rw [hb i, hb j, ha i, ha j, spinEvenDoubledRho_eq_two_mul_soEvenRho,
          spinEvenDoubledRho_eq_two_mul_soEvenRho]; ring
    rw [hnum, spinEvenWeylDimDenom_def]
    exact mul_dvd_mul_left _ (prod_add_one_mul_factorial_dvd_prod_prod_sq_sub_sq n b)
  · exact dvd_trans (dvd_mul_left _ _) (two_pow_mul_spinEvenWeylDimDenom_dvd_numerator_of_odd hodd)

/-- Exact divisibility of `spinEvenWeylDimNumerator` on all `Spin (2n)` dominant weights. -/
theorem spinEvenWeylDimDenom_dvd_numerator {n : ℕ} {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) : spinEvenWeylDimDenom n ∣ spinEvenWeylDimNumerator n L :=
  spinEvenWeylDimDenom_dvd_numerator_of_parity hL.2

/-- Weyl dimension for `Spin (2n)` on doubled weights `L : Fin n → ℤ` (even: vector, odd: spin). -/
def spinEvenWeylDim (n : ℕ) (L : Fin n → ℤ) : ℕ :=
  (spinEvenWeylDimNumerator n L / spinEvenWeylDimDenom n).toNat

theorem spinEvenWeylDim_def (n : ℕ) (L : Fin n → ℤ) :
    spinEvenWeylDim n L = (spinEvenWeylDimNumerator n L / spinEvenWeylDimDenom n).toNat := rfl

/-- Division-free defining identity for `TauCeti.spinEvenWeylDim` in `ℤ`. -/
theorem spinEvenWeylDim_mul_denom {n : ℕ} {L : Fin n → ℤ} (hL : IsSpinEvenDominantWeight n L) :
    (spinEvenWeylDim n L : ℤ) * spinEvenWeylDimDenom n = spinEvenWeylDimNumerator n L := by
  rw [spinEvenWeylDim_def, Int.toNat_of_nonneg (Int.ediv_nonneg
      (spinEvenWeylDimNumerator_pos hL.1).le (spinEvenWeylDimDenom_pos n).le),
    Int.ediv_mul_cancel (spinEvenWeylDimDenom_dvd_numerator hL)]

/-- `TauCeti.spinEvenWeylDim` is strictly positive on every `Spin (2n)` dominant doubled weight. -/
theorem spinEvenWeylDim_pos {n : ℕ} {L : Fin n → ℤ} (hL : IsSpinEvenDominantWeight n L) :
    0 < spinEvenWeylDim n L := by
  have hpos := spinEvenWeylDimNumerator_pos hL.1; rw [← spinEvenWeylDim_mul_denom hL] at hpos
  exact_mod_cast pos_of_mul_pos_left hpos (spinEvenWeylDimDenom_pos n).le

/-- Product form of the `Spin (2n)` Weyl dimension formula over any characteristic-zero field. -/
theorem spinEvenWeylDim_eq_prod_div {K : Type*} [Field K] [CharZero K] {n : ℕ} {L : Fin n → ℤ}
    (hL : IsSpinEvenDominantWeight n L) : (spinEvenWeylDim n L : K) =
      ∏ i : Fin n, ∏ j ∈ Ioi i,
        ((((L i : K) + (spinEvenDoubledRho n i : K)) ^ 2 -
            ((L j : K) + (spinEvenDoubledRho n j : K)) ^ 2) /
          ((spinEvenDoubledRho n i : K) ^ 2 - (spinEvenDoubledRho n j : K) ^ 2)) := by
  have hden : spinEvenWeylDimDenom n = ∏ i : Fin n, ∏ j ∈ Ioi i,
      (spinEvenDoubledRho n i ^ 2 - spinEvenDoubledRho n j ^ 2) := by
    rw [spinEvenWeylDimDenom_eq_numerator_zero, spinEvenWeylDimNumerator_def]
    simp only [Pi.zero_apply, zero_add]
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_add] using eq_prod_Ioi_div_of_mul (K := K)
    (spinEvenWeylDimDenom_pos n) (spinEvenWeylDim_mul_denom hL) hden

/-- `TauCeti.spinEvenWeylDim` is invariant under negating the last coordinate `Lₙ₋₁`. -/
theorem spinEvenWeylDim_neg_last {n : ℕ} (L : Fin (n + 1) → ℤ) :
    spinEvenWeylDim (n + 1) (Function.update L (Fin.last n) (-L (Fin.last n))) =
      spinEvenWeylDim (n + 1) L := by
  rw [spinEvenWeylDim_def, spinEvenWeylDim_def, spinEvenWeylDimNumerator_neg_last]

/-- Every half-integer spin representation of `Spin (2n)` (odd `L`) has `2^(n-1) ∣ dim`. -/
theorem two_pow_dvd_spinEvenWeylDim_of_odd {n : ℕ} {L : Fin n → ℤ} (hodd : ∀ i, Odd (L i)) :
    2 ^ (n - 1) ∣ spinEvenWeylDim n L := by
  obtain ⟨q, hq⟩ := two_pow_mul_spinEvenWeylDimDenom_dvd_numerator_of_odd hodd
  have hdiv : spinEvenWeylDimNumerator n L / spinEvenWeylDimDenom n = 2 ^ (n - 1) * q := by
    rw [hq, mul_assoc, mul_left_comm (2 ^ (n - 1) : ℤ)]
    exact Int.mul_ediv_cancel_left _ (spinEvenWeylDimDenom_pos n).ne'
  rw [spinEvenWeylDim_def, hdiv]
  rcases le_or_gt 0 q with hq0 | hq0
  · exact ⟨q.toNat, by zify; rw [Int.toNat_of_nonneg (mul_nonneg (by positivity) hq0),
      Int.toNat_of_nonneg hq0]⟩
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq0.le)]
    exact dvd_zero _

/-- On doubled vector weights `2 • lam`, `TauCeti.spinEvenWeylDim` agrees with `soEvenWeylDim`. -/
theorem spinEvenWeylDim_two_mul_eq_soEvenWeylDim {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOEvenDominantWeight n lam) : spinEvenWeylDim n (2 • lam) = soEvenWeylDim n lam := by
  have h1 := spinEvenWeylDim_mul_denom hlam.two_smul_isSpinEvenDominantWeight
  rw [spinEvenWeylDimNumerator_two_smul, ← soEvenWeylDim_mul_denom hlam] at h1
  exact_mod_cast mul_right_cancel₀ (spinEvenWeylDimDenom_pos n).ne'
    (show (spinEvenWeylDim n (2 • lam) : ℤ) * spinEvenWeylDimDenom n =
      (soEvenWeylDim n lam : ℤ) * spinEvenWeylDimDenom n by rw [h1, spinEvenWeylDimDenom_def]; ring)

@[simp] theorem spinEvenWeylDim_zero (L : Fin 0 → ℤ) : spinEvenWeylDim 0 L = 1 := by
  simp [spinEvenWeylDim_def, spinEvenWeylDimNumerator_def, spinEvenWeylDimDenom_def]

@[simp] theorem spinEvenWeylDim_one (L : Fin 1 → ℤ) : spinEvenWeylDim 1 L = 1 := by
  have hn : spinEvenWeylDimNumerator 1 L = 1 := by
    rw [spinEvenWeylDimNumerator_def, Fin.prod_univ_one]; simp
  simp [spinEvenWeylDim_def, hn, spinEvenWeylDimDenom_def]

@[simp] theorem spinEvenWeylDim_trivial (n : ℕ) : spinEvenWeylDim n 0 = 1 := by
  rw [spinEvenWeylDim_def, ← spinEvenWeylDimDenom_eq_numerator_zero,
    Int.ediv_self (spinEvenWeylDimDenom_pos n).ne']; rfl

/-- Closed-form rank-`2` (`Spin 4`) dimension identity in `ℤ`. -/
theorem four_mul_spinEvenWeylDim_two {L : Fin 2 → ℤ} (hL : IsSpinEvenDominantWeight 2 L) :
    4 * (spinEvenWeylDim 2 L : ℤ) = (L 0 + 2) ^ 2 - (L 1) ^ 2 := by
  have h := spinEvenWeylDim_mul_denom hL
  have hden : spinEvenWeylDimDenom 2 = 4 := by simp [spinEvenWeylDimDenom_def]
  have hnum : spinEvenWeylDimNumerator 2 L = (L 0 + 2) ^ 2 - (L 1) ^ 2 := by
    rw [spinEvenWeylDimNumerator_def, Fin.prod_univ_two,
      show Ioi (0 : Fin 2) = {1} by decide, show Ioi (1 : Fin 2) = ∅ by decide]
    simp [spinEvenDoubledRho_apply]
  rw [hden, hnum] at h; linarith

/-! #### Concrete half-spin dimension witnesses -/

/-- Half-spin representation `S⁺` of `Spin 4` has dimension `2`. -/
theorem spinEvenWeylDim_two_spin_pos : spinEvenWeylDim 2 ![1, 1] = 2 := by decide

/-- Half-spin representation `S⁻` of `Spin 4` has dimension `2`. -/
theorem spinEvenWeylDim_two_spin_neg : spinEvenWeylDim 2 ![1, -1] = 2 := by decide

/-- Half-spin representation `S⁺` of `Spin 6` has dimension `4`. -/
theorem spinEvenWeylDim_three_spin : spinEvenWeylDim 3 ![1, 1, 1] = 4 := by decide

/-- Half-spin representation `S⁺` of `Spin 8` has dimension `8`. -/
theorem spinEvenWeylDim_four_spin : spinEvenWeylDim 4 ![1, 1, 1, 1] = 8 := by decide

end TauCeti
