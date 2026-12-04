/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Finite-Field Bilinear Expansion and Sum-Product Incidence Discrepancy

This module proves sharp finite-field Fourier/Plancherel discrepancy bounds for three-coordinate
bilinear sum-product incidences and deduces Garaev's finite-field expansion theorems for
`A * B + C` and `(A + B) * C`, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Three-coordinate sum-product incidence count**: defines `Finset.fieldSumProdCount U W` for
   `U, W : Finset (R × R × R)` counting pairs `(u, w) ∈ U × W` with
   `u.1 * w.1 + u.2.1 * w.2.1 = u.2.2 + w.2.2`, together with unfolding, empty-set, cardinality,
   monotonicity, and symmetry lemmas.
2. **Sharp Fourier/Plancherel discrepancy bound**: over any finite field `𝔽` of order `q`, proves
   `|N(U, W) - #U * #W / q| ≤ q * √(#U * #W)` (optimal constant `1`) via additive character
   orthogonality, 2D Plancherel in the first two coordinates, 1D Parseval in the third coordinate,
   and Cauchy–Schwarz.
3. **Unconditional `A * B + C` expansion (Garaev)**: reduces the six-variable energy of
   `a * b + c` to `fieldSumProdCount`, giving `#A * #B * #C * q ≤ #(A * B + C) * (#A * #B * #C +
   q ^ 2)`, `(1 / 2) * min q (#A * #B * #C / q) ≤ #(A * B + C)`, and uniform positive-proportion
   expansion for every `c₀ > 0`.
4. **Sharp `(A + B) * C` expansion**: under `0 ∉ C`, gives the same exact bound
   `#A * #B * #C * q ≤ #((A + B) * C) * (#A * #B * #C + q ^ 2)`, `(1 / 2) * min q (#A * #B * #C /
   q) ≤ #((A + B) * C)`, positive-proportion expansion for every `c₀ > 0` under `0 ∉ C`, and
   unconditional positive-proportion expansion for every `c₀ > 1` by erasing `0` from `C`.
5. **Sharpness counterexample and `ZMod 3` witnesses**: refutes uniform positive-proportion
   expansion for `(A + B) * C` without `0 ∉ C` at every `c₀ ≤ 1` via `ZMod p` (`A = B = univ`,
   `C = {0}`), and records concrete nontrivial witnesses on `ZMod 3`.

## Main definitions

* `Finset.fieldSumProdCount`: three-coordinate bilinear sum-product incidence count `N(U, W)` for
  finite subsets `U, W ⊆ R × R × R`.

## Main results

* `Finset.fieldSumProdCount_def`, `Finset.fieldSumProdCount_empty_left`,
  `Finset.fieldSumProdCount_empty_right`, `Finset.fieldSumProdCount_le_card_mul`,
  `Finset.fieldSumProdCount_mono`, `Finset.fieldSumProdCount_comm`: basic API for
  `Finset.fieldSumProdCount`.
* `Finset.abs_fieldSumProdCount_sub_le`, `Finset.fieldSumProdCount_le`: sharp Fourier/Plancherel
  discrepancy and upper bound over any finite field.
* `Finset.mul_card_le_card_mul_add_mul`, `Finset.min_div_le_card_mul_add_field`,
  `Finset.exists_pos_card_field_le_card_mul_add`: Garaev's unconditional `A * B + C` bounds.
* `Finset.mul_card_le_card_add_mul_mul_of_zero_notMem`,
  `Finset.min_div_le_card_add_mul_field_of_zero_notMem`,
  `Finset.exists_pos_card_field_le_card_add_mul_of_zero_notMem`,
  `Finset.exists_pos_card_field_le_card_add_mul_of_one_lt`: Garaev's `(A + B) * C` bounds under
  `0 ∉ C` and above threshold `c₀ > 1`.
* `Finset.not_exists_pos_card_field_le_card_add_mul_of_le_one`,
  `Finset.not_forall_exists_pos_card_field_le_card_add_mul_without_zero_notMem`: sharpness
  counterexample at `c₀ ≤ 1`.
* `Finset.fieldSumProdCount_zmod_three_witness`, `Finset.bilinear_expansion_zmod_three_witness`:
  concrete nontrivial witnesses on `ZMod 3`.

## References

* M. Z. Garaev, *An explicit sum-product estimate in 𝔽_p*, International Mathematics Research
  Notices (2007), rnm035, doi:10.1093/imrn/rnm035.
* M. Z. Garaev, *The sum-product estimate for large subsets of prime fields*, Proceedings of the
  American Mathematical Society **136** (2008), no. 8, 2735--2739,
  doi:10.1090/s0002-9939-08-09386-6.
* N. H. Katz and C.-Y. Shen, *A slight improvement to Garaev's sum product estimate*, Proceedings of
  the American Mathematical Society **136** (2008), no. 7, 2499--2504,
  doi:10.1090/s0002-9939-08-09385-4.
* R. Lidl and H. Niederreiter, *Introduction to Finite Fields and their Applications*, Cambridge
  University Press (1994), doi:10.1017/cbo9781139172769.

## Tags

additive combinatorics, finite fields, sum-product, bilinear expansion, Fourier analysis, Garaev
-/

public section

open scoped BigOperators Pointwise

namespace Finset

/-! ### Three-coordinate sum-product incidence count -/

section IncidenceDefs

variable {R : Type*} [Add R] [Mul R]

/-- The number of pairs `(u, w) ∈ U × W` of triples in `R × R × R` satisfying the three-coordinate
bilinear sum-product equation `u.1 * w.1 + u.2.1 * w.2.1 = u.2.2 + w.2.2`. -/
@[expose] noncomputable def fieldSumProdCount (U W : Finset (R × R × R)) : ℕ := by
  classical
  exact #((U ×ˢ W).filter fun p ↦ p.1.1 * p.2.1 + p.1.2.1 * p.2.2.1 = p.1.2.2 + p.2.2.2)

/-- Unfolding identity for `Finset.fieldSumProdCount` using any decidable equality on `R`. -/
theorem fieldSumProdCount_def [DecidableEq R] (U W : Finset (R × R × R)) :
    fieldSumProdCount U W =
      #((U ×ˢ W).filter fun p ↦ p.1.1 * p.2.1 + p.1.2.1 * p.2.2.1 = p.1.2.2 + p.2.2.2) := by
  rw [fieldSumProdCount]; congr 1; ext p; simp only [mem_filter]

@[simp]
theorem fieldSumProdCount_empty_left (W : Finset (R × R × R)) :
    fieldSumProdCount (∅ : Finset (R × R × R)) W = 0 := by
  classical simp [fieldSumProdCount_def]

@[simp]
theorem fieldSumProdCount_empty_right (U : Finset (R × R × R)) :
    fieldSumProdCount U (∅ : Finset (R × R × R)) = 0 := by
  classical simp [fieldSumProdCount_def]

/-- Trivial cardinality bound `fieldSumProdCount U W ≤ #U * #W`. -/
theorem fieldSumProdCount_le_card_mul (U W : Finset (R × R × R)) :
    fieldSumProdCount U W ≤ #U * #W := by
  classical rw [fieldSumProdCount_def, ← card_product]; exact card_filter_le _ _

/-- Monotonicity of `Finset.fieldSumProdCount` in both arguments. -/
@[gcongr]
theorem fieldSumProdCount_mono {U₁ U₂ W₁ W₂ : Finset (R × R × R)}
    (hU : U₁ ⊆ U₂) (hW : W₁ ⊆ W₂) :
    fieldSumProdCount U₁ W₁ ≤ fieldSumProdCount U₂ W₂ := by
  classical
  rw [fieldSumProdCount_def, fieldSumProdCount_def]
  exact card_le_card (filter_subset_filter _ (product_subset_product hU hW))

end IncidenceDefs

/-- Symmetry of `Finset.fieldSumProdCount` when addition and multiplication are commutative. -/
theorem fieldSumProdCount_comm {R : Type*} [AddCommMagma R] [CommMagma R]
    (U W : Finset (R × R × R)) :
    fieldSumProdCount U W = fieldSumProdCount W U := by
  classical
  rw [fieldSumProdCount_def, fieldSumProdCount_def]
  refine card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun q hq ↦ ?_)
  · rcases mem_filter.mp hp with ⟨hp_mem, hp_eq⟩
    rcases mem_product.mp hp_mem with ⟨hu, hw⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hu⟩, by simpa [mul_comm, add_comm] using hp_eq⟩
  · rcases mem_filter.mp hq with ⟨hq_mem, hq_eq⟩
    rcases mem_product.mp hq_mem with ⟨hw, hu⟩
    exact ⟨q.swap, mem_filter.mpr ⟨mem_product.mpr ⟨hu, hw⟩,
      by simpa [mul_comm, add_comm] using hq_eq⟩, Prod.swap_swap q⟩

/-! ### Sharp Fourier/Plancherel discrepancy bound over finite fields -/

section FourierDiscrepancy

private lemma sum_prod_prod_eq {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α × α × α → M) :
    ∑ x : α × α, ∑ z : α, f (x.1, x.2, z) = ∑ u : α × α × α, f u := by
  rw [Fintype.sum_prod_type]
  symm; rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

variable {𝔽 : Type*} [Field 𝔽]

private lemma exists_nontrivial_addChar [Finite 𝔽] : ∃ ψ : AddChar 𝔽 ℂ, ψ ≠ 1 := by
  have := Fintype.ofFinite 𝔽
  have hcard : 1 < Fintype.card (AddChar 𝔽 ℂ) := by
    rw [AddChar.card_eq]; exact Fintype.one_lt_card
  exact Fintype.exists_ne_of_one_lt_card hcard 1

private lemma starRingEnd_addChar_apply [Finite 𝔽] (ψ : AddChar 𝔽 ℂ) (a : 𝔽) :
    starRingEnd ℂ (ψ a) = ψ (-a) := by
  have hchar : 0 < ringChar 𝔽 := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite 𝔽)
  rw [AddChar.starComp_apply hchar, AddChar.inv_apply', AddChar.map_neg_eq_inv]

variable [Fintype 𝔽]

private def thirdCoordCharSum [DecidableEq 𝔽] (ψ : AddChar 𝔽 ℂ) (U : Finset (𝔽 × 𝔽 × 𝔽))
    (t : 𝔽) (x : 𝔽 × 𝔽) : ℂ :=
  ∑ z : 𝔽, if (x.1, x.2, z) ∈ U then ψ (-(t * z)) else 0

private lemma sum_thirdCoordCharSum_mul [DecidableEq 𝔽] (ψ : AddChar 𝔽 ℂ)
    (U : Finset (𝔽 × 𝔽 × 𝔽)) (t : 𝔽) (g : 𝔽 × 𝔽 → ℂ) :
    ∑ x : 𝔽 × 𝔽, thirdCoordCharSum ψ U t x * g x =
      ∑ u ∈ U, ψ (-(t * u.2.2)) * g (u.1, u.2.1) := by
  have hexpand :
      ∑ x : 𝔽 × 𝔽, thirdCoordCharSum ψ U t x * g x =
        ∑ x : 𝔽 × 𝔽, ∑ z : 𝔽, if (x.1, x.2, z) ∈ U then ψ (-(t * z)) * g x else 0 :=
    sum_congr rfl fun _ _ ↦ by simp only [thirdCoordCharSum, sum_mul, ite_mul, zero_mul]
  rw [hexpand, sum_prod_prod_eq (fun u ↦ if u ∈ U then ψ (-(t * u.2.2)) * g (u.1, u.2.1) else 0),
    ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- One-dimensional Parseval identity in the third coordinate:
`∑ t, ∑ x, ‖thirdCoordCharSum ψ U t x‖ ^ 2 = |𝔽| * #U`. -/
private lemma sum_thirdCoordCharSum_norm_sq [DecidableEq 𝔽] {ψ : AddChar 𝔽 ℂ}
    (hψ : ψ.IsPrimitive) (U : Finset (𝔽 × 𝔽 × 𝔽)) :
    ∑ t : 𝔽, ∑ x : 𝔽 × 𝔽, ‖thirdCoordCharSum ψ U t x‖ ^ 2 =
      (Fintype.card 𝔽 : ℝ) * (#U : ℝ) := by
  apply Complex.ofReal_injective; push_cast
  -- Step 1: Evaluate the frequency sum on each `(x₁, x₂)` fiber via 1D character orthogonality.
  have hfiber (x : 𝔽 × 𝔽) :
      ∑ t : 𝔽, ((‖thirdCoordCharSum ψ U t x‖ : ℂ) ^ 2) =
        ∑ z : 𝔽, if (x.1, x.2, z) ∈ U then (Fintype.card 𝔽 : ℂ) else 0 := by
    have hconj (t : 𝔽) :
        starRingEnd ℂ (thirdCoordCharSum ψ U t x) =
          ∑ z : 𝔽, if (x.1, x.2, z) ∈ U then ψ (t * z) else 0 := by
      simp only [thirdCoordCharSum, map_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      split_ifs
      · rw [starRingEnd_addChar_apply, neg_neg]
      · exact map_zero _
    have hterm (t : 𝔽) :
        ((‖thirdCoordCharSum ψ U t x‖ : ℂ) ^ 2) =
          ∑ z₁ : 𝔽, ∑ z₂ : 𝔽,
            if (x.1, x.2, z₁) ∈ U ∧ (x.1, x.2, z₂) ∈ U then ψ (t * (z₁ - z₂)) else 0 := by
      rw [← Complex.conj_mul', hconj, thirdCoordCharSum, sum_mul_sum]
      refine sum_congr rfl fun z₁ _ ↦ sum_congr rfl fun z₂ _ ↦ ?_
      by_cases h1 : (x.1, x.2, z₁) ∈ U <;> by_cases h2 : (x.1, x.2, z₂) ∈ U
      · simp only [h1, h2, and_self, ↓reduceIte, ← AddChar.map_add_eq_mul]; congr 1; ring
      all_goals simp [h1, h2]
    simp_rw [hterm]
    rw [sum_comm]; conv_lhs => arg 2; ext z₁; rw [sum_comm]
    refine sum_congr rfl fun z₁ _ ↦ ?_
    by_cases h1 : (x.1, x.2, z₁) ∈ U
    · simp only [h1, true_and, ↓reduceIte]
      refine (sum_eq_single z₁ (fun z₂ _ hne ↦ ?_) (fun h ↦ absurd (mem_univ z₁) h)).trans
        (by simp [h1])
      by_cases h2 : (x.1, x.2, z₂) ∈ U
      · simp only [h2, ↓reduceIte, AddChar.sum_mulShift (ψ := ψ) (z₁ - z₂) hψ]
        simp [sub_eq_zero, Ne.symm hne]
      · simp [h2]
    · simp [h1]
  -- Step 2: Sum over all fibers `(x₁, x₂) ∈ 𝔽 × 𝔽` to recover `|𝔽| * #U`.
  rw [sum_comm]; simp_rw [hfiber]
  rw [sum_prod_prod_eq (fun u ↦ if u ∈ U then (Fintype.card 𝔽 : ℂ) else 0),
    ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- Two-dimensional Plancherel identity for the bilinear Fourier transform at nonzero frequency
`t ≠ 0`. -/
private lemma sum_norm_sq_bilinearFourier {ψ : AddChar 𝔽 ℂ}
    (hψ : ψ.IsPrimitive) {t : 𝔽} (ht : t ≠ 0) (g : 𝔽 × 𝔽 → ℂ) :
    ∑ u : 𝔽 × 𝔽, ‖∑ w : 𝔽 × 𝔽, g w * ψ (t * (u.1 * w.1 + u.2 * w.2))‖ ^ 2 =
      (Fintype.card 𝔽 : ℝ) ^ 2 * ∑ w : 𝔽 × 𝔽, ‖g w‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective; push_cast
  -- Step 1: Expand each squared norm into a double sum over `w₁, w₂ ∈ 𝔽 × 𝔽`.
  have hterm (u : 𝔽 × 𝔽) :
      ((‖∑ w : 𝔽 × 𝔽, g w * ψ (t * (u.1 * w.1 + u.2 * w.2))‖ : ℂ) ^ 2) =
        ∑ w₁ : 𝔽 × 𝔽, ∑ w₂ : 𝔽 × 𝔽, starRingEnd ℂ (g w₁) * g w₂ *
          (ψ (u.1 * (t * (w₂.1 - w₁.1))) * ψ (u.2 * (t * (w₂.2 - w₁.2)))) := by
    rw [← Complex.conj_mul', map_sum]
    simp_rw [map_mul, starRingEnd_addChar_apply]
    rw [sum_mul_sum]
    refine sum_congr rfl fun w₁ _ ↦ sum_congr rfl fun w₂ _ ↦ ?_
    have hψ_mul :
        ψ (-(t * (u.1 * w₁.1 + u.2 * w₁.2))) * ψ (t * (u.1 * w₂.1 + u.2 * w₂.2)) =
          ψ (u.1 * (t * (w₂.1 - w₁.1))) * ψ (u.2 * (t * (w₂.2 - w₁.2))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    rw [← hψ_mul]; ring
  -- Step 2: Swap sums and collapse the inner sum over `u ∈ 𝔽 × 𝔽` onto the diagonal `w₂ = w₁`.
  simp_rw [hterm]
  rw [sum_comm]; conv_lhs => arg 2; ext w₁; rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun w₁ _ ↦ ?_
  have hinner (w₂ : 𝔽 × 𝔽) :
      ∑ u : 𝔽 × 𝔽, starRingEnd ℂ (g w₁) * g w₂ *
          (ψ (u.1 * (t * (w₂.1 - w₁.1))) * ψ (u.2 * (t * (w₂.2 - w₁.2)))) =
        if w₂ = w₁ then (Fintype.card 𝔽 : ℂ) ^ 2 * (starRingEnd ℂ (g w₁) * g w₁) else 0 := by
    rw [← mul_sum, Fintype.sum_prod_type]
    change starRingEnd ℂ (g w₁) * g w₂ *
        ∑ x : 𝔽, ∑ y : 𝔽, ψ (x * (t * (w₂.1 - w₁.1))) * ψ (y * (t * (w₂.2 - w₁.2))) = _
    rw [← sum_mul_sum, AddChar.sum_mulShift (ψ := ψ) (t * (w₂.1 - w₁.1)) hψ,
      AddChar.sum_mulShift (ψ := ψ) (t * (w₂.2 - w₁.2)) hψ]
    simp only [mul_eq_zero, ht, false_or, sub_eq_zero]
    by_cases hw : w₂ = w₁
    · subst hw; simp [sq, mul_comm, mul_left_comm]
    · simp only [hw, ↓reduceIte]
      by_cases h1 : w₂.1 = w₁.1
      · simp [h1, show w₂.2 ≠ w₁.2 from fun h2 ↦ hw (Prod.ext h1 h2)]
      · simp [h1]
  simp_rw [hinner]; rw [sum_ite_eq' univ w₁]; simp [Complex.conj_mul']

/-- Expresses `|𝔽| * fieldSumProdCount U W - #U * #W` as a sum over nonzero frequencies `t ≠ 0`. -/
private lemma fieldSumProdCount_discrepancy_eq_sum [DecidableEq 𝔽] {ψ : AddChar 𝔽 ℂ}
    (hψ : ψ.IsPrimitive) (U W : Finset (𝔽 × 𝔽 × 𝔽)) :
    (((Fintype.card 𝔽 : ℝ) * (fieldSumProdCount U W : ℝ) - (#U : ℝ) * (#W : ℝ) : ℝ) : ℂ) =
      ∑ t ∈ univ.erase (0 : 𝔽),
        ∑ u : 𝔽 × 𝔽, thirdCoordCharSum ψ U t u *
          ∑ w : 𝔽 × 𝔽, thirdCoordCharSum ψ W t w * ψ (t * (u.1 * w.1 + u.2 * w.2)) := by
  -- Step 1: Detect the incidence equation via additive character orthogonality.
  have hcount :
      (Fintype.card 𝔽 : ℂ) * (fieldSumProdCount U W : ℂ) =
        ∑ t : 𝔽, ∑ u ∈ U, ∑ w ∈ W,
          ψ (t * (u.1 * w.1 + u.2.1 * w.2.1 - u.2.2 - w.2.2)) := by
    rw [sum_comm]; conv_rhs => arg 2; ext u; rw [sum_comm]
    have horth :
        (∑ u ∈ U, ∑ w ∈ W, ∑ t : 𝔽,
            ψ (t * (u.1 * w.1 + u.2.1 * w.2.1 - u.2.2 - w.2.2))) =
          ∑ p ∈ U ×ˢ W, if p.1.1 * p.2.1 + p.1.2.1 * p.2.2.1 = p.1.2.2 + p.2.2.2 then
            (Fintype.card 𝔽 : ℂ) else 0 := by
      rw [sum_product]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ ?_
      rw [AddChar.sum_mulShift (ψ := ψ) (u.1 * w.1 + u.2.1 * w.2.1 - u.2.2 - w.2.2) hψ]
      simp [sub_sub, sub_eq_zero]
    rw [horth, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm, fieldSumProdCount_def]
  -- Step 2: Peel off `t = 0` and factor each nonzero frequency into third-coordinate fiber sums.
  have hsplit :
      (∑ t : 𝔽, ∑ u ∈ U, ∑ w ∈ W, ψ (t * (u.1 * w.1 + u.2.1 * w.2.1 - u.2.2 - w.2.2))) =
        (#U : ℂ) * (#W : ℂ) + ∑ t ∈ univ.erase (0 : 𝔽), ∑ u ∈ U, ∑ w ∈ W,
          ψ (t * (u.1 * w.1 + u.2.1 * w.2.1 - u.2.2 - w.2.2)) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : 𝔽))]; congr 1; simp [sum_const, nsmul_eq_mul]
  have hfreq (t : 𝔽) :
      (∑ u ∈ U, ∑ w ∈ W, ψ (t * (u.1 * w.1 + u.2.1 * w.2.1 - u.2.2 - w.2.2))) =
        ∑ u : 𝔽 × 𝔽, thirdCoordCharSum ψ U t u *
          ∑ w : 𝔽 × 𝔽, thirdCoordCharSum ψ W t w * ψ (t * (u.1 * w.1 + u.2 * w.2)) := by
    rw [sum_thirdCoordCharSum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_thirdCoordCharSum_mul, mul_sum]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [← AddChar.map_add_eq_mul]; congr 1; ring
  have hsub :
      (Fintype.card 𝔽 : ℂ) * (fieldSumProdCount U W : ℂ) - (#U : ℂ) * (#W : ℂ) =
        ∑ t ∈ univ.erase (0 : 𝔽), ∑ u : 𝔽 × 𝔽, thirdCoordCharSum ψ U t u *
          ∑ w : 𝔽 × 𝔽, thirdCoordCharSum ψ W t w * ψ (t * (u.1 * w.1 + u.2 * w.2)) := by
    rw [hcount, hsplit, add_sub_cancel_left]
    exact sum_congr rfl fun t _ ↦ hfreq t
  simpa using hsub

/-- Per-frequency Cauchy–Schwarz + 2D Plancherel bound for a nonzero frequency `t ≠ 0`. -/
private lemma norm_freq_term_le [DecidableEq 𝔽] {ψ : AddChar 𝔽 ℂ} (hψ : ψ.IsPrimitive)
    (U W : Finset (𝔽 × 𝔽 × 𝔽)) {t : 𝔽} (ht : t ≠ 0) :
    ‖∑ u : 𝔽 × 𝔽, thirdCoordCharSum ψ U t u *
        ∑ w : 𝔽 × 𝔽, thirdCoordCharSum ψ W t w * ψ (t * (u.1 * w.1 + u.2 * w.2))‖ ≤
      (Fintype.card 𝔽 : ℝ) *
        Real.sqrt (∑ u : 𝔽 × 𝔽, ‖thirdCoordCharSum ψ U t u‖ ^ 2) *
        Real.sqrt (∑ w : 𝔽 × 𝔽, ‖thirdCoordCharSum ψ W t w‖ ^ 2) := by
  let g : 𝔽 × 𝔽 → ℂ := fun u ↦
    ∑ w : 𝔽 × 𝔽, thirdCoordCharSum ψ W t w * ψ (t * (u.1 * w.1 + u.2 * w.2))
  have htri : ‖∑ u : 𝔽 × 𝔽, thirdCoordCharSum ψ U t u * g u‖ ≤
      ∑ u : 𝔽 × 𝔽, ‖thirdCoordCharSum ψ U t u‖ * ‖g u‖ :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ ↦ norm_mul _ _)
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (𝔽 × 𝔽))
    (fun u ↦ ‖thirdCoordCharSum ψ U t u‖) (fun u ↦ ‖g u‖)
  rw [sum_norm_sq_bilinearFourier hψ ht (thirdCoordCharSum ψ W t)] at hcs
  refine htri.trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hcs.trans_eq ?_))
  rw [mul_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  ring

/-- **Sharp Fourier/Plancherel discrepancy bound** for three-coordinate sum-product incidences
over a finite field `𝔽` of order `q`:
`|fieldSumProdCount U W - #U * #W / q| ≤ q * √(#U * #W)`. -/
theorem abs_fieldSumProdCount_sub_le (U W : Finset (𝔽 × 𝔽 × 𝔽)) :
    |(fieldSumProdCount U W : ℝ) - (#U : ℝ) * (#W : ℝ) / (Fintype.card 𝔽 : ℝ)| ≤
      (Fintype.card 𝔽 : ℝ) * Real.sqrt ((#U : ℝ) * (#W : ℝ)) := by
  classical
  -- Step 1: Choose a primitive additive character and record 1D Parseval bounds in `t ≠ 0`.
  obtain ⟨ψ, hψ_ne⟩ := exists_nontrivial_addChar (𝔽 := 𝔽)
  have hψ : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ_ne
  set q : ℝ := (Fintype.card 𝔽 : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let a : 𝔽 → ℝ := fun t ↦ ∑ u : 𝔽 × 𝔽, ‖thirdCoordCharSum ψ U t u‖ ^ 2
  let b : 𝔽 → ℝ := fun t ↦ ∑ w : 𝔽 × 𝔽, ‖thirdCoordCharSum ψ W t w‖ ^ 2
  have ha_nn (t : 𝔽) : 0 ≤ a t := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_nn (t : 𝔽) : 0 ≤ b t := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_a : ∑ t ∈ univ.erase (0 : 𝔽), a t ≤ q * (#U : ℝ) :=
    (sum_le_univ_sum_of_nonneg ha_nn).trans_eq (sum_thirdCoordCharSum_norm_sq hψ U)
  have hsum_b : ∑ t ∈ univ.erase (0 : 𝔽), b t ≤ q * (#W : ℝ) :=
    (sum_le_univ_sum_of_nonneg hb_nn).trans_eq (sum_thirdCoordCharSum_norm_sq hψ W)
  -- Step 2: Bound each nonzero frequency via 2D Plancherel and sum via Cauchy–Schwarz in `t`.
  have hdisc_le :
      |q * (fieldSumProdCount U W : ℝ) - (#U : ℝ) * (#W : ℝ)| ≤
        q * ∑ t ∈ univ.erase (0 : 𝔽), Real.sqrt (a t) * Real.sqrt (b t) := by
    have hnorm :
        |q * (fieldSumProdCount U W : ℝ) - (#U : ℝ) * (#W : ℝ)| =
          ‖∑ t ∈ univ.erase (0 : 𝔽), ∑ u : 𝔽 × 𝔽, thirdCoordCharSum ψ U t u *
            ∑ w : 𝔽 × 𝔽, thirdCoordCharSum ψ W t w * ψ (t * (u.1 * w.1 + u.2 * w.2))‖ := by
      rw [← fieldSumProdCount_discrepancy_eq_sum hψ U W, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht ↦ ?_)
    simpa only [a, b, q, mul_assoc] using norm_freq_term_le hψ U W (mem_erase.mp ht).1
  have hsqrt_t :
      ∑ t ∈ univ.erase (0 : 𝔽), Real.sqrt (a t) * Real.sqrt (b t) ≤
        q * Real.sqrt ((#U : ℝ) * (#W : ℝ)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc
      (∑ t ∈ univ.erase (0 : 𝔽), Real.sqrt (a t) * Real.sqrt (b t)) ^ 2
          ≤ (∑ t ∈ univ.erase (0 : 𝔽), (Real.sqrt (a t)) ^ 2) *
              (∑ t ∈ univ.erase (0 : 𝔽), (Real.sqrt (b t)) ^ 2) :=
            sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ t ∈ univ.erase (0 : 𝔽), a t) * (∑ t ∈ univ.erase (0 : 𝔽), b t) := by
            congr 1
            · exact sum_congr rfl fun t _ ↦ Real.sq_sqrt (ha_nn t)
            · exact sum_congr rfl fun t _ ↦ Real.sq_sqrt (hb_nn t)
      _ ≤ (q * (#U : ℝ)) * (q * (#W : ℝ)) :=
            mul_le_mul hsum_a hsum_b (sum_nonneg fun t _ ↦ hb_nn t) (by positivity)
      _ = (q * Real.sqrt ((#U : ℝ) * (#W : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  -- Step 3: Divide through by `q > 0`.
  have hdiv_eq :
      |(fieldSumProdCount U W : ℝ) - (#U : ℝ) * (#W : ℝ) / q| =
        |q * (fieldSumProdCount U W : ℝ) - (#U : ℝ) * (#W : ℝ)| / q := by
    conv_rhs => arg 2; rw [← abs_of_pos hq_pos]
    rw [← abs_div]; congr 1; field_simp [hq_pos.ne']
  rw [hdiv_eq, div_le_iff₀ hq_pos]
  exact (hdisc_le.trans (mul_le_mul_of_nonneg_left hsqrt_t hq_pos.le)).trans_eq (by ring)

/-- Upper-bound corollary of `Finset.abs_fieldSumProdCount_sub_le`:
`fieldSumProdCount U W ≤ #U * #W / q + q * √(#U * #W)`. -/
theorem fieldSumProdCount_le (U W : Finset (𝔽 × 𝔽 × 𝔽)) :
    (fieldSumProdCount U W : ℝ) ≤
      (#U : ℝ) * (#W : ℝ) / (Fintype.card 𝔽 : ℝ) +
        (Fintype.card 𝔽 : ℝ) * Real.sqrt ((#U : ℝ) * (#W : ℝ)) := by
  linarith [(abs_le.mp (abs_fieldSumProdCount_sub_le U W)).2]

end FourierDiscrepancy

/-! ### Shared Cauchy–Schwarz fiber and expansion reduction helpers -/

section ExpansionHelpers

/-- Cauchy–Schwarz over fibers combined with `fieldSumProdCount_le`: whenever `f : α → 𝔽` sends
`D` into `S` and its coincidence energy is at most `fieldSumProdCount U W` with `#U * #W = #D ^ 2`,
we obtain `#D * |𝔽| ≤ #S * (#D + |𝔽| ^ 2)`. -/
private lemma mul_card_le_of_energy_le_fieldSumProdCount
    {α 𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {D : Finset α} {S : Finset 𝔽} {f : α → 𝔽} (hf : ∀ x ∈ D, f x ∈ S)
    {U W : Finset (𝔽 × 𝔽 × 𝔽)} (hcard : #U * #W = #D ^ 2)
    (hE : #((D ×ˢ D).filter fun p ↦ f p.1 = f p.2) ≤ fieldSumProdCount U W) :
    #D * Fintype.card 𝔽 ≤ #S * (#D + Fintype.card 𝔽 ^ 2) := by
  -- Step 1: Lower-bound the coincidence energy via Cauchy–Schwarz over the fibers of `f`.
  have hcs : #D ^ 2 ≤ #S * #((D ×ˢ D).filter fun p ↦ f p.1 = f p.2) := by
    have hD : #D = ∑ s ∈ S, #(D.filter fun x ↦ f x = s) := card_eq_sum_card_fiberwise hf
    have hsq : #((D ×ˢ D).filter fun p ↦ f p.1 = f p.2) =
        ∑ s ∈ S, #(D.filter fun x ↦ f x = s) ^ 2 := by
      rw [card_eq_sum_card_fiberwise (f := fun p : α × α ↦ f p.1) (t := S)
        (fun p hp ↦ hf p.1 (mem_product.mp (mem_filter.mp hp).1).1)]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [sq, ← card_product]; congr 1; ext ⟨x, y⟩; simp only [mem_filter, mem_product]
      exact ⟨fun ⟨⟨⟨hx, hy⟩, hxy⟩, hxs⟩ ↦ ⟨⟨hx, hxs⟩, ⟨hy, hxy.symm.trans hxs⟩⟩,
        fun ⟨⟨hx, hxs⟩, ⟨hy, hys⟩⟩ ↦ ⟨⟨⟨hx, hy⟩, hxs.trans hys.symm⟩, hxs⟩⟩
    exact_mod_cast (by rw [hD, hsq]; push_cast; exact sq_sum_le_card_mul_sum_sq :
      ((#D : ℝ) ^ 2) ≤ (#S : ℝ) * (#((D ×ˢ D).filter fun p ↦ f p.1 = f p.2) : ℝ))
  -- Step 2: Combine with `fieldSumProdCount_le` and cancel `#D` when `#D > 0`.
  have hE_real :
      (#((D ×ˢ D).filter fun p ↦ f p.1 = f p.2) : ℝ) ≤
        (#D : ℝ) ^ 2 / (Fintype.card 𝔽 : ℝ) + (Fintype.card 𝔽 : ℝ) * (#D : ℝ) := by
    have hinc := fieldSumProdCount_le U W
    rw [(by exact_mod_cast hcard : (#U : ℝ) * (#W : ℝ) = (#D : ℝ) ^ 2),
      Real.sqrt_sq (Nat.cast_nonneg _)] at hinc
    exact (by exact_mod_cast hE : _ ≤ (fieldSumProdCount U W : ℝ)).trans hinc
  rcases Nat.eq_zero_or_pos #D with h0 | hP
  · simp [h0]
  · have hqR : (0 : ℝ) < (Fintype.card 𝔽 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hPR : (0 : ℝ) < (#D : ℝ) := Nat.cast_pos.mpr hP
    have hcsR : (#D : ℝ) ^ 2 ≤
        (#S : ℝ) * (#((D ×ˢ D).filter fun p ↦ f p.1 = f p.2) : ℝ) := by exact_mod_cast hcs
    have hsq_le : (#D : ℝ) ^ 2 ≤
        (#S : ℝ) * ((#D : ℝ) ^ 2 / (Fintype.card 𝔽 : ℝ) + (Fintype.card 𝔽 : ℝ) * (#D : ℝ)) :=
      hcsR.trans (mul_le_mul_of_nonneg_left hE_real (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hsq_le hqR.le
    have hrew : (Fintype.card 𝔽 : ℝ) *
        ((#S : ℝ) * ((#D : ℝ) ^ 2 / (Fintype.card 𝔽 : ℝ) + (Fintype.card 𝔽 : ℝ) * (#D : ℝ))) =
          (#D : ℝ) * ((#S : ℝ) * ((#D : ℝ) + (Fintype.card 𝔽 : ℝ) ^ 2)) := by
      field_simp [hqR.ne']
    exact_mod_cast le_of_mul_le_mul_left (by linarith :
      (#D : ℝ) * ((#D : ℝ) * (Fintype.card 𝔽 : ℝ)) ≤
        (#D : ℝ) * ((#S : ℝ) * ((#D : ℝ) + (Fintype.card 𝔽 : ℝ) ^ 2))) hPR

private lemma half_min_le_of_mul_le_mul_add_sq {P S q : ℝ} (hq : 0 < q) (hP : 0 ≤ P)
    (h : P * q ≤ S * (P + q ^ 2)) :
    (1 / 2 : ℝ) * min q (P / q) ≤ S := by
  refine le_of_mul_le_mul_right (le_trans ?_ h) (by positivity : 0 < P + q ^ 2)
  rcases le_total q (P / q) with hle | hle
  · have hq2 : q ^ 2 ≤ P := by rw [le_div_iff₀ hq] at hle; simpa [sq] using hle
    calc (1 / 2 : ℝ) * min q (P / q) * (P + q ^ 2)
        ≤ (1 / 2 : ℝ) * q * (P + q ^ 2) := by gcongr; exact min_le_left _ _
      _ ≤ (1 / 2 : ℝ) * q * (P + P) := by gcongr
      _ = P * q := by ring
  · have hP2 : P ≤ q ^ 2 := by rw [div_le_iff₀ hq] at hle; simpa [sq] using hle
    calc (1 / 2 : ℝ) * min q (P / q) * (P + q ^ 2)
        ≤ (1 / 2 : ℝ) * (P / q) * (P + q ^ 2) := by gcongr; exact min_le_right _ _
      _ ≤ (1 / 2 : ℝ) * (P / q) * (q ^ 2 + q ^ 2) := by gcongr
      _ = P * q := by field_simp [hq.ne']; ring

private lemma ratio_mul_le_of_mul_le_mul_add_sq {P S q c₀ : ℝ} (hq : 0 < q) (hc₀ : 0 < c₀)
    (hP : c₀ * q ^ 2 ≤ P) (h : P * q ≤ S * (P + q ^ 2)) :
    c₀ / (1 + c₀) * q ≤ S := by
  have hP_nn : 0 ≤ P := (mul_nonneg hc₀.le (sq_nonneg q)).trans hP
  refine le_of_mul_le_mul_right (le_trans ?_ h) (by positivity : 0 < P + q ^ 2)
  have hdiv : c₀ / (1 + c₀) * (P + q ^ 2) ≤ P := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + c₀)]; nlinarith
  calc c₀ / (1 + c₀) * q * (P + q ^ 2) = c₀ / (1 + c₀) * (P + q ^ 2) * q := by ring
    _ ≤ P * q := mul_le_mul_of_nonneg_right hdiv hq.le

end ExpansionHelpers

/-! ### Garaev's expansion bounds for `A * B + C` and `(A + B) * C` -/

section GaraevExpansion

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

/-- **Garaev's exact finite-field expansion inequality for `A * B + C`**: for any finite field `𝔽`
and arbitrary subsets `A, B, C ⊆ 𝔽`,
`#A * #B * #C * |𝔽| ≤ #(A * B + C) * (#A * #B * #C + |𝔽| ^ 2)`. -/
theorem mul_card_le_card_mul_add_mul (A B C : Finset 𝔽) :
    #A * #B * #C * Fintype.card 𝔽 ≤
      #(A * B + C) * (#A * #B * #C + Fintype.card 𝔽 ^ 2) := by
  let D : Finset (𝔽 × 𝔽 × 𝔽) := A ×ˢ (B ×ˢ C)
  let f : 𝔽 × 𝔽 × 𝔽 → 𝔽 := fun p ↦ p.1 * p.2.1 + p.2.2
  have hD : #D = #A * #B * #C := by simp only [D, card_product, mul_assoc]
  rw [← hD]
  refine mul_card_le_of_energy_le_fieldSumProdCount (f := f)
    (U := A ×ˢ ((-A) ×ˢ (-C))) (W := B ×ˢ (B ×ˢ C)) ?_ ?_ ?_
  · intro p hp
    rcases mem_product.mp hp with ⟨ha, hbc⟩; rcases mem_product.mp hbc with ⟨hb, hc⟩
    exact add_mem_add (mul_mem_mul ha hb) hc
  · simp only [hD, card_product, card_neg]; ring
  · rw [fieldSumProdCount_def]
    refine card_le_card_of_injOn
      (fun p ↦ ((p.1.1, -p.2.1, -p.1.2.2), (p.1.2.1, p.2.2.1, p.2.2.2))) ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hmem, heq⟩
      rcases mem_product.mp hmem with ⟨hp1, hp2⟩
      rcases mem_product.mp hp1 with ⟨ha1, hbc1⟩; rcases mem_product.mp hbc1 with ⟨hb1, hc1⟩
      rcases mem_product.mp hp2 with ⟨ha2, hbc2⟩; rcases mem_product.mp hbc2 with ⟨hb2, hc2⟩
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨ha1, mem_product.mpr ⟨neg_mem_neg ha2, neg_mem_neg hc1⟩⟩,
         mem_product.mpr ⟨hb1, mem_product.mpr ⟨hb2, hc2⟩⟩⟩, ?_⟩)
      dsimp only [f] at heq; linear_combination heq
    · rintro ⟨⟨a₁, b₁, c₁⟩, ⟨a₁', b₁', c₁'⟩⟩ _ ⟨⟨a₂, b₂, c₂⟩, ⟨a₂', b₂', c₂'⟩⟩ _ heq
      simp only [Prod.mk.injEq, neg_inj] at heq
      rcases heq with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl

/-- Explicit-constant finite-field expansion bound for `A * B + C`: for any finite field `𝔽` of
order `q` and arbitrary subsets `A, B, C ⊆ 𝔽`,
`(1 / 2) * min q (#A * #B * #C / q) ≤ #(A * B + C)`. -/
theorem min_div_le_card_mul_add_field (A B C : Finset 𝔽) :
    (1 / 2 : ℝ) * min (Fintype.card 𝔽 : ℝ)
        ((#A : ℝ) * (#B : ℝ) * (#C : ℝ) / (Fintype.card 𝔽 : ℝ)) ≤
      (#(A * B + C) : ℝ) :=
  half_min_le_of_mul_le_mul_add_sq (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
    (by exact_mod_cast mul_card_le_card_mul_add_mul A B C)

/-- **Garaev's exact finite-field expansion inequality for `(A + B) * C`** when `0 ∉ C`: for any
finite field `𝔽` and subsets `A, B, C ⊆ 𝔽` with `0 ∉ C`,
`#A * #B * #C * |𝔽| ≤ #((A + B) * C) * (#A * #B * #C + |𝔽| ^ 2)`. -/
theorem mul_card_le_card_add_mul_mul_of_zero_notMem (A B : Finset 𝔽) {C : Finset 𝔽}
    (hC : (0 : 𝔽) ∉ C) :
    #A * #B * #C * Fintype.card 𝔽 ≤
      #((A + B) * C) * (#A * #B * #C + Fintype.card 𝔽 ^ 2) := by
  let D : Finset (𝔽 × 𝔽 × 𝔽) := A ×ˢ (B ×ˢ C)
  let f : 𝔽 × 𝔽 × 𝔽 → 𝔽 := fun p ↦ (p.1 + p.2.1) * p.2.2
  have hD : #D = #A * #B * #C := by simp only [D, card_product, mul_assoc]
  have hne_zero : ∀ p ∈ D, p.2.2 ≠ 0 := fun _ hp h0 ↦
    hC (h0 ▸ (mem_product.mp (mem_product.mp hp).2).2)
  rw [← hD]
  -- Step 1: Build injective embeddings `φ, ψmap : D → 𝔽³` using invertibility of `c ∈ C`.
  let φ : 𝔽 × 𝔽 × 𝔽 → 𝔽 × 𝔽 × 𝔽 := fun p ↦ (p.2.2, -p.2.1, -(p.1 * p.2.2))
  let ψmap : 𝔽 × 𝔽 × 𝔽 → 𝔽 × 𝔽 × 𝔽 := fun p ↦ (p.2.1, p.2.2, p.1 * p.2.2)
  have hφ_inj : Set.InjOn φ (D : Set (𝔽 × 𝔽 × 𝔽)) := by
    rintro ⟨a₁, b₁, c₁⟩ hp₁ ⟨a₂, b₂, c₂⟩ _ heq
    have hc₁ : c₁ ≠ 0 := hne_zero _ hp₁
    simp only [φ, Prod.mk.injEq, neg_inj] at heq
    rcases heq with ⟨rfl, rfl, ha⟩; rw [mul_right_cancel₀ hc₁ ha]
  have hψ_inj : Set.InjOn ψmap (D : Set (𝔽 × 𝔽 × 𝔽)) := by
    rintro ⟨a₁, b₁, c₁⟩ hp₁ ⟨a₂, b₂, c₂⟩ _ heq
    have hc₁ : c₁ ≠ 0 := hne_zero _ hp₁
    simp only [ψmap, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, ha⟩; rw [mul_right_cancel₀ hc₁ ha]
  -- Step 2: Reduce coincidence energy of `(a + b) * c` to `fieldSumProdCount (φ '' D) (ψmap '' D)`.
  refine mul_card_le_of_energy_le_fieldSumProdCount (f := f)
    (U := D.image φ) (W := D.image ψmap) ?_ ?_ ?_
  · intro p hp
    rcases mem_product.mp hp with ⟨ha, hbc⟩; rcases mem_product.mp hbc with ⟨hb, hc⟩
    exact mul_mem_mul (add_mem_add ha hb) hc
  · rw [card_image_of_injOn hφ_inj, card_image_of_injOn hψ_inj, sq]
  · rw [fieldSumProdCount_def]
    refine card_le_card_of_injOn
      (fun p ↦ (φ (p.1.1, p.2.2.1, p.1.2.2), ψmap (p.2.1, p.1.2.1, p.2.2.2))) ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hmem, heq⟩
      rcases mem_product.mp hmem with ⟨hp1, hp2⟩
      rcases mem_product.mp hp1 with ⟨ha1, hbc1⟩; rcases mem_product.mp hbc1 with ⟨hb1, hc1⟩
      rcases mem_product.mp hp2 with ⟨ha2, hbc2⟩; rcases mem_product.mp hbc2 with ⟨hb2, hc2⟩
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem φ (mem_product.mpr ⟨ha1, mem_product.mpr ⟨hb2, hc1⟩⟩),
         mem_image_of_mem ψmap (mem_product.mpr ⟨ha2, mem_product.mpr ⟨hb1, hc2⟩⟩)⟩, ?_⟩)
      dsimp only [φ, ψmap, f] at heq ⊢; linear_combination heq
    · rintro ⟨⟨a₁, b₁, c₁⟩, ⟨a₁', b₁', c₁'⟩⟩ hp₁ ⟨⟨a₂, b₂, c₂⟩, ⟨a₂', b₂', c₂'⟩⟩ _ heq
      have hpair := mem_product.mp (mem_filter.mp (mem_coe.mp hp₁)).1
      have hc₁ : c₁ ≠ 0 := hne_zero _ hpair.1
      have hc₁' : c₁' ≠ 0 := hne_zero _ hpair.2
      simp only [φ, ψmap, Prod.mk.injEq, neg_inj] at heq
      rcases heq with ⟨⟨rfl, rfl, ha⟩, ⟨rfl, rfl, ha'⟩⟩
      rw [mul_right_cancel₀ hc₁ ha, mul_right_cancel₀ hc₁' ha']

/-- Explicit-constant finite-field expansion bound for `(A + B) * C` when `0 ∉ C`: for any finite
field `𝔽` of order `q` and subsets `A, B, C ⊆ 𝔽` with `0 ∉ C`,
`(1 / 2) * min q (#A * #B * #C / q) ≤ #((A + B) * C)`. -/
theorem min_div_le_card_add_mul_field_of_zero_notMem (A B : Finset 𝔽) {C : Finset 𝔽}
    (hC : (0 : 𝔽) ∉ C) :
    (1 / 2 : ℝ) * min (Fintype.card 𝔽 : ℝ)
        ((#A : ℝ) * (#B : ℝ) * (#C : ℝ) / (Fintype.card 𝔽 : ℝ)) ≤
      (#((A + B) * C) : ℝ) :=
  half_min_le_of_mul_le_mul_add_sq (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
    (by exact_mod_cast mul_card_le_card_add_mul_mul_of_zero_notMem A B hC)

end GaraevExpansion

/-! ### Uniform positive-proportion expansion theorems -/

section PositiveProportion

/-- Positive-proportion finite-field expansion for `A * B + C`: for every `c₀ > 0`, there exists
`c > 0` (namely `c₀ / (1 + c₀)`) such that for every finite field `𝔽` of order `q` and all subsets
`A, B, C ⊆ 𝔽` satisfying `c₀ * q ^ 2 ≤ #A * #B * #C`, we have `c * q ≤ #(A * B + C)`. -/
theorem exists_pos_card_field_le_card_mul_add.{u} {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c > (0 : ℝ),
      ∀ (𝔽 : Type u) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (A B C : Finset 𝔽),
        c₀ * (Fintype.card 𝔽 : ℝ) ^ 2 ≤ (#A : ℝ) * (#B : ℝ) * (#C : ℝ) →
          c * (Fintype.card 𝔽 : ℝ) ≤ (#(A * B + C) : ℝ) :=
  ⟨c₀ / (1 + c₀), div_pos hc₀ (by linarith), fun _ _ _ _ A B C hABC ↦
    ratio_mul_le_of_mul_le_mul_add_sq (Nat.cast_pos.mpr Fintype.card_pos) hc₀ hABC
      (by exact_mod_cast mul_card_le_card_mul_add_mul A B C)⟩

/-- Positive-proportion finite-field expansion for `(A + B) * C` when `0 ∉ C`: for every `c₀ > 0`,
there exists `c > 0` (namely `c₀ / (1 + c₀)`) such that for every finite field `𝔽` of order `q` and
all subsets `A, B, C ⊆ 𝔽` with `0 ∉ C` and `c₀ * q ^ 2 ≤ #A * #B * #C`, we have
`c * q ≤ #((A + B) * C)`. -/
theorem exists_pos_card_field_le_card_add_mul_of_zero_notMem.{u} {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c > (0 : ℝ),
      ∀ (𝔽 : Type u) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (A B C : Finset 𝔽),
        (0 : 𝔽) ∉ C →
        c₀ * (Fintype.card 𝔽 : ℝ) ^ 2 ≤ (#A : ℝ) * (#B : ℝ) * (#C : ℝ) →
          c * (Fintype.card 𝔽 : ℝ) ≤ (#((A + B) * C) : ℝ) :=
  ⟨c₀ / (1 + c₀), div_pos hc₀ (by linarith), fun _ _ _ _ A B C hC hABC ↦
    ratio_mul_le_of_mul_le_mul_add_sq (Nat.cast_pos.mpr Fintype.card_pos) hc₀ hABC
      (by exact_mod_cast mul_card_le_card_add_mul_mul_of_zero_notMem A B hC)⟩

/-- Positive-proportion finite-field expansion for `(A + B) * C` across arbitrary subsets (possibly
containing `0`) above threshold `q ^ 2`: for every `c₀ > 1`, there exists `c > 0` such that for
every finite field `𝔽` of order `q` and all subsets `A, B, C ⊆ 𝔽` satisfying
`c₀ * q ^ 2 ≤ #A * #B * #C`, we have `c * q ≤ #((A + B) * C)`. -/
theorem exists_pos_card_field_le_card_add_mul_of_one_lt.{u} {c₀ : ℝ} (hc₀ : 1 < c₀) :
    ∃ c > (0 : ℝ),
      ∀ (𝔽 : Type u) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (A B C : Finset 𝔽),
        c₀ * (Fintype.card 𝔽 : ℝ) ^ 2 ≤ (#A : ℝ) * (#B : ℝ) * (#C : ℝ) →
          c * (Fintype.card 𝔽 : ℝ) ≤ (#((A + B) * C) : ℝ) := by
  obtain ⟨c, hc, hbound⟩ :=
    exists_pos_card_field_le_card_add_mul_of_zero_notMem.{u} (sub_pos.mpr hc₀)
  refine ⟨c, hc, fun 𝔽 _ _ _ A B C hABC ↦ ?_⟩
  have hC_le : (#C : ℝ) ≤ (#(C.erase 0) : ℝ) + 1 := by
    by_cases h0 : (0 : 𝔽) ∈ C
    · exact_mod_cast (card_erase_add_one h0).symm.le
    · simp [erase_eq_of_notMem h0]
  have hAB_le : (#A : ℝ) * (#B : ℝ) ≤ (Fintype.card 𝔽 : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast card_le_univ A) (by exact_mod_cast card_le_univ B)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have herase_bound :
      (c₀ - 1) * (Fintype.card 𝔽 : ℝ) ^ 2 ≤ (#A : ℝ) * (#B : ℝ) * (#(C.erase 0) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hC_le (by positivity : 0 ≤ (#A : ℝ) * (#B : ℝ))
    linarith
  exact (hbound 𝔽 A B (C.erase 0) (fun h ↦ (mem_erase.mp h).1 rfl) herase_bound).trans
    (by exact_mod_cast card_le_card (mul_subset_mul_left (erase_subset 0 C)))

end PositiveProportion

/-! ### Sharpness counterexample and concrete `ZMod 3` witnesses -/

section SharpnessAndWitnesses

/-- Sharpness counterexample for `(A + B) * C` without `0 ∉ C`: for any `c₀ ≤ 1`, there is no
`c > 0` such that `c₀ * |𝔽| ^ 2 ≤ #A * #B * #C` implies `c * |𝔽| ≤ #((A + B) * C)` across all
finite fields `𝔽` and subsets `A, B, C ⊆ 𝔽`. Witnessed by `𝔽 = ZMod p` for a prime `p > 1 / c`
with `A = B = univ` and `C = {0}`, where `#A * #B * #C = p ^ 2` yet `#((A + B) * C) = 1`. -/
theorem not_exists_pos_card_field_le_card_add_mul_of_le_one {c₀ : ℝ} (hc₀ : c₀ ≤ 1) :
    ¬ ∃ c > (0 : ℝ),
        ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (A B C : Finset 𝔽),
          c₀ * (Fintype.card 𝔽 : ℝ) ^ 2 ≤ (#A : ℝ) * (#B : ℝ) * (#C : ℝ) →
            c * (Fintype.card 𝔽 : ℝ) ≤ (#((A + B) * C) : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (⌈1 / c⌉₊ + 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hABC : c₀ * (Fintype.card (ZMod p) : ℝ) ^ 2 ≤
      (#(univ : Finset (ZMod p)) : ℝ) * (#(univ : Finset (ZMod p)) : ℝ) *
        (#({0} : Finset (ZMod p)) : ℝ) := by
    simpa [sq] using mul_le_mul_of_nonneg_right hc₀ (sq_nonneg (Fintype.card (ZMod p) : ℝ))
  have hle := hbound (ZMod p) univ univ {0} hABC
  have hprod_sub : ((univ : Finset (ZMod p)) + univ) * ({0} : Finset (ZMod p)) ⊆ {0} := by
    intro x hx; rcases mem_mul.mp hx with ⟨_, _, z, hz, rfl⟩
    rw [mem_singleton.mp hz, mul_zero]; exact mem_singleton_self 0
  have hcard_le : (#(((univ : Finset (ZMod p)) + univ) * ({0} : Finset (ZMod p))) : ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card hprod_sub).trans_eq (card_singleton (0 : ZMod p))
  have hp_cast : (⌈1 / c⌉₊ : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hp_gt : 1 / c < (p : ℝ) := by linarith [Nat.le_ceil (1 / c)]
  have hcp : 1 < c * (Fintype.card (ZMod p) : ℝ) := by
    rw [ZMod.card, mul_comm]; exact (div_lt_iff₀ hc).mp hp_gt
  linarith

/-- Refutation of uniform positive-proportion expansion for `(A + B) * C` over all `c₀ > 0` when
`0 ∉ C` is omitted (evaluating at `c₀ = 1` via
`Finset.not_exists_pos_card_field_le_card_add_mul_of_le_one`). -/
theorem not_forall_exists_pos_card_field_le_card_add_mul_without_zero_notMem :
    ¬ (∀ c₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (A B C : Finset 𝔽),
          c₀ * (Fintype.card 𝔽 : ℝ) ^ 2 ≤ (#A : ℝ) * (#B : ℝ) * (#C : ℝ) →
            c * (Fintype.card 𝔽 : ℝ) ≤ (#((A + B) * C) : ℝ)) :=
  fun hall ↦ not_exists_pos_card_field_le_card_add_mul_of_le_one le_rfl (hall 1 one_pos)

/-- Concrete nontrivial witness for `Finset.fieldSumProdCount` on `ZMod 3`: with
`U = {(a, b, 0) | a, b ∈ ZMod 3}` (`#U = 9`) and `W = {(0, 0, 0)}` (`#W = 1`),
every pair satisfies the incidence equation (`fieldSumProdCount U W = 9`), demonstrating
asymptotic near-sharpness `|9 - 9 / 3| = 6 ≤ 3 * √9 = 9` (general ratio `1 - 1 / q`). -/
theorem fieldSumProdCount_zmod_three_witness :
    ∃ U W : Finset (ZMod 3 × ZMod 3 × ZMod 3),
      #U = 9 ∧ #W = 1 ∧ fieldSumProdCount U W = 9 := by
  let U : Finset (ZMod 3 × ZMod 3 × ZMod 3) := univ.filter fun p ↦ p.2.2 = 0
  let W : Finset (ZMod 3 × ZMod 3 × ZMod 3) := {(0, 0, 0)}
  refine ⟨U, W, by decide, card_singleton _, ?_⟩
  rw [fieldSumProdCount_def]; decide

/-- Concrete nontrivial witness on `ZMod 3` illustrating both expansion theorems and the structural
contrast at `0 ∈ C`:
* for proper subsets `A = B = {1, 2}` and `C = {1}` (`0 ∉ C`), `#(A * B + C) = 2` and
  `#((A + B) * C) = 3` (both strictly exceeding `(1 / 2) * min 3 (4 / 3) = 2 / 3`);
* for `A = B = univ` and `C = {0}` (`#A * #B * #C = 9 = 3 ^ 2`), `#(A * B + C) = 3` whereas
  `#((A + B) * C) = 1`. -/
theorem bilinear_expansion_zmod_three_witness :
    ∃ A B C : Finset (ZMod 3),
      (0 : ZMod 3) ∉ C ∧ #A = 2 ∧ #B = 2 ∧ #C = 1 ∧
      #(A * B + C) = 2 ∧ #((A + B) * C) = 3 ∧
      #((univ : Finset (ZMod 3)) * univ + ({0} : Finset (ZMod 3))) = 3 ∧
      #(((univ : Finset (ZMod 3)) + univ) * ({0} : Finset (ZMod 3))) = 1 :=
  ⟨{1, 2}, {1, 2}, {1}, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end SharpnessAndWitnesses

end Finset
