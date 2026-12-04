module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# The Binary Johnson List-Decoding Bounds

This module develops the binary Johnson list-decoding radii and list-size upper bounds for codes in
finite Hamming spaces `ι → α` over binary alphabets (`Fintype.card α = 2`), together with concrete
specializations on `Fin n → ZMod 2` and standard Lean axioms attainment and hypothesis-sharpness
witnesses:

1. **Binary Johnson list-decoding radii (`TauCeti.johnsonListRadius`, `TauCeti.johnsonRadius`)**:
   defining equations, boundary `@[simp]` evaluations, nonnegativity and `n / 2` upper bounds,
   monotonicity in the list-size bound `M`, strict comparison
   `johnsonListRadius n d M < johnsonRadius n d`, and exact quadratic identities for
   `(n - 2 * johnsonListRadius n d M) ^ 2` and `(n - 2 * johnsonRadius n d) ^ 2`.
2. **Constant-list binary Johnson bound**: for any binary code of pairwise distance at least `d ≥ 1`
   with `2 * d ≤ |ι|`, `1 ≤ M`, and radius `r ≤ johnsonListRadius |ι| d M`, every closed Hamming
   ball `hammingBall z r` contains at most `M` codewords, proved by double-counting coordinate
   disagreements and applying Cauchy–Schwarz across coordinates.
3. **Linear-list binary Johnson bound**: for any binary code of pairwise distance at least `d ≥ 1`
   with `2 * d < |ι|` and radius `r < johnsonRadius |ι| d`, every closed Hamming ball
   `hammingBall z r` contains at most `|ι|` codewords, proved by shifting `{±1}` disagreement
   vectors in `ι → ℝ` by `√(1 - 2 * d / |ι|)` and establishing linear independence of finite vector
   families with strictly positive coordinate sums and nonpositive off-diagonal inner products.
4. **Attainment and hypothesis-sharpness witnesses**: exact attainment of list size `M = 4` at
   `r = 2 = johnsonListRadius 8 4 4` in `Fin 8 → ZMod 2`, failure of the `≤ n` linear-list bound
   when `2 * d < n` is dropped (`singleParityCheckCode (ZMod 2) (Fin 3)` has `4 > 3` codewords in
   `hammingBall 0 2`), and failure at the boundary `r = johnsonRadius 9 4 = 3` (`12 > 9` codewords
   in `Fin 9 → ZMod 2` from the lines of `AG(2, 3)`).

## Main declarations

* `TauCeti.johnsonListRadius`, `TauCeti.johnsonRadius`, `TauCeti.johnsonListRadius_def`,
  `TauCeti.johnsonRadius_def`
* `TauCeti.johnsonListRadius_zero_left`, `TauCeti.johnsonRadius_zero_left`,
  `TauCeti.johnsonListRadius_zero_middle`, `TauCeti.johnsonRadius_zero_right`,
  `TauCeti.johnsonListRadius_one_right`
* `TauCeti.johnsonListRadius_nonneg`, `TauCeti.johnsonRadius_nonneg`,
  `TauCeti.johnsonListRadius_le_half`, `TauCeti.johnsonRadius_le_half`,
  `TauCeti.johnsonListRadius_mono_right`, `TauCeti.johnsonListRadius_lt_johnsonRadius`,
  `TauCeti.sq_sub_two_mul_johnsonListRadius`, `TauCeti.sq_sub_two_mul_johnsonRadius`
* `TauCeti.card_filter_mem_hammingBall_le_of_le_johnsonListRadius`,
  `TauCeti.ncard_inter_hammingBall_le_of_le_johnsonListRadius`,
  `TauCeti.ncard_inter_hammingBall_le_of_le_johnsonListRadius_zmod_two`
* `TauCeti.card_filter_mem_hammingBall_le_card_of_lt_johnsonRadius`,
  `TauCeti.ncard_inter_hammingBall_le_card_of_lt_johnsonRadius`,
  `TauCeti.ncard_inter_hammingBall_le_of_lt_johnsonRadius_zmod_two`
* `TauCeti.johnsonListRadius_eight_four_four`,
  `TauCeti.exists_code_ncard_inter_hammingBall_eq_four_fin_eight`,
  `TauCeti.ncard_singleParityCheckCode_inter_hammingBall_fin_three`,
  `TauCeti.johnsonRadius_nine_four`,
  `TauCeti.exists_code_ncard_inter_hammingBall_gt_card_at_johnsonRadius`
-/

public section

open Finset

namespace TauCeti

/-! ### 1. Binary Johnson list-decoding radii and algebraic identities -/

section Radii

/-- The finite-list binary Johnson radius
$J(n, d, M) = \frac{n}{2}\bigl(1 - \sqrt{1 - \frac{M - 1}{M}\cdot\frac{2d}{n}}\bigr)$. -/
noncomputable def johnsonListRadius (n d M : ℕ) : ℝ :=
  (n : ℝ) / 2 * (1 - √(1 - ((M : ℝ) - 1) / M * (2 * d / n)))

/-- The limiting binary Johnson radius
$J(n, d) = \frac{n}{2}\bigl(1 - \sqrt{1 - \frac{2d}{n}}\bigr)$. -/
noncomputable def johnsonRadius (n d : ℕ) : ℝ :=
  (n : ℝ) / 2 * (1 - √(1 - 2 * (d : ℝ) / n))

/-- Definitional expansion of `TauCeti.johnsonListRadius`. -/
theorem johnsonListRadius_def (n d M : ℕ) :
    johnsonListRadius n d M =
      (n : ℝ) / 2 * (1 - √(1 - ((M : ℝ) - 1) / M * (2 * d / n))) := by
  rfl

/-- Definitional expansion of `TauCeti.johnsonRadius`. -/
theorem johnsonRadius_def (n d : ℕ) :
    johnsonRadius n d = (n : ℝ) / 2 * (1 - √(1 - 2 * (d : ℝ) / n)) := by
  rfl

/-- At block length `n = 0`, `johnsonListRadius 0 d M` vanishes. -/
@[simp, grind =]
theorem johnsonListRadius_zero_left (d M : ℕ) : johnsonListRadius 0 d M = 0 := by
  simp [johnsonListRadius_def]

/-- At block length `n = 0`, `johnsonRadius 0 d` vanishes. -/
@[simp, grind =]
theorem johnsonRadius_zero_left (d : ℕ) : johnsonRadius 0 d = 0 := by
  simp [johnsonRadius_def]

/-- At minimum distance `d = 0`, `johnsonListRadius n 0 M` vanishes. -/
@[simp, grind =]
theorem johnsonListRadius_zero_middle (n M : ℕ) : johnsonListRadius n 0 M = 0 := by
  simp [johnsonListRadius_def]

/-- At minimum distance `d = 0`, `johnsonRadius n 0` vanishes. -/
@[simp, grind =]
theorem johnsonRadius_zero_right (n : ℕ) : johnsonRadius n 0 = 0 := by
  simp [johnsonRadius_def]

/-- At list bound `M = 1`, `johnsonListRadius n d 1` vanishes. -/
@[simp, grind =]
theorem johnsonListRadius_one_right (n d : ℕ) : johnsonListRadius n d 1 = 0 := by
  simp [johnsonListRadius_def]

private lemma two_mul_div_le_one {n d : ℕ} (hdn : 2 * d ≤ n) :
    2 * (d : ℝ) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by positivity
    rw [div_le_one hn']
    exact_mod_cast hdn

private lemma sub_one_div_nonneg {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ ((M : ℝ) - 1) / M := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by positivity
  exact div_nonneg (sub_nonneg.mpr hM1) hM0

private lemma johnsonRadicand_nonneg {n d : ℕ} (hdn : 2 * d ≤ n) :
    0 ≤ 1 - 2 * (d : ℝ) / n :=
  sub_nonneg.mpr (two_mul_div_le_one hdn)

/-- `johnsonListRadius n d M` is nonnegative whenever `1 ≤ M` and `2 * d ≤ n`. -/
theorem johnsonListRadius_nonneg {n d M : ℕ} (hM : 1 ≤ M) (hdn : 2 * d ≤ n) :
    0 ≤ johnsonListRadius n d M := by
  rw [johnsonListRadius_def]
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hfrac_nonneg : 0 ≤ ((M : ℝ) - 1) / M := sub_one_div_nonneg hM
  have hfrac_le : ((M : ℝ) - 1) / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
  have h2dn_le : 2 * (d : ℝ) / n ≤ 1 := two_mul_div_le_one hdn
  have hprod_nonneg : 0 ≤ ((M : ℝ) - 1) / M * (2 * d / n) := mul_nonneg hfrac_nonneg (by positivity)
  have hrad_nonneg : 0 ≤ 1 - ((M : ℝ) - 1) / M * (2 * d / n) := by
    have hmul : ((M : ℝ) - 1) / M * (2 * d / n) ≤ 1 * 1 :=
      mul_le_mul hfrac_le h2dn_le (by positivity) zero_le_one
    linarith
  set r₀ := √(1 - ((M : ℝ) - 1) / M * (2 * d / n))
  have hsq : (1 - r₀) * (1 + r₀) = ((M : ℝ) - 1) / M * (2 * d / n) := by
    calc
      (1 - r₀) * (1 + r₀) = 1 - r₀ ^ 2 := by ring
      _ = ((M : ℝ) - 1) / M * (2 * d / n) := by rw [Real.sq_sqrt hrad_nonneg]; ring
  have h1r₀_pos : 0 < 1 + r₀ := by linarith [Real.sqrt_nonneg (1 - ((M : ℝ) - 1) / M * (2 * d / n))]
  have hsub_nonneg : 0 ≤ 1 - r₀ := nonneg_of_mul_nonneg_left (hsq ▸ hprod_nonneg) h1r₀_pos
  exact mul_nonneg (by positivity) hsub_nonneg

/-- `johnsonRadius n d` is nonnegative whenever `2 * d ≤ n`. -/
theorem johnsonRadius_nonneg {n d : ℕ} (hdn : 2 * d ≤ n) :
    0 ≤ johnsonRadius n d := by
  rw [johnsonRadius_def]
  have hrad_nonneg : 0 ≤ 1 - 2 * (d : ℝ) / n := johnsonRadicand_nonneg hdn
  set r₀ := √(1 - 2 * (d : ℝ) / n)
  have hsq : (1 - r₀) * (1 + r₀) = 2 * (d : ℝ) / n := by
    calc
      (1 - r₀) * (1 + r₀) = 1 - r₀ ^ 2 := by ring
      _ = 2 * (d : ℝ) / n := by rw [Real.sq_sqrt hrad_nonneg]; ring
  have h1r₀_pos : 0 < 1 + r₀ := by linarith [Real.sqrt_nonneg (1 - 2 * (d : ℝ) / n)]
  have hsub_nonneg : 0 ≤ 1 - r₀ := nonneg_of_mul_nonneg_left (hsq ▸ by positivity) h1r₀_pos
  exact mul_nonneg (by positivity) hsub_nonneg

/-- `johnsonListRadius n d M` never exceeds `n / 2`. -/
theorem johnsonListRadius_le_half (n d M : ℕ) :
    johnsonListRadius n d M ≤ (n : ℝ) / 2 := by
  rw [johnsonListRadius_def]
  have hle : 1 - √(1 - ((M : ℝ) - 1) / M * (2 * d / n)) ≤ 1 :=
    sub_le_self 1 (Real.sqrt_nonneg _)
  calc
    (n : ℝ) / 2 * (1 - √(1 - ((M : ℝ) - 1) / M * (2 * d / n)))
      ≤ (n : ℝ) / 2 * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (n : ℝ) / 2 := mul_one _

/-- `johnsonRadius n d` never exceeds `n / 2`. -/
theorem johnsonRadius_le_half (n d : ℕ) :
    johnsonRadius n d ≤ (n : ℝ) / 2 := by
  rw [johnsonRadius_def]
  have hle : 1 - √(1 - 2 * (d : ℝ) / n) ≤ 1 :=
    sub_le_self 1 (Real.sqrt_nonneg _)
  calc
    (n : ℝ) / 2 * (1 - √(1 - 2 * (d : ℝ) / n))
      ≤ (n : ℝ) / 2 * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (n : ℝ) / 2 := mul_one _

/-- Quadratic identity for `johnsonListRadius`: whenever `1 ≤ n`, `1 ≤ M`, and `2 * d ≤ n`,
`(n - 2 * johnsonListRadius n d M) ^ 2 = n ^ 2 * (1 - ((M - 1) / M) * (2 * d / n))`. -/
theorem sq_sub_two_mul_johnsonListRadius {n d M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hdn : 2 * d ≤ n) :
    ((n : ℝ) - 2 * johnsonListRadius n d M) ^ 2 =
      (n : ℝ) ^ 2 * (1 - ((M : ℝ) - 1) / M * (2 * d / n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hdn' : 2 * (d : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
  have hM_div_le : ((M : ℝ) - 1) / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
  have hrad_nonneg : 0 ≤ 1 - ((M : ℝ) - 1) / M * (2 * d / n) := by
    have hmul : ((M : ℝ) - 1) / M * (2 * d / n) ≤ 1 * 1 :=
      mul_le_mul hM_div_le hdn' (by positivity) zero_le_one
    linarith
  have hlin :
      (n : ℝ) - 2 * johnsonListRadius n d M =
        (n : ℝ) * √(1 - ((M : ℝ) - 1) / M * (2 * d / n)) := by
    rw [johnsonListRadius_def]
    ring
  rw [hlin, mul_pow, Real.sq_sqrt hrad_nonneg]

/-- Quadratic identity for `johnsonRadius`: whenever `2 * d ≤ n`,
`(n - 2 * johnsonRadius n d) ^ 2 = n ^ 2 - 2 * n * d`. -/
theorem sq_sub_two_mul_johnsonRadius {n d : ℕ} (hdn : 2 * d ≤ n) :
    ((n : ℝ) - 2 * johnsonRadius n d) ^ 2 = (n : ℝ) ^ 2 - 2 * (n : ℝ) * d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hrad_nonneg : 0 ≤ 1 - 2 * (d : ℝ) / n := johnsonRadicand_nonneg hdn
    have hlin : (n : ℝ) - 2 * johnsonRadius n d = (n : ℝ) * √(1 - 2 * (d : ℝ) / n) := by
      rw [johnsonRadius_def]
      ring
    rw [hlin, mul_pow, Real.sq_sqrt hrad_nonneg]
    field_simp [hn_ne]

/-- `johnsonListRadius n d M` is monotone in the list-size bound `M` for `1 ≤ M₁ ≤ M₂`. -/
theorem johnsonListRadius_mono_right {n d M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    johnsonListRadius n d M₁ ≤ johnsonListRadius n d M₂ := by
  rw [johnsonListRadius_def, johnsonListRadius_def]
  have hM₂ : 1 ≤ M₂ := hM₁.trans hM
  have hM₁_pos : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hM₂_pos : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have hfrac : ((M₁ : ℝ) - 1) / M₁ ≤ ((M₂ : ℝ) - 1) / M₂ := by
    rw [sub_div, sub_div, div_self hM₁_pos.ne', div_self hM₂_pos.ne']
    have hinv : (1 : ℝ) / M₂ ≤ 1 / M₁ :=
      one_div_le_one_div_of_le hM₁_pos (by exact_mod_cast hM)
    linarith
  have hrad_le :
      1 - ((M₂ : ℝ) - 1) / M₂ * (2 * d / n) ≤ 1 - ((M₁ : ℝ) - 1) / M₁ * (2 * d / n) := by
    have hmul : ((M₁ : ℝ) - 1) / M₁ * (2 * d / n) ≤ ((M₂ : ℝ) - 1) / M₂ * (2 * d / n) :=
      mul_le_mul_of_nonneg_right hfrac (by positivity)
    linarith
  have hsqrt :
      √(1 - ((M₂ : ℝ) - 1) / M₂ * (2 * d / n)) ≤
        √(1 - ((M₁ : ℝ) - 1) / M₁ * (2 * d / n)) :=
    Real.sqrt_le_sqrt hrad_le
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- For `1 ≤ d`, `1 ≤ M`, and `2 * d ≤ n`, the finite-list Johnson radius is strictly smaller than
the limiting Johnson radius: `johnsonListRadius n d M < johnsonRadius n d`. -/
theorem johnsonListRadius_lt_johnsonRadius {n d M : ℕ}
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hdn : 2 * d ≤ n) :
    johnsonListRadius n d M < johnsonRadius n d := by
  rw [johnsonListRadius_def, johnsonRadius_def]
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (Nat.mul_pos zero_lt_two hd) hdn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hfrac_lt : ((M : ℝ) - 1) / M < 1 := (div_lt_one hM_pos).mpr (by linarith)
  have h2dn_pos : 0 < 2 * (d : ℝ) / n := by positivity
  have hmul_lt : ((M : ℝ) - 1) / M * (2 * d / n) < 2 * (d : ℝ) / n := by
    simpa using mul_lt_mul_of_pos_right hfrac_lt h2dn_pos
  have hrad_nonneg : 0 ≤ 1 - 2 * (d : ℝ) / n := johnsonRadicand_nonneg hdn
  have hsqrt_lt :
      √(1 - 2 * (d : ℝ) / n) < √(1 - ((M : ℝ) - 1) / M * (2 * d / n)) :=
    (Real.sqrt_lt_sqrt_iff hrad_nonneg).mpr (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

end Radii

/-! ### 2. Binary alphabet helpers and the constant-list Johnson bound -/

section BinaryHelpers

/-- Over a two-element alphabet `α`, two elements `a` and `b` are distinct if and only if exactly
one of them equals a reference symbol `z₀`. -/
private lemma binary_ne_iff {α : Type*} [Fintype α]
    (hα : Fintype.card α = 2) (a b z₀ : α) :
    a ≠ b ↔ (a ≠ z₀ ∧ b = z₀) ∨ (a = z₀ ∧ b ≠ z₀) := by
  classical
  constructor
  · intro hab
    by_cases haz : a = z₀
    · exact Or.inr ⟨haz, fun hbz ↦ hab (haz.trans hbz.symm)⟩
    · refine Or.inl ⟨haz, by_contra fun hbz ↦ ?_⟩
      have hcard : ({a, b, z₀} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr hbz
        · simp [hab, haz]
      have hle : ({a, b, z₀} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
      omega
  · rintro (⟨haz, hbz⟩ | ⟨haz, hbz⟩) heq
    · exact haz (heq.trans hbz)
    · exact hbz (heq.symm.trans haz)

/-- Over a two-element alphabet `α`, two elements `a` and `b` are equal if and only if they have
the same equality relation with a reference symbol `z₀`. -/
private lemma binary_eq_iff {α : Type*} [Fintype α]
    (hα : Fintype.card α = 2) (a b z₀ : α) :
    a = b ↔ ((a = z₀) ↔ (b = z₀)) := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [iff_false_left hab]
    rcases (binary_ne_iff hα a b z₀).mp hab with ⟨haz, hbz⟩ | ⟨haz, hbz⟩
    · simp [haz, hbz]
    · simp [haz, hbz]

/-- Real Cauchy–Schwarz inequality on a finite index type `ι`:
`(∑ i, f i) ^ 2 ≤ Fintype.card ι * ∑ i, f i ^ 2`. -/
private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp :
      ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
        2 * ((Fintype.card ι : ℝ) * (∑ i : ι, f i ^ 2) - (∑ i : ι, f i) ^ 2) := by
    calc
      ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2
        = ∑ i : ι, ∑ j : ι, (f i ^ 2 + f j ^ 2 - 2 * (f i * f j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (∑ i : ι, ∑ _j : ι, f i ^ 2) + (∑ _i : ι, ∑ j : ι, f j ^ 2) -
            ∑ i : ι, ∑ j : ι, 2 * (f i * f j) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * ((Fintype.card ι : ℝ) * (∑ i : ι, f i ^ 2) - (∑ i : ι, f i) ^ 2) := by
          have h1 : (∑ i : ι, ∑ _j : ι, f i ^ 2) = (Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
          have h2 : (∑ _i : ι, ∑ j : ι, f j ^ 2) = (Fintype.card ι : ℝ) * ∑ j : ι, f j ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h3 : ∑ i : ι, ∑ j : ι, 2 * (f i * f j) = 2 * (∑ i : ι, f i) ^ 2 := by
            have hstep : ∑ i : ι, ∑ j : ι, 2 * (f i * f j) =
                2 * ((∑ i : ι, f i) * ∑ j : ι, f j) := by
              rw [Finset.sum_mul_sum]
              simp only [Finset.mul_sum]
            rw [hstep, sq]
          rw [h1, h2, h3]
          ring
  linarith

end BinaryHelpers

section ConstantListBound

/-- **Constant-list binary Johnson bound (`Finset` form)**: if `Fintype.card α = 2` and a finite
code `B : Finset (ι → α)` has pairwise minimum distance at least `d ≥ 1` with
`2 * d ≤ Fintype.card ι`, `1 ≤ M`, and `(r : ℝ) ≤ johnsonListRadius (Fintype.card ι) d M`, then
every closed Hamming ball `hammingBall z r` contains at most `M` codewords of `B`. -/
theorem card_filter_mem_hammingBall_le_of_le_johnsonListRadius
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {B : Finset (ι → α)} {d M r : ℕ} (hα : Fintype.card α = 2)
    (hd : 1 ≤ d) (hdn : 2 * d ≤ Fintype.card ι) (hM : 1 ≤ M)
    (hdist : ∀ c₁ ∈ B, ∀ c₂ ∈ B, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hr : (r : ℝ) ≤ johnsonListRadius (Fintype.card ι) d M) (z : ι → α) :
    (B.filter fun c ↦ c ∈ hammingBall z r).card ≤ M := by
  by_contra hgt
  have hle_succ : M + 1 ≤ (B.filter fun c ↦ c ∈ hammingBall z r).card := Nat.lt_iff_add_one_le.mp
    (not_le.mp hgt)
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle_succ
  set n : ℕ := Fintype.card ι
  set K : ℕ := M + 1
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2 * d) hdn
  let k : ι → ℕ := fun i ↦ (S.filter fun c ↦ c i ≠ z i).card
  let W : ℕ := ∑ i : ι, k i
  have hW_eq : W = ∑ c ∈ S, hammingDist c z := by
    simp only [W, k, hammingDist, Finset.card_filter]
    exact Finset.sum_comm
  have hW_le_nat : W ≤ K * r := by
    rw [hW_eq]
    calc
      ∑ c ∈ S, hammingDist c z ≤ ∑ _c ∈ S, r := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        have hc_ball : c ∈ hammingBall z r := (Finset.mem_filter.mp (hS_sub hc)).2
        rw [hammingDist_comm]
        exact mem_hammingBall.mp hc_ball
      _ = K * r := by simp [hS_card, K]
  have hW_le_real : (W : ℝ) ≤ (K : ℝ) * johnsonListRadius n d M := by
    calc
      (W : ℝ) ≤ (K : ℝ) * (r : ℝ) := by exact_mod_cast hW_le_nat
      _ ≤ (K : ℝ) * johnsonListRadius n d M :=
        mul_le_mul_of_nonneg_left hr (by positivity)
  have hdist_lower_nat : K * M * d ≤ ∑ c₁ ∈ S, ∑ c₂ ∈ S, hammingDist c₁ c₂ := by
    have hrow : ∀ c₁ ∈ S, M * d ≤ ∑ c₂ ∈ S, hammingDist c₁ c₂ := fun c₁ hc₁ ↦ by
      rw [← Finset.add_sum_erase _ _ hc₁, hammingDist_self, zero_add]
      have herase_card : (S.erase c₁).card = M := by
        rw [Finset.card_erase_of_mem hc₁, hS_card]
        rfl
      calc
        M * d = ∑ _c₂ ∈ S.erase c₁, d := by simp [herase_card]
        _ ≤ ∑ c₂ ∈ S.erase c₁, hammingDist c₁ c₂ := by
          refine Finset.sum_le_sum fun c₂ hc₂ ↦ ?_
          obtain ⟨hne, hc₂S⟩ := Finset.mem_erase.mp hc₂
          exact hdist c₁ (Finset.mem_filter.mp (hS_sub hc₁)).1
            c₂ (Finset.mem_filter.mp (hS_sub hc₂S)).1 hne.symm
    calc
      K * M * d = ∑ _c₁ ∈ S, M * d := by
        rw [Finset.sum_const, hS_card, smul_eq_mul]
        ring
      _ ≤ ∑ c₁ ∈ S, ∑ c₂ ∈ S, hammingDist c₁ c₂ := Finset.sum_le_sum hrow
  have hcoord_id : ∀ i : ι,
      (∑ c₁ ∈ S, ∑ c₂ ∈ S, if c₁ i ≠ c₂ i then (1 : ℝ) else 0) =
        2 * (K : ℝ) * (k i : ℝ) - 2 * (k i : ℝ) ^ 2 := by
    intro i
    let k₀ : ℕ := (S.filter fun c ↦ c i = z i).card
    have hk_sum : k i + k₀ = K := by
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun c : ι → α ↦ c i = z i)
      simpa [k, k₀, hS_card, K, add_comm] using hpart
    have hterm : ∀ c₁ c₂ : ι → α,
        (if c₁ i ≠ c₂ i then (1 : ℝ) else 0) =
          (if c₁ i ≠ z i then 1 else 0) * (if c₂ i = z i then 1 else 0) +
            (if c₁ i = z i then 1 else 0) * (if c₂ i ≠ z i then 1 else 0) := by
      intro c₁ c₂
      by_cases hne : c₁ i ≠ c₂ i
      · rcases (binary_ne_iff hα (c₁ i) (c₂ i) (z i)).mp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ite_eq_left hne, ite_eq_left h1, ite_eq_left h2, ite_eq_right h1,
            ite_eq_right (not_not.mpr h2)]
          ring
        · rw [ite_eq_left hne, ite_eq_right (not_not.mpr h1), ite_eq_left h1, ite_eq_left h2]
          ring
      · push Not at hne
        rw [ite_eq_right (not_not.mpr hne)]
        by_cases h1 : c₁ i = z i
        · have h2 : c₂ i = z i := hne.symm.trans h1
          rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2)]
          ring
        · have h2 : c₂ i ≠ z i := fun h2 ↦ h1 (hne.trans h2)
          rw [ite_eq_right h2, ite_eq_right h1]
          ring
    have hrewrite :
        (∑ c₁ ∈ S, ∑ c₂ ∈ S, if c₁ i ≠ c₂ i then (1 : ℝ) else 0) =
          ∑ c₁ ∈ S, ∑ c₂ ∈ S,
            ((if c₁ i ≠ z i then 1 else 0) * (if c₂ i = z i then 1 else 0) +
              (if c₁ i = z i then 1 else 0) * (if c₂ i ≠ z i then 1 else 0)) :=
      Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ hterm c₁ c₂
    rw [hrewrite]
    simp_rw [Finset.sum_add_distrib]
    have hs1 :
        (∑ c₁ ∈ S, ∑ c₂ ∈ S,
          (if c₁ i ≠ z i then (1 : ℝ) else 0) * (if c₂ i = z i then 1 else 0)) =
        (k i : ℝ) * (k₀ : ℝ) := by
      rw [← Finset.sum_mul_sum]
      simp only [Finset.sum_boole, k, k₀]
    have hs2 :
        (∑ c₁ ∈ S, ∑ c₂ ∈ S,
          (if c₁ i = z i then (1 : ℝ) else 0) * (if c₂ i ≠ z i then 1 else 0)) =
        (k₀ : ℝ) * (k i : ℝ) := by
      rw [← Finset.sum_mul_sum]
      simp only [Finset.sum_boole, k, k₀]
    have hk_sum_real : (k₀ : ℝ) = (K : ℝ) - (k i : ℝ) := by
      have hcast : (k i : ℝ) + (k₀ : ℝ) = (K : ℝ) := by exact_mod_cast hk_sum
      linarith
    rw [hs1, hs2, hk_sum_real]
    ring
  have hdist_eq_real :
      (∑ c₁ ∈ S, ∑ c₂ ∈ S, (hammingDist c₁ c₂ : ℝ)) =
        2 * (K : ℝ) * (W : ℝ) - 2 * ∑ i : ι, (k i : ℝ) ^ 2 := by
    have hswap :
        (∑ c₁ ∈ S, ∑ c₂ ∈ S, (hammingDist c₁ c₂ : ℝ)) =
          ∑ i : ι, ∑ c₁ ∈ S, ∑ c₂ ∈ S, if c₁ i ≠ c₂ i then (1 : ℝ) else 0 := by
      simp_rw [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      calc
        (∑ c₁ ∈ S, ∑ c₂ ∈ S, ∑ i : ι, if c₁ i ≠ c₂ i then (1 : ℝ) else 0)
          = ∑ c₁ ∈ S, ∑ i : ι, ∑ c₂ ∈ S, if c₁ i ≠ c₂ i then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : ι, ∑ c₁ ∈ S, ∑ c₂ ∈ S, if c₁ i ≠ c₂ i then (1 : ℝ) else 0 := Finset.sum_comm
    rw [hswap]
    simp_rw [hcoord_id, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [W, Nat.cast_sum]
  have hdist_lower_real :
      (K : ℝ) * (M : ℝ) * (d : ℝ) ≤ 2 * (K : ℝ) * (W : ℝ) - 2 * ∑ i : ι, (k i : ℝ) ^ 2 := by
    rw [← hdist_eq_real]
    exact_mod_cast hdist_lower_nat
  have hcs : (W : ℝ) ^ 2 ≤ (n : ℝ) * ∑ i : ι, (k i : ℝ) ^ 2 := by
    simpa [W] using sq_sum_le_card_mul_sum_sq (fun i : ι ↦ (k i : ℝ))
  have hquad_upper :
      ((n : ℝ) * (K : ℝ) - 2 * (W : ℝ)) ^ 2 ≤
        (n : ℝ) ^ 2 * (K : ℝ) ^ 2 - 2 * (n : ℝ) * (d : ℝ) * (K : ℝ) * (M : ℝ) := by
    have hn_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdist_lower_real hn_nonneg
    nlinarith
  have hj_le_half : 2 * johnsonListRadius n d M ≤ (n : ℝ) := by
    have h := johnsonListRadius_le_half n d M
    linarith
  have hquad_lower :
      (K : ℝ) ^ 2 * ((n : ℝ) - 2 * johnsonListRadius n d M) ^ 2 ≤
        ((n : ℝ) * (K : ℝ) - 2 * (W : ℝ)) ^ 2 := by
    have hnonneg : 0 ≤ (K : ℝ) * ((n : ℝ) - 2 * johnsonListRadius n d M) :=
      mul_nonneg (by positivity) (by linarith)
    have hle : (K : ℝ) * ((n : ℝ) - 2 * johnsonListRadius n d M) ≤
        (n : ℝ) * (K : ℝ) - 2 * (W : ℝ) := by
      linarith
    have hpow := pow_le_pow_left₀ hnonneg hle 2
    rwa [mul_pow] at hpow
  have hj_sq := sq_sub_two_mul_johnsonListRadius hn1 hM hdn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hj_sq_expanded :
      ((n : ℝ) - 2 * johnsonListRadius n d M) ^ 2 =
        (n : ℝ) ^ 2 - 2 * (n : ℝ) * (d : ℝ) * (((M : ℝ) - 1) / M) := by
    rw [hj_sq]
    field_simp [hn_ne, hM_pos.ne']
  have hineq :
      2 * (n : ℝ) * (d : ℝ) * (K : ℝ) * (M : ℝ) ≤
        2 * (n : ℝ) * (d : ℝ) * (K : ℝ) ^ 2 * (((M : ℝ) - 1) / M) := by
    rw [hj_sq_expanded] at hquad_lower
    nlinarith
  have hineq_mul :
      2 * (n : ℝ) * (d : ℝ) * (K : ℝ) * (M : ℝ) ^ 2 ≤
        2 * (n : ℝ) * (d : ℝ) * (K : ℝ) ^ 2 * ((M : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_right hineq hM_pos.le
    have hcancel : (((M : ℝ) - 1) / M) * (M : ℝ) = (M : ℝ) - 1 := div_mul_cancel₀ _ hM_pos.ne'
    calc
      2 * (n : ℝ) * (d : ℝ) * (K : ℝ) * (M : ℝ) ^ 2
        = 2 * (n : ℝ) * (d : ℝ) * (K : ℝ) * (M : ℝ) * (M : ℝ) := by ring
      _ ≤ 2 * (n : ℝ) * (d : ℝ) * (K : ℝ) ^ 2 * (((M : ℝ) - 1) / M) * (M : ℝ) := h
      _ = 2 * (n : ℝ) * (d : ℝ) * (K : ℝ) ^ 2 * ((((M : ℝ) - 1) / M) * (M : ℝ)) := by ring
      _ = 2 * (n : ℝ) * (d : ℝ) * (K : ℝ) ^ 2 * ((M : ℝ) - 1) := by rw [hcancel]
  have hK_eq : (K : ℝ) = (M : ℝ) + 1 := by exact_mod_cast (rfl : K = M + 1)
  have hcontra_nonpos : 2 * (n : ℝ) * (d : ℝ) * ((M : ℝ) + 1) ≤ 0 := by
    rw [hK_eq] at hineq_mul
    nlinarith
  have hcontra_pos : 0 < 2 * (n : ℝ) * (d : ℝ) * ((M : ℝ) + 1) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  linarith

/-- **Constant-list binary Johnson bound (`Set` form)**: if `Fintype.card α = 2` and a code
`C : Set (ι → α)` has pairwise minimum distance at least `d ≥ 1` with `2 * d ≤ Fintype.card ι`,
`1 ≤ M`, and `(r : ℝ) ≤ johnsonListRadius (Fintype.card ι) d M`, then every closed Hamming ball
`hammingBall z r` intersects `C` in at most `M` codewords. -/
theorem ncard_inter_hammingBall_le_of_le_johnsonListRadius
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {d M r : ℕ} (hα : Fintype.card α = 2)
    (hd : 1 ≤ d) (hdn : 2 * d ≤ Fintype.card ι) (hM : 1 ≤ M)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hr : (r : ℝ) ≤ johnsonListRadius (Fintype.card ι) d M) (z : ι → α) :
    (C ∩ (hammingBall z r : Set (ι → α))).ncard ≤ M := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have htoFinset :
      (C ∩ (hammingBall z r : Set (ι → α))).toFinset =
        C.toFinset.filter fun c ↦ c ∈ hammingBall z r := by
    ext c
    simp
  rw [htoFinset]
  refine card_filter_mem_hammingBall_le_of_le_johnsonListRadius hα hd hdn hM ?_ hr z
  intro c₁ hc₁ c₂ hc₂ hne
  exact hdist c₁ (Set.mem_toFinset.mp hc₁) c₂ (Set.mem_toFinset.mp hc₂) hne

/-- **Constant-list binary Johnson bound on `Fin n → ZMod 2`**: for any code
`C : Set (Fin n → ZMod 2)` of pairwise distance at least `d ≥ 1` with `2 * d ≤ n`, `1 ≤ M`, and
`(r : ℝ) ≤ johnsonListRadius n d M`, every closed Hamming ball `hammingBall z r` contains at most
`M` codewords of `C`. -/
theorem ncard_inter_hammingBall_le_of_le_johnsonListRadius_zmod_two
    {n d M r : ℕ} {C : Set (Fin n → ZMod 2)}
    (hd : 1 ≤ d) (hdn : 2 * d ≤ n) (hM : 1 ≤ M)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hr : (r : ℝ) ≤ johnsonListRadius n d M) (z : Fin n → ZMod 2) :
    (C ∩ (hammingBall z r : Set (Fin n → ZMod 2))).ncard ≤ M := by
  have hα : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hdn' : 2 * d ≤ Fintype.card (Fin n) := by simpa using hdn
  have hr' : (r : ℝ) ≤ johnsonListRadius (Fintype.card (Fin n)) d M := by simpa using hr
  exact ncard_inter_hammingBall_le_of_le_johnsonListRadius hα hd hdn' hM hdist hr' z

end ConstantListBound

/-! ### 3. Linear-list binary Johnson bound -/

section LinearListBound

private lemma nonpos_of_sum_smul_eq_zero {κ ι : Type*} [Fintype κ] [Fintype ι]
    {f : κ → ι → ℝ} (hpos : ∀ a : κ, 0 < ∑ i : ι, f a i)
    (hdot : ∀ a b : κ, a ≠ b → ∑ i : ι, f a i * f b i ≤ 0)
    {w : κ → ℝ} (hw : ∑ a : κ, w a • f a = 0) :
    ∀ a : κ, w a ≤ 0 := by
  classical
  let P : Finset κ := Finset.univ.filter fun a ↦ 0 < w a
  let Q : Finset κ := Finset.univ.filter fun a ↦ ¬ 0 < w a
  have hsplit : ∀ i : ι,
      ∑ a ∈ P, w a * f a i = ∑ b ∈ Q, (-w b) * f b i := by
    intro i
    have h0 : ∑ a : κ, w a * f a i = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw i
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset κ))
      (p := fun a : κ ↦ 0 < w a) (f := fun a ↦ w a * f a i)
    have hneg : ∑ b ∈ Q, (-w b) * f b i = -∑ b ∈ Q, w b * f b i := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [h0] at hpart
    linarith
  have hsq_nonpos : ∑ i : ι, (∑ a ∈ P, w a * f a i) ^ 2 ≤ 0 := by
    have hsq_eq :
        ∑ i : ι, (∑ a ∈ P, w a * f a i) ^ 2 =
          ∑ a ∈ P, ∑ b ∈ Q, w a * (-w b) * (∑ i : ι, f a i * f b i) := by
      calc
        ∑ i : ι, (∑ a ∈ P, w a * f a i) ^ 2
          = ∑ i : ι, (∑ a ∈ P, w a * f a i) * (∑ b ∈ Q, (-w b) * f b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, hsplit i]
        _ = ∑ i : ι, ∑ a ∈ P, ∑ b ∈ Q, (w a * f a i) * ((-w b) * f b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul_sum]
        _ = ∑ a ∈ P, ∑ i : ι, ∑ b ∈ Q, (w a * f a i) * ((-w b) * f b i) := Finset.sum_comm
        _ = ∑ a ∈ P, ∑ b ∈ Q, ∑ i : ι, (w a * (-w b)) * (f a i * f b i) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = ∑ a ∈ P, ∑ b ∈ Q, w a * (-w b) * (∑ i : ι, f a i * f b i) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.mul_sum]
    rw [hsq_eq]
    refine Finset.sum_nonpos fun a ha ↦ Finset.sum_nonpos fun b hb ↦ ?_
    have hwa : 0 < w a := (Finset.mem_filter.mp ha).2
    have hwb : ¬ 0 < w b := (Finset.mem_filter.mp hb).2
    have hab : a ≠ b := fun heq ↦ hwb (heq ▸ hwa)
    have hwprod : 0 ≤ w a * (-w b) := mul_nonneg hwa.le (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos hwprod (hdot a b hab)
  have hP_zero_coord : ∀ i : ι, ∑ a ∈ P, w a * f a i = 0 := by
    have hsum_zero : ∑ i : ι, (∑ a ∈ P, w a * f a i) ^ 2 = 0 :=
      le_antisymm hsq_nonpos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    intro i
    have hi_sq : (∑ a ∈ P, w a * f a i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi_sq
  have hP_total_zero : ∑ a ∈ P, w a * (∑ i : ι, f a i) = 0 := by
    calc
      ∑ a ∈ P, w a * (∑ i : ι, f a i)
        = ∑ a ∈ P, ∑ i : ι, w a * f a i := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : ι, ∑ a ∈ P, w a * f a i := Finset.sum_comm
      _ = 0 := by simp [hP_zero_coord]
  intro a₀
  by_contra ha₀_gt
  have ha₀_pos : 0 < w a₀ := not_le.mp ha₀_gt
  have hP_nonempty : P.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_pos⟩⟩
  have hP_pos : 0 < ∑ a ∈ P, w a * (∑ i : ι, f a i) := by
    refine Finset.sum_pos (fun a ha ↦ ?_) hP_nonempty
    exact mul_pos (Finset.mem_filter.mp ha).2 (hpos a)
  linarith

/-- Any finite family of vectors in `ι → ℝ` with strictly positive coordinate sums and nonpositive
off-diagonal Euclidean inner products is linearly independent over `ℝ`. -/
private lemma linearIndependent_of_sum_pos_of_dot_nonpos
    {κ ι : Type*} [Finite κ] [Fintype ι] {f : κ → ι → ℝ}
    (hpos : ∀ a : κ, 0 < ∑ i : ι, f a i)
    (hdot : ∀ a b : κ, a ≠ b → ∑ i : ι, f a i * f b i ≤ 0) :
    LinearIndependent ℝ f := by
  cases nonempty_fintype κ
  refine Fintype.linearIndependent_iff.mpr fun w hw a ↦ ?_
  have hw_le : w a ≤ 0 := nonpos_of_sum_smul_eq_zero hpos hdot hw a
  have hneg_w : ∑ b : κ, (-w b) • f b = 0 := by
    simp [neg_smul, Finset.sum_neg_distrib, hw]
  have hneg_le : -w a ≤ 0 := nonpos_of_sum_smul_eq_zero hpos hdot hneg_w a
  linarith

private lemma sum_bipolar_eq_card_sub_two_mul_hammingDist
    {ι α : Type*} [Fintype ι] [DecidableEq α] (c z : ι → α) :
    (∑ i : ι, if c i = z i then (1 : ℝ) else -1) =
      (Fintype.card ι : ℝ) - 2 * (hammingDist c z : ℝ) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i : ι ↦ c i = z i)
  have hdist : (Finset.univ.filter fun i : ι ↦ ¬ c i = z i).card = hammingDist c z := rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i : ι ↦ c i = z i) (f := fun i : ι ↦ if c i = z i then (1 : ℝ) else -1)
  have hs1 :
      (∑ i ∈ Finset.univ.filter (fun i : ι ↦ c i = z i),
        if c i = z i then (1 : ℝ) else -1) =
      ((Finset.univ.filter fun i : ι ↦ c i = z i).card : ℝ) := by
    calc
      (∑ i ∈ Finset.univ.filter (fun i : ι ↦ c i = z i),
        if c i = z i then (1 : ℝ) else -1)
        = ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ c i = z i), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [(Finset.mem_filter.mp hi).2]
      _ = ((Finset.univ.filter fun i : ι ↦ c i = z i).card : ℝ) := by simp
  have hs2 :
      (∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ c i = z i),
        if c i = z i then (1 : ℝ) else -1) =
      -(hammingDist c z : ℝ) := by
    calc
      (∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ c i = z i),
        if c i = z i then (1 : ℝ) else -1)
        = ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ ¬ c i = z i), (-1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [(Finset.mem_filter.mp hi).2]
      _ = -(hammingDist c z : ℝ) := by simp [hdist]
  have hpart_real :
      ((Finset.univ.filter fun i : ι ↦ c i = z i).card : ℝ) + (hammingDist c z : ℝ) =
        (Fintype.card ι : ℝ) := by
    rw [← hdist]
    exact_mod_cast hpart
  linarith

/-- **Linear-list binary Johnson bound (`Finset` form)**: if `Fintype.card α = 2` and a finite code
`B : Finset (ι → α)` has pairwise minimum distance at least `d ≥ 1` with `2 * d < Fintype.card ι`
and `(r : ℝ) < johnsonRadius (Fintype.card ι) d`, then every closed Hamming ball `hammingBall z r`
contains at most `Fintype.card ι` codewords of `B`. -/
theorem card_filter_mem_hammingBall_le_card_of_lt_johnsonRadius
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {B : Finset (ι → α)} {d r : ℕ} (hα : Fintype.card α = 2)
    (hd : 1 ≤ d) (hdn : 2 * d < Fintype.card ι)
    (hdist : ∀ c₁ ∈ B, ∀ c₂ ∈ B, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hr : (r : ℝ) < johnsonRadius (Fintype.card ι) d) (z : ι → α) :
    (B.filter fun c ↦ c ∈ hammingBall z r).card ≤ Fintype.card ι := by
  set n : ℕ := Fintype.card ι
  have hn_pos_nat : 0 < n := (Nat.mul_pos zero_lt_two hd).trans hdn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hdn_real : 2 * (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
  have hrad_pos : 0 < 1 - 2 * (d : ℝ) / n := by
    have hdiv_lt : 2 * (d : ℝ) / n < 1 := (div_lt_one hn_pos).mpr hdn_real
    linarith
  set α₀ : ℝ := √(1 - 2 * (d : ℝ) / n)
  have hα₀_pos : 0 < α₀ := Real.sqrt_pos.mpr hrad_pos
  have hα₀_sq : α₀ ^ 2 * (n : ℝ) = (n : ℝ) - 2 * (d : ℝ) := by
    rw [Real.sq_sqrt hrad_pos.le]
    field_simp [hn_pos.ne']
  have hj_eq : (n : ℝ) - 2 * johnsonRadius n d = α₀ * (n : ℝ) := by
    rw [johnsonRadius_def]
    change (n : ℝ) - 2 * ((n : ℝ) / 2 * (1 - α₀)) = α₀ * (n : ℝ)
    ring
  let S : Finset (ι → α) := B.filter fun c ↦ c ∈ hammingBall z r
  let σ : (ι → α) → ι → ℝ := fun c i ↦ if c i = z i then 1 else -1
  let f : S → ι → ℝ := fun c i ↦ σ c.1 i - α₀
  have hσ_gt : ∀ c : S, α₀ * (n : ℝ) < ∑ i : ι, σ c.1 i := by
    intro c
    have hc_ball : c.1 ∈ hammingBall z r := (Finset.mem_filter.mp c.2).2
    have hcz_le : (hammingDist c.1 z : ℝ) ≤ (r : ℝ) := by
      rw [hammingDist_comm]
      exact_mod_cast mem_hammingBall.mp hc_ball
    rw [sum_bipolar_eq_card_sub_two_mul_hammingDist]
    linarith
  have hf_pos : ∀ c : S, 0 < ∑ i : ι, f c i := by
    intro c
    have hsum : (∑ i : ι, f c i) = (∑ i : ι, σ c.1 i) - α₀ * (n : ℝ) := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      ring
    linarith [hσ_gt c]
  have hf_dot : ∀ c₁ c₂ : S, c₁ ≠ c₂ → ∑ i : ι, f c₁ i * f c₂ i ≤ 0 := by
    intro c₁ c₂ hne
    have hne_val : c₁.1 ≠ c₂.1 := fun h ↦ hne (Subtype.ext h)
    have hprod_σ : ∀ i : ι, σ c₁.1 i * σ c₂.1 i = if c₁.1 i = c₂.1 i then 1 else -1 := by
      intro i
      by_cases heq : c₁.1 i = c₂.1 i
      · have hiff := (binary_eq_iff hα (c₁.1 i) (c₂.1 i) (z i)).mp heq
        by_cases hz : c₁.1 i = z i
        · have hz2 : c₂.1 i = z i := hiff.mp hz
          dsimp [σ]
          rw [ite_eq_left hz, ite_eq_left hz2, ite_eq_left heq]
          ring
        · have hz2 : c₂.1 i ≠ z i := fun h ↦ hz (hiff.mpr h)
          dsimp [σ]
          rw [ite_eq_right hz, ite_eq_right hz2, ite_eq_left heq]
          ring
      · rcases (binary_ne_iff hα (c₁.1 i) (c₂.1 i) (z i)).mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp [σ]
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right heq]
          ring
        · dsimp [σ]
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right heq]
          ring
    have hsum_prod_σ :
        (∑ i : ι, σ c₁.1 i * σ c₂.1 i) = (n : ℝ) - 2 * (hammingDist c₁.1 c₂.1 : ℝ) := by
      simp_rw [hprod_σ]
      exact sum_bipolar_eq_card_sub_two_mul_hammingDist c₁.1 c₂.1
    have hd_pair : (d : ℝ) ≤ (hammingDist c₁.1 c₂.1 : ℝ) := by
      exact_mod_cast hdist c₁.1 (Finset.mem_filter.mp c₁.2).1
        c₂.1 (Finset.mem_filter.mp c₂.2).1 hne_val
    have hexp :
        (∑ i : ι, f c₁ i * f c₂ i) =
          (∑ i : ι, σ c₁.1 i * σ c₂.1 i) - α₀ * (∑ i : ι, σ c₁.1 i) -
            α₀ * (∑ i : ι, σ c₂.1 i) + α₀ ^ 2 * (n : ℝ) := by
      calc
        (∑ i : ι, f c₁ i * f c₂ i)
          = ∑ i : ι, (σ c₁.1 i * σ c₂.1 i - α₀ * σ c₁.1 i - α₀ * σ c₂.1 i + α₀ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [f]
            ring
        _ = (∑ i : ι, σ c₁.1 i * σ c₂.1 i) - α₀ * (∑ i : ι, σ c₁.1 i) -
              α₀ * (∑ i : ι, σ c₂.1 i) + α₀ ^ 2 * (n : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
            ring
    have hm1 : α₀ * (α₀ * (n : ℝ)) < α₀ * (∑ i : ι, σ c₁.1 i) :=
      mul_lt_mul_of_pos_left (hσ_gt c₁) hα₀_pos
    have hm2 : α₀ * (α₀ * (n : ℝ)) < α₀ * (∑ i : ι, σ c₂.1 i) :=
      mul_lt_mul_of_pos_left (hσ_gt c₂) hα₀_pos
    rw [hexp, hsum_prod_σ]
    nlinarith
  have hli : LinearIndependent ℝ f := linearIndependent_of_sum_pos_of_dot_nonpos hf_pos hf_dot
  have hcard_le : Fintype.card S ≤ Module.finrank ℝ (ι → ℝ) := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe, Module.finrank_pi, S] using hcard_le

/-- **Linear-list binary Johnson bound (`Set` form)**: if `Fintype.card α = 2` and a code
`C : Set (ι → α)` has pairwise minimum distance at least `d ≥ 1` with `2 * d < Fintype.card ι`
and `(r : ℝ) < johnsonRadius (Fintype.card ι) d`, then every closed Hamming ball `hammingBall z r`
intersects `C` in at most `Fintype.card ι` codewords. -/
theorem ncard_inter_hammingBall_le_card_of_lt_johnsonRadius
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {d r : ℕ} (hα : Fintype.card α = 2)
    (hd : 1 ≤ d) (hdn : 2 * d < Fintype.card ι)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hr : (r : ℝ) < johnsonRadius (Fintype.card ι) d) (z : ι → α) :
    (C ∩ (hammingBall z r : Set (ι → α))).ncard ≤ Fintype.card ι := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have htoFinset :
      (C ∩ (hammingBall z r : Set (ι → α))).toFinset =
        C.toFinset.filter fun c ↦ c ∈ hammingBall z r := by
    ext c
    simp
  rw [htoFinset]
  refine card_filter_mem_hammingBall_le_card_of_lt_johnsonRadius hα hd hdn ?_ hr z
  intro c₁ hc₁ c₂ hc₂ hne
  exact hdist c₁ (Set.mem_toFinset.mp hc₁) c₂ (Set.mem_toFinset.mp hc₂) hne

/-- **Linear-list binary Johnson bound on `Fin n → ZMod 2`**: for any code
`C : Set (Fin n → ZMod 2)` of pairwise distance at least `d ≥ 1` with `2 * d < n` and
`(r : ℝ) < johnsonRadius n d`, every closed Hamming ball `hammingBall z r` contains at most `n`
codewords of `C`. -/
theorem ncard_inter_hammingBall_le_of_lt_johnsonRadius_zmod_two
    {n d r : ℕ} {C : Set (Fin n → ZMod 2)}
    (hd : 1 ≤ d) (hdn : 2 * d < n)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    (hr : (r : ℝ) < johnsonRadius n d) (z : Fin n → ZMod 2) :
    (C ∩ (hammingBall z r : Set (Fin n → ZMod 2))).ncard ≤ n := by
  have hα : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hdn' : 2 * d < Fintype.card (Fin n) := by simpa using hdn
  have hr' : (r : ℝ) < johnsonRadius (Fintype.card (Fin n)) d := by simpa using hr
  simpa using ncard_inter_hammingBall_le_card_of_lt_johnsonRadius hα hd hdn' hdist hr' z

end LinearListBound

/-! ### 4. Attainment and hypothesis-sharpness witnesses -/

section Sharpness

/-- Exact evaluation `johnsonListRadius 8 4 4 = 2`. -/
theorem johnsonListRadius_eight_four_four : johnsonListRadius 8 4 4 = 2 := by
  rw [johnsonListRadius_def]
  push_cast
  have hrad : (1 : ℝ) - (4 - 1) / 4 * (2 * 4 / 8) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by positivity)]
  norm_num

private lemma range_code_params {m n d r : ℕ} {f : Fin m → Fin n → ZMod 2} {z : Fin n → ZMod 2}
    (hd : 1 ≤ d) (hpair : ∀ i j : Fin m, i ≠ j → d ≤ hammingDist (f i) (f j))
    {i₀ j₀ : Fin m} (hij₀ : i₀ ≠ j₀) (hd₀ : hammingDist (f i₀) (f j₀) = d)
    (hball : ∀ i : Fin m, hammingDist z (f i) ≤ r) :
    (Set.range f).hammingMinDist = d ∧
      (∀ c₁ ∈ Set.range f, ∀ c₂ ∈ Set.range f, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂) ∧
      (Set.range f ∩ (hammingBall z r : Set (Fin n → ZMod 2))).ncard = m := by
  have hf_inj : Function.Injective f := fun i j hij ↦ by_contra fun hne ↦ by
    have h := hpair i j hne
    rw [hij, hammingDist_self] at h
    omega
  have hdist : ∀ c₁ ∈ Set.range f, ∀ c₂ ∈ Set.range f, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂ := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hpair i j (fun h ↦ hne (congrArg f h))
  have hne₀ : f i₀ ≠ f j₀ := hf_inj.ne hij₀
  have hi₀ : f i₀ ∈ Set.range f := ⟨i₀, rfl⟩
  have hj₀ : f j₀ ∈ Set.range f := ⟨j₀, rfl⟩
  have hnontriv : (Set.range f).Nontrivial := ⟨f i₀, hi₀, f j₀, hj₀, hne₀⟩
  have hmin : (Set.range f).hammingMinDist = d :=
    le_antisymm ((Set.hammingMinDist_le hi₀ hj₀ hne₀).trans_eq hd₀)
      ((Set.le_hammingMinDist_iff hnontriv).mpr hdist)
  have hinter : Set.range f ∩ (hammingBall z r : Set (Fin n → ZMod 2)) = Set.range f :=
    Set.inter_eq_left.mpr (by rintro _ ⟨i, rfl⟩; exact mem_hammingBall.mpr (hball i))
  refine ⟨hmin, hdist, ?_⟩
  rw [hinter, Set.ncard_range_of_injective hf_inj]
  simp

/-- **Exact attainment of `M` in the constant-list binary Johnson bound**: in `Fin 8 → ZMod 2` at
`d = 4` and `M = 4` (where `2 * d = 8 ≤ 8` and `johnsonListRadius 8 4 4 = 2`), the `4`-word code
`{![0,0,0,0,0,0,0,0], ![1,1,1,1,0,0,0,0], ![1,1,0,0,1,1,0,0], ![1,1,0,0,0,0,1,1]}` has exact
minimum Hamming distance `4` and intersects `hammingBall ![1,1,0,0,0,0,0,0] 2` in all `4`
codewords. -/
theorem exists_code_ncard_inter_hammingBall_eq_four_fin_eight :
    ∃ (C : Set (Fin 8 → ZMod 2)) (z : Fin 8 → ZMod 2),
      C.hammingMinDist = 4 ∧
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 4 ≤ hammingDist c₁ c₂) ∧
        johnsonListRadius 8 4 4 = (2 : ℕ) ∧
        (C ∩ (hammingBall z 2 : Set (Fin 8 → ZMod 2))).ncard = 4 := by
  let f : Fin 4 → Fin 8 → ZMod 2 := fun k ↦
    match k with
    | 0 => ![0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => ![1, 1, 1, 1, 0, 0, 0, 0]
    | 2 => ![1, 1, 0, 0, 1, 1, 0, 0]
    | 3 => ![1, 1, 0, 0, 0, 0, 1, 1]
  let z : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 0, 0]
  obtain ⟨hmin, hdist, hncard⟩ := range_code_params (f := f) (z := z) (d := 4) (r := 2)
    (by decide) (by decide) (i₀ := 0) (j₀ := 1) (by decide) (by decide) (by decide)
  exact ⟨Set.range f, z, hmin, hdist, by exact_mod_cast johnsonListRadius_eight_four_four, hncard⟩

/-- **Sharpness of `2 * d < n` in the linear-list binary Johnson bound**: in `Fin 3 → ZMod 2` at
`d = 2` (`2 * d = 4 > 3`), `singleParityCheckCode (ZMod 2) (Fin 3)` has minimum Hamming distance
`2`, while `hammingBall 0 2` contains `4 > 3` codewords. -/
theorem ncard_singleParityCheckCode_inter_hammingBall_fin_three :
    Set.hammingMinDist (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 2 ∧
      ((singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) ∩
        (hammingBall (0 : Fin 3 → ZMod 2) 2 : Set (Fin 3 → ZMod 2))).ncard = 4 := by
  have hmin :
      Set.hammingMinDist (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 2 :=
    hammingMinDist_singleParityCheckCode (by simp)
  have hsub :
      (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) ⊆
        (hammingBall (0 : Fin 3 → ZMod 2) 2 : Set (Fin 3 → ZMod 2)) := by
    intro x hx
    rw [Finset.mem_coe, mem_hammingBall]
    rw [SetLike.mem_coe, mem_singleParityCheckCode] at hx
    revert x hx
    decide
  have hinter :
      ((singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) ∩
        (hammingBall (0 : Fin 3 → ZMod 2) 2 : Set (Fin 3 → ZMod 2))) =
        (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) :=
    Set.inter_eq_left.mpr hsub
  have hncard :
      (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).ncard = 4 := by
    rw [Set.ncard_def]
    change Nat.card (singleParityCheckCode (ZMod 2) (Fin 3)) = 4
    rw [natCard_singleParityCheckCode]
    simp
  exact ⟨hmin, hinter.symm ▸ hncard⟩

/-- Exact evaluation `johnsonRadius 9 4 = 3`. -/
theorem johnsonRadius_nine_four : johnsonRadius 9 4 = 3 := by
  rw [johnsonRadius_def]
  push_cast
  have hrad : (1 : ℝ) - 2 * 4 / 9 = (1 / 3 : ℝ) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by positivity)]
  norm_num

/-- **Sharpness of the strict inequality `(r : ℝ) < johnsonRadius n d` in the linear-list binary
Johnson bound**: at `n = 9` and `d = 4` (satisfying both `1 ≤ d` and `2 * d < n`), one has
`johnsonRadius 9 4 = 3`, and the `12`-word constant-weight-`3` code formed by the lines of
`AG(2, 3)` in `Fin 9 → ZMod 2` has exact minimum distance `4` while intersecting `hammingBall 0 3`
in `12 > 9` codewords. -/
theorem exists_code_ncard_inter_hammingBall_gt_card_at_johnsonRadius :
    ∃ C : Set (Fin 9 → ZMod 2),
      C.hammingMinDist = 4 ∧
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 4 ≤ hammingDist c₁ c₂) ∧
        johnsonRadius 9 4 = (3 : ℕ) ∧
        Fintype.card (Fin 9) <
          (C ∩ (hammingBall (0 : Fin 9 → ZMod 2) 3 : Set (Fin 9 → ZMod 2))).ncard := by
  let f : Fin 12 → Fin 9 → ZMod 2 := fun k ↦
    match k with
    | 0 => ![1, 1, 1, 0, 0, 0, 0, 0, 0]
    | 1 => ![0, 0, 0, 1, 1, 1, 0, 0, 0]
    | 2 => ![0, 0, 0, 0, 0, 0, 1, 1, 1]
    | 3 => ![1, 0, 0, 1, 0, 0, 1, 0, 0]
    | 4 => ![0, 1, 0, 0, 1, 0, 0, 1, 0]
    | 5 => ![0, 0, 1, 0, 0, 1, 0, 0, 1]
    | 6 => ![1, 0, 0, 0, 1, 0, 0, 0, 1]
    | 7 => ![0, 1, 0, 0, 0, 1, 1, 0, 0]
    | 8 => ![0, 0, 1, 1, 0, 0, 0, 1, 0]
    | 9 => ![1, 0, 0, 0, 0, 1, 0, 1, 0]
    | 10 => ![0, 1, 0, 1, 0, 0, 0, 0, 1]
    | 11 => ![0, 0, 1, 0, 1, 0, 1, 0, 0]
  obtain ⟨hmin, hdist, hncard⟩ := range_code_params (f := f) (z := 0) (d := 4) (r := 3)
    (by decide) (by decide) (i₀ := 0) (j₀ := 3) (by decide) (by decide) (by decide)
  refine ⟨Set.range f, hmin, hdist, by exact_mod_cast johnsonRadius_nine_four, ?_⟩
  rw [hncard]
  simp

end Sharpness

end TauCeti
