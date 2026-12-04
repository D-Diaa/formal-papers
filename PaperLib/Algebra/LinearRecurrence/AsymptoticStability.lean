/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.Horadam

/-!
# Asymptotic Stability and Qualitative Regimes of Real Second-Order Recurrences

This module develops the complex characteristic-root API, Elaydi's asymptotic stability theorem,
the Schur--Cohn stability criterion, and qualitative regime results (positive-root hyperbolic and
parabolic regimes together with the elliptic regimes) for tail solutions
`y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0` (`j ≥ j₀`) of real second-order linear recurrences,
building on `LinearRecurrence.orderTwo` and `LinearRecurrence.horadam`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `LinearRecurrence.orderTwoRootPlus`, `LinearRecurrence.orderTwoRootMinus`: the complex
  characteristic roots of `r ^ 2 + p₁ * r + p₂ = 0`.

## Main results

* `LinearRecurrence.orderTwoRootPlus_add_orderTwoRootMinus`,
  `LinearRecurrence.orderTwoRootPlus_mul_orderTwoRootMinus`,
  `LinearRecurrence.quadratic_eq_mul_orderTwoRoot`,
  `LinearRecurrence.norm_orderTwoRootPlus_of_neg`,
  `LinearRecurrence.norm_orderTwoRootMinus_of_neg`: Vieta identities, polynomial factorization,
  and elliptic modulus formulas.
* `LinearRecurrence.tendsto_zero_of_isSolution_orderTwo_of_norm_lt_one`,
  `LinearRecurrence.tendsto_zero_of_tail_orderTwo_of_norm_lt_one`,
  `LinearRecurrence.forall_isSolution_orderTwo_neg_tendsto_zero_iff`,
  `LinearRecurrence.norm_orderTwoRoots_lt_one_iff_schurCohn`,
  `LinearRecurrence.forall_isSolution_orderTwo_neg_tendsto_zero_iff_schurCohn`,
  `LinearRecurrence.tendsto_zero_of_tail_orderTwo_of_schurCohn`: Elaydi's asymptotic stability
  characterization and equivalence with the Schur--Cohn conditions `|p₂| < 1 ∧ |p₁| < 1 + p₂`.
* `LinearRecurrence.tendsto_zero_and_sign_of_tail_orderTwo_hyperbolic`,
  `LinearRecurrence.tendsto_abs_atTop_and_sign_of_tail_orderTwo_hyperbolic`: contractive and
  divergent positive-root hyperbolic regimes (`0 < p₁ ^ 2 - 4 * p₂`, `0 < r₂ < r₁`).
* `LinearRecurrence.tendsto_zero_and_sign_of_tail_orderTwo_parabolic`,
  `LinearRecurrence.tendsto_abs_atTop_and_sign_of_tail_orderTwo_parabolic`: contractive and
  divergent positive-root parabolic regimes (`p₁ ^ 2 - 4 * p₂ = 0`, `0 < -p₁ / 2`).
* `LinearRecurrence.frequently_pos_and_neg_of_tail_orderTwo_elliptic`,
  `LinearRecurrence.tendsto_zero_of_tail_orderTwo_elliptic`,
  `LinearRecurrence.bdd_and_not_tendsto_zero_of_tail_orderTwo_elliptic`,
  `LinearRecurrence.frequently_gt_and_lt_neg_of_tail_orderTwo_elliptic`: elliptic sign
  oscillation, decay (`p₂ < 1`), bounded non-convergence (`p₂ = 1`), and unbounded oscillation
  (`1 < p₂`) when `p₁ ^ 2 - 4 * p₂ < 0`.

## References

* Saber Elaydi, *An Introduction to Difference Equations*, 3rd ed., Undergraduate Texts in
  Mathematics, Springer, 2005 (Ch. 2, asymptotic stability and the Schur--Cohn/Jury criterion for
  second-order linear difference equations).
-/

public section

open Filter

namespace LinearRecurrence

/-! ### Complex characteristic roots of `r ^ 2 + p₁ * r + p₂ = 0` -/

section ComplexRoots

/-- The principal complex characteristic root of `r ^ 2 + p₁ * r + p₂ = 0`, agreeing with the
larger real root when `0 ≤ p₁ ^ 2 - 4 * p₂` and lying in the upper half-plane when
`p₁ ^ 2 - 4 * p₂ < 0`. -/
@[expose] noncomputable def orderTwoRootPlus (p₁ p₂ : ℝ) : ℂ :=
  if 0 ≤ p₁ ^ 2 - 4 * p₂ then (((-p₁ + Real.sqrt (p₁ ^ 2 - 4 * p₂)) / 2 : ℝ) : ℂ)
  else ⟨-p₁ / 2, Real.sqrt (4 * p₂ - p₁ ^ 2) / 2⟩

/-- The conjugate complex characteristic root of `r ^ 2 + p₁ * r + p₂ = 0`, agreeing with the
smaller real root when `0 ≤ p₁ ^ 2 - 4 * p₂` and lying in the lower half-plane when
`p₁ ^ 2 - 4 * p₂ < 0`. -/
@[expose] noncomputable def orderTwoRootMinus (p₁ p₂ : ℝ) : ℂ :=
  if 0 ≤ p₁ ^ 2 - 4 * p₂ then (((-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₂)) / 2 : ℝ) : ℂ)
  else ⟨-p₁ / 2, -Real.sqrt (4 * p₂ - p₁ ^ 2) / 2⟩

/-- Definitional formula for `LinearRecurrence.orderTwoRootPlus`. -/
theorem orderTwoRootPlus_def (p₁ p₂ : ℝ) :
    orderTwoRootPlus p₁ p₂ =
      if 0 ≤ p₁ ^ 2 - 4 * p₂ then (((-p₁ + Real.sqrt (p₁ ^ 2 - 4 * p₂)) / 2 : ℝ) : ℂ)
      else ⟨-p₁ / 2, Real.sqrt (4 * p₂ - p₁ ^ 2) / 2⟩ :=
  rfl

/-- Definitional formula for `LinearRecurrence.orderTwoRootMinus`. -/
theorem orderTwoRootMinus_def (p₁ p₂ : ℝ) :
    orderTwoRootMinus p₁ p₂ =
      if 0 ≤ p₁ ^ 2 - 4 * p₂ then (((-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₂)) / 2 : ℝ) : ℂ)
      else ⟨-p₁ / 2, -Real.sqrt (4 * p₂ - p₁ ^ 2) / 2⟩ :=
  rfl

@[simp, grind =]
theorem orderTwoRootPlus_re (p₁ p₂ : ℝ) : (orderTwoRootPlus p₁ p₂).re =
    if 0 ≤ p₁ ^ 2 - 4 * p₂ then (-p₁ + Real.sqrt (p₁ ^ 2 - 4 * p₂)) / 2 else -p₁ / 2 := by
  split_ifs <;> simp [orderTwoRootPlus_def, *]

@[simp, grind =]
theorem orderTwoRootPlus_im (p₁ p₂ : ℝ) : (orderTwoRootPlus p₁ p₂).im =
    if 0 ≤ p₁ ^ 2 - 4 * p₂ then 0 else Real.sqrt (4 * p₂ - p₁ ^ 2) / 2 := by
  split_ifs <;> simp [orderTwoRootPlus_def, *]

@[simp, grind =]
theorem orderTwoRootMinus_re (p₁ p₂ : ℝ) : (orderTwoRootMinus p₁ p₂).re =
    if 0 ≤ p₁ ^ 2 - 4 * p₂ then (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₂)) / 2 else -p₁ / 2 := by
  split_ifs <;> simp [orderTwoRootMinus_def, *]

@[simp, grind =]
theorem orderTwoRootMinus_im (p₁ p₂ : ℝ) : (orderTwoRootMinus p₁ p₂).im =
    if 0 ≤ p₁ ^ 2 - 4 * p₂ then 0 else -Real.sqrt (4 * p₂ - p₁ ^ 2) / 2 := by
  split_ifs <;> simp [orderTwoRootMinus_def, *]

/-- When `0 ≤ p₁ ^ 2 - 4 * p₂`, `orderTwoRootPlus p₁ p₂` is the real root
`horadamRootPlus (-p₁) (-p₂)` cast into `ℂ`. -/
theorem orderTwoRootPlus_eq_ofReal_horadamRootPlus {p₁ p₂ : ℝ} (hΔ : 0 ≤ p₁ ^ 2 - 4 * p₂) :
    orderTwoRootPlus p₁ p₂ = (horadamRootPlus (-p₁) (-p₂) : ℂ) := by
  rw [orderTwoRootPlus_def, horadamRootPlus_def]; split_ifs; congr 1; ring_nf

/-- When `0 ≤ p₁ ^ 2 - 4 * p₂`, `orderTwoRootMinus p₁ p₂` is the real root
`horadamRootMinus (-p₁) (-p₂)` cast into `ℂ`. -/
theorem orderTwoRootMinus_eq_ofReal_horadamRootMinus {p₁ p₂ : ℝ} (hΔ : 0 ≤ p₁ ^ 2 - 4 * p₂) :
    orderTwoRootMinus p₁ p₂ = (horadamRootMinus (-p₁) (-p₂) : ℂ) := by
  rw [orderTwoRootMinus_def, horadamRootMinus_def]; split_ifs; congr 1; ring_nf

/-- When `p₁ ^ 2 - 4 * p₂ < 0`, `orderTwoRootPlus p₁ p₂` simplifies to its explicit Cartesian
pair. -/
theorem orderTwoRootPlus_of_neg {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ < 0) :
    orderTwoRootPlus p₁ p₂ = ⟨-p₁ / 2, Real.sqrt (4 * p₂ - p₁ ^ 2) / 2⟩ := by
  rw [orderTwoRootPlus_def]; split_ifs <;> [linarith; rfl]

/-- When `p₁ ^ 2 - 4 * p₂ < 0`, `orderTwoRootMinus p₁ p₂` simplifies to its explicit Cartesian
pair. -/
theorem orderTwoRootMinus_of_neg {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ < 0) :
    orderTwoRootMinus p₁ p₂ = ⟨-p₁ / 2, -Real.sqrt (4 * p₂ - p₁ ^ 2) / 2⟩ := by
  rw [orderTwoRootMinus_def]; split_ifs <;> [linarith; rfl]

/-- Vieta sum identity for `orderTwoRootPlus` and `orderTwoRootMinus`. -/
@[simp, grind =]
theorem orderTwoRootPlus_add_orderTwoRootMinus (p₁ p₂ : ℝ) :
    orderTwoRootPlus p₁ p₂ + orderTwoRootMinus p₁ p₂ = -(p₁ : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, orderTwoRootPlus_re, orderTwoRootMinus_re, Complex.neg_re,
      Complex.ofReal_re]
    split_ifs <;> ring
  · simp only [Complex.add_im, orderTwoRootPlus_im, orderTwoRootMinus_im, Complex.neg_im,
      Complex.ofReal_im, neg_zero]
    split_ifs <;> ring

/-- Vieta product identity for `orderTwoRootPlus` and `orderTwoRootMinus`. -/
@[simp, grind =]
theorem orderTwoRootPlus_mul_orderTwoRootMinus (p₁ p₂ : ℝ) :
    orderTwoRootPlus p₁ p₂ * orderTwoRootMinus p₁ p₂ = (p₂ : ℂ) := by
  by_cases hΔ : 0 ≤ p₁ ^ 2 - 4 * p₂
  · have hsq := Real.sq_sqrt hΔ
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, orderTwoRootPlus_re,
      orderTwoRootMinus_re, orderTwoRootPlus_im, orderTwoRootMinus_im, Complex.ofReal_re,
      Complex.ofReal_im] <;> split_ifs <;> nlinarith
  · have hsq := Real.sq_sqrt (show 0 ≤ 4 * p₂ - p₁ ^ 2 by linarith)
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, orderTwoRootPlus_re,
      orderTwoRootMinus_re, orderTwoRootPlus_im, orderTwoRootMinus_im, Complex.ofReal_re,
      Complex.ofReal_im] <;> split_ifs <;> nlinarith

/-- Complex factorization of the characteristic polynomial `z ^ 2 + p₁ * z + p₂`. -/
theorem quadratic_eq_mul_orderTwoRoot (p₁ p₂ : ℝ) (z : ℂ) :
    z ^ 2 + (p₁ : ℂ) * z + (p₂ : ℂ) =
      (z - orderTwoRootPlus p₁ p₂) * (z - orderTwoRootMinus p₁ p₂) := by
  calc z ^ 2 + (p₁ : ℂ) * z + (p₂ : ℂ)
      = z ^ 2 - (orderTwoRootPlus p₁ p₂ + orderTwoRootMinus p₁ p₂) * z +
          orderTwoRootPlus p₁ p₂ * orderTwoRootMinus p₁ p₂ := by
        rw [orderTwoRootPlus_add_orderTwoRootMinus, orderTwoRootPlus_mul_orderTwoRootMinus]; ring
    _ = (z - orderTwoRootPlus p₁ p₂) * (z - orderTwoRootMinus p₁ p₂) := by ring

/-- `orderTwoRootPlus p₁ p₂` satisfies `r ^ 2 + p₁ * r + p₂ = 0`. -/
theorem orderTwoRootPlus_sq_add (p₁ p₂ : ℝ) :
    orderTwoRootPlus p₁ p₂ ^ 2 + (p₁ : ℂ) * orderTwoRootPlus p₁ p₂ + (p₂ : ℂ) = 0 := by
  rw [quadratic_eq_mul_orderTwoRoot, sub_self, zero_mul]

/-- `orderTwoRootMinus p₁ p₂` satisfies `r ^ 2 + p₁ * r + p₂ = 0`. -/
theorem orderTwoRootMinus_sq_add (p₁ p₂ : ℝ) :
    orderTwoRootMinus p₁ p₂ ^ 2 + (p₁ : ℂ) * orderTwoRootMinus p₁ p₂ + (p₂ : ℂ) = 0 := by
  rw [quadratic_eq_mul_orderTwoRoot, sub_self, mul_zero]

/-- Whenever `p₁ ^ 2 - 4 * p₂ ≠ 0`, the two characteristic roots are distinct. -/
theorem orderTwoRootPlus_ne_orderTwoRootMinus {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ ≠ 0) :
    orderTwoRootPlus p₁ p₂ ≠ orderTwoRootMinus p₁ p₂ := by
  intro heq
  rcases lt_trichotomy (p₁ ^ 2 - 4 * p₂) 0 with hlt | heq0 | hgt
  · have him := congrArg Complex.im heq
    rw [orderTwoRootPlus_im, orderTwoRootMinus_im] at him
    split_ifs at him with h <;> [linarith; skip]
    linarith [Real.sqrt_pos.mpr (show 0 < 4 * p₂ - p₁ ^ 2 by linarith)]
  · exact hΔ heq0
  · have hre := congrArg Complex.re heq
    rw [orderTwoRootPlus_re, orderTwoRootMinus_re] at hre
    split_ifs at hre with h <;> [skip; linarith]
    linarith [Real.sqrt_pos.mpr hgt]

private lemma norm_eq_sqrt_p2_of_im_sq {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ < 0)
    {z : ℂ} (hre : z.re = -p₁ / 2)
    (him : z.im = Real.sqrt (4 * p₂ - p₁ ^ 2) / 2 ∨
      z.im = -Real.sqrt (4 * p₂ - p₁ ^ 2) / 2) : ‖z‖ = Real.sqrt p₂ := by
  have hsq : Real.sqrt (4 * p₂ - p₁ ^ 2) ^ 2 = 4 * p₂ - p₁ ^ 2 := Real.sq_sqrt (by linarith)
  have hnormSq : z.re ^ 2 + z.im ^ 2 = p₂ := by
    rw [hre]; rcases him with h | h <;> rw [h] <;> nlinarith
  rw [Complex.norm_eq_sqrt_sq_add_sq, hnormSq]

/-- In the elliptic regime `p₁ ^ 2 - 4 * p₂ < 0`, `‖orderTwoRootPlus p₁ p₂‖ = √p₂`. -/
theorem norm_orderTwoRootPlus_of_neg {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ < 0) :
    ‖orderTwoRootPlus p₁ p₂‖ = Real.sqrt p₂ :=
  norm_eq_sqrt_p2_of_im_sq hΔ (by rw [orderTwoRootPlus_re]; split_ifs <;> [linarith; rfl])
    (Or.inl (by rw [orderTwoRootPlus_im]; split_ifs <;> [linarith; rfl]))

/-- In the elliptic regime `p₁ ^ 2 - 4 * p₂ < 0`, `‖orderTwoRootMinus p₁ p₂‖ = √p₂`. -/
theorem norm_orderTwoRootMinus_of_neg {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ < 0) :
    ‖orderTwoRootMinus p₁ p₂‖ = Real.sqrt p₂ :=
  norm_eq_sqrt_p2_of_im_sq hΔ (by rw [orderTwoRootMinus_re]; split_ifs <;> [linarith; rfl])
    (Or.inr (by rw [orderTwoRootMinus_im]; split_ifs <;> [linarith; rfl]))

end ComplexRoots

/-! ### Elaydi's asymptotic stability theorem and the Schur--Cohn criterion -/

section Stability

/-- Equivalence between solving `orderTwo (-p₁) p₂` and the standard difference equation
`y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0`. -/
theorem isSolution_orderTwo_neg_iff (p₁ p₂ : ℝ) (y : ℕ → ℝ) :
    (orderTwo (-p₁) p₂).IsSolution y ↔ ∀ j, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0 := by
  rw [isSolution_orderTwo_iff]
  refine forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma isSolution_orderTwo_add_of_tail {p₁ p₂ : ℝ} {y : ℕ → ℝ} {j₀ : ℕ}
    (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) :
    (orderTwo (-p₁) p₂).IsSolution (fun k ↦ y (k + j₀)) :=
  (isSolution_orderTwo_neg_iff p₁ p₂ _).mpr fun k ↦ by
    simpa only [Nat.add_right_comm] using hy (k + j₀) (Nat.le_add_left j₀ k)

private lemma eq_horadam_add_of_tail {p₁ p₂ : ℝ} {y : ℕ → ℝ} {j₀ : ℕ}
    (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) (k : ℕ) :
    y (k + j₀) = horadam (y j₀) (y (j₀ + 1)) (-p₁) (-p₂) k := by
  have hsol : (orderTwo (-p₁) (-(-p₂))).IsSolution (fun m ↦ y (m + j₀)) := by
    simpa only [neg_neg] using isSolution_orderTwo_add_of_tail hy
  simpa only [Nat.zero_add, Nat.add_comm 1 j₀] using (horadam_eq_of_isSolution hsol k).symm

private lemma eventually_add_atTop_iff_nat {P : ℕ → Prop} (k : ℕ) :
    (∀ᶠ n in atTop, P (n + k)) ↔ ∀ᶠ n in atTop, P n := by
  change (∀ᶠ n in map (fun n ↦ n + k) atTop, P n) ↔ _
  rw [map_add_atTop_eq_nat]

private lemma frequently_add_atTop_iff_nat {P : ℕ → Prop} (k : ℕ) :
    (∃ᶠ n in atTop, P (n + k)) ↔ ∃ᶠ n in atTop, P n := by
  change (∃ᶠ n in map (fun n ↦ n + k) atTop, P n) ↔ _
  rw [map_add_atTop_eq_nat]

/-- **Elaydi's asymptotic stability theorem (global `IsSolution` form).** If both complex
characteristic roots of `r ^ 2 + p₁ * r + p₂ = 0` lie strictly inside the unit disc, then every
solution of `orderTwo (-p₁) p₂` converges to `0`. -/
theorem tendsto_zero_of_isSolution_orderTwo_of_norm_lt_one {p₁ p₂ : ℝ}
    (h₁ : ‖orderTwoRootPlus p₁ p₂‖ < 1) (h₂ : ‖orderTwoRootMinus p₁ p₂‖ < 1)
    {y : ℕ → ℝ} (hy : (orderTwo (-p₁) p₂).IsSolution y) :
    Tendsto y atTop (nhds 0) := by
  have hy_eq : ∀ n, y n = horadam (y 0) (y 1) (-p₁) (-p₂) n := by
    intro n
    have hsol : (orderTwo (-p₁) (-(-p₂))).IsSolution y := by simpa only [neg_neg] using hy
    exact (horadam_eq_of_isSolution hsol n).symm
  by_cases hΔ : p₁ ^ 2 - 4 * p₂ = 0
  · set r : ℝ := -p₁ / 2
    have hre : orderTwoRootPlus p₁ p₂ = (r : ℂ) := by
      rw [orderTwoRootPlus_def]; split_ifs <;> [rw [hΔ, Real.sqrt_zero, add_zero]; linarith]
    have hr_norm : |r| < 1 := by simpa only [hre, Complex.norm_real, Real.norm_eq_abs] using h₁
    have hpar : (fun n : ℕ ↦ horadam (y 0) (y 1) (-p₁) (-p₂) (n + 1)) =
        fun n : ℕ ↦ y 0 * r ^ (n + 1) + (y 1 - r * y 0) * ((n : ℝ) * r ^ n + r ^ n) := by
      ext n
      rw [show -p₁ = 2 * r by ring, show -p₂ = -(r ^ 2) by simp only [r]; linarith,
        horadam_parabolic_succ]
      ring
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_norm
    have hshift : Tendsto (fun n ↦ horadam (y 0) (y 1) (-p₁) (-p₂) (n + 1)) atTop (nhds 0) := by
      rw [hpar]
      simpa only [mul_zero, add_zero] using (((tendsto_add_atTop_iff_nat 1).mpr hpow).const_mul
        (y 0)).add (((tendsto_self_mul_const_pow_of_abs_lt_one hr_norm).add hpow).const_mul
          (y 1 - r * y 0))
    exact ((tendsto_add_atTop_iff_nat 1).mp hshift).congr fun n ↦ (hy_eq n).symm
  · set r₁ := orderTwoRootPlus p₁ p₂; set r₂ := orderTwoRootMinus p₁ p₂
    have hne : r₁ ≠ r₂ := orderTwoRootPlus_ne_orderTwoRootMinus hΔ
    have hbinet : ∀ n : ℕ, (y n : ℂ) = (((y 1 : ℂ) - (y 0 : ℂ) * r₂) * r₁ ^ n -
        ((y 1 : ℂ) - (y 0 : ℂ) * r₁) * r₂ ^ n) / (r₁ - r₂) := fun n ↦ by
      rw [hy_eq n]
      have hmap := horadam_map (algebraMap ℝ ℂ) (y 0) (y 1) (-p₁) (-p₂) n
      simp only [Complex.coe_algebraMap, Complex.ofReal_neg] at hmap
      rw [hmap, ← orderTwoRootPlus_add_orderTwoRootMinus p₁ p₂,
        ← orderTwoRootPlus_mul_orderTwoRootMinus p₁ p₂]
      exact horadam_eq_div_of_ne (y 0 : ℂ) (y 1 : ℂ) hne n
    have ht1 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h₁
    have ht2 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h₂
    have htℂ : Tendsto (fun n : ℕ ↦ (y n : ℂ)) atTop (nhds 0) := by
      have hnum := ((ht1.const_mul ((y 1 : ℂ) - (y 0 : ℂ) * r₂)).sub
        (ht2.const_mul ((y 1 : ℂ) - (y 0 : ℂ) * r₁))).div_const (r₁ - r₂)
      simp only [mul_zero, sub_zero, zero_div] at hnum
      exact hnum.congr fun n ↦ (hbinet n).symm
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp htℂ

/-- **Elaydi's asymptotic stability theorem (tail recurrence form).** If both complex
characteristic roots of `r ^ 2 + p₁ * r + p₂ = 0` satisfy `‖r‖ < 1`, then every tail solution
satisfying `y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0` for `j ≥ j₀` converges to `0`. -/
theorem tendsto_zero_of_tail_orderTwo_of_norm_lt_one {p₁ p₂ : ℝ}
    (h₁ : ‖orderTwoRootPlus p₁ p₂‖ < 1) (h₂ : ‖orderTwoRootMinus p₁ p₂‖ < 1)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) :
    Tendsto y atTop (nhds 0) :=
  (tendsto_add_atTop_iff_nat j₀).mp <|
    tendsto_zero_of_isSolution_orderTwo_of_norm_lt_one h₁ h₂ (isSolution_orderTwo_add_of_tail hy)

private lemma pow_add_two_eq_of_quad {p₁ p₂ : ℝ} {r : ℂ}
    (hr : r ^ 2 + (p₁ : ℂ) * r + (p₂ : ℂ) = 0) (j : ℕ) :
    r ^ (j + 2) + (p₁ : ℂ) * r ^ (j + 1) + (p₂ : ℂ) * r ^ j = 0 := by
  calc r ^ (j + 2) + (p₁ : ℂ) * r ^ (j + 1) + (p₂ : ℂ) * r ^ j
      = r ^ j * (r ^ 2 + (p₁ : ℂ) * r + (p₂ : ℂ)) := by ring
    _ = 0 := by rw [hr, mul_zero]

private lemma isSolution_orderTwo_re_pow {p₁ p₂ : ℝ} {r : ℂ}
    (hr : r ^ 2 + (p₁ : ℂ) * r + (p₂ : ℂ) = 0) :
    (orderTwo (-p₁) p₂).IsSolution (fun j ↦ (r ^ j).re) :=
  (isSolution_orderTwo_neg_iff p₁ p₂ _).mpr fun j ↦ by
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] using congrArg Complex.re (pow_add_two_eq_of_quad hr j)

private lemma isSolution_orderTwo_im_pow {p₁ p₂ : ℝ} {r : ℂ}
    (hr : r ^ 2 + (p₁ : ℂ) * r + (p₂ : ℂ) = 0) :
    (orderTwo (-p₁) p₂).IsSolution (fun j ↦ (r ^ j).im) :=
  (isSolution_orderTwo_neg_iff p₁ p₂ _).mpr fun j ↦ by
    simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] using congrArg Complex.im (pow_add_two_eq_of_quad hr j)

private lemma norm_lt_one_of_forall_isSolution_tendsto_zero {p₁ p₂ : ℝ}
    (hall : ∀ y : ℕ → ℝ, (orderTwo (-p₁) p₂).IsSolution y → Tendsto y atTop (nhds 0))
    {r : ℂ} (hr : r ^ 2 + (p₁ : ℂ) * r + (p₂ : ℂ) = 0) : ‖r‖ < 1 := by
  have hre : Tendsto (fun j ↦ ((r ^ j).re : ℂ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).comp
        (hall _ (isSolution_orderTwo_re_pow hr))
  have him : Tendsto (fun j ↦ ((r ^ j).im : ℂ) * Complex.I) atTop (nhds 0) := by
    have him0 : Tendsto (fun j ↦ ((r ^ j).im : ℂ)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).comp
          (hall _ (isSolution_orderTwo_im_pow hr))
    simpa only [zero_mul] using him0.mul_const Complex.I
  have hpow : Tendsto (fun j : ℕ ↦ r ^ j) atTop (nhds 0) := by
    simpa only [add_zero] using (hre.add him).congr fun j ↦ Complex.re_add_im (r ^ j)
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hpow

/-- **Elaydi's asymptotic stability characterization.** Every real solution of
`orderTwo (-p₁) p₂` converges to `0` if and only if both complex characteristic roots satisfy
`‖r‖ < 1`. -/
theorem forall_isSolution_orderTwo_neg_tendsto_zero_iff (p₁ p₂ : ℝ) :
    (∀ y : ℕ → ℝ, (orderTwo (-p₁) p₂).IsSolution y → Tendsto y atTop (nhds 0)) ↔
      ‖orderTwoRootPlus p₁ p₂‖ < 1 ∧ ‖orderTwoRootMinus p₁ p₂‖ < 1 :=
  ⟨fun hall ↦ ⟨norm_lt_one_of_forall_isSolution_tendsto_zero hall (orderTwoRootPlus_sq_add p₁ p₂),
      norm_lt_one_of_forall_isSolution_tendsto_zero hall (orderTwoRootMinus_sq_add p₁ p₂)⟩,
    fun ⟨h₁, h₂⟩ _ hy ↦ tendsto_zero_of_isSolution_orderTwo_of_norm_lt_one h₁ h₂ hy⟩

/-- **Schur--Cohn (Jury) criterion for quadratic polynomials.** Both complex roots of
`r ^ 2 + p₁ * r + p₂ = 0` satisfy `‖r‖ < 1` if and only if `|p₂| < 1` and `|p₁| < 1 + p₂`. -/
theorem norm_orderTwoRoots_lt_one_iff_schurCohn (p₁ p₂ : ℝ) :
    ‖orderTwoRootPlus p₁ p₂‖ < 1 ∧ ‖orderTwoRootMinus p₁ p₂‖ < 1 ↔
      |p₂| < 1 ∧ |p₁| < 1 + p₂ := by
  by_cases hΔ : 0 ≤ p₁ ^ 2 - 4 * p₂
  · set r₁ : ℝ := (-p₁ + Real.sqrt (p₁ ^ 2 - 4 * p₂)) / 2
    set r₂ : ℝ := (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₂)) / 2
    have hnorm₁ : ‖orderTwoRootPlus p₁ p₂‖ = |r₁| := by
      rw [orderTwoRootPlus_def]; split_ifs; rw [Complex.norm_real, Real.norm_eq_abs]
    have hnorm₂ : ‖orderTwoRootMinus p₁ p₂‖ = |r₂| := by
      rw [orderTwoRootMinus_def]; split_ifs; rw [Complex.norm_real, Real.norm_eq_abs]
    have hsum : r₁ + r₂ = -p₁ := by simp only [r₁, r₂]; ring
    have hsq : Real.sqrt (p₁ ^ 2 - 4 * p₂) ^ 2 = p₁ ^ 2 - 4 * p₂ := Real.sq_sqrt hΔ
    have hprod : r₁ * r₂ = p₂ := by simp only [r₁, r₂]; nlinarith
    have hle : r₂ ≤ r₁ := by
      have := Real.sqrt_nonneg (p₁ ^ 2 - 4 * p₂)
      simp only [r₁, r₂]; linarith
    rw [hnorm₁, hnorm₂]
    constructor
    · rintro ⟨h1, h2⟩
      rcases abs_lt.mp h1 with ⟨_, _⟩; rcases abs_lt.mp h2 with ⟨_, _⟩
      have hpos1 : 0 < (1 - r₁) * (1 - r₂) := mul_pos (by linarith) (by linarith)
      have hpos2 : 0 < (1 + r₁) * (1 + r₂) := mul_pos (by linarith) (by linarith)
      refine ⟨?_, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
      rw [← hprod, abs_mul]; nlinarith [abs_nonneg r₁, abs_nonneg r₂]
    · rintro ⟨hp₂, hp₁⟩
      rcases abs_lt.mp hp₂ with ⟨_, _⟩; rcases abs_lt.mp hp₁ with ⟨_, _⟩
      have h1 : r₁ < 1 := by
        by_contra hge
        push Not at hge
        have hr₂lt : r₂ < 1 := by linarith
        nlinarith
      have h2 : -1 < r₂ := by
        by_contra hle'
        push Not at hle'
        have hr₁gt : -1 < r₁ := by linarith
        nlinarith
      exact ⟨abs_lt.mpr ⟨by linarith, h1⟩, abs_lt.mpr ⟨h2, by linarith⟩⟩
  · have hlt : p₁ ^ 2 - 4 * p₂ < 0 := lt_of_not_ge hΔ
    have hp₂pos : 0 < p₂ := by nlinarith [sq_nonneg p₁]
    rw [norm_orderTwoRootPlus_of_neg hlt, norm_orderTwoRootMinus_of_neg hlt, and_self]
    constructor
    · intro hsqrt
      have hsq : Real.sqrt p₂ ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ hsqrt (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt hp₂pos.le, one_pow] at hsq
      have hp₁sq : p₁ ^ 2 < (1 + p₂) ^ 2 := by nlinarith [sq_nonneg (1 - p₂)]
      have h := sq_lt_sq.mp hp₁sq
      rw [abs_of_pos (show (0 : ℝ) < 1 + p₂ by linarith)] at h
      exact ⟨abs_lt.mpr ⟨by linarith, hsq⟩, h⟩
    · rintro ⟨hp₂, _⟩
      exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [(abs_lt.mp hp₂).2])

/-- **Schur--Cohn asymptotic stability characterization.** Every real solution of
`orderTwo (-p₁) p₂` converges to `0` if and only if `|p₂| < 1` and `|p₁| < 1 + p₂`. -/
theorem forall_isSolution_orderTwo_neg_tendsto_zero_iff_schurCohn (p₁ p₂ : ℝ) :
    (∀ y : ℕ → ℝ, (orderTwo (-p₁) p₂).IsSolution y → Tendsto y atTop (nhds 0)) ↔
      |p₂| < 1 ∧ |p₁| < 1 + p₂ :=
  (forall_isSolution_orderTwo_neg_tendsto_zero_iff p₁ p₂).trans
    (norm_orderTwoRoots_lt_one_iff_schurCohn p₁ p₂)

/-- **Schur--Cohn asymptotic stability for tail solutions.** If `|p₂| < 1` and `|p₁| < 1 + p₂`,
then every tail solution satisfying `y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0` for `j ≥ j₀`
converges to `0`. -/
theorem tendsto_zero_of_tail_orderTwo_of_schurCohn {p₁ p₂ : ℝ}
    (hp₂ : |p₂| < 1) (hp₁ : |p₁| < 1 + p₂) {y : ℕ → ℝ} {j₀ : ℕ}
    (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) :
    Tendsto y atTop (nhds 0) := by
  have hroots := (norm_orderTwoRoots_lt_one_iff_schurCohn p₁ p₂).mpr ⟨hp₂, hp₁⟩
  exact tendsto_zero_of_tail_orderTwo_of_norm_lt_one hroots.1 hroots.2 hy

end Stability

/-! ### Qualitative regime classification for real tail solutions -/

section QualitativeRegimes

private lemma tail_hyperbolic_formula {p₁ p₂ : ℝ} (hΔ : 0 < p₁ ^ 2 - 4 * p₂)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) (k : ℕ) :
    y (k + j₀) =
      ((y (j₀ + 1) - horadamRootMinus (-p₁) (-p₂) * y j₀) /
          (horadamRootPlus (-p₁) (-p₂) - horadamRootMinus (-p₁) (-p₂))) *
        horadamRootPlus (-p₁) (-p₂) ^ k -
      ((y (j₀ + 1) - horadamRootPlus (-p₁) (-p₂) * y j₀) /
          (horadamRootPlus (-p₁) (-p₂) - horadamRootMinus (-p₁) (-p₂))) *
        horadamRootMinus (-p₁) (-p₂) ^ k := by
  have hΔ' : 0 < (-p₁) ^ 2 + 4 * (-p₂) := by linarith
  rw [eq_horadam_add_of_tail hy k, horadam_real_hyperbolic (y j₀) (y (j₀ + 1)) hΔ' k]
  ring

private lemma horadamRootMinus_lt_horadamRootPlus_neg {p₁ p₂ : ℝ} (hΔ : 0 < p₁ ^ 2 - 4 * p₂) :
    horadamRootMinus (-p₁) (-p₂) < horadamRootPlus (-p₁) (-p₂) := by
  have hΔ' : 0 < (-p₁) ^ 2 + 4 * (-p₂) := by linarith
  have hsub := horadamRootPlus_sub_horadamRootMinus (-p₁) (-p₂)
  have hs : 0 < Real.sqrt ((-p₁) ^ 2 + 4 * (-p₂)) := Real.sqrt_pos.mpr hΔ'
  linarith

private lemma tail_hyperbolic_factor {p₁ p₂ : ℝ} (hΔ : 0 < p₁ ^ 2 - 4 * p₂)
    (hr₁ : 0 < horadamRootPlus (-p₁) (-p₂))
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) (k : ℕ) :
    y (k + j₀) = horadamRootPlus (-p₁) (-p₂) ^ k *
      (((y (j₀ + 1) - horadamRootMinus (-p₁) (-p₂) * y j₀) /
          (horadamRootPlus (-p₁) (-p₂) - horadamRootMinus (-p₁) (-p₂))) -
        ((y (j₀ + 1) - horadamRootPlus (-p₁) (-p₂) * y j₀) /
          (horadamRootPlus (-p₁) (-p₂) - horadamRootMinus (-p₁) (-p₂))) *
          (horadamRootMinus (-p₁) (-p₂) / horadamRootPlus (-p₁) (-p₂)) ^ k) := by
  rw [tail_hyperbolic_formula hΔ hy k, div_pow]
  field_simp [(pow_pos hr₁ k).ne']

private lemma tendsto_ratio_pow_zero {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hlt : r₂ < r₁) :
    Tendsto (fun k : ℕ ↦ (r₂ / r₁) ^ k) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr₂.le (hr₂.trans hlt).le)
    ((div_lt_one (hr₂.trans hlt)).mpr hlt)

/-- **Hyperbolic contractive regime.** When `0 < p₁ ^ 2 - 4 * p₂` and the real characteristic
roots satisfy `0 < r₂ < r₁ < 1`, every tail solution converges to `0` and has eventual constant
weak sign (`0 ≤ y j` eventually or `y j ≤ 0` eventually). -/
theorem tendsto_zero_and_sign_of_tail_orderTwo_hyperbolic {p₁ p₂ : ℝ}
    (hΔ : 0 < p₁ ^ 2 - 4 * p₂)
    (hr₂ : 0 < horadamRootMinus (-p₁) (-p₂))
    (hr₁ : horadamRootPlus (-p₁) (-p₂) < 1)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) :
    Tendsto y atTop (nhds 0) ∧
      ((∀ᶠ j in atTop, 0 ≤ y j) ∨ (∀ᶠ j in atTop, y j ≤ 0)) := by
  set r₁ := horadamRootPlus (-p₁) (-p₂)
  set r₂ := horadamRootMinus (-p₁) (-p₂)
  have hlt : r₂ < r₁ := horadamRootMinus_lt_horadamRootPlus_neg hΔ
  have hr₁_pos : 0 < r₁ := hr₂.trans hlt
  have hlim : Tendsto y atTop (nhds 0) := by
    refine tendsto_zero_of_tail_orderTwo_of_norm_lt_one ?_ ?_ hy
    · rw [orderTwoRootPlus_eq_ofReal_horadamRootPlus hΔ.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr₁_pos]; exact hr₁
    · rw [orderTwoRootMinus_eq_ofReal_horadamRootMinus hΔ.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr₂]; exact hlt.trans hr₁
  refine ⟨hlim, ?_⟩
  set c₁ : ℝ := (y (j₀ + 1) - r₂ * y j₀) / (r₁ - r₂)
  set c₂ : ℝ := (y (j₀ + 1) - r₁ * y j₀) / (r₁ - r₂)
  have hy_eq : ∀ k, y (k + j₀) = c₁ * r₁ ^ k - c₂ * r₂ ^ k := tail_hyperbolic_formula hΔ hy
  have hfactor : ∀ k, y (k + j₀) = r₁ ^ k * (c₁ - c₂ * (r₂ / r₁) ^ k) :=
    tail_hyperbolic_factor hΔ hr₁_pos hy
  have hratio : Tendsto (fun k : ℕ ↦ c₁ - c₂ * (r₂ / r₁) ^ k) atTop (nhds c₁) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_ratio_pow_zero hr₂ hlt).const_mul c₂)
  rcases lt_trichotomy c₁ 0 with hc₁ | hc₁ | hc₁
  · refine Or.inr ?_; rw [← eventually_add_atTop_iff_nat j₀]
    exact (hratio.eventually (gt_mem_nhds hc₁)).mono fun k hk ↦ by
      rw [hfactor k]; exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr₁_pos.le k) hk.le
  · rcases le_or_gt 0 (-c₂) with hc₂ | hc₂
    · refine Or.inl ?_; rw [← eventually_add_atTop_iff_nat j₀]
      exact Eventually.of_forall fun k ↦ by
        rw [hy_eq k, hc₁, zero_mul, zero_sub, ← neg_mul]; exact mul_nonneg hc₂ (pow_nonneg hr₂.le k)
    · refine Or.inr ?_; rw [← eventually_add_atTop_iff_nat j₀]
      exact Eventually.of_forall fun k ↦ by
        rw [hy_eq k, hc₁, zero_mul, zero_sub, ← neg_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hc₂.le (pow_nonneg hr₂.le k)
  · refine Or.inl ?_; rw [← eventually_add_atTop_iff_nat j₀]
    exact (hratio.eventually (lt_mem_nhds hc₁)).mono fun k hk ↦ by
      rw [hfactor k]; exact mul_nonneg (pow_nonneg hr₁_pos.le k) hk.le

/-- **Hyperbolic divergent regime.** When `0 < p₁ ^ 2 - 4 * p₂`, `0 < r₂ < r₁`, `1 < r₁`, and
the dominant coefficient `y (j₀ + 1) - r₂ * y j₀` is nonzero, `|y j| → +∞` and `y` eventually has
strict constant sign (`0 < y j` eventually or `y j < 0` eventually). -/
theorem tendsto_abs_atTop_and_sign_of_tail_orderTwo_hyperbolic {p₁ p₂ : ℝ}
    (hΔ : 0 < p₁ ^ 2 - 4 * p₂)
    (hr₁ : 1 < horadamRootPlus (-p₁) (-p₂))
    (hr₂ : 0 < horadamRootMinus (-p₁) (-p₂))
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0)
    (hne : y (j₀ + 1) - horadamRootMinus (-p₁) (-p₂) * y j₀ ≠ 0) :
    Tendsto (fun j ↦ |y j|) atTop atTop ∧
      ((∀ᶠ j in atTop, 0 < y j) ∨ (∀ᶠ j in atTop, y j < 0)) := by
  set r₁ := horadamRootPlus (-p₁) (-p₂)
  set r₂ := horadamRootMinus (-p₁) (-p₂)
  have hlt : r₂ < r₁ := horadamRootMinus_lt_horadamRootPlus_neg hΔ
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁
  set c₁ : ℝ := (y (j₀ + 1) - r₂ * y j₀) / (r₁ - r₂)
  set c₂ : ℝ := (y (j₀ + 1) - r₁ * y j₀) / (r₁ - r₂)
  have hc₁_ne : c₁ ≠ 0 := div_ne_zero hne (sub_ne_zero.mpr hlt.ne')
  have hfactor : ∀ k, y (k + j₀) = r₁ ^ k * (c₁ - c₂ * (r₂ / r₁) ^ k) :=
    tail_hyperbolic_factor hΔ hr₁_pos hy
  have hratio : Tendsto (fun k : ℕ ↦ c₁ - c₂ * (r₂ / r₁) ^ k) atTop (nhds c₁) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_ratio_pow_zero hr₂ hlt).const_mul c₂)
  have hpow_top : Tendsto (fun k : ℕ ↦ (|c₁| / 2) * r₁ ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr₁).const_mul_atTop (half_pos (abs_pos.mpr hc₁_ne))
  have hnorm_ge : ∀ᶠ k in atTop, |c₁| / 2 ≤ |c₁ - c₂ * (r₂ / r₁) ^ k| := by
    have hdiff : Tendsto (fun k : ℕ ↦ |(c₁ - c₂ * (r₂ / r₁) ^ k) - c₁|) atTop (nhds 0) := by
      simpa only [sub_self, abs_zero] using (hratio.sub_const c₁).abs
    refine (hdiff.eventually (gt_mem_nhds (half_pos (abs_pos.mpr hc₁_ne)))).mono fun k hk ↦ ?_
    have htri := abs_sub_abs_le_abs_sub c₁ (c₁ - c₂ * (r₂ / r₁) ^ k)
    have hcomm := abs_sub_comm c₁ (c₁ - c₂ * (r₂ / r₁) ^ k)
    linarith
  have hge_ev : ∀ᶠ k in atTop, (|c₁| / 2) * r₁ ^ k ≤ |y (k + j₀)| := hnorm_ge.mono fun k hk ↦ by
    rw [hfactor k, abs_mul, abs_of_pos (pow_pos hr₁_pos k)]; nlinarith [pow_pos hr₁_pos k]
  refine ⟨(tendsto_add_atTop_iff_nat j₀).mp (tendsto_atTop_mono' atTop hge_ev hpow_top), ?_⟩
  rcases lt_or_gt_of_ne hc₁_ne with hc₁ | hc₁
  · refine Or.inr ?_; rw [← eventually_add_atTop_iff_nat j₀]
    exact (hratio.eventually (gt_mem_nhds hc₁)).mono fun k hk ↦ by
      rw [hfactor k]; exact mul_neg_of_pos_of_neg (pow_pos hr₁_pos k) hk
  · refine Or.inl ?_; rw [← eventually_add_atTop_iff_nat j₀]
    exact (hratio.eventually (lt_mem_nhds hc₁)).mono fun k hk ↦ by
      rw [hfactor k]; exact mul_pos (pow_pos hr₁_pos k) hk

private lemma tail_parabolic_formula {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ = 0)
    (hr : -p₁ / 2 ≠ 0) {y : ℕ → ℝ} {j₀ : ℕ}
    (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) (k : ℕ) :
    y (k + j₀) = (-p₁ / 2) ^ k * (y j₀ + (k : ℝ) * (y (j₀ + 1) / (-p₁ / 2) - y j₀)) := by
  have h := horadam_parabolic_eq (y j₀) (y (j₀ + 1)) hr k
  rw [show 2 * (-p₁ / 2) = -p₁ by ring, show -((-p₁ / 2) ^ 2) = -p₂ by linarith] at h
  rw [eq_horadam_add_of_tail hy k]; exact h

private lemma tendsto_abs_atTop_and_sign_parabolic_of_ne {r a d : ℝ} (hr1 : 1 < r)
    (hd : d ≠ 0) {f : ℕ → ℝ} (hf : ∀ k, f k = r ^ k * (a + (k : ℝ) * d)) :
    Tendsto (fun k ↦ |f k|) atTop atTop ∧
      ((∀ᶠ k in atTop, 0 < f k) ∨ (∀ᶠ k in atTop, f k < 0)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hpow : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr1
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · have hbot := (tendsto_const_nhds (x := a)).add_atBot
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hd_neg)
    have hev : ∀ᶠ k : ℕ in atTop, a + (k : ℝ) * d ≤ -1 := hbot.eventually (eventually_le_atBot (-1))
    have hge : ∀ᶠ k : ℕ in atTop, r ^ k ≤ |f k| := hev.mono fun k hk ↦ by
      rw [hf k, abs_mul, abs_of_pos (pow_pos hr0 k), abs_of_neg (by linarith)]
      nlinarith [pow_pos hr0 k]
    refine ⟨tendsto_atTop_mono' atTop hge hpow, Or.inr (hev.mono fun k hk ↦ ?_)⟩
    rw [hf k]; exact mul_neg_of_pos_of_neg (pow_pos hr0 k) (by linarith)
  · have htop := (tendsto_const_nhds (x := a)).add_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd_pos)
    have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ a + (k : ℝ) * d := htop.eventually (eventually_ge_atTop 1)
    have hge : ∀ᶠ k : ℕ in atTop, r ^ k ≤ |f k| := hev.mono fun k hk ↦ by
      rw [hf k, abs_mul, abs_of_pos (pow_pos hr0 k), abs_of_pos (by linarith)]
      nlinarith [pow_pos hr0 k]
    refine ⟨tendsto_atTop_mono' atTop hge hpow, Or.inl (hev.mono fun k hk ↦ ?_)⟩
    rw [hf k]; exact mul_pos (pow_pos hr0 k) (by linarith)

/-- **Parabolic contractive regime.** When `p₁ ^ 2 - 4 * p₂ = 0` and the repeated root
`r = -p₁ / 2` satisfies `0 < r < 1`, every tail solution converges to `0` and has eventual
constant weak sign (`0 ≤ y j` eventually or `y j ≤ 0` eventually). -/
theorem tendsto_zero_and_sign_of_tail_orderTwo_parabolic {p₁ p₂ : ℝ}
    (hΔ : p₁ ^ 2 - 4 * p₂ = 0) (hr0 : 0 < -p₁ / 2) (hr1 : -p₁ / 2 < 1)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) :
    Tendsto y atTop (nhds 0) ∧
      ((∀ᶠ j in atTop, 0 ≤ y j) ∨ (∀ᶠ j in atTop, y j ≤ 0)) := by
  set r : ℝ := -p₁ / 2
  have hlim : Tendsto y atTop (nhds 0) := by
    refine tendsto_zero_of_tail_orderTwo_of_norm_lt_one ?_ ?_ hy
    · have heq : orderTwoRootPlus p₁ p₂ = (r : ℂ) := by
        rw [orderTwoRootPlus_def]; split_ifs <;> [rw [hΔ, Real.sqrt_zero, add_zero]; linarith]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    · have heq : orderTwoRootMinus p₁ p₂ = (r : ℂ) := by
        rw [orderTwoRootMinus_def]; split_ifs <;> [rw [hΔ, Real.sqrt_zero, sub_zero]; linarith]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  refine ⟨hlim, ?_⟩
  set d : ℝ := y (j₀ + 1) / r - y j₀
  have hpar : ∀ k, y (k + j₀) = r ^ k * (y j₀ + (k : ℝ) * d) :=
    tail_parabolic_formula hΔ hr0.ne' hy
  rcases lt_trichotomy d 0 with hd | hd | hd
  · refine Or.inr ?_; rw [← eventually_add_atTop_iff_nat j₀]
    have hbot : Tendsto (fun k : ℕ ↦ y j₀ + (k : ℝ) * d) atTop atBot :=
      tendsto_const_nhds.add_atBot (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hd)
    exact (hbot.eventually (eventually_le_atBot 0)).mono fun k hk ↦ by
      rw [hpar k]; exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0.le k) hk
  · rcases le_or_gt 0 (y j₀) with ha | ha
    · refine Or.inl ?_; rw [← eventually_add_atTop_iff_nat j₀]
      exact Eventually.of_forall fun k ↦ by
        rw [hpar k, hd, mul_zero, add_zero]; exact mul_nonneg (pow_nonneg hr0.le k) ha
    · refine Or.inr ?_; rw [← eventually_add_atTop_iff_nat j₀]
      exact Eventually.of_forall fun k ↦ by
        rw [hpar k, hd, mul_zero, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0.le k) ha.le
  · refine Or.inl ?_; rw [← eventually_add_atTop_iff_nat j₀]
    have htop : Tendsto (fun k : ℕ ↦ y j₀ + (k : ℝ) * d) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
    exact (htop.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ by
      rw [hpar k]; exact mul_nonneg (pow_nonneg hr0.le k) hk

/-- **Parabolic divergent regime.** When `p₁ ^ 2 - 4 * p₂ = 0`, `1 < -p₁ / 2`, and the tail
solution does not vanish identically on `(y j₀, y (j₀ + 1))`, `|y j| → +∞` and `y` eventually
has strict constant sign (`0 < y j` eventually or `y j < 0` eventually). -/
theorem tendsto_abs_atTop_and_sign_of_tail_orderTwo_parabolic {p₁ p₂ : ℝ}
    (hΔ : p₁ ^ 2 - 4 * p₂ = 0) (hr1 : 1 < -p₁ / 2)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0)
    (hne : y j₀ ≠ 0 ∨ y (j₀ + 1) ≠ 0) :
    Tendsto (fun j ↦ |y j|) atTop atTop ∧
      ((∀ᶠ j in atTop, 0 < y j) ∨ (∀ᶠ j in atTop, y j < 0)) := by
  set r : ℝ := -p₁ / 2
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set d : ℝ := y (j₀ + 1) / r - y j₀
  have hpar : ∀ k, y (k + j₀) = r ^ k * (y j₀ + (k : ℝ) * d) :=
    tail_parabolic_formula hΔ hr0.ne' hy
  by_cases hd : d = 0
  · have ha_ne : y j₀ ≠ 0 := fun ha0 ↦ hne.elim (fun h ↦ h ha0) fun hb ↦ by
      have hdiv : y (j₀ + 1) / r = 0 := by linarith
      exact hb ((div_eq_zero_iff.mp hdiv).resolve_right hr0.ne')
    have habs_top : Tendsto (fun k : ℕ ↦ |y j₀| * r ^ k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr1).const_mul_atTop (abs_pos.mpr ha_ne)
    have hcongr : (fun k ↦ |y (k + j₀)|) = fun k ↦ |y j₀| * r ^ k := by
      ext k; rw [hpar k, hd, mul_zero, add_zero, abs_mul, abs_of_pos (pow_pos hr0 k), mul_comm]
    refine ⟨(tendsto_add_atTop_iff_nat j₀).mp (hcongr ▸ habs_top), ?_⟩
    rcases lt_or_gt_of_ne ha_ne with ha | ha
    · refine Or.inr ?_; rw [← eventually_add_atTop_iff_nat j₀]
      exact Eventually.of_forall fun k ↦ by
        rw [hpar k, hd, mul_zero, add_zero]; exact mul_neg_of_pos_of_neg (pow_pos hr0 k) ha
    · refine Or.inl ?_; rw [← eventually_add_atTop_iff_nat j₀]
      exact Eventually.of_forall fun k ↦ by
        rw [hpar k, hd, mul_zero, add_zero]; exact mul_pos (pow_pos hr0 k) ha
  · obtain ⟨htop, hsign⟩ := tendsto_abs_atTop_and_sign_parabolic_of_ne hr1 hd hpar
    refine ⟨(tendsto_add_atTop_iff_nat j₀).mp htop, ?_⟩
    rcases hsign with hpos | hneg
    · exact Or.inl ((eventually_add_atTop_iff_nat j₀).mp hpos)
    · exact Or.inr ((eventually_add_atTop_iff_nat j₀).mp hneg)

private lemma exists_nat_ge_mul_sub_add_mod {θ φ c : ℝ} (hθ0 : 0 < θ) (N : ℕ) :
    ∃ m ≥ N, ∃ k : ℕ, ∃ t : ℝ,
      |t| ≤ θ / 2 ∧ (m : ℝ) * θ - φ = t + (k : ℕ) * (2 * Real.pi) + c := by
  have hpi2 : 0 < 2 * Real.pi := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((N * θ + θ / 2 - φ - c) / (2 * Real.pi))
  have ha : N * θ + θ / 2 - φ < 2 * (k : ℝ) * Real.pi + c := by
    have := (div_lt_iff₀ hpi2).mp hk; linarith
  set x : ℝ := (2 * (k : ℝ) * Real.pi + c - θ / 2 + φ) / θ
  have hx_ge : (N : ℝ) ≤ x := (le_div_iff₀ hθ0).mpr (by linarith)
  set m : ℕ := Nat.floor x + 1
  have hm_cast : (m : ℝ) = (Nat.floor x : ℝ) + 1 := by simp [m]
  have hm_gt_x : x < (m : ℝ) := hm_cast ▸ Nat.lt_floor_add_one x
  have hm_ge : N ≤ m := by exact_mod_cast (hx_ge.trans_lt hm_gt_x).le
  have hm_le_x1 : (m : ℝ) - 1 ≤ x := by
    rw [hm_cast, add_sub_cancel_right]; exact Nat.floor_le ((Nat.cast_nonneg N).trans hx_ge)
  have hlow : 2 * (k : ℝ) * Real.pi + c - θ / 2 < (m : ℝ) * θ - φ := by
    linarith [(div_lt_iff₀ hθ0).mp hm_gt_x]
  have hhigh : (m : ℝ) * θ - φ ≤ 2 * (k : ℝ) * Real.pi + c + θ / 2 := by
    linarith [(le_div_iff₀ hθ0).mp hm_le_x1]
  set t : ℝ := (m : ℝ) * θ - φ - (2 * (k : ℝ) * Real.pi + c)
  exact ⟨m, hm_ge, k, t, abs_le.mpr ⟨by linarith, by linarith⟩, by simp only [t]; ring⟩

private lemma cos_nat_mul_sub_frequently_bounds {θ φ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (N : ℕ) :
    (∃ m ≥ N, Real.cos (θ / 2) ≤ Real.cos (m * θ - φ)) ∧
      (∃ m ≥ N, Real.cos (m * θ - φ) ≤ -Real.cos (θ / 2)) := by
  have hθ2_le : θ / 2 ≤ Real.pi := by linarith
  constructor
  · obtain ⟨m, hm, k, t, htabs, hm_eq⟩ := exists_nat_ge_mul_sub_add_mod (c := 0) hθ0 N
    refine ⟨m, hm, ?_⟩
    rw [hm_eq, add_zero, Real.cos_add_nat_mul_two_pi, ← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hθ2_le htabs
  · obtain ⟨m, hm, k, t, htabs, hm_eq⟩ := exists_nat_ge_mul_sub_add_mod (c := Real.pi) hθ0 N
    refine ⟨m, hm, ?_⟩
    rw [hm_eq, show t + (k : ℕ) * (2 * Real.pi) + Real.pi =
      (t + (k : ℕ) * (2 * Real.pi)) + (1 : ℤ) * Real.pi by simp,
      Real.cos_add_int_mul_pi, zpow_one, Real.cos_add_nat_mul_two_pi, ← Real.cos_abs t]
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hθ2_le htabs]

private lemma elliptic_angle_bounds {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ < 0) :
    0 < horadamEllipticAngle (-p₁) (-p₂) ∧ horadamEllipticAngle (-p₁) (-p₂) < Real.pi := by
  have hΔ' : (-p₁) ^ 2 + 4 * (-p₂) < 0 := by linarith
  set θ := horadamEllipticAngle (-p₁) (-p₂)
  have hsin : Real.sin θ ≠ 0 := (sin_horadamEllipticAngle_pos hΔ').ne'
  exact ⟨lt_of_le_of_ne (Real.arccos_nonneg _) fun h ↦ hsin (by rw [← h, Real.sin_zero]),
    lt_of_le_of_ne (Real.arccos_le_pi _) fun h ↦ hsin (by rw [h, Real.sin_pi])⟩

private lemma eq_mul_pow_mul_cos_of_tail_elliptic {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ < 0)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0)
    (hne : y j₀ ≠ 0 ∨ y (j₀ + 1) ≠ 0) :
    ∃ R φ : ℝ, 0 < R ∧ ∀ n : ℕ, y (n + 1 + j₀) = R * horadamEllipticModulus (-p₂) ^ n *
        Real.cos ((n : ℝ) * horadamEllipticAngle (-p₁) (-p₂) - φ) := by
  have hΔ' : (-p₁) ^ 2 + 4 * (-p₂) < 0 := by linarith
  set r := horadamEllipticModulus (-p₂); set θ := horadamEllipticAngle (-p₁) (-p₂)
  have hp₂pos : 0 < p₂ := by nlinarith [sq_nonneg p₁]
  have hr_pos : 0 < r := horadamEllipticModulus_pos (by linarith)
  have hsin_pos : 0 < Real.sin θ := sin_horadamEllipticAngle_pos hΔ'
  set A : ℝ := (y (j₀ + 1) * Real.cos θ - y j₀ * r) / Real.sin θ
  set B : ℝ := y (j₀ + 1)
  have hAB : A ^ 2 + B ^ 2 > 0 := by
    by_contra hle; push Not at hle
    have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hnum := (div_eq_zero_iff.mp hA0).resolve_right hsin_pos.ne'
    have ha0 : y j₀ = 0 := by
      rw [show y (j₀ + 1) = 0 from hB0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hnum
      exact hnum.resolve_right hr_pos.ne'
    exact hne.elim (fun h ↦ h ha0) (fun h ↦ h hB0)
  set R : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hAB
  have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hAB.le
  set ψ : ℝ := Real.arccos (B / R)
  have hBR_le : |B / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
    simpa [abs_of_pos hR_pos] using sq_le_sq.mp (show B ^ 2 ≤ R ^ 2 by linarith [sq_nonneg A])
  have hBR := abs_le.mp hBR_le
  have hcos_ψ : Real.cos ψ = B / R := Real.cos_arccos hBR.1 hBR.2
  have hsin_ψ : Real.sin ψ = |A| / R := by
    have h1 : 1 - (B / R) ^ 2 = (|A| / R) ^ 2 := by
      field_simp [hR_pos.ne']; rw [sq_abs, hR_sq]; ring
    rw [Real.sin_arccos, h1, Real.sqrt_sq (div_nonneg (abs_nonneg A) hR_pos.le)]
  set φ : ℝ := if 0 ≤ A then ψ else -ψ
  have hcos_φ : Real.cos φ = B / R := by
    by_cases hA : 0 ≤ A <;> simp only [φ, hA, ↓reduceIte, Real.cos_neg, hcos_ψ]
  have hsin_φ : Real.sin φ = A / R := by
    by_cases hA : 0 ≤ A
    · simp only [φ, hA, ↓reduceIte, hsin_ψ, abs_of_nonneg hA]
    · simp only [φ, hA, ↓reduceIte, Real.sin_neg, hsin_ψ, abs_of_neg (lt_of_not_ge hA)]; ring
  refine ⟨R, φ, hR_pos, fun n ↦ ?_⟩
  rw [eq_horadam_add_of_tail hy (n + 1), horadam_real_elliptic_succ (y j₀) (y (j₀ + 1)) hΔ' n]
  have hsin_add : Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
      Real.sin ((n : ℝ) * θ) * Real.cos θ + Real.cos ((n : ℝ) * θ) * Real.sin θ := by
    rw [show ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
  have hlin : B * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ) -
      y j₀ * r * (Real.sin ((n : ℝ) * θ) / Real.sin θ) =
      A * Real.sin ((n : ℝ) * θ) + B * Real.cos ((n : ℝ) * θ) := by
    rw [hsin_add]; simp only [A]; field_simp [hsin_pos.ne']; ring
  have hcos_sub : R * Real.cos ((n : ℝ) * θ - φ) =
      A * Real.sin ((n : ℝ) * θ) + B * Real.cos ((n : ℝ) * θ) := by
    calc R * Real.cos ((n : ℝ) * θ - φ)
        = (R * Real.cos φ) * Real.cos ((n : ℝ) * θ) +
            (R * Real.sin φ) * Real.sin ((n : ℝ) * θ) := by rw [Real.cos_sub]; ring
      _ = B * Real.cos ((n : ℝ) * θ) + A * Real.sin ((n : ℝ) * θ) := by
            rw [hcos_φ, hsin_φ, mul_div_cancel₀ _ hR_pos.ne', mul_div_cancel₀ _ hR_pos.ne']
      _ = A * Real.sin ((n : ℝ) * θ) + B * Real.cos ((n : ℝ) * θ) := add_comm _ _
  rw [hlin, ← hcos_sub]; ring

private lemma frequently_cos_bounds_of_tail_elliptic {p₁ p₂ : ℝ} (hΔ : p₁ ^ 2 - 4 * p₂ < 0)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0)
    (hne : y j₀ ≠ 0 ∨ y (j₀ + 1) ≠ 0) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
      (∀ N : ℕ, ∃ n ≥ N, R * δ * horadamEllipticModulus (-p₂) ^ n ≤ y (n + 1 + j₀)) ∧
      (∀ N : ℕ, ∃ n ≥ N, y (n + 1 + j₀) ≤ -(R * δ * horadamEllipticModulus (-p₂) ^ n)) := by
  obtain ⟨R, φ, hR, heq⟩ := eq_mul_pow_mul_cos_of_tail_elliptic hΔ hy hne
  obtain ⟨hθ0, hθπ⟩ := elliptic_angle_bounds hΔ
  set θ := horadamEllipticAngle (-p₁) (-p₂)
  set δ := Real.cos (θ / 2)
  have hδ : 0 < δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hp₂pos : 0 < p₂ := by nlinarith [sq_nonneg p₁]
  have hr_nn : 0 ≤ horadamEllipticModulus (-p₂) := (horadamEllipticModulus_pos (by linarith)).le
  refine ⟨R, δ, hR, hδ, fun N ↦ ?_, fun N ↦ ?_⟩
  · obtain ⟨n, hn, hcos⟩ := (cos_nat_mul_sub_frequently_bounds hθ0 hθπ N).1
    refine ⟨n, hn, ?_⟩
    rw [heq n, show R * δ * horadamEllipticModulus (-p₂) ^ n =
      R * horadamEllipticModulus (-p₂) ^ n * δ by ring]
    exact mul_le_mul_of_nonneg_left hcos (mul_nonneg hR.le (pow_nonneg hr_nn n))
  · obtain ⟨n, hn, hcos⟩ := (cos_nat_mul_sub_frequently_bounds hθ0 hθπ N).2
    refine ⟨n, hn, ?_⟩
    rw [heq n, show -(R * δ * horadamEllipticModulus (-p₂) ^ n) =
      R * horadamEllipticModulus (-p₂) ^ n * (-δ) by ring]
    exact mul_le_mul_of_nonneg_left hcos (mul_nonneg hR.le (pow_nonneg hr_nn n))

/-- **Elliptic sign oscillation.** When `p₁ ^ 2 - 4 * p₂ < 0` and `(y j₀, y (j₀ + 1)) ≠ (0, 0)`,
every tail solution takes strictly positive and strictly negative values infinitely often. -/
theorem frequently_pos_and_neg_of_tail_orderTwo_elliptic {p₁ p₂ : ℝ}
    (hΔ : p₁ ^ 2 - 4 * p₂ < 0)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0)
    (hne : y j₀ ≠ 0 ∨ y (j₀ + 1) ≠ 0) :
    (∃ᶠ j in atTop, 0 < y j) ∧ (∃ᶠ j in atTop, y j < 0) := by
  obtain ⟨R, δ, hR, hδ, hpos, hneg⟩ := frequently_cos_bounds_of_tail_elliptic hΔ hy hne
  have hp₂pos : 0 < p₂ := by nlinarith [sq_nonneg p₁]
  have hr_pos : 0 < horadamEllipticModulus (-p₂) := horadamEllipticModulus_pos (by linarith)
  constructor
  · rw [← frequently_add_atTop_iff_nat (1 + j₀), frequently_atTop]
    exact fun N ↦ let ⟨n, hn, hle⟩ := hpos N; ⟨n, hn, by
      simpa only [add_assoc] using (mul_pos (mul_pos hR hδ) (pow_pos hr_pos n)).trans_le hle⟩
  · rw [← frequently_add_atTop_iff_nat (1 + j₀), frequently_atTop]
    exact fun N ↦ let ⟨n, hn, hle⟩ := hneg N; ⟨n, hn, by
      simpa only [add_assoc] using
        hle.trans_lt (neg_lt_zero.mpr (mul_pos (mul_pos hR hδ) (pow_pos hr_pos n)))⟩

/-- **Elliptic contractive regime.** When `p₁ ^ 2 - 4 * p₂ < 0` and `p₂ < 1`, every tail solution
converges to `0`. -/
theorem tendsto_zero_of_tail_orderTwo_elliptic {p₁ p₂ : ℝ}
    (hΔ : p₁ ^ 2 - 4 * p₂ < 0) (hp₂ : p₂ < 1)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0) :
    Tendsto y atTop (nhds 0) := by
  have hsqrt : Real.sqrt p₂ < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  refine tendsto_zero_of_tail_orderTwo_of_norm_lt_one ?_ ?_ hy
  · rwa [norm_orderTwoRootPlus_of_neg hΔ]
  · rwa [norm_orderTwoRootMinus_of_neg hΔ]

/-- **Elliptic unit-circle regime.** When `p₁ ^ 2 - 4 * p₂ < 0`, `p₂ = 1`, and
`(y j₀, y (j₀ + 1)) ≠ (0, 0)`, every tail solution is bounded for `j ≥ j₀` and does not converge
to `0`. -/
theorem bdd_and_not_tendsto_zero_of_tail_orderTwo_elliptic {p₁ p₂ : ℝ}
    (hΔ : p₁ ^ 2 - 4 * p₂ < 0) (hp₂ : p₂ = 1)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0)
    (hne : y j₀ ≠ 0 ∨ y (j₀ + 1) ≠ 0) :
    (∃ C : ℝ, ∀ j ≥ j₀, |y j| ≤ C) ∧ ¬ Tendsto y atTop (nhds 0) := by
  obtain ⟨R, φ, hR, heq⟩ := eq_mul_pow_mul_cos_of_tail_elliptic hΔ hy hne
  have hr1 : horadamEllipticModulus (-p₂) = 1 := by
    rw [horadamEllipticModulus_def, hp₂, neg_neg, Real.sqrt_one]
  refine ⟨⟨max |y j₀| R, fun j hj ↦ ?_⟩, fun hlim ↦ ?_⟩
  · rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_max_left _ _
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      rw [show j = n + 1 + j₀ by omega, heq n, hr1, one_pow, mul_one, abs_mul, abs_of_pos hR]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hR.le).trans
        (by rw [mul_one]; exact le_max_right _ _)
  · obtain ⟨R', δ, hR', hδ, hpos, _⟩ := frequently_cos_bounds_of_tail_elliptic hΔ hy hne
    have hlim' : Tendsto (fun n ↦ y (n + 1 + j₀)) atTop (nhds 0) := by
      simpa only [add_assoc] using (tendsto_add_atTop_iff_nat (1 + j₀)).mpr hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim'.eventually (gt_mem_nhds (mul_pos hR' hδ)))
    obtain ⟨n, hn, hle⟩ := hpos N
    rw [hr1, one_pow, mul_one] at hle
    exact (hN n hn).not_ge hle

/-- **Elliptic unbounded oscillatory regime.** When `p₁ ^ 2 - 4 * p₂ < 0`, `1 < p₂`, and
`(y j₀, y (j₀ + 1)) ≠ (0, 0)`, every tail solution exceeds every `M` and falls below every `-M`
infinitely often. -/
theorem frequently_gt_and_lt_neg_of_tail_orderTwo_elliptic {p₁ p₂ : ℝ}
    (hΔ : p₁ ^ 2 - 4 * p₂ < 0) (hp₂ : 1 < p₂)
    {y : ℕ → ℝ} {j₀ : ℕ} (hy : ∀ j ≥ j₀, y (j + 2) + p₁ * y (j + 1) + p₂ * y j = 0)
    (hne : y j₀ ≠ 0 ∨ y (j₀ + 1) ≠ 0) :
    ∀ M : ℝ, (∃ᶠ j in atTop, M < y j) ∧ (∃ᶠ j in atTop, y j < -M) := by
  obtain ⟨R, δ, hR, hδ, hpos, hneg⟩ := frequently_cos_bounds_of_tail_elliptic hΔ hy hne
  have hr1 : 1 < horadamEllipticModulus (-p₂) := by
    rw [horadamEllipticModulus_def, Real.lt_sqrt (by norm_num)]; linarith
  have htop : Tendsto (fun n : ℕ ↦ R * δ * horadamEllipticModulus (-p₂) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr1).const_mul_atTop (mul_pos hR hδ)
  intro M
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htop.eventually (eventually_gt_atTop M))
  constructor
  · rw [← frequently_add_atTop_iff_nat (1 + j₀), frequently_atTop]
    exact fun N ↦ let ⟨n, hn, hle⟩ := hpos (max N N₀)
      ⟨n, (le_max_left _ _).trans hn, by
        simpa only [add_assoc] using (hN₀ n ((le_max_right _ _).trans hn)).trans_le hle⟩
  · rw [← frequently_add_atTop_iff_nat (1 + j₀), frequently_atTop]
    exact fun N ↦ let ⟨n, hn, hle⟩ := hneg (max N N₀)
      ⟨n, (le_max_left _ _).trans hn, by
        have hgt := neg_lt_neg (hN₀ n ((le_max_right _ _).trans hn))
        simpa only [add_assoc] using hle.trans_lt hgt⟩

end QualitativeRegimes

/-! ### Concrete positive and negative witnesses on `ℝ` -/

/-- Schur--Cohn stability witness on `ℝ` with a non-recurrent transient before `j₀ = 2`:
`p₁ = -1 / 2`, `p₂ = 1 / 4` has `|p₂| < 1` and `|p₁| < 1 + p₂`, so every tail solution converges
to `0`. -/
theorem tendsto_zero_tail_witness :
    (|(-1 / 2 : ℝ)| < 1 + (1 / 4 : ℝ) ∧ |(1 / 4 : ℝ)| < 1) ∧
    (‖orderTwoRootPlus (-1 / 2) (1 / 4)‖ < 1 ∧ ‖orderTwoRootMinus (-1 / 2) (1 / 4)‖ < 1) ∧
    Tendsto (fun j : ℕ ↦ if j < 2 then (10 : ℝ) else horadam 1 2 (1 / 2) (-1 / 4) (j - 2))
      atTop (nhds 0) := by
  have hsc : |(1 / 4 : ℝ)| < 1 ∧ |(-1 / 2 : ℝ)| < 1 + (1 / 4 : ℝ) := by norm_num
  have hroots := (norm_orderTwoRoots_lt_one_iff_schurCohn (-1 / 2) (1 / 4)).mpr hsc
  refine ⟨⟨hsc.2, hsc.1⟩, hroots,
    tendsto_zero_of_tail_orderTwo_of_schurCohn hsc.1 hsc.2 (j₀ := 2) ?_⟩
  intro j hj
  have h1 : ¬ (j + 2 < 2) := by omega
  have h2 : ¬ (j + 1 < 2) := by omega
  have h3 : ¬ (j < 2) := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  rw [show j + 2 - 2 = (j - 2) + 2 by omega, show j + 1 - 2 = (j - 2) + 1 by omega,
    horadam_add_two]
  ring

/-- Negative Schur--Cohn witness on `ℝ`: the Fibonacci parameters `(p₁, p₂) = (-1, -1)` violate
`|p₂| < 1 ∧ |p₁| < 1 + p₂`, and `horadam 0 1 1 1` does not converge to `0`. -/
theorem not_schurCohn_fibonacci :
    ¬ (|(-1 : ℝ)| < 1 ∧ |(-1 : ℝ)| < 1 + (-1 : ℝ)) ∧
    ¬ Tendsto (fun j : ℕ ↦ horadam (0 : ℝ) 1 1 1 j) atTop (nhds 0) := by
  refine ⟨by norm_num, fun hlim ↦ ?_⟩
  have hge : ∀ j, (1 : ℝ) ≤ horadam (0 : ℝ) 1 1 1 (j + 1) := fun j ↦ by
    induction j using Nat.twoStepInduction with
    | zero => simp
    | one => simp [horadam_add_two]
    | more k ih0 ih1 => rw [horadam_add_two]; linarith
  obtain ⟨j, hj⟩ := (((tendsto_add_atTop_iff_nat 1).mpr hlim).eventually
    (gt_mem_nhds zero_lt_one)).exists
  linarith [hge j]

/-- Hyperbolic divergence and sharpness witness on `ℝ`: for `(p₁, p₂) = (-5 / 2, 1)` (roots
`r₂ = 1 / 2 < 1 < 2 = r₁`), `y j = 2 ^ j` satisfies `y 1 - r₂ * y 0 ≠ 0` and diverges to `+∞`,
whereas `z j = (1 / 2) ^ j` satisfies `z 1 - r₂ * z 0 = 0` and converges to `0`. -/
theorem tendsto_abs_atTop_hyperbolic_witness :
    (Tendsto (fun j : ℕ ↦ |horadam (1 : ℝ) 2 (5 / 2) (-1) j|) atTop atTop ∧
      ((∀ᶠ j in atTop, 0 < horadam (1 : ℝ) 2 (5 / 2) (-1) j) ∨
        (∀ᶠ j in atTop, horadam (1 : ℝ) 2 (5 / 2) (-1) j < 0))) ∧
    (horadam (1 : ℝ) (1 / 2) (5 / 2) (-1) 1 -
        horadamRootMinus (-(-5 / 2 : ℝ)) (-1) * horadam (1 : ℝ) (1 / 2) (5 / 2) (-1) 0 = 0 ∧
      Tendsto (fun j : ℕ ↦ horadam (1 : ℝ) (1 / 2) (5 / 2) (-1) j) atTop (nhds 0)) := by
  have hsqrt : Real.sqrt ((-(-5 / 2 : ℝ)) ^ 2 + 4 * (-1 : ℝ)) = 3 / 2 := by
    rw [show (-(-5 / 2 : ℝ)) ^ 2 + 4 * (-1 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hr₁ : horadamRootPlus (-(-5 / 2 : ℝ)) (-1) = 2 := by
    rw [horadamRootPlus_def, hsqrt]; norm_num
  have hr₂ : horadamRootMinus (-(-5 / 2 : ℝ)) (-1) = 1 / 2 := by
    rw [horadamRootMinus_def, hsqrt]; norm_num
  have hy := tendsto_abs_atTop_and_sign_of_tail_orderTwo_hyperbolic (p₁ := -5 / 2) (p₂ := 1)
    (y := horadam (1 : ℝ) 2 (5 / 2) (-1)) (j₀ := 0) (by norm_num) (by rw [hr₁]; norm_num)
    (by rw [hr₂]; norm_num) (fun j _ ↦ by rw [horadam_add_two]; ring) (by rw [hr₂]; norm_num)
  have hz_eq : ∀ j : ℕ, horadam (1 : ℝ) (1 / 2) (5 / 2) (-1) j = (1 / 2 : ℝ) ^ j := fun j ↦ by
    induction j using Nat.twoStepInduction with
    | zero => simp | one => simp
    | more k ih0 ih1 => rw [horadam_add_two, ih0, ih1, pow_add, pow_add]; ring
  refine ⟨hy, ⟨by rw [hr₂]; norm_num, ?_⟩⟩
  simpa only [hz_eq] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Parabolic divergent witness on `ℝ`: `(p₁, p₂) = (-4, 4)` has repeated root `r = 2 > 1`, so
`horadam 0 1 4 (-4)` diverges in absolute value and is eventually positive. -/
theorem tendsto_abs_atTop_parabolic_witness :
    Tendsto (fun j : ℕ ↦ |horadam (0 : ℝ) 1 4 (-4) j|) atTop atTop ∧
    ((∀ᶠ j in atTop, 0 < horadam (0 : ℝ) 1 4 (-4) j) ∨
      (∀ᶠ j in atTop, horadam (0 : ℝ) 1 4 (-4) j < 0)) :=
  tendsto_abs_atTop_and_sign_of_tail_orderTwo_parabolic (p₁ := -4) (p₂ := 4) (j₀ := 0)
    (by norm_num) (by norm_num) (fun j _ ↦ by rw [horadam_add_two]; ring) (by simp)

/-- Elliptic unit-circle witness on `ℝ`: `(p₁, p₂) = (0, 1)` gives bounded non-convergent
oscillation. -/
theorem bdd_and_not_tendsto_zero_elliptic_witness :
    (∃ C : ℝ, ∀ j ≥ 0, |horadam (1 : ℝ) 0 0 (-1) j| ≤ C) ∧
    ¬ Tendsto (fun j : ℕ ↦ horadam (1 : ℝ) 0 0 (-1) j) atTop (nhds 0) :=
  bdd_and_not_tendsto_zero_of_tail_orderTwo_elliptic (p₁ := 0) (p₂ := 1) (j₀ := 0)
    (by norm_num) rfl (fun j _ ↦ by rw [horadam_add_two]; ring) (by simp)

/-- Elliptic unbounded oscillation witness on `ℝ`: `(p₁, p₂) = (0, 4)` oscillates past every
`±M`. -/
theorem frequently_gt_and_lt_neg_elliptic_witness :
    ∀ M : ℝ, (∃ᶠ j in atTop, M < horadam (1 : ℝ) 0 0 (-4) j) ∧
      (∃ᶠ j in atTop, horadam (1 : ℝ) 0 0 (-4) j < -M) :=
  frequently_gt_and_lt_neg_of_tail_orderTwo_elliptic (p₁ := 0) (p₂ := 4) (j₀ := 0)
    (by norm_num) (by norm_num) (fun j _ ↦ by rw [horadam_add_two]; ring) (by simp)

/-- Hyperbolic contractive witness on `ℝ`: `(p₁, p₂) = (-5 / 6, 1 / 6)` (roots `1 / 3 < 1 / 2 < 1`)
converges to `0` with eventual constant weak sign. -/
theorem tendsto_zero_hyperbolic_witness :
    Tendsto (fun j : ℕ ↦ horadam (0 : ℝ) 1 (5 / 6) (-1 / 6) j) atTop (nhds 0) ∧
    ((∀ᶠ j in atTop, 0 ≤ horadam (0 : ℝ) 1 (5 / 6) (-1 / 6) j) ∨
      (∀ᶠ j in atTop, horadam (0 : ℝ) 1 (5 / 6) (-1 / 6) j ≤ 0)) := by
  have hsqrt : Real.sqrt ((-(-5 / 6 : ℝ)) ^ 2 + 4 * -(1 / 6 : ℝ)) = 1 / 6 := by
    rw [show (-(-5 / 6 : ℝ)) ^ 2 + 4 * -(1 / 6 : ℝ) = (1 / 6 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine tendsto_zero_and_sign_of_tail_orderTwo_hyperbolic (p₁ := -5 / 6) (p₂ := 1 / 6) (j₀ := 0)
    (by norm_num) (by rw [horadamRootMinus_def, hsqrt]; norm_num)
    (by rw [horadamRootPlus_def, hsqrt]; norm_num) (fun j _ ↦ by rw [horadam_add_two]; ring)

end LinearRecurrence
