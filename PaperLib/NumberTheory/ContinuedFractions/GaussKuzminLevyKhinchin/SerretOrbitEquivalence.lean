/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.Ostrowski
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Algebra.ContinuedFractions.Continuant
import PaperLib.Algebra.ContinuedFractions.PurePeriodic
import PaperLib.Algebra.ContinuedFractions.ReducedMatrix
import PaperLib.Dynamics.Circle.ConvergentError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Serret's Theorem on `GL₂(ℤ)` Equivalence and Continued-Fraction Tails

This module formalizes J.-A. Serret's classical equivalence theorem for regular continued
fractions under standard Lean axioms. Two irrational real numbers lie in the same projective
`GL (Fin 2) ℤ`-orbit if and only if their regular continued-fraction expansions have eventually
identical tails (equivalently, their Gauss complete-quotient orbits eventually collide).

## Main definitions

* `PaperLib.NumberTheory.ContinuedFractions.gl2zAction`: the projective linear fractional action
  `(a x + b) / (c x + d)` of an integer `2 × 2` matrix on `ℝ`.

## Main results

* `PaperLib.NumberTheory.ContinuedFractions.gl2zAction_denom_ne_zero`,
  `PaperLib.NumberTheory.ContinuedFractions.gl2zAction_mul`,
  `PaperLib.NumberTheory.ContinuedFractions.gl2zAction_irrational`,
  `PaperLib.NumberTheory.ContinuedFractions.gl2zAction_inv_eq_iff`: group action properties and
  preservation of irrationality for `gl2zAction` on `ℝ \ ℚ`.
* `PaperLib.NumberTheory.ContinuedFractions.sameContinuedTail_iff_sameCfIter`: eventual equality of
  partial-quotient tails is equivalent to collision of `Dynamics.cfIter` orbits.
* `PaperLib.NumberTheory.ContinuedFractions.serretTheorem_gl2zOrbit_iff_sameCfIter`: Serret's
  theorem characterizing `GL (Fin 2) ℤ`-orbit equivalence of irrationals via `Dynamics.cfIter`
  collision.

## References

* A. Ya. Khinchin, *Continued Fractions*, Mathematical Association of America, 1963,
  ISBN 978-0-88385-926-1, doi:10.5948/upo9780883859261.
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*, Oxford University Press, 2008, ISBN 978-0-19-921986-5,
  doi:10.1093/oso/9780199219858.001.0001 (Theorem 175).
* M. Iosifescu and C. Kraaikamp, *Metrical Theory of Continued Fractions*, Kluwer Academic
  Publishers, 2002, doi:10.1007/978-94-015-9940-5.
* A. Hurwitz, *Ueber die angenäherte Darstellung der Irrationalzahlen durch rationale Brüche*,
  Mathematische Annalen 39 (1891), no. 2, 279–284, doi:10.1007/bf01206656.

## Tags

continued fractions, Serret's theorem, GL₂(ℤ), linear fractional transformations
-/

public section

namespace PaperLib.NumberTheory.ContinuedFractions

/-! ## Section 1: Projective `GL₂(ℤ)` Action on Irrational Numbers -/

/-- Projective linear fractional action of an integer `2 × 2` matrix on `ℝ`. -/
@[expose] noncomputable def gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℝ) : ℝ :=
  ((M 0 0 : ℝ) * x + (M 0 1 : ℝ)) / ((M 1 0 : ℝ) * x + (M 1 1 : ℝ))

/-- Definitional expansion of `gl2zAction`. -/
theorem gl2zAction_def (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℝ) :
    gl2zAction M x = ((M 0 0 : ℝ) * x + (M 0 1 : ℝ)) / ((M 1 0 : ℝ) * x + (M 1 1 : ℝ)) :=
  rfl

/-- The identity matrix acts trivially on `ℝ`. -/
@[simp] theorem gl2zAction_one (x : ℝ) :
    gl2zAction (1 : Matrix (Fin 2) (Fin 2) ℤ) x = x := by
  simp [gl2zAction_def]

/-- Negating a matrix leaves its projective linear fractional action invariant. -/
@[simp] theorem gl2zAction_neg (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℝ) :
    gl2zAction (-M) x = gl2zAction M x := by
  rw [gl2zAction_def, gl2zAction_def]
  have hnum : ((-M) 0 0 : ℝ) * x + ((-M) 0 1 : ℝ) = -((M 0 0 : ℝ) * x + (M 0 1 : ℝ)) := by
    simp only [Matrix.neg_apply, Int.cast_neg]; ring
  have hden : ((-M) 1 0 : ℝ) * x + ((-M) 1 1 : ℝ) = -((M 1 0 : ℝ) * x + (M 1 1 : ℝ)) := by
    simp only [Matrix.neg_apply, Int.cast_neg]; ring
  rw [hnum, hden, neg_div_neg_eq]

/-- For `M ∈ GL (Fin 2) ℤ` and irrational `x`, the projective denominator `(M 1 0) * x + M 1 1`
is nonzero. -/
theorem gl2zAction_denom_ne_zero (M : GL (Fin 2) ℤ) {x : ℝ} (hx : Irrational x) :
    ((M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := by
  intro hzero
  set A : Matrix (Fin 2) (Fin 2) ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ)
  have hunit : IsUnit A.det := Matrix.isUnit_det_of_invertible A
  rcases eq_or_ne (A 1 0) 0 with hc0 | hc0
  · have hd0R : (A 1 1 : ℝ) = 0 := by
      have h1 := hzero
      dsimp [A] at hc0 h1 ⊢
      rw [hc0, Int.cast_zero, zero_mul, zero_add] at h1
      exact h1
    have hd0 : A 1 1 = 0 := Int.cast_eq_zero.mp hd0R
    have hdet0 : A.det = 0 := by rw [Matrix.det_fin_two, hc0, hd0]; ring
    rw [hdet0] at hunit
    exact not_isUnit_zero hunit
  · have hrat : x = (((-A 1 1 : ℚ) / (A 1 0 : ℚ) : ℚ) : ℝ) := by
      have hc0R : (A 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      push_cast; field_simp [hc0R]; linarith
    exact hx.ne_rat _ hrat

/-- Multiplicativity of `gl2zAction` for `M₁, M₂ : GL (Fin 2) ℤ` at an irrational point `x`. -/
theorem gl2zAction_mul (M₁ M₂ : GL (Fin 2) ℤ) {x : ℝ} (hx : Irrational x) :
    gl2zAction ((M₁ * M₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) x =
      gl2zAction (M₁ : Matrix (Fin 2) (Fin 2) ℤ)
        (gl2zAction (M₂ : Matrix (Fin 2) (Fin 2) ℤ) x) := by
  set A₁ : Matrix (Fin 2) (Fin 2) ℤ := (M₁ : Matrix (Fin 2) (Fin 2) ℤ)
  set A₂ : Matrix (Fin 2) (Fin 2) ℤ := (M₂ : Matrix (Fin 2) (Fin 2) ℤ)
  have hd2 : (A₂ 1 0 : ℝ) * x + (A₂ 1 1 : ℝ) ≠ 0 := gl2zAction_denom_ne_zero M₂ hx
  have hmul : ((M₁ * M₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = A₁ * A₂ := rfl
  rw [gl2zAction_def, gl2zAction_def, gl2zAction_def, hmul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  have hrhs_num : (A₁ 0 0 : ℝ) *
      (((A₂ 0 0 : ℝ) * x + (A₂ 0 1 : ℝ)) / ((A₂ 1 0 : ℝ) * x + (A₂ 1 1 : ℝ))) + (A₁ 0 1 : ℝ) =
      ((A₁ 0 0 : ℝ) * ((A₂ 0 0 : ℝ) * x + (A₂ 0 1 : ℝ)) +
        (A₁ 0 1 : ℝ) * ((A₂ 1 0 : ℝ) * x + (A₂ 1 1 : ℝ))) /
      ((A₂ 1 0 : ℝ) * x + (A₂ 1 1 : ℝ)) := by
    rw [mul_div_assoc', eq_div_iff hd2, add_mul, div_mul_cancel₀ _ hd2]
  have hrhs_den : (A₁ 1 0 : ℝ) *
      (((A₂ 0 0 : ℝ) * x + (A₂ 0 1 : ℝ)) / ((A₂ 1 0 : ℝ) * x + (A₂ 1 1 : ℝ))) + (A₁ 1 1 : ℝ) =
      ((A₁ 1 0 : ℝ) * ((A₂ 0 0 : ℝ) * x + (A₂ 0 1 : ℝ)) +
        (A₁ 1 1 : ℝ) * ((A₂ 1 0 : ℝ) * x + (A₂ 1 1 : ℝ))) /
      ((A₂ 1 0 : ℝ) * x + (A₂ 1 1 : ℝ)) := by
    rw [mul_div_assoc', eq_div_iff hd2, add_mul, div_mul_cancel₀ _ hd2]
  rw [hrhs_num, hrhs_den, div_div_div_cancel_right₀ hd2]
  congr 1 <;> ring

/-- Any `GL (Fin 2) ℤ` fractional linear transformation preserves irrationality. -/
theorem gl2zAction_irrational (M : GL (Fin 2) ℤ) {x : ℝ} (hx : Irrational x) :
    Irrational (gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) x) := by
  by_contra hrat
  rw [Irrational, Set.mem_range, not_not] at hrat
  rcases hrat with ⟨q, hq⟩
  set A : Matrix (Fin 2) (Fin 2) ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ)
  have hd : (A 1 0 : ℝ) * x + (A 1 1 : ℝ) ≠ 0 := gl2zAction_denom_ne_zero M hx
  have hmul : (A 0 0 : ℝ) * x + (A 0 1 : ℝ) = (q : ℝ) * ((A 1 0 : ℝ) * x + (A 1 1 : ℝ)) := by
    have hq' : (q : ℝ) = ((A 0 0 : ℝ) * x + (A 0 1 : ℝ)) / ((A 1 0 : ℝ) * x + (A 1 1 : ℝ)) := by
      simpa [gl2zAction_def, A] using hq
    exact (div_eq_iff hd).mp hq'.symm
  set p : ℤ := q.num
  set r : ℤ := (q.den : ℤ)
  have hr0 : r ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hr0R : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr0
  have hq_eq : (q : ℝ) = (p : ℝ) / (r : ℝ) := by
    rw [← Rat.num_div_den q]; push_cast [p, r]; rfl
  rw [hq_eq] at hmul
  have hlin : ((A 0 0 * r - p * A 1 0 : ℤ) : ℝ) * x = ((p * A 1 1 - A 0 1 * r : ℤ) : ℝ) := by
    have hmul' := congrArg (· * (r : ℝ)) hmul
    field_simp [hr0R] at hmul'
    push_cast; linarith
  have hc1 : A 0 0 * r - p * A 1 0 = 0 := by
    by_contra hne
    have hneR : ((A 0 0 * r - p * A 1 0 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hratx : x = (((p * A 1 1 - A 0 1 * r : ℚ) / (A 0 0 * r - p * A 1 0 : ℚ) : ℚ) : ℝ) := by
      have h1 : x = ((p * A 1 1 - A 0 1 * r : ℤ) : ℝ) / ((A 0 0 * r - p * A 1 0 : ℤ) : ℝ) :=
        (eq_div_iff hneR).mpr (by linarith [hlin])
      rw [h1]
      push_cast
      rfl
    exact hx.ne_rat _ hratx
  have hc2 : p * A 1 1 - A 0 1 * r = 0 := by
    rw [hc1, Int.cast_zero, zero_mul] at hlin
    exact Int.cast_eq_zero.mp hlin.symm
  have hdet0 : A.det * r = 0 := by
    have h1 : A 0 0 * r = p * A 1 0 := sub_eq_zero.mp hc1
    have h2 : A 0 1 * r = p * A 1 1 := (sub_eq_zero.mp hc2).symm
    rw [Matrix.det_fin_two]
    linear_combination A 1 1 * h1 - A 1 0 * h2
  have hunit : IsUnit A.det := Matrix.isUnit_det_of_invertible A
  rcases mul_eq_zero.mp hdet0 with hdetz | hrz
  · rw [hdetz] at hunit; exact not_isUnit_zero hunit
  · exact hr0 hrz

/-- Inversion equivalence for the `GL (Fin 2) ℤ` action on irrational numbers. -/
theorem gl2zAction_inv_eq_iff (M : GL (Fin 2) ℤ) {x y : ℝ}
    (hx : Irrational x) (hy : Irrational y) :
    y = gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) x ↔
      x = gl2zAction ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) y := by
  constructor
  · intro h
    rw [h, ← gl2zAction_mul M⁻¹ M hx, inv_mul_cancel]
    change x = gl2zAction (1 : Matrix (Fin 2) (Fin 2) ℤ) x
    rw [gl2zAction_one]
  · intro h
    rw [h, ← gl2zAction_mul M M⁻¹ hy, mul_inv_cancel]
    change y = gl2zAction (1 : Matrix (Fin 2) (Fin 2) ℤ) y
    rw [gl2zAction_one]

/-! ## Section 2: Serret's Theorem (`GL₂(ℤ)` Equivalence ↔ Same Continued-Fraction Tail) -/

private noncomputable def gl2zOfDetEqPmOne (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : A.det = 1 ∨ A.det = -1) : GL (Fin 2) ℤ :=
  Matrix.nonsingInvUnit A (Int.isUnit_iff.mpr hdet)

private theorem gl2zAction_simpStepMatrix (a : ℤ) {x : ℝ} (hx : 0 < x) :
    gl2zAction (GenContFract.simpStepMatrix a) x = (a : ℝ) + x⁻¹ := by
  rw [gl2zAction_def, GenContFract.simpStepMatrix_zero_zero,
    GenContFract.simpStepMatrix_zero_one, GenContFract.simpStepMatrix_one_zero,
    GenContFract.simpStepMatrix_one_one]
  field_simp [hx.ne']
  simp

private theorem gl2zAction_continuantMatrix_cons_step (a : ℤ) (rest : List ℤ) {ξ : ℝ}
    (h1 : 1 < gl2zAction (GenContFract.continuantMatrix rest) ξ) (hξ_irr : Irrational ξ) :
    gl2zAction (GenContFract.continuantMatrix (a :: rest)) ξ =
        (a : ℝ) + (gl2zAction (GenContFract.continuantMatrix rest) ξ)⁻¹ ∧
      Irrational (gl2zAction (GenContFract.continuantMatrix (a :: rest)) ξ) ∧
      Dynamics.cfIter (gl2zAction (GenContFract.continuantMatrix (a :: rest)) ξ) 1 =
        gl2zAction (GenContFract.continuantMatrix rest) ξ := by
  let U : GL (Fin 2) ℤ := gl2zOfDetEqPmOne (GenContFract.simpStepMatrix a)
    (Or.inr (GenContFract.det_simpStepMatrix a))
  have hdetV : (GenContFract.continuantMatrix rest).det = 1 ∨
      (GenContFract.continuantMatrix rest).det = -1 := by
    rw [GenContFract.det_continuantMatrix]
    rcases neg_one_pow_eq_or ℤ rest.length with h | h <;> [exact Or.inl h; exact Or.inr h]
  let V : GL (Fin 2) ℤ := gl2zOfDetEqPmOne (GenContFract.continuantMatrix rest) hdetV
  have hmat : GenContFract.continuantMatrix (a :: rest) =
      ((U * V : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [GenContFract.continuantMatrix_cons]; rfl
  have hval : gl2zAction (GenContFract.continuantMatrix (a :: rest)) ξ =
      (a : ℝ) + (gl2zAction (GenContFract.continuantMatrix rest) ξ)⁻¹ := by
    rw [hmat, gl2zAction_mul U V hξ_irr]
    exact gl2zAction_simpStepMatrix a (lt_trans zero_lt_one h1)
  have hirr_new : Irrational (gl2zAction (GenContFract.continuantMatrix (a :: rest)) ξ) := by
    rw [hmat]; exact gl2zAction_irrational (U * V) hξ_irr
  have hinv_pos : 0 < (gl2zAction (GenContFract.continuantMatrix rest) ξ)⁻¹ :=
    inv_pos.mpr (lt_trans zero_lt_one h1)
  have hinv_lt : (gl2zAction (GenContFract.continuantMatrix rest) ξ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ h1
  have hstep1 : Dynamics.cfIter (gl2zAction (GenContFract.continuantMatrix (a :: rest)) ξ) 1 =
      gl2zAction (GenContFract.continuantMatrix rest) ξ := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, hval, Int.fract_intCast_add,
      Int.fract_eq_self.mpr ⟨hinv_pos.le, hinv_lt⟩, inv_inv]
  exact ⟨hval, hirr_new, hstep1⟩

private theorem cfIter_gl2zAction_continuantMatrix (l : List ℤ) (hl : ∀ b ∈ l, 1 ≤ b)
    {ξ : ℝ} (hξ1 : 1 < ξ) (hξ_irr : Irrational ξ) :
    1 < gl2zAction (GenContFract.continuantMatrix l) ξ ∧
      Irrational (gl2zAction (GenContFract.continuantMatrix l) ξ) ∧
      Dynamics.cfIter (gl2zAction (GenContFract.continuantMatrix l) ξ) l.length = ξ := by
  induction l with
  | nil =>
    rw [GenContFract.continuantMatrix_nil, gl2zAction_one, List.length_nil, Dynamics.cfIter_zero]
    exact ⟨hξ1, hξ_irr, rfl⟩
  | cons a rest ih =>
    have ha : 1 ≤ a := hl a (by simp)
    obtain ⟨h1, _, hiter⟩ := ih (fun b hb ↦ hl b (by simp [hb]))
    obtain ⟨hval, hirr_new, hstep1⟩ := gl2zAction_continuantMatrix_cons_step a rest h1 hξ_irr
    have hinv_pos : 0 < (gl2zAction (GenContFract.continuantMatrix rest) ξ)⁻¹ :=
      inv_pos.mpr (lt_trans zero_lt_one h1)
    have h1_new : 1 < gl2zAction (GenContFract.continuantMatrix (a :: rest)) ξ := by
      rw [hval]
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    refine ⟨h1_new, hirr_new, ?_⟩
    rw [List.length_cons, add_comm, Dynamics.cfIter_add, hstep1, hiter]

private theorem cfIter_gl2zAction_continuantMatrix_cons (b₀ : ℤ) (bs : List ℤ)
    (hbs : ∀ b ∈ bs, 1 ≤ b) {ξ : ℝ} (hξ1 : 1 < ξ) (hξ_irr : Irrational ξ) :
    Dynamics.cfIter (gl2zAction (GenContFract.continuantMatrix (b₀ :: bs)) ξ) (bs.length + 1) =
      ξ := by
  obtain ⟨h1, _, hiter⟩ := cfIter_gl2zAction_continuantMatrix bs hbs hξ1 hξ_irr
  obtain ⟨_, _, hstep1⟩ := gl2zAction_continuantMatrix_cons_step b₀ bs h1 hξ_irr
  rw [add_comm, Dynamics.cfIter_add, hstep1, hiter]

private noncomputable def convTailMat (α : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => PaperLib.Dynamics.convNum α n
    | 0, 1 => PaperLib.Dynamics.convNumPred α n
    | 1, 0 => (Dynamics.convDen α n : ℤ)
    | 1, 1 => (Dynamics.convDenPred α n : ℤ)

private noncomputable def convTailMatrix {α : ℝ} (hα : Irrational α) (n : ℕ) : GL (Fin 2) ℤ :=
  have hdet : (convTailMat α n).det = 1 ∨ (convTailMat α n).det = -1 := by
    have hc := PaperLib.Dynamics.convNumPred_mul_convDen_sub hα n
    have hcdet : (convTailMat α n).det = -((-1 : ℤ) ^ n) := by
      dsimp [convTailMat]
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply]
      linarith
    rw [hcdet]
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> [exact Or.inr rfl; exact Or.inl rfl]
  gl2zOfDetEqPmOne (convTailMat α n) hdet

private theorem convTailMatrix_coe {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (convTailMatrix hα n : Matrix (Fin 2) (Fin 2) ℤ) = convTailMat α n := rfl

private theorem self_eq_gl2zAction_convTailMatrix {α : ℝ} (hα : Irrational α) (n : ℕ) :
    α = gl2zAction (convTailMatrix hα n : Matrix (Fin 2) (Fin 2) ℤ)
      (Dynamics.cfIter α (n + 1)) := by
  have hmob := Dynamics.self_eq_mobius_cfIter hα n
  rw [convTailMatrix_coe, gl2zAction_def, convTailMat]
  simp only [Matrix.of_apply]
  conv_lhs => rw [hmob]
  push_cast
  ring

private theorem self_eq_gl2zAction_cfIter {α : ℝ} (hα : Irrational α) (m : ℕ) :
    ∃ U : GL (Fin 2) ℤ, α = gl2zAction (U : Matrix (Fin 2) (Fin 2) ℤ) (Dynamics.cfIter α m) := by
  cases m with
  | zero => exact ⟨1, by simp [Dynamics.cfIter_zero]⟩
  | succ n => exact ⟨convTailMatrix hα n, self_eq_gl2zAction_convTailMatrix hα n⟩

private theorem evalCF_append_collapse_rat (u : List ℤ) (c : ℤ) :
    GenContFract.evalCF ((u ++ [c, 1]).map (Int.cast : ℤ → ℚ)) =
      GenContFract.evalCF ((u ++ [c + 1]).map (Int.cast : ℤ → ℚ)) := by
  have hL : ([(c : ℚ), 1] : List ℚ) ≠ [] := by simp
  have hR : ([(c : ℚ) + 1] : List ℚ) ≠ [] := by simp
  have h1 : (u ++ [c, 1]).map (Int.cast : ℤ → ℚ) = u.map Int.cast ++ [(c : ℚ), 1] := by simp
  have h2 : (u ++ [c + 1]).map (Int.cast : ℤ → ℚ) = u.map Int.cast ++ [(c : ℚ) + 1] := by simp
  rw [h1, h2, ← GenContFract.evalCF_append_singleton_evalCF (u.map Int.cast) hL,
    ← GenContFract.evalCF_append_singleton_evalCF (u.map Int.cast) hR]
  congr 2
  rw [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton, GenContFract.evalCF_singleton]
  simp

private theorem exists_continuant_eq_of_coprime {P P' Q Q' : ℤ} (hQ' : 0 < Q') (hQ'Q : Q' < Q)
    (hdet : P * Q' - P' * Q = 1 ∨ P * Q' - P' * Q = -1) :
    ∃ (b₀ : ℤ) (bs : List ℤ), (∀ b ∈ bs, 1 ≤ b) ∧
      GenContFract.continuant (b₀ :: bs) = P ∧ GenContFract.continuant bs = Q ∧
      GenContFract.continuantMatrix (b₀ :: bs) 0 1 = P' ∧
      GenContFract.continuantMatrix (b₀ :: bs) 1 1 = Q' := by
  -- Step 1: Expand `P / Q` into an odd-length regular continued fraction `b₀ :: bs₀`.
  have hQ2 : 2 ≤ Q := by omega
  have hQ0 : 0 < Q := by omega
  have hcopPQ : IsCoprime P Q := by
    rcases hdet with h | h <;> [exact ⟨Q', -P', by linarith⟩; exact ⟨-Q', P', by linarith⟩]
  have hodd := GenContFract.isOddRegularCF_oddRegularCF ((P : ℚ) / Q)
  have heval := GenContFract.evalCF_oddRegularCF ((P : ℚ) / Q)
  rw [GenContFract.isOddRegularCF_def] at hodd
  rcases hodd with ⟨hlen_odd, hpos_idx⟩
  cases hl₀ : GenContFract.oddRegularCF ((P : ℚ) / Q) with
  | nil => rw [hl₀] at hlen_odd; simp at hlen_odd
  | cons b₀ bs₀ =>
    rw [hl₀] at hlen_odd hpos_idx heval
    have hbs₀_even : Even bs₀.length := by
      rw [List.length_cons, Nat.odd_add_one] at hlen_odd
      exact Nat.not_odd_iff_even.mp hlen_odd
    have hbs₀_pos : ∀ x ∈ bs₀, 0 < x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact hpos_idx (i + 1) (by simp [hi]) (Nat.succ_pos i)
    have hbs₀_ne : bs₀ ≠ [] := by
      intro hnil
      rw [hnil] at heval
      simp only [List.map_cons, List.map_nil, GenContFract.evalCF_singleton] at heval
      have hPQ : P = b₀ * Q := by
        have hQne : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ0.ne'
        exact_mod_cast (div_eq_iff hQne).mp heval.symm
      have hunit : IsUnit Q := hcopPQ.symm.isUnit_of_dvd' (dvd_refl Q) ⟨b₀, by linarith⟩
      rcases Int.isUnit_iff.mp hunit with h | h <;> omega
    have hbs₀_two : 2 ≤ bs₀.length := by
      rcases hbs₀_even with ⟨t, ht⟩
      have ht0 : t ≠ 0 := fun h0 ↦ hbs₀_ne (List.length_eq_zero_iff.mp (by omega))
      omega
    -- Step 2: Adjust the final partial quotient so that `(-1) ^ (b₀ :: bs).length = ε`.
    set ε : ℤ := P * Q' - P' * Q
    have hex_bs : ∃ bs : List ℤ, bs ≠ [] ∧ (∀ x ∈ bs, 1 ≤ x) ∧
        (-1 : ℤ) ^ (b₀ :: bs).length = ε ∧
        GenContFract.evalCF ((b₀ :: bs).map (Int.cast : ℤ → ℚ)) = (P : ℚ) / Q := by
      rcases hdet with h1 | hm1
      · set l' := bs₀.dropLast
        set z := bs₀.getLast hbs₀_ne
        have hbs₀_eq : bs₀ = l' ++ [z] := (List.dropLast_append_getLast hbs₀_ne).symm
        have hl'_len : l'.length = bs₀.length - 1 := List.length_dropLast
        have hl'_ne : l' ≠ [] := by rw [← List.length_pos_iff_ne_nil, hl'_len]; omega
        have hz_pos : 0 < z := hbs₀_pos z (List.getLast_mem hbs₀_ne)
        have hl'_pos : ∀ x ∈ l', 0 < x := fun x hx ↦ hbs₀_pos x (by rw [hbs₀_eq]; simp [hx])
        by_cases hz1 : z = 1
        · set l'' := l'.dropLast
          set c := l'.getLast hl'_ne
          have hl'_eq : l' = l'' ++ [c] := (List.dropLast_append_getLast hl'_ne).symm
          have hc_pos : 0 < c := hl'_pos c (List.getLast_mem hl'_ne)
          refine ⟨l'' ++ [c + 1], by simp, ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hl'_pos x (by rw [hl'_eq]; simp [hx])
            · omega
          · have hl''_len : l''.length = l'.length - 1 := List.length_dropLast
            have hlen : (b₀ :: (l'' ++ [c + 1])).length = bs₀.length := by
              simp only [List.length_cons, List.length_append, List.length_nil]; omega
            rw [hlen, h1, hbs₀_even.neg_one_pow]
          · have heval0 : GenContFract.evalCF (((b₀ :: l'') ++ [c, 1]).map (Int.cast : ℤ → ℚ)) =
                (P : ℚ) / Q := by
              have hlist : (b₀ :: l'') ++ [c, 1] = b₀ :: bs₀ := by
                rw [hbs₀_eq, hl'_eq, hz1, List.cons_append, List.append_assoc]; rfl
              rw [hlist]; exact heval
            rw [evalCF_append_collapse_rat (b₀ :: l'') c] at heval0
            simpa [List.cons_append] using heval0
        · have hz2 : 2 ≤ z := by omega
          refine ⟨l' ++ [z - 1, 1], by simp, ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hx | rfl | rfl
            · exact hl'_pos x hx
            · omega
            · omega
          · have hlen : (b₀ :: (l' ++ [z - 1, 1])).length = bs₀.length + 2 := by
              simp only [List.length_cons, List.length_append, List.length_nil]; omega
            rw [hlen, h1, (hbs₀_even.add (by decide : Even 2)).neg_one_pow]
          · have heval0 : GenContFract.evalCF (((b₀ :: l') ++ [z - 1, 1]).map
                (Int.cast : ℤ → ℚ)) = (P : ℚ) / Q := by
              rw [evalCF_append_collapse_rat (b₀ :: l') (z - 1)]
              have hz_add : (z - 1 : ℤ) + 1 = z := by ring
              rw [hz_add]
              have hlist : (b₀ :: l') ++ [z] = b₀ :: bs₀ := by rw [hbs₀_eq, List.cons_append]
              rw [hlist]; exact heval
            simpa [List.cons_append] using heval0
      · refine ⟨bs₀, hbs₀_ne, fun x hx ↦ hbs₀_pos x hx, ?_, heval⟩
        rw [hm1, List.length_cons, pow_succ, hbs₀_even.neg_one_pow]; ring
    -- Step 3: Match the first column `(continuant (b₀ :: bs), continuant bs)` to `(P, Q)`.
    obtain ⟨bs, hbs_ne, hbs_one, hdet_bs, heval_bs⟩ := hex_bs
    have hbs_pos : ∀ x ∈ bs, 0 < x := fun x hx ↦ lt_of_lt_of_le one_pos (hbs_one x hx)
    rw [GenContFract.evalCF_map_intCast_eq_continuant_div b₀ hbs_pos] at heval_bs
    set A : ℤ := GenContFract.continuant (b₀ :: bs)
    set B : ℤ := GenContFract.continuant bs
    have hcopAB : IsCoprime A B := GenContFract.isCoprime_continuant_cons b₀ bs
    have hB_pos : 0 < B := GenContFract.continuant_pos hbs_one
    have hAQ : A * Q = P * B := by
      have hBne : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB_pos.ne'
      have hQne : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ0.ne'
      exact_mod_cast (div_eq_div_iff hBne hQne).mp heval_bs
    have hB_eq_Q : B = Q := Int.dvd_antisymm hB_pos.le hQ0.le
      (hcopAB.symm.dvd_of_dvd_mul_left ⟨P, by linarith⟩)
      (hcopPQ.symm.dvd_of_dvd_mul_left ⟨A, by linarith⟩)
    have hA_eq_P : A = P := mul_right_cancel₀ hQ0.ne' (by rw [hAQ, hB_eq_Q])
    -- Step 4: Use coprimality and `0 < Q₀, Q' < Q` to force `(P₀, Q₀) = (P', Q')`.
    set m := bs.dropLast
    set w := bs.getLast hbs_ne
    have hbs_eq : bs = m ++ [w] := (List.dropLast_append_getLast hbs_ne).symm
    have hm_one : ∀ x ∈ m, 1 ≤ x := fun x hx ↦ hbs_one x (by rw [hbs_eq]; simp [hx])
    have hw_one : 1 ≤ w := hbs_one w (List.getLast_mem hbs_ne)
    set P₀ : ℤ := GenContFract.continuantMatrix (b₀ :: bs) 0 1
    set Q₀ : ℤ := GenContFract.continuantMatrix (b₀ :: bs) 1 1
    have hQ₀ : Q₀ = GenContFract.continuant m := by
      dsimp [Q₀]; rw [hbs_eq]; exact GenContFract.continuantMatrix_one_one b₀ m w
    have hK_det : P * Q₀ - P₀ * Q = ε := by
      have h00 : GenContFract.continuantMatrix (b₀ :: bs) 0 0 = P := by
        rw [GenContFract.continuantMatrix_zero_zero]; exact hA_eq_P
      have h10 : GenContFract.continuantMatrix (b₀ :: bs) 1 0 = Q := by
        rw [GenContFract.continuantMatrix_one_zero]; exact hB_eq_Q
      have hdetM : (GenContFract.continuantMatrix (b₀ :: bs)).det = ε := by
        rw [GenContFract.det_continuantMatrix]; exact hdet_bs
      rw [Matrix.det_fin_two, h00, h10] at hdetM
      exact hdetM
    have hQ₀_pos : 0 < Q₀ := by rw [hQ₀]; exact GenContFract.continuant_pos hm_one
    have hQ₀_lt_Q : Q₀ < Q := by
      rw [hQ₀, ← hB_eq_Q]; dsimp [B]; rw [hbs_eq]
      by_cases hm : m = []
      · have hbs_w : bs = [w] := by rw [hbs_eq, hm, List.nil_append]
        have hQ_eq : GenContFract.continuant [w] = Q := by rw [← hbs_w]; exact hB_eq_Q
        rw [hm, List.nil_append, GenContFract.continuant_nil, GenContFract.continuant_singleton]
        rw [GenContFract.continuant_singleton] at hQ_eq
        omega
      · have hm_rev_ne : m.reverse ≠ [] := by simp [hm]
        have hm_rev_one : ∀ x ∈ m.reverse, 1 ≤ x := by simpa using hm_one
        rw [← GenContFract.continuant_reverse m, ← GenContFract.continuant_reverse (m ++ [w]),
          List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact GenContFract.continuant_lt_cons hw_one hm_rev_ne hm_rev_one
    have hcross : P * (Q₀ - Q') = Q * (P₀ - P') := by linarith [hK_det]
    obtain ⟨k, hk⟩ := hcopPQ.symm.dvd_of_dvd_mul_left ⟨P₀ - P', hcross⟩
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hkn | hkp
      · have : Q * k ≤ -Q := by nlinarith
        linarith
      · have : Q ≤ Q * k := by nlinarith
        linarith
    have hQ₀_eq : Q₀ = Q' := by rw [hk0, mul_zero] at hk; linarith
    have hP₀_eq : P₀ = P' := by
      rw [hQ₀_eq, sub_self, mul_zero] at hcross
      have : P₀ - P' = 0 := (mul_eq_zero.mp hcross.symm).resolve_left hQ0.ne'
      omega
    exact ⟨b₀, bs, hbs_one, hA_eq_P, hB_eq_Q, hP₀_eq, hQ₀_eq⟩

private theorem serret_forward_tail {α β : ℝ} (hα : Irrational α)
    (M : GL (Fin 2) ℤ) (hβ_eq : β = gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) α) :
    ∃ m n : ℕ, Dynamics.cfIter α m = Dynamics.cfIter β n := by
  -- Step 1: Flip the sign of `M` if necessary so the linear form `L = c α + d` is positive.
  have hden0 : ((M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * α +
      (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := gl2zAction_denom_ne_zero M hα
  obtain ⟨M₀, hM₀_pos, hβ_M₀⟩ : ∃ M₀ : GL (Fin 2) ℤ,
      0 < ((M₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * α + (M₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ∧
      β = gl2zAction (M₀ : Matrix (Fin 2) (Fin 2) ℤ) α := by
    rcases lt_or_gt_of_ne hden0 with hlt | hgt
    · refine ⟨-M, ?_, ?_⟩
      · change 0 < ((-M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * α +
            (-M : Matrix (Fin 2) (Fin 2) ℤ) 1 1
        simp only [Matrix.neg_apply, Int.cast_neg]; linarith
      · change β = gl2zAction (-(M : Matrix (Fin 2) (Fin 2) ℤ)) α
        rw [gl2zAction_neg, hβ_eq]
    · exact ⟨M, hgt, hβ_eq⟩
  -- Step 2: Compose `M₀` with a sufficiently deep convergent matrix `C` of `α`.
  set c : ℤ := (M₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set L : ℝ := (c : ℝ) * α + ((M₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((2 * |(c : ℝ)| + 2) / L) one_lt_two
  have hmL : 2 * |(c : ℝ)| + 2 < (2 : ℝ) ^ m * L := by
    have := (div_lt_iff₀ hM₀_pos).mp hm; linarith
  set n : ℕ := 2 * m + 2
  set C : GL (Fin 2) ℤ := convTailMatrix hα n
  set N : GL (Fin 2) ℤ := M₀ * C
  set ξ : ℝ := Dynamics.cfIter α (n + 1)
  have hξ1 : 1 < ξ := Dynamics.one_lt_cfIter_succ hα n
  have hξ_irr : Irrational ξ := Dynamics.irrational_cfIter hα (n + 1)
  have hβ_N : β = gl2zAction (N : Matrix (Fin 2) (Fin 2) ℤ) ξ := by
    rw [hβ_M₀, self_eq_gl2zAction_convTailMatrix hα n, ← gl2zAction_mul M₀ C hξ_irr]
  set P : ℤ := (N : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set P' : ℤ := (N : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set Q : ℤ := (N : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set Q' : ℤ := (N : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hdetN : P * Q' - P' * Q = 1 ∨ P * Q' - P' * Q = -1 := by
    have hunit : IsUnit (N : Matrix (Fin 2) (Fin 2) ℤ).det :=
      Matrix.isUnit_det_of_invertible (N : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Matrix.det_fin_two] at hunit; exact Int.isUnit_iff.mp hunit
  -- Step 3: Show `0 < Q' < Q` using convergent error bounds and exponential denominator growth.
  have herr : ∀ k : ℕ,
      |(PaperLib.Dynamics.convNum α k : ℝ) - (Dynamics.convDen α k : ℝ) * α| < 1 := by
    intro k
    rw [abs_sub_comm, ← PaperLib.Dynamics.cfApproxDist_def]
    have hlt := PaperLib.Dynamics.cfApproxDist_lt_one_div_convDen hα k
    have h1 : (1 : ℝ) ≤ (Dynamics.convDen α (k + 1) : ℝ) := by
      exact_mod_cast Dynamics.one_le_convDen hα (k + 1)
    have h2 : 1 / (Dynamics.convDen α (k + 1) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
    linarith
  have hq_2m : (2 : ℝ) ^ m ≤ (Dynamics.convDen α (2 * m) : ℝ) := by
    have hle := PaperLib.Dynamics.two_pow_mul_convDen_le hα 0 m
    rw [Dynamics.convDen_zero, mul_one, zero_add] at hle; exact_mod_cast hle
  have hq_2m1 : (2 : ℝ) ^ m ≤ (Dynamics.convDen α (2 * m + 1) : ℝ) := by
    have hle : (Dynamics.convDen α (2 * m) : ℝ) ≤ (Dynamics.convDen α (2 * m + 1) : ℝ) := by
      exact_mod_cast PaperLib.Dynamics.convDen_le_succ hα (2 * m)
    linarith
  have hC00 : (C : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = PaperLib.Dynamics.convNum α n := rfl
  have hC10 : (C : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (Dynamics.convDen α n : ℤ) := rfl
  have hC01 : (C : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = PaperLib.Dynamics.convNum α (2 * m + 1) := by
    change PaperLib.Dynamics.convNumPred α n = PaperLib.Dynamics.convNum α (2 * m + 1)
    exact PaperLib.Dynamics.convNumPred_succ α (2 * m + 1)
  have hC11 : (C : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (Dynamics.convDen α (2 * m + 1) : ℤ) := by
    change (Dynamics.convDenPred α n : ℤ) = (Dynamics.convDen α (2 * m + 1) : ℤ)
    exact congrArg (Nat.cast (R := ℤ)) (Dynamics.convDenPred_succ α (2 * m + 1))
  have hQZ : Q = c * PaperLib.Dynamics.convNum α n +
      (M₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (Dynamics.convDen α n : ℤ) := by
    change ((M₀ : Matrix (Fin 2) (Fin 2) ℤ) * (C : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hC00, hC10]
  have hQ'Z : Q' = c * PaperLib.Dynamics.convNum α (2 * m + 1) +
      (M₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (Dynamics.convDen α (2 * m + 1) : ℤ) := by
    change ((M₀ : Matrix (Fin 2) (Fin 2) ℤ) * (C : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hC01, hC11]
  have hQ'_eq : (Q' : ℝ) = (Dynamics.convDen α (2 * m + 1) : ℝ) * L +
      (c : ℝ) * ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) -
        (Dynamics.convDen α (2 * m + 1) : ℝ) * α) := by
    rw [hQ'Z]; push_cast; dsimp [L]; ring
  have hQ_sub_Q'_eq : (Q : ℝ) - (Q' : ℝ) =
      ((Dynamics.convDen α n : ℝ) - (Dynamics.convDen α (2 * m + 1) : ℝ)) * L +
        (c : ℝ) * (((PaperLib.Dynamics.convNum α n : ℝ) - (Dynamics.convDen α n : ℝ) * α) -
          ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) -
            (Dynamics.convDen α (2 * m + 1) : ℝ) * α)) := by
    rw [hQZ, hQ'Z]; push_cast; dsimp [L]; ring
  have hdiff_den : (2 : ℝ) ^ m ≤
      (Dynamics.convDen α n : ℝ) - (Dynamics.convDen α (2 * m + 1) : ℝ) := by
    have hrec : Dynamics.convDen α n =
        Dynamics.cfPartQuotNat α (2 * m + 2) * Dynamics.convDen α (2 * m + 1) +
          Dynamics.convDen α (2 * m) := Dynamics.convDen_add_two α (2 * m)
    have ha1 : 1 ≤ Dynamics.cfPartQuotNat α (2 * m + 2) :=
      Dynamics.one_le_cfPartQuotNat_succ hα (2 * m + 1)
    have hleR : (Dynamics.convDen α (2 * m) : ℝ) + (Dynamics.convDen α (2 * m + 1) : ℝ) ≤
        (Dynamics.convDen α n : ℝ) := by exact_mod_cast (by rw [hrec]; nlinarith :
      Dynamics.convDen α (2 * m) + Dynamics.convDen α (2 * m + 1) ≤ Dynamics.convDen α n)
    linarith
  have hc_err1 : |(c : ℝ) * ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) -
      (Dynamics.convDen α (2 * m + 1) : ℝ) * α)| ≤ |(c : ℝ)| := by
    rw [abs_mul]
    calc
      |(c : ℝ)| * |(PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) -
          (Dynamics.convDen α (2 * m + 1) : ℝ) * α|
        ≤ |(c : ℝ)| * 1 := mul_le_mul_of_nonneg_left (herr (2 * m + 1)).le (abs_nonneg _)
      _ = |(c : ℝ)| := mul_one _
  have hc_err2 : |(c : ℝ) *
      (((PaperLib.Dynamics.convNum α n : ℝ) - (Dynamics.convDen α n : ℝ) * α) -
        ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) -
          (Dynamics.convDen α (2 * m + 1) : ℝ) * α))| ≤ 2 * |(c : ℝ)| := by
    rw [abs_mul]
    have htri : |((PaperLib.Dynamics.convNum α n : ℝ) - (Dynamics.convDen α n : ℝ) * α) -
        ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) -
          (Dynamics.convDen α (2 * m + 1) : ℝ) * α)| ≤ 2 := by
      have := abs_sub ((PaperLib.Dynamics.convNum α n : ℝ) - (Dynamics.convDen α n : ℝ) * α)
        ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) - (Dynamics.convDen α (2 * m + 1) : ℝ) * α)
      linarith [herr n, herr (2 * m + 1)]
    calc
      |(c : ℝ)| * |((PaperLib.Dynamics.convNum α n : ℝ) - (Dynamics.convDen α n : ℝ) * α) -
          ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) -
            (Dynamics.convDen α (2 * m + 1) : ℝ) * α)|
        ≤ |(c : ℝ)| * 2 := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = 2 * |(c : ℝ)| := mul_comm _ _
  have hQ'_pos_R : (0 : ℝ) < (Q' : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hq_2m1 hM₀_pos.le
    linarith [neg_abs_le ((c : ℝ) * ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) -
      (Dynamics.convDen α (2 * m + 1) : ℝ) * α)), abs_nonneg (c : ℝ)]
  have hQ_sub_pos_R : (0 : ℝ) < (Q : ℝ) - (Q' : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hdiff_den hM₀_pos.le
    linarith [neg_abs_le ((c : ℝ) * (((PaperLib.Dynamics.convNum α n : ℝ) -
      (Dynamics.convDen α n : ℝ) * α) -
      ((PaperLib.Dynamics.convNum α (2 * m + 1) : ℝ) - (Dynamics.convDen α (2 * m + 1) : ℝ) * α)))]
  have hQ' : 0 < Q' := by exact_mod_cast hQ'_pos_R
  have hQ'Q : Q' < Q := by exact_mod_cast (by linarith : (Q' : ℝ) < (Q : ℝ))
  -- Step 4: Identify `N` with a continuant matrix and peel off its partial quotients.
  obtain ⟨b₀, bs, hbs_one, hP, hQ, hP', hQ'⟩ :=
    exists_continuant_eq_of_coprime hQ' hQ'Q hdetN
  have hmat_eq : (N : Matrix (Fin 2) (Fin 2) ℤ) = GenContFract.continuantMatrix (b₀ :: bs) := by
    ext i j
    fin_cases i <;> fin_cases j
    · change P = GenContFract.continuantMatrix (b₀ :: bs) 0 0
      rw [GenContFract.continuantMatrix_zero_zero, hP]
    · change P' = GenContFract.continuantMatrix (b₀ :: bs) 0 1; rw [hP']
    · change Q = GenContFract.continuantMatrix (b₀ :: bs) 1 0
      rw [GenContFract.continuantMatrix_one_zero, hQ]
    · change Q' = GenContFract.continuantMatrix (b₀ :: bs) 1 1; rw [hQ']
  have hβ_cont : β = gl2zAction (GenContFract.continuantMatrix (b₀ :: bs)) ξ := by
    rw [← hmat_eq, hβ_N]
  have hiter_eq := cfIter_gl2zAction_continuantMatrix_cons b₀ bs hbs_one hξ1 hξ_irr
  rw [← hβ_cont] at hiter_eq
  exact ⟨n + 1, bs.length + 1, hiter_eq.symm⟩

/-- Equivalence between identical continued-fraction partial-quotient tails and colliding
`Dynamics.cfIter` orbits for irrational numbers. -/
theorem sameContinuedTail_iff_sameCfIter {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) :
    (∃ m n : ℕ, ∀ k : ℕ, Dynamics.cfPartQuot α (m + k) = Dynamics.cfPartQuot β (n + k)) ↔
      ∃ m n : ℕ, Dynamics.cfIter α m = Dynamics.cfIter β n := by
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, Dynamics.eq_of_cfPartQuot_eq (Dynamics.irrational_cfIter hα m)
      (Dynamics.irrational_cfIter hβ n) fun k ↦ ?_⟩
    rw [← Dynamics.cfPartQuot_add α m k, ← Dynamics.cfPartQuot_add β n k]
    exact h k
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, fun k ↦ ?_⟩
    rw [Dynamics.cfPartQuot_add α m k, Dynamics.cfPartQuot_add β n k, h]

/-- **Serret's Theorem (tail-iterate form)**: two irrational real numbers lie in the same
`GL (Fin 2) ℤ`-orbit under `gl2zAction` if and only if their `Dynamics.cfIter` orbits intersect. -/
theorem serretTheorem_gl2zOrbit_iff_sameCfIter {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) :
    (∃ M : GL (Fin 2) ℤ, β = gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) α) ↔
      ∃ m n : ℕ, Dynamics.cfIter α m = Dynamics.cfIter β n := by
  constructor
  · rintro ⟨M, hβ_eq⟩
    exact serret_forward_tail hα M hβ_eq
  · rintro ⟨m, n, hiter⟩
    obtain ⟨U, hα_eq⟩ := self_eq_gl2zAction_cfIter hα m
    obtain ⟨V, hβ_eq⟩ := self_eq_gl2zAction_cfIter hβ n
    have hξ_irr : Irrational (Dynamics.cfIter α m) := Dynamics.irrational_cfIter hα m
    have hξ_eq : Dynamics.cfIter α m =
        gl2zAction ((U⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) α :=
      (gl2zAction_inv_eq_iff U hξ_irr hα).mp hα_eq
    refine ⟨V * U⁻¹, ?_⟩
    rw [gl2zAction_mul V U⁻¹ hα, ← hξ_eq, hiter, ← hβ_eq]

end PaperLib.NumberTheory.ContinuedFractions
