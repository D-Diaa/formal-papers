/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.IsLocalHomeomorph

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Covering.Proper
import PaperLib.Geometry.RealAlgebraic.BivariateIrreducibility

/-!
# Connectedness of Punctured Irreducible Complex Plane Curves

This module proves that for any irreducible bivariate complex polynomial
`g : MvPolynomial (Fin 2) ℂ` with `MvPolynomial.pderiv 1 g ≠ 0` and any finite set `T ⊆ ℂ`,
there exists a finite set `F ⊇ T` such that the punctured plane curve
`{w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∉ F}` is connected and has nonvanishing
vertical partial derivative at every point, under standard Lean axioms.

## Main results

* `PaperLib.RealAlgebraic.hasStrictFDerivAt_eval_mvPolynomial`,
  `PaperLib.RealAlgebraic.continuous_eval_mvPolynomial`: strict Fréchet differentiability and
  continuity of bivariate complex polynomial evaluation.
* `PaperLib.RealAlgebraic.exists_openPartialHomeomorph_of_pderiv_ne_zero`: local implicit
  holomorphic chart on a complex plane curve where `∂₁ g ≠ 0`.
* `PaperLib.RealAlgebraic.norm_leadingCoeff_mul_root_le`: Cauchy root bound with leading
  coefficient.
* `PaperLib.RealAlgebraic.exists_finite_bad_u_isConnected_complexPlaneCurve`: existence of a
  finite bad set `F ⊇ T` whose complement in the zero locus of an irreducible bivariate complex
  polynomial is connected and nonsingular in the second variable.

## References

* A. Białynicki-Birula and M. Rosenlicht, *Injective morphisms of real algebraic varieties*,
  Proc. Amer. Math. Soc. **13** (1962), 200–203.
* R. J. Walker, *Algebraic Curves*, Princeton Univ. Press, 1950.
-/

namespace PaperLib.RealAlgebraic

open Polynomial

public section

/-! ### Connectedness of punctured irreducible complex plane curves -/

theorem hasStrictFDerivAt_eval_mvPolynomial (p : MvPolynomial (Fin 2) ℂ) (w : ℂ × ℂ) :
    HasStrictFDerivAt (fun z : ℂ × ℂ => MvPolynomial.eval ![z.1, z.2] p)
      ((MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 p)) •
          ContinuousLinearMap.fst ℂ ℂ ℂ +
        (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 p)) •
          ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasStrictFDerivAt_const c w
  | add p q hp hq =>
    have hL : (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 (p + q))) •
          ContinuousLinearMap.fst ℂ ℂ ℂ +
        (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 (p + q))) •
          ContinuousLinearMap.snd ℂ ℂ ℂ =
        ((MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 p)) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 p)) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) +
        ((MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 q)) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 q)) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) := by
      apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp; ring
    have hf : (fun z : ℂ × ℂ => MvPolynomial.eval ![z.1, z.2] (p + q)) =
        fun z => MvPolynomial.eval ![z.1, z.2] p + MvPolynomial.eval ![z.1, z.2] q := by
      ext z; simp
    rw [hf, hL]; exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hf : (fun z : ℂ × ℂ => MvPolynomial.eval ![z.1, z.2] (p * MvPolynomial.X 0)) =
          fun z : ℂ × ℂ => MvPolynomial.eval ![z.1, z.2] p * (ContinuousLinearMap.fst ℂ ℂ ℂ z) := by
        ext z; simp
      have hL : (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0))) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ =
          (MvPolynomial.eval ![w.1, w.2] p) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            w.1 • ((MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 p)) •
                ContinuousLinearMap.fst ℂ ℂ ℂ +
              (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 p)) •
                ContinuousLinearMap.snd ℂ ℂ ℂ) := by
        apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, h01]
        ring
      change HasStrictFDerivAt (fun z : ℂ × ℂ => MvPolynomial.eval ![z.1,
        z.2] (p * MvPolynomial.X 0))
        ((MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0))) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) w
      rw [hf, hL]
      exact hp.mul (ContinuousLinearMap.hasStrictFDerivAt (ContinuousLinearMap.fst ℂ ℂ ℂ))
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hf : (fun z : ℂ × ℂ => MvPolynomial.eval ![z.1, z.2] (p * MvPolynomial.X 1)) =
          fun z : ℂ × ℂ => MvPolynomial.eval ![z.1, z.2] p * (ContinuousLinearMap.snd ℂ ℂ ℂ z) := by
        ext z; simp
      have hL : (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1))) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ =
          (MvPolynomial.eval ![w.1, w.2] p) • ContinuousLinearMap.snd ℂ ℂ ℂ +
            w.2 • ((MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 p)) •
                ContinuousLinearMap.fst ℂ ℂ ℂ +
              (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 p)) •
                ContinuousLinearMap.snd ℂ ℂ ℂ) := by
        apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, h10]
        ring
      change HasStrictFDerivAt (fun z : ℂ × ℂ => MvPolynomial.eval ![z.1,
        z.2] (p * MvPolynomial.X 1))
        ((MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1))) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) w
      rw [hf, hL]
      exact hp.mul (ContinuousLinearMap.hasStrictFDerivAt (ContinuousLinearMap.snd ℂ ℂ ℂ))

theorem continuous_eval_mvPolynomial (p : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun z : ℂ × ℂ => MvPolynomial.eval ![z.1, z.2] p) :=
  continuous_iff_continuousAt.mpr fun w =>
    (hasStrictFDerivAt_eval_mvPolynomial p w).continuousAt

theorem exists_openPartialHomeomorph_of_pderiv_ne_zero
    (g : MvPolynomial (Fin 2) ℂ) (w₀ : ℂ × ℂ)
    (hw₀ : MvPolynomial.eval ![w₀.1, w₀.2] g = 0)
    (hb : MvPolynomial.eval ![w₀.1, w₀.2] (MvPolynomial.pderiv 1 g) ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      w₀ ∈ φ.source ∧ (w₀.1, (0 : ℂ)) ∈ φ.target ∧
      (∀ z ∈ φ.source, φ z = (z.1, MvPolynomial.eval ![z.1, z.2] g)) ∧
      φ.symm (w₀.1, 0) = w₀ ∧
      DifferentiableAt ℂ (fun u : ℂ => (φ.symm (u, 0)).2) w₀.1 := by
  let a := MvPolynomial.eval ![w₀.1, w₀.2] (MvPolynomial.pderiv 0 g)
  let b := MvPolynomial.eval ![w₀.1, w₀.2] (MvPolynomial.pderiv 1 g)
  let L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun z => (z.1, a * z.1 + b * z.2)
      invFun := fun z => (z.1, b⁻¹ * (z.2 - a * z.1))
      map_add' := fun x y => Prod.ext rfl (by simp; ring)
      map_smul' := fun c x => Prod.ext rfl (by simp; ring)
      left_inv := fun ⟨x, y⟩ => Prod.ext rfl (by
        change b⁻¹ * (a * x + b * y - a * x) = y
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ hb])
      right_inv := fun ⟨x, y⟩ => Prod.ext rfl (by
        change a * x + b * (b⁻¹ * (y - a * x)) = y
        rw [mul_inv_cancel_left₀ hb, add_sub_cancel])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Φ : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, MvPolynomial.eval ![z.1, z.2] g)
  have hΦ : HasStrictFDerivAt Φ (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) w₀ := by
    have hL : (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) =
        (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
          (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ) := by
      apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; ext <;> simp [L]
    rw [hL]
    exact (ContinuousLinearMap.hasStrictFDerivAt (ContinuousLinearMap.fst ℂ ℂ ℂ)).prodMk
      (hasStrictFDerivAt_eval_mvPolynomial g w₀)
  let φ := hΦ.toOpenPartialHomeomorph Φ
  have hsrc : w₀ ∈ φ.source := hΦ.mem_toOpenPartialHomeomorph_source
  have hΦw₀ : Φ w₀ = (w₀.1, 0) := Prod.ext rfl hw₀
  have htgt : (w₀.1, (0 : ℂ)) ∈ φ.target :=
    hΦw₀ ▸ hΦ.image_mem_toOpenPartialHomeomorph_target
  have hsymm_w₀ : φ.symm (w₀.1, 0) = w₀ := hΦw₀ ▸ φ.left_inv hsrc
  have hdiff_symm : DifferentiableAt ℂ φ.symm (w₀.1, 0) := by
    rw [← hΦw₀, ← hΦ.localInverse_def]
    exact hΦ.to_localInverse.differentiableAt
  have hdiff_sec : DifferentiableAt ℂ (fun u : ℂ => (φ.symm (u, 0)).2) w₀.1 :=
    differentiableAt_snd.comp w₀.1
      (hdiff_symm.comp w₀.1 (differentiableAt_id.prodMk (differentiableAt_const 0)))
  exact ⟨φ, hsrc, htgt, fun _ _ => rfl, hsymm_w₀, hdiff_sec⟩

private lemma norm_eval_poly_le (p : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, ‖p.eval u‖ ≤ C * (1 + ‖u‖) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun u => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u ^ i‖
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i * u ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * ‖u‖ ^ i := by simp
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * (1 + ‖u‖) ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (pow_le_pow_left₀ (norm_nonneg u) (by linarith) i).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg u])
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * (1 + ‖u‖) ^ p.natDegree :=
        (Finset.sum_mul _ _ _).symm

theorem norm_leadingCoeff_mul_root_le {P : Polynomial ℂ} (hP : P ≠ 0) {v : ℂ}
    (hv : P.eval v = 0) :
    ‖P.leadingCoeff * v‖ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖ := by
  by_cases hdeg : P.natDegree = 0
  · exfalso
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have ha0 : a ≠ 0 := fun h0 => hP (by rw [← ha, h0, map_zero])
    rw [← ha, Polynomial.eval_C] at hv
    exact ha0 hv
  · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero hdeg
    by_cases hv1 : ‖v‖ ≤ 1
    · calc ‖P.leadingCoeff * v‖ = ‖P.leadingCoeff‖ * ‖v‖ := norm_mul _ _
        _ ≤ ‖P.coeff P.natDegree‖ := by
            rw [Polynomial.leadingCoeff]; nlinarith [norm_nonneg (P.coeff P.natDegree)]
        _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖ :=
            Finset.single_le_sum (f := fun j => ‖P.coeff j‖) (fun _ _ => norm_nonneg _)
              (Finset.mem_range.mpr (Nat.lt_succ_self _))
    · push Not at hv1
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hv
      have heq : P.leadingCoeff * v ^ P.natDegree =
          -(∑ j ∈ Finset.range P.natDegree, P.coeff j * v ^ j) := by
        rw [Polynomial.leadingCoeff]; exact eq_neg_of_add_eq_zero_right hv
      have hle : ‖P.leadingCoeff‖ * ‖v‖ ^ P.natDegree ≤
          (∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖) * ‖v‖ ^ (P.natDegree - 1) := by
        calc ‖P.leadingCoeff‖ * ‖v‖ ^ P.natDegree
            = ‖-(∑ j ∈ Finset.range P.natDegree, P.coeff j * v ^ j)‖ := by
              rw [← heq, norm_mul, norm_pow]
          _ ≤ ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖ * ‖v‖ ^ j := by
              rw [norm_neg]
              have := norm_sum_le (Finset.range P.natDegree) (fun j => P.coeff j * v ^ j)
              simpa only [norm_mul, norm_pow] using this
          _ ≤ ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖ * ‖v‖ ^ (P.natDegree - 1) :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hv1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
                (norm_nonneg _)
          _ = (∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖) * ‖v‖ ^ (P.natDegree - 1) :=
              (Finset.sum_mul _ _ _).symm
      have hpow : ‖v‖ ^ P.natDegree = ‖v‖ * ‖v‖ ^ (P.natDegree - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hpow, ← mul_assoc] at hle
      have hle' := le_of_mul_le_mul_right hle (pow_pos (lt_trans zero_lt_one hv1) _)
      rw [norm_mul, Finset.sum_range_succ]
      linarith [norm_nonneg (P.coeff P.natDegree)]

private lemma norm_coeff_prod_linear_le (s : Finset ℂ) (a : ℂ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ‖a‖ ≤ B) (hs : ∀ v ∈ s, ‖a * v‖ ≤ B) :
    ∀ j, ‖(∏ v ∈ s, (Polynomial.C a * Polynomial.X - Polynomial.C (a * v))).coeff j‖ ≤
      (2 * B) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert v s hv ih =>
    intro j
    rw [Finset.prod_insert hv, Finset.card_insert_of_notMem hv, pow_succ']
    have hs' : ∀ w ∈ s, ‖a * w‖ ≤ B := fun w hw => hs w (Finset.mem_insert_of_mem hw)
    let Q := ∏ w ∈ s, (Polynomial.C a * Polynomial.X - Polynomial.C (a * w))
    have hcoeff : ((Polynomial.C a * Polynomial.X - Polynomial.C (a * v)) * Q).coeff j =
        (if j = 0 then 0 else a * Q.coeff (j - 1)) - a * v * Q.coeff j := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
      congr 1
      cases j with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Polynomial.coeff_X_mul]
    rw [hcoeff]
    have h1 : ‖if j = 0 then (0 : ℂ) else a * Q.coeff (j - 1)‖ ≤ B * (2 * B) ^ s.card := by
      split_ifs
      · simp only [norm_zero]; positivity
      · rw [norm_mul]; exact mul_le_mul ha (ih hs' (j - 1)) (norm_nonneg _) hB
    have h2 : ‖a * v * Q.coeff j‖ ≤ B * (2 * B) ^ s.card := by
      rw [norm_mul]
      exact mul_le_mul (hs v (Finset.mem_insert_self v s)) (ih hs' j) (norm_nonneg _) hB
    linarith [norm_sub_le (if j = 0 then (0 : ℂ) else a * Q.coeff (j - 1)) (a * v * Q.coeff j)]

private lemma differentiableAt_coeff_prod_linear {α : Type*} (s : Finset α)
    {a : ℂ → ℂ} {r : α → ℂ → ℂ} {u₀ : ℂ}
    (ha : DifferentiableAt ℂ a u₀) (hr : ∀ i ∈ s, DifferentiableAt ℂ (r i) u₀) :
    ∀ j, DifferentiableAt ℂ
      (fun u => (∏ i ∈ s, (Polynomial.C (a u) * Polynomial.X -
        Polynomial.C (a u * r i u))).coeff j) u₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert i s hi ih =>
    intro j
    have hr' : ∀ k ∈ s, DifferentiableAt ℂ (r k) u₀ :=
      fun k hk => hr k (Finset.mem_insert_of_mem hk)
    let Q : ℂ → Polynomial ℂ :=
      fun u => ∏ k ∈ s, (Polynomial.C (a u) * Polynomial.X - Polynomial.C (a u * r k u))
    have heq : (fun u => (∏ k ∈ insert i s, (Polynomial.C (a u) * Polynomial.X -
        Polynomial.C (a u * r k u))).coeff j) =
        fun u => (if j = 0 then 0 else a u * (Q u).coeff (j - 1)) -
          a u * r i u * (Q u).coeff j := by
      ext u
      rw [Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        mul_assoc, Polynomial.coeff_C_mul]
      congr 1
      cases j with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Polynomial.coeff_X_mul]
    rw [heq]
    have h1 : DifferentiableAt ℂ
        (fun u => if j = 0 then (0 : ℂ) else a u * (Q u).coeff (j - 1)) u₀ := by
      split_ifs
      · exact differentiableAt_const 0
      · exact ha.mul (ih hr' (j - 1))
    exact h1.sub ((ha.mul (hr i (Finset.mem_insert_self i s))).mul (ih hr' j))

private lemma exists_entire_eqOn_of_differentiableOn_compl_finite
    {F : Set ℂ} (hF : F.Finite) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Fᶜ)
    (hbdd : ∀ a ∈ F, ∃ r > 0, ∃ C : ℝ, ∀ z ∈ Metric.ball a r ∩ Fᶜ, ‖f z‖ ≤ C) :
    ∃ f_ext : ℂ → ℂ, Differentiable ℂ f_ext ∧ Set.EqOn f_ext f Fᶜ := by
  classical
  refine Set.Finite.induction_on F hF (motive := fun S _ =>
    ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f Sᶜ →
      (∀ a ∈ S, ∃ r > 0, ∃ C : ℝ, ∀ z ∈ Metric.ball a r ∩ Sᶜ, ‖f z‖ ≤ C) →
      ∃ f_ext : ℂ → ℂ, Differentiable ℂ f_ext ∧ Set.EqOn f_ext f Sᶜ)
    (fun {f} hf _ => ⟨f, differentiableOn_univ.mp (by simpa using hf), fun _ _ => rfl⟩)
    (fun {a s} has hs ih {f} hf hbdd => ?_) hf hbdd
  obtain ⟨r, hr_pos, C, hC⟩ := hbdd a (Set.mem_insert a s)
  have hs_open : IsOpen sᶜ := hs.isClosed.isOpen_compl
  obtain ⟨r', hr'_pos, hr'⟩ := Metric.isOpen_iff.mp hs_open a has
  let δ := min r r'
  have hδ_pos : 0 < δ := lt_min hr_pos hr'_pos
  have hci : (insert a s)ᶜ = sᶜ \ {a} := by ext x; simp [and_comm]
  have hball_diff : Metric.ball a δ \ {a} ⊆ (insert a s)ᶜ := fun z ⟨hzb, hza⟩ => by
    rw [hci]
    exact ⟨hr' (Metric.ball_subset_ball (min_le_right r r') hzb), hza⟩
  have hbdd_ball : BddAbove (norm ∘ f '' (Metric.ball a δ \ {a})) :=
    ⟨C, by
      rintro _ ⟨z, hz, rfl⟩
      exact hC z ⟨Metric.ball_subset_ball (min_le_left r r') hz.1, hball_diff hz⟩⟩
  let f₁ : ℂ → ℂ := Function.update f a (Filter.limUnder (nhdsWithin a {a}ᶜ) f)
  have hf₁_ball : DifferentiableOn ℂ f₁ (Metric.ball a δ) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds a hδ_pos) (hf.mono hball_diff) hbdd_ball
  have hf₁_compl : DifferentiableOn ℂ f₁ sᶜ := by
    intro z hz
    by_cases hza : z = a
    · subst hza
      exact (hf₁_ball.differentiableAt (Metric.ball_mem_nhds z hδ_pos)).differentiableWithinAt
    · have hdiff_f : DifferentiableAt ℂ f z :=
        hf.differentiableAt (Filter.mem_of_superset
          ((hs_open.sdiff isClosed_singleton).mem_nhds ⟨hz, hza⟩) (by rw [hci]))
      have heq : f₁ =ᶠ[nhds z] f := by
        filter_upwards [(isClosed_singleton.isOpen_compl).mem_nhds hza] with w hw
        exact Function.update_of_ne hw _ f
      exact (hdiff_f.congr_of_eventuallyEq heq).differentiableWithinAt
  have hbdd₁ : ∀ b ∈ s, ∃ r₁ > 0, ∃ C₁ : ℝ, ∀ z ∈ Metric.ball b r₁ ∩ sᶜ, ‖f₁ z‖ ≤ C₁ := by
    intro b hb
    obtain ⟨rb, hrb_pos, Cb, hCb⟩ := hbdd b (Set.mem_insert_of_mem a hb)
    refine ⟨min rb (dist b a), lt_min hrb_pos (dist_pos.mpr fun h => has (h ▸ hb)), Cb,
      fun z ⟨hzb, hzs⟩ => ?_⟩
    have hza : z ≠ a := fun h =>
      lt_irrefl (dist b a) (lt_of_lt_of_le (h ▸ Metric.mem_ball'.mp hzb) (min_le_right _ _))
    rw [show f₁ z = f z from Function.update_of_ne hza _ f]
    exact hCb z ⟨Metric.ball_subset_ball (min_le_left _ _) hzb, by
      rw [hci]; exact ⟨hzs, hza⟩⟩
  obtain ⟨f_ext, hf_ext, heq_s⟩ := ih hf₁_compl hbdd₁
  exact ⟨f_ext, hf_ext, fun z hz => by
    rw [hci] at hz
    rw [heq_s hz.1]
    exact Function.update_of_ne hz.2 _ f⟩

private lemma exists_poly_eqOn_of_differentiableOn_compl_finite_polyBound
    {F : Set ℂ} (hF : F.Finite) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Fᶜ)
    {M : ℝ} (hM : 0 ≤ M) (N : ℕ)
    (hbound : ∀ u ∈ Fᶜ, ‖f u‖ ≤ M * (1 + ‖u‖) ^ N) :
    ∃ P : Polynomial ℂ, ∀ u ∈ Fᶜ, P.eval u = f u := by
  have hbdd : ∀ a ∈ F, ∃ r > 0, ∃ C : ℝ, ∀ z ∈ Metric.ball a r ∩ Fᶜ, ‖f z‖ ≤ C := by
    intro a _
    refine ⟨1, zero_lt_one, M * (1 + (‖a‖ + 1)) ^ N, fun z ⟨hzb, hzf⟩ => ?_⟩
    have hz_norm : ‖z‖ ≤ ‖a‖ + 1 := by
      have hd : dist z a < 1 := Metric.mem_ball.mp hzb
      have := norm_sub_norm_le z a; rw [← dist_eq_norm] at this; linarith
    exact (hbound z hzf).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [norm_nonneg z]) (by linarith) N) hM)
  obtain ⟨f_ext, hf_ext, heq⟩ := exists_entire_eqOn_of_differentiableOn_compl_finite hF hf hbdd
  obtain ⟨R, hR⟩ := hF.isBounded.subset_closedBall (0 : ℂ)
  let R₀ := max R 1
  have hbigO : f_ext =O[Bornology.cobounded ℂ] (fun z : ℂ => z ^ N) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨M * 2 ^ N, Filter.eventually_iff_exists_mem.mpr
      ⟨(Metric.closedBall (0 : ℂ) R₀)ᶜ, Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R₀),
        fun z hz => ?_⟩⟩
    have hnorm_gt : R₀ < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hz_compl : z ∈ Fᶜ := fun hzF => by
      have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hzF
      linarith [le_max_left R 1]
    have h1_le : 1 ≤ ‖z‖ := le_trans (le_max_right R 1) hnorm_gt.le
    rw [heq hz_compl, norm_pow]
    calc ‖f z‖ ≤ M * (1 + ‖z‖) ^ N := hbound z hz_compl
      _ ≤ M * (2 * ‖z‖) ^ N := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [norm_nonneg z]) (by linarith) N) hM
      _ = M * 2 ^ N * ‖z‖ ^ N := by rw [mul_pow]; ring
  obtain ⟨P, -, hP⟩ := hf_ext.exists_eq_polynomial_eval_of_isBigO_pow hbigO
  exact ⟨P, fun u hu => by rw [← heq hu, hP]⟩

private lemma monic_and_natDegree_prod_X_sub_C (S : Finset ℂ) :
    (∏ v ∈ S, (Polynomial.X - Polynomial.C v)).Monic ∧
      (∏ v ∈ S, (Polynomial.X - Polynomial.C v)).natDegree = S.card :=
  ⟨Polynomial.monic_prod_of_monic S _ fun v _ => Polynomial.monic_X_sub_C v, by
    rw [Polynomial.natDegree_prod_of_monic S (fun v => Polynomial.X - Polynomial.C v)
      fun v _ => Polynomial.monic_X_sub_C v]
    simp⟩

private lemma isLocalHomeomorphOn_proj_clopen
    {g : MvPolynomial (Fin 2) ℂ} {F : Set ℂ} (hU_open : IsOpen Fᶜ)
    (hpderiv : ∀ w : ℂ × ℂ, MvPolynomial.eval ![w.1, w.2] g = 0 → w.1 ∈ Fᶜ →
      MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 g) ≠ 0)
    {Ω V₁ : Set (ℂ × ℂ)} (hV₁ : IsOpen V₁)
    (hΩ_eq₁ : Ω = {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∈ Fᶜ} ∩ V₁) :
    IsLocalHomeomorphOn (fun w : Ω => w.1.1) ((fun w : Ω => w.1.1) ⁻¹' Fᶜ) := by
  classical
  let pair0 : ℂ → ℂ × ℂ := fun z => (z, (0 : ℂ))
  have hpair0_cont : Continuous pair0 := continuous_id.prodMk continuous_const
  intro w _
  have hw : (w : ℂ × ℂ) ∈ {z : ℂ × ℂ | MvPolynomial.eval ![z.1, z.2] g = 0 ∧ z.1 ∈ Fᶜ} ∩ V₁ :=
    hΩ_eq₁ ▸ w.2
  obtain ⟨φ, hsrc, htgt, hcoe, hsymm_w, -⟩ :=
    exists_openPartialHomeomorph_of_pderiv_ne_zero g w.1 hw.1.1 (hpderiv w.1 hw.1.1 hw.1.2)
  let T_base : Set ℂ := {u ∈ Fᶜ | pair0 u ∈ φ.target ∧ φ.symm (pair0 u) ∈ V₁}
  have hT_open : IsOpen T_base := by
    have h1 : IsOpen {u : ℂ | pair0 u ∈ φ.target} := φ.open_target.preimage hpair0_cont
    have h2 : IsOpen {u : ℂ | pair0 u ∈ φ.target ∧ φ.symm (pair0 u) ∈ V₁} := by
      rw [isOpen_iff_mem_nhds]
      intro u ⟨hut, huv⟩
      have hcont : ContinuousAt (φ.symm ∘ pair0) u :=
        (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hut)).comp
          hpair0_cont.continuousAt
      exact Filter.inter_mem (h1.mem_nhds hut) (hcont.preimage_mem_nhds (hV₁.mem_nhds huv))
    exact hU_open.inter h2
  have hw_base : w.1.1 ∈ T_base := ⟨hw.1.2, htgt, by simpa [pair0, hsymm_w] using hw.2⟩
  have hmem_Ω : ∀ u ∈ T_base, φ.symm (pair0 u) ∈ Ω := by
    intro u hu
    have hφ_inv : φ (φ.symm (pair0 u)) = pair0 u := φ.right_inv hu.2.1
    rw [hcoe _ (φ.map_target hu.2.1)] at hφ_inv
    have hfst : (φ.symm (pair0 u)).1 = u := congrArg Prod.fst hφ_inv
    rw [hΩ_eq₁]
    exact ⟨⟨congrArg Prod.snd hφ_inv, by rw [hfst]; exact hu.1⟩, hu.2.2⟩
  let ψ : OpenPartialHomeomorph Ω ℂ :=
    { toFun := fun x => x.1.1
      invFun := fun u => if hu : u ∈ T_base then ⟨φ.symm (pair0 u), hmem_Ω u hu⟩ else w
      source := {x : Ω | x.1 ∈ φ.source ∧ x.1.1 ∈ T_base}
      target := T_base
      map_source' := fun _ hx => hx.2
      map_target' := fun u hu => by
        change (if hu' : u ∈ T_base then ⟨φ.symm (pair0 u), hmem_Ω u hu'⟩ else w).1 ∈ φ.source ∧
          (if hu' : u ∈ T_base then ⟨φ.symm (pair0 u), hmem_Ω u hu'⟩ else w).1.1 ∈ T_base
        split_ifs
        have hsrc_inv : φ.symm (pair0 u) ∈ φ.source := φ.map_target hu.2.1
        have hφ_inv : φ (φ.symm (pair0 u)) = pair0 u := φ.right_inv hu.2.1
        rw [hcoe _ hsrc_inv] at hφ_inv
        exact ⟨hsrc_inv, by rw [congrArg Prod.fst hφ_inv]; exact hu⟩
      left_inv' := fun x hx => by
        split_ifs with h
        · apply Subtype.ext
          change φ.symm (pair0 x.1.1) = x.1
          have hx' : (x : ℂ × ℂ) ∈
              {z : ℂ × ℂ | MvPolynomial.eval ![z.1, z.2] g = 0 ∧ z.1 ∈ Fᶜ} ∩ V₁ :=
            hΩ_eq₁ ▸ x.2
          have hφx : φ x.1 = pair0 x.1.1 := by rw [hcoe x.1 hx.1, hx'.1.1]
          rw [← hφx]
          exact φ.left_inv hx.1
        · exact (h hx.2).elim
      right_inv' := fun u hu => by
        change (if hu' : u ∈ T_base then ⟨φ.symm (pair0 u), hmem_Ω u hu'⟩ else w).1.1 = u
        split_ifs
        have hφ_inv : φ (φ.symm (pair0 u)) = pair0 u := φ.right_inv hu.2.1
        rw [hcoe _ (φ.map_target hu.2.1)] at hφ_inv
        exact congrArg Prod.fst hφ_inv
      open_source :=
        (φ.open_source.preimage continuous_subtype_val).inter
          (hT_open.preimage (continuous_fst.comp continuous_subtype_val))
      open_target := hT_open
      continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        have hcont : ContinuousOn (fun u => φ.symm (pair0 u)) T_base :=
          φ.continuousOn_symm.comp hpair0_cont.continuousOn fun u hu => hu.2.1
        rw [continuousOn_iff_continuous_domRestrict] at hcont ⊢
        have hsub : Continuous (fun u : T_base => (⟨φ.symm (pair0 u.1), hmem_Ω u.1 u.2⟩ : Ω)) :=
          hcont.subtype_mk fun u => hmem_Ω u.1 u.2
        exact hsub.congr fun u => by
          change (⟨φ.symm (pair0 u.1), hmem_Ω u.1 u.2⟩ : Ω) =
            if hu : u.1 ∈ T_base then ⟨φ.symm (pair0 u.1), hmem_Ω u.1 hu⟩ else w
          split_ifs with h
          · rfl
          · exact (h u.2).elim }
  exact ⟨ψ, ⟨hsrc, hw_base⟩, rfl⟩

private lemma isCompact_preimage_proj_clopen
    {g : MvPolynomial (Fin 2) ℂ} {F : Set ℂ}
    (hc_ne : ∀ u ∈ Fᶜ, ((toPolyPoly ℂ g).leadingCoeff).eval u ≠ 0)
    {M : ℝ} (N : ℕ)
    (hbound_r : ∀ u ∈ Fᶜ, ∀ v : ℂ, MvPolynomial.eval ![u, v] g = 0 →
      ‖((toPolyPoly ℂ g).leadingCoeff).eval u * v‖ ≤ M * (1 + ‖u‖) ^ N)
    {Ω V₂ : Set (ℂ × ℂ)} (hV₂ : IsOpen V₂)
    (hΩ_eq₂ : Ω = {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∈ Fᶜ} \ V₂) :
    ∀ K ⊆ Fᶜ, IsCompact K → IsCompact ((fun w : Ω => w.1.1) ⁻¹' K) := by
  let c := (toPolyPoly ℂ g).leadingCoeff
  let π : Ω → ℂ := fun w => w.1.1
  intro K hKU hKc
  by_cases hKne : K.Nonempty
  · obtain ⟨u_min, hu_min, hmin⟩ := hKc.exists_isMinOn hKne c.continuous.norm.continuousOn
    have hδ_pos : 0 < ‖c.eval u_min‖ := norm_pos_iff.mpr (hc_ne u_min (hKU hu_min))
    obtain ⟨u_max, _, hmax⟩ := hKc.exists_isMaxOn hKne (by fun_prop :
      ContinuousOn (fun u : ℂ => M * (1 + ‖u‖) ^ N) K)
    let R : ℝ := M * (1 + ‖u_max‖) ^ N / ‖c.eval u_min‖
    have hclosed : IsClosed (Subtype.val '' (π ⁻¹' K) : Set (ℂ × ℂ)) := by
      have heq : (Subtype.val '' (π ⁻¹' K) : Set (ℂ × ℂ)) =
          ({w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0} ∩ (Prod.fst ⁻¹' K)) ∩ V₂ᶜ := by
        ext w
        constructor
        · rintro ⟨⟨w', hw'⟩, hwK, rfl⟩
          have hw'' := hΩ_eq₂ ▸ hw'
          exact ⟨⟨hw''.1.1, hwK⟩, hw''.2⟩
        · rintro ⟨⟨hgw, hwK⟩, hwV₂⟩
          exact ⟨⟨w, hΩ_eq₂.symm ▸ ⟨⟨hgw, hKU hwK⟩, hwV₂⟩⟩, hwK, rfl⟩
      rw [heq]
      exact ((isClosed_singleton.preimage (continuous_eval_mvPolynomial g)).inter
        (hKc.isClosed.preimage continuous_fst)).inter hV₂.isClosed_compl
    have hsub : (Subtype.val '' (π ⁻¹' K) : Set (ℂ × ℂ)) ⊆ K ×ˢ Metric.closedBall (0 : ℂ) R := by
      rintro w ⟨⟨w', hw'⟩, hwK, rfl⟩
      refine ⟨hwK, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hg0 : MvPolynomial.eval ![w'.1, w'.2] g = 0 := (hΩ_eq₂ ▸ hw').1.1
      have hb1 := hbound_r w'.1 (hKU hwK) w'.2 hg0
      rw [norm_mul] at hb1
      exact (le_div_iff₀' hδ_pos).mpr
        ((mul_le_mul_of_nonneg_right (hmin hwK) (norm_nonneg _)).trans (hb1.trans (hmax hwK)))
    exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr
      ((hKc.prod (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset hclosed hsub)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; simp

private lemma differentiableOn_coeff_prod_clopen
    {g : MvPolynomial (Fin 2) ℂ} {F : Set ℂ} (hU_open : IsOpen Fᶜ)
    (hpderiv : ∀ w : ℂ × ℂ, MvPolynomial.eval ![w.1, w.2] g = 0 → w.1 ∈ Fᶜ →
      MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 g) ≠ 0)
    {Ω V₁ : Set (ℂ × ℂ)} (hV₁ : IsOpen V₁)
    (hΩ_eq₁ : Ω = {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∈ Fᶜ} ∩ V₁)
    {d : ℕ} {S_fin : ℂ → Finset ℂ}
    (hS_mem : ∀ u ∈ Fᶜ, ∀ v, v ∈ S_fin u ↔ (u, v) ∈ Ω)
    (hS_card : ∀ u ∈ Fᶜ, (S_fin u).card = d) (j : ℕ) :
    DifferentiableOn ℂ (fun u =>
      (∏ v ∈ S_fin u, (Polynomial.C (((toPolyPoly ℂ g).leadingCoeff).eval u) * Polynomial.X -
        Polynomial.C (((toPolyPoly ℂ g).leadingCoeff).eval u * v))).coeff j) Fᶜ := by
  classical
  let c := (toPolyPoly ℂ g).leadingCoeff
  let pair0 : ℂ → ℂ × ℂ := fun z => (z, (0 : ℂ))
  have hpair0_cont : Continuous pair0 := continuous_id.prodMk continuous_const
  intro u₀ hu₀
  have hsec : ∀ v₀ ∈ S_fin u₀, ∃ s : ℂ → ℂ,
      s u₀ = v₀ ∧ DifferentiableAt ℂ s u₀ ∧ ∀ᶠ u in nhds u₀, (u, s u) ∈ Ω := by
    intro v₀ hv₀
    have hw : (u₀, v₀) ∈ {z : ℂ × ℂ | MvPolynomial.eval ![z.1, z.2] g = 0 ∧ z.1 ∈ Fᶜ} ∩ V₁ :=
      hΩ_eq₁ ▸ (hS_mem u₀ hu₀ v₀).mp hv₀
    obtain ⟨φ, -, htgt, hcoe, hsymm_w, hdiff_sec⟩ :=
      exists_openPartialHomeomorph_of_pderiv_ne_zero g (u₀, v₀) hw.1.1
        (hpderiv (u₀, v₀) hw.1.1 hw.1.2)
    refine ⟨fun u => (φ.symm (pair0 u)).2, congrArg Prod.snd hsymm_w, hdiff_sec, ?_⟩
    have hcont_symm : ContinuousAt (φ.symm ∘ pair0) u₀ := by
      have htgt' : pair0 u₀ ∈ φ.target := htgt
      exact (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds htgt')).comp
        hpair0_cont.continuousAt
    have h3 : ∀ᶠ u in nhds u₀, φ.symm (pair0 u) ∈ V₁ :=
      hcont_symm.preimage_mem_nhds (by simpa [pair0, hsymm_w] using hV₁.mem_nhds hw.2)
    filter_upwards [hU_open.mem_nhds hu₀,
      hpair0_cont.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds htgt), h3]
      with u huU hut huV₁
    have hφ_inv : φ (φ.symm (pair0 u)) = pair0 u := φ.right_inv hut
    rw [hcoe _ (φ.map_target hut)] at hφ_inv
    have hfst : (φ.symm (pair0 u)).1 = u := congrArg Prod.fst hφ_inv
    have hpair : (u, (φ.symm (pair0 u)).2) = φ.symm (pair0 u) := Prod.ext hfst.symm rfl
    rw [hpair, hΩ_eq₁]
    exact ⟨⟨congrArg Prod.snd hφ_inv, by rw [hfst]; exact huU⟩, huV₁⟩
  choose s hs_val hs_diff hs_mem using hsec
  let s' : ℂ → ℂ → ℂ := fun v₀ u => if hv : v₀ ∈ S_fin u₀ then s v₀ hv u else 0
  have hs'_eq : ∀ v₀ (hv₀ : v₀ ∈ S_fin u₀), s' v₀ = s v₀ hv₀ := fun v₀ hv₀ => by
    ext u; simp [s', hv₀]
  have hs'_mem : ∀ᶠ u in nhds u₀, ∀ v₀ ∈ S_fin u₀, s' v₀ u ∈ S_fin u := by
    have h_all : ∀ᶠ u in nhds u₀, ∀ v₀ ∈ S_fin u₀, (u, s' v₀ u) ∈ Ω := by
      rw [Filter.eventually_all_finset]
      intro v₀ hv₀
      filter_upwards [hs_mem v₀ hv₀] with u hu; rwa [hs'_eq v₀ hv₀]
    filter_upwards [hU_open.mem_nhds hu₀, h_all] with u huU hall v₀ hv₀
    exact (hS_mem u huU _).mpr (hall v₀ hv₀)
  have hs'_inj : ∀ᶠ u in nhds u₀, Set.InjOn (fun v₀ => s' v₀ u) (S_fin u₀) := by
    have hpairs : ∀ᶠ u in nhds u₀, ∀ p ∈ (S_fin u₀).offDiag, s' p.1 u ≠ s' p.2 u := by
      rw [Filter.eventually_all_finset]
      rintro ⟨v₁, v₂⟩ hp
      rw [Finset.mem_offDiag] at hp
      have hc1 : ContinuousAt (s' v₁) u₀ := (hs'_eq v₁ hp.1).symm ▸ (hs_diff v₁ hp.1).continuousAt
      have hc2 : ContinuousAt (s' v₂) u₀ :=
        (hs'_eq v₂ hp.2.1).symm ▸ (hs_diff v₂ hp.2.1).continuousAt
      have hne : s' v₁ u₀ ≠ s' v₂ u₀ := by
        rw [hs'_eq v₁ hp.1, hs'_eq v₂ hp.2.1, hs_val, hs_val]; exact hp.2.2
      filter_upwards [(hc1.sub hc2).eventually_ne (sub_ne_zero.mpr hne)] with u hu
      exact sub_ne_zero.mp hu
    filter_upwards [hpairs] with u hu v₁ hv₁ v₂ hv₂ hfeq
    by_contra hne
    exact hu (v₁, v₂) (Finset.mem_offDiag.mpr ⟨hv₁, hv₂, hne⟩) hfeq
  have hS_eq : ∀ᶠ u in nhds u₀, S_fin u = (S_fin u₀).image (fun v₀ => s' v₀ u) := by
    filter_upwards [hU_open.mem_nhds hu₀, hs'_mem, hs'_inj] with u huU hmem hinj
    refine (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
    · rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩; exact hmem v₀ hv₀
    · rw [Finset.card_image_of_injOn hinj, hS_card u huU, hS_card u₀ hu₀]
  have hf_ev : (fun u => (∏ v ∈ S_fin u, (Polynomial.C (c.eval u) * Polynomial.X -
      Polynomial.C (c.eval u * v))).coeff j) =ᶠ[nhds u₀]
      fun u => (∏ v₀ ∈ S_fin u₀, (Polynomial.C (c.eval u) * Polynomial.X -
        Polynomial.C (c.eval u * s' v₀ u))).coeff j := by
    filter_upwards [hS_eq, hs'_inj] with u hSeq hinj
    rw [hSeq, Finset.prod_image (fun x hx y hy hxy => hinj hx hy hxy)]
  have hdiff_rhs := differentiableAt_coeff_prod_linear (S_fin u₀)
    (c.differentiable u₀) (fun v₀ hv₀ => (hs'_eq v₀ hv₀).symm ▸ hs_diff v₀ hv₀) j
  exact (hdiff_rhs.congr_of_eventuallyEq hf_ev).differentiableWithinAt

private lemma coeff_sum_C_mul_X_pow (P : ℕ → Polynomial ℂ) (d j : ℕ) :
    (∑ i ∈ Finset.range (d + 1), Polynomial.C (P i) * Polynomial.X ^ i).coeff j =
      if j ≤ d then P j else 0 := by
  have hsum : (∑ i ∈ Finset.range (d + 1), Polynomial.C (P i) * Polynomial.X ^ i).coeff j =
      ∑ i ∈ Finset.range (d + 1), (Polynomial.C (P i) * Polynomial.X ^ i).coeff j :=
    map_sum (Polynomial.lcoeff (Polynomial ℂ) j) _ _
  rw [hsum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ d
  · rw [ite_eq_left_iff.mpr (fun h => (h hj).elim),
      Finset.sum_eq_single j (fun b _ hbj => by simp [hbj.symm])
        (fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim)]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => (hj h).elim)]
    exact Finset.sum_eq_zero fun b hb => by
      simp [show j ≠ b from fun h => hj (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]

private lemma exists_poly_factor_of_clopen_piece
    {g : MvPolynomial (Fin 2) ℂ} {F : Set ℂ} (hF : F.Finite)
    (hU_conn : IsConnected Fᶜ)
    (hc_ne : ∀ u ∈ Fᶜ, ((toPolyPoly ℂ g).leadingCoeff).eval u ≠ 0)
    (hG_ne : toPolyPoly ℂ g ≠ 0)
    (hpderiv : ∀ w : ℂ × ℂ, MvPolynomial.eval ![w.1, w.2] g = 0 → w.1 ∈ Fᶜ →
      MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 g) ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (N : ℕ)
    (hbound_c : ∀ u ∈ Fᶜ, ‖((toPolyPoly ℂ g).leadingCoeff).eval u‖ ≤ M * (1 + ‖u‖) ^ N)
    (hbound_r : ∀ u ∈ Fᶜ, ∀ v : ℂ, MvPolynomial.eval ![u, v] g = 0 →
      ‖((toPolyPoly ℂ g).leadingCoeff).eval u * v‖ ≤ M * (1 + ‖u‖) ^ N)
    {Ω V₁ V₂ : Set (ℂ × ℂ)} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hΩ_ne : Ω.Nonempty)
    (hΩ_eq₁ : Ω = {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∈ Fᶜ} ∩ V₁)
    (hΩ_eq₂ : Ω = {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∈ Fᶜ} \ V₂) :
    ∃ (d : ℕ) (H : Polynomial (Polynomial ℂ)),
      1 ≤ d ∧ H.natDegree = d ∧
      ∀ u ∈ Fᶜ, ∃ S : Finset ℂ, S.card = d ∧ (∀ v, v ∈ S ↔ (u, v) ∈ Ω) ∧
        H.map (Polynomial.evalRingHom u) =
          Polynomial.C ((((toPolyPoly ℂ g).leadingCoeff).eval u) ^ d) *
            ∏ v ∈ S, (Polynomial.X - Polynomial.C v) := by
  classical
  let c := (toPolyPoly ℂ g).leadingCoeff
  let U := Fᶜ
  have hU_open : IsOpen U := hF.isClosed.isOpen_compl
  let π : Ω → ℂ := fun w => w.1.1
  have hloc := isLocalHomeomorphOn_proj_clopen hU_open hpderiv hV₁ hΩ_eq₁
  have hprop := isCompact_preimage_proj_clopen hc_ne N hbound_r hV₂ hΩ_eq₂
  obtain ⟨hfin, hcard_eq⟩ :=
    card_fiber_eq_of_isLocalHomeomorphOn_of_isCompact_preimage hU_open hU_conn hloc hprop
  obtain ⟨w₀, hw₀Ω⟩ := hΩ_ne
  have hu₀U : w₀.1 ∈ U := (hΩ_eq₁ ▸ hw₀Ω).1.2
  let d := Nat.card (π ⁻¹' {w₀.1})
  have hd_pos : 1 ≤ d := by
    have : Nonempty (π ⁻¹' {w₀.1}) := ⟨⟨⟨w₀, hw₀Ω⟩, rfl⟩⟩
    have : Finite (π ⁻¹' {w₀.1}) := (hfin w₀.1 hu₀U).to_subtype
    exact Nat.card_pos
  have hS_fin : ∀ u ∈ U, {v : ℂ | (u, v) ∈ Ω}.Finite := fun u hu => by
    have himg : {v : ℂ | (u, v) ∈ Ω} = (fun w : Ω => w.1.2) '' (π ⁻¹' {u}) := by
      ext v
      constructor
      · intro hv; exact ⟨⟨(u, v), hv⟩, rfl, rfl⟩
      · rintro ⟨⟨⟨u', v'⟩, hw⟩, hu', rfl⟩
        change u' = u at hu'; subst hu'; exact hw
    rw [himg]; exact (hfin u hu).image _
  let S_fin : ℂ → Finset ℂ := fun u => if hu : u ∈ U then (hS_fin u hu).toFinset else ∅
  have hS_mem : ∀ u ∈ U, ∀ v, v ∈ S_fin u ↔ (u, v) ∈ Ω := fun u hu v => by simp [S_fin, hu]
  have hS_card : ∀ u ∈ U, (S_fin u).card = d := fun u hu => by
    let e : (S_fin u : Set ℂ) ≃ (π ⁻¹' {u}) :=
      { toFun := fun v => ⟨⟨(u, v.1), (hS_mem u hu v.1).mp v.2⟩, rfl⟩
        invFun := fun x => ⟨x.1.1.2, (hS_mem u hu x.1.1.2).mpr (by
          have hpair : (u, x.1.1.2) = x.1.1 := Prod.ext (x.2 : x.1.1.1 = u).symm rfl
          rw [hpair]; exact x.1.2)⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun x =>
          Subtype.ext (Subtype.ext (Prod.ext (x.2 : x.1.1.1 = u).symm rfl)) }
    change (S_fin u).card = Nat.card (π ⁻¹' {w₀.1})
    rw [← hcard_eq u hu w₀.1 hu₀U, ← Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let f : ℕ → ℂ → ℂ := fun j u =>
    (∏ v ∈ S_fin u, (Polynomial.C (c.eval u) * Polynomial.X -
      Polynomial.C (c.eval u * v))).coeff j
  have hf_diff : ∀ j, DifferentiableOn ℂ (f j) U :=
    fun j => differentiableOn_coeff_prod_clopen hU_open hpderiv hV₁ hΩ_eq₁ hS_mem hS_card j
  have hf_bound : ∀ j, ∀ u ∈ U, ‖f j u‖ ≤ (2 * M) ^ d * (1 + ‖u‖) ^ (N * d) := fun j u hu => by
    have hle := norm_coeff_prod_linear_le (S_fin u) (c.eval u) (by positivity) (hbound_c u hu)
      (fun v hv => hbound_r u hu v (hΩ_eq₁ ▸ (hS_mem u hu v).mp hv).1.1) j
    rw [hS_card u hu] at hle
    calc ‖f j u‖ ≤ (2 * (M * (1 + ‖u‖) ^ N)) ^ d := hle
      _ = (2 * M) ^ d * (1 + ‖u‖) ^ (N * d) := by rw [← mul_assoc, mul_pow, ← pow_mul]
  choose P hP using fun j =>
    exists_poly_eqOn_of_differentiableOn_compl_finite_polyBound hF (hf_diff j)
      (by positivity) (N * d) (hf_bound j)
  let H : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (P j) * Polynomial.X ^ j
  have hH_coeff : ∀ j, H.coeff j = if j ≤ d then P j else 0 := coeff_sum_C_mul_X_pow P d
  have hH_map : ∀ u ∈ U, H.map (Polynomial.evalRingHom u) =
      Polynomial.C ((c.eval u) ^ d) * ∏ v ∈ S_fin u, (Polynomial.X - Polynomial.C v) := by
    intro u hu
    have hprod_eq : ∏ v ∈ S_fin u, (Polynomial.C (c.eval u) * Polynomial.X -
        Polynomial.C (c.eval u * v)) =
        Polynomial.C ((c.eval u) ^ d) * ∏ v ∈ S_fin u, (Polynomial.X - Polynomial.C v) := by
      have hcongr : ∀ v ∈ S_fin u,
          Polynomial.C (c.eval u) * Polynomial.X - Polynomial.C (c.eval u * v) =
            Polynomial.C (c.eval u) * (Polynomial.X - Polynomial.C v) := fun v _ => by
        rw [mul_sub, ← map_mul]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
        hS_card u hu, map_pow]
    rw [← hprod_eq]
    ext j
    rw [Polynomial.coeff_map, hH_coeff j]
    by_cases hj : j ≤ d
    · rw [ite_eq_left_iff.mpr (fun h => (h hj).elim)]; exact hP j u hu
    · rw [ite_eq_right_iff.mpr (fun h => (hj h).elim), map_zero]
      have hdeg_le : (∏ v ∈ S_fin u, (Polynomial.C (c.eval u) * Polynomial.X -
          Polynomial.C (c.eval u * v))).natDegree ≤ d := by
        rw [hprod_eq]
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((monic_and_natDegree_prod_X_sub_C (S_fin u)).2.trans (hS_card u hu)).le
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le (not_le.mp hj))).symm
  have hPd : P d = c ^ d := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hF.infinite_compl.mono fun u hu => ?_
    change (P d).eval u = (c ^ d).eval u
    have h1 := congrArg (fun Q : Polynomial ℂ => Q.coeff d) (hH_map u hu)
    rw [Polynomial.coeff_map, hH_coeff d, ite_eq_left_iff.mpr (fun h => (h le_rfl).elim),
      Polynomial.coeff_C_mul] at h1
    obtain ⟨hmon, hdeg_mon⟩ := monic_and_natDegree_prod_X_sub_C (S_fin u)
    rw [hS_card u hu] at hdeg_mon
    have hcoeff_mon : (∏ v ∈ S_fin u, (Polynomial.X - Polynomial.C v)).coeff d = 1 :=
      hdeg_mon ▸ hmon.leadingCoeff
    rw [hcoeff_mon, mul_one] at h1
    simpa [Polynomial.eval_pow] using h1
  have hH_deg : H.natDegree = d :=
    le_antisymm
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        rw [hH_coeff n, ite_eq_right_iff.mpr (fun h => (not_le_of_gt hn h).elim)])
      (Polynomial.le_natDegree_of_ne_zero (by
        rw [hH_coeff d, ite_eq_left_iff.mpr (fun h => (h le_rfl).elim), hPd]
        exact pow_ne_zero d (Polynomial.leadingCoeff_ne_zero.mpr hG_ne)))
  exact ⟨d, H, hd_pos, hH_deg, fun u hu => ⟨S_fin u, hS_card u hu, hS_mem u hu, hH_map u hu⟩⟩

private lemma poly_product_contradiction_of_irreducible
    {G H₁ H₂ : Polynomial (Polynomial ℂ)} (hG_irr : Irreducible G)
    (hk_pos : 0 < G.natDegree) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hsum : d₁ + d₂ = G.natDegree)
    (hH₁_deg : H₁.natDegree = d₁) (hH₂_deg : H₂.natDegree = d₂)
    (heq : H₁ * H₂ = Polynomial.C (G.leadingCoeff ^ (G.natDegree - 1)) * G) : False := by
  classical
  let K := FractionRing (Polynomial ℂ)
  let φ : Polynomial ℂ →+* K := algebraMap (Polynomial ℂ) K
  have hφ : Function.Injective φ := IsFractionRing.injective (Polynomial ℂ) K
  have hG_K_prime : Prime (G.map φ) :=
    (((isPrimitive_of_irreducible_of_pos_natDegree hG_irr
      hk_pos).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hG_irr).prime
  have hG_K_dvd : G.map φ ∣ H₁.map φ * H₂.map φ :=
    ⟨Polynomial.C (φ (G.leadingCoeff ^ (G.natDegree - 1))), by
      rw [← Polynomial.map_mul, heq, Polynomial.map_mul, Polynomial.map_C, mul_comm]⟩
  have hG_K_deg : (G.map φ).natDegree = G.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hφ G
  have hH₁_K_deg : (H₁.map φ).natDegree = d₁ := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ H₁, hH₁_deg]
  have hH₂_K_deg : (H₂.map φ).natDegree = d₂ := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ H₂, hH₂_deg]
  rcases hG_K_prime.dvd_or_dvd hG_K_dvd with hdvd₁ | hdvd₂
  · have := Polynomial.natDegree_le_of_dvd hdvd₁ (fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hH₁_K_deg; omega)
    omega
  · have := Polynomial.natDegree_le_of_dvd hdvd₂ (fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hH₂_K_deg; omega)
    omega

private lemma mul_eq_C_leadingCoeff_pow_mul_of_eval_factor
    {G H₁ H₂ : Polynomial (Polynomial ℂ)} {F : Set ℂ} (hF : F.Finite)
    (hspec : ∀ u ∈ Fᶜ,
      (H₁.map (Polynomial.evalRingHom u)) * (H₂.map (Polynomial.evalRingHom u)) =
        Polynomial.C ((G.leadingCoeff.eval u) ^ (G.natDegree - 1)) *
          (G.map (Polynomial.evalRingHom u))) :
    H₁ * H₂ = Polynomial.C (G.leadingCoeff ^ (G.natDegree - 1)) * G := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  apply Polynomial.eq_of_infinite_eval_eq
  refine hF.infinite_compl.mono fun u hu => ?_
  change ((H₁ * H₂).coeff j).eval u =
    ((Polynomial.C (G.leadingCoeff ^ (G.natDegree - 1)) * G).coeff j).eval u
  have hmap_eq : (H₁ * H₂).map (Polynomial.evalRingHom u) =
      (Polynomial.C (G.leadingCoeff ^ (G.natDegree - 1)) * G).map (Polynomial.evalRingHom u) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_pow]
    exact hspec u hu
  have hj := congrArg (fun Q : Polynomial ℂ => Q.coeff j) hmap_eq
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at hj
  exact hj

private lemma eval_slice_props_of_good
    {G : Polynomial (Polynomial ℂ)} (hG_ne : G ≠ 0) (hk_pos : 0 < G.natDegree)
    {u : ℂ} (hcu : G.leadingCoeff.eval u ≠ 0)
    (hDu : (G.resultant G.derivative).eval u ≠ 0) :
    let Gu := G.map (Polynomial.evalRingHom u)
    Gu.natDegree = G.natDegree ∧ Gu.leadingCoeff = G.leadingCoeff.eval u ∧ Gu ≠ 0 ∧
    IsCoprime Gu Gu.derivative ∧ Gu.roots.Nodup ∧ Gu.roots.card = G.natDegree ∧
    Gu = Polynomial.C (G.leadingCoeff.eval u) *
      (Gu.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
  classical
  let k := G.natDegree
  let Gu := G.map (Polynomial.evalRingHom u)
  have hc_ne0 : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
  have hG'_deg : G.derivative.natDegree = k - 1 := by
    refine le_antisymm (Nat.le_sub_one_of_lt (Polynomial.natDegree_derivative_lt hk_pos.ne'))
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hk_pos]
    have hnat : ((k - 1 : ℕ) : Polynomial ℂ) + 1 = (k : Polynomial ℂ) := by norm_cast; omega
    rw [hnat]
    exact mul_ne_zero hc_ne0 (by exact_mod_cast hk_pos.ne')
  have hdeg_Gu : Gu.natDegree = k :=
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hcu))
  have hlc_Gu : Gu.leadingCoeff = G.leadingCoeff.eval u := by
    rw [Polynomial.leadingCoeff, hdeg_Gu, Polynomial.coeff_map]; rfl
  have hGu_ne : Gu ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hlc_Gu]; exact hcu)
  have hGu'_deg : Gu.derivative.natDegree = k - 1 := by
    refine le_antisymm
      (Nat.le_sub_one_of_lt (by
        rw [← hdeg_Gu]
        exact Polynomial.natDegree_derivative_lt (by rw [hdeg_Gu]; exact hk_pos.ne')))
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hk_pos, Polynomial.coeff_map]
    have hnat : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by norm_cast; omega
    rw [hnat]
    exact mul_ne_zero hcu (by exact_mod_cast hk_pos.ne')
  have hres_Gu : Gu.resultant Gu.derivative ≠ 0 := by
    change Gu.resultant Gu.derivative Gu.natDegree Gu.derivative.natDegree ≠ 0
    rw [hdeg_Gu, hGu'_deg, ← hG'_deg]
    dsimp only [Gu]
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]
    exact hDu
  have hcop_Gu : IsCoprime Gu Gu.derivative := by
    by_contra hncop
    exact hres_Gu (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hGu_ne, hncop⟩)
  have hsplits : Gu.Splits := IsAlgClosed.splits Gu
  exact ⟨hdeg_Gu, hlc_Gu, hGu_ne, hcop_Gu, Polynomial.nodup_roots hcop_Gu,
    hsplits.natDegree_eq_card_roots.symm.trans hdeg_Gu, hlc_Gu ▸ hsplits.eq_prod_roots⟩

private lemma exists_poly_root_growth_bound
    {g : MvPolynomial (Fin 2) ℂ} {F : Set ℂ}
    (hGu_basic : ∀ u ∈ Fᶜ,
      ((toPolyPoly ℂ g).map (Polynomial.evalRingHom u)).natDegree = (toPolyPoly ℂ g).natDegree ∧
      ((toPolyPoly ℂ g).map (Polynomial.evalRingHom u)).leadingCoeff =
        (toPolyPoly ℂ g).leadingCoeff.eval u ∧
      (toPolyPoly ℂ g).map (Polynomial.evalRingHom u) ≠ 0) :
    ∃ (M : ℝ) (N : ℕ), 0 ≤ M ∧
      (∀ u ∈ Fᶜ, ‖(toPolyPoly ℂ g).leadingCoeff.eval u‖ ≤ M * (1 + ‖u‖) ^ N) ∧
      (∀ u ∈ Fᶜ, ∀ v : ℂ, MvPolynomial.eval ![u, v] g = 0 →
        ‖(toPolyPoly ℂ g).leadingCoeff.eval u * v‖ ≤ M * (1 + ‖u‖) ^ N) := by
  let G := toPolyPoly ℂ g
  let k := G.natDegree
  choose C hC0 hC_le using fun j => norm_eval_poly_le (G.coeff j)
  let N : ℕ := (Finset.range (k + 1)).sup (fun j => (G.coeff j).natDegree)
  let M : ℝ := ∑ j ∈ Finset.range (k + 1), C j
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => hC0 j
  have hsum_le : ∀ u : ℂ,
      ∑ j ∈ Finset.range (k + 1), ‖(G.coeff j).eval u‖ ≤ M * (1 + ‖u‖) ^ N := fun u =>
    calc ∑ j ∈ Finset.range (k + 1), ‖(G.coeff j).eval u‖
        ≤ ∑ j ∈ Finset.range (k + 1), C j * (1 + ‖u‖) ^ (G.coeff j).natDegree :=
          Finset.sum_le_sum fun j _ => hC_le j u
      _ ≤ ∑ j ∈ Finset.range (k + 1), C j * (1 + ‖u‖) ^ N :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith [norm_nonneg u])
              (Finset.le_sup (f := fun i => (G.coeff i).natDegree) hj)) (hC0 j)
      _ = M * (1 + ‖u‖) ^ N := (Finset.sum_mul _ _ _).symm
  refine ⟨M, N, hM0, fun u _ =>
    (Finset.single_le_sum (f := fun j => ‖(G.coeff j).eval u‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hsum_le u),
    fun u hu v hgv => ?_⟩
  obtain ⟨hdeg_Gu, hlc_Gu, hGu_ne⟩ := hGu_basic u hu
  have hroot := norm_leadingCoeff_mul_root_le hGu_ne
    (by rwa [eval_eq_eval_map_toPolyPoly] at hgv)
  rw [hlc_Gu, hdeg_Gu] at hroot
  exact hroot.trans (by simpa [Polynomial.coeff_map] using hsum_le u)

private lemma isPreconnected_curve_of_good
    {g : MvPolynomial (Fin 2) ℂ} {F : Set ℂ} (hF : F.Finite)
    (hG_irr : Irreducible (toPolyPoly ℂ g)) (hk_pos : 0 < (toPolyPoly ℂ g).natDegree)
    (hU_conn : IsConnected Fᶜ)
    (hc_eval_ne : ∀ u ∈ Fᶜ, (toPolyPoly ℂ g).leadingCoeff.eval u ≠ 0)
    (hD_eval_ne : ∀ u ∈ Fᶜ, ((toPolyPoly ℂ g).resultant (toPolyPoly ℂ g).derivative).eval u ≠ 0)
    (hpderiv : ∀ w : ℂ × ℂ, MvPolynomial.eval ![w.1, w.2] g = 0 → w.1 ∈ Fᶜ →
      MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 g) ≠ 0) :
    IsPreconnected {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∉ F} := by
  classical
  let G := toPolyPoly ℂ g
  let c := G.leadingCoeff
  let k := G.natDegree
  have hG_ne : G ≠ 0 := hG_irr.ne_zero
  have hGu_props : ∀ u ∈ Fᶜ,
      let Gu := G.map (Polynomial.evalRingHom u)
      Gu.natDegree = k ∧ Gu.leadingCoeff = c.eval u ∧ Gu ≠ 0 ∧
      IsCoprime Gu Gu.derivative ∧ Gu.roots.Nodup ∧ Gu.roots.card = k ∧
      Gu = Polynomial.C (c.eval u) *
        (Gu.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    fun u hu => eval_slice_props_of_good hG_ne hk_pos (hc_eval_ne u hu) (hD_eval_ne u hu)
  obtain ⟨M, N, hM0, hbound_c, hbound_r⟩ := exists_poly_root_growth_bound (g := g) (F := F)
    fun u hu => let h := hGu_props u hu; ⟨h.1, h.2.1, h.2.2.1⟩
  let C_U : Set (ℂ × ℂ) := {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∉ F}
  intro V₁ V₂ hV₁ hV₂ hcov hne₁ hne₂
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hΩ₁_eq₂ : C_U ∩ V₁ = C_U \ V₂ := by
    ext w
    exact ⟨fun ⟨hwC, hw₁⟩ => ⟨hwC, fun hw₂ => by
        have : w ∈ C_U ∩ (V₁ ∩ V₂) := ⟨hwC, hw₁, hw₂⟩; rwa [hemp] at this⟩,
      fun ⟨hwC, hnw₂⟩ => ⟨hwC, (hcov hwC).resolve_right hnw₂⟩⟩
  have hΩ₂_eq₂ : C_U ∩ V₂ = C_U \ V₁ := by
    ext w
    exact ⟨fun ⟨hwC, hw₂⟩ => ⟨hwC, fun hw₁ => by
        have : w ∈ C_U ∩ (V₁ ∩ V₂) := ⟨hwC, hw₁, hw₂⟩; rwa [hemp] at this⟩,
      fun ⟨hwC, hnw₁⟩ => ⟨hwC, (hcov hwC).resolve_left hnw₁⟩⟩
  obtain ⟨d₁, H₁, hd₁_pos, hH₁_deg, hH₁_map⟩ :=
    exists_poly_factor_of_clopen_piece hF hU_conn hc_eval_ne hG_ne hpderiv
      hM0 N hbound_c hbound_r hV₁ hV₂ hne₁ rfl hΩ₁_eq₂
  obtain ⟨d₂, H₂, hd₂_pos, hH₂_deg, hH₂_map⟩ :=
    exists_poly_factor_of_clopen_piece hF hU_conn hc_eval_ne hG_ne hpderiv
      hM0 N hbound_c hbound_r hV₂ hV₁ hne₂ rfl hΩ₂_eq₂
  have hpart : ∀ u ∈ Fᶜ, ∀ S₁ S₂ : Finset ℂ,
      (∀ v, v ∈ S₁ ↔ (u, v) ∈ C_U ∩ V₁) → (∀ v, v ∈ S₂ ↔ (u, v) ∈ C_U ∩ V₂) →
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = (G.map (Polynomial.evalRingHom u)).roots.toFinset := by
    intro u hu S₁ S₂ hS₁ hS₂
    obtain ⟨-, -, hGu_ne, -, -, -, -⟩ := hGu_props u hu
    refine ⟨Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_, ?_⟩
    · have h1 := (hS₁ v).mp hv₁; have h2 := (hS₂ v).mp hv₂
      have : (u, v) ∈ C_U ∩ (V₁ ∩ V₂) := ⟨h1.1, h1.2, h2.2⟩
      rwa [hemp] at this
    · ext v
      rw [Finset.mem_union, hS₁, hS₂, Multiset.mem_toFinset, Polynomial.mem_roots hGu_ne,
        Polynomial.IsRoot, ← eval_eq_eval_map_toPolyPoly]
      constructor
      · rintro (h1 | h2)
        · exact h1.1.1
        · exact h2.1.1
      · intro hgv
        have hwC : (u, v) ∈ C_U := ⟨hgv, hu⟩
        rcases hcov hwC with h1 | h2
        · exact Or.inl ⟨hwC, h1⟩
        · exact Or.inr ⟨hwC, h2⟩
  have hsum_deg : d₁ + d₂ = k := by
    obtain ⟨u₀, hu₀⟩ := hU_conn.nonempty
    obtain ⟨-, -, -, -, hnodup, hcard, -⟩ := hGu_props u₀ hu₀
    obtain ⟨S₁, hS₁_card, hS₁_mem, -⟩ := hH₁_map u₀ hu₀
    obtain ⟨S₂, hS₂_card, hS₂_mem, -⟩ := hH₂_map u₀ hu₀
    obtain ⟨hdisj, hunion⟩ := hpart u₀ hu₀ S₁ S₂ hS₁_mem hS₂_mem
    rw [← hS₁_card, ← hS₂_card, ← Finset.card_union_of_disjoint hdisj, hunion,
      Multiset.toFinset_card_of_nodup hnodup, hcard]
  have hspec : ∀ u ∈ Fᶜ,
      (H₁.map (Polynomial.evalRingHom u)) * (H₂.map (Polynomial.evalRingHom u)) =
        Polynomial.C ((c.eval u) ^ (k - 1)) * (G.map (Polynomial.evalRingHom u)) := by
    intro u hu
    obtain ⟨-, -, -, -, hnodup, -, hprod⟩ := hGu_props u hu
    obtain ⟨S₁, -, hS₁_mem, hH₁u⟩ := hH₁_map u hu
    obtain ⟨S₂, -, hS₂_mem, hH₂u⟩ := hH₂_map u hu
    obtain ⟨hdisj, hunion⟩ := hpart u hu S₁ S₂ hS₁_mem hS₂_mem
    have hprod_roots : ∏ v ∈ S₁ ∪ S₂, (Polynomial.X - Polynomial.C v) =
        ((G.map (Polynomial.evalRingHom u)).roots.map
          (fun r => Polynomial.X - Polynomial.C r)).prod := by
      rw [hunion, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup]
    rw [hH₁u, hH₂u]
    calc Polynomial.C (c.eval u ^ d₁) * (∏ v ∈ S₁, (Polynomial.X - Polynomial.C v)) *
          (Polynomial.C (c.eval u ^ d₂) * (∏ v ∈ S₂, (Polynomial.X - Polynomial.C v)))
        = Polynomial.C (c.eval u ^ (d₁ + d₂)) *
            (∏ v ∈ S₁ ∪ S₂, (Polynomial.X - Polynomial.C v)) := by
            rw [pow_add, map_mul, Finset.prod_union hdisj]; ring
      _ = Polynomial.C (c.eval u ^ (k - 1)) *
            (Polynomial.C (c.eval u) *
              ((G.map (Polynomial.evalRingHom u)).roots.map
                (fun r => Polynomial.X - Polynomial.C r)).prod) := by
            rw [hsum_deg, hprod_roots, ← mul_assoc, ← map_mul, ← pow_succ,
              Nat.sub_add_cancel hk_pos]
      _ = Polynomial.C (c.eval u ^ (k - 1)) * G.map (Polynomial.evalRingHom u) := by
            rw [← hprod]
  exact poly_product_contradiction_of_irreducible hG_irr hk_pos hd₁_pos hd₂_pos hsum_deg
    hH₁_deg hH₂_deg (mul_eq_C_leadingCoeff_pow_mul_of_eval_factor hF hspec)

/-- For an irreducible bivariate complex polynomial `g : MvPolynomial (Fin 2) ℂ` with
`MvPolynomial.pderiv 1 g ≠ 0` and any finite set `T : Set ℂ`, there exists a finite set
`F : Set ℂ` containing `T` such that the punctured plane curve
`{w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∉ F}` is connected and has nonvanishing
vertical partial derivative at every point. -/
theorem exists_finite_bad_u_isConnected_complexPlaneCurve
    (g : MvPolynomial (Fin 2) ℂ) (hg : Irreducible g)
    (hdeg : MvPolynomial.pderiv 1 g ≠ 0) (T : Set ℂ) (hT : T.Finite) :
    ∃ F : Set ℂ, F.Finite ∧ T ⊆ F ∧
      IsConnected {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∉ F} ∧
      ∀ w : ℂ × ℂ, MvPolynomial.eval ![w.1, w.2] g = 0 → w.1 ∉ F →
        MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 g) ≠ 0 := by
  classical
  let G := toPolyPoly ℂ g
  have hG_irr : Irreducible G := (MulEquiv.irreducible_iff (toPolyPoly ℂ).toMulEquiv).mpr hg
  have hG_ne : G ≠ 0 := hG_irr.ne_zero
  have hG'_ne : G.derivative ≠ 0 := by
    rw [← toPolyPoly_pderiv_one]
    exact (map_ne_zero_iff _ (toPolyPoly ℂ).injective).mpr hdeg
  have hk_pos : 0 < G.natDegree := by
    by_contra h0
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    exact hG'_ne (by rw [← ha, Polynomial.derivative_C])
  have hG_ndvd_G' : ¬ G ∣ G.derivative := fun hdvd => by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hG'_ne
    have hlt := Polynomial.natDegree_derivative_lt (p := G) hk_pos.ne'
    omega
  let c : Polynomial ℂ := G.leadingCoeff
  have hc_ne0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
  let D : Polynomial ℂ := G.resultant G.derivative
  have hD_ne0 : D ≠ 0 := resultant_ne_zero_of_irreducible_not_dvd hG_irr hk_pos hG_ndvd_G'
  let F : Set ℂ := T ∪ (c.roots.toFinset : Set ℂ) ∪ (D.roots.toFinset : Set ℂ)
  have hF_fin : F.Finite := (hT.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  have hU_conn : IsConnected Fᶜ :=
    hF_fin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have hc_eval_ne : ∀ u ∈ Fᶜ, c.eval u ≠ 0 := fun u hu h0 => hu <| Or.inl <| Or.inr <| by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hc_ne0]; exact h0
  have hD_eval_ne : ∀ u ∈ Fᶜ, D.eval u ≠ 0 := fun u hu h0 => hu <| Or.inr <| by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hD_ne0]; exact h0
  have hpderiv : ∀ w : ℂ × ℂ, MvPolynomial.eval ![w.1, w.2] g = 0 → w.1 ∉ F →
      MvPolynomial.eval ![w.1, w.2] (MvPolynomial.pderiv 1 g) ≠ 0 := by
    intro w hgw hwU hpd
    obtain ⟨-, -, -, ⟨A, B, hAB⟩, -, -, -⟩ :=
      eval_slice_props_of_good hG_ne hk_pos (hc_eval_ne w.1 hwU) (hD_eval_ne w.1 hwU)
    have h1 := congrArg (Polynomial.eval w.2) hAB
    have hgw' : (G.map (Polynomial.evalRingHom w.1)).eval w.2 = 0 := by
      rwa [eval_eq_eval_map_toPolyPoly] at hgw
    have hpd' : (G.map (Polynomial.evalRingHom w.1)).derivative.eval w.2 = 0 := by
      rw [Polynomial.derivative_map, ← toPolyPoly_pderiv_one]
      rwa [eval_eq_eval_map_toPolyPoly] at hpd
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one,
      hgw', hpd', mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hCU_ne : {w : ℂ × ℂ | MvPolynomial.eval ![w.1, w.2] g = 0 ∧ w.1 ∉ F}.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hU_conn.nonempty
    obtain ⟨hdeg_Gu, -, hGu_ne, -, -, -, -⟩ :=
      eval_slice_props_of_good hG_ne hk_pos (hc_eval_ne u₀ hu₀) (hD_eval_ne u₀ hu₀)
    have hpos_deg : 0 < (G.map (Polynomial.evalRingHom u₀)).degree := by
      rw [Polynomial.degree_eq_natDegree hGu_ne, hdeg_Gu]; exact_mod_cast hk_pos
    obtain ⟨v₀, hv₀⟩ := Complex.exists_root hpos_deg
    exact ⟨(u₀, v₀), by rw [eval_eq_eval_map_toPolyPoly]; exact hv₀, hu₀⟩
  have hCU_preconn :=
    isPreconnected_curve_of_good hF_fin hG_irr hk_pos hU_conn hc_eval_ne hD_eval_ne hpderiv
  exact ⟨F, hF_fin, Set.subset_union_left.trans Set.subset_union_left,
    ⟨hCU_ne, hCU_preconn⟩, hpderiv⟩

end

end PaperLib.RealAlgebraic
