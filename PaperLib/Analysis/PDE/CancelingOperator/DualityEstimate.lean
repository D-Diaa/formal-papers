/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CancelingOperator.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Canceling Operators: Cocanceling Annihilators and Duality Estimate

Proves the Bousquet--Van Schaftingen canceling duality estimate and its algebraic cocanceling
annihilator and left-inverse prerequisites in universe-polymorphic generality under standard Lean
axioms:

1. **Homogeneous factorial polynomial kernel** (`CancelingOperator.factorialPoly`): constructs a
   homogeneous degree-$m$ operator-valued polynomial whose $\alpha$-th partial derivative recovers
   prescribed coefficients $K_\alpha$ and whose lower partial derivatives satisfy homogeneous
   pointwise norm bounds.
2. **Algebraic left inverse and cocanceling annihilator**
   (`CancelingOperator.exists_left_inverse_of_isCocanceling`,
   `CancelingOperator.exists_cocanceling_annihilator`): proves that every cocanceling coefficient
   family admits a continuous linear left inverse and that every injectively elliptic canceling
   operator admits a cocanceling symbol annihilator of order $(\dim_\mathbb{R} V) k$ via
   $(d + 1) \times (d + 1)$ minor determinants.
3. **Canceling duality estimate** (`CancelingOperator.duality_estimate_of_cocanceling_leftInverse`,
   `CancelingOperator.bousquet_vanSchaftingen_canceling_duality`,
   `CancelingOperator.bousquet_vanSchaftingen_canceling_duality_of_isConstantCoeffOp`,
   `CancelingOperator.gradOp_duality_estimate`): proves the global $L^1$ duality bound against test
   functions singular at the origin by smooth dyadic-ball cutoff, multi-index integration by parts,
   double Leibniz expansion, and Lebesgue dominated convergence.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace CancelingOperator

/-! ### Section 1: Homogeneous Factorial Polynomial Kernel -/

section FactorialPoly

private def monomialFun {n : ℕ} (γ : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, y i ^ γ i

private theorem contDiff_monomialFun {n : ℕ} (γ : Fin n → ℕ) :
    ContDiff ℝ ∞ (monomialFun γ) := by
  suffices ∀ s : Finset (Fin n),
      ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ s, y i ^ γ i) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | insert a s ha ih =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ insert a s, y i ^ γ i) =
        fun y ↦ y a ^ γ a * ∏ i ∈ s, y i ^ γ i := funext fun _ ↦ Finset.prod_insert ha
    rw [hfun]
    exact (((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).pow (γ a)).mul ih

private theorem coordDeriv_monomialFun {n : ℕ} (γ : Fin n → ℕ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordDeriv j (monomialFun γ) y =
      (γ j : ℝ) * monomialFun (Function.update γ j (γ j - 1)) y := by
  have hdiff : DifferentiableAt ℝ (monomialFun γ) y :=
    ((contDiff_monomialFun γ).differentiable (by simp)) y
  rw [TauCeti.coordDeriv_eq_lineDeriv hdiff j]
  let rest : ℝ := ∏ i ∈ Finset.univ.erase j, y i ^ γ i
  have hpath : (fun t : ℝ ↦ monomialFun γ (y + t • EuclideanSpace.single j 1)) =
      fun t : ℝ ↦ (y j + t) ^ γ j * rest := by
    ext t; dsimp only [monomialFun, rest]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  have hupd : y j ^ (γ j - 1) * rest = monomialFun (Function.update γ j (γ j - 1)) y := by
    dsimp only [monomialFun, rest]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  have hderiv : HasDerivAt (fun t : ℝ ↦ (y j + t) ^ γ j * rest)
      ((γ j : ℝ) * (y j ^ (γ j - 1) * rest)) 0 := by
    cases γ j with
    | zero => simpa using hasDerivAt_const (0 : ℝ) rest
    | succ r =>
      simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).const_add (y j)).pow (r + 1)).mul_const rest
  have hline : HasLineDerivAt ℝ (monomialFun γ)
      ((γ j : ℝ) * monomialFun (Function.update γ j (γ j - 1)) y) y
      (EuclideanSpace.single j 1) := by
    rw [HasLineDerivAt, hpath, ← hupd]
    exact hderiv
  exact hline.lineDeriv

private theorem iterate_coordDeriv_smul {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin n) (b : ℕ) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → V} (hf : ContDiff ℝ ∞ f) :
    (TauCeti.coordDeriv j)^[b] (c • f) = c • (TauCeti.coordDeriv j)^[b] f := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih =>
    have hstep : TauCeti.coordDeriv j (c • f) = c • TauCeti.coordDeriv j f :=
      funext fun y ↦ coordDeriv_smul c (hf.differentiable (by simp) y) j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep,
      ih (TauCeti.contDiff_coordDeriv hf j)]

private theorem contDiff_iterate_coordDeriv {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin n) (b : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ ((TauCeti.coordDeriv j)^[b] f) := by
  induction b generalizing f with
  | zero => exact hf
  | succ b ih => exact ih (TauCeti.contDiff_coordDeriv hf j)

private theorem iterate_coordDeriv_monomialFun {n : ℕ} (j : Fin n) (b : ℕ) (γ : Fin n → ℕ) :
    (TauCeti.coordDeriv j)^[b] (monomialFun γ) =
      ((γ j).descFactorial b : ℝ) • monomialFun (Function.update γ j (γ j - b)) := by
  induction b with
  | zero => ext y; simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih]
    ext y
    rw [coordDeriv_smul _ ((contDiff_monomialFun _).differentiable (by simp) y) j]
    simp only [Pi.smul_apply, smul_eq_mul, coordDeriv_monomialFun, Function.update_self,
      Function.update_idem, Nat.sub_sub, ← mul_assoc]
    congr 1
    rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]

private def subOnList {n : ℕ} (l : List (Fin n)) (γ β : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ if i ∈ l then γ i - β i else γ i

private theorem foldr_monomialFun {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (γ β : Fin n → ℕ) :
    l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[β i] f) (monomialFun γ) =
      (∏ i ∈ l.toFinset, ((γ i).descFactorial (β i) : ℝ)) • monomialFun (subOnList l γ β) := by
  induction l with
  | nil =>
    have h0 : subOnList [] γ β = γ := by ext i; simp [subOnList]
    rw [h0]; simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, htn⟩
    rw [List.foldr_cons, ih htn, iterate_coordDeriv_smul a (β a) _ (contDiff_monomialFun _),
      iterate_coordDeriv_monomialFun, smul_smul]
    have ha_sub : subOnList t γ β a = γ a := by simp [subOnList, hat]
    have hupd : Function.update (subOnList t γ β) a (subOnList t γ β a - β a) =
        subOnList (a :: t) γ β := by
      ext i
      by_cases hia : i = a
      · subst hia; rw [Function.update_self, ha_sub]; simp [subOnList]
      · simp [subOnList, hia]
    have hat' : a ∉ t.toFinset := by simpa using hat
    rw [hupd, List.toFinset_cons, Finset.prod_insert hat', ha_sub, mul_comm]

private theorem iteratedPartialDeriv_monomialFun {n : ℕ} (β γ : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedPartialDeriv β (monomialFun γ) y =
      (∏ i : Fin n, ((γ i).descFactorial (β i) : ℝ)) * ∏ i : Fin n, y i ^ (γ i - β i) := by
  have h := congrFun (foldr_monomialFun (List.finRange n) (List.nodup_finRange n) γ β) y
  rw [TauCeti.iteratedPartialDeriv_def, h]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  have hsub : subOnList (List.finRange n) γ β = γ - β := by ext i; simp [subOnList]
  simp [hfin, hsub, monomialFun]

/-- Homogeneous operator-valued polynomial of degree `m` whose `α`-th partial derivative at every
point equals `K α`. -/
def factorialPoly {n m : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E)) (y : EuclideanSpace ℝ (Fin n)) : F →L[ℝ] E :=
  ∑ α : TauCeti.MultiIndex n m,
    ((∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹ * ∏ i : Fin n, y i ^ α.1 i) • K α

theorem factorialPoly_def {n m : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E)) (y : EuclideanSpace ℝ (Fin n)) :
    factorialPoly K y =
      ∑ α : TauCeti.MultiIndex n m,
        ((∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹ * ∏ i : Fin n, y i ^ α.1 i) • K α := by rfl

@[simp, grind =]
theorem factorialPoly_apply {n m : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E)) (y : EuclideanSpace ℝ (Fin n)) (w : F) :
    factorialPoly K y w =
      ∑ α : TauCeti.MultiIndex n m,
        ((∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹ * ∏ i : Fin n, y i ^ α.1 i) • K α w := by
  simp [factorialPoly_def]

/-- `factorialPoly K` is globally `C^∞` on `ℝⁿ`. -/
theorem contDiff_factorialPoly {n m : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E)) :
    ContDiff ℝ ∞ (factorialPoly K) := by
  have heq : factorialPoly K = fun y ↦ ∑ α : TauCeti.MultiIndex n m,
      ((∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹ * monomialFun α.1 y) • K α :=
    funext fun y ↦ factorialPoly_def K y
  rw [heq]
  exact ContDiff.sum fun α _ ↦
    (contDiff_const.mul (contDiff_monomialFun α.1)).smul contDiff_const

/-- Positive homogeneity of degree `m` for `factorialPoly K`. -/
theorem factorialPoly_smul {n m : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E)) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    factorialPoly K (t • y) = t ^ m • factorialPoly K y := by
  simp only [factorialPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : (∏ i : Fin n, (t • y) i ^ α.1 i) = t ^ m * ∏ i : Fin n, y i ^ α.1 i := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, α.2]
  rw [hprod, ← mul_assoc, mul_comm _ (t ^ m), mul_assoc, mul_smul]

private theorem iteratedPartialDeriv_factorialPoly_eq_sum {n m : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E)) (β : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedPartialDeriv β (factorialPoly K) y =
      ∑ α : TauCeti.MultiIndex n m,
        ((∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹ *
          (∏ i : Fin n, ((α.1 i).descFactorial (β i) : ℝ)) *
          ∏ i : Fin n, y i ^ (α.1 i - β i)) • K α := by
  let L_smul (α : TauCeti.MultiIndex n m) : ℝ →L[ℝ] (F →L[ℝ] E) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (K α)
  let c_fac (α : TauCeti.MultiIndex n m) : ℝ := (∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹
  have heq : factorialPoly K = fun z ↦ ∑ α : TauCeti.MultiIndex n m,
      L_smul α ((c_fac α • monomialFun α.1) z) :=
    funext fun z ↦ by simp [factorialPoly_def, L_smul, c_fac, monomialFun, smul_eq_mul]
  have hcd : ∀ α ∈ (Finset.univ : Finset (TauCeti.MultiIndex n m)),
      ContDiffAt ℝ (∑ i, β i : ℕ)
        (fun z ↦ L_smul α ((c_fac α • monomialFun α.1) z)) y :=
    fun α _ ↦ ((L_smul α).contDiff.comp
      ((contDiff_monomialFun α.1).const_smul (c_fac α))).contDiffAt.of_le (by simp)
  rw [heq, iteratedPartialDeriv_sum_fun Finset.univ β hcd]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmon_cd : ContDiffAt ℝ (∑ i, β i : ℕ) (monomialFun α.1) y :=
    (contDiff_monomialFun α.1).contDiffAt.of_le (by simp)
  have hsm_cd : ContDiffAt ℝ (∑ i, β i : ℕ) (c_fac α • monomialFun α.1) y :=
    show ContDiffAt ℝ (∑ i, β i : ℕ) (fun z ↦ c_fac α • monomialFun α.1 z) y from
      hmon_cd.const_smul (c_fac α)
  rw [iteratedPartialDeriv_clm_comp (L_smul α) β hsm_cd,
    iteratedPartialDeriv_smul_fun β (c_fac α) hmon_cd, iteratedPartialDeriv_monomialFun]
  simp [L_smul, c_fac, smul_eq_mul, mul_assoc]

/-- Differentiating `factorialPoly K` to order `α : MultiIndex n m` recovers `K α` identically. -/
@[simp]
theorem iteratedPartialDeriv_factorialPoly_eq_coeff {n m : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E)) (α : TauCeti.MultiIndex n m)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedPartialDeriv α.1 (factorialPoly K) y = K α := by
  rw [iteratedPartialDeriv_factorialPoly_eq_sum, Finset.sum_eq_single α]
  · have hdesc : (∏ i : Fin n, ((α.1 i).descFactorial (α.1 i) : ℝ)) =
        ∏ i : Fin n, ((α.1 i).factorial : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Nat.descFactorial_self]
    have hpos : (∏ i : Fin n, ((α.1 i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [hdesc, inv_mul_cancel₀ hpos]
  · intro α' _ hne
    have hex : ∃ i : Fin n, α'.1 i < α.1 i := by
      by_contra hle; push Not at hle
      have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp (α.2.trans α'.2.symm)
      exact hne (Subtype.ext (funext fun i ↦ (hall i (Finset.mem_univ i)).symm))
    rcases hex with ⟨i, hi⟩
    have hzero : (∏ j : Fin n, ((α'.1 j).descFactorial (α.1 j) : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.descFactorial_of_lt hi])
    simp [hzero]
  · intro hm; exact absurd (Finset.mem_univ α) hm

/-- Pointwise homogeneous norm bound on lower-order partial derivatives of `factorialPoly K`. -/
theorem exists_norm_iteratedPartialDeriv_factorialPoly_le {n m : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E)) {β : Fin n → ℕ} (hβ : ∑ i : Fin n, β i ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclideanSpace ℝ (Fin n),
      ‖TauCeti.iteratedPartialDeriv β (factorialPoly K) y‖ ≤ C * ‖y‖ ^ (m - ∑ i : Fin n, β i) := by
  let coeff (α : TauCeti.MultiIndex n m) : ℝ :=
    (∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹ *
      (∏ i : Fin n, ((α.1 i).descFactorial (β i) : ℝ)) * ‖K α‖
  refine ⟨∑ α : TauCeti.MultiIndex n m, coeff α, Finset.sum_nonneg fun α _ ↦ by positivity,
    fun y ↦ ?_⟩
  rw [iteratedPartialDeriv_factorialPoly_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  by_cases hle : ∀ i : Fin n, β i ≤ α.1 i
  · have hdeg : ∑ i : Fin n, (α.1 i - β i) = m - ∑ i : Fin n, β i := by
      have hadd : ∑ i : Fin n, (α.1 i - β i + β i) = ∑ i : Fin n, α.1 i :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      rw [Finset.sum_add_distrib, α.2] at hadd; omega
    have hmon : ‖∏ i : Fin n, y i ^ (α.1 i - β i)‖ ≤ ‖y‖ ^ (m - ∑ i : Fin n, β i) := by
      rw [← hdeg, ← Finset.prod_pow_eq_pow_sum, Real.norm_eq_abs, Finset.abs_prod]
      gcongr with i
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le y i) _
    have hc_nn : 0 ≤ (∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹ *
        (∏ i : Fin n, ((α.1 i).descFactorial (β i) : ℝ)) := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
    calc (∏ i : Fin n, (α.1 i).factorial : ℝ)⁻¹ *
          (∏ i : Fin n, ((α.1 i).descFactorial (β i) : ℝ)) *
          |∏ i : Fin n, y i ^ (α.1 i - β i)| * ‖K α‖
        = coeff α * ‖∏ i : Fin n, y i ^ (α.1 i - β i)‖ := by
          dsimp only [coeff]; rw [Real.norm_eq_abs]; ring
      _ ≤ coeff α * ‖y‖ ^ (m - ∑ i : Fin n, β i) :=
          mul_le_mul_of_nonneg_left hmon (by dsimp only [coeff]; positivity)
  · push Not at hle; rcases hle with ⟨i, hi⟩
    have hzero : (∏ j : Fin n, ((α.1 j).descFactorial (β j) : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.descFactorial_of_lt hi])
    simp only [hzero, mul_zero, zero_mul, zero_smul, norm_zero]
    have : 0 ≤ coeff α := by dsimp only [coeff]; positivity
    positivity

end FactorialPoly

/-! ### Section 2: Cocanceling Left Inverse and Minor-Determinant Annihilator -/

section AlgebraicAnnihilator

/-- Every cocanceling constant-coefficient family `L` into a finite-dimensional space `F` admits a
continuous linear algebraic left inverse `K` satisfying `∑ α, (K α).comp (L α) = id`. -/
theorem exists_left_inverse_of_isCocanceling {n m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : TauCeti.MultiIndex n m → (E →L[ℝ] F)} (hL : IsCocanceling L) :
    ∃ K : TauCeti.MultiIndex n m → (F →L[ℝ] E),
      ∑ α : TauCeti.MultiIndex n m, (K α).comp (L α) = ContinuousLinearMap.id ℝ E := by
  let T : E →ₗ[ℝ] (TauCeti.MultiIndex n m → F) := LinearMap.pi fun α ↦ (L α).toLinearMap
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro e he
    refine (isCocanceling_iff L).mp hL e fun ξ _ ↦ ?_
    rw [constCoeffSymbol_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hα : L α e = 0 := congrFun he α
    simp [hα]
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective hker
  refine ⟨fun α ↦ (S.comp (LinearMap.single ℝ (fun _ ↦ F) α)).toContinuousLinearMap, ?_⟩
  ext e
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.single_apply,
    ContinuousLinearMap.id_apply]
  rw [← map_sum]
  change S (∑ α : TauCeti.MultiIndex n m, Pi.single α (T e α)) = e
  rw [Finset.univ_sum_single (T e)]
  exact LinearMap.congr_fun hS e

/-- **Cocanceling annihilator theorem**: every injectively elliptic canceling constant-coefficient
operator `A` of order `k` between finite-dimensional real normed spaces `V, E` admits a cocanceling
constant-coefficient annihilator `L` of order `Module.finrank ℝ V * k` into a finite-dimensional
Euclidean space `ℝ^N`. -/
theorem exists_cocanceling_annihilator {n k : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (hEll : IsInjectivelyElliptic A) (hCan : IsCanceling A) :
    ∃ (N : ℕ) (L : TauCeti.MultiIndex n (Module.finrank ℝ V * k) →
        (E →L[ℝ] EuclideanSpace ℝ (Fin N))),
      IsCocanceling L ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          (constCoeffSymbol L ξ).comp (constCoeffSymbol A ξ) = 0 := by
  classical
  let d := Module.finrank ℝ V
  let mE := Module.finrank ℝ E
  let bV : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let bE : Module.Basis (Fin mE) ℝ E := Module.finBasis ℝ E
  let SIdx := Fin (d + 1) → Fin mE
  let N := Fintype.card SIdx
  let eqvS : Fin N ≃ SIdx := (Fintype.equivFin SIdx).symm
  let minorMat (s : SIdx) (ξ : EuclideanSpace ℝ (Fin n)) (e : E) :
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun j c ↦ Fin.lastCases (bE.equivFun e (s j))
      (fun r ↦ bE.equivFun (constCoeffSymbol A ξ (bV r)) (s j)) c
  let tupleIdx (Φ : Fin d → TauCeti.MultiIndex n k) : TauCeti.MultiIndex n (d * k) :=
    ⟨fun i ↦ ∑ r : Fin d, (Φ r).1 i, by rw [Finset.sum_comm]; simp [fun r ↦ (Φ r).2]⟩
  let L_lin (β : TauCeti.MultiIndex n (d * k)) : E →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toLinearMap.comp <|
      LinearMap.pi fun p : Fin N ↦
        ∑ σ : Equiv.Perm (Fin (d + 1)),
          ∑ Φ : (Fin d → TauCeti.MultiIndex n k),
            if tupleIdx Φ = β then
              ((Equiv.Perm.sign σ : ℤ) : ℝ) •
                (∏ r : Fin d, bE.equivFun (A (Φ r) (bV r)) (eqvS p (σ (Fin.castSucc r)))) •
                (LinearMap.proj (eqvS p (σ (Fin.last d)))).comp bE.equivFun.toLinearMap
            else 0
  let L : TauCeti.MultiIndex n (d * k) → (E →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun β ↦ (L_lin β).toContinuousLinearMap
  have hsym_det : ∀ (ξ : EuclideanSpace ℝ (Fin n)) (e : E) (p : Fin N),
      constCoeffSymbol L ξ e p = (minorMat (eqvS p) ξ e).det := by
    intro ξ e p
    rw [constCoeffSymbol_apply]
    have happly : (∑ β : TauCeti.MultiIndex n (d * k), (∏ i, ξ i ^ β.1 i) • L β e) p =
        ∑ β : TauCeti.MultiIndex n (d * k), (∏ i, ξ i ^ β.1 i) * (L β e p) := by
      simp
    rw [happly, Matrix.det_apply]
    have hL_p : ∀ β : TauCeti.MultiIndex n (d * k), L β e p =
        ∑ σ : Equiv.Perm (Fin (d + 1)),
          ∑ Φ : (Fin d → TauCeti.MultiIndex n k),
            if tupleIdx Φ = β then
              ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                (∏ r : Fin d, bE.equivFun (A (Φ r) (bV r)) (eqvS p (σ (Fin.castSucc r)))) *
                bE.equivFun e (eqvS p (σ (Fin.last d)))
            else 0 := fun β ↦ by
      change ((LinearMap.pi fun p ↦ ∑ σ : Equiv.Perm (Fin (d + 1)),
          ∑ Φ : (Fin d → TauCeti.MultiIndex n k),
            if tupleIdx Φ = β then
              ((Equiv.Perm.sign σ : ℤ) : ℝ) •
                (∏ r : Fin d, bE.equivFun (A (Φ r) (bV r)) (eqvS p (σ (Fin.castSucc r)))) •
                (LinearMap.proj (eqvS p (σ (Fin.last d)))).comp bE.equivFun.toLinearMap
            else 0) e) p = _
      rw [LinearMap.pi_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun Φ _ ↦ ?_
      split_ifs with h
      · simp [mul_assoc]
      · rfl
    simp_rw [hL_p, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
    have hgroup : (∑ Φ : (Fin d → TauCeti.MultiIndex n k),
        ∑ x : TauCeti.MultiIndex n (d * k),
          (∏ i : Fin n, ξ i ^ x.1 i) *
            if tupleIdx Φ = x then
              ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                (∏ r : Fin d, bE.equivFun (A (Φ r) (bV r)) (eqvS p (σ (Fin.castSucc r)))) *
                bE.equivFun e (eqvS p (σ (Fin.last d)))
            else 0) =
        ∑ Φ : (Fin d → TauCeti.MultiIndex n k),
          (∏ i : Fin n, ξ i ^ (tupleIdx Φ).1 i) *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (∏ r : Fin d, bE.equivFun (A (Φ r) (bV r)) (eqvS p (σ (Fin.castSucc r)))) *
              bE.equivFun e (eqvS p (σ (Fin.last d)))) := by
      refine Finset.sum_congr rfl fun Φ _ ↦ ?_
      rw [Finset.sum_eq_single (tupleIdx Φ)]
      · simp
      · intro β _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hgroup, Fin.prod_univ_castSucc]
    simp only [minorMat, Fin.lastCases_last, Fin.lastCases_castSucc, Units.smul_def, zsmul_eq_mul]
    have hexp_A : ∀ r : Fin d,
        bE.equivFun (constCoeffSymbol A ξ (bV r)) (eqvS p (σ (Fin.castSucc r))) =
          ∑ α : TauCeti.MultiIndex n k,
            (∏ i : Fin n, ξ i ^ α.1 i) *
              bE.equivFun (A α (bV r)) (eqvS p (σ (Fin.castSucc r))) := fun r ↦ by
      rw [constCoeffSymbol_apply, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun α _ ↦ by simp
    simp_rw [hexp_A]
    rw [Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    have hxi : (∏ r : Fin d, (∏ i : Fin n, ξ i ^ (Φ r).1 i) *
          bE.equivFun (A (Φ r) (bV r)) (eqvS p (σ (Fin.castSucc r)))) =
        (∏ i : Fin n, ξ i ^ (tupleIdx Φ).1 i) *
          ∏ r : Fin d, bE.equivFun (A (Φ r) (bV r)) (eqvS p (σ (Fin.castSucc r))) := by
      rw [Finset.prod_mul_distrib]; congr 1; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
    rw [hxi]; ring
  refine ⟨N, L, ?_, ?_⟩
  · rw [isCocanceling_iff]
    intro e he
    refine (isCanceling_iff A).mp hCan e fun ξ hξ ↦ ?_
    by_contra hnot_mem
    let w : Fin (d + 1) → E := Fin.lastCases e fun r ↦ constCoeffSymbol A ξ (bV r)
    have hli_w : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last] at hg
      have hlast : g (Fin.last d) = 0 := by
        by_contra hne
        apply hnot_mem
        refine ⟨∑ r : Fin d, (-(g (Fin.last d))⁻¹ * g (Fin.castSucc r)) • bV r, ?_⟩
        have hsum_eq : ∑ r : Fin d, g r.castSucc • constCoeffSymbol A ξ (bV r) =
            -(g (Fin.last d) • e) := eq_neg_of_add_eq_zero_left hg
        calc constCoeffSymbol A ξ (∑ r : Fin d, (-(g (Fin.last d))⁻¹ * g r.castSucc) • bV r)
            = ∑ r : Fin d, (-(g (Fin.last d))⁻¹ * g r.castSucc) • constCoeffSymbol A ξ (bV r) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_smul _ _ _
          _ = -(g (Fin.last d))⁻¹ • ∑ r : Fin d, g r.castSucc • constCoeffSymbol A ξ (bV r) := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun r _ ↦ mul_smul _ _ _
          _ = -(g (Fin.last d))⁻¹ • -(g (Fin.last d) • e) := by rw [hsum_eq]
          _ = e := by rw [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [hlast, zero_smul, add_zero] at hg
      have hinj_A : Function.Injective (constCoeffSymbol A ξ) :=
        (isInjectivelyElliptic_iff A).mp hEll ξ hξ
      have hsum_V : constCoeffSymbol A ξ (∑ r : Fin d, g (Fin.castSucc r) • bV r) = 0 := by
        simpa [map_sum, map_smul] using hg
      have hv0 : ∑ r : Fin d, g (Fin.castSucc r) • bV r = 0 := hinj_A (by rw [hsum_V, map_zero])
      have hg_cast := Fintype.linearIndependent_iff.mp bV.linearIndependent _ hv0
      exact fun c ↦ Fin.lastCases hlast hg_cast c
    let rowEucl (i : Fin mE) : EuclideanSpace ℝ (Fin (d + 1)) :=
      WithLp.toLp 2 fun c : Fin (d + 1) ↦ bE.equivFun (w c) i
    let Ksub : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
      Submodule.span ℝ (Set.range rowEucl)
    have hK_orth : Ksubᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro a ha
      have hcoord : ∀ i : Fin mE, ∑ c : Fin (d + 1), a c * bE.equivFun (w c) i = 0 := fun i ↦ by
        have hinner : ⟪rowEucl i, a⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal Ksub a).mp ha _ (Submodule.subset_span ⟨i, rfl⟩)
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, rowEucl, mul_comm] using hinner
      have hw_zero : ∑ c : Fin (d + 1), a c • w c = 0 := by
        apply bE.equivFun.injective; ext i
        simpa [map_sum, map_smul, Finset.sum_apply, smul_eq_mul] using hcoord i
      have ha_zero := Fintype.linearIndependent_iff.mp hli_w a hw_zero
      ext c; exact ha_zero c
    have hK_top : Ksub = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hK_orth
    obtain ⟨κ, a_idx, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ rowEucl
    have _ : Finite κ := Finite.of_injective a_idx ha_inj
    let _ : Fintype κ := Fintype.ofFinite κ
    let bκ : Module.Basis κ ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
      Module.Basis.mk hli_a (hspan_a.trans hK_top).ge
    have hcard_κ : Fintype.card κ = d + 1 := by
      have hfr := Module.finrank_eq_card_basis bκ
      rw [finrank_euclideanSpace, Fintype.card_fin] at hfr
      exact hfr.symm
    let eκ : Fin (d + 1) ≃ κ := (Fintype.equivFinOfCardEq hcard_κ).symm
    let s : SIdx := a_idx ∘ eκ
    have hli_s : LinearIndependent ℝ (rowEucl ∘ s) := hli_a.comp eκ eκ.injective
    have hdet_zero : (minorMat s ξ e).det = 0 := by
      have hLp := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v (eqvS.symm s)) (he ξ hξ)
      rwa [hsym_det, eqvS.apply_symm_apply] at hLp
    obtain ⟨v_ker, hv_ne, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet_zero
    have hminor_eq : ∀ j c, minorMat s ξ e j c = bE.equivFun (w c) (s j) := fun j c ↦ by
      refine Fin.lastCases ?_ (fun r ↦ ?_) c <;> simp [minorMat, w]
    have hlin_zero : ∑ j : Fin (d + 1), v_ker j • (rowEucl ∘ s) j = 0 := by
      ext c
      have hc := congrFun hvM c
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hminor_eq] at hc
      simpa [rowEucl] using hc
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli_s v_ker hlin_zero))
  · intro ξ; ext v p
    simp only [ContinuousLinearMap.comp_apply, zero_apply, PiLp.zero_apply, hsym_det]
    let u_col : Fin (d + 1) → ℝ := Fin.lastCases (-1 : ℝ) (bV.equivFun v)
    have hu_ne : u_col ≠ 0 := fun h0 ↦ by simpa [u_col] using congrFun h0 (Fin.last d)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u_col, hu_ne, ?_⟩
    ext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [minorMat, u_col, Fin.lastCases_castSucc, Fin.lastCases_last, mul_neg, mul_one]
    have hv_sum : constCoeffSymbol A ξ v =
        ∑ r : Fin d, bV.equivFun v r • constCoeffSymbol A ξ (bV r) := by
      conv_lhs => rw [← bV.sum_equivFun v]
      rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_smul _ _ _
    rw [hv_sum, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [add_neg_eq_zero]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

end AlgebraicAnnihilator

/-! ### Section 3: Duality Estimate via Smooth Cutoff and Dominated Convergence -/

section DualityEstimate

private def baseBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private theorem contDiff_baseBump (n : ℕ) : ContDiff ℝ ∞ (baseBump n) :=
  contDiff_infty.mpr fun k ↦ (baseBump n).contDiff (n := k)

private def cutoffFun (n : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - baseBump n (δ⁻¹ • y)

private theorem contDiff_cutoffFun (n : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (cutoffFun n δ) :=
  contDiff_const.sub ((contDiff_baseBump n).comp (contDiff_id.const_smul δ⁻¹))

private theorem cutoffFun_eq_zero_of_mem_closedBall {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) δ) :
    cutoffFun n δ y = 0 := by
  have hmem : δ⁻¹ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (baseBump n).rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    have hy' : ‖y‖ ≤ δ := mem_closedBall_zero_iff.mp hy
    change δ⁻¹ * ‖y‖ ≤ 1
    exact (inv_mul_le_iff₀ hδ).mpr (by linarith)
  simp [cutoffFun, (baseBump n).one_of_mem_closedBall hmem]

private theorem cutoffFun_eq_one_of_two_mul_lt {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 2 * δ < ‖y‖) :
    cutoffFun n δ y = 1 := by
  have hout : (baseBump n).rOut ≤ dist (δ⁻¹ • y) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    change (2 : ℝ) ≤ δ⁻¹ * ‖y‖
    exact (le_inv_mul_iff₀ hδ).mpr (by linarith)
  simp [cutoffFun, (baseBump n).zero_of_le_dist hout]

private theorem abs_cutoffFun_le_one (n : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    |cutoffFun n δ y| ≤ 1 := by
  dsimp only [cutoffFun]
  rw [abs_of_nonneg (sub_nonneg.mpr (baseBump n).le_one)]
  exact sub_le_self _ (baseBump n).nonneg

private theorem coordDeriv_comp_smul {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordDeriv i (fun z ↦ f (c • z)) y = c • TauCeti.coordDeriv i f (c • y) := by
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    c • ContinuousLinearMap.id ℝ _
  have hfd : HasFDerivAt (fun z ↦ f (S z)) ((fderiv ℝ f (S y)).comp S) y :=
    (hf.differentiable (by simp) (S y)).hasFDerivAt.comp y S.hasFDerivAt
  rw [TauCeti.coordDeriv_def, show (fun z ↦ f (c • z)) = fun z ↦ f (S z) from rfl, hfd.fderiv]
  simp [S, TauCeti.coordDeriv_def]

private theorem iterate_coordDeriv_comp_smul {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) (i : Fin n) (b : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → V} (hf : ContDiff ℝ ∞ f) :
    (TauCeti.coordDeriv i)^[b] (fun z ↦ f (c • z)) =
      fun y ↦ c ^ b • (TauCeti.coordDeriv i)^[b] f (c • y) := by
  induction b generalizing f with
  | zero => ext y; simp
  | succ b ih =>
    let g : EuclideanSpace ℝ (Fin n) → V := fun z ↦ TauCeti.coordDeriv i f (c • z)
    have hg : ContDiff ℝ ∞ g :=
      (TauCeti.contDiff_coordDeriv hf i).comp (contDiff_id.const_smul c)
    have hstep : TauCeti.coordDeriv i (fun z ↦ f (c • z)) = c • g :=
      funext fun y ↦ coordDeriv_comp_smul c hf i y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep,
      iterate_coordDeriv_smul i b c hg, ih (TauCeti.contDiff_coordDeriv hf i)]
    ext y; simp [pow_succ', mul_smul]

private theorem foldr_comp_smul {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) (l : List (Fin n)) (γ : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → V} (hf : ContDiff ℝ ∞ f) :
    l.foldr (fun i g ↦ (TauCeti.coordDeriv i)^[γ i] g) (fun z ↦ f (c • z)) =
      fun y ↦ c ^ (l.map γ).sum •
        l.foldr (fun i g ↦ (TauCeti.coordDeriv i)^[γ i] g) f (c • y) := by
  induction l with
  | nil => ext y; simp
  | cons a t ih =>
    let ft := t.foldr (fun i g ↦ (TauCeti.coordDeriv i)^[γ i] g) f
    have ht_cd : ContDiff ℝ ∞ ft := by
      dsimp only [ft]; clear ih ft
      induction t with
      | nil => exact hf
      | cons b s ihs => rw [List.foldr_cons]; exact contDiff_iterate_coordDeriv b (γ b) ihs
    let gt : EuclideanSpace ℝ (Fin n) → V := fun y ↦ ft (c • y)
    have hgt_cd : ContDiff ℝ ∞ gt := ht_cd.comp (contDiff_id.const_smul c)
    have hih : t.foldr (fun i g ↦ (TauCeti.coordDeriv i)^[γ i] g) (fun z ↦ f (c • z)) =
        c ^ (t.map γ).sum • gt := ih
    rw [List.foldr_cons, List.foldr_cons, hih,
      iterate_coordDeriv_smul a (γ a) (c ^ (t.map γ).sum) hgt_cd,
      iterate_coordDeriv_comp_smul c a (γ a) ht_cd]
    ext y
    simp only [ft, List.map_cons, List.sum_cons, pow_add, Pi.smul_apply, mul_smul]
    rw [smul_comm]

private theorem iteratedPartialDeriv_comp_smul {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) (γ : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → V} (hf : ContDiff ℝ ∞ f) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedPartialDeriv γ (fun z ↦ f (c • z)) y =
      c ^ (∑ i : Fin n, γ i) • TauCeti.iteratedPartialDeriv γ f (c • y) := by
  have hsum : ((List.finRange n).map γ).sum = ∑ i : Fin n, γ i := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
  simpa [TauCeti.iteratedPartialDeriv_def, hsum] using
    congrFun (foldr_comp_smul c (List.finRange n) γ hf) y

private theorem iteratedPartialDeriv_const_of_pos {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : Fin n → ℕ} (hγ : 1 ≤ ∑ i : Fin n, γ i)
    (v : V) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedPartialDeriv γ (fun _ ↦ v) y = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, 0 < γ i := by
    by_contra h; push Not at h
    have hz : ∑ j : Fin n, γ j = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (h j)
    omega
  let e : Fin n → ℕ := (TauCeti.MultiIndex.single i).1
  let γ' : Fin n → ℕ := fun j ↦ if j = i then γ i - 1 else γ j
  have hγ' : γ' + e = γ := by
    ext j; by_cases hj : j = i <;> simp [γ', e, hj, Nat.sub_add_cancel hi]
  rw [← hγ', iteratedPartialDeriv_add_index γ' e (contDiffAt_const (c := v))]
  have hc : TauCeti.iteratedPartialDeriv e (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) = 0 := by
    ext z
    rw [show e = (TauCeti.MultiIndex.single i).1 from rfl, TauCeti.iteratedPartialDeriv_single,
      ← TauCeti.coordDeriv_def, TauCeti.coordDeriv_const, Pi.zero_apply]
  rw [hc]
  exact congrFun (TauCeti.iteratedPartialDeriv_zero_fun γ') y

private theorem iteratedPartialDeriv_cutoffFun_of_pos {n : ℕ} {γ : Fin n → ℕ}
    (hγ : 1 ≤ ∑ i : Fin n, γ i) (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedPartialDeriv γ (cutoffFun n δ) y =
      -(δ⁻¹ ^ (∑ i : Fin n, γ i) * TauCeti.iteratedPartialDeriv γ (baseBump n) (δ⁻¹ • y)) := by
  let b : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ baseBump n (δ⁻¹ • z)
  have hcd_b : ContDiff ℝ ∞ b := (contDiff_baseBump n).comp (contDiff_id.const_smul δ⁻¹)
  have heq : cutoffFun n δ = (fun _ ↦ (1 : ℝ)) + (-1 : ℝ) • b := by
    ext z; simp [cutoffFun, b, sub_eq_add_neg]
  have hsm_b : ContDiffAt ℝ (∑ i, γ i : ℕ) ((-1 : ℝ) • b) y :=
    show ContDiffAt ℝ (∑ i, γ i : ℕ) (fun z ↦ (-1 : ℝ) • b z) y from
      (hcd_b.const_smul (-1 : ℝ)).contDiffAt.of_le (by simp)
  rw [heq, iteratedPartialDeriv_add_fun γ contDiffAt_const hsm_b,
    iteratedPartialDeriv_const_of_pos hγ, zero_add,
    iteratedPartialDeriv_smul_fun γ (-1 : ℝ) (hcd_b.contDiffAt.of_le (by simp)),
    iteratedPartialDeriv_comp_smul δ⁻¹ γ (contDiff_baseBump n)]
  simp

private theorem exists_bound_iteratedPartialDeriv_baseBump (n : ℕ) (γ : Fin n → ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : EuclideanSpace ℝ (Fin n),
      |TauCeti.iteratedPartialDeriv γ (baseBump n) z| ≤ M := by
  let g := fun z : EuclideanSpace ℝ (Fin n) ↦ |TauCeti.iteratedPartialDeriv γ (baseBump n) z|
  have hg_cont : Continuous g :=
    continuous_abs.comp ((contDiff_iteratedPartialDeriv_of_le (m := (0 : ℕ)) γ (by simp)
      (contDiff_baseBump n)).continuous)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).exists_bound_of_continuousOn
      hg_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2
  · exact (Real.norm_of_nonneg (abs_nonneg _)).symm.trans_le ((hM z hz).trans (le_max_left _ _))
  · have hnot : z ∉ tsupport (TauCeti.iteratedPartialDeriv γ (baseBump n)) := fun hmem ↦
      hz (by simpa [ContDiffBump.tsupport_eq, baseBump] using
        tsupport_iteratedPartialDeriv_subset γ (baseBump n) hmem)
    rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
    exact le_max_right _ _

private theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha, ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private theorem integrable_norm_mul_of_hasCompactSupport_locallyIntegrable {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin n) → E} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_loc : LocallyIntegrable g volume) :
    Integrable (fun x ↦ ‖f x‖ * g x) volume := by
  have hg_on : IntegrableOn g (tsupport f) volume := hg_loc.integrableOn_isCompact hf_supp
  have hg_ind : Integrable (Set.indicator (tsupport f) (fun x ↦ |g x|)) volume :=
    (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr hg_on.norm
  obtain ⟨M, hM⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  refine (hg_ind.const_mul (max M 0)).mono'
    (hf_cont.norm.aestronglyMeasurable.mul hg_loc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport f
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_mul, norm_zero,
      Set.indicator_of_notMem hx, mul_zero]

private theorem continuous_cutoffFun_mul_inner {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {δ : ℝ} (hδ : 0 < δ)
    {φ f : EuclideanSpace ℝ (Fin n) → E}
    (hφ : ContinuousOn φ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) (hf : Continuous f) :
    Continuous (fun y ↦ cutoffFun n δ y * ⟪φ y, f y⟫_ℝ) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ
  · have hev : (fun z ↦ cutoffFun n δ z * ⟪φ z, f z⟫_ℝ) =ᶠ[𝓝 y] 0 :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        simp [cutoffFun_eq_zero_of_mem_closedBall hδ (ball_subset_closedBall hz)]
    exact continuousAt_const.congr hev.symm
  · have hy_ne : y ≠ 0 := fun h0 ↦ hy (by simp [h0, hδ])
    exact (contDiff_cutoffFun n δ).continuous.continuousAt.mul
      ((hφ.continuousAt (isOpen_compl_singleton.mem_nhds hy_ne)).inner hf.continuousAt)

private theorem eventually_two_inv_nat_lt {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, 2 * ((N : ℝ) + 1)⁻¹ < r := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / r)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hlt : 2 / r < (N : ℝ) + 1 := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
  have hposN : 0 < (N : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hr] at hlt
  calc 2 * ((N : ℝ) + 1)⁻¹ = 2 / ((N : ℝ) + 1) := div_eq_mul_inv 2 _
    _ < r := (div_lt_iff₀ hposN).mpr (by linarith)

/-- **Canceling duality estimate from a cocanceling annihilator with left inverse**: if `L(ξ)`
annihilates `A(ξ)` and admits a continuous linear left inverse `K` (`∑ α, K α ∘ L α = id`), then
for `1 ≤ n`, pairing `A(D)u` against any `φ ∈ C^m(ℝⁿ \ {0}; E)` with locally integrable weighted
derivatives `‖x‖^j ‖D^j φ(x)‖` (`0 ≤ j ≤ m`) is controlled solely by the `1 ≤ j ≤ m` weighted
derivatives. -/
theorem duality_estimate_of_cocanceling_leftInverse
    {n k m : ℕ} (hn : 1 ≤ n)
    {V E F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (L : TauCeti.MultiIndex n m → (E →L[ℝ] F))
    (hLA : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (constCoeffSymbol L ξ).comp (constCoeffSymbol A ξ) = 0)
    (K : TauCeti.MultiIndex n m → (F →L[ℝ] E))
    (hKL : ∑ α : TauCeti.MultiIndex n m, (K α).comp (L α) = ContinuousLinearMap.id ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → V), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ (φ : EuclideanSpace ℝ (Fin n) → E),
        ContDiffOn ℝ (m : ℕ∞ω) φ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) →
        (∀ j ∈ Finset.range (m + 1),
          LocallyIntegrable (fun x ↦ ‖x‖ ^ j * ‖iteratedFDeriv ℝ j φ x‖) volume) →
        |∫ x, ⟪φ x, constCoeffApply A u x⟫_ℝ| ≤
          C * ∑ j ∈ Finset.Icc 1 m,
            ∫ x, ‖constCoeffApply A u x‖ * ‖x‖ ^ j * ‖iteratedFDeriv ℝ j φ x‖ := by
  classical
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), 0, fun h0 ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0⟩
  let cK_fun : (Fin n → ℕ) → ℝ := fun β ↦
    if hβ : ∑ i : Fin n, β i ≤ m then
      (exists_norm_iteratedPartialDeriv_factorialPoly_le K hβ).choose
    else 0
  have hcK_nn : ∀ β, 0 ≤ cK_fun β := fun β ↦ by
    dsimp only [cK_fun]; split_ifs with hβ
    · exact (exists_norm_iteratedPartialDeriv_factorialPoly_le K hβ).choose_spec.1
    · exact le_rfl
  have hcK_le : ∀ {β : Fin n → ℕ} (hβ : ∑ i : Fin n, β i ≤ m) (y : EuclideanSpace ℝ (Fin n)),
      ‖TauCeti.iteratedPartialDeriv β (factorialPoly K) y‖ ≤
        cK_fun β * ‖y‖ ^ (m - ∑ i : Fin n, β i) := fun {β} hβ y ↦ by
    simp only [cK_fun, hβ, ↓reduceDIte]
    exact (exists_norm_iteratedPartialDeriv_factorialPoly_le K hβ).choose_spec.2 y
  let mBump_fun : (Fin n → ℕ) → ℝ := fun γ ↦
    (exists_bound_iteratedPartialDeriv_baseBump n γ).choose
  have hmBump_nn : ∀ γ, 0 ≤ mBump_fun γ := fun γ ↦
    (exists_bound_iteratedPartialDeriv_baseBump n γ).choose_spec.1
  have hmBump_le : ∀ (γ : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)),
      |TauCeti.iteratedPartialDeriv γ (baseBump n) z| ≤ mBump_fun γ := fun γ z ↦
    (exists_bound_iteratedPartialDeriv_baseBump n γ).choose_spec.2 z
  let C_main : ℝ :=
    ∑ α : TauCeti.MultiIndex n m,
      ∑ β ∈ (subMultiIndexFinset α.1).erase ⟨α.1, fun _ ↦ le_rfl⟩,
        (∏ i : Fin n, (Nat.choose (α.1 i) (β.1 i) : ℝ)) * cK_fun β.1 * ‖L α‖
  have hC_main_nn : 0 ≤ C_main :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ by
      have := hcK_nn β.1; positivity
  let C_err : ℝ :=
    ∑ α : TauCeti.MultiIndex n m,
      ∑ γ ∈ (subMultiIndexFinset α.1).erase ⟨0, fun _ ↦ Nat.zero_le _⟩,
        ∑ β ∈ subMultiIndexFinset (α.1 - γ.1),
          (∏ i : Fin n, (Nat.choose (α.1 i) (γ.1 i) : ℝ)) *
            (∏ i : Fin n, (Nat.choose ((α.1 - γ.1) i) (β.1 i) : ℝ)) *
            mBump_fun γ.1 * (2 : ℝ) ^ (∑ i : Fin n, γ.1 i) * cK_fun β.1 * ‖L α‖
  refine ⟨C_main, hC_main_nn, fun u hu hu_supp φ hφ_reg hφ_loc ↦ ?_⟩
  let fAu := constCoeffApply A u
  have hfAu_cd : ContDiff ℝ ∞ fAu := contDiff_constCoeffApply A hu
  have hfAu_supp : HasCompactSupport fAu := hasCompactSupport_constCoeffApply A hu_supp
  let G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j y ↦
    ‖fAu y‖ * ‖y‖ ^ j * ‖iteratedFDeriv ℝ j φ y‖
  have hG_nn : ∀ j y, 0 ≤ G j y := fun j y ↦ by dsimp only [G]; positivity
  have hG_int : ∀ j ∈ Finset.range (m + 1), Integrable (G j) volume := fun j hj ↦ by
    simpa [G, mul_assoc] using integrable_norm_mul_of_hasCompactSupport_locallyIntegrable
      hfAu_cd.continuous hfAu_supp (hφ_loc j hj)
  let G_sum : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ j ∈ Finset.range (m + 1), G j y
  have hG_sum_int : Integrable G_sum volume := integrable_sum_finset _ fun j hj ↦ hG_int j hj
  let G_icc : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ j ∈ Finset.Icc 1 m, G j y
  have hG_icc_int : Integrable G_icc volume :=
    integrable_sum_finset _ fun j hj ↦
      hG_int j (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
  let sesq : (F →L[ℝ] E) →L[ℝ] E →L[ℝ] (F →L[ℝ] ℝ) :=
    LinearMap.mkContinuous₂
      { toFun := fun T ↦
          { toFun := fun e ↦ (innerSL ℝ e).comp T
            map_add' := fun e₁ e₂ ↦ by ext w; simp
            map_smul' := fun c e ↦ by ext w; simp }
        map_add' := fun T₁ T₂ ↦ by ext e w; simp
        map_smul' := fun c T ↦ by ext e w; simp }
      1 fun T e ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg e))
          fun w ↦ ?_
        calc ‖((innerSL ℝ e).comp T) w‖
            = |⟪e, T w⟫_ℝ| := rfl
          _ ≤ ‖e‖ * ‖T w‖ := abs_real_inner_le_norm e (T w)
          _ ≤ ‖e‖ * (‖T‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T w) (norm_nonneg e)
          _ = ‖T‖ * ‖e‖ * ‖w‖ := by ring
  have hsesq_apply (T : F →L[ℝ] E) (e : E) (w : F) : sesq T e w = ⟪e, T w⟫_ℝ := rfl
  have h_step_δ : ∀ {δ : ℝ}, 0 < δ →
      |∫ y, cutoffFun n δ y * ⟪φ y, fAu y⟫_ℝ| ≤
        C_main * (∑ j ∈ Finset.Icc 1 m, ∫ y, G j y) +
          C_err * ∫ y, Set.indicator (closedBall 0 (2 * δ)) G_sum y := by
    intro δ hδ
    let ψ : EuclideanSpace ℝ (Fin n) → (F →L[ℝ] ℝ) :=
      fun y ↦ cutoffFun n δ y • sesq (factorialPoly K y) (φ y)
    have hψ_zero_ball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, ψ z = 0 := fun z hz ↦ by
      simp [ψ, cutoffFun_eq_zero_of_mem_closedBall hδ (ball_subset_closedBall hz)]
    have hψ_cd : ContDiff ℝ (m : ℕ) ψ := by
      rw [contDiff_iff_contDiffAt]; intro y
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ
      · exact (contDiffAt_const (c := (0 : F →L[ℝ] ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.mono (isOpen_ball.mem_nhds hy) fun z hz ↦ hψ_zero_ball z hz)
      · have hy_ne : y ≠ 0 := fun h0 ↦ hy (by simp [h0, hδ])
        have hφ_at : ContDiffAt ℝ (m : ℕ) φ y :=
          (hφ_reg.contDiffAt (isOpen_compl_singleton.mem_nhds hy_ne)).of_le (by simp)
        have hK_at : ContDiffAt ℝ (m : ℕ) (factorialPoly K) y :=
          (contDiff_factorialPoly K).contDiffAt.of_le (by simp)
        exact ((contDiff_cutoffFun n δ).contDiffAt.of_le (by simp)).smul
          (sesq.isBoundedBilinearMap.contDiff.contDiffAt.comp y (hK_at.prodMk hφ_at))
    let evalB : (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)
    let total : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ ∑ α : TauCeti.MultiIndex n m, (TauCeti.iteratedPartialDeriv α.1 ψ y) (L α (fAu y))
    have hterm_int : ∀ α : TauCeti.MultiIndex n m,
        Integrable (fun y ↦ (TauCeti.iteratedPartialDeriv α.1 ψ y) (L α (fAu y))) volume :=
      fun α ↦ by
        have hdpsi : ContDiff ℝ (0 : ℕ) (TauCeti.iteratedPartialDeriv α.1 ψ) :=
          contDiff_iteratedPartialDeriv_of_le α.1 (by simp [α.2]) hψ_cd
        have hc : Continuous (fun y ↦ (TauCeti.iteratedPartialDeriv α.1 ψ y) (L α (fAu y))) :=
          evalB.isBoundedBilinearMap.continuous.comp
            (hdpsi.continuous.prodMk ((L α).continuous.comp hfAu_cd.continuous))
        have hs : HasCompactSupport
            (fun y ↦ (TauCeti.iteratedPartialDeriv α.1 ψ y) (L α (fAu y))) :=
          HasCompactSupport.of_support_subset_isCompact hfAu_supp fun y hy ↦
            subset_tsupport _ fun h0 ↦ hy (by simp [h0])
        exact hc.integrable_of_hasCompactSupport hs
    have htotal_int_zero : ∫ y, total y = 0 := by
      dsimp only [total]
      rw [integral_sum_finset _ fun α _ ↦ hterm_int α]
      have hibp : ∀ α : TauCeti.MultiIndex n m,
          ∫ y, (TauCeti.iteratedPartialDeriv α.1 ψ y) (L α (fAu y)) =
            (-1 : ℝ) ^ m * ∫ y, ψ y (L α (TauCeti.iteratedPartialDeriv α.1 fAu y)) := fun α ↦ by
        have hg_cd : ContDiff ℝ ∞ (fun y ↦ L α (fAu y)) := (L α).contDiff.comp hfAu_cd
        have hg_supp : HasCompactSupport (fun y ↦ L α (fAu y)) :=
          HasCompactSupport.of_support_subset_isCompact hfAu_supp fun y hy ↦
            subset_tsupport _ fun h0 ↦ hy (by simp [h0])
        have h := integral_iteratedPartialDeriv_bilinear_eq evalB α.1
          (by simpa [α.2] using hψ_cd) hg_cd hg_supp
        have hclm : (fun y ↦ TauCeti.iteratedPartialDeriv α.1 (fun z ↦ L α (fAu z)) y) =
            fun y ↦ L α (TauCeti.iteratedPartialDeriv α.1 fAu y) :=
          funext fun y ↦ iteratedPartialDeriv_clm_comp (L α) α.1
            (hfAu_cd.contDiffAt.of_le (by simp))
        simpa [evalB, α.2, hclm] using h
      simp_rw [hibp, ← Finset.mul_sum]
      have hrhs_int : ∀ α : TauCeti.MultiIndex n m,
          Integrable (fun y ↦ ψ y (L α (TauCeti.iteratedPartialDeriv α.1 fAu y))) volume :=
        fun α ↦ by
          have hc : Continuous (fun y ↦ ψ y (L α (TauCeti.iteratedPartialDeriv α.1 fAu y))) :=
            evalB.isBoundedBilinearMap.continuous.comp (hψ_cd.continuous.prodMk
              ((L α).continuous.comp
                (contDiff_iteratedPartialDeriv_of_le (m := (0 : ℕ)) α.1 (by simp)
                  hfAu_cd).continuous))
          have hs : HasCompactSupport
              (fun y ↦ ψ y (L α (TauCeti.iteratedPartialDeriv α.1 fAu y))) :=
            HasCompactSupport.of_support_subset_isCompact
              (hasCompactSupport_iteratedPartialDeriv α.1 hfAu_supp) fun y hy ↦
                subset_tsupport _ fun h0 ↦ hy (by simp [h0])
          exact hc.integrable_of_hasCompactSupport hs
      rw [← integral_sum_finset _ fun α _ ↦ hrhs_int α]
      have hzero_LA : constCoeffApply L fAu = 0 :=
        constCoeffApply_comp_eq_zero_of_symbol_comp_eq_zero hLA hu
      have hcongr : (fun y ↦ ∑ α : TauCeti.MultiIndex n m,
          ψ y (L α (TauCeti.iteratedPartialDeriv α.1 fAu y))) = fun _ ↦ (0 : ℝ) := by
        ext y; rw [← map_sum, ← constCoeffApply_eq_sum, hzero_LA, Pi.zero_apply, map_zero]
      simp [hcongr]
    let mainFun : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ cutoffFun n δ y * ⟪φ y, fAu y⟫_ℝ
    have hmain_int : Integrable mainFun volume :=
      (continuous_cutoffFun_mul_inner hδ hφ_reg.continuousOn
        hfAu_cd.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hfAu_supp fun y hy ↦
          subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
    have htotal_int : Integrable total volume := integrable_sum_finset _ fun α _ ↦ hterm_int α
    let rem : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ total y - mainFun y
    have hrem_int : Integrable (fun y ↦ |rem y|) volume := (htotal_int.sub hmain_int).abs
    have hmain_eq_neg_rem : ∫ y, mainFun y = -∫ y, rem y := by
      have hsub : ∫ y, rem y = (∫ y, total y) - ∫ y, mainFun y := by
        dsimp only [rem]; exact integral_sub htotal_int hmain_int
      linarith
    let term_b (α : TauCeti.MultiIndex n m) (β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
      (∏ i : Fin n, (Nat.choose (α.1 i) (β i) : ℝ)) * cutoffFun n δ y *
        ⟪TauCeti.iteratedPartialDeriv (α.1 - β) φ y,
          TauCeti.iteratedPartialDeriv β (factorialPoly K) y (L α (fAu y))⟫_ℝ
    let term_gb (α : TauCeti.MultiIndex n m) (γ β : Fin n → ℕ)
        (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
      (∏ i : Fin n, (Nat.choose (α.1 i) (γ i) : ℝ)) *
        (∏ i : Fin n, (Nat.choose ((α.1 - γ) i) (β i) : ℝ)) *
        TauCeti.iteratedPartialDeriv γ (cutoffFun n δ) y *
        ⟪TauCeti.iteratedPartialDeriv (α.1 - γ - β) φ y,
          TauCeti.iteratedPartialDeriv β (factorialPoly K) y (L α (fAu y))⟫_ℝ
    have hrem_ptwise : ∀ y : EuclideanSpace ℝ (Fin n),
        |rem y| ≤ C_main * G_icc y + C_err * Set.indicator (closedBall 0 (2 * δ)) G_sum y := by
      intro y
      by_cases hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ
      · have hdpsi0 : ∀ α : TauCeti.MultiIndex n m, TauCeti.iteratedPartialDeriv α.1 ψ y = 0 :=
          fun α ↦ by
            have hsupp : y ∉ tsupport ψ := fun hmem ↦
              closure_minimal (t := (ball 0 δ)ᶜ)
                (fun z hz hzb ↦ Function.mem_support.mp hz (hψ_zero_ball z hzb))
                isOpen_ball.isClosed_compl hmem hy_ball
            exact image_eq_zero_of_notMem_tsupport
              fun hm ↦ hsupp (tsupport_iteratedPartialDeriv_subset α.1 ψ hm)
        have hm0 : mainFun y = 0 := by
          simp [mainFun, cutoffFun_eq_zero_of_mem_closedBall hδ (ball_subset_closedBall hy_ball)]
        have hr0 : rem y = 0 := by simp [rem, total, hdpsi0, hm0]
        rw [hr0, abs_zero]
        have h1 : 0 ≤ G_icc y := Finset.sum_nonneg fun j _ ↦ hG_nn j y
        have h2 : 0 ≤ Set.indicator (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δ)) G_sum y :=
          Set.indicator_nonneg (fun z _ ↦ Finset.sum_nonneg fun j _ ↦ hG_nn j z) y
        have hCe : 0 ≤ C_err :=
          Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun γ _ ↦ Finset.sum_nonneg fun β _ ↦ by
            have := hmBump_nn γ.1; have := hcK_nn β.1; positivity
        positivity
      · have hy_ne : y ≠ 0 := fun h0 ↦ hy_ball (by simp [h0, hδ])
        have hφ_m : ContDiffAt ℝ (m : ℕ) φ y :=
          (hφ_reg.contDiffAt (isOpen_compl_singleton.mem_nhds hy_ne)).of_le (by simp)
        have hleib : ∀ α : TauCeti.MultiIndex n m,
            (TauCeti.iteratedPartialDeriv α.1 ψ y) (L α (fAu y)) =
              ∑ γ ∈ subMultiIndexFinset α.1,
                ∑ β ∈ subMultiIndexFinset (α.1 - γ.1), term_gb α γ.1 β.1 y := fun α ↦ by
          let smulB : ℝ →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
          have hχ_cd : ContDiffAt ℝ (∑ i, α.1 i : ℕ) (cutoffFun n δ) y :=
            (contDiff_cutoffFun n δ).contDiffAt.of_le (by simp)
          have hsesq_cd : ContDiffAt ℝ (∑ i, α.1 i : ℕ)
              (fun z ↦ sesq (factorialPoly K z) (φ z)) y :=
            sesq.isBoundedBilinearMap.contDiff.contDiffAt.comp y
              (((contDiff_factorialPoly K).contDiffAt.of_le (by simp)).prodMk
                (by simpa [α.2] using hφ_m))
          have h1 := iteratedPartialDeriv_bilinear smulB α.1 hχ_cd hsesq_cd
          have hψ_eq : ψ = fun z ↦ smulB (cutoffFun n δ z) (sesq (factorialPoly K z) (φ z)) := rfl
          rw [hψ_eq, h1]
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smulB,
            ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          have hle_sum : ∑ i : Fin n, (α.1 - γ.1) i ≤ m :=
            (Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _).trans_eq α.2
          have h2 := iteratedPartialDeriv_bilinear sesq (α.1 - γ.1)
            ((contDiff_factorialPoly K).contDiffAt.of_le (by simp))
            (hφ_m.of_le (by exact_mod_cast hle_sum))
          rw [h2]
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, hsesq_apply, smul_eq_mul,
            Finset.mul_sum, term_gb]
          exact Finset.sum_congr rfl fun β _ ↦ by ring
        let γ0 (α : TauCeti.MultiIndex n m) : { γ : Fin n → ℕ // ∀ i, γ i ≤ α.1 i } :=
          ⟨0, fun _ ↦ Nat.zero_le _⟩
        let βtop (α : TauCeti.MultiIndex n m) : { β : Fin n → ℕ // ∀ i, β i ≤ α.1 i } :=
          ⟨α.1, fun _ ↦ le_rfl⟩
        have hrem_split : rem y =
            (∑ α : TauCeti.MultiIndex n m,
              ∑ β ∈ (subMultiIndexFinset α.1).erase (βtop α), term_b α β.1 y) +
            (∑ α : TauCeti.MultiIndex n m,
              ∑ γ ∈ (subMultiIndexFinset α.1).erase (γ0 α),
                ∑ β ∈ subMultiIndexFinset (α.1 - γ.1), term_gb α γ.1 β.1 y) := by
          have hmain_sum : mainFun y = ∑ α : TauCeti.MultiIndex n m,
              cutoffFun n δ y * ⟪φ y, K α (L α (fAu y))⟫_ℝ := by
            dsimp only [mainFun]
            rw [← Finset.mul_sum, ← inner_sum]
            have hid : (∑ α : TauCeti.MultiIndex n m, K α (L α (fAu y))) = fAu y := by
              simpa [FunLike.coe_sum, Finset.sum_apply] using DFunLike.congr_fun hKL (fAu y)
            rw [hid]
          have htot_split : total y = mainFun y +
              ((∑ α : TauCeti.MultiIndex n m,
                ∑ β ∈ (subMultiIndexFinset α.1).erase (βtop α), term_b α β.1 y) +
              (∑ α : TauCeti.MultiIndex n m,
                ∑ γ ∈ (subMultiIndexFinset α.1).erase (γ0 α),
                  ∑ β ∈ subMultiIndexFinset (α.1 - γ.1), term_gb α γ.1 β.1 y)) := by
            rw [hmain_sum]; dsimp only [total]; simp_rw [hleib]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [← Finset.add_sum_erase _ _ (mem_subMultiIndexFinset α.1 (γ0 α)), ← add_assoc]
            congr 1
            have hsub0 : α.1 - (γ0 α).1 = α.1 := by ext i; simp [γ0]
            have hcast : (∑ β ∈ subMultiIndexFinset (α.1 - (γ0 α).1), term_gb α (γ0 α).1 β.1 y) =
                ∑ β ∈ subMultiIndexFinset α.1, term_b α β.1 y := by
              have hgb0 : ∀ β : Fin n → ℕ, term_gb α (γ0 α).1 β y = term_b α β y := fun β ↦ by
                dsimp only [term_gb, term_b, γ0]
                have hs : α.1 - 0 = α.1 := by ext i; simp
                rw [hs]; simp
              rw [Finset.sum_congr rfl fun β _ ↦ hgb0 β.1, hsub0]
            rw [hcast, ← Finset.add_sum_erase _ _ (mem_subMultiIndexFinset α.1 (βtop α))]
            congr 1
            have hself : α.1 - (βtop α).1 = 0 := by ext i; simp [βtop]
            simp [term_b, βtop, hself]
          dsimp only [rem]; linarith
        rw [hrem_split]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · dsimp only [C_main]; rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
          rcases Finset.mem_erase.mp hβ with ⟨hβ_ne, _⟩
          have hβ_le : ∑ i : Fin n, β.1 i ≤ m :=
            (Finset.sum_le_sum fun i _ ↦ β.2 i).trans_eq α.2
          have hβ_lt : ∑ i : Fin n, β.1 i < m := by
            by_contra hge; push Not at hge
            have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ β.2 i).mp (by linarith [α.2])
            exact hβ_ne (Subtype.ext (funext fun i ↦ hall i (Finset.mem_univ i)))
          let ν := α.1 - β.1
          let j := ∑ i : Fin n, ν i
          have hj_eq : j = m - ∑ i : Fin n, β.1 i := by
            have hadd : ∑ i : Fin n, (ν i + β.1 i) = ∑ i : Fin n, α.1 i :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (β.2 i)
            rw [Finset.sum_add_distrib, α.2] at hadd; dsimp only [j]; omega
          have hj_icc : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hdphi_le : ‖TauCeti.iteratedPartialDeriv ν φ y‖ ≤ ‖iteratedFDeriv ℝ j φ y‖ :=
            norm_iteratedPartialDeriv_le_iteratedFDeriv ν
              (hφ_m.of_le (by exact_mod_cast (Finset.mem_Icc.mp hj_icc).2))
          have hdK_le : ‖TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))‖ ≤
              cK_fun β.1 * ‖y‖ ^ j * (‖L α‖ * ‖fAu y‖) := by
            calc ‖TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))‖
                ≤ ‖TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y‖ * ‖L α (fAu y)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (cK_fun β.1 * ‖y‖ ^ (m - ∑ i : Fin n, β.1 i)) * (‖L α‖ * ‖fAu y‖) :=
                  mul_le_mul (hcK_le hβ_le y) (ContinuousLinearMap.le_opNorm _ _)
                    (norm_nonneg _) (by have := hcK_nn β.1; positivity)
              _ = cK_fun β.1 * ‖y‖ ^ j * (‖L α‖ * ‖fAu y‖) := by rw [← hj_eq]
          have hinner_le : |⟪TauCeti.iteratedPartialDeriv ν φ y,
                TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))⟫_ℝ| ≤
              cK_fun β.1 * ‖L α‖ * G j y := by
            calc |⟪TauCeti.iteratedPartialDeriv ν φ y,
                    TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))⟫_ℝ|
                ≤ ‖iteratedFDeriv ℝ j φ y‖ * (cK_fun β.1 * ‖y‖ ^ j * (‖L α‖ * ‖fAu y‖)) :=
                  (abs_real_inner_le_norm _ _).trans
                    (mul_le_mul hdphi_le hdK_le (norm_nonneg _) (norm_nonneg _))
              _ = cK_fun β.1 * ‖L α‖ * G j y := by dsimp only [G]; ring
          let ch : ℝ := ∏ i : Fin n, (Nat.choose (α.1 i) (β.1 i) : ℝ)
          have hch_nn : 0 ≤ ch := by dsimp only [ch]; positivity
          dsimp only [term_b]
          rw [abs_mul, abs_mul, abs_of_nonneg hch_nn]
          calc ch * |cutoffFun n δ y| *
                |⟪TauCeti.iteratedPartialDeriv ν φ y,
                  TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))⟫_ℝ|
              ≤ ch * 1 * (cK_fun β.1 * ‖L α‖ * G j y) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (abs_cutoffFun_le_one n δ y) hch_nn)
                  hinner_le (abs_nonneg _) (by linarith)
            _ ≤ ch * cK_fun β.1 * ‖L α‖ * G_icc y := by
                have hG_le := Finset.single_le_sum (fun l _ ↦ hG_nn l y) hj_icc
                have : 0 ≤ ch * cK_fun β.1 * ‖L α‖ := by have := hcK_nn β.1; positivity
                nlinarith
        · by_cases hy_out : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δ)
          · rw [Set.indicator_of_mem hy_out]; dsimp only [C_err]; rw [Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
            rw [Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ hγ ↦ ?_)
            rcases Finset.mem_erase.mp hγ with ⟨hγ_ne, _⟩
            have hγ_pos : 1 ≤ ∑ i : Fin n, γ.1 i := by
              by_contra h0; push Not at h0
              have hz : ∑ i : Fin n, γ.1 i = 0 := by omega
              exact hγ_ne (Subtype.ext (funext fun i ↦
                Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i)))
            rw [Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
            let r := ∑ i : Fin n, γ.1 i
            let ν := α.1 - γ.1 - β.1
            let j := ∑ i : Fin n, ν i
            have hβ_le : ∑ i : Fin n, β.1 i ≤ m :=
              (Finset.sum_le_sum fun i _ ↦ (β.2 i).trans (Nat.sub_le _ _)).trans_eq α.2
            have hrj_eq : m - ∑ i : Fin n, β.1 i = r + j := by
              have h1 : ∑ i : Fin n, (ν i + β.1 i) = ∑ i : Fin n, (α.1 - γ.1) i :=
                Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (β.2 i)
              have h2 : ∑ i : Fin n, ((α.1 - γ.1) i + γ.1 i) = ∑ i : Fin n, α.1 i :=
                Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (γ.2 i)
              rw [Finset.sum_add_distrib] at h1 h2; rw [α.2] at h2
              dsimp only [r, j] at h1 h2 ⊢; omega
            have hj_le : j ≤ m := by omega
            have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
            have hdphi_le : ‖TauCeti.iteratedPartialDeriv ν φ y‖ ≤ ‖iteratedFDeriv ℝ j φ y‖ :=
              norm_iteratedPartialDeriv_le_iteratedFDeriv ν (hφ_m.of_le (by exact_mod_cast hj_le))
            have hdchi_le : |TauCeti.iteratedPartialDeriv γ.1 (cutoffFun n δ) y| ≤
                mBump_fun γ.1 * δ⁻¹ ^ r := by
              rw [iteratedPartialDeriv_cutoffFun_of_pos hγ_pos, abs_neg, abs_mul,
                abs_of_pos (pow_pos (inv_pos.mpr hδ) r), mul_comm]
              exact mul_le_mul_of_nonneg_right (hmBump_le γ.1 _) (by positivity)
            have hscale_le : δ⁻¹ ^ r * ‖y‖ ^ (r + j) ≤ (2 : ℝ) ^ r * ‖y‖ ^ j := by
              have hdy : δ⁻¹ * ‖y‖ ≤ 2 :=
                (inv_mul_le_iff₀ hδ).mpr (by linarith [mem_closedBall_zero_iff.mp hy_out])
              calc δ⁻¹ ^ r * ‖y‖ ^ (r + j)
                  = (δ⁻¹ * ‖y‖) ^ r * ‖y‖ ^ j := by rw [pow_add, mul_pow]; ring
                _ ≤ (2 : ℝ) ^ r * ‖y‖ ^ j :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdy r)
                      (by positivity)
            have hdK_le : ‖TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))‖ ≤
                cK_fun β.1 * ‖y‖ ^ (r + j) * (‖L α‖ * ‖fAu y‖) := by
              calc ‖TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))‖
                  ≤ (cK_fun β.1 * ‖y‖ ^ (m - ∑ i : Fin n, β.1 i)) * (‖L α‖ * ‖fAu y‖) :=
                    (ContinuousLinearMap.le_opNorm _ _).trans
                      (mul_le_mul (hcK_le hβ_le y) (ContinuousLinearMap.le_opNorm _ _)
                        (norm_nonneg _) (by have := hcK_nn β.1; positivity))
                _ = cK_fun β.1 * ‖y‖ ^ (r + j) * (‖L α‖ * ‖fAu y‖) := by rw [hrj_eq]
            let ch : ℝ := (∏ i : Fin n, (Nat.choose (α.1 i) (γ.1 i) : ℝ)) *
              (∏ i : Fin n, (Nat.choose ((α.1 - γ.1) i) (β.1 i) : ℝ))
            have hch_nn : 0 ≤ ch := by dsimp only [ch]; positivity
            have hprod_le : |TauCeti.iteratedPartialDeriv γ.1 (cutoffFun n δ) y| *
                  |⟪TauCeti.iteratedPartialDeriv ν φ y,
                    TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))⟫_ℝ| ≤
                mBump_fun γ.1 * (2 : ℝ) ^ r * cK_fun β.1 * ‖L α‖ * G_sum y := by
              calc |TauCeti.iteratedPartialDeriv γ.1 (cutoffFun n δ) y| *
                    |⟪TauCeti.iteratedPartialDeriv ν φ y,
                      TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))⟫_ℝ|
                  ≤ (mBump_fun γ.1 * δ⁻¹ ^ r) *
                      (‖iteratedFDeriv ℝ j φ y‖ *
                        (cK_fun β.1 * ‖y‖ ^ (r + j) * (‖L α‖ * ‖fAu y‖))) :=
                    mul_le_mul hdchi_le ((abs_real_inner_le_norm _ _).trans
                      (mul_le_mul hdphi_le hdK_le (norm_nonneg _) (norm_nonneg _)))
                      (abs_nonneg _) (by have := hmBump_nn γ.1; positivity)
                _ = mBump_fun γ.1 * cK_fun β.1 * ‖L α‖ * ‖fAu y‖ *
                      ‖iteratedFDeriv ℝ j φ y‖ * (δ⁻¹ ^ r * ‖y‖ ^ (r + j)) := by ring
                _ ≤ mBump_fun γ.1 * cK_fun β.1 * ‖L α‖ * ‖fAu y‖ *
                      ‖iteratedFDeriv ℝ j φ y‖ * ((2 : ℝ) ^ r * ‖y‖ ^ j) :=
                    mul_le_mul_of_nonneg_left hscale_le
                      (by have := hmBump_nn γ.1; have := hcK_nn β.1; positivity)
                _ = mBump_fun γ.1 * (2 : ℝ) ^ r * cK_fun β.1 * ‖L α‖ * G j y := by
                    dsimp only [G]; ring
                _ ≤ mBump_fun γ.1 * (2 : ℝ) ^ r * cK_fun β.1 * ‖L α‖ * G_sum y :=
                    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ ↦ hG_nn l y) hj_mem)
                      (by have := hmBump_nn γ.1; have := hcK_nn β.1; positivity)
            change |ch * TauCeti.iteratedPartialDeriv γ.1 (cutoffFun n δ) y *
              ⟪TauCeti.iteratedPartialDeriv ν φ y,
                TauCeti.iteratedPartialDeriv β.1 (factorialPoly K) y (L α (fAu y))⟫_ℝ| ≤
              ch * mBump_fun γ.1 * (2 : ℝ) ^ r * cK_fun β.1 * ‖L α‖ * G_sum y
            rw [abs_mul, abs_mul, abs_of_nonneg hch_nn, mul_assoc ch]
            exact (mul_le_mul_of_nonneg_left hprod_le hch_nn).trans_eq (by ring)
          · rw [Set.indicator_of_notMem hy_out, mul_zero]
            have h2d : 2 * δ < ‖y‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hy_out)
            have h0_err : ∀ (α : TauCeti.MultiIndex n m)
                (γ : { γ : Fin n → ℕ // ∀ i, γ i ≤ α.1 i }),
                γ ∈ (subMultiIndexFinset α.1).erase (γ0 α) →
                TauCeti.iteratedPartialDeriv γ.1 (cutoffFun n δ) y = 0 := fun α γ hγ ↦ by
              rcases Finset.mem_erase.mp hγ with ⟨hγ_ne, _⟩
              have hγ_pos : 1 ≤ ∑ i : Fin n, γ.1 i := by
                by_contra h0; push Not at h0
                have hz : ∑ i : Fin n, γ.1 i = 0 := by omega
                exact hγ_ne (Subtype.ext (funext fun i ↦
                  Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i)))
              rw [iteratedPartialDeriv_cutoffFun_of_pos hγ_pos]
              have hnot : δ⁻¹ • y ∉ tsupport (TauCeti.iteratedPartialDeriv γ.1 (baseBump n)) := by
                intro hmem
                have hcb : δ⁻¹ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 := by
                  simpa [ContDiffBump.tsupport_eq, baseBump] using
                    tsupport_iteratedPartialDeriv_subset γ.1 (baseBump n) hmem
                rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (inv_pos.mpr hδ)] at hcb
                linarith [(inv_mul_le_iff₀ hδ).mp hcb]
              rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, neg_zero]
            have hsum_zero : (∑ α : TauCeti.MultiIndex n m,
                ∑ γ ∈ (subMultiIndexFinset α.1).erase (γ0 α),
                  ∑ β ∈ subMultiIndexFinset (α.1 - γ.1), term_gb α γ.1 β.1 y) = 0 :=
              Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun γ hγ ↦
                Finset.sum_eq_zero fun β _ ↦ by simp [term_gb, h0_err α γ hγ]
            rw [hsum_zero, abs_zero]
    have hind_int : Integrable (Set.indicator (closedBall 0 (2 * δ)) G_sum) volume :=
      hG_sum_int.indicator measurableSet_closedBall
    have hmaj_int : Integrable
        (fun y ↦ C_main * G_icc y + C_err * Set.indicator (closedBall 0 (2 * δ)) G_sum y)
        volume := (hG_icc_int.const_mul C_main).add (hind_int.const_mul C_err)
    calc |∫ y, mainFun y|
        = |∫ y, rem y| := by rw [hmain_eq_neg_rem, abs_neg]
      _ ≤ ∫ y, |rem y| := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm rem
      _ ≤ ∫ y, (C_main * G_icc y + C_err * Set.indicator (closedBall 0 (2 * δ)) G_sum y) :=
          integral_mono hrem_int hmaj_int hrem_ptwise
      _ = C_main * (∫ y, G_icc y) + C_err * ∫ y, Set.indicator (closedBall 0 (2 * δ)) G_sum y := by
          rw [integral_add (hG_icc_int.const_mul C_main) (hind_int.const_mul C_err),
            integral_const_mul, integral_const_mul]
      _ = C_main * (∑ j ∈ Finset.Icc 1 m, ∫ y, G j y) +
            C_err * ∫ y, Set.indicator (closedBall 0 (2 * δ)) G_sum y := by
          congr 2
          exact integral_sum_finset _ fun j hj ↦
            hG_int j (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
  let δseq : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹
  have hδseq_pos : ∀ N, 0 < δseq N := fun N ↦ by dsimp only [δseq]; positivity
  have hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ 0 := by
    rw [ae_iff]; simp
  have htendsto_main : Tendsto
      (fun N ↦ |∫ y, cutoffFun n (δseq N) y * ⟪φ y, fAu y⟫_ℝ|) atTop
      (𝓝 |∫ y, ⟪φ y, fAu y⟫_ℝ|) := by
    refine Filter.Tendsto.abs <| tendsto_integral_of_dominated_convergence (G 0)
      (fun N ↦ (continuous_cutoffFun_mul_inner (hδseq_pos N) hφ_reg.continuousOn
        hfAu_cd.continuous).aestronglyMeasurable)
      (hG_int 0 (by simp)) (fun N ↦ Filter.Eventually.of_forall fun y ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      calc |cutoffFun n (δseq N) y| * |⟪φ y, fAu y⟫_ℝ|
          ≤ 1 * (‖φ y‖ * ‖fAu y‖) :=
            mul_le_mul (abs_cutoffFun_le_one n (δseq N) y) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) zero_le_one
        _ = G 0 y := by simp [G, mul_comm]
    · filter_upwards [hae_ne] with y hy_ne
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_two_inv_nat_lt (norm_pos_iff.mpr hy_ne)] with N h2d
      rw [cutoffFun_eq_one_of_two_mul_lt (hδseq_pos N) h2d, one_mul]
  have htendsto_err : Tendsto
      (fun N ↦ ∫ y, Set.indicator (closedBall 0 (2 * δseq N)) G_sum y) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence G_sum
      (fun N ↦ hG_sum_int.aestronglyMeasurable.indicator measurableSet_closedBall)
      hG_sum_int (fun N ↦ Filter.Eventually.of_forall fun y ↦ ?_) ?_
    · by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δseq N)
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ hG_nn j y)]
      · rw [Set.indicator_of_notMem hy, norm_zero]
        exact Finset.sum_nonneg fun j _ ↦ hG_nn j y
    · filter_upwards [hae_ne] with y hy_ne
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_two_inv_nat_lt (norm_pos_iff.mpr hy_ne)] with N h2d
      have hnot : y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * δseq N) :=
        fun hmem ↦ not_lt_of_ge (mem_closedBall_zero_iff.mp hmem) h2d
      rw [Set.indicator_of_notMem hnot]
  have htendsto_rhs : Tendsto
      (fun N ↦ C_main * (∑ j ∈ Finset.Icc 1 m, ∫ y, G j y) +
        C_err * ∫ y, Set.indicator (closedBall 0 (2 * δseq N)) G_sum y)
      atTop (𝓝 (C_main * ∑ j ∈ Finset.Icc 1 m, ∫ y, G j y)) := by
    simpa using tendsto_const_nhds.add (htendsto_err.const_mul C_err)
  exact le_of_tendsto_of_tendsto htendsto_main htendsto_rhs
    (Filter.Eventually.of_forall fun N ↦ h_step_δ (hδseq_pos N))

/-- **Bousquet--Van Schaftingen canceling duality estimate** (Bousquet and Van Schaftingen 2014,
Lemma 2.2): for every injectively elliptic canceling constant-coefficient homogeneous operator `A`
of order `k` between finite-dimensional spaces `V, E` (`E` an inner product space), pairing
`A(D)u` against `φ ∈ C^{d k}(ℝⁿ \ {0}; E)` (`d = finrank ℝ V`) with locally integrable weighted
derivatives is bounded by the `1 ≤ j ≤ d k` weighted derivative integrals. -/
theorem bousquet_vanSchaftingen_canceling_duality
    {n k : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (hEll : IsInjectivelyElliptic A) (hCan : IsCanceling A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → V), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ (φ : EuclideanSpace ℝ (Fin n) → E),
        ContDiffOn ℝ ((Module.finrank ℝ V * k : ℕ) : ℕ∞ω) φ
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) →
        (∀ j ∈ Finset.range (Module.finrank ℝ V * k + 1),
          LocallyIntegrable (fun x ↦ ‖x‖ ^ j * ‖iteratedFDeriv ℝ j φ x‖) volume) →
        |∫ x, ⟪φ x, constCoeffApply A u x⟫_ℝ| ≤
          C * ∑ j ∈ Finset.Icc 1 (Module.finrank ℝ V * k),
            ∫ x, ‖constCoeffApply A u x‖ * ‖x‖ ^ j * ‖iteratedFDeriv ℝ j φ x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, le_rfl, fun u _ _ φ _ _ ↦ ?_⟩
    have hE0 : ∀ e : E, e = 0 := fun e ↦
      (isCanceling_iff A).mp hCan e fun ξ hξ ↦ absurd (Subsingleton.elim ξ 0) hξ
    simp [hE0 (constCoeffApply A u _)]
  · rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hd0 | hd
    · refine ⟨0, le_rfl, fun u _ _ φ _ _ ↦ ?_⟩
      have hsubV : Subsingleton V := Module.finrank_zero_iff.mp hd0
      have hu0 : u = 0 := funext fun x ↦ Subsingleton.elim (u x) 0
      simp [hu0]
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine ⟨0, le_rfl, fun u _ _ φ _ _ ↦ ?_⟩
        have hA0 : A TauCeti.MultiIndex.zero = 0 := by
          ext v
          refine (isCanceling_iff_forall_exists A).mp hCan (A TauCeti.MultiIndex.zero v)
            fun ξ _ ↦ ⟨v, ?_⟩
          rw [constCoeffSymbol_apply, Finset.univ_unique]
          simp [TauCeti.MultiIndex.eq_zero]
        have hAu0 : ∀ x, constCoeffApply A u x = 0 := fun x ↦ by
          rw [constCoeffApply_eq_sum, Finset.univ_unique]
          simp [TauCeti.MultiIndex.eq_zero, hA0]
        simp [hAu0]
      · obtain ⟨_, L, hL_coc, hLA⟩ := exists_cocanceling_annihilator A hEll hCan
        obtain ⟨K, hKL⟩ := exists_left_inverse_of_isCocanceling hL_coc
        exact duality_estimate_of_cocanceling_leftInverse hn A L hLA K hKL

/-- Constant-coefficient operator wrapper for `bousquet_vanSchaftingen_canceling_duality`: applies
to any operator `P` satisfying `IsConstantCoeffOp n k P` via an injectively elliptic canceling
representing family `A`. -/
theorem bousquet_vanSchaftingen_canceling_duality_of_isConstantCoeffOp
    {n k : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : (EuclideanSpace ℝ (Fin n) → V) → (EuclideanSpace ℝ (Fin n) → E)}
    {A : TauCeti.MultiIndex n k → (V →L[ℝ] E)}
    (hPA : ∀ u, ContDiff ℝ ∞ u → HasCompactSupport u → ∀ x, P u x = constCoeffApply A u x)
    (hEll : IsInjectivelyElliptic A) (hCan : IsCanceling A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → V), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ (φ : EuclideanSpace ℝ (Fin n) → E),
        ContDiffOn ℝ ((Module.finrank ℝ V * k : ℕ) : ℕ∞ω) φ
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) →
        (∀ j ∈ Finset.range (Module.finrank ℝ V * k + 1),
          LocallyIntegrable (fun x ↦ ‖x‖ ^ j * ‖iteratedFDeriv ℝ j φ x‖) volume) →
        |∫ x, ⟪φ x, P u x⟫_ℝ| ≤
          C * ∑ j ∈ Finset.Icc 1 (Module.finrank ℝ V * k),
            ∫ x, ‖P u x‖ * ‖x‖ ^ j * ‖iteratedFDeriv ℝ j φ x‖ := by
  obtain ⟨C, hC, hbound⟩ := bousquet_vanSchaftingen_canceling_duality A hEll hCan
  refine ⟨C, hC, fun u hu hu_supp φ hφ_reg hφ_loc ↦ ?_⟩
  have hPu : P u = constCoeffApply A u := funext (hPA u hu hu_supp)
  simpa only [hPu] using hbound u hu hu_supp φ hφ_reg hφ_loc

/-- Concrete witness: first-order canceling duality estimate for the scalar gradient operator
`gradOp n` in dimension `n ≥ 2` (in particular for `gradOp 2`). -/
theorem gradOp_duality_estimate {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        ContDiffOn ℝ (1 : ℕ∞ω) φ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) →
        LocallyIntegrable (fun x ↦ ‖φ x‖) volume →
        LocallyIntegrable (fun x ↦ ‖x‖ * ‖iteratedFDeriv ℝ 1 φ x‖) volume →
        |∫ x, ⟪φ x, constCoeffApply (gradOp n) u x⟫_ℝ| ≤
          C * ∫ x, ‖constCoeffApply (gradOp n) u x‖ * ‖x‖ * ‖iteratedFDeriv ℝ 1 φ x‖ := by
  obtain ⟨C, hC, hbound⟩ := bousquet_vanSchaftingen_canceling_duality (gradOp n)
    (isInjectivelyElliptic_gradOp n) (isCanceling_gradOp hn)
  have hfr : Module.finrank ℝ ℝ * 1 = 1 := by simp
  refine ⟨C, hC, fun u hu hu_supp φ hφ_reg hφ0 hφ1 ↦ ?_⟩
  have hloc : ∀ j ∈ Finset.range (Module.finrank ℝ ℝ * 1 + 1),
      LocallyIntegrable (fun x ↦ ‖x‖ ^ j * ‖iteratedFDeriv ℝ j φ x‖) volume := by
    rw [hfr]
    intro j hj
    rcases Finset.mem_range.mp hj with hj'
    interval_cases j
    · simpa using hφ0
    · simpa using hφ1
  have h := hbound u hu hu_supp φ (by simpa [hfr] using hφ_reg) hloc
  simpa [hfr] using h

end DualityEstimate

end CancelingOperator
