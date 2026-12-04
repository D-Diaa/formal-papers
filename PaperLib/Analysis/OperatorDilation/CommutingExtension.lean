/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.AndoDilation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Multivariate Polynomial Evaluation, Joint Spectrum, and Commuting Extensions

This module develops three reusable pillars of multivariable operator dilation theory on complex
Hilbert spaces:

1. **Multivariate polynomial evaluation (`evalMonomial`, `evalTuple`)**: ordered polynomial
   calculus for `n`-tuples of bounded operators on a complex inner-product space, including
   multiplicativity for commuting tuples, compatibility with commutative `C⋆`-algebra `aeval`,
   intertwining along isometries, compression identities, and polynomial substitution.
2. **Joint spectrum and Gelfand duality (`jointSpectrum`)**: character-space joint spectrum of
   commuting normal `n`-tuples, compactness, nonemptiness on nontrivial Hilbert spaces, spectral
   norm bounds for polynomials, unitarity characterization on the unit torus, algebraic relations
   `N i = (N j)† ∘L N k`, and the polynomial spectral mapping inclusion via pure-state extension.
3. **Simultaneous commuting extensions (`exists_unitary_extension_with_commuting_family`,
   `exists_commuting_unitary_extension_fin`)**: generalized inductive-limit unitary extension of an
   isometry preserving arbitrary commuting operator families (norms, polynomials, isometries,
   unitaries, and adjoint-isometry relations `T i = (T j)† ∘L V`), together with Ito's theorem for
   finite commuting tuples of isometries.

## Main declarations

* `OperatorDilation.evalMonomial`, `OperatorDilation.evalTuple`: ordered monomial and multivariate
  polynomial evaluation for operator `n`-tuples.
* `OperatorDilation.jointSpectrum`: joint spectrum via the character space of the generated
  `C⋆`-subalgebra.
* `OperatorDilation.exists_unitary_extension_with_commuting_family`: simultaneous unitary extension
  of an isometry alongside an arbitrary commuting operator family.
* `OperatorDilation.exists_commuting_unitary_extension_fin`: Ito's commuting unitary extension
  theorem for finite commuting tuples of isometries.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap WeakDual
open scoped InnerProductSpace InnerProduct CStarAlgebra ComplexOrder ENNReal

namespace OperatorDilation

universe u v
/-! ### Section 1: Multivariate Polynomial Evaluation for Commuting `n`-Tuples -/

section EvalTuple

/-- Ordered monomial product `T 0 ^ α 0 ∘L ... ∘L T (n - 1) ^ α (n - 1)` of an `n`-tuple of
bounded operators on a complex inner-product space. -/
noncomputable def evalMonomial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (α : Fin n → ℕ) : H →L[ℂ] H :=
  ((List.finRange n).map fun i ↦ T i ^ α i).prod

/-- Definitional unfolding of `OperatorDilation.evalMonomial`. -/
theorem evalMonomial_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (α : Fin n → ℕ) :
    evalMonomial T α = ((List.finRange n).map fun i ↦ T i ^ α i).prod := rfl

/-- Evaluate a multivariate polynomial `p : MvPolynomial (Fin n) ℂ` at an `n`-tuple of bounded
operators `T : Fin n → H →L[ℂ] H` as `∑ α ∈ p.support, p.coeff α • evalMonomial T α`. -/
noncomputable def evalTuple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (p : MvPolynomial (Fin n) ℂ) : H →L[ℂ] H :=
  p.support.sum fun α ↦ p.coeff α • evalMonomial T α

/-- Definitional unfolding of `OperatorDilation.evalTuple`. -/
theorem evalTuple_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (p : MvPolynomial (Fin n) ℂ) :
    evalTuple T p = p.support.sum fun α ↦ p.coeff α • evalMonomial T α := rfl

/-- Evaluating the zero exponent monomial gives the identity operator `1`. -/
@[simp] theorem evalMonomial_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) : evalMonomial T 0 = 1 :=
  List.prod_eq_one fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; simp

private lemma list_prod_map_single {M : Type*} [Monoid M] {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → M) (i : α) (k : ℕ) :
    (l.map fun j ↦ f j ^ (if j = i then k else 0)).prod = if i ∈ l then f i ^ k else 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rw [List.map_cons, List.prod_cons, ih hl.2]
    by_cases hai : a = i
    · subst hai; simp [hl.1]
    · simp [hai, Ne.symm hai]

/-- Evaluating a single-variable monomial `Finsupp.single i k` gives `T i ^ k`. -/
@[simp] theorem evalMonomial_single {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (i : Fin n) (k : ℕ) :
    evalMonomial T (Finsupp.single i k) = T i ^ k := by
  classical
  have hfn : (fun j ↦ T j ^ (Finsupp.single i k j)) =
      fun j ↦ T j ^ (if j = i then k else 0) :=
    funext fun j ↦ by by_cases hji : j = i <;> simp [hji]
  rw [evalMonomial_def, hfn, list_prod_map_single (List.finRange n) (List.nodup_finRange n)]
  simp

private lemma list_prod_map_pow_add {M : Type*} [Monoid M] {ι : Type*} (l : List ι)
    (T : ι → M) (hcomm : ∀ i j, Commute (T i) (T j)) (α β : ι → ℕ) :
    (l.map fun i ↦ T i ^ (α i + β i)).prod =
      (l.map fun i ↦ T i ^ α i).prod * (l.map fun i ↦ T i ^ β i).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, pow_add, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, ih]
    have hc : Commute (T a ^ β a) (t.map fun i ↦ T i ^ α i).prod :=
      Commute.list_prod_right _ _ fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact (hcomm a j).pow_pow (β a) (α j)
    simp only [mul_assoc]; rw [← mul_assoc (T a ^ β a), hc.eq, mul_assoc]

/-- For a commuting `n`-tuple, `evalMonomial` turns exponent addition into operator composition. -/
theorem evalMonomial_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {T : Fin n → H →L[ℂ] H} (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i)
    (α β : Fin n → ℕ) :
    evalMonomial T (α + β) = evalMonomial T α ∘L evalMonomial T β :=
  list_prod_map_pow_add (List.finRange n) T (fun i j ↦ hcomm i j) α β

/-- Evaluating the zero polynomial yields `0`. -/
@[simp] theorem evalTuple_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) : evalTuple T 0 = 0 := by simp [evalTuple]

/-- Evaluating a monomial `MvPolynomial.monomial α c` yields `c • evalMonomial T α`. -/
@[simp] theorem evalTuple_monomial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (α : Fin n →₀ ℕ) (c : ℂ) :
    evalTuple T (MvPolynomial.monomial α c) = c • evalMonomial T α := by
  classical
  by_cases hc : c = 0 <;> simp [evalTuple_def, MvPolynomial.support_monomial, hc]

/-- Evaluating the constant polynomial `C c` yields `c • 1`. -/
@[simp] theorem evalTuple_C {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (c : ℂ) :
    evalTuple T (MvPolynomial.C c) = c • (1 : H →L[ℂ] H) := by
  rw [MvPolynomial.C_apply, evalTuple_monomial]; simp

/-- Evaluating the unit polynomial `1` yields `1`. -/
@[simp] theorem evalTuple_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) : evalTuple T 1 = 1 := by
  rw [← MvPolynomial.C_1, evalTuple_C, one_smul]

/-- Evaluating the coordinate indeterminate `X i` yields `T i`. -/
@[simp] theorem evalTuple_X {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (i : Fin n) : evalTuple T (MvPolynomial.X i) = T i := by
  rw [MvPolynomial.X, evalTuple_monomial, evalMonomial_single, pow_one, one_smul]

/-- `evalTuple` is additive in the polynomial. -/
@[simp] theorem evalTuple_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (p q : MvPolynomial (Fin n) ℂ) :
    evalTuple T (p + q) = evalTuple T p + evalTuple T q := by
  classical
  have hsub : ∀ r : MvPolynomial (Fin n) ℂ, r.support ⊆ p.support ∪ q.support →
      evalTuple T r = (p.support ∪ q.support).sum fun α ↦ r.coeff α • evalMonomial T α :=
    fun r hr ↦ Finset.sum_subset hr fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
  rw [hsub (p + q) Finsupp.support_add, hsub p Finset.subset_union_left,
    hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) α, Finsupp.add_apply, add_smul]

/-- `evalTuple` is `ℂ`-homogeneous in the polynomial. -/
@[simp] theorem evalTuple_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    evalTuple T (c • p) = c • evalTuple T p := by
  classical
  rw [evalTuple_def, Finset.sum_subset MvPolynomial.support_smul (fun α _ hα ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]), evalTuple_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul]

/-- `evalTuple` preserves finite sums of polynomials. -/
theorem evalTuple_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ)
    (T : Fin n → H →L[ℂ] H) :
    evalTuple T (∑ i ∈ s, f i) = ∑ i ∈ s, evalTuple T (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalTuple_add, ih, Finset.sum_insert hi]

/-- For a commuting `n`-tuple `T`, `evalTuple T` is multiplicative on polynomials. -/
theorem evalTuple_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {T : Fin n → H →L[ℂ] H} (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i)
    (p q : MvPolynomial (Fin n) ℂ) :
    evalTuple T (p * q) = evalTuple T p ∘L evalTuple T q := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ hp₁ hp₂ => rw [add_mul, evalTuple_add, evalTuple_add, hp₁, hp₂, add_comp]
  | monomial α c =>
    induction q using MvPolynomial.induction_on' with
    | add _ _ hq₁ hq₂ => rw [mul_add, evalTuple_add, evalTuple_add, hq₁, hq₂, comp_add]
    | monomial β d =>
      rw [MvPolynomial.monomial_mul_monomial, evalTuple_monomial, evalTuple_monomial,
        evalTuple_monomial, show (⇑(α + β) : Fin n → ℕ) = ⇑α + ⇑β from rfl,
        evalMonomial_add hcomm α β, smul_comp, comp_smul, smul_smul]

/-- For a commuting `n`-tuple `T`, `evalTuple T` preserves natural-number powers. -/
theorem evalTuple_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {T : Fin n → H →L[ℂ] H} (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i)
    (p : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    evalTuple T (p ^ k) = (evalTuple T p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, evalTuple_mul hcomm, ih]; rfl

open scoped IsMulCommutative in
/-- When `T i = f (s i)` for a unital `⋆`-homomorphism `f : S →⋆ₐ[ℂ] (K →L[ℂ] K)` from a
commutative `C⋆`-algebra `S`, `evalTuple T p` agrees with `f (MvPolynomial.aeval s p)`. -/
@[simp] theorem evalTuple_eq_aeval {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [CStarAlgebra S] [IsMulCommutative S] (f : S →⋆ₐ[ℂ] (K →L[ℂ] K))
    {n : ℕ} (s : Fin n → S) (p : MvPolynomial (Fin n) ℂ) :
    evalTuple (fun i ↦ f (s i)) p = f (MvPolynomial.aeval s p) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ hp₁ hp₂ => rw [evalTuple_add, map_add, map_add, hp₁, hp₂]
  | monomial α c =>
    have hmon : evalMonomial (fun i ↦ f (s i)) α = f (α.prod fun i k ↦ s i ^ k) := by
      rw [evalMonomial_def, show ((List.finRange n).map fun i ↦ f (s i) ^ α i).prod =
          f ((List.finRange n).map fun i ↦ s i ^ α i).prod by
        rw [map_list_prod]; congr 1; simp [List.map_map]]
      congr 1; rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
      · rw [← List.prod_toFinset (l := List.finRange n) (f := fun i ↦ s i ^ α i)
          (List.nodup_finRange n)]
        congr 1; ext i; simp
      · intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [evalTuple_monomial, MvPolynomial.aeval_monomial, hmon, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul]

private lemma evalMonomial_comp_intertwine {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} {T : Fin n → H →L[ℂ] H} {W : Fin n → K →L[ℂ] K} {J : H →L[ℂ] K}
    (hJ : ∀ i, W i ∘L J = J ∘L T i) (α : Fin n → ℕ) :
    evalMonomial W α ∘L J = J ∘L evalMonomial T α := by
  have hpow : ∀ i (k : ℕ), (W i ^ k) ∘L J = J ∘L (T i ^ k) := fun i k ↦ by
    induction k with
    | zero => ext x; simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_def, mul_def, comp_assoc, ih, ← comp_assoc, hJ i, comp_assoc]
  have hlist : ∀ l : List (Fin n),
      (l.map fun i ↦ W i ^ α i).prod ∘L J = J ∘L (l.map fun i ↦ T i ^ α i).prod := fun l ↦ by
    induction l with
    | nil => ext x; simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, mul_def, comp_assoc, ih]
      rw [← comp_assoc (W a ^ α a), hpow a (α a), comp_assoc]
  exact hlist (List.finRange n)

/-- If `J : H →L[ℂ] K` intertwines `T` and `W` (`W i ∘L J = J ∘L T i` for all `i`), then
`evalTuple W p ∘L J = J ∘L evalTuple T p` for every polynomial `p`. -/
theorem evalTuple_comp_isometry {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {n : ℕ} {T : Fin n → H →L[ℂ] H}
    {W : Fin n → K →L[ℂ] K} {J : H →L[ℂ] K} (hJ : ∀ i, W i ∘L J = J ∘L T i)
    (p : MvPolynomial (Fin n) ℂ) : evalTuple W p ∘L J = J ∘L evalTuple T p := by
  ext x; simp only [evalTuple_def, comp_apply, sum_apply, smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun α _ ↦ congrArg (p.coeff α • ·)
    (DFunLike.congr_fun (evalMonomial_comp_intertwine hJ α) x)

/-- If `J : H →L[ℂ] K` compresses every monomial `evalMonomial W m` to `evalMonomial T m`, then
`J† ∘L evalTuple W p ∘L J = evalTuple T p` for every polynomial `p`. -/
theorem evalTuple_compression {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} {T : Fin n → H →L[ℂ] H} {W : Fin n → K →L[ℂ] K} {J : H →L[ℂ] K}
    (hJ : ∀ m : Fin n → ℕ, J† ∘L evalMonomial W m ∘L J = evalMonomial T m)
    (p : MvPolynomial (Fin n) ℂ) : J† ∘L evalTuple W p ∘L J = evalTuple T p := by
  ext x; simp only [evalTuple_def, comp_apply, sum_apply, smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun α _ ↦ congrArg (p.coeff α • ·) (DFunLike.congr_fun (hJ α) x)

/-- Polynomial substitution identity: for a commuting `n`-tuple `T`, evaluating `p` at the tuple
`j ↦ evalTuple T (q j)` equals `evalTuple T (MvPolynomial.bind₁ q p)`. -/
@[simp] theorem evalTuple_bind₁ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ} {T : Fin n → H →L[ℂ] H} (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i)
    (q : Fin m → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin m) ℂ) :
    evalTuple (fun j ↦ evalTuple T (q j)) p = evalTuple T (MvPolynomial.bind₁ q p) := by
  have hq_comm : ∀ i j, evalTuple T (q i) ∘L evalTuple T (q j) =
      evalTuple T (q j) ∘L evalTuple T (q i) := fun i j ↦ by
    rw [← evalTuple_mul hcomm, ← evalTuple_mul hcomm, mul_comm]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hp₁ hp₂ => rw [evalTuple_add, map_add, evalTuple_add, hp₁, hp₂]
  | mul_X p j hp =>
    rw [evalTuple_mul hq_comm, evalTuple_X, hp, map_mul, MvPolynomial.bind₁_X_right,
      evalTuple_mul hcomm]

end EvalTuple

/-! ### Section 2: Joint Spectrum and Gelfand Duality for Commuting Normal `n`-Tuples -/

section JointSpectrum

/-- The **joint spectrum** of an `n`-tuple of bounded operators `N : Fin n → H →L[ℂ] H`, defined
as the image of the character space of the generated `C⋆`-subalgebra
`(StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure` under coordinate evaluation. -/
noncomputable def jointSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (N : Fin n → H →L[ℂ] H) : Set (Fin n → ℂ) :=
  Set.range fun φ : WeakDual.characterSpace ℂ
      (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure ↦
    fun i ↦ φ ⟨N i, StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩

/-- Definitional unfolding of `OperatorDilation.jointSpectrum`. -/
theorem jointSpectrum_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (N : Fin n → H →L[ℂ] H) :
    jointSpectrum N = Set.range fun φ : WeakDual.characterSpace ℂ
        (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure ↦
      fun i ↦ φ ⟨N i, StarSubalgebra.le_topologicalClosure _
        (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩ := rfl

private lemma continuous_mvPolynomial_eval_fin {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Fin n → ℂ ↦ MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simpa using continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

private lemma isMulCommutative_cstarAdjoin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i) :
    IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure := by
  let _ : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range N)) :=
    CStarAlgebra.isMulCommutative_adjoin (by rintro _ ⟨i, rfl⟩; exact hnorm i)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcomm i j)
  infer_instance

/-- On a subsingleton Hilbert space, the joint spectrum of any `n`-tuple is empty. -/
theorem jointSpectrum_eq_empty_of_subsingleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Subsingleton H] {n : ℕ}
    (N : Fin n → H →L[ℂ] H) : jointSpectrum N = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨φ, -⟩
  exact one_ne_zero ((map_one φ).symm.trans (by
    rw [Subsingleton.elim (1 : (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure) 0,
      map_zero]))

open scoped IsMulCommutative in
/-- On a nontrivial Hilbert space, every commuting normal `n`-tuple has nonempty joint spectrum. -/
theorem jointSpectrum_nonempty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i) :
    (jointSpectrum N).Nonempty := by
  let S := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
  let _ : IsMulCommutative S := isMulCommutative_cstarAdjoin hnorm hcomm
  let _ : CStarAlgebra S :=
    StarSubalgebra.cstarAlgebra S (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  have _ : Nontrivial S := ⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩
  obtain ⟨φ⟩ := (inferInstance : Nonempty (WeakDual.characterSpace ℂ S))
  exact ⟨_, φ, rfl⟩

/-- The joint spectrum of any `n`-tuple of bounded operators is compact. -/
theorem isCompact_jointSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (N : Fin n → H →L[ℂ] H) : IsCompact (jointSpectrum N) := by
  let S := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
  let _ : CStarAlgebra S :=
    StarSubalgebra.cstarAlgebra S (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  exact isCompact_range <| continuous_pi fun i ↦
    (WeakDual.eval_continuous (𝕜 := ℂ) (E := S) ⟨N i, StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩).comp continuous_subtype_val

open scoped IsMulCommutative in
private lemma evalTuple_gelfand_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i)
    (p : MvPolynomial (Fin n) ℂ) :
    let S := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
    let gen : Fin n → S := fun i ↦ ⟨N i, StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩
    let _ : IsMulCommutative S := isMulCommutative_cstarAdjoin hnorm hcomm
    let _ : CStarAlgebra S :=
      StarSubalgebra.cstarAlgebra S (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
    evalTuple N p = S.subtype (MvPolynomial.aeval gen p) ∧
      ∀ φ : WeakDual.characterSpace ℂ S,
        WeakDual.gelfandTransform ℂ S (MvPolynomial.aeval gen p) φ =
          MvPolynomial.eval (fun i ↦ φ (gen i)) p := by
  intro S gen _ _
  refine ⟨evalTuple_eq_aeval S.subtype gen p, fun φ ↦ ?_⟩
  change (WeakDual.CharacterSpace.equivAlgHom φ) (MvPolynomial.aeval gen p) = _
  rw [MvPolynomial.comp_aeval_apply]; rfl

open scoped IsMulCommutative in
/-- **Gelfand polynomial norm bound.** If `N` is a commuting normal `n`-tuple and `Ω` is a compact
nonempty set containing `jointSpectrum N`, then `‖evalTuple N p‖ ≤ ⨆ z : Ω, ‖eval z.1 p‖`. -/
theorem norm_evalTuple_le_of_jointSpectrum_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i)
    {Ω : Set (Fin n → ℂ)} (hΩ_cpt : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hsub : jointSpectrum N ⊆ Ω) (p : MvPolynomial (Fin n) ℂ) :
    ‖evalTuple N p‖ ≤ ⨆ z : Ω, ‖MvPolynomial.eval z.1 p‖ := by
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_cpt
  have hbdd : BddAbove (Set.range fun z : Ω ↦ ‖MvPolynomial.eval z.1 p‖) :=
    (isCompact_range
      ((continuous_mvPolynomial_eval_fin p).comp continuous_subtype_val).norm).bddAbove
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  let S := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
  let _ : IsMulCommutative S := isMulCommutative_cstarAdjoin hnorm hcomm
  let _ : CStarAlgebra S :=
    StarSubalgebra.cstarAlgebra S (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let gen : Fin n → S := fun i ↦ ⟨N i, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩
  obtain ⟨heval, hφ⟩ := evalTuple_gelfand_apply hnorm hcomm p
  rw [heval, show ‖S.subtype (MvPolynomial.aeval gen p)‖ = ‖MvPolynomial.aeval gen p‖ from rfl,
    ← (gelfandTransform_isometry S).norm_map_of_map_zero (map_zero _)]
  refine (ContinuousMap.norm_le _ (le_ciSup_of_le hbdd ⟨z₀, hz₀⟩ (norm_nonneg _))).mpr fun φ ↦ ?_
  rw [hφ φ]; exact le_ciSup hbdd ⟨fun i ↦ φ (gen i), hsub ⟨φ, rfl⟩⟩

open scoped IsMulCommutative in
/-- **Gelfand lower bound on the joint spectrum.** For a commuting normal `n`-tuple `N` and any
`z ∈ jointSpectrum N`, `‖MvPolynomial.eval z p‖ ≤ ‖evalTuple N p‖`. -/
theorem norm_eval_le_norm_evalTuple_of_mem_jointSpectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i)
    {z : Fin n → ℂ} (hz : z ∈ jointSpectrum N) (p : MvPolynomial (Fin n) ℂ) :
    ‖MvPolynomial.eval z p‖ ≤ ‖evalTuple N p‖ := by
  let S := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
  let _ : IsMulCommutative S := isMulCommutative_cstarAdjoin hnorm hcomm
  let _ : CStarAlgebra S :=
    StarSubalgebra.cstarAlgebra S (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let gen : Fin n → S := fun i ↦ ⟨N i, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩
  rcases hz with ⟨φ, rfl⟩
  obtain ⟨heval, hφ⟩ := evalTuple_gelfand_apply hnorm hcomm p
  rw [← hφ φ, heval]
  exact (ContinuousMap.norm_coe_le_norm _ φ).trans_eq
    ((gelfandTransform_isometry S).norm_map_of_map_zero (map_zero _) _)

open scoped IsMulCommutative in
/-- If `N` is a commuting normal `n`-tuple and `N i` is an isometry, then every point `z` in
`jointSpectrum N` has `‖z i‖ = 1`. -/
theorem jointSpectrum_coord_norm_eq_one_of_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i)
    {i : Fin n} (hi : Isometry (N i)) {z : Fin n → ℂ} (hz : z ∈ jointSpectrum N) :
    ‖z i‖ = 1 := by
  let S := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
  let _ : IsMulCommutative S := isMulCommutative_cstarAdjoin hnorm hcomm
  let _ : CStarAlgebra S :=
    StarSubalgebra.cstarAlgebra S (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let gen : Fin n → S := fun k ↦ ⟨N k, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨k, rfl⟩)⟩
  rcases hz with ⟨φ, rfl⟩
  have hstar : star (gen i) * gen i = 1 :=
    Subtype.ext ((ContinuousLinearMap.isometry_iff_adjoint_comp_self (N i)).mp hi)
  have hre : (star (φ (gen i)) * φ (gen i)).re = 1 := by
    rw [← map_star, ← map_mul, hstar, map_one]; simp
  have hsq : ‖φ (gen i)‖ ^ 2 = 1 := by
    simpa [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using hre
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (φ (gen i))])

open scoped IsMulCommutative in
/-- Conversely, if `N` is a commuting normal `n`-tuple and every `z ∈ jointSpectrum N` satisfies
`‖z i‖ = 1`, then `N i` is unitary. -/
theorem mem_unitary_of_jointSpectrum_coord_norm_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i)
    {i : Fin n} (hunit : ∀ z ∈ jointSpectrum N, ‖z i‖ = 1) :
    N i ∈ unitary (H →L[ℂ] H) := by
  let S := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
  let _ : IsMulCommutative S := isMulCommutative_cstarAdjoin hnorm hcomm
  let _ : CStarAlgebra S :=
    StarSubalgebra.cstarAlgebra S (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let gen : Fin n → S := fun k ↦ ⟨N k, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨k, rfl⟩)⟩
  have hstar : star (gen i) * gen i = 1 :=
    (gelfandTransform_isometry S).injective <| ContinuousMap.ext fun φ ↦ by
      have h1 : ‖φ (gen i)‖ = 1 := hunit _ ⟨φ, rfl⟩
      change φ (star (gen i) * gen i) = φ 1
      rw [map_mul, map_star, map_one, Complex.star_def, Complex.conj_mul']; simp [h1]
  have h1 : star (N i) * N i = 1 := congrArg Subtype.val hstar
  exact Unitary.mem_iff.mpr ⟨h1, ((hnorm i).star_comm_self.eq).symm.trans h1⟩

open scoped IsMulCommutative in
/-- If `N` is a commuting normal `n`-tuple satisfying `N i = (N j)† ∘L N k`, then every point
`z ∈ jointSpectrum N` satisfies `z i = star (z j) * z k`. -/
theorem jointSpectrum_coord_eq_star_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i)
    {i j k : Fin n} (hrel : N i = (N j)† ∘L N k) {z : Fin n → ℂ} (hz : z ∈ jointSpectrum N) :
    z i = star (z j) * z k := by
  let S := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
  let _ : IsMulCommutative S := isMulCommutative_cstarAdjoin hnorm hcomm
  let _ : CStarAlgebra S :=
    StarSubalgebra.cstarAlgebra S (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let gen : Fin n → S := fun r ↦ ⟨N r, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨r, rfl⟩)⟩
  rcases hz with ⟨φ, rfl⟩
  change φ (gen i) = star (φ (gen j)) * φ (gen k)
  rw [show gen i = star (gen j) * gen k from Subtype.ext hrel, map_mul, map_star]

open scoped IsMulCommutative in
private lemma exists_character_extension_of_le {A : Type*} [CStarAlgebra A]
    {S₁ S₂ : StarSubalgebra ℂ A} (hS₁₂ : S₁ ≤ S₂)
    (h₁ : IsClosed (S₁ : Set A)) (h₂ : IsClosed (S₂ : Set A))
    [IsMulCommutative S₁] [IsMulCommutative S₂]
    (ψ : WeakDual.characterSpace ℂ S₁) :
    ∃ φ : WeakDual.characterSpace ℂ S₂, ∀ x : S₁, φ ⟨x.1, hS₁₂ x.2⟩ = ψ x := by
  let _ : CStarAlgebra S₁ := StarSubalgebra.cstarAlgebra S₁ (h_closed := h₁)
  let _ : CStarAlgebra S₂ := StarSubalgebra.cstarAlgebra S₂ (h_closed := h₂)
  let _ : PartialOrder S₁ := CStarAlgebra.spectralOrder S₁
  have _ : StarOrderedRing S₁ := CStarAlgebra.spectralOrderedRing S₁
  let _ : PartialOrder S₂ := CStarAlgebra.spectralOrder S₂
  have _ : StarOrderedRing S₂ := CStarAlgebra.spectralOrderedRing S₂
  have _ : Nontrivial S₁ :=
    ⟨1, 0, fun h ↦ one_ne_zero ((map_one ψ).symm.trans (by rw [h, map_zero]))⟩
  have _ : Nontrivial S₂ :=
    ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) ((map_one ψ).symm.trans (by
      have h10 : (1 : S₁) = 0 := Subtype.ext (congrArg Subtype.val h : (1 : A) = 0)
      rw [h10, map_zero]))⟩⟩
  let ι : S₁ →⋆ₐ[ℂ] S₂ := StarSubalgebra.inclusion hS₁₂
  let sub₁ : Submodule ℂ S₂ := LinearMap.range ι.toLinearMap
  have hψ_ext : (ψ : WeakDual ℂ S₁) ∈ Set.extremePoints ℝ (TauCeti.stateSpace S₁) :=
    TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mpr ψ.2
  have hmem : ∀ y : sub₁, y.1.1 ∈ S₁ := fun y ↦ by rcases y.2 with ⟨x, hx⟩; rw [← hx]; exact x.2
  let g₁L : sub₁ →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ ψ ⟨y.1.1, hmem y⟩
      map_add' := fun y₁ y₂ ↦ map_add ψ ⟨y₁.1.1, hmem y₁⟩ ⟨y₂.1.1, hmem y₂⟩
      map_smul' := fun c y ↦ map_smul ψ c ⟨y.1.1, hmem y⟩ }
  have hg₁_bound : ∀ y : sub₁, ‖g₁L y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    rw [one_mul]; let x : S₁ := ⟨y.1.1, hmem y⟩; change ‖ψ x‖ ≤ ‖x‖
    have hnorm1 : ‖WeakDual.toStrongDual (ψ : WeakDual ℂ S₁)‖ ≤ 1 := by
      simpa using WeakDual.CharacterSpace.norm_le_norm_one ψ
    exact ((WeakDual.toStrongDual (ψ : WeakDual ℂ S₁)).le_opNorm x).trans <|
      (mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg x)).trans_eq (one_mul _)
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq sub₁ (g₁L.mkContinuous 1 hg₁_bound)
  have hg_one : g 1 = 1 := (hg_ext ⟨1, 1, map_one ι⟩).trans (map_one ψ)
  have hg_norm_eq : ‖g‖ = 1 :=
    le_antisymm (hg_norm.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one hg₁_bound))
      (by simpa [hg_one] using g.le_opNorm 1)
  let F : Set (WeakDual ℂ S₂) := {φ ∈ TauCeti.stateSpace S₂ | ∀ x : S₁, φ (ι x) = ψ x}
  have hF_ne : F.Nonempty := ⟨StrongDual.toWeakDual g,
    TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨by simpa using hg_norm_eq, hg_one⟩,
    fun x ↦ hg_ext ⟨ι x, x, rfl⟩⟩
  have hF_closed : IsClosed F := by
    rw [show F = TauCeti.stateSpace S₂ ∩ ⋂ x : S₁, {φ : WeakDual ℂ S₂ | φ (ι x) = ψ x} by
      ext φ; simp [F, Set.mem_iInter]]
    exact TauCeti.isClosed_stateSpace.inter <| isClosed_iInter fun x ↦
      isClosed_eq (WeakDual.eval_continuous (ι x)) continuous_const
  let res : WeakDual ℂ S₂ → WeakDual ℂ S₁ := TauCeti.pullbackFunctional S₁ ι.toNonUnitalStarAlgHom
  have hres_state : ∀ φ ∈ TauCeti.stateSpace S₂, res φ ∈ TauCeti.stateSpace S₁ := fun φ hφ ↦
    TauCeti.mem_stateSpace_iff_map_one.mpr
      ⟨fun a ha ↦ by simpa [res] using TauCeti.map_nonneg_of_mem_stateSpace hφ (map_nonneg ι ha),
       by simpa [res] using TauCeti.map_one_of_mem_stateSpace hφ⟩
  have hF_extr : IsExtreme ℝ (TauCeti.stateSpace S₂) F := by
    refine ⟨Set.sep_subset _ _, fun φ₁ hφ₁ φ₂ hφ₂ φ hφF ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
    have h1 : res φ₁ = (ψ : WeakDual ℂ S₁) :=
      hψ_ext.2 (hres_state φ₁ hφ₁) (hres_state φ₂ hφ₂) ⟨u, v, hu, hv, huv,
        DFunLike.ext _ _ fun x ↦ by
          have hx := congrArg (fun f : WeakDual ℂ S₂ ↦ f (ι x)) hcomb
          simpa [res] using hx.trans (hφF.2 x)⟩
    exact ⟨hφ₁, fun x ↦
      (TauCeti.pullbackFunctional_apply (A := S₁) ι.toNonUnitalStarAlgHom φ₁ x).symm.trans
        (DFunLike.congr_fun h1 x)⟩
  obtain ⟨φ, hφF⟩ := (TauCeti.isCompact_stateSpace.of_isClosed_subset hF_closed
    (Set.sep_subset _ _)).extremePoints_nonempty hF_ne
  exact ⟨⟨φ, TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mp
    (hF_extr.extremePoints_subset_extremePoints hφF)⟩, hφF.1.2⟩

open scoped IsMulCommutative in
/-- **Polynomial spectral mapping inclusion.** If `N` is a commuting normal `n`-tuple and
`M j = evalTuple N (q j)`, then `jointSpectrum M ⊆ (fun z j ↦ eval z (q j)) '' jointSpectrum N`. -/
theorem jointSpectrum_map_poly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n m : ℕ} {N : Fin n → H →L[ℂ] H}
    (hnorm : ∀ i, IsStarNormal (N i)) (hcomm : ∀ i j, N i ∘L N j = N j ∘L N i)
    (q : Fin m → MvPolynomial (Fin n) ℂ) :
    jointSpectrum (fun j ↦ evalTuple N (q j)) ⊆
      (fun z j ↦ MvPolynomial.eval z (q j)) '' jointSpectrum N := by
  let M : Fin m → H →L[ℂ] H := fun j ↦ evalTuple N (q j)
  let S_N := (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure
  let S_M := (StarAlgebra.adjoin ℂ (Set.range M)).topologicalClosure
  let _ : IsMulCommutative S_N := isMulCommutative_cstarAdjoin hnorm hcomm
  let _ : CStarAlgebra S_N :=
    StarSubalgebra.cstarAlgebra S_N (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let genN : Fin n → S_N := fun i ↦ ⟨N i, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩
  have hevalN : ∀ j, M j = S_N.subtype (MvPolynomial.aeval genN (q j)) := fun j ↦
    evalTuple_eq_aeval S_N.subtype genN (q j)
  have hle : S_M ≤ S_N := StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le
      (by rintro _ ⟨j, rfl⟩; rw [hevalN j]; exact (MvPolynomial.aeval genN (q j)).2))
    (StarSubalgebra.isClosed_topologicalClosure _)
  have _ : IsMulCommutative S_M :=
    ⟨⟨fun x y ↦ Subtype.ext (congrArg Subtype.val
      (mul_comm (⟨x.1, hle x.2⟩ : S_N) ⟨y.1, hle y.2⟩) : (x : H →L[ℂ] H) * y = y * x)⟩⟩
  rintro w ⟨ψ, rfl⟩
  obtain ⟨φ, hφ_ext⟩ := exists_character_extension_of_le hle
    (StarSubalgebra.isClosed_topologicalClosure _)
    (StarSubalgebra.isClosed_topologicalClosure _) ψ
  refine ⟨fun i ↦ φ (genN i), ⟨φ, rfl⟩, funext fun j ↦ ?_⟩
  let mJ : S_M := ⟨M j, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨j, rfl⟩)⟩
  have hgenM : (⟨mJ.1, hle mJ.2⟩ : S_N) = MvPolynomial.aeval genN (q j) := Subtype.ext (hevalN j)
  change MvPolynomial.eval (fun i ↦ φ (genN i)) (q j) = ψ mJ
  rw [← hφ_ext mJ, hgenM]
  change MvPolynomial.eval (fun i ↦ φ (genN i)) (q j) =
    (WeakDual.CharacterSpace.equivAlgHom φ) (MvPolynomial.aeval genN (q j))
  rw [MvPolynomial.comp_aeval_apply]; rfl

end JointSpectrum

/-! ### Section 3: Simultaneous Extension of a Commuting Family Alongside an Isometry -/

section CommutingExtension

private lemma isometry_pow_ext {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {V : K →L[ℂ] K} (hV : Isometry V) (n : ℕ) : Isometry (V ^ n) :=
  Nat.rec (by rw [pow_zero]; exact isometry_id) (fun _ ih ↦ by rw [pow_succ]; exact ih.comp hV) n

private lemma clm_inner_map_map_ext {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {T : K →L[ℂ] K} (hT : Isometry T) (x y : K) : ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (⟨T.toLinearMap, hT.norm_map_of_map_zero (map_zero T)⟩ : K →ₗᵢ[ℂ] K).inner_map_map x y

private lemma pow_comm_of_comm_ext {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A B : K →L[ℂ] K} (h : A ∘L B = B ∘L A) (k : ℕ) : (A ^ k) ∘L B = B ∘L (A ^ k) :=
  Nat.rec (by ext; simp) (fun _ ih ↦ by
    rw [pow_succ, mul_def, comp_assoc, h, ← comp_assoc, ih, comp_assoc]) k

private lemma isometry_pow_inner_shift_ext {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {V : K →L[ℂ] K} (hV : Isometry V) {n m N : ℕ} (hn : n ≤ N)
    (hm : m ≤ N) (x y : K) :
    ⟪(V ^ (N - n)) x, (V ^ (N - m)) y⟫_ℂ = ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ := by
  rw [show N - n = (N - max n m) + (max n m - n) by omega,
    show N - m = (N - max n m) + (max n m - m) by omega,
    pow_add, pow_add, mul_apply_eq_comp, mul_apply_eq_comp]
  exact clm_inner_map_map_ext (isometry_pow_ext hV (N - max n m)) _ _

private noncomputable def extShiftInner {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (f g : ℕ →₀ K) : ℂ :=
  ∑ n ∈ f.support, ∑ m ∈ g.support,
    ⟪(V ^ (max n m - n)) (f n), (V ^ (max n m - m)) (g m)⟫_ℂ

private lemma extShiftInner_eq_sum {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (f g : ℕ →₀ K) (s t : Finset ℕ) (hs : f.support ⊆ s) (ht : g.support ⊆ t) :
    extShiftInner V f g =
      ∑ n ∈ s, ∑ m ∈ t, ⟪(V ^ (max n m - n)) (f n), (V ^ (max n m - m)) (g m)⟫_ℂ := by
  dsimp only [extShiftInner]
  rw [Finset.sum_subset hs fun n _ hn ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Finsupp.notMem_support_iff.mp hn]]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_subset ht fun _ _ hm ↦ by
    simp [Finsupp.notMem_support_iff.mp hm]

private structure ExtShiftPre {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : Type u where
  ofFinsupp :: toFinsupp : ℕ →₀ K

private noncomputable def extShiftPreEquiv {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) : ExtShiftPre V hV ≃ (ℕ →₀ K) :=
  ⟨ExtShiftPre.toFinsupp, ExtShiftPre.ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable instance {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : AddCommGroup (ExtShiftPre V hV) :=
  (extShiftPreEquiv V hV).addCommGroup

private noncomputable instance {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : Module ℂ (ExtShiftPre V hV) where
  smul c f := ⟨c • f.toFinsupp⟩
  one_smul f := congr_arg ExtShiftPre.ofFinsupp (one_smul ℂ f.toFinsupp)
  mul_smul c₁ c₂ f := congr_arg ExtShiftPre.ofFinsupp (mul_smul c₁ c₂ f.toFinsupp)
  smul_zero c := congr_arg ExtShiftPre.ofFinsupp (smul_zero c)
  smul_add c f g := congr_arg ExtShiftPre.ofFinsupp (smul_add c f.toFinsupp g.toFinsupp)
  add_smul c₁ c₂ f := congr_arg ExtShiftPre.ofFinsupp (add_smul c₁ c₂ f.toFinsupp)
  zero_smul f := congr_arg ExtShiftPre.ofFinsupp (zero_smul ℂ f.toFinsupp)

private lemma extShiftInner_self_eq_norm_sq {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {V : K →L[ℂ] K} (hV : Isometry V) (f : ℕ →₀ K)
    (s : Finset ℕ) (hs : f.support ⊆ s) (N : ℕ) (hN : ∀ n ∈ s, n ≤ N) :
    extShiftInner V f f =
      ⟪∑ n ∈ s, (V ^ (N - n)) (f n), ∑ m ∈ s, (V ^ (N - m)) (f m)⟫_ℂ := by
  rw [extShiftInner_eq_sum V f f s s hs hs, sum_inner]
  refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [inner_sum]
  exact Finset.sum_congr rfl fun m hm ↦
    (isometry_pow_inner_shift_ext hV (hN n hn) (hN m hm) _ _).symm

@[instance_reducible]
private noncomputable def extShiftCore {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) :
    PreInnerProductSpace.Core ℂ (ExtShiftPre V hV) where
  inner f g := extShiftInner V f.toFinsupp g.toFinsupp
  conj_inner_symm f g := by
    dsimp only [extShiftInner]; rw [map_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ (map_sum _ _ _).trans
      (Finset.sum_congr rfl fun n _ ↦ by rw [inner_conj_symm, max_comm])
  re_inner_nonneg f := by
    rw [extShiftInner_self_eq_norm_sq hV f.toFinsupp f.toFinsupp.support Finset.Subset.rfl
      (f.toFinsupp.support.sup id) (fun _ hn ↦ Finset.le_sup (f := id) hn),
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact sq_nonneg _
  add_left f₁ f₂ g := by
    classical
    change extShiftInner V (f₁.toFinsupp + f₂.toFinsupp) g.toFinsupp =
      extShiftInner V f₁.toFinsupp g.toFinsupp + extShiftInner V f₂.toFinsupp g.toFinsupp
    rw [extShiftInner_eq_sum V _ _ (f₁.toFinsupp.support ∪ f₂.toFinsupp.support)
        g.toFinsupp.support Finsupp.support_add Finset.Subset.rfl,
      extShiftInner_eq_sum V f₁.toFinsupp _ _ _ Finset.subset_union_left Finset.Subset.rfl,
      extShiftInner_eq_sum V f₂.toFinsupp _ _ _ Finset.subset_union_right Finset.Subset.rfl,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ by rw [Finsupp.add_apply, map_add, inner_add_left])).symm
  smul_left f g c := by
    change extShiftInner V (c • f.toFinsupp) g.toFinsupp =
      starRingEnd ℂ c * extShiftInner V f.toFinsupp g.toFinsupp
    rw [extShiftInner_eq_sum V (c • f.toFinsupp) g.toFinsupp f.toFinsupp.support
      g.toFinsupp.support Finsupp.support_smul Finset.Subset.rfl]
    dsimp only [extShiftInner]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finsupp.smul_apply, map_smul, inner_smul_left]

private noncomputable instance {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : SeminormedAddCommGroup (ExtShiftPre V hV) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := extShiftCore V hV)

private noncomputable instance {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : InnerProductSpace ℂ (ExtShiftPre V hV) :=
  InnerProductSpace.ofCore (extShiftCore V hV)

private abbrev ExtShiftSpace {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : Type u :=
  UniformSpace.Completion (ExtShiftPre V hV)

private lemma extShiftPre_inner_single {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (n m : ℕ) (x y : K) :
    ⟪ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x),
     ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single m y)⟫_ℂ =
      ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ := by
  change extShiftInner V (Finsupp.single n x) (Finsupp.single m y) = _
  rw [extShiftInner_eq_sum V _ _ {n} {m} Finsupp.support_single_subset
    Finsupp.support_single_subset, Finset.sum_singleton, Finset.sum_singleton,
    Finsupp.single_eq_same, Finsupp.single_eq_same]

private lemma extShiftPre_norm_eq {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (f : ExtShiftPre V hV) (s : Finset ℕ)
    (hs : f.toFinsupp.support ⊆ s) (N : ℕ) (hN : ∀ n ∈ s, n ≤ N) :
    ‖f‖ = ‖∑ n ∈ s, (V ^ (N - n)) (f.toFinsupp n)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ (ExtShiftPre V hV),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ K]
    congr 1; exact extShiftInner_self_eq_norm_sq hV f.toFinsupp s hs N hN

private noncomputable def extShiftSingleLinear {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) : K →ₗ[ℂ] ExtShiftPre V hV where
  toFun x := ExtShiftPre.ofFinsupp (Finsupp.single 0 x)
  map_add' x y := congr_arg ExtShiftPre.ofFinsupp (Finsupp.single_add 0 x y)
  map_smul' c x := congr_arg ExtShiftPre.ofFinsupp (Finsupp.smul_single c 0 x).symm

private noncomputable def extShiftEmbed {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) : K →ₗᵢ[ℂ] ExtShiftSpace V hV where
  toLinearMap :=
    (UniformSpace.Completion.toComplL (S := ℂ) (α := ExtShiftPre V hV)).toLinearMap.comp
      (extShiftSingleLinear V hV)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖((ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 x)) :
      ExtShiftSpace V hV)‖ ^ 2 = ‖x‖ ^ 2
    rw [UniformSpace.Completion.norm_coe,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ (ExtShiftPre V hV),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ K, extShiftPre_inner_single]; simp

private lemma extShiftSingle_shift {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (n : ℕ) (x : K) :
    ((ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : ExtShiftSpace V hV) =
      ((ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x))) :
        ExtShiftSpace V hV) := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe, ← sq_eq_zero_iff (a := ‖_‖),
    @InnerProductSpace.norm_sq_eq_re_inner ℂ (ExtShiftPre V hV)]
  have hzero : ⟪ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x) -
      ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x)),
      ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x) -
      ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x))⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, extShiftPre_inner_single,
      show max n n - n = 0 by omega, show max (n + 1) (n + 1) - (n + 1) = 0 by omega,
      show max n (n + 1) - n = 1 by omega, show max n (n + 1) - (n + 1) = 0 by omega,
      show max (n + 1) n - (n + 1) = 0 by omega, show max (n + 1) n - n = 1 by omega,
      pow_zero, pow_one, one_apply_eq_self, clm_inner_map_map_ext hV]; ring
  rw [hzero, map_zero]

private noncomputable def extShiftMapRange {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (A : K →L[ℂ] K) :
    ExtShiftPre V hV →ₗ[ℂ] ExtShiftPre V hV where
  toFun f := ExtShiftPre.ofFinsupp (Finsupp.mapRange A (map_zero A) f.toFinsupp)
  map_add' f₁ f₂ := congr_arg ExtShiftPre.ofFinsupp
    (Finsupp.mapRange_add (f := A) (hf := map_zero A) (map_add A) f₁.toFinsupp f₂.toFinsupp)
  map_smul' c f := congr_arg ExtShiftPre.ofFinsupp
    (Finsupp.ext fun n ↦ map_smul A c (f.toFinsupp n))

private lemma extShiftMapRange_norm_eq {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (A : K →L[ℂ] K)
    (hAV : A ∘L V = V ∘L A) (f : ExtShiftPre V hV) :
    ‖extShiftMapRange V hV A f‖ =
      ‖A (∑ n ∈ f.toFinsupp.support, (V ^ (f.toFinsupp.support.sup id - n)) (f.toFinsupp n))‖ := by
  let s := f.toFinsupp.support; let N := s.sup id
  rw [extShiftPre_norm_eq V hV (extShiftMapRange V hV A f) s
    (Finsupp.support_mapRange (f := A) (hf := map_zero A)) N (fun _ ↦ Finset.le_sup (f := id)),
    map_sum A]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact DFunLike.congr_fun (pow_comm_of_comm_ext hAV.symm (N - n)) (f.toFinsupp n)

private lemma extShiftMapRange_norm_le {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (A : K →L[ℂ] K)
    (hAV : A ∘L V = V ∘L A) (f : ExtShiftPre V hV) :
    ‖extShiftMapRange V hV A f‖ ≤ ‖A‖ * ‖f‖ := by
  rw [extShiftMapRange_norm_eq V hV A hAV f, extShiftPre_norm_eq V hV f f.toFinsupp.support
    Finset.Subset.rfl (f.toFinsupp.support.sup id) (fun _ ↦ Finset.le_sup (f := id))]
  exact A.le_opNorm _

private noncomputable def extShiftLift {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (A : K →L[ℂ] K)
    (hAV : A ∘L V = V ∘L A) : ExtShiftSpace V hV →L[ℂ] ExtShiftSpace V hV :=
  ((extShiftMapRange V hV A).mkContinuous ‖A‖ (extShiftMapRange_norm_le V hV A hAV)).completion

private lemma extShiftLift_apply_coe {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (A : K →L[ℂ] K)
    (hAV : A ∘L V = V ∘L A) (f : ExtShiftPre V hV) :
    extShiftLift V hV A hAV (f : ExtShiftSpace V hV) =
      ((extShiftMapRange V hV A f) : ExtShiftSpace V hV) :=
  ContinuousLinearMap.completion_apply_coe _ f

private lemma norm_extShiftLift_le {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (A : K →L[ℂ] K) (hAV : A ∘L V = V ∘L A) :
    ‖extShiftLift V hV A hAV‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg A) fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_le (continuous_norm.comp (extShiftLift V hV A hAV).continuous)
      (continuous_const.mul continuous_norm)) fun f ↦ by
    rw [extShiftLift_apply_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact extShiftMapRange_norm_le V hV A hAV f

private lemma extShiftLift_isometry {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (A : K →L[ℂ] K) (hAV : A ∘L V = V ∘L A) (hA : Isometry A) :
    Isometry (extShiftLift V hV A hAV) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (extShiftLift V hV A hAV).continuous.norm continuous_norm) fun f ↦ ?_
  rw [extShiftLift_apply_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    extShiftMapRange_norm_eq V hV A hAV f, hA.norm_map_of_map_zero (map_zero A),
    extShiftPre_norm_eq V hV f f.toFinsupp.support Finset.Subset.rfl
      (f.toFinsupp.support.sup id) (fun _ ↦ Finset.le_sup (f := id))]

private lemma extShiftLift_comp {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (A B : K →L[ℂ] K)
    (hAV : A ∘L V = V ∘L A) (hBV : B ∘L V = V ∘L B) :
    extShiftLift V hV A hAV ∘L extShiftLift V hV B hBV =
      extShiftLift V hV (A ∘L B) (by rw [comp_assoc, hBV, ← comp_assoc, hAV, comp_assoc]) :=
  ContinuousLinearMap.ext fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ by
    rw [comp_apply, extShiftLift_apply_coe, extShiftLift_apply_coe, extShiftLift_apply_coe]
    congr 1; apply congr_arg ExtShiftPre.ofFinsupp; exact Finsupp.ext fun _ ↦ rfl

private lemma extShiftLift_one {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : extShiftLift V hV 1 (by ext; simp) = 1 :=
  ContinuousLinearMap.ext fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ by
    rw [extShiftLift_apply_coe, one_apply_eq_self]
    congr 1; apply congr_arg ExtShiftPre.ofFinsupp; exact Finsupp.ext fun _ ↦ rfl

private lemma extShiftLift_add {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (A B : K →L[ℂ] K)
    (hAV : A ∘L V = V ∘L A) (hBV : B ∘L V = V ∘L B) :
    extShiftLift V hV A hAV + extShiftLift V hV B hBV =
      extShiftLift V hV (A + B) (by rw [add_comp, comp_add, hAV, hBV]) :=
  ContinuousLinearMap.ext fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ by
    rw [add_apply, extShiftLift_apply_coe, extShiftLift_apply_coe, extShiftLift_apply_coe,
      ← UniformSpace.Completion.coe_add]
    congr 1; apply congr_arg ExtShiftPre.ofFinsupp; exact Finsupp.ext fun _ ↦ rfl

private lemma extShiftLift_smul {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (c : ℂ) (A : K →L[ℂ] K) (hAV : A ∘L V = V ∘L A) :
    c • extShiftLift V hV A hAV =
      extShiftLift V hV (c • A) (by rw [smul_comp, comp_smul, hAV]) :=
  ContinuousLinearMap.ext fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (c • extShiftLift V hV A hAV).continuous
      (extShiftLift V hV (c • A) _).continuous) fun f ↦ by
    rw [smul_apply, extShiftLift_apply_coe, extShiftLift_apply_coe]
    exact (UniformSpace.Completion.coe_smul c (extShiftMapRange V hV A f)).symm.trans
      (congrArg ((↑) : ExtShiftPre V hV → ExtShiftSpace V hV)
        (congr_arg ExtShiftPre.ofFinsupp (Finsupp.ext fun _ ↦ rfl)))

private lemma extShiftLift_intertwines_embed {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (A : K →L[ℂ] K)
    (hAV : A ∘L V = V ∘L A) :
    extShiftLift V hV A hAV ∘L (extShiftEmbed V hV).toContinuousLinearMap =
      (extShiftEmbed V hV).toContinuousLinearMap ∘L A := by
  ext x
  change extShiftLift V hV A hAV ((ExtShiftPre.ofFinsupp (V := V) (hV := hV)
    (Finsupp.single 0 x)) : ExtShiftSpace V hV) =
    ((ExtShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 (A x))) : ExtShiftSpace V hV)
  rw [extShiftLift_apply_coe]
  exact congrArg ((↑) : ExtShiftPre V hV → ExtShiftSpace V hV)
    (congr_arg ExtShiftPre.ofFinsupp Finsupp.mapRange_single)

private lemma extShiftLift_surjective_self {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) :
    Function.Surjective (extShiftLift V hV V rfl) := by
  have hsub : Set.range (UniformSpace.Completion.coe' (α := ExtShiftPre V hV)) ⊆
      Set.range (extShiftLift V hV V rfl) := by
    rintro _ ⟨⟨f⟩, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero]; exact UniformSpace.Completion.coe_zero.symm⟩
    | add _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨x₁, hx₁⟩; rcases ih₂ with ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]; exact (UniformSpace.Completion.coe_add _ _).symm⟩
    | single n x =>
      refine ⟨((ExtShiftPre.ofFinsupp (V := V) (hV := hV)
        (Finsupp.single (n + 1) x)) : ExtShiftSpace V hV), ?_⟩
      rw [extShiftLift_apply_coe]
      change ((ExtShiftPre.ofFinsupp (V := V) (hV := hV)
        (Finsupp.mapRange V (map_zero V) (Finsupp.single (n + 1) x))) : ExtShiftSpace V hV) = _
      rw [Finsupp.mapRange_single]; exact (extShiftSingle_shift V hV n x).symm
  intro y; change y ∈ Set.range (extShiftLift V hV V rfl)
  rw [← (extShiftLift_isometry V hV V rfl hV).isClosedEmbedding.isClosed_range.closure_eq]
  exact (UniformSpace.Completion.denseRange_coe.mono hsub) y

private lemma extShiftLift_congr {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) {A B : K →L[ℂ] K} (hAB : A = B)
    (hAV : A ∘L V = V ∘L A) (hBV : B ∘L V = V ∘L B) :
    extShiftLift V hV A hAV = extShiftLift V hV B hBV := by subst hAB; rfl

private lemma extShiftLift_evalTuple {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) {n : ℕ} (T : Fin n → K →L[ℂ] K)
    (hTV : ∀ k, T k ∘L V = V ∘L T k) (p : MvPolynomial (Fin n) ℂ) :
    ∃ hcomm : evalTuple T p ∘L V = V ∘L evalTuple T p,
      evalTuple (fun k ↦ extShiftLift V hV (T k) (hTV k)) p =
        extShiftLift V hV (evalTuple T p) hcomm := by
  have hpow : ∀ k (m : ℕ), (extShiftLift V hV (T k) (hTV k)) ^ m =
      extShiftLift V hV (T k ^ m) (pow_comm_of_comm_ext (hTV k) m) := fun k m ↦ by
    induction m with
    | zero =>
      rw [pow_zero]; exact (extShiftLift_one V hV).symm.trans
        (extShiftLift_congr V hV (pow_zero _).symm _ _)
    | succ m ih =>
      rw [pow_succ', mul_def, ih, extShiftLift_comp]
      exact extShiftLift_congr V hV (pow_succ' _ _).symm _ _
  have hmon : ∀ α : Fin n → ℕ, ∃ hc : evalMonomial T α ∘L V = V ∘L evalMonomial T α,
      evalMonomial (fun k ↦ extShiftLift V hV (T k) (hTV k)) α =
        extShiftLift V hV (evalMonomial T α) hc := fun α ↦ by
    have hlist : ∀ l : List (Fin n),
        ∃ hc : (l.map fun k ↦ T k ^ α k).prod ∘L V = V ∘L (l.map fun k ↦ T k ^ α k).prod,
          (l.map fun k ↦ extShiftLift V hV (T k) (hTV k) ^ α k).prod =
            extShiftLift V hV (l.map fun k ↦ T k ^ α k).prod hc := fun l ↦ by
      induction l with
      | nil => exact ⟨by ext; simp, (extShiftLift_one V hV).symm⟩
      | cons a t ih =>
        rcases ih with ⟨hct, hlift⟩
        refine ⟨by simp only [List.map_cons, List.prod_cons, mul_def, comp_assoc, hct]
                   rw [← comp_assoc (T a ^ α a), pow_comm_of_comm_ext (hTV a) (α a), comp_assoc],
          by rw [List.map_cons, List.prod_cons, mul_def, hpow a (α a), hlift, extShiftLift_comp]
             exact extShiftLift_congr V hV rfl _ _⟩
    exact hlist (List.finRange n)
  induction p using MvPolynomial.induction_on' with
  | add _ _ hp₁ hp₂ =>
    rcases hp₁ with ⟨hc₁, h₁⟩; rcases hp₂ with ⟨hc₂, h₂⟩
    refine ⟨by rw [evalTuple_add, add_comp, comp_add, hc₁, hc₂], ?_⟩
    rw [evalTuple_add, h₁, h₂, extShiftLift_add]
    exact extShiftLift_congr V hV (evalTuple_add _ _ _).symm _ _
  | monomial α c =>
    rcases hmon α with ⟨hcm, hm⟩
    refine ⟨by rw [evalTuple_monomial, smul_comp, comp_smul, hcm], ?_⟩
    rw [evalTuple_monomial, hm, extShiftLift_smul]
    exact extShiftLift_congr V hV (evalTuple_monomial _ _ _).symm _ _

private lemma extShiftLift_adjoint_comp_self {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (V : K →L[ℂ] K) (hV : Isometry V)
    (A B : K →L[ℂ] K) (hAV : A ∘L V = V ∘L A) (hBV : B ∘L V = V ∘L B) (hrel : A = B† ∘L V) :
    extShiftLift V hV A hAV = (extShiftLift V hV B hBV)† ∘L extShiftLift V hV V rfl := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left]
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f g =>
    simp only [extShiftLift_apply_coe, UniformSpace.Completion.inner_coe]
    rcases f with ⟨f⟩; rcases g with ⟨g⟩
    induction f using Finsupp.induction_linear with
    | zero =>
      have h0 : ∀ C : K →L[ℂ] K, extShiftMapRange V hV C (ExtShiftPre.ofFinsupp 0) = 0 := fun C ↦
        congr_arg ExtShiftPre.ofFinsupp (Finsupp.mapRange_zero (f := C) (hf := map_zero C))
      rw [h0 A, h0 V, inner_zero_left, inner_zero_left]
    | add _ _ ih₁ ih₂ =>
      have ha : ∀ C : K →L[ℂ] K, ∀ u v : ℕ →₀ K,
          extShiftMapRange V hV C (ExtShiftPre.ofFinsupp (u + v)) =
            extShiftMapRange V hV C (ExtShiftPre.ofFinsupp u) +
            extShiftMapRange V hV C (ExtShiftPre.ofFinsupp v) :=
        fun C u v ↦ (extShiftMapRange V hV C).map_add _ _
      rw [ha A, ha V, inner_add_left, inner_add_left, ih₁, ih₂]
    | single n x₀ =>
      induction g using Finsupp.induction_linear with
      | zero =>
        have h0B : extShiftMapRange V hV B (ExtShiftPre.ofFinsupp 0) = 0 :=
          congr_arg ExtShiftPre.ofFinsupp (Finsupp.mapRange_zero (f := B) (hf := map_zero B))
        rw [h0B, show (ExtShiftPre.ofFinsupp (V := V) (hV := hV) 0) = 0 from rfl,
          inner_zero_right, inner_zero_right]
      | add g₁ g₂ ih₁ ih₂ =>
        have hB : extShiftMapRange V hV B (ExtShiftPre.ofFinsupp (g₁ + g₂)) =
            extShiftMapRange V hV B (ExtShiftPre.ofFinsupp g₁) +
            extShiftMapRange V hV B (ExtShiftPre.ofFinsupp g₂) :=
          (extShiftMapRange V hV B).map_add _ _
        rw [hB, show (ExtShiftPre.ofFinsupp (V := V) (hV := hV) (g₁ + g₂)) =
            ExtShiftPre.ofFinsupp g₁ + ExtShiftPre.ofFinsupp g₂ from rfl,
          inner_add_right, inner_add_right, ih₁, ih₂]
      | single m y₀ =>
        change ⟪ExtShiftPre.ofFinsupp (Finsupp.mapRange A (map_zero A) (Finsupp.single n x₀)),
          ExtShiftPre.ofFinsupp (Finsupp.single m y₀)⟫_ℂ =
          ⟪ExtShiftPre.ofFinsupp (Finsupp.mapRange V (map_zero V) (Finsupp.single n x₀)),
          ExtShiftPre.ofFinsupp (Finsupp.mapRange B (map_zero B) (Finsupp.single m y₀))⟫_ℂ
        rw [Finsupp.mapRange_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
          extShiftPre_inner_single, extShiftPre_inner_single]
        have h1 : (V ^ (max n m - n)) (A x₀) = A ((V ^ (max n m - n)) x₀) :=
          DFunLike.congr_fun (pow_comm_of_comm_ext hAV.symm (max n m - n)) x₀
        have h2 : (V ^ (max n m - m)) (B y₀) = B ((V ^ (max n m - m)) y₀) :=
          DFunLike.congr_fun (pow_comm_of_comm_ext hBV.symm (max n m - m)) y₀
        have h3 : (V ^ (max n m - n)) (V x₀) = V ((V ^ (max n m - n)) x₀) :=
          DFunLike.congr_fun (pow_comm_of_comm_ext rfl (max n m - n)) x₀
        rw [h1, h2, h3, hrel, comp_apply, adjoint_inner_left]

private noncomputable def linearIsometryEquivOfUnitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K →L[ℂ] K) (hu : u ∈ unitary (K →L[ℂ] K)) :
    K ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective
    ⟨u.toLinearMap, ((isometry_iff_adjoint_comp_self u).mpr
      (Unitary.mem_iff.mp hu).1).norm_map_of_map_zero (map_zero u)⟩
    fun y ↦ ⟨(star u) y, DFunLike.congr_fun (Unitary.mem_iff.mp hu).2 y⟩

private lemma coe_linearIsometryEquivOfUnitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K →L[ℂ] K) (hu : u ∈ unitary (K →L[ℂ] K)) :
    (linearIsometryEquivOfUnitary u hu : K →L[ℂ] K) = u :=
  ContinuousLinearMap.ext fun x ↦ by
    let u_isom : K →ₗᵢ[ℂ] K := ⟨u.toLinearMap, ((isometry_iff_adjoint_comp_self u).mpr
      (Unitary.mem_iff.mp hu).1).norm_map_of_map_zero (map_zero u)⟩
    have hsurj : Function.Surjective u_isom :=
      fun y ↦ ⟨(star u) y, DFunLike.congr_fun (Unitary.mem_iff.mp hu).2 y⟩
    change (LinearIsometryEquiv.ofSurjective u_isom hsurj) x = u x
    exact congr_fun (LinearIsometryEquiv.coe_ofSurjective u_isom hsurj) x

private lemma linearIsometryEquiv_mem_unitary' {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : K ≃ₗᵢ[ℂ] K) :
    (U : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K) := by
  have hadj : adjoint (U : K →L[ℂ] K) = (U.symm : K →L[ℂ] K) :=
    ((eq_adjoint_iff (U.symm : K →L[ℂ] K) (U : K →L[ℂ] K)).mpr fun _ _ ↦
      ((U.inner_map_map _ _).symm.trans (by simp))).symm
  rw [Unitary.mem_iff]
  change adjoint (U : K →L[ℂ] K) * U = 1 ∧ (U : K →L[ℂ] K) * adjoint (U : K →L[ℂ] K) = 1
  rw [hadj]; constructor <;> ext x <;> simp

/-- **Simultaneous unitary extension alongside a commuting family.** Given an isometry
`V : H →L[ℂ] H` and a family `T : ι → H →L[ℂ] H` commuting with `V`, there exist a Hilbert space
`K : Type u`, a linear isometry `J : H →ₗᵢ[ℂ] K`, a unitary `U : K ≃ₗᵢ[ℂ] K`, and a family
`T' : ι → K →L[ℂ] K` extending `(V, T)` while preserving commutativity, operator and polynomial
norms, isometries, unitaries, and relations `T i = (T j)† ∘L V`. -/
theorem exists_unitary_extension_with_commuting_family {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type v}
    (V : H →L[ℂ] H) (hV : Isometry V) (T : ι → H →L[ℂ] H)
    (hTV : ∀ i, T i ∘L V = V ∘L T i) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) (T' : ι → K →L[ℂ] K),
      (∀ i, T' i ∘L (U : K →L[ℂ] K) = (U : K →L[ℂ] K) ∘L T' i) ∧
      (∀ i j, T i ∘L T j = T j ∘L T i → T' i ∘L T' j = T' j ∘L T' i) ∧
      (U : K →L[ℂ] K) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L V ∧
      (∀ i, T' i ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L T i) ∧
      (∀ i, ‖T' i‖ ≤ ‖T i‖) ∧
      (∀ i, Isometry (T i) → Isometry (T' i)) ∧
      (∀ i, T i ∈ unitary (H →L[ℂ] H) → T' i ∈ unitary (K →L[ℂ] K)) ∧
      (∀ {n : ℕ} (f : Fin n → ι) (p : MvPolynomial (Fin n) ℂ),
        ‖evalTuple (fun k ↦ T' (f k)) p‖ ≤ ‖evalTuple (fun k ↦ T (f k)) p‖) ∧
      (∀ i j, T i = (T j)† ∘L V → T' i = (T' j)† ∘L (U : K →L[ℂ] K)) := by
  let K : Type u := ExtShiftSpace V hV
  let J : H →ₗᵢ[ℂ] K := extShiftEmbed V hV
  let U_isom : K →ₗᵢ[ℂ] K := ⟨(extShiftLift V hV V rfl).toLinearMap,
    (extShiftLift_isometry V hV V rfl hV).norm_map_of_map_zero (map_zero _)⟩
  let U_surj : Function.Surjective U_isom := extShiftLift_surjective_self V hV
  let U : K ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective U_isom U_surj
  have hU_eq : (U : K →L[ℂ] K) = extShiftLift V hV V rfl :=
    ContinuousLinearMap.ext fun x ↦ congr_fun (LinearIsometryEquiv.coe_ofSurjective U_isom U_surj) x
  let T' : ι → K →L[ℂ] K := fun i ↦ extShiftLift V hV (T i) (hTV i)
  refine ⟨K, inferInstance, inferInstance, inferInstance, J, U, T',
    fun i ↦ by rw [hU_eq, extShiftLift_comp, extShiftLift_comp]
               exact extShiftLift_congr V hV (hTV i) _ _,
    fun i j hij ↦ by dsimp only [T']; rw [extShiftLift_comp, extShiftLift_comp]
                     exact extShiftLift_congr V hV hij _ _,
    hU_eq ▸ extShiftLift_intertwines_embed V hV V rfl,
    fun i ↦ extShiftLift_intertwines_embed V hV (T i) (hTV i),
    fun i ↦ norm_extShiftLift_le V hV (T i) (hTV i),
    fun i hi ↦ extShiftLift_isometry V hV (T i) (hTV i) hi,
    fun i hu ↦ ?_,
    fun {n} f p ↦ by
      obtain ⟨hc, hl⟩ := extShiftLift_evalTuple V hV (fun k ↦ T (f k)) (fun k ↦ hTV (f k)) p
      rw [hl]; exact norm_extShiftLift_le V hV _ hc,
    fun i j hrel ↦ hU_eq ▸ extShiftLift_adjoint_comp_self V hV (T i) (T j) (hTV i) (hTV j) hrel⟩
  have hstarV : star (T i) ∘L V = V ∘L star (T i) := by
    have h1 : star (T i) ∘L T i = 1 := (Unitary.mem_iff.mp hu).1
    have h2 : T i ∘L star (T i) = 1 := (Unitary.mem_iff.mp hu).2
    calc star (T i) ∘L V = star (T i) ∘L (V ∘L (T i ∘L star (T i))) := by
            rw [h2]; ext x; simp
      _ = (star (T i) ∘L (T i ∘L V)) ∘L star (T i) := by rw [hTV i]; simp only [comp_assoc]
      _ = V ∘L star (T i) := by rw [← comp_assoc (star (T i)), h1]; ext; simp
  have hinv_r : T' i ∘L extShiftLift V hV (star (T i)) hstarV = 1 := by
    dsimp only [T']; rw [extShiftLift_comp]
    exact (extShiftLift_congr V hV (Unitary.mem_iff.mp hu).2 _ _).trans (extShiftLift_one V hV)
  let U_i_isom : K →ₗᵢ[ℂ] K := ⟨(T' i).toLinearMap, (extShiftLift_isometry V hV (T i) (hTV i)
    ((isometry_iff_adjoint_comp_self (T i)).mpr (Unitary.mem_iff.mp hu).1)).norm_map_of_map_zero
    (map_zero _)⟩
  have hsurj : Function.Surjective U_i_isom := fun y ↦
    ⟨extShiftLift V hV (star (T i)) hstarV y, DFunLike.congr_fun hinv_r y⟩
  let U_i : K ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective U_i_isom hsurj
  have hUi_eq : (U_i : K →L[ℂ] K) = T' i :=
    ContinuousLinearMap.ext fun x ↦
      congr_fun (LinearIsometryEquiv.coe_ofSurjective U_i_isom hsurj) x
  exact hUi_eq ▸ linearIsometryEquiv_mem_unitary' U_i

private theorem exists_commuting_unitary_extension_fin_aux (n : ℕ) :
    ∀ {m : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (V : Fin n → H →L[ℂ] H) (W : Fin m → H ≃ₗᵢ[ℂ] H),
      (∀ i, Isometry (V i)) →
      (∀ i j, V i ∘L V j = V j ∘L V i) →
      (∀ i j, V i ∘L (W j : H →L[ℂ] H) = (W j : H →L[ℂ] H) ∘L V i) →
      (∀ i j, (W i : H →L[ℂ] H) ∘L (W j : H →L[ℂ] H) = (W j : H →L[ℂ] H) ∘L (W i : H →L[ℂ] H)) →
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (J : H →ₗᵢ[ℂ] K) (U : Fin n → K ≃ₗᵢ[ℂ] K) (W' : Fin m → K ≃ₗᵢ[ℂ] K),
        (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K) =
          (U j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K)) ∧
        (∀ i j, (U i : K →L[ℂ] K) ∘L (W' j : K →L[ℂ] K) =
          (W' j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K)) ∧
        (∀ i j, (W' i : K →L[ℂ] K) ∘L (W' j : K →L[ℂ] K) =
          (W' j : K →L[ℂ] K) ∘L (W' i : K →L[ℂ] K)) ∧
        (∀ i, (U i : K →L[ℂ] K) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L V i) ∧
        (∀ j, (W' j : K →L[ℂ] K) ∘L J.toContinuousLinearMap =
          J.toContinuousLinearMap ∘L (W j : H →L[ℂ] H)) := by
  induction n with
  | zero =>
    intro m H _ _ _ V W _ _ _ hWW
    exact ⟨H, inferInstance, inferInstance, inferInstance,
      (LinearIsometryEquiv.refl ℂ H).toLinearIsometry, Fin.elim0, W,
      fun i ↦ i.elim0, fun i ↦ i.elim0, hWW, fun i ↦ i.elim0, fun j ↦ by ext; rfl⟩
  | succ n ih =>
    intro m H _ _ _ V W hViso hVV hVW hWW
    let fam : Fin n ⊕ Fin m → H →L[ℂ] H :=
      Sum.elim (fun i ↦ V i.succ) (fun j ↦ (W j : H →L[ℂ] H))
    have hfamV : ∀ a, fam a ∘L V 0 = V 0 ∘L fam a := by
      rintro (i | j)
      · exact hVV i.succ 0
      · exact (hVW 0 j).symm
    obtain ⟨K₁, _, _, _, J₁, U₀, fam', hfam'U, hfam'_comm, hU₀_ext, hfam'_ext, _, hfam'_iso,
      hfam'_unit, -, -⟩ :=
      exists_unitary_extension_with_commuting_family (V 0) (hViso 0) fam hfamV
    let V₁ : Fin n → K₁ →L[ℂ] K₁ := fun i ↦ fam' (Sum.inl i)
    let W₁ : Fin (m + 1) → K₁ ≃ₗᵢ[ℂ] K₁ := Fin.cons U₀ fun j ↦
      linearIsometryEquivOfUnitary (fam' (Sum.inr j))
        (hfam'_unit (Sum.inr j) (linearIsometryEquiv_mem_unitary' (W j)))
    have hW₁_succ : ∀ j : Fin m, (W₁ j.succ : K₁ →L[ℂ] K₁) = fam' (Sum.inr j) := fun j ↦
      coe_linearIsometryEquivOfUnitary (fam' (Sum.inr j))
        (hfam'_unit (Sum.inr j) (linearIsometryEquiv_mem_unitary' (W j)))
    obtain ⟨K₂, _, _, _, J₂, U_tail, W₂, hUtUt, hUtW₂, hW₂W₂, hUt_ext, hW₂_ext⟩ :=
      ih V₁ W₁ (fun i ↦ hfam'_iso (Sum.inl i) (hViso i.succ))
        (fun i j ↦ hfam'_comm (Sum.inl i) (Sum.inl j) (hVV i.succ j.succ))
        (fun i j ↦ Fin.cases (hfam'U (Sum.inl i)) (fun j ↦ by
          rw [hW₁_succ]; exact hfam'_comm (Sum.inl i) (Sum.inr j) (hVW i.succ j)) j)
        (fun i j ↦ Fin.cases (Fin.cases rfl (fun j ↦ by
          rw [hW₁_succ]; exact (hfam'U (Sum.inr j)).symm) j) (fun i ↦ Fin.cases (by
          rw [hW₁_succ]; exact hfam'U (Sum.inr i)) (fun j ↦ by
          rw [hW₁_succ, hW₁_succ]; exact hfam'_comm (Sum.inr i) (Sum.inr j) (hWW i j)) j) i)
    refine ⟨K₂, inferInstance, inferInstance, inferInstance, J₂.comp J₁, Fin.cons (W₂ 0) U_tail,
      fun j ↦ W₂ j.succ,
      Fin.cases (Fin.cases rfl fun j ↦ (hUtW₂ j 0).symm)
        (fun i ↦ Fin.cases (hUtW₂ i 0) (hUtUt i)),
      Fin.cases (fun j ↦ hW₂W₂ 0 j.succ) (fun i j ↦ hUtW₂ i j.succ),
      fun i j ↦ hW₂W₂ i.succ j.succ,
      Fin.cases (by
        change (W₂ 0 : K₂ →L[ℂ] K₂) ∘L (J₂.toContinuousLinearMap ∘L J₁.toContinuousLinearMap) =
          (J₂.toContinuousLinearMap ∘L J₁.toContinuousLinearMap) ∘L V 0
        rw [← comp_assoc, hW₂_ext 0, comp_assoc, show W₁ 0 = U₀ from rfl, hU₀_ext, ← comp_assoc])
        (fun i ↦ by
          change (U_tail i : K₂ →L[ℂ] K₂) ∘L
            (J₂.toContinuousLinearMap ∘L J₁.toContinuousLinearMap) = _
          rw [← comp_assoc, hUt_ext i, comp_assoc, hfam'_ext (Sum.inl i), ← comp_assoc]; rfl),
      fun j ↦ by
        change (W₂ j.succ : K₂ →L[ℂ] K₂) ∘L
          (J₂.toContinuousLinearMap ∘L J₁.toContinuousLinearMap) = _
        rw [← comp_assoc, hW₂_ext j.succ, comp_assoc, hW₁_succ, hfam'_ext (Sum.inr j),
          ← comp_assoc]; rfl⟩

/-- **Ito's theorem (commuting unitary extension of `n` commuting isometries).** Any commuting
`n`-tuple of linear isometries `V : Fin n → H →L[ℂ] H` on a complex Hilbert space `H : Type u`
extends simultaneously to a commuting `n`-tuple of unitaries `U : Fin n → K ≃ₗᵢ[ℂ] K` on a
complex Hilbert space `K : Type u`. -/
theorem exists_commuting_unitary_extension_fin {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (V : Fin n → H →L[ℂ] H)
    (hViso : ∀ i, Isometry (V i)) (hcomm : ∀ i j, V i ∘L V j = V j ∘L V i) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U : Fin n → K ≃ₗᵢ[ℂ] K),
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K) =
        (U j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K)) ∧
      (∀ i, (U i : K →L[ℂ] K) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L V i) ∧
      (∀ m : Fin n → ℕ, J.toContinuousLinearMap† ∘L
        evalMonomial (fun i ↦ (U i : K →L[ℂ] K)) m ∘L J.toContinuousLinearMap =
        evalMonomial V m) := by
  obtain ⟨K, _, _, _, J, U, -, hUcomm, -, -, hUext, -⟩ :=
    exists_commuting_unitary_extension_fin_aux n V (Fin.elim0 : Fin 0 → H ≃ₗᵢ[ℂ] H)
      hViso hcomm (fun _ j ↦ j.elim0) (fun i ↦ i.elim0)
  refine ⟨K, inferInstance, inferInstance, inferInstance, J, U, hUcomm, hUext, fun m ↦ ?_⟩
  rw [evalMonomial_comp_intertwine hUext m, ← comp_assoc,
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self J.toContinuousLinearMap).mp J.isometry]
  ext x; simp

end CommutingExtension

end OperatorDilation
