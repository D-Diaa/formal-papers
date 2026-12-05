/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.SumOfSquares.ArithmeticGeometricForm

import PaperLib.AlgebraicGeometry.Real.BinarySumSq
import PaperLib.Optimization.SumOfSquares.BiquadraticSOS
import PaperLib.Optimization.SumOfSquares.HilbertQuartic
import PaperLib.Optimization.SumOfSquares.MotzkinSharpness
import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Hilbert's 1888 Theorem on Nonnegative Forms and Sums of Squares

This module establishes **Hilbert's 1888 Theorem** under standard Lean axioms, characterizing
exactly when every positive semidefinite (PSD) real homogeneous form of even degree `d ≥ 2` in
`n = Fintype.card σ` variables is a finite sum of squares (equivalently, when the PSD form cone
`psdFormCone σ (2 * m)` coincides with the homogeneous sum-of-squares cone `sosFormCone σ m`):
this holds if and only if `n ≤ 2`, or `d = 2`, or `(n = 3 ∧ d = 4)`.

The proof combines:
1. variable-set transport, injective variable embeddings, coordinate-hyperplane divisibility, and
   even-power coordinate lifting (`X i₀ ^ (2 * k) * f`);
2. explicit PSD non-SOS witnesses in the minimal counterexample dimensions `(3, 6)` (the
   homogeneous Motzkin ternary sextic `motzkinHom`) and `(4, 4)` (the Choi–Lam quaternary quartic
   `choiLamQuartic`);
3. the positive Hilbert cases (`d = 0`, `n = 0`, `n = 1`, binary forms `n = 2`, quadratic forms
   `d = 2`, and ternary quartics `(n, d) = (3, 4)`);
4. the complete classification equivalence, boundary sharpness at `d = 0` and odd `d`, and the
   inhomogeneous (affine) Hilbert 1888 theorem.

## Main definitions

* `PaperLib.AlgebraicGeometry.Real.zeroCoordAlgHom`: the `ℝ`-algebra endomorphism setting
  coordinate `i₀` to `0`.
* `PaperLib.AlgebraicGeometry.Real.motzkinHom`: the homogeneous Motzkin ternary sextic in
  `MvPolynomial (Fin 3) ℝ`.
* `PaperLib.AlgebraicGeometry.Real.choiLamQuartic`: the Choi–Lam quaternary quartic in
  `MvPolynomial (Fin 4) ℝ`.

## Main results

* `PaperLib.AlgebraicGeometry.Real.isPSDForm_rename_equiv_iff`,
  `PaperLib.AlgebraicGeometry.Real.isSumSq_rename_equiv_iff`,
  `PaperLib.AlgebraicGeometry.Real.isSOSForm_rename_equiv_iff`,
  `PaperLib.AlgebraicGeometry.Real.forall_isPSDForm_isSumSq_iff_of_equiv`: variable bijection
  transport.
* `PaperLib.AlgebraicGeometry.Real.isSumSq_of_isSumSq_rename_injective`,
  `PaperLib.AlgebraicGeometry.Real.X_dvd_tfae`,
  `PaperLib.AlgebraicGeometry.Real.isPSDForm_X_pow_two_mul`,
  `PaperLib.AlgebraicGeometry.Real.isSumSq_X_pow_two_mul_iff`: variable embedding, hyperplane
  divisibility, and degree lifting.
* `PaperLib.AlgebraicGeometry.Real.isPSDForm_motzkinHom`,
  `PaperLib.AlgebraicGeometry.Real.not_isSumSq_motzkinHom`,
  `PaperLib.AlgebraicGeometry.Real.isPSDForm_choiLamQuartic`,
  `PaperLib.AlgebraicGeometry.Real.not_isSumSq_choiLamQuartic`: Motzkin `(3, 6)` and Choi–Lam
  `(4, 4)` counterexamples.
* `PaperLib.AlgebraicGeometry.Real.isSOSForm_of_isPSDForm_hilbertCases`,
  `PaperLib.AlgebraicGeometry.Real.exists_isPSDForm_not_isSumSq_of_not_hilbertCases`,
  `PaperLib.AlgebraicGeometry.Real.hilbert_1888_tfae`,
  `PaperLib.AlgebraicGeometry.Real.psdFormCone_eq_sosFormCone_iff`,
  `PaperLib.AlgebraicGeometry.Real.hilbert_1888_fin`,
  `PaperLib.AlgebraicGeometry.Real.hilbert_1888_inhomogeneous`: Hilbert's 1888 theorem in
  general finite-index, `Fin n`, and inhomogeneous forms, plus boundary sharpness at `d = 0` and
  odd `d`.

## References

* D. Hilbert, *Über die Darstellung definiter Formen als Summe von Formenquadraten*, Math. Ann. 32
  (1888), 342–350, doi:10.1007/bf01443605.
* M. Marshall, *Positive Polynomials and Sums of Squares*, Mathematical Surveys and Monographs,
  vol. 146, AMS, Providence, RI, 2008, Theorem 1.2.1 and Examples 1.2.2–1.2.3,
  doi:10.1090/surv/146.
* T. S. Motzkin, *The arithmetic-geometric inequality*, in *Inequalities* (O. Shisha, ed.),
  Academic Press, New York, 1967, pp. 205–224.
* M.-D. Choi and T.-Y. Lam, *An old question of Hilbert*, Queen's Papers in Pure and Appl. Math.
  46 (1977), 385–405.
-/

public section

open MvPolynomial Optimization.SumOfSquares

namespace PaperLib.AlgebraicGeometry.Real

/-! ### Variable Transport, Variable Embedding, and Degree Lifting -/

section VariableTransportAndLifting

private lemma isSumSq_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {a : R} (ha : IsSumSq a) : IsSumSq (φ a) := by
  induction ha with
  | zero => simp [IsSumSq.zero]
  | sq_add x _ ih =>
    rw [map_add, map_mul]
    exact IsSumSq.sq_add (φ x) ih

private lemma isSumSq_of_fin_sum_sq {R : Type*} [CommSemiring R] {k : ℕ} (g : Fin k → R) :
    IsSumSq (∑ j : Fin k, g j ^ 2) :=
  IsSumSq.sum_sq Finset.univ g

private lemma exists_fin_sum_sq_of_isSumSq {R : Type*} [CommSemiring R] {p : R}
    (hp : IsSumSq p) : ∃ (k : ℕ) (g : Fin k → R), p = ∑ j : Fin k, g j ^ 2 := by
  induction hp with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | @sq_add x s _ ih =>
    obtain ⟨k, g, rfl⟩ := ih
    refine ⟨k + 1, Fin.cons x g, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, sq]
    simp

/-- Transport of positive semidefinite forms along a bijection of variable sets. -/
theorem isPSDForm_rename_equiv_iff {σ τ : Type*} (e : σ ≃ τ) {d : ℕ} {f : MvPolynomial σ ℝ} :
    IsPSDForm d f ↔ IsPSDForm d (MvPolynomial.rename e f) := by
  constructor
  · exact fun hf ↦ hf.rename e
  · intro hf
    have hback := hf.rename e.symm
    have heq : MvPolynomial.rename e.symm (MvPolynomial.rename e f) = f := by
      rw [rename_rename]
      simp
    rwa [heq] at hback

/-- Transport of finite sums of squares along a bijection of variable sets. -/
theorem isSumSq_rename_equiv_iff {σ τ : Type*} (e : σ ≃ τ) {f : MvPolynomial σ ℝ} :
    IsSumSq f ↔ IsSumSq (MvPolynomial.rename e f) := by
  constructor
  · exact fun hf ↦ isSumSq_map (MvPolynomial.rename e).toRingHom hf
  · intro hf
    have hback := isSumSq_map (MvPolynomial.rename e.symm).toRingHom hf
    have heq : (MvPolynomial.rename e.symm).toRingHom (MvPolynomial.rename e f) = f := by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_rename]
      simp
    rwa [heq] at hback

/-- Transport of homogeneous sum-of-squares forms along a bijection of variable sets. -/
theorem isSOSForm_rename_equiv_iff {σ τ : Type*} (e : σ ≃ τ) {m : ℕ}
    {f : MvPolynomial σ ℝ} :
    IsSOSForm m f ↔ IsSOSForm m (MvPolynomial.rename e f) := by
  constructor
  · exact fun hf ↦ hf.rename e
  · intro hf
    have hback := hf.rename e.symm
    have heq : MvPolynomial.rename e.symm (MvPolynomial.rename e f) = f := by
      rw [rename_rename]
      simp
    rwa [heq] at hback

/-- Equivalence of the property "every PSD form of degree `d` is a sum of squares" under a
bijection of variable sets. -/
theorem forall_isPSDForm_isSumSq_iff_of_equiv {σ τ : Type*} (e : σ ≃ τ) {d : ℕ} :
    (∀ f : MvPolynomial σ ℝ, IsPSDForm d f → IsSumSq f) ↔
      (∀ g : MvPolynomial τ ℝ, IsPSDForm d g → IsSumSq g) := by
  constructor
  · intro hσ g hg
    have hg' : IsPSDForm d (MvPolynomial.rename e.symm g) :=
      (isPSDForm_rename_equiv_iff e.symm).mp hg
    have hsos := hσ _ hg'
    have heq : MvPolynomial.rename e (MvPolynomial.rename e.symm g) = g := by
      rw [rename_rename]
      simp
    rw [← heq]
    exact (isSumSq_rename_equiv_iff e).mp hsos
  · intro hτ f hf
    have hf' : IsPSDForm d (MvPolynomial.rename e f) :=
      (isPSDForm_rename_equiv_iff e).mp hf
    exact (isSumSq_rename_equiv_iff e).mpr (hτ _ hf')

/-- If `ι : σ → τ` is injective and `MvPolynomial.rename ι f` is a finite sum of squares, then
`f` is a finite sum of squares in `MvPolynomial σ ℝ`. -/
theorem isSumSq_of_isSumSq_rename_injective {σ τ : Type*} {ι : σ → τ}
    (hι : Function.Injective ι) {f : MvPolynomial σ ℝ}
    (hf : IsSumSq (MvPolynomial.rename ι f)) : IsSumSq f := by
  classical
  let π : MvPolynomial τ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
    MvPolynomial.aeval fun j ↦
      if h : ∃ i : σ, ι i = j then MvPolynomial.X h.choose else 0
  have hcomp : π.comp (MvPolynomial.rename ι) = AlgHom.id ℝ (MvPolynomial σ ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.coe_comp, Function.comp_apply, rename_X, AlgHom.coe_id, id_eq, π,
      aeval_X]
    have hex : ∃ i' : σ, ι i' = ι i := ⟨i, rfl⟩
    split_ifs
    congr 1
    exact hι hex.choose_spec
  have hfix : π (MvPolynomial.rename ι f) = f := by
    have hcongr := AlgHom.congr_fun hcomp f
    simpa only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq] using hcongr
  rw [← hfix]
  exact isSumSq_map π.toRingHom hf

/-- An injective variable embedding sends a PSD non-SOS form to a PSD non-SOS form. -/
theorem isPSDForm_and_not_isSumSq_rename {σ τ : Type*} {ι : σ → τ}
    (hι : Function.Injective ι) {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf_psd : IsPSDForm d f) (hf_nsos : ¬ IsSumSq f) :
    IsPSDForm d (MvPolynomial.rename ι f) ∧ ¬ IsSumSq (MvPolynomial.rename ι f) :=
  ⟨hf_psd.rename ι, fun h ↦ hf_nsos (isSumSq_of_isSumSq_rename_injective hι h)⟩

/-- The `ℝ`-algebra endomorphism of `MvPolynomial σ ℝ` sending `X i₀` to `0` and fixing all other
coordinate variables `X i` (`i ≠ i₀`). -/
noncomputable def zeroCoordAlgHom {σ : Type*} (i₀ : σ) :
    MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ := by
  classical
  exact MvPolynomial.aeval fun i ↦ if i = i₀ then 0 else MvPolynomial.X i

/-- Evaluation of `zeroCoordAlgHom i₀` on `X i₀`. -/
@[simp] theorem zeroCoordAlgHom_X_self {σ : Type*} (i₀ : σ) :
    zeroCoordAlgHom i₀ (X i₀) = 0 := by
  classical
  change MvPolynomial.aeval (fun i ↦ if i = i₀ then (0 : MvPolynomial σ ℝ) else X i) (X i₀) = 0
  simp

/-- Evaluation of `zeroCoordAlgHom i₀` on `X i` when `i ≠ i₀`. -/
@[simp] theorem zeroCoordAlgHom_X_of_ne {σ : Type*} {i₀ i : σ} (hi : i ≠ i₀) :
    zeroCoordAlgHom i₀ (X i) = X i := by
  classical
  change MvPolynomial.aeval (fun j ↦ if j = i₀ then (0 : MvPolynomial σ ℝ) else X j) (X i) = X i
  simp [hi]

private lemma zeroCoordAlgHom_monomial {σ : Type*} (i₀ : σ) (u : σ →₀ ℕ) (c : ℝ) :
    zeroCoordAlgHom i₀ (monomial u c) = if u i₀ = 0 then monomial u c else 0 := by
  classical
  change MvPolynomial.aeval (fun j ↦ if j = i₀ then (0 : MvPolynomial σ ℝ) else X j)
    (monomial u c) = _
  rw [aeval_monomial, algebraMap_eq]
  by_cases hu : u i₀ = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
    have hprod : (u.prod fun i e ↦ (if i = i₀ then (0 : MvPolynomial σ ℝ) else X i) ^ e) =
        u.prod fun i e ↦ X i ^ e := by
      refine Finsupp.prod_congr fun i hi ↦ ?_
      have hne : i ≠ i₀ := fun h ↦ by
        rw [h] at hi
        exact Finsupp.mem_support_iff.mp hi hu
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [hprod, ← monomial_eq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    have hmem : i₀ ∈ u.support := Finsupp.mem_support_iff.mpr hu
    have hzero : (u.prod fun i e ↦ (if i = i₀ then (0 : MvPolynomial σ ℝ) else X i) ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hmem ?_
      simp [hu]
    rw [hzero, mul_zero]

private lemma eval_zeroCoordAlgHom {σ : Type*} (i₀ : σ) (h : MvPolynomial σ ℝ)
    (x y : σ → ℝ) (hy0 : y i₀ = 0) (hy : ∀ i, i ≠ i₀ → y i = x i) :
    eval x (zeroCoordAlgHom i₀ h) = eval y h := by
  classical
  have hcomp : (eval x).comp (zeroCoordAlgHom i₀).toRingHom = eval y := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      by_cases hi : i = i₀
      · subst hi; simp [hy0]
      · simp [hi, hy i hi]
  exact RingHom.congr_fun hcomp h

/-- Equivalence between divisibility by `X i₀`, vanishing under `zeroCoordAlgHom i₀`, and
vanishing on the coordinate hyperplane `{x | x i₀ = 0}`. -/
theorem X_dvd_tfae {σ : Type*} (i₀ : σ) (h : MvPolynomial σ ℝ) :
    [X i₀ ∣ h,
     zeroCoordAlgHom i₀ h = 0,
     ∀ x : σ → ℝ, x i₀ = 0 → eval x h = 0].TFAE := by
  classical
  tfae_have 1 → 2 := by
    rintro ⟨q, rfl⟩
    rw [map_mul, zeroCoordAlgHom_X_self, zero_mul]
  tfae_have 2 → 3 := by
    intro hh x hx
    have hev := eval_zeroCoordAlgHom i₀ h x x hx (fun _ _ ↦ rfl)
    rw [hh, map_zero] at hev
    exact hev.symm
  tfae_have 3 → 2 := by
    intro hvan
    apply MvPolynomial.funext
    intro x
    rw [eval_zeroCoordAlgHom i₀ h x (Function.update x i₀ 0) (Function.update_self i₀ 0 x)
      (fun _ hi ↦ Function.update_of_ne hi 0 x), map_zero]
    exact hvan (Function.update x i₀ 0) (Function.update_self i₀ 0 x)
  tfae_have 2 → 1 := by
    intro hh
    have hcoeff : ∀ u ∈ h.support, 1 ≤ u i₀ := by
      intro u hu
      by_contra hlt
      have hu0 : u i₀ = 0 := by omega
      have hcu : (zeroCoordAlgHom i₀ h).coeff u = h.coeff u := by
        conv_lhs => rw [h.as_sum]
        rw [map_sum, coeff_sum]
        have hsum : (∑ v ∈ h.support, (zeroCoordAlgHom i₀ (monomial v (h.coeff v))).coeff u) =
            ∑ v ∈ h.support, if v = u then h.coeff v else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [zeroCoordAlgHom_monomial]
          by_cases hv0 : v i₀ = 0
          · simp [hv0, coeff_monomial]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv0)]
            have h0 : (0 : MvPolynomial σ ℝ).coeff u = 0 := by simp
            rw [h0, ite_eq_right_iff.mpr (fun hvu ↦ by subst hvu; exact absurd hu0 hv0)]
        rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun hmem ↦ absurd hu hmem)]
      rw [hh] at hcu
      change (0 : MvPolynomial σ ℝ).coeff u = h.coeff u at hcu
      rw [AddMonoidAlgebra.coeff_zero] at hcu
      exact (mem_support_iff.mp hu) hcu.symm
    refine ⟨∑ u ∈ h.support, monomial (u - Finsupp.single i₀ 1) (h.coeff u), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [h.as_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hsingle : Finsupp.single i₀ 1 + (u - Finsupp.single i₀ 1) = u := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        have hu1 := hcoeff u hu
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hi]
    have hmul_mon :
        (X i₀ : MvPolynomial σ ℝ) * monomial (u - Finsupp.single i₀ 1) (h.coeff u) =
          monomial (Finsupp.single i₀ 1 + (u - Finsupp.single i₀ 1)) (h.coeff u) := by
      change monomial (Finsupp.single i₀ 1) (1 : ℝ) *
          monomial (u - Finsupp.single i₀ 1) (h.coeff u) = _
      rw [monomial_mul_monomial, one_mul]
    rw [hmul_mon, hsingle]
  tfae_finish

/-- A polynomial `h : MvPolynomial σ ℝ` is divisible by `X i₀` if and only if it vanishes on the
coordinate hyperplane `x i₀ = 0`. -/
theorem X_dvd_iff_forall_eval_eq_zero {σ : Type*} (i₀ : σ) {h : MvPolynomial σ ℝ} :
    X i₀ ∣ h ↔ ∀ x : σ → ℝ, x i₀ = 0 → eval x h = 0 :=
  (X_dvd_tfae i₀ h).out 1 3

/-- Multiplying a PSD form of degree `d` by `X i₀ ^ (2 * k)` yields a PSD form of degree
`d + 2 * k`. -/
theorem isPSDForm_X_pow_two_mul {σ : Type*} (i₀ : σ) {d : ℕ} (k : ℕ)
    {f : MvPolynomial σ ℝ} (hf : IsPSDForm d f) :
    IsPSDForm (d + 2 * k) (X i₀ ^ (2 * k) * f) := by
  refine isPSDForm_iff.mpr ⟨?_, ?_⟩
  · rw [add_comm]
    have hpow : (X i₀ ^ (2 * k) : MvPolynomial σ ℝ).IsHomogeneous (2 * k) := by
      simpa only [one_mul] using (isHomogeneous_X ℝ i₀).pow (2 * k)
    exact hpow.mul hf.isHomogeneous
  · intro x
    rw [map_mul, map_pow, eval_X]
    exact mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k) (hf.eval_nonneg x)

/-- Multiplying `f` by `X i₀ ^ (2 * k)` preserves being a finite sum of squares in both
directions. -/
theorem isSumSq_X_pow_two_mul_iff {σ : Type*} (i₀ : σ) (k : ℕ) (f : MvPolynomial σ ℝ) :
    IsSumSq (X i₀ ^ (2 * k) * f) ↔ IsSumSq f := by
  constructor
  · induction k with
    | zero =>
      intro h
      simpa using h
    | succ k ih =>
      intro hsos
      obtain ⟨r, h, hsum⟩ := exists_fin_sum_sq_of_isSumSq hsos
      have hdvd : ∀ j : Fin r, X i₀ ∣ h j := fun j ↦ by
        rw [X_dvd_iff_forall_eval_eq_zero]
        intro x hx
        have hev := congrArg (eval x) hsum
        rw [map_mul, map_pow, eval_X, hx] at hev
        have hpow : (0 : ℝ) ^ (2 * (k + 1)) = 0 := zero_pow (by omega)
        rw [hpow, zero_mul, map_sum] at hev
        have hsq_zero : ∑ l : Fin r, eval x (h l) ^ 2 = 0 := by
          simpa only [map_pow] using hev.symm
        have hj0 : eval x (h j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp
            hsq_zero j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hj0
      choose q hq using hdvd
      have hfactor : X i₀ ^ 2 * (X i₀ ^ (2 * k) * f) = X i₀ ^ 2 * ∑ j : Fin r, q j ^ 2 := by
        calc
          X i₀ ^ 2 * (X i₀ ^ (2 * k) * f)
              = X i₀ ^ (2 * (k + 1)) * f := by rw [← mul_assoc, ← pow_add]; ring_nf
          _ = ∑ j : Fin r, h j ^ 2 := hsum
          _ = ∑ j : Fin r, (X i₀ * q j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [hq j]
          _ = X i₀ ^ 2 * ∑ j : Fin r, q j ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hx2 : (X i₀ : MvPolynomial σ ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (X_ne_zero i₀)
      have hcancel : X i₀ ^ (2 * k) * f = ∑ j : Fin r, q j ^ 2 := mul_left_cancel₀ hx2 hfactor
      exact ih (hcancel ▸ isSumSq_of_fin_sum_sq q)
  · intro hsos
    obtain ⟨r, h, rfl⟩ := exists_fin_sum_sq_of_isSumSq hsos
    have hmul : X i₀ ^ (2 * k) * ∑ j : Fin r, h j ^ 2 = ∑ j : Fin r, (X i₀ ^ k * h j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    exact isSumSq_of_fin_sum_sq _

/-- Degree lifting preserves PSD non-SOS forms: if `f ∈ P_{σ, d}` is not a sum of squares, then
`X i₀ ^ (2 * k) * f ∈ P_{σ, d + 2 * k}` is not a sum of squares. -/
theorem isPSDForm_and_not_isSumSq_X_pow_two_mul {σ : Type*} (i₀ : σ) {d : ℕ} (k : ℕ)
    {f : MvPolynomial σ ℝ} (hf_psd : IsPSDForm d f) (hf_nsos : ¬ IsSumSq f) :
    IsPSDForm (d + 2 * k) (X i₀ ^ (2 * k) * f) ∧ ¬ IsSumSq (X i₀ ^ (2 * k) * f) :=
  ⟨isPSDForm_X_pow_two_mul i₀ k hf_psd,
    fun h ↦ hf_nsos ((isSumSq_X_pow_two_mul_iff i₀ k f).mp h)⟩

end VariableTransportAndLifting

/-! ### The Motzkin Ternary Sextic and the Choi–Lam Quaternary Quartic -/

section Counterexamples

/-- The **homogeneous Motzkin ternary sextic**
`X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 6` in
`MvPolynomial (Fin 3) ℝ`. -/
@[expose] noncomputable def motzkinHom : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 6

/-- Definitional formula for `PaperLib.AlgebraicGeometry.Real.motzkinHom`. -/
theorem motzkinHom_def :
    motzkinHom =
      X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 6 := rfl

/-- Evaluation formula for `PaperLib.AlgebraicGeometry.Real.motzkinHom`. -/
@[simp] theorem eval_motzkinHom (x : Fin 3 → ℝ) :
    eval x motzkinHom =
      x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 - 3 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 6 := by
  simp [motzkinHom_def]

private lemma isHomogeneous_motzkinHom : motzkinHom.IsHomogeneous 6 := by
  rw [motzkinHom_def]
  have hx04 : (X 0 ^ 4 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 :=
    (isHomogeneous_X ℝ 0).pow 4
  have hx12 : (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    (isHomogeneous_X ℝ 1).pow 2
  have hx02 : (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    (isHomogeneous_X ℝ 0).pow 2
  have hx14 : (X 1 ^ 4 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 :=
    (isHomogeneous_X ℝ 1).pow 4
  have hx22 : (X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    (isHomogeneous_X ℝ 2).pow 2
  have hx26 : (X 2 ^ 6 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 6 :=
    (isHomogeneous_X ℝ 2).pow 6
  have h1 : (X 0 ^ 4 * X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 6 := hx04.mul hx12
  have h2 : (X 0 ^ 2 * X 1 ^ 4 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 6 := hx02.mul hx14
  have h3 : (3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 6 := by
    have h3eq : (3 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 =
        C 3 * (X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2) := by
      rw [map_ofNat]; ring
    rw [h3eq]
    exact ((hx02.mul hx12).mul hx22).C_mul 3
  exact ((h1.add h2).sub h3).add hx26

/-- **Motzkin's ternary sextic is PSD**: `motzkinHom ∈ P_{Fin 3, 6}`. -/
theorem isPSDForm_motzkinHom : IsPSDForm 6 motzkinHom := by
  refine isPSDForm_iff.mpr ⟨isHomogeneous_motzkinHom, fun x ↦ ?_⟩
  rw [eval_motzkinHom]
  by_cases hx2 : x 2 = 0
  · rw [hx2]
    nlinarith [sq_nonneg (x 0 * x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  · have hscale :
        x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 - 3 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 6 =
          x 2 ^ 6 * eval ![x 0 / x 2, x 1 / x 2] motzkinBivariate := by
      simp only [motzkinBivariate_def, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
        eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hx2]
    rw [hscale]
    exact mul_nonneg (by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul']; exact sq_nonneg _)
      (eval_motzkinBivariate_nonneg _)

/-- **Motzkin's ternary sextic is not a sum of squares**: `¬ IsSumSq motzkinHom`. -/
theorem not_isSumSq_motzkinHom : ¬ IsSumSq motzkinHom := by
  intro hsos
  let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval ![X 0, X 1, 1]
  have hmap : ψ motzkinHom = motzkinBivariate := by
    simp only [motzkinHom_def, motzkinBivariate_def, map_add, map_sub, map_mul, map_pow,
      map_ofNat, ψ, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact not_isSumSq_motzkinBivariate (hmap ▸ isSumSq_map ψ.toRingHom hsos)

/-- **Motzkin's ternary sextic is not in the homogeneous SOS cone**: `¬ IsSOSForm 3 motzkinHom`. -/
theorem not_isSOSForm_motzkinHom : ¬ IsSOSForm 3 motzkinHom :=
  fun h ↦ not_isSumSq_motzkinHom h.isSumSq

/-- The **Choi–Lam quaternary quartic**
`X 0 ^ 4 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 2 + X 3 ^ 2 * X 1 ^ 2 - 4 * X 0 * X 1 * X 2 * X 3`
in `MvPolynomial (Fin 4) ℝ`. -/
@[expose] noncomputable def choiLamQuartic : MvPolynomial (Fin 4) ℝ :=
  X 0 ^ 4 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 2 + X 3 ^ 2 * X 1 ^ 2 -
    4 * X 0 * X 1 * X 2 * X 3

/-- Definitional formula for `PaperLib.AlgebraicGeometry.Real.choiLamQuartic`. -/
theorem choiLamQuartic_def :
    choiLamQuartic =
      X 0 ^ 4 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 2 + X 3 ^ 2 * X 1 ^ 2 -
        4 * X 0 * X 1 * X 2 * X 3 := rfl

/-- Evaluation formula for `PaperLib.AlgebraicGeometry.Real.choiLamQuartic`. -/
@[simp] theorem eval_choiLamQuartic (x : Fin 4 → ℝ) :
    eval x choiLamQuartic =
      x 0 ^ 4 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 3 ^ 2 + x 3 ^ 2 * x 1 ^ 2 -
        4 * x 0 * x 1 * x 2 * x 3 := by
  simp [choiLamQuartic_def]

private lemma isHomogeneous_choiLamQuartic : choiLamQuartic.IsHomogeneous 4 := by
  rw [choiLamQuartic_def]
  have hx0 : (X 0 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
  have hx1 : (X 1 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
  have hx2 : (X 2 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 2
  have hx3 : (X 3 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 3
  have h0 : (X 0 ^ 4 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 4 := hx0.pow 4
  have h12 : (X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 4 :=
    (hx1.pow 2).mul (hx2.pow 2)
  have h23 : (X 2 ^ 2 * X 3 ^ 2 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 4 :=
    (hx2.pow 2).mul (hx3.pow 2)
  have h31 : (X 3 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 4 :=
    (hx3.pow 2).mul (hx1.pow 2)
  have h4 : (4 * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 4 := by
    have heq : (4 : MvPolynomial (Fin 4) ℝ) * X 0 * X 1 * X 2 * X 3 =
        C 4 * (X 0 * X 1 * X 2 * X 3) := by
      rw [map_ofNat]; ring
    rw [heq]
    exact (((hx0.mul hx1).mul hx2).mul hx3).C_mul 4
  exact (((h0.add h12).add h23).add h31).sub h4

/-- **The Choi–Lam quaternary quartic is PSD**: `choiLamQuartic ∈ P_{Fin 4, 4}`. -/
theorem isPSDForm_choiLamQuartic : IsPSDForm 4 choiLamQuartic := by
  refine isPSDForm_iff.mpr ⟨isHomogeneous_choiLamQuartic, fun x ↦ ?_⟩
  rw [eval_choiLamQuartic]
  have hid :
      (x 0 ^ 2 - |x 1 * x 2|) ^ 2 + (|x 2 * x 3| - |x 3 * x 1|) ^ 2 +
        2 * |x 1 * x 2| * (|x 0| - |x 3|) ^ 2 +
        4 * (|x 0 * x 1 * x 2 * x 3| - x 0 * x 1 * x 2 * x 3) =
      x 0 ^ 4 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 3 ^ 2 + x 3 ^ 2 * x 1 ^ 2 -
        4 * x 0 * x 1 * x 2 * x 3 := by
    have h12 : |x 1 * x 2| ^ 2 = (x 1 * x 2) ^ 2 := sq_abs _
    have h23 : |x 2 * x 3| ^ 2 = (x 2 * x 3) ^ 2 := sq_abs _
    have h31 : |x 3 * x 1| ^ 2 = (x 3 * x 1) ^ 2 := sq_abs _
    have h0 : |x 0| ^ 2 = x 0 ^ 2 := sq_abs _
    have h3 : |x 3| ^ 2 = x 3 ^ 2 := sq_abs _
    have hcross1 : |x 2 * x 3| * |x 3 * x 1| = x 3 ^ 2 * |x 1 * x 2| := by
      rw [← abs_mul, show (x 2 * x 3) * (x 3 * x 1) = x 3 ^ 2 * (x 1 * x 2) by ring, abs_mul,
        abs_pow, sq_abs]
    have hcross2 : |x 1 * x 2| * |x 0| * |x 3| = |x 0 * x 1 * x 2 * x 3| := by
      rw [← abs_mul, ← abs_mul]
      congr 1
      ring
    calc
      (x 0 ^ 2 - |x 1 * x 2|) ^ 2 + (|x 2 * x 3| - |x 3 * x 1|) ^ 2 +
          2 * |x 1 * x 2| * (|x 0| - |x 3|) ^ 2 +
          4 * (|x 0 * x 1 * x 2 * x 3| - x 0 * x 1 * x 2 * x 3)
          = x 0 ^ 4 - 2 * x 0 ^ 2 * |x 1 * x 2| + |x 1 * x 2| ^ 2 +
              (|x 2 * x 3| ^ 2 - 2 * (|x 2 * x 3| * |x 3 * x 1|) + |x 3 * x 1| ^ 2) +
              (2 * |x 1 * x 2| * |x 0| ^ 2 - 4 * (|x 1 * x 2| * |x 0| * |x 3|) +
                2 * |x 1 * x 2| * |x 3| ^ 2) +
              4 * |x 0 * x 1 * x 2 * x 3| - 4 * x 0 * x 1 * x 2 * x 3 := by ring
      _ = x 0 ^ 4 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 3 ^ 2 + x 3 ^ 2 * x 1 ^ 2 -
            4 * x 0 * x 1 * x 2 * x 3 := by
          rw [h12, h23, h31, h0, h3, hcross1, hcross2]
          ring
  rw [← hid]
  refine add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_) ?_
  · exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (sq_nonneg _)
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (le_abs_self _))

private lemma choiLamQuartic_eq_monomials :
    choiLamQuartic =
      monomial (Finsupp.single 0 4) (1 : ℝ) +
        monomial (Finsupp.single 1 2 + Finsupp.single 2 2) (1 : ℝ) +
        monomial (Finsupp.single 2 2 + Finsupp.single 3 2) (1 : ℝ) +
        monomial (Finsupp.single 3 2 + Finsupp.single 1 2) (1 : ℝ) -
        monomial
          (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1)
          (4 : ℝ) := by
  simp only [choiLamQuartic_def, monomial_eq, Finsupp.prod_single_index, pow_zero, map_one,
    one_mul, map_ofNat]
  have h12 : (Finsupp.single (1 : Fin 4) 2).prod (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) =
      X 1 ^ 2 := by simp
  have h22 : (Finsupp.single (2 : Fin 4) 2).prod (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) =
      X 2 ^ 2 := by simp
  have h32 : (Finsupp.single (3 : Fin 4) 2).prod (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) =
      X 3 ^ 2 := by simp
  have h01 : (Finsupp.single (0 : Fin 4) 1).prod (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) =
      X 0 := by simp
  have h11 : (Finsupp.single (1 : Fin 4) 1).prod (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) =
      X 1 := by simp
  have h21 : (Finsupp.single (2 : Fin 4) 1).prod (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) =
      X 2 := by simp
  have h31 : (Finsupp.single (3 : Fin 4) 1).prod (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) =
      X 3 := by simp
  have hprod12 :
      (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 2).prod
          (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) = X 1 ^ 2 * X 2 ^ 2 := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), h12, h22]
  have hprod23 :
      (Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2).prod
          (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) = X 2 ^ 2 * X 3 ^ 2 := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), h22, h32]
  have hprod31 :
      (Finsupp.single (3 : Fin 4) 2 + Finsupp.single 1 2).prod
          (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) = X 3 ^ 2 * X 1 ^ 2 := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), h32, h12]
  have hprod0123 :
      (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 + Finsupp.single 2 1 +
          Finsupp.single 3 1).prod (fun a b ↦ (X a : MvPolynomial (Fin 4) ℝ) ^ b) =
        X 0 * X 1 * X 2 * X 3 := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      h01, h11, h21, h31]
  rw [hprod12, hprod23, hprod31, hprod0123]
  ring

private lemma coeff_add_apply {σ : Type*} (p q : MvPolynomial σ ℝ) (u : σ →₀ ℕ) :
    (p + q).coeff u = p.coeff u + q.coeff u := rfl

private lemma coeff_sub_apply {σ : Type*} (p q : MvPolynomial σ ℝ) (u : σ →₀ ℕ) :
    (p - q).coeff u = p.coeff u - q.coeff u := rfl

private lemma coeff_monomial_eq_zero_of_apply_ne {σ : Type*} {u v : σ →₀ ℕ} {c : ℝ}
    (k : σ) (h : u k ≠ v k) : (monomial u c).coeff v = 0 := by
  classical
  rw [coeff_monomial, ite_eq_right_iff]
  exact fun heq ↦ absurd (congrArg (fun f : σ →₀ ℕ ↦ f k) heq) h

private lemma coeff_choiLamQuartic_single_four {i : Fin 4} (hi : i ≠ 0) :
    choiLamQuartic.coeff (Finsupp.single i 4) = 0 := by
  rw [choiLamQuartic_eq_monomials, coeff_sub_apply]
  simp only [coeff_add_apply]
  have h04 : (monomial (Finsupp.single (0 : Fin 4) 4) (1 : ℝ)).coeff (Finsupp.single i 4) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [Finsupp.single_eq_of_ne hi.symm])
  have h12 : (monomial (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 2) (1 : ℝ)).coeff
      (Finsupp.single i 4) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 1 (by
      by_cases hi1 : i = 1 <;> simp [hi1])
  have h23 : (monomial (Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2) (1 : ℝ)).coeff
      (Finsupp.single i 4) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 2 (by
      by_cases hi2 : i = 2 <;> simp [hi2])
  have h31 : (monomial (Finsupp.single (3 : Fin 4) 2 + Finsupp.single 1 2) (1 : ℝ)).coeff
      (Finsupp.single i 4) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 3 (by
      by_cases hi3 : i = 3 <;> simp [hi3])
  have h0123 : (monomial (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 +
      Finsupp.single 2 1 + Finsupp.single 3 1) (4 : ℝ)).coeff (Finsupp.single i 4) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [Finsupp.single_eq_of_ne hi.symm])
  rw [h04, h12, h23, h31, h0123]
  ring

private lemma coeff_choiLamQuartic_two_two {i : Fin 4} (hi : i ≠ 0) :
    choiLamQuartic.coeff (Finsupp.single 0 2 + Finsupp.single i 2) = 0 := by
  rw [choiLamQuartic_eq_monomials, coeff_sub_apply]
  simp only [coeff_add_apply]
  have h04 : (monomial (Finsupp.single (0 : Fin 4) 4) (1 : ℝ)).coeff
      (Finsupp.single 0 2 + Finsupp.single i 2) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [Finsupp.single_eq_of_ne hi.symm])
  have h12 : (monomial (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 2) (1 : ℝ)).coeff
      (Finsupp.single 0 2 + Finsupp.single i 2) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [Finsupp.single_eq_of_ne hi.symm])
  have h23 : (monomial (Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2) (1 : ℝ)).coeff
      (Finsupp.single 0 2 + Finsupp.single i 2) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [Finsupp.single_eq_of_ne hi.symm])
  have h31 : (monomial (Finsupp.single (3 : Fin 4) 2 + Finsupp.single 1 2) (1 : ℝ)).coeff
      (Finsupp.single 0 2 + Finsupp.single i 2) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [Finsupp.single_eq_of_ne hi.symm])
  have h0123 : (monomial (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 +
      Finsupp.single 2 1 + Finsupp.single 3 1) (4 : ℝ)).coeff
      (Finsupp.single 0 2 + Finsupp.single i 2) = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [Finsupp.single_eq_of_ne hi.symm])
  rw [h04, h12, h23, h31, h0123]
  ring

private lemma coeff_choiLamQuartic_one_one_one_one :
    choiLamQuartic.coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) =
      -4 := by
  rw [choiLamQuartic_eq_monomials, coeff_sub_apply]
  simp only [coeff_add_apply]
  let w : Fin 4 →₀ ℕ :=
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  have h04 : (monomial (Finsupp.single (0 : Fin 4) 4) (1 : ℝ)).coeff w = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [w])
  have h12 : (monomial (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 2) (1 : ℝ)).coeff w = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [w])
  have h23 : (monomial (Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2) (1 : ℝ)).coeff w = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [w])
  have h31 : (monomial (Finsupp.single (3 : Fin 4) 2 + Finsupp.single 1 2) (1 : ℝ)).coeff w = 0 :=
    coeff_monomial_eq_zero_of_apply_ne 0 (by simp [w])
  have h0123 : (monomial w (4 : ℝ)).coeff w = 4 := by simp
  change (monomial (Finsupp.single (0 : Fin 4) 4) (1 : ℝ)).coeff w +
      (monomial (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 2) (1 : ℝ)).coeff w +
      (monomial (Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2) (1 : ℝ)).coeff w +
      (monomial (Finsupp.single (3 : Fin 4) 2 + Finsupp.single 1 2) (1 : ℝ)).coeff w -
      (monomial w (4 : ℝ)).coeff w = -4
  rw [h04, h12, h23, h31, h0123]
  ring

private lemma coeff_sum_sq_eq {σ : Type*} [DecidableEq σ] {k : ℕ}
    (h : Fin k → MvPolynomial σ ℝ) (w : σ →₀ ℕ) :
    (∑ j : Fin k, h j ^ 2).coeff w =
      ∑ j : Fin k, ∑ uv ∈ Finset.antidiagonal w, (h j).coeff uv.fst * (h j).coeff uv.snd := by
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, coeff_mul]

private lemma fin_four_degree_eq (u : Fin 4 →₀ ℕ) :
    u.degree = u 0 + u 1 + u 2 + u 3 := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [smul_eq_mul, mul_one, Fin.sum_univ_four]

/-- **The Choi–Lam quaternary quartic is not a sum of squares**: `¬ IsSumSq choiLamQuartic`. -/
theorem not_isSumSq_choiLamQuartic : ¬ IsSumSq choiLamQuartic := by
  intro hsos
  have hsos_form : IsSOSForm 2 choiLamQuartic :=
    isSOSForm_iff_isHomogeneous_and_isSumSq.mpr ⟨isHomogeneous_choiLamQuartic, hsos⟩
  obtain ⟨k, h, hh_hom, hsum⟩ := isSOSForm_iff.mp hsos_form
  -- Step 1: `[X_i ^ 2] (h j) = 0` for `i ∈ {1, 2, 3}`.
  have hstep1 : ∀ (i : Fin 4), i ≠ 0 → ∀ j : Fin k, (h j).coeff (Finsupp.single i 2) = 0 := by
    intro i hi j
    have hcoeff0 : (∑ l : Fin k, h l ^ 2).coeff (Finsupp.single i 4) = 0 := by
      rw [← hsum, coeff_choiLamQuartic_single_four hi]
    rw [coeff_sum_sq_eq] at hcoeff0
    have hpair : ∀ l : Fin k,
        (∑ uv ∈ Finset.antidiagonal (Finsupp.single i 4),
          (h l).coeff uv.fst * (h l).coeff uv.snd) =
        ((h l).coeff (Finsupp.single i 2)) ^ 2 := by
      intro l
      have hmem : (Finsupp.single i 2, Finsupp.single i 2) ∈
          Finset.antidiagonal (Finsupp.single i 4) := by
        rw [Finset.mem_antidiagonal]
        ext r
        by_cases hr : r = i
        · subst hr; simp
        · simp [Finsupp.single_eq_of_ne hr]
      rw [Finset.sum_eq_single (Finsupp.single i 2, Finsupp.single i 2) _ (fun hm ↦ absurd hmem hm)]
      · ring
      · intro uv huv hne
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu : uv.fst.degree = 2
        · by_cases hv : uv.snd.degree = 2
          · exfalso
            have hu_eq : uv.fst = Finsupp.single i 2 := by
              have hzero : ∀ r : Fin 4, r ≠ i → uv.fst r = 0 := fun r hr ↦ by
                have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f r) huv
                simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hr] at hadd
                omega
              have hdeg : uv.fst i = 2 := by
                have hsum4 := fin_four_degree_eq uv.fst
                rw [hu] at hsum4
                fin_cases i <;> dsimp
                · exact absurd rfl hi
                · have h0 := hzero 0 (by decide); have h2 := hzero 2 (by decide)
                  have h3 := hzero 3 (by decide); omega
                · have h0 := hzero 0 (by decide); have h1 := hzero 1 (by decide)
                  have h3 := hzero 3 (by decide); omega
                · have h0 := hzero 0 (by decide); have h1 := hzero 1 (by decide)
                  have h2 := hzero 2 (by decide); omega
              ext r
              by_cases hr : r = i
              · subst hr; simp [hdeg]
              · simp [hzero r hr, Finsupp.single_eq_of_ne hr]
            have hv_eq : uv.snd = Finsupp.single i 2 := by
              have h1 := huv
              rw [hu_eq] at h1
              ext r
              have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f r) h1
              by_cases hr : r = i
              · subst hr; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hadd ⊢; omega
              · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hr, zero_add] at hadd ⊢
                exact hadd
            exact hne (Prod.ext hu_eq hv_eq)
          · rw [(hh_hom l).coeff_eq_zero hv, mul_zero]
        · rw [(hh_hom l).coeff_eq_zero hu, zero_mul]
    have hsum_sq : ∑ l : Fin k, ((h l).coeff (Finsupp.single i 2)) ^ 2 = 0 := by
      rw [← hcoeff0]
      exact Finset.sum_congr rfl fun l _ ↦ (hpair l).symm
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp
      hsum_sq j (Finset.mem_univ j))
  -- Step 2: `[X_0 * X_i] (h j) = 0` for `i ∈ {1, 2, 3}`.
  have hstep2 : ∀ (i : Fin 4), i ≠ 0 →
      ∀ j : Fin k, (h j).coeff (Finsupp.single 0 1 + Finsupp.single i 1) = 0 := by
    intro i hi j
    have hcoeff0 :
        (∑ l : Fin k, h l ^ 2).coeff (Finsupp.single 0 2 + Finsupp.single i 2) = 0 := by
      rw [← hsum, coeff_choiLamQuartic_two_two hi]
    rw [coeff_sum_sq_eq] at hcoeff0
    have hpair : ∀ l : Fin k,
        (∑ uv ∈ Finset.antidiagonal (Finsupp.single 0 2 + Finsupp.single i 2),
          (h l).coeff uv.fst * (h l).coeff uv.snd) =
        ((h l).coeff (Finsupp.single 0 1 + Finsupp.single i 1)) ^ 2 := by
      intro l
      let m := Finsupp.single (0 : Fin 4) 1 + Finsupp.single i 1
      have hmem : (m, m) ∈ Finset.antidiagonal (Finsupp.single 0 2 + Finsupp.single i 2) := by
        rw [Finset.mem_antidiagonal]
        ext r
        by_cases hr0 : r = 0
        · subst hr0; simp [m, Finsupp.single_eq_of_ne hi.symm]
        · by_cases hri : r = i
          · subst hri; simp [m, Finsupp.single_eq_of_ne hi]
          · simp [m, Finsupp.single_eq_of_ne hr0, Finsupp.single_eq_of_ne hri]
      rw [Finset.sum_eq_single (m, m) _ (fun hm ↦ absurd hmem hm)]
      · ring
      · intro uv huv hne
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu : uv.fst.degree = 2
        · by_cases hv : uv.snd.degree = 2
          · have hzero_u : ∀ r : Fin 4, r ≠ 0 → r ≠ i → uv.fst r = 0 := fun r hr0 hri ↦ by
              have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f r) huv
              simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hr0,
                Finsupp.single_eq_of_ne hri] at hadd
              omega
            have hsum_u : uv.fst 0 + uv.fst i = 2 := by
              have hsum4 := fin_four_degree_eq uv.fst
              rw [hu] at hsum4
              fin_cases i <;> dsimp
              · exact absurd rfl hi
              · have h2 := hzero_u 2 (by decide) (by decide)
                have h3 := hzero_u 3 (by decide) (by decide); omega
              · have h1 := hzero_u 1 (by decide) (by decide)
                have h3 := hzero_u 3 (by decide) (by decide); omega
              · have h1 := hzero_u 1 (by decide) (by decide)
                have h2 := hzero_u 2 (by decide) (by decide); omega
            have hu0_le : uv.fst 0 ≤ 2 := by
              have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) huv
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hi.symm] at hadd
              omega
            have hui_le : uv.fst i ≤ 2 := by
              have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) huv
              simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hi,
                Finsupp.single_eq_same] at hadd
              omega
            rcases Nat.lt_trichotomy (uv.fst 0) 1 with h0 | h1 | h2
            · have hu0 : uv.fst 0 = 0 := by omega
              have hui : uv.fst i = 2 := by omega
              have hu_eq : uv.fst = Finsupp.single i 2 := by
                ext r
                by_cases hr0 : r = 0
                · subst hr0; simp [hu0, Finsupp.single_eq_of_ne hi.symm]
                · by_cases hri : r = i
                  · subst hri; simp [hui]
                  · simp [hzero_u r hr0 hri, Finsupp.single_eq_of_ne hri]
              rw [hu_eq, hstep1 i hi l, zero_mul]
            · have hui : uv.fst i = 1 := by omega
              have hu_eq : uv.fst = m := by
                ext r
                by_cases hr0 : r = 0
                · subst hr0; simp [m, h1, Finsupp.single_eq_of_ne hi.symm]
                · by_cases hri : r = i
                  · subst hri; simp [m, hui, Finsupp.single_eq_of_ne hi]
                  · simp [m, hzero_u r hr0 hri, Finsupp.single_eq_of_ne hr0,
                      Finsupp.single_eq_of_ne hri]
              have hv_eq : uv.snd = m := by
                have hadd' := huv
                rw [hu_eq] at hadd'
                ext r
                have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f r) hadd'
                by_cases hr0 : r = 0
                · subst hr0
                  simp only [m, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne hi.symm] at hadd ⊢
                  omega
                · by_cases hri : r = i
                  · subst hri
                    simp only [m, Finsupp.add_apply, Finsupp.single_eq_of_ne hi,
                      Finsupp.single_eq_same] at hadd ⊢
                    omega
                  · simp only [m, Finsupp.add_apply, Finsupp.single_eq_of_ne hr0,
                      Finsupp.single_eq_of_ne hri, add_zero, zero_add] at hadd ⊢
                    exact hadd
              exact absurd (Prod.ext hu_eq hv_eq) hne
            · have hu0 : uv.fst 0 = 2 := by omega
              have hui : uv.fst i = 0 := by omega
              have hv_eq : uv.snd = Finsupp.single i 2 := by
                ext r
                have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f r) huv
                by_cases hr0 : r = 0
                · subst hr0
                  simp only [Finsupp.add_apply, hu0, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne hi.symm] at hadd ⊢
                  omega
                · by_cases hri : r = i
                  · subst hri
                    simp only [Finsupp.add_apply, hui, Finsupp.single_eq_of_ne hi,
                      Finsupp.single_eq_same] at hadd ⊢
                    omega
                  · simp only [Finsupp.add_apply, hzero_u r hr0 hri,
                      Finsupp.single_eq_of_ne hr0, Finsupp.single_eq_of_ne hri, zero_add] at hadd ⊢
                    exact hadd
              rw [hv_eq, hstep1 i hi l, mul_zero]
          · rw [(hh_hom l).coeff_eq_zero hv, mul_zero]
        · rw [(hh_hom l).coeff_eq_zero hu, zero_mul]
    have hsum_sq :
        ∑ l : Fin k, ((h l).coeff (Finsupp.single 0 1 + Finsupp.single i 1)) ^ 2 = 0 := by
      rw [← hcoeff0]
      exact Finset.sum_congr rfl fun l _ ↦ (hpair l).symm
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp
      hsum_sq j (Finset.mem_univ j))
  -- Step 3: Contradiction at `w = e_0 + e_1 + e_2 + e_3`.
  let w : Fin 4 →₀ ℕ :=
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  have hsingle_eq_of_sum_one : ∀ u : Fin 4 →₀ ℕ, u.degree = 2 →
      u 0 = 1 → (∀ r : Fin 4, u r ≤ 1) →
      ∃ i : Fin 4, i ≠ 0 ∧ u = Finsupp.single 0 1 + Finsupp.single i 1 := by
    intro u hdeg hu0 hle
    have hsum4 := fin_four_degree_eq u
    rw [hdeg] at hsum4
    have hu123 : u 1 + u 2 + u 3 = 1 := by omega
    have h1 := hle 1
    have h2 := hle 2
    have h3 := hle 3
    by_cases h11 : u 1 = 1
    · refine ⟨1, by decide, ?_⟩
      ext r; fin_cases r <;> simp [hu0, h11] <;> omega
    · by_cases h21 : u 2 = 1
      · refine ⟨2, by decide, ?_⟩
        ext r; fin_cases r <;> simp [hu0, h21] <;> omega
      · refine ⟨3, by decide, ?_⟩
        have h31 : u 3 = 1 := by omega
        ext r; fin_cases r <;> simp [hu0, h31] <;> omega
  have hcoeff_zero : (∑ l : Fin k, h l ^ 2).coeff w = 0 := by
    rw [coeff_sum_sq_eq]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : uv.fst.degree = 2
    · by_cases hv : uv.snd.degree = 2
      · have hw_le : ∀ r : Fin 4, uv.fst r + uv.snd r ≤ 1 := fun r ↦ by
          have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f r) huv
          rw [Finsupp.add_apply] at hadd
          rw [hadd]
          fin_cases r <;> simp [w]
        have hw0 : uv.fst 0 + uv.snd 0 = 1 := by
          have hadd := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) huv
          rw [Finsupp.add_apply] at hadd
          simpa [w] using hadd
        rcases Nat.eq_zero_or_pos (uv.fst 0) with hu0 | hu0_pos
        · have hv0 : uv.snd 0 = 1 := by omega
          obtain ⟨i, hi, hv_eq⟩ :=
            hsingle_eq_of_sum_one uv.snd hv hv0 (fun r ↦ by have := hw_le r; omega)
          rw [hv_eq, hstep2 i hi l, mul_zero]
        · have hu0_le := hw_le 0
          have hu0 : uv.fst 0 = 1 := by omega
          obtain ⟨i, hi, hu_eq⟩ :=
            hsingle_eq_of_sum_one uv.fst hu hu0 (fun r ↦ by have := hw_le r; omega)
          rw [hu_eq, hstep2 i hi l, zero_mul]
      · rw [(hh_hom l).coeff_eq_zero hv, mul_zero]
    · rw [(hh_hom l).coeff_eq_zero hu, zero_mul]
  have hneg4 : (-4 : ℝ) = 0 := by
    rw [← coeff_choiLamQuartic_one_one_one_one, hsum]
    exact hcoeff_zero
  norm_num at hneg4

/-- **The Choi–Lam quaternary quartic is not in the homogeneous SOS cone**:
`¬ IsSOSForm 2 choiLamQuartic`. -/
theorem not_isSOSForm_choiLamQuartic : ¬ IsSOSForm 2 choiLamQuartic :=
  fun h ↦ not_isSumSq_choiLamQuartic h.isSumSq

end Counterexamples

/-! ### The Positive Hilbert Cases -/

section PositiveCases

private lemma eq_zero_of_degree_eq_zero {σ : Type*} {u : σ →₀ ℕ} (h0 : u.degree = 0) :
    u = 0 := by
  classical
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] at h0
  simp only [smul_eq_mul, mul_one] at h0
  ext i
  by_contra hi
  have hmem : i ∈ u.support := Finsupp.mem_support_iff.mpr hi
  have hle : u i ≤ u.sum fun _ k ↦ k :=
    Finset.single_le_sum (f := fun j ↦ u j) (fun _ _ ↦ Nat.zero_le _) hmem
  have hpos : 0 < u i := Nat.pos_of_ne_zero hi
  omega

private lemma isSOSForm_zero_of_isPSDForm_zero_aux {σ : Type*} {f : MvPolynomial σ ℝ}
    (hf : IsPSDForm 0 f) : IsSOSForm 0 f := by
  classical
  have hcoeff : f = C (eval 0 f) := by
    ext u
    by_cases hu : u = 0
    · subst hu
      simp only [eval_zero, constantCoeff_eq, coeff_C, ↓reduceIte]
    · have hdeg : u.degree ≠ 0 := fun h0 ↦ hu (eq_zero_of_degree_eq_zero h0)
      rw [hf.isHomogeneous.coeff_eq_zero hdeg, coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hu)]
  have hc : 0 ≤ eval 0 f := hf.eval_nonneg 0
  refine isSOSForm_iff.mpr
    ⟨1, fun _ ↦ C (Real.sqrt (eval 0 f)), fun _ ↦ isHomogeneous_C _ _, ?_⟩
  rw [Fin.sum_univ_one, ← map_pow, Real.sq_sqrt hc, ← hcoeff]

private lemma isSOSForm_of_isPSDForm_fin {n m : ℕ}
    (hm : 2 * m = 0 ∨ n ≤ 2 ∨ 2 * m = 2 ∨ (n = 3 ∧ 2 * m = 4))
    {f : MvPolynomial (Fin n) ℝ} (hf : IsPSDForm (2 * m) f) : IsSOSForm m f := by
  by_cases hm0 : m = 0
  · subst hm0
    exact isSOSForm_zero_of_isPSDForm_zero_aux hf
  · rcases hm with hd0 | hn2 | hd2 | ⟨hn3, hd4⟩
    · exact absurd (by omega : m = 0) hm0
    · have hle : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hle with rfl | rfl | rfl
      · have hf0 : f = 0 := by
          ext u
          have hu : u = 0 := Subsingleton.elim u 0
          have hdeg : u.degree ≠ 2 * m := by rw [hu]; simp; omega
          simp [hf.isHomogeneous.coeff_eq_zero hdeg]
        rw [hf0]
        exact isSOSForm_zero m
      · let u0 : Fin 1 →₀ ℕ := Finsupp.single 0 (2 * m)
        have hf_eq : f = C (f.coeff u0) * X 0 ^ (2 * m) := by
          ext u
          by_cases hu : u = u0
          · subst hu
            simp only [u0, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
          · have hdeg : u.degree ≠ 2 * m := by
              intro hdeg
              apply hu
              refine Finsupp.ext fun i ↦ ?_
              fin_cases i
              have hdeg' : u.degree = 2 * m := hdeg
              rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
                Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg'
              simpa [u0] using hdeg'
            rw [hf.isHomogeneous.coeff_eq_zero hdeg, coeff_C_mul, coeff_X_pow,
              ite_eq_right_iff.mpr]
            · ring
            · intro h'
              exfalso
              apply hu
              exact h'.symm
        have hc : 0 ≤ f.coeff u0 := by
          have hev := hf.eval_nonneg (fun _ ↦ 1)
          rw [hf_eq] at hev
          simpa using hev
        have hpow_hom : (X 0 ^ m : MvPolynomial (Fin 1) ℝ).IsHomogeneous m := by
          simpa only [one_mul] using (isHomogeneous_X ℝ 0).pow m
        refine isSOSForm_iff.mpr ⟨1, fun _ ↦ C (Real.sqrt (f.coeff u0)) * X 0 ^ m,
          fun _ ↦ hpow_hom.C_mul _, ?_⟩
        rw [Fin.sum_univ_one, mul_pow, ← map_pow, Real.sq_sqrt hc, ← pow_mul, mul_comm m 2,
          ← hf_eq]
      · obtain ⟨G, H, hG, hH, hsum⟩ :=
          (MvPolynomial.isHomogeneous_two_mul_eval_nonneg_iff_exists_sq_add_sq
            hf.isHomogeneous).mp hf.eval_nonneg
        refine isSOSForm_iff.mpr ⟨2, ![G, H], fun j ↦ by fin_cases j <;> assumption, ?_⟩
        rw [Fin.sum_univ_two]
        exact hsum
    · have hm1 : m = 1 := by omega
      subst hm1
      exact isSOSForm_iff.mpr
        (exists_sum_sq_isHomogeneous_one_of_isHomogeneous_two hf.isHomogeneous hf.eval_nonneg)
    · subst hn3
      have hm2 : m = 2 := by omega
      subst hm2
      exact isSOSForm_iff_isHomogeneous_and_isSumSq.mpr
        ⟨hf.isHomogeneous, isSumSq_of_isHomogeneous_four_fin_three hf.isHomogeneous hf.eval_nonneg⟩

/-- **Positive cases of Hilbert's 1888 theorem**: if `σ` is a finite index set of cardinality
`n = Fintype.card σ` and `d = 2 * m` satisfies `d = 0`, `n ≤ 2`, `d = 2`, or `(n = 3 ∧ d = 4)`,
then every PSD form of degree `2 * m` belongs to `sosFormCone σ m` (and hence is a finite sum of
squares). -/
theorem isSOSForm_of_isPSDForm_hilbertCases {σ : Type*} [Fintype σ] {m : ℕ}
    (hm : 2 * m = 0 ∨ Fintype.card σ ≤ 2 ∨ 2 * m = 2 ∨ (Fintype.card σ = 3 ∧ 2 * m = 4))
    {f : MvPolynomial σ ℝ} (hf : IsPSDForm (2 * m) f) : IsSOSForm m f := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  exact (isSOSForm_rename_equiv_iff e).mpr
    (isSOSForm_of_isPSDForm_fin hm ((isPSDForm_rename_equiv_iff e).mp hf))

end PositiveCases

/-! ### Hilbert's 1888 Classification Theorem and Boundary Sharpness -/

section HilbertClassification

/-- **Necessity direction of Hilbert's 1888 theorem**: whenever `d ≥ 2` is even and
`¬ (Fintype.card σ ≤ 2 ∨ d = 2 ∨ (Fintype.card σ = 3 ∧ d = 4))`, there exists a PSD form
`f : MvPolynomial σ ℝ` of degree `d` that is not a finite sum of squares. -/
theorem exists_isPSDForm_not_isSumSq_of_not_hilbertCases {σ : Type*} [Fintype σ] {d : ℕ}
    (hd_even : Even d) (hd2 : 2 ≤ d)
    (hnot : ¬ (Fintype.card σ ≤ 2 ∨ d = 2 ∨ (Fintype.card σ = 3 ∧ d = 4))) :
    ∃ f : MvPolynomial σ ℝ, IsPSDForm d f ∧ ¬ IsSumSq f := by
  obtain ⟨m, hm_eq⟩ := even_iff_exists_two_mul.mp hd_even
  subst hm_eq
  have hn3 : 3 ≤ Fintype.card σ := by omega
  have hm2 : 2 ≤ m := by omega
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  suffices hfin : ∃ f : MvPolynomial (Fin (Fintype.card σ)) ℝ, IsPSDForm (2 * m) f ∧ ¬ IsSumSq f by
    obtain ⟨f, hf_psd, hf_nsos⟩ := hfin
    exact ⟨MvPolynomial.rename e f, (isPSDForm_rename_equiv_iff e).mp hf_psd,
      fun h ↦ hf_nsos ((isSumSq_rename_equiv_iff e).mpr h)⟩
  rcases Nat.lt_trichotomy m 3 with hm_lt3 | rfl | hm_gt3
  · have hm_val : m = 2 := by omega
    subst hm_val
    have hn4 : 4 ≤ Fintype.card σ := by omega
    let ι : Fin 4 → Fin (Fintype.card σ) := Fin.castLE hn4
    have hι : Function.Injective ι := Fin.castLE_injective hn4
    exact ⟨MvPolynomial.rename ι choiLamQuartic,
      isPSDForm_and_not_isSumSq_rename hι isPSDForm_choiLamQuartic not_isSumSq_choiLamQuartic⟩
  · let ι : Fin 3 → Fin (Fintype.card σ) := Fin.castLE hn3
    have hι : Function.Injective ι := Fin.castLE_injective hn3
    exact ⟨MvPolynomial.rename ι motzkinHom,
      isPSDForm_and_not_isSumSq_rename hι isPSDForm_motzkinHom not_isSumSq_motzkinHom⟩
  · have hk : 6 + 2 * (m - 3) = 2 * m := by omega
    let ι : Fin 3 → Fin (Fintype.card σ) := Fin.castLE hn3
    have hι : Function.Injective ι := Fin.castLE_injective hn3
    obtain ⟨hg_psd, hg_nsos⟩ :=
      isPSDForm_and_not_isSumSq_rename hι isPSDForm_motzkinHom not_isSumSq_motzkinHom
    let i0 : Fin (Fintype.card σ) := ⟨0, by omega⟩
    obtain ⟨hf_psd, hf_nsos⟩ :=
      isPSDForm_and_not_isSumSq_X_pow_two_mul i0 (m - 3) hg_psd hg_nsos
    rw [hk] at hf_psd
    exact ⟨X i0 ^ (2 * (m - 3)) * MvPolynomial.rename ι motzkinHom, hf_psd, hf_nsos⟩

/-- **Hilbert's 1888 Theorem (General Finite-Variable TFAE and Cone Equality)**: for any finite
index set `σ` and any `m ≥ 1` (so degree `d = 2 * m ≥ 2` is even), the following are equivalent:
1. every PSD form of degree `2 * m` is a finite sum of squares;
2. every PSD form of degree `2 * m` is a homogeneous sum of squares (`IsSOSForm m`);
3. the cones `psdFormCone σ (2 * m)` and `sosFormCone σ m` coincide;
4. `Fintype.card σ ≤ 2 ∨ 2 * m = 2 ∨ (Fintype.card σ = 3 ∧ 2 * m = 4)`. -/
theorem hilbert_1888_tfae {σ : Type*} [Fintype σ] {m : ℕ} (hm : 1 ≤ m) :
    [∀ f : MvPolynomial σ ℝ, IsPSDForm (2 * m) f → IsSumSq f,
     ∀ f : MvPolynomial σ ℝ, IsPSDForm (2 * m) f → IsSOSForm m f,
     psdFormCone σ (2 * m) = sosFormCone σ m,
     Fintype.card σ ≤ 2 ∨ 2 * m = 2 ∨ (Fintype.card σ = 3 ∧ 2 * m = 4)].TFAE := by
  tfae_have 1 → 2 := fun h f hf ↦
    isSOSForm_iff_isHomogeneous_and_isSumSq.mpr ⟨hf.isHomogeneous, h f hf⟩
  tfae_have 2 → 3 := by
    intro h
    ext f
    simp only [mem_psdFormCone_iff, mem_sosFormCone_iff]
    exact ⟨fun hf ↦ h f hf, fun hf ↦ IsSOSForm.isPSDForm hf⟩
  tfae_have 3 → 1 := by
    intro heq f hf
    have hf_sos : f ∈ sosFormCone σ m := heq ▸ (mem_psdFormCone_iff.mpr hf)
    exact IsSOSForm.isSumSq (mem_sosFormCone_iff.mp hf_sos)
  tfae_have 4 → 2 := fun h f hf ↦ isSOSForm_of_isPSDForm_hilbertCases (Or.inr h) hf
  tfae_have 1 → 4 := by
    intro h
    by_contra hnot
    obtain ⟨f, hf_psd, hf_nsos⟩ :=
      exists_isPSDForm_not_isSumSq_of_not_hilbertCases (even_two_mul m) (by omega) hnot
    exact hf_nsos (h f hf_psd)
  tfae_finish

/-- Cone-equality characterization of Hilbert's 1888 theorem for finite index sets `σ` and
half-degree `m ≥ 1`. -/
theorem psdFormCone_eq_sosFormCone_iff {σ : Type*} [Fintype σ] {m : ℕ} (hm : 1 ≤ m) :
    psdFormCone σ (2 * m) = sosFormCone σ m ↔
      Fintype.card σ ≤ 2 ∨ 2 * m = 2 ∨ (Fintype.card σ = 3 ∧ 2 * m = 4) :=
  (hilbert_1888_tfae hm).out 3 4

/-- Sum-of-squares characterization of Hilbert's 1888 theorem for finite index sets `σ` and
half-degree `m ≥ 1`. -/
theorem forall_isPSDForm_isSumSq_iff {σ : Type*} [Fintype σ] {m : ℕ} (hm : 1 ≤ m) :
    (∀ f : MvPolynomial σ ℝ, IsPSDForm (2 * m) f → IsSumSq f) ↔
      Fintype.card σ ≤ 2 ∨ 2 * m = 2 ∨ (Fintype.card σ = 3 ∧ 2 * m = 4) :=
  (hilbert_1888_tfae hm).out 1 4

/-- **Hilbert's 1888 Theorem in `n` Variables**: for `n ≥ 1` and even `d ≥ 2`, every globally
nonnegative homogeneous polynomial of degree `d` in `MvPolynomial (Fin n) ℝ` is a finite sum of
squares if and only if `n ≤ 2 ∨ d = 2 ∨ (n = 3 ∧ d = 4)`. -/
theorem hilbert_1888_fin {n d : ℕ} (hn : 1 ≤ n) (hd_even : Even d) (hd2 : 2 ≤ d) :
    (∀ f : MvPolynomial (Fin n) ℝ, IsPSDForm d f → IsSumSq f) ↔
      n ≤ 2 ∨ d = 2 ∨ (n = 3 ∧ d = 4) := by
  by_cases hn0 : n = 0
  · omega
  · obtain ⟨m, hm_eq⟩ := even_iff_exists_two_mul.mp hd_even
    subst hm_eq
    simpa only [Fintype.card_fin] using
      forall_isPSDForm_isSumSq_iff (σ := Fin n) (m := m) (by omega)

/-- Sharpness at degree `d = 0`: every PSD form of degree `0` belongs to `sosFormCone σ 0` and is
a finite sum of squares, regardless of the index set `σ`. -/
theorem isSOSForm_zero_of_isPSDForm_zero {σ : Type*} {f : MvPolynomial σ ℝ}
    (hf : IsPSDForm 0 f) : IsSOSForm 0 f :=
  isSOSForm_zero_of_isPSDForm_zero_aux hf

/-- Boundary witness at `d = 0` and `n = 3`: every PSD form of degree `0` in `3` variables is a
sum of squares even though `(3, 0)` lies outside `n ≤ 2 ∨ d = 2 ∨ (n = 3 ∧ d = 4)`. -/
theorem forall_isPSDForm_zero_fin_three_isSumSq :
    (∀ f : MvPolynomial (Fin 3) ℝ, IsPSDForm 0 f → IsSumSq f) ∧
      ¬ (3 ≤ 2 ∨ 0 = 2 ∨ (3 = 3 ∧ 0 = 4)) :=
  ⟨fun _ hf ↦ (isSOSForm_zero_of_isPSDForm_zero hf).isSumSq, by decide⟩

/-- Sharpness at odd degree `d`: `psdFormCone σ d = ⊥` (only `0` is PSD), so every PSD form of
odd degree is a finite sum of squares regardless of the index set `σ`. -/
theorem psdFormCone_eq_bot_of_odd {σ : Type*} {d : ℕ} (hd : Odd d) :
    psdFormCone σ d = ⊥ := by
  ext f
  simp only [mem_psdFormCone_iff, Submodule.mem_bot]
  exact ⟨fun hf ↦ hf.eq_zero_of_odd hd, fun hf ↦ hf ▸ isPSDForm_zero d⟩

/-- Boundary witness at odd degree `d = 3` and `n = 4`: every PSD form of degree `3` in `4`
variables is a sum of squares even though `(4, 3)` lies outside
`n ≤ 2 ∨ d = 2 ∨ (n = 3 ∧ d = 4)`. -/
theorem forall_isPSDForm_three_fin_four_isSumSq :
    (∀ f : MvPolynomial (Fin 4) ℝ, IsPSDForm 3 f → IsSumSq f) ∧
      ¬ (4 ≤ 2 ∨ 3 = 2 ∨ (4 = 3 ∧ 3 = 4)) := by
  refine ⟨fun f hf ↦ ?_, by decide⟩
  rw [hf.eq_zero_of_odd (by decide : Odd 3)]
  exact IsSumSq.zero

/-- **Affine (Inhomogeneous) Form of Hilbert's 1888 Theorem**: for a finite index set `σ` of
cardinality `r = Fintype.card σ` and even degree `d = 2 * m ≥ 2` (`m ≥ 1`), every polynomial
`p : MvPolynomial σ ℝ` with `p.totalDegree ≤ 2 * m` and `∀ x, 0 ≤ eval x p` is a finite sum of
squares if and only if `r ≤ 1 ∨ 2 * m = 2 ∨ (r = 2 ∧ 2 * m = 4)`. -/
theorem hilbert_1888_inhomogeneous {σ : Type*} [Fintype σ] {m : ℕ} (hm : 1 ≤ m) :
    (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * m → (∀ x : σ → ℝ, 0 ≤ eval x p) → IsSumSq p) ↔
      Fintype.card σ ≤ 1 ∨ 2 * m = 2 ∨ (Fintype.card σ = 2 ∧ 2 * m = 4) := by
  set r := Fintype.card σ
  let e : σ ≃ Fin r := Fintype.equivFin σ
  have hfin :
      (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * m →
          (∀ x : σ → ℝ, 0 ≤ eval x p) → IsSumSq p) ↔
        (∀ p : MvPolynomial (Fin r) ℝ, p.totalDegree ≤ 2 * m →
          (∀ x : Fin r → ℝ, 0 ≤ eval x p) → IsSumSq p) := by
    constructor
    · intro hσ p hp_deg hp_nn
      have hp_deg' : (MvPolynomial.rename e.symm p).totalDegree ≤ 2 * m :=
        (totalDegree_rename_le e.symm p).trans hp_deg
      have hp_nn' : ∀ x : σ → ℝ, 0 ≤ eval x (MvPolynomial.rename e.symm p) := fun x ↦ by
        rw [eval_rename]
        exact hp_nn (x ∘ e.symm)
      have hsos := hσ _ hp_deg' hp_nn'
      have heq : MvPolynomial.rename e (MvPolynomial.rename e.symm p) = p := by
        rw [rename_rename]
        simp
      rw [← heq]
      exact (isSumSq_rename_equiv_iff e).mp hsos
    · intro hr p hp_deg hp_nn
      have hp_deg' : (MvPolynomial.rename e p).totalDegree ≤ 2 * m :=
        (totalDegree_rename_le e p).trans hp_deg
      have hp_nn' : ∀ x : Fin r → ℝ, 0 ≤ eval x (MvPolynomial.rename e p) := fun x ↦ by
        rw [eval_rename]
        exact hp_nn (x ∘ e)
      exact (isSumSq_rename_equiv_iff e).mpr (hr _ hp_deg' hp_nn')
  have hhom :
      (∀ p : MvPolynomial (Fin r) ℝ, p.totalDegree ≤ 2 * m →
          (∀ x : Fin r → ℝ, 0 ≤ eval x p) → IsSumSq p) ↔
        (∀ f : MvPolynomial (Fin (r + 1)) ℝ, IsPSDForm (2 * m) f → IsSumSq f) := by
    constructor
    · intro haff f hf
      let p : MvPolynomial (Fin r) ℝ := TauCeti.dehomogenize (0 : Fin (r + 1)) f
      have hp_deg : p.totalDegree ≤ 2 * m :=
        (TauCeti.totalDegree_dehomogenize_le 0 f).trans hf.isHomogeneous.totalDegree_le
      have hp_nn : ∀ x : Fin r → ℝ, 0 ≤ eval x p := fun x ↦ by
        rw [TauCeti.eval_dehomogenize]
        exact hf.eval_nonneg (Fin.insertNth 0 1 x)
      obtain ⟨k, g, hg_deg, hp_sum⟩ :=
        isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (haff p hp_deg hp_nn) hp_deg
      choose h hh_hom hh_dehom using
        fun j : Fin k ↦ TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin (r + 1)) (hg_deg j)
      have hf_eq : f = ∑ j : Fin k, h j ^ 2 := by
        apply MvPolynomial.funext
        intro y
        have hev_ne : ∀ t : ℝ, t ≠ 0 →
            eval (Fin.cons t (Fin.tail y)) f =
              eval (Fin.cons t (Fin.tail y)) (∑ j : Fin k, h j ^ 2) := fun t ht ↦ by
          have hsc : Fin.cons t (Fin.tail y) = t • Fin.cons 1 (t⁻¹ • Fin.tail y) := by
            ext i
            refine Fin.cases (by simp) (fun j ↦ ?_) i
            simp [mul_inv_cancel_left₀ ht]
          have hins : Fin.cons 1 (t⁻¹ • Fin.tail y) =
              Fin.insertNth (α := fun _ ↦ ℝ) 0 1 (t⁻¹ • Fin.tail y) := by
            ext i
            refine Fin.cases (by simp) (fun j ↦ by simp) i
          rw [hsc, hf.isHomogeneous.eval_smul]
          have hsum_hom : (∑ j : Fin k, h j ^ 2).IsHomogeneous (2 * m) :=
            IsHomogeneous.sum Finset.univ (fun j ↦ h j ^ 2) (2 * m) fun j _ ↦ by
              rw [sq, show (2 * m : ℕ) = m + m by omega]
              exact (hh_hom j).mul (hh_hom j)
          rw [hsum_hom.eval_smul, hins, ← TauCeti.eval_dehomogenize (0 : Fin (r + 1)) f,
            show TauCeti.dehomogenize (0 : Fin (r + 1)) f = p from rfl, hp_sum, map_sum]
          congr 1
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_pow, map_pow, ← hh_dehom j, TauCeti.eval_dehomogenize]
        have hy_eq : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
        rw [← hy_eq]
        by_cases hy0 : y 0 = 0
        · rw [hy0]
          let φ : ℝ → ℝ := fun t ↦
            eval (Fin.cons t (Fin.tail y)) f - eval (Fin.cons t (Fin.tail y)) (∑ j : Fin k, h j ^ 2)
          have hcont : Continuous φ := by
            have hcons : Continuous fun t : ℝ ↦ Fin.cons t (Fin.tail y) :=
              continuous_pi fun i ↦ Fin.cases continuous_id (fun j ↦ continuous_const) i
            exact ((MvPolynomial.continuous_eval f).comp hcons).sub
              ((MvPolynomial.continuous_eval _).comp hcons)
          have ht0 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ))
              Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have hlim :
              Filter.Tendsto (fun n : ℕ ↦ φ (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (φ 0)) :=
            hcont.continuousAt.tendsto.comp ht0
          have hzero : (fun n : ℕ ↦ φ (1 / ((n : ℝ) + 1))) = 0 := by
            ext n
            simp only [Pi.zero_apply, one_div, φ]
            exact sub_eq_zero.mpr (hev_ne _ (inv_ne_zero (by positivity)))
          rw [hzero] at hlim
          have hφ0 : φ 0 = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
          exact sub_eq_zero.mp hφ0
        · exact hev_ne (y 0) hy0
      rw [hf_eq]
      exact isSumSq_of_fin_sum_sq h
    · intro hhom p hp_deg hp_nn
      obtain ⟨f, hf_hom, hf_dehom⟩ :=
        TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin (r + 1)) hp_deg
      have hf_nn : ∀ y : Fin (r + 1) → ℝ, 0 ≤ eval y f := fun y ↦ by
        have hev_ne : ∀ t : ℝ, t ≠ 0 → 0 ≤ eval (Fin.cons t (Fin.tail y)) f := fun t ht ↦ by
          have hsc : Fin.cons t (Fin.tail y) = t • Fin.cons 1 (t⁻¹ • Fin.tail y) := by
            ext i
            refine Fin.cases (by simp) (fun j ↦ ?_) i
            simp [mul_inv_cancel_left₀ ht]
          have hins : Fin.cons 1 (t⁻¹ • Fin.tail y) =
              Fin.insertNth (α := fun _ ↦ ℝ) 0 1 (t⁻¹ • Fin.tail y) := by
            ext i
            refine Fin.cases (by simp) (fun j ↦ by simp) i
          rw [hsc, hf_hom.eval_smul, hins, ← TauCeti.eval_dehomogenize, hf_dehom]
          exact mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) (hp_nn _)
        have hy_eq : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
        rw [← hy_eq]
        by_cases hy0 : y 0 = 0
        · rw [hy0]
          have hcons : Continuous fun t : ℝ ↦ Fin.cons t (Fin.tail y) :=
            continuous_pi fun i ↦ Fin.cases continuous_id (fun j ↦ continuous_const) i
          have hcont : Continuous fun t : ℝ ↦ eval (Fin.cons t (Fin.tail y)) f :=
            (MvPolynomial.continuous_eval f).comp hcons
          have ht0 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ))
              Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          exact ge_of_tendsto (hcont.continuousAt.tendsto.comp ht0)
            (Filter.Eventually.of_forall fun n ↦
              hev_ne _ (div_ne_zero one_ne_zero (by positivity)))
        · exact hev_ne (y 0) hy0
      have hsos : IsSumSq f := hhom f (isPSDForm_iff.mpr ⟨hf_hom, hf_nn⟩)
      rw [← hf_dehom]
      exact isSumSq_map (TauCeti.dehomogenize (0 : Fin (r + 1))).toRingHom hsos
  rw [hfin, hhom, forall_isPSDForm_isSumSq_iff (σ := Fin (r + 1)) hm, Fintype.card_fin]
  omega

example : ∀ f : MvPolynomial (Fin 2) ℝ, IsPSDForm 6 f → IsSumSq f :=
  (hilbert_1888_fin (n := 2) (d := 6) (by decide) ⟨3, rfl⟩ (by decide)).mpr (Or.inl (by decide))

example : psdFormCone (Fin 3) 4 = sosFormCone (Fin 3) 2 :=
  (psdFormCone_eq_sosFormCone_iff (σ := Fin 3) (m := 2) (by decide)).mpr
    (Or.inr (Or.inr (by decide)))

example : ¬ ∀ f : MvPolynomial (Fin 3) ℝ, IsPSDForm 6 f → IsSumSq f := by
  rw [hilbert_1888_fin (n := 3) (d := 6) (by decide) ⟨3, rfl⟩ (by decide)]
  decide

end HilbertClassification

end PaperLib.AlgebraicGeometry.Real
