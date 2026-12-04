/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Monge–Ampère Comparison Principle, `C⁰`/`C¹` Bounds, and Interior `C²` Reduction

This module provides (under standard Lean axioms) analytic foundations for classical convex
solutions
of
`mongeAmpereDet u = g` on bounded uniformly convex domains `Ω ⊆ ℝⁿ` (`n ≥ 1`):

1. **Section 1**: Positive-definite matrix inequalities (`det` strict increase under identity
   shift, AM–GM lower bound for `tr(A⁻¹)`, nonnegativity of `tr(A⁻¹ B A⁻¹ B)`), and first/second
   directional derivatives of `log (mongeAmpereDet u)` establishing concavity of `log det D²u`.
2. **Section 2**: Classical Monge–Ampère comparison principles (strict and non-strict, without
   requiring convexity of the upper barrier) and Dirichlet uniqueness.
3. **Section 3**: Lower/upper defining-function barriers, global `C⁰` and `C¹` a priori estimates,
   and the interior `C²` maximum principle reducing global `D²u` bounds to boundary `D²u` bounds.
-/

public section

open PaperLib.PDE (det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_isSymm
  mongeAmpereHessian_mongeAmpereBowl mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder RealInnerProductSpace

/-! ## Section 1: Matrix Inequalities and `log det D²u` Calculus -/

section MatrixAndLogDet

/-- Adding a positive scalar multiple of the identity to a positive semidefinite `n × n` matrix
(`n ≥ 1`) strictly increases its determinant. -/
theorem det_lt_det_add_smul_one {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    A.det < (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  have hB : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc.le
  have hmink := @Matrix.PosSemidef.det_rpow_add_det_rpow_le (Fin n) _ _ ⟨⟨0, hn⟩⟩ A _ hA hB
  have hcard : Fintype.card (Fin n) ≠ 0 := by rw [Fintype.card_fin]; exact hn.ne'
  have hdetB : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (Fintype.card (Fin n) : ℝ)⁻¹ = c := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Real.pow_rpow_inv_natCast hc.le hcard]
  rw [hdetB] at hmink
  have hlt : A.det ^ (Fintype.card (Fin n) : ℝ)⁻¹ <
      (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (Fintype.card (Fin n) : ℝ)⁻¹ := by
    linarith
  have hpow := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hA.det_nonneg _) hcard
  rw [Real.rpow_inv_natCast_pow hA.det_nonneg hcard,
    Real.rpow_inv_natCast_pow (hA.add hB).det_nonneg hcard] at hpow
  exact hpow

/-- AM–GM lower bound on the trace of the inverse of a positive-definite `n × n` matrix (`n ≥ 1`):
`n * (det A)^(-1/n) ≤ tr(A⁻¹)`. -/
theorem card_mul_det_rpow_le_trace_inv {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    (n : ℝ) * A.det ^ (-((n : ℝ)⁻¹)) ≤ A⁻¹.trace := by
  have hdet : 0 < A.det := hA.det_pos
  have hinv_psd : A⁻¹.PosSemidef := hA.inv.posSemidef
  have hamgm := hinv_psd.det_le_trace_div_card_pow
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin] at hamgm
  have htr_nn : 0 ≤ A⁻¹.trace := by
    simpa [hinv_psd.isHermitian.trace_eq_sum_eigenvalues] using
      Finset.sum_nonneg fun i _ ↦ hinv_psd.eigenvalues_nonneg i
  have hrpow := Real.rpow_le_rpow (inv_nonneg.2 hdet.le) hamgm (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [Real.pow_rpow_inv_natCast (div_nonneg htr_nn (Nat.cast_nonneg n)) hn.ne',
    Real.inv_rpow hdet.le, ← Real.rpow_neg hdet.le] at hrpow
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmul := (le_div_iff₀ hn_pos).1 hrpow
  linarith

/-- For positive-definite `A` and symmetric `B`, `0 ≤ tr(A⁻¹ * B * A⁻¹ * B)`. -/
theorem trace_inv_mul_symm_sq_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) :
    0 ≤ (A⁻¹ * B * A⁻¹ * B).trace := by
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A⁻¹
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A⁻¹)
  have hS_symm : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_psd.isHermitian
  have hSS : S * S = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  let M : Matrix (Fin n) (Fin n) ℝ := S * B * S
  have hM_symm : Mᵀ = M := by
    simp only [M, Matrix.transpose_mul, hS_symm, hB.eq, Matrix.mul_assoc]
  have htr : (A⁻¹ * B * A⁻¹ * B).trace = (Mᵀ * M).trace := by
    rw [hM_symm, ← hSS]
    calc ((S * S) * B * (S * S) * B).trace
        = (S * (S * B * S * S * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * B * S * S * B) * S).trace := Matrix.trace_mul_comm S _
      _ = (M * M).trace := by simp only [M, Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Jacobi's formula along a 1D curve of matrices:
`d/dt (det (A t)) = trace ((A t₀).adjugate * A' t₀)`. -/
theorem hasDerivAt_det_curve {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    HasDerivAt (fun t ↦ (A t).det) ((A t₀).adjugate * A').trace t₀ := by
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun t ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A t i (σ i))
        ((Equiv.Perm.sign σ : ℝ) *
          ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, A t₀ i (σ i)) * A' k (σ k)) t₀ := fun σ ↦ by
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t ↦ A t i (σ i)) (f' := fun i ↦ A' i (σ i)) (x := t₀)
      (fun i _ ↦ hA i (σ i))
    simpa only [smul_eq_mul] using hprod.const_mul (Equiv.Perm.sign σ : ℝ)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦ hterm σ
  have hfun : (fun t ↦ ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A t i (σ i)) = fun t ↦ (A t).det := by
    ext t
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [← Matrix.sum_det_updateRow_eq_trace_adjugate_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.updateRow_apply]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]

/-- Entrywise derivative of the inverse of a 1D curve of invertible matrices:
`d/dt (A t)⁻¹ = -(A t₀)⁻¹ * A' * (A t₀)⁻¹`. -/
theorem hasDerivAt_matrix_inv_entry {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hA_det : (A t₀).det ≠ 0)
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    ∀ i j, HasDerivAt (fun t ↦ (A t)⁻¹ i j) ((-(A t₀)⁻¹ * A' * (A t₀)⁻¹) i j) t₀ := by
  have hdet_deriv := hasDerivAt_det_curve hA
  have hdet_ev : ∀ᶠ t in 𝓝 t₀, (A t).det ≠ 0 :=
    hdet_deriv.continuousAt.eventually_ne hA_det
  have hinv_diff : ∀ i j, DifferentiableAt ℝ (fun t ↦ (A t)⁻¹ i j) t₀ := fun i j ↦ by
    have hadj : DifferentiableAt ℝ (fun t ↦ (A t).adjugate i j) t₀ := by
      have heq : (fun t ↦ (A t).adjugate i j) =
          fun t ↦ ((A t).updateRow j (Pi.single i (1 : ℝ))).det :=
        funext fun t ↦ Matrix.adjugate_apply (A t) i j
      rw [heq]
      refine (hasDerivAt_det_curve (A' := fun r c ↦ if r = j then 0 else A' r c)
        fun r c ↦ ?_).differentiableAt
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self, ↓reduceIte]; exact hasDerivAt_const t₀ _
      · simp only [Matrix.updateRow_ne hr, ite_eq_right hr]; exact hA r c
    have hfun : (fun t ↦ (A t)⁻¹ i j) = fun t ↦ (A t).det⁻¹ * (A t).adjugate i j := by
      ext t; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hfun]
    exact (hdet_deriv.differentiableAt.inv hA_det).mul hadj
  let B' : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ deriv (fun t ↦ (A t)⁻¹ i j) t₀
  have hB' : ∀ i j, HasDerivAt (fun t ↦ (A t)⁻¹ i j) (B' i j) t₀ := fun i j ↦
    (hinv_diff i j).hasDerivAt
  have hprod_zero : A' * (A t₀)⁻¹ + A t₀ * B' = 0 := by
    ext i k
    have hev : (fun t ↦ ∑ j : Fin n, A t i j * (A t)⁻¹ j k) =ᶠ[𝓝 t₀]
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
      filter_upwards [hdet_ev] with t ht
      have h1 := Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.2 ht)
      exact congrFun (congrFun h1 i) k
    have hsum : HasDerivAt (fun t ↦ ∑ j : Fin n, A t i j * (A t)⁻¹ j k)
        (∑ j : Fin n, (A' i j * (A t₀)⁻¹ j k + A t₀ i j * B' j k)) t₀ :=
      HasDerivAt.fun_sum fun j _ ↦ (hA i j).mul (hB' j k)
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i k) 0 t₀ :=
      hasDerivAt_const t₀ _
    have hzero : ∑ j : Fin n, (A' i j * (A t₀)⁻¹ j k + A t₀ i j * B' j k) = 0 :=
      (hsum.congr_of_eventuallyEq hev.symm).unique hconst
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hzero
  have hB'_eq : B' = -(A t₀)⁻¹ * A' * (A t₀)⁻¹ := by
    have hleft := congrArg (fun M ↦ (A t₀)⁻¹ * M) hprod_zero
    rw [mul_add, ← Matrix.mul_assoc (A t₀)⁻¹ (A t₀) B',
      Matrix.nonsing_inv_mul (A t₀) (isUnit_iff_ne_zero.2 hA_det), one_mul, mul_zero] at hleft
    calc B' = -((A t₀)⁻¹ * (A' * (A t₀)⁻¹)) := eq_neg_of_add_eq_zero_right hleft
      _ = -(A t₀)⁻¹ * A' * (A t₀)⁻¹ := by simp [Matrix.mul_assoc]
  intro i j
  rw [← hB'_eq]
  exact hB' i j

/-- Symmetry of the third Fréchet derivative along arbitrary directions on an open set. -/
private lemma sndFDeriv_directional_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v w z : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y v)) x w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w z := by
  have hu1 : ContDiffOn ℝ 2 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hu2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hD1_ev : fderiv ℝ (fun y ↦ fderiv ℝ u y v) =ᶠ[𝓝 x]
      fun y ↦ ev.comp (fderiv ℝ (fderiv ℝ u) y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) y :=
      ((hu1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    exact (ev.hasFDerivAt.comp y hd).fderiv
  let compEv : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ℝ ev
  have hD2 : HasFDerivAt (fun y ↦ ev.comp (fderiv ℝ (fderiv ℝ u) y))
      (compEv.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) x :=
    compEv.hasFDerivAt.comp x
      ((hu2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hD2_eq : fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y v)) x w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x w z v := by
    rw [hD1_ev.fderiv_eq (𝕜 := ℝ), hD2.fderiv]
    simp [compEv, ev]
  rw [hD2_eq]
  have hsym1 : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x w z v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x w v z := by
    have hD2_x := ((hu2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    let e1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ z)
    let e2 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ z).comp (ContinuousLinearMap.apply ℝ _ v)
    have hev : (e1 ∘ fderiv ℝ (fderiv ℝ u)) =ᶠ[𝓝 x] (e2 ∘ fderiv ℝ (fderiv ℝ u)) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact ((hu.contDiffAt (hΩ.mem_nhds hy)).isSymmSndFDerivAt (by norm_num)).eq z v
    have hfeq := hev.fderiv_eq (𝕜 := ℝ)
    rw [(e1.hasFDerivAt.comp x hD2_x).fderiv, (e2.hasFDerivAt.comp x hD2_x).fderiv] at hfeq
    exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T w) hfeq
  have hsym2 : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x w v z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w z := by
    have hsym := (hu1.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
    exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T z) (hsym.eq w v)
  exact hsym1.trans hsym2

/-- **First directional derivative of `log det D²u = log g`**:
at any interior point `x ∈ Ω` of a `C³` convex solution of `mongeAmpereDet u = g > 0`,
`∑_{i,j} (D²u)⁻¹_{ij} ∂_{ij}(∂_v u)(x) = ∂_v (log g)(x)`. -/
theorem mongeAmpere_first_deriv_log_det {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 3 u Ω) (hg_cd : ContDiffOn ℝ 1 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n,
      (mongeAmpereHessian u x)⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y v)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ Real.log (g y)) x v := by
  have hu2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
    (hu_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)).fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hA_deriv : ∀ i j : Fin n,
      HasDerivAt (fun t ↦ mongeAmpereHessian u (γ t) i j)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) 0 := fun i j ↦ by
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
    have hD2_x := ((hu2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := (ev.hasFDerivAt.comp x hD2_x).comp_hasDerivAt_of_eq 0 hγ hγ0.symm
    simpa [ev, mongeAmpereHessian_apply, Function.comp_def] using hcomp
  have hdet_curve := hasDerivAt_det_curve
    (A' := Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hA_deriv
  have hdet_pos : 0 < (mongeAmpereHessian u x).det := by
    rw [det_mongeAmpereHessian, hdet x hx]; exact hg_pos x hx
  have hlog_lhs : HasDerivAt (fun t ↦ Real.log (mongeAmpereHessian u (γ t)).det)
      (((mongeAmpereHessian u x)⁻¹ *
        Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trace) 0 := by
    have h1 := (Real.hasDerivAt_log (by simpa [hγ0] using hdet_pos.ne')).comp 0 hdet_curve
    have hinv : (mongeAmpereHessian u x).det⁻¹ • (mongeAmpereHessian u x).adjugate =
        (mongeAmpereHessian u x)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine h1.congr_deriv ?_
    rw [hγ0, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hinv]
  have hlog_rhs : HasDerivAt (fun t ↦ Real.log (g (γ t)))
      (fderiv ℝ (fun y ↦ Real.log (g y)) x v) 0 := by
    have hg_x := ((hg_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hlog_x : HasFDerivAt (fun y ↦ Real.log (g y))
        ((g x)⁻¹ • fderiv ℝ g x) x := by
      have h := (Real.hasDerivAt_log (hg_pos x hx).ne').hasFDerivAt.comp x hg_x
      exact h.congr_fderiv (by ext w; simp [mul_comm])
    have hc := hlog_x.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
    rw [← hlog_x.fderiv] at hc
    exact hc
  have hev : (fun t ↦ Real.log (mongeAmpereHessian u (γ t)).det) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ Real.log (g (γ t)) := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Ω :=
      hγ.continuousAt.eventually (by simpa [hγ0] using hΩ.mem_nhds hx)
    filter_upwards [hmem] with t ht
    rw [det_mongeAmpereHessian, hdet (γ t) ht]
  have heq := (hlog_lhs.congr_of_eventuallyEq hev.symm).unique hlog_rhs
  rw [← heq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sndFDeriv_directional_eq hΩ hu_cd hx v
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
  have hsym_e : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hcd2 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y v) x := by
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      exact ev.contDiff.contDiffAt.comp x
        ((hu_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)).contDiffAt (hΩ.mem_nhds hx))
    rw [← sndFDeriv_directional_eq hΩ hu_cd hx v (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1),
      (hcd2.isSymmSndFDerivAt (by norm_num)).eq (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1),
      sndFDeriv_directional_eq hΩ hu_cd hx v (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)]
  rw [hsym_e]

/-- **Concavity of `log det D²u` along directional second derivatives**:
for a `C⁴` convex solution of `mongeAmpereDet u = g > 0` on open `Ω` (`g ∈ C²(Ω)`),
`∂_{vv}(log g)(x) ≤ ∑_{i,j} (D²u)⁻¹_{ij} ∂_{ij}(∂_{vv} u)(x)`. -/
theorem mongeAmpere_second_deriv_log_det_ge {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 4 u Ω) (hg_cd : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v ≤
      ∑ i : Fin n, ∑ j : Fin n,
        (mongeAmpereHessian u x)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v v)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hu3 : ContDiffOn ℝ 3 u Ω := hu_cd.of_le (by norm_num)
  have hu_d1 : ContDiffOn ℝ 3 (fderiv ℝ u) Ω := hu_cd.fderiv_of_isOpen (m := 3) hΩ (by norm_num)
  have hu_d2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu_d1.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hu_d3 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) Ω :=
    hu_d2.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hlog_cd : ContDiffOn ℝ 2 (fun y ↦ Real.log (g y)) Ω := fun y hy ↦
    ((Real.contDiffAt_log.2 (hg_pos y hy).ne').comp y
      (hg_cd.contDiffAt (hΩ.mem_nhds hy))).contDiffWithinAt
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ mongeAmpereHessian u (γ t)
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t i j ↦
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y v)) (γ t)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hA_deriv : ∀ i j : Fin n, HasDerivAt (fun t ↦ A t i j) (B 0 i j) 0 := fun i j ↦ by
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
    have hD2_x := ((hu_d2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := (ev.hasFDerivAt.comp x hD2_x).comp_hasDerivAt_of_eq 0 hγ hγ0.symm
    have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = B 0 i j := by
      simp only [B, hγ0]
      exact (sndFDeriv_directional_eq hΩ hu3 hx v (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)).symm
    simpa [A, ev, mongeAmpereHessian_apply, Function.comp_def, heq] using hcomp
  have hA0_posDef : (A 0).PosDef := by
    have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv (hu_cd.of_le (by norm_num)) hx
    have hdet_ne : (mongeAmpereHessian u x).det ≠ 0 := by
      rw [det_mongeAmpereHessian, hdet x hx]; exact (hg_pos x hx).ne'
    simpa [A, hγ0] using hpsd.posDef_iff_det_ne_zero.2 hdet_ne
  have hAinv_deriv := hasDerivAt_matrix_inv_entry hA0_posDef.det_pos.ne' hA_deriv
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v v)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hB_deriv : ∀ i j : Fin n, HasDerivAt (fun t ↦ B t i j) (C i j) 0 := fun i j ↦ by
    let ev_vv : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ v)
    have hvv_cd : ContDiffOn ℝ 2 (fun y ↦ fderiv ℝ (fderiv ℝ u) y v v) Ω :=
      ev_vv.contDiff.contDiffOn.comp hu_d2 (mapsTo_univ _ _)
    have hv_cd : ContDiffOn ℝ 3 (fun y ↦ fderiv ℝ u y v) Ω :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffOn.comp hu_d1 (mapsTo_univ _ _)
    have hev_v : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z v) y v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ u) y v v := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      let ev_v : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have h1 := (ev_v.hasFDerivAt.comp y
        ((hu_d1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      have h2 := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T v) h1
      simpa [ev_v, Function.comp_def] using h2
    have hD2_eq_ij : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y v))) x v
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = C i j := by
      have h1 := sndFDeriv_directional_eq hΩ hv_cd hx v (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)
      rw [← h1, hev_v.fderiv.fderiv_eq (𝕜 := ℝ)]
    have hB_cd1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y v))) Ω :=
      (hv_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)).fderiv_of_isOpen (m := 1) hΩ (by norm_num)
    let ev_ij : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
    have hD_B := ((hB_cd1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hc := (ev_ij.hasFDerivAt.comp x hD_B).comp_hasDerivAt_of_eq 0 hγ hγ0.symm
    simpa [B, ev_ij, Function.comp_def, hD2_eq_ij] using hc
  have hlhs_deriv : HasDerivAt (fun t ↦ ∑ i : Fin n, ∑ j : Fin n, (A t)⁻¹ i j * B t i j)
      (∑ i : Fin n, ∑ j : Fin n,
        ((-(A 0)⁻¹ * B 0 * (A 0)⁻¹) i j * B 0 i j + (A 0)⁻¹ i j * C i j)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hAinv_deriv i j).mul (hB_deriv i j)
  have hrhs_deriv : HasDerivAt (fun t ↦ fderiv ℝ (fun y ↦ Real.log (g y)) (γ t) v)
      (fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v) 0 := by
    have hlog1 : ContDiffOn ℝ 1 (fderiv ℝ (fun y ↦ Real.log (g y))) Ω :=
      hlog_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
    let ev_v : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hd := ((hlog1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [ev_v, Function.comp_def] using (ev_v.hasFDerivAt.comp x hd).comp_hasDerivAt_of_eq 0 hγ
      hγ0.symm
  have hev : (fun t ↦ ∑ i : Fin n, ∑ j : Fin n, (A t)⁻¹ i j * B t i j) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ fderiv ℝ (fun y ↦ Real.log (g y)) (γ t) v := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Ω :=
      hγ.continuousAt.eventually (by simpa [hγ0] using hΩ.mem_nhds hx)
    filter_upwards [hmem] with t ht
    exact mongeAmpere_first_deriv_log_det hΩ hu3 (hg_cd.of_le (by norm_num))
      hg_pos hdet ht v
  have heq := (hlhs_deriv.congr_of_eventuallyEq hev.symm).unique hrhs_deriv
  have hB0_symm : (B 0).IsSymm := by
    have hv_cd : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y v) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp x
        ((hu_d1.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hx))
    ext i j
    simp only [B, hγ0]
    exact (hv_cd.isSymmSndFDerivAt (by norm_num)).eq (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)
  have hneg_tr : ∑ i : Fin n, ∑ j : Fin n, (-(A 0)⁻¹ * B 0 * (A 0)⁻¹) i j * B 0 i j =
      -((A 0)⁻¹ * B 0 * (A 0)⁻¹ * B 0).trace := by
    have hsum : ∑ i : Fin n, ∑ j : Fin n, ((A 0)⁻¹ * B 0 * (A 0)⁻¹) i j * B 0 i j =
        ((A 0)⁻¹ * B 0 * (A 0)⁻¹ * B 0).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show B 0 j i = B 0 i j from congrFun (congrFun hB0_symm.eq i) j]
    rw [← hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have htr_nn : 0 ≤ ((A 0)⁻¹ * B 0 * (A 0)⁻¹ * B 0).trace :=
    trace_inv_mul_symm_sq_nonneg hA0_posDef hB0_symm
  have hsplit : ∑ i : Fin n, ∑ j : Fin n,
      ((-(A 0)⁻¹ * B 0 * (A 0)⁻¹) i j * B 0 i j + (A 0)⁻¹ i j * C i j) =
      -((A 0)⁻¹ * B 0 * (A 0)⁻¹ * B 0).trace +
        ∑ i : Fin n, ∑ j : Fin n, (A 0)⁻¹ i j * C i j := by
    simp only [Finset.sum_add_distrib, hneg_tr]
  rw [hsplit] at heq
  have hA0_eq : A 0 = mongeAmpereHessian u x := by simp [A, hγ0]
  rw [← hA0_eq]
  linarith

end MatrixAndLogDet

/-! ## Section 2: Classical Monge–Ampère Comparison Principle and Uniqueness -/

section Comparison

/-- **Strict classical Monge–Ampère comparison principle**: if `u` is convex on bounded open `Ω`,
`u, w` are continuous on `closure Ω` and `C²` on `Ω`, `u ≤ w` on `frontier Ω`, and
`mongeAmpereDet w < mongeAmpereDet u` on `Ω` (with NO convexity required on `w`), then `u ≤ w`
on `closure Ω`. -/
theorem mongeAmpere_comparison_strict {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hw_cont : ContinuousOn w (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hu_conv : ConvexOn ℝ Ω u)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ w x)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet w x < mongeAmpereDet u x) :
    ∀ x ∈ closure Ω, u x ≤ w x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hne : (closure Ω).Nonempty := ⟨x, hx⟩
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
    hΩ_bdd.isCompact_closure.exists_isMaxOn hne (hu_cont.sub hw_cont)
  have hx₀_pos : 0 < u x₀ - w x₀ := lt_of_lt_of_le (sub_pos.2 hlt) (hx₀_max hx)
  have hx₀_not_fr : x₀ ∉ frontier Ω := fun hfr ↦ by linarith [hbdry x₀ hfr]
  have hx₀_mem : x₀ ∈ Ω := by
    have hcl : closure Ω = Ω ∪ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq, union_sdiff_cancel subset_closure]
    rw [hcl] at hx₀_cl
    exact hx₀_cl.resolve_right hx₀_not_fr
  have hlocmax : IsLocalMax (fun y ↦ u y - w y) x₀ := by
    filter_upwards [hΩ_open.mem_nhds hx₀_mem] with y hy
    exact hx₀_max (subset_closure hy)
  have hdiff_cd : ContDiffAt ℝ 2 (fun y ↦ u y - w y) x₀ :=
    (hu_cd.contDiffAt (hΩ_open.mem_nhds hx₀_mem)).sub
      (hw_cd.contDiffAt (hΩ_open.mem_nhds hx₀_mem))
  have hdiff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (fun y ↦ u y - w y) y := by
    filter_upwards [hΩ_open.mem_nhds hx₀_mem] with y hy
    exact ((hu_cd.contDiffAt (hΩ_open.mem_nhds hy)).sub
      (hw_cd.contDiffAt (hΩ_open.mem_nhds hy))).differentiableAt two_ne_zero
  have hneg_psd := posSemidef_neg_fderiv_fderiv hdiff_cd
    (fderiv_fderiv_self_nonpos_of_isLocalMax hdiff_ev hlocmax)
  have hsub_hess : mongeAmpereHessian w x₀ - mongeAmpereHessian u x₀ =
      Matrix.of fun i j ↦ -fderiv ℝ (fderiv ℝ fun y ↦ u y - w y) x₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext i j
    have hu_d1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
    have hw_d1 : ContDiffOn ℝ 1 (fderiv ℝ w) Ω := hw_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
    have hD1_ev : fderiv ℝ (fun y ↦ u y - w y) =ᶠ[𝓝 x₀] fun y ↦ fderiv ℝ u y - fderiv ℝ w y := by
      filter_upwards [hΩ_open.mem_nhds hx₀_mem] with y hy
      exact fderiv_fun_sub
        ((hu_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero)
        ((hw_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero)
    have hD2_eq : fderiv ℝ (fderiv ℝ fun y ↦ u y - w y) x₀ =
        fderiv ℝ (fderiv ℝ u) x₀ - fderiv ℝ (fderiv ℝ w) x₀ := by
      rw [hD1_ev.fderiv_eq (𝕜 := ℝ)]
      exact fderiv_fun_sub
        ((hu_d1.contDiffAt (hΩ_open.mem_nhds hx₀_mem)).differentiableAt one_ne_zero)
        ((hw_d1.contDiffAt (hΩ_open.mem_nhds hx₀_mem)).differentiableAt one_ne_zero)
    simp only [Matrix.sub_apply, Matrix.of_apply, mongeAmpereHessian_apply, hD2_eq,
      _root_.sub_apply]
    ring
  have hu_psd : (mongeAmpereHessian u x₀).PosSemidef :=
    mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv hu_cd hx₀_mem
  have hle_mat : mongeAmpereHessian u x₀ ≤ mongeAmpereHessian w x₀ := by
    rw [Matrix.le_iff, hsub_hess]; exact hneg_psd
  have hdet_le := hu_psd.det_le_det hle_mat
  rw [det_mongeAmpereHessian, det_mongeAmpereHessian] at hdet_le
  exact (hdet x₀ hx₀_mem).not_ge hdet_le

/-- **Non-strict classical Monge–Ampère comparison principle**: if `u` is convex on bounded open
`Ω ⊆ ℝⁿ` (`n ≥ 1`), `u, w` are continuous on `closure Ω` and `C²` on `Ω`, `u ≤ w` on `frontier Ω`,
and `mongeAmpereDet w ≤ mongeAmpereDet u` on `Ω`, then `u ≤ w` on `closure Ω`. -/
theorem mongeAmpere_comparison {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hw_cont : ContinuousOn w (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hu_conv : ConvexOn ℝ Ω u)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ w x)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet w x ≤ mongeAmpereDet u x) :
    ∀ x ∈ closure Ω, u x ≤ w x := by
  obtain ⟨R, hR_sub⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hcl_sub : closure Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R' :=
    closure_minimal (hR_sub.trans (closedBall_subset_closedBall (le_max_left R 1)))
      isClosed_closedBall
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (R' ^ 2)
  have hδ : 0 < δ := div_pos hε (pow_pos hR'_pos 2)
  let bowl : EuclideanSpace ℝ (Fin n) → ℝ :=
    mongeAmpereBowl δ (0 : EuclideanSpace ℝ (Fin n)) R'
  let uδ : EuclideanSpace ℝ (Fin n) → ℝ := u + bowl
  have hbowl_cd : ContDiff ℝ ⊤ bowl := by
    dsimp only [bowl]
    rw [mongeAmpereBowl_eq_mongeAmpereParaboloid]
    exact contDiff_mongeAmpereParaboloid δ (0 : EuclideanSpace ℝ (Fin n)) 0 _
  have hbowl_conv : ConvexOn ℝ Ω bowl := by
    dsimp only [bowl]
    rw [mongeAmpereBowl_eq_mongeAmpereParaboloid]
    exact (convexOn_mongeAmpereParaboloid hδ.le (0 : EuclideanSpace ℝ (Fin n)) 0 _).subset
      (subset_univ _) hu_conv.1
  have hbowl_nonpos : ∀ y ∈ closure Ω, bowl y ≤ 0 := fun y hy ↦ by
    have hny : ‖y‖ ≤ R' := by simpa [mem_closedBall, dist_zero_right] using hcl_sub hy
    dsimp only [bowl]
    rw [mongeAmpereBowl_apply, sub_zero]
    have hsq : ‖y‖ ^ 2 ≤ R' ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith
  have hle : ∀ y ∈ closure Ω, uδ y ≤ w y :=
    mongeAmpere_comparison_strict hΩ_open hΩ_bdd
      (hu_cont.add hbowl_cd.continuous.continuousOn) hw_cont
      (hu_cd.add (hbowl_cd.of_le le_top).contDiffOn) hw_cd
      (hu_conv.add hbowl_conv)
      (fun z hz ↦ by
        change u z + bowl z ≤ w z
        linarith [hbdry z hz, hbowl_nonpos z (frontier_subset_closure hz)])
      (fun y hy ↦ by
        have hH_add : mongeAmpereHessian uδ y =
            mongeAmpereHessian u y + δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j
          have hD1_ev : fderiv ℝ uδ =ᶠ[𝓝 y] fun z ↦ fderiv ℝ u z + fderiv ℝ bowl z := by
            filter_upwards [hΩ_open.mem_nhds hy] with z hz
            exact fderiv_fun_add
              ((hu_cd.contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt two_ne_zero)
              (hbowl_cd.contDiffAt.differentiableAt (by simp))
          have hD2_eq : fderiv ℝ (fderiv ℝ uδ) y =
              fderiv ℝ (fderiv ℝ u) y + fderiv ℝ (fderiv ℝ bowl) y := by
            rw [hD1_ev.fderiv_eq (𝕜 := ℝ)]
            exact fderiv_fun_add
              (((hu_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
                (hΩ_open.mem_nhds hy)).differentiableAt one_ne_zero)
              ((hbowl_cd.fderiv_right (m := 1) (by simp)).contDiffAt.differentiableAt one_ne_zero)
          have hbH := congrFun (congrFun
            (mongeAmpereHessian_mongeAmpereBowl δ (0 : EuclideanSpace ℝ (Fin n)) R' y) i) j
          simp only [mongeAmpereHessian_apply, hD2_eq, _root_.add_apply, Matrix.add_apply]
          rw [← mongeAmpereHessian_apply bowl, hbH]
        rw [← det_mongeAmpereHessian uδ y, hH_add]
        have hu_psd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv hu_cd hy
        have hstrict := det_lt_det_add_smul_one hn hu_psd hδ
        rw [det_mongeAmpereHessian] at hstrict
        exact lt_of_le_of_lt (hdet y hy) hstrict)
  have hbowl_lower : -ε ≤ bowl x := by
    dsimp only [bowl]
    rw [mongeAmpereBowl_apply, sub_zero]
    have hδR : δ * R' ^ 2 = ε := div_mul_cancel₀ ε (pow_pos hR'_pos 2).ne'
    nlinarith [sq_nonneg ‖x‖]
  have hlex : u x + bowl x ≤ w x := hle x hx
  linarith

/-- **Classical uniqueness for the Monge–Ampère Dirichlet problem**: two convex
`C²(Ω) ∩ C(closure Ω)` functions with the same Hessian determinant on bounded open `Ω ⊆ ℝⁿ`
(`n ≥ 1`) and the same boundary values on `frontier Ω` coincide on `closure Ω`. -/
theorem mongeAmpere_dirichlet_unique {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hv_conv : ConvexOn ℝ Ω v)
    (hbdry : ∀ x ∈ frontier Ω, u x = v x)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = mongeAmpereDet v x) :
    ∀ x ∈ closure Ω, u x = v x := fun x hx ↦
  le_antisymm
    (mongeAmpere_comparison hn hΩ_open hΩ_bdd hu_cont hv_cont hu_cd hv_cd hu_conv
      (fun z hz ↦ (hbdry z hz).le) (fun y hy ↦ (hdet y hy).ge) x hx)
    (mongeAmpere_comparison hn hΩ_open hΩ_bdd hv_cont hu_cont hv_cd hu_cd hv_conv
      (fun z hz ↦ (hbdry z hz).ge) (fun y hy ↦ (hdet y hy).le) x hx)

end Comparison

/-! ## Section 3: Defining-Function Barriers, `C⁰`/`C¹` Bounds, and Interior `C²` Reduction -/

section BarriersAndBounds

/-- A `C²` function on an open convex set `Ω` with nonnegative second directional derivatives
everywhere on `Ω` is convex on `Ω`. -/
theorem convexOn_of_fderiv_fderiv_nonneg {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ContDiffOn ℝ 2 f Ω)
    (hf_nn : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) :
    ConvexOn ℝ Ω f := by
  refine ⟨hΩ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  by_cases hb1 : b = 1
  · subst hb1
    have ha0 : a = 0 := by linarith
    subst ha0
    simp
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hb_lt : b < 1 := lt_of_le_of_ne (by linarith) hb1
  let v : EuclideanSpace ℝ (Fin n) := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  let g : ℝ → ℝ := fun t ↦ f (γ t)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ f (γ t) v
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
    have heq : γ t = (1 - t) • x + t • y := by
      simp only [γ, v, sub_smul, smul_sub, one_smul]
      abel
    rw [heq]
    exact hΩ_conv hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦
    ((hf_cd.contDiffAt (hΩ_open.mem_nhds (hγ_mem t ht))).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := hf_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g' (fderiv ℝ (fderiv ℝ f) (γ t) v v) t := fun t ht ↦ by
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hD2 := ((hf1.contDiffAt (hΩ_open.mem_nhds (hγ_mem t ht))).differentiableAt
      one_ne_zero).hasFDerivAt
    simpa [g', ev, Function.comp_def] using (ev.hasFDerivAt.comp (γ t) hD2).comp_hasDerivAt t
      (hγ_deriv t)
  have hg'_mono : MonotoneOn g' (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg'_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hf_nn (γ t) (hγ_mem t (interior_subset ht)) v)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hb_pos
    (fun t ht ↦ (hg_deriv t ⟨ht.1, ht.2.trans hb_lt.le⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le.trans hb_lt.le⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' hb_lt
    (fun t ht ↦ (hg_deriv t ⟨hb_pos.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t ⟨hb_pos.le.trans ht.1.le, ht.2.le⟩)
  have hle : g' c₁ ≤ g' c₂ :=
    hg'_mono ⟨hc₁.1.le, hc₁.2.le.trans hb_lt.le⟩ ⟨hb_pos.le.trans hc₂.1.le, hc₂.2.le⟩
      (hc₁.2.trans hc₂.1).le
  rw [hslope₁, hslope₂, sub_zero] at hle
  have h1b : 0 < 1 - b := sub_pos.2 hb_lt
  have hcross : (g b - g 0) * (1 - b) ≤ (g 1 - g b) * b := by
    rwa [div_le_div_iff₀ hb_pos h1b] at hle
  have hgb : g b ≤ (1 - b) * g 0 + b * g 1 := by linarith
  have hγb : a • x + b • y = γ b := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    simp only [γ, v, sub_smul, smul_sub, one_smul]
    abel
  have hg0 : g 0 = f x := by simp [g, γ]
  have hg1 : g 1 = f y := by simp [g, γ, v]
  rw [hγb, show a = 1 - b by linarith]
  simpa only [hg0, hg1, smul_eq_mul] using hgb

/-- **Defining-function lower and upper barriers**: for a convex `C²(Ω) ∩ C(closure Ω)` solution
of `mongeAmpereDet u ≤ C_g` with boundary values `φ` on a uniformly convex domain with defining
function `ρ`, explicit multiples `φ + A * ρ` and `φ - B * ρ` trap `u` on `closure Ω`. -/
theorem mongeAmpere_defining_barriers {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hcl : closure Ω ⊆ W)
    {ρ φ u : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ M_φ C_g : ℝ}
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hc_ρ : 0 < c_ρ)
    (hρ_fr : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_hess : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient ρ) x v, v⟫_ℝ)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hM_φ : 0 ≤ M_φ)
    (hφ_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |fderiv ℝ (fderiv ℝ φ) x v v| ≤ M_φ * ‖v‖ ^ 2)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hbdry : ∀ x ∈ frontier Ω, u x = φ x)
    (hCg : 0 ≤ C_g) (hdet_le : ∀ x ∈ Ω, mongeAmpereDet u x ≤ C_g) :
    let A : ℝ := (M_φ + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ
    let B : ℝ := (M_φ + 1) / c_ρ
    ∀ x ∈ closure Ω, φ x + A * ρ x ≤ u x ∧ u x ≤ φ x - B * ρ x := by
  intro A B
  have hρ_cd_Ω : ContDiffOn ℝ 2 ρ Ω := hρ_cd.mono (subset_closure.trans hcl)
  have hρ_cont : ContinuousOn ρ (closure Ω) := hρ_cd.continuousOn.mono hcl
  have hρ_D2 : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      c_ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) x v v := fun x hx v ↦ by
    have h := hρ_hess x (hcl (subset_closure hx)) v
    rwa [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at h
  have hA_nn : 0 ≤ A := div_nonneg (by positivity) hc_ρ.le
  have hB_nn : 0 ≤ B := div_nonneg (by positivity) hc_ρ.le
  -- Lower barrier `w_low = φ + A • ρ`.
  let w_low : EuclideanSpace ℝ (Fin n) → ℝ := φ + A • ρ
  have hw_low_cd : ContDiffOn ℝ 2 w_low Ω := hφ_cd.add (hρ_cd_Ω.const_smul A)
  have hw_low_cont : ContinuousOn w_low (closure Ω) := hφ_cont.add (hρ_cont.const_smul A)
  have hw_low_D2 : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      (C_g ^ (n : ℝ)⁻¹ + 1) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ w_low) x v v := fun x hx v ↦ by
    have hadd : fderiv ℝ (fderiv ℝ w_low) x v v =
        fderiv ℝ (fderiv ℝ φ) x v v + A * fderiv ℝ (fderiv ℝ ρ) x v v := by
      have h1 : fderiv ℝ w_low =ᶠ[𝓝 x] fderiv ℝ φ + A • fderiv ℝ ρ := by
        filter_upwards [hΩ_open.mem_nhds hx] with y hy
        have hφ_d := (hφ_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero
        have hρ_d := (hρ_cd_Ω.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero
        rw [show w_low = φ + A • ρ from rfl, fderiv_add hφ_d (hρ_d.const_smul A),
          fderiv_const_smul_field]
        rfl
      have hφ1 := ((hφ_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
        (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero
      have hρ1 := ((hρ_cd_Ω.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
        (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero
      rw [h1.fderiv_eq, fderiv_add hφ1 (hρ1.const_smul A), fderiv_const_smul_field]
      simp [smul_eq_mul]
    rw [hadd]
    have hφ_lb := (abs_le.1 (hφ_hess x hx v)).1
    have hρ_lb := mul_le_mul_of_nonneg_left (hρ_D2 x hx v) hA_nn
    have hAc : A * c_ρ = M_φ + C_g ^ (n : ℝ)⁻¹ + 1 := div_mul_cancel₀ _ hc_ρ.ne'
    nlinarith
  have hw_low_conv : ConvexOn ℝ Ω w_low :=
    convexOn_of_fderiv_fderiv_nonneg hΩ_open hΩ_conv hw_low_cd fun x hx v ↦
      le_trans (by positivity) (hw_low_D2 x hx v)
  have hlow_le : ∀ x ∈ closure Ω, w_low x ≤ u x :=
    mongeAmpere_comparison_strict hΩ_open hΩ_bdd hw_low_cont hu_cont hw_low_cd hu_cd hw_low_conv
      (fun x hx ↦ by
        change φ x + A * ρ x ≤ u x
        rw [hbdry x hx, hρ_fr x hx, mul_zero, add_zero])
      (fun x hx ↦ by
        let c : ℝ := C_g ^ (n : ℝ)⁻¹ + 1
        have hc_pos : 0 < c := by positivity
        have hmat_le : c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ mongeAmpereHessian w_low x := by
          rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun v ↦ ?_⟩
          · have hsym := mongeAmpereHessian_isSymm (hw_low_cd.contDiffAt (hΩ_open.mem_nhds hx))
            simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hsym.eq]
          · let wv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
            have h1 : star v ⬝ᵥ ((mongeAmpereHessian w_low x -
                c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) =
                fderiv ℝ (fderiv ℝ w_low) x wv wv - c * ‖wv‖ ^ 2 := by
              rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, Matrix.smul_mulVec,
                Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
                dotProduct_mongeAmpereHessian_mulVec w_low x wv wv]
              congr 2
              rw [EuclideanSpace.norm_sq_eq]
              simp [dotProduct, wv, sq]
            rw [h1]
            linarith [hw_low_D2 x hx wv]
        have hdet_ge := (Matrix.PosSemidef.one.smul hc_pos.le).det_le_det hmat_le
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, det_mongeAmpereHessian]
          at hdet_ge
        have hpow_lt : C_g < c ^ n := by
          have hlt : C_g ^ (n : ℝ)⁻¹ < c := lt_add_one _
          have hpow := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hCg _) hn.ne'
          rwa [Real.rpow_inv_natCast_pow hCg hn.ne'] at hpow
        exact lt_of_le_of_lt (hdet_le x hx) (lt_of_lt_of_le hpow_lt hdet_ge))
  -- Upper barrier `w_high = φ - B • ρ`.
  let w_high : EuclideanSpace ℝ (Fin n) → ℝ := φ - B • ρ
  have hw_high_cd : ContDiffOn ℝ 2 w_high Ω := hφ_cd.sub (hρ_cd_Ω.const_smul B)
  have hw_high_cont : ContinuousOn w_high (closure Ω) := hφ_cont.sub (hρ_cont.const_smul B)
  have hle_high : ∀ x ∈ closure Ω, u x ≤ w_high x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
      hΩ_bdd.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ (hu_cont.sub hw_high_cont)
    have hx₀_pos : 0 < u x₀ - w_high x₀ := lt_of_lt_of_le (sub_pos.2 hlt) (hx₀_max hx)
    have hx₀_not_fr : x₀ ∉ frontier Ω := fun hfr ↦ by
      have h0 : w_high x₀ = φ x₀ := by
        change φ x₀ - B * ρ x₀ = φ x₀
        rw [hρ_fr x₀ hfr, mul_zero, sub_zero]
      linarith [hbdry x₀ hfr]
    have hx₀_mem : x₀ ∈ Ω := by
      have hcl_eq : closure Ω = Ω ∪ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq, union_sdiff_cancel subset_closure]
      rw [hcl_eq] at hx₀_cl
      exact hx₀_cl.resolve_right hx₀_not_fr
    have hlocmax : IsLocalMax (fun y ↦ u y - w_high y) x₀ := by
      filter_upwards [hΩ_open.mem_nhds hx₀_mem] with y hy
      exact hx₀_max (subset_closure hy)
    have hdiff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (fun y ↦ u y - w_high y) y := by
      filter_upwards [hΩ_open.mem_nhds hx₀_mem] with y hy
      exact ((hu_cd.contDiffAt (hΩ_open.mem_nhds hy)).sub
        (hw_high_cd.contDiffAt (hΩ_open.mem_nhds hy))).differentiableAt two_ne_zero
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hnonpos := fderiv_fderiv_self_nonpos_of_isLocalMax hdiff_ev hlocmax e₀
    have hu_nn : 0 ≤ fderiv ℝ (fderiv ℝ u) x₀ e₀ e₀ := by
      have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv hu_cd hx₀_mem
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 (WithLp.ofLp e₀)
      simpa [star_trivial, dotProduct_mongeAmpereHessian_mulVec] using hq
    have hdecomp : fderiv ℝ (fderiv ℝ fun y ↦ u y - w_high y) x₀ e₀ e₀ =
        fderiv ℝ (fderiv ℝ u) x₀ e₀ e₀ - fderiv ℝ (fderiv ℝ φ) x₀ e₀ e₀ +
          B * fderiv ℝ (fderiv ℝ ρ) x₀ e₀ e₀ := by
      have h1 : fderiv ℝ (fun y ↦ u y - w_high y) =ᶠ[𝓝 x₀]
          (fderiv ℝ u - fderiv ℝ φ) + B • fderiv ℝ ρ := by
        filter_upwards [hΩ_open.mem_nhds hx₀_mem] with y hy
        have hu_d := (hu_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero
        have hφ_d := (hφ_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero
        have hρ_d := (hρ_cd_Ω.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero
        have hfn : (fun z ↦ u z - w_high z) = (u - φ) + B • ρ := by
          ext z; simp [w_high]; ring
        rw [hfn, fderiv_add (hu_d.sub hφ_d) (hρ_d.const_smul B), fderiv_sub hu_d hφ_d,
          fderiv_const_smul_field]
        rfl
      have hu1 := ((hu_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
        (hΩ_open.mem_nhds hx₀_mem)).differentiableAt one_ne_zero
      have hφ1 := ((hφ_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
        (hΩ_open.mem_nhds hx₀_mem)).differentiableAt one_ne_zero
      have hρ1 := ((hρ_cd_Ω.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
        (hΩ_open.mem_nhds hx₀_mem)).differentiableAt one_ne_zero
      rw [h1.fderiv_eq, fderiv_add (hu1.sub hφ1) (hρ1.const_smul B), fderiv_sub hu1 hφ1,
        fderiv_const_smul_field]
      simp [smul_eq_mul]
    have hφ_ub := (abs_le.1 (hφ_hess x₀ hx₀_mem e₀)).2
    have hρ_lb := mul_le_mul_of_nonneg_left (hρ_D2 x₀ hx₀_mem e₀) hB_nn
    have hBc : B * c_ρ = M_φ + 1 := div_mul_cancel₀ _ hc_ρ.ne'
    rw [he₀_norm, one_pow, mul_one] at hφ_ub hρ_lb
    linarith
  exact fun x hx ↦ ⟨hlow_le x hx, hle_high x hx⟩

/-- **Global `C⁰` a priori bound** from defining-function barriers. -/
theorem mongeAmpere_c0_bound {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hcl : closure Ω ⊆ W)
    {ρ φ u : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ M_ρ0 M_φ0 M_φ2 C_g : ℝ}
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hc_ρ : 0 < c_ρ)
    (hρ_fr : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_bound : ∀ x ∈ closure Ω, |ρ x| ≤ M_ρ0)
    (hρ_hess : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient ρ) x v, v⟫_ℝ)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hφ_bound : ∀ x ∈ closure Ω, |φ x| ≤ M_φ0)
    (hM_φ2 : 0 ≤ M_φ2)
    (hφ_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |fderiv ℝ (fderiv ℝ φ) x v v| ≤ M_φ2 * ‖v‖ ^ 2)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hbdry : ∀ x ∈ frontier Ω, u x = φ x)
    (hCg : 0 ≤ C_g) (hdet_le : ∀ x ∈ Ω, mongeAmpereDet u x ≤ C_g) :
    ∀ x ∈ closure Ω,
      |u x| ≤ M_φ0 + ((M_φ2 + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * M_ρ0 := by
  have hbar := mongeAmpere_defining_barriers hn hΩ_open hΩ_bdd hΩ_conv hcl hρ_cd hc_ρ hρ_fr
    hρ_hess hφ_cont hφ_cd hM_φ2 hφ_hess hu_cont hu_cd hu_conv hbdry hCg hdet_le
  set A : ℝ := (M_φ2 + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ
  set B : ℝ := (M_φ2 + 1) / c_ρ
  have hBA : B ≤ A :=
    div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hCg (n : ℝ)⁻¹]) hc_ρ.le
  have hB_nn : 0 ≤ B := div_nonneg (by positivity) hc_ρ.le
  have hA_nn : 0 ≤ A := hB_nn.trans hBA
  intro x hx
  obtain ⟨hlo, hhi⟩ := hbar x hx
  have hφx := abs_le.1 (hφ_bound x hx)
  have hρx := abs_le.1 (hρ_bound x hx)
  have hMρ_nn : 0 ≤ M_ρ0 := (abs_nonneg (ρ x)).trans (hρ_bound x hx)
  rw [abs_le]
  constructor
  · have h1 : -(A * M_ρ0) ≤ A * ρ x := by nlinarith
    linarith
  · have h1 : -(B * ρ x) ≤ A * M_ρ0 := by nlinarith
    linarith

/-- **Global `C¹` gradient bound from any `C¹` lower barrier**: if `u` is convex on bounded open
convex `Ω`, continuous on `closure Ω`, `C¹` on `Ω`, and bounded below by a barrier `w` agreeing
with `u` on `frontier Ω` and satisfying `‖Dw‖ ≤ L` on `Ω`, then `‖Du‖ ≤ L` everywhere on `Ω`. -/
theorem mongeAmpere_c1_bound_of_lower_barrier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 1 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hw_cont : ContinuousOn w (closure Ω)) (hw_cd : ContDiffOn ℝ 1 w Ω)
    (hL : 0 ≤ L) (hw_grad : ∀ x ∈ Ω, ‖fderiv ℝ w x‖ ≤ L)
    (hw_le : ∀ x ∈ closure Ω, w x ≤ u x) (hw_fr : ∀ x ∈ frontier Ω, u x = w x) :
    ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ L := by
  intro x hx
  have hdir : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 → fderiv ℝ u x e ≤ L := fun e he ↦ by
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • e ∈ Ω}
    have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hx⟩
    have hS_bdd : BddAbove S := by
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall x
      refine ⟨R, fun t ht ↦ ?_⟩
      have hdist : dist (x + t • e) x ≤ R := mem_closedBall.1 (hR ht.2)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, he,
        mul_one] at hdist
      exact hdist
    let s : ℝ := sSup S
    have hs_pos : 0 < s := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ_open x hx
      have hmem : r / 2 ∈ S := by
        refine ⟨by linarith, hball ?_⟩
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), he, mul_one]
        linarith
      exact lt_of_lt_of_le (half_pos hr) (le_csSup hS_bdd hmem)
    have hray_Ω : ∀ t ∈ Ico (0 : ℝ) s, x + t • e ∈ Ω := fun t ht ↦ by
      obtain ⟨t', ht'S, htt'⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ ht.2
      have ht'_pos : 0 < t' := lt_of_le_of_lt ht.1 htt'
      have heq : x + t • e = (1 - t / t') • x + (t / t') • (x + t' • e) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ t ht'_pos.ne', sub_smul, one_smul]
        abel
      rw [heq]
      exact hΩ_conv hx ht'S.2 (sub_nonneg.2 ((div_le_one ht'_pos).2 htt'.le))
        (div_nonneg ht.1 ht'_pos.le) (by ring)
    have hray_cl : ∀ t ∈ Icc (0 : ℝ) s, x + t • e ∈ closure Ω := fun t ht ↦ by
      by_cases hts : t < s
      · exact subset_closure (hray_Ω t ⟨ht.1, hts⟩)
      · have hteq : t = s := le_antisymm ht.2 (not_lt.1 hts)
        rw [hteq]
        have htend : Tendsto (fun k : ℕ ↦ x + (s * (1 - 1 / ((k : ℝ) + 2))) • e) atTop
            (𝓝 (x + s • e)) := by
          have hseq : Tendsto (fun k : ℕ ↦ s * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 s) := by
            have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
              have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)
              refine h.congr fun k ↦ ?_
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
              ring
            have h1 : Tendsto (fun k : ℕ ↦ s * (1 - (1 : ℝ) / ((k : ℝ) + 2))) atTop
                (𝓝 (s * (1 - 0))) :=
              tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
            simpa using h1
          exact tendsto_const_nhds.add (hseq.smul_const e)
        refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ hray_Ω _ ⟨?_, ?_⟩)
        · have hk : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact mul_nonneg hs_pos.le (sub_nonneg.2 hk)
        · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          nlinarith
    have hy_fr : x + s • e ∈ frontier Ω := by
      refine ⟨hray_cl s ⟨hs_pos.le, le_rfl⟩, ?_⟩
      rw [hΩ_open.interior_eq]
      intro hy_mem
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ_open (x + s • e) hy_mem
      have hmem : s + δ / 2 ∈ S := by
        refine ⟨by linarith, hball ?_⟩
        have hsub : x + (s + δ / 2) • e - (x + s • e) = (δ / 2) • e := by
          rw [add_smul]; abel
        rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), he, mul_one]
        linarith
      linarith [le_csSup hS_bdd hmem]
    have hslope_le : ∀ t ∈ Ioo (0 : ℝ) s, fderiv ℝ u x e ≤ (u (x + t • e) - u x) / t :=
      fun t ht ↦ by
        let g : ℝ → ℝ := fun r ↦ u (x + r • e)
        have hg0 : HasDerivAt g (fderiv ℝ u x e) 0 := by
          have hγ : HasDerivAt (fun r : ℝ ↦ x + r • e) e 0 := by
            simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
          have hdu := ((hu_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt
            one_ne_zero).hasFDerivAt
          simpa [g, Function.comp_def] using hdu.comp_hasDerivAt_of_eq 0 hγ (by simp)
        have htend : Tendsto (fun r : ℝ ↦ (g r - g 0) / r) (𝓝[>] 0) (𝓝 (fderiv ℝ u x e)) := by
          have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun r hr ↦ ne_of_gt hr
          have h1 := (hasDerivAt_iff_tendsto_slope.1 hg0).mono_left (nhdsWithin_mono 0 hsub)
          refine h1.congr fun r ↦ ?_
          simp [slope_def_field, g]
        have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (g r - g 0) / r ≤ (u (x + t • e) - u x) / t := by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
          have hθ0 : 0 ≤ r / t := div_nonneg hr.1.le ht.1.le
          have hθ1 : 0 ≤ 1 - r / t := sub_nonneg.2 ((div_le_one ht.1).2 hr.2.le)
          have heq : x + r • e = (1 - r / t) • x + (r / t) • (x + t • e) := by
            rw [smul_add, smul_smul, div_mul_cancel₀ r ht.1.ne', sub_smul, one_smul]
            abel
          have hconv := hu_conv.2 hx (hray_Ω t ⟨ht.1.le, ht.2⟩) hθ1 hθ0 (by ring)
          rw [← heq] at hconv
          simp only [g, zero_smul, add_zero, smul_eq_mul] at hconv ⊢
          rw [div_le_div_iff₀ hr.1 ht.1]
          have hmul : (u (x + r • e) - u x) * t ≤ ((r / t) * (u (x + t • e) - u x)) * t :=
            mul_le_mul_of_nonneg_right (by linarith) ht.1.le
          have hrhs : ((r / t) * (u (x + t • e) - u x)) * t = (u (x + t • e) - u x) * r := by
            field_simp [ht.1.ne']
          linarith
        exact le_of_tendsto htend hev
    have hlim : fderiv ℝ u x e ≤ (u (x + s • e) - u x) / s := by
      have hcont_t : ContinuousOn (fun t : ℝ ↦ u (x + t • e)) (Icc 0 s) :=
        hu_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
          (fun t ht ↦ hray_cl t ht)
      have htend_u : Tendsto (fun t : ℝ ↦ u (x + t • e)) (𝓝[<] s) (𝓝 (u (x + s • e))) :=
        (hcont_t s ⟨hs_pos.le, le_rfl⟩).mono_left
          (nhdsWithin_le_iff.2 (Filter.mem_of_superset (Ioo_mem_nhdsLT hs_pos)
            fun t ht ↦ ⟨ht.1.le, ht.2.le⟩))
      have htend_q : Tendsto (fun t : ℝ ↦ (u (x + t • e) - u x) / t) (𝓝[<] s)
          (𝓝 ((u (x + s • e) - u x) / s)) :=
        (htend_u.sub tendsto_const_nhds).div (tendsto_id.mono_left nhdsWithin_le_nhds) hs_pos.ne'
      have hev : ∀ᶠ t in 𝓝[<] s, fderiv ℝ u x e ≤ (u (x + t • e) - u x) / t :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT hs_pos) fun t ht ↦ hslope_le t ht
      exact ge_of_tendsto htend_q hev
    have hdiff_le : (u (x + s • e) - u x) / s ≤ (w (x + s • e) - w x) / s :=
      div_le_div_of_nonneg_right
        (by linarith [hw_fr (x + s • e) hy_fr, hw_le x (subset_closure hx)]) hs_pos.le
    obtain ⟨c, hc, hslope_w⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ w (x + t • e))
      (fun t : ℝ ↦ fderiv ℝ w (x + t • e) e) hs_pos
      (hw_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ hray_cl t ht)
      (fun t ht ↦ by
        have hγ : HasDerivAt (fun r : ℝ ↦ x + r • e) e t := by
          simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
        have hdw := ((hw_cd.contDiffAt (hΩ_open.mem_nhds
          (hray_Ω t ⟨ht.1.le, ht.2⟩))).differentiableAt one_ne_zero).hasFDerivAt
        exact hdw.comp_hasDerivAt t hγ)
    simp only [zero_smul, add_zero, sub_zero] at hslope_w
    have hw_c : fderiv ℝ w (x + c • e) e ≤ L := by
      calc fderiv ℝ w (x + c • e) e
          ≤ ‖fderiv ℝ w (x + c • e) e‖ := le_abs_self _
        _ ≤ ‖fderiv ℝ w (x + c • e)‖ * ‖e‖ := (fderiv ℝ w (x + c • e)).le_opNorm e
        _ = ‖fderiv ℝ w (x + c • e)‖ := by rw [he, mul_one]
        _ ≤ L := hw_grad (x + c • e) (hray_Ω c ⟨hc.1.le, hc.2⟩)
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let e : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hneg_norm : ‖-e‖ = 1 := by rw [norm_neg, he_norm]
  have hpos := hdir e he_norm
  have hneg : -fderiv ℝ u x e ≤ L := by simpa [map_neg] using hdir (-e) hneg_norm
  have habs : |fderiv ℝ u x e| ≤ L := abs_le.2 ⟨by linarith, hpos⟩
  have hscale : fderiv ℝ u x v = ‖v‖ * fderiv ℝ u x e := by
    simp only [e, map_smul, smul_eq_mul]
    field_simp [hv_pos.ne']
  rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_pos hv_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right habs hv_pos.le

/-- **Global `C¹` gradient a priori bound** for convex Monge–Ampère solutions on uniformly convex
domains. -/
theorem mongeAmpere_c1_bound {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hcl : closure Ω ⊆ W)
    {ρ φ u : EuclideanSpace ℝ (Fin n) → ℝ} {c_ρ M_ρ1 M_φ1 M_φ2 C_g : ℝ}
    (hρ_cd : ContDiffOn ℝ 2 ρ W) (hc_ρ : 0 < c_ρ)
    (hρ_fr : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_grad : ∀ x ∈ Ω, ‖fderiv ℝ ρ x‖ ≤ M_ρ1)
    (hρ_hess : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient ρ) x v, v⟫_ℝ)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hM_φ1 : 0 ≤ M_φ1) (hφ_grad : ∀ x ∈ Ω, ‖fderiv ℝ φ x‖ ≤ M_φ1)
    (hM_φ2 : 0 ≤ M_φ2)
    (hφ_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |fderiv ℝ (fderiv ℝ φ) x v v| ≤ M_φ2 * ‖v‖ ^ 2)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hbdry : ∀ x ∈ frontier Ω, u x = φ x)
    (hCg : 0 ≤ C_g) (hdet_le : ∀ x ∈ Ω, mongeAmpereDet u x ≤ C_g) :
    ∀ x ∈ Ω,
      ‖fderiv ℝ u x‖ ≤ M_φ1 + ((M_φ2 + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * max M_ρ1 0 := by
  have hbar := mongeAmpere_defining_barriers hn hΩ_open hΩ_bdd hΩ_conv hcl hρ_cd hc_ρ hρ_fr
    hρ_hess hφ_cont hφ_cd hM_φ2 hφ_hess hu_cont hu_cd hu_conv hbdry hCg hdet_le
  set A : ℝ := (M_φ2 + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ
  have hA_nn : 0 ≤ A := div_nonneg (by positivity) hc_ρ.le
  have hρ_cd_Ω : ContDiffOn ℝ 2 ρ Ω := hρ_cd.mono (subset_closure.trans hcl)
  have hρ_cont : ContinuousOn ρ (closure Ω) := hρ_cd.continuousOn.mono hcl
  refine mongeAmpere_c1_bound_of_lower_barrier hΩ_open hΩ_bdd hΩ_conv hu_cont
    (hu_cd.of_le (by norm_num)) hu_conv
    (hφ_cont.add (hρ_cont.const_smul A))
    ((hφ_cd.add (hρ_cd_Ω.const_smul A)).of_le (by norm_num))
    (by positivity)
    (fun x hx ↦ ?_)
    (fun x hx ↦ (hbar x hx).1)
    (fun x hx ↦ by
      change u x = φ x + A * ρ x
      rw [hbdry x hx, hρ_fr x hx, mul_zero, add_zero])
  have hD : fderiv ℝ (φ + A • ρ) x = fderiv ℝ φ x + A • fderiv ℝ ρ x := by
    have h1 := ((hφ_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero)
    have h2 := ((hρ_cd_Ω.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero)
    rw [fderiv_add h1 (h2.const_smul A), fderiv_const_smul_field, Pi.smul_apply]
  rw [hD]
  calc ‖fderiv ℝ φ x + A • fderiv ℝ ρ x‖
      ≤ ‖fderiv ℝ φ x‖ + ‖A • fderiv ℝ ρ x‖ := norm_add_le _ _
    _ = ‖fderiv ℝ φ x‖ + A * ‖fderiv ℝ ρ x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA_nn]
    _ ≤ M_φ1 + A * max M_ρ1 0 := by
        have h1 := (hρ_grad x hx).trans (le_max_left M_ρ1 0)
        linarith [hφ_grad x hx, mul_le_mul_of_nonneg_left h1 hA_nn]

/-- **Interior `C²` reduction to boundary `C²`**: for a `C⁴` convex solution of
`mongeAmpereDet u = g` (`0 < g ≤ C_g`, `∂_{vv}(log g) ≥ -K_g`) on bounded open `Ω ⊆ closedBall 0 R`,
any continuous extension `H_vv` of `∂_{vv} u` to `closure Ω` attains its maximum up to an explicit
`B * R²` shift on `frontier Ω`. -/
theorem mongeAmpere_interior_c2_le_boundary {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {R C_g K_g M_bdry : ℝ} (hR_sub : closure Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {u g H_vv : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 4 u Ω)
    (hg_cd : ContDiffOn ℝ 2 g Ω) (hg_pos : ∀ x ∈ Ω, 0 < g x)
    (hCg : 0 < C_g) (hg_le : ∀ x ∈ Ω, g x ≤ C_g)
    (hKg : 0 ≤ K_g) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (v : EuclideanSpace ℝ (Fin n))
    (hlog_lb : ∀ x ∈ Ω, -K_g ≤ fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v)
    (hH_cont : ContinuousOn H_vv (closure Ω))
    (hH_eq : ∀ x ∈ Ω, H_vv x = fderiv ℝ (fderiv ℝ u) x v v)
    (hH_bdry : ∀ x ∈ frontier Ω, H_vv x ≤ M_bdry) :
    let B : ℝ := (K_g + 1) / (2 * (n : ℝ) * C_g ^ (-((n : ℝ)⁻¹)))
    ∀ x ∈ closure Ω, H_vv x ≤ M_bdry + B * R ^ 2 := by
  intro B
  have hpow_pos : 0 < C_g ^ (-((n : ℝ)⁻¹)) := Real.rpow_pos_of_pos hCg _
  have hdenom_pos : 0 < 2 * (n : ℝ) * C_g ^ (-((n : ℝ)⁻¹)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    positivity
  have hB_pos : 0 < B := div_pos (by linarith) hdenom_pos
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ H_vv y + B * ‖y‖ ^ 2
  have hF_cont : ContinuousOn F (closure Ω) :=
    hH_cont.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  intro x hx
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ hF_cont
  have hx₀_fr : x₀ ∈ frontier Ω := by
    have hcl_eq : closure Ω = Ω ∪ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq, union_sdiff_cancel subset_closure]
    rw [hcl_eq] at hx₀_cl
    refine hx₀_cl.resolve_left fun hx₀_Ω ↦ ?_
    have hloc : IsLocalMax F x₀ := by
      filter_upwards [hΩ_open.mem_nhds hx₀_Ω] with y hy
      exact hx₀_max (subset_closure hy)
    let u_vv : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ fderiv ℝ (fderiv ℝ u) y v v
    have hF_ev : F =ᶠ[𝓝 x₀] (u_vv + B • (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)) := by
      filter_upwards [hΩ_open.mem_nhds hx₀_Ω] with y hy
      simp [F, u_vv, hH_eq y hy]
    have hu_vv_at : ContDiffAt ℝ 2 u_vv x₀ := by
      have hu2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
        (hu_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)).fderiv_of_isOpen (m := 2)
          hΩ_open (by norm_num)
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ v)
      exact ev.contDiff.contDiffAt.comp x₀ (hu2.contDiffAt (hΩ_open.mem_nhds hx₀_Ω))
    have hnorm_at : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.of_le le_top
    have hF_at : ContDiffAt ℝ 2 F x₀ :=
      (hu_vv_at.add (hnorm_at.const_smul B)).congr_of_eventuallyEq hF_ev
    have hA_posDef : (mongeAmpereHessian u x₀).PosDef := by
      have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
        (hu_cd.of_le (by norm_num)) hx₀_Ω
      have hdet_ne : (mongeAmpereHessian u x₀).det ≠ 0 := by
        rw [det_mongeAmpereHessian, hdet x₀ hx₀_Ω]; exact (hg_pos x₀ hx₀_Ω).ne'
      exact hpsd.posDef_iff_det_ne_zero.2 hdet_ne
    have hAinv_nn : ∀ ξ : EuclideanSpace ℝ (Fin n),
        0 ≤ (mongeAmpereHessian u x₀)⁻¹.toQuadraticForm' ξ := fun ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply]
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA_posDef.inv.posSemidef).2 (WithLp.ofLp ξ)
    have hLF_eq : ∑ i : Fin n, ∑ j : Fin n,
        (mongeAmpereHessian u x₀)⁻¹ i j *
          fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ F x₀ 0 =
        (∑ i : Fin n, ∑ j : Fin n,
          (mongeAmpereHessian u x₀)⁻¹ i j *
            fderiv ℝ (fderiv ℝ u_vv) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        B * (2 * (mongeAmpereHessian u x₀)⁻¹.trace) := by
      rw [hF_ev.fderiv.fderiv_eq (𝕜 := ℝ), hF_ev.fderiv_eq (𝕜 := ℝ),
        sum_mul_fderiv_fderiv_add_fderiv_add_smul hu_vv_at hnorm_at B 0,
        sum_mul_fderiv_fderiv_add_fderiv_norm_sq]
      simp
    have htr_ge : (n : ℝ) * C_g ^ (-((n : ℝ)⁻¹)) ≤ (mongeAmpereHessian u x₀)⁻¹.trace := by
      have h1 := card_mul_det_rpow_le_trace_inv hn hA_posDef
      rw [det_mongeAmpereHessian, hdet x₀ hx₀_Ω] at h1
      have hrpow : C_g ^ (-((n : ℝ)⁻¹)) ≤ (g x₀) ^ (-((n : ℝ)⁻¹)) :=
        Real.rpow_le_rpow_of_nonpos (hg_pos x₀ hx₀_Ω) (hg_le x₀ hx₀_Ω)
          (neg_nonpos.2 (inv_nonneg.2 (Nat.cast_nonneg n)))
      exact (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg n)).trans h1
    have hconc := mongeAmpere_second_deriv_log_det_ge hΩ_open hu_conv hu_cd hg_cd hg_pos hdet
      hx₀_Ω v
    have hB_tr : K_g + 1 ≤ B * (2 * (mongeAmpereHessian u x₀)⁻¹.trace) := by
      have hmul := mul_le_mul_of_nonneg_left (show 2 * (n : ℝ) * C_g ^ (-((n : ℝ)⁻¹)) ≤
        2 * (mongeAmpereHessian u x₀)⁻¹.trace by linarith) hB_pos.le
      rwa [show B * (2 * (n : ℝ) * C_g ^ (-((n : ℝ)⁻¹))) = K_g + 1 from
        div_mul_cancel₀ _ hdenom_pos.ne'] at hmul
    have hpos : 0 < ∑ i : Fin n, ∑ j : Fin n,
        (mongeAmpereHessian u x₀)⁻¹ i j *
          fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ F x₀ 0 := by
      rw [hLF_eq]
      linarith [hlog_lb x₀ hx₀_Ω]
    exact not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos hAinv_nn hF_at hpos hloc
  have hx₀_norm : ‖x₀‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR_sub hx₀_cl
  have hx₀_sq : ‖x₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x₀]
  have hFx : H_vv x ≤ F x := by dsimp only [F]; nlinarith [sq_nonneg ‖x‖]
  have hFmax : F x ≤ F x₀ := hx₀_max hx
  have hFx0 : F x₀ ≤ M_bdry + B * R ^ 2 := by
    dsimp only [F]
    have hbd := hH_bdry x₀ hx₀_fr
    nlinarith
  linarith

end BarriersAndBounds

end TauCeti.PDE

end
