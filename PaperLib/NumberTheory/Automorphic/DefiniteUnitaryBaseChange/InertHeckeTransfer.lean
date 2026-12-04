/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.InertAsaiTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SmoothOrbitalTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedFundamentalLemma
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedTransferFactor
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.UnitaryHeckeAlgebra

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inert Unramified Twisted Base-Change Hecke Transfer, Elementary Functions, and Stabilization

Canonical theory of the inert unramified twisted base-change Hecke homomorphism, Clozel--Labesse
elementary test functions and parabolic descent compatibility, hyperspecial $q$-polynomial
double-coset volumes, spherical unit-transfer compatibility, $\kappa$-orbital stabilization,
palindromic Satake characterization, finite-set restricted product transfer, and low-rank
realizations ($n = 1, 2, 3$) for unramified unitary groups $\mathrm{U}_n(E_v / E^+_v)$ under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) (Kottwitz 1986; Clozel 1990;
Labesse 1999, 2011 `[L.IV.A]` §§2--3; Rogawski 1990, Ch. 4; Satake 1963).

## Main contents

1. Spherical Hecke base change & Satake equivariance (`inertGLHeckeGen`, `glSatakePowerSum`,
   `unitaryChebyshevPowerSum`, `inertBaseChangeHom_satakeEquivariance`).
2. Clozel--Labesse elementary test functions & parabolic descent (`IsElementaryTestFn`,
   `elementaryTestFnSubmodule`, `elementary_twistedOrbital_vanish_nonElliptic_and_nonNorm`,
   `clozelLabesse_parabolicDescent_matching`).
3. Hyperspecial $q$-polynomials, Ennola duality, unit transfer & $\kappa$-stabilization
   (`qBinomPoly`, `unitaryOrderPoly`, `inertGLHeckeGen_trivialUnitarySatakeParam_eval`,
   `inertBaseChangeHom_unit_transfers`, `inertHecke_kappaOrbital_stabilization`,
   `endoscopicHeckeTransfer_inertBaseChangeHom_glSatakePowerSum`).
4. Palindromic characterization, Weyl separation, Asai identities & restricted products
   (`IsEtaPalindromicInvPoly`, `exists_inertTwistedSatakeTuple_iff_palindromic`,
   `unitarySatakeEvalHom_eq_iff_exists_signedPerm`, `finsetInertBaseChangeEval_hecke_separation`).
5. Explicit low-rank realizations ($n = 1, 2, 3$, incl. Rogawski $\mathrm{U}(3)$) and five
   sharpness counterexamples.
-/

public noncomputable section

open Complex NumberField Polynomial
open MvPolynomial (esymm)
open PaperLib.AutomorphicForm (unramifiedSatakeInvPoly unramifiedSatakeInvPoly_def
  coeff_unramifiedSatakeInvPoly)
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

private lemma cpow_sq_half (q k : ℕ) :
    ((q ^ 2 : ℕ) : ℂ) ^ (((k : ℝ) / 2 : ℝ) : ℂ) = (q : ℂ) ^ k := by
  by_cases hq : q = 0
  · subst hq; cases k with | zero => simp | succ d =>
      rw [zero_pow (by norm_num : 2 ≠ 0), Nat.cast_zero,
        Complex.zero_cpow (by rw [ne_eq, Complex.ofReal_eq_zero]; positivity),
        zero_pow (Nat.succ_ne_zero d)]
  · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    rw [Nat.cast_pow, show ((q : ℂ) ^ 2) = (((q : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2), ← Real.rpow_natCast (q : ℝ) 2,
      ← Real.rpow_mul hqpos.le, show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]

private lemma choose2_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with | zero => simp | succ d =>
    rw [Nat.add_sub_cancel, show (d + 1 + 1) * (d + 1) = (d + 1) * d + 2 * (d + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
private lemma two_mul_choose2 : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1)
  | 0 => rfl
  | m + 1 => by
    rw [Nat.add_sub_cancel, choose2_succ, mul_add, two_mul_choose2 m]
    cases m with | zero => simp | succ d => rw [Nat.add_sub_cancel]; ring
private def inertIdxEquiv (n : ℕ) : Fin n ≃ (Fin (n / 2) ⊕ Fin (n / 2)) ⊕ Fin (n % 2) :=
  (finCongr (by omega : n = (n / 2 + n / 2) + n % 2)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))
private lemma prod_inertIdxEquiv {M : Type*} [CommMonoid M] (n : ℕ) (f : Fin n → M) :
    (∏ i : Fin n, f i) = (∏ k : Fin (n / 2), f ((inertIdxEquiv n).symm (.inl (.inl k))) *
      f ((inertIdxEquiv n).symm (.inl (.inr k)))) *
      (∏ j : Fin (n % 2), f ((inertIdxEquiv n).symm (.inr j))) := by
  rw [Fintype.prod_equiv (inertIdxEquiv n) f (fun x ↦ f ((inertIdxEquiv n).symm x)) (by simp),
    Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_mul_distrib]
private lemma sum_inertIdxEquiv {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    (∑ i : Fin n, f i) = (∑ k : Fin (n / 2), (f ((inertIdxEquiv n).symm (.inl (.inl k))) +
      f ((inertIdxEquiv n).symm (.inl (.inr k))))) +
      (∑ j : Fin (n % 2), f ((inertIdxEquiv n).symm (.inr j))) := by
  rw [Fintype.sum_equiv (inertIdxEquiv n) f (fun x ↦ f ((inertIdxEquiv n).symm x)) (by simp),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := map_sum (lcoeff R d) f s
private lemma satakePowerSum_eq_sum {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    satakePowerSum α m = ∑ j : Fin n, (α j) ^ m := by
  rw [satakePowerSum_eq_trace_diagonal_pow, Matrix.diagonal_pow, Matrix.trace_diagonal]; rfl
private lemma unitaryParabolicTorusEmbed_apply (r n₀ : ℕ) (α : Fin r → ℂˣ)
    (z₀ : Fin (n₀ / 2) → ℂˣ) (k : Fin ((2 * r + n₀) / 2)) :
    unitaryParabolicTorusEmbed r n₀ α z₀ k =
      Fin.append α z₀ (finCongr (by omega : (2 * r + n₀) / 2 = r + n₀ / 2) k) := rfl
private lemma aeval_esymm_fin_self {n : ℕ} (β : Fin n → ℂ) :
    MvPolynomial.aeval β (esymm (Fin n) ℂ n) = ∏ i : Fin n, β i := by
  rw [esymm, show Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} by
    ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card s (by simpa using h), fun h ↦ by simp [h]⟩]; simp

/-! ### 1. Inert Unramified Twisted Satake & Spherical Hecke Base-Change Homomorphism -/

section InertSphericalBaseChangeHom

/-- Identification of `inertBaseChangeStdHom n` with `inertBaseChangeHom n 1`. -/
theorem inertBaseChangeStdHom_eq_one (n : ℕ) : inertBaseChangeStdHom n = inertBaseChangeHom n 1 :=
  AlgHom.ext fun f ↦ by
    have hf := AlgHom.congr_fun (inertBaseChangeHom_signTwist_compat 1 n 0 1).1 f
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, (glDetShiftAut_laws n 1 1 f).2.1] at hf
    exact hf.symm

/-- Inert quadratic-extension fundamental spherical Hecke generator $T_{n, r}^{(E_v)} =
T_{n, r}^{(q^2)} \in \mathcal{H}^{\mathrm{sph}}(\mathrm{GL}_n(E_v))$ ($q_{E_v} = q^2$). -/
def inertGLHeckeGen (q n r : ℕ) : GLSatakeAlg n := glHeckeGen (q ^ 2) n r

/-- At an inert place ($q_{E_v} = q^2$), Tamagawa--Satake modulus collapses to $q^{r(n - r)}$. -/
theorem inertGLHeckeGen_eq_pow_smul (q n r : ℕ) :
    inertGLHeckeGen q n r = ((q : ℂ) ^ (r * (n - r))) • glSatakeEsymm n r :=
  glSatakeAlg_ext_eval fun α ↦ by
    rw [inertGLHeckeGen, glSatakeEvalHom_glHeckeGen, map_smul, smul_eq_mul,
      glSatakeEvalHom_glSatakeEsymm, sphericalHeckeScalar_eq_cpow_mul_sign_coeff,
      coeff_unramifiedSatakeInvPoly,
      show (((r : ℝ) * ((n - r : ℕ) : ℝ)) / 2 : ℝ) = (((r * (n - r) : ℕ) : ℝ) / 2 : ℝ) by
        push_cast; ring, cpow_sq_half q (r * (n - r))]
    have hs : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((q : ℂ) ^ (r * (n - r)) *
      MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) (esymm (Fin n) ℂ r)) * hs

/-- Exact Satake evaluation of `inertGLHeckeGen q n r` at $\alpha \in (\mathbb{C}^\times)^n$. -/
@[simp]
theorem glSatakeEvalHom_inertGLHeckeGen (q n r : ℕ) (α : Fin n → ℂˣ) :
    glSatakeEvalHom α (inertGLHeckeGen q n r) = (q : ℂ) ^ (r * (n - r)) *
      MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) (esymm (Fin n) ℂ r) := by
  rw [inertGLHeckeGen_eq_pow_smul q n r, map_smul, smul_eq_mul, glSatakeEvalHom_glSatakeEsymm]

/-- Boundary values and non-vanishing of the inert modulus for $q \ge 2$. -/
theorem inertGLHeckeGen_boundary_and_modulus {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    inertGLHeckeGen q n 0 = 1 ∧ (∀ {r : ℕ}, n < r → inertGLHeckeGen q n r = 0) ∧
    (∀ r : ℕ, (q : ℂ) ^ (r * (n - r)) ≠ 0) ∧ 4 ≤ q ^ 2 := by
  have h01 := glHeckeGen_zero_and_of_gt (q ^ 2) n
  exact ⟨h01.1, fun hr ↦ h01.2 hr, fun _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)),
    by nlinarith⟩

/-- Contragredient symmetry of inert base change on fundamental Hecke generators ($\eta^2 = 1$). -/
theorem inertBaseChangeHom_contragredient_inertGLHeckeGen (q : ℕ) {n r : ℕ} (hr : r ≤ n)
    {η : ℂˣ} (hη : η ^ 2 = 1) :
    inertBaseChangeHom n η (inertGLHeckeGen q n r) =
      ((η : ℂ) ^ n) • inertBaseChangeHom n η (inertGLHeckeGen q n (n - r)) := by
  have hηn : (η : ℂ) ^ n * (η : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, show (η : ℂ) ^ 2 = 1 by simpa using congrArg Units.val hη,
      one_pow]
  have h1 : inertBaseChangeHom n η ((glHeckeDetUnit (q ^ 2) n : (GLSatakeAlg n)ˣ) : GLSatakeAlg n) =
      algebraMap ℂ (UnitarySatakeAlg n) ((η : ℂ) ^ n) :=
    unitarySatakeAlg_ext_eval fun z ↦ by
      have hv := congrArg (unitarySatakeEvalHom z) (inertBaseChangeHom_glHeckeGen_det (q ^ 2) n hη)
      rw [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_glHeckeGen,
        sphericalHeckeScalar_self, ← (glSatakeEvalHom_glHeckeDetUnit (q ^ 2) n _).1,
        ← unitarySatakeEvalHom_inertBaseChangeHom] at hv; exact hv
  have hdet : inertBaseChangeHom n η (((glHeckeDetUnit (q ^ 2) n)⁻¹ : (GLSatakeAlg n)ˣ) :
      GLSatakeAlg n) = algebraMap ℂ (UnitarySatakeAlg n) ((η : ℂ) ^ n) := by
    have hm : inertBaseChangeHom n η (((glHeckeDetUnit (q ^ 2) n)⁻¹ : (GLSatakeAlg n)ˣ) :
        GLSatakeAlg n) * algebraMap ℂ (UnitarySatakeAlg n) ((η : ℂ) ^ n) = 1 := by
      rw [← h1, ← map_mul, Units.inv_mul, map_one]
    rw [← mul_one (inertBaseChangeHom n η _), ← map_one (algebraMap ℂ _), ← hηn, map_mul,
      ← mul_assoc, hm, one_mul]
  rw [← inertBaseChangeHom_contragredient hη (inertGLHeckeGen q n r), inertGLHeckeGen,
    glSatakeContragredient_glHeckeGen (q ^ 2) hr, map_mul, hdet, Algebra.smul_def]; rfl

/-- Exact inert $q^2$-normalized formulas for $T_{n, 1}^{(E_v)}$, $T_{n, 2}^{(E_v)}$, and
$T_{n, n}^{(E_v)}$ under $b_{\mathrm{inert}}^{(\eta)}$ ($\eta^2 = 1$). -/
theorem inertBaseChangeHom_inertGLHeckeGen_low (q n : ℕ) {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (n / 2) → ℂˣ) :
    unitarySatakeEvalHom z (inertBaseChangeHom n η (inertGLHeckeGen q n 1)) =
      (q : ℂ) ^ (n - 1) * ((η : ℂ) *
        ((∑ k : Fin (n / 2), ((z k : ℂ) + (z k : ℂ)⁻¹)) + ((n % 2 : ℕ) : ℂ))) ∧
    unitarySatakeEvalHom z (inertBaseChangeHom n η (inertGLHeckeGen q n 2)) =
      (q : ℂ) ^ (2 * (n - 2)) * (MvPolynomial.aeval (fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹)
          (esymm (Fin (n / 2)) ℂ 2) + ((n % 2 : ℕ) : ℂ) *
        (∑ k : Fin (n / 2), ((z k : ℂ) + (z k : ℂ)⁻¹)) + ((n / 2 : ℕ) : ℂ)) ∧
    inertBaseChangeHom n η (inertGLHeckeGen q n n) =
      algebraMap ℂ (UnitarySatakeAlg n) ((η : ℂ) ^ n) :=
  ⟨by rw [inertGLHeckeGen, unitarySatakeEvalHom_inertBaseChangeHom_glHeckeGen_one _ _ hη,
      cpow_sq_half q (n - 1)],
    by rw [inertGLHeckeGen, unitarySatakeEvalHom_inertBaseChangeHom_glHeckeGen_two _ _ hη,
      show (((n - 2 : ℕ) : ℝ) : ℂ) = (((2 * (n - 2) : ℕ) : ℝ) / 2 : ℝ) by push_cast; ring,
      cpow_sq_half q (2 * (n - 2))], inertBaseChangeHom_glHeckeGen_det (q ^ 2) n hη⟩

/-- Power-sum element $p_m \in \mathcal{H}^{\mathrm{sph}}(\mathrm{GL}_n)$ via Newton--Girard. -/
def glSatakePowerSum (n : ℕ) : ℕ → GLSatakeAlg n
  | 0 => algebraMap ℂ (GLSatakeAlg n) (n : ℂ)
  | m + 1 => (((-1 : ℂ) ^ m * ((m + 1 : ℕ) : ℂ)) • glSatakeEsymm n (m + 1)) +
      ∑ j : Fin m, ((-1 : ℂ) ^ j.1) • (glSatakeEsymm n (j.1 + 1) * glSatakePowerSum n (m - j.1))

/-- Exact Satake evaluation of `glSatakePowerSum n m` matches `satakePowerSum`. -/
@[simp]
theorem glSatakeEvalHom_glSatakePowerSum (n m : ℕ) (α : Fin n → ℂˣ) :
    glSatakeEvalHom α (glSatakePowerSum n m) = satakePowerSum (fun i ↦ (α i : ℂ)) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih => cases m with
    | zero => rw [glSatakePowerSum, AlgHom.commutes, satakePowerSum_zero]; rfl
    | succ k =>
      rw [glSatakePowerSum, map_add, map_smul, smul_eq_mul, glSatakeEvalHom_glSatakeEsymm, map_sum,
        Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, smul_eq_mul, map_mul, glSatakeEvalHom_glSatakeEsymm,
            ih (k - j.1) (by omega)]]
      have hng := satakePowerSum_newton_girard (fun i : Fin n ↦ (α i : ℂ)) (Nat.succ_pos k)
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self,
          coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly, pow_zero,
          show MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) (esymm (Fin n) ℂ 0) = 1 by
            simp [esymm], mul_one, mul_one] at hng
      have hbij : ∑ r ∈ Finset.Icc 1 k, satakePowerSum (fun i ↦ (α i : ℂ)) r *
            (unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ))).coeff (k + 1 - r) =
          -(∑ j : Fin k, (-1 : ℂ) ^ j.1 * (MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ))
            (esymm (Fin n) ℂ (j.1 + 1)) * satakePowerSum (fun i ↦ (α i : ℂ)) (k - j.1))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun r hr ↦ ⟨k - r, by have _ := Finset.mem_Icc.mp hr; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ h₁ _ h₂ h ↦ by
            have _ := Finset.mem_Icc.mp h₁; have _ := Finset.mem_Icc.mp h₂
            have hv := congrArg Fin.val h; dsimp at hv; omega)
          (fun j _ ↦ ⟨k - j.1, by simp only [Finset.mem_Icc]; omega, by ext; simp; omega⟩)
          fun r hr ↦ by
            have _ := Finset.mem_Icc.mp hr
            rw [show k + 1 - r = (k - r) + 1 by omega, show k - (k - r) = r by omega,
              coeff_unramifiedSatakeInvPoly, pow_succ]; ring
      rw [hbij, pow_succ (-1 : ℂ) k] at hng; linear_combination -hng

/-- Elementary symmetric trace polynomial $e_r(Z_0 + Z_0^{-1}, \dots) \in \mathcal{H}^{\mathrm{sph}}
(\mathrm{U}_n)$. -/
def inertUnitaryTraceEsymm (n r : ℕ) : UnitarySatakeAlg n :=
  symmTraceToUnitarySatake n ⟨esymm (Fin (n / 2)) ℂ r, MvPolynomial.esymm_isSymmetric _ _ _⟩

/-- Evaluation formula for `inertUnitaryTraceEsymm n r`. -/
@[simp]
theorem unitarySatakeEvalHom_inertUnitaryTraceEsymm (n r : ℕ) (z : Fin (n / 2) → ℂˣ) :
    unitarySatakeEvalHom z (inertUnitaryTraceEsymm n r) =
      MvPolynomial.aeval (fun k : Fin (n / 2) ↦ (z k : ℂ) + (z k : ℂ)⁻¹)
        (esymm (Fin (n / 2)) ℂ r) := unitarySatakeEvalHom_symmTraceToUnitarySatake z _

/-- Unitary Chebyshev power-sum element $\sum_k (Z_k^m + Z_k^{-m}) \in \mathcal{H}^{\mathrm{sph}}
(\mathrm{U}_n)$. -/
def unitaryChebyshevPowerSum (n m : ℕ) : UnitarySatakeAlg n :=
  inertBaseChangeHom n 1 (glSatakePowerSum n m) -
    algebraMap ℂ (UnitarySatakeAlg n) ((n % 2 : ℕ) : ℂ)

private def inertModelTuple (n : ℕ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) (i : Fin n) : ℂˣ :=
  match inertIdxEquiv n i with
  | .inl (.inl k) => η * z k | .inl (.inr k) => η * (z k)⁻¹ | .inr _ => η

private lemma unramifiedSatakeInvPoly_inertModelTuple (n : ℕ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    unramifiedSatakeInvPoly (fun i ↦ (inertModelTuple n η z i : ℂ)) =
      unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) := by
  rw [unramifiedSatakeInvPoly_def, prod_inertIdxEquiv (M := ℂ[X]),
    unramifiedSatakeInvPoly_inertTwistedSatakeTuple]
  simp only [inertModelTuple, Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.odd_iff, h]

/-- **Exact Inert Base-Change Evaluation on Power-Sum Generators**. -/
theorem unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum (n m : ℕ) (η : ℂˣ)
    (z : Fin (n / 2) → ℂˣ) :
    unitarySatakeEvalHom z (inertBaseChangeHom n η (glSatakePowerSum n m)) =
      (η : ℂ) ^ m *
        ((∑ k : Fin (n / 2), ((z k : ℂ) ^ m + ((z k : ℂ)⁻¹) ^ m)) + ((n % 2 : ℕ) : ℂ)) := by
  rw [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_glSatakePowerSum]
  have hmul := (splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr
    (unramifiedSatakeInvPoly_inertModelTuple n η z).symm
  rw [satakePowerSum_eq_of_multiset_eq hmul m, satakePowerSum_eq_sum, sum_inertIdxEquiv (M := ℂ)]
  simp only [inertModelTuple, Equiv.apply_symm_apply, Units.val_mul, Units.val_inv_eq_inv_val,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_add,
    ← Finset.mul_sum]; ring

/-- Exact evaluation formula for `unitaryChebyshevPowerSum n m`. -/
@[simp]
theorem unitarySatakeEvalHom_unitaryChebyshevPowerSum (n m : ℕ) (z : Fin (n / 2) → ℂˣ) :
    unitarySatakeEvalHom z (unitaryChebyshevPowerSum n m) =
      ∑ k : Fin (n / 2), ((z k : ℂ) ^ m + ((z k : ℂ)⁻¹) ^ m) := by
  rw [unitaryChebyshevPowerSum, map_sub, AlgHom.commutes,
    unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum]; simp

/-- **Algebra-Level Power-Sum Base-Change Identity, Det-Shift Homogeneity, and Sign Parity**. -/
theorem inertBaseChangeHom_glSatakePowerSum (n m : ℕ) (η : ℂˣ) :
    inertBaseChangeHom n η (glSatakePowerSum n m) = ((η : ℂ) ^ m) •
      (unitaryChebyshevPowerSum n m + algebraMap ℂ (UnitarySatakeAlg n) ((n % 2 : ℕ) : ℂ)) ∧
    glDetShiftAut n η (glSatakePowerSum n m) = ((η : ℂ) ^ m) • glSatakePowerSum n m ∧
    (η ^ 2 = 1 → inertBaseChangeHom n η (glSatakePowerSum n (2 * m)) =
      inertBaseChangeStdHom n (glSatakePowerSum n (2 * m))) ∧
    inertBaseChangeHom n (-η) (glSatakePowerSum n (2 * m + 1)) =
      -inertBaseChangeHom n η (glSatakePowerSum n (2 * m + 1)) := by
  have hmain : ∀ k (u : ℂˣ), inertBaseChangeHom n u (glSatakePowerSum n k) = ((u : ℂ) ^ k) •
      (unitaryChebyshevPowerSum n k + algebraMap ℂ (UnitarySatakeAlg n) ((n % 2 : ℕ) : ℂ)) :=
    fun k u ↦ unitarySatakeAlg_ext_eval fun z ↦ by
      rw [unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum, map_smul, map_add,
        unitarySatakeEvalHom_unitaryChebyshevPowerSum, AlgHom.commutes, smul_eq_mul]; rfl
  exact ⟨hmain m η, glSatakeAlg_ext_eval fun α ↦ by
      rw [glSatakeEvalHom_glDetShiftAut, map_smul, smul_eq_mul, glSatakeEvalHom_glSatakePowerSum,
        glSatakeEvalHom_glSatakePowerSum]
      simpa only [Units.val_mul] using satakePowerSum_smul (η : ℂ) (fun i ↦ (α i : ℂ)) m,
    fun hη ↦ by rw [hmain (2 * m) η, inertBaseChangeStdHom_eq_one, hmain (2 * m) 1, pow_mul,
      show (η : ℂ) ^ 2 = 1 by simpa using congrArg Units.val hη, one_pow, Units.val_one, one_pow],
    by rw [hmain (2 * m + 1) (-η), hmain (2 * m + 1) η, Units.val_neg, neg_pow,
      show (-1 : ℂ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, neg_one_mul, neg_smul]⟩

/-- **Exact Inert Satake Equivariance & Quadratic Folding Compatibility**. -/
theorem inertBaseChangeHom_satakeEquivariance (n m : ℕ) (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) :
    (unitarySatakeEvalHom z).comp (inertBaseChangeHom n η) =
      glSatakeEvalHom (inertTwistedSatakeTuple η z) ∧
    unitarySatakeEvalHom z (inertBaseChangeHom n η (glSatakePowerSum n (2 * m))) =
      satakePowerSum (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ) ^ 2) m ∧
    unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) *
        unramifiedSatakeInvPoly (fun i ↦ -(inertTwistedSatakeTuple η z i : ℂ)) =
      (inertBaseChangeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ))).comp (X ^ 2) :=
  ⟨AlgHom.ext fun f ↦ unitarySatakeEvalHom_inertBaseChangeHom η z f,
    by rw [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_glSatakePowerSum,
         ← inertBaseChangeInvPoly_satakePowerSum_sq],
    unramifiedSatakeInvPoly_mul_neg_eq_inertBaseChange_comp_sq _⟩

end InertSphericalBaseChangeHom

/-! ### 2. Clozel--Labesse Elementary Functions & Parabolic Descent Compatibility -/

section ClozelLabesseElementaryAndParabolicDescent

/-- **Primitivity of Power Sums under $\mathrm{GL}$ Parabolic Constant Term**. -/
theorem glParabolicDescent_glSatakePowerSum (n₁ n₂ m : ℕ) :
    glParabolicDescent n₁ n₂ (glSatakePowerSum (n₁ + n₂) m) =
      glSatakePowerSum n₁ m ⊗ₜ[ℂ] (1 : GLSatakeAlg n₂) +
        (1 : GLSatakeAlg n₁) ⊗ₜ[ℂ] glSatakePowerSum n₂ m :=
  glSatakeTensor_ext_eval fun α₁ α₂ ↦ by
    rw [glSatakeBlockEvalHom_glParabolicDescent, glSatakeEvalHom_glSatakePowerSum, map_add,
      glSatakeBlockEvalHom_tmul, glSatakeBlockEvalHom_tmul, map_one, map_one, mul_one, one_mul,
      glSatakeEvalHom_glSatakePowerSum, glSatakeEvalHom_glSatakePowerSum, satakePowerSum_eq_sum,
      satakePowerSum_eq_sum, satakePowerSum_eq_sum, Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.append_left, Fin.append_right]

/-- **Unitary Parabolic Constant Term on Chebyshev Power Sums**. -/
theorem unitaryParabolicDescent_unitaryChebyshevPowerSum (r n₀ m : ℕ) :
    unitaryParabolicDescent r n₀ (unitaryChebyshevPowerSum (2 * r + n₀) m) =
      (glSatakePowerSum r m + glSatakeContragredient r (glSatakePowerSum r m)) ⊗ₜ[ℂ]
          (1 : UnitarySatakeAlg n₀) +
        (1 : GLSatakeAlg r) ⊗ₜ[ℂ] unitaryChebyshevPowerSum n₀ m :=
  mixedParabolicSatakeTensor_ext_eval fun α z₀ ↦ by
    rw [mixedParabolicSatakeEvalHom_unitaryParabolicDescent,
      unitarySatakeEvalHom_unitaryChebyshevPowerSum, map_add, mixedParabolicSatakeEvalHom_tmul,
      mixedParabolicSatakeEvalHom_tmul, map_one, map_one, mul_one, one_mul, map_add,
      glSatakeEvalHom_glSatakePowerSum, glSatakeEvalHom_contragredient,
      glSatakeEvalHom_glSatakePowerSum, unitarySatakeEvalHom_unitaryChebyshevPowerSum,
      satakePowerSum_eq_sum, satakePowerSum_eq_sum, ← Finset.sum_add_distrib,
      ← Equiv.sum_comp (finCongr (by omega : (2 * r + n₀) / 2 = r + n₀ / 2)).symm,
      Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [unitaryParabolicTorusEmbed_apply, Fin.append_left, Fin.append_right]

/-- **Exact Parabolic Descent Formula on Inert Power Sums**. -/
theorem unitaryParabolicDescent_inertBaseChangeHom_glSatakePowerSum (r n₀ m : ℕ) (η : ℂˣ) :
    unitaryParabolicDescent r n₀
        (inertBaseChangeHom (2 * r + n₀) η (glSatakePowerSum (2 * r + n₀) m)) =
      (((η : ℂ) ^ m) • (glSatakePowerSum r m + glSatakeContragredient r (glSatakePowerSum r m)))
          ⊗ₜ[ℂ] (1 : UnitarySatakeAlg n₀) +
        (1 : GLSatakeAlg r) ⊗ₜ[ℂ] inertBaseChangeHom n₀ η (glSatakePowerSum n₀ m) := by
  rw [(inertBaseChangeHom_glSatakePowerSum (2 * r + n₀) m η).1, map_smul, map_add,
    unitaryParabolicDescent_unitaryChebyshevPowerSum, AlgHom.commutes,
    show (2 * r + n₀) % 2 = n₀ % 2 by omega, (inertBaseChangeHom_glSatakePowerSum n₀ m η).1]
  exact mixedParabolicSatakeTensor_ext_eval fun α z₀ ↦ by
    simp only [map_smul, map_add, AlgHom.commutes, mixedParabolicSatakeEvalHom_tmul, map_one,
      smul_eq_mul, mul_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- Norm-fiber support of a transfer kernel `Δ : ΓU → Γt →₀ R` along `N : Γt → ΓU`. -/
def IsNormFiberSupported {R Γt ΓU : Type*} [Zero R] (N : Γt → ΓU) (Δ : ΓU → Γt →₀ R) : Prop :=
  ∀ γ : ΓU, ∀ δ ∈ (Δ γ).support, N δ = γ

section ElementaryFunctions

variable {R Γ Γt ΓU T TGt TGU PIdx : Type*} [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup TGt] [Module R TGt] [AddCommGroup TGU] [Module R TGU]
  {TM TMt TMU : PIdx → Type*} [∀ p, AddCommGroup (TM p)] [∀ p, Module R (TM p)]
  [∀ p, AddCommGroup (TMt p)] [∀ p, Module R (TMt p)]
  [∀ p, AddCommGroup (TMU p)] [∀ p, Module R (TMU p)]

/-- Direct orbital-matching predicate for twisted base-change transfer. -/
def IsInertOrbitalTransfer (ΔBC : ΓU → Γt →₀ R) (TO : Γt → (TGt →ₗ[R] R))
    (SO : ΓU → (TGU →ₗ[R] R)) (fTilde : TGt) (fU : TGU) : Prop :=
  ∀ γ : ΓU, SO γ fU = transferredOrbitalIntegral ΔBC TO γ fTilde

/-- **Clozel--Labesse Elliptic Elementary Test Function Predicate** (Clozel 1990; Labesse 1999). -/
def IsElementaryTestFn (isEll : Γ → Prop) (O : Γ → (T →ₗ[R] R))
    (constTerm : ∀ p : PIdx, T →ₗ[R] TM p) (f : T) : Prop :=
  (∀ γ : Γ, ¬ isEll γ → O γ f = 0) ∧ (∀ p : PIdx, constTerm p f = 0)

/-- The $R$-submodule of Clozel--Labesse elliptic elementary test functions. -/
def elementaryTestFnSubmodule (isEll : Γ → Prop) (O : Γ → (T →ₗ[R] R))
    (constTerm : ∀ p : PIdx, T →ₗ[R] TM p) : Submodule R T where
  carrier := { f | IsElementaryTestFn isEll O constTerm f }
  zero_mem' := ⟨fun _ _ ↦ map_zero _, fun _ ↦ map_zero _⟩
  add_mem' ha hb := ⟨fun γ h ↦ by rw [map_add, ha.1 γ h, hb.1 γ h, add_zero],
    fun p ↦ by rw [map_add, ha.2 p, hb.2 p, add_zero]⟩
  smul_mem' _ _ ha := ⟨fun γ h ↦ by rw [map_smul, ha.1 γ h, smul_zero],
    fun p ↦ by rw [map_smul, ha.2 p, smul_zero]⟩

/-- Test function $f$ with prescribed proper parabolic constant terms `target`. -/
def HasPrescribedParabolicConstTerm (allowed : Set Γ) (O : Γ → (T →ₗ[R] R))
    (constTerm : ∀ p : PIdx, T →ₗ[R] TM p) (target : ∀ p : PIdx, TM p) (f : T) : Prop :=
  (∀ γ : Γ, γ ∉ allowed → O γ f = 0) ∧ (∀ p : PIdx, constTerm p f = target p)

/-- $\theta$-symmetrization preserves Clozel--Labesse elliptic elementary test functions. -/
theorem thetaSymm_mem_elementaryTestFn [Invertible (2 : R)] {θ : T →ₗ[R] T} {isEll : Γ → Prop}
    {O : Γ → (T →ₗ[R] R)} {constTerm : ∀ p : PIdx, T →ₗ[R] TM p}
    (hθO : ∀ γ f, O γ (θ f) = O γ f)
    (hθP : ∀ p f, constTerm p f = 0 → constTerm p (θ f) = 0)
    {f : T} (hf : IsElementaryTestFn isEll O constTerm f) :
    IsElementaryTestFn isEll O constTerm (⅟(2 : R) • (f + θ f)) :=
  ⟨fun γ hγ ↦ by rw [map_smul, map_add, hθO γ f, hf.1 γ hγ, add_zero, smul_zero],
    fun p ↦ by rw [map_smul, map_add, hf.2 p, hθP p f (hf.2 p), add_zero, smul_zero]⟩

variable {ΓMt ΓMU : PIdx → Type*} {ΔBC : ΓU → Γt →₀ R} {TO : Γt → (TGt →ₗ[R] R)}
  {SO : ΓU → (TGU →ₗ[R] R)} {constTermG : ∀ p : PIdx, TGt →ₗ[R] TMt p}
  {constTermU : ∀ p : PIdx, TGU →ₗ[R] TMU p} {ΔM : ∀ p : PIdx, ΓMU p → ΓMt p →₀ R}
  {TOM : ∀ p : PIdx, ΓMt p → (TMt p →ₗ[R] R)} {SOM : ∀ p : PIdx, ΓMU p → (TMU p →ₗ[R] R)}
  (ιG : ∀ p : PIdx, ΓMt p → Γt) (ιU : ∀ p : PIdx, ΓMU p → ΓU)

/-- **Exact Twisted Orbital Vanishing on Non-Elliptic and Non-Norm Classes**. -/
theorem elementary_twistedOrbital_vanish_nonElliptic_and_nonNorm
    (N : Γt → ΓU) (isEllt : Γt → Prop) (isEllU : ΓU → Prop)
    (hNell : ∀ δ, isEllU (N δ) ↔ isEllt δ) (hsupp : IsNormFiberSupported N ΔBC)
    (hOG : ∀ p γM f, TOM p γM (constTermG p f) = TO (ιG p γM) f)
    (hOU : ∀ p γMU fU, SOM p γMU (constTermU p fU) = SO (ιU p γMU) fU)
    (hΔ : ∀ p γMU, ΔBC (ιU p γMU) = (ΔM p γMU).mapDomain (ιG p))
    {fTilde : TGt} {fU : TGU} (helem : IsElementaryTestFn isEllt TO constTermG fTilde)
    (hT : IsInertOrbitalTransfer ΔBC TO SO fTilde fU) :
    (∀ γ, ¬ isEllU γ → SO γ fU = 0) ∧ (∀ γ, (∀ δ, N δ = γ → TO δ fTilde = 0) → SO γ fU = 0) ∧
    (∀ p, constTermU p fU ∈ stableOrbitalKernel (SOM p)) := by
  have hnonNorm : ∀ γ, (∀ δ, N δ = γ → TO δ fTilde = 0) → SO γ fU = 0 := fun γ hvan ↦ by
    rw [hT γ, transferredOrbitalIntegral_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun δ hδ ↦ by rw [hvan δ (hsupp γ δ hδ), mul_zero]
  refine ⟨fun γ hγ ↦ hnonNorm γ fun δ hN ↦ helem.1 δ (by rwa [← hNell, hN]), hnonNorm, fun p ↦ ?_⟩
  rw [mem_stableOrbitalKernel_iff]; intro γMU
  rw [hOU p γMU fU, hT (ιU p γMU), transferredOrbitalIntegral_apply, hΔ p γMU,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), Finsupp.sum]
  exact Finset.sum_eq_zero fun γM _ ↦ by rw [← hOG p γM fTilde, helem.2 p, map_zero, mul_zero]

/-- **Clozel--Labesse Parabolic-Descent Matching with Prescribed Levi Constant Terms**. -/
theorem clozelLabesse_parabolicDescent_matching
    (hOG : ∀ p γM f, TOM p γM (constTermG p f) = TO (ιG p γM) f)
    (hOU : ∀ p γMU fU, SOM p γMU (constTermU p fU) = SO (ιU p γMU) fU)
    (hΔ : ∀ p γMU, ΔBC (ιU p γMU) = (ΔM p γMU).mapDomain (ιG p))
    {targetG : ∀ p, TMt p} {targetU : ∀ p, TMU p} {fTilde : TGt} {fU : TGU}
    (hconst : ∀ p, constTermG p fTilde = targetG p)
    (htarg : ∀ p, IsInertOrbitalTransfer (ΔM p) (TOM p) (SOM p) (targetG p) (targetU p))
    (hT : IsInertOrbitalTransfer ΔBC TO SO fTilde fU) :
    ∀ p, constTermU p fU - targetU p ∈ stableOrbitalKernel (SOM p) := by
  intro p; rw [mem_stableOrbitalKernel_iff]; intro γMU
  rw [map_sub, hOU p γMU fU, hT (ιU p γMU), htarg p γMU, transferredOrbitalIntegral_apply,
    transferredOrbitalIntegral_apply, hΔ p γMU, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _)
      (fun _ _ _ ↦ add_mul _ _ _), Finsupp.sum, Finsupp.sum,
    Finset.sum_congr rfl fun γM _ ↦ by rw [← hOG p γM fTilde, hconst p], sub_self]

end ElementaryFunctions

/-- **CM Matrix Norm-Map Compatibility with Parabolic Block Decompositions**. -/
theorem cmNormMap_parabolic_block_matching {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n₁ n₂ : ℕ} {J₁ : GL (Fin n₁) E} {J₂ : GL (Fin n₂) E}
    (hJ₁ : IsCMHermitian J₁.val) (hJ₂ : IsCMHermitian J₂.val)
    (g₁ δ₁ : GL (Fin n₁) E) (g₂ δ₂ : GL (Fin n₂) E) :
    cmNormMap (blockDiagGLHom n₁ n₂ E (J₁, J₂))
        (blockDiagGLHom n₁ n₂ E (cmTwistedConj J₁ g₁ δ₁, cmTwistedConj J₂ g₂ δ₂)) =
      blockDiagGLHom n₁ n₂ E (g₁ * cmNormMap J₁ δ₁ * g₁⁻¹, g₂ * cmNormMap J₂ δ₂ * g₂⁻¹) ∧
    cmNormReal (cmNormMap (blockDiagGLHom n₁ n₂ E (J₁, J₂))
        (blockDiagGLHom n₁ n₂ E (δ₁, δ₂))).val.det = 1 :=
  ⟨by rw [cmNormMap_blockDiagGLHom, cmNormMap_cmTwistedConj hJ₁, cmNormMap_cmTwistedConj hJ₂],
    (cmNormReal_det_cmNormMap _ _).1⟩

end ClozelLabesseElementaryAndParabolicDescent

/-! ### 3. Hyperspecial $q$-Polynomials, Unit Compatibility & $\kappa$-Stabilization -/

section KottwitzUnitAndParahoricStabilization

/-- Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in \mathbb{Z}[X]$. -/
def qBinomPoly : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinomPoly n (k + 1) + X ^ (n - k) * qBinomPoly n k

/-- Boundary identities for `qBinomPoly`. -/
theorem qBinomPoly_boundaries :
    (∀ n : ℕ, qBinomPoly n 0 = 1) ∧ (∀ n : ℕ, qBinomPoly n n = 1) ∧
    (∀ {n k : ℕ}, n < k → qBinomPoly n k = 0) := by
  have hgt : ∀ n k : ℕ, n < k → qBinomPoly n k = 0 := fun n ↦ by
    induction n with
    | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
    | succ n ih => intro k hk; cases k with
      | zero => omega
      | succ d => rw [qBinomPoly, ih (d + 1) (by omega), ih d (by omega), mul_zero, add_zero]
  have hself : ∀ n : ℕ, qBinomPoly n n = 1 := fun n ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [qBinomPoly, hgt n (n + 1) (by omega), Nat.sub_self, pow_zero, one_mul, zero_add, ih]
  exact ⟨fun n ↦ by cases n <;> rfl, hself, fun hk ↦ hgt _ _ hk⟩

private lemma qBinomPoly_qfact_prod (a b : ℕ) :
    (∏ j ∈ Finset.Icc 1 (a + b), (X ^ j - (1 : ℤ[X]))) =
      (∏ j ∈ Finset.Icc 1 a, (X ^ j - 1)) * (∏ j ∈ Finset.Icc 1 b, (X ^ j - 1)) *
        qBinomPoly (a + b) a := by
  have hIcc : ∀ m : ℕ, (∏ j ∈ Finset.Icc 1 (m + 1), (X ^ j - (1 : ℤ[X]))) =
      (X ^ (m + 1) - 1) * ∏ j ∈ Finset.Icc 1 m, (X ^ j - 1) := fun m ↦ by
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  induction a generalizing b with
  | zero => simp [qBinomPoly_boundaries.1]
  | succ a iha => induction b with
    | zero => simp [qBinomPoly_boundaries.2.1]
    | succ b ihb =>
      have h1 := by simpa only [show a + 1 + b = a + b + 1 by omega] using ihb
      have h2 := by simpa only [show a + (b + 1) = a + b + 1 by omega] using iha (b + 1)
      rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, qBinomPoly,
        show a + b + 1 - a = b + 1 by omega, hIcc (a + b + 1),
        show (X ^ (a + b + 1 + 1) - (1 : ℤ[X])) = (X ^ (b + 1) - 1) + (X ^ (a + 1) - 1) *
          X ^ (b + 1) by rw [show a + b + 1 + 1 = (a + 1) + (b + 1) by omega, pow_add]; ring,
        add_mul]
      nth_rw 1 [h1]; rw [h2, hIcc a, hIcc b]; ring

private lemma prod_X_pow_sub_one_ne_zero (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 m, (X ^ j - (1 : ℤ[X]))) ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 2) h0; rw [eval_prod, eval_zero] at hev
  linarith [Finset.prod_pos (s := Finset.Icc 1 m) (f := fun j ↦ (X ^ j - (1 : ℤ[X])).eval 2)
    fun j hj ↦ by
      rw [eval_sub, eval_pow, eval_X, eval_one]
      have h2 := le_trans (by norm_num : (2 : ℤ) ≤ 2 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hj).1)
      linarith]

/-- **Symmetry of Gaussian $q$-Binomial Polynomials**: $\binom{n}{n - k}_X = \binom{n}{k}_X$. -/
theorem qBinomPoly_symm {n k : ℕ} (hk : k ≤ n) : qBinomPoly n (n - k) = qBinomPoly n k := by
  have h1 := qBinomPoly_qfact_prod (n - k) k; rw [Nat.sub_add_cancel hk] at h1
  have h2 := qBinomPoly_qfact_prod k (n - k); rw [Nat.add_sub_of_le hk] at h2
  exact mul_left_cancel₀ (mul_ne_zero (prod_X_pow_sub_one_ne_zero _) (prod_X_pow_sub_one_ne_zero _))
    (by rw [← h1, h2]; ring)

/-- Specialization at $q = 1$: $\binom{n}{k}_1 = \binom{n}{k}$. -/
@[simp]
theorem qBinomPoly_eval_one (n k : ℕ) : (qBinomPoly n k).eval 1 = (Nat.choose n k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinomPoly]
  | succ n ih => cases k with
    | zero => simp [qBinomPoly]
    | succ d => rw [qBinomPoly, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
        ih (d + 1), ih d, Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- **Kottwitz--Ennola Twisted-Frobenius Evaluation at $X = -1$** (Grassmannian Lefschetz count). -/
theorem qBinomPoly_eval_neg_one (n k : ℕ) :
    (qBinomPoly n k).eval (-1) =
      if Even n ∧ Odd k then 0 else (Nat.choose (n / 2) (k / 2) : ℤ) := by
  have hd : ∀ a : ℕ, (a + a) / 2 = a ∧ (a + a + 1) / 2 = a ∧
      (2 * a + 1) / 2 = a ∧ (2 * a + 1 + 1) / 2 = a + 1 := fun _ ↦
    ⟨by omega, by omega, by omega, by omega⟩
  have hp : ∀ a : ℕ, Even (a + a) ∧ Odd (a + a + 1) ∧ Odd (2 * a + 1) ∧ Even (2 * a + 1 + 1) ∧
      ¬ Odd (a + a) ∧ ¬ Even (a + a + 1) ∧ ¬ Even (2 * a + 1) ∧ ¬ Odd (2 * a + 1 + 1) := fun a ↦
    ⟨⟨a, rfl⟩, ⟨a, by omega⟩, ⟨a, rfl⟩, ⟨a + 1, by omega⟩, Nat.not_odd_iff_even.mpr ⟨a, rfl⟩,
      Nat.not_even_iff_odd.mpr ⟨a, by omega⟩, Nat.not_even_iff_odd.mpr ⟨a, rfl⟩,
      Nat.not_odd_iff_even.mpr ⟨a + 1, by omega⟩⟩
  induction n generalizing k with
  | zero => cases k with | zero => simp [qBinomPoly] | succ d =>
      by_cases ho : Odd (d + 1)
      · simp [qBinomPoly, ho]
      · obtain ⟨_, _⟩ := Nat.not_odd_iff_even.mp ho
        simp [qBinomPoly, ho, Nat.choose_eq_zero_of_lt (by omega : 0 < (d + 1) / 2)]
  | succ n ih => cases k with | zero => simp [qBinomPoly] | succ d =>
      rw [qBinomPoly, eval_add, eval_mul, eval_pow, eval_X, ih (d + 1), ih d]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
        rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp [hp m, hp j, hd m, hd j,
          Even.neg_one_pow (⟨m - j, by omega⟩ : Even (m + m - (j + j)))]
      · simp [hp m, hp j, hd m, hd j]
      · by_cases hlt : 2 * m + 1 < j + j
        · simp [hp m, hp j, hd m, hd j, Nat.choose_eq_zero_of_lt (by omega : m < j)]
        · simp [hp m, hp j, hd m, hd j,
            Odd.neg_one_pow (⟨m - j, by omega⟩ : Odd (2 * m + 1 - (j + j)))]
      · simp only [(hp m).2.2.2.2.2.2.1, false_and, ↓reduceIte, (hp m).2.2.2.1,
          (hp j).2.2.2.2.2.2.2, and_false, (hd m).2.2.2, (hd m).2.2.1, (hd j).2.2.2, (hd j).2.2.1,
          Even.neg_one_pow (⟨m - j, by omega⟩ : Even (2 * m + 1 - (2 * j + 1))), one_mul,
          Nat.choose_succ_succ, Nat.cast_add]; ring

/-- **Cauchy--Gauss $q$-Binomial Generating Identity**. -/
theorem qBinomPoly_generating_prod (t : ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (1 + C (t ^ j) * X)) = ∑ k ∈ Finset.range (n + 1),
      C (t ^ (k * (k - 1) / 2) * Polynomial.aeval t (qBinomPoly n k)) * X ^ k := by
  induction n with
  | zero => simp [qBinomPoly]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul]
    ext d; rw [coeff_add, coeff_finset_sum, coeff_finset_sum, coeff_finset_sum]
    have hc : ∀ (c : ℂ) (r : ℕ), (C c * X ^ r).coeff d = if r = d then c else 0 := fun c r ↦ by
      rw [coeff_C_mul_X_pow]; simp [eq_comm]
    have hc2 : ∀ k, (C (t ^ (k * (k - 1) / 2) * Polynomial.aeval t (qBinomPoly n k)) * X ^ k *
        (C (t ^ n) * X)).coeff d = if k + 1 = d then
          t ^ (k * (k - 1) / 2 + n) * Polynomial.aeval t (qBinomPoly n k) else 0 := fun k ↦ by
      rw [show C (t ^ (k * (k - 1) / 2) * Polynomial.aeval t (qBinomPoly n k)) * X ^ k *
          (C (t ^ n) * X) = C (t ^ (k * (k - 1) / 2 + n) * Polynomial.aeval t (qBinomPoly n k)) *
          X ^ (k + 1) by simp only [pow_add, pow_succ, C_mul]; ring, hc]
    simp_rw [hc, hc2]; cases d with
    | zero => simp [qBinomPoly_boundaries.1]
    | succ k =>
      simp_rw [Nat.succ_inj, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
      by_cases hkn : k ≤ n
      · have hexp : k * (k - 1) / 2 + n = (k + 1) * k / 2 + (n - k) := by rw [choose2_succ]; omega
        by_cases hlt : k + 1 ≤ n
        · simp only [hkn, hlt, Nat.succ_le_succ hkn, ↓reduceIte, qBinomPoly, map_add, map_mul,
            map_pow, Polynomial.aeval_X, Nat.add_sub_cancel, hexp, pow_add]; ring
        · obtain rfl : k = n := by omega
          simp [qBinomPoly_boundaries.2.1, hexp]
      · simp [hkn, show ¬ (k + 1 ≤ n) by omega, show ¬ (k + 1 ≤ n + 1) by omega]

/-- Polynomial order $|\mathrm{GL}_n(\mathbb{F}_q)| = q^{n(n - 1)/2} \prod_{j = 1}^n (q^j - 1)$. -/
def glOrderPoly (n : ℕ) : ℤ[X] := X ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, (X ^ j - 1)

/-- Polynomial order $|\mathrm{U}_n(\mathbb{F}_q)| = q^{n(n - 1)/2} \prod (q^j - (-1)^j)$. -/
def unitaryOrderPoly (n : ℕ) : ℤ[X] :=
  X ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, (X ^ j - C ((-1 : ℤ) ^ j))

/-- Polynomial count $|\mathrm{Herm}_n(\mathbb{F}_{q^2} / \mathbb{F}_q)|$. -/
def hermitianOrbitPoly (n : ℕ) : ℤ[X] :=
  X ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, (X ^ j + C ((-1 : ℤ) ^ j))

/-- **Ennola Duality**: $|\mathrm{GL}_n(\mathbb{F}_{-X})| = (-1)^n |\mathrm{U}_n(\mathbb{F}_X)|$. -/
theorem glOrderPoly_comp_neg_eq_unitaryOrderPoly (n : ℕ) :
    (glOrderPoly n).comp (-X) = C ((-1 : ℤ) ^ n) * unitaryOrderPoly n := by
  rw [glOrderPoly, unitaryOrderPoly, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.prod_comp, neg_pow]
  have hsum : n * (n - 1) / 2 + ∑ j ∈ Finset.Icc 1 n, j = n * n := by
    induction n with | zero => rfl | succ d ih =>
      rw [Nat.add_sub_cancel, choose2_succ, show Finset.Icc 1 (d + 1) = insert (d + 1)
        (Finset.Icc 1 d) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; linarith
  have hprod : (∏ j ∈ Finset.Icc 1 n, ((X ^ j - (1 : ℤ[X])).comp (-X))) =
      C ((-1 : ℤ) ^ (∑ j ∈ Finset.Icc 1 n, j)) *
        ∏ j ∈ Finset.Icc 1 n, (X ^ j - C ((-1 : ℤ) ^ j)) := by
    rw [Finset.prod_congr rfl fun j _ ↦ show (X ^ j - (1 : ℤ[X])).comp (-X) =
        C ((-1 : ℤ) ^ j) * (X ^ j - C ((-1 : ℤ) ^ j)) by
        rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
          neg_pow, mul_sub, ← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one,
          show (-1 : ℤ[X]) ^ j = C ((-1 : ℤ) ^ j) by simp],
      Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have hsign : (-1 : ℤ[X]) ^ (n * (n - 1) / 2) * C ((-1 : ℤ) ^ (∑ j ∈ Finset.Icc 1 n, j)) =
      C ((-1 : ℤ) ^ n) := by
    rw [show (-1 : ℤ[X]) ^ (n * (n - 1) / 2) = C ((-1 : ℤ) ^ (n * (n - 1) / 2)) by simp,
      ← map_mul, ← pow_add, hsum]
    rcases Nat.even_or_odd n with h | h
    · rw [(h.mul_left n).neg_one_pow, h.neg_one_pow]
    · rw [(h.mul h).neg_one_pow, h.neg_one_pow]
  rw [hprod]; linear_combination (X ^ (n * (n - 1) / 2) *
    ∏ j ∈ Finset.Icc 1 n, (X ^ j - C ((-1 : ℤ) ^ j))) * hsign

/-- **Quadratic-Extension Hermitian-Orbit Factorization**. -/
theorem glOrderPoly_comp_sq_eq_unitary_mul_hermitian (n : ℕ) :
    (glOrderPoly n).comp (X ^ 2) = unitaryOrderPoly n * hermitianOrbitPoly n := by
  rw [glOrderPoly, unitaryOrderPoly, hermitianOrbitPoly, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.prod_comp, ← pow_mul, mul_comm 2, pow_mul, sq]
  have hprod : (∏ j ∈ Finset.Icc 1 n, (X ^ j - (1 : ℤ[X])).comp (X ^ 2)) =
      (∏ j ∈ Finset.Icc 1 n, (X ^ j - C ((-1 : ℤ) ^ j))) *
        (∏ j ∈ Finset.Icc 1 n, (X ^ j + C ((-1 : ℤ) ^ j))) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsq : C ((-1 : ℤ) ^ j) * C ((-1 : ℤ) ^ j) = (1 : ℤ[X]) := by
      rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
    rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      ← pow_mul, mul_comm 2 j, pow_mul, sq]; linear_combination hsq
  rw [hprod]; ring

/-- **Hyperspecial Elliptic Endoscopic Index Identity** (Kottwitz 1986) and $q \ge 2$ positivity. -/
theorem unitaryOrderPoly_add_eq_endoscopic_index (n₁ n₂ : ℕ) :
    unitaryOrderPoly (n₁ + n₂) = unitaryOrderPoly n₁ * unitaryOrderPoly n₂ *
      (C ((-1 : ℤ) ^ (n₁ * n₂)) * X ^ (n₁ * n₂) * (qBinomPoly (n₁ + n₂) n₁).comp (-X)) ∧
    (∀ q : ℕ, 2 ≤ q → 0 < (unitaryOrderPoly n₁).eval (q : ℤ) ∧
      0 < (glOrderPoly n₁).eval (q : ℤ)) := by
  refine ⟨?_, fun q hq ↦ ?_⟩
  · have hexp : (n₁ + n₂) * (n₁ + n₂ - 1) / 2 =
        n₁ * (n₁ - 1) / 2 + n₂ * (n₂ - 1) / 2 + n₁ * n₂ := by
      have h1 := two_mul_choose2 n₁; have h2 := two_mul_choose2 n₂
      have h12 := two_mul_choose2 (n₁ + n₂)
      cases n₁ with | zero => simp | succ a => cases n₂ with | zero => simp | succ b =>
        simp only [Nat.add_sub_cancel] at h1 h2 ⊢
        rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega] at h12 ⊢
        linarith [show (a + 1 + (b + 1)) * (a + b + 1) =
          (a + 1) * a + (b + 1) * b + 2 * ((a + 1) * (b + 1)) by ring]
    have hcomp := congrArg (fun p : ℤ[X] ↦ p.comp (-X)) (show glOrderPoly (n₁ + n₂) =
        glOrderPoly n₁ * glOrderPoly n₂ * (X ^ (n₁ * n₂) * qBinomPoly (n₁ + n₂) n₁) by
      rw [glOrderPoly, glOrderPoly, glOrderPoly, qBinomPoly_qfact_prod n₁ n₂, hexp, pow_add,
        pow_add]; ring)
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, glOrderPoly_comp_neg_eq_unitaryOrderPoly,
      glOrderPoly_comp_neg_eq_unitaryOrderPoly, glOrderPoly_comp_neg_eq_unitaryOrderPoly,
      show C ((-1 : ℤ) ^ (n₁ + n₂)) = C ((-1 : ℤ) ^ n₁) * C ((-1 : ℤ) ^ n₂) by
        rw [← map_mul, pow_add],
      show (-X : ℤ[X]) ^ (n₁ * n₂) = C ((-1 : ℤ) ^ (n₁ * n₂)) * X ^ (n₁ * n₂) by
        rw [neg_pow]; simp] at hcomp
    have hne : C ((-1 : ℤ) ^ n₁) * C ((-1 : ℤ) ^ n₂) ≠ (0 : ℤ[X]) := by
      rw [← map_mul, ← pow_add, ne_eq, C_eq_zero]; exact pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hne (by rw [hcomp]; ring)
  · have hqj : ∀ j ∈ Finset.Icc 1 n₁, (2 : ℤ) ≤ (q : ℤ) ^ j := fun j hj ↦ le_trans
      (by rw [pow_one]; omega : (2 : ℤ) ≤ (q : ℤ) ^ 1)
      (pow_le_pow_right₀ (by omega) (Finset.mem_Icc.mp hj).1)
    refine ⟨?_, ?_⟩ <;> [rw [unitaryOrderPoly]; rw [glOrderPoly]] <;>
      rw [eval_mul, eval_pow, eval_X, eval_prod] <;>
      refine mul_pos (pow_pos (by omega) _) (Finset.prod_pos fun j hj ↦ ?_)
    · rw [eval_sub, eval_pow, eval_X, eval_C]
      have : (-1 : ℤ) ^ j ≤ 1 := by rcases Nat.even_or_odd j with h | h <;> simp [h.neg_one_pow]
      linarith [hqj j hj]
    · rw [eval_sub, eval_pow, eval_X, eval_one]; linarith [hqj j hj]

/-- Unramified Satake parameter $z_{\mathrm{triv}}(k) = q^{n - 1 - 2k}$ of trivial rep. -/
def trivialUnitarySatakeParam {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : Fin (n / 2) → ℂˣ :=
  fun k ↦ Units.mk0 ((q : ℂ) ^ (n - 1 - 2 * k.1)) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))

/-- **Hyperspecial Double-Coset Volume**: $b_{\mathrm{inert}}^{(\eta)}(T_{n, k}^{(E_v)})$
evaluated at $z_{\mathrm{triv}}$ yields $\eta^k \binom{n}{k}_{q^2}$. -/
theorem inertGLHeckeGen_trivialUnitarySatakeParam_eval {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) (η : ℂˣ) :
    unitarySatakeEvalHom (trivialUnitarySatakeParam hq n)
        (inertBaseChangeHom n η (inertGLHeckeGen q n k)) =
      (η : ℂ) ^ k * (((qBinomPoly n k).eval ((q : ℤ) ^ 2) : ℤ) : ℂ) := by
  by_cases hlt : n < k
  · rw [inertGLHeckeGen, (glHeckeGen_zero_and_of_gt (q ^ 2) n).2 hlt, map_zero, map_zero,
      qBinomPoly_boundaries.2.2 hlt, eval_zero, Int.cast_zero, mul_zero]
  have hk : k ≤ n := Nat.le_of_not_lt hlt
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q2 : ℂ := (q : ℂ) ^ 2
  let fac (m j : ℕ) : ℂ[X] := 1 - C ((η : ℂ) * (q : ℂ) ^ (-((m - 1 : ℕ) : ℤ)) * q2 ^ j) * X
  have htriv : ∀ m : ℕ, unramifiedSatakeInvPoly
      (fun i : Fin m ↦ (inertTwistedSatakeTuple η (trivialUnitarySatakeParam hq m) i : ℂ)) =
      ∏ j ∈ Finset.range m, fac m j := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | m
      · simp [unramifiedSatakeInvPoly_inertTwistedSatakeTuple]
      · simp [unramifiedSatakeInvPoly_inertTwistedSatakeTuple, fac, show Odd 1 from ⟨0, rfl⟩]
      · rw [unramifiedSatakeInvPoly_inertTwistedSatakeTuple]
        have hL : (∏ r : Fin ((m + 2) / 2),
              (1 - C ((η * trivialUnitarySatakeParam hq (m + 2) r : ℂˣ) : ℂ) * X) *
              (1 - C ((η * (trivialUnitarySatakeParam hq (m + 2) r)⁻¹ : ℂˣ) : ℂ) * X)) =
            ((1 - C ((η : ℂ) * (q : ℂ) ^ (m + 1)) * X) *
              (1 - C ((η : ℂ) * ((q : ℂ) ^ (m + 1))⁻¹) * X)) *
            (∏ r : Fin (m / 2), (1 - C ((η * trivialUnitarySatakeParam hq m r : ℂˣ) : ℂ) * X) *
              (1 - C ((η * (trivialUnitarySatakeParam hq m r)⁻¹ : ℂˣ) : ℂ) * X)) := by
          rw [← Equiv.prod_comp (finCongr (by omega : m / 2 + 1 = (m + 2) / 2)), Fin.prod_univ_succ]
          exact congrArg₂ (· * ·) (by simp [trivialUnitarySatakeParam])
            (Finset.prod_congr rfl fun r _ ↦ by
              simp [trivialUnitarySatakeParam, show m + 1 - 2 * (r.1 + 1) = m - 1 - 2 * r.1 by
                omega])
        have hR : (∏ j ∈ Finset.range (m + 2), fac (m + 2) j) =
            ((1 - C ((η : ℂ) * (q : ℂ) ^ (m + 1)) * X) *
              (1 - C ((η : ℂ) * ((q : ℂ) ^ (m + 1))⁻¹) * X)) *
            ∏ j ∈ Finset.range m, fac m j := by
          rw [Finset.prod_range_succ, Finset.prod_range_succ']; dsimp only [fac, q2]
          have h0 : (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * ((q : ℂ) ^ 2) ^ 0 =
              ((q : ℂ) ^ (m + 1))⁻¹ := by rw [pow_zero, mul_one, zpow_neg, zpow_natCast]
          have ht : (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * ((q : ℂ) ^ 2) ^ (m + 1) =
              (q : ℂ) ^ (m + 1) := by
            rw [← pow_mul, ← zpow_natCast (q : ℂ), ← zpow_add₀ hqC,
              show -((m + 1 : ℕ) : ℤ) + ((2 * (m + 1) : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by omega,
              zpow_natCast]
          have hmid : ∀ j ∈ Finset.range m, (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * ((q : ℂ) ^ 2) ^ (j + 1)
              = (q : ℂ) ^ (-((m - 1 : ℕ) : ℤ)) * ((q : ℂ) ^ 2) ^ j := fun j hj ↦ by
            have hm1 : 1 ≤ m := by have hjm := Finset.mem_range.mp hj; omega
            rw [← pow_mul, ← pow_mul, ← zpow_natCast (q : ℂ), ← zpow_natCast (q : ℂ),
              ← zpow_add₀ hqC, ← zpow_add₀ hqC]; congr 1; omega
          simp only [show m + 2 - 1 = m + 1 by omega, mul_assoc, h0, ht]
          rw [Finset.prod_congr rfl fun j hj ↦ by rw [hmid j hj]]; ring
        change (∏ r : Fin ((m + 2) / 2), _) * (if Odd (m + 2) then 1 - C (η : ℂ) * X else 1) = _
        rw [hL, hR]; simp only [show Odd (m + 2) ↔ Odd m from
          ⟨fun ⟨j, _⟩ ↦ ⟨j - 1, by omega⟩, fun ⟨j, _⟩ ↦ ⟨j + 1, by omega⟩⟩]
        rw [mul_assoc, ← unramifiedSatakeInvPoly_inertTwistedSatakeTuple, ih m (by omega)]
  let c : ℂ := (q : ℂ) ^ (-((n - 1 : ℕ) : ℤ))
  have hgen := congrArg (fun P : ℂ[X] ↦ (P.comp (C (-(η : ℂ) * c) * X)).coeff k)
    (qBinomPoly_generating_prod q2 n)
  rw [Polynomial.prod_comp, Polynomial.sum_comp, coeff_finset_sum] at hgen
  have hLHS : (∏ j ∈ Finset.range n, (1 + C (q2 ^ j) * X).comp (C (-(η : ℂ) * c) * X)) =
      unramifiedSatakeInvPoly (fun i : Fin n ↦
        (inertTwistedSatakeTuple η (trivialUnitarySatakeParam hq n) i : ℂ)) := by
    rw [htriv n]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [fac, c, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← C_mul]
    rw [show q2 ^ j * -(η : ℂ) * (q : ℂ) ^ (-((n - 1 : ℕ) : ℤ)) =
      -((η : ℂ) * (q : ℂ) ^ (-((n - 1 : ℕ) : ℤ)) * q2 ^ j) by ring, map_neg]; ring
  rw [hLHS, coeff_unramifiedSatakeInvPoly] at hgen
  have hterm : ∀ r : ℕ, ((C (q2 ^ (r * (r - 1) / 2) * Polynomial.aeval q2 (qBinomPoly n r)) *
      X ^ r).comp (C (-(η : ℂ) * c) * X)).coeff k = if r = k then
      (q2 ^ (r * (r - 1) / 2) * Polynomial.aeval q2 (qBinomPoly n r)) * (-(η : ℂ) * c) ^ r
      else 0 := fun r ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]; simp [eq_comm]
  simp_rw [hterm] at hgen; rw [Finset.sum_ite_eq'] at hgen
  simp only [Finset.mem_range, Nat.lt_succ_of_le hk, ↓reduceIte,
    show Polynomial.aeval q2 (qBinomPoly n k) = (((qBinomPoly n k).eval ((q : ℤ) ^ 2) : ℤ) : ℂ) by
      dsimp only [q2]; rw [show ((q : ℂ) ^ 2) = (((q : ℤ) ^ 2 : ℤ) : ℂ) by push_cast; rfl,
        Polynomial.aeval_def, Polynomial.eval₂_at_intCast, eq_intCast]; simp] at hgen
  have hesymm : MvPolynomial.aeval (fun i : Fin n ↦
      (inertTwistedSatakeTuple η (trivialUnitarySatakeParam hq n) i : ℂ)) (esymm (Fin n) ℂ k) =
      (η : ℂ) ^ k * (q : ℂ) ^ (-((k * (n - k) : ℕ) : ℤ)) *
        (((qBinomPoly n k).eval ((q : ℤ) ^ 2) : ℤ) : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0))
    rw [hgen]; dsimp only [c, q2]
    rw [mul_pow, neg_pow, ← pow_mul, two_mul_choose2 k, ← zpow_natCast (q : ℂ),
      ← zpow_natCast ((q : ℂ) ^ (-((n - 1 : ℕ) : ℤ))), ← zpow_mul]
    have hpow : (q : ℂ) ^ ((k * (k - 1) : ℕ) : ℤ) * (q : ℂ) ^ (-((n - 1 : ℕ) : ℤ) * (k : ℤ)) =
        (q : ℂ) ^ (-((k * (n - k) : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hqC]; congr 1; cases k with | zero => simp | succ d =>
        rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk,
          Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    linear_combination ((-1 : ℂ) ^ k * (η : ℂ) ^ k *
      (((qBinomPoly n k).eval ((q : ℤ) ^ 2) : ℤ) : ℂ)) * hpow
  rw [unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_inertGLHeckeGen q n k, hesymm]
  have hq1 : (q : ℂ) ^ (k * (n - k)) * (q : ℂ) ^ (-((k * (n - k) : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast (q : ℂ), ← zpow_add₀ hqC, add_neg_cancel, zpow_zero]
  linear_combination ((η : ℂ) ^ k * (((qBinomPoly n k).eval ((q : ℤ) ^ 2) : ℤ) : ℂ)) * hq1

/-- **Spherical Unit Compatibility under Inert Base Change**: $1 \in \mathcal{H}^{\mathrm{sph}}
(\mathrm{GL}_n)$ transfers to $1$ under `inertBaseChangeHom`, to $1 \otimes 1$ under endoscopic
and parabolic descent, and evaluates to $1$ at every unitary Satake parameter $z$. -/
theorem inertBaseChangeHom_unit_transfers (n n₁ n₂ r n₀ : ℕ) (η : ℂˣ) :
    inertBaseChangeHom n η 1 = 1 ∧
    endoscopicHeckeTransfer n₁ n₂ (inertBaseChangeHom (n₁ + n₂) η 1) =
      (1 : UnitarySatakeAlg n₁) ⊗ₜ[ℂ] (1 : UnitarySatakeAlg n₂) ∧
    unitaryParabolicDescent r n₀ (inertBaseChangeHom (2 * r + n₀) η 1) =
      (1 : GLSatakeAlg r) ⊗ₜ[ℂ] (1 : UnitarySatakeAlg n₀) ∧
    (∀ z : Fin (n / 2) → ℂˣ, unitarySatakeEvalHom z (inertBaseChangeHom n η 1) = 1) :=
  ⟨map_one _, by rw [map_one, map_one]; rfl, by rw [map_one, map_one]; rfl,
    fun _ ↦ by rw [map_one, map_one]⟩

/-- **Alternating $\kappa$-Orbital Stabilization**: for a finite $2$-torsion abelian group
$A \simeq \alpha$, $O_{x_0}(g)$ splits into $\mathrm{SO}_1^{\mathrm{endo}}(g)$ plus the proper
endoscopic sum over $\kappa \neq 1$; vanishing of $\kappa \neq 1$ terms forces constancy. -/
theorem inertHecke_kappaOrbital_stabilization {n : ℕ} {α A : Type*}
    [Fintype α] [CommGroup A] [Finite A] (h2 : ∀ a : A, a ^ 2 = 1) (e : α ≃ A)
    (O : α → UnitarySatakeAlg n → ℂ) (SO_endo : (A →* ℤˣ) → UnitarySatakeAlg n → ℂ)
    (hmatch : ∀ κ g, signKappaOrbitSum e (fun x ↦ O x g) κ = SO_endo κ g) :
    (∀ (x₀ : α) (g : UnitarySatakeAlg n),
      O x₀ g = (Nat.card (A →* ℤˣ) : ℂ)⁻¹ * (SO_endo 1 g +
        ∑ᶠ (κ : A →* ℤˣ) (_ : κ ≠ 1), (((κ (e x₀) : ℤˣ) : ℤ) : ℂ) * SO_endo κ g)) ∧
    (∀ g : UnitarySatakeAlg n, (∀ κ : A →* ℤˣ, κ ≠ 1 → SO_endo κ g = 0) →
      (∀ x₀ : α, O x₀ g = (Nat.card (A →* ℤˣ) : ℂ)⁻¹ * SO_endo 1 g) ∧
      (∀ x₁ x₂ : α, O x₁ g = O x₂ g)) := by
  classical
  let ft : Fintype (A →* ℤˣ) :=
    @Fintype.ofFinite (A →* ℤˣ) (Finite.of_injective DFunLike.coe DFunLike.coe_injective)
  have hdec : ∀ (x₀ : α) (g : UnitarySatakeAlg n), O x₀ g = (Nat.card (A →* ℤˣ) : ℂ)⁻¹ *
      (SO_endo 1 g + ∑ᶠ (κ : A →* ℤˣ) (_ : κ ≠ 1), (((κ (e x₀) : ℤˣ) : ℤ) : ℂ) * SO_endo κ g) :=
    fun x₀ g ↦ by
    rw [@Nat.card_eq_fintype_card (A →* ℤˣ) ft,
      ← @endoscopicFundamentalLemma_fourier_recovery n α A _ _ _ ft h2 e O SO_endo hmatch x₀ g]
    congr 1; rw [← Finset.add_sum_erase (@Finset.univ (A →* ℤˣ) ft)
      (fun κ : A →* ℤˣ ↦ (((κ (e x₀) : ℤˣ) : ℤ) : ℂ) * SO_endo κ g) (@Finset.mem_univ _ ft 1)]
    simp only [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]; congr 1
    rw [finsum_eq_sum_of_support_subset _ (s := (@Finset.univ (A →* ℤˣ) ft).erase 1)
      (fun κ hκ ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h1 ↦ hκ (by simp [h1]), @Finset.mem_univ _ ft κ⟩))]
    exact Finset.sum_congr rfl fun κ hκ ↦ by simp [Finset.ne_of_mem_erase hκ]
  refine ⟨hdec, fun g hvan ↦ ?_⟩
  have hconst : ∀ x₀ : α, O x₀ g = (Nat.card (A →* ℤˣ) : ℂ)⁻¹ * SO_endo 1 g := fun x₀ ↦ by
    rw [hdec x₀ g, finsum_eq_zero_of_forall_eq_zero fun κ ↦ by
      by_cases hκ : κ = 1 <;> simp [hκ, hvan], add_zero]
  exact ⟨hconst, fun x₁ x₂ ↦ (hconst x₁).trans (hconst x₂).symm⟩

/-- **Endoscopic Hecke Transfer of Inert Base-Change Power Sums** with Kottwitz--Labesse parity
signs (algebra identity and block Satake evaluation). -/
theorem endoscopicHeckeTransfer_inertBaseChangeHom_glSatakePowerSum (n₁ n₂ m : ℕ) (η : ℂˣ) :
    endoscopicHeckeTransfer n₁ n₂
        (inertBaseChangeHom (n₁ + n₂) η (glSatakePowerSum (n₁ + n₂) m)) =
      inertBaseChangeHom n₁ (η * endoscopicParitySignComplex (n₁ + n₂) n₁)
          (glSatakePowerSum n₁ m) ⊗ₜ[ℂ] (1 : UnitarySatakeAlg n₂) +
        (1 : UnitarySatakeAlg n₁) ⊗ₜ[ℂ]
          inertBaseChangeHom n₂ (η * endoscopicParitySignComplex (n₁ + n₂) n₂)
            (glSatakePowerSum n₂ m) ∧
    ∀ (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ),
      unitarySatakeBlockEvalHom z₁ z₂ (endoscopicHeckeTransfer n₁ n₂
        (inertBaseChangeHom (n₁ + n₂) η (glSatakePowerSum (n₁ + n₂) m))) =
      ((η * endoscopicParitySignComplex (n₁ + n₂) n₁ : ℂˣ) : ℂ) ^ m *
        ((∑ k : Fin (n₁ / 2), ((z₁ k : ℂ) ^ m + ((z₁ k : ℂ)⁻¹) ^ m)) + ((n₁ % 2 : ℕ) : ℂ)) +
      ((η * endoscopicParitySignComplex (n₁ + n₂) n₂ : ℂˣ) : ℂ) ^ m *
        ((∑ k : Fin (n₂ / 2), ((z₂ k : ℂ) ^ m + ((z₂ k : ℂ)⁻¹) ^ m)) + ((n₂ % 2 : ℕ) : ℂ)) := by
  have halg := AlgHom.congr_fun (endoscopicHeckeTransfer_comp_inertBaseChangeHom n₁ n₂ η)
    (glSatakePowerSum (n₁ + n₂) m)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, glParabolicDescent_glSatakePowerSum, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one] at halg
  exact ⟨halg, fun z₁ z₂ ↦ by
    rw [halg, map_add, unitarySatakeBlockEvalHom_tmul, unitarySatakeBlockEvalHom_tmul, map_one,
      map_one, mul_one, one_mul, unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum,
      unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum]⟩

end KottwitzUnitAndParahoricStabilization

/-! ### 4. Inert Palindromic Characterization, Product Transfer & Local Character Identities -/

section PalindromicProductAndCharacterIdentities

/-- **$\eta$-Palindromic Inverse Satake Polynomial**: $c_{n - k} = (-\eta)^n c_k$ ($k \le n$). -/
def IsEtaPalindromicInvPoly (n : ℕ) (η : ℂˣ) (α : Fin n → ℂˣ) : Prop :=
  ∀ k ≤ n, (unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ))).coeff (n - k) =
    (-(η : ℂ)) ^ n * (unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ))).coeff k

/-- Surjectivity of `inertBaseChangeHom n η` for every unit $\eta \in \mathbb{C}^\times$. -/
theorem inertBaseChangeHom_surjective_of_unit (n : ℕ) (η : ℂˣ) :
    Function.Surjective (inertBaseChangeHom n η) := by
  have hcomp : inertBaseChangeHom n η =
      (inertBaseChangeHom n 1).comp (glDetShiftAut n η).toAlgHom := by
    rw [← inertBaseChangeStdHom_eq_one n]; exact (inertBaseChangeHom_signTwist_compat 1 n 0 η).1
  rw [hcomp]
  exact (inertBaseChangeHom_surjective n (one_pow 2)).comp (glDetShiftAut n η).surjective

private lemma multiset_map_finset_sum {α β ι : Type*} (f : α → β) (s : Finset ι)
    (g : ι → Multiset α) : (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, Multiset.map_add, ih]
private lemma multiset_prod_finset_sum {M ι : Type*} [CommMonoid M] (s : Finset ι)
    (g : ι → Multiset M) : (∑ i ∈ s, g i).prod = ∏ i ∈ s, (g i).prod := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.prod_insert hat, Multiset.prod_add, ih]
private lemma exists_unit_pair_decomp :
    ∀ (n : ℕ) (T : Multiset ℂˣ), Multiset.card T = n → T.map Inv.inv = T → T.prod = 1 →
      ∃ z : Fin (n / 2) → ℂˣ, T = (∑ k : Fin (n / 2), (z k ::ₘ (z k)⁻¹ ::ₘ 0)) +
        if Odd n then (1 : ℂˣ) ::ₘ 0 else 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard hinv hprod; rcases n with _ | _ | m
    · rw [Multiset.card_eq_zero] at hcard; subst hcard; exact ⟨Fin.elim0, by simp⟩
    · obtain ⟨u, rfl⟩ := Multiset.card_eq_one.mp hcard
      simp only [Multiset.prod_singleton] at hprod; subst hprod
      exact ⟨Fin.elim0, by simp [show Odd 1 from ⟨0, rfl⟩]⟩
    · have hstep : ∀ u : ℂˣ, (u ::ₘ u⁻¹ ::ₘ 0) ≤ T → ∃ z : Fin ((m + 2) / 2) → ℂˣ,
          T = (∑ k : Fin ((m + 2) / 2), (z k ::ₘ (z k)⁻¹ ::ₘ 0)) +
            if Odd (m + 2) then (1 : ℂˣ) ::ₘ 0 else 0 := fun u hle ↦ by
        obtain ⟨T', hT'⟩ := Multiset.le_iff_exists_add.mp hle
        have hc' : Multiset.card T' = m := by
          have := congrArg Multiset.card hT'; simp at this; omega
        have hinv' : T'.map Inv.inv = T' := by
          have hmap := congrArg (Multiset.map Inv.inv) hT'
          rw [hinv, Multiset.map_add, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
            inv_inv, Multiset.cons_swap u⁻¹ u 0] at hmap
          exact add_left_cancel (hT'.symm.trans hmap).symm
        have hprod' : T'.prod = 1 := by
          have hp := congrArg Multiset.prod hT'
          rw [hprod, Multiset.prod_add, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_zero,
            mul_one, mul_inv_cancel, one_mul] at hp; exact hp.symm
        obtain ⟨z', hz'⟩ := ih m (by omega) T' hc' hinv' hprod'
        let e : Fin ((m + 2) / 2) ≃ Fin (m / 2 + 1) := finCongr (by omega)
        let f : Fin (m / 2 + 1) → ℂˣ := Fin.cases u z'
        refine ⟨fun k ↦ f (e k), ?_⟩
        rw [Equiv.sum_comp e (fun j : Fin (m / 2 + 1) ↦ (f j ::ₘ (f j)⁻¹ ::ₘ 0)),
          Fin.sum_univ_succ]; simp only [f, Fin.cases_zero, Fin.cases_succ,
            show Odd (m + 2) ↔ Odd m from ⟨fun ⟨k, _⟩ ↦ ⟨k - 1, by omega⟩,
              fun ⟨k, _⟩ ↦ ⟨k + 1, by omega⟩⟩]
        rw [hT', hz', add_assoc]
      by_cases hne : ∃ u ∈ T, u ≠ u⁻¹
      · obtain ⟨u, huT, hun⟩ := hne
        have hmem : u⁻¹ ∈ T.erase u := (Multiset.mem_erase_of_ne hun.symm).mpr
          (by rw [← hinv]; exact Multiset.mem_map.mpr ⟨u, huT, rfl⟩)
        exact hstep u (Multiset.le_iff_exists_add.mpr ⟨(T.erase u).erase u⁻¹, by
          rw [Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.cons_erase hmem,
            Multiset.cons_erase huT]⟩)
      · have hpm : ∀ u ∈ T, u = (1 : ℂˣ) ∨ u = (-1 : ℂˣ) := fun u hu ↦ by
          have huinv : u = u⁻¹ := by by_contra h; exact hne ⟨u, hu, h⟩
          exact (sq_eq_one_iff.mp (by rw [sq, ← Units.val_mul]; nth_rw 2 [huinv]; simp)).imp
            Units.ext Units.ext
        by_cases h1 : 2 ≤ T.count (1 : ℂˣ)
        · exact hstep 1 (Multiset.le_iff_count.mpr fun x ↦ by
            rw [inv_one]; by_cases hx : x = 1 <;> simp [hx, h1])
        · by_cases hm1 : 2 ≤ T.count (-1 : ℂˣ)
          · exact hstep (-1) (Multiset.le_iff_count.mpr fun x ↦ by
              rw [show (-1 : ℂˣ)⁻¹ = -1 by ext; norm_num]; by_cases hx : x = -1 <;> simp [hx, hm1])
          · exfalso
            have hne1 : (-1 : ℂˣ) ≠ 1 := fun h ↦ by have := congrArg Units.val h; norm_num at this
            have hc2 : ∀ S : Multiset ℂˣ, (∀ u ∈ S, u = 1 ∨ u = -1) →
                Multiset.card S = S.count 1 + S.count (-1) := fun S hS ↦ by
              induction S using Multiset.induction_on with
              | empty => simp
              | cons a s ihs =>
                rcases hS a (Multiset.mem_cons_self a s) with rfl | rfl <;>
                  simp [hne1, hne1.symm, ihs fun u hu ↦ hS u (Multiset.mem_cons_of_mem hu)] <;>
                  omega
            have _ := hc2 T hpm
            have hm : (1 : ℂˣ) ∈ T := Multiset.count_pos.mp (by omega)
            have hmm : (-1 : ℂˣ) ∈ T.erase 1 :=
              (Multiset.mem_erase_of_ne hne1).mpr (Multiset.count_pos.mp (by omega))
            have hT2 : T = (1 : ℂˣ) ::ₘ (-1 : ℂˣ) ::ₘ 0 := by
              rw [← Multiset.cons_erase hm, ← Multiset.cons_erase hmm,
                show (T.erase 1).erase (-1) = 0 by rw [← Multiset.card_eq_zero,
                  Multiset.card_erase_of_mem hmm, Multiset.card_erase_of_mem hm,
                  Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega]
            rw [hT2] at hprod; simp [hne1] at hprod

/-- **Exact Palindromic Characterization of Inert Unramified Base-Change Images** (4-way
equivalence for all $n \in \mathbb{N}$ and $\eta^2 = 1$). -/
theorem exists_inertTwistedSatakeTuple_iff_palindromic {n : ℕ} {η : ℂˣ} (hη : η ^ 2 = 1)
    (α : Fin n → ℂˣ) :
    let P1 := ∃ z : Fin (n / 2) → ℂˣ, unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ)) =
      unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ))
    let P2 := ∃ z : Fin (n / 2) → ℂˣ,
      glSatakeEvalHom α = (unitarySatakeEvalHom z).comp (inertBaseChangeHom n η)
    let P3 := unramifiedSatakeInvPoly (fun i ↦ (((α i)⁻¹ : ℂˣ) : ℂ)) =
      unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ)) ∧ (∏ i : Fin n, (α i : ℂ)) = (η : ℂ) ^ n
    (P1 ↔ P2) ∧ (P1 ↔ P3) ∧ (P3 ↔ IsEtaPalindromicInvPoly n η α) := by
  intro P1 P2 P3
  have hrec : ∀ k ≤ n, (unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ))).coeff (n - k) =
      (-1 : ℂ) ^ n * (∏ i : Fin n, (α i : ℂ)) *
        (unramifiedSatakeInvPoly (fun i ↦ (((α i)⁻¹ : ℂˣ) : ℂ))).coeff k := fun k hk ↦ by
    have hcg := congrArg (glSatakeEvalHom α) (glSatakeContragredient_glHeckeGen 1 hk)
    rw [glSatakeEvalHom_contragredient, map_mul, (glSatakeEvalHom_glHeckeDetUnit 1 n α).2,
      glSatakeEvalHom_glHeckeGen, glSatakeEvalHom_glHeckeGen,
      sphericalHeckeScalar_eq_cpow_mul_sign_coeff, sphericalHeckeScalar_eq_cpow_mul_sign_coeff]
      at hcg
    simp only [Nat.cast_one, Complex.one_cpow, one_mul] at hcg
    have hinv : (∏ i : Fin n, (α i : ℂ)) * (∏ i : Fin n, (α i : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (α i).ne_zero)
    have hs1 : (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hs2 : (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ (n - k) = 1 := by rw [← mul_pow]; norm_num
    linear_combination -((-1 : ℂ) ^ (n - k) * (∏ i : Fin n, (α i : ℂ))) * hcg +
      ((∏ i : Fin n, (α i : ℂ)) *
        (unramifiedSatakeInvPoly (fun i ↦ (((α i)⁻¹ : ℂˣ) : ℂ))).coeff k) * hs1 -
      ((unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ))).coeff (n - k) *
        ((∏ i : Fin n, (α i : ℂ)) * (∏ i : Fin n, (α i : ℂ))⁻¹)) * hs2 -
      (unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ))).coeff (n - k) * hinv
  have h12 : P1 ↔ P2 := ⟨fun ⟨z, hz⟩ ↦ by
      obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
        ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hz)
      exact ⟨z, ((glSatakeEvalHom_eq_iff_exists_perm α (inertTwistedSatakeTuple η z)).mpr
        ⟨σ, funext fun i ↦ Units.ext (congrFun hσ i)⟩).trans
        (inertBaseChangeHom_satakeEquivariance n 0 η z).1.symm⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by
      ext k; rw [coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly]; congr 1
      simpa only [AlgHom.comp_apply, glSatakeEvalHom_glSatakeEsymm,
        unitarySatakeEvalHom_inertBaseChangeHom] using AlgHom.congr_fun hz (glSatakeEsymm n k)⟩⟩
  have h13 : P1 ↔ P3 := ⟨fun h1 ↦ by
      obtain ⟨z, hz⟩ := h12.mp h1; refine ⟨?_, ?_⟩
      · ext k; rw [coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly]; congr 1
        have hcg := AlgHom.congr_fun hz (glSatakeContragredient n (glSatakeEsymm n k))
        have h0 := AlgHom.congr_fun hz (glSatakeEsymm n k)
        rw [glSatakeEvalHom_contragredient, glSatakeEvalHom_glSatakeEsymm, AlgHom.comp_apply,
          inertBaseChangeHom_contragredient hη] at hcg
        rw [glSatakeEvalHom_glSatakeEsymm, AlgHom.comp_apply] at h0; exact hcg.trans h0.symm
      · have hdet := AlgHom.congr_fun hz (inertGLHeckeGen 1 n n)
        rw [glSatakeEvalHom_inertGLHeckeGen, Nat.sub_self, mul_zero, pow_zero, one_mul,
          aeval_esymm_fin_self, AlgHom.comp_apply,
          (inertBaseChangeHom_inertGLHeckeGen_low 1 n hη z).2.2, AlgHom.commutes] at hdet
        exact hdet,
    fun ⟨hself, hdet⟩ ↦ by
      obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
        ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hself)
      let S : Multiset ℂˣ := (Finset.univ : Finset (Fin n)).val.map α
      have hα_inv : S.map Inv.inv = S := by
        have hmapU : (Finset.univ : Finset (Fin n)).val.map σ =
            (Finset.univ : Finset (Fin n)).val := by
          have h := Finset.map_univ_equiv σ; rw [← Finset.val_inj, Finset.map_val] at h; exact h
        change (Finset.univ.val.map α).map Inv.inv = _; rw [Multiset.map_map]
        change Finset.univ.val.map (fun i ↦ (α i)⁻¹) = _
        rw [show (fun i ↦ (α i)⁻¹) = α ∘ σ from funext fun i ↦ Units.ext (congrFun hσ i),
          ← Multiset.map_map, hmapU]
      have hTinv : (S.map (η * ·)).map Inv.inv = S.map (η * ·) := by
        rw [Multiset.map_map, show (Inv.inv ∘ (η * ·) : ℂˣ → ℂˣ) = (η * ·) ∘ Inv.inv from
          funext fun u ↦ by dsimp; rw [mul_inv_rev, mul_comm,
            inv_eq_of_mul_eq_one_right (by simpa [sq] using hη)], ← Multiset.map_map, hα_inv]
      have hTprod : (S.map (η * ·)).prod = 1 := by
        have hSp : S.prod = η ^ n := Units.ext (by
          rw [Units.val_pow_eq_pow_val, ← hdet, Finset.prod_eq_multiset_prod]
          exact (map_multiset_prod (Units.coeHom ℂ) S).trans (by simp [S]; rfl))
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
          show Multiset.card S = n by simp [S], hSp, ← pow_add, ← two_mul, pow_mul, hη, one_pow]
      obtain ⟨z, hz⟩ := exists_unit_pair_decomp n (S.map (η * ·)) (by simp [S]) hTinv hTprod
      refine ⟨z, ?_⟩
      have hS_eq : S = (∑ k : Fin (n / 2), ((η * z k) ::ₘ (η * (z k)⁻¹) ::ₘ 0)) +
          if Odd n then η ::ₘ 0 else 0 := by
        have hback := congrArg (Multiset.map (η * ·)) hz
        rw [Multiset.map_map, show ((η * ·) ∘ (η * ·) : ℂˣ → ℂˣ) = id from funext fun u ↦ by
          simp [← mul_assoc, ← sq, hη], Multiset.map_id, Multiset.map_add,
          multiset_map_finset_sum] at hback
        rw [hback]; congr 1; split_ifs <;> simp
      have hpol := congrArg (fun M : Multiset ℂˣ ↦
        (M.map fun u : ℂˣ ↦ 1 - C (u : ℂ) * X).prod) hS_eq
      rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_inertTwistedSatakeTuple,
        ← show (S.map fun u : ℂˣ ↦ 1 - C (u : ℂ) * X).prod = ∏ i : Fin n, (1 - C (α i : ℂ) * X) by
          rw [Finset.prod_eq_multiset_prod]; simp [S]; rfl,
        hpol, Multiset.map_add, Multiset.prod_add, multiset_map_finset_sum,
        multiset_prod_finset_sum]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ ↦ by simp) (by split_ifs <;> simp)⟩
  refine ⟨h12, h13, ⟨fun ⟨hself, hdet⟩ k hk ↦ by rw [hrec k hk, hself, hdet, ← mul_pow,
    neg_one_mul], fun hpal ↦ ?_⟩⟩
  have hdet : (∏ i : Fin n, (α i : ℂ)) = (η : ℂ) ^ n := by
    have h0 := hpal 0 (Nat.zero_le n)
    rw [Nat.sub_zero, coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly, pow_zero,
      show MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ)) (esymm (Fin n) ℂ 0) = 1 by simp [esymm],
      aeval_esymm_fin_self, mul_one, mul_one, neg_pow (η : ℂ) n] at h0
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) h0
  refine ⟨?_, hdet⟩; ext k; by_cases hk : k ≤ n
  · have hk1 := hrec k hk; rw [hdet, ← mul_pow, neg_one_mul] at hk1
    exact mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr η.ne_zero)) (hk1.symm.trans (hpal k hk))
  · rw [coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly, esymm,
      Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)]; simp

/-- **Hyperoctahedral Weyl-Orbit Separation for $\mathrm{U}_n$**. -/
theorem unitarySatakeEvalHom_eq_iff_exists_signedPerm {n : ℕ}
    (z₁ z₂ : Fin (n / 2) → ℂˣ) (η : ℂˣ) :
    (unitarySatakeEvalHom z₁ = unitarySatakeEvalHom z₂ ↔
      ∃ (σ : Equiv.Perm (Fin (n / 2))) (ε : Fin (n / 2) → Bool),
        ∀ k : Fin (n / 2), z₁ k = if ε k then (z₂ (σ k))⁻¹ else z₂ (σ k)) ∧
    ((unitarySatakeEvalHom z₁).comp (inertBaseChangeHom n η) =
        (unitarySatakeEvalHom z₂).comp (inertBaseChangeHom n η) ↔
      unitarySatakeEvalHom z₁ = unitarySatakeEvalHom z₂) := by
  have hcomp : ∀ u : ℂˣ, (unitarySatakeEvalHom z₁).comp (inertBaseChangeHom n u) =
        (unitarySatakeEvalHom z₂).comp (inertBaseChangeHom n u) ↔
      unitarySatakeEvalHom z₁ = unitarySatakeEvalHom z₂ := fun u ↦
    ⟨fun h ↦ AlgHom.ext fun g ↦ by
      obtain ⟨f, rfl⟩ := inertBaseChangeHom_surjective_of_unit n u g; exact AlgHom.congr_fun h f,
      fun h ↦ by rw [h]⟩
  refine ⟨⟨fun h ↦ ?_, fun ⟨σ, ε, hσε⟩ ↦ ?_⟩, hcomp η⟩
  · have hpoly : unramifiedSatakeInvPoly (fun k : Fin (n / 2) ↦ (z₁ k : ℂ) + (z₁ k : ℂ)⁻¹) =
        unramifiedSatakeInvPoly (fun k : Fin (n / 2) ↦ (z₂ k : ℂ) + (z₂ k : ℂ)⁻¹) := by
      ext r; rw [coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly]; congr 1
      simpa only [unitarySatakeEvalHom_inertUnitaryTraceEsymm] using
        AlgHom.congr_fun h (inertUnitaryTraceEsymm n r)
    obtain ⟨σ, hσ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
      ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hpoly)
    have hpair : ∀ k : Fin (n / 2), z₁ k = z₂ (σ k) ∨ z₁ k = (z₂ (σ k))⁻¹ := fun k ↦ by
      have hk := congrFun hσ k; dsimp at hk
      have hmul : ((z₁ k : ℂ) - (z₂ (σ k) : ℂ)) * ((z₁ k : ℂ) * (z₂ (σ k) : ℂ) - 1) = 0 := by
        field_simp [(z₁ k).ne_zero, (z₂ (σ k)).ne_zero] at hk; linear_combination hk
      exact (mul_eq_zero.mp hmul).imp (fun h ↦ Units.ext (sub_eq_zero.mp h)) fun h ↦
        Units.ext (by simpa using eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h))
    refine ⟨σ, fun k ↦ if z₁ k = z₂ (σ k) then false else true, fun k ↦ ?_⟩
    by_cases heq : z₁ k = z₂ (σ k)
    · simp [heq]
    · simp [(hpair k).resolve_left heq]
  · rw [← hcomp 1, (inertBaseChangeHom_satakeEquivariance n 0 1 z₁).1,
      (inertBaseChangeHom_satakeEquivariance n 0 1 z₂).1]
    have hsp := unramifiedSatakeInvPoly_inertTwistedSatakeTuple_signedPerm (n := n) 1 σ ε z₂
    rw [← (funext hσε : z₁ = _)] at hsp
    obtain ⟨τ, hτ⟩ := (splitSatakeMultiset_eq_iff_exists_perm _ _).mp
      ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _ _).mpr hsp)
    exact (glSatakeEvalHom_eq_iff_exists_perm _ _).mpr ⟨τ, funext fun i ↦ Units.ext (congrFun hτ i)⟩

/-- **Local Asai, Contragredient & Tempered Adjoint Character Identities** at inert places. -/
theorem inertBaseChange_asai_and_twistedCharacter_identities {n : ℕ} {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (n / 2) → ℂˣ) (ε : ℂ) (f : GLSatakeAlg n) :
    let α : Fin n → ℂ := fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)
    (1 - X ^ 2) ^ (n / 2) ∣ signedAsaiInvPoly ε α ∧
    (Odd n → (1 - X) ^ (n / 2 + 1) ∣ signedAsaiInvPoly (η : ℂ) α) ∧
    asaiPlusInvPoly α * asaiMinusInvPoly α = (tensorSquareInvPoly α).comp (X ^ 2) ∧
    unitarySatakeEvalHom z (inertBaseChangeHom n η (glSatakeContragredient n f)) =
      unitarySatakeEvalHom z (inertBaseChangeHom n η f) ∧
    ((∀ k, ‖(z k : ℂ)‖ = 1) →
      unitarySatakeEvalHom z (inertBaseChangeHom n η (glSatakeConjDual n f)) =
        star (unitarySatakeEvalHom z (inertBaseChangeHom n η f)) ∧
      unitarySatakeEvalHom z (inertBaseChangeHom n η (glSatakeConjDual n f * f)) =
        ((‖unitarySatakeEvalHom z (inertBaseChangeHom n η f)‖ ^ 2 : ℝ) : ℂ)) := by
  intro α; have hηsq : (η : ℂ) ^ 2 = 1 := by simpa using congrArg Units.val hη
  refine ⟨by simpa [hηsq] using signedAsaiInvPoly_pow_dvd_inertTwistedSatakeTuple ε η z,
    fun ho ↦ signedAsaiInvPoly_pow_succ_dvd_inertTwistedSatakeTuple_of_odd ho hη z,
    asaiPlusInvPoly_mul_asaiMinusInvPoly α, by rw [inertBaseChangeHom_contragredient hη],
    fun htemp ↦ ?_⟩
  have hadj := (tempered_conjDual_baseChange_compat (α := fun _ : Fin n ↦ (1 : ℂˣ))
    (fun _ ↦ by simp) htemp hη).2.2 f
  exact ⟨hadj, by rw [map_mul, map_mul, hadj, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]⟩

/-- Restricted product evaluation across a finite set $S$ of inert places. -/
def finsetInertBaseChangeEval {Place : Type*} (S : Finset Place) (n : ℕ)
    (η : Place → ℂˣ) (z : Place → Fin (n / 2) → ℂˣ) (f : Place → GLSatakeAlg n) : ℂ :=
  ∏ v ∈ S, unitarySatakeEvalHom (z v) (inertBaseChangeHom n (η v) (f v))

/-- **Restricted Product Inert Transfer Properties**: Satake equivariance, multiplicativity,
unit-extension invariance ($S \subseteq S'$), and tempered Hecke positivity. -/
theorem finsetInertBaseChangeEval_properties {Place : Type*} (S S' : Finset Place) (n : ℕ)
    (η : Place → ℂˣ) (z : Place → Fin (n / 2) → ℂˣ) (f g : Place → GLSatakeAlg n) :
    finsetInertBaseChangeEval S n η z f =
      ∏ v ∈ S, glSatakeEvalHom (inertTwistedSatakeTuple (η v) (z v)) (f v) ∧
    finsetInertBaseChangeEval S n η z (fun v ↦ f v * g v) =
      finsetInertBaseChangeEval S n η z f * finsetInertBaseChangeEval S n η z g ∧
    (S ⊆ S' → (∀ v ∈ S', v ∉ S → f v = 1) →
      finsetInertBaseChangeEval S' n η z f = finsetInertBaseChangeEval S n η z f) ∧
    ((∀ v ∈ S, (η v) ^ 2 = 1 ∧ ∀ k, ‖(z v k : ℂ)‖ = 1) →
      finsetInertBaseChangeEval S n η z (fun v ↦ glSatakeConjDual n (f v) * f v) =
        ((‖finsetInertBaseChangeEval S n η z f‖ ^ 2 : ℝ) : ℂ)) := by
  refine ⟨Finset.prod_congr rfl fun _ _ ↦ unitarySatakeEvalHom_inertBaseChangeHom _ _ _,
    by simp only [finsetInertBaseChangeEval, map_mul, Finset.prod_mul_distrib],
    fun hsub hu ↦
      (Finset.prod_subset hsub fun v hv hvS ↦ by rw [hu v hv hvS, map_one, map_one]).symm,
    fun htemp ↦ ?_⟩
  rw [finsetInertBaseChangeEval, Finset.prod_congr rfl fun v hv ↦
    ((inertBaseChange_asai_and_twistedCharacter_identities (htemp v hv).1 (z v) 1 (f v)).2.2.2.2
      (htemp v hv).2).2, ← Complex.ofReal_prod]
  congr 1; rw [Finset.prod_pow, ← norm_prod]; rfl

/-- **Finite-Set Inert Hecke Separation** across a finite inert place set $S$. -/
theorem finsetInertBaseChangeEval_hecke_separation {Place : Type*}
    (S : Finset Place) (n : ℕ) (η : Place → ℂˣ) (z₁ z₂ : Place → Fin (n / 2) → ℂˣ) :
    (∀ f : Place → GLSatakeAlg n,
      finsetInertBaseChangeEval S n η z₁ f = finsetInertBaseChangeEval S n η z₂ f) ↔
    (∀ v ∈ S, ∃ (σ : Equiv.Perm (Fin (n / 2))) (ε : Fin (n / 2) → Bool),
      ∀ k : Fin (n / 2), z₁ v k = if ε k then (z₂ v (σ k))⁻¹ else z₂ v (σ k)) := by
  classical
  exact ⟨fun hall v hv ↦ (unitarySatakeEvalHom_eq_iff_exists_signedPerm (z₁ v) (z₂ v) (η v)).1.mp <|
      (unitarySatakeEvalHom_eq_iff_exists_signedPerm (z₁ v) (z₂ v) (η v)).2.mp <|
      AlgHom.ext fun g ↦ by
        have hsp := hall (fun u ↦ if u = v then g else 1)
        have hev : ∀ z : Place → Fin (n / 2) → ℂˣ,
            finsetInertBaseChangeEval S n η z (fun u ↦ if u = v then g else 1) =
              unitarySatakeEvalHom (z v) (inertBaseChangeHom n (η v) g) := fun z ↦ by
          rw [finsetInertBaseChangeEval, Finset.prod_eq_single v
            (fun _ _ huv ↦ by simp [huv]) (fun hv' ↦ absurd hv hv')]; simp
        rwa [hev z₁, hev z₂] at hsp,
    fun hweyl f ↦ Finset.prod_congr rfl fun v hv ↦ AlgHom.congr_fun
      ((unitarySatakeEvalHom_eq_iff_exists_signedPerm (z₁ v) (z₂ v) (η v)).1.mpr (hweyl v hv)) _⟩

end PalindromicProductAndCharacterIdentities

/-! ### 5. Explicit Low-Rank Realizations ($n = 1, 2, 3$) & Sharpness Counterexamples -/

section LowRankAndSharpness

/-- **Explicit Low-Rank Inert Base-Change Realizations ($n = 1, 2$)**. -/
theorem inertHeckeTransfer_lowRank_one_two {q : ℕ} (hq : 1 ≤ q) {η : ℂˣ} (hη : η ^ 2 = 1)
    (m : ℕ) (z₁ : Fin (1 / 2) → ℂˣ) (z₂ : Fin (2 / 2) → ℂˣ) :
    unitarySatakeEvalHom z₁ (inertBaseChangeHom 1 η (inertGLHeckeGen q 1 1)) = (η : ℂ) ∧
    unitarySatakeEvalHom z₁ (inertBaseChangeHom 1 η (glSatakePowerSum 1 m)) = (η : ℂ) ^ m ∧
    unitaryOrderPoly 1 = X + 1 ∧
    unitarySatakeEvalHom z₂ (inertBaseChangeHom 2 η (inertGLHeckeGen q 2 1)) =
      (q : ℂ) * ((η : ℂ) * ((z₂ 0 : ℂ) + (z₂ 0 : ℂ)⁻¹)) ∧
    inertBaseChangeHom 2 η (inertGLHeckeGen q 2 2) = 1 ∧
    unitarySatakeEvalHom z₂ (inertBaseChangeHom 2 η (glSatakePowerSum 2 2)) =
      (z₂ 0 : ℂ) ^ 2 + ((z₂ 0 : ℂ)⁻¹) ^ 2 ∧
    (unitaryOrderPoly 2).eval (q : ℤ) =
      (unitaryOrderPoly 1).eval (q : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 1)) ∧
    unitarySatakeEvalHom (trivialUnitarySatakeParam hq 2)
        (inertBaseChangeHom 2 η (inertGLHeckeGen q 2 1)) = (η : ℂ) * (1 + (q : ℂ) ^ 2) := by
  have hηsq : (η : ℂ) ^ 2 = 1 := by simpa using congrArg Units.val hη
  have h1 := inertBaseChangeHom_inertGLHeckeGen_low q 1 hη z₁
  have h2 := inertBaseChangeHom_inertGLHeckeGen_low q 2 hη z₂
  have hu1 : unitaryOrderPoly 1 = X + 1 := by simp [unitaryOrderPoly]
  have hu2 : unitaryOrderPoly 2 = X * (X + 1) * (X ^ 2 - 1) := by
    simp [unitaryOrderPoly, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by ext x; simp; omega]; ring
  exact ⟨by simpa using h1.1,
    (by rw [unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum]; simp), hu1,
    by simpa using h2.1, by rw [h2.2.2, hηsq, map_one],
    (by rw [unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum, hηsq]; simp),
    (by rw [hu2, hu1]; simp; ring),
    (by rw [inertGLHeckeGen_trivialUnitarySatakeParam_eval hq 2 1 η,
      show qBinomPoly 2 1 = 1 + X by simp [qBinomPoly]]; simp)⟩

/-- **Rogawski Inert $\mathrm{U}(3)$ Realization**: Hecke generators, power sums, hyperspecial
volume, Kottwitz endoscopic index $q^2(q^2 - q + 1)$, and $\mathrm{U}(2) \times \mathrm{U}(1)$
endoscopic transfer (Rogawski 1990, Ch. 4; Labesse 2011 `[L.IV.A]` §2). -/
theorem inertHeckeTransfer_rogawski_u3 {q : ℕ} (hq : 1 ≤ q) {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (3 / 2) → ℂˣ) (z₂ : Fin (2 / 2) → ℂˣ) (z₁ : Fin (1 / 2) → ℂˣ) :
    unitarySatakeEvalHom z (inertBaseChangeHom 3 η (inertGLHeckeGen q 3 1)) =
      (q : ℂ) ^ 2 * ((η : ℂ) * ((z 0 : ℂ) + (z 0 : ℂ)⁻¹ + 1)) ∧
    unitarySatakeEvalHom z (inertBaseChangeHom 3 η (inertGLHeckeGen q 3 2)) =
      (q : ℂ) ^ 2 * ((z 0 : ℂ) + (z 0 : ℂ)⁻¹ + 1) ∧
    inertBaseChangeHom 3 η (inertGLHeckeGen q 3 3) = algebraMap ℂ (UnitarySatakeAlg 3) (η : ℂ) ∧
    unitarySatakeEvalHom z (inertBaseChangeHom 3 η (glSatakePowerSum 3 2)) =
      (z 0 : ℂ) ^ 2 + ((z 0 : ℂ)⁻¹) ^ 2 + 1 ∧
    unitarySatakeEvalHom (trivialUnitarySatakeParam hq 3)
        (inertBaseChangeHom 3 η (inertGLHeckeGen q 3 1)) =
      (η : ℂ) * (1 + (q : ℂ) ^ 2 + (q : ℂ) ^ 4) ∧
    (unitaryOrderPoly 3).eval (q : ℤ) = (unitaryOrderPoly 2).eval (q : ℤ) *
      (unitaryOrderPoly 1).eval (q : ℤ) * ((q : ℤ) ^ 2 * ((q : ℤ) ^ 2 - (q : ℤ) + 1)) ∧
    unitarySatakeBlockEvalHom z₂ z₁
        (endoscopicHeckeTransfer 2 1 (inertBaseChangeHom 3 η (inertGLHeckeGen q 3 1))) =
      (q : ℂ) ^ 2 * ((η : ℂ) * (1 - ((z₂ 0 : ℂ) + (z₂ 0 : ℂ)⁻¹))) := by
  have hηsq : (η : ℂ) ^ 2 = 1 := by simpa using congrArg Units.val hη
  have hη3 : (η : ℂ) ^ 3 = (η : ℂ) := by rw [pow_succ, hηsq, one_mul]
  have h3 := inertBaseChangeHom_inertGLHeckeGen_low q 3 hη z
  refine ⟨by simpa using h3.1, ?_, by rw [h3.2.2, hη3],
    (by rw [unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum, hηsq]; simp),
    (by rw [inertGLHeckeGen_trivialUnitarySatakeParam_eval hq 3 1 η,
      show qBinomPoly 3 1 = 1 + X + X ^ 2 by simp [qBinomPoly]]; simp; ring),
    (by simp [unitaryOrderPoly, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by ext x; simp; omega,
      show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by ext x; simp; omega]; ring), ?_⟩
  · have hcg := congrArg (unitarySatakeEvalHom z)
      (inertBaseChangeHom_contragredient_inertGLHeckeGen q (n := 3) (r := 2) (by omega) hη)
    rw [map_smul, smul_eq_mul, hη3, show 3 - 2 = 1 by omega, h3.1,
      show (∑ k : Fin (3 / 2), ((z k : ℂ) + (z k : ℂ)⁻¹)) = (z 0 : ℂ) + (z 0 : ℂ)⁻¹ from
        Fin.sum_univ_one _] at hcg
    simp only [Nat.reduceSub, Nat.reduceMod, Nat.cast_one] at hcg
    rw [hcg]; linear_combination ((q : ℂ) ^ 2 * ((z 0 : ℂ) + (z 0 : ℂ)⁻¹ + 1)) * hηsq
  · have hT1 : inertGLHeckeGen q 3 1 = ((q : ℂ) ^ 2) • glSatakePowerSum 3 1 := by
      rw [inertGLHeckeGen_eq_pow_smul, glSatakePowerSum, show 1 * (3 - 1) = 2 by omega]; simp
    rw [hT1, map_smul, map_smul, map_smul, smul_eq_mul,
      (endoscopicHeckeTransfer_inertBaseChangeHom_glSatakePowerSum 2 1 1 η).2 z₂ z₁,
      (endoscopicParitySignComplex_props 2 1).1, (endoscopicParitySignComplex_props 2 1).2.1]
    congr 1; simp; ring

/-- **Sharpness Counterexample 1**: self-duality AND $\prod \alpha_i = \eta^n$ are strictly
necessary; $\alpha_2 = (1, -1)$ is self-dual ($1 - X^2$) yet excluded because $\det = -1$. -/
theorem sharpness_inertPalindromic_selfDual_and_det_necessary :
    ∃ α₁ α₂ : Fin 2 → ℂˣ,
      (∀ η : ℂˣ, η ^ 2 = 1 → ¬ IsEtaPalindromicInvPoly 2 η α₁ ∧
        ¬ ∃ z : Fin (2 / 2) → ℂˣ, unramifiedSatakeInvPoly (fun i ↦ (α₁ i : ℂ)) =
          unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ))) ∧
      (unramifiedSatakeInvPoly (fun i ↦ (((α₂ i)⁻¹ : ℂˣ) : ℂ)) =
          unramifiedSatakeInvPoly (fun i ↦ (α₂ i : ℂ)) ∧
        ∀ η : ℂˣ, η ^ 2 = 1 → ¬ IsEtaPalindromicInvPoly 2 η α₂ ∧
          ¬ ∃ z : Fin (2 / 2) → ℂˣ, unramifiedSatakeInvPoly (fun i ↦ (α₂ i : ℂ)) =
            unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ))) := by
  let α₁ : Fin 2 → ℂˣ := ![Units.mk0 2 (by norm_num), 1]; let α₂ : Fin 2 → ℂˣ := ![1, -1]
  have hno : ∀ α : Fin 2 → ℂˣ, (α 0 : ℂ) * (α 1 : ℂ) ≠ 1 → ∀ η : ℂˣ, η ^ 2 = 1 →
      ¬ IsEtaPalindromicInvPoly 2 η α ∧
      ¬ ∃ z : Fin (2 / 2) → ℂˣ, unramifiedSatakeInvPoly (fun i ↦ (α i : ℂ)) =
        unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) := fun α hne η hη ↦ by
    have hnp : ¬ IsEtaPalindromicInvPoly 2 η α := fun hp ↦ hne (by
      have hdet := ((exists_inertTwistedSatakeTuple_iff_palindromic hη α).2.2.mpr hp).2
      rw [Fin.prod_univ_two, show (η : ℂ) ^ 2 = 1 by simpa using congrArg Units.val hη] at hdet
      exact hdet)
    exact ⟨hnp, fun hz ↦ hnp ((exists_inertTwistedSatakeTuple_iff_palindromic hη α).2.2.mp
      ((exists_inertTwistedSatakeTuple_iff_palindromic hη α).2.1.mp hz))⟩
  exact ⟨α₁, α₂, hno α₁ (by norm_num [α₁]),
    (by rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Fin.prod_univ_two,
      Fin.prod_univ_two]; simp [α₂]), hno α₂ (by norm_num [α₂])⟩

/-- **Sharpness Counterexample 2**: dropping $\eta^2 = 1$ ($\eta = 2$, $n = 2$, $q \ge 2$) breaks
contragredient symmetry, determinant normalization, and even power-sum parity. -/
theorem sharpness_etaSq_necessary {q : ℕ} (hq : 2 ≤ q) :
    ∃ η : ℂˣ, η ^ 2 ≠ 1 ∧
      inertBaseChangeHom 2 η (inertGLHeckeGen q 2 0) ≠
        ((η : ℂ) ^ 2) • inertBaseChangeHom 2 η (inertGLHeckeGen q 2 2) ∧
      inertBaseChangeHom 2 η (glSatakePowerSum 2 2) ≠
        inertBaseChangeStdHom 2 (glSatakePowerSum 2 2) := by
  let η : ℂˣ := Units.mk0 2 (by norm_num)
  refine ⟨η, fun h ↦ by have := congrArg Units.val h; norm_num [η] at this, fun hcg ↦ ?_,
    fun hp ↦ ?_⟩
  · have hev := congrArg (unitarySatakeEvalHom (fun _ : Fin (2 / 2) ↦ (1 : ℂˣ))) hcg
    rw [(inertGLHeckeGen_boundary_and_modulus hq 2).1, map_one, map_one, map_smul, smul_eq_mul,
      unitarySatakeEvalHom_inertBaseChangeHom, glSatakeEvalHom_inertGLHeckeGen, Nat.sub_self,
      mul_zero, pow_zero, one_mul, aeval_esymm_fin_self] at hev
    have hp := congrArg Multiset.prod ((splitSatakeMultiset_eq_iff_unramifiedSatakeInvPoly_eq _
      _).mpr (unramifiedSatakeInvPoly_inertModelTuple 2 η (fun _ ↦ 1)).symm)
    simp only [splitSatakeMultiset_eq_univ_val_map, ← Finset.prod_eq_multiset_prod] at hp
    rw [hp, prod_inertIdxEquiv (M := ℂ) 2] at hev; simp [inertModelTuple, η] at hev; norm_num at hev
  · have hev := congrArg (unitarySatakeEvalHom (fun _ : Fin (2 / 2) ↦ (1 : ℂˣ))) hp
    rw [inertBaseChangeStdHom_eq_one, unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum,
      unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum] at hev; norm_num [η] at hev

/-- **Sharpness Counterexample 3**: omitting the $\eta$-determinant shift on $\mathrm{GL}_r$
breaks parabolic descent compatibility on $T_{3, 1}^{(E_v)}$ for $\mathrm{U}(3)$ at $\eta = -1$. -/
theorem sharpness_parabolicDescent_etaShift_necessary {q : ℕ} (hq : 2 ≤ q) :
    let bGL_unshifted : GLSatakeAlg (1 + 1) →ₐ[ℂ] GLSatakeAlg 1 :=
      (splitBaseChangeHom 1).comp (glParabolicDescent 1 1)
    unitaryParabolicDescent 1 1 (inertBaseChangeHom 3 (-1) (inertGLHeckeGen q 3 1)) ≠
      Algebra.TensorProduct.map bGL_unshifted (inertBaseChangeHom 1 (-1))
        (glParabolicDescent (1 + 1) 1
          (glCongrAlgHom (by omega : 3 = (1 + 1) + 1) (inertGLHeckeGen q 3 1))) := by
  intro bGL_unshifted hEq
  have hT := congrArg (mixedParabolicSatakeEvalHom (fun _ : Fin 1 ↦ (1 : ℂˣ))
      (fun _ : Fin (1 / 2) ↦ (1 : ℂˣ))) hEq
  have h1 : inertGLHeckeGen q 3 1 = ((q : ℂ) ^ 2) • glSatakePowerSum 3 1 := by
    rw [inertGLHeckeGen_eq_pow_smul, glSatakePowerSum, show 1 * (3 - 1) = 2 by omega]; simp
  rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    unitaryParabolicDescent_inertBaseChangeHom_glSatakePowerSum 1 1 1 (-1),
    show glCongrAlgHom (by omega : 3 = (1 + 1) + 1) (glSatakePowerSum 3 1) =
      glSatakePowerSum ((1 + 1) + 1) 1 from rfl,
    glParabolicDescent_glSatakePowerSum (1 + 1) 1 1,
    map_add (Algebra.TensorProduct.map bGL_unshifted (inertBaseChangeHom 1 (-1))),
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one] at hT
  have hbu : glSatakeEvalHom (fun _ : Fin 1 ↦ (1 : ℂˣ)) (bGL_unshifted (glSatakePowerSum 2 1)) =
      2 := by
    simp [bGL_unshifted, glParabolicDescent_glSatakePowerSum 1 1 1, splitBaseChangeHom_tmul,
      glSatakeEvalHom_contragredient, satakePowerSum_one]; norm_num
  simp only [map_add, mixedParabolicSatakeEvalHom_tmul, map_one, map_smul, smul_eq_mul, mul_one,
    one_mul, glSatakeEvalHom_glSatakePowerSum, glSatakeEvalHom_contragredient,
    unitarySatakeEvalHom_inertBaseChangeHom_glSatakePowerSum, hbu, satakePowerSum_one,
    Fin.sum_univ_one, Units.val_neg, Units.val_one, inv_one, pow_one] at hT
  exact (Nat.cast_ne_zero.mpr (by omega) : (q : ℂ) ≠ 0) (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp (by linear_combination hT : (-4 : ℂ) * (q : ℂ) ^ 2 = 0)).resolve_left
      (by norm_num)))

/-- **Sharpness Counterexample 4**: replacing $\mathbf{1}_{K_E} = 1$ by $T_{2, 1}^{(E_v)}$
($q \ge 2$) breaks restricted-product extension invariance on $\{0\} \subsetneq \{0, 1\}$. -/
theorem sharpness_hyperspecialUnit_normalization_necessary {q : ℕ} (hq : 2 ≤ q) :
    let S : Finset ℕ := {0}
    let S' : Finset ℕ := {0, 1}
    let f : ℕ → GLSatakeAlg 2 := fun v ↦ if v = 0 then 1 else inertGLHeckeGen q 2 1
    S ⊆ S' ∧ finsetInertBaseChangeEval S' 2 (fun _ ↦ 1) (fun _ _ ↦ 1) f ≠
      finsetInertBaseChangeEval S 2 (fun _ ↦ 1) (fun _ _ ↦ 1) f := by
  refine ⟨Finset.singleton_subset_iff.mpr (by simp), fun hEq ↦ ?_⟩
  simp only [finsetInertBaseChangeEval, Finset.prod_pair (by norm_num : (0 : ℕ) ≠ 1),
    Finset.prod_singleton, ↓reduceIte, show (1 : ℕ) ≠ 0 by norm_num, map_one, one_mul] at hEq
  rw [(inertBaseChangeHom_inertGLHeckeGen_low q 2 (one_pow 2) (fun _ ↦ 1)).1] at hEq
  simp only [Units.val_one, one_mul, Nat.mod_self, Nat.cast_zero, add_zero, inv_one] at hEq
  have hqR := congrArg Complex.re hEq; norm_num at hqR
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  linarith

/-- **Sharpness Counterexample 5**: temperedness ($\|z_k\| = 1$) is strictly necessary for
Hecke reality and square-positivity: $z = 2 i$ gives $\mathrm{ev}_{2i}(e_1^2) = -9/4 < 0$. -/
theorem sharpness_temperedness_necessary_for_positivity :
    (∀ z : Fin (2 / 2) → ℂˣ, ‖(z 0 : ℂ)‖ = 1 →
      (unitarySatakeEvalHom z (inertBaseChangeHom 2 1 (glSatakeEsymm 2 1 ^ 2))).im = 0 ∧
      0 ≤ (unitarySatakeEvalHom z (inertBaseChangeHom 2 1 (glSatakeEsymm 2 1 ^ 2))).re) ∧
    ∃ z : Fin (2 / 2) → ℂˣ, ‖(z 0 : ℂ)‖ ≠ 1 ∧
      unitarySatakeEvalHom z (inertBaseChangeHom 2 1 (glSatakeEsymm 2 1 ^ 2)) = -(9 / 4 : ℂ) ∧
      unitarySatakeEvalHom z (inertBaseChangeHom 2 1 (glSatakeEsymm 2 1)) ≠
        star (unitarySatakeEvalHom z (inertBaseChangeHom 2 1 (glSatakeEsymm 2 1))) := by
  have he1 : ∀ z : Fin (2 / 2) → ℂˣ,
      unitarySatakeEvalHom z (inertBaseChangeHom 2 1 (glSatakeEsymm 2 1)) =
        (z 0 : ℂ) + (z 0 : ℂ)⁻¹ := fun z ↦ by
    have h1 := (inertBaseChangeHom_inertGLHeckeGen_low 1 2 (one_pow 2) z).1
    rw [inertGLHeckeGen_eq_pow_smul] at h1
    simpa [Fin.sum_univ_one] using h1
  refine ⟨fun z hz ↦ ?_, ⟨fun _ ↦ Units.mk0 (2 * Complex.I) (by simp), by simp, ?_, ?_⟩⟩
  · have hinv : (z 0 : ℂ)⁻¹ = star (z 0 : ℂ) := inv_eq_of_mul_eq_one_right (by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp)
    rw [map_pow, map_pow, he1, hinv, Complex.star_def, Complex.add_conj, ← Complex.ofReal_pow]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  · rw [map_pow, map_pow, he1]; simp only [Units.val_mk0]; field_simp [Complex.I_ne_zero]; ring_nf
    rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; ring
  · rw [he1]; simp only [Units.val_mk0, Complex.star_def]; intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.inv_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.conj_im, Complex.normSq_mul, Complex.normSq_ofNat,
      Complex.normSq_I] at him; norm_num at him

end LowRankAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
