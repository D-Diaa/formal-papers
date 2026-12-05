/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Moment Algebra, Abstract Eigenspace Control, and Euler-Factor Identities

Formalizes the formal-moment and `Σ_0(p)` step-operator algebra underlying the control arguments
of R. Pollack and G. Stevens (2011), Ann. Sci. Ec. Norm. Super. (4) 44, 1-42, and R. Pollack and
G. Stevens (2013), J. Lond. Math. Soc. (2) 87, 428-452.

This file works at the level of formal moment sequences `ℕ → R`, finite-accuracy truncations, and
abstract split operator extensions rather than `Γ_0(N)` modular symbols or `p`-adic
overconvergent distributions.

## Main definitions

- `SymPolyMoment`, `DistMoment`, `TruncDistMoment`: classical degree-`k`, formal, and
  finite-accuracy moment spaces, with specialization maps `specializeRho` and `truncRho` and
  descending filtration `momentFiltration`.
- `sigmaStepMatrix`, `distStepOp`, `distUpOp`, `maninCosetTruncUp`: `Σ_0(p)` step matrices and
  their formal moment and two-coset operators.
- `ModSymExtension`, `controlLinearEquiv`, `genControlLinearEquiv`: abstract eigenspace and
  generalized-eigenspace control equivalences assuming an equivalence `kerEquiv` on `ker E.rho`.
- `maninModPowControlEquiv`, `accuracyOneSlopeControlEquiv`: instantiations of
  `controlLinearEquiv` modulo `p ^ N` for unit `α` (via a finite Neumann sum) and at accuracy
  `M = 1` when `(c₀ + c₁) * p ^ (k + 1) - α` is a unit.
- `pDepleteDist`, `amiceVeluEval`, `truncAmiceVeluEval`, `eulerFactorOne`, `eulerFactorTwo`:
  formal `p`-depletion, single-coordinate moment evaluation, and algebraic Euler-factor formulas.

## Main results

- `distStepOp_eq_pow_smul_on_filtration`, `dvd_distUpOp_on_ker_specializeRho`,
  `dvd_maninCosetTruncUp_on_ker`: `p`-power divisibility on `momentFiltration` and `ker truncRho`.
- `truncAmiceVeluEval_controlLift`, `eulerFactorTwo_eq_dual_of_hecke_det`: single-coordinate
  Euler-factor scaling on lifted eigenvectors and algebraic dual symmetry of `eulerFactorTwo`.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.PollackModsymCtl

/-! ### Classical Polynomial Moments, Formal Distributions, and Specialization -/

/-- Classical polynomial moment space of degree at most `k` over `R`. -/
@[reducible] def SymPolyMoment (k : ℕ) (R : Type*) : Type _ := Fin (k + 1) → R

/-- Formal moment sequence space `ℕ → R` over `R`. -/
@[reducible] def DistMoment (R : Type*) : Type _ := ℕ → R

/-- Finite-accuracy truncated distribution moment space modulo `Fil^(k + 1 + M)`. -/
@[reducible] def TruncDistMoment (k M : ℕ) (R : Type*) : Type _ := Fin (k + 1 + M) → R

/-- Canonical `R`-linear pairing of `μ : DistMoment R` against `P : Polynomial R`. -/
def distPolyPair (R : Type*) [CommRing R] (P : Polynomial R) : DistMoment R →ₗ[R] R where
  toFun μ := P.sum fun n c => c * μ n
  map_add' μ₁ μ₂ := (Finset.sum_congr rfl fun n _ =>
    mul_add (P.coeff n) (μ₁ n) (μ₂ n)).trans Finset.sum_add_distrib
  map_smul' r μ := (Finset.sum_congr rfl fun n _ =>
    mul_left_comm (P.coeff n) r (μ n)).trans
    (Finset.mul_sum P.support (fun n => P.coeff n * μ n) r).symm

/-- Evaluating `distPolyPair` on `monomial n c` extracts `c * μ n`. -/
@[scoped simp] theorem distPolyPair_monomial {R : Type*} [CommRing R] (n : ℕ) (c : R)
    (μ : DistMoment R) : distPolyPair R (Polynomial.monomial n c) μ = c * μ n :=
  Polynomial.sum_monomial_index c (fun m a => a * μ m) (zero_mul _)

/-- Evaluating `distPolyPair` on `X ^ n` extracts the `n`-th moment `μ n`. -/
@[scoped simp] theorem distPolyPair_X_pow {R : Type*} [CommRing R] (n : ℕ) (μ : DistMoment R) :
    distPolyPair R (Polynomial.X ^ n) μ = μ n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, distPolyPair_monomial, one_mul]

/-- Additivity of `distPolyPair` in the polynomial argument. -/
theorem distPolyPair_poly_add {R : Type*} [CommRing R] (P Q : Polynomial R) (μ : DistMoment R) :
    distPolyPair R (P + Q) μ = distPolyPair R P μ + distPolyPair R Q μ :=
  Polynomial.sum_add_index P Q (fun n c => c * μ n)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- Scalar linearity of `distPolyPair` under multiplication by `Polynomial.C c`. -/
theorem distPolyPair_C_mul {R : Type*} [CommRing R] (c : R) (P : Polynomial R) (μ : DistMoment R) :
    distPolyPair R (Polynomial.C c * P) μ = c * distPolyPair R P μ := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [mul_add, distPolyPair_poly_add, distPolyPair_poly_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    rw [Polynomial.C_mul_monomial, distPolyPair_monomial, distPolyPair_monomial, mul_assoc]

/-- Classical `R`-linear pairing of `v : SymPolyMoment k R` against `P : Polynomial R`. -/
def symPolyPair (k : ℕ) (R : Type*) [CommRing R] (P : Polynomial R) :
    SymPolyMoment k R →ₗ[R] R where
  toFun v := ∑ j : Fin (k + 1), P.coeff j.1 * v j
  map_add' v₁ v₂ := (Finset.sum_congr rfl fun j _ =>
    mul_add (P.coeff j.1) (v₁ j) (v₂ j)).trans Finset.sum_add_distrib
  map_smul' r v := (Finset.sum_congr rfl fun j _ =>
    mul_left_comm (P.coeff j.1) r (v j)).trans
    (Finset.mul_sum Finset.univ (fun j : Fin (k + 1) => P.coeff j.1 * v j) r).symm

/-- Specialization map `ρ_k : DistMoment R →ₗ[R] SymPolyMoment k R` to classical moments. -/
def specializeRho (k : ℕ) (R : Type*) [CommRing R] : DistMoment R →ₗ[R] SymPolyMoment k R where
  toFun μ j := μ j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `specializeRho` at index `j : Fin (k + 1)`. -/
@[scoped simp] theorem specializeRho_apply {k : ℕ} {R : Type*} [CommRing R] (μ : DistMoment R)
    (j : Fin (k + 1)) : specializeRho k R μ j = μ j.1 := rfl

/-- Compatibility between `symPolyPair` and `distPolyPair` on degree `≤ k` polynomials. -/
theorem symPolyPair_specializeRho_eq_distPolyPair {k : ℕ} {R : Type*} [CommRing R]
    (P : Polynomial R) (hdeg : ∀ n : ℕ, k < n → P.coeff n = 0) (μ : DistMoment R) :
    symPolyPair k R P (specializeRho k R μ) = distPolyPair R P μ := by
  change (∑ j : Fin (k + 1), P.coeff j.1 * μ j.1) = ∑ n ∈ P.support, P.coeff n * μ n
  rw [Fin.sum_univ_eq_sum_range (fun n => P.coeff n * μ n) (k + 1)]
  symm
  refine Finset.sum_subset (fun n hn => ?_) (fun n _ hnsupp => ?_)
  · rw [Finset.mem_range]
    by_contra hnk
    exact Polynomial.mem_support_iff.mp hn (hdeg n (by omega))
  · rw [Polynomial.notMem_support_iff.mp hnsupp, zero_mul]

/-- Explicit `R`-linear zero-extension right section splitting `specializeRho k R`. -/
def zeroExtendSection (k : ℕ) (R : Type*) [CommRing R] : SymPolyMoment k R →ₗ[R] DistMoment R where
  toFun v n := if h : n < k + 1 then v ⟨n, h⟩ else 0
  map_add' v₁ v₂ := funext fun n => if h : n < k + 1 then
    (dite_eq_left_of_eq_true (eq_true h)).trans
      (congrArg₂ (· + ·) (dite_eq_left_of_eq_true (eq_true h) :
          (if h : n < k + 1 then v₁ ⟨n, h⟩ else 0) = v₁ ⟨n, h⟩).symm
        (dite_eq_left_of_eq_true (eq_true h) :
          (if h : n < k + 1 then v₂ ⟨n, h⟩ else 0) = v₂ ⟨n, h⟩).symm) else
    (dite_eq_right_of_eq_false (eq_false h)).trans ((add_zero (0 : R)).symm.trans
      (congrArg₂ (· + ·) (dite_eq_right_of_eq_false (eq_false h) :
          (if h : n < k + 1 then v₁ ⟨n, h⟩ else 0) = 0).symm
        (dite_eq_right_of_eq_false (eq_false h) :
          (if h : n < k + 1 then v₂ ⟨n, h⟩ else 0) = 0).symm))
  map_smul' r v := funext fun n => if h : n < k + 1 then
    (dite_eq_left_of_eq_true (eq_true h)).trans
      (congrArg (r * ·) (dite_eq_left_of_eq_true (eq_true h) :
        (if h : n < k + 1 then v ⟨n, h⟩ else 0) = v ⟨n, h⟩).symm) else
    (dite_eq_right_of_eq_false (eq_false h)).trans ((mul_zero r).symm.trans
      (congrArg (r * ·) (dite_eq_right_of_eq_false (eq_false h) :
        (if h : n < k + 1 then v ⟨n, h⟩ else 0) = 0).symm))

/-- Evaluating `zeroExtendSection` on a classical index `j : Fin (k + 1)`. -/
@[scoped simp] theorem zeroExtendSection_coe {k : ℕ} {R : Type*} [CommRing R]
    (v : SymPolyMoment k R) (j : Fin (k + 1)) : zeroExtendSection k R v j.1 = v j := by
  change (if h : j.1 < k + 1 then v ⟨j.1, h⟩ else 0) = v j
  simp only [j.2, ↓reduceDIte]

/-- Right-inverse identity `specializeRho k R ∘ₗ zeroExtendSection k R = id`. -/
@[scoped simp] theorem specializeRho_comp_zeroExtendSection (k : ℕ) (R : Type*) [CommRing R] :
    (specializeRho k R).comp (zeroExtendSection k R) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun j => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, specializeRho_apply, zeroExtendSection_coe]

/-- Range of `specializeRho k R` spans the full classical space `SymPolyMoment k R`. -/
theorem range_specializeRho_eq_top (k : ℕ) (R : Type*) [CommRing R] :
    LinearMap.range (specializeRho k R) = (⊤ : Submodule R (SymPolyMoment k R)) :=
  LinearMap.range_eq_top.mpr fun v =>
    ⟨zeroExtendSection k R v, LinearMap.congr_fun (specializeRho_comp_zeroExtendSection k R) v⟩

/-- Injectivity of the zero-extension section `zeroExtendSection k R`. -/
theorem zeroExtendSection_injective (k : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (zeroExtendSection k R) := fun _ _ hv => by
  simpa only [← LinearMap.comp_apply, specializeRho_comp_zeroExtendSection,
    LinearMap.id_apply] using congrArg (specializeRho k R) hv

/-- Finite-accuracy projection `DistMoment R →ₗ[R] TruncDistMoment k M R`. -/
def truncProj (k M : ℕ) (R : Type*) [CommRing R] : DistMoment R →ₗ[R] TruncDistMoment k M R where
  toFun μ j := μ j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Surjectivity of `truncProj k M R` onto `TruncDistMoment k M R`. -/
theorem range_truncProj_eq_top (k M : ℕ) (R : Type*) [CommRing R] :
    LinearMap.range (truncProj k M R) = (⊤ : Submodule R (TruncDistMoment k M R)) := by
  refine LinearMap.range_eq_top.mpr fun w =>
    ⟨fun n => if h : n < k + 1 + M then w ⟨n, h⟩ else 0, funext fun j => ?_⟩
  change (if h : j.1 < k + 1 + M then w ⟨j.1, h⟩ else 0) = w j
  simp only [j.2, ↓reduceDIte]

/-- Finite-accuracy specialization `TruncDistMoment k M R →ₗ[R] SymPolyMoment k R`. -/
def truncRho (k M : ℕ) (R : Type*) [CommRing R] :
    TruncDistMoment k M R →ₗ[R] SymPolyMoment k R where
  toFun w j := w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right (k + 1) M)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Zero-extension section into `TruncDistMoment k M R`. -/
def truncZeroExtend (k M : ℕ) (R : Type*) [CommRing R] :
    SymPolyMoment k R →ₗ[R] TruncDistMoment k M R :=
  (truncProj k M R).comp (zeroExtendSection k R)

/-- Right-inverse identity `truncRho k M R ∘ₗ truncZeroExtend k M R = id`. -/
@[scoped simp] theorem truncRho_comp_truncZeroExtend (k M : ℕ) (R : Type*) [CommRing R] :
    (truncRho k M R).comp (truncZeroExtend k M R) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun j => ?_
  change (if h : j.1 < k + 1 then v ⟨j.1, h⟩ else 0) = v j
  simp only [j.2, ↓reduceDIte]

/-- Descending moment filtration `Fil^m` of distributions vanishing below `m`. -/
def momentFiltration (m : ℕ) (R : Type*) [CommRing R] : Submodule R (DistMoment R) :=
  ⟨⟨⟨{μ : DistMoment R | ∀ j : ℕ, j < m → μ j = 0},
      fun {_ _} h₁ h₂ j hj => (congrArg₂ (· + ·) (h₁ j hj) (h₂ j hj)).trans (add_zero 0)⟩,
    fun _ _ => rfl⟩,
  fun r {_} h j hj => (congrArg (r • ·) (h j hj)).trans (smul_zero r)⟩

/-- Membership in `momentFiltration m R` means vanishing on all indices `< m`. -/
@[scoped simp] theorem mem_momentFiltration_iff (m : ℕ) {R : Type*} [CommRing R]
    (μ : DistMoment R) : μ ∈ momentFiltration m R ↔ ∀ j : ℕ, j < m → μ j = 0 := Iff.rfl

/-- At filtration level `0`, `momentFiltration 0 R` is the entire space `DistMoment R`. -/
theorem momentFiltration_zero_eq_top (R : Type*) [CommRing R] :
    momentFiltration 0 R = (⊤ : Submodule R (DistMoment R)) := by
  ext μ
  simp only [mem_momentFiltration_iff, Submodule.mem_top, iff_true]
  omega

/-- The descending moment filtration `m ↦ momentFiltration m R` is antitone. -/
theorem momentFiltration_antitone (R : Type*) [CommRing R] :
    Antitone (fun m : ℕ => momentFiltration m R) :=
  fun _ _ hm _ hμ j hj => hμ j (lt_of_lt_of_le hj hm)

/-- Exact kernel characterization `ker(specializeRho k R) = momentFiltration (k + 1) R`. -/
theorem ker_specializeRho_eq_momentFiltration (k : ℕ) (R : Type*) [CommRing R] :
    LinearMap.ker (specializeRho k R) = momentFiltration (k + 1) R := by
  ext μ
  simp only [LinearMap.mem_ker, mem_momentFiltration_iff]
  exact ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j.1 j.2⟩

/-- Exact kernel characterization `ker(truncProj k M R) = momentFiltration (k + 1 + M) R`. -/
theorem ker_truncProj_eq_momentFiltration (k M : ℕ) (R : Type*) [CommRing R] :
    LinearMap.ker (truncProj k M R) = momentFiltration (k + 1 + M) R := by
  ext μ
  simp only [LinearMap.mem_ker, mem_momentFiltration_iff]
  exact ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j.1 j.2⟩

private theorem isCompl_range_ker_of_split {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (g : B →ₗ[R] A) (hfg : f.comp g = LinearMap.id) :
    IsCompl (LinearMap.range g) (LinearMap.ker f) := by
  refine IsCompl.of_eq ?_ ?_
  · ext x
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨?_, fun hx => hx.symm ▸ ⟨⟨0, map_zero _⟩, map_zero _⟩⟩
    rintro ⟨⟨v, rfl⟩, hker⟩
    have hv : v = 0 := by simpa only [← LinearMap.comp_apply, hfg, LinearMap.id_apply] using hker
    rw [hv, map_zero]
  · ext x
    simp only [Submodule.mem_top, iff_true]
    refine Submodule.mem_sup.mpr ⟨g (f x), ⟨_, rfl⟩, x - g (f x), ?_, add_sub_cancel _ _⟩
    have hc := LinearMap.congr_fun hfg (f x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    rw [LinearMap.mem_ker, map_sub, hc, sub_self]

/-- Direct-sum decomposition `DistMoment R = range(zeroExtendSection) ⊕ Fil^(k + 1)`. -/
theorem isCompl_zeroExtendSection_momentFiltration (k : ℕ) (R : Type*) [CommRing R] :
    IsCompl (LinearMap.range (zeroExtendSection k R)) (momentFiltration (k + 1) R) := by
  rw [← ker_specializeRho_eq_momentFiltration]
  exact isCompl_range_ker_of_split _ _ (specializeRho_comp_zeroExtendSection k R)

/-- Direct-sum decomposition on `TruncDistMoment k M R` splitting `truncRho`. -/
theorem isCompl_range_truncZeroExtend_ker_truncRho (k M : ℕ) (R : Type*) [CommRing R] :
    IsCompl (LinearMap.range (truncZeroExtend k M R)) (LinearMap.ker (truncRho k M R)) :=
  isCompl_range_ker_of_split _ _ (truncRho_comp_truncZeroExtend k M R)

/-! ### Semigroup Step Matrices, Binomial Moment Operators, and Slope Contraction -/

/-- Upper-triangular `2 × 2` integer step matrix `[[1, a], [0, p]]` in `Σ_0(p)`. -/
def sigmaStepMatrix (p a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, (a : ℤ)], ![0, (p : ℤ)]]

/-- Determinant of `sigmaStepMatrix p a` equals `p`. -/
@[scoped simp] theorem sigmaStepMatrix_det (p a : ℕ) : (sigmaStepMatrix p a).det = (p : ℤ) := by
  rw [sigmaStepMatrix, Matrix.det_fin_two]
  simp

/-- Semigroup multiplication of two upper-triangular step matrices. -/
theorem sigmaStepMatrix_mul (p a₁ a₂ : ℕ) :
    sigmaStepMatrix p a₁ * sigmaStepMatrix p a₂ = sigmaStepMatrix (p * p) (a₂ + p * a₁) := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [sigmaStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [sigmaStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · fin_cases j
    · simp [sigmaStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [sigmaStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Defining condition for a `2 × 2` integer matrix `γ` to lie in `Σ_0(p)`. -/
def IsSigmaZeroMatrix (p : ℕ) (γ : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (p : ℤ) ∣ γ 1 0 ∧ Int.gcd (Int.natAbs (γ 0 0)) p = 1 ∧ γ.det ≠ 0

/-- Every step matrix `sigmaStepMatrix p a` with `1 ≤ p` lies in `Σ_0(p)`. -/
theorem isSigmaZeroMatrix_sigmaStepMatrix {p : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    IsSigmaZeroMatrix p (sigmaStepMatrix p a) := by
  refine ⟨dvd_zero (p : ℤ), Nat.gcd_one_left p, ?_⟩
  rw [sigmaStepMatrix_det]
  omega

private theorem sum_antidiagonal_succ_eq {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ × ℕ → M) : ∑ uv ∈ Finset.antidiagonal (n + 1), f uv =
      f (0, n + 1) + ∑ uv ∈ Finset.antidiagonal n, f (uv.1 + 1, uv.2) := by
  rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
  rfl

/-- Linear right action `μ ↦ μ | γ_a` of `sigmaStepMatrix p a` on `DistMoment R`. -/
def distStepOp (p a : ℕ) (R : Type*) [CommRing R] : DistMoment R →ₗ[R] DistMoment R where
  toFun μ j := ∑ uv ∈ Finset.antidiagonal j,
    (Nat.choose j uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * μ uv.1
  map_add' μ₁ μ₂ := funext fun j => (Finset.sum_congr rfl fun uv _ =>
    mul_add ((Nat.choose j uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1)
      (μ₁ uv.1) (μ₂ uv.1)).trans Finset.sum_add_distrib
  map_smul' r μ := funext fun j => (Finset.sum_congr rfl fun uv _ =>
    mul_left_comm ((Nat.choose j uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1)
      r (μ uv.1)).trans (Finset.mul_sum _ _ r).symm

/-- At `a = 0`, `distStepOp p 0 R` acts diagonally on every moment `j` by `p ^ j`. -/
@[scoped simp] theorem distStepOp_zero_apply {p : ℕ} {R : Type*} [CommRing R]
    (μ : DistMoment R) (j : ℕ) : distStepOp p 0 R μ j = (p : R) ^ j * μ j := by
  change (∑ uv ∈ Finset.antidiagonal j, _) = _
  simp only [Nat.cast_zero]
  have hsingle : ∀ uv ∈ Finset.antidiagonal j, uv ≠ (j, 0) →
      (Nat.choose j uv.1 : R) * (0 : R) ^ uv.2 * (p : R) ^ uv.1 * μ uv.1 = 0 := by
    intro uv huv hne
    have hsum : uv.1 + uv.2 = j := Finset.mem_antidiagonal.mp huv
    rw [zero_pow (fun hz => hne (Prod.ext (by omega) hz)), mul_zero, zero_mul, zero_mul]
  rw [Finset.sum_eq_single (j, 0) hsingle]
  · simp [Nat.choose_self]
  · exact fun hnot => False.elim (hnot (Finset.mem_antidiagonal.mpr (Nat.add_zero j)))

/-- Classical degree-`k` step operator induced by `γ_a = [[1, a], [0, p]]`. -/
def classicalStepOp (p a k : ℕ) (R : Type*) [CommRing R] :
    SymPolyMoment k R →ₗ[R] SymPolyMoment k R :=
  (specializeRho k R).comp ((distStepOp p a R).comp (zeroExtendSection k R))

/-- Truncated finite-accuracy step operator on `TruncDistMoment k M R`. -/
def truncStepOp (p a k M : ℕ) (R : Type*) [CommRing R] :
    TruncDistMoment k M R →ₗ[R] TruncDistMoment k M R where
  toFun w j := ∑ uv ∈ Finset.antidiagonal j.1,
    if h : uv.1 < k + 1 + M then
      (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w ⟨uv.1, h⟩
    else 0
  map_add' w₁ w₂ := funext fun j => (Finset.sum_congr rfl fun uv _ => if h : uv.1 < k + 1 + M then
    (dite_eq_left_of_eq_true (eq_true h)).trans ((mul_add _ (w₁ ⟨uv.1, h⟩) (w₂ ⟨uv.1, h⟩)).trans
      (congrArg₂ (· + ·) (dite_eq_left_of_eq_true (eq_true h) : (if h : uv.1 < k + 1 + M then
          (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w₁ ⟨uv.1, h⟩ else 0) =
          _).symm (dite_eq_left_of_eq_true (eq_true h) : (if h : uv.1 < k + 1 + M then
          (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w₂ ⟨uv.1, h⟩ else 0) =
          _).symm)) else
    (dite_eq_right_of_eq_false (eq_false h)).trans ((add_zero (0 : R)).symm.trans
      (congrArg₂ (· + ·) (dite_eq_right_of_eq_false (eq_false h) : (if h : uv.1 < k + 1 + M then
          (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w₁ ⟨uv.1, h⟩ else 0) =
          0).symm (dite_eq_right_of_eq_false (eq_false h) : (if h : uv.1 < k + 1 + M then
          (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w₂ ⟨uv.1, h⟩ else 0) =
          0).symm))).trans Finset.sum_add_distrib
  map_smul' r w := funext fun j => (Finset.sum_congr rfl fun uv _ => if h : uv.1 < k + 1 + M then
    (dite_eq_left_of_eq_true (eq_true h)).trans ((mul_left_comm _ r (w ⟨uv.1, h⟩)).trans
      (congrArg (r * ·) (dite_eq_left_of_eq_true (eq_true h) : (if h : uv.1 < k + 1 + M then
        (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w ⟨uv.1, h⟩ else 0) =
        _).symm)) else
    (dite_eq_right_of_eq_false (eq_false h)).trans ((mul_zero r).symm.trans
      (congrArg (r * ·) (dite_eq_right_of_eq_false (eq_false h) : (if h : uv.1 < k + 1 + M then
        (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w ⟨uv.1, h⟩ else 0) =
        0).symm))).trans (Finset.mul_sum _ _ r).symm

/-- Exact specialization compatibility for every `Σ_0(p)` step operator. -/
theorem specializeRho_comp_distStepOp (p a k : ℕ) (R : Type*) [CommRing R] :
    (specializeRho k R).comp (distStepOp p a R) =
      (classicalStepOp p a k R).comp (specializeRho k R) := by
  refine LinearMap.ext fun μ => funext fun j => ?_
  change ∑ uv ∈ Finset.antidiagonal j.1, _ = ∑ uv ∈ Finset.antidiagonal j.1, _
  refine Finset.sum_congr rfl fun uv huv => ?_
  have hsum : uv.1 + uv.2 = j.1 := Finset.mem_antidiagonal.mp huv
  have hlt : uv.1 < k + 1 := lt_of_le_of_lt (by omega : uv.1 ≤ j.1) j.2
  rw [show zeroExtendSection k R (specializeRho k R μ) uv.1 = μ uv.1 from
    zeroExtendSection_coe (specializeRho k R μ) ⟨uv.1, hlt⟩]

/-- Projection compatibility `truncProj ∘ₗ distStepOp = truncStepOp ∘ₗ truncProj`. -/
theorem truncProj_comp_distStepOp (p a k M : ℕ) (R : Type*) [CommRing R] :
    (truncProj k M R).comp (distStepOp p a R) = (truncStepOp p a k M R).comp (truncProj k M R) := by
  refine LinearMap.ext fun μ => funext fun j => ?_
  change ∑ uv ∈ Finset.antidiagonal j.1, _ = ∑ uv ∈ Finset.antidiagonal j.1, _
  refine Finset.sum_congr rfl fun uv huv => ?_
  have hsum : uv.1 + uv.2 = j.1 := Finset.mem_antidiagonal.mp huv
  have hlt : uv.1 < k + 1 + M := lt_of_le_of_lt (by omega : uv.1 ≤ j.1) j.2
  simp only [hlt, ↓reduceDIte]
  rfl

/-- Specialization compatibility on finite-accuracy quotients. -/
theorem truncRho_comp_truncStepOp (p a k M : ℕ) (R : Type*) [CommRing R] :
    (truncRho k M R).comp (truncStepOp p a k M R) =
      (classicalStepOp p a k R).comp (truncRho k M R) := by
  refine LinearMap.ext fun w => funext fun j => ?_
  let μ : DistMoment R := fun n => if h : n < k + 1 + M then w ⟨n, h⟩ else 0
  have hμ : truncProj k M R μ = w := funext fun i => by
    change (if h : i.1 < k + 1 + M then w ⟨i.1, h⟩ else 0) = w i
    simp only [i.2, ↓reduceDIte]
  rw [← hμ]
  have h1 := LinearMap.congr_fun (truncProj_comp_distStepOp p a k M R) μ
  simp only [LinearMap.comp_apply] at h1 ⊢
  rw [← h1]
  exact congrFun (LinearMap.congr_fun (specializeRho_comp_distStepOp p a k R) μ) j

/-- Polynomial substitution duality: pairing `distStepOp p a R μ` with `P` equals `⟨P(a+pX), μ⟩`. -/
theorem distPolyPair_comp_step_eq {R : Type*} [CommRing R] (p a : ℕ) (P : Polynomial R)
    (μ : DistMoment R) :
    distPolyPair R (P.comp (Polynomial.C (a : R) + Polynomial.C (p : R) * Polynomial.X)) μ =
      distPolyPair R P (distStepOp p a R μ) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, distPolyPair_poly_add, distPolyPair_poly_add, ih₁, ih₂]
  | monomial j c =>
    rw [Polynomial.monomial_comp, distPolyPair_C_mul, distPolyPair_monomial]
    congr 1
    have hpow : (Polynomial.C (a : R) + Polynomial.C (p : R) * Polynomial.X) ^ j =
        ∑ uv ∈ Finset.antidiagonal j, (Nat.choose j uv.1) •
          ((Polynomial.C (p : R) * Polynomial.X) ^ uv.1 * (Polynomial.C (a : R)) ^ uv.2) := by
      rw [add_comm (Polynomial.C (a : R))]
      exact Commute.add_pow' (Commute.all _ _) j
    have hsum_pair : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Polynomial R),
        distPolyPair R (∑ uv ∈ s, f uv) μ = ∑ uv ∈ s, distPolyPair R (f uv) μ := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp [distPolyPair]
      | cons x t _ ih => rw [Finset.sum_cons, Finset.sum_cons, distPolyPair_poly_add, ih]
    rw [hpow, hsum_pair]
    refine Finset.sum_congr rfl fun uv _ => ?_
    have hterm : (Nat.choose j uv.1) •
        ((Polynomial.C (p : R) * Polynomial.X) ^ uv.1 * (Polynomial.C (a : R)) ^ uv.2) =
        Polynomial.monomial uv.1 ((Nat.choose j uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [nsmul_eq_mul, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast]
      ring
    rw [hterm, distPolyPair_monomial]

/-- Contravariant right-semigroup composition law `(μ | γ_{a₁}) | γ_{a₂} = μ | (γ_{a₁} γ_{a₂})`. -/
theorem distStepOp_comp_eq (p a₁ a₂ : ℕ) (R : Type*) [CommRing R] :
    (distStepOp p a₂ R).comp (distStepOp p a₁ R) = distStepOp (p * p) (a₂ + p * a₁) R := by
  refine LinearMap.ext fun μ => funext fun j => ?_
  simp only [LinearMap.comp_apply]
  rw [← distPolyPair_X_pow j (distStepOp p a₂ R (distStepOp p a₁ R μ)),
    ← distPolyPair_X_pow j (distStepOp (p * p) (a₂ + p * a₁) R μ),
    ← distPolyPair_comp_step_eq, ← distPolyPair_comp_step_eq, ← distPolyPair_comp_step_eq]
  congr 2
  rw [Polynomial.comp_assoc]
  congr 1
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Nat.cast_add, Nat.cast_mul, Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Overconvergent Hecke `U_p` operator summing `distStepOp p a R` over `0 ≤ a < p`. -/
def distUpOp (p : ℕ) (R : Type*) [CommRing R] : DistMoment R →ₗ[R] DistMoment R :=
  ∑ a ∈ Finset.range p, distStepOp p a R

/-- Classical Hecke `U_p` operator on `SymPolyMoment k R`. -/
def classicalUpOp (p k : ℕ) (R : Type*) [CommRing R] : SymPolyMoment k R →ₗ[R] SymPolyMoment k R :=
  ∑ a ∈ Finset.range p, classicalStepOp p a k R

/-- Finite-accuracy Hecke `U_p` operator on `TruncDistMoment k M R`. -/
def truncDistUpOp (p k M : ℕ) (R : Type*) [CommRing R] :
    TruncDistMoment k M R →ₗ[R] TruncDistMoment k M R :=
  ∑ a ∈ Finset.range p, truncStepOp p a k M R

/-- Exact `U_p`-equivariance of classical specialization `specializeRho k R`. -/
theorem specializeRho_comp_distUpOp (p k : ℕ) (R : Type*) [CommRing R] :
    (specializeRho k R).comp (distUpOp p R) = (classicalUpOp p k R).comp (specializeRho k R) := by
  refine LinearMap.ext fun μ => funext fun j => ?_
  simp only [distUpOp, classicalUpOp, LinearMap.comp_apply, LinearMap.sum_apply,
    Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ =>
    congrFun (LinearMap.congr_fun (specializeRho_comp_distStepOp p a k R) μ) j

/-- Exact `U_p`-equivariance of finite-accuracy specialization `truncRho k M R`. -/
theorem truncRho_comp_truncDistUpOp (p k M : ℕ) (R : Type*) [CommRing R] :
    (truncRho k M R).comp (truncDistUpOp p k M R) =
      (classicalUpOp p k R).comp (truncRho k M R) := by
  refine LinearMap.ext fun w => funext fun j => ?_
  simp only [truncDistUpOp, classicalUpOp, LinearMap.comp_apply, LinearMap.sum_apply,
    Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ =>
    congrFun (LinearMap.congr_fun (truncRho_comp_truncStepOp p a k M R) w) j

/-- Every `momentFiltration m R` is invariant under every step operator `γ_a`. -/
theorem distStepOp_mem_momentFiltration (p a : ℕ) {m : ℕ} {R : Type*} [CommRing R]
    {μ : DistMoment R} (hμ : μ ∈ momentFiltration m R) :
    distStepOp p a R μ ∈ momentFiltration m R := by
  rw [mem_momentFiltration_iff] at hμ ⊢
  intro j hj
  change ∑ uv ∈ Finset.antidiagonal j, _ = 0
  refine Finset.sum_eq_zero fun uv huv => ?_
  have hsum : uv.1 + uv.2 = j := Finset.mem_antidiagonal.mp huv
  rw [hμ uv.1 (by omega), mul_zero]

/-- Invariance of `ker(specializeRho k R)` under `distUpOp`. -/
theorem distUpOp_mem_ker_specializeRho (p : ℕ) {k : ℕ} {R : Type*} [CommRing R]
    {μ : DistMoment R} (hμ : μ ∈ LinearMap.ker (specializeRho k R)) :
    distUpOp p R μ ∈ LinearMap.ker (specializeRho k R) := by
  rw [LinearMap.mem_ker] at hμ ⊢
  have hcomp := LinearMap.congr_fun (specializeRho_comp_distUpOp p k R) μ
  simp only [LinearMap.comp_apply] at hcomp
  rw [hcomp, hμ, map_zero]

/-- Fundamental `p`-adic slope contraction on `momentFiltration m R`. -/
theorem distStepOp_eq_pow_smul_on_filtration (p a : ℕ) {m : ℕ} {R : Type*} [CommRing R]
    {μ : DistMoment R} (hμ : μ ∈ momentFiltration m R) :
    ∃ q : DistMoment R, distStepOp p a R μ = (p : R) ^ m • q := by
  refine ⟨fun j => ∑ uv ∈ (Finset.antidiagonal j).filter (fun uv => m ≤ uv.1),
    (Nat.choose j uv.1 : R) * (a : R) ^ uv.2 *
      (p : R) ^ (if m ≤ uv.1 then uv.1 - m else 0) * μ uv.1, funext fun j => ?_⟩
  change ∑ uv ∈ Finset.antidiagonal j, _ = (p : R) ^ m * ∑ uv ∈ _, _
  rw [Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal j) (fun uv => m ≤ uv.1)]
  have hlow : ∑ uv ∈ (Finset.antidiagonal j).filter (fun uv => ¬ m ≤ uv.1),
      (Nat.choose j uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * μ uv.1 = 0 :=
    Finset.sum_eq_zero fun uv huv => by
      rw [(mem_momentFiltration_iff m μ).mp hμ uv.1 (not_le.mp (Finset.mem_filter.mp huv).2),
        mul_zero]
  rw [hlow, add_zero]
  refine Finset.sum_congr rfl fun uv huv => ?_
  have hmle : m ≤ uv.1 := (Finset.mem_filter.mp huv).2
  simp only [hmle, ↓reduceIte]
  rw [show (p : R) ^ uv.1 = (p : R) ^ m * (p : R) ^ (uv.1 - m) by
    rw [← pow_add, Nat.add_sub_cancel' hmle]]
  ring

/-- Divisibility of `distUpOp p R μ j` by `(p : R) ^ (k + 1)` on `ker(specializeRho k R)`. -/
theorem dvd_distUpOp_on_ker_specializeRho (p : ℕ) {k : ℕ} {R : Type*} [CommRing R]
    {μ : DistMoment R} (hμ : μ ∈ LinearMap.ker (specializeRho k R)) (j : ℕ) :
    (p : R) ^ (k + 1) ∣ distUpOp p R μ j := by
  have hfil : μ ∈ momentFiltration (k + 1) R := by rwa [← ker_specializeRho_eq_momentFiltration]
  simp only [distUpOp, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.dvd_sum fun a _ => ?_
  rcases distStepOp_eq_pow_smul_on_filtration p a hfil with ⟨q, hq⟩
  exact ⟨q j, congrFun hq j⟩

/-- Critical-threshold divisibility `(p : R) ^ (k - 1) ∣ distUpOp p R μ j` for `1 ≤ k`. -/
theorem dvd_pow_sub_one_distUpOp_on_ker (p : ℕ) {k : ℕ} (hk : 1 ≤ k) {R : Type*} [CommRing R]
    {μ : DistMoment R} (hμ : μ ∈ LinearMap.ker (specializeRho k R)) (j : ℕ) :
    (p : R) ^ (k - 1) ∣ distUpOp p R μ j := by
  rcases dvd_distUpOp_on_ker_specializeRho p hμ j with ⟨q, hq⟩
  refine ⟨(p : R) ^ 2 * q, ?_⟩
  rw [hq, ← mul_assoc, ← pow_add]
  congr 2
  omega

/-- Higher-moment diagonal eigenvalue `p ^ (k + 2 + r)` of `distUpOp` at `j = k + 1 + r`. -/
theorem distUpOp_higher_diagonal_eigenvalue (p k r : ℕ) {R : Type*} [CommRing R]
    {μ : DistMoment R} (hμ : μ ∈ momentFiltration (k + 1 + r) R) :
    distUpOp p R μ (k + 1 + r) = (p : R) ^ (k + 2 + r) * μ (k + 1 + r) := by
  set m := k + 1 + r
  have hstep : ∀ a : ℕ, distStepOp p a R μ m = (p : R) ^ m * μ m := fun a => by
    change ∑ uv ∈ Finset.antidiagonal m, _ = _
    have hsingle : ∀ uv ∈ Finset.antidiagonal m, uv ≠ (m, 0) →
        (Nat.choose m uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * μ uv.1 = 0 := by
      intro uv huv hne
      have hsum : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
      have hlt : uv.1 < m := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [(mem_momentFiltration_iff m μ).mp hμ uv.1 hlt, mul_zero]
    rw [Finset.sum_eq_single (m, 0) hsingle]
    · simp [Nat.choose_self]
    · exact fun hnot => False.elim (hnot (Finset.mem_antidiagonal.mpr (Nat.add_zero m)))
  simp only [distUpOp, LinearMap.sum_apply, Finset.sum_apply, hstep, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [show k + 2 + r = m + 1 by omega, pow_succ']
  ring

/-- Scalar multiplication of an `R`-linear endomorphism. -/
def scaleLinearMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c : R) (T : M →ₗ[R] M) : M →ₗ[R] M where
  toFun x := c • T x
  map_add' x y := (congrArg (c • ·) (map_add T x y)).trans (smul_add c (T x) (T y))
  map_smul' r x := (congrArg (c • ·) (map_smul T r x)).trans (smul_comm c r (T x))

/-- Pointwise action of `scaleLinearMap`. -/
@[scoped simp] theorem scaleLinearMap_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (c : R) (T : M →ₗ[R] M) (x : M) : scaleLinearMap c T x = c • T x := rfl

/-- Weighted two-coset Manin Hecke operator `c₀ γ_0 + c₁ γ_1` on `TruncDistMoment k M R`. -/
def maninCosetTruncUp (p k M : ℕ) {R : Type*} [CommRing R] (c₀ c₁ : R) :
    TruncDistMoment k M R →ₗ[R] TruncDistMoment k M R :=
  scaleLinearMap c₀ (truncStepOp p 0 k M R) + scaleLinearMap c₁ (truncStepOp p 1 k M R)

/-- Weighted two-coset classical Hecke operator `c₀ γ_0 + c₁ γ_1` on `SymPolyMoment k R`. -/
def maninCosetClassUp (p k : ℕ) {R : Type*} [CommRing R] (c₀ c₁ : R) :
    SymPolyMoment k R →ₗ[R] SymPolyMoment k R :=
  scaleLinearMap c₀ (classicalStepOp p 0 k R) + scaleLinearMap c₁ (classicalStepOp p 1 k R)

/-- Specialization intertwining for `maninCosetTruncUp` and `maninCosetClassUp`. -/
theorem truncRho_comp_maninCosetTruncUp (p k M : ℕ) {R : Type*} [CommRing R] (c₀ c₁ : R) :
    (truncRho k M R).comp (maninCosetTruncUp p k M c₀ c₁) =
      (maninCosetClassUp p k c₀ c₁).comp (truncRho k M R) := by
  refine LinearMap.ext fun w => funext fun j => ?_
  have h0 := congrFun (LinearMap.congr_fun (truncRho_comp_truncStepOp p 0 k M R) w) j
  have h1 := congrFun (LinearMap.congr_fun (truncRho_comp_truncStepOp p 1 k M R) w) j
  simp only [maninCosetTruncUp, maninCosetClassUp, scaleLinearMap_apply, LinearMap.comp_apply,
    LinearMap.add_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply] at h0 h1 ⊢
  rw [h0, h1]

/-- Output of `maninCosetTruncUp` on `ker(truncRho k M R)` factors out `(p : R)^(k + 1)`. -/
theorem dvd_maninCosetTruncUp_on_ker {p k M : ℕ} {R : Type*} [CommRing R] (c₀ c₁ : R)
    {w : TruncDistMoment k M R} (hw : w ∈ LinearMap.ker (truncRho k M R)) :
    ∃ u ∈ LinearMap.ker (truncRho k M R),
      maninCosetTruncUp p k M c₀ c₁ w = (p : R) ^ (k + 1) • u := by
  have hstep : ∀ a : ℕ, ∃ ua ∈ LinearMap.ker (truncRho k M R),
      truncStepOp p a k M R w = (p : R) ^ (k + 1) • ua := fun a => by
    let ua : TruncDistMoment k M R := fun j =>
      ∑ uv ∈ (Finset.antidiagonal j.1).filter (fun uv => k + 1 ≤ uv.1),
        if h : uv.1 < k + 1 + M then
          (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 *
            (p : R) ^ (if k + 1 ≤ uv.1 then uv.1 - (k + 1) else 0) * w ⟨uv.1, h⟩
        else 0
    have hua_ker : ua ∈ LinearMap.ker (truncRho k M R) := by
      ext j
      change ua ⟨j.1, _⟩ = 0
      refine Finset.sum_eq_zero fun uv huv => ?_
      have hsum : uv.1 + uv.2 = j.1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp huv).1
      have hge : k + 1 ≤ uv.1 := (Finset.mem_filter.mp huv).2
      omega
    refine ⟨ua, hua_ker, funext fun j => ?_⟩
    change (∑ uv ∈ Finset.antidiagonal j.1, _) = (p : R) ^ (k + 1) * ∑ uv ∈ _, _
    rw [Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal j.1) (fun uv => k + 1 ≤ uv.1)]
    have hlow : ∑ uv ∈ (Finset.antidiagonal j.1).filter (fun uv => ¬ k + 1 ≤ uv.1),
        (if h : uv.1 < k + 1 + M then
          (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w ⟨uv.1, h⟩
        else 0) = 0 := Finset.sum_eq_zero fun uv huv => by
      have hlt : uv.1 < k + 1 := not_le.mp (Finset.mem_filter.mp huv).2
      have hltM : uv.1 < k + 1 + M := by omega
      have hw0 : w ⟨uv.1, hltM⟩ = 0 := congrFun (LinearMap.mem_ker.mp hw) ⟨uv.1, hlt⟩
      simp only [hltM, ↓reduceDIte, hw0, mul_zero]
    rw [hlow, add_zero]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have hge : k + 1 ≤ uv.1 := (Finset.mem_filter.mp huv).2
    split_ifs with h
    · rw [show (p : R) ^ uv.1 = (p : R) ^ (k + 1) * (p : R) ^ (uv.1 - (k + 1)) by
        rw [← pow_add, Nat.add_sub_cancel' hge]]
      ring
    · ring
  rcases hstep 0 with ⟨u0, hu0k, hu0⟩
  rcases hstep 1 with ⟨u1, hu1k, hu1⟩
  refine ⟨c₀ • u0 + c₁ • u1, Submodule.add_mem _ (Submodule.smul_mem _ c₀ hu0k)
    (Submodule.smul_mem _ c₁ hu1k), ?_⟩
  change c₀ • truncStepOp p 0 k M R w + c₁ • truncStepOp p 1 k M R w = _
  rw [hu0, hu1, smul_add, smul_comm c₀, smul_comm c₁]

/-! ### Abstract Split-Extension Eigenspace Control Equivalences -/

/-- Abstract split operator extension `(D, V, rho, sectionMap, upDist, upClass)` of `R`-modules. -/
structure ModSymExtension (R D V : Type*)
    [CommRing R] [AddCommGroup D] [Module R D] [AddCommGroup V] [Module R V] where
  /-- Specialization linear map `ρ : D →ₗ[R] V`. -/
  rho : D →ₗ[R] V
  /-- Right section `V →ₗ[R] D` splitting `rho`. -/
  sectionMap : V →ₗ[R] D
  /-- Upper-module endomorphism `U_D : D →ₗ[R] D`. -/
  upDist : D →ₗ[R] D
  /-- Classical Hecke operator `U_V : V →ₗ[R] V`. -/
  upClass : V →ₗ[R] V

/-- Compatibility predicate on `E : ModSymExtension R D V`. -/
def IsCompatibleExtension {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) : Prop :=
  E.rho.comp E.sectionMap = LinearMap.id ∧ E.rho.comp E.upDist = E.upClass.comp E.rho

/-- Definitional characterization of `IsCompatibleExtension`. -/
theorem isCompatibleExtension_iff {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) :
    IsCompatibleExtension E ↔
      E.rho.comp E.sectionMap = LinearMap.id ∧ E.rho.comp E.upDist = E.upClass.comp E.rho :=
  Iff.rfl

/-- Canonical finite-accuracy extension attached to `maninCosetTruncUp`. -/
def maninTruncExtension (p k M : ℕ) {R : Type*} [CommRing R] (c₀ c₁ : R) :
    ModSymExtension R (TruncDistMoment k M R) (SymPolyMoment k R) where
  rho := truncRho k M R
  sectionMap := truncZeroExtend k M R
  upDist := maninCosetTruncUp p k M c₀ c₁
  upClass := maninCosetClassUp p k c₀ c₁

/-- Every `maninTruncExtension` satisfies `IsCompatibleExtension`. -/
theorem isCompatibleExtension_maninTrunc (p k M : ℕ) {R : Type*} [CommRing R] (c₀ c₁ : R) :
    IsCompatibleExtension (maninTruncExtension p k M c₀ c₁) :=
  ⟨truncRho_comp_truncZeroExtend k M R, truncRho_comp_maninCosetTruncUp p k M c₀ c₁⟩

/-- Induced Hecke endomorphism on `LinearMap.ker E.rho`. -/
def kerUpEndo {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D] [AddCommGroup V]
    [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E) :
    LinearMap.ker E.rho →ₗ[R] LinearMap.ker E.rho where
  toFun x := ⟨E.upDist x.1, LinearMap.mem_ker.mpr ((LinearMap.congr_fun hcomp.2 x.1).trans
    ((congrArg E.upClass (LinearMap.mem_ker.mp x.2)).trans (map_zero E.upClass)))⟩
  map_add' x y := Subtype.ext (map_add E.upDist x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul E.upDist r x.1)

/-- Spectral shift operator `x ↦ T x - α • x` on an `R`-module `M`. -/
def eigenShiftOp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M) (α : R) : M →ₗ[R] M where
  toFun x := T x - α • x
  map_add' x y := (congrArg₂ (· - ·) (map_add T x y) (smul_add α x y)).trans
    (sub_add_sub_comm (T x) (α • x) (T y) (α • y)).symm
  map_smul' r x := (congrArg₂ (· - ·) (map_smul T r x) (smul_comm r α x).symm).trans
    (smul_sub r (T x) (α • x)).symm

/-- Pointwise formula for `eigenShiftOp`. -/
@[scoped simp] theorem eigenShiftOp_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M) (α : R) (x : M) : eigenShiftOp T α x = T x - α • x := rfl

/-- Membership in `ker(eigenShiftOp T α)` characterizes `α`-eigenvectors of `T`. -/
@[scoped simp] theorem mem_ker_eigenShiftOp_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (T : M →ₗ[R] M) (α : R) (x : M) :
    x ∈ LinearMap.ker (eigenShiftOp T α) ↔ T x = α • x := by
  simp only [LinearMap.mem_ker, eigenShiftOp_apply, sub_eq_zero]

/-- Generalized `α`-eigenspace `ker((T - α)^e)` of exponent `e : ℕ`. -/
def genEigenSubmodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M) (α : R) (e : ℕ) : Submodule R M := LinearMap.ker ((eigenShiftOp T α) ^ e)

/-- At exponent `1`, `genEigenSubmodule T α 1` equals `ker(eigenShiftOp T α)`. -/
theorem genEigenSubmodule_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M) (α : R) : genEigenSubmodule T α 1 = LinearMap.ker (eigenShiftOp T α) := by
  rw [genEigenSubmodule, pow_one]

/-- Specialization `E.rho` intertwines all powers of `eigenShiftOp`. -/
theorem rho_comp_eigenShiftOp_pow {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (e : ℕ) (x : D) :
    E.rho (((eigenShiftOp E.upDist α) ^ e) x) = ((eigenShiftOp E.upClass α) ^ e) (E.rho x) := by
  induction e with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change E.rho (E.upDist (((eigenShiftOp E.upDist α) ^ n) x) -
      α • ((eigenShiftOp E.upDist α) ^ n) x) = _
    have h1 := LinearMap.congr_fun hcomp.2 (((eigenShiftOp E.upDist α) ^ n) x)
    simp only [LinearMap.comp_apply] at h1
    rw [map_sub, map_smul, h1, ih]
    rfl

/-- Underlying action of `(eigenShiftOp (kerUpEndo E hcomp) α) ^ e` on `ker E.rho`. -/
theorem coe_eigenShiftOp_kerUpEndo_pow {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (e : ℕ) (w : LinearMap.ker E.rho) :
    (((eigenShiftOp (kerUpEndo E hcomp) α) ^ e) w).1 = ((eigenShiftOp E.upDist α) ^ e) w.1 := by
  induction e with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change E.upDist (((eigenShiftOp (kerUpEndo E hcomp) α) ^ n) w).1 -
      α • (((eigenShiftOp (kerUpEndo E hcomp) α) ^ n) w).1 = _
    rw [ih]
    rfl

/-- Specialization preserves `α`-eigenvectors of `E.upDist`. -/
theorem controlTo_mem {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (Φ : LinearMap.ker (eigenShiftOp E.upDist α)) :
    E.rho Φ.1 ∈ LinearMap.ker (eigenShiftOp E.upClass α) := by
  have h1 := rho_comp_eigenShiftOp_pow E hcomp α 1 Φ.1
  rw [pow_one, pow_one] at h1
  rw [LinearMap.mem_ker, ← h1, LinearMap.mem_ker.mp Φ.2, map_zero]

/-- Spectral defect of `E.sectionMap φ` lies in `LinearMap.ker E.rho`. -/
theorem controlDefect_mem {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (φ : LinearMap.ker (eigenShiftOp E.upClass α)) :
    eigenShiftOp E.upDist α (E.sectionMap φ.1) ∈ LinearMap.ker E.rho := by
  have h1 := rho_comp_eigenShiftOp_pow E hcomp α 1 (E.sectionMap φ.1)
  have hs := LinearMap.congr_fun hcomp.1 φ.1
  simp only [pow_one, LinearMap.comp_apply, LinearMap.id_apply] at h1 hs
  rw [LinearMap.mem_ker, h1, hs, LinearMap.mem_ker.mp φ.2]

/-- Subtracting `kerEquiv.symm` of the section defect produces an `α`-eigensymbol of `E.upDist`. -/
theorem controlInv_mem {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α)
    (φ : LinearMap.ker (eigenShiftOp E.upClass α)) :
    E.sectionMap φ.1 -
      (kerEquiv.symm ⟨eigenShiftOp E.upDist α (E.sectionMap φ.1),
        controlDefect_mem E hcomp α φ⟩).1 ∈ LinearMap.ker (eigenShiftOp E.upDist α) := by
  set δ : LinearMap.ker E.rho :=
    ⟨eigenShiftOp E.upDist α (E.sectionMap φ.1), controlDefect_mem E hcomp α φ⟩
  have hcoe := coe_eigenShiftOp_kerUpEndo_pow E hcomp α 1 (kerEquiv.symm δ)
  rw [pow_one, pow_one, ← hker] at hcoe
  have hk : eigenShiftOp E.upDist α (kerEquiv.symm δ).1 = δ.1 := by
    simpa only [LinearEquiv.coe_coe, kerEquiv.apply_symm_apply] using hcoe.symm
  rw [LinearMap.mem_ker, map_sub, hk, sub_self]

/-- Left-inverse identity for Stevens's eigenspace control lifting map. -/
theorem control_left_inv {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α)
    (Φ : LinearMap.ker (eigenShiftOp E.upDist α)) :
    (⟨E.sectionMap (E.rho Φ.1) -
      (kerEquiv.symm ⟨eigenShiftOp E.upDist α (E.sectionMap (E.rho Φ.1)),
        controlDefect_mem E hcomp α ⟨E.rho Φ.1, controlTo_mem E hcomp α Φ⟩⟩).1,
      controlInv_mem E hcomp α kerEquiv hker ⟨E.rho Φ.1, controlTo_mem E hcomp α Φ⟩⟩ :
      LinearMap.ker (eigenShiftOp E.upDist α)) = Φ := by
  ext
  dsimp only
  set δ : LinearMap.ker E.rho := ⟨eigenShiftOp E.upDist α (E.sectionMap (E.rho Φ.1)),
    controlDefect_mem E hcomp α ⟨E.rho Φ.1, controlTo_mem E hcomp α Φ⟩⟩
  set diff : LinearMap.ker E.rho := ⟨E.sectionMap (E.rho Φ.1) - Φ.1, by
    have hs := LinearMap.congr_fun hcomp.1 (E.rho Φ.1)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hs
    rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩
  have hdiff : kerEquiv diff = δ := by
    ext
    have hp := coe_eigenShiftOp_kerUpEndo_pow E hcomp α 1 diff
    rw [pow_one, pow_one, ← hker] at hp
    rw [show (kerEquiv diff).1 = (kerEquiv.toLinearMap diff).1 from rfl, hp]
    change eigenShiftOp E.upDist α (E.sectionMap (E.rho Φ.1) - Φ.1) = _
    rw [map_sub, LinearMap.mem_ker.mp Φ.2, sub_zero]
  rw [← hdiff, kerEquiv.symm_apply_apply]
  exact sub_sub_cancel (E.sectionMap (E.rho Φ.1)) Φ.1

/-- Right-inverse identity for Stevens's eigenspace control lifting map. -/
theorem control_right_inv {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α)
    (φ : LinearMap.ker (eigenShiftOp E.upClass α)) :
    (⟨E.rho (E.sectionMap φ.1 -
      (kerEquiv.symm ⟨eigenShiftOp E.upDist α (E.sectionMap φ.1),
        controlDefect_mem E hcomp α φ⟩).1),
      controlTo_mem E hcomp α ⟨_, controlInv_mem E hcomp α kerEquiv hker φ⟩⟩ :
      LinearMap.ker (eigenShiftOp E.upClass α)) = φ := by
  ext
  dsimp only
  have hs := LinearMap.congr_fun hcomp.1 φ.1
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hs
  rw [map_sub, hs, LinearMap.mem_ker.mp (kerEquiv.symm _).2, sub_zero]

/-- Abstract eigenspace control equivalence: for a compatible split extension `E`, `E.rho`
restricts to `ker(U_D - α) ≃ₗ[R] ker(U_V - α)` given an equivalence `kerEquiv` equal to
`U_D|_{ker ρ} - α`. -/
def controlLinearEquiv {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α) :
    LinearMap.ker (eigenShiftOp E.upDist α) ≃ₗ[R] LinearMap.ker (eigenShiftOp E.upClass α) where
  toFun Φ := ⟨E.rho Φ.1, controlTo_mem E hcomp α Φ⟩
  map_add' Φ₁ Φ₂ := Subtype.ext (map_add E.rho Φ₁.1 Φ₂.1)
  map_smul' r Φ := Subtype.ext (map_smul E.rho r Φ.1)
  invFun φ := ⟨E.sectionMap φ.1 -
    (kerEquiv.symm ⟨eigenShiftOp E.upDist α (E.sectionMap φ.1),
      controlDefect_mem E hcomp α φ⟩).1, controlInv_mem E hcomp α kerEquiv hker φ⟩
  left_inv := control_left_inv E hcomp α kerEquiv hker
  right_inv := control_right_inv E hcomp α kerEquiv hker

/-- Specializing `controlLinearEquiv.symm φ` recovers `φ`. -/
@[scoped simp] theorem rho_controlLinearEquiv_symm {R D V : Type*} [CommRing R] [AddCommGroup D]
    [Module R D] [AddCommGroup V] [Module R V] (E : ModSymExtension R D V)
    (hcomp : IsCompatibleExtension E) (α : R)
    (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α)
    (φ : LinearMap.ker (eigenShiftOp E.upClass α)) :
    E.rho ((controlLinearEquiv E hcomp α kerEquiv hker).symm φ).1 = φ.1 :=
  congrArg Subtype.val ((controlLinearEquiv E hcomp α kerEquiv hker).apply_symm_apply φ)

/-- Uniqueness of overconvergent lifting on the `α`-eigenspace. -/
theorem eq_of_rho_eq_on_eigenspace {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α)
    {Φ₁ Φ₂ : D} (h₁ : E.upDist Φ₁ = α • Φ₁) (h₂ : E.upDist Φ₂ = α • Φ₂)
    (hrho : E.rho Φ₁ = E.rho Φ₂) : Φ₁ = Φ₂ := by
  let ceq := controlLinearEquiv E hcomp α kerEquiv hker
  have himg : ceq ⟨Φ₁, (mem_ker_eigenShiftOp_iff _ α Φ₁).mpr h₁⟩ =
      ceq ⟨Φ₂, (mem_ker_eigenShiftOp_iff _ α Φ₂).mpr h₂⟩ := Subtype.ext hrho
  exact congrArg Subtype.val (ceq.injective himg)

/-- `n`-fold self-composition of an `R`-linear automorphism `M ≃ₗ[R] M`. -/
def iterLinearEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] M) : ℕ → (M ≃ₗ[R] M)
  | 0 => LinearEquiv.refl R M
  | n + 1 => (iterLinearEquiv e n).trans e

/-- Underlying linear map of `iterLinearEquiv e n` equals `(e.toLinearMap) ^ n`. -/
theorem iterLinearEquiv_toLinearMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] M) (n : ℕ) : (iterLinearEquiv e n).toLinearMap = (e.toLinearMap) ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    ext x
    simp only [iterLinearEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      pow_succ', mul_apply_eq_comp]
    have hm := LinearMap.congr_fun ih x
    simp only [LinearEquiv.coe_toLinearMap] at hm
    rw [hm]

/-- Rewriting `genEigenSubmodule T α n` as the `0`-eigenspace of `(eigenShiftOp T α) ^ n`. -/
theorem genEigen_eq_ker_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M) (α : R) (n : ℕ) :
    genEigenSubmodule T α n = LinearMap.ker (eigenShiftOp ((eigenShiftOp T α) ^ n) 0) := by
  ext x
  simp only [genEigenSubmodule, LinearMap.mem_ker, eigenShiftOp_apply, zero_smul, sub_zero]

/-- Compatibility between `iterLinearEquiv kerEquiv n` and the iterated kernel endomorphism. -/
theorem iterKerEquiv_eq_shiftZero {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α) (n : ℕ) :
    (iterLinearEquiv kerEquiv n).toLinearMap =
      eigenShiftOp (kerUpEndo ⟨E.rho, E.sectionMap, (eigenShiftOp E.upDist α) ^ n,
        (eigenShiftOp E.upClass α) ^ n⟩ ⟨hcomp.1, LinearMap.ext (rho_comp_eigenShiftOp_pow
          E hcomp α n)⟩) 0 := by
  rw [iterLinearEquiv_toLinearMap, hker]
  ext w
  change (((eigenShiftOp (kerUpEndo E hcomp) α) ^ n) w).1 =
    (((eigenShiftOp E.upDist α) ^ n) w.1 - (0 : R) • w.1)
  rw [zero_smul, sub_zero]
  exact coe_eigenShiftOp_kerUpEndo_pow E hcomp α n w

/-- **Generalized-Eigenspace Control Isomorphism** for every exponent `n : ℕ`. -/
def genControlLinearEquiv {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α) (n : ℕ) :
    genEigenSubmodule E.upDist α n ≃ₗ[R] genEigenSubmodule E.upClass α n :=
  (LinearEquiv.ofEq _ _ (genEigen_eq_ker_zero E.upDist α n)).trans
    ((controlLinearEquiv ⟨E.rho, E.sectionMap, (eigenShiftOp E.upDist α) ^ n,
        (eigenShiftOp E.upClass α) ^ n⟩ ⟨hcomp.1, LinearMap.ext (rho_comp_eigenShiftOp_pow
          E hcomp α n)⟩ 0 (iterLinearEquiv kerEquiv n)
        (iterKerEquiv_eq_shiftZero E hcomp α kerEquiv hker n)).trans
      (LinearEquiv.ofEq _ _ (genEigen_eq_ker_zero E.upClass α n).symm))

/-- Forward map of `genControlLinearEquiv` acts by `E.rho`. -/
theorem genControlLinearEquiv_apply {R D V : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup V] [Module R V] (E : ModSymExtension R D V) (hcomp : IsCompatibleExtension E)
    (α : R) (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α)
    (n : ℕ) (Φ : genEigenSubmodule E.upDist α n) :
    (genControlLinearEquiv E hcomp α kerEquiv hker n Φ).1 = E.rho Φ.1 := rfl

/-- Finite geometric Neumann partial sum `∑ i ∈ range B, N ^ i`. -/
def neumannSum {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (N : W →ₗ[R] W) (B : ℕ) : W →ₗ[R] W := ∑ i ∈ Finset.range B, N ^ i

/-- Right and left telescoping identities for `neumannSum N B`. -/
theorem neumannSum_telescoping {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (N : W →ₗ[R] W) (B : ℕ) (w : W) : neumannSum N B (w - N w) = w - (N ^ B) w ∧
      neumannSum N B w - N (neumannSum N B w) = w - (N ^ B) w := by
  induction B with
  | zero => simp [neumannSum]
  | succ m ih =>
    rcases ih with ⟨ihR, ihL⟩
    simp only [neumannSum, Finset.sum_range_succ, LinearMap.add_apply, map_add] at ihR ihL ⊢
    refine ⟨?_, ?_⟩
    · rw [ihR, map_sub, pow_succ, mul_apply_eq_comp]
      abel
    · rw [show N ((N ^ m) w) = (N ^ (m + 1)) w by rw [pow_succ', mul_apply_eq_comp]]
      rw [show (∑ x ∈ Finset.range m, N ^ x) w + (N ^ m) w -
        (N ((∑ x ∈ Finset.range m, N ^ x) w) + (N ^ (m + 1)) w) =
        ((∑ x ∈ Finset.range m, N ^ x) w - N ((∑ x ∈ Finset.range m, N ^ x) w)) +
        (N ^ m) w - (N ^ (m + 1)) w by abel, ihL]
      abel

/-- Left-inverse identity for the geometric Neumann inverse of `eigenShiftOp T α`. -/
theorem neumann_left_inv {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (T : W →ₗ[R] W) (α α_inv : R) (hα : α * α_inv = 1) (B : ℕ)
    (hnil : (scaleLinearMap α_inv T) ^ B = 0) :
    Function.LeftInverse (fun w => -(α_inv • neumannSum (scaleLinearMap α_inv T) B w))
      (eigenShiftOp T α) := fun w => by
  dsimp only
  rw [← map_smul (neumannSum (scaleLinearMap α_inv T) B)]
  have hrel : α_inv • eigenShiftOp T α w = -(w - scaleLinearMap α_inv T w) := by
    rw [eigenShiftOp_apply, smul_sub, smul_smul, mul_comm α_inv α, hα, one_smul,
      scaleLinearMap_apply]
    abel
  rw [hrel, map_neg, neg_neg, (neumannSum_telescoping _ B w).1, hnil, LinearMap.zero_apply,
    sub_zero]

/-- Right-inverse identity for the geometric Neumann inverse of `eigenShiftOp T α`. -/
theorem neumann_right_inv {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (T : W →ₗ[R] W) (α α_inv : R) (hα : α * α_inv = 1) (B : ℕ)
    (hnil : (scaleLinearMap α_inv T) ^ B = 0) :
    Function.RightInverse (fun w => -(α_inv • neumannSum (scaleLinearMap α_inv T) B w))
      (eigenShiftOp T α) := fun w => by
  dsimp only
  set s := neumannSum (scaleLinearMap α_inv T) B w
  rw [map_neg, eigenShiftOp_apply, map_smul, smul_smul, hα, one_smul]
  rw [show -(α_inv • T s - s) = s - scaleLinearMap α_inv T s by
    rw [scaleLinearMap_apply]
    abel, (neumannSum_telescoping _ B w).2, hnil, LinearMap.zero_apply, sub_zero]

/-- Geometric Neumann equivalence inverting `T - α` when `(scaleLinearMap α_inv T)^B = 0`. -/
def neumannKernelEquiv {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (T : W →ₗ[R] W) (α α_inv : R) (hα : α * α_inv = 1) (B : ℕ)
    (hnil : (scaleLinearMap α_inv T) ^ B = 0) : W ≃ₗ[R] W where
  toFun := eigenShiftOp T α
  map_add' x y := map_add (eigenShiftOp T α) x y
  map_smul' r x := map_smul (eigenShiftOp T α) r x
  invFun w := -(α_inv • neumannSum (scaleLinearMap α_inv T) B w)
  left_inv := neumann_left_inv T α α_inv hα B hnil
  right_inv := neumann_right_inv T α α_inv hα B hnil

/-- Underlying linear map of `neumannKernelEquiv` equals `eigenShiftOp T α`. -/
theorem neumannKernelEquiv_toLinearMap {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (T : W →ₗ[R] W) (α α_inv : R) (hα : α * α_inv = 1) (B : ℕ)
    (hnil : (scaleLinearMap α_inv T) ^ B = 0) :
    (neumannKernelEquiv T α α_inv hα B hnil).toLinearMap = eigenShiftOp T α := rfl

/-- Prime-power nilpotency of the scaled higher-moment Hecke operator modulo `p ^ N`. -/
theorem pow_kerUpEndo_manin_eq_zero_mod_pow (p k M N : ℕ) (c₀ c₁ α_inv : ZMod (p ^ N)) :
    (scaleLinearMap α_inv (kerUpEndo (maninTruncExtension p k M c₀ c₁)
      (isCompatibleExtension_maninTrunc p k M c₀ c₁))) ^ N = 0 := by
  set E := maninTruncExtension p k M c₀ c₁
  set hcomp := isCompatibleExtension_maninTrunc p k M c₀ c₁
  set K := scaleLinearMap α_inv (kerUpEndo E hcomp)
  have hiter : ∀ (n : ℕ) (w : LinearMap.ker E.rho),
      ∃ u : LinearMap.ker E.rho, ((K ^ n) w) = (((p : ZMod (p ^ N)) ^ (k + 1)) ^ n) • u := by
    intro n
    induction n with
    | zero => exact fun w => ⟨w, by simp⟩
    | succ m ih =>
      intro w
      rcases ih w with ⟨u, hu⟩
      rcases dvd_maninCosetTruncUp_on_ker c₀ c₁ u.2 with ⟨v, hvk, hv⟩
      let vk : LinearMap.ker E.rho := ⟨α_inv • v, Submodule.smul_mem _ α_inv hvk⟩
      refine ⟨vk, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hu, map_smul]
      ext j
      change (((p : ZMod (p ^ N)) ^ (k + 1)) ^ m • (α_inv • (E.upDist u.1))) j =
        ((((p : ZMod (p ^ N)) ^ (k + 1)) ^ (m + 1)) • vk.1) j
      have hv_eq : E.upDist u.1 = (p : ZMod (p ^ N)) ^ (k + 1) • v := hv
      rw [hv_eq]
      simp only [vk, Pi.smul_apply, smul_eq_mul, pow_succ']
      ring
  ext w j
  rcases hiter N w with ⟨u, hu⟩
  rw [hu]
  have hpzero : ((p : ZMod (p ^ N)) ^ (k + 1)) ^ N = 0 := by
    rw [← pow_mul, mul_comm (k + 1) N, pow_mul,
      show (p : ZMod (p ^ N)) ^ N = ((p ^ N : ℕ) : ZMod (p ^ N)) from (Nat.cast_pow p N).symm,
      ZMod.natCast_self, zero_pow (Nat.succ_ne_zero k)]
  simp only [hpzero, zero_smul, ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.zero_apply]

/-- Control equivalence for `maninCosetTruncUp` modulo `p ^ N` when `α * α_inv = 1`,
obtained via the finite Neumann inverse on `ker(truncRho k M (ZMod (p ^ N)))`. -/
def maninModPowControlEquiv (p k M N : ℕ) (c₀ c₁ α α_inv : ZMod (p ^ N)) (hα : α * α_inv = 1) :
    LinearMap.ker (eigenShiftOp (maninCosetTruncUp p k M c₀ c₁) α) ≃ₗ[ZMod (p ^ N)]
      LinearMap.ker (eigenShiftOp (maninCosetClassUp p k c₀ c₁) α) :=
  controlLinearEquiv (maninTruncExtension p k M c₀ c₁)
    (isCompatibleExtension_maninTrunc p k M c₀ c₁) α
    (neumannKernelEquiv (kerUpEndo (maninTruncExtension p k M c₀ c₁)
      (isCompatibleExtension_maninTrunc p k M c₀ c₁)) α α_inv hα N
      (pow_kerUpEndo_manin_eq_zero_mod_pow p k M N c₀ c₁ α_inv)) rfl

/-- Specializing `maninModPowControlEquiv.symm φ` recovers `φ`. -/
theorem rho_maninModPowControlEquiv_symm (p k M N : ℕ) (c₀ c₁ α α_inv : ZMod (p ^ N))
    (hα : α * α_inv = 1) (φ : LinearMap.ker (eigenShiftOp (maninCosetClassUp p k c₀ c₁) α)) :
    truncRho k M (ZMod (p ^ N)) ((maninModPowControlEquiv p k M N c₀ c₁ α α_inv hα).symm φ).1 =
      φ.1 :=
  congrArg Subtype.val ((maninModPowControlEquiv p k M N c₀ c₁ α α_inv hα).apply_symm_apply φ)

private theorem kerUpEndo_manin_accuracy_one_apply (p k : ℕ) {R : Type*} [CommRing R]
    (c₀ c₁ : R) (w : LinearMap.ker (maninTruncExtension p k 1 c₀ c₁).rho) :
    (kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
      (isCompatibleExtension_maninTrunc p k 1 c₀ c₁) w).1 =
      ((c₀ + c₁) * (p : R) ^ (k + 1)) • w.1 := by
  ext j
  by_cases hj : j.1 < k + 1
  · have hw0 : w.1 j = 0 := congrFun (LinearMap.mem_ker.mp w.2) ⟨j.1, hj⟩
    have hkw := (kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
      (isCompatibleExtension_maninTrunc p k 1 c₀ c₁) w).2
    have hkw0 : (kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
        (isCompatibleExtension_maninTrunc p k 1 c₀ c₁) w).1 j = 0 :=
      congrFun (LinearMap.mem_ker.mp hkw) ⟨j.1, hj⟩
    rw [hkw0, Pi.smul_apply, hw0, smul_zero]
  · have hjeq : j.1 = k + 1 := by omega
    have hstep_top : ∀ a : ℕ, truncStepOp p a k 1 R w.1 j = (p : R) ^ (k + 1) * w.1 j := fun a => by
      change (∑ uv ∈ Finset.antidiagonal j.1, _) = _
      have hsingle : ∀ uv ∈ Finset.antidiagonal j.1, uv ≠ (k + 1, 0) →
          (if h : uv.1 < k + 1 + 1 then
            (Nat.choose j.1 uv.1 : R) * (a : R) ^ uv.2 * (p : R) ^ uv.1 * w.1 ⟨uv.1, h⟩
          else 0) = 0 := by
        intro uv huv hne
        have hsum : uv.1 + uv.2 = j.1 := Finset.mem_antidiagonal.mp huv
        have hlt : uv.1 < k + 1 := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        have hltM : uv.1 < k + 1 + 1 := by omega
        have hw0 : w.1 ⟨uv.1, hltM⟩ = 0 := congrFun (LinearMap.mem_ker.mp w.2) ⟨uv.1, hlt⟩
        simp only [hltM, ↓reduceDIte, hw0, mul_zero]
      rw [Finset.sum_eq_single (k + 1, 0) hsingle]
      · have hltM : k + 1 < k + 1 + 1 := by omega
        simp only [hltM, ↓reduceDIte, hjeq, Nat.choose_self]
        rw [show (⟨k + 1, hltM⟩ : Fin (k + 1 + 1)) = j from Fin.ext hjeq.symm]
        simp
      · exact fun hnot => False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
    change (c₀ • truncStepOp p 0 k 1 R w.1 + c₁ • truncStepOp p 1 k 1 R w.1) j = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hstep_top]
    ring

/-- Left-inverse identity for accuracy-one spectral-gap inversion on `ker(truncRho k 1 R)`. -/
theorem accOne_left_inv (p k : ℕ) {R : Type*} [CommRing R] (c₀ c₁ α δ_inv : R)
    (hδ : ((c₀ + c₁) * (p : R) ^ (k + 1) - α) * δ_inv = 1) :
    Function.LeftInverse (fun w : LinearMap.ker (maninTruncExtension p k 1 c₀ c₁).rho => δ_inv • w)
      (eigenShiftOp (kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
        (isCompatibleExtension_maninTrunc p k 1 c₀ c₁)) α) := fun w => by
  ext j
  change (δ_inv • ((kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
    (isCompatibleExtension_maninTrunc p k 1 c₀ c₁) w).1 - α • w.1)) j = w.1 j
  rw [kerUpEndo_manin_accuracy_one_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [show δ_inv * ((c₀ + c₁) * (p : R) ^ (k + 1) * w.1 j - α * w.1 j) =
    (((c₀ + c₁) * (p : R) ^ (k + 1) - α) * δ_inv) * w.1 j by ring, hδ, one_mul]

/-- Right-inverse identity for accuracy-one spectral-gap inversion on `ker(truncRho k 1 R)`. -/
theorem accOne_right_inv (p k : ℕ) {R : Type*} [CommRing R] (c₀ c₁ α δ_inv : R)
    (hδ : ((c₀ + c₁) * (p : R) ^ (k + 1) - α) * δ_inv = 1) :
    Function.RightInverse (fun w : LinearMap.ker (maninTruncExtension p k 1 c₀ c₁).rho => δ_inv • w)
      (eigenShiftOp (kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
        (isCompatibleExtension_maninTrunc p k 1 c₀ c₁)) α) := fun w => by
  ext j
  change ((kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
    (isCompatibleExtension_maninTrunc p k 1 c₀ c₁) (δ_inv • w)).1 - α • (δ_inv • w).1) j = w.1 j
  rw [map_smul, SetLike.val_smul, kerUpEndo_manin_accuracy_one_apply]
  simp only [SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show δ_inv * ((c₀ + c₁) * (p : R) ^ (k + 1) * w.1 j) - α * (δ_inv * w.1 j) =
    (((c₀ + c₁) * (p : R) ^ (k + 1) - α) * δ_inv) * w.1 j by ring, hδ, one_mul]

/-- Kernel equivalence on `ker(truncRho k 1 R)` inverting `(c₀ + c₁) * p ^ (k + 1) - α`. -/
def accuracyOneKerEquiv (p k : ℕ) {R : Type*} [CommRing R] (c₀ c₁ α δ_inv : R)
    (hδ : ((c₀ + c₁) * (p : R) ^ (k + 1) - α) * δ_inv = 1) :
    LinearMap.ker (maninTruncExtension p k 1 c₀ c₁).rho ≃ₗ[R]
      LinearMap.ker (maninTruncExtension p k 1 c₀ c₁).rho where
  toFun := eigenShiftOp (kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
    (isCompatibleExtension_maninTrunc p k 1 c₀ c₁)) α
  map_add' x y := map_add _ x y
  map_smul' r x := map_smul _ r x
  invFun w := δ_inv • w
  left_inv := accOne_left_inv p k c₀ c₁ α δ_inv hδ
  right_inv := accOne_right_inv p k c₀ c₁ α δ_inv hδ

/-- Underlying linear map of `accuracyOneKerEquiv` equals `eigenShiftOp`. -/
theorem accuracyOneKerEquiv_toLinearMap (p k : ℕ) {R : Type*} [CommRing R] (c₀ c₁ α δ_inv : R)
    (hδ : ((c₀ + c₁) * (p : R) ^ (k + 1) - α) * δ_inv = 1) :
    (accuracyOneKerEquiv p k c₀ c₁ α δ_inv hδ).toLinearMap =
      eigenShiftOp (kerUpEndo (maninTruncExtension p k 1 c₀ c₁)
        (isCompatibleExtension_maninTrunc p k 1 c₀ c₁)) α := rfl

/-- Accuracy-one (`M = 1`) control equivalence for `maninCosetTruncUp` over `R` when
`(c₀ + c₁) * p ^ (k + 1) - α` has a right inverse `δ_inv`. -/
def accuracyOneSlopeControlEquiv (p k : ℕ) {R : Type*} [CommRing R] (c₀ c₁ α δ_inv : R)
    (hδ : ((c₀ + c₁) * (p : R) ^ (k + 1) - α) * δ_inv = 1) :
    LinearMap.ker (eigenShiftOp (maninCosetTruncUp p k 1 c₀ c₁) α) ≃ₗ[R]
      LinearMap.ker (eigenShiftOp (maninCosetClassUp p k c₀ c₁) α) :=
  controlLinearEquiv (maninTruncExtension p k 1 c₀ c₁)
    (isCompatibleExtension_maninTrunc p k 1 c₀ c₁) α
    (accuracyOneKerEquiv p k c₀ c₁ α δ_inv hδ) rfl

/-- Specializing `accuracyOneSlopeControlEquiv.symm φ` recovers `φ`. -/
theorem rho_accuracyOneSlopeControlEquiv_symm (p k : ℕ) {R : Type*} [CommRing R]
    (c₀ c₁ α δ_inv : R) (hδ : ((c₀ + c₁) * (p : R) ^ (k + 1) - α) * δ_inv = 1)
    (φ : LinearMap.ker (eigenShiftOp (maninCosetClassUp p k c₀ c₁) α)) :
    truncRho k 1 R ((accuracyOneSlopeControlEquiv p k c₀ c₁ α δ_inv hδ).symm φ).1 = φ.1 :=
  congrArg Subtype.val ((accuracyOneSlopeControlEquiv p k c₀ c₁ α δ_inv hδ).apply_symm_apply φ)

/-! ### Formal `p`-Depletion, Coordinate Evaluation, and Two-Factor Euler Multipliers -/

/-- One-factor `p`-adic Euler multiplier `1 - α_inv * chi_p * p ^ j`. -/
def eulerFactorOne {R : Type*} [CommRing R] (p j : ℕ) (α_inv chi_p : R) : R :=
  1 - α_inv * chi_p * (p : R) ^ j

/-- Explicit formula for `eulerFactorOne`. -/
@[scoped simp] theorem eulerFactorOne_def {R : Type*} [CommRing R] (p j : ℕ) (α_inv chi_p : R) :
    eulerFactorOne p j α_inv chi_p = 1 - α_inv * chi_p * (p : R) ^ j := rfl

/-- The `p`-depletion twist operator `μ ↦ μ - (α_inv * chi_p) • (μ | γ_0)` on `DistMoment R`. -/
def pDepleteDist (p : ℕ) {R : Type*} [CommRing R] (α_inv chi_p : R) :
    DistMoment R →ₗ[R] DistMoment R :=
  LinearMap.id - scaleLinearMap (α_inv * chi_p) (distStepOp p 0 R)

/-- Moment formula for `pDepleteDist`: evaluating at `j` multiplies by `eulerFactorOne`. -/
@[scoped simp] theorem pDepleteDist_apply {p : ℕ} {R : Type*} [CommRing R] (α_inv chi_p : R)
    (μ : DistMoment R) (j : ℕ) :
    pDepleteDist p α_inv chi_p μ j = eulerFactorOne p j α_inv chi_p * μ j := by
  simp only [pDepleteDist, LinearMap.sub_apply, LinearMap.id_apply, scaleLinearMap_apply,
    Pi.sub_apply, Pi.smul_apply, distStepOp_zero_apply, smul_eq_mul, eulerFactorOne]
  ring

/-- Formal `p`-depleted `j`-th moment coordinate evaluation on `DistMoment R`. -/
def amiceVeluEval (p j : ℕ) {R : Type*} [CommRing R] (α_inv chi_p : R) : DistMoment R →ₗ[R] R where
  toFun μ := pDepleteDist p α_inv chi_p μ j
  map_add' μ₁ μ₂ := congrFun (map_add (pDepleteDist p α_inv chi_p) μ₁ μ₂) j
  map_smul' r μ := congrFun (map_smul (pDepleteDist p α_inv chi_p) r μ) j

/-- Truncated Amice-Velu-Vishik Mellin evaluation on `TruncDistMoment k M R`. -/
def truncAmiceVeluEval (p k M : ℕ) {R : Type*} [CommRing R] (α_inv chi_p : R)
    (j : Fin (k + 1)) : TruncDistMoment k M R →ₗ[R] R :=
  (LinearMap.proj ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right (k + 1) M)⟩).comp
    (LinearMap.id - scaleLinearMap (α_inv * chi_p) (truncStepOp p 0 k M R))

/-- Compatibility of `amiceVeluEval` with specialization `specializeRho k R`. -/
theorem amiceVeluEval_eq_classical_moment (p k : ℕ) {R : Type*} [CommRing R]
    (α_inv chi_p : R) (μ : DistMoment R) (j : Fin (k + 1)) :
    amiceVeluEval p j.1 α_inv chi_p μ =
      eulerFactorOne p j.1 α_inv chi_p * specializeRho k R μ j := by
  simp only [amiceVeluEval, LinearMap.coe_mk, AddHom.coe_mk, pDepleteDist_apply,
    specializeRho_apply]

/-- Evaluating `truncAmiceVeluEval` at coordinate `j` on the lifted eigenvector
`controlLinearEquiv.symm φ` scales `φ.1 j` by `eulerFactorOne p j.1 α_inv chi_p`. -/
theorem truncAmiceVeluEval_controlLift (p k M : ℕ) {R : Type*} [CommRing R]
    (E : ModSymExtension R (TruncDistMoment k M R) (SymPolyMoment k R))
    (hrho : E.rho = truncRho k M R) (hcomp : IsCompatibleExtension E) (α α_inv chi_p : R)
    (kerEquiv : LinearMap.ker E.rho ≃ₗ[R] LinearMap.ker E.rho)
    (hker : kerEquiv.toLinearMap = eigenShiftOp (kerUpEndo E hcomp) α)
    (φ : LinearMap.ker (eigenShiftOp E.upClass α)) (j : Fin (k + 1)) :
    truncAmiceVeluEval p k M α_inv chi_p j ((controlLinearEquiv E hcomp α kerEquiv hker).symm φ).1 =
      eulerFactorOne p j.1 α_inv chi_p * φ.1 j := by
  set Φ := ((controlLinearEquiv E hcomp α kerEquiv hker).symm φ).1
  have hspec : truncRho k M R Φ = φ.1 :=
    hrho ▸ rho_controlLinearEquiv_symm E hcomp α kerEquiv hker φ
  have hjval : Φ ⟨j.1, by omega⟩ = φ.1 j := congrFun hspec j
  have h0 : truncStepOp p 0 k M R Φ ⟨j.1, by omega⟩ = (p : R) ^ j.1 * φ.1 j := by
    change (∑ uv ∈ Finset.antidiagonal j.1,
      if h : uv.1 < k + 1 + M then
        (Nat.choose j.1 uv.1 : R) * ((0 : ℕ) : R) ^ uv.2 * (p : R) ^ uv.1 * Φ ⟨uv.1, h⟩
      else 0) = _
    simp only [Nat.cast_zero]
    have hsingle : ∀ uv ∈ Finset.antidiagonal j.1, uv ≠ (j.1, 0) →
        (if h : uv.1 < k + 1 + M then
          (Nat.choose j.1 uv.1 : R) * (0 : R) ^ uv.2 * (p : R) ^ uv.1 * Φ ⟨uv.1, h⟩
        else 0) = 0 := by
      intro uv huv hne
      have hsum : uv.1 + uv.2 = j.1 := Finset.mem_antidiagonal.mp huv
      have huv2 : uv.2 ≠ 0 := fun hz => hne (Prod.ext (by omega) hz)
      split_ifs with h
      · rw [zero_pow huv2, mul_zero, zero_mul, zero_mul]
      · rfl
    rw [Finset.sum_eq_single (j.1, 0) hsingle]
    · have hltM : j.1 < k + 1 + M := by omega
      simp only [hltM, ↓reduceDIte, Nat.choose_self, hjval]
      simp
    · exact fun hnot => False.elim (hnot (Finset.mem_antidiagonal.mpr (Nat.add_zero j.1)))
  change Φ ⟨j.1, by omega⟩ - (α_inv * chi_p) * truncStepOp p 0 k M R Φ ⟨j.1, by omega⟩ = _
  rw [hjval, h0, eulerFactorOne]
  ring

/-- Two-factor `p`-stabilized Euler multiplier `(1 - α_inv * p ^ j) * (1 - β * p_inv ^ (j + 1))`. -/
def eulerFactorTwo {R : Type*} [CommRing R] (p j : ℕ) (α_inv β p_inv : R) : R :=
  (1 - α_inv * (p : R) ^ j) * (1 - β * p_inv ^ (j + 1))

/-- **Hecke Determinant Dual Symmetry of `eulerFactorTwo`** when `α * β = ε_p * p ^ (d + 1)`. -/
theorem eulerFactorTwo_eq_dual_of_hecke_det {R : Type*} [CommRing R] {p d j : ℕ} (hj : j ≤ d)
    {α α_inv β ε_p p_inv : R} (hα : α * α_inv = 1) (hp : (p : R) * p_inv = 1)
    (hdet : α * β = ε_p * (p : R) ^ (d + 1)) : eulerFactorTwo p j α_inv β p_inv =
      (1 - α_inv * (p : R) ^ j) * (1 - α_inv * ε_p * (p : R) ^ (d - j)) := by
  rw [eulerFactorTwo]
  congr 1
  have hβ : β = α_inv * ε_p * (p : R) ^ (d + 1) := by
    rw [show β = (α_inv * α) * β by rw [mul_comm α_inv α, hα, one_mul], mul_assoc, hdet]
    ring
  have hpow : (p : R) ^ (d + 1) * p_inv ^ (j + 1) = (p : R) ^ (d - j) := by
    rw [show d + 1 = (d - j) + (j + 1) by omega, pow_add, mul_assoc, ← mul_pow, hp,
      one_pow, mul_one]
  rw [hβ, mul_assoc (α_inv * ε_p), hpow]

end PaperLib.NumberTheory.EulerSystems.PollackModsymCtl
