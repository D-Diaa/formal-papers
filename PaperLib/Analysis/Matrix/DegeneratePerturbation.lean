module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Second-Order Degenerate Matrix Perturbation Theory and Effective Hamiltonians

This module develops finite-dimensional degenerate eigenvalue and eigenvector perturbation theory
(Schrieffer–Wolff / Bloch / Schur–Feshbach–Löwdin effective Hamiltonian reduction) on
`Matrix n n R` over commutative rings, fields, and nontrivially normed fields:

1. **Spectral projector splitting and reduced resolvent**: the complementary idempotent
   `Matrix.degProjCompl P = 1 - P` and the algebraic reduced resolvent predicate
   `Matrix.IsReducedResolvent P F₀ f₀ G` (`G * P = 0`, `P * G = 0`,
   `G * (f₀ • 1 - F₀) = 1 - P`, `(f₀ • 1 - F₀) * G = 1 - P`), establishing automatic idempotence
   of `P`, commutation of `P`, `G`, and `F₀`, uniqueness of `G`, eigenspace characterization
   `F₀ *ᵥ v = f₀ • v ↔ P *ᵥ v = v`, similarity equivariance, and canonical diagonal constructors
   `Matrix.degDiagProj` and `Matrix.reducedResolventDiag`.
2. **Exact algebraic Schur–Feshbach / Löwdin reduction**: for any perturbed eigenpair
   `(F₀ + ε • V) *ᵥ v = f • v`, the exact `Q`-equation, `P`-equation, and nonlinear master equation
   `f₀ • v₀ + ε • ((P * V * P) *ᵥ v₀) + ε ^ 2 • ((P * V * G_f * V) *ᵥ v) = f • v₀`.
3. **Second-order perturbation hierarchy and effective Hamiltonian**: exact quartic residual
   expansion, formal polynomial `X ^ 3 ∣ ·` equivalence in `R[X]`, analytic `O(ε³)` equivalence
   at `𝓝 0` over `[NontriviallyNormedField 𝕜]` (both for quadratic truncations and for families
   `F ε, v ε, f ε` with `O(ε³)` remainders), first-order eigenvalue equation
   `(P * F₁ * P) *ᵥ v₀ = f₁ • v₀`, first-order eigenvector identity
   `v₁ = (G * (F₁ - f₁ • 1)) *ᵥ v₀ = (G * F₁) *ᵥ v₀`, second-order master and effective Hamiltonian
   equations `(P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀` via `Matrix.effectiveHamiltonian`, and
   a constructive converse producing explicit `(v₁, v₂)` whose `ε⁰, ε¹, ε²` residuals vanish.
4. **Nontrivial `3 × 3` real witnesses**: positive and negative `Matrix.IsReducedResolvent`
   witnesses on `F₀ = diag(1, 1, 3)` and a complete `3 × 3` degenerate splitting witness with
   non-diagonal `F₁, F₂`, exact effective Hamiltonian eigenvalues `1 ± ε²`, `O(ε³)` residual, and
   verification of the first-order eigenvector sign `v₁ = (G * F₁) *ᵥ v₀` alongside refutation of
   the opposite sign `-(G * F₁) *ᵥ v₀`.

## Main declarations

- `Matrix.degProjCompl`, `Matrix.IsReducedResolvent`, `Matrix.IsReducedResolvent.unique`,
  `Matrix.IsReducedResolvent.conj`, `Matrix.degDiagProj`, `Matrix.reducedResolventDiag`,
  `Matrix.isReducedResolvent_reducedResolventDiag`.
- `Matrix.degProjCompl_mul_sub_mulVec_eq`, `Matrix.degProjCompl_mulVec_eq_smul_mulVec`,
  `Matrix.proj_mulVec_perturbation_eq`, `Matrix.schurFeshbach_master_eq`.
- `Matrix.effectiveHamiltonian`, `Matrix.quadratic_eigen_residual_eq`,
  `Matrix.dvd_cubic_quadratic_eigen_residual_iff`, `Matrix.firstOrder_eigenvalue_eq_of_coeff`,
  `Matrix.firstOrder_eigenvector_eq_sub_of_coeff`, `Matrix.firstOrder_eigenvector_eq_of_coeff`,
  `Matrix.secondOrder_eigenvalue_master_eq_of_coeff`,
  `Matrix.secondOrder_eigenvalue_eq_of_coeff`,
  `Matrix.secondOrder_eigenvalue_eq_of_proj_mul_eq_zero`,
  `Matrix.secondOrder_perturbation_converse`.
- `Matrix.isBigO_cubic_quadratic_eigen_residual_iff`,
  `Matrix.isBigO_cubic_quadratic_of_isBigO_family`,
  `Matrix.secondOrder_perturbation_hierarchy_of_isBigO`,
  `Matrix.secondOrder_perturbation_hierarchy_of_isBigO_of_proj_mul_eq_zero`,
  `Matrix.isBigO_cubic_of_secondOrder_eigenvector`.
- `Matrix.exists_isReducedResolvent_and_not_isReducedResolvent_threeByThree`,
  `Matrix.degenerate_perturbation_threeByThree_witness`.
-/

public section

open Filter Topology

namespace Matrix

/-! ### Complementary spectral projector -/

section ComplementaryProjector

variable {n R : Type*} [DecidableEq n] [Ring R]

/-- The complementary projector `1 - P` associated with a square matrix `P`. -/
def degProjCompl (P : Matrix n n R) : Matrix n n R := 1 - P

/-- Definitional expansion of `Matrix.degProjCompl`. -/
theorem degProjCompl_def (P : Matrix n n R) : P.degProjCompl = 1 - P := by rfl

@[simp, grind =]
theorem degProjCompl_apply (P : Matrix n n R) (i j : n) :
    P.degProjCompl i j = (1 : Matrix n n R) i j - P i j := by rfl

@[simp, grind =]
theorem degProjCompl_degProjCompl (P : Matrix n n R) : P.degProjCompl.degProjCompl = P := by
  simp [degProjCompl_def]

@[simp, grind =]
theorem add_degProjCompl (P : Matrix n n R) : P + P.degProjCompl = 1 := by
  simp [degProjCompl_def]

@[simp, grind =]
theorem degProjCompl_add (P : Matrix n n R) : P.degProjCompl + P = 1 := by
  simp [degProjCompl_def]

@[simp, grind =]
theorem degProjCompl_zero : (0 : Matrix n n R).degProjCompl = 1 := by
  simp [degProjCompl_def]

@[simp, grind =]
theorem degProjCompl_one : (1 : Matrix n n R).degProjCompl = 0 := by
  simp [degProjCompl_def]

section Mul

variable [Fintype n]

/-- If `P` is idempotent (`P * P = P`), then `P * P.degProjCompl = 0`. -/
theorem mul_degProjCompl_of_idempotent {P : Matrix n n R} (hP : P * P = P) :
    P * P.degProjCompl = 0 := by
  rw [degProjCompl_def, Matrix.mul_sub, Matrix.mul_one, hP, sub_self]

/-- If `P` is idempotent (`P * P = P`), then `P.degProjCompl * P = 0`. -/
theorem degProjCompl_mul_of_idempotent {P : Matrix n n R} (hP : P * P = P) :
    P.degProjCompl * P = 0 := by
  rw [degProjCompl_def, Matrix.sub_mul, Matrix.one_mul, hP, sub_self]

/-- If `P` is idempotent (`P * P = P`), then `P.degProjCompl` is also idempotent. -/
theorem degProjCompl_mul_self_of_idempotent {P : Matrix n n R} (hP : P * P = P) :
    P.degProjCompl * P.degProjCompl = P.degProjCompl := by
  rw [degProjCompl_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP,
    sub_self, sub_zero]

/-- If `P` commutes with `A`, then `P.degProjCompl` commutes with `A`. -/
theorem commute_degProjCompl_of_commute {P A : Matrix n n R} (hcomm : P * A = A * P) :
    P.degProjCompl * A = A * P.degProjCompl := by
  rw [degProjCompl_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]

/-- Spectral splitting of any vector `v = P *ᵥ v + P.degProjCompl *ᵥ v`. -/
theorem mulVec_add_degProjCompl_mulVec (P : Matrix n n R) (v : n → R) :
    P *ᵥ v + P.degProjCompl *ᵥ v = v := by
  rw [← add_mulVec, add_degProjCompl, one_mulVec]

/-- Any vector in the range of an idempotent `P` (`P *ᵥ v = v`) is annihilated by
`P.degProjCompl`. -/
theorem degProjCompl_mulVec_eq_zero_of_mulVec_eq {P : Matrix n n R} (hP : P * P = P) {v : n → R}
    (hv : P *ᵥ v = v) : P.degProjCompl *ᵥ v = 0 := by
  rw [← hv, mulVec_mulVec, degProjCompl_mul_of_idempotent hP, zero_mulVec]

/-- Any vector in the range of `P.degProjCompl` (`P.degProjCompl *ᵥ v = v`) is annihilated by an
idempotent `P`. -/
theorem mulVec_eq_zero_of_degProjCompl_mulVec_eq {P : Matrix n n R} (hP : P * P = P) {v : n → R}
    (hv : P.degProjCompl *ᵥ v = v) : P *ᵥ v = 0 := by
  rw [← hv, mulVec_mulVec, mul_degProjCompl_of_idempotent hP, zero_mulVec]

/-- Any vector in the kernel of `P` (`P *ᵥ v = 0`) is fixed by `P.degProjCompl`. -/
theorem degProjCompl_mulVec_eq_self_of_mulVec_eq_zero {P : Matrix n n R} {v : n → R}
    (hv : P *ᵥ v = 0) : P.degProjCompl *ᵥ v = v := by
  rw [degProjCompl_def, sub_mulVec, one_mulVec, hv, sub_zero]

end Mul
end ComplementaryProjector

/-! ### Algebraic reduced resolvent -/

section ReducedResolvent

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Algebraic characterization of the reduced resolvent `G` of `F₀` at scalar `f₀` relative to
the spectral projector `P`: `G` vanishes on both sides of `P` and acts as the two-sided inverse of
`f₀ • 1 - F₀` on the complementary subspace `1 - P`. -/
def IsReducedResolvent (P F₀ : Matrix n n R) (f₀ : R) (G : Matrix n n R) : Prop :=
  G * P = 0 ∧ P * G = 0 ∧ G * (f₀ • 1 - F₀) = 1 - P ∧ (f₀ • 1 - F₀) * G = 1 - P

/-- Definitional expansion of `Matrix.IsReducedResolvent`. -/
theorem isReducedResolvent_def (P F₀ : Matrix n n R) (f₀ : R) (G : Matrix n n R) :
    IsReducedResolvent P F₀ f₀ G =
      (G * P = 0 ∧ P * G = 0 ∧ G * (f₀ • 1 - F₀) = 1 - P ∧ (f₀ • 1 - F₀) * G = 1 - P) := by rfl

@[simp, grind =]
theorem isReducedResolvent_iff {P F₀ : Matrix n n R} {f₀ : R} {G : Matrix n n R} :
    IsReducedResolvent P F₀ f₀ G ↔
      G * P = 0 ∧ P * G = 0 ∧ G * (f₀ • 1 - F₀) = 1 - P ∧ (f₀ • 1 - F₀) * G = 1 - P := by rfl

namespace IsReducedResolvent

variable {P F₀ G : Matrix n n R} {f₀ : R}

/-- Right annihilation `G * P = 0`. -/
theorem mul_proj (hG : IsReducedResolvent P F₀ f₀ G) : G * P = 0 := hG.1

/-- Left annihilation `P * G = 0`. -/
theorem proj_mul (hG : IsReducedResolvent P F₀ f₀ G) : P * G = 0 := hG.2.1

/-- Left reduced-resolvent identity `G * (f₀ • 1 - F₀) = P.degProjCompl`. -/
theorem mul_sub_eq_degProjCompl (hG : IsReducedResolvent P F₀ f₀ G) :
    G * (f₀ • 1 - F₀) = P.degProjCompl := hG.2.2.1

/-- Right reduced-resolvent identity `(f₀ • 1 - F₀) * G = P.degProjCompl`. -/
theorem sub_mul_eq_degProjCompl (hG : IsReducedResolvent P F₀ f₀ G) :
    (f₀ • 1 - F₀) * G = P.degProjCompl := hG.2.2.2

/-- `G` is right-invariant under `P.degProjCompl`. -/
theorem mul_degProjCompl (hG : IsReducedResolvent P F₀ f₀ G) : G * P.degProjCompl = G := by
  rw [degProjCompl_def, Matrix.mul_sub, Matrix.mul_one, hG.mul_proj, sub_zero]

/-- `G` is left-invariant under `P.degProjCompl`. -/
theorem degProjCompl_mul (hG : IsReducedResolvent P F₀ f₀ G) : P.degProjCompl * G = G := by
  rw [degProjCompl_def, Matrix.sub_mul, Matrix.one_mul, hG.proj_mul, sub_zero]

/-- Existence of a reduced resolvent automatically forces `P` to be idempotent (`P * P = P`). -/
theorem proj_idempotent (hG : IsReducedResolvent P F₀ f₀ G) : P * P = P := by
  have h : P * (1 - P) = 0 := by
    rw [← hG.2.2.1, ← Matrix.mul_assoc, hG.proj_mul, Matrix.zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
  exact h.symm

/-- Existence of a reduced resolvent automatically forces `P` to commute with `F₀`. -/
theorem commute_proj (hG : IsReducedResolvent P F₀ f₀ G) : P * F₀ = F₀ * P := by
  have h1 : (1 - P) * (f₀ • 1 - F₀) = (f₀ • 1 - F₀) * (1 - P) := by
    calc
      (1 - P) * (f₀ • 1 - F₀) = ((f₀ • 1 - F₀) * G) * (f₀ • 1 - F₀) := by rw [hG.2.2.2]
      _ = (f₀ • 1 - F₀) * (G * (f₀ • 1 - F₀)) := Matrix.mul_assoc _ _ _
      _ = (f₀ • 1 - F₀) * (1 - P) := by rw [hG.2.2.1]
  have h2 : P * (f₀ • 1 - F₀) = (f₀ • 1 - F₀) * P := by
    rw [Matrix.sub_mul (1 : Matrix n n R) P, Matrix.one_mul,
      Matrix.mul_sub (f₀ • 1 - F₀) (1 : Matrix n n R) P, Matrix.mul_one] at h1
    exact sub_right_inj.mp h1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at h2
  exact sub_right_inj.mp h2

/-- The reduced resolvent `G` commutes with `F₀`. -/
theorem commute_operator (hG : IsReducedResolvent P F₀ f₀ G) : G * F₀ = F₀ * G := by
  have h : G * (f₀ • 1 - F₀) = (f₀ • 1 - F₀) * G := hG.2.2.1.trans hG.2.2.2.symm
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at h
  exact sub_right_inj.mp h

/-- **Uniqueness of the reduced resolvent**: at most one matrix satisfies
`IsReducedResolvent P F₀ f₀`. -/
theorem unique {G₁ G₂ : Matrix n n R} (hG₁ : IsReducedResolvent P F₀ f₀ G₁)
    (hG₂ : IsReducedResolvent P F₀ f₀ G₂) : G₁ = G₂ := by
  calc
    G₁ = G₁ * P.degProjCompl := hG₁.mul_degProjCompl.symm
    _ = G₁ * ((f₀ • 1 - F₀) * G₂) := by rw [hG₂.sub_mul_eq_degProjCompl]
    _ = (G₁ * (f₀ • 1 - F₀)) * G₂ := (Matrix.mul_assoc _ _ _).symm
    _ = P.degProjCompl * G₂ := by rw [hG₁.mul_sub_eq_degProjCompl]
    _ = G₂ := hG₂.degProjCompl_mul

/-- If `P * F₀ = f₀ • P` and `F₀` admits a reduced resolvent, then `F₀ * P = f₀ • P`. -/
theorem operator_mul_proj_eq_smul (hG : IsReducedResolvent P F₀ f₀ G) (hPF₀ : P * F₀ = f₀ • P) :
    F₀ * P = f₀ • P := by
  rw [← hG.commute_proj, hPF₀]

/-- **Eigenspace identification**: when `P * F₀ = f₀ • P` and `F₀` admits a reduced resolvent at
`f₀`, the `f₀`-eigenspace of `F₀` coincides with the range of `P`
(`F₀ *ᵥ v = f₀ • v ↔ P *ᵥ v = v`). -/
theorem mulVec_eq_smul_iff_proj_mulVec_eq (hG : IsReducedResolvent P F₀ f₀ G)
    (hPF₀ : P * F₀ = f₀ • P) (v : n → R) : F₀ *ᵥ v = f₀ • v ↔ P *ᵥ v = v := by
  constructor
  · intro hv
    have hsub : (f₀ • 1 - F₀) *ᵥ v = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
    have hq : P.degProjCompl *ᵥ v = 0 := by
      rw [← hG.mul_sub_eq_degProjCompl, ← mulVec_mulVec, hsub, mulVec_zero]
    rw [degProjCompl_def, sub_mulVec, one_mulVec, sub_eq_zero] at hq
    exact hq.symm
  · intro hv
    calc
      F₀ *ᵥ v = F₀ *ᵥ (P *ᵥ v) := by rw [hv]
      _ = (F₀ * P) *ᵥ v := mulVec_mulVec v F₀ P
      _ = (f₀ • P) *ᵥ v := by rw [hG.operator_mul_proj_eq_smul hPF₀]
      _ = f₀ • (P *ᵥ v) := smul_mulVec f₀ P v
      _ = f₀ • v := by rw [hv]

/-- **Similarity equivariance of the reduced resolvent**: conjugating `(P, F₀, G)` by a two-sided
inverse pair `U * U' = 1`, `U' * U = 1` preserves `IsReducedResolvent`. -/
theorem conj (hG : IsReducedResolvent P F₀ f₀ G) {U U' : Matrix n n R}
    (hUU' : U * U' = 1) (hU'U : U' * U = 1) :
    IsReducedResolvent (U * P * U') (U * F₀ * U') f₀ (U * G * U') := by
  have hsub : f₀ • (1 : Matrix n n R) - U * F₀ * U' = U * (f₀ • 1 - F₀) * U' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
  have h1P : (1 : Matrix n n R) - U * P * U' = U * (1 - P) * U' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU']
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      U * G * U' * (U * P * U') = U * G * (U' * U) * P * U' := by simp only [Matrix.mul_assoc]
      _ = U * (G * P) * U' := by rw [hU'U, Matrix.mul_one, Matrix.mul_assoc U G P]
      _ = 0 := by rw [hG.mul_proj, Matrix.mul_zero, Matrix.zero_mul]
  · calc
      U * P * U' * (U * G * U') = U * P * (U' * U) * G * U' := by simp only [Matrix.mul_assoc]
      _ = U * (P * G) * U' := by rw [hU'U, Matrix.mul_one, Matrix.mul_assoc U P G]
      _ = 0 := by rw [hG.proj_mul, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hsub, h1P]
    calc
      U * G * U' * (U * (f₀ • 1 - F₀) * U') = U * G * (U' * U) * (f₀ • 1 - F₀) * U' := by
        simp only [Matrix.mul_assoc]
      _ = U * (G * (f₀ • 1 - F₀)) * U' := by
        rw [hU'U, Matrix.mul_one, Matrix.mul_assoc U G]
      _ = U * (1 - P) * U' := by rw [hG.2.2.1]
  · rw [hsub, h1P]
    calc
      U * (f₀ • 1 - F₀) * U' * (U * G * U') = U * (f₀ • 1 - F₀) * (U' * U) * G * U' := by
        simp only [Matrix.mul_assoc]
      _ = U * ((f₀ • 1 - F₀) * G) * U' := by
        rw [hU'U, Matrix.mul_one, Matrix.mul_assoc U (f₀ • 1 - F₀)]
      _ = U * (1 - P) * U' := by rw [hG.2.2.2]

/-- Similarity equivariance of `IsReducedResolvent` by any matrix unit `U` (`IsUnit U`). -/
theorem conj_of_isUnit (hG : IsReducedResolvent P F₀ f₀ G) {U : Matrix n n R} (hU : IsUnit U) :
    IsReducedResolvent (U * P * U⁻¹) (U * F₀ * U⁻¹) f₀ (U * G * U⁻¹) :=
  have hdet : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU
  hG.conj (mul_nonsing_inv U hdet) (nonsing_inv_mul U hdet)

end IsReducedResolvent
end ReducedResolvent

/-! ### Canonical diagonal spectral projector and reduced resolvent -/

section DiagonalReducedResolvent

attribute [local instance] Classical.decEq

section CommRing

variable {n R : Type*} [DecidableEq n] [CommRing R]

/-- The canonical spectral projector onto the `f₀`-eigenspace of `Matrix.diagonal d`:
`(degDiagProj d f₀) i i = 1` if `d i = f₀` and `0` otherwise. -/
noncomputable def degDiagProj (d : n → R) (f₀ : R) : Matrix n n R :=
  diagonal fun i ↦ if d i = f₀ then 1 else 0

/-- Definitional expansion of `Matrix.degDiagProj`. -/
theorem degDiagProj_def (d : n → R) (f₀ : R) :
    degDiagProj d f₀ = diagonal fun i ↦ if d i = f₀ then 1 else 0 := by rfl

@[simp, grind =]
theorem degDiagProj_apply_of_ne (d : n → R) (f₀ : R) {i j : n} (hij : i ≠ j) :
    degDiagProj d f₀ i j = 0 := by
  simp [degDiagProj_def, diagonal_apply_ne _ hij]

@[simp, grind =]
theorem degDiagProj_apply_diag_of_eq (d : n → R) (f₀ : R) {i : n} (hi : d i = f₀) :
    degDiagProj d f₀ i i = 1 := by
  simp [degDiagProj_def, hi]

@[simp, grind =]
theorem degDiagProj_apply_diag_of_ne (d : n → R) (f₀ : R) {i : n} (hi : d i ≠ f₀) :
    degDiagProj d f₀ i i = 0 := by
  simp [degDiagProj_def, hi]

variable [Fintype n]

/-- `degDiagProj d f₀` is idempotent. -/
@[simp, grind =]
theorem degDiagProj_mul_self (d : n → R) (f₀ : R) :
    degDiagProj d f₀ * degDiagProj d f₀ = degDiagProj d f₀ := by
  rw [degDiagProj_def, diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

/-- `degDiagProj d f₀` projects `diagonal d` onto its `f₀`-eigenspace (`P * F₀ = f₀ • P`). -/
theorem degDiagProj_mul_diagonal (d : n → R) (f₀ : R) :
    degDiagProj d f₀ * diagonal d = f₀ • degDiagProj d f₀ := by
  rw [degDiagProj_def, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1; ext i; split_ifs with h <;> simp [h]

/-- `diagonal d * degDiagProj d f₀ = f₀ • degDiagProj d f₀`. -/
theorem diagonal_mul_degDiagProj (d : n → R) (f₀ : R) :
    diagonal d * degDiagProj d f₀ = f₀ • degDiagProj d f₀ := by
  rw [degDiagProj_def, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1; ext i; split_ifs with h <;> simp [h]

end CommRing

section Field

variable {n 𝕜 : Type*} [DecidableEq n] [Field 𝕜]

/-- The canonical diagonal reduced resolvent of `Matrix.diagonal d` at `f₀`:
`(reducedResolventDiag d f₀) i i = 0` if `d i = f₀` and `(f₀ - d i)⁻¹` otherwise. -/
noncomputable def reducedResolventDiag (d : n → 𝕜) (f₀ : 𝕜) : Matrix n n 𝕜 :=
  diagonal fun i ↦ if d i = f₀ then 0 else (f₀ - d i)⁻¹

/-- Definitional expansion of `Matrix.reducedResolventDiag`. -/
theorem reducedResolventDiag_def (d : n → 𝕜) (f₀ : 𝕜) :
    reducedResolventDiag d f₀ = diagonal fun i ↦ if d i = f₀ then 0 else (f₀ - d i)⁻¹ := by rfl

@[simp, grind =]
theorem reducedResolventDiag_apply_of_ne (d : n → 𝕜) (f₀ : 𝕜) {i j : n} (hij : i ≠ j) :
    reducedResolventDiag d f₀ i j = 0 := by
  simp [reducedResolventDiag_def, diagonal_apply_ne _ hij]

@[simp, grind =]
theorem reducedResolventDiag_apply_diag_of_eq (d : n → 𝕜) (f₀ : 𝕜) {i : n} (hi : d i = f₀) :
    reducedResolventDiag d f₀ i i = 0 := by
  simp [reducedResolventDiag_def, hi]

@[simp, grind =]
theorem reducedResolventDiag_apply_diag_of_ne (d : n → 𝕜) (f₀ : 𝕜) {i : n} (hi : d i ≠ f₀) :
    reducedResolventDiag d f₀ i i = (f₀ - d i)⁻¹ := by
  simp [reducedResolventDiag_def, hi]

variable [Fintype n]

/-- **Canonical diagonal reduced resolvent**: `reducedResolventDiag d f₀` satisfies
`IsReducedResolvent (degDiagProj d f₀) (diagonal d) f₀`. -/
theorem isReducedResolvent_reducedResolventDiag (d : n → 𝕜) (f₀ : 𝕜) :
    IsReducedResolvent (degDiagProj d f₀) (diagonal d) f₀ (reducedResolventDiag d f₀) := by
  have hsub : f₀ • (1 : Matrix n n 𝕜) - diagonal d = diagonal fun i ↦ f₀ - d i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  have h1P : (1 : Matrix n n 𝕜) - degDiagProj d f₀ =
      diagonal fun i ↦ if d i = f₀ then 0 else 1 := by
    ext i j
    by_cases h : i = j
    · subst h; by_cases hd : d i = f₀ <;> simp [hd]
    · simp [diagonal_apply_ne _ h, one_apply_ne h, degDiagProj_apply_of_ne _ _ h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reducedResolventDiag_def, degDiagProj_def, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; ext i; split_ifs <;> simp
  · rw [degDiagProj_def, reducedResolventDiag_def, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; ext i; split_ifs <;> simp
  · rw [hsub, h1P, reducedResolventDiag_def, diagonal_mul_diagonal]
    congr 1; ext i; split_ifs with h
    · simp
    · exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  · rw [hsub, h1P, reducedResolventDiag_def, diagonal_mul_diagonal]
    congr 1; ext i; split_ifs with h
    · simp
    · exact mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm h))

/-- **Reduced resolvent for a diagonalizable matrix**: if `F₀ = U * diagonal d * U⁻¹` with
`IsUnit U`, then `P = U * degDiagProj d f₀ * U⁻¹` and `G = U * reducedResolventDiag d f₀ * U⁻¹`
satisfy `IsReducedResolvent P F₀ f₀ G` and `P * F₀ = f₀ • P`. -/
theorem isReducedResolvent_conj_reducedResolventDiag {U F₀ : Matrix n n 𝕜} {d : n → 𝕜} (f₀ : 𝕜)
    (hU : IsUnit U) (hF₀ : F₀ = U * diagonal d * U⁻¹) :
    IsReducedResolvent (U * degDiagProj d f₀ * U⁻¹) F₀ f₀ (U * reducedResolventDiag d f₀ * U⁻¹) ∧
      (U * degDiagProj d f₀ * U⁻¹) * F₀ = f₀ • (U * degDiagProj d f₀ * U⁻¹) := by
  subst hF₀
  have hdet : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU
  refine ⟨(isReducedResolvent_reducedResolventDiag d f₀).conj_of_isUnit hU, ?_⟩
  calc
    U * degDiagProj d f₀ * U⁻¹ * (U * diagonal d * U⁻¹) =
        U * degDiagProj d f₀ * (U⁻¹ * U) * diagonal d * U⁻¹ := by simp only [Matrix.mul_assoc]
    _ = U * (degDiagProj d f₀ * diagonal d) * U⁻¹ := by
      rw [nonsing_inv_mul U hdet, Matrix.mul_one, Matrix.mul_assoc U]
    _ = U * (f₀ • degDiagProj d f₀) * U⁻¹ := by rw [degDiagProj_mul_diagonal]
    _ = f₀ • (U * degDiagProj d f₀ * U⁻¹) := by rw [Matrix.mul_smul, Matrix.smul_mul]

end Field
end DiagonalReducedResolvent

/-! ### Exact algebraic Schur–Feshbach / Löwdin reduction -/

section SchurFeshbach

section NoDecidableEq

variable {n R : Type*} [Fintype n] [CommRing R]

/-- **Exact `P`-equation**: if `P * F₀ = f₀ • P` and `(F₀ + ε • V) *ᵥ v = f • v`, then
`f₀ • (P *ᵥ v) + ε • ((P * V) *ᵥ v) = f • (P *ᵥ v)`. -/
theorem proj_mulVec_perturbation_eq {P F₀ V : Matrix n n R} {v : n → R} {f₀ f ε : R}
    (hPF₀ : P * F₀ = f₀ • P) (heig : (F₀ + ε • V) *ᵥ v = f • v) :
    f₀ • (P *ᵥ v) + ε • ((P * V) *ᵥ v) = f • (P *ᵥ v) := by
  have h := congr_arg (P *ᵥ ·) heig
  rw [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, hPF₀,
    smul_mulVec, mulVec_mulVec] at h
  exact h

end NoDecidableEq

section WithDecidableEq

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Exact `Q`-equation**: if `(F₀ + ε • V) *ᵥ v = f • v`, then for any projector `P`,
`P.degProjCompl *ᵥ ((f • 1 - F₀) *ᵥ v) = ε • ((P.degProjCompl * V) *ᵥ v)`. -/
theorem degProjCompl_mul_sub_mulVec_eq (P : Matrix n n R) {F₀ V : Matrix n n R} {v : n → R}
    {f ε : R} (heig : (F₀ + ε • V) *ᵥ v = f • v) :
    P.degProjCompl *ᵥ ((f • 1 - F₀) *ᵥ v) = ε • ((P.degProjCompl * V) *ᵥ v) := by
  have hsub : (f • 1 - F₀) *ᵥ v = ε • (V *ᵥ v) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, ← heig, add_mulVec, smul_mulVec, add_sub_cancel_left]
  rw [hsub, mulVec_smul, mulVec_mulVec]

/-- **Resolved `Q`-equation**: if `(F₀ + ε • V) *ᵥ v = f • v` and `G_f` is a left inverse of
`f • 1 - F₀` on `P.degProjCompl` (`G_f * (f • 1 - F₀) = P.degProjCompl`), then
`P.degProjCompl *ᵥ v = ε • ((G_f * V) *ᵥ v)`. -/
theorem degProjCompl_mulVec_eq_smul_mulVec {P F₀ V G_f : Matrix n n R} {v : n → R} {f ε : R}
    (heig : (F₀ + ε • V) *ᵥ v = f • v) (hGf : G_f * (f • 1 - F₀) = P.degProjCompl) :
    P.degProjCompl *ᵥ v = ε • ((G_f * V) *ᵥ v) := by
  have hsub : (f • 1 - F₀) *ᵥ v = ε • (V *ᵥ v) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, ← heig, add_mulVec, smul_mulVec, add_sub_cancel_left]
  calc
    P.degProjCompl *ᵥ v = (G_f * (f • 1 - F₀)) *ᵥ v := by rw [hGf]
    _ = G_f *ᵥ ((f • 1 - F₀) *ᵥ v) := (mulVec_mulVec v G_f _).symm
    _ = G_f *ᵥ (ε • (V *ᵥ v)) := by rw [hsub]
    _ = ε • ((G_f * V) *ᵥ v) := by rw [mulVec_smul, mulVec_mulVec]

/-- **Split `P`-equation**: inserting `v = P *ᵥ v + P.degProjCompl *ᵥ v` into the `P`-equation
yields `f₀ • (P *ᵥ v) + ε • ((P * V * P) *ᵥ (P *ᵥ v)) + ε • ((P * V) *ᵥ (P.degProjCompl *ᵥ v))
= f • (P *ᵥ v)`. -/
theorem schurFeshbach_split_eq {P F₀ V : Matrix n n R} {v : n → R} {f₀ f ε : R}
    (hP : P * P = P) (hPF₀ : P * F₀ = f₀ • P) (heig : (F₀ + ε • V) *ᵥ v = f • v) :
    f₀ • (P *ᵥ v) + ε • ((P * V * P) *ᵥ (P *ᵥ v)) + ε • ((P * V) *ᵥ (P.degProjCompl *ᵥ v)) =
      f • (P *ᵥ v) := by
  have hPeq := proj_mulVec_perturbation_eq hPF₀ heig
  have hsplit : (P * V) *ᵥ v = (P * V * P) *ᵥ (P *ᵥ v) + (P * V) *ᵥ (P.degProjCompl *ᵥ v) := by
    calc
      (P * V) *ᵥ v = (P * V) *ᵥ (P *ᵥ v + P.degProjCompl *ᵥ v) := by
        rw [mulVec_add_degProjCompl_mulVec]
      _ = (P * V) *ᵥ (P *ᵥ v) + (P * V) *ᵥ (P.degProjCompl *ᵥ v) := mulVec_add _ _ _
      _ = (P * V * P) *ᵥ (P *ᵥ v) + (P * V) *ᵥ (P.degProjCompl *ᵥ v) := by
        congr 1
        rw [← mulVec_mulVec (P *ᵥ v) (P * V) P, mulVec_mulVec v P P, hP]
  rw [hsplit, smul_add, ← add_assoc] at hPeq
  exact hPeq

/-- **Exact Schur–Feshbach / Löwdin master equation**: if `P * P = P`, `P * F₀ = f₀ • P`,
`(F₀ + ε • V) *ᵥ v = f • v`, `G_f * (f • 1 - F₀) = P.degProjCompl`, and `P *ᵥ v = v₀`, then
`f₀ • v₀ + ε • ((P * V * P) *ᵥ v₀) + ε ^ 2 • ((P * V * G_f * V) *ᵥ v) = f • v₀`. -/
theorem schurFeshbach_master_eq {P F₀ V G_f : Matrix n n R} {v v₀ : n → R} {f₀ f ε : R}
    (hP : P * P = P) (hPF₀ : P * F₀ = f₀ • P) (heig : (F₀ + ε • V) *ᵥ v = f • v)
    (hGf : G_f * (f • 1 - F₀) = P.degProjCompl) (hv₀ : P *ᵥ v = v₀) :
    f₀ • v₀ + ε • ((P * V * P) *ᵥ v₀) + ε ^ 2 • ((P * V * G_f * V) *ᵥ v) = f • v₀ := by
  have hsplit := schurFeshbach_split_eq hP hPF₀ heig
  rw [hv₀, degProjCompl_mulVec_eq_smul_mulVec heig hGf, mulVec_smul, smul_smul, ← sq,
    mulVec_mulVec, ← Matrix.mul_assoc (P * V)] at hsplit
  exact hsplit

/-- Exact Schur–Feshbach master equation packaged with `IsReducedResolvent P F₀ f G_f`. -/
theorem schurFeshbach_master_eq_of_isReducedResolvent {P F₀ V G_f : Matrix n n R} {v v₀ : n → R}
    {f₀ f ε : R} (hGf : IsReducedResolvent P F₀ f G_f) (hPF₀ : P * F₀ = f₀ • P)
    (heig : (F₀ + ε • V) *ᵥ v = f • v) (hv₀ : P *ᵥ v = v₀) :
    f₀ • v₀ + ε • ((P * V * P) *ᵥ v₀) + ε ^ 2 • ((P * V * G_f * V) *ᵥ v) = f • v₀ :=
  schurFeshbach_master_eq hGf.proj_idempotent hPF₀ heig hGf.mul_sub_eq_degProjCompl hv₀

end WithDecidableEq
end SchurFeshbach

/-! ### Effective Hamiltonian and algebraic second-order perturbation hierarchy -/

section EffectiveHamiltonianAndAlgebraicHierarchy

section ResidualNoDecidableEq

variable {n R : Type*} [Fintype n] [CommRing R]

/-- **Exact quartic expansion** of the second-order eigenvalue perturbation residual
`(F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) - (f₀ + ε * f₁ + ε ^ 2 * f₂) •
(v₀ + ε • v₁ + ε ^ 2 • v₂)`. -/
theorem quadratic_eigen_residual_eq (F₀ F₁ F₂ : Matrix n n R) (v₀ v₁ v₂ : n → R)
    (f₀ f₁ f₂ ε : R) :
    (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
      (f₀ + ε * f₁ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂) =
    (F₀ *ᵥ v₀ - f₀ • v₀) +
    ε • (F₀ *ᵥ v₁ + F₁ *ᵥ v₀ - (f₀ • v₁ + f₁ • v₀)) +
    ε ^ 2 • (F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ - (f₀ • v₂ + f₁ • v₁ + f₂ • v₀)) +
    ε ^ 3 • (F₁ *ᵥ v₂ + F₂ *ᵥ v₁ - (f₁ • v₂ + f₂ • v₁)) +
    ε ^ 4 • (F₂ *ᵥ v₂ - f₂ • v₂) := by
  ext i
  simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Formal polynomial `X³`-divisibility characterization**: over any commutative ring `R`,
`Polynomial.X ^ 3` divides every coordinate of the formal quadratic eigenvalue residual in `R[X]`
if and only if the `ε⁰`, `ε¹`, and `ε²` coefficient equations vanish identically. -/
theorem dvd_cubic_quadratic_eigen_residual_iff (F₀ F₁ F₂ : Matrix n n R) (v₀ v₁ v₂ : n → R)
    (f₀ f₁ f₂ : R) :
    let X : Polynomial R := Polynomial.X
    (∀ i : n, X ^ 3 ∣
      (((F₀.map Polynomial.C + X • F₁.map Polynomial.C + X ^ 2 • F₂.map Polynomial.C) *ᵥ
        ((Polynomial.C ∘ v₀) + X • (Polynomial.C ∘ v₁) + X ^ 2 • (Polynomial.C ∘ v₂)) -
        (Polynomial.C f₀ + X * Polynomial.C f₁ + X ^ 2 * Polynomial.C f₂) •
        ((Polynomial.C ∘ v₀) + X • (Polynomial.C ∘ v₁) + X ^ 2 • (Polynomial.C ∘ v₂))) i)) ↔
      F₀ *ᵥ v₀ = f₀ • v₀ ∧
      F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀ ∧
      F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ = f₀ • v₂ + f₁ • v₁ + f₂ • v₀ := by
  dsimp only
  set X : Polynomial R := Polynomial.X
  have hmap : ∀ (M : Matrix n n R) (w : n → R),
      M.map Polynomial.C *ᵥ (Polynomial.C ∘ w) = Polynomial.C ∘ (M *ᵥ w) := fun M w ↦ by
    ext i
    simp [mulVec, dotProduct, Function.comp_apply, map_sum, map_mul]
  have hC : ∀ (a : R) (w : n → R),
      Polynomial.C a • (Polynomial.C ∘ w) = Polynomial.C ∘ (a • w) := fun a w ↦ by
    ext i; simp [Function.comp_apply, map_mul]
  have hpoly : ∀ i : n,
      (((F₀.map Polynomial.C + X • F₁.map Polynomial.C + X ^ 2 • F₂.map Polynomial.C) *ᵥ
        ((Polynomial.C ∘ v₀) + X • (Polynomial.C ∘ v₁) + X ^ 2 • (Polynomial.C ∘ v₂)) -
        (Polynomial.C f₀ + X * Polynomial.C f₁ + X ^ 2 * Polynomial.C f₂) •
        ((Polynomial.C ∘ v₀) + X • (Polynomial.C ∘ v₁) + X ^ 2 • (Polynomial.C ∘ v₂))) i) =
      Polynomial.C ((F₀ *ᵥ v₀ - f₀ • v₀) i) +
      X * Polynomial.C ((F₀ *ᵥ v₁ + F₁ *ᵥ v₀ - (f₀ • v₁ + f₁ • v₀)) i) +
      X ^ 2 *
        Polynomial.C ((F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ - (f₀ • v₂ + f₁ • v₁ + f₂ • v₀)) i) +
      X ^ 3 *
        (Polynomial.C ((F₁ *ᵥ v₂ + F₂ *ᵥ v₁ - (f₁ • v₂ + f₂ • v₁)) i) +
          X * Polynomial.C ((F₂ *ᵥ v₂ - f₂ • v₂) i)) := fun i ↦ by
    have hq := congr_fun (quadratic_eigen_residual_eq (F₀.map Polynomial.C) (F₁.map Polynomial.C)
      (F₂.map Polynomial.C) (Polynomial.C ∘ v₀) (Polynomial.C ∘ v₁) (Polynomial.C ∘ v₂)
      (Polynomial.C f₀) (Polynomial.C f₁) (Polynomial.C f₂) X) i
    simp only [hmap, hC, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, ← map_sub, ← map_add] at hq ⊢
    rw [hq]; ring
  simp_rw [hpoly, X, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i; have h0 := h i 0 (by omega)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_X_pow_mul', show ¬ (2 ≤ (0 : ℕ)) by omega, show ¬ (3 ≤ (0 : ℕ)) by omega,
        ↓reduceIte, add_zero] at h0
      exact sub_eq_zero.mp h0
    · ext i; have h1 := h i 1 (by omega)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_zero, Polynomial.coeff_X_pow_mul', show ¬ (2 ≤ (1 : ℕ)) by omega,
        show ¬ (3 ≤ (1 : ℕ)) by omega, ↓reduceIte, zero_add, add_zero] at h1
      exact sub_eq_zero.mp h1
    · ext i; have h2 := h i 2 (by omega)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_pow_mul', show (2 : ℕ) ≤ 2 by omega, show ¬ (3 ≤ (2 : ℕ)) by omega,
        ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_zero, zero_add, add_zero] at h2
      exact sub_eq_zero.mp h2
  · rintro ⟨h0, h1, h2⟩ i d hd
    rw [h0, h1, h2, sub_self, sub_self, sub_self]
    simp only [Pi.zero_apply, map_zero, mul_zero, add_zero, zero_add]
    simp [Polynomial.coeff_X_pow_mul', not_le.mpr hd]

/-- **First-order eigenvalue equation**: from `P * F₀ = f₀ • P`, `P *ᵥ v₀ = v₀`, and the
first-order coefficient identity `F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀`, it follows that
`(P * F₁ * P) *ᵥ v₀ = f₁ • v₀`. -/
theorem firstOrder_eigenvalue_eq_of_coeff {P F₀ F₁ : Matrix n n R} {v₀ v₁ : n → R} {f₀ f₁ : R}
    (hPF₀ : P * F₀ = f₀ • P) (hv₀ : P *ᵥ v₀ = v₀)
    (hc₁ : F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀) :
    (P * F₁ * P) *ᵥ v₀ = f₁ • v₀ := by
  have h := congr_arg (P *ᵥ ·) hc₁
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, hPF₀, smul_mulVec] at h
  have hcancel := add_left_cancel h
  rw [hv₀, mulVec_mulVec] at hcancel
  calc
    (P * F₁ * P) *ᵥ v₀ = (P * F₁) *ᵥ (P *ᵥ v₀) := (mulVec_mulVec v₀ (P * F₁) P).symm
    _ = (P * F₁) *ᵥ v₀ := by rw [hv₀]
    _ = f₁ • v₀ := hcancel

end ResidualNoDecidableEq

section WithDecidableEq

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The second-order Schrieffer–Wolff / Bloch effective Hamiltonian on the `P`-subspace:
`P * (f₀ • 1 + ε • F₁ + ε ^ 2 • (F₁ * G * F₁ + F₂)) * P`. -/
def effectiveHamiltonian (P F₁ F₂ G : Matrix n n R) (f₀ ε : R) : Matrix n n R :=
  P * (f₀ • 1 + ε • F₁ + ε ^ 2 • (F₁ * G * F₁ + F₂)) * P

/-- Definitional expansion of `Matrix.effectiveHamiltonian`. -/
theorem effectiveHamiltonian_def (P F₁ F₂ G : Matrix n n R) (f₀ ε : R) :
    effectiveHamiltonian P F₁ F₂ G f₀ ε =
      P * (f₀ • 1 + ε • F₁ + ε ^ 2 • (F₁ * G * F₁ + F₂)) * P := by rfl

@[simp, grind =]
theorem effectiveHamiltonian_zero (P F₁ F₂ G : Matrix n n R) (f₀ : R) :
    effectiveHamiltonian P F₁ F₂ G f₀ 0 = f₀ • (P * P) := by
  simp [effectiveHamiltonian_def]

/-- Expanded form of `Matrix.effectiveHamiltonian` for an idempotent `P`:
`f₀ • P + ε • (P * F₁ * P) + ε ^ 2 • (P * (F₁ * G * F₁ + F₂) * P)`. -/
theorem effectiveHamiltonian_eq_add {P : Matrix n n R} (hP : P * P = P)
    (F₁ F₂ G : Matrix n n R) (f₀ ε : R) :
    effectiveHamiltonian P F₁ F₂ G f₀ ε =
      f₀ • P + ε • (P * F₁ * P) + ε ^ 2 • (P * (F₁ * G * F₁ + F₂) * P) := by
  rw [effectiveHamiltonian_def, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Left invariance of `Matrix.effectiveHamiltonian` under an idempotent `P`. -/
theorem proj_mul_effectiveHamiltonian {P : Matrix n n R} (hP : P * P = P)
    (F₁ F₂ G : Matrix n n R) (f₀ ε : R) :
    P * effectiveHamiltonian P F₁ F₂ G f₀ ε = effectiveHamiltonian P F₁ F₂ G f₀ ε := by
  rw [effectiveHamiltonian_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]

/-- Right invariance of `Matrix.effectiveHamiltonian` under an idempotent `P`. -/
theorem effectiveHamiltonian_mul_proj {P : Matrix n n R} (hP : P * P = P)
    (F₁ F₂ G : Matrix n n R) (f₀ ε : R) :
    effectiveHamiltonian P F₁ F₂ G f₀ ε * P = effectiveHamiltonian P F₁ F₂ G f₀ ε := by
  rw [effectiveHamiltonian_def, Matrix.mul_assoc, hP]

/-- Action of `Matrix.effectiveHamiltonian` on a joint eigenpair of the first- and second-order
blocks. -/
theorem effectiveHamiltonian_mulVec_eq_smul {P F₁ F₂ G : Matrix n n R} {v₀ : n → R}
    {f₀ f₁ f₂ : R} (hP : P * P = P) (hv₀ : P *ᵥ v₀ = v₀)
    (h1 : (P * F₁ * P) *ᵥ v₀ = f₁ • v₀)
    (h2 : (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀) (ε : R) :
    effectiveHamiltonian P F₁ F₂ G f₀ ε *ᵥ v₀ = (f₀ + ε * f₁ + ε ^ 2 * f₂) • v₀ := by
  rw [effectiveHamiltonian_eq_add hP, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
    smul_mulVec, hv₀, h1, h2, smul_smul, smul_smul, add_smul, add_smul]

/-- **Complementary component of the first-order eigenvector**: from `IsReducedResolvent P F₀ f₀ G`,
`P *ᵥ v₀ = v₀`, and `F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀`, we have
`P.degProjCompl *ᵥ v₁ = (G * (F₁ - f₁ • 1)) *ᵥ v₀ = (G * F₁) *ᵥ v₀`. -/
theorem degProjCompl_firstOrder_eigenvector_eq_of_coeff {P F₀ F₁ G : Matrix n n R} {v₀ v₁ : n → R}
    {f₀ f₁ : R} (hG : IsReducedResolvent P F₀ f₀ G) (hv₀ : P *ᵥ v₀ = v₀)
    (hc₁ : F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀) :
    P.degProjCompl *ᵥ v₁ = (G * (F₁ - f₁ • 1)) *ᵥ v₀ ∧ P.degProjCompl *ᵥ v₁ = (G * F₁) *ᵥ v₀ := by
  have hsub : (f₀ • 1 - F₀) *ᵥ v₁ = (F₁ - f₁ • 1) *ᵥ v₀ := by
    rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (F₁ *ᵥ v₀), hc₁])
  have h1 : P.degProjCompl *ᵥ v₁ = (G * (F₁ - f₁ • 1)) *ᵥ v₀ := by
    calc
      P.degProjCompl *ᵥ v₁ = (G * (f₀ • 1 - F₀)) *ᵥ v₁ := by rw [hG.mul_sub_eq_degProjCompl]
      _ = G *ᵥ ((f₀ • 1 - F₀) *ᵥ v₁) := (mulVec_mulVec v₁ G _).symm
      _ = G *ᵥ ((F₁ - f₁ • 1) *ᵥ v₀) := by rw [hsub]
      _ = (G * (F₁ - f₁ • 1)) *ᵥ v₀ := mulVec_mulVec v₀ G _
  have hGv₀ : G *ᵥ v₀ = 0 := by
    rw [← hv₀, mulVec_mulVec, hG.mul_proj, zero_mulVec]
  have h2 : (G * (F₁ - f₁ • 1)) *ᵥ v₀ = (G * F₁) *ᵥ v₀ := by
    rw [Matrix.mul_sub, sub_mulVec, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, hGv₀, smul_zero,
      sub_zero]
  exact ⟨h1, h1.trans h2⟩

/-- **First-order eigenvector formula (`G * (F₁ - f₁ • 1)` form)**: under intermediate normalization
`P *ᵥ v₁ = 0`, `v₁ = (G * (F₁ - f₁ • 1)) *ᵥ v₀`. -/
theorem firstOrder_eigenvector_eq_sub_of_coeff {P F₀ F₁ G : Matrix n n R} {v₀ v₁ : n → R}
    {f₀ f₁ : R} (hG : IsReducedResolvent P F₀ f₀ G) (hv₀ : P *ᵥ v₀ = v₀) (hv₁ : P *ᵥ v₁ = 0)
    (hc₁ : F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀) :
    v₁ = (G * (F₁ - f₁ • 1)) *ᵥ v₀ := by
  have hq := (degProjCompl_firstOrder_eigenvector_eq_of_coeff hG hv₀ hc₁).1
  rwa [degProjCompl_mulVec_eq_self_of_mulVec_eq_zero hv₁] at hq

/-- **First-order eigenvector formula (`G * F₁` form)**: under intermediate normalization
`P *ᵥ v₁ = 0`, `v₁ = (G * F₁) *ᵥ v₀`. -/
theorem firstOrder_eigenvector_eq_of_coeff {P F₀ F₁ G : Matrix n n R} {v₀ v₁ : n → R}
    {f₀ f₁ : R} (hG : IsReducedResolvent P F₀ f₀ G) (hv₀ : P *ᵥ v₀ = v₀) (hv₁ : P *ᵥ v₁ = 0)
    (hc₁ : F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀) :
    v₁ = (G * F₁) *ᵥ v₀ := by
  have hq := (degProjCompl_firstOrder_eigenvector_eq_of_coeff hG hv₀ hc₁).2
  rwa [degProjCompl_mulVec_eq_self_of_mulVec_eq_zero hv₁] at hq

/-- **General second-order master equation** (no normalization assumed on `v₁` or `v₂`):
`(P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ + ((P * F₁ * P) *ᵥ v₁ - f₁ • (P *ᵥ v₁)) = f₂ • v₀`. -/
theorem secondOrder_eigenvalue_master_eq_of_coeff {P F₀ F₁ F₂ G : Matrix n n R}
    {v₀ v₁ v₂ : n → R} {f₀ f₁ f₂ : R} (hG : IsReducedResolvent P F₀ f₀ G)
    (hPF₀ : P * F₀ = f₀ • P) (hv₀ : P *ᵥ v₀ = v₀)
    (hc₁ : F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀)
    (hc₂ : F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ = f₀ • v₂ + f₁ • v₁ + f₂ • v₀) :
    (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ + ((P * F₁ * P) *ᵥ v₁ - f₁ • (P *ᵥ v₁)) = f₂ • v₀ := by
  have h := congr_arg (P *ᵥ ·) hc₂
  rw [mulVec_add, mulVec_add, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
    mulVec_mulVec, hPF₀, smul_mulVec, add_assoc (f₀ • (P *ᵥ v₂)),
    add_assoc (f₀ • (P *ᵥ v₂))] at h
  have hcancel := add_left_cancel h
  have hv₁q : P.degProjCompl *ᵥ v₁ = (G * F₁) *ᵥ v₀ :=
    (degProjCompl_firstOrder_eigenvector_eq_of_coeff hG hv₀ hc₁).2
  have hsplit : P *ᵥ (F₁ *ᵥ v₁) = (P * F₁ * P) *ᵥ v₁ + (P * (F₁ * G * F₁)) *ᵥ v₀ := by
    calc
      P *ᵥ (F₁ *ᵥ v₁) = (P * F₁) *ᵥ (P *ᵥ v₁ + P.degProjCompl *ᵥ v₁) := by
        rw [mulVec_add_degProjCompl_mulVec, mulVec_mulVec]
      _ = (P * F₁) *ᵥ (P *ᵥ v₁) + (P * F₁) *ᵥ ((G * F₁) *ᵥ v₀) := by rw [mulVec_add, hv₁q]
      _ = (P * F₁ * P) *ᵥ v₁ + (P * (F₁ * G * F₁)) *ᵥ v₀ := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc P F₁ (G * F₁),
          ← Matrix.mul_assoc F₁ G F₁]
  have hcomb : (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ =
      (P * (F₁ * G * F₁)) *ᵥ v₀ + P *ᵥ (F₂ *ᵥ v₀) := by
    rw [← mulVec_mulVec, hv₀, Matrix.mul_add, add_mulVec, mulVec_mulVec]
  rw [hsplit, hv₀] at hcancel
  ext i
  have hi := congr_fun hcancel i
  have hc := congr_fun hcomb i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi hc ⊢
  linear_combination hi + hc

/-- **Second-order eigenvalue equation under intermediate normalization (`P *ᵥ v₁ = 0`)**:
`(P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀`. -/
theorem secondOrder_eigenvalue_eq_of_coeff {P F₀ F₁ F₂ G : Matrix n n R} {v₀ v₁ v₂ : n → R}
    {f₀ f₁ f₂ : R} (hG : IsReducedResolvent P F₀ f₀ G) (hPF₀ : P * F₀ = f₀ • P)
    (hv₀ : P *ᵥ v₀ = v₀) (hv₁ : P *ᵥ v₁ = 0)
    (hc₁ : F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀)
    (hc₂ : F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ = f₀ • v₂ + f₁ • v₁ + f₂ • v₀) :
    (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀ := by
  have hm := secondOrder_eigenvalue_master_eq_of_coeff hG hPF₀ hv₀ hc₁ hc₂
  have hp1 : (P * F₁ * P) *ᵥ v₁ = 0 := by rw [← mulVec_mulVec, hv₁, mulVec_zero]
  rw [hp1, hv₁, smul_zero, sub_self, add_zero] at hm
  exact hm

/-- **Second-order eigenvalue equation when `P * F₁ * P = 0` and `f₁ = 0`** (valid without any
normalization condition on `v₁` or `v₂`): `(P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀`. -/
theorem secondOrder_eigenvalue_eq_of_proj_mul_eq_zero {P F₀ F₁ F₂ G : Matrix n n R}
    {v₀ v₁ v₂ : n → R} {f₀ f₂ : R} (hG : IsReducedResolvent P F₀ f₀ G)
    (hPF₀ : P * F₀ = f₀ • P) (hPFP : P * F₁ * P = 0) (hv₀ : P *ᵥ v₀ = v₀)
    (hc₁ : F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + (0 : R) • v₀)
    (hc₂ : F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ = f₀ • v₂ + (0 : R) • v₁ + f₂ • v₀) :
    (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀ := by
  have hm := secondOrder_eigenvalue_master_eq_of_coeff hG hPF₀ hv₀ hc₁ hc₂
  rw [hPFP, zero_mulVec, zero_smul, sub_self, add_zero] at hm
  exact hm

/-- **Constructive converse (general `f₁`)**: if `v₀` lies in `range P` and solves the first- and
second-order reduced eigenvalue equations `(P * F₁ * P) *ᵥ v₀ = f₁ • v₀` and
`(P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀`, then setting `v₁ := (G * F₁) *ᵥ v₀` and
`v₂ := G *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀)` annihilates the `ε⁰`, `ε¹`, and `ε²` perturbation
residuals identically and satisfies `P *ᵥ v₁ = 0` and `P *ᵥ v₂ = 0`. -/
theorem secondOrder_perturbation_converse {P F₀ F₁ F₂ G : Matrix n n R} {v₀ : n → R}
    {f₀ f₁ f₂ : R} (hG : IsReducedResolvent P F₀ f₀ G) (hPF₀ : P * F₀ = f₀ • P)
    (hv₀ : P *ᵥ v₀ = v₀) (h1 : (P * F₁ * P) *ᵥ v₀ = f₁ • v₀)
    (h2 : (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀) :
    let v₁ : n → R := (G * F₁) *ᵥ v₀
    let v₂ : n → R := G *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀)
    P *ᵥ v₁ = 0 ∧ P *ᵥ v₂ = 0 ∧
      F₀ *ᵥ v₀ = f₀ • v₀ ∧
      F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀ ∧
      F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ = f₀ • v₂ + f₁ • v₁ + f₂ • v₀ ∧
      ∀ ε : R,
        (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
          (f₀ + ε * f₁ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂) =
        ε ^ 3 • (F₁ *ᵥ v₂ + F₂ *ᵥ v₁ - (f₁ • v₂ + f₂ • v₁)) +
          ε ^ 4 • (F₂ *ᵥ v₂ - f₂ • v₂) := by
  dsimp only
  set v₁ : n → R := (G * F₁) *ᵥ v₀
  set v₂ : n → R := G *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀)
  have hv₁P : P *ᵥ v₁ = 0 := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hG.proj_mul, Matrix.zero_mul, zero_mulVec]
  have hv₂P : P *ᵥ v₂ = 0 := by
    rw [mulVec_mulVec, hG.proj_mul, zero_mulVec]
  have hc₀ : F₀ *ᵥ v₀ = f₀ • v₀ := (hG.mulVec_eq_smul_iff_proj_mulVec_eq hPF₀ v₀).mpr hv₀
  have hc₁ : F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀ := by
    have hsub : (f₀ • 1 - F₀) *ᵥ v₁ = F₁ *ᵥ v₀ - f₁ • v₀ := by
      calc
        (f₀ • 1 - F₀) *ᵥ v₁ = (f₀ • 1 - F₀) *ᵥ (G *ᵥ (F₁ *ᵥ v₀)) := by
          rw [show v₁ = G *ᵥ (F₁ *ᵥ v₀) from (mulVec_mulVec v₀ G F₁).symm]
        _ = ((f₀ • 1 - F₀) * G) *ᵥ (F₁ *ᵥ v₀) := mulVec_mulVec _ _ G
        _ = P.degProjCompl *ᵥ (F₁ *ᵥ v₀) := by rw [hG.sub_mul_eq_degProjCompl]
        _ = F₁ *ᵥ v₀ - P *ᵥ (F₁ *ᵥ v₀) := by rw [degProjCompl_def, sub_mulVec, one_mulVec]
        _ = F₁ *ᵥ v₀ - (P * F₁ * P) *ᵥ v₀ := by
          rw [mulVec_mulVec, ← mulVec_mulVec v₀ (P * F₁) P, hv₀]
        _ = F₁ *ᵥ v₀ - f₁ • v₀ := by rw [h1]
    ext i
    have hi := congr_fun hsub i
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    linear_combination -hi
  have hc₂ : F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ = f₀ • v₂ + f₁ • v₁ + f₂ • v₀ := by
    have hsub : (f₀ • 1 - F₀) *ᵥ v₂ = F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀ - f₂ • v₀ := by
      have hPact : P *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀) = f₂ • v₀ := by
        rw [mulVec_add, mulVec_sub, mulVec_smul, hv₁P, smul_zero, sub_zero]
        calc
          P *ᵥ (F₁ *ᵥ v₁) + P *ᵥ (F₂ *ᵥ v₀) =
              (P * (F₁ * G * F₁ + F₂)) *ᵥ v₀ := by
            rw [Matrix.mul_add, add_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
              Matrix.mul_assoc P F₁ (G * F₁), ← Matrix.mul_assoc F₁ G F₁]
          _ = (P * (F₁ * G * F₁ + F₂)) *ᵥ (P *ᵥ v₀) := by rw [hv₀]
          _ = (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ := mulVec_mulVec v₀ _ P
          _ = f₂ • v₀ := h2
      calc
        (f₀ • 1 - F₀) *ᵥ v₂ = ((f₀ • 1 - F₀) * G) *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀) :=
          mulVec_mulVec _ _ G
        _ = P.degProjCompl *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀) := by rw [hG.sub_mul_eq_degProjCompl]
        _ = (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀) - P *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀) := by
          rw [degProjCompl_def, sub_mulVec, one_mulVec]
        _ = F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀ - f₂ • v₀ := by rw [hPact]
    ext i
    have hi := congr_fun hsub i
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    linear_combination -hi
  refine ⟨hv₁P, hv₂P, hc₀, hc₁, hc₂, fun ε ↦ ?_⟩
  rw [quadratic_eigen_residual_eq, hc₀, hc₁, hc₂, sub_self, sub_self, sub_self, smul_zero,
    smul_zero, add_zero, add_zero, zero_add]

/-- **Constructive converse when `P * F₁ * P = 0` (`f₁ = 0`)**: setting `v₁ := (G * F₁) *ᵥ v₀`
and `v₂ := (G * (F₁ * G * F₁ + F₂)) *ᵥ v₀` annihilates the `ε⁰`, `ε¹`, and `ε²` perturbation
residuals identically. -/
theorem secondOrder_perturbation_converse_of_proj_mul_eq_zero {P F₀ F₁ F₂ G : Matrix n n R}
    {v₀ : n → R} {f₀ f₂ : R} (hG : IsReducedResolvent P F₀ f₀ G) (hPF₀ : P * F₀ = f₀ • P)
    (hPFP : P * F₁ * P = 0) (hv₀ : P *ᵥ v₀ = v₀)
    (h2 : (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀) :
    let v₁ : n → R := (G * F₁) *ᵥ v₀
    let v₂ : n → R := (G * (F₁ * G * F₁ + F₂)) *ᵥ v₀
    P *ᵥ v₁ = 0 ∧ P *ᵥ v₂ = 0 ∧
      F₀ *ᵥ v₀ = f₀ • v₀ ∧
      F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ ∧
      F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ = f₀ • v₂ + f₂ • v₀ ∧
      ∀ ε : R,
        (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
          (f₀ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂) =
        ε ^ 3 • (F₁ *ᵥ v₂ + F₂ *ᵥ v₁ - f₂ • v₁) + ε ^ 4 • (F₂ *ᵥ v₂ - f₂ • v₂) := by
  have h1 : (P * F₁ * P) *ᵥ v₀ = (0 : R) • v₀ := by rw [hPFP, zero_mulVec, zero_smul]
  have hconv := secondOrder_perturbation_converse hG hPF₀ hv₀ h1 h2
  have hv₂_eq : G *ᵥ (F₁ *ᵥ ((G * F₁) *ᵥ v₀) - (0 : R) • ((G * F₁) *ᵥ v₀) + F₂ *ᵥ v₀) =
      (G * (F₁ * G * F₁ + F₂)) *ᵥ v₀ := by
    rw [zero_smul, sub_zero, mulVec_mulVec, ← Matrix.mul_assoc F₁ G F₁, ← add_mulVec, mulVec_mulVec]
  dsimp only at hconv ⊢
  rw [hv₂_eq] at hconv
  simpa only [zero_smul, add_zero, mul_zero, zero_add] using hconv

end WithDecidableEq
end EffectiveHamiltonianAndAlgebraicHierarchy

/-! ### Analytic `O(ε³)` perturbation hierarchy over nontrivially normed fields -/

section AnalyticHierarchy

section AnalyticNoDecidableEq

variable {n 𝕜 : Type*} [Fintype n] [NontriviallyNormedField 𝕜]

private lemma eq_zero_of_isBigO_pow_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {c : E} {k : ℕ} (h : (fun ε : 𝕜 ↦ ε ^ k • c) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ (k + 1))) :
    c = 0 := by
  by_contra hc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hbound⟩ := hC
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  let r : ℝ := min δ (‖c‖ / M)
  have hr_pos : 0 < r := lt_min hδ (div_pos hc_pos hM_pos)
  obtain ⟨ε, hε_pos, hε_lt⟩ := NormedField.exists_norm_lt 𝕜 hr_pos
  have hε_δ : dist ε 0 < δ := by
    rw [dist_zero_right]; exact hε_lt.trans_le (min_le_left _ _)
  have hb := hbound hε_δ
  rw [norm_smul, norm_pow, norm_pow, pow_succ] at hb
  have hpow_pos : 0 < ‖ε‖ ^ k := pow_pos hε_pos k
  have hle : ‖c‖ ≤ C * ‖ε‖ := by
    have hmul : ‖ε‖ ^ k * ‖c‖ ≤ ‖ε‖ ^ k * (C * ‖ε‖) := by linarith
    exact le_of_mul_le_mul_left hmul hpow_pos
  have hlt : C * ‖ε‖ < ‖c‖ := by
    calc
      C * ‖ε‖ ≤ max C 0 * ‖ε‖ := mul_le_mul_of_nonneg_right (le_max_left C 0) hε_pos.le
      _ < M * ‖ε‖ := mul_lt_mul_of_pos_right (lt_add_one (max C 0)) hε_pos
      _ < M * (‖c‖ / M) := mul_lt_mul_of_pos_left (hε_lt.trans_le (min_le_right _ _)) hM_pos
      _ = ‖c‖ := mul_div_cancel₀ ‖c‖ hM_pos.ne'
  linarith

private lemma isBigO_pow_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (k : ℕ) (w : E) : (fun ε : 𝕜 ↦ ε ^ k • w) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ k) :=
  Asymptotics.isBigO_iff.mpr ⟨‖w‖, Filter.Eventually.of_forall fun ε ↦ by
    rw [norm_smul, mul_comm]⟩

private lemma isBigO_pow_of_le {k m : ℕ} (hkm : k ≤ m) :
    (fun ε : 𝕜 ↦ ε ^ m) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ k) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
  rw [dist_zero_right] at hε
  rw [one_mul, norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg ε) hε.le hkm

private lemma coeff_eq_zero_of_isBigO_cubic {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {c₀ c₁ c₂ : E}
    (h : (fun ε : 𝕜 ↦ c₀ + ε • c₁ + ε ^ 2 • c₂) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3)) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h1 : (fun ε : 𝕜 ↦ ε • c₁) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 1) := by
    simpa only [pow_one] using isBigO_pow_smul_self (𝕜 := 𝕜) 1 c₁
  have h2 : (fun ε : 𝕜 ↦ ε ^ 2 • c₂) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 2) :=
    isBigO_pow_smul_self 2 c₂
  have hc₀ : c₀ = 0 := by
    have h0' : (fun ε : 𝕜 ↦ ε ^ 0 • c₀) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 1) := by
      have hsub := ((h.trans (isBigO_pow_of_le (𝕜 := 𝕜) (by omega : 1 ≤ 3))).sub
        (h2.trans (isBigO_pow_of_le (𝕜 := 𝕜) (by omega : 1 ≤ 2)))).sub h1
      simpa only [pow_zero, one_smul, add_sub_cancel_right] using hsub
    exact eq_zero_of_isBigO_pow_succ h0'
  subst hc₀
  have hc₁ : c₁ = 0 := by
    have h1' : (fun ε : 𝕜 ↦ ε ^ 1 • c₁) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 2) := by
      have hsub := (h.trans (isBigO_pow_of_le (𝕜 := 𝕜) (by omega : 2 ≤ 3))).sub h2
      simpa only [zero_add, pow_one, add_sub_cancel_right] using hsub
    exact eq_zero_of_isBigO_pow_succ h1'
  subst hc₁
  have hc₂ : c₂ = 0 := by
    have h2' : (fun ε : 𝕜 ↦ ε ^ 2 • c₂) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := by
      simpa only [zero_add, smul_zero] using h
    exact eq_zero_of_isBigO_pow_succ h2'
  exact ⟨rfl, rfl, hc₂⟩

/-- **Analytic `O(ε³)` residual characterization**: over any nontrivially normed field `𝕜`, the
quadratic eigenvalue residual `(F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
(f₀ + ε * f₁ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂)` is `=O[𝓝 0] (fun ε ↦ ε ^ 3)` if and
only if the `ε⁰`, `ε¹`, and `ε²` coefficient equations vanish identically. -/
theorem isBigO_cubic_quadratic_eigen_residual_iff (F₀ F₁ F₂ : Matrix n n 𝕜) (v₀ v₁ v₂ : n → 𝕜)
    (f₀ f₁ f₂ : 𝕜) :
    (fun ε : 𝕜 ↦ (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
        (f₀ + ε * f₁ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂)) =O[𝓝 0]
      (fun ε : 𝕜 ↦ ε ^ 3) ↔
    F₀ *ᵥ v₀ = f₀ • v₀ ∧
      F₀ *ᵥ v₁ + F₁ *ᵥ v₀ = f₀ • v₁ + f₁ • v₀ ∧
      F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ = f₀ • v₂ + f₁ • v₁ + f₂ • v₀ := by
  have htail :
      (fun ε : 𝕜 ↦
        ε ^ 3 • (F₁ *ᵥ v₂ + F₂ *ᵥ v₁ - (f₁ • v₂ + f₂ • v₁)) +
          ε ^ 4 • (F₂ *ᵥ v₂ - f₂ • v₂)) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) :=
    (isBigO_pow_smul_self 3 _).add
      ((isBigO_pow_smul_self 4 _).trans (isBigO_pow_of_le (by omega : 3 ≤ 4)))
  constructor
  · intro h
    have hquad :
        (fun ε : 𝕜 ↦
          (F₀ *ᵥ v₀ - f₀ • v₀) +
          ε • (F₀ *ᵥ v₁ + F₁ *ᵥ v₀ - (f₀ • v₁ + f₁ • v₀)) +
          ε ^ 2 • (F₀ *ᵥ v₂ + F₁ *ᵥ v₁ + F₂ *ᵥ v₀ - (f₀ • v₂ + f₁ • v₁ + f₂ • v₀))) =O[𝓝 0]
        (fun ε : 𝕜 ↦ ε ^ 3) := by
      have hsub := h.sub htail
      refine hsub.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
      dsimp only
      rw [quadratic_eigen_residual_eq, add_assoc _ (ε ^ 3 • _), add_sub_cancel_right]
    obtain ⟨h0, h1, h2⟩ := coeff_eq_zero_of_isBigO_cubic hquad
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine htail.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only
    rw [quadratic_eigen_residual_eq, h0, h1, h2, sub_self, sub_self, sub_self, smul_zero,
      smul_zero, add_zero, add_zero, zero_add]

/-- **Reduction from `O(ε³)`-expanded families to the quadratic truncation**: if
`F ε = F₀ + ε • F₁ + ε ^ 2 • F₂ + O(ε³)` entrywise, `v ε = v₀ + ε • v₁ + ε ^ 2 • v₂ + O(ε³)`,
`f ε = f₀ + ε * f₁ + ε ^ 2 * f₂ + O(ε³)`, and `F ε *ᵥ v ε - f ε • v ε = O(ε³)` at `𝓝 0`, then
the quadratic truncation residual is also `=O[𝓝 0] (fun ε ↦ ε ^ 3)`. -/
theorem isBigO_cubic_quadratic_of_isBigO_family {F : 𝕜 → Matrix n n 𝕜} {v : 𝕜 → n → 𝕜}
    {f : 𝕜 → 𝕜} {F₀ F₁ F₂ : Matrix n n 𝕜} {v₀ v₁ v₂ : n → 𝕜} {f₀ f₁ f₂ : 𝕜}
    (hF : ∀ i j : n,
      (fun ε : 𝕜 ↦ F ε i j - (F₀ + ε • F₁ + ε ^ 2 • F₂) i j) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3))
    (hv : (fun ε : 𝕜 ↦ v ε - (v₀ + ε • v₁ + ε ^ 2 • v₂)) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3))
    (hf : (fun ε : 𝕜 ↦ f ε - (f₀ + ε * f₁ + ε ^ 2 * f₂)) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3))
    (heig : (fun ε : 𝕜 ↦ F ε *ᵥ v ε - f ε • v ε) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3)) :
    (fun ε : 𝕜 ↦ (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
        (f₀ + ε * f₁ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂)) =O[𝓝 0]
      (fun ε : 𝕜 ↦ ε ^ 3) := by
  let Ft : 𝕜 → Matrix n n 𝕜 := fun ε ↦ F₀ + ε • F₁ + ε ^ 2 • F₂
  let vt : 𝕜 → n → 𝕜 := fun ε ↦ v₀ + ε • v₁ + ε ^ 2 • v₂
  let ft : 𝕜 → 𝕜 := fun ε ↦ f₀ + ε * f₁ + ε ^ 2 * f₂
  have hO1_poly : ∀ (a b c : 𝕜),
      (fun ε : 𝕜 ↦ a + ε * b + ε ^ 2 * c) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) := fun a b c ↦ by
      have ha : (fun _ : 𝕜 ↦ a) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) :=
        Asymptotics.isBigO_const_const a one_ne_zero _
      have hb : (fun ε : 𝕜 ↦ ε * b) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
        have h1 : (fun ε : 𝕜 ↦ ε ^ 1 • b) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 0) :=
          (isBigO_pow_smul_self 1 b).trans (isBigO_pow_of_le (by omega : 0 ≤ 1))
        simpa only [pow_one, pow_zero, smul_eq_mul] using h1
      have hc : (fun ε : 𝕜 ↦ ε ^ 2 * c) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
        have h2 : (fun ε : 𝕜 ↦ ε ^ 2 • c) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 0) :=
          (isBigO_pow_smul_self 2 c).trans (isBigO_pow_of_le (by omega : 0 ≤ 2))
        simpa only [pow_zero, smul_eq_mul] using h2
      exact (ha.add hb).add hc
  have hvi : ∀ j : n, (fun ε : 𝕜 ↦ v ε j - vt ε j) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := fun j ↦
    (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ε ↦ by
      simpa only [one_mul, Pi.sub_apply] using norm_le_pi_norm (v ε - vt ε) j)).trans hv
  have hv_O1 : ∀ j : n, (fun ε : 𝕜 ↦ v ε j) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) := fun j ↦ by
    have hvt : (fun ε : 𝕜 ↦ vt ε j) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
      simpa only [vt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hO1_poly (v₀ j) (v₁ j) (v₂ j)
    have hrem : (fun ε : 𝕜 ↦ v ε j - vt ε j) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) := by
      simpa only [pow_zero] using (hvi j).trans (isBigO_pow_of_le (by omega : 0 ≤ 3))
    simpa only [sub_add_cancel] using hrem.add hvt
  have hcoord : ∀ i : n,
      (fun ε : 𝕜 ↦ (Ft ε *ᵥ vt ε - ft ε • vt ε) i) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := fun i ↦ by
    have heigi : (fun ε : 𝕜 ↦ (F ε *ᵥ v ε - f ε • v ε) i) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) :=
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ε ↦ by
        simpa only [one_mul] using norm_le_pi_norm (F ε *ᵥ v ε - f ε • v ε) i)).trans heig
    have hdiffF : (fun ε : 𝕜 ↦ (F ε *ᵥ v ε) i - (Ft ε *ᵥ vt ε) i) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := by
      have hterm : ∀ j : n,
          (fun ε : 𝕜 ↦ F ε i j * v ε j - Ft ε i j * vt ε j) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) :=
        fun j ↦ by
          have h1 : (fun ε : 𝕜 ↦ (F ε i j - Ft ε i j) * v ε j) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := by
            simpa only [mul_one] using (hF i j).mul (hv_O1 j)
          have hFt_O1 : (fun ε : 𝕜 ↦ Ft ε i j) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) :=
            (hO1_poly (F₀ i j) (F₁ i j) (F₂ i j)).congr'
              (Filter.Eventually.of_forall fun ε ↦ by
                simp only [Ft, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul])
              Filter.EventuallyEq.rfl
          have h2 : (fun ε : 𝕜 ↦ Ft ε i j * (v ε j - vt ε j)) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := by
            simpa only [one_mul] using hFt_O1.mul (hvi j)
          have hadd := h1.add h2
          refine hadd.congr' (Filter.Eventually.of_forall fun ε ↦ by ring) Filter.EventuallyEq.rfl
      have hsum : (fun ε : 𝕜 ↦ ∑ j : n, (F ε i j * v ε j - Ft ε i j * vt ε j)) =O[𝓝 0]
          (fun ε : 𝕜 ↦ ε ^ 3) :=
        (Asymptotics.IsBigO.sum (s := Finset.univ) fun j _ ↦ hterm j).congr'
          (Filter.Eventually.of_forall fun ε ↦ by simp only [Finset.sum_apply])
          Filter.EventuallyEq.rfl
      refine hsum.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
      simp [mulVec, dotProduct, Finset.sum_sub_distrib]
    have hdifff : (fun ε : 𝕜 ↦ (f ε • v ε) i - (ft ε • vt ε) i) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := by
      have h1 : (fun ε : 𝕜 ↦ (f ε - ft ε) * v ε i) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := by
        simpa only [mul_one] using hf.mul (hv_O1 i)
      have h2 : (fun ε : 𝕜 ↦ ft ε * (v ε i - vt ε i)) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := by
        simpa only [one_mul] using (hO1_poly f₀ f₁ f₂).mul (hvi i)
      have hadd := h1.add h2
      refine hadd.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hcomb := (heigi.sub hdiffF).add hdifff
    refine hcomb.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
    simp only [Pi.sub_apply]; ring
  rw [Asymptotics.isBigO_pi]
  exact hcoord

end AnalyticNoDecidableEq

section AnalyticWithDecidableEq

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [NontriviallyNormedField 𝕜]

/-- **Second-order degenerate perturbation hierarchy (analytic `O(ε³)` form, with intermediate
normalization `P *ᵥ v₁ = 0`)**: extracts the zeroth-order eigenpair equation, first-order
eigenvalue equation, first-order eigenvector formulas (`v₁ = (G * (F₁ - f₁ • 1)) *ᵥ v₀` and
`v₁ = (G * F₁) *ᵥ v₀`), second-order eigenvalue equation, and effective Hamiltonian action. -/
theorem secondOrder_perturbation_hierarchy_of_isBigO {P F₀ F₁ F₂ G : Matrix n n 𝕜}
    {v₀ v₁ v₂ : n → 𝕜} {f₀ f₁ f₂ : 𝕜} (hG : IsReducedResolvent P F₀ f₀ G)
    (hPF₀ : P * F₀ = f₀ • P) (hv₀ : P *ᵥ v₀ = v₀) (hv₁ : P *ᵥ v₁ = 0)
    (hO : (fun ε : 𝕜 ↦ (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
        (f₀ + ε * f₁ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂)) =O[𝓝 0]
      (fun ε : 𝕜 ↦ ε ^ 3)) :
    F₀ *ᵥ v₀ = f₀ • v₀ ∧
      (P * F₁ * P) *ᵥ v₀ = f₁ • v₀ ∧
      v₁ = (G * (F₁ - f₁ • 1)) *ᵥ v₀ ∧
      v₁ = (G * F₁) *ᵥ v₀ ∧
      (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀ ∧
      ∀ ε : 𝕜, effectiveHamiltonian P F₁ F₂ G f₀ ε *ᵥ v₀ = (f₀ + ε * f₁ + ε ^ 2 * f₂) • v₀ := by
  obtain ⟨hc₀, hc₁, hc₂⟩ :=
    (isBigO_cubic_quadratic_eigen_residual_iff F₀ F₁ F₂ v₀ v₁ v₂ f₀ f₁ f₂).mp hO
  have h1 := firstOrder_eigenvalue_eq_of_coeff hPF₀ hv₀ hc₁
  have h2 := secondOrder_eigenvalue_eq_of_coeff hG hPF₀ hv₀ hv₁ hc₁ hc₂
  exact ⟨hc₀, h1, firstOrder_eigenvector_eq_sub_of_coeff hG hv₀ hv₁ hc₁,
    firstOrder_eigenvector_eq_of_coeff hG hv₀ hv₁ hc₁, h2,
    effectiveHamiltonian_mulVec_eq_smul hG.proj_idempotent hv₀ h1 h2⟩

/-- **Second-order degenerate perturbation hierarchy when `P * F₁ * P = 0` and `f₁ = 0`**
(analytic `O(ε³)` form, requiring no normalization on `v₁` or `v₂`). -/
theorem secondOrder_perturbation_hierarchy_of_isBigO_of_proj_mul_eq_zero
    {P F₀ F₁ F₂ G : Matrix n n 𝕜} {v₀ v₁ v₂ : n → 𝕜} {f₀ f₂ : 𝕜}
    (hG : IsReducedResolvent P F₀ f₀ G) (hPF₀ : P * F₀ = f₀ • P) (hPFP : P * F₁ * P = 0)
    (hv₀ : P *ᵥ v₀ = v₀)
    (hO : (fun ε : 𝕜 ↦ (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
        (f₀ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂)) =O[𝓝 0]
      (fun ε : 𝕜 ↦ ε ^ 3)) :
    F₀ *ᵥ v₀ = f₀ • v₀ ∧
      P.degProjCompl *ᵥ v₁ = (G * F₁) *ᵥ v₀ ∧
      (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀ ∧
      ∀ ε : 𝕜, effectiveHamiltonian P F₁ F₂ G f₀ ε *ᵥ v₀ = (f₀ + ε ^ 2 * f₂) • v₀ := by
  have hO' : (fun ε : 𝕜 ↦ (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
      (f₀ + ε * 0 + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂)) =O[𝓝 0] (fun ε : 𝕜 ↦ ε ^ 3) := by
    simpa only [mul_zero, add_zero] using hO
  obtain ⟨hc₀, hc₁, hc₂⟩ :=
    (isBigO_cubic_quadratic_eigen_residual_iff F₀ F₁ F₂ v₀ v₁ v₂ f₀ 0 f₂).mp hO'
  have h1 : (P * F₁ * P) *ᵥ v₀ = (0 : 𝕜) • v₀ := by rw [hPFP, zero_mulVec, zero_smul]
  have h2 := secondOrder_eigenvalue_eq_of_proj_mul_eq_zero hG hPF₀ hPFP hv₀ hc₁ hc₂
  refine ⟨hc₀, (degProjCompl_firstOrder_eigenvector_eq_of_coeff hG hv₀ hc₁).2, h2, fun ε ↦ ?_⟩
  simpa only [mul_zero, add_zero] using
    effectiveHamiltonian_mulVec_eq_smul hG.proj_idempotent hv₀ h1 h2 ε

/-- **Analytic constructive converse**: any solution `v₀ ∈ range P` of the first- and second-order
reduced eigenvalue equations lifts via `v₁ := (G * F₁) *ᵥ v₀` and
`v₂ := G *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀)` to an `O(ε³)` approximate eigenpair at `𝓝 0`. -/
theorem isBigO_cubic_of_secondOrder_eigenvector {P F₀ F₁ F₂ G : Matrix n n 𝕜} {v₀ : n → 𝕜}
    {f₀ f₁ f₂ : 𝕜} (hG : IsReducedResolvent P F₀ f₀ G) (hPF₀ : P * F₀ = f₀ • P)
    (hv₀ : P *ᵥ v₀ = v₀) (h1 : (P * F₁ * P) *ᵥ v₀ = f₁ • v₀)
    (h2 : (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀ = f₂ • v₀) :
    let v₁ : n → 𝕜 := (G * F₁) *ᵥ v₀
    let v₂ : n → 𝕜 := G *ᵥ (F₁ *ᵥ v₁ - f₁ • v₁ + F₂ *ᵥ v₀)
    (fun ε : 𝕜 ↦ (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀ + ε • v₁ + ε ^ 2 • v₂) -
        (f₀ + ε * f₁ + ε ^ 2 * f₂) • (v₀ + ε • v₁ + ε ^ 2 • v₂)) =O[𝓝 0]
      (fun ε : 𝕜 ↦ ε ^ 3) := by
  dsimp only
  obtain ⟨-, -, hc₀, hc₁, hc₂, -⟩ := secondOrder_perturbation_converse hG hPF₀ hv₀ h1 h2
  exact (isBigO_cubic_quadratic_eigen_residual_iff F₀ F₁ F₂ v₀ _ _ f₀ f₁ f₂).mpr ⟨hc₀, hc₁, hc₂⟩

end AnalyticWithDecidableEq
end AnalyticHierarchy

/-! ### Nontrivial `3 × 3` degenerate perturbation witnesses -/

section Witnesses

/-- **Positive and negative `3 × 3` witnesses for `Matrix.IsReducedResolvent`**: on
`F₀ = diag(1, 1, 3)` at the degenerate eigenvalue `f₀ = 1` (multiplicity `2`),
`G = diag(0, 0, -1/2)` satisfies `IsReducedResolvent P F₀ 1 G`, whereas neither `-G` nor `0`
does. -/
theorem exists_isReducedResolvent_and_not_isReducedResolvent_threeByThree :
    let d : Fin 3 → ℝ := fun i ↦ if i = 2 then 3 else 1
    let P : Matrix (Fin 3) (Fin 3) ℝ := degDiagProj d 1
    let F₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
    let G : Matrix (Fin 3) (Fin 3) ℝ := reducedResolventDiag d 1
    IsReducedResolvent P F₀ 1 G ∧ ¬ IsReducedResolvent P F₀ 1 (-G) ∧
      ¬ IsReducedResolvent P F₀ 1 0 := by
  dsimp only
  set d : Fin 3 → ℝ := fun i ↦ if i = 2 then 3 else 1
  set P : Matrix (Fin 3) (Fin 3) ℝ := degDiagProj d 1
  set F₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
  set G : Matrix (Fin 3) (Fin 3) ℝ := reducedResolventDiag d 1
  have hpos : IsReducedResolvent P F₀ 1 G := isReducedResolvent_reducedResolventDiag d 1
  have hd2 : d 2 ≠ 1 := by simp [d]
  have hP22 : P 2 2 = 0 := degDiagProj_apply_diag_of_ne d 1 hd2
  have h1P22 : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - P) 2 2 = 1 := by
    rw [Matrix.sub_apply, one_apply_eq, hP22, sub_zero]
  have hneg_sign : ¬ IsReducedResolvent P F₀ 1 (-G) := fun h ↦ by
    have h22 := congr_fun (congr_fun h.2.2.1 2) 2
    have hG22 := congr_fun (congr_fun hpos.2.2.1 2) 2
    rw [Matrix.neg_mul, Matrix.neg_apply, hG22, h1P22] at h22
    norm_num at h22
  have hneg_zero : ¬ IsReducedResolvent P F₀ 1 0 := fun h ↦ by
    have h22 := congr_fun (congr_fun h.2.2.1 2) 2
    rw [Matrix.zero_mul, Matrix.zero_apply, h1P22] at h22
    norm_num at h22
  exact ⟨hpos, hneg_sign, hneg_zero⟩

/-- **Concrete `3 × 3` degenerate splitting and first-order sign witness**: for
`F₀ = diag(1, 1, 3)` (`r = 2` degenerate eigenspace at `f₀ = 1`) and non-diagonal perturbations
`F₁, F₂` with `P * F₁ * P = 0`, the effective Hamiltonian splits the degenerate eigenspace into
eigenvalues `1 - ε ^ 2` (on `v₀⁺ = (1, 1, 0)`) and `1 + ε ^ 2` (on `v₀⁻ = (1, -1, 0)`), the
constructed `v₁⁺ = (G * F₁) *ᵥ v₀⁺` and `v₂⁺` achieve an `O(ε³)` residual, and the opposite sign
`-(G * F₁) *ᵥ v₀⁺` fails the first-order eigenvector equation. -/
theorem degenerate_perturbation_threeByThree_witness :
    let d : Fin 3 → ℝ := fun i ↦ if i = 2 then 3 else 1
    let P : Matrix (Fin 3) (Fin 3) ℝ := degDiagProj d 1
    let F₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
    let G : Matrix (Fin 3) (Fin 3) ℝ := reducedResolventDiag d 1
    let F₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 2 ∧ j = 2 then 1 else if i = 2 ∨ j = 2 then 2 else 0
    let F₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 2 ∧ j = 2 then 0 else if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 2
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
    let v₀_pos : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 1
    let v₀_neg : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
    let v₁_pos : Fin 3 → ℝ := (G * F₁) *ᵥ v₀_pos
    let v₂_pos : Fin 3 → ℝ := (G * (F₁ * G * F₁ + F₂)) *ᵥ v₀_pos
    IsReducedResolvent P F₀ 1 G ∧
      P * F₁ * P = 0 ∧
      (∀ ε : ℝ, effectiveHamiltonian P F₁ F₂ G 1 ε *ᵥ v₀_pos = (1 + ε ^ 2 * (-1)) • v₀_pos) ∧
      (∀ ε : ℝ, effectiveHamiltonian P F₁ F₂ G 1 ε *ᵥ v₀_neg = (1 + ε ^ 2 * 1) • v₀_neg) ∧
      v₁_pos = (fun i : Fin 3 ↦ if i = 2 then -2 else 0) ∧
      F₀ *ᵥ (-v₁_pos) + F₁ *ᵥ v₀_pos ≠ (1 : ℝ) • (-v₁_pos) ∧
      (fun ε : ℝ ↦ (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀_pos + ε • v₁_pos + ε ^ 2 • v₂_pos) -
          (1 + ε ^ 2 * (-1)) • (v₀_pos + ε • v₁_pos + ε ^ 2 • v₂_pos)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 3) := by
  dsimp only
  set d : Fin 3 → ℝ := fun i ↦ if i = 2 then 3 else 1
  set P : Matrix (Fin 3) (Fin 3) ℝ := degDiagProj d 1
  set F₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
  set G : Matrix (Fin 3) (Fin 3) ℝ := reducedResolventDiag d 1
  set F₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 2 ∧ j = 2 then 1 else if i = 2 ∨ j = 2 then 2 else 0
  set F₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 2 ∧ j = 2 then 0 else if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  set v₀_pos : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 1
  set v₀_neg : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  set v₁_pos : Fin 3 → ℝ := (G * F₁) *ᵥ v₀_pos
  set v₂_pos : Fin 3 → ℝ := (G * (F₁ * G * F₁ + F₂)) *ᵥ v₀_pos
  have hG : IsReducedResolvent P F₀ 1 G := isReducedResolvent_reducedResolventDiag d 1
  have hPF₀ : P * F₀ = (1 : ℝ) • P := degDiagProj_mul_diagonal d 1
  have hd0 : d 0 = 1 := by simp [d]
  have hd1 : d 1 = 1 := by simp [d]
  have hd2 : d 2 ≠ 1 := by simp [d]
  have hP00 : P 0 0 = 1 := degDiagProj_apply_diag_of_eq d 1 hd0
  have hP11 : P 1 1 = 1 := degDiagProj_apply_diag_of_eq d 1 hd1
  have hP22 : P 2 2 = 0 := degDiagProj_apply_diag_of_ne d 1 hd2
  have hG00 : G 0 0 = 0 := reducedResolventDiag_apply_diag_of_eq d 1 hd0
  have hG11 : G 1 1 = 0 := reducedResolventDiag_apply_diag_of_eq d 1 hd1
  have hG22 : G 2 2 = -(1 / 2 : ℝ) := by
    have h : reducedResolventDiag d 1 2 2 = (1 - d 2)⁻¹ :=
      reducedResolventDiag_apply_diag_of_ne d 1 hd2
    rw [show G 2 2 = reducedResolventDiag d 1 2 2 from rfl, h]
    simp [d]; norm_num
  have hP_entry : ∀ i j : Fin 3, P i j = if i = j ∧ i ≠ 2 then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P, hP00, hP11, hP22]
  have hG_entry : ∀ i j : Fin 3, G i j = if i = 2 ∧ j = 2 then -(1 / 2 : ℝ) else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [G, hG00, hG11, hG22]
  have hPFP : P * F₁ * P = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hP_entry, F₁]
  have hv₀_posP : P *ᵥ v₀_pos = v₀_pos := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, hP_entry, v₀_pos]
  have hv₀_negP : P *ᵥ v₀_neg = v₀_neg := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, hP_entry, v₀_neg]
  have heig_pos : (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀_pos = (-1 : ℝ) • v₀_pos := by
    ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, hP_entry, hG_entry, F₁, F₂,
        v₀_pos] <;> norm_num
  have heig_neg : (P * (F₁ * G * F₁ + F₂) * P) *ᵥ v₀_neg = (1 : ℝ) • v₀_neg := by
    ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, hP_entry, hG_entry, F₁, F₂,
        v₀_neg] <;> norm_num
  have hv₁_val : v₁_pos = fun i : Fin 3 ↦ if i = 2 then -2 else 0 := by
    ext i
    fin_cases i <;>
      simp [v₁_pos, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, hG_entry, F₁,
        v₀_pos]
    norm_num
  have hwrong_sign : F₀ *ᵥ (-v₁_pos) + F₁ *ᵥ v₀_pos ≠ (1 : ℝ) • (-v₁_pos) := fun h ↦ by
    have h2 := congr_fun h 2
    simp [F₀, d, F₁, hv₁_val, v₀_pos, mulVec, dotProduct, Fin.sum_univ_three] at h2
    norm_num at h2
  have h1_pos : (P * F₁ * P) *ᵥ v₀_pos = (0 : ℝ) • v₀_pos := by rw [hPFP, zero_mulVec, zero_smul]
  have h1_neg : (P * F₁ * P) *ᵥ v₀_neg = (0 : ℝ) • v₀_neg := by rw [hPFP, zero_mulVec, zero_smul]
  have hO_pos : (fun ε : ℝ ↦
      (F₀ + ε • F₁ + ε ^ 2 • F₂) *ᵥ (v₀_pos + ε • v₁_pos + ε ^ 2 • v₂_pos) -
        (1 + ε ^ 2 * (-1)) • (v₀_pos + ε • v₁_pos + ε ^ 2 • v₂_pos)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 3) := by
    have hconv := secondOrder_perturbation_converse_of_proj_mul_eq_zero hG hPF₀ hPFP hv₀_posP
      heig_pos
    obtain ⟨-, -, hc₀, hc₁, hc₂, -⟩ := hconv
    have hc₁' : F₀ *ᵥ v₁_pos + F₁ *ᵥ v₀_pos = (1 : ℝ) • v₁_pos + (0 : ℝ) • v₀_pos := by
      simpa only [zero_smul, add_zero] using hc₁
    have hc₂' : F₀ *ᵥ v₂_pos + F₁ *ᵥ v₁_pos + F₂ *ᵥ v₀_pos =
        (1 : ℝ) • v₂_pos + (0 : ℝ) • v₁_pos + (-1 : ℝ) • v₀_pos := by
      simpa only [zero_smul, add_zero] using hc₂
    have hO := (isBigO_cubic_quadratic_eigen_residual_iff F₀ F₁ F₂ v₀_pos v₁_pos v₂_pos 1 0
      (-1)).mpr ⟨hc₀, hc₁', hc₂'⟩
    simpa only [mul_zero, add_zero] using hO
  refine ⟨hG, hPFP, fun ε ↦ ?_, fun ε ↦ ?_, hv₁_val, hwrong_sign, hO_pos⟩
  · simpa only [mul_zero, add_zero] using
      effectiveHamiltonian_mulVec_eq_smul hG.proj_idempotent hv₀_posP h1_pos heig_pos ε
  · simpa only [mul_zero, add_zero] using
      effectiveHamiltonian_mulVec_eq_smul hG.proj_idempotent hv₀_negP h1_neg heig_neg ε

end Witnesses

end Matrix
