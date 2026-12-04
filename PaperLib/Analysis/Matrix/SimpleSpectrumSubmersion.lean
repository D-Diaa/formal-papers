/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SimpleSpectrumSmoothness
public import PaperLib.Analysis.Matrix.SpectralQuotientMetric
public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Topology.Algebra.ProperAction.Basic

import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Simple-Spectrum Riemannian Submersion and Principal Quotient Isometry

Stabilizers, horizontal/vertical tangent splitting, Riemannian submersion geometry, and quotient
isometry for `Matrix.symmEigAsc` on `Matrix.simpleSpectrumOpens n`: diagonal sign rigidity over
an arbitrary finite index type and integral domain
(`Matrix.diagonal_comm_orthogonalGroup_of_injective`,
`Matrix.orthogonalGroup_eq_mul_diagonal_signs_of_injective`), general skew-commutator and
self-adjoint commutant submodules (`Matrix.skewCommutatorSubmodule`,
`Matrix.selfAdjointCommutant`, `Matrix.mem_selfAdjointCommutant_iff_exists_conj_diagonal`),
generalized kernel and surjectivity of the Hadamard differential
(`Matrix.ker_symmEigAscFDeriv_of_injective`, `Matrix.surjective_symmEigAscFDeriv`), scoped
continuous proper isometric non-free $O(n)$-action, orthogonal complementarity of
`Matrix.verticalOrbitSubmodule` and `Matrix.commutantSubmodule`, the Riemannian submersion
`Matrix.symmEigAscSimple` onto `Matrix.strictMonoCone n`, `Matrix.simpleSpectrumQuotientHomeomorph`,
`Matrix.simpleSpectrumQuotientIsometry`, and
`Matrix.simpleSpectrum_nonfree_splitting_witness_finTwo` (under standard Lean axioms).
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Set TopologicalSpace
open scoped Bundle ContDiff Manifold Matrix RealInnerProductSpace Topology

namespace Matrix

/-! ### Simple-spectrum stabilizers, non-freeness, and horizontal/vertical splitting -/

section SimpleSpectrumSplitting

private lemma orthogonalGroup_conj_eq_of_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {Q : orthogonalGroup ι R} {A B : Matrix ι ι R}
    (h : A = (Q : Matrix ι ι R) * B * (Q : Matrix ι ι R)ᵀ) :
    (Q : Matrix ι ι R)ᵀ * A * (Q : Matrix ι ι R) = B := by
  rw [h]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Matrix ι ι R)ᵀ,
    (mem_orthogonalGroup_iff' ι R).mp Q.2, Matrix.one_mul, Matrix.mul_one]

private lemma orthogonalGroup_eq_conj_of_conj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {Q : orthogonalGroup ι R} {A B : Matrix ι ι R}
    (h : (Q : Matrix ι ι R)ᵀ * A * (Q : Matrix ι ι R) = B) :
    A = (Q : Matrix ι ι R) * B * (Q : Matrix ι ι R)ᵀ := by
  rw [← h]; conv_lhs => rw [← Matrix.one_mul A, ← Matrix.mul_one (1 * A),
    ← (mem_orthogonalGroup_iff ι R).mp Q.2]
  simp only [Matrix.mul_assoc]

private lemma orthogonalGroup_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (Q : orthogonalGroup ι R) (A B : Matrix ι ι R) :
    ((Q : Matrix ι ι R)ᵀ * A * (Q : Matrix ι ι R)) *
        ((Q : Matrix ι ι R)ᵀ * B * (Q : Matrix ι ι R)) =
      (Q : Matrix ι ι R)ᵀ * (A * B) * (Q : Matrix ι ι R) := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Q : Matrix ι ι R),
    (mem_orthogonalGroup_iff ι R).mp Q.2, Matrix.one_mul]

/-- An orthogonal matrix over an integral domain commuting with a diagonal matrix having pairwise
distinct diagonal entries is itself diagonal with entries in `{1, -1}`. -/
theorem diagonal_comm_orthogonalGroup_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [IsDomain R] {d : ι → R} (hd : Function.Injective d)
    {U : orthogonalGroup ι R}
    (hU : (U : Matrix ι ι R) * diagonal d = diagonal d * (U : Matrix ι ι R)) :
    (U : Matrix ι ι R) = diagonal (fun i ↦ (U : Matrix ι ι R) i i) ∧
    ∀ i : ι, (U : Matrix ι ι R) i i = 1 ∨ (U : Matrix ι ι R) i i = -1 := by
  have hdiag : (U : Matrix ι ι R) = diagonal (fun i ↦ (U : Matrix ι ι R) i i) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hent := congrArg (fun M : Matrix ι ι R ↦ M i j) hU
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
      have hmul : (d i - d j) * (U : Matrix ι ι R) i j = 0 := by
        rw [sub_mul, ← hent, mul_comm (d j), sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hd.ne hij))
  refine ⟨hdiag, fun i ↦ ?_⟩
  have hU1 : ((U : Matrix ι ι R) * (U : Matrix ι ι R)ᵀ) i i = 1 := by
    rw [(mem_orthogonalGroup_iff ι R).mp U.2, Matrix.one_apply_eq]
  rw [hdiag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq] at hU1
  exact sq_eq_one_iff.mp (by simpa [sq] using hU1)

/-- Any two orthogonal diagonalizers `Q₁` and `Q₂` of a matrix `X` over an integral domain with
injective diagonal spectrum `d` differ on the right by a diagonal sign matrix `diagonal ε` with
`ε i ∈ {1, -1}`. -/
theorem orthogonalGroup_eq_mul_diagonal_signs_of_injective
    {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R]
    {X : Matrix ι ι R} {d : ι → R} (hd : Function.Injective d)
    {Q₁ Q₂ : orthogonalGroup ι R}
    (hQ₁ : X = (Q₁ : Matrix ι ι R) * diagonal d * (Q₁ : Matrix ι ι R)ᵀ)
    (hQ₂ : X = (Q₂ : Matrix ι ι R) * diagonal d * (Q₂ : Matrix ι ι R)ᵀ) :
    ∃ ε : ι → R, (∀ i : ι, ε i = 1 ∨ ε i = -1) ∧
      (Q₂ : Matrix ι ι R) = (Q₁ : Matrix ι ι R) * diagonal ε := by
  let U := Q₁⁻¹ * Q₂
  have hQ₁_r : (Q₁ : Matrix ι ι R) * (Q₁ : Matrix ι ι R)ᵀ = 1 :=
    (mem_orthogonalGroup_iff ι R).mp Q₁.2
  have hU_coe : (U : Matrix ι ι R) = (Q₁ : Matrix ι ι R)ᵀ * (Q₂ : Matrix ι ι R) := by
    open scoped Matrix.SpectralQuotient in rw [Submonoid.coe_mul, coe_orthogonalGroup_inv]
  have hD : diagonal d = (U : Matrix ι ι R) * diagonal d * (U : Matrix ι ι R)ᵀ := by
    conv_lhs => rw [← orthogonalGroup_conj_eq_of_eq_conj hQ₁, hQ₂]
    rw [hU_coe, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  have hcomm : (U : Matrix ι ι R) * diagonal d = diagonal d * (U : Matrix ι ι R) := by
    have hUr : (U : Matrix ι ι R)ᵀ * (U : Matrix ι ι R) = 1 :=
      (mem_orthogonalGroup_iff' ι R).mp U.2
    conv_rhs => rw [hD]; rw [Matrix.mul_assoc, Matrix.mul_assoc, hUr, Matrix.mul_one]
  obtain ⟨hU_diag, hU_signs⟩ := diagonal_comm_orthogonalGroup_of_injective hd hcomm
  refine ⟨fun i ↦ (U : Matrix ι ι R) i i, hU_signs, ?_⟩
  rw [← hU_diag, hU_coe, ← Matrix.mul_assoc, hQ₁_r, Matrix.one_mul]

/-- On the simple-spectrum locus, any two ascending orthogonal diagonalizers `Q₁` and `Q₂` differ
on the right by a diagonal sign matrix `diagonal ε` with `ε i ∈ {1, -1}`. -/
theorem orthogonalGroup_eq_mul_diagonal_signs_of_simpleSpectrum {n : ℕ}
    {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX : X ∈ simpleSpectrumOpens n) {Q₁ Q₂ : orthogonalGroup (Fin n) ℝ}
    (hQ₁ : (X : Matrix (Fin n) (Fin n) ℝ) =
      (Q₁ : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
        (Q₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hQ₂ : (X : Matrix (Fin n) (Fin n) ℝ) =
      (Q₂ : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
        (Q₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    ∃ ε : Fin n → ℝ, (∀ i : Fin n, ε i = 1 ∨ ε i = -1) ∧
      (Q₂ : Matrix (Fin n) (Fin n) ℝ) = (Q₁ : Matrix (Fin n) (Fin n) ℝ) * diagonal ε :=
  orthogonalGroup_eq_mul_diagonal_signs_of_injective
    (mem_simpleSpectrumOpens_iff.mp hX).injective hQ₁ hQ₂

section SimpleSpectrumAction

open scoped Matrix.SpectralQuotient

/-- Left orthogonal conjugation action restricted to `simpleSpectrumOpens n`, scoped in
`Matrix.SpectralQuotient`. -/
@[instance_reducible]
def instMulActionOrthogonalGroupSimpleSpectrum (n : ℕ) :
    MulAction (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n) where
  smul Q X := ⟨Q • X.1, by
    rw [mem_simpleSpectrumOpens_iff, symmEigAsc_smul]; exact mem_simpleSpectrumOpens_iff.mp X.2⟩
  one_smul X := Subtype.ext (one_smul _ X.1)
  mul_smul Q₁ Q₂ X := Subtype.ext (mul_smul Q₁ Q₂ X.1)

scoped[Matrix.SpectralQuotient]
attribute [instance] Matrix.instMulActionOrthogonalGroupSimpleSpectrum

/-- Underlying symmetric matrix of `Q • X` on `simpleSpectrumOpens n`. -/
theorem coe_orthogonalGroup_smul_simpleSpectrum {n : ℕ} (Q : orthogonalGroup (Fin n) ℝ)
    (X : simpleSpectrumOpens n) :
    ((Q • X : simpleSpectrumOpens n) : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) =
      Q • (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) := by rfl

scoped[Matrix.SpectralQuotient]
attribute [simp, grind =] Matrix.coe_orthogonalGroup_smul_simpleSpectrum

/-- Joint continuity of the $O(n)$-action on `simpleSpectrumOpens n`, scoped in
`Matrix.SpectralQuotient`. -/
theorem instContinuousSMulOrthogonalGroupSimpleSpectrum (n : ℕ) :
    ContinuousSMul (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n) where
  continuous_smul :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

scoped[Matrix.SpectralQuotient]
attribute [instance] Matrix.instContinuousSMulOrthogonalGroupSimpleSpectrum

/-- The $O(n)$-conjugation action on `simpleSpectrumOpens n` is proper, scoped in
`Matrix.SpectralQuotient`. -/
theorem instProperSMulOrthogonalGroupSimpleSpectrum (n : ℕ) :
    ProperSMul (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n) :=
  TauCeti.properSMul_of_compactSpace (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n)

scoped[Matrix.SpectralQuotient]
attribute [instance] Matrix.instProperSMulOrthogonalGroupSimpleSpectrum

/-- The action shear map `(Q, X) ↦ (Q • X, X)` on `O(n) × simpleSpectrumOpens n` is a proper
map. -/
theorem isProperMap_smul_pair_simpleSpectrum (n : ℕ) :
    IsProperMap (fun p : orthogonalGroup (Fin n) ℝ × simpleSpectrumOpens n ↦
      (p.1 • p.2, p.2)) :=
  ProperSMul.isProperMap_smul_pair

/-- The $O(n)$-action on `simpleSpectrumOpens n` is isometric for the restricted Frobenius
metric, scoped in `Matrix.SpectralQuotient`. -/
theorem instIsIsometricSMulOrthogonalGroupSimpleSpectrum (n : ℕ) :
    IsIsometricSMul (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n) where
  isometry_smul Q := Isometry.of_dist_eq fun X Y ↦ by
    rw [Subtype.dist_eq (x := Q • X), Subtype.dist_eq (x := X),
      coe_orthogonalGroup_smul_simpleSpectrum, coe_orthogonalGroup_smul_simpleSpectrum, dist_smul]

scoped[Matrix.SpectralQuotient]
attribute [instance] Matrix.instIsIsometricSMulOrthogonalGroupSimpleSpectrum

private lemma neg_one_ne_one_orthogonalGroup {n : ℕ} (hn : 0 < n) :
    (-1 : orthogonalGroup (Fin n) ℝ) ≠ 1 := fun h ↦ by
  have h00 := congrArg (fun Q : orthogonalGroup (Fin n) ℝ ↦
    (Q : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩) h
  change ((-1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩) =
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩) at h00
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00; norm_num at h00

/-- For every `n ≥ 1`, the action of `orthogonalGroup (Fin n) ℝ` on `simpleSpectrumOpens n` is
not free (every point is fixed by `-1 ≠ 1`). -/
theorem not_isCancelSMul_orthogonalGroup_simpleSpectrum {n : ℕ} (hn : 0 < n) :
    ¬ IsCancelSMul (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n) := by
  intro hcancel
  have hd : StrictMono (fun i : Fin n ↦ (i : ℝ)) := fun _ _ ↦ Nat.cast_lt.mpr
  let X₀ : simpleSpectrumOpens n := ⟨selfAdjoint.diagonal (fun i : Fin n ↦ (i : ℝ)), by
    rw [mem_simpleSpectrumOpens_iff, symmEigAsc_selfAdjoint_diagonal_of_monotone hd.monotone]
    exact hd⟩
  exact neg_one_ne_one_orthogonalGroup hn
    (IsCancelSMul.right_cancel (-1) 1 X₀ (Subtype.ext (by simp)))

end SimpleSpectrumAction

/-- The submodule `{[A, X] | Aᵀ = -A}` of skew-symmetric commutators with a self-adjoint matrix
`X` over a commutative ring with trivial star. -/
def skewCommutatorSubmodule {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (X : selfAdjoint.submodule R (Matrix ι ι R)) :
    Submodule R (selfAdjoint.submodule R (Matrix ι ι R)) where
  carrier := {U | ∃ A : Matrix ι ι R, Aᵀ = -A ∧
    (U : Matrix ι ι R) = A * (X : Matrix ι ι R) - (X : Matrix ι ι R) * A}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro U V ⟨A, hA, hAU⟩ ⟨B, hB, hBV⟩
    exact ⟨A + B, by rw [Matrix.transpose_add, hA, hB, neg_add],
      by simp [Matrix.add_mul, Matrix.mul_add, hAU, hBV]; abel⟩
  smul_mem' := by
    rintro c U ⟨A, hA, hAU⟩
    exact ⟨c • A, by simp [Matrix.transpose_smul, hA], by simp [hAU, smul_sub]⟩

/-- Definitional carrier of `Matrix.skewCommutatorSubmodule`. -/
theorem skewCommutatorSubmodule_def {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (X : selfAdjoint.submodule R (Matrix ι ι R)) :
    (skewCommutatorSubmodule X : Set (selfAdjoint.submodule R (Matrix ι ι R))) =
      {U : selfAdjoint.submodule R (Matrix ι ι R) |
        ∃ A : Matrix ι ι R, Aᵀ = -A ∧
          (U : Matrix ι ι R) = A * (X : Matrix ι ι R) - (X : Matrix ι ι R) * A} := by rfl

/-- Membership characterization for `Matrix.skewCommutatorSubmodule`. -/
@[simp, grind =]
theorem mem_skewCommutatorSubmodule_iff {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    {X U : selfAdjoint.submodule R (Matrix ι ι R)} :
    U ∈ skewCommutatorSubmodule X ↔
      ∃ A : Matrix ι ι R, Aᵀ = -A ∧
        (U : Matrix ι ι R) = A * (X : Matrix ι ι R) - (X : Matrix ι ι R) * A := Iff.rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The vertical tangent space `{[A, X] | Aᵀ = -A}` to the $O(n)$-orbit at `X`. -/
def verticalOrbitSubmodule (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
  skewCommutatorSubmodule X

/-- Definitional carrier of `Matrix.verticalOrbitSubmodule`. -/
theorem verticalOrbitSubmodule_def (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (verticalOrbitSubmodule n X :
        Set (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) =
      {U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        ∃ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = -A ∧ (U : Matrix (Fin n) (Fin n) ℝ) =
          A * (X : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ) * A} := by rfl

/-- Membership characterization for `Matrix.verticalOrbitSubmodule`. -/
@[simp, grind =]
theorem mem_verticalOrbitSubmodule_iff {n : ℕ}
    {X U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} :
    U ∈ verticalOrbitSubmodule n X ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = -A ∧ (U : Matrix (Fin n) (Fin n) ℝ) =
        A * (X : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ) * A := Iff.rfl

/-- The self-adjoint commutant `{U | X * U = U * X}` at a self-adjoint matrix `X` over a
commutative ring with trivial star. -/
def selfAdjointCommutant {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (X : selfAdjoint.submodule R (Matrix ι ι R)) :
    Submodule R (selfAdjoint.submodule R (Matrix ι ι R)) where
  carrier := {U | (X : Matrix ι ι R) * (U : Matrix ι ι R) =
    (U : Matrix ι ι R) * (X : Matrix ι ι R)}
  zero_mem' := by simp
  add_mem' := by
    intro U V hU hV; change X.1 * (U.1 + V.1) = (U.1 + V.1) * X.1
    rw [Matrix.mul_add, Matrix.add_mul, hU, hV]
  smul_mem' := by
    intro c U hU; change X.1 * (c • U.1) = (c • U.1) * X.1
    rw [Matrix.mul_smul, Matrix.smul_mul, hU]

/-- Definitional carrier of `Matrix.selfAdjointCommutant`. -/
theorem selfAdjointCommutant_def {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (X : selfAdjoint.submodule R (Matrix ι ι R)) :
    (selfAdjointCommutant X : Set (selfAdjoint.submodule R (Matrix ι ι R))) =
      {U : selfAdjoint.submodule R (Matrix ι ι R) |
        (X : Matrix ι ι R) * (U : Matrix ι ι R) =
          (U : Matrix ι ι R) * (X : Matrix ι ι R)} := by rfl

/-- Membership characterization for `Matrix.selfAdjointCommutant`. -/
@[simp, grind =]
theorem mem_selfAdjointCommutant_iff {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    {X U : selfAdjoint.submodule R (Matrix ι ι R)} :
    U ∈ selfAdjointCommutant X ↔
      (X : Matrix ι ι R) * (U : Matrix ι ι R) =
        (U : Matrix ι ι R) * (X : Matrix ι ι R) := Iff.rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The symmetric commutant `{U | X * U = U * X}` at a real symmetric matrix `X`. -/
def commutantSubmodule (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
  selfAdjointCommutant X

/-- Definitional carrier of `Matrix.commutantSubmodule`. -/
theorem commutantSubmodule_def (n : ℕ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (commutantSubmodule n X :
        Set (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) =
      {U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        (X : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) =
          (U : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ)} := by rfl

/-- Membership characterization for `Matrix.commutantSubmodule`. -/
@[simp, grind =]
theorem mem_commutantSubmodule_iff {n : ℕ}
    {X U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} :
    U ∈ commutantSubmodule n X ↔
      (X : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) =
        (U : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) := Iff.rfl

/-- For every symmetric matrix `X`, the orthogonal complement of `verticalOrbitSubmodule n X` is
precisely the commutant `commutantSubmodule n X`. -/
theorem orthogonal_verticalOrbitSubmodule {n : ℕ}
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    (verticalOrbitSubmodule n X)ᗮ = commutantSubmodule n X := by
  ext U; rw [Submodule.mem_orthogonal, mem_commutantSubmodule_iff]
  have htr_id : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ((U : Matrix (Fin n) (Fin n) ℝ) *
        (A * (X : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ) * A)).trace =
      (((X : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) -
        (U : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ)) * A).trace := fun A ↦ by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm ((U : Matrix (Fin n) (Fin n) ℝ) * A) (X : Matrix (Fin n) (Fin n) ℝ),
      ← Matrix.mul_assoc, ← Matrix.trace_sub, ← Matrix.sub_mul]
  constructor
  · intro hU
    let S : Matrix (Fin n) (Fin n) ℝ := (X : Matrix (Fin n) (Fin n) ℝ) *
      (U : Matrix (Fin n) (Fin n) ℝ) - (U : Matrix (Fin n) (Fin n) ℝ) *
      (X : Matrix (Fin n) (Fin n) ℝ)
    have hST : Sᵀ = -S := by
      dsimp only [S]; rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        selfAdjoint.transpose_coe, selfAdjoint.transpose_coe, neg_sub]
    let V : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
      ⟨S * (X : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ) * S,
        Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
            selfAdjoint.transpose_coe, hST, Matrix.neg_mul, Matrix.mul_neg]; abel⟩
    have hVU : (S * S).trace = 0 := by
      have h := hU V (mem_verticalOrbitSubmodule_iff.mpr ⟨S, hST, rfl⟩)
      rw [selfAdjoint.inner_eq_trace_mul] at h; exact (htr_id S).symm.trans h
    have hSS : (S * S).trace = - ∑ i : Fin n, ∑ j : Fin n, S i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.transpose_apply S i j, congrFun (congrFun hST i) j, Matrix.neg_apply]; ring
    rw [hSS, neg_eq_zero] at hVU
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (S i j))).mp hVU
    exact sub_eq_zero.mp (Matrix.ext fun i j ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (S i j))).mp
        (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)))
  · intro hcomm V hV; obtain ⟨A, -, hVA⟩ := mem_verticalOrbitSubmodule_iff.mp hV
    rw [selfAdjoint.inner_eq_trace_mul, hVA, htr_id A, hcomm, sub_self, Matrix.zero_mul,
      Matrix.trace_zero]

/-- At a self-adjoint matrix `X` over an integral domain with trivial star orthogonally
diagonalized with injective diagonal spectrum `d`, `selfAdjointCommutant X` consists precisely
of `Q * diagonal h * Qᵀ` (`h : ι → R`). -/
theorem mem_selfAdjointCommutant_iff_exists_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [IsDomain R] [StarRing R] [TrivialStar R]
    {X : selfAdjoint.submodule R (Matrix ι ι R)} {d : ι → R} (hd : Function.Injective d)
    {Q : orthogonalGroup ι R}
    (hQ : (X : Matrix ι ι R) = (Q : Matrix ι ι R) * diagonal d * (Q : Matrix ι ι R)ᵀ)
    (U : selfAdjoint.submodule R (Matrix ι ι R)) :
    U ∈ selfAdjointCommutant X ↔ ∃ h : ι → R, (U : Matrix ι ι R) =
      (Q : Matrix ι ι R) * diagonal h * (Q : Matrix ι ι R)ᵀ := by
  rw [mem_selfAdjointCommutant_iff]; constructor
  · intro hcomm
    let B : Matrix ι ι R := (Q : Matrix ι ι R)ᵀ * (U : Matrix ι ι R) * (Q : Matrix ι ι R)
    have hB_comm : diagonal d * B = B * diagonal d := by
      rw [← orthogonalGroup_conj_eq_of_eq_conj hQ, orthogonalGroup_conj_mul,
        orthogonalGroup_conj_mul, hcomm]
    have hB_diag : B = diagonal (fun i ↦ B i i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij]
        have hent := congrArg (fun M : Matrix ι ι R ↦ M i j) hB_comm
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
        have hmul : (d i - d j) * B i j = 0 := by
          rw [sub_mul, hent, mul_comm (d j), sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hd.ne hij))
    exact ⟨fun i ↦ B i i, orthogonalGroup_eq_conj_of_conj_eq hB_diag⟩
  · rintro ⟨h, hU⟩
    have hconj : (Q : Matrix ι ι R)ᵀ *
        ((X : Matrix ι ι R) * (U : Matrix ι ι R)) * (Q : Matrix ι ι R) =
        (Q : Matrix ι ι R)ᵀ *
        ((U : Matrix ι ι R) * (X : Matrix ι ι R)) * (Q : Matrix ι ι R) := by
      rw [← orthogonalGroup_conj_mul, ← orthogonalGroup_conj_mul,
        orthogonalGroup_conj_eq_of_eq_conj hQ, orthogonalGroup_conj_eq_of_eq_conj hU,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    exact (orthogonalGroup_eq_conj_of_conj_eq hconj).trans
      (orthogonalGroup_eq_conj_of_conj_eq rfl).symm

/-- At a simple-spectrum matrix `X` diagonalized by `Q`, `commutantSubmodule n X` consists
precisely of `Q * diagonal h * Qᵀ` (`h : Fin n → ℝ`). -/
theorem mem_commutantSubmodule_iff_exists_conj_diagonal {n : ℕ}
    {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX : X ∈ simpleSpectrumOpens n) {Q : orthogonalGroup (Fin n) ℝ}
    (hQ : (X : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    U ∈ commutantSubmodule n X ↔ ∃ h : Fin n → ℝ, (U : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal h * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
  mem_selfAdjointCommutant_iff_exists_conj_diagonal
    (mem_simpleSpectrumOpens_iff.mp hX).injective hQ U

/-- At a real symmetric matrix `X` orthogonally diagonalized with injective diagonal spectrum `d`,
`LinearMap.ker (symmEigAscFDeriv Q).toLinearMap` equals `skewCommutatorSubmodule X`. -/
theorem ker_symmEigAscFDeriv_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)} {d : ι → ℝ} (hd : Function.Injective d)
    (Q : orthogonalGroup ι ℝ)
    (hQ : (X : Matrix ι ι ℝ) = (Q : Matrix ι ι ℝ) * diagonal d * (Q : Matrix ι ι ℝ)ᵀ) :
    LinearMap.ker (symmEigAscFDeriv Q).toLinearMap = skewCommutatorSubmodule X := by
  ext U; rw [LinearMap.mem_ker, mem_skewCommutatorSubmodule_iff]
  change symmEigAscFDeriv Q U = 0 ↔ _; constructor
  · intro hker
    let B : Matrix ι ι ℝ := (Q : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) * (Q : Matrix ι ι ℝ)
    have hB_diag : ∀ i : ι, B i i = 0 := fun i ↦ by
      simpa [symmEigAscFDeriv_apply, B] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hker
    have hUT : (U : Matrix ι ι ℝ)ᵀ = (U : Matrix ι ι ℝ) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      exact U.2
    have hB_symm : Bᵀ = B := by
      dsimp only [B]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hUT, Matrix.mul_assoc]
    let C : Matrix ι ι ℝ := Matrix.of fun i j ↦ if i = j then 0 else B i j / (d j - d i)
    have hCT : Cᵀ = -C := by
      ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply]; simp only [C, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        rw [← Matrix.transpose_apply B i j, congrFun (congrFun hB_symm i) j,
          show d i - d j = -(d j - d i) by ring, div_neg]
    have hCB : C * diagonal d - diagonal d * C = B := by
      ext i j; simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, C,
        Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp [hB_diag i]
      · simp only [hij, ↓reduceIte]
        have hne : d j - d i ≠ 0 := sub_ne_zero.mpr (hd.ne (Ne.symm hij))
        field_simp
    let A := (Q : Matrix ι ι ℝ) * C * (Q : Matrix ι ι ℝ)ᵀ
    refine ⟨A, by dsimp only [A]; rw [Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hCT, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc], ?_⟩
    have hAX : (Q : Matrix ι ι ℝ)ᵀ * (A * (X : Matrix ι ι ℝ) - (X : Matrix ι ι ℝ) * A) *
        (Q : Matrix ι ι ℝ) = B := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← orthogonalGroup_conj_mul Q A X.1,
        ← orthogonalGroup_conj_mul Q X.1 A,
        orthogonalGroup_conj_eq_of_eq_conj (rfl : A = _),
        orthogonalGroup_conj_eq_of_eq_conj hQ, hCB]
    exact (orthogonalGroup_eq_conj_of_conj_eq rfl).trans
      (orthogonalGroup_eq_conj_of_conj_eq hAX).symm
  · rintro ⟨A, -, hUA⟩; ext i; rw [symmEigAscFDeriv_apply, hUA, PiLp.zero_apply]
    have hQ_conj : (Q : Matrix ι ι ℝ)ᵀ * (A * (X : Matrix ι ι ℝ) - (X : Matrix ι ι ℝ) * A) *
        (Q : Matrix ι ι ℝ) =
        ((Q : Matrix ι ι ℝ)ᵀ * A * (Q : Matrix ι ι ℝ)) * diagonal d -
          diagonal d * ((Q : Matrix ι ι ℝ)ᵀ * A * (Q : Matrix ι ι ℝ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← orthogonalGroup_conj_mul Q A X.1,
        ← orthogonalGroup_conj_mul Q X.1 A, orthogonalGroup_conj_eq_of_eq_conj hQ]
    rw [hQ_conj]; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- On `simpleSpectrumOpens n`, `LinearMap.ker (symmEigAscFDeriv Q).toLinearMap` equals the
vertical orbit tangent space `verticalOrbitSubmodule n X`. -/
theorem ker_symmEigAscFDeriv {n : ℕ}
    {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX : X ∈ simpleSpectrumOpens n) (Q : orthogonalGroup (Fin n) ℝ)
    (hQ : (X : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    LinearMap.ker (symmEigAscFDeriv Q).toLinearMap = verticalOrbitSubmodule n X :=
  ker_symmEigAscFDeriv_of_injective (mem_simpleSpectrumOpens_iff.mp hX).injective Q hQ

/-- The orthogonal complement of `LinearMap.ker (symmEigAscFDeriv Q).toLinearMap` is
`commutantSubmodule n X`. -/
theorem orthogonal_ker_symmEigAscFDeriv {n : ℕ}
    {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX : X ∈ simpleSpectrumOpens n) (Q : orthogonalGroup (Fin n) ℝ)
    (hQ : (X : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    (LinearMap.ker (symmEigAscFDeriv Q).toLinearMap)ᗮ = commutantSubmodule n X := by
  rw [ker_symmEigAscFDeriv hX Q hQ, orthogonal_verticalOrbitSubmodule]

/-- `symmEigAscFDeriv Q` is surjective for every orthogonal matrix `Q ∈ O(ι)`. -/
theorem surjective_symmEigAscFDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : orthogonalGroup ι ℝ) :
    Function.Surjective (symmEigAscFDeriv Q) := by
  open scoped Matrix.SpectralQuotient in
  intro v; refine ⟨Q • selfAdjoint.diagonal v, ?_⟩; ext i
  rw [symmEigAscFDeriv_apply, selfAdjoint.coe_orthogonalGroup_smul, selfAdjoint.coe_diagonal,
    orthogonalGroup_conj_eq_of_eq_conj rfl, Matrix.diagonal_apply_eq]

/-- On `commutantSubmodule n X`, `symmEigAscFDeriv Q` preserves Frobenius inner products. -/
theorem inner_symmEigAscFDeriv_of_mem_commutantSubmodule {n : ℕ}
    {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX : X ∈ simpleSpectrumOpens n) {Q : orthogonalGroup (Fin n) ℝ}
    (hQ : (X : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    {U V : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hU : U ∈ commutantSubmodule n X) (hV : V ∈ commutantSubmodule n X) :
    ⟪symmEigAscFDeriv Q U, symmEigAscFDeriv Q V⟫ = ⟪U, V⟫ := by
  open scoped Matrix.SpectralQuotient in
  obtain ⟨hU_d, hU_eq⟩ := (mem_commutantSubmodule_iff_exists_conj_diagonal hX hQ U).mp hU
  obtain ⟨hV_d, hV_eq⟩ := (mem_commutantSubmodule_iff_exists_conj_diagonal hX hQ V).mp hV
  have hf_diag (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (h : Fin n → ℝ)
      (hW : (W : Matrix (Fin n) (Fin n) ℝ) =
        (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal h * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
      symmEigAscFDeriv Q W = WithLp.toLp 2 h := by
    ext i; rw [symmEigAscFDeriv_apply, orthogonalGroup_conj_eq_of_eq_conj hW, diagonal_apply_eq]
  have hsmul (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (h : Fin n → ℝ)
      (hW : (W : Matrix (Fin n) (Fin n) ℝ) =
        (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal h * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
      W = Q • selfAdjoint.diagonal h := by
    ext i j; rw [selfAdjoint.coe_orthogonalGroup_smul, selfAdjoint.coe_diagonal, hW]
  rw [hf_diag U hU_d hU_eq, hf_diag V hV_d hV_eq, hsmul U hU_d hU_eq, hsmul V hV_d hV_eq,
    selfAdjoint.inner_orthogonalGroup_smul, selfAdjoint.inner_eq_trace_mul,
    selfAdjoint.coe_diagonal, selfAdjoint.coe_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, EuclideanSpace.inner_toLp_toLp, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [star_trivial, mul_comm]

/-- On `commutantSubmodule n X`, `symmEigAscFDeriv Q` preserves Frobenius norms. -/
theorem norm_symmEigAscFDeriv_of_mem_commutantSubmodule {n : ℕ}
    {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX : X ∈ simpleSpectrumOpens n) {Q : orthogonalGroup (Fin n) ℝ}
    (hQ : (X : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    {U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hU : U ∈ commutantSubmodule n X) :
    ‖symmEigAscFDeriv Q U‖ = ‖U‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    inner_symmEigAscFDeriv_of_mem_commutantSubmodule hX hQ hU hU]

end SimpleSpectrumSplitting

/-! ### Riemannian submersion and principal quotient homeomorphism -/

section RiemannianSubmersion

/-- Restriction of `symmEigAsc n` to `simpleSpectrumOpens n`, landing in `strictMonoCone n`. -/
def symmEigAscSimple (n : ℕ) : simpleSpectrumOpens n → strictMonoCone n :=
  fun X ↦ ⟨symmEigAsc n X.1, mem_strictMonoCone_iff.mpr (mem_simpleSpectrumOpens_iff.mp X.2)⟩

/-- Definitional expansion of `Matrix.symmEigAscSimple`. -/
theorem symmEigAscSimple_def (n : ℕ) :
    symmEigAscSimple n = fun X ↦ ⟨symmEigAsc n X.1,
      mem_strictMonoCone_iff.mpr (mem_simpleSpectrumOpens_iff.mp X.2)⟩ := by rfl

/-- Underlying vector in `EuclideanSpace ℝ (Fin n)` of `Matrix.symmEigAscSimple`. -/
@[simp, grind =]
theorem coe_symmEigAscSimple {n : ℕ} (X : simpleSpectrumOpens n) :
    ((symmEigAscSimple n X : strictMonoCone n) : EuclideanSpace ℝ (Fin n)) =
      symmEigAsc n X.1 := by rfl

private theorem subtypeVal_comp_symmEigAscSimple (n : ℕ) :
    (Subtype.val : strictMonoCone n → EuclideanSpace ℝ (Fin n)) ∘ symmEigAscSimple n =
      symmEigAsc n ∘ (Subtype.val : simpleSpectrumOpens n →
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- `symmEigAscSimple n : simpleSpectrumOpens n → strictMonoCone n` is `C^∞` in manifold
charts. -/
theorem contMDiff_symmEigAscSimple (n : ℕ) :
    ContMDiff 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (symmEigAscSimple n) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (strictMonoCone n) (symmEigAscSimple n),
    subtypeVal_comp_symmEigAscSimple]
  exact (contMDiffOn_iff_contDiffOn.mpr contDiffOn_symmEigAsc).comp_contMDiff
    contMDiff_subtype_val fun X ↦ X.2

/-- Exact manifold differential of `symmEigAscSimple n` under the canonical open-submanifold and
normed-space tangent identifications. -/
theorem mfderiv_symmEigAscSimple_apply {n : ℕ} (X : simpleSpectrumOpens n)
    (Q : orthogonalGroup (Fin n) ℝ)
    (hQ : (X.1 : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X.1) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (v : TangentSpace 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) X) :
    NormedSpace.fromTangentSpace (symmEigAscSimple n X : EuclideanSpace ℝ (Fin n))
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (symmEigAscSimple n X)
        (mfderiv 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (symmEigAscSimple n) X v)) =
      symmEigAscFDeriv Q
        (NormedSpace.fromTangentSpace X.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv
            (I := 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) X v)) := by
  have happ := congrArg (NormedSpace.fromTangentSpace (symmEigAsc n X.1))
    (TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply (U := simpleSpectrumOpens n)
      (V := strictMonoCone n) (A := symmEigAsc n)
      (subtypeVal_comp_symmEigAscSimple n) v)
  rw [mfderiv_eq_fderiv] at happ
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply] at happ
  rwa [fderiv_symmEigAsc X.2 Q hQ] at happ

private def openVectorTangentEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens E} (x : U) : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
    (NormedSpace.fromTangentSpace (x : E))

private lemma mfderiv_symmEigAscSimple_equiv {n : ℕ} (X : simpleSpectrumOpens n)
    (Q : orthogonalGroup (Fin n) ℝ)
    (hQ : (X.1 : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X.1) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (v : TangentSpace 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) X) :
    openVectorTangentEquiv (symmEigAscSimple n X)
        (mfderiv 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (symmEigAscSimple n) X v) =
      symmEigAscFDeriv Q (openVectorTangentEquiv X v) := mfderiv_symmEigAscSimple_apply X Q hQ v

/-- `symmEigAscSimple n` is a smooth submersion from `simpleSpectrumOpens n` onto
`strictMonoCone n`. -/
theorem isSubmersion_symmEigAscSimple (n : ℕ) :
    Manifold.IsSubmersion 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (symmEigAscSimple n) := by
  refine (TauCeti.submersion_iff_split_mfderiv (contMDiff_symmEigAscSimple n)
    (by simp)).mpr fun X ↦ ?_
  rw [TauCeti.isDiffSubmersionAt_iff_isRegularPoint, TauCeti.isRegularPoint_iff]
  obtain ⟨Q, hQ⟩ := exists_orthogonalGroup_eq_conj_diagonal_symmEigAsc X.1; intro w
  obtain ⟨u₀, hu₀⟩ :=
    surjective_symmEigAscFDeriv Q (openVectorTangentEquiv (symmEigAscSimple n X) w)
  refine ⟨(openVectorTangentEquiv X).symm u₀,
    (openVectorTangentEquiv (symmEigAscSimple n X)).injective ?_⟩
  rw [mfderiv_symmEigAscSimple_equiv X Q hQ, (openVectorTangentEquiv X).apply_symm_apply, hu₀]

section RiemannianStructure

open scoped TauCeti

private lemma inner_tangentSpace_open_vectorSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Opens E) (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ v w = inner ℝ (openVectorTangentEquiv x v) (openVectorTangentEquiv x w) := by
  have hn (z : TangentSpace 𝓘(ℝ, E) x) : ‖z‖ = ‖openVectorTangentEquiv x z‖ := by
    rw [TauCeti.Manifold.norm_tangentSpace_open, norm_tangentSpace_vectorSpace]; rfl
  have h2 := norm_add_sq_real (openVectorTangentEquiv x v) (openVectorTangentEquiv x w)
  rw [← map_add, ← hn (v + w), ← hn v, ← hn w] at h2; linarith [norm_add_sq_real v w]

/-- `symmEigAscSimple n : simpleSpectrumOpens n → strictMonoCone n` is a Riemannian submersion
with respect to the restricted Frobenius and Euclidean metrics. -/
theorem isRiemannianSubmersion_symmEigAscSimple (n : ℕ) :
    TauCeti.IsRiemannianSubmersion
      𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (symmEigAscSimple n) := by
  refine ⟨isSubmersion_symmEigAscSimple n, fun X v hv ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := exists_orthogonalGroup_eq_conj_diagonal_symmEigAsc X.1
  have hv₀ : openVectorTangentEquiv X v ∈ (LinearMap.ker (symmEigAscFDeriv Q).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u₀ hu₀
    have hu_ker : (openVectorTangentEquiv X).symm u₀ ∈
        (mfderiv 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (symmEigAscSimple n) X).ker := by
      rw [LinearMap.mem_ker]; apply (openVectorTangentEquiv (symmEigAscSimple n X)).injective
      rw [map_zero]
      change openVectorTangentEquiv (symmEigAscSimple n X)
          (mfderiv 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
            𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (symmEigAscSimple n) X
            ((openVectorTangentEquiv X).symm u₀)) = 0
      rw [mfderiv_symmEigAscSimple_equiv X Q hQ, (openVectorTangentEquiv X).apply_symm_apply]
      exact LinearMap.mem_ker.mp hu₀
    have h0 := hv ((openVectorTangentEquiv X).symm u₀) hu_ker
    rwa [inner_tangentSpace_open_vectorSpace (simpleSpectrumOpens n) X,
      (openVectorTangentEquiv X).apply_symm_apply] at h0
  rw [orthogonal_ker_symmEigAscFDeriv X.2 Q hQ] at hv₀
  have hnorm_v : ‖v‖ = ‖openVectorTangentEquiv X v‖ := by
    rw [TauCeti.Manifold.norm_tangentSpace_open, norm_tangentSpace_vectorSpace]; rfl
  have hnorm_df : ‖mfderiv 𝓘(ℝ, selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (symmEigAscSimple n) X v‖ =
      ‖symmEigAscFDeriv Q (openVectorTangentEquiv X v)‖ := by
    rw [TauCeti.Manifold.norm_tangentSpace_open, norm_tangentSpace_vectorSpace]
    exact congrArg norm (mfderiv_symmEigAscSimple_equiv X Q hQ v)
  rw [hnorm_df, hnorm_v]; exact norm_symmEigAscFDeriv_of_mem_commutantSubmodule X.2 hQ hv₀

/-- The strictly monotone cone `strictMonoCone n`, equipped with its restricted Euclidean metric,
is a Riemannian manifold (`IsRiemannianManifold`). -/
theorem strictMonoCone_isRiemannianManifold (n : ℕ) :
    IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (strictMonoCone n) :=
  TopologicalSpace.Opens.isRiemannianManifold_of_convex (strictMonoCone n)
    (convex_strictMonoCone n)

end RiemannianStructure

section SimpleQuotient

open scoped Matrix.SpectralQuotient

private lemma symmEigAscSimple_smul_eq {n : ℕ} (X : simpleSpectrumOpens n)
    (Q : orthogonalGroup (Fin n) ℝ) : symmEigAscSimple n (Q • X) = symmEigAscSimple n X := by
  ext i; rw [coe_symmEigAscSimple, coe_symmEigAscSimple,
    coe_orthogonalGroup_smul_simpleSpectrum, symmEigAsc_smul]

/-- **Principal quotient homeomorphism**: `simpleSpectrumOpens n / O(n)` is homeomorphic to
`strictMonoCone n`. -/
def simpleSpectrumQuotientHomeomorph (n : ℕ) :
    MulAction.orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n) ≃ₜ
      strictMonoCone n where
  toFun q := Quotient.liftOn q (symmEigAscSimple n) fun _ _ h ↦ by
    obtain ⟨Q, hQ⟩ := h; exact hQ ▸ symmEigAscSimple_smul_eq _ Q
  invFun μ := Quotient.mk _ ⟨selfAdjoint.diagonal μ.1, by
    rw [mem_simpleSpectrumOpens_iff,
      symmEigAsc_selfAdjoint_diagonal_of_monotone (mem_strictMonoCone_iff.mp μ.2).monotone]
    exact mem_strictMonoCone_iff.mp μ.2⟩
  left_inv q := Quotient.inductionOn q fun X ↦ Quotient.sound <| by
    obtain ⟨Q, hQ⟩ := (mem_orbit_orthogonalGroup_iff_symmEigAsc_eq).mpr
      (symmEigAsc_selfAdjoint_diagonal_of_monotone (mem_simpleSpectrumOpens_iff.mp X.2).monotone)
    exact ⟨Q, Subtype.ext hQ⟩
  right_inv μ := by
    ext i; change symmEigAsc n (selfAdjoint.diagonal μ.1) i = μ.1 i
    rw [symmEigAsc_selfAdjoint_diagonal_of_monotone (mem_strictMonoCone_iff.mp μ.2).monotone]
  continuous_toFun :=
    (contMDiff_symmEigAscSimple n).continuous.quotient_liftOn' fun _ _ h ↦ by
      obtain ⟨Q, hQ⟩ := h; exact hQ ▸ symmEigAscSimple_smul_eq _ Q
  continuous_invFun := by
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _)
    refine (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_).congr fun μ ↦
      (selfAdjoint.coe_diagonal (μ.1 : Fin n → ℝ)).symm
    by_cases hij : i = j
    · subst hij; exact ((continuous_apply i).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp continuous_subtype_val)).congr
        fun μ ↦ (Matrix.diagonal_apply_eq (μ.1 : Fin n → ℝ) i).symm
    · exact continuous_const.congr fun μ ↦ (Matrix.diagonal_apply_ne (μ.1 : Fin n → ℝ) hij).symm

/-- Evaluating `Matrix.simpleSpectrumQuotientHomeomorph` on an orbit class returns
`symmEigAscSimple n X`. -/
@[simp, grind =]
theorem simpleSpectrumQuotientHomeomorph_mk {n : ℕ} (X : simpleSpectrumOpens n) :
    simpleSpectrumQuotientHomeomorph n
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) X) =
      symmEigAscSimple n X := by rfl

/-- Evaluating `(Matrix.simpleSpectrumQuotientHomeomorph n).symm` at `μ` returns the orbit class
of `selfAdjoint.diagonal μ.1`. -/
@[simp, grind =]
theorem simpleSpectrumQuotientHomeomorph_symm_apply {n : ℕ} (μ : strictMonoCone n) :
    (simpleSpectrumQuotientHomeomorph n).symm μ =
      Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) ⟨selfAdjoint.diagonal μ.1, by
        rw [mem_simpleSpectrumOpens_iff, symmEigAsc_selfAdjoint_diagonal_of_monotone
          (mem_strictMonoCone_iff.mp μ.2).monotone]
        exact mem_strictMonoCone_iff.mp μ.2⟩ := by rfl

/-- Orbital distance on `simpleSpectrumOpens n / O(n)` agrees with the Euclidean distance on
`strictMonoCone n`. -/
theorem orbitDist_simpleSpectrumOpens_eq_dist {n : ℕ} (X Y : simpleSpectrumOpens n) :
    PaperLib.MulAction.orbitDist (orthogonalGroup (Fin n) ℝ)
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) X)
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) Y) =
      dist (symmEigAscSimple n X) (symmEigAscSimple n Y) := by
  have heq : (fun Q : orthogonalGroup (Fin n) ℝ ↦ dist (Q • X) Y) =
      fun Q : orthogonalGroup (Fin n) ℝ ↦ dist (Q • X.1) Y.1 := by
    ext Q; rw [Subtype.dist_eq, coe_orthogonalGroup_smul_simpleSpectrum]
  rw [PaperLib.MulAction.orbitDist_mk, heq, ← PaperLib.MulAction.orbitDist_mk,
    orbitDist_orthogonalGroup_eq_dist_symmEigAsc, Subtype.dist_eq, coe_symmEigAscSimple,
    coe_symmEigAscSimple]

/-- Scoped orbital metric structure on `simpleSpectrumOpens n / O(n)`, scoped in
`Matrix.SpectralQuotient`. -/
@[expose, instance_reducible]
def instMetricSpaceOrbitRelQuotientSimpleSpectrum (n : ℕ) :
    MetricSpace
      (MulAction.orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n)) :=
  PaperLib.MulAction.orbitRelQuotientMetricSpace
    (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n)

scoped[Matrix.SpectralQuotient]
attribute [instance] Matrix.instMetricSpaceOrbitRelQuotientSimpleSpectrum

/-- **Principal quotient isometry**: `simpleSpectrumOpens n / O(n)` is isometric to
`strictMonoCone n`. -/
def simpleSpectrumQuotientIsometry (n : ℕ) :
    MulAction.orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (simpleSpectrumOpens n) ≃ᵢ
      strictMonoCone n where
  toEquiv := (simpleSpectrumQuotientHomeomorph n).toEquiv
  isometry_toFun := isometry_iff_dist_eq.mpr fun q₁ q₂ ↦ by
    refine Quotient.inductionOn₂ q₁ q₂ fun X Y ↦ ?_
    change dist (simpleSpectrumQuotientHomeomorph n (Quotient.mk _ X))
      (simpleSpectrumQuotientHomeomorph n (Quotient.mk _ Y)) =
      PaperLib.MulAction.orbitDist (orthogonalGroup (Fin n) ℝ) (Quotient.mk _ X) (Quotient.mk _ Y)
    rw [simpleSpectrumQuotientHomeomorph_mk, simpleSpectrumQuotientHomeomorph_mk,
      orbitDist_simpleSpectrumOpens_eq_dist]

/-- Evaluating `Matrix.simpleSpectrumQuotientIsometry` on an orbit class returns
`symmEigAscSimple n X`. -/
@[simp, grind =]
theorem simpleSpectrumQuotientIsometry_mk {n : ℕ} (X : simpleSpectrumOpens n) :
    simpleSpectrumQuotientIsometry n
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) X) =
      symmEigAscSimple n X := by rfl

/-- Evaluating `(Matrix.simpleSpectrumQuotientIsometry n).symm` at `μ` returns the orbit class of
`selfAdjoint.diagonal μ.1`. -/
@[simp, grind =]
theorem simpleSpectrumQuotientIsometry_symm_apply {n : ℕ} (μ : strictMonoCone n) :
    (simpleSpectrumQuotientIsometry n).symm μ =
      Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) ⟨selfAdjoint.diagonal μ.1, by
        rw [mem_simpleSpectrumOpens_iff, symmEigAsc_selfAdjoint_diagonal_of_monotone
          (mem_strictMonoCone_iff.mp μ.2).monotone]
        exact mem_strictMonoCone_iff.mp μ.2⟩ := by rfl

end SimpleQuotient

end RiemannianSubmersion

/-! ### Nontrivial `Fin 2` witness -/

section Witnesses

open scoped Matrix.SpectralQuotient

private lemma mem_selfAdjoint_finTwo {a b c : ℝ} :
    Matrix.of ![![a, b], ![b, c]] ∈ selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  isHermitian_iff_isSelfAdjoint.1 <| by
    rw [isHermitian_iff_isSymm, IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- `Fin 2` non-freeness and horizontal/vertical splitting witness: `-1 ≠ 1` in `O(2)` fixes
`X₀ = diag(0, 1) ∈ simpleSpectrumOpens 2`, `H = diag(2, 5)` is horizontal (`H ∈ (ker DΛ(X₀))ᗮ`)
with `‖DΛ(X₀) H‖ = ‖H‖`, and `V = ![![0, 1], ![1, 0]]` is nonzero vertical (`DΛ(X₀) V = 0`)
and orthogonal to `H`. -/
theorem simpleSpectrum_nonfree_splitting_witness_finTwo :
    ∃ (X₀ : simpleSpectrumOpens 2)
      (H V : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
      (-1 : orthogonalGroup (Fin 2) ℝ) ≠ 1 ∧ (-1 : orthogonalGroup (Fin 2) ℝ) • X₀ = X₀ ∧
      V ≠ 0 ∧ H ≠ 0 ∧
      V ∈ LinearMap.ker (symmEigAscFDeriv (1 : orthogonalGroup (Fin 2) ℝ)).toLinearMap ∧
      H ∈ (LinearMap.ker (symmEigAscFDeriv (1 : orthogonalGroup (Fin 2) ℝ)).toLinearMap)ᗮ ∧
      ⟪V, H⟫ = 0 ∧ ‖symmEigAscFDeriv (1 : orthogonalGroup (Fin 2) ℝ) H‖ = ‖H‖ := by
  let d₀ : Fin 2 → ℝ := ![0, 1]
  have hd₀ : StrictMono d₀ := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; norm_num [d₀]
  let X₀_sub := selfAdjoint.diagonal d₀
  have hX₀_eig : symmEigAsc 2 X₀_sub = WithLp.toLp 2 d₀ :=
    symmEigAsc_selfAdjoint_diagonal_of_monotone hd₀.monotone
  have hX₀_mem : X₀_sub ∈ simpleSpectrumOpens 2 := by
    rw [mem_simpleSpectrumOpens_iff, hX₀_eig]; exact hd₀
  let X₀ : simpleSpectrumOpens 2 := ⟨X₀_sub, hX₀_mem⟩
  have hX₀_fac : (X₀_sub : Matrix (Fin 2) (Fin 2) ℝ) =
      ((1 : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        diagonal (symmEigAsc 2 X₀_sub) *
        ((1 : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [hX₀_eig]; simp [X₀_sub]
  let H := selfAdjoint.diagonal ![2, 5]
  let V : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨Matrix.of ![![0, 1], ![1, 0]], mem_selfAdjoint_finTwo⟩
  have hV_ne : V ≠ 0 := fun h ↦ by
    simpa [V] using congrFun (congrFun (congrArg Subtype.val h) 0) 1
  have hH_ne : H ≠ 0 := fun h ↦ by
    simpa [H] using congrFun (congrFun (congrArg Subtype.val h) 0) 0
  have hV_ker :
      V ∈ LinearMap.ker (symmEigAscFDeriv (1 : orthogonalGroup (Fin 2) ℝ)).toLinearMap :=
    LinearMap.mem_ker.mpr <| by ext i; fin_cases i <;> simp [symmEigAscFDeriv_apply, V]
  have hH_comm : H ∈ commutantSubmodule 2 X₀_sub := by
    rw [mem_commutantSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [H, X₀_sub, d₀]
  have hH_orth : H ∈ (LinearMap.ker
      (symmEigAscFDeriv (1 : orthogonalGroup (Fin 2) ℝ)).toLinearMap)ᗮ :=
    (orthogonal_ker_symmEigAscFDeriv hX₀_mem 1 hX₀_fac).symm ▸ hH_comm
  refine ⟨X₀, H, V, neg_one_ne_one_orthogonalGroup (by decide), Subtype.ext (by simp [X₀]),
    hV_ne, hH_ne, hV_ker, hH_orth, (Submodule.mem_orthogonal _ _).mp hH_orth V hV_ker,
    norm_symmEigAscFDeriv_of_mem_commutantSubmodule hX₀_mem hX₀_fac hH_comm⟩

end Witnesses

end Matrix
