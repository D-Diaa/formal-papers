/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.AscendingEigenvalues
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Spectral Quotient Metric, Hoffman–Wielandt Attainment, and Quotient Isometry

This module develops the isometric orthogonal-conjugation geometry of `Matrix.symmEigAsc` on
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` together with general finite-index and
unitary/orthogonal spectral results: compactness of `Matrix.orthogonalGroup ι ℝ`, the left
orthogonal conjugation action (scoped in `Matrix.SpectralQuotient`) on symmetric matrices over any
commutative ring with trivial star, continuity and Frobenius isometry over `ℝ`, cospectral orbits on
arbitrary finite index types, explicit and existential Hoffman–Wielandt attainment, simultaneous
unitary diagonalization of commuting Hermitian matrices over `[RCLike 𝕜]` and simultaneous
orthogonal diagonalization of commuting real symmetric matrices on any finite index type,
completeness and metric properness of the $O(n)$-orbit quotient, the global isometry
`Matrix.symmEigAscQuotientIsometry` onto `Matrix.monotoneCone n`, and an explicit `Fin 2`
attainment witness. All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.isClosed_orthogonalGroup`, `Matrix.isCompact_orthogonalGroup`,
  `Matrix.instCompactSpaceOrthogonalGroup`, `Matrix.coe_orthogonalGroup_inv`.
* `selfAdjoint.instMulActionOrthogonalGroup`, `selfAdjoint.coe_orthogonalGroup_smul`,
  `selfAdjoint.smul_eq_conjOrthogonal_inv`, `selfAdjoint.inv_smul_eq_conjOrthogonal`,
  `selfAdjoint.instContinuousSMulOrthogonalGroup`, `selfAdjoint.inner_orthogonalGroup_smul`,
  `selfAdjoint.norm_orthogonalGroup_smul`, `selfAdjoint.instIsIsometricSMulOrthogonalGroup`.
* `Matrix.symmEigAsc_smul`, `Matrix.neg_one_smul_selfAdjoint`.
* `Matrix.mem_orbit_orthogonalGroup_iff_symmEigAsc_eq`,
  `Matrix.mem_orbit_orthogonalGroup_iff_charpoly_eq`, `Matrix.isCompact_orbit_orthogonalGroup`,
  `Matrix.isClosed_orbit_orthogonalGroup`,
  `Matrix.dist_smul_eq_dist_symmEigAsc_of_eq_conj_diagonal`,
  `Matrix.exists_orthogonalGroup_smul_dist_eq_dist_symmEigAsc`,
  `Matrix.orbitDist_orthogonalGroup_eq_dist_symmEigAsc`,
  `Matrix.IsHermitian.exists_unitaryGroup_simultaneous_diagonal_of_commute`,
  `Matrix.exists_orthogonalGroup_simultaneous_diagonal_of_commute`,
  `Matrix.dist_smul_eq_dist_symmEigAsc_of_simultaneous_diagonal`.
* `Matrix.instMetricSpaceOrbitRelQuotientSelfAdjoint`, `Matrix.symmEigAscQuotientIsometry`,
  `Matrix.symmEigAscQuotientIsometry_def`, `Matrix.symmEigAscQuotientIsometry_mk`,
  `Matrix.symmEigAscQuotientIsometry_symm_apply`,
  `Matrix.completeSpace_orbitRelQuotient_selfAdjoint`,
  `Matrix.properSpace_orbitRelQuotient_selfAdjoint`, `Matrix.orbitDist_attainment_witness_finTwo`.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped Matrix RealInnerProductSpace Topology

/-! ### Compactness of `orthogonalGroup` -/

namespace Matrix

namespace SpectralQuotient
end SpectralQuotient

section CompactOrthogonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real orthogonal group `orthogonalGroup ι ℝ` is closed in `Matrix ι ι ℝ`. -/
theorem isClosed_orthogonalGroup : IsClosed (orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) := by
  simpa only [orthogonalGroup] using (isClosed_unitary (R := Matrix ι ι ℝ))

/-- The real orthogonal group `orthogonalGroup ι ℝ` is compact in `Matrix ι ι ℝ`. -/
theorem isCompact_orthogonalGroup : IsCompact (orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) :=
  ((isCompact_closedBall (0 : ℝ) 1).matrix).of_isClosed_subset isClosed_orthogonalGroup
    fun _ hQ _ _ ↦ mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hQ _ _)

/-- The real orthogonal group `orthogonalGroup ι ℝ` is a compact topological space, scoped in
`Matrix.SpectralQuotient`. -/
theorem instCompactSpaceOrthogonalGroup : CompactSpace (orthogonalGroup ι ℝ) :=
  isCompact_iff_compactSpace.mp isCompact_orthogonalGroup

scoped[Matrix.SpectralQuotient] attribute [instance] Matrix.instCompactSpaceOrthogonalGroup

/-- The coercion of the inverse `Q⁻¹` in `orthogonalGroup ι R` is the transpose `Qᵀ`. -/
theorem coe_orthogonalGroup_inv {R : Type*} [CommRing R] (Q : orthogonalGroup ι R) :
    ((Q⁻¹ : orthogonalGroup ι R) : Matrix ι ι R) = (Q : Matrix ι ι R)ᵀ := by
  rfl

scoped[Matrix.SpectralQuotient] attribute [simp, grind =] Matrix.coe_orthogonalGroup_inv

end CompactOrthogonal

end Matrix

/-! ### Isometric conjugation action on symmetric matrices -/

namespace selfAdjoint

section OrthogonalAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left orthogonal conjugation action `(Q, X) ↦ Q * X * Qᵀ` on symmetric matrices over a
commutative ring with trivial star, scoped in `Matrix.SpectralQuotient`. -/
@[instance_reducible]
def instMulActionOrthogonalGroup {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] :
    MulAction (Matrix.orthogonalGroup ι R) (selfAdjoint.submodule R (Matrix ι ι R)) where
  smul Q X :=
    ⟨(Q : Matrix ι ι R) * (X : Matrix ι ι R) * (Q : Matrix ι ι R)ᵀ,
      Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
        have hX : (X : Matrix ι ι R)ᵀ = (X : Matrix ι ι R) := by
          have hH : (X : Matrix ι ι R).IsHermitian :=
            Matrix.isHermitian_iff_isSelfAdjoint.2 X.2
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX,
          Matrix.mul_assoc]⟩
  one_smul X := by ext i j; simp [HSMul.hSMul, SMul.smul]
  mul_smul Q₁ Q₂ X := by
    ext i j
    change ((Q₁.1 * Q₂.1) * X.1 * (Q₁.1 * Q₂.1)ᵀ) i j =
      (Q₁.1 * (Q₂.1 * X.1 * Q₂.1ᵀ) * Q₁.1ᵀ) i j
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

scoped[Matrix.SpectralQuotient] attribute [instance] selfAdjoint.instMulActionOrthogonalGroup

section OrthogonalActionLemmas

open scoped Matrix.SpectralQuotient

/-- Underlying matrix of the left orthogonal conjugation action `Q • X`. -/
theorem coe_orthogonalGroup_smul {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (Q : Matrix.orthogonalGroup ι R) (X : selfAdjoint.submodule R (Matrix ι ι R)) :
    ((Q • X : selfAdjoint.submodule R (Matrix ι ι R)) : Matrix ι ι R) =
      (Q : Matrix ι ι R) * (X : Matrix ι ι R) * (Q : Matrix ι ι R)ᵀ := by rfl

scoped[Matrix.SpectralQuotient]
attribute [simp, grind =] selfAdjoint.coe_orthogonalGroup_smul

/-- Relating the left conjugation action `Q • X` to `selfAdjoint.conjOrthogonal`. -/
theorem smul_eq_conjOrthogonal_inv {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Q • X = conjOrthogonal Q⁻¹ X := by
  ext i j
  rw [coe_orthogonalGroup_smul, coe_conjOrthogonal, Matrix.coe_orthogonalGroup_inv,
    Matrix.transpose_transpose]

/-- Relating the inverse conjugation action `Q⁻¹ • X` to `selfAdjoint.conjOrthogonal Q X`. -/
theorem inv_smul_eq_conjOrthogonal {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Q⁻¹ • X = conjOrthogonal Q X := by
  ext i j
  rw [coe_orthogonalGroup_smul, coe_conjOrthogonal, Matrix.coe_orthogonalGroup_inv,
    Matrix.transpose_transpose]

/-- Joint continuity of the orthogonal conjugation action on real symmetric matrices, scoped in
`Matrix.SpectralQuotient`. -/
theorem instContinuousSMulOrthogonalGroup :
    ContinuousSMul (Matrix.orthogonalGroup ι ℝ) (selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) where
  continuous_smul := Continuous.subtype_mk
    (((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).matrix_mul
      ((continuous_subtype_val.comp continuous_fst).matrix_transpose)) _

scoped[Matrix.SpectralQuotient]
attribute [instance] selfAdjoint.instContinuousSMulOrthogonalGroup

end OrthogonalActionLemmas

end OrthogonalAction

section IsometryAction

open scoped Matrix.SpectralQuotient

variable {n : ℕ}

/-- Orthogonal conjugation preserves the Frobenius inner product on `selfAdjoint.submodule`. -/
theorem inner_orthogonalGroup_smul (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ⟪Q • X, Q • Y⟫ = ⟪X, Y⟫ := by
  have hQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
  rw [inner_eq_trace_mul, inner_eq_trace_mul, coe_orthogonalGroup_smul, coe_orthogonalGroup_smul]
  have hmul :
      ((Q : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
        ((Q : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * ((Y : Matrix (Fin n) (Fin n) ℝ) *
        (X : Matrix (Fin n) (Fin n) ℝ)) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ, hQ, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, hQ, Matrix.one_mul]

/-- Orthogonal conjugation preserves the Frobenius norm on `selfAdjoint.submodule`. -/
theorem norm_orthogonalGroup_smul (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ‖Q • X‖ = ‖X‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_orthogonalGroup_smul]

scoped[Matrix.SpectralQuotient]
attribute [simp, grind =] selfAdjoint.norm_orthogonalGroup_smul

private lemma orthogonalGroup_smul_sub (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Q • (X - Y) = Q • X - Q • Y := by
  ext i j; simp [coe_orthogonalGroup_smul, Matrix.mul_sub, Matrix.sub_mul]

/-- Orthogonal conjugation acts by Frobenius isometries on real symmetric matrices, scoped in
`Matrix.SpectralQuotient`. -/
theorem instIsIsometricSMulOrthogonalGroup :
    IsIsometricSMul (Matrix.orthogonalGroup (Fin n) ℝ)
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) where
  isometry_smul Q := Isometry.of_dist_eq fun X Y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← orthogonalGroup_smul_sub, norm_orthogonalGroup_smul]

scoped[Matrix.SpectralQuotient]
attribute [instance] selfAdjoint.instIsIsometricSMulOrthogonalGroup

end IsometryAction

end selfAdjoint

namespace Matrix

section SymmEigAscAction

open scoped Matrix.SpectralQuotient

/-- Orthogonal conjugation preserves the ascending eigenvalue tuple `symmEigAsc`. -/
theorem symmEigAsc_smul {n : ℕ} (Q : orthogonalGroup (Fin n) ℝ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    symmEigAsc n (Q • X) = symmEigAsc n X := by
  rw [selfAdjoint.smul_eq_conjOrthogonal_inv, symmEigAsc_conjOrthogonal]

scoped[Matrix.SpectralQuotient] attribute [simp, grind =] Matrix.symmEigAsc_smul

/-- `-1 ∈ O(ι)` acts trivially by conjugation on every real symmetric matrix. -/
theorem neg_one_smul_selfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) :
    (-1 : orthogonalGroup ι ℝ) • X = X := by
  ext i j; rw [selfAdjoint.coe_orthogonalGroup_smul]
  have hneg : ((-1 : orthogonalGroup ι ℝ) : Matrix ι ι ℝ) = -1 := rfl
  simp [hneg]

scoped[Matrix.SpectralQuotient] attribute [simp, grind =] Matrix.neg_one_smul_selfAdjoint

end SymmEigAscAction

/-! ### Cospectral orbits, quotient distance, and Hoffman–Wielandt attainment -/

section SpectralQuotientOrbits

open scoped Matrix.SpectralQuotient

private lemma norm_selfAdjoint_diagonal {n : ℕ} (d : Fin n → ℝ) :
    ‖selfAdjoint.diagonal d‖ = ‖WithLp.toLp 2 d‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, selfAdjoint.inner_eq_trace_mul,
    selfAdjoint.coe_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    EuclideanSpace.inner_toLp_toLp, dotProduct]
  simp

private lemma eq_orthogonalGroup_smul_diagonal_of_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)}
    {Q : orthogonalGroup ι ℝ} {d : ι → ℝ}
    (hQ : (X : Matrix ι ι ℝ) =
      (Q : Matrix ι ι ℝ) * diagonal d * (Q : Matrix ι ι ℝ)ᵀ) :
    X = Q • selfAdjoint.diagonal d := by
  ext i j; rw [selfAdjoint.coe_orthogonalGroup_smul, selfAdjoint.coe_diagonal, hQ]

private lemma selfAdjoint_diagonal_sub {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) :
    selfAdjoint.diagonal a - selfAdjoint.diagonal b = selfAdjoint.diagonal (a - b) := by
  ext i j
  change (selfAdjoint.diagonal a : Matrix ι ι ℝ) i j -
      (selfAdjoint.diagonal b : Matrix ι ι ℝ) i j =
    (selfAdjoint.diagonal (a - b) : Matrix ι ι ℝ) i j
  rw [selfAdjoint.coe_diagonal, selfAdjoint.coe_diagonal, selfAdjoint.coe_diagonal]
  by_cases hij : i = j <;> simp [hij]

private lemma orthogonalGroup_conj_eq_of_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : orthogonalGroup ι ℝ} {A B : Matrix ι ι ℝ}
    (h : A = (Q : Matrix ι ι ℝ) * B * (Q : Matrix ι ι ℝ)ᵀ) :
    (Q : Matrix ι ι ℝ)ᵀ * A * (Q : Matrix ι ι ℝ) = B := by
  have hQl : (Q : Matrix ι ι ℝ)ᵀ * (Q : Matrix ι ι ℝ) = 1 :=
    (mem_orthogonalGroup_iff' ι ℝ).mp Q.2
  rw [h]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Matrix ι ι ℝ)ᵀ (Q : Matrix ι ι ℝ),
    hQl, Matrix.one_mul, Matrix.mul_one]

private lemma orthogonalGroup_eq_conj_of_conj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : orthogonalGroup ι ℝ} {A B : Matrix ι ι ℝ}
    (h : (Q : Matrix ι ι ℝ)ᵀ * A * (Q : Matrix ι ι ℝ) = B) :
    A = (Q : Matrix ι ι ℝ) * B * (Q : Matrix ι ι ℝ)ᵀ := by
  have hQr : (Q : Matrix ι ι ℝ) * (Q : Matrix ι ι ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff ι ℝ).mp Q.2
  rw [← h]; conv_lhs => rw [← Matrix.one_mul A, ← Matrix.mul_one (1 * A), ← hQr]
  simp only [Matrix.mul_assoc]

private lemma orthogonalGroup_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : orthogonalGroup ι ℝ) (A B : Matrix ι ι ℝ) :
    ((Q : Matrix ι ι ℝ)ᵀ * A * (Q : Matrix ι ι ℝ)) *
        ((Q : Matrix ι ι ℝ)ᵀ * B * (Q : Matrix ι ι ℝ)) =
      (Q : Matrix ι ι ℝ)ᵀ * (A * B) * (Q : Matrix ι ι ℝ) := by
  have hQr : (Q : Matrix ι ι ℝ) * (Q : Matrix ι ι ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff ι ℝ).mp Q.2
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Matrix ι ι ℝ) (Q : Matrix ι ι ℝ)ᵀ,
    hQr, Matrix.one_mul]

private lemma unitaryGroup_conj_eq_of_eq_conj {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing 𝕜] [StarRing 𝕜] {U : unitaryGroup ι 𝕜} {A B : Matrix ι ι 𝕜}
    (h : A = (U : Matrix ι ι 𝕜) * B * (U : Matrix ι ι 𝕜)ᴴ) :
    (U : Matrix ι ι 𝕜)ᴴ * A * (U : Matrix ι ι 𝕜) = B := by
  have hUl : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
  rw [h]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix ι ι 𝕜)ᴴ (U : Matrix ι ι 𝕜),
    hUl, Matrix.one_mul, Matrix.mul_one]

private lemma unitaryGroup_eq_conj_of_conj_eq {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing 𝕜] [StarRing 𝕜] {U : unitaryGroup ι 𝕜} {A B : Matrix ι ι 𝕜}
    (h : (U : Matrix ι ι 𝕜)ᴴ * A * (U : Matrix ι ι 𝕜) = B) :
    A = (U : Matrix ι ι 𝕜) * B * (U : Matrix ι ι 𝕜)ᴴ := by
  have hUr : (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  rw [← h]; conv_lhs => rw [← Matrix.one_mul A, ← Matrix.mul_one (1 * A), ← hUr]
  simp only [Matrix.mul_assoc]

private lemma unitaryGroup_conj_mul {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing 𝕜] [StarRing 𝕜] (U : unitaryGroup ι 𝕜) (A B : Matrix ι ι 𝕜) :
    ((U : Matrix ι ι 𝕜)ᴴ * A * (U : Matrix ι ι 𝕜)) *
        ((U : Matrix ι ι 𝕜)ᴴ * B * (U : Matrix ι ι 𝕜)) =
      (U : Matrix ι ι 𝕜)ᴴ * (A * B) * (U : Matrix ι ι 𝕜) := by
  have hUr : (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix ι ι 𝕜) (U : Matrix ι ι 𝕜)ᴴ, hUr, Matrix.one_mul]

private lemma permMatrix_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : Equiv.Perm.permMatrix ℝ σ ∈ orthogonalGroup ι ℝ := by
  rw [mem_orthogonalGroup_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

private lemma permMatrix_mul_diagonal_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (d : ι → ℝ) :
    Equiv.Perm.permMatrix ℝ σ * diagonal d * (Equiv.Perm.permMatrix ℝ σ)ᵀ = diagonal (d ∘ σ) := by
  ext i j
  have hcol :
      (Equiv.Perm.permMatrix ℝ σ * diagonal d * (Equiv.Perm.permMatrix ℝ σ)ᵀ) *ᵥ Pi.single j 1 =
        diagonal (d ∘ σ) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_permMatrix,
      Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
    ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]
  simpa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec_diagonal,
    Matrix.diagonal_apply, Pi.single_apply, eq_comm] using congr_fun hcol i

/-- Two real symmetric matrices lie in the same $O(n)$-orbit iff they have the same ascending
eigenvalues. -/
theorem mem_orbit_orthogonalGroup_iff_symmEigAsc_eq {n : ℕ}
    {X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} :
    Y ∈ MulAction.orbit (orthogonalGroup (Fin n) ℝ) X ↔ symmEigAsc n Y = symmEigAsc n X := by
  constructor
  · rintro ⟨Q, rfl⟩; exact symmEigAsc_smul Q X
  · intro hXY
    obtain ⟨QX, hQX⟩ := exists_orthogonalGroup_eq_conj_diagonal_symmEigAsc X
    obtain ⟨QY, hQY⟩ := exists_orthogonalGroup_eq_conj_diagonal_symmEigAsc Y
    refine ⟨QY * QX⁻¹, ?_⟩
    have hX := eq_orthogonalGroup_smul_diagonal_of_eq_conj hQX
    have hY := eq_orthogonalGroup_smul_diagonal_of_eq_conj hQY
    dsimp only; conv_lhs => rw [hX]
    conv_rhs => rw [hY, hXY]
    rw [mul_smul, inv_smul_smul]

/-- Two real symmetric matrices lie in the same $O(\iota)$-orbit iff they have the same
characteristic polynomial. -/
theorem mem_orbit_orthogonalGroup_iff_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)} :
    Y ∈ MulAction.orbit (orthogonalGroup ι ℝ) X ↔
      (Y : Matrix ι ι ℝ).charpoly = (X : Matrix ι ι ℝ).charpoly := by
  constructor
  · rintro ⟨Q, rfl⟩
    rw [selfAdjoint.coe_orthogonalGroup_smul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      (mem_orthogonalGroup_iff' ι ℝ).mp Q.2, Matrix.one_mul]
  · intro hcp
    have hX : (X : Matrix ι ι ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.2 X.2
    have hY : (Y : Matrix ι ι ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.2 Y.2
    have hinc : hX.eigenvaluesInc = hY.eigenvaluesInc :=
      (hX.eigenvaluesInc_eq_iff_charpoly_eq hY).mpr hcp.symm
    have hmap : Finset.univ.val.map hX.eigenvalues = Finset.univ.val.map hY.eigenvalues := by
      rw [← hX.map_eigenvaluesInc_eq_map_eigenvalues, ← hY.map_eigenvaluesInc_eq_map_eigenvalues,
        hinc]
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let fX : Fin (Fintype.card ι) → ℝ := hX.eigenvalues ∘ e.symm
    let fY : Fin (Fintype.card ι) → ℝ := hY.eigenvalues ∘ e.symm
    let τX : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort fX
    let τY : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort fY
    have hmap_equiv : ∀ (g : Fin (Fintype.card ι) ≃ ι) (f : ι → ℝ),
        Finset.univ.val.map (f ∘ g) = Finset.univ.val.map f := fun g f ↦ by
      rw [← Multiset.map_map]
      change (Finset.map g.toEmbedding Finset.univ).val.map f = _
      rw [Finset.map_univ_equiv]
    have hperm : (List.ofFn (fX ∘ τX)).Perm (List.ofFn (fY ∘ τY)) := by
      rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map]
      exact (hmap_equiv (τX.trans e.symm) hX.eigenvalues).trans
        (hmap.trans (hmap_equiv (τY.trans e.symm) hY.eigenvalues).symm)
    have hsorted : fX ∘ τX = fY ∘ τY :=
      List.ofFn_inj.mp (hperm.eq_of_sortedLE
        (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort fX))
        (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort fY)))
    let σ : Equiv.Perm ι := e.trans (τY.symm.trans (τX.trans e.symm))
    have hσ : hX.eigenvalues ∘ σ = hY.eigenvalues := by
      ext i
      have hi := congr_fun hsorted (τY.symm (e i))
      simpa [σ, fX, fY] using hi
    let QX : orthogonalGroup ι ℝ := ⟨hX.eigenvectorUnitary, by
      rw [mem_orthogonalGroup_iff]
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2⟩
    let QY : orthogonalGroup ι ℝ := ⟨hY.eigenvectorUnitary, by
      rw [mem_orthogonalGroup_iff]
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        mem_unitaryGroup_iff.mp hY.eigenvectorUnitary.2⟩
    let P : orthogonalGroup ι ℝ := ⟨Equiv.Perm.permMatrix ℝ σ, permMatrix_mem_orthogonalGroup σ⟩
    have hX_eq : X = QX • selfAdjoint.diagonal hX.eigenvalues := by
      refine eq_orthogonalGroup_smul_diagonal_of_eq_conj ?_
      have hs := hX.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at hs
      simpa [QX, Function.comp_def] using hs
    have hY_eq : Y = QY • selfAdjoint.diagonal hY.eigenvalues := by
      refine eq_orthogonalGroup_smul_diagonal_of_eq_conj ?_
      have hs := hY.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at hs
      simpa [QY, Function.comp_def] using hs
    have hP_eq : selfAdjoint.diagonal hY.eigenvalues = P • selfAdjoint.diagonal hX.eigenvalues := by
      refine eq_orthogonalGroup_smul_diagonal_of_eq_conj ?_
      rw [selfAdjoint.coe_diagonal, ← hσ]
      exact (permMatrix_mul_diagonal_mul_transpose σ hX.eigenvalues).symm
    refine ⟨QY * P * QX⁻¹, ?_⟩
    dsimp only
    rw [hX_eq, mul_smul, mul_smul, inv_smul_smul, ← hP_eq, ← hY_eq]

/-- Every $O(\iota)$-orbit of a real symmetric matrix is compact. -/
theorem isCompact_orbit_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) :
    IsCompact (MulAction.orbit (orthogonalGroup ι ℝ) X) :=
  PaperLib.MulAction.isCompact_orbit X

/-- Every $O(\iota)$-orbit of a real symmetric matrix is closed. -/
theorem isClosed_orbit_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) :
    IsClosed (MulAction.orbit (orthogonalGroup ι ℝ) X) :=
  PaperLib.MulAction.isClosed_orbit_of_t2Space X

/-- **Explicit Hoffman–Wielandt attainment**: if `Q_X` and `Q_Y` diagonalize `X` and `Y` in
ascending order, then `R = Q_X * Q_Y⁻¹` realizes
`dist (R • Y) X = dist (symmEigAsc n X) (symmEigAsc n Y)`. -/
theorem dist_smul_eq_dist_symmEigAsc_of_eq_conj_diagonal {n : ℕ}
    {X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {QX QY : orthogonalGroup (Fin n) ℝ}
    (hQX : (X : Matrix (Fin n) (Fin n) ℝ) =
      (QX : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X) *
        (QX : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hQY : (Y : Matrix (Fin n) (Fin n) ℝ) =
      (QY : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n Y) *
        (QY : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    dist ((QX * QY⁻¹) • Y) X = dist (symmEigAsc n X) (symmEigAsc n Y) := by
  have hX := eq_orthogonalGroup_smul_diagonal_of_eq_conj hQX
  have hY := eq_orthogonalGroup_smul_diagonal_of_eq_conj hQY
  have hRY : (QX * QY⁻¹) • Y = QX • selfAdjoint.diagonal (symmEigAsc n Y) := by
    conv_lhs => rw [hY, mul_smul, inv_smul_smul]
  conv_lhs =>
    rw [hRY, hX, dist_smul, dist_eq_norm, selfAdjoint_diagonal_sub, norm_selfAdjoint_diagonal]
  rw [dist_comm, dist_eq_norm]; rfl

/-- **Hoffman–Wielandt attainment**: for all symmetric matrices `X` and `Y`, there exists an
orthogonal matrix `R ∈ O(n)` attaining
`dist (R • Y) X = dist (symmEigAsc n X) (symmEigAsc n Y)`. -/
theorem exists_orthogonalGroup_smul_dist_eq_dist_symmEigAsc {n : ℕ}
    (X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ∃ R : orthogonalGroup (Fin n) ℝ,
      dist (R • Y) X = dist (symmEigAsc n X) (symmEigAsc n Y) := by
  obtain ⟨QX, hQX⟩ := exists_orthogonalGroup_eq_conj_diagonal_symmEigAsc X
  obtain ⟨QY, hQY⟩ := exists_orthogonalGroup_eq_conj_diagonal_symmEigAsc Y
  exact ⟨QX * QY⁻¹, dist_smul_eq_dist_symmEigAsc_of_eq_conj_diagonal hQX hQY⟩

/-- **Quotient distance identity**: the orbital metric between $O(n)$-orbits of symmetric matrices
equals the Euclidean distance between their ascending eigenvalue tuples. -/
theorem orbitDist_orthogonalGroup_eq_dist_symmEigAsc {n : ℕ}
    (X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    PaperLib.MulAction.orbitDist (orthogonalGroup (Fin n) ℝ)
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) X)
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) Y) =
      dist (symmEigAsc n X) (symmEigAsc n Y) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨R, hR⟩ := exists_orthogonalGroup_smul_dist_eq_dist_symmEigAsc X Y
    rw [PaperLib.MulAction.orbitDist_comm]
    exact (PaperLib.MulAction.orbitDist_mk_le_dist_smul R Y X).trans_eq hR
  · rw [PaperLib.MulAction.orbitDist_mk]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨Q, rfl⟩
    have hhw := (lipschitzWith_symmEigAsc n).dist_le_mul (Q • X) Y
    simpa only [NNReal.coe_one, one_mul, symmEigAsc_smul] using hhw

private lemma sum_eq_sum_subtype_of_ne_zero {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (d : ι → ℝ) (c : ℝ) (f : ι → α) (hf : ∀ k : ι, d k ≠ c → f k = 0) :
    ∑ k : ι, f k = ∑ k : {k : ι // d k = c}, f k.1 := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (fun k ↦ d k = c) Finset.univ)
    fun k _ hk ↦ hf k (by simpa using hk)]
  exact Finset.sum_subtype _ (fun k ↦ by simp) f

/-- **Simultaneous unitary diagonalization**: two commuting Hermitian matrices over `[RCLike 𝕜]`
are simultaneously diagonalizable by a unitary matrix `U ∈ unitaryGroup ι 𝕜` with real
eigenvalues. -/
theorem IsHermitian.exists_unitaryGroup_simultaneous_diagonal_of_commute
    {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : A * B = B * A) :
    ∃ (U : unitaryGroup ι 𝕜) (dA dB : ι → ℝ),
      A = (U : Matrix ι ι 𝕜) * diagonal (RCLike.ofReal ∘ dA) * (U : Matrix ι ι 𝕜)ᴴ ∧
      B = (U : Matrix ι ι 𝕜) * diagonal (RCLike.ofReal ∘ dB) * (U : Matrix ι ι 𝕜)ᴴ := by
  classical
  let U₁ : unitaryGroup ι 𝕜 := hA.eigenvectorUnitary
  let dA : ι → ℝ := hA.eigenvalues
  have hU₁ : A = (U₁ : Matrix ι ι 𝕜) * diagonal (RCLike.ofReal ∘ dA) * (U₁ : Matrix ι ι 𝕜)ᴴ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact hs
  let B' : Matrix ι ι 𝕜 := (U₁ : Matrix ι ι 𝕜)ᴴ * B * (U₁ : Matrix ι ι 𝕜)
  have hdiagA := unitaryGroup_conj_eq_of_eq_conj hU₁
  have hB'_comm : diagonal (RCLike.ofReal ∘ dA) * B' = B' * diagonal (RCLike.ofReal ∘ dA) := by
    rw [← hdiagA, unitaryGroup_conj_mul, unitaryGroup_conj_mul, hcomm]
  have hB'_off : ∀ i j : ι, dA i ≠ dA j → B' i j = 0 := fun i j hij ↦ by
    have hent := congrArg (fun M : Matrix ι ι 𝕜 ↦ M i j) hB'_comm
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at hent
    have hsub : ((dA i : 𝕜) - (dA j : 𝕜)) * B' i j = 0 := by
      rw [sub_mul, hent, mul_comm, sub_self]
    have hne : (dA i : 𝕜) - (dA j : 𝕜) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hij (RCLike.ofReal_injective h))
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hB'_herm : B'.IsHermitian := hB.conj_unitary' U₁
  let block : ∀ c : ℝ, Matrix {k : ι // dA k = c} {k : ι // dA k = c} 𝕜 :=
    fun c ↦ Matrix.of fun a b ↦ B' a.1 b.1
  have hblock_herm : ∀ c : ℝ, (block c).IsHermitian := fun c ↦ by
    ext a b
    simpa [block,
      Matrix.conjTranspose_apply] using congrArg (fun M : Matrix ι ι 𝕜 ↦ M a.1 b.1) hB'_herm
  let V : ∀ c : ℝ, Matrix {k : ι // dA k = c} {k : ι // dA k = c} 𝕜 :=
    fun c ↦ ((hblock_herm c).eigenvectorUnitary :
      Matrix {k : ι // dA k = c} {k : ι // dA k = c} 𝕜)
  have hVl : ∀ c : ℝ, (V c)ᴴ * V c = 1 := fun c ↦ by
    simpa [V, Matrix.star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp (hblock_herm c).eigenvectorUnitary.2
  have hV_spec : ∀ c : ℝ,
      (V c)ᴴ * block c * V c = diagonal (RCLike.ofReal ∘ (hblock_herm c).eigenvalues) := fun c ↦ by
    have hs := (hblock_herm c).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact unitaryGroup_conj_eq_of_eq_conj (U := (hblock_herm c).eigenvectorUnitary) hs
  let W : Matrix ι ι 𝕜 :=
    Matrix.of fun i j ↦ if h : dA i = dA j then V (dA j) ⟨i, h⟩ ⟨j, rfl⟩ else 0
  have hW_ne : ∀ i j : ι, dA i ≠ dA j → W i j = 0 := fun i j h ↦ by simp [W, h]
  have hW_val : ∀ {a b : ι} {c : ℝ} (ha : dA a = c) (hb : dA b = c),
      W a b = V c ⟨a, ha⟩ ⟨b, hb⟩ := fun ha hb ↦ by subst hb; simp [W, ha]
  have hW_unit : W ∈ unitaryGroup ι 𝕜 := by
    rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : dA i = dA j
    · let c := dA i; have hi : dA i = c := rfl; have hj : dA j = c := hij.symm
      rw [sum_eq_sum_subtype_of_ne_zero dA c _ fun k hk ↦ by
        rw [Matrix.conjTranspose_apply, hW_ne k i hk, star_zero, zero_mul]]
      have hmul := congrArg (fun M : Matrix _ _ 𝕜 ↦ M ⟨i, hi⟩ ⟨j, hj⟩) (hVl c)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Subtype.ext_iff] at hmul
      exact (Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, hW_val k.2 hi, hW_val k.2 hj]).trans hmul
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg dA h) hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [Matrix.conjTranspose_apply]
      by_cases hki : dA k = dA i
      · rw [hW_ne k j (fun h ↦ hij (hki.symm.trans h)), mul_zero]
      · rw [hW_ne k i hki, star_zero, zero_mul]
  let U₂ : unitaryGroup ι 𝕜 := ⟨W, hW_unit⟩
  let U : unitaryGroup ι 𝕜 := U₁ * U₂
  let dB : ι → ℝ := fun i ↦ (hblock_herm (dA i)).eigenvalues ⟨i, rfl⟩
  have hW_diag : Wᴴ * diagonal (RCLike.ofReal ∘ dA) * W = diagonal (RCLike.ofReal ∘ dA) := by
    ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hrow : ∀ k : ι,
        (Wᴴ * diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ dA)) i k = (dA i : 𝕜) * star (W k i) :=
      fun k ↦ by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply]
      by_cases hki : dA k = dA i
      · rw [hki, mul_comm]
      · rw [hW_ne k i hki, star_zero, zero_mul, mul_zero]
    simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
    have hWhW := congrArg (fun M : Matrix ι ι 𝕜 ↦ M i j)
      (by simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hW_unit)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hWhW
    rw [hWhW]; split_ifs <;> simp
  have hW_B' : Wᴴ * B' * W = diagonal (RCLike.ofReal ∘ dB) := by
    ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : dA i = dA j
    · let c := dA i; have hi : dA i = c := rfl; have hj : dA j = c := hij.symm
      rw [sum_eq_sum_subtype_of_ne_zero dA c _ fun b hb ↦ by
        rw [hW_ne b j (fun h ↦ hb (h.trans hj)), mul_zero]]
      have hspec := congrArg (fun M : Matrix _ _ 𝕜 ↦ M ⟨i, hi⟩ ⟨j, hj⟩) (hV_spec c)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Function.comp_apply, Subtype.ext_iff] at hspec
      refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans hspec
      rw [hW_val b.2 hj]; congr 1
      rw [Matrix.mul_apply, sum_eq_sum_subtype_of_ne_zero dA c _ fun a ha ↦ by
        rw [Matrix.conjTranspose_apply, hW_ne a i ha, star_zero, zero_mul]]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Matrix.conjTranspose_apply, hW_val a.2 hi]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg dA h) hij]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbj : dA b = dA j
      · have hbi : (Wᴴ * B') i b = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [Matrix.conjTranspose_apply]
          by_cases hai : dA a = dA i
          · rw [hB'_off a b (fun h ↦ hij (hai.symm.trans (h.trans hbj))), mul_zero]
          · rw [hW_ne a i hai, star_zero, zero_mul]
        rw [hbi, zero_mul]
      · rw [hW_ne b j hbj, mul_zero]
  refine ⟨U, dA, dB, unitaryGroup_eq_conj_of_conj_eq ?_, unitaryGroup_eq_conj_of_conj_eq ?_⟩
  · simpa only [U, U₂, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      congrArg (fun M ↦ Wᴴ * M * W) hdiagA |>.trans hW_diag
  · simpa only [U, U₂, B', Submonoid.coe_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc] using hW_B'

/-- **Simultaneous orthogonal diagonalization**: two commuting real symmetric matrices on any
finite index set are simultaneously diagonalizable by an orthogonal matrix
`Q ∈ orthogonalGroup ι ℝ`. -/
theorem exists_orthogonalGroup_simultaneous_diagonal_of_commute {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Z : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)}
    (hcomm : (X : Matrix ι ι ℝ) * (Z : Matrix ι ι ℝ) =
      (Z : Matrix ι ι ℝ) * (X : Matrix ι ι ℝ)) :
    ∃ (Q : orthogonalGroup ι ℝ) (dX dZ : ι → ℝ),
      (X : Matrix ι ι ℝ) =
        (Q : Matrix ι ι ℝ) * diagonal dX * (Q : Matrix ι ι ℝ)ᵀ ∧
      (Z : Matrix ι ι ℝ) =
        (Q : Matrix ι ι ℝ) * diagonal dZ * (Q : Matrix ι ι ℝ)ᵀ := by
  have hX : (X : Matrix ι ι ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.2 X.2
  have hZ : (Z : Matrix ι ι ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.2 Z.2
  obtain ⟨U, dX, dZ, hUX, hUZ⟩ :=
    hX.exists_unitaryGroup_simultaneous_diagonal_of_commute hZ hcomm
  have hU_orth : (U : Matrix ι ι ℝ) ∈ orthogonalGroup ι ℝ := by
    rw [mem_orthogonalGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp U.2
  refine ⟨⟨U, hU_orth⟩, dX, dZ, ?_, ?_⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hUX
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hUZ

/-- **Consistent-ordering commuting Frobenius distance**: if `X` and `R • Y` are simultaneously
orthogonally diagonalized with consistently ordered eigenvalues
`∀ i j, 0 ≤ (dX i - dX j) * (dY i - dY j)`, then
`dist (R • Y) X = dist (symmEigAsc n X) (symmEigAsc n Y)`. -/
theorem dist_smul_eq_dist_symmEigAsc_of_simultaneous_diagonal {n : ℕ}
    {X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {R Q : orthogonalGroup (Fin n) ℝ} {dX dY : Fin n → ℝ}
    (hX : (X : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal dX * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hY : ((R • Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
        Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal dY * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hcons : ∀ i j : Fin n, 0 ≤ (dX i - dX j) * (dY i - dY j)) :
    dist (R • Y) X = dist (symmEigAsc n X) (symmEigAsc n Y) := by
  let f : Fin n → ℝ ×ₗ ℝ := fun i ↦ toLex (dX i, dY i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort f
  have hmono_lex : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hmono_X : Monotone (dX ∘ σ) := fun i j hij ↦ by
    rcases (Prod.Lex.toLex_le_toLex).mp (hmono_lex hij) with hlt | ⟨heq, _⟩
    exacts [hlt.le, heq.le]
  have hmono_Y : Monotone (dY ∘ σ) := fun i j hij ↦ by
    rcases (Prod.Lex.toLex_le_toLex).mp (hmono_lex hij) with hlt | ⟨_, hle⟩
    · have hle0 := nonpos_of_mul_nonneg_right (hcons (σ i) (σ j)) (sub_neg.mpr hlt)
      change dY (σ i) ≤ dY (σ j); linarith
    · exact hle
  let Pmat : Matrix (Fin n) (Fin n) ℝ := Equiv.Perm.permMatrix ℝ σ
  let P : orthogonalGroup (Fin n) ℝ := ⟨Pmat, permMatrix_mem_orthogonalGroup σ⟩
  let Q' : orthogonalGroup (Fin n) ℝ := Q * P⁻¹
  have hconj_Q' : ∀ (Z : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (d : Fin n → ℝ),
      (Z : Matrix (Fin n) (Fin n) ℝ) =
        (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal d * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ →
      Z = Q' • selfAdjoint.diagonal (d ∘ σ) := fun Z d hZ ↦ by
    refine eq_orthogonalGroup_smul_diagonal_of_eq_conj (orthogonalGroup_eq_conj_of_conj_eq ?_)
    have hQ' : (Q' : Matrix (Fin n) (Fin n) ℝ) = (Q : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ := by
      rw [show Q' = Q * P⁻¹ from rfl, Submonoid.coe_mul, coe_orthogonalGroup_inv]
    rw [hQ', Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ (Z : Matrix (Fin n) (Fin n) ℝ),
      ← Matrix.mul_assoc ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * _),
      orthogonalGroup_conj_eq_of_eq_conj hZ, ← Matrix.mul_assoc,
      permMatrix_mul_diagonal_mul_transpose σ d]
  have hX' := hconj_Q' X dX hX; have hY' := hconj_Q' (R • Y) dY hY
  have heigX : symmEigAsc n X = WithLp.toLp 2 (dX ∘ σ) := by
    rw [hX', symmEigAsc_smul, symmEigAsc_selfAdjoint_diagonal_of_monotone hmono_X]
  have heigY : symmEigAsc n Y = WithLp.toLp 2 (dY ∘ σ) := by
    rw [← symmEigAsc_smul R Y, hY', symmEigAsc_smul,
      symmEigAsc_selfAdjoint_diagonal_of_monotone hmono_Y]
  conv_lhs => rw [hY', hX', dist_smul, dist_eq_norm, selfAdjoint_diagonal_sub,
    norm_selfAdjoint_diagonal]
  rw [dist_comm, dist_eq_norm, heigX, heigY]; rfl

/-- Scoped orbital metric structure on the $O(n)$-quotient of real symmetric matrices, scoped in
`Matrix.SpectralQuotient`. -/
@[expose, instance_reducible]
def instMetricSpaceOrbitRelQuotientSelfAdjoint (n : ℕ) :
    MetricSpace
      (MulAction.orbitRel.Quotient (orthogonalGroup (Fin n) ℝ)
        (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) :=
  PaperLib.MulAction.orbitRelQuotientMetricSpace
    (orthogonalGroup (Fin n) ℝ)
    (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))

scoped[Matrix.SpectralQuotient]
attribute [instance] Matrix.instMetricSpaceOrbitRelQuotientSelfAdjoint

end SpectralQuotientOrbits

section QuotientIsometry

open scoped Matrix.SpectralQuotient

/-- **Spectral quotient isometry**: the ascending eigenvalue map induces a canonical global
isometry equivalence from `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) / O(n)` onto
`monotoneCone n`. -/
def symmEigAscQuotientIsometry (n : ℕ) :
    MulAction.orbitRel.Quotient (orthogonalGroup (Fin n) ℝ)
        (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) ≃ᵢ monotoneCone n where
  toFun q := ⟨Quotient.liftOn q (symmEigAsc n) fun a b h ↦ by
      obtain ⟨Q, hQ⟩ := h; rw [← hQ, symmEigAsc_smul],
    Quotient.inductionOn q fun X ↦ symmEigAsc_mem_monotoneCone n X⟩
  invFun μ := Quotient.mk _ (selfAdjoint.diagonal μ.1)
  left_inv q := Quotient.inductionOn q fun X ↦ by
    dsimp only; refine Quotient.sound ?_
    change selfAdjoint.diagonal (symmEigAsc n X) ∈ MulAction.orbit (orthogonalGroup (Fin n) ℝ) X
    rw [mem_orbit_orthogonalGroup_iff_symmEigAsc_eq,
      symmEigAsc_selfAdjoint_diagonal_of_monotone
        (mem_monotoneCone_iff.mp (symmEigAsc_mem_monotoneCone n X))]
  right_inv μ := by
    ext i; change symmEigAsc n (selfAdjoint.diagonal μ.1) i = μ.1 i
    rw [symmEigAsc_selfAdjoint_diagonal_of_monotone (mem_monotoneCone_iff.mp μ.2)]
  isometry_toFun := isometry_iff_dist_eq.mpr fun q₁ q₂ ↦ by
    refine Quotient.inductionOn₂ q₁ q₂ fun X Y ↦ ?_
    change dist (symmEigAsc n X) (symmEigAsc n Y) =
      PaperLib.MulAction.orbitDist (orthogonalGroup (Fin n) ℝ)
        (Quotient.mk _ X) (Quotient.mk _ Y)
    exact (orbitDist_orthogonalGroup_eq_dist_symmEigAsc X Y).symm

/-- Definitional evaluation of `Matrix.symmEigAscQuotientIsometry` on an orbit class `q`. -/
theorem symmEigAscQuotientIsometry_def {n : ℕ}
    (q : MulAction.orbitRel.Quotient (orthogonalGroup (Fin n) ℝ)
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) :
    symmEigAscQuotientIsometry n q =
      ⟨Quotient.liftOn q (symmEigAsc n) fun a b h ↦ by
          obtain ⟨Q, hQ⟩ := h; rw [← hQ, symmEigAsc_smul],
        Quotient.inductionOn q fun X ↦ symmEigAsc_mem_monotoneCone n X⟩ := by
  rfl

/-- Evaluating `Matrix.symmEigAscQuotientIsometry` on `Quotient.mk _ X` returns
`⟨symmEigAsc n X, _⟩`. -/
@[simp, grind =]
theorem symmEigAscQuotientIsometry_mk {n : ℕ}
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    symmEigAscQuotientIsometry n
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _) X) =
      ⟨symmEigAsc n X, symmEigAsc_mem_monotoneCone n X⟩ := by
  rfl

/-- Evaluating `(Matrix.symmEigAscQuotientIsometry n).symm` at `μ` returns the orbit class of
`selfAdjoint.diagonal μ.1`. -/
@[simp, grind =]
theorem symmEigAscQuotientIsometry_symm_apply {n : ℕ} (μ : monotoneCone n) :
    (symmEigAscQuotientIsometry n).symm μ =
      Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin n) ℝ) _)
        (selfAdjoint.diagonal μ.1) := by
  rfl

/-- Completeness of the $O(n)$-orbit quotient of real symmetric matrices under the orbital
metric. -/
theorem completeSpace_orbitRelQuotient_selfAdjoint (n : ℕ) :
    CompleteSpace (MulAction.orbitRel.Quotient (orthogonalGroup (Fin n) ℝ)
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) :=
  PaperLib.MulAction.completeSpace_orbitRelQuotient_of_isIsometricSMul

/-- Metric properness of the $O(n)$-orbit quotient of real symmetric matrices under the orbital
metric. -/
theorem properSpace_orbitRelQuotient_selfAdjoint (n : ℕ) :
    ProperSpace (MulAction.orbitRel.Quotient (orthogonalGroup (Fin n) ℝ)
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) :=
  PaperLib.MulAction.properSpace_orbitRelQuotient_of_isIsometricSMul

end QuotientIsometry

/-! ### Nontrivial `Fin 2` witness -/

section Witnesses

open scoped Matrix.SpectralQuotient

private lemma mem_selfAdjoint_finTwo {a b c : ℝ} :
    Matrix.of ![![a, b], ![b, c]] ∈ selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  isHermitian_iff_isSelfAdjoint.1 <| by
    rw [isHermitian_iff_isSymm, IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- Positive `Fin 2` witness: `diag(0, 3)` and `![![1, 2], ![2, 1]]` have quotient orbital
distance `1`, explicitly attained by an orthogonal matrix `R ∈ O(2)`. -/
theorem orbitDist_attainment_witness_finTwo :
    ∃ (X Y : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (R : orthogonalGroup (Fin 2) ℝ),
      (X : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![0, 3] ∧
      (Y : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 2], ![2, 1]] ∧
      dist (R • Y) X = 1 ∧
      PaperLib.MulAction.orbitDist (orthogonalGroup (Fin 2) ℝ)
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin 2) ℝ) _) X)
        (Quotient.mk (MulAction.orbitRel (orthogonalGroup (Fin 2) ℝ) _) Y) = 1 := by
  let X : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := selfAdjoint.diagonal ![0, 3]
  let Y : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨Matrix.of ![![1, 2], ![2, 1]], mem_selfAdjoint_finTwo⟩
  have hX_eig : symmEigAsc 2 X = WithLp.toLp 2 ![0, 3] :=
    symmEigAsc_selfAdjoint_diagonal_of_monotone (by
      rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; norm_num)
  have hY_eig : symmEigAsc 2 Y = WithLp.toLp 2 ![-1, 3] := by
    have hdY : Monotone (![-1, 3] : Fin 2 → ℝ) := by
      rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; norm_num
    rw [← symmEigAsc_selfAdjoint_diagonal_of_monotone hdY, symmEigAsc_eq_iff_charpoly_eq,
      selfAdjoint.coe_diagonal, charpoly_diagonal, Fin.prod_univ_two]
    simp [Y, charpoly, det_fin_two, charmatrix, map_ofNat]
    ring
  have hdist : dist (symmEigAsc 2 X) (symmEigAsc 2 Y) = 1 := by
    rw [hX_eig, hY_eig, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  obtain ⟨R, hR⟩ := exists_orthogonalGroup_smul_dist_eq_dist_symmEigAsc X Y
  exact ⟨X, Y, R, selfAdjoint.coe_diagonal _, rfl, hR.trans hdist,
    (orbitDist_orthogonalGroup_eq_dist_symmEigAsc X Y).trans hdist⟩

end Witnesses

end Matrix
