/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.PartitionedSchatten
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.WeylInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Matrix Sequences: Spectral Distributions, Approximating Classes, and Clustering

Foundational definitions and structural APIs for the asymptotic spectral analysis of square
matrix sequences `A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`),
reusing `LinearMap.singularValues`, `Matrix.schattenNorm`, and `Matrix.charpoly.roots` after
complexification:

1. **Eigenvalue multisets and compactly supported test averages**: `Matrix.eigenvalueMultiset`,
   `Matrix.eigMean`, `Matrix.eigMeanℂ`, and `Matrix.svMean`, with similarity/unitary invariance,
   Hermitian spectral identification, upper/lower triangular diagonal formulas, and block-diagonal
   identities (`Matrix.schattenNorm_two_sq_blockDiagonal`,
   `Matrix.eigenvalueMultiset_blockDiagonal`).
2. **Approximating classes of sequences (a.c.s.)**: `Matrix.IsACS` and Hermitian variant
   `Matrix.IsHermitianACS` (`A_N = B_{N,m} + R_{N,m} + N_{N,m}` with `rank(R_{N,m}) ≤ d_N c(m)`
   and `‖N_{N,m}‖_{op} ≤ ω(m)` where `c(m), ω(m) → 0`).
3. **Asymptotic eigenvalue and singular-value distributions**: `Matrix.HasEigenvalueDistrib`
   (`{A_N} ~_λ (h, K)`), `Matrix.HasSingularValueDistrib` (`{A_N} ~_σ (h, K)`), equivalences across
   real/complex `C_c` test functions, and canonical zero-distribution predicates
   `Matrix.IsZeroEigenvalueDistrib` and `Matrix.IsZeroSingularValueDistrib`.
4. **Sparsely unbounded and sparsely vanishing sequences**: `Matrix.IsSparselyUnbounded` (`s.u.`)
   and `Matrix.IsSparselyVanishing` (`s.v.`) via singular-value tail counts
   `Matrix.singularValueCountGt` and `Matrix.singularValueCountLt`.
5. **Strong and weak spectral clustering**: `Matrix.IsStrongEigenvalueCluster`,
   `Matrix.IsWeakEigenvalueCluster`, `Matrix.IsStrongEigenvalueClusterSet`,
   `Matrix.IsWeakEigenvalueClusterSet`, and their singular-value counterparts, together with the
   equivalence between `{A_N} ~_σ 0` and weak singular-value clustering at `0`.

## Main declarations

- `Matrix.eigenvalueMultiset`, `Matrix.eigMean`, `Matrix.eigMeanℂ`, `Matrix.svMean`,
  `Matrix.card_eigenvalueMultiset`, `Matrix.eigenvalueMultiset_isHermitian`,
  `Matrix.eigenvalueMultiset_blockDiagonal`, `Matrix.schattenNorm_two_sq_blockDiagonal`.
- `Matrix.IsACS`, `Matrix.IsHermitianACS`, `MeasureTheory.integrableOn_comp_compactlySupported`,
  `Matrix.HasEigenvalueDistrib`, `Matrix.HasSingularValueDistrib`, `Matrix.IsZeroEigenvalueDistrib`,
  `Matrix.IsZeroSingularValueDistrib`.
- `Matrix.singularValueCountGt`, `Matrix.singularValueCountLt`, `Matrix.IsSparselyUnbounded`,
  `Matrix.IsSparselyVanishing`.
- `Matrix.eigenvalueCountOut`, `Matrix.eigenvalueCountOutSet`, `Matrix.singularValueCountOut`,
  `Matrix.singularValueCountOutSet`, `Matrix.IsStrongEigenvalueCluster`,
  `Matrix.IsWeakEigenvalueCluster`, `Matrix.IsStrongEigenvalueClusterSet`,
  `Matrix.IsWeakEigenvalueClusterSet`, `Matrix.IsStrongSingularValueCluster`,
  `Matrix.IsWeakSingularValueCluster`, `Matrix.IsStrongSingularValueClusterSet`,
  `Matrix.IsWeakSingularValueClusterSet`.
- `CompactlySupportedContinuousMap.tentMap`,
  `Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped BigOperators CompactlySupported ENNReal Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Eigenvalue Multisets and Test Averages -/

section EigenvalueMultisetBasic

variable {𝕜 ι : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] [Fintype ι] [DecidableEq ι]

/-- Complex eigenvalue multiset of a square matrix `M : Matrix ι ι 𝕜`, given by the roots of
the characteristic polynomial of `M.map (algebraMap 𝕜 ℂ)` counted with algebraic multiplicity. -/
def eigenvalueMultiset (M : Matrix ι ι 𝕜) : Multiset ℂ :=
  (M.map (algebraMap 𝕜 ℂ)).charpoly.roots

/-- Definitional expansion of `Matrix.eigenvalueMultiset`. -/
theorem eigenvalueMultiset_def (M : Matrix ι ι 𝕜) :
    eigenvalueMultiset M = (M.map (algebraMap 𝕜 ℂ)).charpoly.roots := rfl

/-- The complex eigenvalue multiset of a square matrix has cardinality `Fintype.card ι`. -/
@[simp, grind =]
theorem card_eigenvalueMultiset (M : Matrix ι ι 𝕜) :
    (eigenvalueMultiset M).card = Fintype.card ι := by
  rw [eigenvalueMultiset_def, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]

/-- For complex matrices, `eigenvalueMultiset M` is `M.charpoly.roots`. -/
@[simp]
theorem eigenvalueMultiset_complex (M : Matrix ι ι ℂ) :
    eigenvalueMultiset M = M.charpoly.roots := by
  simp [eigenvalueMultiset_def]

/-- Embedding a matrix via `algebraMap 𝕜 ℂ` preserves `eigenvalueMultiset`. -/
theorem eigenvalueMultiset_map_algebraMap (M : Matrix ι ι 𝕜) :
    eigenvalueMultiset (M.map (algebraMap 𝕜 ℂ)) = eigenvalueMultiset M := by
  simp [eigenvalueMultiset_def]

/-- Reindexing a square matrix by an equivalence `e : ι ≃ κ` preserves `eigenvalueMultiset`. -/
theorem eigenvalueMultiset_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (M : Matrix ι ι 𝕜) :
    eigenvalueMultiset (Matrix.reindex e e M) = eigenvalueMultiset M := by
  rw [eigenvalueMultiset_def, eigenvalueMultiset_def]
  have hmap : (Matrix.reindex e e M).map (algebraMap 𝕜 ℂ) =
      Matrix.reindex e e (M.map (algebraMap 𝕜 ℂ)) := by
    ext i j; rfl
  rw [hmap, charpoly_reindex]

/-- Conjugation by an invertible matrix `P : GL ι 𝕜` preserves `eigenvalueMultiset`. -/
theorem eigenvalueMultiset_conj (P : GL ι 𝕜) (M : Matrix ι ι 𝕜) :
    eigenvalueMultiset ((P : Matrix ι ι 𝕜) * M *
      ((P⁻¹ : GL ι 𝕜) : Matrix ι ι 𝕜)) = eigenvalueMultiset M := by
  let f := algebraMap 𝕜 ℂ
  let Pc : GL ι ℂ := Units.map f.mapMatrix.toMonoidHom P
  have hmap : (((P : Matrix ι ι 𝕜) * M *
      ((P⁻¹ : GL ι 𝕜) : Matrix ι ι 𝕜)).map f) =
      (Pc : Matrix ι ι ℂ) * (M.map f) *
        ((Pc⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) := by
    change f.mapMatrix ((P : Matrix ι ι 𝕜) * M *
      ((P⁻¹ : GL ι 𝕜) : Matrix ι ι 𝕜)) = _
    simp only [map_mul, RingHom.mapMatrix_apply, Pc, Units.coe_map, Units.coe_map_inv]
    rfl
  rw [eigenvalueMultiset_def, hmap, (Matrix.inv_eq_right_inv Pc.mul_inv).symm,
    charpoly_units_conj Pc (M.map f), eigenvalueMultiset_def]

/-- Eigenvalue multiset of a diagonal matrix. -/
@[simp]
theorem eigenvalueMultiset_diagonal (d : ι → 𝕜) :
    eigenvalueMultiset (diagonal d) = Finset.univ.val.map (fun i ↦ algebraMap 𝕜 ℂ (d i)) := by
  rw [eigenvalueMultiset_def]
  have hmap : (diagonal d).map (algebraMap 𝕜 ℂ) = diagonal (fun i ↦ algebraMap 𝕜 ℂ (d i)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hmap, charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · rw [Finset.prod_ne_zero_iff]; intro i _; exact Polynomial.X_sub_C_ne_zero _

/-- Eigenvalue multiset of an upper-triangular matrix equals the multiset of its diagonal
entries. -/
theorem eigenvalueMultiset_isUpperTriangular [LinearOrder ι] {M : Matrix ι ι 𝕜}
    (hM : M.IsUpperTriangular) :
    eigenvalueMultiset M = Finset.univ.val.map (fun i ↦ algebraMap 𝕜 ℂ (M i i)) := by
  rw [eigenvalueMultiset_def]
  have hmap : (M.map (algebraMap 𝕜 ℂ)).IsUpperTriangular := fun i j hij ↦ by
    simp [hM hij]
  rw [charpoly_of_isUpperTriangular _ hmap, Polynomial.roots_prod]
  · simp
  · rw [Finset.prod_ne_zero_iff]; intro i _; exact Polynomial.X_sub_C_ne_zero _

/-- Eigenvalue multiset of a lower-triangular matrix equals the multiset of its diagonal
entries. -/
theorem eigenvalueMultiset_isLowerTriangular [LinearOrder ι] {M : Matrix ι ι 𝕜}
    (hM : M.IsLowerTriangular) :
    eigenvalueMultiset M = Finset.univ.val.map (fun i ↦ algebraMap 𝕜 ℂ (M i i)) := by
  have hMT : (Mᵀ).IsUpperTriangular := hM.transpose
  have hcp : (M.map (algebraMap 𝕜 ℂ)).charpoly = ((Mᵀ).map (algebraMap 𝕜 ℂ)).charpoly := by
    have ht : (Mᵀ).map (algebraMap 𝕜 ℂ) = (M.map (algebraMap 𝕜 ℂ))ᵀ := by ext i j; rfl
    rw [ht, charpoly_transpose]
  rw [eigenvalueMultiset_def, hcp]
  simpa [eigenvalueMultiset_def] using eigenvalueMultiset_isUpperTriangular hMT

private lemma multiset_prod_comp (m : Multiset ℂ[X]) (q : ℂ[X]) :
    m.prod.comp q = (m.map fun p ↦ p.comp q).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [Polynomial.mul_comp, ih]

/-- Eigenvalue multiset of `1 - M` is the image of `eigenvalueMultiset M` under `z ↦ 1 - z`. -/
theorem eigenvalueMultiset_one_sub (M : Matrix ι ι 𝕜) :
    eigenvalueMultiset (1 - M) = (eigenvalueMultiset M).map (fun z : ℂ ↦ 1 - z) := by
  rw [eigenvalueMultiset_def, eigenvalueMultiset_def]
  have hmap : (1 - M).map (algebraMap 𝕜 ℂ) = 1 - M.map (algebraMap 𝕜 ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hmap]
  set A := M.map (algebraMap 𝕜 ℂ)
  have hpoly : (1 - A).charpoly = (A.charpoly.roots.map fun μ ↦ X - C (1 - μ)).prod := by
    have hroots : (A.charpoly.roots.map fun μ ↦ X - C (1 - μ)).prod =
        (A.charpoly.roots.map fun μ ↦ C (-1 : ℂ) * ((1 - X) - C μ)).prod := by
      congr 1
      refine Multiset.map_congr rfl fun μ _ ↦ ?_
      rw [C_neg, C_1, map_sub, C_1]; ring
    have hA : A.charpoly = (A.charpoly.roots.map fun μ ↦ X - C μ).prod :=
      (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic (charpoly_monic A)
    have hcomp_eval : A.charpoly.comp (1 - X) =
        (A.charpoly.roots.map fun μ ↦ (1 - X) - C μ).prod := by
      conv_lhs => rw [hA]
      rw [multiset_prod_comp, Multiset.map_map]
      congr 1; refine Multiset.map_congr rfl fun μ _ ↦ ?_
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hdet :
        (1 - A).charpoly = (-1 : ℂ[X]) ^ Fintype.card ι * A.charpoly.comp (1 - X) := by
      rw [charpoly, charpoly]
      have hmat : charmatrix (1 - A) =
          (-1 : ℂ[X]) • (charmatrix A).map (Polynomial.compRingHom (1 - X)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [charmatrix]
          ring
        · simp [charmatrix, hij]
      have hmap_det : ((charmatrix A).map (Polynomial.compRingHom (1 - X))).det =
          A.charmatrix.det.comp (1 - X) := by
        change (RingHom.mapMatrix (Polynomial.compRingHom (1 - X)) (charmatrix A)).det = _
        rw [← RingHom.map_det, Polynomial.coe_compRingHom_apply]
      rw [hmat, det_smul, hmap_det]
    calc (1 - A).charpoly
        = (-1 : ℂ[X]) ^ Fintype.card ι * A.charpoly.comp (1 - X) := hdet
      _ = (-1 : ℂ[X]) ^ Fintype.card ι *
            (A.charpoly.roots.map fun μ ↦ (1 - X) - C μ).prod := by rw [hcomp_eval]
      _ = (A.charpoly.roots.map fun μ ↦ C (-1 : ℂ) * ((1 - X) - C μ)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
            IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim,
            map_neg, map_one]
      _ = (A.charpoly.roots.map fun μ ↦ X - C (1 - μ)).prod := hroots.symm
  rw [hpoly]
  have hcomp_eq : (A.charpoly.roots.map fun μ ↦ X - C (1 - μ)) =
      ((A.charpoly.roots.map fun z ↦ 1 - z).map fun a ↦ X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [hcomp_eq, Polynomial.roots_multiset_prod_X_sub_C]

/-- Eigenvalue multiset of `c • M` equals `(eigenvalueMultiset M).map (c * ·)`. -/
theorem eigenvalueMultiset_smul {𝕜' : Type*} [Field 𝕜'] [Algebra 𝕜' ℂ] (c : 𝕜')
    (M : Matrix ι ι 𝕜') :
    eigenvalueMultiset (c • M) =
      (eigenvalueMultiset M).map (fun z : ℂ ↦ algebraMap 𝕜' ℂ c * z) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, eigenvalueMultiset_def]
    have hmap : (0 : Matrix ι ι 𝕜').map (algebraMap 𝕜' ℂ) = 0 := by ext i j; simp
    rw [hmap, charpoly_zero, Polynomial.roots_X_pow]
    rw [map_zero]
    have hm : ((M.map (algebraMap 𝕜' ℂ)).charpoly.roots.map fun z : ℂ ↦ (0 : ℂ) * z) =
        Multiset.replicate (M.map (algebraMap 𝕜' ℂ)).charpoly.roots.card 0 := by
      rw [← Multiset.map_const' _ (0 : ℂ)]
      exact Multiset.map_congr rfl fun z _ ↦ zero_mul z
    rw [hm, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim,
      Multiset.nsmul_singleton]
  · rw [eigenvalueMultiset_def, eigenvalueMultiset_def]
    have hmap : (c • M).map (algebraMap 𝕜' ℂ) =
        (algebraMap 𝕜' ℂ c) • (M.map (algebraMap 𝕜' ℂ)) := by
      ext i j; simp [smul_eq_mul, map_mul]
    rw [hmap]
    set A := M.map (algebraMap 𝕜' ℂ)
    set c' : ℂ := algebraMap 𝕜' ℂ c
    have hc' : c' ≠ 0 := (map_ne_zero (algebraMap 𝕜' ℂ)).mpr hc
    have hA_split : A.charpoly = (A.charpoly.roots.map fun μ ↦ X - C μ).prod :=
      (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic (charpoly_monic A)
    have hpoly : (c' • A).charpoly = (A.charpoly.roots.map fun μ ↦ X - C (c' * μ)).prod := by
      have hfactor : (A.charpoly.roots.map fun μ ↦ X - C (c' * μ)).prod =
          (C c') ^ Fintype.card ι *
            (A.charpoly.roots.map fun μ ↦ (C c'⁻¹ * X) - C μ).prod := by
        have hm : (A.charpoly.roots.map fun μ ↦ X - C (c' * μ)).prod =
            (A.charpoly.roots.map fun μ ↦ C c' * (C c'⁻¹ * X - C μ)).prod := by
          congr 1; refine Multiset.map_congr rfl fun μ _ ↦ ?_
          rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul, ← C_mul]
        rw [hm, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
          IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
      rw [hfactor]
      have hcomp : (A.charpoly.roots.map fun μ ↦ C c'⁻¹ * X - C μ).prod =
          A.charpoly.comp (C c'⁻¹ * X) := by
        conv_rhs => rw [hA_split]
        rw [multiset_prod_comp, Multiset.map_map]
        congr 1; refine Multiset.map_congr rfl fun μ _ ↦ ?_
        simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [hcomp, charpoly, charpoly]
      have hmat : charmatrix (c' • A) =
          C c' • (charmatrix A).map (Polynomial.compRingHom (C c'⁻¹ * X)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
            charmatrix_apply_eq, Polynomial.coe_compRingHom_apply, Polynomial.sub_comp,
            Polynomial.X_comp, Polynomial.C_comp]
          rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul, ← C_mul]
        · simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
            charmatrix_apply_ne _ _ _ hij, Polynomial.coe_compRingHom_apply,
            Polynomial.neg_comp, Polynomial.C_comp]
          rw [mul_neg, ← C_mul]
      have hmap_det : ((charmatrix A).map (Polynomial.compRingHom (C c'⁻¹ * X))).det =
          A.charmatrix.det.comp (C c'⁻¹ * X) := by
        change (RingHom.mapMatrix (Polynomial.compRingHom (C c'⁻¹ * X)) (charmatrix A)).det = _
        rw [← RingHom.map_det, Polynomial.coe_compRingHom_apply]
      rw [hmat, det_smul, hmap_det]
    rw [hpoly]
    have hcomp_eq : (A.charpoly.roots.map fun μ ↦ X - C (c' * μ)) =
        ((A.charpoly.roots.map fun z ↦ c' * z).map fun a ↦ X - C a) := by
      rw [Multiset.map_map]; rfl
    rw [hcomp_eq, Polynomial.roots_multiset_prod_X_sub_C]

private lemma multiset_bind_eq_sum {α β : Type*} (s : Finset α) (g : α → Multiset β) :
    s.val.bind g = ∑ k ∈ s, g k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Eigenvalue multiset of `Matrix.blockDiagonal B` is the disjoint sum of block multisets. -/
theorem eigenvalueMultiset_blockDiagonal {α : Type*} [Fintype α] [DecidableEq α]
    (B : α → Matrix ι ι 𝕜) :
    eigenvalueMultiset (Matrix.blockDiagonal B) = ∑ k : α, eigenvalueMultiset (B k) := by
  rw [eigenvalueMultiset_def]
  have hmap : (Matrix.blockDiagonal B).map (algebraMap 𝕜 ℂ) =
      Matrix.blockDiagonal fun k ↦ (B k).map (algebraMap 𝕜 ℂ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hkl : k = l
    · subst hkl; simp [blockDiagonal_apply_eq]
    · simp [blockDiagonal_apply_ne _ _ _ hkl, map_zero]
  rw [hmap]
  set Bc := fun k ↦ (B k).map (algebraMap 𝕜 ℂ)
  have hcp : (Matrix.blockDiagonal Bc).charpoly = ∏ k : α, (Bc k).charpoly := by
    have hcm : (Matrix.blockDiagonal Bc).charmatrix =
        Matrix.blockDiagonal fun k ↦ (Bc k).charmatrix := by
      ext ⟨i, k⟩ ⟨j, l⟩
      by_cases hkl : k = l
      · subst hkl; by_cases hij : i = j <;> simp [charmatrix, hij]
      · have hne : (i, k) ≠ (j, l) := fun h ↦ hkl (congrArg Prod.snd h)
        simp [charmatrix, hne, blockDiagonal_apply_ne _ _ _ hkl]
    rw [charpoly, hcm]
    exact det_blockDiagonal _
  rw [hcp, Polynomial.roots_prod]
  · simp only [eigenvalueMultiset_def, Bc, multiset_bind_eq_sum]
  · rw [Finset.prod_ne_zero_iff]; intro k _; exact (charpoly_monic (Bc k)).ne_zero

/-- Eigenvalue multiset of `Matrix.blockDiagonal' B` is the disjoint sum of block multisets. -/
theorem eigenvalueMultiset_blockDiagonal' {α : Type*} [Fintype α] [DecidableEq α]
    {m : α → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    (B : ∀ k, Matrix (m k) (m k) 𝕜) :
    eigenvalueMultiset (Matrix.blockDiagonal' B) = ∑ k : α, eigenvalueMultiset (B k) := by
  rw [eigenvalueMultiset_def]
  have hmap : (Matrix.blockDiagonal' B).map (algebraMap 𝕜 ℂ) =
      Matrix.blockDiagonal' fun k ↦ (B k).map (algebraMap 𝕜 ℂ) := by
    ext ⟨k, i⟩ ⟨l, j⟩
    by_cases hkl : k = l
    · subst hkl; simp [blockDiagonal'_apply_eq]
    · simp [blockDiagonal'_apply_ne _ _ _ hkl, map_zero]
  rw [hmap]
  set Bc := fun k ↦ (B k).map (algebraMap 𝕜 ℂ)
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let b : (Σ k : α, m k) → Fin (Fintype.card α) := fun p ↦ e p.1
  have hb : (Matrix.blockDiagonal' Bc).BlockTriangular b := by
    rintro ⟨k, i⟩ ⟨l, j⟩ hlt
    exact blockDiagonal'_apply_ne _ i j (fun hkl ↦ hlt.ne (congrArg e hkl.symm))
  have hcp : (Matrix.blockDiagonal' Bc).charpoly = ∏ k : α, (Bc k).charpoly := by
    rw [hb.charpoly]
    have heq : (∏ a ∈ (Finset.univ.image b),
        ((Matrix.blockDiagonal' Bc).toSquareBlock b a).charpoly) =
        ∏ a : Fin (Fintype.card α), (Bc (e.symm a)).charpoly := by
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image b))]
      · refine Finset.prod_congr rfl fun a ha ↦ ?_
        obtain ⟨⟨k₀, _⟩, -, rfl⟩ := Finset.mem_image.mp ha
        let eqv : {p : Σ k : α, m k // b p = e k₀} ≃ m (e.symm (e k₀)) :=
          { toFun := fun ⟨⟨k, i⟩, hk⟩ ↦
              (show k = e.symm (e k₀) from e.injective (by simpa [b] using hk)) ▸ i
            invFun := fun i ↦ ⟨⟨e.symm (e k₀), i⟩, by simp [b]⟩
            left_inv := fun ⟨⟨k, i⟩, hk⟩ ↦ by
              have hk' : k = e.symm (e k₀) := e.injective (by simpa [b] using hk)
              subst hk'; rfl
            right_inv := fun i ↦ rfl }
        have hre : Matrix.reindex eqv eqv
            ((Matrix.blockDiagonal' Bc).toSquareBlock b (e k₀)) = Bc (e.symm (e k₀)) := by
          ext i j
          simp only [Matrix.reindex_apply, toSquareBlock_def, Matrix.submatrix_apply, eqv,
            Equiv.coe_fn_symm_mk]
          exact blockDiagonal'_apply_eq Bc (e.symm (e k₀)) i j
        rw [← charpoly_reindex eqv, hre]
      · intro a _ ha
        have hemp : IsEmpty (m (e.symm a)) := ⟨fun i ↦ ha (Finset.mem_image.mpr
          ⟨⟨e.symm a, i⟩, Finset.mem_univ _, by simp [b]⟩)⟩
        exact charpoly_isEmpty
    rw [heq]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  rw [hcp, Polynomial.roots_prod]
  · simp only [eigenvalueMultiset_def, Bc, multiset_bind_eq_sum]
  · rw [Finset.prod_ne_zero_iff]; intro k _; exact (charpoly_monic (Bc k)).ne_zero

end EigenvalueMultisetBasic

section EigenvalueMultisetRCLike

variable {𝕜 ι : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  [Fintype ι] [DecidableEq ι]

omit [IsScalarTower ℝ 𝕜 ℂ] in
/-- Unitary conjugation preserves `eigenvalueMultiset`. -/
@[simp]
theorem eigenvalueMultiset_unitary_conj (U : unitaryGroup ι 𝕜) (M : Matrix ι ι 𝕜) :
    eigenvalueMultiset ((U : Matrix ι ι 𝕜) * M * (U : Matrix ι ι 𝕜)ᴴ) =
      eigenvalueMultiset M := by
  let Uu : GL ι 𝕜 :=
    ⟨(U : Matrix ι ι 𝕜), (U : Matrix ι ι 𝕜)ᴴ,
      by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U,
      by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U⟩
  exact eigenvalueMultiset_conj Uu M

/-- Eigenvalue multiset of a Hermitian matrix coincides with its real eigenvalues embedded in
`ℂ`. -/
theorem eigenvalueMultiset_isHermitian {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    eigenvalueMultiset M = Finset.univ.val.map (fun i ↦ ((hM.eigenvalues i : ℝ) : ℂ)) := by
  let Uu : GL ι 𝕜 :=
    ⟨(hM.eigenvectorUnitary : Matrix ι ι 𝕜), star (hM.eigenvectorUnitary : Matrix ι ι 𝕜),
      Unitary.coe_mul_star_self hM.eigenvectorUnitary,
      Unitary.coe_star_mul_self hM.eigenvectorUnitary⟩
  have hM_eq : M = (Uu : Matrix ι ι 𝕜) *
      diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
      ((Uu⁻¹ : GL ι 𝕜) : Matrix ι ι 𝕜) := by
    simpa [Uu, Unitary.conjStarAlgAut_apply, mul_assoc] using hM.spectral_theorem
  have hmap_eq := congrArg eigenvalueMultiset hM_eq
  rw [eigenvalueMultiset_conj Uu, eigenvalueMultiset_diagonal] at hmap_eq
  rw [hmap_eq]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  change algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 (hM.eigenvalues i)) = ((hM.eigenvalues i : ℝ) : ℂ)
  rw [← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ, Complex.coe_algebraMap]

/-- Eigenvalue multiset of a Hermitian matrix coincides with its decreasing eigenvalues
`eigenvalues₀` embedded in `ℂ`. -/
theorem eigenvalueMultiset_isHermitian_eigenvalues₀ {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    eigenvalueMultiset M =
      Finset.univ.val.map
        (fun i : Fin (Fintype.card ι) ↦ ((hM.eigenvalues₀ i : ℝ) : ℂ)) := by
  rw [eigenvalueMultiset_isHermitian hM]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have he : Finset.univ.val = Finset.univ.val.map e := by
    rw [← Finset.image_val_of_injOn (fun _ _ _ _ h ↦ e.injective h),
      Finset.image_univ_of_surjective e.surjective]
  conv_lhs => rw [he, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, e, IsHermitian.eigenvalues_apply_equivOfCardEq]

omit [IsScalarTower ℝ 𝕜 ℂ] in
/-- The norm multiset of `eigenvalueMultiset M` matches `Matrix.eigenModuli`. -/
theorem eigenvalueMultiset_map_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) :
    (eigenvalueMultiset M).map norm =
      Finset.univ.val.map (Matrix.eigenModuli (M.map (algebraMap 𝕜 ℂ))) := by
  rw [eigenvalueMultiset_def, multiset_map_eigenModuli]

end EigenvalueMultisetRCLike

section Means

variable {𝕜 : Type*}

/-- Real-valued test average of `F : ℂ → ℝ` over the eigenvalue multiset of `M`. -/
def eigMean [CommRing 𝕜] [Algebra 𝕜 ℂ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℂ → ℝ) (M : Matrix ι ι 𝕜) : ℝ :=
  ((eigenvalueMultiset M).map F).sum / (Fintype.card ι : ℝ)

/-- Complex-valued test average of `F : ℂ → ℂ` over the eigenvalue multiset of `M`. -/
def eigMeanℂ [CommRing 𝕜] [Algebra 𝕜 ℂ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℂ → ℂ) (M : Matrix ι ι 𝕜) : ℂ :=
  ((eigenvalueMultiset M).map F).sum / (Fintype.card ι : ℂ)

/-- Real-valued test average of `F : ℝ → ℝ` over the singular values of `M`. -/
def svMean [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → ℝ) (M : Matrix ι ι 𝕜) : ℝ :=
  (∑ i : Fin (Fintype.card ι), F (M.toEuclideanLin.singularValues i)) / (Fintype.card ι : ℝ)

section EigMeanAPI

variable [CommRing 𝕜] [Algebra 𝕜 ℂ] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eigMean_def (F : ℂ → ℝ) (M : Matrix ι ι 𝕜) :
    eigMean F M = ((eigenvalueMultiset M).map F).sum / (Fintype.card ι : ℝ) := rfl

theorem eigMeanℂ_def (F : ℂ → ℂ) (M : Matrix ι ι 𝕜) :
    eigMeanℂ F M = ((eigenvalueMultiset M).map F).sum / (Fintype.card ι : ℂ) := rfl

@[simp, grind =]
theorem eigMean_isEmpty [IsEmpty ι] (F : ℂ → ℝ) (M : Matrix ι ι 𝕜) : eigMean F M = 0 := by
  simp [eigMean_def]

theorem eigMean_conj (F : ℂ → ℝ) (P : GL ι 𝕜) (M : Matrix ι ι 𝕜) :
    eigMean F ((P : Matrix ι ι 𝕜) * M * ((P⁻¹ : GL ι 𝕜) : Matrix ι ι 𝕜)) = eigMean F M := by
  rw [eigMean_def, eigMean_def, eigenvalueMultiset_conj]

theorem eigMean_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (F : ℂ → ℝ) (e : ι ≃ κ)
    (M : Matrix ι ι 𝕜) :
    eigMean F (Matrix.reindex e e M) = eigMean F M := by
  rw [eigMean_def, eigMean_def, eigenvalueMultiset_reindex, Fintype.card_congr e]

/-- Linear combination of `eigMean` in the test function. -/
theorem eigMean_add (F G : ℂ → ℝ) (M : Matrix ι ι 𝕜) :
    eigMean (fun z ↦ F z + G z) M = eigMean F M + eigMean G M := by
  simp only [eigMean_def, ← add_div, Multiset.sum_map_add]

/-- Negation of `eigMean` in the test function. -/
theorem eigMean_neg (F : ℂ → ℝ) (M : Matrix ι ι 𝕜) :
    eigMean (fun z ↦ -F z) M = -eigMean F M := by
  rw [eigMean_def, eigMean_def, ← neg_div]
  congr 1
  induction eigenvalueMultiset M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; ring

/-- Subtraction of `eigMean` in the test function. -/
theorem eigMean_sub (F G : ℂ → ℝ) (M : Matrix ι ι 𝕜) :
    eigMean (fun z ↦ F z - G z) M = eigMean F M - eigMean G M := by
  simp_rw [sub_eq_add_neg, eigMean_add, eigMean_neg]

/-- Scaling of `eigMean` in the test function. -/
theorem eigMean_smul (c : ℝ) (F : ℂ → ℝ) (M : Matrix ι ι 𝕜) :
    eigMean (fun z ↦ c * F z) M = c * eigMean F M := by
  simp only [eigMean_def]
  have hs : ((eigenvalueMultiset M).map fun x ↦ c * F x).sum =
      c * ((eigenvalueMultiset M).map F).sum := by
    induction eigenvalueMultiset M using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]
  rw [hs, mul_div_assoc]

private lemma multiset_abs_sum_le {s : Multiset ℝ} : |s.sum| ≤ (s.map abs).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma multiset_sum_map_le {α : Type*} {s : Multiset α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private lemma multiset_sum_map_const {α : Type*} (s : Multiset α) (c : ℝ) :
    (s.map fun _ ↦ c).sum = (s.card : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]; ring

/-- Pointwise bound on `|eigMean F M - eigMean G M|` from `‖F - G‖_∞`. -/
theorem abs_eigMean_sub_le (F G : ℂ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hFG : ∀ z, |F z - G z| ≤ ε) (M : Matrix ι ι 𝕜) :
    |eigMean F M - eigMean G M| ≤ ε := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simpa [eigMean_def] using hε
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [eigMean_def, eigMean_def, ← sub_div, abs_div,
    abs_of_pos (hn : (0 : ℝ) < Fintype.card ι), div_le_iff₀ hn]
  have hsub : ((eigenvalueMultiset M).map F).sum - ((eigenvalueMultiset M).map G).sum =
      ((eigenvalueMultiset M).map fun z ↦ F z - G z).sum := by
    induction eigenvalueMultiset M using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith [ih]
  rw [hsub]
  calc |((eigenvalueMultiset M).map fun z ↦ F z - G z).sum|
      ≤ (((eigenvalueMultiset M).map fun z ↦ F z - G z).map abs).sum :=
        multiset_abs_sum_le
    _ = ((eigenvalueMultiset M).map fun z ↦ |F z - G z|).sum := by
        rw [Multiset.map_map]; rfl
    _ ≤ ((eigenvalueMultiset M).map fun _ ↦ ε).sum :=
        multiset_sum_map_le fun z _ ↦ hFG z
    _ = ε * (Fintype.card ι : ℝ) := by
        rw [multiset_sum_map_const, card_eigenvalueMultiset, mul_comm]

end EigMeanAPI

section SvMeanAPI

variable [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem svMean_def (F : ℝ → ℝ) (M : Matrix ι ι 𝕜) :
    svMean F M = (∑ i : Fin (Fintype.card ι), F (M.toEuclideanLin.singularValues i)) /
      (Fintype.card ι : ℝ) := rfl

@[simp, grind =]
theorem svMean_isEmpty [IsEmpty ι] (F : ℝ → ℝ) (M : Matrix ι ι 𝕜) : svMean F M = 0 := by
  simp [svMean_def]

/-- Linear combination of `svMean` in the test function. -/
theorem svMean_add (F G : ℝ → ℝ) (M : Matrix ι ι 𝕜) :
    svMean (fun t ↦ F t + G t) M = svMean F M + svMean G M := by
  simp only [svMean_def, Finset.sum_add_distrib, add_div]

/-- Negation of `svMean` in the test function. -/
theorem svMean_neg (F : ℝ → ℝ) (M : Matrix ι ι 𝕜) :
    svMean (fun t ↦ -F t) M = -svMean F M := by
  simp only [svMean_def, Finset.sum_neg_distrib, neg_div]

/-- Subtraction of `svMean` in the test function. -/
theorem svMean_sub (F G : ℝ → ℝ) (M : Matrix ι ι 𝕜) :
    svMean (fun t ↦ F t - G t) M = svMean F M - svMean G M := by
  simp only [svMean_def, Finset.sum_sub_distrib, sub_div]

/-- Scaling of `svMean` in the test function. -/
theorem svMean_smul (c : ℝ) (F : ℝ → ℝ) (M : Matrix ι ι 𝕜) :
    svMean (fun t ↦ c * F t) M = c * svMean F M := by
  simp only [svMean_def, ← Finset.mul_sum, mul_div_assoc]

/-- Pointwise bound on `|svMean F M - svMean G M|` from `‖F - G‖_∞` on `[0, ∞)`. -/
theorem abs_svMean_sub_le (F G : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hFG : ∀ t, 0 ≤ t → |F t - G t| ≤ ε) (M : Matrix ι ι 𝕜) :
    |svMean F M - svMean G M| ≤ ε := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simpa [svMean_def] using hε
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [svMean_def, svMean_def, ← sub_div, abs_div,
    abs_of_pos (hn : (0 : ℝ) < Fintype.card ι), div_le_iff₀ hn, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin (Fintype.card ι), (F (M.toEuclideanLin.singularValues i) -
        G (M.toEuclideanLin.singularValues i))|
      ≤ ∑ i : Fin (Fintype.card ι), |F (M.toEuclideanLin.singularValues i) -
        G (M.toEuclideanLin.singularValues i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Fintype.card ι), ε := Finset.sum_le_sum fun i _ ↦
        hFG _ (M.toEuclideanLin.singularValues_nonneg i)
    _ = ε * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- Left unitary multiplication preserves singular values, hence `svMean`. -/
@[simp]
theorem svMean_unitary_mul (F : ℝ → ℝ) (U : unitaryGroup ι 𝕜) (M : Matrix ι ι 𝕜) :
    svMean F ((U : Matrix ι ι 𝕜) * M) = svMean F M := by
  rw [svMean_def, svMean_def, singularValues_toEuclideanLin_unitary_mul]

/-- Right unitary multiplication preserves singular values, hence `svMean`. -/
@[simp]
theorem svMean_mul_unitary (F : ℝ → ℝ) (M : Matrix ι ι 𝕜) (U : unitaryGroup ι 𝕜) :
    svMean F (M * (U : Matrix ι ι 𝕜)) = svMean F M := by
  rw [svMean_def, svMean_def, singularValues_toEuclideanLin_mul_unitary]

/-- Conjugate transpose preserves singular values, hence `svMean`. -/
@[simp]
theorem svMean_conjTranspose (F : ℝ → ℝ) (M : Matrix ι ι 𝕜) :
    svMean F Mᴴ = svMean F M := by
  simp only [svMean_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Reindexing preserves Euclidean singular values. -/
theorem singularValues_toEuclideanLin_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (M : Matrix ι ι 𝕜) :
    (Matrix.reindex e e M).toEuclideanLin.singularValues = M.toEuclideanLin.singularValues := by
  let V : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 κ :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x.ofLp (e.symm j))
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y.ofLp (e i))
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext j; simp
      map_add' := fun x y ↦ by ext j; rfl
      map_smul' := fun c x ↦ by ext j; rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
        simp }
  have hVsymm (y : EuclideanSpace 𝕜 κ) (i : ι) : (V.symm y).ofLp i = y.ofLp (e i) := rfl
  have hcomp : (Matrix.reindex e e M).toEuclideanLin =
      (V : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 κ) ∘ₗ
        M.toEuclideanLin ∘ₗ (V.symm : EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 ι) := by
    apply LinearMap.ext; intro x
    apply PiLp.ext; intro j
    change ((Matrix.reindex e e M) *ᵥ x.ofLp) j = (M *ᵥ (V.symm x).ofLp) (e.symm j)
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply]
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    rw [hVsymm, e.apply_symm_apply, Matrix.submatrix_apply]
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

theorem svMean_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (F : ℝ → ℝ) (e : ι ≃ κ)
    (M : Matrix ι ι 𝕜) :
    svMean F (Matrix.reindex e e M) = svMean F M := by
  rw [svMean_def, svMean_def, Fintype.card_congr e]
  simp_rw [singularValues_toEuclideanLin_reindex]

/-- Squared Schatten `2`-norm (Frobenius norm) of a uniform block-diagonal matrix equals the sum
of squared Schatten `2`-norms of the blocks. -/
theorem schattenNorm_two_sq_blockDiagonal {α : Type*} [Fintype α] [DecidableEq α]
    (B : α → Matrix ι ι 𝕜) :
    schattenNorm 2 (Matrix.blockDiagonal B) ^ 2 = ∑ k : α, schattenNorm 2 (B k) ^ 2 := by
  simp only [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have htr : (Matrix.blockDiagonal fun k ↦ (B k)ᴴ * B k).trace =
      ∑ k : α, ((B k)ᴴ * B k).trace := by
    simp only [trace, diag_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact blockDiagonal_apply_eq _ i i k
  rw [htr, map_sum]

/-- Squared Schatten `2`-norm of a dependent block-diagonal matrix `Matrix.blockDiagonal'`. -/
theorem schattenNorm_two_sq_blockDiagonal' {α : Type*} [Fintype α] [DecidableEq α]
    {m : α → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    (B : ∀ k, Matrix (m k) (m k) 𝕜) :
    schattenNorm 2 (Matrix.blockDiagonal' B) ^ 2 = ∑ k : α, schattenNorm 2 (B k) ^ 2 := by
  simp only [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  have htr : (Matrix.blockDiagonal' fun k ↦ (B k)ᴴ * B k).trace =
      ∑ k : α, ((B k)ᴴ * B k).trace := by
    simp only [trace, diag_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact blockDiagonal'_apply_eq _ k i i
  rw [htr, map_sum]

/-- Reindexing preserves the Schatten `p`-quasinorm. -/
theorem schattenNorm_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ℝ) (e : ι ≃ κ)
    (M : Matrix ι ι 𝕜) :
    schattenNorm p (Matrix.reindex e e M) = schattenNorm p M := by
  simp only [schattenNorm_def, singularValues_toEuclideanLin_reindex]
  congr 1
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e).symm) _ _ fun i ↦ by simp

end SvMeanAPI

end Means

end Matrix

/-! ### 2. Approximating Classes of Sequences (`a.c.s.`) and Spectral Distributions -/

namespace MeasureTheory

/-- Every `F : C_c(β, E)` composed with an a.e. strongly measurable map `g : Ω → β` is Bochner
integrable on any set `K` of finite measure. -/
theorem integrableOn_comp_compactlySupported {Ω β E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace β] [NormedAddCommGroup E] {μ : Measure Ω} {K : Set Ω}
    (hK : μ K ≠ ⊤) {g : Ω → β} (hg : AEStronglyMeasurable g (μ.restrict K)) (F : C_c(β, E)) :
    IntegrableOn (fun x ↦ F (g x)) K μ := by
  have _ : Fact (μ K < ⊤) := ⟨hK.lt_top⟩
  refine Integrable.of_bound (F.continuous.comp_aestronglyMeasurable hg)
    ‖F.toBoundedContinuousFunction‖ (ae_of_all _ fun x ↦ ?_)
  exact F.toBoundedContinuousFunction.norm_coe_le_norm (g x)

end MeasureTheory

namespace Matrix

section Distributions

/-- A double-indexed sequence `B m N` is an **approximating class of sequences (a.c.s.)** for
`A N` (`d N × d N`) if for large `m` and `N > n_m`, `A N = B m N + R + N_mat` with
`R.rank ≤ d N * c m` and `‖N_mat‖ ≤ ω m`, where `c m → 0` and `ω m → 0`. -/
def IsACS {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → ℕ)
    (B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) : Prop :=
  ∃ c ω : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∃ n_m : ℕ, ∀ N > n_m,
      ∃ R N_mat : Matrix (Fin (d N)) (Fin (d N)) 𝕜,
        A N = B m N + R + N_mat ∧ (R.rank : ℝ) ≤ (d N : ℝ) * c m ∧ ‖N_mat‖ ≤ ω m

theorem isACS_def {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → ℕ)
    (B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsACS d B A ↔
      ∃ c ω : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) ∧
        ∀ᶠ m in atTop, ∃ n_m : ℕ, ∀ N > n_m,
          ∃ R N_mat : Matrix (Fin (d N)) (Fin (d N)) 𝕜,
            A N = B m N + R + N_mat ∧ (R.rank : ℝ) ≤ (d N : ℝ) * c m ∧ ‖N_mat‖ ≤ ω m :=
  Iff.rfl

/-- Hermitian variant of `Matrix.IsACS`, requiring `A N`, `B m N`, `R`, and `N_mat` to be
Hermitian. -/
def IsHermitianACS {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → ℕ)
    (B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) : Prop :=
  ∃ c ω : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∃ n_m : ℕ, ∀ N > n_m,
      ∃ R N_mat : Matrix (Fin (d N)) (Fin (d N)) 𝕜,
        (A N).IsHermitian ∧ (B m N).IsHermitian ∧ R.IsHermitian ∧ N_mat.IsHermitian ∧
        A N = B m N + R + N_mat ∧ (R.rank : ℝ) ≤ (d N : ℝ) * c m ∧ ‖N_mat‖ ≤ ω m

theorem isHermitianACS_def {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → ℕ)
    (B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsHermitianACS d B A ↔
      ∃ c ω : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) ∧
        ∀ᶠ m in atTop, ∃ n_m : ℕ, ∀ N > n_m,
          ∃ R N_mat : Matrix (Fin (d N)) (Fin (d N)) 𝕜,
            (A N).IsHermitian ∧ (B m N).IsHermitian ∧ R.IsHermitian ∧ N_mat.IsHermitian ∧
            A N = B m N + R + N_mat ∧ (R.rank : ℝ) ≤ (d N : ℝ) * c m ∧ ‖N_mat‖ ≤ ω m :=
  Iff.rfl

theorem IsHermitianACS.isACS {𝕜 : Type*} [RCLike 𝕜] {d : ℕ → ℕ}
    {B : ℕ → ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} (h : IsHermitianACS d B A) : IsACS d B A := by
  rcases h with ⟨c, ω, hc, hω, hB⟩
  exact ⟨c, ω, hc, hω, hB.mono fun m ⟨n_m, hn⟩ ↦ ⟨n_m, fun N hN ↦
    let ⟨R, N_mat, _, _, _, _, hEq, hrank, hnorm⟩ := hn N hN
    ⟨R, N_mat, hEq, hrank, hnorm⟩⟩⟩

/-- Reflexivity of `IsACS`: the constant double sequence `m ↦ A` approximates `A`. -/
theorem isACS_self {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsACS d (fun _ ↦ A) A :=
  ⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, Eventually.of_forall fun _ ↦
    ⟨0, fun _ _ ↦ ⟨0, 0, by simp⟩⟩⟩

/-- **Eigenvalue distribution** `{A_N} ~_λ (h, K)`: for every compactly supported continuous
function `F ∈ C_c(ℂ, ℝ)`, `(d_N)⁻¹ ∑_i F(λ_i(A_N)) → (μ K)⁻¹ ∫_K F(h x) ∂μ`. -/
def HasEigenvalueDistrib {𝕜 Ω : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Set Ω) (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (h : Ω → ℂ) : Prop :=
  0 < μ K ∧ μ K < ⊤ ∧ AEStronglyMeasurable h (μ.restrict K) ∧
    ∀ F : C_c(ℂ, ℝ), Tendsto (fun N ↦ eigMean F (A N)) atTop
      (𝓝 ((μ.real K)⁻¹ * ∫ x in K, F (h x) ∂μ))

theorem hasEigenvalueDistrib_def {𝕜 Ω : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Set Ω) (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (h : Ω → ℂ) :
    HasEigenvalueDistrib μ K d A h ↔
      0 < μ K ∧ μ K < ⊤ ∧ AEStronglyMeasurable h (μ.restrict K) ∧
        ∀ F : C_c(ℂ, ℝ), Tendsto (fun N ↦ eigMean F (A N)) atTop
          (𝓝 ((μ.real K)⁻¹ * ∫ x in K, F (h x) ∂μ)) :=
  Iff.rfl

private lemma multiset_map_sum_re {s : Multiset ℂ} :
    s.sum.re = (s.map Complex.re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma multiset_map_sum_im {s : Multiset ℂ} :
    s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

/-- Equivalence between real-valued `C_c(ℂ, ℝ)` and complex-valued `C_c(ℂ, ℂ)` eigenvalue
distribution test functions. -/
theorem hasEigenvalueDistrib_iff_complex {𝕜 Ω : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ]
    [MeasurableSpace Ω] (μ : Measure Ω) (K : Set Ω) (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (h : Ω → ℂ) :
    HasEigenvalueDistrib μ K d A h ↔
      0 < μ K ∧ μ K < ⊤ ∧ AEStronglyMeasurable h (μ.restrict K) ∧
        ∀ F : C_c(ℂ, ℂ), Tendsto (fun N ↦ eigMeanℂ F (A N)) atTop
          (𝓝 (((μ.real K)⁻¹ : ℂ) * ∫ x in K, F (h x) ∂μ)) := by
  constructor
  · rintro ⟨hK0, hKtop, hm, hF⟩
    refine ⟨hK0, hKtop, hm, fun F ↦ ?_⟩
    let Fre : C_c(ℂ, ℝ) :=
      ⟨⟨fun z ↦ (F z).re, Complex.continuous_re.comp F.continuous⟩,
        F.hasCompactSupport.comp_left Complex.zero_re⟩
    let Fim : C_c(ℂ, ℝ) :=
      ⟨⟨fun z ↦ (F z).im, Complex.continuous_im.comp F.continuous⟩,
        F.hasCompactSupport.comp_left Complex.zero_im⟩
    have hre := hF Fre
    have him := hF Fim
    have hint_F : IntegrableOn (fun x ↦ F (h x)) K μ :=
      integrableOn_comp_compactlySupported hKtop.ne hm F
    have heq_mean (N : ℕ) :
        eigMeanℂ F (A N) = (eigMean Fre (A N) : ℂ) + (eigMean Fim (A N) : ℂ) * Complex.I := by
      simp only [eigMeanℂ_def, eigMean_def]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, multiset_map_sum_re, Multiset.map_map]
        rfl
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, multiset_map_sum_im, Multiset.map_map]
        rfl
    have heq_lim :
        ((μ.real K)⁻¹ : ℂ) * ∫ x in K, F (h x) ∂μ =
          (((μ.real K)⁻¹ * ∫ x in K, Fre (h x) ∂μ : ℝ) : ℂ) +
            (((μ.real K)⁻¹ * ∫ x in K, Fim (h x) ∂μ : ℝ) : ℂ) * Complex.I := by
      have hre_int : (∫ x in K, F (h x) ∂μ).re = ∫ x in K, Fre (h x) ∂μ := by
        simpa [Fre] using (integral_re hint_F).symm
      have him_int : (∫ x in K, F (h x) ∂μ).im = ∫ x in K, Fim (h x) ∂μ := by
        simpa [Fim] using (integral_im hint_F).symm
      apply Complex.ext <;> simp [hre_int, him_int]
    rw [heq_lim]; simp_rw [heq_mean]
    exact (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul tendsto_const_nhds)
  · rintro ⟨hK0, hKtop, hm, hF⟩
    refine ⟨hK0, hKtop, hm, fun F ↦ ?_⟩
    let Fc : C_c(ℂ, ℂ) :=
      ⟨⟨fun z ↦ (F z : ℂ), Complex.continuous_ofReal.comp F.continuous⟩,
        F.hasCompactSupport.comp_left Complex.ofReal_zero⟩
    have hc := Complex.continuous_re.tendsto _ |>.comp (hF Fc)
    have hlim_re : ((((μ.real K)⁻¹ : ℂ) * ∫ x in K, Fc (h x) ∂μ)).re =
        (μ.real K)⁻¹ * ∫ x in K, F (h x) ∂μ := by
      have hsub : ∫ x in K, Fc (h x) ∂μ = ((∫ x in K, F (h x) ∂μ : ℝ) : ℂ) := by
        simpa [Fc] using integral_ofReal (𝕜 := ℂ) (f := fun x ↦ F (h x)) (μ := μ.restrict K)
      rw [hsub]; simp
    have heq_re (N : ℕ) : (eigMeanℂ Fc (A N)).re = eigMean F (A N) := by
      rw [eigMeanℂ_def, eigMean_def, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
        multiset_map_sum_re, Multiset.map_map]
      rfl
    rw [← hlim_re]
    exact hc.congr fun N ↦ heq_re N

/-- **Singular-value distribution** `{A_N} ~_σ (h, K)`: for every compactly supported continuous
function `F ∈ C_c(ℝ, ℝ)`, `(d_N)⁻¹ ∑_i F(σ_i(A_N)) → (μ K)⁻¹ ∫_K F(|h x|) ∂μ`. -/
def HasSingularValueDistrib {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Set Ω) (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (h : Ω → ℂ) : Prop :=
  0 < μ K ∧ μ K < ⊤ ∧ AEStronglyMeasurable h (μ.restrict K) ∧
    ∀ F : C_c(ℝ, ℝ), Tendsto (fun N ↦ svMean F (A N)) atTop
      (𝓝 ((μ.real K)⁻¹ * ∫ x in K, F ‖h x‖ ∂μ))

theorem hasSingularValueDistrib_def {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Set Ω) (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (h : Ω → ℂ) :
    HasSingularValueDistrib μ K d A h ↔
      0 < μ K ∧ μ K < ⊤ ∧ AEStronglyMeasurable h (μ.restrict K) ∧
        ∀ F : C_c(ℝ, ℝ), Tendsto (fun N ↦ svMean F (A N)) atTop
          (𝓝 ((μ.real K)⁻¹ * ∫ x in K, F ‖h x‖ ∂μ)) :=
  Iff.rfl

/-- Canonical **zero-distributed** eigenvalue predicate (`h ≡ 0` on `[0, 1]`). -/
def IsZeroEigenvalueDistrib {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) : Prop :=
  HasEigenvalueDistrib volume (Set.Icc (0 : ℝ) 1) d A (fun _ ↦ 0)

theorem isZeroEigenvalueDistrib_def {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsZeroEigenvalueDistrib d A ↔
      HasEigenvalueDistrib volume (Set.Icc (0 : ℝ) 1) d A (fun _ ↦ 0) :=
  Iff.rfl

/-- Canonical **zero-distributed** singular-value predicate (`{A_N} ~_σ 0`). -/
def IsZeroSingularValueDistrib {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) : Prop :=
  HasSingularValueDistrib volume (Set.Icc (0 : ℝ) 1) d A (fun _ ↦ 0)

theorem isZeroSingularValueDistrib_def {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsZeroSingularValueDistrib d A ↔
      HasSingularValueDistrib volume (Set.Icc (0 : ℝ) 1) d A (fun _ ↦ 0) :=
  Iff.rfl

private lemma volume_Icc_zero_one_props :
    (0 : ℝ≥0∞) < volume (Set.Icc (0 : ℝ) 1) ∧ volume (Set.Icc (0 : ℝ) 1) < ⊤ ∧
      volume.real (Set.Icc (0 : ℝ) 1) = 1 :=
  ⟨by rw [Real.volume_Icc]; norm_num, by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top,
    by simp [Measure.real, Real.volume_Icc]⟩

/-- Simplification of the constant-zero limit integral on `[0, 1]`. -/
theorem isZeroSingularValueDistrib_iff {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsZeroSingularValueDistrib d A ↔
      ∀ F : C_c(ℝ, ℝ), Tendsto (fun N ↦ svMean F (A N)) atTop (𝓝 (F 0)) := by
  rw [isZeroSingularValueDistrib_def, hasSingularValueDistrib_def]
  obtain ⟨hpos, htop, hreal⟩ := volume_Icc_zero_one_props
  have hlim (F : C_c(ℝ, ℝ)) :
      (volume.real (Set.Icc (0 : ℝ) 1))⁻¹ * ∫ _x in Set.Icc (0 : ℝ) 1, F ‖(0 : ℂ)‖ ∂volume =
        F 0 := by rw [hreal]; simp [Measure.real, Real.volume_Icc]
  exact ⟨fun ⟨_, _, _, hF⟩ F ↦ by simpa [hlim F] using hF F,
    fun hF ↦ ⟨hpos, htop, aestronglyMeasurable_const, fun F ↦ by simpa [hlim F] using hF F⟩⟩

/-- Simplification of the constant-zero eigenvalue limit integral on `[0, 1]`. -/
theorem isZeroEigenvalueDistrib_iff {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsZeroEigenvalueDistrib d A ↔
      ∀ F : C_c(ℂ, ℝ), Tendsto (fun N ↦ eigMean F (A N)) atTop (𝓝 (F 0)) := by
  rw [isZeroEigenvalueDistrib_def, hasEigenvalueDistrib_def]
  obtain ⟨hpos, htop, hreal⟩ := volume_Icc_zero_one_props
  have hlim (F : C_c(ℂ, ℝ)) :
      (volume.real (Set.Icc (0 : ℝ) 1))⁻¹ * ∫ _x in Set.Icc (0 : ℝ) 1, F 0 ∂volume = F 0 := by
    rw [hreal]; simp [Measure.real, Real.volume_Icc]
  exact ⟨fun ⟨_, _, _, hF⟩ F ↦ by simpa [hlim F] using hF F,
    fun hF ↦ ⟨hpos, htop, aestronglyMeasurable_const, fun F ↦ by simpa [hlim F] using hF F⟩⟩

end Distributions

/-! ### 3. Sparsely Unbounded and Sparsely Vanishing Matrix Sequences -/

section Sparsely

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Number of singular values of `M` strictly exceeding `R`. -/
def singularValueCountGt {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) : ℕ :=
  #{i : Fin n | R < M.toEuclideanLin.singularValues i}

/-- Number of singular values of `M` strictly smaller than `R`. -/
def singularValueCountLt {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) : ℕ :=
  #{i : Fin n | M.toEuclideanLin.singularValues i < R}

theorem singularValueCountGt_def {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) :
    singularValueCountGt M R = #{i : Fin n | R < M.toEuclideanLin.singularValues i} := rfl

theorem singularValueCountLt_def {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) :
    singularValueCountLt M R = #{i : Fin n | M.toEuclideanLin.singularValues i < R} := rfl

@[simp]
theorem singularValueCountGt_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) :
    singularValueCountGt Mᴴ R = singularValueCountGt M R := by
  simp only [singularValueCountGt_def]
  congr 1; ext i
  rw [Finset.mem_filter, Finset.mem_filter, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

@[simp]
theorem singularValueCountLt_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) :
    singularValueCountLt Mᴴ R = singularValueCountLt M R := by
  simp only [singularValueCountLt_def]
  congr 1; ext i
  rw [Finset.mem_filter, Finset.mem_filter, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- **Sparsely unbounded (s.u.)** matrix sequence: the fraction of singular values exceeding `M`
is bounded for `N ≥ n_M` by `r M → 0` as `M → ∞`. -/
def IsSparselyUnbounded (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) : Prop :=
  ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ M : ℝ, 0 < M → ∃ n_M : ℕ, ∀ N ≥ n_M,
      (singularValueCountGt (A N) M : ℝ) / (d N : ℝ) ≤ r M

theorem isSparselyUnbounded_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsSparselyUnbounded d A ↔
      ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ M : ℝ, 0 < M → ∃ n_M : ℕ, ∀ N ≥ n_M,
          (singularValueCountGt (A N) M : ℝ) / (d N : ℝ) ≤ r M :=
  Iff.rfl

/-- **Sparsely vanishing (s.v.)** matrix sequence: the fraction of singular values below `1 / M`
is bounded for `N ≥ n_M` by `r M → 0` as `M → ∞`. -/
def IsSparselyVanishing (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) : Prop :=
  ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ M : ℝ, 0 < M → ∃ n_M : ℕ, ∀ N ≥ n_M,
      (singularValueCountLt (A N) (1 / M) : ℝ) / (d N : ℝ) ≤ r M

theorem isSparselyVanishing_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsSparselyVanishing d A ↔
      ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ M : ℝ, 0 < M → ∃ n_M : ℕ, ∀ N ≥ n_M,
          (singularValueCountLt (A N) (1 / M) : ℝ) / (d N : ℝ) ≤ r M :=
  Iff.rfl

end Sparsely

/-! ### 4. Strong and Weak Spectral Clustering -/

section ClusteringDefs

variable {𝕜 : Type*}

attribute [local instance] Classical.propDecidable

/-- Number of complex eigenvalues of `M` outside the open disk `B(s, ε)`. -/
def eigenvalueCountOut [CommRing 𝕜] [Algebra 𝕜 ℂ] {n : ℕ} (s : ℂ) (ε : ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) : ℕ :=
  (eigenvalueMultiset M).countP fun z ↦ ¬ dist z s < ε

/-- Number of complex eigenvalues of `M` outside the `ε`-neighborhood `⋃ s ∈ S, B(s, ε)`. -/
def eigenvalueCountOutSet [CommRing 𝕜] [Algebra 𝕜 ℂ] {n : ℕ} (S : Set ℂ) (ε : ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) : ℕ :=
  (eigenvalueMultiset M).countP fun z ↦ ¬ ∃ s ∈ S, dist z s < ε

/-- Number of singular values of `M` outside the open ball `B(s, ε)`. -/
def singularValueCountOut [RCLike 𝕜] {n : ℕ} (s ε : ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) : ℕ :=
  #{i : Fin n | ¬ dist (M.toEuclideanLin.singularValues i) s < ε}

/-- Number of singular values of `M` outside the `ε`-neighborhood `⋃ s ∈ S, B(s, ε)`. -/
def singularValueCountOutSet [RCLike 𝕜] {n : ℕ} (S : Set ℝ) (ε : ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) : ℕ :=
  #{i : Fin n | ¬ ∃ s ∈ S, dist (M.toEuclideanLin.singularValues i) s < ε}

section CountAPI

variable [CommRing 𝕜] [Algebra 𝕜 ℂ] {n : ℕ}

theorem eigenvalueCountOut_def (s : ℂ) (ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    eigenvalueCountOut s ε M = (eigenvalueMultiset M).countP fun z ↦ ¬ dist z s < ε := rfl

theorem eigenvalueCountOutSet_def (S : Set ℂ) (ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    eigenvalueCountOutSet S ε M =
      (eigenvalueMultiset M).countP fun z ↦ ¬ ∃ s ∈ S, dist z s < ε := rfl

@[simp]
theorem eigenvalueCountOutSet_singleton (s : ℂ) (ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    eigenvalueCountOutSet {s} ε M = eigenvalueCountOut s ε M := by
  simp [eigenvalueCountOutSet_def, eigenvalueCountOut_def]

theorem eigenvalueCountOut_le (s : ℂ) (ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    eigenvalueCountOut s ε M ≤ n := by
  rw [eigenvalueCountOut_def]
  exact (Multiset.countP_le_card _ _).trans_eq (by simp [card_eigenvalueMultiset])

theorem eigenvalueCountOut_conj (s : ℂ) (ε : ℝ) (P : GL (Fin n) 𝕜) (M : Matrix (Fin n) (Fin n) 𝕜) :
    eigenvalueCountOut s ε ((P : Matrix (Fin n) (Fin n) 𝕜) * M *
      ((P⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)) = eigenvalueCountOut s ε M := by
  rw [eigenvalueCountOut_def, eigenvalueCountOut_def, eigenvalueMultiset_conj]

/-- **Strong eigenvalue clustering at a point `s : ℂ`**: for every `ε > 0`, the number of
eigenvalues outside `B(s, ε)` is uniformly bounded for large `N`. -/
def IsStrongEigenvalueCluster (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (s : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ᶠ N in atTop, eigenvalueCountOut s ε (A N) ≤ q

/-- **Weak eigenvalue clustering at a point `s : ℂ`**: for every `ε > 0`, the fraction of
eigenvalues outside `B(s, ε)` tends to `0`. -/
def IsWeakEigenvalueCluster (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (s : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ (eigenvalueCountOut s ε (A N) : ℝ) / (d N : ℝ)) atTop (𝓝 0)

/-- **Strong eigenvalue clustering at a nonempty closed set `S : Set ℂ`**. -/
def IsStrongEigenvalueClusterSet (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (S : Set ℂ) : Prop :=
  S.Nonempty ∧ IsClosed S ∧
    ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ᶠ N in atTop, eigenvalueCountOutSet S ε (A N) ≤ q

/-- **Weak eigenvalue clustering at a nonempty closed set `S : Set ℂ`**. -/
def IsWeakEigenvalueClusterSet (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (S : Set ℂ) : Prop :=
  S.Nonempty ∧ IsClosed S ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ (eigenvalueCountOutSet S ε (A N) : ℝ) / (d N : ℝ)) atTop (𝓝 0)

theorem isStrongEigenvalueCluster_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (s : ℂ) :
    IsStrongEigenvalueCluster d A s ↔
      ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ᶠ N in atTop, eigenvalueCountOut s ε (A N) ≤ q := Iff.rfl

theorem isWeakEigenvalueCluster_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (s : ℂ) :
    IsWeakEigenvalueCluster d A s ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N ↦ (eigenvalueCountOut s ε (A N) : ℝ) / (d N : ℝ)) atTop (𝓝 0) := Iff.rfl

theorem isStrongEigenvalueClusterSet_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (S : Set ℂ) :
    IsStrongEigenvalueClusterSet d A S ↔
      S.Nonempty ∧ IsClosed S ∧
        ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ᶠ N in atTop, eigenvalueCountOutSet S ε (A N) ≤ q := Iff.rfl

theorem isWeakEigenvalueClusterSet_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (S : Set ℂ) :
    IsWeakEigenvalueClusterSet d A S ↔
      S.Nonempty ∧ IsClosed S ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun N ↦ (eigenvalueCountOutSet S ε (A N) : ℝ) / (d N : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

private lemma exists_forall_le_iff_eventually {d c : ℕ → ℕ} (hle : ∀ N, c N ≤ d N) :
    (∃ q : ℕ, ∀ᶠ N in atTop, c N ≤ q) ↔ ∃ q : ℕ, ∀ N, c N ≤ q := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨q, Eventually.of_forall hq⟩⟩
  obtain ⟨N₀, hq⟩ := eventually_atTop.mp hq
  refine ⟨max q ((Finset.range N₀).sup d), fun N ↦ ?_⟩
  by_cases hN : N₀ ≤ N
  · exact (hq N hN).trans (le_max_left _ _)
  · exact ((hle N).trans (Finset.le_sup (f := d) (Finset.mem_range.mpr (not_le.mp hN)))).trans
      (le_max_right _ _)

private lemma tendsto_div_zero_of_eventually_le {d c : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {q : ℕ} (hq : ∀ᶠ N in atTop, c N ≤ q) :
    Tendsto (fun N ↦ (c N : ℝ) / (d N : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (hq.mono fun _ hN ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hN) (Nat.cast_nonneg _)) ?_
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (q : ℝ))).mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd))

theorem isStrongEigenvalueCluster_iff_forall {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {s : ℂ} :
    IsStrongEigenvalueCluster d A s ↔
      ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ N, eigenvalueCountOut s ε (A N) ≤ q :=
  forall₂_congr fun ε _ ↦ exists_forall_le_iff_eventually fun N ↦ eigenvalueCountOut_le s ε (A N)

theorem IsStrongEigenvalueCluster.isWeakEigenvalueCluster {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {s : ℂ}
    (hd : Tendsto d atTop atTop) (h : IsStrongEigenvalueCluster d A s) :
    IsWeakEigenvalueCluster d A s := fun ε hε ↦
  let ⟨_, hq⟩ := h ε hε; tendsto_div_zero_of_eventually_le hd hq

@[simp]
theorem isStrongEigenvalueClusterSet_singleton {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {s : ℂ} :
    IsStrongEigenvalueClusterSet d A {s} ↔ IsStrongEigenvalueCluster d A s := by
  simp [IsStrongEigenvalueClusterSet, IsStrongEigenvalueCluster]

@[simp]
theorem isWeakEigenvalueClusterSet_singleton {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {s : ℂ} :
    IsWeakEigenvalueClusterSet d A {s} ↔ IsWeakEigenvalueCluster d A s := by
  simp [IsWeakEigenvalueClusterSet, IsWeakEigenvalueCluster]

end CountAPI

section SingularCountAPI

variable [RCLike 𝕜] {n : ℕ}

theorem singularValueCountOut_def (s ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    singularValueCountOut s ε M =
      #{i : Fin n | ¬ dist (M.toEuclideanLin.singularValues i) s < ε} := rfl

theorem singularValueCountOutSet_def (S : Set ℝ) (ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    singularValueCountOutSet S ε M =
      #{i : Fin n | ¬ ∃ s ∈ S, dist (M.toEuclideanLin.singularValues i) s < ε} := rfl

@[simp]
theorem singularValueCountOutSet_singleton (s ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    singularValueCountOutSet {s} ε M = singularValueCountOut s ε M := by
  simp [singularValueCountOutSet_def, singularValueCountOut_def]

theorem singularValueCountOut_le (s ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    singularValueCountOut s ε M ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

@[simp]
theorem singularValueCountOut_zero_eq_gt (ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    singularValueCountOut 0 ε M = #{i : Fin n | ε ≤ M.toEuclideanLin.singularValues i} := by
  rw [singularValueCountOut_def]; congr 1; ext i
  rw [Finset.mem_filter, Finset.mem_filter, Real.dist_eq, sub_zero,
    abs_of_nonneg (M.toEuclideanLin.singularValues_nonneg i), not_lt]

/-- **Strong singular-value clustering at `s : ℝ`**: for every `ε > 0`, the number of singular
values outside `(s - ε, s + ε)` is uniformly bounded for large `N`. -/
def IsStrongSingularValueCluster (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ᶠ N in atTop, singularValueCountOut s ε (A N) ≤ q

/-- **Weak singular-value clustering at `s : ℝ`**. -/
def IsWeakSingularValueCluster (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun N ↦ (singularValueCountOut s ε (A N) : ℝ) / (d N : ℝ)) atTop (𝓝 0)

/-- **Strong singular-value clustering at a nonempty closed set `S : Set ℝ`**. -/
def IsStrongSingularValueClusterSet (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (S : Set ℝ) : Prop :=
  S.Nonempty ∧ IsClosed S ∧
    ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ᶠ N in atTop, singularValueCountOutSet S ε (A N) ≤ q

/-- **Weak singular-value clustering at a nonempty closed set `S : Set ℝ`**. -/
def IsWeakSingularValueClusterSet (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (S : Set ℝ) : Prop :=
  S.Nonempty ∧ IsClosed S ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ (singularValueCountOutSet S ε (A N) : ℝ) / (d N : ℝ)) atTop (𝓝 0)

theorem isStrongSingularValueCluster_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (s : ℝ) :
    IsStrongSingularValueCluster d A s ↔
      ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ᶠ N in atTop, singularValueCountOut s ε (A N) ≤ q := Iff.rfl

theorem isWeakSingularValueCluster_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (s : ℝ) :
    IsWeakSingularValueCluster d A s ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N ↦ (singularValueCountOut s ε (A N) : ℝ) / (d N : ℝ)) atTop (𝓝 0) := Iff.rfl

theorem isStrongSingularValueClusterSet_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (S : Set ℝ) :
    IsStrongSingularValueClusterSet d A S ↔
      S.Nonempty ∧ IsClosed S ∧
        ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ᶠ N in atTop, singularValueCountOutSet S ε (A N) ≤ q := Iff.rfl

theorem isWeakSingularValueClusterSet_def (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜)
    (S : Set ℝ) :
    IsWeakSingularValueClusterSet d A S ↔
      S.Nonempty ∧ IsClosed S ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun N ↦ (singularValueCountOutSet S ε (A N) : ℝ) / (d N : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

theorem isStrongSingularValueCluster_iff_forall {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {s : ℝ} :
    IsStrongSingularValueCluster d A s ↔
      ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ N, singularValueCountOut s ε (A N) ≤ q :=
  forall₂_congr fun ε _ ↦
    exists_forall_le_iff_eventually fun N ↦ singularValueCountOut_le s ε (A N)

theorem IsStrongSingularValueCluster.isWeakSingularValueCluster {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {s : ℝ}
    (hd : Tendsto d atTop atTop) (h : IsStrongSingularValueCluster d A s) :
    IsWeakSingularValueCluster d A s := fun ε hε ↦
  let ⟨_, hq⟩ := h ε hε; tendsto_div_zero_of_eventually_le hd hq

@[simp]
theorem isStrongSingularValueClusterSet_singleton {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {s : ℝ} :
    IsStrongSingularValueClusterSet d A {s} ↔ IsStrongSingularValueCluster d A s := by
  simp [IsStrongSingularValueClusterSet, IsStrongSingularValueCluster]

@[simp]
theorem isWeakSingularValueClusterSet_singleton {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {s : ℝ} :
    IsWeakSingularValueClusterSet d A {s} ↔ IsWeakSingularValueCluster d A s := by
  simp [IsWeakSingularValueClusterSet, IsWeakSingularValueCluster]

end SingularCountAPI

end ClusteringDefs

end Matrix

/-! ### 5. Explicit Tent Cutoffs and Zero-Distribution Equivalence -/

namespace CompactlySupportedContinuousMap

/-- Explicit compactly supported piecewise-linear tent function on a normed space `E`,
taking value `1` at `c`, supported inside `Metric.closedBall c ε`, and satisfying `0 ≤ · ≤ 1`. -/
def tentMap {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (c : E) {ε : ℝ} (hε : 0 < ε) :
    C_c(E, ℝ) where
  toFun x := max 0 (1 - dist x c / ε)
  continuous_toFun := continuous_const.max (continuous_const.sub ((continuous_dist.comp
    (continuous_id.prodMk continuous_const)).div_const ε))
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c ε) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; rw [Metric.mem_closedBall]
    by_contra! hlt
    exact hx (max_eq_left (sub_nonpos.mpr ((one_le_div hε).mpr hlt.le)))

@[simp]
theorem tentMap_apply {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (c : E) {ε : ℝ} (hε : 0 < ε) (x : E) : tentMap c hε x = max 0 (1 - dist x c / ε) := rfl

theorem tentMap_nonneg {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (c : E) {ε : ℝ} (hε : 0 < ε) (x : E) : 0 ≤ tentMap c hε x := le_max_left _ _

theorem tentMap_le_one {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (c : E) {ε : ℝ} (hε : 0 < ε) (x : E) : tentMap c hε x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hε.le))

theorem tentMap_self {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (c : E) {ε : ℝ} (hε : 0 < ε) : tentMap c hε c = 1 := by simp [tentMap_apply]

theorem tentMap_eq_zero_of_le_dist {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (c : E) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ε ≤ dist x c) : tentMap c hε x = 0 := by
  rw [tentMap_apply, max_eq_left (sub_nonpos.mpr ((one_le_div hε).mpr hx))]

end CompactlySupportedContinuousMap

namespace Matrix

section ZeroDistribEquiv

open CompactlySupportedContinuousMap
  (tentMap tentMap_le_one tentMap_self tentMap_eq_zero_of_le_dist)

private lemma svMean_fin {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (F : ℝ → ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    svMean F M = (∑ i : Fin n, F (M.toEuclideanLin.singularValues i)) / (n : ℝ) := by
  rw [svMean_def]; congr 1
  · exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun i ↦ by simp
  · rw [Fintype.card_fin]

/-- A matrix sequence is zero-distributed in the singular value sense (`{A_N} ~_σ 0`) if and
only if it is weakly clustered at `0` in singular values (assuming `d N → ∞`). -/
theorem isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsZeroSingularValueDistrib d A ↔ IsWeakSingularValueCluster d A 0 := by
  rw [isZeroSingularValueDistrib_iff]; constructor
  · intro hF ε hε
    let g := tentMap (0 : ℝ) hε
    have hg := hF g; rw [tentMap_self] at hg
    have hbound (N : ℕ) (hdN : 0 < d N) :
        (singularValueCountOut 0 ε (A N) : ℝ) / (d N : ℝ) ≤ 1 - svMean g (A N) := by
      have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr hdN
      rw [le_sub_iff_add_le, svMean_fin, singularValueCountOut_def]
      have hone : (1 : ℝ) = (∑ _i : Fin (d N), (1 : ℝ)) / (d N : ℝ) := by simp [div_self hd_pos.ne']
      have hcard :
          (#{i : Fin (d N) | ¬ dist ((A N).toEuclideanLin.singularValues i) 0 < ε} : ℝ) =
            ∑ i : Fin (d N),
              if ¬ dist ((A N).toEuclideanLin.singularValues i) 0 < ε then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [hcard, ← add_div]
      calc ((∑ i : Fin (d N),
              if ¬ dist ((A N).toEuclideanLin.singularValues i) 0 < ε then (1 : ℝ) else 0) +
              ∑ i : Fin (d N), g ((A N).toEuclideanLin.singularValues i)) / (d N : ℝ)
          = (∑ i : Fin (d N),
              ((if ¬ dist ((A N).toEuclideanLin.singularValues i) 0 < ε then (1 : ℝ) else 0) +
                g ((A N).toEuclideanLin.singularValues i))) / (d N : ℝ) := by
              rw [Finset.sum_add_distrib]
        _ ≤ (∑ _i : Fin (d N), (1 : ℝ)) / (d N : ℝ) := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hd_pos.le
              split_ifs with hi
              · rw [zero_add]; exact tentMap_le_one _ _ _
              · rw [tentMap_eq_zero_of_le_dist _ hε (not_lt.mp hi), add_zero]
        _ = 1 := hone.symm
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (g := fun N ↦ 1 - svMean g (A N)) ?_ ?_
    · filter_upwards [hd.eventually_gt_atTop 0] with N hdN; exact hbound N hdN
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hg
  · intro hw F; rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨ε, hε, hmem⟩ := Metric.continuousAt_iff.mp F.continuous.continuousAt (δ / 2)
      (half_pos hδ)
    have hF_near : ∀ x : ℝ, dist x 0 < ε → |F x - F 0| < δ / 2 :=
      fun x hx ↦ by simpa [Real.dist_eq] using hmem hx
    let B : ℝ := ‖F.toBoundedContinuousFunction‖ + |F 0| + 1
    have hB_pos : 0 < B := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hw ε hε)) (δ / (2 * B)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := (hd.eventually_gt_atTop 0).exists_forall_of_atTop
    refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
    have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (hN₁ N ((le_max_right _ _).trans hN))
    have hfrac : (singularValueCountOut 0 ε (A N) : ℝ) / (d N : ℝ) < δ / (2 * B) := by
      simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd_pos.le)] using
        hN₀ N ((le_max_left _ _).trans hN)
    have hdiff : |svMean F (A N) - F 0| ≤
        (δ / 2) + B * ((singularValueCountOut 0 ε (A N) : ℝ) / (d N : ℝ)) := by
      rw [svMean_fin]
      have hF0 : F 0 = (∑ _i : Fin (d N), F 0) / (d N : ℝ) := by simp [hd_pos.ne']
      conv_lhs => rw [hF0, ← sub_div, ← Finset.sum_sub_distrib]
      rw [abs_div, abs_of_pos (hd_pos : (0 : ℝ) < d N), div_le_iff₀ hd_pos]
      calc |∑ i : Fin (d N), (F ((A N).toEuclideanLin.singularValues i) - F 0)|
          ≤ ∑ i : Fin (d N), |F ((A N).toEuclideanLin.singularValues i) - F 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (d N), (δ / 2 +
              if ¬ dist ((A N).toEuclideanLin.singularValues i) 0 < ε then B else 0) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hi
            · rw [add_zero]; exact (hF_near _ hi).le
            · calc |F ((A N).toEuclideanLin.singularValues i) - F 0|
                  ≤ |F ((A N).toEuclideanLin.singularValues i)| + |F 0| := abs_sub _ _
                _ ≤ ‖F.toBoundedContinuousFunction‖ + |F 0| := by
                    gcongr
                    simpa [Real.norm_eq_abs] using F.toBoundedContinuousFunction.norm_coe_le_norm _
                _ ≤ δ / 2 + B := by
                    linarith [hδ, show B = ‖F.toBoundedContinuousFunction‖ + |F 0| + 1 by rfl]
        _ = (δ / 2) * (d N : ℝ) + B * (singularValueCountOut 0 ε (A N) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_comm (d N : ℝ) (δ / 2), singularValueCountOut_def]
            congr 1; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, mul_comm]
        _ = (δ / 2 + B * ((singularValueCountOut 0 ε (A N) : ℝ) / (d N : ℝ))) * (d N : ℝ) := by
            field_simp [hd_pos.ne']
    rw [Real.dist_eq]
    have hlt : δ / 2 + B * ((singularValueCountOut 0 ε (A N) : ℝ) / (d N : ℝ)) < δ := by
      have hm := mul_lt_mul_of_pos_left hfrac hB_pos
      have heq : B * (δ / (2 * B)) = δ / 2 := by field_simp [hB_pos.ne']
      linarith
    exact hdiff.trans_lt hlt

end ZeroDistribEquiv

end Matrix
