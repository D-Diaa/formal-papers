/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.PartitionFn
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Haar-Orthogonal Spectral Reconstruction and Uniform First-Row Law for the GOE

This module establishes the Haar-orthogonal spectral decomposition of the unscaled real symmetric
GOE matrix (`ProbabilityTheory.unscaledGoeMatrixReal m` under
`ProbabilityTheory.gaussianMatrixMeasure m`):
$$
  G \stackrel{d}{=} U^T \mathrm{diag}(\lambda_1, \dots, \lambda_m) U
  \stackrel{d}{=} U \mathrm{diag}(\lambda_1, \dots, \lambda_m) U^T,
$$
where `U` is distributed according to the normalized Haar probability measure
`TauCeti.haarProb (Matrix.orthogonalGroup (Fin m) ℝ)` independently of the ordered GOE
eigenvalues `λ = ProbabilityTheory.goeUnscaledOrderedEigenvalues m g`, and proves that the
first row `ProbabilityTheory.orthogonalGroupFirstRow m hm U` of `U` has the exact uniform
surface law `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))` on `S^{m - 1}`
and is independent of the eigenvalues `λ`.

## Main declarations

* `ProbabilityTheory.realSymEigenvalues`, `ProbabilityTheory.realSymEigenvalues_congr`,
  `ProbabilityTheory.realSymEigenvalues_unscaledGoeMatrixReal`,
  `ProbabilityTheory.realSymEigenvalues_conj_orthogonal`,
  `ProbabilityTheory.realSymEigenvalues_diagonal_of_antitone`,
  `ProbabilityTheory.exists_orthogonal_diag_realSymEigenvalues`: ordered eigenvalues of real
  symmetric matrices, orthogonal conjugation invariance, congruence with `unscaledGoeMatrixReal`,
  and orthogonal diagonalization in decreasing eigenvalue order.
* `ProbabilityTheory.orthogonalGroupFirstRow`,
  `ProbabilityTheory.map_orthogonalGroupFirstRow_haarProb`,
  `ProbabilityTheory.mulVec_orthogonalGroupFirstRow_of_conj_diagonal`,
  `ProbabilityTheory.rankOne_conj_diagonal_apply`,
  `ProbabilityTheory.diag_sub_rankOne_eq_conj_diagonal_tail`: first-row map `O(m) → S^{m - 1}`,
  its pushforward under `TauCeti.haarProb` to `uniformSphereMeasure`, and rank-one first-row
  eigenprojection identities.
* `ProbabilityTheory.map_conj_diagonal_haarProb_prod_gaussianMatrixMeasure`,
  `ProbabilityTheory.map_transpose_conj_diagonal_haarProb_prod_gaussianMatrixMeasure`,
  `ProbabilityTheory.map_conj_diagonal_haarProb_prod_eigenvalueLaw`,
  `ProbabilityTheory.map_transpose_conj_diagonal_haarProb_prod_eigenvalueLaw`,
  `ProbabilityTheory.map_orthogonalGroupFirstRow_prod_goeUnscaledOrderedEigenvalues`,
  `ProbabilityTheory.indepFun_orthogonalGroupFirstRow_goeUnscaledOrderedEigenvalues`,
  `ProbabilityTheory.measureReal_unscaledGoeMatrixReal_eq_haar_prod`: Haar-orthogonal spectral
  reconstruction laws, `(u, λ)` independence, and event-probability transfer.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Ordered eigenvalues and orthogonal diagonalization of real symmetric matrices -/

/-- Decreasingly ordered eigenvalues of a real symmetric matrix `A : Matrix (Fin m) (Fin m) ℝ`,
indexed by `Fin m`. -/
def realSymEigenvalues {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian)
    (i : Fin m) : ℝ :=
  hA.eigenvalues₀ (finCongr (Fintype.card_fin m).symm i)

/-- Definitional expansion of `ProbabilityTheory.realSymEigenvalues`. -/
theorem realSymEigenvalues_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian)
    (i : Fin m) :
    realSymEigenvalues A hA i = hA.eigenvalues₀ (finCongr (Fintype.card_fin m).symm i) := (rfl)

/-- `realSymEigenvalues A hA` is nonincreasing (`Antitone`) on `Fin m`. -/
theorem realSymEigenvalues_antitone {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian) :
    Antitone (realSymEigenvalues A hA) := fun _ _ hij ↦
  hA.eigenvalues₀_antitone (Fin.le_def.mpr (by simpa using hij))

/-- Congruence of `realSymEigenvalues` for equal real symmetric matrices (including proof
irrelevance of `IsHermitian`). -/
theorem realSymEigenvalues_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    realSymEigenvalues A hA = realSymEigenvalues B hB := by
  subst hAB
  rfl

/-- `realSymEigenvalues A hA` coincides with the decreasing eigenvalues of the complexification
`A.map Complex.ofReal`. -/
theorem realSymEigenvalues_eq_complex {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian)
    (i : Fin m) :
    realSymEigenvalues A hA i =
      (isHermitian_ofReal_map hA).eigenvalues₀ (finCongr (Fintype.card_fin m).symm i) := by
  rw [realSymEigenvalues_def, eigenvalues₀_map_ofReal hA]

/-- Evaluating `realSymEigenvalues` on `unscaledGoeMatrixReal m g` recovers
`goeUnscaledOrderedEigenvalues m g`. -/
@[simp, grind =]
theorem realSymEigenvalues_unscaledGoeMatrixReal (m : ℕ) (g : Fin m × Fin m → ℝ) :
    realSymEigenvalues (unscaledGoeMatrixReal m g) (isHermitian_unscaledGoeMatrixReal m g) =
      goeUnscaledOrderedEigenvalues m g := by
  funext i
  rw [realSymEigenvalues_def, ← goeUnscaledOrderedEigenvalues_eq_real]

private lemma coe_orthogonalGroup_inv {m : ℕ} (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    ((U⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
      (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- `IsHermitian` for transpose conjugation `Uᵀ * A * U` of a real symmetric matrix `A`. -/
theorem isHermitian_transpose_conj_orthogonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (U : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by
  have h := isHermitian_conj_orthogonal (Q := (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) hA
  simpa [Matrix.transpose_transpose] using h

/-- Orthogonal conjugation `U * A * Uᵀ` preserves `realSymEigenvalues`. -/
theorem realSymEigenvalues_conj_orthogonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    realSymEigenvalues ((U : Matrix (Fin m) (Fin m) ℝ) * A * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ)
        (isHermitian_conj_orthogonal hA) =
      realSymEigenvalues A hA := by
  funext i
  rw [realSymEigenvalues_def, realSymEigenvalues_def, eigenvalues₀_conj_orthogonal hA U.2]

/-- Transpose orthogonal conjugation `Uᵀ * A * U` preserves `realSymEigenvalues`. -/
theorem realSymEigenvalues_transpose_conj_orthogonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    realSymEigenvalues ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (U : Matrix (Fin m) (Fin m) ℝ))
        (isHermitian_transpose_conj_orthogonal hA U) =
      realSymEigenvalues A hA := by
  have hcongr := realSymEigenvalues_congr
    (isHermitian_transpose_conj_orthogonal hA U)
    (isHermitian_conj_orthogonal (Q := ((U⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ)) hA)
    (by rw [coe_orthogonalGroup_inv, Matrix.transpose_transpose])
  exact hcongr.trans (realSymEigenvalues_conj_orthogonal hA U⁻¹)

/-- For any nonincreasing (`Antitone`) vector `d : Fin m → ℝ`,
`realSymEigenvalues (Matrix.diagonal d)` equals `d`. -/
theorem realSymEigenvalues_diagonal_of_antitone {m : ℕ} {d : Fin m → ℝ} (hd : Antitone d) :
    realSymEigenvalues (Matrix.diagonal d) (Matrix.isHermitian_diagonal d) = d := by
  have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  let d₀ : Fin (Fintype.card (Fin m)) → ℝ := fun k ↦ d (finCongr (Fintype.card_fin m) k)
  have hd₀ : Antitone d₀ := fun i j hij ↦ hd (Fin.le_def.mpr (by simpa using hij))
  have hroots : (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hmap : Multiset.map d Finset.univ.val = Multiset.map d₀ Finset.univ.val := by
    let e : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm
    have h1 :
        Multiset.map d Finset.univ.val = Multiset.map d₀ (Multiset.map e Finset.univ.val) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ ↦ ?_
      simp [d₀, e]
    rw [h1]
    exact congrArg (Multiset.map d₀) (congrArg Finset.val (Finset.map_univ_equiv e))
  have hsort : List.ofFn hD.eigenvalues₀ = List.ofFn d₀ := by
    rw [← hD.sort_roots_charpoly_eq_eigenvalues₀, hroots, hmap, Multiset.map_map,
      show (RCLike.re ∘ d₀) = d₀ from rfl, Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hd₀.sortedGE_ofFn)
  have hev₀ : hD.eigenvalues₀ = d₀ := List.ofFn_inj.mp hsort
  funext i
  rw [realSymEigenvalues_def, hev₀]
  simp [d₀]

/-- Evaluating `realSymEigenvalues` on `Uᵀ * diagonal d * U` for `Antitone d` returns `d`. -/
theorem realSymEigenvalues_transpose_conj_diagonal {m : ℕ}
    (U : Matrix.orthogonalGroup (Fin m) ℝ) {d : Fin m → ℝ} (hd : Antitone d) :
    realSymEigenvalues
        ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Matrix.diagonal d * (U : Matrix (Fin m) (Fin m) ℝ))
        (isHermitian_transpose_conj_orthogonal (Matrix.isHermitian_diagonal d) U) = d := by
  rw [realSymEigenvalues_transpose_conj_orthogonal (Matrix.isHermitian_diagonal d) U,
    realSymEigenvalues_diagonal_of_antitone hd]

private lemma permMatrix_apply_real {m : ℕ} (σ : Equiv.Perm (Fin m)) (a b : Fin m) :
    (σ.permMatrix ℝ) a b = if σ a = b then 1 else 0 := by
  have h := congrFun (Matrix.permMatrix_mulVec (R := ℝ) (σ := σ) (v := Pi.single b 1)) a
  simp [Pi.single_apply, eq_comm] at h ⊢

private lemma permMatrix_mul_diagonal_mul_transpose {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m → ℝ) :
    (σ⁻¹.permMatrix ℝ) * Matrix.diagonal (fun k ↦ d (σ k)) * (σ⁻¹.permMatrix ℝ)ᵀ =
      Matrix.diagonal d := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum :
      ∑ k : Fin m, ((σ⁻¹.permMatrix ℝ * Matrix.diagonal fun k ↦ d (σ k)) i k) *
          (σ⁻¹.permMatrix ℝ)ᵀ k j =
        ∑ k : Fin m, (σ⁻¹.permMatrix ℝ) i k * d (σ k) * (σ⁻¹.permMatrix ℝ) j k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hsum, Finset.sum_eq_single (σ⁻¹ i)]
  · rw [permMatrix_apply_real, permMatrix_apply_real]
    simp only [↓reduceIte, one_mul]
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : σ⁻¹ j ≠ σ⁻¹ i := fun h ↦ hij (σ⁻¹.injective h).symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      simp [hij]
  · intro k _ hki
    rw [permMatrix_apply_real, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki]
    simp
  · intro hi
    exact absurd (Finset.mem_univ _) hi

/-- Every real symmetric matrix `A` is orthogonally diagonalizable as `V * diagonal λ * Vᵀ`
with `λ = realSymEigenvalues A hA` in nonincreasing order. -/
theorem exists_orthogonal_diag_realSymEigenvalues {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsHermitian) :
    ∃ V : Matrix.orthogonalGroup (Fin m) ℝ,
      A = (V : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (realSymEigenvalues A hA) *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  let σ : Equiv.Perm (Fin m) :=
    (finCongr (Fintype.card_fin m).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
  have hlam : (fun k ↦ hA.eigenvalues (σ k)) = realSymEigenvalues A hA := by
    funext k
    dsimp only [σ, Equiv.trans_apply]
    rw [hA.eigenvalues_apply_equivOfCardEq, realSymEigenvalues_def]
  let P : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨σ⁻¹.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⁻¹⟩
  let V : Matrix.orthogonalGroup (Fin m) ℝ := hA.eigenvectorUnitary * P
  refine ⟨V, ?_⟩
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
  have hdiag :
      (P : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (realSymEigenvalues A hA) *
          (P : Matrix (Fin m) (Fin m) ℝ)ᵀ =
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    rw [← hlam]
    simpa [P, RCLike.ofReal_real_eq_id] using
      permMatrix_mul_diagonal_mul_transpose σ hA.eigenvalues
  have hV_coe : (V : Matrix (Fin m) (Fin m) ℝ) =
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * (P : Matrix (Fin m) (Fin m) ℝ) := rfl
  rw [hV_coe, Matrix.transpose_mul]
  calc
    A = (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := hspec
    _ = (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          ((P : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (realSymEigenvalues A hA) *
            (P : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
          (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by rw [hdiag]
    _ = ((hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * (P : Matrix (Fin m) (Fin m) ℝ)) *
          Matrix.diagonal (realSymEigenvalues A hA) *
          ((P : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ) := by
          simp only [Matrix.mul_assoc]

/-- Transpose form of orthogonal diagonalization: `A = Vᵀ * diagonal (realSymEigenvalues A hA) * V`
for some `V ∈ O(m)`. -/
theorem exists_orthogonal_transpose_diag_realSymEigenvalues {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsHermitian) :
    ∃ V : Matrix.orthogonalGroup (Fin m) ℝ,
      A = (V : Matrix (Fin m) (Fin m) ℝ)ᵀ * Matrix.diagonal (realSymEigenvalues A hA) *
        (V : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨W, hW⟩ := exists_orthogonal_diag_realSymEigenvalues A hA
  refine ⟨W⁻¹, ?_⟩
  rw [coe_orthogonalGroup_inv, Matrix.transpose_transpose]
  exact hW

/-! ### First-row map on `O(m)` and its uniform sphere law under `haarProb` -/

/-- First-row map `O(m) → S^{m - 1}` sending an orthogonal matrix `U` to its first row
`j ↦ U_{0, j}` as a unit vector in `EuclideanSpace ℝ (Fin m)`. -/
def orthogonalGroupFirstRow (m : ℕ) (hm : 1 ≤ m) (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
  ⟨WithLp.toLp 2 (fun j : Fin m ↦ (U : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ j), by
    rw [mem_sphere_zero_iff_norm]
    have hsq :
        ‖(WithLp.toLp 2 (fun j : Fin m ↦ (U : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ j) :
          EuclideanSpace ℝ (Fin m))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hU := congr_fun (congr_fun
        ((Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp U.2) ⟨0, hm⟩) ⟨0, hm⟩
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        Real.norm_eq_abs, sq_abs, sq] using hU
    nlinarith [norm_nonneg (WithLp.toLp 2
      (fun j : Fin m ↦ (U : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ j))]⟩

/-- Definitional expansion of `ProbabilityTheory.orthogonalGroupFirstRow` as a vector in
`EuclideanSpace ℝ (Fin m)`. -/
theorem orthogonalGroupFirstRow_def (m : ℕ) (hm : 1 ≤ m)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    (orthogonalGroupFirstRow m hm U : EuclideanSpace ℝ (Fin m)) =
      WithLp.toLp 2 (fun j : Fin m ↦ (U : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ j) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.orthogonalGroupFirstRow`. -/
@[simp, grind =]
theorem orthogonalGroupFirstRow_apply (m : ℕ) (hm : 1 ≤ m)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (j : Fin m) :
    (orthogonalGroupFirstRow m hm U : EuclideanSpace ℝ (Fin m)) j =
      (U : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ j := (rfl)

/-- `orthogonalGroupFirstRow m hm` is continuous. -/
@[fun_prop]
theorem continuous_orthogonalGroupFirstRow (m : ℕ) (hm : 1 ≤ m) :
    Continuous (orthogonalGroupFirstRow m hm) := by
  refine Continuous.subtype_mk ?_ _
  have hcoe : Continuous (fun U : Matrix.orthogonalGroup (Fin m) ℝ ↦
      (U : Matrix (Fin m) (Fin m) ℝ)) := continuous_subtype_val
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ hcoe.matrix_elem ⟨0, hm⟩ j)

/-- `orthogonalGroupFirstRow m hm` is Borel measurable. -/
@[fun_prop]
theorem measurable_orthogonalGroupFirstRow (m : ℕ) (hm : 1 ≤ m) :
    Measurable (orthogonalGroupFirstRow m hm) :=
  (continuous_orthogonalGroupFirstRow m hm).measurable

/-- **Uniform sphere law of the first row of a Haar-distributed orthogonal matrix.**
For `1 ≤ m`, pushing forward `TauCeti.haarProb (Matrix.orthogonalGroup (Fin m) ℝ)` by
`orthogonalGroupFirstRow m hm` yields `TauCeti.Probability.uniformSphereMeasure`. -/
theorem map_orthogonalGroupFirstRow_haarProb (m : ℕ) (hm : 1 ≤ m) :
    (haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).map (orthogonalGroupFirstRow m hm) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let G := Matrix.orthogonalGroup (Fin (n + 1)) ℝ
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 (Fin.last n)
  let P : G := ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
  have hcomp :
      orthogonalGroupFirstRow (n + 1) hm =
        orthogonalGroupLastColumn n ∘ (fun U : G ↦ U⁻¹ * P) := by
    funext U
    apply Subtype.ext
    apply (WithLp.ofLp_injective 2)
    ext j
    have hUinv :
        ((U⁻¹ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
          (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ := coe_orthogonalGroup_inv U
    simp only [Function.comp_apply, orthogonalGroupFirstRow_apply, coe_orthogonalGroupLastColumn,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Submonoid.coe_mul]
    rw [hUinv]
    change _ = (((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * σ.permMatrix ℝ) *ᵥ
      WithLp.ofLp (EuclideanSpace.single (Fin.last n) (1 : ℝ))) j
    have hsingle : WithLp.ofLp (EuclideanSpace.single (Fin.last n) (1 : ℝ)) =
        Pi.single (Fin.last n) (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hperm : σ.permMatrix ℝ *ᵥ Pi.single (Fin.last n) (1 : ℝ) = Pi.single 0 (1 : ℝ) := by
      rw [Matrix.permMatrix_mulVec]
      ext k
      simp only [Function.comp_apply, Pi.single_apply, σ]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · by_cases hkl : k = Fin.last n
        · subst hkl
          simp [hk0, Ne.symm hk0]
        · simp [Equiv.swap_apply_of_ne_of_ne hk0 hkl, hk0, hkl]
    rw [hsingle, ← Matrix.mulVec_mulVec, hperm, Matrix.mulVec_single_one]
    rfl
  have hmp : MeasurePreserving (fun U : G ↦ U⁻¹ * P) (haarProb G) (haarProb G) :=
    (measurePreserving_mul_right (haarProb G) P).comp (Measure.measurePreserving_inv (haarProb G))
  have hvol_pos : (0 : ℝ) < (orthogonalGroupMeasure (n + 1)).real univ := by
    rw [← orthogonalGroupVolume_def (n + 1)]
    exact orthogonalGroupVolume_pos (n + 1)
  have hne0 : orthogonalGroupMeasure (n + 1) univ ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hvol_pos
    exact lt_irrefl 0 hvol_pos
  have hnetop : orthogonalGroupMeasure (n + 1) univ ≠ ⊤ := measure_ne_top _ _
  let μp : Measure G := (orthogonalGroupMeasure (n + 1) univ)⁻¹ • orthogonalGroupMeasure (n + 1)
  have hprob : IsProbabilityMeasure μp := ⟨by
    simp only [μp, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne0 hnetop⟩
  have hhaar : μp.IsHaarMeasure := Measure.IsHaarMeasure.smul (orthogonalGroupMeasure (n + 1))
    (ENNReal.inv_ne_zero.mpr hnetop) (ENNReal.inv_ne_top.mpr hne0)
  have hhaar_eq : haarProb G = μp :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haarProb G) μp
  have hvol_n_pos : (0 : ℝ) < (orthogonalGroupMeasure n).real univ := by
    rw [← orthogonalGroupVolume_def n]
    exact orthogonalGroupVolume_pos n
  have hne0_n : orthogonalGroupMeasure n univ ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hvol_n_pos
    exact lt_irrefl 0 hvol_n_pos
  have hnetop_n : orthogonalGroupMeasure n univ ≠ ⊤ := measure_ne_top _ _
  rw [hcomp, ← Measure.map_map (continuous_orthogonalGroupLastColumn n).measurable hmp.measurable,
    hmp.map_eq, hhaar_eq]
  change (μp).map (orthogonalGroupLastColumn n) = _
  rw [show μp = (orthogonalGroupMeasure (n + 1) univ)⁻¹ • orthogonalGroupMeasure (n + 1) from rfl,
    Measure.map_smul _ (continuous_orthogonalGroupLastColumn n).measurable.aemeasurable,
    map_orthogonalGroupLastColumn_orthogonalGroupMeasure n,
    orthogonalGroupMeasure_univ_succ n, smul_smul, ENNReal.mul_inv (Or.inr hnetop_n)
      (Or.inr hne0_n), mul_assoc, ENNReal.inv_mul_cancel hne0_n hnetop_n, mul_one,
    ← uniformSphereMeasure_def]

/-- The first row `u` of `U` is a unit eigenvector of `Uᵀ * diagonal d * U` for eigenvalue
`d ⟨0, hm⟩`. -/
theorem mulVec_orthogonalGroupFirstRow_of_conj_diagonal {m : ℕ} (hm : 1 ≤ m)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (d : Fin m → ℝ) :
    ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Matrix.diagonal d *
        (U : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
        WithLp.ofLp (orthogonalGroupFirstRow m hm U : EuclideanSpace ℝ (Fin m)) =
      d ⟨0, hm⟩ • WithLp.ofLp (orthogonalGroupFirstRow m hm U : EuclideanSpace ℝ (Fin m)) := by
  let u : Fin m → ℝ := fun j ↦ (U : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ j
  have hu_eq : WithLp.ofLp (orthogonalGroupFirstRow m hm U : EuclideanSpace ℝ (Fin m)) = u := rfl
  have hU_mul : (U : Matrix (Fin m) (Fin m) ℝ) *ᵥ u = Pi.single ⟨0, hm⟩ (1 : ℝ) := by
    ext i
    have h := congr_fun (congr_fun
      ((Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp U.2) i) ⟨0, hm⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply] using h
  have hUt_single :
      (U : Matrix (Fin m) (Fin m) ℝ)ᵀ *ᵥ Pi.single ⟨0, hm⟩ (1 : ℝ) = u := by
    ext j
    rw [Matrix.mulVec_single_one]
    rfl
  have hsmul : Pi.single (⟨0, hm⟩ : Fin m) (d ⟨0, hm⟩) =
      d ⟨0, hm⟩ • (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) := by
    ext k
    by_cases hk : k = ⟨0, hm⟩ <;> simp [hk]
  rw [hu_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_mul,
    Matrix.diagonal_mulVec_single, mul_one, hsmul, Matrix.mulVec_smul, hUt_single]

/-- Entrywise rank-one form of `Uᵀ * diagonal (Pi.single 0 r) * U`:
`(Uᵀ * diagonal (Pi.single 0 r) * U)_{i, j} = r * u_i * u_j`, where `u` is the first row of `U`.
-/
theorem rankOne_conj_diagonal_apply {m : ℕ} (hm : 1 ≤ m) (U : Matrix.orthogonalGroup (Fin m) ℝ)
    (r : ℝ) (i j : Fin m) :
    ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Matrix.diagonal (Pi.single (⟨0, hm⟩ : Fin m) r) *
        (U : Matrix (Fin m) (Fin m) ℝ)) i j =
      r * (orthogonalGroupFirstRow m hm U : EuclideanSpace ℝ (Fin m)) i *
        (orthogonalGroupFirstRow m hm U : EuclideanSpace ℝ (Fin m)) j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hrow :
      ∀ k : Fin m,
        ((Matrix.diagonal (Pi.single (⟨0, hm⟩ : Fin m) r) *
          (U : Matrix (Fin m) (Fin m) ℝ)) k j) =
          (Pi.single (⟨0, hm⟩ : Fin m) r : Fin m → ℝ) k *
            (U : Matrix (Fin m) (Fin m) ℝ) k j := by
    intro k
    rw [Matrix.diagonal_mul]
  simp_rw [hrow, Matrix.transpose_apply]
  rw [Finset.sum_eq_single ⟨0, hm⟩
    (fun k _ hk ↦ by simp [hk])
    (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
  simp only [Pi.single_eq_same, orthogonalGroupFirstRow_apply]
  ring

/-- Splitting `Uᵀ * diagonal d * U` into its rank-one top-eigenvalue part and the orthogonal
remainder `Uᵀ * diagonal (fun k ↦ if k = 0 then 0 else d k) * U`. -/
theorem diag_sub_rankOne_eq_conj_diagonal_tail {m : ℕ} (hm : 1 ≤ m)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (d : Fin m → ℝ) :
    ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Matrix.diagonal d * (U : Matrix (Fin m) (Fin m) ℝ)) -
        ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          Matrix.diagonal (Pi.single (⟨0, hm⟩ : Fin m) (d ⟨0, hm⟩)) *
          (U : Matrix (Fin m) (Fin m) ℝ)) =
      (U : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        Matrix.diagonal (fun k ↦ if k = ⟨0, hm⟩ then 0 else d k) *
        (U : Matrix (Fin m) (Fin m) ℝ) := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hd :
      (fun i : Fin m ↦ d i - (Pi.single (⟨0, hm⟩ : Fin m) (d ⟨0, hm⟩) : Fin m → ℝ) i) =
        fun k : Fin m ↦ if k = ⟨0, hm⟩ then 0 else d k := by
    ext k
    by_cases hk : k = ⟨0, hm⟩
    · subst hk
      simp
    · simp [hk]
  rw [hd]

/-! ### Haar-orthogonal spectral reconstruction law for the unscaled GOE -/

private lemma measurable_conj_diag_prod (m : ℕ) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
      (p.1 : Matrix (Fin m) (Fin m) ℝ) *
        Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
        (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ) := by
  have hmeas_coe : Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
      (p.1 : Matrix (Fin m) (Fin m) ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).measurable
  have hmeas_coeT : Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
      (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ) :=
    (continuous_subtype_val.comp continuous_fst).matrix_transpose.measurable
  have hmeas_diag : Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
      Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2)) :=
    ((continuous_goeUnscaledOrderedEigenvalues m).comp continuous_snd).matrix_diagonal.measurable
  exact (hmeas_coe.mul hmeas_diag).mul hmeas_coeT

private lemma measurable_transpose_conj_diag_prod (m : ℕ) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
      (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
        (p.1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hmeas_coe : Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
      (p.1 : Matrix (Fin m) (Fin m) ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).measurable
  have hmeas_coeT : Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
      (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ) :=
    (continuous_subtype_val.comp continuous_fst).matrix_transpose.measurable
  have hmeas_diag : Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
      Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2)) :=
    ((continuous_goeUnscaledOrderedEigenvalues m).comp continuous_snd).matrix_diagonal.measurable
  exact (hmeas_coeT.mul hmeas_diag).mul hmeas_coe

/-- Auxiliary Fubini / right-invariance identity: under `(haarProb O(m)).prod (gaussianMatrixMeasure
m)`, the random symmetric matrix `U * diagonal (λ(g)) * Uᵀ` has the exact law of
`unscaledGoeMatrixReal m g`. -/
theorem map_conj_diagonal_haarProb_prod_gaussianMatrixMeasure (m : ℕ) :
    ((haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).prod (gaussianMatrixMeasure m)).map
        (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
          (p.1 : Matrix (Fin m) (Fin m) ℝ) *
            Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
            (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ) =
      (gaussianMatrixMeasure m).map (unscaledGoeMatrixReal m) := by
  let O := Matrix.orthogonalGroup (Fin m) ℝ
  let μO : Measure O := haarProb O
  let μG : Measure (Fin m × Fin m → ℝ) := gaussianMatrixMeasure m
  let conjDiag : O × (Fin m × Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun p ↦
    (p.1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
      (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ
  let conjMat : O × (Fin m × Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun p ↦
    (p.1 : Matrix (Fin m) (Fin m) ℝ) * unscaledGoeMatrixReal m p.2 *
      (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ
  have hmeas_coe : Measurable (fun p : O × (Fin m × Fin m → ℝ) ↦
      (p.1 : Matrix (Fin m) (Fin m) ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).measurable
  have hmeas_coeT : Measurable (fun p : O × (Fin m × Fin m → ℝ) ↦
      (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ) :=
    (continuous_subtype_val.comp continuous_fst).matrix_transpose.measurable
  have hmeas_conjDiag : Measurable conjDiag := measurable_conj_diag_prod m
  have hmeas_conjMat : Measurable conjMat :=
    (hmeas_coe.mul ((continuous_unscaledGoeMatrixReal m).measurable.comp measurable_snd)).mul
      hmeas_coeT
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas_conjDiag hs,
    Measure.map_apply (continuous_unscaledGoeMatrixReal m).measurable hs,
    ← lintegral_indicator_one (hmeas_conjDiag hs),
    ← lintegral_indicator_one ((continuous_unscaledGoeMatrixReal m).measurable hs)]
  let F : Matrix (Fin m) (Fin m) ℝ → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hs
  have hind_lhs :
      (conjDiag ⁻¹' s).indicator 1 = fun p ↦ F (conjDiag p) := by
    funext p
    by_cases hp : conjDiag p ∈ s <;> simp [F, hp]
  have hind_rhs :
      (unscaledGoeMatrixReal m ⁻¹' s).indicator 1 =
        fun g ↦ F (unscaledGoeMatrixReal m g) := by
    funext g
    by_cases hg : unscaledGoeMatrixReal m g ∈ s <;> simp [F, hg]
  rw [hind_lhs, hind_rhs,
    lintegral_prod_symm (fun p ↦ F (conjDiag p)) (hF.comp hmeas_conjDiag).aemeasurable]
  have hinner_g :
      (fun g : Fin m × Fin m → ℝ ↦ ∫⁻ U : O, F (conjDiag (U, g)) ∂μO) =
        fun g ↦ ∫⁻ U : O, F (conjMat (U, g)) ∂μO := by
    funext g
    obtain ⟨V, hV⟩ := exists_orthogonal_diag_realSymEigenvalues
      (unscaledGoeMatrixReal m g) (isHermitian_unscaledGoeMatrixReal m g)
    rw [realSymEigenvalues_unscaledGoeMatrixReal] at hV
    have hmpV := measurePreserving_mul_right μO V
    have hmeasU : Measurable (fun U : O ↦ F (conjDiag (U, g))) :=
      hF.comp (hmeas_conjDiag.comp (measurable_id.prodMk measurable_const))
    rw [← hmpV.lintegral_comp hmeasU]
    refine lintegral_congr fun U ↦ ?_
    have hmat : conjDiag (U * V, g) = conjMat (U, g) := by
      dsimp only [conjDiag, conjMat, Submonoid.coe_mul]
      rw [Matrix.transpose_mul]
      calc
        ((U : Matrix (Fin m) (Fin m) ℝ) * (V : Matrix (Fin m) (Fin m) ℝ)) *
            Matrix.diagonal (goeUnscaledOrderedEigenvalues m g) *
            ((V : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ)
          = (U : Matrix (Fin m) (Fin m) ℝ) *
              ((V : Matrix (Fin m) (Fin m) ℝ) *
                Matrix.diagonal (goeUnscaledOrderedEigenvalues m g) *
                (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
              (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin m) (Fin m) ℝ) * unscaledGoeMatrixReal m g *
              (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := by rw [← hV]
    simp only [hmat]
  rw [hinner_g,
    ← lintegral_prod_symm (fun p ↦ F (conjMat p)) (hF.comp hmeas_conjMat).aemeasurable,
    lintegral_prod (fun p ↦ F (conjMat p)) (hF.comp hmeas_conjMat).aemeasurable]
  have hinner_U :
      (fun U : O ↦ ∫⁻ g : Fin m × Fin m → ℝ, F (conjMat (U, g)) ∂μG) =
        fun _ ↦ ∫⁻ g : Fin m × Fin m → ℝ, F (unscaledGoeMatrixReal m g) ∂μG := by
    funext U
    have hconj_meas : Measurable (fun g ↦ conjMat (U, g)) :=
      hmeas_conjMat.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map hF hconj_meas,
      ← lintegral_map hF (continuous_unscaledGoeMatrixReal m).measurable]
    change lintegral (μG.map fun g ↦ (U : Matrix (Fin m) (Fin m) ℝ) * unscaledGoeMatrixReal m g *
        (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) F = _
    rw [map_unscaledGoeMatrixReal_conj_orthogonal U]
  rw [hinner_U, lintegral_const, measure_univ, mul_one]

/-- **Main Haar-orthogonal spectral reconstruction law (transpose form)**:
under `(haarProb O(m)).prod (gaussianMatrixMeasure m)`, the random symmetric matrix
`Uᵀ * diagonal (λ(g)) * U` has the exact law of `unscaledGoeMatrixReal m g`. -/
theorem map_transpose_conj_diagonal_haarProb_prod_gaussianMatrixMeasure (m : ℕ) :
    ((haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).prod (gaussianMatrixMeasure m)).map
        (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
          (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
            (p.1 : Matrix (Fin m) (Fin m) ℝ)) =
      (gaussianMatrixMeasure m).map (unscaledGoeMatrixReal m) := by
  let O := Matrix.orthogonalGroup (Fin m) ℝ
  let μO : Measure O := haarProb O
  let μG : Measure (Fin m × Fin m → ℝ) := gaussianMatrixMeasure m
  let swapInv : O × (Fin m × Fin m → ℝ) → O × (Fin m × Fin m → ℝ) := Prod.map Inv.inv id
  have hmp : MeasurePreserving swapInv (μO.prod μG) (μO.prod μG) :=
    (Measure.measurePreserving_inv μO).prod (MeasurePreserving.id μG)
  let f : O × (Fin m × Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun p ↦
    (p.1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
      (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ
  have hf_meas : Measurable f := measurable_conj_diag_prod m
  have hcomp :
      (fun p : O × (Fin m × Fin m → ℝ) ↦
        (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
          (p.1 : Matrix (Fin m) (Fin m) ℝ)) = f ∘ swapInv := by
    funext ⟨U, g⟩
    dsimp only [f, swapInv, Prod.map_apply, id_eq, Function.comp_apply]
    rw [coe_orthogonalGroup_inv, Matrix.transpose_transpose]
  rw [hcomp, ← Measure.map_map hf_meas hmp.measurable, hmp.map_eq]
  exact map_conj_diagonal_haarProb_prod_gaussianMatrixMeasure m

/-- Eigenvalue-marginal product form of the Haar-orthogonal spectral reconstruction law:
`(haarProb O(m)).prod ((gaussianMatrixMeasure m).map (goeUnscaledOrderedEigenvalues m))` pushed
forward by `(U, λ) ↦ U * diagonal λ * Uᵀ` equals `(gaussianMatrixMeasure m).map
(unscaledGoeMatrixReal m)`. -/
theorem map_conj_diagonal_haarProb_prod_eigenvalueLaw (m : ℕ) :
    ((haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).prod
        ((gaussianMatrixMeasure m).map (goeUnscaledOrderedEigenvalues m))).map
        (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m → ℝ) ↦
          (p.1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal p.2 *
            (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ) =
      (gaussianMatrixMeasure m).map (unscaledGoeMatrixReal m) := by
  let O := Matrix.orthogonalGroup (Fin m) ℝ
  let μO : Measure O := haarProb O
  let μG : Measure (Fin m × Fin m → ℝ) := gaussianMatrixMeasure m
  have hprod :
      μO.prod (μG.map (goeUnscaledOrderedEigenvalues m)) =
        (μO.prod μG).map (Prod.map id (goeUnscaledOrderedEigenvalues m)) := by
    rw [← Measure.map_prod_map μO μG measurable_id (measurable_goeUnscaledOrderedEigenvalues m),
      Measure.map_id]
  let f : O × (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun p ↦
    (p.1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal p.2 * (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ
  have hmeas_coe : Measurable (fun p : O × (Fin m → ℝ) ↦ (p.1 : Matrix (Fin m) (Fin m) ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).measurable
  have hmeas_coeT : Measurable (fun p : O × (Fin m → ℝ) ↦ (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ) :=
    (continuous_subtype_val.comp continuous_fst).matrix_transpose.measurable
  have hmeas_diag : Measurable (fun p : O × (Fin m → ℝ) ↦ Matrix.diagonal p.2) :=
    continuous_snd.matrix_diagonal.measurable
  have hmeas_f : Measurable f := (hmeas_coe.mul hmeas_diag).mul hmeas_coeT
  have hmeas_map : Measurable (Prod.map (id : O → O) (goeUnscaledOrderedEigenvalues m)) :=
    measurable_id.prodMap (measurable_goeUnscaledOrderedEigenvalues m)
  rw [hprod, Measure.map_map hmeas_f hmeas_map]
  exact map_conj_diagonal_haarProb_prod_gaussianMatrixMeasure m

/-- Transpose eigenvalue-marginal product form:
`(haarProb O(m)).prod ((gaussianMatrixMeasure m).map (goeUnscaledOrderedEigenvalues m))` pushed
forward by `(U, λ) ↦ Uᵀ * diagonal λ * U` equals `(gaussianMatrixMeasure m).map
(unscaledGoeMatrixReal m)`. -/
theorem map_transpose_conj_diagonal_haarProb_prod_eigenvalueLaw (m : ℕ) :
    ((haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).prod
        ((gaussianMatrixMeasure m).map (goeUnscaledOrderedEigenvalues m))).map
        (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m → ℝ) ↦
          (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * Matrix.diagonal p.2 *
            (p.1 : Matrix (Fin m) (Fin m) ℝ)) =
      (gaussianMatrixMeasure m).map (unscaledGoeMatrixReal m) := by
  let O := Matrix.orthogonalGroup (Fin m) ℝ
  let μO : Measure O := haarProb O
  let μG : Measure (Fin m × Fin m → ℝ) := gaussianMatrixMeasure m
  have hprod :
      μO.prod (μG.map (goeUnscaledOrderedEigenvalues m)) =
        (μO.prod μG).map (Prod.map id (goeUnscaledOrderedEigenvalues m)) := by
    rw [← Measure.map_prod_map μO μG measurable_id (measurable_goeUnscaledOrderedEigenvalues m),
      Measure.map_id]
  let f : O × (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun p ↦
    (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * Matrix.diagonal p.2 * (p.1 : Matrix (Fin m) (Fin m) ℝ)
  have hmeas_coe : Measurable (fun p : O × (Fin m → ℝ) ↦ (p.1 : Matrix (Fin m) (Fin m) ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).measurable
  have hmeas_coeT : Measurable (fun p : O × (Fin m → ℝ) ↦ (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ) :=
    (continuous_subtype_val.comp continuous_fst).matrix_transpose.measurable
  have hmeas_diag : Measurable (fun p : O × (Fin m → ℝ) ↦ Matrix.diagonal p.2) :=
    continuous_snd.matrix_diagonal.measurable
  have hmeas_f : Measurable f := (hmeas_coeT.mul hmeas_diag).mul hmeas_coe
  have hmeas_map : Measurable (Prod.map (id : O → O) (goeUnscaledOrderedEigenvalues m)) :=
    measurable_id.prodMap (measurable_goeUnscaledOrderedEigenvalues m)
  rw [hprod, Measure.map_map hmeas_f hmeas_map]
  exact map_transpose_conj_diagonal_haarProb_prod_gaussianMatrixMeasure m

/-- Joint law of the first row `orthogonalGroupFirstRow m hm U` and the ordered GOE eigenvalues
`goeUnscaledOrderedEigenvalues m g` on `(haarProb O(m)).prod (gaussianMatrixMeasure m)`: it is
the exact product `uniformSphereMeasure.prod ((gaussianMatrixMeasure m).map ...)`. -/
theorem map_orthogonalGroupFirstRow_prod_goeUnscaledOrderedEigenvalues (m : ℕ) (hm : 1 ≤ m) :
    ((haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).prod (gaussianMatrixMeasure m)).map
        (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
          (orthogonalGroupFirstRow m hm p.1, goeUnscaledOrderedEigenvalues m p.2)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod
        ((gaussianMatrixMeasure m).map (goeUnscaledOrderedEigenvalues m)) := by
  change ((haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).prod (gaussianMatrixMeasure m)).map
      (Prod.map (orthogonalGroupFirstRow m hm) (goeUnscaledOrderedEigenvalues m)) = _
  rw [← Measure.map_prod_map _ _ (measurable_orthogonalGroupFirstRow m hm)
      (measurable_goeUnscaledOrderedEigenvalues m),
    map_orthogonalGroupFirstRow_haarProb m hm]

/-- Under `(haarProb O(m)).prod (gaussianMatrixMeasure m)`, the first row of `U` and the ordered
eigenvalues of `g` are independent random variables. -/
theorem indepFun_orthogonalGroupFirstRow_goeUnscaledOrderedEigenvalues (m : ℕ) (hm : 1 ≤ m) :
    IndepFun
      (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
        orthogonalGroupFirstRow m hm p.1)
      (fun p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) ↦
        goeUnscaledOrderedEigenvalues m p.2)
      ((haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).prod (gaussianMatrixMeasure m)) :=
  indepFun_prod (measurable_orthogonalGroupFirstRow m hm)
    (measurable_goeUnscaledOrderedEigenvalues m)

/-- Event-probability transfer from `unscaledGoeMatrixReal m` under `gaussianMatrixMeasure m` to
the Haar-orthogonal spectral model `Uᵀ * diagonal (λ(g)) * U` under
`(haarProb O(m)).prod (gaussianMatrixMeasure m)`. -/
theorem measureReal_unscaledGoeMatrixReal_eq_haar_prod (m : ℕ)
    {S : Set (Matrix (Fin m) (Fin m) ℝ)} (hS : MeasurableSet S) :
    (gaussianMatrixMeasure m).real {g | unscaledGoeMatrixReal m g ∈ S} =
      ((haarProb (Matrix.orthogonalGroup (Fin m) ℝ)).prod (gaussianMatrixMeasure m)).real
        {p : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m × Fin m → ℝ) |
          (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
            (p.1 : Matrix (Fin m) (Fin m) ℝ) ∈ S} := by
  let O := Matrix.orthogonalGroup (Fin m) ℝ
  let f : O × (Fin m × Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun p ↦
    (p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * Matrix.diagonal (goeUnscaledOrderedEigenvalues m p.2) *
      (p.1 : Matrix (Fin m) (Fin m) ℝ)
  have hf_meas : Measurable f := measurable_transpose_conj_diag_prod m
  have hmap := congrArg (fun μ : Measure (Matrix (Fin m) (Fin m) ℝ) ↦ μ.real S)
    (map_transpose_conj_diagonal_haarProb_prod_gaussianMatrixMeasure m)
  rw [map_measureReal_apply hf_meas hS,
    map_measureReal_apply (continuous_unscaledGoeMatrixReal m).measurable hS] at hmap
  exact hmap.symm

end ProbabilityTheory

end
