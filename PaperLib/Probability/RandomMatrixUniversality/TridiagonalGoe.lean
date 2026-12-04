module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Dumitriu--Edelman Tridiagonalization of the GOE

Constructs the Householder tridiagonalization of real symmetric matrices and proves the
Dumitriu--Edelman theorem for the Gaussian Orthogonal Ensemble (`β = 1`): the ordered eigenvalues of
`gaussianEnsemble 1 N` under `gaussianMatrixMeasure N` have the same law as the ordered eigenvalues
of the scaled symmetric tridiagonal matrix `(√N)⁻¹ • T_N` whose diagonal entries are independent
`N(0, 2)` and whose subdiagonal entries are independent `χ_{N - 1 - i}` (`0 ≤ i < N - 1`).

## Main definitions

* `ProbabilityTheory.tridiagMatrix`: symmetric `N × N` tridiagonal matrix from diagonal `d` and
  subdiagonal `e`.
* `ProbabilityTheory.tridiagMatrixScaled`: `(√N)⁻¹ • tridiagMatrix N d e`.
* `ProbabilityTheory.dumitriuEdelmanDiagMeasure`,
  `ProbabilityTheory.dumitriuEdelmanSubdiagMeasure`,
  `ProbabilityTheory.dumitriuEdelmanMeasure`: independent product laws of diagonal `N(0, 2)` and
  subdiagonal `χ_{N - 1 - i}` entries.

## Main results

* `ProbabilityTheory.isHermitian_tridiagMatrix`,
  `ProbabilityTheory.isHermitian_tridiagMatrixScaled`.
* `ProbabilityTheory.goe_eigenvalues₀_map_eq_dumitriuEdelman`: exact equality of the laws of the
  decreasing eigenvalue lists of `gaussianEnsemble 1 N` and `tridiagMatrixScaled N`.

## References

* I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830--5847.
-/

public section
noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Tridiagonal matrices and Dumitriu--Edelman product law -/

/-- Real symmetric `N × N` tridiagonal matrix with diagonal `d : Fin N → ℝ` and subdiagonal
`e : Fin (N - 1) → ℝ`. -/
def tridiagMatrix (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then d i
    else if h : i.val + 1 = j.val then e ⟨i.val, by omega⟩
    else if h' : j.val + 1 = i.val then e ⟨j.val, by omega⟩
    else 0

/-- Definitional expansion of `ProbabilityTheory.tridiagMatrix`. -/
theorem tridiagMatrix_def (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) (i j : Fin N) :
    tridiagMatrix N d e i j =
      if i = j then d i
      else if h : i.val + 1 = j.val then e ⟨i.val, by omega⟩
      else if h' : j.val + 1 = i.val then e ⟨j.val, by omega⟩
      else 0 := by rfl

/-- The diagonal entry of `tridiagMatrix N d e` at index `i` is `d i`. -/
@[simp]
theorem tridiagMatrix_diag (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) (i : Fin N) :
    tridiagMatrix N d e i i = d i := by
  simp [tridiagMatrix_def]

/-- The `N × N` tridiagonal matrix is symmetric. -/
theorem tridiagMatrix_isSymm (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) :
    (tridiagMatrix N d e).IsSymm := by
  ext i j
  simp only [transpose_apply, tridiagMatrix_def]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    by_cases h1 : j.val + 1 = i.val
    · have h2 : ¬ (i.val + 1 = j.val) := by omega
      simp [hij, hji, h1, h2]
    · by_cases h2 : i.val + 1 = j.val
      · simp [hij, hji, h1, h2]
      · simp [hij, hji, h1, h2]

/-- The `N × N` tridiagonal matrix is real Hermitian. -/
theorem isHermitian_tridiagMatrix (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) :
    (tridiagMatrix N d e).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact tridiagMatrix_isSymm N d e

/-- Scaled GOE tridiagonal matrix `(√N)⁻¹ • tridiagMatrix N d e`. -/
def tridiagMatrixScaled (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (Real.sqrt N)⁻¹ • tridiagMatrix N d e

/-- Definitional expansion of `ProbabilityTheory.tridiagMatrixScaled`. -/
theorem tridiagMatrixScaled_def (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) :
    tridiagMatrixScaled N d e = (Real.sqrt N)⁻¹ • tridiagMatrix N d e := by rfl

/-- Entrywise formula for `tridiagMatrixScaled`. -/
@[simp]
theorem tridiagMatrixScaled_apply (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) (i j : Fin N) :
    tridiagMatrixScaled N d e i j = (Real.sqrt N)⁻¹ * tridiagMatrix N d e i j := by
  simp [tridiagMatrixScaled_def]

/-- The scaled tridiagonal matrix is real Hermitian. -/
theorem isHermitian_tridiagMatrixScaled (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) :
    (tridiagMatrixScaled N d e).IsHermitian := by
  rw [tridiagMatrixScaled_def]
  exact (isHermitian_tridiagMatrix N d e).smul (star_trivial _)

/-- Independent `N(0, 2)` product law for the diagonal entries of the GOE tridiagonal model. -/
def dumitriuEdelmanDiagMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianReal 0 2

/-- Definitional expansion of `ProbabilityTheory.dumitriuEdelmanDiagMeasure`. -/
theorem dumitriuEdelmanDiagMeasure_def (N : ℕ) :
    dumitriuEdelmanDiagMeasure N = Measure.pi fun _ : Fin N ↦ gaussianReal 0 2 := by rfl

/-- Independent `χ_{N - 1 - i}` product law for the subdiagonal entries of the GOE tridiagonal
model. -/
def dumitriuEdelmanSubdiagMeasure (N : ℕ) : Measure (Fin (N - 1) → ℝ) :=
  Measure.pi fun i : Fin (N - 1) ↦ chiMeasure ((N - 1 - i.val : ℕ) : ℝ) 1

/-- Definitional expansion of `ProbabilityTheory.dumitriuEdelmanSubdiagMeasure`. -/
theorem dumitriuEdelmanSubdiagMeasure_def (N : ℕ) :
    dumitriuEdelmanSubdiagMeasure N =
      Measure.pi fun i : Fin (N - 1) ↦ chiMeasure ((N - 1 - i.val : ℕ) : ℝ) 1 := by rfl

/-- Joint Dumitriu--Edelman measure for the GOE tridiagonal model. -/
def dumitriuEdelmanMeasure (N : ℕ) : Measure ((Fin N → ℝ) × (Fin (N - 1) → ℝ)) :=
  (dumitriuEdelmanDiagMeasure N).prod (dumitriuEdelmanSubdiagMeasure N)

/-- Definitional expansion of `ProbabilityTheory.dumitriuEdelmanMeasure`. -/
theorem dumitriuEdelmanMeasure_def (N : ℕ) :
    dumitriuEdelmanMeasure N =
      (dumitriuEdelmanDiagMeasure N).prod (dumitriuEdelmanSubdiagMeasure N) := by rfl

instance isProbabilityMeasure_dumitriuEdelmanDiagMeasure (N : ℕ) :
    IsProbabilityMeasure (dumitriuEdelmanDiagMeasure N) := by
  rw [dumitriuEdelmanDiagMeasure_def]; infer_instance

instance isProbabilityMeasure_dumitriuEdelmanSubdiagMeasure (N : ℕ) :
    IsProbabilityMeasure (dumitriuEdelmanSubdiagMeasure N) := by
  rw [dumitriuEdelmanSubdiagMeasure_def]
  have _ : ∀ i : Fin (N - 1), IsProbabilityMeasure (chiMeasure ((N - 1 - i.val : ℕ) : ℝ) 1) :=
    fun i ↦ isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
  infer_instance

instance isProbabilityMeasure_dumitriuEdelmanMeasure (N : ℕ) :
    IsProbabilityMeasure (dumitriuEdelmanMeasure N) := by
  rw [dumitriuEdelmanMeasure_def]; infer_instance

/-! ### Eigenvalue invariance under orthogonal conjugation and real-to-complex embedding -/

private lemma eigenvalues₀_eq_of_charpoly_eq {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hchar : A.charpoly = B.charpoly) : hA.eigenvalues₀ = hB.eigenvalues₀ :=
  List.ofFn_inj.mp (by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar])

private lemma eigenvalues₀_conj_orthogonal {N : ℕ} {M Q : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (hQ₂ : Qᵀ * Q = 1) :
    ∃ hQM : (Q * M * Qᵀ).IsHermitian, hQM.eigenvalues₀ = hM.eigenvalues₀ := by
  have hQM : (Q * M * Qᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc (Q * M * Qᵀ)ᵀ = Q * Mᵀ * Qᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q * M * Qᵀ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, hM.eq]
  refine ⟨hQM, eigenvalues₀_eq_of_charpoly_eq hQM hM ?_⟩
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ₂, Matrix.one_mul]

private lemma isHermitian_map_ofReal {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    (M.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  have hsym : M j i = M i j := by
    have := congr_fun (congr_fun hM.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hsym]

private lemma eigenvalues₀_map_ofReal {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    (isHermitian_map_ofReal hM).eigenvalues₀ = hM.eigenvalues₀ := by
  let U : Matrix (Fin N) (Fin N) ℝ := hM.eigenvectorUnitary
  let Uℂ : Matrix (Fin N) (Fin N) ℂ := U.map Complex.ofReal
  let Uℂt : Matrix (Fin N) (Fin N) ℂ := Uᵀ.map Complex.ofReal
  have hU_mul : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hUℂ_mul : Uℂt * Uℂ = 1 := by
    change Complex.ofRealHom.mapMatrix Uᵀ * Complex.ofRealHom.mapMatrix U = 1
    rw [← map_mul, hU_mul, map_one]
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
      hM.spectral_theorem
  have hdiag_map :
      (Matrix.diagonal hM.eigenvalues).map Complex.ofReal =
        Matrix.diagonal fun i ↦ (hM.eigenvalues i : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hspecℂ :
      M.map Complex.ofReal =
        Uℂ * Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * Uℂt := by
    have h1 := congr_arg Complex.ofRealHom.mapMatrix hspec
    simp only [map_mul, RingHom.mapMatrix_apply] at h1
    change M.map Complex.ofReal =
      U.map Complex.ofReal * (Matrix.diagonal hM.eigenvalues).map Complex.ofReal *
        Uᵀ.map Complex.ofReal at h1
    simpa only [Uℂ, Uℂt, ← hdiag_map] using h1
  have hchar :
      (M.map Complex.ofReal).charpoly =
        ∏ i : Fin N, (Polynomial.X - Polynomial.C (hM.eigenvalues i : ℂ)) := by
    rw [hspecℂ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUℂ_mul, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots :
      (M.map Complex.ofReal).charpoly.roots =
        Multiset.map (fun k : Fin (Fintype.card (Fin N)) ↦ (hM.eigenvalues₀ k : ℂ))
          Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    have hmap :
        Multiset.map (fun i : Fin N ↦ (hM.eigenvalues i : ℂ)) Finset.univ.val =
          Multiset.map (fun k : Fin (Fintype.card (Fin N)) ↦ (hM.eigenvalues₀ k : ℂ))
            (Multiset.map e Finset.univ.val) := by
      rw [Multiset.map_map]; rfl
    rw [hmap]
    exact congr_arg _ (congr_arg Finset.val (Finset.map_univ_equiv e))
  have h1 := (isHermitian_map_ofReal hM).sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.map_map,
    show (RCLike.re ∘ fun k : Fin (Fintype.card (Fin N)) ↦ (hM.eigenvalues₀ k : ℂ)) =
      hM.eigenvalues₀ from funext fun _ ↦ rfl] at h1
  refine List.ofFn_inj.mp (h1.symm.trans ?_)
  rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hM.eigenvalues₀_antitone.sortedGE_ofFn

/-! ### Unnormalized real GOE measure and orthogonal invariance -/

private abbrev UpperIdx (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}

private def symMatOfVec {N : ℕ} (x : EuclideanSpace ℝ (UpperIdx N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt 2 * x.ofLp ⟨(i, i), le_rfl⟩
    else if h : i ≤ j then x.ofLp ⟨(i, j), h⟩
    else x.ofLp ⟨(j, i), (not_le.mp h).le⟩

private def vecOfSymMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : EuclideanSpace ℝ (UpperIdx N) :=
  WithLp.toLp 2 fun p : UpperIdx N ↦
    if p.1.1 = p.1.2 then (Real.sqrt 2)⁻¹ * A p.1.1 p.1.2 else A p.1.1 p.1.2

private lemma symMatOfVec_isSymm {N : ℕ} (x : EuclideanSpace ℝ (UpperIdx N)) :
    (symMatOfVec x).IsSymm := by
  ext i j
  simp only [transpose_apply, symMatOfVec, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    by_cases h : j ≤ i
    · have h' : ¬ i ≤ j := not_le.mpr (lt_of_le_of_ne h hij)
      simp [hij, hji, h, h']
    · have h' : i ≤ j := (not_le.mp h).le
      simp [hij, hji, h, h']

private lemma vecOfSymMat_symMatOfVec {N : ℕ} (x : EuclideanSpace ℝ (UpperIdx N)) :
    vecOfSymMat (symMatOfVec x) = x := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [vecOfSymMat, symMatOfVec, WithLp.ofLp_toLp, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, hij]

private lemma symMatOfVec_vecOfSymMat {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    symMatOfVec (vecOfSymMat A) = A := by
  ext i j
  simp only [symMatOfVec, vecOfSymMat, Matrix.of_apply, WithLp.ofLp_toLp]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hle : i ≤ j
    · simp [hij, hle]
    · have hji : j ≠ i := Ne.symm hij
      have hAji : A j i = A i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j
      simp [hij, hle, hji, hAji]

private lemma sum_sq_symMatOfVec {N : ℕ} (x : EuclideanSpace ℝ (UpperIdx N)) :
    ∑ i : Fin N, ∑ j : Fin N, (symMatOfVec x i j) ^ 2 = 2 * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hsplit :
      ∑ i : Fin N, ∑ j : Fin N, (symMatOfVec x i j) ^ 2 =
        ∑ p : Fin N × Fin N, (symMatOfVec x p.1 p.2) ^ 2 :=
    (Fintype.sum_prod_type fun p : Fin N × Fin N ↦ (symMatOfVec x p.1 p.2) ^ 2).symm
  rw [hsplit, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin N × Fin N ↦ p.1 ≤ p.2)]
  have h1 :
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≤ p.2),
          (symMatOfVec x p.1 p.2) ^ 2 =
        ∑ p : UpperIdx N, if p.1.1 = p.1.2 then 2 * (x.ofLp p) ^ 2 else (x.ofLp p) ^ 2 := by
    rw [Finset.sum_subtype (p := fun p : Fin N × Fin N ↦ p.1 ≤ p.2) _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
    simp only [symMatOfVec, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp [mul_pow]
    · simp [h, hij]
  have h2 :
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 ≤ p.2),
          (symMatOfVec x p.1 p.2) ^ 2 =
        ∑ p : UpperIdx N, if p.1.1 = p.1.2 then 0 else (x.ofLp p) ^ 2 := by
    symm
    calc ∑ p : UpperIdx N, (if p.1.1 = p.1.2 then (0 : ℝ) else (x.ofLp p) ^ 2)
        = ∑ p ∈ Finset.univ.filter (fun p : UpperIdx N ↦ p.1.1 ≠ p.1.2), (x.ofLp p) ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases h : p.1.1 = p.1.2 <;> simp [h]
      _ = ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 ≤ p.2),
            (symMatOfVec x p.1 p.2) ^ 2 := by
            refine Finset.sum_bij (fun p _ ↦ (p.1.2, p.1.1)) ?_ ?_ ?_ ?_
            · intro ⟨⟨i, j⟩, hij⟩ hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact not_le.mpr (lt_of_le_of_ne hij hp)
            · intro ⟨⟨i₁, j₁⟩, _⟩ _ ⟨⟨i₂, j₂⟩, _⟩ _ heq
              simp only [Prod.mk.injEq] at heq
              exact Subtype.ext (Prod.ext heq.2 heq.1)
            · intro ⟨i, j⟩ hij
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
              have hlt : j < i := not_le.mp hij
              exact ⟨⟨(j, i), hlt.le⟩, by simp [ne_of_lt hlt], rfl⟩
            · intro ⟨⟨i, j⟩, hij⟩ hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hlt : i < j := lt_of_le_of_ne hij hp
              have hne : j ≠ i := ne_of_gt hlt
              have hnotle : ¬ j ≤ i := not_le.mpr hlt
              simp [symMatOfVec, hne, hnotle]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.1.1 = p.1.2 <;> simp [h]; ring

private lemma trace_mul_transpose_eq_sum_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (A * Aᵀ).trace = ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma sum_sq_conj_orthogonal {N : ℕ} (A Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ₂ : Qᵀ * Q = 1) :
    ∑ i : Fin N, ∑ j : Fin N, ((Q * A * Qᵀ) i j) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 := by
  rw [← trace_mul_transpose_eq_sum_sq, ← trace_mul_transpose_eq_sum_sq]
  have h1 : (Q * A * Qᵀ) * (Q * A * Qᵀ)ᵀ = Q * (A * Aᵀ) * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ₂, Matrix.one_mul]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₂, Matrix.one_mul]

private lemma symMatOfVec_add {N : ℕ} (x y : EuclideanSpace ℝ (UpperIdx N)) :
    symMatOfVec (x + y) = symMatOfVec x + symMatOfVec y := by
  ext i j
  simp only [symMatOfVec, Matrix.of_apply, Matrix.add_apply, PiLp.add_apply]
  by_cases hij : i = j
  · subst hij; simp [mul_add]
  · by_cases hle : i ≤ j <;> simp [hij, hle]

private lemma symMatOfVec_smul {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (UpperIdx N)) :
    symMatOfVec (c • x) = c • symMatOfVec x := by
  ext i j
  simp only [symMatOfVec, Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; ring
  · by_cases hle : i ≤ j <;> simp [hij, hle]

private lemma vecOfSymMat_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    vecOfSymMat (A + B) = vecOfSymMat A + vecOfSymMat B := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [vecOfSymMat, WithLp.ofLp_toLp, Matrix.add_apply, PiLp.add_apply]
  by_cases h : i = j <;> simp [h, mul_add]

private lemma vecOfSymMat_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    vecOfSymMat (c • A) = c • vecOfSymMat A := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [vecOfSymMat, WithLp.ofLp_toLp, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · simp [h]; ring
  · simp [h]

private def conjSymEquiv {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ₁ : Q * Qᵀ = 1) (hQ₂ : Qᵀ * Q = 1) :
    EuclideanSpace ℝ (UpperIdx N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (UpperIdx N) where
  toFun x := vecOfSymMat (Q * symMatOfVec x * Qᵀ)
  invFun x := vecOfSymMat (Qᵀ * symMatOfVec x * Q)
  map_add' x y := by
    rw [symMatOfVec_add, Matrix.mul_add, Matrix.add_mul, vecOfSymMat_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, symMatOfVec_smul, Matrix.mul_smul, Matrix.smul_mul,
      vecOfSymMat_smul]
  left_inv x := by
    dsimp only
    have hsym : (Q * symMatOfVec x * Qᵀ).IsSymm := by
      simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [(symMatOfVec_isSymm x).eq]
    rw [symMatOfVec_vecOfSymMat hsym]
    have hmul : Qᵀ * (Q * symMatOfVec x * Qᵀ) * Q = symMatOfVec x := by
      calc Qᵀ * (Q * symMatOfVec x * Qᵀ) * Q
          = (Qᵀ * Q) * symMatOfVec x * (Qᵀ * Q) := by simp [Matrix.mul_assoc]
        _ = symMatOfVec x := by rw [hQ₂, Matrix.one_mul, Matrix.mul_one]
    rw [hmul, vecOfSymMat_symMatOfVec]
  right_inv x := by
    dsimp only
    have hsym : (Qᵀ * symMatOfVec x * Q).IsSymm := by
      simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [(symMatOfVec_isSymm x).eq]
    rw [symMatOfVec_vecOfSymMat hsym]
    have hmul : Q * (Qᵀ * symMatOfVec x * Q) * Qᵀ = symMatOfVec x := by
      calc Q * (Qᵀ * symMatOfVec x * Q) * Qᵀ
          = (Q * Qᵀ) * symMatOfVec x * (Q * Qᵀ) := by simp [Matrix.mul_assoc]
        _ = symMatOfVec x := by rw [hQ₁, Matrix.one_mul, Matrix.mul_one]
    rw [hmul, vecOfSymMat_symMatOfVec]
  norm_map' x := by
    change ‖vecOfSymMat (Q * symMatOfVec x * Qᵀ)‖ = ‖x‖
    have hsym : (Q * symMatOfVec x * Qᵀ).IsSymm := by
      simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [(symMatOfVec_isSymm x).eq]
    have hsq : ‖vecOfSymMat (Q * symMatOfVec x * Qᵀ)‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 := sum_sq_symMatOfVec (vecOfSymMat (Q * symMatOfVec x * Qᵀ))
      rw [symMatOfVec_vecOfSymMat hsym, sum_sq_conj_orthogonal _ Q hQ₂,
        sum_sq_symMatOfVec] at h1
      linarith
    have h1 : 0 ≤ ‖vecOfSymMat (Q * symMatOfVec x * Qᵀ)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {N : ℕ}
    {f g : α → Matrix (Fin N) (Fin N) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a * g a := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

private lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {N : ℕ}
    {f g : α → Matrix (Fin N) (Fin N) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a - g a := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).sub
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg))

private lemma measurable_matrix_smul {α : Type*} [MeasurableSpace α] {N : ℕ}
    {c : α → ℝ} {f : α → Matrix (Fin N) (Fin N) ℝ} (hc : Measurable c) (hf : Measurable f) :
    Measurable fun a ↦ c a • f a := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  exact hc.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf))

private lemma measurable_symMatOfVec {N : ℕ} :
    Measurable (symMatOfVec (N := N)) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [symMatOfVec, Matrix.of_apply]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact measurable_const.mul ((measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _))
  · by_cases hle : i ≤ j
    · simp only [hij, ↓reduceIte, hle, ↓reduceDIte]
      exact (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _)
    · simp only [hij, ↓reduceIte, hle, ↓reduceDIte]
      exact (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _)

private def rawGoeMeasure (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (UpperIdx N))).map symMatOfVec

private instance isProbabilityMeasure_rawGoeMeasure (N : ℕ) :
    IsProbabilityMeasure (rawGoeMeasure N) :=
  ⟨by rw [rawGoeMeasure, Measure.map_apply measurable_symMatOfVec MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma rawGoeMeasure_map_conj {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ₁ : Q * Qᵀ = 1) (hQ₂ : Qᵀ * Q = 1) :
    (rawGoeMeasure N).map (fun M ↦ Q * M * Qᵀ) = rawGoeMeasure N := by
  have hmeas_conj : Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ Q * M * Qᵀ) :=
    measurable_matrix_mul (measurable_matrix_mul measurable_const measurable_id) measurable_const
  rw [rawGoeMeasure, Measure.map_map hmeas_conj measurable_symMatOfVec]
  have hcomp :
      (fun M : Matrix (Fin N) (Fin N) ℝ ↦ Q * M * Qᵀ) ∘ symMatOfVec =
        symMatOfVec ∘ conjSymEquiv Q hQ₁ hQ₂ := by
    funext x
    simp only [Function.comp_apply, conjSymEquiv, LinearIsometryEquiv.coe_mk]
    have hsym : (Q * symMatOfVec x * Qᵀ).IsSymm := by
      simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [(symMatOfVec_isSymm x).eq]
    exact (symMatOfVec_vecOfSymMat hsym).symm
  rw [hcomp, ← Measure.map_map measurable_symMatOfVec
    (conjSymEquiv Q hQ₁ hQ₂).continuous.measurable, stdGaussian_map]

/-! ### Block symmetric matrices, Householder reflections, and Fubini invariance -/

private def blockSymMatrix {m : ℕ} (d : ℝ) (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases d v j) (fun i' ↦ Fin.cases (v i') (fun j' ↦ A i' j') j) i

private lemma blockSymMatrix_zero_zero {m : ℕ} (d : ℝ) (v : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) : blockSymMatrix d v A 0 0 = d := rfl

private lemma blockSymMatrix_zero_succ {m : ℕ} (d : ℝ) (v : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : blockSymMatrix d v A 0 j.succ = v j := rfl

private lemma blockSymMatrix_succ_zero {m : ℕ} (d : ℝ) (v : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : blockSymMatrix d v A i.succ 0 = v i := rfl

private lemma blockSymMatrix_succ_succ {m : ℕ} (d : ℝ) (v : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    blockSymMatrix d v A i.succ j.succ = A i j := rfl

private lemma blockSymMatrix_eq_self {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.IsSymm) :
    blockSymMatrix (M 0 0) (fun i ↦ M i.succ 0) (M.submatrix Fin.succ Fin.succ) = M := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases rfl (fun j' ↦ ?_) j
    simp only [blockSymMatrix_zero_succ]
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM 0) j'.succ
  · refine Fin.cases rfl (fun j' ↦ rfl) j

private lemma measurable_blockSymMatrix {m : ℕ} :
    Measurable (fun p : ℝ × (Fin m → ℝ) × Matrix (Fin m) (Fin m) ℝ ↦
      blockSymMatrix p.1 p.2.1 p.2.2) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact measurable_fst
    · exact (measurable_pi_apply j').comp (measurable_fst.comp measurable_snd)
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact (measurable_pi_apply i').comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply j').comp
        ((measurable_pi_apply i').comp (measurable_snd.comp measurable_snd))

private def blockDiagOrth {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ H i' j') j) i

private lemma blockDiagOrth_transpose {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (blockDiagOrth H)ᵀ = blockDiagOrth Hᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiagOrth]

private lemma blockDiagOrth_mul {m : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin m) ℝ) :
    blockDiagOrth H₁ * blockDiagOrth H₂ = blockDiagOrth (H₁ * H₂) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiagOrth, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockDiagOrth_one {m : ℕ} :
    blockDiagOrth (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiagOrth, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private lemma blockDiagOrth_mulVec_single_zero {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    blockDiagOrth H *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℝ) = Pi.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
    simp [blockDiagOrth, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma blockDiagOrth_conj_blockSymMatrix {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (d : ℝ) (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    blockDiagOrth H * blockSymMatrix d v A * (blockDiagOrth H)ᵀ =
      blockSymMatrix d (H *ᵥ v) (H * A * Hᵀ) := by
  rw [blockDiagOrth_transpose]
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockDiagOrth, blockSymMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [blockDiagOrth, blockSymMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, mul_comm]
  · simp [blockDiagOrth, blockSymMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  · simp [blockDiagOrth, blockSymMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

private def householderMat {k : ℕ} (v : Fin (k + 1) → ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let u : Fin (k + 1) → ℝ := v - ‖WithLp.toLp 2 v‖ • Pi.single 0 1
  if u = 0 then 1 else 1 - (2 / (u ⬝ᵥ u)) • Matrix.of fun i j ↦ u i * u j

private lemma householderMat_isSymm {k : ℕ} (v : Fin (k + 1) → ℝ) :
    (householderMat v).IsSymm := by
  unfold householderMat
  dsimp only
  split_ifs
  · exact Matrix.isSymm_one
  · ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, mul_comm]

private lemma householderMat_mul_self {k : ℕ} (v : Fin (k + 1) → ℝ) :
    householderMat v * householderMat v = 1 := by
  unfold householderMat
  dsimp only
  set u : Fin (k + 1) → ℝ := v - ‖WithLp.toLp 2 v‖ • Pi.single 0 1
  split_ifs with hu
  · simp
  · have hu_pos : 0 < u ⬝ᵥ u := by
      have hne : ∃ i, u i ≠ 0 := by
        by_contra h
        push Not at h
        exact hu (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      calc (0 : ℝ) < u i₀ * u i₀ := mul_self_pos.mpr hi₀
        _ ≤ ∑ i : Fin (k + 1), u i * u i :=
            Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ i₀)
    have hu_ne : u ⬝ᵥ u ≠ 0 := ne_of_gt hu_pos
    let P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦ u i * u j
    have hP2 : P * P = (u ⬝ᵥ u) • P := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
      calc ∑ l : Fin (k + 1), u i * u l * (u l * u j)
          = ∑ l : Fin (k + 1), (u l * u l) * (u i * u j) :=
            Finset.sum_congr rfl fun l _ ↦ by ring
        _ = (∑ l : Fin (k + 1), u l * u l) * (u i * u j) := (Finset.sum_mul _ _ _).symm
    let c : ℝ := 2 / (u ⬝ᵥ u)
    calc (1 - c • P) * (1 - c • P)
        = 1 - (2 * c) • P + (c * c) • (P * P) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          ext i j; simp; ring
      _ = 1 - (2 * c) • P + (c * c * (u ⬝ᵥ u)) • P := by rw [hP2, smul_smul]
      _ = 1 := by
          have hc : c * c * (u ⬝ᵥ u) = 2 * c := by
            simp only [c]; field_simp [hu_ne]
          rw [hc, sub_add_cancel]

private lemma householderMat_mulVec {k : ℕ} (v : Fin (k + 1) → ℝ) :
    householderMat v *ᵥ v = ‖WithLp.toLp 2 v‖ • Pi.single 0 1 := by
  unfold householderMat
  dsimp only
  set r : ℝ := ‖WithLp.toLp 2 v‖
  set e₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  set u : Fin (k + 1) → ℝ := v - r • e₀
  split_ifs with hu
  · rw [Matrix.one_mulVec]
    exact sub_eq_zero.mp hu
  · have hu_pos : 0 < u ⬝ᵥ u := by
      have hne : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      calc (0 : ℝ) < u i₀ * u i₀ := mul_self_pos.mpr hi₀
        _ ≤ ∑ i : Fin (k + 1), u i * u i :=
            Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ i₀)
    have hu_ne : u ⬝ᵥ u ≠ 0 := ne_of_gt hu_pos
    have hvv : v ⬝ᵥ v = r ^ 2 := by
      rw [show r ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 from rfl, EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    have hev : e₀ ⬝ᵥ v = v 0 := by simp [e₀, dotProduct, Pi.single_apply]
    have hve : v ⬝ᵥ e₀ = v 0 := by simp [e₀, dotProduct, Pi.single_apply]
    have hee : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
    have huu : u ⬝ᵥ u = 2 * (r ^ 2 - r * v 0) := by
      simp only [u, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hvv, hev, hve, hee]
      ring
    have huv : u ⬝ᵥ v = r ^ 2 - r * v 0 := by
      simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul, hvv, hev]
    have hfactor : 2 / (u ⬝ᵥ u) * (u ⬝ᵥ v) = 1 := by
      have hne : r ^ 2 - r * v 0 ≠ 0 := by
        intro h0; apply hu_ne; rw [huu, h0, mul_zero]
      rw [huu, huv, show 2 / (2 * (r ^ 2 - r * v 0)) * (r ^ 2 - r * v 0) =
        (2 * (r ^ 2 - r * v 0)) / (2 * (r ^ 2 - r * v 0)) by ring,
        div_self (mul_ne_zero two_ne_zero hne)]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ((Matrix.of fun a b ↦ u a * u b) *ᵥ v) i = u i * (u ⬝ᵥ v) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, show 2 / (u ⬝ᵥ u) * (u i * (u ⬝ᵥ v)) = (2 / (u ⬝ᵥ u) * (u ⬝ᵥ v)) * u i by ring,
      hfactor, one_mul]
    simp [u]

private lemma measurable_householderMat {k : ℕ} :
    Measurable (householderMat (k := k)) := by
  let u : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
    fun v ↦ v - ‖WithLp.toLp 2 v‖ • Pi.single 0 1
  have hu_cont : Continuous u := by fun_prop
  have hset : MeasurableSet {v : Fin (k + 1) → ℝ | u v = 0} :=
    isClosed_singleton.preimage hu_cont |>.measurableSet
  have hdot_meas : Measurable (fun v : Fin (k + 1) → ℝ ↦ u v ⬝ᵥ u v) :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hu_cont.measurable).mul
        ((measurable_pi_apply i).comp hu_cont.measurable)
  have houter : Measurable (fun v : Fin (k + 1) → ℝ ↦ Matrix.of fun i j ↦ u v i * u v j) :=
    Matrix.measurable_iff.mpr fun i j ↦
      ((measurable_pi_apply i).comp hu_cont.measurable).mul
        ((measurable_pi_apply j).comp hu_cont.measurable)
  have hbranch : Measurable (fun v : Fin (k + 1) → ℝ ↦
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) -
        (2 / (u v ⬝ᵥ u v)) • Matrix.of fun i j ↦ u v i * u v j) :=
    measurable_matrix_sub measurable_const
      (measurable_matrix_smul (measurable_const.div hdot_meas) houter)
  exact Measurable.ite hset measurable_const hbranch

private lemma map_prod_snd_invariant {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure Q]
    (Φ : α → β → β) (hΦ : Measurable (fun p : α × β ↦ Φ p.1 p.2))
    (hQ : ∀ a, Q.map (Φ a) = Q) :
    (P.prod Q).map (fun p : α × β ↦ (p.1, Φ p.1 p.2)) = P.prod Q := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_fst.prodMk hΦ) hs,
    Measure.prod_apply (hs.preimage (measurable_fst.prodMk hΦ)), Measure.prod_apply hs]
  refine lintegral_congr fun a ↦ ?_
  have hsect : MeasurableSet (Prod.mk a ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  have hΦa : Measurable (Φ a) := hΦ.comp (measurable_const.prodMk measurable_id)
  conv_rhs => rw [← hQ a, Measure.map_apply hΦa hsect]
  rfl

/-! ### Block decomposition of `rawGoeMeasure (m + 1)` -/

private def splitUpperEquiv (m : ℕ) : UpperIdx (m + 1) ≃ Unit ⊕ Fin m ⊕ UpperIdx m where
  toFun p :=
    match p with
    | ⟨(i, j), hij⟩ =>
      if hi : i = 0 then
        if hj : j = 0 then Sum.inl ()
        else Sum.inr (Sum.inl (j.pred hj))
      else
        Sum.inr (Sum.inr ⟨(i.pred hi, j.pred (by
          intro hj; subst hj
          exact hi (Fin.le_zero_iff.mp hij))),
          Nat.sub_le_sub_right hij 1⟩)
  invFun s :=
    match s with
    | Sum.inl () => ⟨(0, 0), le_rfl⟩
    | Sum.inr (Sum.inl j) => ⟨(0, j.succ), Fin.zero_le _⟩
    | Sum.inr (Sum.inr q) => ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_le_succ_iff.mpr q.2⟩
  left_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    · simp [hi]
  right_inv := by
    rintro (⟨⟩ | j | ⟨⟨i, j⟩, hij⟩)
    · simp
    · simp
    · simp

private lemma rawGoeMeasure_succ (m : ℕ) :
    rawGoeMeasure (m + 1) =
      ((gaussianReal 0 2).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (rawGoeMeasure m))).map
          (fun p ↦ blockSymMatrix p.1 p.2.1.ofLp p.2.2) := by
  let μU : Measure (UpperIdx (m + 1) → ℝ) := Measure.pi fun _ : UpperIdx (m + 1) ↦ gaussianReal 0 1
  let μ0 : Measure (Unit → ℝ) := Measure.pi fun _ : Unit ↦ gaussianReal 0 1
  let μ1 : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let μ2 : Measure (UpperIdx m → ℝ) := Measure.pi fun _ : UpperIdx m ↦ gaussianReal 0 1
  have h1 :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (splitUpperEquiv m))
        μU (Measure.pi fun _ : Unit ⊕ Fin m ⊕ UpperIdx m ↦ gaussianReal 0 1) :=
    measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) (splitUpperEquiv m)
  have h2 :
      MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin m ⊕ UpperIdx m ↦ ℝ))
        (Measure.pi fun _ : Unit ⊕ Fin m ⊕ UpperIdx m ↦ gaussianReal 0 1)
        (μ0.prod (Measure.pi fun _ : Fin m ⊕ UpperIdx m ↦ gaussianReal 0 1)) :=
    measurePreserving_sumPiEquivProdPi _
  have h3 :
      MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ UpperIdx m ↦ ℝ))
        (Measure.pi fun _ : Fin m ⊕ UpperIdx m ↦ gaussianReal 0 1)
        (μ1.prod μ2) :=
    measurePreserving_sumPiEquivProdPi _
  have hsplit_mp :
      MeasurePreserving
        (fun x : UpperIdx (m + 1) → ℝ ↦
          (x ⟨(0, 0), le_rfl⟩,
            (fun j : Fin m ↦ x ⟨(0, j.succ), Fin.zero_le _⟩,
              fun q : UpperIdx m ↦
                x ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_le_succ_iff.mpr q.2⟩)))
        μU ((gaussianReal 0 1).prod (μ1.prod μ2)) := by
    have hcomp :=
      ((measurePreserving_funUnique (gaussianReal 0 1) Unit).prod h3).comp (h2.comp h1)
    convert hcomp using 1
    funext x
    simp only [Function.comp_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x ⟨(0, 0), le_rfl⟩ =
        Equiv.piCongrLeft (fun _ ↦ ℝ) (splitUpperEquiv m) x (Sum.inl ())
      rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
    · funext j
      change x ⟨(0, j.succ), Fin.zero_le _⟩ =
        Equiv.piCongrLeft (fun _ ↦ ℝ) (splitUpperEquiv m) x (Sum.inr (Sum.inl j))
      rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
    · funext q
      change x ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_le_succ_iff.mpr q.2⟩ =
        Equiv.piCongrLeft (fun _ ↦ ℝ) (splitUpperEquiv m) x (Sum.inr (Sum.inr q))
      rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
  have hsqrt2 :
      MeasurePreserving (fun t : ℝ ↦ Real.sqrt 2 * t) (gaussianReal 0 1) (gaussianReal 0 2) := by
    refine ⟨by fun_prop, ?_⟩
    have hid : HasLaw (fun t : ℝ ↦ t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hlaw := gaussianReal_const_mul hid (Real.sqrt 2)
    have hvar : NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) * 1 = (2 : ℝ≥0) := by
      rw [mul_one]; exact NNReal.eq (Real.sq_sqrt (by norm_num))
    convert hlaw.map_eq using 2
    · simp
    · exact hvar.symm
  have hmp_v : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
      μ1 (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hmp_M : MeasurePreserving
      (fun z : UpperIdx m → ℝ ↦ symMatOfVec (WithLp.toLp 2 z)) μ2 (rawGoeMeasure m) :=
    ⟨measurable_symMatOfVec.comp (by fun_prop), by
      rw [rawGoeMeasure, ← map_pi_eq_stdGaussian,
        Measure.map_map measurable_symMatOfVec (by fun_prop)]; rfl⟩
  have htotal :
      MeasurePreserving
        (fun x : UpperIdx (m + 1) → ℝ ↦
          (Real.sqrt 2 * x ⟨(0, 0), le_rfl⟩,
            (WithLp.toLp 2 (fun j : Fin m ↦ x ⟨(0, j.succ), Fin.zero_le _⟩),
              symMatOfVec (WithLp.toLp 2 fun q : UpperIdx m ↦
                x ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_le_succ_iff.mpr q.2⟩))))
        μU
        ((gaussianReal 0 2).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (rawGoeMeasure m))) :=
    (hsqrt2.prod (hmp_v.prod hmp_M)).comp hsplit_mp
  have hmeas_b :
      Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) × Matrix (Fin m) (Fin m) ℝ ↦
        blockSymMatrix p.1 p.2.1.ofLp p.2.2) :=
    measurable_blockSymMatrix.comp
      (measurable_fst.prodMk (((WithLp.measurable_ofLp 2 _).comp measurable_fst).comp measurable_snd
        |>.prodMk (measurable_snd.comp measurable_snd)))
  rw [← htotal.map_eq, Measure.map_map hmeas_b htotal.measurable]
  rw [rawGoeMeasure, ← map_pi_eq_stdGaussian, Measure.map_map measurable_symMatOfVec (by fun_prop)]
  congr 1
  funext x
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [symMatOfVec, blockSymMatrix]
  · simp [symMatOfVec, blockSymMatrix, (Fin.succ_ne_zero j').symm]
  · simp [symMatOfVec, blockSymMatrix, Fin.succ_ne_zero i', (Fin.succ_pos i').not_ge]
  · simp only [Function.comp_apply, symMatOfVec, blockSymMatrix_succ_succ, Matrix.of_apply,
      Fin.succ_inj, Fin.succ_le_succ_iff]

/-! ### Recursive Householder tridiagonalization and Dumitriu--Edelman law identity -/

private def householderTridiag :
    (N : ℕ) → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ
  | 0, M => M
  | 1, M => M
  | k + 2, M =>
    let d := M 0 0
    let v : Fin (k + 1) → ℝ := fun i ↦ M i.succ 0
    let M' := M.submatrix Fin.succ Fin.succ
    let H := householderMat v
    blockSymMatrix d (‖WithLp.toLp 2 v‖ • Pi.single 0 1)
      (householderTridiag (k + 1) (H * M' * Hᵀ))

private def householderOrth :
    (N : ℕ) → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | 1, _ => 1
  | k + 2, M =>
    let v : Fin (k + 1) → ℝ := fun i ↦ M i.succ 0
    let M' := M.submatrix Fin.succ Fin.succ
    let H := householderMat v
    blockDiagOrth (householderOrth (k + 1) (H * M' * Hᵀ)) * blockDiagOrth H

private lemma householderOrth_orth : ∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ),
    householderOrth N M * (householderOrth N M)ᵀ = 1 ∧
      (householderOrth N M)ᵀ * householderOrth N M = 1
  | 0, _ => by simp [householderOrth]
  | 1, _ => by simp [householderOrth]
  | k + 2, M => by
    simp only [householderOrth]
    set v : Fin (k + 1) → ℝ := fun i ↦ M i.succ 0
    set M' := M.submatrix Fin.succ Fin.succ
    set H := householderMat v
    set R := householderOrth (k + 1) (H * M' * Hᵀ)
    have hR := householderOrth_orth (k + 1) (H * M' * Hᵀ)
    have hHsym : Hᵀ = H := householderMat_isSymm v
    have hH1 : H * Hᵀ = 1 := by rw [hHsym, householderMat_mul_self]
    have hH2 : Hᵀ * H = 1 := by rw [hHsym, householderMat_mul_self]
    rw [blockDiagOrth_mul, blockDiagOrth_transpose, blockDiagOrth_mul]
    have h1 : (R * H) * (R * H)ᵀ = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H, hH1, Matrix.one_mul, hR.1]
    have h2 : (R * H)ᵀ * (R * H) = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR.2, Matrix.one_mul, hH2]
    exact ⟨by rw [h1, blockDiagOrth_one], by rw [blockDiagOrth_mul, h2, blockDiagOrth_one]⟩

private lemma householderOrth_mulVec_single_zero :
    ∀ (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
      householderOrth (k + 1) M *ᵥ Pi.single 0 1 = Pi.single 0 1
  | 0, _ => by ext i; rw [Fin.eq_zero i]; simp [householderOrth]
  | k + 1, M => by
    simp only [householderOrth, blockDiagOrth_mul]
    exact blockDiagOrth_mulVec_single_zero _

private lemma householderOrth_conj_eq_tridiag :
    ∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ), M.IsSymm →
      householderOrth N M * M * (householderOrth N M)ᵀ = householderTridiag N M
  | 0, M, _ => by simp [householderOrth, householderTridiag]
  | 1, M, _ => by simp [householderOrth, householderTridiag]
  | k + 2, M, hM => by
    simp only [householderOrth, householderTridiag]
    set d := M 0 0
    set v : Fin (k + 1) → ℝ := fun i ↦ M i.succ 0
    set M' := M.submatrix Fin.succ Fin.succ
    set H := householderMat v
    set M₁ := H * M' * Hᵀ
    set R := householderOrth (k + 1) M₁
    have hM'sym : M'.IsSymm := by
      ext i j
      simpa [M', Matrix.transpose_apply] using congr_fun (congr_fun hM i.succ) j.succ
    have hM₁sym : M₁.IsSymm := by
      simp only [M₁, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc, hM'sym.eq]
    have hIH := householderOrth_conj_eq_tridiag (k + 1) M₁ hM₁sym
    have hR0 := householderOrth_mulVec_single_zero k M₁
    have hMblock : M = blockSymMatrix d v M' := (blockSymMatrix_eq_self hM).symm
    calc (blockDiagOrth R * blockDiagOrth H) * M * (blockDiagOrth R * blockDiagOrth H)ᵀ
        = blockDiagOrth R * (blockDiagOrth H * blockSymMatrix d v M' * (blockDiagOrth H)ᵀ) *
            (blockDiagOrth R)ᵀ := by
          conv_lhs => rw [hMblock]
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = blockDiagOrth R * blockSymMatrix d (H *ᵥ v) M₁ * (blockDiagOrth R)ᵀ := by
          rw [blockDiagOrth_conj_blockSymMatrix]
      _ = blockSymMatrix d (R *ᵥ (H *ᵥ v)) (R * M₁ * Rᵀ) :=
          blockDiagOrth_conj_blockSymMatrix R d (H *ᵥ v) M₁
      _ = blockSymMatrix d (‖WithLp.toLp 2 v‖ • Pi.single 0 1) (householderTridiag (k + 1) M₁) := by
          rw [householderMat_mulVec, Matrix.mulVec_smul, hR0, hIH]

private lemma measurable_householderTridiag : ∀ N : ℕ, Measurable (householderTridiag N)
  | 0 => measurable_id
  | 1 => measurable_id
  | k + 2 => by
    have hd : Measurable (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ ↦ M 0 0) :=
      (measurable_pi_apply 0).comp (measurable_pi_apply 0)
    have hv : Measurable (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ ↦
        fun i : Fin (k + 1) ↦ M i.succ 0) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply 0).comp (measurable_pi_apply i.succ)
    have hM' : Measurable (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ ↦
        M.submatrix Fin.succ Fin.succ) :=
      Matrix.measurable_iff.mpr fun i j ↦
        (measurable_pi_apply j.succ).comp (measurable_pi_apply i.succ)
    have hH : Measurable (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ ↦
        householderMat fun i : Fin (k + 1) ↦ M i.succ 0) :=
      measurable_householderMat.comp hv
    have hnorm : Measurable (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ ↦
        ‖WithLp.toLp 2 (fun i : Fin (k + 1) ↦ M i.succ 0)‖ •
          (Pi.single 0 1 : Fin (k + 1) → ℝ)) :=
      (((by fun_prop : Measurable fun v : Fin (k + 1) → ℝ ↦ ‖WithLp.toLp 2 v‖).comp hv).smul
        measurable_const)
    have htr : Measurable (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ ↦
        (householderMat fun i : Fin (k + 1) ↦ M i.succ 0)ᵀ) :=
      Matrix.measurable_iff.mpr fun i j ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hH)
    have hconj : Measurable (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ ↦
        let H := householderMat fun i : Fin (k + 1) ↦ M i.succ 0
        H * M.submatrix Fin.succ Fin.succ * Hᵀ) :=
      measurable_matrix_mul (measurable_matrix_mul hH hM') htr
    exact measurable_blockSymMatrix.comp
      (hd.prodMk (hnorm.prodMk ((measurable_householderTridiag (k + 1)).comp hconj)))

private lemma tridiagMatrix_cons {k : ℕ} (d₀ r₀ : ℝ) (d' : Fin (k + 1) → ℝ)
    (e' : Fin k → ℝ) :
    blockSymMatrix d₀ (r₀ • Pi.single 0 1) (tridiagMatrix (k + 1) d' e') =
      tridiagMatrix (k + 2) (Fin.cons d₀ d') (Fin.cons r₀ e') := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockSymMatrix, tridiagMatrix]
  · simp only [blockSymMatrix_zero_succ, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      tridiagMatrix_def, (Fin.succ_ne_zero j').symm, ↓reduceIte, Fin.val_zero, zero_add,
      Fin.val_succ]
    refine Fin.cases ?_ (fun j'' ↦ ?_) j'
    · simp
    · simp [Fin.succ_ne_zero]
  · simp only [blockSymMatrix_succ_zero, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      tridiagMatrix_def, Fin.succ_ne_zero, ↓reduceIte, Fin.val_zero, zero_add, Fin.val_succ]
    refine Fin.cases ?_ (fun i'' ↦ ?_) i'
    · simp
    · simp [Fin.succ_ne_zero]
  · simp only [blockSymMatrix_succ_succ, tridiagMatrix_def, Fin.succ_inj, Fin.val_succ,
      Nat.add_right_cancel_iff]
    by_cases hij : i' = j'
    · subst hij; simp
    · by_cases h1 : i'.val + 1 = j'.val
      · simp only [hij, ↓reduceIte, h1, ↓reduceDIte]
        have heq : (⟨j'.val, by omega⟩ : Fin (k + 1)) = (⟨i'.val, by omega⟩ : Fin k).succ :=
          Fin.ext h1.symm
        rw [heq, Fin.cons_succ]
      · by_cases h2 : j'.val + 1 = i'.val
        · simp only [hij, ↓reduceIte, h1, ↓reduceDIte, h2]
          have heq : (⟨i'.val, by omega⟩ : Fin (k + 1)) = (⟨j'.val, by omega⟩ : Fin k).succ :=
            Fin.ext h2.symm
          rw [heq, Fin.cons_succ]
        · simp [hij, h1, h2]

private lemma measurable_tridiagMatrix (N : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦ tridiagMatrix N p.1 p.2) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [tridiagMatrix_def]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact (measurable_pi_apply j).comp measurable_fst
  · by_cases h1 : i.val + 1 = j.val
    · simp only [hij, ↓reduceIte, h1, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd
    · by_cases h2 : j.val + 1 = i.val
      · simp only [hij, ↓reduceIte, h1, ↓reduceDIte, h2]
        exact (measurable_pi_apply _).comp measurable_snd
      · simp only [hij, ↓reduceIte, h1, ↓reduceDIte, h2]
        exact measurable_const

private lemma measurable_fin_cons {m : ℕ} :
    Measurable (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  measurable_pi_iff.mpr fun i ↦
    Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i

private lemma dumitriuEdelmanDiagMeasure_succ (m : ℕ) :
    ((gaussianReal 0 2).prod (dumitriuEdelmanDiagMeasure m)).map
      (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) =
      dumitriuEdelmanDiagMeasure (m + 1) := by
  rw [dumitriuEdelmanDiagMeasure_def, dumitriuEdelmanDiagMeasure_def]
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 2) 0).symm
  convert h.map_eq using 1
  congr 1
  funext ⟨a, f⟩
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]

private lemma dumitriuEdelmanSubdiagMeasure_succ (k : ℕ) :
    ((chiMeasure ((k + 1 : ℕ) : ℝ) 1).prod (dumitriuEdelmanSubdiagMeasure (k + 1))).map
      (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) =
      dumitriuEdelmanSubdiagMeasure (k + 2) := by
  have _ : ∀ i : Fin (k + 1), IsProbabilityMeasure (chiMeasure ((k + 2 - 1 - i.val : ℕ) : ℝ) 1) :=
    fun i ↦ isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
  have h := (measurePreserving_piFinSuccAbove
    (fun i : Fin (k + 1) ↦ chiMeasure ((k + 2 - 1 - i.val : ℕ) : ℝ) 1) 0).symm
  rw [dumitriuEdelmanSubdiagMeasure_def, dumitriuEdelmanSubdiagMeasure_def]
  convert h.map_eq using 1
  · congr 1
    · funext ⟨a, f⟩
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
    · congr 2
      funext j
      simp only [Fin.succAbove_zero, Fin.val_succ]
      congr 2; omega
  · rfl

private lemma rawGoeMeasure_map_householderTridiag : ∀ N : ℕ,
    (rawGoeMeasure N).map (householderTridiag N) =
      (dumitriuEdelmanMeasure N).map (fun p ↦ tridiagMatrix N p.1 p.2)
  | 0 => by
    have htriv : ∀ A B : Matrix (Fin 0) (Fin 0) ℝ, A = B := fun _ _ ↦ by
      ext i; exact Fin.elim0 i
    have hconst : (fun _ : Matrix (Fin 0) (Fin 0) ℝ ↦ (0 : Matrix (Fin 0) (Fin 0) ℝ)) =
        householderTridiag 0 := funext fun A ↦ htriv 0 A
    have hconst2 : (fun _ : (Fin 0 → ℝ) × (Fin 0 → ℝ) ↦ (0 : Matrix (Fin 0) (Fin 0) ℝ)) =
        (fun p ↦ tridiagMatrix 0 p.1 p.2) := funext fun p ↦ htriv 0 _
    rw [← hconst, ← hconst2, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | 1 => by
    rw [rawGoeMeasure_succ 0]
    have hmeas_b :
        Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 0) × Matrix (Fin 0) (Fin 0) ℝ ↦
          blockSymMatrix p.1 p.2.1.ofLp p.2.2) :=
      measurable_blockSymMatrix.comp
        (measurable_fst.prodMk
          (((WithLp.measurable_ofLp 2 _).comp measurable_fst).comp measurable_snd
            |>.prodMk (measurable_snd.comp measurable_snd)))
    rw [Measure.map_map (measurable_householderTridiag 1) hmeas_b]
    have hL :
        (householderTridiag 1 ∘ fun p : ℝ × EuclideanSpace ℝ (Fin 0) × Matrix (Fin 0) (Fin 0) ℝ ↦
            blockSymMatrix p.1 p.2.1.ofLp p.2.2) =
          (fun d : ℝ ↦ Matrix.of fun (_ _ : Fin 1) ↦ d) ∘ Prod.fst := by
      funext ⟨d, v, M⟩
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      rfl
    have hmeas_mat : Measurable (fun d : ℝ ↦ Matrix.of fun (_ _ : Fin 1) ↦ d) :=
      Matrix.measurable_iff.mpr fun _ _ ↦ measurable_id
    rw [hL, ← Measure.map_map hmeas_mat measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
    have hR :
        (fun p : (Fin 1 → ℝ) × (Fin 0 → ℝ) ↦ tridiagMatrix 1 p.1 p.2) =
          (fun d : ℝ ↦ Matrix.of fun (_ _ : Fin 1) ↦ d) ∘ (fun f : Fin 1 → ℝ ↦ f 0) ∘ Prod.fst := by
      funext ⟨d, e⟩
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [tridiagMatrix]
    rw [hR, dumitriuEdelmanMeasure_def, ← Measure.map_map hmeas_mat (by fun_prop),
      ← Measure.map_map (measurable_pi_apply 0) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, dumitriuEdelmanDiagMeasure_def]
    have hmp_eq :
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 2).map (fun f : Fin 1 → ℝ ↦ f 0) =
          gaussianReal 0 2 :=
      (measurePreserving_funUnique (gaussianReal 0 2) (Fin 1)).map_eq
    rw [hmp_eq]
  | k + 2 => by
    have hIH := rawGoeMeasure_map_householderTridiag (k + 1)
    let E := EuclideanSpace ℝ (Fin (k + 1))
    let Mat := Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ
    let νd : Measure ℝ := gaussianReal 0 2
    let νv : Measure E := stdGaussian E
    let νM : Measure Mat := rawGoeMeasure (k + 1)
    have hmeas_b :
        Measurable (fun p : ℝ × E × Mat ↦ blockSymMatrix p.1 p.2.1.ofLp p.2.2) :=
      measurable_blockSymMatrix.comp
        (measurable_fst.prodMk
          (((WithLp.measurable_ofLp 2 _).comp measurable_fst).comp measurable_snd
            |>.prodMk (measurable_snd.comp measurable_snd)))
    rw [rawGoeMeasure_succ (k + 1), Measure.map_map (measurable_householderTridiag (k + 2)) hmeas_b]
    let Φ : E → Mat → Mat := fun v M ↦
      householderMat v.ofLp * M * (householderMat v.ofLp)ᵀ
    have hΦ_meas : Measurable (fun p : E × Mat ↦ Φ p.1 p.2) := by
      have hH : Measurable (fun p : E × Mat ↦ householderMat p.1.ofLp) :=
        measurable_householderMat.comp ((WithLp.measurable_ofLp 2 _).comp measurable_fst)
      have htr : Measurable (fun p : E × Mat ↦ (householderMat p.1.ofLp)ᵀ) :=
        Matrix.measurable_iff.mpr fun i j ↦
          (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hH)
      exact measurable_matrix_mul (measurable_matrix_mul hH measurable_snd) htr
    have hΦ_inv : ∀ v : E, νM.map (Φ v) = νM := fun v ↦ by
      have hsym : (householderMat v.ofLp)ᵀ = householderMat v.ofLp := householderMat_isSymm _
      exact rawGoeMeasure_map_conj (householderMat v.ofLp)
        (by rw [hsym, householderMat_mul_self]) (by rw [hsym, householderMat_mul_self])
    have hfub : (νv.prod νM).map (fun p : E × Mat ↦ (p.1, Φ p.1 p.2)) = νv.prod νM :=
      map_prod_snd_invariant νv νM Φ hΦ_meas hΦ_inv
    have hmp3 :
        MeasurePreserving (fun p : ℝ × E × Mat ↦ (p.1, (p.2.1, Φ p.2.1 p.2.2)))
          (νd.prod (νv.prod νM)) (νd.prod (νv.prod νM)) :=
      (MeasurePreserving.id νd).prod
        (⟨measurable_fst.prodMk hΦ_meas, hfub⟩ :
          MeasurePreserving (fun p : E × Mat ↦ (p.1, Φ p.1 p.2)) (νv.prod νM) (νv.prod νM))
    let Ψ : ℝ × E × Mat → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun p ↦
      blockSymMatrix p.1 (‖p.2.1‖ • Pi.single 0 1) (householderTridiag (k + 1) p.2.2)
    have hΨ_meas : Measurable Ψ :=
      measurable_blockSymMatrix.comp
        (measurable_fst.prodMk
          (((continuous_norm.measurable.comp (measurable_fst.comp measurable_snd)).smul
            measurable_const).prodMk
            ((measurable_householderTridiag (k + 1)).comp (measurable_snd.comp measurable_snd))))
    have hcomp_eq :
        (householderTridiag (k + 2) ∘ fun p : ℝ × E × Mat ↦ blockSymMatrix p.1 p.2.1.ofLp p.2.2) =
          Ψ ∘ fun p : ℝ × E × Mat ↦ (p.1, (p.2.1, Φ p.2.1 p.2.2)) := by
      funext ⟨d, v, M'⟩
      simp only [Function.comp_apply, Ψ, Φ, householderTridiag, blockSymMatrix_zero_zero]
      have hv_eq : (fun i : Fin (k + 1) ↦ blockSymMatrix d v.ofLp M' i.succ 0) = v.ofLp := rfl
      have hM'_eq : (blockSymMatrix d v.ofLp M').submatrix Fin.succ Fin.succ = M' := rfl
      rw [hv_eq, hM'_eq, WithLp.toLp_ofLp]
    rw [hcomp_eq, ← Measure.map_map hΨ_meas hmp3.measurable, hmp3.map_eq]
    let Ψ₂ : ℝ × ℝ × Mat → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun p ↦
      blockSymMatrix p.1 (p.2.1 • Pi.single 0 1) p.2.2
    have hΨ₂_meas : Measurable Ψ₂ :=
      measurable_blockSymMatrix.comp
        (measurable_fst.prodMk
          (((measurable_fst.comp measurable_snd).smul measurable_const).prodMk
            (measurable_snd.comp measurable_snd)))
    have _ : IsProbabilityMeasure (chiMeasure ((k + 1 : ℕ) : ℝ) 1) :=
      isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
    have _ : IsProbabilityMeasure
        (dumitriuEdelmanMeasure (k + 1) : Measure ((Fin (k + 1) → ℝ) × (Fin k → ℝ))) :=
      isProbabilityMeasure_dumitriuEdelmanMeasure (k + 1)
    have _ : IsProbabilityMeasure
        (dumitriuEdelmanSubdiagMeasure (k + 1) : Measure (Fin k → ℝ)) :=
      isProbabilityMeasure_dumitriuEdelmanSubdiagMeasure (k + 1)
    have hnorm_map : νv.map (fun v : E ↦ ‖v‖) = chiMeasure ((k + 1 : ℕ) : ℝ) 1 := by
      simp [νv, E]
    have hmp_prod :
        MeasurePreserving
          (Prod.map id (Prod.map (fun v : E ↦ ‖v‖) (householderTridiag (k + 1))))
          (νd.prod (νv.prod νM))
          (νd.prod ((chiMeasure ((k + 1 : ℕ) : ℝ) 1).prod
            ((dumitriuEdelmanMeasure (k + 1)).map (fun p ↦ tridiagMatrix (k + 1) p.1 p.2)))) :=
      (MeasurePreserving.id νd).prod
        (MeasurePreserving.prod ⟨continuous_norm.measurable, hnorm_map⟩
          ⟨measurable_householderTridiag (k + 1), hIH⟩)
    have hΨ_factor : Ψ = Ψ₂ ∘ Prod.map id (Prod.map (fun v : E ↦ ‖v‖)
        (householderTridiag (k + 1))) := rfl
    rw [hΨ_factor, ← Measure.map_map hΨ₂_meas hmp_prod.measurable, hmp_prod.map_eq]
    have hmp_tri :
        MeasurePreserving
          (Prod.map id (Prod.map id (fun p : (Fin (k + 1) → ℝ) × (Fin k → ℝ) ↦
            tridiagMatrix (k + 1) p.1 p.2)))
          (νd.prod ((chiMeasure ((k + 1 : ℕ) : ℝ) 1).prod (dumitriuEdelmanMeasure (k + 1))))
          (νd.prod ((chiMeasure ((k + 1 : ℕ) : ℝ) 1).prod
            ((dumitriuEdelmanMeasure (k + 1)).map (fun p ↦ tridiagMatrix (k + 1) p.1 p.2)))) :=
      (MeasurePreserving.id νd).prod
        ((MeasurePreserving.id (chiMeasure ((k + 1 : ℕ) : ℝ) 1)).prod
          ⟨measurable_tridiagMatrix (k + 1), rfl⟩)
    rw [← hmp_tri.map_eq, Measure.map_map hΨ₂_meas hmp_tri.measurable]
    let shuffle : ℝ × ℝ × ((Fin (k + 1) → ℝ) × (Fin k → ℝ)) →
        (Fin (k + 2) → ℝ) × (Fin (k + 1) → ℝ) :=
      fun p ↦ (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2.2.1, Fin.cons (α := fun _ ↦ ℝ) p.2.1 p.2.2.2)
    have hshuffle_meas : Measurable shuffle :=
      (measurable_fin_cons.comp
          (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))
        |>.prodMk
        (measurable_fin_cons.comp
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hshuffle_map :
        (νd.prod ((chiMeasure ((k + 1 : ℕ) : ℝ) 1).prod (dumitriuEdelmanMeasure (k + 1)))).map
            shuffle =
          dumitriuEdelmanMeasure (k + 2) := by
      let reord : ℝ × ℝ × ((Fin (k + 1) → ℝ) × (Fin k → ℝ)) →
          (ℝ × (Fin (k + 1) → ℝ)) × (ℝ × (Fin k → ℝ)) :=
        fun p ↦ ((p.1, p.2.2.1), (p.2.1, p.2.2.2))
      have hreord_meas : Measurable reord := by fun_prop
      have hreord_mp :
          MeasurePreserving reord
            (νd.prod ((chiMeasure ((k + 1 : ℕ) : ℝ) 1).prod (dumitriuEdelmanMeasure (k + 1))))
            ((νd.prod (dumitriuEdelmanDiagMeasure (k + 1))).prod
              ((chiMeasure ((k + 1 : ℕ) : ℝ) 1).prod (dumitriuEdelmanSubdiagMeasure (k + 1)))) := by
        refine ⟨hreord_meas, ?_⟩
        rw [dumitriuEdelmanMeasure_def]
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        have hst : MeasurableSet (s ×ˢ t) := MeasurableSet.prod hs ht
        rw [Measure.map_apply hreord_meas hst]
        have hpre : reord ⁻¹' (s ×ˢ t) =
            {p | (p.1, p.2.2.1) ∈ s ∧ (p.2.1, p.2.2.2) ∈ t} := rfl
        have hpre_m : MeasurableSet
            {p : ℝ × ℝ × (Fin (k + 1) → ℝ) × (Fin k → ℝ) |
              (p.1, p.2.2.1) ∈ s ∧ (p.2.1, p.2.2.2) ∈ t} := hst.preimage hreord_meas
        rw [hpre, Measure.prod_apply hpre_m, Measure.prod_apply hs, Measure.prod_apply ht,
          ← lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
        refine lintegral_congr fun d₀ ↦ ?_
        rw [Measure.prod_apply (hpre_m.preimage measurable_prodMk_left),
          ← lintegral_const_mul _ (measurable_measure_prodMk_left ht)]
        refine lintegral_congr fun r₀ ↦ ?_
        have hrect :
            Prod.mk r₀ ⁻¹' (Prod.mk d₀ ⁻¹'
              {p : ℝ × ℝ × (Fin (k + 1) → ℝ) × (Fin k → ℝ) |
                (p.1, p.2.2.1) ∈ s ∧ (p.2.1, p.2.2.2) ∈ t}) =
              (Prod.mk d₀ ⁻¹' s) ×ˢ (Prod.mk r₀ ⁻¹' t) := rfl
        rw [hrect, Measure.prod_prod]
      have hcons_mp :
          MeasurePreserving
            (Prod.map (fun p : ℝ × (Fin (k + 1) → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
              (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2))
            ((νd.prod (dumitriuEdelmanDiagMeasure (k + 1))).prod
              ((chiMeasure ((k + 1 : ℕ) : ℝ) 1).prod (dumitriuEdelmanSubdiagMeasure (k + 1))))
            (dumitriuEdelmanMeasure (k + 2)) := by
        rw [dumitriuEdelmanMeasure_def]
        exact MeasurePreserving.prod
          ⟨measurable_fin_cons, dumitriuEdelmanDiagMeasure_succ (k + 1)⟩
          ⟨measurable_fin_cons, dumitriuEdelmanSubdiagMeasure_succ k⟩
      exact (hcons_mp.comp hreord_mp).map_eq
    have hlast :
        (Ψ₂ ∘ Prod.map id (Prod.map id
          (fun p : (Fin (k + 1) → ℝ) × (Fin k → ℝ) ↦ tridiagMatrix (k + 1) p.1 p.2))) =
          (fun p : (Fin (k + 2) → ℝ) × (Fin (k + 1) → ℝ) ↦ tridiagMatrix (k + 2) p.1 p.2) ∘
            shuffle := by
      funext ⟨d₀, r₀, d', e'⟩
      exact tridiagMatrix_cons d₀ r₀ d' e'
    have hmeas_tri2 :
        Measurable (fun p : (Fin (k + 2) → ℝ) × (Fin (k + 1) → ℝ) ↦
          tridiagMatrix (k + 2) p.1 p.2) :=
      measurable_tridiagMatrix (k + 2)
    rw [hlast, ← Measure.map_map hmeas_tri2 hshuffle_meas, hshuffle_map]
    rfl

/-! ### Bridge from `gaussianEnsemble 1 N` to `dumitriuEdelmanMeasure N` -/

private def symMatOfArray {N : ℕ} (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt 2 * g (i, i)
    else if i < j then g (i, j)
    else g (j, i)

private lemma symMatOfArray_isSymm {N : ℕ} (g : Fin N × Fin N → ℝ) :
    (symMatOfArray g).IsSymm := by
  ext i j
  simp only [transpose_apply, symMatOfArray, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.ne', h.not_gt]
  · simp
  · simp [h, h.ne, h.ne', h.not_gt]

private lemma gaussianMatrixMeasure_map_symMatOfArray (N : ℕ) :
    (gaussianMatrixMeasure N).map symMatOfArray = rawGoeMeasure N := by
  let proj : (Fin N × Fin N → ℝ) → (UpperIdx N → ℝ) := fun g p ↦ g p.1
  have hproj_mp :
      MeasurePreserving proj (gaussianMatrixMeasure N)
        (Measure.pi fun _ : UpperIdx N ↦ gaussianReal 0 1) := by
    rw [gaussianMatrixMeasure_def]
    have hsplit := measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) (fun p : Fin N × Fin N ↦ p.1 ≤ p.2)
    have hfst : MeasurePreserving Prod.fst
        ((Measure.pi fun _ : UpperIdx N ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : {p : Fin N × Fin N // ¬ p.1 ≤ p.2} ↦ gaussianReal 0 1))
        (Measure.pi fun _ : UpperIdx N ↦ gaussianReal 0 1) :=
      ⟨measurable_fst, by simp⟩
    exact hfst.comp hsplit
  have hcomp : symMatOfArray = (symMatOfVec ∘ WithLp.toLp 2) ∘ proj := by
    funext g
    ext i j
    simp only [Function.comp_apply, symMatOfArray, symMatOfVec, proj, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.le]
    · simp
    · simp [h.ne', h.not_gt, h.not_ge]
  rw [hcomp, ← Measure.map_map (measurable_symMatOfVec.comp (by fun_prop)) hproj_mp.measurable,
    hproj_mp.map_eq, rawGoeMeasure, ← map_pi_eq_stdGaussian,
    Measure.map_map measurable_symMatOfVec (by fun_prop)]

private lemma gaussianEnsemble_one_eq_smul_map_ofReal {N : ℕ} (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 1 N g =
      (((Real.sqrt N)⁻¹ : ℝ) • symMatOfArray g).map Complex.ofReal := by
  ext i j
  simp only [gaussianEnsemble_apply, ↓reduceIte, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, symMatOfArray, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hlt : i < j <;> simp [hij, hlt]

private lemma measurable_eigenvalues₀_real (N : ℕ) :
    Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦
      if hM : M.IsHermitian then hM.eigenvalues₀ else 0) := by
  classical
  have hclosed : IsClosed {M : Matrix (Fin N) (Fin N) ℝ | M.IsHermitian} := by
    have heq : {M : Matrix (Fin N) (Fin N) ℝ | M.IsHermitian} =
        ⋂ i : Fin N, ⋂ j : Fin N, {M : Matrix (Fin N) (Fin N) ℝ | M j i = M i j} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact ⟨fun h i j ↦ congr_fun (congr_fun h i) j, fun h ↦ by ext i j; exact h i j⟩
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        ((continuous_apply j).comp (continuous_apply i))
  have hmeas_eig : Measurable
      (fun M : {M : Matrix (Fin N) (Fin N) ℝ // M.IsHermitian} ↦ M.2.eigenvalues₀) :=
    Matrix.measurable_eigenvalues₀
  refine measurable_of_isOpen fun s hs ↦ ?_
  have hpre :
      (fun M : Matrix (Fin N) (Fin N) ℝ ↦ if hM : M.IsHermitian then hM.eigenvalues₀ else 0) ⁻¹' s =
        ((Subtype.val : {M : Matrix (Fin N) (Fin N) ℝ // M.IsHermitian} → _) ''
          ((fun M : {M : Matrix (Fin N) (Fin N) ℝ // M.IsHermitian} ↦ M.2.eigenvalues₀) ⁻¹' s)) ∪
        ({M : Matrix (Fin N) (Fin N) ℝ | ¬ M.IsHermitian} ∩
          (if (0 : Fin (Fintype.card (Fin N)) → ℝ) ∈ s then Set.univ else ∅)) := by
    ext M
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    by_cases hM : M.IsHermitian
    · rw [dite_eq_left hM]
      exact ⟨fun h ↦ Or.inl ⟨hM, h⟩, fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h) (fun ⟨hn, _⟩ ↦ (hn hM).elim)⟩
    · rw [dite_eq_right hM]
      by_cases h0 : (0 : Fin (Fintype.card (Fin N)) → ℝ) ∈ s
      · simp only [h0, ↓reduceIte, Set.mem_univ, and_true, true_iff]
        exact Or.inr hM
      · simp only [h0, ↓reduceIte, Set.mem_empty_iff_false, and_false, or_false, false_iff,
          not_exists]
        exact fun h _ ↦ hM h
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact MeasurableEmbedding.subtype_coe hclosed.measurableSet |>.measurableSet_image.mpr
      (hmeas_eig hs.measurableSet)
  · refine hclosed.measurableSet.compl.inter ?_
    split_ifs <;> simp

/-- **Dumitriu--Edelman GOE spectral identity**: for every `N`, the decreasing eigenvalue list
`eigenvalues₀` of `gaussianEnsemble 1 N` under `gaussianMatrixMeasure N` has the exact same law as
the decreasing eigenvalue list of the scaled Dumitriu--Edelman tridiagonal matrix
`tridiagMatrixScaled N d e` under `dumitriuEdelmanMeasure N`. -/
theorem goe_eigenvalues₀_map_eq_dumitriuEdelman (N : ℕ) :
    (gaussianMatrixMeasure N).map (fun g ↦ (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀) =
      (dumitriuEdelmanMeasure N).map
        (fun p ↦ (isHermitian_tridiagMatrixScaled N p.1 p.2).eigenvalues₀) := by
  let eigReal : Matrix (Fin N) (Fin N) ℝ → Fin (Fintype.card (Fin N)) → ℝ :=
    fun M ↦ if hM : M.IsHermitian then hM.eigenvalues₀ else 0
  have heig_meas : Measurable eigReal := measurable_eigenvalues₀_real N
  let scaleMat : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun M ↦ (Real.sqrt N)⁻¹ • M
  have hscale_meas : Measurable scaleMat :=
    measurable_matrix_smul measurable_const measurable_id
  have hL :
      (fun g : Fin N × Fin N → ℝ ↦ (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀) =
        (eigReal ∘ scaleMat) ∘ symMatOfArray := by
    funext g
    simp only [Function.comp_apply, eigReal, scaleMat]
    have hM0 : (symMatOfArray g).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact symMatOfArray_isSymm g
    have hM : ((Real.sqrt N)⁻¹ • symMatOfArray g).IsHermitian := hM0.smul (star_trivial _)
    rw [dite_eq_left hM]
    have h1 := eigenvalues₀_map_ofReal hM
    have h2 : (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ =
        (isHermitian_map_ofReal hM).eigenvalues₀ :=
      eigenvalues₀_eq_of_charpoly_eq _ _ (by rw [gaussianEnsemble_one_eq_smul_map_ofReal])
    rw [h2, h1]
  have hR :
      (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
          (isHermitian_tridiagMatrixScaled N p.1 p.2).eigenvalues₀) =
        (eigReal ∘ scaleMat) ∘ (fun p ↦ tridiagMatrix N p.1 p.2) := by
    funext ⟨d, e⟩
    simp only [Function.comp_apply, eigReal, scaleMat]
    have hM : ((Real.sqrt N)⁻¹ • tridiagMatrix N d e).IsHermitian :=
      isHermitian_tridiagMatrixScaled N d e
    rw [dite_eq_left hM]
    rfl
  have hsym_meas : Measurable (symMatOfArray (N := N)) := by
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    simp only [symMatOfArray, Matrix.of_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact measurable_const.mul (measurable_pi_apply (j, j))
    · by_cases hlt : i < j
      · simp only [hij, ↓reduceIte, hlt]
        exact measurable_pi_apply (i, j)
      · simp only [hij, ↓reduceIte, hlt]
        exact measurable_pi_apply (j, i)
  rw [hL, hR, ← Measure.map_map (heig_meas.comp hscale_meas) hsym_meas,
    gaussianMatrixMeasure_map_symMatOfArray,
    ← Measure.map_map (heig_meas.comp hscale_meas) (measurable_tridiagMatrix N),
    ← rawGoeMeasure_map_householderTridiag N,
    Measure.map_map (heig_meas.comp hscale_meas) (measurable_householderTridiag N),
    rawGoeMeasure,
    Measure.map_map (heig_meas.comp hscale_meas) measurable_symMatOfVec,
    Measure.map_map ((heig_meas.comp hscale_meas).comp (measurable_householderTridiag N))
      measurable_symMatOfVec]
  congr 1
  funext x
  have hMsym : (symMatOfVec x).IsSymm := symMatOfVec_isSymm x
  have hMherm : (symMatOfVec x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hMsym
  have hRorth := householderOrth_orth N (symMatOfVec x)
  have hconj := householderOrth_conj_eq_tridiag N (symMatOfVec x) hMsym
  have hT_herm : (householderTridiag N (symMatOfVec x)).IsHermitian := by
    rw [← hconj]
    exact (eigenvalues₀_conj_orthogonal hMherm hRorth.2).1
  simp only [Function.comp_apply, eigReal, scaleMat]
  rw [dite_eq_left (hMherm.smul (star_trivial _)), dite_eq_left (hT_herm.smul (star_trivial _))]
  have hconj_scale :
      householderOrth N (symMatOfVec x) * ((Real.sqrt N)⁻¹ • symMatOfVec x) *
          (householderOrth N (symMatOfVec x))ᵀ =
        (Real.sqrt N)⁻¹ • householderTridiag N (symMatOfVec x) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hconj]
  obtain ⟨hQM, hQMeig⟩ :=
    eigenvalues₀_conj_orthogonal (hMherm.smul (star_trivial (Real.sqrt N)⁻¹)) hRorth.2
  rw [← hQMeig]
  exact eigenvalues₀_eq_of_charpoly_eq _ _ (by rw [hconj_scale])

end ProbabilityTheory
