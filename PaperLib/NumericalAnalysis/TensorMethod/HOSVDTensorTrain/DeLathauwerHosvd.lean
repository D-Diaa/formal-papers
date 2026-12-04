module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.HigherOrderSVD.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# De Lathauwer Full HOSVD and Hackbusch Truncated HOSVD Quasi-Optimality

Numerical-multilinear theory of higher-order singular value decomposition (HOSVD), unrestricted
Tucker characterizations, and Hackbusch's truncated HOSVD `√d`-quasi-optimality for finite multiway
tensors `((k : Fin d) → Fin (n k)) → R` inside `namespace PaperLib.NumericalAnalysis.TensorMethod`,
proved under standard Lean axioms directly over the canonical upstream carriers
`Matrix.modeUnfold`, `Matrix.TuckerDecomp`, `PaperLib.Matrix.IsHOSVD`,
`PaperLib.Matrix.IsAllOrthogonal`, `PaperLib.Matrix.IsModeOrdered`,
`PaperLib.Matrix.modeSliceNorm`, and `Matrix.singularValue`.

## Main definitions

* `modeKMatricization`: `R`-linear equivalence wrapping `Matrix.modeUnfold k` (with `_def`,
  `_apply`, and `_symm_apply`).
* `truncatedHOSVD`: orthogonal truncated HOSVD Tucker approximation at target rank profile `r`
  (with `truncatedHOSVD_def` and `isOrthogonal_truncatedHOSVD`).
* `hosvdModeTailSq`: mode-`k` squared singular-value tail `∑_{j = r k}^{n k - 1} σ_j(T_{(k)})²`
  (with `hosvdModeTailSq_def`).

## Main results

* **De Lathauwer full HOSVD & Frobenius energy preservation**: `sum_norm_sq_of_isHOSVD`,
  `frobeniusNorm_of_isHOSVD`, `exists_deLathauwerHOSVD`, and `exists_deLathauwerHOSVD_real`
  (bundling `PaperLib.Matrix.IsHOSVD`, singular-value slice-norm identity, cross-HOSVD slice-norm
  uniqueness, and Frobenius energy preservation).
* **Hackbusch truncated HOSVD & infimal `√d`-quasi-optimality**:
  `hosvdModeTailSq_le_sq_frobeniusNorm_sub`, `sum_hosvdModeTailSq_le_mul_sInf_sq`,
  `truncatedHOSVD_sqrtD_norm_sInf`, and `truncatedHOSVD_quasiOptimality_sqrtD`.
* **Multilinear unfolding-rank subadditivity & unrestricted Tucker characterizations**:
  `rank_modeUnfold_add_le`, `rank_modeUnfold_le_iff_exists_orthogonal_tuckerDecomp_min`,
  `rank_modeUnfold_le_iff_exists_orthogonal_tuckerDecomp_of_le`,
  `rank_modeUnfold_le_iff_exists_tuckerDecomp`, and `sInf_frobeniusNorm_sub_rank_le_eq_tucker`.

## References

* L. De Lathauwer, B. De Moor, and J. Vandewalle, *A Multilinear Singular Value Decomposition*,
  SIAM J. Matrix Anal. Appl. 21 (2000), 1253–1278, `doi:10.1137/s0895479896305696`.
* L. R. Tucker, *Some Mathematical Notes on Three-Mode Factor Analysis*, Psychometrika 31 (1966),
  279–311, `doi:10.1007/bf02289464`.
* T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*, SIAM Rev. 51 (2009),
  455–500, `doi:10.1137/07070111x`.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2012,
  `doi:10.1007/978-3-642-28027-6`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, `doi:10.56021/9781421407944`.
-/

public section

namespace PaperLib.NumericalAnalysis.TensorMethod

open scoped InnerProductSpace _root_.Matrix _root_.Matrix.Norms.Frobenius

/-! ### 1. Mode-`k` matricization -/

section ModeMatricization

variable {d : ℕ} {n : Fin d → ℕ}

/-- Mode-`k` matricization of a finite multiway tensor as an `R`-linear equivalence wrapping
`Matrix.modeUnfold k`. -/
def modeKMatricization (R : Type*) [Semiring R] (k : Fin d) :
    (((i : Fin d) → Fin (n i)) → R) ≃ₗ[R]
      Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R where
  toFun := Matrix.modeUnfold k
  map_add' _ _ := by ext; simp [Matrix.modeUnfold_apply]
  map_smul' _ _ := by ext; simp [Matrix.modeUnfold_apply]
  invFun M idx := M (idx k) (fun j ↦ idx j.1)
  left_inv A := funext fun idx ↦ by
    simp only [Matrix.modeUnfold_apply]
    congr 1
    funext j
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  right_inv M := by
    ext i rest
    simp only [Matrix.modeUnfold_apply, dite_true]
    congr 1
    funext ⟨j, hj⟩
    simp [hj]

/-- Definitional expansion of `modeKMatricization`. -/
theorem modeKMatricization_def (R : Type*) [Semiring R] (k : Fin d) :
    (modeKMatricization (n := n) R k : (((i : Fin d) → Fin (n i)) → R) →
      Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) =
      Matrix.modeUnfold k := by rfl

/-- Forward action of `modeKMatricization` agrees with `Matrix.modeUnfold`. -/
@[simp] theorem modeKMatricization_apply (R : Type*) [Semiring R] (k : Fin d)
    (T : ((i : Fin d) → Fin (n i)) → R) :
    modeKMatricization R k T = Matrix.modeUnfold k T := by rfl

/-- Inverse action of `modeKMatricization` refolds a mode-`k` matrix back into a tensor. -/
@[simp] theorem modeKMatricization_symm_apply (R : Type*) [Semiring R] (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R)
    (idx : (i : Fin d) → Fin (n i)) :
    (modeKMatricization R k).symm M idx = M (idx k) (fun j ↦ idx j.1) := by rfl

private lemma sq_frobeniusNorm_modeUnfold (k : Fin d) (A : ((i : Fin d) → Fin (n i)) → ℝ) :
    ‖Matrix.modeUnfold k A‖ ^ 2 = Matrix.frobeniusNorm A ^ 2 := by
  let e : ((j : Fin d) → Fin (n j)) ≃
      Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j)) :=
    ⟨fun idx ↦ (idx k, fun j ↦ idx j.1), fun p j ↦ if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩,
     fun idx ↦ funext fun j ↦ by dsimp only; split_ifs with h; · { subst h; rfl }; · rfl,
     fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])⟩
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  refine Eq.symm ((Fintype.sum_equiv e _
    (fun p ↦ Matrix.modeUnfold k A p.1 p.2 * Matrix.modeUnfold k A p.1 p.2) fun idx ↦ by
      simp only [Matrix.modeUnfold_apply]
      exact congrArg (fun x ↦ A x * A x) (e.left_inv idx).symm).trans
    (Fintype.sum_prod_type _))

end ModeMatricization

/-! ### 2. De Lathauwer–De Moor–Vandewalle full HOSVD and energy preservation -/

section DeLathauwerHOSVD

variable {d : ℕ} {n : Fin d → ℕ}

private lemma sum_norm_sq_mulVec_of_unitary {α 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [RCLike 𝕜] {Q : Matrix α α 𝕜} (hQ : Q ∈ Matrix.unitaryGroup α 𝕜) (x : α → 𝕜) :
    ∑ i : α, ‖(Q *ᵥ x) i‖ ^ 2 = ∑ j : α, ‖x j‖ ^ 2 := by
  have hdot : dotProduct (star (Q *ᵥ x)) (Q *ᵥ x) = dotProduct (star x) x := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hQ, Matrix.vecMul_one]
  have hsum : ∀ v : α → 𝕜, dotProduct (star v) v = ((∑ i : α, ‖v i‖ ^ 2 : ℝ) : 𝕜) := fun v ↦ by
    simp only [dotProduct, Pi.star_apply, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← starRingEnd_apply, RCLike.conj_mul]
    norm_cast
  exact RCLike.ofReal_injective (by rw [← hsum (Q *ᵥ x), ← hsum x, hdot])

/-- An HOSVD core `S` has the same squared Frobenius energy as `T` over `[RCLike 𝕜]`. -/
theorem sum_norm_sq_of_isHOSVD {𝕜 : Type*} [RCLike 𝕜] {T : ((k : Fin d) → Fin (n k)) → 𝕜}
    {U : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜}
    {S : ((k : Fin d) → Fin (n k)) → 𝕜} (h : PaperLib.Matrix.IsHOSVD T U S) :
    ∑ θ : (j : Fin d) → Fin (n j), ‖S θ‖ ^ 2 = ∑ θ : (j : Fin d) → Fin (n j), ‖T θ‖ ^ 2 := by
  rcases (PaperLib.Matrix.isHOSVD_def T U S).mp h with ⟨hT, _, _⟩
  rw [hT, ← Matrix.modeKronOp_mulVec]
  exact (sum_norm_sq_mulVec_of_unitary (PaperLib.Matrix.modeKronOp_mem_unitaryGroup U) S).symm

/-- Real HOSVD Frobenius norm preservation: `Matrix.frobeniusNorm S = Matrix.frobeniusNorm T`. -/
theorem frobeniusNorm_of_isHOSVD {T : ((k : Fin d) → Fin (n k)) → ℝ}
    {U : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) ℝ}
    {S : ((k : Fin d) → Fin (n k)) → ℝ} (h : PaperLib.Matrix.IsHOSVD T U S) :
    Matrix.frobeniusNorm S = Matrix.frobeniusNorm T := by
  refine (sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg S) (Matrix.frobeniusNorm_nonneg T)).mp ?_
  rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
    Matrix.frobeniusInner_def]
  have hsq : ∀ A : ((j : Fin d) → Fin (n j)) → ℝ, ∑ i, A i * A i = ∑ i, ‖A i‖ ^ 2 := fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hsq S, hsq T, sum_norm_sq_of_isHOSVD h]

/-- **De Lathauwer–De Moor–Vandewalle full HOSVD theorem** over `[RCLike 𝕜]`:
existence of unitary mode factors `U` and an all-orthogonal, mode-ordered core `S` whose
mode-`k` slice norms coincide with the mode-`k` unfolding singular values, are invariant across
all HOSVDs of `T`, and conserve total squared Frobenius energy. -/
theorem exists_deLathauwerHOSVD {𝕜 : Type*} [RCLike 𝕜] (T : ((k : Fin d) → Fin (n k)) → 𝕜) :
    ∃ (U : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜)
      (S : ((k : Fin d) → Fin (n k)) → 𝕜),
      PaperLib.Matrix.IsHOSVD T U S ∧
      (∀ (k : Fin d) (α : Fin (n k)),
        PaperLib.Matrix.modeSliceNorm S k α =
          (Matrix.toEuclideanLin (Matrix.modeUnfold k T)).singularValues α) ∧
      (∀ (U' : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) 𝕜)
         (S' : ((k : Fin d) → Fin (n k)) → 𝕜),
        PaperLib.Matrix.IsHOSVD T U' S' →
          ∀ (k : Fin d) (α : Fin (n k)),
            PaperLib.Matrix.modeSliceNorm S' k α = PaperLib.Matrix.modeSliceNorm S k α) ∧
      ∑ θ : (j : Fin d) → Fin (n j), ‖S θ‖ ^ 2 =
        ∑ θ : (j : Fin d) → Fin (n j), ‖T θ‖ ^ 2 := by
  obtain ⟨U, S, hHOSVD⟩ := PaperLib.Matrix.exists_isHOSVD T
  exact ⟨U, S, hHOSVD, PaperLib.Matrix.modeSliceNorm_eq_singularValues_of_isHOSVD hHOSVD,
    fun _ _ h' k α ↦ PaperLib.Matrix.modeSliceNorm_eq_of_isHOSVD h' hHOSVD k α,
    sum_norm_sq_of_isHOSVD hHOSVD⟩

/-- Real specialization of `exists_deLathauwerHOSVD` expressing mode slice norms via
`Matrix.singularValue` together with cross-HOSVD uniqueness and `Matrix.frobeniusNorm`
preservation. -/
theorem exists_deLathauwerHOSVD_real (T : ((k : Fin d) → Fin (n k)) → ℝ) :
    ∃ (U : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) ℝ)
      (S : ((k : Fin d) → Fin (n k)) → ℝ),
      PaperLib.Matrix.IsHOSVD T U S ∧
      (∀ (k : Fin d) (α : Fin (n k)),
        PaperLib.Matrix.modeSliceNorm S k α = (Matrix.modeUnfold k T).singularValue α) ∧
      (∀ (U' : (k : Fin d) → Matrix.unitaryGroup (Fin (n k)) ℝ)
         (S' : ((k : Fin d) → Fin (n k)) → ℝ),
        PaperLib.Matrix.IsHOSVD T U' S' →
          ∀ (k : Fin d) (α : Fin (n k)),
            PaperLib.Matrix.modeSliceNorm S' k α = PaperLib.Matrix.modeSliceNorm S k α) ∧
      Matrix.frobeniusNorm S = Matrix.frobeniusNorm T := by
  obtain ⟨U, S, hHOSVD, hsing, huniq, _⟩ := exists_deLathauwerHOSVD T
  refine ⟨U, S, hHOSVD, fun k α ↦ ?_, huniq, frobeniusNorm_of_isHOSVD hHOSVD⟩
  rw [hsing k α, Matrix.singularValue_def]

end DeLathauwerHOSVD

/-! ### 3. Hackbusch truncated HOSVD and infimal `√d`-quasi-optimality -/

section TruncatedHOSVDQuasiOpt

variable {d : ℕ} {n : Fin d → ℕ}

private def topLeftIdx (m k : ℕ) (j : Fin (min k m)) :
    Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
  ⟨j.1, lt_of_lt_of_le j.2 (by rw [finrank_euclideanSpace_fin]; exact min_le_right k m)⟩

private noncomputable def topLeftBasis {m : ℕ} {β : Type*} [Fintype β]
    (M : Matrix (Fin m) β ℝ) (k : ℕ) : Matrix (Fin m) (Fin (min k m)) ℝ :=
  Matrix.of fun i j ↦ (Mᵀ.toEuclideanLin.rightSingularBasis (topLeftIdx m k j)).ofLp i

private lemma isOrthonormalCols_topLeftBasis {m : ℕ} {β : Type*} [Fintype β]
    (M : Matrix (Fin m) β ℝ) (k : ℕ) : (topLeftBasis M k).IsOrthonormalCols := by
  let b := Mᵀ.toEuclideanLin.rightSingularBasis
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  have hinner : ((topLeftBasis M k)ᵀ * topLeftBasis M k) j₁ j₂ =
      ⟪b (topLeftIdx m k j₁), b (topLeftIdx m k j₂)⟫_ℝ := by
    simp only [topLeftBasis, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  simp [topLeftIdx, Fin.ext_iff]

private lemma frobenius_norm_sq_eq_sum_basis {m : ℕ} {β ι : Type*} [Fintype β] [Fintype ι]
    (N : Matrix β (Fin m) ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin m))) :
    ‖N‖ ^ 2 = ∑ i : ι, ‖N.toEuclideanLin (b i)‖ ^ 2 := by
  classical
  have hmat : N.toEuclideanLin.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun β ℝ).toBasis = N := by
    ext i j
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_single]
  have hfn := LinearMap.frobenius_norm_toMatrix N.toEuclideanLin
    (EuclideanSpace.basisFun (Fin m) ℝ) (EuclideanSpace.basisFun β ℝ)
  rw [hmat] at hfn
  rw [hfn, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]

private lemma sq_frobenius_one_sub_topLeftBasis_proj_mul {m : ℕ} {β : Type*} [Fintype β]
    [DecidableEq β] (M : Matrix (Fin m) β ℝ) (k : ℕ) :
    ‖(1 - topLeftBasis M k * (topLeftBasis M k)ᵀ) * M‖ ^ 2 =
      ∑ j ∈ Finset.Ico k m, M.singularValue j ^ 2 := by
  let U := topLeftBasis M k
  let b := Mᵀ.toEuclideanLin.rightSingularBasis
  have hUproj : ∀ i, (U * Uᵀ).toEuclideanLin (b i) = if (i : ℕ) < k then b i else 0 := fun i ↦ by
    ext a
    have hmul : ((U * Uᵀ).toEuclideanLin (b i)).ofLp a =
        ∑ j : Fin (min k m), (b (topLeftIdx m k j)).ofLp a * ⟪b (topLeftIdx m k j), b i⟫_ℝ := by
      change ((U * Uᵀ) *ᵥ (b i).ofLp) a = _
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [U, topLeftBasis, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    split_ifs with hi
    · let j₀ : Fin (min k m) :=
        ⟨i.1, Nat.lt_min.mpr ⟨hi, by simpa [finrank_euclideanSpace_fin] using i.2⟩⟩
      rw [Finset.sum_eq_single j₀]
      · rw [show topLeftIdx m k j₀ = i from Fin.ext rfl, real_inner_self_eq_norm_sq,
          b.norm_eq_one, one_pow, mul_one]
      · intro j _ hjne
        have hne : topLeftIdx m k j ≠ i := fun h ↦
          hjne (Fin.ext (by simpa [topLeftIdx, j₀] using congrArg Fin.val h))
        rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
          mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [PiLp.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : topLeftIdx m k j ≠ i := fun h ↦
        hi (congrArg Fin.val h ▸ lt_of_lt_of_le j.2 (min_le_left k m))
      rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
  have htsq : ‖(1 - U * Uᵀ) * M‖ ^ 2 = ‖Mᵀ * (1 - U * Uᵀ)‖ ^ 2 := by
    have htr : ((1 - U * Uᵀ) * M)ᵀ = Mᵀ * (1 - U * Uᵀ) := by
      simp [Matrix.transpose_mul, Matrix.transpose_sub]
    rw [← htr, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]
    rfl
  rw [htsq, frobenius_norm_sq_eq_sum_basis _ b]
  have hterm : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
      ‖(Mᵀ * (1 - U * Uᵀ)).toEuclideanLin (b i)‖ ^ 2 =
        if k ≤ (i : ℕ) then M.singularValue i ^ 2 else 0 := fun i ↦ by
    have hact1 : (Mᵀ * (1 - U * Uᵀ)).toEuclideanLin (b i) =
        Mᵀ.toEuclideanLin ((1 - U * Uᵀ).toEuclideanLin (b i)) :=
      PiLp.ext fun q ↦ (congrFun (Matrix.mulVec_mulVec (b i).ofLp Mᵀ (1 - U * Uᵀ)) q).symm
    have hact : (Mᵀ * (1 - U * Uᵀ)).toEuclideanLin (b i) =
        Mᵀ.toEuclideanLin (b i - (U * Uᵀ).toEuclideanLin (b i)) := by
      rw [hact1]; congr 1; ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hact, hUproj i]
    split_ifs
    · omega
    · simp
    · rw [sub_zero, LinearMap.norm_apply_rightSingularBasis, ← Matrix.singularValue_def,
        Matrix.singularValue_transpose]
    · omega
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun i _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_Ico.mpr
      ⟨(Finset.mem_filter.mp hi).2, by simpa [finrank_euclideanSpace_fin] using i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, by simpa [finrank_euclideanSpace_fin] using (Finset.mem_Ico.mp hj).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma le_sqrt_mul_sInf_of_forall {α : Type*} {P : α → Prop} (f : α → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (h0 : ∃ a, P a) (d : ℕ) (hbound : ∀ a, P a → x ≤ Real.sqrt d * f a) :
    x ≤ Real.sqrt d * sInf {e : ℝ | ∃ a, P a ∧ e = f a} := by
  rcases h0 with ⟨a₀, ha₀⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [le_antisymm (by simpa using hbound a₀ ha₀) hx]
  · have hpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hdiv : x / Real.sqrt d ≤ sInf {e : ℝ | ∃ a, P a ∧ e = f a} :=
      le_csInf ⟨f a₀, a₀, ha₀, rfl⟩ <| by
        rintro e ⟨a, ha, rfl⟩
        rw [div_le_iff₀ hpos, mul_comm]
        exact hbound a ha
    calc x = Real.sqrt d * (x / Real.sqrt d) := by field_simp
      _ ≤ Real.sqrt d * sInf {e : ℝ | ∃ a, P a ∧ e = f a} := by gcongr

private lemma sq_frobeniusNorm_prefixProjMatrix_le {r : Fin d → ℕ}
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hU : ∀ k : Fin d, (U k).IsOrthonormalCols) (s : ℕ) (hs : s ≤ d)
    (Z : ((k : Fin d) → Fin (n k)) → ℝ) :
    Matrix.frobeniusNorm (Matrix.multilinearContract (Matrix.prefixProjMatrix U s) Z) ^ 2 ≤
      Matrix.frobeniusNorm Z ^ 2 := by
  induction s with
  | zero =>
    rw [show Matrix.prefixProjMatrix U 0 = fun _ ↦ 1 from
      funext fun k ↦ Matrix.prefixProjMatrix_of_le U (Nat.zero_le k.1),
      Matrix.multilinearContract_one]
  | succ s ih =>
    have hstep : Matrix.multilinearContract (Matrix.prefixProjMatrix U (s + 1)) Z =
        Matrix.modeEndo ⟨s, hs⟩ (U ⟨s, hs⟩ * (U ⟨s, hs⟩)ᵀ)
          (Matrix.multilinearContract (Matrix.prefixProjMatrix U s) Z) := by
      rw [Matrix.modeEndo_def, Matrix.multilinearContract_multilinearContract]
      congr 1
      funext k
      by_cases hk : k = ⟨s, hs⟩
      · subst hk
        simp [Matrix.singleModeEndo_same, Matrix.prefixProjMatrix_of_lt,
          Matrix.prefixProjMatrix_of_le]
      · rw [Matrix.singleModeEndo_ne _ _ hk, Matrix.one_mul]
        by_cases hlt : k.1 < s
        · rw [Matrix.prefixProjMatrix_of_lt U hlt,
            Matrix.prefixProjMatrix_of_lt U (Nat.lt_succ_of_lt hlt)]
        · rw [Matrix.prefixProjMatrix_of_le U (Nat.le_of_not_lt hlt),
            Matrix.prefixProjMatrix_of_le U (by have : k.1 ≠ s := fun h ↦ hk (Fin.ext h); omega)]
    rw [hstep]
    exact (Matrix.sq_frobeniusNorm_modeEndo_le ⟨s, hs⟩ (hU ⟨s, hs⟩) _).trans
      (ih (Nat.le_of_succ_le hs))

private lemma modeUnfold_sub_modeEndo (k : Fin d) (P : Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (T : ((j : Fin d) → Fin (n j)) → ℝ) :
    Matrix.modeUnfold k (T - Matrix.modeEndo k P T) = (1 - P) * Matrix.modeUnfold k T := by
  ext i rest
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.modeUnfold_apply, Pi.sub_apply,
    Matrix.modeEndo_apply, Matrix.modeUnfold_apply, Matrix.mul_apply]
  simp only [dite_true]
  refine congrArg (T _ - ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [Matrix.modeUnfold_apply]
  congr 2
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

private lemma rank_modeUnfold_tuckerDecomp_eval_le {R : Type*} [CommSemiring R]
    [StrongRankCondition R] {r : Fin d → ℕ} (D : Matrix.TuckerDecomp d n r R) (k : Fin d) :
    (Matrix.modeUnfold k D.eval).rank ≤ r k := by
  rw [Matrix.TuckerDecomp.eval_def, Matrix.modeUnfold_multilinearContract]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans
    ((D.factors k).rank_le_card_width.trans_eq (Fintype.card_fin (r k)))

/-- Truncated HOSVD of a real multiway tensor `T` at target multilinear rank profile `r`. -/
noncomputable def truncatedHOSVD (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    Matrix.TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ where
  core := Matrix.multilinearContract (fun k ↦ (topLeftBasis (Matrix.modeUnfold k T) (r k))ᵀ) T
  factors k := topLeftBasis (Matrix.modeUnfold k T) (r k)

/-- Definitional expansion of `(truncatedHOSVD T r).eval` as simultaneous orthogonal mode
projections. -/
theorem truncatedHOSVD_def (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (truncatedHOSVD T r).eval =
      Matrix.multilinearContract
        (fun k ↦ (truncatedHOSVD T r).factors k * ((truncatedHOSVD T r).factors k)ᵀ) T := by
  rw [Matrix.TuckerDecomp.eval_def]
  exact Matrix.multilinearContract_multilinearContract _ _ T

/-- Every truncated HOSVD `truncatedHOSVD T r` is an orthogonal Tucker decomposition. -/
theorem isOrthogonal_truncatedHOSVD (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (truncatedHOSVD T r).IsOrthogonal := fun k ↦
  isOrthonormalCols_topLeftBasis (Matrix.modeUnfold k T) (r k)

/-- Mode-`k` squared singular-value tail `∑_{j = r k}^{n k - 1} σ_j(T_{(k)})²`. -/
noncomputable def hosvdModeTailSq (T : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) (k : Fin d) : ℝ :=
  ∑ j ∈ Finset.Ico (r k) (n k), (Matrix.modeUnfold k T).singularValue j ^ 2

/-- Definitional expansion of `hosvdModeTailSq`. -/
theorem hosvdModeTailSq_def (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    hosvdModeTailSq T r k =
      ∑ j ∈ Finset.Ico (r k) (n k), (Matrix.modeUnfold k T).singularValue j ^ 2 := by rfl

private lemma sq_frobeniusNorm_sub_truncatedHOSVD_eval_le_sum
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    Matrix.frobeniusNorm (T - (truncatedHOSVD T r).eval) ^ 2 ≤
      ∑ k : Fin d, hosvdModeTailSq T r k := by
  let U := (truncatedHOSVD T r).factors
  have hU := isOrthogonal_truncatedHOSVD T r
  rw [truncatedHOSVD_def, Matrix.sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hU T]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcomm : Matrix.modeEndo k (U k * (U k)ᵀ)
      (Matrix.multilinearContract (Matrix.prefixProjMatrix U k.1) T) =
      Matrix.multilinearContract (Matrix.prefixProjMatrix U k.1)
        (Matrix.modeEndo k (U k * (U k)ᵀ) T) := by
    simp only [Matrix.modeEndo_def, Matrix.multilinearContract_multilinearContract]
    congr 1
    funext j
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.singleModeEndo_same, Matrix.prefixProjMatrix_of_le U le_rfl,
        Matrix.mul_one, Matrix.one_mul]
    · rw [Matrix.singleModeEndo_ne _ _ hjk, Matrix.one_mul, Matrix.mul_one]
  rw [hcomm, ← Matrix.multilinearContract_sub]
  refine (sq_frobeniusNorm_prefixProjMatrix_le hU k.1 k.2.le _).trans ?_
  rw [← sq_frobeniusNorm_modeUnfold k, modeUnfold_sub_modeEndo]
  exact (sq_frobenius_one_sub_topLeftBasis_proj_mul (Matrix.modeUnfold k T) (r k)).le

/-- Modewise Eckart–Young lower bound: for any competitor `X` with
`(Matrix.modeUnfold k X).rank ≤ r k` for all `k`,
`hosvdModeTailSq T r k ≤ Matrix.frobeniusNorm (T - X) ^ 2`. -/
theorem hosvdModeTailSq_le_sq_frobeniusNorm_sub {T X : ((k : Fin d) → Fin (n k)) → ℝ}
    {r : Fin d → ℕ} (hX : ∀ k : Fin d, (Matrix.modeUnfold k X).rank ≤ r k) (k : Fin d) :
    hosvdModeTailSq T r k ≤ Matrix.frobeniusNorm (T - X) ^ 2 := by
  have hsubU : Matrix.modeUnfold k (T - X) = Matrix.modeUnfold k T - Matrix.modeUnfold k X := by
    ext; simp [Matrix.modeUnfold_apply]
  rw [hosvdModeTailSq_def, ← sq_frobeniusNorm_modeUnfold k, hsubU]
  set M := Matrix.modeUnfold k T
  set N := Matrix.modeUnfold k X
  refine le_trans ?_
    (Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq M N (k := n k))
  have hsub : ∑ j ∈ Finset.Ico (r k) (n k), M.singularValue j ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n k) ↦ r k ≤ i.1),
        (M.toEuclideanLin.singularValues i - N.toEuclideanLin.singularValues i) ^ 2 :=
    Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_Ico.mp hj).2⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.1, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩, Fin.ext rfl⟩)
      fun j hj ↦ by
        have hN : N.singularValue j = 0 :=
          Matrix.singularValue_eq_zero_of_rank_le ((hX k).trans (Finset.mem_Ico.mp hj).1)
        rw [Matrix.singularValue_def] at hN ⊢
        dsimp only
        rw [hN, sub_zero]
  rw [hsub]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private lemma rank_modeUnfold_zero (r : Fin d → ℕ) :
    ∀ k : Fin d, (Matrix.modeUnfold k (0 : ((j : Fin d) → Fin (n j)) → ℝ)).rank ≤ r k := fun k ↦ by
  rw [show Matrix.modeUnfold k (0 : ((j : Fin d) → Fin (n j)) → ℝ) = 0 by
    ext; simp [Matrix.modeUnfold_apply], Matrix.rank_zero]
  exact Nat.zero_le _

/-- Infimal mode-tail sum bound:
`∑ k, hosvdModeTailSq T r k ≤ d * sInf {‖T - X‖_F² : ∀ k, (modeUnfold k X).rank ≤ r k}`. -/
theorem sum_hosvdModeTailSq_le_mul_sInf_sq (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    ∑ k : Fin d, hosvdModeTailSq T r k ≤
      (d : ℝ) * sInf {e : ℝ | ∃ X, (∀ k : Fin d, (Matrix.modeUnfold k X).rank ≤ r k) ∧
        e = Matrix.frobeniusNorm (T - X) ^ 2} := by
  let S : Set ℝ :=
    {e : ℝ | ∃ X, (∀ k : Fin d, (Matrix.modeUnfold k X).rank ≤ r k) ∧
      e = Matrix.frobeniusNorm (T - X) ^ 2}
  have hle : ∀ k : Fin d, hosvdModeTailSq T r k ≤ sInf S := fun k ↦
    le_csInf ⟨Matrix.frobeniusNorm (T - 0) ^ 2, 0, rank_modeUnfold_zero r, rfl⟩ <| by
      rintro e ⟨X, hX, rfl⟩
      exact hosvdModeTailSq_le_sq_frobeniusNorm_sub hX k
  exact (Finset.sum_le_sum fun k _ ↦ hle k).trans_eq (by simp [S])

private lemma frobeniusNorm_sub_truncatedHOSVD_eval_le_sqrt_mul
    {T X : ((k : Fin d) → Fin (n k)) → ℝ} {r : Fin d → ℕ}
    (hX : ∀ k : Fin d, (Matrix.modeUnfold k X).rank ≤ r k) :
    Matrix.frobeniusNorm (T - (truncatedHOSVD T r).eval) ≤
      Real.sqrt d * Matrix.frobeniusNorm (T - X) := by
  refine (sq_le_sq₀ (Matrix.frobeniusNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.frobeniusNorm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact (sq_frobeniusNorm_sub_truncatedHOSVD_eval_le_sum T r).trans
    ((Finset.sum_le_sum fun k _ ↦ hosvdModeTailSq_le_sq_frobeniusNorm_sub hX k).trans_eq (by simp))

private lemma truncatedHOSVD_exact_of_rank_le {T : ((k : Fin d) → Fin (n k)) → ℝ} {r : Fin d → ℕ}
    (hT : ∀ k : Fin d, (Matrix.modeUnfold k T).rank ≤ r k) :
    (truncatedHOSVD T r).eval = T := by
  have hle := frobeniusNorm_sub_truncatedHOSVD_eval_le_sqrt_mul (T := T) hT
  simp only [sub_self, Matrix.frobeniusNorm_zero, mul_zero] at hle
  exact (sub_eq_zero.mp ((Matrix.frobeniusNorm_eq_zero _).mp
    (le_antisymm hle (Matrix.frobeniusNorm_nonneg _)))).symm

/-- Infimal `√d` Frobenius-norm quasi-optimality of `truncatedHOSVD T r` over all tensors with
`∀ k, (Matrix.modeUnfold k X).rank ≤ r k`. -/
theorem truncatedHOSVD_sqrtD_norm_sInf (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    Matrix.frobeniusNorm (T - (truncatedHOSVD T r).eval) ≤
      Real.sqrt d * sInf {e : ℝ | ∃ X, (∀ k : Fin d, (Matrix.modeUnfold k X).rank ≤ r k) ∧
        e = Matrix.frobeniusNorm (T - X)} :=
  le_sqrt_mul_sInf_of_forall (fun X ↦ Matrix.frobeniusNorm (T - X))
    (Matrix.frobeniusNorm_nonneg _) ⟨0, rank_modeUnfold_zero r⟩ d
    fun _ hX ↦ frobeniusNorm_sub_truncatedHOSVD_eval_le_sqrt_mul hX

end TruncatedHOSVDQuasiOpt

/-! ### 4. Multilinear unfolding-rank subadditivity and unrestricted Tucker characterizations -/

section MultilinearRankTucker

variable {d : ℕ} {n : Fin d → ℕ}

/-- Mode-`k` unfolding rank is subadditive over a field. -/
theorem rank_modeUnfold_add_le {K : Type*} [Field K]
    (T₁ T₂ : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    (Matrix.modeUnfold k (T₁ + T₂)).rank ≤
      (Matrix.modeUnfold k T₁).rank + (Matrix.modeUnfold k T₂).rank := by
  have hadd : Matrix.modeUnfold k (T₁ + T₂) = Matrix.modeUnfold k T₁ + Matrix.modeUnfold k T₂ := by
    ext; simp [Matrix.modeUnfold_apply]
  rw [hadd]
  exact Matrix.rank_add_le (Matrix.modeUnfold k T₁) (Matrix.modeUnfold k T₂)

/-- **Orthogonal Tucker characterization** over `ℝ` for an unrestricted rank profile `r`,
realized at truncated ranks `fun k ↦ min (r k) (n k)`. -/
theorem rank_modeUnfold_le_iff_exists_orthogonal_tuckerDecomp_min
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (∀ k : Fin d, (Matrix.modeUnfold k T).rank ≤ r k) ↔
      ∃ D : Matrix.TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ,
        D.IsOrthogonal ∧ D.eval = T :=
  ⟨fun hT ↦ ⟨truncatedHOSVD T r, isOrthogonal_truncatedHOSVD T r,
      truncatedHOSVD_exact_of_rank_le hT⟩,
   fun ⟨D, _, hD⟩ k ↦ hD ▸ (rank_modeUnfold_tuckerDecomp_eval_le D k).trans (min_le_left _ _)⟩

/-- **Exact-dimension orthogonal Tucker characterization** over `ℝ` when `r k ≤ n k`. -/
theorem rank_modeUnfold_le_iff_exists_orthogonal_tuckerDecomp_of_le {r : Fin d → ℕ}
    (hr : ∀ k : Fin d, r k ≤ n k) (T : ((k : Fin d) → Fin (n k)) → ℝ) :
    (∀ k : Fin d, (Matrix.modeUnfold k T).rank ≤ r k) ↔
      ∃ D : Matrix.TuckerDecomp d n r ℝ, D.IsOrthogonal ∧ D.eval = T := by
  rw [rank_modeUnfold_le_iff_exists_orthogonal_tuckerDecomp_min,
    show (fun k ↦ min (r k) (n k)) = r from funext fun k ↦ min_eq_left (hr k)]

/-- **General Tucker characterization** over `ℝ` for an arbitrary rank profile `r`
(including oversized ranks `r k > n k` where orthogonal factors cannot exist). -/
theorem rank_modeUnfold_le_iff_exists_tuckerDecomp
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (∀ k : Fin d, (Matrix.modeUnfold k T).rank ≤ r k) ↔
      ∃ D : Matrix.TuckerDecomp d n r ℝ, D.eval = T := by
  refine ⟨fun hT ↦ ?_, fun ⟨D, hD⟩ k ↦ hD ▸ rank_modeUnfold_tuckerDecomp_eval_le D k⟩
  obtain ⟨D₀, _, hD₀⟩ := (rank_modeUnfold_le_iff_exists_orthogonal_tuckerDecomp_min T r).mp hT
  let r₀ := fun k ↦ min (r k) (n k)
  let core' : ((k : Fin d) → Fin (r k)) → ℝ := fun idx ↦
    if h : ∀ k, (idx k : ℕ) < r₀ k then D₀.core (fun k ↦ ⟨(idx k).1, h k⟩) else 0
  let factors' : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ := fun k ↦
    Matrix.of fun i j ↦ if h : (j : ℕ) < r₀ k then D₀.factors k i ⟨j.1, h⟩ else 0
  refine ⟨⟨core', factors'⟩, (funext fun i ↦ ?_).trans hD₀⟩
  rw [Matrix.TuckerDecomp.eval_apply, Matrix.TuckerDecomp.eval_apply]
  let emb : ((k : Fin d) → Fin (r₀ k)) ↪ ((k : Fin d) → Fin (r k)) :=
    ⟨fun idx₀ k ↦ Fin.castLE (min_le_left _ _) (idx₀ k), fun _ _ hab ↦ funext fun k ↦
      Fin.ext (by simpa using congr_arg Fin.val (congr_fun hab k))⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun idx _ hnot ↦ by
    have hfail : ¬ ∀ k, (idx k : ℕ) < r₀ k := fun hall ↦ hnot (Finset.mem_map.mpr
      ⟨fun k ↦ ⟨(idx k).1, hall k⟩, Finset.mem_univ _, funext fun _ ↦ Fin.ext rfl⟩)
    simp [core', hfail], Finset.sum_map]
  refine Finset.sum_congr rfl fun idx₀ _ ↦ congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : (emb idx₀ k : ℕ) < r₀ k := (idx₀ k).2
    simp only [factors', Matrix.of_apply, hk, ↓reduceDIte]
    rfl
  · have hall : ∀ k, (emb idx₀ k : ℕ) < r₀ k := fun k ↦ (idx₀ k).2
    change (if h : ∀ k, (emb idx₀ k : ℕ) < r₀ k then _ else 0) = _
    split_ifs
    rfl

/-- Infimal Frobenius approximation error over unfolding-rank-bounded tensors agrees with the
infimal Frobenius approximation error over general Tucker decompositions of rank profile `r`. -/
theorem sInf_frobeniusNorm_sub_rank_le_eq_tucker (T : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    sInf {e : ℝ | ∃ X, (∀ k : Fin d, (Matrix.modeUnfold k X).rank ≤ r k) ∧
        e = Matrix.frobeniusNorm (T - X)} =
      sInf {e : ℝ | ∃ D : Matrix.TuckerDecomp d n r ℝ, e = Matrix.frobeniusNorm (T - D.eval)} := by
  congr 1
  ext e
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨D, rfl⟩ := (rank_modeUnfold_le_iff_exists_tuckerDecomp X r).mp hX
    exact ⟨D, rfl⟩
  · rintro ⟨D, rfl⟩
    exact ⟨D.eval, (rank_modeUnfold_le_iff_exists_tuckerDecomp D.eval r).mpr ⟨D, rfl⟩, rfl⟩

/-- **Hackbusch's truncated HOSVD `√d`-quasi-optimality theorem** for `(truncatedHOSVD T r).eval`,
combining rank admissibility, mode-tail error control, infimal `sInf` bounds over both
multilinear-rank-constrained tensors and arbitrary-rank Tucker decompositions, and exact
recovery. -/
theorem truncatedHOSVD_quasiOptimality_sqrtD (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (∀ k : Fin d, (Matrix.modeUnfold k (truncatedHOSVD T r).eval).rank ≤ r k) ∧
    Matrix.frobeniusNorm (T - (truncatedHOSVD T r).eval) ^ 2 ≤
      ∑ k : Fin d, hosvdModeTailSq T r k ∧
    ∑ k : Fin d, hosvdModeTailSq T r k ≤
      (d : ℝ) * sInf {e : ℝ | ∃ X, (∀ k : Fin d, (Matrix.modeUnfold k X).rank ≤ r k) ∧
        e = Matrix.frobeniusNorm (T - X) ^ 2} ∧
    Matrix.frobeniusNorm (T - (truncatedHOSVD T r).eval) ≤
      Real.sqrt d * sInf {e : ℝ | ∃ X, (∀ k : Fin d, (Matrix.modeUnfold k X).rank ≤ r k) ∧
        e = Matrix.frobeniusNorm (T - X)} ∧
    Matrix.frobeniusNorm (T - (truncatedHOSVD T r).eval) ≤
      Real.sqrt d * sInf {e : ℝ | ∃ D : Matrix.TuckerDecomp d n r ℝ,
        e = Matrix.frobeniusNorm (T - D.eval)} ∧
    ((∀ k : Fin d, (Matrix.modeUnfold k T).rank ≤ r k) → (truncatedHOSVD T r).eval = T) :=
  ⟨fun k ↦ (rank_modeUnfold_tuckerDecomp_eval_le (truncatedHOSVD T r) k).trans (min_le_left _ _),
    sq_frobeniusNorm_sub_truncatedHOSVD_eval_le_sum T r,
    sum_hosvdModeTailSq_le_mul_sInf_sq T r,
    truncatedHOSVD_sqrtD_norm_sInf T r,
    by rw [← sInf_frobeniusNorm_sub_rank_le_eq_tucker]; exact truncatedHOSVD_sqrtD_norm_sInf T r,
    fun hT ↦ truncatedHOSVD_exact_of_rank_le hT⟩

end MultilinearRankTucker

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative non-vacuity and sharpness witness for unrestricted Tucker
characterizations on canonical `Matrix.idTensorFinTwo`: exact rank separation `![2, 2]` vs
`![1, 1]`, existence of an oversized `![3, 3]` general Tucker factorization, and impossibility
of an orthogonal `![3, 3]` Tucker factorization. -/
private theorem exists_tucker_rank_pos_and_neg_witness :
    ∃ (T : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ)
      (D : Matrix.TuckerDecomp 2 ![2, 2] ![3, 3] ℝ),
      T ≠ 0 ∧ (∀ k : Fin 2, (Matrix.modeUnfold k T).rank ≤ ![2, 2] k) ∧
      ¬ (∀ k : Fin 2, (Matrix.modeUnfold k T).rank ≤ ![1, 1] k) ∧
      D.eval = T ∧ ∀ D' : Matrix.TuckerDecomp 2 ![2, 2] ![3, 3] ℝ, ¬ D'.IsOrthogonal := by
  have hrank : ∀ k : Fin 2, (Matrix.modeUnfold k Matrix.idTensorFinTwo).rank = 2 := fun k ↦ by
    refine le_antisymm
      ((Matrix.modeUnfold k Matrix.idTensorFinTwo).rank_le_card_height.trans_eq
        (by rw [Fintype.card_fin]; fin_cases k <;> rfl)) ?_
    let M := Matrix.modeUnfold k Matrix.idTensorFinTwo
    let row : Fin 2 → Fin (![2, 2] k) := fun i ↦ ⟨i.1, by fin_cases k <;> exact i.2⟩
    let col : Fin 2 → (x : {x : Fin 2 // x ≠ k}) → Fin (![2, 2] x.1) :=
      fun j ⟨x, _⟩ ↦ ⟨j.1, by fin_cases x <;> exact j.2⟩
    have hsub : M.submatrix row col = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp only [Matrix.submatrix_apply, M, Matrix.modeUnfold_apply, Matrix.idTensorFinTwo_apply]
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [row, col]
    have hle := M.rank_submatrix_le row col
    rwa [hsub, Matrix.rank_one, Fintype.card_fin] at hle
  have hpos : ∀ k : Fin 2, (Matrix.modeUnfold k Matrix.idTensorFinTwo).rank ≤ ![2, 2] k :=
    fun k ↦ by rw [hrank k]; fin_cases k <;> decide
  have hpos3 : ∀ k : Fin 2, (Matrix.modeUnfold k Matrix.idTensorFinTwo).rank ≤ ![3, 3] k :=
    fun k ↦ by rw [hrank k]; fin_cases k <;> decide
  obtain ⟨D, hDeval⟩ :=
    (rank_modeUnfold_le_iff_exists_tuckerDecomp Matrix.idTensorFinTwo ![3, 3]).mp hpos3
  refine ⟨Matrix.idTensorFinTwo, D, fun h0 ↦ by
      have hv := congr_fun h0 (fun k ↦ ⟨0, by fin_cases k <;> decide⟩)
      simp [Matrix.idTensorFinTwo_apply] at hv,
    hpos, fun h ↦ by have h0 := h 0; rw [hrank 0] at h0; simp at h0, hDeval, fun D' hD' ↦ ?_⟩
  have horth := Matrix.isOrthonormalCols_iff.mp (Matrix.TuckerDecomp.isOrthogonal_iff.mp hD' 0)
  have hcard : (3 : ℕ) ≤ 2 := by
    calc 3 = (1 : Matrix (Fin (![3, 3] 0)) (Fin (![3, 3] 0)) ℝ).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]; rfl
      _ = ((D'.factors 0)ᵀ * D'.factors 0).rank := by rw [horth]
      _ ≤ (D'.factors 0).rank := Matrix.rank_mul_le_right _ _
      _ ≤ 2 := (D'.factors 0).rank_le_card_height.trans_eq (by rw [Fintype.card_fin]; rfl)
  omega

private lemma modeSliceNormSq_diagTensorFinTwoThree_zero (α : Fin 2) :
    PaperLib.Matrix.modeSliceNormSq PaperLib.Matrix.diagTensorFinTwoThree 0 α =
      ∑ a : Fin 2, ∑ b : Fin 2,
        ‖PaperLib.Matrix.diagTensorFinTwoThree
          (fun j : Fin 3 ↦ if j = 0 then α else if j = 1 then a else b)‖ ^ 2 := by
  let e : ((j : {j : Fin 3 // j ≠ 0}) → Fin 2) ≃ Fin 2 × Fin 2 :=
    ⟨fun rest ↦ (rest ⟨1, by decide⟩, rest ⟨2, by decide⟩),
     fun p j ↦ if j.1 = 1 then p.1 else p.2,
     fun _ ↦ funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> [exact (hj rfl).elim; simp; simp],
     fun ⟨_, _⟩ ↦ by simp⟩
  rw [PaperLib.Matrix.modeSliceNormSq_def, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun rest ↦ congr_arg (fun x : ℝ ↦ ‖x‖ ^ 2) ?_
  rw [PaperLib.Matrix.modeSlice_apply]
  congr 1
  funext j
  fin_cases j <;> simp [e]

/-- Positive non-vacuity witness for De Lathauwer full HOSVD on canonical
`PaperLib.Matrix.diagTensorFinTwoThree`. -/
private theorem exists_deLathauwerHOSVD_pos_witness :
    ∃ (T : (Fin 3 → Fin 2) → ℝ) (U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℝ)
      (S : (Fin 3 → Fin 2) → ℝ),
      T ≠ 0 ∧ PaperLib.Matrix.IsAllOrthogonal S ∧ PaperLib.Matrix.IsModeOrdered S ∧
      PaperLib.Matrix.IsHOSVD T U S ∧
      PaperLib.Matrix.modeSliceNorm S 0 0 = 2 ∧ PaperLib.Matrix.modeSliceNorm S 0 1 = 1 ∧
      Matrix.frobeniusNorm S = Matrix.frobeniusNorm T := by
  let S : (Fin 3 → Fin 2) → ℝ := PaperLib.Matrix.diagTensorFinTwoThree
  let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℝ := fun _ ↦ 1
  have hHOSVD : PaperLib.Matrix.IsHOSVD S U S := (PaperLib.Matrix.isHOSVD_def S U S).mpr
    ⟨by rw [show (fun k : Fin 3 ↦ (U k : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ ↦ 1 from rfl,
      Matrix.multilinearContract_one],
     PaperLib.Matrix.isAllOrthogonal_diagTensorFinTwoThree,
     PaperLib.Matrix.isModeOrdered_diagTensorFinTwoThree⟩
  refine ⟨S, U, S, fun h0 ↦ by have hv := congr_fun h0 (fun _ ↦ 0)
                               simp [S, PaperLib.Matrix.diagTensorFinTwoThree_apply] at hv,
    PaperLib.Matrix.isAllOrthogonal_diagTensorFinTwoThree,
    PaperLib.Matrix.isModeOrdered_diagTensorFinTwoThree,
    hHOSVD, ?_, ?_, frobeniusNorm_of_isHOSVD hHOSVD⟩
  · dsimp only [S]
    rw [PaperLib.Matrix.modeSliceNorm_def, modeSliceNormSq_diagTensorFinTwoThree_zero 0]
    simp [PaperLib.Matrix.diagTensorFinTwoThree_apply, Fin.sum_univ_two]
  · dsimp only [S]
    rw [PaperLib.Matrix.modeSliceNorm_def, modeSliceNormSq_diagTensorFinTwoThree_zero 1]
    simp only [Fin.sum_univ_two, PaperLib.Matrix.diagTensorFinTwoThree_apply]
    norm_num

/-- Negative sharpness witness for HOSVD core axioms on nonzero `2 × 2 × 2` tensors. -/
private theorem exists_deLathauwerHOSVD_neg_witness :
    ∃ (T₁ T₂ : (Fin 3 → Fin 2) → ℝ),
      T₁ ≠ 0 ∧ ¬ PaperLib.Matrix.IsAllOrthogonal T₁ ∧
      T₂ ≠ 0 ∧ ¬ PaperLib.Matrix.IsModeOrdered T₂ :=
  ⟨fun _ ↦ 1, fun i ↦ if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then 1
      else if i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 1 then 2 else 0,
    fun h ↦ by simpa using congr_fun h (fun _ ↦ 0),
    PaperLib.Matrix.not_isAllOrthogonal_fin_two_three,
    fun h ↦ by simpa using congr_fun h (fun _ ↦ 0),
    PaperLib.Matrix.not_isModeOrdered_fin_two_three⟩

/-- Quantitative positive and negative sharpness witness for truncated HOSVD on canonical
`PaperLib.Matrix.diagTensorFinTwoThree`: exact recovery at `![2, 2, 2]` and strict lower bound
`≥ 1` on both the infimal rank-`![1, 1, 1]` error and the truncated HOSVD error. -/
private theorem exists_truncatedHOSVD_strict_gap_witness :
    ∃ (T : ((k : Fin 3) → Fin 2) → ℝ) (rExact rTrunc : Fin 3 → ℕ),
      T ≠ 0 ∧ (∀ k : Fin 3, (Matrix.modeUnfold k T).rank ≤ rExact k) ∧
      (truncatedHOSVD T rExact).eval = T ∧
      ¬ (∀ k : Fin 3, (Matrix.modeUnfold k T).rank ≤ rTrunc k) ∧
      1 ≤ sInf {e : ℝ | ∃ X, (∀ k : Fin 3, (Matrix.modeUnfold k X).rank ≤ rTrunc k) ∧
        e = Matrix.frobeniusNorm (T - X)} ∧
      1 ≤ Matrix.frobeniusNorm (T - (truncatedHOSVD T rTrunc).eval) := by
  let T : (Fin 3 → Fin 2) → ℝ := PaperLib.Matrix.diagTensorFinTwoThree
  let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℝ := fun _ ↦ 1
  have hHOSVD : PaperLib.Matrix.IsHOSVD T U T := (PaperLib.Matrix.isHOSVD_def T U T).mpr
    ⟨by rw [show (fun k : Fin 3 ↦ (U k : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ ↦ 1 from rfl,
      Matrix.multilinearContract_one],
     PaperLib.Matrix.isAllOrthogonal_diagTensorFinTwoThree,
     PaperLib.Matrix.isModeOrdered_diagTensorFinTwoThree⟩
  have hExact : ∀ k : Fin 3, (Matrix.modeUnfold k T).rank ≤ ![2, 2, 2] k := fun k ↦ by
    have hle := (Matrix.modeUnfold k T).rank_le_card_height
    fin_cases k <;> simpa using hle
  have hslice1 : PaperLib.Matrix.modeSliceNorm T 0 1 = 1 := by
    dsimp only [T]
    rw [PaperLib.Matrix.modeSliceNorm_def, modeSliceNormSq_diagTensorFinTwoThree_zero 1]
    simp only [Fin.sum_univ_two, PaperLib.Matrix.diagTensorFinTwoThree_apply]
    norm_num
  have hsv1 : (Matrix.modeUnfold 0 T).singularValue 1 = 1 := by
    rw [Matrix.singularValue_def]
    have h := PaperLib.Matrix.modeSliceNorm_eq_singularValues_of_isHOSVD hHOSVD 0 1
    rw [hslice1] at h
    change (Matrix.modeUnfold 0 T).toEuclideanLin.singularValues ((1 : Fin 2) : ℕ) = 1
    exact h.symm
  have htail : hosvdModeTailSq T ![1, 1, 1] 0 = 1 := by
    rw [hosvdModeTailSq_def]
    have hIco : Finset.Ico (![1, 1, 1] 0) 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, hsv1, one_pow]
  have hlower : ∀ X : (Fin 3 → Fin 2) → ℝ,
      (∀ k : Fin 3, (Matrix.modeUnfold k X).rank ≤ ![1, 1, 1] k) →
      1 ≤ Matrix.frobeniusNorm (T - X) := fun X hX ↦ by
    have hsq : (1 : ℝ) ^ 2 ≤ Matrix.frobeniusNorm (T - X) ^ 2 := by
      rw [one_pow, ← htail]
      exact hosvdModeTailSq_le_sq_frobeniusNorm_sub (T := T) hX 0
    exact (sq_le_sq₀ (by norm_num) (Matrix.frobeniusNorm_nonneg _)).mp hsq
  have hsInf : 1 ≤ sInf {e : ℝ | ∃ X,
      (∀ k : Fin 3, (Matrix.modeUnfold k X).rank ≤ ![1, 1, 1] k) ∧
      e = Matrix.frobeniusNorm (T - X)} :=
    le_csInf ⟨Matrix.frobeniusNorm (T - 0), 0, rank_modeUnfold_zero ![1, 1, 1], rfl⟩ <| by
      rintro e ⟨X, hX, rfl⟩; exact hlower X hX
  have hNotTrunc : ¬ (∀ k : Fin 3, (Matrix.modeUnfold k T).rank ≤ ![1, 1, 1] k) := fun hT ↦ by
    have h1 := hlower T hT
    rw [sub_self, Matrix.frobeniusNorm_zero] at h1
    norm_num at h1
  refine ⟨T, ![2, 2, 2], ![1, 1, 1], fun h0 ↦ by
      have hv := congr_fun h0 (fun _ ↦ 0)
      simp [T, PaperLib.Matrix.diagTensorFinTwoThree_apply] at hv,
    hExact, (truncatedHOSVD_quasiOptimality_sqrtD T ![2, 2, 2]).2.2.2.2.2 hExact, hNotTrunc,
    hsInf, hlower _ (truncatedHOSVD_quasiOptimality_sqrtD T ![1, 1, 1]).1⟩

end Witnesses

end PaperLib.NumericalAnalysis.TensorMethod
