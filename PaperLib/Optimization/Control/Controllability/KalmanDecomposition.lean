module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Kalman Controllable Canonical Decomposition and Popov--Belevitch--Hautus Eigenvalue Test

This module develops complex left-spectral theory, the Kalman controllable canonical block
decomposition, and the Popov--Belevitch--Hautus (PBH) modal controllability test for real LTI
systems $x_{k+1} = A x_k + B u_k$:

1. **Complex left eigenspaces, spectrum, and geometric multiplicity**: `Matrix.leftEigenspace`,
   `Matrix.complexSpectrum` (`Matrix.mem_complexSpectrum_iff_det_eq_zero`), `Matrix.geomMult`,
   `Matrix.maxGeomMult`, and `Matrix.complexSpectrum_subset_real_of_transpose_eq`.
2. **Kalman controllable canonical decomposition**: `Matrix.HasKalmanControllableDecomp`,
   `Matrix.exists_kalman_controllable_decomposition` (via `Matrix.reachableSubmodule` and
   `Matrix.IsControllable`), and `Matrix.finrank_reachableSubmodule_lt_of_not_isControllable`.
3. **Controllable eigenvalues and PBH test**: `Matrix.IsControllableEigenvalue`,
   `Matrix.isControllableEigenvalue_iff_pbh`, and non-degenerate `2 × 2` witnesses.

All results are proved under standard Lean axioms., and
`\label{prop:mh_controllable_eigenvalue_witnesses}`.
-/

public section

namespace Matrix

/-! ### 1. Complex left eigenspaces, spectrum, and geometric multiplicity -/

/-- Complex left eigenspace `{w : α → ℂ | w ᵥ* A = lam • w}` of `A` at `lam : ℂ`. -/
noncomputable def leftEigenspace {α : Type*} [Fintype α]
    (A : Matrix α α ℝ) (lam : ℂ) : Submodule ℂ (α → ℂ) :=
  Module.End.eigenspace (A.map (algebraMap ℝ ℂ))ᵀ.mulVecLin lam

/-- Defining expression for `Matrix.leftEigenspace`. -/
theorem leftEigenspace_def {α : Type*} [Fintype α] (A : Matrix α α ℝ) (lam : ℂ) :
    leftEigenspace A lam =
      Module.End.eigenspace (A.map (algebraMap ℝ ℂ))ᵀ.mulVecLin lam := by rfl

/-- Membership characterization of `Matrix.leftEigenspace`. -/
@[simp]
lemma mem_leftEigenspace_iff {α : Type*} [Fintype α]
    {A : Matrix α α ℝ} {lam : ℂ} {w : α → ℂ} :
    w ∈ leftEigenspace A lam ↔ w ᵥ* A.map (algebraMap ℝ ℂ) = lam • w := by
  rw [leftEigenspace_def, Module.End.mem_eigenspace_iff, mulVecLin_apply, mulVec_transpose]

/-- Complex spectrum `{lam : ℂ | leftEigenspace A lam ≠ ⊥}` of a real square matrix `A`. -/
noncomputable def complexSpectrum {α : Type*} [Fintype α] (A : Matrix α α ℝ) : Set ℂ :=
  {lam : ℂ | leftEigenspace A lam ≠ ⊥}

/-- Defining set expression for `Matrix.complexSpectrum`. -/
theorem complexSpectrum_def {α : Type*} [Fintype α] (A : Matrix α α ℝ) :
    complexSpectrum A = {lam : ℂ | leftEigenspace A lam ≠ ⊥} := by rfl

/-- Left-eigenvector characterization of `Matrix.complexSpectrum`. -/
theorem mem_complexSpectrum_iff {α : Type*} [Fintype α] {A : Matrix α α ℝ} {lam : ℂ} :
    lam ∈ complexSpectrum A ↔ ∃ w : α → ℂ, w ≠ 0 ∧ w ᵥ* A.map (algebraMap ℝ ℂ) = lam • w := by
  simp only [complexSpectrum_def, Set.mem_ofPred_eq, ne_eq, Submodule.eq_bot_iff, not_forall,
    exists_prop, mem_leftEigenspace_iff]
  exact exists_congr fun _ ↦ and_comm

/-- Determinant characterization of `Matrix.complexSpectrum`. -/
theorem mem_complexSpectrum_iff_det_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} {lam : ℂ} :
    lam ∈ complexSpectrum A ↔ (lam • (1 : Matrix α α ℂ) - A.map (algebraMap ℝ ℂ)).det = 0 := by
  rw [mem_complexSpectrum_iff]
  have heq :
      (∃ w : α → ℂ, w ≠ 0 ∧ w ᵥ* A.map (algebraMap ℝ ℂ) = lam • w) ↔
      (∃ w : α → ℂ, w ≠ 0 ∧
        (lam • (1 : Matrix α α ℂ) - A.map (algebraMap ℝ ℂ))ᵀ *ᵥ w = 0) := by
    refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
    rw [transpose_sub, transpose_smul, transpose_one, sub_mulVec, smul_mulVec, one_mulVec,
      mulVec_transpose, sub_eq_zero, eq_comm]
  rw [heq, exists_mulVec_eq_zero_iff, det_transpose]

/-- Geometric multiplicity `Module.finrank ℂ (leftEigenspace A lam)` of `lam : ℂ` for `A`. -/
noncomputable def geomMult {α : Type*} [Fintype α] (A : Matrix α α ℝ) (lam : ℂ) : ℕ :=
  Module.finrank ℂ (leftEigenspace A lam)

/-- Defining expression for `Matrix.geomMult`. -/
theorem geomMult_def {α : Type*} [Fintype α] (A : Matrix α α ℝ) (lam : ℂ) :
    geomMult A lam = Module.finrank ℂ (leftEigenspace A lam) := by rfl

/-- Positivity of `Matrix.geomMult A lam` characterizes `lam ∈ complexSpectrum A`. -/
theorem geomMult_pos_iff_mem_complexSpectrum {α : Type*} [Fintype α]
    {A : Matrix α α ℝ} {lam : ℂ} :
    0 < geomMult A lam ↔ lam ∈ complexSpectrum A := by
  rw [geomMult_def, complexSpectrum_def, Set.mem_ofPred_eq, Nat.pos_iff_ne_zero, ne_eq,
    Submodule.finrank_eq_zero]

/-- The geometric multiplicity `Matrix.geomMult A lam` is bounded above by `Fintype.card α`. -/
theorem geomMult_le_card {α : Type*} [Fintype α] (A : Matrix α α ℝ) (lam : ℂ) :
    geomMult A lam ≤ Fintype.card α := by
  rw [geomMult_def]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ)

/-- Maximum geometric multiplicity of `A` over a spectral subset `Δ ⊆ ℂ`. -/
noncomputable def maxGeomMult {α : Type*} [Fintype α] (A : Matrix α α ℝ) (Δ : Set ℂ) : ℕ :=
  sSup (geomMult A '' Δ)

/-- Defining expression for `Matrix.maxGeomMult`. -/
theorem maxGeomMult_def {α : Type*} [Fintype α] (A : Matrix α α ℝ) (Δ : Set ℂ) :
    maxGeomMult A Δ = sSup (geomMult A '' Δ) := by rfl

/-- The image `geomMult A '' Δ` is bounded above by `Fintype.card α`. -/
theorem bddAbove_geomMult_image {α : Type*} [Fintype α] (A : Matrix α α ℝ) (Δ : Set ℂ) :
    BddAbove (geomMult A '' Δ) :=
  ⟨Fintype.card α, by rintro _ ⟨lam, _, rfl⟩; exact geomMult_le_card A lam⟩

/-- For every `lam ∈ Δ`, `geomMult A lam ≤ maxGeomMult A Δ`. -/
theorem geomMult_le_maxGeomMult {α : Type*} [Fintype α]
    (A : Matrix α α ℝ) {Δ : Set ℂ} {lam : ℂ} (hlam : lam ∈ Δ) :
    geomMult A lam ≤ maxGeomMult A Δ :=
  le_csSup (bddAbove_geomMult_image A Δ) ⟨lam, hlam, rfl⟩

/-- Upper-bound characterization `maxGeomMult A Δ ≤ k`. -/
theorem maxGeomMult_le_iff {α : Type*} [Fintype α]
    {A : Matrix α α ℝ} {Δ : Set ℂ} {k : ℕ} :
    maxGeomMult A Δ ≤ k ↔ ∀ lam ∈ Δ, geomMult A lam ≤ k := by
  rw [maxGeomMult_def]
  by_cases hne : Δ.Nonempty
  · rw [csSup_le_iff (bddAbove_geomMult_image A Δ) (hne.image _)]
    simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Every complex eigenvalue of a symmetric real matrix (`Aᵀ = A`) is real. -/
theorem complexSpectrum_subset_real_of_transpose_eq {α : Type*} [Fintype α]
    {A : Matrix α α ℝ} (hA : Aᵀ = A) {lam : ℂ} (hlam : lam ∈ complexSpectrum A) :
    ∃ r : ℝ, (r : ℂ) = lam := by
  obtain ⟨w, hw, hwA⟩ := mem_complexSpectrum_iff.mp hlam
  let M : Matrix α α ℂ := A.map (algebraMap ℝ ℂ)
  have hMw : M *ᵥ w = lam • w := by
    have hMt : Mᵀ = M := by
      ext i j
      exact congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hA i) j)
    rwa [← hMt, mulVec_transpose]
  let nrm : ℂ := star w ⬝ᵥ w
  let ray : ℂ := star w ⬝ᵥ (M *ᵥ w)
  have hray_eq : ray = lam * nrm := by simp [ray, nrm, hMw, dotProduct_smul]
  have hconj_mul : ∀ z : ℂ, star z * z = ((z.re * z.re + z.im * z.im : ℝ) : ℂ) := by
    intro z
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re]
      ring
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]
      ring
  have hnrm_ne : nrm ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    have hre : nrm.re = ∑ i : α, ((w i).re * (w i).re + (w i).im * (w i).im) := by
      simp only [nrm, dotProduct, Pi.star_apply, hconj_mul, ← Complex.ofReal_sum,
        Complex.ofReal_re]
    have hre_pos : 0 < nrm.re := by
      rw [hre]
      refine Finset.sum_pos' (fun i _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, ?_⟩
      by_cases hr : (w i₀).re = 0
      · have hi : (w i₀).im ≠ 0 := fun him ↦ hi₀ (Complex.ext hr him)
        exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hi)
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hnrm_conj : star nrm = nrm := by
    have hnrm_real : nrm = ((∑ i : α, ((w i).re * (w i).re + (w i).im * (w i).im) : ℝ) : ℂ) := by
      simp only [nrm, dotProduct, Pi.star_apply, hconj_mul, ← Complex.ofReal_sum]
    rw [hnrm_real]
    exact Complex.conj_ofReal _
  have hray_conj : star ray = ray := by
    simp only [ray, M, dotProduct, mulVec, Finset.mul_sum, star_sum, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := (congrFun (congrFun hA j) i).symm
    rw [star_mul, star_mul, star_star, Complex.star_def]
    simp only [map_apply, Complex.coe_algebraMap, Complex.conj_ofReal]
    rw [hij]
    ring
  have hlam_conj : star lam = lam := by
    have hmul : star lam * nrm = lam * nrm := by
      calc
        star lam * nrm = star lam * star nrm := by rw [hnrm_conj]
        _ = star (lam * nrm) := (star_mul' lam nrm).symm
        _ = star ray := by rw [hray_eq]
        _ = ray := hray_conj
        _ = lam * nrm := hray_eq
    exact mul_right_cancel₀ hnrm_ne hmul
  have him : lam.im = 0 := by
    have h := congrArg Complex.im hlam_conj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact ⟨lam.re, Complex.ext rfl (by simp [him])⟩

/-! ### 2. Kalman controllable canonical decomposition -/

/-- Specification of a Kalman controllable canonical decomposition of `(A, B)`: `T` is invertible,
`T⁻¹ * A * T` is block upper-triangular with controllable `(1,1)` block `(A₁₁, B₁)`, and `T⁻¹ * B`
has zero bottom block. -/
def HasKalmanControllableDecomp {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (q : ℕ)
    (e : Fin q ⊕ Fin (Fintype.card α - q) ≃ α) (T : Matrix α α ℝ)
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin (Fintype.card α - q)) ℝ)
    (A₂₂ : Matrix (Fin (Fintype.card α - q)) (Fin (Fintype.card α - q)) ℝ)
    (B₁ : Matrix (Fin q) β ℝ) : Prop :=
  IsUnit T.det ∧
  (T⁻¹ * A * T).submatrix e e = fromBlocks A₁₁ A₁₂ 0 A₂₂ ∧
  (T⁻¹ * B).submatrix e id = fromRows B₁ 0 ∧
  IsControllable A₁₁ B₁

/-- Defining proposition for `Matrix.HasKalmanControllableDecomp`. -/
theorem hasKalmanControllableDecomp_def {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (q : ℕ)
    (e : Fin q ⊕ Fin (Fintype.card α - q) ≃ α) (T : Matrix α α ℝ)
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin (Fintype.card α - q)) ℝ)
    (A₂₂ : Matrix (Fin (Fintype.card α - q)) (Fin (Fintype.card α - q)) ℝ)
    (B₁ : Matrix (Fin q) β ℝ) :
    HasKalmanControllableDecomp A B q e T A₁₁ A₁₂ A₂₂ B₁ =
      (IsUnit T.det ∧
        (T⁻¹ * A * T).submatrix e e = fromBlocks A₁₁ A₁₂ 0 A₂₂ ∧
        (T⁻¹ * B).submatrix e id = fromRows B₁ 0 ∧
        IsControllable A₁₁ B₁) := by rfl

/-- **Existence of Kalman controllable canonical decomposition.** Every finite-dimensional real
LTI pair `(A, B)` admits an invertible similarity transformation into block upper-triangular form
with controllable `(1,1)` block `(A₁₁, B₁)` of dimension `finrank ℝ (reachableSubmodule A B)`. -/
theorem exists_kalman_controllable_decomposition {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (A : Matrix α α ℝ) (B : Matrix α β ℝ) :
    let q := Module.finrank ℝ (reachableSubmodule A B)
    ∃ (e : Fin q ⊕ Fin (Fintype.card α - q) ≃ α) (T : Matrix α α ℝ)
      (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin (Fintype.card α - q)) ℝ)
      (A₂₂ : Matrix (Fin (Fintype.card α - q)) (Fin (Fintype.card α - q)) ℝ)
      (B₁ : Matrix (Fin q) β ℝ),
      HasKalmanControllableDecomp A B q e T A₁₁ A₁₂ A₂₂ B₁ := by
  intro q
  classical
  let R : Submodule ℝ (α → ℝ) := reachableSubmodule A B
  have hq_le : q ≤ Fintype.card α :=
    (Submodule.finrank_le R).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)
  obtain ⟨W, hRW⟩ := Submodule.exists_isCompl R
  have hWdim : Module.finrank ℝ W = Fintype.card α - q := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hRW
    rw [Module.finrank_fintype_fun_eq_card] at hsum
    change q + Module.finrank ℝ W = Fintype.card α at hsum
    omega
  let bR : Module.Basis (Fin q) ℝ R := Module.finBasis ℝ R
  let bW : Module.Basis (Fin (Fintype.card α - q)) ℝ W :=
    (Module.finBasis ℝ W).reindex (finCongr hWdim)
  let eRW : (R × W) ≃ₗ[ℝ] (α → ℝ) := Submodule.prodEquivOfIsCompl R W hRW
  let bSum : Module.Basis (Fin q ⊕ Fin (Fintype.card α - q)) ℝ (α → ℝ) :=
    (bR.prod bW).map eRW
  have hcard : Fintype.card (Fin q ⊕ Fin (Fintype.card α - q)) = Fintype.card α := by
    simp [Nat.add_sub_cancel' hq_le]
  let e : Fin q ⊕ Fin (Fintype.card α - q) ≃ α := Fintype.equivOfCardEq hcard
  let b : Module.Basis α ℝ (α → ℝ) := bSum.reindex e
  let bStd : Module.Basis α ℝ (α → ℝ) := Pi.basisFun ℝ α
  let T : Matrix α α ℝ := bStd.toMatrix b
  let Q : Matrix α α ℝ := b.toMatrix bStd
  have hTQ : T * Q = 1 := bStd.toMatrix_mul_toMatrix_flip b
  have hTdet : IsUnit T.det := isUnit_det_of_right_inverse hTQ
  have hTinv : T⁻¹ = Q := inv_eq_right_inv hTQ
  have hmem_inl : ∀ j : Fin q, bSum (Sum.inl j) ∈ R := fun j ↦ by
    change eRW ((bR.prod bW) (Sum.inl j)) ∈ R
    simp [eRW, Module.Basis.prod, Submodule.coe_prodEquivOfIsCompl']
  have hrepr_inl : ∀ x ∈ R, ∀ i : Fin (Fintype.card α - q), bSum.repr x (Sum.inr i) = 0 := by
    intro x hx i
    change (bR.prod bW).repr (eRW.symm x) (Sum.inr i) = 0
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left R W hRW (⟨x, hx⟩ : R)]
    simp [Module.Basis.prod_repr_inr]
  have hQ_mulVec : ∀ (v : α → ℝ) (s : Fin q ⊕ Fin (Fintype.card α - q)),
      (Q *ᵥ v) (e s) = bSum.repr v s := by
    intro v s
    have h1 := congr_fun (bStd.toMatrix_mulVec_repr b v) (e s)
    have hrepr : ⇑(bStd.repr v) = v := by ext i; simp [bStd]
    rw [hrepr] at h1
    simpa [Q, b, bStd] using h1
  have hQAT : (Q * A * T).submatrix e e = LinearMap.toMatrix bSum bSum A.mulVecLin := by
    have hAstd : LinearMap.toMatrix bStd bStd A.mulVecLin = A := by ext i j; simp [bStd]
    have hbase : Q * A * T = LinearMap.toMatrix b b A.mulVecLin := by
      calc
        Q * A * T = b.toMatrix bStd * LinearMap.toMatrix bStd bStd A.mulVecLin *
            bStd.toMatrix b := by rw [hAstd]
        _ = LinearMap.toMatrix b b A.mulVecLin :=
          basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b bStd b bStd A.mulVecLin
    ext s t
    simp [hbase, b, LinearMap.toMatrix_apply]
  let M := LinearMap.toMatrix bSum bSum A.mulVecLin
  let A₁₁ : Matrix (Fin q) (Fin q) ℝ := M.toBlocks₁₁
  let A₁₂ : Matrix (Fin q) (Fin (Fintype.card α - q)) ℝ := M.toBlocks₁₂
  let A₂₂ : Matrix (Fin (Fintype.card α - q)) (Fin (Fintype.card α - q)) ℝ := M.toBlocks₂₂
  let B₁ : Matrix (Fin q) β ℝ := Matrix.of fun i j ↦ (Q * B) (e (Sum.inl i)) j
  have hM21 : M.toBlocks₂₁ = 0 := by
    ext i j
    simp only [M, toBlocks₂₁, of_apply, LinearMap.toMatrix_apply, mulVecLin_apply]
    exact hrepr_inl _ (map_mulVecLin_reachableSubmodule_le A B ⟨_, hmem_inl j, rfl⟩) i
  have hblockA : (T⁻¹ * A * T).submatrix e e = fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
    rw [hTinv, hQAT, ← hM21]
    exact (fromBlocks_toBlocks M).symm
  have hblockB : (T⁻¹ * B).submatrix e id = fromRows B₁ 0 := by
    rw [hTinv]
    ext s j
    cases s with
    | inl i => simp [B₁]
    | inr i =>
      simp only [submatrix_apply, id_eq, fromRows_apply_inr]
      have hcol : (Q * B) (e (Sum.inr i)) j = (Q *ᵥ (B *ᵥ Pi.single j 1)) (e (Sum.inr i)) := by
        rw [mulVec_mulVec]
        simp [mulVec, dotProduct, Pi.single_apply]
      rw [hcol, hQ_mulVec]
      exact hrepr_inl _ (mulVec_mem_reachableSubmodule A B (Pi.single j 1)) i
  have hctrl : IsControllable A₁₁ B₁ := by
    rw [isControllable_iff_forall_exists_control_zero]
    intro x₁
    let v : α → ℝ := ∑ j : Fin q, x₁ j • bSum (Sum.inl j)
    have hvR : v ∈ R :=
      Submodule.sum_mem R fun j _ ↦ Submodule.smul_mem R _ (hmem_inl j)
    obtain ⟨N, u, hu⟩ := (mem_reachableSubmodule_iff_exists_control (A := A) (B := B)).mp hvR
    refine ⟨N, u, ?_⟩
    have htraj : ∀ k : ℕ,
        (fun i : Fin q ↦ bSum.repr (controlTrajectory A B 0 u k) (Sum.inl i)) =
          controlTrajectory A₁₁ B₁ 0 u k ∧
        (∀ i : Fin (Fintype.card α - q),
          bSum.repr (controlTrajectory A B 0 u k) (Sum.inr i) = 0) := by
      intro k
      induction k with
      | zero =>
        exact ⟨by ext i; simp [controlTrajectory_zero],
          fun i ↦ by simp [controlTrajectory_zero]⟩
      | succ k ih =>
        rw [controlTrajectory_succ, controlTrajectory_succ]
        have hstep_mem : controlTrajectory A B 0 u (k + 1) ∈ R :=
          (mem_reachableSubmodule_iff_exists_control (A := A) (B := B)).mpr ⟨k + 1, u, rfl⟩
        refine ⟨?_, fun i ↦ hrepr_inl _ hstep_mem i⟩
        ext i
        rw [map_add]
        have hA_part :
            bSum.repr (A *ᵥ controlTrajectory A B 0 u k) (Sum.inl i) =
              (A₁₁ *ᵥ controlTrajectory A₁₁ B₁ 0 u k) i := by
          have h1 :
              bSum.repr (A *ᵥ controlTrajectory A B 0 u k) (Sum.inl i) =
                (M *ᵥ bSum.repr (controlTrajectory A B 0 u k)) (Sum.inl i) := by
            simpa [M] using (congr_fun
              (LinearMap.toMatrix_mulVec_repr bSum bSum A.mulVecLin
                (controlTrajectory A B 0 u k)) (Sum.inl i)).symm
          rw [h1]
          simp only [mulVec, dotProduct, Fintype.sum_sum_type]
          have h2 :
              ∑ j : Fin (Fintype.card α - q),
                M (Sum.inl i) (Sum.inr j) *
                  bSum.repr (controlTrajectory A B 0 u k) (Sum.inr j) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [ih.2 j, mul_zero]
          rw [h2, add_zero, ← ih.1]
          rfl
        have hB_part : bSum.repr (B *ᵥ u k) (Sum.inl i) = (B₁ *ᵥ u k) i := by
          rw [← hQ_mulVec, mulVec_mulVec]
          rfl
        simp only [Finsupp.coe_add, Pi.add_apply]
        rw [hA_part, hB_part]
    have hN := (htraj N).1
    rw [hu] at hN
    rw [← hN]
    ext i
    simp [v, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  exact ⟨e, T, A₁₁, A₁₂, A₂₂, B₁, hTdet, hblockA, hblockB, hctrl⟩

/-- When `(A, B)` is not controllable, the dimension of its reachable subspace is strictly less
than `Fintype.card α`. -/
theorem finrank_reachableSubmodule_lt_of_not_isControllable {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] {A : Matrix α α ℝ} {B : Matrix α β ℝ}
    (hnot : ¬ IsControllable A B) :
    Module.finrank ℝ (reachableSubmodule A B) < Fintype.card α := by
  rw [isControllable_iff] at hnot
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnot)
  simpa [Module.finrank_fintype_fun_eq_card] using hlt

/-! ### 3. Controllable eigenvalues and the Popov--Belevitch--Hautus test -/

/-- An eigenvalue `lam ∈ complexSpectrum A` is a controllable eigenvalue of `(A, B)` if
`lam ∉ complexSpectrum A₂₂` in every Kalman controllable canonical decomposition of `(A, B)`. -/
def IsControllableEigenvalue {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (lam : ℂ) : Prop :=
  lam ∈ complexSpectrum A ∧
    ∀ (q : ℕ) (e : Fin q ⊕ Fin (Fintype.card α - q) ≃ α) (T : Matrix α α ℝ)
      (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin (Fintype.card α - q)) ℝ)
      (A₂₂ : Matrix (Fin (Fintype.card α - q)) (Fin (Fintype.card α - q)) ℝ)
      (B₁ : Matrix (Fin q) β ℝ),
      HasKalmanControllableDecomp A B q e T A₁₁ A₁₂ A₂₂ B₁ →
        lam ∉ complexSpectrum A₂₂

/-- Defining proposition for `Matrix.IsControllableEigenvalue`. -/
theorem isControllableEigenvalue_def {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (lam : ℂ) :
    IsControllableEigenvalue A B lam =
      (lam ∈ complexSpectrum A ∧
        ∀ (q : ℕ) (e : Fin q ⊕ Fin (Fintype.card α - q) ≃ α) (T : Matrix α α ℝ)
          (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin (Fintype.card α - q)) ℝ)
          (A₂₂ : Matrix (Fin (Fintype.card α - q)) (Fin (Fintype.card α - q)) ℝ)
          (B₁ : Matrix (Fin q) β ℝ),
          HasKalmanControllableDecomp A B q e T A₁₁ A₁₂ A₂₂ B₁ →
            lam ∉ complexSpectrum A₂₂) := by rfl

private lemma not_mem_complexSpectrum_A22_iff_pbh {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] {A : Matrix α α ℝ} {B : Matrix α β ℝ} {q : ℕ}
    {e : Fin q ⊕ Fin (Fintype.card α - q) ≃ α} {T : Matrix α α ℝ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin (Fintype.card α - q)) ℝ}
    {A₂₂ : Matrix (Fin (Fintype.card α - q)) (Fin (Fintype.card α - q)) ℝ}
    {B₁ : Matrix (Fin q) β ℝ}
    (hK : HasKalmanControllableDecomp A B q e T A₁₁ A₁₂ A₂₂ B₁) (lam : ℂ) :
    lam ∉ complexSpectrum A₂₂ ↔
      ∀ w : α → ℂ, w ≠ 0 → w ᵥ* A.map (algebraMap ℝ ℂ) = lam • w →
        w ᵥ* B.map (algebraMap ℝ ℂ) ≠ 0 := by
  rcases hK with ⟨hTdet, hblockA, hblockB, hctrl⟩
  let f := algebraMap ℝ ℂ
  have hTC_mul : T.map f * T⁻¹.map f = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv T hTdet, Matrix.map_one f (map_zero f) (map_one f)]
  have hTinvC_mul : T⁻¹.map f * T.map f = 1 := by
    rw [← Matrix.map_mul, nonsing_inv_mul T hTdet, Matrix.map_one f (map_zero f) (map_one f)]
  have hA_sim : (T⁻¹.map f * A.map f * T.map f).submatrix e e =
      fromBlocks (A₁₁.map f) (A₁₂.map f) 0 (A₂₂.map f) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    ext s t
    have hst := congr_arg (fun M ↦ f (M s t)) hblockA
    simp only [submatrix_apply, map_apply] at hst ⊢
    cases s <;> cases t <;> simpa [f] using hst
  have hB_sim : (T⁻¹.map f * B.map f).submatrix e id = fromRows (B₁.map f) 0 := by
    rw [← Matrix.map_mul]
    ext s j
    have hsj := congr_arg (fun M ↦ f (M s j)) hblockB
    simp only [submatrix_apply, map_apply, id_eq] at hsj ⊢
    cases s <;> simpa [f] using hsj
  constructor
  · intro hnot w hw hAw hBw
    let v : Fin q ⊕ Fin (Fintype.card α - q) → ℂ := fun s ↦ (w ᵥ* T.map f) (e s)
    let v₁ : Fin q → ℂ := fun i ↦ v (Sum.inl i)
    let v₂ : Fin (Fintype.card α - q) → ℂ := fun i ↦ v (Sum.inr i)
    have hvB : v₁ ᵥ* B₁.map f = 0 := by
      ext j
      have h1 : (w ᵥ* B.map f) j = 0 := congr_fun hBw j
      have h2 : w ᵥ* B.map f = (w ᵥ* T.map f) ᵥ* (T⁻¹.map f * B.map f) := by
        rw [vecMul_vecMul, ← Matrix.mul_assoc, hTC_mul, Matrix.one_mul]
      rw [h2] at h1
      have hsum : ((w ᵥ* T.map f) ᵥ* (T⁻¹.map f * B.map f)) j =
          ∑ s : Fin q ⊕ Fin (Fintype.card α - q),
            v s * ((T⁻¹.map f * B.map f).submatrix e id s j) := by
        simp only [vecMul, dotProduct, v, submatrix_apply, id_eq]
        exact (Equiv.sum_comp e fun a ↦ (w ᵥ* T.map f) a * (T⁻¹.map f * B.map f) a j).symm
      rw [hsum, hB_sim] at h1
      change (v₁ ᵥ* B₁.map f) j = 0
      simpa [vecMul, dotProduct, v₁, v, Fintype.sum_sum_type] using h1
    have hvA : ∀ t : Fin q ⊕ Fin (Fintype.card α - q),
        ∑ s : Fin q ⊕ Fin (Fintype.card α - q),
          v s * ((T⁻¹.map f * A.map f * T.map f).submatrix e e s t) = lam * v t := by
      intro t
      have h1 : (w ᵥ* A.map f) ᵥ* T.map f = lam • (w ᵥ* T.map f) := by
        rw [hAw, smul_vecMul]
      have h2 : (w ᵥ* A.map f) ᵥ* T.map f =
          (w ᵥ* T.map f) ᵥ* (T⁻¹.map f * A.map f * T.map f) := by
        rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hTC_mul, Matrix.one_mul]
      rw [h2] at h1
      have hsum :
          ∑ s : Fin q ⊕ Fin (Fintype.card α - q),
            v s * ((T⁻¹.map f * A.map f * T.map f).submatrix e e s t) =
          ((w ᵥ* T.map f) ᵥ* (T⁻¹.map f * A.map f * T.map f)) (e t) := by
        simpa [vecMul, dotProduct, v, submatrix_apply] using
          Equiv.sum_comp e fun a ↦ (w ᵥ* T.map f) a * (T⁻¹.map f * A.map f * T.map f) a (e t)
      rw [hsum, congr_fun h1 (e t)]
      rfl
    have hv1A : v₁ ᵥ* A₁₁.map f = lam • v₁ := by
      ext j
      have hj := hvA (Sum.inl j)
      rw [hA_sim] at hj
      change (v₁ ᵥ* A₁₁.map f) j = (lam • v₁) j
      simpa [vecMul, dotProduct, v₁, v, Fintype.sum_sum_type] using hj
    have hv1_zero : v₁ = 0 := by
      have hpow : ∀ k : ℕ, v₁ ᵥ* ((A₁₁ ^ k * B₁).map f) = 0 := fun k ↦ by
        induction k with
        | zero => simpa using hvB
        | succ k ih =>
          rw [pow_succ', Matrix.mul_assoc, Matrix.map_mul, ← Matrix.vecMul_vecMul, hv1A,
            Matrix.smul_vecMul, ih, smul_zero]
      let S : Submodule ℝ (Fin q → ℝ) :=
        { carrier := {y | v₁ ⬝ᵥ (f ∘ y) = 0}
          zero_mem' := by simp [dotProduct]
          add_mem' := fun {y₁ y₂} ha hb ↦ by
            have hadd : (f ∘ (y₁ + y₂)) = (f ∘ y₁) + (f ∘ y₂) := funext fun i ↦ map_add f _ _
            change v₁ ⬝ᵥ (f ∘ (y₁ + y₂)) = 0
            rw [hadd, dotProduct_add, ha, hb, add_zero]
          smul_mem' := fun c {y} ha ↦ by
            have hsmul : (f ∘ (c • y)) = f c • (f ∘ y) := funext fun i ↦ map_mul f c (y i)
            change v₁ ⬝ᵥ (f ∘ (c • y)) = 0
            rw [hsmul, dotProduct_smul, ha, smul_zero] }
      have hle : reachableSubmodule A₁₁ B₁ ≤ S := by
        rw [reachableSubmodule_def]
        refine iSup_le fun k ↦ ?_
        rintro _ ⟨u, rfl⟩
        have hcomp : f ∘ ((A₁₁ ^ k * B₁) *ᵥ u) = (A₁₁ ^ k * B₁).map f *ᵥ (f ∘ u) := by
          ext i; simp [mulVec, dotProduct, map_sum, map_mul]
        change v₁ ⬝ᵥ (f ∘ ((A₁₁ ^ k * B₁) *ᵥ u)) = 0
        rw [hcomp, Matrix.dotProduct_mulVec, hpow k, zero_dotProduct]
      ext i
      have hi : v₁ ⬝ᵥ (f ∘ (Pi.single i (1 : ℝ))) = 0 :=
        hle (by rw [isControllable_iff.mp hctrl]; trivial)
      simpa [Function.comp_def, dotProduct, Pi.single_apply] using hi
    have hv2A : v₂ ᵥ* A₂₂.map f = lam • v₂ := by
      ext j
      have hj := hvA (Sum.inr j)
      rw [hA_sim] at hj
      simp only [Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂] at hj
      have h0 : ∑ i : Fin q, v (Sum.inl i) * A₁₂.map f i j = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : v (Sum.inl i) = 0 := congr_fun hv1_zero i
        rw [hi, zero_mul]
      rw [h0, zero_add] at hj
      exact hj
    have hv2_zero : v₂ = 0 := by
      by_contra hv2ne
      exact hnot (mem_complexSpectrum_iff.mpr ⟨v₂, hv2ne, hv2A⟩)
    have hv_zero : w ᵥ* T.map f = 0 := by
      ext a
      have ha : (w ᵥ* T.map f) (e (e.symm a)) = v (e.symm a) := rfl
      rw [Equiv.apply_symm_apply] at ha
      rw [ha]
      cases hs : e.symm a with
      | inl i => exact congr_fun hv1_zero i
      | inr i => exact congr_fun hv2_zero i
    have hw_zero : w = 0 := by
      calc
        w = w ᵥ* (1 : Matrix α α ℂ) := (vecMul_one w).symm
        _ = (w ᵥ* T.map f) ᵥ* T⁻¹.map f := by rw [vecMul_vecMul, hTC_mul]
        _ = 0 := by rw [hv_zero, zero_vecMul]
    exact hw hw_zero
  · intro hpbh hspec
    obtain ⟨v₂, hv2ne, hv2A⟩ := mem_complexSpectrum_iff.mp hspec
    let v : Fin q ⊕ Fin (Fintype.card α - q) → ℂ := Sum.elim 0 v₂
    let w : α → ℂ := (v ∘ e.symm) ᵥ* T⁻¹.map f
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hv0 : v ∘ e.symm = 0 := by
        calc
          v ∘ e.symm = (v ∘ e.symm) ᵥ* (1 : Matrix α α ℂ) := (vecMul_one _).symm
          _ = w ᵥ* T.map f := by rw [vecMul_vecMul, hTinvC_mul]
          _ = 0 := by rw [hw0, zero_vecMul]
      apply hv2ne
      ext i
      simpa [v] using congr_fun hv0 (e (Sum.inr i))
    have hwA : w ᵥ* A.map f = lam • w := by
      have hkey : (v ∘ e.symm) ᵥ* (T⁻¹.map f * A.map f * T.map f) = lam • (v ∘ e.symm) := by
        ext a
        rw [← Equiv.apply_symm_apply e a]
        simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        rw [← Equiv.sum_comp e]
        have hsub :
            ∑ s : Fin q ⊕ Fin (Fintype.card α - q),
              v (e.symm (e s)) * (T⁻¹.map f * A.map f * T.map f) (e s) (e (e.symm a)) =
            ∑ s : Fin q ⊕ Fin (Fintype.card α - q),
              v s * fromBlocks (A₁₁.map f) (A₁₂.map f) 0 (A₂₂.map f) s (e.symm a) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Equiv.symm_apply_apply]
          simpa [submatrix_apply] using
            congr_arg (v s * ·) (congr_arg (fun M ↦ M s (e.symm a)) hA_sim)
        rw [hsub]
        cases hs : e.symm a with
        | inl j => simp [v, Fintype.sum_sum_type]
        | inr j => simpa [f, v, Fintype.sum_sum_type, vecMul, dotProduct] using congr_fun hv2A j
      calc
        w ᵥ* A.map f = (w ᵥ* A.map f) ᵥ* (1 : Matrix α α ℂ) := (vecMul_one _).symm
        _ = (w ᵥ* A.map f) ᵥ* (T.map f * T⁻¹.map f) := by rw [hTC_mul]
        _ = ((v ∘ e.symm) ᵥ* (T⁻¹.map f * A.map f * T.map f)) ᵥ* T⁻¹.map f := by
          simp only [w, vecMul_vecMul, Matrix.mul_assoc]
        _ = lam • w := by rw [hkey, smul_vecMul]
    have hwB : w ᵥ* B.map f = 0 := by
      ext j
      change (((v ∘ e.symm) ᵥ* T⁻¹.map f) ᵥ* B.map f) j = 0
      rw [vecMul_vecMul]
      simp only [vecMul, dotProduct]
      rw [← Equiv.sum_comp e]
      have hsub :
          ∑ s : Fin q ⊕ Fin (Fintype.card α - q),
            (v ∘ e.symm) (e s) * (T⁻¹.map f * B.map f) (e s) j =
          ∑ s : Fin q ⊕ Fin (Fintype.card α - q),
            v s * fromRows (B₁.map f) 0 s j := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Function.comp_apply, Equiv.symm_apply_apply]
        simpa [submatrix_apply] using congr_arg (v s * ·) (congr_arg (fun M ↦ M s j) hB_sim)
      rw [hsub]
      simp [v, Fintype.sum_sum_type]
    exact hpbh w hw_ne hwA hwB

/-- **Popov--Belevitch--Hautus (PBH) eigenvalue test**: for `lam ∈ complexSpectrum A`, `lam` is a
controllable eigenvalue of `(A, B)` if and only if every nonzero complex left eigenvector `w` of `A`
for `lam` satisfies `w ᵥ* B.map (algebraMap ℝ ℂ) ≠ 0`. -/
theorem isControllableEigenvalue_iff_pbh {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {lam : ℂ} (hlam : lam ∈ complexSpectrum A) :
    IsControllableEigenvalue A B lam ↔
      ∀ w : α → ℂ, w ≠ 0 → w ᵥ* A.map (algebraMap ℝ ℂ) = lam • w →
        w ᵥ* B.map (algebraMap ℝ ℂ) ≠ 0 := by
  constructor
  · intro hctrl
    obtain ⟨e, T, A₁₁, A₁₂, A₂₂, B₁, hK⟩ := exists_kalman_controllable_decomposition A B
    exact (not_mem_complexSpectrum_A22_iff_pbh hK lam).mp (hctrl.2 _ e T A₁₁ A₁₂ A₂₂ B₁ hK)
  · intro hpbh
    refine ⟨hlam, fun q e T A₁₁ A₁₂ A₂₂ B₁ hK ↦ ?_⟩
    exact (not_mem_complexSpectrum_A22_iff_pbh hK lam).mpr hpbh

/-! ### 4. Concrete `2 × 2` witnesses -/

/-- Non-degenerate `2 × 2` real witness admitting a controllable eigenvalue. -/
theorem exists_controllableEigenvalue_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) (lam : ℂ),
      A ≠ 0 ∧ B ≠ 0 ∧ IsControllableEigenvalue A B lam := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 1
  have hB_ne : B ≠ 0 := fun h ↦ by simpa [B] using congrFun (congrFun h 1) 0
  let w₀ : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ by simpa [w₀] using congrFun h 1
  have hw₀_eig : w₀ ᵥ* A.map (algebraMap ℝ ℂ) = (0 : ℂ) • w₀ := by
    ext j
    fin_cases j <;> simp [A, w₀, vecMul, dotProduct]
  have hspec : (0 : ℂ) ∈ complexSpectrum A :=
    mem_complexSpectrum_iff.mpr ⟨w₀, hw₀_ne, hw₀_eig⟩
  have hctrl : IsControllableEigenvalue A B 0 := by
    rw [isControllableEigenvalue_iff_pbh hspec]
    intro w hw hwA hwB
    have hw0 : w 0 = 0 := by
      simpa [A, vecMul, dotProduct, Fin.sum_univ_two] using congrFun hwA 1
    have hw1 : w 1 = 0 := by
      simpa [B, vecMul, dotProduct, Fin.sum_univ_two] using congrFun hwB 0
    apply hw
    ext i
    fin_cases i
    · exact hw0
    · exact hw1
  exact ⟨A, B, 0, hA_ne, hB_ne, hctrl⟩

/-- Non-degenerate `2 × 2` real witness admitting an eigenvalue that fails controllability. -/
theorem exists_uncontrollableEigenvalue_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) (lam : ℂ),
      A ≠ 0 ∧ B ≠ 0 ∧ lam ∈ complexSpectrum A ∧ ¬ IsControllableEigenvalue A B lam := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (i : ℝ) + 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
  have hB_ne : B ≠ 0 := fun h ↦ by simpa [B] using congrFun (congrFun h 0) 0
  let w : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  have hw_ne : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h 1
  have hwA : w ᵥ* A.map (algebraMap ℝ ℂ) = (2 : ℂ) • w := by
    ext j
    fin_cases j
    · simp [A, w, vecMul, dotProduct]
    · simp [A, w, vecMul, dotProduct]
      norm_num
  have hspec : (2 : ℂ) ∈ complexSpectrum A :=
    mem_complexSpectrum_iff.mpr ⟨w, hw_ne, hwA⟩
  have hwB : w ᵥ* B.map (algebraMap ℝ ℂ) = 0 := by
    ext j
    fin_cases j
    simp [B, w, vecMul, dotProduct]
  have hnctrl : ¬ IsControllableEigenvalue A B 2 := by
    rw [isControllableEigenvalue_iff_pbh hspec]
    push Not
    exact ⟨w, hw_ne, hwA, hwB⟩
  exact ⟨A, B, 2, hA_ne, hB_ne, hspec, hnctrl⟩

end Matrix
