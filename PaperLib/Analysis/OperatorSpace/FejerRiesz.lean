module

public import PaperLib.Analysis.OperatorSpace.AndoNumericalRadius
public import PaperLib.Analysis.OperatorSpace.MatrixRange.Convexity
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import PaperLib.Analysis.CStarAlgebra.Quasicentral
import PaperLib.Analysis.OperatorSpace.MatrixRange.Basic
import PaperLib.Analysis.OperatorSpace.NumericalRadius
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Fejér–Riesz Operator Systems, Block-Toeplitz Matrices, and Lifting

This module develops the degree-$d$ Fejér–Riesz operator system
$C(S^1)_{(d)} = \mathrm{span}\{1, z, \bar{z}, \dots, z^d, \bar{z}^d\} \subseteq C(S^1, \mathbb{C})$,
the power-stretched circle $\mathbb{S}_d^1 \subseteq \mathbb{C}^d$, and the block-Toeplitz
matrix-range characterization and lifting property under standard Lean axioms:

1. **Fejér–Riesz definitions and block-Toeplitz matrices**: `CStarAlgebra.circlePowerTuple`,
   `CStarAlgebra.fejerRieszOpSys`, `CStarAlgebra.powerStretchedCircle`, and
   `CStarAlgebra.blockToeplitzMatrix`.
2. **Block-Toeplitz characterization of `matrixRange (circlePowerTuple d)`**:
   `CStarAlgebra.mem_matrixRange_circlePowerTuple_iff_nonneg_blockToeplitz` (via finite-dimensional
   unitary dilation and unitary diagonalization) and
   `CStarAlgebra.matrixRange_circlePowerTuple_eq_minMatrixConvex`.
3. **Lifting property of $C(S^1)_{(d)}$**: `CStarAlgebra.hasLiftingProperty_fejerRieszOpSys` for
   all `d : ℕ` and all target $C^*$-algebra universes, proved via quasicentral approximate units,
   block-Toeplitz positivity, the Davidson–Dor-On–Shalit–Solel theorem, and Arveson's Theorem 6.

## Main declarations

- `CStarAlgebra.circlePowerTuple`, `CStarAlgebra.circlePowerTuple_def`,
  `CStarAlgebra.circlePowerTuple_apply`.
- `CStarAlgebra.fejerRieszOpSys`, `CStarAlgebra.fejerRieszOpSys_def`.
- `CStarAlgebra.powerStretchedCircle`, `CStarAlgebra.powerStretchedCircle_def`,
  `CStarAlgebra.mem_powerStretchedCircle_iff`.
- `CStarAlgebra.blockToeplitzMatrix`, `CStarAlgebra.blockToeplitzMatrix_def`,
  `CStarAlgebra.blockToeplitzMatrix_apply_diag`, `CStarAlgebra.blockToeplitzMatrix_apply_gt`,
  `CStarAlgebra.blockToeplitzMatrix_apply_lt`.
- `CStarAlgebra.mem_matrixRange_circlePowerTuple_iff_nonneg_blockToeplitz`,
  `CStarAlgebra.matrixRange_circlePowerTuple_eq_minMatrixConvex`,
  `CStarAlgebra.hasLiftingProperty_fejerRieszOpSys`.

## Source correspondence

- Carathéodory–Toeplitz / Fejér–Riesz positive block-Toeplitz characterization and unitary
  dilation; D. Farenick (2025) on matrix ranges of $(b, b^2, \dots, b^d)$ and power-stretched
  circles; A. Kavruk (2014) lifting property of $C(S^1)_{(d)}$.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix

namespace CStarAlgebra

/-! ### Section 1: Fejér–Riesz Operator Systems and Block-Toeplitz Matrices -/

section Defs

/-- The `d`-tuple of positive powers `(z ↦ z, z ↦ z^2, ..., z ↦ z^d)` in `C(Circle, ℂ)`. -/
def circlePowerTuple (d : ℕ) : Fin d → C(Circle, ℂ) :=
  fun i ↦ circleId ^ (i.val + 1)

/-- Definitional unfolding of `CStarAlgebra.circlePowerTuple`. -/
theorem circlePowerTuple_def (d : ℕ) (i : Fin d) :
    circlePowerTuple d i = circleId ^ (i.val + 1) := rfl

/-- Pointwise evaluation of `CStarAlgebra.circlePowerTuple`. -/
@[simp, grind =] theorem circlePowerTuple_apply (d : ℕ) (i : Fin d) (ζ : Circle) :
    circlePowerTuple d i ζ = (ζ : ℂ) ^ (i.val + 1) := by
  simp [circlePowerTuple]

/-- The degree-`d` Fejér–Riesz operator system
$C(S^1)_{(d)} = \mathrm{span}\{1, z, \bar{z}, \dots, z^d, \bar{z}^d\}$ inside `C(Circle, ℂ)`. -/
def fejerRieszOpSys (d : ℕ) : Submodule ℂ C(Circle, ℂ) :=
  Submodule.opSysOfTuple (circlePowerTuple d)

/-- Definitional unfolding of `CStarAlgebra.fejerRieszOpSys`. -/
theorem fejerRieszOpSys_def (d : ℕ) :
    fejerRieszOpSys d = Submodule.opSysOfTuple (circlePowerTuple d) := rfl

/-- The power-stretched circle $\mathbb{S}_d^1 = \{(\zeta, \zeta^2, \dots, \zeta^d) : \zeta \in
S^1\} \subseteq \mathbb{C}^d$. -/
def powerStretchedCircle (d : ℕ) : Set (Fin d → ℂ) :=
  Set.range fun ζ : Circle ↦ fun i : Fin d ↦ (ζ : ℂ) ^ (i.val + 1)

/-- Definitional unfolding of `CStarAlgebra.powerStretchedCircle`. -/
theorem powerStretchedCircle_def (d : ℕ) :
    powerStretchedCircle d =
      Set.range fun ζ : Circle ↦ fun i : Fin d ↦ (ζ : ℂ) ^ (i.val + 1) := rfl

/-- Membership characterization for `CStarAlgebra.powerStretchedCircle`. -/
@[simp, grind =] theorem mem_powerStretchedCircle_iff (d : ℕ) (w : Fin d → ℂ) :
    w ∈ powerStretchedCircle d ↔ ∃ ζ : Circle, ∀ i : Fin d, (ζ : ℂ) ^ (i.val + 1) = w i := by
  simp [powerStretchedCircle, funext_iff]

/-- The `(d + 1) × (d + 1)` Hermitian block-Toeplitz matrix associated to a `d`-tuple
`x : Fin d → B` in any `⋆`-monoid `B`: diagonal entries equal `1`, subdiagonal `(i, j)` entries
(`j < i`) equal `x (i - j - 1)`, and superdiagonal `(i, j)` entries (`i < j`) equal
`star (x (j - i - 1))`. -/
def blockToeplitzMatrix {d : ℕ} {B : Type*} [One B] [Star B] (x : Fin d → B) :
    CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if h1 : j.val < i.val then
      x ⟨i.val - j.val - 1, by omega⟩
    else if h2 : i.val < j.val then
      star (x ⟨j.val - i.val - 1, by omega⟩)
    else
      1

/-- Definitional unfolding of `CStarAlgebra.blockToeplitzMatrix`. -/
theorem blockToeplitzMatrix_def {d : ℕ} {B : Type*} [One B] [Star B] (x : Fin d → B) :
    blockToeplitzMatrix x =
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        if h1 : j.val < i.val then
          x ⟨i.val - j.val - 1, by omega⟩
        else if h2 : i.val < j.val then
          star (x ⟨j.val - i.val - 1, by omega⟩)
        else
          1) := rfl

/-- Diagonal entries of `CStarAlgebra.blockToeplitzMatrix` equal `1`. -/
@[simp, grind =] theorem blockToeplitzMatrix_apply_diag {d : ℕ} {B : Type*} [One B] [Star B]
    (x : Fin d → B) (i : Fin (d + 1)) : blockToeplitzMatrix x i i = 1 := by
  simp [blockToeplitzMatrix]

/-- Strictly lower-triangular entries of `CStarAlgebra.blockToeplitzMatrix`. -/
@[simp, grind =] theorem blockToeplitzMatrix_apply_gt {d : ℕ} {B : Type*} [One B] [Star B]
    (x : Fin d → B) {i j : Fin (d + 1)} (h : j.val < i.val) :
    blockToeplitzMatrix x i j = x ⟨i.val - j.val - 1, by omega⟩ := by
  have h' : j < i := h
  simp [blockToeplitzMatrix, h']

/-- Strictly upper-triangular entries of `CStarAlgebra.blockToeplitzMatrix`. -/
@[simp, grind =] theorem blockToeplitzMatrix_apply_lt {d : ℕ} {B : Type*} [One B] [Star B]
    (x : Fin d → B) {i j : Fin (d + 1)} (h : i.val < j.val) :
    blockToeplitzMatrix x i j = star (x ⟨j.val - i.val - 1, by omega⟩) := by
  have h' : i < j := h
  have hnot : ¬ j < i := not_lt.mpr h'.le
  simp [blockToeplitzMatrix, hnot, h']

/-- Toeplitz shift invariance of `CStarAlgebra.blockToeplitzMatrix`. -/
theorem blockToeplitzMatrix_succ_succ {d : ℕ} {B : Type*} [One B] [Star B] (x : Fin d → B)
    (i j : Fin d) :
    blockToeplitzMatrix x i.succ j.succ = blockToeplitzMatrix x i.castSucc j.castSucc := by
  rcases lt_trichotomy j.val i.val with h | h | h
  · have h1 : j.succ.val < i.succ.val := by simp [h]
    have h2 : j.castSucc.val < i.castSucc.val := by simp [h]
    rw [blockToeplitzMatrix_apply_gt x h1, blockToeplitzMatrix_apply_gt x h2]
    congr 1; apply Fin.ext; simp
  · have hij : i = j := Fin.ext h.symm
    subst hij; simp
  · have h1 : i.succ.val < j.succ.val := by simp [h]
    have h2 : i.castSucc.val < j.castSucc.val := by simp [h]
    rw [blockToeplitzMatrix_apply_lt x h1, blockToeplitzMatrix_apply_lt x h2]
    congr 2; apply Fin.ext; simp

/-- Every `blockToeplitzMatrix x` is self-adjoint when `star 1 = 1` and `star` is involutive. -/
theorem isSelfAdjoint_blockToeplitzMatrix {d : ℕ} {B : Type*} [CStarAlgebra B] (x : Fin d → B) :
    IsSelfAdjoint (blockToeplitzMatrix x) := by
  rw [isSelfAdjoint_iff]
  ext i j
  rw [CStarMatrix.star_apply]
  rcases lt_trichotomy j.val i.val with h | h | h
  · rw [blockToeplitzMatrix_apply_lt x h, blockToeplitzMatrix_apply_gt x h, star_star]
  · have hij : i = j := Fin.ext h.symm
    subst hij; simp
  · rw [blockToeplitzMatrix_apply_gt x h, blockToeplitzMatrix_apply_lt x h]

end Defs

/-! ### Section 2: Unitary Diagonalization and Block-Toeplitz Matrix Range -/

section BlockToeplitzCharacterization

private lemma circle_pow_mul_star_pow (ζ : Circle) (m n : ℕ) :
    (ζ : ℂ) ^ m * star ((ζ : ℂ) ^ n) =
      if n < m then (ζ : ℂ) ^ (m - n)
      else if m < n then star ((ζ : ℂ) ^ (n - m))
      else 1 := by
  have hz : (ζ : ℂ) * star (ζ : ℂ) = 1 := by
    rw [mul_comm, RCLike.star_def, RCLike.conj_mul, Circle.norm_coe]; simp
  have hpow (k : ℕ) : (ζ : ℂ) ^ k * star ((ζ : ℂ) ^ k) = 1 := by
    rw [star_pow, ← mul_pow, hz, one_pow]
  split_ifs with h1 h2
  · have hm : m = (m - n) + n := by omega
    conv_lhs => rw [hm, pow_add, mul_assoc, hpow n, mul_one]
  · have hn : n = m + (n - m) := by omega
    conv_lhs => rw [hn, pow_add, star_mul, mul_comm (star ((ζ : ℂ) ^ (n - m))), ← mul_assoc,
      hpow m, one_mul]
  · have hmn : m = n := by omega
    subst hmn; exact hpow m

/-- The canonical block-Toeplitz matrix `blockToeplitzMatrix (circlePowerTuple d)` in
`CStarMatrix (Fin (d + 1)) (Fin (d + 1)) C(Circle, ℂ)` is positive. -/
theorem blockToeplitzMatrix_circlePowerTuple_nonneg (d : ℕ) :
    0 ≤ blockToeplitzMatrix (circlePowerTuple d) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  have hrank (i j : Fin (d + 1)) :
      blockToeplitzMatrix (circlePowerTuple d) i j =
        circleId ^ i.val * star (circleId ^ j.val) := by
    ext ζ
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.pow_apply,
      circleId_apply]
    rw [circle_pow_mul_star_pow ζ i.val j.val]
    rcases lt_trichotomy j.val i.val with h | h | h
    · have hsub : i.val - j.val - 1 + 1 = i.val - j.val := by omega
      simp [h, hsub]
    · have hij : i = j := Fin.ext h.symm
      subst hij; simp
    · have hnot : ¬ j.val < i.val := not_lt.mpr h.le
      have hsub : j.val - i.val - 1 + 1 = j.val - i.val := by omega
      simp [h, hnot, hsub]
  have hsum : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        star (v i) * blockToeplitzMatrix (circlePowerTuple d) i j * v j) =
      star (∑ j : Fin (d + 1), star (circleId ^ j.val) * v j) *
        (∑ j : Fin (d + 1), star (circleId ^ j.val) * v j) := by
    simp_rw [hrank]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, star_star]
    ring
  rw [hsum]
  exact star_mul_self_nonneg _

/-- Any UCP map `φ : fejerRieszOpSys d →ₗ[ℂ] B` maps `circlePowerTuple d` to a tuple with positive
`blockToeplitzMatrix`. -/
theorem blockToeplitzMatrix_nonneg_of_isUCPOn {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {d : ℕ} {φ : fejerRieszOpSys d →ₗ[ℂ] B}
    (hφ : (fejerRieszOpSys d).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple _) φ) :
    0 ≤ blockToeplitzMatrix (fun i : Fin d ↦
      φ ⟨circlePowerTuple d i, Submodule.apply_mem_opSysOfTuple _ i⟩) := by
  let M : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) (fejerRieszOpSys d) :=
    CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
      if h1 : j.val < i.val then
        ⟨circlePowerTuple d ⟨i.val - j.val - 1, by omega⟩, Submodule.apply_mem_opSysOfTuple _ _⟩
      else if h2 : i.val < j.val then
        ⟨star (circlePowerTuple d ⟨j.val - i.val - 1, by omega⟩),
          Submodule.star_apply_mem_opSysOfTuple _ _⟩
      else
        ⟨1, Submodule.one_mem_opSysOfTuple _⟩
  have hMsub : M.map (fejerRieszOpSys d).subtype = blockToeplitzMatrix (circlePowerTuple d) := by
    ext i j
    dsimp only [M, blockToeplitzMatrix, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply]
    split_ifs <;> rfl
  have hMφ : M.map φ = blockToeplitzMatrix (fun i : Fin d ↦
      φ ⟨circlePowerTuple d i, Submodule.apply_mem_opSysOfTuple _ i⟩) := by
    ext i j
    dsimp only [M, blockToeplitzMatrix, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · exact hφ.map_star (Submodule.apply_mem_opSysOfTuple _ _)
    · exact hφ.map_one
  exact hMφ ▸ hφ.2 (d + 1) M (hMsub.symm ▸ blockToeplitzMatrix_circlePowerTuple_nonneg d)

private lemma exists_orthonormalBasis_eigenvectors_of_unitary :
    ∀ (m : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (_hm : Module.finrank ℂ H = m) (W : H ≃ₗᵢ[ℂ] H),
      ∃ (b : OrthonormalBasis (Fin m) ℂ H) (ζ : Fin m → Circle),
        ∀ r : Fin m, W (b r) = (ζ r : ℂ) • b r
  | 0, H, _, _, _, hm, _ => by
      have : Subsingleton H := Module.finrank_zero_iff.mp hm
      let b : OrthonormalBasis (Fin 0) ℂ H :=
        OrthonormalBasis.mk (v := Fin.elim0)
          (by rw [orthonormal_iff_ite]; intro i; exact i.elim0)
          (le_of_eq (Submodule.eq_top_iff'.mpr fun x ↦ by
            rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _).symm)
      exact ⟨b, Fin.elim0, fun r ↦ r.elim0⟩
  | m + 1, H, _, _, _, hm, W => by
      have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
      have : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [hm]; exact Nat.succ_pos m)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue W.toLinearMap
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hμ.exists_hasEigenvector
      have hv₀_eq : W v₀ = μ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
      have hv₀_norm : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
      let e₀ : H := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
      have he₀_norm : ‖e₀‖ = 1 := by
        simp [e₀, norm_smul, inv_mul_cancel₀ hv₀_norm]
      have hWe₀ : W e₀ = μ • e₀ := by
        dsimp only [e₀]; rw [map_smul, hv₀_eq, smul_comm]
      have hμ_norm : ‖μ‖ = 1 := by
        have h1 : ‖W e₀‖ = ‖e₀‖ := W.norm_map e₀
        rw [hWe₀, norm_smul, he₀_norm, mul_one] at h1
        exact h1
      let ζ₀ : Circle := ⟨μ, mem_sphere_zero_iff_norm.2 hμ_norm⟩
      have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (hμ_norm.symm ▸ one_ne_zero)
      let L₀ : Submodule ℂ H := Submodule.span ℂ {e₀}
      let K : Submodule ℂ H := L₀ᗮ
      have hL₀_dim : Module.finrank ℂ L₀ = 1 :=
        finrank_span_singleton (norm_ne_zero_iff.mp (he₀_norm.symm ▸ one_ne_zero))
      have hK_dim : Module.finrank ℂ K = m := by
        have hadd : Module.finrank ℂ L₀ + Module.finrank ℂ K = Module.finrank ℂ H :=
          Submodule.finrank_add_finrank_orthogonal L₀
        omega
      have hW_K : ∀ x : H, x ∈ K → W x ∈ K := fun x hx ↦ by
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro u hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hinner : ⟪c • e₀, W x⟫_ℂ = ⟪W.symm (c • e₀), x⟫_ℂ := by
          have h := W.inner_map_map (W.symm (c • e₀)) x
          rwa [W.apply_symm_apply] at h
        rw [hinner]
        have hsymm : W.symm e₀ = μ⁻¹ • e₀ := by
          apply W.injective
          rw [W.apply_symm_apply, map_smul, hWe₀, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
        rw [map_smul, hsymm, smul_smul]
        exact hx _ (Submodule.smul_mem L₀ _ (Submodule.subset_span rfl))
      have hWsymm_K : ∀ x : H, x ∈ K → W.symm x ∈ K := fun x hx ↦ by
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro u hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hinner : ⟪c • e₀, W.symm x⟫_ℂ = ⟪W (c • e₀), x⟫_ℂ := by
          have h := (W.inner_map_map (c • e₀) (W.symm x)).symm
          rwa [W.apply_symm_apply] at h
        rw [hinner, map_smul, hWe₀, smul_smul]
        exact hx _ (Submodule.smul_mem L₀ _ (Submodule.subset_span rfl))
      let WK : K ≃ₗᵢ[ℂ] K :=
        { toLinearEquiv :=
            { toFun := fun x ↦ ⟨W x.1, hW_K x.1 x.2⟩
              invFun := fun x ↦ ⟨W.symm x.1, hWsymm_K x.1 x.2⟩
              left_inv := fun x ↦ Subtype.ext (W.symm_apply_apply x.1)
              right_inv := fun x ↦ Subtype.ext (W.apply_symm_apply x.1)
              map_add' := fun x y ↦ Subtype.ext (map_add W x.1 y.1)
              map_smul' := fun c x ↦ Subtype.ext (map_smul W c x.1) }
          norm_map' := fun x ↦ W.norm_map x.1 }
      obtain ⟨bK, ζK, hbK⟩ := exists_orthonormalBasis_eigenvectors_of_unitary m K hK_dim WK
      let v : Fin (m + 1) → H := Fin.cons e₀ (fun r ↦ (bK r : H))
      have hv_ortho : Orthonormal ℂ v := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [v, inner_self_eq_norm_sq_to_K, he₀_norm]
        · simp only [v, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (Submodule.mem_orthogonal _ _).mp (bK j').2 e₀ (Submodule.subset_span rfl)
        · simp only [v, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero i', ↓reduceIte]
          rw [← inner_conj_symm]
          have h0 : ⟪e₀, (bK i' : H)⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal _ _).mp (bK i').2 e₀ (Submodule.subset_span rfl)
          rw [h0, map_zero]
        · simp only [v, Fin.cons_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp bK.orthonormal i' j'
      let b : OrthonormalBasis (Fin (m + 1)) ℂ H :=
        OrthonormalBasis.mk hv_ortho <| le_of_eq <| (Submodule.eq_top_iff'.mpr fun x ↦ by
          have hmem : L₀.starProjection x ∈ L₀ := L₀.starProjection_apply_mem x
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
          have hrem : x - L₀.starProjection x ∈ K := Submodule.sub_starProjection_mem_orthogonal x
          have hsum_rem : (⟨x - L₀.starProjection x, hrem⟩ : K) =
              ∑ r : Fin m, ⟪bK r, ⟨x - L₀.starProjection x, hrem⟩⟫_ℂ • bK r :=
            (bK.sum_repr' _).symm
          have hx_eq : x = c • v 0 +
              ∑ r : Fin m, ⟪bK r, ⟨x - L₀.starProjection x, hrem⟩⟫_ℂ • v r.succ := by
            have hval := congrArg Subtype.val hsum_rem
            simp only [Submodule.coe_sum, SetLike.val_smul] at hval
            calc x = L₀.starProjection x + (x - L₀.starProjection x) := (add_sub_cancel _ _).symm
              _ = c • v 0 + ∑ r : Fin m, ⟪bK r, ⟨x - L₀.starProjection x, hrem⟩⟫_ℂ • v r.succ :=
                congrArg₂ (· + ·) hc.symm hval
          rw [hx_eq]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
          exact Submodule.sum_mem _ fun r _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨r.succ, rfl⟩)).symm
      let ζ : Fin (m + 1) → Circle := Fin.cons ζ₀ ζK
      refine ⟨b, ζ, fun r ↦ ?_⟩
      have hbr : b r = v r := by simp [b]
      rw [hbr]
      refine Fin.cases ?_ (fun r' ↦ ?_) r
      · dsimp only [v, ζ]; rw [Fin.cons_zero, Fin.cons_zero]; exact hWe₀
      · dsimp only [v, ζ]; rw [Fin.cons_succ, Fin.cons_succ]
        exact congrArg Subtype.val (hbK r')

private lemma exists_minMatrixConvex_of_nonneg_blockToeplitz {d n : ℕ}
    {x : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} (hx : 0 ≤ blockToeplitzMatrix x) :
    x ∈ minMatrixConvex (powerStretchedCircle d) n := by
  classical
  let idx := Fin (d + 1) × Fin n
  let H₀ := EuclideanSpace ℂ idx
  let Tflat : CStarMatrix idx idx ℂ :=
    CStarMatrix.blockNonUnitalStarAlgEquiv (blockToeplitzMatrix x)
  have hTflat : 0 ≤ Tflat := (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hx
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hTflat
  let L : H₀ →ₗ[ℂ] H₀ :=
    { toFun := fun v ↦ WithLp.toLp 2 fun p : idx ↦ ∑ q : idx, A p q * v q
      map_add' := fun u v ↦ by
        ext p
        change ∑ q : idx, A p q * (u q + v q) = (∑ q : idx, A p q * u q) + ∑ q : idx, A p q * v q
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext p
        change ∑ q : idx, A p q * (c * v q) = c * ∑ q : idx, A p q * v q
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring }
  have hL_inner (u v : H₀) :
      ⟪L u, L v⟫_ℂ = ∑ p : idx, ∑ q : idx, star (u p) * Tflat p q * v q := by
    rw [PiLp.inner_apply]
    have hterm (p : idx) : ⟪L u p, L v p⟫_ℂ =
        ∑ q : idx, ∑ r : idx, star (u q) * (star (A p q) * A p r) * v r := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, RCLike.inner_apply,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hqr : Tflat q r = ∑ p : idx, star (A p q) * A p r := by
      rw [hA, CStarMatrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [CStarMatrix.star_apply]
    rw [hqr, Finset.mul_sum, Finset.sum_mul]
  let ι (k : Fin (d + 1)) (w : EuclideanSpace ℂ (Fin n)) : H₀ :=
    WithLp.toLp 2 fun p : idx ↦ if p.1 = k then w p.2 else 0
  have hι_inner (r s : Fin (d + 1)) (u w : EuclideanSpace ℂ (Fin n)) :
      ⟪L (ι r u), L (ι s w)⟫_ℂ =
        ∑ a : Fin n, ∑ b : Fin n, star (u a) * blockToeplitzMatrix x r s a b * w b := by
    rw [hL_inner, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [ι, Tflat, CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
      · intro s' _ hs'; exact Finset.sum_eq_zero fun b _ ↦ by simp [ι, hs']
      · intro hs; exact (hs (Finset.mem_univ _)).elim
    · intro r' _ hr'; exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        simp [ι, hr']
    · intro hr; exact (hr (Finset.mem_univ _)).elim
  -- Subspaces `E₀` (blocks `0..d-1`) and `E₁` (blocks `1..d`), and Toeplitz shift `sh : E₀ → E₁`.
  let E₀ : Submodule ℂ H₀ :=
    { carrier := {v : H₀ | ∀ a : Fin n, v (Fin.last d, a) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun hu hv a ↦ by rw [WithLp.ofLp_add, Pi.add_apply, hu a, hv a, add_zero]
      smul_mem' := fun c _ hv a ↦ by rw [WithLp.ofLp_smul, Pi.smul_apply, hv a, smul_zero] }
  let E₁ : Submodule ℂ H₀ :=
    { carrier := {v : H₀ | ∀ a : Fin n, v (0, a) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun hu hv a ↦ by rw [WithLp.ofLp_add, Pi.add_apply, hu a, hv a, add_zero]
      smul_mem' := fun c _ hv a ↦ by rw [WithLp.ofLp_smul, Pi.smul_apply, hv a, smul_zero] }
  let sh : H₀ →ₗ[ℂ] H₀ :=
    { toFun := fun v ↦ WithLp.toLp 2 fun p : idx ↦
        Fin.cases (0 : ℂ) (fun i : Fin d ↦ v (i.castSucc, p.2)) p.1
      map_add' := fun u v ↦ by
        ext ⟨r, a⟩; refine Fin.cases ?_ (fun i ↦ ?_) r
        · change (0 : ℂ) = 0 + 0; ring
        · rfl
      map_smul' := fun c v ↦ by
        ext ⟨r, a⟩; refine Fin.cases ?_ (fun i ↦ ?_) r
        · change (0 : ℂ) = c * 0; ring
        · rfl }
  have hsh_E₁ (v : H₀) : sh v ∈ E₁ := fun a ↦ by simp [sh]
  have hsh_surj : ∀ w ∈ E₁, ∃ v ∈ E₀, sh v = w := fun w hw ↦ by
    let v : H₀ := WithLp.toLp 2 fun p : idx ↦
      if h : p.1.val < d then w (⟨p.1.val + 1, by omega⟩, p.2) else 0
    refine ⟨v, fun a ↦ by simp [v], ?_⟩
    ext ⟨r, a⟩
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · simp [sh, hw a]
    · simp only [sh, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Fin.cases_succ, v,
        Fin.val_castSucc, i.isLt, ↓reduceDIte]
      rfl
  have hsh_inner (u v : H₀) (hu : u ∈ E₀) (hv : v ∈ E₀) :
      ⟪L (sh u), L (sh v)⟫_ℂ = ⟪L u, L v⟫_ℂ := by
    rw [hL_inner, hL_inner, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0L : ∑ a : Fin n, ∑ q : idx, star (sh u (0, a)) * Tflat (0, a) q * sh v q = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [sh]
    have hlastR : ∑ a : Fin n, ∑ q : idx,
        star (u (Fin.last d, a)) * Tflat (Fin.last d, a) q * v q = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hu a]
    rw [h0L, zero_add, hlastR, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0L' : ∑ b : Fin n,
        star (sh u (i.succ, a)) * Tflat (i.succ, a) (0, b) * sh v (0, b) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [sh]
    have hlastR' : ∑ b : Fin n,
        star (u (i.castSucc, a)) * Tflat (i.castSucc, a) (Fin.last d, b) * v (Fin.last d, b) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [hv b]
    rw [h0L', zero_add, hlastR', add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hT : Tflat (i.succ, a) (j.succ, b) = Tflat (i.castSucc, a) (j.castSucc, b) := by
      simp only [Tflat, CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
      rw [blockToeplitzMatrix_succ_succ]
    simp [sh, hT]
  -- Build the partial isometry `S₀ : M₀ ≃ₗᵢ[ℂ] M₁` between `M₀ = L '' E₀` and `M₁ = L '' E₁`.
  let M₀ : Submodule ℂ H₀ := E₀.map L
  let M₁ : Submodule ℂ H₀ := E₁.map L
  have hS₀_wd {u₁ u₂ : H₀} (hu₁ : u₁ ∈ E₀) (hu₂ : u₂ ∈ E₀) (heq : L u₁ = L u₂) :
      L (sh u₁) = L (sh u₂) := by
    have hdiff : L (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
    have hnorm0 : ⟪L (sh (u₁ - u₂)), L (sh (u₁ - u₂))⟫_ℂ = 0 := by
      rw [hsh_inner _ _ (E₀.sub_mem hu₁ hu₂) (E₀.sub_mem hu₁ hu₂), hdiff, inner_zero_left]
    rw [inner_self_eq_zero] at hnorm0
    rw [map_sub, map_sub, sub_eq_zero] at hnorm0
    exact hnorm0
  have hS₀_ex (y : M₀) : ∃ u ∈ E₀, L u = y.1 := y.2
  let S₀fun (y : M₀) : M₁ :=
    let u := Classical.choose (hS₀_ex y)
    ⟨L (sh u), ⟨sh u, hsh_E₁ u, rfl⟩⟩
  have hS₀_apply {u : H₀} (hu : u ∈ E₀) :
      (S₀fun ⟨L u, ⟨u, hu, rfl⟩⟩ : H₀) = L (sh u) := by
    set u' := Classical.choose (hS₀_ex ⟨L u, ⟨u, hu, rfl⟩⟩)
    obtain ⟨hu', hLu'⟩ := Classical.choose_spec (hS₀_ex ⟨L u, ⟨u, hu, rfl⟩⟩)
    exact hS₀_wd hu' hu hLu'
  have hS₀_inner (y₁ y₂ : M₀) :
      ⟪(S₀fun y₁ : H₀), (S₀fun y₂ : H₀)⟫_ℂ = ⟪(y₁ : H₀), (y₂ : H₀)⟫_ℂ := by
    obtain ⟨u₁, hu₁, h1⟩ := hS₀_ex y₁
    obtain ⟨u₂, hu₂, h2⟩ := hS₀_ex y₂
    have hy₁ : y₁ = ⟨L u₁, ⟨u₁, hu₁, rfl⟩⟩ := Subtype.ext h1.symm
    have hy₂ : y₂ = ⟨L u₂, ⟨u₂, hu₂, rfl⟩⟩ := Subtype.ext h2.symm
    rw [hy₁, hy₂, hS₀_apply hu₁, hS₀_apply hu₂, hsh_inner u₁ u₂ hu₁ hu₂]
  have hS₀_surj : Function.Surjective S₀fun := fun ⟨z, w, hw, hzw⟩ ↦ by
    obtain ⟨u, hu, rfl⟩ := hsh_surj w hw
    exact ⟨⟨L u, ⟨u, hu, rfl⟩⟩, Subtype.ext ((hS₀_apply hu).trans hzw)⟩
  let S₀lin : M₀ →ₗ[ℂ] M₁ :=
    { toFun := S₀fun
      map_add' := fun y₁ y₂ ↦ by
        obtain ⟨u₁, hu₁, h1⟩ := hS₀_ex y₁
        obtain ⟨u₂, hu₂, h2⟩ := hS₀_ex y₂
        have hy₁ : y₁ = ⟨L u₁, ⟨u₁, hu₁, rfl⟩⟩ := Subtype.ext h1.symm
        have hy₂ : y₂ = ⟨L u₂, ⟨u₂, hu₂, rfl⟩⟩ := Subtype.ext h2.symm
        have hy₁₂ : y₁ + y₂ = ⟨L (u₁ + u₂), ⟨u₁ + u₂, E₀.add_mem hu₁ hu₂, rfl⟩⟩ := by
          apply Subtype.ext; simp [hy₁, hy₂, map_add]
        apply Subtype.ext
        rw [hy₁₂, Submodule.coe_add, hy₁, hy₂, hS₀_apply (E₀.add_mem hu₁ hu₂), hS₀_apply hu₁,
          hS₀_apply hu₂, map_add, map_add]
      map_smul' := fun c y ↦ by
        obtain ⟨u, hu, h1⟩ := hS₀_ex y
        have hy : y = ⟨L u, ⟨u, hu, rfl⟩⟩ := Subtype.ext h1.symm
        have hcy : c • y = ⟨L (c • u), ⟨c • u, E₀.smul_mem c hu, rfl⟩⟩ := by
          apply Subtype.ext; simp [hy, map_smul]
        apply Subtype.ext
        rw [hcy, RingHom.id_apply, SetLike.val_smul, hy, hS₀_apply (E₀.smul_mem c hu),
          hS₀_apply hu, map_smul, map_smul] }
  have hS₀_inj : Function.Injective S₀lin := fun y₁ y₂ h ↦ by
    have h0 : ⟪(S₀fun (y₁ - y₂) : H₀), (S₀fun (y₁ - y₂) : H₀)⟫_ℂ = 0 := by
      have : (S₀fun (y₁ - y₂) : H₀) = 0 := by
        have hsub : S₀lin (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
        exact congrArg Subtype.val hsub
      rw [this, inner_zero_left]
    rw [hS₀_inner, inner_self_eq_zero] at h0
    exact sub_eq_zero.mp (Subtype.ext h0)
  let S₀ : M₀ ≃ₗᵢ[ℂ] M₁ :=
    { toLinearEquiv := LinearEquiv.ofBijective S₀lin ⟨hS₀_inj, hS₀_surj⟩
      norm_map' := fun y ↦ by
        change ‖(S₀fun y : H₀)‖ = ‖(y : H₀)‖
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hS₀_inner] }
  -- Extend `S₀ : M₀ ≃ₗᵢ[ℂ] M₁` to a unitary `U : H₀ ≃ₗᵢ[ℂ] H₀` via `M₀ᗮ ≃ₗᵢ[ℂ] M₁ᗮ`.
  have hdim_orth : Module.finrank ℂ M₀ᗮ = Module.finrank ℂ M₁ᗮ := by
    have h0 := Submodule.finrank_add_finrank_orthogonal M₀
    have h1 := Submodule.finrank_add_finrank_orthogonal M₁
    have hM : Module.finrank ℂ M₀ = Module.finrank ℂ M₁ := S₀.toLinearEquiv.finrank_eq
    omega
  let b₀ := stdOrthonormalBasis ℂ M₀ᗮ
  let b₁ := (stdOrthonormalBasis ℂ M₁ᗮ).reindex (finCongr hdim_orth.symm)
  let S₁ : M₀ᗮ ≃ₗᵢ[ℂ] M₁ᗮ := b₀.repr.trans b₁.repr.symm
  let Ufun (v : H₀) : H₀ :=
    (S₀ ⟨M₀.starProjection v, M₀.starProjection_apply_mem v⟩ : H₀) +
      (S₁ ⟨v - M₀.starProjection v, Submodule.sub_starProjection_mem_orthogonal v⟩ : H₀)
  let UinvFun (w : H₀) : H₀ :=
    (S₀.symm ⟨M₁.starProjection w, M₁.starProjection_apply_mem w⟩ : H₀) +
      (S₁.symm ⟨w - M₁.starProjection w, Submodule.sub_starProjection_mem_orthogonal w⟩ : H₀)
  have hU_left (v : H₀) : UinvFun (Ufun v) = v := by
    set p : M₁ := S₀ ⟨M₀.starProjection v, M₀.starProjection_apply_mem v⟩
    set q : M₁ᗮ := S₁ ⟨v - M₀.starProjection v, Submodule.sub_starProjection_mem_orthogonal v⟩
    have hproj : M₁.starProjection ((p : H₀) + (q : H₀)) = (p : H₀) := by
      rw [map_add, M₁.starProjection_mem_subspace_eq_self p,
        M₁.starProjection_apply_eq_zero_iff.mpr q.2, add_zero]
    have hsub : ((p : H₀) + (q : H₀)) - M₁.starProjection ((p : H₀) + (q : H₀)) = (q : H₀) := by
      rw [hproj]; abel
    have h1 : (⟨M₁.starProjection (Ufun v), M₁.starProjection_apply_mem _⟩ : M₁) = p :=
      Subtype.ext hproj
    have h2 : (⟨Ufun v - M₁.starProjection (Ufun v),
        Submodule.sub_starProjection_mem_orthogonal _⟩ : M₁ᗮ) = q := Subtype.ext hsub
    change (S₀.symm ⟨M₁.starProjection (Ufun v), _⟩ : H₀) +
      (S₁.symm ⟨Ufun v - M₁.starProjection (Ufun v), _⟩ : H₀) = v
    rw [h1, h2, S₀.symm_apply_apply, S₁.symm_apply_apply]
    change M₀.starProjection v + (v - M₀.starProjection v) = v
    abel
  have hU_right (w : H₀) : Ufun (UinvFun w) = w := by
    set p : M₀ := S₀.symm ⟨M₁.starProjection w, M₁.starProjection_apply_mem w⟩
    set q : M₀ᗮ := S₁.symm ⟨w - M₁.starProjection w, Submodule.sub_starProjection_mem_orthogonal w⟩
    have hproj : M₀.starProjection ((p : H₀) + (q : H₀)) = (p : H₀) := by
      rw [map_add, M₀.starProjection_mem_subspace_eq_self p,
        M₀.starProjection_apply_eq_zero_iff.mpr q.2, add_zero]
    have hsub : ((p : H₀) + (q : H₀)) - M₀.starProjection ((p : H₀) + (q : H₀)) = (q : H₀) := by
      rw [hproj]; abel
    have h1 : (⟨M₀.starProjection (UinvFun w), M₀.starProjection_apply_mem _⟩ : M₀) = p :=
      Subtype.ext hproj
    have h2 : (⟨UinvFun w - M₀.starProjection (UinvFun w),
        Submodule.sub_starProjection_mem_orthogonal _⟩ : M₀ᗮ) = q := Subtype.ext hsub
    change (S₀ ⟨M₀.starProjection (UinvFun w), _⟩ : H₀) +
      (S₁ ⟨UinvFun w - M₀.starProjection (UinvFun w), _⟩ : H₀) = w
    rw [h1, h2, S₀.apply_symm_apply, S₁.apply_symm_apply]
    change M₁.starProjection w + (w - M₁.starProjection w) = w
    abel
  have hU_inner (v₁ v₂ : H₀) : ⟪Ufun v₁, Ufun v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ := by
    set p₁ : M₀ := ⟨M₀.starProjection v₁, M₀.starProjection_apply_mem v₁⟩
    set q₁ : M₀ᗮ := ⟨v₁ - M₀.starProjection v₁, Submodule.sub_starProjection_mem_orthogonal v₁⟩
    set p₂ : M₀ := ⟨M₀.starProjection v₂, M₀.starProjection_apply_mem v₂⟩
    set q₂ : M₀ᗮ := ⟨v₂ - M₀.starProjection v₂, Submodule.sub_starProjection_mem_orthogonal v₂⟩
    have hv₁ : v₁ = (p₁ : H₀) + (q₁ : H₀) := by simp [p₁, q₁]
    have hv₂ : v₂ = (p₂ : H₀) + (q₂ : H₀) := by simp [p₂, q₂]
    have hcross1 : ⟪(S₀ p₁ : H₀), (S₁ q₂ : H₀)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (S₁ q₂).2 (S₀ p₁ : H₀) (S₀ p₁).2
    have hcross2 : ⟪(S₁ q₁ : H₀), (S₀ p₂ : H₀)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp (S₁ q₁).2 (S₀ p₂ : H₀) (S₀ p₂).2,
        map_zero]
    have hcross3 : ⟪(p₁ : H₀), (q₂ : H₀)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp q₂.2 (p₁ : H₀) p₁.2
    have hcross4 : ⟪(q₁ : H₀), (p₂ : H₀)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp q₁.2 (p₂ : H₀) p₂.2, map_zero]
    change ⟪(S₀ p₁ : H₀) + (S₁ q₁ : H₀), (S₀ p₂ : H₀) + (S₁ q₂ : H₀)⟫_ℂ = ⟪v₁, v₂⟫_ℂ
    conv_rhs => rw [hv₁, hv₂]
    rw [inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2, add_zero, zero_add,
      inner_add_left, inner_add_right, inner_add_right, hcross3, hcross4, add_zero, zero_add]
    congr 1
    · exact hS₀_inner p₁ p₂
    · exact S₁.inner_map_map q₁ q₂
  let U : H₀ ≃ₗᵢ[ℂ] H₀ :=
    LinearEquiv.isometryOfInner
      { toFun := Ufun
        invFun := UinvFun
        left_inv := hU_left
        right_inv := hU_right
        map_add' := fun v₁ v₂ ↦ by
          have hp : (⟨M₀.starProjection (v₁ + v₂), M₀.starProjection_apply_mem _⟩ : M₀) =
              ⟨M₀.starProjection v₁, M₀.starProjection_apply_mem _⟩ +
              ⟨M₀.starProjection v₂, M₀.starProjection_apply_mem _⟩ := by
            apply Subtype.ext; exact map_add M₀.starProjection v₁ v₂
          have hq : (⟨(v₁ + v₂) - M₀.starProjection (v₁ + v₂),
                Submodule.sub_starProjection_mem_orthogonal _⟩ : M₀ᗮ) =
              ⟨v₁ - M₀.starProjection v₁, Submodule.sub_starProjection_mem_orthogonal _⟩ +
              ⟨v₂ - M₀.starProjection v₂, Submodule.sub_starProjection_mem_orthogonal _⟩ := by
            apply Subtype.ext
            change (v₁ + v₂) - M₀.starProjection (v₁ + v₂) =
              (v₁ - M₀.starProjection v₁) + (v₂ - M₀.starProjection v₂)
            rw [map_add]; abel
          change (S₀ _ : H₀) + (S₁ _ : H₀) =
            ((S₀ _ : H₀) + (S₁ _ : H₀)) + ((S₀ _ : H₀) + (S₁ _ : H₀))
          rw [hp, hq, map_add, map_add, Submodule.coe_add, Submodule.coe_add]; abel
        map_smul' := fun c v ↦ by
          have hp : (⟨M₀.starProjection (c • v), M₀.starProjection_apply_mem _⟩ : M₀) =
              c • ⟨M₀.starProjection v, M₀.starProjection_apply_mem _⟩ := by
            apply Subtype.ext; exact map_smul M₀.starProjection c v
          have hq : (⟨c • v - M₀.starProjection (c • v),
                Submodule.sub_starProjection_mem_orthogonal _⟩ : M₀ᗮ) =
              c • ⟨v - M₀.starProjection v, Submodule.sub_starProjection_mem_orthogonal _⟩ := by
            apply Subtype.ext
            change c • v - M₀.starProjection (c • v) = c • (v - M₀.starProjection v)
            rw [map_smul, smul_sub]
          change (S₀ _ : H₀) + (S₁ _ : H₀) = c • ((S₀ _ : H₀) + (S₁ _ : H₀))
          rw [hp, hq, map_smul, map_smul, SetLike.val_smul, SetLike.val_smul, smul_add] }
      hU_inner
  have hU_on_E₀ {u : H₀} (hu : u ∈ E₀) : U (L u) = L (sh u) := by
    have hUdef : U (L u) = Ufun (L u) := rfl
    rw [hUdef]
    have hmem : L u ∈ M₀ := ⟨u, hu, rfl⟩
    have hproj : M₀.starProjection (L u) = L u := M₀.starProjection_eq_self_iff.mpr hmem
    have hsub : L u - M₀.starProjection (L u) = 0 := by rw [hproj, sub_self]
    have h1 : (⟨M₀.starProjection (L u), M₀.starProjection_apply_mem _⟩ : M₀) = ⟨L u, hmem⟩ :=
      Subtype.ext hproj
    have h2 : (⟨L u - M₀.starProjection (L u),
        Submodule.sub_starProjection_mem_orthogonal _⟩ : M₀ᗮ) = 0 := Subtype.ext hsub
    dsimp only [Ufun]
    rw [h1, h2, map_zero, Submodule.coe_zero, add_zero]
    exact hS₀_apply hu
  -- Prove by induction on `k ≤ d` that `(U^[k]) (L (ι 0 w)) = L (ι ⟨k, _⟩ w)`.
  have hU_iter : ∀ (k : ℕ) (hk : k ≤ d) (w : EuclideanSpace ℂ (Fin n)),
      (U^[k]) (L (ι 0 w)) = L (ι ⟨k, by omega⟩ w) := by
    intro k
    induction k with
    | zero => intro _ w; rfl
    | succ k ih =>
      intro hk w
      rw [Function.iterate_succ_apply', ih (by omega) w]
      have hmem : ι ⟨k, by omega⟩ w ∈ E₀ := fun a ↦ by
        simp only [ι, Fin.ext_iff, Fin.val_last]
        rw [ite_eq_right (by omega)]
      rw [hU_on_E₀ hmem]
      congr 1
      ext ⟨r, a⟩
      refine Fin.cases ?_ (fun i ↦ ?_) r
      · simp [sh, ι]
      · simp only [sh, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Fin.cases_succ, ι,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs with h1 h2 <;> first | rfl | omega
  -- Diagonalize the unitary `W = U.symm` on `H₀` to obtain a finite POVM on `Circle`.
  let W : H₀ ≃ₗᵢ[ℂ] H₀ := U.symm
  obtain ⟨b, ζ, hb⟩ :=
    exists_orthonormalBasis_eigenvectors_of_unitary (Module.finrank ℂ H₀) H₀ rfl W
  have hW_iter (r : Fin (Module.finrank ℂ H₀)) (k : ℕ) :
      (W^[k]) (b r) = ((ζ r : ℂ) ^ k) • b r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hb r, smul_smul, pow_succ]
  have hU_W_adj (k : ℕ) (u v : H₀) : ⟪(U^[k]) u, v⟫_ℂ = ⟪u, (W^[k]) v⟫_ℂ := by
    induction k generalizing u v with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc ⟪U ((U^[k]) u), v⟫_ℂ
          = ⟪(U^[k]) u, W v⟫_ℂ := by
            have h := U.inner_map_map ((U^[k]) u) (U.symm v)
            rwa [U.apply_symm_apply] at h
        _ = ⟪u, (W^[k]) (W v)⟫_ℂ := ih u (W v)
        _ = ⟪u, W ((W^[k]) v)⟫_ℂ := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  let eFin := EuclideanSpace.basisFun (Fin n) ℂ
  let Hmat : Fin (Module.finrank ℂ H₀) → CStarMatrix (Fin n) (Fin n) ℂ :=
    fun r ↦ CStarMatrix.ofMatrix <| Matrix.of fun a b' ↦
      ⟪L (ι 0 (eFin a)), b r⟫_ℂ * ⟪b r, L (ι 0 (eFin b'))⟫_ℂ
  refine ⟨Module.finrank ℂ H₀, Hmat, fun r i ↦ (ζ r : ℂ) ^ (i.val + 1), fun r ↦ ⟨?_, ⟨ζ r, rfl⟩⟩,
    ?_, fun k ↦ ?_⟩
  · rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hsum : (∑ a : Fin n, ∑ b' : Fin n, star (v a) * Hmat r a b' * v b') =
        star (∑ b' : Fin n, v b' * ⟪b r, L (ι 0 (eFin b'))⟫_ℂ) *
          (∑ b' : Fin n, v b' * ⟪b r, L (ι 0 (eFin b'))⟫_ℂ) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      have hconj : star ⟪b r, L (ι 0 (eFin a))⟫_ℂ = ⟪L (ι 0 (eFin a)), b r⟫_ℂ := by
        rw [RCLike.star_def, inner_conj_symm]
      simp only [Hmat, CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_mul, hconj]
      ring
    rw [hsum]; exact star_mul_self_nonneg _
  · ext a b'
    rw [CStarMatrix.sum_apply]
    have hsum : (∑ r : Fin (Module.finrank ℂ H₀), Hmat r a b') =
        ⟪L (ι 0 (eFin a)), L (ι 0 (eFin b'))⟫_ℂ := b.sum_inner_mul_inner _ _
    rw [hsum, hι_inner 0 0 (eFin a) (eFin b'), blockToeplitzMatrix_apply_diag]
    simp only [eFin, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b']
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb'; exact (hb' (Finset.mem_univ _)).elim
    · intro c _ hca; exact Finset.sum_eq_zero fun d' _ ↦ by simp [hca]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  · ext a b'
    rw [CStarMatrix.sum_apply]
    have hinner_eq : (∑ r : Fin (Module.finrank ℂ H₀),
          ((ζ r : ℂ) ^ (k.val + 1) • Hmat r) a b') =
        ⟪L (ι 0 (eFin a)), (W^[k.val + 1]) (L (ι 0 (eFin b')))⟫_ℂ := by
      have hrepr : L (ι 0 (eFin b')) =
          ∑ r : Fin (Module.finrank ℂ H₀), ⟪b r, L (ι 0 (eFin b'))⟫_ℂ • b r :=
        (b.sum_repr' _).symm
      have hiter_map : (W^[k.val + 1]) (L (ι 0 (eFin b'))) =
          ∑ r : Fin (Module.finrank ℂ H₀),
            ⟪b r, L (ι 0 (eFin b'))⟫_ℂ • ((ζ r : ℂ) ^ (k.val + 1) • b r) := by
        have hlin : ∀ m : ℕ, (W^[m]) (∑ r : Fin (Module.finrank ℂ H₀),
              ⟪b r, L (ι 0 (eFin b'))⟫_ℂ • b r) =
            ∑ r : Fin (Module.finrank ℂ H₀),
              ⟪b r, L (ι 0 (eFin b'))⟫_ℂ • (W^[m]) (b r) := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sum, map_smul]
        conv_lhs => rw [hrepr]
        rw [hlin (k.val + 1)]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hW_iter r (k.val + 1)]
      rw [hiter_map, inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      simp only [Hmat, CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        smul_eq_mul]
      ring
    rw [hinner_eq, ← hU_W_adj (k.val + 1), hU_iter (k.val + 1) (by omega),
      hι_inner ⟨k.val + 1, by omega⟩ 0 (eFin a) (eFin b')]
    have hgt : (0 : Fin (d + 1)).val < (⟨k.val + 1, by omega⟩ : Fin (d + 1)).val := by simp
    rw [blockToeplitzMatrix_apply_gt x hgt]
    have hk_eq : (⟨(⟨k.val + 1, by omega⟩ : Fin (d + 1)).val - (0 : Fin (d + 1)).val - 1,
        by omega⟩ : Fin d) = k := Fin.ext (by simp)
    rw [hk_eq]
    simp only [eFin, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b']
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb'; exact (hb' (Finset.mem_univ _)).elim
    · intro c _ hca; exact Finset.sum_eq_zero fun d' _ ↦ by simp [hca]
    · intro ha; exact (ha (Finset.mem_univ _)).elim

private lemma minMatrixConvex_convexHull_powerStretchedCircle_subset {d n : ℕ} :
    minMatrixConvex (convexHull ℝ (powerStretchedCircle d)) n ⊆
      matrixRange (circlePowerTuple d) n := by
  have hsub_jnr : powerStretchedCircle d ⊆ jointNumericalRange (circlePowerTuple d) := by
    rintro _ ⟨ζ, rfl⟩
    let ev := ContinuousMap.evalStarAlgHom ℂ ℂ ζ
    let evC : C(Circle, ℂ) →L[ℂ] ℂ := ev.toNonUnitalStarAlgHom.toContinuousLinearMap
    refine ⟨StrongDual.toWeakDual evC,
      TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun f hf ↦ map_nonneg ev hf, map_one ev⟩,
      fun i ↦ circlePowerTuple_apply d i ζ⟩
  have hjnr_conv : Convex ℝ (jointNumericalRange (circlePowerTuple d)) := by
    rintro z₁ ⟨ω₁, hω₁, hv₁⟩ z₂ ⟨ω₂, hω₂, hv₂⟩ a b ha hb hab
    have hω : a • ω₁ + b • ω₂ ∈ TauCeti.stateSpace C(Circle, ℂ) :=
      TauCeti.convex_stateSpace hω₁ hω₂ ha hb hab
    refine ⟨a • ω₁ + b • ω₂, hω, fun i ↦ ?_⟩
    change a • ω₁ (circlePowerTuple d i) + b • ω₂ (circlePowerTuple d i) =
      (a : ℂ) * z₁ i + (b : ℂ) * z₂ i
    rw [hv₁ i, hv₂ i, Complex.real_smul, Complex.real_smul]
  have hconv_sub : convexHull ℝ (powerStretchedCircle d) ⊆
      jointNumericalRange (circlePowerTuple d) :=
    convexHull_min hsub_jnr hjnr_conv
  intro a ha
  obtain ⟨m, h, lam, hpos, hsum1, ha_eq⟩ := ha
  choose ω hω hωval using fun j : Fin m ↦ hconv_sub (hpos j).2
  let ωL (j : Fin m) : C(Circle, ℂ) →ₗ[ℂ] ℂ := (WeakDual.toStrongDual (ω j)).toLinearMap
  have hω_cp (j : Fin m) : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) C(Circle, ℂ)),
      0 ≤ M → 0 ≤ M.map (ωL j) := fun k M hM ↦ by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hsum : (∑ p : Fin k, ∑ q : Fin k, star (v p) * (M.map (ωL j)) p q * v q) =
        ωL j (∑ p : Fin k, ∑ q : Fin k,
          star (v p • (1 : C(Circle, ℂ))) * M p q * (v q • (1 : C(Circle, ℂ)))) := by
      simp only [map_sum, CStarMatrix.map_apply, star_smul, star_one, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsum]
    exact TauCeti.map_nonneg_of_mem_stateSpace (hω j)
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM fun p ↦ v p • 1)
  let Φ : C(Circle, ℂ) →CP CStarMatrix (Fin n) (Fin n) ℂ :=
    { toLinearMap :=
        { toFun := fun f ↦ ∑ j : Fin m, ωL j f • h j
          map_add' := fun f g ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have hdecomp : M.map (fun f ↦ ∑ j : Fin m, ωL j f • h j) =
            ∑ j : Fin m, (M.map (ωL j)).map (fun z : ℂ ↦ z • h j) := by
          ext p q r s; simp [CStarMatrix.sum_apply]
        change 0 ≤ M.map (fun f ↦ ∑ j : Fin m, ωL j f • h j)
        rw [hdecomp]
        exact Finset.sum_nonneg fun j _ ↦
          Submodule.cstarMatrix_smul_nonneg (hω_cp j k M hM) (hpos j).1 }
  refine mem_matrixRange_iff_exists_ucp_ambient.mpr ⟨Φ, ?_, fun i ↦ ?_⟩
  · change ∑ j : Fin m, ω j 1 • h j = 1
    simp_rw [TauCeti.map_one_of_mem_stateSpace (hω _), one_smul]
    exact hsum1
  · change ∑ j : Fin m, ω j (circlePowerTuple d i) • h j = a i
    simp_rw [hωval]
    exact (ha_eq i).symm

/-- **Block-Toeplitz / Fejér–Riesz matrix-range characterization (Farenick 2025)**: a `d`-tuple `x`
of `n × n` complex matrices belongs to `matrixRange (circlePowerTuple d) n` if and only if its
`(d + 1) × (d + 1)` Hermitian block-Toeplitz matrix `blockToeplitzMatrix x` is positive. -/
theorem mem_matrixRange_circlePowerTuple_iff_nonneg_blockToeplitz {d n : ℕ}
    (x : Fin d → CStarMatrix (Fin n) (Fin n) ℂ) :
    x ∈ matrixRange (circlePowerTuple d) n ↔ 0 ≤ blockToeplitzMatrix x := by
  constructor
  · rintro ⟨φ, hφ, hval⟩
    have hfun : (fun i : Fin d ↦
        φ ⟨circlePowerTuple d i, Submodule.apply_mem_opSysOfTuple _ i⟩) = x := funext hval
    exact hfun ▸ blockToeplitzMatrix_nonneg_of_isUCPOn hφ
  · intro hx
    have hmin : x ∈ minMatrixConvex (powerStretchedCircle d) n :=
      exists_minMatrixConvex_of_nonneg_blockToeplitz hx
    obtain ⟨m, h, lam, hpos, hsum1, ha_eq⟩ := hmin
    exact minMatrixConvex_convexHull_powerStretchedCircle_subset
      ⟨m, h, lam, fun j ↦ ⟨(hpos j).1, subset_convexHull ℝ _ (hpos j).2⟩, hsum1, ha_eq⟩

/-- **Power-stretched circle minimal matrix-convex identification**: the matrix range of
`circlePowerTuple d` equals the minimal matrix-convex set over the convex hull of
`powerStretchedCircle d` at every level `n : ℕ`. -/
theorem matrixRange_circlePowerTuple_eq_minMatrixConvex (d : ℕ) :
    matrixRange (circlePowerTuple d) =
      minMatrixConvex (convexHull ℝ (powerStretchedCircle d)) := by
  funext n
  refine Set.Subset.antisymm (fun x hx ↦ ?_) minMatrixConvex_convexHull_powerStretchedCircle_subset
  have hbt := (mem_matrixRange_circlePowerTuple_iff_nonneg_blockToeplitz x).mp hx
  obtain ⟨m, h, lam, hpos, hsum1, ha_eq⟩ := exists_minMatrixConvex_of_nonneg_blockToeplitz hbt
  exact ⟨m, h, lam, fun j ↦ ⟨(hpos j).1, subset_convexHull ℝ _ (hpos j).2⟩, hsum1, ha_eq⟩

end BlockToeplitzCharacterization

/-! ### Section 3: Lifting Property of the Fejér–Riesz Operator System $C(S^1)_{(d)}$ -/

section FejerRieszLifting

private lemma norm_smul_quotient_le_fr {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    [IsClosed (I : Set B)] (c : ℂ) (q : B ⧸ I) : ‖c • q‖ ≤ ‖c‖ * ‖q‖ := by
  rw [Algebra.smul_def]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg q))
  have hcomm : algebraMap ℂ (B ⧸ I) c = TwoSidedIdeal.Quotient.mk I (algebraMap ℂ B c) := by
    rw [← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
    exact ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I).commutes c).symm
  rw [hcomm]
  refine (TwoSidedIdeal.Quotient.norm_mk_le I (algebraMap ℂ B c)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, norm_smul]
  by_cases hnt : Nontrivial B
  · rw [norm_one, mul_one]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (1 : B) 0, norm_zero, mul_zero]; exact norm_nonneg c

private lemma smul_sub_quotient_fr {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c : ℂ) (q₁ q₂ : B ⧸ I) : c • (q₁ - q₂) = c • q₁ - c • q₂ := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_sub]

private lemma sub_smul_quotient_fr {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c d : ℂ) (q : B ⧸ I) : (c - d) • q = c • q - d • q := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_sub, sub_mul]

private lemma one_smul_quotient_fr {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (q : B ⧸ I) : (1 : ℂ) • q = q := by
  rw [Algebra.smul_def, map_one, one_mul]

private lemma exists_nonneg_lift_cstarMatrix_fr {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] {k : ℕ}
    (C : CStarMatrix (Fin k) (Fin k) (B ⧸ I)) (hC : 0 ≤ C) :
    ∃ D : CStarMatrix (Fin k) (Fin k) B, 0 ≤ D ∧
      D.map (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I) = C := by
  rw [StarOrderedRing.nonneg_iff] at hC
  induction hC using AddSubmonoid.closure_induction with
  | mem _ hR =>
    obtain ⟨R, rfl⟩ := hR
    have hlift (i j : Fin k) : ∃ b : B, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b = R i j :=
      TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I (R i j)
    choose S hS using hlift
    let M : CStarMatrix (Fin k) (Fin k) B := CStarMatrix.ofMatrix (Matrix.of S)
    refine ⟨star M * M, star_mul_self_nonneg M, ?_⟩
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      map_sum, map_mul, map_star]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change star (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (S r i)) *
        TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (S r j) = star (R r i) * R r j
    rw [hS r i, hS r j]
  | zero => exact ⟨0, le_rfl, by ext i j; simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨D₁, hD₁, rfl⟩ := h₁
    obtain ⟨D₂, hD₂, rfl⟩ := h₂
    exact ⟨D₁ + D₂, add_nonneg hD₁ hD₂, by ext i j; simp⟩

private lemma selfAdjoint_cstarMatrix_le_smul_one_of_entry_norm_le {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {m : ℕ} {A : CStarMatrix (Fin m) (Fin m) B}
    (hA_sa : IsSelfAdjoint A) {C : ℝ} (hC : 0 < C) (hA_bd : ∀ i j : Fin m, ‖A i j‖ ≤ C) :
    A ≤ ((m : ℝ) * C) • (1 : CStarMatrix (Fin m) (Fin m) B) := by
  rw [← sub_nonneg, CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  have hpair (i j : Fin m) :
      0 ≤ C • (star (v i) * v i + star (v j) * v j) -
        (star (v i) * A i j * v j + star (v j) * star (A i j) * v i) := by
    let u : B := C⁻¹ • A i j
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), inv_mul_le_one₀ hC]
      exact hA_bd i j
    have hu_sq : 0 ≤ 1 - star u * u := by
      rw [sub_nonneg]
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg u)).mp ?_
      rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg u]
    have h1 : 0 ≤ star (v i - u * v j) * (v i - u * v j) +
        star (v j) * (1 - star u * u) * v j :=
      add_nonneg (star_mul_self_nonneg _) (conjugate_nonneg_cstar hu_sq (v j))
    have h2 : star (v i - u * v j) * (v i - u * v j) + star (v j) * (1 - star u * u) * v j =
        star (v i) * v i + star (v j) * v j -
          (star (v i) * u * v j + star (v j) * star u * v i) := by
      simp only [star_sub, star_mul]
      noncomm_ring
    have h3 : C • (star (v i) * v i + star (v j) * v j -
        (star (v i) * u * v j + star (v j) * star u * v i)) =
        C • (star (v i) * v i + star (v j) * v j) -
          (star (v i) * A i j * v j + star (v j) * star (A i j) * v i) := by
      have hCu : C • u = A i j := by simp [u, smul_smul, mul_inv_cancel₀ hC.ne']
      have hCsu : C • star u = star (A i j) := by
        dsimp only [u]; rw [star_smul, star_trivial, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
      rw [smul_sub, smul_add]
      congr 1
      rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, hCu,
        ← smul_mul_assoc, ← mul_smul_comm, hCsu]
    exact h3 ▸ smul_nonneg hC.le (h2 ▸ h1)
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) • ∑ i : Fin m, ∑ j : Fin m,
      (C • (star (v i) * v i + star (v j) * v j) -
        (star (v i) * A i j * v j + star (v j) * star (A i j) * v i)) :=
    smul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hpair i j)
  have hsum_eq : (1 / 2 : ℝ) • ∑ i : Fin m, ∑ j : Fin m,
        (C • (star (v i) * v i + star (v j) * v j) -
          (star (v i) * A i j * v j + star (v j) * star (A i j) * v i)) =
      ∑ i : Fin m, ∑ j : Fin m,
        star (v i) * ((((m : ℝ) * C) • (1 : CStarMatrix (Fin m) (Fin m) B) - A) i j) * v j := by
    have hA_sym (i j : Fin m) : star (A i j) = A j i := by
      have h := congrArg (fun M : CStarMatrix (Fin m) (Fin m) B ↦ M j i) hA_sa.star_eq
      simpa [CStarMatrix.star_apply] using h
    have h1 : (∑ i : Fin m, ∑ j : Fin m, C • (star (v i) * v i + star (v j) * v j)) =
        (2 * (m : ℝ) * C) • ∑ i : Fin m, star (v i) * v i := by
      simp_rw [smul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun _ j ↦ C • (star (v j) * v j))]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
      congr 1; ring
    have h2 : (∑ i : Fin m, ∑ j : Fin m,
          (star (v i) * A i j * v j + star (v j) * star (A i j) * v i)) =
        (2 : ℝ) • ∑ i : Fin m, ∑ j : Fin m, star (v i) * A i j * v j := by
      simp_rw [hA_sym, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ star (v j) * A j i * v i)]
      rw [← two_smul ℝ]
    have h3 : (∑ i : Fin m, ∑ j : Fin m,
          star (v i) * ((((m : ℝ) * C) • (1 : CStarMatrix (Fin m) (Fin m) B) - A) i j) * v j) =
        ((m : ℝ) * C) • (∑ i : Fin m, star (v i) * v i) -
          ∑ i : Fin m, ∑ j : Fin m, star (v i) * A i j * v j := by
      simp only [CStarMatrix.sub_apply, CStarMatrix.smul_apply, mul_sub, sub_mul,
        Finset.sum_sub_distrib]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [CStarMatrix.one_apply_ne hji.symm]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    simp_rw [Finset.sum_sub_distrib, h1, h2, smul_sub, smul_smul, h3]
    rw [show (1 / 2 : ℝ) * (2 * (m : ℝ) * C) = (m : ℝ) * C by ring,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  exact hsum_eq ▸ hsum_nn

private lemma mkUnitalStarAlgHom_cfc_eq_algebraMap_fr {B : Type*} [CStarAlgebra B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] {f : ℝ → ℝ} (hf : Continuous f) {a : B}
    (ha : IsSelfAdjoint a) {c : ℝ}
    (hspec : ∀ t ∈ quasispectrum ℝ (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I a), f t = c) :
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (cfc f a) = algebraMap ℂ (B ⧸ I) (c : ℂ) := by
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let πₙ := TwoSidedIdeal.Quotient.mkStarAlgHom I
  have hπₙ_cont : Continuous πₙ :=
    TwoSidedIdeal.Quotient.coe_mkStarAlgHom I ▸ TwoSidedIdeal.Quotient.continuous_mk I
  have hπ_eq_a : πₙ a = π a := by
    rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
  have hf0 : f 0 = c := hspec 0 (quasispectrum.zero_mem ℝ (π a))
  let g : ℝ → ℝ := fun t ↦ f t - c
  have hg_cont : Continuous g := hf.sub continuous_const
  have hg0 : g 0 = 0 := sub_eq_zero.mpr hf0
  have hdecomp : cfc f a = algebraMap ℝ B c + cfcₙ g a := by
    rw [cfcₙ_eq_cfc, cfc_sub f (fun _ ↦ c) a hf.continuousOn continuous_const.continuousOn,
      cfc_const (R := ℝ) c a]
    abel
  have hπg : πₙ (cfcₙ g a) = 0 := by
    have : IsScalarTower ℝ ℂ (B ⧸ I) :=
      inferInstanceAs <| IsScalarTower ℝ ℂ (B ⧸ I.asIdeal)
    have : NonUnitalContinuousFunctionalCalculus ℝ (B ⧸ I) IsSelfAdjoint :=
      QuasispectrumRestricts.cfc (q := IsStarNormal) (p := IsSelfAdjoint) Complex.reCLM
        Complex.isometry_ofReal.isClosedEmbedding (.zero _)
        (fun _ ↦ isSelfAdjoint_iff_isStarNormal_and_quasispectrumRestricts)
    have hπa_sa : IsSelfAdjoint (πₙ a) := ha.map πₙ
    rw [πₙ.map_cfcₙ g a hg_cont.continuousOn hg0 hπₙ_cont ha hπa_sa]
    rw [← cfcₙ_const_zero ℝ (πₙ a)]
    refine cfcₙ_congr fun t ht ↦ ?_
    rw [hπ_eq_a] at ht
    exact sub_eq_zero.mpr (hspec t ht)
  have hπ_alg : π (algebraMap ℝ B c) = algebraMap ℂ (B ⧸ I) (c : ℂ) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ B]
    exact π.commutes (c : ℂ)
  have hπ_eq : π (cfc f a) = algebraMap ℂ (B ⧸ I) (c : ℂ) + πₙ (cfcₙ g a) := by
    rw [hdecomp, map_add, hπ_alg, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
      TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
  rw [hπ_eq, hπg, add_zero]

private lemma exists_ucp_fejerRieszOpSys_of_nonneg_blockToeplitz {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {d : ℕ} (c : Fin d → B)
    (hc : 0 ≤ blockToeplitzMatrix c) :
    ∃ ψ : fejerRieszOpSys d →ₗ[ℂ] B,
      (fejerRieszOpSys d).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple _) ψ ∧
      ∀ k : Fin d, ψ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩ = c k := by
  have hsub : ∀ n ≥ 1, matrixRange c n ⊆ matrixRange (circlePowerTuple d) n := fun n _ a ha ↦ by
    obtain ⟨Φ, hΦ1, hΦval⟩ := mem_matrixRange_iff_exists_ucp_ambient.mp ha
    rw [mem_matrixRange_circlePowerTuple_iff_nonneg_blockToeplitz]
    have hmap : (blockToeplitzMatrix c).map Φ = blockToeplitzMatrix a := by
      ext i j
      rw [CStarMatrix.map_apply]
      rcases lt_trichotomy j.val i.val with h | h | h
      · rw [blockToeplitzMatrix_apply_gt c h, blockToeplitzMatrix_apply_gt a h, hΦval]
      · have hij : i = j := Fin.ext h.symm
        subst hij; simp [hΦ1]
      · rw [blockToeplitzMatrix_apply_lt c h, blockToeplitzMatrix_apply_lt a h]
        have hst : Φ (star (c ⟨j.val - i.val - 1, by omega⟩)) =
            star (Φ (c ⟨j.val - i.val - 1, by omega⟩)) :=
          Φ.toLinearMap.map_star_of_cstarMatrix_fin_two (Φ.map_cstarMatrix_nonneg' 2) _
        rw [hst, hΦval]
    exact hmap ▸ Φ.map_cstarMatrix_nonneg _ hc
  obtain ⟨φ₀, hφ₀, hval⟩ := matrixRange_subset_iff_exists_isUCPOn.mp hsub
  exact ⟨(Submodule.opSysOfTuple c).subtype.comp φ₀, hφ₀, hval⟩

private lemma exists_approx_ucp_fejerRiesz {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] {d : ℕ}
    (φ : fejerRieszOpSys d →ₗ[ℂ] (B ⧸ I))
    (hφ : (fejerRieszOpSys d).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple _) φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : fejerRieszOpSys d →ₗ[ℂ] B,
      (fejerRieszOpSys d).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple _) ψ ∧
      ∀ k : Fin d,
        ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
            (ψ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) -
          φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩‖ < δ := by
  classical
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let q : Fin d → (B ⧸ I) :=
    fun k ↦ φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩
  have hTq_nn : 0 ≤ blockToeplitzMatrix q := blockToeplitzMatrix_nonneg_of_isUCPOn hφ
  obtain ⟨Ttilde, hTtilde_nn, hTtilde_lift⟩ := exists_nonneg_lift_cstarMatrix_fr I _ hTq_nn
  let b : Fin d → B := fun k ↦ Ttilde k.succ 0
  let Tb : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B := blockToeplitzMatrix b
  have hπb (k : Fin d) : π (b k) = q k := by
    have h0 := congrArg (fun M : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) (B ⧸ I) ↦ M k.succ 0)
      hTtilde_lift
    have hgt : (0 : Fin (d + 1)).val < k.succ.val := by simp
    rw [CStarMatrix.map_apply, blockToeplitzMatrix_apply_gt q hgt] at h0
    have hk : (⟨k.succ.val - (0 : Fin (d + 1)).val - 1, by omega⟩ : Fin d) = k := Fin.ext (by simp)
    rw [hk] at h0; exact h0
  have hTb_lift : Tb.map π = blockToeplitzMatrix q := by
    ext i j
    rw [CStarMatrix.map_apply]
    dsimp only [Tb]
    rcases lt_trichotomy j.val i.val with h | h | h
    · rw [blockToeplitzMatrix_apply_gt b h, blockToeplitzMatrix_apply_gt q h, hπb]
    · have hij : i = j := Fin.ext h.symm
      subst hij; simp
    · rw [blockToeplitzMatrix_apply_lt b h, blockToeplitzMatrix_apply_lt q h, map_star, hπb]
  let K : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B := Ttilde - Tb
  have hK_mem (i j : Fin (d + 1)) : K i j ∈ I := by
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
    change π (Ttilde i j - Tb i j) = 0
    rw [map_sub]
    have h1 := congrArg (fun M : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) (B ⧸ I) ↦ M i j)
      (hTtilde_lift.trans hTb_lift.symm)
    exact sub_eq_zero.mpr h1
  have hK_sa : IsSelfAdjoint K :=
    hTtilde_nn.isSelfAdjoint.sub (isSelfAdjoint_blockToeplitzMatrix b)
  let Mq : ℝ := (Finset.univ.sup fun k : Fin d ↦ ‖q k‖₊ : NNReal) + 1
  have hMq_pos : 0 < Mq := by positivity
  have hMq_ge (k : Fin d) : ‖q k‖ < Mq := by
    have hle : (‖q k‖₊ : ℝ) ≤ (Finset.univ.sup fun j : Fin d ↦ ‖q j‖₊ : NNReal) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin d ↦ ‖q j‖₊) (Finset.mem_univ k))
    linarith [show (‖q k‖₊ : ℝ) = ‖q k‖ from rfl]
  let ε₀ : ℝ := δ / (2 * (d + 1 : ℝ) * Mq)
  have hε₀ : 0 < ε₀ := by positivity
  let FI : Finset I := Finset.univ.image fun p : Fin (d + 1) × Fin (d + 1) ↦
    ⟨K p.1 p.2, hK_mem p.1 p.2⟩
  let SB : Finset B := Finset.univ.image fun p : Fin (d + 1) × Fin (d + 1) ↦ K p.1 p.2
  obtain ⟨e, heI, he0, he1, heF, -, -, heSqrt1⟩ :=
    TwoSidedIdeal.exists_quasicentral_approxUnit I SB FI hε₀
  let r : B := cfc Real.sqrt (1 - e)
  have h1e0 : 0 ≤ 1 - e := sub_nonneg.mpr he1
  have h1e1 : 1 - e ≤ 1 := sub_le_self 1 he0
  have hr_sa : IsSelfAdjoint r := cfc_predicate Real.sqrt (1 - e)
  have hr_sq : r * r = 1 - e := by
    rw [← cfc_mul Real.sqrt Real.sqrt (1 - e) Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    conv_rhs => rw [← cfc_id ℝ (1 - e) h1e0.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h1e0 ht)
  have hr_norm : ‖r‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun t ht ↦ ?_
    have ht1 : t ≤ 1 :=
      (le_algebraMap_iff_spectrum_le (a := 1 - e) (r := (1 : ℝ))).mp (by simpa using h1e1) t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
    exact Real.sqrt_le_one.mpr ht1
  have hπr : π r = 1 := by
    have hr_eq : r = cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) e := by
      have h1e : 1 - e = cfc (fun t : ℝ ↦ 1 - t) e := by
        rw [cfc_sub (fun _ ↦ (1 : ℝ)) (fun t ↦ t) e continuous_const.continuousOn
          continuous_id.continuousOn, cfc_const_one ℝ e, cfc_id' ℝ e he0.isSelfAdjoint]
      change cfc Real.sqrt (1 - e) = _
      conv_lhs => rw [h1e]
      exact (cfc_comp Real.sqrt (fun t : ℝ ↦ 1 - t) e he0.isSelfAdjoint
        Real.continuous_sqrt.continuousOn (continuous_const.sub continuous_id).continuousOn).symm
    have hπe : π e = 0 := by
      rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact heI
    have hspec : ∀ t ∈ quasispectrum ℝ (π e), Real.sqrt (1 - t) = 1 := fun t ht ↦ by
      rw [hπe, quasispectrum.zero_eq] at ht
      rw [Set.mem_singleton_iff.mp ht, sub_zero, Real.sqrt_one]
    rw [hr_eq]
    exact (mkUnitalStarAlgHom_cfc_eq_algebraMap_fr I
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
      he0.isSelfAdjoint hspec).trans (by rw [Complex.ofReal_one, map_one])
  let R : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ r)
  have hR_sa : star R = R := by
    ext i j
    rw [CStarMatrix.star_apply]
    by_cases hij : i = j
    · subst hij; simp [R, hr_sa.star_eq]
    · simp [R, hij, Ne.symm hij]
  have hR_mul_entry (M : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B) (i j : Fin (d + 1)) :
      (R * M * R) i j = r * M i j * r := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
    · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
      · simp [R]
      · intro l _ hli; simp [R, hli.symm]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · intro l _ hlj; simp [R, hlj]
    · intro hj; exact (hj (Finset.mem_univ _)).elim
  have hRKR_sa : IsSelfAdjoint (R * K * R) := by
    rw [isSelfAdjoint_iff, star_mul, star_mul, hR_sa, hK_sa.star_eq, mul_assoc]
  have hRKR_entry (i j : Fin (d + 1)) : ‖(R * K * R) i j‖ ≤ 2 * ε₀ := by
    rw [hR_mul_entry K i j]
    have hsplit : r * K i j * r = r * (K i j * r - r * K i j) + (1 - e) * K i j := by
      calc r * K i j * r = r * (K i j * r - r * K i j) + (r * r) * K i j := by noncomm_ring
        _ = r * (K i j * r - r * K i j) + (1 - e) * K i j := by rw [hr_sq]
    have hcomm : ‖r * K i j - K i j * r‖ < ε₀ :=
      heSqrt1 (K i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    have hleft : ‖(1 - e) * K i j‖ < ε₀ :=
      heF ⟨K i j, hK_mem i j⟩ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    have h1 : ‖r * (K i j * r - r * K i j)‖ < ε₀ := by
      calc ‖r * (K i j * r - r * K i j)‖ ≤ ‖r‖ * ‖K i j * r - r * K i j‖ := norm_mul_le _ _
        _ ≤ 1 * ‖r * K i j - K i j * r‖ := by
            rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hr_norm (norm_nonneg _)
        _ = ‖r * K i j - K i j * r‖ := one_mul _
        _ < ε₀ := hcomm
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  let η : ℝ := ((d + 1 : ℕ) : ℝ) * (2 * ε₀)
  have hη_pos : 0 < η := by positivity
  have hRKR_le : R * K * R ≤ η • (1 : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B) :=
    selfAdjoint_cstarMatrix_le_smul_one_of_entry_norm_le hRKR_sa (by positivity) hRKR_entry
  have hRT_nn : 0 ≤ R * Ttilde * R := by
    simpa [hR_sa] using conjugate_nonneg_cstar hTtilde_nn R
  have hRT_eq : R * Ttilde * R = R * Tb * R + R * K * R := by
    have : Ttilde = Tb + K := by dsimp [K]; abel
    rw [this]; noncomm_ring
  have hsum1 : 0 ≤ R * Tb * R + η • (1 : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B) := by
    have h := add_nonneg (hRT_eq ▸ hRT_nn) (sub_nonneg.mpr hRKR_le)
    convert h using 1; abel
  let Ediag : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ e)
  have hEdiag_nn : 0 ≤ Ediag := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
    have hsum : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), star (v i) * Ediag i j * v j) =
        ∑ i : Fin (d + 1), star (v i) * e * v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [Ediag]
      · intro j _ hji; simp [Ediag, hji.symm]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    rw [hsum]
    exact Finset.sum_nonneg fun i _ ↦ conjugate_nonneg_cstar he0 (v i)
  let c : Fin d → B := fun k ↦ ((1 + η)⁻¹ : ℝ) • (r * b k * r)
  have hc_nn : 0 ≤ blockToeplitzMatrix c := by
    have htot : 0 ≤ ((1 + η)⁻¹ : ℝ) • (R * Tb * R + Ediag +
        η • (1 : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) B)) :=
      smul_nonneg (inv_nonneg.mpr (by positivity))
        (add_nonneg (add_nonneg hsum1 hEdiag_nn) le_rfl |> fun h ↦ by
          convert add_nonneg hsum1 hEdiag_nn using 1; abel)
    convert htot using 1
    ext i j
    rw [CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.add_apply,
      CStarMatrix.smul_apply, hR_mul_entry Tb i j]
    dsimp only [Tb]
    rcases lt_trichotomy j.val i.val with h | h | h
    · have hne : i ≠ j := fun heq ↦ by omega
      rw [blockToeplitzMatrix_apply_gt c h, blockToeplitzMatrix_apply_gt b h]
      simp [c, Ediag, hne]
    · have hij : i = j := Fin.ext h.symm
      subst hij
      simp only [blockToeplitzMatrix_apply_diag, mul_one, hr_sq, Ediag, CStarMatrix.ofMatrix_apply,
        Matrix.diagonal_apply_eq, CStarMatrix.one_apply_eq]
      rw [sub_add_cancel, show (1 : B) + η • (1 : B) = (1 + η) • (1 : B) by
        rw [add_smul, one_smul], smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    · have hne : i ≠ j := fun heq ↦ by omega
      rw [blockToeplitzMatrix_apply_lt c h, blockToeplitzMatrix_apply_lt b h]
      simp only [c, Ediag, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply_ne _ hne,
        CStarMatrix.one_apply_ne hne, smul_zero, add_zero, star_smul, star_trivial, star_mul,
        hr_sa.star_eq, mul_assoc]
  obtain ⟨ψ, hψ_ucp, hψ_val⟩ := exists_ucp_fejerRieszOpSys_of_nonneg_blockToeplitz c hc_nn
  refine ⟨ψ, hψ_ucp, fun k ↦ ?_⟩
  rw [hψ_val k]
  have hπc : π (c k) = (((1 + η)⁻¹ : ℝ) : ℂ) • q k := by
    change π (((1 + η)⁻¹ : ℝ) • (r * b k * r)) = _
    rw [← Complex.coe_smul, map_smul, map_mul, map_mul, hπr, hπb k, one_mul, mul_one]
  rw [hπc]
  have hsub : (((1 + η)⁻¹ : ℝ) : ℂ) • q k - q k =
      (((-(η / (1 + η)) : ℝ) : ℂ)) • q k := by
    conv_lhs => rhs; rw [← one_smul_quotient_fr I (q k)]
    rw [← sub_smul_quotient_fr I]
    congr 1
    have hne : (1 + η : ℝ) ≠ 0 := by positivity
    exact_mod_cast (show (1 + η)⁻¹ - 1 = -(η / (1 + η)) by field_simp [hne]; ring)
  rw [hsub]
  have hnorm_smul : ‖(((-(η / (1 + η)) : ℝ) : ℂ)) • q k‖ ≤ (η / (1 + η)) * ‖q k‖ := by
    refine (norm_smul_quotient_le_fr I _ _).trans_eq ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hη_pos.le (by positivity))]
  have hη_eq : η = δ / Mq := by
    dsimp only [η, ε₀]
    have h1 : ((d + 1 : ℕ) : ℝ) = (d + 1 : ℝ) := by push_cast; rfl
    rw [h1]
    have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hd1, hMq_pos.ne']
  calc ‖(((-(η / (1 + η)) : ℝ) : ℂ)) • q k‖
      ≤ (η / (1 + η)) * ‖q k‖ := hnorm_smul
    _ ≤ η * ‖q k‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact div_le_self hη_pos.le (by linarith)
    _ < η * Mq := mul_lt_mul_of_pos_left (hMq_ge k) hη_pos
    _ = δ := by rw [hη_eq, div_mul_cancel₀ _ hMq_pos.ne']

/-- **Lifting property of the Fejér–Riesz operator system $C(S^1)_{(d)}$ (Kavruk 2014)**:
for every `d : ℕ` and every target $C^*$-algebra universe `v`, `fejerRieszOpSys d` satisfies
`Submodule.HasLiftingProperty`. -/
theorem hasLiftingProperty_fejerRieszOpSys.{v} (d : ℕ) :
    (fejerRieszOpSys d).HasLiftingProperty.{0, v} (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro B _ _ _ I _ _ _ φ hφ
  let S := fejerRieszOpSys d
  let hS := Submodule.isOperatorSystem_opSysOfTuple (circlePowerTuple d)
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_opSysOfTuple _
  have : ProperSpace S := FiniteDimensional.proper_rclike ℂ S
  have : TopologicalSpace.SeparableSpace S := inferInstance
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  have happrox : ∀ (F : Finset S) {ε : ℝ}, 0 < ε →
      ∃ ψ : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S ψ ∧ ψ ⟨1, hS.one_mem⟩ = 1 ∧
        ∀ x ∈ F, ‖π (ψ x) - φ x‖ < ε := by
    intro F ε hε
    have hex (x : S) : ∃ (c₀ : ℂ) (c₁ c₂ : Fin d → ℂ),
        (x : C(Circle, ℂ)) = c₀ • 1 + ∑ k, c₁ k • circlePowerTuple d k +
          ∑ k, c₂ k • star (circlePowerTuple d k) :=
      Submodule.mem_opSysOfTuple_iff_exists_comb.mp x.2
    choose c₀ c₁ c₂ hc using hex
    let weight (x : S) : ℝ := ∑ k : Fin d, (‖c₁ x k‖ + ‖c₂ x k‖)
    let M : ℝ := (F.sup fun x ↦ ⟨weight x, Finset.sum_nonneg fun k _ ↦ by positivity⟩ : NNReal) + 1
    have hM_pos : 0 < M := by positivity
    have hM_ge (x : S) (hx : x ∈ F) : weight x < M := by
      have hle : weight x ≤
          (F.sup fun y ↦ ⟨weight y, Finset.sum_nonneg fun k _ ↦ by positivity⟩ : NNReal) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y ↦
          (⟨weight y, Finset.sum_nonneg fun k _ ↦ by positivity⟩ : NNReal)) hx)
      linarith
    obtain ⟨ψ, hψ_ucp, hψ_close⟩ := exists_approx_ucp_fejerRiesz I φ hφ (div_pos hε hM_pos)
    refine ⟨ψ, hψ_ucp.2, hψ_ucp.1, fun x hx ↦ ?_⟩
    have hx_eq : x = c₀ x • ⟨1, hS.one_mem⟩ +
        ∑ k : Fin d, c₁ x k • ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩ +
        ∑ k : Fin d, c₂ x k •
          ⟨star (circlePowerTuple d k), Submodule.star_apply_mem_opSysOfTuple _ k⟩ :=
      Subtype.ext (by simpa using hc x)
    have h1 : π (ψ ⟨1, hS.one_mem⟩) = φ ⟨1, hS.one_mem⟩ := by
      rw [hψ_ucp.map_one, map_one]; exact hφ.map_one.symm
    have hstar (k : Fin d) :
        π (ψ ⟨star (circlePowerTuple d k), Submodule.star_apply_mem_opSysOfTuple _ k⟩) -
          φ ⟨star (circlePowerTuple d k), Submodule.star_apply_mem_opSysOfTuple _ k⟩ =
        star (π (ψ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) -
          φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) := by
      rw [star_sub, ← map_star π]
      refine congrArg₂ (· - ·)
        (congrArg π (hψ_ucp.map_star (Submodule.apply_mem_opSysOfTuple _ k)))
        (hφ.map_star (Submodule.apply_mem_opSysOfTuple _ k))
    have hdiff : π (ψ x) - φ x =
        ∑ k : Fin d, c₁ x k • (π (ψ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) -
          φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) +
        ∑ k : Fin d, c₂ x k • star (π (ψ ⟨circlePowerTuple d k,
          Submodule.apply_mem_opSysOfTuple _ k⟩) -
          φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) := by
      conv_lhs => rw [hx_eq]
      simp only [map_add, map_sum]
      have hterm0 : π (ψ (c₀ x • ⟨1, hS.one_mem⟩)) - φ (c₀ x • ⟨1, hS.one_mem⟩) = 0 := by
        rw [map_smul, map_smul, map_smul, h1, sub_self]
      have hterm1 : (∑ k : Fin d, π (ψ (c₁ x k •
            ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩))) -
          (∑ k : Fin d, φ (c₁ x k •
            ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩)) =
          ∑ k : Fin d, c₁ x k • (π (ψ ⟨circlePowerTuple d k,
            Submodule.apply_mem_opSysOfTuple _ k⟩) -
            φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, map_smul, map_smul, smul_sub_quotient_fr I]
      have hterm2 : (∑ k : Fin d, π (ψ (c₂ x k •
            ⟨star (circlePowerTuple d k), Submodule.star_apply_mem_opSysOfTuple _ k⟩))) -
          (∑ k : Fin d, φ (c₂ x k •
            ⟨star (circlePowerTuple d k), Submodule.star_apply_mem_opSysOfTuple _ k⟩)) =
          ∑ k : Fin d, c₂ x k • star (π (ψ ⟨circlePowerTuple d k,
            Submodule.apply_mem_opSysOfTuple _ k⟩) -
            φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, map_smul, map_smul, ← smul_sub_quotient_fr I, hstar k]
      have halg (a₁ a₂ a₃ b₁ b₂ b₃ : B ⧸ I) :
          (a₁ + a₂ + a₃) - (b₁ + b₂ + b₃) = (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) := by abel
      rw [halg, hterm0, zero_add, hterm1, hterm2]
    rw [hdiff]
    calc ‖∑ k : Fin d, c₁ x k • (π (ψ ⟨circlePowerTuple d k,
              Submodule.apply_mem_opSysOfTuple _ k⟩) -
            φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩) +
          ∑ k : Fin d, c₂ x k • star (π (ψ ⟨circlePowerTuple d k,
              Submodule.apply_mem_opSysOfTuple _ k⟩) -
            φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩)‖
        ≤ ‖∑ k : Fin d, c₁ x k • (π (ψ ⟨circlePowerTuple d k,
              Submodule.apply_mem_opSysOfTuple _ k⟩) -
            φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩)‖ +
          ‖∑ k : Fin d, c₂ x k • star (π (ψ ⟨circlePowerTuple d k,
              Submodule.apply_mem_opSysOfTuple _ k⟩) -
            φ ⟨circlePowerTuple d k, Submodule.apply_mem_opSysOfTuple _ k⟩)‖ := norm_add_le _ _
      _ ≤ (∑ k : Fin d, ‖c₁ x k‖ * (ε / M)) + (∑ k : Fin d, ‖c₂ x k‖ * (ε / M)) := by
          refine add_le_add
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
          · exact (norm_smul_quotient_le_fr I _ _).trans
              (mul_le_mul_of_nonneg_left (hψ_close k).le (norm_nonneg _))
          · refine (norm_smul_quotient_le_fr I _ _).trans ?_
            rw [norm_star]
            exact mul_le_mul_of_nonneg_left (hψ_close k).le (norm_nonneg _)
      _ = weight x * (ε / M) := by
          rw [← Finset.sum_add_distrib]
          simp only [weight, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ < M * (ε / M) := mul_lt_mul_of_pos_right (hM_ge x hx) (div_pos hε hM_pos)
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  obtain ⟨Ψ, hΨ_cp, hΨ1, hΨ_lift⟩ :=
    Submodule.exists_ucp_lift_of_pointNorm_limit S hS I φ hφ.2 hφ.1 happrox
  exact ⟨Ψ, ⟨hΨ1, hΨ_cp⟩, hΨ_lift⟩

end FejerRieszLifting

end CStarAlgebra

end
