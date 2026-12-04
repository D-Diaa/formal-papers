module

public import PaperLib.Analysis.CStarAlgebra.MatrixRadonNikodym
public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Arveson's Extreme-Point Characterization for Unital Matrix CP Maps

This module establishes Arveson's criterion characterizing the extreme points of the compact convex
set `ucpSpace A k` of unital matrix-valued completely positive maps on a unital complex
$C^*$-algebra `A`:

* `CStarAlgebra.mem_extremePoints_ucpSpace_iff`: for `k > 0`, `φ ∈ ucpSpace A k` is an extreme
  point of `ucpSpace A k` if and only if the compression map
  `T ↦ (⟪v_i, T v_j⟫)_{i,j}` on the commutant `(minDilationRep (mem_ucpSpace_iff.mp hφ).1)(A)'`
  is injective;
* `CStarAlgebra.mem_extremePoints_ucpSpace_of_isIrreducible`: irreducibility of the minimal
  dilation representation implies extremality in `ucpSpace A k`;
* `CStarAlgebra.mem_extremePoints_ucpSpace_one_iff_isIrreducible`: for `k = 1`, extremality in
  `ucpSpace A 1` is equivalent to irreducibility of the minimal dilation representation (Segal's
  pure-state criterion);
* `CStarAlgebra.exists_extremePoint_ucpSpace_not_isIrreducible`: for `k = 2` on `A = ℂ`, the
  diagonal map `id ⊗ I_2` is an extreme point of `ucpSpace ℂ 2` whose minimal dilation
  representation is reducible.

All results are proved under standard Lean axioms.

## Main declarations

* `CStarAlgebra.mem_extremePoints_ucpSpace_iff`: Arveson's extreme-point characterization on
  `ucpSpace A k` (`k > 0`).
* `CStarAlgebra.mem_extremePoints_ucpSpace_of_isIrreducible`: irreducible minimal dilation implies
  extremality.
* `CStarAlgebra.mem_extremePoints_ucpSpace_one_iff_isIrreducible`: equivalence of extremality and
  irreducibility for `k = 1`.
* `CStarAlgebra.exists_extremePoint_ucpSpace_not_isIrreducible`: sharpness witness for `k = 2` on
  `A = ℂ`.
-/

open Set
open scoped ComplexOrder InnerProductSpace Matrix

public section

namespace CStarAlgebra

universe u

/-! ### Section 1: Arveson's Extreme-Point Criterion -/

section ArvesonExtreme

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma smul_mem_cpCone_of_nonneg {k : ℕ} {r : ℝ} (hr : 0 ≤ r) {φ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) : r • φ ∈ cpCone A k := by
  rw [mem_cpCone_iff] at hφ ⊢
  rcases hφ with ⟨ψ, rfl⟩
  let ψ' : A →CP CStarMatrix (Fin k) (Fin k) ℂ :=
    { toLinearMap := (r : ℂ) • ψ.toLinearMap
      map_cstarMatrix_nonneg' := fun n M hM ↦ by
        have heq : M.map ((r : ℂ) • ψ.toLinearMap) = (r : ℂ) • (M.map ψ) := by ext i j; rfl
        rw [heq, CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
        have hsum : ∑ i, ∑ j, star (x i) * ((r : ℂ) • M.map ψ) i j * x j =
            r • ∑ i, ∑ j, star (x i) * (M.map ψ) i j * x j := by
          simp only [CStarMatrix.smul_apply, ← Complex.coe_algebraMap, algebraMap_smul,
            mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
        rw [hsum]
        exact smul_nonneg hr
          ((CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (ψ.map_cstarMatrix_nonneg M hM)) x) }
  refine ⟨ψ', weakMatrixMap_ext fun x i j ↦ ?_⟩
  rw [ofWeakMatrixMap_real_smul, ofWeakMatrixMap_toWeakMatrixMap,
    ofWeakMatrixMap_toWeakMatrixMap]
  have heq : ψ'.toContinuousLinearMap = r • ψ.toContinuousLinearMap := by
    ext y a b
    change ((r : ℂ) • ψ y) a b = (r • ψ y) a b
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  rw [heq]

private lemma one_add_nonneg_of_isSelfAdjoint_norm_le_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
    (hR_sa : IsSelfAdjoint R) (hR_norm : ‖R‖ ≤ 1) :
    (0 : H →L[ℂ] H) ≤ 1 + R := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  have h1R_sa : IsSelfAdjoint (1 + R) := (IsSelfAdjoint.one (H →L[ℂ] H)).add hR_sa
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h1R_sa, fun x ↦ ?_⟩
  have hR_sym : (R : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR_sa
  have him : Complex.im ⟪R x, x⟫_ℂ = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact (hR_sym x x).symm)
  have hre : -(‖x‖ ^ 2) ≤ Complex.re ⟪R x, x⟫_ℂ := by
    have habs : |Complex.re ⟪R x, x⟫_ℂ| ≤ ‖x‖ ^ 2 :=
      calc |Complex.re ⟪R x, x⟫_ℂ| ≤ ‖⟪R x, x⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖R x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖R‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (R.le_opNorm x) (norm_nonneg x)
        _ ≤ (1 * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg x)) (norm_nonneg x)
        _ = ‖x‖ ^ 2 := by ring
    exact (abs_le.mp habs).1
  rw [add_apply, one_apply_eq_self, inner_add_left,
    inner_self_eq_norm_sq_to_K, Complex.le_def]
  have hsq : (RCLike.ofReal (K := ℂ) ‖x‖) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsq]
  simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.zero_im, Complex.add_im,
    Complex.ofReal_im, zero_add]
  exact ⟨by linarith, him.symm⟩

private lemma inner_minDilationTuple_self {k : ℕ} {φ : WeakMatrixMap A k}
    (hφ : φ ∈ ucpSpace A k) (i j : Fin k) :
    ⟪minDilationTuple (mem_ucpSpace_iff.mp hφ).1 i,
        minDilationTuple (mem_ucpSpace_iff.mp hφ).1 j⟫_ℂ =
      (1 : CStarMatrix (Fin k) (Fin k) ℂ) i j := by
  have hφ1 := (mem_ucpSpace_iff.mp hφ).1
  have h1 := repType_apply_entry (minDilationRep hφ1) (minDilationTuple hφ1) 1 i j
  have hrep1 : minDilationRep hφ1 (1 : A) = 1 := map_one _
  rw [repType_minDilation hφ1, (mem_ucpSpace_iff.mp hφ).2, hrep1, one_apply_eq_self] at h1
  exact h1.symm

private lemma repType_finDiagOp_mem_ucpSpace_of_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hv1 : ∀ i j : Fin k, ⟪v i, v j⟫_ℂ = (1 : CStarMatrix (Fin k) (Fin k) ℂ) i j)
    {B R : H →L[ℂ] H} (hB_pos : 0 ≤ B) (hB_sq : B ^ 2 = 1 + R)
    (hRzero : ∀ i j : Fin k, ⟪v i, R (v j)⟫_ℂ = 0) :
    repType π (StarAlgHom.finDiagOp k B v) ∈ ucpSpace A k := by
  refine mem_ucpSpace_iff.mpr ⟨repType_mem_cpCone _ _, ?_⟩
  have hB_adj : B.adjoint = B := (IsSelfAdjoint.of_nonneg hB_pos).adjoint_eq
  have hπ1 : π (1 : A) = 1 := map_one _
  ext i j
  change (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap
    (repType π (StarAlgHom.finDiagOp k B v)) 1)) i j =
    (1 : CStarMatrix (Fin k) (Fin k) ℂ) i j
  rw [repType_apply_entry, StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply,
    hπ1, one_apply_eq_self, ← ContinuousLinearMap.adjoint_inner_right, hB_adj]
  change ⟪v i, (B ^ 2) (v j)⟫_ℂ = _
  rw [hB_sq, add_apply, one_apply_eq_self, inner_add_right, hRzero i j, add_zero]
  exact hv1 i j

private lemma repType_finDiagOp_midpoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) {B₁ B₂ R : H →L[ℂ] H}
    (hB₁_comm : B₁ ∈ π.toNonUnitalStarAlgHom.commutant)
    (hB₂_comm : B₂ ∈ π.toNonUnitalStarAlgHom.commutant)
    (hB₁_pos : 0 ≤ B₁) (hB₂_pos : 0 ≤ B₂)
    (hB₁_sq : B₁ ^ 2 = 1 + R) (hB₂_sq : B₂ ^ 2 = 1 - R) :
    (1 / 2 : ℝ) • repType π (StarAlgHom.finDiagOp k B₁ v) +
      (1 / 2 : ℝ) • repType π (StarAlgHom.finDiagOp k B₂ v) = repType π v := by
  have hB₁_adj : B₁.adjoint = B₁ := (IsSelfAdjoint.of_nonneg hB₁_pos).adjoint_eq
  have hB₂_adj : B₂.adjoint = B₂ := (IsSelfAdjoint.of_nonneg hB₂_pos).adjoint_eq
  apply weakMatrixMap_ext; intro a i j
  have hsmul : ∀ (ψ : WeakMatrixMap A k),
      (CStarMatrix.ofMatrix.symm ((1 / 2 : ℝ) • ofWeakMatrixMap ψ a)) i j =
        (1 / 2 : ℂ) * (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ a)) i j := fun ψ ↦ by
    rw [← algebraMap_smul ℂ (1 / 2 : ℝ), Complex.coe_algebraMap]
    change (((1 / 2 : ℝ) : ℂ) • ofWeakMatrixMap ψ a) i j = _
    rw [CStarMatrix.smul_apply]
    push_cast; rfl
  have heval : (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap
      ((1 / 2 : ℝ) • repType π (StarAlgHom.finDiagOp k B₁ v) +
        (1 / 2 : ℝ) • repType π (StarAlgHom.finDiagOp k B₂ v)) a)) i j =
      (1 / 2 : ℂ) * (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap
        (repType π (StarAlgHom.finDiagOp k B₁ v)) a)) i j +
      (1 / 2 : ℂ) * (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap
        (repType π (StarAlgHom.finDiagOp k B₂ v)) a)) i j := by
    rw [map_add, ofWeakMatrixMap_real_smul, ofWeakMatrixMap_real_smul, add_apply]
    change (CStarMatrix.ofMatrix.symm ((1 / 2 : ℝ) • ofWeakMatrixMap _ a)) i j +
        (CStarMatrix.ofMatrix.symm ((1 / 2 : ℝ) • ofWeakMatrixMap _ a)) i j = _
    rw [hsmul, hsmul]
  rw [heval, repType_apply_entry, repType_apply_entry, StarAlgHom.finDiagOp_apply,
    StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply]
  have h1 : ⟪B₁ (v i), π a (B₁ (v j))⟫_ℂ = ⟪v i, (1 + R) (π a (v j))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hB₁_adj]
    have hc : π a (B₁ (v j)) = B₁ (π a (v j)) :=
      (DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hB₁_comm) a) (v j)).symm
    change ⟪v i, B₁ (π a (B₁ (v j)))⟫_ℂ = _
    rw [hc]
    change ⟪v i, (B₁ ^ 2) (π a (v j))⟫_ℂ = _
    rw [hB₁_sq]
  have h2 : ⟪B₂ (v i), π a (B₂ (v j))⟫_ℂ = ⟪v i, (1 - R) (π a (v j))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hB₂_adj]
    have hc : π a (B₂ (v j)) = B₂ (π a (v j)) :=
      (DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hB₂_comm) a) (v j)).symm
    change ⟪v i, B₂ (π a (B₂ (v j)))⟫_ℂ = _
    rw [hc]
    change ⟪v i, (B₂ ^ 2) (π a (v j))⟫_ℂ = _
    rw [hB₂_sq]
  rw [h1, h2]
  simp only [add_apply, sub_apply, one_apply_eq_self, inner_add_right, inner_sub_right]
  rw [← repType_apply_entry π v]
  ring

private lemma extreme_selfAdjoint_eq_zero {k : ℕ} (hk : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k) (hφ_ext : φ ∈ extremePoints ℝ (ucpSpace A k))
    {S : minDilationSpace (mem_ucpSpace_iff.mp hφ).1 →L[ℂ]
      minDilationSpace (mem_ucpSpace_iff.mp hφ).1}
    (hScomm : S ∈ (minDilationRep (mem_ucpSpace_iff.mp hφ).1).toNonUnitalStarAlgHom.commutant)
    (hSsa : IsSelfAdjoint S)
    (hSzero : ∀ i j : Fin k,
      ⟪minDilationTuple (mem_ucpSpace_iff.mp hφ).1 i,
        S (minDilationTuple (mem_ucpSpace_iff.mp hφ).1 j)⟫_ℂ = 0) :
    S = 0 := by
  have hφ1 := (mem_ucpSpace_iff.mp hφ).1
  let c : ℝ := 2 * ‖S‖ + 1
  have hc_pos : 0 < c := by positivity
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let R : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1 := ((c : ℂ)⁻¹) • S
  have hRcomm : R ∈ (minDilationRep hφ1).toNonUnitalStarAlgHom.commutant :=
    SMulMemClass.smul_mem _ hScomm
  have hRsa : IsSelfAdjoint R := by
    have hci : IsSelfAdjoint ((c : ℂ)⁻¹) := by simp [IsSelfAdjoint]
    exact IsSelfAdjoint.smul hci hSsa
  have hRnorm : ‖R‖ ≤ 1 := by
    dsimp only [R]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      inv_mul_le_iff₀ hc_pos]
    dsimp only [c]; linarith [norm_nonneg S]
  have hRzero : ∀ i j : Fin k, ⟪minDilationTuple hφ1 i, R (minDilationTuple hφ1 j)⟫_ℂ = 0 :=
    fun i j ↦ by
      dsimp only [R]
      rw [smul_apply, inner_smul_right, hSzero i j, mul_zero]
  have hpos_add : (0 : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1) ≤ 1 + R :=
    one_add_nonneg_of_isSelfAdjoint_norm_le_one hRsa hRnorm
  have hpos_sub : (0 : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1) ≤ 1 - R := by
    rw [sub_eq_add_neg]
    exact one_add_nonneg_of_isSelfAdjoint_norm_le_one hRsa.neg (by simpa using hRnorm)
  let B₁ : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1 := CFC.sqrt (1 + R)
  let B₂ : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1 := CFC.sqrt (1 - R)
  have hB₁_comm : B₁ ∈ (minDilationRep hφ1).toNonUnitalStarAlgHom.commutant :=
    StarAlgHom.cfc_sqrt_mem_commutant (add_mem (one_mem _) hRcomm)
  have hB₂_comm : B₂ ∈ (minDilationRep hφ1).toNonUnitalStarAlgHom.commutant :=
    StarAlgHom.cfc_sqrt_mem_commutant (sub_mem (one_mem _) hRcomm)
  have hB₁_pos : 0 ≤ B₁ := CFC.sqrt_nonneg (1 + R)
  have hB₂_pos : 0 ≤ B₂ := CFC.sqrt_nonneg (1 - R)
  have hB₁_sq : B₁ ^ 2 = 1 + R := CFC.sq_sqrt (1 + R)
  have hB₂_sq : B₂ ^ 2 = 1 - R := CFC.sq_sqrt (1 - R)
  have hv1 : ∀ i j : Fin k, ⟪minDilationTuple hφ1 i, minDilationTuple hφ1 j⟫_ℂ =
      (1 : CStarMatrix (Fin k) (Fin k) ℂ) i j := inner_minDilationTuple_self hφ
  have hφ₁_ucp := repType_finDiagOp_mem_ucpSpace_of_sq_eq (minDilationRep hφ1)
    (minDilationTuple hφ1) hv1 hB₁_pos hB₁_sq hRzero
  have hφ₂_ucp := repType_finDiagOp_mem_ucpSpace_of_sq_eq (minDilationRep hφ1)
    (minDilationTuple hφ1) hv1 hB₂_pos (R := -R)
    (by rw [← sub_eq_add_neg]; exact hB₂_sq)
    (fun i j ↦ by rw [neg_apply, inner_neg_right, hRzero i j, neg_zero])
  have hcomb : (1 / 2 : ℝ) • repType (minDilationRep hφ1)
        (StarAlgHom.finDiagOp k B₁ (minDilationTuple hφ1)) +
      (1 / 2 : ℝ) • repType (minDilationRep hφ1)
        (StarAlgHom.finDiagOp k B₂ (minDilationTuple hφ1)) = φ := by
    rw [repType_finDiagOp_midpoint_eq (minDilationRep hφ1) (minDilationTuple hφ1)
      hB₁_comm hB₂_comm hB₁_pos hB₂_pos hB₁_sq hB₂_sq, repType_minDilation hφ1]
  have hφ₁_eq : repType (minDilationRep hφ1)
      (StarAlgHom.finDiagOp k B₁ (minDilationTuple hφ1)) = φ :=
    hφ_ext.2 hφ₁_ucp hφ₂_ucp ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hcomb⟩
  have hrep_eq : repType (minDilationRep hφ1) (StarAlgHom.finDiagOp k B₁ (minDilationTuple hφ1)) =
      repType (minDilationRep hφ1) (StarAlgHom.finDiagOp k 1 (minDilationTuple hφ1)) := by
    rw [StarAlgHom.finDiagOp_one, one_apply_eq_self, repType_minDilation hφ1]; exact hφ₁_eq
  have hB₁_one : B₁ = 1 :=
    cpRadonNikodym_unique hk (minDilationRep hφ1) (minDilationTuple hφ1)
      (isCyclicSet_minDilation hφ1) hB₁_comm hB₁_pos (one_mem _) zero_le_one hrep_eq
  have hR_zero : R = 0 := by
    have hsq : (1 : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1) + R = 1 := by
      rw [← hB₁_sq, hB₁_one, one_pow]
    exact add_left_cancel (hsq.trans (add_zero 1).symm)
  have hS_eq : S = (c : ℂ) • R := by
    dsimp only [R]; rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  rw [hS_eq, hR_zero, smul_zero]

private lemma mem_extremePoints_ucpSpace_of_inner_inj {k : ℕ} (hk : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k)
    (hinj : ∀ T : minDilationSpace (mem_ucpSpace_iff.mp hφ).1 →L[ℂ]
        minDilationSpace (mem_ucpSpace_iff.mp hφ).1,
      T ∈ (minDilationRep (mem_ucpSpace_iff.mp hφ).1).toNonUnitalStarAlgHom.commutant →
      (∀ i j : Fin k,
        ⟪minDilationTuple (mem_ucpSpace_iff.mp hφ).1 i,
          T (minDilationTuple (mem_ucpSpace_iff.mp hφ).1 j)⟫_ℂ = 0) →
      T = 0) :
    φ ∈ extremePoints ℝ (ucpSpace A k) := by
  have hφ1 := (mem_ucpSpace_iff.mp hφ).1
  refine ⟨hφ, fun φ₁ hφ₁ φ₂ hφ₂ ⟨u, w, hu, hw, _, hcomb⟩ ↦ ?_⟩
  have hle : CPLe φ₁ (u⁻¹ • repType (minDilationRep hφ1) (minDilationTuple hφ1)) := by
    rw [repType_minDilation hφ1, cpLe_iff]
    have hdiff : u⁻¹ • φ - φ₁ = (u⁻¹ * w) • φ₂ := by
      rw [← hcomb, smul_add, smul_smul, inv_mul_cancel₀ hu.ne', one_smul,
        add_sub_cancel_left, smul_smul]
    rw [hdiff]
    exact smul_mem_cpCone_of_nonneg (mul_nonneg (inv_nonneg.mpr hu.le) hw.le)
      (mem_ucpSpace_iff.mp hφ₂).1
  obtain ⟨T, hTcomm, hTpos, _, hTrep⟩ :=
    (cpLe_smul_iff_exists_commutant_sq hk (minDilationRep hφ1) (minDilationTuple hφ1)
      (isCyclicSet_minDilation hφ1) (inv_pos.mpr hu) φ₁ (mem_ucpSpace_iff.mp hφ₁).1).mp hle
  have hTadj : T.adjoint = T := (IsSelfAdjoint.of_nonneg hTpos).adjoint_eq
  have hDcomm : T ^ 2 - 1 ∈ (minDilationRep hφ1).toNonUnitalStarAlgHom.commutant :=
    sub_mem (pow_mem hTcomm 2) (one_mem _)
  have hDzero : ∀ i j : Fin k,
      ⟪minDilationTuple hφ1 i,
        (T ^ 2 - (1 : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1))
          (minDilationTuple hφ1 j)⟫_ℂ = 0 := fun i j ↦ by
    change ⟪minDilationTuple hφ1 i,
      (T ^ 2) (minDilationTuple hφ1 j) - minDilationTuple hφ1 j⟫_ℂ = 0
    rw [inner_sub_right]
    have h1 : ⟪minDilationTuple hφ1 i, (T ^ 2) (minDilationTuple hφ1 j)⟫_ℂ =
        (1 : CStarMatrix (Fin k) (Fin k) ℂ) i j := by
      have hr := repType_apply_entry (minDilationRep hφ1)
        (StarAlgHom.finDiagOp k T (minDilationTuple hφ1)) 1 i j
      have hrep1 : minDilationRep hφ1 (1 : A) = 1 := map_one _
      rw [hTrep, (mem_ucpSpace_iff.mp hφ₁).2, hrep1, one_apply_eq_self,
        StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply,
        ← ContinuousLinearMap.adjoint_inner_right, hTadj] at hr
      exact hr.symm
    rw [h1, inner_minDilationTuple_self hφ i j, sub_self]
  have hTsq : T ^ 2 = 1 := sub_eq_zero.mp (hinj (T ^ 2 - 1) hDcomm hDzero)
  rw [← hTrep]
  apply weakMatrixMap_ext; intro a i j
  rw [repType_apply_entry, StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, hTadj]
  have hc : minDilationRep hφ1 a (T (minDilationTuple hφ1 j)) =
      T (minDilationRep hφ1 a (minDilationTuple hφ1 j)) :=
    (DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hTcomm) a)
      (minDilationTuple hφ1 j)).symm
  change ⟪minDilationTuple hφ1 i, T (minDilationRep hφ1 a (T (minDilationTuple hφ1 j)))⟫_ℂ = _
  rw [hc]
  change ⟪minDilationTuple hφ1 i, (T ^ 2) (minDilationRep hφ1 a (minDilationTuple hφ1 j))⟫_ℂ = _
  rw [hTsq, one_apply_eq_self, ← repType_apply_entry (minDilationRep hφ1) (minDilationTuple hφ1),
    repType_minDilation hφ1]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma commutant_eq_zero_of_selfAdjoint_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hself : ∀ S : H →L[ℂ] H, S ∈ π.toNonUnitalStarAlgHom.commutant →
      IsSelfAdjoint S → (∀ i j : Fin k, ⟪v i, S (v j)⟫_ℂ = 0) → S = 0)
    {T : H →L[ℂ] H} (hTcomm : T ∈ π.toNonUnitalStarAlgHom.commutant)
    (hTzero : ∀ i j : Fin k, ⟪v i, T (v j)⟫_ℂ = 0) :
    T = 0 := by
  have hTadj_comm : T.adjoint ∈ π.toNonUnitalStarAlgHom.commutant := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact star_mem hTcomm
  have hTadj_zero : ∀ i j : Fin k, ⟪v i, T.adjoint (v j)⟫_ℂ = 0 := fun i j ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint,
      ← inner_conj_symm, hTzero j i, map_zero]
  let T₁ : H →L[ℂ] H := (1 / 2 : ℂ) • (T + T.adjoint)
  let T₂ : H →L[ℂ] H := (-(Complex.I / 2) : ℂ) • (T - T.adjoint)
  have hT₁_sa : IsSelfAdjoint T₁ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    dsimp only [T₁]
    rw [map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
    congr 1; simp [map_ofNat]
  have hT₂_sa : IsSelfAdjoint T₂ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    dsimp only [T₂]
    rw [map_smulₛₗ, map_sub, ContinuousLinearMap.adjoint_adjoint]
    have hc : (starRingEnd ℂ) (-(Complex.I / 2)) = Complex.I / 2 := by simp [map_ofNat]; ring
    rw [hc, ← neg_sub T T.adjoint, smul_neg, ← neg_smul]
  have hT₁_comm : T₁ ∈ π.toNonUnitalStarAlgHom.commutant :=
    SMulMemClass.smul_mem _ (add_mem hTcomm hTadj_comm)
  have hT₂_comm : T₂ ∈ π.toNonUnitalStarAlgHom.commutant :=
    SMulMemClass.smul_mem _ (sub_mem hTcomm hTadj_comm)
  have hT₁_zero : ∀ i j : Fin k, ⟪v i, T₁ (v j)⟫_ℂ = 0 := fun i j ↦ by
    dsimp only [T₁]
    rw [smul_apply, add_apply, inner_smul_right, inner_add_right, hTzero i j, hTadj_zero i j,
      add_zero, mul_zero]
  have hT₂_zero : ∀ i j : Fin k, ⟪v i, T₂ (v j)⟫_ℂ = 0 := fun i j ↦ by
    dsimp only [T₂]
    rw [smul_apply, sub_apply, inner_smul_right, inner_sub_right, hTzero i j, hTadj_zero i j,
      sub_zero, mul_zero]
  have h1 : T₁ = 0 := hself T₁ hT₁_comm hT₁_sa hT₁_zero
  have h2 : T₂ = 0 := hself T₂ hT₂_comm hT₂_sa hT₂_zero
  have hdecomp : T = T₁ + Complex.I • T₂ := by
    ext x
    simp only [T₁, T₂, add_apply, sub_apply, smul_apply]
    rw [smul_smul, show Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) by
      calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = -(-1) / 2 := by rw [Complex.I_mul_I]
        _ = 1 / 2 := by ring]
    rw [smul_add, smul_sub]
    calc T x = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • T x + 0 := by norm_num
      _ = ((1 / 2 : ℂ) • T x + (1 / 2 : ℂ) • T x) +
          ((1 / 2 : ℂ) • T.adjoint x - (1 / 2 : ℂ) • T.adjoint x) := by rw [add_smul, sub_self]
      _ = (1 / 2 : ℂ) • T x + (1 / 2 : ℂ) • T.adjoint x +
          ((1 / 2 : ℂ) • T x - (1 / 2 : ℂ) • T.adjoint x) := by abel
  rw [hdecomp, h1, h2, smul_zero, add_zero]

/-- **Arveson's extreme-point criterion** for `ucpSpace A k` (`k > 0`): a unital completely
positive map `φ ∈ ucpSpace A k` is an extreme point of `ucpSpace A k` if and only if every
commutant operator `T ∈ (minDilationRep (mem_ucpSpace_iff.mp hφ).1)(A)'` satisfying
`⟪v_i, T v_j⟫ = 0` for all `i, j : Fin k` is zero. -/
theorem mem_extremePoints_ucpSpace_iff {k : ℕ} (hk : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k) :
    φ ∈ extremePoints ℝ (ucpSpace A k) ↔
      ∀ T : minDilationSpace (mem_ucpSpace_iff.mp hφ).1 →L[ℂ]
          minDilationSpace (mem_ucpSpace_iff.mp hφ).1,
        T ∈ (minDilationRep (mem_ucpSpace_iff.mp hφ).1).toNonUnitalStarAlgHom.commutant →
        (∀ i j : Fin k,
          ⟪minDilationTuple (mem_ucpSpace_iff.mp hφ).1 i,
            T (minDilationTuple (mem_ucpSpace_iff.mp hφ).1 j)⟫_ℂ = 0) →
        T = 0 := by
  constructor
  · intro hφ_ext T hTcomm hTzero
    exact commutant_eq_zero_of_selfAdjoint_eq_zero _ _
      (fun S hScomm hSsa hSzero ↦
        extreme_selfAdjoint_eq_zero hk hφ hφ_ext hScomm hSsa hSzero)
      hTcomm hTzero
  · exact mem_extremePoints_ucpSpace_of_inner_inj hk hφ

end ArvesonExtreme

/-! ### Section 2: Irreducibility Consequences and Sharpness Witness -/

section IrreducibilityConsequences

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If the minimal dilation representation of `φ ∈ ucpSpace A k` (`k > 0`) is irreducible, then
`φ` is an extreme point of `ucpSpace A k`. -/
theorem mem_extremePoints_ucpSpace_of_isIrreducible {k : ℕ} (hk : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k)
    (hirr : (minDilationRep (mem_ucpSpace_iff.mp hφ).1).IsIrreducible) :
    φ ∈ extremePoints ℝ (ucpSpace A k) := by
  rw [mem_extremePoints_ucpSpace_iff hk hφ]
  intro T hTcomm hTzero
  have hφ1 := (mem_ucpSpace_iff.mp hφ).1
  have hbot : (minDilationRep hφ1).toNonUnitalStarAlgHom.commutant = ⊥ :=
    (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp
      (StarAlgHom.isIrreducible_iff.mp hirr)).2
  have hTbot : T ∈ (⊥ : VonNeumannAlgebra (minDilationSpace hφ1)) := hbot ▸ hTcomm
  rw [VonNeumannAlgebra.mem_bot] at hTbot
  obtain ⟨c, rfl⟩ := hTbot
  let i₀ : Fin k := ⟨0, hk⟩
  have h0 := hTzero i₀ i₀
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right,
    inner_minDilationTuple_self hφ i₀ i₀, CStarMatrix.one_apply_eq, mul_one] at h0
  rw [h0, map_zero]

/-- For `k = 1`, a unital completely positive map `φ ∈ ucpSpace A 1` is an extreme point of
`ucpSpace A 1` if and only if its minimal dilation representation is irreducible. -/
theorem mem_extremePoints_ucpSpace_one_iff_isIrreducible
    {φ : WeakMatrixMap A 1} (hφ : φ ∈ ucpSpace A 1) :
    φ ∈ extremePoints ℝ (ucpSpace A 1) ↔
      (minDilationRep (mem_ucpSpace_iff.mp hφ).1).IsIrreducible := by
  let hφ1 := (mem_ucpSpace_iff.mp hφ).1
  constructor
  · intro hφ_ext
    rw [StarAlgHom.isIrreducible_iff,
      NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
    refine ⟨fun h0 ↦ ?_, le_antisymm ?_ bot_le⟩
    · have h1 := inner_minDilationTuple_self hφ 0 0
      have hzero : (minDilationRep hφ1).toNonUnitalStarAlgHom 1 (minDilationTuple hφ1 0) = 0 := by
        rw [h0]; rfl
      have hone : (minDilationRep hφ1).toNonUnitalStarAlgHom 1 (minDilationTuple hφ1 0) =
          minDilationTuple hφ1 0 := by
        change (minDilationRep hφ1) 1 (minDilationTuple hφ1 0) = _
        rw [map_one, one_apply_eq_self]
      rw [hone] at hzero
      rw [hzero, inner_zero_left, CStarMatrix.one_apply_eq] at h1
      exact zero_ne_one h1
    · intro T hTcomm
      let c : ℂ := ⟪minDilationTuple hφ1 0, T (minDilationTuple hφ1 0)⟫_ℂ
      let S := T - c • (1 : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1)
      have hScomm : S ∈ (minDilationRep hφ1).toNonUnitalStarAlgHom.commutant :=
        sub_mem hTcomm (SMulMemClass.smul_mem _ (one_mem _))
      have hSzero : ∀ i j : Fin 1,
          ⟪minDilationTuple hφ1 i, S (minDilationTuple hφ1 j)⟫_ℂ = 0 := by
        intro i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        dsimp only [S]
        rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
          inner_minDilationTuple_self hφ 0 0, CStarMatrix.one_apply_eq, mul_one, sub_self]
      have hS0 : S = 0 :=
        (mem_extremePoints_ucpSpace_iff Nat.zero_lt_one hφ).mp hφ_ext S hScomm hSzero
      rw [VonNeumannAlgebra.mem_bot]
      refine ⟨c, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact (sub_eq_zero.mp hS0).symm
  · exact mem_extremePoints_ucpSpace_of_isIrreducible Nat.zero_lt_one hφ

private noncomputable def scalarMulEuclid2Rep :
    ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun z := z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  map_one' := one_smul ℂ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  map_mul' z w := by ext x i; exact mul_assoc z w (x.ofLp i)
  map_zero' := zero_smul ℂ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  map_add' z w := add_smul z w (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  commutes' _ := rfl
  map_star' z := by simp [star_smul]

/-- Sharpness witness for `k = 2`: on `A = ℂ`, the diagonal unital completely positive map
`id ⊗ I_2 ∈ ucpSpace ℂ 2` is an extreme point of `ucpSpace ℂ 2`, yet its minimal dilation
representation is reducible. -/
theorem exists_extremePoint_ucpSpace_not_isIrreducible :
    ∃ hφ : diagScalarCP 2 (StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ)) ∈ ucpSpace ℂ 2,
      diagScalarCP 2 (StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ)) ∈
        extremePoints ℝ (ucpSpace ℂ 2) ∧
      ¬ (minDilationRep (mem_ucpSpace_iff.mp hφ).1).IsIrreducible := by
  let φ : WeakMatrixMap ℂ 2 :=
    diagScalarCP 2 (StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ))
  change ∃ hφ : φ ∈ ucpSpace ℂ 2,
    φ ∈ extremePoints ℝ (ucpSpace ℂ 2) ∧
      ¬ (minDilationRep (mem_ucpSpace_iff.mp hφ).1).IsIrreducible
  have hid_pos : StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ) ∈ posFunctionalCone ℂ :=
    mem_posFunctionalCone_iff.mpr fun _ ha ↦ ha
  have hφ : φ ∈ ucpSpace ℂ 2 := diagScalarCP_mem_ucpSpace hid_pos rfl
  have hφ1 := (mem_ucpSpace_iff.mp hφ).1
  let v₂ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)) :=
    WithLp.toLp 2 fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℂ)
  have hrep : repType scalarMulEuclid2Rep v₂ = φ := by
    apply weakMatrixMap_ext; intro z i j
    rw [repType_apply_entry, diagScalarCP_apply_entry]
    change ⟪EuclideanSpace.single i (1 : ℂ), z • EuclideanSpace.single j (1 : ℂ)⟫_ℂ = _
    rw [inner_smul_right, EuclideanSpace.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hcyc : scalarMulEuclid2Rep.IsCyclicSet (Set.range v₂.ofLp) := by
    rw [StarAlgHom.isCyclicSet_iff, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    apply subset_closure
    have hx : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
      ext r; fin_cases r <;> simp
    rw [hx]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨x 0, EuclideanSpace.single 0 1,
        ⟨0, rfl⟩, by simp [scalarMulEuclid2Rep]⟩)
    · exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨x 1, EuclideanSpace.single 1 1,
        ⟨1, rfl⟩, by simp [scalarMulEuclid2Rep]⟩)
  obtain ⟨U, hUrep, hUv⟩ := minDilation_unique hφ1 scalarMulEuclid2Rep v₂ hrep hcyc
  refine ⟨hφ, ?_, ?_⟩
  · rw [mem_extremePoints_ucpSpace_iff (by norm_num : 0 < 2) hφ]
    intro T _ hTzero
    let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      U.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp U.symm.toLinearIsometry.toContinuousLinearMap)
    have hSzero : ∀ i j : Fin 2,
        ⟪EuclideanSpace.single i (1 : ℂ), S (EuclideanSpace.single j (1 : ℂ))⟫_ℂ = 0 := by
      intro i j
      have hUi : U (minDilationTuple hφ1 i) = EuclideanSpace.single i (1 : ℂ) := hUv i
      have hUj : U (minDilationTuple hφ1 j) = EuclideanSpace.single j (1 : ℂ) := hUv j
      rw [← hUi, ← hUj]
      have hSU : S (U (minDilationTuple hφ1 j)) = U (T (minDilationTuple hφ1 j)) := by
        simp [S]
      rw [hSU, U.inner_map_map]
      exact hTzero i j
    have hS0 : S = 0 := by
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
      have hx : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
        ext r; fin_cases r <;> simp
      have hy : y = y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
        ext r; fin_cases r <;> simp
      rw [hx, hy, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hSzero 0 0, hSzero 0 1, hSzero 1 0, hSzero 1 1]
      simp
    ext x
    apply U.injective
    have hSx : S (U x) = 0 := by rw [hS0]; rfl
    simpa [S] using hSx
  · intro hirr
    have hbot : (minDilationRep hφ1).toNonUnitalStarAlgHom.commutant = ⊥ :=
      (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp
        (StarAlgHom.isIrreducible_iff.mp hirr)).2
    let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
          map_add' := fun x y ↦ by simp [add_smul]
          map_smul' := fun c x ↦ by simp [smul_smul] }
    let T₀ : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1 :=
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        (P₀.comp U.toLinearIsometry.toContinuousLinearMap)
    have hT₀_comm : T₀ ∈ (minDilationRep hφ1).toNonUnitalStarAlgHom.commutant := by
      rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro z
      ext x
      apply U.injective
      change U (T₀ (minDilationRep hφ1 z x)) = U (minDilationRep hφ1 z (T₀ x))
      rw [hUrep z (T₀ x)]
      have hU_T₀ : ∀ y, U (T₀ y) = P₀ (U y) := fun y ↦ by simp [T₀]
      rw [hU_T₀, hU_T₀, hUrep z x]
      change P₀ (z • U x) = z • P₀ (U x)
      rw [map_smul]
    have hT₀_bot : T₀ ∈ (⊥ : VonNeumannAlgebra (minDilationSpace hφ1)) := hbot ▸ hT₀_comm
    rw [VonNeumannAlgebra.mem_bot] at hT₀_bot
    obtain ⟨c, hc⟩ := hT₀_bot
    have hval0 : T₀ (minDilationTuple hφ1 0) = minDilationTuple hφ1 0 := by
      apply U.injective
      have hU0 : U (T₀ (minDilationTuple hφ1 0)) = P₀ (U (minDilationTuple hφ1 0)) := by simp [T₀]
      rw [hU0, hUv 0]
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
      simp
    have hval1 : T₀ (minDilationTuple hφ1 1) = 0 := by
      apply U.injective
      have hU1 : U (T₀ (minDilationTuple hφ1 1)) = P₀ (U (minDilationTuple hφ1 1)) := by simp [T₀]
      rw [hU1, hUv 1, map_zero]
      change (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = 0
      simp
    have hc1 : c = 1 := by
      have h0 := congrArg (fun S : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1 ↦
        ⟪minDilationTuple hφ1 0, S (minDilationTuple hφ1 0)⟫_ℂ) hc
      rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right,
        hval0, inner_minDilationTuple_self hφ 0 0, CStarMatrix.one_apply_eq, mul_one] at h0
      exact h0
    have hc0 : c = 0 := by
      have h1 := congrArg (fun S : minDilationSpace hφ1 →L[ℂ] minDilationSpace hφ1 ↦
        ⟪minDilationTuple hφ1 1, S (minDilationTuple hφ1 1)⟫_ℂ) hc
      rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_smul_right,
        hval1, inner_zero_right, inner_minDilationTuple_self hφ 1 1, CStarMatrix.one_apply_eq,
        mul_one] at h1
      exact h1
    exact one_ne_zero (hc1.symm.trans hc0)

end IrreducibilityConsequences

end CStarAlgebra
