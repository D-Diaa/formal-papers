/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.BilateralShift
public import PaperLib.Analysis.OperatorSpace.HaagerupPaulsenWittstock
public import PaperLib.Analysis.OperatorSpace.OperatorSystemTensor
public import PaperLib.Analysis.OperatorSpace.UniversalCStar

import PaperLib.Analysis.OperatorSpace.Choi
import PaperLib.Analysis.OperatorSpace.MultiplicativeDomain
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Kirchberg's Tensor Product Theorem for $C^*(\mathbb{F}_m) \otimes \mathcal{B}(\ell^2)$

Under standard Lean axioms, this module proves:
1. `PaperLib.CStarAlgebra.exists_ucp_extension_of_unital_completeContraction`: every unital
   complete contraction on a unital subspace of a unital $C^*$-algebra extends to a UCP map.
2. `PaperLib.CStarAlgebra.kirchberg_freeGroupCStar_commuting_nonneg`: Kirchberg's theorem (1993)
   via Pisier's factorization proof (1996, *J. Operator Theory* **35**, 317–329): commuting unital
   $*$-representations of $C^*(\mathbb{F}_m)$ and $\mathcal{B}(\ell^2(\mathbb{N}))$ induce a
   completely positive multiplication map on the minimal tensor cone.

## Main results

- `PaperLib.CStarAlgebra.exists_ucp_extension_of_unital_completeContraction`
- `PaperLib.CStarAlgebra.kirchberg_freeGroupCStar_commuting_nonneg`

## References

- E. Kirchberg, *On non-semisplit extensions, tensor products and exactness of group
  $C^*$-algebras*, Invent. Math. **112** (1993), 449–489.
- G. Pisier, *A simple proof of a theorem of Kirchberg and related results on $C^*$-norms*,
  J. Operator Theory **35** (1996), 317–329.
-/

public section
noncomputable section
open CStarAlgebra
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix TensorProduct Topology
namespace PaperLib.CStarAlgebra

/-! ### Section 1: Unital Completely Contractive Maps Extend to UCP Maps -/

section UnitalCCExtension

/-- Every unital completely contractive linear map `φ : E →L[ℂ] (K →L[ℂ] K)` on a unital subspace
`E : Submodule ℂ D` of a unital $C^*$-algebra `D` extends to a unital completely positive map
`Ψ : D →CP (K →L[ℂ] K)`. -/
theorem exists_ucp_extension_of_unital_completeContraction {D K : Type*}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [OperatorSpace ℂ D] [CStarAlgebra.IsCStarOperatorSpace D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : Submodule ℂ D) (h1 : (1 : D) ∈ E)
    (φ : E →L[ℂ] (K →L[ℂ] K)) (hφ1 : φ ⟨1, h1⟩ = 1)
    (hφ : φ.IsCompleteContraction ℂ) :
    ∃ Ψ : D →CP (K →L[ℂ] K), Ψ 1 = 1 ∧ ∀ x : E, Ψ x.1 = φ x := by
  obtain ⟨K₀, _, _, _, π, V₁, V₂, hV₁, hV₂, hfac⟩ :=
    exists_haagerup_paulsen_wittstock_contraction E φ hφ
  have hV12_comp : V₁.adjoint.comp V₂ = 1 := by
    have h := hfac ⟨1, h1⟩
    rw [hφ1, map_one] at h
    simpa [ContinuousLinearMap.one_def] using h.symm
  have hV_eq : V₁ = V₂ := by
    ext ξ
    have hinner : ⟪V₁ ξ, V₂ ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hV12_comp]
      change ⟪ξ, ξ⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h1_le : ‖V₁ ξ‖ ≤ ‖ξ‖ := (V₁.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg ξ) hV₁)
    have h2_le : ‖V₂ ξ‖ ≤ ‖ξ‖ := (V₂.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg ξ) hV₂)
    have hsq : ‖V₁ ξ - V₂ ξ‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hinner, show RCLike.re (((‖ξ‖ ^ 2 : ℝ) : ℂ)) = ‖ξ‖ ^ 2 from
        Complex.ofReal_re _]
      nlinarith [norm_nonneg (V₁ ξ), norm_nonneg (V₂ ξ), norm_nonneg ξ]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (V₁ ξ - V₂ ξ)]))
  subst hV_eq
  refine ⟨compressionCP π.toNonUnitalStarAlgHom V₁, ?_, fun x ↦ ?_⟩
  · rw [compressionCP_apply]; simpa [← hφ1] using (hfac ⟨1, h1⟩).symm
  · rw [compressionCP_apply]; exact (hfac x).symm

end UnitalCCExtension

/-! ### Section 2: Matrix and Operator-Space Helpers -/

section Helpers

/-- Entrywise lifting of a unital $*$-homomorphism to `CStarMatrix`. -/
private def cstarMatrixMapStarAlgHom {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [CStarAlgebra A] [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) :
    CStarMatrix ι ι A →⋆ₐ[ℂ] CStarMatrix ι ι B where
  toFun M := M.map f
  map_one' := by ext i j; simp only [CStarMatrix.map_apply,
    CStarMatrix.one_apply]; split_ifs <;> simp
  map_mul' M N := by
    ext i j; simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  commutes' c := by
    ext i j
    simp only [CStarMatrix.map_apply, Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply,
      CStarMatrix.one_apply, map_smul]
    split_ifs <;> simp
  map_star' M := by ext i j; simp only [CStarMatrix.map_apply, CStarMatrix.star_apply, map_star]

private lemma cstarMatrixMapStarAlgHom_apply {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [CStarAlgebra A] [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) (M : CStarMatrix ι ι A) :
    cstarMatrixMapStarAlgHom f M = M.map f := rfl

private lemma cstarMatrixMapStarAlgHom_injective {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [CStarAlgebra A] [CStarAlgebra B] {f : A →⋆ₐ[ℂ] B} (hf : Function.Injective f) :
    Function.Injective (cstarMatrixMapStarAlgHom (ι := ι) f) := fun _ _ hXY ↦ by
  ext i j; exact hf (congrArg (fun Z : CStarMatrix ι ι B ↦ Z i j) hXY)

private lemma cstarMatrix_map_nonneg_of_starAlgHom {ι A B : Type*} [Fintype ι]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) {M : CStarMatrix ι ι A} (hM : 0 ≤ M) : 0 ≤ M.map f := by
  classical
  exact map_nonneg (cstarMatrixMapStarAlgHom f) hM

private lemma cstarMatrix_nonneg_of_map_injective_starAlgHom {ι A B : Type*} [Fintype ι]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (hf : Function.Injective f) {M : CStarMatrix ι ι A}
    (hM : 0 ≤ M.map f) : 0 ≤ M := by
  classical
  rw [← map_zero (cstarMatrixMapStarAlgHom (ι := ι) f)] at hM
  exact (NonUnitalStarAlgHom.map_le_map_iff (cstarMatrixMapStarAlgHom (ι := ι) f)
    (cstarMatrixMapStarAlgHom_injective hf)).mp hM

private lemma cstarMatrix_norm_map_of_injective_starAlgHom {ι A B : Type*} [Fintype ι]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (hf : Function.Injective f) (M : CStarMatrix ι ι A) :
    ‖M.map f‖ = ‖M‖ := by
  classical
  exact NonUnitalStarAlgHom.norm_map (cstarMatrixMapStarAlgHom (ι := ι) f)
    (cstarMatrixMapStarAlgHom_injective hf) M

private lemma norm_unitary_le_one_cstar {A : Type*} [CStarAlgebra A] (u : unitary A) :
    ‖(u : A)‖ ≤ 1 := by
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    by_cases h : Nontrivial A
    · exact le_of_eq norm_one
    · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp h
      rw [Subsingleton.elim (1 : A) 0, norm_zero]; exact zero_le_one
  have hsq : ‖(u : A)‖ * ‖(u : A)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, (Unitary.mem_iff.mp u.2).1]; exact h1
  nlinarith [norm_nonneg (u : A)]

private lemma matrixNorm_le_of_square_unit_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace ℂ F]
    (f : E →ₗ[ℂ] F)
    (hunit : ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) E),
      OperatorSpace.matrixNorm ℂ r r M ≤ 1 → OperatorSpace.matrixNorm ℂ r r (M.map f) ≤ 1)
    (r : ℕ) (M : Matrix (Fin r) (Fin r) E) :
    OperatorSpace.matrixNorm ℂ r r (M.map f) ≤ 1 * OperatorSpace.matrixNorm ℂ r r M := by
  rw [one_mul]
  set t := OperatorSpace.matrixNorm ℂ r r M with ht
  rcases (OperatorSpace.matrixNorm_nonneg (𝕜 := ℂ) M).eq_or_lt with h0 | hpos
  · have hM0 : M = 0 := (OperatorSpace.matrixNorm_eq_zero_iff (𝕜 := ℂ) M).mp h0.symm
    have hmap0 : (0 : Matrix (Fin r) (Fin r) E).map f = 0 := by ext i j; simp
    rw [hM0, hmap0, OperatorSpace.matrixNorm_zero]; exact le_of_eq (h0.trans ht.symm)
  · let M' : Matrix (Fin r) (Fin r) E := ((t⁻¹ : ℝ) : ℂ) • M
    have hM'_norm : OperatorSpace.matrixNorm ℂ r r M' ≤ 1 := by
      rw [show M' = ((t⁻¹ : ℝ) : ℂ) • M from rfl, OperatorSpace.matrixNorm_smul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← ht,
        inv_mul_cancel₀ hpos.ne']
    have hmap := hunit r M' hM'_norm
    have hM'_map : M'.map f = ((t⁻¹ : ℝ) : ℂ) • M.map f := by
      ext i j; simp only [M', Matrix.map_apply, Matrix.smul_apply, map_smul]
    rw [hM'_map, OperatorSpace.matrixNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hmap
    have hmul := mul_le_mul_of_nonneg_left hmap hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at hmul

private lemma isCompleteContraction_of_square_unit_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace ℂ F]
    (f : E →L[ℂ] F)
    (hunit : ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) E),
      OperatorSpace.matrixNorm ℂ r r M ≤ 1 → OperatorSpace.matrixNorm ℂ r r (M.map f) ≤ 1) :
    f.IsCompleteContraction ℂ := by
  have hbound := matrixNorm_le_of_square_unit_bound f.toLinearMap hunit
  let f_cb := CompletelyBoundedMap.mkOfBound f 1 zero_le_one hbound
  rw [ContinuousLinearMap.isCompleteContraction_iff,
    ← CompletelyBoundedMap.toContinuousLinearMap_mkOfBound f 1 zero_le_one hbound,
    ← CompletelyBoundedMap.ofReal_norm_eq_ecbNorm f_cb]
  exact ENNReal.ofReal_le_one.mpr (CompletelyBoundedMap.norm_mkOfBound_le f 1 zero_le_one hbound)

/-- Flattening $2 \times 2$ block matrices of $r \times r$ complex matrices to
$(2r) \times (2r)$ complex matrices as a unital $*$-algebra equivalence. -/
private def cstarMatrixFinTwoBlockEquiv (r : ℕ) :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin r) (Fin r) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ where
  toFun M := CStarMatrix.ofMatrix (Matrix.of fun a b ↦
    M (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2)
  invFun N := CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    CStarMatrix.ofMatrix (Matrix.of fun α β ↦
      N (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β))))
  left_inv M := by
    ext i j α β
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
  right_inv N := by
    ext a b
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Prod.mk.eta,
      finProdFinEquiv.apply_symm_apply]
  map_mul' M N := by
    ext a b
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      CStarMatrix.sum_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
  map_add' _ _ := by ext a b; simp
  map_smul' _ _ := by ext a b; simp
  map_star' _ := by ext a b; simp [CStarMatrix.star_apply]

/-- Compression of a unital $*$-representation `f : A →⋆ₐ[ℂ] (H →L[ℂ] H)` to a family
`e : Fin p → H` yields a completely positive map `A →CP CStarMatrix (Fin p) (Fin p) ℂ`. -/
private def orthonormalCompressionCP {A H : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {p : ℕ} (e : Fin p → H) :
    A →CP CStarMatrix (Fin p) (Fin p) ℂ :=
  let φ : A →ₗ[ℂ] CStarMatrix (Fin p) (Fin p) ℂ :=
    { toFun := fun a ↦ CStarMatrix.ofMatrix (Matrix.of fun α β ↦ ⟪e α, f a (e β)⟫_ℂ)
      map_add' := fun _ _ ↦ by ext α β; simp
      map_smul' := fun _ _ ↦ by ext α β; simp }
  { toLinearMap := φ
    map_cstarMatrix_nonneg' := fun d M hM ↦ by
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
        CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro v
      let ξ : PiLp 2 (fun _ : Fin d ↦ H) := WithLp.toLp 2 fun i ↦ ∑ α : Fin p, v (i, α) • e α
      have hq := (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM (M.map f)).mp
        (cstarMatrix_map_nonneg_of_starAlgHom f hM) ξ
      have hEq :
          ∑ r : Fin d × Fin p, ∑ s : Fin d × Fin p,
              star (v r) * CStarMatrix.blockNonUnitalStarAlgEquiv (M.map φ) r s * v s =
            ∑ i : Fin d, ∑ j : Fin d, ⟪ξ i, (M.map f) i j (ξ j)⟫_ℂ := by
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [ξ, CStarMatrix.map_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
          φ, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          map_sum, map_smul, Complex.star_def]
        rw [sum_inner]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [inner_smul_left, inner_smul_right]; ring
      rwa [hEq] }

private lemma orthonormalCompressionCP_one {A H : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {p : ℕ} {e : Fin p → H} (he : Orthonormal ℂ e) :
    orthonormalCompressionCP f e 1 = 1 := by
  ext α β
  change ⟪e α, f 1 (e β)⟫_ℂ = (1 : CStarMatrix (Fin p) (Fin p) ℂ) α β
  rw [map_one, one_apply_eq_self, orthonormal_iff_ite.mp he α β, CStarMatrix.one_apply]

private lemma orthonormal_subtype_basis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : Submodule ℂ H} {p : ℕ} (b : OrthonormalBasis (Fin p) ℂ W) :
    Orthonormal ℂ (fun α : Fin p ↦ (b α : H)) :=
  orthonormal_iff_ite.mpr fun α β ↦ by simpa using orthonormal_iff_ite.mp b.orthonormal α β

private lemma sum_compression_le_one {H K₀ : Type*} {ι : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (P : ι → (K₀ →L[ℂ] K₀)) (hP_sum : ∑ i : ι, P i = 1)
    (V : H →L[ℂ] K₀) (hV : ‖V‖ ≤ 1) :
    ∑ i : ι, V.adjoint.comp ((P i).comp V) ≤ 1 := by
  have hsum_op : ∑ i : ι, V.adjoint.comp ((P i).comp V) = V.adjoint.comp V := by
    ext ξ
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, ← map_sum]
    rw [show ∑ i : ι, P i (V ξ) = V ξ from by
      simpa [FunLike.coe_sum, Finset.sum_apply] using DFunLike.congr_fun hP_sum (V ξ)]
  rw [hsum_op, ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro ξ
  have h1 : ⟪(1 - V.adjoint.comp V) ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 - ‖V ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [h1]
  refine ⟨by rw [show RCLike.re (((‖ξ‖ ^ 2 - ‖V ξ‖ ^ 2 : ℝ) : ℂ)) = ‖ξ‖ ^ 2 - ‖V ξ‖ ^ 2 from
    RCLike.ofReal_re _], ?_⟩
  change 0 ≤ (((‖ξ‖ ^ 2 - ‖V ξ‖ ^ 2 : ℝ) : ℂ)).re; rw [Complex.ofReal_re]
  have hle : ‖V ξ‖ ≤ ‖ξ‖ := (V.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg ξ) hV)
  nlinarith [norm_nonneg (V ξ), norm_nonneg ξ]

end Helpers

/-! ### Section 3: Spatial Tensor Representation on $\ell^2(\mathbb{N} \times \mathbb{N})$ -/

section SpatialMinCone

private abbrev H2 : Type := lp (fun _ : ℕ × ℕ ↦ ℂ) 2

private abbrev H2Nested : Type := lp (fun _ : ℕ ↦ Ell2) 2

private abbrev B_ell2 : Type := Ell2 →L[ℂ] Ell2

private lemma memℓp_two_iff {α : Type*} {E : α → Type*} [∀ a, NormedAddCommGroup (E a)]
    (f : ∀ a, E a) : Memℓp f 2 ↔ Summable fun a ↦ ‖f a‖ ^ (2 : ℕ) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma lp_norm_sq_eq_tsum {α : Type*} {E : α → Type*} [∀ a, NormedAddCommGroup (E a)]
    (f : lp E 2) : ‖f‖ ^ 2 = ∑' a : α, ‖f a‖ ^ (2 : ℕ) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private def curryEquiv : H2 ≃ₗᵢ[ℂ] H2Nested :=
  let e : H2 ≃ₗ[ℂ] H2Nested :=
    { toFun := fun f ↦
        have hf : Summable fun p : ℕ × ℕ ↦ ‖f p‖ ^ (2 : ℕ) := (memℓp_two_iff _).mp (lp.memℓp f)
        have hprod := (summable_prod_of_nonneg fun p : ℕ × ℕ ↦ sq_nonneg ‖f p‖).mp hf
        have hslice : ∀ i : ℕ, Memℓp (fun j : ℕ ↦ f (i, j)) 2 := fun i ↦
          (memℓp_two_iff _).mpr (hprod.1 i)
        ⟨fun i ↦ ⟨fun j ↦ f (i, j), hslice i⟩, (memℓp_two_iff _).mpr (by
          simpa only [lp_norm_sq_eq_tsum] using hprod.2)⟩
      invFun := fun g ↦
        ⟨fun p ↦ g p.1 p.2, (memℓp_two_iff _).mpr <|
          (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr
            ⟨fun i ↦ (memℓp_two_iff _).mp (lp.memℓp (g i)), by
              simpa only [← lp_norm_sq_eq_tsum] using (memℓp_two_iff _).mp (lp.memℓp g)⟩⟩
      left_inv := fun _ ↦ by ext ⟨_, _⟩; rfl
      right_inv := fun _ ↦ by ext _ _; rfl
      map_add' := fun _ _ ↦ by ext _ _; rfl
      map_smul' := fun _ _ ↦ by ext _ _; rfl }
  LinearIsometryEquiv.ofBounds e
    (fun f ↦ by
      have hf : Summable fun p : ℕ × ℕ ↦ ‖f p‖ ^ (2 : ℕ) := (memℓp_two_iff _).mp (lp.memℓp f)
      have hsq : ‖e f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
        have hnorm : ∀ i : ℕ, ‖e f i‖ ^ (2 : ℕ) = ∑' j : ℕ, ‖f (i, j)‖ ^ (2 : ℕ) := fun i ↦
          lp_norm_sq_eq_tsum _
        simp_rw [hnorm]; exact hf.tsum_prod.symm
      nlinarith [norm_nonneg f, norm_nonneg (e f)])
    (fun g ↦ by
      have hprod : Summable fun p : ℕ × ℕ ↦ ‖g p.1 p.2‖ ^ (2 : ℕ) :=
        (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr
          ⟨fun i ↦ (memℓp_two_iff _).mp (lp.memℓp (g i)), by
            simpa only [← lp_norm_sq_eq_tsum] using (memℓp_two_iff _).mp (lp.memℓp g)⟩
      have hsq : ‖e.symm g‖ ^ 2 = ‖g‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
        change (∑' p : ℕ × ℕ, ‖g p.1 p.2‖ ^ (2 : ℕ)) = ∑' i : ℕ, ‖g i‖ ^ (2 : ℕ)
        rw [hprod.tsum_prod]; simp_rw [← lp_norm_sq_eq_tsum]
      nlinarith [norm_nonneg g, norm_nonneg (e.symm g)])

private def swapEquiv : H2 ≃ₗᵢ[ℂ] H2 :=
  ContinuousLinearMap.lpEquivOfEquiv (Equiv.prodComm ℕ ℕ)

private lemma swapEquiv_apply (f : H2) (i j : ℕ) : swapEquiv f (i, j) = f (j, i) := rfl

private def ampliationEll2 : B_ell2 →⋆ₐ[ℂ] (H2Nested →L[ℂ] H2Nested) where
  toFun S := lp.ampliation ℕ 2 S
  map_one' := lp.ampliation_one
  map_mul' S T := lp.ampliation_mul S T
  map_zero' := map_zero _
  map_add' S T := map_add _ S T
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, lp.ampliation_one]
  map_star' S := (lp.star_ampliation S).symm

private def spatialRight : B_ell2 →⋆ₐ[ℂ] (H2 →L[ℂ] H2) :=
  curryEquiv.symm.conjStarAlgEquiv.toStarAlgHom.comp ampliationEll2

private def spatialLeft : B_ell2 →⋆ₐ[ℂ] (H2 →L[ℂ] H2) :=
  swapEquiv.conjStarAlgEquiv.toStarAlgHom.comp spatialRight

/-- Pure tensor vector `x ⊗ y` in `H2 = ℓ²(ℕ × ℕ, ℂ)` defined entrywise by `(i, j) ↦ x i * y j`. -/
private def tmulVec (x y : Ell2) : H2 :=
  ⟨fun p ↦ x p.1 * y p.2, (memℓp_two_iff _).mpr <|
    (((memℓp_two_iff _).mp (lp.memℓp x)).mul_of_nonneg ((memℓp_two_iff _).mp (lp.memℓp y))
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)).congr fun _ ↦ by rw [norm_mul, mul_pow]⟩

private lemma tmulVec_apply (x y : Ell2) (i j : ℕ) : tmulVec x y (i, j) = x i * y j := rfl

private lemma inner_tmulVec (x₁ x₂ y₁ y₂ : Ell2) :
    ⟪tmulVec x₁ y₁, tmulVec x₂ y₂⟫_ℂ = ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ := by
  have hsum : ∀ u v : Ell2, Summable fun i : ℕ ↦ ‖⟪u i, v i⟫_ℂ‖ := fun u v ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ by nlinarith [norm_inner_le_norm (𝕜 := ℂ) (u i) (v i), sq_nonneg (‖u i‖ - ‖v i‖)])
      (((memℓp_two_iff _).mp (lp.memℓp u)).add ((memℓp_two_iff _).mp (lp.memℓp v)))
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum]
  change (∑' p : ℕ × ℕ, ⟪tmulVec x₁ y₁ p, tmulVec x₂ y₂ p⟫_ℂ) =
    (∑' i, ⟪x₁ i, x₂ i⟫_ℂ) * (∑' j, ⟪y₁ j, y₂ j⟫_ℂ)
  rw [tsum_mul_tsum_of_summable_norm (hsum x₁ x₂) (hsum y₁ y₂)]
  refine tsum_congr fun ⟨i, j⟩ ↦ ?_
  simp only [tmulVec_apply, RCLike.inner_apply, map_mul]; ring

private lemma spatialRight_tmulVec (S : B_ell2) (x y : Ell2) :
    spatialRight S (tmulVec x y) = tmulVec x (S y) := by
  ext ⟨i, j⟩
  change lp.ampliation ℕ 2 S (curryEquiv (tmulVec x y)) i j = x i * S y j
  rw [lp.ampliation_apply_apply, show curryEquiv (tmulVec x y) i = x i • y from by ext k; rfl,
    map_smul]; rfl

private lemma spatialLeft_tmulVec (T : B_ell2) (x y : Ell2) :
    spatialLeft T (tmulVec x y) = tmulVec (T x) y := by
  have hswap' : swapEquiv.symm (tmulVec x y) = tmulVec y x := by
    ext ⟨i, j⟩; simp [swapEquiv, tmulVec_apply, mul_comm]
  change swapEquiv (spatialRight T (swapEquiv.symm (tmulVec x y))) = tmulVec (T x) y
  rw [hswap', spatialRight_tmulVec]
  ext ⟨i, j⟩; simp [swapEquiv_apply, tmulVec_apply, mul_comm]

private lemma spatialLeft_mul_spatialRight_tmulVec (T S : B_ell2) (x y : Ell2) :
    (spatialLeft T * spatialRight S) (tmulVec x y) = tmulVec (T x) (S y) := by
  change spatialLeft T (spatialRight S (tmulVec x y)) = tmulVec (T x) (S y)
  rw [spatialRight_tmulVec, spatialLeft_tmulVec]

private def spatialTheta {m : ℕ} (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) :
    ((⊤ : Submodule ℂ (FreeGroupCStar m)) ⊗[ℂ] B_ell2) →ₗ[ℂ] (H2 →L[ℂ] H2) :=
  TensorProduct.lift
    { toFun := fun a : (⊤ : Submodule ℂ (FreeGroupCStar m)) ↦
        { toFun := fun b : B_ell2 ↦ spatialLeft (ρ a.1) * spatialRight b
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp }

private lemma spatialTheta_tmul {m : ℕ} (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2)
    (a : (⊤ : Submodule ℂ (FreeGroupCStar m))) (b : B_ell2) :
    spatialTheta ρ (a ⊗ₜ[ℂ] b) = spatialLeft (ρ a.1) * spatialRight b := rfl

private lemma isClosed_complex_nonneg : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
  rw [show {z : ℂ | (0 : ℂ) ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} from by
    ext z; simp [Complex.le_def, eq_comm]]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq Complex.continuous_im continuous_const)

private lemma spatialTheta_inner_tmul {m : ℕ} (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2)
    {p q : ℕ} (e₁ : Fin p → Ell2) (e₂ : Fin q → Ell2) (α₁ α₂ : Fin p) (β₁ β₂ : Fin q)
    (t : (⊤ : Submodule ℂ (FreeGroupCStar m)) ⊗[ℂ] B_ell2) :
    ⟪tmulVec (e₁ α₁) (e₂ β₁), spatialTheta ρ t (tmulVec (e₁ α₂) (e₂ β₂))⟫_ℂ =
      Submodule.opSysTensorKronEntry
        ((orthonormalCompressionCP ρ e₁).toLinearMap.comp
          (⊤ : Submodule ℂ (FreeGroupCStar m)).subtype)
        (orthonormalCompressionCP (StarAlgHom.id ℂ B_ell2) e₂).toLinearMap
        α₁ α₂ β₁ β₂ t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [spatialTheta_tmul, spatialLeft_mul_spatialRight_tmulVec, inner_tmulVec,
      Submodule.opSysTensorKronEntry_tmul]; rfl
  | add x y hx hy => simp only [map_add, add_apply, inner_add_right, hx, hy]

private lemma orthonormal_stdEll2 (N : ℕ) :
    Orthonormal ℂ (fun a : Fin N ↦ (lp.single 2 a.1 (1 : ℂ) : Ell2)) := by
  rw [orthonormal_iff_ite]; intro a b
  rw [lp.inner_single_left, lp.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, show a.1 ≠ b.1 from fun h ↦ hab (Fin.ext h)]

private lemma lp_single_pair_eq_tmulVec (i j : ℕ) :
    (lp.single 2 (i, j) (1 : ℂ) : H2) = tmulVec (lp.single 2 i 1) (lp.single 2 j 1) := by
  ext ⟨a, b⟩; by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [tmulVec_apply, lp.single_apply, ha, hb]

private lemma tendsto_trunc_H2 (f : H2) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ a : Fin N, ∑ b : Fin N,
        f (a.1, b.1) • tmulVec (lp.single 2 a.1 1) (lp.single 2 b.1 1))
      Filter.atTop (𝓝 f) := by
  have hsum : HasSum (fun p : ℕ × ℕ ↦ lp.single 2 p (f p)) f :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
  have hbox : Filter.Tendsto (fun N : ℕ ↦ (Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨(s.sup fun p : ℕ × ℕ ↦ max p.1 p.2) + 1, fun N hN p hp ↦ by
        have hle := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩⟩
  refine (hsum.comp hbox).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Finset.sum_product, Fin.sum_univ_eq_sum_range
    (fun a ↦ ∑ b : Fin N, f (a, b) • tmulVec (lp.single 2 a 1) (lp.single 2 b 1))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun b ↦ f (a, b) • tmulVec (lp.single 2 a 1) (lp.single 2 b 1))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← lp_single_pair_eq_tmulVec, ← lp.single_smul, smul_eq_mul, mul_one]

private lemma spatialTheta_nonneg_of_mem_opSysTensorMinCone {m n : ℕ}
    (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2)
    {X : CStarMatrix (Fin n) (Fin n) ((⊤ : Submodule ℂ (FreeGroupCStar m)) ⊗[ℂ] B_ell2)}
    (hX : X ∈ Submodule.OpSysTensorMinCone (⊤ : Submodule ℂ (FreeGroupCStar m))
      PaperLib.Submodule.isOperatorSystem_top B_ell2 n) :
    0 ≤ X.map (spatialTheta ρ) := by
  rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ
  let F : PiLp 2 (fun _ : Fin n ↦ H2) → ℂ := fun η ↦
    ∑ i : Fin n, ∑ j : Fin n, ⟪η i, spatialTheta ρ (X i j) (η j)⟫_ℂ
  let ξ_seq : ℕ → PiLp 2 (fun _ : Fin n ↦ H2) := fun N ↦
    WithLp.toLp 2 fun i ↦ ∑ a : Fin N, ∑ b : Fin N,
      (ξ i (a.1, b.1)) • tmulVec (lp.single 2 a.1 1) (lp.single 2 b.1 1)
  have htend : Filter.Tendsto ξ_seq Filter.atTop (𝓝 ξ) :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H2)).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_trunc_H2 (ξ i))
  refine isClosed_complex_nonneg.mem_of_tendsto
    (((by fun_prop : Continuous F).tendsto ξ).comp htend)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  let eN : Fin N → Ell2 := fun a ↦ lp.single 2 a.1 (1 : ℂ)
  have heN : Orthonormal ℂ eN := orthonormal_stdEll2 N
  let φ_cp := orthonormalCompressionCP ρ eN
  let φ : (⊤ : Submodule ℂ (FreeGroupCStar m)) →ₗ[ℂ] CStarMatrix (Fin N) (Fin N) ℂ :=
    φ_cp.toLinearMap.comp (⊤ : Submodule ℂ (FreeGroupCStar m)).subtype
  let ψ_cp := orthonormalCompressionCP (StarAlgHom.id ℂ B_ell2) eN
  have hφ_ucp :
      (⊤ : Submodule ℂ (FreeGroupCStar m)).IsUCPOn PaperLib.Submodule.isOperatorSystem_top φ :=
    ⟨orthonormalCompressionCP_one ρ heN, fun d M hM ↦ by
      convert φ_cp.map_cstarMatrix_nonneg
        (M.map (⊤ : Submodule ℂ (FreeGroupCStar m)).subtype) hM using 1
      ext _ _; rfl⟩
  have hkron := (Submodule.mem_opSysTensorMinCone_iff.mp hX) N N φ ψ_cp hφ_ucp
    (orthonormalCompressionCP_one (StarAlgHom.id ℂ B_ell2) heN)
  let v : Fin n × Fin N × Fin N → ℂ := fun r ↦ ξ r.1 (r.2.1.1, r.2.2.1)
  have hF_eq : F (ξ_seq N) = ∑ r : Fin n × Fin N × Fin N, ∑ s : Fin n × Fin N × Fin N,
      star (v r) * Submodule.opSysTensorKronEval φ ψ_cp.toLinearMap X r s * v s := by
    simp only [F]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm1 : ∀ f : Fin n → Fin N → Fin N → ℂ,
        ∑ α : Fin N, ∑ β : Fin N, ∑ j : Fin n, f j α β =
          ∑ j : Fin n, ∑ α : Fin N, ∑ β : Fin N, f j α β := fun _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hcomm1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner_ij :
        ⟪ξ_seq N i, spatialTheta ρ (X i j) (ξ_seq N j)⟫_ℂ =
          ∑ α₁ : Fin N, ∑ β₁ : Fin N, ∑ α₂ : Fin N, ∑ β₂ : Fin N,
            star (ξ i (α₁.1, β₁.1)) *
              Submodule.opSysTensorKronEntry φ ψ_cp.toLinearMap α₁ α₂ β₁ β₂ (X i j) *
              ξ j (α₂.1, β₂.1) := by
      change ⟪∑ α₁ : Fin N, ∑ β₁ : Fin N, ξ i (α₁.1, β₁.1) • tmulVec (eN α₁) (eN β₁),
          spatialTheta ρ (X i j)
            (∑ α₂ : Fin N, ∑ β₂ : Fin N, ξ j (α₂.1, β₂.1) • tmulVec (eN α₂) (eN β₂))⟫_ℂ = _
      rw [sum_inner]; refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [sum_inner]; refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
      rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
      rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
      rw [map_smul, inner_smul_left, inner_smul_right,
        spatialTheta_inner_tmul ρ eN eN α₁ α₂ β₁ β₂ (X i j), Complex.star_def]; ring
    simpa only [Submodule.opSysTensorKronEval_apply, v] using hinner_ij
  change (0 : ℂ) ≤ F (ξ_seq N)
  rw [hF_eq]; exact (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hkron) v

end SpatialMinCone

/-! ### Section 4: Linear Independence and Pisier's Key Factorization Inequality -/

section PisierInequality

private def freeTupleWithOne (m : ℕ) : Fin (m + 1) → FreeGroupCStar m :=
  Fin.cases (1 : FreeGroupCStar m) (freeUnitaryTuple m)

private lemma freeTupleWithOne_mem_unitary (m : ℕ) (i : Fin (m + 1)) :
    freeTupleWithOne m i ∈ unitary (FreeGroupCStar m) :=
  Fin.cases (one_mem (unitary (FreeGroupCStar m))) (fun j ↦ freeUnitaryTuple_mem_unitary m j) i

private lemma freeTupleWithOne_linearIndependent (m : ℕ) (c : Fin (m + 1) → ℂ)
    (hc : ∑ i : Fin (m + 1), c i • freeTupleWithOne m i = 0) : ∀ i, c i = 0 := by
  have heval : ∀ z : Fin m → unitary ℂ,
      c 0 + ∑ j : Fin m, c j.succ * (z j : ℂ) = 0 := fun z ↦ by
    have h0 := congrArg (FreeGroupCStar.lift z) hc
    rw [map_zero, map_sum, Fin.sum_univ_succ] at h0
    simpa [freeTupleWithOne, smul_eq_mul, mul_one] using h0
  have hone : c 0 + ∑ j : Fin m, c j.succ = 0 := by
    simpa [OneMemClass.coe_one] using heval (fun _ ↦ (1 : unitary ℂ))
  have hsucc : ∀ k : Fin m, c k.succ = 0 := fun k ↦ by
    let minusOne : unitary ℂ := ⟨-1, by simp [Unitary.mem_iff]⟩
    let z_k : Fin m → unitary ℂ := fun j ↦ if j = k then minusOne else (1 : unitary ℂ)
    have hneg := heval z_k
    have hdiff : (c 0 + ∑ j : Fin m, c j.succ) -
        (c 0 + ∑ j : Fin m, c j.succ * (z_k j : ℂ)) = 2 * c k.succ := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single k (fun j _ hjk ↦ by simp [z_k, hjk])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [z_k, minusOne]; ring
    have h2c : (2 : ℂ) * c k.succ = 0 := by rw [← hdiff, hone, hneg, sub_self]
    exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
  intro i
  refine Fin.cases ?_ hsucc i
  simpa [hsucc] using hone

private lemma spatial_freeTupleWithOne_linearIndependent {m : ℕ}
    (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) (hρ_inj : Function.Injective ρ)
    (b : Fin (m + 1) → B_ell2)
    (hb : ∑ i : Fin (m + 1), spatialLeft (ρ (freeTupleWithOne m i)) * spatialRight (b i) = 0) :
    ∀ i, b i = 0 := by
  have hinner : ∀ y₁ y₂ : Ell2, ∀ i : Fin (m + 1), ⟪y₁, b i y₂⟫_ℂ = 0 := fun y₁ y₂ ↦ by
    have hρ0 : ρ (∑ i : Fin (m + 1), ⟪y₁, b i y₂⟫_ℂ • freeTupleWithOne m i) = 0 := by
      refine ContinuousLinearMap.ext fun x₂ ↦ ext_inner_left ℂ fun x₁ ↦ ?_
      have h0 : ⟪tmulVec x₁ y₁,
          (∑ i : Fin (m + 1), spatialLeft (ρ (freeTupleWithOne m i)) * spatialRight (b i))
            (tmulVec x₂ y₂)⟫_ℂ = 0 := by rw [hb]; simp
      simp only [FunLike.coe_sum, Finset.sum_apply,
        spatialLeft_mul_spatialRight_tmulVec, inner_sum, inner_tmulVec] at h0
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, inner_sum, inner_smul_right]
      have hcomm : ∑ i : Fin (m + 1), ⟪y₁, b i y₂⟫_ℂ * ⟪x₁, ρ (freeTupleWithOne m i) x₂⟫_ℂ =
          ∑ i : Fin (m + 1), ⟪x₁, ρ (freeTupleWithOne m i) x₂⟫_ℂ * ⟪y₁, b i y₂⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      exact hcomm.trans (h0.trans (by simp))
    exact freeTupleWithOne_linearIndependent m _ (hρ_inj (hρ0.trans (map_zero ρ).symm))
  intro i
  exact ContinuousLinearMap.ext fun y₂ ↦ ext_inner_left ℂ fun y₁ ↦ by simpa using hinner y₁ y₂ i

private abbrev spatialMat {m k : ℕ} (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2)
    (b : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2) :
    CStarMatrix (Fin k) (Fin k) (H2 →L[ℂ] H2) :=
  CStarMatrix.ofMatrix (Matrix.of fun s t : Fin k ↦
    ∑ i : Fin (m + 1), spatialLeft (ρ (freeTupleWithOne m i)) * spatialRight (b i s t))

private lemma twoByTwo_compress_orthonormal_nonneg {m k d : ℕ}
    (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) (b : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2)
    (hM_norm : ‖spatialMat ρ b‖ ≤ 1) {e : Fin d → Ell2} (he : Orthonormal ℂ e) :
    let M_W : CStarMatrix (Fin k × Fin d) (Fin k × Fin d) B_ell2 :=
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦
        ∑ i : Fin (m + 1), ⟪e p.2, b i p.1 q.1 (e q.2)⟫_ℂ • ρ (freeTupleWithOne m i))
    0 ≤ CStarMatrix.twoByTwo 1 M_W (star M_W) 1 := by
  intro M_W
  let M_H2 := spatialMat ρ b
  have hH2_nn : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.twoByTwo 1 M_H2 (star M_H2) 1) :=
    (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr
      ((CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one M_H2).mpr hM_norm)
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]
  intro v
  let w : PiLp 2 (fun _ : Fin 2 × Fin k ↦ H2) :=
    WithLp.toLp 2 fun r ↦ ∑ α : Fin d, tmulVec (v (r.1, r.2, α)) (e α)
  have hdiag : ∀ (ε : Fin 2) (s : Fin k),
      ⟪w (ε, s), w (ε, s)⟫_ℂ = ∑ α : Fin d, ⟪v (ε, s, α), v (ε, s, α)⟫_ℂ := fun ε s ↦ by
    simp only [w, sum_inner, inner_sum, inner_tmulVec, orthonormal_iff_ite.mp he]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α (fun β _ hβα ↦ by simp [hβα])
      (fun hα ↦ absurd (Finset.mem_univ α) hα)]
    simp
  have h01 : ∀ (s t : Fin k),
      ⟪w (0, s), M_H2 s t (w (1, t))⟫_ℂ =
        ∑ α : Fin d, ∑ β : Fin d, ⟪v (0, s, α), M_W (s, α) (t, β) (v (1, t, β))⟫_ℂ := fun s t ↦ by
    change ⟪∑ α : Fin d, tmulVec (v (0, s, α)) (e α),
        (M_H2 s t) (∑ β : Fin d, tmulVec (v (1, t, β)) (e β))⟫_ℂ = _
    rw [sum_inner]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [M_H2, spatialMat, M_W, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      FunLike.coe_sum, Finset.sum_apply, spatialLeft_mul_spatialRight_tmulVec,
      inner_sum, inner_tmulVec, smul_apply, inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h10 : ∀ (s t : Fin k),
      ⟪w (1, s), (star M_H2) s t (w (0, t))⟫_ℂ =
        ∑ α : Fin d, ∑ β : Fin d,
          ⟪v (1, s, α), (star M_W) (s, α) (t, β) (v (0, t, β))⟫_ℂ := fun s t ↦ by
    have hL : ⟪w (1, s), (star M_H2) s t (w (0, t))⟫_ℂ =
        star ⟪w (0, t), M_H2 t s (w (1, s))⟫_ℂ := by
      rw [CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]; rfl
    have hR : ∑ α : Fin d, ∑ β : Fin d, ⟪v (1, s, α), (star M_W) (s, α) (t, β) (v (0, t, β))⟫_ℂ =
        star (∑ α : Fin d, ∑ β : Fin d, ⟪v (0, t, α), M_W (t, α) (s, β) (v (1, s, β))⟫_ℂ) := by
      rw [Finset.sum_comm, star_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]; rfl
    rw [hL, hR, h01 t s]
  have heq :
      ∑ p : Fin 2 × Fin k × Fin d, ∑ q : Fin 2 × Fin k × Fin d,
          ⟪v p, CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.twoByTwo 1 M_W (star M_W) 1) p q (v q)⟫_ℂ =
        ∑ p : Fin 2 × Fin k, ∑ q : Fin 2 × Fin k,
          ⟪w p, CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.twoByTwo 1 M_H2 (star M_H2) 1) p q (w q)⟫_ℂ := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
      CStarMatrix.twoByTwo_apply, ↓reduceIte, one_ne_zero, CStarMatrix.one_apply]
    have hIdW : ∀ ε : Fin 2,
        ∑ s : Fin k, ∑ α : Fin d, ∑ t : Fin k, ∑ β : Fin d,
            ⟪v (ε, s, α), (if (s, α) = (t, β) then (1 : B_ell2) else 0) (v (ε, t, β))⟫_ℂ =
          ∑ s : Fin k, ∑ α : Fin d, ⟪v (ε, s, α), v (ε, s, α)⟫_ℂ := fun ε ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun α _ ↦ by
        rw [Finset.sum_eq_single s (fun t _ hts ↦ Finset.sum_eq_zero fun β _ ↦ by
            simp [show (s, α) ≠ (t, β) from fun h ↦ hts (congrArg Prod.fst h).symm])
            (fun hs ↦ absurd (Finset.mem_univ s) hs),
          Finset.sum_eq_single α (fun β _ hβα ↦ by
            simp [show (s, α) ≠ (s, β) from fun h ↦ hβα (congrArg Prod.snd h).symm])
            (fun hα ↦ absurd (Finset.mem_univ α) hα)]
        simp
    have hIdH : ∀ ε : Fin 2,
        ∑ s : Fin k, ∑ t : Fin k,
            ⟪w (ε, s), (if s = t then (1 : H2 →L[ℂ] H2) else 0) (w (ε, t))⟫_ℂ =
          ∑ s : Fin k, ⟪w (ε, s), w (ε, s)⟫_ℂ := fun ε ↦
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Ne.symm hts])
          (fun hs ↦ absurd (Finset.mem_univ s) hs)]; simp
    have hsum01 : ∑ s : Fin k, ∑ α : Fin d, ∑ t : Fin k, ∑ β : Fin d,
          ⟪v (0, s, α), M_W (s, α) (t, β) (v (1, t, β))⟫_ℂ =
        ∑ s : Fin k, ∑ t : Fin k, ⟪w (0, s), M_H2 s t (w (1, t))⟫_ℂ :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ (h01 s t).symm
    have hsum10 : ∑ s : Fin k, ∑ α : Fin d, ∑ t : Fin k, ∑ β : Fin d,
          ⟪v (1, s, α), (star M_W) (s, α) (t, β) (v (0, t, β))⟫_ℂ =
        ∑ s : Fin k, ∑ t : Fin k, ⟪w (1, s), (star M_H2) s t (w (0, t))⟫_ℂ :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ (h10 s t).symm
    simp_rw [Finset.sum_add_distrib]
    rw [hIdW 0, hIdW 1, hIdH 0, hIdH 1, hsum01, hsum10]; simp_rw [hdiag]
  rw [heq]; exact (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM _).mp hH2_nn w

private lemma orthonormal_diag_inner_sum_eq {k d r : ℕ}
    {eW : Fin d → Ell2} (heW : Orthonormal ℂ eW)
    (σ_ext : B_ell2 →CP CStarMatrix (Fin r) (Fin r) ℂ) (hσ_one : σ_ext 1 = 1)
    (x : PiLp 2 (fun _ : Fin r ↦ PiLp 2 (fun _ : Fin k ↦ Ell2)))
    (hx_rep : ∀ a s, (x a) s = ∑ α : Fin d, ⟪eW α, (x a) s⟫_ℂ • eW α) :
    ∑ s : Fin k, ∑ α : Fin d, ∑ a : Fin r,
      ∑ t : Fin k, ∑ β : Fin d, ∑ c : Fin r,
        star ⟪eW α, (x a) s⟫_ℂ *
          σ_ext (if (s, α) = (t, β) then (1 : B_ell2) else 0) a c *
          ⟪eW β, (x c) t⟫_ℂ = ⟪x, x⟫_ℂ := by
  have hx_norm : ∀ a s, ⟪(x a) s, (x a) s⟫_ℂ =
      ∑ α : Fin d, star ⟪eW α, (x a) s⟫_ℂ * ⟪eW α, (x a) s⟫_ℂ := fun a s ↦ by
    conv_lhs => rw [hx_rep a s]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp heW, Complex.star_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α (fun β _ hβα ↦ by simp [hβα])
      (fun hα ↦ absurd (Finset.mem_univ α) hα)]; simp [mul_comm]
  have hstep : ∀ (s : Fin k) (α : Fin d) (a : Fin r),
      ∑ t : Fin k, ∑ β : Fin d, ∑ c : Fin r,
        star ⟪eW α, (x a) s⟫_ℂ *
          σ_ext (if (s, α) = (t, β) then (1 : B_ell2) else 0) a c *
          ⟪eW β, (x c) t⟫_ℂ = star ⟪eW α, (x a) s⟫_ℂ * ⟪eW α, (x a) s⟫_ℂ := fun s α a ↦ by
    rw [Finset.sum_eq_single s (fun t _ hts ↦ Finset.sum_eq_zero fun β _ ↦
        Finset.sum_eq_zero fun c _ ↦ by
          simp [show (s, α) ≠ (t, β) from fun h ↦ hts (congrArg Prod.fst h).symm])
        (fun hs ↦ absurd (Finset.mem_univ s) hs),
      Finset.sum_eq_single α (fun β _ hβα ↦ Finset.sum_eq_zero fun c _ ↦ by
          simp [show (s, α) ≠ (s, β) from fun h ↦ hβα (congrArg Prod.snd h).symm])
        (fun hα ↦ absurd (Finset.mem_univ α) hα)]
    simp only [↓reduceIte, hσ_one, CStarMatrix.one_apply]
    rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [Ne.symm hca])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
  simp_rw [hstep]; rw [PiLp.inner_apply]; simp_rw [PiLp.inner_apply, hx_norm]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma pisier_sigma_top_right_eq {m k d q : ℕ}
    (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2)
    (b : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2)
    (σ : FreeGroupCStar m →⋆ₐ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ)
    (σ_ext : B_ell2 →CP CStarMatrix (Fin q) (Fin q) ℂ)
    (hσ_ext_ρ : ∀ a : FreeGroupCStar m, σ_ext (ρ a) = σ a)
    (eW : Fin d → Ell2)
    (x y : PiLp 2 (fun _ : Fin q ↦ PiLp 2 (fun _ : Fin k ↦ Ell2)))
    (hx_rep : ∀ a s, (x a) s = ∑ α : Fin d, ⟪eW α, (x a) s⟫_ℂ • eW α)
    (hy_rep : ∀ c t, (y c) t = ∑ β : Fin d, ⟪eW β, (y c) t⟫_ℂ • eW β) :
    let Hk := PiLp 2 (fun _ : Fin k ↦ Ell2)
    let B_op : Fin (m + 1) → (Hk →L[ℂ] Hk) :=
      fun i ↦ PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := Ell2) (Fin k) (b i)
    let Z : CStarMatrix (Fin q) (Fin q) (Hk →L[ℂ] Hk) :=
      CStarMatrix.ofMatrix (Matrix.of fun a c ↦
        ∑ i : Fin (m + 1), (σ (freeTupleWithOne m i) a c) • B_op i)
    let T_Z : PiLp 2 (fun _ : Fin q ↦ Hk) →L[ℂ] PiLp 2 (fun _ : Fin q ↦ Hk) :=
      PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := Hk) (Fin q) Z
    let M_W : CStarMatrix (Fin k × Fin d) (Fin k × Fin d) B_ell2 :=
      CStarMatrix.ofMatrix (Matrix.of fun p p' ↦
        ∑ i : Fin (m + 1), ⟪eW p.2, b i p.1 p'.1 (eW p'.2)⟫_ℂ • ρ (freeTupleWithOne m i))
    ∑ s : Fin k, ∑ α : Fin d, ∑ a : Fin q,
      ∑ t : Fin k, ∑ β : Fin d, ∑ c : Fin q,
        star ⟪eW α, (x a) s⟫_ℂ * σ_ext (M_W (s, α) (t, β)) a c * ⟪eW β, (y c) t⟫_ℂ =
      ⟪x, T_Z y⟫_ℂ := by
  intro Hk B_op Z T_Z M_W
  have hσ_MW : ∀ (p p' : Fin k × Fin d) (a c : Fin q),
      σ_ext (M_W p p') a c =
        ∑ i : Fin (m + 1), ⟪eW p.2, b i p.1 p'.1 (eW p'.2)⟫_ℂ * σ (freeTupleWithOne m i) a c :=
    fun p p' a c ↦ by
      simp only [M_W, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_sum, map_smul,
        hσ_ext_ρ, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  have hpair : ⟪x, T_Z y⟫_ℂ =
      ∑ a : Fin q, ∑ c : Fin q, ∑ s : Fin k, ∑ t : Fin k,
        ∑ i : Fin (m + 1), σ (freeTupleWithOne m i) a c * ⟪(x a) s, b i s t ((y c) t)⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (T_Z y) a = ∑ c : Fin q, Z a c (y c) from
      ContinuousLinearMap.blockCLM_apply (CStarMatrix.ofMatrix.symm Z) y a, inner_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hZac : (Z a c (y c)) s =
        ∑ i : Fin (m + 1), σ (freeTupleWithOne m i) a c • ∑ t : Fin k, b i s t ((y c) t) := by
      change (∑ i : Fin (m + 1), σ (freeTupleWithOne m i) a c • B_op i) (y c) s = _
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
      rw [show (∑ i : Fin (m + 1), σ (freeTupleWithOne m i) a c • B_op i (y c)) s =
          ∑ i, (σ (freeTupleWithOne m i) a c • B_op i (y c)) s from
        map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin k ↦ Ell2) s) _ Finset.univ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change σ (freeTupleWithOne m i) a c • ((B_op i (y c)) s) = _
      rw [show (B_op i (y c)) s = ∑ t : Fin k, b i s t ((y c) t) from
        ContinuousLinearMap.blockCLM_apply (CStarMatrix.ofMatrix.symm (b i)) (y c) s]
    rw [hZac, inner_sum]; simp only [inner_smul_right, inner_sum,
      Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner_exp : ∀ a c s t i,
      ⟪(x a) s, b i s t ((y c) t)⟫_ℂ =
        ∑ α : Fin d, ∑ β : Fin d,
          star ⟪eW α, (x a) s⟫_ℂ * ⟪eW α, b i s t (eW β)⟫_ℂ * ⟪eW β, (y c) t⟫_ℂ :=
            fun a c s t i ↦ by
    conv_lhs => rw [hx_rep a s, hy_rep c t]
    rw [sum_inner]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.star_def]; ring
  rw [hpair]; simp_rw [hinner_exp, hσ_MW, Finset.mul_sum, Finset.sum_mul]
  let g : Fin k × Fin d × Fin q × Fin k × Fin d × Fin q × Fin (m + 1) → ℂ :=
    fun u ↦ star ⟪eW u.2.1, (x u.2.2.1) u.1⟫_ℂ *
      (⟪eW u.2.1, b u.2.2.2.2.2.2 u.1 u.2.2.2.1 (eW u.2.2.2.2.1)⟫_ℂ *
        σ (freeTupleWithOne m u.2.2.2.2.2.2) u.2.2.1 u.2.2.2.2.2.1) *
      ⟪eW u.2.2.2.2.1, (y u.2.2.2.2.2.1) u.2.2.2.1⟫_ℂ
  let e7 : (Fin k × Fin d × Fin q × Fin k × Fin d × Fin q × Fin (m + 1)) ≃
      (Fin q × Fin q × Fin k × Fin k × Fin (m + 1) × Fin d × Fin d) :=
    { toFun := fun u ↦ (u.2.2.1, u.2.2.2.2.2.1, u.1, u.2.2.2.1, u.2.2.2.2.2.2, u.2.1, u.2.2.2.2.1)
      invFun := fun v ↦ (v.2.2.1, v.2.2.2.2.2.1, v.1, v.2.2.2.1, v.2.2.2.2.2.2, v.2.1, v.2.2.2.2.1)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl }
  have hL : (∑ u, g u) =
      ∑ s : Fin k, ∑ α : Fin d, ∑ a : Fin q,
        ∑ t : Fin k, ∑ β : Fin d, ∑ c : Fin q, ∑ i : Fin (m + 1),
          star ⟪eW α, (x a) s⟫_ℂ *
            (⟪eW α, b i s t (eW β)⟫_ℂ * σ (freeTupleWithOne m i) a c) *
            ⟪eW β, (y c) t⟫_ℂ := by simp only [g, Fintype.sum_prod_type]
  rw [← hL, Fintype.sum_equiv e7 g
    (fun v ↦ σ (freeTupleWithOne m v.2.2.2.2.1) v.1 v.2.1 *
      (star ⟪eW v.2.2.2.2.2.1, (x v.1) v.2.2.1⟫_ℂ *
        ⟪eW v.2.2.2.2.2.1, b v.2.2.2.2.1 v.2.2.1 v.2.2.2.1 (eW v.2.2.2.2.2.2)⟫_ℂ *
        ⟪eW v.2.2.2.2.2.2, (y v.2.1) v.2.2.2.1⟫_ℂ))
    (fun ⟨_, _, _, _, _, _, _⟩ ↦ by simp only [g, e7, Equiv.coe_fn_mk]; ring)]
  simp only [Fintype.sum_prod_type]

/-- Given a UCP map `σ_ext : B_ell2 →CP M_q(ℂ)` extending `σ ∘ ρ⁻¹`, the matrix
`∑ i, σ(u_i) ⊗ B_op i` in `M_q(B(H_k))` is a contraction whenever `‖∑ i, L(ρ(u_i)) R(b_i)‖ ≤ 1`. -/
private lemma pisier_sigma_tensor_norm_le {m k q : ℕ}
    (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) (b : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2)
    (hM_norm : ‖spatialMat ρ b‖ ≤ 1)
    (σ : FreeGroupCStar m →⋆ₐ[ℂ] CStarMatrix (Fin q) (Fin q) ℂ)
    (σ_ext : B_ell2 →CP CStarMatrix (Fin q) (Fin q) ℂ)
    (hσ_ext_ρ : ∀ a : FreeGroupCStar m, σ_ext (ρ a) = σ a) :
    let Hk := PiLp 2 (fun _ : Fin k ↦ Ell2)
    let B_op : Fin (m + 1) → (Hk →L[ℂ] Hk) :=
      fun i ↦ PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := Ell2) (Fin k) (b i)
    ‖(CStarMatrix.ofMatrix (Matrix.of fun a c : Fin q ↦
      ∑ i : Fin (m + 1), (σ (freeTupleWithOne m i) a c) • B_op i) :
      CStarMatrix (Fin q) (Fin q) (Hk →L[ℂ] Hk))‖ ≤ 1 := by
  intro Hk B_op
  have hσ_ext_one : σ_ext 1 = 1 := by rw [← map_one ρ, hσ_ext_ρ, map_one]
  let Z : CStarMatrix (Fin q) (Fin q) (Hk →L[ℂ] Hk) :=
    CStarMatrix.ofMatrix (Matrix.of fun a c ↦
      ∑ i : Fin (m + 1), (σ (freeTupleWithOne m i) a c) • B_op i)
  rw [← CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one]
  let eZq := PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := Hk) (Fin q)
  let T_Z : PiLp 2 (fun _ : Fin q ↦ Hk) →L[ℂ] PiLp 2 (fun _ : Fin q ↦ Hk) := eZq Z
  have hTZ_nn : 0 ≤ CStarMatrix.twoByTwo 1 T_Z (star T_Z) 1 := by
    rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro pair
    let ξ : Fin q → Fin k → Ell2 := fun a s ↦ (pair 0 a) s
    let η : Fin q → Fin k → Ell2 := fun c t ↦ (pair 1 c) t
    let W : Submodule ℂ Ell2 := Submodule.span ℂ
      (Set.range (fun p : Fin q × Fin k ↦ ξ p.1 p.2) ∪
        Set.range (fun p : Fin q × Fin k ↦ η p.1 p.2))
    have : FiniteDimensional ℂ W :=
      FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).union (Set.finite_range _))
    let d : ℕ := Module.finrank ℂ W
    let bW : OrthonormalBasis (Fin d) ℂ W := stdOrthonormalBasis ℂ W
    let eW : Fin d → Ell2 := fun α ↦ (bW α : Ell2)
    have heW : Orthonormal ℂ eW := orthonormal_subtype_basis bW
    have hξ_rep : ∀ a s, (pair 0 a) s = ∑ α : Fin d, ⟪eW α, (pair 0 a) s⟫_ℂ • eW α := fun a s ↦
      (congrArg Subtype.val
        (bW.sum_repr' ⟨ξ a s, Submodule.subset_span (Or.inl ⟨(a, s), rfl⟩)⟩).symm).trans
        (by simp [eW, ξ])
    have hη_rep : ∀ c t, (pair 1 c) t = ∑ β : Fin d, ⟪eW β, (pair 1 c) t⟫_ℂ • eW β := fun c t ↦
      (congrArg Subtype.val
        (bW.sum_repr' ⟨η c t, Submodule.subset_span (Or.inr ⟨(c, t), rfl⟩)⟩).symm).trans
        (by simp [eW, η])
    let M_W : CStarMatrix (Fin k × Fin d) (Fin k × Fin d) B_ell2 :=
      CStarMatrix.ofMatrix (Matrix.of fun p q' ↦
        ∑ i : Fin (m + 1), ⟪eW p.2, b i p.1 q'.1 (eW q'.2)⟫_ℂ • ρ (freeTupleWithOne m i))
    have hσMW_nn : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv
        ((CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.twoByTwo 1 M_W (star M_W) 1)).map σ_ext) :=
      (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr <|
        σ_ext.map_cstarMatrix_nonneg _ <|
          (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr
            (twoByTwo_compress_orthonormal_nonneg ρ b hM_norm heW)
    let v_c : (Fin 2 × Fin k × Fin d) × Fin q → ℂ := fun p ↦
      if p.1.1 = 0 then ⟪eW p.1.2.2, (pair 0 p.2) p.1.2.1⟫_ℂ
      else ⟪eW p.1.2.2, (pair 1 p.2) p.1.2.1⟫_ℂ
    have hσ_starMW : ∀ (p p' : Fin k × Fin d) (a c : Fin q),
        σ_ext ((star M_W) p p') a c = star (σ_ext (M_W p' p) c a) := fun p p' a c ↦ by
      rw [CStarMatrix.star_apply, σ_ext.cstar_map_star, CStarMatrix.star_apply]
    have htop_left := orthonormal_diag_inner_sum_eq heW σ_ext hσ_ext_one (pair 0) hξ_rep
    have hbot_right := orthonormal_diag_inner_sum_eq heW σ_ext hσ_ext_one (pair 1) hη_rep
    have htop_right :=
      pisier_sigma_top_right_eq ρ b σ σ_ext hσ_ext_ρ eW (pair 0) (pair 1) hξ_rep hη_rep
    have hbot_left :
        ∑ s : Fin k, ∑ α : Fin d, ∑ a : Fin q,
          ∑ t : Fin k, ∑ β : Fin d, ∑ c : Fin q,
            star ⟪eW α, (pair 1 a) s⟫_ℂ * σ_ext ((star M_W) (s, α) (t, β)) a c *
              ⟪eW β, (pair 0 c) t⟫_ℂ =
          ⟪pair 1, (star T_Z) (pair 0)⟫_ℂ := by
      have hstar_eq : ⟪pair 1, (star T_Z) (pair 0)⟫_ℂ = star ⟪pair 0, T_Z (pair 1)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← inner_conj_symm]; rfl
      rw [hstar_eq, ← htop_right]; simp_rw [star_sum, star_mul', star_star, hσ_starMW]
      let fL : (Fin k × Fin d × Fin q) × (Fin k × Fin d × Fin q) → ℂ := fun u ↦
        star ⟪eW u.1.2.1, (pair 1 u.1.2.2) u.1.1⟫_ℂ *
          star (σ_ext (M_W (u.2.1, u.2.2.1) (u.1.1, u.1.2.1)) u.2.2.2 u.1.2.2) *
          ⟪eW u.2.2.1, (pair 0 u.2.2.2) u.2.1⟫_ℂ
      let fR : (Fin k × Fin d × Fin q) × (Fin k × Fin d × Fin q) → ℂ := fun u ↦
        ⟪eW u.1.2.1, (pair 0 u.1.2.2) u.1.1⟫_ℂ *
          star (σ_ext (M_W (u.1.1, u.1.2.1) (u.2.1, u.2.2.1)) u.1.2.2 u.2.2.2) *
          star ⟪eW u.2.2.1, (pair 1 u.2.2.2) u.2.1⟫_ℂ
      simpa only [fL, fR, M_W, Fintype.sum_prod_type] using
        Fintype.sum_equiv (Equiv.prodComm _ _) fL fR fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ by
          dsimp only [fL, fR, Equiv.prodComm_apply, Prod.swap_prod_mk]; ring
    have hsum_eq :
        ∑ p : (Fin 2 × Fin k × Fin d) × Fin q,
          ∑ p' : (Fin 2 × Fin k × Fin d) × Fin q,
            star (v_c p) *
              CStarMatrix.blockNonUnitalStarAlgEquiv
                ((CStarMatrix.blockNonUnitalStarAlgEquiv
                  (CStarMatrix.twoByTwo 1 M_W (star M_W) 1)).map σ_ext) p p' * v_c p' =
          ∑ i : Fin 2, ∑ j : Fin 2,
            ⟪pair i, CStarMatrix.twoByTwo 1 T_Z (star T_Z) 1 i j (pair j)⟫_ℂ := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
        CStarMatrix.twoByTwo_apply, v_c, ↓reduceIte, one_ne_zero,
        CStarMatrix.one_apply, one_apply_eq_self]
      simp_rw [Finset.sum_add_distrib]
      rw [htop_left, htop_right, hbot_left, hbot_right]
    rw [← hsum_eq]; exact (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hσMW_nn) v_c
  have hTZ_equiv : (CStarMatrix.twoByTwo 1 Z (star Z) 1).map eZq.toStarAlgHom =
      CStarMatrix.twoByTwo 1 T_Z (star T_Z) 1 := by
    rw [CStarMatrix.map_twoByTwo, map_one, map_star]; rfl
  exact cstarMatrix_nonneg_of_map_injective_starAlgHom eZq.toStarAlgHom eZq.injective
    (hTZ_equiv.symm ▸ hTZ_nn)

private def pisierThetaLin {m k : ℕ} (b : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2) :
    (Fin (m + 1) → ℂ) →ₗ[ℂ]
      (PiLp 2 (fun _ : Fin k ↦ Ell2) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ Ell2)) where
  toFun f :=
    ∑ i : Fin (m + 1), f i • PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := Ell2) (Fin k) (b i)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      add_smul (f i) (g i) (PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := Ell2) (Fin k) (b i))
  map_smul' c f := by simp [mul_smul, Finset.smul_sum]

private lemma pisier_theta_isCompleteContraction {m k : ℕ}
    (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) (hρ_inj : Function.Injective ρ)
    (b : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2) (hM_norm : ‖spatialMat ρ b‖ ≤ 1) :
    (pisierThetaLin b).toContinuousLinearMap.IsCompleteContraction ℂ := by
  let Hk := PiLp 2 (fun _ : Fin k ↦ Ell2)
  let B_op : Fin (m + 1) → (Hk →L[ℂ] Hk) :=
    fun i ↦ PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := Ell2) (Fin k) (b i)
  let Θ := (pisierThetaLin b).toContinuousLinearMap
  refine isCompleteContraction_of_square_unit_bound Θ fun r C hC ↦ ?_
  let C_i : Fin (m + 1) → CStarMatrix (Fin r) (Fin r) ℂ := fun i ↦
    CStarMatrix.ofMatrix (C.map fun f ↦ f i)
  have hC_i : ∀ i : Fin (m + 1), ‖C_i i‖ ≤ 1 := fun i ↦ by
    have hproj := (Pi.matrixNorm_le_iff C zero_le_one).mp hC i
    change ‖CStarMatrix.ofMatrix (C.map fun f ↦ f i)‖ ≤ 1
    rw [← CStarAlgebra.matrixNorm_apply]
    convert hproj using 1
    exact congrArg (fun inst ↦ @OperatorSpace.matrixNorm ℂ ℂ _ _ _ inst r r _)
      CStarAlgebra.instOperatorSpace_eq_self
  let eB := cstarMatrixFinTwoBlockEquiv r
  let W_i : Fin (m + 1) → unitary (CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ) := fun i ↦
    ⟨eB (halmosUnitaryDilation (hC_i i)), Unitary.mem_iff.mpr
      ⟨by rw [← map_star, ← map_mul, star_halmosUnitaryDilation_mul_self, map_one],
       by rw [← map_star, ← map_mul, halmosUnitaryDilation_mul_star_self, map_one]⟩⟩
  let σ : FreeGroupCStar m →⋆ₐ[ℂ] CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    FreeGroupCStar.lift fun j : Fin m ↦ (W_i 0)⁻¹ * W_i j.succ
  have hW0_σ : ∀ i : Fin (m + 1),
      (W_i 0 : CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ) * σ (freeTupleWithOne m i) =
        (W_i i : CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ) := fun i ↦ by
    refine Fin.cases (by simp [freeTupleWithOne]) (fun j ↦ ?_) i
    simp only [freeTupleWithOne, Fin.cases_succ, σ, FreeGroupCStar.lift_freeUnitaryTuple]
    exact congrArg Subtype.val (mul_inv_cancel_left (W_i 0) (W_i j.succ))
  let S : Submodule ℂ B_ell2 := ρ.range.toSubmodule
  have hS : PaperLib.Submodule.IsOperatorSystem S :=
    ⟨⟨1, map_one ρ⟩, by rintro _ ⟨a, rfl⟩; exact ⟨star a, map_star ρ a⟩⟩
  let e_ρ : FreeGroupCStar m ≃ₗ[ℂ] S := LinearEquiv.ofInjective ρ.toLinearMap hρ_inj
  let σ_S : S →ₗ[ℂ] CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    σ.toLinearMap.comp e_ρ.symm.toLinearMap
  have hσ_S_cp : PaperLib.Submodule.IsCompletelyPositiveOn S σ_S := fun l N hN ↦ by
    have hNA_map : (N.map e_ρ.symm).map ρ = N.map S.subtype :=
      CStarMatrix.ext fun p q ↦ congrArg Subtype.val (e_ρ.apply_symm_apply (N p q))
    convert cstarMatrix_map_nonneg_of_starAlgHom σ
      (cstarMatrix_nonneg_of_map_injective_starAlgHom ρ hρ_inj (hNA_map.symm ▸ hN)) using 1
    exact CStarMatrix.ext fun _ _ ↦ rfl
  obtain ⟨σ_ext, hσ_ext⟩ :=
    PaperLib.Submodule.exists_cp_extension_cstarMatrix S hS (2 * r) σ_S hσ_S_cp
  have hσ_ext_ρ : ∀ a : FreeGroupCStar m, σ_ext (ρ a) = σ a := fun a ↦
    (hσ_ext ⟨ρ a, ⟨a, rfl⟩⟩).trans (by change σ (e_ρ.symm (e_ρ a)) = σ a; rw [e_ρ.symm_apply_apply])
  let Z : CStarMatrix (Fin (2 * r)) (Fin (2 * r)) (Hk →L[ℂ] Hk) :=
    CStarMatrix.ofMatrix (Matrix.of fun a c ↦
      ∑ i : Fin (m + 1), (σ (freeTupleWithOne m i) a c) • B_op i)
  have hZ_norm : ‖Z‖ ≤ 1 := pisier_sigma_tensor_norm_le ρ b hM_norm σ σ_ext hσ_ext_ρ
  let U0 : CStarMatrix (Fin (2 * r)) (Fin (2 * r)) (Hk →L[ℂ] Hk) :=
    CStarMatrix.scalarStarAlgHom (Fin (2 * r)) (Hk →L[ℂ] Hk)
      (W_i 0 : CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ)
  let WZ := U0 * Z
  have hWZ_norm : ‖WZ‖ ≤ 1 := by
    have hU0_norm : ‖U0‖ ≤ 1 :=
      (NonUnitalStarAlgHom.norm_apply_le
        (CStarMatrix.scalarStarAlgHom (Fin (2 * r)) (Hk →L[ℂ] Hk)).toNonUnitalStarAlgHom
        (W_i 0 : CStarMatrix (Fin (2 * r))
          (Fin (2 * r)) ℂ)).trans (norm_unitary_le_one_cstar (W_i 0))
    exact (norm_mul_le U0 Z).trans (by nlinarith [norm_nonneg U0, norm_nonneg Z])
  have hWZ_entry : ∀ a c : Fin (2 * r),
      WZ a c = ∑ i : Fin (m + 1),
        ((W_i i : CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ) a c) • B_op i := fun a c ↦ by
    simp only [WZ, U0, Z, CStarMatrix.mul_apply, CStarMatrix.scalarStarAlgHom_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_smul, ← CStarMatrix.mul_apply, hW0_σ i]
  let emb : Fin r ↪ Fin (2 * r) :=
    ⟨fun α ↦ finProdFinEquiv (0, α), fun _ _ h ↦ congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  have hsub : (CStarMatrix.ofMatrix.symm WZ).submatrix emb emb = C.map Θ := by
    refine Matrix.ext fun α β ↦ ?_
    simp only [Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply, hWZ_entry,
      Matrix.map_apply, Θ, LinearMap.coe_toContinuousLinearMap', pisierThetaLin, LinearMap.coe_mk,
      AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiv : ∀ γ : Fin r, (emb γ).divNat = 0 := fun γ ↦
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply ((0 : Fin 2), γ))
    have hmod : ∀ γ : Fin r, (emb γ).modNat = γ := fun γ ↦
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply ((0 : Fin 2), γ))
    rw [show (W_i i : CStarMatrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (emb α) (emb β) = C α β i by
      simp [W_i, eB, cstarMatrixFinTwoBlockEquiv, hdiv, hmod,
        halmosUnitaryDilation_apply_zero_zero, C_i]]
  have hWZ_opNorm : OperatorSpace.matrixNorm ℂ (2 * r) (2 * r) (CStarMatrix.ofMatrix.symm WZ) =
      ‖WZ‖ := by
    rw [← CStarAlgebra.instOperatorSpace_eq_continuousLinearMap,
      CStarAlgebra.matrixNorm_apply]; simp
  exact (hsub ▸ OperatorSpace.matrixNorm_submatrix_embedding_le emb emb _).trans
    (hWZ_opNorm.symm ▸ hWZ_norm)

/-- Pisier's key matrix-norm inequality: for every `k : ℕ` and commuting representations `q, π`,
`‖∑ i, (q(u_i) ⊗ 1_k) π_k(b_i)‖ ≤ ‖∑ i, L(ρ(u_i)) R(b_i)‖`. -/
private lemma pisier_commuting_matrix_norm_le {m k : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) (hρ_inj : Function.Injective ρ)
    (q : FreeGroupCStar m →⋆ₐ[ℂ] (K →L[ℂ] K)) (π : B_ell2 →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hcomm : ∀ (a : FreeGroupCStar m) (b : B_ell2), q a * π b = π b * q a)
    (b : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2) (hM_norm : ‖spatialMat ρ b‖ ≤ 1) :
    ‖(CStarMatrix.ofMatrix (Matrix.of fun s t : Fin k ↦
      ∑ i : Fin (m + 1), q (freeTupleWithOne m i) * π (b i s t)) :
      CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K))‖ ≤ 1 := by
  let Hk := PiLp 2 (fun _ : Fin k ↦ Ell2)
  let B_op : Fin (m + 1) → (Hk →L[ℂ] Hk) :=
    fun i ↦ PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := Ell2) (Fin k) (b i)
  let Θ := (pisierThetaLin b).toContinuousLinearMap
  have hΘ_cc : Θ.IsCompleteContraction ℂ := pisier_theta_isCompleteContraction ρ hρ_inj b hM_norm
  let Θ_top := Θ.comp (⊤ : Submodule ℂ (Fin (m + 1) → ℂ)).subtypeL
  have hΘ_top_cc : Θ_top.IsCompleteContraction ℂ :=
    (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).mpr fun r s X ↦ by
      have hX := (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le Θ).mp hΘ_cc
        r s (X.map (⊤ : Submodule ℂ (Fin (m + 1) → ℂ)).subtype)
      have heq : X.map Θ_top = (X.map (⊤ : Submodule ℂ (Fin (m + 1) → ℂ)).subtype).map Θ := by
        rw [Matrix.map_map]; rfl
      rw [Submodule.matrixNorm_apply, heq]; exact hX
  obtain ⟨K₀, _, _, _, τ, V₁, V₂, hV₁, hV₂, hfac⟩ :=
    exists_haagerup_paulsen_wittstock_contraction (⊤ : Submodule ℂ (Fin (m + 1) → ℂ)) Θ_top
      hΘ_top_cc
  let e_i : Fin (m + 1) → (Fin (m + 1) → ℂ) := fun i ↦ Pi.single i 1
  let P_i : Fin (m + 1) → (K₀ →L[ℂ] K₀) := fun i ↦ τ (e_i i)
  have hP_proj : ∀ i, P_i i * P_i i = P_i i ∧ star (P_i i) = P_i i := fun i ↦
    ⟨by rw [← map_mul]; congr 1; ext j; by_cases hji : j = i <;> simp [e_i, hji],
     by rw [← map_star]; congr 1; ext j; by_cases hji : j = i <;> simp [e_i, hji]⟩
  have hP_sum : ∑ i : Fin (m + 1), P_i i = 1 := by
    rw [← map_sum]; convert map_one τ; ext j; simp [e_i, Pi.single_apply]
  have hB_fac : ∀ i, B_op i = V₁.adjoint.comp ((P_i i).comp V₂) := fun i ↦ by
    have h := hfac ⟨e_i i, Submodule.mem_top⟩
    have hΘ_e : Θ_top ⟨e_i i, Submodule.mem_top⟩ = B_op i := by
      change ∑ j : Fin (m + 1), e_i i j • B_op j = B_op i
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by ext v; simp [e_i, hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [e_i]
    rwa [hΘ_e] at h
  let p_op : Fin (m + 1) → (Hk →L[ℂ] Hk) := fun i ↦ V₁.adjoint.comp ((P_i i).comp V₁)
  let q_op : Fin (m + 1) → (Hk →L[ℂ] Hk) := fun i ↦ V₂.adjoint.comp ((P_i i).comp V₂)
  let eHk := PaperLib.CStarMatrix.blockCLMStarAlgEquiv (Fin k) (H := Ell2)
  let p : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2 := fun i ↦ eHk.symm (p_op i)
  let q_mat : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2 := fun i ↦ eHk.symm (q_op i)
  have hp_sum_le : ∑ i : Fin (m + 1), p i ≤ 1 := by
    rw [← map_sum, ← map_one eHk.symm]
    exact (NonUnitalStarAlgHom.map_le_map_iff eHk.symm.toNonUnitalStarAlgHom
      eHk.symm.injective).mpr (sum_compression_le_one P_i hP_sum V₁ hV₁)
  have hq_sum_le : ∑ i : Fin (m + 1), q_mat i ≤ 1 := by
    rw [← map_sum, ← map_one eHk.symm]
    exact (NonUnitalStarAlgHom.map_le_map_iff eHk.symm.toNonUnitalStarAlgHom
      eHk.symm.injective).mpr (sum_compression_le_one P_i hP_sum V₂ hV₂)
  have htwo_nn : ∀ i : Fin (m + 1),
      0 ≤ CStarMatrix.twoByTwo (p i) (b i) (star (b i)) (q_mat i) := fun i ↦ by
    have hop_nn : 0 ≤ CStarMatrix.twoByTwo (p_op i) (B_op i) (star (B_op i)) (q_op i) := by
      rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ
      have hP_adj : (P_i i).adjoint = P_i i := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact (hP_proj i).2
      have hP_idem : ∀ z : K₀, P_i i (P_i i z) = P_i i z := fun z ↦
        DFunLike.congr_fun (hP_proj i).1 z
      have hcomp : ∀ (W₁ W₂ : Hk →L[ℂ] K₀) (u v : Hk),
          ⟪u, W₁.adjoint (P_i i (W₂ v))⟫_ℂ = ⟪P_i i (W₁ u), P_i i (W₂ v)⟫_ℂ := fun W₁ W₂ u v ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right]
        conv_lhs => rw [← hP_idem (W₂ v)]
        rw [← ContinuousLinearMap.adjoint_inner_left, hP_adj]
      have h00 : ⟪ξ 0, p_op i (ξ 0)⟫_ℂ = ⟪P_i i (V₁ (ξ 0)), P_i i (V₁ (ξ 0))⟫_ℂ :=
        hcomp V₁ V₁ (ξ 0) (ξ 0)
      have h01 : ⟪ξ 0, B_op i (ξ 1)⟫_ℂ = ⟪P_i i (V₁ (ξ 0)), P_i i (V₂ (ξ 1))⟫_ℂ := by
        rw [hB_fac i]; exact hcomp V₁ V₂ (ξ 0) (ξ 1)
      have h10 : ⟪ξ 1, (star (B_op i)) (ξ 0)⟫_ℂ = ⟪P_i i (V₂ (ξ 1)), P_i i (V₁ (ξ 0))⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← inner_conj_symm, h01, inner_conj_symm]
      have h11 : ⟪ξ 1, q_op i (ξ 1)⟫_ℂ = ⟪P_i i (V₂ (ξ 1)), P_i i (V₂ (ξ 1))⟫_ℂ :=
        hcomp V₂ V₂ (ξ 1) (ξ 1)
      have hsum :
          ∑ r : Fin 2, ∑ s : Fin 2,
              ⟪ξ r, CStarMatrix.twoByTwo (p_op i) (B_op i) (star (B_op i)) (q_op i) r s (ξ s)⟫_ℂ =
            ⟪P_i i (V₁ (ξ 0)) + P_i i (V₂ (ξ 1)), P_i i (V₁ (ξ 0)) + P_i i (V₂ (ξ 1))⟫_ℂ := by
        simp only [Fin.sum_univ_two, CStarMatrix.twoByTwo_apply, ↓reduceIte,
          one_ne_zero, h00, h01, h10, h11, inner_add_left, inner_add_right]; ring
      rw [hsum, inner_self_eq_norm_sq_to_K,
        show (RCLike.ofReal ‖P_i i (V₁ (ξ 0)) + P_i i (V₂ (ξ 1))‖ : ℂ) ^ 2 =
          ((‖P_i i (V₁ (ξ 0)) + P_i i (V₂ (ξ 1))‖ ^ 2 : ℝ) : ℂ) from by norm_cast,
        Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨sq_nonneg _, rfl⟩
    have hmap : (CStarMatrix.twoByTwo (p i) (b i) (star (b i)) (q_mat i)).map eHk.toStarAlgHom =
        CStarMatrix.twoByTwo (p_op i) (B_op i) (star (B_op i)) (q_op i) := by
      rw [CStarMatrix.map_twoByTwo, map_star]
      exact congrArg₂ (fun x y ↦ CStarMatrix.twoByTwo x (B_op i) (star (B_op i)) y)
        (eHk.apply_symm_apply (p_op i)) (eHk.apply_symm_apply (q_op i))
    exact cstarMatrix_nonneg_of_map_injective_starAlgHom eHk.toStarAlgHom eHk.injective
      (hmap.symm ▸ hop_nn)
  let π_k := cstarMatrixMapStarAlgHom (ι := Fin k) π
  let U_i : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K) := fun i ↦
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ q (freeTupleWithOne m i))
  have hU_unitary : ∀ i, U_i i * star (U_i i) = 1 := fun i ↦ by
    have hu := (Unitary.mem_iff.mp (freeTupleWithOne_mem_unitary m i)).2
    refine CStarMatrix.ext fun s t ↦ ?_
    simp only [U_i, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
      Matrix.diagonal_apply, CStarMatrix.one_apply]
    rw [Finset.sum_eq_single s (fun r _ hrs ↦ by simp [hrs.symm])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    by_cases hst : s = t
    · subst hst; simp [← map_star, ← map_mul, hu]
    · simp [hst, Ne.symm hst]
  have hU_comm : ∀ i (X : CStarMatrix (Fin k) (Fin k) B_ell2),
      U_i i * π_k X = π_k X * U_i i := fun i X ↦ by
    refine CStarMatrix.ext fun s t ↦ ?_
    simp only [U_i, π_k, cstarMatrixMapStarAlgHom_apply, CStarMatrix.mul_apply,
      CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, CStarMatrix.map_apply]
    rw [Finset.sum_eq_single s (fun r _ hrs ↦ by simp [hrs.symm])
        (fun hs ↦ absurd (Finset.mem_univ s) hs),
      Finset.sum_eq_single t (fun r _ hrt ↦ by simp [hrt])
        (fun ht ↦ absurd (Finset.mem_univ t) ht)]
    simp [hcomm]
  have hterm_nn : ∀ i : Fin (m + 1),
      0 ≤ CStarMatrix.twoByTwo (π_k (p i)) (U_i i * π_k (b i))
        (star (U_i i * π_k (b i))) (π_k (q_mat i)) := fun i ↦ by
    have hπ := cstarMatrix_map_nonneg_of_starAlgHom π_k (htwo_nn i)
    rw [CStarMatrix.map_twoByTwo, map_star] at hπ
    have hconj := star_right_conjugate_nonneg hπ (CStarMatrix.twoByTwo (U_i i) 0 0 1)
    have heq :
        CStarMatrix.twoByTwo (U_i i) 0 0 1 *
            CStarMatrix.twoByTwo (π_k (p i)) (π_k (b i)) (star (π_k (b i))) (π_k (q_mat i)) *
            star (CStarMatrix.twoByTwo (U_i i) 0 0 1) =
          CStarMatrix.twoByTwo (π_k (p i)) (U_i i * π_k (b i))
            (star (U_i i * π_k (b i))) (π_k (q_mat i)) := by
      simp only [CStarMatrix.star_twoByTwo, star_zero, star_one, CStarMatrix.twoByTwo_mul,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, star_mul]
      rw [show U_i i * π_k (p i) * star (U_i i) = π_k (p i) by
        rw [hU_comm i (p i), mul_assoc, hU_unitary i, mul_one]]
    rwa [heq] at hconj
  let P_sum := ∑ i : Fin (m + 1), π_k (p i)
  let Q_sum := ∑ i : Fin (m + 1), π_k (q_mat i)
  let Y := ∑ i : Fin (m + 1), U_i i * π_k (b i)
  have hsum_nn : 0 ≤ CStarMatrix.twoByTwo P_sum Y (star Y) Q_sum := by
    rw [show CStarMatrix.twoByTwo P_sum Y (star Y) Q_sum = ∑ i : Fin (m + 1),
        CStarMatrix.twoByTwo (π_k (p i)) (U_i i * π_k (b i))
          (star (U_i i * π_k (b i))) (π_k (q_mat i)) from
      CStarMatrix.ext fun r c ↦ by
        fin_cases r <;> fin_cases c <;>
          simp [P_sum, Q_sum, Y, CStarMatrix.sum_apply, CStarMatrix.twoByTwo_apply, star_sum]]
    exact Finset.sum_nonneg fun i _ ↦ hterm_nn i
  have hP_le : P_sum ≤ 1 := by
    simpa [P_sum, map_sum, map_one] using OrderHomClass.mono π_k hp_sum_le
  have hQ_le : Q_sum ≤ 1 := by
    simpa [Q_sum, map_sum, map_one] using OrderHomClass.mono π_k hq_sum_le
  have hone_nn : 0 ≤ CStarMatrix.twoByTwo 1 Y (star Y) 1 := by
    have hadd := add_nonneg hsum_nn
      (CStarMatrix.nonneg_twoByTwo_diag_iff.mpr ⟨sub_nonneg.mpr hP_le, sub_nonneg.mpr hQ_le⟩)
    rwa [CStarMatrix.twoByTwo_add, add_zero, add_zero, add_sub_cancel, add_sub_cancel] at hadd
  have hY_norm : ‖Y‖ ≤ 1 := (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one Y).mp hone_nn
  have hY_eq : Y = CStarMatrix.ofMatrix (Matrix.of fun s t : Fin k ↦
      ∑ i : Fin (m + 1), q (freeTupleWithOne m i) * π (b i s t)) := by
    refine CStarMatrix.ext fun s t ↦ ?_
    simp only [Y, U_i, π_k, cstarMatrixMapStarAlgHom_apply, CStarMatrix.sum_apply,
      CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply,
      CStarMatrix.map_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single s (fun r _ hrs ↦ by simp [hrs.symm])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]; simp
  rwa [hY_eq] at hY_norm

end PisierInequality

/-! ### Section 5: Kirchberg's Tensor Product Theorem -/

section KirchbergTheorem

private def spatialAlgebra {m : ℕ} (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) :
    StarSubalgebra ℂ (H2 →L[ℂ] H2) :=
  (StarAlgebra.adjoin ℂ
    (Set.range fun p : FreeGroupCStar m × B_ell2 ↦ spatialLeft (ρ p.1) * spatialRight p.2)
    ).topologicalClosure

private lemma isClosed_spatialAlgebra {m : ℕ} (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) :
    IsClosed (spatialAlgebra ρ : Set (H2 →L[ℂ] H2)) :=
  StarSubalgebra.isClosed_topologicalClosure _

private lemma mem_spatialAlgebra {m : ℕ} (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2)
    (a : FreeGroupCStar m) (b : B_ell2) :
    spatialLeft (ρ a) * spatialRight b ∈ spatialAlgebra ρ :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨(a, b), rfl⟩)

private lemma spatial_exists_ucp_extension {m : ℕ} {D K : Type*}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : FreeGroupCStar m →⋆ₐ[ℂ] B_ell2) (hρ_inj : Function.Injective ρ)
    (q : FreeGroupCStar m →⋆ₐ[ℂ] (K →L[ℂ] K)) (π : B_ell2 →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hcomm : ∀ (a : FreeGroupCStar m) (b : B_ell2), q a * π b = π b * q a)
    (j : D →⋆ₐ[ℂ] (H2 →L[ℂ] H2)) (hj : Function.Injective j)
    (φ_L : FreeGroupCStar m →⋆ₐ[ℂ] D) (φ_R : B_ell2 →⋆ₐ[ℂ] D)
    (hφ_L : ∀ a : FreeGroupCStar m, j (φ_L a) = spatialLeft (ρ a))
    (hφ_R : ∀ b : B_ell2, j (φ_R b) = spatialRight b) :
    ∃ Ψ : D →CP (K →L[ℂ] K), Ψ 1 = 1 ∧
      (∀ i : Fin (m + 1), Ψ (φ_L (freeTupleWithOne m i)) = q (freeTupleWithOne m i)) ∧
      (∀ b : B_ell2, Ψ (φ_R b) = π b) := by
  let ι_E : (Fin (m + 1) → B_ell2) →ₗ[ℂ] D :=
    { toFun := fun b ↦ ∑ i : Fin (m + 1), φ_L (freeTupleWithOne m i) * φ_R (b i)
      map_add' := fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp }
  have hι_j : ∀ b : Fin (m + 1) → B_ell2,
      j (ι_E b) = ∑ i : Fin (m + 1), spatialLeft (ρ (freeTupleWithOne m i)) * spatialRight (b i) :=
    fun b ↦ by
      change j (∑ i : Fin (m + 1), φ_L (freeTupleWithOne m i) * φ_R (b i)) = _
      simp only [map_sum, map_mul, hφ_L, hφ_R]
  have hι_inj : Function.Injective ι_E :=
    (injective_iff_map_eq_zero ι_E).mpr fun b hb ↦ funext fun i ↦
      spatial_freeTupleWithOne_linearIndependent ρ hρ_inj b (by rw [← hι_j b, hb, map_zero]) i
  let E_m : Submodule ℂ D := LinearMap.range ι_E
  let e_E : (Fin (m + 1) → B_ell2) ≃ₗ[ℂ] E_m := LinearEquiv.ofInjective ι_E hι_inj
  have h1_eq : ι_E (Fin.cases 1 (fun _ ↦ 0)) = 1 := by
    change ∑ i : Fin (m + 1), φ_L (freeTupleWithOne m i) * φ_R (Fin.cases 1 (fun _ ↦ 0) i) = 1
    rw [Fin.sum_univ_succ]; simp [freeTupleWithOne]
  have h1_Em : (1 : D) ∈ E_m := ⟨Fin.cases 1 (fun _ ↦ 0), h1_eq⟩
  let Ψ₀_raw : (Fin (m + 1) → B_ell2) →ₗ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun b ↦ ∑ i : Fin (m + 1), q (freeTupleWithOne m i) * π (b i)
      map_add' := fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp }
  let Ψ₀_lin : E_m →ₗ[ℂ] (K →L[ℂ] K) := Ψ₀_raw.comp e_E.symm.toLinearMap
  have hΨ₀_apply : ∀ b : Fin (m + 1) → B_ell2,
      Ψ₀_lin ⟨ι_E b, ⟨b, rfl⟩⟩ = ∑ i : Fin (m + 1), q (freeTupleWithOne m i) * π (b i) := fun b ↦ by
    change Ψ₀_raw (e_E.symm (e_E b)) = _; rw [e_E.symm_apply_apply]; rfl
  have hΨ₀_one : Ψ₀_lin ⟨1, h1_Em⟩ = 1 := by
    rw [show (⟨1, h1_Em⟩ : E_m) = ⟨ι_E (Fin.cases 1 (fun _ ↦ 0)), ⟨_, rfl⟩⟩ from
      Subtype.ext h1_eq.symm, hΨ₀_apply, Fin.sum_univ_succ]
    simp [freeTupleWithOne]
  have hΨ₀_square : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) E_m),
      OperatorSpace.matrixNorm ℂ k k M ≤ 1 →
        OperatorSpace.matrixNorm ℂ k k (M.map Ψ₀_lin) ≤ 1 := fun k M hM ↦ by
    let b : Fin (m + 1) → CStarMatrix (Fin k) (Fin k) B_ell2 := fun i ↦
      CStarMatrix.ofMatrix (Matrix.of fun s t ↦ e_E.symm (M s t) i)
    have hM_eq : (CStarMatrix.ofMatrix (M.map E_m.subtype) : CStarMatrix (Fin k) (Fin k) D).map j =
        spatialMat ρ b := CStarMatrix.ext fun s t ↦ by
      have hst : (e_E (e_E.symm (M s t))).1 = (M s t).1 :=
        congrArg Subtype.val (e_E.apply_symm_apply (M s t))
      change j (M s t).1 = _; rw [← hst]; exact hι_j (e_E.symm (M s t))
    have hM_norm_H2 : ‖spatialMat ρ b‖ ≤ 1 := by
      rw [← hM_eq, cstarMatrix_norm_map_of_injective_starAlgHom j hj]
      simpa only [Submodule.matrixNorm_apply, CStarAlgebra.matrixNorm_apply] using hM
    have hY_eq : (CStarMatrix.ofMatrix (M.map Ψ₀_lin) : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K)) =
        CStarMatrix.ofMatrix (Matrix.of fun s t : Fin k ↦
          ∑ i : Fin (m + 1), q (freeTupleWithOne m i) * π (b i s t)) :=
      CStarMatrix.ext fun s t ↦ by
        have hst : M s t = ⟨ι_E (e_E.symm (M s t)), ⟨e_E.symm (M s t), rfl⟩⟩ :=
          (e_E.apply_symm_apply (M s t)).symm
        change Ψ₀_lin (M s t) = _
        rw [hst, hΨ₀_apply]; rfl
    rw [← CStarAlgebra.instOperatorSpace_eq_continuousLinearMap, CStarAlgebra.matrixNorm_apply,
      hY_eq]
    exact pisier_commuting_matrix_norm_le ρ hρ_inj q π hcomm b hM_norm_H2
  let Ψ₀ : E_m →L[ℂ] (K →L[ℂ] K) := Ψ₀_lin.mkContinuous 1 fun x ↦ by
    have h1 := matrixNorm_le_of_square_unit_bound Ψ₀_lin hΨ₀_square 1
      (Matrix.of fun _ _ : Fin 1 ↦ x)
    have hL : OperatorSpace.matrixNorm ℂ 1 1 ((Matrix.of fun _ _ : Fin 1 ↦ x).map Ψ₀_lin) =
        ‖Ψ₀_lin x‖ := by rw [OperatorSpace.matrixNorm_one_one_eq]; rfl
    rwa [hL, OperatorSpace.matrixNorm_one_one x] at h1
  obtain ⟨Ψ, hΨ1, hΨ_ext⟩ := exists_ucp_extension_of_unital_completeContraction E_m h1_Em Ψ₀ hΨ₀_one
    (isCompleteContraction_of_square_unit_bound Ψ₀ hΨ₀_square)
  refine ⟨Ψ, hΨ1, fun i ↦ ?_, fun b ↦ ?_⟩
  · let bi : Fin (m + 1) → B_ell2 := Pi.single i 1
    have hmem_u : φ_L (freeTupleWithOne m i) = ι_E bi := by
      change _ = ∑ r : Fin (m + 1), φ_L (freeTupleWithOne m r) * φ_R (bi r)
      rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [bi, Pi.single_eq_of_ne hri])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [bi]
    rw [hmem_u, hΨ_ext ⟨ι_E bi, ⟨bi, rfl⟩⟩]
    change Ψ₀_lin ⟨ι_E bi, ⟨bi, rfl⟩⟩ = _
    rw [hΨ₀_apply bi, Finset.sum_eq_single i (fun r _ hri ↦ by simp [bi, Pi.single_eq_of_ne hri])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [bi]
  · let bb : Fin (m + 1) → B_ell2 := Fin.cases b (fun _ ↦ 0)
    have hmem_b : φ_R b = ι_E bb := by
      change _ = ∑ r : Fin (m + 1), φ_L (freeTupleWithOne m r) * φ_R (bb r)
      rw [Fin.sum_univ_succ]; simp [bb, freeTupleWithOne]
    rw [hmem_b, hΨ_ext ⟨ι_E bb, ⟨bb, rfl⟩⟩]
    change Ψ₀_lin ⟨ι_E bb, ⟨bb, rfl⟩⟩ = _
    rw [hΨ₀_apply bb, Fin.sum_univ_succ]; simp [bb, freeTupleWithOne]

private lemma spatial_ucp_eq_commuting_mul {m : ℕ} {D K : Type*}
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (q : FreeGroupCStar m →⋆ₐ[ℂ] (K →L[ℂ] K)) (π : B_ell2 →⋆ₐ[ℂ] (K →L[ℂ] K))
    (φ_L : FreeGroupCStar m →⋆ₐ[ℂ] D) (φ_R : B_ell2 →⋆ₐ[ℂ] D)
    (Ψ : D →CP (K →L[ℂ] K)) (hΨ1 : Ψ 1 = 1)
    (hΨ_u : ∀ i : Fin (m + 1), Ψ (φ_L (freeTupleWithOne m i)) = q (freeTupleWithOne m i))
    (hΨ_b : ∀ b : B_ell2, Ψ (φ_R b) = π b) :
    ∀ (a : FreeGroupCStar m) (b : B_ell2), Ψ (φ_L a * φ_R b) = q a * π b := by
  have hΨ_φL_u : ∀ j : Fin m, Ψ (φ_L (freeUnitaryTuple m j)) = q (freeUnitaryTuple m j) := fun j ↦
    hΨ_u j.succ
  have hmd_u : ∀ j : Fin m,
      φ_L (freeUnitaryTuple m j) ∈ Ψ.cstarMultiplicativeDomain hΨ1 := fun j ↦ by
    have hu := Unitary.mem_iff.mp (freeUnitaryTuple_mem_unitary m j)
    rw [CompletelyPositiveMap.mem_cstarMultiplicativeDomain_iff]
    exact ⟨by rw [← map_star, ← map_mul, hu.1, map_one, hΨ1, hΨ_φL_u j, ← map_star, ← map_mul,
        hu.1, map_one],
      by rw [← map_star, ← map_mul, hu.2, map_one, hΨ1, hΨ_φL_u j, ← map_star, ← map_mul,
        hu.2, map_one]⟩
  let S_A : StarSubalgebra ℂ (FreeGroupCStar m) := (Ψ.cstarMultiplicativeDomain hΨ1).comap φ_L
  have hφL_cont : Continuous φ_L :=
    (φ_L.toLinearMap.mkContinuous 1 fun a ↦ by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le φ_L.toNonUnitalStarAlgHom a).continuous
  have hφL_md : ∀ a : FreeGroupCStar m, φ_L a ∈ Ψ.cstarMultiplicativeDomain hΨ1 := by
    let _ : IsClosed (S_A : Set (FreeGroupCStar m)) :=
      (Ψ.isClosed_cstarMultiplicativeDomain hΨ1).preimage hφL_cont
    let v : Fin m → unitary S_A := fun j ↦
      ⟨⟨freeUnitaryTuple m j, hmd_u j⟩, by
        have hu := Unitary.mem_iff.mp (freeUnitaryTuple_mem_unitary m j)
        exact Unitary.mem_iff.mpr ⟨Subtype.ext hu.1, Subtype.ext hu.2⟩⟩
    have hid : S_A.subtype.comp (FreeGroupCStar.lift v) = StarAlgHom.id ℂ (FreeGroupCStar m) :=
      FreeGroupCStar.hom_ext fun j ↦ by simp [v]
    intro a
    have ha : a = (FreeGroupCStar.lift v a : FreeGroupCStar m) := (DFunLike.congr_fun hid a).symm
    rw [ha]; exact (FreeGroupCStar.lift v a).2
  have hΨ_L : ∀ a : FreeGroupCStar m, Ψ (φ_L a) = q a := fun a ↦
    DFunLike.congr_fun
      (FreeGroupCStar.hom_ext (φ := (Ψ.cstarMultiplicativeDomainStarAlgHom hΨ1).comp
        (φ_L.codRestrict _ hφL_md)) (ψ := q) fun j ↦ hΨ_φL_u j) a
  intro a b
  rw [Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ1 (hφL_md a), hΨ_L a, hΨ_b b]

/-- **Kirchberg's tensor product theorem for $C^*(\mathbb{F}_m) \otimes \mathcal{B}(\ell^2)$**
(Kirchberg 1993; Pisier 1996, *J. Operator Theory* **35**, 317–329): for every $m \in \mathbb{N}$
and every commuting pair of unital $*$-representations
$q : C^*(\mathbb{F}_m) \to \mathcal{B}(K)$ and $\pi : \mathcal{B}(\ell^2(\mathbb{N})) \to
\mathcal{B}(K)$, the multiplication map $a \otimes b \mapsto q(a)\pi(b)$ sends the minimal
operator-system tensor cone $C_n^{\min}(C^*(\mathbb{F}_m), \mathcal{B}(\ell^2(\mathbb{N})))$
into the positive cone of $M_n(\mathcal{B}(K))$. -/
theorem kirchberg_freeGroupCStar_commuting_nonneg (m : ℕ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (q : FreeGroupCStar m →⋆ₐ[ℂ] (K →L[ℂ] K))
    (π : (Ell2 →L[ℂ] Ell2) →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hcomm : ∀ (a : FreeGroupCStar m) (b : Ell2 →L[ℂ] Ell2), q a * π b = π b * q a)
    {n : ℕ} {X : CStarMatrix (Fin n) (Fin n)
      ((⊤ : Submodule ℂ (FreeGroupCStar m)) ⊗[ℂ] (Ell2 →L[ℂ] Ell2))}
    (hX : X ∈ Submodule.OpSysTensorMinCone (⊤ : Submodule ℂ (FreeGroupCStar m))
      PaperLib.Submodule.isOperatorSystem_top (Ell2 →L[ℂ] Ell2) n) :
    0 ≤ X.map (TensorProduct.lift
      ({ toFun := fun a : (⊤ : Submodule ℂ (FreeGroupCStar m)) ↦
           { toFun := fun b : Ell2 →L[ℂ] Ell2 ↦ q a.1 * π b
             map_add' := fun _ _ ↦ by simp [mul_add]
             map_smul' := fun _ _ ↦ by simp }
         map_add' := fun _ _ ↦ by ext; simp [add_mul]
         map_smul' := fun _ _ ↦ by ext; simp } :
        (⊤ : Submodule ℂ (FreeGroupCStar m)) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] (K →L[ℂ] K))) := by
  obtain ⟨ρ, _, hρ_inj, _⟩ :=
    exists_faithful_rep_ell2_disjoint_compact (A := FreeGroupCStar m)
  let _ : IsClosed (spatialAlgebra ρ : Set (H2 →L[ℂ] H2)) := isClosed_spatialAlgebra ρ
  let _ : PartialOrder (spatialAlgebra ρ) := CStarAlgebra.spectralOrder (spatialAlgebra ρ)
  have _ : StarOrderedRing (spatialAlgebra ρ) := CStarAlgebra.spectralOrderedRing (spatialAlgebra ρ)
  let φ_L : FreeGroupCStar m →⋆ₐ[ℂ] spatialAlgebra ρ :=
    (spatialLeft.comp ρ).codRestrict (spatialAlgebra ρ) fun a ↦ by
      simpa using mem_spatialAlgebra ρ a 1
  let φ_R : B_ell2 →⋆ₐ[ℂ] spatialAlgebra ρ :=
    spatialRight.codRestrict (spatialAlgebra ρ) fun b ↦ by simpa using mem_spatialAlgebra ρ 1 b
  let θ_D : ((⊤ : Submodule ℂ (FreeGroupCStar m)) ⊗[ℂ] B_ell2) →ₗ[ℂ] spatialAlgebra ρ :=
    TensorProduct.lift
      ({ toFun := fun a : (⊤ : Submodule ℂ (FreeGroupCStar m)) ↦
           { toFun := fun b : B_ell2 ↦ φ_L a.1 * φ_R b
             map_add' := fun _ _ ↦ by simp [mul_add]
             map_smul' := fun _ _ ↦ by simp }
         map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
         map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp } :
        (⊤ : Submodule ℂ (FreeGroupCStar m)) →ₗ[ℂ] B_ell2 →ₗ[ℂ] spatialAlgebra ρ)
  have hθ_sub : (spatialAlgebra ρ).subtype.toLinearMap.comp θ_D = spatialTheta ρ := by ext a b; rfl
  have hX_D : 0 ≤ X.map θ_D := cstarMatrix_nonneg_of_map_injective_starAlgHom
    (spatialAlgebra ρ).subtype Subtype.val_injective
    (by
      have hmap : (X.map θ_D).map (spatialAlgebra ρ).subtype = X.map (spatialTheta ρ) :=
        CStarMatrix.ext fun i j ↦ DFunLike.congr_fun hθ_sub (X i j)
      exact hmap.symm ▸ spatialTheta_nonneg_of_mem_opSysTensorMinCone ρ hX)
  obtain ⟨Ψ, hΨ1, hΨ_u, hΨ_b⟩ := spatial_exists_ucp_extension ρ hρ_inj q π hcomm
    (spatialAlgebra ρ).subtype Subtype.val_injective φ_L φ_R (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hΨ_mul := spatial_ucp_eq_commuting_mul q π φ_L φ_R Ψ hΨ1 hΨ_u hΨ_b
  let bil : (⊤ : Submodule ℂ (FreeGroupCStar m)) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun a : (⊤ : Submodule ℂ (FreeGroupCStar m)) ↦
        { toFun := fun b : Ell2 →L[ℂ] Ell2 ↦ q a.1 * π b
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp }
  have hΨ_θ : ∀ t : (⊤ : Submodule ℂ (FreeGroupCStar m)) ⊗[ℂ] B_ell2,
      Ψ (θ_D t) = TensorProduct.lift bil t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b => exact hΨ_mul a.1 b
    | add x y hx hy => simp only [map_add, hx, hy]
  have hpos := Ψ.map_cstarMatrix_nonneg (X.map θ_D) hX_D
  have hmap_eq : (X.map θ_D).map Ψ = X.map (TensorProduct.lift bil) :=
    CStarMatrix.ext fun i j ↦ hΨ_θ (X i j)
  rwa [hmap_eq] at hpos

end KirchbergTheorem

end PaperLib.CStarAlgebra

end
