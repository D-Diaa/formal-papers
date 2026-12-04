module

public import PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
public import PaperLib.Geometry.Convex.CentroaffineSupport.SphericalCalculus
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Cone-Volume Measure, Support Dirichlet Pairing, and Support Laplacian on $\mathbb{S}^n$

This module develops the centroaffine differential and integral operators associated to a $C^2_+$
convex body $K \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$) on the unit sphere $\mathbb{S}^n$:

- **Endomorphism mixed discriminant trace identity, concavity, and rank-zero rigidity**:
  `LinearMap.mixedDiscriminant_update_eq_trace` ($D(B, A, \dots, A) = m^{-1} \det(A)\,
  \mathrm{tr}(A^{-1} B)$), `LinearMap.mixedDiscriminant_two_nonpos_of_one_eq_zero`
  ($D(B, A, \dots, A) = 0 \implies D(B, B, A, \dots, A) \le 0$ for symmetric $B$ and symmetric
  positive definite $A$), and `LinearMap.eq_zero_of_mixedDiscriminant_eq_zero`
  ($D(B, A, \dots, A) = D(B, B, A, \dots, A) = 0 \implies B = 0$).
- **Inverse tangential Hessian, cone-volume measure, Dirichlet pairing, and support Laplacian**:
  `ConvexBody.tangentialHessianInv`, `ConvexBody.coneVolumeMeasure`
  ($\mathrm{d}V_K = h_K \det(A[h_K])\,\mathrm{d}\mu$), total mass
  `ConvexBody.coneVolumeMeasure_real_univ` ($V_K(\mathbb{S}^n) = (n + 1)\,\mathrm{vol}(K)$),
  centroid identity `ConvexBody.integral_inv_innerSupportFun_mul_inner_coneVolumeMeasure`,
  support Dirichlet pairing `ConvexBody.supportDirichletPairing` ($\mathcal{E}_K(f_1, f_2)$), and
  support Laplacian `ConvexBody.supportLaplacian` ($L_K f$).
- **Bilinear form representation and carré du champ**:
  carré-du-champ formula `ConvexBody.IsC2Plus.supportLaplacian_mul`
  ($L_K(f_1 f_2) = f_1 L_K f_2 + f_2 L_K f_1 + 2 \mathcal{E}_K(f_1, f_2)$); self-adjointness,
  zero-integral property, and $C^2$/$C^1$ integration by parts are developed in
  `PaperLib.Geometry.Convex.CentroaffineSupport.SupportLaplacianIBP`.

## Main declarations

- `LinearMap.mixedDiscriminant_update_eq_trace`,
  `LinearMap.mixedDiscriminant_two_nonpos_of_one_eq_zero`,
  `LinearMap.eq_zero_of_mixedDiscriminant_eq_zero`
- `ConvexBody.tangentialHessianInv`, `ConvexBody.coneVolumeMeasure`,
  `ConvexBody.coneVolumeMeasure_unitBall`, `ConvexBody.coneVolumeMeasure_real_univ`,
  `ConvexBody.coneVolumeMeasure_real_univ_pos`,
  `ConvexBody.integral_inv_innerSupportFun_mul_inner_coneVolumeMeasure`
- `ConvexBody.supportDirichletPairing`, `ConvexBody.supportLaplacian`,
  `ConvexBody.IsC2Plus.supportLaplacian_const`, `ConvexBody.IsC2Plus.supportLaplacian_add`,
  `ConvexBody.IsC2Plus.supportLaplacian_smul`, `ConvexBody.IsC2Plus.supportLaplacian_mul`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Manifold Matrix Pointwise
  RealInnerProductSpace

/-! ### Section 1: Endomorphism mixed discriminant trace identity and rigidity -/

namespace LinearMap

section MixedDiscriminantTrace

/-- For an endomorphism `A : W →ₗ[ℝ] W` with left inverse `A_inv ∘ₗ A = LinearMap.id` and any
`B : W →ₗ[ℝ] W` on a finite-dimensional real vector space `W`, replacing slot `i` of the constant
tuple `fun _ ↦ A` by `B` yields
`(1 / finrank ℝ W) * LinearMap.det A * LinearMap.trace ℝ W (A_inv ∘ₗ B)`. -/
theorem mixedDiscriminant_update_eq_trace {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (i : Fin (Module.finrank ℝ W)) {A A_inv B : W →ₗ[ℝ] W}
    (hinv : A_inv ∘ₗ A = LinearMap.id) :
    LinearMap.mixedDiscriminant (Function.update (fun _ ↦ A) i B) =
      (1 / (Module.finrank ℝ W : ℝ)) * LinearMap.det A * LinearMap.trace ℝ W (A_inv ∘ₗ B) := by
  let b := Module.finBasis ℝ W
  let m := Module.finrank ℝ W
  let MA := LinearMap.toMatrix b b A
  let Minv := LinearMap.toMatrix b b A_inv
  have hmul : Minv * MA = 1 := by rw [← LinearMap.toMatrix_comp, hinv, LinearMap.toMatrix_id]
  have hdet_mul : MA.det * Minv.det = 1 := by
    rw [← Matrix.det_mul, mul_eq_one_comm.mp hmul, Matrix.det_one]
  have hmd := Matrix.mixedDiscriminant_mul_left_right
    (fun j : Fin m ↦ LinearMap.toMatrix b b (Function.update (fun _ ↦ A) i B j)) Minv 1
  have hupd :
      (fun j : Fin m ↦ Minv * LinearMap.toMatrix b b (Function.update (fun _ ↦ A) i B j) * 1) =
        Function.update (fun _ : Fin m ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) i
          (Minv * LinearMap.toMatrix b b B) := by
    funext j; by_cases hj : j = i
    · subst hj; simp [Minv]
    · simp [Function.update_of_ne hj, MA, Minv, hmul]
  rw [hupd, Matrix.mixedDiscriminant_update_one, Matrix.det_one, mul_one,
    ← LinearMap.toMatrix_comp, ← LinearMap.trace_eq_matrix_trace ℝ b,
    ← LinearMap.mixedDiscriminant_eq_matrix_mixedDiscriminant b] at hmd
  calc LinearMap.mixedDiscriminant (Function.update (fun _ ↦ A) i B)
      = MA.det * (Minv.det * LinearMap.mixedDiscriminant (Function.update (fun _ ↦ A) i B)) := by
          rw [← mul_assoc, hdet_mul, one_mul]
    _ = MA.det * ((1 / (m : ℝ)) * LinearMap.trace ℝ W (A_inv ∘ₗ B)) := by rw [← hmd]
    _ = (1 / (m : ℝ)) * LinearMap.det A * LinearMap.trace ℝ W (A_inv ∘ₗ B) := by
          rw [← LinearMap.det_toMatrix b A]; ring

private lemma sum_perm_mul_eval_zero_one {k : ℕ} (μ : Fin (k + 2) → ℝ) :
    ∑ τ : Equiv.Perm (Fin (k + 2)), μ (τ 0) * μ (τ 1) =
      (k.factorial : ℝ) * ∑ j : Fin (k + 2), ∑ r ∈ Finset.univ.erase j, μ j * μ r := by
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := k + 1)).symm]
  let f1 : Fin (k + 2) × Equiv.Perm (Fin (k + 1)) → ℝ := fun p ↦
    μ (Equiv.Perm.decomposeFin.symm p 0) * μ (Equiv.Perm.decomposeFin.symm p 1)
  change ∑ x : Fin (k + 2) × Equiv.Perm (Fin (k + 1)), f1 x = _
  rw [Fintype.sum_prod_type f1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := k)).symm]
  let f2 : Fin (k + 1) × Equiv.Perm (Fin k) → ℝ := fun p ↦
    μ (Equiv.Perm.decomposeFin.symm (j, Equiv.Perm.decomposeFin.symm p) 0) *
      μ (Equiv.Perm.decomposeFin.symm (j, Equiv.Perm.decomposeFin.symm p) 1)
  change ∑ x : Fin (k + 1) × Equiv.Perm (Fin k), f2 x = _
  rw [Fintype.sum_prod_type f2, Finset.mul_sum]
  refine Finset.sum_bij (fun r _ ↦ (Equiv.swap (0 : Fin (k + 2)) j) r.succ)
    (fun r _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero r
      ((Equiv.swap (0 : Fin (k + 2)) j).injective (h.trans (Equiv.swap_apply_left 0 j).symm)),
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ ((Equiv.swap (0 : Fin (k + 2)) j).injective h))
    (fun s hs ↦ ?_) (fun r _ ↦ ?_)
  · have hsw_ne : (Equiv.swap (0 : Fin (k + 2)) j) s ≠ 0 := fun h ↦
      Finset.ne_of_mem_erase hs ((Equiv.swap (0 : Fin (k + 2)) j).injective
        (h.trans (Equiv.swap_apply_right 0 j).symm))
    obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hsw_ne
    exact ⟨r, Finset.mem_univ r, by rw [hr, Equiv.swap_apply_self]⟩
  · have h1 : (1 : Fin (k + 2)) = Fin.succ (0 : Fin (k + 1)) := rfl
    simp only [f2, h1, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma mixedDiscriminant_diagonal_two_eq {k : ℕ} (μ : Fin (k + 2) → ℝ) :
    Matrix.mixedDiscriminant
        (fun i : Fin (k + 2) ↦ if i.1 ≤ 1 then Matrix.diagonal μ else 1) =
      (1 / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) *
        ((∑ j : Fin (k + 2), μ j) ^ 2 - ∑ j : Fin (k + 2), μ j ^ 2) := by
  let d : Fin (k + 2) → Fin (k + 2) → ℝ := fun i s ↦ if i.1 ≤ 1 then μ s else 1
  have hmat :
      (fun i : Fin (k + 2) ↦ if i.1 ≤ 1 then Matrix.diagonal μ else 1) =
        fun i ↦ Matrix.diagonal (d i) := by
    funext i; by_cases hi : i.1 ≤ 1 <;> simp [d, hi, Matrix.diagonal_one]
  rw [hmat, Matrix.mixedDiscriminant_diagonal]
  have hprod (τ : Equiv.Perm (Fin (k + 2))) :
      ∏ s : Fin (k + 2), d (τ s) s = μ (τ.symm 0) * μ (τ.symm 1) := by
    let i0 : Fin (k + 2) := ⟨0, by omega⟩; let i1 : Fin (k + 2) := ⟨1, by omega⟩
    have hi01 : τ.symm i0 ≠ τ.symm i1 := fun h ↦ by
      have := congrArg Fin.val (τ.symm.injective h); simp [i0, i1] at this
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (τ.symm i0)),
      ← Finset.mul_prod_erase (Finset.univ.erase (τ.symm i0)) _
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩)]
    have hrest : ∏ s ∈ (Finset.univ.erase (τ.symm i0)).erase (τ.symm i1), d (τ s) s = 1 :=
      Finset.prod_eq_one fun s hs ↦ by
        have hs1 : s ≠ τ.symm i1 := (Finset.mem_erase.mp hs).1
        have hs0 : s ≠ τ.symm i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        have hτ0 : (τ s).1 ≠ 0 := fun h ↦ hs0 (τ.symm_apply_eq.mpr (Fin.ext h.symm)).symm
        have hτ1 : (τ s).1 ≠ 1 := fun h ↦ hs1 (τ.symm_apply_eq.mpr (Fin.ext h.symm)).symm
        simp [d, show ¬((τ s).1 ≤ 1) by omega]
    simp only [d, τ.apply_symm_apply, show i0.1 ≤ 1 by simp [i0], show i1.1 ≤ 1 by simp [i1],
      ↓reduceIte, hrest, mul_one]; rfl
  simp_rw [hprod]
  let invPerm : Equiv.Perm (Fin (k + 2)) ≃ Equiv.Perm (Fin (k + 2)) :=
    { toFun := Equiv.symm, invFun := Equiv.symm,
      left_inv := Equiv.symm_symm, right_inv := Equiv.symm_symm }
  change 1 / (((k + 2).factorial : ℕ) : ℝ) * ∑ τ, μ (invPerm τ 0) * μ (invPerm τ 1) = _
  rw [Equiv.sum_comp invPerm (fun τ ↦ μ (τ 0) * μ (τ 1)), sum_perm_mul_eval_zero_one]
  have hfac : (((k + 2).factorial : ℕ) : ℝ) =
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; ring
  have hsq :
      ∑ j : Fin (k + 2), ∑ r ∈ Finset.univ.erase j, μ j * μ r =
        (∑ j : Fin (k + 2), μ j) ^ 2 - ∑ j : Fin (k + 2), μ j ^ 2 := by
    have h1 : (∑ j : Fin (k + 2), μ j) ^ 2 =
        (∑ j : Fin (k + 2), μ j ^ 2) +
          ∑ j : Fin (k + 2), ∑ r ∈ Finset.univ.erase j, μ j * μ r := by
      calc (∑ j : Fin (k + 2), μ j) ^ 2
          = (∑ j : Fin (k + 2), μ j) * (∑ r : Fin (k + 2), μ r) := sq _
        _ = ∑ j : Fin (k + 2), μ j * (∑ r : Fin (k + 2), μ r) := Finset.sum_mul _ _ _
        _ = (∑ j : Fin (k + 2), μ j ^ 2) +
              ∑ j : Fin (k + 2), ∑ r ∈ Finset.univ.erase j, μ j * μ r := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), sq]
    linarith
  rw [hfac, hsq]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma symmetric_two_mixedDiscriminant_eigenvalues {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}
    (hdim : Module.finrank ℝ W = k + 2) {A B : W →ₗ[ℝ] W}
    (hA_sym : A.IsSymmetric) (hA_pos : ∀ v : W, v ≠ 0 → 0 < ⟪A v, v⟫)
    (hB_sym : B.IsSymmetric) :
    ∃ μ : Fin (k + 2) → ℝ,
      LinearMap.mixedDiscriminant
          (fun j : Fin (Module.finrank ℝ W) ↦ if j.1 = 0 then B else A) =
        LinearMap.det A * ((1 / ((k + 2 : ℕ) : ℝ)) * ∑ j, μ j) ∧
      LinearMap.mixedDiscriminant
          (fun j : Fin (Module.finrank ℝ W) ↦ if j.1 ≤ 1 then B else A) =
        LinearMap.det A * ((1 / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) *
          ((∑ j, μ j) ^ 2 - ∑ j, μ j ^ 2)) ∧
      (B = 0 ↔ ∀ j, μ j = 0) := by
  let b := hA_sym.eigenvectorBasis rfl
  let lam : Fin (Module.finrank ℝ W) → ℝ := hA_sym.eigenvalues rfl
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ by
    have hb_ne : b j ≠ 0 := fun h0 ↦ by
      have hn := b.orthonormal.1 j; rw [h0, norm_zero] at hn; norm_num at hn
    have hp := hA_pos (b j) hb_ne
    rwa [hA_sym.apply_eigenvectorBasis rfl j, real_inner_smul_left,
      real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one] at hp
  let D : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ :=
    Matrix.diagonal (fun j ↦ (Real.sqrt (lam j))⁻¹)
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      inv_ne_zero (Real.sqrt_pos.mpr (hlam_pos j)).ne'
  let MA := LinearMap.toMatrix b.toBasis b.toBasis A
  let MB := LinearMap.toMatrix b.toBasis b.toBasis B
  have hMA_eq : MA = Matrix.diagonal lam := hA_sym.toMatrix_eigenvectorBasis rfl
  have hDAD : D * MA * D = 1 := by
    rw [hMA_eq]; ext r c; by_cases hrc : r = c
    · subst hrc; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq]
      calc (Real.sqrt (lam r))⁻¹ * lam r * (Real.sqrt (lam r))⁻¹
          = lam r * (Real.sqrt (lam r) ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
        _ = 1 := by rw [Real.sq_sqrt (hlam_pos r).le, mul_inv_cancel₀ (hlam_pos r).ne']
    · simp [D, hrc]
  have hdet_A : LinearMap.det A * D.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hDAD
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one, LinearMap.det_toMatrix] at h1
    linarith [show D.det * LinearMap.det A * D.det = LinearMap.det A * D.det ^ 2 by ring]
  let C : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ := D * MB * D
  have hC_herm : C.IsHermitian := by
    have hMB_sym : MB.IsSymm := by
      ext r c; simp only [MB, Matrix.transpose_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]
      rw [b.repr_apply_apply, b.repr_apply_apply]
      exact (real_inner_comm _ _).trans (hB_sym (b r) (b c))
    have hD_tr : Dᵀ = D := Matrix.diagonal_transpose _
    have hC_sym : C.IsSymm := by
      dsimp only [C]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hMB_sym.eq,
        hD_tr, Matrix.mul_assoc]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC_sym.eq
  let U : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ :=
    (star hC_herm.eigenvectorUnitary :
      Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ)
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin (Module.finrank ℝ W)) ℝ :=
    ⟨by simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self (star hC_herm.eigenvectorUnitary),
     by simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self (star hC_herm.eigenvectorUnitary)⟩
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (star hC_herm.eigenvectorUnitary)
  let μ : Fin (Module.finrank ℝ W) → ℝ := hC_herm.eigenvalues
  have hUCU : U * C * Uᵀ = Matrix.diagonal μ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary hC_herm
  have hbridge (P : Fin (Module.finrank ℝ W) → Prop) [DecidablePred P] :
      LinearMap.mixedDiscriminant
          (fun i : Fin (Module.finrank ℝ W) ↦ if P i then B else A) =
        LinearMap.det A *
          Matrix.mixedDiscriminant
            (fun i : Fin (Module.finrank ℝ W) ↦ if P i then Matrix.diagonal μ else 1) := by
    have hmd1 := Matrix.mixedDiscriminant_mul_left_right
      (fun i : Fin (Module.finrank ℝ W) ↦ if P i then MB else MA) D D
    have hfun1 : (fun i : Fin (Module.finrank ℝ W) ↦ D * (if P i then MB else MA) * D) =
        fun i ↦ if P i then C else 1 := by funext i; by_cases hi : P i <;> simp [hi, C, hDAD]
    have horig :
        (fun i : Fin (Module.finrank ℝ W) ↦
          LinearMap.toMatrix b.toBasis b.toBasis (if P i then B else A)) =
        fun i ↦ if P i then MB else MA := by funext i; by_cases hi : P i <;> simp [hi, MA, MB]
    rw [hfun1, ← sq] at hmd1
    conv_rhs at hmd1 =>
      rw [← horig, ← LinearMap.mixedDiscriminant_eq_matrix_mixedDiscriminant b.toBasis]
    have hmd2 := Matrix.mixedDiscriminant_orthogonal_conj
      (fun i : Fin (Module.finrank ℝ W) ↦ if P i then C else 1) hU_orth
    have hfun2 : (fun i : Fin (Module.finrank ℝ W) ↦ U * (if P i then C else 1) * Uᵀ) =
        fun i ↦ if P i then Matrix.diagonal μ else 1 := by
      funext i; by_cases hi : P i <;> simp [hi, hUCU, hUU]
    rw [hfun2] at hmd2
    calc LinearMap.mixedDiscriminant
            (fun i : Fin (Module.finrank ℝ W) ↦ if P i then B else A)
        = LinearMap.det A * (D.det ^ 2 *
            LinearMap.mixedDiscriminant
              (fun i : Fin (Module.finrank ℝ W) ↦ if P i then B else A)) := by
            rw [← mul_assoc, hdet_A, one_mul]
      _ = LinearMap.det A *
            Matrix.mixedDiscriminant (fun i : Fin (Module.finrank ℝ W) ↦ if P i then C else 1) := by
            rw [← hmd1]
      _ = LinearMap.det A *
            Matrix.mixedDiscriminant
              (fun i : Fin (Module.finrank ℝ W) ↦ if P i then Matrix.diagonal μ else 1) := by
            rw [hmd2]
  let e : Fin (Module.finrank ℝ W) ≃ Fin (k + 2) := finCongr hdim
  let μ' : Fin (k + 2) → ℝ := fun j ↦ μ (e.symm j)
  have hsum_μ : ∑ i, μ i = ∑ j, μ' j := by
    rw [← Equiv.sum_comp e.symm]
  have hd1 := hbridge (fun i ↦ i.1 = 0)
  have hupd : (fun i : Fin (Module.finrank ℝ W) ↦ if i.1 = 0 then Matrix.diagonal μ else 1) =
      Function.update
        (fun _ : Fin (Module.finrank ℝ W) ↦
          (1 : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ))
        ⟨0, by omega⟩ (Matrix.diagonal μ) := by
    funext i; by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0, Function.update_of_ne hi]
  rw [hupd, Matrix.mixedDiscriminant_update_one, Matrix.trace_diagonal, hsum_μ] at hd1
  conv_rhs at hd1 => rw [hdim]
  have hd2 := hbridge (fun i ↦ i.1 ≤ 1)
  have hmd_rei :
      Matrix.mixedDiscriminant
          (fun i : Fin (Module.finrank ℝ W) ↦ if i.1 ≤ 1 then Matrix.diagonal μ else 1) =
        Matrix.mixedDiscriminant
          (fun j : Fin (k + 2) ↦ if j.1 ≤ 1 then Matrix.diagonal μ' else 1) := by
    let d1 : Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ W) → ℝ :=
      fun i s ↦ if i.1 ≤ 1 then μ s else 1
    let d2 : Fin (k + 2) → Fin (k + 2) → ℝ := fun j t ↦ if j.1 ≤ 1 then μ' t else 1
    have hm1 : (fun i : Fin (Module.finrank ℝ W) ↦ if i.1 ≤ 1 then Matrix.diagonal μ else 1) =
        fun i ↦ Matrix.diagonal (d1 i) := by
      funext i; by_cases hi : i.1 ≤ 1 <;> simp [d1, hi, Matrix.diagonal_one]
    have hm2 : (fun j : Fin (k + 2) ↦ if j.1 ≤ 1 then Matrix.diagonal μ' else 1) =
        fun j ↦ Matrix.diagonal (d2 j) := by
      funext j; by_cases hj : j.1 ≤ 1 <;> simp [d2, hj, Matrix.diagonal_one]
    have hfac_eq : (1 : ℝ) / (((Module.finrank ℝ W).factorial : ℕ) : ℝ) =
        1 / (((k + 2).factorial : ℕ) : ℝ) := by rw [hdim]
    rw [hm1, hm2, Matrix.mixedDiscriminant_diagonal, Matrix.mixedDiscriminant_diagonal, hfac_eq]
    congr 1
    rw [← Equiv.sum_comp (Equiv.permCongr e)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [d1, d2, μ', Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hev : (e (σ i)).1 ≤ 1 ↔ (σ i).1 ≤ 1 := Iff.rfl
    by_cases hi : (σ i).1 ≤ 1 <;> simp [hi, hev]
  rw [hmd_rei, mixedDiscriminant_diagonal_two_eq] at hd2
  refine ⟨μ', hd1, hd2, ⟨fun hB j ↦ ?_, fun hμ ↦ ?_⟩⟩
  · have hC0 : C = 0 := by simp [C, MB, hB]
    have hd0 : Matrix.diagonal μ = 0 := by rw [← hUCU, hC0, Matrix.mul_zero, Matrix.zero_mul]
    simpa [μ'] using congrFun (congrFun hd0 (e.symm j)) (e.symm j)
  · have hμ_orig (i : Fin (Module.finrank ℝ W)) : μ i = 0 := by
      simpa [μ'] using hμ (e i)
    have hd0 : Matrix.diagonal μ = 0 := by
      ext r c; by_cases hrc : r = c <;> simp [hrc, hμ_orig]
    have hC0 : C = 0 := by
      have hU1 : Uᵀ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hC_herm.eigenvectorUnitary
      calc C = 1 * C * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * C * Uᵀ) * U := by rw [← hU1]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hd0] at hUCU; rw [hUCU, Matrix.mul_zero, Matrix.zero_mul]
    have hMB0 : MB = 0 := by
      have hD_inv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hD_det)
      have hD_inv' : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_det)
      calc MB = (D⁻¹ * D) * MB * (D * D⁻¹) := by
            rw [hD_inv, hD_inv', Matrix.one_mul, Matrix.mul_one]
        _ = D⁻¹ * C * D⁻¹ := by simp only [C, Matrix.mul_assoc]
        _ = 0 := by rw [hC0, Matrix.mul_zero, Matrix.zero_mul]
    exact (LinearMap.toMatrix b.toBasis b.toBasis).injective (hMB0.trans (map_zero _).symm)

private lemma det_pos_of_isSymmetric_pos {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {A : W →ₗ[ℝ] W} (hA_sym : A.IsSymmetric)
    (hA_pos : ∀ v : W, v ≠ 0 → 0 < ⟪A v, v⟫) : 0 < LinearMap.det A := by
  let b := hA_sym.eigenvectorBasis rfl
  rw [← LinearMap.det_toMatrix b.toBasis, hA_sym.toMatrix_eigenvectorBasis rfl,
    Matrix.det_diagonal]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hb_ne : b j ≠ 0 := fun h0 ↦ by
    have hn := b.orthonormal.1 j; rw [h0, norm_zero] at hn; norm_num at hn
  have hp := hA_pos (b j) hb_ne
  rwa [hA_sym.apply_eigenvectorBasis rfl j, real_inner_smul_left,
    real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one] at hp

/-- **Second mixed discriminant nonpositivity under first-order trace vanishing**: on a real
inner product space `W` of dimension `m ≥ 2`, if `A` is symmetric positive definite, `B` is
symmetric, and `D(B, A, ..., A) = 0`, then `D(B, B, A, ..., A) ≤ 0`. -/
theorem mixedDiscriminant_two_nonpos_of_one_eq_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hm2 : 2 ≤ Module.finrank ℝ W) {A B : W →ₗ[ℝ] W}
    (hA_sym : A.IsSymmetric) (hA_pos : ∀ v : W, v ≠ 0 → 0 < ⟪A v, v⟫)
    (hB_sym : B.IsSymmetric)
    (hd1 : LinearMap.mixedDiscriminant
      (fun j : Fin (Module.finrank ℝ W) ↦ if j.1 = 0 then B else A) = 0) :
    LinearMap.mixedDiscriminant
      (fun j : Fin (Module.finrank ℝ W) ↦ if j.1 ≤ 1 then B else A) ≤ 0 := by
  obtain ⟨k, hk_dim⟩ := Nat.exists_eq_add_of_le' hm2
  obtain ⟨μ, h1, h2, _⟩ := symmetric_two_mixedDiscriminant_eigenvalues hk_dim hA_sym hA_pos hB_sym
  have hdetA_pos := det_pos_of_isSymmetric_pos hA_sym hA_pos
  rw [hd1] at h1
  have hc1_ne : (1 / ((k + 2 : ℕ) : ℝ)) ≠ 0 := by
    rw [one_div]; exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero (k + 1))
  have hsum1 : ∑ j, μ j = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hdetA_pos.ne')).resolve_left hc1_ne
  rw [h2, hsum1, zero_pow two_ne_zero, zero_sub, mul_neg]
  have hden_nonneg : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos hdetA_pos.le (neg_nonpos.mpr
    (mul_nonneg (one_div_nonneg.mpr hden_nonneg) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (μ j))))

/-- **Mixed-discriminant equality rigidity for symmetric endomorphisms**: let `W` be a
finite-dimensional real inner product space of dimension `m = finrank ℝ W ≥ 1`, let
`A : W →ₗ[ℝ] W` be symmetric and strictly positive definite, and let `B : W →ₗ[ℝ] W` be symmetric.
If `m = 1` and `LinearMap.det B = 0`, or `2 ≤ m` and both `D(B, A, ..., A) = 0` and
`D(B, B, A, ..., A) = 0`, then `B = 0`. -/
theorem eq_zero_of_mixedDiscriminant_eq_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {A B : W →ₗ[ℝ] W}
    (hA_sym : A.IsSymmetric) (hA_pos : ∀ v : W, v ≠ 0 → 0 < ⟪A v, v⟫)
    (hB_sym : B.IsSymmetric)
    (hdeg : (Module.finrank ℝ W = 1 ∧ LinearMap.det B = 0) ∨
      (2 ≤ Module.finrank ℝ W ∧
        LinearMap.mixedDiscriminant
            (fun j : Fin (Module.finrank ℝ W) ↦ if j.1 = 0 then B else A) = 0 ∧
        LinearMap.mixedDiscriminant
            (fun j : Fin (Module.finrank ℝ W) ↦ if j.1 ≤ 1 then B else A) = 0)) :
    B = 0 := by
  rcases hdeg with ⟨hm1, hdetB⟩ | ⟨hm2, hd1, hd2⟩
  · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdetB)
    have hspan : (ℝ ∙ v₀) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton hv₀_ne, hm1])
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (hspan.symm ▸ Submodule.mem_top : v ∈ ℝ ∙ v₀)
    rw [map_smul, LinearMap.mem_ker.mp hv₀_mem, smul_zero, LinearMap.zero_apply]
  · obtain ⟨k, hk_dim⟩ := Nat.exists_eq_add_of_le' hm2
    obtain ⟨μ, h1, h2, hiff⟩ :=
      symmetric_two_mixedDiscriminant_eigenvalues hk_dim hA_sym hA_pos hB_sym
    have hdetA_pos := det_pos_of_isSymmetric_pos hA_sym hA_pos
    rw [hd1] at h1; rw [hd2] at h2
    have hc1_ne : (1 / ((k + 2 : ℕ) : ℝ)) ≠ 0 := by
      rw [one_div]; exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero (k + 1))
    have hc2_ne : (1 / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) ≠ 0 := by
      rw [one_div]; exact inv_ne_zero
        (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (k + 1))
          (by exact_mod_cast Nat.succ_ne_zero k))
    have hsum1 : ∑ j, μ j = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hdetA_pos.ne')).resolve_left hc1_ne
    have hsum2 : (∑ j, μ j) ^ 2 - ∑ j, μ j ^ 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_left hdetA_pos.ne')).resolve_left hc2_ne
    have hsq0 : ∑ j, μ j ^ 2 = 0 := by rw [hsum1] at hsum2; linarith
    exact hiff.mpr fun j ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (μ i)).mp hsq0 j (Finset.mem_univ j))

end MixedDiscriminantTrace

end LinearMap

/-! ### Section 2: Inverse tangential Hessian, cone-volume measure, and differential operators -/

namespace ConvexBody

section OperatorsAndMeasures

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma dite_pos_branch {α : Sort*} {P : Prop} {dec : Decidable P} (h : P)
    (t : P → α) (e : ¬P → α) : @dite α P dec t e = t h := by
  cases dec with | isTrue _ => rfl | isFalse hnp => exact absurd h hnp

private lemma sphere_compactSpace {E : Type*} [NormedAddCommGroup E] [ProperSpace E] :
    CompactSpace (Metric.sphere (0 : E) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

private lemma finrank_orth_sphere {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Module.finrank ℝ (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ = n := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))
  rw [finrank_span_singleton (sphere_val_ne_zero x), finrank_euclideanSpace_fin] at h1; omega

private lemma continuousOn_fderiv_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} (hF : ContDiffOn ℝ 2 F ({0}ᶜ : Set E)) :
    ContinuousOn (fun z : E ↦ fderiv ℝ (gradient F) z) ({0}ᶜ : Set E) :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hz ↦ ((hF.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
      le_rfl).contDiffWithinAt)).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
    le_rfl

private lemma tendsto_of_bound_one_div_add_one {α : Type*} [PseudoMetricSpace α] {u : ℕ → α}
    {a : α} (h : ∀ k : ℕ, dist (u k) a < 1 / ((k : ℝ) + 1)) : Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
  refine ⟨N, fun k hk ↦ (h k).trans ?_⟩
  have h1 := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inverse of `tangentialHessian K.innerSupportFun (x : E)` on `(ℝ ∙ (x : E))ᗮ` when
`LinearMap.det (tangentialHessian K.innerSupportFun (x : E))` is invertible (in particular, for
every `C²_+` convex body `K`), and `0` otherwise. -/
def tangentialHessianInv (K : ConvexBody E) (x : Metric.sphere (0 : E) 1) :
    (ℝ ∙ (x : E))ᗮ →ₗ[ℝ] (ℝ ∙ (x : E))ᗮ :=
  @dite _ (IsUnit (LinearMap.det (tangentialHessian K.innerSupportFun (x : E))))
    (Classical.propDecidable _)
    (fun h ↦ (LinearMap.equivOfIsUnitDet h).symm.toLinearMap)
    (fun _ ↦ 0)

/-- Definitional unfolding of `ConvexBody.tangentialHessianInv`. -/
theorem tangentialHessianInv_def (K : ConvexBody E) (x : Metric.sphere (0 : E) 1) :
    K.tangentialHessianInv x =
      @dite _ (IsUnit (LinearMap.det (tangentialHessian K.innerSupportFun (x : E))))
        (Classical.propDecidable _)
        (fun h ↦ (LinearMap.equivOfIsUnitDet h).symm.toLinearMap)
        (fun _ ↦ 0) := (rfl)

/-- For a $C^2_+$ convex body `K`, `K.tangentialHessianInv x` is the left inverse of
`tangentialHessian K.innerSupportFun (x : E)` on `(ℝ ∙ (x : E))ᗮ`. -/
theorem IsC2Plus.tangentialHessianInv_comp_tangentialHessian {K : ConvexBody E}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : E) 1) :
    K.tangentialHessianInv x ∘ₗ tangentialHessian K.innerSupportFun (x : E) = LinearMap.id := by
  have hu : IsUnit (LinearMap.det (tangentialHessian K.innerSupportFun (x : E))) :=
    isUnit_iff_ne_zero.mpr (hK.det_tangentialHessian_pos x).ne'
  rw [tangentialHessianInv_def, dite_pos_branch hu]
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.equivOfIsUnitDet_apply (h := hu)]
  exact (LinearMap.equivOfIsUnitDet hu).symm_apply_apply v

/-- For a $C^2_+$ convex body `K`, `K.tangentialHessianInv x` is the right inverse of
`tangentialHessian K.innerSupportFun (x : E)` on `(ℝ ∙ (x : E))ᗮ`. -/
theorem IsC2Plus.tangentialHessian_comp_tangentialHessianInv {K : ConvexBody E}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : E) 1) :
    tangentialHessian K.innerSupportFun (x : E) ∘ₗ K.tangentialHessianInv x = LinearMap.id := by
  have hu : IsUnit (LinearMap.det (tangentialHessian K.innerSupportFun (x : E))) :=
    isUnit_iff_ne_zero.mpr (hK.det_tangentialHessian_pos x).ne'
  rw [tangentialHessianInv_def, dite_pos_branch hu]
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  have h1 := (LinearMap.equivOfIsUnitDet hu).apply_symm_apply v
  rw [LinearMap.equivOfIsUnitDet_apply] at h1
  exact h1

/-- For a $C^2_+$ convex body `K`, `K.tangentialHessianInv x` is symmetric on `(ℝ ∙ (x : E))ᗮ`. -/
theorem IsC2Plus.tangentialHessianInv_isSymmetric {K : ConvexBody E}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : E) 1) :
    (K.tangentialHessianInv x).IsSymmetric := by
  intro u v
  let A := tangentialHessian K.innerSupportFun (x : E)
  let Ainv := K.tangentialHessianInv x
  have hright (w : (ℝ ∙ (x : E))ᗮ) : A (Ainv w) = w :=
    LinearMap.congr_fun (hK.tangentialHessian_comp_tangentialHessianInv x) w
  calc ⟪Ainv u, v⟫ = ⟪Ainv u, A (Ainv v)⟫ := by rw [hright]
    _ = ⟪A (Ainv u), Ainv v⟫ :=
          (tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero x)
            (Ainv u) (Ainv v)).symm
    _ = ⟪u, Ainv v⟫ := by rw [hright]

/-- For a $C^2_+$ convex body `K`, `K.tangentialHessianInv x` is strictly positive definite on
`(ℝ ∙ (x : E))ᗮ`. -/
theorem IsC2Plus.tangentialHessianInv_pos {K : ConvexBody E}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : E) 1) {v : (ℝ ∙ (x : E))ᗮ} (hv : v ≠ 0) :
    0 < ⟪K.tangentialHessianInv x v, v⟫ := by
  have hright : tangentialHessian K.innerSupportFun (x : E) (K.tangentialHessianInv x v) = v :=
    LinearMap.congr_fun (hK.tangentialHessian_comp_tangentialHessianInv x) v
  have hne : K.tangentialHessianInv x v ≠ 0 := fun h0 ↦ hv (by rw [← hright, h0, map_zero])
  have hp := hK.tangentialHessian_pos x hne
  rwa [hright, real_inner_comm] at hp

/-- The **support Dirichlet pairing**
$$\mathcal{E}_K(f_1, f_2)(x) \coloneqq h_K(x)\,\bigl\langle A[h_K]_x^{-1}\,\bar{\nabla} f_1(x),\,
\bar{\nabla} f_2(x)\bigr\rangle$$
for functions $f_1, f_2 \colon \mathbb{S}^{d-1} \to \mathbb{R}$ at $x \in \mathbb{S}^{d-1}$. -/
def supportDirichletPairing (K : ConvexBody E)
    (f₁ f₂ : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) : ℝ :=
  K.innerSupportFun (x : E) *
    ⟪(K.tangentialHessianInv x (Metric.sphereGradOrth f₁ x) : E), Metric.sphereGrad f₂ x⟫

/-- Definitional unfolding of `ConvexBody.supportDirichletPairing`. -/
theorem supportDirichletPairing_def (K : ConvexBody E)
    (f₁ f₂ : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    K.supportDirichletPairing f₁ f₂ x =
      K.innerSupportFun (x : E) *
        ⟪(K.tangentialHessianInv x (Metric.sphereGradOrth f₁ x) : E), Metric.sphereGrad f₂ x⟫ :=
  (rfl)

/-- Symmetry of the support Dirichlet pairing for any $C^2_+$ convex body `K`. -/
theorem IsC2Plus.supportDirichletPairing_comm {K : ConvexBody E} (hK : K.IsC2Plus)
    (f₁ f₂ : Metric.sphere (0 : E) 1 → ℝ) (x : Metric.sphere (0 : E) 1) :
    K.supportDirichletPairing f₁ f₂ x = K.supportDirichletPairing f₂ f₁ x := by
  simp only [supportDirichletPairing_def, ← Metric.coe_sphereGradOrth]
  congr 1
  exact (hK.tangentialHessianInv_isSymmetric x _ _).trans (real_inner_comm _ _)

/-- Pointwise nonnegativity of `K.supportDirichletPairing f f x` for a $C^2_+$ convex body `K` with
$0 \in \mathrm{int}(K)$. -/
theorem IsC2Plus.supportDirichletPairing_nonneg {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) :
    0 ≤ K.supportDirichletPairing f f x := by
  rw [supportDirichletPairing_def, ← Metric.coe_sphereGradOrth]
  refine mul_nonneg ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).le ?_
  by_cases hg : Metric.sphereGradOrth f x = 0
  · simp [hg]
  · exact (hK.tangentialHessianInv_pos x hg).le

end FiniteDim

section Euclidean

/-- The **cone-volume measure** $V_K$ of a convex body $K$ in $\mathbb{R}^{n+1}$ on the unit
sphere $\mathbb{S}^n$, given by
$$\mathrm{d}V_K(x) = h_K(x) \det\bigl(A[h_K]_x\bigr)\, \mathrm{d}\mu(x)$$
with respect to the radial pushforward surface measure $\mu = \mathrm{volume.toSphere}$. -/
def coneVolumeMeasure {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.withDensity
    (fun x ↦ ENNReal.ofReal
      (K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))) *
        LinearMap.det
          (tangentialHessian K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))))))

/-- Definitional unfolding of `ConvexBody.coneVolumeMeasure`. -/
theorem coneVolumeMeasure_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    K.coneVolumeMeasure =
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.withDensity
        (fun x ↦ ENNReal.ofReal
          (K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))) *
            LinearMap.det
              (tangentialHessian K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1)))))) :=
  (rfl)

/-- The **support Laplacian** (centroaffine Laplace-type operator associated to $K$)
$$L_K f(x) \coloneqq \mathrm{tr}\Bigl(A[h_K]_x^{-1} \circ A[h_K \tilde{f}]_x\Bigr) - n\, f(x)$$
for $f \colon \mathbb{S}^n \to \mathbb{R}$ at $x \in \mathbb{S}^n$, where $\tilde{f}$ is the
zero-homogeneous radial extension of $f$. -/
def supportLaplacian {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  LinearMap.trace ℝ (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ
      ((K.tangentialHessianInv x) ∘ₗ
        tangentialHessian
          (fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z)
          (x : EuclideanSpace ℝ (Fin (n + 1)))) -
    (n : ℝ) * f x

/-- Definitional unfolding of `ConvexBody.supportLaplacian`. -/
theorem supportLaplacian_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    K.supportLaplacian f x =
      LinearMap.trace ℝ (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ
          ((K.tangentialHessianInv x) ∘ₗ
            tangentialHessian
              (fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z)
              (x : EuclideanSpace ℝ (Fin (n + 1)))) -
        (n : ℝ) * f x :=
  (rfl)

/-! #### Continuity and ambient-operator calculus -/

private lemma continuous_det_tangentialHessian_sphere {n : ℕ}
    {H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hH_diff : ContDiffOn ℝ 2 H ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hH_hom : ∀ z (c : ℝ), 0 ≤ c → H (c • z) = c * H z) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      LinearMap.det (tangentialHessian H (x : EuclideanSpace ℝ (Fin (n + 1))))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let F : Fin n → E → ℝ := fun _ ↦ H
  exact (continuous_mixedDiscriminant_tangentialHessian (by omega : 1 ≤ n + 1) (F := F)
    (fun _ ↦ hH_diff) (fun _ ↦ hH_hom)).congr fun x ↦ by
    simp [F, LinearMap.mixedDiscriminant_const]

private def ambientHessianOp {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (innerSL ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))).smulRight
    (x : EuclideanSpace ℝ (Fin (n + 1))) +
    fderiv ℝ (gradient K.innerSupportFun) (x : EuclideanSpace ℝ (Fin (n + 1)))

private lemma continuous_ambientHessianOp {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus) :
    Continuous (ambientHessianOp K) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  exact (((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
      (((innerSL ℝ (E := E)).continuous).prodMk continuous_id)).comp continuous_subtype_val).add
    ((continuousOn_fderiv_gradient (isC2Plus_iff.mp hK).1).comp_continuous continuous_subtype_val
      sphere_val_ne_zero)

private lemma ambientHessianOp_apply_orth {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) :
    ambientHessianOp K x (v : EuclideanSpace ℝ (Fin (n + 1))) =
      (tangentialHessian K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))) v :
        EuclideanSpace ℝ (Fin (n + 1))) := by
  change ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫ •
      (x : EuclideanSpace ℝ (Fin (n + 1))) +
    fderiv ℝ (gradient K.innerSupportFun) (x : EuclideanSpace ℝ (Fin (n + 1)))
      (v : EuclideanSpace ℝ (Fin (n + 1))) = _
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2, zero_smul, zero_add,
    coe_tangentialHessian_eq (isC2Plus_iff.mp hK).1
      (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x) v]

private lemma ambientHessianOp_apply_self {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ambientHessianOp K x (x : EuclideanSpace ℝ (Fin (n + 1))) =
      (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  change ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ •
      (x : EuclideanSpace ℝ (Fin (n + 1))) +
    fderiv ℝ (gradient K.innerSupportFun) (x : EuclideanSpace ℝ (Fin (n + 1)))
      (x : EuclideanSpace ℝ (Fin (n + 1))) = _
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, one_smul,
    fderiv_gradient_self (isC2Plus_iff.mp hK).1
      (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x), add_zero]

private lemma ambientHessianOp_bijective {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Function.Bijective (ambientHessianOp K x) := by
  have hinj : Function.Injective (ambientHessianOp K x).toLinearMap := by
    intro u v huv
    have hsub : ambientHessianOp K x (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
    let w := u - v; let xE := (x : EuclideanSpace ℝ (Fin (n + 1)))
    have hxE_norm : ‖xE‖ = 1 := norm_eq_of_mem_sphere x
    let w_perp : (ℝ ∙ xE)ᗮ := (ℝ ∙ xE)ᗮ.orthogonalProjectionOnto w
    have hw_decomp : w = ⟪xE, w⟫ • xE + (w_perp : EuclideanSpace ℝ (Fin (n + 1))) := by
      have hm : w - ⟪xE, w⟫ • xE ∈ (ℝ ∙ xE)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hxE_norm, one_pow,
          mul_one, sub_self]
      have h1 := (ℝ ∙ xE)ᗮ.starProjection_eq_self_iff.mpr hm
      rw [map_sub, map_smul, (ℝ ∙ xE)ᗮ.starProjection_apply_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self xE)),
        smul_zero, sub_zero] at h1
      change w = _ + (ℝ ∙ xE)ᗮ.starProjection w; rw [h1]; abel
    have himg : ⟪xE, w⟫ • xE +
        (tangentialHessian K.innerSupportFun xE w_perp : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      have h1 := congrArg (ambientHessianOp K x) hw_decomp
      rw [map_add, map_smul, ambientHessianOp_apply_self hK x,
        ambientHessianOp_apply_orth hK x] at h1
      exact h1.symm.trans hsub
    have hc0 : ⟪xE, w⟫ = 0 := by
      have hin := congrArg (fun z ↦ ⟪z, xE⟫) himg
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hxE_norm, one_pow, mul_one,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp
          (tangentialHessian K.innerSupportFun xE w_perp).2, add_zero, inner_zero_left] at hin
      exact hin
    rw [hc0, zero_smul, zero_add] at himg
    have hw_perp0 : w_perp = 0 := by
      by_contra hne; have hp := hK.tangentialHessian_pos x hne
      rw [Submodule.coe_inner] at hp
      rw [himg, inner_zero_left] at hp; exact lt_irrefl 0 hp
    exact sub_eq_zero.mp (by change w = 0; rw [hw_decomp, hc0, hw_perp0]; simp)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

private def ambientHessianInvOp {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (LinearEquiv.ofBijective (ambientHessianOp K x).toLinearMap
    (ambientHessianOp_bijective hK x)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma ambientHessianInvOp_apply_orth {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) :
    ambientHessianInvOp hK x (v : EuclideanSpace ℝ (Fin (n + 1))) =
      (K.tangentialHessianInv x v : EuclideanSpace ℝ (Fin (n + 1))) := by
  apply (ambientHessianOp_bijective hK x).1
  have h1 : ambientHessianOp K x
      (ambientHessianInvOp hK x (v : EuclideanSpace ℝ (Fin (n + 1)))) =
      (v : EuclideanSpace ℝ (Fin (n + 1))) :=
    (LinearEquiv.ofBijective (ambientHessianOp K x).toLinearMap
      (ambientHessianOp_bijective hK x)).apply_symm_apply _
  rw [h1, ambientHessianOp_apply_orth hK x]
  exact (congrArg Subtype.val
    (LinearMap.congr_fun (hK.tangentialHessian_comp_tangentialHessianInv x) v)).symm

private lemma continuous_ambientHessianInvOp {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus) :
    Continuous (ambientHessianInvOp hK) := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let M : S → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ LinearMap.toMatrix b b (ambientHessianOp K x).toLinearMap
  have hM_cont : Continuous M := by
    change Continuous fun x : S ↦ (fun i j ↦ M x i j)
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    have hij (x : S) : M x i j =
        ⟪EuclideanSpace.single i (1 : ℝ),
          ambientHessianOp K x (EuclideanSpace.single j (1 : ℝ))⟫ := by
      simp [M, LinearMap.toMatrix_apply, b, EuclideanSpace.inner_single_left]
    simp_rw [hij]; exact (continuous_const : Continuous fun _ : S ↦ _).inner
      ((continuous_ambientHessianOp hK).clm_apply continuous_const)
  have hM_det_ne (x : S) : (M x).det ≠ 0 := by
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      LinearMap.toMatrix b b (LinearEquiv.ofBijective (ambientHessianOp K x).toLinearMap
        (ambientHessianOp_bijective hK x)).symm.toLinearMap
    have hMQ : M x * Q = 1 := by
      rw [← LinearMap.toMatrix_mul]
      change LinearMap.toMatrix b b
        ((ambientHessianOp K x).toLinearMap ∘ₗ
          (LinearEquiv.ofBijective (ambientHessianOp K x).toLinearMap
            (ambientHessianOp_bijective hK x)).symm.toLinearMap) = 1
      have hcomp : (ambientHessianOp K x).toLinearMap ∘ₗ
          (LinearEquiv.ofBijective (ambientHessianOp K x).toLinearMap
            (ambientHessianOp_bijective hK x)).symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v ↦ (LinearEquiv.ofBijective (ambientHessianOp K x).toLinearMap
          (ambientHessianOp_bijective hK x)).apply_symm_apply v
      rw [hcomp, LinearMap.toMatrix_id]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hMQ, Matrix.det_one])
  have hadj_cont : Continuous (fun x : S ↦ (M x).adjugate) := Continuous.matrix_adjugate hM_cont
  let matToCLMLin : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun A ↦ ((LinearMap.toMatrix b b).symm A).toContinuousLinearMap
      map_add' := fun A B ↦ by ext v; simp [map_add]
      map_smul' := fun c A ↦ by ext v; simp [map_smul] }
  have hrepr : ambientHessianInvOp hK = fun x : S ↦ matToCLMLin (M x)⁻¹ := by
    funext x; refine ContinuousLinearMap.ext fun v ↦ (ambientHessianOp_bijective hK x).1 ?_
    have hleft : ambientHessianOp K x (ambientHessianInvOp hK x v) = v :=
      (LinearEquiv.ofBijective (ambientHessianOp K x).toLinearMap
        (ambientHessianOp_bijective hK x)).apply_symm_apply v
    have hright : ambientHessianOp K x (matToCLMLin (M x)⁻¹ v) = v := by
      have hmul_id :
          LinearMap.toMatrix b b
              ((ambientHessianOp K x).toLinearMap.comp ((LinearMap.toMatrix b b).symm (M x)⁻¹)) =
            M x * (M x)⁻¹ := by
        rw [LinearMap.toMatrix_comp (v₂ := b), LinearEquiv.apply_symm_apply]
      rw [Matrix.mul_nonsing_inv (M x) (isUnit_iff_ne_zero.mpr (hM_det_ne x)),
        ← LinearMap.toMatrix_id (v₁ := b)] at hmul_id
      exact LinearMap.congr_fun ((LinearMap.toMatrix b b).injective hmul_id) v
    exact hleft.trans hright.symm
  rw [hrepr]; simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
  exact matToCLMLin.continuous_of_finiteDimensional.comp
    (((Continuous.matrix_det hM_cont).inv₀ hM_det_ne).smul hadj_cont)

/-- Continuity of `K.supportDirichletPairing f₁ f₂` on $\mathbb{S}^n$ for a $C^2_+$ convex body
`K` and $C^1$ functions $f_1, f_2$. -/
theorem IsC2Plus.continuous_supportDirichletPairing {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf₁ : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f₁) (hf₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f₂) :
    Continuous (K.supportDirichletPairing f₁ f₂) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hrew : K.supportDirichletPairing f₁ f₂ = fun x : Metric.sphere (0 : E) 1 ↦
      K.innerSupportFun (x : E) *
        ⟪ambientHessianInvOp hK x (Metric.sphereGrad f₁ x), Metric.sphereGrad f₂ x⟫ := by
    funext x; rw [supportDirichletPairing_def,
      ← ambientHessianInvOp_apply_orth hK x (Metric.sphereGradOrth f₁ x),
      Metric.coe_sphereGradOrth (E := E)]
  rw [hrew]
  exact ((isC2Plus_iff.mp hK).1.continuousOn.comp_continuous continuous_subtype_val
    sphere_val_ne_zero).mul (((continuous_ambientHessianInvOp hK).clm_apply
      (Metric.continuous_sphereGrad hf₁)).inner (Metric.continuous_sphereGrad hf₂))

/-- For a $C^2_+$ convex body `K` and $f \in C^2(\mathbb{S}^n)$, the product
$h_K \tilde{f}$ is $C^2$ on $\mathbb{R}^{n+1} \setminus \{0\}$. -/
lemma supportMul_contDiffOn {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    ContDiffOn ℝ 2 (fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (isC2Plus_iff.mp hK).1.mul
    (Metric.contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt.mp hf)

/-- Positive $1$-homogeneity of the product $h_K \tilde{f}$ on $\mathbb{R}^{n+1}$. -/
lemma supportMul_homog {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) (hc : 0 ≤ c) :
    K.innerSupportFun (c • z) * Metric.sphereZeroHomogExt f (c • z) =
      c * (K.innerSupportFun z * Metric.sphereZeroHomogExt f z) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp [K.innerSupportFun_zero]
  · rw [K.innerSupportFun_smul_of_nonneg z hc, Metric.sphereZeroHomogExt_smul_of_pos hpos z]; ring

/-- Continuity of `K.supportLaplacian f` on $\mathbb{S}^n$ for a $C^2_+$ convex body `K` and
$f \in C^2(\mathbb{S}^n)$. -/
theorem IsC2Plus.continuous_supportLaplacian {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    Continuous (K.supportLaplacian f) := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  have _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let H : E → ℝ := fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z
  have hH_diff := supportMul_contDiffOn hK hf
  have htrace (x : S) :
      LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ
          ((K.tangentialHessianInv x) ∘ₗ tangentialHessian H (x : E)) =
        LinearMap.trace ℝ E ((ambientHessianInvOp hK x).toLinearMap ∘ₗ
          (fderiv ℝ (gradient H) (x : E)).toLinearMap) := by
    let W := (ℝ ∙ (x : E))ᗮ
    let L : E →ₗ[ℝ] E :=
      (ambientHessianInvOp hK x).toLinearMap ∘ₗ (fderiv ℝ (gradient H) (x : E)).toLinearMap
    let bW : OrthonormalBasis (Fin n) ℝ W :=
      OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (sphere_val_ne_zero x)
    rw [LinearMap.trace_eq_sum_inner _ bW,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
    have hL_orth (z : E) : L z ∈ W := by
      have hHz : fderiv ℝ (gradient H) (x : E) z ∈ W := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
          ← inner_fderiv_gradient_symm hH_diff (sphere_val_ne_zero x),
          fderiv_gradient_self hH_diff (supportMul_homog K f) (sphere_val_ne_zero x),
          inner_zero_left]
      change ambientHessianInvOp hK x (fderiv ℝ (gradient H) (x : E) z) ∈ W
      rw [show fderiv ℝ (gradient H) (x : E) z = (⟨_, hHz⟩ : W) from rfl,
        ambientHessianInvOp_apply_orth hK x]
      exact (K.tangentialHessianInv x ⟨_, hHz⟩).2
    have hL_self : L (x : E) = 0 := by
      change ambientHessianInvOp hK x (fderiv ℝ (gradient H) (x : E) (x : E)) = 0
      rw [fderiv_gradient_self hH_diff (supportMul_homog K f) (sphere_val_ne_zero x), map_zero]
    have hL_bW (i : Fin n) : L (bW i : E) =
        (((K.tangentialHessianInv x) ∘ₗ tangentialHessian H (x : E)) (bW i) : E) := by
      have hHz : fderiv ℝ (gradient H) (x : E) (bW i : E) ∈ W := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
          ← inner_fderiv_gradient_symm hH_diff (sphere_val_ne_zero x),
          fderiv_gradient_self hH_diff (supportMul_homog K f) (sphere_val_ne_zero x),
          inner_zero_left]
      change ambientHessianInvOp hK x (fderiv ℝ (gradient H) (x : E) (bW i : E)) =
        (K.tangentialHessianInv x (tangentialHessian H (x : E) (bW i)) : E)
      rw [show fderiv ℝ (gradient H) (x : E) (bW i : E) = (⟨_, hHz⟩ : W) from rfl,
        ambientHessianInvOp_apply_orth hK x]
      exact congrArg Subtype.val (congrArg (K.tangentialHessianInv x) (Subtype.ext
        (coe_tangentialHessian_eq hH_diff (supportMul_homog K f)
          (sphere_val_ne_zero x) (bW i)).symm))
    have hk_term (k : Fin (n + 1)) :
        ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ k,
            L (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k)⟫ =
          ∑ i : Fin n, ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ k, (bW i : E)⟫ *
            ⟪(bW i : E), L (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k)⟫ := by
      let ek := EuclideanSpace.basisFun (Fin (n + 1)) ℝ k
      let wk : W := W.orthogonalProjectionOnto ek
      have hek_decomp : ek = ⟪(x : E), ek⟫ • (x : E) + (wk : E) := by
        have hm : ek - ⟪(x : E), ek⟫ • (x : E) ∈ W := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
            mul_one, sub_self]
        have h1 := W.starProjection_eq_self_iff.mpr hm
        rw [map_sub, map_smul, W.starProjection_apply_eq_zero_iff.mpr
          (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
          smul_zero, sub_zero] at h1
        change ek = _ + W.starProjection ek; rw [h1]; abel
      have hLek : L ek = L (wk : E) := by
        conv_lhs => rw [hek_decomp]
        rw [map_add, map_smul, hL_self, smul_zero, zero_add]
      have h_inner_eq : ⟪ek, L ek⟫ = ⟪wk, (⟨L ek, hL_orth ek⟩ : W)⟫ := by
        nth_rw 1 [hek_decomp]
        rw [inner_add_left, real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hL_orth ek), mul_zero, zero_add,
          Submodule.coe_inner]
      have h_parseval := (bW.sum_inner_mul_inner wk (⟨L ek, hL_orth ek⟩ : W)).symm
      rw [h_inner_eq, h_parseval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwi : ⟪wk, bW i⟫ = ⟪ek, (bW i : E)⟫ := by
        dsimp only [wk]
        change ⟪W.starProjection ek, (bW i : E)⟫ = ⟪ek, (bW i : E)⟫
        rw [Submodule.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr (bW i).2]
      rw [hwi, Submodule.coe_inner]
    symm
    refine (Finset.sum_congr rfl fun k _ ↦ hk_term k).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin :
        ∑ k : Fin (n + 1), ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ k, (bW i : E)⟫ *
          ⟪(bW i : E), L (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k)⟫ =
        ⟪(bW i : E), L (∑ k : Fin (n + 1),
          ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ k, (bW i : E)⟫ •
            EuclideanSpace.basisFun (Fin (n + 1)) ℝ k)⟫ := by
      rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, real_inner_smul_right]
    rw [hlin, (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr' (bW i : E), hL_bW i,
      Submodule.coe_inner]
  have hrew : K.supportLaplacian f = fun x : S ↦
      (∑ i : Fin (n + 1), ⟪EuclideanSpace.single i (1 : ℝ),
        ambientHessianInvOp hK x (fderiv ℝ (gradient H) (x : E)
          (EuclideanSpace.single i (1 : ℝ)))⟫) - (n : ℝ) * f x := by
    funext x; rw [supportLaplacian_def, htrace x,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [EuclideanSpace.basisFun_apply]
  rw [hrew]
  have hfderiv_S := (continuousOn_fderiv_gradient hH_diff).comp_continuous continuous_subtype_val
    sphere_val_ne_zero
  have hterm (i : Fin (n + 1)) :
      Continuous fun x : S ↦
        ⟪EuclideanSpace.single i (1 : ℝ),
          ambientHessianInvOp hK x (fderiv ℝ (gradient H) (x : E)
            (EuclideanSpace.single i (1 : ℝ)))⟫ :=
    continuous_const.inner ((continuous_ambientHessianInvOp hK).clm_apply
      (hfderiv_S.clm_apply continuous_const))
  have hsum : Continuous fun x : S ↦
      ∑ i : Fin (n + 1), ⟪EuclideanSpace.single i (1 : ℝ),
        ambientHessianInvOp hK x (fderiv ℝ (gradient H) (x : E)
          (EuclideanSpace.single i (1 : ℝ)))⟫ := by
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum.sub (continuous_const.mul hf.continuous)

/-! #### Cone-volume measure mass, centroid, and basic operator properties -/

/-- For a $C^2_+$ convex body `K` in $\mathbb{R}^{n+1}$, `K.coneVolumeMeasure` is a finite Borel
measure on $\mathbb{S}^n$. -/
theorem IsC2Plus.isFiniteMeasure_coneVolumeMeasure {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus) :
    IsFiniteMeasure K.coneVolumeMeasure := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    sphere_compactSpace
  have hcont : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))) *
        LinearMap.det (tangentialHessian K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1)))) :=
    ((isC2Plus_iff.mp hK).1.continuousOn.comp_continuous continuous_subtype_val
      sphere_val_ne_zero).mul (continuous_det_tangentialHessian_sphere (isC2Plus_iff.mp hK).1
        fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
  exact isFiniteMeasure_withDensity_ofReal
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2

/-- Integration against `K.coneVolumeMeasure` for a $C^2_+$ convex body `K` with
$0 \in \mathrm{int}(K)$. -/
theorem integral_coneVolumeMeasure_eq_integral {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :
    ∫ x, f x ∂K.coneVolumeMeasure =
      ∫ x, f x *
          (K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))) *
            LinearMap.det
              (tangentialHessian K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1)))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  let w : S → ℝ := fun x ↦
    K.innerSupportFun (x : E) * LinearMap.det (tangentialHessian K.innerSupportFun (x : E))
  have hw_cont : Continuous w :=
    ((isC2Plus_iff.mp hK).1.continuousOn.comp_continuous continuous_subtype_val
      sphere_val_ne_zero).mul (continuous_det_tangentialHessian_sphere (isC2Plus_iff.mp hK).1
        fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
  have hw_pos (x : S) : 0 < w x :=
    mul_pos ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x) (hK.det_tangentialHessian_pos x)
  rw [coneVolumeMeasure_def]
  change ∫ x, f x ∂(volume : Measure E).toSphere.withDensity (ENNReal.ofReal ∘ w) = _
  rw [integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure E).toSphere)
    (ENNReal.measurable_ofReal.comp hw_cont.measurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only [Function.comp_apply, w]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_pos x).le, mul_comm])

/-- The cone-volume measure of the Euclidean unit ball `unitBall (n + 1)` coincides with the
spherical surface measure `volume.toSphere`. -/
@[simp]
theorem coneVolumeMeasure_unitBall (n : ℕ) :
    (unitBall (n + 1)).coneVolumeMeasure =
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [coneVolumeMeasure_def]
  have h1 :
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        ENNReal.ofReal ((unitBall (n + 1)).innerSupportFun
            (x : EuclideanSpace ℝ (Fin (n + 1))) *
          LinearMap.det (tangentialHessian (unitBall (n + 1)).innerSupportFun
            (x : EuclideanSpace ℝ (Fin (n + 1)))))) = 1 := by
    funext x; simp [innerSupportFun_unitBall, norm_eq_of_mem_sphere x, tangentialHessian_unitBall]
  rw [h1, withDensity_one]

/-- **Total mass of the cone-volume measure**: for any $C^2_+$ convex body $K$ in
$\mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$,
$$V_K(\mathbb{S}^n) = (n + 1)\,\mathrm{vol}(K).$$ -/
theorem coneVolumeMeasure_real_univ {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    K.coneVolumeMeasure.real Set.univ =
      ((n : ℝ) + 1) * volume.real (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hvol := hK.volume_real_eq_integral_det_tangentialHessian (by omega : 1 ≤ n + 1) h0
  have hint := integral_coneVolumeMeasure_eq_integral hK h0 (fun _ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at hint
  rw [Nat.cast_add_one] at hvol
  rw [hint, hvol]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

/-- Strict positivity of the total mass $V_K(\mathbb{S}^n)$ for any $C^2_+$ convex body $K$ in
$\mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$. -/
theorem coneVolumeMeasure_real_univ_pos {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    0 < K.coneVolumeMeasure.real Set.univ := by
  rw [coneVolumeMeasure_real_univ hK h0]
  have hvol_pos : (0 : ℝ≥0∞) < volume (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨0, h0⟩) (measure_mono interior_subset)
  exact mul_pos (by positivity) (ENNReal.toReal_pos hvol_pos.ne' K.isCompact.measure_lt_top.ne)

/-- **Centroid identity for the cone-volume measure**: for any $C^2_+$ convex body $K$ in
$\mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$ and every $w \in \mathbb{R}^{n+1}$,
$$\int_{\mathbb{S}^n} h_K(x)^{-1} \langle x, w \rangle \, \mathrm{d}V_K(x) = 0.$$ -/
theorem integral_inv_innerSupportFun_mul_inner_coneVolumeMeasure {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))))⁻¹ *
          ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), w⟫ ∂K.coneVolumeMeasure = 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  rw [integral_coneVolumeMeasure_eq_integral hK h0]
  have hsimp :
      (fun x : S ↦
          ((K.innerSupportFun (x : E))⁻¹ * ⟪(x : E), w⟫) *
            (K.innerSupportFun (x : E) *
              LinearMap.det (tangentialHessian K.innerSupportFun (x : E)))) =
        fun x : S ↦
          ⟪w, (x : E)⟫ * LinearMap.mixedDiscriminant
            (fun _ : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ) ↦
              tangentialHessian K.innerSupportFun (x : E)) := by
    funext x
    have hh_ne := ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
    rw [LinearMap.mixedDiscriminant_const]
    conv_lhs => rw [real_inner_comm]
    calc ((K.innerSupportFun (x : E))⁻¹ * ⟪w, (x : E)⟫) *
            (K.innerSupportFun (x : E) *
              LinearMap.det (tangentialHessian K.innerSupportFun (x : E)))
        = ((K.innerSupportFun (x : E))⁻¹ * K.innerSupportFun (x : E)) *
            (⟪w, (x : E)⟫ * LinearMap.det (tangentialHessian K.innerSupportFun (x : E))) := by
              ring
      _ = ⟪w, (x : E)⟫ * LinearMap.det (tangentialHessian K.innerSupportFun (x : E)) := by
              rw [inv_mul_cancel₀ hh_ne, one_mul]
  rw [hsimp, ← integral_mixedAreaMeasure_eq_integral_of_isC2Plus (by omega : 1 ≤ n + 1)
    (C := fun _ : Fin ((n + 1) - 1) ↦ K) (fun _ ↦ hK)]
  exact integral_inner_mixedAreaMeasure_eq_zero _ w

/-- The support Laplacian annihilates every constant function on $\mathbb{S}^n$ (`K.IsC2Plus`). -/
theorem IsC2Plus.supportLaplacian_const {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus) (c : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    K.supportLaplacian (fun _ ↦ c) x = 0 := by
  have hx_ne := sphere_val_ne_zero x
  have hev : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      K.innerSupportFun z *
        Metric.sphereZeroHomogExt (fun _ : Metric.sphere
          (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ c) z) =ᶠ[
      𝓝 (x : EuclideanSpace ℝ (Fin (n + 1)))]
      fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ c * K.innerSupportFun z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    rw [Metric.sphereZeroHomogExt_const_of_ne_zero hz, mul_comm]
  have hhess :
      tangentialHessian (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ K.innerSupportFun z *
          Metric.sphereZeroHomogExt (fun _ : Metric.sphere
            (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ c) z)
          (x : EuclideanSpace ℝ (Fin (n + 1))) =
        c • tangentialHessian K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))) := by
    have h1 : tangentialHessian (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ K.innerSupportFun z *
          Metric.sphereZeroHomogExt (fun _ : Metric.sphere
            (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ c) z)
          (x : EuclideanSpace ℝ (Fin (n + 1))) =
        tangentialHessian (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ c * K.innerSupportFun z)
          (x : EuclideanSpace ℝ (Fin (n + 1))) := by
      ext v; simp only [tangentialHessian_apply]
      have hg : gradient (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ K.innerSupportFun z *
            Metric.sphereZeroHomogExt (fun _ : Metric.sphere
              (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ c) z) =ᶠ[
          𝓝 (x : EuclideanSpace ℝ (Fin (n + 1)))]
          gradient (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ c * K.innerSupportFun z) := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        simp only [gradient]; congr 1; exact hy.fderiv_eq
      rw [hg.fderiv_eq]
    rw [h1, tangentialHessian_const_mul_of_contDiffOn (isC2Plus_iff.mp hK).1 c hx_ne]
  rw [supportLaplacian_def, hhess, LinearMap.comp_smul, map_smul,
    hK.tangentialHessianInv_comp_tangentialHessian x, LinearMap.trace_id, finrank_orth_sphere x,
    smul_eq_mul, mul_comm, sub_self]

/-- Additivity of the support Laplacian on $C^2(\mathbb{S}^n)$. -/
theorem IsC2Plus.supportLaplacian_add {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf₁ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₁) (hf₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₂)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    K.supportLaplacian (fun y ↦ f₁ y + f₂ y) x =
      K.supportLaplacian f₁ x + K.supportLaplacian f₂ x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      K.innerSupportFun z * Metric.sphereZeroHomogExt (fun y ↦ f₁ y + f₂ y) z) =
      fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f₁ z +
        K.innerSupportFun z * Metric.sphereZeroHomogExt f₂ z := by
    funext z; rw [Metric.sphereZeroHomogExt_add, mul_add]
  rw [supportLaplacian_def, supportLaplacian_def, supportLaplacian_def, hfun,
    tangentialHessian_add_of_contDiffOn (supportMul_contDiffOn hK hf₁)
      (supportMul_contDiffOn hK hf₂) (sphere_val_ne_zero x), LinearMap.comp_add, map_add]
  ring

/-- Scalar multiplication compatibility of the support Laplacian on $C^2(\mathbb{S}^n)$. -/
theorem IsC2Plus.supportLaplacian_smul {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus) (c : ℝ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    K.supportLaplacian (fun y ↦ c * f y) x = c * K.supportLaplacian f x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      K.innerSupportFun z * Metric.sphereZeroHomogExt (fun y ↦ c * f y) z) =
      fun z ↦ c * (K.innerSupportFun z * Metric.sphereZeroHomogExt f z) := by
    funext z
    have hsm : Metric.sphereZeroHomogExt (fun y ↦ c * f y) z =
        c * Metric.sphereZeroHomogExt f z := by
      simpa [Pi.smul_apply, smul_eq_mul] using Metric.sphereZeroHomogExt_smul c f z
    rw [hsm]; ring
  rw [supportLaplacian_def, supportLaplacian_def, hfun,
    tangentialHessian_const_mul_of_contDiffOn (supportMul_contDiffOn hK hf) c
      (sphere_val_ne_zero x), LinearMap.comp_smul, map_smul, smul_eq_mul]
  ring

/-! #### Carré du champ for the support Laplacian -/

private lemma hasFDerivAt_gradient_mul_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u ({0}ᶜ : Set E)) (hv : ContDiffOn ℝ 2 v ({0}ᶜ : Set E))
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (gradient (fun z ↦ u z * v z))
      ((innerSL ℝ (gradient u x)).smulRight (gradient v x) + u x • fderiv ℝ (gradient v) x +
        (innerSL ℝ (gradient v x)).smulRight (gradient u x) + v x • fderiv ℝ (gradient u) x) x := by
  have hu_at := hu.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  have hv_at := hv.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  have hev : (fun z ↦ u z • gradient v z + v z • gradient u z) =ᶠ[𝓝 x]
      gradient (fun z ↦ u z * v z) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with z hz
    have hdu := (hu.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt
      (by simp)
    have hdv := (hv.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt
      (by simp)
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      ((hdu.hasGradientAt.hasFDerivAt.mul hdv.hasGradientAt.hasFDerivAt).congr_fderiv
        (by ext w; simp))).gradient.symm
  have hgu_fd : HasFDerivAt u (innerSL ℝ (gradient u x)) x :=
    (hu_at.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
  have hgv_fd : HasFDerivAt v (innerSL ℝ (gradient v x)) x :=
    (hv_at.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
  have hgrad_u : DifferentiableAt ℝ (gradient u) x :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x
      ((hu_at.fderiv_right le_rfl).differentiableAt one_ne_zero)
  have hgrad_v : DifferentiableAt ℝ (gradient v) x :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp x
      ((hv_at.fderiv_right le_rfl).differentiableAt one_ne_zero)
  refine ((hgu_fd.smul hgrad_v.hasFDerivAt).add
    (hgv_fd.smul hgrad_u.hasFDerivAt)).congr_of_eventuallyEq hev.symm |>.congr_fderiv ?_
  ext w; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]; abel

private lemma trace_comp_rankOne_orth {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (T : W →ₗ[ℝ] W) (u w : W) :
    LinearMap.trace ℝ W (T ∘ₗ (innerSL ℝ u).toLinearMap.smulRight w) = ⟪u, T w⟫ := by
  let b := stdOrthonormalBasis ℝ W
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (b.sum_inner_mul_inner u (T w))
  simp [LinearMap.comp_apply, real_inner_smul_right, real_inner_comm (b i) u]

/-- **Carré-du-champ identity for the support Laplacian**: for any $C^2_+$ convex body `K` in
$\mathbb{R}^{n+1}$ and any $f_1, f_2 \in C^2(\mathbb{S}^n)$,
$$L_K(f_1 f_2)(x) = f_1(x)\,L_K f_2(x) + f_2(x)\,L_K f_1(x) + 2\,\mathcal{E}_K(f_1, f_2)(x).$$ -/
theorem IsC2Plus.supportLaplacian_mul {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf₁ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₁) (hf₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₂)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    K.supportLaplacian (fun y ↦ f₁ y * f₂ y) x =
      f₁ x * K.supportLaplacian f₂ x + f₂ x * K.supportLaplacian f₁ x +
        2 * K.supportDirichletPairing f₁ f₂ x := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hx_ne := sphere_val_ne_zero x
  let h := K.innerSupportFun; let g₁ := Metric.sphereZeroHomogExt f₁
  let g₂ := Metric.sphereZeroHomogExt f₂
  let H₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ h z * g₁ z
  let H₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ h z * g₂ z
  let H₁₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z ↦ h z * Metric.sphereZeroHomogExt (fun y ↦ f₁ y * f₂ y) z
  have hg₁_diff := Metric.contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt.mp hf₁
  have hg₂_diff := Metric.contMDiff_sphere_iff_contDiffOn_sphereZeroHomogExt.mp hf₂
  have hev_H₁₂ : H₁₂ =ᶠ[𝓝 (x : EuclideanSpace ℝ (Fin (n + 1)))]
      fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ H₁ z * g₂ z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    dsimp only [H₁₂, H₁, g₁, g₂]; rw [Metric.sphereZeroHomogExt_mul_of_ne_zero hz, mul_assoc]
  have hgrad_H₁₂ : gradient H₁₂ =ᶠ[𝓝 (x : EuclideanSpace ℝ (Fin (n + 1)))]
      gradient (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ H₁ z * g₂ z) := by
    filter_upwards [hev_H₁₂.eventuallyEq_nhds] with z hz
    simp only [gradient]; congr 1; exact hz.fderiv_eq
  have hfd_H₁₂ : fderiv ℝ (gradient H₁₂) (x : EuclideanSpace ℝ (Fin (n + 1))) =
      (innerSL ℝ (gradient H₁ (x : EuclideanSpace ℝ (Fin (n + 1))))).smulRight
          (gradient g₂ (x : EuclideanSpace ℝ (Fin (n + 1)))) +
        H₁ (x : EuclideanSpace ℝ (Fin (n + 1))) •
          fderiv ℝ (gradient g₂) (x : EuclideanSpace ℝ (Fin (n + 1))) +
        (innerSL ℝ (gradient g₂ (x : EuclideanSpace ℝ (Fin (n + 1))))).smulRight
          (gradient H₁ (x : EuclideanSpace ℝ (Fin (n + 1)))) +
        g₂ (x : EuclideanSpace ℝ (Fin (n + 1))) •
          fderiv ℝ (gradient H₁) (x : EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [hgrad_H₁₂.fderiv_eq,
      (hasFDerivAt_gradient_mul_of_contDiffOn (supportMul_contDiffOn hK hf₁) hg₂_diff hx_ne).fderiv]
  have hfd_H₂ : fderiv ℝ (gradient H₂) (x : EuclideanSpace ℝ (Fin (n + 1))) =
      (innerSL ℝ (gradient h (x : EuclideanSpace ℝ (Fin (n + 1))))).smulRight
          (gradient g₂ (x : EuclideanSpace ℝ (Fin (n + 1)))) +
        h (x : EuclideanSpace ℝ (Fin (n + 1))) •
          fderiv ℝ (gradient g₂) (x : EuclideanSpace ℝ (Fin (n + 1))) +
        (innerSL ℝ (gradient g₂ (x : EuclideanSpace ℝ (Fin (n + 1))))).smulRight
          (gradient h (x : EuclideanSpace ℝ (Fin (n + 1)))) +
        g₂ (x : EuclideanSpace ℝ (Fin (n + 1))) •
          fderiv ℝ (gradient h) (x : EuclideanSpace ℝ (Fin (n + 1))) :=
    (hasFDerivAt_gradient_mul_of_contDiffOn (isC2Plus_iff.mp hK).1 hg₂_diff hx_ne).fderiv
  have hg₁_x : g₁ (x : EuclideanSpace ℝ (Fin (n + 1))) = f₁ x :=
    Metric.sphereZeroHomogExt_coe_sphere f₁ x
  have hg₂_x : g₂ (x : EuclideanSpace ℝ (Fin (n + 1))) = f₂ x :=
    Metric.sphereZeroHomogExt_coe_sphere f₂ x
  have hgrad_g₁ : gradient g₁ (x : EuclideanSpace ℝ (Fin (n + 1))) = Metric.sphereGrad f₁ x :=
    (Metric.sphereGrad_eq_gradient_sphereZeroHomogExt ((hf₁ x).mdifferentiableAt (by simp))).symm
  have hgrad_g₂ : gradient g₂ (x : EuclideanSpace ℝ (Fin (n + 1))) = Metric.sphereGrad f₂ x :=
    (Metric.sphereGrad_eq_gradient_sphereZeroHomogExt ((hf₂ x).mdifferentiableAt (by simp))).symm
  have hgrad_H₁ : gradient H₁ (x : EuclideanSpace ℝ (Fin (n + 1))) =
      h (x : EuclideanSpace ℝ (Fin (n + 1))) • Metric.sphereGrad f₁ x +
        f₁ x • gradient h (x : EuclideanSpace ℝ (Fin (n + 1))) := by
    have hh_at := ((isC2Plus_iff.mp hK).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt (by simp)
    have hg₁_at := (hg₁_diff.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt (by simp)
    have hfd_h := hh_at.hasGradientAt.hasFDerivAt
    have hfd_g₁ := hg₁_at.hasGradientAt.hasFDerivAt
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((hfd_h.mul hfd_g₁).congr_fderiv ?_)).gradient
    ext w
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left]
    change h (x : EuclideanSpace ℝ (Fin (n + 1))) *
        ⟪gradient g₁ (x : EuclideanSpace ℝ (Fin (n + 1))), w⟫ +
      g₁ (x : EuclideanSpace ℝ (Fin (n + 1))) *
        ⟪gradient h (x : EuclideanSpace ℝ (Fin (n + 1))), w⟫ = _
    rw [hg₁_x, hgrad_g₁]
  let W := (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ
  let G₁ := Metric.sphereGradOrth f₁ x; let G₂ := Metric.sphereGradOrth f₂ x
  have hhess_rel :
      tangentialHessian H₁₂ (x : EuclideanSpace ℝ (Fin (n + 1))) =
        f₁ x • tangentialHessian H₂ (x : EuclideanSpace ℝ (Fin (n + 1))) +
          f₂ x • tangentialHessian H₁ (x : EuclideanSpace ℝ (Fin (n + 1))) -
          (f₁ x * f₂ x) • tangentialHessian h (x : EuclideanSpace ℝ (Fin (n + 1))) +
          h (x : EuclideanSpace ℝ (Fin (n + 1))) •
            ((innerSL ℝ G₁).toLinearMap.smulRight G₂ +
              (innerSL ℝ G₂).toLinearMap.smulRight G₁) := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    simp only [tangentialHessian_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower]
    change W.starProjection (fderiv ℝ (gradient H₁₂) (x : EuclideanSpace ℝ (Fin (n + 1)))
        (v : EuclideanSpace ℝ (Fin (n + 1)))) =
      f₁ x • W.starProjection (fderiv ℝ (gradient H₂) (x : EuclideanSpace ℝ (Fin (n + 1)))
        (v : EuclideanSpace ℝ (Fin (n + 1)))) +
      f₂ x • W.starProjection (fderiv ℝ (gradient H₁) (x : EuclideanSpace ℝ (Fin (n + 1)))
        (v : EuclideanSpace ℝ (Fin (n + 1)))) -
      (f₁ x * f₂ x) • W.starProjection (fderiv ℝ (gradient h) (x : EuclideanSpace ℝ (Fin (n + 1)))
        (v : EuclideanSpace ℝ (Fin (n + 1)))) +
      h (x : EuclideanSpace ℝ (Fin (n + 1))) • (⟪G₁, v⟫ • (G₂ : EuclideanSpace ℝ (Fin (n + 1))) +
        ⟪G₂, v⟫ • (G₁ : EuclideanSpace ℝ (Fin (n + 1))))
    rw [hfd_H₁₂, hfd_H₂]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      map_add, map_smul, H₁, hg₁_x, hg₂_x, hgrad_g₂, hgrad_H₁,
      W.starProjection_eq_self_iff.mpr (Metric.sphereGrad_mem_orthogonal f₁ x),
      W.starProjection_eq_self_iff.mpr (Metric.sphereGrad_mem_orthogonal f₂ x),
      smul_add, smul_smul, Submodule.coe_inner, G₁, G₂, Metric.coe_sphereGradOrth]
    module
  simp only [supportLaplacian_def, supportDirichletPairing_def, ← Metric.coe_sphereGradOrth]
  change LinearMap.trace ℝ W (K.tangentialHessianInv x ∘ₗ
      tangentialHessian H₁₂ (x : EuclideanSpace ℝ (Fin (n + 1)))) - (n : ℝ) * (f₁ x * f₂ x) =
    f₁ x * (LinearMap.trace ℝ W (K.tangentialHessianInv x ∘ₗ
      tangentialHessian H₂ (x : EuclideanSpace ℝ (Fin (n + 1)))) - (n : ℝ) * f₂ x) +
    f₂ x * (LinearMap.trace ℝ W (K.tangentialHessianInv x ∘ₗ
      tangentialHessian H₁ (x : EuclideanSpace ℝ (Fin (n + 1)))) - (n : ℝ) * f₁ x) +
    2 * (h (x : EuclideanSpace ℝ (Fin (n + 1))) *
      ⟪K.tangentialHessianInv x G₁, G₂⟫)
  rw [hhess_rel, LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_add,
    LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.comp_smul,
    LinearMap.comp_add, map_add, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, map_add,
    hK.tangentialHessianInv_comp_tangentialHessian x, LinearMap.trace_id, finrank_orth_sphere x,
    trace_comp_rankOne_orth, trace_comp_rankOne_orth,
    ← hK.tangentialHessianInv_isSymmetric x G₁ G₂,
    real_inner_comm G₂ (K.tangentialHessianInv x G₁)]
  simp only [smul_eq_mul]; ring

/-- The product $h_K \tilde{f}$ as an element of `homogC2Submodule (n + 1)` for a $C^2_+$ convex
body `K` and $f \in C^2(\mathbb{S}^n)$. -/
def supportMulHomogC2 {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) : homogC2Submodule (n + 1) :=
  ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z,
    mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf, supportMul_homog K f⟩⟩

/-- Uniform operator-norm bound for `K.supportDirichletPairing` on $\mathbb{S}^n$: there exists
$C \ge 0$ such that $|\mathcal{E}_K(f_1, f_2)(x)| \le C \|\bar{\nabla} f_1(x)\|
\|\bar{\nabla} f_2(x)\|$ for all $f_1, f_2$ and $x \in \mathbb{S}^n$. -/
theorem IsC2Plus.exists_bound_supportDirichletPairing {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ C ≥ 0, ∀ (f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      |K.supportDirichletPairing f₁ f₂ x| ≤
        C * ‖Metric.sphereGrad f₁ x‖ * ‖Metric.sphereGrad f₂ x‖ := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := sphere_compactSpace
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (((isC2Plus_iff.mp hK).1.continuousOn.comp_continuous continuous_subtype_val
      sphere_val_ne_zero).mul (continuous_ambientHessianInvOp hK).norm).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun f₁ f₂ x ↦ ?_⟩
  rw [supportDirichletPairing_def,
    ← ambientHessianInvOp_apply_orth hK x (Metric.sphereGradOrth f₁ x),
    Metric.coe_sphereGradOrth (E := E), abs_mul,
    abs_of_pos ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x)]
  have hcs := (abs_real_inner_le_norm (ambientHessianInvOp hK x (Metric.sphereGrad f₁ x))
    (Metric.sphereGrad f₂ x)).trans (mul_le_mul_of_nonneg_right
      ((ambientHessianInvOp hK x).le_opNorm _) (norm_nonneg _))
  have hBx : K.innerSupportFun (x : E) * ‖ambientHessianInvOp hK x‖ ≤ max B 0 :=
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hB x (Set.mem_univ x))).trans (le_max_left B 0)
  calc K.innerSupportFun (x : E) *
          |⟪ambientHessianInvOp hK x (Metric.sphereGrad f₁ x), Metric.sphereGrad f₂ x⟫|
      ≤ (K.innerSupportFun (x : E) * ‖ambientHessianInvOp hK x‖) *
          (‖Metric.sphereGrad f₁ x‖ * ‖Metric.sphereGrad f₂ x‖) := by
        linarith [mul_le_mul_of_nonneg_left hcs
          ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).le]
    _ ≤ max B 0 * ‖Metric.sphereGrad f₁ x‖ * ‖Metric.sphereGrad f₂ x‖ := by
        rw [mul_assoc (max B 0)]
        exact mul_le_mul_of_nonneg_right hBx (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Pointwise sequential continuity of `K.supportDirichletPairing` in its first argument with
respect to spherical gradients. -/
theorem IsC2Plus.tendsto_supportDirichletPairing_left {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {g : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    {f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hg : Tendsto (fun k ↦ Metric.sphereGrad (g k) x) atTop (𝓝 (Metric.sphereGrad f₁ x))) :
    Tendsto (fun k ↦ K.supportDirichletPairing (g k) f₂ x) atTop
      (𝓝 (K.supportDirichletPairing f₁ f₂ x)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  simp_rw [supportDirichletPairing_def, ← ambientHessianInvOp_apply_orth hK x,
    Metric.coe_sphereGradOrth (E := E)]
  exact tendsto_const_nhds.mul
    ((((ambientHessianInvOp hK x).continuous.tendsto _).comp hg).inner tendsto_const_nhds)

end Euclidean

end OperatorsAndMeasures

end ConvexBody

end
