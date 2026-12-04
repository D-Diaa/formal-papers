/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.OperatorSpace.SystemTensor
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Tensor Duality, Continuous-Function Identification, and Matrix Nuclearity

This module develops minimal and maximal operator system tensor characterizations, tensor-duality
isomorphisms, and nuclearity of finite matrix algebras:

1. **Minimal tensor product with `M_n(ℂ)` and `C(Y, ℂ)`**:
   - `OperatorSubsystem.evalLeftCStarMatrix` and
     `OperatorSubsystem.minTensorMatrixNonneg_left_cstarMatrix_iff`: positivity in
     `M_p(M_n(ℂ) ⊗_min F)` coincides with matrix positivity in `M_p(M_n(B))`.
   - `OperatorSubsystem.evalRightCStarMatrix` and
     `OperatorSubsystem.minTensorMatrixNonneg_right_cstarMatrix_iff`: symmetric right-hand form.
   - `OperatorSubsystem.evalLeftContinuousMap` and
     `OperatorSubsystem.minTensorMatrixNonneg_left_continuousMap_iff`: for compact `Y` and
     `E : OperatorSubsystem C(Y, ℂ)`, `X ∈ M_p(E ⊗_min F)_+` iff pointwise evaluation at every
     `y : Y` lies in `M_p(F)_+`.
2. **Dual characterization of minimal tensor positivity**:
   - `OperatorSubsystem.tensorDualEval`,
     `OperatorSubsystem.minTensorMatrixNonneg_iff_forall_dualMatrixNonneg`, and
     `OperatorSubsystem.minTensorMatrixNonneg_one_iff_forall_dualMatrixNonneg`: identification of
     `(E ⊗_min F)_+` with completely positive maps `E^d → F` via pairing against
     `DualMatrixNonneg E`.
   - `OperatorSubsystem.tensorPairMap`,
     `OperatorSubsystem.minTensorMatrixNonneg_dualPair_iff_isCompletelyPositive`,
     `OperatorSubsystem.tensorPairMatrixMap`, and
     `OperatorSubsystem.minTensorMatrixNonneg_dualPair_matrix_iff_isCompletelyPositive`:
     given a finite-dimensional complete order isomorphism `E' ≃ (E →ₗ[ℂ] ℂ)`, elements of
     `(E' ⊗_min F)_+` (and `M_p(E' ⊗_min F)_+`) correspond to completely positive maps
     `E → F` (and `E → M_p(F)`).
3. **Maximal tensor decompositions and nuclearity of `M_n(ℂ)`**:
   - `OperatorSubsystem.exists_sum_cstarMatrix_nonneg_of_maxTensorMatrixNonneg_add_pos`,
     `OperatorSubsystem.exists_sum_cstarMatrix_nonneg_of_maxTensorMatrixNonneg_sub_pos`, and
     `OperatorSubsystem.maxTensorMatrixNonneg_one_of_eq_sum_cstarMatrix_nonneg`: characterization of
     strict interior and closed elements in `(E ⊗_max F)_+` via sums `∑ i j, a i j ⊗ₜ b i j`
     with positive matrices `a ∈ M_N(E)_+`, `b ∈ M_N(F)_+`.
   - `OperatorSubsystem.isNuclear_cstarMatrix`: `⊤ : OperatorSubsystem (CStarMatrix n n ℂ)` is
     nuclear (`M_n(ℂ) ⊗_min T = M_n(ℂ) ⊗_max T`).
4. **Base-case and sharpness witnesses**:
   - `OperatorSubsystem.minTensorMatrixNonneg_universalChoi_fin_two` and
     `OperatorSubsystem.not_minTensorMatrixNonneg_swapChoi_fin_two`.

## Main declarations

- `OperatorSubsystem.evalLeftCStarMatrix`,
  `OperatorSubsystem.minTensorMatrixNonneg_left_cstarMatrix_iff`,
  `OperatorSubsystem.evalRightCStarMatrix`,
  `OperatorSubsystem.minTensorMatrixNonneg_right_cstarMatrix_iff`,
  `OperatorSubsystem.evalLeftContinuousMap`,
  `OperatorSubsystem.minTensorMatrixNonneg_left_continuousMap_iff`.
- `OperatorSubsystem.tensorDualEval`,
  `OperatorSubsystem.minTensorMatrixNonneg_iff_forall_dualMatrixNonneg`,
  `OperatorSubsystem.minTensorMatrixNonneg_one_iff_forall_dualMatrixNonneg`,
  `OperatorSubsystem.tensorPairMap`,
  `OperatorSubsystem.minTensorMatrixNonneg_dualPair_iff_isCompletelyPositive`,
  `OperatorSubsystem.tensorPairMatrixMap`,
  `OperatorSubsystem.minTensorMatrixNonneg_dualPair_matrix_iff_isCompletelyPositive`.
- `OperatorSubsystem.exists_sum_cstarMatrix_nonneg_of_maxTensorMatrixNonneg_add_pos`,
  `OperatorSubsystem.exists_sum_cstarMatrix_nonneg_of_maxTensorMatrixNonneg_sub_pos`,
  `OperatorSubsystem.maxTensorMatrixNonneg_one_of_eq_sum_cstarMatrix_nonneg`,
  `OperatorSubsystem.isNuclear_cstarMatrix`.
- `OperatorSubsystem.minTensorMatrixNonneg_universalChoi_fin_two`,
  `OperatorSubsystem.not_minTensorMatrixNonneg_swapChoi_fin_two`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix TensorProduct Topology

namespace OperatorSubsystem

universe u v w z

/-! ### 1. Minimal Tensor Products with `M_n(ℂ)` and `C(Y, ℂ)` -/

section MatrixAndContinuousEval

variable {A : Type u} [CStarAlgebra A]
variable {B : Type v} [CStarAlgebra B]

/-- Canonical evaluation map `(⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) ⊗[ℂ] F →ₗ[ℂ]
CStarMatrix n n B` sending `M ⊗ₜ f` to `[M r s • (f : B)]`. -/
@[expose] def evalLeftCStarMatrix (n : Type*) [Fintype n] [DecidableEq n]
    (F : OperatorSubsystem B) :
    (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) ⊗[ℂ] F →ₗ[ℂ] CStarMatrix n n B :=
  TensorProduct.lift
    { toFun := fun M : (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) ↦
        { toFun := fun f : F ↦
            CStarMatrix.ofMatrix <| Matrix.of fun r s ↦ (M : CStarMatrix n n ℂ) r s • (f : B)
          map_add' := fun f₁ f₂ ↦ by ext r s; simp [smul_add]
          map_smul' := fun c f ↦ by ext r s; simp [smul_smul, mul_comm] }
      map_add' := fun M₁ M₂ ↦ by ext f r s; simp [add_smul]
      map_smul' := fun c M ↦ by ext f r s; simp [smul_smul] }

theorem evalLeftCStarMatrix_def (n : Type*) [Fintype n] [DecidableEq n]
    (F : OperatorSubsystem B) :
    evalLeftCStarMatrix n F =
      TensorProduct.lift
        { toFun := fun M : (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) ↦
            { toFun := fun f : F ↦
                CStarMatrix.ofMatrix <| Matrix.of fun r s ↦
                  (M : CStarMatrix n n ℂ) r s • (f : B)
              map_add' := fun f₁ f₂ ↦ by ext r s; simp [smul_add]
              map_smul' := fun c f ↦ by ext r s; simp [smul_smul, mul_comm] }
          map_add' := fun M₁ M₂ ↦ by ext f r s; simp [add_smul]
          map_smul' := fun c M ↦ by ext f r s; simp [smul_smul] } := rfl

@[simp, grind =] theorem evalLeftCStarMatrix_tmul (n : Type*) [Fintype n] [DecidableEq n]
    (F : OperatorSubsystem B) (M : (⊤ : OperatorSubsystem (CStarMatrix n n ℂ))) (f : F)
    (r s : n) :
    evalLeftCStarMatrix n F (M ⊗ₜ[ℂ] f) r s = (M : CStarMatrix n n ℂ) r s • (f : B) := rfl

/-- Canonical right evaluation map `E ⊗[ℂ] (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) →ₗ[ℂ]
CStarMatrix n n A` sending `e ⊗ₜ M` to `[M r s • (e : A)]`. -/
@[expose] def evalRightCStarMatrix (E : OperatorSubsystem A) (n : Type*) [Fintype n]
    [DecidableEq n] :
    E ⊗[ℂ] (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) →ₗ[ℂ] CStarMatrix n n A :=
  (evalLeftCStarMatrix n E).comp (TensorProduct.comm ℂ E _).toLinearMap

theorem evalRightCStarMatrix_def (E : OperatorSubsystem A) (n : Type*) [Fintype n]
    [DecidableEq n] :
    evalRightCStarMatrix E n =
      (evalLeftCStarMatrix n E).comp (TensorProduct.comm ℂ E _).toLinearMap := rfl

@[simp, grind =] theorem evalRightCStarMatrix_tmul (E : OperatorSubsystem A) (n : Type*)
    [Fintype n] [DecidableEq n] (e : E) (M : (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)))
    (r s : n) :
    evalRightCStarMatrix E n (e ⊗ₜ[ℂ] M) r s = (M : CStarMatrix n n ℂ) r s • (e : A) := rfl

/-- Point-evaluation linear map `E ⊗[ℂ] F →ₗ[ℂ] F` at `y : Y` for
`E : OperatorSubsystem C(Y, ℂ)`. -/
@[expose] def evalLeftContinuousMap {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (E : OperatorSubsystem C(Y, ℂ)) (F : OperatorSubsystem B) (y : Y) :
    E ⊗[ℂ] F →ₗ[ℂ] F :=
  TensorProduct.lift
    { toFun := fun g : E ↦
        { toFun := fun f : F ↦ ((g : C(Y, ℂ)) y) • f
          map_add' := fun f₁ f₂ ↦ smul_add _ _ _
          map_smul' := fun c f ↦ smul_comm _ _ _ }
      map_add' := fun g₁ g₂ ↦ by ext f; simp [add_smul]
      map_smul' := fun c g ↦ by ext f; simp [smul_smul] }

theorem evalLeftContinuousMap_def {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (E : OperatorSubsystem C(Y, ℂ)) (F : OperatorSubsystem B) (y : Y) :
    evalLeftContinuousMap E F y =
      TensorProduct.lift
        { toFun := fun g : E ↦
            { toFun := fun f : F ↦ ((g : C(Y, ℂ)) y) • f
              map_add' := fun f₁ f₂ ↦ smul_add _ _ _
              map_smul' := fun c f ↦ smul_comm _ _ _ }
          map_add' := fun g₁ g₂ ↦ by ext f; simp [add_smul]
          map_smul' := fun c g ↦ by ext f; simp [smul_smul] } := rfl

@[simp, grind =] theorem evalLeftContinuousMap_tmul {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] (E : OperatorSubsystem C(Y, ℂ)) (F : OperatorSubsystem B) (y : Y)
    (g : E) (f : F) :
    evalLeftContinuousMap E F y (g ⊗ₜ[ℂ] f) = ((g : C(Y, ℂ)) y) • f := rfl

end MatrixAndContinuousEval

section MatrixAndContinuousPositivity

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma cstarMatrix_block_kraus_nonneg {n k m : ℕ} {B' : Type*}
    [CStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
    (Ψ : B' →CP CStarMatrix (Fin m) (Fin m) ℂ)
    (K : (Fin n × Fin k) → CStarMatrix (Fin n) (Fin k) ℂ)
    {p : Type*} [Fintype p]
    (M : CStarMatrix (p × Fin n) (p × Fin n) B') (hM : 0 ≤ M) :
    0 ≤ (CStarMatrix.ofMatrix <| Matrix.of fun (u v : p × (Fin k × Fin m)) ↦
      ∑ t : Fin n × Fin k, ∑ r : Fin n, ∑ s : Fin n,
        star (K t r u.2.1) * (Ψ (M (u.1, r) (v.1, s)) u.2.2 v.2.2) * K t s v.2.1) := by
  classical
  let e : p × Fin n ≃ Fin (Fintype.card (p × Fin n)) := Fintype.equivFin (p × Fin n)
  let M' : CStarMatrix (Fin (Fintype.card (p × Fin n))) (Fin (Fintype.card (p × Fin n))) B' :=
    CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm M) e.symm e.symm)
  have hM' : M' = CStarMatrix.reindexₐ ℂ B' e M := by ext a b; rfl
  have hM'Ψ : 0 ≤ M'.map Ψ := Ψ.map_cstarMatrix_nonneg M' (hM'.symm ▸ map_nonneg _ hM)
  have hMΨ : 0 ≤ M.map Ψ := by
    have hback : M.map Ψ =
        (CStarMatrix.reindexₐ ℂ (CStarMatrix (Fin m) (Fin m) ℂ) e).symm (M'.map Ψ) := by
      ext a b x y
      rw [← CStarMatrix.reindexₐ_symm, CStarMatrix.reindexₐ_apply]
      change Ψ (M a b) x y = Ψ (M (e.symm (e a)) (e.symm (e b))) x y
      simp
    exact hback ▸ map_nonneg _ hM'Ψ
  let P : Matrix ((p × Fin n) × Fin m) ((p × Fin n) × Fin m) ℂ :=
    CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv (M.map Ψ))
  have hP : P.PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hMΨ)
  let W : (Fin n × Fin k) → Matrix ((p × Fin n) × Fin m) (p × (Fin k × Fin m)) ℂ :=
    fun t q x ↦ if q.1.1 = x.1 ∧ q.2 = x.2.2 then K t q.1.2 x.2.1 else 0
  have hsum_eq :
      (CStarMatrix.ofMatrix <| Matrix.of fun (u v : p × (Fin k × Fin m)) ↦
        ∑ t : Fin n × Fin k, ∑ r : Fin n, ∑ s : Fin n,
          star (K t r u.2.1) * (Ψ (M (u.1, r) (v.1, s)) u.2.2 v.2.2) * K t s v.2.1) =
      ∑ t : Fin n × Fin k, CStarMatrix.ofMatrix ((W t).conjTranspose * P * W t) := by
    ext ⟨i, ⟨u, a⟩⟩ ⟨j, ⟨v, b⟩⟩
    rw [CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change (∑ r : Fin n, ∑ s : Fin n,
        star (K t r u) * P ((i, r), a) ((j, s), b) * K t s v) =
      ∑ q₂ : (p × Fin n) × Fin m,
        (∑ q₁ : (p × Fin n) × Fin m, star (W t q₁ (i, (u, a))) * P q₁ q₂) *
          W t q₂ (j, (v, b))
    symm
    have hq2 (y : p × Fin n) (c : Fin m) :
        (∑ q₁ : (p × Fin n) × Fin m, star (W t q₁ (i, (u, a))) * P q₁ (y, c)) *
          W t (y, c) (j, (v, b)) =
        if y.1 = j ∧ c = b then
          (∑ r : Fin n, star (K t r u) * P ((i, r), a) ((j, y.2), b)) * K t y.2 v
        else 0 := by
      by_cases hy : y.1 = j ∧ c = b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
          show W t (y, c) (j, (v, b)) = K t y.2 v from ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
        congr 1
        rw [Fintype.sum_prod_type]
        have hq1_row (x : p × Fin n) :
            (∑ d : Fin m, star (W t (x, d) (i, (u, a))) * P (x, d) (y, c)) =
            if x.1 = i then star (K t x.2 u) * P ((i, x.2), a) ((j, y.2), b) else 0 := by
          by_cases hx : x.1 = i
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Finset.sum_eq_single a]
            · have hW' : W t (x, a) (i, (u, a)) = K t x.2 u :=
                ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, rfl⟩ h)
              have h1 : (x, a) = ((i, x.2), a) := Prod.ext (Prod.ext hx rfl) rfl
              have h2 : (y, c) = ((j, y.2), b) := Prod.ext (Prod.ext hy.1 rfl) hy.2
              rw [hW', h1, h2]
            · intro d _ hd
              rw [show W t (x, d) (i, (u, a)) = 0 from
                ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hd), star_zero, zero_mul]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
            exact Finset.sum_eq_zero fun d _ ↦ by
              rw [show W t (x, d) (i, (u, a)) = 0 from
                ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hx), star_zero, zero_mul]
        simp_rw [hq1_row, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hx; simp [hx]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
          show W t (y, c) (j, (v, b)) = 0 from ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero]
    rw [Fintype.sum_prod_type]
    simp_rw [hq2, Fintype.sum_prod_type]
    have hfin_y (x : p) :
        (∑ r : Fin n, ∑ c : Fin m,
          if x = j ∧ c = b then
            (∑ r' : Fin n, star (K t r' u) * P ((i, r'), a) ((j, r), b)) * K t r v
          else 0) =
        if x = j then
          ∑ s : Fin n, (∑ r' : Fin n, star (K t r' u) * P ((i, r'), a) ((j, s), b)) * K t s v
        else 0 := by
      by_cases hx : x = j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp [hx]
        · intro c _ hc; simp [hc]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
        exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hx]
    simp_rw [hfin_y]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Finset.sum_mul]; exact Finset.sum_comm
    · intro x _ hx; simp [hx]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum_eq]
  exact Finset.sum_nonneg fun t _ ↦
    CStarMatrix.nonneg_iff_posSemidef.mpr (hP.conjTranspose_mul_mul_same (W t))

/-- **Minimal tensor identification with `M_n(B)`**: a matrix `X` over `M_n(ℂ) ⊗ F` belongs to
`M_p(M_n(ℂ) ⊗_min F)_+` iff `X.map (evalLeftCStarMatrix n F)` is positive in `M_p(M_n(B))`. -/
theorem minTensorMatrixNonneg_left_cstarMatrix_iff (n : Type*) [Fintype n] [DecidableEq n]
    (F : OperatorSubsystem B) {p : Type*} [Fintype p]
    (X : CStarMatrix p p ((⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) ⊗[ℂ] F)) :
    MinTensorMatrixNonneg (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) F X ↔
      0 ≤ X.map (evalLeftCStarMatrix n F) := by
  classical
  let e_n : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  refine ⟨fun hX ↦ ?_, fun hX k m φ ψ hφ hψ ↦ ?_⟩
  · let M_B : CStarMatrix (p × n) (p × n) (⊤ : OperatorSubsystem B) :=
      CStarMatrix.ofMatrix <| Matrix.of fun u v ↦
        topEquiv B (CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (evalLeftCStarMatrix n F)) u v)
    have hM_B_sub : M_B.map (⊤ : OperatorSubsystem B).subtype =
        CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (evalLeftCStarMatrix n F)) := by
      ext u v; rfl
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, ← hM_B_sub,
      cstarMatrix_nonneg_iff_forall_cp_cstarMatrix]
    intro m ψ₀ hψ₀
    let ψ : F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ := ψ₀.comp F.subtypeToTop
    have hψ : ∀ (s : ℕ) (N : CStarMatrix (Fin s) (Fin s) F),
        0 ≤ N.map F.subtype → 0 ≤ N.map ψ := fun s N hN ↦ by
      have heq : N.map ψ = (N.map F.subtypeToTop).map ψ₀ := by ext a b c d; rfl
      rw [heq]; exact hψ₀ s (N.map F.subtypeToTop) hN
    let φ : (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) →ₗ[ℂ]
        CStarMatrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
      (CStarMatrix.reindexₐ ℂ ℂ e_n).toAlgEquiv.toLinearMap.comp
        (topEquiv (CStarMatrix n n ℂ)).symm.toLinearMap
    have hφ : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r)
          (⊤ : OperatorSubsystem (CStarMatrix n n ℂ))),
        0 ≤ M.map (⊤ : OperatorSubsystem _).subtype → 0 ≤ M.map φ := fun r M hM ↦ by
      have heq : M.map φ = CStarMatrix.mapₙₐ (CStarMatrix.reindexₐ ℂ ℂ e_n).toNonUnitalStarAlgHom
          (M.map (⊤ : OperatorSubsystem _).subtype) := by ext a b c d; rfl
      exact heq ▸ map_nonneg _ hM
    have hXφψ := hX (Fintype.card n) m φ ψ hφ hψ
    let reidx : (p × n) × Fin m ≃ p × (Fin (Fintype.card n) × Fin m) :=
      ⟨fun q ↦ (q.1.1, (e_n q.1.2, q.2)),
       fun w ↦ ((w.1, e_n.symm w.2.1), w.2.2),
       fun ⟨⟨_, _⟩, _⟩ ↦ by simp, fun ⟨_, ⟨_, _⟩⟩ ↦ by simp⟩
    have heq : CStarMatrix.blockNonUnitalStarAlgEquiv (M_B.map ψ₀) =
        (CStarMatrix.reindexₐ ℂ ℂ reidx).symm
          (CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (tensorCStarMatrixMap φ ψ))) := by
      ext ⟨⟨i, r⟩, a⟩ ⟨⟨j, s⟩, b⟩
      change ψ₀ (topEquiv B (evalLeftCStarMatrix n F (X i j) r s)) a b =
        tensorCStarMatrixMap φ ψ (X i j) (e_n r, a) (e_n s, b)
      induction X i j using TensorProduct.inductionOn with
      | tmul M f =>
        change ψ₀ (topEquiv B ((M : CStarMatrix n n ℂ) r s • (f : B))) a b =
          φ M (e_n r) (e_n s) * ψ f a b
        have h1 : topEquiv B ((M : CStarMatrix n n ℂ) r s • (f : B)) =
            (M : CStarMatrix n n ℂ) r s • F.subtypeToTop f := rfl
        have h2 : φ M (e_n r) (e_n s) = (M : CStarMatrix n n ℂ) r s := by
          change (M : CStarMatrix n n ℂ) (e_n.symm (e_n r)) (e_n.symm (e_n s)) = _
          simp
        rw [h1, map_smul, CStarMatrix.smul_apply, smul_eq_mul, h2]; rfl
      | add x y hx hy =>
        simp only [map_add, CStarMatrix.add_apply, hx, hy]
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, heq]
    exact map_nonneg _ ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hXφψ)
  · let φ_fin : CStarMatrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ →ₗ[ℂ]
        CStarMatrix (Fin k) (Fin k) ℂ :=
      φ.comp ((topEquiv (CStarMatrix n n ℂ)).toLinearMap.comp
        (CStarMatrix.reindexₐ ℂ ℂ e_n).symm.toAlgEquiv.toLinearMap)
    have hφ_fin : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r)
          (CStarMatrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ)),
        0 ≤ M → 0 ≤ M.map φ_fin := fun r M hM ↦ by
      let M' : CStarMatrix (Fin r) (Fin r) (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) :=
        CStarMatrix.ofMatrix <| Matrix.of fun a b ↦
          topEquiv (CStarMatrix n n ℂ) ((CStarMatrix.reindexₐ ℂ ℂ e_n).symm (M a b))
      have hM' : M'.map (⊤ : OperatorSubsystem _).subtype =
          CStarMatrix.mapₙₐ (CStarMatrix.reindexₐ ℂ ℂ e_n).symm.toNonUnitalStarAlgHom M := by
        ext a b c d; rfl
      have hM'_pos := hφ r M' (hM'.symm ▸ map_nonneg _ hM)
      have heq : M.map φ_fin = M'.map φ := by ext a b c d; rfl
      exact heq ▸ hM'_pos
    obtain ⟨K, hK⟩ := (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus φ_fin).mp hφ_fin
    obtain ⟨Ψ, hΨ_ext⟩ := exists_completelyPositive_extension_cstarMatrix F ψ hψ
    let reidx_pn : p × n ≃ p × Fin (Fintype.card n) := Equiv.prodCongr (Equiv.refl p) e_n
    let M : CStarMatrix (p × Fin (Fintype.card n)) (p × Fin (Fintype.card n)) B :=
      CStarMatrix.reindexₐ ℂ B reidx_pn
        (CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (evalLeftCStarMatrix n F)))
    have hM_nn : 0 ≤ M :=
      map_nonneg _ ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hX)
    have hkraus := cstarMatrix_block_kraus_nonneg Ψ K M hM_nn
    have hgen (z : (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) ⊗[ℂ] F)
        (u v : Fin k) (a b : Fin m) :
        tensorCStarMatrixMap φ ψ z (u, a) (v, b) =
          ∑ t : Fin (Fintype.card n) × Fin k,
            ∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
              star (K t r u) *
                Ψ (evalLeftCStarMatrix n F z (e_n.symm r) (e_n.symm s)) a b * K t s v := by
      induction z using TensorProduct.inductionOn with
      | tmul N f =>
        change φ N u v * ψ f a b = _
        have hφN : φ N = φ_fin (CStarMatrix.reindexₐ ℂ ℂ e_n (N : CStarMatrix n n ℂ)) := by
          change φ N = φ (topEquiv _ ((CStarMatrix.reindexₐ ℂ ℂ e_n).symm
            (CStarMatrix.reindexₐ ℂ ℂ e_n (N : CStarMatrix n n ℂ))))
          rw [StarAlgEquiv.symm_apply_apply]; rfl
        have hφ_entry : φ N u v =
            ∑ t : Fin (Fintype.card n) × Fin k,
              ∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
                star (K t r u) * (N : CStarMatrix n n ℂ) (e_n.symm r) (e_n.symm s) * K t s v := by
          rw [hφN, hK, CStarMatrix.sum_apply]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [CStarMatrix.mul_apply]
          change ∑ s : Fin (Fintype.card n),
              (∑ r : Fin (Fintype.card n),
                star (K t r u) * (CStarMatrix.reindexₐ ℂ ℂ e_n (N : CStarMatrix n n ℂ)) r s) *
              K t s v = _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ rfl
        rw [hφ_entry, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [evalLeftCStarMatrix_tmul, map_smul, CStarMatrix.smul_apply, smul_eq_mul, hΨ_ext f]
        ring
      | add x y hx hy =>
        simp only [map_add, CStarMatrix.add_apply, hx, hy, mul_add, add_mul, Finset.sum_add_distrib]
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
    have heq : CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (tensorCStarMatrixMap φ ψ)) =
        CStarMatrix.ofMatrix (Matrix.of fun (u v : p × (Fin k × Fin m)) ↦
          ∑ t : Fin (Fintype.card n) × Fin k,
            ∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
              star (K t r u.2.1) * (Ψ (M (u.1, r) (v.1, s)) u.2.2 v.2.2) * K t s v.2.1) := by
      ext ⟨i, ⟨u, a⟩⟩ ⟨j, ⟨v, b⟩⟩
      change tensorCStarMatrixMap φ ψ (X i j) (u, a) (v, b) = _
      rw [hgen (X i j) u v a b]; rfl
    exact heq ▸ hkraus

/-- **Symmetric minimal tensor identification with `M_n(A)`**: `X` belongs to
`M_p(E ⊗_min M_n(ℂ))_+` iff `X.map (evalRightCStarMatrix E n)` is positive in `M_p(M_n(A))`. -/
theorem minTensorMatrixNonneg_right_cstarMatrix_iff (E : OperatorSubsystem A) (n : Type*)
    [Fintype n] [DecidableEq n] {p : Type*} [Fintype p]
    (X : CStarMatrix p p (E ⊗[ℂ] (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)))) :
    MinTensorMatrixNonneg E (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) X ↔
      0 ≤ X.map (evalRightCStarMatrix E n) := by
  rw [minTensorMatrixNonneg_comm_iff, minTensorMatrixNonneg_left_cstarMatrix_iff]
  have heq : (X.map (TensorProduct.comm ℂ E _).toLinearMap).map (evalLeftCStarMatrix n E) =
      X.map (evalRightCStarMatrix E n) := by ext i j r s; rfl
  rw [heq]

private lemma cstarMatrix_sum_fin_one_prod {m : ℕ} {p : Type*} [Fintype p]
    (M : CStarMatrix p p (CStarMatrix (Fin 1 × Fin m) (Fin 1 × Fin m) ℂ))
    (N : CStarMatrix p p (CStarMatrix (Fin m) (Fin m) ℂ))
    (hMN : ∀ i j a b, M i j (0, a) (0, b) = N i j a b) :
    0 ≤ M ↔ 0 ≤ N := by
  let e : p × (Fin 1 × Fin m) ≃ p × Fin m :=
    ⟨fun u ↦ (u.1, u.2.2), fun v ↦ (v.1, (0, v.2)),
     fun ⟨_, ⟨a, _⟩⟩ ↦ by fin_cases a; rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have heq : CStarMatrix.blockNonUnitalStarAlgEquiv N =
      CStarMatrix.reindexₐ ℂ ℂ e (CStarMatrix.blockNonUnitalStarAlgEquiv M) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change N i j a b = M i j (0, a) (0, b)
    exact (hMN i j a b).symm
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M,
    ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff N, heq]
  exact ⟨fun h ↦ map_nonneg _ h, fun h ↦ by
    have h0 : CStarMatrix.blockNonUnitalStarAlgEquiv M =
        (CStarMatrix.reindexₐ ℂ ℂ e).symm
          (CStarMatrix.reindexₐ ℂ ℂ e (CStarMatrix.blockNonUnitalStarAlgEquiv M)) := by
      rw [StarAlgEquiv.symm_apply_apply]
    exact h0 ▸ map_nonneg _ h⟩

/-- **Minimal tensor identification with `C(Y, F)`**: for compact `Y` and
`E : OperatorSubsystem C(Y, ℂ)`, a matrix `X` belongs to `M_p(E ⊗_min F)_+` iff pointwise
evaluation `X.map (evalLeftContinuousMap E F y)` lies in `M_p(F)_+` for every `y : Y`. -/
theorem minTensorMatrixNonneg_left_continuousMap_iff {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {E : OperatorSubsystem C(Y, ℂ)} {F : OperatorSubsystem B}
    {p : Type*} [Fintype p] (X : CStarMatrix p p (E ⊗[ℂ] F)) :
    MinTensorMatrixNonneg E F X ↔
      ∀ y : Y, 0 ≤ (X.map (evalLeftContinuousMap E F y)).map F.subtype := by
  classical
  refine ⟨fun hX y ↦ ?_, fun hy k m φ ψ hφ hψ ↦ ?_⟩
  · rw [cstarMatrix_nonneg_iff_forall_cp_cstarMatrix]
    intro m ψ hψ
    let φ : E →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
      { toFun := fun g ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ (g : C(Y, ℂ)) y)
        map_add' := fun g₁ g₂ ↦ by ext i j; simp
        map_smul' := fun c g ↦ by ext i j; simp }
    let eval1 : C(Y, ℂ) →⋆ₙₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
      { toFun := fun g ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ g y)
        map_zero' := by ext i j; simp
        map_add' := fun g₁ g₂ ↦ by ext i j; simp
        map_smul' := fun c g ↦ by ext i j; simp
        map_mul' := fun g₁ g₂ ↦ by
          ext i j; fin_cases i; fin_cases j
          change g₁ y * g₂ y = ∑ r : Fin 1, g₁ y * g₂ y; rw [Fin.sum_univ_one]
        map_star' := fun g ↦ by ext i j; fin_cases i; fin_cases j; rfl }
    have hφ : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) E),
        0 ≤ M.map E.subtype → 0 ≤ M.map φ := fun r M hM ↦ by
      have heq : M.map φ = CStarMatrix.mapₙₐ eval1 (M.map E.subtype) := by ext a b c d; rfl
      exact heq ▸ map_nonneg _ hM
    have hXφψ := hX 1 m φ ψ hφ hψ
    refine (cstarMatrix_sum_fin_one_prod (X.map (tensorCStarMatrixMap φ ψ))
      ((X.map (evalLeftContinuousMap E F y)).map ψ) fun i j a b ↦ ?_).mp hXφψ
    change tensorCStarMatrixMap φ ψ (X i j) (0, a) (0, b) =
      ψ (evalLeftContinuousMap E F y (X i j)) a b
    induction X i j using TensorProduct.inductionOn with
    | tmul g f =>
      change ((g : C(Y, ℂ)) y) * ψ f a b = ψ (((g : C(Y, ℂ)) y) • f) a b
      rw [map_smul, CStarMatrix.smul_apply, smul_eq_mul]
    | add u v hu hv =>
      simp only [map_add, CStarMatrix.add_apply, hu, hv]
  · obtain ⟨Φ, hΦ_ext⟩ := exists_completelyPositive_extension_cstarMatrix E φ hφ
    let liftC : E ⊗[ℂ] F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) C(Y, ℂ) :=
      TensorProduct.lift
        { toFun := fun g : E ↦
            { toFun := fun f : F ↦
                CStarMatrix.ofMatrix <| Matrix.of fun a b ↦ ψ f a b • (g : C(Y, ℂ))
              map_add' := fun f₁ f₂ ↦ by ext a b y; simp [add_smul]
              map_smul' := fun c f ↦ by
                ext a b y
                change ψ (c • f) a b * (g : C(Y, ℂ)) y = c * (ψ f a b * (g : C(Y, ℂ)) y)
                rw [map_smul, CStarMatrix.smul_apply, smul_eq_mul]; ring }
          map_add' := fun g₁ g₂ ↦ by ext f a b y; simp [smul_add]
          map_smul' := fun c g ↦ by
            ext f a b y
            change ψ f a b * (c * (g : C(Y, ℂ)) y) = c * (ψ f a b * (g : C(Y, ℂ)) y)
            ring }
    let G : CStarMatrix (p × Fin m) (p × Fin m) C(Y, ℂ) :=
      CStarMatrix.blockNonUnitalStarAlgEquiv (X.map liftC)
    have hG_nn : 0 ≤ G := by
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro v
      rw [ContinuousMap.le_def]
      intro y
      simp only [ContinuousMap.zero_apply]
      have heval_sum :
          (∑ u₁ : p × Fin m, ∑ u₂ : p × Fin m, star (v u₁) * G u₁ u₂ * v u₂) y =
            ∑ u₁ : p × Fin m, ∑ u₂ : p × Fin m,
              star (v u₁ y) * (G u₁ u₂ y) * (v u₂ y) := by
        simp [ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply]
      rw [heval_sum]
      have hEval (u₁ u₂ : p × Fin m) :
          G u₁ u₂ y =
            CStarMatrix.blockNonUnitalStarAlgEquiv
              ((X.map (evalLeftContinuousMap E F y)).map ψ) u₁ u₂ := by
        rcases u₁ with ⟨i, a⟩
        rcases u₂ with ⟨j, b⟩
        change liftC (X i j) a b y = ψ (evalLeftContinuousMap E F y (X i j)) a b
        induction X i j using TensorProduct.inductionOn with
        | tmul g f =>
          change ψ f a b * (g : C(Y, ℂ)) y = ψ (((g : C(Y, ℂ)) y) • f) a b
          rw [map_smul, CStarMatrix.smul_apply, smul_eq_mul, mul_comm]
        | add x₁ x₂ hx₁ hx₂ =>
          simp only [map_add, CStarMatrix.add_apply, ContinuousMap.add_apply, hx₁, hx₂]
      simp_rw [hEval]
      have hy_cp := (cstarMatrix_nonneg_iff_forall_cp_cstarMatrix F
        (X.map (evalLeftContinuousMap E F y))).mp (hy y) m ψ hψ
      exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
        ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hy_cp) (fun u ↦ v u y)
    let e_pm : p × Fin m ≃ Fin (Fintype.card (p × Fin m)) := Fintype.equivFin (p × Fin m)
    let G' : CStarMatrix (Fin (Fintype.card (p × Fin m)))
        (Fin (Fintype.card (p × Fin m))) C(Y, ℂ) :=
      CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm G) e_pm.symm e_pm.symm)
    have hG' : G' = CStarMatrix.reindexₐ ℂ C(Y, ℂ) e_pm G := by ext u v; rfl
    have hG'Φ : 0 ≤ G'.map Φ := Φ.map_cstarMatrix_nonneg G' (hG'.symm ▸ map_nonneg _ hG_nn)
    have hGΦ : 0 ≤ G.map Φ := by
      have hback : G.map Φ =
          (CStarMatrix.reindexₐ ℂ (CStarMatrix (Fin k) (Fin k) ℂ) e_pm).symm (G'.map Φ) := by
        ext u v r s
        rw [← CStarMatrix.reindexₐ_symm, CStarMatrix.reindexₐ_apply]
        change Φ (G u v) r s = Φ (G (e_pm.symm (e_pm u)) (e_pm.symm (e_pm v))) r s
        simp
      exact hback ▸ map_nonneg _ hG'Φ
    let reidx_res : p × (Fin k × Fin m) ≃ (p × Fin m) × Fin k :=
      ⟨fun w ↦ ((w.1, w.2.2), w.2.1), fun q ↦ (q.1.1, (q.2, q.1.2)),
       fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    have heq : CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (tensorCStarMatrixMap φ ψ)) =
        (CStarMatrix.reindexₐ ℂ ℂ reidx_res).symm
          (CStarMatrix.blockNonUnitalStarAlgEquiv (G.map Φ)) := by
      ext ⟨i, ⟨r, a⟩⟩ ⟨j, ⟨s, b⟩⟩
      change tensorCStarMatrixMap φ ψ (X i j) (r, a) (s, b) = Φ (liftC (X i j) a b) r s
      induction X i j using TensorProduct.inductionOn with
      | tmul g f =>
        change φ g r s * ψ f a b = Φ (ψ f a b • (g : C(Y, ℂ))) r s
        rw [map_smul, CStarMatrix.smul_apply, smul_eq_mul, hΦ_ext g, mul_comm]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, CStarMatrix.add_apply, hx₁, hx₂]
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, heq]
    exact map_nonneg _ ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hGΦ)

end MatrixAndContinuousPositivity

/-! ### 2. Dual Characterization of Minimal Tensor Positivity -/

section DualTensor

variable {A : Type u} [CStarAlgebra A]
variable {B : Type v} [CStarAlgebra B]

/-- Canonical pairing map `E ⊗[ℂ] F →ₗ[ℂ] ((E →ₗ[ℂ] ℂ) →ₗ[ℂ] F)` sending `e ⊗ₜ f` to
`φ ↦ φ e • f`. -/
@[expose] def tensorDualEval (E : OperatorSubsystem A) (F : OperatorSubsystem B) :
    E ⊗[ℂ] F →ₗ[ℂ] ((E →ₗ[ℂ] ℂ) →ₗ[ℂ] F) :=
  TensorProduct.lift
    { toFun := fun e : E ↦
        { toFun := fun f : F ↦
            { toFun := fun φ ↦ φ e • f
              map_add' := fun φ₁ φ₂ ↦ by simp [add_smul]
              map_smul' := fun c φ ↦ by simp [smul_smul] }
          map_add' := fun f₁ f₂ ↦ by ext φ; simp [smul_add]
          map_smul' := fun c f ↦ by ext φ; simp [smul_smul, mul_comm] }
      map_add' := fun e₁ e₂ ↦ by ext f φ; simp [add_smul]
      map_smul' := fun c e ↦ by ext f φ; simp [smul_smul] }

theorem tensorDualEval_def (E : OperatorSubsystem A) (F : OperatorSubsystem B) :
    tensorDualEval E F =
      TensorProduct.lift
        { toFun := fun e : E ↦
            { toFun := fun f : F ↦
                { toFun := fun φ ↦ φ e • f
                  map_add' := fun φ₁ φ₂ ↦ by simp [add_smul]
                  map_smul' := fun c φ ↦ by simp [smul_smul] }
              map_add' := fun f₁ f₂ ↦ by ext φ; simp [smul_add]
              map_smul' := fun c f ↦ by ext φ; simp [smul_smul, mul_comm] }
          map_add' := fun e₁ e₂ ↦ by ext f φ; simp [add_smul]
          map_smul' := fun c e ↦ by ext f φ; simp [smul_smul] } := rfl

@[simp, grind =] theorem tensorDualEval_tmul (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    (e : E) (f : F) (φ : E →ₗ[ℂ] ℂ) :
    tensorDualEval E F (e ⊗ₜ[ℂ] f) φ = φ e • f := rfl

/-- Given a linear identification `pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)`, map each tensor
`t : E' ⊗[ℂ] F` to the linear map `E →ₗ[ℂ] F` defined on elementary tensors by
`(e' ⊗ₜ f) ↦ (x ↦ pair e' x • f)`. -/
@[expose] def tensorPairMap {C : Type w} [CStarAlgebra C] (E : OperatorSubsystem A)
    (E' : OperatorSubsystem B) (F : OperatorSubsystem C)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) : E' ⊗[ℂ] F →ₗ[ℂ] (E →ₗ[ℂ] F) :=
  TensorProduct.lift
    { toFun := fun e' : E' ↦
        { toFun := fun f : F ↦
            { toFun := fun x ↦ pair e' x • f
              map_add' := fun x₁ x₂ ↦ by simp [add_smul]
              map_smul' := fun c x ↦ by simp [smul_smul] }
          map_add' := fun f₁ f₂ ↦ by ext x; simp [smul_add]
          map_smul' := fun c f ↦ by ext x; simp [smul_smul, mul_comm] }
      map_add' := fun e₁ e₂ ↦ by ext f x; simp [add_smul]
      map_smul' := fun c e' ↦ by ext f x; simp [smul_smul] }

theorem tensorPairMap_def {C : Type w} [CStarAlgebra C] (E : OperatorSubsystem A)
    (E' : OperatorSubsystem B) (F : OperatorSubsystem C)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) :
    tensorPairMap E E' F pair =
      TensorProduct.lift
        { toFun := fun e' : E' ↦
            { toFun := fun f : F ↦
                { toFun := fun x ↦ pair e' x • f
                  map_add' := fun x₁ x₂ ↦ by simp [add_smul]
                  map_smul' := fun c x ↦ by simp [smul_smul] }
              map_add' := fun f₁ f₂ ↦ by ext x; simp [smul_add]
              map_smul' := fun c f ↦ by ext x; simp [smul_smul, mul_comm] }
          map_add' := fun e₁ e₂ ↦ by ext f x; simp [add_smul]
          map_smul' := fun c e' ↦ by ext f x; simp [smul_smul] } := rfl

@[simp, grind =] theorem tensorPairMap_tmul {C : Type w} [CStarAlgebra C]
    (E : OperatorSubsystem A) (E' : OperatorSubsystem B) (F : OperatorSubsystem C)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) (e' : E') (f : F) (x : E) :
    tensorPairMap E E' F pair (e' ⊗ₜ[ℂ] f) x = pair e' x • f := rfl

/-- Matrix-level dual pairing map sending `X : CStarMatrix p p (E' ⊗[ℂ] F)` to
`E →ₗ[ℂ] F.matrixSubsystem p`. -/
@[expose] def tensorPairMatrixMap {C : Type w} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (E : OperatorSubsystem A) (E' : OperatorSubsystem B) (F : OperatorSubsystem C)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) {p : Type*} [Fintype p] [DecidableEq p]
    (X : CStarMatrix p p (E' ⊗[ℂ] F)) : E →ₗ[ℂ] F.matrixSubsystem p where
  toFun x :=
    ⟨CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ (tensorPairMap E E' F pair (X i j) x : C),
     fun i j ↦ (tensorPairMap E E' F pair (X i j) x).2⟩
  map_add' x y := by
    apply Subtype.ext; ext i j
    change (tensorPairMap E E' F pair (X i j) (x + y) : C) = _
    simp
  map_smul' c x := by
    apply Subtype.ext; ext i j
    change (tensorPairMap E E' F pair (X i j) (c • x) : C) =
      c • (tensorPairMap E E' F pair (X i j) x : C)
    simp [map_smul]

theorem tensorPairMatrixMap_def {C : Type w} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (E : OperatorSubsystem A) (E' : OperatorSubsystem B) (F : OperatorSubsystem C)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) {p : Type*} [Fintype p] [DecidableEq p]
    (X : CStarMatrix p p (E' ⊗[ℂ] F)) :
    tensorPairMatrixMap E E' F pair X =
      { toFun := fun x ↦
          ⟨CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ (tensorPairMap E E' F pair (X i j) x : C),
           fun i j ↦ (tensorPairMap E E' F pair (X i j) x).2⟩
        map_add' := fun x y ↦ by
          apply Subtype.ext; ext i j
          change (tensorPairMap E E' F pair (X i j) (x + y) : C) = _
          simp
        map_smul' := fun c x ↦ by
          apply Subtype.ext; ext i j
          change (tensorPairMap E E' F pair (X i j) (c • x) : C) =
            c • (tensorPairMap E E' F pair (X i j) x : C)
          simp [map_smul] } := rfl

@[simp, grind =] theorem tensorPairMatrixMap_apply {C : Type w} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (E : OperatorSubsystem A) (E' : OperatorSubsystem B)
    (F : OperatorSubsystem C) (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) {p : Type*} [Fintype p]
    [DecidableEq p] (X : CStarMatrix p p (E' ⊗[ℂ] F)) (x : E) (i j : p) :
    (tensorPairMatrixMap E E' F pair X x : CStarMatrix p p C) i j =
      (tensorPairMap E E' F pair (X i j) x : C) := rfl

end DualTensor

section DualTensorPositivity

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable {C : Type w} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- **Dual characterization of `M_p(E ⊗_min F)_+`**: `X` lies in `M_p(E ⊗_min F)_+` iff every
dual-positive matrix `Φ : CStarMatrix (Fin k) (Fin k) (E →ₗ[ℂ] ℂ)` pairs with `X` to a positive
matrix in `M_{p × k}(B)`. -/
theorem minTensorMatrixNonneg_iff_forall_dualMatrixNonneg {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {p : Type*} [Fintype p] (X : CStarMatrix p p (E ⊗[ℂ] F)) :
    MinTensorMatrixNonneg E F X ↔
      ∀ (k : ℕ) (Φ : CStarMatrix (Fin k) (Fin k) (E →ₗ[ℂ] ℂ)),
        DualMatrixNonneg E Φ →
        0 ≤ (CStarMatrix.ofMatrix <| Matrix.of fun (u v : p × Fin k) ↦
          (tensorDualEval E F (X u.1 v.1) (Φ u.2 v.2) : B)) := by
  classical
  refine ⟨fun hX k Φ hΦ ↦ ?_, fun h k m φ ψ hφ hψ ↦ ?_⟩
  · let P : CStarMatrix (p × Fin k) (p × Fin k) F :=
      CStarMatrix.ofMatrix <| Matrix.of fun (u v : p × Fin k) ↦
        tensorDualEval E F (X u.1 v.1) (Φ u.2 v.2)
    have hP_sub : P.map F.subtype =
        CStarMatrix.ofMatrix (Matrix.of fun (u v : p × Fin k) ↦
          (tensorDualEval E F (X u.1 v.1) (Φ u.2 v.2) : B)) := by
      ext u v; rfl
    rw [← hP_sub, cstarMatrix_nonneg_iff_forall_cp_cstarMatrix]
    intro m ψ hψ
    have hXφψ := hX k m (dualEvalMap Φ) ψ hΦ hψ
    let reidx : (p × Fin k) × Fin m ≃ p × (Fin k × Fin m) :=
      ⟨fun w ↦ (w.1.1, (w.1.2, w.2)), fun q ↦ ((q.1, q.2.1), q.2.2),
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    let Xφψ := X.map (tensorCStarMatrixMap (dualEvalMap Φ) ψ)
    have heq : CStarMatrix.blockNonUnitalStarAlgEquiv (P.map ψ) =
        (CStarMatrix.reindexₐ ℂ ℂ reidx).symm (CStarMatrix.blockNonUnitalStarAlgEquiv Xφψ) := by
      ext ⟨⟨i, r⟩, a⟩ ⟨⟨j, s⟩, b⟩
      change ψ (tensorDualEval E F (X i j) (Φ r s)) a b =
        tensorCStarMatrixMap (dualEvalMap Φ) ψ (X i j) (r, a) (s, b)
      induction X i j using TensorProduct.inductionOn with
      | tmul e f =>
        simp only [tensorDualEval_tmul, map_smul, CStarMatrix.smul_apply, smul_eq_mul,
          tensorCStarMatrixMap_tmul, dualEvalMap_apply]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, LinearMap.add_apply, CStarMatrix.add_apply] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, heq]
    exact map_nonneg _ ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hXφψ)
  · let Φ : CStarMatrix (Fin k) (Fin k) (E →ₗ[ℂ] ℂ) := (dualEvalEquiv E (Fin k)).symm φ
    have hΦ_dual : DualMatrixNonneg E Φ := by
      rw [dualMatrixNonneg_iff]
      intro r M hM
      have heq : dualEvalMap Φ = φ := (dualEvalEquiv E (Fin k)).apply_symm_apply φ
      exact heq ▸ hφ r M hM
    let P : CStarMatrix (p × Fin k) (p × Fin k) F :=
      CStarMatrix.ofMatrix <| Matrix.of fun (u v : p × Fin k) ↦
        tensorDualEval E F (X u.1 v.1) (Φ u.2 v.2)
    have hPψ : 0 ≤ P.map ψ :=
      (cstarMatrix_nonneg_iff_forall_cp_cstarMatrix F P).mp (h k Φ hΦ_dual) m ψ hψ
    let reidx : p × (Fin k × Fin m) ≃ (p × Fin k) × Fin m :=
      ⟨fun q ↦ ((q.1, q.2.1), q.2.2), fun w ↦ (w.1.1, (w.1.2, w.2)),
       fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    have heq : CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (tensorCStarMatrixMap φ ψ)) =
        (CStarMatrix.reindexₐ ℂ ℂ reidx).symm
          (CStarMatrix.blockNonUnitalStarAlgEquiv (P.map ψ)) := by
      ext ⟨i, ⟨r, a⟩⟩ ⟨j, ⟨s, b⟩⟩
      change tensorCStarMatrixMap φ ψ (X i j) (r, a) (s, b) =
        ψ (tensorDualEval E F (X i j) (Φ r s)) a b
      induction X i j using TensorProduct.inductionOn with
      | tmul e f =>
        change φ e r s * ψ f a b = ψ (Φ r s e • f) a b
        have hΦrs : Φ r s e = φ e r s := rfl
        rw [map_smul, CStarMatrix.smul_apply, smul_eq_mul, hΦrs]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, LinearMap.add_apply, CStarMatrix.add_apply] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, heq]
    exact map_nonneg _ ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hPψ)

/-- **Scalar dual characterization of `(E ⊗_min F)_+`**: `t ∈ (E ⊗_min F)_+` iff
`tensorDualEval E F t` maps every dual-positive matrix `Φ ∈ M_k(E^d)_+` into `M_k(F)_+`
(Kavruk–Paulsen–Todorov–Tomforde Lemma 8.5). -/
theorem minTensorMatrixNonneg_one_iff_forall_dualMatrixNonneg {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} (t : E ⊗[ℂ] F) :
    MinTensorMatrixNonneg E F (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ t)) ↔
      ∀ (k : ℕ) (Φ : CStarMatrix (Fin k) (Fin k) (E →ₗ[ℂ] ℂ)),
        DualMatrixNonneg E Φ → 0 ≤ (Φ.map (tensorDualEval E F t)).map F.subtype := by
  rw [minTensorMatrixNonneg_iff_forall_dualMatrixNonneg]
  refine ⟨fun h k Φ hΦ ↦ ?_, fun h k Φ hΦ ↦ ?_⟩
  · let e : Fin k ≃ Fin 1 × Fin k :=
      ⟨fun r ↦ (0, r), fun q ↦ q.2, fun _ ↦ rfl, fun ⟨i, _⟩ ↦ by fin_cases i; rfl⟩
    have heq : (Φ.map (tensorDualEval E F t)).map F.subtype =
        (CStarMatrix.reindexₐ ℂ B e).symm
          (CStarMatrix.ofMatrix <| Matrix.of fun (u v : Fin 1 × Fin k) ↦
            (tensorDualEval E F t (Φ u.2 v.2) : B)) := by ext r s; rfl
    exact heq ▸ map_nonneg (CStarMatrix.reindexₐ ℂ B e).symm.toNonUnitalStarAlgHom (h k Φ hΦ)
  · let e : Fin 1 × Fin k ≃ Fin k :=
      ⟨fun q ↦ q.2, fun r ↦ (0, r), fun ⟨i, _⟩ ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
    have heq : (CStarMatrix.ofMatrix <| Matrix.of fun (u v : Fin 1 × Fin k) ↦
          (tensorDualEval E F t (Φ u.2 v.2) : B)) =
        (CStarMatrix.reindexₐ ℂ B e).symm ((Φ.map (tensorDualEval E F t)).map F.subtype) := by
      ext ⟨i, r⟩ ⟨j, s⟩; fin_cases i; fin_cases j; rfl
    exact heq ▸ map_nonneg (CStarMatrix.reindexₐ ℂ B e).symm.toNonUnitalStarAlgHom (h k Φ hΦ)

/-- **Double-duality tensor-CP equivalence** (`(E' ⊗_min F)_+ ↔ CP(E, F)`): given a
finite-dimensional subsystem `E` and a complete order isomorphism `pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)`,
`t ∈ (E' ⊗_min F)_+` iff `tensorPairMap E E' F pair t : E →ₗ[ℂ] F` is completely positive. -/
theorem minTensorMatrixNonneg_dualPair_iff_isCompletelyPositive (E : OperatorSubsystem A)
    [FiniteDimensional ℂ E] (E' : OperatorSubsystem B) (F : OperatorSubsystem C)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ))
    (hpair : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E'),
      0 ≤ M.map E'.subtype ↔ DualMatrixNonneg E (M.map pair))
    (t : E' ⊗[ℂ] F) :
    MinTensorMatrixNonneg E' F (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ t)) ↔
      IsCompletelyPositive (tensorPairMap E E' F pair t) := by
  rw [minTensorMatrixNonneg_one_iff_forall_dualMatrixNonneg]
  let dp := dualPairEquiv E E' pair
  have hdp_apply (x : E) (e' : E') : dp x e' = pair e' x := rfl
  have hpair_eval (x : E) :
      tensorDualEval E' F t (dp x) = tensorPairMap E E' F pair t x := by
    induction t using TensorProduct.inductionOn with
    | tmul e' f => simp [hdp_apply]
    | add u v hu hv => simp [map_add, hu, hv]
  refine ⟨fun h k M hM ↦ ?_, fun h k Φ hΦ ↦ ?_⟩
  · have hpos := h k (M.map (dualPair E E' pair))
      ((dualMatrixNonneg_dualPair_iff pair hpair M).mp hM)
    have heq : (M.map (tensorPairMap E E' F pair t)).map F.subtype =
        ((M.map (dualPair E E' pair)).map (tensorDualEval E' F t)).map F.subtype := by
      ext i j
      change (tensorPairMap E E' F pair t (M i j) : C) = (tensorDualEval E' F t (dp (M i j)) : C)
      rw [hpair_eval]
    exact heq ▸ hpos
  · let M : CStarMatrix (Fin k) (Fin k) E := Φ.map dp.symm
    have hM_dp : M.map (dualPair E E' pair) = Φ := by
      ext i j e'; change dp (dp.symm (Φ i j)) e' = Φ i j e'; rw [dp.apply_symm_apply]
    have hpos := h k M ((dualMatrixNonneg_dualPair_iff pair hpair M).mpr (hM_dp.symm ▸ hΦ))
    have heq : (Φ.map (tensorDualEval E' F t)).map F.subtype =
        (M.map (tensorPairMap E E' F pair t)).map F.subtype := by
      ext i j
      change (tensorDualEval E' F t (Φ i j) : C) = (tensorPairMap E E' F pair t (M i j) : C)
      rw [← hpair_eval (M i j), show dp (M i j) = Φ i j from dp.apply_symm_apply _]
    exact heq ▸ hpos

/-- **Matrix-level double-duality tensor-CP equivalence**: `X ∈ M_p(E' ⊗_min F)_+` iff
`tensorPairMatrixMap E E' F pair X : E →ₗ[ℂ] F.matrixSubsystem p` is completely positive. -/
theorem minTensorMatrixNonneg_dualPair_matrix_iff_isCompletelyPositive (E : OperatorSubsystem A)
    [FiniteDimensional ℂ E] (E' : OperatorSubsystem B) (F : OperatorSubsystem C)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ))
    (hpair : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E'),
      0 ≤ M.map E'.subtype ↔ DualMatrixNonneg E (M.map pair))
    {p : Type*} [Fintype p] [DecidableEq p] (X : CStarMatrix p p (E' ⊗[ℂ] F)) :
    MinTensorMatrixNonneg E' F X ↔
      IsCompletelyPositive (tensorPairMatrixMap E E' F pair X) := by
  classical
  rw [minTensorMatrixNonneg_iff_forall_dualMatrixNonneg]
  let dp := dualPairEquiv E E' pair
  have hdp_apply (x : E) (e' : E') : dp x e' = pair e' x := rfl
  have hpair_eval (i j : p) (x : E) :
      tensorDualEval E' F (X i j) (dp x) = tensorPairMap E E' F pair (X i j) x := by
    induction X i j using TensorProduct.inductionOn with
    | tmul e' f => simp [hdp_apply]
    | add u v hu hv => simp [map_add, hu, hv]
  refine ⟨fun h k M hM ↦ ?_, fun h k Φ hΦ ↦ ?_⟩
  · have hpos := h k (M.map (dualPair E E' pair))
      ((dualMatrixNonneg_dualPair_iff pair hpair M).mp hM)
    let reidx : Fin k × p ≃ p × Fin k := Equiv.prodComm (Fin k) p
    have heq : CStarMatrix.blockNonUnitalStarAlgEquiv
          ((M.map (tensorPairMatrixMap E E' F pair X)).map (F.matrixSubsystem p).subtype) =
        (CStarMatrix.reindexₐ ℂ C reidx).symm
          (CStarMatrix.ofMatrix <| Matrix.of fun (u v : p × Fin k) ↦
            (tensorDualEval E' F (X u.1 v.1) (dualPair E E' pair (M u.2 v.2)) : C)) := by
      ext ⟨r, i⟩ ⟨s, j⟩
      change (tensorPairMap E E' F pair (X i j) (M r s) : C) =
        (tensorDualEval E' F (X i j) (dp (M r s)) : C)
      rw [hpair_eval i j (M r s)]
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, heq]
    exact map_nonneg _ hpos
  · let M : CStarMatrix (Fin k) (Fin k) E := Φ.map dp.symm
    have hM_dp : M.map (dualPair E E' pair) = Φ := by
      ext r s e'; change dp (dp.symm (Φ r s)) e' = Φ r s e'; rw [dp.apply_symm_apply]
    have hpos := h k M ((dualMatrixNonneg_dualPair_iff pair hpair M).mpr (hM_dp.symm ▸ hΦ))
    let reidx : p × Fin k ≃ Fin k × p := Equiv.prodComm p (Fin k)
    let matOut := (M.map (tensorPairMatrixMap E E' F pair X)).map (F.matrixSubsystem p).subtype
    have heq : (CStarMatrix.ofMatrix <| Matrix.of fun (u v : p × Fin k) ↦
          (tensorDualEval E' F (X u.1 v.1) (Φ u.2 v.2) : C)) =
        (CStarMatrix.reindexₐ ℂ C reidx).symm
          (CStarMatrix.blockNonUnitalStarAlgEquiv matOut) := by
      ext ⟨i, r⟩ ⟨j, s⟩
      change (tensorDualEval E' F (X i j) (Φ r s) : C) =
        (tensorPairMap E E' F pair (X i j) (M r s) : C)
      rw [← hpair_eval i j (M r s), show dp (M r s) = Φ r s from dp.apply_symm_apply _]
    rw [heq]
    exact map_nonneg _ ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hpos)

end DualTensorPositivity

/-! ### 3. Maximal Tensor Positive Decompositions and Nuclearity of `M_n(ℂ)` -/

section MaxTensorAndNuclearity

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma sum_fin_prod_nonneg_of_left {n q : ℕ} {E : OperatorSubsystem A}
    (a : CStarMatrix (Fin n) (Fin n) E) (ha : 0 ≤ a.map E.subtype)
    (δ : Fin n × Fin q → ℂ) :
    0 ≤ (CStarMatrix.ofMatrix <| Matrix.of fun r₁ r₂ : Fin n × Fin q ↦
      ((star (δ r₁) * δ r₂) • (a r₁.1 r₂.1 : A))) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro x
  let y : Fin n → A := fun i ↦ ∑ j : Fin q, δ (i, j) • x (i, j)
  have hlhs :
      (∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q,
        star (x r₁) * ((star (δ r₁) * δ r₂) • (a r₁.1 r₂.1 : A)) * x r₂) =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, star (y i₁) * (a.map E.subtype i₁ i₂) * y i₂ := by
    have hL :
        (∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q,
          star (x r₁) * ((star (δ r₁) * δ r₂) • (a r₁.1 r₂.1 : A)) * x r₂) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin q, ∑ j₂ : Fin q,
          (star (δ (i₁, j₁)) * δ (i₂, j₂)) •
            (star (x (i₁, j₁)) * (a.map E.subtype i₁ i₂) * x (i₂, j₂)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      have h_in (j₁ : Fin q) :
          (∑ r₂ : Fin n × Fin q,
            star (x (i₁, j₁)) * ((star (δ (i₁, j₁)) * δ r₂) • (a i₁ r₂.1 : A)) * x r₂) =
          ∑ i₂ : Fin n, ∑ j₂ : Fin q,
            (star (δ (i₁, j₁)) * δ (i₂, j₂)) •
              (star (x (i₁, j₁)) * (a.map E.subtype i₁ i₂) * x (i₂, j₂)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc]; rfl
      simp_rw [h_in]; exact Finset.sum_comm
    have hR :
        (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (y i₁) * (a.map E.subtype i₁ i₂) * y i₂) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin q, ∑ j₂ : Fin q,
          (star (δ (i₁, j₁)) * δ (i₂, j₂)) •
            (star (x (i₁, j₁)) * (a.map E.subtype i₁ i₂) * x (i₂, j₂)) := by
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
      simp only [y, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [mul_comm (δ (i₂, j₂)) (star (δ (i₁, j₁)))]
    exact hL.trans hR.symm
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rw [hlhs]
  exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ha y

private lemma sum_fin_prod_nonneg_of_right {n q : ℕ} {F : OperatorSubsystem B}
    (b : CStarMatrix (Fin q) (Fin q) F) (hb : 0 ≤ b.map F.subtype) :
    0 ≤ (CStarMatrix.ofMatrix <| Matrix.of fun r₁ r₂ : Fin n × Fin q ↦ (b r₁.2 r₂.2 : B)) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro y
  let z : Fin q → B := fun j ↦ ∑ i : Fin n, y (i, j)
  have hlhs :
      (∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q, star (y r₁) * (b r₁.2 r₂.2 : B) * y r₂) =
      ∑ j₁ : Fin q, ∑ j₂ : Fin q, star (z j₁) * (b.map F.subtype j₁ j₂) * z j₂ := by
    have hL :
        (∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q, star (y r₁) * (b r₁.2 r₂.2 : B) * y r₂) =
        ∑ j₁ : Fin q, ∑ j₂ : Fin q, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          star (y (i₁, j₁)) * (b.map F.subtype j₁ j₂) * y (i₂, j₂) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      have h_in (i₁ : Fin n) :
          (∑ r₂ : Fin n × Fin q, star (y (i₁, j₁)) * (b j₁ r₂.2 : B) * y r₂) =
          ∑ j₂ : Fin q, ∑ i₂ : Fin n,
            star (y (i₁, j₁)) * (b.map F.subtype j₁ j₂) * y (i₂, j₂) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
      simp_rw [h_in]; exact Finset.sum_comm
    have hR :
        (∑ j₁ : Fin q, ∑ j₂ : Fin q, star (z j₁) * (b.map F.subtype j₁ j₂) * z j₂) =
        ∑ j₁ : Fin q, ∑ j₂ : Fin q, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          star (y (i₁, j₁)) * (b.map F.subtype j₁ j₂) * y (i₂, j₂) := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      simp only [z, star_sum, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    exact hL.trans hR.symm
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rw [hlhs]
  exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hb z

private lemma exists_sum_cstarMatrix_nonneg_of_eq_gen {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {t : E ⊗[ℂ] F} {n q : ℕ}
    {a : CStarMatrix (Fin n) (Fin n) E} {b : CStarMatrix (Fin q) (Fin q) F}
    {δ : Matrix (Fin n × Fin q) (Fin 1) ℂ}
    (ha : 0 ≤ a.map E.subtype) (hb : 0 ≤ b.map F.subtype)
    (ht : t = ∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q,
      (star (δ r₁ 0) * δ r₂ 0) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)) :
    ∃ (N : ℕ) (a' : CStarMatrix (Fin N) (Fin N) E) (b' : CStarMatrix (Fin N) (Fin N) F),
      0 ≤ a'.map E.subtype ∧ 0 ≤ b'.map F.subtype ∧
      t = ∑ i : Fin N, ∑ j : Fin N, a' i j ⊗ₜ[ℂ] b' i j := by
  let e : Fin n × Fin q ≃ Fin (Fintype.card (Fin n × Fin q)) := Fintype.equivFin _
  let a' : CStarMatrix (Fin (Fintype.card (Fin n × Fin q)))
      (Fin (Fintype.card (Fin n × Fin q))) E :=
    CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
      (star (δ (e.symm i) 0) * δ (e.symm j) 0) • a (e.symm i).1 (e.symm j).1
  let b' : CStarMatrix (Fin (Fintype.card (Fin n × Fin q)))
      (Fin (Fintype.card (Fin n × Fin q))) F :=
    CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ b (e.symm i).2 (e.symm j).2
  refine ⟨Fintype.card (Fin n × Fin q), a', b', ?_, ?_, ?_⟩
  · have ha'_eq : a'.map E.subtype =
        CStarMatrix.reindexₐ ℂ A e
          (CStarMatrix.ofMatrix <| Matrix.of fun r₁ r₂ : Fin n × Fin q ↦
            ((star (δ r₁ 0) * δ r₂ 0) • (a r₁.1 r₂.1 : A))) := by ext i j; rfl
    exact ha'_eq ▸ map_nonneg _ (sum_fin_prod_nonneg_of_left a ha (fun r ↦ δ r 0))
  · have hb'_eq : b'.map F.subtype =
        CStarMatrix.reindexₐ ℂ B e
          (CStarMatrix.ofMatrix <| Matrix.of fun r₁ r₂ : Fin n × Fin q ↦ (b r₁.2 r₂.2 : B)) := by
      ext i j; rfl
    exact hb'_eq ▸ map_nonneg _ (sum_fin_prod_nonneg_of_right b hb)
  · rw [ht, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (star (δ (e.symm i) 0) * δ (e.symm j) 0) •
        (a (e.symm i).1 (e.symm j).1 ⊗ₜ[ℂ] b (e.symm i).2 (e.symm j).2) =
      (((star (δ (e.symm i) 0) * δ (e.symm j) 0) • a (e.symm i).1 (e.symm j).1) ⊗ₜ[ℂ]
        b (e.symm i).2 (e.symm j).2)
    rw [TensorProduct.smul_tmul']

/-- If `t ∈ (E ⊗_max F)_+` and `ε > 0`, then `(ε : ℝ) • (1 ⊗ₜ 1) + t` decomposes as a finite sum
`∑ i j, a i j ⊗ₜ b i j` with positive matrices `a ∈ M_N(E)_+` and `b ∈ M_N(F)_+`. -/
theorem exists_sum_cstarMatrix_nonneg_of_maxTensorMatrixNonneg_add_pos {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {t : E ⊗[ℂ] F}
    (ht : MaxTensorMatrixNonneg E F (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : CStarMatrix (Fin N) (Fin N) E) (b : CStarMatrix (Fin N) (Fin N) F),
      0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
      ε • ((1 : E) ⊗ₜ[ℂ] (1 : F)) + t = ∑ i : Fin N, ∑ j : Fin N, a i j ⊗ₜ[ℂ] b i j := by
  obtain ⟨n, q, a, b, δ, ha, hb, hEq⟩ := ht ε hε
  have h00 := congrArg (fun M : CStarMatrix (Fin 1) (Fin 1) (E ⊗[ℂ] F) ↦ M 0 0) hEq
  exact exists_sum_cstarMatrix_nonneg_of_eq_gen ha hb h00

/-- **FKPT Lemma 2.7 (interior representation)**: if `t - d • (1 ⊗ₜ 1) ∈ (E ⊗_max F)_+` with
`0 < d`, then `t = ∑ i j, a i j ⊗ₜ b i j` for some positive matrices `a ∈ M_N(E)_+` and
`b ∈ M_N(F)_+`. -/
theorem exists_sum_cstarMatrix_nonneg_of_maxTensorMatrixNonneg_sub_pos {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {t : E ⊗[ℂ] F} {d : ℝ} (hd : 0 < d)
    (ht : MaxTensorMatrixNonneg E F
      (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ t - d • ((1 : E) ⊗ₜ[ℂ] (1 : F))))) :
    ∃ (N : ℕ) (a : CStarMatrix (Fin N) (Fin N) E) (b : CStarMatrix (Fin N) (Fin N) F),
      0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
      t = ∑ i : Fin N, ∑ j : Fin N, a i j ⊗ₜ[ℂ] b i j := by
  obtain ⟨N, a, b, ha, hb, hsum⟩ :=
    exists_sum_cstarMatrix_nonneg_of_maxTensorMatrixNonneg_add_pos ht hd
  rw [add_sub_cancel] at hsum
  exact ⟨N, a, b, ha, hb, hsum⟩

private lemma cstarMatrix_fromBlocks_nonneg {C' : Type*}
    [CStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C'] {m₁ m₂ : ℕ}
    {x₁ : CStarMatrix (Fin m₁) (Fin m₁) C'} {x₂ : CStarMatrix (Fin m₂) (Fin m₂) C'}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    0 ≤ (CStarMatrix.ofMatrix <| Matrix.reindex finSumFinEquiv finSumFinEquiv <|
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x₁) 0 0 (CStarMatrix.ofMatrix.symm x₂) :
      CStarMatrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) C') := by
  let Bmat : CStarMatrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) C' :=
    CStarMatrix.ofMatrix <| Matrix.fromBlocks
      (CStarMatrix.ofMatrix.symm x₁) 0 0 (CStarMatrix.ofMatrix.symm x₂)
  have hB : 0 ≤ Bmat := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro y
    have hsplit : ∑ u : Fin m₁ ⊕ Fin m₂, ∑ v : Fin m₁ ⊕ Fin m₂,
        star (y u) * Bmat u v * y v =
        (∑ i : Fin m₁, ∑ j : Fin m₁, star (y (Sum.inl i)) * x₁ i j * y (Sum.inl j)) +
          ∑ r : Fin m₂, ∑ s : Fin m₂, star (y (Sum.inr r)) * x₂ r s * y (Sum.inr s) := by
      simp [Bmat, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [hsplit]
    exact add_nonneg
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hx₁ (fun i ↦ y (Sum.inl i)))
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hx₂ (fun r ↦ y (Sum.inr r)))
  have hre : CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (CStarMatrix.ofMatrix.symm Bmat)) =
      CStarMatrix.reindexₐ ℂ C' finSumFinEquiv Bmat := by ext; rfl
  exact hre ▸ map_nonneg (CStarMatrix.reindexₐ ℂ C' finSumFinEquiv) hB

private lemma maxTensorGen_fromBlocks_add {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} {n₁ q₁ n₂ q₂ : ℕ}
    {a₁ : CStarMatrix (Fin n₁) (Fin n₁) E} {b₁ : CStarMatrix (Fin q₁) (Fin q₁) F}
    {δ₁ : Matrix (Fin n₁ × Fin q₁) p ℂ}
    {a₂ : CStarMatrix (Fin n₂) (Fin n₂) E} {b₂ : CStarMatrix (Fin q₂) (Fin q₂) F}
    {δ₂ : Matrix (Fin n₂ × Fin q₂) p ℂ}
    (ha₁ : 0 ≤ a₁.map E.subtype) (hb₁ : 0 ≤ b₁.map F.subtype)
    (ha₂ : 0 ≤ a₂.map E.subtype) (hb₂ : 0 ≤ b₂.map F.subtype) :
    ∃ (a : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) E)
      (b : CStarMatrix (Fin (q₁ + q₂)) (Fin (q₁ + q₂)) F)
      (δ : Matrix (Fin (n₁ + n₂) × Fin (q₁ + q₂)) p ℂ),
      0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
      (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
          (star (δ₁ r₁ i) * δ₁ r₂ j) • (a₁ r₁.1 r₂.1 ⊗ₜ[ℂ] b₁ r₁.2 r₂.2)) +
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        ∑ r₁ : Fin n₂ × Fin q₂, ∑ r₂ : Fin n₂ × Fin q₂,
          (star (δ₂ r₁ i) * δ₂ r₂ j) • (a₂ r₁.1 r₂.1 ⊗ₜ[ℂ] b₂ r₁.2 r₂.2)) =
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        ∑ r₁ : Fin (n₁ + n₂) × Fin (q₁ + q₂), ∑ r₂ : Fin (n₁ + n₂) × Fin (q₁ + q₂),
          (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2))) := by
  let e : Matrix (Fin (n₁ + n₂) × Fin (q₁ + q₂)) p ℂ := Matrix.of fun r i ↦
    match finSumFinEquiv.symm r.1, finSumFinEquiv.symm r.2 with
    | Sum.inl k₁, Sum.inl m₁ => δ₁ (k₁, m₁) i
    | Sum.inr k₂, Sum.inr m₂ => δ₂ (k₂, m₂) i
    | _, _ => 0
  let a : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) E :=
    CStarMatrix.ofMatrix <| Matrix.reindex finSumFinEquiv finSumFinEquiv <|
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a₁) 0 0 (CStarMatrix.ofMatrix.symm a₂)
  let b : CStarMatrix (Fin (q₁ + q₂)) (Fin (q₁ + q₂)) F :=
    CStarMatrix.ofMatrix <| Matrix.reindex finSumFinEquiv finSumFinEquiv <|
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm b₁) 0 0 (CStarMatrix.ofMatrix.symm b₂)
  have ha : 0 ≤ a.map E.subtype := by
    have hmap : a.map E.subtype = CStarMatrix.ofMatrix
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (a₁.map E.subtype)) 0 0
            (CStarMatrix.ofMatrix.symm (a₂.map E.subtype)))) := by
      ext r s; change (a r s : A) = _
      dsimp only [a, CStarMatrix.ofMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        CStarMatrix.ofMatrix_symm_apply]
      rcases finSumFinEquiv.symm r with r₁ | r₂ <;> rcases finSumFinEquiv.symm s with s₁ | s₂ <;>
        simp [E.subtype_apply]
    exact hmap ▸ cstarMatrix_fromBlocks_nonneg ha₁ ha₂
  have hb : 0 ≤ b.map F.subtype := by
    have hmap : b.map F.subtype = CStarMatrix.ofMatrix
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (b₁.map F.subtype)) 0 0
            (CStarMatrix.ofMatrix.symm (b₂.map F.subtype)))) := by
      ext r s; change (b r s : B) = _
      dsimp only [b, CStarMatrix.ofMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        CStarMatrix.ofMatrix_symm_apply]
      rcases finSumFinEquiv.symm r with r₁ | r₂ <;> rcases finSumFinEquiv.symm s with s₁ | s₂ <;>
        simp [F.subtype_apply]
    exact hmap ▸ cstarMatrix_fromBlocks_nonneg hb₁ hb₂
  refine ⟨a, b, e, ha, hb, ?_⟩
  ext i j
  change (∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
      (star (δ₁ r₁ i) * δ₁ r₂ j) • (a₁ r₁.1 r₂.1 ⊗ₜ[ℂ] b₁ r₁.2 r₂.2)) +
    (∑ r₁ : Fin n₂ × Fin q₂, ∑ r₂ : Fin n₂ × Fin q₂,
      (star (δ₂ r₁ i) * δ₂ r₂ j) • (a₂ r₁.1 r₂.1 ⊗ₜ[ℂ] b₂ r₁.2 r₂.2)) =
    ∑ r₁ : Fin (n₁ + n₂) × Fin (q₁ + q₂), ∑ r₂ : Fin (n₁ + n₂) × Fin (q₁ + q₂),
      (star (e r₁ i) * e r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)
  symm
  rw [Fintype.sum_prod_type, ← finSumFinEquiv.sum_comp]
  simp_rw [← finSumFinEquiv.sum_comp]
  have hterm (u₁ : Fin n₁ ⊕ Fin n₂) :
      ∑ v₁ : Fin q₁ ⊕ Fin q₂, ∑ r₂ : Fin (n₁ + n₂) × Fin (q₁ + q₂),
        (star (e (finSumFinEquiv u₁, finSumFinEquiv v₁) i) * e r₂ j) •
          (a (finSumFinEquiv u₁) r₂.1 ⊗ₜ[ℂ] b (finSumFinEquiv v₁) r₂.2) =
      ∑ v₁ : Fin q₁ ⊕ Fin q₂, ∑ u₂ : Fin n₁ ⊕ Fin n₂, ∑ v₂ : Fin q₁ ⊕ Fin q₂,
        (star (e (finSumFinEquiv u₁, finSumFinEquiv v₁) i) *
          e (finSumFinEquiv u₂, finSumFinEquiv v₂) j) •
          (a (finSumFinEquiv u₁) (finSumFinEquiv u₂) ⊗ₜ[ℂ]
            b (finSumFinEquiv v₁) (finSumFinEquiv v₂)) := by
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [Fintype.sum_prod_type, ← finSumFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp]
  simp_rw [hterm, Fintype.sum_sum_type]
  simp only [e, a, b, Matrix.of_apply, Equiv.symm_apply_apply, CStarMatrix.ofMatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero, zero_mul, mul_zero,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_smul, smul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  have h1eq : ∑ u₁ : Fin n₁, ∑ v₁ : Fin q₁, ∑ u₂ : Fin n₁, ∑ v₂ : Fin q₁,
      (star (δ₁ (u₁, v₁) i) * δ₁ (u₂, v₂) j) • (a₁ u₁ u₂ ⊗ₜ[ℂ] b₁ v₁ v₂) =
      ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
        (star (δ₁ r₁ i) * δ₁ r₂ j) • (a₁ r₁.1 r₂.1 ⊗ₜ[ℂ] b₁ r₁.2 r₂.2) := by
    simp_rw [Fintype.sum_prod_type]
  have h2eq : ∑ u₁ : Fin n₂, ∑ v₁ : Fin q₂, ∑ u₂ : Fin n₂, ∑ v₂ : Fin q₂,
      (star (δ₂ (u₁, v₁) i) * δ₂ (u₂, v₂) j) • (a₂ u₁ u₂ ⊗ₜ[ℂ] b₂ v₁ v₂) =
      ∑ r₁ : Fin n₂ × Fin q₂, ∑ r₂ : Fin n₂ × Fin q₂,
        (star (δ₂ r₁ i) * δ₂ r₂ j) • (a₂ r₁.1 r₂.1 ⊗ₜ[ℂ] b₂ r₁.2 r₂.2) := by
    simp_rw [Fintype.sum_prod_type]
  rw [← h1eq, ← h2eq]

/-- Every sum `∑ i j, a i j ⊗ₜ b i j` with positive matrices `a ∈ M_N(E)_+` and `b ∈ M_N(F)_+`
belongs to `(E ⊗_max F)_+`. -/
theorem maxTensorMatrixNonneg_one_of_eq_sum_cstarMatrix_nonneg {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {N : ℕ} {a : CStarMatrix (Fin N) (Fin N) E}
    {b : CStarMatrix (Fin N) (Fin N) F} (ha : 0 ≤ a.map E.subtype) (hb : 0 ≤ b.map F.subtype) :
    MaxTensorMatrixNonneg E F
      (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦
        ∑ i : Fin N, ∑ j : Fin N, a i j ⊗ₜ[ℂ] b i j)) := by
  intro ε hε
  obtain ⟨n₀, q₀, a₀, b₀, δ₀, ha₀, hb₀, h0⟩ :=
    (maxTensorMatrixNonneg_zero E F (p := Fin 1)) ε hε
  let δ : Matrix (Fin N × Fin N) (Fin 1) ℂ := Matrix.of fun r _ ↦ if r.1 = r.2 then 1 else 0
  obtain ⟨a', b', δ', ha', hb', hadd⟩ := maxTensorGen_fromBlocks_add ha₀ hb₀ ha hb (δ₁ := δ₀)
    (δ₂ := δ)
  refine ⟨n₀ + N, q₀ + N, a', b', δ', ha', hb', ?_⟩
  rw [add_zero] at h0
  have h1 : CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 1 ↦
      ∑ i : Fin N, ∑ j : Fin N, a i j ⊗ₜ[ℂ] b i j) =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 1 ↦
        ∑ r₁ : Fin N × Fin N, ∑ r₂ : Fin N × Fin N,
          (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)) := by
    ext i j; fin_cases i; fin_cases j
    change ∑ u : Fin N, ∑ v : Fin N, a u v ⊗ₜ[ℂ] b u v =
      ∑ r₁ : Fin N × Fin N, ∑ r₂ : Fin N × Fin N,
        (star (δ r₁ 0) * δ r₂ 0) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single v]
      · simp [δ]
      · intro w _ hw; simp [δ, hw.symm]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · intro k _ hk
      exact Finset.sum_eq_zero fun r₂ _ ↦ by simp [δ, hk.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [h0, h1]
  exact hadd

/-- **Nuclearity of finite matrix algebras**: `⊤ : OperatorSubsystem (CStarMatrix n n ℂ)` is
nuclear (`M_n(ℂ) ⊗_min T = M_n(ℂ) ⊗_max T` at every matrix level `p`). -/
theorem isNuclear_cstarMatrix (n : Type u) [Fintype n] [DecidableEq n] :
    IsNuclear.{u, w} (⊤ : OperatorSubsystem (CStarMatrix n n ℂ)) := by
  classical
  intro B' _ _ _ T p X
  refine ⟨fun hX ε hε ↦ ?_, fun hX ↦ MinTensorMatrixNonneg.of_max hX⟩
  let S : OperatorSubsystem (CStarMatrix n n ℂ) := ⊤
  have hX_left : 0 ≤ X.map (evalLeftCStarMatrix n T) :=
    (minTensorMatrixNonneg_left_cstarMatrix_iff n T X).mp hX
  let e_n : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let coord (r s : Fin (Fintype.card n)) : S ⊗[ℂ] T →ₗ[ℂ] T :=
    TensorProduct.lift
      { toFun := fun M : S ↦
          { toFun := fun f : T ↦ (M : CStarMatrix n n ℂ) (e_n.symm r) (e_n.symm s) • f
            map_add' := fun f₁ f₂ ↦ smul_add _ _ _
            map_smul' := fun c f ↦ smul_comm _ _ _ }
        map_add' := fun M₁ M₂ ↦ by ext f; simp [add_smul]
        map_smul' := fun c M ↦ by ext f; simp [smul_smul] }
  have hcoord_sum (z : S ⊗[ℂ] T) :
      ∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
        (topEquiv (CStarMatrix n n ℂ)
          (CStarMatrix.stdBasis (e_n.symm r) (e_n.symm s))) ⊗ₜ[ℂ] coord r s z = z := by
    induction z using TensorProduct.inductionOn with
    | tmul M f =>
      have hM : (∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
          (M : CStarMatrix n n ℂ) (e_n.symm r) (e_n.symm s) •
            topEquiv (CStarMatrix n n ℂ) (CStarMatrix.stdBasis (e_n.symm r) (e_n.symm s))) = M := by
        apply Subtype.ext
        rw [← S.subtype_apply, map_sum]
        simp_rw [map_sum, map_smul, S.subtype_apply, coe_topEquiv]
        rw [e_n.symm.sum_comp (fun u ↦ ∑ s : Fin (Fintype.card n),
          (M : CStarMatrix n n ℂ) u (e_n.symm s) • CStarMatrix.stdBasis u (e_n.symm s))]
        have h_in (u : n) :
            (∑ s : Fin (Fintype.card n),
              (M : CStarMatrix n n ℂ) u (e_n.symm s) • CStarMatrix.stdBasis u (e_n.symm s)) =
            ∑ v : n, (M : CStarMatrix n n ℂ) u v • CStarMatrix.stdBasis u v :=
          e_n.symm.sum_comp (fun v ↦ (M : CStarMatrix n n ℂ) u v • CStarMatrix.stdBasis u v)
        simp_rw [h_in]
        exact (CStarMatrix.matrix_eq_sum_stdBasis (M : CStarMatrix n n ℂ)).symm
      calc ∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
            (topEquiv _ (CStarMatrix.stdBasis (e_n.symm r) (e_n.symm s))) ⊗ₜ[ℂ]
              ((M : CStarMatrix n n ℂ) (e_n.symm r) (e_n.symm s) • f)
          = ∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
              ((M : CStarMatrix n n ℂ) (e_n.symm r) (e_n.symm s) •
                topEquiv _ (CStarMatrix.stdBasis (e_n.symm r) (e_n.symm s))) ⊗ₜ[ℂ] f := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              rw [TensorProduct.smul_tmul]
        _ = (∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
              (M : CStarMatrix n n ℂ) (e_n.symm r) (e_n.symm s) •
                topEquiv _ (CStarMatrix.stdBasis (e_n.symm r) (e_n.symm s))) ⊗ₜ[ℂ] f := by
              simp_rw [← TensorProduct.sum_tmul]
        _ = M ⊗ₜ[ℂ] f := by rw [hM]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
  let e_pn : (Fin p × Fin (Fintype.card n)) ≃ Fin (Fintype.card (Fin p × Fin (Fintype.card n))) :=
    Fintype.equivFin _
  let q := Fintype.card (Fin p × Fin (Fintype.card n))
  let a : CStarMatrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) S :=
    CStarMatrix.ofMatrix <| Matrix.of fun r s ↦
      topEquiv (CStarMatrix n n ℂ) (CStarMatrix.stdBasis (e_n.symm r) (e_n.symm s))
  let b : CStarMatrix (Fin q) (Fin q) T :=
    CStarMatrix.ofMatrix <| Matrix.of fun α β ↦
      coord (e_pn.symm α).2 (e_pn.symm β).2 (X (e_pn.symm α).1 (e_pn.symm β).1)
  have ha : 0 ≤ a.map S.subtype := by
    have heq : a.map S.subtype =
        CStarMatrix.reindexₐ ℂ (CStarMatrix n n ℂ) e_n (CStarMatrix.universalChoi n) := by
      ext r s u v
      change CStarMatrix.stdBasis (e_n.symm r) (e_n.symm s) u v =
        CStarMatrix.universalChoi n (e_n.symm r) (e_n.symm s) u v
      rfl
    exact heq ▸ map_nonneg _ CStarMatrix.universalChoi_nonneg
  have hb : 0 ≤ b.map T.subtype := by
    let e_all : Fin p × n ≃ Fin q := (Equiv.prodCongr (Equiv.refl (Fin p)) e_n).trans e_pn
    have heq : b.map T.subtype =
        CStarMatrix.reindexₐ ℂ B' e_all
          (CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (evalLeftCStarMatrix n T))) := by
      ext α β
      change (coord (e_pn.symm α).2 (e_pn.symm β).2 (X (e_pn.symm α).1 (e_pn.symm β).1) : B') =
        evalLeftCStarMatrix n T (X (e_all.symm α).1 (e_all.symm β).1)
          (e_all.symm α).2 (e_all.symm β).2
      have hα1 : (e_all.symm α).1 = (e_pn.symm α).1 := rfl
      have hα2 : (e_all.symm α).2 = e_n.symm (e_pn.symm α).2 := rfl
      have hβ1 : (e_all.symm β).1 = (e_pn.symm β).1 := rfl
      have hβ2 : (e_all.symm β).2 = e_n.symm (e_pn.symm β).2 := rfl
      rw [hα1, hα2, hβ1, hβ2]
      induction X (e_pn.symm α).1 (e_pn.symm β).1 using TensorProduct.inductionOn with
      | tmul M f => rfl
      | add x y hx hy =>
        have hadd1 : (((coord (e_pn.symm α).2 (e_pn.symm β).2) (x + y) : T) : B') =
            ((coord (e_pn.symm α).2 (e_pn.symm β).2 x : T) : B') +
              ((coord (e_pn.symm α).2 (e_pn.symm β).2 y : T) : B') := by
          rw [map_add]; rfl
        rw [hadd1, map_add, hx, hy]; rfl
    exact heq ▸ map_nonneg _ ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hX_left)
  let δ : Matrix (Fin (Fintype.card n) × Fin q) (Fin p) ℂ :=
    Matrix.of fun w i ↦ if e_pn.symm w.2 = (i, w.1) then 1 else 0
  have hX_gen : X = CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      ∑ w₁ : Fin (Fintype.card n) × Fin q, ∑ w₂ : Fin (Fintype.card n) × Fin q,
        (star (δ w₁ i) * δ w₂ j) • (a w₁.1 w₂.1 ⊗ₜ[ℂ] b w₁.2 w₂.2)) := by
    ext i j
    change X i j = ∑ w₁ : Fin (Fintype.card n) × Fin q, ∑ w₂ : Fin (Fintype.card n) × Fin q,
      (star (δ w₁ i) * δ w₂ j) • (a w₁.1 w₂.1 ⊗ₜ[ℂ] b w₁.2 w₂.2)
    symm
    rw [Fintype.sum_prod_type]
    have h_in (r : Fin (Fintype.card n)) :
        (∑ α : Fin q, ∑ w₂ : Fin (Fintype.card n) × Fin q,
          (star (δ (r, α) i) * δ w₂ j) • (a r w₂.1 ⊗ₜ[ℂ] b α w₂.2)) =
        ∑ s : Fin (Fintype.card n), a r s ⊗ₜ[ℂ] b (e_pn (i, r)) (e_pn (j, s)) := by
      rw [Finset.sum_eq_single (e_pn (i, r))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single (e_pn (j, s))]
        · simp [δ]
        · intro β _ hβ
          have hne : e_pn.symm β ≠ (j, s) := fun h ↦ hβ (by simpa using congrArg e_pn h)
          simp [δ, hne]
        · intro hj; exact absurd (Finset.mem_univ _) hj
      · intro α _ hα
        have hne : e_pn.symm α ≠ (i, r) := fun h ↦ hα (by simpa using congrArg e_pn h)
        simp [δ, hne]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    simp_rw [h_in]
    calc ∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
          a r s ⊗ₜ[ℂ] b (e_pn (i, r)) (e_pn (j, s))
        = ∑ r : Fin (Fintype.card n), ∑ s : Fin (Fintype.card n),
            (topEquiv _ (CStarMatrix.stdBasis (e_n.symm r) (e_n.symm s))) ⊗ₜ[ℂ]
              coord r s (X i j) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            simp [a, b]
      _ = X i j := hcoord_sum (X i j)
  obtain ⟨n₀, q₀, a₀, b₀, δ₀, ha₀, hb₀, h0⟩ :=
    (maxTensorMatrixNonneg_zero S T (p := Fin p)) ε hε
  obtain ⟨a', b', δ', ha', hb', hadd⟩ :=
    maxTensorGen_fromBlocks_add ha₀ hb₀ ha hb (δ₁ := δ₀) (δ₂ := δ)
  refine ⟨n₀ + Fintype.card n, q₀ + q, a', b', δ', ha', hb', ?_⟩
  rw [add_zero] at h0
  calc ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin p ↦ (1 : S) ⊗ₜ[ℂ] (1 : T)) + X
      = (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
          ∑ r₁ : Fin n₀ × Fin q₀, ∑ r₂ : Fin n₀ × Fin q₀,
            (star (δ₀ r₁ i) * δ₀ r₂ j) • (a₀ r₁.1 r₂.1 ⊗ₜ[ℂ] b₀ r₁.2 r₂.2)) +
        CStarMatrix.ofMatrix (Matrix.of fun i j ↦
          ∑ w₁ : Fin (Fintype.card n) × Fin q, ∑ w₂ : Fin (Fintype.card n) × Fin q,
            (star (δ w₁ i) * δ w₂ j) • (a w₁.1 w₂.1 ⊗ₜ[ℂ] b w₁.2 w₂.2))) := by
          rw [← h0, ← hX_gen]
    _ = _ := hadd

end MaxTensorAndNuclearity

/-! ### 4. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Base-case witness: the universal Choi tensor `Ω_2 ∈ M_2(ℂ) ⊗ M_2(ℂ)` belongs to
`(M_2(ℂ) ⊗_min M_2(ℂ))_+`. -/
theorem minTensorMatrixNonneg_universalChoi_fin_two :
    let S : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ) := ⊤
    let Ω : S ⊗[ℂ] S := ∑ i : Fin 2, ∑ j : Fin 2,
      (topEquiv _ (CStarMatrix.stdBasis i j)) ⊗ₜ[ℂ] (topEquiv _ (CStarMatrix.stdBasis i j))
    MinTensorMatrixNonneg S S (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ Ω)) := by
  intro S Ω
  rw [minTensorMatrixNonneg_left_cstarMatrix_iff]
  let A2 := CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ)
  have heq : (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ Ω)).map
      (evalLeftCStarMatrix (Fin 2) S) =
      (CStarMatrix.toOneByOne (Fin 1) ℂ A2).toNonUnitalStarAlgHom
        (CStarMatrix.universalChoi (Fin 2)) := by
    ext p₁ p₂ r s a b
    fin_cases p₁; fin_cases p₂
    change (evalLeftCStarMatrix (Fin 2) S Ω r s) a b =
      CStarMatrix.universalChoi (Fin 2) r s a b
    simp only [Ω, map_sum, CStarMatrix.sum_apply]
    change (∑ i : Fin 2, ∑ j : Fin 2,
      CStarMatrix.stdBasis i j r s * CStarMatrix.stdBasis i j a b) =
      CStarMatrix.universalChoi (Fin 2) r s a b
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hj; simp [CStarMatrix.stdBasis_apply, hj]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [CStarMatrix.stdBasis_apply, hi]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [heq]
  exact map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A2).toNonUnitalStarAlgHom
    CStarMatrix.universalChoi_nonneg

/-- Sharpness witness: the swap tensor `W_2 ∈ M_2(ℂ) ⊗ M_2(ℂ)` (Choi tensor of transpose) does not
belong to `(M_2(ℂ) ⊗_min M_2(ℂ))_+`. -/
theorem not_minTensorMatrixNonneg_swapChoi_fin_two :
    let S : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ) := ⊤
    let W : S ⊗[ℂ] S := ∑ i : Fin 2, ∑ j : Fin 2,
      (topEquiv _ (CStarMatrix.stdBasis i j)) ⊗ₜ[ℂ] (topEquiv _ (CStarMatrix.stdBasis j i))
    ¬ MinTensorMatrixNonneg S S (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ W)) := by
  intro S W hW
  rw [minTensorMatrixNonneg_left_cstarMatrix_iff] at hW
  let A2 := CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ)
  have heq : (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ W)).map
      (evalLeftCStarMatrix (Fin 2) S) =
      (CStarMatrix.toOneByOne (Fin 1) ℂ A2).toNonUnitalStarAlgHom
        (CStarMatrix.swapChoi (Fin 2)) := by
    ext p₁ p₂ r s a b
    fin_cases p₁; fin_cases p₂
    change (evalLeftCStarMatrix (Fin 2) S W r s) a b =
      CStarMatrix.swapChoi (Fin 2) r s a b
    simp only [W, map_sum, CStarMatrix.sum_apply]
    change (∑ i : Fin 2, ∑ j : Fin 2,
      CStarMatrix.stdBasis i j r s * CStarMatrix.stdBasis j i a b) =
      CStarMatrix.swapChoi (Fin 2) r s a b
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [CStarMatrix.swapChoi_apply]
      · intro j _ hj; simp [CStarMatrix.stdBasis_apply, hj]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [CStarMatrix.stdBasis_apply, hi]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [heq] at hW
  have hswap := (CStarMatrix.toOneByOne (Fin 1) ℂ A2).symm_apply_apply
    (CStarMatrix.swapChoi (Fin 2)) ▸
    map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A2).symm.toNonUnitalStarAlgHom hW
  exact CStarMatrix.not_swapChoi_nonneg hswap

end Witnesses

end OperatorSubsystem

end
