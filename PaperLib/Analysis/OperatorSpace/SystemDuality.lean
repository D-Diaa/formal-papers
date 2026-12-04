/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.MatrixPositivity

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Choi–Effros Dual Matrix Orderings, Adjoint Maps, and Finite-Dimensional Order Units

This module develops the Choi–Effros matrix ordering and duality theory for operator subsystems
`E : OperatorSubsystem A` inside unital complex C⋆-algebras:

1. **Choi–Effros dual matrix ordering on `E →ₗ[ℂ] ℂ`**: the involution `OperatorSubsystem.dualStar`,
   evaluation equivalence `OperatorSubsystem.dualEvalMap` / `OperatorSubsystem.dualEvalEquiv`, and
   the dual matrix cone `OperatorSubsystem.DualMatrixNonneg`, characterized via pairing with
   positive matrices over `E` (`OperatorSubsystem.dualMatrixNonneg_iff_forall_matrix_nonneg`).
2. **Adjoint maps and double duality**: `OperatorSubsystem.dualMap` preserves and reflects
   positivity, `k`-positivity, and complete positivity (`OperatorSubsystem.isPositive_dualMap_iff`,
   `OperatorSubsystem.isPPositive_dualMap_iff`, `OperatorSubsystem.isKPositive_dualMap_iff`,
   `OperatorSubsystem.isCompletelyPositive_iff_dualMap`), and any complete-order-isomorphic
   realization `E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)` induces the dual identification
   `E ≃ₗ[ℂ] (E' →ₗ[ℂ] ℂ)` (`OperatorSubsystem.dualPair`, `OperatorSubsystem.dualPairEquiv`,
   `OperatorSubsystem.dualMatrixNonneg_dualPair_iff`).
3. **Faithful states and Archimedean order units**: finite-dimensional subsystems admit faithful
   states (`OperatorSubsystem.exists_faithfulState`), which serve as Archimedean order units for
   `DualMatrixNonneg` (`OperatorSubsystem.dualMatrixNonneg_archimedean`,
   `OperatorSubsystem.exists_pos_smul_add_dualMatrixNonneg_of_isFaithfulState`).
4. **Base-case and sharpness witnesses**.

## Main declarations

- `OperatorSubsystem.dualStar`, `OperatorSubsystem.dualEvalMap`,
  `OperatorSubsystem.dualEvalEquiv`, `OperatorSubsystem.DualMatrixNonneg`,
  `OperatorSubsystem.dualMatrixNonneg_iff_isPPositive`,
  `OperatorSubsystem.dualMatrixNonneg_iff_forall_matrix_nonneg`.
- `OperatorSubsystem.dualMap`, `OperatorSubsystem.isPositive_dualMap_iff`,
  `OperatorSubsystem.isPPositive_dualMap_iff`, `OperatorSubsystem.isKPositive_dualMap_iff`,
  `OperatorSubsystem.isCompletelyPositive_iff_dualMap`.
- `OperatorSubsystem.dualPair`, `OperatorSubsystem.dualPairEquiv`,
  `OperatorSubsystem.dualMatrixNonneg_dualPair_iff`.
- `OperatorSubsystem.IsFaithfulState`, `OperatorSubsystem.exists_faithfulState`,
  `OperatorSubsystem.dualMatrixNonneg_archimedean`,
  `OperatorSubsystem.exists_pos_smul_add_dualMatrixNonneg_of_isFaithfulState`.
- `OperatorSubsystem.isFaithfulState_normalizedTrace_fin_two`,
  `OperatorSubsystem.not_isFaithfulState_eval_zero_zero_fin_two`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace OperatorSubsystem

universe u v w

/-! ### 1. Choi–Effros Dual Matrix Ordering on `E →ₗ[ℂ] ℂ` -/

section DualAlgebra
variable {A : Type u} [CStarAlgebra A]

/-- The Choi–Effros dual involution `φ^* x = star (φ (star x))` on `E →ₗ[ℂ] ℂ`. -/
@[expose] def dualStar (E : OperatorSubsystem A) (φ : E →ₗ[ℂ] ℂ) : E →ₗ[ℂ] ℂ where
  toFun x := star (φ (star x))
  map_add' x y := by rw [star_add, map_add, star_add]
  map_smul' c x := by
    rw [star_smul, map_smul, smul_eq_mul, star_mul, RingHom.id_apply, smul_eq_mul, star_star,
      mul_comm]

theorem dualStar_def (E : OperatorSubsystem A) (φ : E →ₗ[ℂ] ℂ) :
    dualStar E φ =
      { toFun := fun x ↦ star (φ (star x))
        map_add' := fun x y ↦ by rw [star_add, map_add, star_add]
        map_smul' := fun c x ↦ by
          rw [star_smul, map_smul, smul_eq_mul, star_mul, RingHom.id_apply, smul_eq_mul,
            star_star, mul_comm] } :=
  rfl

@[simp, grind =] theorem dualStar_apply (E : OperatorSubsystem A) (φ : E →ₗ[ℂ] ℂ) (x : E) :
    dualStar E φ x = star (φ (star x)) := rfl

@[simp] theorem dualStar_dualStar (E : OperatorSubsystem A) (φ : E →ₗ[ℂ] ℂ) :
    dualStar E (dualStar E φ) = φ := by ext x; simp

theorem dualStar_add (E : OperatorSubsystem A) (φ ψ : E →ₗ[ℂ] ℂ) :
    dualStar E (φ + ψ) = dualStar E φ + dualStar E ψ := by ext x; simp

theorem dualStar_smul (E : OperatorSubsystem A) (c : ℂ) (φ : E →ₗ[ℂ] ℂ) :
    dualStar E (c • φ) = star c • dualStar E φ := by ext x; simp

/-- Canonical evaluation map `x ↦ [Φ i j x]` viewing `Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)` as a
linear map `E →ₗ[ℂ] CStarMatrix p p ℂ`. -/
@[expose] def dualEvalMap {E : OperatorSubsystem A} {p : Type*}
    (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) : E →ₗ[ℂ] CStarMatrix p p ℂ where
  toFun x := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ Φ i j x)
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; simp

theorem dualEvalMap_def {E : OperatorSubsystem A} {p : Type*}
    (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) :
    dualEvalMap Φ =
      { toFun := fun x ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ Φ i j x)
        map_add' := fun x y ↦ by ext i j; simp
        map_smul' := fun c x ↦ by ext i j; simp } := rfl

@[simp, grind =] theorem dualEvalMap_apply {E : OperatorSubsystem A} {p : Type*}
    (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) (x : E) (i j : p) :
    dualEvalMap Φ x i j = Φ i j x := rfl

/-- Linear equivalence `CStarMatrix p p (E →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (E →ₗ[ℂ] CStarMatrix p p ℂ)`. -/
@[expose] def dualEvalEquiv (E : OperatorSubsystem A) (p : Type*) :
    CStarMatrix p p (E →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (E →ₗ[ℂ] CStarMatrix p p ℂ) where
  toFun := dualEvalMap
  invFun Ψ := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    { toFun := fun x ↦ Ψ x i j
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  left_inv Φ := by ext i j x; rfl
  right_inv Ψ := by ext x i j; rfl
  map_add' Φ₁ Φ₂ := by ext x i j; rfl
  map_smul' c Φ := by ext x i j; rfl

@[simp, grind =] theorem dualEvalEquiv_apply (E : OperatorSubsystem A) (p : Type*)
    (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) : dualEvalEquiv E p Φ = dualEvalMap Φ := rfl

@[simp, grind =] theorem dualEvalEquiv_symm_apply (E : OperatorSubsystem A) (p : Type*)
    (Ψ : E →ₗ[ℂ] CStarMatrix p p ℂ) (i j : p) (x : E) :
    (dualEvalEquiv E p).symm Ψ i j x = Ψ x i j := rfl

end DualAlgebra

section DualOrder
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A positive linear functional `φ : E →ₗ[ℂ] ℂ` is self-adjoint for `dualStar E`. -/
theorem dualStar_eq_self_of_isPositive {E : OperatorSubsystem A} {φ : E →ₗ[ℂ] ℂ}
    (hφ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ φ x) : dualStar E φ = φ := by
  have hpos : IsPositive ((topEquiv ℂ).toLinearMap.comp φ) := fun x hx ↦ hφ x hx
  ext x
  have hst := congrArg (⊤ : OperatorSubsystem ℂ).subtype (hpos.map_star x)
  change φ (star x) = star (φ x) at hst
  simp [hst]

/-- **Choi–Effros dual matrix cone**: a matrix `Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)` belongs to
`M_p(E^d)_+` iff `dualEvalMap Φ : E →ₗ[ℂ] CStarMatrix p p ℂ` is completely positive. -/
@[expose] def DualMatrixNonneg (E : OperatorSubsystem A) {p : Type*} [Fintype p]
    (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
    0 ≤ M.map E.subtype → 0 ≤ M.map (dualEvalMap Φ)

theorem dualMatrixNonneg_def (E : OperatorSubsystem A) {p : Type*} [Fintype p]
    (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) :
    DualMatrixNonneg E Φ =
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
        0 ≤ M.map E.subtype → 0 ≤ M.map (dualEvalMap Φ) := rfl

@[simp, grind =] theorem dualMatrixNonneg_iff {E : OperatorSubsystem A} {p : Type*} [Fintype p]
    {Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)} :
    DualMatrixNonneg E Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E),
        0 ≤ M.map E.subtype → 0 ≤ M.map (dualEvalMap Φ) := Iff.rfl

/-- By Smith's lemma, `DualMatrixNonneg E Φ` is equivalent to `p`-positivity of `dualEvalMap Φ`. -/
theorem dualMatrixNonneg_iff_isPPositive (E : OperatorSubsystem A) {p : Type*} [Fintype p]
    (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) :
    DualMatrixNonneg E Φ ↔
      ∀ M : CStarMatrix p p E, 0 ≤ M.map E.subtype → 0 ≤ M.map (dualEvalMap Φ) := by
  classical
  refine ⟨fun h M hM ↦ ?_,
    fun h ↦ isCompletelyPositive_of_isKPositive_cstarMatrix (dualEvalMap Φ) h⟩
  let e : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
  let M' : CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) E :=
    CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm M) e.symm e.symm)
  have hM' : M'.map E.subtype = CStarMatrix.reindexₐ ℂ A e (M.map E.subtype) := by ext i j; rfl
  have hpos' : 0 ≤ M'.map (dualEvalMap Φ) :=
    h (Fintype.card p) M' (hM'.symm ▸ map_nonneg (CStarMatrix.reindexₐ ℂ A e) hM)
  have hback : M.map (dualEvalMap Φ) =
      (CStarMatrix.reindexₐ ℂ (CStarMatrix p p ℂ) e).symm (M'.map (dualEvalMap Φ)) := by
    ext i j r s
    rw [← CStarMatrix.reindexₐ_symm, CStarMatrix.reindexₐ_apply]
    change dualEvalMap Φ (M i j) r s = dualEvalMap Φ (M (e.symm (e i)) (e.symm (e j))) r s
    simp
  rw [hback]
  exact map_nonneg (CStarMatrix.reindexₐ ℂ (CStarMatrix p p ℂ) e).symm hpos'

/-- **Choi–Effros duality criterion**: `DualMatrixNonneg E Φ` holds iff `0 ≤ ∑ i j, Φ i j (M i j)`
for every positive `p × p` matrix `M` over `E`. -/
theorem dualMatrixNonneg_iff_forall_matrix_nonneg (E : OperatorSubsystem A) {p : Type*} [Fintype p]
    (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) :
    DualMatrixNonneg E Φ ↔
      ∀ M : CStarMatrix p p E, 0 ≤ M.map E.subtype → 0 ≤ ∑ i : p, ∑ j : p, Φ i j (M i j) := by
  classical
  rw [dualMatrixNonneg_iff_isPPositive]
  refine ⟨fun h M hM ↦ ?_, fun h N hN ↦ ?_⟩
  · have hpos := h M hM
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg] at hpos
    let d : p × p → ℂ := fun u ↦ if u.1 = u.2 then 1 else 0
    have hd := hpos d
    have hdiag :
        ∑ u : p × p, ∑ v : p × p,
          star (d u) * (CStarMatrix.blockNonUnitalStarAlgEquiv (M.map (dualEvalMap Φ)) u v) *
            d v = ∑ i : p, ∑ j : p, Φ i j (M i j) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp [d]
        · intro b _ hb; simp [d, Ne.symm hb]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a _ ha; simp [d, Ne.symm ha]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hdiag] at hd
  · rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    let M : CStarMatrix p p E :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ∑ r : p, ∑ s : p,
        (star (w (r, i)) * w (s, j)) • N r s)
    have hM_pos : 0 ≤ M.map E.subtype := by
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro y
      let x : p → A := fun r ↦ ∑ i : p, w (r, i) • y i
      have hquad_eq : ∑ i : p, ∑ j : p, star (y i) * (M.map E.subtype i j) * y j =
          ∑ r : p, ∑ s : p, star (x r) * (N.map E.subtype r s) * x s := by
        have hlhs : ∑ i : p, ∑ j : p, star (y i) * (M.map E.subtype i j) * y j =
            ∑ i : p, ∑ j : p, ∑ r : p, ∑ s : p,
              (star (w (r, i)) * w (s, j)) • (star (y i) * (N.map E.subtype r s) * y j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          change star (y i) * E.subtype (M i j) * y j = _
          dsimp only [M, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
          simp_rw [map_sum, map_smul, CStarMatrix.map_apply, E.subtype_apply]
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        have hrhs : ∑ r : p, ∑ s : p, star (x r) * (N.map E.subtype r s) * x s =
            ∑ r : p, ∑ s : p, ∑ i : p, ∑ j : p,
              (star (w (r, i)) * w (s, j)) • (star (y i) * (N.map E.subtype r s) * y j) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [x, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
            mul_smul_comm]
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm (w (s, j)) (star (w (r, i)))]
        rw [hlhs, hrhs]
        calc ∑ i : p, ∑ j : p, ∑ r : p, ∑ s : p,
              (star (w (r, i)) * w (s, j)) • (star (y i) * (N.map E.subtype r s) * y j)
            = ∑ i : p, ∑ r : p, ∑ s : p, ∑ j : p,
                (star (w (r, i)) * w (s, j)) • (star (y i) * (N.map E.subtype r s) * y j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
          _ = ∑ r : p, ∑ s : p, ∑ i : p, ∑ j : p,
                (star (w (r, i)) * w (s, j)) • (star (y i) * (N.map E.subtype r s) * y j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      rw [hquad_eq]
      exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hN x
    have hsum : ∑ i : p, ∑ j : p, Φ i j (M i j) =
        ∑ u : p × p, ∑ v : p × p,
          star (w u) * (CStarMatrix.blockNonUnitalStarAlgEquiv (N.map (dualEvalMap Φ)) u v) *
            w v := by
      calc ∑ i : p, ∑ j : p, Φ i j (M i j)
          = ∑ i : p, ∑ j : p, ∑ r : p, ∑ s : p,
              star (w (r, i)) * (Φ i j (N r s)) * w (s, j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [M, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_sum, map_smul,
                smul_eq_mul]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        _ = ∑ r : p, ∑ i : p, ∑ s : p, ∑ j : p,
              star (w (r, i)) *
                (CStarMatrix.blockNonUnitalStarAlgEquiv (N.map (dualEvalMap Φ)) (r, i) (s, j)) *
                  w (s, j) := by
              simp_rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
                dualEvalMap_apply]
              calc ∑ i : p, ∑ j : p, ∑ r : p, ∑ s : p,
                    star (w (r, i)) * Φ i j (N r s) * w (s, j)
                  = ∑ i : p, ∑ r : p, ∑ j : p, ∑ s : p,
                      star (w (r, i)) * Φ i j (N r s) * w (s, j) :=
                      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
                _ = ∑ r : p, ∑ i : p, ∑ j : p, ∑ s : p,
                      star (w (r, i)) * Φ i j (N r s) * w (s, j) := Finset.sum_comm
                _ = ∑ r : p, ∑ i : p, ∑ s : p, ∑ j : p,
                      star (w (r, i)) * Φ i j (N r s) * w (s, j) :=
                      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = _ := by
              symm; rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
                Fintype.sum_prod_type _
    rw [← hsum]
    exact h M hM_pos

/-- The zero dual matrix is nonnegative. -/
theorem dualMatrixNonneg_zero (E : OperatorSubsystem A) {p : Type*} [Fintype p] :
    DualMatrixNonneg E (0 : CStarMatrix p p (E →ₗ[ℂ] ℂ)) := by
  rw [dualMatrixNonneg_iff_forall_matrix_nonneg]
  intro M _; simp

/-- Sum of dual-positive matrices is dual-positive. -/
theorem dualMatrixNonneg_add {E : OperatorSubsystem A} {p : Type*} [Fintype p]
    {Φ Ψ : CStarMatrix p p (E →ₗ[ℂ] ℂ)}
    (hΦ : DualMatrixNonneg E Φ) (hΨ : DualMatrixNonneg E Ψ) :
    DualMatrixNonneg E (Φ + Ψ) := by
  rw [dualMatrixNonneg_iff_forall_matrix_nonneg] at hΦ hΨ ⊢
  intro M hM
  have h1 : ∑ i : p, ∑ j : p, (Φ + Ψ) i j (M i j) =
      (∑ i : p, ∑ j : p, Φ i j (M i j)) + ∑ i : p, ∑ j : p, Ψ i j (M i j) := by
    simp only [CStarMatrix.add_apply, LinearMap.add_apply, Finset.sum_add_distrib]
  rw [h1]
  exact add_nonneg (hΦ M hM) (hΨ M hM)

/-- Nonnegative real scalar multiples preserve `DualMatrixNonneg`. -/
theorem dualMatrixNonneg_real_smul {E : OperatorSubsystem A} {p : Type*} [Fintype p]
    {c : ℝ} (hc : 0 ≤ c) {Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)} (hΦ : DualMatrixNonneg E Φ) :
    DualMatrixNonneg E (c • Φ) := by
  rw [dualMatrixNonneg_iff_forall_matrix_nonneg] at hΦ ⊢
  intro M hM
  have h1 : ∑ i : p, ∑ j : p, (c • Φ) i j (M i j) =
      (c : ℂ) * ∑ i : p, ∑ j : p, Φ i j (M i j) := by
    simp only [CStarMatrix.smul_apply, LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [h1]
  exact mul_nonneg (RCLike.ofReal_nonneg.mpr hc) (hΦ M hM)

/-- A `1 × 1` dual matrix `[φ]` belongs to `M_1(E^d)_+` iff `φ` is a positive linear functional
on `E`. -/
theorem dualMatrixNonneg_one_iff {E : OperatorSubsystem A} (φ : E →ₗ[ℂ] ℂ) :
    DualMatrixNonneg E (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ φ)) ↔
      ∀ x : E, 0 ≤ (x : A) → 0 ≤ φ x := by
  refine ⟨fun h x hx ↦ ?_, fun h k M hM ↦ ?_⟩
  · have hpair := (dualMatrixNonneg_iff_forall_matrix_nonneg E _).mp h
      (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ x)) (by
        have heq : (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ x)).map E.subtype =
            (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom (x : A) := by
          ext i j; rfl
        rw [heq]; exact map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom hx)
    simpa using hpair
  · rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    let v' : Fin k → ℂ := fun r ↦ v (r, 0)
    have hMφ := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      (map_cstarMatrix_nonneg_of_isPositive_scalar E φ h M hM) v'
    have hsum : ∑ r : Fin k × Fin 1, ∑ s : Fin k × Fin 1,
        star (v r) * CStarMatrix.blockNonUnitalStarAlgEquiv
          (M.map (dualEvalMap (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ φ)))) r s *
            v s =
        ∑ a : Fin k, ∑ b : Fin k, star (v' a) * φ (M a b) * v' b := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_one]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fin.sum_univ_one]
      rfl
    rwa [hsum]

/-- Every dual-positive matrix `Φ` satisfies Hermitian dual symmetry
`Φ j i = dualStar E (Φ i j)`. -/
theorem isSelfAdjoint_of_dualMatrixNonneg {E : OperatorSubsystem A} {p : Type*} [Fintype p]
    {Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)} (hΦ : DualMatrixNonneg E Φ) (i j : p) :
    Φ j i = dualStar E (Φ i j) := by
  classical
  ext x
  have hcp := (isCompletelyPositive_topEquiv_comp_iff (dualEvalMap Φ)).mpr hΦ
  have hstar := hcp.isPositive.map_star (star x)
  have hcoe := congrArg
    (fun Z : (⊤ : OperatorSubsystem (CStarMatrix p p ℂ)) ↦ (Z : CStarMatrix p p ℂ) j i) hstar
  change Φ j i (star (star x)) = star (Φ i j (star x)) at hcoe
  simpa [star_star] using hcoe

/-- Salience of `DualMatrixNonneg E`: if both `Φ` and `-Φ` are dual-positive, then `Φ = 0`. -/
theorem eq_zero_of_dualMatrixNonneg_neg {E : OperatorSubsystem A} {p : Type*} [Fintype p]
    {Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)} (hΦ : DualMatrixNonneg E Φ)
    (hneg : DualMatrixNonneg E (-Φ)) : Φ = 0 := by
  ext i j x
  have hpos_x : ∀ y : E, 0 ≤ (y : A) → Φ i j y = 0 := fun y hy ↦ by
    let Y : CStarMatrix (Fin 1) (Fin 1) E := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ y)
    have hY : 0 ≤ Y.map E.subtype := by
      have heq : Y.map E.subtype =
          (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom (y : A) := by ext r s; rfl
      rw [heq]; exact map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom hy
    have hΦy : 0 ≤ dualEvalMap Φ y := by
      have hpos := hΦ 1 Y hY
      have heq : Y.map (dualEvalMap Φ) =
          (CStarMatrix.toOneByOne (Fin 1) ℂ (CStarMatrix p p ℂ)).toNonUnitalStarAlgHom
            (dualEvalMap Φ y) := by ext r s a b; fin_cases r; fin_cases s; rfl
      rw [heq] at hpos
      exact (CStarMatrix.toOneByOne (Fin 1) ℂ (CStarMatrix p p ℂ)).symm_apply_apply
        (dualEvalMap Φ y) ▸
        map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ (CStarMatrix p p ℂ)).symm.toNonUnitalStarAlgHom
          hpos
    have hΦy_neg : 0 ≤ -(dualEvalMap Φ y) := by
      have hpos := hneg 1 Y hY
      have heq : Y.map (dualEvalMap (-Φ)) =
          (CStarMatrix.toOneByOne (Fin 1) ℂ (CStarMatrix p p ℂ)).toNonUnitalStarAlgHom
            (-(dualEvalMap Φ y)) := by ext r s a b; fin_cases r; fin_cases s; rfl
      rw [heq] at hpos
      exact (CStarMatrix.toOneByOne (Fin 1) ℂ (CStarMatrix p p ℂ)).symm_apply_apply
        (-(dualEvalMap Φ y)) ▸
        map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ (CStarMatrix p p ℂ)).symm.toNonUnitalStarAlgHom
          hpos
    have hzero : dualEvalMap Φ y = 0 := le_antisymm (neg_nonneg.mp hΦy_neg) hΦy
    simpa using congrArg (fun M : CStarMatrix p p ℂ ↦ M i j) hzero
  obtain ⟨z, hz_nn, hz_eq⟩ := exists_sum_four_nonneg E x
  rw [hz_eq]
  simp only [map_add, map_sub, map_smul]
  rw [hpos_x _ (hz_nn 0), hpos_x _ (hz_nn 1), hpos_x _ (hz_nn 2), hpos_x _ (hz_nn 3)]
  simp

end DualOrder

/-! ### 2. Adjoint Maps and Double Duality -/

section AdjointAlgebra
variable {A : Type u} [CStarAlgebra A]

/-- The dual (adjoint) linear map `φ^d : (F →ₗ[ℂ] ℂ) →ₗ[ℂ] (E →ₗ[ℂ] ℂ)` sending `ψ` to
`ψ ∘ₗ φ`. -/
@[expose] def dualMap {B : Type v} [CStarAlgebra B]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) : (F →ₗ[ℂ] ℂ) →ₗ[ℂ] (E →ₗ[ℂ] ℂ) where
  toFun ψ := ψ.comp φ
  map_add' ψ₁ ψ₂ := by ext x; simp
  map_smul' c ψ := by ext x; simp

theorem dualMap_def {B : Type v} [CStarAlgebra B]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B} (φ : E →ₗ[ℂ] F) :
    dualMap φ =
      { toFun := fun ψ ↦ ψ.comp φ
        map_add' := fun ψ₁ ψ₂ ↦ by ext x; simp
        map_smul' := fun c ψ ↦ by ext x; simp } := rfl

@[simp, grind =] theorem dualMap_apply {B : Type v} [CStarAlgebra B]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) (ψ : F →ₗ[ℂ] ℂ) (x : E) : dualMap φ ψ x = ψ (φ x) := rfl

@[simp] theorem dualMap_id (E : OperatorSubsystem A) :
    dualMap (LinearMap.id : E →ₗ[ℂ] E) = LinearMap.id := by ext ψ x; rfl

theorem dualMap_comp {B : Type v} [CStarAlgebra B] {C : Type w} [CStarAlgebra C]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B} {G : OperatorSubsystem C}
    (ψ : F →ₗ[ℂ] G) (φ : E →ₗ[ℂ] F) :
    dualMap (ψ.comp φ) = (dualMap φ).comp (dualMap ψ) := by ext ω x; rfl

/-- Double-duality evaluation map `E →ₗ[ℂ] (E' →ₗ[ℂ] ℂ)` induced by a linear equivalence
`pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)`. -/
@[expose] def dualPair {B : Type v} [CStarAlgebra B]
    (E : OperatorSubsystem A) (E' : OperatorSubsystem B)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) : E →ₗ[ℂ] (E' →ₗ[ℂ] ℂ) where
  toFun x :=
    { toFun := fun y' ↦ pair y' x
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun c y' ↦ by simp }
  map_add' x₁ x₂ := by ext y'; simp
  map_smul' c x := by ext y'; simp

theorem dualPair_def {B : Type v} [CStarAlgebra B]
    (E : OperatorSubsystem A) (E' : OperatorSubsystem B)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) :
    dualPair E E' pair =
      { toFun := fun x ↦
          { toFun := fun y' ↦ pair y' x
            map_add' := fun y₁ y₂ ↦ by simp
            map_smul' := fun c y' ↦ by simp }
        map_add' := fun x₁ x₂ ↦ by ext y'; simp
        map_smul' := fun c x ↦ by ext y'; simp } := rfl

@[simp, grind =] theorem dualPair_apply {B : Type v} [CStarAlgebra B]
    (E : OperatorSubsystem A) (E' : OperatorSubsystem B)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) (x : E) (y' : E') :
    dualPair E E' pair x y' = pair y' x := rfl

/-- When `E` is finite-dimensional, `dualPair E E' pair` is a linear equivalence
`E ≃ₗ[ℂ] (E' →ₗ[ℂ] ℂ)`. -/
@[expose] def dualPairEquiv {B : Type v} [CStarAlgebra B]
    (E : OperatorSubsystem A) [FiniteDimensional ℂ E] (E' : OperatorSubsystem B)
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) : E ≃ₗ[ℂ] (E' →ₗ[ℂ] ℂ) :=
  LinearEquiv.ofBijective (dualPair E E' pair) <| by
    have _ : FiniteDimensional ℂ (E →ₗ[ℂ] ℂ) := inferInstance
    have _ : FiniteDimensional ℂ E' := pair.symm.finiteDimensional
    have hinj : Function.Injective (dualPair E E' pair) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hnot : ¬ (∀ φ : E →ₗ[ℂ] ℂ, φ x = 0) := fun h ↦ by
        let b := Module.Free.chooseBasis ℂ E
        obtain ⟨i, hi⟩ : ∃ i, b.coord i x ≠ 0 := by
          by_contra hnone; push Not at hnone
          exact hx0 (b.ext_elem fun i ↦ by simpa using hnone i)
        exact hi (h (b.coord i))
      push Not at hnot
      obtain ⟨φ, hφ⟩ := hnot
      exact hφ (by simpa [dualPair_apply] using LinearMap.congr_fun hx (pair.symm φ))
    have hfin : Module.finrank ℂ E = Module.finrank ℂ (E' →ₗ[ℂ] ℂ) := by
      have h1 : Module.finrank ℂ (E' →ₗ[ℂ] ℂ) = Module.finrank ℂ E' := Subspace.dual_finrank_eq
      have h2 : Module.finrank ℂ E' = Module.finrank ℂ (E →ₗ[ℂ] ℂ) := pair.finrank_eq
      have h3 : Module.finrank ℂ (E →ₗ[ℂ] ℂ) = Module.finrank ℂ E := Subspace.dual_finrank_eq
      omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

@[simp, grind =] theorem dualPairEquiv_apply {B : Type v} [CStarAlgebra B]
    (E : OperatorSubsystem A) [FiniteDimensional ℂ E]
    (E' : OperatorSubsystem B) (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)) (x : E) :
    dualPairEquiv E E' pair x = dualPair E E' pair x := rfl

end AdjointAlgebra

section AdjointOrder
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private def compressMatrixMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    {p q : Type*} [Fintype q]
    (Φ : E →ₗ[ℂ] CStarMatrix q q ℂ) (w : p × q → ℂ) :
    E →ₗ[ℂ] CStarMatrix p p ℂ where
  toFun y := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    ∑ a : q, ∑ b : q, star (w (i, a)) * (Φ y a b) * w (j, b)
  map_add' y₁ y₂ := by
    ext i j
    simp [map_add, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c y := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_smul, CStarMatrix.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma compressMatrixMap_cp {E : OperatorSubsystem A} {p q : Type*} [Fintype p] [Fintype q]
    (Φ : E →ₗ[ℂ] CStarMatrix q q ℂ) (w : p × q → ℂ)
    (hΦ : ∀ (m : ℕ) (K : CStarMatrix (Fin m) (Fin m) E), 0 ≤ K.map E.subtype → 0 ≤ K.map Φ) :
    ∀ (m : ℕ) (K : CStarMatrix (Fin m) (Fin m) E),
      0 ≤ K.map E.subtype → 0 ≤ K.map (compressMatrixMap Φ w) := by
  intro m K hK
  have hKΦ := hΦ m K hK
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    CStarMatrix.nonneg_iff_forall_sum_nonneg] at hKΦ
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro u
  let v : Fin m × q → ℂ := fun s ↦ ∑ i : p, w (i, s.2) * u (s.1, i)
  have hv := hKΦ v
  have hsum_eq :
      ∑ q₁ : Fin m × p, ∑ q₂ : Fin m × p,
        star (u q₁) * (CStarMatrix.blockNonUnitalStarAlgEquiv (K.map (compressMatrixMap Φ w))
          q₁ q₂) * u q₂ =
        ∑ s₁ : Fin m × q, ∑ s₂ : Fin m × q,
          star (v s₁) * (CStarMatrix.blockNonUnitalStarAlgEquiv (K.map Φ) s₁ s₂) * v s₂ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hlhs :
        ∑ r : Fin m, ∑ i : p, ∑ s : Fin m, ∑ j : p,
          star (u (r, i)) * (compressMatrixMap Φ w (K r s) i j) * u (s, j) =
          ∑ r : Fin m, ∑ s : Fin m, ∑ a : q, ∑ b : q,
            (∑ i : p, star (w (i, a)) * star (u (r, i))) * (Φ (K r s) a b) *
              (∑ j : p, w (j, b) * u (s, j)) := by
      calc ∑ r : Fin m, ∑ i : p, ∑ s : Fin m, ∑ j : p,
            star (u (r, i)) * (compressMatrixMap Φ w (K r s) i j) * u (s, j)
          = ∑ r : Fin m, ∑ s : Fin m, ∑ i : p, ∑ j : p,
              star (u (r, i)) * (∑ a : q, ∑ b : q,
                star (w (i, a)) * (Φ (K r s) a b) * w (j, b)) * u (s, j) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ r : Fin m, ∑ s : Fin m, ∑ a : q, ∑ b : q,
              (∑ i : p, star (w (i, a)) * star (u (r, i))) * (Φ (K r s) a b) *
                (∑ j : p, w (j, b) * u (s, j)) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              have hleft :
                  ∑ i : p, ∑ j : p,
                    star (u (r, i)) * (∑ a : q, ∑ b : q,
                      star (w (i, a)) * Φ (K r s) a b * w (j, b)) * u (s, j) =
                    ∑ a : q, ∑ b : q, ∑ i : p, ∑ j : p,
                      star (u (r, i)) * (star (w (i, a)) * Φ (K r s) a b * w (j, b)) *
                        u (s, j) := by
                have hinner (i j : p) :
                    star (u (r, i)) * (∑ a : q, ∑ b : q,
                      star (w (i, a)) * Φ (K r s) a b * w (j, b)) * u (s, j) =
                      ∑ a : q, ∑ b : q,
                        star (u (r, i)) * (star (w (i, a)) * Φ (K r s) a b * w (j, b)) *
                          u (s, j) := by
                  simp only [Finset.mul_sum, Finset.sum_mul]
                simp_rw [hinner]
                calc ∑ i : p, ∑ j : p, ∑ a : q, ∑ b : q,
                      star (u (r, i)) * (star (w (i, a)) * Φ (K r s) a b * w (j, b)) *
                        u (s, j)
                    = ∑ i : p, ∑ a : q, ∑ j : p, ∑ b : q,
                        star (u (r, i)) * (star (w (i, a)) * Φ (K r s) a b * w (j, b)) *
                          u (s, j) := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
                  _ = ∑ a : q, ∑ i : p, ∑ j : p, ∑ b : q,
                        star (u (r, i)) * (star (w (i, a)) * Φ (K r s) a b * w (j, b)) *
                          u (s, j) := Finset.sum_comm
                  _ = ∑ a : q, ∑ i : p, ∑ b : q, ∑ j : p,
                        star (u (r, i)) * (star (w (i, a)) * Φ (K r s) a b * w (j, b)) *
                          u (s, j) :=
                        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
                          Finset.sum_comm
                  _ = ∑ a : q, ∑ b : q, ∑ i : p, ∑ j : p,
                        star (u (r, i)) * (star (w (i, a)) * Φ (K r s) a b * w (j, b)) *
                          u (s, j) :=
                        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
              rw [hleft]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              symm
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs :
        ∑ r : Fin m, ∑ a : q, ∑ s : Fin m, ∑ b : q,
          star (v (r, a)) * (Φ (K r s) a b) * v (s, b) =
          ∑ r : Fin m, ∑ s : Fin m, ∑ a : q, ∑ b : q,
            (∑ i : p, star (w (i, a)) * star (u (r, i))) * (Φ (K r s) a b) *
              (∑ j : p, w (j, b) * u (s, j)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [v, star_sum, star_mul]
      simp_rw [mul_comm (star (u _)) (star (w _))]
    have hlhs' :
        ∑ r : Fin m, ∑ i : p, ∑ s : Fin m, ∑ j : p,
          star (u (r, i)) * (compressMatrixMap Φ w (K r s) i j) * u (s, j) =
          ∑ r : Fin m, ∑ a : q, ∑ s : Fin m, ∑ b : q,
            star (v (r, a)) * (Φ (K r s) a b) * v (s, b) :=
      hlhs.trans hrhs.symm
    exact hlhs'
  rwa [hsum_eq]

private lemma compressMatrixMap_quad_eq_pair {E : Type*} [AddCommGroup E] [Module ℂ E]
    {p q : Type*} [Fintype p] [Fintype q]
    (Φ : E →ₗ[ℂ] CStarMatrix q q ℂ) (w : p × q → ℂ)
    (N : CStarMatrix p p E) (g : CStarMatrix p p (E →ₗ[ℂ] ℂ))
    (hg : ∀ i j x, g i j x = compressMatrixMap Φ w x i j) :
    ∑ q₁ : p × q, ∑ q₂ : p × q,
      star (w q₁) * (CStarMatrix.blockNonUnitalStarAlgEquiv (N.map Φ) q₁ q₂) * w q₂ =
      ∑ i : p, ∑ j : p, g i j (N i j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply, hg,
    compressMatrixMap, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.ofMatrix_apply, Matrix.of_apply]

end AdjointOrder

section AdjointPositive
variable {A : Type u} [CStarAlgebra A] [PartialOrder A]
variable {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Adjoint duality for positivity: `φ^d` preserves positivity on functionals iff `φ` is
positive. -/
theorem isPositive_dualMap_iff {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) :
    (∀ ψ : F →ₗ[ℂ] ℂ, (∀ y : F, 0 ≤ (y : B) → 0 ≤ ψ y) →
      ∀ x : E, 0 ≤ (x : A) → 0 ≤ dualMap φ ψ x) ↔ IsPositive φ := by
  refine ⟨fun h x hx ↦ ?_, fun h ψ hψ x hx ↦ hψ (φ x) (h x hx)⟩
  rw [nonneg_iff_forall_positive_functional F (φ x)]
  intro ψ hψ
  exact h ψ hψ x hx

end AdjointPositive

section AdjointOrderTwo
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Adjoint duality for `p`-positivity (arbitrary `[Fintype p]`): `φ^d` preserves
`DualMatrixNonneg` at size `p` iff `φ` preserves `p × p` matrix positivity. -/
theorem isPPositive_dualMap_iff {p : Type*} [Fintype p]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B} (φ : E →ₗ[ℂ] F) :
    (∀ Ψ : CStarMatrix p p (F →ₗ[ℂ] ℂ),
      DualMatrixNonneg F Ψ → DualMatrixNonneg E (Ψ.map (dualMap φ))) ↔
      ∀ M : CStarMatrix p p E, 0 ≤ M.map E.subtype → 0 ≤ (M.map φ).map F.subtype := by
  classical
  refine ⟨fun h M hM ↦ ?_, fun h Ψ hΨ ↦ ?_⟩
  · rw [cstarMatrix_nonneg_iff_forall_cp_card F]
    intro Φ hΦ
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    let Φw := compressMatrixMap Φ w
    let Ψw : CStarMatrix p p (F →ₗ[ℂ] ℂ) := (dualEvalEquiv F p).symm Φw
    have hΨw_nn : DualMatrixNonneg F Ψw := by
      rw [dualMatrixNonneg_iff]
      intro m N hN
      have heq : dualEvalMap Ψw = Φw := (dualEvalEquiv F p).apply_symm_apply Φw
      rw [heq]
      exact compressMatrixMap_cp Φ w hΦ m N hN
    have hpairw := (dualMatrixNonneg_iff_forall_matrix_nonneg E _).mp (h Ψw hΨw_nn) M hM
    have hquad_eq := compressMatrixMap_quad_eq_pair (Φ.comp φ) w M (Ψw.map (dualMap φ))
      fun i j x ↦ rfl
    have hmap_eq : M.map (Φ.comp φ) = (M.map φ).map Φ := by ext i j r s; rfl
    rw [hmap_eq] at hquad_eq
    exact hquad_eq.symm ▸ hpairw
  · rw [dualMatrixNonneg_iff_forall_matrix_nonneg]
    intro M hM
    have hpair := (dualMatrixNonneg_iff_forall_matrix_nonneg F Ψ).mp hΨ (M.map φ) (h M hM)
    simpa [CStarMatrix.map_apply, dualMap_apply] using hpair

/-- Adjoint duality for `k`-positivity: `φ^d` preserves `k`-matrix dual positivity iff `φ` is
`k`-positive. -/
theorem isKPositive_dualMap_iff (k : ℕ) {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) :
    (∀ Ψ : CStarMatrix (Fin k) (Fin k) (F →ₗ[ℂ] ℂ),
      DualMatrixNonneg F Ψ → DualMatrixNonneg E (Ψ.map (dualMap φ))) ↔ IsKPositive k φ :=
  isPPositive_dualMap_iff φ

/-- Adjoint duality for complete positivity: `φ` is completely positive iff `φ^d` preserves
`DualMatrixNonneg` at every matrix size `k : ℕ`. -/
theorem isCompletelyPositive_iff_dualMap {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    (φ : E →ₗ[ℂ] F) :
    IsCompletelyPositive φ ↔
      ∀ (k : ℕ) (Ψ : CStarMatrix (Fin k) (Fin k) (F →ₗ[ℂ] ℂ)),
        DualMatrixNonneg F Ψ → DualMatrixNonneg E (Ψ.map (dualMap φ)) := by
  simp only [isCompletelyPositive_iff_forall_isKPositive, ← isKPositive_dualMap_iff]

private lemma dualMatrixNonneg_reindex_iff {E : OperatorSubsystem A} {p q : Type*} [Fintype p]
    [Fintype q] (e : p ≃ q) (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)) :
    DualMatrixNonneg E Φ ↔
      DualMatrixNonneg E (CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm Φ)
        e.symm e.symm)) := by
  classical
  let Ψ := CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm Φ) e.symm e.symm)
  change DualMatrixNonneg E Φ ↔ DualMatrixNonneg E Ψ
  rw [dualMatrixNonneg_iff_forall_matrix_nonneg, dualMatrixNonneg_iff_forall_matrix_nonneg]
  refine ⟨fun h M hM ↦ ?_, fun h N hN ↦ ?_⟩
  · let N : CStarMatrix p p E :=
      CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm M) e e)
    have hN_coe : N.map E.subtype = (CStarMatrix.reindexₐ ℂ A e).symm (M.map E.subtype) := by
      ext i j; rfl
    have hN_nn : 0 ≤ N.map E.subtype :=
      hN_coe ▸ map_nonneg (CStarMatrix.reindexₐ ℂ A e).symm hM
    have hpair := h N hN_nn
    have hsum : ∑ i : q, ∑ j : q, Ψ i j (M i j) = ∑ a : p, ∑ b : p, Φ a b (N a b) := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Ψ, N]
    rwa [hsum]
  · let M : CStarMatrix q q E :=
      CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm N) e.symm e.symm)
    have hM_coe : M.map E.subtype = CStarMatrix.reindexₐ ℂ A e (N.map E.subtype) := by
      ext i j; rfl
    have hM_nn : 0 ≤ M.map E.subtype :=
      hM_coe ▸ map_nonneg (CStarMatrix.reindexₐ ℂ A e) hN
    have hpair := h M hM_nn
    have hsum : ∑ i : q, ∑ j : q, Ψ i j (M i j) = ∑ a : p, ∑ b : p, Φ a b (N a b) := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Ψ, M]
    rwa [← hsum]

/-- **Double duality complete order isomorphism**: if `pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ)` is a complete
order isomorphism (`0 ≤ M.map E'.subtype ↔ DualMatrixNonneg E (M.map pair)`), then
`dualPair E E' pair : E →ₗ[ℂ] (E' →ₗ[ℂ] ℂ)` is also a complete order isomorphism. -/
theorem dualMatrixNonneg_dualPair_iff {E : OperatorSubsystem A} {E' : OperatorSubsystem B}
    (pair : E' ≃ₗ[ℂ] (E →ₗ[ℂ] ℂ))
    (hpair : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E'),
      0 ≤ M.map E'.subtype ↔ DualMatrixNonneg E (M.map pair))
    {p : Type*} [Fintype p] (N : CStarMatrix p p E) :
    0 ≤ N.map E.subtype ↔ DualMatrixNonneg E' (N.map (dualPair E E' pair)) := by
  classical
  have hpair_p : ∀ M : CStarMatrix p p E',
      0 ≤ M.map E'.subtype ↔ DualMatrixNonneg E (M.map pair) := fun M ↦ by
    let e : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
    let M' : CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) E' :=
      CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm M) e.symm e.symm)
    have hM' : M'.map E'.subtype =
        (CStarMatrix.reindexₐ ℂ B e).toNonUnitalStarAlgHom (M.map E'.subtype) := by ext i j; rfl
    have hpos_iff : 0 ≤ M.map E'.subtype ↔ 0 ≤ M'.map E'.subtype := by
      rw [hM']
      simpa only [map_zero] using
        (NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.reindexₐ ℂ B e).toNonUnitalStarAlgHom
          (CStarMatrix.reindexₐ ℂ B e).injective (x := 0) (y := M.map E'.subtype)).symm
    have hM'_pair : M'.map pair =
        CStarMatrix.ofMatrix (Matrix.submatrix (CStarMatrix.ofMatrix.symm (M.map pair))
          e.symm e.symm) := by
      ext i j x; rfl
    have hdual_iff : DualMatrixNonneg E (M.map pair) ↔ DualMatrixNonneg E (M'.map pair) :=
      hM'_pair ▸ dualMatrixNonneg_reindex_iff e (M.map pair)
    rw [hpos_iff, hdual_iff, hpair (Fintype.card p) M']
  refine ⟨fun hN ↦ ?_, fun hdual ↦ ?_⟩
  · rw [dualMatrixNonneg_iff_forall_matrix_nonneg]
    intro M hM
    have hM_dual := (hpair_p M).mp hM
    have hsum := (dualMatrixNonneg_iff_forall_matrix_nonneg E (M.map pair)).mp hM_dual N hN
    simpa [CStarMatrix.map_apply, dualPair_apply] using hsum
  · rw [cstarMatrix_nonneg_iff_forall_cp_card E N]
    intro Φ hΦ
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    let Φw := compressMatrixMap Φ w
    let Ψ : CStarMatrix p p (E →ₗ[ℂ] ℂ) := (dualEvalEquiv E p).symm Φw
    have hΨ_nn : DualMatrixNonneg E Ψ := by
      rw [dualMatrixNonneg_iff]
      intro m K hK
      have heq : dualEvalMap Ψ = Φw := (dualEvalEquiv E p).apply_symm_apply Φw
      rw [heq]
      exact compressMatrixMap_cp Φ w hΦ m K hK
    let M : CStarMatrix p p E' := Ψ.map pair.symm
    have hM_pair : M.map pair = Ψ := by
      ext i j x; simp [M]
    have hM_nn : 0 ≤ M.map E'.subtype := (hpair_p M).mpr (hM_pair.symm ▸ hΨ_nn)
    have hsum := (dualMatrixNonneg_iff_forall_matrix_nonneg E' _).mp hdual M hM_nn
    have hquad_eq := compressMatrixMap_quad_eq_pair Φ w N Ψ fun i j x ↦ by
      simp [Ψ, Φw]
    have hpair_eq : ∑ i : p, ∑ j : p, Ψ i j (N i j) =
        ∑ i : p, ∑ j : p, (N.map (dualPair E E' pair) i j) (M i j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hM_ij : pair (M i j) = Ψ i j := by
        simpa [CStarMatrix.map_apply] using
          congrArg (fun Z : CStarMatrix p p (E →ₗ[ℂ] ℂ) ↦ Z i j) hM_pair
      rw [CStarMatrix.map_apply, dualPair_apply, hM_ij]
    exact hquad_eq.symm ▸ (hpair_eq.symm ▸ hsum)

end AdjointOrderTwo

/-! ### 3. Faithful States and Archimedean Dual Order Units -/

section FaithfulStateDef
variable {A : Type u} [CStarAlgebra A] [PartialOrder A]

/-- A functional `ω : E →ₗ[ℂ] ℂ` is a **faithful state** if it is positive, unital (`ω 1 = 1`),
and satisfies `0 ≤ (x : A) → ω x = 0 → x = 0`. -/
@[expose] def IsFaithfulState (E : OperatorSubsystem A) (ω : E →ₗ[ℂ] ℂ) : Prop :=
  (∀ x : E, 0 ≤ (x : A) → 0 ≤ ω x) ∧ ω 1 = 1 ∧ ∀ x : E, 0 ≤ (x : A) → ω x = 0 → x = 0

theorem isFaithfulState_def (E : OperatorSubsystem A) (ω : E →ₗ[ℂ] ℂ) :
    IsFaithfulState E ω =
      ((∀ x : E, 0 ≤ (x : A) → 0 ≤ ω x) ∧ ω 1 = 1 ∧
        ∀ x : E, 0 ≤ (x : A) → ω x = 0 → x = 0) := rfl

@[simp, grind =] theorem isFaithfulState_iff {E : OperatorSubsystem A} {ω : E →ₗ[ℂ] ℂ} :
    IsFaithfulState E ω ↔
      (∀ x : E, 0 ≤ (x : A) → 0 ≤ ω x) ∧ ω 1 = 1 ∧
        ∀ x : E, 0 ≤ (x : A) → ω x = 0 → x = 0 := Iff.rfl

private def posNullSubmodule (E : OperatorSubsystem A) (ω : E →ₗ[ℂ] ℂ) : Submodule ℝ E :=
  Submodule.span ℝ {x : E | 0 ≤ (x : A) ∧ ω x = 0}

private lemma apply_eq_zero_of_mem_posNullSubmodule {E : OperatorSubsystem A} (ω : E →ₗ[ℂ] ℂ)
    {z : E} (hz : z ∈ posNullSubmodule E ω) : ω z = 0 := by
  refine Submodule.span_induction (p := fun z _ ↦ ω z = 0) ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [← Complex.coe_smul, map_smul, ha, smul_zero]) hz
  rintro _ ⟨_, h0⟩; exact h0

private lemma posNullSubmodule_add_le {E : OperatorSubsystem A} {ω ψ : E →ₗ[ℂ] ℂ}
    (hω : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ω x) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x) :
    posNullSubmodule E (ω + ψ) ≤ posNullSubmodule E ω := by
  refine Submodule.span_le.mpr fun x ⟨hx, hsum⟩ ↦ ?_
  have hωx : 0 ≤ ω x := hω x hx
  have hψx : 0 ≤ ψ x := hψ x hx
  have hsum' : ω x + ψ x = 0 := hsum
  have hre : (ω x).re + (ψ x).re = 0 := by
    simpa [Complex.add_re] using congrArg Complex.re hsum'
  have hω0 : ω x = 0 := by
    obtain ⟨hωre, hωim⟩ := Complex.nonneg_iff.mp hωx
    obtain ⟨hψre, _⟩ := Complex.nonneg_iff.mp hψx
    have hre0 : (ω x).re = 0 := by linarith
    exact Complex.ext (by simpa using hre0) hωim.symm
  exact Submodule.subset_span ⟨hx, hω0⟩

end FaithfulStateDef

section FaithfulStateAndOrderUnit
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every finite-dimensional operator subsystem inside a nontrivial unital C⋆-algebra admits a
faithful state. -/
theorem exists_faithfulState [Nontrivial A] (E : OperatorSubsystem A) [FiniteDimensional ℂ E] :
    ∃ ω : E →ₗ[ℂ] ℂ, IsFaithfulState E ω := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hstep : ∀ (n : ℕ) (ω : E →ₗ[ℂ] ℂ),
      (∀ x : E, 0 ≤ (x : A) → 0 ≤ ω x) →
      Module.finrank ℝ (posNullSubmodule E ω) ≤ n →
      ∃ ω₀ : E →ₗ[ℂ] ℂ, (∀ x : E, 0 ≤ (x : A) → 0 ≤ ω₀ x) ∧
        ∀ x : E, 0 ≤ (x : A) → ω₀ x = 0 → x = 0 := by
    intro n
    induction n with
    | zero =>
      intro ω hω hn
      have hbot : posNullSubmodule E ω = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      refine ⟨ω, hω, fun x hx hωx ↦ ?_⟩
      have hx_mem : x ∈ posNullSubmodule E ω := Submodule.subset_span ⟨hx, hωx⟩
      rwa [hbot, Submodule.mem_bot] at hx_mem
    | succ n ih =>
      intro ω hω hn
      by_cases hbot : posNullSubmodule E ω = ⊥
      · refine ⟨ω, hω, fun x hx hωx ↦ ?_⟩
        have hx_mem : x ∈ posNullSubmodule E ω := Submodule.subset_span ⟨hx, hωx⟩
        rwa [hbot, Submodule.mem_bot] at hx_mem
      · have hex : ∃ x₀ : E, 0 ≤ (x₀ : A) ∧ ω x₀ = 0 ∧ x₀ ≠ 0 := by
          by_contra hnone
          push Not at hnone
          have hsub : {x : E | 0 ≤ (x : A) ∧ ω x = 0} ⊆ {0} := fun x ⟨hx, hx0⟩ ↦
            hnone x hx hx0
          have hle : posNullSubmodule E ω ≤ ⊥ :=
            Submodule.span_le.mpr
              (hsub.trans (Set.singleton_subset_iff.mpr ((Submodule.mem_bot ℝ).mpr rfl)))
          exact hbot (le_antisymm hle bot_le)
        obtain ⟨x₀, hx₀_nn, hx₀_0, hx₀_ne⟩ := hex
        have hnot_neg : ¬ (0 ≤ (-x₀ : A)) := fun hneg ↦
          hx₀_ne (Subtype.ext (le_antisymm (neg_nonneg.mp hneg) hx₀_nn))
        change ¬ (0 ≤ ((-x₀ : E) : A)) at hnot_neg
        rw [nonneg_iff_forall_positive_functional E (-x₀)] at hnot_neg
        push Not at hnot_neg
        obtain ⟨ψ, hψ, hψ_not⟩ := hnot_neg
        have hψ_ne0 : ψ x₀ ≠ 0 := fun h0 ↦
          hψ_not (by rw [map_neg, h0, neg_zero])
        have hx₀_not : x₀ ∉ posNullSubmodule E (ω + ψ) := fun hmem ↦ by
          have h0 := apply_eq_zero_of_mem_posNullSubmodule (ω + ψ) hmem
          change ω x₀ + ψ x₀ = 0 at h0
          rw [hx₀_0, zero_add] at h0
          exact hψ_ne0 h0
        have hlt : posNullSubmodule E (ω + ψ) < posNullSubmodule E ω :=
          lt_of_le_of_ne (posNullSubmodule_add_le hω hψ) fun heq ↦
            hx₀_not (heq ▸ Submodule.subset_span ⟨hx₀_nn, hx₀_0⟩)
        have hfin_lt : Module.finrank ℝ (posNullSubmodule E (ω + ψ)) <
            Module.finrank ℝ (posNullSubmodule E ω) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        exact ih (ω + ψ) (fun x hx ↦ add_nonneg (hω x hx) (hψ x hx))
          (Nat.le_of_lt_succ (lt_of_lt_of_le hfin_lt hn))
  obtain ⟨φ₀, hφ₀⟩ := E.stateSpace_nonempty
  let ωInit : E →ₗ[ℂ] ℂ := (WeakDual.toStrongDual φ₀).toLinearMap
  have hωInit : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ωInit x := hφ₀.2
  obtain ⟨ω₀, hω₀_pos, hω₀_faith⟩ :=
    hstep (Module.finrank ℝ (posNullSubmodule E ωInit)) ωInit hωInit le_rfl
  have h1_ne : (1 : E) ≠ 0 := fun h1 ↦
    one_ne_zero (congrArg E.subtype h1)
  have hω₀1_ne : ω₀ 1 ≠ 0 := fun h0 ↦ h1_ne (hω₀_faith 1 zero_le_one h0)
  have hω₀1_nn : 0 ≤ ω₀ 1 := hω₀_pos 1 zero_le_one
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hω₀1_nn
  have hre_pos : 0 < (ω₀ 1).re := lt_of_le_of_ne hre fun h0 ↦
    hω₀1_ne (Complex.ext h0.symm him.symm)
  let c : ℝ := (ω₀ 1).re⁻¹
  refine ⟨c • ω₀, fun x hx ↦ ?_, ?_, fun x hx hcx ↦ ?_⟩
  · change 0 ≤ (c : ℂ) * ω₀ x
    exact mul_nonneg (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hre_pos.le)) (hω₀_pos x hx)
  · change (c : ℂ) * ω₀ 1 = 1
    rw [show ω₀ 1 = ((ω₀ 1).re : ℂ) from Complex.ext rfl him.symm, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hre_pos.ne', Complex.ofReal_one]
  · change (c : ℂ) * ω₀ x = 0 at hcx
    have h0 : ω₀ x = 0 := (mul_eq_zero.mp hcx).resolve_left
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero hre_pos.ne'))
    exact hω₀_faith x hx h0

/-- **Archimedean property on the dual**: if `ε • diag(ω) + Φ` is dual-positive for every
`ε > 0`, then `Φ` is dual-positive. -/
theorem dualMatrixNonneg_archimedean {E : OperatorSubsystem A} {p : Type*} [Fintype p]
    [DecidableEq p] (ω : E →ₗ[ℂ] ℂ) (Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ))
    (h : ∀ ε : ℝ, 0 < ε →
      DualMatrixNonneg E
        (ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ ω) + Φ)) :
    DualMatrixNonneg E Φ := by
  rw [dualMatrixNonneg_iff_forall_matrix_nonneg]
  intro M hM
  let z : ℂ := ∑ i : p, ω (M i i)
  let s : ℂ := ∑ i : p, ∑ j : p, Φ i j (M i j)
  have hseq (n : ℕ) : 0 ≤ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z + s := by
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hpair := (dualMatrixNonneg_iff_forall_matrix_nonneg E _).mp (h _ hε) M hM
    have heq : ∑ i : p, ∑ j : p,
        ((((n : ℝ) + 1)⁻¹) • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ ω) + Φ) i j
          (M i j) =
        ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z + s := by
      simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul, Finset.sum_add_distrib]
      congr 1
      calc ∑ i : p, ∑ j : p,
            ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Matrix.diagonal (fun _ : p ↦ ω) i j (M i j)
          = ∑ i : p, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ω (M i i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · intro hi; exact absurd (Finset.mem_univ i) hi
        _ = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z := by rw [← Finset.mul_sum]
    rwa [heq] at hpair
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z + s)
      Filter.atTop (𝓝 s) := by
    simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul, zero_add] using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul
        (tendsto_const_nhds (x := z))).add (tendsto_const_nhds (x := s))
  exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)

private lemma continuous_finset_sum' {ι α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma diag_nonneg_of_cstarMatrix_nonneg {p : Type*} [Fintype p]
    {M : CStarMatrix p p A} (hM : 0 ≤ M) (i : p) : 0 ≤ M i i := by
  classical
  have h := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun k ↦ if k = i then (1 : A) else 0)
  have h0 : (∑ a : p, ∑ b : p,
      star (if a = i then (1 : A) else 0) * M a b * (if b = i then (1 : A) else 0)) = M i i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro a _ ha; simp [ha]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [h0] at h

/-- **Archimedean order unit property on `E^d`**: for finite-dimensional `E`, any faithful state
`ω` serves as an order unit for self-adjoint `p × p` dual matrices `Φ`. -/
theorem exists_pos_smul_add_dualMatrixNonneg_of_isFaithfulState {E : OperatorSubsystem A}
    [FiniteDimensional ℂ E] {ω : E →ₗ[ℂ] ℂ} (hω : IsFaithfulState E ω)
    {p : Type*} [Fintype p] [DecidableEq p] {Φ : CStarMatrix p p (E →ₗ[ℂ] ℂ)}
    (hΦ_sa : ∀ i j : p, Φ j i = dualStar E (Φ i j)) :
    ∃ t : ℝ, 0 < t ∧
      DualMatrixNonneg E (t • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ ω) + Φ) := by
  by_cases hemp : IsEmpty p
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [dualMatrixNonneg_iff_forall_matrix_nonneg]
    intro M _
    simp
  rw [not_isEmpty_iff] at hemp
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hω_cont : Continuous (fun x : E ↦ (ω x).re) :=
    Complex.continuous_re.comp
      ((LinearMap.mkContinuous ω 1 fun x ↦ by
        have hb := norm_apply_le_re_map_one_mul_norm hω.1 x
        rwa [hω.2.1, Complex.one_re] at hb).continuous)
  let U : Set E := {x : E | 0 ≤ (x : A) ∧ ‖x‖ = 1}
  have hU_cpct : IsCompact U := by
    have hpos_closed : IsClosed {x : E | 0 ≤ (x : A)} :=
      CStarAlgebra.isClosed_nonneg.preimage E.subtypeCLM.continuous
    have hsph_cpct : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hU_eq : U = Metric.sphere (0 : E) 1 ∩ {x : E | 0 ≤ (x : A)} := by
      ext x; simp [U, and_comm]
    rw [hU_eq]
    exact hsph_cpct.inter_right hpos_closed
  have hm0 : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x : E, 0 ≤ (x : A) → m₀ * ‖x‖ ≤ (ω x).re := by
    by_cases hUne : U.Nonempty
    · obtain ⟨x₀, hx₀U, hx₀_min⟩ := hU_cpct.exists_isMinOn hUne hω_cont.continuousOn
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
        have hnorm : ‖x₀‖ = 1 := hx₀U.2
        rw [h0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hx₀_ω_ne : ω x₀ ≠ 0 := fun h0 ↦ hx₀_ne (hω.2.2 x₀ hx₀U.1 h0)
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hω.1 x₀ hx₀U.1)
      have hm_pos : 0 < (ω x₀).re := lt_of_le_of_ne hre fun h0 ↦
        hx₀_ω_ne (Complex.ext h0.symm him.symm)
      refine ⟨(ω x₀).re, hm_pos, fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
        have huU : u ∈ U := by
          refine ⟨?_, ?_⟩
          · change 0 ≤ ((‖x‖⁻¹ : ℝ) : ℂ) • (x : A)
            rw [Complex.coe_smul]
            exact smul_nonneg (inv_nonneg.mpr hnorm_pos.le) hx
          · change ‖(‖x‖⁻¹ : ℝ) • x‖ = 1
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
              inv_mul_cancel₀ hnorm_pos.ne']
        have hmin := hx₀_min huU
        change (ω x₀).re ≤ (ω (((‖x‖⁻¹ : ℝ) : ℂ) • x)).re at hmin
        rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hmin
        calc (ω x₀).re * ‖x‖ ≤ (‖x‖⁻¹ * (ω x).re) * ‖x‖ :=
              mul_le_mul_of_nonneg_right hmin hnorm_pos.le
          _ = (ω x).re := by field_simp [hnorm_pos.ne']
    · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0]
      · exfalso; apply hUne
        have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
        · change 0 ≤ ((‖x‖⁻¹ : ℝ) : ℂ) • (x : A)
          rw [Complex.coe_smul]
          exact smul_nonneg (inv_nonneg.mpr hnorm_pos.le) hx
        · change ‖(‖x‖⁻¹ : ℝ) • x‖ = 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨m₀, hm₀_pos, hm₀_le⟩ := hm0
  let S : Set (p → p → E) :=
    {M : p → p → E | 0 ≤ (CStarMatrix.ofMatrix M).map E.subtype ∧ ∑ i : p, (ω (M i i)).re = 1}
  have hS_closed : IsClosed S := by
    have hcont_map : Continuous (fun M : p → p → E ↦ (CStarMatrix.ofMatrix M).map E.subtype) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        E.subtypeCLM.continuous.comp ((continuous_apply j).comp (continuous_apply i))
    have hcont_tr : Continuous (fun M : p → p → E ↦ ∑ i : p, (ω (M i i)).re) :=
      continuous_finset_sum' Finset.univ fun i _ ↦
        hω_cont.comp ((continuous_apply i).comp (continuous_apply i))
    have hS_eq : S = {M : p → p → E | 0 ≤ (CStarMatrix.ofMatrix M).map E.subtype} ∩
        {M : p → p → E | ∑ i : p, (ω (M i i)).re = 1} := by ext M; rfl
    rw [hS_eq]
    exact (CStarAlgebra.isClosed_nonneg.preimage hcont_map).inter
      (isClosed_eq hcont_tr continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : p → p → E)).mpr ⟨m₀⁻¹, fun M hM ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiag_le : ∀ i : p, ‖(CStarMatrix.ofMatrix M).map E.subtype i i‖ ≤ m₀⁻¹ := fun i ↦ by
      have hMi : 0 ≤ (M i i : A) := diag_nonneg_of_cstarMatrix_nonneg hM.1 i
      have hterm_le : (ω (M i i)).re ≤ ∑ k : p, (ω (M k k)).re :=
        Finset.single_le_sum (fun k _ ↦
          (Complex.nonneg_iff.mp (hω.1 (M k k) (diag_nonneg_of_cstarMatrix_nonneg hM.1 k))).1)
          (Finset.mem_univ i)
      rw [hM.2] at hterm_le
      have hm := hm₀_le (M i i) hMi
      change ‖(M i i : A)‖ ≤ m₀⁻¹
      rw [E.norm_coe]
      calc ‖M i i‖ = m₀⁻¹ * (m₀ * ‖M i i‖) := by field_simp [hm₀_pos.ne']
        _ ≤ m₀⁻¹ * (ω (M i i)).re := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hm₀_pos.le)
        _ ≤ m₀⁻¹ * 1 := mul_le_mul_of_nonneg_left hterm_le (inv_nonneg.mpr hm₀_pos.le)
        _ = m₀⁻¹ := mul_one _
    have hentry_le : ∀ i j : p, ‖M i j‖ ≤ m₀⁻¹ := fun i j ↦ by
      rw [← E.norm_coe]
      exact norm_entry_le_of_cstarMatrix_nonneg hM.1 (inv_nonneg.mpr hm₀_pos.le) hdiag_le i j
    rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hm₀_pos.le)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hm₀_pos.le)]
    intro j
    exact hentry_le i j
  have hS_cpct : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  let f : (p → p → E) → ℝ := fun M ↦ (∑ i : p, ∑ j : p, Φ i j (M i j)).re
  have hf_cont : Continuous f := by
    refine Complex.continuous_re.comp <| continuous_finset_sum' Finset.univ fun i _ ↦
      continuous_finset_sum' Finset.univ fun j _ ↦ ?_
    have hcont_ij : Continuous (Φ i j : E → ℂ) :=
      (LinearMap.toContinuousLinearMap (Φ i j)).continuous
    exact hcont_ij.comp ((continuous_apply j).comp (continuous_apply i))
  have ht_bound : ∃ t : ℝ, 0 < t ∧ ∀ M ∈ S, 0 ≤ t + f M := by
    by_cases hSne : S.Nonempty
    · obtain ⟨M₀, -, hM₀_min⟩ := hS_cpct.exists_isMinOn hSne hf_cont.continuousOn
      let t : ℝ := max 1 (1 - f M₀)
      refine ⟨t, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun M hM ↦ ?_⟩
      have h1 : f M₀ ≤ f M := hM₀_min hM
      have h2 : 1 - f M₀ ≤ t := le_max_right _ _
      linarith
    · exact ⟨1, zero_lt_one, fun M hM ↦ absurd ⟨M, hM⟩ hSne⟩
  obtain ⟨t, ht_pos, ht_ge⟩ := ht_bound
  refine ⟨t, ht_pos, ?_⟩
  rw [dualMatrixNonneg_iff_forall_matrix_nonneg]
  intro M hM
  let matFun : CStarMatrix p p E → (p → p → E) := fun K i j ↦ K i j
  have him_sum : (∑ i : p, ∑ j : p, Φ i j (M i j)).im = 0 := by
    have hM_sa : IsSelfAdjoint (M.map E.subtype) := .of_nonneg hM
    have hM_star (i j : p) : M j i = star (M i j) := Subtype.ext <| by
      have h := congrArg (fun Z : CStarMatrix p p A ↦ Z j i) hM_sa.star_eq
      simpa [CStarMatrix.star_apply] using h.symm
    have hconj : starRingEnd ℂ (∑ i : p, ∑ j : p, Φ i j (M i j)) =
        ∑ i : p, ∑ j : p, Φ i j (M i j) := by
      rw [map_sum]
      simp_rw [map_sum]
      calc ∑ i : p, ∑ j : p, starRingEnd ℂ (Φ i j (M i j))
          = ∑ i : p, ∑ j : p, dualStar E (Φ i j) (star (M i j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [dualStar_apply, star_star]; rfl
        _ = ∑ i : p, ∑ j : p, Φ j i (M j i) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← hΦ_sa i j, ← hM_star i j]
        _ = ∑ i : p, ∑ j : p, Φ i j (M i j) := Finset.sum_comm
    exact Complex.conj_eq_iff_im.mp hconj
  have hω_diag (i : p) : 0 ≤ ω (M i i) :=
    hω.1 (M i i) (diag_nonneg_of_cstarMatrix_nonneg hM i)
  let tr : ℝ := ∑ i : p, (ω (M i i)).re
  have htr_nonneg : 0 ≤ tr :=
    Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hω_diag i)).1
  have him_tr_set (s : Finset p) : (∑ i ∈ s, ω (M i i)).im = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Complex.add_im, (Complex.nonneg_iff.mp (hω_diag i)).2.symm,
        ih, zero_add]
  have hpair_eq : ∑ i : p, ∑ j : p,
      (t • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ ω) + Φ) i j (M i j) =
      ((t * tr + f (matFun M) : ℝ) : ℂ) := by
    have hdiag : ∑ i : p, ∑ j : p,
        (t • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ ω)) i j (M i j) =
        ((t * tr : ℝ) : ℂ) := by
      calc ∑ i : p, ∑ j : p,
            (t • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ ω)) i j (M i j)
          = ∑ i : p, (t : ℂ) * ω (M i i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp [Complex.real_smul]
              · intro j _ hj; simp [Ne.symm hj]
              · intro hi; exact absurd (Finset.mem_univ i) hi
        _ = (t : ℂ) * ∑ i : p, ω (M i i) := by rw [← Finset.mul_sum]
        _ = ((t * tr : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]; congr 1
              exact Complex.ext (by simp [tr]) (by simp [him_tr_set Finset.univ])
    have hΦ_eq : ∑ i : p, ∑ j : p, Φ i j (M i j) = ((f (matFun M) : ℝ) : ℂ) :=
      Complex.ext rfl him_sum
    simp only [CStarMatrix.add_apply, LinearMap.add_apply, Finset.sum_add_distrib, hdiag, hΦ_eq,
      Complex.ofReal_add]
  rw [hpair_eq]
  refine Complex.nonneg_iff.mpr ⟨?_, (Complex.ofReal_im _).symm⟩
  rcases eq_or_lt_of_le htr_nonneg with htr0 | htr_pos
  · have hdiag0 : ∀ i : p, (M.map E.subtype i i : A) = 0 := fun i ↦ by
      have hre0 : (ω (M i i)).re = 0 := by
        have hle := Finset.single_le_sum (fun k _ ↦
          (Complex.nonneg_iff.mp (hω_diag k)).1) (Finset.mem_univ i)
        have h0re := (Complex.nonneg_iff.mp (hω_diag i)).1
        change (ω (M i i)).re ≤ tr at hle
        linarith
      have hω0 : ω (M i i) = 0 := Complex.ext hre0 (Complex.nonneg_iff.mp (hω_diag i)).2.symm
      exact congrArg E.subtype (hω.2.2 (M i i) (diag_nonneg_of_cstarMatrix_nonneg hM i) hω0)
    have hM0 : M = 0 := by
      ext i j
      have hle : ‖(M.map E.subtype i j : A)‖ ≤ 0 :=
        norm_entry_le_of_cstarMatrix_nonneg hM le_rfl (fun k ↦ by rw [hdiag0 k, norm_zero]) i j
      simpa using norm_le_zero_iff.mp hle
    simp [← htr0, hM0, f, matFun]
  · let N : p → p → E := (tr⁻¹ : ℝ) • matFun M
    have hN_mem : N ∈ S := by
      refine ⟨?_, ?_⟩
      · have heq : (CStarMatrix.ofMatrix N).map E.subtype = (tr⁻¹ : ℝ) • (M.map E.subtype) := by
          ext i j
          change (E.subtype (N i j) : A) = (tr⁻¹ : ℝ) • (E.subtype (M i j) : A)
          rfl
        rw [heq]
        exact smul_nonneg (inv_nonneg.mpr htr_pos.le) hM
      · change ∑ i : p, (ω ((tr⁻¹ : ℝ) • M i i)).re = 1
        simp only [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← Finset.mul_sum]
        exact inv_mul_cancel₀ htr_pos.ne'
    have hN_ge := ht_ge N hN_mem
    have hfN : f N = tr⁻¹ * f (matFun M) := by
      dsimp only [f, N, matFun]
      simp only [Pi.smul_apply, ← Complex.coe_smul, map_smul, smul_eq_mul,
        ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    rw [hfN] at hN_ge
    have hmul := mul_le_mul_of_nonneg_left hN_ge htr_pos.le
    calc 0 = tr * 0 := (mul_zero tr).symm
      _ ≤ tr * (t + tr⁻¹ * f (matFun M)) := hmul
      _ = t * tr + f (matFun M) := by field_simp [htr_pos.ne']

end FaithfulStateAndOrderUnit

/-! ### 4. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Base-case witness: the normalized trace `(2⁻¹) • (M 0 0 + M 1 1)` is a faithful state on
`⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ)`. -/
theorem isFaithfulState_normalizedTrace_fin_two :
    IsFaithfulState (⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ))
      { toFun := fun M ↦ ((2 : ℝ)⁻¹ : ℂ) * (M.1 0 0 + M.1 1 1)
        map_add' := fun M N ↦ by
          change ((2 : ℝ)⁻¹ : ℂ) * ((M.1 0 0 + N.1 0 0) + (M.1 1 1 + N.1 1 1)) = _
          ring
        map_smul' := fun c M ↦ by
          change ((2 : ℝ)⁻¹ : ℂ) * (c * M.1 0 0 + c * M.1 1 1) = _
          simp only [RingHom.id_apply, smul_eq_mul]; ring } := by
  refine ⟨fun M hM ↦ ?_, ?_, fun M hM h0 ↦ ?_⟩
  · refine mul_nonneg (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)
      (add_nonneg (diag_nonneg_of_cstarMatrix_nonneg hM 0)
        (diag_nonneg_of_cstarMatrix_nonneg hM 1))
  · change ((2 : ℝ)⁻¹ : ℂ) * (1 + 1) = 1
    norm_num
  · change ((2 : ℝ)⁻¹ : ℂ) * (M.1 0 0 + M.1 1 1) = 0 at h0
    have hsum0 : M.1 0 0 + M.1 1 1 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))
    have h00 : 0 ≤ M.1 0 0 := diag_nonneg_of_cstarMatrix_nonneg hM 0
    have h11 : 0 ≤ M.1 1 1 := diag_nonneg_of_cstarMatrix_nonneg hM 1
    obtain ⟨h0re, h0im⟩ := Complex.nonneg_iff.mp h00
    obtain ⟨h1re, h1im⟩ := Complex.nonneg_iff.mp h11
    have hre : (M.1 0 0).re + (M.1 1 1).re = 0 := by
      simpa [Complex.add_re] using congrArg Complex.re hsum0
    have h0re0 : (M.1 0 0).re = 0 := by linarith
    have h1re0 : (M.1 1 1).re = 0 := by linarith
    have hM00 : M.1 0 0 = 0 := Complex.ext (by simpa using h0re0) h0im.symm
    have hM11 : M.1 1 1 = 0 := Complex.ext (by simpa using h1re0) h1im.symm
    have hdiag : ∀ i : Fin 2, ‖M.1 i i‖ ≤ 0 := fun i ↦ by
      fin_cases i <;> simp [hM00, hM11]
    apply Subtype.ext
    ext i j
    exact norm_le_zero_iff.mp (norm_entry_le_of_cstarMatrix_nonneg (M := M.1) hM le_rfl hdiag i j)

/-- Negative witness: the `(0, 0)`-entry state on `M_2(ℂ)` is positive and unital, but not
faithful. -/
theorem not_isFaithfulState_eval_zero_zero_fin_two :
    ∃ φ : (⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ)) →ₗ[ℂ] ℂ,
      (∀ M : (⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ)),
        0 ≤ (M : CStarMatrix (Fin 2) (Fin 2) ℂ) → 0 ≤ φ M) ∧
        φ 1 = 1 ∧ ¬ IsFaithfulState _ φ := by
  let φ : (⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ)) →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ M.1 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨φ, fun M hM ↦ diag_nonneg_of_cstarMatrix_nonneg hM 0, rfl, fun hf ↦ ?_⟩
  let e11 : (⊤ : OperatorSubsystem (CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
    topEquiv _ (CStarMatrix.stdBasis 1 1)
  have hpos : 0 ≤ (e11 : CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    CStarMatrix.stdBasis_diag_nonneg (1 : Fin 2)
  have h0 : φ e11 = 0 := rfl
  have hzero : (e11 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 :=
    congrArg (⊤ : OperatorSubsystem _).subtype (hf.2.2 e11 hpos h0)
  have h1 : CStarMatrix.stdBasis (1 : Fin 2) (1 : Fin 2) 1 1 = (0 : CStarMatrix (Fin 2) (Fin 2) ℂ)
      1 1 := congrArg (fun M ↦ M 1 1) hzero
  simp at h1

end Witnesses

end OperatorSubsystem

end
