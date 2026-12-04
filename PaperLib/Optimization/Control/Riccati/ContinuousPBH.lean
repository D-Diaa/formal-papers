/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Basic.Complex.Basic

import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.FeedbackLinearization.Brunovsky
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Real Popov–Belevitch–Hautus Criteria for Continuous-Time Detectability and Stabilizability

This module establishes the real Popov–Belevitch–Hautus (PBH) spectral criteria characterizing
`Matrix.IsContinuousDetectable` and `Matrix.IsContinuousStabilizable` over $\mathbb{R}$, along
with block-matrix permanence results for Hurwitz-stable systems and concrete `Fin 2` witnesses:

1. **Real PBH criterion for `Matrix.IsContinuousDetectable`**:
   `Matrix.isContinuousDetectable_iff_pbh` shows that `(A, C)` is continuously detectable if and
   only if no nonzero complex eigenvector of `A` with right half-plane eigenvalue `0 ≤ z.re` lies
   in the kernel of `C`.
2. **Real PBH criterion for `Matrix.IsContinuousStabilizable`**:
   `Matrix.isContinuousStabilizable_iff_pbh` dualizes the test to left eigenvectors of `A` (right
   eigenvectors of `Aᵀ`) in the kernel of `Bᵀ`.
3. **Hurwitz block permanence**:
   If a partitioned matrix `Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` is Hurwitz stable, then both
   `(A₁₁, A₂₁)` and `(A₂₂, A₁₂)` are continuously detectable (`Matrix.IsHurwitzStable` block
   detectability lemmas), and dually `(A₁₁, A₁₂)` and `(A₂₂, A₂₁)` are continuously stabilizable.
4. **Concrete `Fin 2` witnesses**:
   Positive and negative `Fin 2` examples distinguishing detectability of unstable pairs from
   undetectable pairs.

## Main declarations

- `Matrix.isContinuousDetectable_iff_pbh`: real PBH criterion for `Matrix.IsContinuousDetectable`.
- `Matrix.isContinuousStabilizable_iff_pbh`: real PBH criterion for
  `Matrix.IsContinuousStabilizable`.
- `Matrix.IsHurwitzStable.isContinuousDetectable_fromBlocks₁₁`,
  `Matrix.IsHurwitzStable.isContinuousDetectable_fromBlocks₂₂`: detectability of diagonal blocks
  of a Hurwitz-stable partitioned matrix.
- `Matrix.IsHurwitzStable.isContinuousStabilizable_fromBlocks₁₁`,
  `Matrix.IsHurwitzStable.isContinuousStabilizable_fromBlocks₂₂`: stabilizability of diagonal
  blocks of a Hurwitz-stable partitioned matrix.
- `Matrix.exists_isContinuousDetectable_unstable_pbh_fin_two`,
  `Matrix.exists_not_isContinuousDetectable_pbh_fin_two`: `Fin 2` PBH detectability witnesses.
-/

public section

namespace Matrix

/-! ### 1. Real PBH Criterion for Continuous-Time Detectability -/

section ContinuousPBHDetectable

private lemma fromBlocks_zero₂₁_pow_mulVec {m₁ m₂ R : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [CommRing R] (M₁ : Matrix m₁ m₁ R) (M₂ : Matrix m₁ m₂ R)
    (M₃ : Matrix m₂ m₂ R) (k : ℕ) (w : m₁ ⊕ m₂ → R) :
    ∀ j : m₂, ((fromBlocks M₁ M₂ 0 M₃) ^ k *ᵥ w) (Sum.inr j) =
      ((M₃ ^ k) *ᵥ (w ∘ Sum.inr)) j := by
  induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j
    rw [pow_succ', ← mulVec_mulVec, fromBlocks_mulVec, pow_succ', ← mulVec_mulVec]
    simp only [Sum.elim_inr, zero_mulVec, zero_add]
    congr 1
    ext l
    exact ih l

private lemma fromBlocks_zero₂₁_pow_mulVec_inl {m₁ m₂ R : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [CommRing R] (M₁ : Matrix m₁ m₁ R) (M₂ : Matrix m₁ m₂ R)
    (M₃ : Matrix m₂ m₂ R) (k : ℕ) (x₁ : m₁ → R) :
    (fromBlocks M₁ M₂ 0 M₃) ^ k *ᵥ Sum.elim x₁ 0 = Sum.elim ((M₁ ^ k) *ᵥ x₁) 0 := by
  induction k with
  | zero => ext (i | j) <;> simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, fromBlocks_mulVec]
    ext (i | j)
    · simp [pow_succ', ← mulVec_mulVec]
    · simp

private lemma isHurwitzStable_conj_left {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℝ} (hP : IsUnit P.det) (hA : (P * A * P⁻¹).IsHurwitzStable) :
    A.IsHurwitzStable := by
  have hPinv : IsUnit P⁻¹.det := by
    have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hP
    exact isUnit_det_of_left_inverse hPPinv
  have hinv_inv : (P⁻¹)⁻¹ = P := by
    have h1 : P * P⁻¹ = 1 := mul_nonsing_inv P hP
    exact inv_eq_left_inv h1
  have heq : (P⁻¹)⁻¹ * A * P⁻¹ = P * A * P⁻¹ := by rw [hinv_inv]
  exact (isHurwitzStable_conj_iff hPinv.ne_zero).mp (heq ▸ hA)

private lemma isContinuousDetectable_of_pbh_fin {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {C : Matrix (Fin k) (Fin m) ℝ}
    (hpbh : ∀ (z : ℂ) (v : Fin m → ℂ), 0 ≤ z.re →
      (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0) :
    IsContinuousDetectable A C := by
  set r := observabilityRank A C
  have hr : r ≤ m := by simpa [r] using observabilityRank_le A C
  let e : Fin (m - r) ⊕ Fin r ≃ Fin m := kalmanBlockEquiv hr
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hA_blk, hC_blk⟩ :=
    exists_kalman_observable_decomposition A C
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  let Ablk : Matrix (Fin (m - r) ⊕ Fin r) (Fin (m - r) ⊕ Fin r) ℝ := fromBlocks M₁ M₂ 0 M₃
  let Cblk : Matrix (Fin k) (Fin (m - r) ⊕ Fin r) ℝ := fromCols 0 G₁
  have hA_eq : P * A * P⁻¹ = Ablk.submatrix e.symm e.symm := by
    have h := congrArg (fun M ↦ M.submatrix e.symm e.symm) hA_blk
    simpa [Ablk, e, submatrix_submatrix] using h
  have hC_eq : C * P⁻¹ = Cblk.submatrix id e.symm := by
    have h := congrArg (fun M ↦ M.submatrix id e.symm) hC_blk
    simpa [Cblk, e, submatrix_submatrix] using h
  have hA_conj : ∀ (t : ℕ) (w : Fin (m - r) ⊕ Fin r → ℝ),
      (A ^ t) *ᵥ (P⁻¹ *ᵥ (w ∘ e.symm)) = P⁻¹ *ᵥ ((Ablk ^ t *ᵥ w) ∘ e.symm) := by
    intro t
    induction t with
    | zero => intro w; simp
    | succ t ih =>
      intro w
      rw [pow_succ', ← mulVec_mulVec, ih, pow_succ', ← mulVec_mulVec]
      have hstep : A * P⁻¹ = P⁻¹ * (Ablk.submatrix e.symm e.symm) := by
        calc A * P⁻¹ = P⁻¹ * (P * A * P⁻¹) := by
                rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
          _ = P⁻¹ * (Ablk.submatrix e.symm e.symm) := by rw [hA_eq]
      rw [mulVec_mulVec, hstep, ← mulVec_mulVec]
      congr 1
      ext i
      simp only [Function.comp_apply, mulVec, dotProduct, submatrix_apply]
      exact Equiv.sum_comp e.symm (fun x ↦ Ablk (e.symm i) x * (Ablk ^ t *ᵥ w) x)
  have hC_conj : ∀ w : Fin (m - r) ⊕ Fin r → ℝ,
      C *ᵥ (P⁻¹ *ᵥ (w ∘ e.symm)) = Cblk *ᵥ w := fun w ↦ by
    rw [mulVec_mulVec, hC_eq]
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
    exact Equiv.sum_comp e.symm (fun x ↦ Cblk i x * w x)
  have hobs₃ : IsObservable M₃ G₁ := by
    let φ : (Fin (m - r) ⊕ Fin r → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun w ↦ P⁻¹ *ᵥ (w ∘ e.symm)
        invFun := fun v ↦ (P *ᵥ v) ∘ e
        map_add' := fun w₁ w₂ ↦ by
          change P⁻¹ *ᵥ ((w₁ ∘ e.symm) + (w₂ ∘ e.symm)) = _
          exact mulVec_add P⁻¹ _ _
        map_smul' := fun c w ↦ by
          change P⁻¹ *ᵥ (c • (w ∘ e.symm)) = _
          rw [mulVec_smul]; rfl
        left_inv := fun w ↦ by
          ext x
          simp only [Function.comp_apply, mulVec_mulVec, hPPinv, one_mulVec,
            Equiv.symm_apply_apply]
        right_inv := fun v ↦ by
          have hcomp : (fun i ↦ (P *ᵥ v) (e (e.symm i))) = P *ᵥ v := funext fun i ↦ by simp
          change P⁻¹ *ᵥ (fun i ↦ (P *ᵥ v) (e (e.symm i))) = v
          rw [hcomp, mulVec_mulVec, hPinvP, one_mulVec] }
    have hmapU : (unobservableSubmodule Ablk Cblk).map φ.toLinearMap =
        unobservableSubmodule A C := by
      ext v
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_unobservableSubmodule_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩ t
        rw [← mulVec_mulVec, show φ w = P⁻¹ *ᵥ (w ∘ e.symm) from rfl, hA_conj, hC_conj,
          mulVec_mulVec]
        exact hw t
      · intro hv
        refine ⟨φ.symm v, fun t ↦ ?_, φ.apply_symm_apply v⟩
        have hstep := hv t
        rw [← mulVec_mulVec, ← φ.apply_symm_apply v,
          show φ (φ.symm v) = P⁻¹ *ᵥ ((φ.symm v) ∘ e.symm) from rfl, hA_conj, hC_conj,
          mulVec_mulVec] at hstep
        exact hstep
    have hfinUblk : Module.finrank ℝ (unobservableSubmodule Ablk Cblk) = m - r := by
      rw [← φ.finrank_map_eq, hmapU]
      simpa [r] using finrank_unobservableSubmodule_eq_sub A C
    let U₁ : Submodule ℝ (Fin (m - r) ⊕ Fin r → ℝ) :=
      { carrier := {w | ∀ j : Fin r, w (Sum.inr j) = 0}
        add_mem' := fun ha hb j ↦ by simp [ha j, hb j]
        zero_mem' := fun _ ↦ rfl
        smul_mem' := fun c _ ha j ↦ by simp [ha j] }
    have hU₁_le : U₁ ≤ unobservableSubmodule Ablk Cblk := by
      intro w hw
      have hw_eq : w = Sum.elim (w ∘ Sum.inl) 0 := by
        ext (i | j)
        · rfl
        · exact hw j
      rw [mem_unobservableSubmodule_iff]
      intro t
      rw [← mulVec_mulVec, hw_eq, fromBlocks_zero₂₁_pow_mulVec_inl]
      ext i
      simp [Cblk, fromCols_mulVec]
    let eU₁ : (Fin (m - r) → ℝ) ≃ₗ[ℝ] U₁ :=
      { toFun := fun x ↦ ⟨Sum.elim x 0, fun _ ↦ rfl⟩
        invFun := fun w ↦ w.1 ∘ Sum.inl
        map_add' := fun x y ↦ Subtype.ext (by ext (i | j) <;> simp)
        map_smul' := fun c x ↦ Subtype.ext (by ext (i | j) <;> simp)
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ Subtype.ext (by ext (i | j) <;> [rfl; exact (w.2 j).symm]) }
    have hfinU₁ : Module.finrank ℝ U₁ = m - r := by
      rw [← eU₁.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hU₁_eq : U₁ = unobservableSubmodule Ablk Cblk :=
      Submodule.eq_of_le_of_finrank_eq hU₁_le (hfinU₁.trans hfinUblk.symm)
    rw [isObservable_iff_forall_eq_zero]
    intro x₃ hx₃
    have hmem : Sum.elim (0 : Fin (m - r) → ℝ) x₃ ∈ unobservableSubmodule Ablk Cblk := by
      rw [mem_unobservableSubmodule_iff]
      intro t
      rw [← mulVec_mulVec]
      ext i
      have hsub := fromBlocks_zero₂₁_pow_mulVec M₁ M₂ M₃ t (Sum.elim 0 x₃)
      have hCeq : (Cblk *ᵥ (Ablk ^ t *ᵥ Sum.elim 0 x₃)) i = (G₁ *ᵥ ((M₃ ^ t) *ᵥ x₃)) i := by
        simp only [Cblk, fromCols_mulVec, zero_mulVec, zero_add]
        congr 1
        ext j
        exact hsub j
      rw [hCeq, mulVec_mulVec]
      exact congrFun (hx₃ t) i
    rw [← hU₁_eq] at hmem
    ext j
    exact hmem j
  obtain ⟨L₃, hL₃⟩ := isContinuousDetectable_iff.mp hobs₃.isContinuousDetectable
  have hM₁_stab : M₁.IsHurwitzStable := by
    rw [isHurwitzStable_iff_forall_eigenvector]
    intro μ v₁ hv₁_ne hM₁v
    let v_blk : Fin (m - r) ⊕ Fin r → ℂ := Sum.elim v₁ 0
    let v : Fin m → ℂ := (P⁻¹.map (algebraMap ℝ ℂ)) *ᵥ (v_blk ∘ e.symm)
    have hPinvℂ_det : IsUnit (P⁻¹.map (algebraMap ℝ ℂ)).det := by
      have hdet : (P⁻¹.map (algebraMap ℝ ℂ)).det = (algebraMap ℝ ℂ) P⁻¹.det :=
        ((algebraMap ℝ ℂ).map_det P⁻¹).symm
      rw [hdet]
      exact (isUnit_det_of_left_inverse hPPinv).map (algebraMap ℝ ℂ)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv_blk0 : v_blk ∘ e.symm = 0 :=
        Matrix.mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hPinvℂ_det)
          (hv0.trans (mulVec_zero _).symm)
      apply hv₁_ne
      ext i
      have hi := congrFun hv_blk0 (e (Sum.inl i))
      simpa [v_blk] using hi
    have hAblkℂ : (A.map (algebraMap ℝ ℂ)) * (P⁻¹.map (algebraMap ℝ ℂ)) =
        (P⁻¹.map (algebraMap ℝ ℂ)) * ((Ablk.submatrix e.symm e.symm).map (algebraMap ℝ ℂ)) := by
      have hreal : A * P⁻¹ = P⁻¹ * (Ablk.submatrix e.symm e.symm) := by
        calc A * P⁻¹ = P⁻¹ * (P * A * P⁻¹) := by
                rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
          _ = P⁻¹ * (Ablk.submatrix e.symm e.symm) := by rw [hA_eq]
      ext i j
      have hij := congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hreal i) j)
      simpa [Matrix.mul_apply] using hij
    have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
      dsimp only [v]
      rw [mulVec_mulVec, hAblkℂ, ← mulVec_mulVec, ← mulVec_smul]
      congr 1
      ext i
      have hstep : ((Ablk.submatrix e.symm e.symm).map (algebraMap ℝ ℂ) *ᵥ (v_blk ∘ e.symm)) i =
          ((Ablk.map (algebraMap ℝ ℂ)) *ᵥ v_blk) (e.symm i) := by
        simp only [mulVec, dotProduct, map_apply, submatrix_apply, Function.comp_apply]
        exact Equiv.sum_comp e.symm (fun x ↦ algebraMap ℝ ℂ (Ablk (e.symm i) x) * v_blk x)
      rw [hstep]
      have hAblk_v : (Ablk.map (algebraMap ℝ ℂ)) *ᵥ v_blk = μ • v_blk := by
        have hmap : Ablk.map (algebraMap ℝ ℂ) =
            fromBlocks (M₁.map (algebraMap ℝ ℂ)) (M₂.map (algebraMap ℝ ℂ)) 0
              (M₃.map (algebraMap ℝ ℂ)) := by
          ext (a | a) (b | b) <;> simp [Ablk]
        rw [hmap]
        ext (a | b)
        · simpa [v_blk, fromBlocks_mulVec] using congrFun hM₁v a
        · simp [v_blk, fromBlocks_mulVec]
      rw [hAblk_v]
      rfl
    have hCv : (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
      have hCℂ : (C.map (algebraMap ℝ ℂ)) * (P⁻¹.map (algebraMap ℝ ℂ)) =
          (Cblk.submatrix id e.symm).map (algebraMap ℝ ℂ) := by
        ext i j
        have hij := congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hC_eq i) j)
        simpa [Matrix.mul_apply] using hij
      dsimp only [v]
      rw [mulVec_mulVec, hCℂ]
      ext i
      have hstep : ((Cblk.submatrix id e.symm).map (algebraMap ℝ ℂ) *ᵥ (v_blk ∘ e.symm)) i =
          ((Cblk.map (algebraMap ℝ ℂ)) *ᵥ v_blk) i := by
        simp only [mulVec, dotProduct, map_apply, submatrix_apply, id_eq, Function.comp_apply]
        exact Equiv.sum_comp e.symm (fun x ↦ algebraMap ℝ ℂ (Cblk i x) * v_blk x)
      rw [hstep]
      have hCmap : Cblk.map (algebraMap ℝ ℂ) = fromCols 0 (G₁.map (algebraMap ℝ ℂ)) := by
        ext a (b | b) <;> simp [Cblk]
      rw [hCmap]
      simp [v_blk, fromCols_mulVec]
    by_contra! hge
    exact hv_ne (hpbh μ v hge hAv hCv)
  let Lblk : Matrix (Fin (m - r) ⊕ Fin r) (Fin k) ℝ := fromRows 0 L₃
  let L : Matrix (Fin m) (Fin k) ℝ := P⁻¹ * Lblk.submatrix e.symm id
  rw [isContinuousDetectable_iff]
  refine ⟨L, ?_⟩
  have hconj : (P * (A + L * C) * P⁻¹).submatrix e e =
      fromBlocks M₁ M₂ 0 (M₃ + L₃ * G₁) := by
    have hPLCP : (P * (L * C) * P⁻¹).submatrix e e = Lblk * Cblk := by
      calc (P * (L * C) * P⁻¹).submatrix e e
          = ((P * P⁻¹) * Lblk.submatrix e.symm id * (C * P⁻¹)).submatrix e e := by
              simp only [L, Matrix.mul_assoc]
        _ = (Lblk.submatrix e.symm id * (C * P⁻¹)).submatrix e e := by
              rw [hPPinv, Matrix.one_mul]
        _ = (Lblk.submatrix e.symm id).submatrix e id * (C * P⁻¹).submatrix id e := by
              ext i j; simp [Matrix.mul_apply]
        _ = Lblk * Cblk := by
              rw [submatrix_submatrix, hC_blk]; simp [Cblk]
    have hadd : (P * (A + L * C) * P⁻¹).submatrix e e =
        (P * A * P⁻¹).submatrix e e + (P * (L * C) * P⁻¹).submatrix e e := by
      ext i j
      simp [Matrix.mul_add, Matrix.add_mul]
    rw [hadd, hA_blk, hPLCP]
    ext (i | i) (j | j) <;> simp [Lblk, Cblk, fromRows_mul, Matrix.mul_apply]
  have hblk_stab : (P * (A + L * C) * P⁻¹).IsHurwitzStable := by
    have hblock : (fromBlocks M₁ M₂ 0 (M₃ + L₃ * G₁)).IsHurwitzStable :=
      (isHurwitzStable_fromBlocks_zero₂₁_iff M₁ M₂ (M₃ + L₃ * G₁)).mpr ⟨hM₁_stab, hL₃⟩
    have h1 := (isHurwitzStable_reindex_iff e
      (fromBlocks M₁ M₂ 0 (M₃ + L₃ * G₁))).mpr hblock
    have heq : Matrix.reindex e e (fromBlocks M₁ M₂ 0 (M₃ + L₃ * G₁)) =
        P * (A + L * C) * P⁻¹ := by
      rw [← hconj]
      ext i j
      simp [Matrix.reindex_apply, submatrix_apply]
    exact heq ▸ h1
  exact isHurwitzStable_conj_left hPdet hblk_stab

/-- **Real Popov–Belevitch–Hautus (PBH) criterion for continuous-time detectability**:
a real matrix pair `(A, C)` is continuously detectable (`IsContinuousDetectable A C`) if and only
if no nonzero complex eigenvector `v : n → ℂ` of `A` with right half-plane eigenvalue `0 ≤ z.re`
lies in the kernel of `C`. -/
theorem isContinuousDetectable_iff_pbh {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsContinuousDetectable A C ↔
      ∀ (z : ℂ) (v : n → ℂ), 0 ≤ z.re →
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v →
        (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0 := by
  refine ⟨fun hdet z v hz hAv hCv ↦ ?_, fun hpbh ↦ ?_⟩
  · obtain ⟨L, hL⟩ := isContinuousDetectable_iff.mp hdet
    by_contra hv_ne
    have hALC : ((A + L * C).map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
      have hadd : (A + L * C).map (algebraMap ℝ ℂ) =
          A.map (algebraMap ℝ ℂ) + L.map (algebraMap ℝ ℂ) * C.map (algebraMap ℝ ℂ) := by
        ext i j; simp [Matrix.mul_apply]
      rw [hadd, add_mulVec, ← mulVec_mulVec, hCv, mulVec_zero, add_zero]
      exact hAv
    have hlt : z.re < 0 :=
      (isHurwitzStable_iff_forall_eigenvector (A + L * C)).mp hL z v hv_ne hALC
    linarith
  · let eₙ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let eₚ : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
    let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ :=
      A.submatrix eₙ.symm eₙ.symm
    let C' : Matrix (Fin (Fintype.card p)) (Fin (Fintype.card n)) ℝ :=
      C.submatrix eₚ.symm eₙ.symm
    have hpbh' : ∀ (z : ℂ) (v : Fin (Fintype.card n) → ℂ), 0 ≤ z.re →
        (A'.map (algebraMap ℝ ℂ)) *ᵥ v = z • v →
        (C'.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0 := by
      intro z v hz hAv hCv
      have hA_orig : (A.map (algebraMap ℝ ℂ)) *ᵥ (v ∘ eₙ) = z • (v ∘ eₙ) := by
        ext i
        have hi := congrFun hAv (eₙ i)
        simp only [A', mulVec, dotProduct, map_apply, submatrix_apply, Equiv.symm_apply_apply,
          Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi ⊢
        rw [← hi]
        simpa using Equiv.sum_comp eₙ fun x ↦ algebraMap ℝ ℂ (A i (eₙ.symm x)) * v x
      have hC_orig : (C.map (algebraMap ℝ ℂ)) *ᵥ (v ∘ eₙ) = 0 := by
        ext i
        have hi := congrFun hCv (eₚ i)
        simp only [C', mulVec, dotProduct, map_apply, submatrix_apply, Equiv.symm_apply_apply,
          Pi.zero_apply, Function.comp_apply] at hi ⊢
        rw [← hi]
        simpa using Equiv.sum_comp eₙ fun x ↦ algebraMap ℝ ℂ (C i (eₙ.symm x)) * v x
      have hv0 := hpbh z (v ∘ eₙ) hz hA_orig hC_orig
      ext j
      simpa using congrFun hv0 (eₙ.symm j)
    obtain ⟨L', hL'⟩ := isContinuousDetectable_iff.mp (isContinuousDetectable_of_pbh_fin hpbh')
    rw [isContinuousDetectable_iff]
    refine ⟨L'.submatrix eₙ eₚ, ?_⟩
    have hre : Matrix.reindex eₙ.symm eₙ.symm (A' + L' * C') = A + L'.submatrix eₙ eₚ * C := by
      ext i j
      simp only [A', C', Matrix.reindex_apply, Equiv.symm_symm, submatrix_apply,
        Matrix.add_apply, Equiv.symm_apply_apply, Matrix.mul_apply]
      congr 1
      exact (Equiv.sum_comp eₚ fun y ↦ L' (eₙ i) y * C (eₚ.symm y) j).symm.trans (by simp)
    rw [← hre]
    exact (isHurwitzStable_reindex_iff eₙ.symm (A' + L' * C')).mpr hL'

/-- **Real Popov–Belevitch–Hautus (PBH) criterion for continuous-time stabilizability**:
a real matrix pair `(A, B)` is continuously stabilizable (`IsContinuousStabilizable A B`) if and
only if no nonzero left complex eigenvector `v : n → ℂ` of `A` (i.e. eigenvector of `Aᵀ`) with
right half-plane eigenvalue `0 ≤ z.re` lies in the kernel of `Bᵀ`. -/
theorem isContinuousStabilizable_iff_pbh {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsContinuousStabilizable A B ↔
      ∀ (z : ℂ) (v : n → ℂ), 0 ≤ z.re →
        (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = z • v →
        (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0 := by
  rw [isContinuousStabilizable_iff_isContinuousDetectable_transpose,
    isContinuousDetectable_iff_pbh]

end ContinuousPBHDetectable

/-! ### 2. Hurwitz Block Permanence for Continuous Detectability and Stabilizability -/

section HurwitzBlockPermanence

/-- **Detectability of the top-left diagonal block of a Hurwitz-stable partitioned matrix**: if
`fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` is Hurwitz stable, then `(A₁₁, A₂₁)` is continuously detectable. -/
theorem IsHurwitzStable.isContinuousDetectable_fromBlocks₁₁ {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    (hA : (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable) :
    IsContinuousDetectable A₁₁ A₂₁ := by
  rw [isContinuousDetectable_iff_pbh]
  intro z v₁ hz hA₁₁v hA₂₁v
  by_contra hv₁_ne
  let w : n₁ ⊕ n₂ → ℂ := Sum.elim v₁ 0
  have hw_ne : w ≠ 0 := by
    intro hw0
    exact hv₁_ne (funext fun i ↦ by simpa [w] using congrFun hw0 (Sum.inl i))
  have hmap : (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).map (algebraMap ℝ ℂ) =
      fromBlocks (A₁₁.map (algebraMap ℝ ℂ)) (A₁₂.map (algebraMap ℝ ℂ))
        (A₂₁.map (algebraMap ℝ ℂ)) (A₂₂.map (algebraMap ℝ ℂ)) := by
    ext (i | i) (j | j) <;> simp
  have hAw : ((fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).map (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
    rw [hmap]
    ext (i | j)
    · simpa [w, fromBlocks_mulVec] using congrFun hA₁₁v i
    · simpa [w, fromBlocks_mulVec] using congrFun hA₂₁v j
  have hlt : z.re < 0 :=
    (isHurwitzStable_iff_forall_eigenvector _).mp hA z w hw_ne hAw
  linarith

/-- **Detectability of the bottom-right diagonal block of a Hurwitz-stable partitioned matrix**:
if `fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` is Hurwitz stable, then `(A₂₂, A₁₂)` is continuously
detectable. -/
theorem IsHurwitzStable.isContinuousDetectable_fromBlocks₂₂ {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    (hA : (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable) :
    IsContinuousDetectable A₂₂ A₁₂ := by
  have hswap : Matrix.reindex (Equiv.sumComm n₁ n₂) (Equiv.sumComm n₁ n₂)
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) = fromBlocks A₂₂ A₂₁ A₁₂ A₁₁ := by
    ext (i | i) (j | j) <;> rfl
  have hA_swap : (fromBlocks A₂₂ A₂₁ A₁₂ A₁₁).IsHurwitzStable := by
    rw [← hswap]
    exact (isHurwitzStable_reindex_iff (Equiv.sumComm n₁ n₂) _).mpr hA
  exact hA_swap.isContinuousDetectable_fromBlocks₁₁

/-- **Stabilizability of the top-left diagonal block of a Hurwitz-stable partitioned matrix**: if
`fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` is Hurwitz stable, then `(A₁₁, A₁₂)` is continuously stabilizable. -/
theorem IsHurwitzStable.isContinuousStabilizable_fromBlocks₁₁ {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    (hA : (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable) :
    IsContinuousStabilizable A₁₁ A₁₂ := by
  rw [isContinuousStabilizable_iff_isContinuousDetectable_transpose]
  have hAt : (fromBlocks A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ).IsHurwitzStable := by
    simpa [fromBlocks_transpose] using hA.transpose
  exact hAt.isContinuousDetectable_fromBlocks₁₁

/-- **Stabilizability of the bottom-right diagonal block of a Hurwitz-stable partitioned matrix**:
if `fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` is Hurwitz stable, then `(A₂₂, A₂₁)` is continuously
stabilizable. -/
theorem IsHurwitzStable.isContinuousStabilizable_fromBlocks₂₂ {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    (hA : (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable) :
    IsContinuousStabilizable A₂₂ A₂₁ := by
  rw [isContinuousStabilizable_iff_isContinuousDetectable_transpose]
  have hAt : (fromBlocks A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ).IsHurwitzStable := by
    simpa [fromBlocks_transpose] using hA.transpose
  exact hAt.isContinuousDetectable_fromBlocks₂₂

end HurwitzBlockPermanence

/-! ### 3. Concrete `Fin 2` Continuous PBH Detectability Witnesses -/

section FinTwoWitnesses

/-- Positive `Fin 2` continuous PBH witness: the unstable pair `(diagonal ![1, -1], ![1, 0])` has
no right half-plane eigenvector in `ker C` and is therefore continuously detectable. -/
theorem exists_isContinuousDetectable_unstable_pbh_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
      ¬ A.IsHurwitzStable ∧ IsContinuousDetectable A C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hA_unstab : ¬ A.IsHurwitzStable := by
    rw [isHurwitzStable_iff_forall_eigenvector]
    push Not
    refine ⟨1, Pi.single 0 1, fun h0 ↦ by simpa using congrFun h0 0, ?_, by norm_num⟩
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : IsContinuousDetectable A C := by
    rw [isContinuousDetectable_iff_pbh]
    intro z v hz hAv hCv
    have hv0 : v 0 = 0 := by
      simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hCv 0
    have hv1 : v 1 = 0 := by
      have h1 := congrFun hAv 1
      simp only [A, mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply_eq,
        map_apply, Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, hv0,
        mul_zero, zero_add] at h1
      have h1' : (-1 : ℂ) * v 1 = z * v 1 := by simpa using h1
      have hne : z + 1 ≠ 0 := fun heq ↦ by
        have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left heq
        have hre : z.re = -1 := by simp [hz_eq]
        linarith
      exact (mul_eq_zero.mp (by linear_combination -h1')).resolve_left hne
    ext i; fin_cases i <;> [exact hv0; exact hv1]
  exact ⟨A, C, hA_unstab, hdet⟩

/-- Negative `Fin 2` continuous PBH witness: `(diagonal ![1, -1], ![0, 1])` admits the unstable
eigenvector `Pi.single 0 1` at `z = 1` in `ker C`, refuting `IsContinuousDetectable`. -/
theorem exists_not_isContinuousDetectable_pbh_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
      ¬ IsContinuousDetectable A C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  refine ⟨A, C, fun hdet ↦ ?_⟩
  have hv0 := (isContinuousDetectable_iff_pbh.mp hdet) 1 (Pi.single 0 1) (by norm_num)
    (by ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two])
    (by ext i; fin_cases i; simp [C, mulVec, dotProduct])
  simpa using congrFun hv0 0

end FinTwoWitnesses

end Matrix
