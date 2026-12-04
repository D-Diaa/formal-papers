/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRigidity
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierTuning
public import PaperLib.Probability.RandomMatrixUniversality.BlockTruncation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Boundary Wall Repulsion for Conditional Block Gibbs Measures

Proves a polynomial `O(N^{-1/5})` upper bound on the probability under `σ_y`
(`goeCondBlockMeasure ha hN y`, `y ∈ extRigidEvent N a K τ`) that the outermost
block eigenvalues `u 0` or `u (K - 1)` approach the boundary walls `y_L`, `y_R`
within distance `N^{-3/2}`.

The proof combines `uniform_condBlock_rigidity` (which places `u_{k_wall} - y_L ≥ c N^{-9/10}`
outside probability `N^{-95}`) with an explicit affine contraction of the first `k_wall`
coordinates toward `u_{k_wall}` (and symmetrically toward `u_{K - 1 - k_wall}` on the right).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### 1. Boundary-layer affine contractions and Jacobians -/

/-- Affine contraction of the first `k_wall` coordinates toward `u_{k_wall}`. -/
def leftWallShiftMap {K : ℕ} (k_wall : ℕ) (hk : k_wall < K) (α : ℝ) :
    (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    if j.val < k_wall then
      (1 - α) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) ⟨k_wall, hk⟩ +
        α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j
    else
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j

@[simp] theorem leftWallShiftMap_apply {K : ℕ} (k_wall : ℕ) (hk : k_wall < K) (α : ℝ)
    (u : Fin K → ℝ) (j : Fin K) :
    leftWallShiftMap k_wall hk α u j =
      if j.val < k_wall then (1 - α) * u ⟨k_wall, hk⟩ + α * u j else u j := by
  dsimp only [leftWallShiftMap, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

/-- Affine contraction of the last `k_wall` coordinates toward `u_{K - 1 - k_wall}`. -/
def rightWallShiftMap {K : ℕ} (k_wall : ℕ) (hk : k_wall < K) (α : ℝ) :
    (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    if K - k_wall ≤ j.val then
      (1 - α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ)
          ⟨K - 1 - k_wall, by omega⟩ +
        α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j
    else
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j

@[simp] theorem rightWallShiftMap_apply {K : ℕ} (k_wall : ℕ) (hk : k_wall < K) (α : ℝ)
    (u : Fin K → ℝ) (j : Fin K) :
    rightWallShiftMap k_wall hk α u j =
      if K - k_wall ≤ j.val then
        (1 - α) * u ⟨K - 1 - k_wall, by omega⟩ + α * u j
      else u j := by
  dsimp only [rightWallShiftMap, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

theorem leftWallShiftMap_injective {K : ℕ} (k_wall : ℕ) (hk : k_wall < K) {α : ℝ}
    (hα : α ≠ 0) : Function.Injective (leftWallShiftMap k_wall hk α) := by
  intro u v huv
  have hk_eq : u ⟨k_wall, hk⟩ = v ⟨k_wall, hk⟩ := by
    have h := congrFun huv ⟨k_wall, hk⟩
    simp only [leftWallShiftMap_apply, lt_self_iff_false, ↓reduceIte] at h
    exact h
  ext j
  have hj := congrFun huv j
  rw [leftWallShiftMap_apply, leftWallShiftMap_apply] at hj
  split_ifs at hj
  · rw [hk_eq] at hj
    have hmul : α * u j = α * v j := by linarith
    exact mul_left_cancel₀ hα hmul
  · exact hj

theorem rightWallShiftMap_injective {K : ℕ} (k_wall : ℕ) (hk : k_wall < K) {α : ℝ}
    (hα : α ≠ 0) : Function.Injective (rightWallShiftMap k_wall hk α) := by
  intro u v huv
  have hk_eq : u ⟨K - 1 - k_wall, by omega⟩ = v ⟨K - 1 - k_wall, by omega⟩ := by
    have h := congrFun huv ⟨K - 1 - k_wall, by omega⟩
    have hnot : ¬(K - k_wall ≤ K - 1 - k_wall) := by omega
    simp only [rightWallShiftMap_apply, hnot, ↓reduceIte] at h
    exact h
  ext j
  have hj := congrFun huv j
  rw [rightWallShiftMap_apply, rightWallShiftMap_apply] at hj
  split_ifs at hj
  · rw [hk_eq] at hj
    have hmul : α * u j = α * v j := by linarith
    exact mul_left_cancel₀ hα hmul
  · exact hj

theorem leftWallShiftMap_det {K : ℕ} (k_wall : ℕ) (hk : k_wall < K) (α : ℝ) :
    (leftWallShiftMap k_wall hk α).det = α ^ k_wall := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  let M : Matrix (Fin K) (Fin K) ℝ :=
    LinearMap.toMatrix'
      (leftWallShiftMap k_wall hk α : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ))
  have htri : M.BlockTriangular id := by
    intro i j hij
    have hji : j.val < i.val := Fin.lt_def.mp hij
    dsimp only [M]
    rw [LinearMap.toMatrix'_apply]
    change leftWallShiftMap k_wall hk α (Pi.single j (1 : ℝ)) i = 0
    rw [leftWallShiftMap_apply]
    split_ifs with hi
    · have hj1 : j ≠ ⟨k_wall, hk⟩ := by intro heq; subst heq; dsimp at hji; omega
      have hj2 : j ≠ i := hij.ne
      simp [hj1.symm, hj2.symm]
    · have hj2 : j ≠ i := hij.ne
      simp [hj2.symm]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ i : Fin K, M i i = if i.val < k_wall then α else 1 := fun i ↦ by
    dsimp only [M]
    rw [LinearMap.toMatrix'_apply]
    change leftWallShiftMap k_wall hk α (Pi.single i (1 : ℝ)) i =
      if i.val < k_wall then α else 1
    rw [leftWallShiftMap_apply]
    split_ifs with hi
    · have hne : (⟨k_wall, hk⟩ : Fin K) ≠ i := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp [hne]
    · simp
  simp_rw [hdiag]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have hcard : (Finset.filter (fun x : Fin K ↦ x.val < k_wall) Finset.univ).card = k_wall := by
    let f : Fin k_wall → Fin K := fun j ↦ ⟨j.val, lt_trans j.isLt hk⟩
    have heq : Finset.filter (fun x : Fin K ↦ x.val < k_wall) Finset.univ =
        Finset.image f Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [heq]
    have hf : Function.Injective f := fun a b hab ↦ by
      ext; have := congrArg Fin.val hab; dsimp only [f] at this; exact this
    exact (Finset.card_image_of_injective Finset.univ hf).trans (Finset.card_fin k_wall)
  exact hcard

theorem rightWallShiftMap_det {K : ℕ} (k_wall : ℕ) (hk : k_wall < K) (α : ℝ) :
    (rightWallShiftMap k_wall hk α).det = α ^ k_wall := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  let M : Matrix (Fin K) (Fin K) ℝ :=
    LinearMap.toMatrix'
      (rightWallShiftMap k_wall hk α : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ))
  have htri : M.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i.val < j.val := hij
    dsimp only [M]
    rw [LinearMap.toMatrix'_apply]
    change rightWallShiftMap k_wall hk α (Pi.single j (1 : ℝ)) i = 0
    rw [rightWallShiftMap_apply]
    split_ifs with hi
    · have hj1 : j ≠ ⟨K - 1 - k_wall, by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      have hj2 : j ≠ i := ne_of_gt hlt
      simp [hj1.symm, hj2.symm]
    · have hj2 : j ≠ i := ne_of_gt hlt
      simp [hj2.symm]
  rw [Matrix.det_of_isLowerTriangular M htri]
  have hdiag : ∀ i : Fin K, M i i = if K - k_wall ≤ i.val then α else 1 := fun i ↦ by
    dsimp only [M]
    rw [LinearMap.toMatrix'_apply]
    change rightWallShiftMap k_wall hk α (Pi.single i (1 : ℝ)) i =
      if K - k_wall ≤ i.val then α else 1
    rw [rightWallShiftMap_apply]
    split_ifs with hi
    · have hne : (⟨K - 1 - k_wall, by omega⟩ : Fin K) ≠ i := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp [hne]
    · simp
  simp_rw [hdiag]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have hcard : (Finset.filter (fun x : Fin K ↦ K - k_wall ≤ x.val) Finset.univ).card =
      k_wall := by
    let f : Fin k_wall → Fin K := fun j ↦ ⟨K - k_wall + j.val, by omega⟩
    have heq : Finset.filter (fun x : Fin K ↦ K - k_wall ≤ x.val) Finset.univ =
        Finset.image f Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val - (K - k_wall), by omega⟩, by ext; dsimp only [f]; omega⟩
      · rintro ⟨j, rfl⟩; dsimp only [f]; omega
    rw [heq]
    have hf : Function.Injective f := fun a b hab ↦ by
      ext; have := congrArg Fin.val hab; dsimp only [f] at this; omega
    exact (Finset.card_image_of_injective Finset.univ hf).trans (Finset.card_fin k_wall)
  exact hcard

theorem leftWallShiftMap_mem_blockChamber {K : ℕ} (k_wall : ℕ) (hk : k_wall < K)
    {α yL yR : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K yL yR) :
    leftWallShiftMap k_wall hk α u ∈ blockChamber K yL yR := by
  rw [blockChamber_def] at hu ⊢
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · have hij_val : i.val < j.val := Fin.lt_def.mp hij
    rw [leftWallShiftMap_apply, leftWallShiftMap_apply]
    split_ifs with hi hj
    · linarith [mul_lt_mul_of_pos_left (hu.1 hij) hα0]
    · have hik : i < ⟨k_wall, hk⟩ := by rw [Fin.lt_def]; exact hi
      have hkj : (⟨k_wall, hk⟩ : Fin K) ≤ j := by
        rw [Fin.le_def]; dsimp; omega
      have h1 : u i < u ⟨k_wall, hk⟩ := hu.1 hik
      have h2 : u ⟨k_wall, hk⟩ ≤ u j := hu.1.monotone hkj
      have h3 : (1 - α) * u ⟨k_wall, hk⟩ + α * u i < u ⟨k_wall, hk⟩ := by
        nlinarith
      linarith
    · exfalso; omega
    · exact hu.1 hij
  · rw [leftWallShiftMap_apply]
    split_ifs with hj
    · have hjk : j < ⟨k_wall, hk⟩ := by rw [Fin.lt_def]; exact hj
      have h1 : yL < u j := (hu.2 j).1
      have h2 : u j < u ⟨k_wall, hk⟩ := hu.1 hjk
      have h3 : u ⟨k_wall, hk⟩ < yR := (hu.2 ⟨k_wall, hk⟩).2
      constructor <;> nlinarith
    · exact hu.2 j

theorem rightWallShiftMap_mem_blockChamber {K : ℕ} (k_wall : ℕ) (hk : k_wall < K)
    {α yL yR : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K yL yR) :
    rightWallShiftMap k_wall hk α u ∈ blockChamber K yL yR := by
  rw [blockChamber_def] at hu ⊢
  refine ⟨fun {i j} hij ↦ ?_, fun j ↦ ?_⟩
  · have hij_val : i.val < j.val := Fin.lt_def.mp hij
    rw [rightWallShiftMap_apply, rightWallShiftMap_apply]
    split_ifs with hi hj
    · linarith [mul_lt_mul_of_pos_left (hu.1 hij) hα0]
    · exfalso; omega
    · have hik : i ≤ ⟨K - 1 - k_wall, by omega⟩ := by
        rw [Fin.le_def]; dsimp; omega
      have hkj : (⟨K - 1 - k_wall, by omega⟩ : Fin K) < j := by
        rw [Fin.lt_def]; dsimp; omega
      have h1 : u i ≤ u ⟨K - 1 - k_wall, by omega⟩ := hu.1.monotone hik
      have h2 : u ⟨K - 1 - k_wall, by omega⟩ < u j := hu.1 hkj
      have h3 : u ⟨K - 1 - k_wall, by omega⟩ <
          (1 - α) * u ⟨K - 1 - k_wall, by omega⟩ + α * u j := by
        nlinarith
      linarith
    · exact hu.1 hij
  · rw [rightWallShiftMap_apply]
    split_ifs with hj
    · have hkj : (⟨K - 1 - k_wall, by omega⟩ : Fin K) < j := by
        rw [Fin.lt_def]; dsimp; omega
      have h1 : yL < u ⟨K - 1 - k_wall, by omega⟩ := (hu.2 ⟨K - 1 - k_wall, by omega⟩).1
      have h2 : u ⟨K - 1 - k_wall, by omega⟩ < u j := hu.1 hkj
      have h3 : u j < yR := (hu.2 j).2
      constructor <;> nlinarith
    · exact hu.2 j

/-! ### 2. Abstract measure bound from pointwise weight domination -/

/-- If `T` is `leftWallShiftMap k_wall hk α` (mapping `A ⊆ blockChamber` into `blockChamber`)
and `W(u) ≤ C * α^{k_wall} * W(T u)` for all `u ∈ A`, then `σ_y(A) ≤ C`. -/
theorem goeCondBlockMeasure_real_le_of_leftWallShift {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {k_wall : ℕ} (hk : k_wall < K) {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    {A : Set (Fin K → ℝ)} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (hdom : ∀ u ∈ A, condBlockWeight ha hN y u ≤
      ENNReal.ofReal C * ENNReal.ofReal (α ^ k_wall) *
        condBlockWeight ha hN y (leftWallShiftMap k_wall hk α u)) :
    (goeCondBlockMeasure ha hN y).real A ≤ C := by
  let T := leftWallShiftMap k_wall hk α
  have hT_inj : InjOn T A := (leftWallShiftMap_injective k_wall hk hα0.ne').injOn
  have hT_fderiv : ∀ u ∈ A, HasFDerivWithinAt T T A u :=
    fun u _ ↦ T.hasFDerivAt.hasFDerivWithinAt
  have hdet_pos : 0 < α ^ k_wall := pow_pos hα0 k_wall
  have hch : ∫⁻ v in T '' A, condBlockWeight ha hN y v ∂volume =
      ∫⁻ u in A, ENNReal.ofReal (α ^ k_wall) * condBlockWeight ha hN y (T u) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA_meas hT_fderiv hT_inj]
    refine setLIntegral_congr_fun hA_meas fun u _ ↦ ?_
    rw [leftWallShiftMap_det, abs_of_pos hdet_pos]
  have himg_sub : T '' A ⊆ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact leftWallShiftMap_mem_blockChamber k_wall hk hα0 hα1 (hA_sub hu)
  have himg_le :
      ∫⁻ v in T '' A, condBlockWeight ha hN y v ∂volume ≤ condBlockZ ha hN y := by
    rw [condBlockZ_def]
    exact lintegral_mono_set himg_sub
  have hA_le : ∫⁻ u in A, condBlockWeight ha hN y u ∂volume ≤
      ENNReal.ofReal C * condBlockZ ha hN y := by
    calc ∫⁻ u in A, condBlockWeight ha hN y u ∂volume
        ≤ ∫⁻ u in A, ENNReal.ofReal C * (ENNReal.ofReal (α ^ k_wall) *
            condBlockWeight ha hN y (T u)) ∂volume := by
          refine setLIntegral_mono' hA_meas fun u hu ↦ ?_
          simpa [mul_assoc] using hdom u hu
      _ = ENNReal.ofReal C * ∫⁻ u in A,
            ENNReal.ofReal (α ^ k_wall) * condBlockWeight ha hN y (T u) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal C * ∫⁻ v in T '' A, condBlockWeight ha hN y v ∂volume := by
          rw [← hch]
      _ ≤ ENNReal.ofReal C * condBlockZ ha hN y := by gcongr
  obtain ⟨hZ_pos, hZ_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy
  rw [Measure.real_def, goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply,
    withDensity_apply _ hA_meas, Measure.restrict_restrict hA_meas,
    Set.inter_eq_left.mpr hA_sub, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inv_mul_eq_div]
  have hnum_le : (∫⁻ u in A, condBlockWeight ha hN y u ∂volume).toReal ≤
      C * (condBlockZ ha hN y).toReal := by
    have hmul_ne : ENNReal.ofReal C * condBlockZ ha hN y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_ne
    calc (∫⁻ u in A, condBlockWeight ha hN y u ∂volume).toReal
        ≤ (ENNReal.ofReal C * condBlockZ ha hN y).toReal :=
          ENNReal.toReal_mono hmul_ne hA_le
      _ = C * (condBlockZ ha hN y).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  have hZ_toReal_pos : 0 < (condBlockZ ha hN y).toReal :=
    ENNReal.toReal_pos hZ_pos.ne' hZ_ne
  rwa [div_le_iff₀ hZ_toReal_pos]

/-- Symmetric right-boundary version of `goeCondBlockMeasure_real_le_of_leftWallShift`. -/
theorem goeCondBlockMeasure_real_le_of_rightWallShift {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {k_wall : ℕ} (hk : k_wall < K) {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    {A : Set (Fin K → ℝ)} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (hdom : ∀ u ∈ A, condBlockWeight ha hN y u ≤
      ENNReal.ofReal C * ENNReal.ofReal (α ^ k_wall) *
        condBlockWeight ha hN y (rightWallShiftMap k_wall hk α u)) :
    (goeCondBlockMeasure ha hN y).real A ≤ C := by
  let T := rightWallShiftMap k_wall hk α
  have hT_inj : InjOn T A := (rightWallShiftMap_injective k_wall hk hα0.ne').injOn
  have hT_fderiv : ∀ u ∈ A, HasFDerivWithinAt T T A u :=
    fun u _ ↦ T.hasFDerivAt.hasFDerivWithinAt
  have hdet_pos : 0 < α ^ k_wall := pow_pos hα0 k_wall
  have hch : ∫⁻ v in T '' A, condBlockWeight ha hN y v ∂volume =
      ∫⁻ u in A, ENNReal.ofReal (α ^ k_wall) * condBlockWeight ha hN y (T u) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA_meas hT_fderiv hT_inj]
    refine setLIntegral_congr_fun hA_meas fun u _ ↦ ?_
    rw [rightWallShiftMap_det, abs_of_pos hdet_pos]
  have himg_sub : T '' A ⊆ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact rightWallShiftMap_mem_blockChamber k_wall hk hα0 hα1 (hA_sub hu)
  have himg_le :
      ∫⁻ v in T '' A, condBlockWeight ha hN y v ∂volume ≤ condBlockZ ha hN y := by
    rw [condBlockZ_def]
    exact lintegral_mono_set himg_sub
  have hA_le : ∫⁻ u in A, condBlockWeight ha hN y u ∂volume ≤
      ENNReal.ofReal C * condBlockZ ha hN y := by
    calc ∫⁻ u in A, condBlockWeight ha hN y u ∂volume
        ≤ ∫⁻ u in A, ENNReal.ofReal C * (ENNReal.ofReal (α ^ k_wall) *
            condBlockWeight ha hN y (T u)) ∂volume := by
          refine setLIntegral_mono' hA_meas fun u hu ↦ ?_
          simpa [mul_assoc] using hdom u hu
      _ = ENNReal.ofReal C * ∫⁻ u in A,
            ENNReal.ofReal (α ^ k_wall) * condBlockWeight ha hN y (T u) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal C * ∫⁻ v in T '' A, condBlockWeight ha hN y v ∂volume := by
          rw [← hch]
      _ ≤ ENNReal.ofReal C * condBlockZ ha hN y := by gcongr
  obtain ⟨hZ_pos, hZ_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy
  rw [Measure.real_def, goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply,
    withDensity_apply _ hA_meas, Measure.restrict_restrict hA_meas,
    Set.inter_eq_left.mpr hA_sub, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inv_mul_eq_div]
  have hnum_le : (∫⁻ u in A, condBlockWeight ha hN y u ∂volume).toReal ≤
      C * (condBlockZ ha hN y).toReal := by
    have hmul_ne : ENNReal.ofReal C * condBlockZ ha hN y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_ne
    calc (∫⁻ u in A, condBlockWeight ha hN y u ∂volume).toReal
        ≤ (ENNReal.ofReal C * condBlockZ ha hN y).toReal :=
          ENNReal.toReal_mono hmul_ne hA_le
      _ = C * (condBlockZ ha hN y).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  have hZ_toReal_pos : 0 < (condBlockZ ha hN y).toReal :=
    ENNReal.toReal_pos hZ_pos.ne' hZ_ne
  rwa [div_le_iff₀ hZ_toReal_pos]

/-! ### 3. Harmonic sum, factor-by-factor weight domination, and wall-repulsion theorem -/

theorem sum_inv_succ_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hih := ih hn
      rw [Finset.sum_range_succ]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : ((n + 1 : ℕ) : ℝ)⁻¹ ≤
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
        have hsub : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hn1_pos.ne']; ring
        linarith
      linarith

theorem exists_nat_rpow_neg_le_rep {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  set C' := max 0 C
  have hC'_nn : 0 ≤ C' := le_max_left 0 C
  have hC_le : C ≤ C' := le_max_right 0 C
  have hma : 0 < -α := neg_pos.mpr hα
  set B := (C' / ε) ^ (-α)⁻¹
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 B)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 N₀).trans hN
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hBN : B ≤ (N : ℝ) :=
    (le_max_right 1 B).trans (hN₀.trans (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN)))
  have hpow : C' / ε ≤ (N : ℝ) ^ (-α) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC'_nn hε.le) _) hBN hma.le
    have hinv : B ^ (-α) = C' / ε := by
      dsimp only [B]
      rw [← Real.rpow_mul (div_nonneg hC'_nn hε.le), inv_mul_cancel₀ hma.ne', Real.rpow_one]
    linarith only [h1, hinv]
  have hNα_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  calc C * (N : ℝ) ^ α ≤ C' * (N : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hN_pos.le _)
    _ = C' / (N : ℝ) ^ (-α) := by rw [Real.rpow_neg hN_pos.le, div_inv_eq_mul]
    _ ≤ ε := by rw [div_le_iff₀ hNα_pos]; linarith only [(div_le_iff₀ hε).mp hpow]

theorem inv_rpow_le_exp_of_small {α : ℝ} {M : ℕ}
    (hα_ge : 1 / 2 ≤ α) (hα_lt : α < 1) (hM : (M : ℝ) * (1 - α) ≤ 1 / 4) :
    (α⁻¹ : ℝ) ^ M ≤ 2 := by
  have hα_pos : 0 < α := by linarith
  have hlog : -Real.log α ≤ 2 * (1 - α) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hα_pos)
    rw [Real.log_div one_ne_zero hα_pos.ne', Real.log_one, zero_sub] at h1
    have hdiv : 1 / α - 1 = (1 - α) / α := by field_simp [hα_pos.ne']
    rw [hdiv] at h1
    have h2 : (1 - α) / α ≤ 2 * (1 - α) := by
      rw [div_le_iff₀ hα_pos]; nlinarith [hα_lt, hα_ge]
    exact h1.trans h2
  have hexp_le : (α⁻¹ : ℝ) ^ M ≤ Real.exp (1 / 2 : ℝ) := by
    rw [inv_eq_one_div, one_div, ← Real.rpow_natCast α⁻¹ M,
      Real.rpow_def_of_pos (inv_pos.mpr hα_pos), Real.log_inv]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact hexp_le.trans hexp2

theorem rpow_ge_half_of_small {α : ℝ} {M : ℕ}
    (hα_ge : 0 < α) (_hα_le : α ≤ 1) (hM : (M : ℝ) * (1 - α) ≤ 1 / 2) :
    1 / 2 ≤ α ^ M := by
  have h1 : 1 - (M : ℝ) * (1 - α) ≤ α ^ M := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 - α) by linarith) M
    rw [show 1 + -(1 - α) = α by ring] at this
    linarith only [this]
  linarith

private lemma block_ext_gap_pos {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (j : Fin K) (r : BlockExt N a K) :
    0 < (if r.1.val < a then u j - y r else y r - u j) := by
  rw [extWeylChamber_def] at hy; rw [blockChamber_def] at hu
  split_ifs with hr
  · have hle : y r ≤ y (blockLeftIdx ha hN) := by
      rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with heq | hlt
      · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact heq
        rw [this]
      · exact (hy r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact hlt)).le
    linarith [(hu.2 j).1]
  · have hge : a + K ≤ r.1.val := r.2.resolve_left hr
    have hle : y (blockRightIdx hN) ≤ y r := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact heq
        rw [this]
      · exact (hy (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact hlt)).le
    linarith [(hu.2 j).2]

theorem condBlockWeight_le_leftWallShift {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {k_wall : ℕ} (hk_pos : 1 ≤ k_wall) (hk : k_wall < K) {α : ℝ}
    (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (hu_bd : ∀ j : Fin K, |u j| ≤ 3)
    (hkK_small : ((k_wall * K : ℕ) : ℝ) * (1 - α) ≤ 1 / 4)
    {c_gap : ℝ} (hc_gap_nn : 0 ≤ c_gap)
    (hgap_ratio : u ⟨0, by omega⟩ - y (blockLeftIdx ha hN) ≤
      c_gap * (leftWallShiftMap k_wall hk α u ⟨0, by omega⟩ - y (blockLeftIdx ha hN)))
    {E_gauss E_right : ℝ}
    (hgauss : (3 / 2 : ℝ) * (N : ℝ) * (k_wall : ℝ) * (1 - α) *
        (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩) ≤ E_gauss)
    (hright : (k_wall : ℝ) * (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩) *
        (∑ r : BlockExt N a K,
          if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk⟩)⁻¹ else 0) ≤ E_right) :
    condBlockWeight ha hN y u ≤
      ENNReal.ofReal (2 * Real.exp E_gauss * Real.exp E_right * c_gap) *
        condBlockWeight ha hN y (leftWallShiftMap k_wall hk α u) := by
  have hα0 : 0 < α := by linarith
  set T := leftWallShiftMap k_wall hk α
  set v := T u
  have hv : v ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) :=
    leftWallShiftMap_mem_blockChamber k_wall hk hα0 hα1 hu
  rw [condBlockWeight_eq_ofReal_condBlockWeightReal, condBlockWeight_eq_ofReal_condBlockWeightReal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [condBlockWeightReal_def, Set.indicator_of_mem hu,
    condBlockWeightReal_def, Set.indicator_of_mem hv]
  have hu_ch := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu
  have hv_ch := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hv
  have hv_bd : ∀ j : Fin K, |v j| ≤ 3 := fun j ↦ by
    dsimp only [v, T]; rw [leftWallShiftMap_apply]
    split_ifs
    · have h1 := abs_le.mp (hu_bd ⟨k_wall, hk⟩)
      have h2 := abs_le.mp (hu_bd j)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · exact hu_bd j
  have hv_sub_u : ∀ j : Fin K, j.val < k_wall →
      0 ≤ v j - u j ∧
        v j - u j ≤ (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩) := fun j hj ↦ by
    dsimp only [v, T]; rw [leftWallShiftMap_apply]; simp only [hj, ↓reduceIte]
    have h0j : u ⟨0, by omega⟩ ≤ u j := hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
    have hjk : u j ≤ u ⟨k_wall, hk⟩ := hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
    have heq : (1 - α) * u ⟨k_wall, hk⟩ + α * u j - u j =
        (1 - α) * (u ⟨k_wall, hk⟩ - u j) := by ring
    rw [heq]
    exact ⟨mul_nonneg (by linarith) (by linarith),
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)⟩
  -- 1. Gaussian ratio
  have hG : Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) ≤
      Real.exp E_gauss * Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsum : ∑ j : Fin K, (v j ^ 2 - u j ^ 2) ≤
        6 * (k_wall : ℝ) * (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩) := by
      have hterm (j : Fin K) : v j ^ 2 - u j ^ 2 ≤
          if j.val < k_wall then
            6 * (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩)
          else 0 := by
        split_ifs with hj
        · obtain ⟨h0, hle⟩ := hv_sub_u j hj
          have hadd : |v j + u j| ≤ 6 := by
            linarith [abs_add_le (v j) (u j), hv_bd j, hu_bd j]
          calc v j ^ 2 - u j ^ 2 = (v j - u j) * (v j + u j) := by ring
            _ ≤ (v j - u j) * 6 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hadd) h0
            _ ≤ ((1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩)) * 6 := by gcongr
            _ = _ := by ring
        · dsimp only [v, T]; rw [leftWallShiftMap_apply]
          simp only [hj, ↓reduceIte, sub_self, le_rfl]
      calc ∑ j : Fin K, (v j ^ 2 - u j ^ 2)
          ≤ ∑ j : Fin K, (if j.val < k_wall then
              6 * (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩) else 0) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (Finset.filter (fun j : Fin K ↦ j.val < k_wall) Finset.univ).card *
              (6 * (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩)) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k_wall : ℝ) * (6 * (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩)) := by
            have hcard : (Finset.filter (fun j : Fin K ↦ j.val < k_wall) Finset.univ).card ≤
                k_wall := by
              let f : Fin k_wall → Fin K := fun m ↦ ⟨m.val, lt_trans m.isLt hk⟩
              have hsub : Finset.filter (fun j : Fin K ↦ j.val < k_wall) Finset.univ ⊆
                  Finset.image f Finset.univ := fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
              exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
            have hnn : 0 ≤ 6 * (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩) := by
              have h0k : u ⟨0, by omega⟩ ≤ u ⟨k_wall, hk⟩ :=
                hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
              exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sub_nonneg.mpr h0k)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hnn
        _ = _ := by ring
    have hdiff : -(N : ℝ) / 4 * ∑ j : Fin K, u j ^ 2 -
        (E_gauss + -(N : ℝ) / 4 * ∑ j : Fin K, v j ^ 2) =
        (N : ℝ) / 4 * ∑ j : Fin K, (v j ^ 2 - u j ^ 2) - E_gauss := by
      calc -(N : ℝ) / 4 * ∑ j : Fin K, u j ^ 2 -
            (E_gauss + -(N : ℝ) / 4 * ∑ j : Fin K, v j ^ 2)
          = (N : ℝ) / 4 * (∑ j : Fin K, v j ^ 2 - ∑ j : Fin K, u j ^ 2) - E_gauss := by ring
        _ = (N : ℝ) / 4 * ∑ j : Fin K, (v j ^ 2 - u j ^ 2) - E_gauss := by
            rw [Finset.sum_sub_distrib]
    linarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ (N : ℝ) / 4 by positivity)]
  -- 2. Vandermonde ratio
  have hV : ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1) ≤
      2 * ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1) := by
    let S_p : Finset {ij : Fin K × Fin K // ij.1 < ij.2} :=
      Finset.univ.filter fun p ↦ p.1.1.val < k_wall
    have hpair (p : {ij : Fin K × Fin K // ij.1 < ij.2}) :
        u p.1.2 - u p.1.1 ≤ (if p ∈ S_p then α⁻¹ else 1) * (v p.1.2 - v p.1.1) := by
      have hp_lt := p.2
      simp only [S_p, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [v, T]; rw [leftWallShiftMap_apply, leftWallShiftMap_apply]
      by_cases hj : p.1.1.val < k_wall <;> by_cases hi : p.1.2.val < k_wall
      · simp only [hj, hi, ↓reduceIte]
        have heq : (1 - α) * u ⟨k_wall, hk⟩ + α * u p.1.2 -
            ((1 - α) * u ⟨k_wall, hk⟩ + α * u p.1.1) = α * (u p.1.2 - u p.1.1) := by ring
        rw [heq, ← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
      · simp only [hj, hi, ↓reduceIte]
        have hkj : u ⟨k_wall, hk⟩ ≤ u p.1.2 :=
          hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
        have hmul : α * (u p.1.2 - u p.1.1) ≤
            u p.1.2 - ((1 - α) * u ⟨k_wall, hk⟩ + α * u p.1.1) := by nlinarith
        calc u p.1.2 - u p.1.1 = α⁻¹ * (α * (u p.1.2 - u p.1.1)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
          _ ≤ α⁻¹ * (u p.1.2 - ((1 - α) * u ⟨k_wall, hk⟩ + α * u p.1.1)) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα0.le)
      · exfalso; have := Fin.lt_def.mp hp_lt; omega
      · simp only [hj, hi, ↓reduceIte, one_mul, le_refl]
    have hprod_le : ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1) ≤
        ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          ((if p ∈ S_p then α⁻¹ else 1) * (v p.1.2 - v p.1.1)) :=
      Finset.prod_le_prod₀ (fun p _ ↦ sub_nonneg.mpr (hu_ch.1 p.2).le) (fun p _ ↦ hpair p)
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter] at hprod_le
    have hcard_le : S_p.card ≤ k_wall * K := by
      let f : Fin k_wall × Fin K → {ij : Fin K × Fin K // ij.1 < ij.2} := fun q ↦
        if h : q.1.val < q.2.val then ⟨(⟨q.1.val, lt_trans q.1.isLt hk⟩, q.2), h⟩
        else ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
      have hsub : S_p ⊆ Finset.image f Finset.univ := fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        refine Finset.mem_image.mpr ⟨(⟨p.1.1.val, hp.2⟩, p.1.2), Finset.mem_univ _, ?_⟩
        have hlt : p.1.1.val < p.1.2.val := Fin.lt_def.mp p.2
        dsimp only [f]; simp only [hlt, ↓reduceDIte]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hpow_le : (α⁻¹ : ℝ) ^ S_p.card ≤ (α⁻¹ : ℝ) ^ (k_wall * K) :=
      pow_le_pow_right₀ (one_le_inv₀ hα0 |>.mpr hα1.le) hcard_le
    have h2_le := inv_rpow_le_exp_of_small hα_half hα1 hkK_small
    have hV_nn : 0 ≤ ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1) :=
      Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (hv_ch.1 p.2).le
    exact hprod_le.trans (mul_le_mul_of_nonneg_right (hpow_le.trans h2_le) hV_nn)
  -- 3. Exterior interaction ratio
  have hE : (∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then u j - y r else y r - u j)) ≤
      (Real.exp E_right * c_gap) *
        ∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then v j - y r else y r - v j) := by
    have h_left : ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then u j - y r else 1) ≤
        c_gap * ∏ j : Fin K, ∏ r : BlockExt N a K,
          (if r.1.val < a then v j - y r else 1) := by
      let j0 : Fin K := ⟨0, by omega⟩
      let rL := blockLeftIdx ha hN
      have hfac (j : Fin K) (r : BlockExt N a K) :
          (if r.1.val < a then u j - y r else 1) ≤
            (if j = j0 ∧ r = rL then c_gap else 1) *
              (if r.1.val < a then v j - y r else 1) := by
        split_ifs with h1 h2 h2
        · obtain ⟨rfl, rfl⟩ := h2; exact hgap_ratio
        · by_cases hj : j.val < k_wall
          · have := (hv_sub_u j hj).1; linarith
          · have hvj : v j = u j := by
              dsimp only [v, T]; rw [leftWallShiftMap_apply]; simp only [hj, ↓reduceIte]
            rw [hvj, one_mul]
        · exfalso; have : rL.1.val < a := by
            dsimp only [rL]; rw [blockLeftIdx_def]; dsimp; omega
          exact h1 (h2.2 ▸ this)
        · rw [mul_one]
      have hprod : ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then u j - y r else 1) ≤
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            ((if j = j0 ∧ r = rL then c_gap else 1) *
              (if r.1.val < a then v j - y r else 1)) :=
        Finset.prod_le_prod₀
          (fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
            split_ifs with hr
            · have h := block_ext_gap_pos ha hN hy hu j r
              simp only [hr, ↓reduceIte] at h; exact h.le
            · norm_num)
          fun j _ ↦ Finset.prod_le_prod₀ (fun r _ ↦ by
            split_ifs with hr
            · have h := block_ext_gap_pos ha hN hy hu j r
              simp only [hr, ↓reduceIte] at h; exact h.le
            · norm_num) (fun r _ ↦ hfac j r)
      simp_rw [Finset.prod_mul_distrib] at hprod
      have hconst : (∏ j : Fin K, ∏ r : BlockExt N a K,
          (if j = j0 ∧ r = rL then c_gap else 1)) = c_gap := by
        have h_in (j : Fin K) : (∏ r : BlockExt N a K,
            (if j = j0 ∧ r = rL then c_gap else 1)) = if j = j0 then c_gap else 1 := by
          by_cases hj : j = j0
          · subst hj; simp
          · simp [hj]
        simp_rw [h_in]
        simp
      rwa [hconst] at hprod
    have h_right : ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then 1 else y r - u j) ≤
        Real.exp E_right * ∏ j : Fin K, ∏ r : BlockExt N a K,
          (if r.1.val < a then 1 else y r - v j) := by
      let d_w : ℝ := (1 - α) * (u ⟨k_wall, hk⟩ - u ⟨0, by omega⟩)
      have hdw_nn : 0 ≤ d_w := mul_nonneg (by linarith)
        (sub_nonneg.mpr (hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)))
      have hfac (j : Fin K) (r : BlockExt N a K) :
          (if r.1.val < a then 1 else y r - u j) ≤
            Real.exp (if j.val < k_wall ∧ a + K ≤ r.1.val
              then d_w * (y r - u ⟨k_wall, hk⟩)⁻¹ else 0) *
              (if r.1.val < a then 1 else y r - v j) := by
        split_ifs with h1 h2 h2
        · exfalso; omega
        · rw [Real.exp_zero, mul_one]
        · have hyr : 0 < y r - v j := by
            have h := block_ext_gap_pos ha hN hy hv j r
            simp only [h1, ↓reduceIte] at h; exact h
          have hyuk : 0 < y r - u ⟨k_wall, hk⟩ := by
            have h := block_ext_gap_pos ha hN hy hu ⟨k_wall, hk⟩ r
            simp only [h1, ↓reduceIte] at h; exact h
          have hvj_le : v j ≤ u ⟨k_wall, hk⟩ := by
            dsimp only [v, T]; rw [leftWallShiftMap_apply]; simp only [h2.1, ↓reduceIte]
            have hjk : u j ≤ u ⟨k_wall, hk⟩ :=
              hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
            nlinarith
          have hgap_ge : y r - u ⟨k_wall, hk⟩ ≤ y r - v j := by linarith
          have hstep : y r - u j = (y r - v j) * (1 + (v j - u j) / (y r - v j)) := by
            field_simp [hyr.ne']; ring
          have hexp_one := Real.add_one_le_exp ((v j - u j) / (y r - v j))
          have hfrac_le : (v j - u j) / (y r - v j) ≤ d_w * (y r - u ⟨k_wall, hk⟩)⁻¹ := by
            have hnum := (hv_sub_u j h2.1).2
            calc (v j - u j) / (y r - v j) ≤ d_w / (y r - v j) :=
                  div_le_div_of_nonneg_right hnum hyr.le
              _ ≤ d_w / (y r - u ⟨k_wall, hk⟩) :=
                  div_le_div_of_nonneg_left hdw_nn hyuk hgap_ge
              _ = d_w * (y r - u ⟨k_wall, hk⟩)⁻¹ := div_eq_mul_inv _ _
          have hexp_le : 1 + (v j - u j) / (y r - v j) ≤
              Real.exp (d_w * (y r - u ⟨k_wall, hk⟩)⁻¹) := by
            linarith [Real.exp_le_exp.mpr hfrac_le]
          rw [hstep, mul_comm]
          exact mul_le_mul_of_nonneg_right hexp_le hyr.le
        · have hr_ge : a + K ≤ r.1.val := r.2.resolve_left h1
          have hj_not : ¬(j.val < k_wall) := fun hj ↦ h2 ⟨hj, hr_ge⟩
          have hvj : v j = u j := by
            dsimp only [v, T]; rw [leftWallShiftMap_apply]; simp only [hj_not, ↓reduceIte]
          rw [Real.exp_zero, one_mul, hvj]
      have hprod : ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then 1 else y r - u j) ≤
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            (Real.exp (if j.val < k_wall ∧ a + K ≤ r.1.val
              then d_w * (y r - u ⟨k_wall, hk⟩)⁻¹ else 0) *
              (if r.1.val < a then 1 else y r - v j)) :=
        Finset.prod_le_prod₀
          (fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
            split_ifs with hr
            · norm_num
            · have h := block_ext_gap_pos ha hN hy hu j r
              simp only [hr, ↓reduceIte] at h; exact h.le)
          fun j _ ↦ Finset.prod_le_prod₀ (fun r _ ↦ by
            split_ifs with hr
            · norm_num
            · have h := block_ext_gap_pos ha hN hy hu j r
              simp only [hr, ↓reduceIte] at h; exact h.le) (fun r _ ↦ hfac j r)
      simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
      have hexp_bd : (∑ j : Fin K, ∑ r : BlockExt N a K,
          (if j.val < k_wall ∧ a + K ≤ r.1.val
            then d_w * (y r - u ⟨k_wall, hk⟩)⁻¹ else 0)) ≤ E_right := by
        have hsum_eq : (∑ j : Fin K, ∑ r : BlockExt N a K,
            (if j.val < k_wall ∧ a + K ≤ r.1.val
              then d_w * (y r - u ⟨k_wall, hk⟩)⁻¹ else 0)) =
            ((Finset.filter (fun j : Fin K ↦ j.val < k_wall) Finset.univ).card : ℝ) * d_w *
              ∑ r : BlockExt N a K,
                (if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk⟩)⁻¹ else 0) := by
          have h1 (j : Fin K) : (∑ r : BlockExt N a K,
              (if j.val < k_wall ∧ a + K ≤ r.1.val
                then d_w * (y r - u ⟨k_wall, hk⟩)⁻¹ else 0)) =
              if j.val < k_wall then d_w * ∑ r : BlockExt N a K,
                (if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk⟩)⁻¹ else 0) else 0 := by
            by_cases hj : j.val < k_wall
            · simp [hj, Finset.mul_sum]
            · simp [hj]
          simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]
          ring
        rw [hsum_eq]
        have hcard : (Finset.filter (fun j : Fin K ↦ j.val < k_wall) Finset.univ).card ≤
            k_wall := by
          let f : Fin k_wall → Fin K := fun m ↦ ⟨m.val, lt_trans m.isLt hk⟩
          have hsub : Finset.filter (fun j : Fin K ↦ j.val < k_wall) Finset.univ ⊆
              Finset.image f Finset.univ := fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hsum_nn : 0 ≤ ∑ r : BlockExt N a K,
            (if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk⟩)⁻¹ else 0) := by
          refine Finset.sum_nonneg fun r _ ↦ ?_
          split_ifs with hr
          · have hnot : ¬r.1.val < a := by omega
            have h := block_ext_gap_pos ha hN hy hu ⟨k_wall, hk⟩ r
            simp only [hnot, ↓reduceIte] at h
            exact (inv_pos.mpr h).le
          · norm_num
        have hle_mul :
            ((Finset.filter (fun j : Fin K ↦ j.val < k_wall) Finset.univ).card : ℝ) *
              d_w * ∑ r : BlockExt N a K,
                (if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk⟩)⁻¹ else 0) ≤
            (k_wall : ℝ) * d_w * ∑ r : BlockExt N a K,
              (if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk⟩)⁻¹ else 0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hdw_nn) hsum_nn
        exact hle_mul.trans (by simpa [d_w, mul_assoc] using hright)
      have hprod_v_nn : 0 ≤ ∏ j : Fin K, ∏ r : BlockExt N a K,
          (if r.1.val < a then 1 else y r - v j) :=
        Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
          split_ifs with hr
          · norm_num
          · have h := block_ext_gap_pos ha hN hy hv j r
            simp only [hr, ↓reduceIte] at h; exact h.le
      exact hprod.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bd) hprod_v_nn)
    have hsplit (w : Fin K → ℝ) :
        (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then w j - y r else y r - w j)) =
        (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then w j - y r else 1)) *
        (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then 1 else y r - w j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit u, hsplit v]
    have hL_nn : 0 ≤ ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then v j - y r else 1) :=
      Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
        split_ifs with hr
        · have h := block_ext_gap_pos ha hN hy hv j r
          simp only [hr, ↓reduceIte] at h; exact h.le
        · norm_num
    have hR_nn : 0 ≤ ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then 1 else y r - u j) :=
      Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
        split_ifs with hr
        · norm_num
        · have h := block_ext_gap_pos ha hN hy hu j r
          simp only [hr, ↓reduceIte] at h; exact h.le
    calc (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then u j - y r else 1)) *
          (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then 1 else y r - u j))
        ≤ (c_gap * ∏ j : Fin K, ∏ r : BlockExt N a K,
              (if r.1.val < a then v j - y r else 1)) *
            (Real.exp E_right * ∏ j : Fin K, ∏ r : BlockExt N a K,
              (if r.1.val < a then 1 else y r - v j)) :=
          mul_le_mul h_left h_right hR_nn (mul_nonneg hc_gap_nn hL_nn)
      _ = _ := by ring
  -- Combine Gaussian, Vandermonde, Exterior
  have hG_nn : 0 ≤ Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) := (Real.exp_pos _).le
  have hV_nn : 0 ≤ ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1) :=
    Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (hv_ch.1 p.2).le
  have hV_u_nn : 0 ≤ ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1) :=
    Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (hu_ch.1 p.2).le
  have hE_u_nn : 0 ≤ ∏ j : Fin K, ∏ r : BlockExt N a K,
      (if r.1.val < a then u j - y r else y r - u j) :=
    Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦
      (block_ext_gap_pos ha hN hy hu j r).le
  have hGV : Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
      (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) ≤
      (2 * Real.exp E_gauss) *
        (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
          (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1))) := by
    calc Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
            (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1))
        ≤ (Real.exp E_gauss * Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2)) *
            (2 * ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) :=
          mul_le_mul hG hV hV_u_nn (mul_nonneg (Real.exp_pos _).le hG_nn)
      _ = _ := by ring
  calc Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
        (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
        (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then u j - y r else y r - u j))
      ≤ ((2 * Real.exp E_gauss) *
          (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
            (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)))) *
          ((Real.exp E_right * c_gap) *
            ∏ j : Fin K, ∏ r : BlockExt N a K,
              (if r.1.val < a then v j - y r else y r - v j)) :=
        mul_le_mul hGV hE hE_u_nn (mul_nonneg (by positivity) (mul_nonneg hG_nn hV_nn))
    _ = _ := by ring

theorem condBlockWeight_le_rightWallShift {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {k_wall : ℕ} (hk_pos : 1 ≤ k_wall) (hk : k_wall < K) {α : ℝ}
    (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (hu_bd : ∀ j : Fin K, |u j| ≤ 3)
    (hkK_small : ((k_wall * K : ℕ) : ℝ) * (1 - α) ≤ 1 / 4)
    {c_gap : ℝ} (hc_gap_nn : 0 ≤ c_gap)
    (hgap_ratio : y (blockRightIdx hN) - u ⟨K - 1, by omega⟩ ≤
      c_gap * (y (blockRightIdx hN) -
        rightWallShiftMap k_wall hk α u ⟨K - 1, by omega⟩))
    {E_gauss E_left : ℝ}
    (hgauss : (3 / 2 : ℝ) * (N : ℝ) * (k_wall : ℝ) * (1 - α) *
        (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) ≤ E_gauss)
    (hleft : (k_wall : ℝ) * (1 - α) *
        (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) *
        (∑ r : BlockExt N a K, if r.1.val < a then
          (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) ≤ E_left) :
    condBlockWeight ha hN y u ≤
      ENNReal.ofReal (2 * Real.exp E_gauss * Real.exp E_left * c_gap) *
        condBlockWeight ha hN y (rightWallShiftMap k_wall hk α u) := by
  have hα0 : 0 < α := by linarith
  set T := rightWallShiftMap k_wall hk α
  set v := T u
  have hv : v ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) :=
    rightWallShiftMap_mem_blockChamber k_wall hk hα0 hα1 hu
  rw [condBlockWeight_eq_ofReal_condBlockWeightReal, condBlockWeight_eq_ofReal_condBlockWeightReal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [condBlockWeightReal_def, Set.indicator_of_mem hu,
    condBlockWeightReal_def, Set.indicator_of_mem hv]
  have hu_ch := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu
  have hv_ch := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hv
  have hv_bd : ∀ j : Fin K, |v j| ≤ 3 := fun j ↦ by
    dsimp only [v, T]; rw [rightWallShiftMap_apply]
    split_ifs
    · have h1 := abs_le.mp (hu_bd ⟨K - 1 - k_wall, by omega⟩)
      have h2 := abs_le.mp (hu_bd j)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · exact hu_bd j
  have hu_sub_v : ∀ j : Fin K, K - k_wall ≤ j.val →
      0 ≤ u j - v j ∧ u j - v j ≤
        (1 - α) * (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) := fun j hj ↦ by
    dsimp only [v, T]; rw [rightWallShiftMap_apply]; simp only [hj, ↓reduceIte]
    have hkj : u ⟨K - 1 - k_wall, by omega⟩ ≤ u j :=
      hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
    have hjR : u j ≤ u ⟨K - 1, by omega⟩ :=
      hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
    have heq : u j - ((1 - α) * u ⟨K - 1 - k_wall, by omega⟩ + α * u j) =
        (1 - α) * (u j - u ⟨K - 1 - k_wall, by omega⟩) := by ring
    rw [heq]
    exact ⟨mul_nonneg (by linarith) (by linarith),
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)⟩
  -- 1. Gaussian ratio
  have hG : Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) ≤
      Real.exp E_gauss * Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsum : ∑ j : Fin K, (v j ^ 2 - u j ^ 2) ≤
        6 * (k_wall : ℝ) * (1 - α) *
          (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) := by
      have hterm (j : Fin K) : v j ^ 2 - u j ^ 2 ≤
          if K - k_wall ≤ j.val then
            6 * (1 - α) * (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩)
          else 0 := by
        split_ifs with hj
        · obtain ⟨h0, hle⟩ := hu_sub_v j hj
          have hadd : |v j + u j| ≤ 6 := by
            linarith [abs_add_le (v j) (u j), hv_bd j, hu_bd j]
          calc v j ^ 2 - u j ^ 2 = (u j - v j) * (-(v j + u j)) := by ring
            _ ≤ (u j - v j) * 6 :=
                mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) hadd) h0
            _ ≤ ((1 - α) *
                  (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩)) * 6 := by
                gcongr
            _ = _ := by ring
        · dsimp only [v, T]; rw [rightWallShiftMap_apply]
          simp only [hj, ↓reduceIte, sub_self, le_rfl]
      calc ∑ j : Fin K, (v j ^ 2 - u j ^ 2)
          ≤ ∑ j : Fin K, (if K - k_wall ≤ j.val then
              6 * (1 - α) * (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) else 0) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (Finset.filter (fun j : Fin K ↦ K - k_wall ≤ j.val) Finset.univ).card *
              (6 * (1 - α) * (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩)) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k_wall : ℝ) *
              (6 * (1 - α) * (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩)) := by
            have hcard :
                (Finset.filter (fun j : Fin K ↦ K - k_wall ≤ j.val) Finset.univ).card ≤
                  k_wall := by
              let f : Fin k_wall → Fin K := fun m ↦ ⟨K - k_wall + m.val, by omega⟩
              have hsub : Finset.filter (fun j : Fin K ↦ K - k_wall ≤ j.val) Finset.univ ⊆
                  Finset.image f Finset.univ := fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_image.mpr
                  ⟨⟨j.val - (K - k_wall), by omega⟩, Finset.mem_univ _,
                    by ext; dsimp only [f]; omega⟩
              exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
            have hnn : 0 ≤ 6 * (1 - α) *
                (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) := by
              have hle : u ⟨K - 1 - k_wall, by omega⟩ ≤ u ⟨K - 1, by omega⟩ :=
                hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
              exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sub_nonneg.mpr hle)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hnn
        _ = _ := by ring
    have hdiff : -(N : ℝ) / 4 * ∑ j : Fin K, u j ^ 2 -
        (E_gauss + -(N : ℝ) / 4 * ∑ j : Fin K, v j ^ 2) =
        (N : ℝ) / 4 * ∑ j : Fin K, (v j ^ 2 - u j ^ 2) - E_gauss := by
      calc -(N : ℝ) / 4 * ∑ j : Fin K, u j ^ 2 -
            (E_gauss + -(N : ℝ) / 4 * ∑ j : Fin K, v j ^ 2)
          = (N : ℝ) / 4 * (∑ j : Fin K, v j ^ 2 - ∑ j : Fin K, u j ^ 2) - E_gauss := by ring
        _ = (N : ℝ) / 4 * ∑ j : Fin K, (v j ^ 2 - u j ^ 2) - E_gauss := by
            rw [Finset.sum_sub_distrib]
    linarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ (N : ℝ) / 4 by positivity)]
  -- 2. Vandermonde ratio
  have hV : ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1) ≤
      2 * ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1) := by
    let S_p : Finset {ij : Fin K × Fin K // ij.1 < ij.2} :=
      Finset.univ.filter fun p ↦ K - k_wall ≤ p.1.2.val
    have hpair (p : {ij : Fin K × Fin K // ij.1 < ij.2}) :
        u p.1.2 - u p.1.1 ≤ (if p ∈ S_p then α⁻¹ else 1) * (v p.1.2 - v p.1.1) := by
      have hp_lt := p.2
      simp only [S_p, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [v, T]; rw [rightWallShiftMap_apply, rightWallShiftMap_apply]
      by_cases hi : K - k_wall ≤ p.1.2.val <;> by_cases hj : K - k_wall ≤ p.1.1.val
      · simp only [hi, hj, ↓reduceIte]
        have heq : (1 - α) * u ⟨K - 1 - k_wall, by omega⟩ + α * u p.1.2 -
            ((1 - α) * u ⟨K - 1 - k_wall, by omega⟩ + α * u p.1.1) =
            α * (u p.1.2 - u p.1.1) := by ring
        rw [heq, ← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
      · simp only [hi, hj, ↓reduceIte]
        have hik : u p.1.1 ≤ u ⟨K - 1 - k_wall, by omega⟩ :=
          hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
        have hmul : α * (u p.1.2 - u p.1.1) ≤
            (1 - α) * u ⟨K - 1 - k_wall, by omega⟩ + α * u p.1.2 - u p.1.1 := by nlinarith
        calc u p.1.2 - u p.1.1 = α⁻¹ * (α * (u p.1.2 - u p.1.1)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
          _ ≤ α⁻¹ * ((1 - α) * u ⟨K - 1 - k_wall, by omega⟩ + α * u p.1.2 - u p.1.1) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα0.le)
      · exfalso; have := Fin.lt_def.mp hp_lt; omega
      · simp only [hi, hj, ↓reduceIte, one_mul, le_refl]
    have hprod_le : ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1) ≤
        ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          ((if p ∈ S_p then α⁻¹ else 1) * (v p.1.2 - v p.1.1)) :=
      Finset.prod_le_prod₀ (fun p _ ↦ sub_nonneg.mpr (hu_ch.1 p.2).le) (fun p _ ↦ hpair p)
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter] at hprod_le
    have hcard_le : S_p.card ≤ K * k_wall := by
      let f : Fin K × Fin k_wall → {ij : Fin K × Fin K // ij.1 < ij.2} := fun q ↦
        if h : q.1.val < K - k_wall + q.2.val then
          ⟨(q.1, ⟨K - k_wall + q.2.val, by omega⟩), h⟩
        else ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
      have hsub : S_p ⊆ Finset.image f Finset.univ := fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        refine Finset.mem_image.mpr
          ⟨(p.1.1, ⟨p.1.2.val - (K - k_wall), by omega⟩), Finset.mem_univ _, ?_⟩
        have hlt : p.1.1.val < K - k_wall + (p.1.2.val - (K - k_wall)) := by
          have := Fin.lt_def.mp p.2; omega
        dsimp only [f]; simp only [hlt, ↓reduceDIte]; ext <;> [rfl; (dsimp; omega)]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hpow_le : (α⁻¹ : ℝ) ^ S_p.card ≤ (α⁻¹ : ℝ) ^ (k_wall * K) :=
      pow_le_pow_right₀ (one_le_inv₀ hα0 |>.mpr hα1.le) (by linarith [mul_comm K k_wall])
    have h2_le := inv_rpow_le_exp_of_small hα_half hα1 hkK_small
    have hV_nn : 0 ≤ ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1) :=
      Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (hv_ch.1 p.2).le
    exact hprod_le.trans (mul_le_mul_of_nonneg_right (hpow_le.trans h2_le) hV_nn)
  -- 3. Exterior interaction ratio
  have hE : (∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then u j - y r else y r - u j)) ≤
      (Real.exp E_left * c_gap) *
        ∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then v j - y r else y r - v j) := by
    have h_right : ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then 1 else y r - u j) ≤
        c_gap * ∏ j : Fin K, ∏ r : BlockExt N a K,
          (if r.1.val < a then 1 else y r - v j) := by
      let jL : Fin K := ⟨K - 1, by omega⟩
      let rR := blockRightIdx hN
      have hfac (j : Fin K) (r : BlockExt N a K) :
          (if r.1.val < a then 1 else y r - u j) ≤
            (if j = jL ∧ r = rR then c_gap else 1) *
              (if r.1.val < a then 1 else y r - v j) := by
        split_ifs with h1 h2 h2
        · exfalso; have hrR : a + K ≤ rR.1.val := by
            dsimp only [rR]; rw [blockRightIdx_def]
          rw [h2.2] at h1; omega
        · rw [mul_one]
        · obtain ⟨rfl, rfl⟩ := h2; exact hgap_ratio
        · by_cases hj : K - k_wall ≤ j.val
          · have := (hu_sub_v j hj).1; linarith
          · have hvj : v j = u j := by
              dsimp only [v, T]; rw [rightWallShiftMap_apply]; simp only [hj, ↓reduceIte]
            rw [hvj, one_mul]
      have hprod : ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then 1 else y r - u j) ≤
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            ((if j = jL ∧ r = rR then c_gap else 1) *
              (if r.1.val < a then 1 else y r - v j)) :=
        Finset.prod_le_prod₀
          (fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
            split_ifs with hr
            · norm_num
            · have h := block_ext_gap_pos ha hN hy hu j r
              simp only [hr, ↓reduceIte] at h; exact h.le)
          fun j _ ↦ Finset.prod_le_prod₀ (fun r _ ↦ by
            split_ifs with hr
            · norm_num
            · have h := block_ext_gap_pos ha hN hy hu j r
              simp only [hr, ↓reduceIte] at h; exact h.le) (fun r _ ↦ hfac j r)
      simp_rw [Finset.prod_mul_distrib] at hprod
      have hconst : (∏ j : Fin K, ∏ r : BlockExt N a K,
          (if j = jL ∧ r = rR then c_gap else 1)) = c_gap := by
        have h_in (j : Fin K) : (∏ r : BlockExt N a K,
            (if j = jL ∧ r = rR then c_gap else 1)) = if j = jL then c_gap else 1 := by
          by_cases hj : j = jL
          · subst hj; simp
          · simp [hj]
        simp_rw [h_in]
        simp
      rwa [hconst] at hprod
    have h_left : ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then u j - y r else 1) ≤
        Real.exp E_left * ∏ j : Fin K, ∏ r : BlockExt N a K,
          (if r.1.val < a then v j - y r else 1) := by
      let d_w : ℝ := (1 - α) * (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩)
      have hdw_nn : 0 ≤ d_w := mul_nonneg (by linarith)
        (sub_nonneg.mpr (hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)))
      have hfac (j : Fin K) (r : BlockExt N a K) :
          (if r.1.val < a then u j - y r else 1) ≤
            Real.exp (if K - k_wall ≤ j.val ∧ r.1.val < a
              then d_w * (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) *
              (if r.1.val < a then v j - y r else 1) := by
        split_ifs with h1 h2 h2
        · have hyr : 0 < v j - y r := by
            have h := block_ext_gap_pos ha hN hy hv j r
            simp only [h1, ↓reduceIte] at h; exact h
          have hyuk : 0 < u ⟨K - 1 - k_wall, by omega⟩ - y r := by
            have h := block_ext_gap_pos ha hN hy hu ⟨K - 1 - k_wall, by omega⟩ r
            simp only [h1, ↓reduceIte] at h; exact h
          have hvj_ge : u ⟨K - 1 - k_wall, by omega⟩ ≤ v j := by
            dsimp only [v, T]; rw [rightWallShiftMap_apply]; simp only [h2.1, ↓reduceIte]
            have hkj : u ⟨K - 1 - k_wall, by omega⟩ ≤ u j :=
              hu_ch.1.monotone (by rw [Fin.le_def]; dsimp; omega)
            nlinarith
          have hgap_ge : u ⟨K - 1 - k_wall, by omega⟩ - y r ≤ v j - y r := by linarith
          have hstep : u j - y r = (v j - y r) * (1 + (u j - v j) / (v j - y r)) := by
            field_simp [hyr.ne']; ring
          have hexp_one := Real.add_one_le_exp ((u j - v j) / (v j - y r))
          have hfrac_le : (u j - v j) / (v j - y r) ≤
              d_w * (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ := by
            have hnum := (hu_sub_v j h2.1).2
            calc (u j - v j) / (v j - y r) ≤ d_w / (v j - y r) :=
                  div_le_div_of_nonneg_right hnum hyr.le
              _ ≤ d_w / (u ⟨K - 1 - k_wall, by omega⟩ - y r) :=
                  div_le_div_of_nonneg_left hdw_nn hyuk hgap_ge
              _ = d_w * (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ := div_eq_mul_inv _ _
          have hexp_le : 1 + (u j - v j) / (v j - y r) ≤
              Real.exp (d_w * (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹) := by
            linarith [Real.exp_le_exp.mpr hfrac_le]
          rw [hstep, mul_comm]
          exact mul_le_mul_of_nonneg_right hexp_le hyr.le
        · have hj_not : ¬(K - k_wall ≤ j.val) := fun hj ↦ h2 ⟨hj, h1⟩
          have hvj : v j = u j := by
            dsimp only [v, T]; rw [rightWallShiftMap_apply]; simp only [hj_not, ↓reduceIte]
          rw [Real.exp_zero, one_mul, hvj]
        · exfalso; exact h1 h2.2
        · rw [Real.exp_zero, one_mul]
      have hprod : ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then u j - y r else 1) ≤
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            (Real.exp (if K - k_wall ≤ j.val ∧ r.1.val < a
              then d_w * (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) *
              (if r.1.val < a then v j - y r else 1)) :=
        Finset.prod_le_prod₀
          (fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
            split_ifs with hr
            · have h := block_ext_gap_pos ha hN hy hu j r
              simp only [hr, ↓reduceIte] at h; exact h.le
            · norm_num)
          fun j _ ↦ Finset.prod_le_prod₀ (fun r _ ↦ by
            split_ifs with hr
            · have h := block_ext_gap_pos ha hN hy hu j r
              simp only [hr, ↓reduceIte] at h; exact h.le
            · norm_num) (fun r _ ↦ hfac j r)
      simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
      have hexp_bd : (∑ j : Fin K, ∑ r : BlockExt N a K,
          (if K - k_wall ≤ j.val ∧ r.1.val < a
            then d_w * (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0)) ≤ E_left := by
        have hsum_eq : (∑ j : Fin K, ∑ r : BlockExt N a K,
            (if K - k_wall ≤ j.val ∧ r.1.val < a
              then d_w * (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0)) =
            ((Finset.filter (fun j : Fin K ↦ K - k_wall ≤ j.val) Finset.univ).card : ℝ) *
              d_w * ∑ r : BlockExt N a K,
                (if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) := by
          have h1 (j : Fin K) : (∑ r : BlockExt N a K,
              (if K - k_wall ≤ j.val ∧ r.1.val < a
                then d_w * (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0)) =
              if K - k_wall ≤ j.val then d_w * ∑ r : BlockExt N a K,
                (if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0)
              else 0 := by
            by_cases hj : K - k_wall ≤ j.val
            · simp [hj, Finset.mul_sum]
            · simp [hj]
          simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]
          ring
        rw [hsum_eq]
        have hcard : (Finset.filter (fun j : Fin K ↦ K - k_wall ≤ j.val) Finset.univ).card ≤
            k_wall := by
          let f : Fin k_wall → Fin K := fun m ↦ ⟨K - k_wall + m.val, by omega⟩
          have hsub : Finset.filter (fun j : Fin K ↦ K - k_wall ≤ j.val) Finset.univ ⊆
              Finset.image f Finset.univ := fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_image.mpr
              ⟨⟨j.val - (K - k_wall), by omega⟩, Finset.mem_univ _,
                by ext; dsimp only [f]; omega⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hsum_nn : 0 ≤ ∑ r : BlockExt N a K,
            (if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) := by
          refine Finset.sum_nonneg fun r _ ↦ ?_
          split_ifs with hr
          · have h := block_ext_gap_pos ha hN hy hu ⟨K - 1 - k_wall, by omega⟩ r
            simp only [hr, ↓reduceIte] at h
            exact (inv_pos.mpr h).le
          · norm_num
        have hle_mul :
            ((Finset.filter (fun j : Fin K ↦ K - k_wall ≤ j.val) Finset.univ).card : ℝ) *
              d_w * ∑ r : BlockExt N a K,
                (if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) ≤
            (k_wall : ℝ) * d_w * ∑ r : BlockExt N a K,
              (if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hdw_nn) hsum_nn
        exact hle_mul.trans (by simpa [d_w, mul_assoc] using hleft)
      have hprod_v_nn : 0 ≤ ∏ j : Fin K, ∏ r : BlockExt N a K,
          (if r.1.val < a then v j - y r else 1) :=
        Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
          split_ifs with hr
          · have h := block_ext_gap_pos ha hN hy hv j r
            simp only [hr, ↓reduceIte] at h; exact h.le
          · norm_num
      exact hprod.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bd) hprod_v_nn)
    have hsplit (w : Fin K → ℝ) :
        (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then w j - y r else y r - w j)) =
        (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then w j - y r else 1)) *
        (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then 1 else y r - w j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit u, hsplit v]
    have hR_nn : 0 ≤ ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then 1 else y r - v j) :=
      Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
        split_ifs with hr
        · norm_num
        · have h := block_ext_gap_pos ha hN hy hv j r
          simp only [hr, ↓reduceIte] at h; exact h.le
    have hR_u_nn : 0 ≤ ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then 1 else y r - u j) :=
      Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
        split_ifs with hr
        · norm_num
        · have h := block_ext_gap_pos ha hN hy hu j r
          simp only [hr, ↓reduceIte] at h; exact h.le
    calc (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then u j - y r else 1)) *
          (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then 1 else y r - u j))
        ≤ (Real.exp E_left * ∏ j : Fin K, ∏ r : BlockExt N a K,
              (if r.1.val < a then v j - y r else 1)) *
            (c_gap * ∏ j : Fin K, ∏ r : BlockExt N a K,
              (if r.1.val < a then 1 else y r - v j)) :=
          mul_le_mul h_left h_right hR_u_nn (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg
            fun j _ ↦ Finset.prod_nonneg fun r _ ↦ by
              split_ifs with hr
              · have h := block_ext_gap_pos ha hN hy hv j r
                simp only [hr, ↓reduceIte] at h; exact h.le
              · norm_num))
      _ = _ := by ring
  -- Combine
  have hG_nn : 0 ≤ Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) := (Real.exp_pos _).le
  have hV_nn : 0 ≤ ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1) :=
    Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (hv_ch.1 p.2).le
  have hV_u_nn : 0 ≤ ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1) :=
    Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (hu_ch.1 p.2).le
  have hE_u_nn : 0 ≤ ∏ j : Fin K, ∏ r : BlockExt N a K,
      (if r.1.val < a then u j - y r else y r - u j) :=
    Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦
      (block_ext_gap_pos ha hN hy hu j r).le
  have hGV : Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
      (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) ≤
      (2 * Real.exp E_gauss) *
        (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
          (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1))) := by
    calc Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
            (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1))
        ≤ (Real.exp E_gauss * Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2)) *
            (2 * ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) :=
          mul_le_mul hG hV hV_u_nn (mul_nonneg (Real.exp_pos _).le hG_nn)
      _ = _ := by ring
  calc Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
        (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
        (∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then u j - y r else y r - u j))
      ≤ ((2 * Real.exp E_gauss) *
          (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
            (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)))) *
          ((Real.exp E_left * c_gap) *
            ∏ j : Fin K, ∏ r : BlockExt N a K,
              (if r.1.val < a then v j - y r else y r - v j)) :=
        mul_le_mul hGV hE hE_u_nn (mul_nonneg (by positivity) (mul_nonneg hG_nn hV_nn))
    _ = _ := by ring

end ProbabilityTheory

end
