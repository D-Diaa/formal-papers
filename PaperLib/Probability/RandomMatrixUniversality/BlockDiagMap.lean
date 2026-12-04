/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockDisintegration
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Diagonal Diffeomorphism Change of Variables on `blockChamber`

Establishes exact Bochner and Lebesgue change-of-variables formulas on `blockChamber K yL yR`
under coordinatewise strictly increasing `C¹` maps `u ↦ (j ↦ Φ (u j))`, with Jacobian
determinant `∏ j : Fin K, Φ' (u j)`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace ProbabilityTheory

/-- Coordinatewise diagonal map `u ↦ (j ↦ Φ (u j))` on `Fin K → ℝ`. -/
@[expose] def blockDiagMap {K : ℕ} (Φ : ℝ → ℝ) (u : Fin K → ℝ) : Fin K → ℝ :=
  fun j ↦ Φ (u j)

theorem blockDiagMap_def {K : ℕ} (Φ : ℝ → ℝ) (u : Fin K → ℝ) :
    blockDiagMap Φ u = fun j ↦ Φ (u j) := rfl

@[simp] theorem blockDiagMap_apply {K : ℕ} (Φ : ℝ → ℝ) (u : Fin K → ℝ) (j : Fin K) :
    blockDiagMap Φ u j = Φ (u j) := rfl

/-- Strict monotonicity + continuity + boundary matching maps `blockChamber K yL yR` bijectively
onto `blockChamber K yL' yR'`. -/
theorem blockDiagMap_image_blockChamber {K : ℕ} {Φ : ℝ → ℝ}
    (hΦ_mono : StrictMono Φ) (hΦ_cont : Continuous Φ)
    {yL yR yL' yR' : ℝ} (hL : Φ yL = yL') (hR : Φ yR = yR') :
    blockDiagMap Φ '' blockChamber K yL yR = blockChamber K yL' yR' := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [blockChamber_def] at hu ⊢
    refine ⟨fun {i j} hij ↦ hΦ_mono (hu.1 hij), fun j ↦ ?_⟩
    exact ⟨hL ▸ hΦ_mono (hu.2 j).1, hR ▸ hΦ_mono (hu.2 j).2⟩
  · intro hv
    rw [blockChamber_def] at hv
    have himg : ∀ j : Fin K, ∃ s ∈ Ioo yL yR, Φ s = v j := fun j ↦ by
      have hvj : v j ∈ Ioo (Φ yL) (Φ yR) := ⟨hL.symm ▸ (hv.2 j).1, hR.symm ▸ (hv.2 j).2⟩
      rcases le_total yL yR with hLR | hRL
      · have hmem : v j ∈ Icc (Φ yL) (Φ yR) := Ioo_subset_Icc_self hvj
        obtain ⟨s, hs, hEq⟩ := intermediate_value_Icc hLR hΦ_cont.continuousOn hmem
        have hs_oo : s ∈ Ioo yL yR := by
          refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
          · rintro rfl; exact hvj.1.ne hEq
          · rintro rfl; exact hvj.2.ne' hEq
        exact ⟨s, hs_oo, hEq⟩
      · exact False.elim ((hvj.1.trans hvj.2).not_ge (hΦ_mono.monotone hRL))
    choose u hu_oo hu_eq using himg
    refine ⟨u, ?_, funext hu_eq⟩
    rw [blockChamber_def]
    refine ⟨fun {i j} hij ↦ ?_, hu_oo⟩
    by_contra hle
    push Not at hle
    have hΦ_le : Φ (u j) ≤ Φ (u i) := hΦ_mono.monotone hle
    rw [hu_eq j, hu_eq i] at hΦ_le
    exact (hv.1 hij).not_ge hΦ_le

/-- Coordinatewise `HasFDerivAt` for `blockDiagMap Φ`. -/
theorem hasFDerivAt_blockDiagMap {K : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ t, HasDerivAt Φ (Φ' t) t) (u : Fin K → ℝ) :
    HasFDerivAt (blockDiagMap Φ)
      (ContinuousLinearMap.pi fun j ↦
        Φ' (u j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) u := by
  rw [hasFDerivAt_pi]
  intro j
  have hproj : HasFDerivAt (fun v : Fin K → ℝ ↦ v j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j).hasFDerivAt
  have hcomp := (hΦ (u j)).hasFDerivAt.comp u hproj
  have heq : Φ' (u j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j =
      ContinuousLinearMap.toSpanSingleton ℝ (Φ' (u j)) ∘SL
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j := by
    ext v; simp [mul_comm]
  rw [heq]
  exact hcomp

/-- Determinant of a diagonal `ContinuousLinearMap.pi` on `Fin K → ℝ` equals `∏ j, d j`. -/
theorem det_pi_smul_proj {K : ℕ} (d : Fin K → ℝ) :
    (ContinuousLinearMap.pi fun j ↦
      d j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j).det =
      ∏ j : Fin K, d j := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' ((ContinuousLinearMap.pi fun j ↦
      d j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) :
        (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ)) = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [hmat, Matrix.det_diagonal]

/-- Lebesgue change of variables on `blockChamber` under `blockDiagMap Φ`. -/
theorem lintegral_blockChamber_comp_blockDiagMap {K : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ_der : ∀ t, HasDerivAt Φ (Φ' t) t) (hΦ'_pos : ∀ t, 0 < Φ' t)
    {yL yR yL' yR' : ℝ} (hL : Φ yL = yL') (hR : Φ yR = yR')
    (g : (Fin K → ℝ) → ℝ≥0∞) :
    ∫⁻ v in blockChamber K yL' yR', g v ∂volume =
      ∫⁻ u in blockChamber K yL yR,
        ENNReal.ofReal (∏ j : Fin K, Φ' (u j)) * g (blockDiagMap Φ u) ∂volume := by
  have hΦ_mono : StrictMono Φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hΦ_der t).deriv]; exact hΦ'_pos t
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦ (hΦ_der t).continuousAt
  have hInj : InjOn (blockDiagMap Φ) (blockChamber K yL yR) := fun u _ v _ huv ↦
    funext fun j ↦ hΦ_mono.injective (congrFun huv j)
  rw [← blockDiagMap_image_blockChamber hΦ_mono hΦ_cont hL hR,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (isOpen_blockChamber K yL yR).measurableSet
      (fun u _ ↦ (hasFDerivAt_blockDiagMap hΦ_der u).hasFDerivWithinAt) hInj g]
  refine setLIntegral_congr_fun (isOpen_blockChamber K yL yR).measurableSet fun u _ ↦ ?_
  rw [det_pi_smul_proj, abs_of_pos (Finset.prod_pos fun j _ ↦ hΦ'_pos (u j))]

/-- Bochner change of variables on `blockChamber` under `blockDiagMap Φ`. -/
theorem integral_blockChamber_comp_blockDiagMap {K : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ_der : ∀ t, HasDerivAt Φ (Φ' t) t) (hΦ'_pos : ∀ t, 0 < Φ' t)
    {yL yR yL' yR' : ℝ} (hL : Φ yL = yL') (hR : Φ yR = yR')
    (g : (Fin K → ℝ) → ℝ) :
    ∫ v in blockChamber K yL' yR', g v ∂volume =
      ∫ u in blockChamber K yL yR,
        (∏ j : Fin K, Φ' (u j)) * g (blockDiagMap Φ u) ∂volume := by
  have hΦ_mono : StrictMono Φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hΦ_der t).deriv]; exact hΦ'_pos t
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦ (hΦ_der t).continuousAt
  have hInj : InjOn (blockDiagMap Φ) (blockChamber K yL yR) := fun u _ v _ huv ↦
    funext fun j ↦ hΦ_mono.injective (congrFun huv j)
  rw [← blockDiagMap_image_blockChamber hΦ_mono hΦ_cont hL hR,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_blockChamber K yL yR).measurableSet
      (fun u _ ↦ (hasFDerivAt_blockDiagMap hΦ_der u).hasFDerivWithinAt) hInj g]
  refine setIntegral_congr_fun (isOpen_blockChamber K yL yR).measurableSet fun u _ ↦ ?_
  rw [det_pi_smul_proj, abs_of_pos (Finset.prod_pos fun j _ ↦ hΦ'_pos (u j)), smul_eq_mul]

end ProbabilityTheory
