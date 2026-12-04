/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearFactorization
public import PaperLib.Analysis.LocallyConvex.SCBS

import PaperLib.Analysis.LocallyConvex.BanachDisk

/-!
# Nuclear Projective Tensor Products: SCBS Stability

This module establishes the Kızgut–Yurdakul stability theorem for the smallness up to a
complemented Banach subspace property (`HasSCBS`) under completed projective tensor products
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F` with a nuclear Fréchet first factor `E` over
`[RCLike 𝕜]`, together with a concrete nontrivial example on
`EuclideanSpace 𝕜 (Fin 2) ⊗̂_π EuclideanSpace 𝕜 (Fin 2)`.

## Main declarations

- `HasSCBS.completedProjectiveTensor_decomposition`: explicit 2-subspace topological complement
  `B ⊕ E₀` with `B` Banach on `LocallyConvex.CompletedProjectiveTensor 𝕜 E F` for any continuous
  factor seminorms and radius `ε > 0`.
- `HasSCBS.completedProjectiveTensor`: stability of `HasSCBS` under completed projective tensor
  products with a nuclear Fréchet factor.
- `hasSCBS_completedProjectiveTensor_euclideanSpace_fin_two`: nontriviality and `HasSCBS 𝕜` for
  `CompletedProjectiveTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))`.
-/

open Bornology Filter Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct

/-! ### SCBS stability for completed projective tensor products -/

section SCBSStability

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
  [HasSCBS 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F] [HasSCBS 𝕜 F]

/-- **Explicit SCBS decomposition on `CompletedProjectiveTensor 𝕜 E F`**: for any von Neumann
bounded subset `Ω`, continuous seminorms `p` on `E` and `r` on `F`, and `ε > 0`, there exist
topologically complementary subspaces `B, E₀ ≤ CompletedProjectiveTensor 𝕜 E F` with `B` a Banach
space (`IsNormableSpace 𝕜 B ∧ CompleteSpace B`) such that
`Ω ⊆ B + ((CompletedProjectiveTensor.seminorm hp hr).closedBall 0 ε ∩ E₀)`. -/
public theorem HasSCBS.completedProjectiveTensor_decomposition
    {Ω : Set (LocallyConvex.CompletedProjectiveTensor 𝕜 E F)} (hΩ : IsVonNBounded 𝕜 Ω)
    {p : Seminorm 𝕜 E} {r : Seminorm 𝕜 F} (hp : Continuous p) (hr : Continuous r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B E₀ : Submodule 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F),
      IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧ Submodule.IsTopCompl B E₀ ∧
        Ω ⊆ (B : Set _) +
          ((LocallyConvex.CompletedProjectiveTensor.seminorm hp hr).closedBall 0 ε ∩
            (E₀ : Set _)) := by
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 F›).t2Space
  obtain ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hΩ_sub⟩ :=
    IsNuclearSpace.exists_isVonNBounded_subset_closedAbsConvexHull_tmul hΩ
  obtain ⟨M₁, hM₁_pos, hM₁⟩ :=
    ((PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bounded.mp hΩ₁) ⟨p, hp⟩
  obtain ⟨M₂, hM₂_pos, hM₂⟩ :=
    ((PolynormableSpace.withSeminorms 𝕜 F).isVonNBounded_iff_seminorm_bounded.mp hΩ₂) ⟨r, hr⟩
  let δ : ℝ := min 1 (ε / (M₁ + M₂ + 3))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_div : δ ≤ ε / (M₁ + M₂ + 3) := min_le_right _ _
  obtain ⟨B₁, E₁, hB₁n, -, hB₁E₁, hΩ₁_dec⟩ :=
    HasSCBS.exists_banach_compl_closedBall (PolynormableSpace.withSeminorms 𝕜 E) hΩ₁ ⟨p, hp⟩ hδ_pos
  obtain ⟨B₂, E₂, hB₂n, -, hB₂E₂, hΩ₂_dec⟩ :=
    HasSCBS.exists_banach_compl_closedBall (PolynormableSpace.withSeminorms 𝕜 F) hΩ₂ ⟨r, hr⟩ hδ_pos
  let P₁ : E →L[𝕜] E := B₁.projectionL E₁ hB₁E₁
  let P₂ : F →L[𝕜] F := B₂.projectionL E₂ hB₂E₂
  have hP₁_idem : P₁.comp P₁ = P₁ := Submodule.isIdempotentElem_projectionL hB₁E₁
  have hP₂_idem : P₂.comp P₂ = P₂ := Submodule.isIdempotentElem_projectionL hB₂E₂
  let P := LocallyConvex.CompletedProjectiveTensor.map P₁ P₂
  let B : Submodule 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
    LinearMap.range P.toLinearMap
  let E₀ : Submodule 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
    LinearMap.ker P.toLinearMap
  have : IsNormableSpace 𝕜 (LinearMap.range P₁.toLinearMap) :=
    Submodule.range_projectionL hB₁E₁ ▸ hB₁n
  have : IsNormableSpace 𝕜 (LinearMap.range P₂.toLinearMap) :=
    Submodule.range_projectionL hB₂E₂ ▸ hB₂n
  obtain ⟨hBn, hBc⟩ :=
    LocallyConvex.CompletedProjectiveTensor.isNormableSpace_and_completeSpace_range_map_proj
      hP₁_idem hP₂_idem
  have hBE₀ : Submodule.IsTopCompl B E₀ :=
    LocallyConvex.CompletedProjectiveTensor.isTopCompl_range_ker_map hP₁_idem hP₂_idem
  refine ⟨B, E₀, hBn, hBc, hBE₀, ?_⟩
  let Q := ContinuousLinearMap.id 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) - P
  let s_pr := LocallyConvex.CompletedProjectiveTensor.seminorm hp hr
  let W : Set (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := s_pr.closedBall 0 ε ∩ (E₀ : Set _)
  have hW_closed : IsClosed W := by
    refine IsClosed.inter ?_ hBE₀.symm.isClosed
    rw [Seminorm.closedBall_zero_eq]
    exact isClosed_le (LocallyConvex.CompletedProjectiveTensor.continuous_seminorm hp hr)
      continuous_const
  have hW_abs : AbsConvex 𝕜 W := by
    refine ⟨balanced_iff_smul_mem.mpr fun c hc z ⟨hz1, hz2⟩ ↦ ⟨?_, E₀.smul_mem c hz2⟩,
      fun z₁ ⟨hz₁1, hz₁2⟩ z₂ ⟨hz₂1, hz₂2⟩ a b ha hb hab ↦
        ⟨?_, E₀.add_mem (E₀.smul_mem a hz₁2) (E₀.smul_mem b hz₂2)⟩⟩
    · rw [Seminorm.mem_closedBall_zero] at hz1 ⊢; rw [map_smul_eq_mul]
      exact (mul_le_mul hc hz1 (apply_nonneg s_pr z) zero_le_one).trans_eq (one_mul ε)
    · rw [Seminorm.mem_closedBall_zero] at hz₁1 hz₂1 ⊢
      have hnorm : ∀ c : 𝕜, 0 ≤ c → ‖c‖ = RCLike.re c := fun c hc ↦ by
        rw [RCLike.nonneg_iff] at hc
        have hcr : c = (RCLike.re c : 𝕜) := by conv_lhs => rw [← RCLike.re_add_im c, hc.2]; simp
        calc ‖c‖ = ‖(RCLike.re c : 𝕜)‖ := congrArg norm hcr
          _ = RCLike.re c := by rw [RCLike.norm_ofReal, abs_of_nonneg hc.1]
      have hre : RCLike.re a + RCLike.re b = 1 := by simpa using congr_arg RCLike.re hab
      calc s_pr (a • z₁ + b • z₂) ≤ ‖a‖ * s_pr z₁ + ‖b‖ * s_pr z₂ := by
            simpa [map_smul_eq_mul] using map_add_le_add s_pr (a • z₁) (b • z₂)
        _ ≤ ‖a‖ * ε + ‖b‖ * ε := by gcongr
        _ = (RCLike.re a + RCLike.re b) * ε := by rw [hnorm a ha, hnorm b hb]; ring
        _ = ε := by rw [hre, one_mul]
  have hpre_abs : AbsConvex 𝕜 (Q ⁻¹' W) :=
    ⟨balanced_iff_smul_mem.mpr fun c hc z hz ↦ by
        change Q (c • z) ∈ W; rw [map_smul]; exact hW_abs.1.smul_mem hc hz,
      hW_abs.2.linear_preimage Q.toLinearMap⟩
  have hgen_sub : Set.image2
      (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) Ω₁ Ω₂ ⊆ Q ⁻¹' W := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Seminorm.mem_closedBall_zero]
      obtain ⟨b₁, hb₁, e₁, ⟨he₁p, he₁E₁⟩, hx_eq⟩ := hΩ₁_dec hx
      obtain ⟨b₂, hb₂, e₂, ⟨he₂r, he₂E₂⟩, hy_eq⟩ := hΩ₂_dec hy
      have hP₁x : P₁ x = b₁ := by
        rw [← hx_eq, map_add, Submodule.projectionL_apply_left hB₁E₁ ⟨b₁, hb₁⟩,
          Submodule.projectionL_apply_eq_zero_of_mem_right hB₁E₁ he₁E₁, add_zero]
      have hP₂y : P₂ y = b₂ := by
        rw [← hy_eq, map_add, Submodule.projectionL_apply_left hB₂E₂ ⟨b₂, hb₂⟩,
          Submodule.projectionL_apply_eq_zero_of_mem_right hB₂E₂ he₂E₂, add_zero]
      have hpe₁ : p (x - P₁ x) ≤ δ := by
        rw [hP₁x, ← hx_eq, add_sub_cancel_left]; exact (Seminorm.mem_closedBall_zero p).mp he₁p
      have hre₂ : r (y - P₂ y) ≤ δ := by
        rw [hP₂y, ← hy_eq, add_sub_cancel_left]; exact (Seminorm.mem_closedBall_zero r).mp he₂r
      have hpb₁ : p (P₁ x) ≤ M₁ + 1 := by
        have h1 : p (P₁ x) ≤ p x + p (x - P₁ x) := by
          simpa [sub_sub_cancel] using map_sub_le_add p x (x - P₁ x)
        linarith [(hM₁ x hx).le, hpe₁, hδ_le_one]
      have hrb₂ : r (P₂ y) ≤ M₂ + 1 := by
        have h1 : r (P₂ y) ≤ r y + r (y - P₂ y) := by
          simpa [sub_sub_cancel] using map_sub_le_add r y (y - P₂ y)
        linarith [(hM₂ y hy).le, hre₂, hδ_le_one]
      have hδ_sq : δ * δ ≤ δ := by nlinarith
      have hprod_le : δ * (M₁ + M₂ + 3) ≤ ε := (le_div_iff₀ (by linarith)).mp hδ_le_div
      calc s_pr (Q (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y))
          ≤ p (P₁ x) * r (y - P₂ y) + p (x - P₁ x) * r (P₂ y) +
              p (x - P₁ x) * r (y - P₂ y) :=
            LocallyConvex.CompletedProjectiveTensor.seminorm_sub_map_proj_tmul_le hp hr P₁ P₂ x y
        _ ≤ (M₁ + 1) * δ + δ * (M₂ + 1) + δ * δ := by gcongr
        _ ≤ (M₁ + 1) * δ + δ * (M₂ + 1) + δ := by linarith
        _ = δ * (M₁ + M₂ + 3) := by ring
        _ ≤ ε := hprod_le
    · change P (Q (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)) = 0
      simp only [Q, sub_apply, ContinuousLinearMap.id_apply, map_sub]
      have hPP : P.comp P = P :=
        LocallyConvex.CompletedProjectiveTensor.map_comp_self_of_proj hP₁_idem hP₂_idem
      rw [← ContinuousLinearMap.comp_apply, hPP, sub_self]
  have hQ_sub : Ω ⊆ Q ⁻¹' W :=
    hΩ_sub.trans (closedAbsConvexHull_min hgen_sub hpre_abs (hW_closed.preimage Q.continuous))
  intro z hz
  exact ⟨P z, ⟨z, rfl⟩, Q z, hQ_sub hz, by change P z + (z - P z) = z; abel⟩

/-- **Kızgut–Yurdakul SCBS stability theorem**: if `E` is a nuclear Fréchet space with `HasSCBS 𝕜 E`
and `F` is a Fréchet space with `HasSCBS 𝕜 F` over `[RCLike 𝕜]`, then the completed projective
tensor product `LocallyConvex.CompletedProjectiveTensor 𝕜 E F` satisfies `HasSCBS 𝕜`. -/
public theorem HasSCBS.completedProjectiveTensor :
    HasSCBS 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := by
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  obtain ⟨r, hr_mono, hr⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := F)
  exact hasSCBS_of_withSeminorms_monotone
    (hp.completedProjectiveTensor_monotone hr hp_mono hr_mono)
    (completedProjectiveTensor_seminorm_monotone hp hr hp_mono hr_mono) fun Ω hΩ k₀ ε hε ↦
      HasSCBS.completedProjectiveTensor_decomposition hΩ
        (hp.continuous_seminorm k₀) (hr.continuous_seminorm k₀) hε

end SCBSStability

/-! ### Concrete example -/

section Example

/-- `LocallyConvex.CompletedProjectiveTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2))
(EuclideanSpace 𝕜 (Fin 2))` is nontrivial and satisfies `HasSCBS 𝕜`. -/
public theorem hasSCBS_completedProjectiveTensor_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (LocallyConvex.CompletedProjectiveTensor 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))) ∧
    HasSCBS 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))) := by
  have : IsFrechetSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
    (isFrechetSpace_euclideanSpace_fin_two 𝕜).2
  have : IsNuclearSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
    (isNuclearSpace_euclideanSpace_fin_two 𝕜).2
  have : HasSCBS 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
    hasSCBS_euclideanSpace_fin_two 𝕜
  exact ⟨(nontrivial_completedProjectiveTensor_euclideanSpace_fin_two 𝕜).1,
    HasSCBS.completedProjectiveTensor⟩

end Example
