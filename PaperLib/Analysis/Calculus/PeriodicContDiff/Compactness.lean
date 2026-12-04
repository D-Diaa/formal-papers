module

public import PaperLib.Analysis.Calculus.PeriodicContDiff.SecondOrder
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact Embeddings of Periodic $C^k$ Spaces

Establishes compactness of the canonical continuous linear inclusion operators
`PeriodicC1Space.toC0L`, `PeriodicC2Space.toC1L`, and `PeriodicC2Space.toC0L` whenever `0 < T` and
the target real normed vector space `E` is proper (`[ProperSpace E]`, hence complete and locally
compact with compact closed balls). Unlike periodic Hölder spaces, no regularity exponent loss is
required because boundedness of derivatives in `C_T^1` yields a uniform Lipschitz modulus on
`[0, T]`, allowing direct application of the Arzelà–Ascoli theorem after isometric restriction.

## Main declarations

* `PaperLib.PeriodicContDiff.PeriodicC1Space.isCompactOperator_toC0L`: compactness of the canonical
  inclusion `PeriodicC1Space.toC0L : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E` for `0 < T` and
  proper `E`.
* `PaperLib.PeriodicContDiff.PeriodicC2Space.isCompactOperator_toC1L`: compactness of the canonical
  inclusion `PeriodicC2Space.toC1L : PeriodicC2Space T E →L[ℝ] PeriodicC1Space T E` for `0 < T` and
  proper `E`.
* `PaperLib.PeriodicContDiff.PeriodicC2Space.isCompactOperator_toC0L`: compactness of the canonical
  inclusion `PeriodicC2Space.toC0L : PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E` for `0 < T` and
  proper `E`.
-/

public section

noncomputable section

open Metric Set Topology
open scoped BoundedContinuousFunction

namespace PaperLib.PeriodicContDiff

section CompactEmbeddings

private def restrictIcc {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : PeriodicC0Space T E) : (Set.Icc (0 : ℝ) T) →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Set.Icc (0 : ℝ) T ↦ u x.1)
    (u.continuous.comp continuous_subtype_val) ‖u‖ fun x ↦ u.norm_apply_le x.1

private theorem restrictIcc_apply {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : PeriodicC0Space T E) (x : Set.Icc (0 : ℝ) T) : restrictIcc u x = u x.1 := rfl

private theorem isometry_restrictIcc {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 < T) : Isometry (restrictIcc (T := T) (E := E)) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : restrictIcc u - restrictIcc v = restrictIcc (u - v) := by
    ext x
    simp [restrictIcc_apply]
  rw [hsub]
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ by
    rw [restrictIcc_apply]
    exact (u - v).norm_apply_le x.1) ?_
  refine PeriodicC0Space.norm_le_of_Icc_apply_le hT (norm_nonneg _) fun t ht ↦ ?_
  rw [← restrictIcc_apply (u - v) ⟨t, ht⟩]
  exact (restrictIcc (u - v)).norm_coe_le_norm ⟨t, ht⟩

/-- Compact embedding `PeriodicC1Space T E ↪ PeriodicC0Space T E` for `0 < T` and proper real
normed space `E`. -/
theorem PeriodicC1Space.isCompactOperator_toC0L {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (hT : 0 < T) :
    IsCompactOperator (PeriodicC1Space.toC0L (T := T) (E := E)) := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (PeriodicC1Space.toC0L (T := T) (E := E) :
      PeriodicC1Space T E →ₗ[ℝ] PeriodicC0Space T E) one_pos).2 ?_
  set B : Set (PeriodicC1Space T E) := closedBall 0 1
  set R : PeriodicC0Space T E → (Set.Icc (0 : ℝ) T →ᵇ E) := restrictIcc
  have hlip : ∀ u ∈ B, LipschitzWith 1 (u : ℝ → E) := fun u hu ↦ by
    refine lipschitzWith_of_nnNorm_deriv_le u.differentiable fun t ↦ ?_
    rw [u.deriv_eq, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    exact (u.derivC0.norm_apply_le t).trans
      (by rw [PeriodicC1Space.norm_def] at hu1; linarith [norm_nonneg u.toC0])
  have hA : TotallyBounded (R '' (PeriodicC1Space.toC0L '' B)) := by
    have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    refine (BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) 1)
      (isCompact_closedBall _ _) (R '' (PeriodicC1Space.toC0L '' B)) ?_ ?_).totallyBounded.subset
      subset_closure
    · rintro _ x ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      rw [mem_closedBall_zero_iff]
      simp only [R, restrictIcc_apply, PeriodicC1Space.toC0L_apply, PeriodicC1Space.toC0_apply]
      exact (u.toC0.norm_apply_le x.1).trans
        (by rw [PeriodicC1Space.norm_def] at hu1; linarith [norm_nonneg u.derivC0])
    · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ t)
        continuousAt_id.tendsto _ fun x y ↦ ?_
      rintro ⟨_, _, ⟨u, hu, rfl⟩, rfl⟩
      dsimp only
      simp only [R, restrictIcc_apply, PeriodicC1Space.toC0L_apply, PeriodicC1Space.toC0_apply]
      simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using (hlip u hu).dist_le_mul x.1 y.1
  exact (totallyBounded_image_iff (isometry_restrictIcc hT).isUniformInducing).1 hA

/-- Compact embedding `PeriodicC2Space T E ↪ PeriodicC1Space T E` for `0 < T` and proper real
normed space `E`. -/
theorem PeriodicC2Space.isCompactOperator_toC1L {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (hT : 0 < T) :
    IsCompactOperator (PeriodicC2Space.toC1L (T := T) (E := E)) := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (PeriodicC2Space.toC1L (T := T) (E := E) :
      PeriodicC2Space T E →ₗ[ℝ] PeriodicC1Space T E) one_pos).2 ?_
  let f₀ : PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E :=
    PeriodicC1Space.toC0L.comp PeriodicC2Space.toC1L
  let f₁ : PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E :=
    PeriodicC1Space.toC0L.comp PeriodicC2Space.derivC1L
  have hf₀ : IsCompactOperator (f₀ : PeriodicC2Space T E → PeriodicC0Space T E) :=
    (PeriodicC1Space.isCompactOperator_toC0L hT).comp_clm PeriodicC2Space.toC1L
  have hf₁ : IsCompactOperator (f₁ : PeriodicC2Space T E → PeriodicC0Space T E) :=
    (PeriodicC1Space.isCompactOperator_toC0L hT).comp_clm PeriodicC2Space.derivC1L
  obtain ⟨K₀, hK₀, hB₀⟩ := hf₀.image_closedBall_subset_compact 1
  obtain ⟨K₁, hK₁, hB₁⟩ := hf₁.image_closedBall_subset_compact 1
  let P : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E × PeriodicC0Space T E :=
    PeriodicC1Space.toC0L.prod PeriodicC1Space.derivC0L
  have hPanti : AntilipschitzWith 2 P :=
    AntilipschitzWith.of_le_mul_dist fun u v ↦ by
      rw [dist_eq_norm, PeriodicC1Space.norm_def, PeriodicC1Space.toC0_sub,
        PeriodicC1Space.derivC0_sub, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      simp only [P, ContinuousLinearMap.prod_apply, PeriodicC1Space.toC0L_apply,
        PeriodicC1Space.derivC0L_apply, NNReal.coe_ofNat]
      linarith [le_max_left ‖u.toC0 - v.toC0‖ ‖u.derivC0 - v.derivC0‖,
        le_max_right ‖u.toC0 - v.toC0‖ ‖u.derivC0 - v.derivC0‖]
  have hPind : IsUniformInducing P := hPanti.isUniformInducing P.uniformContinuous
  refine (totallyBounded_image_iff hPind).1 ((hK₀.prod hK₁).totallyBounded.subset ?_)
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  simp only [P, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_coe,
    PeriodicC1Space.toC0L_apply, PeriodicC1Space.derivC0L_apply, PeriodicC2Space.toC1L_apply]
  refine ⟨by
    simpa only [f₀, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      PeriodicC2Space.toC1L_apply, PeriodicC1Space.toC0L_apply] using hB₀ ⟨u, hu, rfl⟩, ?_⟩
  rw [u.toC1_derivC0_eq]
  simpa only [f₁, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    PeriodicC2Space.derivC1L_apply, PeriodicC1Space.toC0L_apply] using hB₁ ⟨u, hu, rfl⟩

/-- Compact embedding `PeriodicC2Space T E ↪ PeriodicC0Space T E` for `0 < T` and proper real
normed space `E`. -/
theorem PeriodicC2Space.isCompactOperator_toC0L {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (hT : 0 < T) :
    IsCompactOperator (PeriodicC2Space.toC0L (T := T) (E := E)) := by
  have hcomp :
      PeriodicC2Space.toC0L (T := T) (E := E) =
        PeriodicC1Space.toC0L.comp PeriodicC2Space.toC1L := by
    ext u t
    simp only [PeriodicC2Space.toC0L_apply, PeriodicC2Space.toC0_apply,
      ContinuousLinearMap.comp_apply, PeriodicC2Space.toC1L_apply, PeriodicC1Space.toC0L_apply,
      PeriodicC1Space.toC0_apply, PeriodicC2Space.toC1_apply]
  rw [hcomp]
  exact (PeriodicC2Space.isCompactOperator_toC1L hT).clm_comp _

end CompactEmbeddings

end PaperLib.PeriodicContDiff
