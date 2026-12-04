/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HeatKernelSym
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hilbert Space of Middle-Degree Forms and the Compact Heat Operator

Given a finite normal frame cover `C : NormalFrameCover hdim o` of a closed oriented Riemannian
manifold `(M, g, o)` of dimension `4 * k`, this module constructs the `L²` Hilbert space of
middle-degree `2k`-forms by embedding `RoughForm 𝓘(ℝ, E) M ℝ (2 * k)` isometrically into the
patch-indexed `L²` space `MeasureTheory.Lp (FormPatchSpace C) 2 (riemannianVolume 𝓘(ℝ, E) M)`
using the `L²`-normalized partition-of-unity weights `l2Weight C r`.

## Main definitions and results

* `TauCeti.FormPatchSpace`, `TauCeti.FormL2Ambient`, `TauCeti.FormL2Subspace`: finite-dimensional
  patch fiber, ambient `L²` space, and closed subspace spanned by smooth `2k`-forms.
* `TauCeti.formEmbed`, `TauCeti.formToL2`, `TauCeti.smoothToSubspace`: isometric `L²` embedding
  whose range is dense in `FormL2Subspace C`.
* `TauCeti.hodgeStarH`: the bounded self-adjoint involutive Hodge star on `FormL2Subspace C`.
* `TauCeti.heatLift`, `TauCeti.heatLift_inner`: the integral lift of an ambient `L²` element to a
  `C^∞` `2k`-form, satisfying the master reproducing-kernel identity
  `⟨heatLift C t u x, v⟩ = ⟪u, kernelForm C hk ht x v⟫_ℝ`.
* `TauCeti.heatOpH`: the bounded, symmetric, Hodge-star-commuting, injective, Hilbert–Schmidt
  (hence compact) heat semigroup on `FormL2Subspace C`.
* `TauCeti.hasSum_inner_heatLift_mul`, `TauCeti.hasSum_formNorm_heatLift_sq`: exact Parseval /
  Mercer kernel sums for any Hilbert basis of `FormL2Subspace C`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open PaperLib.Geometry.IndexTheory
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace TauCeti

open PaperLib (NormalFramePatch)

section HeatHilbertSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-! ### 1. Weighted `L²` embedding and the Hilbert space `FormL2Subspace` -/

/-- Fiber space of patch-indexed exterior algebra vectors, equipped with the `ℓ²` inner product. -/
abbrev FormPatchSpace (C : NormalFrameCover hdim o) : Type :=
  PiLp 2 (fun _ : Fin C.numPatches ↦ ExteriorSpace (4 * k))

/-- `L²`-normalized partition-of-unity weight `w_r(x) = ρ_r(x) / √(∑_j ρ_j(x)²)`. -/
def l2Weight (C : NormalFrameCover hdim o) (r : Fin C.numPatches) (x : M) : ℝ :=
  C.pou r x / Real.sqrt (∑ j : Fin C.numPatches, (C.pou j x) ^ 2)

theorem sum_pou_sq_pos (C : NormalFrameCover hdim o) (x : M) :
    0 < ∑ j : Fin C.numPatches, (C.pou j x) ^ 2 := by
  obtain ⟨i, hi⟩ := C.exists_mem_support x
  have hne : C.pou i x ≠ 0 := by simpa [Function.mem_support] using hi
  have hpos : 0 < (C.pou i x) ^ 2 := sq_pos_of_ne_zero hne
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ sq_nonneg (C.pou j x))
    (Finset.mem_univ i))

theorem l2Weight_nonneg (C : NormalFrameCover hdim o) (r : Fin C.numPatches) (x : M) :
    0 ≤ l2Weight C r x :=
  div_nonneg (C.pou.nonneg r x) (Real.sqrt_nonneg _)

@[simp]
theorem sum_l2Weight_sq (C : NormalFrameCover hdim o) (x : M) :
    ∑ r : Fin C.numPatches, (l2Weight C r x) ^ 2 = 1 := by
  have hpos := sum_pou_sq_pos C x
  have hterm : ∀ r : Fin C.numPatches,
      (l2Weight C r x) ^ 2 = (C.pou r x) ^ 2 / ∑ j : Fin C.numPatches, (C.pou j x) ^ 2 := by
    intro r
    rw [l2Weight, div_pow, Real.sq_sqrt hpos.le]
  simp_rw [hterm]
  rw [← Finset.sum_div, div_self hpos.ne']

theorem l2Weight_le_one (C : NormalFrameCover hdim o) (r : Fin C.numPatches) (x : M) :
    l2Weight C r x ≤ 1 := by
  have hsq : (l2Weight C r x) ^ 2 ≤ 1 := by
    rw [← sum_l2Weight_sq C x]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (l2Weight C j x)) (Finset.mem_univ r)
  have hnn := l2Weight_nonneg C r x
  nlinarith

theorem continuous_l2Weight (C : NormalFrameCover hdim o) (r : Fin C.numPatches) :
    Continuous (l2Weight C r) := by
  refine Continuous.div (C.pou r).2.continuous ?_
    fun x ↦ (Real.sqrt_pos.mpr (sum_pou_sq_pos C x)).ne'
  exact (continuous_finsetSum Finset.univ fun j _ ↦ (C.pou j).2.continuous.pow 2).sqrt

theorem l2Weight_eq_zero_of_notMem_tsupport (C : NormalFrameCover hdim o)
    (r : Fin C.numPatches) {x : M} (hx : x ∉ tsupport (C.pou r)) :
    l2Weight C r x = 0 := by
  rw [l2Weight, image_eq_zero_of_notMem_tsupport hx, zero_div]

theorem l2Weight_eq_zero_of_notMem_frameSet (C : NormalFrameCover hdim o)
    (r : Fin C.numPatches) {x : M} (hx : x ∉ (C.patch r).frameSet) :
    l2Weight C r x = 0 :=
  l2Weight_eq_zero_of_notMem_tsupport C r fun hmem ↦
    hx ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hmem))

/-- Isometric pointwise embedding of a rough `2k`-form into `FormPatchSpace C` using the
`L²`-normalized partition weights `l2Weight C r` and local orthonormal frames of `C`. -/
def formEmbed (C : NormalFrameCover hdim o)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (x : M) : FormPatchSpace C :=
  WithLp.toLp 2 fun r : Fin C.numPatches ↦
    @dite _ (x ∈ (C.patch r).frameSet) (Classical.propDecidable _)
      (fun hx ↦ l2Weight C r x • formToExt ((C.patch r).frameBasisAt hx) (2 * k) (α x))
      (fun _ ↦ 0)

theorem formEmbed_apply_of_mem (C : NormalFrameCover hdim o)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (r : Fin C.numPatches) {x : M}
    (hx : x ∈ (C.patch r).frameSet) :
    formEmbed C α x r =
      l2Weight C r x • formToExt ((C.patch r).frameBasisAt hx) (2 * k) (α x) := by
  change (@dite _ (x ∈ (C.patch r).frameSet) (Classical.propDecidable _) _ _) = _
  simp only [hx, ↓reduceDIte]

theorem formEmbed_apply_of_notMem (C : NormalFrameCover hdim o)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (r : Fin C.numPatches) {x : M}
    (hx : x ∉ (C.patch r).frameSet) :
    formEmbed C α x r = 0 := by
  change (@dite _ (x ∈ (C.patch r).frameSet) (Classical.propDecidable _) _ _) = 0
  simp only [hx, ↓reduceDIte]

@[simp]
theorem formEmbed_zero (C : NormalFrameCover hdim o) (x : M) :
    formEmbed C (0 : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) x = 0 := by
  ext r S
  by_cases hx : x ∈ (C.patch r).frameSet
  · rw [formEmbed_apply_of_mem C _ r hx]; simp
  · rw [formEmbed_apply_of_notMem C _ r hx]; simp

theorem formEmbed_add (C : NormalFrameCover hdim o)
    (α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (x : M) :
    formEmbed C (α + β) x = formEmbed C α x + formEmbed C β x := by
  ext r S
  by_cases hx : x ∈ (C.patch r).frameSet
  · simp only [PiLp.add_apply, formEmbed_apply_of_mem C _ r hx, Pi.add_apply, map_add, smul_add]
  · simp only [PiLp.add_apply, formEmbed_apply_of_notMem C _ r hx, add_zero]

theorem formEmbed_sub (C : NormalFrameCover hdim o)
    (α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (x : M) :
    formEmbed C (α - β) x = formEmbed C α x - formEmbed C β x := by
  ext r S
  by_cases hx : x ∈ (C.patch r).frameSet
  · simp only [PiLp.sub_apply, formEmbed_apply_of_mem C _ r hx, Pi.sub_apply, map_sub, smul_sub]
  · simp only [PiLp.sub_apply, formEmbed_apply_of_notMem C _ r hx, sub_zero]

theorem formEmbed_smul (C : NormalFrameCover hdim o) (c : ℝ)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (x : M) :
    formEmbed C (c • α) x = c • formEmbed C α x := by
  ext r S
  by_cases hx : x ∈ (C.patch r).frameSet
  · simp only [PiLp.smul_apply, formEmbed_apply_of_mem C _ r hx, Pi.smul_apply, map_smul,
      smul_comm (l2Weight C r x) c]
  · simp only [PiLp.smul_apply, formEmbed_apply_of_notMem C _ r hx, smul_zero]

theorem inner_formEmbed (C : NormalFrameCover hdim o)
    (α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (x : M) :
    ⟪formEmbed C α x, formEmbed C β x⟫_ℝ =
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x) (β x) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ r : Fin C.numPatches,
      ⟪formEmbed C α x r, formEmbed C β x r⟫_ℝ =
        (l2Weight C r x) ^ 2 *
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x) (β x) := fun r ↦ by
    by_cases hx : x ∈ (C.patch r).frameSet
    · rw [formEmbed_apply_of_mem C α r hx, formEmbed_apply_of_mem C β r hx,
        real_inner_smul_left, real_inner_smul_right,
        inner_formToExt ((C.patch r).frameBasisAt hx) (2 * k)]
      ring
    · rw [formEmbed_apply_of_notMem C α r hx, inner_zero_left,
        l2Weight_eq_zero_of_notMem_frameSet C r hx]
      ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, sum_l2Weight_sq, one_mul]

theorem norm_formEmbed (C : NormalFrameCover hdim o)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (x : M) :
    ‖formEmbed C α x‖ = formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x) := by
  have hsq : ‖formEmbed C α x‖ ^ 2 =
      (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_formEmbed, formNorm_sq]
  have h1 := norm_nonneg (formEmbed C α x)
  have h2 := formNorm_nonneg (2 * k) (α x)
  nlinarith

theorem continuous_formEmbed (C : NormalFrameCover hdim o)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    Continuous (formEmbed C α) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin C.numPatches ↦ ExteriorSpace (4 * k))).comp
    (continuous_pi fun r ↦ continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  by_cases hx₀ : x₀ ∈ (C.patch r).frameSet
  · have hframe : ContinuousAt (formToExtFrame (C.patch r).frame (2 * k) α) x₀ :=
      ((PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch (C.patch r) (by simp) hα
        ).continuousOn).continuousAt ((C.patch r).isOpen_frameSet.mem_nhds hx₀)
    have hmul : ContinuousAt
        (fun x ↦ l2Weight C r x • formToExtFrame (C.patch r).frame (2 * k) α x) x₀ :=
      (continuous_l2Weight C r).continuousAt.smul hframe
    refine hmul.congr ?_
    filter_upwards [(C.patch r).isOpen_frameSet.mem_nhds hx₀] with x hx
    change l2Weight C r x • formToExtFrame (C.patch r).frame (2 * k) α x = formEmbed C α x r
    rw [formEmbed_apply_of_mem C α r hx,
      formToExtFrame_eq_formToExt (C.patch r).isLocalFrame (C.patch r).orthonormal (2 * k) α hx,
      frameOrthonormalBasis_eq_frameBasisAt (C.patch r) hx]
  · have hnot : x₀ ∉ tsupport (C.pou r) := fun hmem ↦
      hx₀ ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hmem))
    have hopen : IsOpen (tsupport (C.pou r))ᶜ := (isClosed_tsupport _).isOpen_compl
    refine (continuousAt_const (y := (0 : ExteriorSpace (4 * k)))).congr ?_
    filter_upwards [hopen.mem_nhds hnot] with x hx
    change (0 : ExteriorSpace (4 * k)) = formEmbed C α x r
    by_cases hxr : x ∈ (C.patch r).frameSet
    · rw [formEmbed_apply_of_mem C α r hxr, l2Weight_eq_zero_of_notMem_tsupport C r hx, zero_smul]
    · rw [formEmbed_apply_of_notMem C α r hxr]

/-- Fiberwise Hodge star on `FormPatchSpace C` applying `hodgeStarExt (4 * k)` componentwise. -/
def hodgeStarW (C : NormalFrameCover hdim o) : FormPatchSpace C →L[ℝ] FormPatchSpace C :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun r : Fin C.numPatches ↦ hodgeStarExt (4 * k) (v r)
      map_add' := fun u v ↦ by ext r S; simp [map_add]
      map_smul' := fun c v ↦ by ext r S; simp [map_smul] }

theorem hodgeStarW_apply (C : NormalFrameCover hdim o) (v : FormPatchSpace C)
    (r : Fin C.numPatches) :
    hodgeStarW C v r = hodgeStarExt (4 * k) (v r) := by
  rfl

theorem hodgeStarW_formEmbed (C : NormalFrameCover hdim o)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) (x : M) :
    hodgeStarW C (formEmbed C α x) =
      formEmbed C (RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α) x := by
  apply PiLp.ext; intro r
  rw [hodgeStarW_apply]
  by_cases hx : x ∈ (C.patch r).frameSet
  · rw [formEmbed_apply_of_mem C α r hx, formEmbed_apply_of_mem C _ r hx, map_smul,
      RoughForm.hodgeStar_apply]
    congr 1
    let _ := o.fact_finrank_tangentSpace x
    have hpos : (o.orientationAt x).volumeForm ((C.patch r).frameBasisAt hx) = 1 := by
      have h1 := (C.patch r).posOriented_frameBasisAt hx
      simpa [riemannianVolumeForm_apply] using h1
    have hstar := formToExt_formHodgeStar_general (o.orientationAt x)
      ((C.patch r).frameBasisAt hx) hpos
      ((by omega : 2 * k + 2 * k = 4 * k).trans (o.fact_finrank_tangentSpace x).out.symm) (α x)
    exact hstar.symm
  · rw [formEmbed_apply_of_notMem C α r hx, formEmbed_apply_of_notMem C _ r hx, map_zero]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Ambient `L²` Hilbert space of patch-indexed exterior-algebra-valued functions on `M`. -/
abbrev FormL2Ambient (C : NormalFrameCover hdim o) :=
  MeasureTheory.Lp (FormPatchSpace C) 2 (riemannianVolume 𝓘(ℝ, E) M)

theorem memLp_formEmbed (C : NormalFrameCover hdim o)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    MemLp (formEmbed C α) 2 (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_formEmbed C hα).continuousOn
  exact MemLp.of_bound (continuous_formEmbed C hα).aestronglyMeasurable B
    (ae_of_all _ fun x ↦ hB x (Set.mem_univ x))

/-- Embed a continuous `2k`-form into `FormL2Ambient C`. -/
def formToL2 (C : NormalFrameCover hdim o)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    FormL2Ambient C :=
  (memLp_formEmbed C hα).toLp (formEmbed C α)

theorem formToL2_ae_eq (C : NormalFrameCover hdim o)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    (formToL2 C hα : M → FormPatchSpace C) =ᵐ[riemannianVolume 𝓘(ℝ, E) M] formEmbed C α :=
  MemLp.coeFn_toLp (memLp_formEmbed C hα)

theorem inner_formToL2 (C : NormalFrameCover hdim o)
    {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β) :
    ⟪formToL2 C hα, formToL2 C hβ⟫_ℝ =
      ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x) (β x)
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [formToL2_ae_eq C hα, formToL2_ae_eq C hβ] with x h1 h2
  rw [h1, h2, inner_formEmbed]

theorem norm_sq_formToL2 (C : NormalFrameCover hdim o)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    ‖formToL2 C hα‖ ^ 2 =
      ∫ x, (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x)) ^ 2
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [← real_inner_self_eq_norm_sq, inner_formToL2]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (formNorm_sq (2 * k) (α x)).symm)

theorem formToL2_zero (C : NormalFrameCover hdim o) :
    formToL2 C ((0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)).isSmoothForm.of_le (by simp)) = 0 := by
  apply Lp.ext
  filter_upwards [formToL2_ae_eq C _, Lp.coeFn_zero (FormPatchSpace C) 2
    (riemannianVolume 𝓘(ℝ, E) M)] with x h1 h2
  rw [h1, h2]
  exact formEmbed_zero C x

theorem formToL2_add (C : NormalFrameCover hdim o)
    {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β)
    (hαβ : IsSmoothForm 𝓘(ℝ, E) 0 (α + β)) :
    formToL2 C hαβ = formToL2 C hα + formToL2 C hβ := by
  apply Lp.ext
  filter_upwards [formToL2_ae_eq C hαβ, formToL2_ae_eq C hα, formToL2_ae_eq C hβ,
    Lp.coeFn_add (formToL2 C hα) (formToL2 C hβ)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, formEmbed_add]

theorem formToL2_sub (C : NormalFrameCover hdim o)
    {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β)
    (hαβ : IsSmoothForm 𝓘(ℝ, E) 0 (α - β)) :
    formToL2 C hαβ = formToL2 C hα - formToL2 C hβ := by
  apply Lp.ext
  filter_upwards [formToL2_ae_eq C hαβ, formToL2_ae_eq C hα, formToL2_ae_eq C hβ,
    Lp.coeFn_sub (formToL2 C hα) (formToL2 C hβ)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3, formEmbed_sub]

theorem formToL2_smul (C : NormalFrameCover hdim o) (c : ℝ)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hcα : IsSmoothForm 𝓘(ℝ, E) 0 (c • α)) :
    formToL2 C hcα = c • formToL2 C hα := by
  apply Lp.ext
  filter_upwards [formToL2_ae_eq C hcα, formToL2_ae_eq C hα,
    Lp.coeFn_smul c (formToL2 C hα)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, formEmbed_smul]

theorem eq_of_formToL2_eq (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β)
    (heq : formToL2 C hα = formToL2 C hβ) : α = β := by
  let _ : NeZero (4 * k) := ⟨by omega⟩
  have hsub : IsSmoothForm 𝓘(ℝ, E) 0 (α - β) := isSmoothForm_sub_mid hα hβ
  have hzero : formToL2 C hsub = 0 := by
    rw [formToL2_sub C hα hβ hsub, heq, sub_self]
  have hint : ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      ((α - β) x) ((α - β) x) ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    rw [← inner_formToL2 C hsub hsub, hzero, inner_zero_left]
  exact sub_eq_zero.mp (eq_zero_of_integral_alternatingFormInner_self_eq_zero o hsub hint)

/-- Linear embedding of smooth `2k`-forms into `FormL2Ambient C`. -/
def formToL2Linear (C : NormalFrameCover hdim o) :
    SmoothForm 𝓘(ℝ, E) M ℝ (2 * k) →ₗ[ℝ] FormL2Ambient C where
  toFun α := formToL2 C (α.isSmoothForm.of_le (by simp))
  map_add' α β := formToL2_add C (α.isSmoothForm.of_le (by simp))
    (β.isSmoothForm.of_le (by simp)) ((α + β).isSmoothForm.of_le (by simp))
  map_smul' c α := formToL2_smul C c (α.isSmoothForm.of_le (by simp))
    ((c • α).isSmoothForm.of_le (by simp))

/-- The closed `L²` Hilbert subspace generated by smooth middle-degree `2k`-forms. -/
abbrev FormL2Subspace (C : NormalFrameCover hdim o) : Submodule ℝ (FormL2Ambient C) :=
  (LinearMap.range (formToL2Linear C)).topologicalClosure

/-- Embed a smooth `2k`-form into `FormL2Subspace C`. -/
def smoothToSubspace (C : NormalFrameCover hdim o)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) : FormL2Subspace C :=
  ⟨formToL2Linear C α, Submodule.le_topologicalClosure _ ⟨α, rfl⟩⟩

theorem smoothToSubspace_val (C : NormalFrameCover hdim o)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    (smoothToSubspace C α : FormL2Ambient C) = formToL2 C (α.isSmoothForm.of_le (by simp)) := by
  rfl

@[simp]
theorem smoothToSubspace_zero (C : NormalFrameCover hdim o) :
    smoothToSubspace C 0 = 0 := by
  ext1; exact (formToL2Linear C).map_zero

theorem smoothToSubspace_add (C : NormalFrameCover hdim o)
    (α β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    smoothToSubspace C (α + β) = smoothToSubspace C α + smoothToSubspace C β := by
  ext1; exact (formToL2Linear C).map_add α β

theorem smoothToSubspace_sub (C : NormalFrameCover hdim o)
    (α β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    smoothToSubspace C (α - β) = smoothToSubspace C α - smoothToSubspace C β := by
  ext1; exact (formToL2Linear C).map_sub α β

theorem smoothToSubspace_smul (C : NormalFrameCover hdim o) (c : ℝ)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    smoothToSubspace C (c • α) = c • smoothToSubspace C α := by
  ext1; exact (formToL2Linear C).map_smul c α

theorem inner_smoothToSubspace (C : NormalFrameCover hdim o)
    (α β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    ⟪smoothToSubspace C α, smoothToSubspace C β⟫_ℝ =
      ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α.1 x) (β.1 x)
        ∂riemannianVolume 𝓘(ℝ, E) M :=
  inner_formToL2 C (α.isSmoothForm.of_le (by simp)) (β.isSmoothForm.of_le (by simp))

theorem norm_sq_smoothToSubspace (C : NormalFrameCover hdim o)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    ‖smoothToSubspace C α‖ ^ 2 =
      ∫ x, (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α.1 x)) ^ 2
        ∂riemannianVolume 𝓘(ℝ, E) M :=
  norm_sq_formToL2 C (α.isSmoothForm.of_le (by simp))

theorem smoothToSubspace_injective (hk : 1 ≤ k) (C : NormalFrameCover hdim o) :
    Function.Injective (smoothToSubspace C) := fun α β h ↦ by
  apply Subtype.ext
  exact eq_of_formToL2_eq hk C (α.isSmoothForm.of_le (by simp)) (β.isSmoothForm.of_le (by simp))
    (congrArg Subtype.val h)

theorem dense_range_smoothToSubspace (C : NormalFrameCover hdim o) :
    Dense (Set.range (smoothToSubspace C)) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hu : (u : FormL2Ambient C) ∈ closure (LinearMap.range (formToL2Linear C) :
      Set (FormL2Ambient C)) := u.2
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hu ε hε
  obtain ⟨α, rfl⟩ := hy
  exact ⟨smoothToSubspace C α, ⟨α, rfl⟩, hdist⟩

theorem eq_of_smoothToSubspace_eq {W : Type*} [TopologicalSpace W] [T2Space W]
    (C : NormalFrameCover hdim o) {f g : FormL2Subspace C → W}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k),
      f (smoothToSubspace C α) = g (smoothToSubspace C α)) : f = g :=
  hf.ext_on (dense_range_smoothToSubspace C) hg (by rintro _ ⟨α, rfl⟩; exact heq α)

theorem eq_zero_of_inner_smoothToSubspace_eq_zero (C : NormalFrameCover hdim o)
    {u : FormL2Subspace C}
    (h : ∀ α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k), ⟪u, smoothToSubspace C α⟫_ℝ = 0) :
    u = 0 := by
  have heq : (fun v : FormL2Subspace C ↦ ⟪u, v⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    eq_of_smoothToSubspace_eq C (continuous_const.inner continuous_id) continuous_const h
  have hself : ⟪u, u⟫_ℝ = 0 := congrFun heq u
  exact inner_self_eq_zero.mp hself

theorem isSymmetric_of_smoothToSubspace (C : NormalFrameCover hdim o)
    (T : FormL2Subspace C →L[ℝ] FormL2Subspace C)
    (h : ∀ α β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k),
      ⟪T (smoothToSubspace C α), smoothToSubspace C β⟫_ℝ =
        ⟪smoothToSubspace C α, T (smoothToSubspace C β)⟫_ℝ) :
    T.toLinearMap.IsSymmetric := by
  intro u v
  have h1 : ∀ α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k),
      ⟪T (smoothToSubspace C α), v⟫_ℝ = ⟪smoothToSubspace C α, T v⟫_ℝ := fun α ↦ by
    have heq : (fun w : FormL2Subspace C ↦ ⟪T (smoothToSubspace C α), w⟫_ℝ) =
        fun w ↦ ⟪smoothToSubspace C α, T w⟫_ℝ :=
      eq_of_smoothToSubspace_eq C (continuous_const.inner continuous_id)
        (continuous_const.inner T.continuous) (fun β ↦ h α β)
    exact congrFun heq v
  have h2 : (fun w : FormL2Subspace C ↦ ⟪T w, v⟫_ℝ) = fun w ↦ ⟪w, T v⟫_ℝ :=
    eq_of_smoothToSubspace_eq C (T.continuous.inner continuous_const)
      (continuous_id.inner continuous_const) h1
  exact congrFun h2 u

/-! ### 2. The Hodge star operator on `FormL2Subspace` -/

/-- Ambient `L²` Hodge star lifting `hodgeStarW C` via `compLpL`. -/
def hodgeStarAmb (C : NormalFrameCover hdim o) : FormL2Ambient C →L[ℝ] FormL2Ambient C :=
  (hodgeStarW C).compLpL 2 (riemannianVolume 𝓘(ℝ, E) M)

private theorem formToL2_congr (C : NormalFrameCover hdim o)
    {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (heq : α = β)
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β) :
    formToL2 C hα = formToL2 C hβ := by
  subst heq; rfl

theorem hodgeStarAmb_formToL2 (C : NormalFrameCover hdim o)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    hodgeStarAmb C (formToL2 C hα) =
      formToL2 C (isSmoothForm_hodgeStar_mid (by simp) o hα) := by
  apply Lp.ext
  filter_upwards [(hodgeStarW C).coeFn_compLpL (formToL2 C hα),
    formToL2_ae_eq C hα, formToL2_ae_eq C (isSmoothForm_hodgeStar_mid (by simp) o hα)]
    with x h1 h2 h3
  change (((hodgeStarW C).compLpL 2 (riemannianVolume 𝓘(ℝ, E) M)) (formToL2 C hα) :
    M → FormPatchSpace C) x = _
  rw [h1, h2, h3, hodgeStarW_formEmbed]

theorem mapsTo_hodgeStarAmb (C : NormalFrameCover hdim o) {u : FormL2Ambient C}
    (hu : u ∈ FormL2Subspace C) : hodgeStarAmb C u ∈ FormL2Subspace C := by
  have hsub : (LinearMap.range (formToL2Linear C) : Set (FormL2Ambient C)) ⊆
      hodgeStarAmb C ⁻¹' (FormL2Subspace C : Set (FormL2Ambient C)) := by
    rintro _ ⟨α, rfl⟩
    change hodgeStarAmb C (formToL2 C (α.isSmoothForm.of_le (by simp))) ∈ FormL2Subspace C
    rw [hodgeStarAmb_formToL2]
    refine Submodule.le_topologicalClosure _
      ⟨SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α, ?_⟩
    change formToL2 C ((SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α
        ).isSmoothForm.of_le (by simp)) =
      formToL2 C (isSmoothForm_hodgeStar_mid (by simp) o (α.isSmoothForm.of_le (by simp)))
    exact formToL2_congr C (SmoothForm.coe_hodgeStar o (by omega) α) _ _
  have hcl : IsClosed (hodgeStarAmb C ⁻¹' (FormL2Subspace C : Set (FormL2Ambient C))) :=
    isClosed_closure.preimage (hodgeStarAmb C).continuous
  exact closure_minimal hsub hcl hu

/-- The bounded self-adjoint involutive Hodge star operator on `FormL2Subspace C`. -/
def hodgeStarH (C : NormalFrameCover hdim o) : FormL2Subspace C →L[ℝ] FormL2Subspace C :=
  ((hodgeStarAmb C).comp (FormL2Subspace C).subtypeL).codRestrict (FormL2Subspace C)
    fun u ↦ mapsTo_hodgeStarAmb C u.2

theorem hodgeStarH_smoothToSubspace (C : NormalFrameCover hdim o)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    hodgeStarH C (smoothToSubspace C α) =
      smoothToSubspace C (SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α) := by
  apply Subtype.ext
  change hodgeStarAmb C (formToL2 C (α.isSmoothForm.of_le (by simp))) =
    formToL2 C ((SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α).isSmoothForm.of_le
      (by simp))
  rw [hodgeStarAmb_formToL2]
  exact formToL2_congr C (SmoothForm.coe_hodgeStar o (by omega) α).symm _ _

@[simp]
theorem hodgeStarH_comp_self (C : NormalFrameCover hdim o) :
    (hodgeStarH C).comp (hodgeStarH C) = ContinuousLinearMap.id ℝ (FormL2Subspace C) := by
  apply ContinuousLinearMap.ext; intro u
  refine congrFun (eq_of_smoothToSubspace_eq C
    ((hodgeStarH C).comp (hodgeStarH C)).continuous continuous_id fun α ↦ ?_) u
  simp only [ContinuousLinearMap.comp_apply, id_eq, hodgeStarH_smoothToSubspace]
  rw [SmoothForm.hodgeStar_hodgeStar]
  have hev : Even (2 * k * (2 * k)) := ⟨2 * k * k, by ring⟩
  rw [hev.neg_one_pow, one_smul]

theorem hodgeStarH_apply_hodgeStarH (C : NormalFrameCover hdim o) (u : FormL2Subspace C) :
    hodgeStarH C (hodgeStarH C u) = u :=
  congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u) (hodgeStarH_comp_self C)

theorem isSymmetric_hodgeStarH (C : NormalFrameCover hdim o) :
    (hodgeStarH C).toLinearMap.IsSymmetric := by
  refine isSymmetric_of_smoothToSubspace C (hodgeStarH C) fun α β ↦ ?_
  rw [hodgeStarH_smoothToSubspace, hodgeStarH_smoothToSubspace,
    inner_smoothToSubspace, inner_smoothToSubspace]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [SmoothForm.coe_hodgeStar, SmoothForm.coe_hodgeStar]
  have h1 := formHodgeStarCLM_apply_form_kernel_ops o x α.1
  have h2 := formHodgeStarCLM_apply_form_kernel_ops o x β.1
  rw [← h1, ← h2, alternatingFormInner_apply_left, formKernelAdjoint_formHodgeStarCLM]

theorem norm_hodgeStarH (C : NormalFrameCover hdim o) (u : FormL2Subspace C) :
    ‖hodgeStarH C u‖ = ‖u‖ := by
  have hsq : ‖hodgeStarH C u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hsym : ⟪hodgeStarH C u, hodgeStarH C u⟫_ℝ =
        ⟪u, hodgeStarH C (hodgeStarH C u)⟫_ℝ :=
      isSymmetric_hodgeStarH C u (hodgeStarH C u)
    rw [hsym, hodgeStarH_apply_hodgeStarH]
  have h1 := norm_nonneg (hodgeStarH C u)
  have h2 := norm_nonneg u
  nlinarith

/-! ### 3. The integral lift `heatLift` and master reproducing-kernel identity -/

private theorem inner_extToForm_formToExt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n p : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ V) (w : ExteriorSpace n) (γ : V [⋀^Fin p]→L[ℝ] ℝ) :
    ⟪formToExt e p (extToForm e p w), formToExt e p γ⟫_ℝ = ⟪w, formToExt e p γ⟫_ℝ := by
  rw [formToExt_extToForm, exteriorSpace_eq_sum_extBasis w, map_sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, extDegProj_apply_extBasis]
  split_ifs with hS
  · rfl
  · rw [smul_zero, inner_zero_left, real_inner_smul_left, inner_extBasis_left,
      formToExt_apply_coord]
    simp only [hS, ↓reduceDIte, mul_zero]

private theorem eq_of_forall_alternatingFormInner_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {p : ℕ}
    {α β : V [⋀^Fin p]→L[ℝ] ℝ}
    (h : ∀ v : V [⋀^Fin p]→L[ℝ] ℝ,
      alternatingFormInner V p α v = alternatingFormInner V p β v) : α = β := by
  have hsub : alternatingFormInner V p (α - β) (α - β) = 0 := by
    rw [map_sub (alternatingFormInner V p) α β, LinearMap.sub_apply, h (α - β), sub_self]
  exact sub_eq_zero.mp (alternatingFormInner_self_eq_zero.mp hsub)

/-- Smooth kernel slice `y ↦ formHeatKernel C t y x v` viewed as a `SmoothForm` of degree
`2 * k`. -/
def kernelForm (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    SmoothForm 𝓘(ℝ, E) M ℝ (2 * k) :=
  ⟨fun y ↦ formHeatKernel C t y x v, (isSmoothForm_heatKernel_x hk C ht x v).mem_smoothBundleForms⟩

/-- Lift a patch-valued function `f : M → FormPatchSpace C` to a rough `2k`-form by integrating
against `formHeatKernel C t` with the `L²`-normalized partition weights `l2Weight C r`. -/
def heatLift (C : NormalFrameCover hdim o) (t : ℝ)
    (f : M → FormPatchSpace C) : RoughForm 𝓘(ℝ, E) M ℝ (2 * k) :=
  fun x ↦ ∑ r : Fin C.numPatches,
    ∫ y, l2Weight C r y •
      (@dite _ (y ∈ (C.patch r).frameSet) (Classical.propDecidable _)
        (fun hy ↦ formHeatKernel C t x y (extToForm ((C.patch r).frameBasisAt hy) (2 * k) (f y r)))
        (fun _ ↦ 0)) ∂riemannianVolume 𝓘(ℝ, E) M

private theorem integrable_l2Weight_smul_coord (C : NormalFrameCover hdim o)
    (r : Fin C.numPatches) (u : FormL2Ambient C) :
    Integrable (fun y ↦ l2Weight C r y • ((u : M → FormPatchSpace C) y r))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hu_int : Integrable (u : M → FormPatchSpace C) (riemannianVolume 𝓘(ℝ, E) M) :=
    (Lp.memLp u).integrable one_le_two
  let pr : FormPatchSpace C →L[ℝ] ExteriorSpace (4 * k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v r
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hur : Integrable (fun y ↦ (u : M → FormPatchSpace C) y r) (riemannianVolume 𝓘(ℝ, E) M) :=
    pr.integrable_comp hu_int
  refine hur.norm.mono'
    ((continuous_l2Weight C r).aestronglyMeasurable.smul hur.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (l2Weight_nonneg C r y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (l2Weight_le_one C r y)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Helper: image of `tsupport (C.pou r)` in patch `r` is compact. -/
private theorem isCompact_tsupport_chartToV (C : NormalFrameCover hdim o) (r : Fin C.numPatches) :
    IsCompact ((C.patch r).chartToV '' tsupport (C.pou r)) :=
  (C.isCompact_tsupport r).image_of_continuousOn
    ((C.patch r).contMDiffOn_chartToV.continuousOn.mono
      ((C.tsupport_subset_baseSet r).trans (C.patch r).baseSet_subset_frameSet))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Helper: image of `tsupport (C.pou r)` in patch `r` lies inside `frameCoord`. -/
private theorem tsupport_chartToV_subset_frameCoord (C : NormalFrameCover hdim o)
    (r : Fin C.numPatches) :
    (C.patch r).chartToV '' tsupport (C.pou r) ⊆ (C.patch r).frameCoord := by
  rintro _ ⟨y, hy, rfl⟩
  exact (C.patch r).chartToV_mem_frameCoord
    ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy))

private theorem integrable_kernelInFrame_heatKernel_apply (C : NormalFrameCover hdim o)
    (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u₀ : EuclideanSpace ℝ (Fin (4 * k))} (hu₀ : u₀ ∈ Qx.frameCoord)
    {g : M → ExteriorSpace (4 * k)} (hg_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    Integrable (fun y ↦ kernelInFrame Qx (C.patch r) (formHeatKernel C t) u₀ y (g y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let N₀ : ℕ := 2 * k + 3
  have hk_eq : formHeatKernel C t = heatKernelApprox C N₀ t := rfl
  have hmeas : AEStronglyMeasurable
      (fun y ↦ kernelInFrame Qx (C.patch r) (formHeatKernel C t) u₀ y (g y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
    rw [hk_eq]
    exact aestronglyMeasurable_kernelInFrame_heatKernelApprox_apply C (by omega) (by omega)
      Qx r ht hu₀ hg_int.aestronglyMeasurable hg_supp
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc C
    (N := N₀) (m := 0) (by omega) (by omega) ht le_rfl Qx (C.patch r)
    (isCompact_singleton (x := u₀)) (Set.singleton_subset_iff.mpr hu₀)
    (isCompact_tsupport_chartToV C r) (tsupport_chartToV_subset_frameCoord C r)
  refine (hg_int.norm.const_mul B).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ tsupport (C.pou r)
  · have hy_fr : y ∈ (C.patch r).frameSet :=
      (C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy)
    have h0 := hB t ⟨le_rfl, le_rfl⟩ u₀ rfl ((C.patch r).chartToV y) ⟨y, hy, rfl⟩ 0 le_rfl
    rw [norm_iteratedFDeriv_zero, (C.patch r).chartFromV_chartToV hy_fr] at h0
    rw [hk_eq]
    exact (ContinuousLinearMap.le_opNorm _ (g y)).trans
      (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
  · rw [hg_supp y hy, map_zero, norm_zero, mul_zero]

private theorem heatLift_term_eq_extToForm (C : NormalFrameCover hdim o)
    (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches) (t : ℝ)
    (f : M → FormPatchSpace C) {x : M} (hx : x ∈ Qx.frameSet) (y : M) :
    l2Weight C r y •
      (@dite _ (y ∈ (C.patch r).frameSet) (Classical.propDecidable _)
        (fun hy ↦ formHeatKernel C t x y (extToForm ((C.patch r).frameBasisAt hy) (2 * k) (f y r)))
        (fun _ ↦ 0)) =
    extToForm (Qx.frameBasisAt hx) (2 * k)
      (kernelInFrame Qx (C.patch r) (formHeatKernel C t) (Qx.chartToV x) y
        (l2Weight C r y • f y r)) := by
  have hu : Qx.chartToV x ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx
  by_cases hy : y ∈ (C.patch r).frameSet
  · rw [kernelInFrame_of_mem Qx (C.patch r) _ hu hy, map_smul, map_smul]
    have h1 : extToForm (Qx.frameBasisAt hx) (2 * k)
        (frameKernelCoord Qx (C.patch r) (Qx.chartFromV_mem_frameSet hu) hy
          (formHeatKernel C t (Qx.chartFromV (Qx.chartToV x)) y) (f y r)) =
        formHeatKernel C t x y (extToForm ((C.patch r).frameBasisAt hy) (2 * k) (f y r)) := by
      have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
          extToForm (Qx.frameBasisAt hx) (2 * k)
            (frameKernelCoord Qx (C.patch r) hx' hy (formHeatKernel C t x' y) (f y r)) =
          formHeatKernel C t x y (extToForm ((C.patch r).frameBasisAt hy) (2 * k) (f y r)) := by
        rintro _ _ rfl
        rw [frameKernelCoord_def]
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          extToForm_formToExt]
      exact hcongr (Qx.chartFromV_mem_frameSet hu) (Qx.chartFromV_chartToV hx)
    simp only [hy, ↓reduceDIte, h1]
  · rw [kernelInFrame_of_not_mem Qx (C.patch r) _ (fun h ↦ hy h.2), zero_apply, map_zero]
    simp only [hy, ↓reduceDIte, smul_zero]

private theorem integrable_heatLift_term (C : NormalFrameCover hdim o)
    (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t) (u : FormL2Ambient C) (x : M) :
    Integrable (fun y ↦ l2Weight C r y •
      (@dite _ (y ∈ (C.patch r).frameSet) (Classical.propDecidable _)
        (fun hy ↦ formHeatKernel C t x y
          (extToForm ((C.patch r).frameBasisAt hy) (2 * k) ((u : M → FormPatchSpace C) y r)))
        (fun _ ↦ 0)))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have heq : (fun y ↦ l2Weight C r y •
      (@dite _ (y ∈ (C.patch r).frameSet) (Classical.propDecidable _)
        (fun hy ↦ formHeatKernel C t x y
          (extToForm ((C.patch r).frameBasisAt hy) (2 * k) ((u : M → FormPatchSpace C) y r)))
        (fun _ ↦ 0))) =
      fun y ↦ (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
        (kernelInFrame Qx (C.patch r) (formHeatKernel C t) (Qx.chartToV x) y
          (l2Weight C r y • ((u : M → FormPatchSpace C) y r))) :=
    funext fun y ↦ heatLift_term_eq_extToForm C Qx r t (u : M → FormPatchSpace C) hx y
  rw [heq]
  exact (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap.integrable_comp
    (integrable_kernelInFrame_heatKernel_apply C Qx r ht (Qx.chartToV_mem_frameCoord hx)
      (integrable_l2Weight_smul_coord C r u)
      (fun y hy ↦ by rw [l2Weight_eq_zero_of_notMem_tsupport C r hy, zero_smul]))

/-- **Master reproducing-kernel identity**: for every `u : FormL2Ambient C`, `t > 0`, `x : M`,
and `v : T_x M [⋀^Fin (2 * k)]→L[ℝ] ℝ`,
`⟨heatLift C t u x, v⟩ = ⟪u, formToL2Linear C (kernelForm C hk ht x v)⟫_ℝ`. -/
theorem heatLift_inner (hk : 1 ≤ k) (C : NormalFrameCover hdim o) {t : ℝ} (ht : 0 < t)
    (u : FormL2Ambient C) (x : M) (v : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatLift C t (u : M → FormPatchSpace C) x) v =
      ⟪u, formToL2Linear C (kernelForm C hk ht x v)⟫_ℝ := by
  let L : (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ((alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)).flip v).toContinuousLinearMap
  have hL : ∀ w, L w = alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) w v := fun _ ↦ rfl
  rw [← hL, heatLift, map_sum]
  have hpt : ∀ (r : Fin C.numPatches) (y : M),
      L (l2Weight C r y •
          (@dite _ (y ∈ (C.patch r).frameSet) (Classical.propDecidable _)
            (fun hy ↦ formHeatKernel C t x y (extToForm ((C.patch r).frameBasisAt hy) (2 * k)
              ((u : M → FormPatchSpace C) y r)))
            (fun _ ↦ 0))) =
        ⟪(u : M → FormPatchSpace C) y r,
          formEmbed C (kernelForm C hk ht x v).1 y r⟫_ℝ := fun r y ↦ by
    rw [hL]
    by_cases hy : y ∈ (C.patch r).frameSet
    · simp only [hy, ↓reduceDIte]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
        alternatingFormInner_apply_left, formKernelAdjoint_heatKernel hk C ht x y,
        ← inner_formToExt ((C.patch r).frameBasisAt hy) (2 * k),
        inner_extToForm_formToExt ((C.patch r).frameBasisAt hy),
        formEmbed_apply_of_mem C _ r hy, real_inner_smul_right]
      rfl
    · simp only [hy, ↓reduceDIte, smul_zero, map_zero, LinearMap.zero_apply,
        formEmbed_apply_of_notMem C _ r hy, inner_zero_right]
  have hterm : ∀ r : Fin C.numPatches,
      L (∫ y, l2Weight C r y •
          (@dite _ (y ∈ (C.patch r).frameSet) (Classical.propDecidable _)
            (fun hy ↦ formHeatKernel C t x y (extToForm ((C.patch r).frameBasisAt hy) (2 * k)
              ((u : M → FormPatchSpace C) y r)))
            (fun _ ↦ 0)) ∂riemannianVolume 𝓘(ℝ, E) M) =
        ∫ y, ⟪(u : M → FormPatchSpace C) y r,
          formEmbed C (kernelForm C hk ht x v).1 y r⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M := fun r ↦ by
    rw [← L.integral_comp_comm (integrable_heatLift_term C r ht u x)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ hpt r y)
  have hint_r : ∀ r : Fin C.numPatches,
      Integrable (fun y ↦ ⟪(u : M → FormPatchSpace C) y r,
        formEmbed C (kernelForm C hk ht x v).1 y r⟫_ℝ) (riemannianVolume 𝓘(ℝ, E) M) := fun r ↦
    (L.integrable_comp (integrable_heatLift_term C r ht u x)).congr
      (ae_of_all _ fun y ↦ hpt r y)
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r,
    ← integral_finsetSum Finset.univ (fun r _ ↦ hint_r r), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [formToL2_ae_eq C ((kernelForm C hk ht x v).isSmoothForm.of_le (by simp))]
    with y hy
  change ∑ r, ⟪(u : M → FormPatchSpace C) y r,
      formEmbed C (kernelForm C hk ht x v).1 y r⟫_ℝ =
    ⟪(u : M → FormPatchSpace C) y,
      (formToL2 C ((kernelForm C hk ht x v).isSmoothForm.of_le (by simp)) :
        M → FormPatchSpace C) y⟫_ℝ
  rw [PiLp.inner_apply, hy]

/-- Every `L²` element lifts under `heatLift C t` (`t > 0`) to a `C^∞` `2k`-form on `M`. -/
theorem isSmoothForm_heatLift (hk : 1 ≤ k) (C : NormalFrameCover hdim o) {t : ℝ} (ht : 0 < t)
    (u : FormL2Ambient C) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (heatLift C t (u : M → FormPatchSpace C)) := by
  refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) le_rfl fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.exists_mem_support x₀
  let Qx := C.patch ix
  have hx₀ : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  refine ⟨Qx, hx₀, ?_⟩
  let F : EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k) := fun w ↦
    ∑ r : Fin C.numPatches,
      ∫ y, kernelInFrame Qx (C.patch r) (formHeatKernel C t) w y
        (l2Weight C r y • ((u : M → FormPatchSpace C) y r)) ∂riemannianVolume 𝓘(ℝ, E) M
  have hF_cd : ContDiffOn ℝ ∞ F Qx.frameCoord := by
    refine ContDiffOn.sum fun r _ ↦
      contDiffOn_integral_kernelInFrame_heatKernel_infty hk C Qx r ht
        (integrable_l2Weight_smul_coord C r u)
        (fun y hy ↦ by rw [l2Weight_eq_zero_of_notMem_tsupport C r hy, zero_smul])
  have hF_md : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) ∞
      (fun x ↦ F (Qx.chartToV x)) Qx.frameSet :=
    hF_cd.contMDiffOn.comp Qx.contMDiffOn_chartToV fun _ hx ↦ Qx.chartToV_mem_frameCoord hx
  refine (hF_md.contMDiffAt (Qx.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.isOpen_frameSet.mem_nhds hx₀] with x hx
  rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
    frameOrthonormalBasis_eq_frameBasisAt Qx hx, heatLift, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let fCLM := (formToExt (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
  change fCLM (∫ y, _ ∂riemannianVolume 𝓘(ℝ, E) M) = ∫ y, _ ∂riemannianVolume 𝓘(ℝ, E) M
  rw [← fCLM.integral_comp_comm (integrable_heatLift_term C r ht u x)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [fCLM]
  rw [LinearMap.coe_toContinuousLinearMap',
    heatLift_term_eq_extToForm C Qx r t (u : M → FormPatchSpace C) hx y]
  have hdeg : ∀ S : Finset (Fin (4 * k)), S.card ≠ 2 * k →
      (kernelInFrame Qx (C.patch r) (formHeatKernel C t) (Qx.chartToV x) y
        (l2Weight C r y • ((u : M → FormPatchSpace C) y r))) S = 0 := fun S hS ↦ by
    by_cases hy : y ∈ (C.patch r).frameSet
    · rw [kernelInFrame_of_mem Qx (C.patch r) _ (Qx.chartToV_mem_frameCoord hx) hy,
        frameKernelCoord_def]
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        formToExt_apply_coord, hS, ↓reduceDIte]
    · rw [kernelInFrame_of_not_mem Qx (C.patch r) _ (fun h ↦ hy h.2)]
      simp
  exact formToExt_extToForm_of_pure_degree (Qx.frameBasisAt hx) (2 * k) hdeg

theorem heatLift_add (hk : 1 ≤ k) (C : NormalFrameCover hdim o) {t : ℝ} (ht : 0 < t)
    (u v : FormL2Ambient C) :
    heatLift C t ((u + v : FormL2Ambient C) : M → FormPatchSpace C) =
      heatLift C t (u : M → FormPatchSpace C) + heatLift C t (v : M → FormPatchSpace C) := by
  funext x
  refine eq_of_forall_alternatingFormInner_eq fun w ↦ ?_
  rw [Pi.add_apply, map_add, LinearMap.add_apply,
    heatLift_inner hk C ht (u + v) x w, heatLift_inner hk C ht u x w,
    heatLift_inner hk C ht v x w, inner_add_left]

theorem heatLift_smul (hk : 1 ≤ k) (C : NormalFrameCover hdim o) {t : ℝ} (ht : 0 < t)
    (c : ℝ) (u : FormL2Ambient C) :
    heatLift C t ((c • u : FormL2Ambient C) : M → FormPatchSpace C) =
      c • heatLift C t (u : M → FormPatchSpace C) := by
  funext x
  refine eq_of_forall_alternatingFormInner_eq fun w ↦ ?_
  rw [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    heatLift_inner hk C ht (c • u) x w, heatLift_inner hk C ht u x w, real_inner_smul_left]

theorem heatLift_formToL2 (hk : 1 ≤ k) (C : NormalFrameCover hdim o) {t : ℝ} (ht : 0 < t)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    heatLift C t (formToL2 C hα : M → FormPatchSpace C) = heatOp C t α := by
  funext x
  refine eq_of_forall_alternatingFormInner_eq fun v ↦ ?_
  rw [heatLift_inner hk C ht (formToL2 C hα) x v]
  change ⟪formToL2 C hα, formToL2 C ((kernelForm C hk ht x v).isSmoothForm.of_le (by simp))⟫_ℝ = _
  rw [inner_formToL2]
  let L : (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ((alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)).flip v).toContinuousLinearMap
  have h1 : ∀ y : M, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k) (α y)
      ((kernelForm C hk ht x v).1 y) =
      L (heatKernelApprox C (2 * k + 3) t x y (α y)) := fun y ↦ by
    change alternatingFormInner _ (2 * k) (α y) (formHeatKernel C t y x v) =
      alternatingFormInner _ (2 * k) (formHeatKernel C t x y (α y)) v
    rw [← formKernelAdjoint_heatKernel hk C ht x y, alternatingFormInner_apply_left]
  simp_rw [h1]
  rw [L.integral_comp_comm (integrable_heatKernelApprox_apply C (by omega) (by omega) ht hα x)]
  rfl

theorem exists_bound_hsNorm_heatKernel (C : NormalFrameCover hdim o) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : M, formKernelHSNorm (formHeatKernel C t x y) ≤ B := by
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_heatKernelApprox_on_Icc C
    (N := 2 * k + 3) (by omega) (by omega) ht le_rfl
  exact ⟨B, hB_nn, fun x y ↦ hB t ⟨le_rfl, le_rfl⟩ x y⟩

theorem formNorm_heatLift_le (hk : 1 ≤ k) (C : NormalFrameCover hdim o) {t : ℝ} (ht : 0 < t)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ x y : M, formKernelHSNorm (formHeatKernel C t x y) ≤ B)
    (u : FormL2Ambient C) (x : M) :
    formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatLift C t (u : M → FormPatchSpace C) x) ≤
      Real.sqrt ((riemannianVolume 𝓘(ℝ, E) M).real Set.univ) * B * ‖u‖ := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  let w := heatLift C t (u : M → FormPatchSpace C) x
  have hsq : (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w) ^ 2 ≤
      ‖u‖ * ‖formToL2Linear C (kernelForm C hk ht x w)‖ := by
    rw [formNorm_sq, heatLift_inner hk C ht u x w]
    exact real_inner_le_norm _ _
  have hker_sq : ‖formToL2Linear C (kernelForm C hk ht x w)‖ ^ 2 ≤
      μ.real Set.univ * (B * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w) ^ 2 := by
    have hns := norm_sq_formToL2 C ((kernelForm C hk ht x w).isSmoothForm.of_le (by simp))
    change ‖formToL2 C ((kernelForm C hk ht x w).isSmoothForm.of_le (by simp))‖ ^ 2 ≤ _
    rw [hns]
    change (∫ y, (formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k)
        (formHeatKernel C t y x w)) ^ 2 ∂μ) ≤ _
    have hint : Integrable (fun y ↦ (formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k)
        (formHeatKernel C t y x w)) ^ 2) μ :=
      (((continuous_formNorm_of_isSmoothForm
        ((isSmoothForm_heatKernel_x hk C ht x w).of_le (by simp))).pow 2
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hle : ∫ y, (formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) (formHeatKernel C t y x w)) ^ 2 ∂μ ≤
        ∫ _ : M, (B * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w) ^ 2 ∂μ := by
      refine integral_mono hint (integrable_const _) fun y ↦ ?_
      have h1 : formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) (formHeatKernel C t y x w) ≤
          B * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w :=
        (formNorm_apply_le (formHeatKernel C t y x) w).trans
          (mul_le_mul_of_nonneg_right (hB y x) (formNorm_nonneg _ _))
      exact pow_le_pow_left₀ (formNorm_nonneg _ _) h1 2
    exact hle.trans_eq (by rw [integral_const, smul_eq_mul])
  have hker : ‖formToL2Linear C (kernelForm C hk ht x w)‖ ≤
      Real.sqrt (μ.real Set.univ) * B * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w := by
    have hV : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    have hrhs_nn : 0 ≤ Real.sqrt (μ.real Set.univ) * B *
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB_nn) (formNorm_nonneg _ _)
    have hrhs_sq : (Real.sqrt (μ.real Set.univ) * B *
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w) ^ 2 =
        μ.real Set.univ * (B * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hV]; ring
    nlinarith [norm_nonneg (formToL2Linear C (kernelForm C hk ht x w))]
  have hcomb : (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w) ^ 2 ≤
      (Real.sqrt (μ.real Set.univ) * B * ‖u‖) * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w := by
    calc (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w) ^ 2
        ≤ ‖u‖ * ‖formToL2Linear C (kernelForm C hk ht x w)‖ := hsq
      _ ≤ ‖u‖ * (Real.sqrt (μ.real Set.univ) * B *
            formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w) :=
          mul_le_mul_of_nonneg_left hker (norm_nonneg u)
      _ = (Real.sqrt (μ.real Set.univ) * B * ‖u‖) *
            formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w := by ring
  by_cases hw : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w = 0
  · rw [hw]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB_nn) (norm_nonneg u)
  · have hw_pos : 0 < formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) w :=
      lt_of_le_of_ne (formNorm_nonneg _ _) (Ne.symm hw)
    nlinarith

/-! ### 4. The compact self-adjoint heat semigroup `heatOpH` -/

/-- The heat semigroup acting on `FormL2Subspace C` as a bounded linear operator. -/
def heatOpH (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    FormL2Subspace C →L[ℝ] FormL2Subspace C :=
  let B := Classical.choose (exists_bound_hsNorm_heatKernel C ht)
  have hBspec := Classical.choose_spec (exists_bound_hsNorm_heatKernel C ht)
  LinearMap.mkContinuous
    { toFun := fun u ↦ smoothToSubspace C
        ⟨heatLift C t (u : FormL2Ambient C),
          (isSmoothForm_heatLift hk C ht (u : FormL2Ambient C)).mem_smoothBundleForms⟩
      map_add' := fun u v ↦ by
        rw [← smoothToSubspace_add]
        congr 1; apply Subtype.ext
        exact heatLift_add hk C ht (u : FormL2Ambient C) (v : FormL2Ambient C)
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← smoothToSubspace_smul]
        congr 1; apply Subtype.ext
        exact heatLift_smul hk C ht c (u : FormL2Ambient C) }
    ((riemannianVolume 𝓘(ℝ, E) M).real Set.univ * B) fun u ↦ by
      let μ := riemannianVolume 𝓘(ℝ, E) M
      let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
      have hV : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
      have hB_nn : 0 ≤ B := hBspec.1
      have hsq : ‖smoothToSubspace C
          ⟨heatLift C t (u : FormL2Ambient C),
            (isSmoothForm_heatLift hk C ht (u : FormL2Ambient C)).mem_smoothBundleForms⟩‖ ^ 2 ≤
          (μ.real Set.univ * B * ‖u‖) ^ 2 := by
        rw [norm_sq_smoothToSubspace]
        have hint : Integrable (fun x ↦ (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatLift C t (u : FormL2Ambient C) x)) ^ 2) μ :=
          ((continuous_formNorm_of_isSmoothForm
            ((isSmoothForm_heatLift hk C ht (u : FormL2Ambient C)).of_le (by simp))).pow 2
            ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hle : ∫ x, (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatLift C t (u : FormL2Ambient C) x)) ^ 2 ∂μ ≤
            ∫ _ : M, (Real.sqrt (μ.real Set.univ) * B * ‖(u : FormL2Ambient C)‖) ^ 2 ∂μ := by
          refine integral_mono hint (integrable_const _) fun x ↦ ?_
          exact pow_le_pow_left₀ (formNorm_nonneg _ _)
            (formNorm_heatLift_le hk C ht hB_nn hBspec.2 (u : FormL2Ambient C) x) 2
        refine hle.trans_eq ?_
        rw [integral_const, smul_eq_mul]
        change μ.real Set.univ * (Real.sqrt (μ.real Set.univ) * B * ‖u‖) ^ 2 = _
        rw [mul_pow, mul_pow, Real.sq_sqrt hV]
        ring
      have h1 : 0 ≤ μ.real Set.univ * B * ‖u‖ :=
        mul_nonneg (mul_nonneg hV hB_nn) (norm_nonneg u)
      have h2 := norm_nonneg (smoothToSubspace C
        ⟨heatLift C t (u : FormL2Ambient C),
          (isSmoothForm_heatLift hk C ht (u : FormL2Ambient C)).mem_smoothBundleForms⟩)
      change ‖smoothToSubspace C
        ⟨heatLift C t (u : FormL2Ambient C),
          (isSmoothForm_heatLift hk C ht (u : FormL2Ambient C)).mem_smoothBundleForms⟩‖ ≤
        μ.real Set.univ * B * ‖u‖
      nlinarith

theorem heatOpH_apply (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (u : FormL2Subspace C) :
    heatOpH C hk ht u = smoothToSubspace C
      ⟨heatLift C t (u : FormL2Ambient C),
        (isSmoothForm_heatLift hk C ht (u : FormL2Ambient C)).mem_smoothBundleForms⟩ := by
  rfl

theorem heatOpH_congr (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {t₁ t₂ : ℝ}
    (h₁ : 0 < t₁) (h₂ : 0 < t₂) (heq : t₁ = t₂) :
    heatOpH C hk h₁ = heatOpH C hk h₂ := by
  subst heq; rfl

theorem heatOpH_smoothToSubspace (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    heatOpH C hk ht (smoothToSubspace C α) = smoothToSubspace C
      ⟨heatOp C t α.1, (isSmoothForm_heatOp hk C ht
        (α.isSmoothForm.of_le (by simp))).mem_smoothBundleForms⟩ := by
  rw [heatOpH_apply]
  congr 1; apply Subtype.ext
  exact heatLift_formToL2 hk C ht (α.isSmoothForm.of_le (by simp))

theorem heatOpH_comp_heatOpH (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (heatOpH C hk ht).comp (heatOpH C hk hs) = heatOpH C hk (add_pos ht hs) := by
  apply ContinuousLinearMap.ext; intro u
  refine congrFun (eq_of_smoothToSubspace_eq C
    ((heatOpH C hk ht).comp (heatOpH C hk hs)).continuous (heatOpH C hk (add_pos ht hs)).continuous
    fun α ↦ ?_) u
  simp only [ContinuousLinearMap.comp_apply, heatOpH_smoothToSubspace]
  congr 1; apply Subtype.ext
  exact (heatOp_add_time hk C ht hs (α.isSmoothForm.of_le (by simp))).symm

theorem isSymmetric_heatOpH (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) : (heatOpH C hk ht).toLinearMap.IsSymmetric := by
  refine isSymmetric_of_smoothToSubspace C (heatOpH C hk ht) fun α β ↦ ?_
  rw [heatOpH_smoothToSubspace, heatOpH_smoothToSubspace,
    inner_smoothToSubspace, inner_smoothToSubspace]
  exact integral_inner_heatOp_comm hk C ht
    (α.isSmoothForm.of_le (by simp)) (β.isSmoothForm.of_le (by simp))

theorem inner_heatOpH_self_eq_norm_sq (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) (u : FormL2Subspace C) :
    ⟪heatOpH C hk ht u, u⟫_ℝ = ‖heatOpH C hk (half_pos ht) u‖ ^ 2 := by
  have hcomp : heatOpH C hk ht u =
      heatOpH C hk (half_pos ht) (heatOpH C hk (half_pos ht) u) := by
    have hadd := heatOpH_comp_heatOpH C hk (half_pos ht) (half_pos ht)
    rw [heatOpH_congr C hk _ ht (add_halves t)] at hadd
    exact (congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u) hadd).symm
  have hsym : ⟪heatOpH C hk (half_pos ht) (heatOpH C hk (half_pos ht) u), u⟫_ℝ =
      ⟪heatOpH C hk (half_pos ht) u, heatOpH C hk (half_pos ht) u⟫_ℝ :=
    isSymmetric_heatOpH C hk (half_pos ht) _ u
  rw [hcomp, hsym, real_inner_self_eq_norm_sq]

theorem inner_heatOpH_self_nonneg (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) (u : FormL2Subspace C) :
    0 ≤ ⟪heatOpH C hk ht u, u⟫_ℝ := by
  rw [inner_heatOpH_self_eq_norm_sq]
  exact sq_nonneg _

theorem hodgeStarH_comp_heatOpH (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) :
    (hodgeStarH C).comp (heatOpH C hk ht) = (heatOpH C hk ht).comp (hodgeStarH C) := by
  apply ContinuousLinearMap.ext; intro u
  refine congrFun (eq_of_smoothToSubspace_eq C
    ((hodgeStarH C).comp (heatOpH C hk ht)).continuous
    ((heatOpH C hk ht).comp (hodgeStarH C)).continuous fun α ↦ ?_) u
  simp only [ContinuousLinearMap.comp_apply, heatOpH_smoothToSubspace, hodgeStarH_smoothToSubspace]
  congr 1; apply Subtype.ext
  rw [SmoothForm.coe_hodgeStar]
  change RoughForm.hodgeStar o (by omega) (heatOp C t α.1) =
    heatOp C t ((SmoothForm.hodgeStar o (by omega) α).1)
  rw [SmoothForm.coe_hodgeStar]
  exact hodgeStar_heatOp hk C ht (α.isSmoothForm.of_le (by simp))

/-- `heatOpH C hk ht` is injective (`ker = ⊥`) for every `t > 0`. -/
theorem ker_heatOpH_eq_bot (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) :
    LinearMap.ker (heatOpH C hk ht).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  change heatOpH C hk ht u = 0 at hu
  have hhalve : ∀ n : ℕ, heatOpH C hk (div_pos ht (pow_pos two_pos n)) u = 0 := by
    intro n
    induction n with
    | zero =>
      exact (congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
        (heatOpH_congr C hk _ ht (by simp))).trans hu
    | succ n ih =>
      have hpos : 0 < t / 2 ^ n := div_pos ht (pow_pos two_pos n)
      have hhalf : heatOpH C hk (half_pos hpos) u = 0 := by
        have hsq : ‖heatOpH C hk (half_pos hpos) u‖ ^ 2 = 0 := by
          rw [← inner_heatOpH_self_eq_norm_sq C hk hpos u, ih, inner_zero_left]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have heq : t / 2 ^ (n + 1) = (t / 2 ^ n) / 2 := by rw [pow_succ]; ring
      exact (congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
        (heatOpH_congr C hk _ (half_pos hpos) heq)).trans hhalf
  refine eq_zero_of_inner_smoothToSubspace_eq_zero C fun α ↦ ?_
  have habs : ∀ ε : ℝ, 0 < ε → |⟪u, smoothToSubspace C α⟫_ℝ| < ε := fun ε hε ↦ by
    let μ := riemannianVolume 𝓘(ℝ, E) M
    let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
    let V : ℝ := μ.real Set.univ
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    let η : ℝ := ε / ((‖u‖ + 1) * (Real.sqrt V + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_approx_id_heatOpApprox C (N := 2 * k + 3)
      (by omega) (by omega) (α.isSmoothForm.of_le (by simp)) hη
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos ht) (by norm_num : (1 / 2 : ℝ) < 1)
    have hsn : t / 2 ^ n < δ := by
      have h1 : (1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
      rw [h1] at hn
      have h2 := mul_lt_mul_of_pos_left hn ht
      rw [mul_div_cancel₀ _ ht.ne', ← div_eq_mul_inv] at h2
      exact h2
    have hs_pos : 0 < t / 2 ^ n := div_pos ht (pow_pos two_pos n)
    set s := t / 2 ^ n
    let β : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k) :=
      ⟨heatOp C s α.1, (isSmoothForm_heatOp hk C hs_pos
        (α.isSmoothForm.of_le (by simp))).mem_smoothBundleForms⟩
    have hzero : ⟪u, smoothToSubspace C β⟫_ℝ = 0 := by
      have hhn : heatOpH C hk hs_pos u = 0 := hhalve n
      have hsym : ⟪heatOpH C hk hs_pos u, smoothToSubspace C α⟫_ℝ =
          ⟪u, heatOpH C hk hs_pos (smoothToSubspace C α)⟫_ℝ :=
        isSymmetric_heatOpH C hk hs_pos u (smoothToSubspace C α)
      rw [← heatOpH_smoothToSubspace C hk hs_pos α, ← hsym, hhn, inner_zero_left]
    have hdiff : ⟪u, smoothToSubspace C α⟫_ℝ =
        ⟪u, smoothToSubspace C (α - β)⟫_ℝ := by
      rw [smoothToSubspace_sub, inner_sub_right, hzero, sub_zero]
    have hnorm_sq : ‖smoothToSubspace C (α - β)‖ ^ 2 ≤ V * η ^ 2 := by
      rw [norm_sq_smoothToSubspace]
      have hint : Integrable (fun x ↦ (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((α - β).1 x)) ^ 2) μ :=
        ((continuous_formNorm_of_isSmoothForm
          ((α - β).isSmoothForm.of_le (by simp))).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hle : ∫ x, (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) ((α - β).1 x)) ^ 2 ∂μ ≤
          ∫ _ : M, η ^ 2 ∂μ := by
        refine integral_mono hint (integrable_const _) fun x ↦ ?_
        have hx : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C s α.1 x - α.1 x) < η :=
          hδ s ⟨hs_pos, hsn⟩ x
        have hneg : (α - β).1 x = -(heatOp C s α.1 x - α.1 x) := by
          change α.1 x - heatOp C s α.1 x = -(heatOp C s α.1 x - α.1 x); abel
        rw [hneg, formNorm_neg]
        exact pow_le_pow_left₀ (formNorm_nonneg _ _) hx.le 2
      exact hle.trans_eq (by rw [integral_const, smul_eq_mul])
    have hnorm : ‖smoothToSubspace C (α - β)‖ ≤ Real.sqrt V * η := by
      have h1 : 0 ≤ Real.sqrt V * η := by positivity
      have h2 : (Real.sqrt V * η) ^ 2 = V * η ^ 2 := by rw [mul_pow, Real.sq_sqrt hV]
      nlinarith [norm_nonneg (smoothToSubspace C (α - β))]
    calc |⟪u, smoothToSubspace C α⟫_ℝ|
        = |⟪u, smoothToSubspace C (α - β)⟫_ℝ| := by rw [hdiff]
      _ ≤ ‖u‖ * ‖smoothToSubspace C (α - β)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (Real.sqrt V * η) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg u)
      _ < (‖u‖ + 1) * (Real.sqrt V + 1) * η := by
          have hlt1 : ‖u‖ * Real.sqrt V < (‖u‖ + 1) * (Real.sqrt V + 1) := by
            have h1 := norm_nonneg u
            have h2 := Real.sqrt_nonneg V
            nlinarith
          have := mul_lt_mul_of_pos_right hlt1 hη
          linarith
      _ = ε := by
          dsimp only [η]
          have hpos : (‖u‖ + 1) * (Real.sqrt V + 1) ≠ 0 := by positivity
          field_simp [hpos]
  by_contra hne
  have hpos : 0 < |⟪u, smoothToSubspace C α⟫_ℝ| := abs_pos.mpr hne
  exact lt_irrefl _ (habs _ hpos)

/-! ### 5. Parseval / Mercer kernel sums and compactness of `heatOpH` -/

/-- Polarized Parseval identity for `heatLift C t` along any Hilbert basis of
`FormL2Subspace C`. -/
theorem hasSum_inner_heatLift_mul {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C))
    (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    HasSum (fun i : ι ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C t (b i : FormL2Ambient C) x) v *
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C t (b i : FormL2Ambient C) x) w)
      (∫ y, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
        (formHeatKernel C t y x v) (formHeatKernel C t y x w) ∂riemannianVolume 𝓘(ℝ, E) M) := by
  let kv : FormL2Subspace C := smoothToSubspace C (kernelForm C hk ht x v)
  let kw : FormL2Subspace C := smoothToSubspace C (kernelForm C hk ht x w)
  have hsum := b.hasSum_inner_mul_inner kv kw
  have hfun : (fun i : ι ↦ ⟪kv, b i⟫_ℝ * ⟪b i, kw⟫_ℝ) =
      fun i : ι ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C t (b i : FormL2Ambient C) x) v *
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C t (b i : FormL2Ambient C) x) w := by
    funext i
    rw [real_inner_comm (b i) kv]
    congr 1
    · exact (heatLift_inner hk C ht (b i : FormL2Ambient C) x v).symm
    · exact (heatLift_inner hk C ht (b i : FormL2Ambient C) x w).symm
  rw [hfun] at hsum
  have hval : ⟪kv, kw⟫_ℝ =
      ∫ y, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
        (formHeatKernel C t y x v) (formHeatKernel C t y x w) ∂riemannianVolume 𝓘(ℝ, E) M :=
    inner_smoothToSubspace C (kernelForm C hk ht x v) (kernelForm C hk ht x w)
  rwa [hval] at hsum

private theorem formNorm_sq_eq_sum_orthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n p : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ V) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    (formNorm V p α) ^ 2 =
      ∑ s : Set.powersetCard (Fin n) p,
        (alternatingFormInner V p α (alternatingFormEquiv V p (e.exteriorPower p s))) ^ 2 := by
  rw [formNorm_sq, ← inner_formToExt e p, PiLp.inner_apply]
  have hsum : (∑ S : Finset (Fin n), ⟪formToExt e p α S, formToExt e p α S⟫_ℝ) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = p),
        (formToExt e p α S) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    split_ifs with hS
    · rfl
    · rw [formToExt_apply_coord]; simp only [hS, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  rw [hsum]
  symm
  refine Finset.sum_nbij (fun s : Set.powersetCard (Fin n) p ↦ s.1) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
  · intro s₁ _ s₂ _ h
    exact Subtype.ext h
  · intro S hS
    exact ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩
  · intro s _
    have hcoord : formToExt e p α s.1 =
        alternatingFormInner V p α (alternatingFormEquiv V p (e.exteriorPower p s)) := by
      rw [← inner_extBasis_left, ← formToExt_basis e p s, inner_formToExt e p,
        alternatingFormInner_comm]
    rw [hcoord]

/-- Exact Hilbert–Schmidt Parseval sum of `formNorm (heatLift C t (b i) x) ^ 2` for any Hilbert
basis `b` of `FormL2Subspace C`. -/
theorem hasSum_formNorm_heatLift_sq {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C))
    (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (x : M) :
    HasSum (fun i : ι ↦ (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatLift C t (b i : FormL2Ambient C) x)) ^ 2)
      (∫ y, (formKernelHSNorm (formHeatKernel C t y x)) ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M) := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  let e_x := Qx.frameBasisAt hx
  let v : Set.powersetCard (Fin (4 * k)) (2 * k) →
      (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    fun s ↦ alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) x) (2 * k) (e_x.exteriorPower (2 * k) s)
  have hsum : HasSum (fun i : ι ↦ ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        (alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C t (b i : FormL2Ambient C) x) (v s)) ^ 2)
      (∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        ∫ y, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
          (formHeatKernel C t y x (v s)) (formHeatKernel C t y x (v s)) ∂μ) := by
    refine hasSum_sum fun s _ ↦ ?_
    have h1 := hasSum_inner_heatLift_mul b hk ht x (v s) (v s)
    simpa only [sq] using h1
  have hfun : (fun i : ι ↦ ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        (alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C t (b i : FormL2Ambient C) x) (v s)) ^ 2) =
      fun i : ι ↦ (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatLift C t (b i : FormL2Ambient C) x)) ^ 2 :=
    funext fun i ↦ (formNorm_sq_eq_sum_orthonormalBasis e_x _).symm
  have hint : ∀ s : Set.powersetCard (Fin (4 * k)) (2 * k),
      Integrable (fun y ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
        (formHeatKernel C t y x (v s)) (formHeatKernel C t y x (v s))) μ := fun s ↦
    (continuous_alternatingFormInner
      ((isSmoothForm_heatKernel_x hk C ht x (v s)).of_le (by simp))
      ((isSmoothForm_heatKernel_x hk C ht x (v s)).of_le (by simp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htarget : (∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        ∫ y, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
          (formHeatKernel C t y x (v s)) (formHeatKernel C t y x (v s)) ∂μ) =
      ∫ y, (formKernelHSNorm (formHeatKernel C t y x)) ^ 2 ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun s _ ↦ hint s)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    obtain ⟨iy, hiy⟩ := C.exists_mem_support y
    have hy : y ∈ (C.patch iy).frameSet :=
      (C.patch iy).baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
    dsimp only
    rw [formKernelHSNorm_eq_sum_orthonormalBasis e_x ((C.patch iy).frameBasisAt hy)
      (formHeatKernel C t y x)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, inner_formToExt ((C.patch iy).frameBasisAt hy) (2 * k)]
  rw [hfun, htarget] at hsum
  exact hsum

/-- Square-summability of column norms `‖heatOpH C hk ht (b i)‖ ^ 2` for ANY Hilbert basis `b`
of `FormL2Subspace C` (no countability hypothesis required). -/
theorem summable_norm_sq_heatOpH {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C))
    (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    Summable fun i : ι ↦ ‖heatOpH C hk ht (b i)‖ ^ 2 := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_heatKernel C ht
  let V : ℝ := μ.real Set.univ
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := V * (V * B ^ 2)) fun s ↦ ?_
  have hterm : ∀ i : ι, ‖heatOpH C hk ht (b i)‖ ^ 2 =
      ∫ x, (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatLift C t (b i : FormL2Ambient C) x)) ^ 2 ∂μ := fun i ↦ by
    rw [heatOpH_apply, norm_sq_smoothToSubspace]
  have hint_i : ∀ i : ι, Integrable (fun x ↦ (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      (heatLift C t (b i : FormL2Ambient C) x)) ^ 2) μ := fun i ↦
    ((continuous_formNorm_of_isSmoothForm
      ((isSmoothForm_heatLift hk C ht (b i : FormL2Ambient C)).of_le (by simp))).pow 2
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hterm]
  rw [← integral_finsetSum s (fun i _ ↦ hint_i i)]
  have hle : ∫ x, (∑ i ∈ s, (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatLift C t (b i : FormL2Ambient C) x)) ^ 2) ∂μ ≤
      ∫ _ : M, V * B ^ 2 ∂μ := by
    refine integral_mono (integrable_finsetSum s fun i _ ↦ hint_i i) (integrable_const _)
      fun x ↦ ?_
    have hhs := hasSum_formNorm_heatLift_sq b hk ht x
    have hsum_le : ∑ i ∈ s, (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C t (b i : FormL2Ambient C) x)) ^ 2 ≤
        ∫ y, (formKernelHSNorm (formHeatKernel C t y x)) ^ 2 ∂μ :=
      hhs.summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _) |>.trans_eq hhs.tsum_eq
    refine hsum_le.trans ?_
    obtain ⟨ix, hix⟩ := C.exists_mem_support x
    let Qx := C.patch ix
    have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
    let e_x := Qx.frameBasisAt hx
    have hmeas_hs : Integrable (fun y ↦ (formKernelHSNorm (formHeatKernel C t y x)) ^ 2) μ := by
      have heq : (fun y ↦ (formKernelHSNorm (formHeatKernel C t y x)) ^ 2) =
          fun y ↦ ∑ s₀ : Set.powersetCard (Fin (4 * k)) (2 * k),
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
              (formHeatKernel C t y x
                (alternatingFormEquiv _ (2 * k) (e_x.exteriorPower (2 * k) s₀)))
              (formHeatKernel C t y x (alternatingFormEquiv _ (2 * k)
                (e_x.exteriorPower (2 * k) s₀))) := funext fun y ↦ by
        obtain ⟨iy, hiy⟩ := C.exists_mem_support y
        have hy : y ∈ (C.patch iy).frameSet :=
          (C.patch iy).baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
        rw [formKernelHSNorm_eq_sum_orthonormalBasis e_x ((C.patch iy).frameBasisAt hy)
          (formHeatKernel C t y x)]
        refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
        rw [← real_inner_self_eq_norm_sq, inner_formToExt ((C.patch iy).frameBasisAt hy) (2 * k)]
      rw [heq]
      refine integrable_finsetSum Finset.univ fun s₀ _ ↦
        (continuous_alternatingFormInner
          ((isSmoothForm_heatKernel_x hk C ht x _).of_le (by simp))
          ((isSmoothForm_heatKernel_x hk C ht x _).of_le (by simp))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le : ∫ y, (formKernelHSNorm (formHeatKernel C t y x)) ^ 2 ∂μ ≤ ∫ _ : M, B ^ 2 ∂μ :=
      integral_mono hmeas_hs (integrable_const _) fun y ↦
        pow_le_pow_left₀ (formKernelHSNorm_nonneg _) (hB y x) 2
    exact hint_le.trans_eq (by rw [integral_const, smul_eq_mul])
  exact hle.trans_eq (by rw [integral_const, smul_eq_mul])

/-- **Compactness of the heat operator**: `heatOpH C hk ht` is Hilbert–Schmidt, hence compact,
for every `t > 0`. -/
theorem isCompactOperator_heatOpH (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (heatOpH C hk ht) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := FormL2Subspace C)
  have hs : (heatOpH C hk ht).hilbertSchmidtEnergy b ≠ ⊤ :=
    ((heatOpH C hk ht).hilbertSchmidtEnergy_ne_top_iff_summable b).mpr
      (summable_norm_sq_heatOpH b hk ht)
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top hs

end HeatHilbertSpace

end TauCeti
