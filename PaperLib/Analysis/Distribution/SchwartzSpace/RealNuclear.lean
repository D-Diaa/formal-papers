/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.Permanence
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Product Permanence, Scalar Restriction, and Real Nuclearity of Schwartz Space

This module establishes permanence of Grothendieck's classes of nuclear (`IsNuclearSpace`) and
Schwartz (`IsSchwartzSpace`) locally convex spaces under binary products, continuous linear
retracts, and scalar restriction from `ℂ` to `ℝ`, and deduces the real nuclearity and Schwartz
locally convex structure of `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` and `𝓢(ℝ, ℝ)`.

## Main declarations

* `IsNuclearSpace.of_retract`, `IsSchwartzSpace.of_retract`: permanence of nuclearity and the
  Schwartz property under continuous linear retractions `r ∘L i = id`.
* `IsSchwartzSpace.prod`: binary-product permanence of Schwartz locally convex spaces over
  `[RCLike 𝕜]`.
* `ContinuousLinearMap.restrictScalars_real_mem_nuclearOperators`,
  `IsNuclearSpace.restrictScalars_real`, `IsSchwartzSpace.restrictScalars_real`: scalar restriction
  from `ℂ` to `ℝ` for Banach-space nuclear operators, nuclear locally convex spaces, and Schwartz
  locally convex spaces.
* `SchwartzMap.complexEquivRealProd`: canonical `ℝ`-linear topological isomorphism
  `𝓢(E, ℂ) ≃L[ℝ] 𝓢(E, ℝ) × 𝓢(E, ℝ)` decomposing complex Schwartz functions into real and
  imaginary parts.
* `SchwartzMap.isNuclearSpace_real`, `SchwartzMap.isSchwartzSpace_real`: real nuclearity and
  Schwartz locally convex structure of `𝓢(EuclideanSpace ℝ (Fin d), ℝ)`.
* `SchwartzMap.realLineEquivFinOne`, `SchwartzMap.isFrechetSpace_real_line`,
  `SchwartzMap.isNuclearSpace_real_line`, `SchwartzMap.isSchwartzSpace_real_line`,
  `SchwartzMap.hermiteSchwartzMap_zero_ne_zero`, `SchwartzMap.nontrivial_real_line`:
  one-dimensional coordinate equivalence `𝓢(ℝ, ℝ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)`,
  Fréchet/nuclear/Schwartz structure of `𝓢(ℝ, ℝ)`, and Hermite Gaussian non-vacuity witness.
-/

@[expose] public section

noncomputable section

open Complex Filter Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal SchwartzMap

/-! ### Local completion functoriality along linear maps -/

section LocalCompletionMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Continuous linear map between local Banach completions induced by a linear map `f : E →ₗ[𝕜] F`
satisfying `q (f x) ≤ C * p x` for all `x : E`. -/
private def localCompletionMap {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (f : E →ₗ[𝕜] F)
    {C : ℝ} (hf : ∀ x : E, q (f x) ≤ C * p x) :
    p.LocalCompletion →L[𝕜] q.LocalCompletion :=
  p.localCompletionLift (q.toLocalCompletion.comp f) C fun x ↦ by
    simpa only [LinearMap.comp_apply, Seminorm.norm_toLocalCompletion] using hf x

@[simp]
private theorem localCompletionMap_apply_toLocalCompletion {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (f : E →ₗ[𝕜] F) {C : ℝ} (hf : ∀ x : E, q (f x) ≤ C * p x) (x : E) :
    localCompletionMap f hf (p.toLocalCompletion x) = q.toLocalCompletion (f x) :=
  p.localCompletionLift_apply_toLocalCompletion (q.toLocalCompletion.comp f) C _ x

end LocalCompletionMap

/-! ### Retract permanence of nuclear and Schwartz spaces -/

section RetractPermanence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Permanence of `IsNuclearSpace` under continuous linear retractions: if `i : E →L[𝕜] F` and
`r : F →L[𝕜] E` satisfy `r ∘L i = id` and `F` is nuclear over `[RCLike 𝕜]`, then `E` is nuclear. -/
theorem IsNuclearSpace.of_retract [hF : IsNuclearSpace 𝕜 F]
    (i : E →L[𝕜] F) (r : F →L[𝕜] E) (hri : r.comp i = ContinuousLinearMap.id 𝕜 E) :
    IsNuclearSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  let pF : Seminorm 𝕜 F := p.comp r.toLinearMap
  have hpF : Continuous pF := hp.comp r.continuous
  obtain ⟨qF, hqF, hpqF, hnuc⟩ := hF.exists_le_mem_nuclearOperators pF hpF
  let q : Seminorm 𝕜 E := qF.comp i.toLinearMap
  have hq : Continuous q := hqF.comp i.continuous
  have hri_apply : ∀ x : E, r (i x) = x := fun x ↦ by
    simpa using DFunLike.congr_fun hri x
  have hpq : p ≤ q := fun x ↦ by
    calc
      p x = p (r (i x)) := by rw [hri_apply]
      _ ≤ qF (i x) := hpqF (i x)
      _ = q x := rfl
  refine ⟨q, hq, hpq, ?_⟩
  let ιQ : q.LocalCompletion →L[𝕜] qF.LocalCompletion :=
    localCompletionMap i.toLinearMap (C := 1) fun x ↦ by simp [q]
  let ρP : pF.LocalCompletion →L[𝕜] p.LocalCompletion :=
    localCompletionMap r.toLinearMap (C := 1) fun y ↦ by simp [pF]
  have hfac : Seminorm.localLinkingOfLe hpq =
      ρP ∘L Seminorm.localLinkingOfLe hpqF ∘L ιQ := by
    ext u
    induction u using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        ContinuousLinearMap.comp_apply, ιQ, ρP, localCompletionMap_apply_toLocalCompletion,
        ContinuousLinearMap.coe_coe, hri_apply]
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators ρP
    (TauCeti.comp_right_mem_nuclearOperators hnuc ιQ)

/-- Permanence of `IsSchwartzSpace` under continuous linear retractions: if `i : E →L[𝕜] F` and
`r : F →L[𝕜] E` satisfy `r ∘L i = id` and `F` is a Schwartz space over `[RCLike 𝕜]`, then `E` is
a Schwartz space. -/
theorem IsSchwartzSpace.of_retract [hF : IsSchwartzSpace 𝕜 F]
    (i : E →L[𝕜] F) (r : F →L[𝕜] E) (hri : r.comp i = ContinuousLinearMap.id 𝕜 E) :
    IsSchwartzSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  let pF : Seminorm 𝕜 F := p.comp r.toLinearMap
  have hpF : Continuous pF := hp.comp r.continuous
  obtain ⟨qF, hqF, hpqF, hcomp⟩ := hF.exists_le_isCompactOperator pF hpF
  let q : Seminorm 𝕜 E := qF.comp i.toLinearMap
  have hq : Continuous q := hqF.comp i.continuous
  have hri_apply : ∀ x : E, r (i x) = x := fun x ↦ by
    simpa using DFunLike.congr_fun hri x
  have hpq : p ≤ q := fun x ↦ by
    calc
      p x = p (r (i x)) := by rw [hri_apply]
      _ ≤ qF (i x) := hpqF (i x)
      _ = q x := rfl
  refine ⟨q, hq, hpq, ?_⟩
  let ιQ : q.LocalCompletion →L[𝕜] qF.LocalCompletion :=
    localCompletionMap i.toLinearMap (C := 1) fun x ↦ by simp [q]
  let ρP : pF.LocalCompletion →L[𝕜] p.LocalCompletion :=
    localCompletionMap r.toLinearMap (C := 1) fun y ↦ by simp [pF]
  have hfac : Seminorm.localLinkingOfLe hpq =
      ρP ∘L Seminorm.localLinkingOfLe hpqF ∘L ιQ := by
    ext u
    induction u using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        ContinuousLinearMap.comp_apply, ιQ, ρP, localCompletionMap_apply_toLocalCompletion,
        ContinuousLinearMap.coe_coe, hri_apply]
  rw [hfac, ContinuousLinearMap.coe_comp]
  exact (hcomp.comp_clm ιQ).clm_comp ρP

end RetractPermanence

/-! ### Product and Tychonoff permanence of nuclear and Schwartz spaces -/

section ProductPermanence

section Prod

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

omit [TopologicalSpace E] [TopologicalSpace F] in
private theorem seminorm_prod_le_add_inl_inr (p : Seminorm 𝕜 (E × F)) (z : E × F) :
    p z ≤ (p.comp (LinearMap.inl 𝕜 E F)) z.1 + (p.comp (LinearMap.inr 𝕜 E F)) z.2 := by
  have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
  conv_lhs => rw [hz]
  exact map_add_le_add p (z.1, 0) (0, z.2)

/-- The binary product of two Schwartz locally convex spaces over `[RCLike 𝕜]` is a Schwartz
space. -/
theorem IsSchwartzSpace.prod [hE : IsSchwartzSpace 𝕜 E] [hF : IsSchwartzSpace 𝕜 F] :
    IsSchwartzSpace 𝕜 (E × F) := by
  refine ⟨fun p hp ↦ ?_⟩
  let p₁ : Seminorm 𝕜 E := p.comp (LinearMap.inl 𝕜 E F)
  let p₂ : Seminorm 𝕜 F := p.comp (LinearMap.inr 𝕜 E F)
  have hp₁ : Continuous p₁ := hp.comp (continuous_id.prodMk continuous_const)
  have hp₂ : Continuous p₂ := hp.comp (continuous_const.prodMk continuous_id)
  obtain ⟨q₁, hq₁, hpq₁, hcomp₁⟩ := hE.exists_le_isCompactOperator p₁ hp₁
  obtain ⟨q₂, hq₂, hpq₂, hcomp₂⟩ := hF.exists_le_isCompactOperator p₂ hp₂
  let q : Seminorm 𝕜 (E × F) :=
    q₁.comp (LinearMap.fst 𝕜 E F) + q₂.comp (LinearMap.snd 𝕜 E F)
  have hq : Continuous q := (hq₁.comp continuous_fst).add (hq₂.comp continuous_snd)
  have hpq : p ≤ q := fun z ↦
    (seminorm_prod_le_add_inl_inr p z).trans (add_le_add (hpq₁ z.1) (hpq₂ z.2))
  refine ⟨q, hq, hpq, ?_⟩
  let π₁ : q.LocalCompletion →L[𝕜] q₁.LocalCompletion :=
    localCompletionMap (LinearMap.fst 𝕜 E F) (C := 1) fun z ↦ by
      simp only [q, add_apply, Seminorm.comp_apply, LinearMap.fst_apply, one_mul]
      exact le_add_of_nonneg_right (apply_nonneg q₂ z.2)
  let π₂ : q.LocalCompletion →L[𝕜] q₂.LocalCompletion :=
    localCompletionMap (LinearMap.snd 𝕜 E F) (C := 1) fun z ↦ by
      simp only [q, add_apply, Seminorm.comp_apply, LinearMap.snd_apply, one_mul]
      exact le_add_of_nonneg_left (apply_nonneg q₁ z.1)
  let ι₁ : p₁.LocalCompletion →L[𝕜] p.LocalCompletion :=
    localCompletionMap (LinearMap.inl 𝕜 E F) (C := 1) fun x ↦ by
      change p (x, 0) ≤ 1 * p₁ x
      simp [p₁]
  let ι₂ : p₂.LocalCompletion →L[𝕜] p.LocalCompletion :=
    localCompletionMap (LinearMap.inr 𝕜 E F) (C := 1) fun y ↦ by
      change p (0, y) ≤ 1 * p₂ y
      simp [p₂]
  have hfac : Seminorm.localLinkingOfLe hpq =
      ι₁ ∘L Seminorm.localLinkingOfLe hpq₁ ∘L π₁ +
        ι₂ ∘L Seminorm.localLinkingOfLe hpq₂ ∘L π₂ := by
    ext u
    induction u using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih z =>
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion, add_apply,
        ContinuousLinearMap.comp_apply, π₁, π₂, ι₁, ι₂, localCompletionMap_apply_toLocalCompletion,
        LinearMap.fst_apply, LinearMap.snd_apply]
      rw [← map_add]
      exact congrArg p.toLocalCompletion (Prod.ext (by simp) (by simp))
  rw [hfac]
  exact Submodule.add_mem
    (compactOperator (RingHom.id 𝕜) q.LocalCompletion p.LocalCompletion)
    ((hcomp₁.comp_clm π₁).clm_comp ι₁)
    ((hcomp₂.comp_clm π₂).clm_comp ι₂)

end Prod

end ProductPermanence

/-! ### Real scalar restriction of nuclear operators and nuclear spaces -/

namespace ContinuousLinearMap

open TauCeti

section RestrictScalarsNuclearOperator

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Scalar restriction from `ℂ` to `ℝ` preserves Banach-space nuclear operators: if
`T : E →L[ℂ] F` belongs to `TauCeti.nuclearOperators ℂ E F`, then `T.restrictScalars ℝ` belongs
to `TauCeti.nuclearOperators ℝ E F`. -/
theorem restrictScalars_real_mem_nuclearOperators {T : E →L[ℂ] F}
    (hT : T ∈ nuclearOperators ℂ E F) :
    T.restrictScalars ℝ ∈ nuclearOperators ℝ E F := by
  rw [mem_nuclearOperators_iff_exists_hasSum] at hT
  obtain ⟨φ, y, hsum, hT_sum⟩ := hT
  let mulNegI : E →L[ℝ] E :=
    ((-Complex.I) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hmulNegI_norm : ‖mulNegI‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(-Complex.I) • x‖ ≤ 1 * ‖x‖
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  let φRe : ℕ → StrongDual ℝ E := fun n ↦ Complex.reCLM.comp ((φ n).restrictScalars ℝ)
  let φIm : ℕ → StrongDual ℝ E := fun n ↦ (φRe n).comp mulNegI
  have hnorm_re : ∀ n, ‖φRe n‖ ≤ ‖φ n‖ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (φ n)) fun x ↦ ?_
    exact (Complex.abs_re_le_norm (φ n x)).trans ((φ n).le_opNorm x)
  have hnorm_im : ∀ n, ‖φIm n‖ ≤ ‖φ n‖ := fun n ↦ by
    calc
      ‖φIm n‖ ≤ ‖φRe n‖ * ‖mulNegI‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖φ n‖ * 1 := mul_le_mul (hnorm_re n) hmulNegI_norm (norm_nonneg _) (norm_nonneg _)
      _ = ‖φ n‖ := mul_one _
  let T₁ : E →L[ℝ] F := ∑' n, (φRe n).smulRight (y n)
  let T₂ : E →L[ℝ] F := ∑' n, (φIm n).smulRight (Complex.I • y n)
  have hsum₁ : Summable fun n ↦ ‖φRe n‖ * ‖y n‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (hnorm_re n) (norm_nonneg _)
  have hsum₂ : Summable fun n ↦ ‖φIm n‖ * ‖Complex.I • y n‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right (hnorm_im n) (norm_nonneg _)
  have hop₁ : Summable fun n ↦ (φRe n).smulRight (y n) :=
    Summable.of_norm_bounded hsum₁ fun n ↦ by simp [ContinuousLinearMap.norm_smulRight_apply]
  have hop₂ : Summable fun n ↦ (φIm n).smulRight (Complex.I • y n) :=
    Summable.of_norm_bounded hsum₂ fun n ↦ by simp [ContinuousLinearMap.norm_smulRight_apply]
  have hT₁_mem : T₁ ∈ nuclearOperators ℝ E F := by
    rw [mem_nuclearOperators_iff_exists_hasSum]
    refine ⟨φRe, y, hsum₁, fun x ↦ ?_⟩
    simpa [T₁] using (ContinuousLinearMap.apply ℝ F x).hasSum hop₁.hasSum
  have hT₂_mem : T₂ ∈ nuclearOperators ℝ E F := by
    rw [mem_nuclearOperators_iff_exists_hasSum]
    refine ⟨φIm, fun n ↦ Complex.I • y n, hsum₂, fun x ↦ ?_⟩
    simpa [T₂] using (ContinuousLinearMap.apply ℝ F x).hasSum hop₂.hasSum
  have hdecomp : ∀ (n : ℕ) (x : E),
      φ n x • y n = φRe n x • y n + φIm n x • (Complex.I • y n) := fun n x ↦ by
    have him : φIm n x = (φ n x).im := by
      change (φ n ((-Complex.I) • x)).re = (φ n x).im
      rw [map_smul, smul_eq_mul]
      simp
    rw [him]
    have hz : φ n x = ((φ n x).re : ℂ) + ((φ n x).im : ℂ) * Complex.I :=
      (Complex.re_add_im (φ n x)).symm
    conv_lhs => rw [hz]
    rw [add_smul, mul_smul]
    rfl
  have hT_eq : T.restrictScalars ℝ = T₁ + T₂ := by
    ext x
    have h₁ : HasSum (fun n ↦ φRe n x • y n) (T₁ x) := by
      simpa [T₁] using (ContinuousLinearMap.apply ℝ F x).hasSum hop₁.hasSum
    have h₂ : HasSum (fun n ↦ φIm n x • (Complex.I • y n)) (T₂ x) := by
      simpa [T₂] using (ContinuousLinearMap.apply ℝ F x).hasSum hop₂.hasSum
    have h12 : HasSum (fun n ↦ φ n x • y n) (T₁ x + T₂ x) :=
      (h₁.add h₂).congr_fun fun n ↦ hdecomp n x
    exact (hT_sum x).unique h12
  rw [hT_eq]
  exact Submodule.add_mem _ hT₁_mem hT₂_mem

end RestrictScalarsNuclearOperator

end ContinuousLinearMap

section RestrictScalarsSpace

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

omit [TopologicalSpace F] in
/-- Canonical `ℝ`-linear equivalence between `(q.restrictScalars ℝ).LocalCompletion` and
`q.LocalCompletion` (viewed as a real Banach space). -/
private def localCompletionRestrictScalarsEquiv (q : Seminorm ℂ F) :
    (q.restrictScalars ℝ).LocalCompletion ≃L[ℝ] q.LocalCompletion :=
  let fwd : (q.restrictScalars ℝ).LocalCompletion →L[ℝ] q.LocalCompletion :=
    (q.restrictScalars ℝ).localCompletionLift (q.toLocalCompletion.restrictScalars ℝ) 1 fun x ↦ by
      simp
  let invBase : q.Pre →L[ℝ] (q.restrictScalars ℝ).LocalCompletion :=
    ((q.restrictScalars ℝ).toLocalCompletion.comp
      (q.ofPre.restrictScalars ℝ).toLinearMap).mkContinuous 1 fun x ↦ by
        rw [LinearMap.comp_apply, Seminorm.norm_toLocalCompletion, one_mul]
        exact le_rfl
  let inv : q.LocalCompletion →L[ℝ] (q.restrictScalars ℝ).LocalCompletion :=
    invBase.fromCompletion
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun u ↦ by
      induction u using (q.restrictScalars ℝ).localCompletionInduction with
      | hclosed => exact isClosed_eq (by fun_prop) continuous_id
      | ih x =>
        rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
        change invBase.fromCompletion (q.toPre x : UniformSpace.Completion q.Pre) = _
        rw [ContinuousLinearMap.fromCompletion_apply_coe]
        rfl)
    (fun v ↦ by
      induction v using q.localCompletionInduction with
      | hclosed => exact isClosed_eq (by fun_prop) continuous_id
      | ih x =>
        change fwd (invBase.fromCompletion (q.toPre x : UniformSpace.Completion q.Pre)) =
          q.toLocalCompletion x
        rw [ContinuousLinearMap.fromCompletion_apply_coe]
        change fwd ((q.restrictScalars ℝ).toLocalCompletion x) = q.toLocalCompletion x
        exact (q.restrictScalars ℝ).localCompletionLift_apply_toLocalCompletion _ 1 _ x)

omit [TopologicalSpace F] in
@[simp]
private theorem localCompletionRestrictScalarsEquiv_apply_toLocalCompletion
    (q : Seminorm ℂ F) (x : F) :
    localCompletionRestrictScalarsEquiv q ((q.restrictScalars ℝ).toLocalCompletion x) =
      q.toLocalCompletion x :=
  (q.restrictScalars ℝ).localCompletionLift_apply_toLocalCompletion
    (q.toLocalCompletion.restrictScalars ℝ) 1 (fun y ↦ by simp) x

omit [TopologicalSpace F] in
@[simp]
private theorem localCompletionRestrictScalarsEquiv_symm_apply_toLocalCompletion
    (q : Seminorm ℂ F) (x : F) :
    (localCompletionRestrictScalarsEquiv q).symm (q.toLocalCompletion x) =
      (q.restrictScalars ℝ).toLocalCompletion x := by
  apply (localCompletionRestrictScalarsEquiv q).injective
  rw [(localCompletionRestrictScalarsEquiv q).apply_symm_apply,
    localCompletionRestrictScalarsEquiv_apply_toLocalCompletion]

private theorem withSeminorms_restrictScalars_real [PolynormableSpace ℂ F] :
    WithSeminorms (fun q : {r : Seminorm ℂ F // Continuous r} ↦ q.1.restrictScalars ℝ) := by
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup ℂ F
  have h := PolynormableSpace.withSeminorms ℂ F
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at h ⊢
  exact h

/-- Scalar restriction from `ℂ` to `ℝ` preserves nuclearity of polynormable locally convex
spaces. -/
theorem IsNuclearSpace.restrictScalars_real [PolynormableSpace ℂ F] [hF : IsNuclearSpace ℂ F] :
    IsNuclearSpace ℝ F := by
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup ℂ F
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨s, C, -, hp_le⟩ :=
    Seminorm.bound_of_continuous (withSeminorms_restrictScalars_real (F := F)) p hp
  let p₁ : Seminorm ℂ F := C • s.sup (fun q : {r : Seminorm ℂ F // Continuous r} ↦ q.1)
  have hp₁ : Continuous p₁ :=
    (Seminorm.continuous_finsetSup fun q _ ↦ q.2).const_smul (C : ℝ)
  obtain ⟨q₂, hq₂, hp₁q₂, hnuc⟩ := hF.exists_le_mem_nuclearOperators p₁ hp₁
  let q : Seminorm ℝ F := q₂.restrictScalars ℝ
  have hq : Continuous q := hq₂
  have hp_le_p₁ : p ≤ p₁.restrictScalars ℝ := fun x ↦ by
    refine (hp_le x).trans ?_
    change (C : ℝ) * (s.sup fun q : {r : Seminorm ℂ F // Continuous r} ↦
        q.1.restrictScalars ℝ) x ≤
      (C : ℝ) * (s.sup fun q : {r : Seminorm ℂ F // Continuous r} ↦ q.1) x
    gcongr
    refine Seminorm.finset_sup_apply_le (apply_nonneg _ x) fun q hq_mem ↦ ?_
    exact (Finset.le_sup (f := fun r : {r : Seminorm ℂ F // Continuous r} ↦ r.1) hq_mem) x
  have hpq : p ≤ q := hp_le_p₁.trans hp₁q₂
  refine ⟨q, hq, hpq, ?_⟩
  let eQ := localCompletionRestrictScalarsEquiv q₂
  let eP₁ := localCompletionRestrictScalarsEquiv p₁
  let jP : (p₁.restrictScalars ℝ).LocalCompletion →L[ℝ] p.LocalCompletion :=
    Seminorm.localLinkingOfLe hp_le_p₁
  have hfac : Seminorm.localLinkingOfLe hpq =
      (jP ∘L eP₁.symm.toContinuousLinearMap) ∘L
        (Seminorm.localLinkingOfLe hp₁q₂).restrictScalars ℝ ∘L
          eQ.toContinuousLinearMap := by
    ext u
    induction u using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eQ, eP₁, q,
        localCompletionRestrictScalarsEquiv_apply_toLocalCompletion,
        ContinuousLinearMap.coe_restrictScalars',
        localCompletionRestrictScalarsEquiv_symm_apply_toLocalCompletion, jP]
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _
    (TauCeti.comp_right_mem_nuclearOperators
      (ContinuousLinearMap.restrictScalars_real_mem_nuclearOperators hnuc) _)

/-- Scalar restriction from `ℂ` to `ℝ` preserves the Schwartz property of polynormable locally
convex spaces. -/
theorem IsSchwartzSpace.restrictScalars_real [PolynormableSpace ℂ F] [hF : IsSchwartzSpace ℂ F] :
    IsSchwartzSpace ℝ F := by
  have : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup ℂ F
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨s, C, -, hp_le⟩ :=
    Seminorm.bound_of_continuous (withSeminorms_restrictScalars_real (F := F)) p hp
  let p₁ : Seminorm ℂ F := C • s.sup (fun q : {r : Seminorm ℂ F // Continuous r} ↦ q.1)
  have hp₁ : Continuous p₁ :=
    (Seminorm.continuous_finsetSup fun q _ ↦ q.2).const_smul (C : ℝ)
  obtain ⟨q₂, hq₂, hp₁q₂, hcomp⟩ := hF.exists_le_isCompactOperator p₁ hp₁
  let q : Seminorm ℝ F := q₂.restrictScalars ℝ
  have hq : Continuous q := hq₂
  have hp_le_p₁ : p ≤ p₁.restrictScalars ℝ := fun x ↦ by
    refine (hp_le x).trans ?_
    change (C : ℝ) * (s.sup fun q : {r : Seminorm ℂ F // Continuous r} ↦
        q.1.restrictScalars ℝ) x ≤
      (C : ℝ) * (s.sup fun q : {r : Seminorm ℂ F // Continuous r} ↦ q.1) x
    gcongr
    refine Seminorm.finset_sup_apply_le (apply_nonneg _ x) fun q hq_mem ↦ ?_
    exact (Finset.le_sup (f := fun r : {r : Seminorm ℂ F // Continuous r} ↦ r.1) hq_mem) x
  have hpq : p ≤ q := hp_le_p₁.trans hp₁q₂
  refine ⟨q, hq, hpq, ?_⟩
  let eQ := localCompletionRestrictScalarsEquiv q₂
  let eP₁ := localCompletionRestrictScalarsEquiv p₁
  let jP : (p₁.restrictScalars ℝ).LocalCompletion →L[ℝ] p.LocalCompletion :=
    Seminorm.localLinkingOfLe hp_le_p₁
  have hfac : Seminorm.localLinkingOfLe hpq =
      (jP ∘L eP₁.symm.toContinuousLinearMap) ∘L
        (Seminorm.localLinkingOfLe hp₁q₂).restrictScalars ℝ ∘L
          eQ.toContinuousLinearMap := by
    ext u
    induction u using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eQ, eP₁, q,
        localCompletionRestrictScalarsEquiv_apply_toLocalCompletion,
        ContinuousLinearMap.coe_restrictScalars',
        localCompletionRestrictScalarsEquiv_symm_apply_toLocalCompletion, jP]
  have hcomp_real : IsCompactOperator ((Seminorm.localLinkingOfLe hp₁q₂).restrictScalars ℝ) :=
    hcomp
  rw [hfac, ContinuousLinearMap.coe_comp]
  exact (hcomp_real.comp_clm eQ.toContinuousLinearMap).clm_comp
    (jP ∘L eP₁.symm.toContinuousLinearMap)

end RestrictScalarsSpace

/-! ### Real Schwartz spaces `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` and `𝓢(ℝ, ℝ)` -/

namespace SchwartzMap

section RealDecomposition

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical continuous `ℝ`-linear equivalence `𝓢(E, ℂ) ≃L[ℝ] 𝓢(E, ℝ) × 𝓢(E, ℝ)` decomposing
each complex-valued Schwartz function `f` into its real and imaginary parts
`(f.postcompCLM Complex.reCLM, f.postcompCLM Complex.imCLM)`. -/
def complexEquivRealProd : 𝓢(E, ℂ) ≃L[ℝ] 𝓢(E, ℝ) × 𝓢(E, ℝ) :=
  let mulI : ℝ →L[ℝ] ℂ :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I
  ContinuousLinearEquiv.equivOfInverse
    ((SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM).prod
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM))
    ((SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).comp
        (ContinuousLinearMap.fst ℝ 𝓢(E, ℝ) 𝓢(E, ℝ)) +
      (SchwartzMap.postcompCLM (𝕜 := ℝ) mulI).comp
        (ContinuousLinearMap.snd ℝ 𝓢(E, ℝ) 𝓢(E, ℝ)))
    (fun f ↦ by
      ext x
      simp [mulI, Complex.re_add_im])
    (fun ⟨g, h⟩ ↦ by
      ext x <;> simp [mulI])

variable {E}

/-- Definitional unfolding of `SchwartzMap.complexEquivRealProd`. -/
theorem complexEquivRealProd_def (f : 𝓢(E, ℂ)) :
    complexEquivRealProd E f =
      (f.postcompCLM Complex.reCLM, f.postcompCLM Complex.imCLM) := rfl

/-- The first component of `complexEquivRealProd E f` is the real part `f.postcompCLM reCLM`. -/
@[simp, grind =]
theorem complexEquivRealProd_apply_fst (f : 𝓢(E, ℂ)) :
    (complexEquivRealProd E f).1 = f.postcompCLM Complex.reCLM := rfl

/-- The second component of `complexEquivRealProd E f` is the imaginary part
`f.postcompCLM imCLM`. -/
@[simp, grind =]
theorem complexEquivRealProd_apply_snd (f : 𝓢(E, ℂ)) :
    (complexEquivRealProd E f).2 = f.postcompCLM Complex.imCLM := rfl

/-- Pointwise evaluation of `(complexEquivRealProd E).symm`. -/
@[simp, grind =]
theorem complexEquivRealProd_symm_apply (gh : 𝓢(E, ℝ) × 𝓢(E, ℝ)) (x : E) :
    (complexEquivRealProd E).symm gh x = (gh.1 x : ℂ) + (gh.2 x : ℂ) * Complex.I := by
  simp [complexEquivRealProd]

end RealDecomposition

section RealNuclearity

/-- **Real nuclearity of Euclidean Schwartz space**: `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` is a
nuclear locally convex space over `ℝ` for every dimension `d : ℕ`. -/
theorem isNuclearSpace_real (d : ℕ) : IsNuclearSpace ℝ 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have _ : PolynormableSpace ℂ 𝓢(E, ℂ) :=
    (schwartz_withSeminorms ℂ E ℂ).toPolynormableSpace
  have _ : IsNuclearSpace ℂ 𝓢(E, ℂ) := SchwartzMap.isNuclearSpace d
  have _ : IsNuclearSpace ℝ 𝓢(E, ℂ) := IsNuclearSpace.restrictScalars_real
  refine IsNuclearSpace.of_retract
    (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)
    (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM) ?_
  ext f x
  simp

/-- `𝓢(EuclideanSpace ℝ (Fin d), ℝ)` is a Schwartz locally convex space over `ℝ` for every
dimension `d : ℕ`. -/
theorem isSchwartzSpace_real (d : ℕ) : IsSchwartzSpace ℝ 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  let _ : IsNuclearSpace ℝ 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := isNuclearSpace_real d
  IsNuclearSpace.toIsSchwartzSpace

/-- Canonical continuous `ℝ`-linear equivalence `𝓢(ℝ, ℝ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)`
identifying real-valued Schwartz functions on `ℝ` with those on `EuclideanSpace ℝ (Fin 1)` via
evaluation at coordinate `0`. -/
def realLineEquivFinOne : 𝓢(ℝ, ℝ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 1), ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      EuclideanSpace.finOneEquivReal.toContinuousLinearEquiv)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv)
    (fun _ ↦ by ext t; simp)
    (fun _ ↦ by ext x; simp)

/-- Definitional unfolding of `SchwartzMap.realLineEquivFinOne`. -/
theorem realLineEquivFinOne_def (f : 𝓢(ℝ, ℝ)) :
    realLineEquivFinOne f =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        EuclideanSpace.finOneEquivReal.toContinuousLinearEquiv f := rfl

/-- Pointwise evaluation of `realLineEquivFinOne` at `x : EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =]
theorem realLineEquivFinOne_apply (f : 𝓢(ℝ, ℝ)) (x : EuclideanSpace ℝ (Fin 1)) :
    realLineEquivFinOne f x = f (x 0) := rfl

/-- Pointwise evaluation of `realLineEquivFinOne.symm` at `t : ℝ`. -/
@[simp, grind =]
theorem realLineEquivFinOne_symm_apply (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) (t : ℝ) :
    realLineEquivFinOne.symm g t = g (EuclideanSpace.single (0 : Fin 1) t) := rfl

/-- The real-line Schwartz space `𝓢(ℝ, ℝ)` is a Fréchet space over `ℝ`. -/
theorem isFrechetSpace_real_line : IsFrechetSpace ℝ 𝓢(ℝ, ℝ) :=
  SchwartzMap.isFrechetSpace

/-- **Real nuclearity of `𝓢(ℝ, ℝ)`**: the real Schwartz space on the real line is a nuclear
locally convex space over `ℝ`. -/
theorem isNuclearSpace_real_line : IsNuclearSpace ℝ 𝓢(ℝ, ℝ) :=
  let _ : IsNuclearSpace ℝ 𝓢(EuclideanSpace ℝ (Fin 1), ℝ) := isNuclearSpace_real 1
  IsNuclearSpace.of_continuousLinearEquiv realLineEquivFinOne

/-- The real Schwartz space `𝓢(ℝ, ℝ)` is a Schwartz locally convex space over `ℝ`. -/
theorem isSchwartzSpace_real_line : IsSchwartzSpace ℝ 𝓢(ℝ, ℝ) :=
  let _ : IsNuclearSpace ℝ 𝓢(ℝ, ℝ) := isNuclearSpace_real_line
  IsNuclearSpace.toIsSchwartzSpace

/-- Non-vacuity witness: the zeroth Hermite Schwartz function `TauCeti.hermiteSchwartzMap 0` in
`𝓢(ℝ, ℝ)` (normalized Gaussian) is nonzero. -/
theorem hermiteSchwartzMap_zero_ne_zero : TauCeti.hermiteSchwartzMap 0 ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  rw [TauCeti.hermiteSchwartzMap_apply, TauCeti.hermiteFunction_zero, zero_apply] at h0
  have hne : Real.exp (-(0 ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
  exact hne h0

/-- Non-vacuity witness: `𝓢(ℝ, ℝ)` is nontrivial. -/
theorem nontrivial_real_line : Nontrivial 𝓢(ℝ, ℝ) :=
  ⟨⟨TauCeti.hermiteSchwartzMap 0, 0, hermiteSchwartzMap_zero_ne_zero⟩⟩

end RealNuclearity

end SchwartzMap

end
