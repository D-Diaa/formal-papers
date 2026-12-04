/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.CollarChart
public import PaperLib.Analysis.PDE.SmoothDomainGreen

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.Wkp.Gluing

/-!
# Orthogonal Collar Sobolev Transfer Operators

This module builds the `W^{1,2}` zero-extension, half-space density, smooth product cutoff, and
orthogonal collar cutoff-pullback / pushforward-extension operators between a smooth bounded convex
domain `Ω₀` and the flat Euclidean upper half-space `halfSpaceD`.

## Main declarations

* `TauCeti.exists_w1p_zeroExt_of_compact_support`: `W^{1,2}` zero-extension from a compactly
  supported subset via two-set gluing.
* `TauCeti.denseRange_restrictL_ofTestFunction_halfSpaceD`: density of global test functions
  restricted to `halfSpaceD`.
* `TauCeti.exists_product_cylinder_bump_D`: smooth product cutoff on `D` with vanishing normal
  derivative on the boundary hyperplane `{0} × E`.
* `TauCeti.exists_collarCutPullL`: bounded linear cutoff-pullback `W^{1,2}(Ω₀) → W^{1,2}(H)`.
* `TauCeti.exists_collarPushExtL`: bounded linear cutoff-pushforward
  `W^{1,2}(H) → W^{1,2}(Ω₀)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap Module
open scoped Topology ContDiff InnerProductSpace NNReal ENNReal Matrix Distributions Gradient

namespace TauCeti

section CollarTransferHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Zero-extension of a `W^{1,2}(V ⊓ Ω)` function vanishing a.e. outside a compact set `K ⊆ V`,
constructed via two-set gluing at order `1`. -/
theorem exists_w1p_zeroExt_of_compact_support {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {V Ω : Opens X} {K : Set X} (hK : IsCompact K) (hKV : K ⊆ (V : Set X))
    (w : W1p μ (V ⊓ Ω) 2)
    (hw0 : (W1p.value w : X → ℝ)
      =ᵐ[μ.restrict (((V ⊓ Ω : Opens X) : Set X) ∩ Kᶜ)] 0) :
    ∃ w_ext : W1p μ Ω 2,
      W1p.restrictL (inf_le_right : V ⊓ Ω ≤ Ω) w_ext = w ∧
      (W1p.value w_ext : X → ℝ) =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] 0 ∧
      (W1p.gradient w_ext : X → X) =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] 0 ∧
      ‖w_ext‖ ≤ ‖w‖ := by
  let U_c : Opens X := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  let cov : Bool → Opens X := fun b ↦ if b then V ⊓ Ω else U_c ⊓ Ω
  have hle : ∀ b : Bool, cov b ≤ Ω := fun b ↦ by cases b <;> exact inf_le_right
  have hcov : Ω ≤ ⨆ b : Bool, cov b := by
    intro x hx; rw [Opens.mem_iSup]
    by_cases hxK : x ∈ K
    · exact ⟨true, hKV hxK, hx⟩
    · exact ⟨false, hxK, hx⟩
  let pieces : ∀ b : Bool, Wkp μ (cov b) 2 1 := fun b ↦
    match b with
    | true => w
    | false => 0
  have hval_zero : ∀ U : Opens X, W1p.value (0 : W1p μ U 2) = 0 := fun U ↦ by
    rw [← W1p.valueL_apply, map_zero]
  have hgrad_zero : ∀ U : Opens X, W1p.gradient (0 : W1p μ U 2) = 0 := fun U ↦ by
    rw [← W1p.gradientL_apply, map_zero]
  have hcompat : ∀ i j : Bool,
      Wkp.restrictL (inf_le_left : cov i ⊓ cov j ≤ cov i) 1 (pieces i) =
        Wkp.restrictL (inf_le_right : cov i ⊓ cov j ≤ cov j) 1 (pieces j) := by
    intro i j; cases i <;> cases j
    · simp [pieces]
    · apply Wkp.ext 1; apply Lp.ext
      have hsub : ((cov false ⊓ cov true : Opens X) : Set X) ⊆
          ((V ⊓ Ω : Opens X) : Set X) ∩ Kᶜ :=
        fun x ⟨⟨hxK, hxΩ⟩, ⟨hxV, _⟩⟩ ↦ ⟨⟨hxV, hxΩ⟩, hxK⟩
      have hle_fl : cov false ⊓ cov true ≤ cov false := inf_le_left
      filter_upwards [Wkp.value_restrictL_ae hle_fl 1 (pieces false),
        Wkp.value_restrictL_ae (inf_le_right : cov false ⊓ cov true ≤ cov true) 1 (pieces true),
        ae_mono (Measure.restrict_mono hsub le_rfl) hw0,
        (Lp.coeFn_zero ℝ 2 (μ.restrict ((cov false : Opens X) : Set X))).filter_mono
          (ae_mono (Measure.restrict_mono hle_fl le_rfl))]
        with x h1 h2 h3 h4
      rw [h1, h2]
      have h0 : Wkp.value 1 (pieces false) = 0 := by
        change Wkp.value 1 (0 : Wkp μ (cov false) 2 1) = 0
        rw [← Wkp.valueL_apply, map_zero]
      have hw1 : Wkp.value 1 (pieces true) = W1p.value w := Wkp.value_one w
      rw [h0, hw1]; exact h4.trans h3.symm
    · apply Wkp.ext 1; apply Lp.ext
      have hsub : ((cov true ⊓ cov false : Opens X) : Set X) ⊆
          ((V ⊓ Ω : Opens X) : Set X) ∩ Kᶜ :=
        fun x ⟨⟨hxV, hxΩ⟩, ⟨hxK, _⟩⟩ ↦ ⟨⟨hxV, hxΩ⟩, hxK⟩
      have hle_fr : cov true ⊓ cov false ≤ cov false := inf_le_right
      filter_upwards [Wkp.value_restrictL_ae (inf_le_left : cov true ⊓ cov false ≤ cov true) 1
          (pieces true),
        Wkp.value_restrictL_ae hle_fr 1 (pieces false),
        ae_mono (Measure.restrict_mono hsub le_rfl) hw0,
        (Lp.coeFn_zero ℝ 2 (μ.restrict ((cov false : Opens X) : Set X))).filter_mono
          (ae_mono (Measure.restrict_mono hle_fr le_rfl))]
        with x h1 h2 h3 h4
      rw [h1, h2]
      have h0 : Wkp.value 1 (pieces false) = 0 := by
        change Wkp.value 1 (0 : Wkp μ (cov false) 2 1) = 0
        rw [← Wkp.valueL_apply, map_zero]
      have hw1 : Wkp.value 1 (pieces true) = W1p.value w := Wkp.value_one w
      rw [h0, hw1]; exact h3.trans h4.symm
    · simp [pieces]
  obtain ⟨w_ext, hres, hnorm⟩ := Wkp.exists_glue_of_restrictL_eq hle hcov 1 pieces hcompat
  have htrue : W1p.restrictL (inf_le_right : V ⊓ Ω ≤ Ω) w_ext = w := by
    have ht := hres true; rw [Wkp.restrictL_one] at ht; exact ht
  have hfalse : W1p.restrictL (inf_le_right : U_c ⊓ Ω ≤ Ω) w_ext = 0 := by
    have hf := hres false; rw [Wkp.restrictL_one] at hf; exact hf
  have hval0 : (W1p.value w_ext : X → ℝ) =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] 0 := by
    have h1 := W1p.value_restrictL_ae (inf_le_right : U_c ⊓ Ω ≤ Ω) w_ext
    rw [hfalse, hval_zero] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℝ 2 _)
  have hgrad0 : (W1p.gradient w_ext : X → X) =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] 0 := by
    have h1 := W1p.gradient_restrictL_ae (inf_le_right : U_c ⊓ Ω ≤ Ω) w_ext
    rw [hfalse, hgrad_zero] at h1
    exact h1.symm.trans (Lp.coeFn_zero X 2 _)
  have hle_norm : ‖(w_ext : W1p μ Ω 2)‖ ≤ ‖w‖ := by
    have hsum : ∑ b : Bool, ‖pieces b‖ = ‖w‖ := by
      rw [Fintype.sum_bool]
      simp only [pieces, norm_zero, add_zero]
      exact rfl
    exact hnorm.trans_eq hsum
  exact ⟨w_ext, htrue, hval0, hgrad0, hle_norm⟩

/-- Lift a bounded linear map `P : W → W1p μ (V ⊓ Ω) 2` vanishing outside compact `K ⊆ V`
to a bounded linear zero-extension `T : W →L[ℝ] W1p μ Ω 2`. -/
private theorem exists_linear_zeroExt_of_compact_support
    {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {V Ω : Opens X} {K : Set X} (hK : IsCompact K) (hKV : K ⊆ (V : Set X))
    (P : W → W1p μ (V ⊓ Ω) 2)
    (hP_add : ∀ u₁ u₂, P (u₁ + u₂) = P u₁ + P u₂)
    (hP_smul : ∀ (c : ℝ) u, P (c • u) = c • P u)
    {C : ℝ} (hP_norm : ∀ u, ‖P u‖ ≤ C * ‖u‖)
    (hP0 : ∀ u : W, (W1p.value (P u) : X → ℝ)
      =ᵐ[μ.restrict (((V ⊓ Ω : Opens X) : Set X) ∩ Kᶜ)] 0) :
    ∃ T : W →L[ℝ] W1p μ Ω 2, ∀ u : W,
      W1p.restrictL (inf_le_right : V ⊓ Ω ≤ Ω) (T u) = P u ∧
      (W1p.value (T u) : X → ℝ) =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] 0 ∧
      (W1p.gradient (T u) : X → X) =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] 0 := by
  have hex : ∀ u : W, ∃ w_ext : W1p μ Ω 2,
      W1p.restrictL (inf_le_right : V ⊓ Ω ≤ Ω) w_ext = P u ∧
      (W1p.value w_ext : X → ℝ) =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] 0 ∧
      (W1p.gradient w_ext : X → X) =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] 0 ∧
      ‖w_ext‖ ≤ ‖P u‖ :=
    fun u ↦ exists_w1p_zeroExt_of_compact_support hK hKV (P u) (hP0 u)
  choose extFn hres hval0 hgrad0 hnorm using hex
  have hunion : (Ω : Set X) = ((V ⊓ Ω : Opens X) : Set X) ∪ (Kᶜ ∩ (Ω : Set X)) := by
    ext x; constructor
    · intro hx; by_cases hm : x ∈ K
      · exact Or.inl ⟨hKV hm, hx⟩
      · exact Or.inr ⟨hm, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  have hglue_ae : ∀ (f g : X → ℝ),
      f =ᵐ[μ.restrict ((V ⊓ Ω : Opens X) : Set X)] g →
      f =ᵐ[μ.restrict (Kᶜ ∩ (Ω : Set X))] g →
      f =ᵐ[μ.restrict (Ω : Set X)] g := fun f g h1 h2 ↦ by
    have h12 :
        f =ᵐ[μ.restrict (((V ⊓ Ω : Opens X) : Set X) ∪ (Kᶜ ∩ (Ω : Set X)))] g :=
      (ae_restrict_union_iff _ _ _).2 ⟨h1, h2⟩
    rwa [← hunion] at h12
  have hlin_add : ∀ u₁ u₂, extFn (u₁ + u₂) = extFn u₁ + extFn u₂ := by
    intro u₁ u₂
    apply W1p.ext_value; apply Lp.ext; refine hglue_ae _ _ ?_ ?_
    · have h : W1p.restrictL (inf_le_right : V ⊓ Ω ≤ Ω) (extFn (u₁ + u₂)) =
          W1p.restrictL (inf_le_right : V ⊓ Ω ≤ Ω) (extFn u₁ + extFn u₂) := by
        rw [map_add, hres, hres, hres, hP_add]
      filter_upwards [W1p.value_restrictL_ae _ (extFn (u₁ + u₂)),
        W1p.value_restrictL_ae _ (extFn u₁ + extFn u₂)] with x ha hb
      rw [← ha, ← hb, congrArg W1p.value h]
    · have hval_add : W1p.value (extFn u₁ + extFn u₂) =
          W1p.value (extFn u₁) + W1p.value (extFn u₂) := by
        rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
      rw [hval_add]
      filter_upwards [hval0 (u₁ + u₂), hval0 u₁, hval0 u₂,
        (Lp.coeFn_add (W1p.value (extFn u₁)) (W1p.value (extFn u₂))).filter_mono
          (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl))] with x h0 h1 h2 ha
      rw [h0, ha, Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]
  have hlin_smul : ∀ (c : ℝ) (u : W), extFn (c • u) = c • extFn u := by
    intro c u
    apply W1p.ext_value; apply Lp.ext; refine hglue_ae _ _ ?_ ?_
    · have h : W1p.restrictL (inf_le_right : V ⊓ Ω ≤ Ω) (extFn (c • u)) =
          W1p.restrictL (inf_le_right : V ⊓ Ω ≤ Ω) (c • extFn u) := by
        rw [map_smul, hres, hres, hP_smul]
      filter_upwards [W1p.value_restrictL_ae _ (extFn (c • u)),
        W1p.value_restrictL_ae _ (c • extFn u)] with x ha hb
      rw [← ha, ← hb, congrArg W1p.value h]
    · have hval_sm : W1p.value (c • extFn u) = c • W1p.value (extFn u) := by
        rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      rw [hval_sm]
      filter_upwards [hval0 (c • u), hval0 u,
        (Lp.coeFn_smul c (W1p.value (extFn u))).filter_mono
          (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl))] with x h0 h1 hs
      rw [h0, hs, Pi.smul_apply, h1, Pi.zero_apply, smul_zero]
  refine ⟨LinearMap.mkContinuous ⟨⟨extFn, hlin_add⟩, hlin_smul⟩ C
    fun u ↦ (hnorm u).trans (hP_norm u), fun u ↦ ⟨hres u, hval0 u, hgrad0 u⟩⟩

/-- Global test functions restricted to `halfSpaceD` are dense in `W^{1,2}(halfSpaceD)`. -/
theorem denseRange_restrictL_ofTestFunction_halfSpaceD :
    DenseRange (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ) ↦
      W1p.restrictL (le_top (a := halfSpaceD (E := E)))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  intro v
  let w_X : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.extendByReflectionL 0 (pullHalfSpaceD v)
  have htop_eq : ((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) : Set _) =
      (eSplit (E := E)).symm.toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) := by simp
  let w_D : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) 2 :=
    W1p.compAffineIsometryEquivL (eSplit (E := E)).symm.toAffineIsometryEquiv htop_eq w_X
  have hres : W1p.restrictL (le_top (a := halfSpaceD (E := E))) w_D = v := by
    apply W1p.ext_value; apply Lp.ext
    have heq : (halfSpaceD (E := E) : Set _) =
        (eSplit (E := E)).symm ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
      coe_halfSpaceD_eq_preimage_normalHalfSpace
    have hmp : MeasurePreserving (eSplit (E := E)).symm (volume.restrict (halfSpaceD (E := E)))
        (volume.restrict (normalHalfSpace (E := E) 0)) := by
      simpa only [← heq] using
        (eSplit (E := E)).symm.measurePreserving.restrict_preimage
          (normalHalfSpace (E := E) 0).isOpen.measurableSet
    have href : (W1p.value w_X : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)] W1p.value (pullHalfSpaceD v) := by
      have h1 := W1p.value_restrictL_ae (le_top (a := normalHalfSpace (E := E) 0)) w_X
      rw [W1p.restrictL_extendByReflectionL] at h1; exact h1.symm
    have htop_ae : (W1p.value w_D : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)]
        fun x ↦ W1p.value w_X (eSplit.symm x) := by
      have h := W1p.value_compAffineIsometryEquivL_ae
        (eSplit (E := E)).symm.toAffineIsometryEquiv htop_eq w_X
      exact h.filter_mono (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl))
    filter_upwards [W1p.value_restrictL_ae (le_top (a := halfSpaceD (E := E))) w_D,
      htop_ae, hmp.quasiMeasurePreserving.ae_eq_comp href,
      hmp.quasiMeasurePreserving.ae_eq_comp (value_pullHalfSpaceD_ae v)] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h3 h4
    rw [h1, h2, h3, h4, eSplit.apply_symm_apply]
  have hw_mem : w_D ∈ closure (range (W1p.ofTestFunctionₗ volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) 2)) :=
    W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top w_D
  rw [← hres]
  have hsub : W1p.restrictL (le_top (a := halfSpaceD (E := E))) ''
      closure (range (W1p.ofTestFunctionₗ volume
        (⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) 2)) ⊆
      closure (range (fun φ :
          𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ) ↦
        W1p.restrictL (le_top (a := halfSpaceD (E := E)))
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ))) := by
    refine (image_closure_subset_closure_image (W1p.restrictL _).continuous).trans
      (closure_mono ?_)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩; exact ⟨φ, rfl⟩
  exact hsub ⟨w_D, hw_mem, rfl⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Product smooth bump on `D` equal to `1` on `eSplit '' normalCylinder r₁ r₁`, compactly
supported inside `{x | |(eSplit.symm x).fst| ≤ r₂ ∧ ‖(eSplit.symm x).snd‖ ≤ r₂}`, with
vanishing normal derivative along the boundary hyperplane `{0} × E`. -/
theorem exists_product_cylinder_bump_D
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ z ∈ normalCylinder (E := E) r₁ r₁, χ (eSplit z) = 1) ∧
      tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
        {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂} ∧
      (∀ y : E, fderiv ℝ χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
        (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0) = 0) := by
  let b1 : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let b2 : ContDiffBump (0 : E) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let f1 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ := fun x ↦ (eSplit.symm x).fst
  let f2 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → E := fun x ↦ (eSplit.symm x).snd
  have hf1 : ContDiff ℝ ∞ f1 :=
    (WithLp.fstL 2 ℝ ℝ E).contDiff.comp (eSplit (E := E)).symm.contDiff
  have hf2 : ContDiff ℝ ∞ f2 :=
    (WithLp.sndL 2 ℝ ℝ E).contDiff.comp (eSplit (E := E)).symm.contDiff
  let χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ := fun x ↦ b1 (f1 x) * b2 (f2 x)
  have hK_closed :
      IsClosed (f1 ⁻¹' Metric.closedBall 0 r₂ ∩ f2 ⁻¹' Metric.closedBall 0 r₂) :=
    (Metric.isClosed_closedBall.preimage hf1.continuous).inter
      (Metric.isClosed_closedBall.preimage hf2.continuous)
  have hsupp_sub : Function.support χ ⊆
      f1 ⁻¹' Metric.closedBall 0 r₂ ∩ f2 ⁻¹' Metric.closedBall 0 r₂ :=
    fun x hx ↦ ⟨by simpa [b1.tsupport_eq] using subset_tsupport b1 (left_ne_zero_of_mul hx),
      by simpa [b2.tsupport_eq] using subset_tsupport b2 (right_ne_zero_of_mul hx)⟩
  have hts : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂} :=
    (closure_minimal hsupp_sub hK_closed).trans fun x ⟨h1, h2⟩ ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at h2
      exact ⟨h1, h2⟩
  have hχ_cd : ContDiff ℝ ∞ χ := (b1.contDiff.comp hf1).mul (b2.contDiff.comp hf2)
  refine ⟨χ, hχ_cd,
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) (2 * r₂)) ?_,
    fun x ↦ ⟨mul_nonneg b1.nonneg b2.nonneg, by
      have := b1.nonneg (x := f1 x); have := b1.le_one (x := f1 x)
      have := b2.nonneg (x := f2 x); have := b2.le_one (x := f2 x)
      dsimp only [χ]; nlinarith⟩,
    fun z hz ↦ ?_, hts, fun y ↦ ?_⟩
  · intro x hx
    have ⟨h1, h2⟩ := hts (subset_tsupport χ hx)
    rw [Metric.mem_closedBall, dist_zero_right, ← (eSplit (E := E)).symm.norm_map,
      WithLp.prod_norm_eq_of_L2]
    have hsq :
        ‖(eSplit.symm x).fst‖ ^ 2 + ‖(eSplit.symm x).snd‖ ^ 2 ≤ (2 * r₂) ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (eSplit.symm x).fst, norm_nonneg (eSplit.symm x).snd]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  · have hm := mem_normalCylinder.1 hz
    have h1 : b1 z.fst = 1 := b1.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact (abs_lt.2 ⟨hm.1, hm.2.1⟩).le)
    have h2 : b2 z.snd = 1 := b2.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hm.2.2.le)
    simp [χ, f1, f2, eSplit.symm_apply_apply, h1, h2]
  · set b₀ := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0
    set x₀ := eSplit (WithLp.toLp 2 ((0 : ℝ), y))
    have hb0 : (eSplit (E := E)).symm b₀ = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
      apply (eSplit (E := E)).injective; rw [eSplit.apply_symm_apply]
      ext i; refine Fin.cases ?_ ?_ i
      · simp [b₀, EuclideanSpace.basisFun_apply]
      · intro j; simp [b₀, EuclideanSpace.basisFun_apply]
    have hconst : (fun s : ℝ ↦ χ (x₀ + s • b₀)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ b2 y := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : -r₁ < 0) hr₁) fun s hs ↦ ?_
      have hsym : (eSplit (E := E)).symm (x₀ + s • b₀) = WithLp.toLp 2 (s, y) := by
        rw [map_add, map_smul, eSplit.symm_apply_apply, hb0]
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp
      have h1 : b1 s = 1 := b1.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact (abs_lt.2 hs).le)
      change b1 ((eSplit.symm (x₀ + s • b₀)).fst) *
        b2 ((eSplit.symm (x₀ + s • b₀)).snd) = b2 y
      rw [hsym]; change b1 s * b2 y = b2 y; rw [h1, one_mul]
    have hderiv0 : HasFDerivAt (fun s : ℝ ↦ χ (x₀ + s • b₀)) (0 : ℝ →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (b2 y) (0 : ℝ)).congr_of_eventuallyEq hconst
    have hline : HasFDerivAt (fun s : ℝ ↦ x₀ + s • b₀)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight b₀) 0 := by
      simpa using ((hasFDerivAt_id (0 : ℝ)).smul_const b₀).const_add x₀
    have hcomp : HasFDerivAt (fun s : ℝ ↦ χ (x₀ + s • b₀))
        ((fderiv ℝ χ x₀).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight b₀)) 0 := by
      have h : HasFDerivAt χ (fderiv ℝ χ x₀) (x₀ + (0 : ℝ) • b₀) := by
        simpa only [zero_smul, add_zero] using (hχ_cd.differentiable (by simp) x₀).hasFDerivAt
      exact h.comp (0 : ℝ) hline
    have hEq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hcomp.unique hderiv0)
    simpa using hEq

/-- Helper extracting `W1p.compL` from a `Wkp.IsChangeOfVariables 3` certificate. -/
def w1pCompLOfCov {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {U V : Opens X} {Φ : X → X} {L c : ℝ} (hcov : Wkp.IsChangeOfVariables 3 U V Φ L c) :
    W1p μ V 2 →L[ℝ] W1p μ U 2 :=
  W1p.compL Φ (L := L) ENNReal.ofNat_ne_top hcov.differentiableOn hcov.injOn hcov.mapsTo
    (fun x hx ↦ by
      simpa [norm_iteratedFDeriv_one] using hcov.norm_iteratedFDeriv_le 1 le_rfl (by omega) x hx)
    hcov.pos hcov.le_abs_det

@[simp]
theorem value_w1pCompLOfCov_ae {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {U V : Opens X} {Φ : X → X} {L c : ℝ} (hcov : Wkp.IsChangeOfVariables 3 U V Φ L c)
    (u : W1p μ V 2) :
    (W1p.value (w1pCompLOfCov (μ := μ) hcov u) : X → ℝ) =ᵐ[μ.restrict U]
      fun x ↦ W1p.value u (Φ x) :=
  W1p.value_compL_ae Φ (L := L) ENNReal.ofNat_ne_top hcov.differentiableOn hcov.injOn hcov.mapsTo
    (fun x hx ↦ by
      simpa [norm_iteratedFDeriv_one] using hcov.norm_iteratedFDeriv_le 1 le_rfl (by omega) x hx)
    hcov.pos hcov.le_abs_det u

theorem gradient_w1pCompLOfCov_ae {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {U V : Opens X} {Φ : X → X} {L c : ℝ} (hcov : Wkp.IsChangeOfVariables 3 U V Φ L c)
    (u : W1p μ V 2) :
    (W1p.gradient (w1pCompLOfCov (μ := μ) hcov u) : X → X) =ᵐ[μ.restrict U]
      fun x ↦ (fderiv ℝ Φ x).adjoint (W1p.gradient u (Φ x)) :=
  W1p.gradient_compL_ae Φ (L := L) ENNReal.ofNat_ne_top hcov.differentiableOn hcov.injOn
    hcov.mapsTo
    (fun x hx ↦ by
      simpa [norm_iteratedFDeriv_one] using hcov.norm_iteratedFDeriv_le 1 le_rfl (by omega) x hx)
    hcov.pos hcov.le_abs_det u

/-- Pull back an a.e. property on `C.domNbhd ⊓ Ω₀` along the forward collar map `C.Φ`. -/
theorem ae_comp_collar_fwd
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {p : WithLp 2 (ℝ × E) → Prop}
    (hp : ∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _), p x) :
    ∀ᵐ z ∂volume.restrict
      (((⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩ ⊓
        normalHalfSpace (E := E) 0 : Opens _) : Set _)),
      p (C.Φ z) :=
  ae_comp_of_map_absolutelyContinuous
    (C.hΦ_cov.differentiableOn.continuousOn.aemeasurable
      (⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩ ⊓
        normalHalfSpace 0).isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume
        (⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩ ⊓
          normalHalfSpace 0).isOpen
        C.hΦ_cov.differentiableOn C.hΦ_cov.injOn C.hΦ_cov.mapsTo
        C.hΦ_cov.pos C.hΦ_cov.le_abs_det))
    hp

/-- Pull back an a.e. property on the upper collar cylinder along `C.invMap`. -/
theorem ae_comp_collar_inv
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {p : WithLp 2 (ℝ × E) → Prop}
    (hp : ∀ᵐ z ∂volume.restrict
      (((⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩ ⊓
        normalHalfSpace (E := E) 0 : Opens _) : Set _)),
      p z) :
    ∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _), p (C.invMap x) :=
  ae_comp_of_map_absolutelyContinuous
    (C.hΦ_inv_cov.differentiableOn.continuousOn.aemeasurable
      (C.domNbhd ⊓ Ω₀).isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume (C.domNbhd ⊓ Ω₀).isOpen
        C.hΦ_inv_cov.differentiableOn C.hΦ_inv_cov.injOn C.hΦ_inv_cov.mapsTo
        C.hΦ_inv_cov.pos C.hΦ_inv_cov.le_abs_det))
    hp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Smoothness of `C.Φ` on the outer collar cylinder `normalCylinder (2 * C.δ) (2 * C.δ)`. -/
theorem contDiffOn_collar_cyl
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) :
    ContDiffOn ℝ ∞ C.Φ (normalCylinder (2 * C.δ) (2 * C.δ)) := by
  have hmaps : MapsTo (fun z : WithLp 2 (ℝ × E) ↦ z.snd) (normalCylinder (2 * C.δ) (2 * C.δ))
      (Metric.ball (0 : E) C.b) := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz
    rw [Metric.mem_ball, dist_zero_right]; linarith [C.h2δ_lt_b]
  have hφ_snd : ContDiffOn ℝ ∞ (fun z : WithLp 2 (ℝ × E) ↦ C.φ z.snd)
      (normalCylinder (2 * C.δ) (2 * C.δ)) :=
    C.hφ_cd.comp (WithLp.sndL 2 ℝ ℝ E).contDiff.contDiffOn hmaps
  have hg_cd : ContDiffOn ℝ ∞ (gradient C.φ) (Metric.ball (0 : E) C.b) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (C.hφ_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp))
  have hg_snd : ContDiffOn ℝ ∞ (fun z : WithLp 2 (ℝ × E) ↦ gradient C.φ z.snd)
      (normalCylinder (2 * C.δ) (2 * C.δ)) :=
    hg_cd.comp (WithLp.sndL 2 ℝ ℝ E).contDiff.contDiffOn hmaps
  have hcol : ContDiffOn ℝ ∞ (collarMap C.φ) (normalCylinder (2 * C.δ) (2 * C.δ)) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((hφ_snd.add (WithLp.fstL 2 ℝ ℝ E).contDiff.contDiffOn).prodMk
        ((WithLp.sndL 2 ℝ ℝ E).contDiff.contDiffOn.sub
          ((WithLp.fstL 2 ℝ ℝ E).contDiff.contDiffOn.smul hg_snd)))
  have he_cd : ContDiff ℝ ∞ (C.e.symm : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) := by
    have hfun : (C.e.symm : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
        fun x ↦ C.e.symm.linearIsometryEquiv x + C.e.symm 0 := funext fun x ↦ by
      have hm := C.e.symm.map_vadd (0 : WithLp 2 (ℝ × E)) x
      simpa [vadd_eq_add] using hm
    rw [hfun]
    exact C.e.symm.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const
  exact he_cd.comp_contDiffOn hcol

/-- Pull back `w ∈ W^{1,2}(Ω₀)` along a collar chart `C` to `U_cyl_D ⊓ halfSpaceD`, then cut
off by a smooth bump `η` compactly supported in `eSplit '' normalCylinder C.δ C.δ` and
zero-extend to a global `W^{1,2}(halfSpaceD)` function. -/
theorem exists_collarCutPullL
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {r₂ : ℝ} (hr₂ : r₂ < C.δ)
    {η : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_tsupp : tsupport η ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂}) :
    ∃ T : W1p volume Ω₀ 2 →L[ℝ] W1p volume (halfSpaceD (E := E)) 2,
      ∀ u : W1p volume Ω₀ 2,
        (∀ᵐ x ∂volume.restrict
            (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
              (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
              halfSpaceD (E := E) : Opens _) : Set _)),
          W1p.value (T u) x = η x * W1p.value u (C.Φ (eSplit.symm x))) ∧
        (∀ᵐ x ∂volume.restrict ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)),
          W1p.value (T u) x = 0) := by
  let U_cyl : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩
  let U_cyl_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
    ⟨(eSplit (E := E)).symm ⁻¹' (U_cyl : Set _),
      U_cyl.isOpen.preimage (eSplit (E := E)).symm.continuous⟩
  have hpre : ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) =
      (eSplit (E := E)).symm.toAffineIsometryEquiv ⁻¹'
        ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) := by
    ext x
    change eSplit.symm x ∈ (U_cyl : Set _) ∧ x ∈ (halfSpaceD (E := E) : Set _) ↔ _
    rw [coe_halfSpaceD_eq_preimage_normalHalfSpace]; rfl
  refine ((hη_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hη_cpt).elim
    fun Mη ⟨hMη0, hη_bd, hη_grad⟩ ↦ ?_
  let multη : W1p volume (U_cyl_D ⊓ halfSpaceD (E := E)) 2 →L[ℝ]
      W1p volume (U_cyl_D ⊓ halfSpaceD (E := E)) 2 :=
    W1p.contDiffSMulL η hη_cd hMη0 (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_grad x)
  let isoL : W1p volume (U_cyl ⊓ normalHalfSpace 0) 2 →L[ℝ]
      W1p volume (U_cyl_D ⊓ halfSpaceD (E := E)) 2 :=
    W1p.compAffineIsometryEquivL (eSplit (E := E)).symm.toAffineIsometryEquiv hpre
  let compL : W1p volume (C.domNbhd ⊓ Ω₀) 2 →L[ℝ]
      W1p volume (U_cyl ⊓ normalHalfSpace 0) 2 := w1pCompLOfCov C.hΦ_cov
  let resΩ : W1p volume Ω₀ 2 →L[ℝ] W1p volume (C.domNbhd ⊓ Ω₀) 2 :=
    W1p.restrictL (inf_le_right : C.domNbhd ⊓ Ω₀ ≤ Ω₀)
  let baseL : W1p volume Ω₀ 2 →L[ℝ] W1p volume (U_cyl_D ⊓ halfSpaceD (E := E)) 2 :=
    isoL.comp (compL.comp resΩ)
  let P_loc : W1p volume Ω₀ 2 →L[ℝ] W1p volume (U_cyl_D ⊓ halfSpaceD (E := E)) 2 :=
    multη.comp baseL
  have hP_val : ∀ u : W1p volume Ω₀ 2,
      (W1p.value (P_loc u) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)]
        fun x ↦ η x * W1p.value (baseL u) x := fun u ↦ by
    have hPx : P_loc u =
        W1p.contDiffSMul η hη_cd hMη0 (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_grad x)
          (baseL u) :=
      (ContinuousLinearMap.comp_apply multη baseL u).trans
        (W1p.contDiffSMulL_apply hη_cd hMη0 (fun x _ ↦ hη_bd x) (fun x _ ↦ hη_grad x)
          (baseL u))
    filter_upwards [W1p.value_contDiffSMul_ae hη_cd hMη0 (fun x _ ↦ hη_bd x)
      (fun x _ ↦ hη_grad x) (baseL u)] with x hx
    have hEq : (W1p.value (P_loc u) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ) x =
        (W1p.value (W1p.contDiffSMul η hη_cd hMη0 (fun x _ ↦ hη_bd x)
          (fun x _ ↦ hη_grad x) (baseL u)) :
          EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ) x :=
      congrArg (fun w ↦ (W1p.value w :
        EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ) x) hPx
    exact hEq.trans (by simpa only [smul_eq_mul] using hx)
  have hK_sub : tsupport η ⊆ (U_cyl_D : Set _) := fun x hx ↦ by
    have ⟨h1, h2⟩ := hη_tsupp hx; have hδ := C.hδ
    exact mem_normalCylinder.2 ⟨by linarith [(abs_le.1 h1).1],
      by linarith [(abs_le.1 h1).2], by linarith⟩
  have hP0 : ∀ u : W1p volume Ω₀ 2,
      (W1p.value (P_loc u) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict (((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) ∩
          (tsupport η)ᶜ)] 0 := fun u ↦ by
    filter_upwards [(hP_val u).filter_mono
        (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)),
      ae_restrict_mem (((U_cyl_D ⊓ halfSpaceD (E := E)).isOpen.inter
        (isClosed_tsupport η).isOpen_compl).measurableSet)] with x hx ⟨_, hx_not⟩
    rw [hx, image_eq_zero_of_notMem_tsupport hx_not, zero_mul]; rfl
  refine (exists_linear_zeroExt_of_compact_support
    (W := W1p volume Ω₀ 2) (X := EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))
    (μ := volume) (V := U_cyl_D) (Ω := halfSpaceD (E := E)) hη_cpt hK_sub
    (fun u ↦ P_loc u) P_loc.map_add P_loc.map_smul P_loc.le_opNorm hP0).elim fun T hT ↦ ?_
  refine ⟨T, fun u ↦ ⟨?_, (hT u).2.1⟩⟩
  let S_cyl : Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
    (U_cyl_D ⊓ halfSpaceD (E := E) : Opens _)
  change ∀ᵐ x ∂volume.restrict S_cyl,
    W1p.value (T u) x = η x * W1p.value u (C.Φ (eSplit.symm x))
  have hmp_D : MeasurePreserving (eSplit (E := E)).symm
      (volume.restrict ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _))
      (volume.restrict ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _)) := by
    have hpre' : ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) =
        (eSplit (E := E)).symm ⁻¹' ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) := hpre
    simpa only [← hpre'] using
      (eSplit (E := E)).symm.measurePreserving.restrict_preimage
        (U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet
  have hcomp_val : (W1p.value (compL (resΩ u)) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _)]
      fun z ↦ W1p.value u (C.Φ z) :=
    (value_w1pCompLOfCov_ae C.hΦ_cov (resΩ u)).trans
      (ae_comp_collar_fwd C
        (W1p.value_restrictL_ae (inf_le_right : C.domNbhd ⊓ Ω₀ ≤ Ω₀) u))
  have hiso : (W1p.value (baseL u) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)]
      fun x ↦ W1p.value (compL (resΩ u)) (eSplit.symm x) := by
    have hbu : baseL u = isoL (compL (resΩ u)) :=
      (ContinuousLinearMap.comp_apply isoL (compL.comp resΩ) u).trans
        (congrArg isoL (ContinuousLinearMap.comp_apply compL resΩ u))
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae
      (eSplit (E := E)).symm.toAffineIsometryEquiv hpre (compL (resΩ u))] with x hx
    have hEq := congrArg (fun w ↦ (W1p.value w :
      EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ) x) hbu
    exact hEq.trans (by simpa only [LinearIsometryEquiv.coe_toAffineIsometryEquiv] using hx)
  have hTu := (hT u).1
  filter_upwards [W1p.value_restrictL_ae
      (inf_le_right : U_cyl_D ⊓ halfSpaceD (E := E) ≤ _) (T u),
    hP_val u, hiso, hmp_D.quasiMeasurePreserving.ae_eq_comp hcomp_val] with x h1 h2 h3 h4
  have hEq := congrArg (fun w ↦ (W1p.value w :
    EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ) x) hTu
  exact h1.symm.trans (hEq.trans (h2.trans (congrArg (η x * ·) (h3.trans h4))))

/-- Push forward a localized test function `χ • v` from `halfSpaceD` to `Ω₀` via `C.invMap`,
extending by zero outside the compact support `K_Ω := C.Φ '' (eSplit.symm '' tsupport χ)`. -/
theorem exists_collarPushExtL
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {r₂ : ℝ} (hr₂ : r₂ < C.δ)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    {Mχ : ℝ} (hMχ0 : 0 ≤ Mχ)
    (hχ_bd : ∀ y, |χ y| ≤ Mχ) (hχ_grad : ∀ y, ‖∇ χ y‖ ≤ Mχ)
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂}) :
    ∃ E_Ω : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume Ω₀ 2,
      let K_Ω : Set (WithLp 2 (ℝ × E)) := C.Φ '' ((eSplit (E := E)).symm '' tsupport χ)
      IsCompact K_Ω ∧ K_Ω ⊆ (C.domNbhd : Set _) ∧
      (∀ v : W1p volume (halfSpaceD (E := E)) 2,
        (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
          W1p.value (E_Ω v) x =
            χ (eSplit (C.invMap x)) * W1p.value v (eSplit (C.invMap x))) ∧
        (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
          W1p.gradient (E_Ω v) x =
            (fderiv ℝ C.invMap x).adjoint (eSplit.symm (W1p.gradient
              (W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v)
              (eSplit (C.invMap x))))) ∧
        (∀ᵐ x ∂volume.restrict (K_Ωᶜ ∩ (Ω₀ : Set _)), W1p.value (E_Ω v) x = 0) ∧
        (∀ᵐ x ∂volume.restrict (K_Ωᶜ ∩ (Ω₀ : Set _)),
          W1p.gradient (E_Ω v) x = 0)) := by
  let U_cyl : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩
  let multL : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume (halfSpaceD (E := E)) 2 :=
    W1p.contDiffSMulL χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y)
  let pullL : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := E) 0) 2 :=
    W1p.compAffineIsometryEquivL (eSplit (E := E)).toAffineIsometryEquiv
      coe_normalHalfSpace_eq_preimage_halfSpaceD
  let resCyl : W1p volume (normalHalfSpace (E := E) 0) 2 →L[ℝ]
      W1p volume (U_cyl ⊓ normalHalfSpace 0) 2 :=
    W1p.restrictL (inf_le_right : U_cyl ⊓ normalHalfSpace 0 ≤ normalHalfSpace 0)
  let invCompL : W1p volume (U_cyl ⊓ normalHalfSpace 0) 2 →L[ℝ]
      W1p volume (C.domNbhd ⊓ Ω₀) 2 := w1pCompLOfCov C.hΦ_inv_cov
  let pushLoc : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume (C.domNbhd ⊓ Ω₀) 2 :=
    invCompL.comp (resCyl.comp (pullL.comp multL))
  let K_X : Set (WithLp 2 (ℝ × E)) := (eSplit (E := E)).symm '' tsupport χ
  have hK_X_sub : K_X ⊆ (U_cyl : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have ⟨h1, h2⟩ := hχ_tsupp hx; have hδ := C.hδ
    exact mem_normalCylinder.2 ⟨by linarith [(abs_le.1 h1).1],
      by linarith [(abs_le.1 h1).2], by linarith⟩
  let K_Ω : Set (WithLp 2 (ℝ × E)) := C.Φ '' K_X
  have hK_Ω_cpt : IsCompact K_Ω :=
    (hχ_cpt.image (eSplit (E := E)).symm.continuous).image_of_continuousOn
      ((contDiffOn_collar_cyl C).continuousOn.mono hK_X_sub)
  have hK_Ω_sub : K_Ω ⊆ (C.domNbhd : Set _) := by
    rintro _ ⟨z, hz, rfl⟩; exact C.hmaps_cyl (hK_X_sub hz)
  have hpush_apply : ∀ v, pushLoc v = invCompL (resCyl (pullL (multL v))) := fun v ↦
    (ContinuousLinearMap.comp_apply invCompL _ v).trans
      (congrArg invCompL ((ContinuousLinearMap.comp_apply resCyl _ v).trans
        (congrArg resCyl (ContinuousLinearMap.comp_apply pullL multL v))))
  have hpush_val : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (W1p.value (pushLoc v) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _)]
        fun x ↦ χ (eSplit (C.invMap x)) * W1p.value v (eSplit (C.invMap x)) := fun v ↦ by
    have hmv : multL v =
        W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v :=
      W1p.contDiffSMulL_apply hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v
    have h1 : (W1p.value (pullL (multL v)) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set _)]
        fun z ↦ χ (eSplit z) * W1p.value v (eSplit z) := by
      have hpa := W1p.value_compAffineIsometryEquivL_ae (eSplit (E := E)).toAffineIsometryEquiv
        coe_normalHalfSpace_eq_preimage_halfSpaceD (multL v)
      have hsm := (measurePreserving_eSplit_halfSpaceD (E := E)).quasiMeasurePreserving.ae_eq_comp
        (W1p.value_contDiffSMul_ae hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v)
      filter_upwards [hpa, hsm] with z h1z h2z
      simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, Function.comp_apply,
        smul_eq_mul] at h1z h2z
      have hEq := congrArg (fun w ↦ (W1p.value w :
        EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ) (eSplit z)) hmv
      exact h1z.trans (hEq.trans h2z)
    have h2 : (W1p.value (resCyl (pullL (multL v))) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _)]
        fun z ↦ χ (eSplit z) * W1p.value v (eSplit z) :=
      (W1p.value_restrictL_ae (inf_le_right : U_cyl ⊓ normalHalfSpace 0 ≤ _) _).trans
        (h1.filter_mono (ae_mono (Measure.restrict_mono inf_le_right le_rfl)))
    filter_upwards [value_w1pCompLOfCov_ae C.hΦ_inv_cov (resCyl (pullL (multL v))),
      ae_comp_collar_inv C h2] with x h1x h2x
    have hEq := congrArg (fun w ↦ (W1p.value w : WithLp 2 (ℝ × E) → ℝ) x) (hpush_apply v)
    exact hEq.trans (h1x.trans h2x)
  have hpush_grad : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (W1p.gradient (pushLoc v) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
        =ᵐ[volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _)]
        fun x ↦ (fderiv ℝ C.invMap x).adjoint
          (eSplit.symm (W1p.gradient
            (W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v)
            (eSplit (C.invMap x)))) := fun v ↦ by
    have hmv : multL v =
        W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v :=
      W1p.contDiffSMulL_apply hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v
    have h1 : (W1p.gradient (pullL (multL v)) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set _)]
        fun z ↦ eSplit.symm (W1p.gradient
          (W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v)
          (eSplit z)) := by
      have hpa := W1p.gradient_compAffineIsometryEquivL_ae (eSplit (E := E)).toAffineIsometryEquiv
        coe_normalHalfSpace_eq_preimage_halfSpaceD (multL v)
      filter_upwards [hpa] with z hz
      simp only [LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv] at hz
      have hEq := congrArg (fun w ↦ eSplit.symm ((W1p.gradient w :
        EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → _) (eSplit z))) hmv
      exact hz.trans hEq
    have h2 : (W1p.gradient (resCyl (pullL (multL v))) :
          WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
        =ᵐ[volume.restrict ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _)]
        fun z ↦ eSplit.symm (W1p.gradient
          (W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v)
          (eSplit z)) :=
      (W1p.gradient_restrictL_ae (inf_le_right : U_cyl ⊓ normalHalfSpace 0 ≤ _) _).trans
        (h1.filter_mono (ae_mono (Measure.restrict_mono inf_le_right le_rfl)))
    filter_upwards [gradient_w1pCompLOfCov_ae C.hΦ_inv_cov (resCyl (pullL (multL v))),
      ae_comp_collar_inv C h2] with x hx h2x
    have hEq := congrArg (fun w ↦ (W1p.gradient w :
      WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) x) (hpush_apply v)
    exact hEq.trans (hx.trans (congrArg (fderiv ℝ C.invMap x).adjoint h2x))
  have hpush0 : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (W1p.value (pushLoc v) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (((C.domNbhd ⊓ Ω₀ : Opens _) : Set _) ∩ K_Ωᶜ)] 0 := by
    intro v
    filter_upwards [(hpush_val v).filter_mono
        (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)),
      ae_restrict_mem (((C.domNbhd ⊓ Ω₀).isOpen.inter
        hK_Ω_cpt.isClosed.isOpen_compl).measurableSet)]
      with x hx ⟨⟨hxV, _⟩, hxK⟩
    have hnot : eSplit (C.invMap x) ∉ tsupport χ := fun hm ↦
      hxK ⟨C.invMap x,
        ⟨eSplit (C.invMap x), hm, eSplit.symm_apply_apply _⟩, C.hrightInv hxV⟩
    rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_mul]; rfl
  refine (exists_linear_zeroExt_of_compact_support
    (W := W1p volume (halfSpaceD (E := E)) 2) (X := WithLp 2 (ℝ × E))
    (μ := volume) (V := C.domNbhd) (Ω := Ω₀) hK_Ω_cpt hK_Ω_sub
    (fun v ↦ pushLoc v) pushLoc.map_add pushLoc.map_smul pushLoc.le_opNorm hpush0).elim
    fun E_Ω hE ↦ ?_
  refine ⟨E_Ω, hK_Ω_cpt, hK_Ω_sub, fun v ↦ ⟨?_, ?_, (hE v).2.1, (hE v).2.2⟩⟩
  · have hEv := (hE v).1
    filter_upwards [W1p.value_restrictL_ae (inf_le_right : C.domNbhd ⊓ Ω₀ ≤ Ω₀) (E_Ω v),
      hpush_val v] with x h1 h2
    have hEq := congrArg (fun w ↦ (W1p.value w : WithLp 2 (ℝ × E) → ℝ) x) hEv
    exact h1.symm.trans (hEq.trans h2)
  · have hEv := (hE v).1
    filter_upwards [W1p.gradient_restrictL_ae
        (inf_le_right : C.domNbhd ⊓ Ω₀ ≤ Ω₀) (E_Ω v),
      hpush_grad v] with x h1 h2
    have hEq := congrArg (fun w ↦ (W1p.gradient w :
      WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) x) hEv
    exact h1.symm.trans (hEq.trans h2)

end CollarTransferHelpers

end TauCeti
