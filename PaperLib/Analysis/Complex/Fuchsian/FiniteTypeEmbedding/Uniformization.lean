/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.Automorphism
public import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.HomotopyEquiv
public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Covolume
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.Geometry.Manifold.Topology

import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Topology.Covering.Quotient
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.UniversalCover
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.ActingGroup
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import TauCeti.Analysis.Complex.Fuchsian.Stabilizer
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Topology.SeparatedMap

/-!
# Hyperbolic Uniformization of Glued Finite-Type Fuchsian Surfaces

This module supplies the foundational lemmas and Poincaré–Koebe uniformization step for
`PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding`:

1. **Free action and infinite order**:
   `Fuchsian.isCancelSMul_of_torsionFree` shows that a discrete torsion-free subgroup
   `Γ ≤ PSL(2, ℝ)` acts freely on `ℍ`, and `Fuchsian.infinite_of_torsionFree_nonabelian` proves
   that adding non-abelianness forces `Γ` to be infinite.
2. **Hyperbolic uniformization of `GluedSurface Γ D`**:
   `Fuchsian.exists_biholomorph_universalCover_upperHalfPlane` applies
   `Complex.poincareKoebe_uniformization` to the universal cover `TauCeti.UniversalCover x₀` of
   `GluedSurface Γ D`, ruling out `OnePoint ℂ` (compactness vs. infinite discrete fiber) and `ℂ`
   (abelian translation deck group vs. non-abelian `Γ`).
3. **Hyperbolic area bounds for fundamental domain covers**:
   `Fuchsian.isCofinite_of_exists_finite_volume_cover`,
   `Fuchsian.volume_image_halfOpen_halfStrip_lt_top`, and `Fuchsian.isCompact_funnelCollarBox`.

## Main declarations

* `Fuchsian.isCancelSMul_of_torsionFree` — discrete torsion-free Fuchsian groups act freely on `ℍ`.
* `Fuchsian.simplyConnectedSpace_upperHalfPlane` — simple connectivity of `ℍ`.
* `Fuchsian.contMDiff_universalCover_deck` — deck transformations of universal covers of Riemann
  surfaces are complex-analytic (`C^ω`).
* `Fuchsian.exists_biholomorph_universalCover_upperHalfPlane` — Poincaré–Koebe uniformization of
  `GluedSurface Γ D` by `ℍ`.
* `Fuchsian.isCofinite_of_exists_finite_volume_cover`,
  `Fuchsian.volume_image_halfOpen_halfStrip_lt_top`,
  `Fuchsian.isCompact_funnelCollarBox` — hyperbolic area tools for proving `Φ.IsCofinite`.

## Source correspondence

* Hyperbolic uniformization of the glued punctured-disc surface and finite-area cover bounds.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric MulAction Set Topology UpperHalfPlane
open scoped ContDiff ENNReal Manifold MatrixGroups NNReal Pointwise UpperHalfPlane

namespace Fuchsian

/-! ### 1. Freeness, Infinite Order, and Simple Connectivity of `ℍ` -/

/-- A discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)` acts freely on `ℍ`: every point stabilizer is
finite by proper discontinuity, so torsion-freeness forces trivial stabilizers. -/
theorem isCancelSMul_of_torsionFree (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) :
    IsCancelSMul Γ ℍ := by
  refine ⟨fun g₁ g₂ z h ↦ ?_⟩
  have hmem : g₂⁻¹ * g₁ ∈ stabilizer Γ z := by
    change (g₂⁻¹ * g₁) • z = z
    rw [mul_smul, h, inv_smul_smul]
  have hfin : Finite (stabilizer Γ z) := by
    have hcomp : IsCompact ({z} : Set ℍ) := isCompact_singleton
    have hset : {g : Γ | g • z = z}.Finite := by
      have hsub : {g : Γ | g • z = z} ⊆ {g : Γ | ((g • ({z} : Set ℍ)) ∩ {z}).Nonempty} := by
        intro g hg; exact ⟨z, ⟨z, rfl, hg⟩, rfl⟩
      exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image hcomp hcomp).subset hsub
    exact hset.to_subtype
  let s : stabilizer Γ z := ⟨g₂⁻¹ * g₁, hmem⟩
  have hord : 0 < orderOf s := orderOf_pos s
  have hpow : ((g₂⁻¹ * g₁ : Γ) : PSL(2, ℝ)) ^ orderOf s = 1 := by
    have h1 : s ^ orderOf s = 1 := pow_orderOf_eq_one s
    have h2 : (g₂⁻¹ * g₁ : Γ) ^ orderOf s = 1 := by simp [s]
    simpa using congrArg Subtype.val h2
  have h1 : ((g₂⁻¹ * g₁ : Γ) : PSL(2, ℝ)) = 1 :=
    htf _ (g₂⁻¹ * g₁).2 _ hord hpow
  have h1' : g₂⁻¹ * g₁ = 1 := Subtype.ext h1
  exact (inv_mul_eq_one.mp h1').symm

/-- A torsion-free non-abelian subgroup of `PSL(2, ℝ)` is infinite. -/
theorem infinite_of_torsionFree_nonabelian (Γ : Subgroup PSL(2, ℝ))
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hnonab : ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, g₁ * g₂ ≠ g₂ * g₁) :
    Infinite Γ := by
  obtain ⟨g₁, hg₁, g₂, hg₂, hcomm⟩ := hnonab
  have hg₁_ne : g₁ ≠ 1 := fun h ↦ hcomm (by simp [h])
  refine Infinite.of_injective (fun n : ℕ ↦ (⟨g₁, hg₁⟩ : Γ) ^ n) fun m n hmn ↦ ?_
  wlog hle : m ≤ n generalizing m n
  · exact (this (m := n) (n := m) hmn.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hpos : 0 < n - m := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
  have hpow : g₁ ^ (n - m) = 1 := by
    have h1 : (⟨g₁, hg₁⟩ : Γ) ^ n = (⟨g₁, hg₁⟩ : Γ) ^ m := hmn.symm
    have hsub : (⟨g₁, hg₁⟩ : Γ) ^ (n - m) = 1 := by
      have hm : m + (n - m) = n := Nat.add_sub_cancel' hle
      have hmul : (⟨g₁, hg₁⟩ : Γ) ^ m * (⟨g₁, hg₁⟩ : Γ) ^ (n - m) = (⟨g₁, hg₁⟩ : Γ) ^ m * 1 := by
        rw [← pow_add, hm, h1, mul_one]
      exact mul_left_cancel hmul
    simpa using congrArg Subtype.val hsub
  exact hg₁_ne (htf g₁ hg₁ (n - m) hpos hpow)

/-- The upper half-plane `ℍ` is simply connected (homeomorphic to the convex open unit disc). -/
theorem simplyConnectedSpace_upperHalfPlane : SimplyConnectedSpace ℍ := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let e := Complex.cayleyBiholomorphBallUpperHalfPlane.symm.toHomeomorph
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-! ### 2. Hyperbolic Uniformization of `GluedSurface Γ D` -/

/-- Basepoint `gluedIncl D [i]` on `GluedSurface Γ D`. -/
def gluedBasepoint {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ) : GluedSurface Γ D :=
  gluedIncl D (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I)

/-- Definitional unfolding of `gluedBasepoint`. -/
theorem gluedBasepoint_def {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ) :
    gluedBasepoint D = gluedIncl D (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I) := rfl

/-- Deck transformations of `TauCeti.UniversalCover.proj` are complex-analytic (`C^ω`). -/
theorem contMDiff_universalCover_deck
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [LocallyPathConnectedSpace S] [TauCeti.SemilocallySimplyConnectedSpace S]
    (x₀ : S) (φ : deck (TauCeti.UniversalCover.proj (x₀ := x₀))) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ.1 := by
  rw [TauCeti.UniversalCover.contMDiff_iff]
  refine ⟨φ.1.continuous, ?_⟩
  have hcomp : TauCeti.UniversalCover.proj (x₀ := x₀) ∘ φ.1 =
      TauCeti.UniversalCover.proj (x₀ := x₀) := deck.mem_iff.mp φ.2
  rw [hcomp]
  exact TauCeti.UniversalCover.contMDiff_proj x₀

/-- Ruling out `OnePoint ℂ` and `ℂ`: the universal cover of `GluedSurface Γ D` is biholomorphic
to `ℍ` whenever `Γ` is discrete, torsion-free, and non-abelian. -/
theorem exists_biholomorph_universalCover_upperHalfPlane
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] (D : FunnelCuspDecomposition Γ)
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hnonab : ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, g₁ * g₂ ≠ g₂ * g₁) :
    let : LocallyPathConnectedSpace (GluedSurface Γ D) :=
      ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) (GluedSurface Γ D)
    let : TauCeti.SemilocallySimplyConnectedSpace (GluedSurface Γ D) :=
      ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) (GluedSurface Γ D)
    Nonempty (TauCeti.UniversalCover (gluedBasepoint D) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) := by
  have : IsCancelSMul Γ ℍ := isCancelSMul_of_torsionFree Γ htf
  have : SimplyConnectedSpace ℍ := simplyConnectedSpace_upperHalfPlane
  have : LocallyPathConnectedSpace (GluedSurface Γ D) :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) (GluedSurface Γ D)
  have : TauCeti.SemilocallySimplyConnectedSpace (GluedSurface Γ D) :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) (GluedSurface Γ D)
  let p₀ : orbitRel.Quotient Γ ℍ := Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I
  let x₀ : GluedSurface Γ D := gluedBasepoint D
  let U := TauCeti.UniversalCover x₀
  have : T2Space U := (TauCeti.UniversalCover.isCoveringMap x₀).t2Space
  have : SecondCountableTopology U :=
    (TauCeti.UniversalCover.isCoveringMap x₀).secondCountableTopology
  have hsc : TopologicalSpace.IsSimplyConnectedSpace U :=
    TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace U
  have hqcov : IsQuotientCoveringMap (Quotient.mk (orbitRel Γ ℍ)) Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hΓ_pi1 : Γ ≃* (FundamentalGroup (orbitRel.Quotient Γ ℍ) p₀)ᵐᵒᵖ :=
    hqcov.deckMulEquiv.trans
      (hqcov.isRegular.deckFundamentalGroupEquiv hqcov.isCoveringMap ⟨UpperHalfPlane.I, rfl⟩)
  have hpi1_eq : FundamentalGroup (orbitRel.Quotient Γ ℍ) p₀ ≃*
      FundamentalGroup (GluedSurface Γ D) x₀ :=
    (gluedHomotopyEquiv D).fundamentalGroupMulEquiv p₀
  have hdeck_pi1 : deck (TauCeti.UniversalCover.proj (x₀ := x₀)) ≃*
      (FundamentalGroup (GluedSurface Γ D) x₀)ᵐᵒᵖ :=
    TauCeti.UniversalCover.deckFundamentalGroupEquiv x₀
  have hΓ_deck : Γ ≃* deck (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
    (hΓ_pi1.trans (MulEquiv.op hpi1_eq)).trans hdeck_pi1.symm
  rcases Complex.poincareKoebe_uniformization U hsc with hS2 | hC | hH
  · -- Case 1: `U ≃ₘ^ω OnePoint ℂ` contradicts non-compactness (infinite closed discrete fiber).
    exfalso
    obtain ⟨eS2⟩ := hS2
    have : CompactSpace U := eS2.symm.toHomeomorph.compactSpace
    have hinf_Γ : Infinite Γ := infinite_of_torsionFree_nonabelian Γ htf hnonab
    have hinf_deck : Infinite (deck (TauCeti.UniversalCover.proj (x₀ := x₀))) :=
      (Equiv.infinite_iff hΓ_deck.toEquiv).mp hinf_Γ
    let e₀ : U := TauCeti.UniversalCover.basepointLift x₀
    have hinj : Function.Injective
        (fun φ : deck (TauCeti.UniversalCover.proj (x₀ := x₀)) ↦ φ.1 e₀) := fun φ₁ φ₂ h ↦
      TauCeti.Deck.eq_of_apply_eq (TauCeti.UniversalCover.isCoveringMap x₀) φ₁ φ₂ h
    have hfib_inf : (TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' {x₀}).Infinite := by
      refine Set.infinite_of_injective_forall_mem hinj fun φ ↦ ?_
      change TauCeti.UniversalCover.proj (φ • e₀) = x₀
      exact (deck.proj_smul φ e₀).trans (TauCeti.UniversalCover.proj_basepointLift x₀)
    have hfib_disc : IsDiscrete (TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' {x₀}) :=
      (TauCeti.UniversalCover.isCoveringMap x₀).isLocalHomeomorph.isLocallyInjective
        |>.isDiscrete_preimage_singleton x₀
    have hfib_closed : IsClosed (TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' {x₀}) :=
      isClosed_singleton.preimage (TauCeti.UniversalCover.isCoveringMap x₀).continuous
    exact hfib_inf (hfib_closed.isCompact.finite hfib_disc)
  · -- Case 2: `U ≃ₘ^ω ℂ` contradicts non-abelianness of `Γ`.
    exfalso
    obtain ⟨eC⟩ := hC
    obtain ⟨g₁, hg₁, g₂, hg₂, hcomm⟩ := hnonab
    let φ₁ : deck (TauCeti.UniversalCover.proj (x₀ := x₀)) := hΓ_deck ⟨g₁, hg₁⟩
    let φ₂ : deck (TauCeti.UniversalCover.proj (x₀ := x₀)) := hΓ_deck ⟨g₂, hg₂⟩
    have htrans : ∀ φ : deck (TauCeti.UniversalCover.proj (x₀ := x₀)),
        let ψ : ℂ ≃ₜ ℂ := eC.toHomeomorph.symm.trans (φ.1.trans eC.toHomeomorph)
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ ∧ ((∀ z, ψ z = z) ∨ (∀ z, ψ z ≠ z)) := by
      intro φ
      let ψ : ℂ ≃ₜ ℂ := eC.toHomeomorph.symm.trans (φ.1.trans eC.toHomeomorph)
      have hψ_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ := by
        have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (eC ∘ φ.1 ∘ eC.symm) :=
          eC.contMDiff.comp ((contMDiff_universalCover_deck x₀ φ).comp eC.symm.contMDiff)
        exact (h1.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
      refine ⟨hψ_md, ?_⟩
      by_cases h1 : φ = 1
      · left; intro z; simp [h1]
      · right; intro z hz
        have hfix : φ.1 (eC.symm z) = eC.symm z := by
          have : eC (φ.1 (eC.symm z)) = z := hz
          exact eC.injective (this.trans (eC.apply_symm_apply z).symm)
        have heq1 : φ = 1 :=
          TauCeti.Deck.eq_of_apply_eq (TauCeti.UniversalCover.isCoveringMap x₀) φ 1 hfix
        exact h1 heq1
    obtain ⟨hψ₁_md, hψ₁_free⟩ := htrans φ₁
    obtain ⟨hψ₂_md, hψ₂_free⟩ := htrans φ₂
    have hcomm_C := commute_of_free_biholomorph_complex hψ₁_md hψ₂_md hψ₁_free hψ₂_free
    have hcomm_deck : φ₁ * φ₂ = φ₂ * φ₁ := by
      apply Subtype.ext
      apply Homeomorph.ext
      intro u
      have h := hcomm_C (eC u)
      change eC (φ₁.1 (eC.symm (eC (φ₂.1 (eC.symm (eC u)))))) =
        eC (φ₂.1 (eC.symm (eC (φ₁.1 (eC.symm (eC u)))))) at h
      simp only [Diffeomorph.symm_apply_apply] at h
      exact eC.injective h
    have hcomm_Γ : (⟨g₁, hg₁⟩ : Γ) * ⟨g₂, hg₂⟩ = ⟨g₂, hg₂⟩ * ⟨g₁, hg₁⟩ :=
      hΓ_deck.injective (by rw [map_mul, map_mul, hcomm_deck])
    exact hcomm (congrArg Subtype.val hcomm_Γ)
  · exact hH

/-! ### 3. Hyperbolic Area Tools for Cofiniteness -/

/-- If a fundamental domain `F` of a discrete subgroup `Φ ≤ PSL(2, ℝ)` is covered by `Φ`-translates
of a set `E` with `volume E < ⊤`, then `volume F ≤ volume E < ⊤` and hence `Φ.IsCofinite`. -/
theorem isCofinite_of_exists_finite_volume_cover (Φ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Φ] {E : Set ℍ} (hE_vol : volume E < ⊤)
    (hcover : ∀ w : ℍ, ∃ h : Φ, h • w ∈ E) :
    Φ.IsCofinite := by
  let E' : Set ℍ := toMeasurable volume E
  have hE'_meas : MeasurableSet E' := measurableSet_toMeasurable volume E
  have hE'_vol : volume E' < ⊤ := by rwa [measure_toMeasurable]
  have hE_sub : E ⊆ E' := subset_toMeasurable volume E
  obtain ⟨F, hF_meas, hF_disj, hF_dom⟩ := Subgroup.exists_isFundamentalDomain Φ
  have hF_sub : F ⊆ ⋃ h : Φ, F ∩ (h⁻¹ • E') := by
    intro w hw
    obtain ⟨h, hh⟩ := hcover w
    refine Set.mem_iUnion.mpr ⟨h, hw, ?_⟩
    exact ⟨h • w, hE_sub hh, inv_smul_smul h w⟩
  have hvol_le : volume F ≤ volume E' := by
    calc volume F
        ≤ volume (⋃ h : Φ, F ∩ (h⁻¹ • E')) := measure_mono hF_sub
      _ ≤ ∑' h : Φ, volume (F ∩ (h⁻¹ • E')) := measure_iUnion_le _
      _ = ∑' h : Φ, volume ((h • F) ∩ E') := by
          refine tsum_congr fun h ↦ ?_
          have hpre : (h⁻¹ • ·) ⁻¹' (F ∩ (h⁻¹ • E')) = (h • F) ∩ E' := by
            ext z
            simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem,
              inv_inv, smul_inv_smul]
          rw [← hpre]
          exact (MeasureTheory.measure_preimage_smul volume (h⁻¹ : Φ) (F ∩ (h⁻¹ • E'))).symm
      _ = volume (⋃ h : Φ, (h • F) ∩ E') := by
          symm
          refine measure_iUnion (fun h₁ h₂ hne ↦ ?_) (fun h ↦ ?_)
          · exact (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left
          · exact (hF_meas.const_smul h).inter hE'_meas
      _ ≤ volume E' := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
  exact hF_dom.isCofinite_of_volume_ne_top (hvol_le.trans_lt hE'_vol).ne

/-- Shifted open half-strip area bound: if `f : ℍ → ℍ` is holomorphic and injective on an open
half-strip `{a < z.re ∧ z.re < a + w ∧ B < z.im}` (`w > 0`, `B > 0`), its image has finite
hyperbolic area. -/
theorem volume_image_open_halfStrip_lt_top {f : ℍ → ℍ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {a w B : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hinj : Set.InjOn f {z : ℍ | a < z.re ∧ z.re < a + w ∧ B < z.im}) :
    volume (f '' {z : ℍ | a < z.re ∧ z.re < a + w ∧ B < z.im}) < ⊤ := by
  let shift : ℍ → ℍ := fun z ↦ ⟨(z : ℂ) + a, by simpa using z.im_pos⟩
  have hshift_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) shift := fun z ↦ by
    have hcont : Continuous shift := by fun_prop
    refine (contMDiffAt_iff_target.mpr ⟨hcont.continuousAt, ?_⟩).mdifferentiableAt one_ne_zero
    exact (UpperHalfPlane.contMDiff_coe (n := 1).add contMDiff_const) z
  have hf_shift : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ∘ shift) := hf.comp hshift_md
  have hinj' : Set.InjOn (f ∘ shift) {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hs1 : shift z₁ ∈ {z : ℍ | a < z.re ∧ z.re < a + w ∧ B < z.im} := by
      refine ⟨by simp [shift]; linarith [hz₁.1], by simp [shift]; linarith [hz₁.2.1],
        by simpa [shift] using hz₁.2.2⟩
    have hs2 : shift z₂ ∈ {z : ℍ | a < z.re ∧ z.re < a + w ∧ B < z.im} := by
      refine ⟨by simp [shift]; linarith [hz₂.1], by simp [shift]; linarith [hz₂.2.1],
        by simpa [shift] using hz₂.2.2⟩
    have hseq := hinj hs1 hs2 heq
    apply UpperHalfPlane.ext
    have hc := congrArg UpperHalfPlane.coe hseq
    dsimp only [shift] at hc
    exact add_right_cancel hc
  have him : f '' {z : ℍ | a < z.re ∧ z.re < a + w ∧ B < z.im} =
      (f ∘ shift) '' {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
      refine ⟨⟨(z : ℂ) - a, by simpa using z.im_pos⟩,
        ⟨by simp; linarith, by simp; linarith, by simpa using hz3⟩, ?_⟩
      dsimp only [Function.comp_apply]
      congr 1; apply UpperHalfPlane.ext; simp [shift]
    · rintro ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
      exact ⟨shift z, ⟨by simp [shift]; linarith, by simp [shift]; linarith,
        by simpa [shift] using hz3⟩, rfl⟩
  rw [him]
  exact volume_image_halfStrip_lt_top hf_shift hw hB hinj'

/-- Half-open strip area bound: if `f : ℍ → ℍ` is holomorphic and injective on both `(0, w)` and
`(-w/2, w/2)` above height `B > 0`, then the image of `[0, w) × (B, ∞)` has finite area. -/
theorem volume_image_halfOpen_halfStrip_lt_top {f : ℍ → ℍ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {w B : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hinj₁ : Set.InjOn f {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im})
    (hinj₂ : Set.InjOn f {z : ℍ | -(w / 2) < z.re ∧ z.re < w / 2 ∧ B < z.im}) :
    volume (f '' {z : ℍ | 0 ≤ z.re ∧ z.re < w ∧ B < z.im}) < ⊤ := by
  have hsub : {z : ℍ | 0 ≤ z.re ∧ z.re < w ∧ B < z.im} ⊆
      {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} ∪
        {z : ℍ | -(w / 2) < z.re ∧ z.re < -(w / 2) + w ∧ B < z.im} := by
    intro z ⟨hz0, hzw, hzB⟩
    rcases eq_or_lt_of_le hz0 with h0 | hpos
    · right; exact ⟨by linarith, by linarith, hzB⟩
    · left; exact ⟨hpos, hzw, hzB⟩
  have h1 : volume (f '' {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im}) < ⊤ :=
    volume_image_halfStrip_lt_top hf hw hB hinj₁
  have h2 : volume (f '' {z : ℍ | -(w / 2) < z.re ∧ z.re < -(w / 2) + w ∧ B < z.im}) < ⊤ :=
    volume_image_open_halfStrip_lt_top hf hw hB (by
      convert hinj₂ using 2; ext z; ring_nf)
  calc volume (f '' {z : ℍ | 0 ≤ z.re ∧ z.re < w ∧ B < z.im})
      ≤ volume (f '' ({z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} ∪
          {z : ℍ | -(w / 2) < z.re ∧ z.re < -(w / 2) + w ∧ B < z.im})) :=
        measure_mono (Set.image_mono hsub)
    _ = volume (f '' {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} ∪
          f '' {z : ℍ | -(w / 2) < z.re ∧ z.re < -(w / 2) + w ∧ B < z.im}) := by
        rw [Set.image_union]
    _ ≤ volume (f '' {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im}) +
          volume (f '' {z : ℍ | -(w / 2) < z.re ∧ z.re < -(w / 2) + w ∧ B < z.im}) :=
        measure_union_le _ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h1, h2⟩

/-- Compactness of the outer funnel collar `{z : ℍ | 1 ≤ ‖z‖ ≤ a ∧ θ₁ ≤ arg z ≤ θ₂}` in `ℍ`
for `1 < a` and `0 < θ₁ ≤ θ₂ < π`. -/
theorem isCompact_funnelCollarBox {a θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < Real.pi) :
    IsCompact {z : ℍ | 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ a ∧ θ₁ ≤ (z : ℂ).arg ∧ (z : ℂ).arg ≤ θ₂} := by
  let c : ℝ := min (Real.sin θ₁) (Real.sin θ₂)
  have hc_pos : 0 < c :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi hθ₁ (hθ₁₂.trans_lt hθ₂))
      (Real.sin_pos_of_pos_of_lt_pi (hθ₁.trans_le hθ₁₂) hθ₂)
  let S : Set ℂ := Metric.closedBall (0 : ℂ) a ∩ {w : ℂ | c ≤ w.im}
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) a).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  have hS_im : S ⊆ {w : ℂ | 0 < w.im} := fun w hw ↦ hc_pos.trans_le hw.2
  have hpre_comp : IsCompact (UpperHalfPlane.coe ⁻¹' S : Set ℍ) := by
    have him : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' S) = S :=
      Set.image_preimage_eq_iff.mpr fun w hw ↦ ⟨⟨w, hS_im hw⟩, rfl⟩
    rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.isCompact_iff, him]
    exact hS_comp
  have hclosed : IsClosed
      {z : ℍ | 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ a ∧ θ₁ ≤ (z : ℂ).arg ∧ (z : ℂ).arg ≤ θ₂} :=
    (isClosed_le continuous_const (continuous_norm.comp UpperHalfPlane.continuous_coe)).inter
      ((isClosed_le (continuous_norm.comp UpperHalfPlane.continuous_coe) continuous_const).inter
        ((isClosed_le continuous_const FunnelCuspDecomposition.continuous_arg_upperHalfPlane).inter
          (isClosed_le FunnelCuspDecomposition.continuous_arg_upperHalfPlane continuous_const)))
  have hsub : {z : ℍ | 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ a ∧ θ₁ ≤ (z : ℂ).arg ∧ (z : ℂ).arg ≤ θ₂} ⊆
      UpperHalfPlane.coe ⁻¹' S := by
    intro z ⟨h1, ha', harg1, harg2⟩
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using ha', ?_⟩
    have hsin_ge : c ≤ Real.sin (z : ℂ).arg := by
      rcases le_total (z : ℂ).arg (Real.pi / 2) with hleft | hright
      · have : Real.sin θ₁ ≤ Real.sin (z : ℂ).arg :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hleft harg1
        exact (min_le_left _ _).trans this
      · have : Real.sin θ₂ ≤ Real.sin (z : ℂ).arg := by
          rw [← Real.sin_pi_sub (z : ℂ).arg, ← Real.sin_pi_sub θ₂]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        exact (min_le_right _ _).trans this
    have him_eq : (z : ℂ).im = ‖(z : ℂ)‖ * Real.sin (z : ℂ).arg :=
      (Complex.norm_mul_sin_arg (z : ℂ)).symm
    have hmul : c * 1 ≤ Real.sin (z : ℂ).arg * ‖(z : ℂ)‖ :=
      mul_le_mul hsin_ge h1 zero_le_one (hc_pos.le.trans hsin_ge)
    change c ≤ (z : ℂ).im
    nlinarith
  exact hpre_comp.of_isClosed_subset hclosed hsub

end Fuchsian
