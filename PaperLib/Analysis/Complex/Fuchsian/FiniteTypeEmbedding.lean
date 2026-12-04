/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.Automorphism
public import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.HomotopyEquiv
public import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.Uniformization
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Covolume

import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Topology.Covering.Quotient
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.UniversalCover
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.ActingGroup
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Homotopy.Monodromy.Functoriality
import TauCeti.Topology.SeparatedMap

/-!
# Poincaré–Koebe Uniformization and Cofinite Holomorphic Embeddings

Given a discrete, torsion-free, non-abelian Fuchsian group `Γ ≤ PSL(2, ℝ)` equipped with a
finite-type end decomposition `D : FunnelCuspDecomposition Γ`, this module uniformizes the glued
punctured-disc Riemann surface `GluedSurface Γ D` via `Complex.poincareKoebe_uniformization` and
constructs a cofinite holomorphic embedding of `Γ \ ℍ` into a finite-area hyperbolic Riemann
surface `Φ \ ℍ`.

The proof proceeds in four stages across the `FiniteTypeEmbedding.*` submodules and this umbrella:

1. **Free action and universal cover of `GluedSurface Γ D`** (`Uniformization.lean`):
   torsion-freeness implies `IsCancelSMul Γ ℍ`, making `Quotient.mk (orbitRel Γ ℍ) : ℍ → Γ \ ℍ`
   a quotient covering map with `deck ≃* Γ`. Passing to the universal cover
   `U := TauCeti.UniversalCover x₀` of `GluedSurface Γ D` gives a Hausdorff, second-countable,
   simply connected complex 1-manifold whose deck group is isomorphic to `Γ` via
   `gluedHomotopyEquiv D`.
2. **Hyperbolic uniformization** (`Uniformization.lean` and
   `exists_uniformized_gluedSurface_embedding`):
   applying `Complex.poincareKoebe_uniformization U` rules out `OnePoint ℂ` (compact, whereas the
   fiber over `x₀` is an infinite closed discrete subset) and `ℂ` (every non-identity deck
   transformation of `ℂ` is fixed-point-free, hence a pure translation by
   `Fuchsian.commute_of_free_biholomorph_complex`, contradicting non-abelianness of `Γ`), yielding
   a biholomorphism `ψ : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ` and a holomorphic covering map
   `πCov : ℍ → GluedSurface Γ D` whose deck group embeds into `PSL(2, ℝ)`
   (`Fuchsian.existsUnique_psl_smul_eq_of_biholomorph_upperHalfPlane`) as a discrete subgroup `Φ`.
3. **Equivariant injective holomorphic lift**:
   lifting `gluedIncl D ∘ Quotient.mk` across `πCov` produces an injective holomorphic map
   `f : ℍ → ℍ` intertwining `Γ` with `Φ` via an isomorphism `e : Γ ≃* Φ`, contracting hyperbolic
   displacements (`Fuchsian.dist_map_le_of_mdifferentiable`).
4. **Cofiniteness (`Φ.IsCofinite`)**:
   covering `GluedSurface Γ D` by finitely many regions — the compact core, each cusp half-strip
   `{0 < Re τ < w_i, h_i < Im τ}`, each compact funnel collar
   `{1 ≤ ‖ζ‖ ≤ a_j, θ_j/2 ≤ arg ζ ≤ θ_j}`, and each inner punctured disc lifted along
   `τ ↦ R_j * exp (i τ)` on a half-strip — bounds the hyperbolic area of a fundamental domain of
   `Φ` via `Fuchsian.volume_image_halfStrip_lt_top` and
   `MeasureTheory.IsFundamentalDomain.isCofinite_of_volume_ne_top`.

## Main declarations

* `Fuchsian.exists_uniformized_gluedSurface_embedding` — surface-level statement (arXiv:1706.09069,
  Lemma 4.4 `lem_holemb`): `gluedIncl D : Γ \ ℍ → GluedSurface Γ D` is a holomorphic open embedding
  and homotopy equivalence into a Riemann surface uniformized by a cofinite Fuchsian group.
* `Fuchsian.exists_cofinite_holomorphic_embedding_of_decomposition` — universal-cover form:
  existence of a cofinite subgroup `Φ ≤ PSL(2, ℝ)`, an isomorphism `e : Γ ≃* Φ`, and an injective
  `e`-equivariant holomorphic map `f : ℍ → ℍ` contracting all `Γ`-displacements.

## Source correspondence

* Holomorphic open embedding of a finite-type Fuchsian surface into a finite-area Riemann surface
  and uniformization reduction.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric MulAction Set Topology UpperHalfPlane
open scoped ContDiff ENNReal Manifold MatrixGroups NNReal Pointwise UpperHalfPlane

namespace Fuchsian

/-! ### Main Uniformization and Cofinite Embedding Theorems -/

/-- **Surface-level Lemma 4.4 (`lem_holemb`)**: given a discrete, torsion-free, non-abelian
Fuchsian group `Γ ≤ PSL(2, ℝ)` with a finite-type end decomposition `D`, the canonical inclusion
`gluedIncl D : Γ \ ℍ → GluedSurface Γ D` is a holomorphic open embedding and a homotopy equivalence
into a Riemann surface uniformized by a cofinite Fuchsian group `Φ ≤ PSL(2, ℝ)`, with a
holomorphic covering map `πCov : ℍ → GluedSurface Γ D` inducing an equivariant injective holomorphic
lift `f : ℍ → ℍ` intertwining `Γ ≃* Φ`. -/
theorem exists_uniformized_gluedSurface_embedding
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hnonab : ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, g₁ * g₂ ≠ g₂ * g₁)
    (D : FunnelCuspDecomposition Γ) :
    ∃ (Φ : Subgroup PSL(2, ℝ)) (e : Γ ≃* Φ) (πCov : ℍ → GluedSurface Γ D) (f : ℍ → ℍ),
      Φ.IsCofinite ∧
      IsQuotientCoveringMap πCov Φ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) πCov ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
      Function.Injective f ∧
      (∀ z : ℍ, πCov (f z) = gluedIncl D (Quotient.mk (orbitRel Γ ℍ) z)) ∧
      (∀ (g : Γ) (z : ℍ), f (g • z) = e g • f z) ∧
      (∀ (g : Γ) (z : ℍ), dist (e g • f z) (f z) ≤ dist (g • z) z) := by
  have : IsCancelSMul Γ ℍ := isCancelSMul_of_torsionFree Γ htf
  have : SimplyConnectedSpace ℍ := simplyConnectedSpace_upperHalfPlane
  have : LocallyPathConnectedSpace (GluedSurface Γ D) :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) (GluedSurface Γ D)
  have : TauCeti.SemilocallySimplyConnectedSpace (GluedSurface Γ D) :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) (GluedSurface Γ D)
  let p₀ : orbitRel.Quotient Γ ℍ := Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I
  let x₀ : GluedSurface Γ D := gluedBasepoint D
  let U := TauCeti.UniversalCover x₀
  -- Step 1: Uniformize `U` by `ℍ` via Poincaré–Koebe uniformization.
  obtain ⟨ψ⟩ := exists_biholomorph_universalCover_upperHalfPlane D htf hnonab
  let πCov : ℍ → GluedSurface Γ D := TauCeti.UniversalCover.proj (x₀ := x₀) ∘ ψ.symm
  have hπ_cov : IsCoveringMap πCov :=
    (TauCeti.UniversalCover.isCoveringMap x₀).comp_homeomorph ψ.symm.toHomeomorph
  have hπ_contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω πCov :=
    (TauCeti.UniversalCover.contMDiff_proj x₀).comp ψ.symm.contMDiff
  have hπ_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) πCov :=
    (hπ_contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
  let conjDeck : deck (TauCeti.UniversalCover.proj (x₀ := x₀)) ≃* deck πCov :=
    { toFun := fun φ ↦
        ⟨ψ.symm.toHomeomorph.trans (φ.1.trans ψ.toHomeomorph),
          deck.mem_iff.mpr (funext fun z ↦ by
            change TauCeti.UniversalCover.proj (ψ.symm (ψ (φ.1 (ψ.symm z)))) =
              TauCeti.UniversalCover.proj (ψ.symm z)
            rw [ψ.symm_apply_apply]
            exact deck.proj_smul φ (ψ.symm z))⟩
      invFun := fun φ ↦
        ⟨ψ.toHomeomorph.trans (φ.1.trans ψ.symm.toHomeomorph),
          deck.mem_iff.mpr (funext fun u ↦ by
            have h := deck.proj_smul φ (ψ u)
            change TauCeti.UniversalCover.proj (ψ.symm (φ.1 (ψ u))) =
              TauCeti.UniversalCover.proj (ψ.symm (ψ u)) at h
            rwa [ψ.symm_apply_apply] at h)⟩
      left_inv := fun φ ↦ Subtype.ext (Homeomorph.ext fun u ↦ by simp)
      right_inv := fun φ ↦ Subtype.ext (Homeomorph.ext fun z ↦ by simp)
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext (Homeomorph.ext fun z ↦ by
        simp [Homeomorph.mul_apply]) }
  have hπ_reg : TauCeti.Deck.IsRegular πCov := by
    rw [TauCeti.Deck.isRegular_iff_exists_apply_eq]
    refine ⟨(TauCeti.UniversalCover.proj_surjective (x₀ := x₀)).comp ψ.symm.surjective, ?_⟩
    intro z₁ z₂ hz
    obtain ⟨φ, hφ⟩ :=
      (TauCeti.Deck.isRegular_iff_exists_apply_eq.mp (TauCeti.UniversalCover.isRegular_proj x₀)).2
        hz
    refine ⟨conjDeck φ, ?_⟩
    change ψ (φ.1 (ψ.symm z₁)) = z₂
    rw [hφ, ψ.apply_symm_apply]
  -- Step 2: Embed `deck πCov` into `PSL(2, ℝ)` via `Aut(ℍ) = PSL(2, ℝ)`.
  have hdeck_md : ∀ φ : deck πCov,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ.1 ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ.1.symm := fun φ ↦ by
    have hconj_eq : φ = conjDeck (conjDeck.symm φ) := (conjDeck.apply_symm_apply φ).symm
    have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ.1 := by
      rw [hconj_eq]
      exact ψ.contMDiff.comp
        ((contMDiff_universalCover_deck x₀ (conjDeck.symm φ)).comp ψ.symm.contMDiff)
    have h2 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ.1.symm := by
      have hinv : (φ⁻¹ : deck πCov).1 = φ.1.symm := rfl
      rw [← hinv, show φ⁻¹ = conjDeck (conjDeck.symm φ⁻¹) from
        (conjDeck.apply_symm_apply φ⁻¹).symm]
      exact ψ.contMDiff.comp
        ((contMDiff_universalCover_deck x₀ (conjDeck.symm φ⁻¹)).comp ψ.symm.contMDiff)
    exact ⟨(h1.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero,
      (h2.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero⟩
  have hdeck_psl : ∀ φ : deck πCov, ∃! h : PSL(2, ℝ), ∀ z : ℍ, h • z = φ.1 z := fun φ ↦
    existsUnique_psl_smul_eq_of_biholomorph_upperHalfPlane φ.1 (hdeck_md φ).1 (hdeck_md φ).2
  let deckToPSL : deck πCov →* PSL(2, ℝ) :=
    { toFun := fun φ ↦ (hdeck_psl φ).exists.choose
      map_one' := eq_of_smul_eq_smul fun z ↦ by
        rw [(hdeck_psl 1).exists.choose_spec z, one_smul]; rfl
      map_mul' := fun φ₁ φ₂ ↦ eq_of_smul_eq_smul fun z ↦ by
        rw [(hdeck_psl (φ₁ * φ₂)).exists.choose_spec z, mul_smul,
          (hdeck_psl φ₂).exists.choose_spec z, (hdeck_psl φ₁).exists.choose_spec (φ₂.1 z)]
        rfl }
  have hdeckToPSL_smul : ∀ (φ : deck πCov) (z : ℍ), deckToPSL φ • z = φ.1 z := fun φ z ↦
    (hdeck_psl φ).exists.choose_spec z
  have hdeckToPSL_inj : Function.Injective deckToPSL := fun φ₁ φ₂ h ↦ by
    apply Subtype.ext; apply Homeomorph.ext; intro z
    rw [← hdeckToPSL_smul φ₁ z, ← hdeckToPSL_smul φ₂ z, h]
  let Φ : Subgroup PSL(2, ℝ) := deckToPSL.range
  let deckEquivΦ : deck πCov ≃* Φ := MulEquiv.ofBijective
    (deckToPSL.rangeRestrict) ⟨fun φ₁ φ₂ h ↦ hdeckToPSL_inj (congrArg Subtype.val h),
      deckToPSL.rangeRestrict_surjective⟩
  have hΦ_smul : ∀ (φ : deck πCov) (z : ℍ), deckEquivΦ φ • z = φ.1 z := fun φ z ↦
    hdeckToPSL_smul φ z
  have hΦ_disc : DiscreteTopology Φ := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    have hfib_disc : DiscreteTopology (πCov ⁻¹' {πCov UpperHalfPlane.I}) :=
      (hπ_cov.isLocalHomeomorph.isLocallyInjective.isDiscrete_preimage_singleton
        (πCov UpperHalfPlane.I)).to_subtype
    have hopen_pt : IsOpen ({(⟨UpperHalfPlane.I, rfl⟩ : πCov ⁻¹' {πCov UpperHalfPlane.I})} :
        Set (πCov ⁻¹' {πCov UpperHalfPlane.I})) := isOpen_discrete _
    rw [isOpen_induced_iff] at hopen_pt
    obtain ⟨V, hV_open, hV_eq⟩ := hopen_pt
    have hpre : (fun h : Φ ↦ h • UpperHalfPlane.I) ⁻¹' V = {1} := by
      ext h
      constructor
      · intro hh
        obtain ⟨φ, rfl⟩ := deckEquivΦ.surjective h
        have hmem_fib : deckEquivΦ φ • UpperHalfPlane.I ∈ πCov ⁻¹' {πCov UpperHalfPlane.I} := by
          change πCov (deckEquivΦ φ • UpperHalfPlane.I) = πCov UpperHalfPlane.I
          rw [hΦ_smul, ← deck.smul_eq_apply]
          exact deck.proj_smul φ UpperHalfPlane.I
        have hsub_mem : (⟨deckEquivΦ φ • UpperHalfPlane.I, hmem_fib⟩ :
            πCov ⁻¹' {πCov UpperHalfPlane.I}) ∈ Subtype.val ⁻¹' V := hh
        rw [hV_eq, Set.mem_singleton_iff] at hsub_mem
        have hfix : φ.1 UpperHalfPlane.I = UpperHalfPlane.I := by
          rw [← hΦ_smul]; exact congrArg Subtype.val hsub_mem
        have hφ1 : φ = 1 := TauCeti.Deck.eq_of_apply_eq hπ_cov φ 1 hfix
        rw [hφ1, map_one]; rfl
      · rintro rfl
        have : (⟨UpperHalfPlane.I, rfl⟩ : πCov ⁻¹' {πCov UpperHalfPlane.I}) ∈
            ({(⟨UpperHalfPlane.I, rfl⟩ : πCov ⁻¹' {πCov UpperHalfPlane.I})} :
              Set (πCov ⁻¹' {πCov UpperHalfPlane.I})) := rfl
        rw [← hV_eq] at this
        simpa using this
    rw [← hpre]
    exact hV_open.preimage (continuous_smul.comp (continuous_id.prodMk continuous_const))
  have hΦ_cancel : IsCancelSMul Φ ℍ :=
    ⟨fun h₁ h₂ z heq ↦ by
      obtain ⟨φ₁, rfl⟩ := deckEquivΦ.surjective h₁
      obtain ⟨φ₂, rfl⟩ := deckEquivΦ.surjective h₂
      rw [hΦ_smul, hΦ_smul] at heq
      exact congrArg deckEquivΦ (TauCeti.Deck.eq_of_apply_eq hπ_cov φ₁ φ₂ heq)⟩
  have hπ_quot : IsQuotientCoveringMap πCov Φ := by
    rw [isQuotientCoveringMap_iff_isCoveringMap_and]
    refine ⟨hπ_cov, hπ_reg.1, inferInstance, hΦ_cancel, fun {z₁ z₂} ↦ ?_⟩
    constructor
    · intro hz
      obtain ⟨φ, hφ⟩ := (TauCeti.Deck.isRegular_iff_exists_apply_eq.mp hπ_reg).2 hz.symm
      exact ⟨deckEquivΦ φ, (hΦ_smul φ z₂).trans hφ⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨φ, rfl⟩ := deckEquivΦ.surjective h
      change πCov (deckEquivΦ φ • z₂) = πCov z₂
      rw [hΦ_smul]
      exact deck.proj_smul φ z₂
  -- Step 3: Lift `gluedIncl D ∘ Quotient.mk` along `πCov` to `f : ℍ → ℍ`.
  let baseLift : ℍ := ψ (TauCeti.UniversalCover.basepointLift x₀)
  have hbaseLift_proj : πCov baseLift = gluedIncl D p₀ := by
    change TauCeti.UniversalCover.proj (ψ.symm (ψ (TauCeti.UniversalCover.basepointLift x₀))) =
      gluedIncl D p₀
    rw [ψ.symm_apply_apply, ← gluedBasepoint_def]
    exact TauCeti.UniversalCover.proj_basepointLift x₀
  let mapToGlued : C(ℍ, GluedSurface Γ D) :=
    ⟨gluedIncl D ∘ Quotient.mk (orbitRel Γ ℍ),
      (continuous_gluedIncl D).comp continuous_quotient_mk'⟩
  obtain ⟨fC, ⟨hf_base, hf_proj⟩, -⟩ := hπ_cov.existsUnique_continuousMap_lifts
    mapToGlued UpperHalfPlane.I baseLift hbaseLift_proj
  let f : ℍ → ℍ := fC
  have hf_proj_pt : ∀ z : ℍ, πCov (f z) = gluedIncl D (Quotient.mk (orbitRel Γ ℍ) z) := fun z ↦
    congrFun hf_proj z
  have hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    have hψinv_f : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (ψ.symm ∘ f) := by
      rw [TauCeti.UniversalCover.contMDiff_iff]
      refine ⟨ψ.symm.continuous.comp fC.continuous, ?_⟩
      have heq : TauCeti.UniversalCover.proj (x₀ := x₀) ∘ (ψ.symm ∘ f) =
          gluedIncl D ∘ Quotient.mk (orbitRel Γ ℍ) := funext hf_proj_pt
      rw [heq]
      have hq_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Quotient.mk (orbitRel Γ ℍ)) :=
        Subgroup.mdifferentiable_quotientMk Γ
      have : IsManifold 𝓘(ℂ) 1 ℍ := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
      have : IsManifold 𝓘(ℂ) 1 (GluedSurface Γ D) :=
        IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
      exact ((mdifferentiable_gluedIncl D).comp hq_md).contMDiff
    have hf_cont : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
      have : f = ψ ∘ (ψ.symm ∘ f) := funext fun z ↦ (ψ.apply_symm_apply (f z)).symm
      rw [this]
      exact ψ.contMDiff.comp hψinv_f
    exact (hf_cont.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
  -- Step 4: Construct the isomorphism `e : Γ ≃* Φ` and prove equivariance & injectivity of `f`.
  have hqcov : IsQuotientCoveringMap (Quotient.mk (orbitRel Γ ℍ)) Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  let e_Γ_pi1 : Γ ≃* (FundamentalGroup (orbitRel.Quotient Γ ℍ) p₀)ᵐᵒᵖ :=
    hqcov.deckMulEquiv.trans
      (hqcov.isRegular.deckFundamentalGroupEquiv
        hqcov.isCoveringMap ⟨UpperHalfPlane.I, rfl⟩)
  let inclMap : C(orbitRel.Quotient Γ ℍ, GluedSurface Γ D) :=
    ⟨gluedIncl D, continuous_gluedIncl D⟩
  let e_pi1_bij : FundamentalGroup (orbitRel.Quotient Γ ℍ) p₀ ≃*
      FundamentalGroup (GluedSurface Γ D) x₀ :=
    MulEquiv.ofBijective (FundamentalGroup.map inclMap p₀)
      ((gluedHomotopyEquiv D).fundamentalGroup_map_bijective p₀)
  let e_deck_pi1 : deck πCov ≃* (FundamentalGroup (GluedSurface Γ D) x₀)ᵐᵒᵖ :=
    hπ_reg.deckFundamentalGroupEquiv hπ_cov ⟨baseLift, hbaseLift_proj⟩
  let e_Γ_deck : Γ ≃* deck πCov := (e_Γ_pi1.trans (MulEquiv.op e_pi1_bij)).trans e_deck_pi1.symm
  let e : Γ ≃* Φ := e_Γ_deck.trans deckEquivΦ
  have hf_equiv : ∀ (g : Γ) (z : ℍ), f (g • z) = e g • f z := by
    intro g
    have hbase_eq : f (g • UpperHalfPlane.I) = (e_Γ_deck g).1 (f UpperHalfPlane.I) := by
      -- Track monodromy of the loop class `γ := (e_Γ_pi1 g).unop` via `coe_monodromy_map`.
      let γ : FundamentalGroup (orbitRel.Quotient Γ ℍ) p₀ := (e_Γ_pi1 g).unop
      have hγ_mono : (hqcov.isCoveringMap.monodromy γ.asHom ⟨UpperHalfPlane.I, rfl⟩ : ℍ) =
          g • UpperHalfPlane.I := by
        have h :=
          hqcov.isRegular.deckFundamentalGroupEquiv_unop_monodromy
            hqcov.isCoveringMap ⟨UpperHalfPlane.I, rfl⟩
            (hqcov.deckMulEquiv g)
        simpa [e_Γ_pi1, γ] using h
      have hγ'_mono :
          (hπ_cov.monodromy (FundamentalGroup.map inclMap p₀ γ).asHom
            ⟨baseLift, hbaseLift_proj⟩ : ℍ) =
          (e_Γ_deck g).1 baseLift := by
        have h := hπ_reg.deckFundamentalGroupEquiv_unop_monodromy hπ_cov
          ⟨baseLift, hbaseLift_proj⟩ (e_Γ_deck g)
        have hunop : (e_deck_pi1 (e_Γ_deck g)).unop = FundamentalGroup.map inclMap p₀ γ := by
          have h1 : e_deck_pi1 (e_Γ_deck g) = MulEquiv.op e_pi1_bij (e_Γ_pi1 g) :=
            e_deck_pi1.apply_symm_apply _
          rw [h1]
          rfl
        rw [show (hπ_reg.deckFundamentalGroupEquiv hπ_cov
            ⟨baseLift, hbaseLift_proj⟩ (e_Γ_deck g)).unop =
          FundamentalGroup.map inclMap p₀ γ from hunop] at h
        simpa [deck.smul_eq_apply] using h
      have hcomp_eq : πCov ∘ fC = inclMap ∘ Quotient.mk (orbitRel Γ ℍ) := hf_proj
      have hfun := hqcov.isCoveringMap.coe_monodromy_map hπ_cov hcomp_eq γ.asHom
        ⟨UpperHalfPlane.I, rfl⟩ ⟨baseLift, hbaseLift_proj⟩ hf_base
      have hmap_asHom : (FundamentalGroup.map inclMap p₀ γ).asHom = γ.asHom.map inclMap := by
        simp
      rw [← hmap_asHom, hγ'_mono, hγ_mono] at hfun
      change fC (g • UpperHalfPlane.I) = (e_Γ_deck g).1 (fC UpperHalfPlane.I)
      rw [hf_base]
      exact hfun.symm
    -- Lift uniqueness extends equality from `I` to all `z : ℍ`.
    have hcomp_l : πCov ∘ (fun z ↦ f (g • z)) = πCov ∘ (fun z ↦ (e_Γ_deck g).1 (f z)) := by
      funext z
      change πCov (f (g • z)) = πCov ((e_Γ_deck g) • f z)
      rw [deck.proj_smul (e_Γ_deck g) (f z), hf_proj_pt, hf_proj_pt]
      congr 1
      exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g, rfl⟩))
    have hcont_l : Continuous (fun z : ℍ ↦ f (g • z)) :=
      fC.continuous.comp (continuous_const_smul g)
    have hcont_r : Continuous (fun z : ℍ ↦ (e_Γ_deck g).1 (f z)) :=
      (e_Γ_deck g).1.continuous.comp fC.continuous
    intro z
    have heq_all := hπ_cov.eq_of_comp_eq hcont_l hcont_r hcomp_l UpperHalfPlane.I hbase_eq
    have hz := congrFun heq_all z
    simpa [e, hΦ_smul] using hz
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ hfz
    have hq : gluedIncl D (Quotient.mk (orbitRel Γ ℍ) z₁) =
        gluedIncl D (Quotient.mk (orbitRel Γ ℍ) z₂) := by
      rw [← hf_proj_pt z₁, ← hf_proj_pt z₂, hfz]
    have horb : Quotient.mk (orbitRel Γ ℍ) z₁ = Quotient.mk (orbitRel Γ ℍ) z₂ :=
      gluedIncl_injective D hq
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact horb))
    -- `g • z₂ = z₁`, so `e g • f z₂ = f (g • z₂) = f z₁ = f z₂`.
    have hfix : (e g) • f z₂ = f z₂ := by rw [← hf_equiv g z₂, hg, hfz]
    have hφfix : (e_Γ_deck g).1 (f z₂) = f z₂ := by simpa [e, hΦ_smul] using hfix
    have hφ1 : e_Γ_deck g = 1 := TauCeti.Deck.eq_of_apply_eq hπ_cov _ 1 hφfix
    have hg1 : g = 1 := e_Γ_deck.injective (hφ1.trans (map_one e_Γ_deck).symm)
    rw [← hg, hg1, one_smul]
  -- Step 5: Prove `Φ.IsCofinite` by covering `ℍ` modulo `Φ` with finitely many finite-area sets.
  have hΦ_cof : Φ.IsCofinite := by
    -- Piece (a): compact core image `f '' D.compactCore`.
    let E_core : Set ℍ := f '' D.compactCore
    have hE_core_vol : volume E_core < ⊤ :=
      (D.isCompact_compactCore.image fC.continuous).measure_lt_top
    -- Piece (b): cusp half-strips `i : Fin D.numCusps`.
    let cuspMap (i : Fin D.numCusps) : ℍ → ℍ := fun τ ↦ f ((D.cuspScaling i)⁻¹ • τ)
    let E_cusp (i : Fin D.numCusps) : Set ℍ :=
      cuspMap i '' {τ : ℍ | 0 ≤ τ.re ∧ τ.re < D.cuspWidth i ∧ D.cuspHeight i < τ.im}
    have hE_cusp_vol : ∀ i : Fin D.numCusps, volume (E_cusp i) < ⊤ := fun i ↦ by
      have hmd_i : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cuspMap i) :=
        hf_mdiff.comp ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := (∞ : ℕ∞ω)) (D.cuspScaling i)⁻¹).of_le
          (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)) |>.mdifferentiable one_ne_zero)
      have hinj_i : Function.Injective (cuspMap i) :=
        hf_inj.comp (MulAction.injective (D.cuspScaling i)⁻¹)
      exact volume_image_halfOpen_halfStrip_lt_top hmd_i (D.cuspWidth_pos i) (D.cuspHeight_pos i)
        (hinj_i.injOn) (hinj_i.injOn)
    -- Piece (c): compact outer funnel collars `j : Fin D.numFunnels`.
    let funnelCollarMap (j : Fin D.numFunnels) : ℍ → ℍ := fun ζ ↦ f ((D.funnelScaling j)⁻¹ • ζ)
    let E_collar (j : Fin D.numFunnels) : Set ℍ :=
      funnelCollarMap j '' {ζ : ℍ | 1 ≤ ‖(ζ : ℂ)‖ ∧ ‖(ζ : ℂ)‖ ≤ D.funnelScale j ∧
        D.funnelAngle j / 2 ≤ (ζ : ℂ).arg ∧ (ζ : ℂ).arg ≤ D.funnelAngle j}
    have hE_collar_vol : ∀ j : Fin D.numFunnels, volume (E_collar j) < ⊤ := fun j ↦ by
      have hcomp := isCompact_funnelCollarBox (a := D.funnelScale j)
        (half_pos (D.funnelAngle_pos j)) (by linarith [D.funnelAngle_pos j]) (D.funnelAngle_lt_pi j)
      have hcont : Continuous (funnelCollarMap j) :=
        fC.continuous.comp (continuous_const_smul (D.funnelScaling j)⁻¹)
      exact (hcomp.image hcont).measure_lt_top
    -- Piece (d): inner punctured discs lifted via `τ ↦ R_j * exp (i τ)` for `j : Fin D.numFunnels`.
    let funnelExp (j : Fin D.numFunnels) (τ : ℍ) : FunnelPuncturedDisc D j :=
      ⟨(D.funnelOuterRadius j : ℂ) * Complex.exp (Complex.I * (τ : ℂ)), by
        change 0 < ‖(D.funnelOuterRadius j : ℂ) * Complex.exp (Complex.I * (τ : ℂ))‖ ∧
          ‖(D.funnelOuterRadius j : ℂ) * Complex.exp (Complex.I * (τ : ℂ))‖ < D.funnelOuterRadius j
        have hnorm : ‖(D.funnelOuterRadius j : ℂ) * Complex.exp (Complex.I * (τ : ℂ))‖ =
            D.funnelOuterRadius j * Real.exp (-τ.im) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.funnelOuterRadius_pos j).le,
            Complex.norm_exp]
          simp [Complex.mul_re]
        rw [hnorm]
        refine ⟨mul_pos (D.funnelOuterRadius_pos j) (Real.exp_pos _), ?_⟩
        have hexp_lt : Real.exp (-τ.im) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr τ.im_pos)
        calc D.funnelOuterRadius j * Real.exp (-τ.im)
            < D.funnelOuterRadius j * 1 :=
              mul_lt_mul_of_pos_left hexp_lt (D.funnelOuterRadius_pos j)
          _ = D.funnelOuterRadius j := mul_one _⟩
    have hfunnelExp_cont : ∀ j, Continuous (funnelExp j) := fun j ↦
      Continuous.subtype_mk
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul UpperHalfPlane.continuous_coe))) _
    have hfunnelExp_mdiff : ∀ j, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (funnelExp j) := fun j τ ↦ by
      refine (contMDiffAt_iff_target.mpr ⟨(hfunnelExp_cont j).continuousAt, ?_⟩).mdifferentiableAt
        one_ne_zero
      change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
        (fun τ' : ℍ ↦ (D.funnelOuterRadius j : ℂ) * Complex.exp (Complex.I * (τ' : ℂ))) τ
      have hexp_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
          (fun τ' : ℍ ↦ (D.funnelOuterRadius j : ℂ) * Complex.exp (Complex.I * (τ' : ℂ))) := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        refine ((differentiableOn_const (D.funnelOuterRadius j : ℂ)).mul
          ((differentiableOn_const Complex.I).mul differentiableOn_id).cexp).congr fun z hz ↦ ?_
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      have : IsManifold 𝓘(ℂ) 1 ℍ := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
      exact hexp_md.contMDiff τ
    have hfunnelLift_exists : ∀ j : Fin D.numFunnels,
        ∃ ψ_j : ℍ → ℍ, Continuous ψ_j ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ_j ∧
          ∀ τ : ℍ, πCov (ψ_j τ) = funnelPatch D j (funnelExp j τ) := fun j ↦ by
      obtain ⟨w₀, hw₀⟩ :=
        ((TauCeti.UniversalCover.proj_surjective (x₀ := x₀)).comp ψ.symm.surjective :
          Function.Surjective πCov)
          (funnelPatch D j (funnelExp j UpperHalfPlane.I))
      let gC : C(ℍ, GluedSurface Γ D) :=
        ⟨fun τ ↦ funnelPatch D j (funnelExp j τ),
          (continuous_funnelPatch D j).comp (hfunnelExp_cont j)⟩
      obtain ⟨ψC, ⟨-, hψ_proj⟩, -⟩ :=
        hπ_cov.existsUnique_continuousMap_lifts gC UpperHalfPlane.I w₀ hw₀
      have hψ_proj_pt : ∀ τ : ℍ, πCov (ψC τ) = funnelPatch D j (funnelExp j τ) := fun τ ↦
        congrFun hψ_proj τ
      have hψ_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψC := by
        have hψinv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (ψ.symm ∘ ψC) := by
          rw [TauCeti.UniversalCover.contMDiff_iff]
          refine ⟨ψ.symm.continuous.comp ψC.continuous, ?_⟩
          have heq : TauCeti.UniversalCover.proj (x₀ := x₀) ∘ (ψ.symm ∘ ψC) =
              fun τ ↦ funnelPatch D j (funnelExp j τ) := funext hψ_proj_pt
          rw [heq]
          have : IsManifold 𝓘(ℂ) 1 ℍ := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
          have : IsManifold 𝓘(ℂ) 1 (GluedSurface Γ D) :=
            IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
          exact ((mdifferentiable_funnelPatch D j).comp (hfunnelExp_mdiff j)).contMDiff
        have hcont : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ψC := by
          have : (ψC : ℍ → ℍ) = ψ ∘ (ψ.symm ∘ ψC) :=
            funext fun τ ↦ (ψ.apply_symm_apply (ψC τ)).symm
          rw [this]
          exact ψ.contMDiff.comp hψinv
        exact (hcont.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
      exact ⟨ψC, ψC.continuous, hψ_md, hψ_proj_pt⟩
    let ψ_fun (j : Fin D.numFunnels) : ℍ → ℍ := (hfunnelLift_exists j).choose
    have hψ_fun_md : ∀ j, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ψ_fun j) := fun j ↦
      (hfunnelLift_exists j).choose_spec.2.1
    have hψ_fun_proj : ∀ j τ, πCov (ψ_fun j τ) = funnelPatch D j (funnelExp j τ) := fun j τ ↦
      (hfunnelLift_exists j).choose_spec.2.2 τ
    let B_fun (j : Fin D.numFunnels) : ℝ :=
      Real.pi * D.funnelAngle j / Real.log (D.funnelScale j) / 2
    have hB_fun_pos : ∀ j, 0 < B_fun j := fun j ↦
      half_pos (div_pos (mul_pos Real.pi_pos (D.funnelAngle_pos j))
        (Real.log_pos (D.one_lt_funnelScale j)))
    let E_disc (j : Fin D.numFunnels) : Set ℍ :=
      ψ_fun j '' {τ : ℍ | 0 ≤ τ.re ∧ τ.re < 2 * Real.pi ∧ B_fun j < τ.im}
    have hE_disc_vol : ∀ j : Fin D.numFunnels, volume (E_disc j) < ⊤ := fun j ↦ by
      have hinj_strip : ∀ a : ℝ, Set.InjOn (ψ_fun j)
          {τ : ℍ | a < τ.re ∧ τ.re < a + 2 * Real.pi ∧ B_fun j < τ.im} := by
        intro a τ₁ hτ₁ τ₂ hτ₂ heq
        have hfp : funnelPatch D j (funnelExp j τ₁) = funnelPatch D j (funnelExp j τ₂) := by
          rw [← hψ_fun_proj j τ₁, ← hψ_fun_proj j τ₂, heq]
        have hexp_eq : Complex.exp (Complex.I * (τ₁ : ℂ)) = Complex.exp (Complex.I * (τ₂ : ℂ)) := by
          have hval := congrArg Subtype.val (funnelPatch_injective D j hfp)
          dsimp only [funnelExp] at hval
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (D.funnelOuterRadius_pos j).ne') hval
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
        have hdiff : (τ₁ : ℂ) - (τ₂ : ℂ) = (k : ℂ) * (2 * Real.pi) := by
          apply mul_left_cancel₀ Complex.I_ne_zero
          calc Complex.I * ((τ₁ : ℂ) - (τ₂ : ℂ))
              = Complex.I * (τ₁ : ℂ) - Complex.I * (τ₂ : ℂ) := mul_sub _ _ _
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hk
            _ = Complex.I * ((k : ℂ) * (2 * Real.pi)) := by ring
        have hre : τ₁.re - τ₂.re = (k : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.re hdiff
          simpa using this
        have hk0 : k = 0 := by
          by_contra hk_ne
          have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          have hlt : |τ₁.re - τ₂.re| < 2 * Real.pi := abs_sub_lt_iff.mpr
            ⟨by linarith [hτ₁.2.1, hτ₂.1], by linarith [hτ₂.2.1, hτ₁.1]⟩
          rw [hre, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
          nlinarith [Real.two_pi_pos]
        apply UpperHalfPlane.ext
        rw [hk0, Int.cast_zero, zero_mul] at hdiff
        exact sub_eq_zero.mp hdiff
      exact volume_image_halfOpen_halfStrip_lt_top (hψ_fun_md j) Real.two_pi_pos (hB_fun_pos j)
        (by simpa using hinj_strip 0)
        (by convert hinj_strip (-(2 * Real.pi / 2)) using 2; ext τ; ring_nf)
    -- Combine all pieces into `E`.
    let E : Set ℍ := E_core ∪ (⋃ i, E_cusp i) ∪ (⋃ j, E_collar j) ∪ (⋃ j, E_disc j)
    have hE_vol : volume E < ⊤ := by
      have h1 : volume (⋃ i, E_cusp i) < ⊤ :=
        (measure_iUnion_fintype_le volume E_cusp).trans_lt
          (ENNReal.sum_lt_top.mpr fun i _ ↦ hE_cusp_vol i)
      have h2 : volume (⋃ j, E_collar j) < ⊤ :=
        (measure_iUnion_fintype_le volume E_collar).trans_lt
          (ENNReal.sum_lt_top.mpr fun j _ ↦ hE_collar_vol j)
      have h3 : volume (⋃ j, E_disc j) < ⊤ :=
        (measure_iUnion_fintype_le volume E_disc).trans_lt
          (ENNReal.sum_lt_top.mpr fun j _ ↦ hE_disc_vol j)
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
          ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hE_core_vol, h1⟩), h2⟩), h3⟩)
    -- Helper: any point `u : FunnelPuncturedDisc D j` with `‖u‖ < √R_j` has a `Φ`-translate in
    -- `E_disc j`.
    have hinner_cover : ∀ (w : ℍ) (j : Fin D.numFunnels) (u : FunnelPuncturedDisc D j),
        πCov w = funnelPatch D j u →
        ‖u.1‖ < Real.exp (Real.pi * D.funnelAngle j / Real.log (D.funnelScale j)) →
        ∃ h : Φ, h • w ∈ E_disc j := by
      intro w j u hu hu_norm_lt
      let x_re : ℝ := if 0 ≤ u.1.arg then u.1.arg else u.1.arg + 2 * Real.pi
      let y_im : ℝ := Real.log (D.funnelOuterRadius j / ‖u.1‖)
      have hx_ge : 0 ≤ x_re := by
        dsimp only [x_re]; split_ifs with h
        · exact h
        · linarith [Complex.neg_pi_lt_arg u.1]
      have hx_lt : x_re < 2 * Real.pi := by
        dsimp only [x_re]; split_ifs with h
        · linarith [Complex.arg_le_pi u.1, Real.pi_pos]
        · linarith [lt_of_not_ge h]
      have hy_gt : B_fun j < y_im := by
        have hdiv_gt : Real.exp (Real.pi * D.funnelAngle j / Real.log (D.funnelScale j)) <
            D.funnelOuterRadius j / ‖u.1‖ := by
          rw [lt_div_iff₀ u.2.1]
          have hprod : Real.exp (Real.pi * D.funnelAngle j / Real.log (D.funnelScale j)) *
              Real.exp (Real.pi * D.funnelAngle j / Real.log (D.funnelScale j)) =
              D.funnelOuterRadius j := by
            rw [← Real.exp_add, FunnelCuspDecomposition.funnelOuterRadius_def]
            congr 1; ring
          exact (mul_lt_mul_of_pos_left hu_norm_lt (Real.exp_pos _)).trans_eq hprod
        have hy_ge : Real.pi * D.funnelAngle j / Real.log (D.funnelScale j) < y_im := by
          dsimp only [y_im]
          rw [← Real.log_exp (Real.pi * D.funnelAngle j / Real.log (D.funnelScale j))]
          exact Real.log_lt_log (Real.exp_pos _) hdiv_gt
        have hB2 : 2 * B_fun j = Real.pi * D.funnelAngle j / Real.log (D.funnelScale j) := by
          dsimp only [B_fun]; ring
        linarith [hB_fun_pos j]
      let τ : ℍ := ⟨(x_re : ℂ) + (y_im : ℂ) * Complex.I, by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
        exact (hB_fun_pos j).trans hy_gt⟩
      have hexp_τ : funnelExp j τ = u := by
        apply Subtype.ext
        dsimp only [funnelExp]
        have hIτ : Complex.I * (τ : ℂ) = (-y_im : ℝ) + (x_re : ℂ) * Complex.I := by
          simp only [τ, Complex.ofReal_neg]; ring_nf; rw [Complex.I_sq]; ring
        rw [hIτ, Complex.exp_add, ← Complex.ofReal_exp]
        have hexp_y : Real.exp (-y_im) = ‖u.1‖ / D.funnelOuterRadius j := by
          dsimp only [y_im]
          rw [Real.exp_neg, Real.exp_log (div_pos (D.funnelOuterRadius_pos j) u.2.1), inv_div]
        have hexp_x : Complex.exp ((x_re : ℂ) * Complex.I) =
            Complex.exp ((u.1.arg : ℂ) * Complex.I) := by
          dsimp only [x_re]; split_ifs
          · rfl
          · rw [Complex.ofReal_add, add_mul, Complex.exp_add,
              show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
                push_cast; ring,
              Complex.exp_two_pi_mul_I, mul_one]
        rw [hexp_y, hexp_x]
        have hR_ne : (D.funnelOuterRadius j : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (D.funnelOuterRadius_pos j).ne'
        calc (D.funnelOuterRadius j : ℂ) *
              (((‖u.1‖ / D.funnelOuterRadius j : ℝ) : ℂ) *
                Complex.exp ((u.1.arg : ℂ) * Complex.I))
            = (‖u.1‖ : ℂ) * Complex.exp ((u.1.arg : ℂ) * Complex.I) := by
              push_cast; field_simp
          _ = u.1 := Complex.norm_mul_exp_arg_mul_I u.1
      have hproj_eq : πCov w = πCov (ψ_fun j τ) := by
        rw [hψ_fun_proj j τ, hexp_τ, hu]
      obtain ⟨h, hh⟩ := hπ_quot.apply_eq_iff_mem_orbit.mp hproj_eq.symm
      exact ⟨h, τ, ⟨by simpa [τ] using hx_ge, by simpa [τ] using hx_lt,
        by simpa [τ] using hy_gt⟩, hh.symm⟩
    -- Show every `w : ℍ` has a `Φ`-translate in `E`.
    refine isCofinite_of_exists_finite_volume_cover Φ hE_vol fun w ↦ ?_
    cases hπw : πCov w with
    | inl p =>
      -- Case 1: `πCov w = gluedIncl D p`.
      have hp : gluedIncl D p = πCov w := hπw.symm
      obtain ⟨z, rfl⟩ := Quotient.exists_rep p
      rcases D.cover z with ⟨g, hg⟩ | ⟨i, g, hg⟩ | ⟨j, g, hg⟩
      · have hproj_eq : πCov w = πCov (f (g • z)) := by
          rw [hf_proj_pt, ← hp]; congr 1
          exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g⁻¹, by simp⟩))
        obtain ⟨h, hh⟩ := hπ_quot.apply_eq_iff_mem_orbit.mp hproj_eq.symm
        exact ⟨h, Or.inl (Or.inl (Or.inl ⟨g • z, hg, hh.symm⟩))⟩
      · let ζ : ℍ := D.cuspScaling i • (g • z)
        let n : ℤ := ⌊ζ.re / D.cuspWidth i⌋
        let g' : Γ := (D.cuspGen i) ^ (-n) * g
        let τ : ℍ := D.cuspScaling i • (g' • z)
        have hτ_eq : (τ : ℂ) = (ζ : ℂ) + ((-n : ℤ) : ℂ) * (D.cuspWidth i : ℂ) := by
          have h := D.cuspGen_zpow_conj i (-n) ζ
          have hsmul : (D.cuspScaling i * ((D.cuspGen i : PSL(2, ℝ)) ^ (-n)) *
              (D.cuspScaling i)⁻¹) • ζ = τ := by
            simp only [τ, ζ, g', mul_smul, inv_smul_smul, Subgroup.smul_def, Subgroup.coe_zpow]
          rwa [hsmul] at h
        have hτ_re : τ.re = ζ.re - (n : ℝ) * D.cuspWidth i := by
          have := congrArg Complex.re hτ_eq
          simpa [sub_eq_add_neg] using this
        have hτ_re0 : 0 ≤ τ.re := by
          rw [hτ_re]
          have := (le_div_iff₀ (D.cuspWidth_pos i)).mp (Int.floor_le (ζ.re / D.cuspWidth i))
          linarith
        have hτ_rew : τ.re < D.cuspWidth i := by
          rw [hτ_re]
          have := (div_lt_iff₀ (D.cuspWidth_pos i)).mp (Int.lt_floor_add_one (ζ.re / D.cuspWidth i))
          linarith
        have hτ_im : D.cuspHeight i < τ.im := by
          have him : τ.im = ζ.im := by simpa using congrArg Complex.im hτ_eq
          rw [him]; exact hg
        have hproj_eq : πCov w = πCov (cuspMap i τ) := by
          have hcusp : cuspMap i τ = f (g' • z) := by simp [cuspMap, τ]
          rw [hcusp, hf_proj_pt, ← hp]; congr 1
          exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g'⁻¹, by simp⟩))
        obtain ⟨h, hh⟩ := hπ_quot.apply_eq_iff_mem_orbit.mp hproj_eq.symm
        exact ⟨h, Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨i, τ, ⟨hτ_re0, hτ_rew, hτ_im⟩, hh.symm⟩)))⟩
      · let ζ₀ : ℍ := D.funnelScaling j • (g • z)
        by_cases hhalf : D.funnelAngle j / 2 ≤ (ζ₀ : ℂ).arg
        · have hnorm_pos : 0 < ‖(ζ₀ : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦
            ζ₀.im_pos.ne' (by simpa using congrArg Complex.im h0)
          have hlog_pos : 0 < Real.log (D.funnelScale j) := Real.log_pos (D.one_lt_funnelScale j)
          let n : ℤ := ⌊Real.log ‖(ζ₀ : ℂ)‖ / Real.log (D.funnelScale j)⌋
          let g' : Γ := (D.funnelGen j) ^ (-n) * g
          let ζ : ℍ := D.funnelScaling j • (g' • z)
          have hζ_coe : (ζ : ℂ) = ((D.funnelScale j : ℂ) ^ (-n)) * (ζ₀ : ℂ) := by
            have h := D.funnelScaling_funnelGen_zpow j (-n) (g • z)
            simpa [ζ, ζ₀, g', mul_smul] using h
          have hscale_pos : 0 < (D.funnelScale j) ^ (-n) :=
            zpow_pos (zero_lt_one.trans (D.one_lt_funnelScale j)) _
          have hζ_arg : (ζ : ℂ).arg = (ζ₀ : ℂ).arg := by
            rw [hζ_coe, ← Complex.ofReal_zpow, Complex.arg_real_mul _ hscale_pos]
          have hζ_norm : ‖(ζ : ℂ)‖ = (D.funnelScale j) ^ (-n) * ‖(ζ₀ : ℂ)‖ := by
            rw [hζ_coe, norm_mul, ← Complex.ofReal_zpow, Complex.norm_real,
              Real.norm_of_nonneg hscale_pos.le]
          have hζ_ge1 : 1 ≤ ‖(ζ : ℂ)‖ := by
            rw [hζ_norm, zpow_neg, inv_mul_eq_div, one_le_div
              (zpow_pos (zero_lt_one.trans (D.one_lt_funnelScale j)) _)]
            rw [← Real.log_le_log_iff (zpow_pos (zero_lt_one.trans (D.one_lt_funnelScale j)) _)
              hnorm_pos, Real.log_zpow]
            exact (le_div_iff₀ hlog_pos).mp (Int.floor_le _)
          have hζ_lea : ‖(ζ : ℂ)‖ ≤ D.funnelScale j := by
            rw [hζ_norm, zpow_neg, inv_mul_eq_div,
              div_le_iff₀ (zpow_pos (zero_lt_one.trans (D.one_lt_funnelScale j)) _)]
            have ha_pos : 0 < D.funnelScale j := zero_lt_one.trans (D.one_lt_funnelScale j)
            rw [← Real.log_le_log_iff hnorm_pos (mul_pos ha_pos (zpow_pos ha_pos _)),
              Real.log_mul ha_pos.ne' (zpow_pos ha_pos _).ne', Real.log_zpow]
            have := (div_lt_iff₀ hlog_pos).mp
              (Int.lt_floor_add_one (Real.log ‖(ζ₀ : ℂ)‖ / Real.log (D.funnelScale j)))
            linarith
          have hproj_eq : πCov w = πCov (funnelCollarMap j ζ) := by
            have hcol : funnelCollarMap j ζ = f (g' • z) := by simp [funnelCollarMap, ζ]
            rw [hcol, hf_proj_pt, ← hp]; congr 1
            exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g'⁻¹, by simp⟩))
          obtain ⟨h, hh⟩ := hπ_quot.apply_eq_iff_mem_orbit.mp hproj_eq.symm
          exact ⟨h, Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨j, ζ, ⟨hζ_ge1, hζ_lea, by rw [hζ_arg]; exact hhalf,
              by rw [hζ_arg]; exact le_of_lt hg⟩, hh.symm⟩))⟩
        · have harg_lt : (ζ₀ : ℂ).arg < D.funnelAngle j / 2 := lt_of_not_ge hhalf
          obtain ⟨hu_mem, hu_eq⟩ := funnelPatch_funnelToAnnulus D (j := j) (z := g • z) hg
          let u : FunnelPuncturedDisc D j :=
            ⟨funnelToAnnulus (D.funnelScale j) (ζ₀ : ℂ), hu_mem⟩
          have hu_norm_lt : ‖u.1‖ <
              Real.exp (Real.pi * D.funnelAngle j / Real.log (D.funnelScale j)) := by
            change ‖funnelToAnnulus (D.funnelScale j) (ζ₀ : ℂ)‖ < _
            rw [norm_funnelToAnnulus (D.funnelScale j) (ζ₀ : ℂ),
              Real.exp_lt_exp, div_lt_div_iff_of_pos_right (Real.log_pos (D.one_lt_funnelScale j))]
            nlinarith [Real.pi_pos]
          have hπw_eq : πCov w = funnelPatch D j u := by
            rw [← hp]
            refine (congrArg (gluedIncl D) ?_).trans hu_eq.symm
            exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g⁻¹, by simp⟩))
          obtain ⟨h, hh⟩ := hinner_cover w j u hπw_eq hu_norm_lt
          exact ⟨h, Or.inr (Set.mem_iUnion.mpr ⟨j, hh⟩)⟩
    | inr s =>
      -- Case 2: `πCov w = Sum.inr ⟨j, v⟩` with `0 < ‖v‖ ≤ 1 < √R_j`.
      rcases s with ⟨j, v⟩
      let u : FunnelPuncturedDisc D j := ⟨v.1, v.2.1, v.2.2.trans_lt (D.one_lt_funnelOuterRadius j)⟩
      have hu_eq : πCov w = funnelPatch D j u := by
        rw [hπw, funnelPatch_of_norm_le_one D j u v.2.2]
      have hu_norm_lt : ‖u.1‖ <
          Real.exp (Real.pi * D.funnelAngle j / Real.log (D.funnelScale j)) := by
        have h1lt : 1 < Real.exp (Real.pi * D.funnelAngle j / Real.log (D.funnelScale j)) :=
          Real.one_lt_exp_iff.mpr (div_pos (mul_pos Real.pi_pos (D.funnelAngle_pos j))
            (Real.log_pos (D.one_lt_funnelScale j)))
        exact v.2.2.trans_lt h1lt
      obtain ⟨h, hh⟩ := hinner_cover w j u hu_eq hu_norm_lt
      exact ⟨h, Or.inr (Set.mem_iUnion.mpr ⟨j, hh⟩)⟩
  -- Assemble all conclusions, including Schwarz–Pick contraction.
  refine ⟨Φ, e, πCov, f, hΦ_cof, hπ_quot, hπ_mdiff, hf_mdiff, hf_inj, hf_proj_pt, hf_equiv,
    fun g z ↦ ?_⟩
  rw [← hf_equiv g z]
  exact dist_map_le_of_mdifferentiable hf_mdiff (g • z) z

/-- **Holomorphic embedding of a finite-type Fuchsian group into a cofinite Fuchsian group
(arXiv:1706.09069, Lemma 4.4 / Theorem 4.1 uniformization reduction).**
Given a discrete, torsion-free, non-abelian subgroup `Γ ≤ PSL(2, ℝ)` admitting a
`FunnelCuspDecomposition Γ`, there exist a cofinite subgroup `Φ ≤ PSL(2, ℝ)`, a group isomorphism
`e : Γ ≃* Φ`, and an injective `e`-equivariant holomorphic map `f : ℍ → ℍ` that does not increase
any `Γ`-displacement. -/
theorem exists_cofinite_holomorphic_embedding_of_decomposition
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hnonab : ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, g₁ * g₂ ≠ g₂ * g₁)
    (D : FunnelCuspDecomposition Γ) :
    ∃ (Φ : Subgroup PSL(2, ℝ)) (e : Γ ≃* Φ) (f : ℍ → ℍ),
      Φ.IsCofinite ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ Function.Injective f ∧
        (∀ (g : Γ) (z : ℍ), f (g • z) = e g • f z) ∧
        (∀ (g : Γ) (z : ℍ), dist (e g • f z) (f z) ≤ dist (g • z) z) := by
  obtain ⟨Φ, e, _, f, hΦ, _, _, hf_md, hf_inj, _, hf_eq, hf_dist⟩ :=
    exists_uniformized_gluedSurface_embedding Γ htf hnonab D
  exact ⟨Φ, e, f, hΦ, hf_md, hf_inj, hf_eq, hf_dist⟩

end Fuchsian
