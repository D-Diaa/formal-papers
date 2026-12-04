/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemFunOps
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.StructurePairs

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.WeilQuotient
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.SigmaCompact

/-!
# Canonical Pair Embeddings and Transition Morphisms for Schwartz–Bruhat Spaces

This module associates a canonical elementary model `ElemSchwartzPair P` to every structural pair
`P : LieStructuralPair G`, constructs the `ℂ`-linear embedding
`pairEmbed P : ElemSchwartzPair P →ₗ[ℂ] (G → ℂ)` (continuous, `P.compactSubgroup`-invariant,
with σ-compact support and Haar integrability), and builds the compatible transition maps
`pairTransitionCLM` for `P₁ ≤ P₂`.

## Main declarations

- `SchwartzBruhat.LieStructuralPair.modelN`, `SchwartzBruhat.LieStructuralPair.modelM`,
  `SchwartzBruhat.LieStructuralPair.modelR`, `SchwartzBruhat.LieStructuralPair.ModelF`,
  `SchwartzBruhat.LieStructuralPair.modelEquiv`, `SchwartzBruhat.ElemSchwartzPair`
- `SchwartzBruhat.pairEmbed`, `SchwartzBruhat.pairEmbed_apply_of_mem`,
  `SchwartzBruhat.pairEmbed_apply_of_not_mem`, `SchwartzBruhat.pairEmbed_eq_zero_of_not_mem`,
  `SchwartzBruhat.pairEmbed_injective`, `SchwartzBruhat.pairEmbed_mul_compact`,
  `SchwartzBruhat.pairEmbed_continuous`, `SchwartzBruhat.pairEmbed_sigmaCompact_support`,
  `SchwartzBruhat.pairEmbed_integrable`
- `SchwartzBruhat.LieStructuralPair.mid`, `SchwartzBruhat.LieStructuralPair.mid_compactSubgroup`,
  `SchwartzBruhat.LieStructuralPair.mid_openSubgroup`, `SchwartzBruhat.pairTransitionCLM`,
  `SchwartzBruhat.pairTransitionCLM_apply_pairEmbed`, `SchwartzBruhat.pairTransitionCLM_refl`,
  `SchwartzBruhat.pairTransitionCLM_trans`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace SchwartzBruhat

/-! ### 1. Canonical elementary models and embeddings -/

namespace LieStructuralPair

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Euclidean dimension `n` of the canonical model chosen for `P`. -/
@[expose] def modelN (P : LieStructuralPair G) : ℕ :=
  P.exists_continuousMulEquiv_elemAbelianModel.choose

/-- Torus dimension `m` of the canonical model chosen for `P`. -/
@[expose] def modelM (P : LieStructuralPair G) : ℕ :=
  P.exists_continuousMulEquiv_elemAbelianModel.choose_spec.choose

/-- Lattice rank `r` of the canonical model chosen for `P`. -/
@[expose] def modelR (P : LieStructuralPair G) : ℕ :=
  P.exists_continuousMulEquiv_elemAbelianModel.choose_spec.choose_spec.choose

/-- Finite discrete abelian group `F` of the canonical model chosen for `P`. -/
@[expose] def ModelF (P : LieStructuralPair G) : Type :=
  P.exists_continuousMulEquiv_elemAbelianModel.choose_spec.choose_spec.choose_spec.choose

instance instAddCommGroupModelF (P : LieStructuralPair G) : AddCommGroup P.ModelF :=
  let h := P.exists_continuousMulEquiv_elemAbelianModel
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose

instance instFintypeModelF (P : LieStructuralPair G) : Fintype P.ModelF :=
  let h := P.exists_continuousMulEquiv_elemAbelianModel
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

instance instTopologicalSpaceModelF (P : LieStructuralPair G) : TopologicalSpace P.ModelF :=
  let h := P.exists_continuousMulEquiv_elemAbelianModel
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

instance instDiscreteTopologyModelF (P : LieStructuralPair G) : DiscreteTopology P.ModelF :=
  let h := P.exists_continuousMulEquiv_elemAbelianModel
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Canonical topological group isomorphism from `P.openSubgroup ⧸ k'` onto
`Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)`. -/
@[expose] def modelEquiv (P : LieStructuralPair G) :
    (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) ≃ₜ*
      Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) :=
  let h := P.exists_continuousMulEquiv_elemAbelianModel
  let h' := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  Classical.choice h'.choose_spec

end LieStructuralPair

section PairEmbed

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Elementary Schwartz space associated with a structural pair `P : LieStructuralPair G`. -/
abbrev ElemSchwartzPair (P : LieStructuralPair G) : Type :=
  ElemLieSchwartz P.modelN P.modelM P.modelR P.ModelF

/-- Canonical `ℂ`-linear embedding of `ElemSchwartzPair P` into `G → ℂ`. -/
@[expose] def pairEmbed (P : LieStructuralPair G) : ElemSchwartzPair P →ₗ[ℂ] (G → ℂ) := by
  classical
  exact
    { toFun := fun f g ↦
        if h : g ∈ P.openSubgroup then f (P.modelEquiv (QuotientGroup.mk ⟨g, h⟩)).toAdd else 0
      map_add' := fun _ _ ↦ funext fun g ↦ by by_cases h : g ∈ P.openSubgroup <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun g ↦ by by_cases h : g ∈ P.openSubgroup <;> simp [h] }

@[simp]
theorem pairEmbed_apply_of_mem (P : LieStructuralPair G) (f : ElemSchwartzPair P) {g : G}
    (hg : g ∈ P.openSubgroup) :
    pairEmbed P f g = f (P.modelEquiv (QuotientGroup.mk ⟨g, hg⟩)).toAdd := by
  classical change (if h : g ∈ P.openSubgroup then _ else 0) = _
  exact dite_eq_left hg

@[simp]
theorem pairEmbed_apply_of_not_mem (P : LieStructuralPair G) (f : ElemSchwartzPair P) {g : G}
    (hg : g ∉ P.openSubgroup) : pairEmbed P f g = 0 := by
  classical change (if h : g ∈ P.openSubgroup then _ else 0) = 0
  exact dite_eq_right hg

/-- `pairEmbed P f` vanishes outside `P.openSubgroup`. -/
theorem pairEmbed_eq_zero_of_not_mem (P : LieStructuralPair G) (f : ElemSchwartzPair P) {g : G}
    (hg : g ∉ P.openSubgroup) : pairEmbed P f g = 0 := pairEmbed_apply_of_not_mem P f hg

/-- `pairEmbed P` is injective. -/
theorem pairEmbed_injective (P : LieStructuralPair G) : Function.Injective (pairEmbed P) := by
  intro f₁ f₂ hf; refine ElemLieSchwartz.ext fun x ↦ ?_
  obtain ⟨q, hq⟩ := P.modelEquiv.surjective (Multiplicative.ofAdd x)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hval := congrFun hf u.1
  rwa [pairEmbed_apply_of_mem P f₁ u.2, pairEmbed_apply_of_mem P f₂ u.2, hq] at hval

/-- `pairEmbed P f` is invariant under translation by `P.compactSubgroup`. -/
theorem pairEmbed_mul_compact (P : LieStructuralPair G) (f : ElemSchwartzPair P) {u : G}
    (hu : u ∈ P.compactSubgroup) (g : G) : pairEmbed P f (u * g) = pairEmbed P f g := by
  have hu_open : u ∈ P.openSubgroup := P.le hu
  by_cases hg : g ∈ P.openSubgroup
  · have hug : u * g ∈ P.openSubgroup := P.openSubgroup.mul_mem hu_open hg
    rw [pairEmbed_apply_of_mem P f hug, pairEmbed_apply_of_mem P f hg]; congr 3
    rw [show (⟨u * g, hug⟩ : P.openSubgroup) = ⟨u, hu_open⟩ * ⟨g, hg⟩ from rfl,
      QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff
        (N := P.compactSubgroup.subgroupOf P.openSubgroup) (⟨u, hu_open⟩ : P.openSubgroup)).mpr
        hu, one_mul]
  · have hug : u * g ∉ P.openSubgroup := fun hmem ↦
      hg (by simpa using P.openSubgroup.mul_mem (P.openSubgroup.inv_mem hu_open) hmem)
    rw [pairEmbed_apply_of_not_mem P f hug, pairEmbed_apply_of_not_mem P f hg]

/-- `pairEmbed P f` is continuous on `G`. -/
theorem pairEmbed_continuous [IsTopologicalGroup G] (P : LieStructuralPair G)
    (f : ElemSchwartzPair P) : Continuous (pairEmbed P f) := by
  have hcomp : Continuous (fun u : P.openSubgroup ↦ f (P.modelEquiv (QuotientGroup.mk u)).toAdd) :=
    f.continuous.comp (continuous_toAdd.comp
      (P.modelEquiv.continuous.comp QuotientGroup.continuous_mk))
  have hon : ContinuousOn (pairEmbed P f) (P.openSubgroup : Set G) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hcomp.congr fun u ↦ (pairEmbed_apply_of_mem P f u.2).symm)
  have hclosed := P.openSubgroup.isClosed_of_isOpen P.isOpen_openSubgroup
  rw [continuous_iff_continuousAt]; intro g
  by_cases hg : g ∈ P.openSubgroup
  · exact hon.continuousAt (P.isOpen_openSubgroup.mem_nhds hg)
  · exact (continuousAt_const (y := (0 : ℂ))).congr (by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hg] with x hx
      exact (pairEmbed_apply_of_not_mem P f hx).symm)

private lemma sigmaCompact_of_isCompactlyGenerated {H : Type*} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H]
    (hcg : TopologicalGroup.IsCompactlyGenerated H) :
    ∃ S : ℕ → Set H, (∀ n, IsCompact (S n)) ∧ ⋃ n, S n = Set.univ := by
  obtain ⟨K, hK_comp, hK_gen⟩ := hcg
  have hσ : IsSigmaCompact (Subgroup.closure K : Set H) := hK_comp.isSigmaCompact.subgroupClosure
  rw [hK_gen, Subgroup.coe_top] at hσ; exact hσ

/-- Every `pairEmbed P f` has σ-compact support in `G`. -/
theorem pairEmbed_sigmaCompact_support [IsTopologicalGroup G] (P : LieStructuralPair G)
    (f : ElemSchwartzPair P) :
    ∃ S : ℕ → Set G, (∀ n, IsCompact (S n)) ∧ ∀ g, pairEmbed P f g ≠ 0 → g ∈ ⋃ n, S n := by
  obtain ⟨S', hS'_comp, hS'_univ⟩ :=
    sigmaCompact_of_isCompactlyGenerated P.isCompactlyGenerated_openSubgroup
  refine ⟨fun n ↦ (Subtype.val : P.openSubgroup → G) '' S' n,
    fun n ↦ (hS'_comp n).image continuous_subtype_val, fun g hg ↦ ?_⟩
  have hg_mem : g ∈ P.openSubgroup := by
    by_contra hnot; exact hg (pairEmbed_apply_of_not_mem P f hnot)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp
    (show (⟨g, hg_mem⟩ : P.openSubgroup) ∈ ⋃ n, S' n by rw [hS'_univ]; trivial)
  exact Set.mem_iUnion.mpr ⟨n, ⟨⟨g, hg_mem⟩, hn, rfl⟩⟩

/-- Every `pairEmbed P f` is integrable against any Haar measure `μG` on `G`. -/
theorem pairEmbed_integrable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
    (P : LieStructuralPair G) (f : ElemSchwartzPair P) : Integrable (pairEmbed P f) μG := by
  let Γ : OpenSubgroup G := ⟨P.openSubgroup, P.isOpen_openSubgroup⟩
  let k' := P.compactSubgroup.subgroupOf P.openSubgroup
  have : LocallyCompactSpace P.openSubgroup := P.isOpen_openSubgroup.locallyCompactSpace
  have hemb := P.isOpen_openSubgroup.isOpenEmbedding_subtypeVal.measurableEmbedding
  let μΓ : Measure P.openSubgroup := μG.comap (Subtype.val : P.openSubgroup → G)
  have : μΓ.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μG Γ
  have hk'_comp : IsCompact (k' : Set P.openSubgroup) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : P.openSubgroup → G) '' (k' : Set P.openSubgroup) =
        (P.compactSubgroup : Set G) :=
      Set.ext fun g ↦ ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hg ↦ ⟨⟨g, P.le hg⟩, hg, rfl⟩⟩
    exact himg ▸ P.isCompact_compactSubgroup
  have hk'_closed : IsClosed (k' : Set P.openSubgroup) := hk'_comp.isClosed
  have : CompactSpace k' := isCompact_iff_compactSpace.mp hk'_comp
  let μk' : Measure k' := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let _ : MeasurableSpace (P.openSubgroup ⧸ k') := borel (P.openSubgroup ⧸ k')
  have : BorelSpace (P.openSubgroup ⧸ k') := ⟨rfl⟩
  let μW := weilQuotientMeasure hk'_closed μΓ μk'
  have hW := weilQuotientMeasure_spec hk'_closed μΓ μk'
  have : μW.IsHaarMeasure := hW.1
  obtain ⟨S', hS'_comp, hS'_univ⟩ :=
    sigmaCompact_of_isCompactlyGenerated P.isCompactlyGenerated_openSubgroup
  obtain ⟨_, hweil_eq⟩ := hW.lintegral_quotientAverageENNReal_of_sigmaCompact hk'_closed
    ((pairEmbed_continuous P f).comp continuous_subtype_val).norm (fun _ ↦ norm_nonneg _)
    ⟨S', hS'_comp, fun x _ ↦ hS'_univ.symm ▸ trivial⟩
  have havg_eq (q : P.openSubgroup ⧸ k') :
      quotientAverageENNReal μk' (fun x : P.openSubgroup ↦ ENNReal.ofReal ‖pairEmbed P f x.1‖) q =
        ENNReal.ofReal ‖f (P.modelEquiv q).toAdd‖ := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [quotientAverageENNReal_mk]
    have hconst : (fun h : k' ↦ ENNReal.ofReal ‖pairEmbed P f (h.1 * x).1‖) =
        fun _ : k' ↦ ENNReal.ofReal ‖f (P.modelEquiv (QuotientGroup.mk x)).toAdd‖ :=
      funext fun h ↦ by
        have hkm : pairEmbed P f (h.1 * x).1 = pairEmbed P f x.1 :=
          pairEmbed_mul_compact P f h.2 x.1
        rw [hkm, pairEmbed_apply_of_mem P f x.2]
    rw [hconst, lintegral_const, show μk' Set.univ = 1 from Measure.haarMeasure_self, mul_one]
  let _ : MeasurableSpace P.ModelF := borel P.ModelF
  have : BorelSpace P.ModelF := ⟨rfl⟩
  have : BorelSpace (UnitAddTorus (Fin P.modelM) × (Fin P.modelR → ℤ) × P.ModelF) :=
    Prod.borelSpace
  have : BorelSpace (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) := Prod.borelSpace
  let eHomeo : (P.openSubgroup ⧸ k') ≃ₜ ElemLieModel P.modelN P.modelM P.modelR P.ModelF :=
    P.modelEquiv.toHomeomorph.trans
      ⟨⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        continuous_toAdd, continuous_ofAdd⟩
  let μW_model := Measure.map eHomeo μW
  have : IsFiniteMeasureOnCompacts μW_model := ⟨fun K hK ↦ by
    rw [Measure.map_apply eHomeo.continuous.measurable hK.isClosed.measurableSet]
    exact (eHomeo.isCompact_preimage.mpr hK).measure_lt_top⟩
  have : μW_model.IsAddLeftInvariant := ⟨fun y ↦ by
    have hcomm : (y + ·) ∘ eHomeo = eHomeo ∘ (eHomeo.symm y * ·) := funext fun q ↦ by
      have hq₀ : P.modelEquiv (eHomeo.symm y) = Multiplicative.ofAdd y := by simp [eHomeo]
      change y + (P.modelEquiv q).toAdd = (P.modelEquiv (eHomeo.symm y * q)).toAdd
      rw [map_mul, hq₀, toAdd_mul, toAdd_ofAdd]
    rw [Measure.map_map (continuous_const_add y).measurable eHomeo.continuous.measurable, hcomm,
      ← Measure.map_map eHomeo.continuous.measurable
        (continuous_const_mul (eHomeo.symm y)).measurable, map_mul_left_eq_self]⟩
  let μ₀ := elemHaarMeasure P.modelN P.modelM P.modelR P.ModelF
  have hc : μW_model = Measure.addHaarScalarFactor μW_model μ₀ • μ₀ :=
    Measure.isAddLeftInvariant_eq_smul μW_model μ₀
  refine ⟨(pairEmbed_continuous P f).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hset : ∫⁻ z : G, ‖pairEmbed P f z‖ₑ ∂μG =
      ∫⁻ z in (P.openSubgroup : Set G), ‖pairEmbed P f z‖ₑ ∂μG := by
    rw [← lintegral_indicator P.isOpen_openSubgroup.measurableSet]
    exact lintegral_congr fun z ↦ by
      by_cases hz : z ∈ P.openSubgroup
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, pairEmbed_apply_of_not_mem P f hz, eNorm_zero]
  have hcomap : ∫⁻ z in (P.openSubgroup : Set G), ‖pairEmbed P f z‖ₑ ∂μG =
      ∫⁻ x : P.openSubgroup, ‖pairEmbed P f x.1‖ₑ ∂μΓ := by
    rw [show μG.restrict (P.openSubgroup : Set G) = Measure.map Subtype.val μΓ from
      (map_comap_subtype_coe P.isOpen_openSubgroup.measurableSet μG).symm]
    exact hemb.lintegral_map (fun z ↦ ‖pairEmbed P f z‖ₑ)
  have hfin_gam : ∫⁻ x : P.openSubgroup, ENNReal.ofReal ‖pairEmbed P f x.1‖ ∂μΓ < (⊤ : ℝ≥0∞) := by
    change ∫⁻ g : P.openSubgroup, ENNReal.ofReal ‖((pairEmbed P f) ∘ Subtype.val) g‖ ∂μΓ <
      (⊤ : ℝ≥0∞)
    rw [← hweil_eq]
    simp_rw [Function.comp_apply, havg_eq]
    have hmap_int : ∫⁻ q : P.openSubgroup ⧸ k', ENNReal.ofReal ‖f (eHomeo q)‖ ∂μW =
        ∫⁻ y, ENNReal.ofReal ‖f y‖ ∂μW_model :=
      (lintegral_map (f := fun y ↦ ENNReal.ofReal ‖f y‖)
        (ENNReal.continuous_ofReal.measurable.comp f.continuous.norm.measurable)
        eHomeo.continuous.measurable).symm
    change ∫⁻ q : P.openSubgroup ⧸ k', ENNReal.ofReal ‖f (eHomeo q)‖ ∂μW < (⊤ : ℝ≥0∞)
    rw [hmap_int, hc, lintegral_smul_measure,
      show (fun y ↦ ENNReal.ofReal ‖f y‖) = fun y ↦ ‖f y‖ₑ from funext fun y ↦ ofReal_norm (f y)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top f.integrable.hasFiniteIntegral
  rw [hset, hcomap]; simpa only [ofReal_norm] using hfin_gam

end PairEmbed

/-! ### 3. Transition maps between structural pairs -/

section Transitions

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def continuousAddMonoidHomOfMul {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [AddCommGroup H₂] [TopologicalSpace H₂]
    (f : Multiplicative H₁ →* Multiplicative H₂) (hf : Continuous f) : H₁ →ₜ+ H₂ where
  toFun x := (f (Multiplicative.ofAdd x)).toAdd
  map_zero' := by simp
  map_add' x y := by simp [ofAdd_add, map_mul, toAdd_mul]
  continuous_toFun := continuous_toAdd.comp (hf.comp continuous_ofAdd)

@[simp]
private lemma continuousAddMonoidHomOfMul_apply {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [AddCommGroup H₂] [TopologicalSpace H₂]
    (f : Multiplicative H₁ →* Multiplicative H₂) (hf : Continuous f) (x : H₁) :
    continuousAddMonoidHomOfMul f hf x = (f (Multiplicative.ofAdd x)).toAdd := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private noncomputable def quotientSubgroupInclHom {k Γ₁ Γ₂ : Subgroup G} (hΓ : Γ₁ ≤ Γ₂) :
    (Γ₁ ⧸ k.subgroupOf Γ₁) →* (Γ₂ ⧸ k.subgroupOf Γ₂) :=
  QuotientGroup.lift (k.subgroupOf Γ₁)
    ((QuotientGroup.mk' (k.subgroupOf Γ₂)).comp (Subgroup.inclusion hΓ))
    fun x hx ↦ (QuotientGroup.eq_one_iff (Subgroup.inclusion hΓ x)).mpr hx

omit [IsTopologicalGroup G] in
private lemma continuous_quotientSubgroupInclHom {k Γ₁ Γ₂ : Subgroup G} (hΓ : Γ₁ ≤ Γ₂) :
    Continuous (quotientSubgroupInclHom (k := k) hΓ) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _))

private lemma isOpenMap_quotientSubgroupInclHom {k Γ₁ Γ₂ : Subgroup G}
    (hΓ₁_open : IsOpen (Γ₁ : Set G)) (hΓ : Γ₁ ≤ Γ₂) :
    IsOpenMap (quotientSubgroupInclHom (k := k) hΓ) := fun U hU ↦ by
  let W : Set Γ₁ := QuotientGroup.mk ⁻¹' U
  have hW_G_open : IsOpen ((Subtype.val : Γ₁ → G) '' W) :=
    hΓ₁_open.isOpenMap_subtype_val W (hU.preimage QuotientGroup.continuous_mk)
  let V : Set Γ₂ := (Subtype.val : Γ₂ → G) ⁻¹' ((Subtype.val : Γ₁ → G) '' W)
  have heq : quotientSubgroupInclHom (k := k) hΓ '' U = QuotientGroup.mk '' V := by
    ext q; constructor
    · rintro ⟨z, hzU, rfl⟩; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      exact ⟨Subgroup.inclusion hΓ x, ⟨x, hzU, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hxW, hyx⟩, rfl⟩; refine ⟨QuotientGroup.mk x, hxW, ?_⟩
      change QuotientGroup.mk (Subgroup.inclusion hΓ x) = QuotientGroup.mk y
      congr 1; exact Subtype.ext hyx
  rw [heq]; exact QuotientGroup.isOpenMap_coe _ (hW_G_open.preimage continuous_subtype_val)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma injective_quotientSubgroupInclHom {k Γ₁ Γ₂ : Subgroup G} (hΓ : Γ₁ ≤ Γ₂) :
    Function.Injective (quotientSubgroupInclHom (k := k) hΓ) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro z hz; rw [MonoidHom.mem_ker] at hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  change QuotientGroup.mk (Subgroup.inclusion hΓ x) = 1 at hz
  rw [QuotientGroup.eq_one_iff] at hz; exact (QuotientGroup.eq_one_iff x).mpr hz

/-- Intermediate structural pair `(P₂.compactSubgroup, P₁.openSubgroup)` for `P₁ ≤ P₂`. -/
@[expose] def LieStructuralPair.mid {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    LieStructuralPair G where
  compactSubgroup := P₂.compactSubgroup
  openSubgroup := P₁.openSubgroup
  isCompact_compactSubgroup := P₂.isCompact_compactSubgroup
  isOpen_openSubgroup := P₁.isOpen_openSubgroup
  isCompactlyGenerated_openSubgroup := P₁.isCompactlyGenerated_openSubgroup
  le := h.2.trans P₁.le
  isFiniteDimRealLieGroup_quotient := by
    let i_mid := quotientSubgroupInclHom (k := P₂.compactSubgroup) h.1
    have hi_open := isOpenMap_quotientSubgroupInclHom (k := P₂.compactSubgroup)
      P₁.isOpen_openSubgroup h.1
    have hi_inj := injective_quotientSubgroupInclHom (k := P₂.compactSubgroup) h.1
    have hrange_open : IsOpen (i_mid.range :
        Set (P₂.openSubgroup ⧸ P₂.compactSubgroup.subgroupOf P₂.openSubgroup)) := by
      have heq : (i_mid.range : Set _) = i_mid '' Set.univ := by ext; simp
      exact heq ▸ hi_open _ isOpen_univ
    let U : OpenSubgroup (P₂.openSubgroup ⧸ P₂.compactSubgroup.subgroupOf P₂.openSubgroup) :=
      ⟨i_mid.range, hrange_open⟩
    let i_bij : (P₁.openSubgroup ⧸ P₂.compactSubgroup.subgroupOf P₁.openSubgroup) ≃* U :=
      MulEquiv.ofBijective i_mid.rangeRestrict ⟨fun _ _ hab ↦ hi_inj (congrArg Subtype.val hab),
        i_mid.rangeRestrict_surjective⟩
    have hi_bij_open : IsOpenMap i_bij := fun s hs ↦ by
      have heq : i_bij '' s = (Subtype.val : U → _) ⁻¹' (i_mid '' s) := by
        ext ⟨_, _⟩; exact ⟨by rintro ⟨a, ha, ha_eq⟩; exact ⟨a, ha, congrArg Subtype.val ha_eq⟩,
          by rintro ⟨a, ha, h'⟩; exact ⟨a, ha, Subtype.ext h'⟩⟩
      rw [heq]; exact (hi_open s hs).preimage continuous_subtype_val
    let hHomeo := (IsHomeomorph.mk
      ((continuous_quotientSubgroupInclHom (k := P₂.compactSubgroup) h.1).subtype_mk _)
      hi_bij_open i_bij.bijective).homeomorph i_bij
    exact (P₂.isFiniteDimRealLieGroup_quotient.openSubgroup U).of_continuousMulEquiv
      { toMulEquiv := i_bij, continuous_toFun := hHomeo.continuous,
        continuous_invFun := hHomeo.symm.continuous }

@[simp]
theorem LieStructuralPair.mid_compactSubgroup {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    (LieStructuralPair.mid h).compactSubgroup = P₂.compactSubgroup := rfl

@[simp]
theorem LieStructuralPair.mid_openSubgroup {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    (LieStructuralPair.mid h).openSubgroup = P₁.openSubgroup := rfl

private noncomputable def midProjGrp {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    ((LieStructuralPair.mid h).openSubgroup ⧸
      (LieStructuralPair.mid h).compactSubgroup.subgroupOf
        (LieStructuralPair.mid h).openSubgroup) →*
    (P₁.openSubgroup ⧸ P₁.compactSubgroup.subgroupOf P₁.openSubgroup) :=
  let Pmid := LieStructuralPair.mid h
  QuotientGroup.lift (Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup)
    (QuotientGroup.mk' (P₁.compactSubgroup.subgroupOf P₁.openSubgroup))
    fun x hx ↦ (QuotientGroup.eq_one_iff (N := P₁.compactSubgroup.subgroupOf P₁.openSubgroup)
      (⟨x.1, x.2⟩ : P₁.openSubgroup)).mpr (h.2 hx)

private noncomputable def midInclGrp {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    ((LieStructuralPair.mid h).openSubgroup ⧸
      (LieStructuralPair.mid h).compactSubgroup.subgroupOf
        (LieStructuralPair.mid h).openSubgroup) →*
    (P₂.openSubgroup ⧸ P₂.compactSubgroup.subgroupOf P₂.openSubgroup) :=
  quotientSubgroupInclHom (k := P₂.compactSubgroup) h.1

private def transitionPullHom {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    ElemLieModel (LieStructuralPair.mid h).modelN (LieStructuralPair.mid h).modelM
      (LieStructuralPair.mid h).modelR (LieStructuralPair.mid h).ModelF →ₜ+
    ElemLieModel P₁.modelN P₁.modelM P₁.modelR P₁.ModelF :=
  let Pmid := LieStructuralPair.mid h
  let f : (Pmid.openSubgroup ⧸ Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup) →*
      (P₁.openSubgroup ⧸ P₁.compactSubgroup.subgroupOf P₁.openSubgroup) := midProjGrp h
  let hf : Continuous f :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
  continuousAddMonoidHomOfMul
    (P₁.modelEquiv.toMulEquiv.toMonoidHom.comp
      (f.comp Pmid.modelEquiv.symm.toMulEquiv.toMonoidHom))
    (P₁.modelEquiv.continuous.comp (hf.comp Pmid.modelEquiv.symm.continuous))

private def transitionInclHom {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    ElemLieModel (LieStructuralPair.mid h).modelN (LieStructuralPair.mid h).modelM
      (LieStructuralPair.mid h).modelR (LieStructuralPair.mid h).ModelF →ₜ+
    ElemLieModel P₂.modelN P₂.modelM P₂.modelR P₂.ModelF :=
  let Pmid := LieStructuralPair.mid h
  let f : (Pmid.openSubgroup ⧸ Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup) →*
      (P₂.openSubgroup ⧸ P₂.compactSubgroup.subgroupOf P₂.openSubgroup) := midInclGrp h
  let hf : Continuous f := continuous_quotientSubgroupInclHom (k := P₂.compactSubgroup) h.1
  continuousAddMonoidHomOfMul
    (P₂.modelEquiv.toMulEquiv.toMonoidHom.comp
      (f.comp Pmid.modelEquiv.symm.toMulEquiv.toMonoidHom))
    (P₂.modelEquiv.continuous.comp (hf.comp Pmid.modelEquiv.symm.continuous))

private lemma transitionPullHom_props {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    IsOpenMap (transitionPullHom h) ∧ Function.Surjective (transitionPullHom h) ∧
      IsCompact ((transitionPullHom h).toAddMonoidHom.ker :
        Set (ElemLieModel (LieStructuralPair.mid h).modelN (LieStructuralPair.mid h).modelM
          (LieStructuralPair.mid h).modelR (LieStructuralPair.mid h).ModelF)) := by
  let Pmid := LieStructuralPair.mid h
  have hq_open : IsOpenMap (midProjGrp h) := fun U hU ↦ by
    have heq : midProjGrp h '' U =
        QuotientGroup.mk ''
          ((QuotientGroup.mk : Pmid.openSubgroup →
              Pmid.openSubgroup ⧸ Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup) ⁻¹' U) := by
      ext z; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      constructor
      · rintro ⟨a, haU, ha⟩; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a; exact ⟨y, haU, ha⟩
      · rintro ⟨y, hy, hyx⟩; exact ⟨QuotientGroup.mk y, hy, hyx⟩
    rw [heq]; exact @QuotientGroup.isOpenMap_coe P₁.openSubgroup _ _ _
      (P₁.compactSubgroup.subgroupOf P₁.openSubgroup) _ (hU.preimage QuotientGroup.continuous_mk)
  have hq_surj : Function.Surjective (midProjGrp h) := fun z ↦
    let ⟨x, hx⟩ := QuotientGroup.mk_surjective z
    ⟨QuotientGroup.mk (s := Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup) x, hx ▸ rfl⟩
  refine ⟨isOpenMap_toAdd.comp (P₁.modelEquiv.toHomeomorph.isOpenMap.comp
      (hq_open.comp (Pmid.modelEquiv.symm.toHomeomorph.isOpenMap.comp isOpenMap_ofAdd))),
    Multiplicative.toAdd.surjective.comp (P₁.modelEquiv.surjective.comp
      (hq_surj.comp (Pmid.modelEquiv.symm.surjective.comp Multiplicative.ofAdd.surjective))), ?_⟩
  let K_mid : Set Pmid.openSubgroup :=
    (Subtype.val : Pmid.openSubgroup → G) ⁻¹' (P₁.compactSubgroup : Set G)
  have hK_mid_comp : IsCompact K_mid := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : Pmid.openSubgroup → G) '' K_mid = (P₁.compactSubgroup : Set G) := by
      ext g; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hg ↦ ⟨⟨g, P₁.le hg⟩, hg, rfl⟩⟩
    exact himg ▸ P₁.isCompact_compactSubgroup
  have heq_ker : ((transitionPullHom h).toAddMonoidHom.ker : Set _) =
      (fun x : Pmid.openSubgroup ↦ (Pmid.modelEquiv (QuotientGroup.mk x)).toAdd) '' K_mid := by
    ext z; obtain ⟨w, hw⟩ := Pmid.modelEquiv.surjective (Multiplicative.ofAdd z)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
    rw [show z = (Pmid.modelEquiv (QuotientGroup.mk x)).toAdd by rw [hw]; rfl]
    have hval (u : Pmid.openSubgroup) :
        (transitionPullHom h)
            (Pmid.modelEquiv (QuotientGroup.mk (s := Pmid.compactSubgroup.subgroupOf
              Pmid.openSubgroup) u)).toAdd =
          (P₁.modelEquiv (midProjGrp h (QuotientGroup.mk u))).toAdd := by
      change (P₁.modelEquiv (midProjGrp h (Pmid.modelEquiv.symm
        (Multiplicative.ofAdd (Pmid.modelEquiv (QuotientGroup.mk u)).toAdd)))).toAdd = _
      rw [ofAdd_toAdd, Pmid.modelEquiv.symm_apply_apply]
    constructor
    · intro hker; rw [SetLike.mem_coe, AddMonoidHom.mem_ker] at hker
      have h0 : (P₁.modelEquiv (midProjGrp h (QuotientGroup.mk x))).toAdd = 0 :=
        (hval x).symm.trans hker
      have hx1 : QuotientGroup.mk (s := P₁.compactSubgroup.subgroupOf P₁.openSubgroup)
          (⟨x.1, x.2⟩ : P₁.openSubgroup) = 1 :=
        P₁.modelEquiv.injective ((Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)).trans
          (map_one _).symm)
      exact ⟨x, (QuotientGroup.eq_one_iff (N := P₁.compactSubgroup.subgroupOf P₁.openSubgroup)
        (⟨x.1, x.2⟩ : P₁.openSubgroup)).mp hx1, rfl⟩
    · rintro ⟨y, hy, hyx⟩; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      have hyx' : QuotientGroup.mk (s := Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup) y =
          QuotientGroup.mk (s := Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup) x :=
        Pmid.modelEquiv.injective (Multiplicative.toAdd.injective hyx)
      have hq1 : midProjGrp h (QuotientGroup.mk (s := Pmid.compactSubgroup.subgroupOf
          Pmid.openSubgroup) x) = 1 := by
        rw [← hyx']
        exact (QuotientGroup.eq_one_iff (N := P₁.compactSubgroup.subgroupOf P₁.openSubgroup)
          (⟨y.1, y.2⟩ : P₁.openSubgroup)).mpr hy
      change (transitionPullHom h) (Pmid.modelEquiv (QuotientGroup.mk x)).toAdd = 0
      rw [hval x, hq1, map_one]; rfl
  rw [heq_ker]; exact hK_mid_comp.image
    (continuous_toAdd.comp (Pmid.modelEquiv.continuous.comp QuotientGroup.continuous_mk))

private lemma transitionInclHom_props {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    IsOpenMap (transitionInclHom h) ∧ Function.Injective (transitionInclHom h) :=
  ⟨isOpenMap_toAdd.comp (P₂.modelEquiv.toHomeomorph.isOpenMap.comp
      ((isOpenMap_quotientSubgroupInclHom (k := P₂.compactSubgroup) P₁.isOpen_openSubgroup h.1).comp
        ((LieStructuralPair.mid h).modelEquiv.symm.toHomeomorph.isOpenMap.comp isOpenMap_ofAdd))),
    Multiplicative.toAdd.injective.comp (P₂.modelEquiv.injective.comp
      ((injective_quotientSubgroupInclHom (k := P₂.compactSubgroup) h.1).comp
        ((LieStructuralPair.mid h).modelEquiv.symm.injective.comp Multiplicative.ofAdd.injective)))⟩

/-- Continuous `ℂ`-linear transition map `ElemSchwartzPair P₁ →L[ℂ] ElemSchwartzPair P₂`
associated with an order relation `P₁ ≤ P₂`. -/
def pairTransitionCLM {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂) :
    ElemSchwartzPair P₁ →L[ℂ] ElemSchwartzPair P₂ :=
  (elemSchwartzExtendByZeroCLM (transitionInclHom h) (transitionInclHom_props h).1
      (transitionInclHom_props h).2).comp
    (elemSchwartzPullbackCLM (transitionPullHom h) (transitionPullHom_props h).1
      (transitionPullHom_props h).2.1 (transitionPullHom_props h).2.2)

@[simp]
theorem pairTransitionCLM_apply_pairEmbed {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂)
    (f : ElemSchwartzPair P₁) :
    pairEmbed P₂ (pairTransitionCLM h f) = pairEmbed P₁ f := by
  ext g; let Pmid := LieStructuralPair.mid h
  have h_incl (u : Pmid.openSubgroup) :
      transitionInclHom h (Pmid.modelEquiv (QuotientGroup.mk
          (s := Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup) u)).toAdd =
        (P₂.modelEquiv (QuotientGroup.mk ⟨u.1, h.1 u.2⟩)).toAdd := by
    change (P₂.modelEquiv (midInclGrp h (Pmid.modelEquiv.symm
      (Multiplicative.ofAdd (Pmid.modelEquiv (QuotientGroup.mk u)).toAdd)))).toAdd = _
    rw [ofAdd_toAdd, Pmid.modelEquiv.symm_apply_apply]; rfl
  have h_pull (u : Pmid.openSubgroup) :
      transitionPullHom h (Pmid.modelEquiv (QuotientGroup.mk
          (s := Pmid.compactSubgroup.subgroupOf Pmid.openSubgroup) u)).toAdd =
        (P₁.modelEquiv (QuotientGroup.mk (s := P₁.compactSubgroup.subgroupOf P₁.openSubgroup)
          ⟨u.1, u.2⟩)).toAdd := by
    change (P₁.modelEquiv (midProjGrp h (Pmid.modelEquiv.symm
      (Multiplicative.ofAdd (Pmid.modelEquiv (QuotientGroup.mk u)).toAdd)))).toAdd = _
    rw [ofAdd_toAdd, Pmid.modelEquiv.symm_apply_apply]; rfl
  by_cases hg₁ : g ∈ P₁.openSubgroup
  · have hg₂ : g ∈ P₂.openSubgroup := h.1 hg₁
    rw [pairEmbed_apply_of_mem P₂ _ hg₂, pairEmbed_apply_of_mem P₁ _ hg₁]
    dsimp only [pairTransitionCLM, ContinuousLinearMap.comp_apply]
    rw [← h_incl ⟨g, hg₁⟩, elemSchwartzExtendByZeroCLM_apply_map, elemSchwartzPullbackCLM_apply,
      h_pull ⟨g, hg₁⟩]
  · rw [pairEmbed_apply_of_not_mem P₁ _ hg₁]
    by_cases hg₂ : g ∈ P₂.openSubgroup
    · rw [pairEmbed_apply_of_mem P₂ _ hg₂]
      dsimp only [pairTransitionCLM, ContinuousLinearMap.comp_apply]
      refine elemSchwartzExtendByZeroCLM_apply_not_mem _ _ _ _ ?_
      rintro ⟨x_mid, hx⟩
      obtain ⟨w, hw⟩ := Pmid.modelEquiv.surjective (Multiplicative.ofAdd x_mid)
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w
      have hx' : (P₂.modelEquiv (QuotientGroup.mk ⟨u.1, h.1 u.2⟩)).toAdd =
          (P₂.modelEquiv (QuotientGroup.mk ⟨g, hg₂⟩)).toAdd := by
        rw [← h_incl u, show (Pmid.modelEquiv (QuotientGroup.mk u)).toAdd = x_mid by rw [hw]; rfl,
          hx]
      have hmem_k2 : (⟨u.1, h.1 u.2⟩ : P₂.openSubgroup)⁻¹ * ⟨g, hg₂⟩ ∈
          P₂.compactSubgroup.subgroupOf P₂.openSubgroup :=
        QuotientGroup.eq.mp (P₂.modelEquiv.injective (Multiplicative.toAdd.injective hx'))
      exact hg₁ (by simpa using P₁.openSubgroup.mul_mem u.2 (P₁.le (h.2 hmem_k2)))
    · exact pairEmbed_apply_of_not_mem P₂ _ hg₂

@[simp]
theorem pairTransitionCLM_refl (P : LieStructuralPair G) (f : ElemSchwartzPair P) :
    pairTransitionCLM (le_rfl : P ≤ P) f = f :=
  pairEmbed_injective P (pairTransitionCLM_apply_pairEmbed le_rfl f)

theorem pairTransitionCLM_trans {P₁ P₂ P₃ : LieStructuralPair G} (h₁ : P₁ ≤ P₂) (h₂ : P₂ ≤ P₃)
    (f : ElemSchwartzPair P₁) :
    pairTransitionCLM (h₁.trans h₂) f = pairTransitionCLM h₂ (pairTransitionCLM h₁ f) := by
  apply pairEmbed_injective P₃
  rw [pairTransitionCLM_apply_pairEmbed, pairTransitionCLM_apply_pairEmbed,
    pairTransitionCLM_apply_pairEmbed]

end Transitions

end SchwartzBruhat
