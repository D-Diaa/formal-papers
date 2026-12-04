module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GaussLocalization
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GaussValuation
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
public import PaperLib.AlgebraicGeometry.WeilDivisor.FinitePushforward

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BlowupComposition
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.RamificationInertia.Inertia
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Fiber Multiplicity Degree Formula over a Valuation Ring

This module proves the scheme-theoretic fiber-multiplicity degree identity
(`sum_fiberMultiplicity_mul_residueDegree_eq_degree_mul`) needed for Gubler's projection formula:
for a proper morphism `ψ : 𝒴 ⟶ 𝒳` between integral proper flat models of proper `K`-varieties
`Y ⟶ X` of equal dimension `d`, and any top-dimensional special-fiber point `ξ ∈ 𝒳_s`,
```
  ∑ η ∈ ψ⁻¹(ξ), mult(η) · [κ(η) : κ(ξ)] = deg(φ) · mult(ξ).
```
The proof combines:
1. A transcendence-basis polynomial chart `α : V ⟶ Spec (K°[T₁,…,T_d])` at `ξ`
   (`GraphCompactification.exists_affine_chart_mvPolynomial`) and its dense projective closure `P`
   (`TauCeti.nonempty_denseCompactification_of_isAffine`).
2. Unified graph compactification (`graph_of_open_and_map`) producing integral proper models `Γ_𝒳`
   over `𝒳 ×_{K°} P` and `Γ_𝒴` over `𝒴 ×_𝒳 Γ_𝒳`, isomorphic to `𝒳` over `V` and to `𝒴` over
   `ψ⁻¹(V)`.
3. Zariski's Main Theorem (`exists_isFinite_morphismRestrict_of_finite_preimage_singleton`) over
   the Gauss point `η_P ∈ P`, shrunk to a basic open `D(g)` with `g ∉ gaussPrimeIdeal K° d`.
4. The away-localization ramification-inertia degree identity
   (`GaussLocalization.sum_length_mul_inertiaDeg_away_gauss`).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.GaussValuation AlgebraicGeometry.GaussLocalization
open AlgebraicGeometry.GraphCompactification
open scoped BigOperators

universe u

namespace AlgebraicGeometry.FiberMultiplicity

/-! ### Part 1: Finite Restriction, Open-Immersion Transcendence, and Unified Graph Construction -/

private lemma isFinite_morphismRestrict_of_le {Z W : Scheme.{u}} (f : Z ⟶ W)
    {U U₁ : W.Opens} (hle : U ≤ U₁) [IsFinite (f ∣_ U₁)] :
    IsFinite (f ∣_ U) := by
  let V : U₁.toScheme.Opens := U₁.ι ⁻¹ᵁ U
  have hVeq : U₁.ι ''ᵁ V = U := by
    apply Opens.ext
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
      exact hmem
    · intro hy
      exact ⟨⟨y, hle hy⟩, hy, rfl⟩
  have h1 : IsFinite ((f ∣_ U₁) ∣_ V) := inferInstance
  let e : Arrow.mk ((f ∣_ U₁) ∣_ V) ≅ Arrow.mk (f ∣_ U) :=
    morphismRestrictRestrict f U₁ V ≪≫ morphismRestrictEq f hVeq
  exact (MorphismProperty.arrow_mk_iso_iff @IsFinite e).mp h1

private lemma finite_ringHom_of_iso_comp_iso {R₁ R₂ S₁ S₂ : CommRingCat.{u}}
    (e₁ : R₁ ≅ R₂) (e₂ : S₁ ≅ S₂) (g : R₂ ⟶ S₁) (hg : g.hom.Finite) :
    (e₁.hom ≫ g ≫ e₂.hom).hom.Finite := by
  have he₁ : e₁.hom.hom.Finite :=
    RingHom.Finite.of_surjective _ e₁.commRingCatIsoToRingEquiv.surjective
  have he₂ : e₂.hom.hom.Finite :=
    RingHom.Finite.of_surjective _ e₂.commRingCatIsoToRingEquiv.surjective
  exact (he₂.comp hg).comp he₁

private lemma isFinite_app_of_isFinite_restrict {Z W : Scheme.{u}} (f : Z ⟶ W)
    {U : W.Opens} (hU : IsAffineOpen U) [IsFinite (f ∣_ U)] :
    IsAffineOpen (f ⁻¹ᵁ U) ∧ (f.app U).hom.Finite := by
  have _ : IsAffine U.toScheme := hU
  have hAff : IsAffine (f ⁻¹ᵁ U).toScheme := isAffine_of_isAffineHom (f ∣_ U)
  have htop : (f ∣_ U).appTop.hom.Finite := (f ∣_ U).finite_appTop
  have h1 : ((f ∣_ U).appTop : Γ(U.toScheme, ⊤) ⟶ Γ((f ⁻¹ᵁ U).toScheme, ⊤)) =
      U.topIso.hom ≫ f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ (f ⁻¹ᵁ U).topIso.inv := by
    have h := f.resLE_app_top (U := U) (V := f ⁻¹ᵁ U) le_rfl
    have heq : f.resLE U (f ⁻¹ᵁ U) le_rfl = f ∣_ U := f.resLE_eq_morphismRestrict
    have hcongr : ∀ {g₁ g₂ : (f ⁻¹ᵁ U).toScheme ⟶ U.toScheme}, g₁ = g₂ →
        g₁.appTop = g₂.appTop := by rintro g _ rfl; rfl
    exact (hcongr heq).symm.trans h
  have hfac : U.topIso.inv ≫ (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = f.app U := by
    rw [h1, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp, ← f.app_eq_appLE]
  refine ⟨hAff, ?_⟩
  rw [← hfac]
  exact finite_ringHom_of_iso_comp_iso U.topIso.symm (f ⁻¹ᵁ U).topIso (f ∣_ U).appTop htop

private lemma trdeg_le_of_isIso_residueFieldMap (K : Type u) [NormedField K] [IsUltrametricDist K]
    {Z W : Scheme.{u}}
    [Scheme.Over Z (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over W (Spec (.of (NormedField.valuationSubring K)))]
    (f : Z ⟶ W)
    (hf_over : f ≫ (W ↘ Spec (.of (NormedField.valuationSubring K))) =
      Z ↘ Spec (.of (NormedField.valuationSubring K)))
    {z : Z} [IsIso (f.residueFieldMap z)]
    (hz : (Z ↘ Spec (.of (NormedField.valuationSubring K))) z =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hw : (W ↘ Spec (.of (NormedField.valuationSubring K))) (f z) =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    (let _ := (specialFiberResidueFieldHom K Z hz).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (Z.residueField z)) ≤
    (let _ := (specialFiberResidueFieldHom K W hw).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (W.residueField (f z))) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : Algebra κ (W.residueField (f z)) := (specialFiberResidueFieldHom K W hw).toAlgebra
  let _ : Algebra κ (Z.residueField z) := (specialFiberResidueFieldHom K Z hz).toAlgebra
  let e : W.residueField (f z) ≃+* Z.residueField z :=
    (asIso (f.residueFieldMap z)).commRingCatIsoToRingEquiv
  have hcomm_fwd : ∀ a : κ,
      e (algebraMap κ (W.residueField (f z)) a) = algebraMap κ (Z.residueField z) a := fun a ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    change (f.residueFieldMap z).hom
        (specialFiberResidueFieldHom K W hw (IsLocalRing.residue R c)) =
      specialFiberResidueFieldHom K Z hz (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue, specialFiberResidueFieldHom_residue]
    have _ : f.IsOver (Spec (.of R)) :=
      (Scheme.Hom.isOver_iff (f := f) (S := Spec (.of R))).mpr hf_over
    exact Scheme.Hom.residueFieldMap_algebraMap R f z c
  have hcomm_inv : ∀ a : κ,
      e.symm (algebraMap κ (Z.residueField z) a) = algebraMap κ (W.residueField (f z)) a :=
    fun a ↦ by rw [← hcomm_fwd a, e.symm_apply_apply]
  let φ : Z.residueField z →ₐ[κ] W.residueField (f z) :=
    { toRingHom := e.symm.toRingHom
      commutes' := hcomm_inv }
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (Z.residueField z)
  have hind : AlgebraicIndependent κ (φ ∘ ((↑) : s → Z.residueField z)) := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    have hcomp : MvPolynomial.aeval (φ ∘ ((↑) : s → Z.residueField z)) Q =
        φ (MvPolynomial.aeval ((↑) : s → Z.residueField z) Q) :=
      (MvPolynomial.comp_aeval_apply ((↑) : s → Z.residueField z) φ Q).symm
    rw [hcomp] at hQ
    exact (algebraicIndependent_iff.mp hs.1) Q
      ((map_eq_zero_iff φ.toRingHom φ.toRingHom.injective).mp hQ)
  rw [← hs.cardinalMk_eq_trdeg]
  exact hind.cardinalMk_le_trdeg

private lemma isDominant_lift_of_openImmersion {X Y : Scheme.{u}} (U : Y.Opens)
    (f : X ⟶ Y) [IsDominant f] (hsub : Set.range f ⊆ Set.range U.ι) :
    IsDominant (IsOpenImmersion.lift U.ι f hsub) := by
  let s : X ⟶ U.toScheme := IsOpenImmersion.lift U.ι f hsub
  have hfac : s ≫ U.ι = f := IsOpenImmersion.lift_fac U.ι f hsub
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range]
  ext u
  simp only [Set.mem_univ, iff_true]
  rw [mem_closure_iff]
  intro W hW huW
  have hUW : IsOpen (U.ι '' W) := U.isOpenEmbedding'.isOpenMap W hW
  have hne : (U.ι '' W).Nonempty := ⟨U.ι u, u, huW, rfl⟩
  obtain ⟨y, hyW, ⟨x, rfl⟩⟩ := f.denseRange.inter_open_nonempty (U.ι '' W) hUW hne
  obtain ⟨v, hvW, hvu⟩ := hyW
  have hval : U.ι (s x) = U.ι v := by
    rw [← Scheme.Hom.comp_apply, hfac, hvu]
  have hsv : s x = v := U.isOpenEmbedding'.injective hval
  exact ⟨s x, hsv ▸ hvW, x, rfl⟩

/-- Unified graph compactification over a compact nonempty open `V ⊆ A`: given `β : V ⟶ B`
compatible with `pA : A ⟶ C` and proper `pB : B ⟶ C`, the schematic closure `Γ` of the graph in
`A ×_C B` is integral, projects properly to `A` via `q₁` (with `q₁ ∣_ V` an isomorphism, dominant,
and inducing an iso on function fields), and uniquely lifts points over `V`. -/
private theorem graph_of_open_and_map {A B C : Scheme.{u}}
    [IsIntegral A] (pA : A ⟶ C) (pB : B ⟶ C) [IsProper pB]
    [QuasiSeparatedSpace ↥(pullback pA pB)]
    (V : A.Opens) [Nonempty V] [CompactSpace V.toScheme]
    (β : V.toScheme ⟶ B) (hsq : V.ι ≫ pA = β ≫ pB) :
    ∃ (Γ : Scheme.{u}) (_ : IsIntegral Γ) (i : V.toScheme ⟶ Γ)
      (q₁ : Γ ⟶ A) (q₂ : Γ ⟶ B),
      IsProper q₁ ∧ (IsProper pA → IsProper q₂) ∧
      q₁ ≫ pA = q₂ ≫ pB ∧ i ≫ q₁ = V.ι ∧ i ≫ q₂ = β ∧
      IsIso (q₁ ∣_ V) ∧ IsDominant q₁ ∧
      (∀ [IsDominant q₁], IsIso q₁.functionFieldMap) ∧
      (∀ z : Γ, (hz : q₁ z ∈ V) → z = i ⟨q₁ z, hz⟩) := by
  let g : V.toScheme ⟶ pullback pA pB := pullback.lift V.ι β hsq
  have hg_fst : g ≫ pullback.fst pA pB = V.ι := pullback.lift_fst V.ι β hsq
  have hg_snd : g ≫ pullback.snd pA pB = β := pullback.lift_snd V.ι β hsq
  have _ : QuasiCompact g := inferInstance
  have _ : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have _ : QuasiCompact g.toImage := by
    have : QuasiCompact (g.toImage ≫ g.imageι) := by rw [g.toImage_imageι]; infer_instance
    exact QuasiCompact.of_comp g.toImage g.imageι
  let Γ : Scheme.{u} := g.image
  have hIntΓ : IsIntegral Γ := isIntegral_of_isSchemeTheoreticallyDominant g.toImage
  let i : V.toScheme ⟶ Γ := g.toImage
  let q₁ : Γ ⟶ A := g.imageι ≫ pullback.fst pA pB
  let q₂ : Γ ⟶ B := g.imageι ≫ pullback.snd pA pB
  have hq₁_prop : IsProper q₁ := inferInstance
  have hq₂_prop : IsProper pA → IsProper q₂ := fun _ ↦ inferInstance
  have hcomm : q₁ ≫ pA = q₂ ≫ pB := by
    dsimp only [q₁, q₂]
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hi_q₁ : i ≫ q₁ = V.ι := by
    dsimp only [i, q₁]
    rw [← Category.assoc, g.toImage_imageι, hg_fst]
  have hi_q₂ : i ≫ q₂ = β := by
    dsimp only [i, q₂]
    rw [← Category.assoc, g.toImage_imageι, hg_snd]
  have hsub : Set.range i ⊆ Set.range (q₁ ⁻¹ᵁ V).ι := by
    rintro _ ⟨v, rfl⟩
    have hmem : q₁ (i v) ∈ V := by
      change (i ≫ q₁) v ∈ V
      rw [hi_q₁]
      exact v.2
    exact ⟨⟨i v, hmem⟩, rfl⟩
  let s : V.toScheme ⟶ (q₁ ⁻¹ᵁ V).toScheme := IsOpenImmersion.lift (q₁ ⁻¹ᵁ V).ι i hsub
  have hs_fac : s ≫ (q₁ ⁻¹ᵁ V).ι = i := IsOpenImmersion.lift_fac (q₁ ⁻¹ᵁ V).ι i hsub
  have hs_sec : s ≫ (q₁ ∣_ V) = 𝟙 V.toScheme := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hs_fac,
      hi_q₁, Category.id_comp]
  have _ : IsDominant i := inferInstance
  have _ : IsDominant s := isDominant_lift_of_openImmersion (q₁ ⁻¹ᵁ V) i hsub
  have _ : IsReduced (q₁ ⁻¹ᵁ V).toScheme := inferInstance
  have _ : IsSeparated (q₁ ∣_ V) := inferInstance
  obtain ⟨hIso_q₁V, _⟩ := section_isIso_of_isSeparated_of_isDominant (q₁ ∣_ V) s hs_sec
  have hVne : (V : Set A).Nonempty := ⟨(Classical.arbitrary V).1, (Classical.arbitrary V).2⟩
  obtain ⟨hdom, hff⟩ := isDominant_and_isIso_functionFieldMap_of_isIso_restrict q₁ V hVne
  have huniq : ∀ z : Γ, (hz : q₁ z ∈ V) → z = i ⟨q₁ z, hz⟩ := fun z hz ↦ by
    have hqs : (q₁ ∣_ V) ≫ s = 𝟙 (q₁ ⁻¹ᵁ V).toScheme := by
      rw [← cancel_mono (q₁ ∣_ V), Category.assoc, hs_sec, Category.comp_id, Category.id_comp]
    have hv : (q₁ ∣_ V) ⟨z, hz⟩ = ⟨q₁ z, hz⟩ := Subtype.ext <| by
      change ((q₁ ∣_ V) ≫ V.ι) ⟨z, hz⟩ = q₁ z
      rw [morphismRestrict_ι]
      rfl
    have hpt := congrArg (fun f : (q₁ ⁻¹ᵁ V).toScheme ⟶ (q₁ ⁻¹ᵁ V).toScheme ↦ f ⟨z, hz⟩) hqs
    have hpt' : s ((q₁ ∣_ V) ⟨z, hz⟩) = ⟨z, hz⟩ := hpt
    rw [hv] at hpt'
    have hval := congrArg (q₁ ⁻¹ᵁ V).ι hpt'
    change (s ≫ (q₁ ⁻¹ᵁ V).ι) ⟨q₁ z, hz⟩ = z at hval
    rw [hs_fac] at hval
    exact hval.symm
  exact ⟨Γ, hIntΓ, i, q₁, q₂, hq₁_prop, hq₂_prop, hcomm, hi_q₁, hi_q₂,
    hIso_q₁V, hdom, hff, huniq⟩

/-! ### Part 2: Degree Matching and Affine-Localization Bridges -/

private lemma residueDegree_eq_of_comm_square {A B C D : Scheme.{u}}
    (r : A ⟶ B) (q₁ : A ⟶ C) (p₁ : B ⟶ D) (ψ : C ⟶ D)
    (hsq : q₁ ≫ ψ = r ≫ p₁) (z : A)
    [IsIso (q₁.residueFieldMap z)] [IsIso (p₁.residueFieldMap (r z))] :
    Module.finrank (r.residueFieldMap z).hom.fieldRange (A.residueField z) =
      Module.finrank (ψ.residueFieldMap (q₁ z)).hom.fieldRange (C.residueField (q₁ z)) := by
  have heq : ψ (q₁ z) = p₁ (r z) := congrArg (fun f : A ⟶ D ↦ f z) hsq
  have hres := Scheme.Hom.residueFieldMap_congr hsq z
  rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at hres
  let e_cong : D.residueField (ψ (q₁ z)) ≅ D.residueField (p₁ (r z)) :=
    D.residueFieldCongr heq
  let e₁ : D.residueField (ψ (q₁ z)) ≃+* B.residueField (r z) :=
    (e_cong ≪≫ asIso (p₁.residueFieldMap (r z))).commRingCatIsoToRingEquiv
  let e₂ : C.residueField (q₁ z) ≃+* A.residueField z :=
    (asIso (q₁.residueFieldMap z)).commRingCatIsoToRingEquiv
  have hcompat : ∀ x : D.residueField (ψ (q₁ z)),
      e₂ ((ψ.residueFieldMap (q₁ z)).hom x) = (r.residueFieldMap z).hom (e₁ x) := fun x ↦ by
    have hx := ConcreteCategory.congr_hom hres x
    exact hx
  exact (finrank_field_eq_of_ringEquiv_compat e₁ e₂
    (ψ.residueFieldMap (q₁ z)).hom (r.residueFieldMap z).hom hcompat).symm

private lemma functionFieldMap_isIso_of_openImmersion {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j] :
    IsIso j.functionFieldMap := by
  have _ : IsIso (j.stalkMap (genericPoint X)) := inferInstance
  have _ : IsIso (Y.presheaf.stalkSpecializes
      (specializes_of_eq j.genericPoint_eq_of_isDominant)) :=
    ⟨Y.presheaf.stalkSpecializes (specializes_of_eq j.genericPoint_eq_of_isDominant.symm),
      by simp, by simp⟩
  have hdef : Y.presheaf.stalkSpecializes (specializes_of_eq j.genericPoint_eq_of_isDominant) ≫
      j.stalkMap (genericPoint X) = j.functionFieldMap := by
    rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [← hdef]
  infer_instance

private lemma functionFieldMap_baseRing_compat {R K : Type u} [CommRing R] [CommRing K]
    (iRK : R →+* K) {X 𝒳 : Scheme.{u}} [IsIntegral X] [IsIntegral 𝒳]
    [Scheme.Over X (Spec (.of K))] [Scheme.Over 𝒳 (Spec (.of R))]
    (jX : X ⟶ 𝒳) [IsDominant jX]
    (hpb : jX ≫ (𝒳 ↘ Spec (.of R)) = (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom iRK))
    (c : R) :
    jX.functionFieldMap (algebraMap R 𝒳.functionField c) =
      algebraMap K X.functionField (iRK c) := by
  have hspec : (Spec.map (CommRingCat.ofHom iRK)).appTop ((Scheme.ΓSpecIso (.of R)).inv c) =
      (Scheme.ΓSpecIso (.of K)).inv (iRK c) := by
    have h := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom iRK)) c
    exact h.symm
  have happ := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hpb)
    ((Scheme.ΓSpecIso (.of R)).inv c)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
  change jX.appTop ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c)) =
    (X ↘ Spec (.of K)).appTop ((Spec.map (CommRingCat.ofHom iRK)).appTop
      ((Scheme.ΓSpecIso (.of R)).inv c)) at happ
  rw [hspec] at happ
  have hg := ConcreteCategory.congr_hom
    (jX.germToFunctionField_functionFieldMap ⊤)
    ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c))
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.baseRingToFunctionField_apply,
    Scheme.Modules.baseRingToGlobalSections_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  calc jX.functionFieldMap (𝒳.germToFunctionField ⊤
        ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c)))
      = X.germToFunctionField (jX ⁻¹ᵁ ⊤)
          (jX.app ⊤ ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c))) := hg
    _ = X.germToFunctionField ⊤
          (jX.appTop ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c))) := rfl
    _ = X.germToFunctionField ⊤
          ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (iRK c))) := by rw [happ]

private lemma functionFieldMap_over_baseRing {R : Type u} [CommRing R]
    {Z W : Scheme.{u}} [IsIntegral Z] [IsIntegral W]
    [Scheme.Over Z (Spec (.of R))] [Scheme.Over W (Spec (.of R))]
    (f : Z ⟶ W) [IsDominant f] (hf_over : f ≫ (W ↘ Spec (.of R)) = Z ↘ Spec (.of R)) (c : R) :
    f.functionFieldMap (algebraMap R W.functionField c) = algebraMap R Z.functionField c := by
  have h := functionFieldMap_baseRing_compat (RingHom.id R) f
    (by simpa [Spec.map_id] using hf_over) c
  simpa using h

private lemma functionFieldDegree_eq_of_comm_isIso {X Y 𝒳 𝒴 ΓX ΓY : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒳] [IsIntegral 𝒴]
    [IsIntegral ΓX] [IsIntegral ΓY]
    (φ : Y ⟶ X) [IsDominant φ] (jX : X ⟶ 𝒳) [IsDominant jX] [IsIso jX.functionFieldMap]
    (jY : Y ⟶ 𝒴) [IsDominant jY] [IsIso jY.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳) [IsDominant ψ] (hcomm₁ : jY ≫ ψ = φ ≫ jX)
    (p₁ : ΓX ⟶ 𝒳) [IsDominant p₁] [IsIso p₁.functionFieldMap]
    (q₁ : ΓY ⟶ 𝒴) [IsDominant q₁] [IsIso q₁.functionFieldMap]
    (r : ΓY ⟶ ΓX) [IsDominant r] (hcomm₂ : q₁ ≫ ψ = r ≫ p₁) :
    let _ : Algebra ΓX.functionField ΓY.functionField := r.functionFieldMap.hom.toAlgebra
    SchemeWeilDivisor.functionFieldDegree φ = Module.finrank ΓX.functionField ΓY.functionField := by
  let _ : Algebra ΓX.functionField ΓY.functionField := r.functionFieldMap.hom.toAlgebra
  change SchemeWeilDivisor.functionFieldDegree φ =
    Module.finrank ΓX.functionField ΓY.functionField
  rw [SchemeWeilDivisor.functionFieldDegree_def φ,
    finrank_eq_fieldRange_of_algebra (F₁ := ΓX.functionField) (F₂ := ΓY.functionField)]
  let e₁ : X.functionField ≃+* ΓX.functionField :=
    ((asIso jX.functionFieldMap).symm ≪≫ asIso p₁.functionFieldMap).commRingCatIsoToRingEquiv
  let e₂ : Y.functionField ≃+* ΓY.functionField :=
    ((asIso jY.functionFieldMap).symm ≪≫ asIso q₁.functionFieldMap).commRingCatIsoToRingEquiv
  have hff_congr : ∀ {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B] {f g : A ⟶ B}
      [IsDominant f] [IsDominant g], f = g → f.functionFieldMap = g.functionFieldMap := by
    rintro A B _ _ f _ _ _ rfl; rfl
  have h1 : ψ.functionFieldMap ≫ jY.functionFieldMap =
      jX.functionFieldMap ≫ φ.functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
    exact hff_congr hcomm₁
  have h2 : ψ.functionFieldMap ≫ q₁.functionFieldMap =
      p₁.functionFieldMap ≫ r.functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
    exact hff_congr hcomm₂
  have hcat : φ.functionFieldMap ≫ inv jY.functionFieldMap ≫ q₁.functionFieldMap =
      (inv jX.functionFieldMap ≫ p₁.functionFieldMap) ≫ r.functionFieldMap := by
    rw [← Category.assoc]
    have h1' : inv jX.functionFieldMap ≫ ψ.functionFieldMap =
        φ.functionFieldMap ≫ inv jY.functionFieldMap := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      exact h1
    rw [← h1', Category.assoc, h2, ← Category.assoc]
  have hcompat : ∀ x : X.functionField,
      e₂ (φ.functionFieldMap.hom x) = r.functionFieldMap.hom (e₁ x) := fun x ↦
    ConcreteCategory.congr_hom hcat x
  exact finrank_field_eq_of_ringEquiv_compat e₁ e₂ φ.functionFieldMap.hom
    r.functionFieldMap.hom hcompat

private lemma stalk_length_eq_fiberMultiplicity {O : Type u} [CommRing O] [IsLocalRing O]
    {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of O))]
    {V : Z.Opens} (hV : IsAffineOpen V) {x : Z} (hxV : x ∈ V)
    (hx_s : (Z ↘ Spec (.of O)) x = IsLocalRing.closedPoint O)
    (hmax : Maximal (fun z : Z ↦ (Z ↘ Spec (.of O)) z = IsLocalRing.closedPoint O) x)
    [Algebra O Γ(Z, V)]
    (hO : ∀ c : O,
      Z.presheaf.germ V x hxV (algebraMap O Γ(Z, V) c) = algebraMap O (Z.presheaf.stalk x) c) :
    let p : Ideal Γ(Z, V) := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    (Module.length (Localization.AtPrime p)
      (Localization.AtPrime p ⧸
        (IsLocalRing.maximalIdeal O).map (algebraMap O (Localization.AtPrime p)))).toNat =
      (Z ↘ Spec (.of O)).fiberMultiplicity x := by
  let p : Ideal Γ(Z, V) := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let _ := Z.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have _ : IsLocalization.AtPrime (Z.presheaf.stalk x) p := hV.isLocalization_stalk ⟨x, hxV⟩
  let e : Localization.AtPrime p ≃+* Z.presheaf.stalk x :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (Z.presheaf.stalk x)).toRingEquiv
  have hcommO : e.toRingHom.comp (algebraMap O (Localization.AtPrime p)) =
      algebraMap O (Z.presheaf.stalk x) := by
    apply RingHom.ext; intro c
    change e (algebraMap Γ(Z, V) (Localization.AtPrime p) (algebraMap O Γ(Z, V) c)) = _
    have hc : e (algebraMap Γ(Z, V) (Localization.AtPrime p) (algebraMap O Γ(Z, V) c)) =
        algebraMap Γ(Z, V) (Z.presheaf.stalk x) (algebraMap O Γ(Z, V) c) :=
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
        (Z.presheaf.stalk x)).commutes (algebraMap O Γ(Z, V) c)
    rw [hc]
    exact hO c
  rw [fiberMultiplicity_eq_length_maximalIdeal_map Z hx_s hmax]
  have hlen := length_quotient_eq_of_ringEquiv e
    ((IsLocalRing.maximalIdeal O).map (algebraMap O (Localization.AtPrime p)))
  rw [Ideal.map_map, hcommO] at hlen
  exact congrArg ENat.toNat hlen

private lemma inertiaDeg_eq_residueDegree {Z W : Scheme.{u}} (r : Z ⟶ W)
    {V₁ : W.Opens} (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen (r ⁻¹ᵁ V₁))
    {z : Z} (hz : z ∈ r ⁻¹ᵁ V₁) :
    let _ : Algebra Γ(W, V₁) Γ(Z, r ⁻¹ᵁ V₁) := (r.app V₁).hom.toAlgebra
    let p₂ : Ideal Γ(Z, r ⁻¹ᵁ V₁) := (hV₂.primeIdealOf ⟨z, hz⟩).asIdeal
    p₂.inertiaDeg Γ(W, V₁) =
      Module.finrank (r.residueFieldMap z).hom.fieldRange (Z.residueField z) := by
  let B₁ := Γ(W, V₁)
  let B₂ := Γ(Z, r ⁻¹ᵁ V₁)
  let _ : Algebra B₁ B₂ := (r.app V₁).hom.toAlgebra
  have hrz : r z ∈ V₁ := hz
  let p₁ : Ideal B₁ := (hV₁.primeIdealOf ⟨r z, hrz⟩).asIdeal
  let p₂ : Ideal B₂ := (hV₂.primeIdealOf ⟨z, hz⟩).asIdeal
  have hover : p₂.LiesOver p₁ := by
    rw [Ideal.liesOver_iff]
    have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := r) V₁ hV₁ (r ⁻¹ᵁ V₁) hV₂ le_rfl hz
    have hcomap' : (PrimeSpectrum.comap (r.app V₁).hom) (hV₂.primeIdealOf ⟨z, hz⟩) =
        hV₁.primeIdealOf ⟨r z, hrz⟩ := by
      rwa [r.app_eq_appLE]
    exact (congrArg PrimeSpectrum.asIdeal hcomap').symm
  let _ := Localization.AtPrime.algebraOfLiesOver p₁ p₂
  change p₂.inertiaDeg B₁ =
    Module.finrank (r.residueFieldMap z).hom.fieldRange (Z.residueField z)
  rw [Ideal.inertiaDeg_eq p₁ p₂,
    finrank_eq_fieldRange_of_algebra (F₁ := p₁.ResidueField) (F₂ := p₂.ResidueField)]
  let _ := W.presheaf.algebra_section_stalk ⟨r z, hrz⟩
  let _ := Z.presheaf.algebra_section_stalk ⟨z, hz⟩
  have _ : IsLocalization.AtPrime (W.presheaf.stalk (r z)) p₁ :=
    hV₁.isLocalization_stalk ⟨r z, hrz⟩
  have _ : IsLocalization.AtPrime (Z.presheaf.stalk z) p₂ :=
    hV₂.isLocalization_stalk ⟨z, hz⟩
  let e₁ : Localization.AtPrime p₁ ≃+* W.presheaf.stalk (r z) :=
    (IsLocalization.algEquiv p₁.primeCompl (Localization.AtPrime p₁)
      (W.presheaf.stalk (r z))).toRingEquiv
  let e₂ : Localization.AtPrime p₂ ≃+* Z.presheaf.stalk z :=
    (IsLocalization.algEquiv p₂.primeCompl (Localization.AtPrime p₂)
      (Z.presheaf.stalk z)).toRingEquiv
  have hloc_comm : ∀ x : Localization.AtPrime p₁,
      e₂ (algebraMap (Localization.AtPrime p₁) (Localization.AtPrime p₂) x) =
        (r.stalkMap z).hom (e₁ x) := by
    have hhom : e₂.toRingHom.comp
          (algebraMap (Localization.AtPrime p₁) (Localization.AtPrime p₂)) =
        (r.stalkMap z).hom.comp e₁.toRingHom := by
      apply IsLocalization.ringHom_ext p₁.primeCompl
      apply RingHom.ext; intro b
      change e₂ (algebraMap (Localization.AtPrime p₁) (Localization.AtPrime p₂)
          (algebraMap B₁ (Localization.AtPrime p₁) b)) =
        r.stalkMap z (e₁ (algebraMap B₁ (Localization.AtPrime p₁) b))
      rw [← IsScalarTower.algebraMap_apply B₁ (Localization.AtPrime p₁) (Localization.AtPrime p₂) b,
        IsScalarTower.algebraMap_apply B₁ B₂ (Localization.AtPrime p₂) b]
      have h1 : e₁ (algebraMap B₁ (Localization.AtPrime p₁) b) =
          W.presheaf.germ V₁ (r z) hrz b :=
        (IsLocalization.algEquiv p₁.primeCompl (Localization.AtPrime p₁)
          (W.presheaf.stalk (r z))).commutes b
      have h2 : e₂ (algebraMap B₂ (Localization.AtPrime p₂) (r.app V₁ b)) =
          Z.presheaf.germ (r ⁻¹ᵁ V₁) z hz (r.app V₁ b) :=
        (IsLocalization.algEquiv p₂.primeCompl (Localization.AtPrime p₂)
          (Z.presheaf.stalk z)).commutes (r.app V₁ b)
      have halg : algebraMap B₁ B₂ b = r.app V₁ b := rfl
      rw [halg, h1, h2]
      exact (ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap r V₁ z hz) b).symm
    exact RingHom.congr_fun hhom
  have _ : IsLocalHom e₁.toRingHom :=
    ⟨fun a ha ↦ e₁.symm_apply_apply a ▸ ha.map e₁.symm.toRingHom⟩
  have _ : IsLocalHom e₂.toRingHom :=
    ⟨fun a ha ↦ e₂.symm_apply_apply a ▸ ha.map e₂.symm.toRingHom⟩
  let er₁ : p₁.ResidueField ≃+* W.residueField (r z) := IsLocalRing.ResidueField.mapEquiv e₁
  let er₂ : p₂.ResidueField ≃+* Z.residueField z := IsLocalRing.ResidueField.mapEquiv e₂
  have hres_comm : ∀ y : p₁.ResidueField,
      er₂ (algebraMap p₁.ResidueField p₂.ResidueField y) =
        (r.residueFieldMap z).hom (er₁ y) := fun y ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    change IsLocalRing.ResidueField.map e₂.toRingHom
        (IsLocalRing.ResidueField.map
          (algebraMap (Localization.AtPrime p₁) (Localization.AtPrime p₂))
          (IsLocalRing.residue _ x)) =
      IsLocalRing.ResidueField.map (r.stalkMap z).hom
        (IsLocalRing.ResidueField.map e₁.toRingHom (IsLocalRing.residue _ x))
    rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue _) (hloc_comm x)
  exact finrank_field_eq_of_ringEquiv_compat er₁ er₂
    (algebraMap p₁.ResidueField p₂.ResidueField) (r.residueFieldMap z).hom hres_comm

private lemma spec_basicOpen_algebraMap_eq {A : Type u} [CommRing A] (g : A) :
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      (Spec (.of A)).presheaf.map (homOfLE (le_top : PrimeSpectrum.basicOpen g ≤ ⊤)).op).hom =
    algebraMap A ((Spec.structureSheaf A).1.obj (.op (PrimeSpectrum.basicOpen g))) := by
  ext a
  change (Spec.structureSheaf A).1.map (homOfLE le_top).op
      (algebraMap A ((Spec.structureSheaf A).1.obj (.op ⊤)) a) =
    algebraMap A ((Spec.structureSheaf A).1.obj (.op (PrimeSpectrum.basicOpen g))) a
  rfl

private lemma spec_basicOpen_primeIdealOf_comap {A : Type u} [CommRing A] (g : A)
    {P₀ : Spec (.of A)} (hP₀ : P₀ ∈ PrimeSpectrum.basicOpen g) :
    let Dg : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen g
    let hDg : IsAffineOpen Dg := IsAffineOpen.Spec_basicOpen (R := .of A) g
    (hDg.primeIdealOf ⟨P₀, hP₀⟩).asIdeal.comap
        (algebraMap A ((Spec.structureSheaf A).1.obj (.op Dg))) = P₀.asIdeal := by
  let Dg : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen g
  let hDg : IsAffineOpen Dg := IsAffineOpen.Spec_basicOpen (R := .of A) g
  change (hDg.primeIdealOf ⟨P₀, hP₀⟩).asIdeal.comap
      (algebraMap A ((Spec.structureSheaf A).1.obj (.op Dg))) = P₀.asIdeal
  ext a
  have hpt : (hDg.primeIdealOf ⟨P₀, hP₀⟩).asIdeal =
      (IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk P₀)).comap
        ((Spec (.of A)).presheaf.germ Dg P₀ hP₀).hom :=
    congrArg PrimeSpectrum.asIdeal (hDg.primeIdealOf_eq_map_closedPoint ⟨P₀, hP₀⟩)
  change algebraMap A ((Spec.structureSheaf A).1.obj (.op Dg)) a ∈
      (hDg.primeIdealOf ⟨P₀, hP₀⟩).asIdeal ↔ a ∈ P₀.asIdeal
  rw [hpt]
  have hres : (Spec (.of A)).presheaf.germ Dg P₀ hP₀
      (algebraMap A ((Spec.structureSheaf A).1.obj (.op Dg)) a) =
      (Spec (.of A)).presheaf.germ ⊤ P₀ trivial ((Scheme.ΓSpecIso (.of A)).inv a) := by
    rw [← spec_basicOpen_algebraMap_eq g]
    exact (Spec (.of A)).presheaf.germ_res_apply
      (homOfLE (le_top : Dg ≤ ⊤)) P₀ hP₀ ((Scheme.ΓSpecIso (.of A)).inv a)
  change (Spec (.of A)).presheaf.germ Dg P₀ hP₀
      (algebraMap A ((Spec.structureSheaf A).1.obj (.op Dg)) a) ∈
        IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk P₀) ↔ a ∈ P₀.asIdeal
  rw [hres]
  have _ : P₀.asIdeal.IsPrime := P₀.isPrime
  let e := (Spec.stalkIso (.of A) P₀).commRingCatIsoToRingEquiv
  have hg : e ((Spec (.of A)).presheaf.germ ⊤ P₀ trivial ((Scheme.ΓSpecIso (.of A)).inv a)) =
      algebraMap A (Localization.AtPrime P₀.asIdeal) a := by
    have h := ConcreteCategory.congr_hom
      (Spec.germ_stalkMapIso_hom (R := .of A) (x := P₀)) ((Scheme.ΓSpecIso (.of A)).inv a)
    refine h.trans ?_
    change algebraMap A (Localization.AtPrime P₀.asIdeal)
      (((Scheme.ΓSpecIso (.of A)).inv ≫ (Scheme.ΓSpecIso (.of A)).hom) a) = _
    rw [Iso.inv_hom_id]
    rfl
  let g0 := (Spec (.of A)).presheaf.germ ⊤ P₀ trivial ((Scheme.ΓSpecIso (.of A)).inv a)
  have hm : g0 ∈ IsLocalRing.maximalIdeal ((Spec (.of A)).presheaf.stalk P₀) ↔
      algebraMap A (Localization.AtPrime P₀.asIdeal) a ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime P₀.asIdeal) := by
    rw [← hg, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    exact not_congr ⟨fun h ↦ h.map e.toRingHom,
      fun h ↦ by rw [← e.symm_apply_apply g0]; exact h.map e.symm.toRingHom⟩
  exact hm.trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P₀.asIdeal) P₀.asIdeal a)

private lemma germ_isUnit_to_base {O : Type u} [CommRing O] {Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of O))] (V : Z.Opens) {x : Z} (hx : x ∈ V) (c : O) :
    Z.presheaf.germ V x hx ((Z ↘ Spec (.of O)).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of O)).inv c)) =
      algebraMap O (Z.presheaf.stalk x) c := by
  have h : (Z ↘ Spec (.of O)).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of O)).inv c) =
      Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        ((Z ↘ Spec (.of O)).appTop ((Scheme.ΓSpecIso (.of O)).inv c)) := rfl
  rw [h, Z.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) x hx,
    Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
    Scheme.Modules.baseRingToGlobalSections_apply]

/-! ### Part 3: Main Fiber Multiplicity Degree Formula -/

/-- **Fiber Multiplicity Degree Formula**: for a proper `K°`-morphism `ψ : 𝒴 ⟶ 𝒳` between integral
proper flat models of proper `K`-varieties `Y ⟶ X` of equal dimension `d`, extending a dominant
morphism `φ : Y ⟶ X`, and any special-fiber point `ξ ∈ 𝒳_s` of maximal transcendence degree `d`,
the preimage `ψ⁻¹(ξ)` is finite and
```
  ∑ η ∈ ψ⁻¹(ξ), mult(η) · [κ(η) : κ(ξ)] = deg(φ) · mult(ξ).
``` -/
theorem sum_fiberMultiplicity_mul_residueDegree_eq_degree_mul
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    {X Y 𝒳 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒳] [IsIntegral 𝒴]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [IsDominant φ]
    (hdim : Y.varietyDim K = X.varietyDim K)
    {jX : X ⟶ 𝒳} {jY : Y ⟶ 𝒴}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 jX) (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (ψ : 𝒴 ⟶ 𝒳)
    (hψ_over : ψ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hcomm : jY ≫ ψ = φ ≫ jX)
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htrdeg : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal)) :
    (ψ ⁻¹' {ξ}).Finite ∧
    ∀ [Fintype (ψ ⁻¹' {ξ})],
      ∑ η : ψ ⁻¹' {ξ},
        (𝒴 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 *
          Module.finrank (ψ.residueFieldMap η.1).hom.fieldRange (𝒴.residueField η.1) =
        SchemeWeilDivisor.functionFieldDegree φ *
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity ξ := by
  classical
  let O := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField O
  let d : ℕ := X.varietyDim K
  let A := MvPolynomial (Fin d) O
  let p𝒳 : 𝒳 ⟶ Spec (.of O) := 𝒳 ↘ Spec (.of O)
  let p𝒴 : 𝒴 ⟶ Spec (.of O) := 𝒴 ↘ Spec (.of O)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  have _ : IsProper p𝒴 := h𝒴.isProper_model
  have _ : IsProper ψ := by
    have : IsProper (ψ ≫ p𝒳) := by rw [hψ_over]; infer_instance
    exact IsProper.of_comp ψ p𝒳
  have _ : IsOpenImmersion jX := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
  have _ : IsDominant jX := inferInstance
  have _ : IsDominant jY := inferInstance
  have _ : IsDominant ψ := by
    have hj : IsDominant (φ ≫ jX) := inferInstance
    rw [← hcomm] at hj
    exact IsDominant.of_comp jY ψ
  obtain ⟨hpre_ne, hpre_fin, hpre_pt⟩ :=
    preimage_maximal_and_finite K φ hdim h𝒳 h𝒴 ψ hψ_over hcomm hξ htrdeg
  refine ⟨hpre_fin, ?_⟩
  intro _
  -- Step 1: Polynomial chart `α : V ⟶ Spec A` and dense compactification `P` over `Spec O`.
  obtain ⟨V, hVaff, hξV, α, hα_over, hα_pt⟩ :=
    exists_affine_chart_mvPolynomial K 𝒳 hξ htrdeg
  let P₀ : Spec (.of A) := ⟨gaussPrimeIdeal O d, gaussPrimeIdeal_isPrime O d⟩
  let p₀ : Spec (.of A) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O A))
  have _ : LocallyOfFiniteType p₀ := by
    have hft : (algebraMap O A).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hft
  obtain ⟨C⟩ := TauCeti.nonempty_denseCompactification_of_isAffine p₀
  let P : Scheme.{u} := C.obj.Xbar
  let jP : Spec (.of A) ⟶ P := C.obj.j
  let pP : P ⟶ Spec (.of O) := C.obj.p
  have hjP_pP : jP ≫ pP = p₀ := C.obj.obj.ι_π
  have _ : IsOpenImmersion jP := inferInstance
  have _ : IsProper pP := inferInstance
  let _ : Scheme.Over (Spec (.of A)) (Spec (.of O)) := ⟨p₀⟩
  let _ : Scheme.Over P (Spec (.of O)) := ⟨pP⟩
  let η_P : P := jP P₀
  obtain ⟨hP₀_s, htrdeg_P₀⟩ := trdeg_gaussPrimeIdeal_ge K d
  have hηP_s : pP η_P = IsLocalRing.closedPoint O := by
    change (jP ≫ pP) P₀ = IsLocalRing.closedPoint O
    rw [hjP_pP]
    exact hP₀_s
  have htrdeg_ηP :
      (d : Cardinal) ≤
        (let _ := (specialFiberResidueFieldHom K P hηP_s).toAlgebra
         Algebra.trdeg κ (P.residueField η_P)) := by
    have _ : IsIso (jP.stalkMap P₀) := inferInstance
    have _ : IsIso (jP.residueFieldMap P₀) := isIso_residueFieldMap_of_isIso_stalkMap jP
    exact htrdeg_P₀.trans (trdeg_le_of_isIso_residueFieldMap K jP hjP_pP hP₀_s hηP_s)
  -- Step 2: Graph compactification `Γ_𝒳` over `𝒳 ×_{Spec O} P`.
  have _ : Nonempty V := ⟨⟨ξ, hξV⟩⟩
  have _ : IsAffine V.toScheme := hVaff
  have _ : QuasiSeparatedSpace ↥(pullback p𝒳 pP) := by
    rw [quasiSeparatedSpace_iff_quasiSeparated]
    have hcomp : terminal.from (pullback p𝒳 pP) =
        pullback.fst p𝒳 pP ≫ p𝒳 ≫ terminal.from (Spec (.of O)) := terminal.hom_ext _ _
    rw [hcomp]
    have _ : QuasiSeparated (terminal.from (Spec (.of O))) :=
      (quasiSeparatedSpace_iff_quasiSeparated _).mp inferInstance
    infer_instance
  have hsqX : V.ι ≫ p𝒳 = (α ≫ jP) ≫ pP := by
    rw [Category.assoc, hjP_pP, hα_over]
  obtain ⟨ΓX, hIntΓX, iX, p₁, p₂, hp₁_prop, hp₂_prop', hcommX, hiX₁, hiX₂,
      hp₁V_iso, hp₁_dom, hp₁_ff, huniqX⟩ :=
    graph_of_open_and_map p𝒳 pP V (α ≫ jP) hsqX
  have _ : IsProper p₂ := hp₂_prop' inferInstance
  let _ : Scheme.Over ΓX (Spec (.of O)) := ⟨p₁ ≫ p𝒳⟩
  have hp₂_over : p₂ ≫ pP = ΓX ↘ Spec (.of O) := hcommX.symm
  have _ : IsProper (ΓX ↘ Spec (.of O)) := by change IsProper (p₁ ≫ p𝒳); infer_instance
  have _ : IsIso p₁.functionFieldMap := hp₁_ff
  let ξ' : ΓX := iX ⟨ξ, hξV⟩
  have hp₁ξ' : p₁ ξ' = ξ := by
    change (iX ≫ p₁) ⟨ξ, hξV⟩ = ξ
    rw [hiX₁]; rfl
  have hp₂ξ' : p₂ ξ' = η_P := by
    change (iX ≫ p₂) ⟨ξ, hξV⟩ = jP P₀
    rw [hiX₂]
    change jP (α ⟨ξ, hξV⟩) = jP P₀
    rw [hα_pt]
  have hξ'_s : (ΓX ↘ Spec (.of O)) ξ' = IsLocalRing.closedPoint O := by
    change p𝒳 (p₁ ξ') = IsLocalRing.closedPoint O
    rw [hp₁ξ', hξ]
  have hmultX : (ΓX ↘ Spec (.of O)).fiberMultiplicity ξ' = p𝒳.fiberMultiplicity ξ := by
    have h := fiberMultiplicity_eq_of_isIso_restrict (S := Spec (.of O)) p₁ rfl V (by rwa [hp₁ξ'])
    rwa [hp₁ξ'] at h
  -- Step 3: Graph compactification `Γ_𝒴` over `𝒴 ×_𝒳 Γ_𝒳`.
  let VY : 𝒴.Opens := ψ ⁻¹ᵁ V
  have _ : Nonempty VY := by
    obtain ⟨η₀, hη₀⟩ := hpre_ne
    exact ⟨⟨η₀, by change ψ η₀ ∈ V; rw [hη₀]; exact hξV⟩⟩
  have _ : CompactSpace VY.toScheme := by
    have hcompV : IsCompact (V : Set 𝒳) := hVaff.isCompact
    have hcompVY : IsCompact (VY : Set 𝒴) := ψ.isCompact_preimage hcompV
    exact isCompact_iff_compactSpace.mp hcompVY
  have _ : QuasiSeparatedSpace ↥(pullback ψ p₁) := by
    rw [quasiSeparatedSpace_iff_quasiSeparated]
    have hcomp : terminal.from (pullback ψ p₁) =
        pullback.fst ψ p₁ ≫ p𝒴 ≫ terminal.from (Spec (.of O)) := terminal.hom_ext _ _
    rw [hcomp]
    have _ : QuasiSeparated (terminal.from (Spec (.of O))) :=
      (quasiSeparatedSpace_iff_quasiSeparated _).mp inferInstance
    infer_instance
  let βY : VY.toScheme ⟶ ΓX := (ψ ∣_ V) ≫ iX
  have hsqY : VY.ι ≫ ψ = βY ≫ p₁ := by
    dsimp only [βY]
    rw [Category.assoc, hiX₁, morphismRestrict_ι]
  obtain ⟨ΓY, hIntΓY, iY, q₁, r, hq₁_prop, hr_prop', hcommY, hiY₁, hiY₂,
      hq₁V_iso, hq₁_dom, hq₁_ff, huniqY⟩ :=
    graph_of_open_and_map ψ p₁ VY βY hsqY
  have _ : IsProper r := hr_prop' inferInstance
  let _ : Scheme.Over ΓY (Spec (.of O)) := ⟨q₁ ≫ p𝒴⟩
  have hr_over : r ≫ (ΓX ↘ Spec (.of O)) = ΓY ↘ Spec (.of O) := by
    change r ≫ p₁ ≫ p𝒳 = q₁ ≫ p𝒴
    rw [← Category.assoc, ← hcommY, Category.assoc, hψ_over]
  have _ : IsProper (ΓY ↘ Spec (.of O)) := by change IsProper (q₁ ≫ p𝒴); infer_instance
  have _ : IsIso q₁.functionFieldMap := hq₁_ff
  have _ : IsDominant r := by
    rw [isDominant_iff_genericPoint_eq]
    have hgen_q₁ : q₁ (genericPoint ΓY) = genericPoint 𝒴 := q₁.genericPoint_eq_of_isDominant
    have hgen_ψ : ψ (genericPoint 𝒴) = genericPoint 𝒳 := ψ.genericPoint_eq_of_isDominant
    have hgen_p₁ : p₁ (genericPoint ΓX) = genericPoint 𝒳 := p₁.genericPoint_eq_of_isDominant
    have hgen_mem : genericPoint 𝒳 ∈ V :=
      ((genericPoint_spec 𝒳).mem_open_set_iff V.isOpen).mpr ⟨ξ, trivial, hξV⟩
    have hpr : p₁ (r (genericPoint ΓY)) = genericPoint 𝒳 := by
      rw [← Scheme.Hom.comp_apply, ← hcommY, Scheme.Hom.comp_apply, hgen_q₁, hgen_ψ]
    have h1 : r (genericPoint ΓY) = iX ⟨genericPoint 𝒳, hgen_mem⟩ :=
      (huniqX (r (genericPoint ΓY)) (by rw [hpr]; exact hgen_mem)).trans
        (congrArg iX (Subtype.ext hpr))
    have h2 : genericPoint ΓX = iX ⟨genericPoint 𝒳, hgen_mem⟩ :=
      (huniqX (genericPoint ΓX) (by rw [hgen_p₁]; exact hgen_mem)).trans
        (congrArg iX (Subtype.ext hgen_p₁))
    exact h1.trans h2.symm
  -- Bijection `ePre : (r ⁻¹' {ξ'}) ≃ (ψ ⁻¹' {ξ})`.
  let ePre : (r ⁻¹' {ξ'}) ≃ (ψ ⁻¹' {ξ}) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨q₁ z, by
        change ψ (q₁ z) = ξ
        rw [← Scheme.Hom.comp_apply, hcommY, Scheme.Hom.comp_apply, hz, hp₁ξ']⟩
      invFun := fun ⟨η, hη⟩ ↦ ⟨iY ⟨η, by change ψ η ∈ V; rw [hη]; exact hξV⟩, by
        change (iY ≫ r) ⟨η, _⟩ = ξ'
        rw [hiY₂]
        change iX ((ψ ∣_ V) ⟨η, _⟩) = iX ⟨ξ, hξV⟩
        congr 1
        apply Subtype.ext
        change ((ψ ∣_ V) ≫ V.ι) ⟨η, _⟩ = ξ
        rw [morphismRestrict_ι]
        exact hη⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        have hqz : q₁ z ∈ VY := by
          change ψ (q₁ z) ∈ V
          rw [← Scheme.Hom.comp_apply, hcommY, Scheme.Hom.comp_apply, hz, hp₁ξ']
          exact hξV
        exact (huniqY z hqz).symm
      right_inv := fun ⟨η, hη⟩ ↦ Subtype.ext <| by
        change (iY ≫ q₁) ⟨η, _⟩ = η
        rw [hiY₁]; rfl }
  -- Step 4: Finiteness of `p₂⁻¹(η_P)` and `(r ≫ p₂)⁻¹(η_P)`, plus Zariski's Main Theorem.
  have _ : IsIso jX.functionFieldMap := functionFieldMap_isIso_of_openImmersion jX
  have _ : IsIso jY.functionFieldMap := functionFieldMap_isIso_of_openImmersion jY
  have htr_eq : ∀ {x y : P} (_ : x = y)
      (hx : (P ↘ Spec (.of O)) x = IsLocalRing.closedPoint O)
      (hy : (P ↘ Spec (.of O)) y = IsLocalRing.closedPoint O),
      (let _ := (specialFiberResidueFieldHom K P hy).toAlgebra
       Algebra.trdeg κ (P.residueField y)) ≤
      (let _ := (specialFiberResidueFieldHom K P hx).toAlgebra
       Algebra.trdeg κ (P.residueField x)) := by
    rintro x _ rfl _ _; exact le_rfl
  have htrdeg_bound_X : ∀ w : ΓX, (hw : (ΓX ↘ Spec (.of O)) w = IsLocalRing.closedPoint O) →
      let _ := (specialFiberResidueFieldHom K ΓX hw).toAlgebra
      Algebra.trdeg κ (ΓX.residueField w) ≤ (d : Cardinal) := fun w hw ↦ by
    let iFX : ΓX.functionField →+* X.functionField :=
      (inv p₁.functionFieldMap ≫ jX.functionFieldMap).hom
    have hiFX : ∀ c : O, iFX (algebraMap O ΓX.functionField c) =
        algebraMap K X.functionField (c : K) := fun c ↦ by
      have hp : p₁.functionFieldMap (algebraMap O 𝒳.functionField c) =
          algebraMap O ΓX.functionField c := functionFieldMap_over_baseRing p₁ rfl c
      have hinv : inv p₁.functionFieldMap (algebraMap O ΓX.functionField c) =
          algebraMap O 𝒳.functionField c := by
        rw [← hp]
        exact ConcreteCategory.congr_hom (IsIso.hom_inv_id p₁.functionFieldMap) _
      change jX.functionFieldMap (inv p₁.functionFieldMap (algebraMap O ΓX.functionField c)) = _
      rw [hinv]
      exact functionFieldMap_baseRing_compat (O.subtype) jX h𝒳.isPullback.w c
    exact trdeg_le_of_functionField_hom K iFX hiFX hw
  have htrdeg_bound_Y : ∀ w : ΓY, (hw : (ΓY ↘ Spec (.of O)) w = IsLocalRing.closedPoint O) →
      let _ := (specialFiberResidueFieldHom K ΓY hw).toAlgebra
      Algebra.trdeg κ (ΓY.residueField w) ≤ (d : Cardinal) := fun w hw ↦ by
    let iFY : ΓY.functionField →+* Y.functionField :=
      (inv q₁.functionFieldMap ≫ jY.functionFieldMap).hom
    have hiFY : ∀ c : O, iFY (algebraMap O ΓY.functionField c) =
        algebraMap K Y.functionField (c : K) := fun c ↦ by
      have hq : q₁.functionFieldMap (algebraMap O 𝒴.functionField c) =
          algebraMap O ΓY.functionField c := functionFieldMap_over_baseRing q₁ rfl c
      have hinv : inv q₁.functionFieldMap (algebraMap O ΓY.functionField c) =
          algebraMap O 𝒴.functionField c := by
        rw [← hq]
        exact ConcreteCategory.congr_hom (IsIso.hom_inv_id q₁.functionFieldMap) _
      change jY.functionFieldMap (inv q₁.functionFieldMap (algebraMap O ΓY.functionField c)) = _
      rw [hinv]
      exact functionFieldMap_baseRing_compat (O.subtype) jY h𝒴.isPullback.w c
    have hb := trdeg_le_of_functionField_hom K iFY hiFY hw
    rwa [hdim] at hb
  have hfin_p₂ : (p₂ ⁻¹' {η_P}).Finite := by
    refine (finite_maximal_specialFiber K ΓX).subset ?_
    intro w hw_eq
    have hp₂w : p₂ w = η_P := hw_eq
    have hw_s : (ΓX ↘ Spec (.of O)) w = IsLocalRing.closedPoint O := by
      rw [← hp₂_over, Scheme.Hom.comp_apply, hp₂w, hηP_s]
    have hge : (d : Cardinal) ≤
        (let _ := (specialFiberResidueFieldHom K ΓX hw_s).toAlgebra
         Algebra.trdeg κ (ΓX.residueField w)) := by
      have hpw_s : pP (p₂ w) = IsLocalRing.closedPoint O := by rw [hp₂w, hηP_s]
      have h1 := trdeg_le_of_hom_specialFiber K p₂ hp₂_over hw_s hpw_s
      exact (htrdeg_ηP.trans (htr_eq hp₂w hpw_s hηP_s)).trans h1
    exact ⟨hw_s, maximal_specialFiber_of_trdeg_ge K ΓX d htrdeg_bound_X hw_s hge⟩
  have hrp₂_over : (r ≫ p₂) ≫ pP = ΓY ↘ Spec (.of O) := by
    rw [Category.assoc, hp₂_over, hr_over]
  have hfin_rp₂ : ((r ≫ p₂) ⁻¹' {η_P}).Finite := by
    refine (finite_maximal_specialFiber K ΓY).subset ?_
    intro w hw_eq
    have hpw : (r ≫ p₂) w = η_P := hw_eq
    have hw_s : (ΓY ↘ Spec (.of O)) w = IsLocalRing.closedPoint O := by
      rw [← hrp₂_over, Scheme.Hom.comp_apply, hpw, hηP_s]
    have hge : (d : Cardinal) ≤
        (let _ := (specialFiberResidueFieldHom K ΓY hw_s).toAlgebra
         Algebra.trdeg κ (ΓY.residueField w)) := by
      have hpw_s : pP ((r ≫ p₂) w) = IsLocalRing.closedPoint O := by rw [hpw, hηP_s]
      have h1 := trdeg_le_of_hom_specialFiber K (r ≫ p₂) hrp₂_over hw_s hpw_s
      exact (htrdeg_ηP.trans (htr_eq hpw hpw_s hηP_s)).trans h1
    exact ⟨hw_s, maximal_specialFiber_of_trdeg_ge K ΓY d htrdeg_bound_Y hw_s hge⟩
  obtain ⟨U₁, hηU₁, hfinU₁⟩ :=
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton p₂ η_P hfin_p₂
  obtain ⟨U₂, hηU₂, hfinU₂⟩ :=
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton (r ≫ p₂) η_P hfin_rp₂
  let W₀ : (Spec (.of A)).Opens := jP ⁻¹ᵁ (U₁ ⊓ U₂)
  have hP₀W₀ : P₀ ∈ W₀ := ⟨hηU₁, hηU₂⟩
  obtain ⟨_, ⟨g, rfl⟩, hP₀Dg, hDgW₀⟩ :=
    (Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A))) hP₀W₀
  have hg : g ∉ gaussPrimeIdeal O d := hP₀Dg
  let Dg : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen g
  let hDg : IsAffineOpen Dg := IsAffineOpen.Spec_basicOpen (R := .of A) g
  let U : P.Opens := jP ''ᵁ Dg
  have hUaff : IsAffineOpen U := hDg.image_of_isOpenImmersion jP
  have hηU : η_P ∈ U := ⟨P₀, hP₀Dg, rfl⟩
  have hU_le₁ : U ≤ U₁ := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hDgW₀ ha).1
  have hU_le₂ : U ≤ U₂ := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hDgW₀ ha).2
  have _ : IsFinite (p₂ ∣_ U) := isFinite_morphismRestrict_of_le p₂ hU_le₁
  have _ : IsFinite ((r ≫ p₂) ∣_ U) := isFinite_morphismRestrict_of_le (r ≫ p₂) hU_le₂
  obtain ⟨hV₁aff, hfin_p₂U⟩ := isFinite_app_of_isFinite_restrict p₂ hUaff
  obtain ⟨hV₂aff, hfin_rp₂U⟩ := isFinite_app_of_isFinite_restrict (r ≫ p₂) hUaff
  let V₁ : ΓX.Opens := p₂ ⁻¹ᵁ U
  let V₂ : ΓY.Opens := (r ≫ p₂) ⁻¹ᵁ U
  have hV₂eq : r ⁻¹ᵁ V₁ = V₂ := rfl
  have hξ'V₁ : ξ' ∈ V₁ := by change p₂ ξ' ∈ U; rw [hp₂ξ']; exact hηU
  have _ : Nonempty V₁ := ⟨⟨ξ', hξ'V₁⟩⟩
  have _ : Nonempty V₂ := by
    obtain ⟨η₀, hη₀⟩ := hpre_ne
    let z₀ : r ⁻¹' {ξ'} := ePre.symm ⟨η₀, hη₀⟩
    have hz₀V₂ : z₀.1 ∈ V₂ := by
      change p₂ (r z₀.1) ∈ U
      rw [z₀.2, hp₂ξ']
      exact hηU
    exact ⟨⟨z₀.1, hz₀V₂⟩⟩
  -- Step 5: Ring-theoretic towers over `A_U = Γ(Spec A, D(g))` and `GaussLocalization`.
  let A_U := (Spec.structureSheaf A).1.obj (.op Dg)
  let B₁ := Γ(ΓX, V₁)
  let B₂ := Γ(ΓY, V₂)
  have _ : IsDomain B₁ := inferInstance
  have _ : IsDomain B₂ := inferInstance
  let e_jP : Γ(P, U) ≅ A_U := jP.appIso Dg
  let f_U1 : A_U →+* B₁ := (e_jP.inv ≫ p₂.app U).hom
  let f_12 : B₁ →+* B₂ := (r.app V₁).hom
  let f_U2 : A_U →+* B₂ := f_12.comp f_U1
  let f_A1 : A →+* B₁ := f_U1.comp (algebraMap A A_U)
  let f_A2 : A →+* B₂ := f_12.comp f_A1
  let f_O1 : O →+* B₁ := f_A1.comp (algebraMap O A)
  let f_O2 : O →+* B₂ := f_A2.comp (algebraMap O A)
  let _ : Algebra A_U B₁ := f_U1.toAlgebra
  let _ : Algebra B₁ B₂ := f_12.toAlgebra
  let _ : Algebra A_U B₂ := f_U2.toAlgebra
  let _ : Algebra A B₁ := f_A1.toAlgebra
  let _ : Algebra A B₂ := f_A2.toAlgebra
  let _ : Algebra O B₁ := f_O1.toAlgebra
  let _ : Algebra O B₂ := f_O2.toAlgebra
  have _ : IsScalarTower A A_U B₁ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower O A B₁ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A B₁ B₂ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A A_U B₂ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower O A B₂ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite A_U B₁ := by
    have hinv : e_jP.inv.hom.Finite :=
      RingHom.Finite.of_surjective _ e_jP.symm.commRingCatIsoToRingEquiv.surjective
    exact hfin_p₂U.comp hinv
  have _ : Module.Finite A_U B₂ := by
    have hf : f_U2 = (e_jP.inv ≫ (r ≫ p₂).app U).hom := by
      ext x
      change r.app V₁ (p₂.app U (e_jP.inv x)) = (r ≫ p₂).app U (e_jP.inv x)
      rfl
    have hinv : e_jP.inv.hom.Finite :=
      RingHom.Finite.of_surjective _ e_jP.symm.commRingCatIsoToRingEquiv.surjective
    change f_U2.Finite
    rw [hf]
    exact hfin_rp₂U.comp hinv
  -- Identify `f_O1` and `f_O2` with `baseRingToOpen`.
  have hfO1_eq : ∀ c : O, f_O1 c =
      (ΓX ↘ Spec (.of O)).appLE ⊤ V₁ le_top ((Scheme.ΓSpecIso (.of O)).inv c) := fun c ↦ by
    have hp₀_nat : (Scheme.ΓSpecIso (.of A)).inv (algebraMap O A c) =
        p₀.appTop ((Scheme.ΓSpecIso (.of O)).inv c) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap O A))) c)
    have h1 : algebraMap A A_U (algebraMap O A c) =
        p₀.appLE ⊤ Dg le_top ((Scheme.ΓSpecIso (.of O)).inv c) := by
      rw [← spec_basicOpen_algebraMap_eq g]
      change (Spec (.of A)).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso (.of A)).inv (algebraMap O A c)) = _
      rw [hp₀_nat]
      rfl
    have h2 : p₀.appLE ⊤ Dg le_top = pP.appLE ⊤ U le_top ≫ e_jP.hom := by
      rw [← hjP_pP, jP.appIso_hom' Dg]
      exact (Scheme.Hom.appLE_comp_appLE jP pP ⊤ U Dg le_top (jP.preimage_image_eq Dg).ge).symm
    change p₂.app U (e_jP.inv (algebraMap A A_U (algebraMap O A c))) = _
    rw [h1]
    have h3 : (pP.appLE ⊤ U le_top ≫ e_jP.hom ≫ e_jP.inv ≫ p₂.app U)
        ((Scheme.ΓSpecIso (.of O)).inv c) =
        (pP.appLE ⊤ U le_top ≫ p₂.app U) ((Scheme.ΓSpecIso (.of O)).inv c) := by
      rw [Iso.hom_inv_id_assoc]
    have h4 : pP.appLE ⊤ U le_top ≫ p₂.app U = (ΓX ↘ Spec (.of O)).appLE ⊤ V₁ le_top := by
      rw [← hp₂_over, p₂.app_eq_appLE]
      exact Scheme.Hom.appLE_comp_appLE p₂ pP ⊤ U V₁ le_top le_rfl
    calc p₂.app U (e_jP.inv (p₀.appLE ⊤ Dg le_top ((Scheme.ΓSpecIso (.of O)).inv c)))
        = (pP.appLE ⊤ U le_top ≫ e_jP.hom ≫ e_jP.inv ≫ p₂.app U)
            ((Scheme.ΓSpecIso (.of O)).inv c) := by rw [h2]; rfl
      _ = (pP.appLE ⊤ U le_top ≫ p₂.app U) ((Scheme.ΓSpecIso (.of O)).inv c) := h3
      _ = (ΓX ↘ Spec (.of O)).appLE ⊤ V₁ le_top ((Scheme.ΓSpecIso (.of O)).inv c) := by rw [h4]
  have hfO2_eq : ∀ c : O, f_O2 c =
      (ΓY ↘ Spec (.of O)).appLE ⊤ V₂ le_top ((Scheme.ΓSpecIso (.of O)).inv c) := fun c ↦ by
    change r.app V₁ (f_O1 c) = _
    rw [hfO1_eq c]
    have h : (ΓX ↘ Spec (.of O)).appLE ⊤ V₁ le_top ≫ r.app V₁ =
        (ΓY ↘ Spec (.of O)).appLE ⊤ V₂ le_top := by
      rw [← hr_over, r.app_eq_appLE]
      exact Scheme.Hom.appLE_comp_appLE r (ΓX ↘ Spec (.of O)) ⊤ V₁ V₂ le_top le_rfl
    exact ConcreteCategory.congr_hom h ((Scheme.ΓSpecIso (.of O)).inv c)
  have _ : FaithfulSMul O B₁ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro c₁ c₂ hEq
    have hg1 := congrArg (ΓX.presheaf.germ V₁ ξ' hξ'V₁) hEq
    change ΓX.presheaf.germ V₁ ξ' hξ'V₁ (f_O1 c₁) = ΓX.presheaf.germ V₁ ξ' hξ'V₁ (f_O1 c₂) at hg1
    rw [hfO1_eq c₁, hfO1_eq c₂, germ_isUnit_to_base V₁ hξ'V₁ c₁,
      germ_isUnit_to_base V₁ hξ'V₁ c₂] at hg1
    have hff1 : algebraMap O ΓX.functionField c₁ = algebraMap O ΓX.functionField c₂ := by
      have hst := congrArg (algebraMap (ΓX.presheaf.stalk ξ') ΓX.functionField) hg1
      rw [← IsScalarTower.algebraMap_apply O (ΓX.presheaf.stalk ξ') ΓX.functionField c₁,
        ← IsScalarTower.algebraMap_apply O (ΓX.presheaf.stalk ξ') ΓX.functionField c₂] at hst
      exact hst
    have hK : algebraMap K X.functionField (c₁ : K) = algebraMap K X.functionField (c₂ : K) := by
      have hinv : ∀ y : 𝒳.functionField,
          inv p₁.functionFieldMap (p₁.functionFieldMap y) = y := fun y ↦
        ConcreteCategory.congr_hom (IsIso.hom_inv_id p₁.functionFieldMap) y
      have h1 : jX.functionFieldMap (inv p₁.functionFieldMap (algebraMap O ΓX.functionField c₁)) =
          algebraMap K X.functionField (c₁ : K) := by
        have hp := functionFieldMap_over_baseRing p₁ rfl c₁
        rw [← hp, hinv]
        exact functionFieldMap_baseRing_compat O.subtype jX h𝒳.isPullback.w c₁
      have h2 : jX.functionFieldMap (inv p₁.functionFieldMap (algebraMap O ΓX.functionField c₂)) =
          algebraMap K X.functionField (c₂ : K) := by
        have hp := functionFieldMap_over_baseRing p₁ rfl c₂
        rw [← hp, hinv]
        exact functionFieldMap_baseRing_compat O.subtype jX h𝒳.isPullback.w c₂
      rw [← h1, ← h2, hff1]
    exact Subtype.ext ((algebraMap K X.functionField).injective hK)
  have _ : FaithfulSMul B₁ B₂ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    change Function.Injective (r.app V₁).hom
    rw [r.app_eq_appLE]
    exact r.appLE_injective_of_isDominant V₁ V₂ le_rfl
  -- Fraction fields `K₁ = ΓX.functionField`, `K₂ = ΓY.functionField`.
  have _ : IsFractionRing B₁ ΓX.functionField :=
    functionField_isFractionRing_of_isAffineOpen ΓX V₁ hV₁aff
  have _ : IsFractionRing B₂ ΓY.functionField :=
    functionField_isFractionRing_of_isAffineOpen ΓY V₂ hV₂aff
  let _ : Algebra ΓX.functionField ΓY.functionField := r.functionFieldMap.hom.toAlgebra
  let _ : Algebra B₁ ΓY.functionField :=
    (r.functionFieldMap.hom.comp (algebraMap B₁ ΓX.functionField)).toAlgebra
  have _ : IsScalarTower B₁ ΓX.functionField ΓY.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower B₁ B₂ ΓY.functionField := .of_algebraMap_eq fun b ↦
    ConcreteCategory.congr_hom (r.germToFunctionField_functionFieldMap V₁) b
  -- Prime `p₁_id` at `ξ'` lies over `gaussPrimeIdeal O d`.
  let p₁_id : Ideal B₁ := (hV₁aff.primeIdealOf ⟨ξ', hξ'V₁⟩).asIdeal
  have hp₁_over : p₁_id.LiesOver (gaussPrimeIdeal O d) := by
    rw [Ideal.liesOver_iff]
    change gaussPrimeIdeal O d = p₁_id.comap f_A1
    have h1 := IsAffineOpen.comap_primeIdealOf_appLE (f := p₂) U hUaff V₁ hV₁aff le_rfl hξ'V₁
    have h2 := IsAffineOpen.comap_primeIdealOf_appLE (f := jP) U hUaff Dg hDg
      (jP.preimage_image_eq Dg).ge hP₀Dg
    have hp₂ξ'U : p₂ ξ' ∈ U := hξ'V₁
    have h3 : (hV₁aff.primeIdealOf ⟨ξ', hξ'V₁⟩).comap (p₂.app U).hom =
        hUaff.primeIdealOf ⟨η_P, hηU⟩ := by
      have heq : (⟨p₂ ξ', hp₂ξ'U⟩ : U) = ⟨η_P, hηU⟩ := Subtype.ext hp₂ξ'
      rw [p₂.app_eq_appLE]
      exact h1.trans (congrArg hUaff.primeIdealOf heq)
    have h4 : (hDg.primeIdealOf ⟨P₀, hP₀Dg⟩).comap e_jP.hom.hom =
        hUaff.primeIdealOf ⟨η_P, hηU⟩ := by
      change (hDg.primeIdealOf ⟨P₀, hP₀Dg⟩).comap (jP.appIso Dg).hom.hom = _
      rw [jP.appIso_hom' Dg]
      exact h2
    have h5 : (hUaff.primeIdealOf ⟨η_P, hηU⟩).comap e_jP.inv.hom =
        hDg.primeIdealOf ⟨P₀, hP₀Dg⟩ := by
      rw [← h4]
      apply PrimeSpectrum.ext
      ext x
      have hinv : e_jP.hom (e_jP.inv x) = x := ConcreteCategory.congr_hom e_jP.inv_hom_id x
      change e_jP.hom (e_jP.inv x) ∈ (hDg.primeIdealOf ⟨P₀, hP₀Dg⟩).asIdeal ↔ _
      rw [hinv]
      exact Iff.rfl
    have h6 : p₁_id.comap f_U1 = (hDg.primeIdealOf ⟨P₀, hP₀Dg⟩).asIdeal := by
      change p₁_id.comap ((p₂.app U).hom.comp e_jP.inv.hom) = _
      rw [← Ideal.comap_comap]
      have h3' : p₁_id.comap (p₂.app U).hom = (hUaff.primeIdealOf ⟨η_P, hηU⟩).asIdeal :=
        congrArg PrimeSpectrum.asIdeal h3
      rw [h3']
      exact congrArg PrimeSpectrum.asIdeal h5
    change gaussPrimeIdeal O d = p₁_id.comap (f_U1.comp (algebraMap A A_U))
    rw [← Ideal.comap_comap, h6]
    exact (spec_basicOpen_primeIdealOf_comap g hP₀Dg).symm
  -- Bijection `ePrimes : (r ⁻¹' {ξ'}) ≃ p₁_id.primesOver B₂`.
  let ePrimes : (r ⁻¹' {ξ'}) ≃ p₁_id.primesOver B₂ :=
    { toFun := fun ⟨z, hz⟩ ↦
        have hzV₂ : z ∈ V₂ := by change p₂ (r z) ∈ U; rw [hz, hp₂ξ']; exact hηU
        ⟨(hV₂aff.primeIdealOf ⟨z, hzV₂⟩).asIdeal, ⟨(hV₂aff.primeIdealOf ⟨z, hzV₂⟩).isPrime, by
          rw [Ideal.liesOver_iff]
          have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := r) V₁ hV₁aff V₂ hV₂aff
            le_rfl hzV₂
          have hrz : r z ∈ V₁ := hzV₂
          have heq : (⟨r z, hrz⟩ : V₁) = ⟨ξ', hξ'V₁⟩ := Subtype.ext hz
          change p₁_id = (hV₂aff.primeIdealOf ⟨z, hzV₂⟩).asIdeal.comap (r.app V₁).hom
          rw [r.app_eq_appLE]
          exact (congrArg PrimeSpectrum.asIdeal (hcomap.trans
            (congrArg hV₁aff.primeIdealOf heq))).symm⟩⟩
      invFun := fun ⟨q, hq_prime, hq_over⟩ ↦
        let pt : V₂ := hV₂aff.isoSpec.inv ⟨q, hq_prime⟩
        ⟨pt.1, by
          have hpr : hV₂aff.primeIdealOf pt = ⟨q, hq_prime⟩ := by
            change (hV₂aff.isoSpec.inv ≫ hV₂aff.isoSpec.hom) ⟨q, hq_prime⟩ = ⟨q, hq_prime⟩
            rw [Iso.inv_hom_id]; rfl
          have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := r) V₁ hV₁aff V₂ hV₂aff
            le_rfl pt.2
          have hrpt : r pt.1 ∈ V₁ := pt.2
          have hcr : hV₁aff.primeIdealOf ⟨r pt.1, hrpt⟩ = hV₁aff.primeIdealOf ⟨ξ', hξ'V₁⟩ := by
            rw [← hcomap]
            have hpt_eta : (⟨pt.1, pt.2⟩ : V₂) = pt := rfl
            rw [hpt_eta, hpr]
            apply PrimeSpectrum.ext
            have hov : p₁_id = q.comap (r.app V₁).hom := Ideal.over_def q p₁_id
            rw [r.app_eq_appLE] at hov
            exact hov.symm
          have hval := congrArg hV₁aff.fromSpec hcr
          rwa [hV₁aff.fromSpec_primeIdealOf, hV₁aff.fromSpec_primeIdealOf] at hval⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        have hzV₂ : z ∈ V₂ := by change p₂ (r z) ∈ U; rw [hz, hp₂ξ']; exact hηU
        exact hV₂aff.fromSpec_primeIdealOf ⟨z, hzV₂⟩
      right_inv := fun ⟨q, hq_prime, _⟩ ↦ Subtype.ext <| by
        change ((hV₂aff.isoSpec.inv ≫ hV₂aff.isoSpec.hom) ⟨q, hq_prime⟩).asIdeal = q
        rw [Iso.inv_hom_id]; rfl }
  -- Apply `GaussLocalization.sum_length_mul_inertiaDeg_away_gauss`!
  obtain ⟨_, hmain⟩ := sum_length_mul_inertiaDeg_away_gauss (O := O) (A_U := A_U)
    (B₁ := B₁) (B₂ := B₂) (K₁ := ΓX.functionField) (K₂ := ΓY.functionField) g hg p₁_id
  let _ : Fintype (r ⁻¹' {ξ'}) := Fintype.ofEquiv (ψ ⁻¹' {ξ}) ePre.symm
  let _ : Fintype (p₁_id.primesOver B₂) := Fintype.ofEquiv (r ⁻¹' {ξ'}) ePrimes
  have hsum_gauss := hmain
  -- Match LHS via `ePre` and `ePrimes`, and match RHS.
  have hRHS_len :
      (Module.length (Localization.AtPrime p₁_id)
        (Localization.AtPrime p₁_id ⧸
          (IsLocalRing.maximalIdeal O).map (algebraMap O (Localization.AtPrime p₁_id)))).toNat =
      p𝒳.fiberMultiplicity ξ := by
    have hmaxX' : Maximal (fun w : ΓX ↦ (ΓX ↘ Spec (.of O)) w = IsLocalRing.closedPoint O) ξ' := by
      have h1 : (d : Cardinal) ≤
          (let _ := (specialFiberResidueFieldHom K ΓX hξ'_s).toAlgebra
           Algebra.trdeg κ (ΓX.residueField ξ')) := by
        have hpw : pP (p₂ ξ') = IsLocalRing.closedPoint O := by rw [hp₂ξ', hηP_s]
        have h := trdeg_le_of_hom_specialFiber K p₂ hp₂_over hξ'_s hpw
        exact (htrdeg_ηP.trans (htr_eq hp₂ξ' hpw hηP_s)).trans h
      exact maximal_specialFiber_of_trdeg_ge K ΓX d htrdeg_bound_X hξ'_s h1
    rw [← hmultX]
    exact stalk_length_eq_fiberMultiplicity hV₁aff hξ'V₁ hξ'_s hmaxX' fun c ↦ by
      change ΓX.presheaf.germ V₁ ξ' hξ'V₁ (f_O1 c) = _
      rw [hfO1_eq c]
      exact germ_isUnit_to_base V₁ hξ'V₁ c
  have hRHS_deg : SchemeWeilDivisor.functionFieldDegree φ =
      Module.finrank ΓX.functionField ΓY.functionField :=
    functionFieldDegree_eq_of_comm_isIso φ jX jY ψ hcomm p₁ q₁ r hcommY
  have hterm : ∀ z : r ⁻¹' {ξ'},
      (Module.length (Localization.AtPrime (ePrimes z).1)
        (Localization.AtPrime (ePrimes z).1 ⧸
          (IsLocalRing.maximalIdeal O).map
            (algebraMap O (Localization.AtPrime (ePrimes z).1)))).toNat *
        (ePrimes z).1.inertiaDeg B₁ =
      p𝒴.fiberMultiplicity (ePre z).1 *
        Module.finrank (ψ.residueFieldMap (ePre z).1).hom.fieldRange
          (𝒴.residueField (ePre z).1) := fun ⟨z, hz⟩ ↦ by
    have hzV₂ : z ∈ V₂ := by change p₂ (r z) ∈ U; rw [hz, hp₂ξ']; exact hηU
    have hqzV : q₁ z ∈ VY := by
      change ψ (q₁ z) ∈ V
      rw [← Scheme.Hom.comp_apply, hcommY, Scheme.Hom.comp_apply, hz, hp₁ξ']
      exact hξV
    have hη_mem : q₁ z ∈ ψ ⁻¹' {ξ} := (ePre ⟨z, hz⟩).2
    obtain ⟨hη_s, hη_max, _⟩ := hpre_pt (q₁ z) hη_mem
    have hz_s : (ΓY ↘ Spec (.of O)) z = IsLocalRing.closedPoint O := hη_s
    have hz_max : Maximal (fun w : ΓY ↦ (ΓY ↘ Spec (.of O)) w = IsLocalRing.closedPoint O) z :=
      (maximal_iff_of_isIso_restrict (S := Spec (.of O)) q₁ rfl VY hqzV
        (IsLocalRing.closedPoint O)).mpr hη_max
    have hlen_z :
        (Module.length (Localization.AtPrime (ePrimes ⟨z, hz⟩).1)
          (Localization.AtPrime (ePrimes ⟨z, hz⟩).1 ⧸
            (IsLocalRing.maximalIdeal O).map
              (algebraMap O (Localization.AtPrime (ePrimes ⟨z, hz⟩).1)))).toNat =
        p𝒴.fiberMultiplicity (q₁ z) := by
      have h1 := stalk_length_eq_fiberMultiplicity hV₂aff hzV₂ hz_s hz_max fun c ↦ by
        change ΓY.presheaf.germ V₂ z hzV₂ (f_O2 c) = _
        rw [hfO2_eq c]
        exact germ_isUnit_to_base V₂ hzV₂ c
      exact h1.trans (fiberMultiplicity_eq_of_isIso_restrict (S := Spec (.of O)) q₁ rfl VY hqzV)
    have hinert_z :
        (ePrimes ⟨z, hz⟩).1.inertiaDeg B₁ =
          Module.finrank (ψ.residueFieldMap (q₁ z)).hom.fieldRange (𝒴.residueField (q₁ z)) := by
      have h1 := inertiaDeg_eq_residueDegree r hV₁aff hV₂aff hzV₂
      have _ : IsIso (q₁.residueFieldMap z) :=
        isIso_residueFieldMap_of_isIso_restrict q₁ VY hqzV
      have _ : IsIso (p₁.residueFieldMap (r z)) :=
        isIso_residueFieldMap_of_isIso_restrict p₁ V (by rw [hz, hp₁ξ']; exact hξV)
      exact h1.trans (residueDegree_eq_of_comm_square r q₁ p₁ ψ hcommY z)
    exact congrArg₂ (· * ·) hlen_z hinert_z
  calc ∑ η : ψ ⁻¹' {ξ},
        p𝒴.fiberMultiplicity η.1 *
          Module.finrank (ψ.residueFieldMap η.1).hom.fieldRange (𝒴.residueField η.1)
      = ∑ z : r ⁻¹' {ξ'},
          p𝒴.fiberMultiplicity (ePre z).1 *
            Module.finrank (ψ.residueFieldMap (ePre z).1).hom.fieldRange
              (𝒴.residueField (ePre z).1) :=
        (Fintype.sum_equiv ePre _ _ fun _ ↦ rfl).symm
    _ = ∑ z : r ⁻¹' {ξ'},
          (Module.length (Localization.AtPrime (ePrimes z).1)
            (Localization.AtPrime (ePrimes z).1 ⧸
              (IsLocalRing.maximalIdeal O).map
                (algebraMap O (Localization.AtPrime (ePrimes z).1)))).toNat *
            (ePrimes z).1.inertiaDeg B₁ :=
        Finset.sum_congr rfl fun z _ ↦ (hterm z).symm
    _ = ∑ p₂ : p₁_id.primesOver B₂,
          (Module.length (Localization.AtPrime p₂.1)
            (Localization.AtPrime p₂.1 ⧸
              (IsLocalRing.maximalIdeal O).map
                (algebraMap O (Localization.AtPrime p₂.1)))).toNat *
            p₂.1.inertiaDeg B₁ :=
        Fintype.sum_equiv ePrimes _ _ fun _ ↦ rfl
    _ = Module.finrank ΓX.functionField ΓY.functionField *
          (Module.length (Localization.AtPrime p₁_id)
            (Localization.AtPrime p₁_id ⧸
              (IsLocalRing.maximalIdeal O).map
                (algebraMap O (Localization.AtPrime p₁_id)))).toNat := hsum_gauss
    _ = SchemeWeilDivisor.functionFieldDegree φ * p𝒳.fiberMultiplicity ξ := by
        rw [hRHS_deg, hRHS_len]

end AlgebraicGeometry.FiberMultiplicity
