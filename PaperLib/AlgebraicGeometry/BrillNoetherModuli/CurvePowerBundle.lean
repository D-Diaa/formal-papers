/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Curves.Cohomology
public import TauCeti.AlgebraicGeometry.Curves.HighDegree
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerScheme
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerSpec
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ThetaChern

/-!
# Poincaré Bundle, Pushforward Filtration, and Brill–Noether Evaluation Morphism on `C^n`

For a regular proper curve `C` of genus `g ≥ 1` over an algebraically closed field `k`, a base
point `P₀ : Spec k ⟶ C`, and `f` points `R : Fin f → (Spec k ⟶ C)`, this module constructs on
`X = C^n` and `Y = C^{n+1}` (with projection `π : Y ⟶ X` and second projection `q : Y ⟶ C`):

1. **Poincaré line bundle tower** `poincareSheaf`: `𝒫_0 = q^* 𝒪_C((2g - 1) P₀)` and
   `𝒫_{m+1} = 𝒫_m ⊗ 𝒪_Y(Γ_m)` along the diagonal graphs
   `Γ_m = diagEmbed (m.castSucc < last n)`.
2. **Higher vanishing and pushforward filtration**: inductively proving
   `H^{j+1}(π⁻¹ W, 𝒫_m) = 0` for every affine open `W ⊆ X` and `j : ℕ`, and constructing
   a line-bundle filtration of `ℰ_n = π_* 𝒫_n` of rank `g + n`, whose quotients after twisting
   by `S_n = ⨂_i p_i^* 𝒪_C(-P₀)` have Chern classes `brillChernRoots g n j`.
3. **Brill–Noether vector bundle evaluation map**: setting `E₀ = (ℰ_n ⊗ S_n)ᵛ`,
   `F₀ = ⨁_{r : Fin f} (S_n ⊗ c_r^* 𝒫_n)`, and `φ : E₀ᵛ ⟶ F₀` induced by restricting sections
   of `𝒫_n` along the point sections `c_r = insertPoint (Fin.last n) (R r)`, together with a
   specification `brillSpecVal : FlagVar (g + n) f 0 → CurveLineBundleSpec k C n` matching
   `baseFlagVal M N` and sending `eVar j ↦ -brillChernRoots g n j.rev`, `fVar r ↦ 0`.

## Main declarations

- `pushforwardSectionEval`, `subsingleton_cohomologyOn_pushforward_closedImmersion`,
  `shortExact_pushforward_of_subsingleton_cohomologyOn_one`, `hasLineBundleFiltration_biproduct`,
  `invTensorPow`, `invTensorFin`: pushforward section restriction, exactness, and tensor helpers.
- `poincareStep`, `poincareSheaf`, `poincareStepSpec`, `poincareFiltQuot`,
  `poincareStep_vanishing_and_filtration`: Poincaré line-bundle tower, affine-preimage higher
  cohomology vanishing, and pushforward line-bundle filtration.
- `twistSheaf`, `poincarePushforward`, `twistedPushforward`, `brillSourceDual`,
  `brillSourceFilt`, `brillTargetBundle`, `brillTargetFilt`, `brillEvalRaw`, `brillEvalHom`:
  twisted source and target bundles and the Brill–Noether evaluation morphism.
- `brillSpecVal`, `toLineBundleClass_brillSpecVal`, `neg_toCohom_brillSpecVal_eVar`,
  `neg_toCohom_brillSpecVal_fVar`: `CurveLineBundleSpec` valuation and `-c₁` root computation.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerCohom
open AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
open AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
open AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler.CurveLineBundleSpec
open scoped PaperLib.AlgebraicGeometry.Curves

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

universe u

namespace AlgebraicGeometry.BrillNoetherModuli.CurvePowerBundle

/-! ### Section 1: Pushforward Section Evaluation, Exactness, and Invertible Tensor Helpers -/

section PushforwardHelpers

/-- Explicit restriction morphism `π_* M ⟶ c^* M` for a section `c : X ⟶ Y` of `π`. -/
def pushforwardSectionEval {X Y : Scheme.{u}} (π : Y ⟶ X) (c : X ⟶ Y) (h : c ≫ π = 𝟙 X)
    (M : Y.Modules) :
    (Scheme.Modules.pushforward π).obj M ⟶ (Scheme.Modules.pullback c).obj M :=
  (Scheme.Modules.pushforward π).map ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app M) ≫
    (Scheme.Modules.pushforwardComp c π).hom.app ((Scheme.Modules.pullback c).obj M) ≫
    (Scheme.Modules.pushforwardCongr h).hom.app ((Scheme.Modules.pullback c).obj M) ≫
    (Scheme.Modules.pushforwardId X).hom.app ((Scheme.Modules.pullback c).obj M)

/-- Evaluating `pushforwardSectionEval π c h M` on a section over `U` agrees with pulling back the
section along `c` from `π ⁻¹ᵁ U` to `U`. -/
lemma pushforwardSectionEval_app {X Y : Scheme.{u}} (π : Y ⟶ X) (c : X ⟶ Y)
    (h : c ≫ π = 𝟙 X)
    (M : Y.Modules) (U : X.Opens) (s : Γ(M, π ⁻¹ᵁ U)) :
    (pushforwardSectionEval π c h M).app U s =
      c.pullbackSectionsLE M (π ⁻¹ᵁ U) U
        (by change U ≤ (c ≫ π) ⁻¹ᵁ U; simp [h]) s := by
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  dsimp only [pushforwardSectionEval]
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardId_hom_app_app]
  change (((Scheme.Modules.pullback c).obj M).presheaf.map (eqToHom _).op)
      ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app M).app (π ⁻¹ᵁ U)) s) = _
  congr 2

/-- If `i : Z ⟶ Y` is a closed immersion and `i ⁻¹ᵁ V` is affine, then `i_* M` has vanishing
higher cohomology on `V` for every quasi-coherent `M` on `Z`. -/
theorem subsingleton_cohomologyOn_pushforward_closedImmersion
    {Y Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (M : Z.Modules) [M.IsQuasicoherent]
    (V : Y.Opens) (hW : IsAffineOpen (i ⁻¹ᵁ V)) (j : ℕ) :
    Subsingleton (cohomologyOn ((Scheme.Modules.pushforward i).obj M) (j + 1) V) := by
  let W := i ⁻¹ᵁ V
  have hAffW : IsAffine W.toScheme := hW
  have _ : IsClosedImmersion (i ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict i V).flip inferInstance
  have hQC : (M.restrict W.ι).IsQuasicoherent := inferInstance
  have hsubW : Subsingleton (Cohomology (M.restrict W.ι) (j + 1)) :=
    Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (M.restrict W.ι) j
  have hsubPush : Subsingleton (Cohomology ((Scheme.Modules.pushforward (i ∣_ V)).obj
      (M.restrict W.ι)) (j + 1)) :=
    (TauCeti.AlgebraicGeometry.cohomologyPushforwardIso (i ∣_ V) (M.restrict W.ι)
      (j + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hsubW
  have hsubRes : Subsingleton (Cohomology (((Scheme.Modules.pushforward i).obj M).restrict V.ι)
      (j + 1)) :=
    ((cohomologyFunctor V.toScheme (j + 1)).mapIso
      ((TauCeti.AlgebraicGeometry.restrictPushforwardIso i V).app M)).addCommGroupIsoToAddEquiv
      |>.toEquiv.subsingleton_congr.mpr hsubPush
  have hV : V.ι.opensRange = V := Scheme.Opens.opensRange_ι V
  have hsubOn := (Scheme.Modules.cohomologyOnOpensRangeIso V.ι
      ((Scheme.Modules.pushforward i).obj M) (j + 1)).addCommGroupIsoToAddEquiv.toEquiv
      |>.subsingleton_congr.mpr hsubRes
  exact hV ▸ hsubOn

/-- Restricting a short exact sequence of quasi-coherent sheaves to an open subscheme preserves
short exactness. -/
private lemma shortExact_restrict_open {Y : Scheme.{u}} (V : Y.Opens)
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] :
    (S.map (Scheme.Modules.restrictFunctor V.ι)).ShortExact := by
  have hPb : (S.map (Scheme.Modules.pullback V.ι)).ShortExact :=
    V.ι.shortExact_map_pullback_of_flat S hS
  let e : S.map (Scheme.Modules.restrictFunctor V.ι) ≅
      S.map (Scheme.Modules.pullback V.ι) :=
    ShortComplex.isoMk
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app S.X₁)
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app S.X₂)
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app S.X₃)
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).hom.naturality S.f).symm
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).hom.naturality S.g).symm
  exact ShortComplex.shortExact_of_iso e.symm hPb

/-- Epimorphism half of `shortExact_pushforward_of_subsingleton_cohomologyOn_one`. -/
private lemma epi_pushforward_of_subsingleton_cohomologyOn_one
    {X Y : Scheme.{u}} (π : Y ⟶ X) {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent]
    (hvan : ∀ W : X.Opens, IsAffineOpen W →
      Subsingleton (cohomologyOn S.X₁ 1 (π ⁻¹ᵁ W))) :
    Epi ((Scheme.Modules.pushforward π).map S.g) := by
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun W hW ↦ ?_
  let V := π ⁻¹ᵁ W
  have hV : V.ι.opensRange = V := Scheme.Opens.opensRange_ι V
  have hsubOn : Subsingleton (cohomologyOn S.X₁ 1 V.ι.opensRange) := hV.symm ▸ hvan W hW
  have hsub1 : Subsingleton (Cohomology (S.X₁.restrict V.ι) 1) :=
    (Scheme.Modules.cohomologyOnOpensRangeIso V.ι S.X₁
      1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp hsubOn
  have hsubPb1 : Subsingleton (Cohomology ((Scheme.Modules.pullback V.ι).obj S.X₁) 1) :=
    ((cohomologyFunctor V.toScheme 1).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app S.X₁)).addCommGroupIsoToAddEquiv
      |>.toEquiv.subsingleton_congr.mp hsub1
  have hPb : (S.map (Scheme.Modules.pullback V.ι)).ShortExact :=
    V.ι.shortExact_map_pullback_of_flat S hS
  have hsurjTop : Function.Surjective (((Scheme.Modules.pullback V.ι).map S.g).app ⊤) :=
    sections_surjective hPb hsubPb1
  have hbij2 := Scheme.Modules.bijective_pullbackSectionsLE_ι S.X₂ V ⊤ rfl
  have hbij3 := Scheme.Modules.bijective_pullbackSectionsLE_ι S.X₃ V ⊤ rfl
  intro (y : Γ(S.X₃, V))
  obtain ⟨xTop, hxTop⟩ := hsurjTop (V.ι.pullbackSectionsLE S.X₃ V ⊤ (by simp) y)
  obtain ⟨x, hx⟩ := hbij2.2 xTop
  refine ⟨x, ?_⟩
  change S.g.app V x = y
  apply hbij3.1
  rw [← Scheme.Hom.pullbackSectionsLE_naturality, hx, hxTop]

/-- If `S` is short exact of quasi-coherent sheaves on `Y` and `H¹(π⁻¹ W, S.X₁) = 0`
for every affine open `W ⊆ X`, then `π_* S` is short exact on `X`. -/
theorem shortExact_pushforward_of_subsingleton_cohomologyOn_one
    {X Y : Scheme.{u}} (π : Y ⟶ X) {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent]
    (hvan : ∀ W : X.Opens, IsAffineOpen W →
      Subsingleton (cohomologyOn S.X₁ 1 (π ⁻¹ᵁ W))) :
    (S.map (Scheme.Modules.pushforward π)).ShortExact := by
  have hAdj := Scheme.Modules.pullbackPushforwardAdjunction π
  have _ := hS.mono_f
  have hhom0 : ∀ {Z : X.Modules} {W : Y.Modules}, (hAdj.homEquiv Z W).symm 0 = 0 := fun {Z W} ↦ by
    have h := hAdj.homEquiv_naturality_right_symm (0 : Z ⟶ (Scheme.Modules.pushforward π).obj W)
      (0 : W ⟶ W)
    rw [zero_comp, comp_zero] at h
    exact h
  have hmono : Mono ((Scheme.Modules.pushforward π).map S.f) :=
    ⟨fun {Z} a b hab ↦ (hAdj.homEquiv Z S.X₁).symm.injective <| (cancel_mono S.f).mp <| by
      rw [← hAdj.homEquiv_naturality_right_symm, ← hAdj.homEquiv_naturality_right_symm, hab]⟩
  have hkerLift : ∀ {Z : X.Modules} (φ : Z ⟶ (Scheme.Modules.pushforward π).obj S.X₂),
      φ ≫ (S.map (Scheme.Modules.pushforward π)).g = 0 →
      (hAdj.homEquiv Z S.X₂).symm φ ≫ S.g = 0 := fun {Z} φ hφ ↦ by
    have hφ' : φ ≫ (Scheme.Modules.pushforward π).map S.g = 0 := hφ
    rw [← hAdj.homEquiv_naturality_right_symm, hφ', hhom0]
  have hker : IsLimit (KernelFork.ofι ((Scheme.Modules.pushforward π).map S.f)
      (S.map (Scheme.Modules.pushforward π)).zero) :=
    KernelFork.IsLimit.ofι _ _
      (fun {Z} φ hφ ↦ (hAdj.homEquiv Z S.X₁)
        (KernelFork.IsLimit.lift' hS.fIsKernel ((hAdj.homEquiv Z S.X₂).symm φ)
          (hkerLift φ hφ)).1)
      (fun {Z} φ hφ ↦ (hAdj.homEquiv Z S.X₂).symm.injective <| by
        rw [hAdj.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
        exact (KernelFork.IsLimit.lift' hS.fIsKernel ((hAdj.homEquiv Z S.X₂).symm φ)
          (hkerLift φ hφ)).2)
      (fun {Z} φ hφ m hm ↦ (cancel_mono ((Scheme.Modules.pushforward π).map S.f)).mp <| by
        refine hm.trans ((hAdj.homEquiv Z S.X₂).symm.injective ?_).symm
        rw [hAdj.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
        exact (KernelFork.IsLimit.lift' hS.fIsKernel ((hAdj.homEquiv Z S.X₂).symm φ)
          (hkerLift φ hφ)).2)
  exact {
    exact := ShortComplex.exact_of_f_is_kernel _ hker
    mono_f := hmono
    epi_g := epi_pushforward_of_subsingleton_cohomologyOn_one π hS hvan
  }

/-- If `0 → A → B → C → 0` is short exact on `Y` with `A, B` quasi-coherent, and `A, C`
have vanishing `H^{j+1}` on an open `V ⊆ Y`, then `B` also has vanishing `H^{j+1}` on `V`. -/
theorem subsingleton_cohomologyOn_mid_of_shortExact
    {Y : Scheme.{u}} {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] (V : Y.Opens) (j : ℕ)
    (h₁ : Subsingleton (cohomologyOn S.X₁ j V))
    (h₃ : Subsingleton (cohomologyOn S.X₃ j V)) :
    Subsingleton (cohomologyOn S.X₂ j V) := by
  have hV : V.ι.opensRange = V := Scheme.Opens.opensRange_ι V
  have h1 : Subsingleton (Cohomology (S.X₁.restrict V.ι) j) :=
    (Scheme.Modules.cohomologyOnOpensRangeIso V.ι S.X₁
      j).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp (hV.symm ▸ h₁)
  have h3 : Subsingleton (Cohomology (S.X₃.restrict V.ι) j) :=
    (Scheme.Modules.cohomologyOnOpensRangeIso V.ι S.X₃
      j).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp (hV.symm ▸ h₃)
  have h2 : Subsingleton (Cohomology (S.X₂.restrict V.ι) j) :=
    subsingleton_cohomology_X₂ (shortExact_restrict_open V hS) j h1 h3
  have h2On := (Scheme.Modules.cohomologyOnOpensRangeIso V.ι S.X₂
      j).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr h2
  exact hV ▸ h2On

/-- Splitting `(⨁ i : Fin (m + 1), M i) ≅ (⨁ i : Fin m, M i.castSucc) ⊞ M (last m)`. -/
def biproductFinSuccIso {X : Scheme.{u}} {m : ℕ} (M : Fin (m + 1) → X.Modules) :
    (⨁ M) ≅ (⨁ fun i : Fin m ↦ M i.castSucc) ⊞ M (Fin.last m) where
  hom := biprod.lift
    (biproduct.lift fun i : Fin m ↦ biproduct.π M i.castSucc)
    (biproduct.π M (Fin.last m))
  inv := biprod.desc
    (biproduct.desc fun i : Fin m ↦ biproduct.ι M i.castSucc)
    (biproduct.ι M (Fin.last m))
  hom_inv_id := by
    have hlast_lift : biproduct.ι M (Fin.last m) ≫
        biproduct.lift (fun i : Fin m ↦ biproduct.π M i.castSucc) = 0 := by
      apply biproduct.hom_ext
      intro i
      simp only [Category.assoc, biproduct.lift_π, zero_comp]
      exact biproduct.ι_π_ne M (Fin.castSucc_ne_last i).symm
    have hcast_lift : ∀ i : Fin m, biproduct.ι M i.castSucc ≫
        biproduct.lift (fun k : Fin m ↦ biproduct.π M k.castSucc) =
        biproduct.ι (fun k : Fin m ↦ M k.castSucc) i := by
      intro i
      apply biproduct.hom_ext
      intro k
      simp only [Category.assoc, biproduct.lift_π, biproduct.ι_π]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.castSucc ≠ k.castSucc := fun h ↦ hik (Fin.castSucc_inj.mp h)
        simp [hik, hne]
    apply biproduct.hom_ext'
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Category.comp_id, biprod.lift_desc, Preadditive.comp_add]
      rw [← Category.assoc (biproduct.ι M (Fin.last m)), hlast_lift, zero_comp, zero_add]
      rw [← Category.assoc (biproduct.ι M (Fin.last m)), biproduct.ι_π_self, Category.id_comp]
    · simp only [Category.comp_id, biprod.lift_desc, Preadditive.comp_add]
      rw [← Category.assoc (biproduct.ι M i.castSucc), hcast_lift, biproduct.ι_desc]
      rw [← Category.assoc (biproduct.ι M i.castSucc),
        biproduct.ι_π_ne M (Fin.castSucc_ne_last i), zero_comp, add_zero]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biproduct.hom_ext'
      intro i
      apply biprod.hom_ext
      · apply biproduct.hom_ext
        intro j
        simp only [Category.assoc, biprod.inl_desc_assoc, biproduct.ι_desc_assoc, biprod.lift_fst,
          biproduct.lift_π, Category.id_comp, biproduct.ι_π]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
          simp [hij, hne]
      · simp only [Category.assoc, biprod.inl_desc_assoc, biproduct.ι_desc_assoc, biprod.lift_snd,
          Category.id_comp, biprod.inl_snd]
        exact biproduct.ι_π_ne M (Fin.castSucc_ne_last i)
    · apply biprod.hom_ext
      · apply biproduct.hom_ext
        intro j
        simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, biproduct.lift_π,
          Category.id_comp, biprod.inr_fst, zero_comp]
        exact biproduct.ι_π_ne M (Fin.castSucc_ne_last j).symm
      · simp

/-- Any finite biproduct of invertible sheaves admits a line-bundle filtration by its summands. -/
lemma hasLineBundleFiltration_biproduct {X : Scheme.{u}} :
    ∀ (m : ℕ) (L : Fin m → InvertibleSheaf X),
      HasLineBundleFiltration X m (⨁ fun i : Fin m ↦ (L i).obj) L
  | 0, L => by
    refine .zero ?_ L
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext
    intro i
    exact Fin.elim0 i
  | m + 1, L => by
    have h1 := hasLineBundleFiltration_biproduct m (fun i : Fin m ↦ L i.castSucc)
    have h2 := HasLineBundleFiltration.singleton (L (Fin.last m))
    have hbp := h1.biprod h2
    have hL : Fin.append (fun i : Fin m ↦ L i.castSucc)
        (fun _ : Fin 1 ↦ L (Fin.last m)) = L := by
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have h0 : Fin.last m = Fin.natAdd m (0 : Fin 1) := Fin.ext (by simp)
        rw [h0, Fin.append_right]
      · exact Fin.append_left (fun i : Fin m ↦ L i.castSucc)
          (fun _ : Fin 1 ↦ L (Fin.last m)) i
    rw [hL] at hbp
    exact hbp.of_iso (biproductFinSuccIso (fun i : Fin (m + 1) ↦ (L i).obj)).symm

/-- Natural-number tensor power of an invertible sheaf. -/
def invTensorPow {X : Scheme.{u}} (L : InvertibleSheaf X) : ℕ → InvertibleSheaf X
  | 0 => InvertibleSheaf.trivial X
  | m + 1 => (invTensorPow L m).tensorProduct L

/-- The zeroth tensor power of an invertible sheaf is the trivial invertible sheaf. -/
@[simp]
lemma invTensorPow_zero {X : Scheme.{u}} (L : InvertibleSheaf X) :
    invTensorPow L 0 = InvertibleSheaf.trivial X := by
  rw [invTensorPow]

/-- Recursive step for the natural-number tensor power of an invertible sheaf. -/
@[simp]
lemma invTensorPow_succ {X : Scheme.{u}} (L : InvertibleSheaf X) (m : ℕ) :
    invTensorPow L (m + 1) = (invTensorPow L m).tensorProduct L := by
  rw [invTensorPow]

/-- The Picard class of `invTensorPow L m` equals the `m`-th power of `LineBundleClass.mk L`. -/
@[simp]
lemma mk_invTensorPow {X : Scheme.{u}} (L : InvertibleSheaf X) :
    ∀ m : ℕ, LineBundleClass.mk (invTensorPow L m) = (LineBundleClass.mk L) ^ m
  | 0 => by simp [invTensorPow]
  | m + 1 => by
    rw [invTensorPow_succ, LineBundleClass.mk_tensorProduct, mk_invTensorPow L m, pow_succ]

/-- Finite tensor product of a `Fin n`-indexed family of invertible sheaves. -/
def invTensorFin {X : Scheme.{u}} :
    ∀ {n : ℕ}, (Fin n → InvertibleSheaf X) → InvertibleSheaf X
  | 0, _ => InvertibleSheaf.trivial X
  | _ + 1, L => (invTensorFin (fun i ↦ L i.castSucc)).tensorProduct (L (Fin.last _))

/-- The Picard class of `invTensorFin L` is the product of `LineBundleClass.mk (L i)`. -/
@[simp]
lemma mk_invTensorFin {X : Scheme.{u}} :
    ∀ {n : ℕ} (L : Fin n → InvertibleSheaf X),
      LineBundleClass.mk (invTensorFin L) = ∏ i : Fin n, LineBundleClass.mk (L i)
  | 0, _ => by simp [invTensorFin]
  | n + 1, L => by
    rw [invTensorFin, LineBundleClass.mk_tensorProduct, mk_invTensorFin,
      Fin.prod_univ_castSucc]

/-- Left tensoring by a line bundle distributes over a finite biproduct. -/
def tensorLeftBiproductIso {X : Scheme.{u}} (S : InvertibleSheaf X) {f : ℕ}
    (M : Fin f → X.Modules) :
    S.obj ⊗ (⨁ M) ≅ ⨁ fun r : Fin f ↦ S.obj ⊗ M r where
  hom := biproduct.lift fun r : Fin f ↦ S.obj ◁ biproduct.π M r
  inv := biproduct.desc fun r : Fin f ↦ S.obj ◁ biproduct.ι M r
  hom_inv_id := by
    let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    have htot : (∑ r : Fin f, (S.obj ◁ biproduct.π M r) ≫ (S.obj ◁ biproduct.ι M r)) =
        𝟙 (S.obj ⊗ ⨁ M) := by
      have h1 : (∑ r : Fin f, (S.obj ◁ biproduct.π M r) ≫ (S.obj ◁ biproduct.ι M r)) =
          S.obj ◁ (∑ r : Fin f, biproduct.π M r ≫ biproduct.ι M r) := by
        have hcomp : ∀ r : Fin f, (S.obj ◁ biproduct.π M r) ≫ (S.obj ◁ biproduct.ι M r) =
            S.obj ◁ (biproduct.π M r ≫ biproduct.ι M r) :=
          fun r ↦ (whiskerLeft_comp S.obj _ _).symm
        simp_rw [hcomp]
        have hsum : ∀ (T : Finset (Fin f)),
            (∑ r ∈ T, S.obj ◁ (biproduct.π M r ≫ biproduct.ι M r)) =
              S.obj ◁ (∑ r ∈ T, biproduct.π M r ≫ biproduct.ι M r) := by
          intro T
          classical
          induction T using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _
              (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) S.obj _ _).symm
          | insert r T' hr ih =>
            rw [Finset.sum_insert hr, Finset.sum_insert hr, ih]
            exact (@MonoidalPreadditive.whiskerLeft_add _ _ _ _
              (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) S.obj _ _ _ _).symm
        exact hsum Finset.univ
      rw [h1, biproduct.total, whiskerLeft_id]
    calc
      (biproduct.lift fun r ↦ S.obj ◁ biproduct.π M r) ≫
          (biproduct.desc fun r ↦ S.obj ◁ biproduct.ι M r)
        = ∑ r : Fin f, (S.obj ◁ biproduct.π M r) ≫ (S.obj ◁ biproduct.ι M r) := by
            rw [← Category.comp_id (biproduct.lift _), ← biproduct.total, Preadditive.comp_sum,
              Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Category.assoc, biproduct.lift_π_assoc, biproduct.ι_desc]
      _ = 𝟙 (S.obj ⊗ ⨁ M) := htot
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro r
    apply biproduct.hom_ext
    intro s
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      ← whiskerLeft_comp, biproduct.ι_π]
    by_cases hrs : r = s
    · subst hrs
      simp [whiskerLeft_id]
    · simp only [hrs, dite_false]
      exact @MonoidalPreadditive.whiskerLeft_zero _ _ _ _
        (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) S.obj _ _

/-- Short exact sequence `0 → A → A ⊗ Iᵛ → i_* (i^* (A ⊗ Iᵛ)) → 0` for a Cartier
divisor `i : Z ⟶ Y` and an invertible sheaf `A` on `Y`. -/
lemma exists_shortExact_twist_cartierDual {Y Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (hI : i.ker.IsEffectiveCartier) (A : InvertibleSheaf Y) :
    let B := A.tensorProduct hI.toInvertibleSheaf.dual
    ∃ S : ShortComplex Y.Modules, S.ShortExact ∧
      S.X₁ = A.obj ∧ S.X₂ = B.obj ∧
      S.X₃ = (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj B.obj) := by
  intro B
  let Bf : FiniteLocallyFreeSheaf Y := (InvertibleSheaf.toFiniteLocallyFree Y).obj B
  have _ : B.obj.IsLocallyFree := Bf.property.1
  have _ : B.obj.IsFinitePresentation := Bf.property.2
  have _ : B.obj.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation B.obj
  let S₀ := (ShortComplex.mk _ _ i.ker.sheafι_toPushforwardSubscheme).map (tensorLeft B.obj)
  have hS₀ : S₀.ShortExact := i.ker.shortExact_tensor_toPushforwardSubscheme B.obj
  let e1 : S₀.X₁ ≅ A.obj :=
    (Iso.refl B.obj ⊗ᵢ eqToIso hI.toInvertibleSheaf_obj.symm) ≪≫
      ((InvertibleSheaf.tensorProductObjIso A hI.toInvertibleSheaf.dual) ⊗ᵢ
        Iso.refl hI.toInvertibleSheaf.obj) ≪≫
      α_ A.obj hI.toInvertibleSheaf.dual.obj hI.toInvertibleSheaf.obj ≪≫
      (Iso.refl A.obj ⊗ᵢ (β_ hI.toInvertibleSheaf.dual.obj hI.toInvertibleSheaf.obj ≪≫
        (InvertibleSheaf.tensorProductObjIso hI.toInvertibleSheaf
          hI.toInvertibleSheaf.dual).symm ≪≫
        (ObjectProperty.ι _).mapIso
          (InvertibleSheaf.tensorDualIso hI.toInvertibleSheaf) ≪≫
        InvertibleSheaf.trivialObjIsoUnit Y)) ≪≫
      ρ_ A.obj
  let e2 : S₀.X₂ ≅ B.obj := ρ_ B.obj
  let e3 : S₀.X₃ ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj B.obj) :=
    tensorPushforwardKerSubschemeIso i Bf
  let S : ShortComplex Y.Modules :=
    ShortComplex.mk (e1.inv ≫ S₀.f ≫ e2.hom) (e2.inv ≫ S₀.g ≫ e3.hom) (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, S₀.zero_assoc, zero_comp, comp_zero])
  let iso : S₀ ≅ S := ShortComplex.isoMk e1 e2 e3 (by simp [S]) (by simp [S])
  exact ⟨S, ShortComplex.shortExact_of_iso iso hS₀, rfl, rfl, rfl⟩

end PushforwardHelpers

/-! ### Section 2: Poincaré Bundle Tower and Pushforward Filtration on `C^n` -/

section PoincareTower

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- Forgetting the last coordinate of `C^{n+1}` coincides with `curvePowerFst n`. -/
lemma forgetCoord_last_eq_curvePowerFst (C : Scheme.{u}) [C.Over (Spec (.of k))] (n : ℕ) :
    forgetCoord k C (Fin.last n) = curvePowerFst k C n := by
  apply curvePower_hom_ext k C
  · rw [forgetCoord_over, curvePowerFst_over]
  · intro a
    rw [forgetCoord_proj, Fin.succAbove_last, curvePowerProj_castSucc]

/-- The `m`-th diagonal graph `Γ_m : C^n ⟶ C^{n+1}` equating coordinate `m` with `Fin.last n`. -/
def diagEmbedLast (C : Scheme.{u}) [C.Over (Spec (.of k))] {n : ℕ} (m : Fin n) :
    curvePower k C n ⟶ curvePower k C (n + 1) :=
  diagEmbed k C (Fin.castSucc_lt_last m)

omit [IsAlgClosed k] in
/-- The diagonal graph `diagEmbedLast C m` is a section of `curvePowerFst k C n`. -/
@[simp]
lemma diagEmbedLast_comp_fst (C : Scheme.{u}) [C.Over (Spec (.of k))] {n : ℕ} (m : Fin n) :
    diagEmbedLast C m ≫ curvePowerFst k C n = 𝟙 (curvePower k C n) := by
  rw [← forgetCoord_last_eq_curvePowerFst]
  exact diagEmbed_comp_forgetCoord k C (Fin.castSucc_lt_last m)

/-- The point section `c_P : C^n ⟶ C^{n+1}` inserting `P` in the last coordinate. -/
def insertPointLast (C : Scheme.{u}) [C.Over (Spec (.of k))] (n : ℕ)
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    curvePower k C n ⟶ curvePower k C (n + 1) :=
  insertPoint k C (Fin.last n) P hP

omit [IsAlgClosed k] in
/-- Definitional unfolding of `insertPointLast` as `insertPoint` at coordinate `Fin.last n`. -/
lemma insertPointLast_def (C : Scheme.{u}) [C.Over (Spec (.of k))] (n : ℕ)
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    insertPointLast C n P hP = insertPoint k C (Fin.last n) P hP := by rfl

omit [IsAlgClosed k] in
/-- The point insertion `insertPointLast C n P hP` is a section of `curvePowerFst k C n`. -/
@[simp]
lemma insertPointLast_comp_fst (C : Scheme.{u}) [C.Over (Spec (.of k))] (n : ℕ)
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    insertPointLast C n P hP ≫ curvePowerFst k C n = 𝟙 (curvePower k C n) := by
  rw [← forgetCoord_last_eq_curvePowerFst]
  exact insertPoint_comp_forgetCoord k C (Fin.last n) P hP

/-- The invertible sheaf `𝒪_C(P)` associated to a `k`-rational point `P : Spec k ⟶ C`. -/
def pointSheaf (C : RegularProperCurveCat k) (P : Spec (.of k) ⟶ C.toScheme)
    (hP : P ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    InvertibleSheaf C.toScheme :=
  have := smoothOfRelativeDimension_regularProperCurve C
  (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension P
    hP).isEffectiveCartier.toInvertibleSheaf.dual

/-- The Picard class of `pointSheaf C P hP` equals `pointLineBundleClass k C.toScheme P hP`. -/
lemma mk_pointSheaf (C : RegularProperCurveCat k) (P : Spec (.of k) ⟶ C.toScheme)
    (hP : P ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    have := smoothOfRelativeDimension_regularProperCurve C
    LineBundleClass.mk (pointSheaf C P hP) = pointLineBundleClass k C.toScheme P hP := by
  dsimp only
  have := smoothOfRelativeDimension_regularProperCurve C
  rw [pointSheaf, pointLineBundleClass_def, ← LineBundleClass.inv_mk]

/-- The line bundle `𝒪_C((2g - 1) P₀)` on `C`. -/
def baseDegreeSheaf (C : RegularProperCurveCat k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    InvertibleSheaf C.toScheme :=
  invTensorPow (pointSheaf C P₀ hP₀) (2 * C.toScheme.genus k - 1)

/-- When `C` has genus `g ≥ 1`, `baseDegreeSheaf C P₀ hP₀` has Euler degree `2g - 1`. -/
lemma eulerDegree_baseDegreeSheaf (C : RegularProperCurveCat k)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (baseDegreeSheaf C P₀ hP₀).eulerDegree k = 2 * (C.toScheme.genus k : ℤ) - 1 := by
  have := smoothOfRelativeDimension_regularProperCurve C
  rw [← LineBundleClass.eulerDegree_mk, baseDegreeSheaf, mk_invTensorPow, mk_pointSheaf,
    ← zpow_natCast, eulerDegree_zpow_of_smooth, eulerDegree_pointLineBundleClass_of_smooth,
    mul_one]
  omega

/-- The invertible sheaf `𝒪_{C^{n+1}}(Γ_m)` for `m : Fin n`. -/
def diagInvSheaf (C : RegularProperCurveCat k) {n : ℕ} (m : Fin n) :
    InvertibleSheaf (curvePower k C.toScheme (n + 1)) :=
  have := smoothOfRelativeDimension_regularProperCurve C
  (isRelativeEffectiveCartier_ker_diagEmbed k C.toScheme
    (Fin.castSucc_lt_last m)).isEffectiveCartier.toInvertibleSheaf.dual

/-- The Picard class of `diagInvSheaf C m` is the pullback of the diagonal class on `C ×_k C`
along the coordinate pair `(m.castSucc, Fin.last n)`. -/
lemma mk_diagInvSheaf (C : RegularProperCurveCat k) {n : ℕ} (m : Fin n) :
    have := smoothOfRelativeDimension_regularProperCurve C
    LineBundleClass.mk (diagInvSheaf C m) =
      LineBundleClass.pullback (curvePowerPair k C.toScheme m.castSucc (Fin.last n))
        (diagCLineBundleClass k C.toScheme) := by
  dsimp only
  have := smoothOfRelativeDimension_regularProperCurve C
  rw [diagInvSheaf, ← LineBundleClass.inv_mk, class_ker_diagEmbed, inv_inv]

/-- Step-by-step Poincaré bundle `𝒫_m = q^* 𝒪_C((2g-1)P₀) ⊗ 𝒪(Γ_0 + ⋯ + Γ_{m-1})` on
`C^{n+1}` for `m ≤ n`. -/
def poincareStep (C : RegularProperCurveCat k) (n : ℕ) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ∀ m : ℕ, m ≤ n → InvertibleSheaf (curvePower k C.toScheme (n + 1))
  | 0, _ => (InvertibleSheaf.pullback (curvePowerSnd k C.toScheme n)).obj
      (baseDegreeSheaf C P₀ hP₀)
  | m + 1, hm =>
      (poincareStep C n P₀ hP₀ m (Nat.le_of_succ_le hm)).tensorProduct
        (diagInvSheaf C ⟨m, hm⟩)

/-- The full Poincaré line bundle `𝒫_n` on `C^{n+1}`. -/
def poincareSheaf (C : RegularProperCurveCat k) (n : ℕ) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    InvertibleSheaf (curvePower k C.toScheme (n + 1)) :=
  poincareStep C n P₀ hP₀ n le_rfl

/-- Base step of the Poincaré tower: `poincareStep` at `0` pulls back `baseDegreeSheaf` along
`curvePowerSnd`. -/
lemma poincareStep_zero (C : RegularProperCurveCat k) (n : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    poincareStep C n P₀ hP₀ 0 (Nat.zero_le n) =
      (InvertibleSheaf.pullback (curvePowerSnd k C.toScheme n)).obj
        (baseDegreeSheaf C P₀ hP₀) := by rfl

/-- Inductive step of the Poincaré tower: `poincareStep` at `m + 1` twists by `diagInvSheaf`. -/
lemma poincareStep_succ (C : RegularProperCurveCat k) (n : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (m : ℕ) (hm : m + 1 ≤ n) :
    poincareStep C n P₀ hP₀ (m + 1) hm =
      (poincareStep C n P₀ hP₀ m (Nat.le_of_succ_le hm)).tensorProduct
        (diagInvSheaf C ⟨m, hm⟩) := by rfl

/-- `poincareSheaf` is `poincareStep` evaluated at the top index `n`. -/
lemma poincareSheaf_def (C : RegularProperCurveCat k) (n : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    poincareSheaf C n P₀ hP₀ = poincareStep C n P₀ hP₀ n le_rfl := by rfl

/-- Explicit `CurveLineBundleSpec` for `poincareStep C n P₀ hP₀ m hm`. -/
def poincareStepSpec (C : RegularProperCurveCat k) (n : ℕ) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ∀ m : ℕ, m ≤ n → CurveLineBundleSpec k C.toScheme (n + 1)
  | 0, _ =>
      have := smoothOfRelativeDimension_regularProperCurve C
      CurveLineBundleSpec.ofProj (Fin.last n)
        (LineBundleClass.mk (baseDegreeSheaf C P₀ hP₀))
  | m + 1, hm =>
      have := smoothOfRelativeDimension_regularProperCurve C
      (poincareStepSpec C n P₀ hP₀ m (Nat.le_of_succ_le hm)).mul
        (CurveLineBundleSpec.ofDiag (Fin.castSucc_lt_last (⟨m, hm⟩ : Fin n)) 1)

/-- The formal specification `poincareStepSpec` realizes the Picard class of `poincareStep`. -/
lemma toLineBundleClass_poincareStepSpec (C : RegularProperCurveCat k) (n : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ∀ (m : ℕ) (hm : m ≤ n),
      have := smoothOfRelativeDimension_regularProperCurve C
      (poincareStepSpec C n P₀ hP₀ m hm).toLineBundleClass =
        LineBundleClass.mk (poincareStep C n P₀ hP₀ m hm)
  | 0, _ => by
    dsimp only
    have := smoothOfRelativeDimension_regularProperCurve C
    rw [poincareStepSpec, CurveLineBundleSpec.toLineBundleClass_ofProj, poincareStep,
      LineBundleClass.pullback_mk, curvePowerProj_last]
  | m + 1, hm => by
    dsimp only
    have := smoothOfRelativeDimension_regularProperCurve C
    rw [poincareStepSpec, CurveLineBundleSpec.toLineBundleClass_mul,
      toLineBundleClass_poincareStepSpec C n P₀ hP₀ m (Nat.le_of_succ_le hm),
      CurveLineBundleSpec.toLineBundleClass_ofDiag, zpow_one, poincareStep,
      LineBundleClass.mk_tensorProduct, mk_diagInvSheaf]

/-- Cohomology class of `poincareStepSpec` for a curve of genus `g ≥ 1`: `(2g - 1) x_n` plus
the sum of the first `m` diagonal classes `Δ_{r, n}`. -/
lemma toCohom_poincareStepSpec (C : RegularProperCurveCat k) (n : ℕ)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (poincareStepSpec C n P₀ hP₀ m hm).toCohom (C.toScheme.genus k) =
        ((2 * (C.toScheme.genus k : ℤ) - 1 : ℤ) : ℚ) • xClass (Fin.last n) +
          ∑ r : Fin n, if r.val < m then diagClass r.castSucc (Fin.last n) else 0
  | 0, _ => by
    have := smoothOfRelativeDimension_regularProperCurve C
    rw [poincareStepSpec, CurveLineBundleSpec.toCohom_ofProj, LineBundleClass.eulerDegree_mk,
      eulerDegree_baseDegreeSheaf C hg P₀ hP₀]
    simp
  | m + 1, hm => by
    have := smoothOfRelativeDimension_regularProperCurve C
    rw [poincareStepSpec, CurveLineBundleSpec.toCohom_mul,
      toCohom_poincareStepSpec C n hg P₀ hP₀ m (Nat.le_of_succ_le hm),
      CurveLineBundleSpec.toCohom_ofDiag]
    simp only [Int.cast_one, one_smul, add_assoc]
    congr 1
    have hsplit : (∑ r : Fin n, if r.val < m + 1 then diagClass (g := C.toScheme.genus k)
          r.castSucc (Fin.last n) else 0) =
        (∑ r : Fin n, if r.val < m then diagClass r.castSucc (Fin.last n) else 0) +
          diagClass (⟨m, hm⟩ : Fin n).castSucc (Fin.last n) := by
      have hterm : ∀ r : Fin n,
          (if r.val < m + 1 then
            diagClass (g := C.toScheme.genus k) r.castSucc (Fin.last n) else 0) =
            (if r.val < m then diagClass r.castSucc (Fin.last n) else 0) +
              (if r = ⟨m, hm⟩ then diagClass r.castSucc (Fin.last n) else 0) := by
        intro r
        by_cases hlt : r.val < m
        · have hlt1 : r.val < m + 1 := Nat.lt_succ_of_lt hlt
          have hne : r ≠ ⟨m, hm⟩ := fun h ↦ by subst h; exact lt_irrefl _ hlt
          simp [hlt, hlt1, hne]
        · by_cases heq : r = ⟨m, hm⟩
          · subst heq
            simp
          · have hge : ¬ r.val < m + 1 := by
              intro h1
              exact heq (Fin.ext (by dsimp only; omega))
            simp [hlt, heq, hge]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp
    exact hsplit.symm

/-- Filtration quotients for `π_* (poincareStep m)`: first `g` copies of `𝒪_{C^n}`, followed by
`Γ_j^* 𝒫_{j+1}` for `j < m`. -/
def poincareFiltQuot (C : RegularProperCurveCat k) (n : ℕ) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (m : ℕ) (hm : m ≤ n) (idx : Fin (C.toScheme.genus k + m)) :
    InvertibleSheaf (curvePower k C.toScheme n) :=
  if h : idx.val < C.toScheme.genus k then
    InvertibleSheaf.trivial (curvePower k C.toScheme n)
  else
    let j : Fin n := ⟨idx.val - C.toScheme.genus k, by omega⟩
    (InvertibleSheaf.pullback (diagEmbedLast C.toScheme j)).obj
      (poincareStep C n P₀ hP₀ (j.val + 1) (Nat.succ_le_of_lt j.isLt))

/-- Inductive higher vanishing on affine preimages and line-bundle filtration for
`π_* (poincareStep m)` on `C^n`. -/
theorem poincareStep_vanishing_and_filtration (C : RegularProperCurveCat k) (n : ℕ)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (∀ (W : (curvePower k C.toScheme n).Opens), IsAffineOpen W → ∀ j : ℕ,
        Subsingleton (cohomologyOn (poincareStep C n P₀ hP₀ m hm).obj (j + 1)
          (curvePowerFst k C.toScheme n ⁻¹ᵁ W))) ∧
      HasLineBundleFiltration (curvePower k C.toScheme n) (C.toScheme.genus k + m)
        ((Scheme.Modules.pushforward (curvePowerFst k C.toScheme n)).obj
          (poincareStep C n P₀ hP₀ m hm).obj)
        (poincareFiltQuot C n P₀ hP₀ m hm)
  | 0, _ => by
    have hSmooth := smoothOfRelativeDimension_regularProperCurve C
    have hConn := geometricallyConnected_regularProperCurve C
    let L₀ := baseDegreeSheaf C P₀ hP₀
    have hdeg : 2 * (Module.finrank k
          (Cohomology (InvertibleSheaf.trivial C.toScheme).obj 1) : ℤ) - 2 <
        L₀.eulerDegree k := by
      rw [← Scheme.genus_def, eulerDegree_baseDegreeSheaf C hg P₀ hP₀]
      omega
    have hvan1 : Subsingleton (Cohomology L₀.obj 1) :=
      InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
        L₀ hdeg
    have hvanAll : ∀ j : ℕ, Subsingleton (Cohomology L₀.obj (j + 1)) := by
      intro j
      cases j with
      | zero => exact hvan1
      | succ j' =>
        exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_smooth k L₀.obj (j' + 2)
          (by omega)
    have _ : L₀.obj.IsFinitePresentation :=
      ((InvertibleSheaf.toFiniteLocallyFree C.toScheme).obj L₀).property.2
    have _ : L₀.obj.IsFiniteType :=
      SheafOfModules.instIsFiniteTypeOfIsFinitePresentation L₀.obj
    have hfin0 : Module.Finite k (Cohomology L₀.obj 0) :=
      Scheme.Modules.finiteDimensional_cohomology_of_smooth k L₀.obj 0
    have hrank0 : Module.finrank k (Cohomology L₀.obj 0) = C.toScheme.genus k := by
      have heq :=
        InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth L₀ hdeg
      rw [← Scheme.genus_def, eulerDegree_baseDegreeSheaf C hg P₀ hP₀] at heq
      omega
    refine ⟨fun W hW j ↦ ?_, ?_⟩
    · have _ := hvanAll j
      have _ : CompactSpace C.toScheme :=
        compactSpace_of_universallyClosed (C.toScheme ↘ Spec (.of k))
      have _ : IsAffineHom (pullback.diagonal (terminal.from C.toScheme)) := inferInstance
      have hsub := subsingleton_cohomologyOn_product_pullback (k := k)
        (X := curvePower k C.toScheme n) (C := C.toScheme) L₀.obj (j + 1) W hW
      have heq : (poincareStep C n P₀ hP₀ 0 (Nat.zero_le n)).obj =
          (Scheme.Modules.pullback (curvePowerSnd k C.toScheme n)).obj L₀.obj :=
        InvertibleSheaf.pullback_obj_obj (curvePowerSnd k C.toScheme n) L₀
      exact heq.symm ▸ hsub
    · let X := curvePower k C.toScheme n
      have _ : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
      let eFree : (⨁ fun _ : Fin (Module.finrank k (Cohomology L₀.obj 0)) ↦
          𝟙_ X.Modules) ≅
          (Scheme.Modules.pushforward (curvePowerFst k C.toScheme n)).obj
            ((Scheme.Modules.pullback (curvePowerSnd k C.toScheme n)).obj L₀.obj) :=
        pushforwardProductPullbackIsoFree (X := X) (C := C.toScheme) L₀.obj
      let ePull : (Scheme.Modules.pushforward (curvePowerFst k C.toScheme n)).obj
            ((Scheme.Modules.pullback (curvePowerSnd k C.toScheme n)).obj L₀.obj) ≅
          (Scheme.Modules.pushforward (curvePowerFst k C.toScheme n)).obj
            (poincareStep C n P₀ hP₀ 0 (Nat.zero_le n)).obj :=
        (Scheme.Modules.pushforward (curvePowerFst k C.toScheme n)).mapIso
          (eqToIso (InvertibleSheaf.pullback_obj_obj (curvePowerSnd k C.toScheme n) L₀).symm)
      let eTriv : (⨁ fun _ : Fin (C.toScheme.genus k) ↦ (InvertibleSheaf.trivial X).obj) ≅
          (⨁ fun _ : Fin (C.toScheme.genus k) ↦ 𝟙_ X.Modules) :=
        biproduct.mapIso fun _ ↦ InvertibleSheaf.trivialObjIsoUnit X
      let eCast : (⨁ fun _ : Fin (C.toScheme.genus k) ↦ 𝟙_ X.Modules) ≅
          (⨁ fun _ : Fin (Module.finrank k (Cohomology L₀.obj 0)) ↦ 𝟙_ X.Modules) :=
        eqToIso (by rw [hrank0])
      have hFilt := hasLineBundleFiltration_biproduct (C.toScheme.genus k)
        (fun _ : Fin (C.toScheme.genus k) ↦ InvertibleSheaf.trivial X)
      have hFilt' := hFilt.of_iso (eTriv ≪≫ eCast ≪≫ eFree ≪≫ ePull)
      have hL : (fun _ : Fin (C.toScheme.genus k + 0) ↦ InvertibleSheaf.trivial X) =
          poincareFiltQuot C n P₀ hP₀ 0 (Nat.zero_le n) := by
        funext idx
        dsimp only [poincareFiltQuot]
        rw [dite_eq_left (by simpa using idx.isLt)]
      rw [← hL]
      exact hFilt'
  | m + 1, hm => by
    have hSmooth := smoothOfRelativeDimension_regularProperCurve C
    obtain ⟨hvan_m, hFilt_m⟩ :=
      poincareStep_vanishing_and_filtration C n hg P₀ hP₀ m (Nat.le_of_succ_le hm)
    let X := curvePower k C.toScheme n
    let Y := curvePower k C.toScheme (n + 1)
    let π := curvePowerFst k C.toScheme n
    let δ := diagEmbed k C.toScheme (Fin.castSucc_lt_last (⟨m, hm⟩ : Fin n))
    have hδπ : δ ≫ π = 𝟙 X := diagEmbedLast_comp_fst C.toScheme ⟨m, hm⟩
    let hI := (isRelativeEffectiveCartier_ker_diagEmbed k C.toScheme
      (Fin.castSucc_lt_last (⟨m, hm⟩ : Fin n))).isEffectiveCartier
    obtain ⟨S, hS, hS1, hS2, hS3⟩ := exists_shortExact_twist_cartierDual δ hI
      (poincareStep C n P₀ hP₀ m (Nat.le_of_succ_le hm))
    have hQ1 : S.X₁.IsQuasicoherent := hS1.symm ▸ inferInstance
    have hQ2 : S.X₂.IsQuasicoherent := hS2.symm ▸ inferInstance
    have hvan_next : ∀ W : X.Opens, IsAffineOpen W → ∀ j : ℕ,
        Subsingleton (cohomologyOn (poincareStep C n P₀ hP₀ (m + 1) hm).obj (j + 1)
          (π ⁻¹ᵁ W)) := by
      intro W hW j
      have h1 : Subsingleton (cohomologyOn S.X₁ (j + 1) (π ⁻¹ᵁ W)) :=
        hS1.symm ▸ hvan_m W hW j
      have hpre : δ ⁻¹ᵁ (π ⁻¹ᵁ W) = W := by
        change (δ ≫ π) ⁻¹ᵁ W = W
        rw [hδπ]
        rfl
      have h3 : Subsingleton (cohomologyOn S.X₃ (j + 1) (π ⁻¹ᵁ W)) := by
        rw [hS3]
        exact subsingleton_cohomologyOn_pushforward_closedImmersion δ _ (π ⁻¹ᵁ W)
          (hpre.symm ▸ hW) j
      exact hS2 ▸ subsingleton_cohomologyOn_mid_of_shortExact hS (π ⁻¹ᵁ W) (j + 1) h1 h3
    refine ⟨hvan_next, ?_⟩
    have hPushSE : (S.map (Scheme.Modules.pushforward π)).ShortExact :=
      shortExact_pushforward_of_subsingleton_cohomologyOn_one π hS
        (fun W hW ↦ hS1.symm ▸ hvan_m W hW 0)
    have hQpush2 : ((Scheme.Modules.pushforward π).obj
        (poincareStep C n P₀ hP₀ (m + 1) hm).obj).IsQuasicoherent := by
      have : IsProper π :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
      exact Scheme.Modules.isQuasicoherent_pushforward _ π
    let eX3 : (Scheme.Modules.pushforward π).obj S.X₃ ≅
        ((InvertibleSheaf.pullback δ).obj (poincareStep C n P₀ hP₀ (m + 1) hm)).obj :=
      (Scheme.Modules.pushforward π).mapIso (eqToIso hS3) ≪≫
        (pushforwardCompIso δ π).app _ ≪≫
        (pushforwardCongrIso hδπ).app _ ≪≫
        (pushforwardIdIso X).app _ ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj δ _).symm
    let e1 := (Scheme.Modules.pushforward π).mapIso (eqToIso hS1)
    let e2 := (Scheme.Modules.pushforward π).mapIso (eqToIso hS2)
    let S' : ShortComplex X.Modules :=
      ShortComplex.mk
        (e1.inv ≫ (Scheme.Modules.pushforward π).map S.f ≫ e2.hom)
        (e2.inv ≫ (Scheme.Modules.pushforward π).map S.g ≫ eX3.hom)
        (by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          have h0 : (Scheme.Modules.pushforward π).map S.f ≫
              (Scheme.Modules.pushforward π).map S.g = 0 := by
            rw [← Functor.map_comp, S.zero]
            have : (Scheme.Modules.pushforward π).Additive :=
              (Scheme.Modules.pushforward π).additive_of_preserves_binary_products
            exact Functor.map_zero _ _ _
          rw [← Category.assoc ((Scheme.Modules.pushforward π).map S.f), h0, zero_comp,
            comp_zero])
    let isoS : S.map (Scheme.Modules.pushforward π) ≅ S' :=
      ShortComplex.isoMk e1 e2 eX3 (by simp [S']) (by simp [S'])
    have hS' : S'.ShortExact := ShortComplex.shortExact_of_iso isoS hPushSE
    have hFilt_prev : HasLineBundleFiltration X (C.toScheme.genus k + m) S'.X₁
        (fun i : Fin (C.toScheme.genus k + m) ↦
          poincareFiltQuot C n P₀ hP₀ (m + 1) hm i.castSucc) := by
      have hq : (fun i : Fin (C.toScheme.genus k + m) ↦
            poincareFiltQuot C n P₀ hP₀ (m + 1) hm i.castSucc) =
          poincareFiltQuot C n P₀ hP₀ m (Nat.le_of_succ_le hm) := by
        funext i
        simp [poincareFiltQuot]
      rw [hq]
      exact hFilt_m
    have hlast : poincareFiltQuot C n P₀ hP₀ (m + 1) hm (Fin.last (C.toScheme.genus k + m)) =
        (InvertibleSheaf.pullback δ).obj (poincareStep C n P₀ hP₀ (m + 1) hm) := by
      dsimp only [poincareFiltQuot]
      have hnot : ¬ (Fin.last (C.toScheme.genus k + m)).val < C.toScheme.genus k := by simp
      rw [dite_eq_right hnot]
      have hidx : (⟨(Fin.last (C.toScheme.genus k + m)).val - C.toScheme.genus k, by omega⟩ :
          Fin n) = ⟨m, hm⟩ := Fin.ext (by simp)
      simp only [Fin.val_last, Nat.add_sub_cancel_left]
      rfl
    exact HasLineBundleFiltration.succ hFilt_prev hQpush2 S' hS' rfl rfl
      (congrArg (fun M : InvertibleSheaf X ↦ M.obj) hlast.symm)

end PoincareTower

/-! ### Section 3: Twisted Bundle, Dual `E₀`, Target `F₀`, Evaluation `φ`, and Spec Matching -/

section BrillBundlePackage

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The twisting line bundle `S_n = ⨂_{i : Fin n} p_i^* 𝒪_C(-P₀)` on `C^n`. -/
def twistSheaf (C : RegularProperCurveCat k) (n : ℕ) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    InvertibleSheaf (curvePower k C.toScheme n) :=
  invTensorFin fun i : Fin n ↦
    (InvertibleSheaf.pullback (curvePowerProj k C.toScheme i)).obj (pointSheaf C P₀ hP₀).dual

/-- `CurveLineBundleSpec` for a product of coordinate pullbacks on `C^n`. -/
private def specProdProj {n : ℕ} (C : RegularProperCurveCat k) (M : LineBundleClass C.toScheme) :
    ∀ m : ℕ, m ≤ n → CurveLineBundleSpec k C.toScheme n
  | 0, _ => CurveLineBundleSpec.one n
  | m + 1, hm =>
      (specProdProj C M m (Nat.le_of_succ_le hm)).mul
        (CurveLineBundleSpec.ofProj ⟨m, hm⟩ M)

private lemma toLineBundleClass_specProdProj {n : ℕ} (C : RegularProperCurveCat k)
    (M : LineBundleClass C.toScheme) :
    ∀ (m : ℕ) (hm : m ≤ n),
      have := smoothOfRelativeDimension_regularProperCurve C
      (specProdProj C M m hm).toLineBundleClass =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m),
          LineBundleClass.pullback (curvePowerProj k C.toScheme i) M
  | 0, _ => by
    dsimp only
    have := smoothOfRelativeDimension_regularProperCurve C
    rw [specProdProj, CurveLineBundleSpec.toLineBundleClass_one]
    simp
  | m + 1, hm => by
    dsimp only
    have := smoothOfRelativeDimension_regularProperCurve C
    rw [specProdProj, CurveLineBundleSpec.toLineBundleClass_mul,
      toLineBundleClass_specProdProj C M m (Nat.le_of_succ_le hm),
      CurveLineBundleSpec.toLineBundleClass_ofProj]
    have hflt : Finset.univ.filter (fun i : Fin n ↦ i.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n ↦ i.val < m) := by simp
    rw [hflt, Finset.prod_insert hnot, mul_comm]

private lemma toCohom_specProdProj {n : ℕ} (C : RegularProperCurveCat k)
    (M : LineBundleClass C.toScheme) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (specProdProj C M m hm).toCohom (C.toScheme.genus k) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m),
          (M.eulerDegree k : ℚ) • xClass i
  | 0, _ => by
    rw [specProdProj, CurveLineBundleSpec.toCohom_one]
    simp
  | m + 1, hm => by
    have := smoothOfRelativeDimension_regularProperCurve C
    rw [specProdProj, CurveLineBundleSpec.toCohom_mul,
      toCohom_specProdProj C M m (Nat.le_of_succ_le hm),
      CurveLineBundleSpec.toCohom_ofProj]
    have hflt : Finset.univ.filter (fun i : Fin n ↦ i.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n ↦ i.val < m) := by simp
    rw [hflt, Finset.sum_insert hnot, add_comm]

/-- `CurveLineBundleSpec` for `twistSheaf`, with cohomology class `-sClass g n`. -/
def twistSheafSpec (C : RegularProperCurveCat k) (n : ℕ) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    CurveLineBundleSpec k C.toScheme n :=
  have := smoothOfRelativeDimension_regularProperCurve C
  specProdProj C (pointLineBundleClass k C.toScheme P₀ hP₀)⁻¹ n le_rfl

/-- The formal specification `twistSheafSpec` realizes the Picard class of `twistSheaf`. -/
lemma toLineBundleClass_twistSheafSpec (C : RegularProperCurveCat k) (n : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    have := smoothOfRelativeDimension_regularProperCurve C
    (twistSheafSpec C n P₀ hP₀).toLineBundleClass =
      LineBundleClass.mk (twistSheaf C n P₀ hP₀) := by
  dsimp only
  have := smoothOfRelativeDimension_regularProperCurve C
  rw [twistSheafSpec, toLineBundleClass_specProdProj, twistSheaf, mk_invTensorFin]
  have huniv : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by
    ext i; simp
  rw [huniv]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, mk_pointSheaf]

/-- The cohomology class of `twistSheafSpec` on `C^n` equals `-sClass g n`. -/
lemma toCohom_twistSheafSpec (C : RegularProperCurveCat k) (n : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (twistSheafSpec C n P₀ hP₀).toCohom (C.toScheme.genus k) =
      -sClass (C.toScheme.genus k) n := by
  have := smoothOfRelativeDimension_regularProperCurve C
  rw [twistSheafSpec, toCohom_specProdProj]
  have huniv : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by
    ext i; simp
  rw [huniv, eulerDegree_inv_of_smooth, eulerDegree_pointLineBundleClass_of_smooth]
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Finset.sum_neg_distrib, sClass_def]

/-- The pushforward vector bundle `ℰ_n = π_* 𝒫_n` as a `FiniteLocallyFreeSheaf` on `C^n`. -/
@[expose]
def poincarePushforward (C : RegularProperCurveCat k) (n : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    FiniteLocallyFreeSheaf (curvePower k C.toScheme n) :=
  ⟨(Scheme.Modules.pushforward (curvePowerFst k C.toScheme n)).obj
      (poincareSheaf C n P₀ hP₀).obj,
    by
      rw [poincareSheaf_def]
      exact ((poincareStep_vanishing_and_filtration C n hg P₀ hP₀ n le_rfl).2
        |>.isFiniteLocallyFree_and_rank).1⟩

/-- The twisted pushforward bundle `ℰ'_n = S_n ⊗ ℰ_n` on `C^n`. -/
def twistedPushforward (C : RegularProperCurveCat k) (n : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    FiniteLocallyFreeSheaf (curvePower k C.toScheme n) :=
  ⟨(twistSheaf C n P₀ hP₀).obj ⊗ (poincarePushforward C n hg P₀ hP₀).obj,
    (((poincareStep_vanishing_and_filtration C n hg P₀ hP₀ n le_rfl).2.tensorLeft_lineBundle
      (twistSheaf C n P₀ hP₀)).isFiniteLocallyFree_and_rank).1⟩

/-- The source bundle `E₀ = (ℰ'_n)ᵛ` for the flag-bundle construction on `C^n`. -/
def brillSourceDual (C : RegularProperCurveCat k) (n : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    FiniteLocallyFreeSheaf (curvePower k C.toScheme n) :=
  (twistedPushforward C n hg P₀ hP₀).dual

/-- Canonical bidual identification `E₀ᵛ ≅ S_n ⊗ ℰ_n`. -/
def brillSourceDualDoubleDualIso (C : RegularProperCurveCat k) (n : ℕ)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (brillSourceDual C n hg P₀ hP₀).dual.obj ≅
      (twistSheaf C n P₀ hP₀).obj ⊗ (poincarePushforward C n hg P₀ hP₀).obj :=
  (Scheme.Modules.isFiniteLocallyFree (curvePower k C.toScheme n)).ι.mapIso
    (FiniteLocallyFreeSheaf.evalIso (twistedPushforward C n hg P₀ hP₀)).symm

/-- Line-bundle filtration quotients `M j` of `E₀ = (S_n ⊗ ℰ_n)ᵛ`. -/
def brillSourceFilt (C : RegularProperCurveCat k) (n : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (j : Fin (C.toScheme.genus k + n)) :
    InvertibleSheaf (curvePower k C.toScheme n) :=
  ((twistSheaf C n P₀ hP₀).tensorProduct
    (poincareFiltQuot C n P₀ hP₀ n le_rfl j.rev)).dual

/-- The dual twisted pushforward bundle `brillSourceDual` admits a line-bundle filtration of
rank `g + n` with quotients `brillSourceFilt`. -/
lemma hasLineBundleFiltration_brillSourceDual (C : RegularProperCurveCat k) (n : ℕ)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    HasLineBundleFiltration (curvePower k C.toScheme n) (C.toScheme.genus k + n)
      (brillSourceDual C n hg P₀ hP₀).obj (brillSourceFilt C n P₀ hP₀) := by
  have htw := (poincareStep_vanishing_and_filtration C n hg P₀ hP₀ n
    le_rfl).2.tensorLeft_lineBundle (twistSheaf C n P₀ hP₀)
  exact htw.dual

/-- Target summand line bundles `N r = S_n ⊗ c_r^* 𝒫_n` on `C^n`. -/
def brillTargetFilt (C : RegularProperCurveCat k) (n f : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (r : Fin f) :
    InvertibleSheaf (curvePower k C.toScheme n) :=
  (twistSheaf C n P₀ hP₀).tensorProduct
    ((InvertibleSheaf.pullback (insertPointLast C.toScheme n (R r) (hR r))).obj
      (poincareSheaf C n P₀ hP₀))

/-- Target vector bundle `F₀ = ⨁_{r : Fin f} N r` as a `FiniteLocallyFreeSheaf` on `C^n`. -/
def brillTargetBundle (C : RegularProperCurveCat k) (n f : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    FiniteLocallyFreeSheaf (curvePower k C.toScheme n) :=
  ⟨⨁ fun r : Fin f ↦ (brillTargetFilt C n f P₀ hP₀ R hR r).obj,
    ((hasLineBundleFiltration_biproduct f
      (brillTargetFilt C n f P₀ hP₀ R hR)).isFiniteLocallyFree_and_rank).1⟩

/-- The target bundle `brillTargetBundle` admits a line-bundle filtration of rank `f` with
quotients `brillTargetFilt`. -/
lemma hasLineBundleFiltration_brillTargetBundle (C : RegularProperCurveCat k) (n f : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    HasLineBundleFiltration (curvePower k C.toScheme n) f
      (brillTargetBundle C n f P₀ hP₀ R hR).obj (brillTargetFilt C n f P₀ hP₀ R hR) :=
  hasLineBundleFiltration_biproduct f (brillTargetFilt C n f P₀ hP₀ R hR)

/-- Untwisted evaluation map `ℰ_n ⟶ ⨁_{r : Fin f} c_r^* 𝒫_n` on `C^n`. -/
def brillEvalRaw (C : RegularProperCurveCat k) (n f : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (poincarePushforward C n hg P₀ hP₀).obj ⟶
      ⨁ fun r : Fin f ↦
        (Scheme.Modules.pullback (insertPointLast C.toScheme n (R r) (hR r))).obj
          (poincareSheaf C n P₀ hP₀).obj :=
  biproduct.lift fun r : Fin f ↦
    pushforwardSectionEval (curvePowerFst k C.toScheme n)
      (insertPointLast C.toScheme n (R r) (hR r))
      (insertPointLast_comp_fst C.toScheme n (R r) (hR r))
      (poincareSheaf C n P₀ hP₀).obj

/-- Target bundle comparison `S_n ⊗ (⨁_r c_r^* 𝒫_n) ≅ F₀`. -/
def brillTargetTensorIso (C : RegularProperCurveCat k) (n f : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (twistSheaf C n P₀ hP₀).obj ⊗
        (⨁ fun r : Fin f ↦
          (Scheme.Modules.pullback (insertPointLast C.toScheme n (R r) (hR r))).obj
            (poincareSheaf C n P₀ hP₀).obj) ≅
      (brillTargetBundle C n f P₀ hP₀ R hR).obj :=
  tensorLeftBiproductIso (twistSheaf C n P₀ hP₀) _ ≪≫
    biproduct.mapIso fun r : Fin f ↦
      (Iso.refl (twistSheaf C n P₀ hP₀).obj ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm) ≪≫
      (InvertibleSheaf.tensorProductObjIso (twistSheaf C n P₀ hP₀)
        ((InvertibleSheaf.pullback (insertPointLast C.toScheme n (R r) (hR r))).obj
          (poincareSheaf C n P₀ hP₀))).symm

/-- The Brill–Noether evaluation morphism `φ : E₀ᵛ ⟶ F₀` on `C^n`. -/
def brillEvalHom (C : RegularProperCurveCat k) (n f : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (brillSourceDual C n hg P₀ hP₀).dual ⟶ brillTargetBundle C n f P₀ hP₀ R hR :=
  ObjectProperty.homMk <|
    ((FiniteLocallyFreeSheaf.evalIso (twistedPushforward C n hg P₀ hP₀)).inv.hom) ≫
      ((twistSheaf C n P₀ hP₀).obj ◁ brillEvalRaw C n f hg P₀ hP₀ R hR) ≫
      (brillTargetTensorIso C n f P₀ hP₀ R hR).hom

/-- The `i`-th biproduct projection of `brillEvalRaw` is the restriction morphism
`pushforwardSectionEval` along `insertPointLast` at `R i`. -/
lemma brillEvalRaw_comp_π (C : RegularProperCurveCat k) (n f : ℕ)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (i : Fin f) :
    brillEvalRaw C n f hg P₀ hP₀ R hR ≫
        biproduct.π (fun r : Fin f ↦
          (Scheme.Modules.pullback (insertPointLast C.toScheme n (R r) (hR r))).obj
            (poincareSheaf C n P₀ hP₀).obj) i =
      pushforwardSectionEval (curvePowerFst k C.toScheme n)
        (insertPointLast C.toScheme n (R i) (hR i))
        (insertPointLast_comp_fst C.toScheme n (R i) (hR i))
        (poincareSheaf C n P₀ hP₀).obj :=
  biproduct.lift_π _ i

/-- Underlying `X.Modules` morphism of `brillEvalHom`, factored through
`brillSourceDualDoubleDualIso`, left tensoring of `brillEvalRaw`, and `brillTargetTensorIso`. -/
lemma brillEvalHom_hom_eq (C : RegularProperCurveCat k) (n f : ℕ)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (brillEvalHom C n f hg P₀ hP₀ R hR).hom =
      (brillSourceDualDoubleDualIso C n hg P₀ hP₀).hom ≫
        ((twistSheaf C n P₀ hP₀).obj ◁ brillEvalRaw C n f hg P₀ hP₀ R hR) ≫
        (brillTargetTensorIso C n f P₀ hP₀ R hR).hom := by rfl

/-- `CurveLineBundleSpec` for each filtration quotient `brillSourceFilt` and `brillTargetFilt`. -/
def brillSpecVal (C : RegularProperCurveCat k) (n f : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    FlagVar (C.toScheme.genus k + n) f 0 → CurveLineBundleSpec k C.toScheme n
  | .eVar j =>
      have := smoothOfRelativeDimension_regularProperCurve C
      let j' := j.rev
      if h : j'.val < C.toScheme.genus k then
        (twistSheafSpec C n P₀ hP₀).inv
      else
        let m : Fin n := ⟨j'.val - C.toScheme.genus k, by omega⟩
        ((twistSheafSpec C n P₀ hP₀).mul
          (resDiagSpec (Fin.castSucc_lt_last m)
            (poincareStepSpec C n P₀ hP₀ (m.val + 1) (Nat.succ_le_of_lt m.isLt)))).inv
  | .fVar r =>
      have := smoothOfRelativeDimension_regularProperCurve C
      (twistSheafSpec C n P₀ hP₀).mul
        (resPointSpec (Fin.last n) (R r) (hR r) (poincareStepSpec C n P₀ hP₀ n le_rfl))
  | .tVar i => Fin.elim0 i

/-- `brillSpecVal` realizes the base flag-bundle valuation `baseFlagVal M N`. -/
theorem toLineBundleClass_brillSpecVal (C : RegularProperCurveCat k) (n f : ℕ)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (v : FlagVar (C.toScheme.genus k + n) f 0) :
    have := smoothOfRelativeDimension_regularProperCurve C
    (brillSpecVal C n f P₀ hP₀ R hR v).toLineBundleClass =
      baseFlagVal (brillSourceFilt C n P₀ hP₀) (brillTargetFilt C n f P₀ hP₀ R hR) v := by
  dsimp only
  have := smoothOfRelativeDimension_regularProperCurve C
  cases v with
  | eVar j =>
    rw [baseFlagVal_eVar]
    simp only [brillSpecVal, brillSourceFilt, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_tensorProduct]
    by_cases h : j.rev.val < C.toScheme.genus k
    · rw [dite_eq_left h, CurveLineBundleSpec.toLineBundleClass_inv,
        toLineBundleClass_twistSheafSpec]
      dsimp only [poincareFiltQuot]
      rw [dite_eq_left h, LineBundleClass.mk_trivial, mul_one]
    · rw [dite_eq_right h, CurveLineBundleSpec.toLineBundleClass_inv,
        CurveLineBundleSpec.toLineBundleClass_mul, toLineBundleClass_twistSheafSpec,
        ← pullback_diagEmbed_toLineBundleClass, toLineBundleClass_poincareStepSpec]
      dsimp only [poincareFiltQuot]
      rw [dite_eq_right h, diagEmbedLast, LineBundleClass.pullback_mk]
  | fVar r =>
    rw [baseFlagVal_fVar]
    simp only [brillSpecVal, brillTargetFilt,
      CurveLineBundleSpec.toLineBundleClass_mul, toLineBundleClass_twistSheafSpec,
      ← pullback_insertPoint_toLineBundleClass, toLineBundleClass_poincareStepSpec,
      LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk, insertPointLast,
      poincareSheaf]
  | tVar i => exact Fin.elim0 i

private lemma ringHom_smul_evenCohom {g n : ℕ}
    (f : EvenCohom g (n + 1) →+* EvenCohom g n) (a : ℚ) (x : EvenCohom g (n + 1)) :
    f (a • x) = a • f x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  have hd : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have h1 : (a.den : ℚ) * a = a.num := Rat.den_mul_eq_num a
  have hd_map : f (algebraMap ℚ (EvenCohom g (n + 1)) (a.den : ℚ)) =
      algebraMap ℚ (EvenCohom g n) (a.den : ℚ) := by
    rw [map_natCast, map_natCast, map_natCast]
  have hn_map : f (algebraMap ℚ (EvenCohom g (n + 1)) (a.num : ℚ)) =
      algebraMap ℚ (EvenCohom g n) (a.num : ℚ) := by
    rw [map_intCast, map_intCast, map_intCast]
  have h2 : algebraMap ℚ (EvenCohom g n) (a.den : ℚ) *
        f (algebraMap ℚ (EvenCohom g (n + 1)) a) =
      algebraMap ℚ (EvenCohom g n) (a.den : ℚ) * algebraMap ℚ (EvenCohom g n) a := by
    calc algebraMap ℚ (EvenCohom g n) (a.den : ℚ) *
          f (algebraMap ℚ (EvenCohom g (n + 1)) a)
        = f (algebraMap ℚ (EvenCohom g (n + 1)) (a.den : ℚ)) *
            f (algebraMap ℚ (EvenCohom g (n + 1)) a) := by rw [hd_map]
      _ = f (algebraMap ℚ (EvenCohom g (n + 1)) ((a.den : ℚ) * a)) := by
            rw [← map_mul, ← map_mul]
      _ = algebraMap ℚ (EvenCohom g n) (a.num : ℚ) := by rw [h1, hn_map]
      _ = algebraMap ℚ (EvenCohom g n) (a.den : ℚ) * algebraMap ℚ (EvenCohom g n) a := by
            rw [← map_mul, h1]
  calc f (algebraMap ℚ (EvenCohom g (n + 1)) a)
      = algebraMap ℚ (EvenCohom g n) (a.den : ℚ)⁻¹ *
          (algebraMap ℚ (EvenCohom g n) (a.den : ℚ) *
            f (algebraMap ℚ (EvenCohom g (n + 1)) a)) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    _ = algebraMap ℚ (EvenCohom g n) (a.den : ℚ)⁻¹ *
          (algebraMap ℚ (EvenCohom g n) (a.den : ℚ) * algebraMap ℚ (EvenCohom g n) a) := by
        rw [h2]
    _ = algebraMap ℚ (EvenCohom g n) a := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]

/-- Computing `-c₁(brillSpecVal (.eVar j))` gives `brillChernRoots g n j.rev`. -/
theorem neg_toCohom_brillSpecVal_eVar (C : RegularProperCurveCat k) (n f : ℕ)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (j : Fin (C.toScheme.genus k + n)) :
    -((brillSpecVal C n f P₀ hP₀ R hR (.eVar j)).toCohom (C.toScheme.genus k)) =
      brillChernRoots (C.toScheme.genus k) n j.rev := by
  have := smoothOfRelativeDimension_regularProperCurve C
  let g := C.toScheme.genus k
  dsimp only [brillSpecVal]
  by_cases h : j.rev.val < g
  · rw [dite_eq_left h, brillChernRoots_of_lt h, CurveLineBundleSpec.toCohom_inv, neg_neg,
      toCohom_twistSheafSpec]
  · rw [dite_eq_right h, brillChernRoots_of_not_lt h, CurveLineBundleSpec.toCohom_inv, neg_neg,
      CurveLineBundleSpec.toCohom_mul, toCohom_twistSheafSpec, toCohom_resDiagSpec C]
    let m : Fin n := ⟨j.rev.val - g, by omega⟩
    rw [toCohom_poincareStepSpec C n hg P₀ hP₀ (m.val + 1) (Nat.succ_le_of_lt m.isLt)]
    rw [map_add, ringHom_smul_evenCohom, map_sum]
    have hlast : resDiag (g := g) (Fin.castSucc_lt_last m) (xClass (Fin.last n)) = xClass m := by
      rw [resDiag_xClass, contractIdx_j]
      rfl
    have hterm : ∀ r : Fin n,
        resDiag (g := g) (Fin.castSucc_lt_last m)
          (if r.val < m.val + 1 then diagClass r.castSucc (Fin.last n) else 0) =
        if r = m then (2 - 2 * (g : ℚ)) • xClass m
        else if r < m then xClass r + xClass m + gammaClass r m
        else 0 := by
      intro r
      by_cases hrm : r = m
      · subst hrm
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (Nat.lt_succ_self _) hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), resDiag_diagClass_ij]
        rfl
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hrm)]
        by_cases hlt : r < m
        · have hlt' : r.val < m.val + 1 := Nat.lt_succ_of_lt hlt
          rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hlt' hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd hlt hc)]
          have h1 : contractIdx (Fin.castSucc_lt_last m) r.castSucc = r := by
            simpa only [Fin.succAbove_last] using contractIdx_succAbove (Fin.castSucc_lt_last m) r
          have h2 : contractIdx (Fin.castSucc_lt_last m) (Fin.last n) = m := by
            rw [contractIdx_j]; rfl
          have hne : contractIdx (Fin.castSucc_lt_last m) r.castSucc ≠
              contractIdx (Fin.castSucc_lt_last m) (Fin.last n) := by
            rw [h1, h2]
            exact ne_of_lt hlt
          rw [resDiag_diagClass_of_contractIdx_ne (Fin.castSucc_lt_last m) hne, h1, h2,
            diagClass_def]
        · have hge : ¬ r.val < m.val + 1 := by
            intro h1
            have : r.val < m.val := by
              have hne : r.val ≠ m.val := fun hv ↦ hrm (Fin.ext hv)
              omega
            exact hlt this
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hge),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc hlt), map_zero]
    rw [hlast]
    simp_rw [hterm]
    -- Expand `sClass g n` into `< m`, `= m`, `> m` and simplify!
    have hsSplit : sClass g n =
        (∑ r : Fin n, if r < m then xClass r else 0) + xClass m +
          (∑ r : Fin n, if m < r then xClass r else 0) := by
      rw [sClass_def]
      have htermS : ∀ r : Fin n,
          xClass (g := g) r =
            (if r < m then xClass r else 0) + (if r = m then xClass r else 0) +
              (if m < r then xClass r else 0) := by
        intro r
        rcases lt_trichotomy r m with h1 | h2 | h3
        · simp [h1, ne_of_lt h1, not_lt_of_gt h1]
        · subst h2; simp
        · simp [h3, ne_of_gt h3, not_lt_of_gt h3]
      conv_lhs => arg 2; ext r; rw [htermS r]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsumDiag :
        (∑ r : Fin n,
          if r = m then (2 - 2 * (g : ℚ)) • xClass (g := g) m
          else if r < m then xClass r + xClass m + gammaClass r m
          else 0) =
        (2 - 2 * (g : ℚ)) • xClass (g := g) m +
          (∑ r : Fin n, if r < m then xClass r else 0) +
          (m.val : ℚ) • xClass m +
          (∑ r : Fin n, if r < m then gammaClass r m else 0) := by
      have htermD : ∀ r : Fin n,
          (if r = m then (2 - 2 * (g : ℚ)) • xClass (g := g) m
            else if r < m then xClass r + xClass m + gammaClass r m
            else 0) =
          (if r = m then (2 - 2 * (g : ℚ)) • xClass m else 0) +
          (if r < m then xClass r else 0) +
          (if r < m then xClass m else 0) +
          (if r < m then gammaClass r m else 0) := by
        intro r
        by_cases hrm : r = m
        · subst hrm; simp
        · by_cases hlt : r < m <;> simp [hrm, hlt]
      simp_rw [htermD, Finset.sum_add_distrib]
      have hcard : (∑ r : Fin n, if r < m then xClass (g := g) m else 0) =
          (m.val : ℚ) • xClass m := by
        rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
        congr 1
        have hflt : (Finset.univ.filter fun r : Fin n ↦ r < m).card = m.val := by
          have hbij : (Finset.univ.filter fun r : Fin n ↦ r < m) =
              Finset.univ.map ⟨fun i : Fin m.val ↦ ⟨i.val, lt_trans i.isLt m.isLt⟩,
                fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hr
              exact ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
            · rintro ⟨i, rfl⟩
              exact i.isLt
          rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact congrArg Nat.cast hflt
      rw [hcard]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsumDiag, hsSplit]
    have hcoeff : ((2 * (g : ℤ) - 1 : ℤ) : ℚ) • xClass (g := g) m +
        (2 - 2 * (g : ℚ)) • xClass m = xClass m := by
      rw [← add_smul]
      push_cast
      have h1 : (2 * (g : ℚ) - 1) + (2 - 2 * (g : ℚ)) = 1 := by ring
      rw [h1, one_smul]
    have hzero : -xClass (g := g) m + ((2 * (g : ℤ) - 1 : ℤ) : ℚ) • xClass m +
        (2 - 2 * (g : ℚ)) • xClass m = 0 := by
      rw [add_assoc, hcoeff, neg_add_cancel]
    have hfin : -((∑ r : Fin n, if r < m then xClass (g := g) r else 0) + xClass m +
          (∑ r : Fin n, if m < r then xClass r else 0)) +
        (((2 * (g : ℤ) - 1 : ℤ) : ℚ) • xClass m +
          ((2 - 2 * (g : ℚ)) • xClass m +
            (∑ r : Fin n, if r < m then xClass r else 0) +
            (m.val : ℚ) • xClass m +
            (∑ r : Fin n, if r < m then gammaClass r m else 0))) =
        (m.val : ℚ) • xClass m - (∑ r : Fin n, if m < r then xClass r else 0) +
          (∑ r : Fin n, if r < m then gammaClass r m else 0) := by
      calc _ = (-xClass (g := g) m + ((2 * (g : ℤ) - 1 : ℤ) : ℚ) • xClass m +
              (2 - 2 * (g : ℚ)) • xClass m) +
            ((m.val : ℚ) • xClass m - (∑ r : Fin n, if m < r then xClass r else 0) +
              (∑ r : Fin n, if r < m then gammaClass r m else 0)) := by abel
        _ = _ := by rw [hzero, zero_add]
    exact hfin

/-- Computing `-c₁(brillSpecVal (.fVar r))` gives `0`. -/
theorem neg_toCohom_brillSpecVal_fVar (C : RegularProperCurveCat k) (n f : ℕ)
    (hg : 1 ≤ C.toScheme.genus k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (r : Fin f) :
    -((brillSpecVal C n f P₀ hP₀ R hR (.fVar r)).toCohom (C.toScheme.genus k)) = 0 := by
  have := smoothOfRelativeDimension_regularProperCurve C
  let g := C.toScheme.genus k
  dsimp only [brillSpecVal]
  rw [CurveLineBundleSpec.toCohom_mul, toCohom_twistSheafSpec, toCohom_resPointSpec,
    toCohom_poincareStepSpec C n hg P₀ hP₀ n le_rfl, map_add, ringHom_smul_evenCohom, map_sum,
    resPoint_xClass_self, smul_zero, zero_add]
  have hsum : (∑ a : Fin n,
        resPoint (g := g) (Fin.last n)
          (if a.val < n then diagClass a.castSucc (Fin.last n) else 0)) = sClass g n := by
    rw [sClass_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd a.isLt hc), ← Fin.succAbove_last,
      resPoint_diagClass_self_right]
  rw [hsum, neg_add_cancel, neg_zero]

end BrillBundlePackage

end AlgebraicGeometry.BrillNoetherModuli.CurvePowerBundle
