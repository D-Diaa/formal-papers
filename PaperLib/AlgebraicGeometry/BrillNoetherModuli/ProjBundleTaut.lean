/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush

/-!
# Tautological Quotient and Kernel Bundle on a Projective Bundle

For any finite locally free sheaf `E` on a scheme `X`, this file constructs the canonical
tautological quotient morphism on the projective bundle `p : ℙ(E) := Proj_X(Sym E) ⟶ X`:

`projBundleTautQuot E : p^* E ⟶ 𝒪_{ℙ(E)}(1)`

adjoint to `E ≅ Sym¹ E ⟶ p_* 𝒪_{ℙ(E)}(1)`, and proves:

1. **Local splitting on standard charts**: around every point `y ∈ ℙ(E)`, over a standard open
   `D₊(aᵢ)` of a chart `Proj(⨁ n, Γ(Symⁿ E, U))`, the pullback of `projBundleTautQuot E` is a
   split epimorphism `𝒪^{⊕ I} ↠ 𝒪` with kernel `𝒪^{⊕ (I \ {i})}`.
2. **Global epimorphism and finite local freeness of the kernel**:
   `epi_projBundleTautQuot E : Epi (projBundleTautQuot E)` and
   `projBundleKernel E : FiniteLocallyFreeSheaf (projBundle E)` with underlying module
   `kernel (projBundleTautQuot E)`.
3. **Exact sequence and rank formula**: `projBundleTautShortComplex E` is a short exact sequence
   `0 → projBundleKernel E → p^* E → 𝒪_{ℙ(E)}(1) → 0` with
   `(projBundleKernel E).rank y = E.rank (p y) - 1` at every point `y : ℙ(E)`.

## Main declarations

In `AlgebraicGeometry.BrillNoetherModuli.ProjBundleTaut`:

* `projBundleDegOneIso`, `projBundleTautQuotAdj`, `projBundleTautQuotCore`, `projBundleTautQuot`:
  the degree-1 identification `E ≅ (Sym E)₁`, adjoint morphism `E ⟶ p_* 𝒪_{ℙ(E)}(1)`, and
  tautological quotient morphism `p^* E ⟶ 𝒪_{ℙ(E)}(1)`.
* `epi_projBundleTautQuot`, `isFiniteLocallyFree_kernel_projBundleTautQuot`, `projBundleKernel`,
  `projBundleKernel_obj`: epimorphism property of the tautological quotient and construction of the
  finite locally free tautological kernel bundle `K = ker(p^* E ↠ 𝒪_{ℙ(E)}(1))`.
* `projBundleTautShortComplex`, `shortExact_projBundleTautShortComplex`,
  `rank_projBundleKernel_apply`, `exists_affineOpen_splitting_projBundleTautShortComplex`:
  the tautological short exact sequence `0 → K → p^* E → 𝒪_{ℙ(E)}(1) → 0`, its pointwise rank
  formula `rank(K, y) = rank(E, p y) - 1`, and local affine splittings.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite DirectSum
open AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush

namespace AlgebraicGeometry.BrillNoetherModuli.ProjBundleTaut

universe u

section SplitEpiKernel

variable {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞]

/-- If `π : ⨁_{i ∈ I} X ⟶ X` satisfies `ι i₀ ≫ π = 𝟙 X`, then `kernel π ≅ ⨁_{j ≠ i₀} X`. -/
private def splitBiproductKernelIso {I : Type u} [DecidableEq I] (X : 𝒞)
    (i₀ : I) [HasBiproduct fun _ : I ↦ X] [HasBiproduct fun _ : {j : I // j ≠ i₀} ↦ X]
    (π : (⨁ fun _ : I ↦ X) ⟶ X) (hπ : biproduct.ι (fun _ : I ↦ X) i₀ ≫ π = 𝟙 X) :
    kernel π ≅ ⨁ fun _ : {j : I // j ≠ i₀} ↦ X := by
  let s : X ⟶ ⨁ fun _ : I ↦ X := biproduct.ι (fun _ : I ↦ X) i₀
  let k : (⨁ fun _ : {j : I // j ≠ i₀} ↦ X) ⟶ (⨁ fun _ : I ↦ X) :=
    biproduct.desc fun j ↦
      biproduct.ι (fun _ : I ↦ X) j.1 - (biproduct.ι (fun _ : I ↦ X) j.1 ≫ π) ≫ s
  let r : (⨁ fun _ : I ↦ X) ⟶ (⨁ fun _ : {j : I // j ≠ i₀} ↦ X) :=
    biproduct.lift fun j ↦ biproduct.π (fun _ : I ↦ X) j.1
  have hkπ : k ≫ π = 0 := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    simp only [k, s, biproduct.ι_desc_assoc, Preadditive.sub_comp, Category.assoc, hπ,
      Category.comp_id, sub_self, comp_zero]
  have hkr : k ≫ r = 𝟙 (⨁ fun _ : {j : I // j ≠ i₀} ↦ X) := by
    refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun j' ↦ ?_
    simp only [k, r, s, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
      Preadditive.sub_comp, biproduct.ι_π, Category.id_comp]
    have hne : i₀ ≠ j'.1 := j'.2.symm
    simp only [hne, ↓reduceDIte, comp_zero, sub_zero]
    by_cases hjj' : j = j'
    · subst hjj'
      simp
    · have hval : j.1 ≠ j'.1 := fun h ↦ hjj' (Subtype.ext h)
      simp [hval, hjj']
  have htot : r ≫ k + π ≫ s = 𝟙 (⨁ fun _ : I ↦ X) := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    simp only [Preadditive.comp_add, Category.comp_id]
    by_cases hj : j = i₀
    · rw [hj]
      have hr0 : biproduct.ι (fun _ : I ↦ X) i₀ ≫ r = 0 := by
        refine biproduct.hom_ext _ _ fun j' ↦ ?_
        simp only [r, Category.assoc, biproduct.lift_π, biproduct.ι_π, zero_comp]
        exact dite_eq_right_iff.mpr fun h ↦ absurd h j'.2.symm
      rw [← Category.assoc, hr0, zero_comp, zero_add, ← Category.assoc, hπ, Category.id_comp]
    · let j' : {j : I // j ≠ i₀} := ⟨j, hj⟩
      have hrj : biproduct.ι (fun _ : I ↦ X) j ≫ r =
          biproduct.ι (fun _ : {j : I // j ≠ i₀} ↦ X) j' := by
        refine biproduct.hom_ext _ _ fun l ↦ ?_
        simp only [r, Category.assoc, biproduct.lift_π, biproduct.ι_π]
        by_cases hjl : j = l.1
        · have hEq : j' = l := Subtype.ext hjl
          rw [← hEq]
          simp [j']
        · have hne : j' ≠ l := fun h ↦ hjl (congrArg Subtype.val h)
          simp [hjl, hne]
      rw [← Category.assoc, hrj]
      simp only [k, biproduct.ι_desc, j', Category.assoc, sub_add_cancel]
  let c : KernelFork π := KernelFork.ofι k hkπ
  have hc : IsLimit c := KernelFork.IsLimit.ofι k hkπ (fun {T} f _ ↦ f ≫ r)
    (fun {T} f hf ↦ by
      calc (f ≫ r) ≫ k = f ≫ (r ≫ k) := Category.assoc f r k
        _ = f ≫ (r ≫ k + π ≫ s) - f ≫ (π ≫ s) := by
            rw [Preadditive.comp_add, add_sub_cancel_right]
        _ = f ≫ 𝟙 _ - (f ≫ π) ≫ s := by rw [htot, Category.assoc]
        _ = f := by rw [hf, zero_comp, Category.comp_id, sub_zero])
    (fun {T} f _ m hm ↦ by
      calc m = m ≫ 𝟙 _ := (Category.comp_id m).symm
        _ = m ≫ (k ≫ r) := by rw [hkr]
        _ = (m ≫ k) ≫ r := (Category.assoc m k r).symm
        _ = f ≫ r := by rw [hm])
  exact (limit.isoLimitCone ⟨c, hc⟩)

end SplitEpiKernel

section TautologicalQuotient

variable {X : Scheme.{u}}

/-- The canonical isomorphism `E ≅ (Sym E)₁` identifying `E` with the degree-1 component of
`projBundleAlg E`. -/
def projBundleDegOneIso (E : FiniteLocallyFreeSheaf X) :
    E.obj ≅ (projBundleAlg E).X 1 :=
  ((SheafOfModules.symmetricPowerOneIso X.sheaf).app E.obj).symm ≪≫
    eqToIso (gradedSymmetricAlgebra_obj_obj_X
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) 1).symm

/-- The adjoint tautological morphism `E ⟶ p_* 𝒪_{ℙ(E)}(1)` obtained from
`E ≅ (Sym E)₁ ⟶ p_* 𝒪_{ℙ(E)}(1)`. -/
def projBundleTautQuotAdj (E : FiniteLocallyFreeSheaf X) :
    E.obj ⟶ (pushforward (projBundleToBase E)).obj (projBundleO E 1).obj :=
  (projBundleDegOneIso E).hom ≫
    (projBundleAlg E).relativeProjToTwistingSheaf (j := 1) (n := 1) rfl

/-- The unbundled tautological morphism `p^* E ⟶ 𝒪_{ℙ(E)}(1)` in `(projBundle E).Modules`. -/
def projBundleTautQuotCore (E : FiniteLocallyFreeSheaf X) :
    (Scheme.Modules.pullback (projBundleToBase E)).obj E.obj ⟶ (projBundleO E 1).obj :=
  ((pullbackPushforwardAdjunction (projBundleToBase E)).homEquiv
    E.obj (projBundleO E 1).obj).symm (projBundleTautQuotAdj E)

/-- **The tautological quotient morphism** `p^* E ⟶ 𝒪_{ℙ(E)}(1)` on `ℙ(E)`. -/
def projBundleTautQuot (E : FiniteLocallyFreeSheaf X) :
    ((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj E).obj ⟶ (projBundleO E 1).obj :=
  eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (projBundleToBase E) E) ≫
    projBundleTautQuotCore E

end TautologicalQuotient

section LocalTrivialization

private lemma bijective_pullbackSectionsLE_ι_image {Z : Scheme.{u}} (V : Z.Opens)
    (M : Z.Modules) (W : V.toScheme.Opens) :
    Function.Bijective (V.ι.pullbackSectionsLE M (V.ι ''ᵁ W) W (V.ι.preimage_image_eq W).ge) := by
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction V.ι)
    (pullbackPushforwardAdjunction V.ι) M
  have h₁ : IsIso (((restrictAdjunction V.ι).unit.app M).app (V.ι ''ᵁ W)) :=
    isIso_restrictAdjunction_unit_app_app V M (V.ι_image_le W)
  have h₂ : IsIso (((Scheme.Modules.pullback V.ι).obj M).presheaf.map
      (homOfLE (V.ι.preimage_image_eq W).ge).op) := by
    have : homOfLE (V.ι.preimage_image_eq W).ge = eqToHom (V.ι.preimage_image_eq W).symm :=
      Subsingleton.elim _ _
    rw [this]
    infer_instance
  have h₃ : (V.ι.pullbackSectionsLE M (V.ι ''ᵁ W) W (V.ι.preimage_image_eq W).ge :
        Γ(M, V.ι ''ᵁ W) → Γ((Scheme.Modules.pullback V.ι).obj M, W)) =
      ((Scheme.Modules.pullback V.ι).obj M).presheaf.map
          (homOfLE (V.ι.preimage_image_eq W).ge).op ∘
        ((restrictFunctorIsoPullback V.ι).hom.app M).app (V.ι ⁻¹ᵁ (V.ι ''ᵁ W)) ∘
        ((restrictAdjunction V.ι).unit.app M).app (V.ι ''ᵁ W) := by
    ext s
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply, ← hu]
    rfl
  rw [h₃]
  exact (ConcreteCategory.bijective_of_isIso _).comp
    ((ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _))

private lemma toTwistingSheaf_eq_chartGenerator
    {R : Type u} {σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (a : R) (ha : a ∈ 𝒜 1) :
    Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) (Proj.basicOpen 𝒜 a) ⟨a, ha⟩ =
      Proj.twistingSheaf.chartGenerator 1 a ha (Proj.basicOpen 𝒜 a) le_rfl := by
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  erw [Proj.toTwistingSheaf_apply_apply, Proj.twistingSheaf.chartGenerator_apply]
  have h1 : (1 : ℤ).toNat = 1 := rfl
  have h2 : (-1 : ℤ).toNat = 0 := rfl
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  change (a ^ (-1 : ℤ).toNat) * a = 1 * (a ^ (1 : ℤ).toNat)
  rw [h1, h2, pow_zero, pow_one]

private lemma res_toTwistingSheaf_eq_chartGenerator
    {R : Type u} {σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (a : R) (ha : a ∈ 𝒜 1)
    {W : (Proj 𝒜).Opens} (hVW : Proj.basicOpen 𝒜 a ≤ W) :
    (Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE hVW).op
        (Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) W ⟨a, ha⟩) =
      Proj.twistingSheaf.chartGenerator 1 a ha (Proj.basicOpen 𝒜 a) le_rfl := by
  rw [Proj.res_toTwistingSheaf, toTwistingSheaf_eq_chartGenerator a ha]

private lemma bijective_smul_chartGenerator
    {R : Type u} {σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (a : R) (ha : a ∈ 𝒜 1)
    (U : (Proj 𝒜).Opens) (hU : U ≤ Proj.basicOpen 𝒜 a) :
    Function.Bijective (fun r : Γ(Proj 𝒜, U) ↦
      r • (Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE hU).op
        (Proj.twistingSheaf.chartGenerator 1 a ha (Proj.basicOpen 𝒜 a) le_rfl)) := by
  have hfn : (fun r : Γ(Proj 𝒜, U) ↦
        r • (Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE hU).op
          (Proj.twistingSheaf.chartGenerator 1 a ha (Proj.basicOpen 𝒜 a) le_rfl)) =
      ⇑(Proj.twistingSheaf.chartSectionsLinearEquiv 1 a ha U hU) := by
    funext r
    rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, Proj.twistingSheaf.res_chartGenerator]
  rw [hfn]
  exact (Proj.twistingSheaf.chartSectionsLinearEquiv 1 a ha U hU).bijective

private lemma isIso_of_app_top_one_eq_pullbackSectionsLE
    {W₀ : Scheme.{u}} (V : W₀.Opens) (tw : W₀.Modules) (sV : Γ(tw, V))
    (hbij : ∀ (U : W₀.Opens) (hUV : U ≤ V),
      Function.Bijective (fun r : Γ(W₀, U) ↦ r • tw.presheaf.map (homOfLE hUV).op sV))
    (α : 𝟙_ V.toScheme.Modules ⟶ (Scheme.Modules.pullback V.ι).obj tw)
    (hα : α.app ⊤ (1 : Γ(V.toScheme, ⊤)) =
      V.ι.pullbackSectionsLE tw V ⊤ V.ι_preimage_self.ge sV) :
    IsIso α := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun W ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have hWle : W ≤ V.ι ⁻¹ᵁ (V.ι ''ᵁ W) := (V.ι.preimage_image_eq W).ge
  have hWim : V.ι ''ᵁ W ≤ V := V.ι_image_le W
  have hWtop : W ≤ V.ι ⁻¹ᵁ V := le_top.trans V.ι_preimage_self.ge
  have hAppIso : IsIso (V.ι.appLE (V.ι ''ᵁ W) W hWle) :=
    inferInstanceAs (IsIso (V.ι.app (V.ι ''ᵁ W) ≫
      V.toScheme.presheaf.map (eqToHom (V.ι.preimage_image_eq W).symm).op))
  have hAppBij : Function.Bijective (V.ι.appLE (V.ι ''ᵁ W) W hWle) :=
    ConcreteCategory.bijective_of_isIso _
  have hPullBij : Function.Bijective (V.ι.pullbackSectionsLE tw (V.ι ''ᵁ W) W hWle) :=
    bijective_pullbackSectionsLE_ι_image V tw W
  have hChartBij := hbij (V.ι ''ᵁ W) hWim
  have hEq : ∀ r : Γ(W₀, V.ι ''ᵁ W),
      α.app W (V.ι.appLE (V.ι ''ᵁ W) W hWle r) =
      V.ι.pullbackSectionsLE tw (V.ι ''ᵁ W) W hWle
        (r • tw.presheaf.map (homOfLE hWim).op sV) := by
    intro r
    have hsmul : α.app W (V.ι.appLE (V.ι ''ᵁ W) W hWle r) =
        V.ι.appLE (V.ι ''ᵁ W) W hWle r • α.app W (1 : Γ(V.toScheme, W)) := by
      have h1 : V.ι.appLE (V.ι ''ᵁ W) W hWle r =
          V.ι.appLE (V.ι ''ᵁ W) W hWle r • (1 : Γ(V.toScheme, W)) :=
        ((smul_eq_mul _ _).trans (mul_one _)).symm
      conv_lhs => rw [h1]
      exact α.app_smul (V.ι.appLE (V.ι ''ᵁ W) W hWle r) (1 : Γ(V.toScheme, W))
    have hnat : α.app W (1 : Γ(V.toScheme, W)) =
        ((Scheme.Modules.pullback V.ι).obj tw).presheaf.map (homOfLE le_top).op
          (α.app ⊤ (1 : Γ(V.toScheme, ⊤))) := by
      have hn := ConcreteCategory.congr_hom
        (α.mapPresheaf.naturality (homOfLE (le_top : W ≤ ⊤)).op) (1 : Γ(V.toScheme, ⊤))
      have h1 : (𝟙_ V.toScheme.Modules).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
          (1 : Γ(V.toScheme, ⊤)) = (1 : Γ(V.toScheme, W)) :=
        map_one (V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
      exact (congrArg (α.app W) h1).symm.trans hn
    have hres : ((Scheme.Modules.pullback V.ι).obj tw).presheaf.map (homOfLE le_top).op
        (V.ι.pullbackSectionsLE tw V ⊤ V.ι_preimage_self.ge sV) =
        V.ι.pullbackSectionsLE tw (V.ι ''ᵁ W) W hWle
          (tw.presheaf.map (homOfLE hWim).op sV) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have hsub : (homOfLE V.ι_preimage_self.ge).op ≫ (homOfLE le_top).op =
          (homOfLE hWtop).op := Subsingleton.elim _ _
      rw [hsub, ← Scheme.Hom.pullbackSectionsLE_apply V.ι tw V W hWtop,
        ← Scheme.Hom.pullbackSectionsLE_map V.ι tw V W hWtop (homOfLE hWim) hWle]
    rw [hsmul, hnat, hα, hres, ← map_smulₛₗ]
  have hCompBij : Function.Bijective ((⇑(α.app W)) ∘ (⇑(V.ι.appLE (V.ι ''ᵁ W) W hWle))) := by
    have hFun : (⇑(α.app W)) ∘ (⇑(V.ι.appLE (V.ι ''ᵁ W) W hWle)) =
        (⇑(V.ι.pullbackSectionsLE tw (V.ι ''ᵁ W) W hWle)) ∘
          (fun r : Γ(W₀, V.ι ''ᵁ W) ↦ r • tw.presheaf.map (homOfLE hWim).op sV) :=
      funext hEq
    rw [hFun]
    exact hPullBij.comp hChartBij
  exact (Function.Bijective.of_comp_iff _ hAppBij).mp hCompBij

private lemma iso_hom_inv_app {W : Scheme.{u}} {M N : W.Modules} (e : M ≅ N)
    (U : W.Opens) (x : Γ(M, U)) :
    e.inv.app U (e.hom.app U x) = x :=
  congrArg (fun φ : M ⟶ M ↦ φ.app U x) e.hom_inv_id

private lemma comp_pushforward_map_app {W Z : Scheme.{u}} (f : W ⟶ Z) {A : Z.Modules}
    {M N : W.Modules} (g : A ⟶ (pushforward f).obj M) (h : M ⟶ N)
    (V : Z.Opens) (s : Γ(A, V)) :
    (g ≫ (pushforward f).map h).app V s = h.app (f ⁻¹ᵁ V) (g.app V s) :=
  rfl

private lemma restrictFunctorIsoPullback_inv_app_pullbackSectionsLE
    {W Z : Scheme.{u}} (f : W ⟶ Z) [IsOpenImmersion f] (M : Z.Modules)
    (V : Z.Opens) (s : Γ(M, V)) :
    (((restrictFunctorIsoPullback f).app M).inv).app (f ⁻¹ᵁ V)
      (f.pullbackSectionsLE M V (f ⁻¹ᵁ V) le_rfl s) =
      ((restrictAdjunction f).unit.app M).app V s := by
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_apply]
  have hu : ((restrictAdjunction f).unit.app M) ≫
      (pushforward f).map ((restrictFunctorIsoPullback f).app M).hom =
      (pullbackPushforwardAdjunction f).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction f)
      (pullbackPushforwardAdjunction f) M
  have h1 : ((pullbackPushforwardAdjunction f).unit.app M).app V s =
      (((restrictFunctorIsoPullback f).app M).hom).app (f ⁻¹ᵁ V)
        (((restrictAdjunction f).unit.app M).app V s) :=
    (congrArg (fun φ : M ⟶ (pushforward f).obj ((Scheme.Modules.pullback f).obj M) ↦
      φ.app V s) hu.symm).trans
      (comp_pushforward_map_app f ((restrictAdjunction f).unit.app M)
        ((restrictFunctorIsoPullback f).app M).hom V s)
  rw [h1]
  exact iso_hom_inv_app ((restrictFunctorIsoPullback f).app M) (f ⁻¹ᵁ V)
    (((restrictAdjunction f).unit.app M).app V s)

private lemma restrictGluedHom_app_map_eq_π
    {J : Type u} [SmallCategory J] {F : J ⥤ Scheme.{u}}
    [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)] [(F ⋙ Scheme.forget).IsLocallyDirected]
    [Quiver.IsThin J] (D : TauCeti.ModulesGlueData F) (i : J)
    (U : (colimit F).Opens) (s : Γ(D.glued, U)) :
    (D.restrictGluedHom i).app (colimit.ι F i ⁻¹ᵁ U)
      (D.glued.presheaf.map (homOfLE ((colimit.ι F i).image_preimage_le U)).op s) =
      (D.π i).app U s := by
  let ι := colimit.ι F i
  refine (D.restrictGluedHom_app_apply i (ι ⁻¹ᵁ U) _).trans ?_
  have hnat := (D.π i).mapPresheaf.naturality_apply (homOfLE (ι.image_preimage_le U)).op s
  simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
  rw [hnat]
  have hcomp : ((D.obj i).presheaf.map (homOfLE (ι.preimage_mono (ι.image_preimage_le U))).op ≫
      (D.obj i).presheaf.map (eqToHom (ι.preimage_image_eq (ι ⁻¹ᵁ U)).symm).op) =
      𝟙 ((D.obj i).presheaf.obj (op (ι ⁻¹ᵁ U))) := by
    rw [← CategoryTheory.Functor.map_comp,
      show (homOfLE (ι.preimage_mono (ι.image_preimage_le U))).op ≫
          (eqToHom (ι.preimage_image_eq (ι ⁻¹ᵁ U)).symm).op = 𝟙 (op (ι ⁻¹ᵁ U)) from
        Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id]
  exact congrArg (fun φ ↦ φ ((D.π i).app U s)) hcomp

private lemma relativeProj_restrict_app_pullbackSectionsLE
    {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (Ua : X.AffineZariskiSite) (c : Γ(A.X 1, Ua.toOpens)) :
    ((((restrictFunctorIsoPullback (A.relativeProjCover.f Ua)).app
          (A.relativeProjTwistingSheaf 1)).symm ≪≫
        A.restrictRelativeProjTwistingSheafIso 1 Ua).hom.app
      (A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens)))
        ((A.relativeProjCover.f Ua).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
          (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens)
          (A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens)) le_rfl
          ((A.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app Ua.toOpens c)) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading Ua.toOpens) (rfl : ((1 : ℕ) : ℤ) = 1)
        (A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))
        ⟨DirectSum.of (fun n ↦ Γ(A.X n, Ua.toOpens)) 1 c,
          A.of_mem_gradedSectionsGrading 1 c⟩ := by
  let s : Γ(A.relativeProjTwistingSheaf 1, A.relativeProjToBase ⁻¹ᵁ Ua.toOpens) :=
    (A.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app Ua.toOpens c
  have h1 := restrictFunctorIsoPullback_inv_app_pullbackSectionsLE (A.relativeProjCover.f Ua)
    (A.relativeProjTwistingSheaf 1) (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens) s
  have h2 : ((restrictAdjunction (A.relativeProjCover.f Ua)).unit.app
        (A.relativeProjTwistingSheaf 1)).app (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens) s =
      (A.relativeProjTwistingSheaf 1).presheaf.map
        (homOfLE ((A.relativeProjCover.f Ua).image_preimage_le
          (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))).op s :=
    congrArg (fun g ↦ g s) (Scheme.Modules.restrictAdjunction_unit_app_app
      (A.relativeProjCover.f Ua) (A.relativeProjTwistingSheaf 1)
      (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))
  have h3 : (A.restrictRelativeProjTwistingSheafIso 1 Ua).hom.app
        (A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))
        ((A.relativeProjTwistingSheaf 1).presheaf.map
          (homOfLE ((A.relativeProjCover.f Ua).image_preimage_le
            (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))).op s) =
      ((A.relativeProjTwistingSheafGlueData 1).restrictGluedHom Ua).app
        (A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))
        ((A.relativeProjTwistingSheaf 1).presheaf.map
          (homOfLE ((A.relativeProjCover.f Ua).image_preimage_le
            (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))).op s) :=
    congrArg (fun g : (A.relativeProjTwistingSheaf 1).restrict (A.relativeProjCover.f Ua) ⟶
        Proj.twistingSheaf (A.gradedSectionsGrading Ua.toOpens) 1 ↦
      g.app _ _) (CommMon.restrictRelativeProjTwistingSheafIso_hom A 1 Ua)
  have h4 := restrictGluedHom_app_map_eq_π (A.relativeProjTwistingSheafGlueData 1) Ua
    (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens) s
  have hstep : (A.restrictRelativeProjTwistingSheafIso 1 Ua).hom.app
        (A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))
        ((((restrictFunctorIsoPullback (A.relativeProjCover.f Ua)).app
            (A.relativeProjTwistingSheaf 1)).inv).app
          (A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens))
          ((A.relativeProjCover.f Ua).pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
            (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens)
            (A.relativeProjCover.f Ua ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens)) le_rfl s)) =
      ((A.relativeProjTwistingSheafGlueData 1).π Ua).app (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens) s :=
    (congrArg ((A.restrictRelativeProjTwistingSheafIso 1 Ua).hom.app _) (h1.trans h2)).trans
      (h3.trans h4)
  exact hstep.trans (CommMon.π_app_relativeProjToTwistingSheaf_app A rfl Ua c)

private lemma exists_mem_basicOpen_of_span_alg
    {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {I : Type u} [Fintype I] (g : I → R)
    (hcover : ⨆ a : 𝒜 1, Proj.basicOpen 𝒜 a.1 = ⊤)
    (hspan : ∀ a : 𝒜 1, ∃ c : I → R, a.1 = ∑ i, c i * g i)
    (z : Proj 𝒜) :
    ∃ i : I, z ∈ Proj.basicOpen 𝒜 (g i) := by
  have hz : z ∈ ⨆ a : 𝒜 1, Proj.basicOpen 𝒜 a.1 := by
    rw [hcover]; trivial
  obtain ⟨a, haz⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  obtain ⟨c, ha_eq⟩ := hspan a
  by_contra hnone
  push Not at hnone
  have hmem : a.1 ∈ z.asHomogeneousIdeal := by
    rw [ha_eq]
    refine z.asHomogeneousIdeal.toIdeal.sum_mem fun i _ ↦
      z.asHomogeneousIdeal.toIdeal.mul_mem_left _ ?_
    have hi : z ∉ Proj.basicOpen 𝒜 (g i) := hnone i
    simpa [Proj.mem_basicOpen] using hi
  exact haz hmem

private lemma exists_mem_basicOpen_of_span {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (A : CommMon (GradedObject ℕ X.Modules))
    (hgen : A.IsGeneratedInDegreeOne) (e1 : E.obj ≅ A.X 1)
    {U : X.Opens} (hU : IsAffineOpen U) {I : Type u} [Fintype I]
    (b : I → Γ(E.obj, U))
    (hspan : ∀ x : Γ(E.obj, U), ∃ r : I → Γ(X, U), x = ∑ i, r i • b i)
    (z : Proj (A.gradedSectionsGrading U)) :
    ∃ i : I, z ∈ Proj.basicOpen (A.gradedSectionsGrading U)
      (DirectSum.of (fun n ↦ Γ(A.X n, U)) 1 (e1.hom.app U (b i))) := by
  refine exists_mem_basicOpen_of_span_alg
    (𝒜 := A.gradedSectionsGrading U)
    (fun i ↦ DirectSum.of (fun n ↦ Γ(A.X n, U)) 1 (e1.hom.app U (b i)))
    (Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
      (CommMon.isGeneratedInDegreeOne_iff.mp hgen U hU))
    (fun ⟨a, ha⟩ ↦ ?_) z
  obtain ⟨d, hd⟩ := DirectSum.mem_summand.mp ha
  obtain ⟨r, hr⟩ := hspan (e1.inv.app U d)
  have hd_eq : d = ∑ i, r i • e1.hom.app U (b i) := by
    have h1 : e1.hom.app U (e1.inv.app U d) = d := congr($(e1.inv_hom_id).app U d)
    rw [← h1, hr, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact e1.hom.app_smul (r i) (b i)
  have ha_eq : a = ∑ i, (algebraMap (X.presheaf.obj (op U)) (⨁ n, Γ(A.X n, U)) (r i)) *
      DirectSum.of (fun n ↦ Γ(A.X n, U)) 1 (e1.hom.app U (b i)) := by
    rw [← hd, hd_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← DirectSum.lof_eq_of (X.presheaf.obj (op U)), LinearMap.map_smul, Algebra.smul_def,
      DirectSum.lof_eq_of (X.presheaf.obj (op U))]
  exact ⟨fun i ↦ algebraMap (X.presheaf.obj (op U)) (⨁ n, Γ(A.X n, U)) (r i), ha_eq⟩

private def ιFreeMod (V : Scheme.{u}) {I : Type u} [Fintype I] (i : I) :
    𝟙_ V.Modules ⟶ (FiniteLocallyFreeSheaf.free V I).obj :=
  (FiniteLocallyFreeSheaf.freeBicone V I).ι i

private def pullbackFreeIso {V U : Scheme.{u}} (h : V ⟶ U) (I : Type u) [Fintype I] :
    (Scheme.Modules.pullback h).obj (FiniteLocallyFreeSheaf.free U I).obj ≅
      (FiniteLocallyFreeSheaf.free V I).obj :=
  SheafOfModules.pullbackObjFreeIso h.toRingCatSheafHom I

private lemma ιFreeMod_pullbackFreeIso_inv {V U : Scheme.{u}} (h : V ⟶ U) {I : Type u}
    [Fintype I] (i : I) :
    ιFreeMod V i ≫ (pullbackFreeIso h I).inv =
      (pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map (ιFreeMod U i) :=
  Scheme.Modules.ιFree_pullbackObjFreeIso_inv h i

private lemma sum_freeBicone_π_comp_ι (V : Scheme.{u}) (I : Type u) [Fintype I] :
    (∑ i : I, (FiniteLocallyFreeSheaf.freeBicone V I).π i ≫
      (FiniteLocallyFreeSheaf.freeBicone V I).ι i) =
      𝟙 (FiniteLocallyFreeSheaf.free V I).obj := by
  classical
  apply (FiniteLocallyFreeSheaf.isBilimitFreeBicone V I).isLimit.hom_ext
  rintro ⟨j⟩
  change (∑ i : I, (FiniteLocallyFreeSheaf.freeBicone V I).π i ≫
      (FiniteLocallyFreeSheaf.freeBicone V I).ι i) ≫
      (FiniteLocallyFreeSheaf.freeBicone V I).π j =
    𝟙 _ ≫ (FiniteLocallyFreeSheaf.freeBicone V I).π j
  rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, bicone_ι_π_self, Category.comp_id]
  · intro i _ hij
    rw [Category.assoc, bicone_ι_π_ne _ hij, comp_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma hom_sum_app {V : Scheme.{u}} {M N : V.Modules} {W : V.Opens}
    {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (t : Γ(M, W)) :
    Scheme.Modules.Hom.app (∑ i ∈ s, f i) W t = ∑ i ∈ s, Scheme.Modules.Hom.app (f i) W t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg (Scheme.Modules.Hom.app (f i) W t + ·) ih

private lemma exists_chart_spanning_sections {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (y : projBundle E) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : projBundleToBase E y ∈ U)
      (I : Type u) (_ : Fintype I) (_ : Nat.card I = E.rank (projBundleToBase E y))
      (eEU : (Scheme.Modules.pullback U.ι).obj E.obj ≅
        (FiniteLocallyFreeSheaf.free U.toScheme I).obj)
      (b : I → Γ(E.obj, U)),
      (∀ i, U.ι.pullbackSectionsLE E.obj U ⊤ (by simp) (b i) =
        (ιFreeMod U.toScheme i ≫ eEU.inv).app ⊤ (1 : Γ(U.toScheme, ⊤))) ∧
      (∀ x : Γ(E.obj, U), ∃ r : I → Γ(X, U), x = ∑ i, r i • b i) := by
  let p := projBundleToBase E
  obtain ⟨U₀, hyU₀, σ₀, hσ₀, hI₀⟩ := E.exists_generatingSections (p y)
  obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hyU₁, hUU₀⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hyU₀ U₀.isOpen
  let U : X.Opens := U₁
  have hU : IsAffineOpen U := hU₁
  have hyU : p y ∈ U := hyU₁
  have hfinσ₀ : σ₀.IsFiniteType := ⟨hI₀⟩
  let σ := σ₀.restrict (homOfLE hUU₀)
  have hσ : IsIso σ.π := SheafOfModules.GeneratingSections.isIso_restrict_π σ₀ (homOfLE hUU₀)
  have hI : Finite σ.I := (SheafOfModules.GeneratingSections.isFiniteType_restrict σ₀ _).finite
  have : Fintype σ.I := Fintype.ofFinite σ.I
  have hrank : Nat.card σ.I = E.rank (p y) := (E.rank_apply_eq_natCard hyU σ).symm
  let eEU : (Scheme.Modules.pullback U.ι).obj E.obj ≅
      (FiniteLocallyFreeSheaf.free U.toScheme σ.I).obj :=
    ((restrictFunctorIsoPullback U.ι).app E.obj).symm ≪≫
      restrictIsoFreeOfOverIsoFree E.obj U (asIso σ.π).symm
  have hPullU : Function.Bijective (U.ι.pullbackSectionsLE E.obj U ⊤ (by simp)) :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι E.obj U ⊤ rfl
  let sTop (i : σ.I) : Γ((Scheme.Modules.pullback U.ι).obj E.obj, ⊤) :=
    (ιFreeMod U.toScheme i ≫ eEU.inv).app ⊤ (1 : Γ(U.toScheme, ⊤))
  choose b hb using fun i : σ.I ↦ hPullU.2 (sTop i)
  have hspan : ∀ x : Γ(E.obj, U), ∃ r : σ.I → Γ(X, U), x = ∑ i, r i • b i := by
    intro x
    let xTop := U.ι.pullbackSectionsLE E.obj U ⊤ (by simp) x
    let tFree : Γ((FiniteLocallyFreeSheaf.free U.toScheme σ.I).obj, ⊤) := eEU.hom.app ⊤ xTop
    let cTop : σ.I → Γ(U.toScheme, ⊤) := fun i ↦
      ((FiniteLocallyFreeSheaf.freeBicone U.toScheme σ.I).π i).app ⊤ tFree
    let uMap := U.ι.appLE U ⊤ U.ι_preimage_self.ge
    let r : σ.I → Γ(X, U) := fun i ↦ (inv uMap) (cTop i)
    refine ⟨r, hPullU.1 ?_⟩
    rw [map_sum]
    have hterm (i : σ.I) : U.ι.pullbackSectionsLE E.obj U ⊤ (by simp) (r i • b i) =
        cTop i • sTop i := by
      rw [map_smulₛₗ, hb i]
      have hu : uMap (r i) = cTop i := ConcreteCategory.congr_hom (IsIso.inv_hom_id uMap) _
      exact congrArg (· • sTop i) hu
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hsumFree : ∑ i : σ.I, cTop i •
        ((ιFreeMod U.toScheme i).app ⊤ (1 : Γ(U.toScheme, ⊤))) = tFree := by
      have hdecomp := congrArg (fun f ↦ Scheme.Modules.Hom.app f ⊤ tFree)
        (sum_freeBicone_π_comp_ι U.toScheme σ.I)
      have hsumApp : Scheme.Modules.Hom.app
            (∑ i : σ.I, (FiniteLocallyFreeSheaf.freeBicone U.toScheme σ.I).π i ≫
              (FiniteLocallyFreeSheaf.freeBicone U.toScheme σ.I).ι i) ⊤ tFree =
          ∑ i : σ.I, ((FiniteLocallyFreeSheaf.freeBicone U.toScheme σ.I).ι i).app ⊤ (cTop i) :=
        hom_sum_app Finset.univ _ tFree
      rw [hsumApp] at hdecomp
      have hidApp : Scheme.Modules.Hom.app
          (𝟙 (FiniteLocallyFreeSheaf.free U.toScheme σ.I).obj) ⊤ tFree = tFree := rfl
      rw [hidApp] at hdecomp
      rw [← hdecomp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : cTop i = cTop i • (1 : Γ(U.toScheme, ⊤)) :=
        ((smul_eq_mul _ _).trans (mul_one _)).symm
      conv_rhs => rw [h1]
      exact ((ιFreeMod U.toScheme i).app_smul (cTop i) (1 : Γ(U.toScheme, ⊤))).symm
    have hsumE : ∑ i : σ.I, cTop i • sTop i = eEU.inv.app ⊤ tFree := by
      rw [← hsumFree, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (eEU.inv.app_smul (cTop i) _).symm
    rw [hsumE]
    exact (congr($(eEU.hom_inv_id).app ⊤ xTop)).symm
  exact ⟨U, hU, hyU, σ.I, inferInstance, hrank, eEU, b, hb, hspan⟩

private def pullbackPullbackFreeIso
    {X Y V : Scheme.{u}} (U : X.Opens) (p : Y ⟶ X) (j : V ⟶ Y) (h : V ⟶ U.toScheme)
    (hcomm : j ≫ p = h ≫ U.ι) (E : X.Modules) {I : Type u} [Fintype I]
    (eEU : (Scheme.Modules.pullback U.ι).obj E ≅ (FiniteLocallyFreeSheaf.free U.toScheme I).obj) :
    (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj E) ≅
      (FiniteLocallyFreeSheaf.free V I).obj :=
  (pullbackComp j p).app E ≪≫
    (pullbackCongr hcomm).app E ≪≫
    ((pullbackComp h U.ι).app E).symm ≪≫
    (Scheme.Modules.pullback h).mapIso eEU ≪≫
    pullbackFreeIso h I

private lemma pullback_comp_ιFreeMod_app_one
    {X Y V : Scheme.{u}} (U : X.Opens) (p : Y ⟶ X) (j : V ⟶ Y) (h : V ⟶ U.toScheme)
    (hcomm : j ≫ p = h ≫ U.ι) (E : X.Modules) {I : Type u} [Fintype I] (i₀ : I)
    (eEU : (Scheme.Modules.pullback U.ι).obj E ≅ (FiniteLocallyFreeSheaf.free U.toScheme I).obj)
    (b₀ : Γ(E, U))
    (hb₀ : U.ι.pullbackSectionsLE E U ⊤ (by simp) b₀ =
      (ιFreeMod U.toScheme i₀ ≫ eEU.inv).app ⊤ (1 : Γ(U.toScheme, ⊤)))
    (hjpU : (⊤ : V.Opens) ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U)) :
    (ιFreeMod V i₀ ≫ (pullbackPullbackFreeIso U p j h hcomm E eEU).inv).app ⊤ (1 : Γ(V, ⊤)) =
      j.pullbackSectionsLE ((Scheme.Modules.pullback p).obj E) (p ⁻¹ᵁ U) ⊤ hjpU
        (p.pullbackSectionsLE E U (p ⁻¹ᵁ U) le_rfl b₀) := by
  have hstep1 : (ιFreeMod V i₀ ≫ (pullbackFreeIso h I).inv ≫
        (Scheme.Modules.pullback h).map eEU.inv).app ⊤ (1 : Γ(V, ⊤)) =
      h.pullbackSectionsLE ((Scheme.Modules.pullback U.ι).obj E) ⊤ ⊤ (by simp)
        (U.ι.pullbackSectionsLE E U ⊤ (by simp) b₀) := by
    have hι : ιFreeMod V i₀ ≫ (pullbackFreeIso h I).inv ≫
          (Scheme.Modules.pullback h).map eEU.inv =
        (pullbackObjUnitIso h).inv ≫
          (Scheme.Modules.pullback h).map (ιFreeMod U.toScheme i₀ ≫ eEU.inv) := by
      rw [← Category.assoc, ιFreeMod_pullbackFreeIso_inv h i₀, Category.assoc,
        ← (Scheme.Modules.pullback h).map_comp]
    have hunit : (pullbackObjUnitIso h).inv.app ⊤ (1 : Γ(V, ⊤)) =
        h.pullbackSectionsLE (𝟙_ U.toScheme.Modules) ⊤ ⊤ (by simp) (1 : Γ(U.toScheme, ⊤)) := by
      rw [Scheme.Hom.pullbackObjUnitIso_inv_app_one h]
      exact (Scheme.Hom.pullbackSectionsLE_self h (𝟙_ U.toScheme.Modules) ⊤
        (1 : Γ(U.toScheme, ⊤))).symm
    rw [hι]
    change ((Scheme.Modules.pullback h).map (ιFreeMod U.toScheme i₀ ≫ eEU.inv)).app ⊤
        ((pullbackObjUnitIso h).inv.app ⊤ (1 : Γ(V, ⊤))) = _
    rw [hunit,
      Scheme.Hom.pullbackSectionsLE_naturality h (𝟙_ U.toScheme.Modules) ⊤ ⊤ (by simp)
        (ιFreeMod U.toScheme i₀ ≫ eEU.inv) (1 : Γ(U.toScheme, ⊤)),
      ← hb₀]
  have heInv : ιFreeMod V i₀ ≫ (pullbackPullbackFreeIso U p j h hcomm E eEU).inv =
      (ιFreeMod V i₀ ≫ (pullbackFreeIso h I).inv ≫
        (Scheme.Modules.pullback h).map eEU.inv) ≫
      (pullbackComp h U.ι).hom.app E ≫
      (pullbackCongr hcomm.symm).hom.app E ≫
      (pullbackComp j p).inv.app E := by
    simp only [pullbackPullbackFreeIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
      Iso.app_inv, Iso.app_hom, Category.assoc]
    rfl
  rw [heInv]
  change ((pullbackComp j p).inv.app E).app ⊤
      (((pullbackCongr hcomm.symm).hom.app E).app ⊤
        (((pullbackComp h U.ι).hom.app E).app ⊤
          ((ιFreeMod V i₀ ≫ (pullbackFreeIso h I).inv ≫
            (Scheme.Modules.pullback h).map eEU.inv).app ⊤ (1 : Γ(V, ⊤))))) = _
  rw [hstep1,
    Scheme.Hom.pullbackSectionsLE_comp_hom U.ι E U h ⊤ (by simp) (W := ⊤) (by simp) b₀,
    Scheme.Hom.pullbackSectionsLE_congr (h ≫ U.ι) E U ⊤ _ hcomm.symm b₀,
    Scheme.Hom.pullbackSectionsLE_comp p E U j (p ⁻¹ᵁ U) le_rfl (W := ⊤) hjpU b₀]

private lemma projBundleTautQuotCore_app_pullbackSectionsLE
    {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) (U : X.Opens) (b₀ : Γ(E.obj, U)) :
    (projBundleTautQuotCore E).app (projBundleToBase E ⁻¹ᵁ U)
        ((projBundleToBase E).pullbackSectionsLE E.obj U (projBundleToBase E ⁻¹ᵁ U) le_rfl b₀) =
      ((projBundleAlg E).relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U
        ((projBundleDegOneIso E).hom.app U b₀) := by
  let p := projBundleToBase E
  let L := projBundleO E 1
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_apply]
  have hadj := ((pullbackPushforwardAdjunction p).homEquiv E.obj L.obj).apply_symm_apply
    (projBundleTautQuotAdj E)
  have hval := congrArg (fun f : E.obj ⟶ (pushforward p).obj L.obj ↦ f.app U b₀) hadj
  rw [Adjunction.homEquiv_unit] at hval
  exact hval

private def pullbackChartTwistingIso
    {Y W Z : Scheme.{u}} (fW : W ⟶ Y) (iV : Z ⟶ W) (L : Y.Modules) (twW : W.Modules)
    (eW : (Scheme.Modules.pullback fW).obj L ≅ twW) :
    (Scheme.Modules.pullback (iV ≫ fW)).obj L ≅ (Scheme.Modules.pullback iV).obj twW :=
  ((pullbackComp iV fW).app L).symm ≪≫ (Scheme.Modules.pullback iV).mapIso eW

private lemma pullback_taut_app_top_eq
    {X Y W Z : Scheme.{u}} (p : Y ⟶ X) (fW : W ⟶ Y) (iV : Z ⟶ W)
    (U : X.Opens) (V : W.Opens) (E : X.Modules) (L : Y.Modules) (twW : W.Modules)
    (τ : (Scheme.Modules.pullback p).obj E ⟶ L)
    (eW : (Scheme.Modules.pullback fW).obj L ≅ twW)
    (u : 𝟙_ Z.Modules ⟶ (Scheme.Modules.pullback (iV ≫ fW)).obj ((Scheme.Modules.pullback p).obj E))
    (b₀ : Γ(E, U)) (sL : Γ(L, p ⁻¹ᵁ U)) (sW : Γ(twW, fW ⁻¹ᵁ (p ⁻¹ᵁ U))) (sV : Γ(twW, V))
    (hjpU : (⊤ : Z.Opens) ≤ (iV ≫ fW) ⁻¹ᵁ (p ⁻¹ᵁ U))
    (hfWpU : V ≤ fW ⁻¹ᵁ (p ⁻¹ᵁ U)) (hiVV : (⊤ : Z.Opens) ≤ iV ⁻¹ᵁ V)
    (hstep2 : u.app ⊤ (1 : Γ(Z, ⊤)) =
      (iV ≫ fW).pullbackSectionsLE ((Scheme.Modules.pullback p).obj E)
        (p ⁻¹ᵁ U) ⊤ hjpU (p.pullbackSectionsLE E U (p ⁻¹ᵁ U) le_rfl b₀))
    (hτ : τ.app (p ⁻¹ᵁ U) (p.pullbackSectionsLE E U (p ⁻¹ᵁ U) le_rfl b₀) = sL)
    (hψ : eW.hom.app (fW ⁻¹ᵁ (p ⁻¹ᵁ U))
      (fW.pullbackSectionsLE L (p ⁻¹ᵁ U) (fW ⁻¹ᵁ (p ⁻¹ᵁ U)) le_rfl sL) = sW)
    (hres : twW.presheaf.map (homOfLE hfWpU).op sW = sV) :
    (u ≫ (Scheme.Modules.pullback (iV ≫ fW)).map τ ≫
        (pullbackChartTwistingIso fW iV L twW eW).hom).app ⊤ (1 : Γ(Z, ⊤)) =
      iV.pullbackSectionsLE twW V ⊤ hiVV sV := by
  have hiVfW : (⊤ : Z.Opens) ≤ iV ⁻¹ᵁ (fW ⁻¹ᵁ (p ⁻¹ᵁ U)) :=
    hiVV.trans (Set.preimage_mono hfWpU)
  change ((Scheme.Modules.pullback iV).map eW.hom).app ⊤
      (((pullbackComp iV fW).inv.app L).app ⊤
        (((Scheme.Modules.pullback (iV ≫ fW)).map τ).app ⊤ (u.app ⊤ (1 : Γ(Z, ⊤))))) = _
  rw [hstep2,
    Scheme.Hom.pullbackSectionsLE_naturality (iV ≫ fW) ((Scheme.Modules.pullback p).obj E)
      (p ⁻¹ᵁ U) ⊤ hjpU τ,
    hτ,
    Scheme.Hom.pullbackSectionsLE_comp fW L (p ⁻¹ᵁ U) iV (fW ⁻¹ᵁ (p ⁻¹ᵁ U)) le_rfl
      (W := ⊤) hiVfW sL,
    Scheme.Hom.pullbackSectionsLE_naturality iV ((Scheme.Modules.pullback fW).obj L)
      (fW ⁻¹ᵁ (p ⁻¹ᵁ U)) ⊤ hiVfW eW.hom,
    hψ,
    ← Scheme.Hom.pullbackSectionsLE_map iV twW (fW ⁻¹ᵁ (p ⁻¹ᵁ U)) ⊤ hiVfW
      (homOfLE hfWpU) hiVV sW,
    hres]

private lemma exists_split_from_isIso_comp
    {X Y V : Scheme.{u}} {p : Y ⟶ X} {j : V ⟶ Y} {E : X.Modules} {L : Y.Modules} {M : V.Modules}
    {I : Type u} [Fintype I] (i₀ : I)
    (τ : (Scheme.Modules.pullback p).obj E ⟶ L)
    (ePullE : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj E) ≅
      (FiniteLocallyFreeSheaf.free V I).obj)
    (eL : (Scheme.Modules.pullback j).obj L ≅ M)
    (hIso : IsIso (ιFreeMod V i₀ ≫ ePullE.inv ≫ (Scheme.Modules.pullback j).map τ ≫ eL.hom)) :
    ∃ (ePullE' : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback p).obj E) ≅
          (FiniteLocallyFreeSheaf.free V I).obj)
      (ePullL : (Scheme.Modules.pullback j).obj L ≅ 𝟙_ V.Modules),
      ιFreeMod V i₀ ≫ ePullE'.inv ≫ (Scheme.Modules.pullback j).map τ ≫ ePullL.hom =
        𝟙 (𝟙_ V.Modules) := by
  let α := ιFreeMod V i₀ ≫ ePullE.inv ≫ (Scheme.Modules.pullback j).map τ ≫ eL.hom
  refine ⟨ePullE, eL ≪≫ (asIso α).symm, ?_⟩
  change ιFreeMod V i₀ ≫ ePullE.inv ≫ (Scheme.Modules.pullback j).map τ ≫ eL.hom ≫ (asIso α).inv = _
  simp only [← Category.assoc]
  exact (asIso α).hom_inv_id

private lemma isOpenImmersion_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    [IsOpenImmersion f] [IsOpenImmersion g] : IsOpenImmersion (f ≫ g) :=
  inferInstance

private lemma exists_local_split_data_of_alg {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (hgen : A.IsGeneratedInDegreeOne) (e1 : E.obj ≅ A.X 1)
    (τ : (Scheme.Modules.pullback A.relativeProjToBase).obj E.obj ⟶
      A.relativeProjTwistingSheaf 1)
    (hτ : ∀ (U : X.Opens) (b₀ : Γ(E.obj, U)),
      τ.app (A.relativeProjToBase ⁻¹ᵁ U)
        (A.relativeProjToBase.pullbackSectionsLE E.obj U
          (A.relativeProjToBase ⁻¹ᵁ U) le_rfl b₀) =
      (A.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U (e1.hom.app U b₀))
    (y : A.relativeProj)
    (U : X.Opens) (hU : IsAffineOpen U) (hyU : A.relativeProjToBase y ∈ U)
    (I : Type u) [Fintype I] (hrank : Nat.card I = E.rank (A.relativeProjToBase y))
    (eEU : (Scheme.Modules.pullback U.ι).obj E.obj ≅
      (FiniteLocallyFreeSheaf.free U.toScheme I).obj)
    (b : I → Γ(E.obj, U))
    (hb : ∀ i, U.ι.pullbackSectionsLE E.obj U ⊤ (by simp) (b i) =
      (ιFreeMod U.toScheme i ≫ eEU.inv).app ⊤ (1 : Γ(U.toScheme, ⊤)))
    (hspan : ∀ x : Γ(E.obj, U), ∃ r : I → Γ(X, U), x = ∑ i, r i • b i) :
    ∃ (V : Scheme.{u}) (j : V ⟶ A.relativeProj) (_ : IsOpenImmersion j)
      (z : V) (_ : j z = y) (I' : Type u) (_ : Fintype I')
      (_ : Nat.card I' = E.rank (A.relativeProjToBase y)) (i₀ : I'),
      ∃ (ePullE : (Scheme.Modules.pullback j).obj
            ((Scheme.Modules.pullback A.relativeProjToBase).obj E.obj) ≅
            (FiniteLocallyFreeSheaf.free V I').obj)
        (ePullL : (Scheme.Modules.pullback j).obj (A.relativeProjTwistingSheaf 1) ≅ 𝟙_ V.Modules),
        ιFreeMod V i₀ ≫ ePullE.inv ≫
          (Scheme.Modules.pullback j).map τ ≫ ePullL.hom =
            𝟙 (𝟙_ V.Modules) := by
  let Ua : X.AffineZariskiSite := ⟨U, hU⟩
  have hyRange : y ∈ (A.relativeProjCover.f Ua).opensRange :=
    (congrArg (y ∈ ·) (A.relativeProjToBase_preimage Ua)).mp hyU
  obtain ⟨z₀, hz₀⟩ := hyRange
  obtain ⟨i₀, hz₀V⟩ := exists_mem_basicOpen_of_span E A hgen e1 hU b hspan z₀
  let c : Γ(A.X 1, Ua.toOpens) := e1.hom.app U (b i₀)
  let a : ⨁ n, Γ(A.X n, Ua.toOpens) := DirectSum.of (fun n ↦ Γ(A.X n, Ua.toOpens)) 1 c
  have ha : a ∈ A.gradedSectionsGrading Ua.toOpens 1 := A.of_mem_gradedSectionsGrading 1 c
  let V : (A.relativeProjCover.X Ua).Opens :=
    Proj.basicOpen (A.gradedSectionsGrading Ua.toOpens) a
  let j : V.toScheme ⟶ A.relativeProj := V.ι ≫ A.relativeProjCover.f Ua
  have hj : IsOpenImmersion j :=
    @isOpenImmersion_comp _ _ _ V.ι (A.relativeProjCover.f Ua) inferInstance
      (A.isOpenImmersion_relativeProjCover_f Ua)
  let z : V.toScheme := ⟨z₀, hz₀V⟩
  have hjz : j z = y := hz₀
  let gW : A.relativeProjCover.X Ua ⟶ U.toScheme :=
    Proj.toSpecCoeff (A.gradedSectionsGrading Ua.toOpens) ≫ hU.isoSpec.inv
  let h : V.toScheme ⟶ U.toScheme := V.ι ≫ gW
  have hfWp : A.relativeProjCover.f Ua ≫ A.relativeProjToBase = gW ≫ U.ι :=
    (A.relativeProjCover_f_relativeProjToBase Ua).trans
      ((congrArg (Proj.toSpecCoeff (A.gradedSectionsGrading Ua.toOpens) ≫ ·)
          hU.isoSpec_inv_ι.symm).trans
        (Category.assoc _ _ _).symm)
  have hcomm : j ≫ A.relativeProjToBase = h ≫ U.ι :=
    (Category.assoc _ _ _).trans ((congrArg (V.ι ≫ ·) hfWp).trans (Category.assoc _ _ _).symm)
  let ePullE := pullbackPullbackFreeIso U A.relativeProjToBase j h hcomm E.obj eEU
  let twW : (A.relativeProjCover.X Ua).Modules :=
    Proj.twistingSheaf (A.gradedSectionsGrading Ua.toOpens) 1
  let eW : (Scheme.Modules.pullback (A.relativeProjCover.f Ua)).obj
        (A.relativeProjTwistingSheaf 1) ≅ twW :=
    ((restrictFunctorIsoPullback (A.relativeProjCover.f Ua)).app
        (A.relativeProjTwistingSheaf 1)).symm ≪≫
      A.restrictRelativeProjTwistingSheafIso 1 Ua
  have hjU : (⊤ : V.toScheme.Opens) ≤ (j ≫ A.relativeProjToBase) ⁻¹ᵁ U := fun x _ ↦
    (congrArg (fun f : V.toScheme ⟶ X ↦ f x ∈ U) hcomm).mpr (h x).2
  have hjpU : (⊤ : V.toScheme.Opens) ≤ j ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U) := hjU
  have hfWpU : V ≤ (A.relativeProjCover.f Ua) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens) :=
    fun x _ ↦ (congrArg ((A.relativeProjCover.f Ua) x ∈ ·)
      (A.relativeProjToBase_preimage Ua)).mpr ⟨x, rfl⟩
  have hstep2 := pullback_comp_ιFreeMod_app_one U A.relativeProjToBase j h hcomm E.obj i₀ eEU
    (b i₀) (hb i₀) hjpU
  have hψ := relativeProj_restrict_app_pullbackSectionsLE A Ua c
  let eL := pullbackChartTwistingIso (A.relativeProjCover.f Ua) V.ι
    (A.relativeProjTwistingSheaf 1) twW eW
  let sV : Γ(twW, V) :=
    Proj.twistingSheaf.chartGenerator 1 a ha
      (Proj.basicOpen (A.gradedSectionsGrading Ua.toOpens) a) le_rfl
  have hres : twW.presheaf.map (homOfLE hfWpU).op
      (Proj.toTwistingSheaf (A.gradedSectionsGrading Ua.toOpens) (rfl : ((1 : ℕ) : ℤ) = 1)
        ((A.relativeProjCover.f Ua) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens)) ⟨a, ha⟩) = sV :=
    res_toTwistingSheaf_eq_chartGenerator a ha hfWpU
  have hα_one := pullback_taut_app_top_eq A.relativeProjToBase (A.relativeProjCover.f Ua) V.ι
    Ua.toOpens V E.obj (A.relativeProjTwistingSheaf 1) twW τ eW
    (ιFreeMod V.toScheme i₀ ≫ ePullE.inv) (b i₀)
    ((A.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app Ua.toOpens c)
    (Proj.toTwistingSheaf (A.gradedSectionsGrading Ua.toOpens) (rfl : ((1 : ℕ) : ℤ) = 1)
      ((A.relativeProjCover.f Ua) ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ Ua.toOpens)) ⟨a, ha⟩)
    sV hjpU hfWpU V.ι_preimage_self.ge hstep2 (hτ U (b i₀)) hψ hres
  have hIsoα : IsIso (ιFreeMod V.toScheme i₀ ≫ ePullE.inv ≫
      (Scheme.Modules.pullback j).map τ ≫ eL.hom) := by
    rw [← Category.assoc (ιFreeMod V.toScheme i₀)]
    exact isIso_of_app_top_one_eq_pullbackSectionsLE V twW sV
      (bijective_smul_chartGenerator a ha) _ hα_one
  obtain ⟨ePullE', ePullL, hsplit⟩ := exists_split_from_isIso_comp i₀ τ ePullE eL hIsoα
  exact ⟨V.toScheme, j, hj, z, hjz, I, inferInstance, hrank, i₀, ePullE', ePullL, hsplit⟩

private lemma exists_local_split_data {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (y : projBundle E) :
    ∃ (V : Scheme.{u}) (j : V ⟶ projBundle E) (_ : IsOpenImmersion j)
      (z : V) (_ : j z = y) (I : Type u) (_ : Fintype I)
      (_ : Nat.card I = E.rank (projBundleToBase E y)) (i₀ : I),
      ∃ (ePullE : (Scheme.Modules.pullback j).obj
            ((Scheme.Modules.pullback (projBundleToBase E)).obj E.obj) ≅
            (FiniteLocallyFreeSheaf.free V I).obj)
        (ePullL : (Scheme.Modules.pullback j).obj (projBundleO E 1).obj ≅ 𝟙_ V.Modules),
        ιFreeMod V i₀ ≫ ePullE.inv ≫
          (Scheme.Modules.pullback j).map (projBundleTautQuotCore E) ≫ ePullL.hom =
            𝟙 (𝟙_ V.Modules) := by
  obtain ⟨U, hU, hyU, I, hI, hrank, eEU, b, hb, hspan⟩ := exists_chart_spanning_sections E y
  exact exists_local_split_data_of_alg E (projBundleAlg E) (isGeneratedInDegreeOne_projBundleAlg E)
    (projBundleDegOneIso E) (projBundleTautQuotCore E)
    (projBundleTautQuotCore_app_pullbackSectionsLE E) y U hU hyU I hrank eEU b hb hspan

end LocalTrivialization

section GlobalProperties

variable {X : Scheme.{u}}

private lemma epi_map_of_natIso {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (f : A ⟶ B) [Epi (F.map f)] :
    Epi (G.map f) := by
  have h : G.map f = e.inv.app A ≫ F.map f ≫ e.hom.app B := by
    rw [← Category.assoc, ← e.inv.naturality, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [h]
  infer_instance

private def freeIsoBiproduct (V : Scheme.{u}) (I : Type u) [Fintype I]
    [HasBiproductsOfShape I V.Modules] :
    (FiniteLocallyFreeSheaf.free V I).obj ≅ ⨁ (fun _ : I ↦ 𝟙_ V.Modules) :=
  IsColimit.coconePointUniqueUpToIso
    (FiniteLocallyFreeSheaf.isBilimitFreeBicone V I).isColimit
    (biproduct.isColimit (fun _ : I ↦ 𝟙_ V.Modules))

private lemma biproduct_ι_freeIsoBiproduct_inv (V : Scheme.{u}) (I : Type u) [Fintype I]
    [HasBiproductsOfShape I V.Modules] (i : I) :
    biproduct.ι (fun _ : I ↦ 𝟙_ V.Modules) i ≫ (freeIsoBiproduct V I).inv =
      ιFreeMod V i :=
  IsColimit.comp_coconePointUniqueUpToIso_inv
    (FiniteLocallyFreeSheaf.isBilimitFreeBicone V I).isColimit
    (biproduct.isColimit (fun _ : I ↦ 𝟙_ V.Modules)) ⟨i⟩

/-- The tautological quotient `p^* E ⟶ 𝒪_{ℙ(E)}(1)` is an epimorphism. -/
instance epi_projBundleTautQuot (E : FiniteLocallyFreeSheaf X) :
    Epi (projBundleTautQuot E) := by
  let Y := projBundle E
  let τ := projBundleTautQuot E
  choose V j hj z hjz I hI hrank i₀ ePullE ePullL hsplit using exists_local_split_data E
  let U : Y → Y.Opens := fun y ↦ (j y).opensRange
  have hU : iSup U = ⊤ := top_unique fun y _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨y, Set.mem_range.mpr ⟨z y, hjz y⟩⟩
  rw [epi_iff_of_iSup_eq_top U hU τ]
  intro y
  have : IsOpenImmersion (j y) := hj y
  let eObj := (Scheme.Modules.pullback (j y)).mapIso
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (projBundleToBase E) E))
  have hsec : ((ePullL y).hom ≫ ιFreeMod (V y) (i₀ y) ≫ (ePullE y).inv ≫ eObj.inv) ≫
      (Scheme.Modules.pullback (j y)).map τ = 𝟙 _ := by
    have hτ : (Scheme.Modules.pullback (j y)).map τ =
        eObj.hom ≫ (Scheme.Modules.pullback (j y)).map (projBundleTautQuotCore E) :=
      Functor.map_comp _ _ _
    rw [hτ]
    calc ((ePullL y).hom ≫ ιFreeMod (V y) (i₀ y) ≫ (ePullE y).inv ≫ eObj.inv) ≫
          (eObj.hom ≫ (Scheme.Modules.pullback (j y)).map (projBundleTautQuotCore E))
        = (ePullL y).hom ≫ ιFreeMod (V y) (i₀ y) ≫ (ePullE y).inv ≫ (eObj.inv ≫ eObj.hom) ≫
            (Scheme.Modules.pullback (j y)).map (projBundleTautQuotCore E) := by
          simp only [Category.assoc]
      _ = (ePullL y).hom ≫ ιFreeMod (V y) (i₀ y) ≫ (ePullE y).inv ≫
            (Scheme.Modules.pullback (j y)).map (projBundleTautQuotCore E) := by
          rw [Iso.inv_hom_id, Category.id_comp]
      _ = (ePullL y).hom ≫ (ιFreeMod (V y) (i₀ y) ≫ (ePullE y).inv ≫
            (Scheme.Modules.pullback (j y)).map (projBundleTautQuotCore E) ≫ (ePullL y).hom) ≫
            (ePullL y).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = 𝟙 _ := by rw [hsplit y, Category.id_comp, Iso.hom_inv_id]
  have : IsSplitEpi ((Scheme.Modules.pullback (j y)).map τ) := IsSplitEpi.mk' ⟨_, hsec⟩
  have hEpiPull : Epi ((Scheme.Modules.pullback (j y)).map τ) := inferInstance
  have hEpiRes : Epi ((restrictFunctor (j y)).map τ) :=
    epi_map_of_natIso (restrictFunctorIsoPullback (j y)).symm τ
  let eRange : restrictFunctor (j y) ≅
      restrictFunctor (U y).ι ⋙ restrictFunctor (j y).isoOpensRange.hom :=
    restrictFunctorCongr (j y).isoOpensRange_hom_ι.symm ≪≫
      restrictFunctorComp (j y).isoOpensRange.hom (U y).ι
  have hEpiComp : Epi ((restrictFunctor (j y).isoOpensRange.hom).map
      ((restrictFunctor (U y).ι).map τ)) :=
    epi_map_of_natIso eRange τ
  let eInv : restrictFunctor (U y).ι ⋙ restrictFunctor (j y).isoOpensRange.hom ⋙
      restrictFunctor (j y).isoOpensRange.inv ≅ restrictFunctor (U y).ι :=
    Functor.isoWhiskerLeft (restrictFunctor (U y).ι)
      (restrictFunctorInvCompHomIso (j y).isoOpensRange.symm) ≪≫ Functor.rightUnitor _
  have : Epi ((restrictFunctor (U y).ι ⋙ restrictFunctor (j y).isoOpensRange.hom ⋙
      restrictFunctor (j y).isoOpensRange.inv).map τ) :=
    (restrictFunctor (j y).isoOpensRange.inv).map_epi _
  exact epi_map_of_natIso eInv τ

/-- The kernel of `projBundleTautQuot E` is finite locally free of rank `E.rank (p y) - 1`. -/
private lemma exists_local_kernel_trivialization (E : FiniteLocallyFreeSheaf X) (y : projBundle E) :
    ∃ (V : Scheme.{u}) (j : V ⟶ projBundle E) (_ : IsOpenImmersion j)
      (z : V) (_ : j z = y) (J : Type u) (_ : Finite J)
      (_ : Nat.card J = E.rank (projBundleToBase E y) - 1),
      Nonempty ((Scheme.Modules.pullback j).obj (kernel (projBundleTautQuot E)) ≅
        (FiniteLocallyFreeSheaf.free V J).obj) := by
  obtain ⟨V, j, hj, z, hjz, I, hI, hrank, i₀, ePullE, ePullL, hsplit⟩ :=
    exists_local_split_data E y
  classical
  have : HasFiniteBiproducts V.Modules := Abelian.hasFiniteBiproducts
  have : HasBiproductsOfShape I V.Modules :=
    hasBiproductsOfShape_of_equiv V.Modules (Fintype.equivFin I)
  have : HasBiproductsOfShape {k : I // k ≠ i₀} V.Modules :=
    hasBiproductsOfShape_of_equiv V.Modules (Fintype.equivFin {k : I // k ≠ i₀})
  have : Flat j := inferInstance
  have : PreservesLimit (parallelPair (projBundleTautQuot E) 0) (Scheme.Modules.pullback j) :=
    j.preservesKernel_pullback_of_flat (projBundleTautQuot E)
  let eKerPull : (Scheme.Modules.pullback j).obj (kernel (projBundleTautQuot E)) ≅
      kernel ((Scheme.Modules.pullback j).map (projBundleTautQuot E)) :=
    PreservesKernel.iso (Scheme.Modules.pullback j) (projBundleTautQuot E)
  let eBip : (FiniteLocallyFreeSheaf.free V I).obj ≅ ⨁ (fun _ : I ↦ 𝟙_ V.Modules) :=
    freeIsoBiproduct V I
  let eObj : (Scheme.Modules.pullback j).obj
        (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj E).obj) ≅
        (Scheme.Modules.pullback j).obj
          ((Scheme.Modules.pullback (projBundleToBase E)).obj E.obj) :=
    (Scheme.Modules.pullback j).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (projBundleToBase E) E))
  let eDom : (Scheme.Modules.pullback j).obj
        (((FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj E).obj) ≅
        ⨁ (fun _ : I ↦ 𝟙_ V.Modules) :=
    eObj ≪≫ ePullE ≪≫ eBip
  let π : (⨁ fun _ : I ↦ 𝟙_ V.Modules) ⟶ 𝟙_ V.Modules :=
    eDom.inv ≫ (Scheme.Modules.pullback j).map (projBundleTautQuot E) ≫ ePullL.hom
  have hπ : biproduct.ι (fun _ : I ↦ 𝟙_ V.Modules) i₀ ≫ π = 𝟙 (𝟙_ V.Modules) := by
    have hι : biproduct.ι (fun _ : I ↦ 𝟙_ V.Modules) i₀ ≫ eBip.inv = ιFreeMod V i₀ :=
      biproduct_ι_freeIsoBiproduct_inv V I i₀
    have hτ : (Scheme.Modules.pullback j).map (projBundleTautQuot E) =
        eObj.hom ≫ (Scheme.Modules.pullback j).map (projBundleTautQuotCore E) :=
      Functor.map_comp _ _ _
    calc biproduct.ι (fun _ : I ↦ 𝟙_ V.Modules) i₀ ≫ π
        = (biproduct.ι (fun _ : I ↦ 𝟙_ V.Modules) i₀ ≫ eBip.inv) ≫ ePullE.inv ≫
            (eObj.inv ≫ eObj.hom) ≫
            (Scheme.Modules.pullback j).map (projBundleTautQuotCore E) ≫ ePullL.hom := by
          simp only [π, eDom, hτ, Iso.trans_inv, Category.assoc]
      _ = ιFreeMod V i₀ ≫ ePullE.inv ≫
            (Scheme.Modules.pullback j).map (projBundleTautQuotCore E) ≫ ePullL.hom := by
          rw [hι, Iso.inv_hom_id, Category.id_comp]
      _ = 𝟙 (𝟙_ V.Modules) := hsplit
  have hsq : eDom.hom ≫ π =
      (Scheme.Modules.pullback j).map (projBundleTautQuot E) ≫ ePullL.hom := by
    simp [π]
  let eKerIso : kernel ((Scheme.Modules.pullback j).map (projBundleTautQuot E)) ≅ kernel π :=
    kernel.mapIso ((Scheme.Modules.pullback j).map (projBundleTautQuot E)) π eDom ePullL hsq.symm
  let eFinal : (Scheme.Modules.pullback j).obj (kernel (projBundleTautQuot E)) ≅
      (FiniteLocallyFreeSheaf.free V {k : I // k ≠ i₀}).obj :=
    eKerPull ≪≫ eKerIso ≪≫ splitBiproductKernelIso (𝟙_ V.Modules) i₀ π hπ ≪≫
      (freeIsoBiproduct V {k : I // k ≠ i₀}).symm
  have hcard : Nat.card {k : I // k ≠ i₀} = E.rank (projBundleToBase E y) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hrank]
  exact ⟨V, j, hj, z, hjz, {k : I // k ≠ i₀}, inferInstance, hcard, ⟨eFinal⟩⟩

/-- The kernel of `projBundleTautQuot E` is finite locally free. -/
theorem isFiniteLocallyFree_kernel_projBundleTautQuot (E : FiniteLocallyFreeSheaf X) :
    isFiniteLocallyFree (projBundle E) (kernel (projBundleTautQuot E)) := by
  rw [isFiniteLocallyFree_iff_exists_openCover]
  choose V j hj z hjz J hJ hcard e using exists_local_kernel_trivialization E
  refine ⟨Scheme.Cover.mkOfCovers (projBundle E) V j (fun y ↦ ⟨y, z y, hjz y⟩) hj,
    fun y ↦ ⟨J y, hJ y, e y⟩⟩

/-- **The tautological kernel vector bundle** `K = ker(p^* E ↠ 𝒪_{ℙ(E)}(1))` on `ℙ(E)`. -/
def projBundleKernel (E : FiniteLocallyFreeSheaf X) : FiniteLocallyFreeSheaf (projBundle E) :=
  ⟨kernel (projBundleTautQuot E), isFiniteLocallyFree_kernel_projBundleTautQuot E⟩

/-- The underlying `𝒪_{ℙ(E)}`-module of `projBundleKernel E` is `kernel (projBundleTautQuot E)`. -/
@[simp]
lemma projBundleKernel_obj (E : FiniteLocallyFreeSheaf X) :
    (projBundleKernel E).obj = kernel (projBundleTautQuot E) :=
  rfl

/-- **The tautological short complex** `0 → K → p^* E → 𝒪_{ℙ(E)}(1) → 0` on `ℙ(E)`. -/
def projBundleTautShortComplex (E : FiniteLocallyFreeSheaf X) :
    ShortComplex (projBundle E).Modules :=
  ShortComplex.mk (kernel.ι (projBundleTautQuot E)) (projBundleTautQuot E)
    (kernel.condition (projBundleTautQuot E))

/-- The tautological short complex `0 → K → p^* E → 𝒪_{ℙ(E)}(1) → 0` is short exact. -/
theorem shortExact_projBundleTautShortComplex (E : FiniteLocallyFreeSheaf X) :
    (projBundleTautShortComplex E).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (projBundleTautQuot E)))
    (show Mono (kernel.ι (projBundleTautQuot E)) from inferInstance)
    (epi_projBundleTautQuot E)

/-- **Rank of the tautological kernel bundle**: at every point `y ∈ ℙ(E)`,
`rank(projBundleKernel E, y) = rank(E, p y) - 1`. -/
theorem rank_projBundleKernel_apply (E : FiniteLocallyFreeSheaf X) (y : projBundle E) :
    (projBundleKernel E).rank y = E.rank (projBundleToBase E y) - 1 := by
  obtain ⟨V, j, _, z, hjz, J, hJ, hcard, ⟨e⟩⟩ := exists_local_kernel_trivialization E y
  have h1 : (projBundleKernel E).rank y =
      ((FiniteLocallyFreeSheaf.pullback j).obj (projBundleKernel E)).rank z := by
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hjz]
  have eObj : ((FiniteLocallyFreeSheaf.pullback j).obj (projBundleKernel E)).obj ≅
      (FiniteLocallyFreeSheaf.free V J).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j (projBundleKernel E)) ≪≫ e
  have h2 := congrArg (fun f ↦ f z) (FiniteLocallyFreeSheaf.rank_eq_of_iso eObj)
  rw [h1, h2, FiniteLocallyFreeSheaf.rank_free_apply, hcard]

/-- Around every point `y ∈ ℙ(E)`, there is an affine open neighborhood `U` of `y` on which
`𝒪_{ℙ(E)}(1)` is trivial and the tautological short exact sequence splits. -/
theorem exists_affineOpen_splitting_projBundleTautShortComplex
    (E : FiniteLocallyFreeSheaf X) (y : projBundle E) :
    ∃ (U : (projBundle E).Opens) (_ : y ∈ U) (_ : IsAffineOpen U),
      Nonempty ((projBundleO E 1).obj.restrict U.ι ≅ 𝟙_ (U : Scheme).Modules) ∧
      Nonempty (ShortComplex.Splitting
        ((projBundleTautShortComplex E).map (restrictFunctor U.ι))) :=
  let P := (FiniteLocallyFreeSheaf.pullback (projBundleToBase E)).obj E
  have : ((projBundleTautShortComplex E).X₂).IsQuasicoherent :=
    inferInstanceAs P.obj.IsQuasicoherent
  exists_affineOpen_splitting (shortExact_projBundleTautShortComplex E) (projBundleO E 1).2 y

end GlobalProperties

end AlgebraicGeometry.BrillNoetherModuli.ProjBundleTaut
