module

public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveVanishing
public import PaperLib.AlgebraicGeometry.Threefold.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.RingTheory.RegularLocalRing.Quotient
public import TauCeti.RingTheory.Regular.ProjectiveDimension
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension

/-!
# Negative-Twist Serre Vanishing for Smooth Projective Schemes

This module proves **negative-twist Serre vanishing** under standard Lean axioms (without relying
on Grothendieck–Serre duality, Ext sheaves, or any megatheorem axiom):

For a field `k`, a smooth projective `k`-scheme `X` of relative dimension `d`, a finite locally
free `𝒪_X`-module `E`, and an ample invertible sheaf `L` on `X`, there exists `m₀ : ℕ` such that
`H^q(X, E ⊗ (L^∨)^{⊗ m}) = 0` for all `m ≥ m₀` and all `q < d`.

## Proof strategy

1. **Dualizing short exact sequences of finite locally free sheaves**: any epimorphism `E ⟶ F`
   between finite locally free sheaves has finite locally free kernel `K`, and its dual
   `0 ⟶ F^∨ ⟶ E^∨ ⟶ K^∨ ⟶ 0` is short exact (checked locally on an affine open cover, where the
   sequence splits because `Γ(F, U)` is projective).
2. **Projective space case**: for a finite locally free sheaf `F` on `ℙ^N` and any `s < N`,
   `H^s(ℙ^N, F(-k)) = 0` for `k ≫ 0`. By induction on `s`, take a twisting-sheaf surjection
   `⨁ 𝒪(-a) ⟶ F^∨` from `ProjectiveVanishing`, dualize to `0 ⟶ F ⟶ ⨁ 𝒪(a) ⟶ K^∨ ⟶ 0`, twist by
   `𝒪(-k)`, and chase the long exact sequence using `H^0(ℙ^N, 𝒪(a - k)) = 0` (`k > a`) and
   `H^s(ℙ^N, 𝒪(a - k)) = 0` (`0 < s < N`).
3. **Regular local quotients and syzygy shift**: for a regular local ring `R` and ideal `I` with
   regular quotient `R ⧸ I`, any projective `R ⧸ I`-module has projective dimension over `R` at
   most `dim R - dim (R ⧸ I)`. For a smooth closed subscheme `ι : X ↪ ℙ^N_k` of relative dimension
   `d` and finite locally free `E` on `X`, `ι_* E` has sectionwise projective dimension at most
   `N - d` on every affine open of `ℙ^N_k`. Taking `N - d` syzygies shifts negative-twist vanishing
   in degrees `q < d` to step (2).
4. **General ample `L`**: choose `e > 0` with `L^{⊗ e}` very ample and split `m = r + e * k`.

## Main declarations

* `shortExact_of_isOpenCover`, `isFiniteLocallyFree_kernel_of_epi`,
  `shortExact_dual_of_shortExact`.
* `exists_subsingleton_cohomology_proj_neg_twist_of_isFiniteLocallyFree`,
  `hasProjectiveDimensionLE_of_isRegularLocalRing_quotient`, `isLocallyNoetherian_proj_of_basis`,
  `exists_subsingleton_cohomology_proj_neg_twist_of_hasProjectiveDimensionLE`.
* `exists_subsingleton_cohomology_pushforward_neg_twist_of_smooth`,
  `exists_subsingleton_cohomology_tensor_dual_npow_of_smoothProjective`.
-/

public section

open CategoryTheory Limits ZeroObject MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Cohomology.ProjectiveVanishing

namespace AlgebraicGeometry.Cohomology.ProjectiveDuality

universe u

noncomputable section

/-! ### 1. Local Exactness and Dualizing Short Exact Sequences of Finite Locally Free Sheaves -/

section DualShortExact

private lemma epi_of_isOpenCover {X : Scheme.{u}} {ι : Type*} {U : ι → X.Opens}
    (hU : IsOpenCover U) {A B : X.Modules} (φ : A ⟶ B)
    (h : ∀ i, Epi ((Scheme.Modules.pullback (U i).ι).map φ)) : Epi φ := by
  have hiso : IsIso (0 : (0 : X.Modules) ⟶ cokernel φ) := by
    rw [Scheme.Modules.isIso_iff_of_isOpenCover hU]
    intro i
    let F := Scheme.Modules.pullback (U i).ι
    have _ : Epi (F.map φ) := h i
    have hzero : IsZero (F.obj (cokernel φ)) :=
      (isZero_cokernel_of_epi (F.map φ)).of_iso (PreservesCokernel.iso F φ)
    have h0 : IsZero (F.obj (0 : X.Modules)) := Functor.map_isZero F (isZero_zero X.Modules)
    exact IsZero.isIso h0 hzero (F.map 0)
  have hcz : IsZero (cokernel φ) := (isZero_zero X.Modules).of_iso (asIso (0 : _ ⟶ cokernel φ)).symm
  have hπ : cokernel.π φ = 0 := hcz.eq_of_tgt _ _
  exact ⟨fun {Z} g₁ g₂ hg ↦ by
    have hsub : φ ≫ (g₁ - g₂) = 0 := by rw [Preadditive.comp_sub, hg, sub_self]
    have hfac := cokernel.π_desc φ (g₁ - g₂) hsub
    rw [hπ, zero_comp] at hfac
    exact sub_eq_zero.mp hfac.symm⟩

/-- A short complex in `X.Modules` whose pullback along every open of an open cover is short exact
is itself short exact. -/
theorem shortExact_of_isOpenCover {X : Scheme.{u}} {ι : Type*} {U : ι → X.Opens}
    (hU : IsOpenCover U) (S : ShortComplex X.Modules)
    (h : ∀ i, (S.map (Scheme.Modules.pullback (U i).ι)).ShortExact) : S.ShortExact := by
  have _ : Epi S.g := epi_of_isOpenCover hU S.g fun i ↦ (h i).epi_g
  let K : ShortComplex X.Modules := ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition S.g)
  have hK : K.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel S.g)
    inferInstance inferInstance
  let κ : S.X₁ ⟶ kernel S.g := kernel.lift S.g S.f S.zero
  have hκ_iso : IsIso κ := by
    rw [Scheme.Modules.isIso_iff_of_isOpenCover hU]
    intro i
    let F := Scheme.Modules.pullback (U i).ι
    have hSi : (S.map F).ShortExact := h i
    let eK : F.obj (kernel S.g) ≅ kernel (F.map S.g) := PreservesKernel.iso F S.g
    have hcomp : F.map κ ≫ eK.hom = kernel.lift (F.map S.g) (F.map S.f) (S.map F).zero := by
      apply equalizer.hom_ext
      simp only [Category.assoc, eK, κ, PreservesKernel.iso_hom, kernelComparison_comp_ι,
        ← F.map_comp, kernel.lift_ι]
    let eLift : (S.map F).X₁ ≅ kernel (F.map S.g) :=
      IsLimit.conePointUniqueUpToIso hSi.fIsKernel (limit.isLimit _)
    have hlift_eq : kernel.lift (F.map S.g) (F.map S.f) (S.map F).zero = eLift.hom := by
      apply equalizer.hom_ext
      simp [eLift]
    have hlift : IsIso (kernel.lift (F.map S.g) (F.map S.f) (S.map F).zero) :=
      hlift_eq ▸ inferInstance
    have hcomp_iso : IsIso (F.map κ ≫ eK.hom) := hcomp ▸ hlift
    exact IsIso.of_isIso_comp_right (F.map κ) eK.hom
  let e : S ≅ K := ShortComplex.isoMk (asIso κ) (Iso.refl S.X₂) (Iso.refl S.X₃)
    (by simp [K, κ]) (by simp [K])
  exact ShortComplex.shortExact_of_iso e.symm hK

private lemma isFiniteLocallyFree_kernel_spec {R : CommRingCat.{u}}
    (E F : FiniteLocallyFreeSheaf (Spec R)) (π : E.obj ⟶ F.obj) [Epi π] :
    Scheme.Modules.isFiniteLocallyFree (Spec R) (kernel π) := by
  have _ : (kernel π).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel π
  let S : ShortComplex (Spec R).Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π)
    inferInstance inferInstance
  have hΓ : (S.map (moduleSpecΓFunctor (R := R))).ShortExact :=
    shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hS
  obtain ⟨hEfin, hEproj⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E
  obtain ⟨hFfin, hFproj⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ F
  have _ : Projective (S.map (moduleSpecΓFunctor (R := R))).X₃ :=
    @ModuleCat.projective_of_categoryTheory_projective R _ (moduleSpecΓFunctor.obj F.obj) hFproj
  have _ : Module.Finite R (S.map (moduleSpecΓFunctor (R := R))).X₂ := hEfin
  let sp := hΓ.splittingOfProjective
  have hKfin : Module.Finite R (moduleSpecΓFunctor.obj (kernel π)) :=
    Module.Finite.of_surjective sp.r.hom
      (Function.RightInverse.surjective (fun x ↦ congrArg (fun f ↦ f.hom x) sp.f_r))
  have hKproj : Module.Projective R (moduleSpecΓFunctor.obj (kernel π)) := by
    have _ : Module.Projective R (S.map (moduleSpecΓFunctor (R := R))).X₂ := hEproj
    refine Module.Projective.of_lifting_property fun {M N} _ _ _ _ f g hf ↦ ?_
    obtain ⟨h, hh⟩ := Module.projective_lifting_property f (g.comp sp.r.hom) hf
    refine ⟨h.comp (S.map (moduleSpecΓFunctor (R := R))).f.hom, LinearMap.ext fun x ↦ ?_⟩
    have h2 : sp.r.hom (((moduleSpecΓFunctor (R := R)).map S.f).hom x) = x :=
      congrArg (fun m ↦ m.hom x) sp.f_r
    exact (LinearMap.congr_fun hh (((moduleSpecΓFunctor (R := R)).map S.f).hom x)).trans
      (congrArg g h2)
  have htilde : Scheme.Modules.isFiniteLocallyFree (Spec R)
      (tilde (moduleSpecΓFunctor.obj (kernel π))) :=
    (isFiniteLocallyFree_tilde_iff _).mpr ⟨hKfin, hKproj⟩
  have _ : IsIso (Scheme.Modules.fromTildeΓ (kernel π)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (kernel π)
  exact (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso
    (asIso (Scheme.Modules.fromTildeΓ (kernel π))) htilde

/-- The kernel of an epimorphism between finite locally free sheaves is finite locally free. -/
theorem isFiniteLocallyFree_kernel_of_epi {X : Scheme.{u}}
    (E F : FiniteLocallyFreeSheaf X) (π : E.obj ⟶ F.obj) [Epi π] :
    Scheme.Modules.isFiniteLocallyFree X (kernel π) := by
  rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback X.affineCover]
  intro i
  let f := X.affineCover.f i
  have _ : IsOpenImmersion f := inferInstance
  have _ : Flat f := inferInstance
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have _ : (kernel π).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel π
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π)
    inferInstance inferInstance
  have hSf : (S.map (Scheme.Modules.pullback f)).ShortExact :=
    f.shortExact_map_pullback_of_flat S hS
  let Ef : FiniteLocallyFreeSheaf (X.affineCover.X i) := (FiniteLocallyFreeSheaf.pullback f).obj E
  let Ff : FiniteLocallyFreeSheaf (X.affineCover.X i) := (FiniteLocallyFreeSheaf.pullback f).obj F
  let πf : Ef.obj ⟶ Ff.obj := ((FiniteLocallyFreeSheaf.pullback f).map (ObjectProperty.homMk π)).hom
  have hπf : Epi πf := by
    have hEq : πf = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≫
        (Scheme.Modules.pullback f).map π ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f F).symm := by
      simp [πf, Ef, Ff, FiniteLocallyFreeSheaf.pullback_map_hom]
    rw [hEq]
    have _ : Epi ((Scheme.Modules.pullback f).map π) := hSf.epi_g
    exact epi_comp _ _
  have hKspec := @isFiniteLocallyFree_kernel_spec _ Ef Ff πf hπf
  have hKiso : kernel πf ≅ (Scheme.Modules.pullback f).obj (kernel π) := by
    let eE : Ef.obj ≅ (Scheme.Modules.pullback f).obj E.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E)
    let eF : Ff.obj ≅ (Scheme.Modules.pullback f).obj F.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f F)
    have hsq : πf ≫ eF.hom = eE.hom ≫ (Scheme.Modules.pullback f).map π := by
      simp [πf, Ef, Ff, eE, eF, FiniteLocallyFreeSheaf.pullback_map_hom]
    exact kernel.mapIso πf ((Scheme.Modules.pullback f).map π) eE eF hsq ≪≫
      (IsLimit.conePointUniqueUpToIso hSf.fIsKernel (limit.isLimit _)).symm
  exact (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso hKiso hKspec

private lemma shortExact_dual_spec {R : CommRingCat.{u}}
    (K E F : FiniteLocallyFreeSheaf (Spec R)) (f : K ⟶ E) (g : E ⟶ F)
    (w : f.hom ≫ g.hom = 0)
    (hS : (ShortComplex.mk f.hom g.hom w).ShortExact) :
    let w' : (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map f.op).hom = 0 := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp]
      change (FiniteLocallyFreeSheaf.dualFunctor.map (f ≫ g).op).hom = 0
      have hfg : f ≫ g = 0 := ObjectProperty.hom_ext _ w
      rw [hfg, op_zero]
      have _ : FiniteLocallyFreeSheaf.dualFunctor (X := Spec R) |>.IsEquivalence :=
        FiniteLocallyFreeSheaf.dualEquiv.isEquivalence_inverse
      have _ : (FiniteLocallyFreeSheaf.dualFunctor (X := Spec R)).Additive :=
        Functor.additive_of_preserves_binary_products _
      rw [Functor.map_zero]; rfl
    (ShortComplex.mk (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom
      (FiniteLocallyFreeSheaf.dualFunctor.map f.op).hom w').ShortExact := by
  intro w'
  let S := ShortComplex.mk f.hom g.hom w
  have hΓ : (S.map (moduleSpecΓFunctor (R := R))).ShortExact :=
    shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hS
  obtain ⟨_, hFproj⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ F
  have _ : Projective (S.map (moduleSpecΓFunctor (R := R))).X₃ :=
    @ModuleCat.projective_of_categoryTheory_projective R _ (moduleSpecΓFunctor.obj F.obj) hFproj
  let spΓ := hΓ.splittingOfProjective
  let eK : tilde (moduleSpecΓFunctor.obj K.obj) ≅ K.obj :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ K.obj)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent K.obj)
  let eE : tilde (moduleSpecΓFunctor.obj E.obj) ≅ E.obj :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ E.obj)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent E.obj)
  let eF : tilde (moduleSpecΓFunctor.obj F.obj) ≅ F.obj :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ F.obj)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F.obj)
  let eTilde : (S.map (moduleSpecΓFunctor (R := R))).map (tilde.functor R) ≅ S :=
    ShortComplex.isoMk eK eE eF
      ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality f.hom).symm
      ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality g.hom).symm
  let spS : S.Splitting := (spΓ.map (tilde.functor R)).ofIso eTilde
  let rFLF : E ⟶ K := ObjectProperty.homMk spS.r
  let sFLF : F ⟶ E := ObjectProperty.homMk spS.s
  have _ : (FiniteLocallyFreeSheaf.dualFunctor (X := Spec R)).IsEquivalence :=
    FiniteLocallyFreeSheaf.dualEquiv.isEquivalence_inverse
  have _ : (FiniteLocallyFreeSheaf.dualFunctor (X := Spec R)).Additive :=
    Functor.additive_of_preserves_binary_products _
  let DF := FiniteLocallyFreeSheaf.dualFunctor (X := Spec R)
  let Sdual : ShortComplex (Spec R).Modules :=
    ShortComplex.mk (DF.map g.op).hom (DF.map f.op).hom w'
  let spDual : Sdual.Splitting :=
    { r := (DF.map sFLF.op).hom
      s := (DF.map rFLF.op).hom
      f_r := by
        rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, ← op_comp]
        have hs : sFLF ≫ g = 𝟙 F := ObjectProperty.hom_ext _ spS.s_g
        rw [hs]
        change (DF.map (𝟙 (op F))).hom = 𝟙 (DF.obj (op F)).obj
        rw [DF.map_id]; rfl
      s_g := by
        rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, ← op_comp]
        have hr : f ≫ rFLF = 𝟙 K := ObjectProperty.hom_ext _ spS.f_r
        rw [hr]
        change (DF.map (𝟙 (op K))).hom = 𝟙 (DF.obj (op K)).obj
        rw [DF.map_id]; rfl
      id := by
        rw [← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
          ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
        change (DF.map (g ≫ sFLF).op).hom + (DF.map (rFLF ≫ f).op).hom = 𝟙 (DF.obj (op E)).obj
        have hsum : (rFLF ≫ f) + (g ≫ sFLF) = 𝟙 E := ObjectProperty.hom_ext _ spS.id
        have hadd : (DF.map (g ≫ sFLF).op).hom + (DF.map (rFLF ≫ f).op).hom =
            (DF.map (g ≫ sFLF).op + DF.map (rFLF ≫ f).op).hom := rfl
        rw [hadd, ← Functor.map_add, ← op_add, add_comm (g ≫ sFLF), hsum]
        change (DF.map (𝟙 (op E))).hom = 𝟙 (DF.obj (op E)).obj
        rw [DF.map_id]; rfl }
  exact spDual.shortExact

/-- Dualizing a short exact sequence of finite locally free sheaves yields a short exact sequence
in `X.Modules`. -/
theorem shortExact_dual_of_shortExact {X : Scheme.{u}}
    (K E F : FiniteLocallyFreeSheaf X) (f : K ⟶ E) (g : E ⟶ F)
    (w : f.hom ≫ g.hom = 0)
    (hS : (ShortComplex.mk f.hom g.hom w).ShortExact) :
    let w' : (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map f.op).hom = 0 := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, ← op_comp]
      have hfg : f ≫ g = 0 := ObjectProperty.hom_ext _ w
      rw [hfg, op_zero]
      have _ : (FiniteLocallyFreeSheaf.dualFunctor (X := X)).IsEquivalence :=
        FiniteLocallyFreeSheaf.dualEquiv.isEquivalence_inverse
      have _ : (FiniteLocallyFreeSheaf.dualFunctor (X := X)).Additive :=
        Functor.additive_of_preserves_binary_products _
      rw [Functor.map_zero]; rfl
    (ShortComplex.mk (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom
      (FiniteLocallyFreeSheaf.dualFunctor.map f.op).hom w').ShortExact := by
  intro w'
  let 𝒰 := X.affineCover
  let U (i : 𝒰.I₀) : X.Opens := (𝒰.f i).opensRange
  have hU : IsOpenCover U := 𝒰.isOpenCover_opensRange
  let DF := FiniteLocallyFreeSheaf.dualFunctor (X := X)
  let Sdual : ShortComplex X.Modules := ShortComplex.mk (DF.map g.op).hom (DF.map f.op).hom w'
  refine shortExact_of_isOpenCover hU Sdual fun i ↦ ?_
  let fi : 𝒰.X i ⟶ X := 𝒰.f i
  have _ : IsOpenImmersion fi := inferInstance
  have _ : Flat fi := inferInstance
  let S : ShortComplex X.Modules := ShortComplex.mk f.hom g.hom w
  have hSfi : (S.map (Scheme.Modules.pullback fi)).ShortExact :=
    fi.shortExact_map_pullback_of_flat S hS
  let Pfi := FiniteLocallyFreeSheaf.pullback fi
  let Kf := Pfi.obj K
  let Ef := Pfi.obj E
  let Ff := Pfi.obj F
  let ff : Kf ⟶ Ef := Pfi.map f
  let gf : Ef ⟶ Ff := Pfi.map g
  have hwf : ff.hom ≫ gf.hom = 0 := by
    simp only [ff, gf, Pfi, FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Functor.map_comp_assoc, w,
      Functor.map_zero, zero_comp, comp_zero]
  let eSf : ShortComplex.mk ff.hom gf.hom hwf ≅ S.map (Scheme.Modules.pullback fi) :=
    ShortComplex.isoMk
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj fi K))
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj fi E))
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj fi F))
      (by simp [ff, Pfi, S, FiniteLocallyFreeSheaf.pullback_map_hom])
      (by simp [gf, Pfi, S, FiniteLocallyFreeSheaf.pullback_map_hom])
  have hSspec : (ShortComplex.mk ff.hom gf.hom hwf).ShortExact :=
    ShortComplex.shortExact_of_iso eSf.symm hSfi
  have hDualSpec := shortExact_dual_spec Kf Ef Ff ff gf hwf hSspec
  -- Compare `Sdual.map (pullback fi)` with the dual of `S.map (pullback fi)` via `pullbackDualIso`.
  have hnat_eq : ∀ {A B : FiniteLocallyFreeSheaf X} (u : A ⟶ B),
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj fi (DF.obj (op B))).symm ≫
          ((FiniteLocallyFreeSheaf.pullbackDualNatIso fi).hom.app (op B)).hom) ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback fi).map u).op).hom =
      (Scheme.Modules.pullback fi).map (DF.map u.op).hom ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj fi (DF.obj (op A))).symm ≫
          ((FiniteLocallyFreeSheaf.pullbackDualNatIso fi).hom.app (op A)).hom) := fun {A B} u ↦ by
    have hnat : ((FiniteLocallyFreeSheaf.pullback fi).map (DF.map u.op)).hom ≫
        ((FiniteLocallyFreeSheaf.pullbackDualNatIso fi).hom.app (op A)).hom =
      ((FiniteLocallyFreeSheaf.pullbackDualNatIso fi).hom.app (op B)).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback fi).map u).op).hom :=
      congrArg (fun m ↦ m.hom) ((FiniteLocallyFreeSheaf.pullbackDualNatIso fi).hom.naturality u.op)
    rw [FiniteLocallyFreeSheaf.pullback_map_hom] at hnat
    rw [Category.assoc, ← hnat]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let eFdual : (Scheme.Modules.pullback fi).obj (DF.obj (op F)).obj ≅
      (FiniteLocallyFreeSheaf.dualFunctor.obj (op Ff)).obj :=
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj fi (DF.obj (op F)))).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackDualNatIso fi).app (op F))
  let eEdual : (Scheme.Modules.pullback fi).obj (DF.obj (op E)).obj ≅
      (FiniteLocallyFreeSheaf.dualFunctor.obj (op Ef)).obj :=
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj fi (DF.obj (op E)))).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackDualNatIso fi).app (op E))
  let eKdual : (Scheme.Modules.pullback fi).obj (DF.obj (op K)).obj ≅
      (FiniteLocallyFreeSheaf.dualFunctor.obj (op Kf)).obj :=
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj fi (DF.obj (op K)))).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackDualNatIso fi).app (op K))
  have hwfDual : (FiniteLocallyFreeSheaf.dualFunctor.map gf.op).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map ff.op).hom = 0 := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, ← op_comp]
    have hgf0 : ff ≫ gf = 0 := ObjectProperty.hom_ext _ hwf
    rw [hgf0, op_zero]
    have _ : (FiniteLocallyFreeSheaf.dualFunctor (X := 𝒰.X i)).IsEquivalence :=
      FiniteLocallyFreeSheaf.dualEquiv.isEquivalence_inverse
    have _ : (FiniteLocallyFreeSheaf.dualFunctor (X := 𝒰.X i)).Additive :=
      Functor.additive_of_preserves_binary_products _
    rw [Functor.map_zero]; rfl
  let eDualFi : Sdual.map (Scheme.Modules.pullback fi) ≅
      ShortComplex.mk (FiniteLocallyFreeSheaf.dualFunctor.map gf.op).hom
        (FiniteLocallyFreeSheaf.dualFunctor.map ff.op).hom hwfDual :=
    ShortComplex.isoMk eFdual eEdual eKdual (hnat_eq g) (hnat_eq f)
  have hSdualFi : (Sdual.map (Scheme.Modules.pullback fi)).ShortExact :=
    ShortComplex.shortExact_of_iso eDualFi.symm hDualSpec
  -- Transport along the isomorphism `fi.isoOpensRange : 𝒰.X i ≅ (U i).toScheme`.
  let isoU : 𝒰.X i ≅ (U i).toScheme := fi.isoOpensRange
  have hcomp : isoU.inv ≫ fi = (U i).ι := by
    rw [Iso.inv_comp_eq]; exact (fi.isoOpensRange_hom_ι).symm
  let ePull : Scheme.Modules.pullback (U i).ι ≅
      Scheme.Modules.pullback fi ⋙ Scheme.Modules.pullback isoU.inv :=
    (Scheme.Modules.pullbackCongr hcomp).symm ≪≫ (Scheme.Modules.pullbackComp isoU.inv fi).symm
  have hIsoPull : Sdual.map (Scheme.Modules.pullback (U i).ι) ≅
      (Sdual.map (Scheme.Modules.pullback fi)).map (Scheme.Modules.pullback isoU.inv) :=
    ShortComplex.isoMk (ePull.app _) (ePull.app _) (ePull.app _)
      (ePull.hom.naturality _).symm (ePull.hom.naturality _).symm
  have _ : Flat isoU.inv := inferInstance
  have _ : ((Sdual.map (Scheme.Modules.pullback fi)).X₁).IsQuasicoherent :=
    let M : _root_.SheafOfModules (𝒰.X i).ringCatSheaf :=
      (Scheme.Modules.pullback fi).obj (DF.obj (op F)).obj
    have _ : ((DF.obj (op F)).obj).IsQuasicoherent := inferInstance
    inferInstanceAs M.IsQuasicoherent
  have _ : ((Sdual.map (Scheme.Modules.pullback fi)).X₂).IsQuasicoherent :=
    let M : _root_.SheafOfModules (𝒰.X i).ringCatSheaf :=
      (Scheme.Modules.pullback fi).obj (DF.obj (op E)).obj
    have _ : ((DF.obj (op E)).obj).IsQuasicoherent := inferInstance
    inferInstanceAs M.IsQuasicoherent
  have _ : ((Sdual.map (Scheme.Modules.pullback fi)).X₃).IsQuasicoherent :=
    let M : _root_.SheafOfModules (𝒰.X i).ringCatSheaf :=
      (Scheme.Modules.pullback fi).obj (DF.obj (op K)).obj
    have _ : ((DF.obj (op K)).obj).IsQuasicoherent := inferInstance
    inferInstanceAs M.IsQuasicoherent
  have hExactInv : ((Sdual.map (Scheme.Modules.pullback fi)).map
      (Scheme.Modules.pullback isoU.inv)).ShortExact :=
    isoU.inv.shortExact_map_pullback_of_flat _ hSdualFi
  exact ShortComplex.shortExact_of_iso hIsoPull.symm hExactInv

private lemma shortExact_map_tensorRight {X : Scheme.{u}} (E : X.Modules)
    [E.IsLocallyFree] [E.IsFiniteType] {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (tensorRight E)).ShortExact := by
  have hL := Scheme.Modules.shortExact_map_tensorLeft E hS
  let e : S.map (tensorLeft E) ≅ S.map (tensorRight E) :=
    ShortComplex.isoMk (β_ E S.X₁) (β_ E S.X₂) (β_ E S.X₃)
      (by simp) (by simp)
  exact ShortComplex.shortExact_of_iso e hL

private lemma isQuasicoherent_of_flf {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) :
    E.obj.IsQuasicoherent := by
  have _ : E.obj.IsLocallyFree := E.property.1
  infer_instance

private lemma isFiniteType_of_flf {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) :
    E.obj.IsFiniteType := by
  have _ : E.obj.IsFinitePresentation := E.property.2
  infer_instance

end DualShortExact

/-! ### 2. Negative-Twist Vanishing for Finite Locally Free Sheaves on Projective Space -/

section ProjectiveSpaceNegativeTwist

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
variable {κ : Type u}

local notation3 "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

private def twistingInv (a : ℤ) : InvertibleSheaf (Proj 𝒜) :=
  ⟨Proj.twistingSheaf 𝒜 a, TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R M a⟩

private def twistingFLF (a : ℤ) : FiniteLocallyFreeSheaf (Proj 𝒜) :=
  (InvertibleSheaf.toFiniteLocallyFree (Proj 𝒜)).obj (twistingInv a)

private def twistingTensorIso (a c : ℤ) :
    Proj.twistingSheaf 𝒜 a ⊗ Proj.twistingSheaf 𝒜 c ≅ Proj.twistingSheaf 𝒜 (a + c) := by
  let La : InvertibleSheaf (Proj 𝒜) := twistingInv a
  let Lc : InvertibleSheaf (Proj 𝒜) := twistingInv c
  let Lac : InvertibleSheaf (Proj 𝒜) := twistingInv (a + c)
  let f : M → _root_.SymmetricAlgebra R M := _root_.SymmetricAlgebra.ι R M
  have hf : ∀ m, f m ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M
  have hcov : ⨆ m : M, Proj.basicOpen 𝒜 (f m) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)
  have hmk : LineBundleClass.mk (InvertibleSheaf.tensorProduct La Lc) =
      LineBundleClass.mk Lac := by
    rw [LineBundleClass.mk_tensorProduct]
    have ha := Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hcov a
    have hc := Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hcov c
    have hac := Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hcov (a + c)
    change LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 a, _⟩ *
        LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 c, _⟩ =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (a + c), _⟩
    rw [ha, hc, hac, zpow_add]
  exact (InvertibleSheaf.tensorProductObjIso La Lc).symm ≪≫
    (LineBundleClass.mk_eq_mk_iff.mp hmk).some

private def dualTwistingFLFIso (a : ℤ) :
    (FiniteLocallyFreeSheaf.dual (twistingFLF (R := R) (M := M) a)).obj ≅
      Proj.twistingSheaf 𝒜 (-a) := by
  let L : InvertibleSheaf (Proj 𝒜) := twistingInv a
  let Lneg : InvertibleSheaf (Proj 𝒜) := twistingInv (-a)
  have h1 : (FiniteLocallyFreeSheaf.dual (twistingFLF (R := R) (M := M) a)).obj = L.dual.obj := by
    rw [FiniteLocallyFreeSheaf.dual_obj, InvertibleSheaf.dual_obj]; rfl
  let f : M → _root_.SymmetricAlgebra R M := _root_.SymmetricAlgebra.ι R M
  have hf : ∀ m, f m ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M
  have hcov : ⨆ m : M, Proj.basicOpen 𝒜 (f m) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)
  have hmk : LineBundleClass.mk L.dual = LineBundleClass.mk Lneg := by
    rw [← LineBundleClass.inv_mk]
    have ha := Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hcov a
    have hna := Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hcov (-a)
    change (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 a, _⟩)⁻¹ =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (-a), _⟩
    rw [ha, hna, zpow_neg]
  exact eqToIso h1 ≪≫ (LineBundleClass.mk_eq_mk_iff.mp hmk).some

private def dualBiproductFLFIso {X : Scheme.{u}} {I : Type} [Fintype I]
    (E : I → FiniteLocallyFreeSheaf X) :
    FiniteLocallyFreeSheaf.dualFunctor.obj (op (⨁ E)) ≅
      ⨁ fun i : I ↦ FiniteLocallyFreeSheaf.dualFunctor.obj (op (E i)) := by
  classical
  let DF := FiniteLocallyFreeSheaf.dualFunctor (X := X)
  have _ : DF.IsEquivalence := FiniteLocallyFreeSheaf.dualEquiv.isEquivalence_inverse
  have _ : DF.Additive := Functor.additive_of_preserves_binary_products DF
  let hom : DF.obj (op (⨁ E)) ⟶ ⨁ fun i : I ↦ DF.obj (op (E i)) :=
    biproduct.lift fun i ↦ DF.map (biproduct.ι E i).op
  let inv : (⨁ fun i : I ↦ DF.obj (op (E i))) ⟶ DF.obj (op (⨁ E)) :=
    biproduct.desc fun i ↦ DF.map (biproduct.π E i).op
  refine ⟨hom, inv, ?_, ?_⟩
  · dsimp only [hom, inv]
    rw [biproduct.lift_desc]
    have hterm (i : I) : DF.map (biproduct.ι E i).op ≫ DF.map (biproduct.π E i).op =
        DF.map (biproduct.π E i ≫ biproduct.ι E i).op := by
      rw [← DF.map_comp, ← op_comp]
    simp_rw [hterm]
    rw [← DF.map_sum, ← op_sum, biproduct.total, op_id, DF.map_id]
  · apply biproduct.hom_ext
    intro j
    apply biproduct.hom_ext'
    intro i
    dsimp only [inv, hom]
    rw [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      ← DF.map_comp, ← op_comp, biproduct.ι_π, biproduct.ι_π]
    by_cases h : i = j
    · subst h
      simp only [↓reduceDIte, eqToHom_refl, op_id, DF.map_id]; rfl
    · simp only [h, Ne.symm h, ↓reduceDIte, op_zero, Functor.map_zero]

private def dualBiproductIso {X : Scheme.{u}} {I : Type} [Fintype I]
    (E : I → FiniteLocallyFreeSheaf X) :
    let _ : HasFiniteBiproducts X.Modules := .of_hasFiniteProducts
    (FiniteLocallyFreeSheaf.dual (⨁ E)).obj ≅
      ⨁ fun i : I ↦ (FiniteLocallyFreeSheaf.dual (E i)).obj := by
  let _ : HasFiniteBiproducts X.Modules := .of_hasFiniteProducts
  exact (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (dualBiproductFLFIso E) ≪≫
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapBiproduct _

private lemma subsingleton_cohomology_biproduct_twistingSheaf_neg_lt [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R M) (a : ℤ) (r : ℕ) (k : ℕ) {q : ℕ}
    (hcard : q + 1 < Nat.card κ) (hcase : 0 < q ∨ a + -(k : ℤ) < 0) :
    let _ : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
    Subsingleton
      (Scheme.Modules.Cohomology ((⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a) ⊗
        Proj.twistingSheaf 𝒜 (-(k : ℤ))) q) := by
  let _ : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  let _ : MonoidalPreadditive (Proj 𝒜).Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive (Proj 𝒜).sheaf
  have _ : Fintype κ := Fintype.ofFinite κ
  let e1 : (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a) ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ)) ≅
      ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ)) :=
    rightDistributor (fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a) (Proj.twistingSheaf 𝒜 (-(k : ℤ)))
  let e2 : (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) ≅
      ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (a + -(k : ℤ)) :=
    biproduct.mapIso fun _ ↦ twistingTensorIso a (-(k : ℤ))
  have _ (_ : Fin r) :
      Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 (a + -(k : ℤ))) q) := by
    rcases hcase with hq | hneg
    · have hlt : q + 1 < Fintype.card κ := by rwa [← Nat.card_eq_fintype_card]
      exact b.subsingleton_cohomology_twistingSheaf_of_lt_card (a + -(k : ℤ)) hq hlt
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hneg b
      · have hlt : q + 1 < Fintype.card κ := by rwa [← Nat.card_eq_fintype_card]
        exact b.subsingleton_cohomology_twistingSheaf_of_lt_card (a + -(k : ℤ)) hq hlt
  have hbp : Subsingleton
      (Scheme.Modules.Cohomology (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (a + -(k : ℤ))) q) :=
    (Scheme.Modules.cohomologyBiproductLinearEquiv R
      (fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (a + -(k : ℤ))) q).toEquiv.subsingleton
  exact (subsingleton_cohomology_congr (e1 ≪≫ e2) q).mpr hbp

private lemma subsingleton_cohomology_zero_X₁ {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₂ : Subsingleton (Scheme.Modules.Cohomology S.X₂ 0)) :
    Subsingleton (Scheme.Modules.Cohomology S.X₁ 0) := by
  have _ : Subsingleton (Scheme.Modules.Cohomology S.X₂ 0) := h₂
  have _ : Mono S.f := hS.mono_f
  have _ : Mono (C := SheafOfModules X.ringCatSheaf) S.f :=
    inferInstanceAs (Mono (C := X.Modules) S.f)
  have hmono : Mono ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map S.f) :=
    (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).map_mono S.f
  have hinj : Function.Injective (S.f.app ⊤) := (ModuleCat.mono_iff_injective _).mp hmono
  have hΓ₂ : Subsingleton Γ(S.X₂, ⊤) :=
    (Scheme.Modules.cohomologyZeroEquiv S.X₂).symm.subsingleton
  have hΓ₁ : Subsingleton Γ(S.X₁, ⊤) := hinj.subsingleton
  exact (Scheme.Modules.cohomologyZeroEquiv S.X₁).subsingleton

private lemma exists_dual_resolution_proj [Finite κ] (b : Module.Basis κ R M)
    (F : FiniteLocallyFreeSheaf (Proj 𝒜)) :
    let _ : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
    ∃ (a r : ℕ) (K : FiniteLocallyFreeSheaf (Proj 𝒜)) (S : ShortComplex (Proj 𝒜).Modules),
      S.ShortExact ∧ Nonempty (F.obj ≅ S.X₁) ∧
        Nonempty (S.X₂ ≅ ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (a : ℤ)) ∧
        Nonempty (S.X₃ ≅ (FiniteLocallyFreeSheaf.dual K).obj) := by
  let _ : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  let Fd : FiniteLocallyFreeSheaf (Proj 𝒜) := FiniteLocallyFreeSheaf.dual F
  have _ : Fd.obj.IsQuasicoherent := isQuasicoherent_of_flf Fd
  have _ : Fd.obj.IsFiniteType := isFiniteType_of_flf Fd
  obtain ⟨a, r, π, hπ⟩ := exists_epi_biproduct_twistingSheaf b Fd.obj
  let ℰFLF : FiniteLocallyFreeSheaf (Proj 𝒜) :=
    ⨁ fun _ : Fin r ↦ twistingFLF (R := R) (M := M) (-(a : ℤ))
  let eℰ : ℰFLF.obj ≅ ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ)) :=
    (Scheme.Modules.isFiniteLocallyFree (Proj 𝒜)).ι.mapBiproduct _
  let π' : ℰFLF.obj ⟶ Fd.obj := eℰ.hom ≫ π
  have _ : Epi π' := inferInstance
  let K : FiniteLocallyFreeSheaf (Proj 𝒜) := ⟨kernel π', isFiniteLocallyFree_kernel_of_epi _ _ π'⟩
  let S : ShortComplex (Proj 𝒜).Modules := ShortComplex.mk (kernel.ι π') π' (kernel.condition π')
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π')
    inferInstance inferInstance
  have hDual := shortExact_dual_of_shortExact K ℰFLF Fd
    (ObjectProperty.homMk (kernel.ι π')) (ObjectProperty.homMk π') (kernel.condition π') hS
  let eℰdual : (FiniteLocallyFreeSheaf.dual ℰFLF).obj ≅
      ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (a : ℤ) :=
    dualBiproductIso (fun _ : Fin r ↦ twistingFLF (R := R) (M := M) (-(a : ℤ))) ≪≫
      biproduct.mapIso fun _ ↦
        dualTwistingFLFIso (-(a : ℤ)) ≪≫ eqToIso (by rw [neg_neg])
  let eFdd : F.obj ≅ (FiniteLocallyFreeSheaf.dual Fd).obj :=
    (Scheme.Modules.isFiniteLocallyFree (Proj 𝒜)).ι.mapIso (FiniteLocallyFreeSheaf.evalIso F)
  exact ⟨a, r, K, _, hDual, ⟨eFdd⟩, ⟨eℰdual⟩, ⟨Iso.refl _⟩⟩

/-- **Negative-twist vanishing for finite locally free sheaves on projective space**:
for any finite locally free sheaf `F` on `ℙ = Proj (Sym_R M)` (where `M` is free of finite rank
`N + 1 ≥ 2`) and any degree `s < N`, `H^s(ℙ, F(-k)) = 0` for all sufficiently large `k : ℕ`. -/
theorem exists_subsingleton_cohomology_proj_neg_twist_of_isFiniteLocallyFree [Finite κ]
    [Nontrivial κ] (b : Module.Basis κ R M) :
    ∀ (s : ℕ), s + 1 < Nat.card κ → ∀ (F : FiniteLocallyFreeSheaf (Proj 𝒜)),
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        Subsingleton (Scheme.Modules.Cohomology (F.obj ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) s) := by
  let _ : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  intro s
  induction s with
  | zero =>
    intro hs F
    obtain ⟨a, r, K, S, hDual, ⟨eF⟩, ⟨eE⟩, _⟩ := exists_dual_resolution_proj b F
    refine ⟨a + 1, fun k hk ↦ ?_⟩
    have _ : (Proj.twistingSheaf 𝒜 (-(k : ℤ))).IsLocallyFree :=
      (twistingFLF (R := R) (M := M) (-(k : ℤ))).property.1
    have _ : (Proj.twistingSheaf 𝒜 (-(k : ℤ))).IsFiniteType :=
      isFiniteType_of_flf (twistingFLF (R := R) (M := M) (-(k : ℤ)))
    have hT := shortExact_map_tensorRight (Proj.twistingSheaf 𝒜 (-(k : ℤ))) hDual
    have hE0 : Subsingleton
        (Scheme.Modules.Cohomology (S.X₂ ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) 0) :=
      (subsingleton_cohomology_congr (whiskerRightIso eE _) 0).mpr
        (subsingleton_cohomology_biproduct_twistingSheaf_neg_lt b (a : ℤ) r k hs
          (Or.inr (by omega)))
    have hX₁0 : Subsingleton
        (Scheme.Modules.Cohomology (S.X₁ ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) 0) :=
      subsingleton_cohomology_zero_X₁ hT hE0
    exact (subsingleton_cohomology_congr (whiskerRightIso eF _) 0).mpr hX₁0
  | succ s ih =>
    intro hs F
    obtain ⟨a, r, K, S, hDual, ⟨eF⟩, ⟨eE⟩, ⟨eK⟩⟩ := exists_dual_resolution_proj b F
    obtain ⟨k₁, hk₁⟩ := ih (by omega) (FiniteLocallyFreeSheaf.dual K)
    refine ⟨k₁, fun k hk ↦ ?_⟩
    have _ : (Proj.twistingSheaf 𝒜 (-(k : ℤ))).IsLocallyFree :=
      (twistingFLF (R := R) (M := M) (-(k : ℤ))).property.1
    have _ : (Proj.twistingSheaf 𝒜 (-(k : ℤ))).IsFiniteType :=
      isFiniteType_of_flf (twistingFLF (R := R) (M := M) (-(k : ℤ)))
    have hT := shortExact_map_tensorRight (Proj.twistingSheaf 𝒜 (-(k : ℤ))) hDual
    have hKs : Subsingleton
        (Scheme.Modules.Cohomology (S.X₃ ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) s) :=
      (subsingleton_cohomology_congr (whiskerRightIso eK _) s).mpr (hk₁ k hk)
    have hEs : Subsingleton
        (Scheme.Modules.Cohomology (S.X₂ ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) (s + 1)) :=
      (subsingleton_cohomology_congr (whiskerRightIso eE _) (s + 1)).mpr
        (subsingleton_cohomology_biproduct_twistingSheaf_neg_lt b (a : ℤ) r k hs
          (Or.inl (Nat.succ_pos s)))
    have hX₁ : Subsingleton
        (Scheme.Modules.Cohomology (S.X₁ ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) (s + 1)) :=
      Scheme.Modules.subsingleton_cohomology_X₁ hT s (s + 1) rfl hKs hEs
    exact (subsingleton_cohomology_congr (whiskerRightIso eF _) (s + 1)).mpr hX₁

end ProjectiveSpaceNegativeTwist

/-! ### 3. Projective Dimension over Regular Local Quotients -/

section RegularLocalQuotient

private lemma spanFinrank_maximalIdeal_le_of_quotient {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (I : Ideal R) [IsRegularLocalRing (R ⧸ I)] :
    (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank ≤ (IsLocalRing.maximalIdeal R).spanFinrank := by
  have hle : ringKrullDim (R ⧸ I) ≤ ringKrullDim R :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at hle
  exact_mod_cast hle

private lemma projective_restrictScalars_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (L : ModuleCat.{u} S) [Projective L] :
    Projective ((ModuleCat.restrictScalars e.toRingHom).obj L) := by
  have _ : Module.Projective S L := (IsProjective.iff_projective _).mpr inferInstance
  rw [← IsProjective.iff_projective]
  refine Module.Projective.of_lifting_property fun {M N} _ _ _ _ f g hf ↦ ?_
  let _ : Module S M := Module.compHom M e.symm.toRingHom
  let _ : Module S N := Module.compHom N e.symm.toRingHom
  let f' : M →ₗ[S] N :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun s m ↦ f.map_smul (e.symm s) m }
  let g' : L →ₗ[S] N :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun s x ↦ by
        have h1 := g.map_smul (e.symm s) x
        change g (e (e.symm s) • x) = e.symm s • g x at h1
        rwa [RingEquiv.apply_symm_apply] at h1 }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{ toFun := h'
            map_add' := h'.map_add
            map_smul' := fun r x ↦ by
              have h1 := h'.map_smul (e r) x
              change h' (e r • x) = e.symm (e r) • h' x at h1
              rwa [RingEquiv.symm_apply_apply] at h1 },
    LinearMap.ext fun x ↦ LinearMap.congr_fun hh' x⟩

private lemma hasProjectiveDimensionLE_of_isRegularLocalRing_quotient_aux (dimR : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (IsLocalRing.maximalIdeal R).spanFinrank = dimR →
      ∀ (I : Ideal R) [IsRegularLocalRing (R ⧸ I)]
        (L : ModuleCat.{u} (R ⧸ I)) [Projective L],
        HasProjectiveDimensionLE ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj L)
          ((IsLocalRing.maximalIdeal R).spanFinrank -
            (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank) := by
  classical
  induction dimR using Nat.strong_induction_on with
  | ind dimR ih =>
    intro R _ _ hdimR I _ L _
    by_cases hI : I = ⊥
    · let e : R ≃+* R ⧸ I :=
        (RingEquiv.quotientBot R).symm.trans (Ideal.quotientEquivAlgOfEq R hI.symm).toRingEquiv
      have he_eq : e.toRingHom = Ideal.Quotient.mk I := by ext r; rfl
      have _ : Projective ((ModuleCat.restrictScalars e.toRingHom).obj L) :=
        projective_restrictScalars_of_ringEquiv e L
      have _ : Projective ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj L) := by
        rwa [← he_eq]
      have _ :
          HasProjectiveDimensionLE ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj L) 0 :=
        projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
      exact hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)
    · obtain ⟨x, hxI, hxsq⟩ := Ideal.exists_mem_notMem_maximalIdeal_sq_of_quotient I hI
      have hxm : x ∈ IsLocalRing.maximalIdeal R :=
        IsLocalRing.le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance) hxI
      have hx0 : x ≠ 0 := fun h ↦ hxsq (h ▸ zero_mem _)
      have hxnzd : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx0
      let R' := R ⧸ Ideal.span {x}
      let qx : R →+* R' := Ideal.Quotient.mk (Ideal.span {x})
      have _ : IsRegularLocalRing R' := TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hxsq
      have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hxI
      let I' : Ideal R' := I.map qx
      let eQ : R' ⧸ I' ≃+* R ⧸ I := DoubleQuot.quotQuotEquivQuotOfLE hle
      have _ : IsRegularLocalRing (R' ⧸ I') := .of_ringEquiv eQ.symm
      have hdrop : (IsLocalRing.maximalIdeal R').spanFinrank + 1 =
          (IsLocalRing.maximalIdeal R).spanFinrank :=
        TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one hx0
      have hdimQ : (IsLocalRing.maximalIdeal (R' ⧸ I')).spanFinrank =
          (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank := by
        have hkr := ringKrullDim_eq_of_ringEquiv eQ
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R' ⧸ I'),
          ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)] at hkr
        exact_mod_cast hkr
      have hle' : (IsLocalRing.maximalIdeal (R' ⧸ I')).spanFinrank ≤
          (IsLocalRing.maximalIdeal R').spanFinrank := spanFinrank_maximalIdeal_le_of_quotient I'
      let L' : ModuleCat.{u} (R' ⧸ I') := (ModuleCat.restrictScalars eQ.toRingHom).obj L
      have _ : Projective L' := projective_restrictScalars_of_ringEquiv eQ L
      let c' := (IsLocalRing.maximalIdeal R').spanFinrank -
        (IsLocalRing.maximalIdeal (R' ⧸ I')).spanFinrank
      have hIH : HasProjectiveDimensionLE
          ((ModuleCat.restrictScalars (Ideal.Quotient.mk I')).obj L') c' :=
        ih (IsLocalRing.maximalIdeal R').spanFinrank (by omega) R' rfl I' L'
      have hstep : HasProjectiveDimensionLE
          ((ModuleCat.restrictScalars qx).obj
            ((ModuleCat.restrictScalars (Ideal.Quotient.mk I')).obj L')) (c' + 1) :=
        ModuleCat.hasProjectiveDimensionLE_restrictScalars_quotient hxnzd c' _
      have hc_eq : c' + 1 = (IsLocalRing.maximalIdeal R).spanFinrank -
          (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank := by omega
      let M₁ : ModuleCat.{u} R :=
        (ModuleCat.restrictScalars qx).obj
          ((ModuleCat.restrictScalars (Ideal.Quotient.mk I')).obj L')
      let M₂ : ModuleCat.{u} R := (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj L
      let eLin : M₁ ≃ₗ[R] M₂ :=
        { toFun := id, invFun := id, left_inv _ := rfl, right_inv _ := rfl,
          map_add' _ _ := rfl, map_smul' := fun _ _ ↦ rfl }
      let eMod : M₁ ≅ M₂ := eLin.toModuleIso
      rw [← hc_eq]
      exact hasProjectiveDimensionLT_of_iso eMod (c' + 2)

/-- If `R` is a regular local ring and `I` is an ideal such that `R ⧸ I` is again a regular local
ring, then every projective `R ⧸ I`-module has projective dimension over `R` at most
`dim R - dim (R ⧸ I)`. -/
theorem hasProjectiveDimensionLE_of_isRegularLocalRing_quotient {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (I : Ideal R) [IsRegularLocalRing (R ⧸ I)]
    (L : ModuleCat.{u} (R ⧸ I)) [Projective L] :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj L)
      ((IsLocalRing.maximalIdeal R).spanFinrank -
        (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank) :=
  hasProjectiveDimensionLE_of_isRegularLocalRing_quotient_aux _ R rfl I L

end RegularLocalQuotient

/-! ### 4. Syzygy Shift and Smooth Closed Subschemes of Projective Space -/

section SyzygyShift

/-- The projective space `Proj (Sym_R M)` associated to a finitely generated free module `M` over
a Noetherian ring `R` is locally Noetherian. -/
lemma isLocallyNoetherian_proj_of_basis {R M κ : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Finite κ] (b : Module.Basis κ R M) :
    IsLocallyNoetherian (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) := by
  have _ : Module.Finite R M := Module.Finite.of_basis b
  exact inferInstance

/-- **Syzygy shift on projective space**: if a coherent sheaf `M` on `ℙ = Proj (Sym_R M)` has
sectionwise projective dimension at most `j` on every standard affine chart, then
`H^q(ℙ, M(-k)) = 0` for `k ≫ 0` whenever `q + j < dim ℙ`. -/
theorem exists_subsingleton_cohomology_proj_neg_twist_of_hasProjectiveDimensionLE
    {R M κ : Type u} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Finite κ] [Nontrivial κ] (b : Module.Basis κ R M) :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
    let _ : IsLocallyNoetherian (Proj 𝒜) := isLocallyNoetherian_proj_of_basis b
    ∀ (j : ℕ) (F : (Proj 𝒜).Modules) [F.IsCoherent],
      (∀ i : κ, HasProjectiveDimensionLE
        (ModuleCat.of Γ(Proj 𝒜, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M (b i)))
          Γ(F, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M (b i)))) j) →
      ∀ q : ℕ, q + j + 1 < Nat.card κ →
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
          Subsingleton (Scheme.Modules.Cohomology (F ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) q) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  have _ : IsLocallyNoetherian (Proj 𝒜) := isLocallyNoetherian_proj_of_basis b
  let _ : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  let chart (i : κ) : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M (b i))
  have haff (i : κ) : IsAffineOpen (chart i) :=
    Proj.isAffineOpen_basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M (b i))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b i)) Nat.zero_lt_one
  have hcov : ⨆ i : κ, chart i = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq
  dsimp only
  intro j
  induction j with
  | zero =>
    intro F _ hpd q hq
    have _ : F.IsQuasicoherent := Scheme.Modules.IsCoherent.toIsQuasicoherent F
    have _ : F.IsFiniteType := inferInstance
    let 𝒰 := (Proj 𝒜).openCoverOfIsOpenCover chart hcov
    have hFLF : Scheme.Modules.isFiniteLocallyFree (Proj 𝒜) F := by
      rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰]
      intro i
      let f_i := (haff i).fromSpec
      have _ : IsOpenImmersion f_i := (haff i).isOpenImmersion_fromSpec
      have hproj : Module.Projective Γ(Proj 𝒜, chart i) Γ(F, chart i) := by
        rw [IsProjective.iff_projective]
        exact projective_iff_hasProjectiveDimensionLT_one.mpr (hpd i)
      have hfin : Module.Finite Γ(Proj 𝒜, chart i) Γ(F, chart i) :=
        (Scheme.Modules.isFiniteType_iff_finite_sections F).mp inferInstance (chart i) (haff i)
      have htilde : Scheme.Modules.isFiniteLocallyFree (Spec Γ(Proj 𝒜, chart i))
          (tilde (ModuleCat.of Γ(Proj 𝒜, chart i) Γ(F, chart i))) :=
        (isFiniteLocallyFree_tilde_iff _).mpr ⟨hfin, hproj⟩
      let eΓ : moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor f_i).obj F) ≅
          ModuleCat.of Γ(Proj 𝒜, chart i) Γ(F, chart i) :=
        ((haff i).restrictFromSpecCompModuleSpecΓFunctorIso.app F)
      have _ : ((Scheme.Modules.restrictFunctor f_i).obj F).IsQuasicoherent :=
        Scheme.Modules.isQuasicoherent_restrictFunctor f_i F
      let eSpec : tilde (ModuleCat.of Γ(Proj 𝒜, chart i) Γ(F, chart i)) ≅
          (Scheme.Modules.pullback f_i).obj F :=
        (tilde.functor _).mapIso eΓ.symm ≪≫
          @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ _)
            (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _) ≪≫
          (Scheme.Modules.restrictFunctorIsoPullback f_i).app F
      have hFLF_spec : Scheme.Modules.isFiniteLocallyFree (Spec Γ(Proj 𝒜, chart i))
          ((Scheme.Modules.pullback f_i).obj F) :=
        (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso eSpec htilde
      have hcomp : (haff i).isoSpec.inv ≫ (chart i).ι = f_i := (haff i).isoSpec_inv_ι
      have hcomp' : (haff i).isoSpec.hom ≫ f_i = (chart i).ι := by
        rw [← hcomp, Iso.hom_inv_id_assoc]
      let eChart : (Scheme.Modules.pullback (chart i).ι).obj F ≅
          (Scheme.Modules.pullback (haff i).isoSpec.hom).obj
            ((Scheme.Modules.pullback f_i).obj F) :=
        ((Scheme.Modules.pullbackCongr hcomp').symm.app F) ≪≫
          (Scheme.Modules.pullbackComp (haff i).isoSpec.hom f_i).symm.app F
      exact (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso eChart.symm
        (by
          rw [← FiniteLocallyFreeSheaf.pullback_obj_obj (haff i).isoSpec.hom ⟨_, hFLF_spec⟩]
          exact
            ((FiniteLocallyFreeSheaf.pullback (haff i).isoSpec.hom).obj ⟨_, hFLF_spec⟩).property)
    exact exists_subsingleton_cohomology_proj_neg_twist_of_isFiniteLocallyFree b q (by omega)
      ⟨F, hFLF⟩
  | succ j ih =>
    intro F _ hpd q hq
    have _ : F.IsQuasicoherent := Scheme.Modules.IsCoherent.toIsQuasicoherent F
    have _ : F.IsFiniteType := inferInstance
    obtain ⟨a, r, π, hπ⟩ := exists_epi_biproduct_twistingSheaf b F
    let ℰ : (Proj 𝒜).Modules := ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))
    let K : (Proj 𝒜).Modules := kernel π
    let S : ShortComplex (Proj 𝒜).Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π)
      inferInstance inferInstance
    have hℰ_flf : Scheme.Modules.isFiniteLocallyFree (Proj 𝒜) ℰ := by
      let ℰFLF : FiniteLocallyFreeSheaf (Proj 𝒜) :=
        ⨁ fun _ : Fin r ↦ twistingFLF (R := R) (M := M) (-(a : ℤ))
      exact (Scheme.Modules.isFiniteLocallyFree (Proj 𝒜)).prop_of_iso
        ((Scheme.Modules.isFiniteLocallyFree (Proj 𝒜)).ι.mapBiproduct _) ℰFLF.property
    have _ : ℰ.IsQuasicoherent := isQuasicoherent_of_flf ⟨ℰ, hℰ_flf⟩
    have _ : ℰ.IsLocallyFree := hℰ_flf.1
    have _ : ℰ.IsFinitePresentation := hℰ_flf.2
    have _ : ℰ.IsCoherent := inferInstance
    have _ : K.IsCoherent := inferInstance
    have _ : K.IsQuasicoherent := Scheme.Modules.IsCoherent.toIsQuasicoherent K
    have hpdK (i : κ) : HasProjectiveDimensionLE
        (ModuleCat.of Γ(Proj 𝒜, chart i) Γ(K, chart i)) j := by
      let f_i := (haff i).fromSpec
      have _ : IsOpenImmersion f_i := (haff i).isOpenImmersion_fromSpec
      have _ : Flat f_i := inferInstance
      have hSfi : (S.map (Scheme.Modules.pullback f_i)).ShortExact :=
        f_i.shortExact_map_pullback_of_flat S hS
      have hSres : (S.map (Scheme.Modules.restrictFunctor f_i)).ShortExact :=
        ShortComplex.shortExact_of_iso
          (ShortComplex.isoMk ((Scheme.Modules.restrictFunctorIsoPullback f_i).app _)
            ((Scheme.Modules.restrictFunctorIsoPullback f_i).app _)
            ((Scheme.Modules.restrictFunctorIsoPullback f_i).app _)
            ((Scheme.Modules.restrictFunctorIsoPullback f_i).hom.naturality _).symm
            ((Scheme.Modules.restrictFunctorIsoPullback f_i).hom.naturality _).symm).symm hSfi
      have _ : ((S.map (Scheme.Modules.restrictFunctor f_i)).X₁).IsQuasicoherent :=
        Scheme.Modules.isQuasicoherent_restrictFunctor f_i K
      have _ : ((S.map (Scheme.Modules.restrictFunctor f_i)).X₂).IsQuasicoherent :=
        Scheme.Modules.isQuasicoherent_restrictFunctor f_i ℰ
      have _ : ((S.map (Scheme.Modules.restrictFunctor f_i)).X₃).IsQuasicoherent :=
        Scheme.Modules.isQuasicoherent_restrictFunctor f_i F
      have hSΓ : ((S.map (Scheme.Modules.restrictFunctor f_i)).map moduleSpecΓFunctor).ShortExact :=
        shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hSres
      have hℰ_spec_flf : Scheme.Modules.isFiniteLocallyFree (Spec Γ(Proj 𝒜, chart i))
          ((Scheme.Modules.restrictFunctor f_i).obj ℰ) :=
        (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso
          (((Scheme.Modules.restrictFunctorIsoPullback f_i).app ℰ).symm)
          (by
            rw [← FiniteLocallyFreeSheaf.pullback_obj_obj f_i ⟨ℰ, hℰ_flf⟩]
            exact ((FiniteLocallyFreeSheaf.pullback f_i).obj ⟨ℰ, hℰ_flf⟩).property)
      have hℰ_proj_spec : Module.Projective Γ(Proj 𝒜, chart i)
          (moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor f_i).obj ℰ)) :=
        (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨_, hℰ_spec_flf⟩).2
      have hℰ_proj : Projective
          ((S.map (Scheme.Modules.restrictFunctor f_i)).map moduleSpecΓFunctor).X₂ :=
        @ModuleCat.projective_of_categoryTheory_projective _ _
          (moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor f_i).obj ℰ)) hℰ_proj_spec
      have hF_sec : HasProjectiveDimensionLT
          ((Scheme.Modules.sectionsFunctor (chart i)).obj F) (j + 2) := hpd i
      have hF_pd : HasProjectiveDimensionLT
          ((S.map (Scheme.Modules.restrictFunctor f_i)).map moduleSpecΓFunctor).X₃ (j + 2) :=
        @hasProjectiveDimensionLT_of_iso _ _ _ _ _
          ((haff i).restrictFromSpecCompModuleSpecΓFunctorIso.app F).symm (j + 2) hF_sec
      have hK_pd : HasProjectiveDimensionLT
          ((S.map (Scheme.Modules.restrictFunctor f_i)).map moduleSpecΓFunctor).X₁ (j + 1) :=
        (hSΓ.hasProjectiveDimensionLT_X₃_iff j hℰ_proj).mp hF_pd
      exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _
        ((haff i).restrictFromSpecCompModuleSpecΓFunctorIso.app K) (j + 1) hK_pd
    obtain ⟨k₁, hk₁⟩ := ih K hpdK (q + 1) (by omega)
    refine ⟨max 1 k₁, fun k hk ↦ ?_⟩
    have _ : (Proj.twistingSheaf 𝒜 (-(k : ℤ))).IsLocallyFree :=
      (twistingFLF (R := R) (M := M) (-(k : ℤ))).property.1
    have _ : (Proj.twistingSheaf 𝒜 (-(k : ℤ))).IsFiniteType :=
      let M' : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := Proj.twistingSheaf 𝒜 (-(k : ℤ))
      have _ : M'.IsFinitePresentation := (twistingFLF (R := R) (M := M) (-(k : ℤ))).property.2
      inferInstanceAs M'.IsFiniteType
    have hT := shortExact_map_tensorRight (Proj.twistingSheaf 𝒜 (-(k : ℤ))) hS
    have hEq : Subsingleton
        (Scheme.Modules.Cohomology (ℰ ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) q) :=
      subsingleton_cohomology_biproduct_twistingSheaf_neg_lt b (-(a : ℤ)) r k (by omega)
        (Or.inr (by omega))
    have hKq : Subsingleton
        (Scheme.Modules.Cohomology (K ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) (q + 1)) :=
      hk₁ k (le_trans (le_max_right 1 k₁) hk)
    exact Scheme.Modules.subsingleton_cohomology_X₃ hT q (q + 1) rfl hEq hKq

private lemma isRegularLocalRing_and_spanFinrank_of_smooth_spec {k : Type u} [Field k]
    {A : CommRingCat.{u}} [Algebra k A] {n : ℕ}
    (hSmooth : SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap k A))))
    (𝔪 : MaximalSpectrum A) :
    IsRegularLocalRing (Localization.AtPrime 𝔪.asIdeal) ∧
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪.asIdeal)).spanFinrank = n := by
  let x : Spec A := ⟨𝔪.asIdeal, 𝔪.isMaximal.isPrime⟩
  have hx : IsClosed ({x} : Set (Spec A)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr 𝔪.isMaximal
  have _ : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    SmoothOfRelativeDimension.smooth n _
  have _ : ∀ y : Spec (.of k), IsRegularLocalRing ((Spec (.of k)).presheaf.stalk y) := fun y ↦ by
    have _ : y.asIdeal.IsPrime := y.isPrime
    have _ : IsField (Localization.AtPrime y.asIdeal) := by
      let e : Localization.AtPrime y.asIdeal ≃+* k :=
        (IsLocalization.atUnits k y.asIdeal.primeCompl
          (fun z hz ↦ isUnit_iff_ne_zero.mpr (fun hz0 ↦ hz (hz0 ▸ zero_mem _)))).symm.toRingEquiv
      exact e.toMulEquiv.isField (Field.toIsField k)
    have hst := (Spec.stalkIso (.of k) y).commRingCatIsoToRingEquiv
    have _ : IsRegularLocalRing (Localization.AtPrime y.asIdeal) := inferInstance
    exact IsRegularLocalRing.of_ringEquiv hst.symm
  have hreg_stalk : IsRegularLocalRing ((Spec A).presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) x
  have eStalk : (Spec A).presheaf.stalk x ≃+* Localization.AtPrime 𝔪.asIdeal :=
    (Spec.stalkIso A x).commRingCatIsoToRingEquiv
  have _ : IsRegularLocalRing (Localization.AtPrime 𝔪.asIdeal) :=
    IsRegularLocalRing.of_ringEquiv eStalk
  have hdim_stalk : ringKrullDim ((Spec A).presheaf.stalk x) = n :=
    ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ n).mp hSmooth).2 x hx
  have hdim : ringKrullDim (Localization.AtPrime 𝔪.asIdeal) = n :=
    (ringKrullDim_eq_of_ringEquiv eStalk).symm.trans hdim_stalk
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := Localization.AtPrime 𝔪.asIdeal)] at hdim
  exact ⟨inferInstance, by exact_mod_cast hdim⟩

private lemma smoothOfRelativeDimension_of_isAffineOpen {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (U : X.Opens) (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) :=
      ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
    SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U)))) := by
  dsimp only
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  have _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hover : hU.fromSpec.IsOver (Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.isOver_fromSpec k X ⟨U, hU⟩
  have heq : hU.fromSpec ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
    rw [hover.1, specOverSpec_over]
  rw [← heq]
  have _ : SmoothOfRelativeDimension 0 hU.fromSpec := inferInstance
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0 + d) (hU.fromSpec ≫ (X ↘ Spec (.of k))))

private lemma smoothOfRelativeDimension_proj_fin {k : Type u} [Field k] (n : ℕ) :
    SmoothOfRelativeDimension (n + 1)
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)) ↘
        Spec (.of k)) := by
  let b := Pi.basisFun k (Fin (n + 2))
  let e := projSymmetricAlgebraIsoProjectiveSpace b
  have hover : e.hom.IsOver (Spec (.of k)) := inferInstance
  have heq : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)) ↘
      Spec (.of k) = e.hom ≫ (projectiveSpace k (n + 1) ↘ Spec (.of k)) := hover.1.symm
  rw [heq]
  have _ : SmoothOfRelativeDimension 0 e.hom := inferInstance
  simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + (n + 1))
    (e.hom ≫ (projectiveSpace k (n + 1) ↘ Spec (.of k))))

private lemma hasProjectiveDimensionLE_of_surjective_ringHom {A B : Type u} [CommRing A]
    [CommRing B] [IsNoetherianRing A] (φ : A →+* B) (hφ : Function.Surjective φ)
    {N : Type u} [AddCommGroup N] [Module B N] [Module.Finite B N] [Module.Projective B N]
    (M : ModuleCat.{u} A) (e : M ≃+ N) (he : ∀ (a : A) (m : M), e (a • m) = φ a • e m)
    {m d : ℕ}
    (hreg : ∀ (𝔪 : MaximalSpectrum A), RingHom.ker φ ≤ 𝔪.asIdeal →
      ∀ (𝔫 : MaximalSpectrum B), 𝔫.asIdeal = 𝔪.asIdeal.map φ →
      IsRegularLocalRing (Localization.AtPrime 𝔪.asIdeal) ∧
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪.asIdeal)).spanFinrank = m ∧
      IsRegularLocalRing (Localization.AtPrime 𝔫.asIdeal) ∧
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔫.asIdeal)).spanFinrank = d) :
    HasProjectiveDimensionLE M (m - d) := by
  classical
  have hMfinA : Module.Finite A M := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B) (M := N)
    refine (Module.finite_def (R := A) (M := M)).mpr
      ⟨S.image e.symm, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : e x ∈ Submodule.span B (S : Set N) := by rw [hS]; trivial
    have hmem : e.symm (e x) ∈ Submodule.span A ((S.image e.symm : Finset M) : Set M) := by
      refine Submodule.span_induction
        (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
        (by rw [map_zero]; exact zero_mem _)
        (fun y z _ _ hy hz ↦ by rw [map_add]; exact add_mem hy hz)
        (fun b' y _ hy ↦ ?_) hx
      obtain ⟨a', rfl⟩ := hφ b'
      have hsm : e.symm (φ a' • y) = a' • e.symm y := by
        apply e.injective
        rw [e.apply_symm_apply, he, e.apply_symm_apply]
      rw [hsm]
      exact Submodule.smul_mem _ a' hy
    simpa only [AddEquiv.symm_apply_apply] using hmem
  rw [ModuleCat.hasProjectiveDimensionLE_iff_forall_maximalSpectrum (m - d) M]
  intro 𝔪
  by_cases hI : RingHom.ker φ ≤ 𝔪.asIdeal
  · let 𝔫 : Ideal B := 𝔪.asIdeal.map φ
    have hcomap : 𝔫.comap φ = 𝔪.asIdeal := by
      ext a
      simp only [Ideal.mem_comap, 𝔫]
      constructor
      · intro ha
        rw [Ideal.mem_map_iff_of_surjective φ hφ] at ha
        obtain ⟨a', ha', heq⟩ := ha
        have hsub : a - a' ∈ RingHom.ker φ := by
          rw [RingHom.mem_ker, map_sub, heq, sub_self]
        simpa using add_mem (hI hsub) ha'
      · exact fun ha ↦ Ideal.mem_map_of_mem φ ha
    have h𝔫_max : 𝔫.IsMaximal := by
      have htop : 𝔫 ≠ ⊤ := fun h ↦
        𝔪.isMaximal.ne_top (by rw [← hcomap, h, Ideal.comap_top])
      refine ⟨htop, fun J hJ ↦ ?_⟩
      have hlt : 𝔪.asIdeal < J.comap φ := by
        refine lt_of_le_of_ne (by rw [← hcomap]; exact Ideal.comap_mono hJ.le) fun heq ↦ ?_
        have hJeq : J = 𝔫 := by
          rw [← Ideal.map_comap_of_surjective φ hφ J, ← heq]
        exact hJ.ne' hJeq
      have hcomap_top : J.comap φ = ⊤ :=
        by_contra fun hne ↦ hlt.ne (𝔪.isMaximal.eq_of_le hne hlt.le)
      rw [← Ideal.map_comap_of_surjective φ hφ J, hcomap_top, Ideal.map_top φ]
    let Rloc := Localization.AtPrime 𝔪.asIdeal
    let Sloc := Localization.AtPrime 𝔫
    have hmaps : 𝔪.asIdeal.primeCompl ≤ 𝔫.primeCompl.comap φ := fun a ha hfa ↦
      ha (by rw [← hcomap]; exact hfa)
    let ψ : Rloc →+* Sloc := IsLocalization.map Sloc φ hmaps
    have hψ_surj : Function.Surjective ψ := fun y ↦ by
      obtain ⟨⟨b', t⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔫.primeCompl y
      obtain ⟨a', rfl⟩ := hφ b'
      obtain ⟨s, hs⟩ := hφ t.1
      have hs_mem : s ∈ 𝔪.asIdeal.primeCompl := fun hsm ↦
        t.2 (hs ▸ Ideal.mem_map_of_mem φ hsm)
      refine ⟨IsLocalization.mk' Rloc a' ⟨s, hs_mem⟩, ?_⟩
      rw [IsLocalization.map_mk']
      congr 1
      exact Subtype.ext hs
    let eψ : Rloc ⧸ RingHom.ker ψ ≃+* Sloc := RingHom.quotientKerEquivOfSurjective hψ_surj
    obtain ⟨hregR, hdimR, hregS, hdimS⟩ := hreg 𝔪 hI ⟨𝔫, h𝔫_max⟩ rfl
    have _ : IsRegularLocalRing Sloc := hregS
    have _ : IsRegularLocalRing (Rloc ⧸ RingHom.ker ψ) := .of_ringEquiv eψ.symm
    have hdimQ : (IsLocalRing.maximalIdeal (Rloc ⧸ RingHom.ker ψ)).spanFinrank = d := by
      have hkr := ringKrullDim_eq_of_ringEquiv eψ
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := Rloc ⧸ RingHom.ker ψ),
        ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := Sloc), hdimS] at hkr
      exact_mod_cast hkr
    let L : Type u := LocalizedModule 𝔫.primeCompl N
    have hLprojS : Module.Projective Sloc L :=
      Module.projective_of_isLocalizedModule 𝔫.primeCompl
        (LocalizedModule.mkLinearMap 𝔫.primeCompl N)
    let _ : Module A L := Module.compHom L ((algebraMap B Sloc).comp φ)
    let _ : Module Rloc L := Module.compHom L ψ
    have _ : IsScalarTower A Rloc L :=
      IsScalarTower.of_algebraMap_smul fun a x ↦ by
        change ψ (algebraMap A Rloc a) • x = (algebraMap B Sloc (φ a)) • x
        rw [IsLocalization.map_eq]
    let mkMap : M →ₗ[A] L :=
      { toFun := fun x ↦ LocalizedModule.mk (e x) 1
        map_add' := fun x y ↦ by
          rw [LocalizedModule.mk_add_mk, map_add, one_smul, one_smul, mul_one]
        map_smul' := fun a x ↦ by
          simp only [RingHom.id_apply, he]
          change LocalizedModule.mk (φ a • e x) (1 : 𝔫.primeCompl) =
            (algebraMap B Sloc (φ a)) • (LocalizedModule.mk (e x) (1 : 𝔫.primeCompl) : L)
          rw [algebraMap_smul (R := B) Sloc, LocalizedModule.smul'_mk] }
    have hIsLoc : IsLocalizedModule 𝔪.asIdeal.primeCompl mkMap := by
      refine
        { map_units := fun s ↦ by
            have hu : IsUnit (algebraMap B Sloc (φ s.1)) :=
              IsLocalization.map_units Sloc ⟨φ s.1, show φ s.1 ∈ 𝔫.primeCompl from hmaps s.2⟩
            have hmul1 : algebraMap B Sloc (φ s.1) * (hu.unit⁻¹ : Slocˣ).1 = 1 :=
              calc algebraMap B Sloc (φ s.1) * (hu.unit⁻¹ : Slocˣ).1
                  = (hu.unit : Sloc) * (hu.unit⁻¹ : Slocˣ).1 := by rw [hu.unit_spec]
                _ = 1 := hu.unit.mul_inv
            have hmul2 : (hu.unit⁻¹ : Slocˣ).1 * algebraMap B Sloc (φ s.1) = 1 := by
              rw [mul_comm, hmul1]
            let uEnd : Module.End A L :=
              { toFun := fun x ↦ (hu.unit⁻¹ : Slocˣ).1 • x
                map_add' := fun _ _ ↦ smul_add _ _ _
                map_smul' := fun a x ↦ by
                  change (hu.unit⁻¹ : Slocˣ).1 • ((algebraMap B Sloc (φ a)) • x) =
                    (algebraMap B Sloc (φ a)) • ((hu.unit⁻¹ : Slocˣ).1 • x)
                  rw [smul_smul, smul_smul, mul_comm] }
            refine ⟨⟨Module.toModuleEnd A L s.1, uEnd, ?_, ?_⟩, rfl⟩
            · ext x
              change (algebraMap B Sloc (φ s.1)) • ((hu.unit⁻¹ : Slocˣ).1 • x) = x
              rw [smul_smul, hmul1, one_smul]
            · ext x
              change (hu.unit⁻¹ : Slocˣ).1 • ((algebraMap B Sloc (φ s.1)) • x) = x
              rw [smul_smul, hmul2, one_smul]
          surj := fun x ↦ by
            induction x using LocalizedModule.induction_on with
            | h y t =>
              obtain ⟨s, hs⟩ := hφ t.1
              have hs_mem : s ∈ 𝔪.asIdeal.primeCompl := fun hsm ↦
                t.2 (hs ▸ Ideal.mem_map_of_mem φ hsm)
              refine ⟨⟨e.symm y, ⟨s, hs_mem⟩⟩, ?_⟩
              change (algebraMap B Sloc (φ s)) • LocalizedModule.mk y t =
                LocalizedModule.mk (e (e.symm y)) 1
              rw [e.apply_symm_apply, hs, algebraMap_smul, LocalizedModule.smul'_mk,
                LocalizedModule.mk_eq]
              refine ⟨1, ?_⟩
              simp [Submonoid.smul_def]
          exists_of_eq := fun {m₁ m₂} heq ↦ by
            dsimp only [mkMap, LinearMap.coe_mk, AddHom.coe_mk] at heq
            rw [LocalizedModule.mk_eq] at heq
            obtain ⟨t, ht⟩ := heq
            obtain ⟨s, hs⟩ := hφ t.1
            have hs_mem : s ∈ 𝔪.asIdeal.primeCompl := fun hsm ↦
              t.2 (hs ▸ Ideal.mem_map_of_mem φ hsm)
            refine ⟨⟨s, hs_mem⟩, e.injective ?_⟩
            change e (s • m₁) = e (s • m₂)
            rw [he, he, hs]
            simpa [Submonoid.smul_def] using ht }
    have _ : IsLocalizedModule 𝔪.asIdeal.primeCompl
        (M.localizedModuleMkLinearMap 𝔪.asIdeal.primeCompl) :=
      M.localizedModule_isLocalizedModule 𝔪.asIdeal.primeCompl
    let eLoc : M.localizedModule 𝔪.asIdeal.primeCompl ≅ ModuleCat.of Rloc L :=
      (LinearEquiv.extendScalarsOfIsLocalization 𝔪.asIdeal.primeCompl Rloc
        (IsLocalizedModule.linearEquiv 𝔪.asIdeal.primeCompl
          (M.localizedModuleMkLinearMap 𝔪.asIdeal.primeCompl) mkMap)).toModuleIso
    let LQ : ModuleCat.{u} (Rloc ⧸ RingHom.ker ψ) :=
      (ModuleCat.restrictScalars eψ.toRingHom).obj (ModuleCat.of Sloc L)
    have _ : Projective (ModuleCat.of Sloc L) :=
      (IsProjective.iff_projective _).mp hLprojS
    have _ : Projective LQ := projective_restrictScalars_of_ringEquiv eψ (ModuleCat.of Sloc L)
    have hpdLQ := hasProjectiveDimensionLE_of_isRegularLocalRing_quotient (RingHom.ker ψ) LQ
    rw [hdimR, hdimQ] at hpdLQ
    let M₁ : ModuleCat.{u} Rloc :=
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (RingHom.ker ψ))).obj LQ
    let eLinR : M₁ ≃ₗ[Rloc] ModuleCat.of Rloc L :=
      { toFun := id, invFun := id, left_inv _ := rfl, right_inv _ := rfl,
        map_add' _ _ := rfl, map_smul' := fun _ _ ↦ rfl }
    let eR : M₁ ≅ ModuleCat.of Rloc L := eLinR.toModuleIso
    exact hasProjectiveDimensionLT_of_iso (eR ≪≫ eLoc.symm) (m - d + 1)
  · obtain ⟨s, hs_ker, hs_not_m⟩ := IsConcreteLE.not_le_iff_exists.mp hI
    have hsub : Subsingleton (M.localizedModule 𝔪.asIdeal.primeCompl) := by
      have hloc_sub : Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl M) := by
        refine subsingleton_of_forall_eq 0 fun x ↦ ?_
        induction x using LocalizedModule.induction_on with
        | h y t =>
          rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
          refine ⟨⟨s, hs_not_m⟩, e.injective ?_⟩
          simp only [one_smul, smul_zero, map_zero]
          change e (s • y) = 0
          rw [he, RingHom.mem_ker.mp hs_ker, zero_smul]
      exact (equivShrink _).symm.subsingleton
    have _ : Projective (M.localizedModule 𝔪.asIdeal.primeCompl) := by
      rw [← IsProjective.iff_projective]
      exact Module.Projective.of_lifting_property fun f g _ ↦
        ⟨0, LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    have _ : HasProjectiveDimensionLE (M.localizedModule 𝔪.asIdeal.primeCompl) 0 :=
      projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
    exact hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)

private lemma hasProjectiveDimensionLE_pushforward_sections_of_smooth {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {d n : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (ι : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)))
    [IsClosedImmersion ι]
    (E : FiniteLocallyFreeSheaf X)
    (U : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k))).Opens)
    (hU : IsAffineOpen U) :
    HasProjectiveDimensionLE
      (ModuleCat.of Γ(Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)), U)
        Γ((Scheme.Modules.pushforward ι).obj E.obj, U))
      (n + 1 - d) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)
  let P := Proj 𝒜
  let b := (Pi.basisFun k (Fin (n + 2))).reindex Equiv.ulift.{u}.symm
  have _ : IsLocallyNoetherian P := isLocallyNoetherian_proj_of_basis b
  have _ : SmoothOfRelativeDimension (n + 1) (P ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_proj_fin n
  let A : CommRingCat.{u} := Γ(P, U)
  have _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let V : X.Opens := ι ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage ι
  let B : CommRingCat.{u} := Γ(X, V)
  let φ : A →+* B := (ι.app U).hom
  have hφ_surj : Function.Surjective φ := ι.app_surjective U hU
  let M : ModuleCat.{u} A := ModuleCat.of A Γ((Scheme.Modules.pushforward ι).obj E.obj, U)
  have hE_spec : Scheme.Modules.isFiniteLocallyFree (Spec B)
      ((Scheme.Modules.restrictFunctor hV.fromSpec).obj E.obj) := by
    have _ : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
    exact (Scheme.Modules.isFiniteLocallyFree (Spec B)).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app E.obj).symm
      (by
        rw [← FiniteLocallyFreeSheaf.pullback_obj_obj hV.fromSpec E]
        exact ((FiniteLocallyFreeSheaf.pullback hV.fromSpec).obj E).property)
  obtain ⟨hEfin_spec, hEproj_spec⟩ :=
    FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨_, hE_spec⟩
  let eEV : moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor hV.fromSpec).obj E.obj) ≃ₗ[B]
      Γ(E.obj, V) :=
    (hV.restrictFromSpecCompModuleSpecΓFunctorIso.app E.obj).toLinearEquiv
  have _ : Module.Finite B Γ(E.obj, V) := Module.Finite.equiv eEV
  have _ : Module.Projective B Γ(E.obj, V) := Module.Projective.of_equiv eEV
  refine hasProjectiveDimensionLE_of_surjective_ringHom (N := Γ(E.obj, V)) φ hφ_surj M
    (AddEquiv.refl _) (fun _ _ ↦ rfl) fun 𝔪 _ 𝔫 _ ↦ ?_
  let _ : Algebra k A := ((P.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let _ : Algebra k B := ((X.baseRingToStructurePresheaf k).app (op V)).hom.toAlgebra
  obtain ⟨hregR, hdimR⟩ := isRegularLocalRing_and_spanFinrank_of_smooth_spec (n := n + 1)
    (smoothOfRelativeDimension_of_isAffineOpen (k := k) U hU) 𝔪
  obtain ⟨hregS, hdimS⟩ := isRegularLocalRing_and_spanFinrank_of_smooth_spec (n := d)
    (smoothOfRelativeDimension_of_isAffineOpen (k := k) V hV) 𝔫
  exact ⟨hregR, hdimR, hregS, hdimS⟩

private lemma le_dim_of_nonempty_smooth_closedImmersion {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [Nonempty X] {d n : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (ι : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)))
    [IsClosedImmersion ι] : d ≤ n + 1 := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)
  let P := Proj 𝒜
  have _ : SmoothOfRelativeDimension (n + 1) (P ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_proj_fin n
  have hdimX : topologicalKrullDim X = d :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k))
  have _ : Nonempty P := ⟨ι (Classical.arbitrary X)⟩
  have hdimP : topologicalKrullDim P = n + 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (P ↘ Spec (.of k))
  have hle : topologicalKrullDim X ≤ topologicalKrullDim P :=
    ι.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  rw [hdimX, hdimP] at hle
  exact_mod_cast hle

/-- **Negative-twist vanishing for a smooth closed subscheme of projective space**. -/
theorem exists_subsingleton_cohomology_pushforward_neg_twist_of_smooth {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {d n : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (ι : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)))
    [IsClosedImmersion ι]
    (E : FiniteLocallyFreeSheaf X) :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℕ, q < d →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward ι).obj E.obj ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) q) := by
  classical
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · refine ⟨0, fun k _ q _ ↦ ?_⟩
    have hZero : IsZero ((Scheme.Modules.pushforward ι).obj E.obj) := by
      refine Limits.IsZero.of_iso ?_ (Iso.refl _)
      rw [IsZero.iff_id_eq_zero]
      apply SheafOfModules.hom_ext
      ext U s
      have hEzero : Subsingleton (((Scheme.Modules.pushforward ι).obj E.obj).val.obj U) := by
        let S_E : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨E.obj.presheaf, E.obj.isSheaf⟩
        refine ⟨fun a b ↦ S_E.eq_of_locally_eq' (fun (i : PEmpty.{u + 1}) ↦ PEmpty.elim i)
          (ι ⁻¹ᵁ U.unop) (fun i ↦ PEmpty.elim i) (fun x _ ↦ False.elim (hEmpty.false x)) a b
          (fun i ↦ PEmpty.elim i)⟩
      exact Subsingleton.elim _ _
    have hTenZero : IsZero ((Scheme.Modules.pushforward ι).obj E.obj ⊗
        Proj.twistingSheaf 𝒜 (-(k : ℤ))) :=
      Functor.map_isZero (tensorRight _) hZero
    have e0 : (Scheme.Modules.pushforward ι).obj E.obj ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ)) ≅
        (0 : (Proj 𝒜).Modules) := hTenZero.isoZero
    have h0 : Subsingleton (Scheme.Modules.Cohomology (0 : (Proj 𝒜).Modules) q) := by
      have hZ : IsZero ((Scheme.Modules.cohomologyFunctor (Proj 𝒜) q).obj
          (0 : (Proj 𝒜).Modules)) :=
        Functor.map_isZero (Scheme.Modules.cohomologyFunctor (Proj 𝒜) q)
          (isZero_zero (Proj 𝒜).Modules)
      exact AddCommGrpCat.isZero_iff_subsingleton.mp hZ
    exact (subsingleton_cohomology_congr e0 q).mpr h0
  · have hdle : d ≤ n + 1 := le_dim_of_nonempty_smooth_closedImmersion ι
    let b := (Pi.basisFun k (Fin (n + 2))).reindex Equiv.ulift.{u}.symm
    have _ : IsLocallyNoetherian (Proj 𝒜) := isLocallyNoetherian_proj_of_basis b
    have _ : IsLocallyNoetherian X :=
      let _ : LocallyOfFiniteType (X ↘ Spec (.of k)) :=
        let _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d _
        inferInstance
      LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    have _ : E.obj.IsCoherent := inferInstance
    have _ : ((Scheme.Modules.pushforward ι).obj E.obj).IsCoherent := inferInstance
    have hpd (i : ULift.{u} (Fin (n + 2))) :
        HasProjectiveDimensionLE
          (ModuleCat.of Γ(Proj 𝒜, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι k _ (b i)))
            Γ((Scheme.Modules.pushforward ι).obj E.obj,
              Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι k _ (b i))))
          (n + 1 - d) :=
      hasProjectiveDimensionLE_pushforward_sections_of_smooth ι E _
        (Proj.isAffineOpen_basicOpen 𝒜 _
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ (b i)) Nat.zero_lt_one)
    have hcard : Nat.card (ULift.{u} (Fin (n + 2))) = n + 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin]
    have hq_all (q : Fin d) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pushforward ι).obj E.obj ⊗ Proj.twistingSheaf 𝒜 (-(k : ℤ))) q.1) :=
      exists_subsingleton_cohomology_proj_neg_twist_of_hasProjectiveDimensionLE b (n + 1 - d)
        ((Scheme.Modules.pushforward ι).obj E.obj) hpd q.1 (by omega)
    choose kQ hkQ using hq_all
    refine ⟨Finset.univ.sup kQ, fun k hk q hq ↦ ?_⟩
    exact hkQ ⟨q, hq⟩ k
      (le_trans (Finset.le_sup (f := kQ) (Finset.mem_univ (⟨q, hq⟩ : Fin d))) hk)

end SyzygyShift

/-! ### 5. Negative-Twist Serre Vanishing for Smooth Projective Schemes -/

section SmoothProjective

/-- **Negative-twist Serre vanishing** (under standard Lean axioms): for a field `k`, a smooth
projective `k`-scheme
`X` of relative dimension `d`, a finite locally free `𝒪_X`-module `E`, and an ample invertible
sheaf `L` on `X`, there exists `m₀ : ℕ` such that `H^q(X, E ⊗ (L^∨)^{⊗ m}) = 0` for all `m ≥ m₀`
and all `q < d`. -/
theorem exists_subsingleton_cohomology_tensor_dual_npow_of_smoothProjective
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (E : FiniteLocallyFreeSheaf X) (L : InvertibleSheaf X) (hL : L.IsAmple) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, q < d →
      Subsingleton (Scheme.Modules.Cohomology (E.obj ⊗ (L.dual.npow m).obj) q) := by
  classical
  have _ : IsProper (X ↘ Spec (.of k)) := inferInstance
  have _ : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstance
  obtain ⟨e, hePos, heVeryAmple⟩ :=
    InvertibleSheaf.IsAmple.exists_forall_ge_npow_isVeryAmple k hL
  have hLe : (L.npow e).IsVeryAmple k := heVeryAmple e le_rfl
  obtain ⟨n, ι, hιClosed, hιOver, ⟨hιIso⟩⟩ :=
    exists_closedImmersion_proj_pullback_twistingOne k (L.npow e) hLe
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)
  let b := (Pi.basisFun k (Fin (n + 2))).reindex Equiv.ulift.{u}.symm
  have hrem (r : Fin e) : ∃ k₀ : ℕ, ∀ t : ℕ, k₀ ≤ t → ∀ q : ℕ, q < d →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward ι).obj (E.obj ⊗ (L.dual.npow r.1).obj) ⊗
          Proj.twistingSheaf 𝒜 (-(t : ℤ))) q) := by
    let Er : FiniteLocallyFreeSheaf X :=
      ⟨E.obj ⊗ (L.dual.npow r.1).obj,
        ObjectProperty.prop_tensor E.property
          ((InvertibleSheaf.toFiniteLocallyFree X).obj (L.dual.npow r.1)).property⟩
    exact exists_subsingleton_cohomology_pushforward_neg_twist_of_smooth ι Er
  choose kR hkR using hrem
  let kMax : ℕ := Finset.univ.sup kR
  refine ⟨e * kMax, fun m hm q hq ↦ ?_⟩
  let t : ℕ := m / e
  let r : Fin e := ⟨m % e, Nat.mod_lt m hePos⟩
  have ht_ge : kR r ≤ t :=
    (Finset.le_sup (f := kR) (Finset.mem_univ r)).trans (Nat.le_div_iff_mul_le hePos |>.mpr
      (by rwa [mul_comm]))
  have hm_eq : r.1 + e * t = m := by
    change m % e + e * (m / e) = m
    rw [add_comm]; exact Nat.div_add_mod m e
  let O1 : InvertibleSheaf (Proj 𝒜) := twistingInv 1
  let Omt : InvertibleSheaf (Proj 𝒜) := twistingInv (-(t : ℤ))
  have hOmt_mk : LineBundleClass.mk Omt = (LineBundleClass.mk O1)⁻¹ ^ t := by
    have h := Proj.lineBundleClass_twistingSheaf_eq_zpow
      (fun i : ULift.{u} (Fin (n + 2)) ↦ _root_.SymmetricAlgebra.ι k _ (b i))
      (fun i ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ (b i))
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k _ b b.span_eq) (-(t : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow] at h; exact h
  have hpull_mk : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj Omt) =
      LineBundleClass.mk (L.dual.npow (e * t)) := by
    rw [← LineBundleClass.pullback_mk, hOmt_mk, ← LineBundleClass.pullbackHom_apply, map_pow,
      map_inv, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
    have hO1_eq : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj O1) =
        LineBundleClass.mk (L.npow e) := by
      rw [LineBundleClass.mk_eq_mk_iff]
      exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj ι O1) ≪≫ hιIso.symm⟩
    have hdual_mk : LineBundleClass.mk L.dual = (LineBundleClass.mk L)⁻¹ :=
      (LineBundleClass.inv_mk L).symm
    rw [hO1_eq, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, hdual_mk, ← inv_pow, ← pow_mul,
      inv_pow, mul_comm]
  have hmk_tot : LineBundleClass.mk
      (InvertibleSheaf.tensorProduct (L.dual.npow r.1) ((InvertibleSheaf.pullback ι).obj Omt)) =
      LineBundleClass.mk (L.dual.npow m) := by
    rw [LineBundleClass.mk_tensorProduct, hpull_mk, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_add, hm_eq]
  obtain ⟨eLine⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_tot
  let eLine' : (L.dual.npow r.1).obj ⊗ ((InvertibleSheaf.pullback ι).obj Omt).obj ≅
      (L.dual.npow m).obj :=
    (InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eLine
  let OmtFLF : FiniteLocallyFreeSheaf (Proj 𝒜) :=
    (InvertibleSheaf.toFiniteLocallyFree (Proj 𝒜)).obj Omt
  let ePullObj : ((FiniteLocallyFreeSheaf.pullback ι).obj OmtFLF).obj ≅
      ((InvertibleSheaf.pullback ι).obj Omt).obj :=
    eqToIso (by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]; rfl)
  have hproj : ((Scheme.Modules.pushforward ι).obj (E.obj ⊗ (L.dual.npow r.1).obj) ⊗
      Proj.twistingSheaf 𝒜 (-(t : ℤ))) ≅
      (Scheme.Modules.pushforward ι).obj (E.obj ⊗ (L.dual.npow m).obj) :=
    (β_ ((Scheme.Modules.pushforward ι).obj (E.obj ⊗ (L.dual.npow r.1).obj)) OmtFLF.obj) ≪≫
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso ι OmtFLF).app
      (E.obj ⊗ (L.dual.npow r.1).obj) ≪≫
    (Scheme.Modules.pushforward ι).mapIso
      (whiskerRightIso ePullObj (E.obj ⊗ (L.dual.npow r.1).obj) ≪≫
        (β_ ((InvertibleSheaf.pullback ι).obj Omt).obj (E.obj ⊗ (L.dual.npow r.1).obj)) ≪≫
        (α_ E.obj (L.dual.npow r.1).obj ((InvertibleSheaf.pullback ι).obj Omt).obj) ≪≫
        whiskerLeftIso E.obj eLine')
  have _ : Subsingleton
      (Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward ι).obj (E.obj ⊗ (L.dual.npow m).obj)) q) :=
    (subsingleton_cohomology_congr hproj q).mp (hkR r t ht_ge q hq)
  exact (ι.cohomologyPushforwardBaseLinearEquiv k
    (E.obj ⊗ (L.dual.npow m).obj) q).symm.toEquiv.subsingleton

end SmoothProjective

end

end AlgebraicGeometry.Cohomology.ProjectiveDuality
