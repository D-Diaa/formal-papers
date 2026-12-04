module

public import PaperLib.AlgebraicGeometry.Cohomology.ChowReduction
public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Presheaf

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Topology.NoetherianSpace
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Proof of Grothendieck's Proper Finiteness Theorem

This module completes the proof of Grothendieck's proper cohomology finiteness theorem over a
Noetherian affine base (`moduleFinite_cohomology_of_isProper_spec`) together with the affine
sheafification-to-`tilde` comparison (`isoTildeSheafificationOfIsLocalizedModule`) needed to deduce
`AlgebraicGeometry.Scheme.Hom.isCoherent_higherDirectImage_of_isProper`:

1. **Restriction, closed-immersion, and twisting-section helpers**:
   - The pullback–pushforward unit `M ⟶ f_* f^* M` restricts to an isomorphism over any open
     `V ⊆ Y` where `f ∣_ V` is an isomorphism (`isIso_restrict_unit_of_isIso_restrict`).
   - Along a closed immersion `i : Z ⟶ X`, the unit `M ⟶ i_* i^* M` is an epimorphism whose
     kernel on affine opens lies inside `i.ker(U) • Γ(M, U)`.
   - Multiplication by a coordinate power `x_k^d` defines a global section morphism
     `𝒪_{ℙ^{N+1}_R} ⟶ 𝒪(d)` restricting to an isomorphism on the standard chart
     `D₊(x_k)`.
2. **Integral proper induction step via Chow's lemma**: combining
   `exists_chow_cover_of_isIntegral_isProper`, `exists_serre_vanishing_preimage_affineOpen`,
   `cohomologyPushforwardBaseLinearEquivOfAcyclic`, and
   `moduleFinite_cohomology_of_isProjectiveOver` reduces `H^q(X, M)` on an integral proper
   `R`-scheme to coherent sheaves supported on proper closed subsets.
3. **Noetherian induction on closed subsets**: descending induction on `Closeds X` via
   `WellFoundedLT`, reducing first to the reduced closed subscheme `V(I)` via the finite
   `I`-adic filtration `M_{k+1} = ker(M_k ⟶ i_* i^* M_k)` and then splitting into the integral and
   reducible cases.
4. **Affine localization-to-`tilde` comparison**: any presheaf of `𝒪_{Spec R}`-modules whose
   restrictions to basic opens `D(f)` are localizations at `.powers f` has sheafification
   isomorphic to `tilde (P(⊤))`.

## Main declarations

* `AlgebraicGeometry.ProperFiniteness.moduleFinite_cohomology_of_isProper_spec`:
  pure-proof under standard Lean axioms that `H^q(X, M)` is a finitely generated `R`-module for
  every coherent
  `𝒪_X`-module `M` on a proper scheme `X ⟶ Spec R` over a Noetherian ring `R`.
* `AlgebraicGeometry.ProperFiniteness.isoTildeSheafificationOfIsLocalizedModule`:
  sheafification-to-`tilde` isomorphism for presheaves of `𝒪_{Spec R}`-modules whose
  restrictions to basic opens `D(g)` are localizations at `.powers g`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.ProperFiniteness

open PaperLib.AlgebraicGeometry.ProperFiniteness

noncomputable section

/-! ### Section 1 — Adjunction Unit, Closed-Immersion Filtration, and `𝒪(d)` Section Helpers -/

section Helpers

private lemma isZero_of_forall_subsingleton_stalk {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ x : X, Subsingleton (M.presheaf.stalk x)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  change s = 0
  refine TopCat.Presheaf.section_ext
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) U s 0 fun x _ ↦ ?_
  have : Subsingleton (M.presheaf.stalk x) := h x
  exact Subsingleton.elim _ _

private lemma subsingleton_stalk_of_isZero_restrict {X : Scheme.{u}} {M : X.Modules}
    {V : X.Opens} (hV : IsZero (M.restrict V.ι)) {x : X} (hx : x ∈ V) :
    Subsingleton (M.presheaf.stalk x) := by
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq t
  let W : X.Opens := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hx⟩
  have hWle : W ≤ V := inf_le_right
  have hWeq : V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hWle
  let sW : Γ(M, W) := M.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op s
  have hsW : sW = 0 := by
    let e := M.restrictAppIso V.ι (V.ι ⁻¹ᵁ W)
    let eEq := M.presheaf.mapIso (eqToIso hWeq).op
    have hid0 : (𝟙 (M.restrict V.ι) : M.restrict V.ι ⟶ M.restrict V.ι) = 0 :=
      hV.eq_of_src _ _
    have h0 : ∀ z : Γ(M.restrict V.ι, V.ι ⁻¹ᵁ W), z = 0 := fun z ↦ by
      have hz := ConcreteCategory.congr_hom
        (congrArg (fun η ↦ Scheme.Modules.Hom.app η (V.ι ⁻¹ᵁ W)) hid0) z
      exact hz
    have h1 : e.inv (eEq.hom sW) = 0 := h0 _
    have h2 : eEq.hom sW = 0 := by
      have := congrArg e.hom h1
      rw [Iso.inv_hom_id_apply, map_zero] at this
      exact this
    have h3 := congrArg eEq.inv h2
    rw [Iso.hom_inv_id_apply, map_zero] at h3
    exact h3
  have hgerm : M.presheaf.germ U x hxU s = M.presheaf.germ W x hxW sW := by
    exact (TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE inf_le_left) x hxW s).symm
  rw [hgerm, hsW, map_zero]

private lemma subsingleton_stalk_pushforward_of_notMem_image {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (N : Z.Modules) {Z' : Closeds Z}
    (hN : ∀ y : Z, y ∉ (Z' : Set Z) → Subsingleton (N.presheaf.stalk y))
    {x : X} (hx : x ∉ i '' (Z' : Set Z)) :
    Subsingleton (((Scheme.Modules.pushforward i).obj N).presheaf.stalk x) := by
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  obtain ⟨U, hxU, s, rfl⟩ := ((Scheme.Modules.pushforward i).obj N).presheaf.exists_germ_eq t
  let W : X.Opens := ⟨(i '' (Z' : Set Z))ᶜ,
    (i.isClosedEmbedding.isClosedMap _ Z'.isClosed).isOpen_compl⟩
  have hxW : x ∈ W := hx
  let UW : X.Opens := U ⊓ W
  have hxUW : x ∈ UW := ⟨hxU, hxW⟩
  let s' : Γ((Scheme.Modules.pushforward i).obj N, UW) :=
    ((Scheme.Modules.pushforward i).obj N).presheaf.map (homOfLE (inf_le_left : UW ≤ U)).op s
  have hs' : s' = 0 := by
    refine TopCat.Presheaf.section_ext
      (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Z) (i ⁻¹ᵁ UW) s' 0
      fun y hy ↦ ?_
    have hyZ' : y ∉ (Z' : Set Z) := fun hy' ↦ hy.2 ⟨y, hy', rfl⟩
    have : Subsingleton (N.presheaf.stalk y) := hN y hyZ'
    exact Subsingleton.elim _ _
  have hgerm := (TopCat.Presheaf.germ_res_apply ((Scheme.Modules.pushforward i).obj N).presheaf
    (homOfLE (inf_le_left : UW ≤ U)) x hxUW s).symm
  rw [hgerm]
  exact (congrArg _ hs').trans (map_zero _)

private lemma isIso_unit_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (N : Y.Modules) [N.IsQuasicoherent] :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) := by
  have : IsClosedImmersion f := inferInstance
  refine Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator f N fun U r hr ↦ ?_
  have hr0 : (f.app U.1).hom r = 0 := RingHom.mem_ker.mp (f.ideal_ker_le U hr)
  have : IsIso (f.app U.1) := f.isIso_app U.1 fun x _ ↦
    ⟨(inv f) x, (Scheme.Hom.comp_apply (inv f) f x).symm.trans
      (congrArg (fun φ : Y ⟶ Y ↦ φ x) (IsIso.inv_hom_id f))⟩
  have hr_eq : r = 0 :=
    (ConcreteCategory.bijective_of_isIso (f.app U.1)).1 (hr0.trans (map_zero _).symm)
  rw [hr_eq]
  exact Submodule.zero_mem _

private lemma isIso_restrict_unit_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (V : Y.Opens) [IsIso (f ∣_ V)]
    (M : Y.Modules) [M.IsQuasicoherent] :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)) := by
  rw [NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback V.ι)]
  let H : IsPullback (f ⁻¹ᵁ V).ι (f ∣_ V) f V.ι := (isPullback_morphismRestrict f V).flip
  have : Flat V.ι := inferInstance
  have : ((Scheme.Modules.pullback f).obj M).IsQuasicoherent := inferInstance
  have : ((Scheme.Modules.pullback V.ι).obj M).IsQuasicoherent := inferInstance
  have : IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app
      ((Scheme.Modules.pullback f).obj M)) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app H ((Scheme.Modules.pullback f).obj M)
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ V)).unit.app
      ((Scheme.Modules.pullback V.ι).obj M)) :=
    isIso_unit_of_isIso (f ∣_ V) ((Scheme.Modules.pullback V.ι).obj M)
  have hcomp : IsIso ((Scheme.Modules.pullback V.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
      (Scheme.Modules.pushforwardBaseChange H.toCommSq).app
        ((Scheme.Modules.pullback f).obj M)) := by
    rw [Scheme.Modules.pullback_map_unit_comp_pushforwardBaseChange_app H.toCommSq M]
    exact inferInstance
  exact IsIso.of_isIso_comp_right _
    ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app ((Scheme.Modules.pullback f).obj M))

private lemma isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    {V U₀ : Y.Opens} (hVU₀ : V ≤ U₀) [IsIso (f ∣_ U₀)] : IsIso (f ∣_ V) := by
  have hpre : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U₀ := (Opens.map f.base).monotone hVU₀
  let e := asIso (f ∣_ U₀)
  have hrange : Set.range (Y.homOfLE hVU₀ ≫ e.inv) ⊆
      Set.range (X.homOfLE hpre) := by
    rintro _ ⟨v, rfl⟩
    let w : (f ⁻¹ᵁ U₀).toScheme := e.inv (Y.homOfLE hVU₀ v)
    have hfw : (f ∣_ U₀) w = Y.homOfLE hVU₀ v := by
      have h := congrArg
        (fun φ : U₀.toScheme ⟶ U₀.toScheme ↦ φ (Y.homOfLE hVU₀ v)) e.inv_hom_id
      rw [Scheme.Hom.comp_apply] at h
      exact h
    have hmem : (f ⁻¹ᵁ U₀).ι w ∈ f ⁻¹ᵁ V := by
      change f ((f ⁻¹ᵁ U₀).ι w) ∈ V
      have hcomm := congrArg (fun φ ↦ φ w) (morphismRestrict_ι f U₀)
      simp only [Scheme.Hom.comp_apply] at hcomm
      rw [← hcomm, hfw]
      have hcomm' := congrArg (fun φ ↦ φ v) (Y.homOfLE_ι hVU₀)
      simp only [Scheme.Hom.comp_apply] at hcomm'
      rw [hcomm']
      exact v.2
    refine ⟨⟨((f ⁻¹ᵁ U₀).ι w), hmem⟩, ?_⟩
    apply Subtype.ext
    have hl := congrArg (fun φ ↦ φ ⟨(f ⁻¹ᵁ U₀).ι w, hmem⟩) (X.homOfLE_ι hpre)
    exact hl.trans (by rw [Scheme.Hom.comp_apply]; rfl)
  let g : V.toScheme ⟶ (f ⁻¹ᵁ V).toScheme :=
    IsOpenImmersion.lift (X.homOfLE hpre) (Y.homOfLE hVU₀ ≫ e.inv) hrange
  have hg_fac : g ≫ X.homOfLE hpre = Y.homOfLE hVU₀ ≫ e.inv :=
    IsOpenImmersion.lift_fac _ _ _
  have hcomm_res : X.homOfLE hpre ≫ (f ∣_ U₀) = (f ∣_ V) ≫ Y.homOfLE hVU₀ := by
    rw [← cancel_mono U₀.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      Y.homOfLE_ι, morphismRestrict_ι, ← Category.assoc, X.homOfLE_ι]
  refine ⟨⟨g, ?_, ?_⟩⟩
  · rw [← cancel_mono (X.homOfLE hpre), Category.assoc, hg_fac, ← Category.assoc,
      ← hcomm_res, Category.assoc, show (f ∣_ U₀) ≫ e.inv = 𝟙 _ from e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (Y.homOfLE hVU₀), Category.assoc, ← hcomm_res, ← Category.assoc,
      hg_fac, Category.assoc, show e.inv ≫ (f ∣_ U₀) = 𝟙 _ from e.inv_hom_id,
      Category.comp_id, Category.id_comp]

private lemma epi_unit_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) := by
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦ ?_
  have hV := hU.preimage i
  let : Algebra Γ(X, U) Γ(Z, i ⁻¹ᵁ U) := (i.app U).hom.toAlgebra
  have hsurj : Function.Surjective (TensorProduct.mk Γ(X, U) Γ(Z, i ⁻¹ᵁ U) Γ(M, U) 1) :=
    TensorProduct.mk_surjective Γ(X, U) Γ(M, U) Γ(Z, i ⁻¹ᵁ U) (i.app_surjective U hU)
  let e := i.pullbackSectionsEquiv M hU hV
  have hkey : e.symm ∘ i.pullbackSections M U =
      TensorProduct.mk Γ(X, U) Γ(Z, i ⁻¹ᵁ U) Γ(M, U) 1 :=
    funext fun s ↦ i.pullbackSectionsEquiv_symm_pullbackSections M hU hV s
  rw [← hkey] at hsurj
  have hp : Function.Surjective (i.pullbackSections M U) := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (e.symm y)
    exact ⟨x, e.symm.injective hx⟩
  rwa [show ⇑(i.pullbackSections M U) = _ from funext (i.pullbackSections_apply M U)] at hp

private lemma mem_ker_ideal_smul_top_of_unit_app_eq_zero {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens)
    (s : Γ(M, U))
    (hs : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U.1 s = 0) :
    s ∈ (i.ker.ideal U) • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
  have hU : IsAffineOpen U.1 := U.2
  have hV := hU.preimage i
  let : Algebra Γ(X, U.1) Γ(Z, i ⁻¹ᵁ U.1) := (i.app U.1).hom.toAlgebra
  let e := i.pullbackSectionsEquiv M hU hV
  have h1 : (1 : Γ(Z, i ⁻¹ᵁ U.1)) ⊗ₜ[Γ(X, U.1)] s = 0 := by
    have hps : i.pullbackSections M U.1 s = 0 := by
      rw [i.pullbackSections_apply]
      exact hs
    have := i.pullbackSectionsEquiv_symm_pullbackSections M hU hV s
    rw [hps, map_zero] at this
    exact this.symm
  let I := RingHom.ker (Algebra.ofId Γ(X, U.1) Γ(Z, i ⁻¹ᵁ U.1))
  let e₀ := (Ideal.quotientKerAlgEquivOfSurjective
    (f := Algebra.ofId Γ(X, U.1) Γ(Z, i ⁻¹ᵁ U.1)) (i.app_surjective U.1 hU)).symm
  let ψ : Γ(Z, i ⁻¹ᵁ U.1) ⊗[Γ(X, U.1)] Γ(M, U.1) →ₗ[Γ(X, U.1)]
      Γ(M, U.1) ⧸ (I • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1))) :=
    (TensorProduct.quotTensorEquivQuotSMul Γ(M, U.1) I).toLinearMap ∘ₗ
      e₀.toLinearEquiv.toLinearMap.rTensor Γ(M, U.1)
  have hψ : ψ ((1 : Γ(Z, i ⁻¹ᵁ U.1)) ⊗ₜ[Γ(X, U.1)] s) =
      Submodule.Quotient.mk s := by
    change TensorProduct.quotTensorEquivQuotSMul Γ(M, U.1) I
      (e₀ 1 ⊗ₜ[Γ(X, U.1)] s) = Submodule.Quotient.mk s
    rw [map_one, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  rw [h1, map_zero] at hψ
  have hmem : s ∈ I • (⊤ : Submodule Γ(X, U.1) Γ(M, U.1)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hψ.symm
  rw [show i.ker.ideal U = I from by rw [i.ker_apply U]; rfl]
  exact hmem

private def homUnitToTwistingSheafPow {R : Type u} [CommRing R] (N : ℕ)
    (k : Fin (N + 2)) (d : ℕ) :
    𝟙_ (projSpace R N).Modules ⟶ Proj.twistingSheaf (symGraded R N) (d : ℤ) :=
  let s₀ : Γ(Proj.twistingSheaf (symGraded R N) (d : ℤ), ⊤) :=
    Proj.toTwistingSheaf (symGraded R N) (rfl : (d : ℤ) = (d : ℤ)) ⊤
      ⟨coord R N k ^ d, by simpa using SetLike.pow_mem_graded d (coord_mem R N k)⟩
  (Proj.twistingSheaf (symGraded R N) (d : ℤ)).unitHomEquivTop.symm s₀

private lemma isIso_restrict_homUnitToTwistingSheafPow {R : Type u} [CommRing R] (N : ℕ)
    (k : Fin (N + 2)) (d : ℕ) :
    IsIso ((Scheme.Modules.restrictFunctor (chartOpen R N k).ι).map
      (homUnitToTwistingSheafPow (R := R) N k d)) := by
  refine Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app _ _ fun V hV ↦ ?_
  let s₀ : Γ(Proj.twistingSheaf (symGraded R N) (d : ℤ), ⊤) :=
    Proj.toTwistingSheaf (symGraded R N) (rfl : (d : ℤ) = (d : ℤ)) ⊤
      ⟨coord R N k ^ d, by simpa using SetLike.pow_mem_graded d (coord_mem R N k)⟩
  have hsV : (Proj.twistingSheaf (symGraded R N) (d : ℤ)).presheaf.map V.leTop.op s₀ =
      Proj.twistingSheaf.chartGenerator (d : ℤ) (coord R N k) (coord_mem R N k) V hV := by
    apply Proj.twistingSheaf.ext
    intro x
    erw [Proj.twistingSheaf.res_apply, Proj.toTwistingSheaf_apply_apply,
      Proj.twistingSheaf.chartGenerator_apply]
    have hpos : ((d : ℤ)).toNat = d := Int.toNat_natCast d
    have hneg : (-(d : ℤ)).toNat = 0 := by omega
    simp only [hpos, hneg, pow_zero]
    rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  have hfun : ⇑((homUnitToTwistingSheafPow (R := R) N k d).app V) =
      ⇑(Proj.twistingSheaf.chartSectionsLinearEquiv (d : ℤ) (coord R N k) (coord_mem R N k)
        V hV) := by
    funext a
    let r : Γ(projSpace R N, V) := a
    have h1 := Scheme.Modules.unitHomEquivTop_symm_val_app
      (Proj.twistingSheaf (symGraded R N) (d : ℤ)) s₀ V r
    have h2 : Proj.twistingSheaf.chartSectionsLinearEquiv (d : ℤ) (coord R N k)
        (coord_mem R N k) V hV r =
        r • Proj.twistingSheaf.chartGenerator (d : ℤ) (coord R N k) (coord_mem R N k) V hV :=
      Proj.twistingSheaf.chartSectionsLinearEquiv_apply (d : ℤ) (coord R N k)
        (coord_mem R N k) V hV r
    exact (h1.trans (by rw [hsV])).trans h2.symm
  rw [hfun]
  exact (Proj.twistingSheaf.chartSectionsLinearEquiv (d : ℤ) (coord R N k) (coord_mem R N k)
    V hV).bijective

end Helpers

/-! ### Section 2 — Integral Proper Step via Chow's Lemma -/

section IntegralProperStep

private lemma exists_finite_affineCover_ulift {X : Scheme.{u}} [CompactSpace X] :
    ∃ (a : ℕ) (U : ULift.{u} (Fin (a + 1)) → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ ⨆ i, U i = ⊤ := by
  have hopen : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := by
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hopen
  by_cases hne : t.Nonempty
  · have hpos : 0 < t.card := Finset.card_pos.mpr hne
    let a : ℕ := t.card - 1
    have hcard : t.card = a + 1 := (Nat.sub_add_cancel hpos).symm
    let e : Fin (a + 1) ≃ t := (Finset.equivFinOfCardEq hcard).symm
    refine ⟨a, fun i ↦ (e i.down).1.1, fun i ↦ (e i.down).1.2, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨ULift.up (e.symm ⟨U, hUt⟩), by simpa using hxU⟩
  · have ht_empty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hX_empty : IsEmpty X := ⟨fun x ↦ by
      have := ht (Set.mem_univ x)
      simp [ht_empty] at this⟩
    refine ⟨0, fun _ ↦ ⊥, fun _ ↦ isAffineOpen_bot X, ?_⟩
    rw [eq_top_iff]
    intro x _
    exact hX_empty.elim x

private lemma isZero_restrict_kernel_of_isIso_restrict {X : Scheme.{u}} {M N : X.Modules}
    (α : M ⟶ N) (V : X.Opens) [IsIso ((Scheme.Modules.restrictFunctor V.ι).map α)] :
    IsZero ((kernel α).restrict V.ι) := by
  let F := Scheme.Modules.restrictFunctor V.ι
  have hzero : F.map (kernel.ι α) = 0 := by
    rw [← cancel_mono (F.map α), zero_comp, ← F.map_comp, kernel.condition, F.map_zero]
  have : Mono (F.map (kernel.ι α)) :=
    Limits.mono_of_isLimit_fork (KernelFork.mapIsLimit _ (kernelIsKernel α) F)
  exact IsZero.of_mono_eq_zero (F.map (kernel.ι α)) hzero

private lemma isZero_restrict_cokernel_of_isIso_restrict {X : Scheme.{u}} {M N : X.Modules}
    (α : M ⟶ N) (V : X.Opens) [IsIso ((Scheme.Modules.restrictFunctor V.ι).map α)] :
    IsZero ((cokernel α).restrict V.ι) := by
  let F := Scheme.Modules.restrictFunctor V.ι
  have hzero : F.map (cokernel.π α) = 0 := by
    rw [← cancel_epi (F.map α), comp_zero, ← F.map_comp, cokernel.condition, F.map_zero]
  have : Epi (F.map (cokernel.π α)) :=
    Limits.epi_of_isColimit_cofork (CokernelCofork.mapIsColimit _ (cokernelIsCokernel α) F)
  exact IsZero.of_epi_eq_zero (F.map (cokernel.π α)) hzero

private lemma isIso_restrict_pullback_homUnitToTwistingSheafPow
    {R : Type u} [CommRing R] {N d : ℕ} (k : Fin (N + 2))
    {X' : Scheme.{u}} (ι' : X' ⟶ projSpace R N) (W : X'.Opens)
    (hW : W ≤ ι' ⁻¹ᵁ chartOpen R N k) :
    IsIso ((Scheme.Modules.restrictFunctor W.ι).map
      ((Scheme.Modules.pullbackObjUnitIso ι').inv ≫
        (Scheme.Modules.pullback ι').map (homUnitToTwistingSheafPow (R := R) N k d))) := by
  let s_coord := homUnitToTwistingSheafPow (R := R) N k d
  rw [NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback W.ι)]
  have hrange : Set.range (W.ι ≫ ι') ⊆ Set.range (chartOpen R N k).ι := by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨ι' (W.ι w), hW w.2⟩, by simp⟩
  let h : W.toScheme ⟶ (chartOpen R N k).toScheme :=
    IsOpenImmersion.lift (chartOpen R N k).ι (W.ι ≫ ι') hrange
  have hh : h ≫ (chartOpen R N k).ι = W.ι ≫ ι' := IsOpenImmersion.lift_fac _ _ _
  have : IsIso ((Scheme.Modules.pullback (chartOpen R N k).ι).map s_coord) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (chartOpen R N k).ι)
      s_coord).mp (isIso_restrict_homUnitToTwistingSheafPow N k d)
  have hpb1 : IsIso ((Scheme.Modules.pullback (h ≫ (chartOpen R N k).ι)).map s_coord) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp h (chartOpen R N k).ι) s_coord).mp
      (show IsIso ((Scheme.Modules.pullback h).map
        ((Scheme.Modules.pullback (chartOpen R N k).ι).map s_coord)) from inferInstance)
  have hpb2 : IsIso ((Scheme.Modules.pullback (W.ι ≫ ι')).map s_coord) := by
    rw [← hh]
    exact hpb1
  have :
      IsIso ((Scheme.Modules.pullback W.ι).map ((Scheme.Modules.pullback ι').map s_coord)) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp W.ι ι') s_coord).mpr hpb2
  rw [Functor.map_comp]
  exact inferInstance

private lemma moduleFinite_cohomology_of_kernel_cokernel_target
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M F : X.Modules} (α : M ⟶ F)
    (hF : ∀ q : ℕ, Module.Finite R (Cohomology F q))
    (hK : ∀ q : ℕ, Module.Finite R (Cohomology (kernel α) q))
    (hC : ∀ q : ℕ, Module.Finite R (Cohomology (cokernel α) q)) :
    ∀ q : ℕ, Module.Finite R (Cohomology M q) := by
  let S₂ : ShortComplex X.Modules :=
    ShortComplex.mk (kernel.ι (cokernel.π α)) (cokernel.π α) (kernel.condition _)
  have hS₂ : S₂.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S₂ (kernelIsKernel (cokernel.π α))
      mono_f := inferInstance
      epi_g := inferInstance }
  have hIm_fin : ∀ q : ℕ, Module.Finite R (Cohomology (Abelian.image α) q) := fun q ↦ by
    cases q with
    | zero =>
      have : Module.Finite R (Cohomology F 0) := hF 0
      exact moduleFinite_cohomology_zero_of_mono (kernel.ι (cokernel.π α))
    | succ q' =>
      have : Module.Finite R (Cohomology (cokernel α) q') := hC q'
      have : Module.Finite R (Cohomology F (q' + 1)) := hF (q' + 1)
      exact moduleFinite_cohomology_X₁ hS₂ q' (q' + 1) rfl
  have hCoim_fin : ∀ q : ℕ, Module.Finite R (Cohomology (Abelian.coimage α) q) := fun q ↦
    (moduleFinite_cohomology_iff_of_iso (asIso (Abelian.coimageImageComparison α)) q).mpr
      (hIm_fin q)
  let S₁ : ShortComplex X.Modules :=
    ShortComplex.mk (kernel.ι α) (cokernel.π (kernel.ι α)) (cokernel.condition _)
  have hS₁ : S₁.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S₁ (cokernelIsCokernel (kernel.ι α))
      mono_f := inferInstance
      epi_g := inferInstance }
  intro q
  have : Module.Finite R (Cohomology (kernel α) q) := hK q
  have : Module.Finite R (Cohomology (Abelian.coimage α) q) := hCoim_fin q
  exact moduleFinite_cohomology_X₂ hS₁ q

private theorem moduleFinite_cohomology_of_isIntegral_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] [IsIntegral X]
    (M : X.Modules) [M.IsCoherent]
    (ih : ∀ (N : X.Modules) [N.IsCoherent] (V : X.Opens), (V : Set X).Nonempty →
      IsZero (N.restrict V.ι) → ∀ q : ℕ, Module.Finite R (Cohomology N q)) :
    ∀ q : ℕ, Module.Finite R (Cohomology M q) := by
  have : IsLocallyNoetherian (Spec (.of R)) :=
    isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated :=
    ⟨by rw [← terminal.comp_from (X ↘ Spec (.of R))]; infer_instance⟩
  obtain ⟨N, X', _, π, ι', U₀, _, _, _, _, _, hU₀_ne, _⟩ :=
    exists_chow_cover_of_isIntegral_isProper (R := R) (X := X)
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of R))
  obtain ⟨a, U, hU, hU_cov⟩ := exists_finite_affineCover_ulift (X := X)
  have hU_inf : ∀ s : Finset (ULift.{u} (Fin (a + 1))), s.Nonempty → IsAffineOpen (s.inf U) :=
    fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ hU i
  have : ((Scheme.Modules.pullback π).obj M).IsCoherent := inferInstance
  let SNE := {s : Finset (ULift.{u} (Fin (a + 1))) // s.Nonempty}
  choose d₀ hd₀ using fun s : SNE ↦
    exists_serre_vanishing_preimage_affineOpen π ι' ((Scheme.Modules.pullback π).obj M)
      (s.1.inf U) (hU_inf s.1 s.2)
  let d : ℕ := Finset.univ.sup d₀
  have : IsLocallyNoetherian (projSpace R N) :=
    LocallyOfFiniteType.isLocallyNoetherian (projSpace R N ↘ Spec (.of R))
  let Od : (projSpace R N).Modules := Proj.twistingSheaf (symGraded R N) (d : ℤ)
  have : Od.IsCoherent := by
    let M' : _root_.SheafOfModules (projSpace R N).ringCatSheaf := Od
    have : TauCeti.SheafOfModules.IsInvertible (R := (projSpace R N).ringCatSheaf) M' :=
      inferInstance
    exact (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
      ⟨inferInstance, inferInstanceAs M'.IsFiniteType⟩
  let Ld : X'.Modules := (Scheme.Modules.pullback ι').obj Od
  have : Ld.IsCoherent := inferInstance
  let G : X'.Modules := (Scheme.Modules.pullback π).obj M ⊗ Ld
  have : G.IsCoherent := inferInstance
  let F : X.Modules := (Scheme.Modules.pushforward π).obj G
  have : F.IsCoherent := isCoherent_pushforward_of_closedImmersion_projSpace π ι' G
  have hacyc : ∀ s : Finset (ULift.{u} (Fin (a + 1))), s.Nonempty → ∀ k : ℕ,
      Subsingleton (cohomologyOn G (k + 1) (s.inf fun i ↦ π ⁻¹ᵁ U i)) := by
    intro s hs k
    rw [← π.preimage_finset_inf s U]
    exact hd₀ ⟨s, hs⟩ d (Finset.le_sup (f := d₀) (Finset.mem_univ (⟨s, hs⟩ : SNE))) k
  have hF_fin : ∀ q : ℕ, Module.Finite R (Cohomology F q) := fun q ↦ by
    have : Module.Finite R (Cohomology G q) :=
      moduleFinite_cohomology_of_isProjectiveOver G q
    exact Module.Finite.equiv
      (cohomologyPushforwardBaseLinearEquivOfAcyclic R π U hU_inf hU_cov G hacyc q).symm
  obtain ⟨x₀, hx₀⟩ := hU₀_ne
  let eU₀ := asIso (π ∣_ U₀)
  let x'₀_sub : (π ⁻¹ᵁ U₀).toScheme := eU₀.inv ⟨x₀, hx₀⟩
  let x'₀ : X' := (π ⁻¹ᵁ U₀).ι x'₀_sub
  have hx'₀_U₀ : x'₀ ∈ π ⁻¹ᵁ U₀ := x'₀_sub.2
  have hk_ex : ∃ k : Fin (N + 2), ι' x'₀ ∈ chartOpen R N k := by
    have hmem : ι' x'₀ ∈ ⨆ k : Fin (N + 2), chartOpen R N k := by
      rw [iSup_chartOpen_eq_top]
      trivial
    exact Opens.mem_iSup.mp hmem
  obtain ⟨k, hk⟩ := hk_ex
  let s_d : 𝟙_ X'.Modules ⟶ Ld :=
    (Scheme.Modules.pullbackObjUnitIso ι').inv ≫
      (Scheme.Modules.pullback ι').map (homUnitToTwistingSheafPow N k d)
  let β : (Scheme.Modules.pullback π).obj M ⟶ G :=
    (ρ_ ((Scheme.Modules.pullback π).obj M)).inv ≫ (((Scheme.Modules.pullback π).obj M) ◁ s_d)
  let α : M ⟶ F :=
    (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M ≫
      (Scheme.Modules.pushforward π).map β
  let W : X'.Opens := (π ⁻¹ᵁ U₀) ⊓ (ι' ⁻¹ᵁ chartOpen R N k)
  let j : (π ⁻¹ᵁ U₀).toScheme ⟶ X := (π ∣_ U₀) ≫ U₀.ι
  have hj_eq : j = (π ⁻¹ᵁ U₀).ι ≫ π := morphismRestrict_ι π U₀
  let V : X.Opens := j ''ᵁ ((π ⁻¹ᵁ U₀).ι ⁻¹ᵁ W)
  have hV_le : V ≤ U₀ := fun _ ⟨y, _, hy⟩ ↦ hy ▸ ((π ∣_ U₀) y).2
  have hV_ne : (V : Set X).Nonempty := ⟨j x'₀_sub, ⟨x'₀_sub, ⟨hx'₀_U₀, hk⟩, rfl⟩⟩
  have hpreV : π ⁻¹ᵁ V = W := by
    ext y
    constructor
    · rintro ⟨z, hzW, hzy⟩
      let y' : (π ⁻¹ᵁ U₀).toScheme := ⟨y, hV_le ⟨z, hzW, hzy⟩⟩
      have hcomm_y : U₀.ι ((π ∣_ U₀) y') = π y := by
        have h := congrArg (fun φ ↦ φ y') (morphismRestrict_ι π U₀)
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
        exact h
      have heq_U₀ : (π ∣_ U₀) z = (π ∣_ U₀) y' := by
        apply Subtype.ext
        change U₀.ι ((π ∣_ U₀) z) = U₀.ι ((π ∣_ U₀) y')
        rw [hcomm_y, ← hzy]
        exact (Scheme.Hom.comp_apply (π ∣_ U₀) U₀.ι z).symm
      have heq_sub : z = y' := by
        have h1 := congrArg eU₀.inv heq_U₀
        have hz_id : eU₀.inv ((π ∣_ U₀) z) = z := by
          have h := congrArg (fun φ ↦ φ z) eU₀.hom_inv_id
          rw [Scheme.Hom.comp_apply] at h
          exact h
        have hy_id : eU₀.inv ((π ∣_ U₀) y') = y' := by
          have h := congrArg (fun φ ↦ φ y') eU₀.hom_inv_id
          rw [Scheme.Hom.comp_apply] at h
          exact h
        exact hz_id.symm.trans (h1.trans hy_id)
      rwa [heq_sub] at hzW
    · intro hyW
      exact ⟨⟨y, hyW.1⟩, hyW,
        (congrArg (fun φ ↦ φ ⟨y, hyW.1⟩) hj_eq).trans (Scheme.Hom.comp_apply _ _ _)⟩
  have : IsIso (π ∣_ V) := isIso_morphismRestrict_of_le π hV_le
  have : IsIso ((Scheme.Modules.restrictFunctor W.ι).map s_d) :=
    isIso_restrict_pullback_homUnitToTwistingSheafPow k ι' W inf_le_right
  have : IsIso ((Scheme.Modules.restrictFunctor W.ι).map β) := by
    rw [NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback W.ι)]
    have : IsIso ((Scheme.Modules.pullback W.ι).map s_d) :=
      (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback W.ι) s_d).mp inferInstance
    have : IsIso ((Scheme.Modules.pullback W.ι).map
        (((Scheme.Modules.pullback π).obj M) ◁ s_d)) := by
      change IsIso ((tensorLeft ((Scheme.Modules.pullback π).obj M) ⋙
        Scheme.Modules.pullback W.ι).map s_d)
      rw [NatIso.isIso_map_iff (Scheme.Modules.pullbackTensorLeftIso W.ι
        ((Scheme.Modules.pullback π).obj M)) s_d]
      exact show IsIso ((tensorLeft ((Scheme.Modules.pullback W.ι).obj
        ((Scheme.Modules.pullback π).obj M))).map ((Scheme.Modules.pullback W.ι).map s_d)) from
        inferInstance
    rw [Functor.map_comp]
    exact inferInstance
  have : IsIso ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι).map β) := by rw [hpreV]; infer_instance
  have : IsIso ((Scheme.Modules.restrictFunctor V.ι).map
      ((Scheme.Modules.pushforward π).map β)) := by
    change IsIso ((Scheme.Modules.pushforward π ⋙ Scheme.Modules.restrictFunctor V.ι).map β)
    rw [NatIso.isIso_map_iff (restrictPushforwardIso π V) β]
    exact show IsIso ((Scheme.Modules.pushforward (π ∣_ V)).map
      ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι).map β)) from inferInstance
  have : IsIso ((Scheme.Modules.restrictFunctor V.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M)) :=
    isIso_restrict_unit_of_isIso_restrict π V M
  have : IsIso ((Scheme.Modules.restrictFunctor V.ι).map α) := by
    rw [Functor.map_comp]; exact inferInstance
  exact moduleFinite_cohomology_of_kernel_cokernel_target α hF_fin
    (ih (kernel α) V hV_ne (isZero_restrict_kernel_of_isIso_restrict α V))
    (ih (cokernel α) V hV_ne (isZero_restrict_cokernel_of_isIso_restrict α V))

end IntegralProperStep

/-! ### Section 3 — Noetherian Induction on Closed Subsets -/

section NoetherianInduction

private lemma moduleFinite_cohomology_of_pow_ideal_le_annihilator
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [IsLocallyNoetherian X]
    {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of R))] (i : Z ⟶ X) [i.IsOver (Spec (.of R))]
    [IsClosedImmersion i]
    {a : ℕ} (W : Fin (a + 1) → X.affineOpens) (hWcov : ⨆ j, (W j).1 = ⊤)
    (hred : ∀ (N : Z.Modules) [N.IsCoherent] (q : ℕ), Module.Finite R (Cohomology N q)) :
    ∀ (K : ℕ) (M : X.Modules) [M.IsCoherent],
      (∀ j : Fin (a + 1),
        (i.ker.ideal (W j)) ^ K ≤ Module.annihilator Γ(X, W j) Γ(M, W j)) →
      ∀ q : ℕ, Module.Finite R (Cohomology M q) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  intro K
  induction K with
  | zero =>
    intro M _ hK q
    have hzero : IsZero M := by
      refine isZero_of_forall_subsingleton_stalk M fun x ↦ ?_
      have hx_mem : x ∈ ⨆ j, (W j).1 := by
        rw [hWcov]
        trivial
      obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp hx_mem
      have h1 : (1 : Γ(X, W j)) ∈ Module.annihilator Γ(X, W j) Γ(M, W j) := by
        have := hK j
        rw [pow_zero, Ideal.one_eq_top] at this
        exact this Submodule.mem_top
      have hsub : Subsingleton Γ(M, W j) := subsingleton_of_forall_eq 0 fun s ↦ by
        have := Module.mem_annihilator.mp h1 s
        rwa [one_smul] at this
      let : Module Γ(X, (W j).1) (M.presheaf.stalk x) :=
        M.moduleSectionStalk (U := (W j).1) ⟨x, hxj⟩
      have : IsLocalizedModule ((W j).2.primeIdealOf ⟨x, hxj⟩).asIdeal.primeCompl
          (M.germₗ (U := (W j).1) ⟨x, hxj⟩) :=
        M.isLocalizedModule_germₗ ⟨x, hxj⟩ (W j).2
      have : Subsingleton (LocalizedModule ((W j).2.primeIdealOf ⟨x, hxj⟩).asIdeal.primeCompl
          Γ(M, W j)) := subsingleton_of_forall_eq 0 fun z ↦
        LocalizedModule.induction_on (fun m s ↦ by
          rw [Subsingleton.elim m 0, LocalizedModule.zero_mk]) z
      exact (IsLocalizedModule.iso ((W j).2.primeIdealOf ⟨x, hxj⟩).asIdeal.primeCompl
        (M.germₗ ⟨x, hxj⟩)).symm.toEquiv.subsingleton
    have : Subsingleton (Cohomology M q) := subsingleton_cohomology_of_isZero hzero q
    exact inferInstance
  | succ K ih =>
    intro M _ hK q
    let η : M ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
    have : Epi η := epi_unit_of_isClosedImmersion i M
    have : ((Scheme.Modules.pullback i).obj M).IsCoherent := inferInstance
    have : ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)).IsCoherent :=
      inferInstance
    let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι η) η (kernel.condition η)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel η)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hK_ann : ∀ j : Fin (a + 1),
        (i.ker.ideal (W j)) ^ K ≤ Module.annihilator Γ(X, W j) Γ(kernel η, W j) := by
      intro j r hr
      refine Module.mem_annihilator.mpr fun s ↦ ?_
      have hs0 : η.app (W j).1 ((kernel.ι η).app (W j).1 s) = 0 := by
        have hcomp := ConcreteCategory.congr_hom
          (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ (W j).1) (kernel.condition η)) s
        exact hcomp
      have hmem := mem_ker_ideal_smul_top_of_unit_app_eq_zero i M (W j)
        ((kernel.ι η).app (W j).1 s) hs0
      have hkill : r • ((kernel.ι η).app (W j).1 s) = 0 := by
        refine Submodule.smul_induction_on hmem (fun a ha m _ ↦ ?_) (fun x y hx hy ↦ ?_)
        · rw [smul_smul]
          have hra : r * a ∈ (i.ker.ideal (W j)) ^ (K + 1) := by
            rw [pow_succ]
            exact Ideal.mul_mem_mul hr ha
          exact Module.mem_annihilator.mp (hK j hra) m
        · rw [smul_add, hx, hy, add_zero]
      have hmono_app : Function.Injective ((kernel.ι η).app (W j).1) := by
        have : Mono ((Scheme.Modules.toPresheaf X).map (kernel.ι η)) := inferInstance
        have : Mono (((Scheme.Modules.toPresheaf X).map (kernel.ι η)).app (.op (W j).1)) :=
          inferInstance
        exact (AddCommGrpCat.mono_iff_injective _).mp this
      apply hmono_app
      rw [map_zero]
      have hsmul : (kernel.ι η).app (W j).1 (r • s) = r • (kernel.ι η).app (W j).1 s :=
        ((Scheme.Modules.sectionsFunctor (W j).1).map (kernel.ι η)).hom.map_smul r s
      exact hsmul.trans hkill
    have : Module.Finite R (Cohomology (kernel η) q) := ih (kernel η) hK_ann q
    have : Module.Finite R (Cohomology ((Scheme.Modules.pullback i).obj M) q) :=
      hred ((Scheme.Modules.pullback i).obj M) q
    have : Module.Finite R
        (Cohomology ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)) q) :=
      Module.Finite.equiv
        (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i R
          ((Scheme.Modules.pullback i).obj M) q).symm
    exact moduleFinite_cohomology_X₂ hS q

private lemma moduleFinite_cohomology_of_not_irreducibleSpace
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Zs : Scheme.{u}} [Zs.Over (Spec (.of R))] [IsLocallyNoetherian Zs] [IsReduced Zs]
    [Nonempty Zs] (hIrr : ¬ IrreducibleSpace Zs)
    (ih_Zs : ∀ (N' : Zs.Modules) [N'.IsCoherent] (Z' : Closeds Zs), Z' < ⊤ →
      (∀ y : Zs, y ∉ (Z' : Set Zs) → Subsingleton (N'.presheaf.stalk y)) →
      ∀ q : ℕ, Module.Finite R (Cohomology N' q))
    (N : Zs.Modules) [N.IsCoherent] :
    ∀ q : ℕ, Module.Finite R (Cohomology N q) := by
  have hnotPre : ¬ IsPreirreducible (Set.univ : Set Zs) := fun hpre ↦
    hIrr { isPreirreducible_univ := hpre, toNonempty := inferInstance }
  dsimp only [IsPreirreducible] at hnotPre
  push Not at hnotPre
  simp only [Set.univ_inter] at hnotPre
  obtain ⟨U₁, U₂, hU₁, hU₂, hU₁ne, hU₂ne, hdisj⟩ := hnotPre
  let Z₁ : Closeds Zs := ⟨U₁ᶜ, hU₁.isClosed_compl⟩
  let Z₂ : Closeds Zs := ⟨U₂ᶜ, hU₂.isClosed_compl⟩
  have hZ₁lt : Z₁ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    obtain ⟨y, hy⟩ := hU₁ne
    have : y ∈ (Z₁ : Set Zs) := by rw [htop]; trivial
    exact this hy
  have hZ₂lt : Z₂ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    obtain ⟨y, hy⟩ := hU₂ne
    have : y ∈ (Z₂ : Set Zs) := by rw [htop]; trivial
    exact this hy
  let i₁ := (Scheme.IdealSheafData.vanishingIdeal Z₁).subschemeι
  let η : N ⟶ (Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj N) :=
    (Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app N
  have : Epi η := epi_unit_of_isClosedImmersion i₁ N
  have : IsLocallyNoetherian (Scheme.IdealSheafData.vanishingIdeal Z₁).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian i₁
  have : ((Scheme.Modules.pullback i₁).obj N).IsCoherent := inferInstance
  have : ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj N)).IsCoherent :=
    inferInstance
  have : (kernel η).IsCoherent :=
    Scheme.Modules.isCoherent_kernel_of_epi_of_isFinitePresentation η
  let S : ShortComplex Zs.Modules := ShortComplex.mk (kernel.ι η) η (kernel.condition η)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel η)
      mono_f := inferInstance
      epi_g := inferInstance }
  have hPush_fin : ∀ q : ℕ, Module.Finite R
      (Cohomology ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj N)) q) :=
    ih_Zs _ Z₁ hZ₁lt fun y hy ↦ by
      have hrange_i₁ : Set.range i₁ = (Z₁ : Set Zs) := by
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
      let Ztop : Closeds (Scheme.IdealSheafData.vanishingIdeal Z₁).subscheme := ⊤
      have hy' : y ∉ i₁ '' (Ztop : Set _) := by simpa [Ztop, Set.image_univ, hrange_i₁] using hy
      exact subsingleton_stalk_pushforward_of_notMem_image i₁ _ (fun _ h ↦ (h trivial).elim) hy'
  let U₂op : Zs.Opens := ⟨U₂, hU₂⟩
  have hU₂_sub : (U₂op : Set Zs) ⊆ Set.range i₁ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    intro y hyU₂ hyU₁
    exact Set.not_nonempty_iff_eq_empty.mpr hdisj ⟨y, hyU₁, hyU₂⟩
  have : Surjective (i₁ ∣_ U₂op) := ⟨fun ⟨y, hy⟩ ↦ by
    obtain ⟨z, hz⟩ := hU₂_sub hy
    let z' : (i₁ ⁻¹ᵁ U₂op).toScheme := ⟨z, by change i₁ z ∈ U₂op; rw [hz]; exact hy⟩
    refine ⟨z', Subtype.ext ?_⟩
    have hcomm := congrArg (fun φ ↦ φ z') (morphismRestrict_ι i₁ U₂op)
    simp only [Scheme.Hom.comp_apply] at hcomm
    exact hcomm.trans hz⟩
  have : IsReduced U₂op.toScheme := inferInstance
  have : IsIso (i₁ ∣_ U₂op) := isIso_of_isClosedImmersion_of_surjective (i₁ ∣_ U₂op)
  have : IsIso ((Scheme.Modules.restrictFunctor U₂op.ι).map η) :=
    isIso_restrict_unit_of_isIso_restrict i₁ U₂op N
  have hKer_fin : ∀ q : ℕ, Module.Finite R (Cohomology (kernel η) q) :=
    ih_Zs (kernel η) Z₂ hZ₂lt fun y hy ↦
      subsingleton_stalk_of_isZero_restrict (isZero_restrict_kernel_of_isIso_restrict η U₂op)
        (by change y ∈ U₂; simpa [Z₂, Set.mem_compl_iff] using hy)
  intro q
  have : Module.Finite R (Cohomology S.X₁ q) := hKer_fin q
  have : Module.Finite R (Cohomology S.X₃ q) := hPush_fin q
  exact moduleFinite_cohomology_X₂ hS q

/-- **Grothendieck's proper cohomology finiteness over a Noetherian affine base**: for any proper
scheme `X` over `Spec R` with `R` Noetherian and any coherent `𝒪_X`-module `M`, the sheaf
cohomology `H^q(X, M)` is a finitely generated `R`-module for every `q : ℕ`. -/
theorem moduleFinite_cohomology_of_isProper_spec
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  have : IsLocallyNoetherian (Spec (.of R)) :=
    isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsNoetherian X := ⟨⟩
  have : NoetherianSpace X := inferInstance
  suffices hmain : ∀ Z : Closeds X, ∀ (M : X.Modules) [M.IsCoherent],
      (∀ x : X, x ∉ (Z : Set X) → Subsingleton (M.presheaf.stalk x)) →
      ∀ q : ℕ, Module.Finite R (Cohomology M q) from
    hmain ⊤ M (fun _ hx ↦ (hx trivial).elim) q
  intro Z
  induction Z using (wellFounded_lt (α := Closeds X)).induction with
  | h Z ih =>
    intro M _ hsupp
    by_cases hZbot : Z = ⊥
    · subst hZbot
      have hzero : IsZero M := isZero_of_forall_subsingleton_stalk M fun x ↦ hsupp x (by simp)
      intro q
      have : Subsingleton (Cohomology M q) := subsingleton_cohomology_of_isZero hzero q
      exact inferInstance
    · have hZne : (Z : Set X).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        exact hZbot (SetLike.coe_injective h)
      let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
      let Zs : Scheme.{u} := I.subscheme
      let i : Zs ⟶ X := I.subschemeι
      let : Zs.Over (Spec (.of R)) := ⟨i ≫ (X ↘ Spec (.of R))⟩
      have : i.IsOver (Spec (.of R)) := ⟨rfl⟩
      have : IsProper (Zs ↘ Spec (.of R)) :=
        inferInstanceAs (IsProper (i ≫ (X ↘ Spec (.of R))))
      have : IsReduced Zs := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z
      have : IsLocallyNoetherian Zs := LocallyOfFiniteType.isLocallyNoetherian i
      have hrange_i : Set.range i = (Z : Set X) := by
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
      have : Nonempty Zs := by
        obtain ⟨x, hx⟩ := hZne
        rw [← hrange_i] at hx
        obtain ⟨y, _⟩ := hx
        exact ⟨y⟩
      have hM_fin : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U) := fun U ↦
        (Scheme.Modules.isCoherent_sections_of_isAffineOpen M U.1 U.2).toFinite
      have hI_rad : ∀ U : X.affineOpens,
          i.ker.ideal U ≤ (Module.annihilator Γ(X, U) Γ(M, U)).radical := by
        intro U
        rw [Scheme.IdealSheafData.ker_subschemeι,
          Scheme.IdealSheafData.vanishingIdeal_ideal,
          ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
        refine PrimeSpectrum.vanishingIdeal_anti_mono fun p hp ↦ ?_
        have hU : IsAffineOpen U.1 := U.2
        let p' : Spec Γ(X, U.1) := p
        have hxU : hU.fromSpec p' ∈ (U.1 : Set X) := by
          rw [← hU.range_fromSpec]
          exact ⟨p', rfl⟩
        have hx_mem : hU.fromSpec p' ∈ (M.annihilator hM_fin).support := by
          rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hxU,
            Scheme.Modules.annihilator_ideal]
          have hpre := hU.fromSpec_preimage_zeroLocus
            (Module.annihilator Γ(X, U) Γ(M, U) : Set Γ(X, U))
          exact (Set.ext_iff.mp hpre p').mpr hp
        have hnt := (M.mem_support_annihilator_iff_nontrivial_stalk hM_fin).mp hx_mem
        by_contra hxnot
        have : Subsingleton (M.presheaf.stalk (hU.fromSpec p')) := hsupp (hU.fromSpec p') hxnot
        exact not_subsingleton_iff_nontrivial.mpr hnt inferInstance
      obtain ⟨a, U₀, hU₀, hU₀_cov⟩ := exists_finite_affineCover_ulift (X := X)
      let W : Fin (a + 1) → X.affineOpens := fun j ↦ ⟨U₀ (ULift.up j), hU₀ (ULift.up j)⟩
      have hWcov : ⨆ j : Fin (a + 1), (W j).1 = ⊤ := by
        rw [← hU₀_cov]
        refine le_antisymm (iSup_le fun j ↦ le_iSup U₀ (ULift.up j))
          (iSup_le fun j ↦ le_iSup (fun l ↦ (W l).1) j.down)
      choose K_j hK_j using fun j : Fin (a + 1) ↦
        have : IsNoetherianRing Γ(X, W j) := IsLocallyNoetherian.component_noetherian (W j)
        Ideal.exists_pow_le_of_le_radical_of_fg (hI_rad (W j)) (IsNoetherian.noetherian _)
      let K : ℕ := Finset.univ.sup K_j
      have hK_all : ∀ j : Fin (a + 1),
          (i.ker.ideal (W j)) ^ K ≤ Module.annihilator Γ(X, W j) Γ(M, W j) := fun j ↦
        (Ideal.pow_le_pow_right (Finset.le_sup (f := K_j) (Finset.mem_univ j))).trans (hK_j j)
      refine moduleFinite_cohomology_of_pow_ideal_le_annihilator i W hWcov ?_ K M hK_all
      have ih_Zs : ∀ (N' : Zs.Modules) [N'.IsCoherent] (Z' : Closeds Zs), Z' < ⊤ →
          (∀ y : Zs, y ∉ (Z' : Set Zs) → Subsingleton (N'.presheaf.stalk y)) →
          ∀ q : ℕ, Module.Finite R (Cohomology N' q) := by
        intro N' _ Z' hZ'lt hN'supp q
        let Z'' : Closeds X := ⟨i '' (Z' : Set Zs),
          i.isClosedEmbedding.isClosedMap _ Z'.isClosed⟩
        have hZ''le : Z'' ≤ Z := by
          rintro _ ⟨y, _, rfl⟩
          change i y ∈ (Z : Set X)
          rw [← hrange_i]
          exact ⟨y, rfl⟩
        have hZ''lt : Z'' < Z := by
          refine lt_of_le_of_ne hZ''le fun heq ↦ hZ'lt.ne ?_
          rw [eq_top_iff]
          intro y _
          have hiy : i y ∈ (Z'' : Set X) := by
            rw [heq, ← hrange_i]
            exact ⟨y, rfl⟩
          obtain ⟨y', hy', hy'eq⟩ := hiy
          rwa [← i.isClosedEmbedding.injective hy'eq]
        have : ((Scheme.Modules.pushforward i).obj N').IsCoherent := inferInstance
        have : Module.Finite R (Cohomology ((Scheme.Modules.pushforward i).obj N') q) :=
          ih Z'' hZ''lt ((Scheme.Modules.pushforward i).obj N')
            (fun x hx ↦ subsingleton_stalk_pushforward_of_notMem_image i N' hN'supp hx) q
        exact Module.Finite.equiv (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i R N' q)
      intro N _
      by_cases hIrr : IrreducibleSpace Zs
      · have : IsIntegral Zs := isIntegral_of_irreducibleSpace_of_isReduced Zs
        exact moduleFinite_cohomology_of_isIntegral_isProper N fun N' _ V hVne hVzero ↦
          ih_Zs N' ⟨(V : Set Zs)ᶜ, V.isOpen.isClosed_compl⟩
            (lt_top_iff_ne_top.mpr fun htop ↦ by
              obtain ⟨y, hy⟩ := hVne
              have : y ∈ (V : Set Zs)ᶜ := by
                change y ∈ (⟨(V : Set Zs)ᶜ, V.isOpen.isClosed_compl⟩ : Closeds Zs)
                rw [htop]
                trivial
              exact this hy)
            (fun y hy ↦ subsingleton_stalk_of_isZero_restrict hVzero (by
              simpa [Set.mem_compl_iff] using hy))
      · exact moduleFinite_cohomology_of_not_irreducibleSpace hIrr ih_Zs N

end NoetherianInduction

/-! ### Section 4 — Affine `tilde` Comparison for Localized Module Presheaves -/

section AffineTildeComparison

variable {R : CommRingCat.{u}}

private def locToOpen (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (U : (Spec R).Opens) :
    (specPresheafFunctor.obj P).obj (.op ⊤) ⟶ (specPresheafFunctor.obj P).obj (.op U) :=
  (specPresheafFunctor.obj P).map (homOfLE le_top).op

private lemma locToOpen_res (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    {U V : (Spec R).Opens} (i : V ⟶ U) :
    locToOpen P U ≫ (specPresheafFunctor.obj P).map i.op = locToOpen P V := by
  dsimp only [locToOpen]
  rw [← Functor.map_comp, ← op_comp]
  rfl

private lemma locToOpen_isLocalized (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom)
    (f : R) :
    IsLocalizedModule (.powers f) (locToOpen P (PrimeSpectrum.basicOpen f)).hom := by
  let g : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv f
  let Uf : (Spec R).Opens := PrimeSpectrum.basicOpen f
  let Ug : (Spec R).Opens := (Spec R).basicOpen g
  have hopen : Ug = Uf := by
    simpa [g, Ug, Uf] using AlgebraicGeometry.basicOpen_eq_of_affine (R := R) f
  let eRing : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have hpowers : (Submonoid.powers f).map eRing.toRingHom = Submonoid.powers g := by
    rw [Submonoid.map_powers]
    rfl
  have hle_g : Ug ≤ ⊤ := (Spec R).basicOpen_le g
  have : IsLocalizedModule ((Submonoid.powers f).map eRing.toRingHom)
      (P.map (homOfLE hle_g).op).hom := by
    rw [hpowers]
    exact hP g
  let Mtop := (specPresheafFunctor.obj P).obj (.op ⊤)
  let Mf := (specPresheafFunctor.obj P).obj (.op Uf)
  let eTop : Mtop →ₛₗ[eRing.toRingHom] P.obj (.op ⊤) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eBasic : Mf →ₛₗ[eRing.toRingHom]
      (ModuleCat.restrictScalars
        (((Spec R).presheaf ⋙ forget₂ CommRingCat RingCat).map (homOfLE hle_g).op).hom).obj
        (P.obj (.op Ug)) :=
    { toFun := fun x ↦ P.map (eqToHom hopen).op x
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun r x ↦ by
        let rUf : ((Spec R).presheaf ⋙ forget₂ CommRingCat RingCat).obj (.op Uf) :=
          (Spec R).presheaf.map (homOfLE (le_top : Uf ≤ ⊤)).op (eRing r)
        let rUg : ((Spec R).presheaf ⋙ forget₂ CommRingCat RingCat).obj (.op Ug) :=
          (Spec R).presheaf.map (homOfLE hle_g).op (eRing r)
        change P.map (eqToHom hopen).op (rUf • (show P.obj (.op Uf) from x)) =
          rUg • P.map (eqToHom hopen).op (show P.obj (.op Uf) from x)
        have hsmul := P.map_smul (eqToHom hopen).op rUf (show P.obj (.op Uf) from x)
        refine hsmul.trans ?_
        congr 1 }
  have hbijBasic : Function.Bijective eBasic := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨fun y ↦ P.map (eqToHom hopen.symm).op y, fun x ↦ ?_, fun y ↦ ?_⟩
    · let x' : P.obj (.op Uf) := x
      change P.map (eqToHom hopen.symm).op (P.map (eqToHom hopen).op x') = x'
      rw [← PresheafOfModules.map_comp_apply,
        Subsingleton.elim ((eqToHom hopen).op ≫ (eqToHom hopen.symm).op) (𝟙 _)]
      exact ConcreteCategory.congr_hom (P.map_id _) x'
    · let y' : P.obj (.op Ug) := y
      change P.map (eqToHom hopen).op (P.map (eqToHom hopen.symm).op y') = y'
      rw [← PresheafOfModules.map_comp_apply,
        Subsingleton.elim ((eqToHom hopen.symm).op ≫ (eqToHom hopen).op) (𝟙 _)]
      exact ConcreteCategory.congr_hom (P.map_id _) y'
  refine IsLocalizedModule.of_bijective_semilinearMap (.powers f)
    (locToOpen P Uf).hom (P.map (homOfLE hle_g).op).hom eTop eBasic
    Function.bijective_id hbijBasic fun x ↦ ?_
  let x' : P.obj (.op (⊤ : (Spec R).Opens)) := x
  change P.map (eqToHom hopen).op (P.map (homOfLE (le_top : Uf ≤ ⊤)).op x') =
    P.map (homOfLE hle_g).op x'
  rw [← PresheafOfModules.map_comp_apply,
    Subsingleton.elim ((homOfLE (le_top : Uf ≤ ⊤)).op ≫ (eqToHom hopen).op)
      (homOfLE hle_g).op]

private def locBasicIso (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom)
    (f : R) :
    (specPresheafFunctor.obj P).obj (.op (PrimeSpectrum.basicOpen f)) ≅
      (modulesSpecToSheaf.obj (tilde ((specPresheafFunctor.obj P).obj (.op ⊤)))).obj.obj
        (.op (PrimeSpectrum.basicOpen f)) := by
  have : IsLocalizedModule (.powers f) (locToOpen P (PrimeSpectrum.basicOpen f)).hom :=
    locToOpen_isLocalized P hP f
  have : IsLocalizedModule (.powers f)
      (tilde.toOpen ((specPresheafFunctor.obj P).obj (.op ⊤)) (PrimeSpectrum.basicOpen f)).hom :=
    inferInstanceAs (IsLocalizedModule.Away f _)
  exact (IsLocalizedModule.linearEquiv (.powers f)
    (locToOpen P (PrimeSpectrum.basicOpen f)).hom
    (tilde.toOpen ((specPresheafFunctor.obj P).obj (.op ⊤))
      (PrimeSpectrum.basicOpen f)).hom).toModuleIso

private lemma locBasicIso_comp (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom)
    (f : R) :
    locToOpen P (PrimeSpectrum.basicOpen f) ≫ (locBasicIso P hP f).hom =
      tilde.toOpen ((specPresheafFunctor.obj P).obj (.op ⊤)) (PrimeSpectrum.basicOpen f) := by
  have : IsLocalizedModule (.powers f) (locToOpen P (PrimeSpectrum.basicOpen f)).hom :=
    locToOpen_isLocalized P hP f
  have : IsLocalizedModule (.powers f)
      (tilde.toOpen ((specPresheafFunctor.obj P).obj (.op ⊤)) (PrimeSpectrum.basicOpen f)).hom :=
    inferInstanceAs (IsLocalizedModule.Away f _)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact IsLocalizedModule.linearEquiv_apply (.powers f)
    (locToOpen P (PrimeSpectrum.basicOpen f)).hom
    (tilde.toOpen ((specPresheafFunctor.obj P).obj (.op ⊤)) (PrimeSpectrum.basicOpen f)).hom x

private def locBasisComparison (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom) :
    (inducedFunctor (PrimeSpectrum.basicOpen (R := R))).op ⋙ specPresheafFunctor.obj P ⟶
      (inducedFunctor (PrimeSpectrum.basicOpen (R := R))).op ⋙
        (modulesSpecToSheaf.obj (tilde ((specPresheafFunctor.obj P).obj (.op ⊤)))).obj where
  app f := (locBasicIso P hP f.unop).hom
  naturality {f g} i := by
    have : IsLocalizedModule (.powers (M := R) f.unop)
        (locToOpen P (PrimeSpectrum.basicOpen f.unop)).hom :=
      locToOpen_isLocalized P hP f.unop
    ext1
    apply IsLocalizedModule.ext (.powers (M := R) f.unop)
      (locToOpen P (PrimeSpectrum.basicOpen f.unop)).hom
    · rw [Subtype.forall]
      change Submonoid.powers (M := R) f.unop ≤ (IsUnit.submonoid _).comap _
      simp only [Submonoid.powers_le, Submonoid.mem_comap]
      exact (tilde ((specPresheafFunctor.obj P).obj
        (.op ⊤))).isUnit_algebraMap_end_of_le_basicOpen f.unop i.unop.hom.le
    · change (locToOpen P (PrimeSpectrum.basicOpen f.unop) ≫
        (specPresheafFunctor.obj P).map
          ((inducedFunctor (PrimeSpectrum.basicOpen (R := R))).op.map i) ≫
        (locBasicIso P hP g.unop).hom).hom =
        (locToOpen P (PrimeSpectrum.basicOpen f.unop) ≫
          (locBasicIso P hP f.unop).hom ≫
          (modulesSpecToSheaf.obj (tilde ((specPresheafFunctor.obj P).obj (.op ⊤)))).obj.map
            ((inducedFunctor (PrimeSpectrum.basicOpen (R := R))).op.map i)).hom
      erw [← Category.assoc, locToOpen_res, locBasicIso_comp,
        ← Category.assoc, locBasicIso_comp]
      exact congrArg ModuleCat.Hom.hom
        (tilde.toOpen_res ((specPresheafFunctor.obj P).obj (.op ⊤)) _ _ i.unop.hom).symm

private def locComparisonR (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom) :
    specPresheafFunctor.obj P ⟶
      (modulesSpecToSheaf.obj (tilde ((specPresheafFunctor.obj P).obj (.op ⊤)))).obj :=
  TopCat.Sheaf.restrictHomEquivHom _ _ PrimeSpectrum.isBasis_basic_opens (locBasisComparison P hP)

private lemma locComparisonR_app_basic (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom) (f : R) :
    (locComparisonR P hP).app (.op (PrimeSpectrum.basicOpen f)) = (locBasicIso P hP f).hom :=
  TopCat.Sheaf.extend_hom_app _ _ PrimeSpectrum.isBasis_basic_opens _ f

private def locComparison (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom) :
    P ⟶ (tilde ((specPresheafFunctor.obj P).obj (.op ⊤))).val :=
  PresheafOfModules.homMk
    (Functor.whiskerRight (locComparisonR P hP) (forget₂ (ModuleCat R) AddCommGrpCat))
    (fun U t m ↦ by
      let M := (specPresheafFunctor.obj P).obj (.op ⊤)
      let : Module (((Spec R).presheaf ⋙ forget₂ CommRingCat RingCat).obj U)
          ((tilde M).val.obj U) := ((tilde M).val.obj U).isModule
      apply TopCat.Presheaf.IsSheaf.section_ext (tilde M).isSheaf
      intro x hxU
      obtain ⟨V, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxU U.unop.2
      refine ⟨_, hfU, hxf, ?_⟩
      let i : PrimeSpectrum.basicOpen f ⟶ U.unop := homOfLE hfU
      have hn (z : P.obj U) :
          (locComparisonR P hP).app (.op (PrimeSpectrum.basicOpen f)) (P.map i.op z) =
            (tilde M).val.map i.op ((locComparisonR P hP).app U z) :=
        ConcreteCategory.congr_hom ((locComparisonR P hP).naturality i.op) z
      change (tilde M).val.map i.op ((locComparisonR P hP).app U (t • m)) =
        (tilde M).val.map i.op
          (t • (show (tilde M).val.obj U from (locComparisonR P hP).app U m))
      erw [← hn, P.map_smul, (tilde M).val.map_smul, ← hn]
      let A := (Spec R).presheaf.obj (.op (PrimeSpectrum.basicOpen f))
      let : Algebra R A := inferInstanceAs
        (Algebra R ((Spec.structureSheaf R).presheaf.obj (.op (PrimeSpectrum.basicOpen f))))
      let : IsLocalization (.powers f) A := inferInstanceAs
        (IsLocalization (.powers f)
          ((Spec.structureSheaf R).presheaf.obj (.op (PrimeSpectrum.basicOpen f))))
      let E := (specPresheafFunctor.obj P).obj (.op (PrimeSpectrum.basicOpen f))
      let F := (modulesSpecToSheaf.obj (tilde M)).obj.obj (.op (PrimeSpectrum.basicOpen f))
      let EA : Module A E := (P.obj (.op (PrimeSpectrum.basicOpen f))).isModule
      let FA : Module A F := ((tilde M).val.obj (.op (PrimeSpectrum.basicOpen f))).isModule
      let : @IsScalarTower R A E _ EA.toSMul E.isModule.toSMul :=
        IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      let : @IsScalarTower R A F _ FA.toSMul F.isModule.toSMul :=
        IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      exact (IsLocalization.linearMap_compatibleSMul (.powers f) A E F).map_smul
        ((locComparisonR P hP).app (.op (PrimeSpectrum.basicOpen f))).hom _ _)

private lemma locComparison_basic_bijective (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom) (f : R) :
    Function.Bijective ((locComparison P hP).app (.op (PrimeSpectrum.basicOpen f))) := by
  change Function.Bijective ((locComparisonR P hP).app (.op (PrimeSpectrum.basicOpen f)))
  rw [locComparisonR_app_basic]
  exact ConcreteCategory.bijective_of_isIso _

/-- **Affine `tilde` comparison for localized module presheaves**: if a presheaf of modules `P` on
`Spec R` has the property that restriction from `⊤` to every basic open `D(g)` is localization at
`.powers g`, then the sheafification of `P` is isomorphic to `tilde (P(⊤))`. -/
def isoTildeSheafificationOfIsLocalizedModule
    (P : PresheafOfModulesOfCommRing.{u} (Spec R).presheaf)
    (hP : ∀ g : Γ(Spec R, ⊤),
      IsLocalizedModule (.powers g) (P.map (homOfLE ((Spec R).basicOpen_le g)).op).hom) :
    (PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).obj P ≅
      tilde ((specPresheafFunctor.obj P).obj (.op ⊤)) := by
  let M := (specPresheafFunctor.obj P).obj (.op ⊤)
  have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Spec R))
      ((PresheafOfModules.toPresheaf _).map (locComparison P hP)) :=
    { equalizerSieve_mem := fun {U} a b h x hxU ↦ by
        obtain ⟨V, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
          PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxU U.unop.2
        refine ⟨_, homOfLE hfU, ?_, hxf⟩
        apply (locComparison_basic_bijective P hP f).1
        have hab : (locComparison P hP).app U a = (locComparison P hP).app U b := h
        have hnat (z : P.obj U) :
            (locComparison P hP).app (.op (PrimeSpectrum.basicOpen f))
              (show P.obj (.op (PrimeSpectrum.basicOpen f)) from P.map (homOfLE hfU).op z) =
              (tilde M).val.map (homOfLE hfU).op ((locComparison P hP).app U z) :=
          ConcreteCategory.congr_hom ((locComparisonR P hP).naturality (homOfLE hfU).op) z
        exact (hnat a).trans ((congrArg ((tilde M).val.map (homOfLE hfU).op) hab).trans
          (hnat b).symm) }
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (Spec R))
      ((PresheafOfModules.toPresheaf _).map (locComparison P hP)) :=
    { imageSieve_mem := fun {U} a x hxU ↦ by
        obtain ⟨V, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
          PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxU U.2
        exact ⟨_, homOfLE hfU,
          (locComparison_basic_bijective P hP f).2 ((tilde M).val.map (homOfLE hfU).op a), hxf⟩ }
  have : IsIso ((PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).map
      (locComparison P hP)) := by
    rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf _)]
    erw [NatIso.isIso_map_iff (PresheafOfModules.sheafificationCompToSheaf _)]
    exact ((Opens.grothendieckTopology (Spec R)).W_iff _).mp
      ((Opens.grothendieckTopology (Spec R)).W_of_isLocallyBijective
        ((PresheafOfModules.toPresheaf _).map (locComparison P hP)))
  exact asIso ((PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).map
      (locComparison P hP)) ≪≫
    TauCeti.SheafOfModules.sheafificationIso (Spec R).ringCatSheaf (tilde M)

end AffineTildeComparison

end

end AlgebraicGeometry.ProperFiniteness
