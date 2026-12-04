/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm

import all TauCeti.AlgebraicGeometry.LineBundle.Basic

import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
import TauCeti.AlgebraicGeometry.CartierDivisor.WeilComparison
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre

/-!
# Connected-Component Gluing and Dominant Curve Pullbacks

Establishes general algebraic-geometric gluing and divisor-pullback results for smooth proper
curves over fields:

1. `connectedComponent_isCurveOver_and_regular`: every connected component of a smooth proper curve
   over `k` is a regular proper integral curve (`IsCurveOver k`).
2. `surjective_pow_globalSectionsUnits_of_smoothProper_isAlgClosed`: surjectivity of `b ↦ b ^ p`
   on `Γ(X, ⊤)ˣ` over any algebraically closed field `k`.
3. `eq_one_of_forall_pullback_connectedComponentOpen`: joint injectivity of connected-component
   pullbacks on `LineBundleClass X`.
4. `classGroupEquivFunctionField_pullback_of_dominant`: for any dominant `k`-morphism `g : Y ⟶ X`
   between regular proper integral curves over `k`, `LineBundleClass.pullback g` corresponds to
   `Divisor.conormClassGroup`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

/-! ### Section 1: Connected-Component Gluing on Smooth Proper Curves -/

section ConnectedComponentGluing

/-- Structure morphism on a connected component `X.connectedComponentOpen x` over `Spec k`. -/
@[instance_reducible]
def connectedComponentOver (k : Type) [Field k] (X : Scheme.{0})
    [X.Over (Spec (.of k))] [LocallyConnectedSpace X] (x : X) :
    (X.connectedComponentOpen x).toScheme.Over (Spec (.of k)) :=
  ⟨(X.connectedComponentOpen x).ι ≫ (X ↘ Spec (.of k))⟩

/-- Every connected component of a smooth proper curve over a field `k` is a regular proper
integral curve (`IsCurveOver k`). -/
theorem connectedComponent_isCurveOver_and_regular {k : Type} [Field k] (X : Scheme.{0})
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] (x : X) :
    have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    let _ := connectedComponentOver k X x
    let C := (X.connectedComponentOpen x).toScheme
    C.IsCurveOver k ∧ (∀ y : C, IsRegularLocalRing (C.presheaf.stalk y)) := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let _ := connectedComponentOver k X x
  let C := (X.connectedComponentOpen x).toScheme
  have _ : ConnectedSpace C := Scheme.connectedSpace_connectedComponentOpen X x
  have _ : IsClosedImmersion (X.connectedComponentOpen x).ι :=
    Scheme.isClosedImmersion_connectedComponentOpen_ι X x
  have _ : IsProper (C ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper ((X.connectedComponentOpen x).ι ≫ (X ↘ Spec (.of k))))
  have _ : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      ((X.connectedComponentOpen x).ι ≫ (X ↘ Spec (.of k))))
  have _ : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have hreg : ∀ y : C, IsRegularLocalRing (C.presheaf.stalk y) :=
    isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of k))
  have _ : IsIntegral C := isIntegral_of_connected_of_isRegularLocalRing_stalk C
  have hdim : topologicalKrullDim C = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
  exact ⟨⟨hdim⟩, hreg⟩

private lemma connectedComponentOpen_range_inf_eq_bot {X : Scheme.{0}} [LocallyConnectedSpace X]
    {s₁ s₂ : Set.range (X.connectedComponentOpen)} (hne : s₁ ≠ s₂) :
    s₁.1 ⊓ s₂.1 = ⊥ := by
  obtain ⟨U₁, x₁, rfl⟩ := s₁
  obtain ⟨U₂, x₂, rfl⟩ := s₂
  ext z
  constructor
  · rintro ⟨hz₁, hz₂⟩
    exfalso
    have hz₁' : z ∈ connectedComponent x₁ := by
      have : z ∈ (X.connectedComponentOpen x₁ : Set X) := hz₁
      rwa [Scheme.coe_connectedComponentOpen] at this
    have hz₂' : z ∈ connectedComponent x₂ := by
      have : z ∈ (X.connectedComponentOpen x₂ : Set X) := hz₂
      rwa [Scheme.coe_connectedComponentOpen] at this
    have h1 := connectedComponent_eq hz₁'
    have h2 := connectedComponent_eq hz₂'
    apply hne
    apply Subtype.ext
    apply SetLike.ext'
    rw [Scheme.coe_connectedComponentOpen, Scheme.coe_connectedComponentOpen, h1, ← h2]
  · intro hz
    exact False.elim hz

private lemma connectedComponentOpen_range_iSup_eq_top (X : Scheme.{0}) [LocallyConnectedSpace X] :
    (⊤ : X.Opens) ≤ ⨆ s : Set.range (X.connectedComponentOpen), s.1 := by
  intro x _
  refine Opens.mem_iSup.mpr ⟨⟨X.connectedComponentOpen x, x, rfl⟩, ?_⟩
  rw [← SetLike.mem_coe, Scheme.coe_connectedComponentOpen]
  exact mem_connectedComponent

private lemma ringEquiv_sections_connectedComponent {k : Type} [Field k] [IsAlgClosed k]
    (X : Scheme.{0}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] (x : X) :
    have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    Nonempty (k ≃+* Γ(X, X.connectedComponentOpen x)) := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let _ := connectedComponentOver k X x
  obtain ⟨hC, _⟩ := connectedComponent_isCurveOver_and_regular (k := k) X x
  have _ : IsIntegral (X.connectedComponentOpen x).toScheme := hC.toIsIntegral
  have _ : IsProper ((X.connectedComponentOpen x).toScheme ↘ Spec (.of k)) := hC.toIsProper
  have _ : ConnectedSpace (X.connectedComponentOpen x).toScheme :=
    Scheme.connectedSpace_connectedComponentOpen X x
  have hbij := (X.connectedComponentOpen x).toScheme
    |>.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace k
  let e1 : k ≃+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let e2 : Γ(Spec (.of k), ⊤) ≃+* Γ((X.connectedComponentOpen x).toScheme, ⊤) :=
    RingEquiv.ofBijective (((X.connectedComponentOpen x).toScheme ↘ Spec (.of k)).appTop.hom) hbij
  let e3 : Γ((X.connectedComponentOpen x).toScheme, ⊤) ≃+* Γ(X, X.connectedComponentOpen x) :=
    ((X.connectedComponentOpen x).topIso).commRingCatIsoToRingEquiv
  exact ⟨(e1.trans e2).trans e3⟩

/-- **Surjectivity of `b ↦ b ^ p` on `Γ(X, ⊤)ˣ` for any smooth proper curve over an algebraically
closed field**: glued component-by-component from `Γ(C, ⊤) ≃+* k`. -/
theorem surjective_pow_globalSectionsUnits_of_smoothProper_isAlgClosed {k : Type} [Field k]
    [IsAlgClosed k] (X : Scheme.{0}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] {p : ℕ} (hp : 0 < p)
    (a : Γ(X, ⊤)ˣ) : ∃ b : Γ(X, ⊤)ˣ, b ^ p = a := by
  classical
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let ι := Set.range (X.connectedComponentOpen)
  let U : ι → X.Opens := Subtype.val
  have hcov : (⊤ : X.Opens) ≤ ⨆ c, U c := connectedComponentOpen_range_iSup_eq_top X
  have hroot : ∀ c : ι,
      ∃ u : Γ(X, U c)ˣ, (u : Γ(X, U c)) ^ p = X.presheaf.map (homOfLE le_top).op (a : Γ(X, ⊤)) := by
    rintro ⟨V, x, rfl⟩
    obtain ⟨e⟩ := ringEquiv_sections_connectedComponent (k := k) X x
    let ac : Γ(X, X.connectedComponentOpen x)ˣ :=
      Units.map (X.presheaf.map (homOfLE le_top).op).hom.toMonoidHom a
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e.symm (ac : Γ(X, X.connectedComponentOpen x)))
      hp
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne'] at hr
      have hac0 : (ac : Γ(X, X.connectedComponentOpen x)) = 0 := by
        have h := congrArg e hr.symm
        simp at h
      exact ac.ne_zero hac0
    refine ⟨Units.map e.toRingHom.toMonoidHom (Units.mk0 r hr0), ?_⟩
    change (e r) ^ p = X.presheaf.map (homOfLE le_top).op (a : Γ(X, ⊤))
    rw [← map_pow, hr, e.apply_symm_apply]
    rfl
  choose u hu using hroot
  have hcompat : ∀ (sf : ∀ c : ι, Γ(X, U c)),
      TopCat.Presheaf.IsCompatible X.presheaf U sf := fun sf c₁ c₂ ↦ by
    by_cases h : c₁ = c₂
    · subst h; rfl
    · have hbot : U c₁ ⊓ U c₂ = ⊥ := connectedComponentOpen_range_inf_eq_bot h
      have _ : Subsingleton Γ(X, U c₁ ⊓ U c₂) := by
        rw [hbot]; exact inferInstance
      exact Subsingleton.elim _ _
  obtain ⟨b, hb, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcov
    (fun c ↦ (u c : Γ(X, U c))) (hcompat _)
  obtain ⟨bInv, hbInv, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcov
    (fun c ↦ (((u c)⁻¹ : Γ(X, U c)ˣ) : Γ(X, U c))) (hcompat _)
  have hmul : b * bInv = 1 := by
    obtain ⟨_, _, huniq1⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcov
      (fun _ ↦ (1 : Γ(X, _))) (hcompat _)
    have h1 := huniq1 (b * bInv) fun c ↦ by
      rw [map_mul, hb c, hbInv c, Units.mul_inv]
    have h2 := huniq1 1 fun _ ↦ map_one _
    exact h1.trans h2.symm
  have hmul' : bInv * b = 1 := mul_comm b bInv ▸ hmul
  let bUnit : Γ(X, ⊤)ˣ := ⟨b, bInv, hmul, hmul'⟩
  refine ⟨bUnit, Units.ext ?_⟩
  change b ^ p = (a : Γ(X, ⊤))
  obtain ⟨_, _, huniqA⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcov
    (fun _ ↦ X.presheaf.map (homOfLE le_top).op (a : Γ(X, ⊤))) (hcompat _)
  have h1 := huniqA (b ^ p) fun c ↦ by rw [map_pow, hb c, hu c]
  have h2 := huniqA (a : Γ(X, ⊤)) fun _ ↦ rfl
  exact h1.trans h2.symm

/-- **Joint Injectivity of Connected-Component Pullbacks on `Pic(X)`**: a line bundle on a locally
Noetherian scheme `X` is trivial if its pullback to every connected component
`X.connectedComponentOpen x` is trivial. -/
theorem eq_one_of_forall_pullback_connectedComponentOpen {X : Scheme.{0}} [IsLocallyNoetherian X]
    (L : LineBundleClass X)
    (hL : ∀ x : X, LineBundleClass.pullback (X.connectedComponentOpen x).ι L = 1) : L = 1 := by
  classical
  obtain ⟨ℳ, rfl⟩ := LineBundleClass.mk_surjective L
  let ι := Set.range (X.connectedComponentOpen)
  let U : ι → X.Opens := Subtype.val
  have hcov : (⊤ : X.Opens) ≤ ⨆ c, U c := connectedComponentOpen_range_iSup_eq_top X
  have hbasis : ∀ c : ι, ∃ s : Γ(ℳ.obj, U c),
      ∀ (W : X.Opens) (i : W ⟶ U c),
        Function.Bijective fun r : Γ(X, W) ↦ r • ℳ.obj.presheaf.map i.op s := by
    rintro ⟨V, x, rfl⟩
    have htriv : LineBundleClass.pullback (X.connectedComponentOpen x).ι (LineBundleClass.mk ℳ) =
        1 := hL x
    rw [LineBundleClass.pullback_mk, ← LineBundleClass.mk_trivial,
      LineBundleClass.mk_eq_mk_iff] at htriv
    obtain ⟨ePull⟩ := htriv
    let C := (X.connectedComponentOpen x).toScheme
    let uC : C.Modules := SheafOfModules.unit C.ringCatSheaf
    let eRestr : uC ≅
        (Scheme.Modules.restrictFunctor (X.connectedComponentOpen x).ι).obj ℳ.obj :=
      (TauCeti.SheafOfModules.freePUnitIsoUnit C.ringCatSheaf).symm ≪≫
        (eqToIso (InvertibleSheaf.trivial_obj C)).symm ≪≫ ePull.symm ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback (X.connectedComponentOpen x).ι).symm.app ℳ.obj)
    let sTop : Γ((Scheme.Modules.restrictFunctor (X.connectedComponentOpen x).ι).obj ℳ.obj, ⊤) :=
      Scheme.Modules.Hom.app eRestr.hom ⊤ (1 : Γ(C, ⊤))
    have eTopEq :
        (X.connectedComponentOpen x).ι ''ᵁ (⊤ : C.Opens) = X.connectedComponentOpen x := by
      ext y; simp [Scheme.Hom.opensRange]
    let s : Γ(ℳ.obj, X.connectedComponentOpen x) :=
      ℳ.obj.presheaf.map (eqToHom eTopEq.symm).op sTop
    refine ⟨s, fun W i ↦ ?_⟩
    let W' : C.Opens := (X.connectedComponentOpen x).ι ⁻¹ᵁ W
    have hW' : (X.connectedComponentOpen x).ι ''ᵁ W' = W := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy
        exact ⟨⟨y, i.le hy⟩, hy, rfl⟩
    let rIso : Γ(C, W') ≃+* Γ(X, W) :=
      (((X.connectedComponentOpen x).ι.appIso W').symm ≪≫
        X.presheaf.mapIso (eqToIso hW'.symm).op).commRingCatIsoToRingEquiv
    have hbijApp : Function.Bijective (Scheme.Modules.Hom.app eRestr.hom W') :=
      (ConcreteCategory.isIso_iff_bijective _).mp
        ((Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance) W')
    have hsmul_eq : ∀ q : Γ(C, W'),
        Scheme.Modules.Hom.app eRestr.hom W' q =
          (X.presheaf.map (eqToHom hW').op (rIso q)) •
            ℳ.obj.presheaf.map (eqToHom hW' ≫ i ≫ eqToHom eTopEq.symm).op sTop := by
      intro q
      let qU : Γ(uC, W') := q
      let oneC : Γ(uC, ⊤) := (1 : Γ(C, ⊤))
      have h1 : qU = q • uC.presheaf.map (homOfLE le_top).op oneC := by
        change q = q * C.presheaf.map (homOfLE le_top).op (1 : Γ(C, ⊤))
        rw [map_one, mul_one]
      have hsm : Scheme.Modules.Hom.app eRestr.hom W' qU =
          q • Scheme.Modules.Hom.app eRestr.hom W' (uC.presheaf.map (homOfLE le_top).op oneC) := by
        rw [h1, Scheme.Modules.Hom.app_smul]
      refine hsm.trans ?_
      have hnat := PresheafOfModules.naturality_apply eRestr.hom.val (homOfLE (le_top : W' ≤ ⊤)).op
        oneC
      change q • (eRestr.hom.val.app (op W')) (uC.val.map (homOfLE (le_top : W' ≤ ⊤)).op oneC) = _
      rw [hnat]
      have hrq : X.presheaf.map (eqToHom hW').op (rIso q) =
          ((X.connectedComponentOpen x).ι.appIso W').inv q := by
        change X.presheaf.map (eqToHom hW').op
          (X.presheaf.map (eqToHom hW'.symm).op
            (((X.connectedComponentOpen x).ι.appIso W').inv q)) = _
        rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp]
        simp
      rw [hrq]
      rfl
    let mIso : Γ(ℳ.obj, (X.connectedComponentOpen x).ι ''ᵁ W') ≃ Γ(ℳ.obj, W) :=
      ((ℳ.obj.presheaf ⋙ forget AddCommGrpCat).mapIso (eqToIso hW'.symm).op).toEquiv
    have hcomp : (fun r : Γ(X, W) ↦ r • ℳ.obj.presheaf.map i.op s) ∘ rIso =
        mIso ∘ (Scheme.Modules.Hom.app eRestr.hom W') := by
      funext q
      change (rIso q) • ℳ.obj.presheaf.map i.op
          (ℳ.obj.presheaf.map (eqToHom eTopEq.symm).op sTop) =
        ℳ.obj.presheaf.map (eqToHom hW'.symm).op (Scheme.Modules.Hom.app eRestr.hom W' q)
      rw [hsmul_eq q, Scheme.Modules.map_smul]
      congr 1
      · rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp]
        simp
      · change (ℳ.obj.presheaf.map (eqToHom eTopEq.symm).op ≫ ℳ.obj.presheaf.map i.op) sTop =
          (ℳ.obj.presheaf.map (eqToHom hW' ≫ i ≫ eqToHom eTopEq.symm).op ≫
            ℳ.obj.presheaf.map (eqToHom hW'.symm).op) sTop
        rw [← ℳ.obj.presheaf.map_comp, ← ℳ.obj.presheaf.map_comp, ← op_comp, ← op_comp]
        simp
    have hcomp_bij : Function.Bijective ((fun r : Γ(X, W) ↦ r • ℳ.obj.presheaf.map i.op s) ∘
        rIso) := by
      rw [hcomp]; exact mIso.bijective.comp hbijApp
    exact (Function.Bijective.of_comp_iff _ rIso.bijective).mp hcomp_bij
  choose sf hsf using hbasis
  let Fℳ : TopCat.Sheaf Type _ :=
    ⟨ℳ.obj.presheaf ⋙ forget AddCommGrpCat,
      (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mp ℳ.obj.isSheaf⟩
  have hcompat : TopCat.Presheaf.IsCompatible Fℳ.1 U sf := fun c₁ c₂ ↦ by
    by_cases h : c₁ = c₂
    · subst h; rfl
    · have hbot : U c₁ ⊓ U c₂ = ⊥ := connectedComponentOpen_range_inf_eq_bot h
      have hsubR : Subsingleton Γ(X, U c₁ ⊓ U c₂) := by
        rw [hbot]; exact inferInstance
      have h10 : (1 : Γ(X, U c₁ ⊓ U c₂)) = 0 := Subsingleton.elim 1 0
      have hzero : ∀ m : Γ(ℳ.obj, U c₁ ⊓ U c₂), m = 0 := fun m ↦ by
        rw [← one_smul Γ(X, U c₁ ⊓ U c₂) m, h10, zero_smul]
      exact (hzero _).trans (hzero _).symm
  obtain ⟨t, ht, _⟩ := Fℳ.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcov sf hcompat
  let φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ ℳ.obj :=
    ℳ.obj.unitHomEquivTop.symm t
  have hIso : IsIso φ := by
    refine Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun x ↦ ?_
    let c : ι := ⟨X.connectedComponentOpen x, x, rfl⟩
    have hxc : x ∈ U c := by
      change x ∈ X.connectedComponentOpen x
      rw [← SetLike.mem_coe, Scheme.coe_connectedComponentOpen]
      exact mem_connectedComponent
    let oneU : Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), U c) := (1 : Γ(X, U c))
    refine ⟨U c, hxc, oneU, fun W i ↦ ?_⟩
    have hφ1 : Scheme.Modules.Hom.app φ (U c) oneU = sf c := by
      change (ℳ.obj.unitHomEquivTop.symm t).val.app (op (U c)) (1 : Γ(X, U c)) = sf c
      rw [Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul]
      exact ht c
    rw [hφ1]
    exact hsf c W i
  rw [← LineBundleClass.mk_trivial, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(asIso φ).symm ≪≫ (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf).symm ≪≫
    (eqToIso (InvertibleSheaf.trivial_obj X)).symm⟩

end ConnectedComponentGluing

/-! ### Section 2: Dominant Curve Morphism Pullback and `Divisor.conormClassGroup` -/

section DominantCurvePullback

/-- Any `k`-algebra extension between two algebraic function fields over `k` is finite. -/
theorem finiteDimensional_of_isFunctionField {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    (hE : IsFunctionField k E) (hF : IsFunctionField k F) : FiniteDimensional E F := by
  obtain ⟨x, hx⟩ := hE.exists_transcendental
  have hxt : Transcendental k (algebraMap E F x) := by
    intro halg
    obtain ⟨p, hp0, hpe⟩ := halg
    refine hx ⟨p, hp0, ?_⟩
    apply (algebraMap E F).injective
    rw [map_zero]
    change (IsScalarTower.toAlgHom k E F) (Polynomial.aeval x p) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hpe
  have _ : FiniteDimensional k⟮algebraMap E F x⟯ F := hF.finiteDimensional_adjoin hxt
  have hmem_range : ∀ z : k⟮algebraMap E F x⟯, ∃ e : E, algebraMap E F e = z.1 := fun z ↦ by
    have hle : k⟮algebraMap E F x⟯ ≤ (IsScalarTower.toAlgHom k E F).fieldRange :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨x, rfl⟩)
    exact hle z.2
  let ι : k⟮algebraMap E F x⟯ →+* E :=
    { toFun := fun z ↦ Classical.choose (hmem_range z)
      map_one' := (algebraMap E F).injective <| by
        rw [map_one, Classical.choose_spec (hmem_range 1)]; rfl
      map_mul' := fun a b ↦ (algebraMap E F).injective <| by
        rw [map_mul, Classical.choose_spec (hmem_range (a * b)),
          Classical.choose_spec (hmem_range a), Classical.choose_spec (hmem_range b)]; rfl
      map_zero' := (algebraMap E F).injective <| by
        rw [map_zero, Classical.choose_spec (hmem_range 0)]; rfl
      map_add' := fun a b ↦ (algebraMap E F).injective <| by
        rw [map_add, Classical.choose_spec (hmem_range (a + b)),
          Classical.choose_spec (hmem_range a), Classical.choose_spec (hmem_range b)]; rfl }
  let _ : Algebra k⟮algebraMap E F x⟯ E := ι.toAlgebra
  have _ : IsScalarTower k⟮algebraMap E F x⟯ E F :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (Classical.choose_spec (hmem_range z)).symm
  exact Module.Finite.of_restrictScalars_finite k⟮algebraMap E F x⟯ E F

private lemma uniqueFactorizationMonoid_stalk_of_isCurveOver {k : Type} [Field k]
    {X : Scheme.{0}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  by_cases hx : x = genericPoint X
  · subst hx
    exact inferInstanceAs (UniqueFactorizationMonoid X.functionField)
  · have hco : coheight x = 1 :=
      (Scheme.coheight_eq_one_iff_ne_genericPoint
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le).mpr hx
    have _ : IsDiscreteValuationRing (X.presheaf.stalk x) :=
      CodimensionOnePoint.isDiscreteValuationRing_stalk (⟨x, hco⟩ : CodimensionOnePoint X)
    exact PrincipalIdealRing.to_uniqueFactorizationMonoid

/-- **Dominant Curve Pullback Commutes with `Divisor.conormClassGroup`**: for any dominant
`k`-morphism `g : Y ⟶ X` between regular proper integral curves over `k`, pulling back line
bundles along `g` corresponds under `Pic(·) ≃ Cl(·) ≃ Cl(k(·))` to `Divisor.conormClassGroup`. -/
theorem classGroupEquivFunctionField_pullback_of_dominant {k : Type} [Field k]
    {X Y : Scheme.{0}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [X.IsCurveOver k] [Y.IsCurveOver k]
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
    (g : Y ⟶ X) [IsDominant g] (hg : g ≫ (X ↘ Spec (.of k)) = Y ↘ Spec (.of k)) :
    let _ : Algebra X.functionField Y.functionField := g.functionFieldMap.hom.toAlgebra
    have _ : IsScalarTower k X.functionField Y.functionField := by
      refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
      change algebraMap k Y.functionField c =
        g.functionFieldMap.hom (algebraMap k X.functionField c)
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_eq_comp_appLE k X ⊤,
        Scheme.baseRingToFunctionField_eq_comp_appLE k Y ⊤]
      have hg_app := congr($(g.germToFunctionField_functionFieldMap ⊤)
        ((X ↘ Spec (.of k)).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of k)).inv c)))
      simp only [CommRingCat.comp_apply] at hg_app
      change Y.germToFunctionField ⊤
          ((Y ↘ Spec (.of k)).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of k)).inv c)) =
        g.functionFieldMap.hom (X.germToFunctionField ⊤
          ((X ↘ Spec (.of k)).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of k)).inv c)))
      have hcomp := congr($(Scheme.Hom.appLE_comp_appLE g (X ↘ Spec (.of k)) ⊤ ⊤ (g ⁻¹ᵁ ⊤)
        le_top le_rfl) ((Scheme.ΓSpecIso (.of k)).inv c))
      simp only [CommRingCat.comp_apply, Scheme.Hom.appLE_eq_app] at hcomp
      have hgle : ∀ (pf : g ⁻¹ᵁ ⊤ ≤ (g ≫ X ↘ Spec (.of k)) ⁻¹ᵁ ⊤),
          Y.germToFunctionField ⊤
            ((Y ↘ Spec (.of k)).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of k)).inv c)) =
          Y.germToFunctionField (g ⁻¹ᵁ ⊤)
            ((g ≫ X ↘ Spec (.of k)).appLE ⊤ (g ⁻¹ᵁ ⊤) pf ((Scheme.ΓSpecIso (.of k)).inv c)) := by
        rw [hg]
        intro pf
        have hres := Y.presheaf.germ_res_apply (homOfLE (le_top : g ⁻¹ᵁ ⊤ ≤ ⊤))
          (genericPoint Y) (Scheme.genericPoint_mem _)
          ((Y ↘ Spec (.of k)).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of k)).inv c))
        have htopY : (⊤ : Y.Opens) ≤ (Y ↘ Spec (.of k)) ⁻¹ᵁ ⊤ := by simp
        have hmap := congr($(Scheme.Hom.appLE_map (Y ↘ Spec (.of k)) htopY
          (homOfLE (le_top : g ⁻¹ᵁ ⊤ ≤ ⊤)).op) ((Scheme.ΓSpecIso (.of k)).inv c))
        exact hres.symm.trans (congrArg (Y.germToFunctionField (g ⁻¹ᵁ ⊤)) hmap)
      exact (hgle _).trans ((congrArg (Y.germToFunctionField (g ⁻¹ᵁ ⊤)) hcomp.symm).trans
        hg_app.symm)
    have _ : FiniteDimensional X.functionField Y.functionField :=
      finiteDimensional_of_isFunctionField (Scheme.IsCurveOver.isFunctionField (X := X) (k := k))
        (Scheme.IsCurveOver.isFunctionField (X := Y) (k := k))
    have _ : Algebra.IsIntegral X.functionField Y.functionField :=
      Algebra.IsIntegral.of_finite X.functionField Y.functionField
    have _ : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
    have _ : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian k Y
    have _ : X.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
    have _ : Y.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from (Y ↘ Spec (.of k))]; infer_instance⟩
    have _ : Fact (∀ x : X, coheight x ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
    have _ : Fact (∀ y : Y, coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
    have _ : ∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
      fun _ ↦ inferInstance
    have _ : ∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y)) :=
      fun _ ↦ inferInstance
    let hexX := Scheme.IsCurveOver.valuativeCriterion_existence k X
    let hexY := Scheme.IsCurveOver.valuativeCriterion_existence k Y
    let hFX := Scheme.IsCurveOver.isFunctionField (X := X) (k := k)
    let hFY := Scheme.IsCurveOver.isFunctionField (X := Y) (k := k)
    ∀ a : Additive (LineBundleClass X),
      SchemeWeilDivisor.classGroupEquivFunctionField hexY
          (Scheme.IsCurveOver.coheight_le_one (k := k)) hFY
          ((SchemeWeilDivisor.classGroupAddEquivLineBundleClass Y).symm
            ((LineBundleClass.pullbackHom g).toAdditive a)) =
        Divisor.conormClassGroup k Y.functionField hFX hFY
          (SchemeWeilDivisor.classGroupEquivFunctionField hexX
            (Scheme.IsCurveOver.coheight_le_one (k := k)) hFX
            ((SchemeWeilDivisor.classGroupAddEquivLineBundleClass X).symm a)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hexX hexY hFX hFY
  have _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    uniqueFactorizationMonoid_stalk_of_isCurveOver (k := k)
  have _ : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y) :=
    uniqueFactorizationMonoid_stalk_of_isCurveOver (k := k)
  have hX : ∀ x : X, coheight x ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  have hY : ∀ y : Y, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  let lhs : Additive (LineBundleClass X) →+ (Place.orderSystem hFY).ClassGroup :=
    (SchemeWeilDivisor.classGroupEquivFunctionField hexY hY hFY).toAddMonoidHom.comp
      ((SchemeWeilDivisor.classGroupAddEquivLineBundleClass Y).symm.toAddMonoidHom.comp
        (LineBundleClass.pullbackHom g).toAdditive)
  let rhs : Additive (LineBundleClass X) →+ (Place.orderSystem hFY).ClassGroup :=
    (Divisor.conormClassGroup k Y.functionField hFX hFY).comp
      ((SchemeWeilDivisor.classGroupEquivFunctionField hexX hX hFX).toAddMonoidHom.comp
        (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X).symm.toAddMonoidHom)
  suffices hEq : lhs = rhs from fun a ↦ DFunLike.congr_fun hEq a
  have hgen : ∀ η : CodimensionOnePoint X,
      lhs (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X
          ((WeilDivisor.OrderSystem.ofScheme X).divisorClass (Finsupp.single η 1))) =
        rhs (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X
          ((WeilDivisor.OrderSystem.ofScheme X).divisorClass (Finsupp.single η 1))) := by
    intro η
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩
    have hI : I.IsEffectiveCartier :=
      Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton η.2
    have hI' : (I.comap g).IsEffectiveCartier := by
      rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
      intro y
      obtain ⟨U, hyU, a, ha, hIa⟩ :=
        (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI (g y)
      obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (g ⁻¹ᵁ U.1).isOpen
      have _ : Nonempty U.1 := ⟨⟨g y, hyU⟩⟩
      have _ : Nonempty V := ⟨⟨y, hyV⟩⟩
      let c : Γ(Y, V) := g.appLE U.1 V hVU a
      have ha0 : a ≠ 0 := by
        intro h0
        have hnz := Scheme.isSMulRegular_iff_germToFunctionField_ne_zero.mp ha
        exact hnz (by rw [h0, map_zero])
      have hc0 : c ≠ 0 := fun h0 ↦ ha0 (g.appLE_injective_of_isDominant U.1 V hVU (h0.trans
        (map_zero _).symm))
      have hc : IsSMulRegular Γ(Y, V) c := IsSMulRegular.of_ne_zero hc0
      refine ⟨⟨V, hV⟩, hyV, c, hc, ?_⟩
      rw [Scheme.IdealSheafData.ideal_comap_of_le I g U ⟨V, hV⟩ hVU, hIa, Ideal.map_span,
        Set.image_singleton]
    have hη_cls : SchemeWeilDivisor.classGroupAddEquivLineBundleClass X
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass (Finsupp.single η 1)) =
        Additive.ofMul (LineBundleClass.primeDivisorClass η) := by
      rw [SchemeWeilDivisor.classGroupAddEquivLineBundleClass_apply,
        SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass]
      congr 1
      rw [← Scheme.CartierDivisor.toWeilDivisor_ofEffectiveCartier_vanishingIdeal_closure_singleton
          η, ← Scheme.CartierDivisor.toLineBundleClass_eq_toWeilDivisor hX,
        Scheme.CartierDivisor.toLineBundleClass_ofEffectiveCartier,
        LineBundleClass.primeDivisorClass_def]
    have hpull_cls : (LineBundleClass.pullbackHom g).toAdditive
        (Additive.ofMul (LineBundleClass.primeDivisorClass η)) =
        SchemeWeilDivisor.classGroupAddEquivLineBundleClass Y
          ((WeilDivisor.OrderSystem.ofScheme Y).divisorClass
            (Scheme.CartierDivisor.ofEffectiveCartier hI').toWeilDivisor) := by
      rw [SchemeWeilDivisor.classGroupAddEquivLineBundleClass_apply,
        SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass]
      apply Additive.toMul.injective
      simp only [MonoidHom.coe_toAdditive, Function.comp_apply, toMul_ofMul,
        LineBundleClass.pullbackHom_apply]
      rw [LineBundleClass.primeDivisorClass_def, LineBundleClass.pullback_inv,
        hI.pullback_mk_toInvertibleSheaf hI',
        ← Scheme.CartierDivisor.toLineBundleClass_ofEffectiveCartier hI',
        Scheme.CartierDivisor.toLineBundleClass_eq_toWeilDivisor hY]
    have hLHS : lhs (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X
          ((WeilDivisor.OrderSystem.ofScheme X).divisorClass (Finsupp.single η 1))) =
        (Place.orderSystem hFY).divisorClass
          (SchemeWeilDivisor.equivFunctionFieldDivisor hexY hY
            (Scheme.CartierDivisor.ofEffectiveCartier hI').toWeilDivisor) := by
      dsimp only [lhs]
      rw [hη_cls, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hpull_cls]
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      exact SchemeWeilDivisor.classGroupEquivFunctionField_divisorClass hexY hY hFY _
    have hRHS : rhs (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X
          ((WeilDivisor.OrderSystem.ofScheme X).divisorClass (Finsupp.single η 1))) =
        (Place.orderSystem hFY).divisorClass
          (Divisor.conorm k Y.functionField
            (WeilDivisor.ofPoint (X.toPlace (k := k) (η : X)))) := by
      dsimp only [rhs]
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      rw [SchemeWeilDivisor.classGroupEquivFunctionField_divisorClass,
        Divisor.conormClassGroup_divisorClass]
      congr 2
      have hsing : (Finsupp.single η 1 : SchemeWeilDivisor X) = WeilDivisor.ofPoint η := by
        rw [WeilDivisor.single_eq_zsmul_ofPoint, one_zsmul]
      rw [hsing]
      exact SchemeWeilDivisor.equivFunctionFieldDivisor_ofPoint hexX hX η
    rw [hLHS, hRHS]
    congr 1
    refine WeilDivisor.ext fun P ↦ ?_
    obtain ⟨y, rfl⟩ := (CodimensionOnePoint.equivPlace hexY hY).surjective P
    rw [CodimensionOnePoint.equivPlace_apply,
      SchemeWeilDivisor.coeff_equivFunctionFieldDivisor_toPlace, Divisor.coeff_conorm]
    have hgy_ne_gen : g (y : Y) ≠ genericPoint X := by
      obtain ⟨z, hz⟩ : ∃ z : X.functionField,
          g.functionFieldMap z ∉ (Y.toPlace (k := k) (y : Y)).integers := by
        by_contra! hall
        exact ((Y.toPlace (k := k) (y : Y)).restrict k X.functionField).integers_ne_top
          (eq_top_iff.mpr fun z _ ↦
            (Place.mem_integers_restrict_iff k _ _ z).mpr (hall z))
      exact g.ne_genericPoint_of_functionFieldMap_notMem_toPlace_integers (k := k) (y : Y) hz
    have hgy_codim : coheight (g (y : Y)) = 1 :=
      (Scheme.coheight_eq_one_iff_ne_genericPoint
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le).mpr hgy_ne_gen
    let gy : CodimensionOnePoint X := ⟨g (y : Y), hgy_codim⟩
    have hres : (Y.toPlace (k := k) (y : Y)).restrict k X.functionField =
        X.toPlace (k := k) (gy : X) := by
      refine (Place.restrict_eq_iff_integers_le k _ _ _).mpr fun z hz ↦ ?_
      obtain ⟨a, rfl⟩ :=
        (X.mem_toPlace_integers_iff_exists_stalk (k := k) (gy : X) z).mp hz
      exact g.functionFieldMap_algebraMap_mem_toPlace_integers (k := k) (y : Y) a
    obtain ⟨U, hyU, a, ha, hIa⟩ :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI (g (y : Y))
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (g ⁻¹ᵁ U.1).isOpen
    have : Nonempty U.1 := ⟨⟨g (y : Y), hyU⟩⟩
    have : Nonempty V := ⟨⟨y, hyV⟩⟩
    let c : Γ(Y, V) := g.appLE U.1 V hVU a
    have ha0 : a ≠ 0 := fun h0 ↦
      (Scheme.isSMulRegular_iff_germToFunctionField_ne_zero.mp ha) (by rw [h0, map_zero])
    have hc0 : c ≠ 0 := fun h0 ↦
      ha0 (g.appLE_injective_of_isDominant U.1 V hVU (h0.trans (map_zero _).symm))
    have hIc : (I.comap g).ideal ⟨V, hV⟩ = Ideal.span {c} := by
      rw [Scheme.IdealSheafData.ideal_comap_of_le I g U ⟨V, hV⟩ hVU, hIa, Ideal.map_span,
        Set.image_singleton]
    have hf_ne : Y.germToFunctionField V c ≠ 0 :=
      Scheme.isSMulRegular_iff_germToFunctionField_ne_zero.mp (IsSMulRegular.of_ne_zero hc0)
    let fY : Y.functionFieldˣ := Units.mk0 (Y.germToFunctionField V c) hf_ne
    have hcoef := Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord
      (Scheme.CartierDivisor.ofEffectiveCartier hI') y hyV fY
      (Scheme.CartierDivisor.ofEffectiveCartier_restrict hI' ⟨V, hV⟩
        (IsSMulRegular.of_ne_zero hc0) hIc rfl).symm
    have hgff : Y.germToFunctionField V c =
        algebraMap X.functionField Y.functionField (X.germToFunctionField U.1 a) := by
      have h1 := congr($(g.germToFunctionField_functionFieldMap U.1) a)
      simp only [CommRingCat.comp_apply] at h1
      change Y.germToFunctionField V (g.appLE U.1 V hVU a) = _
      have hcomp_app : g.appLE U.1 V hVU =
          g.app U.1 ≫ Y.presheaf.map (homOfLE (show V ≤ g ⁻¹ᵁ U.1 from hVU)).op := rfl
      have hresV : Y.germToFunctionField V (g.appLE U.1 V hVU a) =
          Y.germToFunctionField (g ⁻¹ᵁ U.1) (g.app U.1 a) := by
        rw [hcomp_app, CommRingCat.comp_apply]
        exact Y.presheaf.germ_res_apply (homOfLE (show V ≤ g ⁻¹ᵁ U.1 from hVU))
          (genericPoint Y) (Scheme.genericPoint_mem _) (g.app U.1 a)
      exact hresV.trans h1.symm
    rw [hcoef, ← CodimensionOnePoint.toPlace_ord (k := k) y, Units.val_mk0, hgff,
      Place.ord_algebraMap_restrict k X.functionField (Y.toPlace (k := k) (y : Y)), hres]
    have hfa_ne : X.germToFunctionField U.1 a ≠ 0 :=
      Scheme.isSMulRegular_iff_germToFunctionField_ne_zero.mp ha
    let fX : X.functionFieldˣ := Units.mk0 (X.germToFunctionField U.1 a) hfa_ne
    have hordX : (X.toPlace (k := k) (gy : X)).ord (X.germToFunctionField U.1 a) =
        (WeilDivisor.ofPoint (X.toPlace (k := k) (η : X))).coeff (X.toPlace (k := k) (gy : X)) := by
      rw [CodimensionOnePoint.toPlace_ord (k := k) gy]
      have hcx := Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord
        (Scheme.CartierDivisor.ofEffectiveCartier hI) gy hyU fX
        (Scheme.CartierDivisor.ofEffectiveCartier_restrict hI U ha hIa rfl).symm
      rw [← Units.val_mk0 (a := X.germToFunctionField U.1 a) hfa_ne, ← hcx,
        Scheme.CartierDivisor.toWeilDivisor_ofEffectiveCartier_vanishingIdeal_closure_singleton η]
      by_cases hgy_eq : gy = η
      · subst hgy_eq
        rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff, Finsupp.single_eq_same]
      · have hPne : X.toPlace (k := k) (gy : X) ≠ X.toPlace (k := k) (η : X) := fun h ↦ by
          rw [← CodimensionOnePoint.equivPlace_apply hexX hX gy,
            ← CodimensionOnePoint.equivPlace_apply hexX hX η] at h
          exact hgy_eq ((CodimensionOnePoint.equivPlace hexX hX).injective h)
        rw [WeilDivisor.coeff_ofPoint_of_ne hPne, WeilDivisor.coeff]
        exact Finsupp.single_eq_of_ne hgy_eq
    rw [hordX]
  have hcomp : lhs.comp (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X).toAddMonoidHom =
      rhs.comp (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X).toAddMonoidHom := by
    refine AddMonoidHom.ext fun c ↦ ?_
    obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D₁ D₂ h₁ h₂ =>
      simp only [AddMonoidHom.comp_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | single η n =>
      have h1 : (Finsupp.single η n : SchemeWeilDivisor X) = n • Finsupp.single η 1 := by
        rw [WeilDivisor.single_eq_zsmul_ofPoint, WeilDivisor.single_eq_zsmul_ofPoint η 1, one_zsmul]
      rw [h1]
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, map_zsmul]
      exact congrArg (n • ·) (hgen η)
  refine AddMonoidHom.ext fun a ↦ ?_
  have h := DFunLike.congr_fun hcomp
    ((SchemeWeilDivisor.classGroupAddEquivLineBundleClass X).symm a)
  simpa only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    AddEquiv.apply_symm_apply] using h

end DominantCurvePullback


end PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge
