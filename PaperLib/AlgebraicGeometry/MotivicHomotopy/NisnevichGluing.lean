/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.MotivicHomotopy.OneVariableHomotopy

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Nisnevich Gluing, Codimension-One Extension, and Morel's Conjecture

This module defines the Nisnevich gluing property `HasNisnevichGluing` on `SmoothOver S`,
proves the codimension-one extension and stabilization theorems for Nisnevich sheaves that are
homotopy invariant in one variable (including Choudhury's gluing theorem and the comparison with
$\mathcal{L}(F)$), and states Morel's $\mathbb{A}^1$-invariance conjecture together with positive
and negative examples over $\mathbb{Q}$.

## Main declarations

* `AlgebraicGeometry.SmoothOver.HasNisnevichGluing`: Nisnevich excision surjectivity for
  presheaves on `SmoothOver S`.
* `AlgebraicGeometry.SmoothOver.surjective_toChainSheaf_stalkSections_of_dim_one`,
  `surjective_toChainSheaf_of_dim_le_one`: codimension-one and dimension-$\le 1$ surjectivity
  of $G \to \mathcal{S}(G)$.
* `AlgebraicGeometry.SmoothOver.isHomotopyInvariantInOneVariable_chainSheaf`,
  `bijective_toA1LimitSheaf_genericSections`, `bijective_toA1LimitSheaf_genericA1Sections`:
  preservation of one-variable homotopy invariance under $\mathcal{S}$ and generic comparison
  for $\mathcal{L}(G)$.
* `AlgebraicGeometry.SmoothOver.isHomotopyInvariantInOneVariable_sheafify_of_hasNisnevichGluing`,
  `bijective_toA1LimitSheaf_sheafify_genericSections`,
  `bijective_toA1LimitSheaf_sheafify_genericA1Sections`: Choudhury's Nisnevich gluing theorem
  and comparison for $\mathbb{A}^1$-invariant presheaves.
* `AlgebraicGeometry.SmoothOver.MorelA1InvarianceConjecture`,
  `isIso_toChainSheaf_sheafify_of_morelA1InvarianceConjecture`: `Prop`-valued statement of Morel's
  $\mathbb{A}^1$-invariance conjecture and its chain-sheaf consequence, together with positive and
  negative examples over $\mathbb{Q}$.
-/

@[expose] public section

universe u v

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

namespace SmoothOver

noncomputable section

/-! ### 1. Nisnevich Gluing, Codimension-One Extension, and Stabilization -/

private lemma map_comp_apply {C : Type*} [Category* C] (F : C ⥤ Type v) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) : F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp]; rfl

private lemma nat_apply {C : Type*} [Category* C] {F G : C ⥤ Type v} (φ : F ⟶ G) {X Y : C}
    (f : X ⟶ Y) (x : F.obj X) : G.map f (φ.app X x) = φ.app Y (F.map f x) :=
  (congrArg (fun η ↦ η x) (φ.naturality f)).symm

/-- **Nisnevich gluing.** A presheaf `P` on `SmoothOver S` satisfies `HasNisnevichGluing` if for
every elementary distinguished square `(r, q, j, p)` in `SmoothOver S`, the canonical map
`P(X) → P(U) ×_{P(W)} P(V)` is surjective. -/
def HasNisnevichGluing {S : Scheme.{u}} (P : (SmoothOver S)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {W U V X : SmoothOver S} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X},
    IsElementaryDistinguishedSquare r q j p →
    ∀ (sU : P.obj (op U)) (sV : P.obj (op V)),
      P.map r.op sU = P.map q.op sV →
      ∃ s : P.obj (op X), P.map j.op s = sU ∧ P.map p.op s = sV

/-- Definitional unfolding of `SmoothOver.HasNisnevichGluing`. -/
theorem hasNisnevichGluing_def {S : Scheme.{u}} (P : (SmoothOver S)ᵒᵖ ⥤ Type v) :
    HasNisnevichGluing P =
      ∀ {W U V X : SmoothOver S} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X},
        IsElementaryDistinguishedSquare r q j p →
        ∀ (sU : P.obj (op U)) (sV : P.obj (op V)),
          P.map r.op sU = P.map q.op sV →
          ∃ s : P.obj (op X), P.map j.op s = sU ∧ P.map p.op s = sV := rfl

/-- Every Nisnevich sheaf on `SmoothOver S` satisfies `HasNisnevichGluing`. -/
theorem HasNisnevichGluing.of_isSheaf {S : Scheme.{u}} {F : (SmoothOver S)ᵒᵖ ⥤ Type v}
    (hF : Presheaf.IsSheaf (smoothNisnevichTopology S) F) : HasNisnevichGluing F := by
  intro W U V X r q j p hsq sU sV heq
  have hF' := (isSheaf_iff_isSheaf_of_type _ _).mp hF
  exact ⟨(sheafExcisionEquiv hsq F hF').symm ⟨(sU, sV), heq⟩,
    sheafExcisionEquiv_symm_fst hsq F hF' _, sheafExcisionEquiv_symm_snd hsq F hF' _⟩

private lemma range_forgetToScheme_openι {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    (U : ((forgetToScheme S).obj X).Opens) :
    Set.range ((forgetToScheme S).map (openι X U)) = U := Subtype.range_val

private lemma openHom_isOpenImmersion {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    {U V : ((forgetToScheme S).obj X).Opens} (h : U ≤ V) :
    IsOpenImmersion ((forgetToScheme S).map (openHom X h)) := by
  have := openι_isOpenImmersion X U; have := openι_isOpenImmersion X V
  have hcomp : (forgetToScheme S).map (openHom X h) ≫ (forgetToScheme S).map (openι X V) =
      (forgetToScheme S).map (openι X U) := by
    rw [← (forgetToScheme S).map_comp, openHom_comp_openι]
  have : IsOpenImmersion ((forgetToScheme S).map (openHom X h) ≫
      (forgetToScheme S).map (openι X V)) := hcomp ▸ inferInstance
  exact IsOpenImmersion.of_comp ((forgetToScheme S).map (openHom X h))
    ((forgetToScheme S).map (openι X V))

private lemma openHom_apply_val {S : Scheme.{u}} [IsNoetherian S] (X : SmoothOver S)
    {U V : ((forgetToScheme S).obj X).Opens} (h : U ≤ V)
    (u : (forgetToScheme S).obj (openObj X U)) :
    (((forgetToScheme S).map (openHom X h)) u).1 = u.1 := by
  have hc := congrArg (fun g ↦ (forgetToScheme S).map g u) (openHom_comp_openι X h)
  rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_apply, forgetToScheme_map_openι,
    forgetToScheme_map_openι] at hc; exact hc

private lemma eq_of_specializes_of_etale {X Y : Scheme.{u}} (p : Y ⟶ X) [Etale p]
    {y z : Y} (hyz : y ⤳ z) (hp : p y = p z) : y = z := by
  have : LocallyOfFiniteType p := inferInstance; have : FormallyUnramified p := inferInstance
  have : LocallyQuasiFinite p := ⟨fun {U} hU {V} hV e ↦ by
    let := (p.appLE U V e).hom.toAlgebra
    have : Algebra.FiniteType Γ(X, U) Γ(Y, V) :=
      HasRingHomProperty.appLE @LocallyOfFiniteType p inferInstance ⟨U, hU⟩ ⟨V, hV⟩ e
    have : Algebra.FormallyUnramified Γ(X, U) Γ(Y, V) :=
      HasRingHomProperty.appLE @FormallyUnramified p inferInstance ⟨U, hU⟩ ⟨V, hV⟩ e
    exact inferInstanceAs (Algebra.QuasiFinite Γ(X, U) Γ(Y, V))⟩
  have : DiscreteTopology (p ⁻¹' {p z}) :=
    (Scheme.Hom.isDiscrete_preimage_singleton p (p z)).to_subtype
  exact congrArg Subtype.val (specializes_iff_eq.mp
    (Topology.IsInducing.subtypeVal.specializes_iff.mp hyz : (⟨y, hp⟩ : p ⁻¹' {p z}) ⤳ ⟨z, rfl⟩))

private lemma openComplOtherIrredComps {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    [QuasiSober T] {Z : Set T} (hZ : IsClosed Z) {x : T} (hx : x ∈ Z) :
    ∃ U : TopologicalSpace.Opens T, x ∈ U ∧ ∀ y ∈ U, y ∈ Z → ∃ d ∈ Z, d ⤳ x ∧ d ⤳ y := by
  classical
  have : NoetherianSpace Z := inferInstance
  let B : Set (Set Z) := {D ∈ irreducibleComponents Z | (⟨x, hx⟩ : Z) ∉ D}
  have hK : IsClosed (Subtype.val '' (⋃₀ B) : Set T) :=
    (Topology.IsClosedEmbedding.subtypeVal hZ).isClosedMap _
      (((NoetherianSpace.finite_irreducibleComponents (α := Z)).subset
        (Set.sep_subset (irreducibleComponents Z) _)).isClosed_sUnion fun D hD ↦
          isClosed_of_mem_irreducibleComponents D hD.1)
  refine ⟨⟨(Subtype.val '' (⋃₀ B))ᶜ, hK.isOpen_compl⟩, ?_, fun y hyU hyZ ↦ ?_⟩
  · rintro ⟨w, ⟨D, ⟨_, hxD⟩, hmem⟩, heq⟩
    exact hxD ((show (⟨x, hx⟩ : Z) = w from Subtype.ext heq.symm) ▸ hmem)
  · let D := irreducibleComponent (⟨y, hyZ⟩ : Z)
    have hDic := irreducibleComponent_mem_irreducibleComponents (⟨y, hyZ⟩ : Z)
    have hxD : (⟨x, hx⟩ : Z) ∈ D := by
      by_contra hnot; exact hyU ⟨⟨y, hyZ⟩, ⟨D, ⟨hDic, hnot⟩, mem_irreducibleComponent⟩, rfl⟩
    let D' : Set T := Subtype.val '' D
    have hD'_ir : IsIrreducible D' := hDic.1.image Subtype.val continuous_subtype_val.continuousOn
    have hD'_cl : IsClosed D' := (Topology.IsClosedEmbedding.subtypeVal hZ).isClosedMap _
      (isClosed_of_mem_irreducibleComponents D hDic)
    have hdD' : hD'_ir.genericPoint ∈ D' :=
      (congrArg (hD'_ir.genericPoint ∈ ·) (hD'_ir.closure_genericPoint hD'_cl)).mp
        (subset_closure rfl)
    refine ⟨hD'_ir.genericPoint, by rcases hdD' with ⟨⟨_, h⟩, _, rfl⟩; exact h,
      specializes_iff_mem_closure.mpr
        ((hD'_ir.closure_genericPoint hD'_cl).symm ▸ ⟨⟨x, hx⟩, hxD, rfl⟩),
      specializes_iff_mem_closure.mpr
        ((hD'_ir.closure_genericPoint hD'_cl).symm ▸ ⟨⟨y, hyZ⟩, mem_irreducibleComponent, rfl⟩)⟩

private lemma connectedComponentOpen {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    (Y : SmoothOver S) (v : (forgetToScheme S).obj Y) :
    ∃ (V : ((forgetToScheme S).obj Y).Opens),
      (V : Set _) = connectedComponent v ∧ v ∈ V ∧ IsIntegral V.toScheme := by
  have := isNoetherian_forgetToScheme Y
  have hreg : ∀ y : (forgetToScheme S).obj Y,
      IsRegularLocalRing (((forgetToScheme S).obj Y).presheaf.stalk y) :=
    fun y ↦ TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth ((forget S).obj Y).hom y
  let C : Set ((forgetToScheme S).obj Y) := connectedComponent v
  have hCc : Cᶜ = ⋃₀ {D ∈ irreducibleComponents ((forgetToScheme S).obj Y) | ¬ D ⊆ C} := by
    ext y; constructor
    · intro hy; exact ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hsub ↦ hy (hsub mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
    · rintro ⟨D, ⟨hD, hDsub⟩, hyD⟩ hyC
      have hsub := hD.1.isConnected.subset_connectedComponent hyD
      change y ∈ connectedComponent v at hyC; rw [← connectedComponent_eq hyC] at hsub
      exact hDsub hsub
  have hCopen : IsOpen C := by
    rw [← isClosed_compl_iff, hCc]
    exact ((NoetherianSpace.finite_irreducibleComponents (α := (forgetToScheme S).obj Y)).subset
      (Set.sep_subset (irreducibleComponents ((forgetToScheme S).obj Y)) _)).isClosed_sUnion
        fun D hD ↦ isClosed_of_mem_irreducibleComponents D hD.1
  let V : ((forgetToScheme S).obj Y).Opens := ⟨C, hCopen⟩
  have : ConnectedSpace V.toScheme := Subtype.connectedSpace isConnected_connectedComponent
  have : IsOpenImmersion V.ι := V.instIsOpenImmersionι
  have : ∀ y : V.toScheme, IsRegularLocalRing (V.toScheme.presheaf.stalk y) := fun y ↦
    (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion V.ι y).mp
      (hreg (V.ι y))
  exact ⟨V, rfl, mem_connectedComponent,
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk V.toScheme⟩

private lemma exists_nisnevich_lift_of_toSheafify {S : Scheme.{u}}
    (P : (SmoothOver S)ᵒᵖ ⥤ Type (u + 1)) (Y : SmoothOver S)
    (α : (sheafify (smoothNisnevichTopology S) P).obj (op Y)) (y : (forgetToScheme S).obj Y) :
    ∃ (W : SmoothOver S) (p : W ⟶ Y) (w : (forgetToScheme S).obj W),
      Etale ((forgetToScheme S).map p) ∧ (forgetToScheme S).map p w = y ∧
      IsIso (((forgetToScheme S).map p).residueFieldMap w) ∧
      ∃ t : P.obj (op W), (toSheafify (smoothNisnevichTopology S) P).app (op W) t =
        (sheafify (smoothNisnevichTopology S) P).map p.op α := by
  have hmem := Presheaf.imageSieve_mem (smoothNisnevichTopology S)
    (toSheafify (smoothNisnevichTopology S) P) α
  rw [mem_smoothNisnevichTopology_iff] at hmem
  obtain ⟨ι, Z, f, hcov, hle⟩ := hmem; obtain ⟨hEt, hpts⟩ := isNisnevichCovering_iff.mp hcov
  obtain ⟨i, w, hfw, hiso⟩ := hpts y; obtain ⟨t, ht⟩ := hle _ (Sieve.ofArrows_mk Z f i)
  exact ⟨Z i, f i, w, hEt i, hfw, hiso, t, ht⟩

private lemma isOpen_inter_elementaryDistinguishedSquare {S : Scheme.{u}} [IsNoetherian S]
    (X : SmoothOver S) (U V : ((forgetToScheme S).obj X).Opens) :
    IsElementaryDistinguishedSquare
      (openHom X (inf_le_left : U ⊓ V ≤ U)) (openHom X (inf_le_right : U ⊓ V ≤ V))
      (openHom X (le_sup_left : U ≤ U ⊔ V)) (openHom X (le_sup_right : V ≤ U ⊔ V)) := by
  rw [isElementaryDistinguishedSquare_iff]
  have := openHom_isOpenImmersion X (inf_le_left : U ⊓ V ≤ U)
  have := openHom_isOpenImmersion X (inf_le_right : U ⊓ V ≤ V)
  have := openHom_isOpenImmersion X (le_sup_left : U ≤ U ⊔ V)
  have := openHom_isOpenImmersion X (le_sup_right : V ≤ U ⊔ V)
  have hcomm : (forgetToScheme S).map (openHom X (inf_le_left : U ⊓ V ≤ U)) ≫
      (forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V)) =
      (forgetToScheme S).map (openHom X (inf_le_right : U ⊓ V ≤ V)) ≫
      (forgetToScheme S).map (openHom X (le_sup_right : V ≤ U ⊔ V)) := by
    rw [← (forgetToScheme S).map_comp, ← (forgetToScheme S).map_comp, openHom_comp, openHom_comp]
  have hpb : IsPullback _ _ _ _ := IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hcomm
    (fun s ↦ IsOpenImmersion.lift ((forgetToScheme S).map (openHom X (inf_le_left : U ⊓ V ≤ U)) ≫
        (forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V)))
      (s.fst ≫ (forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V))) (by
        rintro _ ⟨a, rfl⟩
        have h2 : (s.fst ≫ (forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V))) a ∈
            Set.range ((forgetToScheme S).map (openHom X (le_sup_right : V ≤ U ⊔ V))) := by
          rw [s.condition]; exact ⟨s.snd a, rfl⟩
        obtain ⟨v, hv⟩ := h2; let u0 : U.toScheme := s.fst a; let v0 : V.toScheme := v
        have huv : u0.1 = v0.1 := by
          have := congrArg Subtype.val hv
          simpa only [Scheme.Hom.comp_apply, openHom_apply_val] using this.symm
        let b : (forgetToScheme S).obj (openObj X (U ⊓ V)) :=
          (⟨u0.1, u0.2, huv ▸ v0.2⟩ : (U ⊓ V).toScheme)
        refine ⟨b, Subtype.ext ?_⟩
        have h1 : (((forgetToScheme S).map (openHom X (inf_le_left : U ⊓ V ≤ U)) ≫
            (forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V))) b).1 = u0.1 := by
          rw [Scheme.Hom.comp_apply, openHom_apply_val, openHom_apply_val]
        have h2 : ((s.fst ≫ (forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V))) a).1 =
            u0.1 := by rw [Scheme.Hom.comp_apply, openHom_apply_val]
        exact h1.trans h2.symm))
    (fun s ↦ (cancel_mono ((forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V)))).mp
      ((Category.assoc _ _ _).trans (IsOpenImmersion.lift_fac _ _ _)))
    (fun s ↦ (cancel_mono ((forgetToScheme S).map (openHom X (le_sup_right : V ≤ U ⊔ V)))).mp
      ((Category.assoc _ _ _).trans
        ((congrArg (IsOpenImmersion.lift _ _ _ ≫ ·) hcomm.symm).trans
          ((IsOpenImmersion.lift_fac _ _ _).trans s.condition))))
    (fun s m hm _ ↦ (cancel_mono ((forgetToScheme S).map (openHom X (inf_le_left : U ⊓ V ≤ U)) ≫
      (forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V)))).mp
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (forgetToScheme S).map (openHom X (le_sup_left : U ≤ U ⊔ V))) hm)).trans
          (IsOpenImmersion.lift_fac _ _ _).symm)))
  refine isElementaryDistinguishedSquare_of_isOpenImmersion _ _ _ _ hpb ?_
  ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rcases z.2 with hzU | hzV
  · exact Or.inl ⟨⟨z.1, hzU⟩, Subtype.ext (openHom_apply_val X _ _)⟩
  · exact Or.inr ⟨⟨z.1, hzV⟩, Subtype.ext (openHom_apply_val X _ _)⟩

private lemma exists_open_extend_codim_one {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {P Q : (SmoothOver S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q)
    (hGlue : HasNisnevichGluing P) (hQ : Presheaf.IsSheaf (smoothNisnevichTopology S) Q)
    (hGen : ∀ (Z : SmoothOver S) [IsIntegral ((forgetToScheme S).obj Z)],
      Function.Injective (genericSectionsMap φ Z))
    {X : SmoothOver S} [IsIntegral ((forgetToScheme S).obj X)]
    (α : Q.obj (op X)) (x : (forgetToScheme S).obj X) (hx1 : Order.coheight x ≤ 1)
    (U₀ : NonemptyOpen X) (s : P.obj (op (openObj X U₀.1)))
    (hs : φ.app (op (openObj X U₀.1)) s = Q.map (openι X U₀.1).op α)
    {Y : SmoothOver S} (f : Y ⟶ X) (hEt : Etale ((forgetToScheme S).map f))
    (v : (forgetToScheme S).obj Y) (hfv : (forgetToScheme S).map f v = x)
    (hiso : IsIso (((forgetToScheme S).map f).residueFieldMap v))
    (t : P.obj (op Y)) (ht : φ.app (op Y) t = Q.map f.op α) :
    ∃ (X₁ : ((forgetToScheme S).obj X).Opens), x ∈ X₁ ∧
      ∃ (b₁ : P.obj (op (openObj X X₁))),
        φ.app (op (openObj X X₁)) b₁ = Q.map (openι X X₁).op α ∧
        P.map (openHom X (inf_le_left : U₀.1 ⊓ X₁ ≤ U₀.1)).op s =
          P.map (openHom X (inf_le_right : U₀.1 ⊓ X₁ ≤ X₁)).op b₁ := by
  classical
  have := isNoetherian_forgetToScheme X
  by_cases hxU₀ : x ∈ U₀.1
  · exact ⟨U₀.1, hxU₀, s, hs, rfl⟩
  let ηX := genericPoint ((forgetToScheme S).obj X)
  have hηU₀ : ηX ∈ U₀.1 :=
    let ⟨_, hu⟩ := U₀.2; (genericPoint_specializes _).mem_open U₀.1.isOpen hu
  have hgen_or_eq : ∀ y : (forgetToScheme S).obj X, y ⤳ x → y = ηX ∨ y = x := fun y hyx ↦ by
    by_cases hyx' : y = x
    · exact Or.inr hyx'
    · left
      have hlt : x < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hyx)
        (fun h ↦ hyx' (Specializes.antisymm hyx (Scheme.le_iff_specializes.mp h)).eq)
      have hy_lt_top : Order.coheight y < ⊤ :=
        lt_of_le_of_lt ((Order.coheight_anti hlt.le).trans hx1) (by simp)
      have hmax : IsMax y := Order.coheight_eq_zero.mp <| Order.lt_one_iff.mp <|
        (Order.coheight_strictAnti hlt hy_lt_top).trans_le hx1
      exact TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax hmax
  obtain ⟨V₀, -, hvV₀, hV₀_int⟩ := connectedComponentOpen Y v
  have : IsIntegral ((forgetToScheme S).obj (openObj Y V₀)) := hV₀_int
  have := isNoetherian_forgetToScheme (openObj Y V₀); have := openι_isOpenImmersion Y V₀
  let p₀ : openObj Y V₀ ⟶ X := openι Y V₀ ≫ f
  have : Etale ((forgetToScheme S).map p₀) := (forgetToScheme S).map_comp _ _ ▸ inferInstance
  let v₀ : (forgetToScheme S).obj (openObj Y V₀) := ⟨v, hvV₀⟩
  have hp₀v₀ : (forgetToScheme S).map p₀ v₀ = x := by
    rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_apply, forgetToScheme_map_openι]; exact hfv
  have hiso₀ : IsIso (((forgetToScheme S).map p₀).residueFieldMap v₀) := by
    rw [(forgetToScheme S).map_comp, Scheme.residueFieldMap_comp]
    have hiso_f : IsIso (((forgetToScheme S).map f).residueFieldMap
        (((forgetToScheme S).map (openι Y V₀)) v₀)) := by rw [forgetToScheme_map_openι]; exact hiso
    exact IsIso.comp_isIso' hiso_f inferInstance
  let t₀ := P.map (openι Y V₀).op t
  have ht₀ : φ.app (op (openObj Y V₀)) t₀ = Q.map p₀.op α := by
    dsimp only [t₀, p₀]; rw [← nat_apply, ht, ← map_comp_apply, ← op_comp]
  let U₀V : ((forgetToScheme S).obj (openObj Y V₀)).Opens := ((forgetToScheme S).map p₀) ⁻¹ᵁ U₀.1
  have hU₀V_ne : U₀V.carrier.Nonempty := by
    obtain ⟨z, _, ⟨y, hy⟩, hzU₀⟩ := PreirreducibleSpace.isPreirreducible_univ _ _
      ((forgetToScheme S).map p₀).isOpenMap.isOpen_range U₀.1.isOpen
      ⟨x, trivial, ⟨v₀, hp₀v₀⟩⟩ ⟨ηX, trivial, hηU₀⟩
    exact ⟨y, show ((forgetToScheme S).map p₀) y ∈ U₀.1 from hy.symm ▸ hzU₀⟩
  let gU := openLiftHom (openι (openObj Y V₀) U₀V ≫ p₀) U₀.1 (fun a ↦ by
    rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_apply, forgetToScheme_map_openι]; exact a.2)
  have hgU_fac : gU ≫ openι X U₀.1 = openι (openObj Y V₀) U₀V ≫ p₀ := openLiftHom_comp_openι _ _ _
  have hgen_eq : genericSectionsMap φ (openObj Y V₀)
      (genericSections.mk ⟨U₀V, hU₀V_ne⟩ (P.map gU.op s)) =
      genericSectionsMap φ (openObj Y V₀)
        (genericSections.mk ⟨U₀V, hU₀V_ne⟩ (P.map (openι (openObj Y V₀) U₀V).op t₀)) := by
    apply congrArg (genericSections.mk ⟨U₀V, hU₀V_ne⟩)
    rw [← nat_apply, ← nat_apply, hs, ht₀, ← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp,
      hgU_fac]
  obtain ⟨W₀, hW₀U, _, hW₀eq⟩ := genericSections.mk_eq_iff.mp (hGen (openObj Y V₀) hgen_eq)
  have hW₀_eq : P.map (openHom (openObj Y V₀) hW₀U ≫ gU).op s =
      P.map (openι (openObj Y V₀) W₀.1).op t₀ := by
    dsimp only; rw [op_comp, map_comp_apply, hW₀eq, ← map_comp_apply, ← op_comp, openHom_comp_openι]
  have hv₀Z₀ : v₀ ∈ (W₀.1 : Set _)ᶜ := fun hvW₀ ↦ hxU₀ (hp₀v₀ ▸ hW₀U hvW₀)
  obtain ⟨V₁, hv₀V₁, hV₁_ir⟩ := openComplOtherIrredComps W₀.1.isOpen.isClosed_compl hv₀Z₀
  have hηV₀_p₀ : (forgetToScheme S).map p₀ (genericPoint _) = ηX := by
    obtain ⟨w, hw⟩ : ηX ∈ Set.range ((forgetToScheme S).map p₀) :=
      (genericPoint_specializes x).mem_open ((forgetToScheme S).map p₀).isOpenMap.isOpen_range
        ⟨v₀, hp₀v₀⟩
    have hsp := (genericPoint_specializes w).map ((forgetToScheme S).map p₀).continuous
    rw [hw] at hsp; exact (Specializes.antisymm hsp (genericPoint_specializes _)).eq
  have hV₁_spec : ∀ z ∈ V₁, z ∉ W₀.1 → v₀ ⤳ z := fun z hzV₁ hzZ₀ ↦ by
    obtain ⟨d, hdZ₀, hdv₀, hdz⟩ := hV₁_ir z hzV₁ hzZ₀
    rcases hgen_or_eq _ (hp₀v₀ ▸ hdv₀.map ((forgetToScheme S).map p₀).continuous) with hη | hx'
    · have hd_eq := eq_of_specializes_of_etale ((forgetToScheme S).map p₀)
        (genericPoint_specializes d) (hηV₀_p₀.trans hη.symm)
      obtain ⟨w, hw⟩ := W₀.2
      exact absurd (hd_eq ▸ (genericPoint_specializes w).mem_open W₀.1.isOpen hw) hdZ₀
    · exact (eq_of_specializes_of_etale ((forgetToScheme S).map p₀) hdv₀
        (hx'.trans hp₀v₀.symm)) ▸ hdz
  obtain ⟨X', hxX', hX'_ir⟩ := openComplOtherIrredComps U₀.1.isOpen.isClosed_compl hxU₀
  have hX'_sub : ∀ y ∈ X', y ∉ U₀.1 → y ∈ closure ({x} : Set _) := fun y hyX' hyU₀ ↦ by
    obtain ⟨e, heZX, hex, hey⟩ := hX'_ir y hyX' hyU₀
    exact specializes_iff_mem_closure.mp
      (((hgen_or_eq e hex).resolve_left fun h ↦ heZX (h.symm ▸ hηU₀)) ▸ hey)
  let Cx : Set ((forgetToScheme S).obj X) := closure ({x} : Set _)
  have hCx_irred : IsIrreducible Cx := isIrreducible_singleton.closure
  have hCx_closed : IsClosed Cx := isClosed_closure
  have hCx_gen : hCx_irred.genericPoint = x :=
    IsGenericPoint.eq (hCx_irred.closure_genericPoint hCx_closed) rfl
  have := openι_isOpenImmersion (openObj Y V₀) V₁
  let p₁ : openObj (openObj Y V₀) V₁ ⟶ X := openι (openObj Y V₀) V₁ ≫ p₀
  have : Etale ((forgetToScheme S).map p₁) := (forgetToScheme S).map_comp _ _ ▸ inferInstance
  let v₁ : (forgetToScheme S).obj (openObj (openObj Y V₀) V₁) := ⟨v₀, hv₀V₁⟩
  have hp₁v₁ : (forgetToScheme S).map p₁ v₁ = hCx_irred.genericPoint := by
    rw [hCx_gen, (forgetToScheme S).map_comp, Scheme.Hom.comp_apply, forgetToScheme_map_openι]
    exact hp₀v₀
  have hiso₁ : IsIso (((forgetToScheme S).map p₁).residueFieldMap v₁) := by
    rw [(forgetToScheme S).map_comp, Scheme.residueFieldMap_comp]
    have hiso_p₀ : IsIso (((forgetToScheme S).map p₀).residueFieldMap
        (((forgetToScheme S).map (openι _ V₁)) v₁)) := by rw [forgetToScheme_map_openι]; exact hiso₀
    exact IsIso.comp_isIso' hiso_p₀ inferInstance
  let Ucomp : ((forgetToScheme S).obj X).Opens := ⟨Cxᶜ, hCx_closed.isOpen_compl⟩
  let Cxred := reducedClosedComplement Ucomp.ι; let ιx := reducedClosedComplementι Ucomp.ι
  have hrangeCx : Set.range ιx = Cx := by
    rw [range_reducedClosedComplementι, Scheme.Opens.range_ι]; exact compl_compl Cx
  obtain ⟨Ox, xC, hxOx, σ, hxC_eq, hσp, -⟩ := exists_open_section_on_closed_irred
    ((forgetToScheme S).map p₁) hCx_irred hCx_closed v₁ hp₁v₁ hiso₁
  let X₁ : ((forgetToScheme S).obj X).Opens :=
    X' ⊓ ⟨(ιx '' (Ox : Set Cxred)ᶜ)ᶜ,
      (ιx.isClosedEmbedding.isClosedMap _ Ox.isOpen.isClosed_compl).isOpen_compl⟩
  have hxX₁ : x ∈ X₁ := ⟨hxX', fun ⟨y, hy, hyx⟩ ↦
    hy (ιx.isClosedEmbedding.injective (hyx.trans (hCx_gen.symm.trans hxC_eq.symm)) ▸ hxOx)⟩
  have : Etale σ :=
    have : Etale (σ ≫ Limits.pullback.fst ιx ((forgetToScheme S).map p₁)) := hσp ▸ inferInstance
    Etale.of_comp σ (Limits.pullback.fst ιx ((forgetToScheme S).map p₁))
  let q_cl := Limits.pullback.snd ιx ((forgetToScheme S).map p₁)
  let V₂ : ((forgetToScheme S).obj (openObj (openObj Y V₀) V₁)).Opens :=
    (((forgetToScheme S).map p₁) ⁻¹ᵁ X₁) ⊓
      ⟨(q_cl '' (Set.range σ)ᶜ)ᶜ,
        (q_cl.isClosedEmbedding.isClosedMap _ σ.isOpenMap.isOpen_range.isClosed_compl).isOpen_compl⟩
  let V₂_sm := openObj (openObj (openObj Y V₀) V₁) V₂
  have := openι_isOpenImmersion (openObj (openObj Y V₀) V₁) V₂
  have := openι_isOpenImmersion X X₁; have := openι_mono X X₁; have := openι_mono X U₀.1
  let p₂ : V₂_sm ⟶ openObj X X₁ := openLiftHom (openι _ V₂ ≫ p₁) X₁ (fun a ↦ by
    rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_apply, forgetToScheme_map_openι]; exact a.2.1)
  have hp₂_fac : p₂ ≫ openι X X₁ = openι _ V₂ ≫ p₁ := openLiftHom_comp_openι _ _ _
  have hp₂_et : Etale ((forgetToScheme S).map p₂) :=
    have : Etale ((forgetToScheme S).map p₂ ≫ (forgetToScheme S).map (openι X X₁)) := by
      rw [← (forgetToScheme S).map_comp, hp₂_fac, (forgetToScheme S).map_comp]; exact inferInstance
    Etale.of_comp ((forgetToScheme S).map p₂) ((forgetToScheme S).map (openι X X₁))
  let j₂ : openObj X (U₀.1 ⊓ X₁) ⟶ openObj X X₁ := openHom X (inf_le_right : U₀.1 ⊓ X₁ ≤ X₁)
  have := openHom_isOpenImmersion X (inf_le_right : U₀.1 ⊓ X₁ ≤ X₁)
  let W₂_open : ((forgetToScheme S).obj V₂_sm).Opens :=
    ((forgetToScheme S).map p₂) ⁻¹ᵁ ((forgetToScheme S).map j₂).opensRange
  let W₂_sm := openObj V₂_sm W₂_open; let q₂ : W₂_sm ⟶ V₂_sm := openι V₂_sm W₂_open
  have := openι_isOpenImmersion V₂_sm W₂_open
  have hj₂_mem : ∀ z : (forgetToScheme S).obj (openObj X X₁),
      z ∈ Set.range ((forgetToScheme S).map j₂) ↔ z.1 ∈ U₀.1 := fun z ↦
    ⟨fun ⟨u, hu⟩ ↦ (congrArg Subtype.val hu ▸ openHom_apply_val X _ u ▸ u.2.1),
     fun hzU₀ ↦ ⟨⟨z.1, hzU₀, z.2⟩, Subtype.ext (openHom_apply_val X _ _)⟩⟩
  have hp₂_val : ∀ z : (forgetToScheme S).obj V₂_sm,
      ((forgetToScheme S).map p₂ z).1 = (forgetToScheme S).map p₁ z.1 := fun z ↦ by
    have hc := congrArg (fun g ↦ (forgetToScheme S).map g z) hp₂_fac
    rwa [(forgetToScheme S).map_comp, (forgetToScheme S).map_comp, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, forgetToScheme_map_openι, forgetToScheme_map_openι] at hc
  let r₂ : W₂_sm ⟶ openObj X (U₀.1 ⊓ X₁) := openLiftHom (q₂ ≫ p₂ ≫ openι X X₁) (U₀.1 ⊓ X₁)
    (fun a ↦ by
      rw [(forgetToScheme S).map_comp, (forgetToScheme S).map_comp, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply, forgetToScheme_map_openι, forgetToScheme_map_openι]
      exact ⟨(hj₂_mem _).mp a.2, ((forgetToScheme S).map p₂ a.1).2⟩)
  have hr₂_fac : r₂ ≫ j₂ = q₂ ≫ p₂ := (cancel_mono (openι X X₁)).mp (by
    rw [Category.assoc]; dsimp only [j₂]; rw [openHom_comp_openι, openLiftHom_comp_openι,
      Category.assoc])
  have hsq : IsElementaryDistinguishedSquare r₂ q₂ j₂ p₂ := by
    rw [isElementaryDistinguishedSquare_iff, isElementaryDistinguishedSquare_iff_bijOn]
    have hcomm : (forgetToScheme S).map r₂ ≫ (forgetToScheme S).map j₂ =
        (forgetToScheme S).map q₂ ≫ (forgetToScheme S).map p₂ := by
      rw [← (forgetToScheme S).map_comp, ← (forgetToScheme S).map_comp, hr₂_fac]
    have hpb : IsPullback _ _ _ _ := IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hcomm
      (fun s ↦ IsOpenImmersion.lift ((forgetToScheme S).map q₂) s.snd (by
        rintro _ ⟨a, rfl⟩; rw [range_forgetToScheme_openι]
        change (forgetToScheme S).map p₂ (s.snd a) ∈ ((forgetToScheme S).map j₂).opensRange
        rw [← Scheme.Hom.comp_apply, ← s.condition, Scheme.Hom.comp_apply]; exact ⟨s.fst a, rfl⟩))
      (fun s ↦ (cancel_mono ((forgetToScheme S).map j₂)).mp (by
        rw [Category.assoc, hcomm, ← Category.assoc]
        exact (congrArg (· ≫ (forgetToScheme S).map p₂)
          (IsOpenImmersion.lift_fac _ _ _)).trans s.condition.symm))
      (fun s ↦ IsOpenImmersion.lift_fac _ _ _)
      (fun s m _ hms ↦ (cancel_mono ((forgetToScheme S).map q₂)).mp
        (hms.trans (IsOpenImmersion.lift_fac _ _ _).symm)))
    have hk_fac : (σ ≫ q_cl) ≫ (forgetToScheme S).map p₁ = Ox.ι ≫ ιx := by
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hσp]
    have hlift_σ : ∀ z : (forgetToScheme S).obj V₂_sm,
        (forgetToScheme S).map p₂ z ∉ Set.range ((forgetToScheme S).map j₂) →
        ∃ u : Ox.toScheme, (σ ≫ q_cl) u = z.1 ∧ ιx (Ox.ι u) = ((forgetToScheme S).map p₂ z).1 := by
      intro z hz
      have hz_range : z.1 ∈ Set.range q_cl := by
        rw [AlgebraicGeometry.range_snd_of_isPullback
          (IsPullback.of_hasPullback ιx ((forgetToScheme S).map p₁)), Set.mem_preimage, hrangeCx,
          ← hp₂_val z]
        exact hX'_sub _ ((forgetToScheme S).map p₂ z).2.1 (mt (hj₂_mem _).mpr hz)
      obtain ⟨w, hw⟩ := hz_range
      obtain ⟨u, rfl⟩ : w ∈ Set.range σ := by by_contra hnot; exact z.2.2 ⟨w, hnot, hw⟩
      exact ⟨u, hw, by simpa only [Scheme.Hom.comp_apply, hw, hp₂_val z] using
        (congrArg (fun h ↦ h u) hk_fac).symm⟩
    refine ⟨inferInstance, hp₂_et, hpb,
      ⟨fun z hz hmem ↦ hz (range_forgetToScheme_openι V₂_sm W₂_open ▸ hmem),
      fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun y hy ↦ ?_⟩, fun z hz ↦ ?_⟩
    · obtain ⟨u₁, hu₁, hι₁⟩ := hlift_σ z₁ (fun h ↦ hz₁ (range_forgetToScheme_openι V₂_sm _ ▸ h))
      obtain ⟨u₂, hu₂, hι₂⟩ := hlift_σ z₂ (fun h ↦ hz₂ (range_forgetToScheme_openι V₂_sm _ ▸ h))
      have hu : u₁ = u₂ := Ox.ι.isOpenEmbedding.injective
        (ιx.isClosedEmbedding.injective (hι₁.trans ((congrArg Subtype.val heq).trans hι₂.symm)))
      exact Subtype.ext (hu₁.symm.trans ((congrArg (σ ≫ q_cl) hu).trans hu₂))
    · obtain ⟨yC, hyC⟩ : y.1 ∈ Set.range ιx :=
        hrangeCx.symm ▸ hX'_sub y.1 y.2.1 (mt (hj₂_mem y).mpr hy)
      have hyOx : yC ∈ Ox := by by_contra hnot; exact y.2.2 ⟨yC, hnot, hyC⟩
      let u : Ox.toScheme := ⟨yC, hyOx⟩
      have hp_u : (forgetToScheme S).map p₁ ((σ ≫ q_cl) u) = y.1 := by
        simpa only [Scheme.Hom.comp_apply] using (congrArg (fun h ↦ h u) hk_fac).trans hyC
      let z : (forgetToScheme S).obj V₂_sm := ⟨(σ ≫ q_cl) u,
        ⟨by change (forgetToScheme S).map p₁ _ ∈ X₁; rw [hp_u]; exact y.2,
          fun ⟨w, hw, hqw⟩ ↦ hw ⟨u, q_cl.isClosedEmbedding.injective hqw.symm⟩⟩⟩
      have hp₂z : (forgetToScheme S).map p₂ z = y := Subtype.ext ((hp₂_val z).trans hp_u)
      exact ⟨z, fun h ↦ hy (by
        have hzW : z ∈ (W₂_open : Set _) := range_forgetToScheme_openι V₂_sm W₂_open ▸ h
        rw [← hp₂z]; exact hzW), hp₂z⟩
    · obtain ⟨u, hu, _⟩ := hlift_σ z hz
      have hiso_ιx : IsIso (ιx.residueFieldMap (Ox.ι u)) :=
        @Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks _ _ ιx
          (inferInstance : IsClosedImmersion ιx).toSurjectiveOnStalks _
      have : IsOpenImmersion Ox.ι := Ox.instIsOpenImmersionι
      have : IsIso (((σ ≫ q_cl) ≫ (forgetToScheme S).map p₁).residueFieldMap u) := by
        rw [hk_fac, Scheme.residueFieldMap_comp]; exact IsIso.comp_isIso' hiso_ιx inferInstance
      have hiso_p₁z : IsIso (((forgetToScheme S).map p₁).residueFieldMap z.1) :=
        hu ▸ Scheme.Hom.isIso_residueFieldMap_of_comp (σ ≫ q_cl) _ u
      have hiso_comp : IsIso (((forgetToScheme S).map p₂ ≫
          (forgetToScheme S).map (openι X X₁)).residueFieldMap z) := by
        rw [← (forgetToScheme S).map_comp, hp₂_fac, (forgetToScheme S).map_comp,
          Scheme.residueFieldMap_comp]
        have hiso_p₁' : IsIso (((forgetToScheme S).map p₁).residueFieldMap
            (((forgetToScheme S).map (openι _ V₂)) z)) := by
          rw [forgetToScheme_map_openι]; exact hiso_p₁z
        exact IsIso.comp_isIso' hiso_p₁' inferInstance
      rw [Scheme.residueFieldMap_comp] at hiso_comp
      have hiso_X₁ : IsIso (((forgetToScheme S).map (openι X X₁)).residueFieldMap
          (((forgetToScheme S).map p₂) z)) := inferInstance
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hiso_X₁ hiso_comp
  have hW₂_sub_W₀ : ∀ a : (forgetToScheme S).obj W₂_sm, a.1.1.1 ∈ W₀.1 := fun a ↦ by
    by_contra hnot
    have hspX : x ⤳ (forgetToScheme S).map p₀ a.1.1.1 :=
      hp₀v₀ ▸ (hV₁_spec a.1.1.1 a.1.1.2 hnot).map ((forgetToScheme S).map p₀).continuous
    have hval : ((forgetToScheme S).map p₂ a.1).1 = (forgetToScheme S).map p₀ a.1.1.1 := by
      have := hp₂_val a.1; dsimp only [p₁] at this
      rwa [(forgetToScheme S).map_comp, Scheme.Hom.comp_apply, forgetToScheme_map_openι] at this
    exact hxU₀ (hspX.mem_open U₀.1.isOpen (hval ▸ (hj₂_mem _).mp a.2))
  let hW₂_lift := openLiftHom (q₂ ≫ openι _ V₂ ≫ openι (openObj Y V₀) V₁) W₀.1 (fun a ↦ by
    have hpt : (forgetToScheme S).map (q₂ ≫ openι _ V₂ ≫ openι (openObj Y V₀) V₁) a = a.1.1.1 := by
      rw [(forgetToScheme S).map_comp, (forgetToScheme S).map_comp, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply, forgetToScheme_map_openι, forgetToScheme_map_openι,
        forgetToScheme_map_openι]; rfl
    exact hpt ▸ hW₂_sub_W₀ a)
  have hW₂_fac_V₀ : hW₂_lift ≫ openι (openObj Y V₀) W₀.1 =
      q₂ ≫ openι _ V₂ ≫ openι (openObj Y V₀) V₁ := openLiftHom_comp_openι _ W₀.1 _
  have hW₂_fac_U₀ : hW₂_lift ≫ openHom (openObj Y V₀) hW₀U ≫ gU =
      r₂ ≫ openHom X (inf_le_left : U₀.1 ⊓ X₁ ≤ U₀.1) := (cancel_mono (openι X U₀.1)).mp (by
    rw [Category.assoc, Category.assoc, hgU_fac,
      ← Category.assoc (openHom (openObj Y V₀) hW₀U), openHom_comp_openι,
      ← Category.assoc, hW₂_fac_V₀, Category.assoc r₂, openHom_comp_openι]
    have h1 : r₂ ≫ openι X (U₀.1 ⊓ X₁) = r₂ ≫ j₂ ≫ openι X X₁ := by
      dsimp only [j₂]; rw [openHom_comp_openι]
    rw [h1, ← Category.assoc r₂, hr₂_fac, Category.assoc q₂ p₂, hp₂_fac]
    dsimp only [p₁]; simp only [Category.assoc])
  let sU := P.map (openHom X (inf_le_left : U₀.1 ⊓ X₁ ≤ U₀.1)).op s
  let sV := P.map (openι _ V₂ ≫ openι (openObj Y V₀) V₁).op t₀
  have hcompat : P.map r₂.op sU = P.map q₂.op sV := by
    dsimp only [sU, sV]
    rw [← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp, ← hW₂_fac_U₀, ← hW₂_fac_V₀,
      op_comp, op_comp, map_comp_apply, map_comp_apply,
      ← map_comp_apply _ gU.op (openHom (openObj Y V₀) hW₀U).op, ← op_comp, hW₀_eq,
      ← map_comp_apply, ← op_comp]
  obtain ⟨b₁, hb₁U, hb₁V⟩ := hGlue hsq sU sV hcompat
  refine ⟨X₁, hxX₁, b₁, ?_, hb₁U.symm⟩
  apply (sheafExcisionEquiv hsq Q ((isSheaf_iff_isSheaf_of_type _ _).mp hQ)).injective; ext
  · change Q.map j₂.op (φ.app _ b₁) = Q.map j₂.op (Q.map (openι X X₁).op α)
    rw [nat_apply, hb₁U]; dsimp only [sU, j₂]
    rw [← nat_apply, hs, ← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp,
      openHom_comp_openι, openHom_comp_openι]
  · change Q.map p₂.op (φ.app _ b₁) = Q.map p₂.op (Q.map (openι X X₁).op α)
    rw [nat_apply, hb₁V]; dsimp only [sV]
    rw [← nat_apply, ht₀, ← map_comp_apply, ← map_comp_apply, ← op_comp, ← op_comp, hp₂_fac]
    dsimp only [p₁]; simp only [Category.assoc]

private lemma exists_open_lift_of_subset_codim_le_one {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {P Q : (SmoothOver S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q)
    (hGlue : HasNisnevichGluing P) (hQ : Presheaf.IsSheaf (smoothNisnevichTopology S) Q)
    (hGen : ∀ (Z : SmoothOver S) [IsIntegral ((forgetToScheme S).obj Z)],
      Function.Bijective (genericSectionsMap φ Z))
    (hLoc : ∀ (Z : SmoothOver S) (β : Q.obj (op Z)) (z : (forgetToScheme S).obj Z),
      ∃ (Y : SmoothOver S) (f : Y ⟶ Z) (w : (forgetToScheme S).obj Y),
        Etale ((forgetToScheme S).map f) ∧ (forgetToScheme S).map f w = z ∧
        IsIso (((forgetToScheme S).map f).residueFieldMap w) ∧
        ∃ t : P.obj (op Y), φ.app (op Y) t = Q.map f.op β)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)]
    (α : Q.obj (op X)) (E : Set ((forgetToScheme S).obj X))
    (hE : ∀ x ∈ E, Order.coheight x ≤ 1) :
    ∃ (U : ((forgetToScheme S).obj X).Opens), E ⊆ U ∧
      ∃ s : P.obj (op (openObj X U)), φ.app (op (openObj X U)) s = Q.map (openι X U).op α := by
  classical
  have := isNoetherian_forgetToScheme X
  obtain ⟨g0, hg0⟩ := (hGen X).2 (genericSections.mk ⟨⊤, ⟨genericPoint _, trivial⟩⟩
    (Q.map (openι X ⊤).op α))
  induction g0 using Quotient.ind with
  | _ b0 =>
    obtain ⟨W₀, hW₀, _, hWeq⟩ := genericSections.mk_eq_iff.mp hg0
    let s₀ := P.map (openHom X hW₀).op b0.2
    have hs₀ : φ.app (op (openObj X W₀.1)) s₀ = Q.map (openι X W₀.1).op α := by
      dsimp only [s₀]; rw [← nat_apply, hWeq, ← map_comp_apply, ← op_comp, openHom_comp_openι]
    let P_ind : Closeds ((forgetToScheme S).obj X) → Prop := fun Z ↦
      ∀ (U : NonemptyOpen X), (U.1 : Set _)ᶜ = Z.carrier →
      (∃ s : P.obj (op (openObj X U.1)),
        φ.app (op (openObj X U.1)) s = Q.map (openι X U.1).op α) →
      ∃ (V : ((forgetToScheme S).obj X).Opens), E ⊆ V ∧
        ∃ s : P.obj (op (openObj X V)), φ.app (op (openObj X V)) s = Q.map (openι X V).op α
    suffices hind : ∀ Z, P_ind Z from
      hind ⟨(W₀.1 : Set _)ᶜ, W₀.1.isOpen.isClosed_compl⟩ W₀ rfl ⟨s₀, hs₀⟩
    intro Z
    refine wellFounded_lt.induction (C := P_ind) Z fun Z ih U hUZ ⟨s, hs⟩ ↦ ?_
    by_cases hsub : E ⊆ U.1
    · exact ⟨U.1, hsub, s, hs⟩
    · obtain ⟨x, hxE, hxU⟩ := Set.not_subset.mp hsub
      obtain ⟨Y, f, v, hEt, hfv, hiso, t, ht⟩ := hLoc X α x
      obtain ⟨X₁, hxX₁, b₁, hb₁, hagree⟩ := exists_open_extend_codim_one φ hGlue hQ
        (fun Z _ ↦ (hGen Z).1) α x (hE x hxE) U s hs f hEt v hfv hiso t ht
      have hsq := isOpen_inter_elementaryDistinguishedSquare X U.1 X₁
      obtain ⟨b_new, hbU, hbX₁⟩ := hGlue hsq s b₁ hagree
      have hb_new : φ.app (op (openObj X (U.1 ⊔ X₁))) b_new = Q.map (openι X (U.1 ⊔ X₁)).op α := by
        apply (sheafExcisionEquiv hsq Q ((isSheaf_iff_isSheaf_of_type _ _).mp hQ)).injective; ext
        · change Q.map (openHom X (le_sup_left : U.1 ≤ U.1 ⊔ X₁)).op (φ.app _ b_new) =
            Q.map (openHom X (le_sup_left : U.1 ≤ U.1 ⊔ X₁)).op (Q.map (openι X (U.1 ⊔ X₁)).op α)
          rw [nat_apply, hbU, hs, ← map_comp_apply, ← op_comp, openHom_comp_openι]
        · change Q.map (openHom X (le_sup_right : X₁ ≤ U.1 ⊔ X₁)).op (φ.app _ b_new) =
            Q.map (openHom X (le_sup_right : X₁ ≤ U.1 ⊔ X₁)).op (Q.map (openι X (U.1 ⊔ X₁)).op α)
          rw [nat_apply, hbX₁, hb₁, ← map_comp_apply, ← op_comp, openHom_comp_openι]
      let Z' : Closeds ((forgetToScheme S).obj X) :=
        ⟨((U.1 ⊔ X₁ : _) : Set _)ᶜ, (U.1 ⊔ X₁).isOpen.isClosed_compl⟩
      have hZ'_lt : Z' < Z := lt_of_le_of_ne
        (fun z hz ↦ by change z ∈ Z.carrier; rw [← hUZ]; exact fun hzU ↦ hz (Or.inl hzU))
        (fun heq ↦ (show x ∈ Z'.carrier from
          heq.symm ▸ (show x ∈ Z.carrier from hUZ ▸ hxU)) (Or.inr hxX₁))
      exact ih Z' hZ'_lt ⟨U.1 ⊔ X₁, ⟨x, Or.inr hxX₁⟩⟩ rfl ⟨b_new, hb_new⟩

private lemma exists_nisnevich_lift_toChainSheaf {S : Scheme.{u}}
    (G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (Z : SmoothOver S)
    (β : (chainSheaf G).obj.obj (op Z)) (z : (forgetToScheme S).obj Z) :
    ∃ (Y : SmoothOver S) (f : Y ⟶ Z) (w : (forgetToScheme S).obj Y),
      Etale ((forgetToScheme S).map f) ∧ (forgetToScheme S).map f w = z ∧
      IsIso (((forgetToScheme S).map f).residueFieldMap w) ∧
      ∃ t : G.obj.obj (op Y),
        (toChainSheaf G).hom.app (op Y) t = (chainSheaf G).obj.map f.op β := by
  obtain ⟨Y, f, w, hEt, hfw, hiso, t_ch, ht_ch⟩ :=
    exists_nisnevich_lift_of_toSheafify (chainPresheaf G.obj) Z β z
  obtain ⟨t, rfl⟩ := toChainPresheaf_surjective G.obj Y t_ch
  exact ⟨Y, f, w, hEt, hfw, hiso, t, by rw [toChainSheaf_hom_eq]; exact ht_ch⟩

/-- If `G` is a Nisnevich sheaf on `SmoothOver S` over a regular Noetherian base that is homotopy
invariant in one variable, and `x ∈ X` is a point of codimension `≤ 1` on a smooth integral `X`,
then `G(\mathcal{O}_{X, x}) → \mathcal{S}(G)(\mathcal{O}_{X, x})` is surjective. -/
theorem surjective_toChainSheaf_stalkSections_of_dim_one {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))}
    (hG : IsHomotopyInvariantInOneVariable G.obj)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)]
    (x : (forgetToScheme S).obj X) (hx : Order.coheight x ≤ 1) :
    Function.Surjective (stalkSectionsMap (toChainSheaf G).hom X x) := by
  intro α; induction α using Quotient.ind with
  | _ a =>
    let U := openObj X a.1.1
    have : Nonempty ((forgetToScheme S).obj U) := ⟨⟨x, a.1.2⟩⟩
    have : IsIntegral ((forgetToScheme S).obj U) :=
      @isIntegral_of_isOpenImmersion _ _ a.1.1.ι a.1.1.instIsOpenImmersionι ‹_› ‹_›
    have := openι_isOpenImmersion X a.1.1
    let xU : (forgetToScheme S).obj U := ⟨x, a.1.2⟩
    have hxU : Order.coheight xU ≤ 1 :=
      (coheight_eq_of_isOpenImmersion
        ((forgetToScheme S).map (openι X a.1.1)) (x := xU)).symm ▸ hx
    obtain ⟨X₁, hxX₁, b₁, hb₁⟩ := exists_open_lift_of_subset_codim_le_one (toChainSheaf G).hom
      (HasNisnevichGluing.of_isSheaf G.2) (chainSheaf G).2
      (fun Z _ ↦ bijective_toChainSheaf_genericSections hG Z)
      (exists_nisnevich_lift_toChainSheaf G) U a.2 {xU} (by rintro _ rfl; exact hxU)
    let V : ((forgetToScheme S).obj X).Opens := a.1.1.ι ''ᵁ X₁
    have hVa : V ≤ a.1.1 := by rintro _ ⟨u, _, rfl⟩; exact u.2
    let eVX := openObjImageIso X a.1.1 X₁; have := openι_mono X a.1.1
    have he_fac : eVX.hom ≫ openι U X₁ = openHom X hVa := (cancel_mono (openι X a.1.1)).mp (by
      rw [Category.assoc, openObjImageIso_hom_comp, openHom_comp_openι])
    refine ⟨stalkSections.mk ⟨V, ⟨xU, hxX₁ rfl, rfl⟩⟩ (G.obj.map eVX.hom.op b₁),
      stalkSections.mk_eq_iff.mpr ⟨⟨V, ⟨xU, hxX₁ rfl, rfl⟩⟩, le_rfl, hVa, ?_⟩⟩
    rw [openHom_refl, op_id, (chainSheaf G).obj.map_id]
    change (toChainSheaf G).hom.app _ (G.obj.map eVX.hom.op b₁) = _
    rw [← nat_apply, hb₁, ← map_comp_apply, ← op_comp, he_fac]

/-- If `G` is a Nisnevich sheaf on `SmoothOver S` over a regular Noetherian base that is homotopy
invariant in one variable, and `X : SmoothOver S` has Krull dimension `≤ 1` (i.e.
`Order.coheight x ≤ 1` for every `x : X`), then `G(X) → \mathcal{S}(G)(X)` is surjective. -/
theorem surjective_toChainSheaf_of_dim_le_one {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))}
    (hG : IsHomotopyInvariantInOneVariable G.obj)
    (X : SmoothOver S) (hX : ∀ x : (forgetToScheme S).obj X, Order.coheight x ≤ 1) :
    Function.Surjective ((toChainSheaf G).hom.app (op X)) := by
  classical
  have := isNoetherian_forgetToScheme X; intro α
  have hcov_empty : IsNisnevichCovering (U := fun i : PEmpty.{u + 2} ↦ i.elim)
      (X := openObj X ⊥) (fun i ↦ i.elim) :=
    isNisnevichCovering_iff.mpr ⟨fun i ↦ i.elim, fun ⟨_, hx⟩ ↦ hx.elim⟩
  have : (Presieve.ofArrows (fun i : PEmpty.{u + 2} ↦ i.elim)
      (fun i : PEmpty.{u + 2} ↦ (i.elim : _ ⟶ openObj X ⊥))).HasPairwisePullbacks :=
    ⟨fun h₁ _ ↦ by rcases h₁ with ⟨i⟩; exact i.elim⟩
  have huniq_bot : ∀ (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))),
      ∃! _ : F.obj.obj (op (openObj X ⊥)), True := fun F ↦ by
    have hsh := ((isSheaf_iff_isSheaf_of_type _ _).mp F.2).isSheafFor_of_mem_precoverage
      (ofArrows_mem_smoothNisnevichPrecoverage_iff.mpr hcov_empty)
    rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hsh
    obtain ⟨t, _, ht⟩ := hsh (fun i ↦ i.elim) (fun i ↦ i.elim)
    exact ⟨t, trivial, fun y _ ↦ ht y (fun i ↦ i.elim)⟩
  let P_ind : Closeds ((forgetToScheme S).obj X) → Prop := fun Z ↦
    ∀ (U : ((forgetToScheme S).obj X).Opens), (U : Set ((forgetToScheme S).obj X))ᶜ = Z.carrier →
    IsClopen (U : Set ((forgetToScheme S).obj X)) →
    (∃ s : G.obj.obj (op (openObj X U)),
      (toChainSheaf G).hom.app (op (openObj X U)) s = (chainSheaf G).obj.map (openι X U).op α) →
    ∃ s : G.obj.obj (op (openObj X ⊤)),
      (toChainSheaf G).hom.app (op (openObj X ⊤)) s = (chainSheaf G).obj.map (openι X ⊤).op α
  have hind : ∀ Z, P_ind Z := fun Z ↦
    wellFounded_lt.induction (C := P_ind) Z fun Z ih U hUZ hUcl ⟨s, hs⟩ ↦ by
    by_cases hZne : Z.carrier.Nonempty
    · obtain ⟨x, hxZ⟩ := hZne
      obtain ⟨V, hVeq, hxV, hV_int⟩ := connectedComponentOpen X x
      have : Nonempty ((forgetToScheme S).obj (openObj X V)) := ⟨⟨x, hxV⟩⟩
      have : IsIntegral ((forgetToScheme S).obj (openObj X V)) := hV_int
      have := openι_isOpenImmersion X V
      obtain ⟨W, hWuniv, bW, hbW⟩ := exists_open_lift_of_subset_codim_le_one (toChainSheaf G).hom
        (HasNisnevichGluing.of_isSheaf G.2) (chainSheaf G).2
        (fun Z _ ↦ bijective_toChainSheaf_genericSections hG Z)
        (exists_nisnevich_lift_toChainSheaf G)
        (openObj X V) ((chainSheaf G).obj.map (openι X V).op α) Set.univ
        (fun y _ ↦ (coheight_eq_of_isOpenImmersion
          ((forgetToScheme S).map (openι X V)) (x := y)).symm ▸ hX y.1)
      have hWtop : W = ⊤ := eq_top_iff.mpr (fun y _ ↦ hWuniv trivial); subst hWtop
      have := openι_top_isIso (openObj X V)
      let bV := G.obj.map (inv (openι (openObj X V) ⊤)).op bW
      have hbV : (toChainSheaf G).hom.app (op (openObj X V)) bV =
          (chainSheaf G).obj.map (openι X V).op α := by
        dsimp only [bV]; rw [← nat_apply, hbW, ← map_comp_apply, ← op_comp, IsIso.inv_hom_id,
          op_id, (chainSheaf G).obj.map_id]; rfl
      have hbot : U ⊓ V ≤ ⊥ := fun z ⟨hzU, hzV⟩ ↦ by
        have hsub : connectedComponent z ⊆ (U : Set _) :=
          isConnected_connectedComponent.isPreconnected.subset_left_of_subset_union
            hUcl.isOpen hUcl.isClosed.isOpen_compl disjoint_compl_right
            (fun w _ ↦ (em (w ∈ (U : Set _))).imp_right fun h ↦ h)
            ⟨z, mem_connectedComponent, hzU⟩
        have hxz : x ∈ connectedComponent z := by
          rw [hVeq] at hzV; rw [← connectedComponent_eq hzV]; exact mem_connectedComponent
        exact (hUZ ▸ hxZ) (hsub hxz)
      let ebot : openObj X (U ⊓ V) ≅ openObj X ⊥ :=
        { hom := openHom X hbot, inv := openHom X bot_le,
          hom_inv_id := by rw [openHom_comp, openHom_refl],
          inv_hom_id := by rw [openHom_comp, openHom_refl] }
      have hagree : G.obj.map (openHom X (inf_le_left : U ⊓ V ≤ U)).op s =
          G.obj.map (openHom X (inf_le_right : U ⊓ V ≤ V)).op bV := by
        have huniq : G.obj.map ebot.inv.op
              (G.obj.map (openHom X (inf_le_left : U ⊓ V ≤ U)).op s) =
            G.obj.map ebot.inv.op
              (G.obj.map (openHom X (inf_le_right : U ⊓ V ≤ V)).op bV) :=
          (huniq_bot G).unique trivial trivial
        simpa only [← map_comp_apply, ← op_comp, ← Category.assoc, Iso.hom_inv_id,
          Category.id_comp, op_id, G.obj.map_id] using congrArg (G.obj.map ebot.hom.op) huniq
      have hsq := isOpen_inter_elementaryDistinguishedSquare X U V
      obtain ⟨b_new, hbU, hbV'⟩ := HasNisnevichGluing.of_isSheaf G.2 hsq s bV hagree
      have hb_new : (toChainSheaf G).hom.app (op (openObj X (U ⊔ V))) b_new =
          (chainSheaf G).obj.map (openι X (U ⊔ V)).op α := by
        apply (sheafExcisionEquiv hsq (chainSheaf G).obj
          ((isSheaf_iff_isSheaf_of_type _ _).mp (chainSheaf G).2)).injective; ext
        · change (chainSheaf G).obj.map (openHom X (le_sup_left : U ≤ U ⊔ V)).op
              ((toChainSheaf G).hom.app _ b_new) =
            (chainSheaf G).obj.map (openHom X (le_sup_left : U ≤ U ⊔ V)).op
              ((chainSheaf G).obj.map (openι X (U ⊔ V)).op α)
          rw [nat_apply, hbU, hs, ← map_comp_apply, ← op_comp, openHom_comp_openι]
        · change (chainSheaf G).obj.map (openHom X (le_sup_right : V ≤ U ⊔ V)).op
              ((toChainSheaf G).hom.app _ b_new) =
            (chainSheaf G).obj.map (openHom X (le_sup_right : V ≤ U ⊔ V)).op
              ((chainSheaf G).obj.map (openι X (U ⊔ V)).op α)
          rw [nat_apply, hbV', hbV, ← map_comp_apply, ← op_comp, openHom_comp_openι]
      let Z' : Closeds ((forgetToScheme S).obj X) :=
        ⟨((U ⊔ V : _) : Set _)ᶜ, (U ⊔ V).isOpen.isClosed_compl⟩
      have hZ'_lt : Z' < Z := lt_of_le_of_ne
        (fun z hz ↦ by change z ∈ Z.carrier; rw [← hUZ]; exact fun hzU ↦ hz (Or.inl hzU))
        (fun heq ↦ (show x ∈ Z'.carrier from heq.symm ▸ hxZ) (Or.inr hxV))
      have hVcl : IsClopen (V : Set ((forgetToScheme S).obj X)) :=
        ⟨hVeq ▸ isClosed_connectedComponent, V.isOpen⟩
      exact ih Z' hZ'_lt (U ⊔ V) rfl (hUcl.union hVcl) ⟨b_new, hb_new⟩
    · have hUtop : U = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        by_contra hnot; exact hZne ⟨z, hUZ ▸ hnot⟩
      subst hUtop; exact ⟨s, hs⟩
  obtain ⟨s0, -, -⟩ := huniq_bot G
  obtain ⟨sTop, hsTop⟩ := hind ⊤ ⊥ (by ext z; exact ⟨fun _ ↦ trivial, fun _ h ↦ h⟩)
    isClopen_empty ⟨s0, (huniq_bot (chainSheaf G)).unique trivial trivial⟩
  have := openι_top_isIso X
  refine ⟨G.obj.map (inv (openι X ⊤)).op sTop, ?_⟩
  rw [← nat_apply, hsTop, ← map_comp_apply, ← op_comp, IsIso.inv_hom_id, op_id,
    (chainSheaf G).obj.map_id]; rfl

private lemma isPullback_prod_affineLine {S : Scheme.{u}} (U : SmoothOver S) :
    IsPullback ((forgetToScheme S).map (Limits.prod.fst : U ⨯ affineLine S ⟶ U))
      ((forgetToScheme S).map (Limits.prod.snd : U ⨯ affineLine S ⟶ affineLine S))
      ((forget S).obj U).hom (𝔸(PUnit.{u + 1}; S) ↘ S) := by
  let _ := SmoothOver.createsBinaryProduct U (affineLine S)
  let fan : Limits.BinaryFan ((forget S).obj U) ((forget S).obj (affineLine S)) :=
    Limits.BinaryFan.mk ((forget S).map Limits.prod.fst) ((forget S).map Limits.prod.snd)
  refine Over.isPullback_of_binaryFan_isLimit fan <| Limits.IsLimit.ofIsoLimit
    ((Limits.IsLimit.postcomposeHomEquiv (Limits.diagramIsoPair
        (Limits.pair U (affineLine S) ⋙ forget S)) _).symm
      (Limits.isLimitOfPreserves (forget S) (Limits.limit.isLimit _)))
    (Limits.Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [fan]))

private lemma surjective_genericA1SectionsMap {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {P Q : (SmoothOver S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q)
    (hGlue : HasNisnevichGluing P) (hQ : Presheaf.IsSheaf (smoothNisnevichTopology S) Q)
    (hGen : ∀ (Z : SmoothOver S) [IsIntegral ((forgetToScheme S).obj Z)],
      Function.Bijective (genericSectionsMap φ Z))
    (hLoc : ∀ (Z : SmoothOver S) (β : Q.obj (op Z)) (z : (forgetToScheme S).obj Z),
      ∃ (Y : SmoothOver S) (f : Y ⟶ Z) (w : (forgetToScheme S).obj Y),
        Etale ((forgetToScheme S).map f) ∧ (forgetToScheme S).map f w = z ∧
        IsIso (((forgetToScheme S).map f).residueFieldMap w) ∧
        ∃ t : P.obj (op Y), φ.app (op Y) t = Q.map f.op β)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)] :
    Function.Surjective (genericA1SectionsMap φ X) := by
  classical
  intro α; induction α using Quotient.ind with
  | _ a =>
    let U_sm := openObj X a.1.1
    have ha_ne : Nonempty a.1.1.toScheme := a.1.2.to_subtype
    have : Nonempty ((forgetToScheme S).obj U_sm) := ha_ne
    have : IsIntegral ((forgetToScheme S).obj U_sm) :=
      @isIntegral_of_isOpenImmersion _ _ a.1.1.ι a.1.1.instIsOpenImmersionι ‹_› ha_ne
    let Y := U_sm ⨯ affineLine S; let π : Y ⟶ U_sm := Limits.prod.fst
    have := isNoetherian_forgetToScheme U_sm; have := isNoetherian_forgetToScheme Y
    let eA1 : (forgetToScheme S).obj Y ≅ 𝔸(PUnit.{u + 1}; (forgetToScheme S).obj U_sm) :=
      (isPullback_prod_affineLine U_sm).isoIsPullback _ _
        (AffineSpace.isPullback_map (n := PUnit.{u + 1}) ((forget S).obj U_sm).hom).flip
    have : Nonempty ((forgetToScheme S).obj Y) :=
      let ⟨u⟩ := ha_ne; ⟨(forgetToScheme S).map (a1ZeroSection U_sm) u⟩
    have : IsIntegral ((forgetToScheme S).obj Y) := isIntegral_of_isOpenImmersion eA1.hom
    have : Smooth (𝔸(PUnit.{u + 1}; S) ↘ S) :=
      inferInstanceAs (Smooth ((forget S).obj (affineLine S)).hom)
    have hFlatA1 : Flat (𝔸(PUnit.{u + 1}; S) ↘ S) := inferInstance
    have : Flat ((forgetToScheme S).map π) :=
      MorphismProperty.of_isPullback (isPullback_prod_affineLine U_sm).flip hFlatA1
    let ηU := genericPoint ((forgetToScheme S).obj U_sm)
    let K := ((forgetToScheme S).obj U_sm).residueField ηU
    let eFib : ((forgetToScheme S).map π).fiber ηU ≅ Spec (.of (Polynomial K)) :=
      ((AffineSpace.isPullback_map (n := PUnit.{u + 1})
          (((forgetToScheme S).obj U_sm).fromSpecResidueField ηU ≫
            ((forget S).obj U_sm).hom)).isoIsPullback
        _ _ ((IsPullback.of_hasPullback ((forgetToScheme S).map π)
          (((forgetToScheme S).obj U_sm).fromSpecResidueField ηU)).paste_horiz
          (isPullback_prod_affineLine U_sm).flip)).symm ≪≫
        AffineSpace.SpecIso PUnit.{u + 1} K ≪≫
        Scheme.Spec.mapIso
          (MvPolynomial.uniqueAlgEquiv K PUnit.{u + 1}).toRingEquiv.symm.toCommRingCatIso.op
    have hE_co : ∀ p ∈ ((forgetToScheme S).map π) ⁻¹' {ηU}, Order.coheight p ≤ 1 := fun p hp ↦ by
      have hdim := ((forgetToScheme S).map π).coheight_eq_coheight_add_coheight_preimage
        (Flat.generalizingMap _) p
      have hη0 : Order.coheight (((forgetToScheme S).map π) p) = 0 := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hp; rw [hp, Order.coheight_eq_zero]
        exact fun y hle ↦ (Specializes.antisymm (Scheme.le_iff_specializes.mp hle)
          (genericPoint_specializes y)).eq ▸ le_rfl
      have hhomeo : (((forgetToScheme S).map π) ⁻¹' {((forgetToScheme S).map π) p}) ≃o
          Spec (.of (Polynomial K)) :=
        let htot :=
          (Homeomorph.setCongr (by rw [show ((forgetToScheme S).map π) p = ηU from hp])).trans
            ((((forgetToScheme S).map π).fiberHomeo ηU).symm.trans eFib.hom.homeomorph)
        { toEquiv := htot.toEquiv
          map_rel_iff' := fun {a b} ↦ by
            change htot a ≤ htot b ↔ a ≤ b
            rw [Scheme.le_iff_specializes, htot.isInducing.specializes_iff]
            exact ⟨fun h ↦ Scheme.le_iff_specializes.mpr
                (Topology.IsInducing.subtypeVal.specializes_iff.mpr h),
              fun h ↦ Topology.IsInducing.subtypeVal.specializes_iff.mp
                (Scheme.le_iff_specializes.mp h)⟩ }
      have hfib_le : Order.coheight (⟨p, rfl⟩ :
          ((forgetToScheme S).map π) ⁻¹' {((forgetToScheme S).map π) p}) ≤ 1 := by
        let p_sub : ((forgetToScheme S).map π) ⁻¹' {((forgetToScheme S).map π) p} := ⟨p, rfl⟩
        rw [← Order.coheight_orderIso hhomeo p_sub]
        let q : PrimeSpectrum (Polynomial K) := hhomeo p_sub
        have hq : (q.asIdeal.height : WithBot ℕ∞) ≤ 1 :=
          (Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top').trans
            (by exact_mod_cast
              Ring.krullDimLE_iff.mp (IsPrincipalIdealRing.krullDimLE_one (Polynomial K)))
        rw [← idealHeight_eq_coheight (.of (Polynomial K)) q]; exact WithBot.coe_le_coe.mp hq
      rw [hdim, hη0, zero_add]; exact hfib_le
    obtain ⟨W, hEW, b, hb⟩ := exists_open_lift_of_subset_codim_le_one φ hGlue hQ hGen hLoc
      Y a.2 (((forgetToScheme S).map π) ⁻¹' {ηU}) hE_co
    let Z : Set ((forgetToScheme S).obj Y) := (W : Set _)ᶜ
    have : QuasiSober Z := W.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.quasiSober
    let Kcl : Set ((forgetToScheme S).obj U_sm) :=
      ⋃ D : irreducibleComponents Z,
        closure ({(forgetToScheme S).map π D.2.1.genericPoint.1} : Set _)
    have : Finite (irreducibleComponents Z) :=
      NoetherianSpace.finite_irreducibleComponents.to_subtype
    have hKcl_closed : IsClosed Kcl := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    have hη_notK : ηU ∉ Kcl := by
      simp only [Kcl, Set.mem_iUnion, Subtype.exists]; rintro ⟨D, hD, hmem⟩
      let d := hD.1.genericPoint
      have hsp : (forgetToScheme S).map π d.1 ⤳ ηU := specializes_iff_mem_closure.mpr hmem
      exact d.2 (hEW (Specializes.antisymm hsp (genericPoint_specializes _)).eq)
    let V0 : ((forgetToScheme S).obj U_sm).Opens := ⟨Kclᶜ, hKcl_closed.isOpen_compl⟩
    have hV0_sub : ∀ y : (forgetToScheme S).obj Y, (forgetToScheme S).map π y ∈ V0 → y ∈ W := by
      intro y hy; by_contra hyZ
      let D := irreducibleComponent (⟨y, hyZ⟩ : Z)
      have hD := irreducibleComponent_mem_irreducibleComponents (⟨y, hyZ⟩ : Z)
      have hsp : hD.1.genericPoint ⤳ (⟨y, hyZ⟩ : Z) := specializes_iff_mem_closure.mpr
        ((hD.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents D hD)).symm ▸
          mem_irreducibleComponent)
      exact hy (Set.mem_iUnion.mpr ⟨⟨D, hD⟩, specializes_iff_mem_closure.mp
        ((Topology.IsInducing.subtypeVal.specializes_iff.mpr hsp).map
          ((forgetToScheme S).map π).continuous)⟩)
    let V : ((forgetToScheme S).obj X).Opens := a.1.1.ι ''ᵁ V0
    have hVa : V ≤ a.1.1 := by rintro _ ⟨u, _, rfl⟩; exact u.2
    have hV_ne : (V : Set _).Nonempty :=
      ⟨a.1.1.ι (ηU : a.1.1), a.1.1.ι.apply_mem_image_iff.mpr hη_notK⟩
    have hmap_mem : ∀ z, (forgetToScheme S).map (openA1Hom X hVa) z ∈ W := fun z ↦ by
      apply hV0_sub
      have hπ : ((forgetToScheme S).map (openA1Hom X hVa ≫ π)) z ∈ V0 := by
        change ((forgetToScheme S).map
          (Limits.prod.map (openHom X hVa) (𝟙 _) ≫ Limits.prod.fst)) z ∈ V0
        rw [Limits.prod.map_fst, (forgetToScheme S).map_comp, Scheme.Hom.comp_apply]
        let xV := (forgetToScheme S).map
          (Limits.prod.fst : openObj X V ⨯ affineLine S ⟶ openObj X V) z
        rcases (openHom_apply_val X hVa xV ▸ xV.2 :
          ((forgetToScheme S).map (openHom X hVa) xV).1 ∈ V) with ⟨u, huV0, hu_eq⟩
        exact Subtype.ext hu_eq ▸ huV0
      simpa only [(forgetToScheme S).map_comp, Scheme.Hom.comp_apply] using hπ
    let liftW := openLiftHom (openA1Hom X hVa) W hmap_mem
    refine ⟨genericA1Sections.mk ⟨V, hV_ne⟩ (P.map liftW.op b),
      genericA1Sections.mk_eq_iff.mpr ⟨⟨V, hV_ne⟩, le_rfl, hVa, ?_⟩⟩
    rw [openA1Hom_refl, op_id, Q.map_id]
    change φ.app _ (P.map liftW.op b) = Q.map (openA1Hom X hVa).op a.2
    rw [← nat_apply, hb, ← map_comp_apply, ← op_comp, openLiftHom_comp_openι]

/-- **Corollary `S` (Section 2, line 569).** If `G` is a Nisnevich sheaf on `SmoothOver S` over a
regular Noetherian base that is homotopy invariant in one variable, then `chainSheaf G` is also
homotopy invariant in one variable. -/
theorem isHomotopyInvariantInOneVariable_chainSheaf {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))}
    (hG : IsHomotopyInvariantInOneVariable G.obj) :
    IsHomotopyInvariantInOneVariable (chainSheaf G).obj := by
  rw [isHomotopyInvariantInOneVariable_iff_surjective]; intro X _ α
  obtain ⟨β, rfl⟩ := surjective_genericA1SectionsMap (toChainSheaf G).hom
    (HasNisnevichGluing.of_isSheaf G.2) (chainSheaf G).2
    (fun Z _ ↦ bijective_toChainSheaf_genericSections hG Z)
    (exists_nisnevich_lift_toChainSheaf G) X α
  obtain ⟨x, rfl⟩ := (hG X).2 β
  exact ⟨genericSectionsMap (toChainSheaf G).hom X x, genericA1Proj_naturality _ X x⟩

/-- **Corollary `inf` (Section 2, line 583, part 1).** If `G` is a Nisnevich sheaf on
`SmoothOver S` over a regular Noetherian base that is homotopy invariant in one variable, then
`G(k(X)) → \mathcal{L}(G)(k(X))` is bijective for every smooth integral `X`. -/
theorem bijective_toA1LimitSheaf_genericSections {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))}
    (hG : IsHomotopyInvariantInOneVariable G.obj)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)] :
    Function.Bijective (genericSectionsMap (toA1LimitSheaf G).hom X) := by
  have hIter : ∀ n : ℕ, IsHomotopyInvariantInOneVariable (chainSheafIter G n).obj :=
    Nat.rec hG (fun _ ↦ isHomotopyInvariantInOneVariable_chainSheaf)
  have hStep : ∀ n : ℕ, Function.Bijective (genericSectionsMap (chainSheafStep G n).hom X) :=
    fun n ↦ bijective_toChainSheaf_genericSections (hIter n) X
  have hTrans : ∀ {m n : ℕ} (h : m ≤ n),
      Function.Bijective (genericSectionsMap (chainSheafTransition G h).hom X) := by
    intro m n h; induction h with
    | refl =>
      have : genericSectionsMap (chainSheafTransition G (le_refl m)).hom X = id := by
        ext x; induction x using Quotient.ind with
        | _ a =>
          change genericSectionsMap _ X (genericSections.mk a.1 a.2) = _
          rw [genericSectionsMap_mk, chainSheafTransition_refl]; rfl
      rw [this]; exact Function.bijective_id
    | @step k h ih =>
      have hcomp : genericSectionsMap (chainSheafTransition G (Nat.le_succ_of_le h)).hom X =
          genericSectionsMap (chainSheafStep G k).hom X ∘
            genericSectionsMap (chainSheafTransition G h).hom X := by
        ext x
        rw [← chainSheafTransition_le_succ G k, ← chainSheafTransition_comp G h (Nat.le_succ k)]
        exact genericSectionsMap_comp _ _ X x
      rw [hcomp]; exact (hStep k).comp ih
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        obtain ⟨W, hWa, hWb, hWeq⟩ := genericSections.mk_eq_iff.mp hxy
        have hEq0 : (toA1LimitSheaf G).hom.app (op (openObj X W.1))
            (G.obj.map (openHom X hWa).op a.2) =
            (toA1LimitSheaf G).hom.app (op (openObj X W.1))
              (G.obj.map (openHom X hWb).op b.2) := by
          rw [← nat_apply, ← nat_apply]; exact hWeq
        rw [toA1LimitSheaf_eq] at hEq0
        obtain ⟨m, hm, hmeq⟩ := (chainSheafIterToA1Limit_eq_iff G (openObj X W.1)).mp hEq0
        apply (hTrans hm).1
        refine genericSections.mk_eq_iff.mpr ⟨W, hWa, hWb, ?_⟩
        rw [nat_apply, nat_apply]; exact hmeq
  · induction y using Quotient.ind with
    | _ a =>
      obtain ⟨n, t, ht⟩ := exists_chainSheafIter_of_a1LimitSheaf G (openObj X a.1.1) a.2
      obtain ⟨x, hx⟩ := (hTrans (Nat.zero_le n)).2 (genericSections.mk a.1 t)
      have hfac : genericSectionsMap (toA1LimitSheaf G).hom X x =
          genericSectionsMap (chainSheafIterToA1Limit G n).hom X
            (genericSectionsMap (chainSheafTransition G (Nat.zero_le n)).hom X x) := by
        rw [← genericSectionsMap_comp, show (chainSheafTransition G (Nat.zero_le n)).hom ≫
            (chainSheafIterToA1Limit G n).hom = (toA1LimitSheaf G).hom from
          congrArg (fun η ↦ η.hom) ((chainSheafTransition_comp_chainSheafIterToA1Limit G
            (Nat.zero_le n)).trans (toA1LimitSheaf_eq G).symm)]; rfl
      exact ⟨x, by rw [hfac, hx, genericSectionsMap_mk, ht]; rfl⟩

/-- **Corollary `inf` (Section 2, line 583, part 2).** Under the hypotheses of
`bijective_toA1LimitSheaf_genericSections`,
`G(\mathbb{A}^1_{k(X)}) → \mathcal{L}(G)(\mathbb{A}^1_{k(X)})` is also bijective. -/
theorem bijective_toA1LimitSheaf_genericA1Sections {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))}
    (hG : IsHomotopyInvariantInOneVariable G.obj)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)] :
    Function.Bijective (genericA1SectionsMap (toA1LimitSheaf G).hom X) := by
  have hsq : genericA1SectionsMap (toA1LimitSheaf G).hom X ∘ genericA1Proj G.obj X =
      genericA1Proj (a1LimitSheaf G).obj X ∘ genericSectionsMap (toA1LimitSheaf G).hom X :=
    funext fun x ↦ (genericA1Proj_naturality (toA1LimitSheaf G).hom X x).symm
  have hR : Function.Bijective
      (genericA1Proj (a1LimitSheaf G).obj X ∘ genericSectionsMap (toA1LimitSheaf G).hom X) :=
    ((isA1Invariant_a1LimitSheaf G).isHomotopyInvariantInOneVariable X).comp
      (bijective_toA1LimitSheaf_genericSections hG X)
  rw [← hsq] at hR; exact (Function.Bijective.of_comp_iff _ (hG X)).mp hR

/-- **Choudhury's Theorem (Theorem 3.1 / Corollary 3.2).** If a presheaf `P` on `SmoothOver S`
over a regular Noetherian base is homotopy invariant in one variable and satisfies Nisnevich gluing
(`HasNisnevichGluing P`), then its Nisnevich sheafification `a_Nis(P)` is homotopy invariant in one
variable. -/
theorem isHomotopyInvariantInOneVariable_sheafify_of_hasNisnevichGluing {S : Scheme.{u}}
    [IsNoetherian S] [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {P : (SmoothOver S)ᵒᵖ ⥤ Type (u + 1)} (hP : IsHomotopyInvariantInOneVariable P)
    (hGlue : HasNisnevichGluing P) :
    IsHomotopyInvariantInOneVariable (sheafify (smoothNisnevichTopology S) P) := by
  rw [isHomotopyInvariantInOneVariable_iff_surjective]; intro X _ α
  obtain ⟨β, rfl⟩ := surjective_genericA1SectionsMap (toSheafify (smoothNisnevichTopology S) P)
    hGlue ((presheafToSheaf (smoothNisnevichTopology S) (Type (u + 1))).obj P).property
    (fun Z _ ↦ bijective_genericSectionsMap_toSheafify P Z)
    (fun Z β z ↦ exists_nisnevich_lift_of_toSheafify P Z β z) X α
  obtain ⟨x, rfl⟩ := (hP X).2 β
  exact ⟨genericSectionsMap (toSheafify (smoothNisnevichTopology S) P) X x,
    genericA1Proj_naturality _ X x⟩

/-- **Corollary `comparison` (Section 2, line 589, part 1).** For any $\mathbb{A}^1$-invariant
presheaf `P` with Nisnevich gluing on `SmoothOver S` over a regular Noetherian base, letting
`F := a_Nis(P)` be its Nisnevich sheafification, `F(k(X)) → \mathcal{L}(F)(k(X))` is bijective. -/
theorem bijective_toA1LimitSheaf_sheafify_genericSections {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {P : (SmoothOver S)ᵒᵖ ⥤ Type (u + 1)} (hP : IsA1Invariant P) (hGlue : HasNisnevichGluing P)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)] :
    Function.Bijective (genericSectionsMap
      (toA1LimitSheaf
        ((presheafToSheaf (smoothNisnevichTopology S) (Type (u + 1))).obj P)).hom X) :=
  bijective_toA1LimitSheaf_genericSections
    (isHomotopyInvariantInOneVariable_sheafify_of_hasNisnevichGluing
      hP.isHomotopyInvariantInOneVariable hGlue) X

/-- **Corollary `comparison` (Section 2, line 589, part 2).** Under the hypotheses of
`bijective_toA1LimitSheaf_sheafify_genericSections`,
`F(\mathbb{A}^1_{k(X)}) → \mathcal{L}(F)(\mathbb{A}^1_{k(X)})` is also bijective. -/
theorem bijective_toA1LimitSheaf_sheafify_genericA1Sections {S : Scheme.{u}} [IsNoetherian S]
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    {P : (SmoothOver S)ᵒᵖ ⥤ Type (u + 1)} (hP : IsA1Invariant P) (hGlue : HasNisnevichGluing P)
    (X : SmoothOver S) [IsIntegral ((forgetToScheme S).obj X)] :
    Function.Bijective (genericA1SectionsMap
      (toA1LimitSheaf
        ((presheafToSheaf (smoothNisnevichTopology S) (Type (u + 1))).obj P)).hom X) :=
  bijective_toA1LimitSheaf_genericA1Sections
    (isHomotopyInvariantInOneVariable_sheafify_of_hasNisnevichGluing
      hP.isHomotopyInvariantInOneVariable hGlue) X

/-! ### 2. Morel's $\mathbb{A}^1$-Invariance Conjecture and Witnesses over $\mathbb{Q}$ -/

/-- **Morel's $\mathbb{A}^1$-invariance conjecture (presheaf-gluing formulation).** Asserts over a
base scheme `S` that the Nisnevich sheafification of every $\mathbb{A}^1$-invariant presheaf on
`SmoothOver S` satisfying Nisnevich gluing is again $\mathbb{A}^1$-invariant. Stated purely as a
`Prop` hypothesis (following the `RiemannHypothesis` pattern, never a `megatheorem`). -/
def MorelA1InvarianceConjecture (S : Scheme.{u}) : Prop :=
  ∀ (P : (SmoothOver S)ᵒᵖ ⥤ Type (u + 1)),
    IsA1Invariant P → HasNisnevichGluing P →
      IsA1Invariant (sheafify (smoothNisnevichTopology S) P)

/-- Definitional unfolding of `SmoothOver.MorelA1InvarianceConjecture`. -/
theorem morelA1InvarianceConjecture_def (S : Scheme.{u}) :
    MorelA1InvarianceConjecture S =
      ∀ (P : (SmoothOver S)ᵒᵖ ⥤ Type (u + 1)),
        IsA1Invariant P → HasNisnevichGluing P →
          IsA1Invariant (sheafify (smoothNisnevichTopology S) P) := rfl

/-- Conditional on `MorelA1InvarianceConjecture S`, the chain-sheaf morphism
`a_Nis(P) → \mathcal{S}(a_Nis(P))` is an isomorphism for every $\mathbb{A}^1$-invariant presheaf
`P` with Nisnevich gluing. -/
theorem isIso_toChainSheaf_sheafify_of_morelA1InvarianceConjecture {S : Scheme.{u}}
    (hMorel : MorelA1InvarianceConjecture S) {P : (SmoothOver S)ᵒᵖ ⥤ Type (u + 1)}
    (hP : IsA1Invariant P) (hGlue : HasNisnevichGluing P) :
    IsIso (toChainSheaf ((presheafToSheaf (smoothNisnevichTopology S) (Type (u + 1))).obj P)) :=
  isIso_toChainSheaf_of_isA1Invariant (hMorel P hP hGlue)

/-- Positive witness over $\mathbb{Q}$: $\mathbb{G}_{m, \mathbb{Q}}$ is homotopy invariant in one
variable. -/
theorem isHomotopyInvariantInOneVariable_multiplicativeGroup_rat :
    IsHomotopyInvariantInOneVariable
      (yoneda.obj (multiplicativeGroup (Spec (.of ℚ)))) :=
  ((isA1Rigid_def _).mp isA1Rigid_multiplicativeGroup_rat).isHomotopyInvariantInOneVariable

/-- Negative witness over $\mathbb{Q}$: $\mathbb{A}^1_{\mathbb{Q}}$ is not homotopy invariant in
one variable. -/
theorem not_isHomotopyInvariantInOneVariable_affineLine_rat :
    ¬ IsHomotopyInvariantInOneVariable (yoneda.obj (affineLine (Spec (.of ℚ)))) := by
  intro h
  let S := Spec (.of ℚ); let X := base S
  have : IsIntegral ((forgetToScheme S).obj X) := inferInstanceAs (IsIntegral (Spec (.of ℚ)))
  let pt : (forgetToScheme S).obj X := (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of ℚ))
  let α : genericA1Sections (yoneda.obj (affineLine S)) X :=
    genericA1Sections.mk ⟨⊤, ⟨pt, trivial⟩⟩ Limits.prod.snd
  obtain ⟨W, hW, _, hWeq⟩ := genericSections.mk_eq_iff.mp (h.genericA1Zero_eq_genericA1One X α)
  have h1 : (openHom X hW ≫ a1ZeroSection (openObj X ⊤)) ≫ Limits.prod.snd =
      (openHom X hW ≫ a1OneSection (openObj X ⊤)) ≫ Limits.prod.snd := hWeq
  have h01 : ((forgetToScheme S).map ((isTerminalBase S).from (openObj X W.1) ≫
      a1SectionZero S)).appTop (AffineSpace.coord S PUnit.unit) =
      ((forgetToScheme S).map ((isTerminalBase S).from (openObj X W.1) ≫
      a1SectionOne S)).appTop (AffineSpace.coord S PUnit.unit) := by
    have hL : openHom X hW ≫ a1ZeroSection (openObj X ⊤) ≫ Limits.prod.snd =
        (isTerminalBase S).from (openObj X W.1) ≫ a1SectionZero S := by
      rw [a1ZeroSection_snd, ← Category.assoc]; congr 1; exact (isTerminalBase S).hom_ext _ _
    have hR : openHom X hW ≫ a1OneSection (openObj X ⊤) ≫ Limits.prod.snd =
        (isTerminalBase S).from (openObj X W.1) ≫ a1SectionOne S := by
      rw [a1OneSection_snd, ← Category.assoc]; congr 1; exact (isTerminalBase S).hom_ext _ _
    rw [← hL, ← hR, ← Category.assoc, ← Category.assoc, h1]
  have h0 : ((forgetToScheme S).map ((isTerminalBase S).from (openObj X W.1) ≫
      a1SectionZero S)).appTop (AffineSpace.coord S PUnit.unit) = 0 := by
    rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_appTop]
    have hz : ((forgetToScheme S).map (a1SectionZero S)).appTop
        (AffineSpace.coord S PUnit.unit) = 0 := by
      change (AffineSpace.homOfVector (n := PUnit.{1}) (𝟙 S) (fun _ ↦ 0)).appTop _ = 0
      rw [AffineSpace.homOfVector_appTop_coord]
    change ((forgetToScheme S).map ((isTerminalBase S).from (openObj X W.1))).appTop
      (((forgetToScheme S).map (a1SectionZero S)).appTop (AffineSpace.coord S PUnit.unit)) = 0
    rw [hz, map_zero]
  have h1' : ((forgetToScheme S).map ((isTerminalBase S).from (openObj X W.1) ≫
      a1SectionOne S)).appTop (AffineSpace.coord S PUnit.unit) = 1 := by
    rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_appTop]
    have ho : ((forgetToScheme S).map (a1SectionOne S)).appTop
        (AffineSpace.coord S PUnit.unit) = 1 := by
      change (AffineSpace.homOfVector (n := PUnit.{1}) (𝟙 S) (fun _ ↦ 1)).appTop _ = 1
      rw [AffineSpace.homOfVector_appTop_coord]
    change ((forgetToScheme S).map ((isTerminalBase S).from (openObj X W.1))).appTop
      (((forgetToScheme S).map (a1SectionOne S)).appTop (AffineSpace.coord S PUnit.unit)) = 1
    rw [ho, map_one]
  rw [h0, h1'] at h01
  have : Nonempty (⊤ : ((forgetToScheme S).obj (openObj X W.1)).Opens) :=
    let ⟨w, hw⟩ := W.2; ⟨⟨⟨w, hw⟩, trivial⟩⟩
  have : Nontrivial Γ((forgetToScheme S).obj (openObj X W.1), ⊤) :=
    Scheme.component_nontrivial _ ⊤
  exact zero_ne_one h01

/-- Positive witness over $\mathbb{Q}$: the representable Nisnevich sheaf
$\mathbb{G}_{m, \mathbb{Q}}$ satisfies `HasNisnevichGluing`. -/
theorem hasNisnevichGluing_multiplicativeGroup_rat :
    HasNisnevichGluing (yoneda.obj (multiplicativeGroup (Spec (.of ℚ)))) :=
  HasNisnevichGluing.of_isSheaf <| (isSheaf_iff_isSheaf_of_type _ _).mpr <|
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- Negative witness over $\mathbb{Q}$: the subpresheaf of morphisms to $\mathbb{A}^1_{\mathbb{Q}}$
factoring through either $D(t)$ or $D(t - 1)$ does not satisfy `HasNisnevichGluing`. -/
theorem not_hasNisnevichGluing_affineLineCoverSubpresheaf_rat :
    ∃ P : (SmoothOver (Spec (.of ℚ)))ᵒᵖ ⥤ Type 1, ¬ HasNisnevichGluing P := by
  let S := Spec (.of ℚ); let A1 := affineLine S
  let t : Γ((forgetToScheme S).obj A1, ⊤) := AffineSpace.coord S PUnit.unit
  let U : ((forgetToScheme S).obj A1).Opens := ((forgetToScheme S).obj A1).basicOpen t
  let V : ((forgetToScheme S).obj A1).Opens := ((forgetToScheme S).obj A1).basicOpen (t - 1)
  let P : (SmoothOver S)ᵒᵖ ⥤ Type 1 :=
    { obj := fun Z ↦ ULift.{1} { f : Z.unop ⟶ A1 //
        Set.range ((forgetToScheme S).map f) ⊆ U ∨ Set.range ((forgetToScheme S).map f) ⊆ V }
      map := fun g ↦ TypeCat.ofHom fun x ↦ ⟨⟨g.unop ≫ x.down.1, by
        have hsub : Set.range ((forgetToScheme S).map (g.unop ≫ x.down.1)) ⊆
            Set.range ((forgetToScheme S).map x.down.1) := by
          rintro _ ⟨y, rfl⟩
          rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
        exact x.down.2.imp (hsub.trans ·) (hsub.trans ·)⟩⟩
      map_id := fun _ ↦ by ext ⟨⟨_, _⟩⟩; exact Category.id_comp _
      map_comp := fun _ _ ↦ by ext x; dsimp; exact Category.assoc _ _ _ }
  refine ⟨P, fun hGlue ↦ ?_⟩
  have hsq := isOpen_inter_elementaryDistinguishedSquare A1 U V
  let sU : P.obj (op (openObj A1 U)) :=
    ⟨⟨openι A1 U, Or.inl (by change Set.range U.ι ⊆ U; rw [Scheme.Opens.range_ι])⟩⟩
  let sV : P.obj (op (openObj A1 V)) :=
    ⟨⟨openι A1 V, Or.inr (by change Set.range V.ι ⊆ V; rw [Scheme.Opens.range_ι])⟩⟩
  obtain ⟨s, hsU, hsV⟩ := hGlue hsq sU sV (by
    apply ULift.ext; apply Subtype.ext; change openHom A1 _ ≫ openι A1 U = openHom A1 _ ≫ openι A1 V
    rw [openHom_comp_openι, openHom_comp_openι])
  have hU_sub : (U : Set _) ⊆ Set.range ((forgetToScheme S).map s.down.1) := fun x hx ↦ by
    have hfac : openHom A1 (le_sup_left : U ≤ U ⊔ V) ≫ s.down.1 = openι A1 U :=
      congrArg (fun z ↦ z.down.1) hsU
    let u : (forgetToScheme S).obj (openObj A1 U) := (⟨x, hx⟩ : U.toScheme)
    refine ⟨(forgetToScheme S).map (openHom A1 (le_sup_left : U ≤ U ⊔ V)) u, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← (forgetToScheme S).map_comp, hfac, forgetToScheme_map_openι]; rfl
  have hV_sub : (V : Set _) ⊆ Set.range ((forgetToScheme S).map s.down.1) := fun x hx ↦ by
    have hfac : openHom A1 (le_sup_right : V ≤ U ⊔ V) ≫ s.down.1 = openι A1 V :=
      congrArg (fun z ↦ z.down.1) hsV
    let v : (forgetToScheme S).obj (openObj A1 V) := (⟨x, hx⟩ : V.toScheme)
    refine ⟨(forgetToScheme S).map (openHom A1 (le_sup_right : V ≤ U ⊔ V)) v, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← (forgetToScheme S).map_comp, hfac, forgetToScheme_map_openι]; rfl
  let pt : (forgetToScheme S).obj (base S) := (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of ℚ))
  let f0 := (forgetToScheme S).map (a1SectionZero S)
  let f1 := (forgetToScheme S).map (a1SectionOne S)
  let p0 := f0 pt; let p1 := f1 pt
  have hp0_notU : p0 ∉ U := fun hmem ↦ by
    have hunit := ((Scheme.mem_basicOpen _ t p0 (Set.mem_univ p0)).mp hmem).map (f0.stalkMap pt).hom
    rw [Scheme.Hom.germ_stalkMap_apply] at hunit
    change IsUnit (((forgetToScheme S).obj (base S)).presheaf.germ _ pt _ (f0.appTop t)) at hunit
    have hst : f0.appTop t = 0 := by
      change (AffineSpace.homOfVector (n := PUnit.{1}) (𝟙 S) (fun _ ↦ 0)).appTop _ = 0
      rw [AffineSpace.homOfVector_appTop_coord]
    rw [hst, map_zero] at hunit; exact not_isUnit_zero hunit
  have hp0_V : p0 ∈ V := by
    have hst : f0.appTop (t - 1) = -1 := by
      rw [map_sub, map_one]
      change (AffineSpace.homOfVector (n := PUnit.{1}) (𝟙 S) (fun _ ↦ 0)).appTop _ - 1 = -1
      rw [AffineSpace.homOfVector_appTop_coord, zero_sub]
    have hunit : IsUnit (((forgetToScheme S).obj (base S)).presheaf.germ (f0 ⁻¹ᵁ ⊤) pt
        (Set.mem_univ (f0 pt)) (f0.app ⊤ (t - 1))) := by
      change IsUnit (((forgetToScheme S).obj (base S)).presheaf.germ _ pt _ (f0.appTop (t - 1)))
      rw [hst, map_neg, map_one]; exact isUnit_one.neg
    rw [← Scheme.Hom.germ_stalkMap_apply] at hunit
    exact (Scheme.mem_basicOpen _ (t - 1) p0 (Set.mem_univ p0)).mpr
      (isUnit_of_map_unit (f0.stalkMap pt).hom _ hunit)
  have hp1_notV : p1 ∉ V := fun hmem ↦ by
    have hunit := ((Scheme.mem_basicOpen _ (t - 1) p1 (Set.mem_univ p1)).mp hmem).map
      (f1.stalkMap pt).hom
    rw [Scheme.Hom.germ_stalkMap_apply] at hunit
    change IsUnit (((forgetToScheme S).obj (base S)).presheaf.germ _ pt _
      (f1.appTop (t - 1))) at hunit
    have hst : f1.appTop (t - 1) = 0 := by
      rw [map_sub, map_one]
      change (AffineSpace.homOfVector (n := PUnit.{1}) (𝟙 S) (fun _ ↦ 1)).appTop _ - 1 = 0
      rw [AffineSpace.homOfVector_appTop_coord, sub_self]
    rw [hst, map_zero] at hunit; exact not_isUnit_zero hunit
  have hp1_U : p1 ∈ U := by
    have hst : f1.appTop t = 1 := by
      change (AffineSpace.homOfVector (n := PUnit.{1}) (𝟙 S) (fun _ ↦ 1)).appTop _ = 1
      rw [AffineSpace.homOfVector_appTop_coord]
    have hunit : IsUnit (((forgetToScheme S).obj (base S)).presheaf.germ (f1 ⁻¹ᵁ ⊤) pt
        (Set.mem_univ (f1 pt)) (f1.app ⊤ t)) := by
      change IsUnit (((forgetToScheme S).obj (base S)).presheaf.germ _ pt _ (f1.appTop t))
      rw [hst, map_one]; exact isUnit_one
    rw [← Scheme.Hom.germ_stalkMap_apply] at hunit
    exact (Scheme.mem_basicOpen _ t p1 (Set.mem_univ p1)).mpr
      (isUnit_of_map_unit (f1.stalkMap pt).hom _ hunit)
  rcases s.down.2 with hsubU | hsubV
  · exact hp0_notU (hsubU (hV_sub hp0_V))
  · exact hp1_notV (hsubV (hU_sub hp1_U))

end

end SmoothOver

end AlgebraicGeometry
