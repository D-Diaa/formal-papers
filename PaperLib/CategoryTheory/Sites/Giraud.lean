module

public import PaperLib.CategoryTheory.Sites.EpimorphicSite
public import Mathlib.Algebra.Category.ModuleCat.Basic

import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Giraud's Theorem and the Canonical Topology of a Grothendieck Topos

This module completes the proof of Giraud's Theorem
(`CategoryTheory.isGrothendieckTopos_iff_satisfiesGiraudAxioms`) for arbitrary locally `v`-small
categories `ℰ : Type u`, `[Category.{v} ℰ]` with finite limits, and proves the
canonical-topology sheaf equivalence `ℰ ≌ Sheaf (Sheaf.canonicalTopology ℰ) (Type v)`:

1. **Sufficiency (Restricted Yoneda equivalence)**:
   For a `v`-small generating set `G : I → ℰ`,
   `CategoryTheory.GrothendieckTopos.restrictedYonedaEquiv` constructs the equivalence
   `ℰ ≌ Sheaf (epimorphicTopology hG G hsep) (Type v)` by forming exact quotients of equivalence
   relations in `ℰ`.
2. **Giraud's Theorem and canonical-topology equivalence**:
   `CategoryTheory.isGrothendieckTopos_iff_satisfiesGiraudAxioms`,
   `CategoryTheory.SatisfiesGiraudAxioms.canonicalSheafEquiv`, and
   `CategoryTheory.SatisfiesGiraudAxioms.inducedCanonicalSheafEquiv`.
3. **Witnesses**:
   `CategoryTheory.Types.isGrothendieckTopos`, `CategoryTheory.Types.satisfiesGiraudAxioms`,
   `CategoryTheory.not_satisfiesGiraudAxioms_moduleCat_int`, and
   `CategoryTheory.not_isGrothendieckTopos_moduleCat_int`.

## Main declarations

- `CategoryTheory.GrothendieckTopos.restrictedYonedaEquiv`.
- `CategoryTheory.isGrothendieckTopos_iff_satisfiesGiraudAxioms`.
- `CategoryTheory.SatisfiesGiraudAxioms.canonicalSheafEquiv`,
  `CategoryTheory.SatisfiesGiraudAxioms.inducedCanonicalSheafEquiv`.
- `CategoryTheory.Types.isGrothendieckTopos`, `CategoryTheory.Types.satisfiesGiraudAxioms`,
  `CategoryTheory.not_satisfiesGiraudAxioms_moduleCat_int`,
  `CategoryTheory.not_isGrothendieckTopos_moduleCat_int`.
-/

@[expose] public section

universe w v' u' v u

namespace CategoryTheory

open Category Limits Opposite PaperLib.CategoryTheory

section Sufficiency

namespace GrothendieckTopos

private noncomputable def isInitial_of_hom_isInitial {ℰ : Type u} [Category.{v} ℰ]
    (hUni : HasUniversalCoproducts.{v} ℰ) {Z P : ℰ} (hP : IsInitial P) (f : Z ⟶ P) :
    IsInitial Z := by
  let c : Cofan (PEmpty.elim : PEmpty.{v + 1} → ℰ) := Cofan.mk P fun e ↦ PEmpty.elim e
  have hc : IsColimit c := Cofan.IsColimit.mk c (fun s ↦ hP.to s.pt)
    (fun _ e ↦ PEmpty.elim e) (fun _ _ _ ↦ hP.hom_ext _ _)
  have hu : IsUniversalColimit c := (hUni PEmpty.{v + 1}).isUniversalColimit _ c hc
  let c' : Cofan (PEmpty.elim : PEmpty.{v + 1} → ℰ) := Cofan.mk Z fun e ↦ PEmpty.elim e
  have hc' : IsColimit c' := (hu c' (NatTrans.id _) f
    (by ext ⟨e⟩; exact PEmpty.elim e) (NatTrans.Equifibered.of_discrete _)
    (fun ⟨e⟩ ↦ PEmpty.elim e)).some
  exact IsInitial.ofUniqueHom (fun Y ↦ hc'.desc (Cofan.mk Y fun e ↦ PEmpty.elim e))
    (fun Y m ↦ hc'.hom_ext fun ⟨e⟩ ↦ PEmpty.elim e)

private lemma epi_sigmaDesc_pullback_cover {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    [HasCoproducts.{v} ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    {α : Type v} {D : α → ℰ} {Z : ℰ}
    (h : Z ⟶ ∐ D) :
    let α' := Σ (a : α) (k : InducedCategory ℰ G),
      ((inducedFunctor G).obj k ⟶ pullback h (Sigma.ι D a))
    Epi (Sigma.desc fun p : α' ↦ p.2.2 ≫ pullback.fst h (Sigma.ι D p.1)) := by
  let := hG.hasUniversalCoproducts
  have hdesc_id : Sigma.desc (Sigma.ι D) = 𝟙 (∐ D) := by
    apply Sigma.hom_ext; intro a; simp
  have hiso_pb : IsIso (pullback.fst h (Sigma.desc (Sigma.ι D))) := by
    rw [hdesc_id]
    exact ⟨⟨pullback.lift (𝟙 Z) h (by simp),
      by apply pullback.hom_ext <;> simp [pullback.condition], by simp⟩⟩
  have hcomp : (sigmaPullbackLeftIsoPullbackDesc h (Sigma.ι D)).hom ≫
      pullback.fst h (Sigma.desc (Sigma.ι D)) =
      Sigma.desc fun a ↦ pullback.fst h (Sigma.ι D a) :=
    sigmaPullbackLeftIsoPullbackDesc_hom_fst h (Sigma.ι D)
  have hiso_fst : IsIso (Sigma.desc fun a ↦ pullback.fst h (Sigma.ι D a)) := by
    rw [← hcomp]
    infer_instance
  refine ⟨fun {E} u v huv ↦ ?_⟩
  rw [← cancel_epi (Sigma.desc fun a ↦ pullback.fst h (Sigma.ι D a))]
  apply Sigma.hom_ext
  intro a
  simp only [Sigma.ι_comp_desc_assoc]
  refine hsep _ _ fun A hA w ↦ ?_
  obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff G A).mp hA
  let k : InducedCategory ℰ G := i
  have h1 := Sigma.ι (fun p : (Σ (a' : α) (k' : InducedCategory ℰ G),
      ((inducedFunctor G).obj k' ⟶ pullback h (Sigma.ι D a'))) ↦
      (inducedFunctor G).obj p.2.1) ⟨a, k, w⟩ ≫= huv
  simpa [assoc] using h1

private lemma isSubsingleton_of_isInitial {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    (F : Sheaf (epimorphicTopology hG G hsep) (Type v))
    {c : InducedCategory ℰ G} (hc : IsInitial ((inducedFunctor G).obj c))
    (x y : F.obj.obj (op c)) : x = y := by
  let := hG.hasCoproducts
  let ι := inducedFunctor G
  let src := ∐ fun p : SieveArrows G (⊥ : Sieve c) ↦ ι.obj p.1
  have hsrc : IsInitial src := IsInitial.ofUniqueHom
    (fun s ↦ Sigma.desc fun p ↦ False.elim p.2.2)
    (fun s m ↦ Sigma.hom_ext _ _ fun p ↦ False.elim p.2.2)
  let inv : ι.obj c ⟶ src := hc.to src
  let descMap : src ⟶ ι.obj c := Sigma.desc fun p : SieveArrows G (⊥ : Sieve c) ↦ ι.map p.2.1
  have hiso : IsIso descMap := ⟨⟨inv, hsrc.hom_ext _ _, hc.hom_ext _ _⟩⟩
  have hbot : (⊥ : Sieve c) ∈ epimorphicTopology hG G hsep c := by
    rw [mem_epimorphicTopology_iff]
    exact inferInstance
  exact ((isSheaf_iff_isSheaf_of_type _ _).mp F.property (⊥ : Sieve c) hbot).isSeparatedFor.ext
    fun _ _ h ↦ False.elim h

private structure RelIndex {𝒞 : Type v} [Category.{v} 𝒞] (F : 𝒞ᵒᵖ ⥤ Type v) where
  d : 𝒞
  c₁ : 𝒞
  c₂ : 𝒞
  α₁ : d ⟶ c₁
  α₂ : d ⟶ c₂
  x₁ : F.obj (op c₁)
  x₂ : F.obj (op c₂)
  eq : F.map α₁.op x₁ = F.map α₂.op x₂

private noncomputable def relLeft {ℰ : Type u} [Category.{v} ℰ] [HasCoproducts.{v} ℰ]
    {I : Type v} (G : I → ℰ) {J : GrothendieckTopology (InducedCategory ℰ G)}
    (F : Sheaf J (Type v)) :
    (∐ fun t : RelIndex F.obj ↦ (inducedFunctor G).obj t.d) ⟶
      ∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
        (inducedFunctor G).obj p.1 :=
  Sigma.desc fun t ↦ (inducedFunctor G).map t.α₁ ≫
    Sigma.ι (fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
      (inducedFunctor G).obj p.1) ⟨t.c₁, t.x₁⟩

private noncomputable def relRight {ℰ : Type u} [Category.{v} ℰ] [HasCoproducts.{v} ℰ]
    {I : Type v} (G : I → ℰ) {J : GrothendieckTopology (InducedCategory ℰ G)}
    (F : Sheaf J (Type v)) :
    (∐ fun t : RelIndex F.obj ↦ (inducedFunctor G).obj t.d) ⟶
      ∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
        (inducedFunctor G).obj p.1 :=
  Sigma.desc fun t ↦ (inducedFunctor G).map t.α₂ ≫
    Sigma.ι (fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
      (inducedFunctor G).obj p.1) ⟨t.c₂, t.x₂⟩

private lemma comp_assoc_pullback_left {ℰ : Type u} [Category.{v} ℰ] {W X Y Z A B C : ℰ}
    (u : W ⟶ X) (p : X ⟶ Y) (f : Y ⟶ Z) (a : Z ⟶ A)
    (v : Y ⟶ B) (s : B ⟶ C) (h : C ⟶ A)
    (hfa : f ≫ a = v ≫ s ≫ h) :
    (u ≫ p ≫ f) ≫ a = (u ≫ p ≫ v ≫ s) ≫ h := by
  simp only [Category.assoc, hfa]

private lemma comp_assoc_pullback_right {ℰ : Type u} [Category.{v} ℰ] {W X Y Z A B : ℰ}
    (u : W ⟶ X) (p : X ⟶ Y) (f : Y ⟶ Z) (a : Z ⟶ A)
    (s : X ⟶ B) (h : B ⟶ A)
    (hpf : p ≫ (f ≫ a) = s ≫ h) :
    (u ≫ p ≫ f) ≫ a = (u ≫ s) ≫ h := by
  simp only [Category.assoc, hpf]

private lemma essSurj_relTransCover {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    [HasCoproducts.{v} ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    (F : Sheaf (epimorphicTopology hG G hsep) (Type v))
    {RelObj : ℰ}
    (e : (∐ fun t : RelIndex F.obj ↦ (inducedFunctor G).obj t.d) ⟶ RelObj)
    [Epi e]
    (r₀ r₁ : RelObj ⟶
      ∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
        (inducedFunctor G).obj p.1)
    (her₀ : e ≫ r₀ = relLeft G F) (her₁ : e ≫ r₁ = relRight G F) :
    ∃ (β : Type v) (W : β → InducedCategory ℰ G)
      (u : ∀ b, (inducedFunctor G).obj (W b) ⟶ pullback r₁ r₀)
      (v : ∀ b, (inducedFunctor G).obj (W b) ⟶ RelObj),
      Epi (Sigma.desc u) ∧
        (∀ b, v b ≫ r₀ = u b ≫ pullback.fst r₁ r₀ ≫ r₀ ∧
          v b ≫ r₁ = u b ≫ pullback.snd r₁ r₀ ≫ r₁) := by
  let ι := inducedFunctor G
  let 𝒞 := InducedCategory ℰ G
  let I₀ : Type v := Σ c : 𝒞, F.obj.obj (op c)
  let A : ℰ := ∐ fun t : RelIndex F.obj ↦ ι.obj t.d
  let P := pullback r₁ r₀
  have huniE : UniversalEffectiveEpi e := hG.universalEffectiveEpi_of_epi e
  let e₁ : pullback (pullback.fst r₁ r₀) e ⟶ P := pullback.fst _ _
  have : EffectiveEpi (pullback.fst (pullback.fst r₁ r₀) e) :=
    PaperLib.CategoryTheory.IsPullback.effectiveEpi_fst
      (IsPullback.of_hasPullback (pullback.fst r₁ r₀) e)
  have instEpi1 : Epi e₁ := inferInstance
  let g₁ : pullback (pullback.fst r₁ r₀) e ⟶ RelObj :=
    pullback.fst (pullback.fst r₁ r₀) e ≫ pullback.snd r₁ r₀
  let P₂' := pullback g₁ e
  let e₂ : P₂' ⟶ pullback (pullback.fst r₁ r₀) e := pullback.fst g₁ e
  have : EffectiveEpi (pullback.fst g₁ e) :=
    PaperLib.CategoryTheory.IsPullback.effectiveEpi_fst (IsPullback.of_hasPullback g₁ e)
  have instEpi2 : Epi e₂ := inferInstance
  let p : P₂' ⟶ P := e₂ ≫ e₁
  let a₁ : P₂' ⟶ A := e₂ ≫ pullback.snd (pullback.fst r₁ r₀) e
  let a₂ : P₂' ⟶ A := pullback.snd g₁ e
  have ha₁ : a₁ ≫ e = p ≫ pullback.fst r₁ r₀ := by
    simp [a₁, p, e₂, e₁, assoc, pullback.condition]
  have ha₂ : a₂ ≫ e = p ≫ pullback.snd r₁ r₀ := by
    simp [a₂, p, e₂, e₁, g₁, assoc, pullback.condition]
  let α₁ := Σ (t₁ : RelIndex F.obj) (k₁ : 𝒞), (ι.obj k₁ ⟶ pullback a₁ (Sigma.ι _ t₁))
  let f₁ : ∀ i : α₁, ι.obj i.2.1 ⟶ P₂' := fun i ↦ i.2.2 ≫ pullback.fst a₁ (Sigma.ι _ i.1)
  have hepi₁ : Epi (Sigma.desc f₁) := epi_sigmaDesc_pullback_cover hG G hsep a₁
  let α₂ (i : α₁) := Σ (t₂ : RelIndex F.obj) (k₂ : 𝒞),
    (ι.obj k₂ ⟶ pullback (f₁ i ≫ a₂) (Sigma.ι _ t₂))
  let β := Σ i : α₁, α₂ i
  let W : β → 𝒞 := fun b ↦ b.2.2.1
  let gstep : ∀ b : β, ι.obj (W b) ⟶ P₂' :=
    fun b ↦ b.2.2.2 ≫ pullback.fst (f₁ b.1 ≫ a₂) (Sigma.ι _ b.2.1) ≫ f₁ b.1
  have hepi_g : Epi (Sigma.desc gstep) := ⟨fun {E} x y hxy ↦ by
    rw [← cancel_epi (Sigma.desc f₁)]
    apply Sigma.hom_ext; intro i
    simp only [Sigma.ι_comp_desc_assoc]
    have hepi₂ : Epi (Sigma.desc fun q : α₂ i ↦
        q.2.2 ≫ pullback.fst (f₁ i ≫ a₂) (Sigma.ι _ q.1)) :=
      epi_sigmaDesc_pullback_cover hG G hsep (f₁ i ≫ a₂)
    rw [← cancel_epi (Sigma.desc fun q : α₂ i ↦
        q.2.2 ≫ pullback.fst (f₁ i ≫ a₂) (Sigma.ι _ q.1))]
    apply Sigma.hom_ext; intro q
    have h1 := Sigma.ι (fun b : β ↦ ι.obj (W b)) ⟨i, q⟩ ≫= hxy
    simpa [gstep, assoc] using h1⟩
  let u : ∀ b : β, ι.obj (W b) ⟶ P := fun b ↦ gstep b ≫ p
  have hepi_u : Epi (Sigma.desc u) := by
    have hu_eq : Sigma.desc u = Sigma.desc gstep ≫ p := by
      apply Sigma.hom_ext; intro b; simp [u]
    rw [hu_eq]
    exact epi_comp _ _
  have hv : ∀ b : β, ∃ v : ι.obj (W b) ⟶ RelObj,
      v ≫ r₀ = u b ≫ pullback.fst r₁ r₀ ≫ r₀ ∧
      v ≫ r₁ = u b ≫ pullback.snd r₁ r₀ ≫ r₁ := fun b ↦ by
    let t₁ : RelIndex F.obj := b.1.1
    let t₂ : RelIndex F.obj := b.2.1
    let w₁ : ι.obj (W b) ⟶ ι.obj t₁.d :=
      b.2.2.2 ≫ pullback.fst (f₁ b.1 ≫ a₂) (Sigma.ι _ t₂) ≫
        b.1.2.2 ≫ pullback.snd a₁ (Sigma.ι _ t₁)
    let w₂ : ι.obj (W b) ⟶ ι.obj t₂.d :=
      b.2.2.2 ≫ pullback.snd (f₁ b.1 ≫ a₂) (Sigma.ι _ t₂)
    have hf₁_a₁ :
        f₁ b.1 ≫ a₁ =
          b.1.2.2 ≫ pullback.snd a₁ (Sigma.ι (fun t : RelIndex F.obj ↦ ι.obj t.d) b.1.1) ≫
            Sigma.ι (fun t : RelIndex F.obj ↦ ι.obj t.d) b.1.1 := by
      dsimp only [f₁]
      rw [assoc, pullback.condition]
    have hw₁ : gstep b ≫ a₁ = w₁ ≫ Sigma.ι (fun t : RelIndex F.obj ↦ ι.obj t.d) t₁ := by
      dsimp only [gstep, w₁, t₁, t₂]
      exact comp_assoc_pullback_left _ _ _ _ _ _ _ hf₁_a₁
    have hw₂ : gstep b ≫ a₂ = w₂ ≫ Sigma.ι (fun t : RelIndex F.obj ↦ ι.obj t.d) t₂ := by
      dsimp only [gstep, w₂, t₂]
      exact comp_assoc_pullback_right _ _ _ _ _ _ pullback.condition
    let h₁ : W b ⟶ t₁.d := ι.preimage w₁
    let h₂ : W b ⟶ t₂.d := ι.preimage w₂
    have hh₁ : ι.map h₁ = w₁ := ι.map_preimage w₁
    have hh₂ : ι.map h₂ = w₂ := ι.map_preimage w₂
    have ha₁' : gstep b ≫ a₁ ≫ e = u b ≫ pullback.fst r₁ r₀ := by
      dsimp only [u]; rw [ha₁]; simp only [assoc]
    have ha₂' : gstep b ≫ a₂ ≫ e = u b ≫ pullback.snd r₁ r₀ := by
      dsimp only [u]; rw [ha₂]; simp only [assoc]
    have hu1_eq : u b ≫ pullback.fst r₁ r₀ ≫ r₀ =
        ι.map (h₁ ≫ t₁.α₁) ≫ Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₁.c₁, t₁.x₁⟩ := by
      rw [← assoc (u b), ← ha₁', assoc (gstep b), assoc a₁, her₀,
        ← assoc (gstep b) a₁, hw₁, assoc]
      dsimp only [relLeft]
      rw [Sigma.ι_comp_desc, ← hh₁, ι.map_comp, assoc]
    have hu2_eq : u b ≫ pullback.snd r₁ r₀ ≫ r₁ =
        ι.map (h₂ ≫ t₂.α₂) ≫ Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₂.c₂, t₂.x₂⟩ := by
      rw [← assoc (u b), ← ha₂', assoc (gstep b), assoc a₂, her₁,
        ← assoc (gstep b) a₂, hw₂, assoc]
      dsimp only [relRight]
      rw [Sigma.ι_comp_desc, ← hh₂, ι.map_comp, assoc]
    have hmid :
        ι.map (h₁ ≫ t₁.α₂) ≫ Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₁.c₂, t₁.x₂⟩ =
          ι.map (h₂ ≫ t₂.α₁) ≫ Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₂.c₁, t₂.x₁⟩ := by
      have hrel₁ : u b ≫ pullback.fst r₁ r₀ ≫ r₁ = gstep b ≫ a₁ ≫ relRight G F := by
        rw [← assoc (u b), ← ha₁', assoc (gstep b), assoc a₁, her₁]
      have hrel₂ : u b ≫ pullback.snd r₁ r₀ ≫ r₀ = gstep b ≫ a₂ ≫ relLeft G F := by
        rw [← assoc (u b), ← ha₂', assoc (gstep b), assoc a₂, her₀]
      have hcond : u b ≫ pullback.fst r₁ r₀ ≫ r₁ = u b ≫ pullback.snd r₁ r₀ ≫ r₀ := by
        rw [pullback.condition]
      rw [hrel₁, ← assoc (gstep b) a₁, hw₁, assoc] at hcond
      dsimp only [relRight] at hcond
      rw [Sigma.ι_comp_desc, ← hh₁] at hcond
      rw [hrel₂, ← assoc (gstep b) a₂, hw₂, assoc] at hcond
      dsimp only [relLeft] at hcond
      rw [Sigma.ι_comp_desc, ← hh₂] at hcond
      change ι.map h₁ ≫ ι.map t₁.α₂ ≫ Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₁.c₂, t₁.x₂⟩ =
          ι.map h₂ ≫ ι.map t₂.α₁ ≫ Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₂.c₁, t₂.x₁⟩ at hcond
      rw [← assoc (ι.map h₁), ← assoc (ι.map h₂), ← ι.map_comp, ← ι.map_comp] at hcond
      exact hcond
    by_cases hpair : (⟨t₁.c₂, t₁.x₂⟩ : I₀) = ⟨t₂.c₁, t₂.x₁⟩
    · obtain ⟨hc, hheq⟩ := Sigma.ext_iff.mp hpair
      have hcongr : Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₂.c₁, t₂.x₁⟩ =
          eqToHom (congrArg (fun p : I₀ ↦ ι.obj p.1) hpair.symm) ≫
            Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₁.c₂, t₁.x₂⟩ := by
        have hgen : ∀ {p₁ p₂ : I₀} (hp : p₁ = p₂),
            Sigma.ι (fun q : I₀ ↦ ι.obj q.1) p₂ =
              eqToHom (congrArg (fun p : I₀ ↦ ι.obj p.1) hp.symm) ≫
                Sigma.ι (fun q : I₀ ↦ ι.obj q.1) p₁ := by
          rintro p₁ _ rfl; simp
        exact hgen hpair
      have heq_f : ι.map (h₁ ≫ t₁.α₂) ≫ Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₁.c₂, t₁.x₂⟩ =
          (ι.map (h₂ ≫ t₂.α₁) ≫ eqToHom (congrArg (fun p : I₀ ↦ ι.obj p.1) hpair.symm)) ≫
            Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₁.c₂, t₁.x₂⟩ := by
        rw [hmid, hcongr, ← assoc]
      have : Mono (Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₁.c₂, t₁.x₂⟩) :=
        (hG.coproductsDisjoint I₀).coproductDisjoint _ |>.mono_inj (colimit.isColimit _) _
      have hm₁ : ι.map (h₁ ≫ t₁.α₂) =
          ι.map (h₂ ≫ t₂.α₁) ≫ eqToHom (congrArg (fun p : I₀ ↦ ι.obj p.1) hpair.symm) :=
        (cancel_mono _).mp heq_f
      have h_eqToHom : ι.map (eqToHom hc.symm : t₂.c₁ ⟶ t₁.c₂) =
          eqToHom (congrArg (fun p : I₀ ↦ ι.obj p.1) hpair.symm) := by
        have hgen : ∀ {c₁ c₂ : 𝒞} (hc' : c₂ = c₁) (he : ι.obj c₂ = ι.obj c₁),
            ι.map (eqToHom hc') = eqToHom he := by
          rintro c₁ _ rfl _; simp
        exact hgen hc.symm _
      have h_comp : h₁ ≫ t₁.α₂ = h₂ ≫ t₂.α₁ ≫ eqToHom hc.symm := by
        apply ι.map_injective
        rw [ι.map_comp h₂ (t₂.α₁ ≫ eqToHom hc.symm), ι.map_comp t₂.α₁ (eqToHom hc.symm),
          h_eqToHom, ← assoc (ι.map h₂), ← ι.map_comp h₂ t₂.α₁]
        exact hm₁
      have hx_eq : F.obj.map (h₁ ≫ t₁.α₁).op t₁.x₁ = F.obj.map (h₂ ≫ t₂.α₂).op t₂.x₂ := by
        have e₁' : F.obj.map (h₁ ≫ t₁.α₁).op t₁.x₁ =
            F.obj.map h₁.op (F.obj.map t₁.α₁.op t₁.x₁) := by simp
        have e₂' : F.obj.map (h₂ ≫ t₂.α₂).op t₂.x₂ =
            F.obj.map h₂.op (F.obj.map t₂.α₂.op t₂.x₂) := by simp
        have hcomp_op : F.obj.map (h₂ ≫ t₂.α₁ ≫ eqToHom hc.symm).op t₁.x₂ =
            F.obj.map h₂.op
              (F.obj.map t₂.α₁.op
                (F.obj.map (eqToHom hc.symm : t₂.c₁ ⟶ t₁.c₂).op t₁.x₂)) := by
          simp
        rw [e₁', t₁.eq]
        have heq1 : F.obj.map h₁.op (F.obj.map t₁.α₂.op t₁.x₂) =
            F.obj.map (h₁ ≫ t₁.α₂).op t₁.x₂ := by simp
        rw [heq1, h_comp, hcomp_op]
        have hfx : F.obj.map (eqToHom hc.symm : t₂.c₁ ⟶ t₁.c₂).op t₁.x₂ = t₂.x₁ := by
          have hgen : ∀ {c₁ c₂ : 𝒞} (x₁ : F.obj.obj (op c₁)) (x₂ : F.obj.obj (op c₂))
              (hc' : c₁ = c₂), HEq x₁ x₂ →
              F.obj.map (eqToHom hc'.symm : c₂ ⟶ c₁).op x₁ = x₂ := by
            rintro c₁ _ x₁ _ rfl rfl; simp
          exact hgen t₁.x₂ t₂.x₁ hc hheq
        rw [hfx, t₂.eq, ← e₂']
      let t₃ : RelIndex F.obj :=
        ⟨W b, t₁.c₁, t₂.c₂, h₁ ≫ t₁.α₁, h₂ ≫ t₂.α₂, t₁.x₁, t₂.x₂, hx_eq⟩
      refine ⟨Sigma.ι (fun t : RelIndex F.obj ↦ ι.obj t.d) t₃ ≫ e, ?_, ?_⟩
      · rw [assoc, her₀]
        dsimp only [relLeft]
        rw [Sigma.ι_comp_desc, hu1_eq]
      · rw [assoc, her₁]
        dsimp only [relRight]
        rw [Sigma.ι_comp_desc, hu2_eq]
    · have := (hG.coproductsDisjoint I₀).coproductDisjoint (fun q : I₀ ↦ ι.obj q.1)
      let Pdisj := pullback (Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₁.c₂, t₁.x₂⟩)
        (Sigma.ι (fun q : I₀ ↦ ι.obj q.1) ⟨t₂.c₁, t₂.x₁⟩)
      have hdisj : IsInitial Pdisj := Limits.IsInitial.ofCoproductDisjoint hpair
      have hz_init : IsInitial (ι.obj (W b)) :=
        isInitial_of_hom_isInitial hG.hasUniversalCoproducts hdisj (pullback.lift _ _ hmid)
      exact ⟨hz_init.to RelObj, hz_init.hom_ext _ _, hz_init.hom_ext _ _⟩
  choose v hv₁ hv₂ using hv
  exact ⟨β, W, u, v, hepi_u, fun b ↦ ⟨hv₁ b, hv₂ b⟩⟩

private lemma essSurj_isEquivalenceRelation {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    [HasCoproducts.{v} ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    (F : Sheaf (epimorphicTopology hG G hsep) (Type v))
    {RelObj : ℰ}
    (e : (∐ fun t : RelIndex F.obj ↦ (inducedFunctor G).obj t.d) ⟶ RelObj)
    [Epi e]
    (m : RelObj ⟶
      (∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
        (inducedFunctor G).obj p.1) ⨯
      (∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
        (inducedFunctor G).obj p.1))
    [Mono m]
    (hfac : e ≫ m = prod.lift (relLeft G F) (relRight G F))
    (r₀ r₁ : RelObj ⟶
      ∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
        (inducedFunctor G).obj p.1)
    (hr₀ : r₀ = m ≫ prod.fst) (hr₁ : r₁ = m ≫ prod.snd)
    (her₀ : e ≫ r₀ = relLeft G F) (her₁ : e ≫ r₁ = relRight G F) :
    IsEquivalenceRelation r₀ r₁ := by
  let := hG.isRegularEpiCategory
  let : Regular ℰ := hG.regular
  let ι := inducedFunctor G
  let 𝒞 := InducedCategory ℰ G
  let I₀ : Type v := Σ c : 𝒞, F.obj.obj (op c)
  let B : ℰ := ∐ fun p : I₀ ↦ ι.obj p.1
  let A : ℰ := ∐ fun t : RelIndex F.obj ↦ ι.obj t.d
  have instJM : JointlyMono₂ r₀ r₁ := ⟨fun {Z} f g h₁ h₂ ↦ by
    rw [← cancel_mono m]
    exact prod.hom_ext (by simpa [hr₀, assoc] using h₁) (by simpa [hr₁, assoc] using h₂)⟩
  let refl₀ : B ⟶ A := Sigma.desc fun p : I₀ ↦
    Sigma.ι (fun t : RelIndex F.obj ↦ ι.obj t.d) ⟨p.1, p.1, p.1, 𝟙 _, 𝟙 _, p.2, p.2, rfl⟩
  let symm₀ : A ⟶ A := Sigma.desc fun t : RelIndex F.obj ↦
    Sigma.ι (fun t' : RelIndex F.obj ↦ ι.obj t'.d)
      ⟨t.d, t.c₂, t.c₁, t.α₂, t.α₁, t.x₂, t.x₁, t.eq.symm⟩
  have hsymm₀ : symm₀ ≫ prod.lift (relLeft G F) (relRight G F) =
      prod.lift (relLeft G F) (relRight G F) ≫ prod.lift prod.snd prod.fst := by
    apply Sigma.hom_ext; intro t
    apply prod.hom_ext
    · simp only [assoc, prod.lift_fst, prod.lift_snd]
      dsimp only [symm₀, relLeft, relRight]
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    · simp only [assoc, prod.lift_fst, prod.lift_snd]
      dsimp only [symm₀, relLeft, relRight]
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  have hsq_symm : CommSq (symm₀ ≫ e) e m (m ≫ prod.lift prod.snd prod.fst) := ⟨by
    rw [assoc, hfac, ← assoc, hsymm₀, ← hfac, assoc]⟩
  have : StrongEpi e := StrongEpiCategory.strongEpi_of_epi _
  have : HasLiftingProperty e m := StrongEpi.llp m
  let symm : RelObj ⟶ RelObj := hsq_symm.lift
  have hsymm_e : e ≫ symm = symm₀ ≫ e := hsq_symm.fac_left
  obtain ⟨β, W, u, v, hepi_u, hv⟩ := essSurj_relTransCover hG G hsep F e r₀ r₁ her₀ her₁
  let g_tr : pullback r₁ r₀ ⟶ B ⨯ B :=
    prod.lift (pullback.fst r₁ r₀ ≫ r₀) (pullback.snd r₁ r₀ ≫ r₁)
  have hsq : CommSq (Sigma.desc v) (Sigma.desc u) m g_tr := ⟨by
    apply Sigma.hom_ext; intro b
    apply prod.hom_ext
    · dsimp only [g_tr]
      simp only [Sigma.ι_comp_desc_assoc, assoc]
      rw [prod.lift_fst, ← hr₀, (hv b).1]
    · dsimp only [g_tr]
      simp only [Sigma.ι_comp_desc_assoc, assoc]
      rw [prod.lift_snd, ← hr₁, (hv b).2]⟩
  have : StrongEpi (Sigma.desc u) := StrongEpiCategory.strongEpi_of_epi _
  have : HasLiftingProperty (Sigma.desc u) m := StrongEpi.llp m
  let t_tr : pullback r₁ r₀ ⟶ RelObj := hsq.lift
  have ht_tr_r₀ : t_tr ≫ r₀ = pullback.fst r₁ r₀ ≫ r₀ := by
    have h1 : t_tr ≫ m ≫ prod.fst = g_tr ≫ prod.fst := by
      rw [← assoc, hsq.fac_right]
    dsimp only [g_tr] at h1
    rwa [← hr₀, prod.lift_fst] at h1
  have ht_tr_r₁ : t_tr ≫ r₁ = pullback.snd r₁ r₀ ≫ r₁ := by
    have h2 : t_tr ≫ m ≫ prod.snd = g_tr ≫ prod.snd := by
      rw [← assoc, hsq.fac_right]
    dsimp only [g_tr] at h2
    rwa [← hr₁, prod.lift_snd] at h2
  exact ⟨⟨{
    right_cancellation := instJM.right_cancellation
    r := refl₀ ≫ e
    reflexivity₁ := by
      rw [assoc, her₀]; apply Sigma.hom_ext; intro p
      dsimp only [refl₀, relLeft]
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]; simp
    reflexivity₂ := by
      rw [assoc, her₁]; apply Sigma.hom_ext; intro p
      dsimp only [refl₀, relRight]
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]; simp
    s := symm
    symmetry₁ := by
      rw [← cancel_epi e, ← assoc, hsymm_e, assoc, her₀, her₁]
      have h1 := hsymm₀ =≫ prod.fst
      simpa using h1
    symmetry₂ := by
      rw [← cancel_epi e, ← assoc, hsymm_e, assoc, her₁, her₀]
      have h2 := hsymm₀ =≫ prod.snd
      simpa using h2
    c := pullback.cone r₁ r₀
    isLimit := pullback.isLimit r₁ r₀
    t := t_tr
    transitivity₁ := ht_tr_r₀
    transitivity₂ := ht_tr_r₁ }⟩⟩

private lemma essSurj_inj {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    [HasCoproducts.{v} ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    (F : Sheaf (epimorphicTopology hG G hsep) (Type v))
    {RelObj Q : ℰ}
    (e : (∐ fun t : RelIndex F.obj ↦ (inducedFunctor G).obj t.d) ⟶ RelObj)
    [Epi e]
    (r₀ r₁ : RelObj ⟶
      ∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
        (inducedFunctor G).obj p.1)
    (her₀ : e ≫ r₀ = relLeft G F) (her₁ : e ≫ r₁ = relRight G F)
    {q : (∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
      (inducedFunctor G).obj p.1) ⟶ Q}
    {wq : r₀ ≫ q = r₁ ≫ q} (hfork : IsExactFork r₀ r₁ q wq)
    (c : InducedCategory ℰ G) ⦃x y : F.obj.obj (op c)⦄
    (hxy : Sigma.ι (fun p : (Σ c' : InducedCategory ℰ G, F.obj.obj (op c')) ↦
      (inducedFunctor G).obj p.1) ⟨c, x⟩ ≫ q =
      Sigma.ι (fun p : (Σ c' : InducedCategory ℰ G, F.obj.obj (op c')) ↦
        (inducedFunctor G).obj p.1) ⟨c, y⟩ ≫ q) :
    x = y := by
  let ι := inducedFunctor G
  let 𝒞 := InducedCategory ℰ G
  let I₀ : Type v := Σ c : 𝒞, F.obj.obj (op c)
  let ℓ : ι.obj c ⟶ RelObj :=
    hfork.isKernelPair.lift (Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, x⟩)
      (Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, y⟩) hxy
  have hℓ₀ : ℓ ≫ r₀ = Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, x⟩ :=
    hfork.isKernelPair.lift_fst _ _ _
  have hℓ₁ : ℓ ≫ r₁ = Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, y⟩ :=
    hfork.isKernelPair.lift_snd _ _ _
  have huniE : UniversalEffectiveEpi e := hG.universalEffectiveEpi_of_epi e
  have : EffectiveEpi (pullback.snd e ℓ) :=
    PaperLib.CategoryTheory.IsPullback.effectiveEpi_snd (IsPullback.of_hasPullback e ℓ)
  have instEpiPb : Epi (pullback.snd e ℓ) := inferInstance
  let α := Σ (t : RelIndex F.obj) (k : 𝒞),
    (ι.obj k ⟶ pullback (pullback.fst e ℓ) (Sigma.ι _ t))
  let g_arr : ∀ s : α, s.2.1 ⟶ c :=
    fun s ↦ ι.preimage (s.2.2 ≫ pullback.fst _ _ ≫ pullback.snd e ℓ)
  have hepi_g : Epi (Sigma.desc fun s : α ↦ ι.map (g_arr s)) := by
    have heq : Sigma.desc (fun s : α ↦ ι.map (g_arr s)) =
        Sigma.desc (fun s : α ↦ s.2.2 ≫ pullback.fst (pullback.fst e ℓ) (Sigma.ι _ s.1)) ≫
          pullback.snd e ℓ := by
      apply Sigma.hom_ext; intro s; simp [g_arr]
    rw [heq]
    have := epi_sigmaDesc_pullback_cover hG G hsep (pullback.fst e ℓ)
    exact epi_comp _ _
  let S_cov : Sieve c := Sieve.ofArrows (fun s : α ↦ s.2.1) g_arr
  have hS_mem : S_cov ∈ epimorphicTopology hG G hsep c := by
    rw [mem_epimorphicTopology_iff]
    refine ⟨fun {E} u₁ u₂ hu ↦ ?_⟩
    rw [← cancel_epi (Sigma.desc fun s : α ↦ ι.map (g_arr s))]
    apply Sigma.hom_ext; intro s
    have h2 := Sigma.ι (fun p : SieveArrows G S_cov ↦ ι.obj p.1)
      ⟨s.2.1, g_arr s, Sieve.ofArrows_mk _ g_arr s⟩ ≫= hu
    simp only [Sigma.ι_comp_desc_assoc] at h2 ⊢
    exact h2
  refine ((isSheaf_iff_isSheaf_of_type _ _).mp
    F.property S_cov hS_mem).isSeparatedFor.ext fun k g hg ↦ ?_
  obtain ⟨Z, a, _, hb, rfl⟩ := hg
  cases hb with | mk s =>
  suffices hstep : F.obj.map (g_arr s).op x = F.obj.map (g_arr s).op y by
    change (F.obj.map (a ≫ g_arr s).op) x = (F.obj.map (a ≫ g_arr s).op) y
    simpa [op_comp] using congrArg (F.obj.map a.op) hstep
  rcases s with ⟨⟨td, tc₁, tc₂, tα₁, tα₂, tx₁, tx₂, teq⟩, sk, sw⟩
  let t : RelIndex F.obj := ⟨td, tc₁, tc₂, tα₁, tα₂, tx₁, tx₂, teq⟩
  let h_pre : sk ⟶ td := ι.preimage (sw ≫ pullback.snd (pullback.fst e ℓ) (Sigma.ι _ t))
  have hh_eq : ι.map (g_arr ⟨t, sk, sw⟩) ≫ ℓ =
      ι.map h_pre ≫ Sigma.ι (fun r : RelIndex F.obj ↦ ι.obj r.d) t ≫ e := by
    dsimp only [g_arr, h_pre]
    rw [ι.map_preimage, ι.map_preimage, assoc, assoc,
      ← pullback.condition (f := e) (g := ℓ),
      ← assoc (pullback.fst (pullback.fst e ℓ) (Sigma.ι _ t)),
      pullback.condition (f := pullback.fst e ℓ) (g := Sigma.ι _ t)]
    simp only [assoc]; rfl
  have hleft : ι.map (g_arr ⟨t, sk, sw⟩) ≫ Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, x⟩ =
      ι.map (h_pre ≫ tα₁) ≫ Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨tc₁, tx₁⟩ := by
    rw [← hℓ₀, ← assoc, hh_eq, assoc, assoc, her₀]
    dsimp only [relLeft]
    rw [Sigma.ι_comp_desc]
    simp [t, ι, assoc]; rfl
  have hright : ι.map (g_arr ⟨t, sk, sw⟩) ≫ Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, y⟩ =
      ι.map (h_pre ≫ tα₂) ≫ Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨tc₂, tx₂⟩ := by
    rw [← hℓ₁, ← assoc, hh_eq, assoc, assoc, her₁]
    dsimp only [relRight]
    rw [Sigma.ι_comp_desc]
    simp [t, ι, assoc]; rfl
  by_cases h1 : (⟨c, x⟩ : I₀) = ⟨tc₁, tx₁⟩
  · by_cases h2 : (⟨c, y⟩ : I₀) = ⟨tc₂, tx₂⟩
    · cases h1; cases h2
      have : Mono (Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, x⟩) :=
        (hG.coproductsDisjoint I₀).coproductDisjoint _ |>.mono_inj (colimit.isColimit _) _
      have : Mono (Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, y⟩) :=
        (hG.coproductsDisjoint I₀).coproductDisjoint _ |>.mono_inj (colimit.isColimit _) _
      have hg₁ : g_arr ⟨t, sk, sw⟩ = h_pre ≫ tα₁ :=
        ι.map_injective ((cancel_mono _).mp hleft)
      have hg₂ : g_arr ⟨t, sk, sw⟩ = h_pre ≫ tα₂ :=
        ι.map_injective ((cancel_mono _).mp hright)
      have hL : F.obj.map (g_arr ⟨t, sk, sw⟩).op x =
          F.obj.map h_pre.op (F.obj.map tα₁.op x) := by
        rw [hg₁]; simp
      have hR : F.obj.map (g_arr ⟨t, sk, sw⟩).op y =
          F.obj.map h_pre.op (F.obj.map tα₂.op y) := by
        rw [hg₂]; simp
      rw [hL, teq, ← hR]
    · have := (hG.coproductsDisjoint I₀).coproductDisjoint (fun p : I₀ ↦ ι.obj p.1)
      let Pdisj := pullback (Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, y⟩)
        (Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨tc₂, tx₂⟩)
      have hdisj : IsInitial Pdisj := Limits.IsInitial.ofCoproductDisjoint h2
      have hinit := isInitial_of_hom_isInitial hG.hasUniversalCoproducts hdisj
        (pullback.lift (ι.map (g_arr ⟨t, sk, sw⟩)) (ι.map (h_pre ≫ tα₂)) hright)
      exact isSubsingleton_of_isInitial hG G hsep F hinit _ _
  · have := (hG.coproductsDisjoint I₀).coproductDisjoint (fun p : I₀ ↦ ι.obj p.1)
    let Pdisj := pullback (Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, x⟩)
      (Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨tc₁, tx₁⟩)
    have hdisj : IsInitial Pdisj := Limits.IsInitial.ofCoproductDisjoint h1
    have hinit := isInitial_of_hom_isInitial hG.hasUniversalCoproducts hdisj
      (pullback.lift (ι.map (g_arr ⟨t, sk, sw⟩)) (ι.map (h_pre ≫ tα₁)) hleft)
    exact isSubsingleton_of_isInitial hG G hsep F hinit _ _

private lemma ofArrows_mem_exists_factor {𝒞 : Type v} [Category.{v} 𝒞] {β : Type v}
    {W : β → 𝒞} {c : 𝒞} (g : ∀ s : β, W s ⟶ c) {k : 𝒞} {p : k ⟶ c}
    (hp : Sieve.ofArrows W g p) : ∃ s : β, ∃ a : k ⟶ W s, a ≫ g s = p := by
  obtain ⟨Z, a, _, hb, rfl⟩ := hp
  cases hb with | mk s => exact ⟨s, a, rfl⟩

private lemma essSurj_surj {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    [HasCoproducts.{v} ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    (F : Sheaf (epimorphicTopology hG G hsep) (Type v))
    {Q : ℰ}
    (q : (∐ fun p : (Σ c : InducedCategory ℰ G, F.obj.obj (op c)) ↦
      (inducedFunctor G).obj p.1) ⟶ Q)
    [UniversalEffectiveEpi q]
    (hΦ_nat : ∀ {c' c : InducedCategory ℰ G} (f : c' ⟶ c) (x : F.obj.obj (op c)),
      Sigma.ι (fun p : (Σ d : InducedCategory ℰ G, F.obj.obj (op d)) ↦
        (inducedFunctor G).obj p.1) ⟨c', F.obj.map f.op x⟩ ≫ q =
        (inducedFunctor G).map f ≫
          Sigma.ι (fun p : (Σ d : InducedCategory ℰ G, F.obj.obj (op d)) ↦
            (inducedFunctor G).obj p.1) ⟨c, x⟩ ≫ q)
    (hΦ_inj : ∀ (c : InducedCategory ℰ G) ⦃x y : F.obj.obj (op c)⦄,
      Sigma.ι (fun p : (Σ d : InducedCategory ℰ G, F.obj.obj (op d)) ↦
        (inducedFunctor G).obj p.1) ⟨c, x⟩ ≫ q =
        Sigma.ι (fun p : (Σ d : InducedCategory ℰ G, F.obj.obj (op d)) ↦
          (inducedFunctor G).obj p.1) ⟨c, y⟩ ≫ q → x = y)
    (c : InducedCategory ℰ G) (f : (inducedFunctor G).obj c ⟶ Q) :
    ∃ x : F.obj.obj (op c),
      Sigma.ι (fun p : (Σ d : InducedCategory ℰ G, F.obj.obj (op d)) ↦
        (inducedFunctor G).obj p.1) ⟨c, x⟩ ≫ q = f := by
  let ι := inducedFunctor G
  let 𝒞 := InducedCategory ℰ G
  let I₀ : Type v := Σ c : 𝒞, F.obj.obj (op c)
  let pb := pullback q f
  let q' : pb ⟶ ι.obj c := pullback.snd q f
  let f' : pb ⟶ ∐ (fun p : I₀ ↦ ι.obj p.1) := pullback.fst q f
  have : EffectiveEpi q' :=
    PaperLib.CategoryTheory.IsPullback.effectiveEpi_snd (IsPullback.of_hasPullback q f)
  have instEpiQ' : Epi q' := inferInstance
  let β := Σ (p : I₀) (k : 𝒞), (ι.obj k ⟶ pullback f' (Sigma.ι (fun q : I₀ ↦ ι.obj q.1) p))
  let g_arr : ∀ s : β, s.2.1 ⟶ c := fun s ↦ ι.preimage (s.2.2 ≫ pullback.fst _ _ ≫ q')
  let h_arr : ∀ s : β, s.2.1 ⟶ s.1.1 := fun s ↦ ι.preimage (s.2.2 ≫ pullback.snd _ _)
  have hepi_g : Epi (Sigma.desc fun s : β ↦ ι.map (g_arr s)) := by
    have heq : Sigma.desc (fun s : β ↦ ι.map (g_arr s)) =
        Sigma.desc (fun s : β ↦ s.2.2 ≫ pullback.fst f' (Sigma.ι _ s.1)) ≫ q' := by
      apply Sigma.hom_ext; intro s; simp [g_arr]
    rw [heq]
    have := epi_sigmaDesc_pullback_cover hG G hsep f'
    exact epi_comp _ _
  let S_cov : Sieve c := Sieve.ofArrows (fun s : β ↦ s.2.1) g_arr
  have hS_mem : S_cov ∈ epimorphicTopology hG G hsep c := by
    rw [mem_epimorphicTopology_iff]
    refine ⟨fun {E} u₁ u₂ hu ↦ ?_⟩
    rw [← cancel_epi (Sigma.desc fun s : β ↦ ι.map (g_arr s))]
    apply Sigma.hom_ext; intro s
    have h2 := Sigma.ι (fun p : SieveArrows G S_cov ↦ ι.obj p.1)
      ⟨s.2.1, g_arr s, Sieve.ofArrows_mk _ g_arr s⟩ ≫= hu
    simp only [Sigma.ι_comp_desc_assoc] at h2 ⊢
    exact h2
  have hfac_arr : ∀ s : β,
      Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨s.2.1, F.obj.map (h_arr s).op s.1.2⟩ ≫ q =
        ι.map (g_arr s) ≫ f := fun s ↦ by
    rw [hΦ_nat (h_arr s) s.1.2]
    dsimp only [h_arr, g_arr, q']
    rw [ι.map_preimage, ι.map_preimage, assoc, assoc, assoc (pullback.fst f' (Sigma.ι _ s.1)),
      ← pullback.condition (f := q) (g := f), ← assoc (pullback.fst f' (Sigma.ι _ s.1)),
      pullback.condition (f := f') (g := Sigma.ι _ s.1), assoc]
  let fam : Presieve.FamilyOfElements F.obj S_cov.arrows := fun {k} p hp ↦
    let s := Classical.choose (ofArrows_mem_exists_factor g_arr hp)
    let a := Classical.choose (Classical.choose_spec (ofArrows_mem_exists_factor g_arr hp))
    F.obj.map (a ≫ h_arr s).op s.1.2
  have hfam_Φ : ∀ {k : 𝒞} (p : k ⟶ c) (hp : S_cov p),
      Sigma.ι (fun d : I₀ ↦ ι.obj d.1) ⟨k, fam p hp⟩ ≫ q = ι.map p ≫ f := fun {k} p hp ↦ by
    let hex := ofArrows_mem_exists_factor g_arr hp
    let s := Classical.choose hex
    let a := Classical.choose (Classical.choose_spec hex)
    have ha : a ≫ g_arr s = p := Classical.choose_spec (Classical.choose_spec hex)
    have hmap : fam p hp = F.obj.map a.op (F.obj.map (h_arr s).op s.1.2) := by
      change F.obj.map (a ≫ h_arr s).op s.1.2 = _
      simp [op_comp]
    rw [hmap, hΦ_nat a _, hfac_arr s, ← assoc, ← ι.map_comp, ha]
  have hfam_comp : fam.Compatible := fun {Y₁ Y₂ Z} g₁ g₂ f₁ f₂ h₁ h₂ w ↦ by
    apply hΦ_inj Z
    rw [hΦ_nat g₁ (fam f₁ h₁), hΦ_nat g₂ (fam f₂ h₂), hfam_Φ f₁ h₁, hfam_Φ f₂ h₂,
      ← assoc, ← assoc, ← ι.map_comp, ← ι.map_comp, w]
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).mp F.property S_cov hS_mem
  let x : F.obj.obj (op c) := hsh.amalgamate fam hfam_comp
  refine ⟨x, ?_⟩
  rw [← cancel_epi (Sigma.desc fun s : β ↦ ι.map (g_arr s))]
  apply Sigma.hom_ext; intro s
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
  have hglue := hsh.valid_glue hfam_comp (g_arr s) (Sieve.ofArrows_mk _ g_arr s)
  calc ι.map (g_arr s) ≫ Sigma.ι (fun d : I₀ ↦ ι.obj d.1) ⟨c, x⟩ ≫ q
      = Sigma.ι (fun d : I₀ ↦ ι.obj d.1) ⟨s.2.1, F.obj.map (g_arr s).op x⟩ ≫ q :=
          (hΦ_nat (g_arr s) x).symm
    _ = Sigma.ι (fun d : I₀ ↦ ι.obj d.1) ⟨s.2.1, fam (g_arr s) (Sieve.ofArrows_mk _ g_arr s)⟩ ≫ q :=
          by rw [hglue]
    _ = ι.map (g_arr s) ≫ f := hfam_Φ (g_arr s) (Sieve.ofArrows_mk _ g_arr s)

/-- Under Giraud's axioms, the restricted Yoneda functor
`ℰ ⥤ Sheaf (epimorphicTopology hG G hsep) (Type v)` is essentially surjective. -/
theorem essSurj_restrictedYoneda {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G))
    (F : Sheaf (epimorphicTopology hG G hsep) (Type v)) :
    ∃ Q : ℰ, Nonempty ((((inducedFunctor G).sheafPushforwardContinuous (Type v)
      (epimorphicTopology hG G hsep) (Sheaf.canonicalTopology ℰ)).obj
        ((Sheaf.canonicalTopology ℰ).yoneda.obj Q)) ≅ F) := by
  let := hG.hasCoproducts
  let := hG.hasUniversalCoproducts
  let := hG.isRegularEpiCategory
  let : Regular ℰ := hG.regular
  let J := epimorphicTopology hG G hsep
  let ι := inducedFunctor G
  let 𝒞 := InducedCategory ℰ G
  let I₀ : Type v := Σ c : 𝒞, F.obj.obj (op c)
  let B : ℰ := ∐ fun p : I₀ ↦ ι.obj p.1
  let A : ℰ := ∐ fun t : RelIndex F.obj ↦ ι.obj t.d
  let φ : A ⟶ B ⨯ B := prod.lift (relLeft G F) (relRight G F)
  let fact := Regular.strongEpiMonoFactorisation φ
  let RelObj : ℰ := fact.I
  let e : A ⟶ RelObj := fact.e
  let m : RelObj ⟶ B ⨯ B := fact.m
  have instEpiE : Epi e := inferInstance
  have instMonoM : Mono m := fact.m_mono
  have hfac : e ≫ m = φ := fact.fac
  let r₀ : RelObj ⟶ B := m ≫ prod.fst
  let r₁ : RelObj ⟶ B := m ≫ prod.snd
  have her₀ : e ≫ r₀ = relLeft G F := by rw [← assoc, hfac, prod.lift_fst]
  have her₁ : e ≫ r₁ = relRight G F := by rw [← assoc, hfac, prod.lift_snd]
  have heqv : IsEquivalenceRelation r₀ r₁ :=
    essSurj_isEquivalenceRelation hG G hsep F e m hfac r₀ r₁ rfl rfl her₀ her₁
  obtain ⟨Q, q, wq, hfork⟩ := hG.allEquivalenceRelationsEffective r₀ r₁ heqv
  have instEpiQ : Epi q :=
    have : IsRegularEpi q := ⟨⟨Cofork.IsColimit.regularEpi hfork.isCoequalizer.some⟩⟩
    inferInstance
  have huniQ : UniversalEffectiveEpi q := hG.universalEffectiveEpi_of_epi q
  let Φ (c : 𝒞) (x : F.obj.obj (op c)) : ι.obj c ⟶ Q :=
    Sigma.ι (fun p : I₀ ↦ ι.obj p.1) ⟨c, x⟩ ≫ q
  have hΦ_nat : ∀ {c' c : 𝒞} (f : c' ⟶ c) (x : F.obj.obj (op c)),
      Φ c' (F.obj.map f.op x) = ι.map f ≫ Φ c x := fun {c' c} f x ↦ by
    let t : RelIndex F.obj := ⟨c', c', c, 𝟙 c', f, F.obj.map f.op x, x, by simp⟩
    have ht := Sigma.ι (fun s : RelIndex F.obj ↦ ι.obj s.d) t ≫= (e ≫= wq)
    rw [← assoc e r₀ q, ← assoc e r₁ q, her₀, her₁] at ht
    dsimp only [relLeft, relRight] at ht
    simp only [assoc, Sigma.ι_comp_desc_assoc] at ht
    change (inducedFunctor G).map t.α₁ ≫
        Sigma.ι (fun p : I₀ ↦ (inducedFunctor G).obj p.1) ⟨t.c₁, t.x₁⟩ ≫ q =
      (inducedFunctor G).map t.α₂ ≫
        Sigma.ι (fun p : I₀ ↦ (inducedFunctor G).obj p.1) ⟨t.c₂, t.x₂⟩ ≫ q at ht
    dsimp only [t] at ht
    rw [Functor.map_id, id_comp] at ht
    exact ht
  have hΦ_inj : ∀ (c : 𝒞) ⦃x y : F.obj.obj (op c)⦄, Φ c x = Φ c y → x = y :=
    fun c x y hxy ↦ essSurj_inj hG G hsep F e r₀ r₁ her₀ her₁ hfork c hxy
  have hΦ_surj : ∀ (c : 𝒞) (f : ι.obj c ⟶ Q), ∃ x : F.obj.obj (op c), Φ c x = f :=
    fun c f ↦ essSurj_surj hG G hsep F q hΦ_nat hΦ_inj c f
  let φEquiv (c : 𝒞) : F.obj.obj (op c) ≃ (ι.obj c ⟶ Q) :=
    Equiv.ofBijective (Φ c) ⟨fun _ _ h ↦ hΦ_inj c h, hΦ_surj c⟩
  have hφ_inv : ∀ (c : 𝒞) (y : ι.obj c ⟶ Q), Φ c ((φEquiv c).symm y) = y :=
    fun c y ↦ (φEquiv c).apply_symm_apply y
  let e_comp : ∀ c : 𝒞ᵒᵖ,
      ((((ι.sheafPushforwardContinuous (Type v) J (Sheaf.canonicalTopology ℰ)).obj
        ((Sheaf.canonicalTopology ℰ).yoneda.obj Q)).obj.obj c) ≅ F.obj.obj c) :=
    fun ⟨c⟩ ↦ (φEquiv c).symm.toIso
  let e_pre : ((ι.sheafPushforwardContinuous (Type v) J (Sheaf.canonicalTopology ℰ)).obj
      ((Sheaf.canonicalTopology ℰ).yoneda.obj Q)).obj ≅ F.obj :=
    NatIso.ofComponents e_comp fun {c₁ c₂} f ↦ by
      rcases c₁ with ⟨c₁⟩; rcases c₂ with ⟨c₂⟩
      ext (g : ι.obj c₁ ⟶ Q)
      apply (φEquiv c₂).injective
      change Φ c₂ ((φEquiv c₂).symm (ι.map f.unop ≫ g)) =
        Φ c₂ (F.obj.map f ((φEquiv c₁).symm g))
      rw [hφ_inv c₂]
      have hnat := hΦ_nat f.unop ((φEquiv c₁).symm g)
      rw [hφ_inv c₁] at hnat
      exact hnat.symm
  exact ⟨Q, ⟨(fullyFaithfulSheafToPresheaf J (Type v)).preimageIso e_pre⟩⟩

/-- **Restricted Yoneda Equivalence.** If `ℰ` has finite limits and satisfies Giraud's axioms
with `v`-small generating set `G : I → ℰ`, then the restricted Yoneda functor yields an equivalence
`ℰ ≌ Sheaf (epimorphicTopology hG G hsep) (Type v)`. -/
noncomputable def restrictedYonedaEquiv {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]
    (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v} (G : I → ℰ)
    (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G)) :
    ℰ ≌ Sheaf (epimorphicTopology hG G hsep) (Type v) :=
  let J := epimorphicTopology hG G hsep
  let K := Sheaf.canonicalTopology ℰ
  let ι := inducedFunctor G
  have : (ι.sheafPushforwardContinuous (Type v) J K).IsEquivalence :=
    hG.isEquivalence_sheafPushforward_epimorphicTopology G hsep
  let R : ℰ ⥤ Sheaf J (Type v) := K.yoneda ⋙ ι.sheafPushforwardContinuous (Type v) J K
  have : R.Full := Functor.Full.comp _ _
  have : R.Faithful := Functor.Faithful.comp _ _
  have : R.EssSurj := ⟨fun F ↦ essSurj_restrictedYoneda hG G hsep F⟩
  have : R.IsEquivalence := {}
  R.asEquivalence

end GrothendieckTopos

end Sufficiency

section GiraudTheoremAndCanonical

/-- **Giraud's Theorem.** A locally `v`-small category `ℰ` with all finite limits is a
Grothendieck topos (relative to universe `v`) if and only if it satisfies Giraud's axioms
`SatisfiesGiraudAxioms.{v} ℰ`. -/
theorem isGrothendieckTopos_iff_satisfiesGiraudAxioms (ℰ : Type u) [Category.{v} ℰ]
    [HasFiniteLimits ℰ] :
    IsGrothendieckTopos.{v} ℰ ↔ SatisfiesGiraudAxioms.{v} ℰ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, instSmall, J, ⟨e⟩⟩
    exact SatisfiesGiraudAxioms.of_equivalence e.symm (Sheaf.satisfiesGiraudAxioms J)
  · intro hG
    obtain ⟨I, G, hsep⟩ := hG.hasSmallGeneratingSet
    exact ⟨InducedCategory ℰ G, inferInstance,
      GrothendieckTopos.epimorphicTopology hG G hsep,
      ⟨GrothendieckTopos.restrictedYonedaEquiv hG G hsep⟩⟩

namespace SatisfiesGiraudAxioms

variable {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]

/-- **Canonical-Topology Sheaf Equivalence.** Any locally `v`-small category `ℰ` with finite limits
satisfying Giraud's axioms is equivalent to `Sheaf (Sheaf.canonicalTopology ℰ) (Type v)` via the
canonical Yoneda embedding `(Sheaf.canonicalTopology ℰ).yoneda`. -/
noncomputable def canonicalSheafEquiv (hG : SatisfiesGiraudAxioms.{v} ℰ) :
    ℰ ≌ Sheaf (Sheaf.canonicalTopology ℰ) (Type v) :=
  have : (Sheaf.canonicalTopology ℰ).yoneda.EssSurj := ⟨fun F ↦ by
    obtain ⟨I, G, hsep⟩ := hG.hasSmallGeneratingSet
    let J := GrothendieckTopos.epimorphicTopology hG G hsep
    let K := Sheaf.canonicalTopology ℰ
    let P := (inducedFunctor G).sheafPushforwardContinuous (Type v) J K
    have : P.IsEquivalence := hG.isEquivalence_sheafPushforward_epimorphicTopology G hsep
    let R := GrothendieckTopos.restrictedYonedaEquiv hG G hsep
    have : R.functor.EssSurj := R.essSurj_functor
    obtain ⟨Q, ⟨eQ⟩⟩ := Functor.EssSurj.mem_essImage (F := R.functor) (P.obj F)
    exact ⟨Q, ⟨P.preimageIso eQ⟩⟩⟩
  have : (Sheaf.canonicalTopology ℰ).yoneda.IsEquivalence := {}
  (Sheaf.canonicalTopology ℰ).yoneda.asEquivalence

/-- The canonical sheaf equivalence `canonicalSheafEquiv` has functor
`(Sheaf.canonicalTopology ℰ).yoneda`. -/
@[simp]
lemma canonicalSheafEquiv_functor (hG : SatisfiesGiraudAxioms.{v} ℰ) :
    hG.canonicalSheafEquiv.functor = (Sheaf.canonicalTopology ℰ).yoneda := rfl

/-- **Induced Canonical-Topology Subsite Equivalence.** For any `v`-small generating set
`G : I → ℰ`, `ℰ` is equivalent to
`Sheaf ((inducedFunctor G).inducedTopology (Sheaf.canonicalTopology ℰ)) (Type v)`. -/
noncomputable def inducedCanonicalSheafEquiv (hG : SatisfiesGiraudAxioms.{v} ℰ) {I : Type v}
    (G : I → ℰ) (hsep : ObjectProperty.IsSeparating (ObjectProperty.ofObj G)) :
    ℰ ≌ Sheaf ((inducedFunctor G).inducedTopology (Sheaf.canonicalTopology ℰ)) (Type v) :=
  let J := GrothendieckTopos.epimorphicTopology hG G hsep
  let K := Sheaf.canonicalTopology ℰ
  let h : J = (inducedFunctor G).inducedTopology K :=
    hG.epimorphicTopology_eq_inducedTopology G hsep
  let eJ : Sheaf J (Type v) ≌ Sheaf ((inducedFunctor G).inducedTopology K) (Type v) :=
    { functor := { obj F := ⟨F.obj, by rw [← h]; exact F.property⟩, map α := ⟨α.hom⟩ }
      inverse := { obj F := ⟨F.obj, by rw [h]; exact F.property⟩, map α := ⟨α.hom⟩ }
      unitIso := NatIso.ofComponents fun _ ↦ Iso.refl _
      counitIso := NatIso.ofComponents fun _ ↦ Iso.refl _ }
  (GrothendieckTopos.restrictedYonedaEquiv hG G hsep).trans eJ

end SatisfiesGiraudAxioms

end GiraudTheoremAndCanonical

section Witnesses

namespace Types

private noncomputable def equivSheafBot :
    Type v ≌ Sheaf (⊥ : GrothendieckTopology PUnit.{v + 1}) (Type v) where
  functor :=
    { obj X :=
        { obj := (Functor.const (PUnit.{v + 1})ᵒᵖ).obj X
          property := by
            rw [isSheaf_iff_isSheaf_of_type]
            exact Presieve.isSheaf_bot }
      map f := ⟨{ app _ := f }⟩ }
  inverse :=
    { obj F := F.obj.obj (op PUnit.unit)
      map α := α.hom.app (op PUnit.unit) }
  unitIso := NatIso.ofComponents fun _ ↦ Iso.refl _
  counitIso := NatIso.ofComponents fun F ↦
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents (fun ⟨x⟩ ↦ eqToIso (by
        have hx : x = PUnit.unit := Subsingleton.elim _ _
        cases hx; rfl))
        fun {X Y} f ↦ by
          rcases X with ⟨⟨⟩⟩
          rcases Y with ⟨⟨⟩⟩
          have hf : f = 𝟙 _ := Subsingleton.elim _ _
          subst hf
          ext a
          simp)

/-- The category `Type v` is a Grothendieck topos relative to universe `v`. -/
theorem isGrothendieckTopos : IsGrothendieckTopos.{v} (Type v) :=
  ⟨PUnit.{v + 1}, inferInstance, ⊥, ⟨equivSheafBot⟩⟩

/-- The category `Type v` satisfies Giraud's axioms relative to universe `v`. -/
theorem satisfiesGiraudAxioms : SatisfiesGiraudAxioms.{v} (Type v) :=
  (isGrothendieckTopos_iff_satisfiesGiraudAxioms (Type v)).mp isGrothendieckTopos

end Types

/-- The category `ModuleCat.{0} ℤ` of abelian groups does NOT satisfy Giraud's axioms. -/
theorem not_satisfiesGiraudAxioms_moduleCat_int :
    ¬ SatisfiesGiraudAxioms.{0} (ModuleCat.{0} ℤ) :=
  fun h ↦ not_hasUniversalCoproducts_moduleCat_int h.hasUniversalCoproducts

/-- The category `ModuleCat.{0} ℤ` of abelian groups is NOT a Grothendieck topos. -/
theorem not_isGrothendieckTopos_moduleCat_int :
    ¬ IsGrothendieckTopos.{0} (ModuleCat.{0} ℤ) :=
  fun h ↦ not_satisfiesGiraudAxioms_moduleCat_int
    ((isGrothendieckTopos_iff_satisfiesGiraudAxioms (ModuleCat.{0} ℤ)).mp h)

end Witnesses

end CategoryTheory
