module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.CanonicalTopology
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Extensive

import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Sieve Colimits as Coequalizers and Universal Coproduct Bases

This module characterizes colimit sieves (`Sieve.EffectiveEpimorphic`) and their isomorphism
invariance, identifies the diagram colimit of `Sieve.ofArrows A f` (and singleton sieves) with the
coequalizer of pairwise fiber products over coproducts, introduces universal (pullback-stable)
coproducts (`HasUniversalCoproductsOfShape`, `HasUniversalCoproducts`), proves pullback
distributivity over universal coproducts, constructs the universal effective epimorphic coproduct
pretopology generating `Sheaf.canonicalTopology C`, and records positive (`Type u`) and negative
(`ModuleCat ℤ`) witnesses.

## Main declarations

- Colimit sieves & isomorphism invariance: `Sieve.effectiveEpimorphic_iff_isIso_colimitDesc`,
  `Sieve.effectiveEpimorphic_iff_isIso_colimitDesc'`,
  `Sieve.effectiveEpimorphic_pullback_iff_of_isIso`,
  `Sieve.effectiveEpimorphic_iff_forall_pullback_of_isIso`.
- Sieve colimits as coequalizers: `Limits.sievePairLeft`, `Limits.sievePairRight`,
  `Limits.coconeToCofork`, `Limits.coforkToCocone`, `Limits.isColimitEquivCoconeToCofork`,
  `Limits.isColimitEquivCoforkToCocone`, `Limits.isColimitSieveArrowsEquivCofork`,
  `Limits.hasColimit_sieveArrows_iff_hasCoequalizer`, `Limits.sieveArrowsColimitIsoCoequalizer`,
  `Limits.isColimitSieveSingletonEquivCofork`, `Limits.sieveSingletonColimitIsoCoequalizer`.
- Universal coproducts & pullback distributivity: `Limits.HasUniversalCoproductsOfShape`,
  `Limits.HasUniversalCoproducts`,
  `Limits.hasUniversalCoproductsOfShape_iff_forall_isIso_sigmaDesc`,
  `Limits.hasUniversalCoproductsOfShape_of_finitaryPreExtensive`,
  `Limits.isIso_sigmaDesc_pullbackMap`, `Limits.sigmaPullbackIsoPullbackDesc`,
  `Limits.isIso_sigmaDesc_pullbackMap_prod`, `Limits.sigmaPullbackIsoPullbackSigma`.
- Canonical coproduct basis: `Sieve.ofArrows_effectiveEpimorphic_iff_sigmaDesc`,
  `effectiveEpi_sigmaDesc_iff_effectiveEpiFamily`,
  `Sieve.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc`,
  `universalEffectiveEpi_sigmaDesc_iff_universalEffectiveEpiFamily`,
  `Sheaf.ofArrows_mem_canonicalTopology_iff_universalEffectiveEpi_sigmaDesc`,
  `Sheaf.mem_canonicalTopology_iff_exists_ofArrows_sigmaDesc`,
  `Pretopology.universalEffectiveEpiCoproduct`,
  `Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_eq_canonicalTopology`.
- Witnesses: `Types.instHasUniversalCoproductsOfShape`, `Types.instHasUniversalCoproducts`,
  `exists_nontrivial_universalEffectiveEpiCoproduct`,
  `exists_moduleCat_int_pullback_coprod_not_iso`,
  `not_hasUniversalCoproductsOfShape_moduleCat_int_bool`,
  `not_hasUniversalCoproducts_moduleCat_int`, `not_finitaryPreExtensive_moduleCat_int`.
-/

@[expose] public section

universe w' w v u

namespace CategoryTheory

open Category Limits PaperLib.CategoryTheory

section ColimitSieves

variable {C : Type u} [Category.{v} C]

/-- A sieve `S` on `X : C` is effective epimorphic (a colimit sieve) if and only if
`S.arrows.diagram` admits a colimit in `C` and the canonical comparison morphism
`colimit.desc S.arrows.diagram S.arrows.cocone : colimit S.arrows.diagram ⟶ X` is an
isomorphism. -/
theorem Sieve.effectiveEpimorphic_iff_isIso_colimitDesc {X : C} (S : Sieve X) :
    S.EffectiveEpimorphic ↔
      ∃ (_ : HasColimit S.arrows.diagram),
        IsIso (colimit.desc S.arrows.diagram S.arrows.cocone) := by
  refine ⟨fun ⟨hc⟩ ↦ ?_, fun ⟨_, hiso⟩ ↦ ?_⟩
  · have : HasColimit S.arrows.diagram := HasColimit.mk ⟨S.arrows.cocone, hc⟩
    exact ⟨this,
      (IsColimit.nonempty_isColimit_iff_isIso_desc
        (colimit.isColimit S.arrows.diagram)).mp ⟨hc⟩⟩
  · exact (IsColimit.nonempty_isColimit_iff_isIso_desc
      (colimit.isColimit S.arrows.diagram)).mpr hiso

/-- When `colimit S.arrows.diagram` exists, `S.EffectiveEpimorphic` holds if and only if the
canonical comparison `colimit.desc S.arrows.diagram S.arrows.cocone` is an isomorphism. -/
theorem Sieve.effectiveEpimorphic_iff_isIso_colimitDesc' {X : C} (S : Sieve X)
    [HasColimit S.arrows.diagram] :
    S.EffectiveEpimorphic ↔ IsIso (colimit.desc S.arrows.diagram S.arrows.cocone) :=
  IsColimit.nonempty_isColimit_iff_isIso_desc (colimit.isColimit S.arrows.diagram)

private lemma effectiveEpimorphic_pullback_of_isIso {X Y : C} (S : Sieve X) (f : Y ⟶ X) [IsIso f]
    (hS : S.EffectiveEpimorphic) : (S.pullback f).EffectiveEpimorphic := by
  obtain ⟨hc⟩ := hS
  let toS (d : (S.pullback f).arrows.category) : S.arrows.category :=
    ⟨Over.mk (d.obj.hom ≫ f), d.property⟩
  let ofS (d : S.arrows.category) : (S.pullback f).arrows.category :=
    ⟨Over.mk (d.obj.hom ≫ inv f), by
      change S ((d.obj.hom ≫ inv f) ≫ f)
      rw [assoc, IsIso.inv_hom_id, comp_id]
      exact d.property⟩
  let mkCocone (s : Cocone (S.pullback f).arrows.diagram) : Cocone S.arrows.diagram :=
    { pt := s.pt
      ι :=
        { app := fun d ↦ s.ι.app (ofS d)
          naturality := fun {d₁ d₂} u ↦ by
            dsimp
            rw [comp_id]
            let u' : ofS d₁ ⟶ ofS d₂ :=
              ObjectProperty.homMk (Over.homMk u.hom.left (by
                change u.hom.left ≫ (d₂.obj.hom ≫ inv f) = d₁.obj.hom ≫ inv f
                rw [← assoc, Over.w u.hom]))
            exact s.w u' } }
  refine ⟨{
    desc := fun s ↦ f ≫ (hc.desc (mkCocone s) : X ⟶ s.pt)
    fac := fun s d ↦ by
      let descS : X ⟶ s.pt := hc.desc (mkCocone s)
      have hfac : (d.obj.hom ≫ f) ≫ descS = s.ι.app (ofS (toS d)) :=
        hc.fac (mkCocone s) (toS d)
      change d.obj.hom ≫ f ≫ descS = s.ι.app d
      rw [← assoc, hfac]
      let u : ofS (toS d) ⟶ d :=
        ObjectProperty.homMk (Over.homMk (𝟙 d.obj.left) (by
          change 𝟙 d.obj.left ≫ d.obj.hom = (d.obj.hom ≫ f) ≫ inv f
          rw [id_comp, assoc, IsIso.hom_inv_id, comp_id]))
      have hwu : 𝟙 d.obj.left ≫ s.ι.app d = s.ι.app (ofS (toS d)) := s.w u
      rw [id_comp] at hwu
      exact hwu.symm
    uniq := fun s m hm ↦ by
      let descS : X ⟶ s.pt := hc.desc (mkCocone s)
      let m' : Y ⟶ s.pt := m
      change m' = f ≫ descS
      let invF : X ⟶ Y := inv f
      have huniq : invF ≫ m' = descS := by
        refine hc.uniq (mkCocone s) (invF ≫ m') fun d ↦ ?_
        change d.obj.hom ≫ invF ≫ m' = s.ι.app (ofS d)
        rw [← assoc]
        exact hm (ofS d)
      calc
        m' = (f ≫ invF) ≫ m' := by rw [IsIso.hom_inv_id, id_comp]
        _ = f ≫ (invF ≫ m') := assoc _ _ _
        _ = f ≫ descS := by rw [huniq] }⟩

/-- **Isomorphism Invariance of Colimit Sieves.** If `f : Y ⟶ X` is an isomorphism in `C`, then a
sieve `S` on `X` is effective epimorphic if and only if `S.pullback f` is effective epimorphic. -/
theorem Sieve.effectiveEpimorphic_pullback_iff_of_isIso {X Y : C} (S : Sieve X) (f : Y ⟶ X)
    [IsIso f] :
    (S.pullback f).EffectiveEpimorphic ↔ S.EffectiveEpimorphic :=
  ⟨fun h ↦ by
    have h' := effectiveEpimorphic_pullback_of_isIso (S.pullback f) (inv f) h
    rwa [← Sieve.pullback_comp, IsIso.inv_hom_id, Sieve.pullback_id] at h',
   effectiveEpimorphic_pullback_of_isIso S f⟩

/-- A sieve `S` on `X : C` is effective epimorphic if and only if `S.pullback f` is effective
epimorphic for every isomorphism `f : Y ⟶ X`. -/
theorem Sieve.effectiveEpimorphic_iff_forall_pullback_of_isIso {X : C} (S : Sieve X) :
    S.EffectiveEpimorphic ↔
      ∀ ⦃Y : C⦄ (f : Y ⟶ X) [IsIso f], (S.pullback f).EffectiveEpimorphic :=
  ⟨fun hS _ f _ ↦ (Sieve.effectiveEpimorphic_pullback_iff_of_isIso S f).mpr hS,
    fun h ↦ by simpa using h (𝟙 X)⟩

end ColimitSieves

namespace Limits

section SieveCoequalizer

variable {C : Type u} [Category.{v} C]

section FamilyCoequalizer

variable {X : C} {α : Type w} {A : α → C} (f : ∀ i, A i ⟶ X)
  [HasCoproduct A] [∀ p : α × α, HasPullback (f p.1) (f p.2)]
  [HasCoproduct fun (p : α × α) ↦ pullback (f p.1) (f p.2)]

/-- Left parallel morphism `∐ (fun (p : α × α) ↦ pullback (f p.1) (f p.2)) ⟶ ∐ A` induced on
the `(i, j)`-summand by `pullback.fst (f i) (f j) ≫ Sigma.ι A i`. -/
noncomputable def sievePairLeft :
    (∐ fun (p : α × α) ↦ pullback (f p.1) (f p.2)) ⟶ ∐ A :=
  Sigma.desc fun p ↦ pullback.fst (f p.1) (f p.2) ≫ Sigma.ι A p.1

/-- Right parallel morphism `∐ (fun (p : α × α) ↦ pullback (f p.1) (f p.2)) ⟶ ∐ A` induced on
the `(i, j)`-summand by `pullback.snd (f i) (f j) ≫ Sigma.ι A j`. -/
noncomputable def sievePairRight :
    (∐ fun (p : α × α) ↦ pullback (f p.1) (f p.2)) ⟶ ∐ A :=
  Sigma.desc fun p ↦ pullback.snd (f p.1) (f p.2) ≫ Sigma.ι A p.2

/-- Definitional unfolding of `sievePairLeft`. -/
lemma sievePairLeft_def :
    sievePairLeft f = Sigma.desc fun (p : α × α) ↦ pullback.fst (f p.1) (f p.2) ≫ Sigma.ι A p.1 :=
  rfl

/-- Definitional unfolding of `sievePairRight`. -/
lemma sievePairRight_def :
    sievePairRight f = Sigma.desc fun (p : α × α) ↦ pullback.snd (f p.1) (f p.2) ≫ Sigma.ι A p.2 :=
  rfl

/-- Precomposing `sievePairLeft f` with the `(i, j)`-th coproduct inclusion yields
`pullback.fst (f i) (f j) ≫ Sigma.ι A i`. -/
@[reassoc (attr := simp)]
lemma Sigma.ι_sievePairLeft (p : α × α) :
    Sigma.ι (fun (p : α × α) ↦ pullback (f p.1) (f p.2)) p ≫ sievePairLeft f =
      pullback.fst (f p.1) (f p.2) ≫ Sigma.ι A p.1 := by
  simp [sievePairLeft]

/-- Precomposing `sievePairRight f` with the `(i, j)`-th coproduct inclusion yields
`pullback.snd (f i) (f j) ≫ Sigma.ι A j`. -/
@[reassoc (attr := simp)]
lemma Sigma.ι_sievePairRight (p : α × α) :
    Sigma.ι (fun (p : α × α) ↦ pullback (f p.1) (f p.2)) p ≫ sievePairRight f =
      pullback.snd (f p.1) (f p.2) ≫ Sigma.ι A p.2 := by
  simp [sievePairRight]

/-- The coproduct map `Sigma.desc f : ∐ A ⟶ X` coequalizes `sievePairLeft f` and
`sievePairRight f`. -/
@[reassoc]
lemma sievePairLeft_comp_sigmaDesc :
    sievePairLeft f ≫ Sigma.desc f = sievePairRight f ≫ Sigma.desc f := by
  ext p
  simp [pullback.condition]

omit [HasCoproduct A] [HasCoproduct fun (p : α × α) ↦ pullback (f p.1) (f p.2)] in
private lemma cocone_naturality_pullback
    (c : Cocone (Sieve.ofArrows A f).arrows.diagram) (p : α × α) :
    pullback.fst (f p.1) (f p.2) ≫ c.ι.app ⟨Over.mk (f p.1), Sieve.ofArrows_mk A f p.1⟩ =
      pullback.snd (f p.1) (f p.2) ≫ c.ι.app ⟨Over.mk (f p.2), Sieve.ofArrows_mk A f p.2⟩ := by
  let h : pullback (f p.1) (f p.2) ⟶ X := pullback.fst (f p.1) (f p.2) ≫ f p.1
  have hh : Sieve.ofArrows A f h :=
    Sieve.downward_closed _ (Sieve.ofArrows_mk A f p.1) (pullback.fst (f p.1) (f p.2))
  let d₀ : (Sieve.ofArrows A f).arrows.category := ⟨Over.mk h, hh⟩
  let u₁ : d₀ ⟶ ⟨Over.mk (f p.1), Sieve.ofArrows_mk A f p.1⟩ :=
    ObjectProperty.homMk (Over.homMk (pullback.fst (f p.1) (f p.2)) rfl)
  let u₂ : d₀ ⟶ ⟨Over.mk (f p.2), Sieve.ofArrows_mk A f p.2⟩ :=
    ObjectProperty.homMk (Over.homMk (pullback.snd (f p.1) (f p.2)) pullback.condition.symm)
  calc
    pullback.fst (f p.1) (f p.2) ≫ c.ι.app ⟨Over.mk (f p.1), Sieve.ofArrows_mk A f p.1⟩ =
        c.ι.app d₀ := c.w u₁
    _ = pullback.snd (f p.1) (f p.2) ≫ c.ι.app ⟨Over.mk (f p.2), Sieve.ofArrows_mk A f p.2⟩ :=
        (c.w u₂).symm

/-- Given a cocone `c` on `(Sieve.ofArrows A f).arrows.diagram`, construct the corresponding
cofork on `(sievePairLeft f, sievePairRight f)` with vertex `c.pt`. -/
noncomputable def coconeToCofork (c : Cocone (Sieve.ofArrows A f).arrows.diagram) :
    Cofork (sievePairLeft f) (sievePairRight f) :=
  Cofork.ofπ (Sigma.desc (f := A) fun i ↦ c.ι.app ⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩) <|
    by ext p; simp [cocone_naturality_pullback]

/-- The vertex of `coconeToCofork f c` is `c.pt`. -/
@[simp]
lemma coconeToCofork_pt (c : Cocone (Sieve.ofArrows A f).arrows.diagram) :
    (coconeToCofork f c).pt = c.pt := rfl

/-- The structural morphism of `coconeToCofork f c` evaluates on summand `i` to
`c.ι.app ⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩`. -/
@[simp]
lemma coconeToCofork_π (c : Cocone (Sieve.ofArrows A f).arrows.diagram) :
    (coconeToCofork f c).π =
      Sigma.desc (f := A) fun i ↦ c.ι.app ⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩ := rfl

private lemma cofork_factor_eq (k : Cofork (sievePairLeft f) (sievePairRight f))
    {Z : C} {i₁ i₂ : α} (g₁ : Z ⟶ A i₁) (g₂ : Z ⟶ A i₂) (h : g₁ ≫ f i₁ = g₂ ≫ f i₂) :
    g₁ ≫ Sigma.ι A i₁ ≫ k.π = g₂ ≫ Sigma.ι A i₂ ≫ k.π := by
  have : HasPullback (f i₁) (f i₂) := inferInstanceAs (HasPullback (f (i₁, i₂).1) (f (i₁, i₂).2))
  let l : Z ⟶ pullback (f i₁) (f i₂) := pullback.lift g₁ g₂ h
  have hcond := congrArg
    (fun m ↦ l ≫ Sigma.ι (fun (p : α × α) ↦ pullback (f p.1) (f p.2)) (i₁, i₂) ≫ m) k.condition
  simpa [l] using hcond

/-- Given a cofork `k` on `(sievePairLeft f, sievePairRight f)`, construct the corresponding cocone
on `(Sieve.ofArrows A f).arrows.diagram` with vertex `k.pt`. -/
noncomputable def coforkToCocone (k : Cofork (sievePairLeft f) (sievePairRight f)) :
    Cocone (Sieve.ofArrows A f).arrows.diagram where
  pt := k.pt
  ι :=
    { app := fun d ↦ Sieve.ofArrows.h d.property ≫ Sigma.ι A (Sieve.ofArrows.i d.property) ≫ k.π
      naturality := fun _ _ u ↦ by
        dsimp
        rw [comp_id, ← assoc]
        exact cofork_factor_eq f k _ _ (by
          rw [assoc, Sieve.ofArrows.fac, Over.w u.hom, Sieve.ofArrows.fac]) }

/-- The vertex of `coforkToCocone f k` is `k.pt`. -/
@[simp]
lemma coforkToCocone_pt (k : Cofork (sievePairLeft f) (sievePairRight f)) :
    (coforkToCocone f k).pt = k.pt := rfl

/-- Any factorization `g ≫ f i = d.obj.hom` computes the `d`-leg of `coforkToCocone f k` as
`g ≫ Sigma.ι A i ≫ k.π`. -/
lemma coforkToCocone_ι_app_eq (k : Cofork (sievePairLeft f) (sievePairRight f))
    (d : (Sieve.ofArrows A f).arrows.category) {i : α} (g : d.obj.left ⟶ A i)
    (hg : g ≫ f i = d.obj.hom) :
    (coforkToCocone f k).ι.app d = g ≫ Sigma.ι A i ≫ k.π :=
  cofork_factor_eq f k _ _ (by rw [Sieve.ofArrows.fac, hg])

/-- On a generating arrow `f i`, the leg of `coforkToCocone f k` equals `Sigma.ι A i ≫ k.π`. -/
@[simp]
lemma coforkToCocone_ι_app_ofArrows (k : Cofork (sievePairLeft f) (sievePairRight f)) (i : α) :
    (coforkToCocone f k).ι.app ⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩ =
      Sigma.ι A i ≫ k.π := by
  simpa using coforkToCocone_ι_app_eq f k ⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩
    (𝟙 (A i)) (id_comp (f i))

/-- A cocone `c` over `(Sieve.ofArrows A f).arrows.diagram` is a colimit cocone if and only if
the corresponding cofork `coconeToCofork f c` is a colimit cofork. -/
noncomputable def isColimitEquivCoconeToCofork
    (c : Cocone (Sieve.ofArrows A f).arrows.diagram) :
    IsColimit c ≃ IsColimit (coconeToCofork f c) := by
  let genObj (i : α) : (Sieve.ofArrows A f).arrows.category :=
    ⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩
  have hleg : ∀ (s : Cocone (Sieve.ofArrows A f).arrows.diagram)
      (d : (Sieve.ofArrows A f).arrows.category),
      s.ι.app d = Sieve.ofArrows.h d.property ≫ s.ι.app (genObj (Sieve.ofArrows.i d.property)) :=
    fun s d ↦ by
      let u : d ⟶ genObj (Sieve.ofArrows.i d.property) :=
        ObjectProperty.homMk (Over.homMk
          (Sieve.ofArrows.h d.property) (Sieve.ofArrows.fac d.property))
      exact (s.w u).symm.trans (by simp [u, genObj])
  refine equivOfSubsingletonOfSubsingleton (fun hc ↦ ?_) (fun hk ↦ ?_)
  · refine Cofork.IsColimit.mk _ (fun k ↦ hc.desc (coforkToCocone f k)) (fun k ↦ ?_)
      (fun k m hm ↦ ?_)
    · apply Sigma.hom_ext; intro i
      let descK : c.pt ⟶ k.pt := hc.desc (coforkToCocone f k)
      change Sigma.ι A i ≫ (Sigma.desc (f := A) fun j ↦ c.ι.app (genObj j)) ≫ descK =
        Sigma.ι A i ≫ k.π
      rw [Sigma.ι_comp_desc_assoc]
      exact (hc.fac (coforkToCocone f k) (genObj i)).trans (coforkToCocone_ι_app_ofArrows f k i)
    · let m' : c.pt ⟶ k.pt := m
      refine hc.uniq (coforkToCocone f k) m' fun d ↦ ?_
      change c.ι.app d ≫ m' = (coforkToCocone f k).ι.app d
      rw [hleg c d, assoc]
      have hi : c.ι.app (genObj (Sieve.ofArrows.i d.property)) ≫ m' =
          Sigma.ι A (Sieve.ofArrows.i d.property) ≫ k.π := by
        have hm' : Sigma.ι A (Sieve.ofArrows.i d.property) ≫
            (Sigma.desc (f := A) fun j ↦ c.ι.app (genObj j)) ≫ m' =
            Sigma.ι A (Sieve.ofArrows.i d.property) ≫ k.π :=
          Sigma.ι A (Sieve.ofArrows.i d.property) ≫= hm
        rwa [Sigma.ι_comp_desc_assoc] at hm'
      rw [hi]
      exact (coforkToCocone_ι_app_eq f k d (Sieve.ofArrows.h d.property)
        (Sieve.ofArrows.fac d.property)).symm
  · refine
      { desc := fun s ↦ hk.desc (coconeToCofork f s)
        fac := fun s d ↦ ?_
        uniq := fun s m hm ↦ ?_ }
    · let descS : c.pt ⟶ s.pt := hk.desc (coconeToCofork f s)
      change c.ι.app d ≫ descS = s.ι.app d
      rw [hleg c d, assoc]
      have hfac : (Sigma.desc (f := A) fun j ↦ c.ι.app (genObj j)) ≫ descS =
          Sigma.desc (f := A) fun j ↦ s.ι.app (genObj j) :=
        hk.fac (coconeToCofork f s) WalkingParallelPair.one
      have hi := Sigma.ι A (Sieve.ofArrows.i d.property) ≫= hfac
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc] at hi
      rw [hi]
      exact (hleg s d).symm
    · let m' : c.pt ⟶ s.pt := m
      let mFork : (coconeToCofork f c).pt ⟶ (coconeToCofork f s).pt := m
      refine hk.uniq (coconeToCofork f s) mFork ?_
      have h1 : (coconeToCofork f c).π ≫ mFork = (coconeToCofork f s).π := by
        apply Sigma.hom_ext; intro i
        change Sigma.ι A i ≫ (Sigma.desc (f := A) fun j ↦ c.ι.app (genObj j)) ≫ m' =
          Sigma.ι A i ≫ Sigma.desc (f := A) fun j ↦ s.ι.app (genObj j)
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]; exact hm (genObj i)
      rintro (_ | _)
      · change (coconeToCofork f c).ι.app WalkingParallelPair.zero ≫ mFork =
          (coconeToCofork f s).ι.app WalkingParallelPair.zero
        rw [Cofork.app_zero_eq_comp_π_left, Cofork.app_zero_eq_comp_π_left, assoc, h1]
      · exact h1

/-- A cofork `k` on `(sievePairLeft f, sievePairRight f)` is a colimit cofork if and only if
the corresponding cocone `coforkToCocone f k` on `(Sieve.ofArrows A f).arrows.diagram` is a
colimit cocone. -/
noncomputable def isColimitEquivCoforkToCocone
    (k : Cofork (sievePairLeft f) (sievePairRight f)) :
    IsColimit k ≃ IsColimit (coforkToCocone f k) := by
  have hk_iso : k ≅ coconeToCofork f (coforkToCocone f k) :=
    Cofork.ext (Iso.refl _) (by
      let g : ∀ i, A i ⟶ k.pt := fun i ↦
        (coforkToCocone f k).ι.app ⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩
      change k.π ≫ 𝟙 k.pt = Sigma.desc g
      rw [comp_id]
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc]
      exact (coforkToCocone_ι_app_ofArrows f k i).symm)
  exact (IsColimit.equivIsoColimit hk_iso).trans
    (isColimitEquivCoconeToCofork f (coforkToCocone f k)).symm

/-- The tautological cocone `(Sieve.ofArrows A f).arrows.cocone` is a colimit cocone if and only
if `Cofork.ofπ (Sigma.desc f) (sievePairLeft_comp_sigmaDesc f)` is a colimit cofork. -/
noncomputable def isColimitSieveArrowsEquivCofork :
    IsColimit (Sieve.ofArrows A f).arrows.cocone ≃
      IsColimit (Cofork.ofπ (Sigma.desc f) (sievePairLeft_comp_sigmaDesc f)) :=
  isColimitEquivCoconeToCofork f (Sieve.ofArrows A f).arrows.cocone

/-- If `(sievePairLeft f, sievePairRight f)` admits a coequalizer in `C`, then
`(Sieve.ofArrows A f).arrows.diagram` admits a colimit in `C` (without smallness assumptions on
`C`). -/
lemma hasColimit_sieveArrows_of_hasCoequalizer
    [HasCoequalizer (sievePairLeft f) (sievePairRight f)] :
    HasColimit (Sieve.ofArrows A f).arrows.diagram :=
  HasColimit.mk
    { cocone := coforkToCocone f (coequalizer.cofork (sievePairLeft f) (sievePairRight f))
      isColimit := (isColimitEquivCoforkToCocone f _).toFun
        (colimit.isColimit (parallelPair (sievePairLeft f) (sievePairRight f))) }

/-- If `(Sieve.ofArrows A f).arrows.diagram` admits a colimit in `C`, then
`(sievePairLeft f, sievePairRight f)` admits a coequalizer in `C`. -/
lemma hasCoequalizer_of_hasColimit_sieveArrows
    [HasColimit (Sieve.ofArrows A f).arrows.diagram] :
    HasCoequalizer (sievePairLeft f) (sievePairRight f) :=
  HasColimit.mk
    { cocone := coconeToCofork f (colimit.cocone (Sieve.ofArrows A f).arrows.diagram)
      isColimit := (isColimitEquivCoconeToCofork f _).toFun
        (colimit.isColimit (Sieve.ofArrows A f).arrows.diagram) }

/-- `(Sieve.ofArrows A f).arrows.diagram` admits a colimit in `C` if and only if
`(sievePairLeft f, sievePairRight f)` admits a coequalizer in `C`. -/
theorem hasColimit_sieveArrows_iff_hasCoequalizer :
    HasColimit (Sieve.ofArrows A f).arrows.diagram ↔
      HasCoequalizer (sievePairLeft f) (sievePairRight f) :=
  ⟨fun _ ↦ hasCoequalizer_of_hasColimit_sieveArrows f,
    fun _ ↦ hasColimit_sieveArrows_of_hasCoequalizer f⟩

/-- **Sieve Colimit as Coequalizer of Pairwise Pullbacks.** Canonical isomorphism
`colimit (Sieve.ofArrows A f).arrows.diagram ≅ coequalizer (sievePairLeft f) (sievePairRight f)`.
-/
noncomputable def sieveArrowsColimitIsoCoequalizer
    [HasColimit (Sieve.ofArrows A f).arrows.diagram]
    [HasCoequalizer (sievePairLeft f) (sievePairRight f)] :
    colimit (Sieve.ofArrows A f).arrows.diagram ≅
      coequalizer (sievePairLeft f) (sievePairRight f) :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit (Sieve.ofArrows A f).arrows.diagram)
    ((isColimitEquivCoforkToCocone f _).toFun
      (colimit.isColimit (parallelPair (sievePairLeft f) (sievePairRight f))))

/-- Compatibility of `(sieveArrowsColimitIsoCoequalizer f).hom` with the canonical maps to `X`. -/
@[reassoc (attr := simp)]
lemma sieveArrowsColimitIsoCoequalizer_hom_comp_desc
    [HasColimit (Sieve.ofArrows A f).arrows.diagram]
    [HasCoequalizer (sievePairLeft f) (sievePairRight f)] :
    (sieveArrowsColimitIsoCoequalizer f).hom ≫
        coequalizer.desc (Sigma.desc f) (sievePairLeft_comp_sigmaDesc f) =
      colimit.desc (Sieve.ofArrows A f).arrows.diagram (Sieve.ofArrows A f).arrows.cocone := by
  apply colimit.hom_ext
  intro d
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (Sieve.ofArrows A f).arrows.diagram)
    ((isColimitEquivCoforkToCocone f _).toFun
      (colimit.isColimit (parallelPair (sievePairLeft f) (sievePairRight f)))) d
  change colimit.ι (Sieve.ofArrows A f).arrows.diagram d ≫
      (sieveArrowsColimitIsoCoequalizer f).hom =
      (coforkToCocone f (coequalizer.cofork (sievePairLeft f) (sievePairRight f))).ι.app d at hι
  have hrhs : colimit.ι (Sieve.ofArrows A f).arrows.diagram d ≫
      colimit.desc (Sieve.ofArrows A f).arrows.diagram (Sieve.ofArrows A f).arrows.cocone =
      d.obj.hom := colimit.ι_desc (Sieve.ofArrows A f).arrows.cocone d
  have hlhs : colimit.ι (Sieve.ofArrows A f).arrows.diagram d ≫
      (sieveArrowsColimitIsoCoequalizer f).hom ≫
        coequalizer.desc (Sigma.desc f) (sievePairLeft_comp_sigmaDesc f) = d.obj.hom := by
    rw [reassoc_of% hι,
      coforkToCocone_ι_app_eq f _ d (Sieve.ofArrows.h d.property) (Sieve.ofArrows.fac d.property)]
    dsimp
    rw [assoc, assoc, coequalizer.π_desc, Sigma.ι_comp_desc, Sieve.ofArrows.fac]
  exact hlhs.trans hrhs.symm

/-- Compatibility of `(sieveArrowsColimitIsoCoequalizer f).inv` with the canonical maps to `X`. -/
@[reassoc (attr := simp)]
lemma sieveArrowsColimitIsoCoequalizer_inv_comp_desc
    [HasColimit (Sieve.ofArrows A f).arrows.diagram]
    [HasCoequalizer (sievePairLeft f) (sievePairRight f)] :
    (sieveArrowsColimitIsoCoequalizer f).inv ≫
        colimit.desc (Sieve.ofArrows A f).arrows.diagram (Sieve.ofArrows A f).arrows.cocone =
      coequalizer.desc (Sigma.desc f) (sievePairLeft_comp_sigmaDesc f) := by
  have h : (sieveArrowsColimitIsoCoequalizer f).hom ≫
      coequalizer.desc (Sigma.desc f) (sievePairLeft_comp_sigmaDesc f) =
      (colimit.desc (Sieve.ofArrows A f).arrows.diagram (Sieve.ofArrows A f).arrows.cocone :
        colimit (Sieve.ofArrows A f).arrows.diagram ⟶ X) :=
    sieveArrowsColimitIsoCoequalizer_hom_comp_desc f
  exact (Iso.inv_comp_eq _).mpr h.symm

end FamilyCoequalizer

section SingletonCoequalizer

private lemma singleton_factor_eq {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    (k : Cofork (pullback.fst f f) (pullback.snd f f))
    {Z : C} {g₁ g₂ : Z ⟶ Y} (h : g₁ ≫ f = g₂ ≫ f) : g₁ ≫ k.π = g₂ ≫ k.π := by
  have hcond := congrArg (fun m ↦ pullback.lift g₁ g₂ h ≫ m) k.condition
  simpa using hcond

/-- Map a cocone on `(Sieve.generate (Presieve.singleton f)).arrows.diagram` to a cofork on the
kernel pair `(pullback.fst f f, pullback.snd f f)`. -/
noncomputable def singletonCoconeToCofork {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    (c : Cocone (Sieve.generate (Presieve.singleton f)).arrows.diagram) :
    Cofork (pullback.fst f f) (pullback.snd f f) :=
  Cofork.ofπ (c.ι.app ⟨Over.mk f, Sieve.le_generate _ _ _ Presieve.singleton.mk⟩) <| by
    let h : pullback f f ⟶ X := pullback.fst f f ≫ f
    have hh : Sieve.generate (Presieve.singleton f) h :=
      Sieve.downward_closed _ (Sieve.le_generate _ _ _ Presieve.singleton.mk) (pullback.fst f f)
    let d₀ : (Sieve.generate (Presieve.singleton f)).arrows.category := ⟨Over.mk h, hh⟩
    let u₁ : d₀ ⟶ ⟨Over.mk f, Sieve.le_generate _ _ _ Presieve.singleton.mk⟩ :=
      ObjectProperty.homMk (Over.homMk (pullback.fst f f) rfl)
    let u₂ : d₀ ⟶ ⟨Over.mk f, Sieve.le_generate _ _ _ Presieve.singleton.mk⟩ :=
      ObjectProperty.homMk (Over.homMk (pullback.snd f f) pullback.condition.symm)
    exact (c.w u₁).trans (c.w u₂).symm

/-- Every arrow in `Sieve.generate (Presieve.singleton f)` factors through `f`. -/
lemma singletonSieve_exists_factor {X Y : C} (f : Y ⟶ X)
    (d : (Sieve.generate (Presieve.singleton f)).arrows.category) :
    ∃ e : d.obj.left ⟶ Y, e ≫ f = d.obj.hom := by
  obtain ⟨Z, g, h, hh, hfac⟩ := d.property
  cases hh
  exact ⟨g, hfac⟩

/-- Map a cofork on `(pullback.fst f f, pullback.snd f f)` to a cocone on
`(Sieve.generate (Presieve.singleton f)).arrows.diagram`. -/
noncomputable def singletonCoforkToCocone {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    (k : Cofork (pullback.fst f f) (pullback.snd f f)) :
    Cocone (Sieve.generate (Presieve.singleton f)).arrows.diagram where
  pt := k.pt
  ι :=
    { app := fun d ↦ (singletonSieve_exists_factor f d).choose ≫ k.π
      naturality := fun d₁ d₂ u ↦ by
        dsimp
        rw [comp_id, ← assoc]
        exact singleton_factor_eq f k (by
          rw [(singletonSieve_exists_factor f d₁).choose_spec, assoc,
            (singletonSieve_exists_factor f d₂).choose_spec, Over.w u.hom]) }

/-- Any factorization `g ≫ f = d.obj.hom` evaluates the `d`-leg of `singletonCoforkToCocone f k`
as `g ≫ k.π`. -/
lemma singletonCoforkToCocone_ι_app_eq {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    (k : Cofork (pullback.fst f f) (pullback.snd f f))
    (d : (Sieve.generate (Presieve.singleton f)).arrows.category)
    {g : d.obj.left ⟶ Y} (hg : g ≫ f = d.obj.hom) :
    (singletonCoforkToCocone f k).ι.app d = g ≫ k.π :=
  singleton_factor_eq f k ((singletonSieve_exists_factor f d).choose_spec.trans hg.symm)

/-- A cofork `k` on `(pullback.fst f f, pullback.snd f f)` is colimiting if and only if
`singletonCoforkToCocone f k` is colimiting. -/
noncomputable def isColimitEquivSingletonCofork {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    (k : Cofork (pullback.fst f f) (pullback.snd f f)) :
    IsColimit k ≃ IsColimit (singletonCoforkToCocone f k) := by
  let d₀ : (Sieve.generate (Presieve.singleton f)).arrows.category :=
    ⟨Over.mk f, Sieve.le_generate _ _ _ Presieve.singleton.mk⟩
  have hc_leg : ∀ (s : Cocone (Sieve.generate (Presieve.singleton f)).arrows.diagram)
      (d : (Sieve.generate (Presieve.singleton f)).arrows.category)
      {g : d.obj.left ⟶ Y}, g ≫ f = d.obj.hom →
      s.ι.app d = g ≫ (singletonCoconeToCofork f s).π := fun s d g hg ↦ by
    let u : d ⟶ d₀ := ObjectProperty.homMk (Over.homMk g hg)
    exact (s.w u).symm.trans (by simp [u, singletonCoconeToCofork, d₀])
  refine equivOfSubsingletonOfSubsingleton (fun hk ↦ ?_) (fun hc ↦ ?_)
  · refine
      { desc := fun s ↦ hk.desc (singletonCoconeToCofork f s)
        fac := fun s d ↦ ?_
        uniq := fun s m hm ↦ ?_ }
    · let descS : k.pt ⟶ s.pt := hk.desc (singletonCoconeToCofork f s)
      change ((singletonSieve_exists_factor f d).choose ≫ k.π) ≫ descS = s.ι.app d
      have hfac : k.π ≫ descS = (singletonCoconeToCofork f s).π :=
        hk.fac (singletonCoconeToCofork f s) WalkingParallelPair.one
      rw [assoc, hfac]
      exact (hc_leg s d (singletonSieve_exists_factor f d).choose_spec).symm
    · let mFork : k.pt ⟶ (singletonCoconeToCofork f s).pt := m
      refine hk.uniq (singletonCoconeToCofork f s) mFork ?_
      have hm₀ : (singletonCoforkToCocone f k).ι.app d₀ ≫ m = s.ι.app d₀ := hm d₀
      have hfac : k.π ≫ mFork = (singletonCoconeToCofork f s).π := by
        have happ := singletonCoforkToCocone_ι_app_eq f k d₀ (id_comp f)
        have hstep : (𝟙 Y ≫ k.π) ≫ mFork = s.ι.app d₀ := by
          rw [← happ]; exact hm₀
        rwa [id_comp] at hstep
      rintro (_ | _)
      · change k.ι.app WalkingParallelPair.zero ≫ mFork =
          (singletonCoconeToCofork f s).ι.app WalkingParallelPair.zero
        rw [Cofork.app_zero_eq_comp_π_left, Cofork.app_zero_eq_comp_π_left, assoc, hfac]
      · exact hfac
  · refine Cofork.IsColimit.mk _ (fun s ↦ hc.desc (singletonCoforkToCocone f s))
      (fun s ↦ ?_) (fun s m hm ↦ ?_)
    · let descS : k.pt ⟶ s.pt := hc.desc (singletonCoforkToCocone f s)
      have hfac : (singletonCoforkToCocone f k).ι.app d₀ ≫ descS =
          (singletonCoforkToCocone f s).ι.app d₀ :=
        hc.fac (singletonCoforkToCocone f s) d₀
      have hk0 : (singletonCoforkToCocone f k).ι.app d₀ = 𝟙 Y ≫ k.π :=
        singletonCoforkToCocone_ι_app_eq f k d₀ (id_comp f)
      have hs0 : (singletonCoforkToCocone f s).ι.app d₀ = 𝟙 Y ≫ s.π :=
        singletonCoforkToCocone_ι_app_eq f s d₀ (id_comp f)
      have hfac' : (𝟙 Y ≫ k.π) ≫ descS = 𝟙 Y ≫ s.π := by
        rw [← hk0, ← hs0]; exact hfac
      rwa [id_comp, id_comp] at hfac'
    · let m' : k.pt ⟶ s.pt := m
      refine hc.uniq (singletonCoforkToCocone f s) m' fun d ↦ ?_
      change ((singletonSieve_exists_factor f d).choose ≫ k.π) ≫ m' =
        (singletonCoforkToCocone f s).ι.app d
      rw [assoc, hm]
      exact (singletonCoforkToCocone_ι_app_eq f s d
        (singletonSieve_exists_factor f d).choose_spec).symm

/-- For a single morphism `f : Y ⟶ X` admitting a kernel pair, the tautological cocone on
`Sieve.generate (Presieve.singleton f)` is a colimit cocone if and only if
`Cofork.ofπ f pullback.condition` is a colimit cofork. -/
noncomputable def isColimitSieveSingletonEquivCofork {X Y : C} (f : Y ⟶ X) [HasPullback f f] :
    IsColimit (Sieve.generate (Presieve.singleton f)).arrows.cocone ≃
      IsColimit (Cofork.ofπ f pullback.condition) := by
  have hcoc : singletonCoforkToCocone f (Cofork.ofπ f pullback.condition) ≅
      (Sieve.generate (Presieve.singleton f)).arrows.cocone :=
    Cocone.ext (Iso.refl _) fun d ↦ by
      change ((singletonSieve_exists_factor f d).choose ≫ f) ≫ 𝟙 X = d.obj.hom
      rw [comp_id, (singletonSieve_exists_factor f d).choose_spec]
  exact (IsColimit.equivIsoColimit hcoc).symm.trans
    (isColimitEquivSingletonCofork f (Cofork.ofπ f pullback.condition)).symm

/-- If `f : Y ⟶ X` admits a kernel pair and its kernel pair admits a coequalizer, then
`(Sieve.generate (Presieve.singleton f)).arrows.diagram` admits a colimit in `C`. -/
lemma hasColimit_sieveSingleton_of_hasCoequalizer {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    [HasCoequalizer (pullback.fst f f) (pullback.snd f f)] :
    HasColimit (Sieve.generate (Presieve.singleton f)).arrows.diagram :=
  HasColimit.mk
    { cocone := singletonCoforkToCocone f (coequalizer.cofork (pullback.fst f f) (pullback.snd f f))
      isColimit := (isColimitEquivSingletonCofork f _).toFun
        (colimit.isColimit (parallelPair (pullback.fst f f) (pullback.snd f f))) }

/-- **Singleton Sieve Colimit as Kernel-Pair Coequalizer.** For `f : Y ⟶ X` admitting a kernel
pair and its coequalizer, canonical isomorphism
`colimit (Sieve.generate (Presieve.singleton f)).arrows.diagram ≅`
`coequalizer (pullback.fst f f) (pullback.snd f f)`. -/
noncomputable def sieveSingletonColimitIsoCoequalizer {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    [HasColimit (Sieve.generate (Presieve.singleton f)).arrows.diagram]
    [HasCoequalizer (pullback.fst f f) (pullback.snd f f)] :
    colimit (Sieve.generate (Presieve.singleton f)).arrows.diagram ≅
      coequalizer (pullback.fst f f) (pullback.snd f f) :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit (Sieve.generate (Presieve.singleton f)).arrows.diagram)
    ((isColimitEquivSingletonCofork f _).toFun
      (colimit.isColimit (parallelPair (pullback.fst f f) (pullback.snd f f))))

/-- Compatibility of `(sieveSingletonColimitIsoCoequalizer f).hom` with the canonical maps to
`X`. -/
@[reassoc (attr := simp)]
lemma sieveSingletonColimitIsoCoequalizer_hom_comp_desc {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    [HasColimit (Sieve.generate (Presieve.singleton f)).arrows.diagram]
    [HasCoequalizer (pullback.fst f f) (pullback.snd f f)] :
    (sieveSingletonColimitIsoCoequalizer f).hom ≫ coequalizer.desc f pullback.condition =
      colimit.desc (Sieve.generate (Presieve.singleton f)).arrows.diagram
        (Sieve.generate (Presieve.singleton f)).arrows.cocone := by
  apply colimit.hom_ext; intro d
  have hι' : colimit.ι (Sieve.generate (Presieve.singleton f)).arrows.diagram d ≫
      (sieveSingletonColimitIsoCoequalizer f).hom = (singletonSieve_exists_factor f d).choose ≫
        coequalizer.π (pullback.fst f f) (pullback.snd f f) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit (Sieve.generate (Presieve.singleton f)).arrows.diagram)
      ((isColimitEquivSingletonCofork f _).toFun
        (colimit.isColimit (parallelPair (pullback.fst f f) (pullback.snd f f)))) d
  have hrhs : colimit.ι (Sieve.generate (Presieve.singleton f)).arrows.diagram d ≫
      colimit.desc (Sieve.generate (Presieve.singleton f)).arrows.diagram
        (Sieve.generate (Presieve.singleton f)).arrows.cocone = d.obj.hom :=
    colimit.ι_desc (Sieve.generate (Presieve.singleton f)).arrows.cocone d
  have hlhs : colimit.ι (Sieve.generate (Presieve.singleton f)).arrows.diagram d ≫
      (sieveSingletonColimitIsoCoequalizer f).hom ≫ coequalizer.desc f pullback.condition =
      d.obj.hom := by
    rw [reassoc_of% hι', coequalizer.π_desc, (singletonSieve_exists_factor f d).choose_spec]
  exact hlhs.trans hrhs.symm

/-- Compatibility of `(sieveSingletonColimitIsoCoequalizer f).inv` with the canonical maps to
`X`. -/
@[reassoc (attr := simp)]
lemma sieveSingletonColimitIsoCoequalizer_inv_comp_desc {X Y : C} (f : Y ⟶ X) [HasPullback f f]
    [HasColimit (Sieve.generate (Presieve.singleton f)).arrows.diagram]
    [HasCoequalizer (pullback.fst f f) (pullback.snd f f)] :
    (sieveSingletonColimitIsoCoequalizer f).inv ≫
        colimit.desc (Sieve.generate (Presieve.singleton f)).arrows.diagram
          (Sieve.generate (Presieve.singleton f)).arrows.cocone =
      coequalizer.desc f pullback.condition :=
  (Iso.inv_comp_eq _).mpr (sieveSingletonColimitIsoCoequalizer_hom_comp_desc f).symm

end SingletonCoequalizer

end SieveCoequalizer

section UniversalCoproducts

variable {C : Type u} [Category.{v} C]

/-- A category `C` has universal (pullback-stable) coproducts of shape `α` if every colimit
cofan over an `α`-indexed family is a universal colimit. -/
@[pp_with_univ]
class HasUniversalCoproductsOfShape (C : Type u) [Category.{v} C] (α : Type w) : Prop where
  /-- Every colimit cofan over an `α`-indexed family in `C` is universal. -/
  isUniversalColimit : ∀ (B : α → C) (c : Cofan B), IsColimit c → IsUniversalColimit c

/-- Definitional equality for `HasUniversalCoproductsOfShape`. -/
lemma hasUniversalCoproductsOfShape_def (C : Type u) [Category.{v} C] (α : Type w) :
    HasUniversalCoproductsOfShape C α =
      ∀ (B : α → C) (c : Cofan B), IsColimit c → IsUniversalColimit c :=
  propext ⟨fun h ↦ h.isUniversalColimit, fun h ↦ ⟨h⟩⟩

/-- Characterization of `HasUniversalCoproductsOfShape`. -/
@[grind =]
theorem hasUniversalCoproductsOfShape_iff (C : Type u) [Category.{v} C] (α : Type w) :
    HasUniversalCoproductsOfShape C α ↔
      ∀ (B : α → C) (c : Cofan B), IsColimit c → IsUniversalColimit c :=
  ⟨fun h ↦ h.isUniversalColimit, fun h ↦ ⟨h⟩⟩

/-- A category `C` has `w`-small universal coproducts if it has universal coproducts of shape `α`
for every index type `α : Type w`. -/
@[pp_with_univ]
abbrev HasUniversalCoproducts.{w₀, v₀, u₀} (C : Type u₀) [Category.{v₀} C] : Prop :=
  ∀ (α : Type w₀), HasUniversalCoproductsOfShape C α

/-- Characterization of `HasUniversalCoproducts`. -/
theorem hasUniversalCoproducts_iff (C : Type u) [Category.{v} C] :
    HasUniversalCoproducts.{w} C ↔ ∀ (α : Type w), HasUniversalCoproductsOfShape C α :=
  Iff.rfl

/-- Every finitary pre-extensive category has universal coproducts of every finite shape `α`. -/
instance (priority := 100) hasUniversalCoproductsOfShape_of_finitaryPreExtensive
    [FinitaryPreExtensive C] (α : Type w) [Finite α] :
    HasUniversalCoproductsOfShape C α where
  isUniversalColimit _ _ hc := FinitaryPreExtensive.isUniversal_finiteCoproducts hc

/-- In a category with `α`-indexed coproducts, universal coproducts of shape `α` hold if and only
if for every `B : α → C` and `g : D ⟶ ∐ B` admitting pullbacks along `Sigma.ι B a`,
`Sigma.desc (fun a ↦ pullback.fst g (Sigma.ι B a))` is an isomorphism. -/
theorem hasUniversalCoproductsOfShape_iff_forall_isIso_sigmaDesc
    (C : Type u) [Category.{v} C] (α : Type w) [HasCoproductsOfShape α C] :
    HasUniversalCoproductsOfShape C α ↔
      ∀ (B : α → C) {D : C} (g : D ⟶ ∐ B) [∀ a, HasPullback g (Sigma.ι B a)],
        IsIso (Sigma.desc fun a ↦ pullback.fst g (Sigma.ι B a)) := by
  refine ⟨fun h B D g _ ↦ ?_, fun h ↦ ⟨fun B c hc F' c' α_nt f _hcomm _ H ↦ ?_⟩⟩
  · have hu : IsUniversalColimit (Cofan.mk (∐ B) (Sigma.ι B)) :=
      h.isUniversalColimit B (Cofan.mk (∐ B) (Sigma.ι B)) (coproductIsCoproduct B)
    let c' : Cofan fun a ↦ pullback g (Sigma.ι B a) :=
      Cofan.mk D fun a ↦ pullback.fst g (Sigma.ι B a)
    have hc' : Nonempty (IsColimit c') :=
      hu c' (Discrete.natTrans fun ⟨a⟩ ↦ pullback.snd g (Sigma.ι B a)) g
        (by ext ⟨a⟩; simp [c', pullback.condition]) (NatTrans.Equifibered.of_discrete _)
        fun ⟨a⟩ ↦ IsPullback.of_hasPullback g (Sigma.ι B a)
    simpa [c'] using (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc c').mp hc'
  · let e : c.pt ≅ ∐ B := hc.coconePointUniqueUpToIso (coproductIsCoproduct B)
    let g : c'.pt ⟶ ∐ B := f ≫ e.hom
    have hpb : ∀ a : α, IsPullback (c'.ι.app ⟨a⟩) (α_nt.app ⟨a⟩) g (Sigma.ι B a) := by
      intro a
      have hw : c.ι.app ⟨a⟩ ≫ e.hom = Sigma.ι B a := by
        simp [e]
      exact (H ⟨a⟩).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
        (by simp) (by simp) (by simp [g]) (by simp [hw])
    have (a : α) : HasPullback g (Sigma.ι B a) := ⟨⟨_, (hpb a).isLimit⟩⟩
    have hiso : IsIso (Sigma.desc fun a ↦ pullback.fst g (Sigma.ι B a)) := h B g
    let cPull : Cofan fun a ↦ pullback g (Sigma.ι B a) :=
      Cofan.mk c'.pt fun a ↦ pullback.fst g (Sigma.ι B a)
    have : IsIso (Sigma.desc cPull.inj) := by simpa [cPull] using hiso
    have hcPull : IsColimit cPull := Cofan.isColimitOfIsIsoSigmaDesc cPull
    let eF : F' ≅ Discrete.functor (fun a ↦ pullback g (Sigma.ι B a)) :=
      Discrete.natIso fun ⟨a⟩ ↦ (hpb a).isoPullback
    have hcoc : (Cocone.precompose eF.hom).obj cPull ≅ c' :=
      Cocone.ext (Iso.refl _) fun ⟨a⟩ ↦ by
        simp [eF, cPull, (hpb a).isoPullback_hom_fst]
    exact ⟨((IsColimit.precomposeHomEquiv eF cPull).symm hcPull).ofIsoColimit hcoc⟩

section PullbackDistributivity

variable {α : Type w} [HasUniversalCoproductsOfShape C α]

/-- **Pullback Distributivity over Universal Coproducts (Right Factor).** For any family
`f : ∀ a, B a ⟶ E` and morphism `d : D ⟶ E`, the comparison morphism
`∐ (fun a ↦ pullback (f a) d) ⟶ pullback (Sigma.desc f) d` is an isomorphism. -/
theorem isIso_sigmaDesc_pullbackMap {E D : C} {B : α → C} (f : ∀ a, B a ⟶ E) (d : D ⟶ E)
    [HasCoproduct B] [∀ a, HasPullback (f a) d] [HasCoproduct fun a ↦ pullback (f a) d]
    [HasPullback (Sigma.desc f) d] :
    IsIso (Sigma.desc fun a ↦
      pullback.map (f a) d (Sigma.desc f) d (Sigma.ι B a) (𝟙 D) (𝟙 E) (by simp) (by simp)) := by
  let c : Cofan fun a ↦ pullback (f a) d :=
    Cofan.mk (pullback (Sigma.desc f) d) fun a ↦
      pullback.map (f a) d (Sigma.desc f) d (Sigma.ι B a) (𝟙 D) (𝟙 E) (by simp) (by simp)
  refine (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc c).mp ?_
  have hu : IsUniversalColimit (Cofan.mk (∐ B) (Sigma.ι B)) :=
    HasUniversalCoproductsOfShape.isUniversalColimit B (Cofan.mk (∐ B) (Sigma.ι B))
      (coproductIsCoproduct B)
  exact hu.nonempty_isColimit_of_pullbackCone_right f (Sigma.desc f) d
    (fun a ↦ pullback.cone (f a) d) (fun a ↦ pullback.isLimit (f a) d)
    (pullback.cone (Sigma.desc f) d) (pullback.isLimit (Sigma.desc f) d) c (Iso.refl _)
    (by simp) (by intro a; simp [c]) (by intro a; simp [c])

/-- Canonical isomorphism `∐ (fun a ↦ pullback (f a) d) ≅ pullback (Sigma.desc f) d` over `D`
and `∐ B`. -/
noncomputable def sigmaPullbackIsoPullbackDesc {E D : C} {B : α → C} (f : ∀ a, B a ⟶ E)
    (d : D ⟶ E) [HasCoproduct B] [∀ a, HasPullback (f a) d]
    [HasCoproduct fun a ↦ pullback (f a) d] [HasPullback (Sigma.desc f) d] :
    (∐ fun a ↦ pullback (f a) d) ≅ pullback (Sigma.desc f) d :=
  have : IsIso (Sigma.desc fun a ↦
      pullback.map (f a) d (Sigma.desc f) d (Sigma.ι B a) (𝟙 D) (𝟙 E) (by simp) (by simp)) :=
    isIso_sigmaDesc_pullbackMap f d
  asIso (Sigma.desc fun a ↦
    pullback.map (f a) d (Sigma.desc f) d (Sigma.ι B a) (𝟙 D) (𝟙 E) (by simp) (by simp))

/-- Compatibility of `sigmaPullbackIsoPullbackDesc` with the first pullback projection. -/
@[reassoc (attr := simp)]
lemma sigmaPullbackIsoPullbackDesc_hom_fst {E D : C} {B : α → C} (f : ∀ a, B a ⟶ E) (d : D ⟶ E)
    [HasCoproduct B] [∀ a, HasPullback (f a) d] [HasCoproduct fun a ↦ pullback (f a) d]
    [HasPullback (Sigma.desc f) d] :
    (sigmaPullbackIsoPullbackDesc f d).hom ≫ pullback.fst (Sigma.desc f) d =
      Sigma.desc fun a ↦ pullback.fst (f a) d ≫ Sigma.ι B a := by
  ext a; simp [sigmaPullbackIsoPullbackDesc]

/-- Compatibility of `sigmaPullbackIsoPullbackDesc` with the second pullback projection into `D`.
-/
@[reassoc (attr := simp)]
lemma sigmaPullbackIsoPullbackDesc_hom_snd {E D : C} {B : α → C} (f : ∀ a, B a ⟶ E) (d : D ⟶ E)
    [HasCoproduct B] [∀ a, HasPullback (f a) d] [HasCoproduct fun a ↦ pullback (f a) d]
    [HasPullback (Sigma.desc f) d] :
    (sigmaPullbackIsoPullbackDesc f d).hom ≫ pullback.snd (Sigma.desc f) d =
      Sigma.desc fun a ↦ pullback.snd (f a) d := by
  ext a; simp [sigmaPullbackIsoPullbackDesc]

/-- **Pullback Distributivity over Universal Coproducts (Left Factor).** For any morphism
`d : D ⟶ E` and family `f : ∀ a, B a ⟶ E`, the comparison morphism
`∐ (fun a ↦ pullback d (f a)) ⟶ pullback d (Sigma.desc f)` is an isomorphism. -/
theorem isIso_sigmaDesc_pullbackMap_left {E D : C} {B : α → C} (d : D ⟶ E) (f : ∀ a, B a ⟶ E)
    [HasCoproduct B] [∀ a, HasPullback d (f a)] [HasCoproduct fun a ↦ pullback d (f a)]
    [HasPullback d (Sigma.desc f)] :
    IsIso (Sigma.desc fun a ↦
      pullback.map d (f a) d (Sigma.desc f) (𝟙 D) (Sigma.ι B a) (𝟙 E) (by simp) (by simp)) := by
  let c : Cofan fun a ↦ pullback d (f a) :=
    Cofan.mk (pullback d (Sigma.desc f)) fun a ↦
      pullback.map d (f a) d (Sigma.desc f) (𝟙 D) (Sigma.ι B a) (𝟙 E) (by simp) (by simp)
  refine (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc c).mp ?_
  have hu : IsUniversalColimit (Cofan.mk (∐ B) (Sigma.ι B)) :=
    HasUniversalCoproductsOfShape.isUniversalColimit B (Cofan.mk (∐ B) (Sigma.ι B))
      (coproductIsCoproduct B)
  exact hu.nonempty_isColimit_of_pullbackCone_left f (Sigma.desc f) d
    (fun a ↦ pullback.cone d (f a)) (fun a ↦ pullback.isLimit d (f a))
    (pullback.cone d (Sigma.desc f)) (pullback.isLimit d (Sigma.desc f)) c (Iso.refl _)
    (by simp) (by intro a; simp [c]) (by intro a; simp [c])

/-- Canonical isomorphism `∐ (fun a ↦ pullback d (f a)) ≅ pullback d (Sigma.desc f)` over `D`
and `∐ B`. -/
noncomputable def sigmaPullbackLeftIsoPullbackDesc {E D : C} {B : α → C} (d : D ⟶ E)
    (f : ∀ a, B a ⟶ E) [HasCoproduct B] [∀ a, HasPullback d (f a)]
    [HasCoproduct fun a ↦ pullback d (f a)] [HasPullback d (Sigma.desc f)] :
    (∐ fun a ↦ pullback d (f a)) ≅ pullback d (Sigma.desc f) :=
  have : IsIso (Sigma.desc fun a ↦
      pullback.map d (f a) d (Sigma.desc f) (𝟙 D) (Sigma.ι B a) (𝟙 E) (by simp) (by simp)) :=
    isIso_sigmaDesc_pullbackMap_left d f
  asIso (Sigma.desc fun a ↦
    pullback.map d (f a) d (Sigma.desc f) (𝟙 D) (Sigma.ι B a) (𝟙 E) (by simp) (by simp))

/-- Compatibility of `sigmaPullbackLeftIsoPullbackDesc` with the first pullback projection into
`D`. -/
@[reassoc (attr := simp)]
lemma sigmaPullbackLeftIsoPullbackDesc_hom_fst {E D : C} {B : α → C} (d : D ⟶ E)
    (f : ∀ a, B a ⟶ E) [HasCoproduct B] [∀ a, HasPullback d (f a)]
    [HasCoproduct fun a ↦ pullback d (f a)] [HasPullback d (Sigma.desc f)] :
    (sigmaPullbackLeftIsoPullbackDesc d f).hom ≫ pullback.fst d (Sigma.desc f) =
      Sigma.desc fun a ↦ pullback.fst d (f a) := by
  ext a; simp [sigmaPullbackLeftIsoPullbackDesc]

/-- Compatibility of `sigmaPullbackLeftIsoPullbackDesc` with the second pullback projection. -/
@[reassoc (attr := simp)]
lemma sigmaPullbackLeftIsoPullbackDesc_hom_snd {E D : C} {B : α → C} (d : D ⟶ E)
    (f : ∀ a, B a ⟶ E) [HasCoproduct B] [∀ a, HasPullback d (f a)]
    [HasCoproduct fun a ↦ pullback d (f a)] [HasPullback d (Sigma.desc f)] :
    (sigmaPullbackLeftIsoPullbackDesc d f).hom ≫ pullback.snd d (Sigma.desc f) =
      Sigma.desc fun a ↦ pullback.snd d (f a) ≫ Sigma.ι B a := by
  ext a; simp [sigmaPullbackLeftIsoPullbackDesc]

/-- **Pullback Distributivity over Two Universal Coproducts.** For families `f : ∀ a, A a ⟶ X`
and `g : ∀ b, B b ⟶ X`, the comparison morphism
`∐ (fun (p : α × β) ↦ pullback (f p.1) (g p.2)) ⟶ pullback (Sigma.desc f) (Sigma.desc g)`
is an isomorphism. -/
theorem isIso_sigmaDesc_pullbackMap_prod {β : Type w'} [HasUniversalCoproductsOfShape C β]
    {X : C} {A : α → C} {B : β → C} (f : ∀ a, A a ⟶ X) (g : ∀ b, B b ⟶ X)
    [HasCoproduct A] [HasCoproduct B] [∀ p : α × β, HasPullback (f p.1) (g p.2)]
    [HasCoproduct fun (p : α × β) ↦ pullback (f p.1) (g p.2)]
    [HasPullback (Sigma.desc f) (Sigma.desc g)] [∀ a, HasPullback (f a) (Sigma.desc g)] :
    IsIso (Sigma.desc fun (p : α × β) ↦
      pullback.map (f p.1) (g p.2) (Sigma.desc f) (Sigma.desc g)
        (Sigma.ι A p.1) (Sigma.ι B p.2) (𝟙 X) (by simp) (by simp)) := by
  have (a : α) (b : β) : HasPullback (f a) (g b) :=
    inferInstanceAs (HasPullback (f (a, b).1) (g (a, b).2))
  let c : Cofan fun (p : α × β) ↦ pullback (f p.1) (g p.2) :=
    Cofan.mk (pullback (Sigma.desc f) (Sigma.desc g)) fun p ↦
      pullback.map (f p.1) (g p.2) (Sigma.desc f) (Sigma.desc g)
        (Sigma.ι A p.1) (Sigma.ι B p.2) (𝟙 X) (by simp) (by simp)
  refine (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc c).mp ?_
  have hua : IsUniversalColimit (Cofan.mk (∐ A) (Sigma.ι A)) :=
    HasUniversalCoproductsOfShape.isUniversalColimit A (Cofan.mk (∐ A) (Sigma.ι A))
      (coproductIsCoproduct A)
  have hub : IsUniversalColimit (Cofan.mk (∐ B) (Sigma.ι B)) :=
    HasUniversalCoproductsOfShape.isUniversalColimit B (Cofan.mk (∐ B) (Sigma.ι B))
      (coproductIsCoproduct B)
  exact hua.nonempty_isColimit_prod_of_pullbackCone hub f g (Sigma.desc f) (Sigma.desc g)
    (fun a b ↦ pullback.cone (f a) (g b)) (fun a b ↦ pullback.isLimit (f a) (g b))
    (pullback.cone (Sigma.desc f) (Sigma.desc g))
    (pullback.isLimit (Sigma.desc f) (Sigma.desc g)) (Iso.refl _)
    (by simp) (by simp) (by intro a b; simp [c]) (by intro a b; simp [c])

/-- Canonical isomorphism
`∐ (fun (p : α × β) ↦ pullback (f p.1) (g p.2)) ≅ pullback (Sigma.desc f) (Sigma.desc g)`. -/
noncomputable def sigmaPullbackProdIsoPullbackSigma {β : Type w'}
    [HasUniversalCoproductsOfShape C β]
    {X : C} {A : α → C} {B : β → C} (f : ∀ a, A a ⟶ X) (g : ∀ b, B b ⟶ X)
    [HasCoproduct A] [HasCoproduct B] [∀ p : α × β, HasPullback (f p.1) (g p.2)]
    [HasCoproduct fun (p : α × β) ↦ pullback (f p.1) (g p.2)]
    [HasPullback (Sigma.desc f) (Sigma.desc g)] [∀ a, HasPullback (f a) (Sigma.desc g)] :
    (∐ fun (p : α × β) ↦ pullback (f p.1) (g p.2)) ≅
      pullback (Sigma.desc f) (Sigma.desc g) :=
  have : IsIso (Sigma.desc fun (p : α × β) ↦
      pullback.map (f p.1) (g p.2) (Sigma.desc f) (Sigma.desc g)
        (Sigma.ι A p.1) (Sigma.ι B p.2) (𝟙 X) (by simp) (by simp)) :=
    isIso_sigmaDesc_pullbackMap_prod f g
  asIso (Sigma.desc fun (p : α × β) ↦
    pullback.map (f p.1) (g p.2) (Sigma.desc f) (Sigma.desc g)
      (Sigma.ι A p.1) (Sigma.ι B p.2) (𝟙 X) (by simp) (by simp))

/-- **Pairwise Pullback Distributivity.** Diagonal canonical isomorphism
`∐ (fun (p : α × α) ↦ pullback (f p.1) (f p.2)) ≅ pullback (Sigma.desc f) (Sigma.desc f)`. -/
noncomputable def sigmaPullbackIsoPullbackSigma {X : C} {A : α → C} (f : ∀ a, A a ⟶ X)
    [HasCoproduct A] [∀ p : α × α, HasPullback (f p.1) (f p.2)]
    [HasCoproduct fun (p : α × α) ↦ pullback (f p.1) (f p.2)]
    [HasPullback (Sigma.desc f) (Sigma.desc f)] [∀ a, HasPullback (f a) (Sigma.desc f)] :
    (∐ fun (p : α × α) ↦ pullback (f p.1) (f p.2)) ≅
      pullback (Sigma.desc f) (Sigma.desc f) :=
  sigmaPullbackProdIsoPullbackSigma f f

/-- Composing `(sigmaPullbackIsoPullbackSigma f).hom` with `pullback.fst` recovers
`sievePairLeft f`. -/
@[reassoc (attr := simp)]
lemma sigmaPullbackIsoPullbackSigma_hom_fst {X : C} {A : α → C} (f : ∀ a, A a ⟶ X)
    [HasCoproduct A] [∀ p : α × α, HasPullback (f p.1) (f p.2)]
    [HasCoproduct fun (p : α × α) ↦ pullback (f p.1) (f p.2)]
    [HasPullback (Sigma.desc f) (Sigma.desc f)] [∀ a, HasPullback (f a) (Sigma.desc f)] :
    (sigmaPullbackIsoPullbackSigma f).hom ≫ pullback.fst (Sigma.desc f) (Sigma.desc f) =
      sievePairLeft f := by
  ext p; simp [sigmaPullbackIsoPullbackSigma, sigmaPullbackProdIsoPullbackSigma]

/-- Composing `(sigmaPullbackIsoPullbackSigma f).hom` with `pullback.snd` recovers
`sievePairRight f`. -/
@[reassoc (attr := simp)]
lemma sigmaPullbackIsoPullbackSigma_hom_snd {X : C} {A : α → C} (f : ∀ a, A a ⟶ X)
    [HasCoproduct A] [∀ p : α × α, HasPullback (f p.1) (f p.2)]
    [HasCoproduct fun (p : α × α) ↦ pullback (f p.1) (f p.2)]
    [HasPullback (Sigma.desc f) (Sigma.desc f)] [∀ a, HasPullback (f a) (Sigma.desc f)] :
    (sigmaPullbackIsoPullbackSigma f).hom ≫ pullback.snd (Sigma.desc f) (Sigma.desc f) =
      sievePairRight f := by
  ext p; simp [sigmaPullbackIsoPullbackSigma, sigmaPullbackProdIsoPullbackSigma]

end PullbackDistributivity

end UniversalCoproducts

end Limits

section CoproductBasis

variable {C : Type u} [Category.{v} C]

/-- When pullbacks exist and `α`-indexed coproducts are universal, the sieve `Sieve.ofArrows A f`
is effective epimorphic if and only if `Sigma.desc f : ∐ A ⟶ X` is an effective epimorphism. -/
theorem Sieve.ofArrows_effectiveEpimorphic_iff_sigmaDesc [HasPullbacks C] {X : C} {α : Type w}
    (A : α → C) (f : ∀ a, A a ⟶ X) [HasCoproduct A]
    [HasCoproduct fun (p : α × α) ↦ Limits.pullback (f p.1) (f p.2)]
    [HasUniversalCoproductsOfShape C α] :
    (Sieve.ofArrows A f).EffectiveEpimorphic ↔ EffectiveEpi (Sigma.desc f) := by
  let e₀ := sigmaPullbackIsoPullbackSigma f
  let eqv : IsColimit (Sieve.ofArrows A f).arrows.cocone ≃
      IsColimit (Cofork.ofπ (Sigma.desc f) Limits.pullback.condition) :=
    (isColimitSieveArrowsEquivCofork f).trans
      (Cofork.isColimitEquivOfIsos
        (Cofork.ofπ (Sigma.desc f) (sievePairLeft_comp_sigmaDesc f))
        (Cofork.ofπ (Sigma.desc f) Limits.pullback.condition)
        e₀ (Iso.refl _) (Iso.refl _)
        (by simp [e₀]) (by simp [e₀]) (by simp))
  refine ⟨fun ⟨hc⟩ ↦ effectiveEpi_of_kernelPair (Sigma.desc f) (eqv hc), fun _ ↦ ?_⟩
  have hk : IsColimit (Cofork.ofπ (Sigma.desc f) Limits.pullback.condition) :=
    (regularEpiOfEffectiveEpi (Sigma.desc f)).isColimit
  exact ⟨eqv.symm hk⟩

/-- Under pullbacks and universal coproducts of shape `α`, `Sigma.desc f : ∐ A ⟶ X` is an
effective epimorphism if and only if `f` is an `EffectiveEpiFamily`. -/
theorem effectiveEpi_sigmaDesc_iff_effectiveEpiFamily [HasPullbacks C] {X : C} {α : Type w}
    (A : α → C) (f : ∀ a, A a ⟶ X) [HasCoproduct A]
    [HasCoproduct fun (p : α × α) ↦ pullback (f p.1) (f p.2)]
    [HasUniversalCoproductsOfShape C α] :
    EffectiveEpi (Sigma.desc f) ↔ EffectiveEpiFamily A f := by
  rw [← Sieve.ofArrows_effectiveEpimorphic_iff_sigmaDesc A f,
    ← Sieve.effectiveEpimorphic_family A f]

/-- When pullbacks exist and `α`- and `α × α`-indexed coproducts exist with `α`-indexed coproducts
universal, `Sieve.ofArrows A f` is universally effective epimorphic if and only if
`Sigma.desc f : ∐ A ⟶ X` is a universally effective epimorphism. -/
theorem Sieve.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc [HasPullbacks C] {X : C}
    {α : Type w} (A : α → C) (f : ∀ a, A a ⟶ X)
    [HasCoproductsOfShape α C] [HasCoproductsOfShape (α × α) C]
    [HasUniversalCoproductsOfShape C α] :
    Sieve.UniversallyEffectiveEpimorphic (Sieve.ofArrows A f) ↔
      UniversalEffectiveEpi (Sigma.desc f) := by
  rw [Sieve.universallyEffectiveEpimorphic_iff, universalEffectiveEpi_iff_forall_pullback_fst]
  refine forall_congr' fun Y ↦ forall_congr' fun g ↦ ?_
  rw [Sieve.pullback_ofArrows, Sieve.ofArrows_effectiveEpimorphic_iff_sigmaDesc]
  let e : Arrow.mk (Sigma.desc fun a ↦ Limits.pullback.fst g (f a)) ≅
      Arrow.mk (Limits.pullback.fst g (Sigma.desc f)) :=
    Arrow.isoMk (sigmaPullbackLeftIsoPullbackDesc g f) (Iso.refl Y) (by simp)
  exact effectiveEpi_iff_of_arrowIso e

/-- Under pullbacks and universal coproducts of shape `α`, `Sigma.desc f : ∐ A ⟶ X` is a
universally effective epimorphism if and only if `f` is a `UniversalEffectiveEpiFamily`. -/
theorem universalEffectiveEpi_sigmaDesc_iff_universalEffectiveEpiFamily [HasPullbacks C] {X : C}
    {α : Type w} (A : α → C) (f : ∀ a, A a ⟶ X)
    [HasCoproductsOfShape α C] [HasCoproductsOfShape (α × α) C]
    [HasUniversalCoproductsOfShape C α] :
    UniversalEffectiveEpi (Sigma.desc f) ↔ UniversalEffectiveEpiFamily A f := by
  rw [← Sieve.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc A f,
    ← Presieve.universallyEffectiveEpimorphic_ofArrows_iff A f,
    Presieve.universallyEffectiveEpimorphic_iff]

/-- Under pullbacks and universal coproducts, a generated sieve `Sieve.ofArrows A f` belongs to
`Sheaf.canonicalTopology C X` if and only if `Sigma.desc f : ∐ A ⟶ X` is a universally effective
epimorphism. -/
theorem Sheaf.ofArrows_mem_canonicalTopology_iff_universalEffectiveEpi_sigmaDesc [HasPullbacks C]
    {X : C} {α : Type w} (A : α → C) (f : ∀ a, A a ⟶ X)
    [HasCoproductsOfShape α C] [HasCoproductsOfShape (α × α) C]
    [HasUniversalCoproductsOfShape C α] :
    Sieve.ofArrows A f ∈ Sheaf.canonicalTopology C X ↔ UniversalEffectiveEpi (Sigma.desc f) := by
  rw [Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic,
    Sieve.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc]

/-- **Canonical Covering Sieves via Universal Coproducts (Refinement Form).** If every canonical
covering sieve in `C` contains a `w`-indexed subfamily generating a canonical covering sieve, then
`S ∈ Sheaf.canonicalTopology C X` if and only if `S` contains a `w`-indexed family `(A, f)` with
`UniversalEffectiveEpi (Sigma.desc f)`. -/
theorem Sheaf.mem_canonicalTopology_iff_exists_ofArrows_sigmaDesc_of_refinement [HasPullbacks C]
    [HasCoproducts.{w} C] [HasUniversalCoproducts.{w} C]
    (hgen : ∀ ⦃X : C⦄ (S : Sieve X), S ∈ Sheaf.canonicalTopology C X →
      ∃ (α : Type w) (A : α → C) (f : ∀ a, A a ⟶ X),
        (∀ a, S (f a)) ∧ Sieve.ofArrows A f ∈ Sheaf.canonicalTopology C X)
    {X : C} (S : Sieve X) :
    S ∈ Sheaf.canonicalTopology C X ↔
      ∃ (α : Type w) (A : α → C) (f : ∀ a, A a ⟶ X),
        (∀ a, S (f a)) ∧ UniversalEffectiveEpi (Sigma.desc f) := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨α, A, f, hsub, hcov⟩ := hgen S hS
    exact ⟨α, A, f, hsub,
      (Sheaf.ofArrows_mem_canonicalTopology_iff_universalEffectiveEpi_sigmaDesc A f).mp hcov⟩
  · rintro ⟨α, A, f, hsub, huni⟩
    have hcov : Sieve.ofArrows A f ∈ Sheaf.canonicalTopology C X :=
      (Sheaf.ofArrows_mem_canonicalTopology_iff_universalEffectiveEpi_sigmaDesc A f).mpr huni
    have hle : Sieve.ofArrows A f ≤ S := by
      rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨a⟩
      exact hsub a
    exact (Sheaf.canonicalTopology C).superset_covering hle hcov

/-- **Canonical Covering Sieves via Universal Coproducts (`w`-Small Generating Form).** If every
canonical covering sieve in `C` admits a `w`-indexed generating family, then
`S ∈ Sheaf.canonicalTopology C X` if and only if `S` contains a `w`-indexed family `(A, f)` with
`UniversalEffectiveEpi (Sigma.desc f)`. -/
theorem Sheaf.mem_canonicalTopology_iff_exists_ofArrows_sigmaDesc_of_exists_ofArrows
    [HasPullbacks C] [HasCoproducts.{w} C] [HasUniversalCoproducts.{w} C]
    (hgen : ∀ ⦃X : C⦄ (S : Sieve X), S ∈ Sheaf.canonicalTopology C X →
      ∃ (α : Type w) (A : α → C) (f : ∀ a, A a ⟶ X), S = Sieve.ofArrows A f)
    {X : C} (S : Sieve X) :
    S ∈ Sheaf.canonicalTopology C X ↔
      ∃ (α : Type w) (A : α → C) (f : ∀ a, A a ⟶ X),
        (∀ a, S (f a)) ∧ UniversalEffectiveEpi (Sigma.desc f) := by
  refine Sheaf.mem_canonicalTopology_iff_exists_ofArrows_sigmaDesc_of_refinement (fun Y T hT ↦ ?_) S
  obtain ⟨α, A, f, rfl⟩ := hgen T hT
  exact ⟨α, A, f, Sieve.ofArrows_mk A f, hT⟩

/-- **Canonical Covering Sieves via Universal Coproducts (`max u v` Form).** When `C : Type u`
with `[Category.{v} C]` has pullbacks and `(max u v)`-small universal coproducts, a sieve `S` on
`X : C` belongs to `Sheaf.canonicalTopology C X` if and only if `S` contains a `(max u v)`-indexed
family `(A, f)` such that `Sigma.desc f : ∐ A ⟶ X` is a universally effective epimorphism. -/
theorem Sheaf.mem_canonicalTopology_iff_exists_ofArrows_sigmaDesc [HasPullbacks C]
    [HasCoproducts.{max u v} C] [HasUniversalCoproducts.{max u v} C] {X : C} (S : Sieve X) :
    S ∈ Sheaf.canonicalTopology C X ↔
      ∃ (α : Type (max u v)) (A : α → C) (f : ∀ a, A a ⟶ X),
        (∀ a, S (f a)) ∧ UniversalEffectiveEpi (Sigma.desc f) :=
  Sheaf.mem_canonicalTopology_iff_exists_ofArrows_sigmaDesc_of_exists_ofArrows
    (fun _ T _ ↦ Sieve.exists_eq_ofArrows T) S

/-- The Grothendieck pretopology on `C` whose covering families on `X` are the `w`-indexed
presieves `Presieve.ofArrows A f` for which `Sigma.desc f : ∐ A ⟶ X` is a universally effective
epimorphism. -/
@[pp_with_univ]
noncomputable def Pretopology.universalEffectiveEpiCoproduct.{w₀, v₀, u₀} (C : Type u₀)
    [Category.{v₀} C] [HasPullbacks C] [HasCoproducts.{w₀} C] [HasUniversalCoproducts.{w₀} C] :
    Pretopology C where
  coverings X :=
    { R : Presieve X | ∃ (α : Type w₀) (A : α → C) (f : ∀ a, A a ⟶ X),
      R = Presieve.ofArrows A f ∧ UniversalEffectiveEpi (Sigma.desc f) }
  has_isos {X Y} f hf := by
    refine ⟨PUnit.{w₀ + 1}, fun _ ↦ Y, fun _ ↦ f, (Presieve.ofArrows_pUnit f).symm, ?_⟩
    have hcomp : (coproductUniqueIso fun _ : PUnit.{w₀ + 1} ↦ Y).inv ≫
        Sigma.desc (fun _ : PUnit.{w₀ + 1} ↦ f) = f := by
      rw [coproductUniqueIso_inv, Sigma.ι_comp_desc]
    have hdesc : Sigma.desc (fun _ : PUnit.{w₀ + 1} ↦ f) =
        (coproductUniqueIso fun _ : PUnit.{w₀ + 1} ↦ Y).hom ≫ f :=
      (Iso.inv_comp_eq _).mp hcomp
    rw [hdesc]
    infer_instance
  pullbacks {X Y} g R := by
    rintro ⟨α, A, f, rfl, huni⟩
    refine ⟨α, fun a ↦ pullback (f a) g, fun a ↦ pullback.snd (f a) g,
      (Presieve.ofArrows_pullback g A f).symm, ?_⟩
    let φ : (∐ fun a ↦ pullback (f a) g) ⟶ pullback (Sigma.desc f) g :=
      (sigmaPullbackIsoPullbackDesc f g).hom
    have hfac : φ ≫ pullback.snd (Sigma.desc f) g = Sigma.desc fun a ↦ pullback.snd (f a) g := by
      simp [φ]
    rw [← hfac]
    infer_instance
  transitive {X} R Ti := by
    rintro ⟨α, A, f, rfl, huni⟩ hTi
    have hfam : ∀ a : α, ∃ (β : Type w₀) (B : β → C) (g : ∀ b, B b ⟶ A a),
        Ti (f a) (Presieve.ofArrows.mk a) = Presieve.ofArrows B g ∧
          UniversalEffectiveEpi (Sigma.desc g) :=
      fun a ↦ hTi (f a) (Presieve.ofArrows.mk a)
    choose β B g hTeq hTuni using hfam
    have hbind : (Presieve.ofArrows A f).bind Ti =
        Presieve.ofArrows (fun (p : Σ a, β a) ↦ B p.1 p.2)
          (fun p ↦ g p.1 p.2 ≫ f p.1) := by
      funext Z u
      refine propext ⟨?_, ?_⟩
      · rintro ⟨Y, v, h, ⟨a⟩, hv, rfl⟩
        rw [hTeq a] at hv
        obtain ⟨b⟩ := hv
        exact Presieve.ofArrows.mk (Sigma.mk a b)
      · rintro ⟨⟨a, b⟩⟩
        refine ⟨A a, g a b, f a, Presieve.ofArrows.mk a, ?_, rfl⟩
        rw [hTeq a]
        exact Presieve.ofArrows.mk b
    refine ⟨(Σ a, β a), fun p ↦ B p.1 p.2, fun p ↦ g p.1 p.2 ≫ f p.1, hbind, ?_⟩
    have hfamA : UniversalEffectiveEpiFamily A f :=
      (universalEffectiveEpi_sigmaDesc_iff_universalEffectiveEpiFamily A f).mp huni
    have hfamB : ∀ a, UniversalEffectiveEpiFamily (B a) (g a) := fun a ↦
      (universalEffectiveEpi_sigmaDesc_iff_universalEffectiveEpiFamily (B a) (g a)).mp (hTuni a)
    exact (universalEffectiveEpi_sigmaDesc_iff_universalEffectiveEpiFamily
      (fun (p : Σ a, β a) ↦ B p.1 p.2) (fun p ↦ g p.1 p.2 ≫ f p.1)).mpr
      (instUniversalEffectiveEpiFamilyTransitive f g)

/-- Membership in `Pretopology.universalEffectiveEpiCoproduct.{w} C X`. -/
@[grind =]
theorem Pretopology.mem_universalEffectiveEpiCoproduct_iff [HasPullbacks C] [HasCoproducts.{w} C]
    [HasUniversalCoproducts.{w} C] {X : C} (R : Presieve X) :
    R ∈ Pretopology.universalEffectiveEpiCoproduct.{w} C X ↔
      ∃ (α : Type w) (A : α → C) (f : ∀ a, A a ⟶ X),
        R = Presieve.ofArrows A f ∧ UniversalEffectiveEpi (Sigma.desc f) :=
  Iff.rfl

/-- A family presieve `Presieve.ofArrows A f` belongs to
`Pretopology.universalEffectiveEpiCoproduct.{w} C X` if and only if `Sigma.desc f` is a
universally effective epimorphism. -/
@[simp, grind =]
theorem Pretopology.ofArrows_mem_universalEffectiveEpiCoproduct_iff [HasPullbacks C]
    [HasCoproducts.{w} C] [HasUniversalCoproducts.{w} C] {X : C} {α : Type w} (A : α → C)
    (f : ∀ a, A a ⟶ X) :
    Presieve.ofArrows A f ∈ Pretopology.universalEffectiveEpiCoproduct.{w} C X ↔
      UniversalEffectiveEpi (Sigma.desc f) := by
  refine ⟨?_, fun h ↦ ⟨α, A, f, rfl, h⟩⟩
  rintro ⟨β, B, g, heq, huni⟩
  have hS : Sieve.ofArrows A f = Sieve.ofArrows B g := by
    rw [Sieve.ofArrows, Sieve.ofArrows, heq]
  rw [← Sieve.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc A f, hS,
    Sieve.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc B g]
  exact huni

/-- The Grothendieck topology generated by `Pretopology.universalEffectiveEpiCoproduct.{w} C` is
always subcanonical (`≤ Sheaf.canonicalTopology C`). -/
theorem Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_le_canonicalTopology
    [HasPullbacks C] [HasCoproducts.{w} C] [HasUniversalCoproducts.{w} C] :
    (Pretopology.universalEffectiveEpiCoproduct.{w} C).toGrothendieck ≤
      Sheaf.canonicalTopology C := by
  intro X S ⟨R, hR, hle⟩
  obtain ⟨α, A, f, rfl, huni⟩ := hR
  have hcov : Sieve.ofArrows A f ∈ Sheaf.canonicalTopology C X :=
    (Sheaf.ofArrows_mem_canonicalTopology_iff_universalEffectiveEpi_sigmaDesc A f).mpr huni
  exact (Sheaf.canonicalTopology C).superset_covering
    ((Sieve.generate_le_iff _ S).mpr hle) hcov

/-- `Pretopology.universalEffectiveEpiCoproduct.{w} C` generates a subcanonical Grothendieck
topology. -/
instance Pretopology.instSubcanonicalUniversalEffectiveEpiCoproduct [HasPullbacks C]
    [HasCoproducts.{w} C] [HasUniversalCoproducts.{w} C] :
    (Pretopology.universalEffectiveEpiCoproduct.{w} C).toGrothendieck.Subcanonical where
  le_canonical := Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_le_canonicalTopology

/-- Under `hgen` (every canonical covering sieve contains a `w`-indexed subfamily generating a
canonical covering sieve), `(Pretopology.universalEffectiveEpiCoproduct.{w} C).toGrothendieck`
coincides with `Sheaf.canonicalTopology C`. -/
theorem Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_eq_canonicalTopology_of_refinement
    [HasPullbacks C] [HasCoproducts.{w} C] [HasUniversalCoproducts.{w} C]
    (hgen : ∀ ⦃X : C⦄ (S : Sieve X), S ∈ Sheaf.canonicalTopology C X →
      ∃ (α : Type w) (A : α → C) (f : ∀ a, A a ⟶ X),
        (∀ a, S (f a)) ∧ Sieve.ofArrows A f ∈ Sheaf.canonicalTopology C X) :
    (Pretopology.universalEffectiveEpiCoproduct.{w} C).toGrothendieck =
      Sheaf.canonicalTopology C := by
  refine le_antisymm
    Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_le_canonicalTopology
    fun X S hS ↦ ?_
  obtain ⟨α, A, f, hsub, huni⟩ :=
    (Sheaf.mem_canonicalTopology_iff_exists_ofArrows_sigmaDesc_of_refinement hgen S).mp hS
  exact ⟨Presieve.ofArrows A f,
    (Pretopology.ofArrows_mem_universalEffectiveEpiCoproduct_iff A f).mpr huni,
    fun _ _ ⟨a⟩ ↦ hsub a⟩

/-- If every canonical covering sieve in `C` admits a `w`-indexed generating family, then
`(Pretopology.universalEffectiveEpiCoproduct.{w} C).toGrothendieck = Sheaf.canonicalTopology C`. -/
theorem Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_eq_canonicalTopology_of_gen
    [HasPullbacks C] [HasCoproducts.{w} C] [HasUniversalCoproducts.{w} C]
    (hgen : ∀ ⦃X : C⦄ (S : Sieve X), S ∈ Sheaf.canonicalTopology C X →
      ∃ (α : Type w) (A : α → C) (f : ∀ a, A a ⟶ X), S = Sieve.ofArrows A f) :
    (Pretopology.universalEffectiveEpiCoproduct.{w} C).toGrothendieck =
      Sheaf.canonicalTopology C :=
  Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_eq_canonicalTopology_of_refinement
    fun _ S hS ↦ by
      obtain ⟨α, A, f, rfl⟩ := hgen S hS
      exact ⟨α, A, f, Sieve.ofArrows_mk A f, hS⟩

/-- **Canonical Topology Basis Theorem (`max u v` Form).** When `C : Type u` with `[Category.{v} C]`
has pullbacks and `(max u v)`-small universal coproducts, the pretopology
`Pretopology.universalEffectiveEpiCoproduct.{max u v} C` generates `Sheaf.canonicalTopology C`. -/
theorem Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_eq_canonicalTopology
    [HasPullbacks C] [HasCoproducts.{max u v} C] [HasUniversalCoproducts.{max u v} C] :
    (Pretopology.universalEffectiveEpiCoproduct.{max u v} C).toGrothendieck =
      Sheaf.canonicalTopology C :=
  Pretopology.universalEffectiveEpiCoproduct_toGrothendieck_eq_canonicalTopology_of_gen
    fun _ S _ ↦ Sieve.exists_eq_ofArrows S

end CoproductBasis

section Witnesses

namespace Types

/-- `Type u` has universal coproducts of every shape `α : Type w`. -/
instance instHasUniversalCoproductsOfShape (α : Type w) :
    HasUniversalCoproductsOfShape (Type u) α where
  isUniversalColimit B c hc F' c' α_nt f hcomm _ H := by
    let B' : α → Type u := fun a ↦ F'.obj ⟨a⟩
    have hF' : F' = Discrete.functor B' :=
      Functor.hext (fun _ ↦ rfl) (by rintro ⟨a⟩ ⟨b⟩ ⟨⟨rfl : a = b⟩⟩; simp [B'])
    clear_value B'
    subst hF'
    change Cofan B' at c'
    rw [Cofan.nonempty_isColimit_iff_bijective_fromSigma]
    constructor
    · rintro ⟨a₁, z₁⟩ ⟨a₂, z₂⟩ heq
      have heq' : c'.inj a₁ z₁ = c'.inj a₂ z₂ := heq
      have hcomm' : ∀ a, α_nt.app ⟨a⟩ ≫ c.inj a = c'.inj a ≫ f := fun a ↦ by
        simpa [Cofan.inj] using NatTrans.congr_app hcomm ⟨a⟩
      have himg : c.inj a₁ (α_nt.app ⟨a₁⟩ z₁) = c.inj a₂ (α_nt.app ⟨a₂⟩ z₂) := by
        have h1 : c.inj a₁ (α_nt.app ⟨a₁⟩ z₁) = f (c'.inj a₁ z₁) :=
          ConcreteCategory.congr_hom (hcomm' a₁) z₁
        have h2 : c.inj a₂ (α_nt.app ⟨a₂⟩ z₂) = f (c'.inj a₂ z₂) :=
          ConcreteCategory.congr_hom (hcomm' a₂) z₂
        rw [h1, h2, heq']
      obtain rfl := Cofan.eq_of_inj_apply_eq_of_isColimit hc _ _ himg
      have hq : α_nt.app ⟨a₁⟩ z₁ = α_nt.app ⟨a₁⟩ z₂ :=
        Cofan.inj_injective_of_isColimit hc a₁ himg
      obtain rfl := Limits.Types.ext_of_isPullback (H ⟨a₁⟩) heq' hq
      rfl
    · intro d
      obtain ⟨a, b, hab⟩ := Cofan.inj_jointly_surjective_of_isColimit hc (f d)
      obtain ⟨z, hz₁, _⟩ := Limits.Types.exists_of_isPullback (H ⟨a⟩) d b hab.symm
      exact ⟨⟨a, z⟩, hz₁⟩

/-- `Type u` has `w`-small universal coproducts for every universe `w`. -/
instance instHasUniversalCoproducts : HasUniversalCoproducts.{w} (Type u) :=
  fun α ↦ Types.instHasUniversalCoproductsOfShape α

end Types

/-- Positive `[Nontrivial]` non-vacuity witness for `Pretopology.universalEffectiveEpiCoproduct`:
the `Bool`-indexed covering of `Fin 3` sending `true ↦ (Fin 2 ⟶ Fin 3)` and
`false ↦ (Unit ⟶ Fin 3)` (`() ↦ 2`) belongs to `Pretopology.universalEffectiveEpiCoproduct Type`
and generates a covering sieve of `Sheaf.canonicalTopology Type (Fin 3)`. -/
theorem exists_nontrivial_universalEffectiveEpiCoproduct :
    ∃ (X : Type) (A : Bool → Type) (f : ∀ b, A b ⟶ X),
      Nontrivial X ∧
        Presieve.ofArrows A f ∈ Pretopology.universalEffectiveEpiCoproduct.{0} Type X ∧
        Sieve.ofArrows A f ∈ Sheaf.canonicalTopology Type X ∧
        UniversalEffectiveEpi (Sigma.desc f) := by
  let A : Bool → Type := fun b ↦ if b then Fin 2 else Unit
  let f : ∀ b, A b ⟶ Fin 3 := fun b ↦
    match b with
    | true => TypeCat.ofHom fun x ↦ ⟨x.val, by omega⟩
    | false => TypeCat.ofHom fun _ ↦ 2
  have hsurj : Function.Surjective (Sigma.desc f) := by
    rintro ⟨k, hk⟩
    rcases Nat.lt_trichotomy k 2 with hlt | heq | hgt
    · exact ⟨Sigma.ι A true ⟨k, hlt⟩, by
        change (Sigma.ι A true ≫ Sigma.desc f) ⟨k, hlt⟩ = ⟨k, hk⟩
        rw [Sigma.ι_comp_desc]; rfl⟩
    · subst heq
      exact ⟨Sigma.ι A false (), by
        change (Sigma.ι A false ≫ Sigma.desc f) () = ⟨2, hk⟩
        rw [Sigma.ι_comp_desc]; rfl⟩
    · omega
  have huni : UniversalEffectiveEpi (Sigma.desc f) :=
    (Types.universalEffectiveEpi_iff_surjective _).mpr hsurj
  refine ⟨Fin 3, A, f, inferInstance, ?_, ?_, huni⟩
  · exact (Pretopology.ofArrows_mem_universalEffectiveEpiCoproduct_iff A f).mpr huni
  · exact (Sheaf.ofArrows_mem_canonicalTopology_iff_universalEffectiveEpi_sigmaDesc A f).mpr huni

private def modIntInl : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
  ModuleCat.ofHom
    { toFun := fun n ↦ (n, 0), map_add' := fun _ _ ↦ rfl
      map_smul' := fun r n ↦ Prod.ext rfl (by simp) }

private def modIntInr : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
  ModuleCat.ofHom
    { toFun := fun n ↦ (0, n), map_add' := fun _ _ ↦ rfl
      map_smul' := fun r n ↦ Prod.ext (by simp) rfl }

private def modIntDiag : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
  ModuleCat.ofHom { toFun := fun n ↦ (n, n), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma modInt_pullback_subsingleton {g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ℤ × ℤ)}
    (hvanish : ∀ x : ↥(pullback g modIntDiag),
      (pullback.fst g modIntDiag) x = 0 ∧ (pullback.snd g modIntDiag) x = 0) :
    Subsingleton ↥(pullback g modIntDiag) := by
  have hzero : ∀ z : ↥(pullback g modIntDiag), z = 0 := fun z ↦ by
    let ptZ : ModuleCat.of ℤ ℤ ⟶ pullback g modIntDiag :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z)
    have hpt : ptZ = 0 := by
      apply pullback.hom_ext
      · apply ModuleCat.hom_ext; ext; simp [ptZ, (hvanish z).1]
      · apply ModuleCat.hom_ext; ext; simp [ptZ, (hvanish z).2]
    simpa [ptZ] using ConcreteCategory.congr_hom hpt (1 : ℤ)
  exact ⟨fun x y ↦ by rw [hzero x, hzero y]⟩

private lemma modInt_isZero_of_subsingleton {M : ModuleCat.{0} ℤ} (hM : Subsingleton M) :
    IsZero M :=
  (Limits.IsZero.iff_id_eq_zero _).mpr <| by
    apply ModuleCat.hom_ext; exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

private lemma modInt_pullback_inl_diag_isZero : IsZero (pullback modIntInl modIntDiag) :=
  modInt_isZero_of_subsingleton <| modInt_pullback_subsingleton fun x ↦ by
    have hx : modIntInl (pullback.fst modIntInl modIntDiag x) =
        modIntDiag (pullback.snd modIntInl modIntDiag x) :=
      ConcreteCategory.congr_hom (pullback.condition (f := modIntInl) (g := modIntDiag)) x
    have h1 := congrArg _root_.Prod.fst hx
    have h2 := congrArg _root_.Prod.snd hx
    exact ⟨h1.trans h2.symm, h2.symm⟩

private lemma modInt_pullback_inr_diag_isZero : IsZero (pullback modIntInr modIntDiag) :=
  modInt_isZero_of_subsingleton <| modInt_pullback_subsingleton fun x ↦ by
    have hx : modIntInr (pullback.fst modIntInr modIntDiag x) =
        modIntDiag (pullback.snd modIntInr modIntDiag x) :=
      ConcreteCategory.congr_hom (pullback.condition (f := modIntInr) (g := modIntDiag)) x
    have h1 := congrArg _root_.Prod.fst hx
    have h2 := congrArg _root_.Prod.snd hx
    exact ⟨h2.trans h1.symm, h1.symm⟩

private lemma modInt_subsingleton_of_isZero {M : ModuleCat.{0} ℤ} (hM : IsZero M) :
    Subsingleton M := by
  refine ⟨fun x y ↦ ?_⟩
  have hid : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src (𝟙 M) 0
  have hx : x = 0 := by simpa using ConcreteCategory.congr_hom hid x
  have hy : y = 0 := by simpa using ConcreteCategory.congr_hom hid y
  rw [hx, hy]

private lemma modInt_pullback_sum_diag_nontrivial {S : ModuleCat.{0} ℤ}
    (d : S ⟶ ModuleCat.of ℤ (ℤ × ℤ)) (u : ModuleCat.of ℤ ℤ ⟶ S) (hu : u ≫ d = modIntDiag) :
    Nontrivial ↥(pullback d modIntDiag) := by
  let l : ModuleCat.of ℤ ℤ ⟶ pullback d modIntDiag := pullback.lift u (𝟙 _) hu
  have hl_ne : l (1 : ℤ) ≠ l (0 : ℤ) := fun heq ↦ by
    have hsnd := congrArg (fun x ↦ pullback.snd d modIntDiag x) heq
    change (l ≫ pullback.snd d modIntDiag) (1 : ℤ) = (l ≫ pullback.snd d modIntDiag) (0 : ℤ) at hsnd
    simp only [l, pullback.lift_snd, id_apply] at hsnd
    exact absurd hsnd (by decide)
  exact ⟨⟨l 1, l 0, hl_ne⟩⟩

/-- **Sharpness Witness in `ModuleCat ℤ`.** Coproducts and pullbacks do NOT commute in
`ModuleCat.{0} ℤ`: for the coordinate inclusions `inl, inr : ℤ ⟶ ℤ²` and diagonal
`diag : ℤ ⟶ ℤ²`, `(ℤ ⨿ ℤ) ×_{ℤ²} ℤ` is nontrivial whereas `(ℤ ×_{ℤ²} ℤ) ⨿ (ℤ ×_{ℤ²} ℤ)` is
`Subsingleton`, so the two objects are non-isomorphic and the comparison map is not an iso. -/
theorem exists_moduleCat_int_pullback_coprod_not_iso :
    ∃ (Z Z2 : ModuleCat.{0} ℤ) (inl inr diag : Z ⟶ Z2),
      Nontrivial Z ∧
      Nontrivial ↥(pullback (coprod.desc inl inr) diag) ∧
      Subsingleton ↥(pullback inl diag ⨿ pullback inr diag) ∧
      IsEmpty (pullback (coprod.desc inl inr) diag ≅ pullback inl diag ⨿ pullback inr diag) ∧
      ¬ IsIso (coprod.desc
        (pullback.map inl diag (coprod.desc inl inr) diag coprod.inl (𝟙 Z) (𝟙 Z2)
          (by simp) (by simp))
        (pullback.map inr diag (coprod.desc inl inr) diag coprod.inr (𝟙 Z) (𝟙 Z2)
          (by simp) (by simp))) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let Z2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)
  have hCoprod_zero : IsZero (pullback modIntInl modIntDiag ⨿ pullback modIntInr modIntDiag) :=
    (Limits.IsZero.iff_id_eq_zero _).mpr <| by
      apply coprod.hom_ext
      · exact modInt_pullback_inl_diag_isZero.eq_of_src _ _
      · exact modInt_pullback_inr_diag_isZero.eq_of_src _ _
  have hSub : Subsingleton ↥(pullback modIntInl modIntDiag ⨿ pullback modIntInr modIntDiag) :=
    modInt_subsingleton_of_isZero hCoprod_zero
  have hu : (coprod.inl + coprod.inr : Z ⟶ Z ⨿ Z) ≫ coprod.desc modIntInl modIntInr =
      modIntDiag := by
    rw [Preadditive.add_comp, coprod.inl_desc, coprod.inr_desc]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun n ↦ Prod.ext (add_zero n) (zero_add n)
  have hNt : Nontrivial ↥(pullback (coprod.desc modIntInl modIntInr) modIntDiag) :=
    modInt_pullback_sum_diag_nontrivial (coprod.desc modIntInl modIntInr)
      (coprod.inl + coprod.inr) hu
  have hEmpty : IsEmpty (pullback (coprod.desc modIntInl modIntInr) modIntDiag ≅
      pullback modIntInl modIntDiag ⨿ pullback modIntInr modIntDiag) :=
    ⟨fun e ↦ by
      obtain ⟨x, y, hxy⟩ := hNt
      have hxy' := congrArg e.inv (Subsingleton.elim (e.hom x) (e.hom y))
      change (e.hom ≫ e.inv) x = (e.hom ≫ e.inv) y at hxy'
      rw [e.hom_inv_id, id_apply, id_apply] at hxy'
      exact hxy hxy'⟩
  refine ⟨Z, Z2, modIntInl, modIntInr, modIntDiag, inferInstance, hNt, hSub, hEmpty, ?_⟩
  rintro ⟨⟨invMap, hhom, hinv⟩⟩
  exact hEmpty.false ({ hom := _, inv := invMap, hom_inv_id := hhom, inv_hom_id := hinv } :
    pullback modIntInl modIntDiag ⨿ pullback modIntInr modIntDiag ≅
      pullback (coprod.desc modIntInl modIntInr) modIntDiag).symm

/-- `ModuleCat.{0} ℤ` does NOT have universal `Bool`-indexed coproducts. -/
theorem not_hasUniversalCoproductsOfShape_moduleCat_int_bool :
    ¬ HasUniversalCoproductsOfShape (ModuleCat.{0} ℤ) Bool := by
  intro h
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let Z2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)
  let B : Bool → ModuleCat.{0} ℤ := fun _ ↦ Z
  let f : ∀ b, B b ⟶ Z2 := fun b ↦ if b then modIntInl else modIntInr
  let descMap := Sigma.desc fun b ↦
    pullback.map (f b) modIntDiag (Sigma.desc f) modIntDiag (Sigma.ι B b) (𝟙 Z) (𝟙 Z2)
      (by simp) (by rw [comp_id, id_comp])
  have hiso : IsIso descMap := isIso_sigmaDesc_pullbackMap f modIntDiag
  have hSig_zero : IsZero (∐ fun b ↦ pullback (f b) modIntDiag) :=
    (Limits.IsZero.iff_id_eq_zero _).mpr <| by
      apply Sigma.hom_ext
      rintro (_ | _)
      · exact modInt_pullback_inr_diag_isZero.eq_of_src _ _
      · exact modInt_pullback_inl_diag_isZero.eq_of_src _ _
  have hSub : Subsingleton ↥(pullback (Sigma.desc f) modIntDiag) :=
    modInt_subsingleton_of_isZero (hSig_zero.of_iso (asIso descMap).symm)
  have hu : (Sigma.ι B true + Sigma.ι B false : Z ⟶ ∐ B) ≫ Sigma.desc f = modIntDiag := by
    rw [Preadditive.add_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun n ↦ Prod.ext (add_zero n) (zero_add n)
  obtain ⟨x, y, hxy⟩ := modInt_pullback_sum_diag_nontrivial (Sigma.desc f) _ hu
  exact hxy (Subsingleton.elim x y)

/-- `ModuleCat.{0} ℤ` does NOT have `0`-small universal coproducts. -/
theorem not_hasUniversalCoproducts_moduleCat_int :
    ¬ HasUniversalCoproducts.{0} (ModuleCat.{0} ℤ) :=
  fun h ↦ not_hasUniversalCoproductsOfShape_moduleCat_int_bool (h Bool)

/-- `ModuleCat.{0} ℤ` is NOT finitary pre-extensive. -/
theorem not_finitaryPreExtensive_moduleCat_int :
    ¬ FinitaryPreExtensive (ModuleCat.{0} ℤ) :=
  fun _ ↦ not_hasUniversalCoproductsOfShape_moduleCat_int_bool inferInstance

end Witnesses

end CategoryTheory
