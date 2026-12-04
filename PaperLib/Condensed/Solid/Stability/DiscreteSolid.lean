module

public import PaperLib.Condensed.Solid.Stability.CategoricalClosure
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Topology.Category.Profinite.AsLimit
public import Mathlib.Topology.Category.Profinite.Extend
public import Mathlib.Topology.Category.Profinite.Nobeling.Induction

import Mathlib.Topology.DiscreteQuotient

/-!
# Solid Condensed Modules: Nöbeling Decomposition and Discrete Solidness

This module proves Scholze's product decomposition `R[X]^\solid ≅ ∏_I R_disc` for profinite
spaces `X` via Nöbeling's theorem (`LocallyConstant.freeOfProfinite`) and establishes that every
discrete condensed `R`-module, every solidified free profinite module `R[X]^\solid`, and every
small limit of discrete condensed `R`-modules is solid.

## Main results

* `Condensed.SolidStability.discreteRingMod` and `Condensed.SolidStability.discreteFinFree`:
  the discrete condensed `R`-module `R_disc` and finite free discrete functor.
* `Condensed.SolidStability.finFreeIsoDiscrete`: natural isomorphism identifying `R[S]` on a
  finite set `S` with the discrete condensed `R`-module `LocallyConstant(-, ULift S →₀ R)`.
* `Condensed.SolidStability.profiniteSolidIsoPiDiscrete`: Scholze's product decomposition
  `R[X]^\solid ≅ ∏_I R_disc` indexed by a Nöbeling basis of `LocallyConstant X ℤ`.
* `Condensed.SolidStability.isSolid_discrete_bridge` and
  `Condensed.SolidStability.isSolid_constantSheaf_discrete`: every discrete condensed `R`-module
  is solid.
* `Condensed.SolidStability.isSolid_profiniteSolid` and
  `Condensed.SolidStability.isSolid_cofilteredLimit_discrete`: every `R[X]^\solid` and every
  small (in particular cofiltered) limit of discrete condensed `R`-modules is solid.
-/

public section

universe u v w

open CategoryTheory Limits Opposite Condensed PaperLib.Condensed.AbExactness

namespace Condensed.SolidStability

noncomputable section

section DiscreteSolidness

variable (R : Type (u + 1)) [Ring R]

private def profiniteFreeHomEquiv' (X : Profinite.{u}) (A : CondensedMod.{u} R) :
    ((profiniteFree R).obj X ⟶ A) ≃ A.obj.obj ⟨profiniteToCompHaus.obj X⟩ :=
  freeCondensedModAdjunctionHomEquiv R (profiniteToCompHaus.obj X) A

private lemma profiniteFreeHomEquiv'_comp_right (X : Profinite.{u}) {A B : CondensedMod.{u} R}
    (f : (profiniteFree R).obj X ⟶ A) (φ : A ⟶ B) :
    profiniteFreeHomEquiv' R X B (f ≫ φ) =
      φ.hom.app ⟨profiniteToCompHaus.obj X⟩ (profiniteFreeHomEquiv' R X A f) :=
  freeCondensedModAdjunctionHomEquiv_comp_right R (profiniteToCompHaus.obj X) f φ

private lemma profiniteFreeHomEquiv'_comp_left {X Y : Profinite.{u}} (φ : X ⟶ Y)
    (A : CondensedMod.{u} R) (f : (profiniteFree R).obj Y ⟶ A) :
    profiniteFreeHomEquiv' R X A ((profiniteFree R).map φ ≫ f) =
      A.obj.map (profiniteToCompHaus.map φ).op (profiniteFreeHomEquiv' R Y A f) :=
  freeCondensedModAdjunctionHomEquiv_comp_left R (profiniteToCompHaus.map φ) A f

/-- The discrete condensed `R`-module associated to `R` itself (`LocallyConstant(-, R)`). -/
abbrev discreteRingMod : CondensedMod.{u} R :=
  (CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of.{u + 1} R R)

/-- The functor sending a finite set `S` to the discrete condensed `R`-module on the free
`R`-module `ULift S →₀ R`. -/
abbrev discreteFinFree : FintypeCat.{u} ⥤ CondensedMod.{u} R :=
  FintypeCat.incl ⋙ uliftFunctor.{u + 1, u} ⋙ ModuleCat.free R ⋙
    CondensedMod.LocallyConstant.functor R

private abbrev ptCompHaus : CompHaus.{u} := CompHaus.of PUnit.{u + 1}

private abbrev finProf (S : FintypeCat.{u}) : Profinite.{u} := FintypeCat.toProfinite.obj S

private abbrev finComp (S : FintypeCat.{u}) : CompHaus.{u} :=
  profiniteToCompHaus.obj (finProf S)

private abbrev piDisc (I : Type u) : CondensedMod.{u} R :=
  ∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod R

private abbrev piDiscProj {I : Type u} (i : I) : piDisc R I ⟶ discreteRingMod R :=
  Pi.π (fun _ : ULift.{u + 1} I ↦ discreteRingMod R) ⟨i⟩

private abbrev nobelingIdx (X : Profinite.{u}) :=
  Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)

private abbrev nobelingBasis (X : Profinite.{u}) :
    Module.Basis (nobelingIdx X) ℤ (LocallyConstant X ℤ) :=
  Module.Free.chooseBasis ℤ (LocallyConstant X ℤ)

private def lcEval {M : ModuleCat.{u + 1} R} {T : CompHaus.{u}}
    (x : ((CondensedMod.LocallyConstant.functor R).obj M).obj.obj ⟨T⟩) (t : T) : M :=
  let f : LocallyConstant T M := x
  f t

private lemma lcEval_ext {M : ModuleCat.{u + 1} R} {T : CompHaus.{u}}
    {x y : ((CondensedMod.LocallyConstant.functor R).obj M).obj.obj ⟨T⟩}
    (h : ∀ t : T, lcEval R x t = lcEval R y t) : x = y :=
  LocallyConstant.ext h

private def finPointHom (S : FintypeCat.{u}) (s : S) : ptCompHaus.{u} ⟶ finComp S :=
  CompHausLike.ofHom _ ⟨fun _ ↦ s, continuous_const⟩

private def finCofan (S : FintypeCat.{u}) : Cofan (fun _ : S ↦ ptCompHaus.{u}) :=
  Cofan.mk (finComp S) (fun s ↦ finPointHom S s)

private def finCofanIsColimit (S : FintypeCat.{u}) : IsColimit (finCofan S) :=
  Cofan.IsColimit.mk _
    (fun c ↦ CompHausLike.ofHom _ ⟨fun s ↦ c.inj s PUnit.unit, by
      have : DiscreteTopology (finComp S) := ⟨rfl⟩
      exact continuous_of_discreteTopology⟩)
    (fun _ _ ↦ by ext ⟨⟩; rfl)
    (fun c _ hm ↦ by
      ext s
      exact congr_arg (fun f : ptCompHaus.{u} ⟶ c.pt ↦ f PUnit.unit) (hm s))

private lemma section_ext_of_finPointHom (N : CondensedMod.{u} R) (S : FintypeCat.{u})
    {x y : N.obj.obj ⟨finComp S⟩}
    (h : ∀ s : S, N.obj.map (finPointHom S s).op x = N.obj.map (finPointHom S s).op y) :
    x = y := by
  let _ : Fintype S := Fintype.ofFinite S
  let eFin : Discrete (Fin (Fintype.card S)) ≌ (Discrete S)ᵒᵖ :=
    (Discrete.equivalence (Fintype.equivFin S).symm).trans (Discrete.opposite S).symm
  have : PreservesLimitsOfShape (Discrete S)ᵒᵖ N.obj := preservesLimitsOfShape_of_equiv eFin N.obj
  have hcN := isLimitOfPreserves N.obj (finCofanIsColimit S).op
  let lx : ModuleCat.of.{u + 1} R R ⟶ N.obj.obj ⟨finComp S⟩ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  let ly : ModuleCat.of.{u + 1} R R ⟶ N.obj.obj ⟨finComp S⟩ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)
  have hxy : lx = ly := hcN.hom_ext fun j ↦ by
    ext
    simpa [lx, ly, finCofan] using h j.unop.as
  simpa [lx, ly] using
    congr_arg (fun φ : ModuleCat.of.{u + 1} R R ⟶ N.obj.obj ⟨finComp S⟩ ↦ φ 1) hxy

private lemma lc_sum_apply {X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    {ι : Type*} (s : Finset ι) (f : ι → LocallyConstant X M) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

private lemma lcAdj_unit_eq (M : ModuleCat.{u + 1} R) :
    (CondensedMod.LocallyConstant.adjunction R).unit.app M =
      (CondensedMod.LocallyConstant.functorIsoDiscreteAux₁ R M).hom := by
  let adj := Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)
  let F := CondensedMod.LocallyConstant.functor R
  let U := Condensed.underlying (ModuleCat.{u + 1} R)
  let D := Condensed.discrete (ModuleCat.{u + 1} R)
  let aux₁ : M ⟶ U.obj (F.obj M) := (CondensedMod.LocallyConstant.functorIsoDiscreteAux₁ R M).hom
  have hdef : (CondensedMod.LocallyConstant.adjunction R).unit.app M =
      adj.unit.app M ≫ U.map (D.map aux₁ ≫ adj.counit.app (F.obj M)) := rfl
  have hnat : adj.unit.app M ≫ U.map (D.map aux₁) = aux₁ ≫ adj.unit.app (U.obj (F.obj M)) :=
    (adj.unit.naturality aux₁).symm
  rw [hdef, U.map_comp, ← Category.assoc, hnat, Category.assoc,
    adj.right_triangle_components (F.obj M), Category.comp_id]

private lemma lcAdj_id_apply (M : ModuleCat.{u + 1} R) (m : M) :
    (((CondensedMod.LocallyConstant.adjunction R).homEquiv M
      ((CondensedMod.LocallyConstant.functor R).obj M)) (𝟙 _)) m =
      LocallyConstant.const ptCompHaus.{u} m := by
  rw [Adjunction.homEquiv_unit]
  change ((Condensed.underlying (ModuleCat.{u + 1} R)).map
      (𝟙 ((CondensedMod.LocallyConstant.functor R).obj M)))
      (((CondensedMod.LocallyConstant.adjunction R).unit.app M) m) = _
  rw [CategoryTheory.Functor.map_id, lcAdj_unit_eq]
  rfl

/-- Canonical morphism from the free condensed `R`-module on a finite set `S` to the discrete
condensed `R`-module `LocallyConstant(-, ULift S →₀ R)`. -/
def finFreeToDiscrete (S : FintypeCat.{u}) :
    (finFree R).obj S ⟶ (discreteFinFree R).obj S :=
  have : DiscreteTopology (finComp S) := ⟨rfl⟩
  (profiniteFreeHomEquiv' R (finProf S) ((discreteFinFree R).obj S)).symm
    ⟨fun s ↦ ModuleCat.freeMk (ULift.up s), IsLocallyConstant.of_discrete _⟩

private lemma finFreeToDiscrete_sec (S : FintypeCat.{u}) :
    profiniteFreeHomEquiv' R (finProf S) ((discreteFinFree R).obj S) (finFreeToDiscrete R S) =
    ⟨fun s ↦ ModuleCat.freeMk (ULift.up s), by
      have : DiscreteTopology (finComp S) := ⟨rfl⟩
      exact IsLocallyConstant.of_discrete _⟩ :=
  (profiniteFreeHomEquiv' R (finProf S) _).apply_symm_apply _

/-- Canonical morphism from the discrete condensed `R`-module `LocallyConstant(-, ULift S →₀ R)`
to the free condensed `R`-module on a finite set `S`. -/
def discreteToFinFree (S : FintypeCat.{u}) :
    (discreteFinFree R).obj S ⟶ (finFree R).obj S :=
  let idSec := profiniteFreeHomEquiv' R (finProf S) ((finFree R).obj S) (𝟙 _)
  ((CondensedMod.LocallyConstant.adjunction R).homEquiv _ _).symm <|
    ModuleCat.freeDesc (↾fun s : ULift.{u + 1} S ↦
      ((finFree R).obj S).obj.map (finPointHom S s.down).op idSec)

/-- Natural isomorphism identifying the free condensed `R`-module on a finite set `S` with the
discrete condensed `R`-module `LocallyConstant(-, ULift S →₀ R)`. -/
def finFreeIsoDiscrete : finFree R ≅ discreteFinFree R :=
  NatIso.ofComponents
    (fun S ↦
      { hom := finFreeToDiscrete R S
        inv := discreteToFinFree R S
        hom_inv_id := by
          apply (profiniteFreeHomEquiv' R (finProf S) ((finFree R).obj S)).injective
          apply section_ext_of_finPointHom R ((finFree R).obj S) S
          intro s
          rw [profiniteFreeHomEquiv'_comp_right, ← CondensedMod.hom_naturality_apply R,
            finFreeToDiscrete_sec]
          have hconst :
              ((discreteFinFree R).obj S).obj.map (finPointHom S s).op
                (profiniteFreeHomEquiv' R (finProf S) ((discreteFinFree R).obj S)
                  (finFreeToDiscrete R S)) =
              LocallyConstant.const ptCompHaus.{u} (ModuleCat.freeMk (ULift.up s)) := by
            rw [finFreeToDiscrete_sec]
            exact lcEval_ext R fun ⟨⟩ ↦ rfl
          rw [← finFreeToDiscrete_sec, hconst]
          have hnat := Adjunction.homEquiv_naturality_right
            (CondensedMod.LocallyConstant.adjunction R) (𝟙 ((discreteFinFree R).obj S))
            (discreteToFinFree R S)
          have hact :
              (discreteToFinFree R S).hom.app ⟨ptCompHaus.{u}⟩
                (LocallyConstant.const ptCompHaus.{u} (ModuleCat.freeMk (ULift.up s))) =
              (((CondensedMod.LocallyConstant.adjunction R).homEquiv _ _)
                (discreteToFinFree R S)) (ModuleCat.freeMk (ULift.up s)) := by
            rw [← lcAdj_id_apply R ((ModuleCat.free R).obj (ULift.{u + 1} S))]
            have h1 := congr_arg (fun ψ ↦ ψ (ModuleCat.freeMk (ULift.up s))) hnat
            have hid : (𝟙 ((discreteFinFree R).obj S) ≫ discreteToFinFree R S) =
                discreteToFinFree R S := Category.id_comp _
            rw [hid] at h1
            exact h1.symm
          rw [hact]
          dsimp only [discreteToFinFree]
          rw [Equiv.apply_symm_apply]
          exact ModuleCat.freeDesc_apply _ (ULift.up s)
        inv_hom_id := by
          apply ((CondensedMod.LocallyConstant.adjunction R).homEquiv _ _).injective
          apply ModuleCat.free_hom_ext
          intro s
          rw [Adjunction.homEquiv_naturality_right]
          dsimp only [discreteToFinFree]
          rw [Equiv.apply_symm_apply]
          let idSec := profiniteFreeHomEquiv' R (finProf S) ((finFree R).obj S) (𝟙 _)
          let fDesc : ULift.{u + 1} S ⟶
              ((Condensed.underlying (ModuleCat.{u + 1} R)).obj ((finFree R).obj S)) :=
            ↾fun t : ULift.{u + 1} S ↦
              ((finFree R).obj S).obj.map (finPointHom S t.down).op idSec
          let g : (ModuleCat.free R).obj (ULift.{u + 1} S) ⟶
              (Condensed.underlying (ModuleCat.{u + 1} R)).obj ((finFree R).obj S) :=
            ModuleCat.freeDesc fDesc
          have hStep :
              ((finFreeToDiscrete R S).hom.app ⟨ptCompHaus.{u}⟩) (g (ModuleCat.freeMk s)) =
              (finFreeToDiscrete R S).hom.app ⟨ptCompHaus.{u}⟩
                (((finFree R).obj S).obj.map (finPointHom S s.down).op idSec) :=
            congr_arg ((finFreeToDiscrete R S).hom.app ⟨ptCompHaus.{u}⟩)
              (ModuleCat.freeDesc_apply fDesc s)
          have hLhs :
              (g ≫ (Condensed.underlying (ModuleCat.{u + 1} R)).map (finFreeToDiscrete R S))
                (ModuleCat.freeMk s) =
              ((finFreeToDiscrete R S).hom.app ⟨ptCompHaus.{u}⟩) (g (ModuleCat.freeMk s)) := rfl
          rw [hLhs, hStep, CondensedMod.hom_naturality_apply R,
            ← profiniteFreeHomEquiv'_comp_right, Category.id_comp, finFreeToDiscrete_sec]
          have hid :
              (((CondensedMod.LocallyConstant.adjunction R).homEquiv
                  ((ModuleCat.free R).obj (uliftFunctor.{u + 1, u}.obj (FintypeCat.incl.obj S)))
                  ((discreteFinFree R).obj S))
                (𝟙 ((discreteFinFree R).obj S))) (ModuleCat.freeMk s) =
              LocallyConstant.const ptCompHaus.{u} (ModuleCat.freeMk s) :=
            lcAdj_id_apply R
              ((ModuleCat.free R).obj (uliftFunctor.{u + 1, u}.obj (FintypeCat.incl.obj S)))
              (ModuleCat.freeMk s)
          exact (lcEval_ext (T := ptCompHaus.{u}) R fun ⟨⟩ ↦ rfl).trans hid.symm })
    (fun {S T} f ↦ by
      apply (profiniteFreeHomEquiv' R (finProf S) ((discreteFinFree R).obj T)).injective
      change profiniteFreeHomEquiv' R (finProf S) ((discreteFinFree R).obj T)
          ((profiniteFree R).map (FintypeCat.toProfinite.map f) ≫ finFreeToDiscrete R T) =
        profiniteFreeHomEquiv' R (finProf S) ((discreteFinFree R).obj T)
          (finFreeToDiscrete R S ≫ (discreteFinFree R).map f)
      rw [profiniteFreeHomEquiv'_comp_left, profiniteFreeHomEquiv'_comp_right,
        finFreeToDiscrete_sec, finFreeToDiscrete_sec]
      exact lcEval_ext R fun s ↦
        (ModuleCat.free_map_apply (uliftFunctor.{u + 1, u}.map (FintypeCat.incl.map f))
          (ULift.up s)).symm)

@[simp]
lemma finFreeIsoDiscrete_hom_app (S : FintypeCat.{u}) :
    (finFreeIsoDiscrete R).hom.app S = finFreeToDiscrete R S := by rfl

@[simp]
lemma finFreeIsoDiscrete_inv_app (S : FintypeCat.{u}) :
    (finFreeIsoDiscrete R).inv.app S = discreteToFinFree R S := by rfl

private def profiniteHomToFin {X : Profinite.{u}} (T : FintypeCat.{u})
    (f : X → finProf T) (hf : IsLocallyConstant f) : X ⟶ finProf T :=
  let _ : TopologicalSpace T := ⊥
  let _ : DiscreteTopology T := ⟨rfl⟩
  CompHausLike.ofHom (Y := finProf T) _ ⟨f, (IsLocallyConstant.iff_continuous _).mp hf⟩

private def spanSingletonMk (S : FintypeCat.{u}) (s : S) :
    ModuleCat.of.{u + 1} R R ⟶ (ModuleCat.free R).obj (ULift.{u + 1} S) :=
  ModuleCat.ofHom
    (LinearMap.toSpanSingleton R ((ModuleCat.free R).obj (ULift.{u + 1} S))
      (ModuleCat.freeMk (ULift.up s)))

private lemma spanSingletonMk_apply (S : FintypeCat.{u}) (s : S) :
    (spanSingletonMk R S s) (1 : R) = ModuleCat.freeMk (ULift.up s) := by
  change (LinearMap.toSpanSingleton R ((ModuleCat.free R).obj (ULift.{u + 1} S))
    (ModuleCat.freeMk (ULift.up s))) 1 = _
  simp

private def freeDescRing {α : Type (u + 1)} (f : α → R) :
    (ModuleCat.free R).obj α ⟶ ModuleCat.of.{u + 1} R R :=
  ModuleCat.freeDesc (R := R) (X := α) (M := ModuleCat.of.{u + 1} R R) (↾f)

private lemma freeDescRing_apply {α : Type (u + 1)} (f : α → R) (x : α) :
    (freeDescRing R f) (ModuleCat.freeMk x) = f x :=
  ModuleCat.freeDesc_apply (R := R) (X := α) (M := ModuleCat.of.{u + 1} R R) (↾f) x

private lemma lcFunctor_map_zero (M N : ModuleCat.{u + 1} R) :
    (CondensedMod.LocallyConstant.functor R).map (0 : M ⟶ N) = 0 := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext ⟨T⟩; ext x; exact LocallyConstant.ext fun _ ↦ rfl

private lemma lcFunctor_map_add {M N : ModuleCat.{u + 1} R} (f g : M ⟶ N) :
    (CondensedMod.LocallyConstant.functor R).map (f + g) =
      (CondensedMod.LocallyConstant.functor R).map f +
      (CondensedMod.LocallyConstant.functor R).map g := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext ⟨T⟩; ext x; exact LocallyConstant.ext fun _ ↦ rfl

private lemma lcFunctor_map_zsmul {M N : ModuleCat.{u + 1} R} (c : ℤ) (f : M ⟶ N) :
    (CondensedMod.LocallyConstant.functor R).map (c • f) =
      c • (CondensedMod.LocallyConstant.functor R).map f := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext ⟨T⟩; ext x; exact LocallyConstant.ext fun _ ↦ rfl

private def finFreeEvalInt (S : FintypeCat.{u}) (v : S → ℤ) :
    (finFree R).obj S ⟶ discreteRingMod R :=
  (finFreeIsoDiscrete R).hom.app S ≫
    (CondensedMod.LocallyConstant.functor R).map
      (freeDescRing R (fun s : ULift.{u + 1} S ↦ ((v s.down : ℤ) : R)))

private lemma finFreeEvalInt_naturality {S T : FintypeCat.{u}} (φ : S ⟶ T) (v : T → ℤ) :
    (finFree R).map φ ≫ finFreeEvalInt R T v = finFreeEvalInt R S (fun s ↦ v (φ s)) := by
  dsimp only [finFreeEvalInt]
  rw [← Category.assoc, (finFreeIsoDiscrete R).hom.naturality φ, Category.assoc]
  congr 1
  change (CondensedMod.LocallyConstant.functor R).map
      ((ModuleCat.free R).map (uliftFunctor.{u + 1, u}.map (FintypeCat.incl.map φ))) ≫
    (CondensedMod.LocallyConstant.functor R).map
      (freeDescRing R (fun t : ULift.{u + 1} T ↦ ((v t.down : ℤ) : R))) =
    (CondensedMod.LocallyConstant.functor R).map
      (freeDescRing R (fun t : ULift.{u + 1} S ↦ ((v (φ t.down) : ℤ) : R)))
  rw [← CategoryTheory.Functor.map_comp]
  congr 1
  apply ModuleCat.free_hom_ext
  intro s
  change freeDescRing R (fun t : ULift.{u + 1} T ↦ ((v t.down : ℤ) : R))
      ((ModuleCat.free R).map (uliftFunctor.{u + 1, u}.map (FintypeCat.incl.map φ))
        (ModuleCat.freeMk s)) =
    freeDescRing R (fun t : ULift.{u + 1} S ↦ ((v (φ t.down) : ℤ) : R)) (ModuleCat.freeMk s)
  rw [ModuleCat.free_map_apply, freeDescRing_apply, freeDescRing_apply]
  rfl

private lemma finFreeEvalInt_zero (S : FintypeCat.{u}) : finFreeEvalInt R S 0 = 0 := by
  dsimp only [finFreeEvalInt]
  have h0 : freeDescRing R (fun s : ULift.{u + 1} S ↦ (((0 : S → ℤ) s.down : ℤ) : R)) = 0 := by
    apply ModuleCat.free_hom_ext
    intro s
    rw [freeDescRing_apply]
    simp
  rw [h0, lcFunctor_map_zero, comp_zero]

private lemma finFreeEvalInt_add (S : FintypeCat.{u}) (v w : S → ℤ) :
    finFreeEvalInt R S (v + w) = finFreeEvalInt R S v + finFreeEvalInt R S w := by
  dsimp only [finFreeEvalInt]
  have h1 :
      freeDescRing R (fun s : ULift.{u + 1} S ↦ (((v + w) s.down : ℤ) : R)) =
      freeDescRing R (fun s : ULift.{u + 1} S ↦ ((v s.down : ℤ) : R)) +
      freeDescRing R (fun s : ULift.{u + 1} S ↦ ((w s.down : ℤ) : R)) := by
    apply ModuleCat.free_hom_ext
    intro s
    change freeDescRing R (fun s : ULift.{u + 1} S ↦ (((v s.down + w s.down : ℤ) : R)))
        (ModuleCat.freeMk s) =
      freeDescRing R (fun s : ULift.{u + 1} S ↦ ((v s.down : ℤ) : R)) (ModuleCat.freeMk s) +
      freeDescRing R (fun s : ULift.{u + 1} S ↦ ((w s.down : ℤ) : R)) (ModuleCat.freeMk s)
    rw [freeDescRing_apply, freeDescRing_apply, freeDescRing_apply, Int.cast_add]
  rw [h1, lcFunctor_map_add, Preadditive.comp_add]

private lemma finFreeEvalInt_zsmul (S : FintypeCat.{u}) (c : ℤ) (v : S → ℤ) :
    finFreeEvalInt R S (c • v) = c • finFreeEvalInt R S v := by
  dsimp only [finFreeEvalInt]
  have h1 :
      freeDescRing R (fun s : ULift.{u + 1} S ↦ (((c • v) s.down : ℤ) : R)) =
      c • freeDescRing R (fun s : ULift.{u + 1} S ↦ ((v s.down : ℤ) : R)) := by
    apply ModuleCat.free_hom_ext
    intro s
    change freeDescRing R (fun s : ULift.{u + 1} S ↦ (((c * v s.down : ℤ) : R)))
        (ModuleCat.freeMk s) =
      c • freeDescRing R (fun s : ULift.{u + 1} S ↦ ((v s.down : ℤ) : R)) (ModuleCat.freeMk s)
    rw [freeDescRing_apply, freeDescRing_apply, Int.cast_mul, zsmul_eq_mul]
  rw [h1, lcFunctor_map_zsmul, Preadditive.comp_zsmul]

private lemma finFreeEvalInt_sum {α : Type*} (t : Finset α) (S : FintypeCat.{u})
    (v : α → S → ℤ) :
    finFreeEvalInt R S (∑ a ∈ t, v a) = ∑ a ∈ t, finFreeEvalInt R S (v a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [finFreeEvalInt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, finFreeEvalInt_add, ih]

/-- Evaluation morphism `R[X]^\solid ⟶ discreteRingMod R` induced by a locally constant map
`f : LocallyConstant X ℤ` via its discrete quotient factorization. -/
def solidEvalLocallyConstant (X : Profinite.{u}) (f : LocallyConstant X ℤ) :
    (profiniteSolid R).obj X ⟶ discreteRingMod R :=
  let Q : DiscreteQuotient X := f.discreteQuotient
  let S : FintypeCat.{u} := FintypeCat.of Q
  (profiniteSolid R).map (X.asLimitCone.π.app Q) ≫
    (profiniteSolidCounit R).app S ≫ finFreeEvalInt R S f.lift

private lemma solidEvalLocallyConstant_eq_of_factor {X : Profinite.{u}}
    (f : LocallyConstant X ℤ) (S : FintypeCat.{u}) (φ : X ⟶ finProf S)
    (v : S → ℤ) (hv : ∀ x : X, v (φ x) = f x) :
    solidEvalLocallyConstant R X f =
      (profiniteSolid R).map φ ≫ (profiniteSolidCounit R).app S ≫ finFreeEvalInt R S v := by
  let Q : DiscreteQuotient X := f.discreteQuotient
  let S₀ : FintypeCat.{u} := FintypeCat.of Q
  let π₀ : X ⟶ finProf S₀ := X.asLimitCone.π.app Q
  let pairMap : X → finProf S₀ × finProf S := fun x ↦ (π₀ x, φ x)
  have hcont : Continuous pairMap :=
    Continuous.prodMk π₀.hom.hom.continuous φ.hom.hom.continuous
  let _ : Finite (Set.range pairMap) := Subtype.finite
  let T : FintypeCat.{u} := FintypeCat.of (Set.range pairMap)
  have hlcT : IsLocallyConstant (fun x : X ↦ (⟨pairMap x, ⟨x, rfl⟩⟩ : T)) := by
    let _ : TopologicalSpace S₀ := ⊥
    let _ : DiscreteTopology S₀ := ⟨rfl⟩
    let _ : TopologicalSpace S := ⊥
    let _ : DiscreteTopology S := ⟨rfl⟩
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro t
    convert hcont.isOpen_preimage {t.1} (isOpen_discrete _)
    ext x
    simp [Subtype.ext_iff]
  let ψ : X ⟶ finProf T := profiniteHomToFin T _ hlcT
  let p₁ : T ⟶ S₀ := FintypeCat.homMk (fun t ↦ t.1.1)
  let p₂ : T ⟶ S := FintypeCat.homMk (fun t ↦ t.1.2)
  have h1 : ψ ≫ FintypeCat.toProfinite.map p₁ = π₀ := by
    ext x
    rfl
  have h2 : ψ ≫ FintypeCat.toProfinite.map p₂ = φ := by
    ext x
    rfl
  have hEqV : (fun t : T ↦ f.lift (p₁ t)) = (fun t : T ↦ v (p₂ t)) := by
    funext ⟨_, x, rfl⟩
    change f.lift (Q.proj x) = v (φ x)
    rw [hv x]
    rfl
  change (profiniteSolid R).map π₀ ≫ (profiniteSolidCounit R).app S₀ ≫ finFreeEvalInt R S₀ f.lift =
    (profiniteSolid R).map φ ≫ (profiniteSolidCounit R).app S ≫ finFreeEvalInt R S v
  rw [← h1, ← h2, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  have hnat₁ := (profiniteSolidCounit R).naturality p₁
  have hnat₂ := (profiniteSolidCounit R).naturality p₂
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat₁ hnat₂
  rw [← Category.assoc ((profiniteSolid R).map (FintypeCat.toProfinite.map p₁)), hnat₁,
    Category.assoc]
  change (profiniteSolid R).map ψ ≫ (profiniteSolidCounit R).app T ≫
      (finFree R).map p₁ ≫ finFreeEvalInt R S₀ f.lift = _
  rw [finFreeEvalInt_naturality,
    ← Category.assoc ((profiniteSolid R).map (FintypeCat.toProfinite.map p₂)), hnat₂,
    Category.assoc]
  change _ = (profiniteSolid R).map ψ ≫ (profiniteSolidCounit R).app T ≫
      (finFree R).map p₂ ≫ finFreeEvalInt R S v
  rw [finFreeEvalInt_naturality, hEqV]

private lemma solidification_comp_solidEvalLocallyConstant (X : Profinite.{u})
    (f : LocallyConstant X ℤ) :
    (profiniteSolidification R).app X ≫ solidEvalLocallyConstant R X f =
      (profiniteFreeHomEquiv' R X (discreteRingMod R)).symm
        (⟨fun x : profiniteToCompHaus.obj X ↦ ((f x : ℤ) : R),
          f.isLocallyConstant.comp (Int.cast : ℤ → R)⟩ :
          LocallyConstant (profiniteToCompHaus.obj X) R) := by
  let Q : DiscreteQuotient X := f.discreteQuotient
  let S : FintypeCat.{u} := FintypeCat.of Q
  let π : X ⟶ finProf S := X.asLimitCone.π.app Q
  change (profiniteSolidification R).app X ≫
      ((profiniteSolid R).map π ≫ (profiniteSolidCounit R).app S ≫ finFreeEvalInt R S f.lift) = _
  rw [← Category.assoc, ← Category.assoc]
  have hnat := (profiniteSolidification R).naturality π
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  have hfac : (profiniteSolidification R).app (finProf S) ≫ (profiniteSolidCounit R).app S =
      𝟙 ((finFree R).obj S) :=
    Functor.liftOfIsRightKanExtension_fac_app _ _ _ _ S
  rw [← hnat, Category.assoc, Category.assoc, ← Category.assoc ((profiniteSolidification R).app _),
    hfac]
  have hid : (𝟙 ((finFree R).obj S) ≫ finFreeEvalInt R S f.lift) = finFreeEvalInt R S f.lift :=
    Category.id_comp _
  rw [hid]
  apply (profiniteFreeHomEquiv' R X (discreteRingMod R)).injective
  have hEq :
      (profiniteFreeHomEquiv' R X (discreteRingMod R))
        ((profiniteFree R).map π ≫ finFreeEvalInt R S f.lift) =
      (⟨fun x : profiniteToCompHaus.obj X ↦ ((f x : ℤ) : R),
        f.isLocallyConstant.comp (Int.cast : ℤ → R)⟩ :
        LocallyConstant (profiniteToCompHaus.obj X) R) := by
    rw [profiniteFreeHomEquiv'_comp_left]
    dsimp only [finFreeEvalInt]
    rw [profiniteFreeHomEquiv'_comp_right, finFreeIsoDiscrete_hom_app, finFreeToDiscrete_sec]
    exact lcEval_ext R fun x ↦ by
      change freeDescRing R (fun s : ULift.{u + 1} S ↦ ((f.lift s.down : ℤ) : R))
          (ModuleCat.freeMk (ULift.up (π x))) = (f x : R)
      rw [freeDescRing_apply]
      rfl
  exact hEq.trans ((profiniteFreeHomEquiv' R X (discreteRingMod R)).apply_symm_apply _).symm

private def piDiscreteToFinFree {I : Type u} (S : FintypeCat.{u}) (c : S → (I →₀ ℤ)) :
    piDisc R I ⟶ (finFree R).obj S :=
  let _ : Fintype S := Fintype.ofFinite S
  (∑ s : S,
    (∑ i ∈ (c s).support, (c s i) • piDiscProj R i) ≫
      (CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R S s)) ≫
    (finFreeIsoDiscrete R).inv.app S

private lemma piDiscreteToFinFree_comp_eval {I : Type u} (S : FintypeCat.{u})
    (c : S → (I →₀ ℤ)) (v : S → ℤ) :
    let _ : Fintype S := Fintype.ofFinite S
    piDiscreteToFinFree R S c ≫ finFreeEvalInt R S v =
      ∑ s : S, ∑ i ∈ (c s).support, (v s * c s i) • piDiscProj R i := by
  let _ : Fintype S := Fintype.ofFinite S
  dsimp only [piDiscreteToFinFree, finFreeEvalInt]
  rw [Category.assoc, ← Category.assoc ((finFreeIsoDiscrete R).inv.app S),
    Iso.inv_hom_id_app, Category.id_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
  have hcomp :
      spanSingletonMk R S s ≫
        freeDescRing R (fun t : ULift.{u + 1} S ↦ ((v t.down : ℤ) : R)) =
      (v s) • 𝟙 (ModuleCat.of.{u + 1} R R) := by
    refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
    rw [ModuleCat.comp_apply]
    have hid : ((v s) • 𝟙 (ModuleCat.of.{u + 1} R R)) (1 : R) = (v s : ℤ) • (1 : R) := rfl
    rw [spanSingletonMk_apply, hid, freeDescRing_apply]
    simp [zsmul_eq_mul]
  have hmap :
      (CondensedMod.LocallyConstant.functor R).map
        (spanSingletonMk R S s ≫
          freeDescRing R (fun t : ULift.{u + 1} S ↦ ((v t.down : ℤ) : R))) =
      (v s) • 𝟙 ((CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of.{u + 1} R R)) := by
    rw [hcomp]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext ⟨T⟩
    ext f
    apply lcEval_ext R
    intro t
    change (((v s) • 𝟙 (ModuleCat.of.{u + 1} R R)) (lcEval R f t)) =
      lcEval R (v s • f) t
    rfl
  rw [hmap, Preadditive.comp_zsmul, Category.comp_id, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _

private def fiberChar (X : Profinite.{u}) (S : FintypeCat.{u})
    (φ : X ⟶ finProf S) (s : S) : LocallyConstant X ℤ := by
  classical
  exact ⟨fun x ↦ if φ x = s then (1 : ℤ) else 0, by
    have : DiscreteTopology (finProf S) := ⟨rfl⟩
    exact ((IsLocallyConstant.iff_continuous _).mpr φ.hom.hom.continuous).comp
      (fun t : finProf S ↦ if t = s then (1 : ℤ) else 0)⟩

private def profiniteSolidToPi (X : Profinite.{u}) :
    (profiniteSolid R).obj X ⟶ piDisc R (nobelingIdx X) :=
  Pi.lift fun i ↦ solidEvalLocallyConstant R X (nobelingBasis X i.down)

private def piToProfiniteSolidCone (X : Profinite.{u}) :
    Cone (StructuredArrow.proj X FintypeCat.toProfinite ⋙ finFree R) where
  pt := piDisc R (nobelingIdx X)
  π :=
    { app := fun j ↦
        piDiscreteToFinFree R j.right
          (fun s ↦ (nobelingBasis X).repr (fiberChar X j.right j.hom s))
      naturality := fun {j k} u ↦ by
        classical
        let b := nobelingBasis X
        let _ : Fintype j.right := Fintype.ofFinite j.right
        let _ : Fintype k.right := Fintype.ofFinite k.right
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
          Functor.comp_map, StructuredArrow.proj_obj, StructuredArrow.proj_map]
        rw [Category.id_comp, ← cancel_mono ((finFreeIsoDiscrete R).hom.app k.right)]
        change (∑ s : k.right,
            (∑ i ∈ (b.repr (fiberChar X k.right k.hom s)).support,
              (b.repr (fiberChar X k.right k.hom s) i) • piDiscProj R i) ≫
            (CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R k.right s)) ≫
            ((finFreeIsoDiscrete R).inv.app k.right ≫ (finFreeIsoDiscrete R).hom.app k.right) =
          (∑ s : j.right,
            (∑ i ∈ (b.repr (fiberChar X j.right j.hom s)).support,
              (b.repr (fiberChar X j.right j.hom s) i) • piDiscProj R i) ≫
            (CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R j.right s)) ≫
            ((finFreeIsoDiscrete R).inv.app j.right ≫ (finFree R).map u.right ≫
              (finFreeIsoDiscrete R).hom.app k.right)
        rw [Iso.inv_hom_id_app]
        have hidk : (∑ s : k.right,
            (∑ i ∈ (b.repr (fiberChar X k.right k.hom s)).support,
              (b.repr (fiberChar X k.right k.hom s) i) • piDiscProj R i) ≫
            (CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R k.right s)) ≫
            𝟙 ((discreteFinFree R).obj k.right) =
          ∑ s : k.right,
            (∑ i ∈ (b.repr (fiberChar X k.right k.hom s)).support,
              (b.repr (fiberChar X k.right k.hom s) i) • piDiscProj R i) ≫
            (CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R k.right s) :=
          Category.comp_id _
        rw [hidk]
        have hinv : (finFreeIsoDiscrete R).inv.app j.right ≫
            (finFree R).map u.right ≫ (finFreeIsoDiscrete R).hom.app k.right =
            (discreteFinFree R).map u.right := by
          rw [← Category.assoc, ← (finFreeIsoDiscrete R).inv.naturality u.right, Category.assoc,
            Iso.inv_hom_id_app, Category.comp_id]
        rw [hinv, Preadditive.sum_comp]
        have hstep (s : j.right) :
            ((CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R j.right s) ≫
              (discreteFinFree R).map u.right) =
            (CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R k.right (u.right s))
              := by
          change (CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R j.right s) ≫
              (CondensedMod.LocallyConstant.functor R).map ((ModuleCat.free R).map
                (uliftFunctor.{u + 1, u}.map (FintypeCat.incl.map u.right))) = _
          rw [← CategoryTheory.Functor.map_comp]
          congr 1
          refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
          rw [ModuleCat.comp_apply]
          rw [spanSingletonMk_apply, spanSingletonMk_apply]
          exact ModuleCat.free_map_apply (uliftFunctor.{u + 1, u}.map (FintypeCat.incl.map u.right))
            (ULift.up s)
        conv_rhs => arg 2; ext s; rw [Category.assoc, hstep s]
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun s : j.right ↦ u.right s) (t := (Finset.univ : Finset k.right))
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hfacT :
            (∑ s ∈ Finset.univ.filter (fun s : j.right ↦ u.right s = t),
              (∑ i ∈ (b.repr (fiberChar X j.right j.hom s)).support,
                (b.repr (fiberChar X j.right j.hom s) i) • piDiscProj R i) ≫
                (CondensedMod.LocallyConstant.functor R).map
                  (spanSingletonMk R k.right (u.right s))) =
            (∑ s ∈ Finset.univ.filter (fun s : j.right ↦ u.right s = t),
              ∑ i ∈ (b.repr (fiberChar X j.right j.hom s)).support,
                (b.repr (fiberChar X j.right j.hom s) i) • piDiscProj R i) ≫
              (CondensedMod.LocallyConstant.functor R).map (spanSingletonMk R k.right t) := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
        rw [hfacT]
        congr 1
        have hfib : fiberChar X k.right k.hom t =
            ∑ s ∈ Finset.univ.filter (fun s : j.right ↦ u.right s =
              t), fiberChar X j.right j.hom s := by
          ext x
          have hu : u.right (j.hom x) = k.hom x :=
            congr_arg (fun g : X ⟶ finProf k.right ↦ g x) (StructuredArrow.w u)
          rw [lc_sum_apply]
          let y : j.right := j.hom x
          let P : j.right → Prop := fun s ↦ (u.right s : k.right) = t
          have hlhs : fiberChar X k.right k.hom t x = if (u.right y : k.right) = t then 1 else 0 :=
            by change (if (k.hom x : k.right) = t then (1 : ℤ) else 0) = _; rw [← hu]; rfl
          have hrhs : (∑ s ∈ Finset.univ.filter (fun s : j.right ↦ u.right s = t),
              fiberChar X j.right j.hom s x) =
              ∑ s ∈ Finset.univ.filter P, if y = s then (1 : ℤ) else 0 := rfl
          rw [hlhs, hrhs]
          by_cases hxt : P y
          · have hif : (if (u.right y : k.right) = t then (1 : ℤ) else 0) = 1 :=
              ite_eq_left_iff.mpr fun h ↦ absurd hxt h
            rw [hif, Finset.sum_eq_single y]
            · simp
            · intro s _ hs; simp [hs.symm]
            · intro hx; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxt⟩) hx
          · have hif : (if (u.right y : k.right) = t then (1 : ℤ) else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h hxt
            rw [hif, Finset.sum_eq_zero]
            intro s hs
            have hne : y ≠ s := fun h ↦ hxt (h ▸ (Finset.mem_filter.mp hs).2)
            simp [hne]
        have hrepr : b.repr (fiberChar X k.right k.hom t) =
            ∑ s ∈ Finset.univ.filter (fun s : j.right ↦ u.right s = t),
              b.repr (fiberChar X j.right j.hom s) := by rw [hfib, map_sum]
        let U : Finset (nobelingIdx X) := (b.repr (fiberChar X k.right k.hom t)).support ∪
          (Finset.univ.filter (fun s : j.right ↦ u.right s = t)).biUnion
            (fun s ↦ (b.repr (fiberChar X j.right j.hom s)).support)
        rw [Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, zero_zsmul])]
        · symm
          calc
            _ = ∑ s ∈ Finset.univ.filter (fun s : j.right ↦ u.right s = t),
                  ∑ i ∈ U, (b.repr (fiberChar X j.right j.hom s) i) • piDiscProj R i :=
              Finset.sum_congr rfl fun s hs ↦ by
                refine Finset.sum_subset (Finset.Subset.trans ?_ Finset.subset_union_right)
                  (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_zsmul])
                exact Finset.subset_biUnion_of_mem
                  (fun s' ↦ (b.repr (fiberChar X j.right j.hom s')).support) hs
            _ = ∑ i ∈ U, ∑ s ∈ Finset.univ.filter (fun s : j.right ↦ u.right s = t),
                  (b.repr (fiberChar X j.right j.hom s) i) • piDiscProj R i := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_smul, hrepr]
              simp }

private def piToProfiniteSolid (X : Profinite.{u}) :
    piDisc R (nobelingIdx X) ⟶ (profiniteSolid R).obj X :=
  (profiniteSolidIsPointwiseRightKanExtension R X).lift (piToProfiniteSolidCone R X)

private lemma discreteFinFree_hom_ext {Y : CondensedMod.{u} R} (S : FintypeCat.{u})
    [DecidableEq S] {f g : Y ⟶ (finFree R).obj S}
    (h : ∀ s : S,
      f ≫ finFreeEvalInt R S (fun t ↦ if t = s then 1 else 0) =
      g ≫ finFreeEvalInt R S (fun t ↦ if t = s then 1 else 0)) :
    f = g := by
  rw [← cancel_mono ((finFreeIsoDiscrete R).hom.app S), hom_ext_iff_stonean]
  intro T
  ext a
  apply lcEval_ext R
  intro x
  let evS (u : Y ⟶ (finFree R).obj S) : ULift.{u + 1} S →₀ R :=
    lcEval R (((u ≫ (finFreeIsoDiscrete R).hom.app S).hom.app ⟨T.compHaus⟩) a) x
  change evS f = evS g
  ext ⟨s⟩
  have h1 := congr_arg
    (fun ψ : Y ⟶ discreteRingMod R ↦ lcEval R (ψ.hom.app ⟨T.compHaus⟩ a) x) (h s)
  have hev (u : Y ⟶ (finFree R).obj S) :
      lcEval R ((u ≫ finFreeEvalInt R S (fun t ↦ if t =
        s then 1 else 0)).hom.app ⟨T.compHaus⟩ a) x =
        evS u (ULift.up s) := by
    dsimp only [finFreeEvalInt, evS]
    rw [← Category.assoc]
    let v : ULift.{u + 1} S →₀ R :=
      lcEval R (((u ≫ (finFreeIsoDiscrete R).hom.app S).hom.app ⟨T.compHaus⟩) a) x
    have hval :
        lcEval R
          ((((u ≫ (finFreeIsoDiscrete R).hom.app S) ≫
            (CondensedMod.LocallyConstant.functor R).map
              (freeDescRing R (fun t : ULift.{u + 1} S ↦
                (((if t.down = s then (1 : ℤ) else 0) : ℤ) : R)))).hom.app ⟨T.compHaus⟩) a) x =
        Finsupp.lift (ModuleCat.of.{u + 1} R R) R (ULift.{u + 1} S)
          (fun t : ULift.{u + 1} S ↦ (((if t.down = s then (1 : ℤ) else 0) : ℤ) : R)) v := rfl
    rw [hval, Finsupp.lift_apply, Finsupp.sum, Finset.sum_eq_single (ULift.up s)]
    · simp only [↓reduceIte, Int.cast_one, smul_eq_mul, mul_one]
      rfl
    · intro t _ ht
      have hne : t.down ≠ s := fun h' ↦ ht (by cases t; cases h'; rfl)
      simp [hne]
    · intro hns
      rw [Finsupp.notMem_support_iff.mp hns]
      simp only [smul_eq_mul, zero_mul]
  rw [hev f, hev g] at h1
  exact h1

private lemma profiniteSolidToPi_comp_inv (X : Profinite.{u}) :
    profiniteSolidToPi R X ≫ piToProfiniteSolid R X = 𝟙 ((profiniteSolid R).obj X) := by
  classical
  let b := nobelingBasis X
  refine (profiniteSolidIsPointwiseRightKanExtension R X).hom_ext fun j ↦ ?_
  dsimp only [piToProfiniteSolid]
  have hfacK := (profiniteSolidIsPointwiseRightKanExtension R X).fac (piToProfiniteSolidCone R X) j
  change piToProfiniteSolid R X ≫
      ((profiniteSolid R).map j.hom ≫ (profiniteSolidCounit R).app j.right) =
    piDiscreteToFinFree R j.right (fun s ↦ b.repr (fiberChar X j.right j.hom s)) at hfacK
  change (profiniteSolidToPi R X ≫ piToProfiniteSolid R X) ≫
      ((profiniteSolid R).map j.hom ≫ (profiniteSolidCounit R).app j.right) =
    𝟙 ((profiniteSolid R).obj X) ≫
      ((profiniteSolid R).map j.hom ≫ (profiniteSolidCounit R).app j.right)
  rw [Category.assoc, hfacK, Category.id_comp]
  let S := j.right
  let _ : Fintype S := Fintype.ofFinite S
  let φ := j.hom
  apply discreteFinFree_hom_ext R S
  intro s
  let δs : S → ℤ := fun t ↦ if t = s then 1 else 0
  change profiniteSolidToPi R X ≫
      piDiscreteToFinFree R S (fun t ↦ b.repr (fiberChar X S φ t)) ≫ finFreeEvalInt R S δs =
    ((profiniteSolid R).map φ ≫ (profiniteSolidCounit R).app S) ≫ finFreeEvalInt R S δs
  rw [piDiscreteToFinFree_comp_eval, Preadditive.comp_sum, Category.assoc]
  have hsumL :
      (∑ t : S, profiniteSolidToPi R X ≫ ∑ i ∈ (b.repr (fiberChar X S φ t)).support,
        (δs t * b.repr (fiberChar X S φ t) i) • piDiscProj R i) =
      ∑ i ∈ (b.repr (fiberChar X S φ s)).support,
        (b.repr (fiberChar X S φ s) i) • solidEvalLocallyConstant R X (b i) := by
    rw [Finset.sum_eq_single s]
    · rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpi : profiniteSolidToPi R X ≫ piDiscProj R i = solidEvalLocallyConstant R X (b i) :=
        limit.lift_π _ (Discrete.mk (ULift.up i))
      simp [δs, hpi]
    · intro t _ hts; simp [δs, hts]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [hsumL,
    (solidEvalLocallyConstant_eq_of_factor R (fiberChar X S φ s) S φ δs (fun _ ↦ rfl)).symm]
  let supp := (b.repr (fiberChar X S φ s)).support
  let Qs : supp → DiscreteQuotient X := fun i ↦ (b i.1).discreteQuotient
  let prodMap : X → finProf S × (∀ i : supp, Qs i) := fun x ↦ (φ x, fun i ↦ (Qs i).proj x)
  have hcontP : Continuous prodMap := Continuous.prodMk φ.hom.hom.continuous
    (continuous_pi fun i ↦ IsLocallyConstant.continuous (Qs i).proj_isLocallyConstant)
  let _ : Finite (∀ i : supp, Qs i) := Pi.finite
  let _ : Finite (Set.range prodMap) := Subtype.finite
  let T : FintypeCat.{u} := FintypeCat.of (Set.range prodMap)
  have hlcT : IsLocallyConstant (fun x : X ↦ (⟨prodMap x, ⟨x, rfl⟩⟩ : T)) := by
    let _ : TopologicalSpace S := ⊥
    let _ : DiscreteTopology S := ⟨rfl⟩
    have : DiscreteTopology (∀ i : supp, Qs i) := inferInstance
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro t
    convert hcontP.isOpen_preimage {t.1} (isOpen_discrete _)
    ext x
    simp [Subtype.ext_iff]
  let ψ : X ⟶ finProf T := profiniteHomToFin T _ hlcT
  have hbi (i : supp) :
      solidEvalLocallyConstant R X (b i.1) =
        (profiniteSolid R).map ψ ≫ (profiniteSolidCounit R).app T ≫
          finFreeEvalInt R T (fun t ↦ (b i.1).lift (t.1.2 i)) :=
    solidEvalLocallyConstant_eq_of_factor R (b i.1) T ψ (fun t ↦ (b i.1).lift (t.1.2 i))
      fun x ↦ by
        change (b i.1).lift ((Qs i).proj x) = (b i.1) x
        rfl
  rw [solidEvalLocallyConstant_eq_of_factor R (fiberChar X S φ s) T ψ (fun t ↦ δs t.1.1)
    (fun _ ↦ rfl)]
  have hEqL :
      (∑ i ∈ supp, (b.repr (fiberChar X S φ s) i) • solidEvalLocallyConstant R X (b i)) =
      (profiniteSolid R).map ψ ≫ (profiniteSolidCounit R).app T ≫
        finFreeEvalInt R T (∑ i ∈ supp.attach,
          (b.repr (fiberChar X S φ s) i.1) • (fun t : T ↦ (b i.1).lift (t.1.2 i))) := by
    rw [finFreeEvalInt_sum, Preadditive.comp_sum, Preadditive.comp_sum, ← Finset.sum_attach supp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finFreeEvalInt_zsmul, Preadditive.comp_zsmul, Preadditive.comp_zsmul, hbi i]
  rw [hEqL]
  congr 2
  apply congr_arg (finFreeEvalInt R T)
  funext ⟨_, x, rfl⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_eq :
      (∑ i ∈ supp.attach, b.repr (fiberChar X S φ s) i.1 * (b i.1).lift ((Qs i).proj x)) =
      (∑ i ∈ supp, b.repr (fiberChar X S φ s) i * (b i) x) := by
    rw [← Finset.sum_attach supp]
    rfl
  rw [hsum_eq]
  have hlin : (∑ i ∈ supp, (b.repr (fiberChar X S φ s) i) • b i) x =
      (fiberChar X S φ s) x := by
    have hlc := congr_arg (fun g : LocallyConstant X ℤ ↦ g x)
      (b.linearCombination_repr (fiberChar X S φ s))
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc
    exact hlc
  have hrhs : (fiberChar X S φ s) x = δs (φ x) := rfl
  change (∑ i ∈ supp, (b.repr (fiberChar X S φ s) i) * (b i) x) = δs (φ x)
  rw [← hrhs, ← hlin, lc_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((b.repr (fiberChar X S φ s) i • b i) x) = b.repr (fiberChar X S φ s) i * (b i) x
  rw [LocallyConstant.coe_smul, Pi.smul_apply, zsmul_eq_mul]
  rfl

private lemma piToProfiniteSolid_comp_hom (X : Profinite.{u}) :
    piToProfiniteSolid R X ≫ profiniteSolidToPi R X = 𝟙 _ := by
  classical
  let b := nobelingBasis X
  refine Limits.limit.hom_ext fun i' ↦ ?_
  cases i' with
  | mk i =>
  cases i with
  | up i =>
  change (piToProfiniteSolid R X ≫ profiniteSolidToPi R X) ≫ piDiscProj R i = 𝟙 _ ≫ piDiscProj R i
  rw [Category.assoc, Category.id_comp]
  have hpi : profiniteSolidToPi R X ≫ piDiscProj R i = solidEvalLocallyConstant R X (b i) :=
    limit.lift_π _ (Discrete.mk (ULift.up i))
  rw [hpi]
  let Q : DiscreteQuotient X := (b i).discreteQuotient
  let S : FintypeCat.{u} := FintypeCat.of Q
  let _ : Fintype S := Fintype.ofFinite S
  let π : X ⟶ finProf S := X.asLimitCone.π.app Q
  let j : StructuredArrow X FintypeCat.toProfinite := StructuredArrow.mk π
  change piToProfiniteSolid R X ≫ ((profiniteSolid R).map j.hom ≫
      (profiniteSolidCounit R).app j.right) ≫ finFreeEvalInt R S (b i).lift = piDiscProj R i
  rw [← Category.assoc (piToProfiniteSolid R X)]
  have hfac := (profiniteSolidIsPointwiseRightKanExtension R X).fac (piToProfiniteSolidCone R X) j
  change piToProfiniteSolid R X ≫
      ((profiniteSolid R).map j.hom ≫ (profiniteSolidCounit R).app j.right) =
    piDiscreteToFinFree R S (fun s ↦ b.repr (fiberChar X S π s)) at hfac
  rw [hfac, piDiscreteToFinFree_comp_eval]
  let U : Finset (nobelingIdx X) := insert i (Finset.univ.biUnion fun s : S ↦
    (b.repr (fiberChar X S π s)).support)
  have hrew :
      (∑ s : S, ∑ k ∈ (b.repr (fiberChar X S π s)).support,
        ((b i).lift s * b.repr (fiberChar X S π s) k) • piDiscProj R k) =
      ∑ k ∈ U, (∑ s : S, (b i).lift s * b.repr (fiberChar X S π s) k) • piDiscProj R k := by
    calc
      _ = ∑ s : S, ∑ k ∈ U, ((b i).lift s * b.repr (fiberChar X S π s) k) • piDiscProj R k :=
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_subset
          ((Finset.subset_biUnion_of_mem _ (Finset.mem_univ s)).trans (Finset.subset_insert i _))
          fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, mul_zero, zero_zsmul]
      _ = ∑ k ∈ U, ∑ s : S, ((b i).lift s * b.repr (fiberChar X S π s) k) • piDiscProj R k :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_smul]
  rw [hrew]
  have hbi_eq : b i = ∑ s ∈ (Finset.univ : Finset S), (b i).lift s • fiberChar X S π s := by
    apply LocallyConstant.ext
    intro x
    let y : S := π x
    have hgen : ∀ t : Finset S,
        (∑ s ∈ t, (b i).lift s • fiberChar X S π s) x =
        if y ∈ t then (b i) x else 0 := fun t ↦ by
      induction t using Finset.induction_on with
      | empty =>
        change (0 : ℤ) = if y ∈ (∅ : Finset S) then (b i) x else 0
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_empty y)).symm
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, LocallyConstant.add_apply, LocallyConstant.smul_apply,
          smul_eq_mul, ih]
        by_cases hay : y = a
        · have hfa : fiberChar X S π a x = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hay h
          have hba : (b i).lift a = (b i) x := congrArg (b i).lift hay.symm
          have hna : (if y ∈ s then (b i) x else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (ha (hay ▸ h))
          have hins : (if y ∈ insert a s then (b i) x else 0) = (b i) x :=
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert.mpr (Or.inl hay)) h
          rw [hfa, hba, mul_one, hna, add_zero, hins]
        · have hfa : fiberChar X S π a x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hay
          rw [hfa, mul_zero, zero_add]
          by_cases hys : y ∈ s
          · have h1 : (if y ∈ s then (b i) x else 0) = (b i) x :=
              ite_eq_left_iff.mpr fun h ↦ absurd hys h
            have h2 : (if y ∈ insert a s then (b i) x else 0) = (b i) x :=
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_of_mem hys) h
            rw [h1, h2]
          · have h1 : (if y ∈ s then (b i) x else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h hys
            have h2 : (if y ∈ insert a s then (b i) x else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_insert.mp h).elim hay hys)
            rw [h1, h2]
    exact ((hgen (Finset.univ : Finset S)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ y) h)).symm
  have hcoeff (k : nobelingIdx X) :
      (∑ s : S, (b i).lift s * b.repr (fiberChar X S π s) k) = if k = i then (1 : ℤ) else 0 := by
    have h1 := congr_arg (fun f : nobelingIdx X →₀ ℤ ↦ f k) (congr_arg b.repr hbi_eq)
    rw [b.repr_self, Finsupp.single_apply, map_sum] at h1
    change (if i = k then (1 : ℤ) else 0) =
      (Finsupp.applyAddHom k : (nobelingIdx X →₀ ℤ) →+ ℤ)
        (∑ s ∈ (Finset.univ : Finset S), b.repr ((b i).lift s • fiberChar X S π s)) at h1
    rw [map_sum] at h1
    simp only [Finsupp.applyAddHom_apply, map_zsmul, smul_eq_mul] at h1
    have hif : (if i = k then (1 : ℤ) else 0) = if k = i then (1 : ℤ) else 0 := by
      by_cases hki : k = i
      · subst hki; simp
      · have hik : i ≠ k := fun h ↦ hki h.symm
        simp [hki, hik]
    exact h1.symm.trans hif
  rw [Finset.sum_eq_single i]
  · simp [hcoeff i]
  · intro k _ hki; simp [hcoeff k, hki]
  · intro hi; exact absurd (Finset.mem_insert_self i _) hi

/-- **Scholze's product decomposition** (`R[X]^\solid ≅ ∏_I R_disc`) for every profinite space `X`
and ring `R`, where `I` is a Nöbeling basis index of `LocallyConstant X ℤ`. -/
def profiniteSolidIsoPiDiscrete (X : Profinite.{u}) :
    (profiniteSolid R).obj X ≅
      ∏ᶜ (fun _ : ULift.{u + 1} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)) ↦
        discreteRingMod R) where
  hom := profiniteSolidToPi R X
  inv := piToProfiniteSolid R X
  hom_inv_id := profiniteSolidToPi_comp_inv R X
  inv_hom_id := piToProfiniteSolid_comp_hom R X

@[simp]
lemma profiniteSolidIsoPiDiscrete_pi (X : Profinite.{u})
    (i : Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)) :
    (profiniteSolidIsoPiDiscrete R X).hom ≫
      Pi.π (fun _ : ULift.{u + 1} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)) ↦
        discreteRingMod R) ⟨i⟩ =
      solidEvalLocallyConstant R X (Module.Free.chooseBasis ℤ (LocallyConstant X ℤ) i) :=
  limit.lift_π _ (Discrete.mk (ULift.up i))

private lemma locallyConstant_boolPi_factors_finset {I : Type u} {M : Type*}
    (f : LocallyConstant (I → Bool) M) :
    ∃ F : Finset I, ∀ t t' : I → Bool, (∀ i ∈ F, t' i = t i) → f t' = f t := by
  classical
  have hloc (t : I → Bool) : ∃ s : Finset I,
      ∀ t' : I → Bool, (∀ i ∈ s, t' i = t i) → f t' = f t := by
    have hopen : IsOpen (f ⁻¹' {f t}) := f.isLocallyConstant.isOpen_fiber (f t)
    rw [isOpen_pi_iff] at hopen
    obtain ⟨s, u, hu, hsub⟩ := hopen t rfl
    exact ⟨s, fun t' ht' ↦ hsub fun i hi ↦ by rw [ht' i hi]; exact (hu i hi).2⟩
  choose s hs using hloc
  let U : (I → Bool) → Set (I → Bool) := fun t ↦ {t' | ∀ i ∈ s t, t' i = t i}
  have hUopen (t : I → Bool) : IsOpen (U t) := by
    have hEq : U t = Set.pi (↑(s t)) (fun i ↦ {t i}) := by ext t'; simp [U]
    rw [hEq]
    exact isOpen_set_pi (s t).finite_toSet (fun _ _ ↦ isOpen_discrete _)
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover U hUopen fun t _ ↦
    Set.mem_iUnion.mpr ⟨t, fun _ _ ↦ rfl⟩
  refine ⟨K.biUnion s, fun t t' htt' ↦ ?_⟩
  obtain ⟨r, hrK, htr⟩ := Set.mem_iUnion₂.mp (hK (Set.mem_univ t))
  exact (hs r t' fun i hi ↦ (htt' i (Finset.mem_biUnion.mpr ⟨r, hrK, hi⟩)).trans (htr i hi)).trans
    (hs r t htr).symm

private def piRingModCone {I : Type u} (T : CompHaus.{u})
    (g : I → (discreteRingMod R).obj.obj ⟨T⟩) :
    Cone (Discrete.functor (fun _ : ULift.{u + 1} I ↦ discreteRingMod R) ⋙ evalCompHaus R T) where
  pt := ModuleCat.of.{u + 1} R R
  π :=
    { app := fun j ↦ ModuleCat.ofHom
        (LinearMap.toSpanSingleton R ((evalCompHaus R T).obj (discreteRingMod R)) (g j.as.down))
      naturality := fun {j k} f ↦ by
        cases j
        cases k
        cases Discrete.eq_of_hom f
        rfl }

private def piRingModLim {I : Type u} (T : CompHaus.{u}) :
    IsLimit ((evalCompHaus R T).mapCone
      (limit.cone (Discrete.functor (fun _ : ULift.{u + 1} I ↦ discreteRingMod R)))) :=
  isLimitOfPreserves (evalCompHaus R T)
    (limit.isLimit (Discrete.functor (fun _ : ULift.{u + 1} I ↦ discreteRingMod R)))

private def piRingModSec {I : Type u} (T : CompHaus.{u})
    (g : I → (discreteRingMod R).obj.obj ⟨T⟩) : (piDisc R I).obj.obj ⟨T⟩ :=
  ConcreteCategory.hom ((piRingModLim R T).lift (piRingModCone R T g)) (1 : R)

private lemma piRingModSec_pi {I : Type u} (T : CompHaus.{u})
    (g : I → (discreteRingMod R).obj.obj ⟨T⟩) (i : I) :
    (piDiscProj R i).hom.app ⟨T⟩ (piRingModSec R T g) = g i := by
  have hfac := (piRingModLim R T).fac (piRingModCone R T g) (Discrete.mk (ULift.up i))
  change ConcreteCategory.hom ((piRingModLim R T).lift (piRingModCone R T g) ≫
      (evalCompHaus R T).map (piDiscProj R i)) (1 : R) = g i
  have hcone : (evalCompHaus R T).map (piDiscProj R i) =
      ((evalCompHaus R T).mapCone
        (limit.cone (Discrete.functor (fun _ : ULift.{u + 1} I ↦ discreteRingMod R)))).π.app
        (Discrete.mk (ULift.up i)) := rfl
  rw [hcone, hfac]
  change (LinearMap.toSpanSingleton R ((evalCompHaus R T).obj (discreteRingMod R)) (g i)) 1 = g i
  exact (LinearMap.toSpanSingleton_apply R _ (g i) 1).trans (one_smul R (g i))

private lemma piRingModSec_ext {I : Type u} (T : CompHaus.{u})
    {x y : (piDisc R I).obj.obj ⟨T⟩}
    (h : ∀ i : I, (piDiscProj R i).hom.app ⟨T⟩ x = (piDiscProj R i).hom.app ⟨T⟩ y) :
    x = y := by
  let lx : ModuleCat.of.{u + 1} R R ⟶ (evalCompHaus R T).obj (piDisc R I) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  let ly : ModuleCat.of.{u + 1} R R ⟶ (evalCompHaus R T).obj (piDisc R I) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)
  have hxy : lx = ly := (piRingModLim R T).hom_ext fun j ↦ by
    cases j with
    | mk j =>
    cases j with
    | up i =>
    refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
    change ((evalCompHaus R T).map (piDiscProj R i)) (lx (1 : R)) =
      ((evalCompHaus R T).map (piDiscProj R i)) (ly (1 : R))
    have hlx : lx (1 : R) = x := LinearMap.toSpanSingleton_apply R _ x 1 |>.trans (one_smul R x)
    have hly : ly (1 : R) = y := LinearMap.toSpanSingleton_apply R _ y 1 |>.trans (one_smul R y)
    rw [hlx, hly]
    exact h i
  have h1 := congr_arg
    (fun ψ : ModuleCat.of.{u + 1} R R ⟶ (evalCompHaus R T).obj (piDisc R I) ↦ ψ (1 : R)) hxy
  have hlx : lx (1 : R) = x := LinearMap.toSpanSingleton_apply R _ x 1 |>.trans (one_smul R x)
  have hly : ly (1 : R) = y := LinearMap.toSpanSingleton_apply R _ y 1 |>.trans (one_smul R y)
  exact hlx.symm.trans (h1.trans hly)

private lemma hom_pi_discrete_star_eq_sum_finset_aux {I : Type u} (M : ModuleCat.{u + 1} R)
    (φ : piDisc R I ⟶ (CondensedMod.LocallyConstant.functor R).obj M) :
    ∃ (F : Finset I) (m : I → M),
      ∀ x : (piDisc R I).obj.obj ⟨ptCompHaus.{u}⟩,
        lcEval R (φ.hom.app ⟨ptCompHaus.{u}⟩ x) PUnit.unit =
          ∑ i ∈ F, lcEval R ((piDiscProj R i).hom.app ⟨ptCompHaus.{u}⟩ x) PUnit.unit • m i := by
  classical
  let cube : CompHaus.{u} := CompHaus.of (I → Bool)
  let evalPt (t : I → Bool) : ptCompHaus.{u} ⟶ cube :=
    CompHausLike.ofHom _ ⟨fun _ ↦ t, continuous_const⟩
  let constPt (r : R) : (discreteRingMod R).obj.obj ⟨ptCompHaus.{u}⟩ :=
    LocallyConstant.const ptCompHaus.{u} r
  let mkPt (a : I → R) : (piDisc R I).obj.obj ⟨ptCompHaus.{u}⟩ :=
    piRingModSec R ptCompHaus.{u} (fun i ↦ constPt (a i))
  have hmkPt_pi (a : I → R) (i : I) :
      (piDiscProj R i).hom.app ⟨ptCompHaus.{u}⟩ (mkPt a) = constPt (a i) :=
    piRingModSec_pi R ptCompHaus.{u} (fun j ↦ constPt (a j)) i
  have hmkPt_eq (x : (piDisc R I).obj.obj ⟨ptCompHaus.{u}⟩) :
      x = mkPt (fun i ↦ lcEval R ((piDiscProj R i).hom.app ⟨ptCompHaus.{u}⟩ x) PUnit.unit) :=
    piRingModSec_ext R ptCompHaus.{u} fun i ↦ by
      rw [hmkPt_pi]; exact lcEval_ext R (T := ptCompHaus.{u}) fun ⟨⟩ ↦ rfl
  let evalPhi (a : I → R) : M := lcEval R (φ.hom.app ⟨ptCompHaus.{u}⟩ (mkPt a)) PUnit.unit
  have hevalPhi_add (a b : I → R) : evalPhi (a + b) = evalPhi a + evalPhi b := by
    have h1 : mkPt (a + b) = mkPt a + mkPt b := piRingModSec_ext R ptCompHaus.{u} fun i ↦ by
      rw [map_add, hmkPt_pi, hmkPt_pi, hmkPt_pi]
      exact lcEval_ext R (T := ptCompHaus.{u}) fun ⟨⟩ ↦ rfl
    dsimp only [evalPhi]; rw [h1, map_add]; rfl
  have hevalPhi_smul (r : R) (a : I → R) : evalPhi (r • a) = r • evalPhi a := by
    have h1 : mkPt (r • a) = r • mkPt a := piRingModSec_ext R ptCompHaus.{u} fun i ↦ by
      rw [map_smul, hmkPt_pi, hmkPt_pi]
      exact lcEval_ext R (T := ptCompHaus.{u}) fun ⟨⟩ ↦ rfl
    dsimp only [evalPhi]; rw [h1, map_smul]; rfl
  have hevalPhi_zero : evalPhi 0 = 0 := by
    have h1 : mkPt 0 = 0 := piRingModSec_ext R ptCompHaus.{u} fun i ↦ by
      rw [map_zero, hmkPt_pi]
      exact lcEval_ext R (T := ptCompHaus.{u}) fun ⟨⟩ ↦ rfl
    dsimp only [evalPhi]; rw [h1, map_zero]; rfl
  have hevalPhi_sum (s : Finset I) (g : I → I → R) :
      evalPhi (∑ i ∈ s, g i) = ∑ i ∈ s, evalPhi (g i) := by
    induction s using Finset.induction_on with
    | empty => simp [hevalPhi_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hevalPhi_add (g a) (∑ i ∈ s, g i), ih]
  have hfactor (a : I → R) : ∃ F : Finset I,
      ∀ t t' : I → Bool, (∀ i ∈ F, t' i = t i) →
        evalPhi (fun i ↦ if t' i then a i else 0) = evalPhi (fun i ↦ if t i then a i else 0) := by
    let ga : I → (discreteRingMod R).obj.obj ⟨cube⟩ := fun i ↦
      (⟨fun t ↦ if t i then a i else 0,
        ((IsLocallyConstant.iff_continuous (fun t : I → Bool ↦ t i)).mpr
          (continuous_apply i)).comp (fun b : Bool ↦ if b then a i else 0)⟩
            : LocallyConstant cube R)
    let fa : LocallyConstant cube M := φ.hom.app ⟨cube⟩ (piRingModSec R cube ga)
    obtain ⟨F, hF⟩ := locallyConstant_boolPi_factors_finset fa
    refine ⟨F, fun t t' htt' ↦ ?_⟩
    have hpull (u : I → Bool) : fa u = evalPhi (fun i ↦ if u i then a i else 0) := by
      have hnat := congr_arg (fun f : LocallyConstant ptCompHaus.{u} M ↦ f PUnit.unit)
        (CondensedMod.hom_naturality_apply R φ (evalPt u).op (piRingModSec R cube ga))
      have hmap : (piDisc R I).obj.map (evalPt u).op (piRingModSec R cube ga) =
          mkPt (fun i ↦ if u i then a i else 0) :=
        piRingModSec_ext R ptCompHaus.{u} fun i ↦ by
          rw [CondensedMod.hom_naturality_apply R, piRingModSec_pi, hmkPt_pi]
          exact lcEval_ext R (T := ptCompHaus.{u}) fun ⟨⟩ ↦ rfl
      rw [hmap] at hnat
      exact hnat.symm
    rw [← hpull t', ← hpull t]
    exact hF t t' htt'
  let m : I → M := fun i ↦ evalPhi (Pi.single i (1 : R))
  obtain ⟨F₀, hF₀⟩ := hfactor (fun _ ↦ (1 : R))
  have hm_zero (i : I) (hi : i ∉ F₀) : m i = 0 := by
    let t₁ : I → Bool := fun j ↦ decide (j = i)
    let t₀ : I → Bool := fun _ ↦ false
    have h1 := hF₀ t₀ t₁ fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [t₁, t₀, hne]
    have ht₁ : (fun j : I ↦ if t₁ j then (1 : R) else 0) = Pi.single i (1 : R) := by
      funext j
      by_cases hji : j = i <;> simp [t₁, hji]
    have ht₀ : (fun j : I ↦ if t₀ j then (1 : R) else 0) = (0 : I → R) := by
      funext j; simp [t₀]
    rw [ht₁, ht₀, hevalPhi_zero] at h1
    exact h1
  refine ⟨F₀, m, fun x ↦ ?_⟩
  let a : I → R := fun i ↦ lcEval R ((piDiscProj R i).hom.app ⟨ptCompHaus.{u}⟩ x) PUnit.unit
  have hx : lcEval R (φ.hom.app ⟨ptCompHaus.{u}⟩ x) PUnit.unit = evalPhi a := by
    conv_lhs => rw [hmkPt_eq x]
  rw [hx]
  obtain ⟨Fa, hFa⟩ := hfactor a
  let tTail : I → Bool := fun i ↦ decide (i ∉ Fa)
  let t₀ : I → Bool := fun _ ↦ false
  have hTail0 : evalPhi (fun i ↦ if tTail i then a i else 0) = 0 := by
    have h1 := hFa t₀ tTail fun i hi ↦ by simp [tTail, t₀, hi]
    have ht₀ : (fun i : I ↦ if t₀ i then a i else 0) = (0 : I → R) := by
      funext i; simp [t₀]
    rw [ht₀, hevalPhi_zero] at h1
    exact h1
  have hdecomp :
      a = (∑ i ∈ Fa, a i • Pi.single i (1 : R)) + (fun i ↦ if tTail i then a i else 0) := by
    funext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tTail]
    by_cases hj : j ∈ Fa
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd hj h
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro i hi; simp [Pi.single_eq_of_ne (fun h : j = i ↦ hj (h ▸ hi))]
  rw [hdecomp, hevalPhi_add, hTail0, add_zero, hevalPhi_sum,
    Finset.sum_congr rfl fun i _ ↦ hevalPhi_smul (a i) _]
  have ha_zero_off_Fa (i : I) (hi : i ∉ Fa) : a i • m i = 0 := by
    let t₁ : I → Bool := fun j ↦ decide (j = i)
    have h1 := hFa t₀ t₁ fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [t₁, t₀, hne]
    have ht₁ : (fun j : I ↦ if t₁ j then a j else 0) = a i • Pi.single i (1 : R) := by
      funext j
      by_cases hji : j = i <;> simp [t₁, hji]
    have ht₀ : (fun j : I ↦ if t₀ j then a j else 0) = (0 : I → R) := by
      funext j; simp [t₀]
    rw [ht₁, ht₀, hevalPhi_zero, hevalPhi_smul] at h1
    exact h1
  rw [Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ ha_zero_off_Fa i hi),
    ← Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ by rw [hm_zero i hi, smul_zero])]

/-- Every morphism `∏_I R_disc ⟶ M_disc` evaluates on `*`-sections as a finite linear combination
over a finite subset `F ⊆ I` (by compactness of the Cantor cube `{0, 1}^I`). -/
theorem hom_pi_discrete_star_eq_sum_finset {I : Type u} (M : ModuleCat.{u + 1} R)
    (φ : (∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod R) ⟶
      (CondensedMod.LocallyConstant.functor R).obj M) :
    ∃ (F : Finset I) (m : I → M),
      ∀ x : (∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod R).obj.obj ⟨CompHaus.of PUnit.{u + 1}⟩,
        (let f : LocallyConstant (CompHaus.of PUnit.{u + 1}) M :=
          φ.hom.app ⟨CompHaus.of PUnit.{u + 1}⟩ x
         f PUnit.unit) =
          ∑ i ∈ F,
            (let r : LocallyConstant (CompHaus.of PUnit.{u + 1}) R :=
              (Pi.π (fun _ : ULift.{u + 1} I ↦ discreteRingMod R) ⟨i⟩).hom.app
                ⟨CompHaus.of PUnit.{u + 1}⟩ x
             r PUnit.unit) • m i :=
  hom_pi_discrete_star_eq_sum_finset_aux R M φ

private lemma hom_to_discrete_eq_zero_of_star {Y : CondensedMod.{u} R}
    {M : ModuleCat.{u + 1} R}
    (f : Y ⟶ (CondensedMod.LocallyConstant.functor R).obj M)
    (hstar : f.hom.app ⟨ptCompHaus.{u}⟩ = 0) :
    f = 0 := by
  apply Sheaf.hom_ext
  ext T y
  apply lcEval_ext R
  intro t
  let ptHom : ptCompHaus.{u} ⟶ T.unop := CompHausLike.ofHom _ ⟨fun _ ↦ t, continuous_const⟩
  have hnat := congr_arg (fun g ↦ lcEval R g PUnit.unit)
    (CondensedMod.hom_naturality_apply R f ptHom.op y)
  have hlhs : lcEval R (f.hom.app ⟨ptCompHaus.{u}⟩ (Y.obj.map ptHom.op y)) PUnit.unit = 0 := by
    rw [hstar]; rfl
  exact hnat.symm.trans hlhs

/-- **Discrete Solidness Bridge**: every discrete (locally constant) condensed `R`-module is solid.
This holds for every ring `R` and every `R`-module `M`. -/
theorem isSolid_discrete_bridge (M : ModuleCat.{u + 1} R) :
    CondensedMod.IsSolid R ((CondensedMod.LocallyConstant.functor R).obj M) := by
  classical
  let A := (CondensedMod.LocallyConstant.functor R).obj M
  rw [isSolid_iff_bijective]
  intro X
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ hf
    dsimp only at hf
    rw [← sub_eq_zero]
    let f : (profiniteSolid R).obj X ⟶ A := f₁ - f₂
    have hf0 : (profiniteSolidification R).app X ≫ f = 0 := by
      dsimp only [f]; rw [Preadditive.comp_sub, hf, sub_self]
    let e := profiniteSolidIsoPiDiscrete R X
    let b := nobelingBasis X
    let φ : piDisc R (nobelingIdx X) ⟶ A := e.inv ≫ f
    suffices hφ : φ = 0 by
      have hf_eq : f = e.hom ≫ φ := by
        dsimp only [φ]; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      change f = 0; rw [hf_eq, hφ, comp_zero]
    apply hom_to_discrete_eq_zero_of_star R φ
    obtain ⟨F, m, hm⟩ := hom_pi_discrete_star_eq_sum_finset_aux R M φ
    have hsum_x (x : X) : ∑ i ∈ F, ((b i) x : ℤ) • m i = 0 := by
      let ptX : ptCompHaus.{u} ⟶ profiniteToCompHaus.obj X :=
        CompHausLike.ofHom _ ⟨fun _ ↦ x, continuous_const⟩
      let idFree := profiniteFreeHomEquiv' R X ((profiniteFree R).obj X) (𝟙 _)
      let δx := ((profiniteFree R).obj X).obj.map ptX.op idFree
      let yx := ((profiniteSolidification R).app X ≫ e.hom).hom.app ⟨ptCompHaus.{u}⟩ δx
      have hyx_zero : lcEval R (φ.hom.app ⟨ptCompHaus.{u}⟩ yx) PUnit.unit = 0 := by
        have hcomp :
            ((profiniteSolidification R).app X ≫ e.hom ≫ φ).hom.app ⟨ptCompHaus.{u}⟩ δx =
            ((profiniteSolidification R).app X ≫ f).hom.app ⟨ptCompHaus.{u}⟩ δx := by
          dsimp only [φ]; rw [← Category.assoc e.hom, Iso.hom_inv_id, Category.id_comp]
        have hval : φ.hom.app ⟨ptCompHaus.{u}⟩ yx =
            ((profiniteSolidification R).app X ≫ f).hom.app ⟨ptCompHaus.{u}⟩ δx := by
          simpa [yx] using hcomp
        rw [hval, hf0]
        rfl
      have hcoord (i : nobelingIdx X) :
          lcEval R ((piDiscProj R i).hom.app ⟨ptCompHaus.{u}⟩ yx) PUnit.unit = ((b i) x : R) := by
        have hpi : e.hom ≫ piDiscProj R i = solidEvalLocallyConstant R X (b i) :=
          limit.lift_π _ (Discrete.mk (ULift.up i))
        have h1 : (piDiscProj R i).hom.app ⟨ptCompHaus.{u}⟩ yx =
            ((profiniteSolidification R).app X ≫ solidEvalLocallyConstant R X (b i)).hom.app
              ⟨ptCompHaus.{u}⟩ δx := by
          have hcomp : (profiniteSolidification R).app X ≫ e.hom ≫ piDiscProj R i =
              (profiniteSolidification R).app X ≫ solidEvalLocallyConstant R X (b i) := by
            rw [hpi]
          simpa [yx] using congr_arg (fun ψ ↦ ψ.hom.app ⟨ptCompHaus.{u}⟩ δx) hcomp
        rw [h1, solidification_comp_solidEvalLocallyConstant]
        dsimp only [δx]
        rw [CondensedMod.hom_naturality_apply R]
        let biR : (discreteRingMod R).obj.obj ⟨profiniteToCompHaus.obj X⟩ :=
          (b i).map (Int.cast : ℤ → R)
        have h2 : (((profiniteFreeHomEquiv' R X (discreteRingMod R)).symm biR).hom.app
            ⟨profiniteToCompHaus.obj X⟩ idFree) = biR := by
          have hc := profiniteFreeHomEquiv'_comp_right R X (𝟙 ((profiniteFree R).obj X))
            ((profiniteFreeHomEquiv' R X (discreteRingMod R)).symm biR)
          rw [Category.id_comp, Equiv.apply_symm_apply] at hc
          exact hc.symm
        change lcEval R ((discreteRingMod R).obj.map ptX.op
          (((profiniteFreeHomEquiv' R X (discreteRingMod R)).symm biR).hom.app
            ⟨profiniteToCompHaus.obj X⟩ idFree)) PUnit.unit = ((b i) x : R)
        rw [h2]
        rfl
      have hcalc := hm yx
      rw [hyx_zero] at hcalc
      have hsumR : ∑ i ∈ F, (((b i) x : R)) • m i = 0 :=
        (Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]).trans hcalc.symm
      simpa [Int.cast_smul_eq_zsmul] using hsumR
    let Qs : F → DiscreteQuotient X := fun i ↦ (b i.1).discreteQuotient
    let prodMap : X → (∀ i : F, Qs i) := fun x i ↦ (Qs i).proj x
    let Rimg : Set (∀ i : F, Qs i) := Set.range prodMap
    have : Finite (∀ i : F, Qs i) := Pi.finite
    have : Finite Rimg := Subtype.finite
    let _ : Fintype Rimg := Fintype.ofFinite Rimg
    have hcontP : Continuous prodMap :=
      continuous_pi fun i ↦ IsLocallyConstant.continuous (Qs i).proj_isLocallyConstant
    let projR : X → Rimg := fun x ↦ ⟨prodMap x, ⟨x, rfl⟩⟩
    have hprojR_lc : IsLocallyConstant projR := by
      have : DiscreteTopology (∀ i : F, Qs i) := inferInstance
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro s
      convert hcontP.isOpen_preimage {s.1} (isOpen_discrete _)
      ext x
      simp [projR, Subtype.ext_iff]
    let bBar : F → Rimg → ℤ := fun i s ↦ (b i.1).lift (s.1 i)
    have hm_zero_F (i₀ : F) : m i₀.1 = 0 := by
      let pullbackLC : (Rimg → ℤ) →ₗ[ℤ] LocallyConstant X ℤ :=
        { toFun := fun v ↦ ⟨v ∘ projR, hprojR_lc.comp v⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let w : (Rimg → ℤ) →ₗ[ℤ] ℤ :=
        (Finsupp.lapply i₀.1).comp (b.repr.toLinearMap.comp pullbackLC)
      have hw_apply (v : Rimg → ℤ) : w v = ∑ s : Rimg, w (Pi.single s 1) * v s := by
        have hv : v = ∑ s : Rimg, v s • Pi.single s (1 : ℤ) := by
          funext t
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single t]
          · simp
          · intro s _ hst; simp [Pi.single_eq_of_ne (Ne.symm hst)]
          · intro ht; exact absurd (Finset.mem_univ t) ht
        conv_lhs => rw [hv]; rw [map_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [map_zsmul, smul_eq_mul, mul_comm]
      have hw_delta (i : F) :
          ∑ s : Rimg, w (Pi.single s 1) * bBar i s = if i.1 = i₀.1 then (1 : ℤ) else 0 := by
        rw [← hw_apply (bBar i)]
        have hpb : pullbackLC (bBar i) = b i.1 := by ext x; rfl
        change (b.repr (pullbackLC (bBar i))) i₀.1 = _
        rw [hpb, b.repr_self, Finsupp.single_apply]
      have hrow (s : Rimg) : ∑ i ∈ F.attach, bBar i s • m i.1 = 0 := by
        obtain ⟨x, hx⟩ := s.2
        have hproj : projR x = s := Subtype.ext hx
        have h1 := hsum_x x
        rw [← Finset.sum_attach F] at h1
        convert h1 using 2 with i _
        rw [← hproj]
        rfl
      have h0 : ∑ s : Rimg, w (Pi.single s 1) • (∑ i ∈ F.attach, bBar i s • m i.1) = 0 := by
        simp [hrow]
      have hswap :
          (∑ s : Rimg, w (Pi.single s 1) • (∑ i ∈ F.attach, bBar i s • m i.1)) =
            ∑ i ∈ F.attach, (∑ s : Rimg, w (Pi.single s 1) * bBar i s) • m i.1 := by
        calc
          _ = ∑ s : Rimg, ∑ i ∈ F.attach, (w (Pi.single s 1) * bBar i s) • m i.1 :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
          _ = ∑ i ∈ F.attach, ∑ s : Rimg, (w (Pi.single s 1) * bBar i s) • m i.1 :=
            Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_smul]
      rw [hswap, Finset.sum_eq_single i₀] at h0
      · simpa [hw_delta i₀] using h0
      · intro i _ hne
        have hneq : i.1 ≠ i₀.1 := fun h ↦ hne (Subtype.ext h)
        simp [hw_delta i, hneq]
      · intro h; exact absurd (Finset.mem_attach F i₀) h
    ext x
    apply lcEval_ext R
    intro ⟨⟩
    rw [hm x]
    have h0 : lcEval R ((0 : _ ⟶ A.obj.obj ⟨ptCompHaus.{u}⟩) x) PUnit.unit = 0 := rfl
    rw [h0]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hm_zero_F ⟨i, hi⟩, smul_zero]
  · intro g
    let gLC : LocallyConstant X M := profiniteFreeHomEquiv' R X A g
    let Q : DiscreteQuotient X := gLC.discreteQuotient
    let S : FintypeCat.{u} := FintypeCat.of Q
    let π : X ⟶ finProf S := X.asLimitCone.π.app Q
    let hS : (finFree R).obj S ⟶ A :=
      (finFreeIsoDiscrete R).hom.app S ≫
        (CondensedMod.LocallyConstant.functor R).map
          (ModuleCat.freeDesc (↾fun s : ULift.{u + 1} S ↦ gLC.lift s.down))
    refine ⟨(profiniteSolid R).map π ≫ (profiniteSolidCounit R).app S ≫ hS, ?_⟩
    dsimp only
    change ((profiniteSolidification R).app X ≫ (profiniteSolid R).map π) ≫
        (profiniteSolidCounit R).app S ≫ hS = g
    rw [← (profiniteSolidification R).naturality π, Category.assoc]
    have hfac : (profiniteSolidification R).app (finProf S) ≫ (profiniteSolidCounit R).app S =
        𝟙 ((finFree R).obj S) :=
      Functor.liftOfIsRightKanExtension_fac_app _ _ _ _ S
    rw [← Category.assoc ((profiniteSolidification R).app _), hfac]
    have hid : (𝟙 ((finFree R).obj S) ≫ hS) = hS := Category.id_comp _
    rw [hid]
    apply (profiniteFreeHomEquiv' R X A).injective
    rw [profiniteFreeHomEquiv'_comp_left]
    dsimp only [hS]
    rw [profiniteFreeHomEquiv'_comp_right, finFreeIsoDiscrete_hom_app, finFreeToDiscrete_sec]
    exact lcEval_ext R fun x ↦ by
      change ModuleCat.freeDesc (↾fun s : ULift.{u + 1} S ↦ gLC.lift s.down)
          (ModuleCat.freeMk (ULift.up (π x))) = gLC x
      rw [ModuleCat.freeDesc_apply]
      rfl

/-- Every constant-sheaf discrete condensed `R`-module `(Condensed.discrete _).obj M` is solid. -/
theorem isSolid_constantSheaf_discrete (M : ModuleCat.{u + 1} R) :
    CondensedMod.IsSolid R ((Condensed.discrete (ModuleCat.{u + 1} R)).obj M) := by
  have : CondensedMod.IsSolid R ((CondensedMod.LocallyConstant.functor R).obj M) :=
    isSolid_discrete_bridge R M
  exact isSolid_of_iso ((CondensedMod.LocallyConstant.functorIsoDiscrete R).app M)

/-- For every profinite space `X` and ring `R`, the free solid `R`-module `R[X]^\solid` is itself
solid. -/
theorem isSolid_profiniteSolid (X : Profinite.{u}) :
    CondensedMod.IsSolid R ((profiniteSolid R).obj X) := by
  have : CondensedMod.IsSolid R (discreteRingMod R) :=
    isSolid_discrete_bridge R (ModuleCat.of.{u + 1} R R)
  have : CondensedMod.IsSolid R (piDisc R (nobelingIdx X)) := isSolid_prod _ (fun _ ↦ inferInstance)
  exact isSolid_of_iso (profiniteSolidIsoPiDiscrete R X).symm

/-- Every limit (in particular every profinite / cofiltered inverse limit) of discrete condensed
`R`-modules is solid. -/
theorem isSolid_cofilteredLimit_discrete {J : Type w} [Category.{v} J]
    (F : J ⥤ ModuleCat.{u + 1} R) [HasLimit (F ⋙ CondensedMod.LocallyConstant.functor R)] :
    CondensedMod.IsSolid R (limit (F ⋙ CondensedMod.LocallyConstant.functor R)) :=
  isSolid_limit (F ⋙ CondensedMod.LocallyConstant.functor R)
    (fun j ↦ isSolid_discrete_bridge R (F.obj j))

end DiscreteSolidness

end

end Condensed.SolidStability
