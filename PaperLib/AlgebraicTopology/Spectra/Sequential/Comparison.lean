/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.Sequential.Basic
public import TauCeti.AlgebraicTopology.Spectra.Stabilization

import PaperLib.AlgebraicTopology.Spectra.Sequential.Fibrancy
import TauCeti.AlgebraicTopology.Spectra.Suspension

/-!
# Underlying Sequential Prespectra of Symmetric Spectra and Free Comparison

Connecting symmetric spectra (`Mod SymmetricSequence (SymmetricSequence.smashPow K)`) with
sequential `K`-prespectra (`TauCeti.SequentialPrespectrum K`), we define the forgetful functor
`SequentialPrespectrum.forgetMod K` using the order-preserving reindexing
`FiniteBijection.oneAddIso n : mk (1 + n) ≅ mk (n + 1)`, specialize at `K = S¹` to
`SymmetricSpectrum.toSequentialSpectrum`, and construct the free comparison mate
`SymmetricSpectrum.freeComparison m`.

We then prove the suspension-agreement / positive-degree dichotomy: `freeComparison 0` is a
natural isomorphism (`SymmetricSpectrum.isIso_freeComparison_zero`,
`SymmetricSpectrum.freeComparisonZeroIso`), whereas `(freeComparison 1).app (𝟙_ PointedSSet.{0})`
is not an isomorphism (`SymmetricSpectrum.not_isIso_freeComparison_one_unit`) because the shuffle
wedge formula produces two distinct non-basepoint `1`-simplices in `F₁(S⁰)₂` whereas
`F₁^seq(S⁰)₂ ≅ S¹` has only one.

## Main declarations

* `TauCeti.FiniteBijection.oneAddIso`, `CategoryTheory.Mod.toSequentialPrespectrum`,
  `TauCeti.SequentialPrespectrum.forgetMod`,
  `TauCeti.SequentialPrespectrum.forgetModCompEvaluationIso`: underlying sequential `K`-prespectrum
  of a symmetric `K`-module.
* `TauCeti.SymmetricSpectrum.toSequentialSpectrum`,
  `TauCeti.SymmetricSpectrum.toSequentialSpectrumCompEvaluationIso`,
  `TauCeti.SymmetricSpectrum.toSequentialSpectrum_adjointStructureMap`,
  `TauCeti.SymmetricSpectrum.freeComparison`,
  `TauCeti.SymmetricSpectrum.freeComparison_eq_mateEquiv_symm`: forgetful functor from symmetric
  to sequential spectra and the free comparison mate.
* `TauCeti.SymmetricSpectrum.isIso_freeComparison_zero`,
  `TauCeti.SymmetricSpectrum.freeComparisonZeroIso`,
  `TauCeti.SymmetricSpectrum.not_isIso_freeComparison_one_unit`: degree-`0` suspension agreement
  and degree-`1` non-isomorphism at `S⁰`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory Limits Opposite Simplicial
open scoped DayFunctor

namespace TauCeti

/-! ### Underlying `K`-prespectrum of a symmetric `K`-module and comparison mate -/

/-- The unique order-preserving isomorphism `mk (1 + n) ≅ mk (n + 1)` in `FiniteBijection` induced
by `1 + n = n + 1`. -/
def FiniteBijection.oneAddIso (n : ℕ) : FiniteBijection.mk (1 + n) ≅ FiniteBijection.mk (n + 1) :=
  FiniteBijection.isoMk (finCongr (Nat.add_comm 1 n))

/-- Definitional expansion of `FiniteBijection.oneAddIso n`. -/
lemma FiniteBijection.oneAddIso_def (n : ℕ) :
    FiniteBijection.oneAddIso n = FiniteBijection.isoMk (finCongr (Nat.add_comm 1 n)) := rfl

/-- Underlying equivalence of `(FiniteBijection.oneAddIso n).hom`. -/
@[simp, grind =]
lemma FiniteBijection.oneAddIso_hom_toEquiv (n : ℕ) :
    (FiniteBijection.oneAddIso n).hom.toEquiv = finCongr (Nat.add_comm 1 n) := rfl

/-- Underlying equivalence of `(FiniteBijection.oneAddIso n).inv`. -/
@[simp, grind =]
lemma FiniteBijection.oneAddIso_inv_toEquiv (n : ℕ) :
    (FiniteBijection.oneAddIso n).inv.toEquiv = finCongr (Nat.add_comm n 1) := rfl

/-- The underlying sequential `K`-prespectrum of a left module `E` over the smash-power monoid
`SymmetricSequence.smashPow K`, with levels `E_n` and structure morphisms
`E.smashPowStructureMap n ≫ E.X.functor.map (FiniteBijection.oneAddIso n).hom`. -/
noncomputable abbrev _root_.CategoryTheory.Mod.toSequentialPrespectrum {K : PointedSSet.{u}}
    (E : Mod SymmetricSequence.{u} (SymmetricSequence.smashPow K)) :
    SequentialPrespectrum K where
  level n := E.X.functor.obj (FiniteBijection.mk n)
  structureMap n := E.smashPowStructureMap n ≫ E.X.functor.map (FiniteBijection.oneAddIso n).hom

/-- Level `n` of `E.toSequentialPrespectrum` is `E_n`. -/
lemma _root_.CategoryTheory.Mod.toSequentialPrespectrum_level {K : PointedSSet.{u}}
    (E : Mod SymmetricSequence.{u} (SymmetricSequence.smashPow K)) (n : ℕ) :
    E.toSequentialPrespectrum.level n = E.X.functor.obj (FiniteBijection.mk n) := rfl

/-- The `n`-th structure morphism of `E.toSequentialPrespectrum` is the single symmetric structure
morphism followed by reindexing along `oneAddIso n`. -/
lemma _root_.CategoryTheory.Mod.toSequentialPrespectrum_structureMap {K : PointedSSet.{u}}
    (E : Mod SymmetricSequence.{u} (SymmetricSequence.smashPow K)) (n : ℕ) :
    E.toSequentialPrespectrum.structureMap n =
      E.smashPowStructureMap n ≫ E.X.functor.map (FiniteBijection.oneAddIso n).hom := rfl

/-- The `n`-th adjoint structure morphism of `E.toSequentialPrespectrum` is the symmetric adjoint
structure morphism postcomposed with `ihom K` applied to `oneAddIso n`. -/
lemma _root_.CategoryTheory.Mod.toSequentialPrespectrum_adjointStructureMap {K : PointedSSet.{u}}
    (E : Mod SymmetricSequence.{u} (SymmetricSequence.smashPow K)) (n : ℕ) :
    E.toSequentialPrespectrum.adjointStructureMap n =
      E.smashPowAdjointStructureMap n ≫
        (CategoryTheory.ihom K).map (E.X.functor.map (FiniteBijection.oneAddIso n).hom) := by
  rw [SequentialPrespectrum.adjointStructureMap_def, Mod.toSequentialPrespectrum_structureMap,
    MonoidalClosed.curry_natural_right, Mod.smashPowAdjointStructureMap_def]

/-- The forgetful functor `Mod_{Sym(K)} ⥤ SequentialPrespectrum K` sending a symmetric `K`-module
to its underlying sequential `K`-prespectrum. -/
noncomputable abbrev SequentialPrespectrum.forgetMod (K : PointedSSet.{u}) :
    Mod SymmetricSequence.{u} (SymmetricSequence.smashPow K) ⥤ SequentialPrespectrum K where
  obj E := E.toSequentialPrespectrum
  map f :=
    { app n := f.hom.natTrans.app (FiniteBijection.mk n)
      comm n := by
        dsimp [Mod.toSequentialPrespectrum]
        rw [Category.assoc, f.hom.natTrans.naturality, Mod.smashPowStructureMap_hom_assoc] }

/-- Object-level formula for `SequentialPrespectrum.forgetMod K`. -/
lemma SequentialPrespectrum.forgetMod_obj (K : PointedSSet.{u})
    (E : Mod SymmetricSequence.{u} (SymmetricSequence.smashPow K)) :
    (SequentialPrespectrum.forgetMod K).obj E = E.toSequentialPrespectrum := rfl

/-- Level-`n` evaluation after `forgetMod K` agrees naturally with underlying `FiniteBijection`
evaluation. -/
@[simps! hom_app inv_app]
noncomputable def SequentialPrespectrum.forgetModCompEvaluationIso (K : PointedSSet.{u}) (n : ℕ) :
    SequentialPrespectrum.forgetMod K ⋙ SequentialPrespectrum.evaluation K n ≅
      Mod.forget (SymmetricSequence.smashPow K) ⋙
        (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor ⋙
        (CategoryTheory.evaluation FiniteBijection PointedSSet.{u}).obj (FiniteBijection.mk n) :=
  NatIso.ofComponents (fun E ↦ Iso.refl (E.X.functor.obj (FiniteBijection.mk n)))
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

namespace SymmetricSpectrum

/-- The forgetful functor `SymmetricSpectrum ⥤ SequentialSpectrum` from symmetric spectra to
Bousfield–Friedlander sequential spectra. -/
noncomputable abbrev toSequentialSpectrum : SymmetricSpectrum ⥤ SequentialSpectrum :=
  SequentialPrespectrum.forgetMod PointedSSet.circle

/-- Level `n` of `toSequentialSpectrum.obj E` is `(evaluation n).obj E`. -/
lemma toSequentialSpectrum_obj_level (E : SymmetricSpectrum) (n : ℕ) :
    (toSequentialSpectrum.obj E).level n = (evaluation n).obj E := rfl

/-- Level-`n` component of `toSequentialSpectrum.map f` is `(evaluation n).map f`. -/
lemma toSequentialSpectrum_map_app {E F : SymmetricSpectrum} (f : E ⟶ F) (n : ℕ) :
    (toSequentialSpectrum.map f).app n = (evaluation n).map f := rfl

/-- Level-`n` evaluation after `toSequentialSpectrum` is naturally isomorphic to
`SymmetricSpectrum.evaluation n` via degreewise identities. -/
@[simps! hom_app inv_app]
noncomputable def toSequentialSpectrumCompEvaluationIso (n : ℕ) :
    toSequentialSpectrum ⋙ SequentialPrespectrum.evaluation PointedSSet.circle n ≅ evaluation n :=
  NatIso.ofComponents (fun E ↦ Iso.refl ((evaluation n).obj E))
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- The adjoint structure morphisms of `toSequentialSpectrum.obj E` agree with the symmetric
adjoint structure morphisms followed by loop-space reindexing along `oneAddIso n`. -/
lemma toSequentialSpectrum_adjointStructureMap (E : SymmetricSpectrum) (n : ℕ) :
    (toSequentialSpectrum.obj E).adjointStructureMap n =
      E.smashPowAdjointStructureMap n ≫
        PointedSSet.loops.map (E.X.functor.map (FiniteBijection.oneAddIso n).hom) :=
  Mod.toSequentialPrespectrum_adjointStructureMap E n

/-- The free comparison natural transformation
`θ_m : SequentialPrespectrum.free S¹ m ⟶ SymmetricSpectrum.free m ⋙ toSequentialSpectrum`
induced on degree-`m` generators by `SymmetricSpectrum.freeι m`. -/
noncomputable def freeComparison (m : ℕ) :
    SequentialPrespectrum.free PointedSSet.circle m ⟶ free m ⋙ toSequentialSpectrum where
  app L := SequentialPrespectrum.freeDesc (toSequentialSpectrum.obj ((free m).obj L)) (freeι m L)
  naturality L L' h := by
    apply SequentialPrespectrum.free_hom_ext
    rw [SequentialPrespectrum.comp_app, SequentialPrespectrum.comp_app,
      ← SequentialPrespectrum.freeι_naturality_assoc]
    change h ≫ SequentialPrespectrum.freeι PointedSSet.circle m L' ≫
        (SequentialPrespectrum.freeDesc (toSequentialSpectrum.obj ((free m).obj L'))
          (freeι m L')).app m =
      SequentialPrespectrum.freeι PointedSSet.circle m L ≫
        (SequentialPrespectrum.freeDesc (toSequentialSpectrum.obj ((free m).obj L))
          (freeι m L)).app m ≫
        (evaluation m).map ((free m).map h)
    rw [SequentialPrespectrum.freeι_desc, SequentialPrespectrum.freeι_desc_assoc]
    exact freeι_naturality h

/-- Component formula for `freeComparison m` at `L : PointedSSet.{0}`. -/
@[simp, grind =]
lemma freeComparison_app (m : ℕ) (L : PointedSSet.{0}) :
    (freeComparison m).app L =
      SequentialPrespectrum.freeDesc (toSequentialSpectrum.obj ((free m).obj L)) (freeι m L) := rfl

/-- Restricting `(freeComparison m).app L` along the sequential universal generator recovers the
symmetric universal generator `freeι m L`. -/
@[reassoc]
lemma freeι_comp_freeComparison_app (m : ℕ) (L : PointedSSet.{0}) :
    SequentialPrespectrum.freeι PointedSSet.circle m L ≫ ((freeComparison m).app L).app m =
      freeι m L := SequentialPrespectrum.freeι_desc _ _

/-- `freeComparison m` equals the inverse adjunction mate (under `mateEquiv`) of the identity
level-evaluation square `evaluation m ⋙ 𝟭 ⟶ toSequentialSpectrum ⋙ evaluation S¹ m`. -/
theorem freeComparison_eq_mateEquiv_symm (m : ℕ) :
    (SequentialPrespectrum.free PointedSSet.circle m).leftUnitor.inv ≫ freeComparison m =
      (mateEquiv (G := 𝟭 PointedSSet.{0}) (H := toSequentialSpectrum)
        (freeEvaluationAdjunction m)
        (SequentialPrespectrum.freeEvaluationAdjunction PointedSSet.circle m)).symm
        ((evaluation m).rightUnitor.hom ≫ (toSequentialSpectrumCompEvaluationIso m).inv) := by
  ext L : 2
  apply SequentialPrespectrum.free_hom_ext
  have h := unit_mateEquiv_symm (G := 𝟭 PointedSSet.{0}) (H := toSequentialSpectrum)
    (freeEvaluationAdjunction m)
    (SequentialPrespectrum.freeEvaluationAdjunction PointedSSet.circle m)
    ((evaluation m).rightUnitor.hom ≫ (toSequentialSpectrumCompEvaluationIso m).inv) L
  have h' : freeι m L =
      SequentialPrespectrum.freeι PointedSSet.circle m L ≫
        (((mateEquiv (G := 𝟭 PointedSSet.{0}) (H := toSequentialSpectrum)
            (freeEvaluationAdjunction m)
            (SequentialPrespectrum.freeEvaluationAdjunction PointedSSet.circle m)).symm
          ((evaluation m).rightUnitor.hom ≫ (toSequentialSpectrumCompEvaluationIso m).inv)).app
          L).app m := by
    rw [Functor.id_map, NatTrans.comp_app, Functor.rightUnitor_hom_app,
      toSequentialSpectrumCompEvaluationIso_inv_app,
      Category.id_comp (𝟙 (((free m).obj L).X.functor.obj (FiniteBijection.mk m))),
      freeEvaluationAdjunction_unit_app, SequentialPrespectrum.freeEvaluationAdjunction_unit_app,
      SequentialPrespectrum.evaluation_map] at h
    exact (Category.comp_id (freeι m L)).symm.trans h
  rw [NatTrans.comp_app, Functor.leftUnitor_inv_app, SequentialPrespectrum.comp_app,
    SequentialPrespectrum.id_app, Category.id_comp, freeι_comp_freeComparison_app]
  exact h'

/-! ### Suspension agreement (`m = 0`) and positive-degree non-isomorphism (`m = 1` at `S⁰`) -/

private lemma freeι_zero_eq_suspensionLevelIso (L : PointedSSet.{0}) :
    freeι 0 L =
      (λ_ L).inv ≫ (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0)).hom ▷ L ≫
        (suspensionLevelIso L 0).hom := by
  let G := (SymmetricSequence.free 0).obj L
  let z₀ := FiniteBijection.mk 0
  have hz₀ (u : z₀ ⟶ z₀) : u = 𝟙 z₀ := FiniteBijection.hom_ext fun i ↦ i.elim0
  have hρ : (DayFunctor.η SymmetricSequence.sphere G).app (z₀, z₀) ≫
      (SymmetricSequence.sphere ⊗ G).functor.map (ρ_ z₀).hom =
      (DayFunctor.η SymmetricSequence.sphere G).app (z₀, z₀) := by
    rw [hz₀ (ρ_ z₀).hom, (SymmetricSequence.sphere ⊗ G).functor.map_id z₀]
    exact Category.comp_id _
  have hlu := DayFunctor.ν_whiskerRight_comp_η_app_comp_leftUnitor_hom_natTrans_app G z₀
  change DayFunctor.ν FiniteBijection PointedSSet.{0} ▷ G.functor.obj z₀ ≫
      (DayFunctor.η (𝟙_ SymmetricSequence.{0}) G).app (z₀, z₀) ≫ (λ_ G).hom.natTrans.app z₀ =
    (λ_ (G.functor.obj z₀)).hom ≫ G.functor.map (λ_ z₀).inv at hlu
  rw [hz₀ (λ_ z₀).inv, G.functor.map_id z₀, Category.comp_id] at hlu
  have hinv := congrArg (fun g : 𝟙_ SymmetricSequence.{0} ⊗ G ⟶ 𝟙_ SymmetricSequence.{0} ⊗ G ↦
    g.natTrans.app z₀) (Iso.hom_inv_id (λ_ G))
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app, DayFunctor.id_natTrans,
    NatTrans.id_app] at hinv
  have hlu_inv : (λ_ G).inv.natTrans.app z₀ =
      (λ_ (G.functor.obj z₀)).inv ≫
        DayFunctor.ν FiniteBijection PointedSSet.{0} ▷ G.functor.obj z₀ ≫
        (DayFunctor.η (𝟙_ SymmetricSequence.{0}) G).app (z₀, z₀) := by
    rw [← cancel_epi (λ_ (G.functor.obj z₀)).hom, Iso.hom_inv_id_assoc, ← hlu, Category.assoc,
      Category.assoc, hinv]
    exact (Category.comp_id _).symm
  have hν : DayFunctor.ν FiniteBijection PointedSSet.{0} ≫
      (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ SymmetricSequence.sphere).natTrans.app z₀ =
      (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0)).hom :=
    (DayFunctor.ν_comp_one_natTrans_app SymmetricSequence.sphere).trans
      (PointedSSet.smashPowFunctor_ε (X := PointedSSet.circle))
  have hwr := DayFunctor.η_app_comp_whiskerRight_natTrans_app
    (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ SymmetricSequence.sphere) G z₀ z₀
  change (DayFunctor.η (𝟙_ SymmetricSequence.{0}) G).app (z₀, z₀) ≫
      ((MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ SymmetricSequence.sphere) ▷ G).natTrans.app z₀ =
    (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ SymmetricSequence.sphere).natTrans.app z₀ ▷
      G.functor.obj z₀ ≫ (DayFunctor.η SymmetricSequence.sphere G).app (z₀, z₀) at hwr
  rw [freeι_eq, suspensionLevelIso_hom, SymmetricSequence.tensorFreeZeroι_def, freeModι_def,
    DayFunctor.comp_natTrans, NatTrans.comp_app, hlu_inv, hρ]
  simp only [Category.assoc]
  rw [hwr, ← comp_whiskerRight_assoc, hν, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]

private instance isIso_freeι_zero (L : PointedSSet.{0}) : IsIso (freeι 0 L) := by
  rw [freeι_zero_eq_suspensionLevelIso]; infer_instance

private instance isIso_suspension_smashPowStructureMap (L : PointedSSet.{0}) (n : ℕ) :
    IsIso (((free 0).obj L).smashPowStructureMap n) := by
  have : IsIso (Functor.LaxMonoidal.μ (PointedSSet.smashPowFunctor PointedSSet.circle)
      (FiniteBijection.mk 1) (FiniteBijection.mk n)) := inferInstance
  have hcomp : IsIso (PointedSSet.circle.smashPow (Fin 1) ◁ (suspensionLevelIso L n).hom ≫
      ((free 0).obj L).dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n)) := by
    rw [suspensionLevelIso_hom_dayStructureMap]; infer_instance
  have : IsIso (((free 0).obj L).dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n)) :=
    IsIso.of_isIso_comp_left (PointedSSet.circle.smashPow (Fin 1) ◁ (suspensionLevelIso L n).hom) _
  rw [Mod.smashPowStructureMap_def]; infer_instance

/-- In degree `m = 0`, the comparison morphism
`θ_{0, L} : F_0^seq(L) ⟶ toSequentialSpectrum(F_0(L))` is an isomorphism in `SequentialSpectrum`
for every pointed simplicial set `L : PointedSSet.{0}`. -/
instance isIso_freeComparison_zero (L : PointedSSet.{0}) :
    IsIso ((freeComparison 0).app L) := by
  rw [SequentialPrespectrum.isIso_iff_isIso_app]
  intro n
  induction n with
  | zero =>
    rw [freeComparison_app, SequentialPrespectrum.freeDesc_app_self]; infer_instance
  | succ k ih =>
    rw [freeComparison_app, SequentialPrespectrum.freeDesc_app_succ_of_ge _ _ (Nat.zero_le k),
      ← freeComparison_app]
    have : IsIso ((toSequentialSpectrum.obj ((free 0).obj L)).structureMap k) := by
      rw [SequentialPrespectrum.forgetMod_obj, Mod.toSequentialPrespectrum_structureMap]
      infer_instance
    infer_instance

/-- The natural isomorphism `F_0^seq(L) ≅ toSequentialSpectrum(F_0(L))` identifying sequential and
symmetric suspension spectra for every `L : PointedSSet.{0}`. -/
noncomputable def freeComparisonZeroIso (L : PointedSSet.{0}) :
    (SequentialPrespectrum.free PointedSSet.circle 0).obj L ≅
      toSequentialSpectrum.obj ((free 0).obj L) :=
  asIso ((freeComparison 0).app L)

/-- Forward morphism of `freeComparisonZeroIso L`. -/
@[simp, grind =]
lemma freeComparisonZeroIso_hom (L : PointedSSet.{0}) :
    (freeComparisonZeroIso L).hom = (freeComparison 0).app L := rfl

private noncomputable def freeOneUnitProj :
    ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor.obj (FiniteBijection.mk 1) ⟶
      𝟙_ PointedSSet.{0} :=
  ((SymmetricSequence.freeEvaluationAdjunction 1).homEquiv (𝟙_ PointedSSet.{0})
    (.mk ((Functor.const FiniteBijection).obj (𝟙_ PointedSSet.{0})))).symm (𝟙 (𝟙_ PointedSSet.{0}))
  |> fun φ ↦ φ.natTrans.app (FiniteBijection.mk 1)

private lemma freeι_comp_freeOneUnitProj :
    SymmetricSequence.freeι 1 (𝟙_ PointedSSet.{0}) ≫ freeOneUnitProj = 𝟙 (𝟙_ PointedSSet.{0}) :=
  SymmetricSequence.freeι_comp_homEquiv_symm 1 (Y := .mk ((Functor.const FiniteBijection).obj _))
    (𝟙 (𝟙_ PointedSSet.{0}))

private lemma card_compl_of_card_eq_one {S : Finset (Fin 2)} (hS : S.card = 1) :
    Sᶜ.card = 1 := by
  have hc := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at hc; omega

private noncomputable def symmOneUnitLevelTwoLeg (S₀ : Finset (Fin 2)) (hS₀ : S₀.card = 1)
    (S : Finset (Fin (FiniteBijection.mk 2).len)) :
    SymmetricSequence.sphere.functor.obj (FiniteBijection.mk S.card) ⊗
      ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor.obj
        (FiniteBijection.mk Sᶜ.card) ⟶
      PointedSSet.circle :=
  if h : S = S₀ then
    (PointedSSet.circle.smashPowReindex (finCongr (h ▸ hS₀)) ⊗ₘ
      ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor.map
        (FiniteBijection.isoMk (finCongr (card_compl_of_card_eq_one (h ▸ hS₀)))).hom) ≫
      ((PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1)).hom ⊗ₘ freeOneUnitProj) ≫
      (ρ_ PointedSSet.circle).hom
  else
    SequentialPrespectrum.isTerminalBasepoint.from _ ≫ Under.mkIdInitial.to PointedSSet.circle

private noncomputable def symmOneUnitLevelTwoSep (S₀ : Finset (Fin 2)) (hS₀ : S₀.card = 1) :
    (DayFunctor.shuffleCofan SymmetricSequence.sphere
      ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).pt ⟶
      PointedSSet.circle :=
  (DayFunctor.isColimitShuffleCofan SymmetricSequence.sphere
    ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).desc
    (Cofan.mk PointedSSet.circle (symmOneUnitLevelTwoLeg S₀ hS₀))

private lemma shuffleCofan_inj_comp_symmOneUnitLevelTwoSep_self (S₀ : Finset (Fin 2))
    (hS₀ : S₀.card = 1) :
    (DayFunctor.shuffleCofan SymmetricSequence.sphere
        ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).inj S₀ ≫
      symmOneUnitLevelTwoSep S₀ hS₀ =
      (PointedSSet.circle.smashPowReindex (finCongr hS₀) ⊗ₘ
        ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor.map
          (FiniteBijection.isoMk (finCongr (card_compl_of_card_eq_one hS₀))).hom) ≫
        ((PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1)).hom ⊗ₘ freeOneUnitProj) ≫
        (ρ_ PointedSSet.circle).hom := by
  have hfac := (DayFunctor.isColimitShuffleCofan SymmetricSequence.sphere
    ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).fac
    (Cofan.mk PointedSSet.circle (symmOneUnitLevelTwoLeg S₀ hS₀)) ⟨S₀⟩
  have hleg : symmOneUnitLevelTwoLeg S₀ hS₀ S₀ = _ := dite_eq_left_of_eq_true (eq_true rfl)
  exact hfac.trans hleg

private lemma shuffleCofan_inj_comp_symmOneUnitLevelTwoSep_of_ne {S₀ S : Finset (Fin 2)}
    (hS₀ : S₀.card = 1) (hne : S ≠ S₀) :
    (DayFunctor.shuffleCofan SymmetricSequence.sphere
        ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).inj S ≫
      symmOneUnitLevelTwoSep S₀ hS₀ =
      SequentialPrespectrum.isTerminalBasepoint.from _ ≫
        Under.mkIdInitial.to PointedSSet.circle := by
  have hfac := (DayFunctor.isColimitShuffleCofan SymmetricSequence.sphere
    ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).fac
    (Cofan.mk PointedSSet.circle (symmOneUnitLevelTwoLeg S₀ hS₀)) ⟨S⟩
  have hleg : symmOneUnitLevelTwoLeg S₀ hS₀ S = _ := dite_eq_right_of_eq_false (eq_false hne)
  exact hfac.trans hleg

private noncomputable def symmOneUnitSummandGen (S : Finset (Fin 2)) (hSc : Sᶜ.card = 1) :
    (SymmetricSequence.sphere.functor.obj (FiniteBijection.mk S.card) ⊗
      ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor.obj
        (FiniteBijection.mk Sᶜ.card)).right.obj (op ⦋1⦌) :=
  PointedSSet.smashMk (PointedSSet.smashPowMk fun _ ↦ simplicialCircleLoop)
    ((((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor.map
      (FiniteBijection.isoMk (finCongr hSc.symm)).hom).right.app (op ⦋1⦌)
      ((SymmetricSequence.freeι 1 (𝟙_ PointedSSet.{0})).right.app (op ⦋1⦌)
        (PointedSSet.tensorUnitSimplex (op ⦋1⦌))))

private noncomputable def symmOneUnitSummandLoop (S : Finset (Fin 2)) (hSc : Sᶜ.card = 1) :
    ((evaluation 2).obj ((free 1).obj (𝟙_ PointedSSet.{0}))).right.obj (op ⦋1⦌) :=
  ((DayFunctor.shuffleCofan SymmetricSequence.sphere
    ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).inj
    S).right.app (op ⦋1⦌) (symmOneUnitSummandGen S hSc)

private lemma symmOneUnitLevelTwoSep_summandLoop_self (S : Finset (Fin 2)) (hS : S.card = 1) :
    (symmOneUnitLevelTwoSep S hS).right.app (op ⦋1⦌)
      (symmOneUnitSummandLoop S (card_compl_of_card_eq_one hS)) = simplicialCircleLoop := by
  let hSc := card_compl_of_card_eq_one hS
  have hcomp := (PointedSSet.comp_right_app_apply
    ((DayFunctor.shuffleCofan SymmetricSequence.sphere
      ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).inj S)
    (symmOneUnitLevelTwoSep S hS) (op ⦋1⦌) (symmOneUnitSummandGen S hSc)).symm
  rw [shuffleCofan_inj_comp_symmOneUnitLevelTwoSep_self S hS] at hcomp
  refine hcomp.trans ((PointedSSet.comp_right_app_apply _ _ (op ⦋1⦌) _).trans
    ((PointedSSet.comp_right_app_apply _ _ (op ⦋1⦌) _).trans ?_))
  refine (congrArg ((ρ_ PointedSSet.circle).hom.right.app (op ⦋1⦌))
    ((congrArg (((PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1)).hom ⊗ₘ
      freeOneUnitProj).right.app (op ⦋1⦌))
        (PointedSSet.tensorHom_app_smashMk _ _ _ _)).trans
      (PointedSSet.tensorHom_app_smashMk _ _ _ _))).trans ?_
  have hs : (PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1)).hom.right.app (op ⦋1⦌)
      ((PointedSSet.circle.smashPowReindex (finCongr hS)).right.app (op ⦋1⦌)
        (PointedSSet.smashPowMk fun _ ↦ simplicialCircleLoop)) = simplicialCircleLoop := by
    rw [PointedSSet.smashPowReindex_app_smashPowMk,
      PointedSSet.smashPowUniqueIso_hom_app_smashPowMk]
    rfl
  have hf : freeOneUnitProj.right.app (op ⦋1⦌)
      ((((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor.map
        (FiniteBijection.isoMk (finCongr hSc)).hom).right.app (op ⦋1⦌)
        ((((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor.map
          (FiniteBijection.isoMk (finCongr hSc.symm)).hom).right.app (op ⦋1⦌)
          ((SymmetricSequence.freeι 1 (𝟙_ PointedSSet.{0})).right.app (op ⦋1⦌)
            (PointedSSet.tensorUnitSimplex (op ⦋1⦌))))) =
      PointedSSet.tensorUnitSimplex (op ⦋1⦌) := by
    let F1 := ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})).functor
    have hiso : F1.map (FiniteBijection.isoMk (finCongr hSc.symm)).hom ≫
        F1.map (FiniteBijection.isoMk (finCongr hSc)).hom = 𝟙 _ := by
      rw [← F1.map_comp]
      have he : (FiniteBijection.isoMk (finCongr hSc.symm)).hom ≫
          (FiniteBijection.isoMk (finCongr hSc)).hom = 𝟙 (FiniteBijection.mk 1) := by
        ext i; simp
      exact he ▸ F1.map_id (FiniteBijection.mk 1)
    have hchain : SymmetricSequence.freeι 1 (𝟙_ PointedSSet.{0}) ≫
        (F1.map (FiniteBijection.isoMk (finCongr hSc.symm)).hom ≫
          F1.map (FiniteBijection.isoMk (finCongr hSc)).hom) ≫
        freeOneUnitProj = 𝟙 (𝟙_ PointedSSet.{0}) := by
      rw [hiso, Category.id_comp, freeι_comp_freeOneUnitProj]
    exact ((PointedSSet.comp_right_app_apply _ freeOneUnitProj (op ⦋1⦌) _).symm.trans
      (congrArg (freeOneUnitProj.right.app (op ⦋1⦌))
        ((PointedSSet.comp_right_app_apply _ _ (op ⦋1⦌) _).symm.trans
          (PointedSSet.comp_right_app_apply (SymmetricSequence.freeι 1 (𝟙_ PointedSSet.{0})) _
            (op ⦋1⦌) _).symm))).trans
      (congr_hom (congr_app (congrArg Under.Hom.right hchain) (op ⦋1⦌))
        (PointedSSet.tensorUnitSimplex (op ⦋1⦌)))
  exact (congrArg ((ρ_ PointedSSet.circle).hom.right.app (op ⦋1⦌))
    (congrArg₂ PointedSSet.smashMk hs hf)).trans
    (PointedSSet.rightUnitor_hom_app_smashMk
      (X := PointedSSet.circle) (n := op ⦋1⦌) simplicialCircleLoop)

private lemma symmOneUnitLevelTwo_three_distinct :
    ∃ x₀ x₁ x₂ : ((evaluation 2).obj ((free 1).obj (𝟙_ PointedSSet.{0}))).right.obj (op ⦋1⦌),
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ := by
  let E2 := (evaluation 2).obj ((free 1).obj (𝟙_ PointedSSet.{0}))
  let A₀ : Finset (Fin 2) := {0}
  let A₁ : Finset (Fin 2) := {1}
  have hA₀ : A₀.card = 1 := Finset.card_singleton 0
  have hA₁ : A₁.card = 1 := Finset.card_singleton 1
  let x₀ : E2.right.obj (op ⦋1⦌) := E2.point (op ⦋1⦌)
  let x₁ := symmOneUnitSummandLoop A₀ (card_compl_of_card_eq_one hA₀)
  let x₂ := symmOneUnitSummandLoop A₁ (card_compl_of_card_eq_one hA₁)
  have hx₁_sep₀ := symmOneUnitLevelTwoSep_summandLoop_self A₀ hA₀
  have hx₂_sep₁ := symmOneUnitLevelTwoSep_summandLoop_self A₁ hA₁
  have hx₂_sep₀ : (symmOneUnitLevelTwoSep A₀ hA₀).right.app (op ⦋1⦌) x₂ =
      PointedSSet.circle.point (op ⦋1⦌) := by
    have hcomp := (PointedSSet.comp_right_app_apply
      ((DayFunctor.shuffleCofan SymmetricSequence.sphere
        ((SymmetricSequence.free 1).obj (𝟙_ PointedSSet.{0})) (FiniteBijection.mk 2)).inj A₁)
      (symmOneUnitLevelTwoSep A₀ hA₀) (op ⦋1⦌)
      (symmOneUnitSummandGen A₁ (card_compl_of_card_eq_one hA₁))).symm
    rw [shuffleCofan_inj_comp_symmOneUnitLevelTwoSep_of_ne hA₀ (by decide)] at hcomp
    refine hcomp.trans ?_
    rw [PointedSSet.comp_right_app_apply]
    let pt₀ : PointedSSet.{0} := Under.mk (𝟙 (Δ[0] : SSet.{0}))
    have hpt : (SequentialPrespectrum.isTerminalBasepoint.from _).right.app (op ⦋1⦌)
        (symmOneUnitSummandGen A₁ (card_compl_of_card_eq_one hA₁)) = pt₀.point (op ⦋1⦌) :=
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
    rw [hpt, PointedSSet.app_point]
  refine ⟨x₀, x₁, x₂, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact circleLoop_ne_point (hx₁_sep₀.symm.trans
      ((congrArg ((symmOneUnitLevelTwoSep A₀ hA₀).right.app (op ⦋1⦌)) h.symm).trans
        (PointedSSet.app_point (symmOneUnitLevelTwoSep A₀ hA₀) (op ⦋1⦌))))
  · exact circleLoop_ne_point (hx₂_sep₁.symm.trans
      ((congrArg ((symmOneUnitLevelTwoSep A₁ hA₁).right.app (op ⦋1⦌)) h.symm).trans
        (PointedSSet.app_point (symmOneUnitLevelTwoSep A₁ hA₁) (op ⦋1⦌))))
  · exact circleLoop_ne_point (hx₁_sep₀.symm.trans
      ((congrArg ((symmOneUnitLevelTwoSep A₀ hA₀).right.app (op ⦋1⦌)) h).trans hx₂_sep₀))

/-- In degree `m = 1` at `S⁰ = 𝟙_ PointedSSet.{0}`, the comparison morphism
`θ_{1, S⁰} : F_1^seq(S⁰) ⟶ toSequentialSpectrum(F_1(S⁰))` is *not* an isomorphism in
`SequentialSpectrum`: in degree `2`, `F_1^seq(S⁰)₂ ≅ S¹` has only two `1`-simplices whereas
`F_1(S⁰)₂` has at least three. -/
theorem not_isIso_freeComparison_one_unit :
    ¬ IsIso ((freeComparison 1).app (𝟙_ PointedSSet.{0})) := by
  intro hIso
  have : IsIso (((freeComparison 1).app (𝟙_ PointedSSet.{0})).app 2) :=
    (SequentialPrespectrum.isIso_iff_isIso_app _).1 hIso 2
  let seqIso : ((SequentialPrespectrum.free PointedSSet.circle 1).obj
      (𝟙_ PointedSSet.{0})).level 2 ≅ PointedSSet.circle :=
    eqToIso (by
      rw [SequentialPrespectrum.free_obj,
        SequentialPrespectrum.freeObj_level_succ_of_ge PointedSSet.circle 1 _ (le_refl 1),
        SequentialPrespectrum.freeObj_level_self]) ≪≫
      ρ_ PointedSSet.circle
  let ePointed : PointedSSet.circle ≅
      (toSequentialSpectrum.obj ((free 1).obj (𝟙_ PointedSSet.{0}))).level 2 :=
    seqIso.symm ≪≫ asIso (((freeComparison 1).app (𝟙_ PointedSSet.{0})).app 2)
  let invApp := ePointed.inv.right.app (op ⦋1⦌)
  have hleft (z : ((evaluation 2).obj ((free 1).obj (𝟙_ PointedSSet.{0}))).right.obj (op ⦋1⦌)) :
      ePointed.hom.right.app (op ⦋1⦌) (invApp z) = z := by
    have hcomp := congr_hom (congr_app (congrArg Under.Hom.right ePointed.inv_hom_id) (op ⦋1⦌)) z
    rwa [Under.comp_right, NatTrans.comp_app, types_comp_apply, Under.id_right, NatTrans.id_app,
      types_id_apply] at hcomp
  have hinj : Function.Injective invApp := Function.LeftInverse.injective hleft
  obtain ⟨x₀, x₁, x₂, h01, h02, h12⟩ := symmOneUnitLevelTwo_three_distinct
  rcases circle_one_simplex_eq_point_or_circleLoop (invApp x₀) with c0 | c0 <;>
    rcases circle_one_simplex_eq_point_or_circleLoop (invApp x₁) with c1 | c1 <;>
    rcases circle_one_simplex_eq_point_or_circleLoop (invApp x₂) with c2 | c2 <;>
    first
    | exact h01 (hinj (c0.trans c1.symm))
    | exact h02 (hinj (c0.trans c2.symm))
    | exact h12 (hinj (c1.trans c2.symm))

end SymmetricSpectrum

end TauCeti
