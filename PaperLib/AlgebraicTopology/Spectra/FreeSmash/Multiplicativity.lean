module

public import PaperLib.AlgebraicTopology.Spectra.FreeSmash.Shift
public import TauCeti.AlgebraicTopology.Spectra.StructureMap

/-!
# Adjoint Structure Maps of Shift/Function Spectra and Free Smash Multiplicativity

This module computes the adjoint structure maps of higher free function spectra
`Hom_S(F_m(K), E)`, cotensors `E^K`, and `m`-fold shift spectra `sh_m E`, and proves the balanced
smash multiplicativity isomorphism `F_m(K) ∧_S F_n(L) ≅ F_{m+n}(K ∧ L)` together with its
naturality, universal property, and specialization to suspension spectra
`F_0(K) ∧_S F_0(L) ≅ F_0(K ∧ L)`.

## Main declarations

* `TauCeti.SymmetricSpectrum.uncurry_smashPowStructureMap_comp_freeInternalHomLevelIso_hom`,
  `TauCeti.SymmetricSpectrum.freeInternalHom_smashPowAdjointStructureMap`,
  `TauCeti.SymmetricSpectrum.cotensor_smashPowAdjointStructureMap`,
  `TauCeti.SymmetricSpectrum.shift_smashPowAdjointStructureMap`: structure and adjoint structure
  maps of higher free function spectra, cotensors, and shifts.
* `TauCeti.SymmetricSpectrum.freeSmashHomEquiv`, `TauCeti.SymmetricSpectrum.freeSmashIso`,
  `TauCeti.SymmetricSpectrum.freeSmashHomEquiv_eq_inv_comp`,
  `TauCeti.SymmetricSpectrum.freeSmashHomEquiv_symm_eq_hom_comp`,
  `TauCeti.SymmetricSpectrum.eq_freeSmashIso_inv_of_forall_comp_eq`,
  `TauCeti.SymmetricSpectrum.eq_freeSmashIso_hom_of_forall_comp_eq`,
  `TauCeti.SymmetricSpectrum.freeSmashIso_hom_naturality`,
  `TauCeti.SymmetricSpectrum.suspensionSmashIso`: balanced smash multiplicativity
  `F_m(K) ∧_S F_n(L) ≅ F_{m+n}(K ∧ L)` and strong monoidal multiplicativity of suspension spectra.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace SymmetricSpectrum

open FiniteBijection
open scoped DayFunctor MonObj

/-! ### Adjoint structure maps of higher free function spectra, cotensors, and shifts -/

private lemma uncurry_smashPowStructureMap_freeInternalHom_gen (m : ℕ) (K : PointedSSet.{0}) :
    freeι m K ▷ SymmetricSequence.sphere.functor.obj (mk 1) ≫
      (DayFunctor.η ((free m).obj K).X SymmetricSequence.sphere).app (mk m, mk 1) ≫
      ((β_ SymmetricSequence.sphere ((free m).obj K).X).inv ≫
        γ[SymmetricSequence.sphere, ((free m).obj K).X]).natTrans.app (mk m ⊗ mk 1) =
    (β_ K (SymmetricSequence.sphere.functor.obj (mk 1))).hom ≫
      SymmetricSequence.sphere.functor.obj (mk 1) ◁ freeι m K ≫
      (DayFunctor.η SymmetricSequence.sphere ((free m).obj K).X).app (mk 1, mk m) ≫
      γ[SymmetricSequence.sphere, ((free m).obj K).X].natTrans.app (mk 1 ⊗ mk m) ≫
      ((free m).obj K).X.functor.map (β_ (mk 1) (mk m)).hom := by
  let S : SymmetricSequence.{0} := SymmetricSequence.sphere
  let Fm : SymmetricSpectrum := (free m).obj K
  have hbr := DayFunctor.η_app_comp_braiding_inv_natTrans_app S Fm.X (mk m) (mk 1)
  have hs1 : (β_ (mk m) (mk 1)).inv = (β_ (mk 1) (mk m)).hom :=
    (SymmetricCategory.braiding_swap_eq_inv_braiding (mk m) (mk 1)).symm
  have hs2 : (β_ (S.functor.obj (mk 1)) (Fm.X.functor.obj (mk m))).inv =
      (β_ (Fm.X.functor.obj (mk m)) (S.functor.obj (mk 1))).hom :=
    (SymmetricCategory.braiding_swap_eq_inv_braiding
      (S.functor.obj (mk 1)) (Fm.X.functor.obj (mk m))).symm
  have hγ : (S ⊗ Fm.X).functor.map (β_ (mk 1) (mk m)).hom ≫ γ[S, Fm.X].natTrans.app (mk m ⊗ mk 1) =
      γ[S, Fm.X].natTrans.app (mk 1 ⊗ mk m) ≫ Fm.X.functor.map (β_ (mk 1) (mk m)).hom :=
    γ[S, Fm.X].natTrans.naturality (β_ (mk 1) (mk m)).hom
  rw [DayFunctor.comp_natTrans, NatTrans.comp_app, reassoc_of% hbr, hs1, hs2, hγ,
    ← BraidedCategory.braiding_naturality_left_assoc]

private lemma uncurry_smashPowStructureMap_freeInternalHom_lin (m : ℕ) (K : PointedSSet.{0})
    (E : SymmetricSpectrum) (n : ℕ) :
    let S := SymmetricSequence.sphere; let Fm := (free m).obj K; let H := (Mod.ihom Fm).obj E
    let S1 := S.functor.obj (mk 1); let Fmm := Fm.X.functor.obj (mk m)
    let Hn := H.functor.obj (mk n); let ev := MonoidalClosed.uncurry (Mod.ihomι Fm E)
    S1 ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫ S1 ◁ ev.natTrans.app (mk (m + n)) ≫
      (DayFunctor.η S E.X).app (mk 1, mk (m + n)) ≫ γ[S, E.X].natTrans.app (mk (1 + (m + n))) ≫
      E.X.functor.map (blockTransposition 1 m n).hom =
    (α_ S1 Fmm Hn).inv ≫ (DayFunctor.η S Fm.X).app (mk 1, mk m) ▷ Hn ≫
      γ[S, Fm.X].natTrans.app (mk 1 ⊗ mk m) ▷ Hn ≫ (DayFunctor.η Fm.X H).app (mk 1 ⊗ mk m, mk n) ≫
      (Fm.X ⊗ H).functor.map ((β_ (mk 1) (mk m)).hom ▷ mk n ≫ (α_ (mk m) (mk 1) (mk n)).hom) ≫
      ev.natTrans.app (mk (m + (1 + n))) := by
  let S : SymmetricSequence.{0} := SymmetricSequence.sphere
  let Fm : SymmetricSpectrum := (free m).obj K; let H : SymmetricSequence.{0} := (Mod.ihom Fm).obj E
  let S1 : PointedSSet.{0} := S.functor.obj (mk 1)
  let Fmm : PointedSSet.{0} := Fm.X.functor.obj (mk m)
  let Hn : PointedSSet.{0} := H.functor.obj (mk n)
  let ev : Fm.X ⊗ H ⟶ E.X := MonoidalClosed.uncurry (Mod.ihomι Fm E)
  have hlin := congrArg (fun w : S ⊗ (Fm.X ⊗ H) ⟶ E.X ↦
    S1 ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫ (DayFunctor.η S (Fm.X ⊗ H)).app
      (mk 1, mk m ⊗ mk n) ≫
    w.natTrans.app (mk 1 ⊗ (mk m ⊗ mk n)))
    (Mod.smul_comp_uncurry_ihomι Fm E)
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at hlin
  let smulFm : S ⊗ Fm.X ⟶ Fm.X := γ[S, Fm.X]
  have hαs := (smulFm ▷ H).natTrans.naturality (α_ (mk 1) (mk m) (mk n)).hom
  have hwr2 := DayFunctor.η_app_comp_whiskerRight_natTrans_app smulFm H (mk 1 ⊗ mk m) (mk n)
  have hwl2 := DayFunctor.η_app_comp_whiskerLeft_natTrans_app S ev (mk 1) (mk m ⊗ mk n)
  rw [reassoc_of% (DayFunctor.whiskerLeft_η_app_comp_η_app_comp_associator_inv_natTrans_app
      S Fm.X H (mk 1) (mk m) (mk n)),
    reassoc_of% hαs, reassoc_of% hwr2] at hlin
  change (α_ S1 Fmm Hn).inv ≫ (DayFunctor.η S Fm.X).app (mk 1, mk m) ▷ Hn ≫
      γ[S, Fm.X].natTrans.app (mk 1 ⊗ mk m) ▷ Hn ≫ (DayFunctor.η Fm.X H).app (mk 1 ⊗ mk m, mk n) ≫
      (Fm.X ⊗ H).functor.map (α_ (mk 1) (mk m) (mk n)).hom ≫ ev.natTrans.app (mk (1 + (m + n))) =
    S1 ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫ ((DayFunctor.η S (Fm.X ⊗ H)).app
          (mk 1, mk m ⊗ mk n) ≫
        (S ◁ ev).natTrans.app (mk 1 ⊗ (mk m ⊗ mk n))) ≫
      γ[S, E.X].natTrans.app (mk (1 + (m + n))) at hlin
  rw [hwl2, Category.assoc] at hlin
  have hlin' := congrArg (· ≫ E.X.functor.map (blockTransposition 1 m n).hom) hlin.symm
  simp only [Category.assoc] at hlin'
  have hev_bt : (Fm.X ⊗ H).functor.map (α_ (mk 1) (mk m) (mk n)).hom ≫
      ev.natTrans.app (mk (1 + (m + n))) ≫
      E.X.functor.map (blockTransposition 1 m n).hom = (Fm.X ⊗ H).functor.map
        ((β_ (mk 1) (mk m)).hom ▷ mk n ≫ (α_ (mk m) (mk 1) (mk n)).hom) ≫
      ev.natTrans.app (mk (m + (1 + n))) := by
    rw [← ev.natTrans.naturality (blockTransposition 1 m n).hom,
      ← Functor.map_comp_assoc, blockTransposition_hom, Iso.hom_inv_id_assoc]
  rwa [hev_bt] at hlin'

private lemma uncurry_smashPowStructureMap_freeInternalHom_red (m : ℕ) (K : PointedSSet.{0})
    (E : SymmetricSpectrum) (n : ℕ) :
    let S := SymmetricSequence.sphere; let Fm := (free m).obj K; let H := (Mod.ihom Fm).obj E
    let S1 := S.functor.obj (mk 1); let Fmm := Fm.X.functor.obj (mk m)
    let Hn := H.functor.obj (mk n); let ev := MonoidalClosed.uncurry (Mod.ihomι Fm E)
    (α_ K S1 Hn).inv ≫ (β_ K S1).hom ▷ Hn ≫ (α_ S1 K Hn).hom ≫ S1 ◁ (freeι m K ▷ Hn) ≫
      S1 ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫ S1 ◁ ev.natTrans.app (mk (m + n)) ≫
      (DayFunctor.η S E.X).app (mk 1, mk (m + n)) ≫ γ[S, E.X].natTrans.app (mk (1 + (m + n))) ≫
      E.X.functor.map (blockTransposition 1 m n).hom =
    freeι m K ▷ (S1 ⊗ Hn) ≫ Fmm ◁ (DayFunctor.η S H).app (mk 1, mk n) ≫
      Fmm ◁ (((Mod.internalHom Fm).obj E).mod.smul).natTrans.app (mk (1 + n)) ≫
      (DayFunctor.η Fm.X H).app (mk m, mk (1 + n)) ≫ ev.natTrans.app (mk (m + (1 + n))) := by
  let S : SymmetricSequence.{0} := SymmetricSequence.sphere
  let Fm : SymmetricSpectrum := (free m).obj K; let H : SymmetricSequence.{0} := (Mod.ihom Fm).obj E
  let S1 : PointedSSet.{0} := S.functor.obj (mk 1)
  let Fmm : PointedSSet.{0} := Fm.X.functor.obj (mk m)
  let Hn : PointedSSet.{0} := H.functor.obj (mk n)
  let ev : Fm.X ⊗ H ⟶ E.X := MonoidalClosed.uncurry (Mod.ihomι Fm E)
  have hgenH : freeι m K ▷ (S1 ⊗ Hn) ≫ (α_ Fmm S1 Hn).inv ≫
      (DayFunctor.η Fm.X S).app (mk m, mk 1) ▷ Hn ≫ (((β_ S Fm.X).inv ≫ γ[S, Fm.X]).natTrans.app
        (mk m ⊗ mk 1)) ▷ Hn =
      (α_ K S1 Hn).inv ≫ (β_ K S1).hom ▷ Hn ≫ (α_ S1 K Hn).hom ≫ S1 ◁ (freeι m K ▷ Hn) ≫
      (α_ S1 Fmm Hn).inv ≫ (DayFunctor.η S Fm.X).app (mk 1, mk m) ▷ Hn ≫
      γ[S, Fm.X].natTrans.app (mk 1 ⊗ mk m) ▷ Hn ≫
      Fm.X.functor.map (β_ (mk 1) (mk m)).hom ▷ Hn := by
    have hgen_w := congrArg (fun g ↦ (α_ K S1 Hn).inv ≫ (g ▷ Hn))
      (uncurry_smashPowStructureMap_freeInternalHom_gen m K)
    simp only [comp_whiskerRight] at hgen_w
    have hmid : (S1 ◁ freeι m K) ▷ Hn =
        (α_ S1 K Hn).hom ≫ S1 ◁ (freeι m K ▷ Hn) ≫ (α_ S1 Fmm Hn).inv :=
      (Iso.eq_comp_inv (α_ S1 Fmm Hn)).mpr (associator_naturality_middle S1 (freeι m K) Hn)
    rw [associator_inv_naturality_left_assoc, hgen_w, reassoc_of% hmid]
  have hsmul : (DayFunctor.η Fm.X (S ⊗ H)).app (mk m, mk 1 ⊗ mk n) ≫
      (Fm.X ◁ (((Mod.internalHom Fm).obj E).mod.smul)).natTrans.app (mk m ⊗ (mk 1 ⊗ mk n)) =
      Fmm ◁ (((Mod.internalHom Fm).obj E).mod.smul).natTrans.app (mk (1 + n)) ≫
        (DayFunctor.η Fm.X H).app (mk m, mk (1 + n)) :=
    DayFunctor.η_app_comp_whiskerLeft_natTrans_app Fm.X (((Mod.internalHom Fm).obj E).mod.smul)
      (mk m) (mk 1 ⊗ mk n)
  have hmod := congrArg (fun w : Fm.X ⊗ (S ⊗ H) ⟶ E.X ↦ (DayFunctor.η Fm.X (S ⊗ H)).app
      (mk m, mk 1 ⊗ mk n) ≫ w.natTrans.app (mk m ⊗ (mk 1 ⊗ mk n)))
    (Mod.whiskerLeft_internalHom_smul_comp_uncurry_ihomι Fm E)
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at hmod
  have htail : Fmm ◁ (((Mod.internalHom Fm).obj E).mod.smul).natTrans.app (mk (1 + n)) ≫
      (DayFunctor.η Fm.X H).app (mk m, mk (1 + n)) ≫
      ev.natTrans.app (mk (m + (1 + n))) = (DayFunctor.η Fm.X (S ⊗ H)).app (mk m, mk 1 ⊗ mk n) ≫
      (α_ Fm.X S H).inv.natTrans.app (mk m ⊗ (mk 1 ⊗ mk n)) ≫
      (((β_ S Fm.X).inv ≫ γ[S, Fm.X]) ▷ H).natTrans.app (mk m ⊗ (mk 1 ⊗ mk n)) ≫
      ev.natTrans.app (mk (m + (1 + n))) := by rw [← reassoc_of% hsmul]; exact hmod
  have hα_nat : ((Fm.X ⊗ S) ⊗ H).functor.map (α_ (mk m) (mk 1) (mk n)).hom ≫
      (((β_ S Fm.X).inv ≫ γ[S, Fm.X]) ▷ H).natTrans.app (mk m ⊗ (mk 1 ⊗ mk n)) =
      (((β_ S Fm.X).inv ≫ γ[S, Fm.X]) ▷ H).natTrans.app ((mk m ⊗ mk 1) ⊗ mk n) ≫
      (Fm.X ⊗ H).functor.map
        (α_ (mk m) (mk 1) (mk n)).hom :=
    (((β_ S Fm.X).inv ≫ γ[S, Fm.X]) ▷ H).natTrans.naturality (α_ (mk m) (mk 1) (mk n)).hom
  have hwr_smul : (DayFunctor.η (Fm.X ⊗ S) H).app (mk m ⊗ mk 1, mk n) ≫
      (((β_ S Fm.X).inv ≫ γ[S, Fm.X]) ▷ H).natTrans.app ((mk m ⊗ mk 1) ⊗ mk n) =
      (((β_ S Fm.X).inv ≫ γ[S, Fm.X]).natTrans.app (mk m ⊗ mk 1)) ▷ Hn ≫ (DayFunctor.η Fm.X H).app
        (mk m ⊗ mk 1, mk n) :=
    DayFunctor.η_app_comp_whiskerRight_natTrans_app ((β_ S Fm.X).inv ≫ γ[S, Fm.X]) H
      (mk m ⊗ mk 1) (mk n)
  have hηβ : Fm.X.functor.map (β_ (mk 1) (mk m)).hom ▷ Hn ≫ (DayFunctor.η Fm.X H).app
        (mk m ⊗ mk 1, mk n) =
      (DayFunctor.η Fm.X H).app (mk 1 ⊗ mk m, mk n) ≫ (Fm.X ⊗ H).functor.map
        ((β_ (mk 1) (mk m)).hom ▷ mk n) := by
    simpa [tensorHom_id] using (DayFunctor.η Fm.X H).naturality
      (((β_ (mk 1) (mk m)).hom, 𝟙 (mk n)) : (mk 1 ⊗ mk m, mk n) ⟶ (mk m ⊗ mk 1, mk n))
  dsimp only; symm
  rw [htail, reassoc_of% (DayFunctor.whiskerLeft_η_app_comp_η_app_comp_associator_inv_natTrans_app
      Fm.X S H (mk m) (mk 1) (mk n)),
    reassoc_of% hα_nat, reassoc_of% hwr_smul, reassoc_of% hgenH, reassoc_of% hηβ,
    ← Functor.map_comp_assoc]
  exact congrArg ((α_ K S1 Hn).inv ≫ (β_ K S1).hom ▷ Hn ≫ (α_ S1 K Hn).hom ≫
    S1 ◁ (freeι m K ▷ Hn) ≫ ·) (uncurry_smashPowStructureMap_freeInternalHom_lin m K E n).symm

/-- Uncurried structure map of `Hom_S(F_m(K), E)` under `freeInternalHomLevelIso`. -/
lemma uncurry_smashPowStructureMap_comp_freeInternalHomLevelIso_hom (m : ℕ)
    (K : PointedSSet.{0}) (E : SymmetricSpectrum) (n : ℕ) :
    MonoidalClosed.uncurry (((Mod.internalHom ((free m).obj K)).obj E).smashPowStructureMap n ≫
          (freeInternalHomLevelIso m K E (1 + n)).hom) =
      (α_ K PointedSSet.circle
          ((evaluation n).obj ((Mod.internalHom ((free m).obj K)).obj E))).inv ≫
        (β_ K PointedSSet.circle).hom ▷
          (evaluation n).obj ((Mod.internalHom ((free m).obj K)).obj E) ≫
        (α_ PointedSSet.circle K
          ((evaluation n).obj ((Mod.internalHom ((free m).obj K)).obj E))).hom ≫
        PointedSSet.circle ◁ MonoidalClosed.uncurry (freeInternalHomLevelIso m K E n).hom ≫
        E.smashPowStructureMap (m + n) ≫ E.X.functor.map (blockTransposition 1 m n).hom := by
  let S : SymmetricSequence.{0} := SymmetricSequence.sphere
  let Fm : SymmetricSpectrum := (free m).obj K; let H : SymmetricSequence.{0} := (Mod.ihom Fm).obj E
  let Hn : PointedSSet.{0} := H.functor.obj (mk n); let S1 : PointedSSet.{0} := S.functor.obj (mk 1)
  let Fmm : PointedSSet.{0} := Fm.X.functor.obj (mk m)
  let ev : Fm.X ⊗ H ⟶ E.X := MonoidalClosed.uncurry (Mod.ihomι Fm E)
  let u : PointedSSet.circle ⟶ S1 := (PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1)).inv
  have hpre : (α_ K PointedSSet.circle Hn).inv ≫ (β_ K PointedSSet.circle).hom ▷ Hn ≫
      (α_ PointedSSet.circle K Hn).hom ≫ PointedSSet.circle ◁ (freeι m K ▷ Hn) ≫
      PointedSSet.circle ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫
      PointedSSet.circle ◁ ev.natTrans.app (mk (m + n)) ≫ u ▷ E.X.functor.obj (mk (m + n)) =
      (K ◁ (u ▷ Hn)) ≫ (α_ K S1 Hn).inv ≫ (β_ K S1).hom ▷ Hn ≫ (α_ S1 K Hn).hom ≫
      S1 ◁ (freeι m K ▷ Hn) ≫ S1 ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫
      S1 ◁ ev.natTrans.app (mk (m + n)) := by
    have hw3 : PointedSSet.circle ◁ ev.natTrans.app (mk (m + n)) ≫
        u ▷ E.X.functor.obj (mk (m + n)) = u ▷ (Fm.X ⊗ H).functor.obj (mk (m + n)) ≫
        S1 ◁ ev.natTrans.app (mk (m + n)) :=
      whisker_exchange u (ev.natTrans.app (mk (m + n)))
    have hw2 : PointedSSet.circle ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫
        u ▷ (Fm.X ⊗ H).functor.obj (mk (m + n)) = u ▷ (Fmm ⊗ Hn) ≫
          S1 ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) :=
      whisker_exchange u ((DayFunctor.η Fm.X H).app (mk m, mk n))
    have hw1 : PointedSSet.circle ◁ (freeι m K ▷ Hn) ≫ u ▷ (Fmm ⊗ Hn) =
        u ▷ (K ⊗ Hn) ≫ S1 ◁ (freeι m K ▷ Hn) := whisker_exchange u (freeι m K ▷ Hn)
    have hbr_u : (α_ K PointedSSet.circle Hn).inv ≫ (β_ K PointedSSet.circle).hom ▷ Hn ≫
        (α_ PointedSSet.circle K Hn).hom ≫ u ▷ (K ⊗ Hn) =
        (K ◁ (u ▷ Hn)) ≫ (α_ K S1 Hn).inv ≫ (β_ K S1).hom ▷ Hn ≫ (α_ S1 K Hn).hom := by
      rw [← associator_naturality_left, ← comp_whiskerRight_assoc,
        (BraidedCategory.braiding_naturality_right K u).symm, comp_whiskerRight_assoc,
        associator_inv_naturality_middle_assoc]
    rw [hw3, reassoc_of% hw2, reassoc_of% hw1, reassoc_of% hbr_u]
  rw [MonoidalClosed.uncurry_natural_left, uncurry_freeInternalHomLevelIso_hom,
    uncurry_freeInternalHomLevelIso_hom, Mod.smashPowStructureMap_def,
    Mod.smashPowStructureMap_def, Mod.dayStructureMap_def, Mod.dayStructureMap_def]
  simp only [whiskerLeft_comp, Category.assoc]; symm
  have hcomb := congrArg (· ≫ (DayFunctor.η S E.X).app (mk 1, mk (m + n)) ≫
      γ[S, E.X].natTrans.app (mk (1 + (m + n))) ≫
      E.X.functor.map (blockTransposition 1 m n).hom) hpre
  simp only [Category.assoc] at hcomb
  have hred : (α_ K S1 Hn).inv ≫ (β_ K S1).hom ▷ Hn ≫ (α_ S1 K Hn).hom ≫ S1 ◁ (freeι m K ▷ Hn) ≫
      S1 ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫ S1 ◁ ev.natTrans.app (mk (m + n)) ≫
      (DayFunctor.η S E.X).app (mk 1, mk (m + n)) ≫ γ[S, E.X].natTrans.app (mk (1 + (m + n))) ≫
      E.X.functor.map (blockTransposition 1 m n).hom = freeι m K ▷ (S1 ⊗ Hn) ≫
      Fmm ◁ (DayFunctor.η S H).app (mk 1, mk n) ≫
      Fmm ◁ (((Mod.internalHom Fm).obj E).mod.smul).natTrans.app (mk (1 + n)) ≫
      (DayFunctor.η Fm.X H).app (mk m, mk (1 + n)) ≫ ev.natTrans.app (mk (m + (1 + n))) :=
    uncurry_smashPowStructureMap_freeInternalHom_red m K E n
  have hwe_b : (K ◁ (DayFunctor.η S H).app (mk 1, mk n)) ≫
      freeι m K ▷ (S ⊗ H).functor.obj (mk (1 + n)) = freeι m K ▷ (S1 ⊗ Hn) ≫
        Fmm ◁ (DayFunctor.η S H).app (mk 1, mk n) :=
    whisker_exchange (freeι m K) ((DayFunctor.η S H).app (mk 1, mk n))
  have hwe_c : (K ◁ (((Mod.internalHom Fm).obj E).mod.smul).natTrans.app (mk (1 + n))) ≫
        freeι m K ▷ H.functor.obj (mk (1 + n)) =
      freeι m K ▷ (S ⊗ H).functor.obj (mk (1 + n)) ≫
        Fmm ◁ (((Mod.internalHom Fm).obj E).mod.smul).natTrans.app (mk (1 + n)) :=
    whisker_exchange (freeι m K) ((((Mod.internalHom Fm).obj E).mod.smul).natTrans.app (mk (1 + n)))
  change (α_ K PointedSSet.circle Hn).inv ≫ (β_ K PointedSSet.circle).hom ▷ Hn ≫
      (α_ PointedSSet.circle K Hn).hom ≫ PointedSSet.circle ◁ (freeι m K ▷ Hn) ≫
      PointedSSet.circle ◁ (DayFunctor.η Fm.X H).app (mk m, mk n) ≫
      PointedSSet.circle ◁ ev.natTrans.app (mk (m + n)) ≫ u ▷ E.X.functor.obj (mk (m + n)) ≫
      (DayFunctor.η S E.X).app (mk 1, mk (m + n)) ≫ γ[S, E.X].natTrans.app (mk (1 + (m + n))) ≫
      E.X.functor.map (blockTransposition 1 m n).hom =
    (K ◁ (u ▷ Hn)) ≫ K ◁ (DayFunctor.η S H).app (mk 1, mk n) ≫
      K ◁ (((Mod.internalHom Fm).obj E).mod.smul).natTrans.app (mk (1 + n)) ≫
      freeι m K ▷ H.functor.obj (mk (1 + n)) ≫ (DayFunctor.η Fm.X H).app (mk m, mk (1 + n)) ≫
      ev.natTrans.app (mk (m + (1 + n)))
  rw [hcomb, hred, ← reassoc_of% hwe_b, ← reassoc_of% hwe_c]

/-- Adjoint structure map of `Hom_S(F_m(K), E)` under `freeInternalHomLevelIso`. -/
@[reassoc] theorem freeInternalHom_smashPowAdjointStructureMap (m : ℕ) (K : PointedSSet.{0})
    (E : SymmetricSpectrum) (n : ℕ) :
    ((Mod.internalHom ((free m).obj K)).obj E).smashPowAdjointStructureMap n ≫
        PointedSSet.loops.map (freeInternalHomLevelIso m K E (1 + n)).hom ≫
        (PointedSSet.ihomSwapIso PointedSSet.circle K ((evaluation (m + (1 + n))).obj E)).hom =
      (freeInternalHomLevelIso m K E n).hom ≫
        (ihom K).map (E.smashPowAdjointStructureMap (m + n) ≫ PointedSSet.loops.map
            (E.X.functor.map (blockTransposition 1 m n).hom)) := by
  apply MonoidalClosed.uncurry_injective; apply MonoidalClosed.uncurry_injective
  let g0 : (evaluation n).obj ((Mod.internalHom ((free m).obj K)).obj E) ⟶
      (ihom PointedSSet.circle).obj
        ((ihom K).obj ((evaluation (m + (1 + n))).obj E)) :=
    ((Mod.internalHom ((free m).obj K)).obj E).smashPowAdjointStructureMap n ≫
      (ihom PointedSSet.circle).map (freeInternalHomLevelIso m K E (1 + n)).hom
  let hbt : (ihom PointedSSet.circle).obj ((evaluation (1 + (m + n))).obj E) ⟶
      (ihom PointedSSet.circle).obj ((evaluation (m + (1 + n))).obj E) :=
    (ihom PointedSSet.circle).map (E.X.functor.map (blockTransposition 1 m n).hom)
  change MonoidalClosed.uncurry (MonoidalClosed.uncurry
    (g0 ≫ (PointedSSet.ihomSwapIso PointedSSet.circle K ((evaluation (m + (1 + n))).obj E)).hom)) =
    MonoidalClosed.uncurry (MonoidalClosed.uncurry ((freeInternalHomLevelIso m K E n).hom ≫
        (ihom K).map (E.smashPowAdjointStructureMap (m + n) ≫ hbt)))
  have hg0 : MonoidalClosed.uncurry g0 =
      ((Mod.internalHom ((free m).obj K)).obj E).smashPowStructureMap n ≫
        (freeInternalHomLevelIso m K E (1 + n)).hom := by
    rw [MonoidalClosed.uncurry_natural_right, Mod.uncurry_smashPowAdjointStructureMap]
  rw [PointedSSet.uncurry_uncurry_comp_ihomSwapIso_hom, hg0,
    uncurry_smashPowStructureMap_comp_freeInternalHomLevelIso_hom,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_right, Mod.uncurry_smashPowAdjointStructureMap]
  have hsym : (α_ PointedSSet.circle K
        ((evaluation n).obj ((Mod.internalHom ((free m).obj K)).obj E))).inv ≫
      (β_ PointedSSet.circle K).hom ▷ _ ≫ (α_ K PointedSSet.circle _).hom ≫
      (α_ K PointedSSet.circle _).inv ≫ (β_ K PointedSSet.circle).hom ▷ _ ≫
      (α_ PointedSSet.circle K _).hom = 𝟙 _ := by simp [← comp_whiskerRight_assoc]
  simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫
    PointedSSet.circle ◁ MonoidalClosed.uncurry (freeInternalHomLevelIso m K E n).hom ≫
    E.smashPowStructureMap (m + n) ≫ E.X.functor.map (blockTransposition 1 m n).hom) hsym

/-- Adjoint structure map of the cotensor spectrum `E^K` under `cotensorLevelIso`. -/
@[reassoc] theorem cotensor_smashPowAdjointStructureMap (K : PointedSSet.{0})
    (E : SymmetricSpectrum) (n : ℕ) :
    ((cotensor K).obj E).smashPowAdjointStructureMap n ≫
        PointedSSet.loops.map (cotensorLevelIso K E (1 + n)).hom ≫
        (PointedSSet.ihomSwapIso PointedSSet.circle K ((evaluation (1 + n)).obj E)).hom =
      (cotensorLevelIso K E n).hom ≫ (ihom K).map (E.smashPowAdjointStructureMap n) := by
  let L0 := ihom PointedSSet.circle; let l1 := E.X.functor.map (λ_ (mk (1 + n))).hom
  have h0 : (((cotensor K).obj E).smashPowAdjointStructureMap n ≫
      (L0.map (freeInternalHomLevelIso 0 K E (1 + n)).hom ≫
        (PointedSSet.ihomSwapIso PointedSSet.circle K ((evaluation (0 + (1 + n))).obj E)).hom)) ≫
      (ihom K).map (L0.map l1) = ((freeInternalHomLevelIso 0 K E n).hom ≫ (ihom K).map
        (E.smashPowAdjointStructureMap (0 + n) ≫
          L0.map (E.X.functor.map (blockTransposition 1 0 n).hom))) ≫
      (ihom K).map (L0.map l1) :=
    congrArg (· ≫ (ihom K).map (L0.map l1)) (freeInternalHom_smashPowAdjointStructureMap 0 K E n)
  have h1 : L0.map (cotensorLevelIso K E (1 + n)).hom ≫
      (PointedSSet.ihomSwapIso PointedSSet.circle K ((evaluation (1 + n)).obj E)).hom =
      (L0.map (freeInternalHomLevelIso 0 K E (1 + n)).hom ≫
        (PointedSSet.ihomSwapIso PointedSSet.circle K ((evaluation (0 + (1 + n))).obj E)).hom) ≫
        (ihom K).map (L0.map l1) := by
    rw [← freeInternalHomLevelIso_zero_comp_map_leftUnitor K E (1 + n), L0.map_comp,
      Category.assoc, Category.assoc]
    exact congrArg (L0.map (freeInternalHomLevelIso 0 K E (1 + n)).hom ≫ ·)
      (PointedSSet.ihomSwapIso_hom_naturality PointedSSet.circle K l1)
  change ((cotensor K).obj E).smashPowAdjointStructureMap n ≫
      (L0.map (cotensorLevelIso K E (1 + n)).hom ≫
        (PointedSSet.ihomSwapIso PointedSSet.circle K ((evaluation (1 + n)).obj E)).hom) = _
  have hmid : (E.smashPowAdjointStructureMap (0 + n) ≫
      L0.map (E.X.functor.map (blockTransposition 1 0 n).hom)) ≫ L0.map l1 =
      E.X.functor.map (λ_ (mk n)).hom ≫ E.smashPowAdjointStructureMap n := by
    rw [Category.assoc, ← L0.map_comp, ← E.X.functor.map_comp,
      blockTransposition_zero_middle_comp_leftUnitor]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, Mod.uncurry_smashPowAdjointStructureMap,
      MonoidalClosed.uncurry_natural_left, Mod.uncurry_smashPowAdjointStructureMap,
      Mod.smashPowStructureMap_def, Mod.smashPowStructureMap_def, Category.assoc,
      whisker_exchange_assoc]
    have hd := E.dayStructureMap_naturality (𝟙 (mk 1)) (λ_ (mk n)).hom
    simp only [FiniteBijection.toEquiv_id, PointedSSet.smashPowReindex_refl, id_tensorHom] at hd
    exact congrArg (_ ≫ ·) hd.symm
  rw [h1, ← Category.assoc (((cotensor K).obj E).smashPowAdjointStructureMap n), h0,
    Category.assoc, ← (ihom K).map_comp, hmid, (ihom K).map_comp,
    ← Category.assoc, freeInternalHomLevelIso_zero_comp_map_leftUnitor K E n]

/-- Adjoint structure map of `(shift m).obj E` under `shiftLevelIso` and `blockTransposition`. -/
@[reassoc] theorem shift_smashPowAdjointStructureMap (m : ℕ) (E : SymmetricSpectrum) (n : ℕ) :
    ((shift m).obj E).smashPowAdjointStructureMap n ≫
        PointedSSet.loops.map (shiftLevelIso m E (1 + n)).hom =
      (shiftLevelIso m E n).hom ≫ E.smashPowAdjointStructureMap (m + n) ≫ PointedSSet.loops.map
          (E.X.functor.map (blockTransposition 1 m n).hom) := by
  let L0 := ihom PointedSSet.circle
  let ShE : SymmetricSpectrum := (Mod.internalHom ((free m).obj (𝟙_ PointedSSet.{0}))).obj E
  let fbt : (evaluation (m + n)).obj E ⟶ L0.obj ((evaluation (m + (1 + n))).obj E) :=
    E.smashPowAdjointStructureMap (m + n) ≫ L0.map (E.X.functor.map (blockTransposition 1 m n).hom)
  have h1 : ShE.smashPowAdjointStructureMap n ≫
      L0.map (freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E (1 + n)).hom ≫
      (PointedSSet.ihomSwapIso PointedSSet.circle (𝟙_ PointedSSet.{0})
        ((evaluation (m + (1 + n))).obj E)).hom =
      (freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E n).hom ≫
        (ihom (𝟙_ PointedSSet.{0})).map fbt :=
    freeInternalHom_smashPowAdjointStructureMap m (𝟙_ PointedSSet.{0}) E n
  have h2 := congrArg
    (· ≫ (MonoidalClosed.unitIsoSelf (X := L0.obj ((evaluation (m + (1 + n))).obj E))).hom) h1
  have hswap : (PointedSSet.ihomSwapIso PointedSSet.circle (𝟙_ PointedSSet.{0})
        ((evaluation (m + (1 + n))).obj E)).hom ≫
      (MonoidalClosed.unitIsoSelf (X := L0.obj ((evaluation (m + (1 + n))).obj E))).hom =
      L0.map (MonoidalClosed.unitIsoSelf (X := (evaluation (m + (1 + n))).obj E)).hom := by
    rw [← PointedSSet.ihomSwapIso_inv (𝟙_ PointedSSet.{0}) PointedSSet.circle, Iso.inv_comp_eq]
    exact (PointedSSet.ihomSwapIso_unit_left_comp_map_unitIsoSelf PointedSSet.circle
      ((evaluation (m + (1 + n))).obj E)).symm
  have hrhs : ((freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E n).hom ≫
      (ihom (𝟙_ PointedSSet.{0})).map fbt) ≫
      (MonoidalClosed.unitIsoSelf (X := L0.obj ((evaluation (m + (1 + n))).obj E))).hom =
      ((freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E n).hom ≫
        (MonoidalClosed.unitIsoSelf (X := (evaluation (m + n)).obj E)).hom) ≫ fbt := by
    rw [Category.assoc, Category.assoc]
    exact congrArg _ (MonoidalClosed.unitNatIso.inv.naturality fbt)
  have hlhs : ShE.smashPowAdjointStructureMap n ≫
      L0.map ((freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E (1 + n)).hom ≫
        (MonoidalClosed.unitIsoSelf (X := (evaluation (m + (1 + n))).obj E)).hom) =
      (ShE.smashPowAdjointStructureMap n ≫
        L0.map (freeInternalHomLevelIso m (𝟙_ PointedSSet.{0}) E (1 + n)).hom ≫
        (PointedSSet.ihomSwapIso PointedSSet.circle (𝟙_ PointedSSet.{0})
          ((evaluation (m + (1 + n))).obj E)).hom) ≫
        (MonoidalClosed.unitIsoSelf (X := L0.obj ((evaluation (m + (1 + n))).obj E))).hom := by
    rw [L0.map_comp, ← hswap, Category.assoc, Category.assoc]
  rw [shiftLevelIso_hom, shiftLevelIso_hom]
  exact hlhs.trans (h2.trans hrhs)

/-! ### Multiplicativity of free symmetric spectra and monoidality of suspension spectra -/

/-- Five-step hom-set equivalence `Hom(F_m(K) ∧_S F_n(L), E) ≃ Hom(F_{m+n}(K ∧ L), E)`. -/
noncomputable def freeSmashHomEquiv (m n : ℕ) (K L : PointedSSet.{0}) (E : SymmetricSpectrum) :
    ((free m).obj K ⊗ (free n).obj L ⟶ E) ≃ ((free (m + n)).obj (K ⊗ L) ⟶ E) :=
  ((Mod.internalHomAdjunction ((free m).obj K)).homEquiv ((free n).obj L) E).trans <|
    ((freeEvaluationAdjunction n).homEquiv L ((Mod.internalHom ((free m).obj K)).obj E)).trans <|
      ((Iso.refl L).homCongr (freeInternalHomLevelIso m K E n)).trans <|
        ((ihom.adjunction K).homEquiv L ((evaluation (m + n)).obj E)).symm.trans <|
          ((freeEvaluationAdjunction (m + n)).homEquiv (K ⊗ L) E).symm

/-- Explicit formula for the forward map of `freeSmashHomEquiv`. -/
lemma freeSmashHomEquiv_apply (m n : ℕ) (K L : PointedSSet.{0}) {E : SymmetricSpectrum}
    (f : (free m).obj K ⊗ (free n).obj L ⟶ E) :
    freeSmashHomEquiv m n K L E f = ((freeEvaluationAdjunction (m + n)).homEquiv (K ⊗ L) E).symm
      (MonoidalClosed.uncurry
        ((freeEvaluationAdjunction n).homEquiv L ((Mod.internalHom ((free m).obj K)).obj E)
            ((Mod.internalHomAdjunction ((free m).obj K)).homEquiv ((free n).obj L) E f) ≫
          (freeInternalHomLevelIso m K E n).hom)) := by
  simp only [freeSmashHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp]; rw [MonoidalClosed.homEquiv_symm_apply_eq]

/-- Explicit formula for the inverse map of `freeSmashHomEquiv`. -/
lemma freeSmashHomEquiv_symm_apply (m n : ℕ) (K L : PointedSSet.{0}) {E : SymmetricSpectrum}
    (g : (free (m + n)).obj (K ⊗ L) ⟶ E) : (freeSmashHomEquiv m n K L E).symm g =
      ((Mod.internalHomAdjunction ((free m).obj K)).homEquiv ((free n).obj L) E).symm
        (((freeEvaluationAdjunction n).homEquiv L ((Mod.internalHom ((free m).obj K)).obj E)).symm
          (MonoidalClosed.curry ((freeEvaluationAdjunction (m + n)).homEquiv (K ⊗ L) E g) ≫
            (freeInternalHomLevelIso m K E n).inv)) := by
  simp only [freeSmashHomEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Iso.homCongr_symm,
    Iso.refl_symm, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Iso.symm_hom]
  rw [MonoidalClosed.homEquiv_apply_eq]

/-- Naturality of `freeSmashHomEquiv` in `E`. -/
lemma freeSmashHomEquiv_naturality_right (m n : ℕ) (K L : PointedSSet.{0})
    {E E' : SymmetricSpectrum} (f : (free m).obj K ⊗ (free n).obj L ⟶ E) (h : E ⟶ E') :
    freeSmashHomEquiv m n K L E' (f ≫ h) = freeSmashHomEquiv m n K L E f ≫ h := by
  rw [freeSmashHomEquiv_apply, freeSmashHomEquiv_apply, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right, Category.assoc, freeInternalHomLevelIso_hom_naturality,
    ← Category.assoc, MonoidalClosed.uncurry_natural_right,
    Adjunction.homEquiv_naturality_right_symm]

/-- Naturality of `(freeSmashHomEquiv m n K L).symm` in the target spectrum `E`. -/
lemma freeSmashHomEquiv_symm_naturality_right (m n : ℕ) (K L : PointedSSet.{0})
    {E E' : SymmetricSpectrum} (g : (free (m + n)).obj (K ⊗ L) ⟶ E) (h : E ⟶ E') :
    (freeSmashHomEquiv m n K L E').symm (g ≫ h) = (freeSmashHomEquiv m n K L E).symm g ≫ h := by
  apply (freeSmashHomEquiv m n K L E').injective
  rw [Equiv.apply_symm_apply, freeSmashHomEquiv_naturality_right, Equiv.apply_symm_apply]

/-- Contravariant naturality of `freeSmashHomEquiv` in `L`. -/
lemma freeSmashHomEquiv_naturality_right_gen (m n : ℕ) (K : PointedSSet.{0})
    {L L' : PointedSSet.{0}} (l : L ⟶ L') {E : SymmetricSpectrum}
    (f : (free m).obj K ⊗ (free n).obj L' ⟶ E) :
    freeSmashHomEquiv m n K L E (((free m).obj K ◁ (free n).map l) ≫ f) =
      (free (m + n)).map (K ◁ l) ≫ freeSmashHomEquiv m n K L' E f := by
  rw [freeSmashHomEquiv_apply, freeSmashHomEquiv_apply, ← Adjunction.homEquiv_naturality_left_symm]
  congr 1; rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc]; congr 2
  exact (congrArg
    ((freeEvaluationAdjunction n).homEquiv L ((Mod.internalHom ((free m).obj K)).obj E))
    ((Mod.internalHomAdjunction ((free m).obj K)).homEquiv_naturality_left ((free n).map l)
      f)).trans ((freeEvaluationAdjunction n).homEquiv_naturality_left l
      ((Mod.internalHomAdjunction ((free m).obj K)).homEquiv ((free n).obj L') E f))

/-- Contravariant naturality of `freeSmashHomEquiv` in `K`. -/
lemma freeSmashHomEquiv_naturality_left_gen (m n : ℕ) {K K' : PointedSSet.{0}} (k : K ⟶ K')
    (L : PointedSSet.{0}) {E : SymmetricSpectrum} (f : (free m).obj K' ⊗ (free n).obj L ⟶ E) :
    freeSmashHomEquiv m n K L E (((free m).map k ▷ (free n).obj L) ≫ f) =
      (free (m + n)).map (k ▷ L) ≫ freeSmashHomEquiv m n K' L E f := by
  rw [freeSmashHomEquiv_apply, freeSmashHomEquiv_apply, ← Adjunction.homEquiv_naturality_left_symm]
  congr 1
  let p : (Mod.internalHom ((free m).obj K')).obj E ⟶ (Mod.internalHom ((free m).obj K)).obj E :=
    (MonoidalClosed.pre ((free m).map k)).app E
  let hK' : (free n).obj L ⟶ (Mod.internalHom ((free m).obj K')).obj E :=
    (Mod.internalHomAdjunction ((free m).obj K')).homEquiv ((free n).obj L) E f
  have hpre : (Mod.internalHomAdjunction ((free m).obj K)).homEquiv ((free n).obj L) E
      (((free m).map k ▷ (free n).obj L) ≫ f) = hK' ≫ p := by
    have heqK := congrFun (congrFun (Mod.internalHomAdjunction_homEquiv ((free m).obj K))
      ((free n).obj L)) E
    have heqK' := congrFun (congrFun (Mod.internalHomAdjunction_homEquiv ((free m).obj K'))
      ((free n).obj L)) E
    have hc1 := (congrArg (fun e ↦ e (((free m).map k ▷ (free n).obj L) ≫ f)) heqK).trans
      (Mod.curry_eq_tensorHomEquiv ((free m).obj K) ((free n).obj L) E
        (((free m).map k ▷ (free n).obj L) ≫ f)).symm
    have hc2 := (congrArg (fun e ↦ e f) heqK').trans
      (Mod.curry_eq_tensorHomEquiv ((free m).obj K') ((free n).obj L) E f).symm
    exact hc1.trans ((MonoidalClosed.curry_pre_app ((free m).map k) f).symm.trans
      (congrArg (· ≫ p) hc2.symm))
  rw [hpre, Adjunction.homEquiv_naturality_right, Category.assoc]
  have hnat := freeInternalHomLevelIso_hom_naturality_left m k E n
  change (evaluation n).map p ≫ (freeInternalHomLevelIso m K E n).hom = _ at hnat
  rw [hnat, ← Category.assoc, MonoidalClosed.uncurry_pre_app]

/-- Simultaneous contravariant naturality of `freeSmashHomEquiv` in both `K` and `L`. -/
lemma freeSmashHomEquiv_naturality_both (m n : ℕ) {K K' L L' : PointedSSet.{0}}
    (k : K ⟶ K') (l : L ⟶ L') {E : SymmetricSpectrum} (f : (free m).obj K' ⊗ (free n).obj L' ⟶ E) :
    freeSmashHomEquiv m n K L E (((free m).map k ⊗ₘ (free n).map l) ≫ f) =
      (free (m + n)).map (k ⊗ₘ l) ≫ freeSmashHomEquiv m n K' L' E f := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, freeSmashHomEquiv_naturality_left_gen,
    freeSmashHomEquiv_naturality_right_gen, ← Category.assoc, ← (free (m + n)).map_comp,
    ← MonoidalCategory.tensorHom_def]

/-- Canonical balanced smash isomorphism `F_m(K) ∧_S F_n(L) ≅ F_{m+n}(K ∧ L)` via Yoneda. -/
noncomputable def freeSmashIso (m n : ℕ) (K L : PointedSSet.{0}) :
    (free m).obj K ⊗ (free n).obj L ≅ (free (m + n)).obj (K ⊗ L) where
  hom := (freeSmashHomEquiv m n K L ((free (m + n)).obj (K ⊗ L))).symm (𝟙 _)
  inv := freeSmashHomEquiv m n K L ((free m).obj K ⊗ (free n).obj L) (𝟙 _)
  hom_inv_id := by
    apply (freeSmashHomEquiv m n K L ((free m).obj K ⊗ (free n).obj L)).injective
    have h := freeSmashHomEquiv_naturality_right m n K L
      ((freeSmashHomEquiv m n K L ((free (m + n)).obj (K ⊗ L))).symm (𝟙 _))
      (freeSmashHomEquiv m n K L ((free m).obj K ⊗ (free n).obj L) (𝟙 _))
    rwa [Equiv.apply_symm_apply, Category.id_comp] at h
  inv_hom_id := by
    have h := freeSmashHomEquiv_naturality_right m n K L (𝟙 ((free m).obj K ⊗ (free n).obj L))
      ((freeSmashHomEquiv m n K L ((free (m + n)).obj (K ⊗ L))).symm (𝟙 _))
    rw [Category.id_comp] at h; exact h.symm.trans (Equiv.apply_symm_apply _ _)

/-- Forward morphism formula for `freeSmashIso m n K L`. -/
lemma freeSmashIso_hom (m n : ℕ) (K L : PointedSSet.{0}) : (freeSmashIso m n K L).hom =
      (freeSmashHomEquiv m n K L ((free (m + n)).obj (K ⊗ L))).symm (𝟙 _) := by rfl

/-- Inverse morphism formula for `freeSmashIso m n K L`. -/
lemma freeSmashIso_inv (m n : ℕ) (K L : PointedSSet.{0}) : (freeSmashIso m n K L).inv =
      freeSmashHomEquiv m n K L ((free m).obj K ⊗ (free n).obj L) (𝟙 _) := by rfl

/-- Universal property: `freeSmashHomEquiv m n K L E f = (freeSmashIso m n K L).inv ≫ f`. -/
@[simp↓] theorem freeSmashHomEquiv_eq_inv_comp (m n : ℕ) (K L : PointedSSet.{0})
    {E : SymmetricSpectrum} (f : (free m).obj K ⊗ (free n).obj L ⟶ E) :
    freeSmashHomEquiv m n K L E f = (freeSmashIso m n K L).inv ≫ f := by
  rw [freeSmashIso_inv, ← freeSmashHomEquiv_naturality_right, Category.id_comp]

/-- Dual universal property: `(freeSmashHomEquiv m n K L E).symm` precomposes with `.hom`. -/
@[simp↓] theorem freeSmashHomEquiv_symm_eq_hom_comp (m n : ℕ) (K L : PointedSSet.{0})
    {E : SymmetricSpectrum} (g : (free (m + n)).obj (K ⊗ L) ⟶ E) :
    (freeSmashHomEquiv m n K L E).symm g = (freeSmashIso m n K L).hom ≫ g := by
  rw [freeSmashIso_hom, ← freeSmashHomEquiv_symm_naturality_right, Category.id_comp]

/-- Uniqueness of `(freeSmashIso m n K L).inv` from `freeSmashHomEquiv`. -/
theorem eq_freeSmashIso_inv_of_forall_comp_eq (m n : ℕ) (K L : PointedSSet.{0})
    (ν : (free (m + n)).obj (K ⊗ L) ⟶ (free m).obj K ⊗ (free n).obj L)
    (hν : ∀ (E : SymmetricSpectrum) (f : (free m).obj K ⊗ (free n).obj L ⟶ E),
      freeSmashHomEquiv m n K L E f = ν ≫ f) : ν = (freeSmashIso m n K L).inv := by
  simpa only [Category.comp_id, freeSmashIso_inv] using
    (hν ((free m).obj K ⊗ (free n).obj L) (𝟙 _)).symm

/-- Uniqueness of `(freeSmashIso m n K L).hom` from `(freeSmashHomEquiv m n K L E).symm`. -/
theorem eq_freeSmashIso_hom_of_forall_comp_eq (m n : ℕ) (K L : PointedSSet.{0})
    (u : (free m).obj K ⊗ (free n).obj L ⟶ (free (m + n)).obj (K ⊗ L))
    (hu : ∀ (E : SymmetricSpectrum) (g : (free (m + n)).obj (K ⊗ L) ⟶ E),
      (freeSmashHomEquiv m n K L E).symm g = u ≫ g) : u = (freeSmashIso m n K L).hom := by
  simpa only [Category.comp_id, freeSmashIso_hom] using (hu ((free (m + n)).obj (K ⊗ L)) (𝟙 _)).symm

/-- Naturality of `freeSmashIso` in both pointed simplicial sets `K` and `L`. -/
@[reassoc] theorem freeSmashIso_hom_naturality (m n : ℕ) {K K' L L' : PointedSSet.{0}}
    (k : K ⟶ K') (l : L ⟶ L') :
    ((free m).map k ⊗ₘ (free n).map l) ≫ (freeSmashIso m n K' L').hom =
      (freeSmashIso m n K L).hom ≫ (free (m + n)).map (k ⊗ₘ l) := by
  rw [← cancel_epi (freeSmashIso m n K L).inv]
  have h := freeSmashHomEquiv_naturality_both m n k l (𝟙 ((free m).obj K' ⊗ (free n).obj L'))
  rw [freeSmashHomEquiv_eq_inv_comp, freeSmashHomEquiv_eq_inv_comp, Category.comp_id,
    Category.comp_id] at h
  have h2 := congrArg (· ≫ (freeSmashIso m n K' L').hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
  exact h2.trans (Iso.inv_hom_id_assoc (freeSmashIso m n K L) ((free (m + n)).map (k ⊗ₘ l))).symm

/-- Naturality of `freeSmashIso m n K L` in the left factor `K`. -/
@[simp↓, reassoc (attr := simp↓)] lemma freeSmashIso_hom_naturality_left (m n : ℕ)
    {K K' : PointedSSet.{0}} (k : K ⟶ K') (L : PointedSSet.{0}) :
    ((free m).map k ▷ (free n).obj L) ≫ (freeSmashIso m n K' L).hom =
      (freeSmashIso m n K L).hom ≫ (free (m + n)).map (k ▷ L) := by
  have h := freeSmashIso_hom_naturality m n k (𝟙 L)
  rwa [(free n).map_id, tensorHom_id, tensorHom_id] at h

/-- Naturality of `freeSmashIso m n K L` in the right factor `L`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma freeSmashIso_hom_naturality_right (m n : ℕ) (K : PointedSSet.{0})
    {L L' : PointedSSet.{0}} (l : L ⟶ L') :
    ((free m).obj K ◁ (free n).map l) ≫ (freeSmashIso m n K L').hom =
      (freeSmashIso m n K L).hom ≫ (free (m + n)).map (K ◁ l) := by
  have h := freeSmashIso_hom_naturality m n (𝟙 K) l
  rwa [(free m).map_id, id_tensorHom, id_tensorHom] at h

/-- Strong monoidal multiplicativity of suspension spectra `F_0(K) ∧_S F_0(L) ≅ F_0(K ∧ L)`. -/
noncomputable def suspensionSmashIso (K L : PointedSSet.{0}) :
    (free 0).obj K ⊗ (free 0).obj L ≅ (free 0).obj (K ⊗ L) := freeSmashIso 0 0 K L

/-- Definitional identification of `suspensionSmashIso K L` with `freeSmashIso 0 0 K L`. -/
lemma suspensionSmashIso_eq (K L : PointedSSet.{0}) :
    suspensionSmashIso K L = freeSmashIso 0 0 K L := by rfl

/-- Naturality of `suspensionSmashIso` in both `K` and `L`. -/
@[reassoc] theorem suspensionSmashIso_hom_naturality {K K' L L' : PointedSSet.{0}}
    (k : K ⟶ K') (l : L ⟶ L') :
    ((free 0).map k ⊗ₘ (free 0).map l) ≫ (suspensionSmashIso K' L').hom =
      (suspensionSmashIso K L).hom ≫ (free 0).map (k ⊗ₘ l) :=
  freeSmashIso_hom_naturality 0 0 k l

/-- Naturality of `suspensionSmashIso K L` in the left factor `K`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma suspensionSmashIso_hom_naturality_left {K K' : PointedSSet.{0}}
    (k : K ⟶ K') (L : PointedSSet.{0}) :
    ((free 0).map k ▷ (free 0).obj L) ≫ (suspensionSmashIso K' L).hom =
      (suspensionSmashIso K L).hom ≫ (free 0).map (k ▷ L) :=
  freeSmashIso_hom_naturality_left 0 0 k L

/-- Naturality of `suspensionSmashIso K L` in the right factor `L`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma suspensionSmashIso_hom_naturality_right (K : PointedSSet.{0})
    {L L' : PointedSSet.{0}} (l : L ⟶ L') :
    ((free 0).obj K ◁ (free 0).map l) ≫ (suspensionSmashIso K L').hom =
      (suspensionSmashIso K L).hom ≫ (free 0).map (K ◁ l) :=
  freeSmashIso_hom_naturality_right 0 0 K l

end SymmetricSpectrum

end TauCeti
