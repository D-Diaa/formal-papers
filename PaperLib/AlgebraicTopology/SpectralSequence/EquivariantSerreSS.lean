/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerrePowerWeight

import all Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FibrationSerrePage
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreDiskCross
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreEdgePersistence
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreFirstDifferential
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreLocalTriv
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerrePowerWeight
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreSpectralEdge
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
import all TauCeti.Algebra.Homology.SpectralObject.Abutment
import all TauCeti.Algebra.Homology.SpectralObject.Image
import all TauCeti.Algebra.Homology.SpectralObject.Map
import all TauCeti.Algebra.Homology.SpectralObject.Stabilization
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Complete
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Exhaustive
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.SpectralObject
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stabilization
import all TauCeti.AlgebraicTopology.Cellular.Boundary
import all TauCeti.AlgebraicTopology.Cellular.Comparison
import all TauCeti.AlgebraicTopology.Cellular.LocalDegree
import all TauCeti.AlgebraicTopology.Cellular.Map
import all TauCeti.AlgebraicTopology.Cellular.Naturality
import all TauCeti.AlgebraicTopology.Singular.Excision
import all TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
import all TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
import all TauCeti.AlgebraicTopology.Singular.Fibration.Cells
import all TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
import all TauCeti.AlgebraicTopology.Singular.Fibration.Convergence
import all TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
import all TauCeti.AlgebraicTopology.Singular.Fibration.LocalSystem
import all TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
import all TauCeti.AlgebraicTopology.Singular.FilteredSpace.Exhaustive
import all TauCeti.AlgebraicTopology.Singular.FilteredSpace.Skeleton
import all TauCeti.Topology.Category.TopCat.Fiber
import all TauCeti.Topology.Category.TopCat.Pullback
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.CWComplex.Classical.Map
import all TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Pair
import all TauCeti.Topology.Homotopy.HurewiczFibration.Transport
import all TauCeti.Topology.MetricSpace.Pseudo.ULift
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import PaperLib.AlgebraicTopology.SpectralSequence.SerreCellularNaturality
import PaperLib.AlgebraicTopology.SpectralSequence.SerreConvergenceNaturality
import TauCeti.AlgebraicTopology.Cellular.Augmentation
import TauCeti.AlgebraicTopology.Cellular.Projective
import TauCeti.CategoryTheory.Monoidal.Tor
import TauCeti.Topology.CWComplex.Classical.CellularApproximation

/-!
# Unconditional Equivariant Homological Serre Spectral Sequence

Constructs `SerrePowerWeight.EquivariantSerreSS` unconditionally under standard Lean axioms for
every Hurewicz fibration `p : E ⟶ B` over a simply-connected base `B` with path-connected fiber
and strictly commuting endomorphisms `(φE, φB)` fixing `b₀`.

## Main definitions

* `equivariantSerreSS`: unconditional `ℤ[X]`-module homological Serre spectral sequence for
  `(p, b₀, φE, φB)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapters 4–5.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5.
* J.-P. Serre, Ann. of Math. **54** (1951), 425–505; **58** (1953), 258–294.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open AlgebraicTopology ComposableArrows Set Topology Topology.RelCWComplex unitInterval
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerrePowerWeight
open PaperLib.AlgebraicTopology.SpectralSequence.SerreCellularNaturality
open PaperLib.AlgebraicTopology.SpectralSequence.SerreConvergenceNaturality

namespace PaperLib.AlgebraicTopology.SpectralSequence.EquivariantSerreSS

/-! ### Part A: Lifting `ℤ`-module spectral sequences + endomorphisms to `ℤ[X]` -/

private def aevalModuleIso {A B : ModuleCat.{0} ℤ} {ψA : A ⟶ A} {ψB : B ⟶ B} (e : A ≅ B)
    (h : ψA ≫ e.hom = e.hom ≫ ψB) : aevalModuleObj ψA.hom ≅ aevalModuleObj ψB.hom :=
  have h' : e.hom.hom.comp ψA.hom = ψB.hom.comp e.hom.hom := by
    simpa only [ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom h
  have h'' : e.inv.hom.comp ψB.hom = ψA.hom.comp e.inv.hom := by
    have hi : ψB ≫ e.inv = e.inv ≫ ψA := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← h]
    simpa only [ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom hi
  { hom := aevalModuleHom e.hom.hom h'
    inv := aevalModuleHom e.inv.hom h''
    hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (Module.AEval'.of ψA.hom).symm.injective <| by
        change (Module.AEval'.of ψA.hom).symm (Module.AEval'.of ψA.hom
          (e.inv.hom ((Module.AEval'.of ψB.hom).symm (Module.AEval'.of ψB.hom
            (e.hom.hom ((Module.AEval'.of ψA.hom).symm x)))))) = _
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact congrArg (fun f : A ⟶ A ↦ f.hom _) e.hom_inv_id
    inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun y ↦
      (Module.AEval'.of ψB.hom).symm.injective <| by
        change (Module.AEval'.of ψB.hom).symm (Module.AEval'.of ψB.hom
          (e.hom.hom ((Module.AEval'.of ψA.hom).symm (Module.AEval'.of ψA.hom
            (e.inv.hom ((Module.AEval'.of ψB.hom).symm y)))))) = _
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact congrArg (fun f : B ⟶ B ↦ f.hom _) e.inv_hom_id }

private lemma aevalModuleObj_isZero {A : ModuleCat.{0} ℤ} (ψ : A ⟶ A) (h : IsZero A) :
    IsZero (aevalModuleObj ψ.hom) :=
  have : Subsingleton A := ModuleCat.isZero_iff_subsingleton.1 h
  ModuleCat.isZero_iff_subsingleton.2
    ⟨fun _ _ ↦ (Module.AEval'.of ψ.hom).symm.injective (Subsingleton.elim _ _)⟩

private def aevalComplex {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{0} ℤ) c) (φ : K ⟶ K) :
    HomologicalComplex (ModuleCat.{0} (Polynomial ℤ)) c where
  X i := aevalModuleObj (φ.f i).hom
  d i j := aevalModuleHom (K.d i j).hom
    (by simpa only [ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom (φ.comm i j))
  shape i j hij := by
    ext x
    change Module.AEval'.of (φ.f j).hom ((K.d i j).hom ((Module.AEval'.of (φ.f i).hom).symm x)) = 0
    rw [K.shape i j hij]; simp
  d_comp_d' i j k _ _ := by
    ext x
    have h := congrArg (fun f : K.X i ⟶ K.X k ↦ f.hom ((Module.AEval'.of (φ.f i).hom).symm x))
      (K.d_comp_d i j k)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h
    change Module.AEval'.of (φ.f k).hom
      ((K.d j k).hom ((K.d i j).hom ((Module.AEval'.of (φ.f i).hom).symm x))) = 0
    rw [h, map_zero]

private def intHomOfAdd {M N : ModuleCat.{0} ℤ} (f : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n x ↦ by
        have h : ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H]
            [iG : Module ℤ G] [iH : Module ℤ H] (φ : G →+ H) (c : ℤ) (a : G),
            φ (@SMul.smul ℤ G iG.toSMul c a) = @SMul.smul ℤ H iH.toSMul c (φ a) :=
          fun G H _ _ iG iH φ c a ↦ by
            obtain rfl := Subsingleton.elim iG (AddCommGroup.toIntModule G)
            obtain rfl := Subsingleton.elim iH (AddCommGroup.toIntModule H)
            exact map_zsmul φ c a
        exact @h M N _ _ M.isModule N.isModule f n x }

private def restrictAevalObjIso {A : ModuleCat.{0} ℤ} (ψ : A ⟶ A) :
    (ModuleCat.restrictScalars (Polynomial.C : ℤ →+* Polynomial ℤ)).obj (aevalModuleObj ψ.hom) ≅
      A :=
  let RM := (ModuleCat.restrictScalars (Polynomial.C : ℤ →+* Polynomial ℤ)).obj (aevalModuleObj
    ψ.hom)
  let f : RM →+ A := (Module.AEval'.of ψ.hom).symm.toAddMonoidHom
  let g : A →+ RM := (Module.AEval'.of ψ.hom).toAddMonoidHom
  { hom := intHomOfAdd f
    inv := intHomOfAdd g
    hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext (Module.AEval'.of ψ.hom).apply_symm_apply
    inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext (Module.AEval'.of ψ.hom).symm_apply_apply }

private def aevalModuleIsoOfRestrict {M : ModuleCat.{0} (Polynomial ℤ)} {A : ModuleCat.{0} ℤ}
    {ψ : A ⟶ A}
    (e : (ModuleCat.restrictScalars (Polynomial.C : ℤ →+* Polynomial ℤ)).obj M ≅ A)
    (hX : ∀ x : M, e.hom.hom ((Polynomial.X : Polynomial ℤ) • x) = ψ.hom (e.hom.hom x)) :
    M ≅ aevalModuleObj ψ.hom := by
  let f : M →+ A := e.hom.hom.toAddMonoidHom
  let g : A →+ M := e.inv.hom.toAddMonoidHom
  have hfg : ∀ z : A, f (g z) = z := fun z ↦ congrArg (fun u : A ⟶ A ↦ u.hom z) e.inv_hom_id
  have hgf : ∀ x : M, g (f x) = x := fun x ↦
    congrArg (fun u : (ModuleCat.restrictScalars (Polynomial.C : ℤ →+* Polynomial ℤ)).obj M ⟶ _ ↦
      u.hom x) e.hom_inv_id
  refine LinearEquiv.toModuleIso
    { toFun := fun x ↦ Module.AEval'.of ψ.hom (f x)
      invFun := fun y ↦ g ((Module.AEval'.of ψ.hom).symm y)
      left_inv := fun x ↦ by simp [hgf]
      right_inv := fun y ↦ by simp [hfg]
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun P x ↦ ?_ }
  dsimp only [RingHom.id_apply]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, add_smul, map_add, map_add, hp, hq]
  | monomial d c =>
    have hpow : Module.AEval'.of ψ.hom (f ((Polynomial.X ^ d : Polynomial ℤ) • x)) =
        (Polynomial.X ^ d : Polynomial ℤ) • Module.AEval'.of ψ.hom (f x) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', mul_smul, mul_smul]
        refine (Module.AEval'.of ψ.hom).symm.injective ?_
        rw [LinearEquiv.symm_apply_apply, Module.AEval'.of_symm_X_smul, ← ih,
          LinearEquiv.symm_apply_apply]
        exact hX _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul, ← hpow, Module.AEval.C_smul]
    exact (congrArg (Module.AEval'.of ψ.hom)
      (e.hom.hom.map_smul c ((Polynomial.X ^ d : Polynomial ℤ) • x))).trans
      ((Module.AEval'.of ψ.hom).map_smul c _)

private def aevalComplexHomologyIso {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{0} ℤ) c) (φ : K ⟶ K) (i : ι) :
    (aevalComplex K φ).homology i ≅ aevalModuleObj (HomologicalComplex.homologyMap φ i).hom := by
  let R := ModuleCat.restrictScalars (Polynomial.C : ℤ →+* Polynomial ℤ)
  let eC : (R.mapHomologicalComplex c).obj (aevalComplex K φ) ≅ K :=
    HomologicalComplex.Hom.isoOfComponents (fun j ↦ restrictAevalObjIso (φ.f j)) fun j l _ ↦
      ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change (K.d j l).hom ((Module.AEval'.of (φ.f j).hom).symm x) =
          (Module.AEval'.of (φ.f l).hom).symm
            (Module.AEval'.of (φ.f l).hom ((K.d j l).hom ((Module.AEval'.of (φ.f j).hom).symm x)))
        exact ((Module.AEval'.of (φ.f l).hom).symm_apply_apply _).symm
  let e : R.obj ((aevalComplex K φ).homology i) ≅ K.homology i :=
    (((aevalComplex K φ).sc i).mapHomologyIso R).symm ≪≫
      ShortComplex.homologyMapIso ((HomologicalComplex.shortComplexFunctor _ c i).mapIso eC)
  refine aevalModuleIsoOfRestrict e fun x ↦ ?_
  let Xmul : aevalComplex K φ ⟶ aevalComplex K φ := (Polynomial.X : Polynomial ℤ) • 𝟙 _
  have hXcyc : HomologicalComplex.cyclesMap Xmul i = (Polynomial.X : Polynomial ℤ) • 𝟙 _ := by
    rw [← cancel_mono ((aevalComplex K φ).iCycles i), HomologicalComplex.cyclesMap_i]
    change (aevalComplex K φ).iCycles i ≫ ((Polynomial.X : Polynomial ℤ) • 𝟙 _) = _
    simp [Linear.smul_comp, Linear.comp_smul]
  have hXhom : HomologicalComplex.homologyMap Xmul i = (Polynomial.X : Polynomial ℤ) • 𝟙 _ := by
    rw [← cancel_epi ((aevalComplex K φ).homologyπ i), HomologicalComplex.homologyπ_naturality,
      hXcyc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have hsq : ((R.mapHomologicalComplex c).map Xmul) ≫ eC.hom = eC.hom ≫ φ :=
    HomologicalComplex.hom_ext _ _ fun j ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦
      Module.AEval'.of_symm_X_smul (φ.f j).hom y
  have hnat : R.map (HomologicalComplex.homologyMap Xmul i) ≫ e.hom =
      e.hom ≫ HomologicalComplex.homologyMap φ i := by
    have h1 := ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor _ c i).map Xmul) R
    have h2 : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ c i).map
          ((R.mapHomologicalComplex c).map Xmul)) ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ c i).map eC.hom) =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ c i).map eC.hom) ≫
        HomologicalComplex.homologyMap φ i := by
      rw [← ShortComplex.homologyMap_comp, ← Functor.map_comp, hsq, Functor.map_comp,
        ShortComplex.homologyMap_comp]; rfl
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, ShortComplex.homologyMapIso_hom, Functor.mapIso_hom]
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2))
  have hpt := congrArg (fun g : R.obj _ ⟶ K.homology i ↦ g.hom x) hnat
  rw [hXhom] at hpt; exact hpt

private def aevalSpectralSequence (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
    (ψ : E ⟶ E) : SpectralSequence (ModuleCat.{0} (Polynomial ℤ)) homologicalSSShape 2 where
  page r hr := aevalComplex (E.page r hr) (ψ.hom r hr)
  iso r r' j hrr' hr :=
    aevalComplexHomologyIso (E.page r hr) (ψ.hom r hr) j ≪≫
      aevalModuleIso (E.iso r r' j hrr' hr) (ψ.comm r r' j hrr' hr)

/-! ### Part B: Hurewicz CW-Approximation Lift -/

private def pullbackLiftingFunction {E B B' : TopCat.{0}} {p : E ⟶ B}
    (Λ : TauCeti.LiftingFunction p.hom) (g : B' ⟶ B) :
    TauCeti.LiftingFunction (TopCat.pullbackFst g p).hom where
  toContinuousMap :=
    { toFun := fun z ↦
        ⟨fun t ↦ ⟨(z.1.2 t, Λ.lift z.1.1.1.2 (g.hom.comp z.1.2)
            (by simpa [ContinuousMap.comp_apply] using (congrArg g z.2).trans z.1.1.2) t),
            by simp [ContinuousMap.comp_apply]⟩,
          (z.1.2.continuous.prodMk (Λ.lift _ _ _).continuous).subtype_mk _⟩
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ <|
        (((continuous_eval.comp ((continuous_snd.comp continuous_subtype_val).comp continuous_fst
            |>.prodMk continuous_snd)).prodMk
          (continuous_eval.comp
            ((Λ.continuous_lift
              (continuous_snd.comp (continuous_subtype_val.comp
                (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))))
              ((ContinuousMap.continuous_postcomp g.hom).comp
                (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
              fun z ↦ by simpa [ContinuousMap.comp_apply] using
                (congrArg g z.1.2).trans z.1.1.1.2).prodMk continuous_snd))).subtype_mk _) }
  apply_zero' z := Subtype.ext (Prod.ext z.2 (Λ.lift_zero _ _ _))
  comp_apply' _ := ContinuousMap.ext fun _ ↦ rfl

private structure CellularHurewiczLift {E B : TopCat.{0}} {p : E ⟶ B}
    (φE : E ⟶ E) (φB : B ⟶ B) where
  fB' : TauCeti.sigmaCWApproximation B ⟶ TauCeti.sigmaCWApproximation B
  fE' : TopCat.of {x : TauCeti.sigmaCWApproximation B × E //
      TauCeti.sigmaCWApproximationMap B x.1 = p x.2} ⟶
    TopCat.of {x : TauCeti.sigmaCWApproximation B × E //
      TauCeti.sigmaCWApproximationMap B x.1 = p x.2}
  hfCell : TauCeti.IsCellular (univ : Set (TauCeti.sigmaCWApproximation B))
    (univ : Set (TauCeti.sigmaCWApproximation B))
    (TopCat.ofHom (fB'.hom.restrictPreimage univ))
  sq : CommSq fE' (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p)
    (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) fB'
  H : ContinuousMap.Homotopy
    (φB.hom.comp (TauCeti.sigmaCWApproximationMap B).hom)
    ((TauCeti.sigmaCWApproximationMap B).hom.comp fB'.hom)
  htpyE : ContinuousMap.Homotopy
    (φE.hom.comp (TopCat.pullbackSnd (TauCeti.sigmaCWApproximationMap B) p).hom)
    ((TopCat.pullbackSnd (TauCeti.sigmaCWApproximationMap B) p).hom.comp fE'.hom)
  htpyE_lift : ∀ x t, p (htpyE (t, x)) = H (t, x.1.1)

private def mkCellularHurewiczLift {E B : TopCat.{0}} {p : E ⟶ B}
    (Λ : TauCeti.LiftingFunction p.hom) {φE : E ⟶ E} {φB : B ⟶ B}
    (hcomm : φE ≫ p = p ≫ φB) : CellularHurewiczLift (p := p) φE φB := by
  let g := TauCeti.sigmaCWApproximationMap B
  let f₀ := TauCeti.sigmaCWApproximationLift φB.hom
  let hcell := TauCeti.exists_isCellular_homotopic
    (C := (univ : Set (TauCeti.sigmaCWApproximation B)))
    (C' := (univ : Set (TauCeti.sigmaCWApproximation B)))
    (TopCat.ofHom (f₀.restrictPreimage univ))
  let fCellSub := hcell.choose
  let fB' : TauCeti.sigmaCWApproximation B ⟶ TauCeti.sigmaCWApproximation B :=
    TopCat.ofHom ⟨fun x ↦ (fCellSub ⟨x, trivial⟩).1,
      (Homeomorph.Set.univ _).continuous.comp
        (fCellSub.hom.continuous.comp (Homeomorph.Set.univ _).symm.continuous)⟩
  have hfCell : TauCeti.IsCellular (univ : Set (TauCeti.sigmaCWApproximation B))
      (univ : Set (TauCeti.sigmaCWApproximation B))
      (TopCat.ofHom (fB'.hom.restrictPreimage univ)) :=
    TauCeti.isCellular_univ_iff.2 fun n x hx ↦ hcell.choose_spec.1 n (x := ⟨x, trivial⟩) hx
  have hhtpy_base : (φB.hom.comp g.hom).Homotopic (g.hom.comp fB'.hom) :=
    (TauCeti.comp_sigmaCWApproximationLift_homotopic φB.hom).symm.trans <| by
      obtain ⟨Hf⟩ := hcell.choose_spec.2
      exact ⟨⟨⟨fun q ↦ g (Hf (q.1, ⟨q.2, trivial⟩)).1,
        g.hom.continuous.comp ((Homeomorph.Set.univ _).continuous.comp
          (Hf.continuous.comp (continuous_fst.prodMk
            ((Homeomorph.Set.univ _).symm.continuous.comp continuous_snd))))⟩,
        fun x ↦ congrArg (fun z : TopCat.of (univ : Set (TauCeti.sigmaCWApproximation B)) ↦ g z.1)
          (Hf.map_zero_left ⟨x, trivial⟩),
        fun x ↦ congrArg (fun z : TopCat.of (univ : Set (TauCeti.sigmaCWApproximation B)) ↦ g z.1)
          (Hf.map_one_left ⟨x, trivial⟩)⟩⟩
  let H := Classical.choice hhtpy_base
  let PB := TopCat.of {x : TauCeti.sigmaCWApproximation B × E // g x.1 = p x.2}
  let e₀ : C(PB, E) := φE.hom.comp (TopCat.pullbackSnd g p).hom
  let γ : C(PB × I, B) := ⟨fun q ↦ H (q.2, q.1.1.1),
    H.continuous.comp (continuous_snd.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))⟩
  have h0 : ∀ x : PB, γ (x, 0) = p.hom (e₀ x) := fun x ↦ by
    change H (0, x.1.1) = p (φE x.1.2)
    rw [H.apply_zero, ContinuousMap.comp_apply, x.2]
    exact (ConcreteCategory.congr_hom hcomm x.1.2).symm
  let L := Λ.liftFamily e₀ γ h0
  have hmem : ∀ x : PB, g (fB' x.1.1) = p (L (x, 1)) := fun x ↦ by
    have hL : p (L (x, 1)) = H (1, x.1.1) := Λ.apply_liftFamily e₀ γ h0 x 1
    rw [hL, H.apply_one]; rfl
  let fE' : PB ⟶ PB := TopCat.ofHom ⟨fun x ↦ ⟨(fB' x.1.1, L (x, 1)), hmem x⟩,
    ((fB'.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (L.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk hmem⟩
  exact ⟨fB', fE', hfCell, CommSq.mk (TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl), H,
    ⟨⟨fun q ↦ L (q.2, q.1), L.continuous.comp ContinuousMap.prodSwap.continuous⟩,
      fun x ↦ Λ.liftFamily_zero e₀ γ h0 x, fun _ ↦ rfl⟩,
    fun x t ↦ Λ.apply_liftFamily e₀ γ h0 x t⟩


private lemma singularHomologyMap_congr_homotopic_cat {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map g :=
  let ⟨H⟩ := h
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H (ModuleCat.of ℤ ℤ) n


private theorem serrePullbackFiberEquiv {E B : TopCat.{0}} [SimplyConnectedSpace B]
    {p : E ⟶ B} (hp : TauCeti.IsHurewiczFibration.{0} p) (Λ : TauCeti.LiftingFunction p.hom)
    (b₀ : B) [PathConnectedSpace (p.fiber b₀)] {φE : E ⟶ E} {φB : B ⟶ B}
    (hcomm : φE ≫ p = p ≫ φB) (hfix : φB b₀ = b₀) (lift : CellularHurewiczLift φE φB) :
    let ΓB := TauCeti.sigmaCWApproximation B
    let g := TauCeti.sigmaCWApproximationMap B
    let p₁ := TopCat.pullbackFst g p
    let Λ₁ := pullbackLiftingFunction Λ g
    let b₁ : ΓB := Classical.choice inferInstance
    (∀ b : ΓB, IsIso ((p₁.fiber b).singularHomology₀ε (ModuleCat.of ℤ ℤ))) ∧
    (∀ q : ℕ,
      let Hq := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
      let eF := Hq.mapIso (p.fiberPullbackFstIso g b₁) ≪≫ scFiberTransIso Λ ℤ (g b₁) b₀ q
      (Hq.map (lift.sq.fiberMap b₁) ≫ (scFiberTransIso Λ₁ ℤ (lift.fB' b₁) b₁ q).hom) ≫ eF.hom =
        eF.hom ≫ Hq.map (fiberEndMap p b₀ φE φB hcomm hfix)) := by
  intro ΓB g p₁ Λ₁ b₁
  have hp₁ : TauCeti.TopCat.serreFibrations p₁ :=
    TauCeti.TopCat.mem_serreFibrations_pullbackFst hp.mem_serreFibrations g
  let p₂ := TopCat.pullbackSnd g p
  refine ⟨fun b ↦ ?_, fun q ↦ ?_⟩
  · have h0b₀ := isIso_singularHomology₀ε_of_pathConnected (X := p.fiber b₀)
    let γ : Path b₀ (g b) := (PathConnectedSpace.joined b₀ (g b)).somePath
    have htr : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (TauCeti.fiberTransport Λ γ)) := by
      rw [← TauCeti.TopCat.fiberHomologyTransport_eq_singularHomologyMap_fiberTransport
          hp.mem_serreFibrations (ModuleCat.of ℤ ℤ) 0 Λ γ,
        fiberHomologyTransport_eq_scFiberTransIso Λ ℤ b₀ (g b) 0 γ]
      infer_instance
    have hgb : IsIso ((p.fiber (g b)).singularHomology₀ε (ModuleCat.of ℤ ℤ)) :=
      have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
          (TauCeti.fiberTransport Λ γ) ≫
            (p.fiber (g b)).singularHomology₀ε (ModuleCat.of ℤ ℤ)) := by
        rw [TauCeti.singularHomologyMap_singularHomology₀ε (ModuleCat.of ℤ ℤ)
          (TauCeti.fiberTransport Λ γ)]
        exact h0b₀
      IsIso.of_isIso_comp_left
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
          (TauCeti.fiberTransport Λ γ))
        ((p.fiber (g b)).singularHomology₀ε (ModuleCat.of ℤ ℤ))
    rw [← TauCeti.singularHomologyMap_singularHomology₀ε (ModuleCat.of ℤ ℤ)
      (p.fiberPullbackFstIso g b).hom]
    infer_instance
  · intro Hq eF
    let sqPb : CommSq p₂ p₁ p g :=
      CommSq.mk (TopCat.hom_ext <| ContinuousMap.ext fun x ↦ x.2.symm)
    have hsqPb_fib : ∀ b : ΓB, sqPb.fiberMap b = (p.fiberPullbackFstIso g b).hom := fun _ ↦
      TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl
    have htrPb : (scFiberTransIso Λ₁ ℤ (lift.fB' b₁) b₁ q).hom ≫
          Hq.map (p.fiberPullbackFstIso g b₁).hom =
        Hq.map (p.fiberPullbackFstIso g (lift.fB' b₁)).hom ≫
          (scFiberTransIso Λ ℤ (g (lift.fB' b₁)) (g b₁) q).hom := by
      let γ₁ : Path (lift.fB' b₁) b₁ := (PathConnectedSpace.joined (lift.fB' b₁) b₁).somePath
      rw [← fiberHomologyTransport_eq_scFiberTransIso Λ₁ ℤ (lift.fB' b₁) b₁ q γ₁, ← hsqPb_fib b₁,
        TauCeti.TopCat.fiberHomologyTransport_naturality hp₁ (ModuleCat.of ℤ ℤ) q sqPb
          hp.mem_serreFibrations γ₁, hsqPb_fib (lift.fB' b₁),
        fiberHomologyTransport_eq_scFiberTransIso Λ ℤ]
    let γH : Path (φB (g b₁)) (g (lift.fB' b₁)) :=
      ⟨⟨fun t ↦ lift.H (t, b₁), lift.H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        lift.H.apply_zero b₁, lift.H.apply_one b₁⟩
    let f₀ : p.fiber (g b₁) ⟶ p.fiber (g (lift.fB' b₁)) :=
      (p.fiberPullbackFstIso g b₁).inv ≫ lift.sq.fiberMap b₁ ≫
        (p.fiberPullbackFstIso g (lift.fB' b₁)).hom
    let f₁ : p.fiber (g b₁) ⟶ p.fiber (φB (g b₁)) := (CommSq.mk hcomm).fiberMap (g b₁)
    have hHtpyFib : Hq.map f₁ ≫ (scFiberTransIso Λ ℤ (φB (g b₁)) (g (lift.fB' b₁)) q).hom =
        Hq.map f₀ := by
      let ι₀ := p.pullbackFiberι (TopCat.pathEquiv.symm γH).hom (k :=
        0) (TopCat.pathEquiv.symm γH).hom₀
      let ι₁ := p.pullbackFiberι (TopCat.pathEquiv.symm γH).hom (k :=
        1) (TopCat.pathEquiv.symm γH).hom₁
      have : IsIso (Hq.map ι₁) := TauCeti.TopCat.isIso_singularHomologyMap_pullbackFiberι
        hp.mem_serreFibrations (ModuleCat.of ℤ ℤ) q (TopCat.pathEquiv.symm γH).hom
        (TopCat.pathEquiv.symm γH).hom₁
      rw [← cancel_mono (Hq.map ι₁), Category.assoc,
        ← fiberHomologyTransport_eq_scFiberTransIso Λ ℤ (φB (g b₁)) (g (lift.fB' b₁)) q γH,
        TauCeti.TopCat.fiberHomologyTransport_comp_map_pullbackFiberι,
        ← Functor.map_comp, ← Functor.map_comp]
      let Hpb : ContinuousMap.Homotopy (f₁ ≫ ι₀).hom (f₀ ≫ ι₁).hom :=
        { toFun := fun s ↦
            ⟨(TopCat.I.homeomorph.symm s.1, lift.htpyE (s.1,
              (p.fiberPullbackFstIso g b₁).inv s.2)), by
              change (TopCat.pathEquiv.symm γH).hom (TopCat.I.homeomorph.symm s.1) =
                p (lift.htpyE (s.1, (p.fiberPullbackFstIso g b₁).inv s.2))
              rw [TopCat.pathEquiv_symm_hom_apply, Homeomorph.apply_symm_apply,
                lift.htpyE_lift]; rfl⟩
          continuous_toFun := Continuous.subtype_mk
            ((TopCat.I.homeomorph.symm.continuous.comp continuous_fst).prodMk
              (lift.htpyE.continuous.comp (continuous_fst.prodMk
                (continuous_subtype_val.comp
                  (((p.fiberPullbackFstIso g b₁).inv.hom.continuous).comp continuous_snd)))))
            (fun s ↦ by
              change (TopCat.pathEquiv.symm γH).hom (TopCat.I.homeomorph.symm s.1) =
                p (lift.htpyE (s.1, (p.fiberPullbackFstIso g b₁).inv s.2))
              rw [TopCat.pathEquiv_symm_hom_apply, Homeomorph.apply_symm_apply,
                lift.htpyE_lift]; rfl)
          map_zero_left := fun e ↦ Subtype.ext (Prod.ext
            (TopCat.I.homeomorph.injective (by rw [Homeomorph.apply_symm_apply]; rfl))
            (by
              change lift.htpyE (0, (p.fiberPullbackFstIso g b₁).inv e) = φE e.1
              rw [lift.htpyE.apply_zero]; rfl))
          map_one_left := fun e ↦ Subtype.ext (Prod.ext
            (TopCat.I.homeomorph.injective (by rw [Homeomorph.apply_symm_apply]; rfl))
            (by
              change lift.htpyE (1, (p.fiberPullbackFstIso g b₁).inv e) =
                (lift.fE' ((p.fiberPullbackFstIso g b₁).inv e)).1.2
              rw [lift.htpyE.apply_one]; rfl)) }
      exact singularHomologyMap_congr_homotopic_cat ⟨Hpb⟩ q
    have htrComm : (scFiberTransIso Λ ℤ (g b₁) b₀ q).hom ≫
          Hq.map (fiberEndMap p b₀ φE φB hcomm hfix) =
        Hq.map f₁ ≫ (scFiberTransIso Λ ℤ (φB (g b₁)) b₀ q).hom := by
      let δ : Path (g b₁) b₀ := (PathConnectedSpace.joined (g b₁) b₀).somePath
      have h1 := TauCeti.TopCat.fiberHomologyTransport_naturality hp.mem_serreFibrations
        (ModuleCat.of ℤ ℤ) q (CommSq.mk hcomm) hp.mem_serreFibrations δ
      rw [fiberHomologyTransport_eq_scFiberTransIso Λ ℤ,
        fiberHomologyTransport_eq_scFiberTransIso Λ ℤ] at h1
      have h2gen : ∀ {b' : B} (hb : b' = b₀) (f : p.fiber b₀ ⟶ p.fiber b'),
          Hq.map (f ≫ TopCat.ofHom ⟨fun z ↦ ⟨z.1, z.2.trans hb⟩,
              continuous_subtype_val.subtype_mk _⟩) =
            Hq.map f ≫ (scFiberTransIso Λ ℤ b' b₀ q).hom := by
        intro b' hb f; cases hb
        have hrefl : (scFiberTransIso Λ ℤ b₀ b₀ q).hom = 𝟙 _ := by
          rw [← fiberHomologyTransport_eq_scFiberTransIso Λ ℤ b₀ b₀ q (Path.refl b₀),
            TauCeti.TopCat.fiberHomologyTransport_refl]
        rw [hrefl, Category.comp_id]; congr 1
      have h2 : Hq.map (fiberEndMap p b₀ φE φB hcomm hfix) =
          Hq.map ((CommSq.mk hcomm).fiberMap b₀) ≫ (scFiberTransIso Λ ℤ (φB b₀) b₀ q).hom :=
        (congrArg Hq.map (TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl)).trans
          (h2gen hfix ((CommSq.mk hcomm).fiberMap b₀))
      rw [h2, ← Category.assoc, h1, Category.assoc, scFiberTransIso_trans]
    dsimp only [eF, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc, Category.assoc, ← Category.assoc (scFiberTransIso Λ₁ ..).hom, htrPb,
      Category.assoc, scFiberTransIso_trans, ← Category.assoc (Hq.map (lift.sq.fiberMap b₁)),
      ← Functor.map_comp,
      show Hq.map (lift.sq.fiberMap b₁ ≫ (p.fiberPullbackFstIso g (lift.fB' b₁)).hom) =
        Hq.map (p.fiberPullbackFstIso g b₁).hom ≫ Hq.map f₀ from by
        rw [← Functor.map_comp]; congr 1; simp [f₀],
      Category.assoc, ← hHtpyFib, Category.assoc, scFiberTransIso_trans, ← htrComm]


private lemma abstract_ker_edgeTop {X : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt}
    (Φ : X ⟶ X) {A Ed : ModuleCat.{0} ℤ} (φA : A ⟶ A) (ψd : Ed ⟶ Ed)
    (d : ℕ) (abutIso : X.abutment (-d) ≅ A) [IsIso (X.abutmentFiltrationι d (-d))]
    (hZeroNeg : IsZero (X.abutmentFiltration (-1) (-d)))
    (eGr : Ed ≅ cokernel (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)))
    (hFilNat : ∀ q : ℤ,
      let opEndo := Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
      ((X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom).comp opEndo.hom =
        φA.hom.comp (X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom)
    {edgeTopℤ : A ⟶ Ed}
    (hedge_def : edgeTopℤ = abutIso.inv ≫ inv (X.abutmentFiltrationι d (-d)) ≫
      eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm) ≫
      cokernel.π (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫ eGr.inv)
    (hEdgeNat : edgeTopℤ.hom.comp φA.hom = ψd.hom.comp edgeTopℤ.hom) :
    let fil : ℕ → Submodule (Polynomial ℤ) (aevalModuleObj φA.hom)
      | 0 => ⊥
      | k + 1 => LinearMap.range (aevalModuleHom (X.abutmentFiltrationι (k : ℤ) (-d) ≫
        abutIso.hom).hom
          (hFilNat (k : ℤ))).hom
    LinearMap.ker (aevalModuleHom edgeTopℤ.hom hEdgeNat).hom = fil d := by
  intro fil
  let opEndo (q : ℤ) : X.abutmentFiltration q (-d) ⟶ X.abutmentFiltration q (-d) :=
    Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
      (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
  let eC := eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm)
  have hιC : ∀ {a b : ℤ} (h : a = b),
      eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) h) ≫ X.abutmentFiltrationι b (-d) =
        X.abutmentFiltrationι a (-d) := by rintro a _ rfl; simp
  ext x; constructor
  · intro hx
    have hπ0 : (cokernel.π (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d))).hom
        (((abutIso.inv ≫ inv (X.abutmentFiltrationι d (-d)) ≫ eC)).hom
          ((Module.AEval'.of φA.hom).symm x)) = 0 := by
      have h0 : edgeTopℤ.hom ((Module.AEval'.of φA.hom).symm x) = 0 := by
        have h := congrArg (Module.AEval'.of ψd.hom).symm hx
        rw [map_zero] at h; exact h
      rw [hedge_def] at h0
      exact (ModuleCat.mono_iff_injective eGr.inv).1 inferInstance (by
        simpa only [eC, ModuleCat.hom_comp, LinearMap.comp_apply, map_zero] using h0)
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff
      (ShortComplex.mk (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) (cokernel.π _)
        (cokernel.condition _))).1 (ShortComplex.exact_cokernel _) _ hπ0
    cases d with
    | zero =>
      have : IsIso (X.abutmentFiltrationι 0 0) := by
        simpa only [Nat.cast_zero, neg_zero] using ‹IsIso (X.abutmentFiltrationι _ _)›
      have hz0 : z = 0 := (ModuleCat.isZero_iff_subsingleton.mp (by
        simpa only [Nat.cast_zero, zero_sub] using hZeroNeg)).elim z 0
      rw [hz0, map_zero] at hz
      have hx0 : (Module.AEval'.of φA.hom).symm x = 0 :=
        (ModuleCat.mono_iff_injective (abutIso.inv ≫ inv (X.abutmentFiltrationι 0 0) ≫ eC)).1
          inferInstance (hz.symm.trans (map_zero _).symm)
      exact (Module.AEval'.of φA.hom).symm.injective (hx0.trans (map_zero _).symm)
    | succ d' =>
      let eZ : X.abutmentFiltration (((d' + 1 : ℕ) : ℤ) - 1) (-((d' + 1 : ℕ) : ℤ)) ⟶
          X.abutmentFiltration (d' : ℤ) (-((d' + 1 : ℕ) : ℤ)) :=
        eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-((d' + 1 : ℕ) : ℤ))) (by omega))
      refine ⟨Module.AEval'.of (opEndo d').hom (eZ.hom z), ?_⟩
      apply (Module.AEval'.of φA.hom).symm.injective
      change (X.abutmentFiltrationι d' (-((d' + 1 : ℕ) : ℤ)) ≫ abutIso.hom).hom (eZ.hom z) =
        (Module.AEval'.of φA.hom).symm x
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Category.assoc,
        hιC (by omega : ((d' + 1 : ℕ) : ℤ) - 1 = (d' : ℤ)),
        ← X.abutmentFiltrationMap_ι (((d' + 1 : ℕ) : ℤ) - 1) (-((d' + 1 : ℕ) : ℤ)),
        Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, hz,
        ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Category.assoc, Category.assoc,
        ← Category.assoc eC, hιC (sub_add_cancel ((d' + 1 : ℕ) : ℤ) 1).symm,
        ← Category.assoc (inv (X.abutmentFiltrationι _ _)), IsIso.inv_hom_id, Category.id_comp,
        Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
  · intro hx; cases d with
    | zero => rw [show fil 0 = ⊥ from rfl, Submodule.mem_bot] at hx; simp [hx]
    | succ d' =>
      obtain ⟨y, rfl⟩ := hx
      apply (Module.AEval'.of ψd.hom).symm.injective
      change edgeTopℤ.hom ((X.abutmentFiltrationι d' (-((d' + 1 : ℕ) : ℤ)) ≫
        abutIso.hom).hom ((Module.AEval'.of (opEndo d').hom).symm y)) = 0
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
      let eZ' : X.abutmentFiltration (d' : ℤ) (-((d' + 1 : ℕ) : ℤ)) ⟶
          X.abutmentFiltration (((d' + 1 : ℕ) : ℤ) - 1) (-((d' + 1 : ℕ) : ℤ)) :=
        eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-((d' + 1 : ℕ) : ℤ))) (by omega))
      have hStep : X.abutmentFiltrationι (d' : ℤ) (-((d' + 1 : ℕ) : ℤ)) =
          eZ' ≫ X.abutmentFiltrationMap (((d' + 1 : ℕ) : ℤ) - 1) (-((d' + 1 : ℕ) : ℤ)) ≫
            eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-((d' + 1 : ℕ) : ℤ)))
              (sub_add_cancel ((d' + 1 : ℕ) : ℤ) 1)) ≫
            X.abutmentFiltrationι ((d' + 1 : ℕ) : ℤ) (-((d' + 1 : ℕ) : ℤ)) := by
        rw [hιC (sub_add_cancel ((d' + 1 : ℕ) : ℤ) 1), X.abutmentFiltrationMap_ι,
          hιC (by omega : (d' : ℤ) = ((d' + 1 : ℕ) : ℤ) - 1)]
      have h0 : (X.abutmentFiltrationι (d' : ℤ) (-((d' + 1 : ℕ) : ℤ)) ≫ abutIso.hom) ≫
          edgeTopℤ = 0 := by
        rw [hedge_def, Category.assoc, Iso.hom_inv_id_assoc, hStep]
        simp only [Category.assoc, IsIso.hom_inv_id_assoc]
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, cokernel.condition_assoc,
          zero_comp, comp_zero]
      rw [h0]; rfl


private lemma abstract_edgeFactor {X : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt} (Φ : X ⟶ X)
    (E_ss : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2) (ψ : E_ss ⟶ E_ss)
    (hQ1 : IsFirstQuadrant E_ss) {A B : ModuleCat.{0} ℤ} (φA : A ⟶ A) (φB : B ⟶ B)
    (pMap : A ⟶ B) (hcomm : pMap.hom.comp φA.hom = φB.hom.comp pMap.hom)
    (d : ℕ) (abutIso : X.abutment (-d) ≅ A) [IsIso (X.abutmentFiltrationι d (-d))]
    (hZeroNeg : IsZero (X.abutmentFiltration (-1) (-d)))
    (eGr : ((E_ss.page (d + 2) (by omega)).X (d, 0)) ≅
      cokernel (X.abutmentFiltrationMap ((d : ℤ) - 1) (-((d : ℤ) + 0))))
    (baseIsoℤ : ((E_ss.page 2 le_rfl).X (d, 0)) ≅ B)
    (hAbutNat : (Φ.hom (-d)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫ abutIso.hom =
      abutIso.hom ≫ φA)
    (hFilNat : ∀ q : ℤ,
      let opEndo := Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
      ((X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom).comp opEndo.hom =
        φA.hom.comp (X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom)
    (hGrNat :
      let opD := Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ d))
        (homOfLE (le_top : (d : EInt) ≤ ⊤)) (-d)
      opD ≫ eqToHom (congrArg (fun u ↦
        X.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm) ≫
        cokernel.π (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap ((d : ℤ) - 1) u))
          (by omega : -(d : ℤ) = -((d : ℤ) + 0))) ≫ eGr.inv =
      eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm) ≫
        cokernel.π (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap ((d : ℤ) - 1) u))
          (by omega : -(d : ℤ) = -((d : ℤ) + 0))) ≫ eGr.inv ≫ ((ψ.hom (d + 2) (by omega)).f (d, 0)))
    (hbaseNat : ((ψ.hom 2 le_rfl).f (d, 0)) ≫ baseIsoℤ.hom = baseIsoℤ.hom ≫ φB)
    (hfacℤ :
      (abutIso.inv ≫ inv (X.abutmentFiltrationι d (-d)) ≫
        eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm) ≫
        cokernel.π (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap ((d : ℤ) - 1) u))
          (by omega : -(d : ℤ) = -((d : ℤ) + 0))) ≫ eGr.inv) ≫
      (pageCastHom E_ss (d, 0) (by omega) (by omega) (by omega) ≫ intBaseEdgeMono E_ss hQ1 d d) ≫
      baseIsoℤ.hom = pMap) :
    let ss := aevalSpectralSequence E_ss ψ
    let fil : ℕ → Submodule (Polynomial ℤ) (aevalModuleObj φA.hom)
      | 0 => ⊥
      | r + 1 => LinearMap.range (aevalModuleHom (X.abutmentFiltrationι (r : ℤ) (-d) ≫
        abutIso.hom).hom
          (hFilNat (r : ℤ))).hom
    ∃ (edgeTop : aevalModuleObj φA.hom ⟶ (ss.page (d + 2) (by omega)).X (d, 0))
      (edgeMono : (ss.page (d + 2) (by omega)).X (d, 0) ⟶ (ss.page 2 le_rfl).X (d, 0))
      (baseIso : (ss.page 2 le_rfl).X (d, 0) ≅ aevalModuleObj φB.hom),
      Epi edgeTop ∧ Mono edgeMono ∧
      aevalModuleHom pMap.hom hcomm = edgeTop ≫ edgeMono ≫ baseIso.hom ∧
      LinearMap.ker edgeTop.hom = fil d := by
  intro ss fil
  let eC_d := eqToHom (congrArg (fun u ↦
    X.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm)
  let eCok_d := eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap ((d : ℤ) - 1) u))
    (by omega : -(d : ℤ) = -((d : ℤ) + 0)))
  let edgeTopℤ : A ⟶ ((E_ss.page (d + 2) (by omega)).X (d, 0)) :=
    abutIso.inv ≫ inv (X.abutmentFiltrationι d (-d)) ≫ eC_d ≫
      cokernel.π (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫ eCok_d ≫ eGr.inv
  have hedgeTop_nat : edgeTopℤ.hom.comp φA.hom =
      (((ψ.hom (d + 2) (by omega)).f (d, 0)).hom).comp edgeTopℤ.hom := by
    have hA1 : φA ≫ abutIso.inv = abutIso.inv ≫ (Φ.hom (-d)).app (mk₁ (homOfLE bot_le)) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← hAbutNat]
    have hA2 : (Φ.hom (-d)).app (mk₁ (homOfLE bot_le)) ≫ inv (X.abutmentFiltrationι d (-d)) =
        inv (X.abutmentFiltrationι d (-d)) ≫
          Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ d))
            (homOfLE (le_top : (d : EInt) ≤ ⊤)) (-d) := by
      apply (cancel_mono (X.abutmentFiltrationι d (-d))).1
      exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans <|
        (Category.comp_id _).trans <| (IsIso.inv_hom_id_assoc _ _).symm.trans <|
        (congrArg (_ ≫ ·) (abutmentFiltrationι_naturality Φ d (-d)).symm).trans
          (Category.assoc _ _ _).symm
    have h1 : φA ≫ edgeTopℤ = edgeTopℤ ≫ ((ψ.hom (d + 2) (by omega)).f (d, 0)) := by
      dsimp only [edgeTopℤ]
      refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hA1).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (abutIso.inv ≫ ·) ?_).trans
          (Category.assoc _ _ _).symm
      refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hA2).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (inv (X.abutmentFiltrationι d (-d)) ≫ ·) ?_).trans
          (Category.assoc _ _ _).symm
      exact hGrNat.trans <| ((Category.assoc _ _ _).trans <|
        (congrArg (eC_d ≫ ·) (Category.assoc _ _ _)).trans
          (congrArg (eC_d ≫ cokernel.π (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫ ·)
            (Category.assoc _ _ _))).symm
    exact congrArg ModuleCat.Hom.hom h1
  let edgeTop := aevalModuleHom edgeTopℤ.hom hedgeTop_nat
  have hEpiTop : Epi edgeTop := (ModuleCat.epi_iff_surjective edgeTop).2 fun y ↦ by
    obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective edgeTopℤ).1 inferInstance
      ((Module.AEval'.of (((ψ.hom (d + 2) (by omega)).f (d, 0)).hom)).symm y)
    refine ⟨Module.AEval'.of φA.hom a,
      (Module.AEval'.of (((ψ.hom (d + 2) (by omega)).f (d, 0)).hom)).symm.injective ha⟩
  let edgeMonoℤ : ((E_ss.page (d + 2) (by omega)).X (d, 0)) ⟶ ((E_ss.page 2 le_rfl).X (d, 0)) :=
    pageCastHom E_ss (d, 0) (by omega) (by omega) (by omega) ≫ intBaseEdgeMono E_ss hQ1 d d
  have hedgeMono_nat : edgeMonoℤ.hom.comp (((ψ.hom (d + 2) (by omega)).f (d, 0)).hom) =
      (((ψ.hom 2 le_rfl).f (d, 0)).hom).comp edgeMonoℤ.hom := by
    have hcast : ∀ {a b : ℤ} (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
        ((ψ.hom a ha).f (d, 0)) ≫ pageCastHom E_ss (d, 0) h ha hb =
          pageCastHom E_ss (d, 0) h ha hb ≫ ((ψ.hom b hb).f (d, 0)) := by
      rintro a _ rfl _ _; simp [pageCastHom_rfl]
    have h1 : ((ψ.hom (d + 2) (by omega)).f (d, 0)) ≫ edgeMonoℤ =
        edgeMonoℤ ≫ ((ψ.hom 2 le_rfl).f (d, 0)) := by
      dsimp only [edgeMonoℤ]
      rw [← Category.assoc, hcast (by omega) (by omega) (by omega),
        Category.assoc, intBaseEdgeMono_naturality hQ1 hQ1 ψ d d, Category.assoc]
    exact congrArg ModuleCat.Hom.hom h1
  let edgeMono := aevalModuleHom edgeMonoℤ.hom hedgeMono_nat
  have hisoCast : ∀ {a b : ℤ} (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
      IsIso (pageCastHom E_ss (d, 0) h ha hb) := by
    rintro a _ rfl _ _; rw [pageCastHom_rfl]; infer_instance
  have := hisoCast (by omega : (d : ℤ) + 2 = 2 + d) (by omega) (by omega)
  have := mono_intBaseEdgeMono E_ss hQ1 d d
  have hMonoEdge : Mono edgeMono := (ModuleCat.mono_iff_injective edgeMono).2 fun a b hab ↦
    (Module.AEval'.of (((ψ.hom (d + 2) (by omega)).f (d, 0)).hom)).symm.injective <|
      (ModuleCat.mono_iff_injective edgeMonoℤ).1 inferInstance <|
        congrArg (Module.AEval'.of (((ψ.hom 2 le_rfl).f (d, 0)).hom)).symm hab
  refine ⟨edgeTop, edgeMono, aevalModuleIso baseIsoℤ hbaseNat, hEpiTop, hMonoEdge, ?_, ?_⟩
  · apply ModuleCat.hom_ext; ext x; apply (Module.AEval'.of φB.hom).symm.injective
    exact congrArg (fun u : A ⟶ B ↦ u.hom ((Module.AEval'.of φA.hom).symm x)) hfacℤ.symm
  · exact abstract_ker_edgeTop Φ φA ((ψ.hom (d + 2) (by omega)).f (d, 0)) d abutIso hZeroNeg
      (eGr ≪≫ eqToIso (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap ((d : ℤ) - 1) u))
        (by omega : -((d : ℤ) + 0) = -(d : ℤ))))
      hFilNat (by dsimp only [edgeTopℤ, eC_d, eCok_d, Iso.trans_inv, eqToIso.inv]) hedgeTop_nat

private lemma equivariantSerreSS_edgeFactor {E B : TopCat.{0}}
    {p : E ⟶ B} (hp : TauCeti.IsHurewiczFibration.{0} p) (_Λ : TauCeti.LiftingFunction p.hom)
    {φE : E ⟶ E} {φB : B ⟶ B}
    (hcomm : φE ≫ p = p ≫ φB) (lift : CellularHurewiczLift φE φB)
    (hfib_H0 : ∀ b : TauCeti.sigmaCWApproximation B,
      IsIso (((TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p).fiber b).singularHomology₀ε
        (ModuleCat.of ℤ ℤ)))
    (d : ℕ) :
    let ΓB := TauCeti.sigmaCWApproximation B
    let g := TauCeti.sigmaCWApproximationMap B
    let p₁ := TopCat.pullbackFst g p
    let E_ss := arbitraryBaseHomologicalSerreSS p ℤ
    let ψ : E_ss ⟶ E_ss := homologicalSerreSSMap lift.sq lift.hfCell ℤ
    let ss := aevalSpectralSequence E_ss ψ
    let Fch := TauCeti.singularChains ℤ
    let X := p.arbitraryBaseSerreSpectralObject ℤ
    let Φ_E : X ⟶ X := CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 Fch)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁)
      lift.fE' (mapsTo_preimageSkeleton_of_isCellular lift.sq lift.hfCell))
    let abutIso := TauCeti.TopCat.arbitraryBaseSerreAbutmentIso hp.mem_serreFibrations ℤ d
    let opEndo (q : ℤ) := Abelian.SpectralObject.opcyclesMapOfHom Φ_E
      (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
    (hAbutNat : (Φ_E.hom (-d)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫ abutIso.hom =
      abutIso.hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE) →
    (hFilNat : ∀ q : ℤ, ((X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom).comp (opEndo q).hom =
      (singularHomologyIntMap d φE).comp (X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom) →
    (hGradedNat : ∀ (s t : ℤ) (hs : s + 1 ≤ d + 2) (ht : t + 2 ≤ d + 2) (hst : s + t = d),
      let eGr := arbitraryBaseHomologicalSerreSSPageXIsoGraded hp.mem_serreFibrations ℤ
        (d + 2) (by omega) s t hs ht
      opEndo s ≫ eqToHom (congrArg (fun u ↦
        X.abutmentFiltration u (-d)) (sub_add_cancel s 1).symm) ≫
        cokernel.π (X.abutmentFiltrationMap (s - 1) (-d)) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap (s - 1) u))
          (by omega : -(d : ℤ) = -(s + t))) ≫ eGr.inv =
      eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel s 1).symm) ≫
        cokernel.π (X.abutmentFiltrationMap (s - 1) (-d)) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap (s - 1) u))
          (by omega : -(d : ℤ) = -(s + t))) ≫ eGr.inv ≫
        ((ψ.hom (d + 2) (by omega)).f (s, t))) →
    let fil : ℕ → Submodule (Polynomial ℤ) (aevalModuleObj (singularHomologyIntMap d φE))
      | 0 => ⊥
      | r + 1 => LinearMap.range (aevalModuleHom (X.abutmentFiltrationι (r : ℤ) (-d) ≫
        abutIso.hom).hom
          (hFilNat (r : ℤ))).hom
    ∃ (edgeTop : aevalModuleObj (singularHomologyIntMap d φE) ⟶
        (ss.page (d + 2) (by omega)).X (d, 0))
      (edgeMono : (ss.page (d + 2) (by omega)).X (d, 0) ⟶ (ss.page 2 le_rfl).X (d, 0))
      (baseIso : (ss.page 2 le_rfl).X (d, 0) ≅ aevalModuleObj (singularHomologyIntMap d φB)),
      Epi edgeTop ∧ Mono edgeMono ∧
      aevalModuleHom (singularHomologyIntMap d p) (singularHomologyIntMap_comm hcomm d) =
        edgeTop ≫ edgeMono ≫ baseIso.hom ∧
      LinearMap.ker edgeTop.hom = fil d := by
  intro ΓB g p₁ E_ss ψ ss Fch X Φ_E abutIso opEndo hAbutNat hFilNat hGradedNat fil
  let p₂ := TopCat.pullbackSnd g p
  have hp₁ : TauCeti.TopCat.serreFibrations p₁ :=
    TauCeti.TopCat.mem_serreFibrations_pullbackFst hp.mem_serreFibrations g
  have hgW : g.hom.IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  have hQ1 : IsFirstQuadrant E_ss :=
    isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp.mem_serreFibrations ℤ
  have : IsIso (X.abutmentFiltrationι d (-d)) :=
    TauCeti.TopCat.isIso_arbitraryBaseSerreSpectralObject_abutmentFiltrationι
      hp.mem_serreFibrations ℤ d le_rfl
  obtain ⟨eB, heB_nat, heB_fac⟩ := serreEdgeBaseIso hp₁ lift.sq lift.hfCell hfib_H0 d
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map g) :=
    hgW.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) d
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map p₂) :=
    (TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd hp.mem_serreFibrations
      hgW).isIso_singularHomologyMap
      (ModuleCat.of ℤ ℤ) d
  let baseIsoℤ : ((E_ss.page 2 le_rfl).X (d, 0)) ≅ singularHomologyInt d B :=
    eB ≪≫ asIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map g)
  have hbaseNat : ((ψ.hom 2 le_rfl).f (d, 0)) ≫ baseIsoℤ.hom =
      baseIsoℤ.hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φB := by
    have h4 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map lift.fB' ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map g =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map g ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φB := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact singularHomologyMap_congr_homotopic_cat ⟨lift.H.symm⟩ d
    dsimp only [baseIsoℤ, Iso.trans_hom, asIso_hom]
    rw [reassoc_of% heB_nat, h4, Category.assoc]
  have habut_inv : abutIso.inv =
      inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map p₂) ≫
      (TauCeti.chainFiltrationAbutmentIso Fch
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁) d).inv := by
    apply (cancel_mono abutIso.hom).1
    refine (Iso.inv_hom_id abutIso).trans ?_
    symm
    refine (congrArg (_ ≫ ·)
      (TauCeti.TopCat.arbitraryBaseSerreAbutmentIso_hom hp.mem_serreFibrations ℤ d)).trans ?_
    exact (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans (IsIso.inv_hom_id _)
  refine abstract_edgeFactor Φ_E E_ss ψ hQ1
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE)
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φB)
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map p)
    (singularHomologyIntMap_comm hcomm d) d abutIso
    (TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration p₁ ℤ (univ : Set ΓB) (by omega)
      (-d))
    (arbitraryBaseHomologicalSerreSSPageXIsoGraded hp.mem_serreFibrations ℤ (d + 2) (by omega)
      d 0 (by omega) (by omega))
    baseIsoℤ hAbutNat hFilNat (hGradedNat d 0 (by omega) (by omega) (add_zero _)) hbaseNat ?_
  have hpb : p₁ ≫ g = p₂ ≫ p := TopCat.hom_ext <| ContinuousMap.ext fun x ↦ x.2
  have hedge : (abutIso.inv ≫ inv (X.abutmentFiltrationι d (-d)) ≫
      eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm) ≫
      cokernel.π (X.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫
      eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap ((d : ℤ) - 1) u))
        (by omega : -(d : ℤ) = -((d : ℤ) + 0))) ≫
      (arbitraryBaseHomologicalSerreSSPageXIsoGraded hp.mem_serreFibrations ℤ (d + 2) (by omega)
        d 0 (by omega) (by omega)).inv) =
      inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map p₂) ≫
        serreEdgeTop hp₁ d :=
    (congrArg (· ≫ _) habut_inv).trans (Category.assoc _ _ _)
  dsimp only [baseIsoℤ, Iso.trans_hom, asIso_hom]
  rw [hedge, Category.assoc]
  have hstep : serreEdgeTop hp₁ d ≫
      (pageCastHom E_ss (d, 0) (by omega) (by omega) (by omega) ≫ intBaseEdgeMono E_ss hQ1 d d) ≫
      eB.hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map g =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map p₁ ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map g := by
    rw [← Category.assoc (pageCastHom .. ≫ intBaseEdgeMono ..),
      ← Category.assoc (serreEdgeTop hp₁ d)]
    exact congrArg (· ≫ _) heB_fac
  rw [hstep, ← Functor.map_comp, hpb, Functor.map_comp, IsIso.inv_hom_id_assoc]

private lemma torOne_map_naturality {A A' B B' : ModuleCat.{0} ℤ}
    (f : A ⟶ A') (g : B ⟶ B') (φA : A ⟶ A) (φA' : A' ⟶ A') (hA : φA ≫ f = f ≫ φA')
    (φB : B ⟶ B) (φB' : B' ⟶ B') (hB : φB ≫ g = g ≫ φB') :
    (((Tor (ModuleCat.{0} ℤ) 1).map φA).app B ≫ ((Tor (ModuleCat.{0} ℤ) 1).obj A).map φB) ≫
      (((Tor (ModuleCat.{0} ℤ) 1).map f).app B ≫ ((Tor (ModuleCat.{0} ℤ) 1).obj A').map g) =
    (((Tor (ModuleCat.{0} ℤ) 1).map f).app B ≫ ((Tor (ModuleCat.{0} ℤ) 1).obj A').map g) ≫
      (((Tor (ModuleCat.{0} ℤ) 1).map φA').app B' ≫
        ((Tor (ModuleCat.{0} ℤ) 1).obj A').map φB') := by
  have h1 : ((Tor (ModuleCat.{0} ℤ) 1).obj A).map φB ≫ ((Tor (ModuleCat.{0} ℤ) 1).map f).app B =
      ((Tor (ModuleCat.{0} ℤ) 1).map f).app B ≫ ((Tor (ModuleCat.{0} ℤ) 1).obj A').map φB :=
    ((Tor (ModuleCat.{0} ℤ) 1).map f).naturality φB
  have h2 : ((Tor (ModuleCat.{0} ℤ) 1).obj A').map g ≫ ((Tor (ModuleCat.{0} ℤ) 1).map φA').app B' =
      ((Tor (ModuleCat.{0} ℤ) 1).map φA').app B ≫ ((Tor (ModuleCat.{0} ℤ) 1).obj A').map g :=
    ((Tor (ModuleCat.{0} ℤ) 1).map φA').naturality g
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← Category.assoc (((Tor _ 1).map φA).app B), ← NatTrans.comp_app,
    ← Functor.map_comp, hA, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    ← Functor.map_comp, hB, Functor.map_comp, reassoc_of% h2]

private lemma equivariantSerreSS_uctExact {E B : TopCat.{0}} [SimplyConnectedSpace B]
    {p : E ⟶ B} (hp : TauCeti.IsHurewiczFibration.{0} p) (Λ : TauCeti.LiftingFunction p.hom)
    (b₀ : B) {φE : E ⟶ E} {φB : B ⟶ B}
    (hcomm : φE ≫ p = p ≫ φB) (hfix : φB b₀ = b₀) (lift : CellularHurewiczLift φE φB)
    (heF_nat : ∀ q : ℕ,
      let ΓB := TauCeti.sigmaCWApproximation B
      let g := TauCeti.sigmaCWApproximationMap B
      let Λ₁ := pullbackLiftingFunction Λ g
      let b₁ : ΓB := Classical.choice inferInstance
      let Hq := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
      let eF := Hq.mapIso (p.fiberPullbackFstIso g b₁) ≪≫ scFiberTransIso Λ ℤ (g b₁) b₀ q
      (Hq.map (lift.sq.fiberMap b₁) ≫ (scFiberTransIso Λ₁ ℤ (lift.fB' b₁) b₁ q).hom) ≫ eF.hom =
        eF.hom ≫ Hq.map (fiberEndMap p b₀ φE φB hcomm hfix))
    (r q : ℕ) (hr : 1 ≤ r) :
    let E_ss := arbitraryBaseHomologicalSerreSS p ℤ
    let ψ : E_ss ⟶ E_ss := homologicalSerreSSMap lift.sq lift.hfCell ℤ
    let ss := aevalSpectralSequence E_ss ψ
    ∃ (ι : (singularHomologyInt r B ⊗ singularHomologyInt q (p.fiber b₀) : ModuleCat.{0} ℤ) ⟶
        ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)))
      (π : ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)) ⟶
        (((Tor (ModuleCat.{0} ℤ) 1).obj (singularHomologyInt (r - 1) B)).obj
          (singularHomologyInt q (p.fiber b₀)))),
      Function.Exact ι.hom π.hom ∧
      ι.hom.comp ((ModuleCat.ofHom (singularHomologyIntMap r φB)) ⊗ₘ
        (ModuleCat.ofHom (singularHomologyIntMap q (fiberEndMap p b₀ φE φB hcomm hfix)))).hom =
        (polyXEnd (M := _)).comp ι.hom ∧
      π.hom.comp (polyXEnd (M := _)) =
        (torEnd 1 (ModuleCat.ofHom (singularHomologyIntMap (r - 1) φB))
          (ModuleCat.ofHom (singularHomologyIntMap q
            (fiberEndMap p b₀ φE φB hcomm hfix)))).comp π.hom := by
  intro E_ss ψ ss
  let ΓB := TauCeti.sigmaCWApproximation B
  let g := TauCeti.sigmaCWApproximationMap B
  let p₁ := TopCat.pullbackFst g p
  let Λ₁ := pullbackLiftingFunction Λ g
  let b₁ : ΓB := Classical.choice inferInstance
  have hp₁ : TauCeti.TopCat.serreFibrations p₁ :=
    TauCeti.TopCat.mem_serreFibrations_pullbackFst hp.mem_serreFibrations g
  have hgW : g.hom.IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  let Kc := TauCeti.cellularChainComplex (univ : Set ΓB) (ModuleCat.of ℤ ℤ)
  let fK : Kc ⟶ Kc := TauCeti.cellularChainComplexMap (univ : Set ΓB) (univ : Set ΓB) lift.hfCell
    (ModuleCat.of ℤ ℤ)
  let eBase (k : ℕ) : Kc.homology k ≅ singularHomologyInt k B :=
    have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map g) :=
      hgW.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) k
    TauCeti.cellularSingularHomologyIsoUniv (ModuleCat.of ℤ ℤ) k ≪≫
      asIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map g)
  have heBase_nat : ∀ k : ℕ, HomologicalComplex.homologyMap fK k ≫ (eBase k).hom =
      (eBase k).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map φB :=
    fun k ↦ by
      dsimp only [eBase, Iso.trans_hom, asIso_hom]
      rw [TauCeti.cellularSingularHomologyIsoUniv_hom]
      simp only [Category.assoc]
      rw [TauCeti.cellularSingularHomologyIsoOfCWComplex_hom_naturality_assoc]
      congr 1
      rw [← Functor.map_comp_assoc]
      refine Eq.trans (congrArg (· ≫ _) (congrArg
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map)
        (show _ = (TopCat.isoOfHomeo (Homeomorph.Set.univ ΓB)).hom ≫ lift.fB' from
          TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl))) ?_
      rw [Functor.map_comp_assoc]
      congr 1
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact singularHomologyMap_congr_homotopic_cat ⟨lift.H.symm⟩ k
  let M₁ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (p₁.fiber b₁)
  let eF : M₁ ≅ singularHomologyInt q (p.fiber b₀) :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).mapIso
      (p.fiberPullbackFstIso g b₁) ≪≫ scFiberTransIso Λ ℤ (g b₁) b₀ q
  let ψF : M₁ ⟶ M₁ :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map (lift.sq.fiberMap
      b₁) ≫
      (scFiberTransIso Λ₁ ℤ (lift.fB' b₁) b₁ q).hom
  have heF : ψF ≫ eF.hom = eF.hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ ℤ)).map (fiberEndMap p b₀ φE φB hcomm hfix) := heF_nat q
  let eRow := serreFirstPageRowIsoCellularChainComplexOfLifting Λ₁ ℤ b₁ q ≪≫
    (cellularChainComplexTensorIso (univ : Set ΓB) ℤ M₁).symm
  obtain ⟨ι₀, π₀, hEx₀, hι₀, hπ₀⟩ := uctOfTensoredComplex Kc fK M₁ ψF r hr
  let eId : (ModuleCat.restrictScalars Polynomial.C).obj
        (aevalModuleObj ((ψ.hom 2 le_rfl).f (r, q)).hom) ≅
      ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)) :=
    { hom := intHomOfAdd (AddMonoidHom.id _)
      inv := intHomOfAdd (AddMonoidHom.id _)
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  let eMid : (((tensorRight M₁).mapHomologicalComplex (ComplexShape.down ℕ)).obj Kc).homology r ≅
      ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)) :=
    (HomologicalComplex.homologyMapIso eRow r).symm ≪≫
      rowHomologyIsoPageTwo hp₁ q r ≪≫
      (restrictAevalObjIso ((ψ.hom 2 le_rfl).f (r, q))).symm ≪≫ eId
  let polyXHom : ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)) ⟶
      ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)) :=
    intHomOfAdd (polyXEnd (M := (ss.page 2 le_rfl).X (r, q))).toAddMonoidHom
  have heMid_nat : HomologicalComplex.homologyMap (tensorRightEndo Kc fK ψF) r ≫ eMid.hom =
      eMid.hom ≫ polyXHom := by
    have h1 : HomologicalComplex.homologyMap (tensorRightEndo Kc fK ψF) r ≫
          (HomologicalComplex.homologyMapIso eRow r).inv =
        (HomologicalComplex.homologyMapIso eRow r).inv ≫
          HomologicalComplex.homologyMap (serreFirstPageRowMap lift.sq lift.hfCell q) r := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, HomologicalComplex.homologyMapIso_hom,
        ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        serreFirstPageRow_naturality Λ₁ lift.sq lift.hfCell b₁ q]
    have h2 := rowHomologyIsoPageTwo_naturality hp₁ lift.sq lift.hfCell q r
    have h3 : ((ψ.hom 2 le_rfl).f (r, q)) ≫
          (restrictAevalObjIso ((ψ.hom 2 le_rfl).f (r, q))).inv ≫ eId.hom =
        (restrictAevalObjIso ((ψ.hom 2 le_rfl).f (r, q))).inv ≫ eId.hom ≫ polyXHom :=
      ModuleCat.hom_ext <| LinearMap.ext fun a ↦
        (Module.AEval'.of ((ψ.hom 2 le_rfl).f (r, q)).hom).symm.injective <| by
          change (Module.AEval'.of ((ψ.hom 2 le_rfl).f (r, q)).hom).symm
              (Module.AEval'.of ((ψ.hom 2 le_rfl).f (r, q)).hom (((ψ.hom 2 le_rfl).f (r,
                q)).hom a)) =
            (Module.AEval'.of ((ψ.hom 2 le_rfl).f (r, q)).hom).symm
              ((Polynomial.X : Polynomial ℤ) • Module.AEval'.of ((ψ.hom 2 le_rfl).f (r, q)).hom a)
          rw [LinearEquiv.symm_apply_apply, Module.AEval'.of_symm_X_smul,
            LinearEquiv.symm_apply_apply]
    dsimp only [eMid, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, h3]
  let ι : (singularHomologyInt r B ⊗ singularHomologyInt q (p.fiber b₀) : ModuleCat.{0} ℤ) ⟶
      ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)) :=
    ((eBase r).inv ⊗ₘ eF.inv) ≫ ι₀ ≫ eMid.hom
  let tIso : (((Tor (ModuleCat.{0} ℤ) 1).obj (Kc.homology (r - 1))).obj M₁) ⟶
      (((Tor (ModuleCat.{0} ℤ) 1).obj (singularHomologyInt (r - 1) B)).obj
        (singularHomologyInt q (p.fiber b₀))) :=
    ((Tor (ModuleCat.{0} ℤ) 1).map (eBase (r - 1)).hom).app M₁ ≫
      ((Tor (ModuleCat.{0} ℤ) 1).obj (singularHomologyInt (r - 1) B)).map eF.hom
  have htIso : IsIso tIso := by
    let eT1 := ((Tor (ModuleCat.{0} ℤ) 1).mapIso (eBase (r - 1))).app M₁
    have : IsIso (((Tor (ModuleCat.{0} ℤ) 1).map (eBase (r - 1)).hom).app M₁) := by
      change IsIso eT1.hom; exact eT1.isIso_hom
    dsimp only [tIso]; infer_instance
  let π : ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)) ⟶
      (((Tor (ModuleCat.{0} ℤ) 1).obj (singularHomologyInt (r - 1) B)).obj
        (singularHomologyInt q (p.fiber b₀))) :=
    eMid.inv ≫ π₀ ≫ tIso
  refine ⟨ι, π, ?_, ?_, ?_⟩
  · intro y
    have hiff : π.hom y = 0 ↔ π₀.hom (eMid.inv.hom y) = 0 := by
      change tIso.hom (π₀.hom (eMid.inv.hom y)) = 0 ↔ π₀.hom (eMid.inv.hom y) = 0
      exact ⟨fun h ↦
        (ModuleCat.mono_iff_injective tIso).1 inferInstance (h.trans (map_zero _).symm),
        fun h ↦ by rw [h, map_zero]⟩
    rw [hiff, hEx₀ (eMid.inv.hom y)]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨((eBase r).hom ⊗ₘ eF.hom).hom a, ?_⟩
      dsimp only [ι]
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Category.assoc,
        tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, tensorHom_id,
        id_whiskerRight, Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ha]
      exact ConcreteCategory.congr_hom eMid.inv_hom_id y
    · rintro ⟨b, hb⟩
      refine ⟨((eBase r).inv ⊗ₘ eF.inv).hom b, ?_⟩
      rw [← hb]; dsimp only [ι]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact (ConcreteCategory.congr_hom eMid.hom_inv_id _).symm
  · have hcat : ((((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map φB) ⊗ₘ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
          (fiberEndMap p b₀ φE φB hcomm hfix))) ≫ ι =
        ι ≫ polyXHom := by
      have hB : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).map φB ≫
          (eBase r).inv = (eBase r).inv ≫ HomologicalComplex.homologyMap fK r := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, heBase_nat r]
      have hF : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
          (fiberEndMap p b₀ φE φB hcomm hfix) ≫ eF.inv = eF.inv ≫ ψF := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, heF]
      dsimp only [ι]
      rw [← Category.assoc, tensorHom_comp_tensorHom, hB, hF, ← tensorHom_comp_tensorHom,
        Category.assoc, Category.assoc, ← Category.assoc _ ι₀, ← hι₀,
        Category.assoc, heMid_nat, Category.assoc]
    exact LinearMap.ext fun z ↦ ConcreteCategory.congr_hom hcat z
  · have hcat : polyXHom ≫ π =
        π ≫ (((Tor (ModuleCat.{0} ℤ) 1).map
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) (r - 1)).obj (ModuleCat.of ℤ ℤ)).map
                φB)).app _ ≫
          ((Tor (ModuleCat.{0} ℤ) 1).obj _).map
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
              (fiberEndMap p b₀ φE φB hcomm hfix))) := by
      have heMid_inv : polyXHom ≫ eMid.inv =
          eMid.inv ≫ HomologicalComplex.homologyMap (tensorRightEndo Kc fK ψF) r := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← heMid_nat]
      have hTor := torOne_map_naturality (eBase (r - 1)).hom eF.hom
        (HomologicalComplex.homologyMap fK (r - 1))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (r - 1)).obj (ModuleCat.of ℤ ℤ)).map φB)
        (heBase_nat (r - 1)) ψF
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
          (fiberEndMap p b₀ φE φB hcomm hfix)) heF
      dsimp only [π, tIso]
      simp only [Category.assoc] at hTor ⊢
      rw [reassoc_of% heMid_inv, reassoc_of% hπ₀, hTor]
    exact LinearMap.ext fun z ↦ ConcreteCategory.congr_hom hcat z

private def scHomologyIsoCokernel {S : ShortComplex (ModuleCat.{0} ℤ)} (hg : S.g = 0) :
    S.homology ≅ cokernel S.f :=
  have := S.isIso_homologyι hg
  asIso S.homologyι ≪≫ S.opcyclesIsoCokernel

private lemma scHomologyIsoCokernel_naturality {S T : ShortComplex (ModuleCat.{0} ℤ)}
    (φ : S ⟶ T) (hS : S.g = 0) (hT : T.g = 0) :
    ShortComplex.homologyMap φ ≫ (scHomologyIsoCokernel hT).hom =
      (scHomologyIsoCokernel hS).hom ≫ cokernel.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm := by
  have := S.isIso_homologyι hS; have := T.isIso_homologyι hT
  dsimp only [scHomologyIsoCokernel, Iso.trans_hom, asIso_hom]
  rw [ShortComplex.homologyι_naturality_assoc, Category.assoc]
  congr 1; rw [← cancel_epi S.pOpcycles, ShortComplex.p_opcyclesMap_assoc]
  simp [ShortComplex.opcyclesIsoCokernel]

private noncomputable def equivariantSerreSS_fiberEdgeIso {E B : TopCat.{0}}
    [SimplyConnectedSpace B] {p : E ⟶ B} (hp : TauCeti.IsHurewiczFibration.{0} p)
    (Λ : TauCeti.LiftingFunction p.hom) (b₀ : B)
    {φE : E ⟶ E} {φB : B ⟶ B} (hcomm : φE ≫ p = p ≫ φB) (hfix : φB b₀ = b₀)
    (lift : CellularHurewiczLift φE φB)
    (heF_nat : ∀ q : ℕ,
      let ΓB := TauCeti.sigmaCWApproximation B
      let g := TauCeti.sigmaCWApproximationMap B
      let Λ₁ := pullbackLiftingFunction Λ g
      let b₁ : ΓB := Classical.choice inferInstance
      let Hq := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
      let eF := Hq.mapIso (p.fiberPullbackFstIso g b₁) ≪≫ scFiberTransIso Λ ℤ (g b₁) b₀ q
      (Hq.map (lift.sq.fiberMap b₁) ≫ (scFiberTransIso Λ₁ ℤ (lift.fB' b₁) b₁ q).hom) ≫ eF.hom =
        eF.hom ≫ Hq.map (fiberEndMap p b₀ φE φB hcomm hfix)) (q : ℕ) :
    let E_ss := arbitraryBaseHomologicalSerreSS p ℤ
    let ψ : E_ss ⟶ E_ss := homologicalSerreSSMap lift.sq lift.hfCell ℤ
    ((aevalSpectralSequence E_ss ψ).page 2 le_rfl).X (0, q) ≅
      aevalModuleObj (singularHomologyIntMap q (fiberEndMap p b₀ φE φB hcomm hfix)) := by
  intro E_ss ψ
  let ΓB := TauCeti.sigmaCWApproximation B
  let g := TauCeti.sigmaCWApproximationMap B
  let p₁ := TopCat.pullbackFst g p
  let Λ₁ := pullbackLiftingFunction Λ g
  let b₁ : ΓB := Classical.choice inferInstance
  have hp₁ : TauCeti.TopCat.serreFibrations p₁ :=
    TauCeti.TopCat.mem_serreFibrations_pullbackFst hp.mem_serreFibrations g
  let Kc := TauCeti.cellularChainComplex (univ : Set ΓB) (ModuleCat.of ℤ ℤ)
  let fK : Kc ⟶ Kc := TauCeti.cellularChainComplexMap (univ : Set ΓB) (univ : Set ΓB) lift.hfCell
    (ModuleCat.of ℤ ℤ)
  let M₁ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (p₁.fiber b₁)
  let eF := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).mapIso
    (p.fiberPullbackFstIso g b₁) ≪≫ scFiberTransIso Λ ℤ (g b₁) b₀ q
  let ψF : M₁ ⟶ M₁ :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map (lift.sq.fiberMap
      b₁) ≫
      (scFiberTransIso Λ₁ ℤ (lift.fB' b₁) b₁ q).hom
  let TK := ((tensorRight M₁).mapHomologicalComplex (ComplexShape.down ℕ)).obj Kc
  let eRow := serreFirstPageRowIsoCellularChainComplexOfLifting Λ₁ ℤ b₁ q ≪≫
    (cellularChainComplexTensorIso (univ : Set ΓB) ℤ M₁).symm
  have hRowNat := serreFirstPageRow_naturality Λ₁ lift.sq lift.hfCell b₁ q
  have hRow2Nat := rowHomologyIsoPageTwo_naturality hp₁ lift.sq lift.hfCell q 0
  have hzeroK : (Kc.sc 0).g = 0 := Kc.shape 0 _ fun h ↦ by
    change (ComplexShape.down ℕ).next 0 + 1 = 0 at h; omega
  have hzeroTK : (TK.sc 0).g = 0 := TK.shape 0 _ fun h ↦ by
    change (ComplexShape.down ℕ).next 0 + 1 = 0 at h; omega
  have : IsIso (ΓB.singularHomology₀ε (ModuleCat.of ℤ ℤ)) :=
    isIso_singularHomology₀ε_of_pathConnected
  let eU : Kc.homology 0 ≅
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj ΓB :=
    TauCeti.cellularSingularHomologyIsoUniv (ModuleCat.of ℤ ℤ) 0
  let e0 : ((E_ss.page 2 le_rfl).X (0, q)) ≅ singularHomologyInt q (p.fiber b₀) :=
    (rowHomologyIsoPageTwo hp₁ q 0).symm ≪≫
      HomologicalComplex.homologyMapIso eRow 0 ≪≫
      scHomologyIsoCokernel hzeroTK ≪≫
      cokernelTensorRightIso (Kc.sc 0).f ≪≫
      whiskerRightIso (scHomologyIsoCokernel hzeroK).symm M₁ ≪≫
      whiskerRightIso eU M₁ ≪≫
      whiskerRightIso (asIso (ΓB.singularHomology₀ε (ModuleCat.of ℤ ℤ))) M₁ ≪≫
      (λ_ M₁) ≪≫ eF
  refine aevalModuleIso e0 ?_
  have h1 : ((ψ.hom 2 le_rfl).f ((0 : ℕ), q)) ≫ (rowHomologyIsoPageTwo hp₁ q 0).inv =
      (rowHomologyIsoPageTwo hp₁ q 0).inv ≫
        HomologicalComplex.homologyMap (serreFirstPageRowMap lift.sq lift.hfCell q) 0 := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← hRow2Nat]
  have h2 : HomologicalComplex.homologyMap (serreFirstPageRowMap lift.sq lift.hfCell q) 0 ≫
        (HomologicalComplex.homologyMapIso eRow 0).hom =
      (HomologicalComplex.homologyMapIso eRow 0).hom ≫
        HomologicalComplex.homologyMap (tensorRightEndo Kc fK ψF) 0 := by
    rw [HomologicalComplex.homologyMapIso_hom, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, hRowNat]
  have h3 : HomologicalComplex.homologyMap (tensorRightEndo Kc fK ψF) 0 ≫
        (scHomologyIsoCokernel hzeroTK).hom =
      (scHomologyIsoCokernel hzeroTK).hom ≫
        cokernel.map ((Kc.sc 0).f ▷ M₁) ((Kc.sc 0).f ▷ M₁)
          (fK.f ((ComplexShape.down ℕ).prev 0) ⊗ₘ ψF) (fK.f 0 ⊗ₘ ψF) _ :=
    scHomologyIsoCokernel_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ 0).map (tensorRightEndo Kc fK ψF))
      hzeroTK hzeroTK
  have h4 := cokernelTensorRightIso_naturality (Kc.sc 0).f
    (fK.f ((ComplexShape.down ℕ).prev 0)) (fK.f 0) (fK.comm _ 0).symm ψF
  have h5 : (cokernel.map (Kc.sc 0).f (Kc.sc 0).f (fK.f ((ComplexShape.down ℕ).prev 0))
        (fK.f 0) (fK.comm _ 0).symm ⊗ₘ ψF) ≫
        ((scHomologyIsoCokernel hzeroK).inv ▷ M₁) =
      ((scHomologyIsoCokernel hzeroK).inv ▷ M₁) ≫
        (HomologicalComplex.homologyMap fK 0 ⊗ₘ ψF) := by
    have hK0 : HomologicalComplex.homologyMap fK 0 ≫ (scHomologyIsoCokernel hzeroK).hom =
        (scHomologyIsoCokernel hzeroK).hom ≫ cokernel.map (Kc.sc 0).f (Kc.sc 0).f
          (fK.f ((ComplexShape.down ℕ).prev 0)) (fK.f 0) (fK.comm _ 0).symm :=
      scHomologyIsoCokernel_naturality
        ((HomologicalComplex.shortComplexFunctor _ _ 0).map fK) hzeroK hzeroK
    have hK0' : cokernel.map (Kc.sc 0).f (Kc.sc 0).f (fK.f ((ComplexShape.down ℕ).prev 0))
          (fK.f 0) (fK.comm _ 0).symm ≫ (scHomologyIsoCokernel hzeroK).inv =
        (scHomologyIsoCokernel hzeroK).inv ≫ HomologicalComplex.homologyMap fK 0 := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← hK0]
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom, hK0']
  have h6 : (HomologicalComplex.homologyMap fK 0 ⊗ₘ ψF) ≫ (eU.hom ▷ M₁) =
      (eU.hom ▷ M₁) ≫
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map lift.fB' ⊗ₘ
          ψF) := by
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom]
    congr 1
    dsimp only [eU]
    rw [TauCeti.cellularSingularHomologyIsoUniv_hom]
    simp only [Category.assoc]
    rw [TauCeti.cellularSingularHomologyIsoOfCWComplex_hom_naturality_assoc]
    congr 1
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl)
  have h7 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map lift.fB' ⊗ₘ
        ψF) ≫ ((ΓB.singularHomology₀ε (ModuleCat.of ℤ ℤ)) ▷ M₁) =
      ((ΓB.singularHomology₀ε (ModuleCat.of ℤ ℤ)) ▷ M₁) ≫ (𝟙 (ModuleCat.of ℤ ℤ) ⊗ₘ ψF) := by
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom,
      TauCeti.singularHomologyMap_singularHomology₀ε, Category.comp_id]
  have h8 : (𝟙 (ModuleCat.of ℤ ℤ) ⊗ₘ ψF) ≫ (λ_ M₁).hom = (λ_ M₁).hom ≫ ψF :=
    (congrArg (· ≫ (λ_ M₁).hom) (id_tensorHom (ModuleCat.of ℤ ℤ) ψF)).trans
      (MonoidalCategory.leftUnitor_naturality ψF)
  change ((ψ.hom 2 le_rfl).f ((0 : ℕ), q)) ≫ _ = _ ≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
      (fiberEndMap p b₀ φE φB hcomm hfix)
  simp only [e0, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5,
    reassoc_of% h6, reassoc_of% h7, reassoc_of% h8, heF_nat q]

private lemma abstract_gradedQuotIso {X : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt}
    (Φ : X ⟶ X) {A Er : ModuleCat.{0} ℤ} (φA : A ⟶ A) (ψr : Er ⟶ Er)
    (d r : ℕ) (abutIso : X.abutment (-d) ≅ A)
    (hZeroNeg : IsZero (X.abutmentFiltration (-1) (-d)))
    (eGr : Er ≅ cokernel (X.abutmentFiltrationMap ((r : ℤ) - 1) (-d)))
    (hFilNat : ∀ q : ℤ,
      let opEndo := Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
      ((X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom).comp opEndo.hom =
        φA.hom.comp (X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom)
    (hGrNat :
      let opR := Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ r))
        (homOfLE (le_top : (r : EInt) ≤ ⊤)) (-d)
      opR ≫ eqToHom (congrArg (fun u ↦
        X.abutmentFiltration u (-d)) (sub_add_cancel (r : ℤ) 1).symm) ≫
        cokernel.π (X.abutmentFiltrationMap ((r : ℤ) - 1) (-d)) ≫ eGr.inv =
      eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel (r : ℤ) 1).symm) ≫
        cokernel.π (X.abutmentFiltrationMap ((r : ℤ) - 1) (-d)) ≫ eGr.inv ≫ ψr) :
    let fil : ℕ → Submodule (Polynomial ℤ) (aevalModuleObj φA.hom)
      | 0 => ⊥
      | k + 1 => LinearMap.range (aevalModuleHom (X.abutmentFiltrationι (k : ℤ) (-d) ≫
        abutIso.hom).hom
          (hFilNat (k : ℤ))).hom
    ∃ q : ModuleCat.of (Polynomial ℤ) (fil (r + 1)) ⟶ aevalModuleObj ψr.hom,
      ∀ x : fil (r + 1), q.hom x = 0 ↔ x.1 ∈ fil r := by
  intro fil
  let opEndo (q : ℤ) : X.abutmentFiltration q (-d) ⟶ X.abutmentFiltration q (-d) :=
    Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
      (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
  let filHom (k : ℤ) : aevalModuleObj (opEndo k).hom ⟶ aevalModuleObj φA.hom :=
    aevalModuleHom (X.abutmentFiltrationι k (-d) ≫ abutIso.hom).hom (hFilNat k)
  let eC := eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel (r : ℤ) 1).symm)
  let qMap : X.abutmentFiltration r (-d) ⟶ Er :=
    eC ≫ cokernel.π (X.abutmentFiltrationMap ((r : ℤ) - 1) (-d)) ≫ eGr.inv
  have hπ_nat : qMap.hom.comp (opEndo r).hom = ψr.hom.comp qMap.hom :=
    congrArg ModuleCat.Hom.hom (by dsimp only [qMap, eC, opEndo]; exact hGrNat)
  let q₀ : aevalModuleObj (opEndo r).hom ⟶ aevalModuleObj ψr.hom := aevalModuleHom qMap.hom hπ_nat
  have hinj : Function.Injective (filHom r).hom := fun a b hab ↦
    (Module.AEval'.of (opEndo r).hom).symm.injective <|
      (ModuleCat.mono_iff_injective (X.abutmentFiltrationι r (-d) ≫ abutIso.hom)).1
        inferInstance <| congrArg (Module.AEval'.of φA.hom).symm hab
  let eSub : fil (r + 1) ≃ₗ[Polynomial ℤ] aevalModuleObj (opEndo r).hom :=
    (LinearEquiv.ofInjective (filHom r).hom hinj).symm
  have hιC : ∀ {a b : ℤ} (h : a = b),
      eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) h) ≫ X.abutmentFiltrationι b (-d) =
        X.abutmentFiltrationι a (-d) := by rintro a _ rfl; simp
  refine ⟨ModuleCat.ofHom (q₀.hom.comp eSub.toLinearMap), fun x ↦ ?_⟩
  have hx_eq : x.1 = (filHom r).hom (eSub x) :=
    (congrArg Subtype.val
      ((LinearEquiv.ofInjective (filHom r).hom hinj).apply_symm_apply x)).symm
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hπ0 : (cokernel.π (X.abutmentFiltrationMap ((r : ℤ) - 1) (-d))).hom
        (eC.hom ((Module.AEval'.of (opEndo r).hom).symm (eSub x))) = 0 := by
      have h0 : qMap.hom ((Module.AEval'.of (opEndo r).hom).symm (eSub x)) = 0 := by
        have h := congrArg (Module.AEval'.of ψr.hom).symm hx
        rw [map_zero] at h; exact h
      exact (ModuleCat.mono_iff_injective eGr.inv).1 inferInstance (by
        simpa only [qMap, eC, ModuleCat.hom_comp, LinearMap.comp_apply, map_zero] using h0)
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff
      (ShortComplex.mk (X.abutmentFiltrationMap ((r : ℤ) - 1) (-d)) (cokernel.π _)
        (cokernel.condition _))).1 (ShortComplex.exact_cokernel _) _ hπ0
    cases r with
    | zero =>
      have hz0 : z = 0 := (ModuleCat.isZero_iff_subsingleton.mp (by
        simpa only [Nat.cast_zero, zero_sub] using hZeroNeg)).elim z 0
      rw [hz0, map_zero] at hz
      have he0 : eSub x = 0 := (Module.AEval'.of (opEndo 0).hom).symm.injective <|
        (ModuleCat.mono_iff_injective eC).1 inferInstance (hz.symm.trans (map_zero _).symm)
      rw [hx_eq, he0, map_zero]; exact Submodule.zero_mem _
    | succ r' =>
      let eZ : X.abutmentFiltration (((r' + 1 : ℕ) : ℤ) - 1) (-d) ⟶
        X.abutmentFiltration (r' : ℤ) (-d) :=
        eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (by omega))
      refine ⟨Module.AEval'.of (opEndo r').hom (eZ.hom z), ?_⟩
      rw [hx_eq]; apply (Module.AEval'.of φA.hom).symm.injective
      change (X.abutmentFiltrationι r' (-d) ≫ abutIso.hom).hom (eZ.hom z) =
        (X.abutmentFiltrationι ((r' + 1 : ℕ) : ℤ) (-d) ≫ abutIso.hom).hom
          ((Module.AEval'.of (opEndo ((r' + 1 : ℕ) : ℤ)).hom).symm (eSub x))
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Category.assoc,
        hιC (by omega : ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ)),
        ← X.abutmentFiltrationMap_ι (((r' + 1 : ℕ) : ℤ) - 1) (-d), Category.assoc,
        ModuleCat.hom_comp, LinearMap.comp_apply, hz, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← Category.assoc, hιC (sub_add_cancel ((r' + 1 : ℕ) : ℤ) 1).symm]
  · cases r with
    | zero =>
      rw [show fil 0 = ⊥ from rfl, Submodule.mem_bot] at hx
      rw [show x = 0 from Subtype.ext hx, map_zero]
    | succ r' =>
      obtain ⟨w, hw⟩ := hx
      let eZ' : X.abutmentFiltration (r' : ℤ) (-d) ⟶
          X.abutmentFiltration (((r' + 1 : ℕ) : ℤ) - 1) (-d) :=
        eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (by omega))
      have hmem : (X.abutmentFiltrationMap (((r' + 1 : ℕ) : ℤ) - 1) (-d)).hom
          (eZ'.hom ((Module.AEval'.of (opEndo (r' : ℤ)).hom).symm w)) =
          eC.hom ((Module.AEval'.of (opEndo ((r' + 1 : ℕ) : ℤ)).hom).symm (eSub x)) := by
        refine (ModuleCat.mono_iff_injective
          (X.abutmentFiltrationι ((((r' + 1 : ℕ) : ℤ) - 1) + 1) (-d) ≫ abutIso.hom)).1
            inferInstance ?_
        change ((eZ' ≫ X.abutmentFiltrationMap (((r' + 1 : ℕ) : ℤ) - 1) (-d) ≫
            X.abutmentFiltrationι ((((r' + 1 : ℕ) : ℤ) - 1) + 1) (-d) ≫ abutIso.hom).hom) _ =
          ((eC ≫ X.abutmentFiltrationι ((((r' + 1 : ℕ) : ℤ) - 1) + 1) (-d) ≫
            abutIso.hom).hom) _
        rw [X.abutmentFiltrationMap_ι_assoc, ← Category.assoc,
          hιC (by omega : (r' : ℤ) = ((r' + 1 : ℕ) : ℤ) - 1), ← Category.assoc eC,
          hιC (sub_add_cancel ((r' + 1 : ℕ) : ℤ) 1).symm]
        exact congrArg (Module.AEval'.of φA.hom).symm (hw.trans hx_eq)
      apply (Module.AEval'.of ψr.hom).symm.injective; rw [map_zero]
      change qMap.hom ((Module.AEval'.of (opEndo ((r' + 1 : ℕ) : ℤ)).hom).symm (eSub x)) = 0
      dsimp only [qMap]
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ← hmem, ← LinearMap.comp_apply,
        ← ModuleCat.hom_comp, cokernel.condition_assoc, zero_comp, ModuleCat.hom_zero,
        LinearMap.zero_apply]

private lemma abstract_filtration_mono {X : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt}
    (Φ : X ⟶ X) {A : ModuleCat.{0} ℤ} (φA : A ⟶ A) (d : ℕ) (abutIso : X.abutment (-d) ≅ A)
    (hFilNat : ∀ q : ℤ,
      let opEndo := Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
      ((X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom).comp opEndo.hom =
        φA.hom.comp (X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom)
    (r : ℕ) :
    let fil : ℕ → Submodule (Polynomial ℤ) (aevalModuleObj φA.hom)
      | 0 => ⊥
      | k + 1 => LinearMap.range (aevalModuleHom (X.abutmentFiltrationι (k : ℤ) (-d) ≫
        abutIso.hom).hom
          (hFilNat (k : ℤ))).hom
    fil r ≤ fil (r + 1) := by
  intro fil; cases r with
  | zero => exact bot_le
  | succ r =>
    rintro _ ⟨y, rfl⟩
    let opEndo (q : ℤ) := Abelian.SpectralObject.opcyclesMapOfHom Φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
    have hStepNat : opEndo r ≫ X.abutmentFiltrationMap (r : ℤ) (-d) =
        X.abutmentFiltrationMap (r : ℤ) (-d) ≫ opEndo ((r : ℤ) + 1) := by
      dsimp only [opEndo]
      rw [← cancel_mono (X.abutmentFiltrationι ((r : ℤ) + 1) (-d)), Category.assoc,
        X.abutmentFiltrationMap_ι, abutmentFiltrationι_naturality, Category.assoc,
        abutmentFiltrationι_naturality, ← Category.assoc, X.abutmentFiltrationMap_ι]
    change _ ∈ LinearMap.range (aevalModuleHom (X.abutmentFiltrationι ((r + 1 : ℕ) : ℤ) (-d) ≫
      abutIso.hom).hom (hFilNat ((r + 1 : ℕ) : ℤ))).hom
    rw [Nat.cast_succ]
    refine ⟨(aevalModuleHom (X.abutmentFiltrationMap (r : ℤ) (-d)).hom
      (congrArg ModuleCat.Hom.hom hStepNat)).hom y, ?_⟩
    apply (Module.AEval'.of φA.hom).symm.injective
    change ((X.abutmentFiltrationMap (r : ℤ) (-d) ≫ X.abutmentFiltrationι ((r : ℤ) + 1) (-d) ≫
        abutIso.hom).hom) _ = ((X.abutmentFiltrationι (r : ℤ) (-d) ≫ abutIso.hom).hom) _
    rw [X.abutmentFiltrationMap_ι_assoc]; rfl

private lemma abstract_filtration_top {X : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt}
    (Φ : X ⟶ X) {A : ModuleCat.{0} ℤ} (φA : A ⟶ A) (d : ℕ) (abutIso : X.abutment (-d) ≅ A)
    [IsIso (X.abutmentFiltrationι d (-d))]
    (hFilNat : ∀ q : ℤ,
      let opEndo := Abelian.SpectralObject.opcyclesMapOfHom Φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
      ((X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom).comp opEndo.hom =
        φA.hom.comp (X.abutmentFiltrationι q (-d) ≫ abutIso.hom).hom) :
    LinearMap.range (aevalModuleHom (X.abutmentFiltrationι (d : ℤ) (-d) ≫ abutIso.hom).hom
      (hFilNat (d : ℤ))).hom = ⊤ := by
  have : Epi (X.abutmentFiltrationι d (-d) ≫ abutIso.hom) := inferInstance
  refine LinearMap.range_eq_top.mpr fun y ↦ ?_
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (X.abutmentFiltrationι d (-d) ≫
    abutIso.hom)).1 inferInstance ((Module.AEval'.of φA.hom).symm y)
  refine ⟨Module.AEval'.of (Abelian.SpectralObject.opcyclesMapOfHom Φ
    (homOfLE (bot_le : (⊥ : EInt) ≤ d)) (homOfLE (le_top : (d : EInt) ≤ ⊤)) (-d)).hom a,
    (Module.AEval'.of φA.hom).symm.injective ?_⟩
  change (X.abutmentFiltrationι d (-d) ≫ abutIso.hom).hom a = (Module.AEval'.of φA.hom).symm y
  exact ha

private lemma serreAbutment_naturality {E B : TopCat.{0}}
    {p : E ⟶ B} (hp : TauCeti.IsHurewiczFibration.{0} p) {φE : E ⟶ E} {φB : B ⟶ B}
    (lift : CellularHurewiczLift φE φB) (d : ℕ) :
    let ΓB := TauCeti.sigmaCWApproximation B
    let g := TauCeti.sigmaCWApproximationMap B
    let p₁ := TopCat.pullbackFst g p
    let Fch := TauCeti.singularChains ℤ
    let X := p.arbitraryBaseSerreSpectralObject ℤ
    let Φ_E : X ⟶ X := CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 Fch)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁)
      lift.fE' (mapsTo_preimageSkeleton_of_isCellular lift.sq lift.hfCell))
    let abutIso := TauCeti.TopCat.arbitraryBaseSerreAbutmentIso hp.mem_serreFibrations ℤ d
    (Φ_E.hom (-d)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫ abutIso.hom =
      abutIso.hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE := by
  intro ΓB g p₁ Fch X Φ_E abutIso
  let p₂ := TopCat.pullbackSnd g p
  rw [TauCeti.TopCat.arbitraryBaseSerreAbutmentIso_hom]
  have h1 := chainFiltrationAbutmentIso_naturality
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁) lift.fE'
    (mapsTo_preimageSkeleton_of_isCellular lift.sq lift.hfCell) d
  have h2 := congrArg (· ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
    (ModuleCat.of ℤ ℤ)).map p₂) h1
  refine (Category.assoc _ _ _).symm.trans <| h2.trans <| (Category.assoc _ _ _).trans <|
    (congrArg ((TauCeti.chainFiltrationAbutmentIso Fch
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁) d).hom ≫ ·) ?_).trans
    (Category.assoc _ _ _).symm
  change ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map lift.fE' ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map p₂ =
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map p₂ ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact singularHomologyMap_congr_homotopic_cat ⟨lift.htpyE.symm⟩ d


/-- **Unconditional Equivariant Homological Serre Spectral Sequence** for a Hurewicz fibration
`p : E ⟶ B` over a simply-connected base with path-connected fiber and commuting `(φE, φB)`. -/
def equivariantSerreSS {E B : TopCat.{0}} [SimplyConnectedSpace B]
    (p : E ⟶ B) (hp : TauCeti.IsHurewiczFibration.{0} p) (b₀ : B)
    [PathConnectedSpace (p.fiber b₀)] (φE : E ⟶ E) (φB : B ⟶ B)
    (hcomm : φE ≫ p = p ≫ φB) (hfix : φB b₀ = b₀) :
    EquivariantSerreSS p b₀ φE φB hcomm hfix := by
  let Λ : TauCeti.LiftingFunction p.hom :=
    (TauCeti.IsHurewiczFibration.nonempty_liftingFunction hp).some
  let ΓB := TauCeti.sigmaCWApproximation B
  let g := TauCeti.sigmaCWApproximationMap B
  let p₁ := TopCat.pullbackFst g p
  have hp₁ : TauCeti.TopCat.serreFibrations p₁ :=
    TauCeti.TopCat.mem_serreFibrations_pullbackFst hp.mem_serreFibrations g
  let lift := mkCellularHurewiczLift Λ hcomm
  let E_ss := arbitraryBaseHomologicalSerreSS p ℤ
  let ψ : E_ss ⟶ E_ss := homologicalSerreSSMap lift.sq lift.hfCell ℤ
  let ss := aevalSpectralSequence E_ss ψ
  let hQ1 : IsFirstQuadrant E_ss :=
    isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp.mem_serreFibrations ℤ
  let Fch := TauCeti.singularChains ℤ
  let X := p.arbitraryBaseSerreSpectralObject ℤ
  let Φ_E : X ⟶ X := CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 Fch)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) p₁)
    lift.fE' (mapsTo_preimageSkeleton_of_isCellular lift.sq lift.hfCell))
  let abutIso (d : ℕ) := TauCeti.TopCat.arbitraryBaseSerreAbutmentIso hp.mem_serreFibrations ℤ d
  have hAbutNat : ∀ d : ℕ, (Φ_E.hom (-d)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (abutIso d).hom =
      (abutIso d).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE :=
    fun d ↦ serreAbutment_naturality hp lift d
  let opEndo (d : ℕ) (q : ℤ) := Abelian.SpectralObject.opcyclesMapOfHom Φ_E
    (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) (-d)
  have hFilNat : ∀ (d : ℕ) (q : ℤ),
      ((X.abutmentFiltrationι q (-d) ≫ (abutIso d).hom).hom).comp (opEndo d q).hom =
        (singularHomologyIntMap d φE).comp (X.abutmentFiltrationι q (-d) ≫
          (abutIso d).hom).hom := fun d q ↦ by
    have h : opEndo d q ≫ X.abutmentFiltrationι q (-d) ≫ (abutIso d).hom =
        (X.abutmentFiltrationι q (-d) ≫ (abutIso d).hom) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE := by
      rw [← Category.assoc, abutmentFiltrationι_naturality, Category.assoc, hAbutNat d,
        Category.assoc]
    exact congrArg ModuleCat.Hom.hom h
  let filtration (d : ℕ) : ℕ →
    Submodule (Polynomial ℤ) (aevalModuleObj (singularHomologyIntMap d φE))
    | 0 => ⊥
    | r + 1 => LinearMap.range (aevalModuleHom (X.abutmentFiltrationι (r : ℤ) (-d) ≫
        (abutIso d).hom).hom (hFilNat d (r : ℤ))).hom
  obtain ⟨hfib_H0, heF_nat⟩ := serrePullbackFiberEquiv hp Λ b₀ hcomm hfix lift
  exact
    { ss := ss
      firstQuadrant := fun r q h ↦ aevalModuleObj_isZero _ (hQ1 r q h)
      rInf := fun d ↦ d + 2
      two_le_rInf := fun d ↦ by omega
      filtration := filtration
      filtration_zero := fun _ ↦ rfl
      filtration_mono := fun d r _ ↦
        abstract_filtration_mono Φ_E
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE)
          d (abutIso d) (hFilNat d) r
      filtration_top := fun d ↦
        have : IsIso (X.abutmentFiltrationι d (-d)) :=
          TauCeti.TopCat.isIso_arbitraryBaseSerreSpectralObject_abutmentFiltrationι
            hp.mem_serreFibrations ℤ d le_rfl
        abstract_filtration_top Φ_E
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE)
          d (abutIso d) (hFilNat d)
      gradedQuotIso := fun d r hr ↦
        abstract_gradedQuotIso Φ_E
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map φE)
          ((ψ.hom (d + 2) (by omega)).f (r, (d : ℤ) - r)) d r (abutIso d)
          (TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration p₁ ℤ (univ : Set ΓB)
            (by omega) (-d))
          (arbitraryBaseHomologicalSerreSSPageXIsoGraded hp.mem_serreFibrations ℤ
            (d + 2) (by omega) r ((d : ℤ) - r) (by omega) (by omega) ≪≫
            eqToIso (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap ((r : ℤ) - 1) u))
              (by omega : -((r : ℤ) + ((d : ℤ) - r)) = -(d : ℤ))))
          (hFilNat d)
          (by
            have hg := serreGraded_naturality hp₁ lift.sq lift.hfCell d r ((d : ℤ) - r)
              (by omega) (by omega) (by omega)
            dsimp only [Iso.trans_inv, eqToIso.inv]; simp only [Category.assoc] at hg ⊢; exact hg)
      edgeFactor := fun d ↦
        equivariantSerreSS_edgeFactor hp Λ hcomm lift hfib_H0 d
          (hAbutNat d) (hFilNat d) (serreGraded_naturality hp₁ lift.sq lift.hfCell d)
      fiberEdgeIso := fun q ↦
        equivariantSerreSS_fiberEdgeIso hp Λ b₀ hcomm hfix lift heF_nat q
      uctExact := fun r q hr ↦
        equivariantSerreSS_uctExact hp Λ b₀ hcomm hfix lift heF_nat r q hr }

end PaperLib.AlgebraicTopology.SpectralSequence.EquivariantSerreSS

end
