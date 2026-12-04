/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FibrationSerrePage
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreSpectralEdge
public import TauCeti.AlgebraicTopology.Cellular.Naturality

import all Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FibrationSerrePage
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreDiskCross
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreEdgePersistence
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreFirstDifferential
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreLocalTriv
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreSpectralEdge
import all TauCeti.Algebra.Homology.SpectralObject.Abutment
import all TauCeti.Algebra.Homology.SpectralObject.Image
import all TauCeti.Algebra.Homology.SpectralObject.Map
import all TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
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
import all TauCeti.AlgebraicTopology.Singular.Fibration.Cells
import all TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
import all TauCeti.AlgebraicTopology.Singular.Fibration.Convergence
import all TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
import all TauCeti.AlgebraicTopology.Singular.Fibration.LocalSystem
import all TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
import all TauCeti.AlgebraicTopology.Singular.FilteredSpace.Exhaustive
import all TauCeti.AlgebraicTopology.Singular.FilteredSpace.Skeleton
import all TauCeti.Topology.Category.TopCat.Fiber
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.CWComplex.Classical.Map
import all TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Pair
import all TauCeti.Topology.Homotopy.HurewiczFibration.Transport
import Mathlib.Algebra.Category.ModuleCat.Abelian
import PaperLib.AlgebraicTopology.SpectralSequence.SerreCellularNaturality
import TauCeti.AlgebraicTopology.Cellular.Augmentation

/-!
# Abutment Convergence and Base-Edge Naturality for the Serre Spectral Sequence

Establishes naturality of the abutment filtration, strong-convergence graded quotients
`E^r_{s, t} ≅ F_s H_{s+t} / F_{s-1} H_{s+t}`, and the base-edge homomorphism
`H_d(E; ℤ) ⟶ E^{d+2}_{d, 0} ↣ E²_{d, 0} ≅ H_d(B; ℤ)` for the homological Serre spectral sequence
over a CW complex.

## Main definitions

* `pageCastHom`: canonical page-index cast isomorphism on a homological spectral sequence.
* `intBaseEdgeMono`: iterated base-edge monomorphism `E^{2+k}_{d, 0} ⟶ E²_{d, 0}`.
* `serreEdgeTop`: top base-edge quotient map `H_d(E; ℤ) ⟶ E^{d+2}_{d, 0}`.

## Main results

* `chainFiltrationAbutmentIso_naturality`, `opcyclesMap_abutmentFiltrationMap_naturality`,
  `spectralSequencePageXIsoGraded_naturality`, `abutmentFiltrationι_naturality`,
  `homologicalSerreSSPageXIsoGraded_naturality`, `serreGraded_naturality`.
* `intBaseEdgeMono_naturality`, `isIso_intBaseEdgeMono_of_rowZero`,
  `isIso_projToId_page2_bottom`, `isIso_serreEdgeTop_id`, `serreEdgeTop_naturality`,
  `serreEdgeBaseIso`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5.
* J.-P. Serre, Ann. of Math. **54** (1951), 425–505.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open AlgebraicTopology ComposableArrows Set Topology Topology.RelCWComplex
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
open PaperLib.AlgebraicTopology.SpectralSequence.SerreCellularNaturality

namespace PaperLib.AlgebraicTopology.SpectralSequence.SerreConvergenceNaturality

/-! ### Part C: Abutment & Graded Piece Naturality -/

/-- Naturality of the singular chain filtration abutment isomorphism. -/
theorem chainFiltrationAbutmentIso_naturality {Y Y' : TopCat.{0}}
    {X : ℤ → Set Y} {X' : ℤ → Set Y'} (hX : Monotone X) (hX' : Monotone X')
    (g : Y ⟶ Y') (hg : ∀ q, Set.MapsTo g (X q) (X' q)) (n : ℕ) :
    let F := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ
      ℤ)
    let Φ := CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 F) hX hX' g hg)
    ((Φ.hom (-n)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ≫
        (TauCeti.chainFiltrationAbutmentIso F hX' n).hom =
      (TauCeti.chainFiltrationAbutmentIso F hX n).hom ≫
        HomologicalComplex.homologyMap (F.map g) n := by
  intro F Φ
  let α := TauCeti.chainFiltrationMap (𝟙 F) hX hX' g hg
  let u : (⊥ : EInt) ⟶ ⊤ := homOfLE bot_le
  have h1 : cokernel.map
        ((CochainComplex.filtrationFunctor _ (TauCeti.monotone_chainFiltration F hX)).map u)
        ((CochainComplex.filtrationFunctor _ (TauCeti.monotone_chainFiltration F hX')).map u)
        (α.app ⊥) (α.app ⊤) (α.naturality u) ≫
      cokernel.desc _ (CochainComplex.filtrationFunctorArrow _
          (TauCeti.monotone_chainFiltration F hX') ⊤)
          (by rw [CochainComplex.filtrationFunctor_map_bot, zero_comp]) =
      cokernel.desc _ (CochainComplex.filtrationFunctorArrow _
          (TauCeti.monotone_chainFiltration F hX) ⊤)
          (by rw [CochainComplex.filtrationFunctor_map_bot, zero_comp]) ≫
        HomologicalComplex.extendMap (F.map g) ComplexShape.embeddingDownNat := by
    refine coequalizer.hom_ext ?_
    change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
    rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc]
    simpa only [NatTrans.id_app, Category.comp_id] using
      TauCeti.chainFiltrationMap_app_comp (𝟙 F) hX hX' g hg ⊤
  have hfil : ((Φ.hom (-n)).app (mk₁ u)) ≫
        (CochainComplex.filtrationAbutmentIso _ (TauCeti.monotone_chainFiltration F hX') (-n)).hom =
      (CochainComplex.filtrationAbutmentIso _ (TauCeti.monotone_chainFiltration F hX) (-n)).hom ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap (F.map g) ComplexShape.embeddingDownNat) (-n) := by
    rw [CochainComplex.filtrationAbutmentIso_hom, CochainComplex.filtrationAbutmentIso_hom,
      ← Category.assoc,
      CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom,
      Category.assoc, ← HomologicalComplex.homologyMap_comp, h1,
      HomologicalComplex.homologyMap_comp, Category.assoc]
  have hext := HomologicalComplex.extendHomologyIso_hom_naturality (F.map g)
    ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f n = -n from rfl)
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hfil).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hext).trans (Category.assoc _ _ _).symm

/-- Naturality of the abutment filtration step map `F_s H^n ⟶ F_{s + 1} H^n`. -/
theorem opcyclesMap_abutmentFiltrationMap_naturality
    {X Y : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt} (φ : X ⟶ Y) (s n : ℤ) :
    X.abutmentFiltrationMap s n ≫
        Abelian.SpectralObject.opcyclesMapOfHom φ
          (homOfLE (bot_le : (⊥ : EInt) ≤ ((s + 1 : ℤ) : EInt)))
          (homOfLE (le_top : ((s + 1 : ℤ) : EInt) ≤ ⊤)) n =
      Abelian.SpectralObject.opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ s))
          (homOfLE (le_top : (s : EInt) ≤ ⊤)) n ≫
        Y.abutmentFiltrationMap s n := by
  exact Abelian.SpectralObject.opcyclesMap_opcyclesMapOfHom φ _ _ n _ _ _

/-- Naturality of the `E_∞`-page graded-quotient isomorphism of a spectral object. -/
theorem spectralSequencePageXIsoGraded_naturality
    {X Y : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt}
    [Abelian.SpectralObject.HasSpectralSequence X Abelian.SpectralObject.coreE₂Cohomological]
    [Abelian.SpectralObject.HasSpectralSequence Y Abelian.SpectralObject.coreE₂Cohomological]
    (φ : X ⟶ Y) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2)
    (hX₀ : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hX₃ : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((pq.2 + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hY₀ : IsZero ((Y.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt))))))
    (hY₃ : IsZero ((Y.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((pq.2 + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    Abelian.SpectralObject.spectralSequencePageXMap
        Abelian.SpectralObject.coreE₂Cohomological φ r hr pq ≫
        (Y.spectralSequencePageXIsoEInfty r hr pq n hn hY₀ hY₃ ≪≫
          Y.EInftyIsoCokernel pq.2 n).hom =
      (X.spectralSequencePageXIsoEInfty r hr pq n hn hX₀ hX₃ ≪≫
        X.EInftyIsoCokernel pq.2 n).hom ≫
        cokernel.map (X.abutmentFiltrationMap pq.2 n) (Y.abutmentFiltrationMap pq.2 n)
          (Abelian.SpectralObject.opcyclesMapOfHom φ _ _ n)
          (Abelian.SpectralObject.opcyclesMapOfHom φ _ _ n)
          (opcyclesMap_abutmentFiltrationMap_naturality φ pq.2 n) := by
  have hE : Abelian.SpectralObject.spectralSequencePageXMap
        Abelian.SpectralObject.coreE₂Cohomological φ r hr pq ≫
        (Y.spectralSequencePageXIsoEInfty r hr pq n hn hY₀ hY₃).hom =
      (X.spectralSequencePageXIsoEInfty r hr pq n hn hX₀ hX₃).hom ≫
        Abelian.SpectralObject.EMap φ _ _ _ (n - 1) n (n + 1) (sub_add_cancel n 1) rfl := by
    have hle1 : ((pq.2 - r + 2 : ℤ) : EInt) ≤ (pq.2 : EInt) :=
      WithBotTop.coe_le_coe.2 (by omega)
    have hle2 : ((pq.2 + 1 : ℤ) : EInt) ≤ ((pq.2 + r - 1 : ℤ) : EInt) :=
      WithBotTop.coe_le_coe.2 (by omega)
    let mX := X.mapFourδ₁Toδ₀' ⊥ ((pq.2 - r + 2 : ℤ) : EInt) pq.2 ((pq.2 + 1 : ℤ) : EInt)
      ((pq.2 + r - 1 : ℤ) : EInt) bot_le hle1
      (Abelian.SpectralObject.coe_le_coe_add_one pq.2) hle2 (n - 1) n (n + 1)
    let eX := X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr pq
      ((pq.2 - r + 2 : ℤ) : EInt) pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
      rfl rfl rfl rfl (n - 1) n (n + 1) hn
    have : IsIso mX := (X.isoMapFourδ₁Toδ₀' ⊥ _ _ _ _ bot_le hle1
      (Abelian.SpectralObject.coe_le_coe_add_one pq.2) hle2 (n - 1) n (n + 1)
      hX₀).isIso_hom
    have hEM := Abelian.SpectralObject.EMap_comp_spectralSequencePageXIso_inv
      Abelian.SpectralObject.coreE₂Cohomological φ r hr pq
      ((pq.2 - r + 2 : ℤ) : EInt) pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
      rfl rfl rfl rfl (n - 1) n (n + 1) hn (sub_add_cancel n 1) rfl
    have hXst := X.mapFourδ₁Toδ₀'_comp_spectralSequencePageXIsoEInfty_hom r hr pq n hn hX₀ hX₃
    have hYst := Y.mapFourδ₁Toδ₀'_comp_spectralSequencePageXIsoEInfty_hom r hr pq n hn hY₀ hY₃
    have hnat4 : X.mapFourδ₄Toδ₃' ⊥ pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt) ⊤
          bot_le (Abelian.SpectralObject.coe_le_coe_add_one pq.2) hle2 le_top
          (n - 1) n (n + 1) ≫
        Abelian.SpectralObject.EMap φ _ _ _ (n - 1) n (n + 1) (sub_add_cancel n 1) rfl =
      Abelian.SpectralObject.EMap φ _ _ _ (n - 1) n (n + 1) (sub_add_cancel n 1) rfl ≫
        Y.mapFourδ₄Toδ₃' ⊥ pq.2 ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + r - 1 : ℤ) : EInt) ⊤
          bot_le (Abelian.SpectralObject.coe_le_coe_add_one pq.2) hle2 le_top
          (n - 1) n (n + 1) := Abelian.SpectralObject.map_EMap ..
    rw [← cancel_epi (mX ≫ eX.inv), Category.assoc, Category.assoc, ← Category.assoc eX.inv,
      ← hEM, Category.assoc, ← Category.assoc mX, Abelian.SpectralObject.map_EMap, Category.assoc,
      hYst, ← hnat4, ← hXst, Category.assoc, Category.assoc]
  have hC : Abelian.SpectralObject.EMap φ _ _ _ (n - 1) n (n + 1) (sub_add_cancel n 1) rfl ≫
        (Y.EInftyIsoCokernel pq.2 n).hom =
      (X.EInftyIsoCokernel pq.2 n).hom ≫
        cokernel.map (X.abutmentFiltrationMap pq.2 n) (Y.abutmentFiltrationMap pq.2 n)
          (Abelian.SpectralObject.opcyclesMapOfHom φ _ _ n)
          (Abelian.SpectralObject.opcyclesMapOfHom φ _ _ n)
          (Abelian.SpectralObject.opcyclesMap_opcyclesMapOfHom φ _ _ n _ _ _) := by
    rw [← cancel_epi (X.opcyclesToE (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
      (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one pq.2))
      (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤))
      (homOfLE bot_le) (Subsingleton.elim _ _) (n - 1) n (n + 1) (sub_add_cancel n 1) rfl)]
    rw [← Abelian.SpectralObject.opcyclesMapOfHom_opcyclesToE_assoc,
      Y.opcyclesToE_EInftyIsoCokernel_hom, X.opcyclesToE_EInftyIsoCokernel_hom_assoc,
      cokernel.π_desc]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hE).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hC).trans (Category.assoc _ _ _).symm

/-! ### Part D: Base-Edge Monomorphism & Naturality -/

private lemma baseEdge_prev_d_eq_zero (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
    (hQ1 : IsFirstQuadrant E) (d : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    (E.page r hr).d ((ComplexShape.up' (-r, r - 1)).prev (d, 0)) (d, 0) = 0 := by
  by_cases hrel : (ComplexShape.up' (-r, r - 1)).Rel ((ComplexShape.up' (-r, r - 1)).prev (d,
    0)) (d, 0)
  · have hq : ((ComplexShape.up' (-r, r - 1)).prev (d, 0)).2 < 0 := by
      rw [ComplexShape.up'_Rel, Prod.ext_iff] at hrel; dsimp at hrel; omega
    exact (E.prop_page_X_of_le IsZero le_rfl (hQ1 _ _ (Or.inr hq)) r hr).eq_of_src _ _
  · exact (E.page r hr).shape _ _ hrel

private def intBaseEdgeStepMono (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
    (hQ1 : IsFirstQuadrant E) (d : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    (E.page (r + 1) (by omega)).X (d, 0) ⟶ (E.page r hr).X (d, 0) :=
  (E.iso r (r + 1) (d, 0) rfl hr).inv ≫
    ((E.page r hr).isoHomologyπ _ (d, 0) rfl (baseEdge_prev_d_eq_zero E hQ1 d r hr)).inv ≫
    (E.page r hr).iCycles (d, 0)

private instance (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
    (hQ1 : IsFirstQuadrant E) (d : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    Mono (intBaseEdgeStepMono E hQ1 d r hr) := by
  dsimp only [intBaseEdgeStepMono]; infer_instance

private lemma intBaseEdgeStepMono_naturality {E E' : HomologicalSpectralSequence (ModuleCat.{0} ℤ)
  2}
    (hQ1 : IsFirstQuadrant E) (hQ1' : IsFirstQuadrant E') (φ : E ⟶ E') (d : ℕ) (r : ℤ)
    (hr : 2 ≤ r) :
    ((φ.hom (r + 1) (by omega)).f (d, 0)) ≫ intBaseEdgeStepMono E' hQ1' d r hr =
      intBaseEdgeStepMono E hQ1 d r hr ≫ ((φ.hom r hr).f (d, 0)) := by
  dsimp only [intBaseEdgeStepMono]
  have hiso : ((φ.hom (r + 1) (by omega)).f (d, 0)) ≫ (E'.iso r (r + 1) (d, 0) rfl hr).inv =
      (E.iso r (r + 1) (d, 0) rfl hr).inv ≫ HomologicalComplex.homologyMap (φ.hom r hr) (d, 0) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← φ.comm r (r + 1) (d, 0) rfl hr]
  rw [← Category.assoc, hiso, Category.assoc, Category.assoc]; congr 1
  rw [← cancel_epi ((E.page r hr).isoHomologyπ _ (d, 0) rfl
      (baseEdge_prev_d_eq_zero E hQ1 d r hr)).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [HomologicalComplex.isoHomologyπ_hom, HomologicalComplex.homologyπ_naturality_assoc,
    ← HomologicalComplex.isoHomologyπ_hom (E'.page r hr) _ (d, 0) rfl
      (baseEdge_prev_d_eq_zero E' hQ1' d r hr), Iso.hom_inv_id_assoc,
        HomologicalComplex.cyclesMap_i]

private lemma isIso_intBaseEdgeStepMono_of_rowZero
    (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2) (hQ1 : IsFirstQuadrant E) (d : ℕ)
    (hpos : ∀ a b : ℤ, 0 < b → IsZero ((E.page 2 le_rfl).X (a, b))) (r : ℤ) (hr : 2 ≤ r) :
    IsIso (intBaseEdgeStepMono E hQ1 d r hr) := by
  dsimp only [intBaseEdgeStepMono]
  have hnext : (E.page r hr).d (d, 0) ((ComplexShape.up' (-r, r - 1)).next (d, 0)) = 0 := by
    by_cases hrel : (ComplexShape.up' (-r, r - 1)).Rel (d, 0) ((ComplexShape.up' (-r,
      r - 1)).next (d, 0))
    · have hq : 0 < ((ComplexShape.up' (-r, r - 1)).next (d, 0)).2 := by
        rw [ComplexShape.up'_Rel, Prod.ext_iff] at hrel; dsimp at hrel; omega
      exact (E.prop_page_X_of_le IsZero le_rfl (hpos _ _ hq) r hr).eq_of_tgt _ _
    · exact (E.page r hr).shape _ _ hrel
  have := (E.page r hr).isIso_iCycles (d, 0) _ rfl hnext; infer_instance

/-- Canonical page-index cast isomorphism on a homological spectral sequence. -/
@[expose] def pageCastHom (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2) (pq : ℤ × ℤ)
    {a b : ℤ} (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b) : (E.page a ha).X pq ⟶ (E.page b hb).X pq :=
  eqToHom (by subst h; rfl)

/-- `pageCastHom` along `rfl` is the identity morphism. -/
@[simp]
theorem pageCastHom_rfl (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2) (pq : ℤ × ℤ)
    {a : ℤ} (ha : 2 ≤ a) : pageCastHom E pq rfl ha ha = 𝟙 _ := by rfl

private instance (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2) (pq : ℤ × ℤ)
    {a b : ℤ} (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b) : IsIso (pageCastHom E pq h ha hb) := by
  dsimp [pageCastHom]; infer_instance

private lemma pageCastHom_naturality {E E' : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2}
    (φ : E ⟶ E') (pq : ℤ × ℤ) {a b : ℤ} (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((φ.hom a ha).f pq) ≫ pageCastHom E' pq h ha hb =
      pageCastHom E pq h ha hb ≫ ((φ.hom b hb).f pq) := by
  subst h; simp [pageCastHom]

/-- Iterated first-quadrant base-edge monomorphism `E^{2 + k}_{d, 0} ⟶ E²_{d, 0}`. -/
def intBaseEdgeMono (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
    (hQ1 : IsFirstQuadrant E) (d : ℕ) :
    (k : ℕ) → ((E.page (2 + k) (by omega)).X (d, 0) ⟶ (E.page 2 le_rfl).X (d, 0))
  | 0 => 𝟙 _
  | k + 1 =>
    pageCastHom E (d, 0) (by omega) (by omega) (by omega) ≫
      intBaseEdgeStepMono E hQ1 d (2 + k) (by omega) ≫ intBaseEdgeMono E hQ1 d k

/-- At `k = 0`, `intBaseEdgeMono` is the identity morphism on `E²_{d, 0}`. -/
@[simp]
theorem intBaseEdgeMono_zero (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
    (hQ1 : IsFirstQuadrant E) (d : ℕ) :
    intBaseEdgeMono E hQ1 d 0 = 𝟙 _ := by rfl

private instance intBaseEdgeMono_mono (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
    (hQ1 : IsFirstQuadrant E) (d k : ℕ) : Mono (intBaseEdgeMono E hQ1 d k) := by
  induction k with
  | zero => dsimp [intBaseEdgeMono]; infer_instance
  | succ k _ => dsimp [intBaseEdgeMono]; infer_instance

/-- `intBaseEdgeMono` is a monomorphism for every `d, k : ℕ`. -/
theorem mono_intBaseEdgeMono (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2)
    (hQ1 : IsFirstQuadrant E) (d k : ℕ) : Mono (intBaseEdgeMono E hQ1 d k) := inferInstance

/-- Naturality of `intBaseEdgeMono` with respect to spectral sequence morphisms. -/
theorem intBaseEdgeMono_naturality {E E' : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2}
    (hQ1 : IsFirstQuadrant E) (hQ1' : IsFirstQuadrant E') (φ : E ⟶ E') (d k : ℕ) :
    ((φ.hom (2 + k) (by omega)).f (d, 0)) ≫ intBaseEdgeMono E' hQ1' d k =
      intBaseEdgeMono E hQ1 d k ≫ ((φ.hom 2 le_rfl).f (d, 0)) := by
  induction k with
  | zero => simp [intBaseEdgeMono]
  | succ k ih =>
    dsimp only [intBaseEdgeMono]
    have hcast : ∀ {a b : ℤ} (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
        ((φ.hom a ha).f (d, 0)) ≫ pageCastHom E' (d, 0) h ha hb =
          pageCastHom E (d, 0) h ha hb ≫ ((φ.hom b hb).f (d, 0)) := by
      rintro a _ rfl _ _; simp [pageCastHom]
    rw [← Category.assoc, hcast (by omega) (by omega) (by omega), Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, intBaseEdgeStepMono_naturality hQ1 hQ1' φ d (2 + k) (by omega),
      Category.assoc, ih, Category.assoc]

/-- `intBaseEdgeMono` is an isomorphism when all positive rows vanish on `E²`. -/
theorem isIso_intBaseEdgeMono_of_rowZero
    (E : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2) (hQ1 : IsFirstQuadrant E) (d : ℕ)
    (hpos : ∀ a b : ℤ, 0 < b → IsZero ((E.page 2 le_rfl).X (a, b))) (k : ℕ) :
    IsIso (intBaseEdgeMono E hQ1 d k) := by
  induction k with
  | zero => dsimp [intBaseEdgeMono]; infer_instance
  | succ k _ =>
    dsimp [intBaseEdgeMono]
    have := isIso_intBaseEdgeStepMono_of_rowZero E hQ1 d hpos (2 + k) (by omega)
    infer_instance


/-- Projection `p ⟶ 𝟙 B` induces an isomorphism on `E²_{d, 0}` when every fiber has `H₀ ≅ ℤ`. -/
theorem isIso_projToId_page2_bottom {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    (hH0 : ∀ b : B, IsIso ((p.fiber b).singularHomology₀ε (ModuleCat.of ℤ ℤ))) (d : ℕ) :
    let sqId : CommSq p p (𝟙 B) (𝟙 B) := CommSq.mk (by simp)
    let hIdCell : TauCeti.IsCellular (univ : Set B) (univ : Set B)
        (TopCat.ofHom ((TopCat.Hom.hom (𝟙 B)).restrictPreimage univ)) :=
      TauCeti.isCellular_univ_iff.2 fun _ _ h ↦ h
    IsIso (((homologicalSerreSSMap sqId hIdCell ℤ).hom 2 le_rfl).f (d, 0)) := by
  intro sqId hIdCell
  have hpid : TauCeti.TopCat.serreFibrations (𝟙 B) := TauCeti.TopCat.serreFibrations.of_isIso (𝟙 B)
  let Φ := TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) (𝟙 B)) p
    (mapsTo_preimageSkeleton_of_isCellular sqId hIdCell)
  have hStep0 : ∀ k : ℕ, IsIso ((Φ.hom 2 le_rfl).f (1 - 2 * (k : ℤ), (k : ℤ) - 1)) := fun k ↦ by
    have hnat := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality
      (ModuleCat.of ℤ ℤ) (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) (𝟙 B)) p
      (mapsTo_preimageSkeleton_of_isCellular sqId hIdCell)
      (1 - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
      (-(k : ℤ)) (by omega) k rfl
    have hfib : ∀ b : B, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).map (sqId.fiberMap b)) := fun b ↦ by
      have : PathConnectedSpace (TopCat.Hom.fiber (𝟙 B) ((𝟙 B) b)) := by
        have : Unique (TopCat.Hom.fiber (𝟙 B) ((𝟙 B) b)) :=
          ⟨⟨⟨b, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
        infer_instance
      have hε2 : IsIso ((TopCat.Hom.fiber (𝟙 B) ((𝟙 B) b)).singularHomology₀ε (ModuleCat.of ℤ ℤ)) :=
        isIso_singularHomology₀ε_of_pathConnected (X := TopCat.Hom.fiber (𝟙 B) ((𝟙 B) b))
      have hcomp : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
          (sqId.fiberMap b) ≫
          (TopCat.Hom.fiber (𝟙 B) ((𝟙 B) b)).singularHomology₀ε (ModuleCat.of ℤ ℤ)) :=
        (TauCeti.singularHomologyMap_singularHomology₀ε (ModuleCat.of ℤ ℤ)
          (sqId.fiberMap b)).symm ▸ hH0 b
      exact IsIso.of_isIso_comp_right
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map (sqId.fiberMap
          b))
        ((TopCat.Hom.fiber (𝟙 B) ((𝟙 B) b)).singularHomology₀ε (ModuleCat.of ℤ ℤ))
    have hnatSig := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality
      (C := (univ : Set B)) hp ℤ hpid (Category.comp_id p) k 0
      (fun j ↦ sqId.fiberMap (map k j 0)) (fun j x ↦ sqId.fiberMap_apply_coe (map k j 0) x)
    have hIsoPair : IsIso (TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap p (Category.comp_id p)
          (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k))
        (ModuleCat.of ℤ ℤ) (0 + k)) := by
      have hfib' : ∀ j : cell (univ : Set B) k,
          IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
            (sqId.fiberMap (map (C := (univ : Set B)) k j 0))) := fun j ↦ hfib _
      have hSig : IsIso (Limits.Sigma.map fun j : cell (univ : Set B) k ↦
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
            (sqId.fiberMap (map (C := (univ : Set B)) k j 0))) :=
        (Limits.Sigma.mapIso fun j ↦ @asIso _ _ _ _ _ (hfib' j)).isIso_hom
      rw [← Iso.eq_comp_inv] at hnatSig; rw [hnatSig]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hSig) inferInstance
    have heq1 := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
      (C := (univ : Set B)) (p := p) k ((k : ℤ) - 1) rfl
    have heq2 := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
      (C := (univ : Set B)) (p := 𝟙 B) k ((k : ℤ) - 1) rfl
    have hpairEq : eqToHom heq1.symm ≫ TauCeti.filteredSpaceStepMap
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) (𝟙 B)) p
        (mapsTo_preimageSkeleton_of_isCellular sqId hIdCell)
        (Int.le_add_one (le_refl ((k : ℤ) - 1))) ≫ eqToHom heq2 =
        TopCat.Hom.preimagePairMap p (Category.comp_id p)
          (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k) := by
      refine TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      have hcoe : ∀ {E₀ : TopCat.{0}} {A₁ B₁ A₂ B₂ : Set E₀} {h₁ : B₁ ⊆ A₁} {h₂ : B₂ ⊆ A₂}
          (hA : A₁ = A₂) (hB : B₁ = B₂) (he : TopPair.ofInclusion h₁ = TopPair.ofInclusion h₂)
          (z : (TopPair.ofInclusion h₁).fst), (TopPair.Hom.fst (eqToHom he) z).1 = z.1 := by
        rintro E₀ A₁ B₁ _ _ _ _ rfl rfl _ _; rfl
      have hA : ∀ {F₀ : TopCat.{0}} (q₀ : F₀ ⟶ B),
          TauCeti.preimageSkeleton (univ : Set B) q₀ (((k : ℤ) - 1) + 1) =
            q₀ ⁻¹' (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := fun q₀ ↦ by
        rw [TauCeti.preimageSkeleton_def]; congr 3
        exact_mod_cast (by omega : (((k : ℤ) - 1) + 1 + 1).toNat = k + 1)
      have hB : ∀ {F₀ : TopCat.{0}} (q₀ : F₀ ⟶ B),
          TauCeti.preimageSkeleton (univ : Set B) q₀ ((k : ℤ) - 1) =
            q₀ ⁻¹' (skeletonLT (univ : Set B) (k : ℕ∞) : Set B) := fun q₀ ↦ by
        rw [TauCeti.preimageSkeleton_def]; congr 3
        exact_mod_cast (by omega : (((k : ℤ) - 1) + 1).toNat = k)
      exact (hcoe (hA (𝟙 B)) (hB (𝟙 B)) heq2 _).trans <|
        (TauCeti.filteredSpaceStepMap_fst_apply _ _ _ _ _ _).trans <|
        (congrArg p (hcoe (hA p).symm (hB p).symm heq1.symm x)).trans <|
        (TopCat.Hom.coe_preimageMap_apply p (Category.comp_id p) _ x).symm
    have hIsoStep : IsIso (TopPair.singularHomologyMap (TauCeti.filteredSpaceStepMap
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) (𝟙 B)) p
        (mapsTo_preimageSkeleton_of_isCellular sqId hIdCell)
        (Int.le_add_one (le_refl ((k : ℤ) - 1)))) (ModuleCat.of ℤ ℤ) k) := by
      have hH := congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) k) hpairEq
      simp only [TopPair.singularHomologyMap_comp] at hH
      rw [Nat.zero_add] at hIsoPair
      have hEqIso : ∀ {P₁ P₂ : TopPair.{0}} (h : P₁ = P₂),
          IsIso (TopPair.singularHomologyMap (eqToHom h) (ModuleCat.of ℤ ℤ) k) := by
        rintro P₁ _ rfl; simp only [eqToHom_refl]; infer_instance
      have := hEqIso heq1.symm
      have := hEqIso heq2
      let sMap := TopPair.singularHomologyMap (TauCeti.filteredSpaceStepMap
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) (𝟙 B)) p
        (mapsTo_preimageSkeleton_of_isCellular sqId hIdCell)
        (Int.le_add_one (le_refl ((k : ℤ) - 1)))) (ModuleCat.of ℤ ℤ) k
      have : IsIso (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of ℤ ℤ) k ≫
          sMap ≫ TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of ℤ ℤ) k) := hH ▸ hIsoPair
      have : IsIso (sMap ≫ TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of ℤ ℤ) k) :=
        IsIso.of_isIso_comp_left
          (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of ℤ ℤ) k)
          (sMap ≫ TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of ℤ ℤ) k)
      exact IsIso.of_isIso_comp_right sMap
        (TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of ℤ ℤ) k)
    let e1 := (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of ℤ ℤ)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) (𝟙 B))
      (1 - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
      (-(k : ℤ)) (by omega) k rfl).hom
    have : IsIso (((Φ.hom 2 le_rfl).f (1 - 2 * (k : ℤ), (k : ℤ) - 1)) ≫ e1) := by
      dsimp only [e1]; rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right ((Φ.hom 2 le_rfl).f (1 - 2 * (k : ℤ), (k : ℤ) - 1)) e1
  let pq : ℤ × ℤ := (1 - 2 * (d : ℤ), (d : ℤ) - 1)
  have hprev : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev pq =
      (1 - 2 * ((d + 1 : ℕ) : ℤ), ((d + 1 : ℕ) : ℤ) - 1) :=
    (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq'
      (Prod.ext (by simp only [pq, Prod.fst_add]; omega)
        (by simp only [pq, Prod.snd_add]; omega))
  have hτ1 : IsIso (((HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom 2 le_rfl)).τ₁) := by
    change IsIso ((Φ.hom 2 le_rfl).f _); rw [hprev]; exact hStep0 (d + 1)
  have hτ2 : IsIso (((HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom 2 le_rfl)).τ₂) :=
    hStep0 d
  have hτ3 : IsIso (((HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom 2 le_rfl)).τ₃) := by
    change IsIso ((Φ.hom 2 le_rfl).f _)
    cases d with
    | zero =>
      have hnext : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next pq =
          (1 - 2 * (-1 : ℤ) - (0 : ℤ), (-1 : ℤ) - 1) :=
        (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq' (by simp [pq, ComplexShape.up'])
      rw [hnext]
      exact (isZero_serreSpectralSequence_page_two_of_neg hp ℤ (Or.inl (by omega))).isIso
        (isZero_serreSpectralSequence_page_two_of_neg hpid ℤ (Or.inl (by omega))) _
    | succ m =>
      have hnext : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next pq =
          (1 - 2 * (m : ℤ), (m : ℤ) - 1) :=
        (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq'
          (Prod.ext (by simp only [pq, Prod.fst_add]; omega)
        (by simp only [pq, Prod.snd_add]; omega))
      rw [hnext]; exact hStep0 m
  let φSC := (HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom 2 le_rfl)
  have hSC : IsIso φSC := ⟨⟨
    { τ₁ := inv φSC.τ₁, τ₂ := inv φSC.τ₂, τ₃ := inv φSC.τ₃
      comm₁₂ := by rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, φSC.comm₁₂]
      comm₂₃ := by rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, φSC.comm₂₃] },
    ShortComplex.Hom.ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _) (IsIso.hom_inv_id _),
    ShortComplex.Hom.ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)⟩⟩
  have hH : IsIso (HomologicalComplex.homologyMap (Φ.hom 2 le_rfl) pq) := by
    change IsIso (ShortComplex.homologyMap φSC); infer_instance
  have h3 : IsIso ((Φ.hom 3 (by omega)).f pq) := by
    have : IsIso (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).iso 2 3
        pq rfl le_rfl).hom ≫ (Φ.hom 3 (by omega)).f pq) := by
      rw [← Φ.comm 2 3 pq rfl le_rfl]; infer_instance
    exact IsIso.of_isIso_comp_left
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).iso 2 3 pq rfl le_rfl).hom _
  have hpq : CochainComplex.homologicalFiltrationBidegreeEquiv ((d : ℤ), (0 : ℤ)) = pq :=
    (CochainComplex.homologicalFiltrationBidegreeEquiv_apply ((d : ℤ), (0 : ℤ))).trans
      (Prod.ext (by dsimp [pq]; omega) rfl)
  have h3' : IsIso ((Φ.hom 3 (by omega)).f
      (CochainComplex.homologicalFiltrationBidegreeEquiv ((d : ℤ), (0 : ℤ)))) :=
    hpq.symm ▸ h3
  exact h3'

private lemma isZero_id_page2_pos {B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    (a b : ℤ) (hb : 0 < b) :
    IsZero (((homologicalSerreSS (𝟙 B) ℤ).page 2 le_rfl).X (a, b)) := by
  have hpid : TauCeti.TopCat.serreFibrations (𝟙 B) := TauCeti.TopCat.serreFibrations.of_isIso (𝟙 B)
  rcases lt_or_ge a 0 with ha | ha
  · exact isFirstQuadrant_homologicalSerreSS hpid ℤ a b (Or.inl ha)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k := ⟨a.toNat, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, b = (q + 1 : ℕ) := ⟨(b - 1).toNat, by omega⟩
    refine (ShortComplex.isZero_homology_of_isZero_X₂ _ ?_).of_iso
      (rowHomologyIsoPageTwo hpid (q + 1) k).symm
    change IsZero ((serreFirstPageRow (𝟙 B) ℤ (q + 1)).X k)
    refine IsZero.of_iso ?_ (serreFirstPageXIsoPreimagePair (𝟙 B) ℤ k (q + 1) ≪≫
      eqToIso (by rw [Nat.add_comm]) ≪≫
      TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma (univ : Set B) hpid ℤ k (q + 1))
    refine (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j ↦ ?_)
    have : Unique (TopCat.Hom.fiber (𝟙 B) (map k j 0)) :=
      ⟨⟨⟨map k j 0, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
    exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (q + 1) (ModuleCat.of ℤ ℤ) _ (Nat.succ_ne_zero q)).eq_of_src _ _

private lemma isIso_id_topCokernel {B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)] (d : ℕ) :
    IsIso (cokernel.π ((TauCeti.TopCat.serreSpectralObject (univ : Set B) (𝟙 B)
      ℤ).abutmentFiltrationMap
      ((d : ℤ) - 1) (-d))) := by
  have hpid : TauCeti.TopCat.serreFibrations (𝟙 B) := TauCeti.TopCat.serreFibrations.of_isIso (𝟙 B)
  let X := TauCeti.TopCat.serreSpectralObject (univ : Set B) (𝟙 B) ℤ
  have hz : ∀ r ≤ d, IsZero (X.abutmentFiltration ((r : ℤ) - 1) (-d)) := fun r ↦ by
    induction r with
    | zero =>
      intro _
      exact TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration (𝟙 B) ℤ (univ : Set B)
        (by omega) (-d)
    | succ r ih =>
      intro hr
      have hprev : IsZero (X.abutmentFiltration ((r : ℤ) - 1) (-d)) := ih (by omega)
      have hmap0 : X.abutmentFiltrationMap ((r : ℤ) - 1) (-d) = 0 := hprev.eq_of_src _ _
      have hE : IsZero (((homologicalSerreSS (𝟙 B) ℤ).page (d + 2) (by omega)).X
          (r, (d : ℤ) - r)) :=
        (homologicalSerreSS (𝟙 B) ℤ).prop_page_X_of_le IsZero le_rfl
          (isZero_id_page2_pos r ((d : ℤ) - r) (by omega)) (d + 2) (by omega)
      have hCok : IsZero (cokernel (X.abutmentFiltrationMap ((r : ℤ) - 1) (-d))) :=
        hE.of_iso (eqToIso (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap ((r : ℤ) - 1) u))
            (by omega : -(d : ℤ) = -((r : ℤ) + ((d : ℤ) - r)))) ≪≫
          (homologicalSerreSSPageXIsoGraded hpid ℤ (d + 2) (by omega) r ((d : ℤ) - r)
            (by omega) (by omega)).symm)
      have hF : X.abutmentFiltration (((r + 1 : ℕ) : ℤ) - 1) (-d) ≅
          cokernel (X.abutmentFiltrationMap ((r : ℤ) - 1) (-d)) :=
        eqToIso (by congr 1; omega) ≪≫ cokernelZeroIsoTarget.symm ≪≫ (cokernelIsoOfEq hmap0).symm
      exact hCok.of_iso hF
  have h0 : X.abutmentFiltrationMap ((d : ℤ) - 1) (-d) = 0 := (hz d le_rfl).eq_of_src _ _
  rw [h0]
  exact ⟨⟨cokernelZeroIsoTarget.hom, by simp [cokernelZeroIsoTarget], by
    rw [← cancel_epi (cokernel.π (0 : _ ⟶ _))]; simp [cokernelZeroIsoTarget]⟩⟩

/-- Naturality of the abutment filtration inclusion `F_q H_n ⟶ H_n`. -/
theorem abutmentFiltrationι_naturality {X Y : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt}
    (φ : X ⟶ Y) (q n : ℤ) :
    Abelian.SpectralObject.opcyclesMapOfHom φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (le_top : (q : EInt) ≤ ⊤)) n ≫ Y.abutmentFiltrationι q n =
      X.abutmentFiltrationι q n ≫ (φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) := by
  rw [← cancel_epi (X.pOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ q))
    (homOfLE (le_top : (q : EInt) ≤ ⊤)) n), ← Category.assoc,
    Abelian.SpectralObject.p_opcyclesMapOfHom, Category.assoc,
    Abelian.SpectralObject.pOpcycles_abutmentFiltrationι,
    Abelian.SpectralObject.pOpcycles_abutmentFiltrationι_assoc]
  exact ((φ.hom n).naturality _).symm

/-- Naturality of `homologicalSerreSSPageXIsoGraded` under cellular fibration maps. -/
theorem homologicalSerreSSPageXIsoGraded_naturality {F₀ F₁ B : TopCat.{0}} [T2Space B]
    [CWComplex (univ : Set B)] {p₀ : F₀ ⟶ B} {p₁ : F₁ ⟶ B}
    (hp₀ : TauCeti.TopCat.serreFibrations p₀) (hp₁ : TauCeti.TopCat.serreFibrations p₁)
    {hE : F₀ ⟶ F₁} {hB : B ⟶ B} (sq : CommSq hE p₀ p₁ hB)
    (hCell : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (hB.hom.restrictPreimage univ)))
    (r s t : ℤ) (hr : 2 ≤ r) (hs : s + 1 ≤ r) (ht : t + 2 ≤ r) :
    let Fch := TauCeti.singularChains ℤ
    let X₀ := TauCeti.TopCat.serreSpectralObject (univ : Set B) p₀ ℤ
    let X₁ := TauCeti.TopCat.serreSpectralObject (univ : Set B) p₁ ℤ
    let Φ : X₀ ⟶ X₁ := CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 Fch)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p₀)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p₁)
      hE (mapsTo_preimageSkeleton_of_isCellular sq hCell))
    ((homologicalSerreSSMap sq hCell ℤ).hom r hr).f (s, t) ≫
        (homologicalSerreSSPageXIsoGraded hp₁ ℤ r hr s t hs ht).hom =
      (homologicalSerreSSPageXIsoGraded hp₀ ℤ r hr s t hs ht).hom ≫
        cokernel.map (X₀.abutmentFiltrationMap (s - 1) (-(s + t)))
          (X₁.abutmentFiltrationMap (s - 1) (-(s + t)))
          (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
          (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
          (opcyclesMap_abutmentFiltrationMap_naturality Φ (s - 1) (-(s + t))) := by
  intro Fch X₀ X₁ Φ
  let pq : ℤ × ℤ := (1 - 2 * s - t, s - 1)
  have hn : -(s + t) = pq.1 + pq.2 := by dsimp [pq]; omega
  have hbot : ∀ {G : TopCat.{0}} (q : G ⟶ B),
      IsZero (((TauCeti.TopCat.serreSpectralObject (univ : Set B) q ℤ).H (pq.1 + pq.2 + 1)).obj
        (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - (r + 1) + 2 : ℤ) : EInt))))) :=
    fun q ↦ CochainComplex.isZero_spectralObject_H_bot _ _ _ _
      ((TauCeti.chainFiltration Fch _ _).isZero_homology_of_eq_bot
        (TauCeti.singularChainFiltration_eq_bot (ModuleCat.of ℤ ℤ)
          (Set.subset_empty_iff.1 ((TauCeti.preimageSkeleton_eq_empty (C := (univ : Set B)) q
              (by omega : (-1 : ℤ) < 0)) ▸
            TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) q (by dsimp [pq]; omega)))) _)
  have htop : ∀ {G : TopCat.{0}} {q : G ⟶ B} (hq : TauCeti.TopCat.serreFibrations q),
      IsZero (((TauCeti.TopCat.serreSpectralObject (univ : Set B) q ℤ).H (pq.1 + pq.2 - 1)).obj
        (mk₁ (homOfLE (by change ((pq.2 + (r + 1) - 1 : ℤ) : EInt) ≤ (⊤ : EInt); exact le_top)))) :=
    fun {G} {q} hq ↦ CochainComplex.isZero_spectralObject_H_top _ _ _ _
      (CochainComplex.isZero_homology_cokernel_arrow_of_exhaustive _
        (fun _ _ h ↦ TauCeti.chainFiltration_mono _
          (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) q h))
        (TauCeti.exists_mem_range_singularChainFiltration_preimageSkeleton_arrow
          (C := (univ : Set B)) (D := (∅ : Set B)) (ModuleCat.of ℤ ℤ) q.hom.continuous
          (subset_univ _) _)
        fun i hi ↦ TauCeti.isZero_homology_cokernel_singularChainFiltration (ModuleCat.of ℤ ℤ)
          (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) q (Int.le_add_one le_rfl))
          (pq.1 + pq.2 - 1)
          fun n hn' ↦ TauCeti.TopCat.isZero_singularHomology_preimageSkeleton_succ hq ℤ i n
            (by have hpq2 : pq.2 = s - 1 := rfl; omega))
  have hNat := spectralSequencePageXIsoGraded_naturality Φ (r + 1) (by omega) pq (pq.1 + pq.2) rfl
    (hbot p₀) (htop hp₀) (hbot p₁) (htop hp₁)
  have hpq : CochainComplex.homologicalFiltrationBidegreeEquiv (s, t) = pq :=
    CochainComplex.homologicalFiltrationBidegreeEquiv_apply (s, t)
  have hpg : ∀ {G : TopCat.{0}} {q : G ⟶ B} (hq : TauCeti.TopCat.serreFibrations q),
      (homologicalSerreSSPageXIsoGraded hq ℤ r hr s t hs ht).hom =
        (eqToHom (congrArg (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) q ℤ).page (r + 1)
            (by omega)).X) hpq) ≫
          (TauCeti.TopCat.serreSpectralSequencePageXIsoGraded hq ℤ (subset_univ _)
            (r + 1) (by omega) pq (by dsimp [pq]; omega) (by dsimp [pq]; omega)).hom) ≫
          eqToHom (congrArg (fun u ↦ cokernel
            ((TauCeti.TopCat.serreSpectralObject (univ : Set B) q ℤ).abutmentFiltrationMap
              (s - 1) u)) hn.symm) := fun _ ↦ rfl
  rw [hpg hp₀, hpg hp₁, show ((homologicalSerreSSMap sq hCell ℤ).hom r hr).f (s, t) =
      ((homologicalReindexMap 2 (by omega) _).hom r hr).f (s, t) from rfl,
    homologicalReindexMap_hom_f]
  have h0gen : ∀ {a b : ℤ × ℤ} (h : a = b),
      ((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
        (TauCeti.monotone_preimageSkeleton p₀) (TauCeti.monotone_preimageSkeleton p₁)
        hE (mapsTo_preimageSkeleton_of_isCellular sq hCell)).hom (r + 1) (by omega)).f a ≫
        eqToHom (congrArg (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p₁ ℤ).page (r + 1)
          (by omega)).X) h) =
      eqToHom (congrArg (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p₀ ℤ).page (r + 1)
          (by omega)).X) h) ≫
        ((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
          (TauCeti.monotone_preimageSkeleton p₀) (TauCeti.monotone_preimageSkeleton p₁)
          hE (mapsTo_preimageSkeleton_of_isCellular sq hCell)).hom (r + 1) (by omega)).f b := by
    rintro a _ rfl; simp
  have hcast : ∀ {a b : ℤ} (hab : a = b),
      cokernel.map (X₀.abutmentFiltrationMap (s - 1) a) (X₁.abutmentFiltrationMap (s - 1) a)
        (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
        (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
        (opcyclesMap_abutmentFiltrationMap_naturality Φ (s - 1) a) ≫
      eqToHom (congrArg (fun u ↦ cokernel (X₁.abutmentFiltrationMap (s - 1) u)) hab) =
      eqToHom (congrArg (fun u ↦ cokernel (X₀.abutmentFiltrationMap (s - 1) u)) hab) ≫
      cokernel.map (X₀.abutmentFiltrationMap (s - 1) b) (X₁.abutmentFiltrationMap (s - 1) b)
        (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
        (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
        (opcyclesMap_abutmentFiltrationMap_naturality Φ (s - 1) b) := by
    rintro a _ rfl; simp
  have hNat' : ((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
      (TauCeti.monotone_preimageSkeleton p₀) (TauCeti.monotone_preimageSkeleton p₁)
      hE (mapsTo_preimageSkeleton_of_isCellular sq hCell)).hom (r + 1) (by omega)).f pq ≫
      (TauCeti.TopCat.serreSpectralSequencePageXIsoGraded hp₁ ℤ (subset_univ _)
        (r + 1) (by omega) pq (by dsimp [pq]; omega) (by dsimp [pq]; omega)).hom =
    (TauCeti.TopCat.serreSpectralSequencePageXIsoGraded hp₀ ℤ (subset_univ _)
      (r + 1) (by omega) pq (by dsimp [pq]; omega) (by dsimp [pq]; omega)).hom ≫
      cokernel.map (X₀.abutmentFiltrationMap (s - 1) (pq.1 + pq.2))
        (X₁.abutmentFiltrationMap (s - 1) (pq.1 + pq.2))
        (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
        (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
        (opcyclesMap_abutmentFiltrationMap_naturality Φ (s - 1) (pq.1 + pq.2)) := by
    rw [TauCeti.filteredSpaceSpectralSequenceMap_def]
    exact hNat
  change ((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
      (TauCeti.monotone_preimageSkeleton p₀) (TauCeti.monotone_preimageSkeleton p₁)
      hE (mapsTo_preimageSkeleton_of_isCellular sq hCell)).hom (r + 1) (by omega)).f
        (CochainComplex.homologicalFiltrationBidegreeEquiv (s, t)) ≫
      (eqToHom (congrArg (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p₁ ℤ).page (r + 1)
          (by omega)).X) hpq) ≫
        (TauCeti.TopCat.serreSpectralSequencePageXIsoGraded hp₁ ℤ (subset_univ _)
          (r + 1) (by omega) pq (by dsimp [pq]; omega) (by dsimp [pq]; omega)).hom) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X₁.abutmentFiltrationMap (s - 1) u)) hn.symm) =
    ((eqToHom (congrArg (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p₀ ℤ).page (r + 1)
          (by omega)).X) hpq) ≫
        (TauCeti.TopCat.serreSpectralSequencePageXIsoGraded hp₀ ℤ (subset_univ _)
          (r + 1) (by omega) pq (by dsimp [pq]; omega) (by dsimp [pq]; omega)).hom) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X₀.abutmentFiltrationMap (s - 1) u)) hn.symm)) ≫ _
  simp only [Category.assoc]
  rw [reassoc_of% (h0gen hpq), reassoc_of% hNat', hcast hn.symm]


/-- Top base-edge epimorphism `H_d(F₀; ℤ) ⟶ E^{d + 2}_{d, 0}` over a CW complex. -/
@[expose] def serreEdgeTop {F₀ ΓB : TopCat.{0}} [T2Space ΓB] [CWComplex (univ : Set ΓB)]
    {q₀ : F₀ ⟶ ΓB} (hq₀ : TauCeti.TopCat.serreFibrations q₀) (d : ℕ) :
    singularHomologyInt d F₀ ⟶ ((homologicalSerreSS q₀ ℤ).page (d + 2) (by omega)).X (d, 0) :=
  let Fch := TauCeti.singularChains ℤ
  let X₀ := TauCeti.TopCat.serreSpectralObject (univ : Set ΓB) q₀ ℤ
  let abut₀ : X₀.abutment (-d) ≅ singularHomologyInt d F₀ :=
    TauCeti.chainFiltrationAbutmentIso Fch (TauCeti.monotone_preimageSkeleton (C :=
      (univ : Set ΓB)) q₀) d
  have : IsIso (X₀.abutmentFiltrationι d (-d)) :=
    TauCeti.TopCat.isIso_serreSpectralObject_abutmentFiltrationι hq₀ ℤ univ (subset_univ _) d le_rfl
  let eGr₀ := homologicalSerreSSPageXIsoGraded hq₀ ℤ (d + 2) (by omega) d 0 (by omega) (by omega)
  abut₀.inv ≫ inv (X₀.abutmentFiltrationι d (-d)) ≫
    eqToHom (congrArg (fun u ↦ X₀.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm) ≫
    cokernel.π (X₀.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫
    eqToHom (congrArg (fun u ↦ cokernel (X₀.abutmentFiltrationMap ((d : ℤ) - 1) u))
      (by omega : -(d : ℤ) = -((d : ℤ) + 0))) ≫ eGr₀.inv

/-- `serreEdgeTop` is an isomorphism for the identity fibration `𝟙 ΓB`. -/
theorem isIso_serreEdgeTop_id {ΓB : TopCat.{0}} [T2Space ΓB] [CWComplex (univ : Set ΓB)] (d : ℕ) :
    IsIso (serreEdgeTop (TauCeti.TopCat.serreFibrations.of_isIso (𝟙 ΓB)) d) := by
  have : IsIso ((TauCeti.TopCat.serreSpectralObject (univ : Set ΓB) (𝟙 ΓB) ℤ).abutmentFiltrationι
      d (-d)) :=
    TauCeti.TopCat.isIso_serreSpectralObject_abutmentFiltrationι
      (TauCeti.TopCat.serreFibrations.of_isIso (𝟙 ΓB)) ℤ univ (subset_univ _) d le_rfl
  have hcok : IsIso (cokernel.π ((TauCeti.TopCat.serreSpectralObject (univ : Set ΓB) (𝟙 ΓB)
    ℤ).abutmentFiltrationMap
      ((d : ℤ) - 1) (-d))) := isIso_id_topCokernel d
  dsimp only [serreEdgeTop]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ IsIso.inv_isIso
      (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hcok inferInstance)))


/-- Naturality of `serreEdgeTop` for cellular maps into the identity fibration `𝟙 ΓB`. -/
theorem serreEdgeTop_naturality {F₀ ΓB : TopCat.{0}} [T2Space ΓB] [CWComplex (univ : Set ΓB)]
    {q₀ : F₀ ⟶ ΓB} (hq₀ : TauCeti.TopCat.serreFibrations q₀)
    {hMap : F₀ ⟶ ΓB} {hBase : ΓB ⟶ ΓB} (sq0 : CommSq hMap q₀ (𝟙 ΓB) hBase)
    (hCell0 : TauCeti.IsCellular (univ : Set ΓB) (univ : Set ΓB)
      (TopCat.ofHom (hBase.hom.restrictPreimage univ))) (d : ℕ) :
    serreEdgeTop hq₀ d ≫ ((homologicalSerreSSMap sq0 hCell0 ℤ).hom (d + 2) (by omega)).f (d, 0) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map hMap ≫
        serreEdgeTop (TauCeti.TopCat.serreFibrations.of_isIso (𝟙 ΓB)) d := by
  dsimp only [serreEdgeTop]
  let Fch := TauCeti.singularChains ℤ
  let hpid : TauCeti.TopCat.serreFibrations (𝟙 ΓB) := TauCeti.TopCat.serreFibrations.of_isIso (𝟙 ΓB)
  let X₀ := TauCeti.TopCat.serreSpectralObject (univ : Set ΓB) q₀ ℤ
  let X_B := TauCeti.TopCat.serreSpectralObject (univ : Set ΓB) (𝟙 ΓB) ℤ
  let abut₀ : X₀.abutment (-d) ≅ singularHomologyInt d F₀ :=
    TauCeti.chainFiltrationAbutmentIso Fch (TauCeti.monotone_preimageSkeleton (C :=
      (univ : Set ΓB)) q₀) d
  let abutB : X_B.abutment (-d) ≅ singularHomologyInt d ΓB :=
    TauCeti.chainFiltrationAbutmentIso Fch (TauCeti.monotone_preimageSkeleton (C :=
      (univ : Set ΓB)) (𝟙 ΓB)) d
  have : IsIso (X₀.abutmentFiltrationι d (-d)) :=
    TauCeti.TopCat.isIso_serreSpectralObject_abutmentFiltrationι hq₀ ℤ univ (subset_univ _) d le_rfl
  have : IsIso (X_B.abutmentFiltrationι d (-d)) :=
    TauCeti.TopCat.isIso_serreSpectralObject_abutmentFiltrationι hpid ℤ univ (subset_univ _) d
      le_rfl
  let eGr₀ := homologicalSerreSSPageXIsoGraded hq₀ ℤ (d + 2) (by omega) d 0 (by omega) (by omega)
  let eGr_B := homologicalSerreSSPageXIsoGraded hpid ℤ (d + 2) (by omega) d 0 (by omega) (by omega)
  let Φ0 : X₀ ⟶ X_B := CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 Fch)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) q₀)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) (𝟙 ΓB))
    hMap (mapsTo_preimageSkeleton_of_isCellular sq0 hCell0))
  have hA1 : abut₀.inv ≫ (Φ0.hom (-d)).app (mk₁ (homOfLE bot_le)) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map hMap ≫
        abutB.inv := by
    rw [← cancel_epi abut₀.hom, ← cancel_mono abutB.hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact chainFiltrationAbutmentIso_naturality _ _ hMap _ d
  let opM : X₀.abutmentFiltration d (-d) ⟶ X_B.abutmentFiltration d (-d) :=
    Abelian.SpectralObject.opcyclesMapOfHom Φ0 (homOfLE (bot_le : (⊥ : EInt) ≤ d))
      (homOfLE (le_top : (d : EInt) ≤ ⊤)) (-d)
  have hA2 : inv (X₀.abutmentFiltrationι d (-d)) ≫ opM =
      (Φ0.hom (-d)).app (mk₁ (homOfLE bot_le)) ≫ inv (X_B.abutmentFiltrationι d (-d)) := by
    rw [← cancel_epi (X₀.abutmentFiltrationι d (-d)),
      ← cancel_mono (X_B.abutmentFiltrationι d (-d))]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id]
    exact abutmentFiltrationι_naturality Φ0 d (-d)
  have hGr0' := homologicalSerreSSPageXIsoGraded_naturality hq₀ hpid sq0 hCell0
    (d + 2) d 0 (by omega) (by omega) (by omega)
  have hGrInv : eGr₀.inv ≫ ((homologicalSerreSSMap sq0 hCell0 ℤ).hom (d + 2) (by omega)).f (d, 0) =
      cokernel.map (X₀.abutmentFiltrationMap ((d : ℤ) - 1) (-((d : ℤ) + 0)))
        (X_B.abutmentFiltrationMap ((d : ℤ) - 1) (-((d : ℤ) + 0)))
        (Abelian.SpectralObject.opcyclesMapOfHom Φ0 _ _ _)
        (Abelian.SpectralObject.opcyclesMapOfHom Φ0 _ _ _)
        (Abelian.SpectralObject.opcyclesMap_opcyclesMapOfHom Φ0 _ _ _ _ _ _) ≫ eGr_B.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hGr0'
  have hcastOp : ∀ {a b : ℤ} (h : a = b),
      eqToHom (congrArg (fun u ↦ X₀.abutmentFiltration u (-d)) h) ≫
        Abelian.SpectralObject.opcyclesMapOfHom Φ0 _ _ (-d) =
      (Abelian.SpectralObject.opcyclesMapOfHom Φ0 _ _ (-d) : X₀.abutmentFiltration a (-d) ⟶ _) ≫
        eqToHom (congrArg (fun u ↦ X_B.abutmentFiltration u (-d)) h) := by
    rintro a _ rfl; simp
  have hcastCok : ∀ {a b : ℤ} (h : a = b),
      cokernel.π (X₀.abutmentFiltrationMap ((d : ℤ) - 1) a) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X₀.abutmentFiltrationMap ((d : ℤ) - 1) u)) h) ≫
        cokernel.map (X₀.abutmentFiltrationMap ((d : ℤ) - 1) b)
          (X_B.abutmentFiltrationMap ((d : ℤ) - 1) b)
          (Abelian.SpectralObject.opcyclesMapOfHom Φ0 _ _ _)
          (Abelian.SpectralObject.opcyclesMapOfHom Φ0 _ _ _)
          (Abelian.SpectralObject.opcyclesMap_opcyclesMapOfHom Φ0 _ _ _ _ _ _) =
      Abelian.SpectralObject.opcyclesMapOfHom Φ0 _ _ a ≫
        cokernel.π (X_B.abutmentFiltrationMap ((d : ℤ) - 1) a) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X_B.abutmentFiltrationMap ((d : ℤ) - 1) u)) h) := by
    rintro a _ rfl; simp [cokernel.map]
  change (abut₀.inv ≫ inv (X₀.abutmentFiltrationι d (-d)) ≫
      eqToHom (congrArg (fun u ↦ X₀.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm) ≫
      cokernel.π (X₀.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫
      eqToHom (congrArg (fun u ↦ cokernel (X₀.abutmentFiltrationMap ((d : ℤ) - 1) u))
        (by omega : -(d : ℤ) = -((d : ℤ) + 0))) ≫ eGr₀.inv) ≫
      ((homologicalSerreSSMap sq0 hCell0 ℤ).hom (d + 2) (by omega)).f (d, 0) =
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map hMap ≫
      abutB.inv ≫ inv (X_B.abutmentFiltrationι d (-d)) ≫
      eqToHom (congrArg (fun u ↦ X_B.abutmentFiltration u (-d)) (sub_add_cancel (d : ℤ) 1).symm) ≫
      cokernel.π (X_B.abutmentFiltrationMap ((d : ℤ) - 1) (-d)) ≫
      eqToHom (congrArg (fun u ↦ cokernel (X_B.abutmentFiltrationMap ((d : ℤ) - 1) u))
        (by omega : -(d : ℤ) = -((d : ℤ) + 0))) ≫ eGr_B.inv
  simp only [Category.assoc]
  rw [hGrInv, reassoc_of% (hcastCok (by omega : -(d : ℤ) = -((d : ℤ) + 0))),
    reassoc_of% (hcastOp (sub_add_cancel (d : ℤ) 1).symm)]
  change abut₀.inv ≫ inv (X₀.abutmentFiltrationι d (-d)) ≫ opM ≫ _ = _
  rw [reassoc_of% hA2, reassoc_of% hA1]

/-- **Natural Base-Edge Identification (CW Base).** Identifies `E²_{d,
  0}(q)` naturally with
`H_d(ΓB; ℤ)` and factors `H_d(q)` through `serreEdgeTop` and
  `intBaseEdgeMono`. -/
theorem serreEdgeBaseIso {F₀ ΓB : TopCat.{0}} [T2Space ΓB] [CWComplex (univ : Set ΓB)]
    {q : F₀ ⟶ ΓB} (hq : TauCeti.TopCat.serreFibrations q) {hE : F₀ ⟶ F₀} {hB : ΓB ⟶ ΓB}
    (sq : CommSq hE q q hB) (hCell : TauCeti.IsCellular (univ : Set ΓB) (univ : Set ΓB)
      (TopCat.ofHom (hB.hom.restrictPreimage univ)))
    (hfib_H0 : ∀ b : ΓB, IsIso ((q.fiber b).singularHomology₀ε (ModuleCat.of ℤ ℤ))) (d : ℕ) :
    let E_ss := homologicalSerreSS q ℤ
    let ψ : E_ss ⟶ E_ss := homologicalSerreSSMap sq hCell ℤ
    let hQ1 : IsFirstQuadrant E_ss := isFirstQuadrant_homologicalSerreSS hq ℤ
    ∃ (eB : ((E_ss.page 2 le_rfl).X (d, 0)) ≅ singularHomologyInt d ΓB),
      ((ψ.hom 2 le_rfl).f (d, 0)) ≫ eB.hom =
        eB.hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map hB ∧
      serreEdgeTop hq d ≫
        (pageCastHom E_ss (d, 0) (by omega) (by omega) (by omega) ≫ intBaseEdgeMono E_ss hQ1 d d) ≫
        eB.hom = ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map q := by
  intro E_ss ψ hQ1
  have hpid : TauCeti.TopCat.serreFibrations (𝟙 ΓB) :=
    TauCeti.TopCat.serreFibrations.of_isIso (𝟙 ΓB)
  let sqId : CommSq q q (𝟙 ΓB) (𝟙 ΓB) := CommSq.mk (by simp)
  let hIdCell : TauCeti.IsCellular (univ : Set ΓB) (univ : Set ΓB)
      (TopCat.ofHom ((TopCat.Hom.hom (𝟙 ΓB)).restrictPreimage univ)) :=
    TauCeti.isCellular_univ_iff.2 fun _ _ h ↦ h
  let E_B := homologicalSerreSS (𝟙 ΓB) ℤ
  let hQ1_B : IsFirstQuadrant E_B := isFirstQuadrant_homologicalSerreSS hpid ℤ
  let πSS : E_ss ⟶ E_B := homologicalSerreSSMap sqId hIdCell ℤ
  let ψB : E_B ⟶ E_B := homologicalSerreSSMap
    (CommSq.mk ((Category.comp_id hB).trans (Category.id_comp hB).symm)) hCell ℤ
  have hπSS_comm : ψ ≫ πSS = πSS ≫ ψB := by
    have h1 := homologicalSerreSSMap_comp sq sqId hCell hIdCell ℤ
    have h2 := homologicalSerreSSMap_comp sqId
      (CommSq.mk ((Category.comp_id hB).trans (Category.id_comp hB).symm)) hIdCell hCell ℤ
    rw [← h1, ← h2]; congr 1; exact sq.w
  let edgeTop_B := serreEdgeTop hpid d
  have : IsIso edgeTop_B := isIso_serreEdgeTop_id d
  let edgeMono_B : ((E_B.page (d + 2) (by omega)).X (d, 0)) ⟶ ((E_B.page 2 le_rfl).X (d, 0)) :=
    pageCastHom E_B (d, 0) (by omega) (by omega) (by omega) ≫ intBaseEdgeMono E_B hQ1_B d d
  have : IsIso (intBaseEdgeMono E_B hQ1_B d d) :=
    isIso_intBaseEdgeMono_of_rowZero E_B hQ1_B d isZero_id_page2_pos d
  have : IsIso edgeMono_B := by dsimp only [edgeMono_B]; infer_instance
  have : IsIso ((πSS.hom 2 le_rfl).f (d, 0)) := isIso_projToId_page2_bottom hq hfib_H0 d
  let eB : ((E_ss.page 2 le_rfl).X (d, 0)) ≅ singularHomologyInt d ΓB :=
    asIso ((πSS.hom 2 le_rfl).f (d, 0)) ≪≫ (asIso edgeMono_B).symm ≪≫ (asIso edgeTop_B).symm
  refine ⟨eB, ?_, ?_⟩
  · dsimp only [eB, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
    have h1 : ((ψ.hom 2 le_rfl).f (d, 0)) ≫ ((πSS.hom 2 le_rfl).f (d, 0)) =
        ((πSS.hom 2 le_rfl).f (d, 0)) ≫ ((ψB.hom 2 le_rfl).f (d, 0)) :=
      congrArg (fun u : E_ss ⟶ E_B ↦ (u.hom 2 le_rfl).f (d, 0)) hπSS_comm
    have h2 : ((ψB.hom 2 le_rfl).f (d, 0)) ≫ inv edgeMono_B =
        inv edgeMono_B ≫ ((ψB.hom (d + 2) (by omega)).f (d, 0)) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      dsimp only [edgeMono_B]
      simp only [Category.assoc]
      rw [reassoc_of% (pageCastHom_naturality ψB (d, 0) (by omega) (by omega) (by omega)),
        intBaseEdgeMono_naturality hQ1_B hQ1_B ψB d d]
    have h3 : ((ψB.hom (d + 2) (by omega)).f (d, 0)) ≫ inv edgeTop_B =
        inv edgeTop_B ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map hB := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact serreEdgeTop_naturality hpid
        (CommSq.mk ((Category.comp_id hB).trans (Category.id_comp hB).symm)) hCell d
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, h3]
  · have hM : (pageCastHom E_ss (d, 0) (by omega) (by omega) (by omega) ≫
    intBaseEdgeMono E_ss hQ1 d d) ≫
        ((πSS.hom 2 le_rfl).f (d, 0)) = ((πSS.hom (d + 2) (by omega)).f (d, 0)) ≫ edgeMono_B := by
      dsimp only [edgeMono_B]
      rw [Category.assoc, ← intBaseEdgeMono_naturality hQ1 hQ1_B πSS d d, ← Category.assoc,
        ← pageCastHom_naturality πSS (d, 0) (by omega) (by omega) (by omega), Category.assoc]
    have hT := serreEdgeTop_naturality hq sqId hIdCell d
    dsimp only [eB, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
    simp only [Category.assoc]
    rw [← Category.assoc (pageCastHom ..) (intBaseEdgeMono ..),
      ← Category.assoc (_ ≫ _) ((πSS.hom 2 le_rfl).f (d, 0)), hM, Category.assoc,
      IsIso.hom_inv_id_assoc, reassoc_of% hT, IsIso.hom_inv_id, Category.comp_id]


private lemma abstract_serreGraded_naturality {X : Abelian.SpectralObject (ModuleCat.{0} ℤ) EInt}
    (Φ : X ⟶ X) {E : ModuleCat.{0} ℤ} (ψE : E ⟶ E) (d : ℕ) (s t : ℤ) (hst : s + t = d)
    (eGr : E ≅ cokernel (X.abutmentFiltrationMap (s - 1) (-(s + t))))
    (hNat : ψE ≫ eGr.hom = eGr.hom ≫ cokernel.map (X.abutmentFiltrationMap (s - 1) (-(s + t)))
      (X.abutmentFiltrationMap (s - 1) (-(s + t)))
      (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
      (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
      (opcyclesMap_abutmentFiltrationMap_naturality Φ (s - 1) (-(s + t)))) :
    let opEndo (k : ℤ) := Abelian.SpectralObject.opcyclesMapOfHom Φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ k)) (homOfLE (le_top : (k : EInt) ≤ ⊤)) (-d)
    opEndo s ≫ eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel s 1).symm) ≫
      cokernel.π (X.abutmentFiltrationMap (s - 1) (-d)) ≫
      eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap (s - 1) u))
        (by omega : -(d : ℤ) = -(s + t))) ≫ eGr.inv =
    eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel s 1).symm) ≫
      cokernel.π (X.abutmentFiltrationMap (s - 1) (-d)) ≫
      eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap (s - 1) u))
        (by omega : -(d : ℤ) = -(s + t))) ≫ eGr.inv ≫ ψE := by
  intro opEndo
  have hcastOp : ∀ {a b : ℤ} (h : a = b),
      opEndo a ≫ eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) h) =
        eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) h) ≫ opEndo b := by
    rintro a _ rfl; simp
  have hcastCok : ∀ {a b : ℤ} (h : a = b),
      cokernel.π (X.abutmentFiltrationMap (s - 1) a) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap (s - 1) u)) h) ≫
        cokernel.map (X.abutmentFiltrationMap (s - 1) b) (X.abutmentFiltrationMap (s - 1) b)
          (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
          (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
          (opcyclesMap_abutmentFiltrationMap_naturality Φ (s - 1) b) =
      Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ a ≫
        cokernel.π (X.abutmentFiltrationMap (s - 1) a) ≫
        eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap (s - 1) u)) h) := by
    rintro a _ rfl; simp [cokernel.map]
  have hNat' : eGr.inv ≫ ψE =
      cokernel.map (X.abutmentFiltrationMap (s - 1) (-(s + t)))
        (X.abutmentFiltrationMap (s - 1) (-(s + t)))
        (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
        (Abelian.SpectralObject.opcyclesMapOfHom Φ _ _ _)
        (opcyclesMap_abutmentFiltrationMap_naturality Φ (s - 1) (-(s + t))) ≫ eGr.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hNat
  rw [← Category.assoc, hcastOp (sub_add_cancel s 1).symm, Category.assoc]
  congr 1
  have hc := congrArg (· ≫ eGr.inv) (hcastCok (by omega : -(d : ℤ) = -(s + t))).symm
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← hNat'] at hc
  exact hc

/-- Naturality of the graded quotient map `F_s H_d ⟶ E^{d + 2}_{s, t}` for cellular maps. -/
theorem serreGraded_naturality {F₀ ΓB : TopCat.{0}} [T2Space ΓB] [CWComplex (univ : Set ΓB)]
    {q : F₀ ⟶ ΓB} (hq : TauCeti.TopCat.serreFibrations q) {hE : F₀ ⟶ F₀} {hB : ΓB ⟶ ΓB}
    (sq : CommSq hE q q hB) (hCell : TauCeti.IsCellular (univ : Set ΓB) (univ : Set ΓB)
      (TopCat.ofHom (hB.hom.restrictPreimage univ))) (d : ℕ) (s t : ℤ)
    (hs : s + 1 ≤ d + 2) (ht : t + 2 ≤ d + 2) (hst : s + t = d) :
    let E_ss := homologicalSerreSS q ℤ
    let ψ : E_ss ⟶ E_ss := homologicalSerreSSMap sq hCell ℤ
    let Fch := TauCeti.singularChains ℤ
    let X := TauCeti.TopCat.serreSpectralObject (univ : Set ΓB) q ℤ
    let Φ_E : X ⟶ X := CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 Fch)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) q)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set ΓB)) q)
      hE (mapsTo_preimageSkeleton_of_isCellular sq hCell))
    let opEndo (k : ℤ) := Abelian.SpectralObject.opcyclesMapOfHom Φ_E
      (homOfLE (bot_le : (⊥ : EInt) ≤ k)) (homOfLE (le_top : (k : EInt) ≤ ⊤)) (-d)
    let eGr := homologicalSerreSSPageXIsoGraded hq ℤ (d + 2) (by omega) s t hs ht
    opEndo s ≫ eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel s 1).symm) ≫
      cokernel.π (X.abutmentFiltrationMap (s - 1) (-d)) ≫
      eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap (s - 1) u))
        (by omega : -(d : ℤ) = -(s + t))) ≫ eGr.inv =
    eqToHom (congrArg (fun u ↦ X.abutmentFiltration u (-d)) (sub_add_cancel s 1).symm) ≫
      cokernel.π (X.abutmentFiltrationMap (s - 1) (-d)) ≫
      eqToHom (congrArg (fun u ↦ cokernel (X.abutmentFiltrationMap (s - 1) u))
        (by omega : -(d : ℤ) = -(s + t))) ≫ eGr.inv ≫
      ((ψ.hom (d + 2) (by omega)).f (s, t)) :=
  abstract_serreGraded_naturality _ (((homologicalSerreSSMap sq hCell ℤ).hom (d + 2) (by omega)).f
    (s, t))
    d s t hst (homologicalSerreSSPageXIsoGraded hq ℤ (d + 2) (by omega) s t hs ht)
    (homologicalSerreSSPageXIsoGraded_naturality hq hq sq hCell (d + 2) s t (by omega) hs ht)

end PaperLib.AlgebraicTopology.SpectralSequence.SerreConvergenceNaturality

end
