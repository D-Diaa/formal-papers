/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Homology.SpectralConvergence.FiltrationFiveTerm
public import PaperLib.AlgebraicTopology.SpectralSequence.CochainBicomplexConvergence
public import PaperLib.CategoryTheory.Abelian.RightAcyclic
public import PaperLib.CategoryTheory.Functor.DeltaFunctor.Horseshoe
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Cartan–Eilenberg Resolutions and the Grothendieck Spectral Sequence

This module develops Cartan–Eilenberg injective resolutions, the first and second spectral
sequences of a first-quadrant cohomological double complex, the two hypercohomology spectral
sequences of a left-exact functor, and the Grothendieck composite-functor spectral sequence in
arbitrary abelian categories under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GrothendieckSpectral.totalCohomologyInt`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.doubleComplexFirstSpectralSeq`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.doubleComplexSecondSpectralSeq`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.doubleComplexFirstFiltration`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.doubleComplexSecondFiltration`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.doubleComplexFirstConverges`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.doubleComplexSecondConverges`: packaging the
  column-filtration and row-filtration spectral sequences of a first-quadrant cohomological
  bicomplex `K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)` into
  `Algebra.SpectralConvergence.ConvergesToFiltered` converging to `H^{p+q}(Tot(K))`.
* `PaperLib.CategoryTheory.GrothendieckSpectral.coboundariesObj`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.coboundariesToCycles`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.XToCoboundariesSucc`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.CartanEilenbergResolution`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.cartanEilenbergResolutionOfEnoughInjectives`:
  coboundary/cycle short exact sequences and Cartan–Eilenberg injective resolutions of any
  nonnegatively graded cochain complex `K` in an abelian category with enough injectives via
  `PaperLib.CategoryTheory.InjectiveResolution.horseshoe`.
* `PaperLib.CategoryTheory.GrothendieckSpectral.mapBicomplex`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.CartanEilenbergResolution.mapRowHomologyIso`,
`PaperLib.CategoryTheory.GrothendieckSpectral.CartanEilenbergResolution.hypercohomologyFirstE2Iso`,
  and
`PaperLib.CategoryTheory.GrothendieckSpectral.CartanEilenbergResolution.hypercohomologySecondE2Iso`
  give the hypercohomology spectral sequences and `E_2`-page identifications of `G(I)`.
* `PaperLib.CategoryTheory.GrothendieckSpectral.compositeRightDerivedInt`: the integer-graded
  abutment for the Grothendieck spectral sequence.

## Main results

* `PaperLib.CategoryTheory.GrothendieckSpectral.doubleComplex_firstSecond_e2`: both spectral
  sequences of a first-quadrant cohomological double complex converge to `H^{p+q}(Tot(K))` with
  `I_2^{p,q} ≅ H_h^p(H_v^q(K))` and `II_2^{p,q} ≅ H_v^p(H_h^q(K))`.
* `PaperLib.CategoryTheory.GrothendieckSpectral.cartanEilenberg_exists_of_enoughInjectives`:
  existence of Cartan–Eilenberg injective resolutions whenever `C` has enough injectives.
* `PaperLib.CategoryTheory.GrothendieckSpectral.hypercohomology_firstSecond_converges`: the two
  hypercohomology spectral sequences of an additive functor `G` applied to a Cartan–Eilenberg
  resolution of `K`.
* `PaperLib.CategoryTheory.GrothendieckSpectral.grothendieck_compositeFunctor_converges`,
  `PaperLib.CategoryTheory.GrothendieckSpectral.grothendieck_fiveTerm_exact`: the Grothendieck
  composite-functor spectral sequence `E_2^{p,q} = (R^p G)((R^q F)(A)) ⇒ R^{p+q}(G ∘ F)(A)`
  and its low-degree five-term exact sequence.
* `PaperLib.CategoryTheory.GrothendieckSpectral.exists_nontrivial_grothendieck_compositeFunctor`:
  concrete non-degenerate witness in `ModuleCat.{0} ℚ`.

## References

* Henri Cartan and Samuel Eilenberg, *Homological algebra*, Princeton University Press, Princeton,
  NJ, 1956, MR0077480.
* Alexander Grothendieck, *Sur quelques points d'algèbre homologique, I*, Tôhoku Math. J. (2)
  **9** (1957), 119–221, doi:10.2748/tmj/1178244839.
* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Sections 5.7–5.8,
  doi:10.1017/cbo9781139644136, ISBN 0-521-43500-5.
* Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Springer Berlin Heidelberg,
  2006, doi:10.1007/3-540-27950-4.
-/

public section

open CategoryTheory Limits ZeroObject HomologicalComplex₂ Algebra.SpectralConvergence
open scoped HomologicalComplex₂.CochainBicomplex

namespace PaperLib.CategoryTheory.GrothendieckSpectral

universe u v u' v' u'' v''

/-! ### 1. First and second spectral sequences of a first-quadrant cohomological double complex -/

section DoubleComplexSpectralSequences

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Extend the total cohomology `H^n(Tot(K))` of a first-quadrant cohomological double complex `K`
to all `n : ℤ` (vanishing for `n < 0`). -/
noncomputable def totalCohomologyInt
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (n : ℤ) : C :=
  if 0 ≤ n then (K.total (ComplexShape.up ℕ)).homology n.toNat else 0

@[simp]
lemma totalCohomologyInt_natCast
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (n : ℕ) :
    totalCohomologyInt K (n : ℤ) = (K.total (ComplexShape.up ℕ)).homology n := by
  simp [totalCohomologyInt]

lemma isZero_totalCohomologyInt_of_neg
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) {n : ℤ} (hn : n < 0) :
    IsZero (totalCohomologyInt K n) := by
  simpa [totalCohomologyInt, not_le.mpr hn] using isZero_zero C

/-- The first (column-filtration) spectral sequence of a first-quadrant cohomological double
complex `K`, truncated to start on page `r₀ = 2`, with `E_2^{p, q} ≅ H_h^p(H_v^q(K))`. -/
noncomputable def doubleComplexFirstSpectralSeq
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    CohomSpectralSeq C 2 where
  page r hr := K.cochainColumnFiltrationSpectralSequence.page r (by lia)
  iso r r' pq hrr' hr := K.cochainColumnFiltrationSpectralSequence.iso r r' pq hrr' (by lia)

@[simp]
lemma doubleComplexFirstSpectralSeq_page
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (r : ℤ) (hr : 2 ≤ r) :
    (doubleComplexFirstSpectralSeq K).page r hr =
      K.cochainColumnFiltrationSpectralSequence.page r (by lia) := by
  dsimp [doubleComplexFirstSpectralSeq]

/-- The second (row-filtration) spectral sequence of a first-quadrant cohomological double
complex `K`, truncated to start on page `r₀ = 2`, with `E_2^{p, q} ≅ H_v^p(H_h^q(K))`. -/
noncomputable def doubleComplexSecondSpectralSeq
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    CohomSpectralSeq C 2 where
  page r hr := K.cochainRowFiltrationSpectralSequence.page r (by lia)
  iso r r' pq hrr' hr := K.cochainRowFiltrationSpectralSequence.iso r r' pq hrr' (by lia)

@[simp]
lemma doubleComplexSecondSpectralSeq_page
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (r : ℤ) (hr : 2 ≤ r) :
    (doubleComplexSecondSpectralSeq K).page r hr =
      K.cochainRowFiltrationSpectralSequence.page r (by lia) := by
  dsimp [doubleComplexSecondSpectralSeq]

/-- The decreasing column filtration on `totalCohomologyInt K n`. -/
noncomputable def doubleComplexFirstFiltration
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (p n : ℤ) :
    Subobject (totalCohomologyInt K n) :=
  if h : 0 ≤ n then
    Subobject.mapIsoToOrderIso
      (eqToIso (by simp [totalCohomologyInt, h]))
      (K.cochainColumnFiltrationTotalHomologyFiltration n.toNat p)
  else ⊥

/-- The decreasing row filtration on `totalCohomologyInt K n`. -/
noncomputable def doubleComplexSecondFiltration
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (p n : ℤ) :
    Subobject (totalCohomologyInt K n) :=
  if h : 0 ≤ n then
    Subobject.mapIsoToOrderIso
      (eqToIso (by simp [totalCohomologyInt, h]))
      (K.cochainRowFiltrationTotalHomologyFiltration n.toNat p)
  else ⊥

lemma isFirstQuadrant_doubleComplexFirstSpectralSeq
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    IsFirstQuadrant (doubleComplexFirstSpectralSeq K) := fun p q hpq ↦ by
  rcases hpq with hp | hq
  · exact K.isZero_cochainColumnFiltrationSpectralSequence_page_two_X_of_neg_fst p q hp
  · exact K.isZero_cochainColumnFiltrationSpectralSequence_page_two_X_of_neg_snd p q hq

lemma isFirstQuadrant_doubleComplexSecondSpectralSeq
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    IsFirstQuadrant (doubleComplexSecondSpectralSeq K) := fun p q hpq ↦ by
  rcases hpq with hp | hq
  · exact K.isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_fst p q hp
  · exact K.isZero_cochainRowFiltrationSpectralSequence_page_two_X_of_neg_snd p q hq

private lemma antitone_doubleComplexSecondFiltration
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (n : ℤ) :
    Antitone (doubleComplexSecondFiltration K · n) := fun p₁ p₂ hle ↦ by
  dsimp [doubleComplexSecondFiltration]
  split_ifs with h
  · exact (Subobject.mapIsoToOrderIso _).monotone
      (K.antitone_cochainRowFiltrationTotalHomologyFiltration n.toNat hle)
  · exact le_rfl

private lemma antitone_doubleComplexFirstFiltration
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (n : ℤ) :
    Antitone (doubleComplexFirstFiltration K · n) := fun p₁ p₂ hle ↦ by
  dsimp [doubleComplexFirstFiltration]
  split_ifs with h
  · exact (Subobject.mapIsoToOrderIso _).monotone
      (K.antitone_cochainColumnFiltrationTotalHomologyFiltration n.toNat hle)
  · exact le_rfl

private noncomputable def cokernelMapIsoSubobjectOrderIso {X Y : C} (e : X ≅ Y)
    {S T : Subobject X} (hST : S ≤ T) :
    cokernel (Subobject.ofLE S T hST) ≅
      cokernel (Subobject.ofLE (Subobject.mapIsoToOrderIso e S)
        (Subobject.mapIsoToOrderIso e T) ((Subobject.mapIsoToOrderIso e).monotone hST)) := by
  have hS : Subobject.mapIsoToOrderIso e S = Subobject.mk (S.arrow ≫ e.hom) := by
    change (Subobject.map e.hom).obj S = _
    conv_lhs => rw [← Subobject.mk_arrow S]
    exact Subobject.map_mk S.arrow e.hom
  have hT : Subobject.mapIsoToOrderIso e T = Subobject.mk (T.arrow ≫ e.hom) := by
    change (Subobject.map e.hom).obj T = _
    conv_lhs => rw [← Subobject.mk_arrow T]
    exact Subobject.map_mk T.arrow e.hom
  exact cokernel.mapIso (Subobject.ofLE S T hST) _
    (Subobject.isoOfEq _ _ hS ≪≫ Subobject.underlyingIso (S.arrow ≫ e.hom)).symm
    (Subobject.isoOfEq _ _ hT ≪≫ Subobject.underlyingIso (T.arrow ≫ e.hom)).symm
    (by
      rw [← cancel_mono (Subobject.mapIsoToOrderIso e T).arrow]
      simp only [Category.assoc, Subobject.ofLE_arrow, Iso.trans_symm, Iso.trans_hom, Iso.symm_hom,
        Subobject.isoOfEq_inv, Subobject.underlyingIso_arrow]
      rw [← Category.assoc, Subobject.ofLE_arrow])

private noncomputable def cokernelOfLEIsoOfEq {X : C} {S S' T T' : Subobject X}
    (hS : S = S') (hT : T = T') (hST : S ≤ T) (hST' : S' ≤ T') :
    cokernel (Subobject.ofLE S T hST) ≅ cokernel (Subobject.ofLE S' T' hST') :=
  cokernel.mapIso _ _ (Subobject.isoOfEq _ _ hS) (Subobject.isoOfEq _ _ hT)
    (by rw [← cancel_mono T'.arrow]; simp)

private lemma bot_eq_top_of_isZero {X : C} (hz : IsZero X) : (⊥ : Subobject X) = ⊤ :=
  (Subobject.isIso_arrow_iff_eq_top (⊥ : Subobject X)).mp (by
    have h0 : IsZero ((⊥ : Subobject X) : C) :=
      IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero
    rw [h0.eq_of_src (⊥ : Subobject X).arrow (h0.iso hz).hom]; infer_instance)

/-- Strong convergence of the second (row-filtration) spectral sequence of a first-quadrant
cohomological double complex `K` to `totalCohomologyInt K` with `doubleComplexSecondFiltration K`.
-/
noncomputable def doubleComplexSecondConverges
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    ConvergesToFiltered (doubleComplexSecondSpectralSeq K)
      (totalCohomologyInt K) (doubleComplexSecondFiltration K) where
  stabilizes := (isFirstQuadrant_doubleComplexSecondSpectralSeq K).firstQuadrantStabilizes
  antitone := antitone_doubleComplexSecondFiltration K
  bounded n := by
    by_cases hn : 0 ≤ n
    · refine ⟨0, (n.toNat : ℤ) + 1, ?_, ?_⟩
      · dsimp [doubleComplexSecondFiltration]; rw [dite_eq_left hn]
        simp [K.cochainRowFiltrationTotalHomologyFiltration_zero]
      · dsimp [doubleComplexSecondFiltration]; rw [dite_eq_left hn]
        rw [K.cochainRowFiltrationTotalHomologyFiltration_succ_self]; simp
    · refine ⟨0, 0, ?_, ?_⟩
      · dsimp [doubleComplexSecondFiltration]; rw [dite_eq_right hn]
        exact bot_eq_top_of_isZero (isZero_totalCohomologyInt_of_neg K (not_le.mp hn))
      · dsimp [doubleComplexSecondFiltration]; rw [dite_eq_right hn]
  gradedIso p q := by
    have hFQ := isFirstQuadrant_doubleComplexSecondSpectralSeq K
    match p, q with
    | Int.ofNat i, Int.ofNat j =>
      let r : ℤ := max 2 (max ((i : ℤ) + 1) ((j : ℤ) + 2))
      have hi : (i : ℤ) + 1 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
      have hj : (j : ℤ) + 2 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
      have hnn : (0 : ℤ) ≤ (i : ℤ) + (j : ℤ) := by lia
      have htoNat : ((i : ℤ) + (j : ℤ)).toNat = i + j := by omega
      have hF1 : doubleComplexSecondFiltration K ((i : ℤ) + 1) ((i : ℤ) + (j : ℤ)) =
          Subobject.mapIsoToOrderIso
            (eqToIso (by simp [totalCohomologyInt, hnn]))
            (K.cochainRowFiltrationTotalHomologyFiltration ((i : ℤ) + (j : ℤ)).toNat
              ((i : ℤ) + 1)) := by
        dsimp [doubleComplexSecondFiltration]; rw [dite_eq_left hnn]
      have hF0 : doubleComplexSecondFiltration K (i : ℤ) ((i : ℤ) + (j : ℤ)) =
          Subobject.mapIsoToOrderIso
            (eqToIso (by simp [totalCohomologyInt, hnn]))
            (K.cochainRowFiltrationTotalHomologyFiltration ((i : ℤ) + (j : ℤ)).toNat
              (i : ℤ)) := by
        dsimp [doubleComplexSecondFiltration]; rw [dite_eq_left hnn]
      have hgr_eq : gradedPiece (doubleComplexSecondFiltration K)
            (antitone_doubleComplexSecondFiltration K) (i : ℤ) ((i : ℤ) + (j : ℤ)) ≅
          cokernel (Subobject.ofLE
            (K.cochainRowFiltrationTotalHomologyFiltration (i + j) ((i : ℤ) + 1))
            (K.cochainRowFiltrationTotalHomologyFiltration (i + j) (i : ℤ))
            (K.antitone_cochainRowFiltrationTotalHomologyFiltration (i + j) (by lia))) :=
        cokernelOfLEIsoOfEq hF1 hF0 _ _ ≪≫
          (cokernelMapIsoSubobjectOrderIso
            (eqToIso (by simp [totalCohomologyInt, hnn]))
            (K.antitone_cochainRowFiltrationTotalHomologyFiltration _ (by lia))).symm ≪≫
          eqToIso (by rw [htoNat])
      exact hgr_eq ≪≫
        (K.cochainRowFiltrationSpectralSequencePageXIsoGraded r (by lia) i j (i + j) rfl
          hi hj).symm ≪≫
        firstQuadrantPageXIsoEInfty hFQ i j r le_rfl
    | Int.negSucc i, q =>
      have hp : (Int.negSucc i : ℤ) < 0 := Int.negSucc_lt_zero i
      have hz2 : IsZero (eInftyPage hFQ.firstQuadrantStabilizes (Int.negSucc i) q) :=
        hFQ.isZero_page_X (hFQ.firstQuadrantStabilizes.le_stabilizationPage _) (Or.inl hp)
      have hz1 : IsZero (gradedPiece (doubleComplexSecondFiltration K)
          (antitone_doubleComplexSecondFiltration K) (Int.negSucc i) (Int.negSucc i + q)) := by
        refine isZero_gradedPiece_of_eq _ _ _ _ ?_
        by_cases hnn : 0 ≤ (Int.negSucc i : ℤ) + q
        · dsimp [doubleComplexSecondFiltration]; simp only [dite_eq_left hnn]
          rw [K.cochainRowFiltrationTotalHomologyFiltration_of_nonpos _ _ (by lia),
            K.cochainRowFiltrationTotalHomologyFiltration_of_nonpos _ _ (by lia)]
        · dsimp [doubleComplexSecondFiltration]; simp only [dite_eq_right hnn]
      exact hz1.iso hz2
    | Int.ofNat i, Int.negSucc j =>
      have hq : (Int.negSucc j : ℤ) < 0 := Int.negSucc_lt_zero j
      have hz2 : IsZero (eInftyPage hFQ.firstQuadrantStabilizes i (Int.negSucc j)) :=
        hFQ.isZero_page_X (hFQ.firstQuadrantStabilizes.le_stabilizationPage _) (Or.inr hq)
      have hz1 : IsZero (gradedPiece (doubleComplexSecondFiltration K)
          (antitone_doubleComplexSecondFiltration K) i ((i : ℤ) + Int.negSucc j)) := by
        refine isZero_gradedPiece_of_eq _ _ _ _ ?_
        by_cases hnn : 0 ≤ (i : ℤ) + Int.negSucc j
        · dsimp [doubleComplexSecondFiltration]; simp only [dite_eq_left hnn]
          rw [K.cochainRowFiltrationTotalHomologyFiltration_of_gt _ _ (by omega),
            K.cochainRowFiltrationTotalHomologyFiltration_of_gt _ _ (by omega)]
        · dsimp [doubleComplexSecondFiltration]; simp only [dite_eq_right hnn]
      exact hz1.iso hz2

/-- Strong convergence of the first (column-filtration) spectral sequence of a first-quadrant
cohomological double complex `K` to `totalCohomologyInt K` with `doubleComplexFirstFiltration K`.
-/
noncomputable def doubleComplexFirstConverges
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    ConvergesToFiltered (doubleComplexFirstSpectralSeq K)
      (totalCohomologyInt K) (doubleComplexFirstFiltration K) where
  stabilizes := (isFirstQuadrant_doubleComplexFirstSpectralSeq K).firstQuadrantStabilizes
  antitone := antitone_doubleComplexFirstFiltration K
  bounded n := by
    by_cases hn : 0 ≤ n
    · refine ⟨0, (n.toNat : ℤ) + 1, ?_, ?_⟩
      · dsimp [doubleComplexFirstFiltration]; rw [dite_eq_left hn]
        simp [K.cochainColumnFiltrationTotalHomologyFiltration_zero]
      · dsimp [doubleComplexFirstFiltration]; rw [dite_eq_left hn]
        rw [K.cochainColumnFiltrationTotalHomologyFiltration_succ_self]; simp
    · refine ⟨0, 0, ?_, ?_⟩
      · dsimp [doubleComplexFirstFiltration]; rw [dite_eq_right hn]
        exact bot_eq_top_of_isZero (isZero_totalCohomologyInt_of_neg K (not_le.mp hn))
      · dsimp [doubleComplexFirstFiltration]; rw [dite_eq_right hn]
  gradedIso p q := by
    have hFQ := isFirstQuadrant_doubleComplexFirstSpectralSeq K
    match p, q with
    | Int.ofNat i, Int.ofNat j =>
      let r : ℤ := max 2 (max ((i : ℤ) + 1) ((j : ℤ) + 2))
      have hi : (i : ℤ) + 1 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
      have hj : (j : ℤ) + 2 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
      have hnn : (0 : ℤ) ≤ (i : ℤ) + (j : ℤ) := by lia
      have htoNat : ((i : ℤ) + (j : ℤ)).toNat = i + j := by omega
      have hF1 : doubleComplexFirstFiltration K ((i : ℤ) + 1) ((i : ℤ) + (j : ℤ)) =
          Subobject.mapIsoToOrderIso
            (eqToIso (by simp [totalCohomologyInt, hnn]))
            (K.cochainColumnFiltrationTotalHomologyFiltration ((i : ℤ) + (j : ℤ)).toNat
              ((i : ℤ) + 1)) := by
        dsimp [doubleComplexFirstFiltration]; rw [dite_eq_left hnn]
      have hF0 : doubleComplexFirstFiltration K (i : ℤ) ((i : ℤ) + (j : ℤ)) =
          Subobject.mapIsoToOrderIso
            (eqToIso (by simp [totalCohomologyInt, hnn]))
            (K.cochainColumnFiltrationTotalHomologyFiltration ((i : ℤ) + (j : ℤ)).toNat
              (i : ℤ)) := by
        dsimp [doubleComplexFirstFiltration]; rw [dite_eq_left hnn]
      have hgr_eq : gradedPiece (doubleComplexFirstFiltration K)
            (antitone_doubleComplexFirstFiltration K) (i : ℤ) ((i : ℤ) + (j : ℤ)) ≅
          cokernel (Subobject.ofLE
            (K.cochainColumnFiltrationTotalHomologyFiltration (i + j) ((i : ℤ) + 1))
            (K.cochainColumnFiltrationTotalHomologyFiltration (i + j) (i : ℤ))
            (K.antitone_cochainColumnFiltrationTotalHomologyFiltration (i + j) (by lia))) :=
        cokernelOfLEIsoOfEq hF1 hF0 _ _ ≪≫
          (cokernelMapIsoSubobjectOrderIso
            (eqToIso (by simp [totalCohomologyInt, hnn]))
            (K.antitone_cochainColumnFiltrationTotalHomologyFiltration _ (by lia))).symm ≪≫
          eqToIso (by rw [htoNat])
      exact hgr_eq ≪≫
        (K.cochainColumnFiltrationSpectralSequencePageXIsoGraded r (by lia) i j (i + j) rfl
          hi hj).symm ≪≫
        firstQuadrantPageXIsoEInfty hFQ i j r le_rfl
    | Int.negSucc i, q =>
      have hp : (Int.negSucc i : ℤ) < 0 := Int.negSucc_lt_zero i
      have hz2 : IsZero (eInftyPage hFQ.firstQuadrantStabilizes (Int.negSucc i) q) :=
        hFQ.isZero_page_X (hFQ.firstQuadrantStabilizes.le_stabilizationPage _) (Or.inl hp)
      have hz1 : IsZero (gradedPiece (doubleComplexFirstFiltration K)
          (antitone_doubleComplexFirstFiltration K) (Int.negSucc i) (Int.negSucc i + q)) := by
        refine isZero_gradedPiece_of_eq _ _ _ _ ?_
        by_cases hnn : 0 ≤ (Int.negSucc i : ℤ) + q
        · dsimp [doubleComplexFirstFiltration]; simp only [dite_eq_left hnn]
          rw [K.cochainColumnFiltrationTotalHomologyFiltration_of_nonpos _ _ (by lia),
            K.cochainColumnFiltrationTotalHomologyFiltration_of_nonpos _ _ (by lia)]
        · dsimp [doubleComplexFirstFiltration]; simp only [dite_eq_right hnn]
      exact hz1.iso hz2
    | Int.ofNat i, Int.negSucc j =>
      have hq : (Int.negSucc j : ℤ) < 0 := Int.negSucc_lt_zero j
      have hz2 : IsZero (eInftyPage hFQ.firstQuadrantStabilizes i (Int.negSucc j)) :=
        hFQ.isZero_page_X (hFQ.firstQuadrantStabilizes.le_stabilizationPage _) (Or.inr hq)
      have hz1 : IsZero (gradedPiece (doubleComplexFirstFiltration K)
          (antitone_doubleComplexFirstFiltration K) i ((i : ℤ) + Int.negSucc j)) := by
        refine isZero_gradedPiece_of_eq _ _ _ _ ?_
        by_cases hnn : 0 ≤ (i : ℤ) + Int.negSucc j
        · dsimp [doubleComplexFirstFiltration]; simp only [dite_eq_left hnn]
          rw [K.cochainColumnFiltrationTotalHomologyFiltration_of_gt _ _ (by omega),
            K.cochainColumnFiltrationTotalHomologyFiltration_of_gt _ _ (by omega)]
        · dsimp [doubleComplexFirstFiltration]; simp only [dite_eq_right hnn]
      exact hz1.iso hz2

/-- **First and second spectral sequences of a first-quadrant cohomological double complex**:
for any `K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)` in an abelian category
`C`, there are two first-quadrant cohomological spectral sequences converging to `H^{p+q}(Tot K)`
whose `E_2`-pages are `I_2^{p, q} ≅ H_h^p(H_v^q(K))` and `II_2^{p, q} ≅ H_v^p(H_h^q(K))`. -/
theorem doubleComplex_firstSecond_e2
    (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    Nonempty (ConvergesToFiltered (doubleComplexFirstSpectralSeq K)
        (totalCohomologyInt K) (doubleComplexFirstFiltration K)) ∧
      IsFirstQuadrant (doubleComplexFirstSpectralSeq K) ∧
      (∀ p q : ℕ, Nonempty (((doubleComplexFirstSpectralSeq K).page 2 le_rfl).X (p, q) ≅
        (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) q).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K).homology p)) ∧
      Nonempty (ConvergesToFiltered (doubleComplexSecondSpectralSeq K)
        (totalCohomologyInt K) (doubleComplexSecondFiltration K)) ∧
      IsFirstQuadrant (doubleComplexSecondSpectralSeq K) ∧
      (∀ p q : ℕ, Nonempty (((doubleComplexSecondSpectralSeq K).page 2 le_rfl).X (p, q) ≅
        (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) q).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K.flip).homology p)) :=
  ⟨⟨doubleComplexFirstConverges K⟩,
   isFirstQuadrant_doubleComplexFirstSpectralSeq K,
   fun p q ↦ ⟨K.cochainColumnFiltrationSpectralSequenceSecondPageXIso p q⟩,
   ⟨doubleComplexSecondConverges K⟩,
   isFirstQuadrant_doubleComplexSecondSpectralSeq K,
   fun p q ↦ ⟨K.cochainRowFiltrationSpectralSequenceSecondPageXIso p q⟩⟩

end DoubleComplexSpectralSequences

/-! ### 2. Cartan–Eilenberg injective resolutions -/

section CartanEilenberg

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The `p`-th coboundary object `B^p(K) = im(d^{p-1} : K^{p-1} ⟶ K^p)` of a nonnegatively graded
cochain complex `K : CochainComplex C ℕ` (`B^0 = 0`, `B^{p+1} = image(K.toCycles p (p+1))`). -/
@[expose] noncomputable def coboundariesObj (K : CochainComplex C ℕ) : ℕ → C
  | 0 => 0
  | p + 1 => image (K.toCycles p (p + 1))

@[simp]
lemma coboundariesObj_zero (K : CochainComplex C ℕ) : coboundariesObj K 0 = 0 := rfl

@[simp]
lemma coboundariesObj_succ (K : CochainComplex C ℕ) (p : ℕ) :
    coboundariesObj K (p + 1) = image (K.toCycles p (p + 1)) := rfl

/-- The canonical monomorphism `B^p(K) ⟶ Z^p(K)` into the `p`-th cocycles of `K`. -/
@[expose] noncomputable def coboundariesToCycles (K : CochainComplex C ℕ) :
    (p : ℕ) → coboundariesObj K p ⟶ K.cycles p
  | 0 => 0
  | p + 1 => image.ι (K.toCycles p (p + 1))

@[simp]
lemma coboundariesToCycles_zero (K : CochainComplex C ℕ) :
    coboundariesToCycles K 0 = 0 := rfl

@[simp]
lemma coboundariesToCycles_succ (K : CochainComplex C ℕ) (p : ℕ) :
    coboundariesToCycles K (p + 1) = image.ι (K.toCycles p (p + 1)) := rfl

instance mono_coboundariesToCycles (K : CochainComplex C ℕ) :
    ∀ p : ℕ, Mono (coboundariesToCycles K p)
  | 0 => ⟨fun _ _ _ ↦ (isZero_zero C).eq_of_tgt _ _⟩
  | p + 1 => inferInstanceAs (Mono (image.ι (K.toCycles p (p + 1))))

/-- The canonical epimorphism `K^p ⟶ B^{p+1}(K)` factoring `d^p : K^p ⟶ Z^{p+1}(K)`. -/
@[expose] noncomputable def XToCoboundariesSucc (K : CochainComplex C ℕ) (p : ℕ) :
    K.X p ⟶ coboundariesObj K (p + 1) :=
  factorThruImage (K.toCycles p (p + 1))

instance epi_XToCoboundariesSucc (K : CochainComplex C ℕ) (p : ℕ) :
    Epi (XToCoboundariesSucc K p) :=
  inferInstanceAs (Epi (factorThruImage (K.toCycles p (p + 1))))

@[reassoc]
lemma XToCoboundariesSucc_comp_coboundariesToCycles (K : CochainComplex C ℕ) (p : ℕ) :
    XToCoboundariesSucc K p ≫ coboundariesToCycles K (p + 1) = K.toCycles p (p + 1) :=
  image.fac (K.toCycles p (p + 1))

@[reassoc]
lemma XToCoboundariesSucc_comp_coboundariesToCycles_comp_iCycles
    (K : CochainComplex C ℕ) (p : ℕ) :
    XToCoboundariesSucc K p ≫ coboundariesToCycles K (p + 1) ≫ K.iCycles (p + 1) =
      K.d p (p + 1) := by
  rw [← Category.assoc, XToCoboundariesSucc_comp_coboundariesToCycles, K.toCycles_i]

@[reassoc (attr := simp)]
lemma coboundariesToCycles_comp_homologyPi (K : CochainComplex C ℕ) (p : ℕ) :
    coboundariesToCycles K p ≫ K.homologyπ p = 0 := by
  cases p with
  | zero => rw [coboundariesToCycles_zero, zero_comp]
  | succ p =>
    rw [← cancel_epi (XToCoboundariesSucc K p), ← Category.assoc,
      XToCoboundariesSucc_comp_coboundariesToCycles, K.toCycles_comp_homologyπ, comp_zero]

@[reassoc (attr := simp)]
lemma iCycles_comp_XToCoboundariesSucc (K : CochainComplex C ℕ) (p : ℕ) :
    K.iCycles p ≫ XToCoboundariesSucc K p = 0 := by
  rw [← cancel_mono (coboundariesToCycles K (p + 1)), ← cancel_mono (K.iCycles (p + 1)),
    Category.assoc, Category.assoc, XToCoboundariesSucc_comp_coboundariesToCycles_comp_iCycles,
    K.iCycles_d, zero_comp, zero_comp]

/-- The canonical short exact sequence `0 ⟶ B^p(K) ⟶ Z^p(K) ⟶ H^p(K) ⟶ 0`. -/
noncomputable abbrev coboundariesCyclesHomologyShortComplex
    (K : CochainComplex C ℕ) (p : ℕ) : ShortComplex C :=
  ShortComplex.mk (coboundariesToCycles K p) (K.homologyπ p)
    (coboundariesToCycles_comp_homologyPi K p)

lemma shortExact_coboundariesCyclesHomology (K : CochainComplex C ℕ) (p : ℕ) :
    (coboundariesCyclesHomologyShortComplex K p).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  cases p with
  | zero =>
    have : IsIso (K.homologyπ 0) := inferInstance
    refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ (K.homologyπ 0)
      (coboundariesToCycles_comp_homologyPi K 0)
      (fun {Z'} f _ ↦ inv (K.homologyπ 0) ≫ f)
      (fun {Z'} f _ ↦ by simp)
      (fun {Z'} f _ m hm ↦ by rw [← cancel_epi (K.homologyπ 0)]; simpa using hm))
  | succ p =>
    let hcok := K.homologyIsCokernel p (p + 1) (by simp)
    refine ShortComplex.exact_of_g_is_cokernel _
      (CokernelCofork.IsColimit.ofπ (K.homologyπ (p + 1))
        (coboundariesToCycles_comp_homologyPi K (p + 1))
        (fun {Z'} f hf ↦ hcok.desc (CokernelCofork.ofπ f (by
          rw [← XToCoboundariesSucc_comp_coboundariesToCycles, Category.assoc, hf, comp_zero])))
        (fun {Z'} f hf ↦ hcok.fac _ WalkingParallelPair.one)
        (fun {Z'} f hf m hm ↦ by
          rw [← cancel_epi (K.homologyπ (p + 1))]
          exact (show K.homologyπ (p + 1) ≫ m = f from hm).trans
            (hcok.fac (CokernelCofork.ofπ f _) WalkingParallelPair.one).symm))

/-- The canonical short exact sequence `0 ⟶ Z^p(K) ⟶ K^p ⟶ B^{p+1}(K) ⟶ 0`. -/
noncomputable abbrev cyclesXCoboundariesShortComplex (K : CochainComplex C ℕ) (p : ℕ) :
    ShortComplex C :=
  ShortComplex.mk (K.iCycles p) (XToCoboundariesSucc K p)
    (iCycles_comp_XToCoboundariesSucc K p)

lemma shortExact_cyclesXCoboundaries (K : CochainComplex C ℕ) (p : ℕ) :
    (cyclesXCoboundariesShortComplex K p).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  let hker := K.cyclesIsKernel p (p + 1) (by simp)
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι (K.iCycles p)
    (iCycles_comp_XToCoboundariesSucc K p)
    (fun {W'} f hf ↦ hker.lift (KernelFork.ofι f (by
      rw [← XToCoboundariesSucc_comp_coboundariesToCycles_comp_iCycles, ← Category.assoc,
        hf, zero_comp])))
    (fun {W'} f hf ↦ hker.fac _ WalkingParallelPair.zero)
    (fun {W'} f hf m hm ↦ by
      rw [← cancel_mono (K.iCycles p)]
      exact (show m ≫ K.iCycles p = f from hm).trans
        (hker.fac (KernelFork.ofι f _) WalkingParallelPair.zero).symm))

/-- A **Cartan–Eilenberg injective resolution** of a nonnegatively graded cochain complex
`K : CochainComplex C ℕ` consists of a first-quadrant cohomological bicomplex `I^{p, q}` of
injective objects together with injective resolutions `I_B^p`, `I_Z^p`, `I_H^p` of `B^p(K)`,
`Z^p(K)`, and `H^p(K)` (with `I_B^0 = 0` since `B^0(K) = 0`) such that:
1. each column `I^{p, •}` is an injective resolution of `K^p`,
2. the sequences `0 ⟶ I_B^p ⟶ I_Z^p ⟶ I_H^p ⟶ 0` and `0 ⟶ I_Z^p ⟶ I^{p,•} ⟶ I_B^{p+1} ⟶ 0`
   are short exact (hence degreewise split) lifting the canonical short exact sequences of `K`, and
3. the horizontal differential `I^{p, •} ⟶ I^{p+1, •}` factors as
   `I^{p, •} ↠ I_B^{p+1} ↪ I_Z^{p+1} ↪ I^{p+1, •}`. -/
structure CartanEilenbergResolution (K : CochainComplex C ℕ) where
  /-- The underlying first-quadrant cohomological double complex `I^{p, q}`. -/
  bicomplex : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)
  /-- Every entry `I^{p, q}` is injective. -/
  injective (p q : ℕ) : Injective ((bicomplex.X p).X q)
  /-- Each column `I^{p, •}` is an injective resolution of `K^p`. -/
  colRes (p : ℕ) : InjectiveResolution (K.X p)
  /-- Identification of column `p` of `bicomplex` with `(colRes p).cocomplex`. -/
  colIso (p : ℕ) : bicomplex.X p ≅ (colRes p).cocomplex
  /-- Compatibility of the horizontal differential with `K.d p (p + 1)` on augmentations. -/
  aug_comm (p : ℕ) :
    (colRes p).ι.f 0 ≫ (colIso p).inv.f 0 ≫ (bicomplex.d p (p + 1)).f 0 ≫
        (colIso (p + 1)).hom.f 0 =
      K.d p (p + 1) ≫ (colRes (p + 1)).ι.f 0
  /-- Injective resolution of the `p`-th coboundaries `B^p(K)`. -/
  coboundaryRes (p : ℕ) : InjectiveResolution (coboundariesObj K p)
  /-- The resolution of `B^0(K) = 0` is identically zero in every vertical degree. -/
  isZero_coboundaryRes_zero (q : ℕ) : IsZero ((coboundaryRes 0).cocomplex.X q)
  /-- Injective resolution of the `p`-th cocycles `Z^p(K)`. -/
  cycleRes (p : ℕ) : InjectiveResolution (K.cycles p)
  /-- Injective resolution of the `p`-th cohomology `H^p(K)`. -/
  homologyRes (p : ℕ) : InjectiveResolution (K.homology p)
  /-- Horseshoe resolution of `0 ⟶ B^p(K) ⟶ Z^p(K) ⟶ H^p(K) ⟶ 0`. -/
  bhHorseshoe (p : ℕ) :
    PaperLib.CategoryTheory.InjectiveResolution.Horseshoe
      (shortExact_coboundariesCyclesHomology K p) (coboundaryRes p) (homologyRes p)
  /-- Identification of the middle resolution of `bhHorseshoe p` with `cycleRes p`. -/
  cycleResIso (p : ℕ) : (bhHorseshoe p).middle.cocomplex ≅ (cycleRes p).cocomplex
  /-- Horseshoe resolution of `0 ⟶ Z^p(K) ⟶ K^p ⟶ B^{p+1}(K) ⟶ 0`. -/
  zbHorseshoe (p : ℕ) :
    PaperLib.CategoryTheory.InjectiveResolution.Horseshoe
      (shortExact_cyclesXCoboundaries K p) (cycleRes p) (coboundaryRes (p + 1))
  /-- Identification of the middle resolution of `zbHorseshoe p` with `colRes p`. -/
  colResIso (p : ℕ) : (zbHorseshoe p).middle.cocomplex ≅ (colRes p).cocomplex
  /-- Horizontal differential factorization `I^{p, •} ↠ I_B^{p+1} ↪ I_Z^{p+1} ↪ I^{p+1, •}`. -/
  d_horiz_eq (p : ℕ) :
    bicomplex.d p (p + 1) =
      (colIso p).hom ≫ (colResIso p).inv ≫ (zbHorseshoe p).g ≫
        (bhHorseshoe (p + 1)).f ≫ (cycleResIso (p + 1)).hom ≫
        (zbHorseshoe (p + 1)).f ≫ (colResIso (p + 1)).hom ≫ (colIso (p + 1)).inv

/-- Construct a Cartan–Eilenberg injective resolution of any nonnegatively graded cochain complex
`K : CochainComplex C ℕ` in an abelian category with enough injectives by applying
`PaperLib.CategoryTheory.InjectiveResolution.horseshoe` twice in each degree. -/
noncomputable def cartanEilenbergResolutionOfEnoughInjectives [EnoughInjectives C]
    (K : CochainComplex C ℕ) : CartanEilenbergResolution K := by
  let I_B : ∀ p : ℕ, InjectiveResolution (coboundariesObj K p) := fun p ↦
    match p with
    | 0 => InjectiveResolution.self (0 : C)
    | p + 1 => InjectiveResolution.of (coboundariesObj K (p + 1))
  have hIB0 : ∀ q : ℕ, IsZero ((I_B 0).cocomplex.X q) := fun q ↦ by
    cases q with
    | zero => exact isZero_zero C
    | succ q => exact isZero_zero C
  let I_H : ∀ p : ℕ, InjectiveResolution (K.homology p) :=
    fun p ↦ InjectiveResolution.of (K.homology p)
  let hBH : ∀ p : ℕ,
      PaperLib.CategoryTheory.InjectiveResolution.Horseshoe
        (shortExact_coboundariesCyclesHomology K p) (I_B p) (I_H p) := fun p ↦
    PaperLib.CategoryTheory.InjectiveResolution.horseshoe
      (shortExact_coboundariesCyclesHomology K p) (I_B p) (I_H p)
  let I_Z : ∀ p : ℕ, InjectiveResolution (K.cycles p) := fun p ↦ (hBH p).middle
  let hZB : ∀ p : ℕ,
      PaperLib.CategoryTheory.InjectiveResolution.Horseshoe
        (shortExact_cyclesXCoboundaries K p) (I_Z p) (I_B (p + 1)) := fun p ↦
    PaperLib.CategoryTheory.InjectiveResolution.horseshoe
      (shortExact_cyclesXCoboundaries K p) (I_Z p) (I_B (p + 1))
  let I_K : ∀ p : ℕ, InjectiveResolution (K.X p) := fun p ↦ (hZB p).middle
  let dh : ∀ p : ℕ, (I_K p).cocomplex ⟶ (I_K (p + 1)).cocomplex :=
    fun p ↦ (hZB p).g ≫ (hBH (p + 1)).f ≫ (hZB (p + 1)).f
  have hdh_sq : ∀ p : ℕ, dh p ≫ dh (p + 1) = 0 := fun p ↦ by
    dsimp [dh]
    rw [Category.assoc, Category.assoc, reassoc_of% (hZB (p + 1)).f_comp_g, zero_comp, comp_zero,
      comp_zero]
  let bicomplex : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    { X := fun p ↦ (I_K p).cocomplex
      d := fun i j ↦ if h : i + 1 = j then dh i ≫ eqToHom (by rw [h]) else 0
      shape := fun i j h ↦ dite_eq_right (by simpa [ComplexShape.up_Rel] using h)
      d_comp_d' := fun i j k hij hjk ↦ by
        simp only [ComplexShape.up_Rel] at hij hjk
        rw [dite_eq_left hij, dite_eq_left hjk]; subst hij; subst hjk
        simp [hdh_sq] }
  exact
    { bicomplex := bicomplex
      injective := fun p q ↦ (I_K p).injective q
      colRes := I_K
      colIso := fun p ↦ Iso.refl _
      aug_comm := fun p ↦ by
        change (I_K p).ι.f 0 ≫ 𝟙 _ ≫
            ((if h : p + 1 = p + 1 then dh p ≫ eqToHom (by rw [h]) else 0)).f 0 ≫ 𝟙 _ =
          K.d p (p + 1) ≫ (I_K (p + 1)).ι.f 0
        rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id, Category.id_comp, Category.comp_id]
        let ιK : ∀ r, K.X r ⟶ (I_K r).cocomplex.X 0 := fun r ↦ (I_K r).ι.f 0
        let ιB : coboundariesObj K (p + 1) ⟶ (I_B (p + 1)).cocomplex.X 0 := (I_B (p + 1)).ι.f 0
        let ιZ : K.cycles (p + 1) ⟶ (I_Z (p + 1)).cocomplex.X 0 := (I_Z (p + 1)).ι.f 0
        change ιK p ≫ (hZB p).g.f 0 ≫ (hBH (p + 1)).f.f 0 ≫ (hZB (p + 1)).f.f 0 =
          K.d p (p + 1) ≫ ιK (p + 1)
        have h1 : ιK p ≫ (hZB p).g.f 0 = XToCoboundariesSucc K p ≫ ιB :=
          ((hZB p).comm_g_zero).symm
        have h2 : ιB ≫ (hBH (p + 1)).f.f 0 = coboundariesToCycles K (p + 1) ≫ ιZ :=
          ((hBH (p + 1)).comm_f_zero).symm
        have h3 : ιZ ≫ (hZB (p + 1)).f.f 0 = K.iCycles (p + 1) ≫ ιK (p + 1) :=
          ((hZB (p + 1)).comm_f_zero).symm
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ιB, h2, Category.assoc, h3,
          ← Category.assoc, ← Category.assoc, Category.assoc (XToCoboundariesSucc K p),
          XToCoboundariesSucc_comp_coboundariesToCycles_comp_iCycles]
      coboundaryRes := I_B
      isZero_coboundaryRes_zero := hIB0
      cycleRes := I_Z
      homologyRes := I_H
      bhHorseshoe := hBH
      cycleResIso := fun p ↦ Iso.refl _
      zbHorseshoe := hZB
      colResIso := fun p ↦ Iso.refl _
      d_horiz_eq := fun p ↦ by
        change (if h : p + 1 = p + 1 then dh p ≫ eqToHom (by rw [h]) else 0) =
          𝟙 _ ≫ 𝟙 _ ≫ (hZB p).g ≫ (hBH (p + 1)).f ≫ 𝟙 _ ≫ (hZB (p + 1)).f ≫ 𝟙 _ ≫ 𝟙 _
        rw [dite_eq_left rfl, eqToHom_refl]; simp [dh] }

/-- **Existence of Cartan–Eilenberg resolutions**: in any abelian category with enough injectives,
every nonnegatively graded cochain complex `K : CochainComplex C ℕ` admits a Cartan–Eilenberg
injective resolution. -/
theorem cartanEilenberg_exists_of_enoughInjectives [EnoughInjectives C]
    (K : CochainComplex C ℕ) : Nonempty (CartanEilenbergResolution K) :=
  ⟨cartanEilenbergResolutionOfEnoughInjectives K⟩

end CartanEilenberg

/-! ### 3. Horizontal cohomology of `G(I)` for a Cartan–Eilenberg resolution and hypercohomology -/

section Hypercohomology

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Apply an additive functor `G : C ⥤ D` entrywise to a cohomological double complex `I`. -/
noncomputable abbrev mapBicomplex (G : C ⥤ D) [G.Additive]
    (I : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((G.mapHomologicalComplex (ComplexShape.up ℕ)).mapHomologicalComplex (ComplexShape.up ℕ)).obj I

/-- For any Cartan–Eilenberg resolution `I` of `K` and any additive functor `G : C ⥤ D`,
the `p`-th horizontal cohomology complex of `G(I)` is canonically isomorphic to `G(I_H^p)`. -/
noncomputable def CartanEilenbergResolution.mapRowHomologyIso {K : CochainComplex C ℕ}
    (I : CartanEilenbergResolution K) (G : C ⥤ D) [G.Additive] (p : ℕ) :
    (((HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) p).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (mapBicomplex G I.bicomplex).flip) ≅
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj (I.homologyRes p).cocomplex := by
  let Gm := G.mapHomologicalComplex (ComplexShape.up ℕ)
  let GI : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    mapBicomplex G I.bicomplex
  -- Step 1: Set up the degreewise split short exact sequences for row `q` of `G(I)`.
  have hBH_se : ∀ k q : ℕ,
      (((I.bhHorseshoe k).shortComplex.map Gm).map (HomologicalComplex.eval D _ q)).ShortExact :=
    fun k q ↦ ((I.bhHorseshoe k).splitMapAdditive G q).shortExact
  have hZB_se : ∀ k q : ℕ,
      (((I.zbHorseshoe k).shortComplex.map Gm).map (HomologicalComplex.eval D _ q)).ShortExact :=
    fun k q ↦ ((I.zbHorseshoe k).splitMapAdditive G q).shortExact
  let iZ : ∀ k q : ℕ, G.obj ((I.cycleRes k).cocomplex.X q) ⟶ (GI.flip.X q).X k := fun k q ↦
    G.map (((I.zbHorseshoe k).f ≫ (I.colResIso k).hom ≫ (I.colIso k).inv).f q)
  have hmono_iZ : ∀ k q : ℕ, Mono (iZ k q) := fun k q ↦ by
    change Mono (G.map ((I.zbHorseshoe k).f.f q ≫ ((I.colResIso k).hom ≫ (I.colIso k).inv).f q))
    rw [G.map_comp]
    have : Mono (G.map ((I.zbHorseshoe k).f.f q)) := (hZB_se k q).mono_f
    have : IsIso (G.map (((I.colResIso k).hom ≫ (I.colIso k).inv).f q)) := G.map_isIso _
    infer_instance
  let pB : ∀ k q : ℕ, (GI.flip.X q).X k ⟶ G.obj ((I.coboundaryRes (k + 1)).cocomplex.X q) :=
    fun k q ↦ G.map (((I.colIso k).hom ≫ (I.colResIso k).inv ≫ (I.zbHorseshoe k).g).f q)
  have hepi_pB : ∀ k q : ℕ, Epi (pB k q) := fun k q ↦ by
    change Epi (G.map ((I.colIso k).hom.f q ≫ (I.colResIso k).inv.f q ≫ (I.zbHorseshoe k).g.f q))
    rw [← Category.assoc, G.map_comp]
    have : IsIso (G.map ((I.colIso k).hom.f q ≫ (I.colResIso k).inv.f q)) := by
      change IsIso (G.map (((I.colIso k).hom ≫ (I.colResIso k).inv).f q))
      exact G.map_isIso _
    have : Epi (G.map ((I.zbHorseshoe k).g.f q)) := (hZB_se k q).epi_g
    infer_instance
  let iBH : ∀ k q : ℕ, G.obj ((I.coboundaryRes k).cocomplex.X q) ⟶
      G.obj ((I.cycleRes k).cocomplex.X q) := fun k q ↦
    G.map (((I.bhHorseshoe k).f ≫ (I.cycleResIso k).hom).f q)
  have hmono_iBH : ∀ k q : ℕ, Mono (iBH k q) := fun k q ↦ by
    have h : iBH k q = G.map ((I.bhHorseshoe k).f.f q) ≫ G.map ((I.cycleResIso k).hom.f q) := by
      change G.map ((I.bhHorseshoe k).f.f q ≫ (I.cycleResIso k).hom.f q) = _
      rw [G.map_comp]
    rw [h]
    have : Mono (G.map ((I.bhHorseshoe k).f.f q)) := (hBH_se k q).mono_f
    have : IsIso (G.map ((I.cycleResIso k).hom.f q)) := G.map_isIso _
    infer_instance
  let pH : ∀ k q : ℕ, G.obj ((I.cycleRes k).cocomplex.X q) ⟶
      G.obj ((I.homologyRes k).cocomplex.X q) := fun k q ↦
    G.map (((I.cycleResIso k).inv ≫ (I.bhHorseshoe k).g).f q)
  have hepi_pH : ∀ k q : ℕ, Epi (pH k q) := fun k q ↦ by
    have h : pH k q = G.map ((I.cycleResIso k).inv.f q) ≫ G.map ((I.bhHorseshoe k).g.f q) := by
      change G.map ((I.cycleResIso k).inv.f q ≫ (I.bhHorseshoe k).g.f q) = _
      rw [G.map_comp]
    rw [h]
    have : Epi (G.map ((I.bhHorseshoe k).g.f q)) := (hBH_se k q).epi_g
    have : IsIso (G.map ((I.cycleResIso k).inv.f q)) := G.map_isIso _
    infer_instance
  have hd_fac : ∀ k q : ℕ, (GI.flip.X q).d k (k + 1) = pB k q ≫ iBH (k + 1) q ≫ iZ (k + 1) q := by
    intro k q
    let a := (I.colIso k).hom ≫ (I.colResIso k).inv ≫ (I.zbHorseshoe k).g
    let b := (I.bhHorseshoe (k + 1)).f ≫ (I.cycleResIso (k + 1)).hom
    let c := (I.zbHorseshoe (k + 1)).f ≫ (I.colResIso (k + 1)).hom ≫ (I.colIso (k + 1)).inv
    have h : I.bicomplex.d k (k + 1) = a ≫ b ≫ c := by
      simpa only [a, b, c, Category.assoc] using I.d_horiz_eq k
    change G.map ((I.bicomplex.d k (k + 1)).f q) = G.map (a.f q) ≫ G.map (b.f q) ≫ G.map (c.f q)
    rw [h, show (a ≫ b ≫ c).f q = a.f q ≫ b.f q ≫ c.f q from rfl, G.map_comp, G.map_comp]
  have hiZ_pB : ∀ k q : ℕ, iZ k q ≫ pB k q = 0 := fun k q ↦ by
    have h : ((I.zbHorseshoe k).f ≫ (I.colResIso k).hom ≫ (I.colIso k).inv) ≫
        ((I.colIso k).hom ≫ (I.colResIso k).inv ≫ (I.zbHorseshoe k).g) = 0 := by
      simp [(I.zbHorseshoe k).f_comp_g]
    change G.map (((I.zbHorseshoe k).f ≫ (I.colResIso k).hom ≫ (I.colIso k).inv).f q) ≫
        G.map (((I.colIso k).hom ≫ (I.colResIso k).inv ≫ (I.zbHorseshoe k).g).f q) = 0
    rw [← G.map_comp, ← HomologicalComplex.comp_f, h, HomologicalComplex.zero_f, G.map_zero]
  have hiBH_pH : ∀ k q : ℕ, iBH k q ≫ pH k q = 0 := fun k q ↦ by
    have h : ((I.bhHorseshoe k).f ≫ (I.cycleResIso k).hom) ≫
        ((I.cycleResIso k).inv ≫ (I.bhHorseshoe k).g) = 0 := by
      simp [(I.bhHorseshoe k).f_comp_g]
    change G.map (((I.bhHorseshoe k).f ≫ (I.cycleResIso k).hom).f q) ≫
        G.map (((I.cycleResIso k).inv ≫ (I.bhHorseshoe k).g).f q) = 0
    rw [← G.map_comp, ← HomologicalComplex.comp_f, h, HomologicalComplex.zero_f, G.map_zero]
  have hse_ZB' : ∀ k q : ℕ, (ShortComplex.mk (iZ k q) (pB k q) (hiZ_pB k q)).ShortExact := by
    intro k q
    let e : ShortComplex.mk (iZ k q) (pB k q) (hiZ_pB k q) ≅
        ((I.zbHorseshoe k).shortComplex.map Gm).map (HomologicalComplex.eval D _ q) :=
      ShortComplex.isoMk (Iso.refl _)
        (G.mapIso ((HomologicalComplex.eval C (ComplexShape.up ℕ) q).mapIso
          ((I.colIso k) ≪≫ (I.colResIso k).symm))) (Iso.refl _)
        (by
          change 𝟙 _ ≫ G.map ((I.zbHorseshoe k).f.f q) =
            G.map (((I.zbHorseshoe k).f ≫ (I.colResIso k).hom ≫ (I.colIso k).inv).f q) ≫
              G.map (((I.colIso k).hom ≫ (I.colResIso k).inv).f q)
          have h : (I.zbHorseshoe k).f =
              ((I.zbHorseshoe k).f ≫ (I.colResIso k).hom ≫ (I.colIso k).inv) ≫
                ((I.colIso k).hom ≫ (I.colResIso k).inv) := by simp
          rw [Category.id_comp, ← G.map_comp, ← HomologicalComplex.comp_f]
          exact congrArg (fun φ ↦ G.map (φ.f q)) h)
        (by
          change G.map (((I.colIso k).hom ≫ (I.colResIso k).inv).f q) ≫
              G.map ((I.zbHorseshoe k).g.f q) =
            G.map (((I.colIso k).hom ≫ (I.colResIso k).inv ≫ (I.zbHorseshoe k).g).f q) ≫ 𝟙 _
          have h : ((I.colIso k).hom ≫ (I.colResIso k).inv) ≫ (I.zbHorseshoe k).g =
              (I.colIso k).hom ≫ (I.colResIso k).inv ≫ (I.zbHorseshoe k).g := Category.assoc _ _ _
          rw [Category.comp_id, ← G.map_comp, ← HomologicalComplex.comp_f]
          exact congrArg (fun φ ↦ G.map (φ.f q)) h)
    exact ShortComplex.shortExact_of_iso e.symm (hZB_se k q)
  have hse_BH' : ∀ k q : ℕ, (ShortComplex.mk (iBH k q) (pH k q) (hiBH_pH k q)).ShortExact := by
    intro k q
    let e : ShortComplex.mk (iBH k q) (pH k q) (hiBH_pH k q) ≅
        ((I.bhHorseshoe k).shortComplex.map Gm).map (HomologicalComplex.eval D _ q) :=
      ShortComplex.isoMk (Iso.refl _)
        (G.mapIso ((HomologicalComplex.eval C (ComplexShape.up ℕ) q).mapIso
          (I.cycleResIso k).symm)) (Iso.refl _)
        (by
          change 𝟙 _ ≫ G.map ((I.bhHorseshoe k).f.f q) =
            G.map (((I.bhHorseshoe k).f ≫ (I.cycleResIso k).hom).f q) ≫
              G.map ((I.cycleResIso k).inv.f q)
          have h : (I.bhHorseshoe k).f =
              ((I.bhHorseshoe k).f ≫ (I.cycleResIso k).hom) ≫ (I.cycleResIso k).inv := by simp
          rw [Category.id_comp, ← G.map_comp, ← HomologicalComplex.comp_f]
          exact congrArg (fun φ ↦ G.map (φ.f q)) h)
        (by
          change G.map ((I.cycleResIso k).inv.f q) ≫ G.map ((I.bhHorseshoe k).g.f q) =
            G.map (((I.cycleResIso k).inv ≫ (I.bhHorseshoe k).g).f q) ≫ 𝟙 _
          rw [Category.comp_id, ← G.map_comp, ← HomologicalComplex.comp_f])
    exact ShortComplex.shortExact_of_iso e.symm (hBH_se k q)
  -- Step 2: Identify `G(I_Z^{p,q})` with the `p`-cocycles of row `q` of `G(I)`.
  have hiZ_d : ∀ q : ℕ, iZ p q ≫ (GI.flip.X q).d p (p + 1) = 0 := fun q ↦ by
    rw [hd_fac, reassoc_of% (hiZ_pB p q), zero_comp]
  let zIso : ∀ q : ℕ, G.obj ((I.cycleRes p).cocomplex.X q) ≅ (GI.flip.X q).cycles p := fun q ↦
    let hker_Z : IsLimit (KernelFork.ofι (iZ p q) (hiZ_d q)) :=
      KernelFork.IsLimit.ofι (iZ p q) (hiZ_d q)
        (fun {W'} f hf ↦ (hse_ZB' p q).fIsKernel.lift (KernelFork.ofι f (by
          change f ≫ pB p q = 0
          have : Mono (iBH (p + 1) q) := hmono_iBH (p + 1) q
          have : Mono (iZ (p + 1) q) := hmono_iZ (p + 1) q
          rw [← cancel_mono (iBH (p + 1) q), ← cancel_mono (iZ (p + 1) q), zero_comp, zero_comp,
            Category.assoc, Category.assoc, ← hd_fac]
          exact hf)))
        (fun {W'} f hf ↦ (hse_ZB' p q).fIsKernel.fac _ WalkingParallelPair.zero)
        (fun {W'} f hf m hm ↦ by
          have : Mono (iZ p q) := hmono_iZ p q
          rw [← cancel_mono (iZ p q)]
          refine (show m ≫ iZ p q = f from hm).trans ?_
          exact ((hse_ZB' p q).fIsKernel.fac (KernelFork.ofι f _) WalkingParallelPair.zero).symm)
    IsLimit.conePointUniqueUpToIso hker_Z ((GI.flip.X q).cyclesIsKernel p (p + 1) (by simp))
  have hzIso_hom_iCycles : ∀ q : ℕ, (zIso q).hom ≫ (GI.flip.X q).iCycles p = iZ p q := fun q ↦
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  -- Step 3: Identify the `p`-th cohomology of row `q` of `G(I)` with `G(I_H^{p,q})`.
  have hcomp_zero : ∀ q : ℕ,
      (GI.flip.X q).toCycles ((ComplexShape.up ℕ).prev p) p ≫ (zIso q).inv ≫ pH p q = 0 := by
    intro q
    cases p with
    | zero =>
      have hprev : (ComplexShape.up ℕ).prev 0 = 0 := by simp
      have ht : (GI.flip.X q).toCycles ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
        (GI.flip.X q).toCycles_eq_zero (by rw [hprev]; simp)
      rw [ht, zero_comp]
    | succ p' =>
      have hprev : (ComplexShape.up ℕ).prev (p' + 1) = p' := by simp
      rw [hprev]
      have hto : (GI.flip.X q).toCycles p' (p' + 1) ≫ (zIso q).inv =
          pB p' q ≫ iBH (p' + 1) q := by
        have : Mono (iZ (p' + 1) q) := hmono_iZ (p' + 1) q
        rw [← cancel_mono (iZ (p' + 1) q), Category.assoc,
          show (zIso q).inv ≫ iZ (p' + 1) q = (GI.flip.X q).iCycles (p' + 1) by
            rw [← hzIso_hom_iCycles, Iso.inv_hom_id_assoc],
          HomologicalComplex.toCycles_i, hd_fac, Category.assoc]
      rw [← Category.assoc, hto, Category.assoc, hiBH_pH (p' + 1) q, comp_zero]
  let hcok_H : ∀ q : ℕ,
      IsColimit (CokernelCofork.ofπ ((zIso q).inv ≫ pH p q) (hcomp_zero q)) := fun q ↦
    CokernelCofork.IsColimit.ofπ ((zIso q).inv ≫ pH p q) (hcomp_zero q)
      (fun {Z'} f hf ↦ (hse_BH' p q).gIsCokernel.desc (CokernelCofork.ofπ ((zIso q).hom ≫ f) (by
        change iBH p q ≫ (zIso q).hom ≫ f = 0
        cases p with
        | zero =>
          have hz0 : IsZero (G.obj ((I.coboundaryRes 0).cocomplex.X q)) :=
            G.map_isZero (I.isZero_coboundaryRes_zero q)
          exact hz0.eq_of_src _ _
        | succ p' =>
          have : Epi (pB p' q) := hepi_pB p' q
          have hto : pB p' q ≫ iBH (p' + 1) q ≫ (zIso q).hom =
              (GI.flip.X q).toCycles p' (p' + 1) := by
            rw [← cancel_mono ((GI.flip.X q).iCycles (p' + 1)), Category.assoc, Category.assoc,
              hzIso_hom_iCycles, HomologicalComplex.toCycles_i, hd_fac]
          rw [← cancel_epi (pB p' q), comp_zero, reassoc_of% hto]
          have hprev : (ComplexShape.up ℕ).prev (p' + 1) = p' := by simp
          rw [hprev] at hf
          exact hf)))
      (fun {Z'} f hf ↦ by
        rw [Category.assoc]
        exact (congrArg ((zIso q).inv ≫ ·)
          ((hse_BH' p q).gIsCokernel.fac _ WalkingParallelPair.one)).trans
          (Iso.inv_hom_id_assoc _ _))
      (fun {Z'} f hf m hm ↦ by
        have : Epi (pH p q) := hepi_pH p q
        rw [← cancel_epi (pH p q), ← cancel_epi (zIso q).inv]
        refine (by simpa [Category.assoc] using hm : (zIso q).inv ≫ pH p q ≫ m = f).trans ?_
        symm
        exact (congrArg ((zIso q).inv ≫ ·)
          ((hse_BH' p q).gIsCokernel.fac _ WalkingParallelPair.one)).trans
          (Iso.inv_hom_id_assoc _ _))
  let hIso : ∀ q : ℕ, (GI.flip.X q).homology p ≅ G.obj ((I.homologyRes p).cocomplex.X q) := fun q ↦
    IsColimit.coconePointUniqueUpToIso
      ((GI.flip.X q).homologyIsCokernel ((ComplexShape.up ℕ).prev p) p rfl) (hcok_H q)
  have hπ_hIso_hom : ∀ q : ℕ,
      (GI.flip.X q).homologyπ p ≫ (hIso q).hom = (zIso q).inv ≫ pH p q := fun q ↦
    IsColimit.comp_coconePointUniqueUpToIso_hom
      ((GI.flip.X q).homologyIsCokernel ((ComplexShape.up ℕ).prev p) p rfl) (hcok_H q)
      WalkingParallelPair.one
  -- Step 4: Verify naturality of `zIso q` and `hIso q` with respect to vertical differentials.
  have hzIso_nat : ∀ q q' : ℕ,
      (zIso q).hom ≫ HomologicalComplex.cyclesMap (GI.flip.d q q') p =
        G.map ((I.cycleRes p).cocomplex.d q q') ≫ (zIso q').hom := fun q q' ↦ by
    rw [← cancel_mono ((GI.flip.X q').iCycles p), Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i, hzIso_hom_iCycles, reassoc_of% (hzIso_hom_iCycles q)]
    dsimp only [iZ]
    change G.map (((I.zbHorseshoe p).f ≫ (I.colResIso p).hom ≫ (I.colIso p).inv).f q) ≫
        G.map ((I.bicomplex.X p).d q q') =
      G.map ((I.cycleRes p).cocomplex.d q q') ≫
        G.map (((I.zbHorseshoe p).f ≫ (I.colResIso p).hom ≫ (I.colIso p).inv).f q')
    rw [← G.map_comp, ← G.map_comp, HomologicalComplex.Hom.comm]
  have hhIso_nat : ∀ q q' : ℕ,
      HomologicalComplex.homologyMap (GI.flip.d q q') p ≫ (hIso q').hom =
        (hIso q).hom ≫ G.map ((I.homologyRes p).cocomplex.d q q') := fun q q' ↦ by
    rw [← cancel_epi ((GI.flip.X q).homologyπ p), ← Category.assoc,
      HomologicalComplex.homologyπ_naturality, Category.assoc, hπ_hIso_hom,
      reassoc_of% (hπ_hIso_hom q)]
    rw [← cancel_epi (zIso q).hom, ← Category.assoc, ← Category.assoc,
      Iso.hom_inv_id_assoc, hzIso_nat]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    dsimp only [pH]
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map
      (HomologicalComplex.Hom.comm ((I.cycleResIso p).inv ≫ (I.bhHorseshoe p).g) q q').symm
  exact HomologicalComplex.Hom.isoOfComponents hIso fun q q' _ ↦ (hhIso_nat q q').symm

/-- For a Cartan–Eilenberg resolution `I` of `K` and an additive functor `G : C ⥤ D`
(where `C` has injective resolutions), the second spectral sequence of `G(I)` has `E_2`-page
`II_2^{p, q} ≅ (R^p G)(H^q(K))`. -/
noncomputable def CartanEilenbergResolution.hypercohomologySecondE2Iso [HasInjectiveResolutions C]
    {K : CochainComplex C ℕ} (I : CartanEilenbergResolution K) (G : C ⥤ D) [G.Additive]
    (p q : ℕ) :
    ((doubleComplexSecondSpectralSeq (mapBicomplex G I.bicomplex)).page 2 le_rfl).X (p, q) ≅
      (G.rightDerived p).obj (K.homology q) :=
  (mapBicomplex G I.bicomplex).cochainRowFiltrationSpectralSequenceSecondPageXIso p q ≪≫
    HomologicalComplex.homologyMapIso (I.mapRowHomologyIso G q) p ≪≫
    ((I.homologyRes q).isoRightDerivedObj G p).symm

/-- For a Cartan–Eilenberg resolution `I` of `K` and an additive functor `G : C ⥤ D`
(where `C` has injective resolutions), the first spectral sequence of `G(I)` has `E_2`-page
`I_2^{p, q} ≅ H^p((R^q G)(K^•))`. -/
noncomputable def CartanEilenbergResolution.hypercohomologyFirstE2Iso [HasInjectiveResolutions C]
    {K : CochainComplex C ℕ} (I : CartanEilenbergResolution K) (G : C ⥤ D) [G.Additive]
    (p q : ℕ) :
    ((doubleComplexFirstSpectralSeq (mapBicomplex G I.bicomplex)).page 2 le_rfl).X (p, q) ≅
      ((G.rightDerived q).mapHomologicalComplex (ComplexShape.up ℕ) |>.obj K).homology p := by
  let Hq := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) q
  let Gm := G.mapHomologicalComplex (ComplexShape.up ℕ)
  let e : (Hq.mapHomologicalComplex (ComplexShape.up ℕ)).obj (mapBicomplex G I.bicomplex) ≅
      ((G.rightDerived q).mapHomologicalComplex (ComplexShape.up ℕ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ Hq.mapIso (Gm.mapIso (I.colIso k)) ≪≫ ((I.colRes k).isoRightDerivedObj G q).symm)
      (fun k k' hkk' ↦ by
        simp only [ComplexShape.up_Rel] at hkk'; subst hkk'
        change (Hq.map (Gm.map (I.colIso k).hom) ≫ ((I.colRes k).isoRightDerivedObj G q).inv) ≫
            (G.rightDerived q).map (K.d k (k + 1)) =
          Hq.map (Gm.map (I.bicomplex.d k (k + 1))) ≫
            (Hq.map (Gm.map (I.colIso (k + 1)).hom) ≫
              ((I.colRes (k + 1)).isoRightDerivedObj G q).inv)
        have hcomm := ((I.colRes k).isoRightDerivedObj_hom_naturality (K.d k (k + 1))
          (I.colRes (k + 1))
          ((I.colIso k).inv ≫ I.bicomplex.d k (k + 1) ≫ (I.colIso (k + 1)).hom)
          (by simpa [Category.assoc] using I.aug_comm k) G q).symm
        change ((I.colRes k).isoRightDerivedObj G q).hom ≫
            Hq.map (Gm.map ((I.colIso k).inv ≫ I.bicomplex.d k (k + 1) ≫ (I.colIso (k + 1)).hom)) =
          (G.rightDerived q).map (K.d k (k + 1)) ≫
            ((I.colRes (k + 1)).isoRightDerivedObj G q).hom at hcomm
        have hcomm' : Hq.map (Gm.map ((I.colIso k).inv ≫ I.bicomplex.d k (k + 1) ≫
            (I.colIso (k + 1)).hom)) =
          ((I.colRes k).isoRightDerivedObj G q).inv ≫ (G.rightDerived q).map (K.d k (k + 1)) ≫
            ((I.colRes (k + 1)).isoRightDerivedObj G q).hom := by
          rw [Iso.eq_inv_comp]; exact hcomm
        symm
        rw [← Category.assoc, ← Hq.map_comp, ← Gm.map_comp, Iso.comp_inv_eq]
        calc Hq.map (Gm.map (I.bicomplex.d k (k + 1) ≫ (I.colIso (k + 1)).hom))
            = Hq.map (Gm.map ((I.colIso k).hom ≫ (I.colIso k).inv ≫
                I.bicomplex.d k (k + 1) ≫ (I.colIso (k + 1)).hom)) := by
              rw [Iso.hom_inv_id_assoc]
          _ = Hq.map (Gm.map (I.colIso k).hom) ≫
              Hq.map (Gm.map ((I.colIso k).inv ≫ I.bicomplex.d k (k + 1) ≫
                (I.colIso (k + 1)).hom)) := by
              rw [Gm.map_comp, Hq.map_comp]
          _ = Hq.map (Gm.map (I.colIso k).hom) ≫
              ((I.colRes k).isoRightDerivedObj G q).inv ≫
              (G.rightDerived q).map (K.d k (k + 1)) ≫
              ((I.colRes (k + 1)).isoRightDerivedObj G q).hom := by
              rw [hcomm']
          _ = _ := by simp only [Category.assoc])
  exact (mapBicomplex G I.bicomplex).cochainColumnFiltrationSpectralSequenceSecondPageXIso p q ≪≫
    HomologicalComplex.homologyMapIso e p

/-- **Two hypercohomology spectral sequences**: for any cochain complex `K : CochainComplex C ℕ`
with a Cartan–Eilenberg resolution `I` and any additive functor `G : C ⥤ D`, both spectral
sequences of `G(I)` converge to the hypercohomology `H^{p+q}(Tot(G(I)))` with
`I_2^{p, q} ≅ H^p((R^q G)(K^•))` and `II_2^{p, q} ≅ (R^p G)(H^q(K))`. -/
theorem hypercohomology_firstSecond_converges [HasInjectiveResolutions C]
    {K : CochainComplex C ℕ} (I : CartanEilenbergResolution K) (G : C ⥤ D) [G.Additive] :
    Nonempty (ConvergesToFiltered (doubleComplexFirstSpectralSeq (mapBicomplex G I.bicomplex))
        (totalCohomologyInt (mapBicomplex G I.bicomplex))
        (doubleComplexFirstFiltration (mapBicomplex G I.bicomplex))) ∧
      IsFirstQuadrant (doubleComplexFirstSpectralSeq (mapBicomplex G I.bicomplex)) ∧
      (∀ p q : ℕ, Nonempty (((doubleComplexFirstSpectralSeq (mapBicomplex G I.bicomplex)).page 2
        le_rfl).X (p, q) ≅
        (((G.rightDerived q).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology p)) ∧
      Nonempty (ConvergesToFiltered (doubleComplexSecondSpectralSeq (mapBicomplex G I.bicomplex))
        (totalCohomologyInt (mapBicomplex G I.bicomplex))
        (doubleComplexSecondFiltration (mapBicomplex G I.bicomplex))) ∧
      IsFirstQuadrant (doubleComplexSecondSpectralSeq (mapBicomplex G I.bicomplex)) ∧
      (∀ p q : ℕ, Nonempty (((doubleComplexSecondSpectralSeq (mapBicomplex G I.bicomplex)).page 2
        le_rfl).X (p, q) ≅ (G.rightDerived p).obj (K.homology q))) :=
  ⟨⟨doubleComplexFirstConverges (mapBicomplex G I.bicomplex)⟩,
   isFirstQuadrant_doubleComplexFirstSpectralSeq (mapBicomplex G I.bicomplex),
   fun p q ↦ ⟨I.hypercohomologyFirstE2Iso G p q⟩,
   ⟨doubleComplexSecondConverges (mapBicomplex G I.bicomplex)⟩,
   isFirstQuadrant_doubleComplexSecondSpectralSeq (mapBicomplex G I.bicomplex),
   fun p q ↦ ⟨I.hypercohomologySecondE2Iso G p q⟩⟩

end Hypercohomology

/-! ### 4. Grothendieck composite-functor spectral sequence and five-term exact sequence -/

section GrothendieckComposite

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]

/-- The abutment of the Grothendieck spectral sequence for `G ∘ F` at `A : C`, extended to `ℤ`
(equal to `R^n(G ∘ F)(A)` for `n ≥ 0` and `0` for `n < 0`). -/
noncomputable def compositeRightDerivedInt [HasInjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] (A : C) (n : ℤ) : E :=
  if 0 ≤ n then ((F ⋙ G).rightDerived n.toNat).obj A else 0

@[simp]
lemma compositeRightDerivedInt_natCast [HasInjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] (A : C) (n : ℕ) :
    compositeRightDerivedInt F G A (n : ℤ) = ((F ⋙ G).rightDerived n).obj A := by
  simp [compositeRightDerivedInt]

private noncomputable def grothendieckAbutmentIso [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (hacyc : ∀ X : C, Injective X → PaperLib.CategoryTheory.Functor.isRightAcyclic G (F.obj X))
    (A : C) (I : InjectiveResolution A)
    (CE : CartanEilenbergResolution ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex))
    (n : ℕ) :
    ((mapBicomplex G CE.bicomplex).total (ComplexShape.up ℕ)).homology n ≅
      ((F ⋙ G).rightDerived n).obj A := by
  -- Step 1: In the first spectral sequence of `G(CE)`, `I_2^{p, q} ≅ H^p((R^q G)(F(I^•)))`.
  -- Since `I^k` is injective, `F(I^k)` is `G`-acyclic, so `(R^q G)(F(I^k)) = 0` for `q ≠ 0`.
  have hrow0 : ∀ p q : ℕ, q ≠ 0 →
      IsZero (((mapBicomplex G CE.bicomplex).cochainColumnFiltrationSpectralSequence.page 2).X
        (p, q)) := fun p q hq ↦ by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    refine IsZero.of_iso ?_ (CE.hypercohomologyFirstE2Iso G p (q' + 1))
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ (hacyc (I.cocomplex.X p) (I.injective p) q')
  -- Step 2: Single-row collapse on `q = 0` yields `H^n(Tot(G(CE))) ≅ H^n((R^0 G)(F(I^•)))`.
  have hcol0 : ((mapBicomplex G CE.bicomplex).total (ComplexShape.up ℕ)).homology n ≅
      (((G.rightDerived 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).homology n :=
    ((mapBicomplex G CE.bicomplex).cochainColumnFiltrationSingleColumnTotalHomologyIso 0 hrow0 n) ≪≫
      CE.hypercohomologyFirstE2Iso G n 0
  -- Step 3: Since `G` preserves finite limits (left exact), `R^0 G ≅ G`, so
  -- `H^n((R^0 G)(F(I^•))) ≅ H^n((G ∘ F)(I^•)) ≅ R^n(G ∘ F)(A)`.
  have hR0 : (((G.rightDerived 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) ≅
      ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ G.rightDerivedZeroIsoSelf.app (F.obj (I.cocomplex.X k)))
      (fun k k' _ ↦ (G.rightDerivedZeroIsoSelf.hom.naturality (F.map (I.cocomplex.d k k'))).symm)
  exact hcol0 ≪≫ HomologicalComplex.homologyMapIso hR0 n ≪≫
    (I.isoRightDerivedObj (F ⋙ G) n).symm

/-- Transport a `ConvergesToFiltered` along a degreewise isomorphism of abutments `e : H₁ n ≅ H₂ n`.
-/
private noncomputable def convergesToFilteredOfAbutmentIso {r₀ : ℤ} {E_ss : CohomSpectralSeq E r₀}
    {H₁ H₂ : ℤ → E} {F₁ : ℤ → ∀ n : ℤ, Subobject (H₁ n)}
    (hconv : ConvergesToFiltered E_ss H₁ F₁) (e : ∀ n : ℤ, H₁ n ≅ H₂ n) :
    ConvergesToFiltered E_ss H₂ (fun p n ↦ Subobject.mapIsoToOrderIso (e n) (F₁ p n)) where
  stabilizes := hconv.stabilizes
  antitone n := (Subobject.mapIsoToOrderIso (e n)).monotone.comp_antitone (hconv.antitone n)
  bounded n := by
    obtain ⟨a, b, ha, hb⟩ := hconv.bounded n
    exact ⟨a, b, by simp [ha], by simp [hb]⟩
  gradedIso p q :=
    (cokernelMapIsoSubobjectOrderIso (e (p + q))
      (hconv.antitone (p + q) (Int.le_add_one le_rfl))).symm ≪≫ hconv.gradedIso p q

/-- **Grothendieck composite-functor spectral sequence**: let `F : C ⥤ D` and `G : D ⥤ E` be
additive functors between abelian categories where `C` and `D` have enough injectives, `G` is
left exact (`PreservesFiniteLimits G`), and `F` sends injective objects to `G`-acyclic objects.
Then for every `A : C` there exists a first-quadrant cohomological spectral sequence `E_r^{p, q}`
converging to `R^{p+q}(G ∘ F)(A)` (with bounded decreasing filtration `filt`) whose `E_2`-page is
`E_2^{p, q} ≅ (R^p G)((R^q F)(A))`. -/
theorem grothendieck_compositeFunctor_converges [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (hacyc : ∀ X : C, Injective X → PaperLib.CategoryTheory.Functor.isRightAcyclic G (F.obj X))
    (A : C) :
    ∃ (E_ss : CohomSpectralSeq E 2)
      (filt : ℤ → ∀ n : ℤ, Subobject (compositeRightDerivedInt F G A n)),
      IsFirstQuadrant E_ss ∧
        Nonempty (ConvergesToFiltered E_ss (compositeRightDerivedInt F G A) filt) ∧
        ∀ p q : ℕ, Nonempty ((E_ss.page 2 le_rfl).X (p, q) ≅
          (G.rightDerived p).obj ((F.rightDerived q).obj A)) := by
  let I : InjectiveResolution A := InjectiveResolution.of A
  let FI : CochainComplex D ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let CE : CartanEilenbergResolution FI := cartanEilenbergResolutionOfEnoughInjectives FI
  let G_CE := mapBicomplex G CE.bicomplex
  let E_ss : CohomSpectralSeq E 2 := doubleComplexSecondSpectralSeq G_CE
  let abutIso : ∀ n : ℤ, totalCohomologyInt G_CE n ≅ compositeRightDerivedInt F G A n := fun n ↦ by
    by_cases hn : 0 ≤ n
    · exact eqToIso (by simp [totalCohomologyInt, G_CE, hn]) ≪≫
        grothendieckAbutmentIso F G hacyc A I CE n.toNat ≪≫
        eqToIso (by simp [compositeRightDerivedInt, hn])
    · exact eqToIso (by simp [totalCohomologyInt, compositeRightDerivedInt, hn])
  let hconv := convergesToFilteredOfAbutmentIso (doubleComplexSecondConverges G_CE) abutIso
  refine ⟨E_ss, fun p n ↦ Subobject.mapIsoToOrderIso (abutIso n)
    (doubleComplexSecondFiltration G_CE p n),
    isFirstQuadrant_doubleComplexSecondSpectralSeq G_CE, ⟨hconv⟩, fun p q ↦ ?_⟩
  exact ⟨CE.hypercohomologySecondE2Iso G p q ≪≫
    (G.rightDerived p).mapIso (I.isoRightDerivedObj F q).symm⟩

/-- **Grothendieck five-term exact sequence**: applying `lowDegree_fiveTerm_exact` to the
Grothendieck spectral sequence gives the exact sequence
`0 ⟶ (R^1 G)(F(A)) ⟶ R^1(G ∘ F)(A) ⟶ G((R^1 F)(A)) ⟶ (R^2 G)(F(A)) ⟶ R^2(G ∘ F)(A)`
when `F` and `G` are left exact and `F` sends injectives to `G`-acyclic objects. -/
theorem grothendieck_fiveTerm_exact [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (hacyc : ∀ X : C, Injective X → PaperLib.CategoryTheory.Functor.isRightAcyclic G (F.obj X))
    (A : C) :
    ∃ (e10 : (G.rightDerived 1).obj (F.obj A) ⟶ ((F ⋙ G).rightDerived 1).obj A)
      (e01 : ((F ⋙ G).rightDerived 1).obj A ⟶ G.obj ((F.rightDerived 1).obj A))
      (d2 : G.obj ((F.rightDerived 1).obj A) ⟶ (G.rightDerived 2).obj (F.obj A))
      (e20 : (G.rightDerived 2).obj (F.obj A) ⟶ ((F ⋙ G).rightDerived 2).obj A),
      Mono e10 ∧
        (∃ w₁ : e10 ≫ e01 = 0, (ShortComplex.mk e10 e01 w₁).Exact) ∧
        (∃ w₂ : e01 ≫ d2 = 0, (ShortComplex.mk e01 d2 w₂).Exact) ∧
        (∃ w₃ : d2 ≫ e20 = 0, (ShortComplex.mk d2 e20 w₃).Exact) := by
  obtain ⟨E_ss, filt, hFQ, ⟨hconv⟩, hE2⟩ := grothendieck_compositeFunctor_converges F G hacyc A
  obtain ⟨hmono, ⟨w₁, hex₁⟩, ⟨w₂, hex₂⟩, ⟨w₃, hex₃⟩⟩ := lowDegree_fiveTerm_exact hconv hFQ
  -- Transport along the identifications of the five terms:
  obtain ⟨iso10⟩ := hE2 1 0
  obtain ⟨iso01⟩ := hE2 0 1
  obtain ⟨iso20⟩ := hE2 2 0
  let i10 : (G.rightDerived 1).obj (F.obj A) ≅ (E_ss.page 2 le_rfl).X (1, 0) :=
    (G.rightDerived 1).mapIso (F.rightDerivedZeroIsoSelf.app A).symm ≪≫ iso10.symm
  let iH1 : ((F ⋙ G).rightDerived 1).obj A ≅ compositeRightDerivedInt F G A 1 :=
    eqToIso (compositeRightDerivedInt_natCast F G A 1).symm
  let i01 : G.obj ((F.rightDerived 1).obj A) ≅ (E_ss.page 2 le_rfl).X (0, 1) :=
    (G.rightDerivedZeroIsoSelf.app ((F.rightDerived 1).obj A)).symm ≪≫ iso01.symm
  let i20 : (G.rightDerived 2).obj (F.obj A) ≅ (E_ss.page 2 le_rfl).X (2, 0) :=
    (G.rightDerived 2).mapIso (F.rightDerivedZeroIsoSelf.app A).symm ≪≫ iso20.symm
  let iH2 : ((F ⋙ G).rightDerived 2).obj A ≅ compositeRightDerivedInt F G A 2 :=
    eqToIso (compositeRightDerivedInt_natCast F G A 2).symm
  let e10 := i10.hom ≫ edgeHomBase hconv hFQ 1 ≫ iH1.inv
  let e01 := iH1.hom ≫ edgeHomFiber hconv hFQ 1 ≫ i01.inv
  let d2 := i01.hom ≫ (E_ss.page 2 le_rfl).d (0, 1) (2, 0) ≫ i20.inv
  let e20 := i20.hom ≫ edgeHomBase hconv hFQ 2 ≫ iH2.inv
  refine ⟨e10, e01, d2, e20, by dsimp [e10]; infer_instance, ?_, ?_, ?_⟩
  · have hw₁' : e10 ≫ e01 = 0 := by
      dsimp [e10, e01]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% w₁, zero_comp, comp_zero]
    refine ⟨hw₁', (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk i10 iH1 i01
      (by simp [e10]) (by simp [e01]))).mpr hex₁⟩
  · have hw₂' : e01 ≫ d2 = 0 := by
      dsimp [e01, d2]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% w₂, zero_comp, comp_zero]
    refine ⟨hw₂', (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk iH1 i01 i20
      (by simp [e01]) (by simp [d2]))).mpr hex₂⟩
  · have hw₃' : d2 ≫ e20 = 0 := by
      dsimp [d2, e20]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% w₃, zero_comp, comp_zero]
    refine ⟨hw₃', (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk i01 i20 iH2
      (by simp [d2]) (by simp [e20]))).mpr hex₃⟩

end GrothendieckComposite

/-! ### 5. Non-degenerate witnesses -/

section Witnesses

/-- Concrete non-degenerate witness for the Grothendieck composite-functor spectral sequence on
`F = G = 𝟭 (ModuleCat.{0} ℚ)` at `A = ModuleCat.of ℚ ℚ`: the `E_2^{0, 0}` term is canonically
isomorphic to `ModuleCat.of ℚ ℚ` (hence nonzero) and the spectral sequence converges to
`R^{p+q}(G ∘ F)(A)`. -/
theorem exists_nontrivial_grothendieck_compositeFunctor :
    ∃ (E_ss : CohomSpectralSeq (ModuleCat.{0} ℚ) 2)
      (filt : ℤ → ∀ n : ℤ, Subobject (compositeRightDerivedInt (𝟭 (ModuleCat.{0} ℚ))
        (𝟭 (ModuleCat.{0} ℚ)) (ModuleCat.of ℚ ℚ) n)),
      IsFirstQuadrant E_ss ∧
        Nonempty (ConvergesToFiltered E_ss
          (compositeRightDerivedInt (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ))
            (ModuleCat.of ℚ ℚ)) filt) ∧
        Nonempty ((E_ss.page 2 le_rfl).X (0, 0) ≅ ModuleCat.of ℚ ℚ) := by
  have hacyc : ∀ X : ModuleCat.{0} ℚ, Injective X →
      PaperLib.CategoryTheory.Functor.isRightAcyclic
        (𝟭 (ModuleCat.{0} ℚ)) ((𝟭 (ModuleCat.{0} ℚ)).obj X) :=
    fun X _ ↦ PaperLib.CategoryTheory.Functor.isRightAcyclic_of_injective (𝟭 (ModuleCat.{0} ℚ)) X
  obtain ⟨E_ss, filt, hFQ, hconv, hE2⟩ := grothendieck_compositeFunctor_converges
    (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ)) hacyc (ModuleCat.of ℚ ℚ)
  obtain ⟨e00⟩ := hE2 0 0
  refine ⟨E_ss, filt, hFQ, hconv, ⟨e00 ≪≫
    (𝟭 (ModuleCat.{0} ℚ)).rightDerivedZeroIsoSelf.app _ ≪≫
    (𝟭 (ModuleCat.{0} ℚ)).rightDerivedZeroIsoSelf.app _⟩⟩

end Witnesses

end PaperLib.CategoryTheory.GrothendieckSpectral
