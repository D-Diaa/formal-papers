module

public import TauCeti.KnotTheory.Khovanov.Resolution.Skein
public import PaperLib.KnotTheory.Khovanov.MirrorDuality

import PaperLib.KnotTheory.Khovanov.Skein
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Homology.Cube.Dual.Basic
import TauCeti.Algebra.Homology.Cube.Dual.Complex
import TauCeti.Algebra.Homology.Cube.MappingCone
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.KnotTheory.Khovanov.Rank
import TauCeti.KnotTheory.Khovanov.Resolution.EulerCharacteristic
import TauCeti.KnotTheory.Khovanov.Resolution.Mirror

/-!
# Khovanov Resolution Cone, Skein Long Exact Sequence, and Mirror Duality Bridge

This module unifies the hypercube face splitting at a crossing, the unnormalized Khovanov bracket
skein long exact sequence, mirror-duality reversal of the resolution mapping cone, and field-level
mirror duality compatibility with the skein exact sequence, all proved under standard Lean axioms.

## Main declarations

All public declarations live in `namespace KnotTheory.KhovanovSkeinMirrorInterop`:

1. **Hypercube splitting and degreewise biproduct**:
   - `resolveCrossingVertexEquiv`, `resolveCrossingCubeVertexEquiv`,
     `resolveCrossingCubeFaceZeroIso`, `resolveCrossingCubeFaceOneIso`,
     `resolveCrossingCube_hypercubeSplit`.
   - `khovanovBracketDegreeXBiprodIso`, `finrank_khovanovBracket_X_skein`.
2. **Unnormalized bracket skein long exact sequence**:
   - `bracketSkeinInr`, `bracketSkeinProj`, `bracketSkeinConnecting`,
     `bracketSkeinInr_comp_proj`, `bracketSkeinProj_comp_connecting`,
     `bracketSkeinConnecting_comp_inr`.
   - `exact_bracketSkein_at_D`, `exact_bracketSkein_at_A`, `exact_bracketSkein_at_B`,
     `skeinTriangle_longExactCohomology`, `finrank_khovanovBracket_homology_le_add_skein`.
3. **Mirror-dual mapping cone reversal**:
   - `mirror_resolveCrossing_faceSwap_true`, `mirror_resolveCrossing_faceSwap_false`.
   - `mirrorBracketLinearHomComplexIso`, `mirrorBracketYonedaRegradeIso`,
     `mirrorDualMappingConeReversalIso`, `mirrorDual_mappingCone_reversalIso`.
   - `mirrorDualMappingConeFaceDualIsoZero`, `mirrorDualMappingConeFaceDualIsoOne`.
4. **Regrade-inverse comparison, field mirror duality, and dual skein exactness**:
   - `regradeInverseRestrictionIso`, `regradeInverseRestrictionIso_eq_eqToIso`,
     `regradeInverseRestrictionIso_naturality`.
   - `regradeInverseKhovanovDualFieldIso`, `regradeInverseKhovanovDualFieldIso_hom_apply`,
     `regradeInverse_khovanovDual_fieldIso`, `finrank_regradeInverseKhovanovDualFieldIso`.
   - `dualShortComplex`, `dualShortComplexExactOfField`, `isPlanar_of_eq_resolve`,
     `isPlanar_mirror_of_eq_resolve`, `mirrorSkeinDualInr`, `mirrorSkeinDualProj`,
     `mirrorSkeinDualInr_comp_proj`, `mirrorSkein_dualExact_at_D`,
     `mirrorSkein_finrank_le_add_dual`.
   - `nontrivial_bracketSkein_kink_rat`, `nontrivial_mirrorDual_positiveKink_rat`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex HomologicalComplex Finset PiTensorProduct DualNumber
open TauCeti

namespace KnotTheory.KhovanovSkeinMirrorInterop

universe u v

/-! ### 1. Hypercube splitting and degreewise biproduct -/

section HypercubeSplit

/-- Partition equivalence `Bool × Finset (Fin n) ≃ Finset (Fin (n + 1))` splitting the vertices of
the `(n + 1)`-cube into the `0`-smoothing face (`true`) and the `1`-smoothing face (`false`) at
crossing `c`. -/
def resolveCrossingVertexEquiv {n : ℕ} (c : Fin (n + 1)) :
    Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun p := PDCode.resolveCrossingVertex c p.1 p.2
  invFun T := (!decide (c ∈ T), T.preimage c.succAbove c.succAbove_right_injective.injOn)
  left_inv := by
    rintro ⟨t, S⟩
    cases t
    · refine Prod.ext (by simp) ?_
      ext a
      simp [Fin.succAbove_ne]
    · refine Prod.ext (by simp) ?_
      ext a
      simp
  right_inv T := by
    by_cases hc : c ∈ T
    · simp only [hc, decide_true, Bool.not_true, PDCode.resolveCrossingVertex_false]
      ext x
      obtain rfl | ⟨a, rfl⟩ := c.eq_self_or_eq_succAbove x <;> simp [hc, Fin.succAbove_ne]
    · simp only [hc, decide_false, Bool.not_false, PDCode.resolveCrossingVertex_true]
      ext x
      obtain rfl | ⟨a, rfl⟩ := c.eq_self_or_eq_succAbove x <;> simp [hc]

/-- Evaluating `resolveCrossingVertexEquiv` on `(t, S)` yields `PDCode.resolveCrossingVertex`. -/
theorem resolveCrossingVertexEquiv_apply {n : ℕ} (c : Fin (n + 1)) (t : Bool) (S : Finset (Fin n)) :
    resolveCrossingVertexEquiv c (t, S) = PDCode.resolveCrossingVertex c t S := (rfl)

/-- On the `0`-smoothing face (`true`), `resolveCrossingVertexEquiv` embeds `S` via `c.succAbove`.
-/
@[simp]
theorem resolveCrossingVertexEquiv_true {n : ℕ} (c : Fin (n + 1)) (S : Finset (Fin n)) :
    resolveCrossingVertexEquiv c (true, S) = S.map c.succAboveEmb :=
  (resolveCrossingVertexEquiv_apply c true S).trans (PDCode.resolveCrossingVertex_true c S)

/-- On the `1`-smoothing face (`false`), `resolveCrossingVertexEquiv` embeds `S` via `c.succAbove`
and inserts `c`. -/
@[simp]
theorem resolveCrossingVertexEquiv_false {n : ℕ} (c : Fin (n + 1)) (S : Finset (Fin n)) :
    resolveCrossingVertexEquiv c (false, S) = insert c (S.map c.succAboveEmb) :=
  (resolveCrossingVertexEquiv_apply c false S).trans (PDCode.resolveCrossingVertex_false c S)

/-- Cardinality of a vertex under `resolveCrossingVertexEquiv`. -/
@[simp]
theorem card_resolveCrossingVertexEquiv {n : ℕ} (c : Fin (n + 1)) (p : Bool × Finset (Fin n)) :
    #(resolveCrossingVertexEquiv c p) = #p.2 + bif p.1 then 0 else 1 := by
  rw [resolveCrossingVertexEquiv_apply, PDCode.card_resolveCrossingVertex]

/-- The smoothing state of a vertex under `resolveCrossingVertexEquiv` inserts `p.1` at `c`. -/
@[simp]
theorem cubeState_resolveCrossingVertexEquiv {n : ℕ} (c : Fin (n + 1)) (p : Bool × Finset (Fin n)) :
    PDCode.cubeState (resolveCrossingVertexEquiv c p) = c.insertNth p.1 (PDCode.cubeState p.2) := by
  rw [resolveCrossingVertexEquiv_apply, PDCode.cubeState_resolveCrossingVertex]

variable {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)) (hD : D.IsPlanar)
  (R : Type u) [CommRing R]

/-- Vertex-module equivalence transporting a vertex of `(D.resolveCrossing c t).resolutionCube` to
the graded circle-tensor piece of `D` at `resolveCrossingVertex c t S`, combining
`resolveCrossingCubeIso` with `resolutionCubeVertexEquiv`. -/
def resolveCrossingCubeVertexEquiv (t : Bool) (hDt : (D.resolveCrossing c t).IsPlanar)
    {j j' : ℤ} (hj : j' + (bif t then 0 else 1) = j) (S : Finset (Fin n)) :
    ((D.resolveCrossing c t).resolutionCube hDt R j').obj S ≃ₗ[R]
      (Khovanov.circleQuantumGrading R
        (D.ResolvedCircle (PDCode.cubeState (PDCode.resolveCrossingVertex c t S)))).piece
        (j - #(PDCode.resolveCrossingVertex c t S)) :=
  ((D.resolveCrossingCubeIso c t hD hDt R hj).app S).toLinearEquiv ≪≫ₗ
    D.resolutionCubeVertexEquiv hD R j (PDCode.resolveCrossingVertex c t S)

/-- Evaluating `resolveCrossingCubeVertexEquiv` in the ambient circle tensor agrees with
reindexing along `resolveCrossingCubeCircleEquiv`. -/
@[simp]
theorem coe_resolveCrossingCubeVertexEquiv (t : Bool) (hDt : (D.resolveCrossing c t).IsPlanar)
    {j j' : ℤ} (hj : j' + (bif t then 0 else 1) = j) (S : Finset (Fin n))
    (x : ((D.resolveCrossing c t).resolutionCube hDt R j').obj S) :
    (resolveCrossingCubeVertexEquiv D c hD R t hDt hj S x).1 =
      PiTensorProduct.reindex R (fun _ ↦ R[ε]) (D.resolveCrossingCubeCircleEquiv c t S)
        (((D.resolveCrossing c t).resolutionCubeι hDt R j' S).hom x) := by
  change (D.resolutionCubeVertexEquiv hD R j (PDCode.resolveCrossingVertex c t S)
      (((D.resolveCrossingCubeIso c t hD hDt R hj).hom.app S).hom x)).1 = _
  rw [D.coe_resolutionCubeVertexEquiv hD R j (PDCode.resolveCrossingVertex c t S)]
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (D.resolveCrossingCubeIso_hom_app_comp_resolutionCubeι c t hD hDt R hj S)) x
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_coe] using h

/-- Canonical cube isomorphism identifying the `0`-smoothing resolution cube of `D` at `c` with
the `0`-face `(D.resolutionCube hD R j).cubeFaceZeroAt c`. -/
def resolveCrossingCubeFaceZeroIso (j : ℤ) :
    (D.resolveCrossing c true).resolutionCube (hD.resolveCrossing _ c true) R j ≅
      (D.resolutionCube hD R j).cubeFaceZeroAt c :=
  D.resolveCrossingCubeIso c true hD (hD.resolveCrossing _ c true) R (j := j) (j' := j)
      (by simp) ≪≫
    NatIso.ofComponents
      (fun S ↦ (D.resolutionCube hD R j).mapIso (eqToIso (PDCode.resolveCrossingVertex_true c S)))
      fun _ ↦ by
        simp only [Functor.comp_map, Functor.mapIso_hom, ← Functor.map_comp]
        exact congrArg _ (Subsingleton.elim _ _)

/-- Canonical cube isomorphism identifying the `1`-smoothing resolution cube of `D` at `c` (in
quantum degree `j - 1`) with the `1`-face `(D.resolutionCube hD R j).cubeFaceOneAt c`. -/
def resolveCrossingCubeFaceOneIso (j : ℤ) :
    (D.resolveCrossing c false).resolutionCube (hD.resolveCrossing _ c false) R (j - 1) ≅
      (D.resolutionCube hD R j).cubeFaceOneAt c :=
  D.resolveCrossingCubeIso c false hD (hD.resolveCrossing _ c false) R (j := j) (j' := j - 1)
      (by simp) ≪≫
    NatIso.ofComponents
      (fun S ↦ (D.resolutionCube hD R j).mapIso (eqToIso (PDCode.resolveCrossingVertex_false c S)))
      fun _ ↦ by
        simp only [Functor.comp_map, Functor.mapIso_hom, ← Functor.map_comp]
        exact congrArg _ (Subsingleton.elim _ _)

/-- The saddle natural transformation `resolveCrossingSaddle` intertwines `cubeFaceMapAt c` across
`resolveCrossingCubeFaceZeroIso` and `resolveCrossingCubeFaceOneIso`. -/
@[reassoc]
theorem resolveCrossingSaddle_comp_faceOneIso_hom (j : ℤ) :
    D.resolveCrossingSaddle c hD R j ≫ (resolveCrossingCubeFaceOneIso D c hD R j).hom =
      (resolveCrossingCubeFaceZeroIso D c hD R j).hom ≫
        (D.resolutionCube hD R j).cubeFaceMapAt c := by
  ext S
  simp only [NatTrans.comp_app, D.resolveCrossingSaddle_app c hD R j S,
    resolveCrossingCubeFaceZeroIso, resolveCrossingCubeFaceOneIso, Iso.trans_hom,
    NatIso.ofComponents_hom_app, Functor.mapIso_hom, Functor.cubeFaceMapAt_app, Category.assoc]
  rw [Iso.inv_hom_id_app_assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2

/-- **Hypercube splitting theorem for the resolution cube at a crossing**
(`\label{thm:khovanov-cone-mirror-hypercube-split}`): bundles (i) bijectivity of the vertex
partition `Bool × Finset (Fin n) → Finset (Fin (n + 1))`, (ii) intertwining of
`resolveCrossingSaddle` with `cubeFaceMapAt c` across the two face isomorphisms, and
(iii) vertex-wise circle-tensor transport matching `resolveCrossingCubeCircleEquiv`. -/
theorem resolveCrossingCube_hypercubeSplit (j : ℤ) :
    Function.Bijective (fun p : Bool × Finset (Fin n) ↦ PDCode.resolveCrossingVertex c p.1 p.2) ∧
      (D.resolveCrossingSaddle c hD R j ≫ (resolveCrossingCubeFaceOneIso D c hD R j).hom =
        (resolveCrossingCubeFaceZeroIso D c hD R j).hom ≫
          (D.resolutionCube hD R j).cubeFaceMapAt c) ∧
      (∀ (t : Bool) (j' : ℤ) (hj : j' + (bif t then 0 else 1) = j) (S : Finset (Fin n))
        (x : ((D.resolveCrossing c t).resolutionCube (hD.resolveCrossing _ c t) R j').obj S),
        (resolveCrossingCubeVertexEquiv D c hD R t (hD.resolveCrossing _ c t) hj S x).1 =
          PiTensorProduct.reindex R (fun _ ↦ R[ε]) (D.resolveCrossingCubeCircleEquiv c t S)
            (((D.resolveCrossing c t).resolutionCubeι (hD.resolveCrossing _ c t) R j' S).hom x)) :=
  ⟨(resolveCrossingVertexEquiv c).bijective,
    resolveCrossingSaddle_comp_faceOneIso_hom D c hD R j,
    fun t _ hj S x ↦ coe_resolveCrossingCubeVertexEquiv D c hD R t _ hj S x⟩

/-- **Degreewise biproduct splitting of the unnormalized Khovanov bracket**
(`\label{prop:khovanov-cone-mirror-degree-biprod}`): for every `p, j : ℤ`, the degree-`p` term of
`⟦D⟧ʲ` decomposes canonically as the binary biproduct of the degree-`p` term of `⟦D_A⟧ʲ` and the
degree-`(p - 1)` term of `⟦D_B⟧ʲ⁻¹`. -/
def khovanovBracketDegreeXBiprodIso (p j : ℤ) :
    (D.khovanovBracket hD R j).X p ≅
      ((D.resolveCrossing c true).khovanovBracket (hD.resolveCrossing _ c true) R j).X p ⊞
        ((D.resolveCrossing c false).khovanovBracket
          (hD.resolveCrossing _ c false) R (j - 1)).X (p - 1) :=
  ((D.khovanovBracket hD R j).XIsoOfEq (show p = (p - 1) + 1 by omega)) ≪≫
    ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) (p - 1)).mapIso
      (D.khovanovBracketMappingConeIso c hD R j).symm) ≪≫
    homotopyCofiber.XIsoBiprod (NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j))
      (p - 1) p (by simp) ≪≫
    biprod.mapIso
      (eqToIso (congrArg (fun C ↦ C.X p)
        ((D.resolveCrossing c true).khovanovBracket_apply (hD.resolveCrossing _ c true) R j).symm))
      (eqToIso (congrArg (fun C ↦ C.X (p - 1))
        ((D.resolveCrossing c false).khovanovBracket_apply
          (hD.resolveCrossing _ c false) R (j - 1)).symm))

/-- **Termwise rank additivity of the unnormalized Khovanov bracket across a skein splitting**
(`\label{prop:khovanov-cone-mirror-degree-biprod}`): over any nontrivial commutative ring `R`,
`finrank R (⟦D⟧ʲ.X p) = finrank R (⟦D_A⟧ʲ.X p) + finrank R (⟦D_B⟧ʲ⁻¹.X (p - 1))`. -/
theorem finrank_khovanovBracket_X_skein [Nontrivial R] (p j : ℤ) :
    Module.finrank R ((D.khovanovBracket hD R j).X p) =
      Module.finrank R (((D.resolveCrossing c true).khovanovBracket
          (hD.resolveCrossing _ c true) R j).X p) +
        Module.finrank R (((D.resolveCrossing c false).khovanovBracket
          (hD.resolveCrossing _ c false) R (j - 1)).X (p - 1)) := by
  have e := (khovanovBracketDegreeXBiprodIso D c hD R p j ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv
  rw [e.finrank_eq, Module.finrank_prod]

end HypercubeSplit

/-! ### 2. Unnormalized bracket skein long exact sequence -/

section BracketSkeinLES

variable {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)) (hD : D.IsPlanar)
  (R : Type u) [CommRing R]

private abbrev bracketTriangleh (j : ℤ) :
    Triangle (HomotopyCategory (ModuleCat.{u} R) (.up ℤ)) :=
  (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).mapTriangle.obj
    (D.khovanovBracketSkeinTriangle c hD R j)

private def bracketHomologyShiftOneIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (p : ℤ) :
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).shift (p - 1)).obj
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj (K⟦(1 : ℤ)⟧)) ≅
      K.homology p :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) (p - 1)).app (K⟦(1 : ℤ)⟧) ≪≫
    (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) 1 (p - 1) p (by omega)).app K

private def bracketCubeObjIso (D' : PDCode n) (hD' : D'.IsPlanar) (p j : ℤ) :
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).shift p).obj
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj
          ((D'.resolutionCube hD' R j).cubeComplex)) ≅
      (D'.khovanovBracket hD' R j).homology p :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) p).app
      ((D'.resolutionCube hD' R j).cubeComplex) ≪≫
    eqToIso (congrArg (fun C ↦ C.homology p) (D'.khovanovBracket_apply hD' R j).symm)

private lemma comp_zero_sandwich {X₁ X₂ X₃ X₁' X₂' X₃' : ModuleCat.{u} R}
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (e₃ : X₃ ≅ X₃') (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hfg : f ≫ g = 0) :
    (e₁.inv ≫ f ≫ e₂.hom) ≫ (e₂.inv ≫ g ≫ e₃.hom) = 0 := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hfg, Limits.zero_comp,
    Limits.comp_zero]

private lemma exact_sandwich {X₁ X₂ X₃ X₁' X₂' X₃' : ModuleCat.{u} R}
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (e₃ : X₃ ≅ X₃') (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk (e₁.inv ≫ f ≫ e₂.hom) (e₂.inv ≫ g ≫ e₃.hom)
      (comp_zero_sandwich R e₁ e₂ e₃ f g hfg)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk e₁ e₂ e₃ (Iso.hom_inv_id_assoc _ _) (Iso.hom_inv_id_assoc _ _)) hex

private lemma finite_khovanovBracket_homology {m : ℕ} (E : PDCode m) (hE : E.IsPlanar)
    (S : Type u) [CommRing S] [IsNoetherianRing S] (p j : ℤ) :
    Module.Finite S ((E.khovanovBracket hE S j).homology p) := by
  let _ : Module.Finite S ((E.khovanovBracket hE S j).sc p).X₂ :=
    inferInstanceAs (Module.Finite S ((E.khovanovBracket hE S j).X p))
  exact ((E.khovanovBracket hE S j).sc p).finite_homology

/-- Inclusion morphism `H^{p - 1}(⟦D_B⟧ʲ⁻¹) ⟶ H^p(⟦D⟧ʲ)` in the unnormalized bracket skein long
exact sequence. -/
def bracketSkeinInr (p j : ℤ) :
    ((D.resolveCrossing c false).khovanovBracket (hD.resolveCrossing _ c false) R (j - 1)).homology
        (p - 1) ⟶
      (D.khovanovBracket hD R j).homology p :=
  (bracketCubeObjIso R (D.resolveCrossing c false) (hD.resolveCrossing _ c false) (p - 1)
      (j - 1)).inv ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).shift (p - 1)).map
      (bracketTriangleh D c hD R j).mor₂ ≫
    (bracketHomologyShiftOneIso R (D.khovanovBracket hD R j) p).hom

/-- Projection morphism `H^p(⟦D⟧ʲ) ⟶ H^p(⟦D_A⟧ʲ)` in the unnormalized bracket skein long exact
sequence. -/
def bracketSkeinProj (p j : ℤ) :
    (D.khovanovBracket hD R j).homology p ⟶
      ((D.resolveCrossing c true).khovanovBracket (hD.resolveCrossing _ c true) R j).homology p :=
  (bracketHomologyShiftOneIso R (D.khovanovBracket hD R j) p).inv ≫
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequenceδ
      (bracketTriangleh D c hD R j) (p - 1) p (by omega) ≫
    (bracketCubeObjIso R (D.resolveCrossing c true) (hD.resolveCrossing _ c true) p j).hom

/-- Connecting saddle morphism `H^p(⟦D_A⟧ʲ) ⟶ H^p(⟦D_B⟧ʲ⁻¹)` in the unnormalized bracket skein
long exact sequence. -/
def bracketSkeinConnecting (p j : ℤ) :
    ((D.resolveCrossing c true).khovanovBracket (hD.resolveCrossing _ c true) R j).homology p ⟶
      ((D.resolveCrossing c false).khovanovBracket
        (hD.resolveCrossing _ c false) R (j - 1)).homology p :=
  (bracketCubeObjIso R (D.resolveCrossing c true) (hD.resolveCrossing _ c true) p j).inv ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).shift p).map
      (bracketTriangleh D c hD R j).mor₁ ≫
    (bracketCubeObjIso R (D.resolveCrossing c false) (hD.resolveCrossing _ c false) p (j - 1)).hom

/-- The composite `bracketSkeinInr ≫ bracketSkeinProj` vanishes. -/
@[reassoc (attr := simp)]
theorem bracketSkeinInr_comp_proj (p j : ℤ) :
    bracketSkeinInr D c hD R p j ≫ bracketSkeinProj D c hD R p j = 0 :=
  comp_zero_sandwich R _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).comp_homologySequenceδ _
      (D.khovanovBracketSkeinTriangle_distinguished c hD R j) (p - 1) p (by omega))

/-- The composite `bracketSkeinProj ≫ bracketSkeinConnecting` vanishes. -/
@[reassoc (attr := simp)]
theorem bracketSkeinProj_comp_connecting (p j : ℤ) :
    bracketSkeinProj D c hD R p j ≫ bracketSkeinConnecting D c hD R p j = 0 :=
  comp_zero_sandwich R _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequenceδ_comp _
      (D.khovanovBracketSkeinTriangle_distinguished c hD R j) (p - 1) p (by omega))

/-- The composite `bracketSkeinConnecting (p - 1) ≫ bracketSkeinInr p` vanishes. -/
@[reassoc (attr := simp)]
theorem bracketSkeinConnecting_comp_inr (p j : ℤ) :
    bracketSkeinConnecting D c hD R (p - 1) j ≫ bracketSkeinInr D c hD R p j = 0 :=
  comp_zero_sandwich R _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequence_comp _
      (D.khovanovBracketSkeinTriangle_distinguished c hD R j) (p - 1))

/-- Exactness of the unnormalized bracket skein sequence at `H^p(⟦D⟧ʲ)`. -/
theorem exact_bracketSkein_at_D (p j : ℤ) :
    (ShortComplex.mk (bracketSkeinInr D c hD R p j) (bracketSkeinProj D c hD R p j)
      (bracketSkeinInr_comp_proj D c hD R p j)).Exact :=
  exact_sandwich R _ _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequence_exact₃ _
      (D.khovanovBracketSkeinTriangle_distinguished c hD R j) (p - 1) p (by omega))

/-- Exactness of the unnormalized bracket skein sequence at `H^p(⟦D_A⟧ʲ)`. -/
theorem exact_bracketSkein_at_A (p j : ℤ) :
    (ShortComplex.mk (bracketSkeinProj D c hD R p j) (bracketSkeinConnecting D c hD R p j)
      (bracketSkeinProj_comp_connecting D c hD R p j)).Exact :=
  exact_sandwich R _ _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequence_exact₁ _
      (D.khovanovBracketSkeinTriangle_distinguished c hD R j) (p - 1) p (by omega))

/-- Exactness of the unnormalized bracket skein sequence at `H^{p - 1}(⟦D_B⟧ʲ⁻¹)`. -/
theorem exact_bracketSkein_at_B (p j : ℤ) :
    (ShortComplex.mk (bracketSkeinConnecting D c hD R (p - 1) j) (bracketSkeinInr D c hD R p j)
      (bracketSkeinConnecting_comp_inr D c hD R p j)).Exact :=
  exact_sandwich R _ _ _ _ _ _
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequence_exact₂ _
      (D.khovanovBracketSkeinTriangle_distinguished c hD R j) (p - 1))

/-- **Unnormalized Khovanov bracket skein long exact sequence in cohomology**
(`\label{thm:khovanov-cone-mirror-bracket-les}`): unifies the mapping-cone triangle isomorphism
`khovanovBracketSkeinTriangleIso`, distinguishedness in the homotopy category, and exactness at
all three positions for every cohomological degree `p : ℤ`. -/
theorem skeinTriangle_longExactCohomology (j : ℤ) :
    Nonempty (D.khovanovBracketSkeinTriangle c hD R j ≅
        mappingCone.triangle (NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j))) ∧
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).mapTriangle.obj
          (D.khovanovBracketSkeinTriangle c hD R j) ∈
        distTriang (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))) ∧
      (∀ p : ℤ,
        (ShortComplex.mk (bracketSkeinInr D c hD R p j) (bracketSkeinProj D c hD R p j)
          (bracketSkeinInr_comp_proj D c hD R p j)).Exact ∧
        (ShortComplex.mk (bracketSkeinProj D c hD R p j) (bracketSkeinConnecting D c hD R p j)
          (bracketSkeinProj_comp_connecting D c hD R p j)).Exact ∧
        (ShortComplex.mk (bracketSkeinConnecting D c hD R (p - 1) j)
          (bracketSkeinInr D c hD R p j)
          (bracketSkeinConnecting_comp_inr D c hD R p j)).Exact) :=
  ⟨⟨D.khovanovBracketSkeinTriangleIso c hD R j⟩,
    D.khovanovBracketSkeinTriangle_distinguished c hD R j,
    fun p ↦ ⟨exact_bracketSkein_at_D D c hD R p j,
      exact_bracketSkein_at_A D c hD R p j,
      exact_bracketSkein_at_B D c hD R p j⟩⟩

/-- **Field rank subadditivity for unnormalized bracket cohomology**
(`\label{thm:khovanov-cone-mirror-bracket-les}`): over any field `K`,
`dim_K H^p(⟦D⟧ʲ) ≤ dim_K H^p(⟦D_A⟧ʲ) + dim_K H^{p - 1}(⟦D_B⟧ʲ⁻¹)`. -/
theorem finrank_khovanovBracket_homology_le_add_skein (K : Type u) [Field K] (p j : ℤ) :
    Module.finrank K ((D.khovanovBracket hD K j).homology p) ≤
      Module.finrank K (((D.resolveCrossing c true).khovanovBracket
          (hD.resolveCrossing _ c true) K j).homology p) +
        Module.finrank K (((D.resolveCrossing c false).khovanovBracket
          (hD.resolveCrossing _ c false) K (j - 1)).homology (p - 1)) := by
  have _ : Module.Finite K ((D.khovanovBracket hD K j).homology p) :=
    finite_khovanovBracket_homology D hD K p j
  have _ : Module.Finite K (((D.resolveCrossing c true).khovanovBracket
      (hD.resolveCrossing _ c true) K j).homology p) :=
    finite_khovanovBracket_homology _ _ K p j
  have _ : Module.Finite K (((D.resolveCrossing c false).khovanovBracket
      (hD.resolveCrossing _ c false) K (j - 1)).homology (p - 1)) :=
    finite_khovanovBracket_homology _ _ K (p - 1) (j - 1)
  let S := ShortComplex.mk (bracketSkeinInr D c hD K p j) (bracketSkeinProj D c hD K p j)
    (bracketSkeinInr_comp_proj D c hD K p j)
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp
      (exact_bracketSkein_at_D D c hD K p j)
  have hmid := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact S.f.hom S.g.hom hex
  have hf := LinearMap.finrank_range_le S.f.hom
  have hg := Submodule.finrank_le (LinearMap.range S.g.hom)
  dsimp only [S] at hmid hf hg
  omega

end BracketSkeinLES

/-! ### 3. Mirror-dual mapping cone reversal -/

section MirrorConeReversal

/-- Mirroring exchanges the `0`-smoothing (`true`) of `D.mirror` with the mirror of the
`1`-smoothing (`false`) of `D`. -/
theorem mirror_resolveCrossing_faceSwap_true {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)) :
    D.mirror.resolveCrossing c true = (D.resolveCrossing c false).mirror :=
  (D.mirror_resolveCrossing c false).symm

/-- Mirroring exchanges the `1`-smoothing (`false`) of `D.mirror` with the mirror of the
`0`-smoothing (`true`) of `D`. -/
theorem mirror_resolveCrossing_faceSwap_false {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)) :
    D.mirror.resolveCrossing c false = (D.resolveCrossing c true).mirror :=
  (D.mirror_resolveCrossing c true).symm

/-- **Unnormalized mirror bracket comparison with the linear Hom-complex**
(`\label{thm:khovanov-cone-mirror-reversal}`): for any `a + b = n`, shifting `⟦D.mirror⟧ʲ` by `b`
matches `linearHomComplex R (⟦D⟧^{n - j}⟦a⟧) R[0]`, bridging `mirrorKhovanovBracketIso` and
`dualCubeComplexIso`. -/
def mirrorBracketLinearHomComplexIso {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (hDm : D.mirror.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) {a b : ℤ} (hab : a + b = n) :
    (D.mirror.khovanovBracket hDm R j)⟦b⟧ ≅
      linearHomComplex R ((D.khovanovBracket hD R ((n : ℤ) - j))⟦a⟧)
        ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) :=
  (CategoryTheory.shiftFunctor _ b).mapIso (D.mirrorKhovanovBracketIso hD R j) ≪≫
    (D.resolutionCube hD R ((n : ℤ) - j)).dualCubeComplexIso
      (by simpa [Fintype.card_fin] using hab) ≪≫
    eqToIso (by rw [D.khovanovBracket_apply hD R ((n : ℤ) - j)])

/-- **Unnormalized mirror bracket comparison with the regraded linear Yoneda complex**
(`\label{thm:khovanov-cone-mirror-reversal}`): composes `mirrorBracketLinearHomComplexIso` with
`CochainComplex.linearHomComplexSingleZeroIsoLinearYonedaObj`. -/
def mirrorBracketYonedaRegradeIso {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (hDm : D.mirror.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) {a b : ℤ} (hab : a + b = n) :
    (D.mirror.khovanovBracket hDm R j)⟦b⟧ ≅
      (((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj
        ((D.khovanovBracket hD R ((n : ℤ) - j))⟦a⟧)).linearYonedaObj R (ModuleCat.of R R) :=
  mirrorBracketLinearHomComplexIso D hD hDm R j hab ≪≫
    CochainComplex.linearHomComplexSingleZeroIsoLinearYonedaObj R
      ((D.khovanovBracket hD R ((n : ℤ) - j))⟦a⟧) (ModuleCat.of R R)

/-- **Mirror-dual mapping cone reversal isomorphism**
(`\label{thm:khovanov-cone-mirror-reversal}`): the mapping cone of the saddle map of `D.mirror` at
crossing `c` in quantum degree `j` is canonically isomorphic to the linear-Yoneda dual of the
regraded shifted bracket complex `⟦D⟧^{(n + 1) - j}⟦n⟧`. -/
def mirrorDualMappingConeReversalIso {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.IsPlanar) (hDm : D.mirror.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    mappingCone (NatTrans.cubeComplexMap (D.mirror.resolveCrossingSaddle c hDm R j)) ≅
      (((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj
        ((D.khovanovBracket hD R (((n + 1 : ℕ) : ℤ) - j))⟦(n : ℤ)⟧)).linearYonedaObj R
        (ModuleCat.of R R) :=
  D.mirror.khovanovBracketMappingConeIso c hDm R j ≪≫
    mirrorBracketYonedaRegradeIso D hD hDm R j (a := (n : ℤ)) (b := 1) (by push_cast; ring)

/-- **Factorization of the mirror-dual mapping cone reversal isomorphism**
(`\label{thm:khovanov-cone-mirror-reversal}`): `mirrorDualMappingConeReversalIso` factors explicitly
through `khovanovBracketMappingConeIso`, `mirrorKhovanovBracketIso`, `dualCubeComplexIso`, and
`linearHomComplexSingleZeroIsoLinearYonedaObj`. -/
theorem mirrorDual_mappingCone_reversalIso {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.IsPlanar) (hDm : D.mirror.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    mirrorDualMappingConeReversalIso D c hD hDm R j =
      D.mirror.khovanovBracketMappingConeIso c hDm R j ≪≫
        ((CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso (D.mirrorKhovanovBracketIso hD R j) ≪≫
          (D.resolutionCube hD R (((n + 1 : ℕ) : ℤ) - j)).dualCubeComplexIso
            (a := (n : ℤ)) (b := 1) (by simp [Fintype.card_fin]) ≪≫
          eqToIso (by rw [D.khovanovBracket_apply hD R (((n + 1 : ℕ) : ℤ) - j)])) ≪≫
        CochainComplex.linearHomComplexSingleZeroIsoLinearYonedaObj R
          ((D.khovanovBracket hD R (((n + 1 : ℕ) : ℤ) - j))⟦(n : ℤ)⟧) (ModuleCat.of R R) := (rfl)

private lemma compl_map_succAboveEmb {n : ℕ} (c : Fin (n + 1)) (S : Finset (Fin n)) :
    (S.map c.succAboveEmb)ᶜ = insert c (Sᶜ.map c.succAboveEmb) := by
  ext x
  obtain rfl | ⟨a, rfl⟩ := c.eq_self_or_eq_succAbove x <;> simp [Fin.succAbove_ne]

private lemma compl_insert_map_succAboveEmb {n : ℕ} (c : Fin (n + 1)) (S : Finset (Fin n)) :
    (insert c (S.map c.succAboveEmb))ᶜ = Sᶜ.map c.succAboveEmb := by
  ext x
  obtain rfl | ⟨a, rfl⟩ := c.eq_self_or_eq_succAbove x <;> simp [Fin.succAbove_ne]

private def dualModuleIso {R : Type u} [CommRing R] {A B : ModuleCat.{u} R} (e : A ≅ B) :
    ModuleCat.of R (Module.Dual R A) ≅ ModuleCat.of R (Module.Dual R B) where
  hom := ModuleCat.ofHom e.inv.hom.dualMap
  inv := ModuleCat.ofHom e.hom.hom.dualMap
  hom_inv_id := by
    ext φ x
    change φ (e.inv.hom (e.hom.hom x)) = φ x
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using congrArg φ h
  inv_hom_id := by
    ext φ x
    change φ (e.hom.hom (e.inv.hom x)) = φ x
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) x
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using congrArg φ h

/-- **Face-zero reversal under mirroring** (`\label{thm:khovanov-cone-mirror-reversal}`): the
`0`-face of the mirror resolution cube at crossing `c` in quantum degree `j` is canonically
isomorphic to the dual cube of the `1`-face of `D`'s resolution cube in quantum degree
`(n + 1) - j`. -/
def mirrorDualMappingConeFaceDualIsoZero {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.IsPlanar) (hDm : D.mirror.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    (D.mirror.resolutionCube hDm R j).cubeFaceZeroAt c ≅
      ((D.resolutionCube hD R (((n + 1 : ℕ) : ℤ) - j)).cubeFaceOneAt c).dualCube :=
  let F := D.resolutionCube hD R (((n + 1 : ℕ) : ℤ) - j)
  NatIso.ofComponents
    (fun S ↦
      (D.mirrorResolutionCubeIso hD R j).app (S.map c.succAboveEmb) ≪≫
        dualModuleIso (F.mapIso (eqToIso (compl_map_succAboveEmb c S))))
    (fun {S T} f ↦ by
      have hsub : S.map c.succAboveEmb ⊆ T.map c.succAboveEmb :=
        Finset.map_subset_map.2 (leOfHom f)
      have hnat' :
          ((D.mirror.resolutionCube hDm R j).cubeFaceZeroAt c).map f ≫
            ((D.mirrorResolutionCubeIso hD R j).app (T.map c.succAboveEmb)).hom =
          ((D.mirrorResolutionCubeIso hD R j).app (S.map c.succAboveEmb)).hom ≫
            F.dualCube.map (homOfLE hsub) :=
        (D.mirrorResolutionCubeIso hD R j).hom.naturality (homOfLE hsub)
      dsimp only [Iso.trans_hom]
      rw [← Category.assoc, hnat', Category.assoc, Category.assoc]
      congr 1
      ext φ x
      change φ ((F.map (eqToIso (compl_map_succAboveEmb c T)).inv ≫
          F.map (homOfLE (compl_subset_compl.2 hsub))).hom x) =
        φ ((F.map (homOfLE (insert_subset_insert c
              (Finset.map_subset_map.2 (compl_subset_compl.2 (leOfHom f))))) ≫
          F.map (eqToIso (compl_map_succAboveEmb c S)).inv).hom x)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun g ↦ φ (g.hom x)) (congrArg F.map (Subsingleton.elim _ _)))

/-- **Face-one reversal under mirroring** (`\label{thm:khovanov-cone-mirror-reversal}`): the
`1`-face of the mirror resolution cube at crossing `c` in quantum degree `j` is canonically
isomorphic to the dual cube of the `0`-face of `D`'s resolution cube in quantum degree
`(n + 1) - j`. -/
def mirrorDualMappingConeFaceDualIsoOne {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.IsPlanar) (hDm : D.mirror.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    (D.mirror.resolutionCube hDm R j).cubeFaceOneAt c ≅
      ((D.resolutionCube hD R (((n + 1 : ℕ) : ℤ) - j)).cubeFaceZeroAt c).dualCube :=
  let F := D.resolutionCube hD R (((n + 1 : ℕ) : ℤ) - j)
  NatIso.ofComponents
    (fun S ↦
      (D.mirrorResolutionCubeIso hD R j).app (insert c (S.map c.succAboveEmb)) ≪≫
        dualModuleIso (F.mapIso (eqToIso (compl_insert_map_succAboveEmb c S))))
    (fun {S T} f ↦ by
      have hsub : insert c (S.map c.succAboveEmb) ⊆ insert c (T.map c.succAboveEmb) :=
        insert_subset_insert c (Finset.map_subset_map.2 (leOfHom f))
      have hnat' :
          ((D.mirror.resolutionCube hDm R j).cubeFaceOneAt c).map f ≫
            ((D.mirrorResolutionCubeIso hD R j).app (insert c (T.map c.succAboveEmb))).hom =
          ((D.mirrorResolutionCubeIso hD R j).app (insert c (S.map c.succAboveEmb))).hom ≫
            F.dualCube.map (homOfLE hsub) :=
        (D.mirrorResolutionCubeIso hD R j).hom.naturality (homOfLE hsub)
      dsimp only [Iso.trans_hom]
      rw [← Category.assoc, hnat', Category.assoc, Category.assoc]
      congr 1
      ext φ x
      change φ ((F.map (eqToIso (compl_insert_map_succAboveEmb c T)).inv ≫
          F.map (homOfLE (compl_subset_compl.2 hsub))).hom x) =
        φ ((F.map (homOfLE (Finset.map_subset_map.2 (compl_subset_compl.2 (leOfHom f)))) ≫
          F.map (eqToIso (compl_insert_map_succAboveEmb c S)).inv).hom x)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun g ↦ φ (g.hom x)) (congrArg F.map (Subsingleton.elim _ _)))

end MirrorConeReversal

/-! ### 4. Regrade-inverse comparison, field mirror duality, and dual skein exactness -/

section RegradeAndFieldDual

section RegradeComparison

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Comparison isomorphism between `CochainComplex.regradeInverseHomologyIso 0` and
`CochainComplex.regradeZeroInverseHomologyIso`, comparing `H^{0 - m}(K)` and `H^{-m}(K)`. -/
def regradeInverseRestrictionIso (K : CochainComplex C ℤ) (m : ℤ) :
    K.homology (0 - m) ≅ K.homology (-m) :=
  (CochainComplex.regradeInverseHomologyIso 0 K m).symm ≪≫
    CochainComplex.regradeZeroInverseHomologyIso K m

/-- `regradeInverseRestrictionIso` coincides canonically with `eqToIso` along `0 - m = -m`. -/
theorem regradeInverseRestrictionIso_eq_eqToIso (K : CochainComplex C ℤ) (m : ℤ) :
    regradeInverseRestrictionIso K m =
      eqToIso (congrArg (fun k ↦ K.homology k) (zero_sub m)) := by
  ext
  suffices h :
      (CochainComplex.regradeInverseHomologyIso 0 K m).hom ≫
          (eqToIso (congrArg (fun k ↦ K.homology k) (zero_sub m))).hom =
        (CochainComplex.regradeZeroInverseHomologyIso K m).hom by
    change (CochainComplex.regradeInverseHomologyIso 0 K m).inv ≫
        (CochainComplex.regradeZeroInverseHomologyIso K m).hom = _
    rw [← h, Iso.inv_hom_id_assoc]
  let X := K.restriction (ComplexShape.embeddingDownIntUpIntSub 0)
  refine (cancel_epi (X.homologyπ m)).mp ?_
  refine (cancel_mono (K.homologyι (-m))).mp ?_
  have hpiK : ∀ {a b : ℤ} (hab : a = b),
      K.homologyπ a ≫ (eqToIso (congrArg (fun k ↦ K.homology k) hab)).hom ≫ K.homologyι b =
        K.iCycles a ≫ (K.XIsoOfEq hab).hom ≫ K.pOpcycles b := by
    rintro a _ rfl
    simp
  have hR :
      (X.homologyπ m ≫ (CochainComplex.regradeInverseHomologyIso 0 K m).hom ≫
          (eqToIso (congrArg (fun k ↦ K.homology k) (zero_sub m))).hom) ≫ K.homologyι (-m) =
        X.iCycles m ≫ (K.XIsoOfEq (zero_sub m)).hom ≫ K.pOpcycles (-m) := by
    simp only [Category.assoc, X, CochainComplex.homologyπ_regradeInverseHomologyIso_hom_assoc]
    rw [hpiK (zero_sub m), HomologicalComplex.restrictionCyclesIso_hom_iCycles_assoc]
    exact congrArg (X.iCycles m ≫ ·) (Category.id_comp _)
  have hpiX : ∀ {a b : ℤ} (hab : a = b),
      X.homologyπ a ≫ eqToHom (congrArg (fun k ↦ X.homology k) hab) =
        eqToHom (congrArg (fun k ↦ X.cycles k) hab) ≫ X.homologyπ b := by
    rintro a _ rfl
    simp
  have hcycX : ∀ {a b : ℤ} (hab : a = b),
      eqToHom (congrArg (fun k ↦ X.cycles k) hab) ≫ X.iCycles b =
        X.iCycles a ≫ (X.XIsoOfEq hab).hom := by
    rintro a _ rfl
    simp
  have hL :
      (X.homologyπ m ≫ (CochainComplex.regradeZeroInverseHomologyIso K m).hom) ≫
          K.homologyι (-m) =
        X.iCycles m ≫ (K.XIsoOfEq (zero_sub m)).hom ≫ K.pOpcycles (-m) := by
    let counitK : X.restriction (ComplexShape.embeddingUpIntDownIntSub 0) ⟶ K :=
      ((ChainComplex.regradeEquivalence C 0).counitIso).hom.app K
    have h0 :
        (CochainComplex.regradeZeroInverseHomologyIso K m).hom =
          eqToHom (congrArg (fun k ↦ X.homology k) (by omega : m = 0 - -m)) ≫
            (ChainComplex.regradeHomologyIso 0 X (-m)).inv ≫ homologyMap counitK (-m) :=
      (congrArg Iso.hom (CochainComplex.regradeZeroInverseHomologyIso_def K m)).trans
        (Category.assoc _ _ _)
    have hdef :
        (X.homologyπ m ≫ (CochainComplex.regradeZeroInverseHomologyIso K m).hom) ≫
            K.homologyι (-m) =
          X.homologyπ m ≫
            eqToHom (congrArg (fun k ↦ X.homology k) (by omega : m = 0 - -m)) ≫
            (ChainComplex.regradeHomologyIso 0 X (-m)).inv ≫
            homologyMap counitK (-m) ≫ K.homologyι (-m) :=
      (congrArg (fun f ↦ (X.homologyπ m ≫ f) ≫ K.homologyι (-m)) h0).trans
        (by simp only [Category.assoc])
    exact hdef.trans (by
      rw [reassoc_of% (hpiX (by omega : m = 0 - -m)),
        ChainComplex.homologyπ_regradeHomologyIso_inv_assoc, homologyι_naturality,
        HomologicalComplex.homology_π_ι_assoc, p_opcyclesMap,
        HomologicalComplex.restrictionCyclesIso_inv_iCycles_assoc,
        reassoc_of% (hcycX (by omega : m = 0 - -m))]
      exact congrArg (X.iCycles m ≫ ·) (by
        have hε : counitK.f (-m) = (K.XIsoOfEq (show 0 - (0 - -m) = -m by omega)).hom :=
          ChainComplex.regradeEquivalence_counitIso_hom_app_f C 0 K (-m)
        rw [hε]
        change (K.XIsoOfEq (by omega : 0 - m = 0 - (0 - -m))).hom ≫
            (K.XIsoOfEq (rfl : 0 - (0 - -m) = 0 - (0 - -m))).inv ≫
            (K.XIsoOfEq (show 0 - (0 - -m) = -m by omega)).hom ≫ K.pOpcycles (-m) =
          (K.XIsoOfEq (zero_sub m)).hom ≫ K.pOpcycles (-m)
        simp))
  exact hR.trans hL.symm

/-- Naturality of `regradeInverseRestrictionIso` with respect to cochain maps. -/
@[reassoc]
theorem regradeInverseRestrictionIso_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L) (m : ℤ) :
    homologyMap φ (0 - m) ≫ (regradeInverseRestrictionIso L m).hom =
      (regradeInverseRestrictionIso K m).hom ≫ homologyMap φ (-m) := by
  rw [regradeInverseRestrictionIso_eq_eqToIso, regradeInverseRestrictionIso_eq_eqToIso]
  have haux : ∀ {a b : ℤ} (h : a = b),
      homologyMap φ a ≫ (eqToIso (congrArg (fun k ↦ L.homology k) h)).hom =
        (eqToIso (congrArg (fun k ↦ K.homology k) h)).hom ≫ homologyMap φ b := by
    rintro a _ rfl
    simp
  exact haux (zero_sub m)

end RegradeComparison

section FieldMirrorDual

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
  (hDm : D.mirror.toPDCode.IsPlanar) (K : Type u) [Field K]

/-- **Canonical field mirror duality isomorphism in `ModuleCat.{u} K`**
(`\label{thm:khovanov-cone-mirror-field-dual}`): bridges `regradeInverseHomologyIso`,
`regradeZeroInverseHomologyIso`, `linearHomComplexSingleZeroIsoLinearYonedaObj`, and
`khovanovMirrorDualEquivField` into a categorical isomorphism
`Kh^{i, j}(D.mirror; K) ≅ ModuleCat.of K (Kh^{-i, -j}(D; K) →ₗ[K] K)`. -/
def regradeInverseKhovanovDualFieldIso (i j : ℤ) :
    D.mirror.khovanovHomology hDm K i j ≅
      ModuleCat.of K (D.khovanovHomology hD K (-i) (-j) →ₗ[K] K) :=
  (D.khovanovMirrorDualEquivField hD hDm K i j).toModuleIso

/-- Evaluating `regradeInverseKhovanovDualFieldIso` agrees pointwise with
`khovanovMirrorKronecker`. -/
@[simp]
theorem regradeInverseKhovanovDualFieldIso_hom_apply (i j : ℤ)
    (x : D.mirror.khovanovHomology hDm K i j) :
    (regradeInverseKhovanovDualFieldIso D hD hDm K i j).hom x =
      D.khovanovMirrorKronecker hD hDm K i j x := by
  change D.khovanovMirrorDualEquivField hD hDm K i j x = _
  exact D.khovanovMirrorDualEquivField_apply hD hDm K i j x

/-- **Dimension equality for `regradeInverseKhovanovDualFieldIso`**
(`\label{thm:khovanov-cone-mirror-field-dual}`): over any field `K`,
`dim_K Kh^{i, j}(D.mirror; K) = dim_K (Kh^{-i, -j}(D; K) →ₗ[K] K) = dim_K Kh^{-i, -j}(D; K)`. -/
theorem finrank_regradeInverseKhovanovDualFieldIso (i j : ℤ) :
    Module.finrank K (D.mirror.khovanovHomology hDm K i j) =
        Module.finrank K (D.khovanovHomology hD K (-i) (-j) →ₗ[K] K) ∧
      Module.finrank K (D.mirror.khovanovHomology hDm K i j) =
        Module.finrank K (D.khovanovHomology hD K (-i) (-j)) :=
  ⟨(regradeInverseKhovanovDualFieldIso D hD hDm K i j).toLinearEquiv.finrank_eq,
    D.finrank_khovanovHomology_mirror_field hD hDm K i j⟩

/-- **Field mirror duality theorem via regrade-inverse Kronecker evaluation**
(`\label{thm:khovanov-cone-mirror-field-dual}`): bundles the pointwise agreement of
`regradeInverseKhovanovDualFieldIso` with `khovanovMirrorKronecker` and the resulting
`K`-dimension symmetry `dim_K Kh^{i, j}(D.mirror; K) = dim_K Kh^{-i, -j}(D; K)`. -/
theorem regradeInverse_khovanovDual_fieldIso (i j : ℤ) :
    (∀ x : D.mirror.khovanovHomology hDm K i j,
        (regradeInverseKhovanovDualFieldIso D hD hDm K i j).hom x =
          D.khovanovMirrorKronecker hD hDm K i j x) ∧
      Module.finrank K (D.mirror.khovanovHomology hDm K i j) =
        Module.finrank K (D.khovanovHomology hD K (-i) (-j) →ₗ[K] K) ∧
      Module.finrank K (D.mirror.khovanovHomology hDm K i j) =
        Module.finrank K (D.khovanovHomology hD K (-i) (-j)) :=
  ⟨regradeInverseKhovanovDualFieldIso_hom_apply D hD hDm K i j,
    finrank_regradeInverseKhovanovDualFieldIso D hD hDm K i j⟩

end FieldMirrorDual

section DualExactAndMirrorSkein

/-- The linear dual of a short complex `X₁ ⟶ X₂ ⟶ X₃` in `ModuleCat.{u} R`, reversing arrows:
`(X₃ →ₗ[R] R) ⟶ (X₂ →ₗ[R] R) ⟶ (X₁ →ₗ[R] R)`. -/
@[expose, simps X₁ X₂ X₃ f g]
def dualShortComplex {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{u} R)) :
    ShortComplex (ModuleCat.{u} R) where
  X₁ := ModuleCat.of R (S.X₃ →ₗ[R] R)
  X₂ := ModuleCat.of R (S.X₂ →ₗ[R] R)
  X₃ := ModuleCat.of R (S.X₁ →ₗ[R] R)
  f := ModuleCat.ofHom S.g.hom.dualMap
  g := ModuleCat.ofHom S.f.hom.dualMap
  zero := by
    ext φ x
    change φ (S.g.hom (S.f.hom x)) = 0
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.zero) x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    rw [h, map_zero]

/-- **Linear duality over a field preserves exactness of short complexes**
(`\label{thm:khovanov-cone-mirror-field-dual}`): for any exact short complex `S` in
`ModuleCat.{u} K` over a field `K`, the dual short complex `dualShortComplex S` is exact. -/
theorem dualShortComplexExactOfField {K : Type u} [Field K]
    {S : ShortComplex (ModuleCat.{u} K)} (hS : S.Exact) :
    (dualShortComplex S).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  intro (φ : S.X₂ →ₗ[K] K)
  constructor
  · intro hφ
    have hker : LinearMap.ker S.g.hom ≤ LinearMap.ker φ := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hS x).mp hx
      exact LinearMap.congr_fun hφ y
    let φbar : (S.X₂ ⧸ LinearMap.ker S.g.hom) →ₗ[K] K :=
      Submodule.liftQ (LinearMap.ker S.g.hom) φ hker
    let ψ₀ : LinearMap.range S.g.hom →ₗ[K] K :=
      φbar.comp S.g.hom.quotKerEquivRange.symm.toLinearMap
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range S.g.hom)
    refine ⟨ψ₀.comp ((LinearMap.range S.g.hom).projectionOnto W hW), ?_⟩
    refine LinearMap.ext fun x ↦ ?_
    change ψ₀ ((LinearMap.range S.g.hom).projectionOnto W hW (S.g.hom x)) = φ x
    have hmem : S.g.hom x ∈ LinearMap.range S.g.hom := ⟨x, rfl⟩
    have hproj : (LinearMap.range S.g.hom).projectionOnto W hW (S.g.hom x) = ⟨S.g.hom x, hmem⟩ :=
      Subtype.ext (by
        rw [Submodule.coe_projectionOnto_apply]
        exact Submodule.projection_apply_left hW ⟨S.g.hom x, hmem⟩)
    rw [hproj]
    change φbar (S.g.hom.quotKerEquivRange.symm ⟨S.g.hom x, hmem⟩) = φ x
    have hq : S.g.hom.quotKerEquivRange.symm ⟨S.g.hom x, hmem⟩ = Submodule.Quotient.mk x := by
      apply S.g.hom.quotKerEquivRange.injective
      simp
    rw [hq, Submodule.liftQ_apply]
  · rintro ⟨(ψ : S.X₃ →ₗ[K] K), rfl⟩
    refine LinearMap.ext fun x ↦ ?_
    change ψ (S.g.hom (S.f.hom x)) = 0
    rw [(hS (S.f.hom x)).mpr ⟨x, rfl⟩, map_zero]

/-- Planarity transfers along an equality with `D.toPDCode.resolveCrossing c b`. -/
theorem isPlanar_of_eq_resolve {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) (b : Bool) (hD : D.toPDCode.IsPlanar) {D' : OrientedPDCode n}
    (h : D'.toPDCode = D.toPDCode.resolveCrossing c b) : D'.toPDCode.IsPlanar := by
  rw [h]
  exact hD.resolveCrossing _ c b

/-- Mirror planarity transfers along an equality with `D.toPDCode.resolveCrossing c b`. -/
theorem isPlanar_mirror_of_eq_resolve {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) (b : Bool) (hD : D.toPDCode.IsPlanar) {D' : OrientedPDCode n}
    (h : D'.toPDCode = D.toPDCode.resolveCrossing c b) : D'.mirror.toPDCode.IsPlanar := by
  rw [OrientedPDCode.mirror_toPDCode]
  exact (PDCode.isPlanar_mirror _).2 (isPlanar_of_eq_resolve D c b hD h)

private def dualModuleEqIso {K : Type u} [Field K] {M N : ModuleCat.{u} K} (h : M = N) :
    ModuleCat.of K (M →ₗ[K] K) ≅ ModuleCat.of K (N →ₗ[K] K) :=
  eqToIso (congrArg (fun X : ModuleCat.{u} K ↦ ModuleCat.of K (X →ₗ[K] K)) h)

private lemma eq_khovanovHomology_A {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.toPDCode.IsPlanar) {D_A : OrientedPDCode n}
    (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true) (K : Type u) [Field K] (i j : ℤ) :
    D_A.khovanovHomology (isPlanar_of_eq_resolve D c true hD hA) K
        (-(i - ((D.negativeCrossingCount : ℤ) - D_A.negativeCrossingCount)))
        (-(j - (((D_A.positiveCrossingCount : ℤ) - 2 * D_A.negativeCrossingCount) -
          ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount)))) =
      D_A.khovanovHomology (D.isPlanar_of_toPDCode_eq_resolve c true hD hA) K
        (-i + D.skeinCochainShiftA D_A) (-j + D.skeinQuantumShiftA D_A) := by
  have hi : -(i - ((D.negativeCrossingCount : ℤ) - D_A.negativeCrossingCount)) =
      -i + D.skeinCochainShiftA D_A := by
    rw [OrientedPDCode.skeinCochainShiftA_def]; ring
  have hj : -(j - (((D_A.positiveCrossingCount : ℤ) - 2 * D_A.negativeCrossingCount) -
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount))) =
      -j + D.skeinQuantumShiftA D_A := by
    rw [OrientedPDCode.skeinQuantumShiftA_def]; ring
  rw [hi, hj]

private lemma eq_khovanovHomology_B {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.toPDCode.IsPlanar) {D_B : OrientedPDCode n}
    (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false) (K : Type u) [Field K] (i j : ℤ) :
    D_B.khovanovHomology (isPlanar_of_eq_resolve D c false hD hB) K
        (-(i + 1 - ((D.negativeCrossingCount : ℤ) - D_B.negativeCrossingCount)))
        (-(j - (((D_B.positiveCrossingCount : ℤ) - 2 * D_B.negativeCrossingCount) -
          ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) - 1))) =
      D_B.khovanovHomology (D.isPlanar_of_toPDCode_eq_resolve c false hD hB) K
        (-i - 1 + D.skeinCochainShiftB D_B) (-j + D.skeinQuantumShiftB D_B) := by
  have hi : -(i + 1 - ((D.negativeCrossingCount : ℤ) - D_B.negativeCrossingCount)) =
      -i - 1 + D.skeinCochainShiftB D_B := by
    rw [OrientedPDCode.skeinCochainShiftB_def]; ring
  have hj : -(j - (((D_B.positiveCrossingCount : ℤ) - 2 * D_B.negativeCrossingCount) -
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) - 1)) =
      -j + D.skeinQuantumShiftB D_B := by
    rw [OrientedPDCode.skeinQuantumShiftB_def]; ring
  rw [hi, hj]

/-- Mirror-dual skein inclusion morphism
`Kh^{i - a_A, j - q_A}(D_A.mirror; K) ⟶ Kh^{i, j}(D.mirror; K)`, obtained by dualizing the
`0`-smoothing skein projection of `D` at `(-i, -j)` and transporting along
`regradeInverseKhovanovDualFieldIso`. Under mirroring, `D_A.mirror` plays the role of the
`1`-smoothing of `D.mirror`. -/
def mirrorSkeinDualInr {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.toPDCode.IsPlanar) (hDm : D.mirror.toPDCode.IsPlanar)
    {D_A D_B : OrientedPDCode n}
    (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true)
    (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false)
    (K : Type u) [Field K] (i j : ℤ) :
    D_A.mirror.khovanovHomology (isPlanar_mirror_of_eq_resolve D c true hD hA) K
        (i - ((D.negativeCrossingCount : ℤ) - D_A.negativeCrossingCount))
        (j - (((D_A.positiveCrossingCount : ℤ) - 2 * D_A.negativeCrossingCount) -
          ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount))) ⟶
      D.mirror.khovanovHomology hDm K i j :=
  (regradeInverseKhovanovDualFieldIso D_A (isPlanar_of_eq_resolve D c true hD hA)
      (isPlanar_mirror_of_eq_resolve D c true hD hA) K _ _).hom ≫
    (dualModuleEqIso (eq_khovanovHomology_A D c hD hA K i j)).hom ≫
    ModuleCat.ofHom (D.khovanovSkeinProjOfEq c hD hA hB K (-i) (-j)).hom.dualMap ≫
    (regradeInverseKhovanovDualFieldIso D hD hDm K i j).inv

/-- Mirror-dual skein projection morphism
`Kh^{i, j}(D.mirror; K) ⟶ Kh^{i + 1 - a_B, j - q_B}(D_B.mirror; K)`, obtained by dualizing the
`1`-smoothing skein inclusion of `D` at `(-i, -j)` and transporting along
`regradeInverseKhovanovDualFieldIso`. Under mirroring, `D_B.mirror` plays the role of the
`0`-smoothing of `D.mirror`. -/
def mirrorSkeinDualProj {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.toPDCode.IsPlanar) (hDm : D.mirror.toPDCode.IsPlanar)
    {D_A D_B : OrientedPDCode n}
    (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true)
    (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false)
    (K : Type u) [Field K] (i j : ℤ) :
    D.mirror.khovanovHomology hDm K i j ⟶
      D_B.mirror.khovanovHomology (isPlanar_mirror_of_eq_resolve D c false hD hB) K
        (i + 1 - ((D.negativeCrossingCount : ℤ) - D_B.negativeCrossingCount))
        (j - (((D_B.positiveCrossingCount : ℤ) - 2 * D_B.negativeCrossingCount) -
          ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) - 1)) :=
  (regradeInverseKhovanovDualFieldIso D hD hDm K i j).hom ≫
    ModuleCat.ofHom (D.khovanovSkeinInrOfEq c hD hA hB K (-i) (-j)).hom.dualMap ≫
    (dualModuleEqIso (eq_khovanovHomology_B D c hD hB K i j)).inv ≫
    (regradeInverseKhovanovDualFieldIso D_B (isPlanar_of_eq_resolve D c false hD hB)
      (isPlanar_mirror_of_eq_resolve D c false hD hB) K _ _).inv

/-- The composite `mirrorSkeinDualInr ≫ mirrorSkeinDualProj` vanishes. -/
@[reassoc (attr := simp)]
theorem mirrorSkeinDualInr_comp_proj {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.toPDCode.IsPlanar) (hDm : D.mirror.toPDCode.IsPlanar)
    {D_A D_B : OrientedPDCode n}
    (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true)
    (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false)
    (K : Type u) [Field K] (i j : ℤ) :
    mirrorSkeinDualInr D c hD hDm hA hB K i j ≫
      mirrorSkeinDualProj D c hD hDm hA hB K i j = 0 := by
  have hzero :
      ModuleCat.ofHom (D.khovanovSkeinProjOfEq c hD hA hB K (-i) (-j)).hom.dualMap ≫
          ModuleCat.ofHom (D.khovanovSkeinInrOfEq c hD hA hB K (-i) (-j)).hom.dualMap =
        0 := by
    ext φ x
    change φ ((D.khovanovSkeinInrOfEq c hD hA hB K (-i) (-j) ≫
      D.khovanovSkeinProjOfEq c hD hA hB K (-i) (-j)).hom x) = 0
    rw [D.khovanovSkeinInrOfEq_comp_proj, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  simp only [mirrorSkeinDualInr, mirrorSkeinDualProj, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc
      (ModuleCat.ofHom (D.khovanovSkeinProjOfEq c hD hA hB K (-i) (-j)).hom.dualMap),
    hzero, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]

/-- **Mirror-dual skein exactness at `Kh^{i, j}(D.mirror; K)`**
(`\label{thm:khovanov-cone-mirror-field-dual}`): over any field `K`, conjugating the linear dual of
the skein exact sequence of `D` at `(-i, -j)` by `regradeInverseKhovanovDualFieldIso` yields an
exact sequence at `Kh^{i, j}(D.mirror; K)` in which `D_A.mirror` and `D_B.mirror` swap the roles of
the `0`- and `1`-smoothings and bidegrees negate `(i, j) ↦ (-i, -j)`. -/
theorem mirrorSkein_dualExact_at_D {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.toPDCode.IsPlanar) (hDm : D.mirror.toPDCode.IsPlanar)
    {D_A D_B : OrientedPDCode n}
    (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true)
    (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false)
    (K : Type u) [Field K] (i j : ℤ) :
    (ShortComplex.mk (mirrorSkeinDualInr D c hD hDm hA hB K i j)
      (mirrorSkeinDualProj D c hD hDm hA hB K i j)
      (mirrorSkeinDualInr_comp_proj D c hD hDm hA hB K i j)).Exact := by
  let S := ShortComplex.mk (D.khovanovSkeinInrOfEq c hD hA hB K (-i) (-j))
    (D.khovanovSkeinProjOfEq c hD hA hB K (-i) (-j))
    (D.khovanovSkeinInrOfEq_comp_proj c hD hA hB K (-i) (-j))
  have hdual : (dualShortComplex S).Exact :=
    dualShortComplexExactOfField (D.exact_khovanovSkeinOfEq_at_D c hD hA hB K (-i) (-j))
  let e₁ := regradeInverseKhovanovDualFieldIso D_A (isPlanar_of_eq_resolve D c true hD hA)
      (isPlanar_mirror_of_eq_resolve D c true hD hA) K
      (i - ((D.negativeCrossingCount : ℤ) - D_A.negativeCrossingCount))
      (j - (((D_A.positiveCrossingCount : ℤ) - 2 * D_A.negativeCrossingCount) -
        ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount))) ≪≫
    dualModuleEqIso (eq_khovanovHomology_A D c hD hA K i j)
  let e₂ := regradeInverseKhovanovDualFieldIso D hD hDm K i j
  let e₃ := regradeInverseKhovanovDualFieldIso D_B (isPlanar_of_eq_resolve D c false hD hB)
      (isPlanar_mirror_of_eq_resolve D c false hD hB) K
      (i + 1 - ((D.negativeCrossingCount : ℤ) - D_B.negativeCrossingCount))
      (j - (((D_B.positiveCrossingCount : ℤ) - 2 * D_B.negativeCrossingCount) -
        ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) - 1)) ≪≫
    dualModuleEqIso (eq_khovanovHomology_B D c hD hB K i j)
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk e₁.symm e₂.symm e₃.symm ?_ ?_) hdual
  · simp [mirrorSkeinDualInr, e₁, e₂, dualShortComplex, S, Category.assoc]
  · simp [mirrorSkeinDualProj, e₂, e₃, dualShortComplex, S]

/-- **Dualized mirror skein rank subadditivity** (`\label{thm:khovanov-cone-mirror-field-dual}`):
immediate consequence of `mirrorSkein_dualExact_at_D`, bounding `dim_K Kh^{i, j}(D.mirror; K)` by
the sum of the shifted dimensions of `D_A.mirror` and `D_B.mirror`. -/
theorem mirrorSkein_finrank_le_add_dual {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1))
    (hD : D.toPDCode.IsPlanar) (hDm : D.mirror.toPDCode.IsPlanar)
    {D_A D_B : OrientedPDCode n}
    (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true)
    (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false)
    (K : Type u) [Field K] (i j : ℤ) :
    Module.finrank K (D.mirror.khovanovHomology hDm K i j) ≤
      Module.finrank K (D_A.mirror.khovanovHomology
          (isPlanar_mirror_of_eq_resolve D c true hD hA) K
          (i - ((D.negativeCrossingCount : ℤ) - D_A.negativeCrossingCount))
          (j - (((D_A.positiveCrossingCount : ℤ) - 2 * D_A.negativeCrossingCount) -
            ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount)))) +
        Module.finrank K (D_B.mirror.khovanovHomology
          (isPlanar_mirror_of_eq_resolve D c false hD hB) K
          (i + 1 - ((D.negativeCrossingCount : ℤ) - D_B.negativeCrossingCount))
          (j - (((D_B.positiveCrossingCount : ℤ) - 2 * D_B.negativeCrossingCount) -
            ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) - 1))) := by
  let S := ShortComplex.mk (mirrorSkeinDualInr D c hD hDm hA hB K i j)
    (mirrorSkeinDualProj D c hD hDm hA hB K i j)
    (mirrorSkeinDualInr_comp_proj D c hD hDm hA hB K i j)
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp
      (mirrorSkein_dualExact_at_D D c hD hDm hA hB K i j)
  have hmid := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact S.f.hom S.g.hom hex
  have hf := LinearMap.finrank_range_le S.f.hom
  have hg := Submodule.finrank_le (LinearMap.range S.g.hom)
  dsimp only [S] at hmid hf hg
  omega

end DualExactAndMirrorSkein

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

private theorem finrank_zeroCrossing_bracket_zero (D : PDCode 0) (hD : D.IsPlanar) (j : ℤ) :
    Module.finrank ℚ ((D.khovanovBracket hD ℚ j).homology 0) =
      Module.finrank ℚ
        ((Khovanov.circleQuantumGrading ℚ (D.ResolvedCircle (PDCode.cubeState ∅))).piece j) := by
  let K := D.khovanovBracket hD ℚ j
  have hneg : IsZero (K.X (-1)) :=
    CochainComplex.isZero_of_isStrictlyGE K 0 (-1) (by omega)
  have hpos : IsZero (K.X 1) :=
    CochainComplex.isZero_of_isStrictlyLE K (0 : ℕ) 1 (by simp)
  have hIsoH : K.homology 0 ≅ K.X 0 :=
    (K.isoHomologyπ (-1) 0 (by simp) (hneg.eq_of_src _ _)).symm ≪≫
      K.iCyclesIso 0 1 (by simp) (hpos.eq_of_tgt _ _)
  have hIsoX : K.X 0 ≅ (D.resolutionCube hD ℚ j).obj ∅ :=
    eqToIso (congrArg (fun C ↦ C.X 0) (D.khovanovBracket_apply hD ℚ j)) ≪≫
      (D.resolutionCube hD ℚ j).cubeComplexXZeroIso
  have hpiece : j - (#(∅ : Finset (Fin 0)) : ℤ) = j := by simp
  have hIsoV : (D.resolutionCube hD ℚ j).obj ∅ ≅
      ModuleCat.of ℚ
        ((Khovanov.circleQuantumGrading ℚ (D.ResolvedCircle (PDCode.cubeState ∅))).piece j) :=
    (D.resolutionCubeVertexEquiv hD ℚ j ∅).toModuleIso ≪≫
      eqToIso (congrArg
        (fun k : ℤ ↦ ModuleCat.of ℚ
          ((Khovanov.circleQuantumGrading ℚ (D.ResolvedCircle (PDCode.cubeState ∅))).piece k))
        hpiece)
  exact (hIsoH ≪≫ hIsoX ≪≫ hIsoV).toLinearEquiv.finrank_eq

/-- **Concrete non-vacuity witness for the unnormalized bracket skein sequence on `PDCode.kink`
over `ℚ`** (`\label{prop:khovanov-cone-mirror-kink-witnesses}`): in quantum degree `j = -2`,
`H^0(⟦kink⟧^{-2}; ℚ)` is nontrivial of dimension `1` while `H^1(⟦kink⟧^{-2}; ℚ)` vanishes
(`finrank = 0`), establishing non-vacuity of `skeinTriangle_longExactCohomology` and
`finrank_khovanovBracket_homology_le_add_skein`. -/
theorem nontrivial_bracketSkein_kink_rat :
    let hK : PDCode.kink.IsPlanar := PDCode.isPlanar_kink
    Module.finrank ℚ ((PDCode.kink.khovanovBracket hK ℚ (-2)).homology 0) = 1 ∧
      Nontrivial ((PDCode.kink.khovanovBracket hK ℚ (-2)).homology 0) ∧
      Module.finrank ℚ ((PDCode.kink.khovanovBracket hK ℚ (-2)).homology 1) = 0 := by
  intro hK
  let D_A := PDCode.kink.resolveCrossing 0 true
  let D_B := PDCode.kink.resolveCrossing 0 false
  have hA : D_A.IsPlanar := hK.resolveCrossing _ 0 true
  have hB : D_B.IsPlanar := hK.resolveCrossing _ 0 false
  have hA_card : Fintype.card (D_A.ResolvedCircle (PDCode.cubeState ∅)) = 2 := by
    rw [PDCode.card_resolvedCircle_eq_crossinglessComponentCount,
      PDCode.crossinglessComponentCount_resolveCrossing_kink_true]
  have hB_card : Fintype.card (D_B.ResolvedCircle (PDCode.cubeState ∅)) = 1 := by
    rw [PDCode.card_resolvedCircle_eq_crossinglessComponentCount,
      PDCode.crossinglessComponentCount_resolveCrossing_kink_false]
  have hRankA0 : Module.finrank ℚ ((D_A.khovanovBracket hA ℚ (-2)).homology 0) = 1 := by
    rw [finrank_zeroCrossing_bracket_zero]
    have hc := Khovanov.coeff_pow_eq_finrank_circleQuantumGrading_piece (R := ℚ)
      (ι := D_A.ResolvedCircle (PDCode.cubeState ∅)) (-2)
    rw [hA_card, sq, add_mul, mul_add, mul_add, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add] at hc
    have hsum :
        ((LaurentPolynomial.T (1 + 1) + LaurentPolynomial.T (1 + -1) +
            (LaurentPolynomial.T (-1 + 1) + LaurentPolynomial.T (-1 + -1)) :
            LaurentPolynomial ℤ).coeff (-2)) =
          (LaurentPolynomial.T 2 : LaurentPolynomial ℤ).coeff (-2) +
            (LaurentPolynomial.T 0 : LaurentPolynomial ℤ).coeff (-2) +
            ((LaurentPolynomial.T 0 : LaurentPolynomial ℤ).coeff (-2) +
              (LaurentPolynomial.T (-2) : LaurentPolynomial ℤ).coeff (-2)) := by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]; rfl
    rw [hsum,
      show (LaurentPolynomial.T 2 : LaurentPolynomial ℤ).coeff (-2) = 0 by simp,
      show (LaurentPolynomial.T 0 : LaurentPolynomial ℤ).coeff (-2) = 0 by simp,
      show (LaurentPolynomial.T (-2) : LaurentPolynomial ℤ).coeff (-2) = 1 by simp] at hc
    exact Nat.cast_injective hc.symm
  have hRankB0 : Module.finrank ℚ ((D_B.khovanovBracket hB ℚ (-2 - 1)).homology 0) = 0 := by
    rw [finrank_zeroCrossing_bracket_zero]
    have hc := Khovanov.coeff_pow_eq_finrank_circleQuantumGrading_piece (R := ℚ)
      (ι := D_B.ResolvedCircle (PDCode.cubeState ∅)) (-2 - 1)
    rw [hB_card, pow_one] at hc
    have hcoeff :
        ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ).coeff (-2 - 1)) =
          0 := by
      rw [show (-2 - 1 : ℤ) = -3 by omega]
      simp [AddMonoidAlgebra.coeff_add]
    rw [hcoeff] at hc
    exact Nat.cast_injective hc.symm
  have hZeroBm1 : IsZero ((D_B.khovanovBracket hB ℚ (-2 - 1)).homology (0 - 1)) :=
    (ExactAt.of_isZero (CochainComplex.isZero_of_isStrictlyGE
      (D_B.khovanovBracket hB ℚ (-2 - 1)) 0 (0 - 1) (by omega))).isZero_homology
  have hZeroA1 : IsZero ((D_A.khovanovBracket hA ℚ (-2)).homology 1) :=
    (ExactAt.of_isZero (CochainComplex.isZero_of_isStrictlyLE
      (D_A.khovanovBracket hA ℚ (-2)) (0 : ℕ) 1 (by simp))).isZero_homology
  have hRankBm1 : Module.finrank ℚ ((D_B.khovanovBracket hB ℚ (-2 - 1)).homology (0 - 1)) = 0 := by
    have _ : Subsingleton ((D_B.khovanovBracket hB ℚ (-2 - 1)).homology (0 - 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp hZeroBm1
    exact Module.finrank_zero_of_subsingleton
  have hRankA1 : Module.finrank ℚ ((D_A.khovanovBracket hA ℚ (-2)).homology 1) = 0 := by
    have _ : Subsingleton ((D_A.khovanovBracket hA ℚ (-2)).homology 1) :=
      ModuleCat.isZero_iff_subsingleton.mp hZeroA1
    exact Module.finrank_zero_of_subsingleton
  have hLe0 := finrank_khovanovBracket_homology_le_add_skein PDCode.kink 0 hK ℚ 0 (-2)
  have hLe1 := finrank_khovanovBracket_homology_le_add_skein PDCode.kink 0 hK ℚ 1 (-2)
  have hGe0 :
      Module.finrank ℚ ((D_A.khovanovBracket hA ℚ (-2)).homology 0) ≤
        Module.finrank ℚ ((PDCode.kink.khovanovBracket hK ℚ (-2)).homology 0) := by
    have _ : Module.Finite ℚ ((PDCode.kink.khovanovBracket hK ℚ (-2)).homology 0) :=
      finite_khovanovBracket_homology PDCode.kink hK ℚ 0 (-2)
    have _ : Module.Finite ℚ ((D_A.khovanovBracket hA ℚ (-2)).homology 0) :=
      finite_khovanovBracket_homology D_A hA ℚ 0 (-2)
    have _ : Module.Finite ℚ ((D_B.khovanovBracket hB ℚ (-2 - 1)).homology 0) :=
      finite_khovanovBracket_homology D_B hB ℚ 0 (-2 - 1)
    let SA := ShortComplex.mk (bracketSkeinProj PDCode.kink 0 hK ℚ 0 (-2))
      (bracketSkeinConnecting PDCode.kink 0 hK ℚ 0 (-2))
      (bracketSkeinProj_comp_connecting PDCode.kink 0 hK ℚ 0 (-2))
    have hexA : Function.Exact SA.f.hom SA.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact SA).mp
        (exact_bracketSkein_at_A PDCode.kink 0 hK ℚ 0 (-2))
    have hmidA := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact
      SA.f.hom SA.g.hom hexA
    have hfA := LinearMap.finrank_range_le SA.f.hom
    have hgA := Submodule.finrank_le (LinearMap.range SA.g.hom)
    dsimp only [SA, D_A, D_B] at hmidA hfA hgA ⊢
    dsimp only [D_B] at hRankB0
    omega
  dsimp only [D_A, D_B] at hRankA0 hRankB0 hRankBm1 hRankA1 hGe0
  have hRank0 : Module.finrank ℚ ((PDCode.kink.khovanovBracket hK ℚ (-2)).homology 0) = 1 := by
    omega
  have hNontriv : Nontrivial ((PDCode.kink.khovanovBracket hK ℚ (-2)).homology 0) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℚ _)
  have hRank1 : Module.finrank ℚ ((PDCode.kink.khovanovBracket hK ℚ (-2)).homology 1) = 0 := by
    have h1 : (1 - 1 : ℤ) = 0 := by omega
    rw [h1] at hLe1
    omega
  exact ⟨hRank0, hNontriv, hRank1⟩

/-- **Concrete non-vacuity witness for field mirror duality on `OrientedPDCode.positiveKink` over
`ℚ`** (`\label{prop:khovanov-cone-mirror-kink-witnesses}`): `Kh^{0, 1}(positiveKink.mirror; ℚ)` is
nontrivial of dimension `1` (dual to `Kh^{0, -1}(positiveKink; ℚ)`), whereas
`Kh^{1, 1}(positiveKink.mirror; ℚ)` vanishes (`finrank = 0`), verifying non-degenerate rank
dichotomy. -/
theorem nontrivial_mirrorDual_positiveKink_rat :
    ∃ (hK : OrientedPDCode.positiveKink.toPDCode.IsPlanar)
      (hKm : OrientedPDCode.positiveKink.mirror.toPDCode.IsPlanar),
      Module.finrank ℚ (OrientedPDCode.positiveKink.mirror.khovanovHomology hKm ℚ 0 1) = 1 ∧
        Nontrivial (OrientedPDCode.positiveKink.mirror.khovanovHomology hKm ℚ 0 1) ∧
        Module.finrank ℚ (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 0 (-1) →ₗ[ℚ] ℚ) = 1 ∧
        IsZero (OrientedPDCode.positiveKink.mirror.khovanovHomology hKm ℚ 1 1) ∧
        Module.finrank ℚ (OrientedPDCode.positiveKink.mirror.khovanovHomology hKm ℚ 1 1) = 0 := by
  obtain ⟨hK, hRankOrig, _⟩ := OrientedPDCode.nontrivial_khovanovHomology_positiveKink_rat
  have hKm : OrientedPDCode.positiveKink.mirror.toPDCode.IsPlanar := by
    rw [OrientedPDCode.mirror_toPDCode]
    exact (PDCode.isPlanar_mirror _).2 hK
  obtain ⟨hDualEq, hMirrEq⟩ :=
    finrank_regradeInverseKhovanovDualFieldIso OrientedPDCode.positiveKink hK hKm ℚ 0 1
  have h0 : (-0 : ℤ) = 0 := neg_zero
  rw [h0] at hDualEq hMirrEq
  have hRankMirr :
      Module.finrank ℚ (OrientedPDCode.positiveKink.mirror.khovanovHomology hKm ℚ 0 1) = 1 :=
    hMirrEq.trans hRankOrig
  have hRankDual :
      Module.finrank ℚ (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 0 (-1) →ₗ[ℚ] ℚ) = 1 :=
    hDualEq.symm.trans hRankMirr
  have hNontrivMirr :
      Nontrivial (OrientedPDCode.positiveKink.mirror.khovanovHomology hKm ℚ 0 1) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℚ _)
  have hPos : OrientedPDCode.positiveKink.mirror.positiveCrossingCount = 0 := by
    rw [OrientedPDCode.positiveCrossingCount_mirror, OrientedPDCode.negativeCrossingCount_def]
    simp [OrientedPDCode.crossingSign_positiveKink]
  have hZero : IsZero (OrientedPDCode.positiveKink.mirror.khovanovHomology hKm ℚ 1 1) :=
    OrientedPDCode.isZero_khovanovHomology_of_cochain_notMem_Icc
      OrientedPDCode.positiveKink.mirror hKm ℚ (i := 1) (by rw [hPos]; simp) 1
  have _ : Subsingleton (OrientedPDCode.positiveKink.mirror.khovanovHomology hKm ℚ 1 1) :=
    ModuleCat.isZero_iff_subsingleton.mp hZero
  exact ⟨hK, hKm, hRankMirr, hNontrivMirr, hRankDual, hZero, Module.finrank_zero_of_subsingleton⟩

end Witnesses

end RegradeAndFieldDual

end KnotTheory.KhovanovSkeinMirrorInterop
