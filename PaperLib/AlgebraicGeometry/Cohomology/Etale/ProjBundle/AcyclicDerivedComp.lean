/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.DerivedPlusAdj
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# Acyclic Complexes and Derived Composition on $D^+$

Following A. Grothendieck (*Tohoku Math. J.* **9** (1957), Ch. V) and R. Hartshorne (*Residues
and Duality*, LNM **20**, Ch. I, §5), this module proves that the right-derived unit morphism
`F.rightDerivedFunctorPlusUnit.app K` is an isomorphism in `DerivedCategory.Plus D` for every
bounded-below complex `K` of `F`-acyclic objects (for a left-exact additive functor `F`), and
deduces general right-derived composition isomorphisms on $D^+$ together with their compatibility
with `singlePlusRightDerivedComparison`.

## Main results
1. `isIso_rightDerivedFunctorPlusUnit_of_acyclic`: `F.rightDerivedFunctorPlusUnit.app K` is an
   isomorphism for any bounded-below complex `K` of `F`-acyclic objects.
2. `rightDerivedFunctorPlusCompAcyclicIso` and `singlePlusRightDerivedComparison_comp_acyclic_left`:
   derived composition when the first functor maps injectives to acyclic objects.
3. `rightDerivedFunctorPlusCompExactRightIso` and
   `singlePlusRightDerivedComparison_comp_exact_right`: derived composition when the second
   functor is exact.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Abelian
  CategoryTheory.Triangulated CategoryTheory.Pretriangulated PaperLib
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.DerivedPlusAdj
open scoped ZeroObject

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AcyclicDerivedComp

private lemma isIso_iff_of_eq {C : Type*} [Category* C] {X Y : C} {f g : X ⟶ Y} (h : f = g) :
    IsIso f ↔ IsIso g :=
  h ▸ Iff.rfl

private lemma isStrictlyGE_of_lt {C : Type*} [Category* C] [Preadditive C]
    (K : CochainComplex C ℤ) (a : ℤ) (h : ∀ i : ℤ, i < a → IsZero (K.X i)) :
    K.IsStrictlyGE a :=
  ⟨fun i hi ↦ h i <| by
    by_contra hlt; push Not at hlt
    exact hi (i - a).toNat (show a + ↑(i - a).toNat = i by omega)⟩

private lemma isStrictlyGE_map_of_isStrictlyGE {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj K) a :=
  isStrictlyGE_of_lt ((F.mapHomologicalComplex (.up ℤ)).obj K) a fun i hi ↦
    F.map_isZero (K.isZero_of_isStrictlyGE a i hi)

private lemma isGE_Q_of_isStrictlyGE {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    (M : CochainComplex.Plus E) (c : ℤ) [M.obj.IsStrictlyGE c] :
    (DerivedCategory.Plus.Q.obj M).IsGE c := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]; dsimp [DerivedCategory.Plus.Q]; infer_instance

private def stupidTruncGE {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (n : ℤ) : CochainComplex C ℤ where
  X i := if n ≤ i then K.X i else 0
  d i j := if hi : n ≤ i then if hj : n ≤ j then
    eqToHom (by simp [hi]) ≫ K.d i j ≫ eqToHom (by simp [hj]) else 0 else 0
  shape i j hij := by
    by_cases hi : n ≤ i <;> by_cases hj : n ≤ j <;> simp [hi, hj, K.shape i j hij]
  d_comp_d' i j k _ _ := by
    by_cases hi : n ≤ i <;> by_cases hj : n ≤ j <;> by_cases hk : n ≤ k <;>
      simp [hi, hj, hk, K.d_comp_d_assoc]

private def stupidTruncLT {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (n : ℤ) : CochainComplex C ℤ where
  X i := if i < n then K.X i else 0
  d i j := if hi : i < n then if hj : j < n then
    eqToHom (by simp [hi]) ≫ K.d i j ≫ eqToHom (by simp [hj]) else 0 else 0
  shape i j hij := by
    by_cases hi : i < n <;> by_cases hj : j < n <;> simp [hi, hj, K.shape i j hij]
  d_comp_d' i j k _ _ := by
    by_cases hi : i < n <;> by_cases hj : j < n <;> by_cases hk : k < n <;>
      simp [hi, hj, hk, K.d_comp_d_assoc]

private lemma stupidTruncGE_isStrictlyGE {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (n : ℤ) : (stupidTruncGE K n).IsStrictlyGE n :=
  isStrictlyGE_of_lt _ n fun i hi ↦ by
    dsimp [stupidTruncGE]; simp only [show ¬ n ≤ i by omega, ↓reduceIte]; exact isZero_zero C

private lemma stupidTruncLT_isStrictlyGE {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (n a : ℤ) [K.IsStrictlyGE a] :
    (stupidTruncLT K n).IsStrictlyGE a :=
  isStrictlyGE_of_lt _ a fun i hi ↦ by
    dsimp [stupidTruncLT]; split_ifs
    · exact K.isZero_of_isStrictlyGE a i hi
    · exact isZero_zero C

private abbrev stupidTruncShortComplex {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (n : ℤ) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk
    ({ f i := if hi : n ≤ i then eqToHom (by simp [stupidTruncGE, hi]) else 0
       comm' i j hij := by
         have hij' : i + 1 = j := hij
         by_cases hi : n ≤ i <;> by_cases hj : n ≤ j
         · change (if h : n ≤ i then eqToHom _ else 0) ≫ K.d i j =
             (if hi' : n ≤ i then if hj' : n ≤ j then
               eqToHom _ ≫ K.d i j ≫ eqToHom _ else 0 else 0) ≫
             (if h : n ≤ j then eqToHom _ else 0)
           simp only [hi, hj, ↓reduceDIte, assoc]
           have heq : (eqToHom (by simp [stupidTruncGE, hj] : K.X j = (stupidTruncGE K n).X j) ≫
               eqToHom (by simp [stupidTruncGE, hj] : (stupidTruncGE K n).X j = K.X j)) = 𝟙 _ := by
             rw [eqToHom_trans, eqToHom_refl]
           change eqToHom _ ≫ K.d i j =
             eqToHom _ ≫ K.d i j ≫
               eqToHom (by simp [stupidTruncGE, hj] : K.X j = (stupidTruncGE K n).X j) ≫
               eqToHom (by simp [stupidTruncGE, hj] : (stupidTruncGE K n).X j = K.X j)
           rw [heq, comp_id]
         · omega
         · change (if h : n ≤ i then eqToHom _ else 0) ≫ K.d i j =
             (if hi' : n ≤ i then if hj' : n ≤ j then
               eqToHom _ ≫ K.d i j ≫ eqToHom _ else 0 else 0) ≫
             (if h : n ≤ j then eqToHom _ else 0)
           simp only [hi, hj, ↓reduceDIte, zero_comp]
         · change (if h : n ≤ i then eqToHom _ else 0) ≫ K.d i j =
             (if hi' : n ≤ i then if hj' : n ≤ j then
               eqToHom _ ≫ K.d i j ≫ eqToHom _ else 0 else 0) ≫
             (if h : n ≤ j then eqToHom _ else 0)
           simp only [hi, hj, ↓reduceDIte, zero_comp] } :
      stupidTruncGE K n ⟶ K)
    ({ f i := if hi : i < n then eqToHom (by simp [stupidTruncLT, hi]) else 0
       comm' i j hij := by
         have hij' : i + 1 = j := hij
         by_cases hi : i < n <;> by_cases hj : j < n
         · change (if h : i < n then eqToHom _ else 0) ≫
             (if hi' : i < n then if hj' : j < n then
               eqToHom _ ≫ K.d i j ≫ eqToHom _ else 0 else 0) =
             K.d i j ≫ (if h : j < n then eqToHom _ else 0)
           simp only [hi, hj, ↓reduceDIte]
           have heq : (eqToHom (by simp [stupidTruncLT, hi] : K.X i = (stupidTruncLT K n).X i) ≫
               eqToHom (by simp [stupidTruncLT, hi] : (stupidTruncLT K n).X i = K.X i)) = 𝟙 _ := by
             rw [eqToHom_trans, eqToHom_refl]
           change eqToHom (by simp [stupidTruncLT, hi] : K.X i = (stupidTruncLT K n).X i) ≫
               eqToHom (by simp [stupidTruncLT, hi] : (stupidTruncLT K n).X i = K.X i) ≫
               K.d i j ≫ eqToHom _ = K.d i j ≫ eqToHom _
           rw [← assoc, heq, id_comp]
         · change (if h : i < n then eqToHom _ else 0) ≫
             (if hi' : i < n then if hj' : j < n then
               eqToHom _ ≫ K.d i j ≫ eqToHom _ else 0 else 0) =
             K.d i j ≫ (if h : j < n then eqToHom _ else 0)
           simp only [hi, hj, ↓reduceDIte, comp_zero]
         · omega
         · change (if h : i < n then eqToHom _ else 0) ≫
             (if hi' : i < n then if hj' : j < n then
               eqToHom _ ≫ K.d i j ≫ eqToHom _ else 0 else 0) =
             K.d i j ≫ (if h : j < n then eqToHom _ else 0)
           simp only [hi, hj, ↓reduceDIte, comp_zero] } :
      K ⟶ stupidTruncLT K n)
    (by
      ext i; simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      by_cases hi : n ≤ i <;> by_cases hj : i < n <;> first | omega | simp [hi, hj])

private def stupidTruncSplitting {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (n i : ℤ) :
    ((stupidTruncShortComplex K n).map (HomologicalComplex.eval C _ i)).Splitting := by
  by_cases hi : n ≤ i
  · have hnot : ¬ i < n := by omega
    refine
      { r := eqToHom (by simp [stupidTruncShortComplex, stupidTruncGE, hi])
        s := 0
        f_r := by
          change (if h : n ≤ i then eqToHom _ else 0) ≫ eqToHom _ = 𝟙 _
          simp only [hi, ↓reduceDIte, eqToHom_trans, eqToHom_refl]
        s_g := by
          have hZ : IsZero (((stupidTruncShortComplex K n).map
              (HomologicalComplex.eval C _ i)).X₃) := by
            dsimp [stupidTruncShortComplex, stupidTruncLT]
            simp only [hnot, ↓reduceIte]; exact isZero_zero C
          exact hZ.eq_of_src _ _
        id := by
          change eqToHom _ ≫ (if h : n ≤ i then eqToHom _ else 0) +
            (if h : i < n then eqToHom _ else 0) ≫ 0 = 𝟙 _
          simp only [hi, hnot, ↓reduceDIte, eqToHom_trans, eqToHom_refl, comp_zero, add_zero] }
  · have hlt : i < n := by omega
    refine
      { r := 0
        s := eqToHom (by simp [stupidTruncShortComplex, stupidTruncLT, hlt])
        f_r := by
          have hZ : IsZero (((stupidTruncShortComplex K n).map
              (HomologicalComplex.eval C _ i)).X₁) := by
            dsimp [stupidTruncShortComplex, stupidTruncGE]
            simp only [hi, ↓reduceIte]; exact isZero_zero C
          exact hZ.eq_of_src _ _
        s_g := by
          change eqToHom _ ≫ (if h : i < n then eqToHom _ else 0) = 𝟙 _
          simp only [hlt, ↓reduceDIte, eqToHom_trans, eqToHom_refl]
        id := by
          change 0 ≫ (if h : n ≤ i then eqToHom _ else 0) +
            (if h : i < n then eqToHom _ else 0) ≫ eqToHom _ = 𝟙 _
          simp only [hi, hlt, ↓reduceDIte, eqToHom_trans, eqToHom_refl, zero_comp, zero_add] }

private lemma isIso_rightDerivedFunctorPlusUnit_single {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] (p : ℤ) (X : C)
    (hX : ∀ q : ℕ, IsZero ((F.rightDerived (q + 1)).obj X)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app (singlePlusObj C p X)) := by
  let E0 := singlePlusObj C 0 X; let Ep := singlePlusObj C p X
  have h0 : IsIso (F.rightDerivedFunctorPlusUnit.app E0) := by
    have hcmp : IsIso (F.singleZeroRightDerivedFunctorPlusComparison.app X) :=
      F.isIso_singleZeroRightDerivedFunctorPlusComparison_app X hX
    let eF : singlePlusObj D 0 (F.obj X) ≅ F.mapCochainComplexPlus.obj E0 :=
      (CochainComplex.Plus.fullyFaithfulι D).preimageIso
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).symm.app X)
    let f1 := (singlePlusToQ D 0 (F.obj X)).hom
    let f2 := DerivedCategory.Plus.Q.map eF.hom
    let f3 := F.rightDerivedFunctorPlusUnit.app E0
    let f4 := F.rightDerivedFunctorPlus.map (singlePlusToQ C 0 X).inv
    have hcmp' : IsIso (f1 ≫ f2 ≫ f3 ≫ f4) :=
      (isIso_iff_of_eq (F.singleZeroRightDerivedFunctorPlusComparison_app X)).mp hcmp
    have h1 : IsIso (f2 ≫ f3 ≫ f4) := IsIso.of_isIso_comp_left f1 (f2 ≫ f3 ≫ f4)
    have h2 : IsIso (f3 ≫ f4) := IsIso.of_isIso_comp_left f2 (f3 ≫ f4)
    exact IsIso.of_isIso_comp_right f3 f4
  let eShift : E0⟦-p⟧ ≅ Ep := (CochainComplex.Plus.fullyFaithfulι C).preimageIso <|
    ((CochainComplex.Plus.ι C).commShiftIso (-p)).app E0 ≪≫
      ((CochainComplex.singleFunctors C).shiftIso (-p) p 0 (neg_add_cancel p)).app X
  have hsh : IsIso (F.rightDerivedFunctorPlusUnit.app (E0⟦-p⟧)) := by
    have hcs := NatTrans.shift_app F.rightDerivedFunctorPlusUnit (-p) E0
    let u1 := ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).commShiftIso (-p)).inv.app E0
    let u2 := F.rightDerivedFunctorPlusUnit.app (E0⟦-p⟧)
    let u3 := ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).commShiftIso (-p)).hom.app E0
    have hL : IsIso (u1 ≫ u2 ≫ u3) := by
      have : IsIso ((F.rightDerivedFunctorPlusUnit.app E0)⟦-p⟧') := inferInstance
      exact (isIso_iff_of_eq hcs).mp this
    have h1 : IsIso (u2 ≫ u3) := IsIso.of_isIso_comp_left u1 (u2 ≫ u3)
    exact IsIso.of_isIso_comp_right u2 u3
  have hnat := F.rightDerivedFunctorPlusUnit.naturality eShift.hom
  dsimp only [Functor.comp_map] at hnat
  have : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map eShift.hom) ≫
      F.rightDerivedFunctorPlusUnit.app Ep) := by rw [hnat]; infer_instance
  exact IsIso.of_isIso_comp_left
    (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map eShift.hom))
    (F.rightDerivedFunctorPlusUnit.app Ep)

/-- **Acyclic Complex Derived-Unit Isomorphism**: if `F : C ⥤ D` is additive and left exact, and
every term of `K : CochainComplex.Plus C` is `F`-acyclic, then `F.rightDerivedFunctorPlusUnit.app K`
is an isomorphism in $D^+(D)$. -/
theorem isIso_rightDerivedFunctorPlusUnit_of_acyclic {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] (K : CochainComplex.Plus C)
    (hK : ∀ (i : ℤ) (q : ℕ), IsZero ((F.rightDerived (q + 1)).obj (K.obj.X i))) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let Qh_C := DerivedCategory.Plus.Qh (C := C)
  let Qh_D := DerivedCategory.Plus.Qh (C := D)
  let qC := HomotopyCategory.Plus.quotient C
  let FQ := F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q
  let QRF := DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus
  let eQ_F : FQ ≅ qC ⋙ F.mapHomotopyCategoryPlus ⋙ Qh_D :=
    Functor.isoWhiskerLeft F.mapCochainComplexPlus (DerivedCategory.Plus.quotientCompQhIso D).symm
      ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.quotientCompMapHomotopyCategoryPlusIso.symm Qh_D ≪≫
      Functor.associator _ _ _
  let eQ_RF : QRF ≅ qC ⋙ Qh_C ⋙ F.rightDerivedFunctorPlus :=
    Functor.isoWhiskerRight (DerivedCategory.Plus.quotientCompQhIso C).symm
      F.rightDerivedFunctorPlus ≪≫ Functor.associator _ _ _
  have _ : NatTrans.CommShift eQ_F.hom ℤ := by dsimp [eQ_F]; infer_instance
  have _ : NatTrans.CommShift eQ_RF.hom ℤ := by dsimp [eQ_RF]; infer_instance
  have hTri (L : CochainComplex.Plus C) (n : ℤ) :
      ∃ (LGE LLT : CochainComplex.Plus C) (_ : LGE.obj = stupidTruncGE L.obj n)
        (_ : LLT.obj = stupidTruncLT L.obj n) (f1 : LGE ⟶ L) (f2 : L ⟶ LLT)
        (f3 : LLT ⟶ LGE⟦(1 : ℤ)⟧),
        Triangle.mk (FQ.map f1) (FQ.map f2)
          (FQ.map f3 ≫ (FQ.commShiftIso (1 : ℤ)).hom.app LGE) ∈
            distTriang (DerivedCategory.Plus D) ∧
        Triangle.mk (QRF.map f1) (QRF.map f2)
          (QRF.map f3 ≫ (QRF.commShiftIso (1 : ℤ)).hom.app LGE) ∈
            distTriang (DerivedCategory.Plus D) := by
    obtain ⟨a, ha⟩ := L.property; have : L.obj.IsStrictlyGE a := ha
    let S := stupidTruncShortComplex L.obj n
    let σ := stupidTruncSplitting L.obj n
    let LGE : CochainComplex.Plus C := ⟨stupidTruncGE L.obj n, n, stupidTruncGE_isStrictlyGE _ n⟩
    let LLT : CochainComplex.Plus C :=
      ⟨stupidTruncLT L.obj n, a, stupidTruncLT_isStrictlyGE L.obj n a⟩
    let f1 : LGE ⟶ L := ObjectProperty.homMk (S.f : stupidTruncGE L.obj n ⟶ L.obj)
    let f2 : L ⟶ LLT := ObjectProperty.homMk (S.g : L.obj ⟶ stupidTruncLT L.obj n)
    let f3 : LLT ⟶ LGE⟦(1 : ℤ)⟧ :=
      (CochainComplex.Plus.fullyFaithfulι C).preimage <|
        (CochainComplex.homOfDegreewiseSplit S σ :
            stupidTruncLT L.obj n ⟶ (stupidTruncGE L.obj n)⟦(1 : ℤ)⟧) ≫
          ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app LGE
    let T : Triangle (HomotopyCategory.Plus C) :=
      Triangle.mk (qC.map f1) (qC.map f2) (qC.map f3 ≫ (qC.commShiftIso (1 : ℤ)).hom.app LGE)
    have hT : T ∈ distTriang (HomotopyCategory.Plus C) := by
      refine isomorphic_distinguished _
        (CochainComplex.trianglehOfDegreewiseSplit_distinguished S σ) _ ?_
      refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change (HomotopyCategory.quotient C (.up ℤ)).map S.f ≫ 𝟙 _ =
            𝟙 _ ≫ (HomotopyCategory.quotient C (.up ℤ)).map S.f
          rw [comp_id, id_comp])
        (by
          change (HomotopyCategory.quotient C (.up ℤ)).map S.g ≫ 𝟙 _ =
            𝟙 _ ≫ (HomotopyCategory.quotient C (.up ℤ)).map S.g
          rw [comp_id, id_comp]) ?_
      change ((HomotopyCategory.Plus.ι C).map ((HomotopyCategory.Plus.quotient C).map f3 ≫
            ((HomotopyCategory.Plus.quotient C).commShiftIso (1 : ℤ)).hom.app LGE) ≫
          ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).hom.app
            ((HomotopyCategory.Plus.quotient C).obj LGE)) ≫
          (𝟙 ((HomotopyCategory.quotient C (.up ℤ)).obj LGE.obj))⟦(1 : ℤ)⟧' =
        𝟙 _ ≫ (HomotopyCategory.quotient C (.up ℤ)).map (CochainComplex.homOfDegreewiseSplit S σ) ≫
          ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (1 : ℤ)).hom.app LGE.obj
      have hid1 : (𝟙 ((HomotopyCategory.quotient C (.up ℤ)).obj LGE.obj))⟦(1 : ℤ)⟧' = 𝟙 _ :=
        (shiftFunctor (HomotopyCategory C (.up ℤ)) (1 : ℤ)).map_id _
      rw [hid1]
      change ((HomotopyCategory.Plus.ι C).map ((HomotopyCategory.Plus.quotient C).map f3 ≫
            ((HomotopyCategory.Plus.quotient C).commShiftIso (1 : ℤ)).hom.app LGE) ≫
          ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).hom.app
            ((HomotopyCategory.Plus.quotient C).obj LGE)) ≫ 𝟙 _ =
        𝟙 _ ≫ (HomotopyCategory.quotient C (.up ℤ)).map (CochainComplex.homOfDegreewiseSplit S σ) ≫
          ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (1 : ℤ)).hom.app LGE.obj
      rw [comp_id, id_comp, (HomotopyCategory.Plus.ι C).map_comp, assoc]
      have hmap : (HomotopyCategory.Plus.ι C).map ((HomotopyCategory.Plus.quotient C).map f3) =
          (HomotopyCategory.quotient C (.up ℤ)).map ((CochainComplex.Plus.ι C).map f3) := rfl
      rw [hmap, Functor.FullyFaithful.map_preimage, Functor.map_comp, assoc]
      congr 1
      have hcomm := NatTrans.shift_app_comm
        (HomotopyCategory.Plus.quotientCompιIso C).hom (1 : ℤ) LGE
      rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hcomm
      have hid1' : (𝟙 ((HomotopyCategory.Plus.ι C).obj
          ((HomotopyCategory.Plus.quotient C).obj LGE)))⟦(1 : ℤ)⟧' = 𝟙 _ :=
        (shiftFunctor (HomotopyCategory C (.up ℤ)) (1 : ℤ)).map_id _
      change ((HomotopyCategory.Plus.ι C).map _ ≫ _) ≫ (𝟙 _)⟦(1 : ℤ)⟧' =
        𝟙 _ ≫ _ ≫ _ at hcomm
      rw [hid1', comp_id, id_comp] at hcomm
      rw [hcomm, ← (HomotopyCategory.quotient C (.up ℤ)).map_comp_assoc, Iso.inv_hom_id_app]
      change (HomotopyCategory.quotient C (.up ℤ)).map (𝟙 _) ≫ _ = _
      rw [(HomotopyCategory.quotient C (.up ℤ)).map_id, id_comp]; rfl
    let mkDist (G : CochainComplex.Plus C ⥤ DerivedCategory.Plus D)
        (H : HomotopyCategory.Plus C ⥤ DerivedCategory.Plus D)
        [G.CommShift ℤ] [H.CommShift ℤ] [H.IsTriangulated]
        (e : G ≅ qC ⋙ H) [NatTrans.CommShift e.hom ℤ] :
        Triangle.mk (G.map f1) (G.map f2) (G.map f3 ≫ (G.commShiftIso (1 : ℤ)).hom.app LGE) ∈
          distTriang (DerivedCategory.Plus D) := by
      refine isomorphic_distinguished _ (H.map_distinguished T hT) _ ?_
      refine (Triangle.isoMk (H.mapTriangle.obj T)
        (Triangle.mk (G.map f1) (G.map f2) (G.map f3 ≫ (G.commShiftIso (1 : ℤ)).hom.app LGE))
        (e.symm.app LGE) (e.symm.app L) (e.symm.app LLT)
        (by dsimp [T]; exact e.inv.naturality f1)
        (by dsimp [T]; exact e.inv.naturality f2) ?_).symm
      dsimp [T]
      rw [H.map_comp, assoc]
      have hnat := e.inv.naturality f3
      dsimp only [Functor.comp_map] at hnat
      have hsh := NatTrans.shift_app_comm e.inv (1 : ℤ) LGE
      rw [Functor.commShiftIso_comp_hom_app] at hsh
      rw [assoc, ← assoc (H.map ((qC.commShiftIso (1 : ℤ)).hom.app LGE)), hsh, ← assoc, hnat,
        assoc]
    exact ⟨LGE, LLT, rfl, rfl, f1, f2, f3,
      mkDist FQ (F.mapHomotopyCategoryPlus ⋙ Qh_D) eQ_F,
      mkDist QRF (Qh_C ⋙ F.rightDerivedFunctorPlus) eQ_RF⟩
  let mkMor {LGE L LLT : CochainComplex.Plus C} (f1 : LGE ⟶ L) (f2 : L ⟶ LLT)
      (f3 : LLT ⟶ LGE⟦(1 : ℤ)⟧) :
      Triangle.mk (FQ.map f1) (FQ.map f2) (FQ.map f3 ≫ (FQ.commShiftIso (1 : ℤ)).hom.app LGE) ⟶
        Triangle.mk (QRF.map f1) (QRF.map f2)
          (QRF.map f3 ≫ (QRF.commShiftIso (1 : ℤ)).hom.app LGE) :=
    { hom₁ := F.rightDerivedFunctorPlusUnit.app LGE
      hom₂ := F.rightDerivedFunctorPlusUnit.app L
      hom₃ := F.rightDerivedFunctorPlusUnit.app LLT
      comm₁ := F.rightDerivedFunctorPlusUnit.naturality f1
      comm₂ := F.rightDerivedFunctorPlusUnit.naturality f2
      comm₃ := by
        dsimp only [Triangle.mk_obj₁, Triangle.mk_obj₃, Triangle.mk_mor₃]
        have h1 := F.rightDerivedFunctorPlusUnit.naturality f3
        have h2 := NatTrans.shift_app_comm F.rightDerivedFunctorPlusUnit (1 : ℤ) LGE
        rw [assoc]
        change (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map f3 ≫ _ = _
        rw [h2, ← assoc, h1, assoc] }
  have hBdd : ∀ (len : ℕ) (a : ℤ) (L : CochainComplex.Plus C),
      (∀ i, i < a → IsZero (L.obj.X i)) → (∀ i, a + (len : ℤ) ≤ i → IsZero (L.obj.X i)) →
      (∀ (i : ℤ) (q : ℕ), IsZero ((F.rightDerived (q + 1)).obj (L.obj.X i))) →
      IsIso (F.rightDerivedFunctorPlusUnit.app L) := by
    intro len; induction len with
    | zero =>
      intro a L hlt hge _
      have hXi (i : ℤ) : IsZero (L.obj.X i) := by
        by_cases hi : i < a
        · exact hlt i hi
        · exact hge i (by omega)
      have hZ : IsZero L := by
        rw [IsZero.iff_id_eq_zero]; ext i; exact (hXi i).eq_of_src _ _
      have hZ_F : IsZero (F.mapCochainComplexPlus.obj L) := by
        rw [IsZero.iff_id_eq_zero]; ext i; exact (F.map_isZero (hXi i)).eq_of_src _ _
      have hZ1 : IsZero (FQ.obj L) := DerivedCategory.Plus.Q.map_isZero hZ_F
      have hZ2 : IsZero (QRF.obj L) :=
        F.rightDerivedFunctorPlus.map_isZero (DerivedCategory.Plus.Q.map_isZero hZ)
      exact ⟨⟨0, hZ1.eq_of_src _ _, hZ2.eq_of_src _ _⟩⟩
    | succ len ih =>
      intro a L hlt hge hL
      obtain ⟨LGE, LLT, hGE_eq, hLT_eq, f1, f2, f3, hT₁, hT₂⟩ := hTri L (a + 1)
      have hIsoGE : IsIso (F.rightDerivedFunctorPlusUnit.app LGE) := by
        refine ih (a + 1) LGE ?_ ?_ ?_
        · intro i hi; rw [hGE_eq]; dsimp [stupidTruncGE]
          simp only [show ¬ a + 1 ≤ i by omega, ↓reduceIte]; exact isZero_zero C
        · intro i hi; rw [hGE_eq]; dsimp [stupidTruncGE]; split_ifs
          · exact hge i (by omega)
          · exact isZero_zero C
        · intro i q; rw [hGE_eq]; dsimp [stupidTruncGE]; split_ifs
          · exact hL i q
          · exact Functor.map_isZero _ (isZero_zero C)
      have hIsoLT : IsIso (F.rightDerivedFunctorPlusUnit.app LLT) := by
        have hComp (i : ℤ) :
            ((CochainComplex.Plus.ι C).obj (singlePlusObj C a (L.obj.X a))).X i ≅ LLT.obj.X i := by
          by_cases hi : i = a
          · refine (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) a (L.obj.X a) i hi) ≪≫
              eqToIso ?_
            rw [hLT_eq, hi]; simp only [stupidTruncLT, show a < a + 1 by omega, ↓reduceIte]
          · refine (HomologicalComplex.isZero_single_obj_X (.up ℤ) a (L.obj.X a) i hi).iso ?_
            rw [hLT_eq]; dsimp [stupidTruncLT]; split_ifs with hia
            · exact hlt i (by omega)
            · exact isZero_zero C
        let eSin : singlePlusObj C a (L.obj.X a) ≅ LLT :=
          (CochainComplex.Plus.fullyFaithfulι C).preimageIso <|
            HomologicalComplex.Hom.isoOfComponents hComp fun i j hij ↦ by
              have hij' : i + 1 = j := hij
              by_cases hi : i = a
              · subst hi
                have hZ : IsZero (LLT.obj.X j) := by
                  rw [hLT_eq]; dsimp [stupidTruncLT]
                  simp only [show ¬ j < i + 1 by omega, ↓reduceIte]; exact isZero_zero C
                exact hZ.eq_of_tgt _ _
              · have hZ : IsZero (((CochainComplex.singleFunctor C a).obj (L.obj.X a)).X i) :=
                  HomologicalComplex.isZero_single_obj_X (.up ℤ) a (L.obj.X a) i hi
                exact hZ.eq_of_src _ _
        have hSin : IsIso (F.rightDerivedFunctorPlusUnit.app (singlePlusObj C a (L.obj.X a))) :=
          isIso_rightDerivedFunctorPlusUnit_single F a (L.obj.X a) (hL a)
        have hnat := F.rightDerivedFunctorPlusUnit.naturality eSin.hom
        dsimp only [Functor.comp_map] at hnat
        have : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map eSin.hom) ≫
            F.rightDerivedFunctorPlusUnit.app LLT) := by rw [hnat]; infer_instance
        exact IsIso.of_isIso_comp_left
          (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map eSin.hom))
          (F.rightDerivedFunctorPlusUnit.app LLT)
      exact Pretriangulated.isIso₂_of_isIso₁₃ (mkMor f1 f2 f3) hT₁ hT₂ hIsoGE hIsoLT
  obtain ⟨a, ha⟩ := K.property; have : K.obj.IsStrictlyGE a := ha
  rw [DerivedCategory.Plus.isIso_iff]; intro m
  by_cases hm : m < a
  · have hZ1 : IsZero ((DerivedCategory.Plus.homologyFunctor D m).obj (FQ.obj K)) := by
      have : (F.mapCochainComplexPlus.obj K).obj.IsStrictlyGE a :=
        isStrictlyGE_map_of_isStrictlyGE F K.obj a
      have : (FQ.obj K).IsGE a := isGE_Q_of_isStrictlyGE (F.mapCochainComplexPlus.obj K) a
      exact DerivedCategory.Plus.isZero_homology_of_isGE (FQ.obj K) a m hm
    have hZ2 : IsZero ((DerivedCategory.Plus.homologyFunctor D m).obj (QRF.obj K)) := by
      have := isGE_Q_of_isStrictlyGE K a
      obtain ⟨I, hI, ⟨eI⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso
        (DerivedCategory.Plus.Q.obj K) a
      let I₀ := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
      have : I₀.obj.IsStrictlyGE a := isStrictlyGE_map_of_isStrictlyGE (InjectiveObject.ι C) I.obj a
      have : (F.mapCochainComplexPlus.obj I₀).obj.IsStrictlyGE a :=
        isStrictlyGE_map_of_isStrictlyGE F I₀.obj a
      have hIso : DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I₀) ≅ QRF.obj K :=
        asIso (F.rightDerivedFunctorPlusUnit.app I₀) ≪≫ F.rightDerivedFunctorPlus.mapIso eI
      have hGE : (QRF.obj K).IsGE a := by
        rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
        have : DerivedCategory.TStructure.t.IsGE (DerivedCategory.Plus.ι.obj
            (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I₀))) a :=
          (DerivedCategory.Plus.isGE_ι_obj_iff _ a).mpr (isGE_Q_of_isStrictlyGE _ a)
        exact DerivedCategory.TStructure.t.isGE_of_iso (DerivedCategory.Plus.ι.mapIso hIso) a
      exact DerivedCategory.Plus.isZero_homology_of_isGE (QRF.obj K) a m hm
    exact ⟨⟨0, hZ1.eq_of_src _ _, hZ2.eq_of_src _ _⟩⟩
  · let n : ℤ := m + 2
    obtain ⟨KGE, KLT, hGE_eq, hLT_eq, f1, f2, f3, hT₁, hT₂⟩ := hTri K n
    have hIsoLT : IsIso (F.rightDerivedFunctorPlusUnit.app KLT) := by
      refine hBdd ((n - a).toNat) a KLT ?_ ?_ ?_
      · intro i hi; rw [hLT_eq]; dsimp [stupidTruncLT]; split_ifs
        · exact K.obj.isZero_of_isStrictlyGE a i hi
        · exact isZero_zero C
      · intro i hi; rw [hLT_eq]; dsimp [stupidTruncLT]
        simp only [show ¬ i < n by omega, ↓reduceIte]; exact isZero_zero C
      · intro i q; rw [hLT_eq]; dsimp [stupidTruncLT]; split_ifs
        · exact hK i q
        · exact Functor.map_isZero _ (isZero_zero C)
    have hGE_Z : ∀ (X : DerivedCategory.Plus D) [X.IsGE n] (r : ℤ), r < n →
        IsZero ((DerivedCategory.Plus.homologyFunctor D r).obj X) := fun X _ r hr ↦
      DerivedCategory.Plus.isZero_homology_of_isGE X n r hr
    have hKGE_F : (FQ.obj KGE).IsGE n := by
      have : KGE.obj.IsStrictlyGE n := by rw [hGE_eq]; exact stupidTruncGE_isStrictlyGE K.obj n
      have : (F.mapCochainComplexPlus.obj KGE).obj.IsStrictlyGE n :=
        isStrictlyGE_map_of_isStrictlyGE F KGE.obj n
      exact isGE_Q_of_isStrictlyGE (F.mapCochainComplexPlus.obj KGE) n
    have hKGE_RF : (QRF.obj KGE).IsGE n := by
      have : KGE.obj.IsStrictlyGE n := by rw [hGE_eq]; exact stupidTruncGE_isStrictlyGE K.obj n
      have := isGE_Q_of_isStrictlyGE KGE n
      obtain ⟨I, hI, ⟨eI⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso
        (DerivedCategory.Plus.Q.obj KGE) n
      let I₀ := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
      have : I₀.obj.IsStrictlyGE n := isStrictlyGE_map_of_isStrictlyGE (InjectiveObject.ι C) I.obj n
      have : (F.mapCochainComplexPlus.obj I₀).obj.IsStrictlyGE n :=
        isStrictlyGE_map_of_isStrictlyGE F I₀.obj n
      have : DerivedCategory.TStructure.t.IsGE (DerivedCategory.Plus.ι.obj
          (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I₀))) n :=
        (DerivedCategory.Plus.isGE_ι_obj_iff _ n).mpr (isGE_Q_of_isStrictlyGE _ n)
      let eIso : DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I₀) ≅ QRF.obj KGE :=
        asIso (F.rightDerivedFunctorPlusUnit.app I₀) ≪≫ F.rightDerivedFunctorPlus.mapIso eI
      rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
      exact DerivedCategory.TStructure.t.isGE_of_iso (DerivedCategory.Plus.ι.mapIso eIso) n
    let Hm := DerivedCategory.Plus.homologyFunctor D m
    have hMor2_iso : ∀ {T' : Triangle (DerivedCategory.Plus D)} (hT' : T' ∈ distTriang _)
        [T'.obj₁.IsGE n], IsIso (Hm.map T'.mor₂) := fun {T'} hT' _ ↦ by
      have hTD := DerivedCategory.Plus.ι.map_distinguished T' hT'
      have hMono : Mono (Hm.map T'.mor₂) :=
        (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hTD m).2
          ((hGE_Z T'.obj₁ m (by omega)).eq_of_src _ _)
      have hEpi : Epi (Hm.map T'.mor₂) :=
        (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hTD m (m + 1) rfl).2
          ((hGE_Z T'.obj₁ (m + 1) (by omega)).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi _
    have h1I : IsIso (Hm.map (FQ.map f2)) := by
      have : (Triangle.mk (FQ.map f1) (FQ.map f2)
          (FQ.map f3 ≫ (FQ.commShiftIso (1 : ℤ)).hom.app KGE)).obj₁.IsGE n := hKGE_F
      exact hMor2_iso hT₁
    have h2I : IsIso (Hm.map (QRF.map f2)) := by
      have : (Triangle.mk (QRF.map f1) (QRF.map f2)
          (QRF.map f3 ≫ (QRF.commShiftIso (1 : ℤ)).hom.app KGE)).obj₁.IsGE n := hKGE_RF
      exact hMor2_iso hT₂
    have hcomm := congrArg Hm.map (mkMor f1 f2 f3).comm₂
    dsimp only [mkMor, Triangle.mk_mor₂] at hcomm
    rw [Hm.map_comp, Hm.map_comp] at hcomm
    have hCompI : IsIso (Hm.map (F.rightDerivedFunctorPlusUnit.app K) ≫ Hm.map (QRF.map f2)) := by
      rw [← hcomm]; infer_instance
    exact IsIso.of_isIso_comp_right (Hm.map (F.rightDerivedFunctorPlusUnit.app K))
      (Hm.map (QRF.map f2))

private def mapCochainComplexPlusCompIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    (e : F ⋙ G ≅ H) :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ H.mapCochainComplexPlus :=
  ((CochainComplex.Plus.fullyFaithfulι E).whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F.mapCochainComplexPlus G.mapCochainComplexPlusCompι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapCochainComplexPlusCompι _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CochainComplex.Plus.ι C) (Functor.mapHomologicalComplexCompIso e _) ≪≫
      H.mapCochainComplexPlusCompι.symm

/-- Generalized right-derived composition isomorphism on $D^+$ when `F₁₂` sends injectives to
`F₂₃`-acyclic objects and `F₂₃` is left exact. -/
def rightDerivedFunctorPlusCompAcyclicIso {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [EnoughInjectives C₁]
    [EnoughInjectives C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F₁₂ : C₁ ⥤ C₂) (F₂₃ : C₂ ⥤ C₃) (F₁₃ : C₁ ⥤ C₃) [F₁₂.Additive] [F₂₃.Additive]
    [PreservesFiniteLimits F₂₃] [F₁₃.Additive]
    (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) (RF₁₂ : DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂)
    (α₁₂ : F₁₂.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶ DerivedCategory.Plus.Q ⋙ RF₁₂)
    (hα₁₂ : ∀ L : CochainComplex.Plus (InjectiveObject C₁),
      IsIso (α₁₂.app ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj L)))
    (hAcyc : ∀ I : C₁, Injective I → ∀ q : ℕ, IsZero ((F₂₃.rightDerived (q + 1)).obj (F₁₂.obj I))) :
    F₁₃.rightDerivedFunctorPlus ≅ RF₁₂ ⋙ F₂₃.rightDerivedFunctorPlus := by
  let ePlus := mapCochainComplexPlusCompIso F₁₂ F₂₃ F₁₃ e
  let τ : F₁₃.rightDerivedFunctorPlus ⟶ RF₁₂ ⋙ F₂₃.rightDerivedFunctorPlus :=
    Functor.natTransOfIsRightDerivedFunctorComp ePlus DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₁) α₁₂
      F₂₃.rightDerivedFunctorPlusUnit F₁₃.rightDerivedFunctorPlusUnit
  have _ (K : DerivedCategory.Plus C₁) : IsIso (τ.app K) := by
    obtain ⟨n, hn⟩ := K.property; have : K.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff K n).mp hn
    obtain ⟨L, _, ⟨eL⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
    let L₁ := (InjectiveObject.ι C₁).mapCochainComplexPlus.obj L
    have h23 : IsIso (F₂₃.rightDerivedFunctorPlusUnit.app (F₁₂.mapCochainComplexPlus.obj L₁)) :=
      isIso_rightDerivedFunctorPlusUnit_of_acyclic F₂₃ (F₁₂.mapCochainComplexPlus.obj L₁)
        fun i q ↦ hAcyc _ (L.obj.X i).property q
    have hQL : IsIso (τ.app (DerivedCategory.Plus.Q.obj L₁)) :=
      Functor.isIso_natTransOfIsRightDerivedFunctorComp_app ePlus DerivedCategory.Plus.Q
        DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₁) α₁₂
        F₂₃.rightDerivedFunctorPlusUnit F₁₃.rightDerivedFunctorPlusUnit L₁ inferInstance (hα₁₂ L)
        h23
    have : IsIso (F₁₃.rightDerivedFunctorPlus.map eL.hom ≫ τ.app K) := by
      rw [τ.naturality eL.hom]; infer_instance
    exact IsIso.of_isIso_comp_left (F₁₃.rightDerivedFunctorPlus.map eL.hom) (τ.app K)
  have : IsIso τ := NatIso.isIso_of_isIso_app τ; exact asIso τ

/-- Compatibility of `rightDerivedFunctorPlusCompAcyclicIso` with `singlePlusRightDerivedComparison`
when the first functor is exact. -/
theorem singlePlusRightDerivedComparison_comp_acyclic_left {C₁ C₂ C₃ : Type*} [Category* C₁]
    [Category* C₂] [Category* C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [EnoughInjectives C₁]
    [EnoughInjectives C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (G : C₁ ⥤ C₂) (H : C₂ ⥤ C₃) (H' : C₁ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [H.Additive] [PreservesFiniteLimits H] [H'.Additive]
    (e : G ⋙ H ≅ H')
    (hAcyc : ∀ I : C₁, Injective I → ∀ q : ℕ, IsZero ((H.rightDerived (q + 1)).obj (G.obj I)))
    (p : ℤ) (X : C₁) :
    singlePlusRightDerivedComparison H' p X ≫
        (rightDerivedFunctorPlusCompAcyclicIso G H H' e (mapDerivedCategoryPlus G)
          (mapDerivedCategoryPlusFactors G).hom (fun _ ↦ inferInstance) hAcyc).hom.app
            ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) =
      (DerivedCategory.Plus.singleFunctor C₃ p).map (e.inv.app X) ≫
        singlePlusRightDerivedComparison H p (G.obj X) ≫
        H.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso G p).inv.app X) := by
  let E_p := singlePlusObj C₁ p X; let GE_p := singlePlusObj C₂ p (G.obj X)
  let φG : GE_p ⟶ G.mapCochainComplexPlus.obj E_p :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app X)
  let ψH' : singlePlusObj C₃ p (H'.obj X) ⟶ H'.mapCochainComplexPlus.obj E_p :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) p).inv.app X)
  let ψH : singlePlusObj C₃ p (H.obj (G.obj X)) ⟶ H.mapCochainComplexPlus.obj GE_p :=
    ObjectProperty.homMk
      ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) p).inv.app (G.obj X))
  let eComp := rightDerivedFunctorPlusCompAcyclicIso G H H' e (mapDerivedCategoryPlus G)
    (mapDerivedCategoryPlusFactors G).hom (fun _ ↦ inferInstance) hAcyc
  let ePlus := mapCochainComplexPlusCompIso G H H' e
  have hQφG := singlePlus_Q_mapDerivedCategoryPlusFactors G p X
  have hφ : ψH' ≫ ePlus.inv.app E_p =
      (ObjectProperty.homMk ((CochainComplex.singleFunctor C₃ p).map (e.inv.app X)) :
          singlePlusObj C₃ p (H'.obj X) ⟶ singlePlusObj C₃ p (H.obj (G.obj X))) ≫
        ψH ≫ H.mapCochainComplexPlus.map φG := by
    ext k : 2; by_cases hk : k = p
    · subst hk
      change ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) k).inv.app X).f k ≫
          (ePlus.inv.app E_p).hom.f k = _
      have hePlus : (ePlus.inv.app E_p).hom =
          ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.app E_p.obj) := by
        change (CochainComplex.Plus.ι C₃).map (ePlus.inv.app E_p) = _
        dsimp only [ePlus, mapCochainComplexPlusCompIso]; simp [assoc]; rfl
      rw [hePlus]
      let sX := HomologicalComplex.singleObjXSelf (.up ℤ) k X
      let sHX := HomologicalComplex.singleObjXSelf (.up ℤ) k (H'.obj X)
      have hnat := e.inv.naturality sX.inv; dsimp only [Functor.comp_map] at hnat
      have hL : ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) k).inv.app X).f k ≫
          e.inv.app (E_p.obj.X k) = sHX.hom ≫ e.inv.app X ≫ H.map (G.map sX.inv) :=
        (congrArg (· ≫ e.inv.app (E_p.obj.X k))
          (HomologicalComplex.singleMapHomologicalComplex_inv_app_self H' (.up ℤ) k X)).trans <|
          (assoc _ _ _).trans (congrArg (sHX.hom ≫ ·) hnat)
      have hR : ((HomologicalComplex.single C₃ (.up ℤ) k).map (e.inv.app X)).f k ≫
          ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) k).inv.app (G.obj X)).f k ≫
          H.map (((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) k).inv.app X).f k) =
          sHX.hom ≫ e.inv.app X ≫ H.map (G.map sX.inv) := by
        rw [HomologicalComplex.single_map_f_self,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
        dsimp only [Functor.comp_obj]; simp [H.map_comp]; rfl
      exact hL.trans hR.symm
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) p _ k hk).eq_of_src _ _
  have hcomp_app : H'.rightDerivedFunctorPlusUnit.app E_p ≫
      eComp.hom.app (DerivedCategory.Plus.Q.obj E_p) =
      DerivedCategory.Plus.Q.map (ePlus.inv.app E_p) ≫
        H.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj E_p) ≫
        H.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusFactors G).hom.app E_p) :=
    Functor.comp_natTransOfIsRightDerivedFunctorComp_app ePlus DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C₁)
      (mapDerivedCategoryPlusFactors G).hom H.rightDerivedFunctorPlusUnit
      H'.rightDerivedFunctorPlusUnit E_p
  have hnatE := eComp.hom.naturality (singlePlusToQ C₁ p X).inv
  have hnatH := H.rightDerivedFunctorPlusUnit.naturality φG
  dsimp only [Functor.comp_map] at hnatE hnatH
  have hDefH' : singlePlusRightDerivedComparison H' p X =
      (singlePlusToQ C₃ p (H'.obj X)).hom ≫ DerivedCategory.Plus.Q.map ψH' ≫
        H'.rightDerivedFunctorPlusUnit.app E_p ≫
        H'.rightDerivedFunctorPlus.map (singlePlusToQ C₁ p X).inv := rfl
  have hDefH : singlePlusRightDerivedComparison H p (G.obj X) =
      (singlePlusToQ C₃ p (H.obj (G.obj X))).hom ≫ DerivedCategory.Plus.Q.map ψH ≫
        H.rightDerivedFunctorPlusUnit.app GE_p ≫
        H.rightDerivedFunctorPlus.map (singlePlusToQ C₂ p (G.obj X)).inv := rfl
  rw [hDefH', hDefH, assoc, assoc, assoc, hnatE, reassoc_of% hcomp_app,
    ← DerivedCategory.Plus.Q.map_comp_assoc, hφ, DerivedCategory.Plus.Q.map_comp_assoc,
    DerivedCategory.Plus.Q.map_comp_assoc, reassoc_of% hnatH, ← H.rightDerivedFunctorPlus.map_comp,
    ← H.rightDerivedFunctorPlus.map_comp, assoc, hQφG, H.rightDerivedFunctorPlus.map_comp,
    ← reassoc_of% (singlePlusToQ_hom_naturality (C := C₃) p (e.inv.app X)), assoc, assoc]

/-- Compatibility of right-derived composition when the second functor is exact:
`H'.rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus G`
for `F ⋙ G ≅ H'`. -/
def rightDerivedFunctorPlusCompExactRightIso {C₁ C₂ C₃ : Type*} [Category* C₁]
    [Category* C₂] [Category* C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [EnoughInjectives C₁]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H' : C₁ ⥤ C₃) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [H'.Additive] (e : F ⋙ G ≅ H') :
    H'.rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus G := by
  let ePlus := mapCochainComplexPlusCompIso F G H' e
  let G' := mapDerivedCategoryPlus G
  let β : H'.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (F.rightDerivedFunctorPlus ⋙ G') :=
    Functor.whiskerRight ePlus.inv _ ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F.mapCochainComplexPlus (mapDerivedCategoryPlusFactors G).hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight F.rightDerivedFunctorPlusUnit G' ≫
      (Functor.associator _ _ _).hom
  have hDerH' : (CochainComplex.Plus.localizerMorphism C₁).Derives
      (H'.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) :=
    CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus H'
  have _ : (F.rightDerivedFunctorPlus ⋙ G').IsRightDerivedFunctor β
      (CochainComplex.Plus.quasiIso C₁) :=
    hDerH'.isRightDerivedFunctor_of_isIso β fun L ↦ by
      dsimp only [β, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj]
      rw [id_comp, comp_id, id_comp]
      change IsIso (DerivedCategory.Plus.Q.map _ ≫ (mapDerivedCategoryPlusFactors G).hom.app _ ≫
        G'.map (F.rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj L)))
      infer_instance
  exact Functor.rightDerivedUnique H'.rightDerivedFunctorPlus (F.rightDerivedFunctorPlus ⋙ G')
    H'.rightDerivedFunctorPlusUnit β (CochainComplex.Plus.quasiIso C₁)

/-- Compatibility of `rightDerivedFunctorPlusCompExactRightIso` with
`singlePlusRightDerivedComparison`. -/
@[simp]
theorem singlePlusRightDerivedComparison_comp_exact_right {C₁ C₂ C₃ : Type*} [Category* C₁]
    [Category* C₂] [Category* C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [EnoughInjectives C₁]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H' : C₁ ⥤ C₃) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [H'.Additive] (e : F ⋙ G ≅ H')
    (p : ℤ) (X : C₁) :
    singlePlusRightDerivedComparison H' p X ≫
        (rightDerivedFunctorPlusCompExactRightIso F G H' e).hom.app
          ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) =
      (DerivedCategory.Plus.singleFunctor C₃ p).map (e.inv.app X) ≫
        (mapDerivedCategoryPlusSingleIso G p).inv.app (F.obj X) ≫
        (mapDerivedCategoryPlus G).map (singlePlusRightDerivedComparison F p X) := by
  let E_p := singlePlusObj C₁ p X; let FE_p := singlePlusObj C₂ p (F.obj X)
  let eComp := rightDerivedFunctorPlusCompExactRightIso F G H' e
  let ePlus := mapCochainComplexPlusCompIso F G H' e; let G' := mapDerivedCategoryPlus G
  let ψH' : singlePlusObj C₃ p (H'.obj X) ⟶ H'.mapCochainComplexPlus.obj E_p :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) p).inv.app X)
  let ψF : FE_p ⟶ F.mapCochainComplexPlus.obj E_p :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app X)
  let φG : singlePlusObj C₃ p (G.obj (F.obj X)) ⟶ G.mapCochainComplexPlus.obj FE_p :=
    ObjectProperty.homMk
      ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app (F.obj X))
  have hQφG := singlePlus_Q_mapDerivedCategoryPlusFactors G p (F.obj X)
  have hφ : ψH' ≫ ePlus.inv.app E_p =
      (ObjectProperty.homMk ((CochainComplex.singleFunctor C₃ p).map (e.inv.app X)) :
          singlePlusObj C₃ p (H'.obj X) ⟶ singlePlusObj C₃ p (G.obj (F.obj X))) ≫
        φG ≫ G.mapCochainComplexPlus.map ψF := by
    ext k : 2; by_cases hk : k = p
    · subst hk
      change ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) k).inv.app X).f k ≫
          (ePlus.inv.app E_p).hom.f k = _
      have hePlus : (ePlus.inv.app E_p).hom =
          ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.app E_p.obj) := by
        change (CochainComplex.Plus.ι C₃).map (ePlus.inv.app E_p) = _
        dsimp only [ePlus, mapCochainComplexPlusCompIso]; simp [assoc]; rfl
      rw [hePlus]
      let sX := HomologicalComplex.singleObjXSelf (.up ℤ) k X
      let sHX := HomologicalComplex.singleObjXSelf (.up ℤ) k (H'.obj X)
      have hnat := e.inv.naturality sX.inv; dsimp only [Functor.comp_map] at hnat
      have hL : ((HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) k).inv.app X).f k ≫
          e.inv.app (E_p.obj.X k) = sHX.hom ≫ e.inv.app X ≫ G.map (F.map sX.inv) :=
        (congrArg (· ≫ e.inv.app (E_p.obj.X k))
          (HomologicalComplex.singleMapHomologicalComplex_inv_app_self H' (.up ℤ) k X)).trans <|
          (assoc _ _ _).trans (congrArg (sHX.hom ≫ ·) hnat)
      have hR : ((HomologicalComplex.single C₃ (.up ℤ) k).map (e.inv.app X)).f k ≫
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) k).inv.app (F.obj X)).f k ≫
          G.map (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) k).inv.app X).f k) =
          sHX.hom ≫ e.inv.app X ≫ G.map (F.map sX.inv) := by
        rw [HomologicalComplex.single_map_f_self,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
        dsimp only [Functor.comp_obj]; simp [G.map_comp]; rfl
      exact hL.trans hR.symm
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) p _ k hk).eq_of_src _ _
  let β : H'.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (F.rightDerivedFunctorPlus ⋙ G') :=
    Functor.whiskerRight ePlus.inv _ ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F.mapCochainComplexPlus (mapDerivedCategoryPlusFactors G).hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight F.rightDerivedFunctorPlusUnit G' ≫
      (Functor.associator _ _ _).hom
  have hDerH' : (CochainComplex.Plus.localizerMorphism C₁).Derives
      (H'.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) :=
    CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus H'
  have _ : (F.rightDerivedFunctorPlus ⋙ G').IsRightDerivedFunctor β
      (CochainComplex.Plus.quasiIso C₁) :=
    hDerH'.isRightDerivedFunctor_of_isIso β fun L ↦ by
      dsimp only [β, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj]
      rw [id_comp, comp_id, id_comp]
      change IsIso (DerivedCategory.Plus.Q.map _ ≫ (mapDerivedCategoryPlusFactors G).hom.app _ ≫
        G'.map (F.rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj L)))
      infer_instance
  have hcomp_app : H'.rightDerivedFunctorPlusUnit.app E_p ≫
      eComp.hom.app (DerivedCategory.Plus.Q.obj E_p) =
      DerivedCategory.Plus.Q.map (ePlus.inv.app E_p) ≫
        (mapDerivedCategoryPlusFactors G).hom.app (F.mapCochainComplexPlus.obj E_p) ≫
        G'.map (F.rightDerivedFunctorPlusUnit.app E_p) := by
    have h := Functor.rightDerivedNatTrans_app H'.rightDerivedFunctorPlus
      (F.rightDerivedFunctorPlus ⋙ G') H'.rightDerivedFunctorPlusUnit β
      (CochainComplex.Plus.quasiIso C₁) (𝟙 _) E_p
    dsimp only [eComp, rightDerivedFunctorPlusCompExactRightIso, β, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.comp_obj, NatTrans.id_app] at h
    simp only [id_comp, comp_id] at h
    exact h
  have hnatE := eComp.hom.naturality (singlePlusToQ C₁ p X).inv
  have hnatF := (mapDerivedCategoryPlusFactors G).hom.naturality ψF
  dsimp only [Functor.comp_map] at hnatE hnatF
  have hDefH' : singlePlusRightDerivedComparison H' p X =
      (singlePlusToQ C₃ p (H'.obj X)).hom ≫ DerivedCategory.Plus.Q.map ψH' ≫
        H'.rightDerivedFunctorPlusUnit.app E_p ≫
        H'.rightDerivedFunctorPlus.map (singlePlusToQ C₁ p X).inv := rfl
  have hDefF : singlePlusRightDerivedComparison F p X =
      (singlePlusToQ C₂ p (F.obj X)).hom ≫ DerivedCategory.Plus.Q.map ψF ≫
        F.rightDerivedFunctorPlusUnit.app E_p ≫
        F.rightDerivedFunctorPlus.map (singlePlusToQ C₁ p X).inv := rfl
  rw [hDefH', hDefF, assoc, assoc, assoc, hnatE, reassoc_of% hcomp_app,
    ← DerivedCategory.Plus.Q.map_comp_assoc, hφ, DerivedCategory.Plus.Q.map_comp_assoc,
    DerivedCategory.Plus.Q.map_comp_assoc, reassoc_of% hnatF,
    ← reassoc_of% (singlePlusToQ_hom_naturality (C := C₃) p (e.inv.app X))]
  have hQφG' : (singlePlusToQ C₃ p (G.obj (F.obj X))).hom ≫ DerivedCategory.Plus.Q.map φG ≫
      (mapDerivedCategoryPlusFactors G).hom.app FE_p =
      (mapDerivedCategoryPlusSingleIso G p).inv.app (F.obj X) ≫
        G'.map (singlePlusToQ C₂ p (F.obj X)).hom := by
    rw [← cancel_mono (G'.map (singlePlusToQ C₂ p (F.obj X)).inv), assoc, assoc, assoc,
      ← G'.map_comp, Iso.hom_inv_id, G'.map_id]
    change _ = (mapDerivedCategoryPlusSingleIso G p).inv.app (F.obj X) ≫ 𝟙 _
    rw [comp_id, ← cancel_epi (singlePlusToQ C₃ p (G.obj (F.obj X))).inv, Iso.inv_hom_id_assoc]
    exact hQφG
  rw [reassoc_of% hQφG']
  simp only [G', Functor.map_comp]

/-- **Commutation of Right Derived Pushforwards with Exact Functors**: given `e : F ⋙ UB ≅ UP ⋙ F'`
with `UB, UP` exact and `UP` sending injectives to `F'`-acyclic objects, produces the canonical
isomorphism `R(F) ⋙ mapD(UB) ≅ mapD(UP) ⋙ R(F')` on $D^+$. -/
def derivedPushforwardCommIso {CB CP CB' CP' : Type*}
    [Category* CB] [Category* CP] [Category* CB'] [Category* CP']
    [Abelian CB] [Abelian CP] [Abelian CB'] [Abelian CP']
    [EnoughInjectives CP] [EnoughInjectives CP']
    [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasDerivedCategory CB'] [HasDerivedCategory CP']
    (F : CP ⥤ CB) (F' : CP' ⥤ CB') (UB : CB ⥤ CB') (UP : CP ⥤ CP')
    [F.Additive] [F'.Additive] [PreservesFiniteLimits F']
    [UB.Additive] [PreservesFiniteLimits UB] [PreservesFiniteColimits UB]
    [UP.Additive] [PreservesFiniteLimits UP] [PreservesFiniteColimits UP]
    (e : F ⋙ UB ≅ UP ⋙ F')
    (hAcyc : ∀ (I : CP) [Injective I] (q : ℕ), IsZero ((F'.rightDerived (q + 1)).obj (UP.obj I))) :
    F.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus UB ≅
      mapDerivedCategoryPlus UP ⋙ F'.rightDerivedFunctorPlus :=
  (rightDerivedFunctorPlusCompExactRightIso F UB (UP ⋙ F') e).symm ≪≫
    rightDerivedFunctorPlusCompAcyclicIso UP F' (UP ⋙ F') (Iso.refl _)
      (mapDerivedCategoryPlus UP) (mapDerivedCategoryPlusFactors UP).hom
      (fun _ ↦ inferInstance) hAcyc

/-- Compatibility of `derivedPushforwardCommIso` with `singlePlusRightDerivedComparison`. -/
theorem singlePlusRightDerivedComparison_derivedPushforwardCommIso {CB CP CB' CP' : Type*}
    [Category* CB] [Category* CP] [Category* CB'] [Category* CP']
    [Abelian CB] [Abelian CP] [Abelian CB'] [Abelian CP']
    [EnoughInjectives CP] [EnoughInjectives CP']
    [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasDerivedCategory CB'] [HasDerivedCategory CP']
    (F : CP ⥤ CB) (F' : CP' ⥤ CB') (UB : CB ⥤ CB') (UP : CP ⥤ CP')
    [F.Additive] [F'.Additive] [PreservesFiniteLimits F']
    [UB.Additive] [PreservesFiniteLimits UB] [PreservesFiniteColimits UB]
    [UP.Additive] [PreservesFiniteLimits UP] [PreservesFiniteColimits UP]
    (e : F ⋙ UB ≅ UP ⋙ F')
    (hAcyc : ∀ (I : CP) [Injective I] (q : ℕ), IsZero ((F'.rightDerived (q + 1)).obj (UP.obj I)))
    (p : ℤ) (X : CP) :
    (mapDerivedCategoryPlusSingleIso UB p).inv.app (F.obj X) ≫
      (mapDerivedCategoryPlus UB).map (singlePlusRightDerivedComparison F p X) ≫
      (derivedPushforwardCommIso F F' UB UP e hAcyc).hom.app
        ((DerivedCategory.Plus.singleFunctor CP p).obj X) =
    (DerivedCategory.Plus.singleFunctor CB' p).map (e.hom.app X) ≫
      singlePlusRightDerivedComparison F' p (UP.obj X) ≫
      F'.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso UP p).inv.app X) := by
  let e1 := rightDerivedFunctorPlusCompExactRightIso F UB (UP ⋙ F') e
  let e2 := rightDerivedFunctorPlusCompAcyclicIso UP F' (UP ⋙ F') (Iso.refl _)
    (mapDerivedCategoryPlus UP) (mapDerivedCategoryPlusFactors UP).hom (fun _ ↦ inferInstance) hAcyc
  have h1 := singlePlusRightDerivedComparison_comp_exact_right F UB (UP ⋙ F') e p X
  have h2 := singlePlusRightDerivedComparison_comp_acyclic_left UP F' (UP ⋙ F') (Iso.refl _)
    hAcyc p X
  have h1' : (mapDerivedCategoryPlusSingleIso UB p).inv.app (F.obj X) ≫
      (mapDerivedCategoryPlus UB).map (singlePlusRightDerivedComparison F p X) ≫
      e1.inv.app ((DerivedCategory.Plus.singleFunctor CP p).obj X) =
      (DerivedCategory.Plus.singleFunctor CB' p).map (e.hom.app X) ≫
      singlePlusRightDerivedComparison (UP ⋙ F') p X := by
    rw [← cancel_epi ((DerivedCategory.Plus.singleFunctor CB' p).map (e.inv.app X)),
      ← (DerivedCategory.Plus.singleFunctor CB' p).map_comp_assoc, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, id_comp,
      ← cancel_mono (e1.hom.app _), assoc, assoc, assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    rw [comp_id]; exact h1.symm
  have hdef : (derivedPushforwardCommIso F F' UB UP e hAcyc).hom.app
        ((DerivedCategory.Plus.singleFunctor CP p).obj X) =
      e1.inv.app ((DerivedCategory.Plus.singleFunctor CP p).obj X) ≫
        e2.hom.app ((DerivedCategory.Plus.singleFunctor CP p).obj X) := rfl
  rw [hdef, reassoc_of% h1', h2]
  simp only [Iso.refl_inv, NatTrans.id_app, CategoryTheory.Functor.map_id, id_comp]

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AcyclicDerivedComp
