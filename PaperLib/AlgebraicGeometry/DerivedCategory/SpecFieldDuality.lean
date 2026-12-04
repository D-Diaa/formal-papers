module

public import PaperLib.AlgebraicGeometry.DerivedCategory.DualizingComplex

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Shift.Localization
import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Affine
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal

/-!
# Explicit Grothendieck Duality Witness on `Spec k`

This module constructs concrete `[Nontrivial]` involutive Grothendieck duality witnesses
`PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.specField` on `Spec (.of k)` and
`PaperLib.DerivedCategory.RingDualizingEquiv.field` on `CommRingCat.of k` for any field `k` under
standard Lean axioms, by lifting termwise `k`-linear dualization of cochain complexes across the
homotopy and derived categories and transporting along `ModuleCat.{u} k ≌ (Spec (.of k)).Modules`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Scheme.Modules.DualizingEquiv.specField`,
* `PaperLib.DerivedCategory.RingDualizingEquiv.field`.

## References

* B. Conrad, *Grothendieck Duality and Base Change*, Lecture Notes in Mathematics 1750, Springer,
  2000, DOI: 10.1007/b75857.
* S. L. Kleiman, *Relative duality for quasi-coherent sheaves*, Astérisque 69–70 (1980), 43–89.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  ISBN: 0-521-43500-5, DOI: 10.1017/cbo9781139644136.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry CategoryTheory.Pretriangulated.Opposite

universe w w' u

namespace PaperLib.AlgebraicGeometry.Scheme.Modules
section SpecFieldWitness
private lemma dualHom_ext {k : Type u} [Field k] {M : ModuleCat.{u} k} {W : Type u}
    [AddCommGroup W] [Module k W] {f g : M ⟶ ModuleCat.of k (Module.Dual k W)}
    (h : ∀ (v : M) (w : W), (f.hom v : Module.Dual k W) w = (g.hom v : Module.Dual k W) w) :
    f = g :=
  ModuleCat.hom_ext <| LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ h v w

private lemma evalHom_ext {k : Type u} [Field k] {M : ModuleCat.{u} k} {U : Type u}
    [AddCommGroup U] [Module k U]
    {f g : M ⟶ ModuleCat.of k (Module.Dual k (Module.Dual k U))}
    (h : ∀ (v : M) (ψ : U →ₗ[k] k),
      (f.hom v : Module.Dual k (Module.Dual k U)) ψ =
        (g.hom v : Module.Dual k (Module.Dual k U)) ψ) : f = g :=
  dualHom_ext h

private lemma ofHom_dualMap_comp {k : Type u} [Field k] {X Y Z : ModuleCat.{u} k}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ModuleCat.ofHom g.hom.dualMap ≫ ModuleCat.ofHom f.hom.dualMap =
      ModuleCat.ofHom (f ≫ g).hom.dualMap := rfl

private lemma ofHom_dualMap_zero {k : Type u} [Field k] (X Y : ModuleCat.{u} k) :
    ModuleCat.ofHom (0 : X ⟶ Y).hom.dualMap = 0 := by ext; simp

private lemma ofHom_dualMap_add {k : Type u} [Field k] {X Y : ModuleCat.{u} k} (f g : X ⟶ Y) :
    ModuleCat.ofHom f.hom.dualMap + ModuleCat.ofHom g.hom.dualMap =
      ModuleCat.ofHom (f + g).hom.dualMap := by ext; simp

private lemma ofHom_dualMap_units_smul {k : Type u} [Field k] {X Y : ModuleCat.{u} k}
    (u : ℤˣ) (f : X ⟶ Y) :
    ModuleCat.ofHom (u • f).hom.dualMap = u • ModuleCat.ofHom f.hom.dualMap := by ext; simp

private lemma ofHom_dualMap_smul {k : Type u} [Field k] {X Y : ModuleCat.{u} k}
    (r : k) (f : X ⟶ Y) :
    ModuleCat.ofHom (r • f).hom.dualMap = r • ModuleCat.ofHom f.hom.dualMap := by ext φ x; simp

private lemma up_rel (i j : ℤ) (h : i + 1 = j) : (ComplexShape.up ℤ).Rel i j := h

private lemma up_prev (m n : ℤ) (h : m = n - 1) : (ComplexShape.up ℤ).prev n = m := by
  subst h; simp

private lemma up_next (n m : ℤ) (h : m = n + 1) : (ComplexShape.up ℤ).next n = m := by
  subst h; simp

@[instance_reducible] private noncomputable def dualComplexObj (k : Type u) [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℤ) : CochainComplex (ModuleCat.{u} k) ℤ where
  X n := ModuleCat.of k (Module.Dual k (K.X (-n)))
  d i j := ModuleCat.ofHom ((K.d (-j) (-i)).hom.dualMap)
  shape i j hij := by
    rw [K.shape (-j) (-i) (by simp at hij ⊢; lia), ofHom_dualMap_zero]
  d_comp_d' i j m _ _ := by
    rw [ofHom_dualMap_comp, K.d_comp_d (-m) (-j) (-i), ofHom_dualMap_zero]

@[instance_reducible] private noncomputable def dualComplexFunctor (k : Type u) [Field k] :
    (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} k) ℤ where
  obj X := dualComplexObj k X.unop
  map {X Y} φ :=
    { f := fun n ↦ ModuleCat.ofHom ((φ.unop.f (-n)).hom.dualMap)
      comm' := fun i j _ ↦ by
        dsimp [dualComplexObj]
        rw [ofHom_dualMap_comp, ofHom_dualMap_comp, φ.unop.comm (-j) (-i)] }
  map_id _ := by apply HomologicalComplex.hom_ext; intro n; rfl
  map_comp _ _ := by apply HomologicalComplex.hom_ext; intro n; rfl

private noncomputable def dualComplexShiftOpIso (k : Type u) [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℤ) (a : ℤ) :
    (dualComplexFunctor k).obj (op (K⟦-a⟧)) ≅ ((dualComplexFunctor k).obj (op K))⟦a⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := ModuleCat.ofHom ((K.XIsoOfEq (by lia : -(n + a) = -n + -a)).hom.hom.dualMap)
        inv := ModuleCat.ofHom ((K.XIsoOfEq (by lia : -n + -a = -(n + a))).hom.hom.dualMap)
        hom_inv_id := by rw [ofHom_dualMap_comp]; simp; rfl
        inv_hom_id := by rw [ofHom_dualMap_comp]; simp; rfl })
    (fun i j _ ↦ by
      change ModuleCat.ofHom ((K.XIsoOfEq (by lia : -(i + a) = -i + -a)).hom.hom.dualMap) ≫
          (a.negOnePow • ModuleCat.ofHom ((K.d (-(j + a)) (-(i + a))).hom.dualMap)) =
        ModuleCat.ofHom (((-a).negOnePow • K.d (-j + -a) (-i + -a)).hom.dualMap) ≫
          ModuleCat.ofHom ((K.XIsoOfEq (by lia : -(j + a) = -j + -a)).hom.hom.dualMap)
      rw [Linear.comp_units_smul, ofHom_dualMap_units_smul, Linear.units_smul_comp,
        ofHom_dualMap_comp, ofHom_dualMap_comp, HomologicalComplex.d_comp_XIsoOfEq_hom,
        HomologicalComplex.XIsoOfEq_hom_comp_d, Int.negOnePow_neg a])

private noncomputable def dualComplexCommShiftIsoApp (k : Type u) [Field k]
    (X : (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ) (a : ℤ) :
    (dualComplexFunctor k).obj (X⟦a⟧) ≅ ((dualComplexFunctor k).obj X)⟦a⟧ :=
  (dualComplexFunctor k).mapIso ((shiftFunctorOpIso _ a (-a) (add_neg_cancel a)).app X) ≪≫
    dualComplexShiftOpIso k X.unop a

private lemma dualComplexCommShiftIsoApp_naturality (k : Type u) [Field k] (a : ℤ)
    {X Y : (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ} (φ : X ⟶ Y) :
    (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ a ⋙ dualComplexFunctor k).map φ ≫
        (dualComplexCommShiftIsoApp k Y a).hom =
      (dualComplexCommShiftIsoApp k X a).hom ≫
        (dualComplexFunctor k ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) a).map φ := by
  induction X with | op K => induction Y with | op L =>
  dsimp only [Functor.comp_map, dualComplexCommShiftIsoApp, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom]
  rw [shiftFunctor_op_map φ a (-a) (add_neg_cancel a)]
  simp only [Functor.map_comp, Category.assoc]
  congr 1; apply HomologicalComplex.hom_ext; intro n
  dsimp [dualComplexFunctor, dualComplexShiftOpIso]
  rw [ofHom_dualMap_comp, ofHom_dualMap_comp]
  have hnat {p q : ℤ} (hpq : p = q) :
      (L.XIsoOfEq hpq).hom ≫ φ.unop.f q = φ.unop.f p ≫ (K.XIsoOfEq hpq).hom := by
    subst hpq; simp
  exact congrArg (fun u ↦ ModuleCat.ofHom u.hom.dualMap) (hnat (by lia : -(n + a) = -n + -a))

private lemma dualComplexObj_XIsoOfEq_hom (k : Type u) [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℤ) {p q : ℤ} (hpq : p = q) :
    ((dualComplexObj k K).XIsoOfEq hpq).hom =
      ModuleCat.ofHom ((K.XIsoOfEq (congrArg Neg.neg hpq.symm)).hom.hom.dualMap) := by
  subst hpq; simp; rfl

private noncomputable instance instCommShiftDualComplexFunctor (k : Type u) [Field k] :
    (dualComplexFunctor k).CommShift ℤ where
  commShiftIso a :=
    NatIso.ofComponents (fun X ↦ dualComplexCommShiftIsoApp k X a)
      (fun φ ↦ dualComplexCommShiftIsoApp_naturality k a φ)
  commShiftIso_zero := by
    apply Iso.ext; apply NatTrans.ext; funext X; induction X with | op K =>
    rw [Functor.CommShift.isoZero_hom_app]
    dsimp only [NatTrans.comp_app, Functor.mapIso_hom, Iso.app_hom, dualComplexCommShiftIsoApp,
      Iso.trans_hom]
    rw [shiftFunctorZero_op_hom_app, (dualComplexFunctor k).map_comp, Category.assoc]
    apply HomologicalComplex.hom_ext; intro n
    rw [HomologicalComplex.comp_f]
    dsimp only [dualComplexShiftOpIso, dualComplexFunctor,
      HomologicalComplex.Hom.isoOfComponents_hom_f, Functor.op_obj, unop_op]
    change ModuleCat.ofHom ((K.XIsoOfEq (by lia : -(n + 0) = -n + -0)).hom.hom.dualMap) =
      ModuleCat.ofHom ((((shiftFunctorZero (CochainComplex (ModuleCat.{u} k) ℤ) ℤ).inv.app
          K).f (-n)).hom.dualMap) ≫
        ((shiftFunctorZero (CochainComplex (ModuleCat.{u} k) ℤ) ℤ).inv.app
          (dualComplexObj k K)).f n
    rw [CochainComplex.shiftFunctorZero_inv_app_f, CochainComplex.shiftFunctorZero_inv_app_f,
      dualComplexObj_XIsoOfEq_hom, ofHom_dualMap_comp]
    congr 1; ext1; simp [HomologicalComplex.XIsoOfEq]
  commShiftIso_add a b := by
    apply Iso.ext; apply NatTrans.ext; funext X; induction X with | op K =>
    rw [Functor.CommShift.isoAdd_hom_app]
    have haddhom : (shiftFunctorAdd (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ a b).hom.app (op K) =
        (shiftFunctorOpIso _ (a + b) (-(a + b)) (add_neg_cancel (a + b))).hom.app (op K) ≫
          ((shiftFunctorAdd' _ (-a) (-b) (-(a + b)) (by lia)).inv.app K).op ≫
          ((shiftFunctorOpIso _ b (-b) (add_neg_cancel b)).inv.app (op (K⟦-a⟧))) ≫
          ((shiftFunctorOpIso _ a (-a) (add_neg_cancel a)).inv.app (op K))⟦b⟧' := by
      rw [← CategoryTheory.shiftFunctorAdd'_eq_shiftFunctorAdd
        (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ a b]
      exact shiftFunctorAdd'_op_hom_app (op K) a b (a + b) rfl (-a) (-b) (-(a + b))
        (add_neg_cancel a) (add_neg_cancel b) (add_neg_cancel (a + b))
    have hkill1 :
        (dualComplexFunctor k).map
            ((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) b (-b)
              (add_neg_cancel b)).inv.app (op (K⟦-a⟧))) ≫
          (dualComplexFunctor k).map
            (((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) a (-a)
              (add_neg_cancel a)).inv.app (op K))⟦b⟧') ≫
          (dualComplexFunctor k).map
            ((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) b (-b)
              (add_neg_cancel b)).hom.app ((op K)⟦a⟧)) =
        (dualComplexFunctor k).map
          (((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) a (-a)
            (add_neg_cancel a)).inv.app (op K)).unop⟦-b⟧').op := by
      have hnat := (shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) b (-b)
        (add_neg_cancel b)).inv.naturality
        ((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) a (-a)
          (add_neg_cancel a)).inv.app (op K))
      rw [← Category.assoc, ← (dualComplexFunctor k).map_comp, ← (dualComplexFunctor k).map_comp]
      have hnat' :
          (shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) b (-b)
              (add_neg_cancel b)).inv.app (op (K⟦-a⟧)) ≫
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ b).map
              ((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) a (-a)
                (add_neg_cancel a)).inv.app (op K)) =
          (((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) a (-a)
            (add_neg_cancel a)).inv.app (op K)).unop⟦-b⟧').op ≫
          (shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) b (-b)
            (add_neg_cancel b)).inv.app ((op K)⟦a⟧) := hnat
      rw [hnat', Category.assoc, Iso.inv_hom_id_app]; rfl
    have hkill2 :
        (dualComplexFunctor k).map
            (((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) a (-a)
              (add_neg_cancel a)).inv.app (op K)).unop⟦-b⟧').op ≫
          (dualComplexShiftOpIso k ((op K)⟦a⟧).unop b).hom ≫
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) b).map
            ((dualComplexFunctor k).map
              ((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) a (-a)
                (add_neg_cancel a)).hom.app (op K))) =
        (dualComplexShiftOpIso k (K⟦-a⟧) b).hom := by
      have hnat : ∀ {Y₁ Y₂ : CochainComplex (ModuleCat.{u} k) ℤ} (ψ : Y₁ ⟶ Y₂),
          (dualComplexFunctor k).map (ψ⟦-b⟧').op ≫ (dualComplexShiftOpIso k Y₁ b).hom =
            (dualComplexShiftOpIso k Y₂ b).hom ≫ ((dualComplexFunctor k).map ψ.op)⟦b⟧' := by
        intro Y₁ Y₂ ψ; apply HomologicalComplex.hom_ext; intro i
        change ModuleCat.ofHom ((ψ.f (-i + -b)).hom.dualMap) ≫
            ModuleCat.ofHom ((Y₁.XIsoOfEq (by lia : -(i + b) = -i + -b)).hom.hom.dualMap) =
          ModuleCat.ofHom ((Y₂.XIsoOfEq (by lia : -(i + b) = -i + -b)).hom.hom.dualMap) ≫
            ModuleCat.ofHom ((ψ.f (-(i + b))).hom.dualMap)
        rw [ofHom_dualMap_comp, ofHom_dualMap_comp]
        exact congrArg (fun u ↦ ModuleCat.ofHom u.hom.dualMap)
          (HomologicalComplex.XIsoOfEq_hom_naturality ψ (by lia : -(i + b) = -i + -b)).symm
      have hnat' := hnat (((shiftFunctorOpIso (CochainComplex (ModuleCat.{u} k) ℤ) a (-a)
        (add_neg_cancel a)).inv.app (op K)).unop)
      rw [reassoc_of% hnat', ← Functor.map_comp, ← (dualComplexFunctor k).map_comp,
        Quiver.Hom.op_unop, Iso.inv_hom_id_app, (dualComplexFunctor k).map_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    dsimp only [NatTrans.comp_app, Functor.mapIso_hom, Iso.app_hom, dualComplexCommShiftIsoApp,
      Iso.trans_hom]
    change (dualComplexFunctor k).map
        ((shiftFunctorOpIso _ (a + b) (-(a + b)) (add_neg_cancel (a + b))).hom.app (op K)) ≫
        (dualComplexShiftOpIso k K (a + b)).hom =
      (dualComplexFunctor k).map
          ((shiftFunctorAdd (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ a b).hom.app (op K)) ≫
        (((dualComplexFunctor k).map
            ((shiftFunctorOpIso _ b (-b) (add_neg_cancel b)).hom.app ((op K)⟦a⟧)) ≫
            (dualComplexShiftOpIso k ((op K)⟦a⟧).unop b).hom) ≫
          ((dualComplexFunctor k).map
              ((shiftFunctorOpIso _ a (-a) (add_neg_cancel a)).hom.app (op K)) ≫
              (dualComplexShiftOpIso k K a).hom)⟦b⟧') ≫
          (shiftFunctorAdd (CochainComplex (ModuleCat.{u} k) ℤ) a b).inv.app
            (dualComplexObj k K)
    rw [haddhom, (dualComplexFunctor k).map_comp, (dualComplexFunctor k).map_comp,
      (dualComplexFunctor k).map_comp, Category.assoc]
    congr 1
    rw [Functor.map_comp, Category.assoc]
    slice_rhs 2 4 => rw [hkill1]
    slice_rhs 2 4 => rw [hkill2]
    apply HomologicalComplex.hom_ext; intro n
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    dsimp only [dualComplexShiftOpIso, dualComplexFunctor,
      HomologicalComplex.Hom.isoOfComponents_hom_f, Functor.op_obj, unop_op]
    change ModuleCat.ofHom
        ((K.XIsoOfEq (by lia : -(n + (a + b)) = -n + -(a + b))).hom.hom.dualMap) =
      ModuleCat.ofHom ((((shiftFunctorAdd' _ (-a) (-b) (-(a + b)) (by lia)).inv.app K).f
        (-n)).hom.dualMap) ≫
        (ModuleCat.ofHom ((((K⟦-a⟧).XIsoOfEq (by lia : -(n + b) = -n + -b)).hom).hom.dualMap) ≫
        ModuleCat.ofHom ((K.XIsoOfEq (by lia : -(n + b + a) = -(n + b) + -a)).hom.hom.dualMap)) ≫
        ((shiftFunctorAdd _ a b).inv.app (dualComplexObj k K)).f n
    rw [CochainComplex.shiftFunctorAdd'_inv_app_f',
      ← CategoryTheory.shiftFunctorAdd'_eq_shiftFunctorAdd
        (CochainComplex (ModuleCat.{u} k) ℤ) a b,
      CochainComplex.shiftFunctorAdd'_inv_app_f', dualComplexObj_XIsoOfEq_hom,
      ofHom_dualMap_comp, ofHom_dualMap_comp, ofHom_dualMap_comp]
    refine congrArg (fun (u : K.X (-(n + (a + b))) ⟶ K.X (-n + -(a + b))) ↦
      ModuleCat.ofHom u.hom.dualMap) ?_
    simp [HomologicalComplex.XIsoOfEq]

private noncomputable def dualComplexHomotopy (k : Type u) [Field k]
    {K L : CochainComplex (ModuleCat.{u} k) ℤ} {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy ((dualComplexFunctor k).map f.op) ((dualComplexFunctor k).map g.op) where
  hom i j := ModuleCat.ofHom ((h.hom (-j) (-i)).hom.dualMap)
  zero i j hij := by rw [h.zero (-j) (-i) (by simp at hij ⊢; lia), ofHom_dualMap_zero]
  comm n := by
    rw [dNext_eq _ (up_rel n (n + 1) rfl), prevD_eq _ (up_rel (n - 1) n (by lia))]
    have hc := congrArg (fun u : K.X (-n) ⟶ L.X (-n) ↦ ModuleCat.ofHom u.hom.dualMap) (h.comm (-n))
    rw [dNext_eq _ (up_rel (-n) (-(n - 1)) (by lia)),
      prevD_eq _ (up_rel (-(n + 1)) (-n) (by lia)),
      ← ofHom_dualMap_add, ← ofHom_dualMap_add] at hc
    dsimp [dualComplexFunctor, dualComplexObj] at hc ⊢
    rw [ofHom_dualMap_comp, ofHom_dualMap_comp, hc]
    simp only [ModuleCat.hom_comp]; abel

private lemma natIso_unop_hom_inv {D E : Type*} [Category* D] [Category* E] {F G : D ⥤ Eᵒᵖ}
    (e : F ≅ G) (X : D) : (e.hom.app X).unop ≫ (e.inv.app X).unop = 𝟙 _ := by
  rw [← unop_comp, Iso.inv_hom_id_app, unop_id]

private lemma natIso_unop_inv_hom {D E : Type*} [Category* D] [Category* E] {F G : D ⥤ Eᵒᵖ}
    (e : F ≅ G) (X : D) : (e.inv.app X).unop ≫ (e.hom.app X).unop = 𝟙 _ := by
  rw [← unop_comp, Iso.hom_inv_id_app, unop_id]

private def opUnopCancelIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (F : C₁ᵒᵖ ⥤ C₂) :
    (opOp C₁ ⋙ F.op).op ⋙ unopUnop C₂ ≅ F := Iso.refl F

private instance instCommShiftOpUnopCancelIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [HasShift C₁ ℤ] [HasShift C₂ ℤ] (F : C₁ᵒᵖ ⥤ C₂) [F.CommShift ℤ] :
    NatTrans.CommShift (opUnopCancelIso F).hom ℤ where
  shift_comm n := by
    ext X; induction X with | op K =>
    dsimp [opUnopCancelIso]
    rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    let H : C₁ ⥤ C₂ᵒᵖ := opOp C₁ ⋙ F.op
    have hHinv : (H.commShiftIso (-n)).inv.app K =
        (shiftFunctorOpIso C₂ (-n) n (neg_add_cancel n)).hom.app (op (F.obj (op K))) ≫
          ((F.commShiftIso n).hom.app (op K)).op ≫
          (F.map ((shiftFunctorOpIso C₁ n (-n) (add_neg_cancel n)).inv.app (op K))).op := by
      rw [← cancel_epi ((H.commShiftIso (-n)).hom.app K), Iso.hom_inv_id_app]; dsimp only [H]
      rw [Functor.commShiftIso_comp_hom_app]; dsimp only [opOp_obj]
      rw [Pretriangulated.commShiftIso_opOp_hom_app K (-n) n (neg_add_cancel n),
        F.op_commShiftIso_hom_app (op (op K)) (-n) n (neg_add_cancel n)]
      dsimp only [Functor.op_obj, unop_op, Functor.op_map]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
        ← op_comp, ← F.map_comp, unop_comp, Quiver.Hom.unop_op]
      rw [reassoc_of% (natIso_unop_hom_inv (shiftFunctorOpIso C₁ᵒᵖ (-n) n (neg_add_cancel n))
        (op (op K))), Iso.inv_hom_id_app]
      simp
    rw [Functor.commShiftIso_comp_hom_app, H.op_commShiftIso_hom_app (op K) n (-n)
      (add_neg_cancel n), hHinv,
      Pretriangulated.commShiftIso_unopUnop_hom_app _ n (-n) (add_neg_cancel n)]
    dsimp only [H, unopUnop, Functor.comp_obj, Functor.comp_map, opOp_obj, opOp_map,
      Functor.op_obj, Functor.op_map, unop_op]
    simp only [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc]
    rw [← F.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    have hmid : (((shiftFunctorOpIso C₂ᵒᵖ n (-n) (add_neg_cancel n)).inv.app
          (op (op (F.obj (op K))))).unop).unop ≫
        (((shiftFunctorOpIso C₂ᵒᵖ n (-n) (add_neg_cancel n)).hom.app
          (op (op (F.obj (op K))))).unop).unop = 𝟙 _ := by
      rw [← unop_comp, natIso_unop_hom_inv, unop_id]
    rw [reassoc_of% hmid, natIso_unop_hom_inv]; simp

private noncomputable abbrev dualToHomotopyOp (k : Type u) [Field k] :
    CochainComplex (ModuleCat.{u} k) ℤ ⥤
      (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ))ᵒᵖ :=
  opOp _ ⋙ (dualComplexFunctor k ⋙ HomotopyCategory.quotient _ _).op

private noncomputable instance (k : Type u) [Field k] : (dualToHomotopyOp k).CommShift ℤ := by
  dsimp [dualToHomotopyOp]; infer_instance

private noncomputable def dualHomotopyLiftOp (k : Type u) [Field k] :
    HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ) ⥤
      (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ))ᵒᵖ :=
  CategoryTheory.Quotient.lift (homotopic _ _) (dualToHomotopyOp k)
    (fun _ _ _ _ ⟨h⟩ ↦ congrArg Quiver.Hom.op
      (HomotopyCategory.eq_of_homotopy _ _ (dualComplexHomotopy k h)))

private noncomputable instance (k : Type u) [Field k] : (dualHomotopyLiftOp k).CommShift ℤ :=
  CategoryTheory.Quotient.liftCommShift _ _ _ _

private noncomputable def dualHomotopyLiftIso (k : Type u) [Field k] :
    HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ) ⋙ dualHomotopyLiftOp k ≅
      dualToHomotopyOp k :=
  CategoryTheory.Quotient.lift.isLift (homotopic (ModuleCat.{u} k) (.up ℤ)) (dualToHomotopyOp k) _

private instance (k : Type u) [Field k] : NatTrans.CommShift (dualHomotopyLiftIso k).hom ℤ :=
  CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

private noncomputable def dualHomotopyFunctor (k : Type u) [Field k] :
    (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ))ᵒᵖ ⥤
      HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ) :=
  (dualHomotopyLiftOp k).op ⋙ unopUnop _

private noncomputable instance (k : Type u) [Field k] : (dualHomotopyFunctor k).CommShift ℤ := by
  dsimp [dualHomotopyFunctor]; infer_instance

private noncomputable def dualHomotopyFactors (k : Type u) [Field k] :
    (HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).op ⋙ dualHomotopyFunctor k ≅
      dualComplexFunctor k ⋙ HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.op (dualHomotopyLiftIso k)).symm (unopUnop _) ≪≫
    opUnopCancelIso (dualComplexFunctor k ⋙ HomotopyCategory.quotient _ _)

private instance instCommShiftDualHomotopyFactorsHom (k : Type u) [Field k] :
    NatTrans.CommShift (dualHomotopyFactors k).hom ℤ where
  shift_comm a := by
    let Qk := HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)
    let L := dualHomotopyLiftOp k
    let U := unopUnop (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ))
    let e := Functor.whiskerRight (NatTrans.op (dualHomotopyLiftIso k).inv) U
    have he : NatTrans.CommShift e ℤ :=
      NatTrans.CommShift.whiskerRight (NatTrans.op (dualHomotopyLiftIso k).inv) U ℤ
    have hcomp_op : ∀ X : (CochainComplex (ModuleCat.{u} k) ℤ)ᵒᵖ,
        ((Qk.op ⋙ L.op).commShiftIso a).hom.app X =
          ((Qk ⋙ L).op.commShiftIso a).hom.app X := by
      intro X; induction X with | op K =>
      rw [Functor.commShiftIso_comp_hom_app,
        Qk.op_commShiftIso_hom_app (op K) a (-a) (add_neg_cancel a),
        L.op_commShiftIso_hom_app _ a (-a) (add_neg_cancel a),
        (Qk ⋙ L).op_commShiftIso_hom_app (op K) a (-a) (add_neg_cancel a),
        Functor.commShiftIso_comp_inv_app]
      dsimp only [Functor.op_obj, unop_op, Functor.op_map, Functor.comp_obj, Functor.comp_map]
      have hmid :
          (L.map ((shiftFunctorOpIso (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) a
              (-a) (add_neg_cancel a)).inv.app (op (Qk.obj K))).unop).op ≫
            (L.map ((shiftFunctorOpIso (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) a
              (-a) (add_neg_cancel a)).hom.app (op (Qk.obj K))).unop).op = 𝟙 _ := by
        rw [← op_comp, ← L.map_comp, natIso_unop_hom_inv, L.map_id, op_id]
      have hpre :
          (L.map
              ((Qk.map
                  ((shiftFunctorOpIso (HomologicalComplex (ModuleCat.{u} k) (ComplexShape.up ℤ)) a
                      (-a) (add_neg_cancel a)).hom.app (op K)).unop).op ≫
                ((Qk.commShiftIso (-a)).inv.app K).op ≫
                (shiftFunctorOpIso (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) a (-a)
                  (add_neg_cancel a)).inv.app (op (Qk.obj K))).unop).op ≫
            (L.map ((shiftFunctorOpIso (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) a
              (-a) (add_neg_cancel a)).hom.app (op (Qk.obj K))).unop).op =
          (L.map (Qk.map ((shiftFunctorOpIso (HomologicalComplex (ModuleCat.{u} k)
              (ComplexShape.up ℤ)) a (-a) (add_neg_cancel a)).hom.app (op K)).unop)).op ≫
            (L.map ((Qk.commShiftIso (-a)).inv.app K)).op := by
        dsimp only [unop_comp, Quiver.Hom.unop_op]
        rw [L.map_comp, L.map_comp, op_comp, op_comp, Category.assoc, Category.assoc, hmid]
        exact congrArg ((L.map (Qk.map ((shiftFunctorOpIso (HomologicalComplex (ModuleCat.{u} k)
          (ComplexShape.up ℤ)) a (-a) (add_neg_cancel a)).hom.app (op K)).unop)).op ≫ ·)
          (Category.comp_id _)
      rw [← Category.assoc, hpre, Category.assoc]
      congr 1; rw [← Category.assoc, ← op_comp]
    ext X
    have h2a := NatTrans.shift_app_comm e a X
    have h3a := NatTrans.shift_app_comm
      (opUnopCancelIso (dualComplexFunctor k ⋙ Qk)).hom a X
    dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_obj,
      dualHomotopyFactors, Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
      NatIso.op_inv, NatTrans.comp_app, Functor.associator_inv_app, Category.id_comp] at ⊢ h2a h3a
    have hL : ((Qk.op ⋙ dualHomotopyFunctor k).commShiftIso a).hom.app X =
        (((Qk ⋙ L).op ⋙ U).commShiftIso a).hom.app X := by
      rw [Functor.commShiftIso_comp_hom_app Qk.op (dualHomotopyFunctor k) a X]
      change (L.op ⋙ U).map ((Qk.op.commShiftIso a).hom.app X) ≫
          ((L.op ⋙ U).commShiftIso a).hom.app (Qk.op.obj X) = _
      rw [Functor.commShiftIso_comp_hom_app L.op U a (Qk.op.obj X)]
      dsimp only [Functor.comp_map]
      rw [← U.map_comp_assoc, ← Functor.commShiftIso_comp_hom_app Qk.op L.op a X, hcomp_op X]
      exact (Functor.commShiftIso_comp_hom_app (Qk ⋙ L).op U a X).symm
    have hmain : (((Qk ⋙ L).op ⋙ U).commShiftIso a).hom.app X ≫
        (shiftFunctor (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) a).map
          (e.app X ≫ (opUnopCancelIso (dualComplexFunctor k ⋙ Qk)).hom.app X) =
        (e.app (X⟦a⟧) ≫ (opUnopCancelIso (dualComplexFunctor k ⋙ Qk)).hom.app (X⟦a⟧)) ≫
          ((dualComplexFunctor k ⋙ Qk).commShiftIso a).hom.app X := by
      rw [Functor.map_comp, reassoc_of% h2a, h3a, Category.assoc]
    exact (congrArg (· ≫ (shiftFunctor (HomotopyCategory (ModuleCat.{u} k)
      (ComplexShape.up ℤ)) a).map (e.app X ≫
        (opUnopCancelIso (dualComplexFunctor k ⋙ Qk)).hom.app X)) hL).trans hmain

private noncomputable def dualShortComplexOp (k : Type u) [Field k]
    (S : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ)) :
    ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ShortComplex.mk ((dualComplexFunctor k).map S.g.op) ((dualComplexFunctor k).map S.f.op) (by
    rw [← Functor.map_comp, ← op_comp, S.zero, op_zero]
    apply HomologicalComplex.hom_ext; intro n; exact ofHom_dualMap_zero _ _)

private noncomputable def dualSplitting (k : Type u) [Field k]
    (S : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ))
    (σ : ∀ n : ℤ, (S.map (HomologicalComplex.eval _ _ n)).Splitting) :
    ∀ n : ℤ, ((dualShortComplexOp k S).map (HomologicalComplex.eval _ _ n)).Splitting := fun n ↦
  let τ : (S.map (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) (-n))).Splitting := σ (-n)
  { r := ModuleCat.ofHom (τ.s.hom.dualMap)
    s := ModuleCat.ofHom (τ.r.hom.dualMap)
    f_r := by
      have hsg : τ.s ≫ S.g.f (-n) = 𝟙 _ := τ.s_g
      dsimp [dualShortComplexOp, dualComplexFunctor]
      rw [ofHom_dualMap_comp, hsg]; rfl
    s_g := by
      have hfr : S.f.f (-n) ≫ τ.r = 𝟙 _ := τ.f_r
      dsimp [dualShortComplexOp, dualComplexFunctor]
      rw [ofHom_dualMap_comp, hfr]; rfl
    id := by
      have hid : τ.r ≫ (S.map (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) (-n))).f +
          (S.map (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) (-n))).g ≫ τ.s =
          𝟙 (S.X₂.X (-n)) := τ.id
      have hsum : (S.map (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) (-n))).g ≫ τ.s +
          τ.r ≫ (S.map (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) (-n))).f =
          𝟙 (S.X₂.X (-n)) := (add_comm _ _).trans hid
      have hdual := congrArg (fun u : S.X₂.X (-n) ⟶ S.X₂.X (-n) ↦ ModuleCat.ofHom u.hom.dualMap)
        hsum
      rw [← ofHom_dualMap_add, ← ofHom_dualMap_comp, ← ofHom_dualMap_comp] at hdual
      exact hdual }

private lemma dualComplex_triangleOp_mor3 (k : Type u) [Field k]
    (S : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ))
    (σ : ∀ n : ℤ, (S.map (HomologicalComplex.eval _ _ n)).Splitting) :
    let T₀ := CochainComplex.triangleOfDegreewiseSplit S σ
    let U := (Pretriangulated.TriangleOpEquivalence.functor
      (CochainComplex (ModuleCat.{u} k) ℤ)).obj (op T₀)
    let S' := dualShortComplexOp k S
    let σ' := dualSplitting k S σ
    (dualComplexFunctor k).map U.mor₃ ≫ ((dualComplexFunctor k).commShiftIso 1).hom.app U.obj₁ =
      (CochainComplex.triangleOfDegreewiseSplit S' σ').mor₃ := by
  intro T₀ U S' σ'
  let C := CochainComplex (ModuleCat.{u} k) ℤ
  have hidx (p q r s : ℤ) (hpq : q = p) (hrs : r = s) :
      (S.X₃.XIsoOfEq hpq).hom ≫ ((σ p).s ≫ S.X₂.d p r ≫ (σ r).r) ≫ (S.X₁.XIsoOfEq hrs).hom =
        (σ q).s ≫ S.X₂.d q s ≫ (σ s).r := by subst hpq; subst hrs; simp
  have hop1 : U.mor₃ =
      ((opShiftFunctorEquivalence C 1).counitIso.inv.app (op S.X₁) ≫
        (CochainComplex.homOfDegreewiseSplit S σ).op⟦(1 : ℤ)⟧') := rfl
  rw [hop1, opShiftFunctorEquivalence_counitIso_inv_app (op S.X₁) 1 (-1) (add_neg_cancel 1),
    shiftFunctor_op_map (CochainComplex.homOfDegreewiseSplit S σ).op 1 (-1) (add_neg_cancel 1)]
  change (dualComplexFunctor k).map _ ≫ (dualComplexCommShiftIsoApp k (op S.X₃) 1).hom = _
  dsimp only [dualComplexCommShiftIsoApp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, U, T₀,
    Pretriangulated.TriangleOpEquivalence.functor, CochainComplex.triangleOfDegreewiseSplit]
  rw [← Category.assoc, ← (dualComplexFunctor k).map_comp]
  apply HomologicalComplex.hom_ext; intro n
  rw [HomologicalComplex.comp_f]
  dsimp only [dualComplexFunctor, dualComplexObj, dualComplexShiftOpIso,
    unop_op, HomologicalComplex.Hom.isoOfComponents_hom_f, Functor.op_obj]
  rw [ofHom_dualMap_comp]
  have hmorph :
      ((shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app S.X₁).op ≫
          (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).inv.app (op (S.X₁⟦(1 : ℤ)⟧)) ≫
          ((shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).hom.app (op (S.X₁⟦(1 : ℤ)⟧)) ≫
          (CochainComplex.homOfDegreewiseSplit S σ).op.unop⟦(-1 : ℤ)⟧'.op ≫
          (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).inv.app (op S.X₃)) ≫
          (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).hom.app (op S.X₃) =
      ((shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app S.X₁).op ≫
        (CochainComplex.homOfDegreewiseSplit S σ⟦(-1 : ℤ)⟧').op := by
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact congrArg (((shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app S.X₁).op ≫ ·)
      (Category.comp_id _)
  have h1 :
      ((((shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app S.X₁).op ≫
          (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).inv.app (op (S.X₁⟦(1 : ℤ)⟧)) ≫
          ((shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).hom.app (op (S.X₁⟦(1 : ℤ)⟧)) ≫
          (CochainComplex.homOfDegreewiseSplit S σ).op.unop⟦(-1 : ℤ)⟧'.op ≫
          (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).inv.app (op S.X₃)) ≫
          (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).hom.app (op S.X₃)).unop.f (-n)) =
        ((CochainComplex.homOfDegreewiseSplit S σ⟦(-1 : ℤ)⟧') ≫
        (shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app S.X₁).f (-n) := by
    have hu := congrArg Quiver.Hom.unop hmorph
    simp only [unop_comp, Quiver.Hom.unop_op, Category.assoc] at hu
    exact congrArg (fun u ↦ u.f (-n)) hu
  have hstep :
      (shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app S.X₁ =
        (shiftFunctorAdd' C 1 (-1) 0 (add_neg_cancel 1)).inv.app S.X₁ ≫
        (shiftFunctorZero C ℤ).hom.app S.X₁ := rfl
  have hlhs :
      (S.X₃.XIsoOfEq (by lia : -(n + 1) = -n + -1)).hom ≫
        ((((shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app S.X₁).op ≫
            (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).inv.app (op (S.X₁⟦(1 : ℤ)⟧)) ≫
            ((shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).hom.app (op (S.X₁⟦(1 : ℤ)⟧)) ≫
            (CochainComplex.homOfDegreewiseSplit S σ).op.unop⟦(-1 : ℤ)⟧'.op ≫
            (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).inv.app (op S.X₃)) ≫
            (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).hom.app (op S.X₃)).unop.f (-n)) =
      (σ (-(n + 1))).s ≫ S.X₂.d (-(n + 1)) (-n) ≫ (σ (-n)).r := by
    rw [h1, HomologicalComplex.comp_f, hstep, HomologicalComplex.comp_f,
      show ((CochainComplex.homOfDegreewiseSplit S σ)⟦(-1 : ℤ)⟧').f (-n) =
        (σ (-n + (-1))).s ≫ S.X₂.d (-n + (-1)) (-n + (-1) + 1) ≫
          (σ (-n + (-1) + 1)).r from CochainComplex.homOfDegreewiseSplit_f S σ (-n + (-1))]
    have hstep' :
        ((shiftFunctorAdd' C 1 (-1) 0 (add_neg_cancel 1)).inv.app S.X₁).f (-n) ≫
          ((shiftFunctorZero C ℤ).hom.app S.X₁).f (-n) =
        (S.X₁.XIsoOfEq (by lia : -n + (-1) + 1 = -n)).hom := by
      rw [CochainComplex.shiftFunctorAdd'_inv_app_f', CochainComplex.shiftFunctorZero_hom_app_f]
      exact HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom _ _ _
    rw [hstep']
    simpa only [HomologicalComplex.XIsoOfEq, Category.assoc] using
      hidx (-n + (-1)) (-(n + 1)) (-n + (-1) + 1) (-n) (by lia) (by lia)
  have hrhs : (CochainComplex.homOfDegreewiseSplit S' σ').f n =
      (σ' n).s ≫ S'.X₂.d n (n + 1) ≫ (σ' (n + 1)).r :=
    CochainComplex.homOfDegreewiseSplit_f S' σ' n
  have hmain : ModuleCat.ofHom
      (((S.X₃.XIsoOfEq (by lia : -(n + 1) = -n + -1)).hom ≫
          ((((shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app S.X₁).op ≫
              (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).inv.app (op (S.X₁⟦(1 : ℤ)⟧)) ≫
              ((shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).hom.app (op (S.X₁⟦(1 : ℤ)⟧)) ≫
              (CochainComplex.homOfDegreewiseSplit S σ).op.unop⟦(-1 : ℤ)⟧'.op ≫
              (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).inv.app (op S.X₃)) ≫
              (shiftFunctorOpIso C 1 (-1) (add_neg_cancel 1)).hom.app (op S.X₃)).unop.f (-n))
        ).hom.dualMap) =
      (CochainComplex.homOfDegreewiseSplit S' σ').f n := by
    rw [hlhs, hrhs]
    dsimp only [S', σ', dualShortComplexOp, dualComplexFunctor, dualComplexObj, dualSplitting]
    rw [ofHom_dualMap_comp, ofHom_dualMap_comp]
  exact hmain

private instance instIsTriangulatedDualHomotopyFunctor (k : Type u) [Field k] :
    (dualHomotopyFunctor k).IsTriangulated where
  map_distinguished T hT := by
    let Qk := HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)
    change T ∈ Pretriangulated.Opposite.distinguishedTriangles _ at hT
    rw [Pretriangulated.Opposite.mem_distinguishedTriangles_iff'] at hT
    obtain ⟨T', hT', ⟨eT⟩⟩ := hT
    rw [HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit] at hT'
    obtain ⟨S, σ, ⟨eS⟩⟩ := hT'
    let T₀ := CochainComplex.triangleOfDegreewiseSplit S σ
    let U := (Pretriangulated.TriangleOpEquivalence.functor
      (CochainComplex (ModuleCat.{u} k) ℤ)).obj (op T₀)
    let eOp : (triangleOpEquivalence _).functor.obj (op (Qk.mapTriangle.obj T₀)) ≅
        Qk.op.mapTriangle.obj U :=
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by dsimp [U, T₀, triangleOpEquivalence, Pretriangulated.TriangleOpEquivalence.functor,
              CochainComplex.triangleOfDegreewiseSplit]; simp)
        (by dsimp [U, T₀, triangleOpEquivalence, Pretriangulated.TriangleOpEquivalence.functor,
              CochainComplex.triangleOfDegreewiseSplit]; simp)
        (by
          dsimp [U, T₀, triangleOpEquivalence, Pretriangulated.TriangleOpEquivalence.functor,
            CochainComplex.triangleOfDegreewiseSplit]
          rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
          apply Quiver.Hom.unop_inj
          simp [Functor.shift_map_op, Qk.map_opShiftFunctorEquivalence_counitIso_inv_app_unop])
    have : NatTrans.CommShift (dualHomotopyFactors k).hom ℤ := inferInstance
    let eMid : (dualHomotopyFunctor k).mapTriangle.obj (Qk.op.mapTriangle.obj U) ≅
        Qk.mapTriangle.obj ((dualComplexFunctor k).mapTriangle.obj U) :=
      Triangle.isoMk _ _ ((dualHomotopyFactors k).app U.obj₁)
        ((dualHomotopyFactors k).app U.obj₂) ((dualHomotopyFactors k).app U.obj₃)
        ((dualHomotopyFactors k).hom.naturality U.mor₁)
        ((dualHomotopyFactors k).hom.naturality U.mor₂) (by
          have hcs := NatTrans.shift_app_comm (dualHomotopyFactors k).hom (1 : ℤ) U.obj₁
          rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hcs
          have hnat := (dualHomotopyFactors k).hom.naturality U.mor₃
          dsimp at hcs hnat ⊢
          rw [Functor.map_comp_assoc, Category.assoc, hcs, reassoc_of% hnat, Qk.map_comp_assoc])
    let S' := dualShortComplexOp k S
    let σ' := dualSplitting k S σ
    let eCoch : (dualComplexFunctor k).mapTriangle.obj U ≅
        CochainComplex.triangleOfDegreewiseSplit S' σ' :=
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by dsimp [U, T₀, S', dualShortComplexOp, Pretriangulated.TriangleOpEquivalence.functor,
              CochainComplex.triangleOfDegreewiseSplit]; simp)
        (by dsimp [U, T₀, S', dualShortComplexOp, Pretriangulated.TriangleOpEquivalence.functor,
              CochainComplex.triangleOfDegreewiseSplit]; simp)
        (by
          dsimp only [Functor.mapTriangle, Iso.refl_hom, Category.id_comp,
            Functor.map_id, Category.comp_id]
          exact dualComplex_triangleOp_mor3 k S σ)
    exact Pretriangulated.isomorphic_distinguished _
      (CochainComplex.trianglehOfDegreewiseSplit_distinguished S' σ') _
      ((dualHomotopyFunctor k).mapTriangle.mapIso
        (eT ≪≫ (triangleOpEquivalence _).functor.mapIso (Iso.op eS.symm) ≪≫ eOp) ≪≫
        eMid ≪≫ Qk.mapTriangle.mapIso eCoch)

private lemma dualComplexObj_acyclic (k : Type u) [Field k]
    {K : CochainComplex (ModuleCat.{u} k) ℤ} (hK : K.Acyclic) :
    ((dualComplexFunctor k).obj (op K)).Acyclic := fun n ↦ by
  have hex := hK (-n)
  rw [HomologicalComplex.exactAt_iff' _ (-n - 1) (-n) (-n + 1)
    (up_prev _ _ (by lia)) (up_next _ _ (by lia)),
    ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1)
    (up_prev _ _ (by lia)) (up_next _ _ (by lia)),
    ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range ((K.d (-n) (-(n - 1))).hom.dualMap) =
    LinearMap.ker ((K.d (-(n + 1)) (-n)).hom.dualMap)
  have h1 := LinearMap.range_dualMap_eq_dualAnnihilator_ker (K.d (-n) (-(n - 1))).hom
  have h2 : LinearMap.ker ((K.d (-(n + 1)) (-n)).hom.dualMap) =
      (LinearMap.range (K.d (-(n + 1)) (-n)).hom).dualAnnihilator := by
    ext φ; simp [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff]
  have heq1 : -(n - 1) = -n + 1 := by lia
  have heq2 : -(n + 1) = -n - 1 := by lia
  rw [h1, h2, heq1, heq2]; exact congrArg Submodule.dualAnnihilator hex.symm

private lemma dualHomotopyFunctor_inverts_quasiIso (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    (HomotopyCategory.quasiIso (ModuleCat.{u} k) (ComplexShape.up ℤ)).op.IsInvertedBy
      (dualHomotopyFunctor k ⋙ DerivedCategory.Qh) := by
  intro X Y f hf
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at hf
  obtain ⟨Z, g, h, hdist, hZ⟩ := (HomotopyCategory.subcategoryAcyclic _).trW_op_iff.2 hf
  obtain ⟨K, hK⟩ := HomotopyCategory.quotient_obj_surjective Z.unop
  have hKacyc : K.Acyclic := by
    change (HomotopyCategory.subcategoryAcyclic _) Z.unop at hZ
    rwa [← hK, HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hZ
  have heqZ : Z = op ((HomotopyCategory.quotient _ _).obj K) := congrArg op hK.symm
  have hDKacyc : (HomotopyCategory.subcategoryAcyclic _) ((dualHomotopyFunctor k).obj Z) := by
    rw [heqZ]; exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2
      (dualComplexObj_acyclic k hKacyc)
  have htrW : (HomotopyCategory.subcategoryAcyclic _).trW ((dualHomotopyFunctor k).map f) :=
    (ObjectProperty.trW_iff _ _).2 ⟨_, _, _, (dualHomotopyFunctor k).map_distinguished _ hdist,
      hDKacyc⟩
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at htrW
  exact Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ _) _ htrW

private noncomputable abbrev dualShortComplex (k : Type u) [Field k]
    (S : ShortComplex (ModuleCat.{u} k)) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom S.g.hom.dualMap) (ModuleCat.ofHom S.f.hom.dualMap)
    (dualHom_ext fun _ _ ↦ by simp)

private noncomputable def dualShortComplexHomologyEquiv (k : Type u) [Field k]
    (S : ShortComplex (ModuleCat.{u} k)) :
    (dualShortComplex k S).moduleCatLeftHomologyData.H ≃ₗ[k]
      Module.Dual k S.moduleCatLeftHomologyData.H := by
  have hInjk : Module.Injective k k := Module.injective_of_isSemisimpleRing (R := k) k
  let toDualH : LinearMap.ker (dualShortComplex k S).g.hom →ₗ[k]
      Module.Dual k S.moduleCatLeftHomologyData.H :=
    { toFun := fun φ ↦ (LinearMap.range S.moduleCatToCycles).liftQ
        (φ.1.comp (LinearMap.ker S.g.hom).subtype) (by
          rintro _ ⟨x₁, rfl⟩; exact LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2) x₁)
      map_add' := fun _ _ ↦ by ext ⟨y, hy⟩; rfl
      map_smul' := fun _ _ ↦ by ext ⟨y, hy⟩; rfl }
  have hvanish : LinearMap.range (dualShortComplex k S).moduleCatToCycles ≤
      LinearMap.ker toDualH := by
    rintro _ ⟨ψ, rfl⟩; rw [LinearMap.mem_ker]; ext ⟨y, hy⟩
    change ψ (S.g.hom y) = 0; rw [LinearMap.mem_ker.1 hy, map_zero]
  refine LinearEquiv.ofBijective
    ((LinearMap.range (dualShortComplex k S).moduleCatToCycles).liftQ toDualH hvanish) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hker_le : LinearMap.ker S.g.hom ≤ LinearMap.ker φ :=
      fun y hy ↦ LinearMap.congr_fun (LinearMap.mem_ker.1 hq) (Submodule.Quotient.mk ⟨y, hy⟩)
    let ψ₀ := ((LinearMap.ker S.g.hom).liftQ φ hker_le).comp
      S.g.hom.quotKerEquivRange.symm.toLinearMap
    obtain ⟨ψ, hψ⟩ := hInjk.out (LinearMap.range S.g.hom).subtype (Submodule.injective_subtype _) ψ₀
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨ψ, Subtype.ext <| LinearMap.ext fun x ↦ ?_⟩
    change ψ (S.g.hom x) = φ x
    have hq_im : S.g.hom.quotKerEquivRange.symm ⟨S.g.hom x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x :=
      S.g.hom.quotKerEquivRange.symm_apply_eq.2 rfl
    simpa [ψ₀, hq_im] using hψ ⟨S.g.hom x, ⟨x, rfl⟩⟩
  · intro ℓ
    let ℓ₀ := ℓ.comp (LinearMap.range S.moduleCatToCycles).mkQ
    obtain ⟨φ, hφ⟩ := hInjk.out (LinearMap.ker S.g.hom).subtype (Submodule.injective_subtype _) ℓ₀
    have hφker : φ ∈ LinearMap.ker (dualShortComplex k S).g.hom := by
      rw [LinearMap.mem_ker]; ext x₁
      have hx₁ : φ (S.f.hom x₁) =
          ℓ ((LinearMap.range S.moduleCatToCycles).mkQ (S.moduleCatToCycles x₁)) :=
        hφ (S.moduleCatToCycles x₁)
      have hmk0 : (LinearMap.range S.moduleCatToCycles).mkQ (S.moduleCatToCycles x₁) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x₁)
      exact hx₁.trans (by rw [hmk0]; exact map_zero ℓ)
    refine ⟨Submodule.Quotient.mk ⟨φ, hφker⟩, LinearMap.ext fun q ↦ ?_⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact hφ ⟨y, hy⟩

private noncomputable def dualComplexHomologyIso (k : Type u) [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    ((dualComplexFunctor k).obj (op K)).homology n ≅
      ModuleCat.of k (Module.Dual k (K.homology (-n))) :=
  let S := K.sc' (-(n + 1)) (-n) (-(n - 1))
  let eH : K.homology (-n) ≅ S.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' (-(n + 1)) (-n) (-(n - 1))
      (up_prev _ _ (by lia)) (up_next _ _ (by lia)) ≪≫ S.moduleCatHomologyIso
  (((dualComplexFunctor k).obj (op K)).homologyIsoSc' (n - 1) n (n + 1)
      (up_prev _ _ (by lia)) (up_next _ _ (by lia)))
    ≪≫ (dualShortComplex k S).moduleCatHomologyIso
    ≪≫ (dualShortComplexHomologyEquiv k S).toModuleIso ≪≫ (eH.toLinearEquiv.dualMap).toModuleIso

private lemma eval_comp_dualMap_dualMap {k : Type u} [Field k] {X Y : ModuleCat.{u} k}
    (u : X ⟶ Y) :
    ModuleCat.ofHom (Module.Dual.eval k X) ≫
      ModuleCat.ofHom (ModuleCat.ofHom u.hom.dualMap).hom.dualMap =
    u ≫ ModuleCat.ofHom (Module.Dual.eval k Y) := by ext; rfl

private noncomputable def evalComplexNatTrans (k : Type u) [Field k] :
    𝟭 (CochainComplex (ModuleCat.{u} k) ℤ) ⟶
      opOp _ ⋙ (dualComplexFunctor k).op ⋙ dualComplexFunctor k where
  app K :=
    { f := fun n ↦ (K.XIsoOfEq (neg_neg n).symm).hom ≫
        ModuleCat.ofHom (Module.Dual.eval k (K.X (- -n)))
      comm' := fun i j _ ↦ by
        have hd {p p' q q' : ℤ} (hp : p = p') (hq : q = q') :
            (K.XIsoOfEq hp).hom ≫ K.d p' q' = K.d p q ≫ (K.XIsoOfEq hq).hom := by
          subst hp; subst hq; simp
        dsimp [dualComplexFunctor, dualComplexObj]
        rw [Category.assoc, eval_comp_dualMap_dualMap, ← Category.assoc,
          hd (neg_neg i).symm (neg_neg j).symm, Category.assoc] }
  naturality {K L} φ := by
    apply HomologicalComplex.hom_ext; intro n
    have hφ {p q : ℤ} (hpq : p = q) :
        (K.XIsoOfEq hpq).hom ≫ φ.f q = φ.f p ≫ (L.XIsoOfEq hpq).hom := by
      subst hpq; simp
    dsimp [dualComplexFunctor, dualComplexObj]
    rw [Category.assoc, eval_comp_dualMap_dualMap, ← Category.assoc, ← Category.assoc,
      ← hφ (neg_neg n).symm, Category.assoc]

private lemma quasiIso_evalComplexNatTrans_app (k : Type u) [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℤ)
    (hfin : ∀ m : ℤ, Module.Finite k (K.homology m)) :
    HomologicalComplex.quasiIso (ModuleCat.{u} k) (ComplexShape.up ℤ)
      ((evalComplexNatTrans k).app K) := by
  rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]; intro n
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (up_prev _ _ rfl) (up_next _ _ rfl)]
  let S := K.sc' (- -(n - 1)) (- -n) (- -(n + 1))
  let eSc : K.sc' (n - 1) n (n + 1) ≅ S :=
    ShortComplex.isoMk (K.XIsoOfEq (neg_neg _).symm) (K.XIsoOfEq (neg_neg n).symm)
      (K.XIsoOfEq (neg_neg _).symm) (by dsimp [S]; simp) (by dsimp [S]; simp)
  let τ : S ⟶ dualShortComplex k (dualShortComplex k S) :=
    { τ₁ := ModuleCat.ofHom (Module.Dual.eval k S.X₁)
      τ₂ := ModuleCat.ofHom (Module.Dual.eval k S.X₂)
      τ₃ := ModuleCat.ofHom (Module.Dual.eval k S.X₃)
      comm₁₂ := evalHom_ext fun _ _ ↦ rfl
      comm₂₃ := evalHom_ext fun _ _ ↦ rfl }
  have hmap : (HomologicalComplex.shortComplexFunctor' _ _ (n - 1) n (n + 1)).map
      ((evalComplexNatTrans k).app K) = eSc.hom ≫ τ := by ext <;> rfl
  rw [ShortComplex.quasiIso_iff, hmap]
  suffices IsIso (ShortComplex.homologyMap τ) by rw [ShortComplex.homologyMap_comp]; infer_instance
  have hHfin : Module.Finite k S.moduleCatLeftHomologyData.H := by
    have := hfin (- -n)
    exact Module.Finite.equiv ((K.homologyIsoSc' (- -(n - 1)) (- -n) (- -(n + 1))
      (up_prev _ _ (by lia)) (up_next _ _ (by lia)) ≪≫ S.moduleCatHomologyIso).toLinearEquiv)
  let Φ₁ := dualShortComplexHomologyEquiv k S
  let Φ₂ := dualShortComplexHomologyEquiv k (dualShortComplex k S)
  let postIso : (dualShortComplex k (dualShortComplex k S)).homology ≅
      ModuleCat.of k (Module.Dual k (Module.Dual k S.moduleCatLeftHomologyData.H)) :=
    (dualShortComplex k (dualShortComplex k S)).moduleCatHomologyIso ≪≫
      Φ₂.toModuleIso ≪≫ (Φ₁.symm.dualMap).toModuleIso
  have hcomm : S.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap τ ≫ postIso.hom =
      ModuleCat.ofHom (Module.Dual.eval k S.moduleCatLeftHomologyData.H) :=
    dualHom_ext fun q ℓ ↦ by
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨p, rfl⟩ := Φ₁.surjective ℓ
      obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ p
      let yK : S.moduleCatLeftHomologyData.K := ⟨y, hy⟩
      let φH : (dualShortComplex k S).moduleCatLeftHomologyData.H :=
        Submodule.Quotient.mk (⟨φ, hφ⟩ : (dualShortComplex k S).moduleCatLeftHomologyData.K)
      have hπ : S.moduleCatLeftHomologyData.π yK = Submodule.Quotient.mk ⟨y, hy⟩ := rfl
      rw [← hπ]
      let liftK : S.moduleCatLeftHomologyData.K ⟶
          (dualShortComplex k (dualShortComplex k S)).moduleCatLeftHomologyData.K :=
        ModuleCat.ofHom
          { toFun := fun z ↦ ⟨Module.Dual.eval k S.X₂ z.1, by
              rw [LinearMap.mem_ker]; ext ψ
              change ψ (S.g.hom z.1) = 0
              rw [LinearMap.mem_ker.1 z.2, map_zero]⟩
            map_add' := fun x y ↦ Subtype.ext ((Module.Dual.eval k S.X₂).map_add x.1 y.1)
            map_smul' := fun r x ↦ Subtype.ext ((Module.Dual.eval k S.X₂).map_smul r x.1) }
      have hτK : S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap τ =
          liftK ≫ (dualShortComplex k (dualShortComplex k S)).moduleCatCyclesIso.inv := by
        rw [← cancel_mono (dualShortComplex k (dualShortComplex k S)).iCycles,
          Category.assoc, Category.assoc, ShortComplex.cyclesMap_i,
          ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc,
          ShortComplex.moduleCatCyclesIso_inv_iCycles]; rfl
      have hstep : S.moduleCatLeftHomologyData.π ≫ S.moduleCatHomologyIso.inv ≫
          ShortComplex.homologyMap τ ≫
          (dualShortComplex k (dualShortComplex k S)).moduleCatHomologyIso.hom =
          liftK ≫ (dualShortComplex k (dualShortComplex k S)).moduleCatLeftHomologyData.π := by
        rw [← ShortComplex.moduleCatCyclesIso_inv_π_assoc, ShortComplex.homologyπ_naturality_assoc,
          reassoc_of% hτK, ShortComplex.π_moduleCatCyclesIso_hom, Iso.inv_hom_id_assoc]
      have happ := congrArg (fun g : Module.Dual k _ ↦ g (Φ₁ φH))
        (ConcreteCategory.congr_hom
          (hstep =≫ (Φ₂.toModuleIso ≪≫ (Φ₁.symm.dualMap).toModuleIso).hom) yK)
      let π₂ := (dualShortComplex k (dualShortComplex k S)).moduleCatLeftHomologyData.π
      have hrhs : (Φ₁.symm.dualMap (Φ₂ (π₂ (liftK yK)))) (Φ₁ φH) =
          (Φ₁ φH) (S.moduleCatLeftHomologyData.π yK) := by
        change (Φ₂ (π₂ (liftK yK))) (Φ₁.symm (Φ₁ φH)) = _
        rw [Φ₁.symm_apply_apply]; rfl
      have hlhs :
          (S.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap τ ≫ postIso.hom)
            (S.moduleCatLeftHomologyData.π yK) (Φ₁ φH) =
          (Φ₁.symm.dualMap (Φ₂ (π₂ (liftK yK)))) (Φ₁ φH) := by
        simpa [postIso, π₂] using happ
      exact hlhs.trans hrhs
  have : Module.Free k S.moduleCatLeftHomologyData.H := Module.Free.of_divisionRing k _
  have : Module.IsReflexive k S.moduleCatLeftHomologyData.H := inferInstance
  have hiso_eval : IsIso (ModuleCat.ofHom (Module.Dual.eval k S.moduleCatLeftHomologyData.H)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (Module.bijective_dual_eval k _)
  have hiso_comp :
      IsIso ((S.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap τ) ≫ postIso.hom) := by
    rw [Category.assoc, hcomm]; exact hiso_eval
  have : IsIso (S.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap τ) :=
    IsIso.of_isIso_comp_right (S.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap τ) postIso.hom
  exact IsIso.of_isIso_comp_left S.moduleCatHomologyIso.inv (ShortComplex.homologyMap τ)

private def modCommRingCatOfEquiv (k : Type u) [Field k] :
    ModuleCat.{u} k ≌ ModuleCat.{u} (CommRingCat.of k) where
  functor :=
    { obj := fun V ↦ ModuleCat.of (CommRingCat.of k) V, map := fun f ↦ ModuleCat.ofHom f.hom }
  inverse := { obj := fun V ↦ ModuleCat.of k V, map := fun f ↦ ModuleCat.ofHom f.hom }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private instance instAdditiveModCommRingCatOfEquiv (k : Type u) [Field k] :
    (modCommRingCatOfEquiv k).functor.Additive where

private lemma isIso_fromTildeΓ_specField {k : Type u} [Field k]
    (M : (Spec (CommRingCat.of k)).Modules) : IsIso M.fromTildeΓ := by
  have : IsIso ((sheafToPresheaf _ _).map (modulesSpecToSheaf.map M.fromTildeΓ)) := by
    rw [NatTrans.isIso_iff_isIso_app]; intro Uop; induction Uop with | op U =>
    by_cases hpt : (default : Spec (CommRingCat.of k)) ∈ U
    · have hUtop : U = ⊤ := SetLike.ext fun x ↦ by simp [Subsingleton.elim x default, hpt]
      subst hUtop
      have htop := M.toOpen_fromTildeΓ_app ⊤
      rw [show (homOfLE le_top : (⊤ : (Spec (CommRingCat.of k)).Opens) ⟶ ⊤).op = 𝟙 (op ⊤) from rfl,
        CategoryTheory.Functor.map_id] at htop
      have : IsIso (tilde.toOpen ((modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)) ⊤) :=
        (tilde.isoTop _).isIso_hom
      exact IsIso.of_isIso_fac_left htop
    · have hUbot : U = ⊥ := SetLike.ext fun x ↦ by simp [Subsingleton.elim x default, hpt]
      let t₁ :=
        (modulesSpecToSheaf.obj (tilde (moduleSpecΓFunctor.obj M))).isTerminalOfEqEmpty hUbot
      let t₂ := (modulesSpecToSheaf.obj M).isTerminalOfEqEmpty hUbot
      exact ⟨t₁.from _, t₁.hom_ext _ _, t₂.hom_ext _ _⟩
  have : IsIso (modulesSpecToSheaf.map M.fromTildeΓ) :=
    isIso_of_fully_faithful (sheafToPresheaf _ _) (modulesSpecToSheaf.map M.fromTildeΓ)
  exact (SpecModulesToSheafFullyFaithful (R := CommRingCat.of k)).isIso_of_isIso_map M.fromTildeΓ

@[simps] private noncomputable def specFieldTildeEquiv (k : Type u) [Field k] :
    ModuleCat.{u} (CommRingCat.of k) ≌ (Spec (CommRingCat.of k)).Modules where
  functor := tilde.functor (CommRingCat.of k)
  inverse := moduleSpecΓFunctor (R := CommRingCat.of k)
  unitIso := tilde.toTildeΓNatIso (R := CommRingCat.of k)
  counitIso := NatIso.ofComponents
    (fun M ↦ @asIso _ _ _ _ M.fromTildeΓ (isIso_fromTildeΓ_specField M))
    (fun f ↦ (tilde.adjunction (R := CommRingCat.of k)).counit.naturality f)
  functor_unitIso_comp M := (tilde.adjunction (R := CommRingCat.of k)).left_triangle_components M

private noncomputable def specFieldModulesEquiv (k : Type u) [Field k] :
    ModuleCat.{u} k ≌ (Spec (CommRingCat.of k)).Modules :=
  (modCommRingCatOfEquiv k).trans (specFieldTildeEquiv k)

private instance instAdditiveSpecFieldModulesEquiv (k : Type u) [Field k] :
    (specFieldModulesEquiv k).functor.Additive where
  map_add := by intros; exact tilde.map_add _ _

private instance instAdditiveDualComplexFunctor (k : Type u) [Field k] :
    (dualComplexFunctor k).Additive where
  map_add {X Y} f g := by
    apply HomologicalComplex.hom_ext; intro n
    change ModuleCat.ofHom ((f.unop.f (-n) + g.unop.f (-n)).hom.dualMap) = _
    exact (ofHom_dualMap_add _ _).symm

private instance instLinearDualComplexFunctor (k : Type u) [Field k] :
    (dualComplexFunctor k).Linear k where
  map_smul {X Y} f r := by
    apply HomologicalComplex.hom_ext; intro n
    change ModuleCat.ofHom ((r • f.unop.f (-n)).hom.dualMap) = _
    exact ofHom_dualMap_smul r _

private instance instLinearDualHomotopyFunctor (k : Type u) [Field k] :
    (dualHomotopyFunctor k).Linear k where
  map_smul {X Y} f r := by
    induction X with | op X' => induction Y with | op Y' =>
    let Qk := HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X'
    obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y'
    have hq : f = (Qk.map (Quot.out f.unop)).op := by
      rw [HomotopyCategory.quotient_map_out]; rfl
    rw [hq, ← Linear.op_smul, ← Functor.map_smul]
    have hnat (φ : L ⟶ K) :
        (dualHomotopyFunctor k).map (Qk.map φ).op =
          (dualHomotopyFactors k).hom.app (op K) ≫
            Qk.map ((dualComplexFunctor k).map φ.op) ≫
            (dualHomotopyFactors k).inv.app (op L) := by
      have h := (dualHomotopyFactors k).hom.naturality φ.op
      dsimp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] at h
      have h' := congrArg (· ≫ (dualHomotopyFactors k).inv.app (op L)) h
      simpa only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using h'
    rw [hnat, hnat, Linear.op_smul, Functor.map_smul, Functor.map_smul,
      Linear.smul_comp, Linear.comp_smul]

private noncomputable def dualSingleIso (k : Type u) [Field k] (V : ModuleCat.{u} k) :
    (dualComplexFunctor k).obj (op ((CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj V)) ≅
      (CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj
        (ModuleCat.of k (Module.Dual k V)) := by
  let KV := (CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj V
  have hZ {n : ℤ} (hn : n ≠ 0) : IsZero (((dualComplexFunctor k).obj (op KV)).X n) := by
    have hZK := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 V (-n) (by lia)
    have : Subsingleton (KV.X (-n)) := ModuleCat.isZero_iff_subsingleton.1 hZK
    exact ModuleCat.isZero_iff_subsingleton.2
      (show Subsingleton (Module.Dual k (KV.X (-n))) from inferInstance)
  exact HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ if hn : n = 0 then by
        subst hn
        exact ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
          V).toLinearEquiv.dualMap.symm).toModuleIso ≪≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of k (Module.Dual k V))).symm
      else (hZ hn).iso (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ n hn))
    (fun i j hij ↦ by
      have : i + 1 = j := by simpa using hij
      by_cases hi : i = 0
      · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ j (by lia)).eq_of_tgt _ _
      · exact (hZ hi).eq_of_src _ _)

private noncomputable def dualSelfLinearEquiv (k : Type u) [Field k] : Module.Dual k k ≃ₗ[k] k where
  toFun φ := φ 1
  invFun r := LinearMap.mulLeft k r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := LinearMap.ext fun x ↦ by
    change (φ 1) * x = φ x; rw [mul_comm, ← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one]
  right_inv r := mul_one r

private noncomputable def dualDerivedMod (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    (DerivedCategory (ModuleCat.{u} k))ᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} k) :=
  Localization.lift (dualHomotopyFunctor k ⋙ DerivedCategory.Qh)
    (dualHomotopyFunctor_inverts_quasiIso k) DerivedCategory.Qh.op

private noncomputable instance instLiftingDualDerivedMod (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    Localization.Lifting DerivedCategory.Qh.op
      (HomotopyCategory.quasiIso (ModuleCat.{u} k) (.up ℤ)).op
      (dualHomotopyFunctor k ⋙ DerivedCategory.Qh) (dualDerivedMod k) :=
  Localization.liftingLift (dualHomotopyFunctor k ⋙ DerivedCategory.Qh)
    (dualHomotopyFunctor_inverts_quasiIso k) DerivedCategory.Qh.op

private noncomputable instance instCommShiftDualDerivedMod (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    (dualDerivedMod k).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Qh.op
    (HomotopyCategory.quasiIso (ModuleCat.{u} k) (.up ℤ)).op ℤ
    (dualHomotopyFunctor k ⋙ DerivedCategory.Qh) (dualDerivedMod k)

private noncomputable abbrev dualDerivedModFactorsh (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    DerivedCategory.Qh.op ⋙ dualDerivedMod k ≅ dualHomotopyFunctor k ⋙ DerivedCategory.Qh :=
  Localization.Lifting.iso DerivedCategory.Qh.op
    (HomotopyCategory.quasiIso (ModuleCat.{u} k) (.up ℤ)).op
    (dualHomotopyFunctor k ⋙ DerivedCategory.Qh) (dualDerivedMod k)

private instance instIsTriangulatedDualDerivedMod (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    (dualDerivedMod k).IsTriangulated :=
  have : DerivedCategory.Qh.op.mapArrow.EssSurj :=
    Localization.essSurj_mapArrow DerivedCategory.Qh.op
      (HomotopyCategory.quasiIso (ModuleCat.{u} k) (.up ℤ)).op
  Functor.isTriangulated_of_precomp_iso (dualDerivedModFactorsh k)

private instance instLinearDualDerivedMod (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    (dualDerivedMod k).Linear k := by
  let _ : (DerivedCategory.Qh (C := ModuleCat.{u} k)).op.Linear k :=
    { map_smul := fun f r ↦ by
        change (DerivedCategory.Qh.map (r • f).unop).op = _
        rw [Linear.unop_smul, Functor.map_smul, Linear.op_smul]; rfl }
  exact (Localization.functor_linear_iff DerivedCategory.Qh.op
    (HomotopyCategory.quasiIso (ModuleCat.{u} k) (.up ℤ)).op k
    (dualHomotopyFunctor k ⋙ DerivedCategory.Qh) (dualDerivedMod k)).1 inferInstance

private noncomputable def dualDerivedModFactorsQ (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    DerivedCategory.Q.op ⋙ dualDerivedMod k ≅ dualComplexFunctor k ⋙ DerivedCategory.Q :=
  let A := ModuleCat.{u} k
  let Qk := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  Functor.isoWhiskerRight (NatIso.op (DerivedCategory.quotientCompQhIso A)) (dualDerivedMod k) ≪≫
    Functor.associator Qk.op DerivedCategory.Qh.op (dualDerivedMod k) ≪≫
    Functor.isoWhiskerLeft Qk.op (dualDerivedModFactorsh k) ≪≫
    (Functor.associator Qk.op (dualHomotopyFunctor k) DerivedCategory.Qh).symm ≪≫
    Functor.isoWhiskerRight (dualHomotopyFactors k) DerivedCategory.Qh ≪≫
    Functor.associator (dualComplexFunctor k) Qk DerivedCategory.Qh ≪≫
    Functor.isoWhiskerLeft (dualComplexFunctor k) (DerivedCategory.quotientCompQhIso A)

private noncomputable def evalDerivedMod (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    𝟭 (DerivedCategory (ModuleCat.{u} k)) ⟶
      opOp _ ⋙ (dualDerivedMod k).op ⋙ dualDerivedMod k := by
  let A := ModuleCat.{u} k
  let DD_comp : CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
    opOp _ ⋙ (dualComplexFunctor k).op ⋙ dualComplexFunctor k
  let DD_mod : DerivedCategory A ⥤ DerivedCategory A :=
    opOp _ ⋙ (dualDerivedMod k).op ⋙ dualDerivedMod k
  let eDD : DerivedCategory.Q ⋙ DD_mod ≅ DD_comp ⋙ DerivedCategory.Q :=
    Functor.isoWhiskerLeft (opOp _)
      (Functor.isoWhiskerRight (NatIso.op (dualDerivedModFactorsQ k)).symm (dualDerivedMod k) ≪≫
        Functor.associator (dualComplexFunctor k).op DerivedCategory.Q.op (dualDerivedMod k) ≪≫
        Functor.isoWhiskerLeft (dualComplexFunctor k).op (dualDerivedModFactorsQ k) ≪≫
        (Functor.associator (dualComplexFunctor k).op (dualComplexFunctor k)
          DerivedCategory.Q).symm) ≪≫
      (Functor.associator (opOp _) ((dualComplexFunctor k).op ⋙ dualComplexFunctor k)
        DerivedCategory.Q).symm
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (DD_comp ⋙ DerivedCategory.Q) DD_mod := ⟨eDD⟩
  exact Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
    DerivedCategory.Q (DD_comp ⋙ DerivedCategory.Q) (𝟭 _) DD_mod
    ((Functor.leftUnitor _).inv ≫ Functor.whiskerRight (evalComplexNatTrans k) DerivedCategory.Q)

private lemma dualDerivedMod_mem_and_isIso_eval (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
    (Z : DerivedCategory (ModuleCat.{u} k))
    (hZ : DerivedCategory.cohomologicalBounded (ModuleCat.isFG k) Z) :
    DerivedCategory.cohomologicalBounded (ModuleCat.isFG k) ((dualDerivedMod k).obj (op Z)) ∧
      IsIso ((evalDerivedMod k).app Z) := by
  let A := ModuleCat.{u} k
  let P_A := DerivedCategory.cohomologicalBounded (ModuleCat.isFG k)
  let K := DerivedCategory.Q.objPreimage Z
  let eK : DerivedCategory.Q.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
  obtain ⟨hFG, ⟨a, ha⟩, ⟨b, hb⟩⟩ := P_A.prop_of_iso eK.symm hZ
  have hKfin (m : ℤ) : Module.Finite k (K.homology m) := by
    have : Module.Finite k ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A m).obj K) :=
      hFG m
    exact Module.Finite.equiv (((DerivedCategory.homologyFunctorFactors A m).app K).toLinearEquiv)
  have hDK_H (n : ℤ) : ((DerivedCategory.homologyFunctor A n).obj
      (DerivedCategory.Q.obj ((dualComplexFunctor k).obj (op K)))) ≅
      ModuleCat.of k (Module.Dual k (K.homology (-n))) :=
    ((DerivedCategory.homologyFunctorFactors A n).app _) ≪≫ dualComplexHomologyIso k K n
  have hSubDual {m : ℤ} (hZ_K : IsZero (K.homology m)) :
      IsZero (ModuleCat.of k (Module.Dual k (K.homology m))) := by
    have := ModuleCat.isZero_iff_subsingleton.1 hZ_K; exact ModuleCat.isZero_of_subsingleton _
  have hPA_DK : P_A (DerivedCategory.Q.obj ((dualComplexFunctor k).obj (op K))) := by
    refine ⟨fun n ↦ ?_, ⟨-b, (DerivedCategory.isGE_iff _ (-b)).2 fun n hn ↦ ?_⟩,
      ⟨-a, (DerivedCategory.isLE_iff _ (-a)).2 fun n hn ↦ ?_⟩⟩
    · have := hKfin (-n)
      have : Module.Finite k (Module.Dual k (K.homology (-n))) :=
        Subspace.instModuleDualFiniteDimensional
      exact Module.Finite.equiv (hDK_H n).symm.toLinearEquiv
    · exact IsZero.of_iso (hSubDual (IsZero.of_iso
        ((DerivedCategory.isLE_iff _ b).1 hb (-n) (by lia))
        ((DerivedCategory.homologyFunctorFactors A (-n)).app K).symm)) (hDK_H n)
    · exact IsZero.of_iso (hSubDual (IsZero.of_iso
        ((DerivedCategory.isGE_iff _ a).1 ha (-n) (by lia))
        ((DerivedCategory.homologyFunctorFactors A (-n)).app K).symm)) (hDK_H n)
  have hPA_Z : P_A ((dualDerivedMod k).obj (op Z)) :=
    P_A.prop_of_iso
      ((dualDerivedMod k).mapIso (Iso.op eK) ≪≫ (dualDerivedModFactorsQ k).app (op K)).symm hPA_DK
  have hiso_Qmap : IsIso (DerivedCategory.Q.map ((evalComplexNatTrans k).app K)) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ)) _
      (quasiIso_evalComplexNatTrans_app k K hKfin)
  have hiso_QK : IsIso ((evalDerivedMod k).app (DerivedCategory.Q.obj K)) := by
    dsimp only [evalDerivedMod]
    rw [Localization.liftNatTrans_app]
    dsimp only [Functor.whiskerRight_app, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Category.id_comp]
    infer_instance
  have hnat := (evalDerivedMod k).naturality eK.hom; dsimp only [Functor.id_map] at hnat
  have : IsIso ((evalDerivedMod k).app (DerivedCategory.Q.obj K) ≫
      (opOp _ ⋙ (dualDerivedMod k).op ⋙ dualDerivedMod k).map eK.hom) := inferInstance
  have : IsIso (eK.hom ≫ (evalDerivedMod k).app Z) := hnat.symm ▸ this
  exact ⟨hPA_Z, IsIso.of_isIso_comp_left eK.hom ((evalDerivedMod k).app Z)⟩

private noncomputable def dualDerivedModSingleIso (k : Type u) [Field k]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] (V : ModuleCat.{u} k) :
    (dualDerivedMod k).obj (op ((DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj V)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj
        (ModuleCat.of k (Module.Dual k V)) :=
  (dualDerivedMod k).mapIso (Iso.op ((DerivedCategory.singleFunctorIsoCompQ _ 0).app V)).symm ≪≫
    (dualDerivedModFactorsQ k).app (op ((CochainComplex.singleFunctor _ 0).obj V)) ≪≫
    DerivedCategory.Q.mapIso (dualSingleIso k V) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).symm.app (ModuleCat.of k (Module.Dual k V))

private lemma injective_unit_specField (k : Type u) [Field k] :
    Injective (𝟙_ (Spec (CommRingCat.of k)).Modules) := by
  have : Module.Injective k k := Module.injective_of_isSemisimpleRing (R := k) k
  have hInjK : Injective (ModuleCat.of k k) := Module.injective_object_of_injective_module k k
  have hInjT : Injective ((specFieldModulesEquiv k).functor.obj (ModuleCat.of k k)) :=
    (specFieldModulesEquiv k).symm.toAdjunction.map_injective (ModuleCat.of k k) hInjK
  exact Injective.of_iso AlgebraicGeometry.tildeSelf hInjT

private noncomputable def tensorDualEquiv {R : CommRingCat.{u}} (M N : ModuleCat.{u} R) :
    (M ⊗ N ⟶ ModuleCat.of R R) ≃ (N ⟶ ModuleCat.of R (Module.Dual R M)) where
  toFun f := ModuleCat.ofHom
    { toFun := fun n ↦
        { toFun := fun m ↦ f.hom (m ⊗ₜ[R] n)
          map_add' := fun m₁ m₂ ↦ by rw [TensorProduct.add_tmul, map_add]
          map_smul' := fun r m ↦ by
            change f.hom ((r • m) ⊗ₜ[R] n) = r • f.hom (m ⊗ₜ[R] n)
            rw [← TensorProduct.smul_tmul', map_smul] }
      map_add' := fun n₁ n₂ ↦ LinearMap.ext fun m ↦ by
        change f.hom (m ⊗ₜ[R] (n₁ + n₂)) = f.hom (m ⊗ₜ[R] n₁) + f.hom (m ⊗ₜ[R] n₂)
        rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r n ↦ LinearMap.ext fun m ↦ by
        change f.hom (m ⊗ₜ[R] (r • n)) = r • f.hom (m ⊗ₜ[R] n)
        rw [TensorProduct.tmul_smul, map_smul] }
  invFun g := ModuleCat.ofHom (TensorProduct.lift
    { toFun := fun m ↦
        { toFun := fun n ↦ g.hom n m
          map_add' := fun n₁ n₂ ↦ by rw [map_add]; rfl
          map_smul' := fun r n ↦ by rw [map_smul]; rfl }
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun n ↦ map_add (g.hom n) m₁ m₂
      map_smul' := fun r m ↦ LinearMap.ext fun n ↦ map_smul (g.hom n) r m })
  left_inv f := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  right_inv g := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

private noncomputable def ihomUnitSpecFieldIso (k : Type u) [Field k]
    (F : (Spec (CommRingCat.of k)).Modules) :
    (ihom F).obj (𝟙_ (Spec (CommRingCat.of k)).Modules) ≅
      (specFieldModulesEquiv k).functor.obj
        (ModuleCat.of k (Module.Dual k ((specFieldModulesEquiv k).inverse.obj F))) := by
  let R := CommRingCat.of k
  let E := specFieldTildeEquiv k
  have _ : E.functor.Monoidal := TauCeti.AlgebraicGeometry.tildeMonoidal
  let M : ModuleCat.{u} R := E.inverse.obj F
  let DM : ModuleCat.{u} R := ModuleCat.of R (Module.Dual R M)
  have hDM_eq : (specFieldModulesEquiv k).functor.obj
      (ModuleCat.of k (Module.Dual k ((specFieldModulesEquiv k).inverse.obj F))) =
        E.functor.obj DM := rfl
  rw [hDM_eq]
  let eUnit : 𝟙_ (Spec R).Modules ≅ E.functor.obj (ModuleCat.of R R) :=
    AlgebraicGeometry.tildeSelf.symm
  let eTen (G : (Spec R).Modules) : F ⊗ G ≅ E.functor.obj (M ⊗ E.inverse.obj G) :=
    ((E.counitIso.symm.app F) ⊗ᵢ (E.counitIso.symm.app G)) ≪≫
      Functor.Monoidal.μIso E.functor M (E.inverse.obj G)
  let eqv (G : (Spec R).Modules) :
      (G ⟶ (ihom F).obj (𝟙_ (Spec R).Modules)) ≃ (G ⟶ E.functor.obj DM) :=
    ((ihom.adjunction F).homEquiv G (𝟙_ (Spec R).Modules)).symm.trans
      ((Iso.homCongr (eTen G) eUnit).trans
        (E.fullyFaithfulFunctor.homEquiv.symm.trans
          ((tensorDualEquiv M (E.inverse.obj G)).trans
            (E.fullyFaithfulFunctor.homEquiv.trans
              (Iso.homCongr (E.counitIso.app G) (Iso.refl _))))))
  refine Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun Gop ↦ (eqv Gop.unop).toIso) (fun {G₁ G₂} φ ↦ ?_))
  ext f
  have hTenNat : (eTen G₂.unop).inv ≫ (F ◁ φ.unop) ≫ (eTen G₁.unop).hom =
      E.functor.map (M ◁ E.inverse.map φ.unop) := by
    have h2 : E.counitIso.hom.app G₂.unop ≫ φ.unop ≫ E.counitIso.inv.app G₁.unop =
        E.functor.map (E.inverse.map φ.unop) := by
      have hn := E.counitIso.hom.naturality φ.unop
      dsimp only [Functor.comp_map, Functor.id_map] at hn
      rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    have h3 : ((E.counitIso.symm.app F).inv ⊗ₘ (E.counitIso.symm.app G₂.unop).inv) ≫
        (F ◁ φ.unop) ≫
        ((E.counitIso.symm.app F).hom ⊗ₘ (E.counitIso.symm.app G₁.unop).hom) =
        E.functor.obj M ◁ E.functor.map (E.inverse.map φ.unop) := by
      have h1 : E.counitIso.hom.app F ≫ (𝟙 F ≫ E.counitIso.inv.app F) = 𝟙 (E.functor.obj M) := by
        change E.counitIso.hom.app F ≫ 𝟙 ((𝟭 _).obj F) ≫ E.counitIso.inv.app F =
          𝟙 ((E.inverse ⋙ E.functor).obj F)
        rw [Category.id_comp, Iso.hom_inv_id_app]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
      change (E.counitIso.hom.app F ≫ (𝟙 F ≫ E.counitIso.inv.app F)) ⊗ₘ
          (E.counitIso.hom.app G₂.unop ≫ (φ.unop ≫ E.counitIso.inv.app G₁.unop)) = _
      rw [h1, h2]
      exact id_tensorHom (E.functor.obj M) (E.functor.map (E.inverse.map φ.unop))
    dsimp only [eTen, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom]
    rw [Category.assoc, reassoc_of% h3]
    change (Functor.Monoidal.μIso E.functor M (E.inverse.obj G₂.unop)).inv ≫
        (E.functor.obj M ◁ E.functor.map (E.inverse.map φ.unop)) ≫
        Functor.LaxMonoidal.μ E.functor M (E.inverse.obj G₁.unop) =
      E.functor.map (M ◁ E.inverse.map φ.unop)
    rw [Functor.LaxMonoidal.μ_natural_right,
      show Functor.LaxMonoidal.μ E.functor M (E.inverse.obj G₂.unop) =
        (Functor.Monoidal.μIso E.functor M (E.inverse.obj G₂.unop)).hom from rfl,
      Iso.inv_hom_id_assoc]
  have hpre : E.fullyFaithfulFunctor.preimage
        ((eTen G₂.unop).inv ≫ uncurry (φ.unop ≫ f) ≫ eUnit.hom) =
      (M ◁ E.inverse.map φ.unop) ≫
        E.fullyFaithfulFunctor.preimage ((eTen G₁.unop).inv ≫ uncurry f ≫ eUnit.hom) := by
    apply E.fullyFaithfulFunctor.map_injective
    rw [E.fullyFaithfulFunctor.map_preimage, Functor.map_comp,
      E.fullyFaithfulFunctor.map_preimage, ← hTenNat, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, uncurry_natural_left, Category.assoc]
  change eqv G₂.unop (φ.unop ≫ f) = φ.unop ≫ eqv G₁.unop f
  simp only [eqv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    Functor.FullyFaithful.homEquiv_apply, Functor.FullyFaithful.homEquiv_symm_apply, Iso.app_inv]
  have hcounit : φ.unop ≫ E.counitIso.inv.app G₁.unop =
      E.counitIso.inv.app G₂.unop ≫ E.functor.map (E.inverse.map φ.unop) :=
    E.counitIso.inv.naturality φ.unop
  rw [reassoc_of% hcounit, ← E.functor.map_comp]; congr 1
  apply congrArg E.functor.map
  apply ModuleCat.hom_ext; ext n m
  have hunc₁ :
      ((ihom.adjunction F).homEquiv G₁.unop (𝟙_ (Spec R).Modules)).symm f = uncurry f := rfl
  have hunc₂ :
      ((ihom.adjunction F).homEquiv G₂.unop (𝟙_ (Spec R).Modules)).symm (φ.unop ≫ f) =
        uncurry (φ.unop ≫ f) := rfl
  change (E.fullyFaithfulFunctor.preimage
      (((eTen G₂.unop).inv ≫
        ((ihom.adjunction F).homEquiv G₂.unop (𝟙_ (Spec R).Modules)).symm (φ.unop ≫ f)) ≫
        eUnit.hom)).hom (m ⊗ₜ[R] n) =
    (E.fullyFaithfulFunctor.preimage
      ((eTen G₁.unop).inv ≫
        ((ihom.adjunction F).homEquiv G₁.unop (𝟙_ (Spec R).Modules)).symm f ≫
        eUnit.hom)).hom (m ⊗ₜ[R] (E.inverse.map φ.unop).hom n)
  rw [Category.assoc, hunc₁, hunc₂, hpre]
  exact congrArg (fun x ↦ (E.fullyFaithfulFunctor.preimage
    ((eTen G₁.unop).inv ≫ uncurry f ≫ eUnit.hom)).hom x)
    (ModuleCat.MonoidalCategory.whiskerLeft_apply M (E.inverse.map φ.unop) m n)

private lemma singleFunctor_injective_and_zero {C : Type*} [Category* C] [Abelian C]
    (M : C) [Injective M] :
    (∀ n : ℤ, Injective (((CochainComplex.singleFunctor C 0).obj M).X n)) ∧
      (∀ n : ℤ, n < 0 → IsZero (((CochainComplex.singleFunctor C 0).obj M).X n)) :=
  ⟨fun n ↦ by
    by_cases hn : n = 0
    · subst hn; exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).symm ‹_›
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn).injective,
   fun n _ ↦ HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n (by lia)⟩

/-- **Concrete `[Nontrivial]` Grothendieck duality witness on `Spec k`**: over any field `k`,
vector-space complex duality combined with `ModuleCat.{u} k ≌ (Spec (.of k)).Modules` equips
`Dᵇ_coh(Spec (.of k))` with an explicit involutive contravariant `ℤ`-shift-commuting triangulated
self-duality equivalence normalized at `𝒪_{Spec k}[0]` with finite injective dimension and
`Rℋom_{𝒪_{Spec k}}(-, 𝒪_{Spec k}[0])` compatibility. -/
noncomputable def DualizingEquiv.specField (k : Type u) [Field k]
    [HasDerivedCategory.{w} (Spec (CommRingCat.of k)).Modules] :
    DualizingEquiv (Spec (CommRingCat.of k))
      (derivedStructureSheafObj (Spec (CommRingCat.of k))) := by
  let A := ModuleCat.{u} k
  let : HasDerivedCategory A := HasDerivedCategory.standard A
  let D_mod := dualDerivedMod k
  let evalDer := evalDerivedMod k
  let DD_mod : DerivedCategory A ⥤ DerivedCategory A := opOp _ ⋙ D_mod.op ⋙ D_mod
  let E_ab := specFieldModulesEquiv k
  let E_der : DerivedCategory A ≌ DerivedCategory (Spec (CommRingCat.of k)).Modules :=
    E_ab.mapDerivedCategory
  let D_X := E_der.inverse.op ⋙ D_mod ⋙ E_der.functor
  let : D_X.CommShift ℤ := inferInstance
  have : D_X.IsTriangulated := inferInstance
  let P_A := DerivedCategory.cohomologicalBounded (ModuleCat.isFG k)
  let P_X := _root_.AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded
    (Spec (CommRingCat.of k))
  have hPA_of_PX (Y : DerivedCategory (Spec (CommRingCat.of k)).Modules) (hY : P_X Y) :
      P_A (E_der.inverse.obj Y) := by
    rw [show E_der.inverse = E_ab.inverse.mapDerivedCategory from E_ab.mapDerivedCategory_inverse]
    refine DerivedCategory.cohomologicalBounded_mapDerivedCategory E_ab.inverse (fun M hM ↦ ?_) hY
    have : M.IsFinitePresentation := hM
    have := Scheme.Modules.finitePresentation_moduleSpecΓ M
    exact (inferInstance : Module.Finite (CommRingCat.of k) (moduleSpecΓFunctor.obj M))
  have hPX_of_PA (Z : DerivedCategory A) (hZ : P_A Z) : P_X (E_der.functor.obj Z) := by
    rw [show E_der.functor = E_ab.functor.mapDerivedCategory from E_ab.mapDerivedCategory_functor]
    refine DerivedCategory.cohomologicalBounded_mapDerivedCategory E_ab.functor (fun V hV ↦ ?_) hZ
    have hfinR : Module.Finite (CommRingCat.of k) ((modCommRingCatOfEquiv k).functor.obj V) := hV
    have := Module.finitePresentation_of_finite (CommRingCat.of k)
      ((modCommRingCatOfEquiv k).functor.obj V)
    exact TauCeti.AlgebraicGeometry.isFinitePresentation_tilde
      ((modCommRingCatOfEquiv k).functor.obj V)
  let D_sub : (P_X.FullSubcategory)ᵒᵖ ⥤ P_X.FullSubcategory :=
    P_X.lift (P_X.ι.op ⋙ D_X)
      (fun Y ↦ hPX_of_PA _ (dualDerivedMod_mem_and_isIso_eval k _ (hPA_of_PX _ Y.unop.property)).1)
  let : D_sub.CommShift ℤ := inferInstance
  have : D_sub.IsTriangulated := inferInstance
  let F_sub : P_X.FullSubcategory ⥤ (P_X.FullSubcategory)ᵒᵖ := opOp _ ⋙ D_sub.op
  let : F_sub.CommShift ℤ := inferInstance
  have : D_sub.op.IsTriangulated := Pretriangulated.Opposite.functor_isTriangulated_op D_sub
  have : F_sub.IsTriangulated :=
    { map_distinguished := fun T hT ↦ Pretriangulated.isomorphic_distinguished _
        (D_sub.op.map_distinguished _ ((opOp _).map_distinguished T hT)) _
        ((Functor.mapTriangleCompIso (opOp _) D_sub.op).app T) }
  let η_sub : 𝟭 P_X.FullSubcategory ≅ F_sub ⋙ D_sub :=
    NatIso.ofComponents
      (fun Y ↦
        let Z := E_der.inverse.obj Y.obj
        let heval : Z ≅ DD_mod.obj Z :=
          @asIso _ _ _ _ (evalDer.app Z)
            (dualDerivedMod_mem_and_isIso_eval k Z (hPA_of_PX Y.obj Y.property)).2
        P_X.isoMk (E_der.counitIso.symm.app Y.obj ≪≫ E_der.functor.mapIso (heval ≪≫
          D_mod.mapIso (Iso.op (E_der.unitIso.app (D_mod.obj (op Z)))).symm)))
      (fun {Y₁ Y₂} f ↦ by
        apply P_X.hom_ext
        change f.hom ≫ (E_der.counitIso.inv.app Y₂.obj ≫ E_der.functor.map
              (evalDer.app (E_der.inverse.obj Y₂.obj) ≫ D_mod.map (E_der.unitIso.inv.app
                (D_mod.obj (op (E_der.inverse.obj Y₂.obj)))).op)) =
          (E_der.counitIso.inv.app Y₁.obj ≫ E_der.functor.map
              (evalDer.app (E_der.inverse.obj Y₁.obj) ≫ D_mod.map (E_der.unitIso.inv.app
                (D_mod.obj (op (E_der.inverse.obj Y₁.obj)))).op)) ≫
            E_der.functor.map (D_mod.map (E_der.inverse.map
              (E_der.functor.map (D_mod.map (E_der.inverse.map f.hom).op))).op)
        rw [reassoc_of% (E_der.counitIso.inv.naturality f.hom), Category.assoc]; congr 1
        rw [← E_der.functor.map_comp, ← E_der.functor.map_comp]; congr 1
        rw [reassoc_of% (evalDer.naturality (E_der.inverse.map f.hom))]
        dsimp only [DD_mod, Functor.comp_map, opOp_map, Functor.op_map]
        rw [Category.assoc]; congr 1
        rw [← D_mod.map_comp, ← D_mod.map_comp, ← op_comp, ← op_comp]; congr 2
        exact (E_der.unitIso.inv.naturality (D_mod.map (E_der.inverse.map f.hom).op)).symm)
  let E_sub : P_X.FullSubcategory ≌ (P_X.FullSubcategory)ᵒᵖ :=
    CategoryTheory.Equivalence.mk F_sub D_sub η_sub (NatIso.op η_sub)
  let hTrans {G₁ G₂ : P_X.FullSubcategory ⥤ (P_X.FullSubcategory)ᵒᵖ}
      (hG : G₁ = G₂) [G₂.CommShift ℤ] [G₂.IsTriangulated] :
      Σ' (cs : G₁.CommShift ℤ), @Functor.IsTriangulated _ _ _ _ _ _ G₁ cs _ _ _ _ _ _ _ _ := by
    subst hG; exact ⟨inferInstance, inferInstance⟩
  let ⟨hCS_E, hTr_E⟩ := hTrans (show E_sub.functor = F_sub from rfl)
  let eSingleDual (F : (Spec (CommRingCat.of k)).Modules) :
      D_X.obj (op ((DerivedCategory.singleFunctor (Spec (CommRingCat.of k)).Modules 0).obj F)) ≅
        (DerivedCategory.singleFunctor (Spec (CommRingCat.of k)).Modules 0).obj
          (E_ab.functor.obj (ModuleCat.of k (Module.Dual k (E_ab.inverse.obj F)))) :=
    let eInv := eqToIso (congrArg
      (fun G : DerivedCategory (Spec (CommRingCat.of k)).Modules ⥤ DerivedCategory A ↦ G.obj _)
      E_ab.mapDerivedCategory_inverse) ≪≫ (E_ab.inverse.mapDerivedCategorySingleFunctor 0).app F
    E_der.functor.mapIso
      (D_mod.mapIso (Iso.op eInv).symm ≪≫ dualDerivedModSingleIso k (E_ab.inverse.obj F)) ≪≫
      eqToIso (congrArg
        (fun G : DerivedCategory A ⥤ DerivedCategory (Spec (CommRingCat.of k)).Modules ↦ G.obj _)
        E_ab.mapDerivedCategory_functor) ≪≫
      (E_ab.functor.mapDerivedCategorySingleFunctor 0).app _
  let eUnitMod : E_ab.functor.obj (ModuleCat.of k k) ≅ 𝟙_ (Spec (CommRingCat.of k)).Modules :=
    AlgebraicGeometry.tildeSelf
  let eUnitDualMod : E_ab.functor.obj
      (ModuleCat.of k (Module.Dual k (E_ab.inverse.obj (𝟙_ (Spec (CommRingCat.of k)).Modules)))) ≅
      𝟙_ (Spec (CommRingCat.of k)).Modules :=
    E_ab.functor.mapIso (((((E_ab.inverse.mapIso eUnitMod.symm ≪≫
      E_ab.unitIso.symm.app (ModuleCat.of k k)).toLinearEquiv.dualMap.symm).trans
        (dualSelfLinearEquiv k)).toModuleIso)) ≪≫ eUnitMod
  let eUnitObj : ((E_sub.functor.obj
        (derivedStructureSheafObj (Spec (CommRingCat.of k)))).unop).obj ≅
      (derivedStructureSheafObj (Spec (CommRingCat.of k))).obj :=
    eSingleDual (𝟙_ (Spec (CommRingCat.of k)).Modules) ≪≫
      (DerivedCategory.singleFunctor (Spec (CommRingCat.of k)).Modules 0).mapIso eUnitDualMod
  have hInjUnit : Injective (𝟙_ (Spec (CommRingCat.of k)).Modules) := injective_unit_specField k
  have hFinInj : PaperLib.DerivedCategory.HasFiniteInjectiveDimension
      (derivedStructureSheafObj (Spec (CommRingCat.of k))).obj :=
    PaperLib.DerivedCategory.hasFiniteInjectiveDimension_single_of_injective
      (𝟙_ (Spec (CommRingCat.of k)).Modules) 0
  have hRhom : ∀ (I : CochainComplex (Spec (CommRingCat.of k)).Modules ℤ) (a : ℤ),
      (∀ n : ℤ, Injective (I.X n)) → (∀ n : ℤ, n < a → IsZero (I.X n)) →
      ((derivedStructureSheafObj (Spec (CommRingCat.of k))).obj ≅ DerivedCategory.Q.obj I) →
      ∀ (F : (Spec (CommRingCat.of k)).Modules) [F.IsFinitePresentation],
        Nonempty (((E_sub.functor.obj (derivedSingleObj (Spec (CommRingCat.of k)) F)).unop).obj ≅
          derivedIhomObj F I) := fun I a hInjI haI eI F _ ↦ by
    obtain ⟨hInj₀, ha₀⟩ := singleFunctor_injective_and_zero (𝟙_ (Spec (CommRingCat.of k)).Modules)
    obtain ⟨eRes⟩ := derivedIhomObj_iso_of_injective_resolutions F hInj₀ ha₀ hInjI haI
      (((DerivedCategory.singleFunctorIsoCompQ _ 0).symm.app _) ≪≫ eI)
    let _ : PreservesLimits (ihom F) := (ihom.adjunction F).rightAdjoint_preservesLimits
    let _ : (ihom F).Additive := (ihom F).additive_of_preserves_binary_products
    let eIhom₀ := (DerivedCategory.singleFunctorIsoCompQ _ 0).app
        ((ihom F).obj (𝟙_ (Spec (CommRingCat.of k)).Modules)) ≪≫
      DerivedCategory.Q.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (ihom F) (.up ℤ) 0).symm.app _)
    exact ⟨eSingleDual F ≪≫
      (DerivedCategory.singleFunctor (Spec (CommRingCat.of k)).Modules 0).mapIso
        (ihomUnitSpecFieldIso k F).symm ≪≫ eIhom₀ ≪≫ eRes⟩
  exact DualizingEquiv.mk E_sub hCS_E hTr_E (Iso.refl _) (P_X.isoMk eUnitObj) hFinInj hRhom

end SpecFieldWitness
end PaperLib.AlgebraicGeometry.Scheme.Modules

namespace PaperLib.DerivedCategory
section RingFieldWitness

/-- **Concrete `[Nontrivial]` ring-level Grothendieck duality witness on `k`**: over any field
`k`, lifting termwise `k`-linear dualization of cochain complexes on `ModuleCat.{u} (.of k)`
equips `Dᵇ_fg(k)` with an explicit `k`-linear involutive contravariant `ℤ`-shift-commuting
triangulated self-duality equivalence normalized at `k[0]` with finite injective dimension and
`RHom_k(-, k[0])` compatibility. -/
noncomputable def RingDualizingEquiv.field (k : Type u) [Field k]
    [HasDerivedCategory.{w} (ModuleCat.{u} (CommRingCat.of k))] :
    RingDualizingEquiv (CommRingCat.of k) (derivedRingObj (CommRingCat.of k)) := by
  let R := CommRingCat.of k
  let D_mod : (DerivedCategory (ModuleCat.{u} R))ᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} R) :=
    PaperLib.AlgebraicGeometry.Scheme.Modules.dualDerivedMod.{w} k
  let _ : D_mod.CommShift ℤ :=
    PaperLib.AlgebraicGeometry.Scheme.Modules.instCommShiftDualDerivedMod.{w} k
  have _ : D_mod.IsTriangulated :=
    PaperLib.AlgebraicGeometry.Scheme.Modules.instIsTriangulatedDualDerivedMod.{w} k
  let evalDer := PaperLib.AlgebraicGeometry.Scheme.Modules.evalDerivedMod.{w} k
  let P_R := derivedFiniteBounded R
  let _ : P_R.IsTriangulated := instIsTriangulatedDerivedFiniteBounded R
  let D_sub : (P_R.FullSubcategory)ᵒᵖ ⥤ P_R.FullSubcategory :=
    P_R.lift (P_R.ι.op ⋙ D_mod) (fun Y ↦
      (PaperLib.AlgebraicGeometry.Scheme.Modules.dualDerivedMod_mem_and_isIso_eval k _
        Y.unop.property).1)
  have _ : P_R.ι.op.IsTriangulated := Pretriangulated.Opposite.functor_isTriangulated_op P_R.ι
  let _ : (P_R.ι.op ⋙ D_mod).CommShift ℤ := inferInstance
  have _ : (P_R.ι.op ⋙ D_mod).IsTriangulated := inferInstance
  let _ : D_sub.CommShift ℤ := P_R.commShiftLift (P_R.ι.op ⋙ D_mod) _
  have _ : D_sub.IsTriangulated := P_R.isTriangulated_lift (P_R.ι.op ⋙ D_mod) _
  let F_sub : P_R.FullSubcategory ⥤ (P_R.FullSubcategory)ᵒᵖ := opOp _ ⋙ D_sub.op
  let : F_sub.CommShift ℤ := inferInstance
  have : D_sub.op.IsTriangulated := Pretriangulated.Opposite.functor_isTriangulated_op D_sub
  have : F_sub.IsTriangulated :=
    { map_distinguished := fun T hT ↦ Pretriangulated.isomorphic_distinguished _
        (D_sub.op.map_distinguished _ ((opOp _).map_distinguished T hT)) _
        ((Functor.mapTriangleCompIso (opOp _) D_sub.op).app T) }
  let η_sub : 𝟭 P_R.FullSubcategory ≅ F_sub ⋙ D_sub :=
    NatIso.ofComponents
      (fun Y ↦ P_R.isoMk (@asIso _ _ _ _ (evalDer.app Y.obj)
        (PaperLib.AlgebraicGeometry.Scheme.Modules.dualDerivedMod_mem_and_isIso_eval k _
          Y.property).2))
      (fun {Y₁ Y₂} f ↦ P_R.hom_ext (evalDer.naturality f.hom))
  let E_sub : P_R.FullSubcategory ≌ (P_R.FullSubcategory)ᵒᵖ :=
    CategoryTheory.Equivalence.mk F_sub D_sub η_sub (NatIso.op η_sub)
  let hTrans {G₁ G₂ : P_R.FullSubcategory ⥤ (P_R.FullSubcategory)ᵒᵖ}
      (hG : G₁ = G₂) [G₂.CommShift ℤ] [G₂.IsTriangulated] :
      Σ' (cs : G₁.CommShift ℤ), @Functor.IsTriangulated _ _ _ _ _ _ G₁ cs _ _ _ _ _ _ _ _ := by
    subst hG; exact ⟨inferInstance, inferInstance⟩
  let ⟨hCS_E, hTr_E⟩ := hTrans (show E_sub.functor = F_sub from rfl)
  have hMapSmul : ∀ {X Y : P_R.FullSubcategory} (r : R) (f : X ⟶ Y),
      ((E_sub.functor.map (ObjectProperty.homMk (r • f.hom) : X ⟶ Y)).unop).hom =
        r • ((E_sub.functor.map f).unop).hom := fun r f ↦ by
    change D_mod.map (r • f.hom).op = r • D_mod.map f.hom.op
    rw [Linear.op_smul, Functor.map_smul]
  let eUnitObj : ((E_sub.functor.obj (derivedRingObj R)).unop).obj ≅ (derivedRingObj R).obj :=
    PaperLib.AlgebraicGeometry.Scheme.Modules.dualDerivedModSingleIso k (ModuleCat.of k k) ≪≫
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso
        (PaperLib.AlgebraicGeometry.Scheme.Modules.dualSelfLinearEquiv k).toModuleIso
  have _ : Module.Injective R k := Module.injective_of_isSemisimpleRing (R := k) k
  have _ : Injective (ModuleCat.of R R) := Module.injective_object_of_injective_module R k
  exact RingDualizingEquiv.mk E_sub hCS_E hTr_E hMapSmul (Iso.refl _) (P_R.isoMk eUnitObj)
    (hasFiniteInjectiveDimension_single_of_injective (ModuleCat.of R R) 0)
    fun I a hInjI haI eI M _ ↦ by
      obtain ⟨hInj₀, ha₀⟩ :=
        PaperLib.AlgebraicGeometry.Scheme.Modules.singleFunctor_injective_and_zero
          (ModuleCat.of R R)
      obtain ⟨eRes⟩ := derivedRHomObj_iso_of_injective_resolutions M hInj₀ ha₀ hInjI haI
        (((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).symm.app _) ≪≫ eI)
      have _ : (moduleHomFunctor M).Additive := instAdditiveModuleHomFunctor M
      let eRhom₀ := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app
          (ModuleCat.of R (Module.Dual R M)) ≪≫
        DerivedCategory.Q.mapIso
          ((HomologicalComplex.singleMapHomologicalComplex (moduleHomFunctor M) (.up ℤ)
            0).symm.app (ModuleCat.of R R))
      exact ⟨PaperLib.AlgebraicGeometry.Scheme.Modules.dualDerivedModSingleIso k M ≪≫
        eRhom₀ ≪≫ eRes⟩

end RingFieldWitness
end PaperLib.DerivedCategory
