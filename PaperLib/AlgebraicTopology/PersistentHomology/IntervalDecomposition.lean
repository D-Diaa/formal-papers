module

public import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Arbitrary-Index Interval Decomposition Uniqueness and Exact 1-Interval Interleaving

This module develops three foundational components of persistence decomposition and metric theory:

1. **Unified half-open and unbounded real intervals (`Set.IocTop`)**: the family
   `Set.IocTop a b = {t : ℝ | a < t ∧ (t : WithTop ℝ) ≤ b}` unifying finite half-open intervals
   `Set.Ioc a b` (`b : ℝ`) and unbounded rays `Set.Ioi a` (`b = ⊤`), together with order-convexity
   (`Set.ordConnected_IocTop`), nonemptiness (`Set.nonempty_IocTop_iff`), and poset connectivity
   (`Set.isPosetConnected_IocTop`).
2. **Azumaya–Krull–Remak–Schmidt uniqueness for arbitrary coproducts of interval modules**: over
   any preordered set `P` and any (possibly noncommutative) local ring `R`, any isomorphism
   between arbitrary coproducts `∐ l : L, intervalModule R (J l)` and
   `∐ m : M, intervalModule R (K m)` of poset-connected interval persistence modules induces a
   bijection `σ : L ≃ M` satisfying `∀ l, J l = K (σ l)`
   (`CategoryTheory.exists_equiv_of_directSum_intervalModule_iso`), proved via the Jacobson
   radical of `Hom(R_I, -)`, the residue division ring `R ⧸ nonunits(R)`, and invariance of
   `Module.Basis` cardinality (`Module.Basis.indexEquiv`).
3. **Exact single-parameter interleaving distances on 1-interval modules**: over any nontrivial
   ring `F`, exact formulas for `CategoryTheory.realInterleavingDist` between bounded half-open
   interval modules `Set.Ioc a b`, unbounded rays `Set.Ioi a`, and the zero diagram `0`:
   - `d_I(F_{(a, b]}, 0) = (b - a) / 2`
     (`CategoryTheory.realInterleavingDist_intervalModule_Ioc_zero`),
   - `d_I(F_{(a, ∞)}, F_{(c, ∞)}) = |a - c|`
     (`CategoryTheory.realInterleavingDist_intervalModule_Ioi`),
   - `d_I(F_{(a, ∞)}, F_{(c, d]}) = ∞`
     (`CategoryTheory.realInterleavingDist_intervalModule_Ioi_Ioc`),
   - `d_I(F_{(a, b]}, F_{(c, d]}) = min (max ((b - a) / 2) ((d - c) / 2)) (max |a - c| |b - d|)`
     (`CategoryTheory.realInterleavingDist_intervalModule_Ioc`).

## Main declarations

- `Set.IocTop`, `Set.IocTop_def`, `Set.mem_IocTop_iff`, `Set.IocTop_coe`, `Set.IocTop_top`,
  `Set.ordConnected_IocTop`, `Set.nonempty_IocTop_iff`, `Set.IocTop_eq_empty_iff`,
  `Set.isPosetConnected_of_nonempty_linearOrder`, `Set.isPosetConnected_IocTop`,
  `Set.isPosetConnected_IocTop_iff`: unified half-open/unbounded real intervals and connectivity.
- `CategoryTheory.intervalModuleCongr`, `CategoryTheory.eq_of_intervalModule_iso`,
  `CategoryTheory.intervalModule_iso_iff`, `CategoryTheory.indecomposable_intervalModule_IocTop`:
  interval-support rigidity under isomorphism and indecomposability on `Set.IocTop`.
- `CategoryTheory.exists_equiv_of_directSum_intervalModule_iso`,
  `CategoryTheory.exists_equiv_of_directSum_intervalModule_iso_of_divisionRing`: arbitrary-index
  Azumaya–Krull–Remak–Schmidt uniqueness for interval decompositions over local/division rings.
- `CategoryTheory.realInterleavingDist_intervalModule_Ioc_zero`,
  `CategoryTheory.realInterleavingDist_intervalModule_Ioi_zero`,
  `CategoryTheory.realInterleavingDist_intervalModule_Ioi`,
  `CategoryTheory.realInterleavingDist_intervalModule_Ioi_Ioc`,
  `CategoryTheory.realInterleavingDist_intervalModule_Ioc_Ioi`,
  `CategoryTheory.realInterleavingDist_intervalModule_Ioc`:
  exact 1-interval interleaving distances.
-/

@[expose] public section

namespace Set

open PaperLib.Set

section IocTop

/-- The unified half-open or unbounded real interval
`(a, b] := {t : ℝ | a < t ∧ (t : WithTop ℝ) ≤ b}`, recovering `Set.Ioc a r` when
`b = (r : WithTop ℝ)` and `Set.Ioi a` when `b = ⊤`. -/
def IocTop (a : ℝ) (b : WithTop ℝ) : Set ℝ :=
  {t : ℝ | a < t ∧ (t : WithTop ℝ) ≤ b}

/-- Definitional unfolding of `Set.IocTop`. -/
lemma IocTop_def (a : ℝ) (b : WithTop ℝ) :
    IocTop a b = {t : ℝ | a < t ∧ (t : WithTop ℝ) ≤ b} := rfl

/-- Membership characterization for `Set.IocTop`. -/
@[simp, grind =]
lemma mem_IocTop_iff {a : ℝ} {b : WithTop ℝ} {t : ℝ} :
    t ∈ IocTop a b ↔ a < t ∧ (t : WithTop ℝ) ≤ b := Iff.rfl

/-- At a finite upper endpoint `(b : WithTop ℝ)`, `Set.IocTop a (b : WithTop ℝ)` equals
`Set.Ioc a b`. -/
@[simp]
lemma IocTop_coe (a b : ℝ) : IocTop a (b : WithTop ℝ) = Set.Ioc a b := by
  ext t
  simp [WithTop.coe_le_coe]

/-- At `⊤`, `Set.IocTop a ⊤` equals the open ray `Set.Ioi a`. -/
@[simp]
lemma IocTop_top (a : ℝ) : IocTop a ⊤ = Set.Ioi a := by
  ext t
  simp

/-- Every `Set.IocTop a b` is order-convex in `ℝ`. -/
instance ordConnected_IocTop (a : ℝ) (b : WithTop ℝ) : (IocTop a b).OrdConnected where
  out' _ hx _ hy _ hz := ⟨hx.1.trans_le hz.1, (WithTop.coe_le_coe.mpr hz.2).trans hy.2⟩

/-- `Set.IocTop a b` is nonempty if and only if `(a : WithTop ℝ) < b`. -/
theorem nonempty_IocTop_iff {a : ℝ} {b : WithTop ℝ} :
    (IocTop a b).Nonempty ↔ (a : WithTop ℝ) < b := by
  cases b with
  | top =>
    simp [WithTop.coe_lt_top]
  | coe r =>
    simp [WithTop.coe_lt_coe]

/-- `Set.IocTop a b` is empty if and only if `b ≤ (a : WithTop ℝ)`. -/
theorem IocTop_eq_empty_iff {a : ℝ} {b : WithTop ℝ} :
    IocTop a b = ∅ ↔ b ≤ (a : WithTop ℝ) := by
  rw [← not_nonempty_iff_eq_empty, nonempty_IocTop_iff, not_lt]

/-- Any nonempty subset of a linearly ordered set is poset-connected. -/
theorem isPosetConnected_of_nonempty_linearOrder {P : Type*} [LinearOrder P] {I : Set P}
    (hI : I.Nonempty) : IsPosetConnected I := by
  rw [isPosetConnected_iff]
  refine ⟨hI, fun x hx y hy ↦ ?_⟩
  let r : I → I → Prop := fun a b ↦ (a : P) ≤ b
  rcases le_total x y with hxy | hyx
  · exact Relation.EqvGen.rel (r := r) ⟨x, hx⟩ ⟨y, hy⟩ hxy
  · exact Relation.EqvGen.symm (r := r) _ _ (Relation.EqvGen.rel (r := r) ⟨y, hy⟩ ⟨x, hx⟩ hyx)

/-- Whenever `(a : WithTop ℝ) < b`, `Set.IocTop a b` is poset-connected in `ℝ`. -/
theorem isPosetConnected_IocTop {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b) :
    IsPosetConnected (IocTop a b) :=
  isPosetConnected_of_nonempty_linearOrder (nonempty_IocTop_iff.mpr hab)

/-- `Set.IocTop a b` is poset-connected if and only if `(a : WithTop ℝ) < b`. -/
theorem isPosetConnected_IocTop_iff {a : ℝ} {b : WithTop ℝ} :
    IsPosetConnected (IocTop a b) ↔ (a : WithTop ℝ) < b :=
  ⟨fun h ↦ nonempty_IocTop_iff.mp h.nonempty, isPosetConnected_IocTop⟩

end IocTop

end Set

universe v u w₁ w₂

namespace CategoryTheory

open Limits PaperLib.CategoryTheory PaperLib.Set
open scoped NNReal ENNReal ZeroObject

section IntervalRigidity

/-- Canonical natural isomorphism `intervalModule R I₁ ≅ intervalModule R I₂` induced by an
equality of order-convex subsets `I₁ = I₂`. -/
noncomputable def intervalModuleCongr {P : Type v} [Preorder P] (R : Type u) [Ring R]
    {I₁ I₂ : Set P} [I₁.OrdConnected] [I₂.OrdConnected] (h : I₁ = I₂) :
    intervalModule R I₁ ≅ intervalModule R I₂ :=
  NatIso.ofComponents
    (fun p ↦
      { hom := ModuleCat.ofHom
          { toFun := fun g ⟨hp₂⟩ ↦ g ⟨h ▸ hp₂⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        inv := ModuleCat.ofHom
          { toFun := fun g ⟨hp₁⟩ ↦ g ⟨h.symm ▸ hp₁⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := by
          refine ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
        inv_hom_id := by
          refine ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ rfl })
    fun {p q} f ↦ by
      classical
      refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hq₂⟩ ↦ ?_
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
      by_cases hp₁ : p ∈ I₁
      · have hp₂ : p ∈ I₂ := h ▸ hp₁
        change ((intervalModule R I₁).map f g) ⟨h ▸ hq₂⟩ =
          ((intervalModule R I₂).map f _) ⟨hq₂⟩
        rw [intervalModule_map_apply_of_mem R f hp₁ ⟨h ▸ hq₂⟩ g,
          intervalModule_map_apply_of_mem R f hp₂ ⟨hq₂⟩ _]
        rfl
      · have hp₂ : p ∉ I₂ := h ▸ hp₁
        have hm₁ := intervalModule_map_eq_zero_of_notMem_left R f hp₁
        have hm₂ := intervalModule_map_eq_zero_of_notMem_left R f hp₂
        change ((intervalModule R I₁).map f g) ⟨h ▸ hq₂⟩ =
          ((intervalModule R I₂).map f _) ⟨hq₂⟩
        rw [hm₁, hm₂]
        rfl

/-- Over any nontrivial ring `R`, isomorphic interval persistence modules have identical support
subsets. -/
theorem eq_of_intervalModule_iso {P : Type v} [Preorder P] {R : Type u} [Ring R] [Nontrivial R]
    {I₁ I₂ : Set P} [I₁.OrdConnected] [I₂.OrdConnected]
    (e : intervalModule R I₁ ≅ intervalModule R I₂) : I₁ = I₂ := by
  have hsub : ∀ {A B : Set P} [A.OrdConnected] [B.OrdConnected],
      (intervalModule R A ≅ intervalModule R B) → A ⊆ B := by
    intro A B _ _ eAB p hpA
    by_contra hpB
    have hzA : IsZero ((intervalModule R A).obj p) :=
      (isZero_intervalModule_obj_of_notMem R hpB).of_iso (eAB.app p)
    have hid := (IsZero.iff_id_eq_zero _).mp
      (hzA.of_iso (intervalModuleObjIso R hpA).symm)
    exact one_ne_zero (α := R) congr(($hid).hom (1 : R))
  exact Set.Subset.antisymm (hsub e) (hsub e.symm)

/-- Over any nontrivial ring `R`, two interval persistence modules are naturally isomorphic if and
only if their support intervals are equal. -/
theorem intervalModule_iso_iff {P : Type v} [Preorder P] (R : Type u) [Ring R] [Nontrivial R]
    (I₁ I₂ : Set P) [I₁.OrdConnected] [I₂.OrdConnected] :
    Nonempty (intervalModule R I₁ ≅ intervalModule R I₂) ↔ I₁ = I₂ :=
  ⟨fun ⟨e⟩ ↦ eq_of_intervalModule_iso e, fun h ↦ ⟨intervalModuleCongr R h⟩⟩

/-- Over any local ring `R`, the 1-parameter interval module supported on `Set.IocTop a b` is
indecomposable whenever `(a : WithTop ℝ) < b`. -/
theorem indecomposable_intervalModule_IocTop (R : Type u) [Ring R] [IsLocalRing R]
    {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b) :
    Indecomposable (intervalModule R (Set.IocTop a b)) :=
  Indecomposable.intervalModule_of_isPosetConnected R (Set.isPosetConnected_IocTop hab)

end IntervalRigidity

section AzumayaIntervalUniqueness

/-! ### Azumaya–Krull–Remak–Schmidt Uniqueness for Interval Coproducts -/

private def nonunitsIdeal (R : Type u) [Ring R] [IsLocalRing R] : Ideal R where
  carrier := nonunits R
  zero_mem' := zero_mem_nonunits.mpr zero_ne_one
  add_mem' := IsLocalRing.nonunits_add
  smul_mem' r x hx := by
    rintro ⟨u, hu⟩
    have hinv : (↑u⁻¹ * r) * x = 1 := by
      rw [mul_assoc, ← show (u : R) = r * x from hu, Units.inv_mul]
    have hmul : x * (↑u⁻¹ * r) = 1 := mul_eq_one_symm hinv
    exact hx ⟨⟨x, ↑u⁻¹ * r, hmul, hinv⟩, rfl⟩

private lemma mem_nonunitsIdeal_iff {R : Type u} [Ring R] [IsLocalRing R] {x : R} :
    x ∈ nonunitsIdeal R ↔ ¬ IsUnit x := Iff.rfl

private instance instIsTwoSidedNonunitsIdeal (R : Type u) [Ring R] [IsLocalRing R] :
    (nonunitsIdeal R).IsTwoSided where
  mul_mem_of_left {x} b hx := by
    rintro ⟨u, hu⟩
    have hinv : x * (b * ↑u⁻¹) = 1 := by
      rw [← mul_assoc, ← hu, Units.mul_inv]
    have hmul : (b * ↑u⁻¹) * x = 1 := mul_eq_one_symm hinv
    exact hx ⟨⟨x, b * ↑u⁻¹, hinv, hmul⟩, rfl⟩

private instance instIsMaximalNonunitsIdeal (R : Type u) [Ring R] [IsLocalRing R] :
    (nonunitsIdeal R).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ h1 isUnit_one, fun J x _ hx hxJ ↦ ?_⟩
  rw [mem_nonunitsIdeal_iff, not_not] at hx
  exact Submodule.eq_top_iff'.mp (Ideal.eq_top_of_isUnit_mem J hxJ hx) 1

private structure IntervalHom {P : Type v} [Preorder P] (R : Type u) [Ring R]
    (I : Set P) [I.OrdConnected] (X : P ⥤ ModuleCat.{u} R) where
  hom : intervalModule R I ⟶ X

@[ext]
private lemma IntervalHom.ext {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {I : Set P} [I.OrdConnected] {X : P ⥤ ModuleCat.{u} R}
    {x y : IntervalHom R I X} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; simp_all

private noncomputable instance instAddCommGroupIntervalHom {P : Type v} [Preorder P]
    (R : Type u) [Ring R] (I : Set P) [I.OrdConnected] (X : P ⥤ ModuleCat.{u} R) :
    AddCommGroup (IntervalHom R I X) where
  add x y := ⟨x.hom + y.hom⟩
  zero := ⟨0⟩
  neg x := ⟨-x.hom⟩
  sub x y := ⟨x.hom - y.hom⟩
  add_assoc _ _ _ := IntervalHom.ext (add_assoc _ _ _)
  zero_add _ := IntervalHom.ext (zero_add _)
  add_zero _ := IntervalHom.ext (add_zero _)
  neg_add_cancel _ := IntervalHom.ext (neg_add_cancel _)
  add_comm _ _ := IntervalHom.ext (add_comm _ _)
  sub_eq_add_neg _ _ := IntervalHom.ext (sub_eq_add_neg _ _)
  nsmul n x := ⟨n • x.hom⟩
  nsmul_zero _ := IntervalHom.ext (zero_nsmul _)
  nsmul_succ _ _ := IntervalHom.ext (succ_nsmul _ _)
  zsmul z x := ⟨z • x.hom⟩
  zsmul_zero' _ := IntervalHom.ext (zero_zsmul _)
  zsmul_succ' n x := IntervalHom.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.hom = (n : ℤ) • x.hom + x.hom
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := IntervalHom.ext (by
    change (Int.negSucc n) • x.hom = -((n.succ : ℤ) • x.hom)
    rw [Int.negSucc_eq, ← Nat.cast_succ, neg_zsmul])

@[simp]
private lemma IntervalHom.add_hom {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {I : Set P} [I.OrdConnected] {X : P ⥤ ModuleCat.{u} R} (x y : IntervalHom R I X) :
    (x + y).hom = x.hom + y.hom := rfl

@[simp]
private lemma IntervalHom.zero_hom {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {I : Set P} [I.OrdConnected] {X : P ⥤ ModuleCat.{u} R} :
    (0 : IntervalHom R I X).hom = 0 := rfl

@[simp]
private lemma IntervalHom.sub_hom {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {I : Set P} [I.OrdConnected] {X : P ⥤ ModuleCat.{u} R} (x y : IntervalHom R I X) :
    (x - y).hom = x.hom - y.hom := rfl

private noncomputable def rightScalarEnd {P : Type v} [Preorder P] (R : Type u) [Ring R]
    (I : Set P) [I.OrdConnected] (c : R) : intervalModule R I ⟶ intervalModule R I :=
  (intervalModuleEndFromOpposite R I (MulOpposite.op c)).asHom

private lemma rightScalarEnd_one {P : Type v} [Preorder P] (R : Type u) [Ring R]
    (I : Set P) [I.OrdConnected] : rightScalarEnd R I (1 : R) = 𝟙 (intervalModule R I) := by
  dsimp only [rightScalarEnd]; rw [MulOpposite.op_one, map_one]; rfl

private lemma rightScalarEnd_zero {P : Type v} [Preorder P] (R : Type u) [Ring R]
    (I : Set P) [I.OrdConnected] : rightScalarEnd R I (0 : R) = 0 := by
  dsimp only [rightScalarEnd]; rw [MulOpposite.op_zero, map_zero]; rfl

private lemma rightScalarEnd_add {P : Type v} [Preorder P] (R : Type u) [Ring R]
    (I : Set P) [I.OrdConnected] (a b : R) :
    rightScalarEnd R I (a + b) = rightScalarEnd R I a + rightScalarEnd R I b := by
  dsimp only [rightScalarEnd]; rw [MulOpposite.op_add, map_add]; rfl

private lemma rightScalarEnd_mul {P : Type v} [Preorder P] (R : Type u) [Ring R]
    (I : Set P) [I.OrdConnected] (a b : R) :
    rightScalarEnd R I (a * b) = rightScalarEnd R I a ≫ rightScalarEnd R I b := by
  dsimp only [rightScalarEnd]; rw [MulOpposite.op_mul, map_mul]; rfl

private noncomputable instance instModuleIntervalHom {P : Type v} [Preorder P]
    (R : Type u) [Ring R] (I : Set P) [I.OrdConnected] (X : P ⥤ ModuleCat.{u} R) :
    Module R (IntervalHom R I X) where
  smul c x := ⟨rightScalarEnd R I c ≫ x.hom⟩
  one_smul x := IntervalHom.ext (by
    change rightScalarEnd R I 1 ≫ x.hom = x.hom; rw [rightScalarEnd_one, Category.id_comp])
  mul_smul a b x := IntervalHom.ext (by
    change rightScalarEnd R I (a * b) ≫ x.hom =
      rightScalarEnd R I a ≫ rightScalarEnd R I b ≫ x.hom
    rw [rightScalarEnd_mul, Category.assoc])
  smul_zero c := IntervalHom.ext (Limits.comp_zero)
  smul_add c x y := IntervalHom.ext (by
    change rightScalarEnd R I c ≫ (x.hom + y.hom) =
      rightScalarEnd R I c ≫ x.hom + rightScalarEnd R I c ≫ y.hom
    rw [Preadditive.comp_add])
  add_smul a b x := IntervalHom.ext (by
    change rightScalarEnd R I (a + b) ≫ x.hom =
      rightScalarEnd R I a ≫ x.hom + rightScalarEnd R I b ≫ x.hom
    rw [rightScalarEnd_add, Preadditive.add_comp])
  zero_smul x := IntervalHom.ext (by
    change rightScalarEnd R I 0 ≫ x.hom = 0; rw [rightScalarEnd_zero, Limits.zero_comp])

@[simp]
private lemma IntervalHom.smul_hom {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {I : Set P} [I.OrdConnected] {X : P ⥤ ModuleCat.{u} R} (c : R) (x : IntervalHom R I X) :
    (c • x).hom = rightScalarEnd R I c ≫ x.hom := rfl

private lemma isIso_iff_isUnit_end {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {I : Set P} [I.OrdConnected] (η : intervalModule R I ⟶ intervalModule R I) :
    IsIso η ↔ IsUnit (End.of η) := by
  constructor
  · intro _
    exact ⟨⟨End.of η, End.of (inv η), End.ext (IsIso.inv_hom_id η),
      End.ext (IsIso.hom_inv_id η)⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have h1 : (u⁻¹ : (End (intervalModule R I))ˣ).val.asHom ≫ η = 𝟙 _ :=
      congrArg End.asHom (show End.of η * (u⁻¹ : (End (intervalModule R I))ˣ).val = 1 by
        rw [← hu, Units.mul_inv])
    have h2 : η ≫ (u⁻¹ : (End (intervalModule R I))ˣ).val.asHom = 𝟙 _ :=
      congrArg End.asHom (show (u⁻¹ : (End (intervalModule R I))ˣ).val * End.of η = 1 by
        rw [← hu, Units.inv_mul])
    exact ⟨⟨_, h2, h1⟩⟩

private lemma exists_rightScalarEnd_eq {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I)
    (η : intervalModule R I ⟶ intervalModule R I) :
    ∃ c : R, rightScalarEnd R I c = η := by
  let c := (intervalModuleEndRingEquiv R hI (End.of η)).unop
  refine ⟨c, ?_⟩
  dsimp only [rightScalarEnd]
  have hop : MulOpposite.op c = intervalModuleEndRingEquiv R hI (End.of η) := rfl
  rw [hop, ← intervalModuleEndRingEquiv_symm_apply R hI, RingEquiv.symm_apply_apply]

private lemma rightScalarEnd_isIso_iff {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I) (c : R) :
    IsIso (rightScalarEnd R I c) ↔ IsUnit c := by
  rw [isIso_iff_isUnit_end]
  constructor
  · intro hu
    have hmap : IsUnit (intervalModuleEndRingEquiv R hI (End.of (rightScalarEnd R I c))) :=
      hu.map (intervalModuleEndRingEquiv R hI).toMonoidHom
    have heq : intervalModuleEndRingEquiv R hI (End.of (rightScalarEnd R I c)) =
        MulOpposite.op c := by
      have hsymm : End.of (rightScalarEnd R I c) =
          (intervalModuleEndRingEquiv R hI).symm (MulOpposite.op c) := by
        rw [intervalModuleEndRingEquiv_symm_apply]
        rfl
      rw [hsymm, RingEquiv.apply_symm_apply]
    rw [heq] at hmap
    rcases hmap with ⟨u, hu'⟩
    have h1 : (↑u⁻¹ : Rᵐᵒᵖ).unop * c = 1 := by
      rw [← MulOpposite.unop_op c, ← MulOpposite.unop_mul, ← hu', Units.mul_inv,
        MulOpposite.unop_one]
    have h2 : c * (↑u⁻¹ : Rᵐᵒᵖ).unop = 1 := by
      rw [← MulOpposite.unop_op c, ← MulOpposite.unop_mul, ← hu', Units.inv_mul,
        MulOpposite.unop_one]
    exact ⟨⟨c, (↑u⁻¹ : Rᵐᵒᵖ).unop, h2, h1⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have hop : IsUnit (MulOpposite.op c) :=
      ⟨⟨MulOpposite.op c, MulOpposite.op (↑u⁻¹ : R),
        by rw [← MulOpposite.op_mul, ← hu, Units.inv_mul, MulOpposite.op_one],
        by rw [← MulOpposite.op_mul, ← hu, Units.mul_inv, MulOpposite.op_one]⟩, rfl⟩
    exact hop.map (intervalModuleEndFromOpposite R I).toMonoidHom

private lemma isIso_comp_right {P : Type v} [Preorder P] {R : Type u} [Ring R] [IsLocalRing R]
    {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I)
    {a b : intervalModule R I ⟶ intervalModule R I} (hab : IsIso (a ≫ b)) :
    IsIso a ∧ IsIso b := by
  obtain ⟨ca, rfl⟩ := exists_rightScalarEnd_eq hI a
  obtain ⟨cb, rfl⟩ := exists_rightScalarEnd_eq hI b
  rw [← rightScalarEnd_mul] at hab
  have hu : IsUnit (ca * cb) := (rightScalarEnd_isIso_iff hI (ca * cb)).mp hab
  have hca : IsUnit ca := isUnit_of_mul_isUnit_left hu
  have hcb : IsUnit cb := isUnit_of_mul_isUnit_right hu
  exact ⟨(rightScalarEnd_isIso_iff hI ca).mpr hca, (rightScalarEnd_isIso_iff hI cb).mpr hcb⟩

private noncomputable def radSubmodule {P : Type v} [Preorder P] (R : Type u) [Ring R]
    [IsLocalRing R] {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I)
    (X : P ⥤ ModuleCat.{u} R) :
    Submodule R (IntervalHom R I X) where
  carrier := {x | ∀ g : X ⟶ intervalModule R I, ¬ IsIso (x.hom ≫ g)}
  zero_mem' g hg := by
    rw [IntervalHom.zero_hom, Limits.zero_comp] at hg
    have hz : IsZero (intervalModule R I) := by
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 (intervalModule R I)
        _ = (0 : intervalModule R I ⟶ intervalModule R I) ≫ inv (0 : _ ⟶ _) :=
            (IsIso.hom_inv_id _).symm
        _ = 0 := Limits.zero_comp
    exact hI.nonempty.ne_empty ((isZero_intervalModule_iff R I).mp hz)
  add_mem' {x y} hx hy g hxy := by
    rw [IntervalHom.add_hom, Preadditive.add_comp] at hxy
    have hloc := isLocalRing_end_intervalModule R hI
    have hu : IsUnit (End.of (x.hom ≫ g) + End.of (y.hom ≫ g)) :=
      (isIso_iff_isUnit_end _).mp hxy
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h1 | h2
    · exact hx g ((isIso_iff_isUnit_end _).mpr h1)
    · exact hy g ((isIso_iff_isUnit_end _).mpr h2)
  smul_mem' c {x} hx g hcx := by
    rw [IntervalHom.smul_hom, Category.assoc] at hcx
    exact hx g (isIso_comp_right hI hcx).2

private lemma mem_radSubmodule_iff {P : Type v} [Preorder P] {R : Type u} [Ring R] [IsLocalRing R]
    {I : Set P} [I.OrdConnected] {hI : IsPosetConnected I} {X : P ⥤ ModuleCat.{u} R}
    {x : IntervalHom R I X} :
    x ∈ radSubmodule R hI X ↔ ∀ g : X ⟶ intervalModule R I, ¬ IsIso (x.hom ≫ g) := Iff.rfl

private lemma smul_mem_radSubmodule_of_mem_nonunits {P : Type v} [Preorder P] {R : Type u}
    [Ring R] [IsLocalRing R] {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I)
    {X : P ⥤ ModuleCat.{u} R} {c : R} (hc : c ∈ nonunitsIdeal R) (x : IntervalHom R I X) :
    c • x ∈ radSubmodule R hI X := by
  intro g hcg
  rw [IntervalHom.smul_hom, Category.assoc] at hcg
  exact hc ((rightScalarEnd_isIso_iff hI c).mp (isIso_comp_right hI hcg).1)

private lemma mem_radSubmodule_of_app_gen_eq_zero {P : Type v} [Preorder P] {R : Type u} [Ring R]
    [IsLocalRing R] {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I)
    {X : P ⥤ ModuleCat.{u} R} {p₀ : P} (hp₀ : p₀ ∈ I) (x : IntervalHom R I X)
    (hx : x.hom.app p₀ ((intervalModuleObjLinearEquiv R hp₀).symm 1) = 0) :
    x ∈ radSubmodule R hI X := by
  intro g hg
  have hsc : intervalModuleEndScalar R hp₀ (End.of (x.hom ≫ g)) = 0 := by
    rw [intervalModuleEndScalar_def]
    change intervalModuleObjLinearEquiv R hp₀ (g.app p₀ (x.hom.app p₀ _)) = 0
    rw [hx, map_zero, map_zero]
  have heq := intervalModuleEndRingEquiv_apply_of_mem R hI (End.of (x.hom ≫ g)) hp₀
  rw [hsc, MulOpposite.op_zero] at heq
  have hu : IsUnit (End.of (x.hom ≫ g)) := (isIso_iff_isUnit_end _).mp hg
  have h0 : IsUnit (0 : Rᵐᵒᵖ) := heq ▸ hu.map (intervalModuleEndRingEquiv R hI).toMonoidHom
  exact not_isUnit_zero h0

private noncomputable def intervalHomPostcomp {P : Type v} [Preorder P] (R : Type u) [Ring R]
    {I : Set P} [I.OrdConnected] {X Y : P ⥤ ModuleCat.{u} R} (α : X ⟶ Y) :
    IntervalHom R I X →ₗ[R] IntervalHom R I Y where
  toFun x := ⟨x.hom ≫ α⟩
  map_add' x y := IntervalHom.ext (by
    rw [IntervalHom.add_hom, IntervalHom.add_hom, Preadditive.add_comp])
  map_smul' c x := IntervalHom.ext (by
    change (rightScalarEnd R I c ≫ x.hom) ≫ α = rightScalarEnd R I c ≫ (x.hom ≫ α)
    rw [Category.assoc])

private noncomputable def radQuotLinearEquivOfIso {P : Type v} [Preorder P] (R : Type u) [Ring R]
    [IsLocalRing R] {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I)
    {X Y : P ⥤ ModuleCat.{u} R} (e : X ≅ Y) :
    (IntervalHom R I X ⧸ radSubmodule R hI X) ≃ₗ[R]
      (IntervalHom R I Y ⧸ radSubmodule R hI Y) := by
  refine LinearEquiv.ofLinearMap
    (Submodule.mapQ (radSubmodule R hI X) (radSubmodule R hI Y) (intervalHomPostcomp R e.hom)
      fun x hx g hg ↦ hx (e.hom ≫ g) (by
        change IsIso ((x.hom ≫ e.hom) ≫ g) at hg
        rwa [Category.assoc] at hg))
    (Submodule.mapQ (radSubmodule R hI Y) (radSubmodule R hI X) (intervalHomPostcomp R e.inv)
      fun y hy g hg ↦ hy (e.inv ≫ g) (by
        change IsIso ((y.hom ≫ e.inv) ≫ g) at hg
        rwa [Category.assoc] at hg))
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H y =>
        change Submodule.Quotient.mk ⟨(y.hom ≫ e.inv) ≫ e.hom⟩ = Submodule.Quotient.mk y
        rw [Category.assoc, e.inv_hom_id, Category.comp_id])
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        change Submodule.Quotient.mk ⟨(x.hom ≫ e.hom) ≫ e.inv⟩ = Submodule.Quotient.mk x
        rw [Category.assoc, e.hom_inv_id, Category.comp_id])

private lemma isTorsionBySet_radQuot {P : Type v} [Preorder P] (R : Type u) [Ring R]
    [IsLocalRing R] {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I)
    (X : P ⥤ ModuleCat.{u} R) :
    Module.IsTorsionBySet R (IntervalHom R I X ⧸ radSubmodule R hI X) (nonunitsIdeal R) := by
  rintro q ⟨c, hc⟩
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact smul_mem_radSubmodule_of_mem_nonunits hI hc x

private lemma not_isIso_comp_of_ne {P : Type v} [Preorder P] {R : Type u} [Ring R] [IsLocalRing R]
    {I I' : Set P} [I.OrdConnected] [I'.OrdConnected] (hI : IsPosetConnected I)
    (hI' : IsPosetConnected I') (hne : I ≠ I')
    (f : intervalModule R I ⟶ intervalModule R I')
    (g : intervalModule R I' ⟶ intervalModule R I) :
    ¬ IsIso (f ≫ g) := by
  intro hfg
  have hidX : 𝟙 (intervalModule R I) ≠ 0 := fun h0 ↦
    hI.nonempty.ne_empty ((isZero_intervalModule_iff R I).mp ((IsZero.iff_id_eq_zero _).mpr h0))
  have hY : ∀ e : intervalModule R I' ⟶ intervalModule R I',
      e ≫ e = e → e = 0 ∨ e = 𝟙 (intervalModule R I') := by
    intro e he
    have hloc := isLocalRing_end_intervalModule R hI'
    have hidem : IsIdempotentElem (End.of e) := End.ext he
    rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hidem with h0 | h1
    · exact Or.inl congr(($h0).asHom)
    · exact Or.inr congr(($h1).asHom)
  have hf : IsIso f := TauCeti.isIso_of_isIso_comp hidX hY f g hfg
  exact hne (eq_of_intervalModule_iso (asIso f))

private noncomputable def coproductProj {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {L : Type w₁} [DecidableEq L] (Y : L → P ⥤ ModuleCat.{u} R) [HasCoproduct Y] (l : L) :
    ∐ Y ⟶ Y l :=
  Sigma.desc fun l' ↦
    if h : l' = l then eqToHom (by rw [h]) else 0

private lemma iota_comp_coproductProj_self {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {L : Type w₁} [DecidableEq L] (Y : L → P ⥤ ModuleCat.{u} R) [HasCoproduct Y] (l : L) :
    Sigma.ι Y l ≫ coproductProj Y l = 𝟙 (Y l) := by
  simp [coproductProj]

private lemma iota_comp_coproductProj_ne {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {L : Type w₁} [DecidableEq L] (Y : L → P ⥤ ModuleCat.{u} R) [HasCoproduct Y]
    {l l' : L} (hne : l ≠ l') :
    Sigma.ι Y l ≫ coproductProj Y l' = 0 := by
  simp [coproductProj, hne]

private noncomputable def coproductRangeSubmodule {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {L : Type w₁} (Y : L → P ⥤ ModuleCat.{u} R) [HasCoproduct Y] (p : P) :
    Submodule R ((∐ Y).obj p) :=
  ⨆ l : L, LinearMap.range (((Sigma.ι Y l).app p).hom)

private lemma coproductRangeSubmodule_map_le {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {L : Type w₁} (Y : L → P ⥤ ModuleCat.{u} R) [HasCoproduct Y] {p q : P} (f : p ⟶ q) :
    (coproductRangeSubmodule Y p).map (((∐ Y).map f).hom) ≤ coproductRangeSubmodule Y q := by
  rw [coproductRangeSubmodule, Submodule.map_iSup]
  refine iSup_le fun l ↦ ?_
  rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, ← (Sigma.ι Y l).naturality f,
    ModuleCat.hom_comp]
  exact (LinearMap.range_comp_le_range _ _).trans (le_iSup (fun l' ↦
    LinearMap.range (((Sigma.ι Y l').app q).hom)) l)

private noncomputable def coproductRangeFunctor {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {L : Type w₁} (Y : L → P ⥤ ModuleCat.{u} R) [HasCoproduct Y] :
    P ⥤ ModuleCat.{u} R where
  obj p := ModuleCat.of R (coproductRangeSubmodule Y p)
  map f := ModuleCat.ofHom (((((∐ Y).map f).hom).restrict)
    fun _ hx ↦ coproductRangeSubmodule_map_le Y f (Submodule.mem_map_of_mem hx))
  map_id p := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    change ((∐ Y).map (𝟙 p)) x = x
    rw [Functor.map_id]
    rfl
  map_comp {p q r} f g := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    change ((∐ Y).map (f ≫ g)) x = ((∐ Y).map g) (((∐ Y).map f) x)
    rw [Functor.map_comp]
    rfl

private lemma exists_finset_sum_coproduct {P : Type v} [Preorder P] {R : Type u} [Ring R]
    {L : Type w₁} (Y : L → P ⥤ ModuleCat.{u} R) [HasCoproduct Y]
    (p : P) (x : (∐ Y).obj p) :
    ∃ (s : Finset L) (y : ∀ l, (Y l).obj p),
      x = ∑ l ∈ s, ((Sigma.ι Y l).app p) (y l) := by
  classical
  let inc : coproductRangeFunctor Y ⟶ ∐ Y :=
    { app := fun q ↦ ModuleCat.ofHom (coproductRangeSubmodule Y q).subtype
      naturality := fun {q₁ q₂} f ↦ by
        refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨a, ha⟩ ↦ ?_
        rfl }
  let j : ∀ l : L, Y l ⟶ coproductRangeFunctor Y := fun l ↦
    { app := fun q ↦ ModuleCat.ofHom
        (((Sigma.ι Y l).app q).hom.codRestrict (coproductRangeSubmodule Y q) fun z ↦
          Submodule.mem_iSup_of_mem l ⟨z, rfl⟩)
      naturality := fun {q₁ q₂} f ↦ by
        refine ModuleCat.hom_ext <| LinearMap.ext fun z ↦ Subtype.ext ?_
        have hnat := congrArg (fun α : (Y l).obj q₁ ⟶ (∐ Y).obj q₂ ↦ α z)
          ((Sigma.ι Y l).naturality f)
        change ((Sigma.ι Y l).app q₂) (((Y l).map f) z) =
          ((∐ Y).map f) (((Sigma.ι Y l).app q₁) z)
        simpa only [ModuleCat.comp_apply] using hnat }
  have hcomp : Sigma.desc j ≫ inc = 𝟙 (∐ Y) := by
    refine Sigma.hom_ext _ _ fun l ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    ext q z
    rfl
  have hxmem : x ∈ coproductRangeSubmodule Y p := by
    have heq := congrArg (fun α : ∐ Y ⟶ ∐ Y ↦ (α.app p) x) hcomp
    change inc.app p (((Sigma.desc j).app p) x) = x at heq
    rw [← heq]
    exact (((Sigma.desc j).app p) x).2
  rw [coproductRangeSubmodule, Submodule.mem_iSup_iff_exists_finsupp] at hxmem
  rcases hxmem with ⟨f, hfmem, hfx⟩
  have hy : ∀ l : L, ∃ yl : (Y l).obj p, ((Sigma.ι Y l).app p) yl = f l := fun l ↦ hfmem l
  refine ⟨f.support, fun l ↦ Classical.choose (hy l), ?_⟩
  rw [← hfx, Finsupp.sum]
  refine Finset.sum_congr rfl fun l _ ↦ (Classical.choose_spec (hy l)).symm

private noncomputable def intervalQuotBasis {P : Type v} [Preorder P] (R : Type u) [Ring R]
    [IsLocalRing R] {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I)
    {L : Type w₁} (J : L → Set P) [∀ l, (J l).OrdConnected] (hJ : ∀ l, IsPosetConnected (J l))
    [HasCoproduct fun l : L ↦ intervalModule R (J l)]
    [Module (R ⧸ nonunitsIdeal R)
      (IntervalHom R I (∐ fun l : L ↦ intervalModule R (J l)) ⧸
        radSubmodule R hI (∐ fun l : L ↦ intervalModule R (J l)))]
    (hsmul : ∀ (c : R)
      (q : IntervalHom R I (∐ fun l : L ↦ intervalModule R (J l)) ⧸
        radSubmodule R hI (∐ fun l : L ↦ intervalModule R (J l))),
      Ideal.Quotient.mk (nonunitsIdeal R) c • q = c • q) :
    Module.Basis {l : L // J l = I}
      (R ⧸ nonunitsIdeal R)
      (IntervalHom R I (∐ fun l : L ↦ intervalModule R (J l)) ⧸
        radSubmodule R hI (∐ fun l : L ↦ intervalModule R (J l))) := by
  classical
  let Y : L → P ⥤ ModuleCat.{u} R := fun l ↦ intervalModule R (J l)
  let Q := IntervalHom R I (∐ Y) ⧸ radSubmodule R hI (∐ Y)
  let b : {l : L // J l = I} → IntervalHom R I (∐ Y) := fun l ↦
    ⟨(intervalModuleCongr R l.2.symm).hom ≫ Sigma.ι Y l.1⟩
  let v : {l : L // J l = I} → Q := fun l ↦ Submodule.Quotient.mk (b l)
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hsum l₀ hl₀
    choose r hr using fun l : {l : L // J l = I} ↦ Ideal.Quotient.mk_surjective (c l)
    let f : IntervalHom R I (∐ Y) := ∑ l ∈ s, r l • b l
    have hq : (Submodule.Quotient.mk f : Q) = 0 := by
      have hmk_sum : (Submodule.Quotient.mk f : Q) =
          ∑ l ∈ s, (Submodule.Quotient.mk (r l • b l) : Q) := by
        change Submodule.mkQ (radSubmodule R hI (∐ Y)) (∑ l ∈ s, r l • b l) = _
        rw [map_sum]
        rfl
      calc (Submodule.Quotient.mk f : Q)
        _ = ∑ l ∈ s, (r l • Submodule.Quotient.mk (b l) : Q) := by
            rw [hmk_sum]
            refine Finset.sum_congr rfl fun l _ ↦ Submodule.Quotient.mk_smul _ _ _
        _ = ∑ l ∈ s, c l • v l := Finset.sum_congr rfl fun l _ ↦ by
            rw [← hr l, hsmul]
        _ = 0 := hsum
    rw [Submodule.Quotient.mk_eq_zero] at hq
    let g : ∐ Y ⟶ intervalModule R I :=
      coproductProj Y l₀.1 ≫ (intervalModuleCongr R l₀.2.symm).inv
    have hfnot : ¬ IsIso (f.hom ≫ g) := hq g
    have hfg : f.hom ≫ g = rightScalarEnd R I (r l₀) := by
      have hhom_aux : ∀ t : Finset {l : L // J l = I},
          (∑ l ∈ t, r l • b l).hom = ∑ l ∈ t, rightScalarEnd R I (r l) ≫ (b l).hom := by
        intro t
        induction t using Finset.induction with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, IntervalHom.add_hom,
            IntervalHom.smul_hom, ih]
      have hhom : f.hom = ∑ l ∈ s, rightScalarEnd R I (r l) ≫ (b l).hom := hhom_aux s
      rw [hhom]
      have hcomp_aux : ∀ t : Finset {l : L // J l = I},
          (∑ l ∈ t, rightScalarEnd R I (r l) ≫ (b l).hom) ≫ g =
            ∑ l ∈ t, (rightScalarEnd R I (r l) ≫ (b l).hom) ≫ g := by
        intro t
        induction t using Finset.induction with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Preadditive.add_comp, ih]
      rw [hcomp_aux s]
      have hterm : ∀ l ∈ s, (rightScalarEnd R I (r l) ≫ (b l).hom) ≫ g =
          if l = l₀ then rightScalarEnd R I (r l₀) else 0 := by
        intro l _
        by_cases hll : l = l₀
        · subst hll
          simp only [↓reduceIte, b, g]
          rw [Category.assoc, Category.assoc, ← Category.assoc (Sigma.ι Y l.1),
            iota_comp_coproductProj_self, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
        · have hval : l.1 ≠ l₀.1 := fun h ↦ hll (Subtype.ext h)
          simp only [hll, ↓reduceIte, b, g]
          rw [Category.assoc, Category.assoc, ← Category.assoc (Sigma.ι Y l.1),
            iota_comp_coproductProj_ne Y hval, Limits.zero_comp, Limits.comp_zero,
            Limits.comp_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd hl₀ h]
    rw [hfg, rightScalarEnd_isIso_iff hI] at hfnot
    rw [← hr l₀, Ideal.Quotient.eq_zero_iff_mem]
    exact hfnot
  · intro q _
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨p₀, hp₀⟩ := hI.nonempty
      let gen₀ : (intervalModule R I).obj p₀ := (intervalModuleObjLinearEquiv R hp₀).symm 1
      obtain ⟨s, y, hy⟩ := exists_finset_sum_coproduct Y p₀ (x.hom.app p₀ gen₀)
      let f_fin : L → IntervalHom R I (∐ Y) := fun l ↦ ⟨(x.hom ≫ coproductProj Y l) ≫ Sigma.ι Y l⟩
      have hdiff : x - ∑ l ∈ s, f_fin l ∈ radSubmodule R hI (∐ Y) := by
        apply mem_radSubmodule_of_app_gen_eq_zero hI hp₀
        have happ_aux : ∀ t : Finset L,
            (∑ l ∈ t, f_fin l).hom.app p₀ gen₀ = ∑ l ∈ t, (f_fin l).hom.app p₀ gen₀ := by
          intro t
          induction t using Finset.induction with
          | empty => simp
          | insert a s' ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, IntervalHom.add_hom]
            change ((f_fin a).hom.app p₀) gen₀ + ((∑ l ∈ s', f_fin l).hom.app p₀) gen₀ = _
            rw [ih]
        rw [IntervalHom.sub_hom]
        change (x.hom.app p₀) gen₀ - ((∑ l ∈ s, f_fin l).hom.app p₀) gen₀ = 0
        rw [happ_aux s, hy, sub_eq_zero]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        change ((Sigma.ι Y l).app p₀) (y l) =
          ((Sigma.ι Y l).app p₀) (((coproductProj Y l).app p₀) (x.hom.app p₀ gen₀))
        congr 1
        rw [hy, map_sum]
        have hproj : ∀ l' ∈ s,
            ((coproductProj Y l).app p₀) (((Sigma.ι Y l').app p₀) (y l')) =
              if l' = l then y l else 0 := by
          intro l' _
          by_cases hll : l' = l
          · subst hll
            have := congrArg (fun α : Y l' ⟶ Y l' ↦ (α.app p₀) (y l'))
              (iota_comp_coproductProj_self Y l')
            simpa using this
          · have := congrArg (fun α : Y l' ⟶ Y l ↦ (α.app p₀) (y l'))
              (iota_comp_coproductProj_ne Y hll)
            simpa [hll] using this
        rw [Finset.sum_congr rfl hproj, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      have hmk_eq : (Submodule.Quotient.mk x : Q) =
          ∑ l ∈ s, (Submodule.Quotient.mk (f_fin l) : Q) := by
        have hzero : (Submodule.Quotient.mk (x - ∑ l ∈ s, f_fin l) : Q) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hdiff
        have hsum_mk : (Submodule.Quotient.mk (∑ l ∈ s, f_fin l) : Q) =
            ∑ l ∈ s, (Submodule.Quotient.mk (f_fin l) : Q) := by
          change Submodule.mkQ (radSubmodule R hI (∐ Y)) (∑ l ∈ s, f_fin l) = _
          rw [map_sum]
          rfl
        rw [Submodule.Quotient.mk_sub, sub_eq_zero, hsum_mk] at hzero
        exact hzero
      rw [hmk_eq]
      refine Submodule.sum_mem _ fun l _ ↦ ?_
      by_cases hlI : J l = I
      · let l' : {l : L // J l = I} := ⟨l, hlI⟩
        let η : intervalModule R I ⟶ intervalModule R I :=
          (x.hom ≫ coproductProj Y l) ≫ (intervalModuleCongr R hlI.symm).inv
        obtain ⟨c, hc⟩ := exists_rightScalarEnd_eq hI η
        have hfl : f_fin l = c • b l' := IntervalHom.ext (by
          change (x.hom ≫ coproductProj Y l) ≫ Sigma.ι Y l =
            rightScalarEnd R I c ≫ (intervalModuleCongr R l'.2.symm).hom ≫ Sigma.ι Y l
          rw [hc]
          dsimp only [η]
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc])
        have hmk : (Submodule.Quotient.mk (f_fin l) : Q) =
            Ideal.Quotient.mk (nonunitsIdeal R) c • v l' := by
          rw [hfl, Submodule.Quotient.mk_smul, ← hsmul]
        rw [hmk]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l', rfl⟩)
      · have hzero_term : f_fin l ∈ radSubmodule R hI (∐ Y) := by
          intro g hg
          have : IsIso ((x.hom ≫ coproductProj Y l) ≫ (Sigma.ι Y l ≫ g)) := by
            dsimp only [f_fin] at hg
            rwa [Category.assoc] at hg
          exact not_isIso_comp_of_ne hI (hJ l) (Ne.symm hlI)
            (x.hom ≫ coproductProj Y l) (Sigma.ι Y l ≫ g) this
        have hmk0 : (Submodule.Quotient.mk (f_fin l) : Q) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hzero_term
        rw [hmk0]
        exact Submodule.zero_mem _

/-- **Azumaya–Krull–Remak–Schmidt uniqueness for arbitrary coproducts of interval modules**:
over any preordered set `P` and any (possibly noncommutative) local ring `R`, if two coproducts
of poset-connected interval persistence modules are naturally isomorphic in `P ⥤ ModuleCat.{u} R`,
then there is a bijection `σ : L ≃ M` matching their support intervals (`∀ l, J l = K (σ l)`). -/
theorem exists_equiv_of_directSum_intervalModule_iso
    {P : Type v} [Preorder P] {R : Type u} [Ring R] [IsLocalRing R]
    {L : Type w₁} {M : Type w₂}
    (J : L → Set P) (K : M → Set P)
    [∀ l, (J l).OrdConnected] [∀ m, (K m).OrdConnected]
    (hJ : ∀ l, IsPosetConnected (J l)) (hK : ∀ m, IsPosetConnected (K m))
    [HasCoproduct fun l : L ↦ intervalModule R (J l)]
    [HasCoproduct fun m : M ↦ intervalModule R (K m)]
    (hiso : Nonempty ((∐ fun l : L ↦ intervalModule R (J l)) ≅
      (∐ fun m : M ↦ intervalModule R (K m)))) :
    ∃ σ : L ≃ M, ∀ l : L, J l = K (σ l) := by
  classical
  obtain ⟨e⟩ := hiso
  let D := R ⧸ nonunitsIdeal R
  let _ : DivisionRing D := Ideal.Quotient.divisionRing (nonunitsIdeal R)
  let Y : L → P ⥤ ModuleCat.{u} R := fun l ↦ intervalModule R (J l)
  let Z : M → P ⥤ ModuleCat.{u} R := fun m ↦ intervalModule R (K m)
  let IType := {I : Set P // I.OrdConnected ∧ IsPosetConnected I}
  have hfiber : ∀ I : IType,
      Nonempty ({l : L // J l = I.1} ≃ {m : M // K m = I.1}) := by
    rintro ⟨I, hIord, hIconn⟩
    let _ : I.OrdConnected := hIord
    let QY := IntervalHom R I (∐ Y) ⧸ radSubmodule R hIconn (∐ Y)
    let QZ := IntervalHom R I (∐ Z) ⧸ radSubmodule R hIconn (∐ Z)
    let _ : Module D QY := (isTorsionBySet_radQuot R hIconn (∐ Y)).module
    let _ : Module D QZ := (isTorsionBySet_radQuot R hIconn (∐ Z)).module
    let φR := radQuotLinearEquivOfIso R hIconn e
    let φD : QY ≃ₗ[D] QZ :=
      { toFun := φR
        invFun := φR.symm
        left_inv := φR.left_inv
        right_inv := φR.right_inv
        map_add' := φR.map_add
        map_smul' := fun d q ↦ Quotient.inductionOn' d fun c ↦ by
          change φR (c • q) = c • φR q
          exact φR.map_smul c q }
    let bY : Module.Basis {l : L // J l = I} D QY :=
      intervalQuotBasis R hIconn J hJ fun _ _ ↦ rfl
    let bZ : Module.Basis {m : M // K m = I} D QZ :=
      intervalQuotBasis R hIconn K hK fun _ _ ↦ rfl
    exact ⟨(bY.map φD).indexEquiv bZ⟩
  let fL : L → IType := fun l ↦ ⟨J l, inferInstance, hJ l⟩
  let fM : M → IType := fun m ↦ ⟨K m, inferInstance, hK m⟩
  let σ : L ≃ M :=
    (Equiv.sigmaFiberEquiv fL).symm.trans
      ((Equiv.sigmaCongrRight fun I ↦
        (Equiv.subtypeEquivRight fun _ ↦
          ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩).trans
          ((Classical.choice (hfiber I)).trans
            (Equiv.subtypeEquivRight fun _ ↦
              ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩))).trans
        (Equiv.sigmaFiberEquiv fM))
  refine ⟨σ, fun l ↦ ?_⟩
  have hmem := (Classical.choice (hfiber (fL l)) ⟨l, rfl⟩).2
  exact hmem.symm

/-- **Azumaya–Krull–Remak–Schmidt uniqueness over a division ring**: specialization of
`CategoryTheory.exists_equiv_of_directSum_intervalModule_iso` to any `[DivisionRing K]`
(and in particular any field). -/
theorem exists_equiv_of_directSum_intervalModule_iso_of_divisionRing
    {P : Type v} [Preorder P] {K : Type u} [DivisionRing K]
    {L : Type w₁} {M : Type w₂}
    (J : L → Set P) (H : M → Set P)
    [∀ l, (J l).OrdConnected] [∀ m, (H m).OrdConnected]
    (hJ : ∀ l, IsPosetConnected (J l)) (hH : ∀ m, IsPosetConnected (H m))
    [HasCoproduct fun l : L ↦ intervalModule K (J l)]
    [HasCoproduct fun m : M ↦ intervalModule K (H m)]
    (hiso : Nonempty ((∐ fun l : L ↦ intervalModule K (J l)) ≅
      (∐ fun m : M ↦ intervalModule K (H m)))) :
    ∃ σ : L ≃ M, ∀ l : L, J l = H (σ l) := by
  let _ : IsLocalRing K := by
    classical
    exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
      if ha : a = 0 then Or.inr (by rw [ha, sub_zero]; exact isUnit_one)
      else Or.inl (IsUnit.mk0 a ha)
  exact exists_equiv_of_directSum_intervalModule_iso J H hJ hH hiso

end AzumayaIntervalUniqueness

section OneIntervalInterleaving

/-! ### Exact 1-Interval Interleaving Distances -/

private lemma not_interleaving_intervalModule_of_witness
    (F : Type u) [Ring F] [Nontrivial F]
    {I₁ I₂ : Set ℝ} [I₁.OrdConnected] [I₂.OrdConnected]
    {δ : ℝ≥0}
    (J : Interleaving (intervalModule F I₁) (intervalModule F I₂)
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ))
    {t : ℝ} (ht₁ : t ∈ I₁) (ht₂ : t + (δ : ℝ) + (δ : ℝ) ∈ I₁)
    (htnot : t + (δ : ℝ) ∉ I₂) : False := by
  have hz : IsZero ((intervalModule F I₂).obj (t + Preorder.realShiftRay δ)) :=
    isZero_intervalModule_obj_of_notMem F htnot
  have hφ : J.φ t = 0 := hz.eq_of_tgt _ _
  have hle : t ≤ t + Preorder.realShiftRay δ + Preorder.realShiftRay δ := by
    simp only [Preorder.realShiftRay_apply]
    linarith [NNReal.coe_nonneg δ]
  have hmap : (intervalModule F I₁).map (homOfLE hle) = 0 := by
    rw [← J.φ_ψ t, hφ, Limits.zero_comp]
  have ht₂' : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ I₁ := by
    simpa only [Preorder.realShiftRay_apply] using ht₂
  have h10 : (1 : F) = 0 := by
    have h := congrArg
      (fun m : (intervalModule F I₁).obj t ⟶
          (intervalModule F I₁).obj (t + Preorder.realShiftRay δ + Preorder.realShiftRay δ) ↦
        intervalModuleObjLinearEquiv F ht₂' (m ((intervalModuleObjLinearEquiv F ht₁).symm 1)))
      hmap
    rw [intervalModule_map_symm_apply F (homOfLE hle) ht₁ ht₂',
      (intervalModuleObjLinearEquiv F ht₂').apply_symm_apply] at h
    change (1 : F) = intervalModuleObjLinearEquiv F ht₂' (0 : (intervalModule F I₁).obj _) at h
    rw [map_zero] at h
    exact h
  exact one_ne_zero h10

private noncomputable def intervalStalkIso {F : Type u} [Ring F]
    {I₁ I₂ : Set ℝ} [I₁.OrdConnected] [I₂.OrdConnected]
    {p : ℝ} (hp : p ∈ I₁) {q : ℝ} (hq : q ∈ I₂) :
    (intervalModule F I₁).obj p ⟶ (intervalModule F I₂).obj q :=
  (intervalModuleObjIso F hp).hom ≫ (intervalModuleObjIso F hq).inv

private lemma intervalStalkIso_naturality {F : Type u} [Ring F]
    {I₁ I₂ : Set ℝ} [I₁.OrdConnected] [I₂.OrdConnected]
    {p₁ p₂ q₁ q₂ : ℝ} (f : p₁ ⟶ p₂) (g : q₁ ⟶ q₂)
    (hp₁ : p₁ ∈ I₁) (hp₂ : p₂ ∈ I₁) (hq₁ : q₁ ∈ I₂) (hq₂ : q₂ ∈ I₂) :
    (intervalModule F I₁).map f ≫ intervalStalkIso hp₂ hq₂ =
      intervalStalkIso hp₁ hq₁ ≫ (intervalModule F I₂).map g := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (intervalModuleObjLinearEquiv F hq₂).injective ?_
  simp only [intervalStalkIso, ModuleCat.comp_apply, intervalModuleObjIso_hom,
    intervalModuleObjIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, intervalModuleObjLinearEquiv_map_apply F f hp₁ hp₂ x,
    intervalModuleObjLinearEquiv_map_apply F g hq₁ hq₂]

private lemma intervalStalkIso_triangle {F : Type u} [Ring F]
    {I₁ I₂ : Set ℝ} [I₁.OrdConnected] [I₂.OrdConnected]
    {p q p' : ℝ} (f : p ⟶ p') (hp : p ∈ I₁) (hq : q ∈ I₂) (hp' : p' ∈ I₁) :
    intervalStalkIso hp hq ≫ intervalStalkIso hq hp' = (intervalModule F I₁).map f := by
  rw [intervalStalkIso, intervalStalkIso, Category.assoc, Iso.inv_hom_id_assoc]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (intervalModuleObjLinearEquiv F hp').injective ?_
  simp only [ModuleCat.comp_apply, intervalModuleObjIso_hom, intervalModuleObjIso_inv,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact (intervalModuleObjLinearEquiv_map_apply F f hp hp' x).symm

private noncomputable def interleavingIocZero (F : Type u) [Ring F]
    {a b : ℝ} {δ : ℝ≥0} (hδ : (b - a) / 2 ≤ (δ : ℝ)) :
    Interleaving (intervalModule F (Set.Ioc a b)) (0 : ℝ ⥤ ModuleCat.{u} F)
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) where
  φ _ := 0
  ψ _ := 0
  naturality_φ _ := (Functor.zero_obj _).eq_of_tgt _ _
  naturality_ψ _ := (Functor.zero_obj _).eq_of_src _ _
  φ_ψ t := by
    rw [Limits.zero_comp]
    by_cases ht : t ∈ Set.Ioc a b
    · have ht2 : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∉ Set.Ioc a b := by
        intro hmem
        simp only [Set.mem_Ioc, Preorder.realShiftRay_apply] at ht hmem
        linarith
      exact (intervalModule_map_eq_zero_of_notMem_right F _ ht2).symm
    · exact (intervalModule_map_eq_zero_of_notMem_left F _ ht).symm
  ψ_φ _ := (Functor.zero_obj _).eq_of_src _ _

private noncomputable def interleavingIocByShift (F : Type u) [Ring F]
    (a b c d : ℝ) (δ : ℝ≥0) (hac : |a - c| ≤ (δ : ℝ)) (hbd : |b - d| ≤ (δ : ℝ)) :
    Interleaving (intervalModule F (Set.Ioc a b)) (intervalModule F (Set.Ioc c d))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) where
  φ t :=
    have := Classical.propDecidable (t ∈ Set.Ioc a b ∧ t + Preorder.realShiftRay δ ∈ Set.Ioc c d)
    if h : t ∈ Set.Ioc a b ∧ t + Preorder.realShiftRay δ ∈ Set.Ioc c d then
      intervalStalkIso h.1 h.2
    else 0
  ψ t :=
    have := Classical.propDecidable (t ∈ Set.Ioc c d ∧ t + Preorder.realShiftRay δ ∈ Set.Ioc a b)
    if h : t ∈ Set.Ioc c d ∧ t + Preorder.realShiftRay δ ∈ Set.Ioc a b then
      intervalStalkIso h.1 h.2
    else 0
  naturality_φ {t₁ t₂} ht := by
    classical
    by_cases ht₁ : t₁ ∈ Set.Ioc a b
    · by_cases ht₂d : t₂ + (δ : ℝ) ∈ Set.Ioc c d
      · have ht₂ : t₂ ∈ Set.Ioc a b := by
          have hdb : d - b ≤ (δ : ℝ) := (abs_sub_le_iff.mp hbd).2
          exact ⟨ht₁.1.trans_le ht, by linarith [ht₂d.2]⟩
        have ht₁d : t₁ + (δ : ℝ) ∈ Set.Ioc c d := by
          have hca : c - a ≤ (δ : ℝ) := (abs_sub_le_iff.mp hac).2
          exact ⟨by linarith [ht₁.1], by linarith [ht₂d.2]⟩
        have ht₁d' : t₁ + Preorder.realShiftRay δ ∈ Set.Ioc c d := by
          simpa only [Preorder.realShiftRay_apply] using ht₁d
        have ht₂d' : t₂ + Preorder.realShiftRay δ ∈ Set.Ioc c d := by
          simpa only [Preorder.realShiftRay_apply] using ht₂d
        split_ifs with h₁ h₂
        · exact intervalStalkIso_naturality (homOfLE ht)
            (homOfLE (by simp only [Preorder.realShiftRay_apply]; linarith))
            h₂.1 h₁.1 h₂.2 h₁.2
        · exact absurd ⟨ht₁, ht₁d'⟩ h₂
        · exact absurd ⟨ht₂, ht₂d'⟩ h₁
        · exact absurd ⟨ht₂, ht₂d'⟩ h₁
      · exact (isZero_intervalModule_obj_of_notMem F ht₂d).eq_of_tgt _ _
    · exact (isZero_intervalModule_obj_of_notMem F ht₁).eq_of_src _ _
  naturality_ψ {t₁ t₂} ht := by
    classical
    by_cases ht₁ : t₁ ∈ Set.Ioc c d
    · by_cases ht₂b : t₂ + (δ : ℝ) ∈ Set.Ioc a b
      · have ht₂ : t₂ ∈ Set.Ioc c d := by
          have hbd' : b - d ≤ (δ : ℝ) := (abs_sub_le_iff.mp hbd).1
          exact ⟨ht₁.1.trans_le ht, by linarith [ht₂b.2]⟩
        have ht₁b : t₁ + (δ : ℝ) ∈ Set.Ioc a b := by
          have hac' : a - c ≤ (δ : ℝ) := (abs_sub_le_iff.mp hac).1
          exact ⟨by linarith [ht₁.1], by linarith [ht₂b.2]⟩
        have ht₁b' : t₁ + Preorder.realShiftRay δ ∈ Set.Ioc a b := by
          simpa only [Preorder.realShiftRay_apply] using ht₁b
        have ht₂b' : t₂ + Preorder.realShiftRay δ ∈ Set.Ioc a b := by
          simpa only [Preorder.realShiftRay_apply] using ht₂b
        split_ifs with h₁ h₂
        · exact intervalStalkIso_naturality (homOfLE ht)
            (homOfLE (by simp only [Preorder.realShiftRay_apply]; linarith))
            h₂.1 h₁.1 h₂.2 h₁.2
        · exact absurd ⟨ht₁, ht₁b'⟩ h₂
        · exact absurd ⟨ht₂, ht₂b'⟩ h₁
        · exact absurd ⟨ht₂, ht₂b'⟩ h₁
      · exact (isZero_intervalModule_obj_of_notMem F ht₂b).eq_of_tgt _ _
    · exact (isZero_intervalModule_obj_of_notMem F ht₁).eq_of_src _ _
  φ_ψ t := by
    classical
    by_cases ht₁ : t ∈ Set.Ioc a b
    · by_cases ht₂ : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ Set.Ioc a b
      · have htd : t + Preorder.realShiftRay δ ∈ Set.Ioc c d := by
          have hca : c - a ≤ (δ : ℝ) := (abs_sub_le_iff.mp hac).2
          have hbd' : b - d ≤ (δ : ℝ) := (abs_sub_le_iff.mp hbd).1
          simp only [Set.mem_Ioc, Preorder.realShiftRay_apply] at ht₁ ht₂ ⊢
          exact ⟨by linarith, by linarith⟩
        split_ifs with h₁ h₂
        · exact intervalStalkIso_triangle (homOfLE _) h₁.1 h₁.2 h₂.2
        · exact absurd ⟨htd, ht₂⟩ h₂
        · exact absurd ⟨ht₁, htd⟩ h₁
        · exact absurd ⟨ht₁, htd⟩ h₁
      · exact (isZero_intervalModule_obj_of_notMem F ht₂).eq_of_tgt _ _
    · exact (isZero_intervalModule_obj_of_notMem F ht₁).eq_of_src _ _
  ψ_φ t := by
    classical
    by_cases ht₁ : t ∈ Set.Ioc c d
    · by_cases ht₂ : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ Set.Ioc c d
      · have htb : t + Preorder.realShiftRay δ ∈ Set.Ioc a b := by
          have hac' : a - c ≤ (δ : ℝ) := (abs_sub_le_iff.mp hac).1
          have hdb : d - b ≤ (δ : ℝ) := (abs_sub_le_iff.mp hbd).2
          simp only [Set.mem_Ioc, Preorder.realShiftRay_apply] at ht₁ ht₂ ⊢
          exact ⟨by linarith, by linarith⟩
        split_ifs with h₁ h₂
        · exact intervalStalkIso_triangle (homOfLE _) h₁.1 h₁.2 h₂.2
        · exact absurd ⟨htb, ht₂⟩ h₂
        · exact absurd ⟨ht₁, htb⟩ h₁
        · exact absurd ⟨ht₁, htb⟩ h₁
      · exact (isZero_intervalModule_obj_of_notMem F ht₂).eq_of_tgt _ _
    · exact (isZero_intervalModule_obj_of_notMem F ht₁).eq_of_src _ _

private noncomputable def interleavingIoiOfShift (F : Type u) [Ring F]
    (a c : ℝ) (δ : ℝ≥0) (hac : |a - c| ≤ (δ : ℝ)) :
    Interleaving (intervalModule F (Set.Ioi a)) (intervalModule F (Set.Ioi c))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) where
  φ t :=
    have := Classical.propDecidable (t ∈ Set.Ioi a)
    if ht : t ∈ Set.Ioi a then
      have htd : t + Preorder.realShiftRay δ ∈ Set.Ioi c := by
        have hca : c - a ≤ (δ : ℝ) := (abs_sub_le_iff.mp hac).2
        have ha : a < t := ht
        exact Set.mem_Ioi.mpr (by simp only [Preorder.realShiftRay_apply]; linarith)
      intervalStalkIso ht htd
    else 0
  ψ t :=
    have := Classical.propDecidable (t ∈ Set.Ioi c)
    if ht : t ∈ Set.Ioi c then
      have htb : t + Preorder.realShiftRay δ ∈ Set.Ioi a := by
        have hac' : a - c ≤ (δ : ℝ) := (abs_sub_le_iff.mp hac).1
        have hc : c < t := ht
        exact Set.mem_Ioi.mpr (by simp only [Preorder.realShiftRay_apply]; linarith)
      intervalStalkIso ht htb
    else 0
  naturality_φ {t₁ t₂} ht := by
    classical
    by_cases ht₁ : t₁ ∈ Set.Ioi a
    · have ht₂ : t₂ ∈ Set.Ioi a := Set.mem_Ioi.mpr ((Set.mem_Ioi.mp ht₁).trans_le ht)
      split_ifs
      exact intervalStalkIso_naturality (homOfLE ht)
        (homOfLE (by simp only [Preorder.realShiftRay_apply]; linarith))
        ht₁ ht₂ _ _
    · exact (isZero_intervalModule_obj_of_notMem F ht₁).eq_of_src _ _
  naturality_ψ {t₁ t₂} ht := by
    classical
    by_cases ht₁ : t₁ ∈ Set.Ioi c
    · have ht₂ : t₂ ∈ Set.Ioi c := Set.mem_Ioi.mpr ((Set.mem_Ioi.mp ht₁).trans_le ht)
      split_ifs
      exact intervalStalkIso_naturality (homOfLE ht)
        (homOfLE (by simp only [Preorder.realShiftRay_apply]; linarith))
        ht₁ ht₂ _ _
    · exact (isZero_intervalModule_obj_of_notMem F ht₁).eq_of_src _ _
  φ_ψ t := by
    classical
    by_cases ht : t ∈ Set.Ioi a
    · have htd : t + Preorder.realShiftRay δ ∈ Set.Ioi c := by
        have hca : c - a ≤ (δ : ℝ) := (abs_sub_le_iff.mp hac).2
        simp only [Set.mem_Ioi, Preorder.realShiftRay_apply] at ht ⊢
        linarith
      have ht2 : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ Set.Ioi a := by
        simp only [Set.mem_Ioi, Preorder.realShiftRay_apply] at ht ⊢
        linarith [NNReal.coe_nonneg δ]
      split_ifs
      exact intervalStalkIso_triangle (homOfLE _) ht htd ht2
    · exact (isZero_intervalModule_obj_of_notMem F ht).eq_of_src _ _
  ψ_φ t := by
    classical
    by_cases ht : t ∈ Set.Ioi c
    · have htb : t + Preorder.realShiftRay δ ∈ Set.Ioi a := by
        have hac' : a - c ≤ (δ : ℝ) := (abs_sub_le_iff.mp hac).1
        simp only [Set.mem_Ioi, Preorder.realShiftRay_apply] at ht ⊢
        linarith
      have ht2 : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ Set.Ioi c := by
        simp only [Set.mem_Ioi, Preorder.realShiftRay_apply] at ht ⊢
        linarith [NNReal.coe_nonneg δ]
      split_ifs
      exact intervalStalkIso_triangle (homOfLE _) ht htb ht2
    · exact (isZero_intervalModule_obj_of_notMem F ht).eq_of_src _ _

/-- Over any nontrivial ring `F`, for `a < b`, the 1-parameter interleaving distance between
`intervalModule F (Set.Ioc a b)` and the zero diagram `0` equals
`ENNReal.ofReal ((b - a) / 2)`. -/
theorem realInterleavingDist_intervalModule_Ioc_zero (F : Type u) [Ring F] [Nontrivial F]
    {a b : ℝ} (hab : a < b) :
    realInterleavingDist (intervalModule F (Set.Ioc a b)) (0 : ℝ ⥤ ModuleCat.{u} F) =
      ENNReal.ofReal ((b - a) / 2) := by
  have hnonneg : 0 ≤ (b - a) / 2 := by linarith
  let d₀ : ℝ≥0 := ⟨(b - a) / 2, hnonneg⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hnonneg]
  refine le_antisymm ?_ ?_
  · rw [realInterleavingDist_def]
    exact interleavingDist_le_of_interleaving (interleavingIocZero F (δ := d₀) le_rfl)
  · rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨J⟩, rfl⟩
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    by_contra! hlt
    have hδ : (δ : ℝ) < (b - a) / 2 := by simpa [d₀] using hlt
    let t : ℝ := (a + (b - 2 * (δ : ℝ))) / 2
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := NNReal.coe_nonneg δ
    have ht1 : t ∈ Set.Ioc a b := ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have ht2 : t + (δ : ℝ) + (δ : ℝ) ∈ Set.Ioc a b :=
      ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hφ : J.φ t = 0 := (Functor.zero_obj _).eq_of_tgt _ _
    have hle : t ≤ t + Preorder.realShiftRay δ + Preorder.realShiftRay δ := by
      simp only [Preorder.realShiftRay_apply]
      linarith
    have hmap : (intervalModule F (Set.Ioc a b)).map (homOfLE hle) = 0 := by
      rw [← J.φ_ψ t, hφ, Limits.zero_comp]
    have ht2' : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ Set.Ioc a b := by
      simpa only [Preorder.realShiftRay_apply] using ht2
    have h10 : (1 : F) = 0 := by
      have h := congrArg
        (fun m : (intervalModule F (Set.Ioc a b)).obj t ⟶
            (intervalModule F (Set.Ioc a b)).obj
              (t + Preorder.realShiftRay δ + Preorder.realShiftRay δ) ↦
          intervalModuleObjLinearEquiv F ht2' (m ((intervalModuleObjLinearEquiv F ht1).symm 1)))
        hmap
      rw [intervalModule_map_symm_apply F (homOfLE hle) ht1 ht2',
        (intervalModuleObjLinearEquiv F ht2').apply_symm_apply] at h
      change (1 : F) =
        intervalModuleObjLinearEquiv F ht2' (0 : (intervalModule F (Set.Ioc a b)).obj _) at h
      rw [map_zero] at h
      exact h
    exact one_ne_zero h10

/-- Over any nontrivial ring `F`, the 1-parameter interleaving distance between
`intervalModule F (Set.Ioi a)` and the zero diagram `0` equals `⊤`. -/
theorem realInterleavingDist_intervalModule_Ioi_zero (F : Type u) [Ring F] [Nontrivial F]
    (a : ℝ) :
    realInterleavingDist (intervalModule F (Set.Ioi a)) (0 : ℝ ⥤ ModuleCat.{u} F) = ⊤ := by
  rw [realInterleavingDist_def, interleavingDist_eq_top_iff]
  intro δ
  refine ⟨fun J ↦ ?_⟩
  have hφ : J.φ (a + 1) = 0 := (Functor.zero_obj _).eq_of_tgt _ _
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := NNReal.coe_nonneg δ
  have ht1 : a + 1 ∈ Set.Ioi a := by simp
  have ht2 : a + 1 + (δ : ℝ) + (δ : ℝ) ∈ Set.Ioi a := by simp only [Set.mem_Ioi]; linarith
  have hle : a + 1 ≤ a + 1 + Preorder.realShiftRay δ + Preorder.realShiftRay δ := by
    simp only [Preorder.realShiftRay_apply]
    linarith
  have hmap : (intervalModule F (Set.Ioi a)).map (homOfLE hle) = 0 := by
    rw [← J.φ_ψ (a + 1), hφ, Limits.zero_comp]
  have ht2' : a + 1 + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ Set.Ioi a := by
    simpa only [Preorder.realShiftRay_apply] using ht2
  have h10 : (1 : F) = 0 := by
    have h := congrArg
      (fun m : (intervalModule F (Set.Ioi a)).obj (a + 1) ⟶
          (intervalModule F (Set.Ioi a)).obj
            (a + 1 + Preorder.realShiftRay δ + Preorder.realShiftRay δ) ↦
        intervalModuleObjLinearEquiv F ht2' (m ((intervalModuleObjLinearEquiv F ht1).symm 1)))
      hmap
    rw [intervalModule_map_symm_apply F (homOfLE hle) ht1 ht2',
      (intervalModuleObjLinearEquiv F ht2').apply_symm_apply] at h
    change (1 : F) =
      intervalModuleObjLinearEquiv F ht2' (0 : (intervalModule F (Set.Ioi a)).obj _) at h
    rw [map_zero] at h
    exact h
  exact one_ne_zero h10

/-- Over any nontrivial ring `F`, the 1-parameter interleaving distance between two unbounded ray
interval modules `intervalModule F (Set.Ioi a)` and `intervalModule F (Set.Ioi c)` equals
`ENNReal.ofReal |a - c|`. -/
theorem realInterleavingDist_intervalModule_Ioi (F : Type u) [Ring F] [Nontrivial F]
    (a c : ℝ) :
    realInterleavingDist (intervalModule F (Set.Ioi a)) (intervalModule F (Set.Ioi c)) =
      ENNReal.ofReal |a - c| := by
  rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
  refine le_antisymm ?_ ?_
  · rw [realInterleavingDist_def]
    exact interleavingDist_le_of_interleaving
      (interleavingIoiOfShift F a c ⟨|a - c|, abs_nonneg _⟩ le_rfl)
  · rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨J⟩, rfl⟩
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := NNReal.coe_nonneg δ
    have hle : ∀ {x y : ℝ} {K : Interleaving (intervalModule F (Set.Ioi x))
        (intervalModule F (Set.Ioi y))
        (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)}, y ≤ x + (δ : ℝ) := by
      intro x y K
      by_contra! hlt
      let t : ℝ := (x + (y - (δ : ℝ))) / 2
      exact not_interleaving_intervalModule_of_witness F K (t := t)
        (Set.mem_Ioi.mpr (by dsimp only [t]; linarith))
        (Set.mem_Ioi.mpr (by dsimp only [t]; linarith))
        (fun hm ↦ by dsimp only [t] at hm; linarith [Set.mem_Ioi.mp hm])
    exact abs_sub_le_iff.mpr ⟨by linarith [hle (K := J.symm)], by linarith [hle (K := J)]⟩

/-- Over any nontrivial ring `F`, the 1-parameter interleaving distance between an unbounded ray
module `intervalModule F (Set.Ioi a)` and a bounded interval module
`intervalModule F (Set.Ioc c d)` (`c < d`) equals `⊤`. -/
theorem realInterleavingDist_intervalModule_Ioi_Ioc (F : Type u) [Ring F] [Nontrivial F]
    {a c d : ℝ} (_hcd : c < d) :
    realInterleavingDist (intervalModule F (Set.Ioi a)) (intervalModule F (Set.Ioc c d)) = ⊤ := by
  rw [realInterleavingDist_def, interleavingDist_eq_top_iff]
  intro δ
  refine ⟨fun J ↦ ?_⟩
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := NNReal.coe_nonneg δ
  let t : ℝ := max (a + 1) (d + 1)
  have hat : a < t := (lt_add_one a).trans_le (le_max_left _ _)
  have hdt : d < t := (lt_add_one d).trans_le (le_max_right _ _)
  exact not_interleaving_intervalModule_of_witness F J (t := t)
    hat (Set.mem_Ioi.mpr (by linarith))
    (fun hmem ↦ absurd hmem.2 (not_le_of_gt (by linarith)))

/-- Over any nontrivial ring `F`, the 1-parameter interleaving distance between a bounded interval
module `intervalModule F (Set.Ioc c d)` (`c < d`) and an unbounded ray module
`intervalModule F (Set.Ioi a)` equals `⊤`. -/
theorem realInterleavingDist_intervalModule_Ioc_Ioi (F : Type u) [Ring F] [Nontrivial F]
    {a c d : ℝ} (hcd : c < d) :
    realInterleavingDist (intervalModule F (Set.Ioc c d)) (intervalModule F (Set.Ioi a)) = ⊤ := by
  rw [realInterleavingDist_comm]
  exact realInterleavingDist_intervalModule_Ioi_Ioc F hcd

private lemma not_interleaving_Ioc_of_asym {F : Type u} [Ring F] [Nontrivial F]
    {a b c d : ℝ} {δ : ℝ≥0}
    (J : Interleaving (intervalModule F (Set.Ioc a b)) (intervalModule F (Set.Ioc c d))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ))
    (h1 : 2 * (δ : ℝ) < b - a) (h2 : a + (δ : ℝ) < c ∨ d + (δ : ℝ) < b) : False := by
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := NNReal.coe_nonneg δ
  rcases h2 with hac | hdb
  · let t : ℝ := (a + min (b - 2 * (δ : ℝ)) (c - (δ : ℝ))) / 2
    have hmin : a < min (b - 2 * (δ : ℝ)) (c - (δ : ℝ)) := lt_min (by linarith) (by linarith)
    have htb : t ≤ b - 2 * (δ : ℝ) := by
      dsimp only [t]
      linarith [min_le_left (b - 2 * (δ : ℝ)) (c - (δ : ℝ))]
    have htc : t < c - (δ : ℝ) := by
      dsimp only [t]
      linarith [min_le_right (b - 2 * (δ : ℝ)) (c - (δ : ℝ))]
    exact not_interleaving_intervalModule_of_witness F J (t := t)
      ⟨by dsimp only [t]; linarith, by linarith⟩
      ⟨by dsimp only [t]; linarith, by linarith⟩
      (fun hm ↦ by linarith [hm.1])
  · let t : ℝ := b - 2 * (δ : ℝ)
    exact not_interleaving_intervalModule_of_witness F J (t := t)
      ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      (fun hm ↦ by dsimp only [t] at hm; linarith [hm.2])

private lemma not_interleaving_Ioc_of_lt_half_and_max {F : Type u} [Ring F] [Nontrivial F]
    {a b c d : ℝ} {δ : ℝ≥0}
    (J : Interleaving (intervalModule F (Set.Ioc a b)) (intervalModule F (Set.Ioc c d))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ))
    (hba : (δ : ℝ) < (b - a) / 2) (hm₂ : (δ : ℝ) < max |a - c| |b - d|) : False := by
  by_cases hac : a + (δ : ℝ) < c ∨ d + (δ : ℝ) < b
  · exact not_interleaving_Ioc_of_asym J (by linarith) hac
  · push Not at hac
    rcases lt_max_iff.mp hm₂ with h1 | h2
    · rcases lt_abs.mp h1 with h1' | h1'
      · exact not_interleaving_Ioc_of_asym J.symm (by linarith [hac.1, hac.2])
          (Or.inl (by linarith))
      · exact absurd (by linarith : a + (δ : ℝ) < c) (not_lt_of_ge (by linarith [hac.1]))
    · rcases lt_abs.mp h2 with h2' | h2'
      · exact absurd (by linarith : d + (δ : ℝ) < b) (not_lt_of_ge (by linarith [hac.2]))
      · exact not_interleaving_Ioc_of_asym J.symm (by linarith [hac.1, hac.2])
          (Or.inr (by linarith))

/-- Over any nontrivial ring `F`, for bounded half-open intervals `a < b` and `c < d`, the exact
1-parameter interleaving distance between `intervalModule F (Set.Ioc a b)` and
`intervalModule F (Set.Ioc c d)` is
`ENNReal.ofReal (min (max ((b - a) / 2) ((d - c) / 2)) (max |a - c| |b - d|))`. -/
theorem realInterleavingDist_intervalModule_Ioc (F : Type u) [Ring F] [Nontrivial F]
    {a b c d : ℝ} (hab : a < b) (_hcd : c < d) :
    realInterleavingDist (intervalModule F (Set.Ioc a b)) (intervalModule F (Set.Ioc c d)) =
      ENNReal.ofReal (min (max ((b - a) / 2) ((d - c) / 2)) (max |a - c| |b - d|)) := by
  let m₁ : ℝ := max ((b - a) / 2) ((d - c) / 2)
  let m₂ : ℝ := max |a - c| |b - d|
  have hm₁ : 0 ≤ m₁ := le_max_of_le_left (by linarith)
  have hm₂ : 0 ≤ m₂ := le_max_of_le_left (abs_nonneg _)
  have hmin : 0 ≤ min m₁ m₂ := le_min hm₁ hm₂
  refine le_antisymm ?_ ?_
  · have hle₁ : realInterleavingDist (intervalModule F (Set.Ioc a b))
        (intervalModule F (Set.Ioc c d)) ≤ ENNReal.ofReal m₁ := by
      rw [ENNReal.ofReal_eq_coe_nnreal hm₁]
      let δ₁ : ℝ≥0 := ⟨m₁, hm₁⟩
      have h1 : (b - a) / 2 ≤ (δ₁ : ℝ) := le_max_left _ _
      have h2 : (d - c) / 2 ≤ (δ₁ : ℝ) := le_max_right _ _
      let J0 : Interleaving (intervalModule F (Set.Ioc a b)) (intervalModule F (Set.Ioc c d))
          (monotone_shift_nonneg Preorder.monotone_realShiftRay δ₁) :=
        { φ := fun _ ↦ 0
          ψ := fun _ ↦ 0
          naturality_φ := fun _ ↦ by rw [Limits.comp_zero, Limits.zero_comp]
          naturality_ψ := fun _ ↦ by rw [Limits.comp_zero, Limits.zero_comp]
          φ_ψ := fun t ↦ (interleavingIocZero F h1).φ_ψ t
          ψ_φ := fun t ↦ (interleavingIocZero F h2).φ_ψ t }
      rw [realInterleavingDist_def]
      exact interleavingDist_le_of_interleaving J0
    have hle₂ : realInterleavingDist (intervalModule F (Set.Ioc a b))
        (intervalModule F (Set.Ioc c d)) ≤ ENNReal.ofReal m₂ := by
      rw [ENNReal.ofReal_eq_coe_nnreal hm₂, realInterleavingDist_def]
      exact interleavingDist_le_of_interleaving
        (interleavingIocByShift F a b c d ⟨m₂, hm₂⟩ (le_max_left _ _) (le_max_right _ _))
    rcases min_cases m₁ m₂ with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
    · rw [hmin_eq]; exact hle₁
    · rw [hmin_eq]; exact hle₂
  · rw [ENNReal.ofReal_eq_coe_nnreal hmin, realInterleavingDist_def, interleavingDist_def,
      le_sInf_iff]
    rintro _ ⟨δ, ⟨J⟩, rfl⟩
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    by_contra! hlt
    have hm₁_lt : (δ : ℝ) < m₁ := hlt.trans_le (min_le_left _ _)
    have hm₂_lt : (δ : ℝ) < m₂ := hlt.trans_le (min_le_right _ _)
    rcases lt_max_iff.mp hm₁_lt with hba | hdc
    · exact not_interleaving_Ioc_of_lt_half_and_max J hba hm₂_lt
    · exact not_interleaving_Ioc_of_lt_half_and_max J.symm hdc
        (by simpa only [abs_sub_comm] using hm₂_lt)

end OneIntervalInterleaving

section InstantiationWitnesses

private theorem check_real_intervalModule_typeZero {F : Type u} [DivisionRing F] {L M : Type}
    (J : L → Set ℝ) (K : M → Set ℝ) [∀ l, (J l).OrdConnected] [∀ m, (K m).OrdConnected]
    (hJ : ∀ l, IsPosetConnected (J l)) (hK : ∀ m, IsPosetConnected (K m))
    (hiso : Nonempty ((∐ fun l : L ↦ intervalModule F (J l)) ≅
      (∐ fun m : M ↦ intervalModule F (K m)))) :
    ∃ σ : L ≃ M, ∀ l : L, J l = K (σ l) :=
  exists_equiv_of_directSum_intervalModule_iso_of_divisionRing J K hJ hK hiso

private theorem check_real_intervalModule_fin_nat {F : Type u} [DivisionRing F]
    (J : Fin 2 → Set ℝ) (K : ℕ → Set ℝ) [∀ l, (J l).OrdConnected] [∀ m, (K m).OrdConnected]
    (hJ : ∀ l, IsPosetConnected (J l)) (hK : ∀ m, IsPosetConnected (K m))
    (hiso : Nonempty ((∐ fun l : Fin 2 ↦ intervalModule F (J l)) ≅
      (∐ fun m : ℕ ↦ intervalModule F (K m)))) :
    ∃ σ : Fin 2 ≃ ℕ, ∀ l, J l = K (σ l) :=
  exists_equiv_of_directSum_intervalModule_iso_of_divisionRing J K hJ hK hiso

end InstantiationWitnesses

end CategoryTheory

end
