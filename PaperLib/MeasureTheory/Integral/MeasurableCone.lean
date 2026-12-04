module

public import PaperLib.Order.Domain.PositiveCone
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurable Cones, Measurable Paths, and Their Category

This module develops the foundational theory of measurable cones (in the sense of
Ehrhard--Pagani--Tasson), parametrized by a small full subcategory of nonempty measurable spaces
closed under finite products and containing a terminal one-point space. All definitions and
results are universe-polymorphic and proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.MeasurabilityBase`: a small collection of nonempty measurable spaces closed
  under binary products and containing a terminal one-point object, equipped with its category
  structure `MeasureTheory.MeasurabilityBase.instCategoryObj`, terminal map
  `MeasureTheory.MeasurabilityBase.toZero`, and concrete witnesses
  `MeasureTheory.MeasurabilityBase.unit` and `MeasureTheory.MeasurabilityBase.euclid`.
- `MeasureTheory.MeasurabilityStructure`: a measurability structure on a positive cone `P` over a
  context `Ctx`, given by families of unit-ball-bounded, pointwise measurable dual cone tests
  closed under measurable precomposition that separate points and recover the cone norm.
- `MeasureTheory.MeasurableCone`: bundled positive cones equipped with a measurability structure.
- `MeasureTheory.IsMeasurablePath`, `MeasureTheory.MeasurablePath`: cone-bounded maps into a
  measurable cone whose pairings with all measurability tests are jointly measurable, with
  supremum norm `MeasureTheory.MeasurablePath.pathNorm`, constant paths, and precomposition.
- `MeasureTheory.MeasurableConeHom`, `MeasureTheory.instCategoryMeasurableCone`: norm-contractive
  $\omega$-continuous linear morphisms preserving measurable paths, and the resulting category of
  measurable cones.
- `MeasureTheory.uliftNNRealEval`, `MeasureTheory.unitMeasurabilityStructure`,
  `MeasureTheory.unitMeasurableCone`, `MeasureTheory.zeroMeasurabilityStructure`,
  `MeasureTheory.zeroMeasurableCone`, `MeasureTheory.unitMeasurableCone_one_ne_zero`,
  `MeasureTheory.unitMeasurableCone_const_path_apply`: canonical universe-polymorphic instances
  and non-vacuity witnesses.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped NNReal

namespace MeasureTheory

universe u

/-! ### 1. Measurability Contexts -/

/-- A measurability context is a small collection of nonempty measurable spaces closed under
binary products and containing a distinguished terminal one-point space. -/
structure MeasurabilityBase : Type (u + 1) where
  /-- Index type of arities (objects of the context). -/
  Obj : Type u
  /-- Underlying measurable space associated to each arity. -/
  Carrier : Obj → Type u
  /-- Measurable space structure on each carrier. -/
  [meas : ∀ X : Obj, MeasurableSpace (Carrier X)]
  /-- Nonemptiness of each carrier. -/
  [nonempty : ∀ X : Obj, Nonempty (Carrier X)]
  /-- Distinguished terminal arity. -/
  zero : Obj
  /-- The terminal carrier has a unique point. -/
  [uniqueZero : Unique (Carrier zero)]
  /-- Binary product on arities. -/
  prod : Obj → Obj → Obj
  /-- Measurable isomorphism witnessing `Carrier (prod X Y) ≃ᵐ Carrier X × Carrier Y`. -/
  prodEquiv : ∀ X Y : Obj, Carrier (prod X Y) ≃ᵐ Carrier X × Carrier Y

/-- The measurable space structure on `Ctx.Carrier X`. -/
instance instMeasurableSpaceCarrier (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    MeasurableSpace (Ctx.Carrier X) :=
  Ctx.meas X

/-- Nonemptiness of `Ctx.Carrier X`. -/
instance instNonemptyCarrier (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    Nonempty (Ctx.Carrier X) :=
  Ctx.nonempty X

/-- Uniqueness of the point in the terminal carrier `Ctx.Carrier Ctx.zero`. -/
instance instUniqueCarrierZero (Ctx : MeasurabilityBase.{u}) :
    Unique (Ctx.Carrier Ctx.zero) :=
  Ctx.uniqueZero

namespace MeasurabilityBase

/-- The unique map from `Ctx.Carrier X` to the terminal carrier `Ctx.Carrier Ctx.zero`. -/
def toZero (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    Ctx.Carrier X → Ctx.Carrier Ctx.zero :=
  fun _ ↦ default

/-- Unfolding identity for `MeasurabilityBase.toZero`. -/
theorem toZero_def (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    Ctx.toZero X = fun _ ↦ default := by
  rfl

/-- Evaluation of `MeasurabilityBase.toZero`. -/
@[simp]
theorem toZero_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) (r : Ctx.Carrier X) :
    Ctx.toZero X r = default := by
  rfl

/-- The terminal map `MeasurabilityBase.toZero` is measurable. -/
theorem measurable_toZero (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    Measurable (Ctx.toZero X) :=
  measurable_const

/-- A morphism in a measurability context is a measurable map between carrier spaces. -/
structure Hom (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj) : Type u where
  /-- The underlying function. -/
  toFun : Ctx.Carrier X → Ctx.Carrier Y
  /-- Measurability of the underlying function. -/
  measurable' : Measurable toFun

/-- `FunLike` instance for `MeasurabilityBase.Hom`. -/
instance instFunLikeHom (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj) :
    FunLike (Ctx.Hom X Y) (Ctx.Carrier X) (Ctx.Carrier Y) where
  coe := Hom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

namespace Hom

/-- Extensionality for `MeasurabilityBase.Hom`. -/
@[ext]
theorem ext {Ctx : MeasurabilityBase.{u}} {X Y : Ctx.Obj} {f g : Ctx.Hom X Y}
    (h : ∀ r : Ctx.Carrier X, f r = g r) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a constructed `MeasurabilityBase.Hom`. -/
@[simp]
theorem coe_mk {Ctx : MeasurabilityBase.{u}} {X Y : Ctx.Obj}
    (f : Ctx.Carrier X → Ctx.Carrier Y) (hf : Measurable f) :
    ((⟨f, hf⟩ : Ctx.Hom X Y) : Ctx.Carrier X → Ctx.Carrier Y) = f := rfl

/-- Every `MeasurabilityBase.Hom` is measurable. -/
theorem measurable {Ctx : MeasurabilityBase.{u}} {X Y : Ctx.Obj} (f : Ctx.Hom X Y) :
    Measurable f :=
  f.measurable'

/-- View a morphism in `Ctx` as a morphism in `MeasCat`. -/
def toMeasCat {Ctx : MeasurabilityBase.{u}} {X Y : Ctx.Obj} (f : Ctx.Hom X Y) :
    MeasCat.of (Ctx.Carrier X) ⟶ MeasCat.of (Ctx.Carrier Y) :=
  ⟨f.toFun, f.measurable'⟩

/-- Unfolding identity for `MeasurabilityBase.Hom.toMeasCat`. -/
theorem toMeasCat_def {Ctx : MeasurabilityBase.{u}} {X Y : Ctx.Obj} (f : Ctx.Hom X Y) :
    f.toMeasCat = ⟨f.toFun, f.measurable'⟩ := by
  rfl

end Hom

/-- Small category structure on `Ctx.Obj` with measurable maps between carriers as morphisms. -/
instance instCategoryObj (Ctx : MeasurabilityBase.{u}) : Category.{u} Ctx.Obj where
  Hom X Y := Ctx.Hom X Y
  id _ := ⟨_root_.id, measurable_id⟩
  comp f g := ⟨g ∘ f, g.measurable.comp f.measurable⟩
  id_comp _ := Hom.ext fun _ ↦ rfl
  comp_id _ := Hom.ext fun _ ↦ rfl
  assoc _ _ _ := Hom.ext fun _ ↦ rfl

/-- The identity morphism in `Ctx.Obj` has underlying function `id`. -/
@[simp]
theorem id_hom_apply {Ctx : MeasurabilityBase.{u}} (X : Ctx.Obj) (r : Ctx.Carrier X) :
    Hom.toFun (𝟙 X) r = r := rfl

/-- Evaluation of a composite morphism in `Ctx.Obj`. -/
@[simp]
theorem comp_hom_apply {Ctx : MeasurabilityBase.{u}} {X Y Z : Ctx.Obj}
    (f : X ⟶ Y) (g : Y ⟶ Z) (r : Ctx.Carrier X) :
    Hom.toFun (f ≫ g) r = Hom.toFun g (Hom.toFun f r) := rfl

/-- The trivial one-object measurability context in an arbitrary universe `u`. -/
@[expose]
def unit : MeasurabilityBase.{u} where
  Obj := PUnit.{u + 1}
  Carrier _ := PUnit.{u + 1}
  meas _ := inferInstance
  nonempty _ := ⟨PUnit.unit⟩
  zero := PUnit.unit
  uniqueZero := inferInstance
  prod _ _ := PUnit.unit
  prodEquiv _ _ := MeasurableEquiv.punitProd.symm

/-- Unfolding identity for `MeasurabilityBase.unit`. -/
theorem unit_def :
    MeasurabilityBase.unit.{u} =
      { Obj := PUnit.{u + 1}
        Carrier := fun _ ↦ PUnit.{u + 1}
        meas := fun _ ↦ inferInstance
        nonempty := fun _ ↦ ⟨PUnit.unit⟩
        zero := PUnit.unit
        uniqueZero := inferInstance
        prod := fun _ _ ↦ PUnit.unit
        prodEquiv := fun _ _ ↦ MeasurableEquiv.punitProd.symm } := rfl

/-- Canonical measurable equivalence splitting `Fin (m + n) → ℝ` into
`(Fin m → ℝ) × (Fin n → ℝ)`. -/
def euclidProdEquiv (m n : ℕ) : (Fin (m + n) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin n → ℝ) where
  toFun v := (fun i ↦ v (Fin.castAdd n i), fun j ↦ v (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv v := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j
  right_inv p := by
    ext i
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 i
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd n i)).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.natAdd m j))
  measurable_invFun := by
    refine Measurable.of_eval fun k ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · change Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2 (Fin.castAdd n i)
      have h : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2 (Fin.castAdd n i)) =
          (fun f : Fin m → ℝ ↦ f i) ∘ Prod.fst :=
        funext fun p ↦ Fin.append_left p.1 p.2 i
      rw [h]
      exact (measurable_pi_apply i).comp measurable_fst
    · change Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2 (Fin.natAdd m j)
      have h : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2 (Fin.natAdd m j)) =
          (fun f : Fin n → ℝ ↦ f j) ∘ Prod.snd :=
        funext fun p ↦ Fin.append_right p.1 p.2 j
      rw [h]
      exact (measurable_pi_apply j).comp measurable_snd

/-- Evaluation of `MeasurabilityBase.euclidProdEquiv`. -/
@[simp]
theorem euclidProdEquiv_apply (m n : ℕ) (v : Fin (m + n) → ℝ) :
    euclidProdEquiv m n v = (fun i ↦ v (Fin.castAdd n i), fun j ↦ v (Fin.natAdd m j)) := by
  rfl

/-- The Euclidean measurability context with objects `ℕ` and carriers `Fin n → ℝ`. -/
@[expose]
def euclid : MeasurabilityBase.{0} where
  Obj := ℕ
  Carrier n := Fin n → ℝ
  meas _ := inferInstance
  nonempty _ := ⟨fun _ ↦ 0⟩
  zero := 0
  uniqueZero := inferInstance
  prod m n := m + n
  prodEquiv := euclidProdEquiv

/-- Unfolding identity for `MeasurabilityBase.euclid`. -/
theorem euclid_def :
    MeasurabilityBase.euclid =
      { Obj := ℕ
        Carrier := fun n ↦ Fin n → ℝ
        meas := fun _ ↦ inferInstance
        nonempty := fun _ ↦ ⟨fun _ ↦ 0⟩
        zero := 0
        uniqueZero := inferInstance
        prod := fun m n ↦ m + n
        prodEquiv := euclidProdEquiv } := rfl

end MeasurabilityBase

/-! ### 2. Measurability Structures on Positive Cones -/

/-- A measurability structure on a positive cone `P` over a measurability context `Ctx` consists
of families of unit-ball-bounded, pointwise measurable dual-cone tests indexed by arities `X`,
closed under measurable precomposition, separating points, and recovering the cone norm. -/
structure MeasurabilityStructure (Ctx : MeasurabilityBase.{u}) (P : Type u)
    [Order.PositiveCone P] : Type u where
  /-- The family of measurability tests of arity `X`. -/
  tests : ∀ X : Ctx.Obj, Set (Ctx.Carrier X → Order.ConeDual P)
  /-- Every test takes values at most `1` on the closed unit ball. -/
  le_one_of_mem_unitBall :
    ∀ {X : Ctx.Obj} {m : Ctx.Carrier X → Order.ConeDual P}, m ∈ tests X →
      ∀ r : Ctx.Carrier X, ∀ x ∈ Order.unitBall P, m r x ≤ 1
  /-- Evaluating any test at a point of the closed unit ball yields a measurable function. -/
  measurable_eval_of_mem_unitBall :
    ∀ {X : Ctx.Obj} {m : Ctx.Carrier X → Order.ConeDual P}, m ∈ tests X →
      ∀ x ∈ Order.unitBall P, Measurable fun r : Ctx.Carrier X ↦ m r x
  /-- Measurability tests are closed under precomposition with measurable maps. -/
  comp_mem :
    ∀ {X Y : Ctx.Obj} {m : Ctx.Carrier X → Order.ConeDual P}, m ∈ tests X →
      ∀ {φ : Ctx.Carrier Y → Ctx.Carrier X}, Measurable φ →
        (fun s ↦ m (φ s)) ∈ tests Y
  /-- Arity-zero tests separate points of `P`. -/
  sep :
    ∀ x₁ x₂ : P, (∀ m ∈ tests Ctx.zero, m default x₁ = m default x₂) → x₁ = x₂
  /-- The cone norm is recovered as the supremum of normalized arity-zero tests. -/
  norm_eq_sSup :
    ∀ x : P, coneNorm x =
      sSup { r : ℝ≥0 | ∃ m ∈ tests Ctx.zero, m default ≠ 0 ∧
        r = m default x / Order.coneDualNorm (m default) }

namespace MeasurabilityStructure

section Api
variable {Ctx : MeasurabilityBase.{u}} {P : Type u} [Order.PositiveCone P]

/-- Every measurability test takes values in the closed dual unit ball. -/
theorem coneDualNorm_le_one (M : MeasurabilityStructure Ctx P) {X : Ctx.Obj}
    {m : Ctx.Carrier X → Order.ConeDual P} (hm : m ∈ M.tests X) (r : Ctx.Carrier X) :
    Order.coneDualNorm (m r) ≤ 1 :=
  Order.coneDualNorm_le_of_forall_unitBall (M.le_one_of_mem_unitBall hm r)

/-- The image of the closed unit ball under any value of a measurability test is bounded above. -/
theorem bddAbove_image_unitBall (M : MeasurabilityStructure Ctx P) {X : Ctx.Obj}
    {m : Ctx.Carrier X → Order.ConeDual P} (hm : m ∈ M.tests X) (r : Ctx.Carrier X) :
    BddAbove ((m r) '' Order.unitBall P) :=
  ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact M.le_one_of_mem_unitBall hm r x hx⟩

/-- Every value of a measurability test is bounded by the cone norm. -/
theorem apply_le_coneNorm (M : MeasurabilityStructure Ctx P) {X : Ctx.Obj}
    {m : Ctx.Carrier X → Order.ConeDual P} (hm : m ∈ M.tests X)
    (r : Ctx.Carrier X) (x : P) : m r x ≤ coneNorm x := by
  calc
    m r x ≤ Order.coneDualNorm (m r) * coneNorm x :=
      Order.apply_le_coneDualNorm_mul (M.bddAbove_image_unitBall hm r) x
    _ ≤ 1 * coneNorm x := mul_le_mul_left (M.coneDualNorm_le_one hm r) _
    _ = coneNorm x := one_mul _

/-- Normalized evaluation of any nonzero test value is bounded above by the cone norm. -/
theorem div_coneDualNorm_le_coneNorm (M : MeasurabilityStructure Ctx P) {X : Ctx.Obj}
    {m : Ctx.Carrier X → Order.ConeDual P} (hm : m ∈ M.tests X)
    (r : Ctx.Carrier X) (h0 : m r ≠ 0) (x : P) :
    m r x / Order.coneDualNorm (m r) ≤ coneNorm x := by
  have hb := M.bddAbove_image_unitBall hm r
  have hpos : 0 < Order.coneDualNorm (m r) := Order.coneDualNorm_pos_of_ne_zero hb h0
  rw [div_le_iff₀ hpos, mul_comm]
  exact Order.apply_le_coneDualNorm_mul hb x

/-- Evaluating any measurability test at an arbitrary cone element yields a measurable map. -/
theorem measurable_eval (M : MeasurabilityStructure Ctx P) {X : Ctx.Obj}
    {m : Ctx.Carrier X → Order.ConeDual P} (hm : m ∈ M.tests X) (x : P) :
    Measurable fun r : Ctx.Carrier X ↦ m r x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hc0 : coneNorm x ≠ 0 := mt Order.coneNorm_eq_zero_iff.mp hx
    let c : ℝ≥0 := coneNorm x
    let y : P := c⁻¹ • x
    have hy : y ∈ Order.unitBall P := by
      simp [y, c, inv_mul_cancel₀ hc0]
    have hxy : c • y = x := by
      simp [y, c, smul_smul, mul_inv_cancel₀ hc0]
    have hmeas : Measurable fun r : Ctx.Carrier X ↦ c * m r y :=
      (M.measurable_eval_of_mem_unitBall hm y hy).const_mul c
    have heq : (fun r : Ctx.Carrier X ↦ m r x) = fun r : Ctx.Carrier X ↦ c * m r y := by
      funext r
      calc
        m r x = m r (c • y) := by rw [hxy]
        _ = c * m r y := (m r).map_smul c y
    rw [heq]
    exact hmeas

/-- Any arity-zero test lifts to a constant test at every arity `X`. -/
theorem const_zero_mem (M : MeasurabilityStructure Ctx P) {X : Ctx.Obj}
    {m : Ctx.Carrier Ctx.zero → Order.ConeDual P} (hm : m ∈ M.tests Ctx.zero) :
    (fun (_ : Ctx.Carrier X) ↦ m default) ∈ M.tests X :=
  M.comp_mem hm (Ctx.measurable_toZero X)

/-- For every nonzero `x : P` and `ε > 0`, some nonzero arity-zero test approximates `coneNorm x`
within `ε` after normalization. -/
theorem norm_le_div_add_of_pos (M : MeasurabilityStructure Ctx P) {x : P} (hx : x ≠ 0)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ m ∈ M.tests Ctx.zero, m default ≠ 0 ∧
      coneNorm x ≤ m default x / Order.coneDualNorm (m default) + ε := by
  let S : Set ℝ≥0 :=
    { r : ℝ≥0 | ∃ m ∈ M.tests Ctx.zero, m default ≠ 0 ∧
      r = m default x / Order.coneDualNorm (m default) }
  have hnorm : coneNorm x = sSup S := M.norm_eq_sSup x
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, csSup_empty] at hnorm
    exact hx (Order.coneNorm_eq_zero_iff.mp hnorm)
  by_cases hle : coneNorm x ≤ ε
  · rcases hne with ⟨_, m, hm, h0, rfl⟩
    exact ⟨m, hm, h0, hle.trans le_add_self⟩
  · push Not at hle
    have hlt : coneNorm x - ε < sSup S := by
      rw [← hnorm]
      exact tsub_lt_self (Order.coneNorm_pos_iff.mpr hx) hε
    rcases exists_lt_of_lt_csSup hne hlt with ⟨_, ⟨m, hm, h0, rfl⟩, hr⟩
    refine ⟨m, hm, h0, ?_⟩
    have hcancel : coneNorm x - ε + ε = coneNorm x := tsub_add_cancel_of_le hle.le
    rw [← hcancel]
    exact add_le_add_left hr.le ε

/-- Conversely, a family of unit-ball-bounded arity-zero tests approximating `coneNorm x` within
every `ε > 0` for all `x ≠ 0` recovers `coneNorm x` as a supremum for every `x : P`. -/
theorem norm_eq_sSup_of_forall_pos
    {tests₀ : Set (Ctx.Carrier Ctx.zero → Order.ConeDual P)}
    (hle : ∀ m ∈ tests₀, ∀ x ∈ Order.unitBall P, m default x ≤ 1)
    (happrox : ∀ x : P, x ≠ 0 → ∀ ε : ℝ≥0, 0 < ε →
      ∃ m ∈ tests₀, m default ≠ 0 ∧
        coneNorm x ≤ m default x / Order.coneDualNorm (m default) + ε)
    (x : P) :
    coneNorm x =
      sSup { r : ℝ≥0 | ∃ m ∈ tests₀, m default ≠ 0 ∧
        r = m default x / Order.coneDualNorm (m default) } := by
  let S : Set ℝ≥0 :=
    { r : ℝ≥0 | ∃ m ∈ tests₀, m default ≠ 0 ∧
      r = m default x / Order.coneDualNorm (m default) }
  have hmem_le : ∀ r ∈ S, r ≤ coneNorm x := by
    rintro _ ⟨m, hm, h0, rfl⟩
    have hb : BddAbove ((m default) '' Order.unitBall P) :=
      ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact hle m hm y hy⟩
    have hpos : 0 < Order.coneDualNorm (m default) := Order.coneDualNorm_pos_of_ne_zero hb h0
    rw [div_le_iff₀ hpos, mul_comm]
    exact Order.apply_le_coneDualNorm_mul hb x
  have hbdd : BddAbove S := ⟨coneNorm x, hmem_le⟩
  apply le_antisymm
  · by_cases hx : x = 0
    · subst hx
      simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases happrox x hx ε hε with ⟨m, hm, h0, hxm⟩
      have hrmem : m default x / Order.coneDualNorm (m default) ∈ S := ⟨m, hm, h0, rfl⟩
      exact hxm.trans (add_le_add_left (le_csSup hbdd hrmem) ε)
  · exact csSup_le' hmem_le

end Api

end MeasurabilityStructure

/-! ### 3. Bundled Measurable Cones -/

/-- A bundled measurable cone over a measurability context `Ctx`. -/
structure MeasurableCone (Ctx : MeasurabilityBase.{u}) : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The positive cone structure on `carrier`. -/
  [cone : Order.PositiveCone carrier]
  /-- The measurability structure on `carrier`. -/
  ms : MeasurabilityStructure Ctx carrier

/-- Coercion from a `MeasurableCone` to its underlying carrier type. -/
instance instCoeSortMeasurableCone (Ctx : MeasurabilityBase.{u}) :
    CoeSort (MeasurableCone Ctx) (Type u) :=
  ⟨MeasurableCone.carrier⟩

/-- The `Order.PositiveCone` instance on the carrier of a `MeasurableCone`. -/
instance instPositiveConeMeasurableCone {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) : Order.PositiveCone B :=
  B.cone

namespace MeasurableCone

/-- Construct a bundled `MeasurableCone` from a positive cone and a measurability structure. -/
@[expose]
def of {Ctx : MeasurabilityBase.{u}} (P : Type u) [Order.PositiveCone P]
    (ms : MeasurabilityStructure Ctx P) : MeasurableCone Ctx :=
  ⟨P, ms⟩

/-- Unfolding identity for `MeasurableCone.of`. -/
theorem of_def {Ctx : MeasurabilityBase.{u}} (P : Type u) [Order.PositiveCone P]
    (ms : MeasurabilityStructure Ctx P) :
    MeasurableCone.of P ms = ⟨P, ms⟩ := rfl

/-- The underlying type of `MeasurableCone.of P ms` is `P`. -/
@[simp]
theorem coe_of {Ctx : MeasurabilityBase.{u}} (P : Type u) [Order.PositiveCone P]
    (ms : MeasurabilityStructure Ctx P) :
    (MeasurableCone.of P ms : Type u) = P := rfl

/-- The measurability structure of `MeasurableCone.of P ms` is `ms`. -/
@[simp]
theorem ms_of {Ctx : MeasurabilityBase.{u}} (P : Type u) [Order.PositiveCone P]
    (ms : MeasurabilityStructure Ctx P) :
    (MeasurableCone.of P ms).ms = ms := rfl

end MeasurableCone

/-! ### 4. Measurable Paths -/

section IsMeasurablePathSection
variable {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx}

/-- A map `γ : Ctx.Carrier X → B` is a measurable path if its range is cone-bounded and its
pairing `(s, r) ↦ m s (γ r)` is jointly measurable for every test `m ∈ B.ms.tests Y`. -/
def IsMeasurablePath (B : MeasurableCone Ctx) (X : Ctx.Obj) (γ : Ctx.Carrier X → B) : Prop :=
  Order.IsConeBounded (Set.range γ) ∧
    ∀ (Y : Ctx.Obj) (m : Ctx.Carrier Y → Order.ConeDual B), m ∈ B.ms.tests Y →
      Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ p.2)

/-- Unfolding identity for `MeasureTheory.IsMeasurablePath`. -/
theorem isMeasurablePath_def (B : MeasurableCone Ctx) (X : Ctx.Obj)
    (γ : Ctx.Carrier X → B) :
    IsMeasurablePath B X γ =
      (Order.IsConeBounded (Set.range γ) ∧
        ∀ (Y : Ctx.Obj) (m : Ctx.Carrier Y → Order.ConeDual B), m ∈ B.ms.tests Y →
          Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ p.2)) := by
  rfl

/-- Characterization of `MeasureTheory.IsMeasurablePath`. -/
theorem isMeasurablePath_iff {X : Ctx.Obj} {γ : Ctx.Carrier X → B} :
    IsMeasurablePath B X γ ↔
      Order.IsConeBounded (Set.range γ) ∧
        ∀ (Y : Ctx.Obj) (m : Ctx.Carrier Y → Order.ConeDual B), m ∈ B.ms.tests Y →
          Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ p.2) :=
  Iff.rfl

/-- Every measurable path has cone-bounded range. -/
theorem IsMeasurablePath.isConeBounded {X : Ctx.Obj} {γ : Ctx.Carrier X → B}
    (hγ : IsMeasurablePath B X γ) : Order.IsConeBounded (Set.range γ) :=
  hγ.1

/-- Pairing a measurable path with any test yields a jointly measurable function. -/
theorem IsMeasurablePath.measurable_pair {X : Ctx.Obj} {γ : Ctx.Carrier X → B}
    (hγ : IsMeasurablePath B X γ) {Y : Ctx.Obj}
    {m : Ctx.Carrier Y → Order.ConeDual B} (hm : m ∈ B.ms.tests Y) :
    Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ p.2) :=
  hγ.2 Y m hm

/-- Composing a measurable path with an arity-zero test yields a measurable function. -/
theorem IsMeasurablePath.measurable_test_comp {X : Ctx.Obj} {γ : Ctx.Carrier X → B}
    (hγ : IsMeasurablePath B X γ) {m : Ctx.Carrier Ctx.zero → Order.ConeDual B}
    (hm : m ∈ B.ms.tests Ctx.zero) :
    Measurable fun r : Ctx.Carrier X ↦ m default (γ r) :=
  (hγ.2 Ctx.zero m hm).comp (measurable_const.prodMk measurable_id)

/-- Every constant map into a measurable cone is a measurable path. -/
theorem IsMeasurablePath.const (B : MeasurableCone Ctx) (X : Ctx.Obj) (x : B) :
    IsMeasurablePath B X (fun _ ↦ x) := by
  refine ⟨Order.isConeBounded_iff.mpr ⟨coneNorm x, ?_⟩, fun Y m hm ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact le_rfl
  · exact (B.ms.measurable_eval hm x).comp measurable_fst

/-- Precomposing a measurable path with a measurable map yields a measurable path. -/
theorem IsMeasurablePath.precomp {X Y : Ctx.Obj} {γ : Ctx.Carrier X → B}
    (hγ : IsMeasurablePath B X γ) {φ : Ctx.Carrier Y → Ctx.Carrier X} (hφ : Measurable φ) :
    IsMeasurablePath B Y (γ ∘ φ) := by
  refine ⟨hγ.1.subset (Set.range_comp_subset_range φ γ), fun Z m hm ↦ ?_⟩
  exact (hγ.2 Z m hm).comp (measurable_fst.prodMk (hφ.comp measurable_snd))

/-- The pointwise sum of two measurable paths is a measurable path. -/
theorem IsMeasurablePath.add {X : Ctx.Obj} {γ₁ γ₂ : Ctx.Carrier X → B}
    (h₁ : IsMeasurablePath B X γ₁) (h₂ : IsMeasurablePath B X γ₂) :
    IsMeasurablePath B X (fun r ↦ γ₁ r + γ₂ r) := by
  rcases Order.isConeBounded_iff.mp h₁.1 with ⟨c₁, hc₁⟩
  rcases Order.isConeBounded_iff.mp h₂.1 with ⟨c₂, hc₂⟩
  refine ⟨Order.isConeBounded_iff.mpr ⟨c₁ + c₂, ?_⟩, fun Y m hm ↦ ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact (coneNorm_add_le _ _).trans (add_le_add (hc₁ _ ⟨r, rfl⟩) (hc₂ _ ⟨r, rfl⟩))
  · have hsum :
        Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ₁ p.2) + m p.1 (γ₂ p.2) :=
      (h₁.2 Y m hm).add (h₂.2 Y m hm)
    have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ₁ p.2 + γ₂ p.2)) =
        fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ₁ p.2) + m p.1 (γ₂ p.2) :=
      funext fun p ↦ (m p.1).map_add (γ₁ p.2) (γ₂ p.2)
    rw [heq]
    exact hsum

/-- Scaling a measurable path by `a : ℝ≥0` yields a measurable path. -/
theorem IsMeasurablePath.smul {X : Ctx.Obj} {γ : Ctx.Carrier X → B}
    (a : ℝ≥0) (hγ : IsMeasurablePath B X γ) :
    IsMeasurablePath B X (fun r ↦ a • γ r) := by
  rcases Order.isConeBounded_iff.mp hγ.1 with ⟨c, hc⟩
  refine ⟨Order.isConeBounded_iff.mpr ⟨a * c, ?_⟩, fun Y m hm ↦ ?_⟩
  · rintro _ ⟨r, rfl⟩
    rw [coneNorm_smul]
    exact mul_le_mul_right (hc _ ⟨r, rfl⟩) a
  · have hsc : Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ a * m p.1 (γ p.2) :=
      (hγ.2 Y m hm).const_mul a
    have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (a • γ p.2)) =
        fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ a * m p.1 (γ p.2) :=
      funext fun p ↦ (m p.1).map_smul a (γ p.2)
    rw [heq]
    exact hsc

end IsMeasurablePathSection

/-- A bundled measurable path from `Ctx.Carrier X` into a measurable cone `B`. -/
structure MeasurablePath {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx)
    (X : Ctx.Obj) : Type u where
  /-- The underlying function. -/
  toFun : Ctx.Carrier X → B
  /-- Proof that `toFun` is a measurable path. -/
  isMeasurablePath' : IsMeasurablePath B X toFun

/-- `FunLike` instance for `MeasureTheory.MeasurablePath`. -/
instance instFunLikeMeasurablePath {Ctx : MeasurabilityBase.{u}}
    {B : MeasurableCone Ctx} {X : Ctx.Obj} :
    FunLike (MeasurablePath B X) (Ctx.Carrier X) B where
  coe := MeasurablePath.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

namespace MeasurablePath

section Basic
variable {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx} {X Y : Ctx.Obj}

/-- Extensionality for `MeasureTheory.MeasurablePath`. -/
@[ext]
theorem ext {γ₁ γ₂ : MeasurablePath B X} (h : ∀ r : Ctx.Carrier X, γ₁ r = γ₂ r) :
    γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

/-- Evaluation of a constructed `MeasureTheory.MeasurablePath`. -/
@[simp]
theorem coe_mk (γ : Ctx.Carrier X → B) (hγ : IsMeasurablePath B X γ) :
    ((⟨γ, hγ⟩ : MeasurablePath B X) : Ctx.Carrier X → B) = γ := rfl

/-- Coercion agrees with `toFun`. -/
@[simp]
theorem toFun_eq_coe (γ : MeasurablePath B X) : γ.toFun = γ := rfl

/-- Every `MeasureTheory.MeasurablePath` satisfies `MeasureTheory.IsMeasurablePath`. -/
theorem isMeasurablePath (γ : MeasurablePath B X) : IsMeasurablePath B X γ :=
  γ.isMeasurablePath'

/-- Every `MeasureTheory.MeasurablePath` has cone-bounded range. -/
theorem isConeBounded (γ : MeasurablePath B X) : Order.IsConeBounded (Set.range γ) :=
  γ.isMeasurablePath'.1

/-- The cone norms along a measurable path are bounded above in `ℝ≥0`. -/
theorem bddAbove_coneNorm (γ : MeasurablePath B X) :
    BddAbove (Set.range fun r : Ctx.Carrier X ↦ coneNorm (γ r)) := by
  have h := γ.isConeBounded.bddAbove_coneNorm
  rwa [← Set.range_comp] at h

/-- The supremum norm `sup_r coneNorm (γ r)` of a measurable path. -/
noncomputable def pathNorm (γ : MeasurablePath B X) : ℝ≥0 :=
  sSup (Set.range fun r : Ctx.Carrier X ↦ coneNorm (γ r))

/-- Unfolding identity for `MeasurablePath.pathNorm`. -/
theorem pathNorm_def (γ : MeasurablePath B X) :
    γ.pathNorm = sSup (Set.range fun r : Ctx.Carrier X ↦ coneNorm (γ r)) := by
  rfl

/-- The pointwise cone norm of a measurable path is bounded above by its `pathNorm`. -/
theorem coneNorm_apply_le_pathNorm (γ : MeasurablePath B X) (r : Ctx.Carrier X) :
    coneNorm (γ r) ≤ γ.pathNorm :=
  le_csSup γ.bddAbove_coneNorm ⟨r, rfl⟩

/-- Any uniform pointwise norm bound bounds `MeasurablePath.pathNorm`. -/
theorem pathNorm_le_of_forall {γ : MeasurablePath B X} {c : ℝ≥0}
    (h : ∀ r : Ctx.Carrier X, coneNorm (γ r) ≤ c) : γ.pathNorm ≤ c := by
  rw [pathNorm_def]
  exact csSup_le' (by rintro _ ⟨r, rfl⟩; exact h r)

/-- Composing a bundled measurable path with an arity-zero test yields a measurable map. -/
theorem measurable_test_comp (γ : MeasurablePath B X)
    {m : Ctx.Carrier Ctx.zero → Order.ConeDual B} (hm : m ∈ B.ms.tests Ctx.zero) :
    Measurable fun r : Ctx.Carrier X ↦ m default (γ r) :=
  γ.isMeasurablePath.measurable_test_comp hm

end Basic

/-- The constant measurable path at `x : B`. -/
@[expose]
def const {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx) (X : Ctx.Obj) (x : B) :
    MeasurablePath B X where
  toFun := fun _ ↦ x
  isMeasurablePath' := IsMeasurablePath.const B X x

/-- Unfolding identity for `MeasurablePath.const`. -/
theorem const_def {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx) (X : Ctx.Obj)
    (x : B) :
    MeasurablePath.const B X x = ⟨fun _ ↦ x, IsMeasurablePath.const B X x⟩ := rfl

/-- Evaluation of `MeasurablePath.const`. -/
@[simp]
theorem const_apply {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx) (X : Ctx.Obj)
    (x : B) (r : Ctx.Carrier X) :
    MeasurablePath.const B X x r = x := rfl

/-- The `pathNorm` of a constant path equals the cone norm of its value. -/
@[simp]
theorem pathNorm_const {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx) (X : Ctx.Obj)
    (x : B) :
    (MeasurablePath.const B X x).pathNorm = coneNorm x := by
  apply le_antisymm
  · exact pathNorm_le_of_forall fun _ ↦ le_rfl
  · obtain ⟨r₀⟩ := Ctx.nonempty X
    exact coneNorm_apply_le_pathNorm (MeasurablePath.const B X x) r₀

/-- Precomposition of a measurable path with a measurable map `φ`. -/
@[expose]
def precomp {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx} {X Y : Ctx.Obj}
    (γ : MeasurablePath B X) (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ) :
    MeasurablePath B Y where
  toFun := γ ∘ φ
  isMeasurablePath' := γ.isMeasurablePath.precomp hφ

/-- Unfolding identity for `MeasurablePath.precomp`. -/
theorem precomp_def {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx} {X Y : Ctx.Obj}
    (γ : MeasurablePath B X) (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ) :
    γ.precomp φ hφ = ⟨γ ∘ φ, γ.isMeasurablePath.precomp hφ⟩ := rfl

/-- Evaluation of `MeasurablePath.precomp`. -/
@[simp]
theorem precomp_apply {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx} {X Y : Ctx.Obj}
    (γ : MeasurablePath B X) (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
    (s : Ctx.Carrier Y) :
    γ.precomp φ hφ s = γ (φ s) := rfl

end MeasurablePath

/-! ### 5. Morphisms and Category of Measurable Cones -/

/-- A morphism of measurable cones is a norm-contractive $\omega$-continuous linear map that
preserves measurable paths at every arity. -/
structure MeasurableConeHom {Ctx : MeasurabilityBase.{u}} (B C : MeasurableCone Ctx)
    extends Order.ConeHom B C where
  /-- Post-composition preserves measurable paths at every arity. -/
  map_measurablePath' :
    ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → B),
      IsMeasurablePath B X γ → IsMeasurablePath C X (toFun ∘ γ)

/-- `FunLike` instance for `MeasureTheory.MeasurableConeHom`. -/
instance instFunLikeMeasurableConeHom {Ctx : MeasurabilityBase.{u}}
    {B C : MeasurableCone Ctx} : FunLike (MeasurableConeHom B C) B C where
  coe f := f.toConeHom.toConeLinearMap.toFun
  coe_injective f g h := by
    cases f with
    | mk f' hf =>
      cases g with
      | mk g' hg =>
        have hfg : f' = g' := DFunLike.coe_injective h
        subst hfg
        rfl

namespace MeasurableConeHom

section Basic
variable {Ctx : MeasurabilityBase.{u}} {B C D : MeasurableCone Ctx}

/-- Extensionality for `MeasureTheory.MeasurableConeHom`. -/
@[ext]
theorem ext {f g : MeasurableConeHom B C} (h : ∀ x : B, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion through `toConeHom` agrees with direct coercion. -/
@[simp]
theorem coe_toConeHom (f : MeasurableConeHom B C) : (f.toConeHom : B → C) = f := rfl

/-- Evaluation of a constructed `MeasureTheory.MeasurableConeHom`. -/
@[simp]
theorem coe_mk (f : Order.ConeHom B C)
    (hpath : ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → B),
      IsMeasurablePath B X γ → IsMeasurablePath C X (f ∘ γ)) :
    ((⟨f, hpath⟩ : MeasurableConeHom B C) : B → C) = f := rfl

/-- A measurable cone morphism preserves `0`. -/
@[simp]
theorem map_zero (f : MeasurableConeHom B C) : f 0 = 0 :=
  f.toConeHom.map_zero

/-- A measurable cone morphism preserves addition. -/
@[simp]
theorem map_add (f : MeasurableConeHom B C) (x y : B) : f (x + y) = f x + f y :=
  f.toConeHom.map_add x y

/-- A measurable cone morphism preserves `ℝ≥0`-scalar multiplication. -/
@[simp]
theorem map_smul (f : MeasurableConeHom B C) (a : ℝ≥0) (x : B) : f (a • x) = a • f x :=
  f.toConeHom.map_smul a x

/-- Every `MeasureTheory.MeasurableConeHom` is $\omega$-continuous. -/
theorem omegaContinuous (f : MeasurableConeHom B C) : Order.IsOmegaContinuous f :=
  f.toConeHom.omegaContinuous

/-- Every `MeasureTheory.MeasurableConeHom` is monotone. -/
theorem monotone (f : MeasurableConeHom B C) : Monotone f :=
  f.toConeHom.monotone

/-- Every `MeasureTheory.MeasurableConeHom` is norm-contractive. -/
theorem coneNorm_le (f : MeasurableConeHom B C) (x : B) :
    coneNorm (f x) ≤ coneNorm x :=
  f.toConeHom.coneNorm_le x

/-- Every `MeasureTheory.MeasurableConeHom` preserves measurable paths. -/
theorem map_isMeasurablePath (f : MeasurableConeHom B C) {X : Ctx.Obj}
    {γ : Ctx.Carrier X → B} (hγ : IsMeasurablePath B X γ) :
    IsMeasurablePath C X (f ∘ γ) :=
  f.map_measurablePath' X γ hγ

/-- Post-composition of a bundled measurable path with a `MeasurableConeHom`. -/
@[expose]
def mapPath (f : MeasurableConeHom B C) {X : Ctx.Obj} (γ : MeasurablePath B X) :
    MeasurablePath C X where
  toFun := f ∘ γ
  isMeasurablePath' := f.map_isMeasurablePath γ.isMeasurablePath

/-- Unfolding identity for `MeasurableConeHom.mapPath`. -/
theorem mapPath_def (f : MeasurableConeHom B C) {X : Ctx.Obj} (γ : MeasurablePath B X) :
    f.mapPath γ = ⟨f ∘ γ, f.map_isMeasurablePath γ.isMeasurablePath⟩ := rfl

/-- Evaluation of `MeasurableConeHom.mapPath`. -/
@[simp]
theorem mapPath_apply (f : MeasurableConeHom B C) {X : Ctx.Obj} (γ : MeasurablePath B X)
    (r : Ctx.Carrier X) : f.mapPath γ r = f (γ r) := rfl

end Basic

/-- The identity morphism on a measurable cone `B`. -/
@[expose]
def id {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx) : MeasurableConeHom B B where
  toConeHom := Order.ConeHom.id B
  map_measurablePath' _ _ hγ := hγ

/-- Unfolding identity for `MeasurableConeHom.id`. -/
theorem id_def {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx) :
    MeasurableConeHom.id B = ⟨Order.ConeHom.id B, fun _ _ hγ ↦ hγ⟩ := rfl

section Comp
variable {Ctx : MeasurabilityBase.{u}} {B C D E : MeasurableCone Ctx}

/-- Evaluation of `MeasurableConeHom.id`. -/
@[simp]
theorem id_apply (x : B) : MeasurableConeHom.id B x = x := rfl

/-- Composition of morphisms of measurable cones. -/
@[expose]
def comp (g : MeasurableConeHom C D) (f : MeasurableConeHom B C) :
    MeasurableConeHom B D where
  toConeHom := g.toConeHom.comp f.toConeHom
  map_measurablePath' _ _ hγ := g.map_isMeasurablePath (f.map_isMeasurablePath hγ)

/-- Unfolding identity for `MeasurableConeHom.comp`. -/
theorem comp_def (g : MeasurableConeHom C D) (f : MeasurableConeHom B C) :
    g.comp f =
      ⟨g.toConeHom.comp f.toConeHom,
        fun _ _ hγ ↦ g.map_isMeasurablePath (f.map_isMeasurablePath hγ)⟩ := rfl

/-- Evaluation of `MeasurableConeHom.comp`. -/
@[simp]
theorem comp_apply (g : MeasurableConeHom C D) (f : MeasurableConeHom B C) (x : B) :
    g.comp f x = g (f x) := rfl

/-- Composing with `id` on the right is the identity. -/
@[simp]
theorem comp_id (f : MeasurableConeHom B C) : f.comp (MeasurableConeHom.id B) = f := by
  ext x; rfl

/-- Composing with `id` on the left is the identity. -/
@[simp]
theorem id_comp (f : MeasurableConeHom B C) : (MeasurableConeHom.id C).comp f = f := by
  ext x; rfl

/-- Composition of `MeasureTheory.MeasurableConeHom`s is associative. -/
theorem comp_assoc (h : MeasurableConeHom D E) (g : MeasurableConeHom C D)
    (f : MeasurableConeHom B C) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

end Comp

/-- The zero morphism between measurable cones. -/
@[expose]
def zero {Ctx : MeasurabilityBase.{u}} (B C : MeasurableCone Ctx) :
    MeasurableConeHom B C where
  toConeHom := Order.ConeHom.zero B C
  map_measurablePath' X _ _ := IsMeasurablePath.const C X 0

/-- Unfolding identity for `MeasurableConeHom.zero`. -/
theorem zero_def {Ctx : MeasurabilityBase.{u}} (B C : MeasurableCone Ctx) :
    MeasurableConeHom.zero B C =
      ⟨Order.ConeHom.zero B C, fun X _ _ ↦ IsMeasurablePath.const C X 0⟩ := rfl

section ZeroApi
variable {Ctx : MeasurabilityBase.{u}} {B C : MeasurableCone Ctx}

/-- Evaluation of `MeasurableConeHom.zero`. -/
@[simp]
theorem zero_apply (x : B) : MeasurableConeHom.zero B C x = 0 := rfl

/-- `Zero` instance on `MeasureTheory.MeasurableConeHom`. -/
instance instZero : Zero (MeasurableConeHom B C) :=
  ⟨MeasurableConeHom.zero B C⟩

/-- Evaluation of `0 : MeasurableConeHom B C`. -/
@[simp]
theorem zero_coe_apply (x : B) : (0 : MeasurableConeHom B C) x = 0 := rfl

end ZeroApi

end MeasurableConeHom

/-- Category structure on `MeasurableCone Ctx` with `MeasurableConeHom` as morphisms. -/
instance instCategoryMeasurableCone (Ctx : MeasurabilityBase.{u}) :
    Category.{u} (MeasurableCone Ctx) where
  Hom B C := MeasurableConeHom B C
  id B := MeasurableConeHom.id B
  comp f g := g.comp f
  id_comp _ := MeasurableConeHom.comp_id _
  comp_id _ := MeasurableConeHom.id_comp _
  assoc _ _ _ := (MeasurableConeHom.comp_assoc _ _ _).symm

namespace MeasurableCone

/-- Evaluation of the identity morphism in `MeasurableCone Ctx`. -/
@[simp]
theorem id_coe_apply {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx) (x : B) :
    DFunLike.coe (F := MeasurableConeHom B B) (𝟙 B) x = x := rfl

/-- Evaluation of a composite morphism in `MeasurableCone Ctx`. -/
@[simp]
theorem comp_coe_apply {Ctx : MeasurabilityBase.{u}} {B C D : MeasurableCone Ctx}
    (f : B ⟶ C) (g : C ⟶ D) (x : B) :
    DFunLike.coe (F := MeasurableConeHom B D) (f ≫ g) x =
      DFunLike.coe (F := MeasurableConeHom C D) g
        (DFunLike.coe (F := MeasurableConeHom B C) f x) := rfl

/-- Pointwise extensionality for morphisms in `MeasurableCone Ctx`. -/
theorem hom_ext {Ctx : MeasurabilityBase.{u}} {B C : MeasurableCone Ctx}
    {f g : B ⟶ C}
    (h : ∀ x : B,
      DFunLike.coe (F := MeasurableConeHom B C) f x =
        DFunLike.coe (F := MeasurableConeHom B C) g x) : f = g :=
  MeasurableConeHom.ext h

end MeasurableCone

/-! ### 6. Canonical Universe-Polymorphic Instances and Non-Vacuity Witnesses -/

/-- The canonical evaluation functional `x ↦ x.down` on `Order.ULiftCone.{u} ℝ≥0`. -/
def uliftNNRealEval : Order.ConeDual (Order.ULiftCone.{u} ℝ≥0) where
  toFun x := x.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := by
    rw [Order.isOmegaContinuous_cone_iff]
    refine ⟨fun _ _ h ↦ h, fun u _ _ s hs ↦ ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact hs.1 ⟨n, rfl⟩
    · intro y hy
      exact hs.2 (by rintro _ ⟨n, rfl⟩; exact hy ⟨n, rfl⟩)

/-- Unfolding identity for `MeasureTheory.uliftNNRealEval`. -/
theorem uliftNNRealEval_def :
    (uliftNNRealEval.{u} : Order.ULiftCone.{u} ℝ≥0 → ℝ≥0) = Order.ULiftCone.down := by
  rfl

/-- Evaluation of `MeasureTheory.uliftNNRealEval`. -/
@[simp]
theorem uliftNNRealEval_apply (x : Order.ULiftCone.{u} ℝ≥0) :
    uliftNNRealEval.{u} x = x.down := by
  rfl

/-- The dual cone norm of `MeasureTheory.uliftNNRealEval` is `1`. -/
@[simp]
theorem coneDualNorm_uliftNNRealEval :
    Order.coneDualNorm uliftNNRealEval.{u} = 1 := by
  apply le_antisymm
  · refine Order.coneDualNorm_le_of_forall_unitBall fun x hx ↦ ?_
    simpa [Order.mem_unitBall_iff] using hx
  · rw [Order.coneDualNorm_def]
    have hbdd : BddAbove (uliftNNRealEval.{u} '' Order.unitBall (Order.ULiftCone.{u} ℝ≥0)) :=
      ⟨1, by rintro _ ⟨x, hx, rfl⟩; simpa [Order.mem_unitBall_iff] using hx⟩
    have h1 : (Order.ULiftCone.up (1 : ℝ≥0) : Order.ULiftCone.{u} ℝ≥0) ∈
        Order.unitBall (Order.ULiftCone.{u} ℝ≥0) := by
      simp [Order.mem_unitBall_iff]
    exact le_csSup hbdd ⟨Order.ULiftCone.up 1, h1, rfl⟩

/-- `MeasureTheory.uliftNNRealEval` is nonzero. -/
theorem uliftNNRealEval_ne_zero : uliftNNRealEval.{u} ≠ 0 := by
  intro h
  have h1 : uliftNNRealEval.{u} (Order.ULiftCone.up (1 : ℝ≥0)) = 0 := by
    rw [h]
    rfl
  exact one_ne_zero h1

/-- Canonical measurability structure on `Order.ULiftCone.{u} ℝ≥0` whose tests at every arity
consist of the constant family `fun _ ↦ uliftNNRealEval`. -/
def unitMeasurabilityStructure (Ctx : MeasurabilityBase.{u}) :
    MeasurabilityStructure Ctx (Order.ULiftCone.{u} ℝ≥0) where
  tests _ := {fun _ ↦ uliftNNRealEval.{u}}
  le_one_of_mem_unitBall hm _ x hx := by
    rcases Set.mem_singleton_iff.mp hm with rfl
    simpa [Order.mem_unitBall_iff] using hx
  measurable_eval_of_mem_unitBall hm x _ := by
    rcases Set.mem_singleton_iff.mp hm with rfl
    exact measurable_const
  comp_mem hm := by
    intro _ _
    rcases Set.mem_singleton_iff.mp hm with rfl
    exact Set.mem_singleton _
  sep x₁ x₂ h := by
    have hEq := h (fun _ ↦ uliftNNRealEval.{u}) (Set.mem_singleton _)
    exact Order.ULiftCone.ext hEq
  norm_eq_sSup x := by
    have hset :
        { r : ℝ≥0 | ∃ m ∈ ({fun _ ↦ uliftNNRealEval.{u}} :
            Set (Ctx.Carrier Ctx.zero → Order.ConeDual (Order.ULiftCone.{u} ℝ≥0))),
            m default ≠ 0 ∧ r = m default x / Order.coneDualNorm (m default) } = {x.down} := by
      ext r
      simp [uliftNNRealEval_ne_zero]
    rw [hset, csSup_singleton]
    rfl

/-- Characterization of the test families of `MeasureTheory.unitMeasurabilityStructure`. -/
@[simp]
theorem unitMeasurabilityStructure_tests (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    (unitMeasurabilityStructure Ctx).tests X = {fun _ ↦ uliftNNRealEval.{u}} := by
  rfl

/-- The canonical unit measurable cone on `Order.ULiftCone.{u} ℝ≥0` over `Ctx`. -/
@[expose]
def unitMeasurableCone (Ctx : MeasurabilityBase.{u}) : MeasurableCone Ctx :=
  MeasurableCone.of (Order.ULiftCone.{u} ℝ≥0) (unitMeasurabilityStructure Ctx)

/-- Unfolding identity for `MeasureTheory.unitMeasurableCone`. -/
theorem unitMeasurableCone_def (Ctx : MeasurabilityBase.{u}) :
    unitMeasurableCone Ctx =
      MeasurableCone.of (Order.ULiftCone.{u} ℝ≥0) (unitMeasurabilityStructure Ctx) := rfl

/-- The underlying type of `MeasureTheory.unitMeasurableCone Ctx` is `Order.ULiftCone.{u} ℝ≥0`. -/
@[simp]
theorem unitMeasurableCone_carrier (Ctx : MeasurabilityBase.{u}) :
    (unitMeasurableCone Ctx : Type u) = Order.ULiftCone.{u} ℝ≥0 := rfl

/-- Canonical measurability structure on `Order.ZeroCone.{u}` with empty test families. -/
def zeroMeasurabilityStructure (Ctx : MeasurabilityBase.{u}) :
    MeasurabilityStructure Ctx Order.ZeroCone.{u} where
  tests _ := ∅
  le_one_of_mem_unitBall hm := False.elim hm
  measurable_eval_of_mem_unitBall hm := False.elim hm
  comp_mem hm := False.elim hm
  sep x₁ x₂ _ := Subsingleton.elim x₁ x₂
  norm_eq_sSup x := by
    have hset :
        { r : ℝ≥0 | ∃ m ∈ (∅ : Set (Ctx.Carrier Ctx.zero → Order.ConeDual Order.ZeroCone.{u})),
            m default ≠ 0 ∧ r = m default x / Order.coneDualNorm (m default) } = ∅ := by
      ext r
      simp
    rw [hset, csSup_empty, bot_eq_zero, Order.coneNorm_zeroCone]

/-- Characterization of the test families of `MeasureTheory.zeroMeasurabilityStructure`. -/
@[simp]
theorem zeroMeasurabilityStructure_tests (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    (zeroMeasurabilityStructure Ctx).tests X = ∅ := by
  rfl

/-- The canonical zero measurable cone on `Order.ZeroCone.{u}` over `Ctx`. -/
@[expose]
def zeroMeasurableCone (Ctx : MeasurabilityBase.{u}) : MeasurableCone Ctx :=
  MeasurableCone.of Order.ZeroCone.{u} (zeroMeasurabilityStructure Ctx)

/-- Unfolding identity for `MeasureTheory.zeroMeasurableCone`. -/
theorem zeroMeasurableCone_def (Ctx : MeasurabilityBase.{u}) :
    zeroMeasurableCone Ctx =
      MeasurableCone.of Order.ZeroCone.{u} (zeroMeasurabilityStructure Ctx) := rfl

/-- The underlying type of `MeasureTheory.zeroMeasurableCone Ctx` is `Order.ZeroCone.{u}`. -/
@[simp]
theorem zeroMeasurableCone_carrier (Ctx : MeasurabilityBase.{u}) :
    (zeroMeasurableCone Ctx : Type u) = Order.ZeroCone.{u} := rfl

/-- Non-vacuity witness: `ULiftCone.up 1` is nonzero in `MeasureTheory.unitMeasurableCone Ctx`
and is detected by an arity-zero measurability test evaluating to `1`. -/
theorem unitMeasurableCone_one_ne_zero (Ctx : MeasurabilityBase.{u}) :
    (Order.ULiftCone.up (1 : ℝ≥0) : unitMeasurableCone Ctx) ≠ 0 ∧
      ∃ m ∈ (unitMeasurableCone Ctx).ms.tests Ctx.zero,
        m default (Order.ULiftCone.up (1 : ℝ≥0)) = 1 := by
  refine ⟨?_, fun _ ↦ uliftNNRealEval.{u}, ?_, rfl⟩
  · intro h
    have h1 : (1 : ℝ≥0) = 0 := congrArg Order.ULiftCone.down h
    exact one_ne_zero h1
  · exact Set.mem_singleton _

/-- Non-vacuity witness: the constant path at `ULiftCone.up 1` in `unitMeasurableCone Ctx`
evaluates to `ULiftCone.up 1` at every point. -/
theorem unitMeasurableCone_const_path_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (r : Ctx.Carrier X) :
    MeasurablePath.const (unitMeasurableCone Ctx) X (Order.ULiftCone.up (1 : ℝ≥0)) r =
      Order.ULiftCone.up (1 : ℝ≥0) := rfl

end MeasureTheory
