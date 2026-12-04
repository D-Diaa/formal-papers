module

public import PaperLib.CategoryTheory.Triangulated.SerreFunctor
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic

import PaperLib.CategoryTheory.Triangulated.TriangleFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Localization
import TauCeti.Algebra.Homology.DerivedCategory.Perfect
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# DHKK Complexity, Graded Hom-Finiteness, and Ext-Distance on Triangulated Categories

This module develops the Dimitrov–Haiden–Katzarkov–Kontsevich (DHKK) complexity function
$\delta_t(E_1, E_2)$ and the Fan–Fu–Ouchi Ext-distance function $\varepsilon_t(E_1, E_2)$ together
with the upper and lower Ext-distances $\varepsilon^\pm(E_1, E_2)$ on pretriangulated and
triangulated categories.

## Main declarations

- `CategoryTheory.Triangulated.ExtensionTower`, `ExtensionTower.weight`: finite extension towers
  $0 \cong A_0 \to A_1 \to \cdots \to A_m \cong E_2 \oplus F$ with shift cones $E_1[n_i]$ and
  exponential weights $\sum_i e^{n_i t} \in [0, \infty]$.
- `CategoryTheory.Triangulated.complexity`, `CategoryTheory.Triangulated.IsSplitGenerator`:
  DHKK complexity $\delta_t(E_1, E_2)$ with shift, functorial, triangle-subadditive, and
  submultiplicative laws, plus split generation ($\delta_t(G, E) < \infty$ for all $E$).
- `CategoryTheory.Triangulated.IsGradHomFinite`, `extSupport`, `extDistance`, `extTopShift`,
  `extBotShift`: graded $\mathrm{Hom}$-finiteness, Ext-distance $\varepsilon_t(E_1, E_2)$, and
  maximal/minimal Ext shifts $\varepsilon^\pm(E_1, E_2)$, with log-convexity, sandwich bounds,
  complexity upper bound, and Serre duality inversion.
- `boundedDerivedRatLine`, `isSplitGenerator_boundedDerivedRatLine`,
  `isGradHomFinite_boundedDerivedRat`: concrete `[Nontrivial]` witnesses on
  `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`.
-/

@[expose] public section

open scoped ENNReal

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u_k v u

section Helpers

private noncomputable def additiveMapBiprodIso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (X Y : C)
    [HasBinaryBiproduct X Y] [HasBinaryBiproduct (F.obj X) (F.obj Y)] :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by ext <;> simp [← F.map_comp]

private noncomputable def biprodRightUnitorIso {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] (X : C) [HasBinaryBiproduct X (0 : C)] : X ⊞ (0 : C) ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by ext; simp
  inv_hom_id := by simp

private noncomputable def biprodAssociatorIso {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] (X Y Z : C) : (X ⊞ Y) ⊞ Z ≅ X ⊞ (Y ⊞ Z) where
  hom := biprod.lift (biprod.fst ≫ biprod.fst) (biprod.lift (biprod.fst ≫ biprod.snd) biprod.snd)
  inv := biprod.lift (biprod.lift biprod.fst (biprod.snd ≫ biprod.fst)) (biprod.snd ≫ biprod.snd)
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

private lemma list_sum_ennreal_ofReal_lt_top (l : List ℝ) : (l.map ENNReal.ofReal).sum < ⊤ := by
  induction l with
  | nil => simp
  | cons a as ih => exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ih⟩

end Helpers

section ExtensionTowers

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A finite Postnikov extension tower from `E₁` building a direct summand `E₂`: a chain
`0 ≅ A₀ → A₁ → ... → A_m` with `A_m ≅ E₂ ⊞ F` and distinguished step triangles
`A_i ⟶ A_{i+1} ⟶ E₁⟦n_i⟧ ⟶ A_i⟦1⟧`. -/
structure ExtensionTower (E₁ E₂ : D) where
  /-- Integer shift list `[n₀, ..., n_{m-1}]` of consecutive cones `E₁⟦n_i⟧`. -/
  shifts : List ℤ
  /-- Intermediate objects `A₀, ..., A_m` (`m = shifts.length`). -/
  obj : Fin (shifts.length + 1) → D
  /-- Initial object `A₀` is zero. -/
  isZero_zero : IsZero (obj 0)
  /-- Step morphism `A_i ⟶ A_{i+1}`. -/
  stepMor (i : Fin shifts.length) : obj i.castSucc ⟶ obj i.succ
  /-- Cone morphism `A_{i+1} ⟶ E₁⟦n_i⟧`. -/
  coneMor (i : Fin shifts.length) : obj i.succ ⟶ E₁⟦shifts[i]⟧
  /-- Connecting morphism `E₁⟦n_i⟧ ⟶ A_i⟦1⟧`. -/
  connMor (i : Fin shifts.length) : E₁⟦shifts[i]⟧ ⟶ (obj i.castSucc)⟦(1 : ℤ)⟧
  /-- Each step triangle is distinguished. -/
  distTriang_step (i : Fin shifts.length) :
    Triangle.mk (stepMor i) (coneMor i) (connMor i) ∈ distTriang D
  /-- Terminal object splits as `A_m ≅ E₂ ⊞ F`. -/
  exists_summand : ∃ F : D, Nonempty (obj (Fin.last shifts.length) ≅ E₂ ⊞ F)

namespace ExtensionTower

/-- Exponential weight $\sum_{k=1}^m e^{n_k t} \in [0, \infty]$ of an extension tower. -/
noncomputable def weight {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (t : ℝ) : ℝ≥0∞ :=
  (T.shifts.map fun n : ℤ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * t))).sum

/-- Unfolding identity for `ExtensionTower.weight`. -/
theorem weight_def {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (t : ℝ) :
    T.weight t = (T.shifts.map fun n : ℤ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * t))).sum := rfl

/-- The weight of any finite `ExtensionTower` is strictly less than `⊤`. -/
theorem weight_lt_top {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (t : ℝ) : T.weight t < ⊤ := by
  simpa [weight_def, List.map_map, Function.comp_def] using
    list_sum_ennreal_ofReal_lt_top (T.shifts.map fun n : ℤ ↦ Real.exp ((n : ℝ) * t))

/-- Every `ExtensionTower` of a nonzero object `E₂` has nonempty shift list. -/
theorem shifts_ne_nil_of_not_isZero {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (hE₂ : ¬ IsZero E₂) :
    T.shifts ≠ [] := fun hnil ↦
  let ⟨F, ⟨e⟩⟩ := T.exists_summand
  have hlast : IsZero (T.obj (Fin.last T.shifts.length)) :=
    (show Fin.last T.shifts.length = 0 from Fin.ext (by simp [hnil])) ▸ T.isZero_zero
  hE₂ (IsZero.of_mono (biprod.inl : E₂ ⟶ E₂ ⊞ F) (hlast.of_iso e.symm))

/-- Transport an extension tower across isomorphisms `e₁ : E₁ ≅ E₁'` and `e₂ : E₂ ≅ E₂'`. -/
noncomputable def congr {E₁ E₁' E₂ E₂' : D} (T : ExtensionTower E₁ E₂)
    (e₁ : E₁ ≅ E₁') (e₂ : E₂ ≅ E₂') : ExtensionTower E₁' E₂' where
  shifts := T.shifts; obj := T.obj; isZero_zero := T.isZero_zero; stepMor := T.stepMor
  coneMor i := T.coneMor i ≫ (shiftFunctor D T.shifts[i]).map e₁.hom
  connMor i := (shiftFunctor D T.shifts[i]).map e₁.inv ≫ T.connMor i
  distTriang_step i := isomorphic_distinguished _ (T.distTriang_step i) _ <|
    Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((shiftFunctor D T.shifts[i]).mapIso e₁.symm)
      (by simp) (by simp [← Functor.map_comp]) (by simp)
  exists_summand := let ⟨F, ⟨e⟩⟩ := T.exists_summand; ⟨F, ⟨e ≪≫ biprod.mapIso e₂ (Iso.refl F)⟩⟩

/-- Transporting a tower preserves its weight. -/
@[simp, grind =]
theorem congr_weight {E₁ E₁' E₂ E₂' : D} (T : ExtensionTower E₁ E₂)
    (e₁ : E₁ ≅ E₁') (e₂ : E₂ ≅ E₂') (t : ℝ) : (T.congr e₁ e₂).weight t = T.weight t := rfl

private lemma zero_id_triangle_distinguished (X : D) :
    Triangle.mk (0 : (0 : D) ⟶ X) (𝟙 X) (0 : X ⟶ (0 : D)⟦(1 : ℤ)⟧) ∈ distTriang D :=
  isomorphic_distinguished _ (inv_rot_of_distTriang _ (contractible_distinguished X)) _ <|
    Triangle.isoMk _ _
      ((Limits.isZero_zero D).iso ((shiftFunctor D (-1 : ℤ)).map_isZero (Limits.isZero_zero D)))
      (Iso.refl X) (Iso.refl X) ((Limits.isZero_zero D).eq_of_src _ _) rfl
      (((shiftFunctor D (1 : ℤ)).map_isZero
        ((shiftFunctor D (-1 : ℤ)).map_isZero (Limits.isZero_zero D))).eq_of_tgt _ _)

/-- One-step extension tower witnessing `E` from itself with shift list `[0]`. -/
noncomputable def self (E : D) : ExtensionTower E E where
  shifts := [0]
  obj | ⟨0, _⟩ => 0 | ⟨_ + 1, _⟩ => E⟦(0 : ℤ)⟧
  isZero_zero := Limits.isZero_zero D
  stepMor | ⟨0, _⟩ => 0
  coneMor | ⟨0, _⟩ => 𝟙 (E⟦(0 : ℤ)⟧)
  connMor | ⟨0, _⟩ => 0
  distTriang_step := fun i ↦ by
    obtain ⟨k, hk⟩ := i
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact zero_id_triangle_distinguished (E⟦(0 : ℤ)⟧)
  exists_summand := by
    exact ⟨0, ⟨(shiftFunctorZero D ℤ).app E ≪≫ (biprodRightUnitorIso E).symm⟩⟩

/-- The weight of `ExtensionTower.self E` is `1`. -/
@[simp, grind =]
theorem self_weight (E : D) (t : ℝ) : (ExtensionTower.self E).weight t = 1 := by
  simp [weight_def, self]

/-- Empty extension tower for any zero object. -/
noncomputable def ofIsZero (E₁ : D) {E₂ : D} (hE₂ : IsZero E₂) : ExtensionTower E₁ E₂ where
  shifts := []; obj _ := 0; isZero_zero := Limits.isZero_zero D
  stepMor i := Fin.elim0 i; coneMor i := Fin.elim0 i; connMor i := Fin.elim0 i
  distTriang_step i := Fin.elim0 i
  exists_summand := by
    refine ⟨0, ⟨(Limits.isZero_zero D).iso ((IsZero.iff_id_eq_zero _).mpr ?_)⟩⟩
    rw [← biprod.total, hE₂.eq_of_tgt biprod.fst 0, (Limits.isZero_zero D).eq_of_tgt biprod.snd 0]
    simp

/-- The weight of `ExtensionTower.ofIsZero` is `0`. -/
@[simp, grind =]
theorem ofIsZero_weight (E₁ : D) {E₂ : D} (hE₂ : IsZero E₂) (t : ℝ) :
    (ExtensionTower.ofIsZero E₁ hE₂).weight t = 0 := by simp [weight_def, ofIsZero]

/-- Reindex an `ExtensionTower E₁ E₂` to an `ExtensionTower E₁ (E₂⟦k⟧)`. -/
noncomputable def shiftRight {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (k : ℤ) :
    ExtensionTower E₁ (E₂⟦k⟧) where
  shifts := T.shifts.map (· + k)
  obj i := (T.obj (i.cast (by rw [List.length_map])))⟦k⟧
  isZero_zero := (shiftFunctor D k).map_isZero T.isZero_zero
  stepMor i := k.negOnePow • (T.stepMor (i.cast (by rw [List.length_map])))⟦k⟧'
  coneMor i := k.negOnePow • ((T.coneMor (i.cast (by rw [List.length_map])))⟦k⟧' ≫
    (shiftFunctorAdd' D T.shifts[i.cast (by rw [List.length_map])] k
      ((T.shifts.map (· + k))[i]) (by simp)).inv.app E₁)
  connMor i := k.negOnePow • ((shiftFunctorAdd' D T.shifts[i.cast (by rw [List.length_map])] k
      ((T.shifts.map (· + k))[i]) (by simp)).hom.app E₁ ≫
    (T.connMor (i.cast (by rw [List.length_map])))⟦k⟧' ≫
    (shiftFunctorComm D 1 k).hom.app (T.obj (i.cast (by rw [List.length_map])).castSucc))
  distTriang_step i := by
    let j : Fin T.shifts.length := i.cast (by rw [List.length_map])
    refine isomorphic_distinguished _ (Triangle.shift_distinguished _ (T.distTriang_step j) k) _ <|
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
        ((shiftFunctorAdd' D T.shifts[j] k ((T.shifts.map (· + k))[i]) (by simp [j])).app E₁)
        (by dsimp [Triangle.shiftFunctor, j]; simp) (by dsimp [Triangle.shiftFunctor, j]; simp)
        (by dsimp [Triangle.shiftFunctor, j]; simp)
  exists_summand := by
    obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
    have hf : (Fin.last (T.shifts.map (· + k)).length).cast (by rw [List.length_map]) =
      Fin.last T.shifts.length := Fin.ext (by simp)
    exact ⟨F⟦k⟧, ⟨eqToIso (congrArg (fun x ↦ (T.obj x)⟦k⟧) hf) ≪≫
      (shiftFunctor D k).mapIso e ≪≫ additiveMapBiprodIso (shiftFunctor D k) E₂ F⟩⟩

/-- Shifting a tower on the right multiplies its weight by $e^{kt}$. -/
@[simp, grind =]
theorem shiftRight_weight {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (k : ℤ) (t : ℝ) :
    (T.shiftRight k).weight t = ENNReal.ofReal (Real.exp (k * t)) * T.weight t := by
  rw [weight_def, weight_def, show (T.shiftRight k).shifts = T.shifts.map (· + k) from rfl]
  induction T.shifts with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [Int.cast_add, add_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- Reindex an `ExtensionTower E₁ E₂` to an `ExtensionTower (E₁⟦k⟧) E₂`. -/
noncomputable def shiftLeft {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (k : ℤ) :
    ExtensionTower (E₁⟦k⟧) E₂ where
  shifts := T.shifts.map (· - k)
  obj i := T.obj (i.cast (by rw [List.length_map]))
  isZero_zero := T.isZero_zero
  stepMor i := T.stepMor (i.cast (by rw [List.length_map]))
  coneMor i := T.coneMor (i.cast (by rw [List.length_map])) ≫
    (shiftFunctorAdd' D k ((T.shifts.map (· - k))[i])
      T.shifts[i.cast (by rw [List.length_map])] (by simp)).hom.app E₁
  connMor i := (shiftFunctorAdd' D k ((T.shifts.map (· - k))[i])
      T.shifts[i.cast (by rw [List.length_map])] (by simp)).inv.app E₁ ≫
    T.connMor (i.cast (by rw [List.length_map]))
  distTriang_step i := by
    let j : Fin T.shifts.length := i.cast (by rw [List.length_map])
    exact isomorphic_distinguished _ (T.distTriang_step j) _ <|
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
        ((shiftFunctorAdd' D k ((T.shifts.map (· - k))[i]) T.shifts[j] (by simp [j])).symm.app E₁)
        (by simp [j]) (by simp [j]) (by simp [j])
  exists_summand := by
    obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
    have hf : (Fin.last (T.shifts.map (· - k)).length).cast (by rw [List.length_map]) =
      Fin.last T.shifts.length := Fin.ext (by simp)
    exact ⟨F, ⟨eqToIso (congrArg T.obj hf) ≪≫ e⟩⟩

/-- Shifting a tower on the left multiplies its weight by $e^{-kt}$. -/
@[simp, grind =]
theorem shiftLeft_weight {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (k : ℤ) (t : ℝ) :
    (T.shiftLeft k).weight t = ENNReal.ofReal (Real.exp (-k * t)) * T.weight t := by
  rw [weight_def, weight_def, show (T.shiftLeft k).shifts = T.shifts.map (· - k) from rfl]
  induction T.shifts with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [Int.cast_sub, sub_mul, sub_eq_add_neg, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm, neg_mul]

/-- Push forward an `ExtensionTower` along a shift-commuting triangulated functor. -/
noncomputable def map {D' : Type*} [Category* D'] [HasZeroObject D'] [HasShift D' ℤ]
    [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] {E₁ E₂ : D}
    (T : ExtensionTower E₁ E₂) : ExtensionTower (F.obj E₁) (F.obj E₂) where
  shifts := T.shifts
  obj i := F.obj (T.obj i)
  isZero_zero := F.map_isZero T.isZero_zero
  stepMor i := F.map (T.stepMor i)
  coneMor i := F.map (T.coneMor i) ≫ (F.commShiftIso T.shifts[i]).hom.app E₁
  connMor i := (F.commShiftIso T.shifts[i]).inv.app E₁ ≫ F.map (T.connMor i) ≫
    (F.commShiftIso (1 : ℤ)).hom.app (T.obj i.castSucc)
  distTriang_step i := isomorphic_distinguished _ (F.map_distinguished _ (T.distTriang_step i)) _ <|
    Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((F.commShiftIso T.shifts[i]).symm.app E₁)
      (by simp) (by simp) (by simp)
  exists_summand := by
    obtain ⟨F₀, ⟨e⟩⟩ := T.exists_summand
    exact ⟨F.obj F₀, ⟨F.mapIso e ≪≫ additiveMapBiprodIso F E₂ F₀⟩⟩

/-- Pushing forward a tower preserves its weight. -/
@[simp, grind =]
theorem map_weight {D' : Type*} [Category* D'] [HasZeroObject D'] [HasShift D' ℤ]
    [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] {E₁ E₂ : D}
    (T : ExtensionTower E₁ E₂) (t : ℝ) : (T.map F).weight t = T.weight t := rfl

/-- Extract an `ExtensionTower E₁ E₂` from an `ExtensionTower E₁ (E₂ ⊞ F')`. -/
noncomputable def ofBiprodLeft {E₁ E₂ F' : D} (T : ExtensionTower E₁ (E₂ ⊞ F')) :
    ExtensionTower E₁ E₂ where
  shifts := T.shifts; obj := T.obj; isZero_zero := T.isZero_zero
  stepMor := T.stepMor; coneMor := T.coneMor; connMor := T.connMor
  distTriang_step := T.distTriang_step
  exists_summand := by
    obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
    exact ⟨F' ⊞ F, ⟨e ≪≫ biprodAssociatorIso E₂ F' F⟩⟩

/-- Extracting a left direct summand preserves tower weight. -/
@[simp, grind =]
theorem ofBiprodLeft_weight {E₁ E₂ F' : D} (T : ExtensionTower E₁ (E₂ ⊞ F')) (t : ℝ) :
    T.ofBiprodLeft.weight t = T.weight t := rfl

private lemma biprod_triangle_distinguished {X₁ X₂ X₃ Y₁ Y₂ Y₃ : D}
    {u : X₁ ⟶ X₂} {v : X₂ ⟶ X₃} {w : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    {u' : Y₁ ⟶ Y₂} {v' : Y₂ ⟶ Y₃} {w' : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang D) (hT' : Triangle.mk u' v' w' ∈ distTriang D) :
    Triangle.mk (biprod.map u u') (biprod.map v v')
      (biprod.map w w' ≫ (additiveMapBiprodIso (shiftFunctor D (1 : ℤ)) X₁ Y₁).inv) ∈
      distTriang D := by
  let fam : Bool → Triangle D := fun b ↦ if b then Triangle.mk u v w else Triangle.mk u' v' w'
  let isoPi (f : Bool → D) : f true ⊞ f false ≅ ∏ᶜ f :=
    { hom := Pi.lift fun b ↦ match b with | true => biprod.fst | false => biprod.snd
      inv := biprod.lift (Pi.π f true) (Pi.π f false)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext b; cases b <;> simp }
  refine isomorphic_distinguished _ (productTriangle_distinguished fam fun b ↦ by
    cases b <;> assumption) _ <| Triangle.isoMk _ _
    (isoPi fun j ↦ (fam j).obj₁) (isoPi fun j ↦ (fam j).obj₂) (isoPi fun j ↦ (fam j).obj₃)
    (by dsimp [productTriangle, isoPi, fam]; apply Limits.Pi.hom_ext; rintro (_ | _) <;> simp)
    (by dsimp [productTriangle, isoPi, fam]; apply Limits.Pi.hom_ext; rintro (_ | _) <;> simp) ?_
  dsimp [productTriangle, isoPi, fam, additiveMapBiprodIso]
  rw [← cancel_mono (piComparison (shiftFunctor D (1 : ℤ)) (fun j ↦ (fam j).obj₁))]
  apply Limits.Pi.hom_ext; rintro (_ | _) <;>
    (simp only [Category.assoc, piComparison_comp_π, fam, ← Functor.map_comp]
     ext <;> simp [← Functor.map_comp])

private lemma triangle_mk_distinguished_of_iso {A₁ A₂ A₃ B₁ B₂ B₃ : D}
    {u : A₁ ⟶ A₂} {v : A₂ ⟶ A₃} {w : A₃ ⟶ A₁⟦(1 : ℤ)⟧}
    (hB : Triangle.mk u v w ∈ distTriang D) (e₁ : B₁ ≅ A₁) (e₂ : B₂ ≅ A₂) (e₃ : B₃ ≅ A₃) :
    Triangle.mk (e₁.hom ≫ u ≫ e₂.inv) (e₂.hom ≫ v ≫ e₃.inv)
      (e₃.hom ≫ w ≫ (shiftFunctor D (1 : ℤ)).map e₁.inv) ∈ distTriang D :=
  isomorphic_distinguished _ hB _ <|
    Triangle.isoMk _ _ e₁ e₂ e₃ (by simp) (by simp) (by simp [← Functor.map_comp])

private def HasTowerData (E₁ : D) (L : List ℤ) (Y : D) : Prop :=
  ∃ (obj : Fin (L.length + 1) → D), IsZero (obj 0) ∧ Nonempty (obj (Fin.last L.length) ≅ Y) ∧
    ∀ i : Fin L.length, ∃ (u : obj i.castSucc ⟶ obj i.succ)
      (v : obj i.succ ⟶ E₁⟦L[i]⟧) (w : E₁⟦L[i]⟧ ⟶ (obj i.castSucc)⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang D

private lemma hasTowerData_snoc {E₁ X Y : D} {k : ℤ} {u : X ⟶ Y} {v : Y ⟶ E₁⟦k⟧}
    {w : E₁⟦k⟧ ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk u v w ∈ distTriang D) {L : List ℤ}
    (hX : HasTowerData E₁ L X) : HasTowerData E₁ (L ++ [k]) Y := by
  obtain ⟨obj, h0, ⟨eX⟩, hstep⟩ := hX
  let L' := L ++ [k]
  have hlen : L'.length = L.length + 1 := by simp [L']
  let obj' : Fin (L'.length + 1) → D := fun i ↦
    if h : i.val ≤ L.length then obj ⟨i.val, Nat.lt_succ_of_le h⟩ else Y
  have hlast : obj' (Fin.last L'.length) = Y := by
    dsimp only [obj', Fin.val_last]; rw [dite_eq_right (by omega)]
  refine ⟨obj', by simpa [obj'] using h0, ⟨eqToIso hlast⟩, fun i ↦ ?_⟩
  by_cases hi : i.val < L.length
  · obtain ⟨u', v', w', htri⟩ := hstep ⟨i.val, hi⟩
    have hsrc : obj' i.castSucc = obj ⟨i.val, by omega⟩ := by
      dsimp only [obj', Fin.val_castSucc]; split_ifs <;> first | omega | rfl
    have htgt : obj' i.succ = obj ⟨i.val + 1, by omega⟩ := by
      dsimp only [obj', Fin.val_succ]; split_ifs <;> first | omega | rfl
    exact ⟨_, _, _, triangle_mk_distinguished_of_iso htri (eqToIso hsrc) (eqToIso htgt)
      (eqToIso (congrArg (E₁⟦·⟧) (by simpa [L'] using List.getElem_append_left hi)))⟩
  · have hiLt : i.val < L'.length := i.isLt
    have heq : i.val = L.length := by omega
    have hsrc : obj' i.castSucc = obj (Fin.last L.length) := by
      dsimp only [obj', Fin.val_castSucc]; split_ifs
      · congr 1; exact Fin.ext (by simp [heq])
      · omega
    have htgt : obj' i.succ = Y := by
      dsimp only [obj', Fin.val_succ]; split_ifs <;> first | omega | rfl
    exact ⟨_, _, _, triangle_mk_distinguished_of_iso hT (eqToIso hsrc ≪≫ eX) (eqToIso htgt)
      (eqToIso (congrArg (E₁⟦·⟧) (by simp [heq])))⟩

private lemma exists_tower_from_base [IsTriangulated D] {E₁ : D} :
    ∀ (m : ℕ) {S : List ℤ} (_ : S.length = m) {X Y Z : D}
      {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} (_ : Triangle.mk u v w ∈ distTriang D)
      {L₁ : List ℤ} (_ : HasTowerData E₁ L₁ X) {objZ : Fin (S.length + 1) → D} (_ : IsZero (objZ 0))
      (stepZ : ∀ i : Fin S.length, objZ i.castSucc ⟶ objZ i.succ)
      (coneZ : ∀ i : Fin S.length, objZ i.succ ⟶ E₁⟦S[i]⟧)
      (connZ : ∀ i : Fin S.length, E₁⟦S[i]⟧ ⟶ (objZ i.castSucc)⟦(1 : ℤ)⟧)
      (_ : ∀ i : Fin S.length, Triangle.mk (stepZ i) (coneZ i) (connZ i) ∈ distTriang D)
      (_ : objZ (Fin.last S.length) ≅ Z), HasTowerData E₁ (L₁ ++ S) Y
  | 0, S, hm, X, Y, Z, u, v, w, hT, L₁, ⟨obj₁, h0₁, ⟨eX⟩, hstep₁⟩, objZ, hZ0, _, _, _, _, eZ => by
    obtain rfl : S = [] := List.eq_nil_of_length_eq_zero hm
    rw [List.append_nil]
    have hXY : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hT).mp (hZ0.of_iso eZ.symm)
    exact ⟨obj₁, h0₁, ⟨eX ≪≫ @asIso _ _ _ _ u hXY⟩, hstep₁⟩
  | m + 1, S, hm, X, Y, Z, u, v, w, hT, L₁, hX, objZ, hZ0, stepZ, coneZ, connZ, hstepZ, eZ => by
    let ilast : Fin S.length := ⟨m, by omega⟩
    let eLast : Z ≅ objZ ilast.succ :=
      eZ.symm ≪≫ eqToIso (congrArg objZ (Fin.ext (by simp [ilast, hm])))
    have hTZ := triangle_mk_distinguished_of_iso (hstepZ ilast) (Iso.refl _) eLast (Iso.refl _)
    obtain ⟨Y', a, b, hTY'⟩ := distinguished_cocone_triangle₁ (v ≫ (eLast.hom ≫ coneZ ilast ≫ 𝟙 _))
    let oct := someOctahedron' (u₁₂ := v) (u₂₃ := eLast.hom ≫ coneZ ilast ≫ 𝟙 _) rfl hT hTZ hTY'
    let S' := S.take m
    have hS'len : S'.length = m := by simp [S', hm]
    let objZ' : Fin (S'.length + 1) → D := fun i ↦ objZ ⟨i.val, by omega⟩
    have hget (i : Fin S'.length) : S'[i] = S[i.val]'(by omega) := by simp [S']
    have hstepZ' (i : Fin S'.length) := triangle_mk_distinguished_of_iso
      (hstepZ ⟨i.val, by omega⟩) (Iso.refl (objZ' i.castSucc)) (Iso.refl (objZ' i.succ))
      (eqToIso (congrArg (E₁⟦·⟧) (hget i)))
    have hIH := exists_tower_from_base m hS'len oct.mem hX hZ0 _ _ _ hstepZ'
      (eqToIso (congrArg objZ (Fin.ext (by simp [ilast, hS'len]))))
    have hSeq : L₁ ++ S = (L₁ ++ S') ++ [S[ilast]] := by
      rw [List.append_assoc]; congr 1
      conv_lhs => rw [← List.take_length (l := S), hm, List.take_succ_eq_append_getElem (by omega)]
      rfl
    exact hSeq ▸ hasTowerData_snoc hTY' hIH

/-- Glue two extension towers along a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`. -/
theorem exists_of_triangle [IsTriangulated D] {E₁ X Y Z : D}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk u v w ∈ distTriang D)
    (T₁ : ExtensionTower E₁ X) (T₂ : ExtensionTower E₁ Z) :
    ∃ T : ExtensionTower E₁ Y, T.shifts = T₁.shifts ++ T₂.shifts := by
  obtain ⟨F₁, ⟨e₁⟩⟩ := T₁.exists_summand; obtain ⟨F₂, ⟨e₂⟩⟩ := T₂.exists_summand
  have hT' := triangle_mk_distinguished_of_iso
    (biprod_triangle_distinguished
      (biprod_triangle_distinguished hT (contractible_distinguished F₁))
      (zero_id_triangle_distinguished F₂))
    (e₁ ≪≫ (biprodRightUnitorIso (X ⊞ F₁)).symm) (biprodAssociatorIso Y F₁ F₂).symm
    (e₂ ≪≫ biprod.mapIso (biprodRightUnitorIso Z).symm (Iso.refl F₂))
  obtain ⟨objY, h0Y, ⟨eY⟩, hstepY⟩ := exists_tower_from_base T₂.shifts.length rfl hT'
    ⟨T₁.obj, T₁.isZero_zero, ⟨Iso.refl _⟩, fun i ↦ ⟨_, _, _, T₁.distTriang_step i⟩⟩
    T₂.isZero_zero T₂.stepMor T₂.coneMor T₂.connMor T₂.distTriang_step (Iso.refl _)
  exact ⟨{ shifts := T₁.shifts ++ T₂.shifts, obj := objY, isZero_zero := h0Y
           stepMor := fun i ↦ (hstepY i).choose, coneMor := fun i ↦ (hstepY i).choose_spec.choose
           connMor := fun i ↦ (hstepY i).choose_spec.choose_spec.choose
           distTriang_step := fun i ↦ (hstepY i).choose_spec.choose_spec.choose_spec
           exists_summand := ⟨F₁ ⊞ F₂, ⟨eY⟩⟩ }, rfl⟩

/-- Glue extension towers for a binary biproduct `X ⊞ Y`. -/
theorem exists_biprod [IsTriangulated D] {E₁ X Y : D}
    (T₁ : ExtensionTower E₁ X) (T₂ : ExtensionTower E₁ Y) :
    ∃ T : ExtensionTower E₁ (X ⊞ Y), T.shifts = T₁.shifts ++ T₂.shifts :=
  exists_of_triangle (binaryBiproductTriangle_distinguished X Y) T₁ T₂

private lemma exists_comp_weight [IsTriangulated D] {E₁ E₂ E₃ : D}
    (T₁ : ExtensionTower E₁ E₂) (T₂ : ExtensionTower E₂ E₃) (t : ℝ) :
    ∃ T : ExtensionTower E₁ E₃, T.weight t = T₁.weight t * T₂.weight t := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ T₂.shifts.length),
      ∃ T : ExtensionTower E₁ (T₂.obj ⟨k, Nat.lt_succ_of_le hk⟩), T.weight t = T₁.weight t *
        ((T₂.shifts.take k).map fun n : ℤ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * t))).sum by
    obtain ⟨T, hT⟩ := h T₂.shifts.length le_rfl; obtain ⟨F, ⟨e⟩⟩ := T₂.exists_summand
    exact ⟨(T.congr (Iso.refl E₁) e).ofBiprodLeft, by simp [hT, ← weight_def]⟩
  intro k; induction k with
  | zero => intro _; exact ⟨ofIsZero E₁ T₂.isZero_zero, by simp⟩
  | succ k ih =>
    intro hk; obtain ⟨Tk, hTk⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨Tnext, hs⟩ := exists_of_triangle (T₂.distTriang_step ⟨k, hk⟩) Tk
      (T₁.shiftRight T₂.shifts[k])
    refine ⟨Tnext, ?_⟩
    rw [weight_def, hs, List.map_append, List.sum_append, ← weight_def, ← weight_def, hTk,
      shiftRight_weight, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, mul_add, mul_comm (ENNReal.ofReal _)]

end ExtensionTower

/-! ### DHKK complexity function and split generators -/

/-- The DHKK complexity function $\delta_t(E_1, E_2) \in [0, \infty]$: `0` if `IsZero E₂`, and
otherwise `⨅ T : ExtensionTower E₁ E₂, T.weight t` (`⊤` when no tower exists). -/
noncomputable def complexity (E₁ E₂ : D) (t : ℝ) : ℝ≥0∞ :=
  by classical exact if IsZero E₂ then 0 else ⨅ (T : ExtensionTower E₁ E₂), T.weight t

/-- Definitional unfolding of `CategoryTheory.Triangulated.complexity`. -/
theorem complexity_def (E₁ E₂ : D) (t : ℝ) : complexity E₁ E₂ t =
    by classical exact if IsZero E₂ then 0 else ⨅ (T : ExtensionTower E₁ E₂), T.weight t := rfl

/-- Complexity of any zero object is `0`. -/
theorem complexity_of_isZero (E₁ : D) {E₂ : D} (hE₂ : IsZero E₂) (t : ℝ) :
    complexity E₁ E₂ t = 0 := by classical simp [complexity_def, hE₂]

/-- Complexity of the chosen zero object `0 : D` is `0`. -/
@[simp, grind =]
theorem complexity_zero (E₁ : D) (t : ℝ) : complexity E₁ (0 : D) t = 0 :=
  complexity_of_isZero E₁ (Limits.isZero_zero D) t

/-- Upper bound on complexity from any concrete `ExtensionTower E₁ E₂`. -/
theorem complexity_le_weight {E₁ E₂ : D} (T : ExtensionTower E₁ E₂) (t : ℝ) :
    complexity E₁ E₂ t ≤ T.weight t := by
  classical rw [complexity_def]; split_ifs
  · exact bot_le
  · exact iInf_le (fun T' : ExtensionTower E₁ E₂ ↦ T'.weight t) T

/-- When `E₂` is nonzero, complexity is `⨅ T : ExtensionTower E₁ E₂, T.weight t`. -/
theorem complexity_of_not_isZero (E₁ : D) {E₂ : D} (hE₂ : ¬ IsZero E₂) (t : ℝ) :
    complexity E₁ E₂ t = ⨅ (T : ExtensionTower E₁ E₂), T.weight t := by
  classical simp [complexity_def, hE₂]

/-- Complexity is `< ⊤` if and only if an `ExtensionTower E₁ E₂` exists. -/
theorem complexity_lt_top_iff (E₁ E₂ : D) (t : ℝ) :
    complexity E₁ E₂ t < ⊤ ↔ Nonempty (ExtensionTower E₁ E₂) := by
  by_cases h0 : IsZero E₂
  · rw [complexity_of_isZero E₁ h0]
    exact ⟨fun _ ↦ ⟨ExtensionTower.ofIsZero E₁ h0⟩, fun _ ↦ by simp⟩
  · rw [complexity_of_not_isZero E₁ h0]
    refine ⟨fun hlt ↦ ?_, fun ⟨T⟩ ↦ (iInf_le _ T).trans_lt (T.weight_lt_top t)⟩
    by_contra hemp; have := not_nonempty_iff.mp hemp; simp at hlt

/-- Complexity is invariant under isomorphisms in both arguments. -/
theorem complexity_congr {E₁ E₁' E₂ E₂' : D} (e₁ : E₁ ≅ E₁') (e₂ : E₂ ≅ E₂') (t : ℝ) :
    complexity E₁ E₂ t = complexity E₁' E₂' t := by
  by_cases h0 : IsZero E₂
  · rw [complexity_of_isZero E₁ h0, complexity_of_isZero E₁' (h0.of_iso e₂.symm)]
  · rw [complexity_of_not_isZero E₁ h0, complexity_of_not_isZero E₁' fun h ↦ h0 (h.of_iso e₂)]
    exact le_antisymm
      (le_iInf fun T' ↦ (iInf_le _ (T'.congr e₁.symm e₂.symm)).trans (by simp))
      (le_iInf fun T ↦ (iInf_le _ (T.congr e₁ e₂)).trans (by simp))

/-- Self-complexity is at most `1`: $\delta_t(E, E) \le 1$. -/
theorem complexity_self_le_one (E : D) (t : ℝ) : complexity E E t ≤ 1 := by
  simpa using complexity_le_weight (ExtensionTower.self E) t

/-- Right shift law: $\delta_t(E_1, E_2[k]) = e^{kt} \delta_t(E_1, E_2)$. -/
theorem complexity_shift_right (E₁ E₂ : D) (k : ℤ) (t : ℝ) :
    complexity E₁ (E₂⟦k⟧) t = ENNReal.ofReal (Real.exp (k * t)) * complexity E₁ E₂ t := by
  by_cases h0 : IsZero E₂
  · simp [complexity_of_isZero E₁ h0, complexity_of_isZero E₁ ((shiftFunctor D k).map_isZero h0)]
  · have h0k : ¬ IsZero (E₂⟦k⟧) := fun h ↦
      h0 (((shiftFunctor D (-k)).map_isZero h).of_iso (shiftShiftNeg E₂ k).symm)
    rw [complexity_of_not_isZero E₁ h0, complexity_of_not_isZero E₁ h0k,
      ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
    refine le_antisymm (le_iInf fun T ↦ (iInf_le _ (T.shiftRight k)).trans (by simp))
      (le_iInf fun T' ↦ (iInf_le _ ((T'.shiftRight (-k)).congr (Iso.refl E₁)
        (shiftShiftNeg E₂ k))).trans ?_)
    simp only [ExtensionTower.congr_weight, ExtensionTower.shiftRight_weight, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show (k : ℝ) * t + ((-k : ℤ) : ℝ) * t = 0 by push_cast; ring, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]

/-- Left shift law: $\delta_t(E_1[k], E_2) = e^{-kt} \delta_t(E_1, E_2)$. -/
theorem complexity_shift_left (E₁ E₂ : D) (k : ℤ) (t : ℝ) :
    complexity (E₁⟦k⟧) E₂ t = ENNReal.ofReal (Real.exp (-k * t)) * complexity E₁ E₂ t := by
  by_cases h0 : IsZero E₂
  · simp [complexity_of_isZero _ h0]
  · rw [complexity_of_not_isZero _ h0, complexity_of_not_isZero _ h0,
      ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
    refine le_antisymm (le_iInf fun T ↦ (iInf_le _ (T.shiftLeft k)).trans (by simp))
      (le_iInf fun T' ↦ (iInf_le _ ((T'.shiftLeft (-k)).congr (shiftShiftNeg E₁ k)
        (Iso.refl E₂))).trans ?_)
    simp only [ExtensionTower.congr_weight, ExtensionTower.shiftLeft_weight, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -(k : ℝ) * t + -((-k : ℤ) : ℝ) * t = 0 by push_cast; ring, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]

/-- Triangulated functors do not increase complexity:
$\delta_t(F(E_1), F(E_2)) \le \delta_t(E_1, E_2)$. -/
theorem complexity_map_le {D' : Type*} [Category* D'] [HasZeroObject D'] [HasShift D' ℤ]
    [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] (E₁ E₂ : D) (t : ℝ) :
    complexity (F.obj E₁) (F.obj E₂) t ≤ complexity E₁ E₂ t := by
  by_cases h0 : IsZero E₂
  · simp [complexity_of_isZero _ h0, complexity_of_isZero _ (F.map_isZero h0)]
  · rw [complexity_of_not_isZero _ h0]
    exact le_iInf fun T ↦ (complexity_le_weight (T.map F) t).trans (by simp)

/-- Triangle subadditivity of complexity: for distinguished $X \to Y \to Z \to X[1]$,
$\delta_t(E_1, Y) \le \delta_t(E_1, X) + \delta_t(E_1, Z)$. -/
theorem complexity_triangle_le [IsTriangulated D] (E₁ : D) {X Y Z : D}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang D) (t : ℝ) :
    complexity E₁ Y t ≤ complexity E₁ X t + complexity E₁ Z t := by
  by_cases hX : IsZero X
  · have eYZ : Y ≅ Z := Triangle.obj₂IsoObj₃OfIsZero₁ hT hX
    rw [complexity_of_isZero E₁ hX, zero_add, complexity_congr (Iso.refl E₁) eYZ]
  · by_cases hZ : IsZero Z
    · have eXY : X ≅ Y := Triangle.obj₁IsoObj₂OfIsZero₃ hT hZ
      rw [complexity_of_isZero E₁ hZ, add_zero, complexity_congr (Iso.refl E₁) eXY.symm]
    · rw [complexity_of_not_isZero E₁ hX, complexity_of_not_isZero E₁ hZ, ENNReal.iInf_add]
      refine le_iInf fun T₁ ↦ ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun T₂ ↦ ?_
      obtain ⟨T, hs⟩ := ExtensionTower.exists_of_triangle hT T₁ T₂
      exact (complexity_le_weight T t).trans_eq (by simp [ExtensionTower.weight_def, hs])

/-- If `E` admits an extension tower from `G` and `¬ IsZero E`, then `¬ IsZero G`. -/
theorem not_isZero_of_extensionTower {G E : D} (T : ExtensionTower G E) (hE : ¬ IsZero E) :
    ¬ IsZero G := fun hG ↦ by
  have hall : ∀ (k : ℕ) (hk : k < T.shifts.length + 1), IsZero (T.obj ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => intro _; exact T.isZero_zero
    | succ k ih =>
      intro hk
      exact Triangle.isZero₂_of_isZero₁₃ _ (T.distTriang_step ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
        (ih (by omega)) ((shiftFunctor D _).map_isZero hG)
  obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
  exact hE (IsZero.of_mono (biprod.inl : E ⟶ E ⊞ F)
    ((hall T.shifts.length (Nat.lt_succ_self _)).of_iso e.symm))

/-- Submultiplicativity of complexity when both factors are `< ⊤`:
$\delta_t(E_1, E_3) \le \delta_t(E_1, E_2) \cdot \delta_t(E_2, E_3)$. -/
theorem complexity_comp_le [IsTriangulated D] {E₁ E₂ E₃ : D} {t : ℝ}
    (h12 : complexity E₁ E₂ t < ⊤) (h23 : complexity E₂ E₃ t < ⊤) :
    complexity E₁ E₃ t ≤ complexity E₁ E₂ t * complexity E₂ E₃ t := by
  obtain ⟨T12⟩ := (complexity_lt_top_iff E₁ E₂ t).mp h12
  obtain ⟨T23⟩ := (complexity_lt_top_iff E₂ E₃ t).mp h23
  by_cases h3 : IsZero E₃
  · simp [complexity_of_isZero E₁ h3]
  · have h2 : ¬ IsZero E₂ := not_isZero_of_extensionTower T23 h3
    rw [complexity_of_not_isZero E₁ h2, complexity_of_not_isZero E₂ h3]
    exact ENNReal.le_iInf_mul_iInf ⟨T12, (T12.weight_lt_top t).ne⟩ ⟨T23, (T23.weight_lt_top t).ne⟩
      fun T₁ T₂ ↦ let ⟨T, hTw⟩ := ExtensionTower.exists_comp_weight T₁ T₂ t
        (complexity_le_weight T t).trans_eq hTw

/-- If `E₂` is nonzero, then `1 ≤ complexity E₁ E₂ 0`. -/
theorem one_le_complexity_zero_param (E₁ : D) {E₂ : D} (hE₂ : ¬ IsZero E₂) :
    1 ≤ complexity E₁ E₂ 0 := by
  rw [complexity_of_not_isZero E₁ hE₂]; refine le_iInf fun T ↦ ?_
  cases h : T.shifts with
  | nil => exact (T.shifts_ne_nil_of_not_isZero hE₂ h).elim
  | cons n ns => simp [ExtensionTower.weight_def, h]

/-- An object `G` is a *split generator* of `D` if every object admits an `ExtensionTower G E`. -/
def IsSplitGenerator (G : D) : Prop := ∀ E : D, Nonempty (ExtensionTower G E)

/-- Unfolding identity for `CategoryTheory.Triangulated.IsSplitGenerator`. -/
theorem isSplitGenerator_def (G : D) :
    IsSplitGenerator G = ∀ E : D, Nonempty (ExtensionTower G E) := rfl

/-- Characterization of `IsSplitGenerator` via existence of extension towers. -/
@[grind =]
theorem isSplitGenerator_iff (G : D) :
    IsSplitGenerator G ↔ ∀ E : D, Nonempty (ExtensionTower G E) := Iff.rfl

/-- `G` is a split generator iff `complexity G E t < ⊤` for all `E : D`. -/
theorem isSplitGenerator_iff_forall_complexity_lt_top (G : D) (t : ℝ) :
    IsSplitGenerator G ↔ ∀ E : D, complexity G E t < ⊤ := by
  simp only [isSplitGenerator_iff, complexity_lt_top_iff]

end ExtensionTowers

/-! ### Graded Hom-finiteness, Ext support, and Ext-distance -/

section ExtDistanceDefs

variable (k : Type u_k) [Field k]

/-- A `k`-linear category with `ℤ`-shift over a field `k` is *graded Hom-finite* if for all
`X, Y : D`, every `X ⟶ Y⟦n⟧` is finite-dimensional over `k` and only finitely many `n : ℤ` satisfy
`¬ Subsingleton (X ⟶ Y⟦n⟧)`. -/
class IsGradHomFinite (D : Type u) [Category.{v} D] [HasShift D ℤ] [Preadditive D]
    [Linear k D] : Prop where
  /-- Every shifted morphism space is finite-dimensional. -/
  finiteDimensional_hom_shift (X Y : D) (n : ℤ) : FiniteDimensional k (X ⟶ Y⟦n⟧)
  /-- Only finitely many integer shifts have nontrivial morphisms. -/
  finite_hom_shift_support (X Y : D) : ({n : ℤ | ¬ Subsingleton (X ⟶ Y⟦n⟧)}).Finite

/-- Unfolding characterization of `IsGradHomFinite`. -/
theorem isGradHomFinite_iff (D : Type u) [Category.{v} D] [HasShift D ℤ] [Preadditive D]
    [Linear k D] : IsGradHomFinite k D ↔
      ∀ X Y : D, (∀ n : ℤ, FiniteDimensional k (X ⟶ Y⟦n⟧)) ∧
        ({n : ℤ | ¬ Subsingleton (X ⟶ Y⟦n⟧)}).Finite :=
  ⟨fun h X Y ↦ ⟨h.1 X Y, h.2 X Y⟩, fun h ↦ ⟨fun X Y ↦ (h X Y).1, fun X Y ↦ (h X Y).2⟩⟩

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [Preadditive D] [Linear k D]

/-- Fan–Fu–Ouchi Ext-distance
$\varepsilon_t(E_1, E_2) = \sum_{n \in \mathbb{Z}} \dim_k \mathrm{Hom}(E_1, E_2[-n]) e^{nt}$. -/
noncomputable def extDistance (E₁ E₂ : D) (t : ℝ) : ℝ :=
  ∑' n : ℤ, (Module.finrank k (E₁ ⟶ E₂⟦-n⟧) : ℝ) * Real.exp ((n : ℝ) * t)

/-- Unfolding identity for `CategoryTheory.Triangulated.extDistance`. -/
theorem extDistance_def (E₁ E₂ : D) (t : ℝ) : extDistance k E₁ E₂ t =
    ∑' n : ℤ, (Module.finrank k (E₁ ⟶ E₂⟦-n⟧) : ℝ) * Real.exp ((n : ℝ) * t) := rfl

/-- The Ext-distance is always nonnegative. -/
theorem extDistance_nonneg (E₁ E₂ : D) (t : ℝ) : 0 ≤ extDistance k E₁ E₂ t :=
  tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

private noncomputable def linearEquiv_hom_congr {X X' Y Y' : D} (eX : X ≅ X') (eY : Y ≅ Y') :
    (X ⟶ Y) ≃ₗ[k] (X' ⟶ Y') where
  toFun f := eX.inv ≫ f ≫ eY.hom
  invFun g := eX.hom ≫ g ≫ eY.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' c f := by simp [Linear.comp_smul, Linear.smul_comp]

/-- Isomorphism invariance of `extDistance`. -/
theorem extDistance_congr {E₁ E₁' E₂ E₂' : D} (e₁ : E₁ ≅ E₁') (e₂ : E₂ ≅ E₂') (t : ℝ) :
    extDistance k E₁ E₂ t = extDistance k E₁' E₂' t := by
  simp only [extDistance_def]; congr 1; ext n
  rw [(linearEquiv_hom_congr k e₁ ((shiftFunctor D (-n)).mapIso e₂)).finrank_eq]

end ExtDistanceDefs

section ExtSupport

variable {D : Type u} [Category.{v} D] [HasShift D ℤ]

/-- Graded Ext support $\{n \in \mathbb{Z} \mid \mathrm{Hom}(E_1, E_2[-n]) \neq 0\}$. -/
def extSupport (E₁ E₂ : D) : Set ℤ := {n : ℤ | ¬ Subsingleton (E₁ ⟶ E₂⟦-n⟧)}

/-- Unfolding identity for `CategoryTheory.Triangulated.extSupport`. -/
theorem extSupport_def (E₁ E₂ : D) :
    extSupport E₁ E₂ = {n : ℤ | ¬ Subsingleton (E₁ ⟶ E₂⟦-n⟧)} := rfl

/-- Membership characterization of `extSupport`. -/
@[simp, grind =]
theorem mem_extSupport_iff (E₁ E₂ : D) (n : ℤ) :
    n ∈ extSupport E₁ E₂ ↔ ¬ Subsingleton (E₁ ⟶ E₂⟦-n⟧) := Iff.rfl

/-- Upper Ext-distance $\varepsilon^+(E_1, E_2) = \max \mathrm{extSupport}(E_1, E_2)$, defaulting
to `0` when the support is empty or infinite. -/
noncomputable def extTopShift (E₁ E₂ : D) : ℤ :=
  by classical exact if h : (extSupport E₁ E₂).Finite ∧ (extSupport E₁ E₂).Nonempty
    then h.1.toFinset.max' (h.1.toFinset_nonempty.mpr h.2) else 0

/-- Unfolding identity for `CategoryTheory.Triangulated.extTopShift`. -/
theorem extTopShift_def (E₁ E₂ : D) : extTopShift E₁ E₂ =
    by classical exact if h : (extSupport E₁ E₂).Finite ∧ (extSupport E₁ E₂).Nonempty
      then h.1.toFinset.max' (h.1.toFinset_nonempty.mpr h.2) else 0 := rfl

/-- Lower Ext-distance $\varepsilon^-(E_1, E_2) = \min \mathrm{extSupport}(E_1, E_2)$, defaulting
to `0` when the support is empty or infinite. -/
noncomputable def extBotShift (E₁ E₂ : D) : ℤ :=
  by classical exact if h : (extSupport E₁ E₂).Finite ∧ (extSupport E₁ E₂).Nonempty
    then h.1.toFinset.min' (h.1.toFinset_nonempty.mpr h.2) else 0

/-- Unfolding identity for `CategoryTheory.Triangulated.extBotShift`. -/
theorem extBotShift_def (E₁ E₂ : D) : extBotShift E₁ E₂ =
    by classical exact if h : (extSupport E₁ E₂).Finite ∧ (extSupport E₁ E₂).Nonempty
      then h.1.toFinset.min' (h.1.toFinset_nonempty.mpr h.2) else 0 := rfl

/-- On finite nonempty support, `extTopShift E₁ E₂ ∈ extSupport E₁ E₂`. -/
theorem extTopShift_mem_extSupport {E₁ E₂ : D} (hfin : (extSupport E₁ E₂).Finite)
    (hne : (extSupport E₁ E₂).Nonempty) : extTopShift E₁ E₂ ∈ extSupport E₁ E₂ := by
  classical rw [extTopShift_def]; split_ifs with h
  · exact h.1.mem_toFinset.mp (Finset.max'_mem _ _)
  · exact (h ⟨hfin, hne⟩).elim

/-- Every shift in a finite `extSupport E₁ E₂` is at most `extTopShift E₁ E₂`. -/
theorem le_extTopShift_of_mem {E₁ E₂ : D} (hfin : (extSupport E₁ E₂).Finite) {n : ℤ}
    (hn : n ∈ extSupport E₁ E₂) : n ≤ extTopShift E₁ E₂ := by
  classical rw [extTopShift_def]; split_ifs with h
  · exact Finset.le_max' _ n (h.1.mem_toFinset.mpr hn)
  · exact (h ⟨hfin, ⟨n, hn⟩⟩).elim

/-- Upper characterization of `extTopShift` on finite nonempty support. -/
theorem extTopShift_le_of_forall {E₁ E₂ : D} (hfin : (extSupport E₁ E₂).Finite)
    (hne : (extSupport E₁ E₂).Nonempty) {M : ℤ} (hM : ∀ n ∈ extSupport E₁ E₂, n ≤ M) :
    extTopShift E₁ E₂ ≤ M := hM _ (extTopShift_mem_extSupport hfin hne)

/-- On finite nonempty support, `extBotShift E₁ E₂ ∈ extSupport E₁ E₂`. -/
theorem extBotShift_mem_extSupport {E₁ E₂ : D} (hfin : (extSupport E₁ E₂).Finite)
    (hne : (extSupport E₁ E₂).Nonempty) : extBotShift E₁ E₂ ∈ extSupport E₁ E₂ := by
  classical rw [extBotShift_def]; split_ifs with h
  · exact h.1.mem_toFinset.mp (Finset.min'_mem _ _)
  · exact (h ⟨hfin, hne⟩).elim

/-- Every shift in a finite `extSupport E₁ E₂` is at least `extBotShift E₁ E₂`. -/
theorem extBotShift_le_of_mem {E₁ E₂ : D} (hfin : (extSupport E₁ E₂).Finite) {n : ℤ}
    (hn : n ∈ extSupport E₁ E₂) : extBotShift E₁ E₂ ≤ n := by
  classical rw [extBotShift_def]; split_ifs with h
  · exact Finset.min'_le _ n (h.1.mem_toFinset.mpr hn)
  · exact (h ⟨hfin, ⟨n, hn⟩⟩).elim

/-- Lower characterization of `extBotShift` on finite nonempty support. -/
theorem le_extBotShift_of_forall {E₁ E₂ : D} (hfin : (extSupport E₁ E₂).Finite)
    (hne : (extSupport E₁ E₂).Nonempty) {m : ℤ} (hm : ∀ n ∈ extSupport E₁ E₂, m ≤ n) :
    m ≤ extBotShift E₁ E₂ := hm _ (extBotShift_mem_extSupport hfin hne)

/-- Always `extBotShift E₁ E₂ ≤ extTopShift E₁ E₂`. -/
theorem extBotShift_le_extTopShift (E₁ E₂ : D) : extBotShift E₁ E₂ ≤ extTopShift E₁ E₂ := by
  classical by_cases h : (extSupport E₁ E₂).Finite ∧ (extSupport E₁ E₂).Nonempty
  · exact extBotShift_le_of_mem h.1 (extTopShift_mem_extSupport h.1 h.2)
  · simp [extBotShift_def, extTopShift_def, h]

/-- Isomorphism invariance of `extSupport`. -/
theorem extSupport_congr {E₁ E₁' E₂ E₂' : D} (e₁ : E₁ ≅ E₁') (e₂ : E₂ ≅ E₂') :
    extSupport E₁ E₂ = extSupport E₁' E₂' := by
  ext n; exact not_congr (e₁.homCongr ((shiftFunctor D (-n)).mapIso e₂)).subsingleton_congr

/-- Isomorphism invariance of `extTopShift`. -/
theorem extTopShift_congr {E₁ E₁' E₂ E₂' : D} (e₁ : E₁ ≅ E₁') (e₂ : E₂ ≅ E₂') :
    extTopShift E₁ E₂ = extTopShift E₁' E₂' := by
  have hs := extSupport_congr e₁ e₂; classical simp only [extTopShift_def, hs]

/-- Isomorphism invariance of `extBotShift`. -/
theorem extBotShift_congr {E₁ E₁' E₂ E₂' : D} (e₁ : E₁ ≅ E₁') (e₂ : E₂ ≅ E₂') :
    extBotShift E₁ E₂ = extBotShift E₁' E₂' := by
  have hs := extSupport_congr e₁ e₂; classical simp only [extBotShift_def, hs]

/-- Shifting the second argument translates `extSupport` by `+ m`. -/
theorem extSupport_shift_right (E₁ E₂ : D) (m : ℤ) :
    extSupport E₁ (E₂⟦m⟧) = (· + m) '' extSupport E₁ E₂ := by
  ext r; simp only [mem_extSupport_iff, Set.mem_image]
  exact ⟨fun hr ↦ ⟨r - m, fun h ↦ hr (((Iso.refl E₁).homCongr
      ((shiftFunctorAdd' D m (-r) (-(r - m)) (by omega)).symm.app E₂)).subsingleton_congr.mpr h),
      sub_add_cancel r m⟩,
    fun ⟨n, hn, hnm⟩ ↦ hnm ▸ fun h ↦ hn (((Iso.refl E₁).homCongr
      ((shiftFunctorAdd' D m (-(n + m)) (-n) (by omega)).symm.app E₂)).subsingleton_congr.mp h)⟩

end ExtSupport

section ExtDistanceTheory

variable (k : Type u_k) [Field k]
variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [Preadditive D] [Linear k D]

/-- In a graded Hom-finite category, `extSupport E₁ E₂` is finite. -/
theorem finite_extSupport [IsGradHomFinite k D] (E₁ E₂ : D) : (extSupport E₁ E₂).Finite :=
  show (Neg.neg ⁻¹' {n : ℤ | ¬ Subsingleton (E₁ ⟶ E₂⟦n⟧)}).Finite from
    (IsGradHomFinite.finite_hom_shift_support (k := k) E₁ E₂).preimage neg_injective.injOn

variable {k}

/-- Under `IsGradHomFinite k D`, `extDistance` equals the finite sum over `extSupport E₁ E₂`. -/
theorem extDistance_eq_sum_finset [IsGradHomFinite k D] (E₁ E₂ : D) (t : ℝ) :
    extDistance k E₁ E₂ t = ∑ n ∈ (finite_extSupport k E₁ E₂).toFinset,
      (Module.finrank k (E₁ ⟶ E₂⟦-n⟧) : ℝ) * Real.exp ((n : ℝ) * t) := by
  refine tsum_eq_sum fun n hn ↦ ?_
  have : Subsingleton (E₁ ⟶ E₂⟦-n⟧) :=
    not_not.mp fun h ↦ hn ((finite_extSupport k E₁ E₂).mem_toFinset.mpr h)
  simp [Module.finrank_zero_of_subsingleton]

/-- Under `IsGradHomFinite k D`, `0 < extDistance k E₁ E₂ t ↔ (extSupport E₁ E₂).Nonempty`. -/
theorem extDistance_pos_iff [IsGradHomFinite k D] (E₁ E₂ : D) (t : ℝ) :
    0 < extDistance k E₁ E₂ t ↔ (extSupport E₁ E₂).Nonempty := by
  rw [extDistance_eq_sum_finset]
  refine ⟨fun hpos ↦ by_contra fun hemp ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · rw [Set.Finite.toFinset_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp),
      Finset.sum_empty] at hpos; exact lt_irrefl 0 hpos
  · have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) E₁ E₂ (-n)
    have _ := not_subsingleton_iff_nontrivial.mp hn
    have hterm : 0 < (Module.finrank k (E₁ ⟶ E₂⟦-n⟧) : ℝ) * Real.exp ((n : ℝ) * t) :=
      mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Real.exp_pos _)
    exact hterm.trans_le (Finset.single_le_sum
      (f := fun m : ℤ ↦ (Module.finrank k (E₁ ⟶ E₂⟦-m⟧) : ℝ) * Real.exp ((m : ℝ) * t))
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      ((finite_extSupport k E₁ E₂).mem_toFinset.mpr hn))

/-- If `E₂` is zero, then `extDistance k E₁ E₂ t = 0`. -/
theorem extDistance_of_isZero_right [∀ n : ℤ, (shiftFunctor D n).Additive]
    (E₁ : D) {E₂ : D} (hE₂ : IsZero E₂) (t : ℝ) : extDistance k E₁ E₂ t = 0 := by
  have hz (n : ℤ) : Subsingleton (E₁ ⟶ E₂⟦-n⟧) :=
    ⟨fun f g ↦ ((shiftFunctor D (-n)).map_isZero hE₂).eq_of_tgt f g⟩
  simp [extDistance_def, Module.finrank_zero_of_subsingleton]

/-- Right shift law: $\varepsilon_t(E_1, E_2[m]) = e^{mt} \varepsilon_t(E_1, E_2)$. -/
theorem extDistance_shift_right [IsGradHomFinite k D] (E₁ E₂ : D) (m : ℤ) (t : ℝ) :
    extDistance k E₁ (E₂⟦m⟧) t = Real.exp ((m : ℝ) * t) * extDistance k E₁ E₂ t := by
  rw [extDistance_eq_sum_finset, extDistance_eq_sum_finset, Finset.mul_sum]
  refine Finset.sum_bij (fun r _ ↦ r - m) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n + m, (finite_extSupport k E₁ (E₂⟦m⟧)).mem_toFinset.mpr
      (by rw [extSupport_shift_right]
          exact ⟨n, (finite_extSupport k E₁ E₂).mem_toFinset.mp hn, rfl⟩), by omega⟩)
    fun r _ ↦ ?_
  · rw [Set.Finite.mem_toFinset, extSupport_shift_right] at hr
    obtain ⟨n, hn, rfl⟩ := hr; simpa using (finite_extSupport k E₁ E₂).mem_toFinset.mpr hn
  · have hfr : Module.finrank k (E₁ ⟶ (E₂⟦m⟧)⟦-r⟧) = Module.finrank k (E₁ ⟶ E₂⟦-(r - m)⟧) :=
      (linearEquiv_hom_congr k (Iso.refl E₁)
        ((shiftFunctorAdd' D m (-r) (-(r - m)) (by omega)).symm.app E₂)).finrank_eq
    rw [hfr, show (r : ℝ) * t = (m : ℝ) * t + ((r - m : ℤ) : ℝ) * t by push_cast; ring,
      Real.exp_add]; ring

/-- Left shift law: $\varepsilon_t(E_1[m], E_2) = e^{-mt} \varepsilon_t(E_1, E_2)$. -/
theorem extDistance_shift_left [IsGradHomFinite k D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Linear k] (E₁ E₂ : D) (m : ℤ) (t : ℝ) :
    extDistance k (E₁⟦m⟧) E₂ t = Real.exp (-(m : ℝ) * t) * extDistance k E₁ E₂ t := by
  have heq (n : ℤ) : (E₁⟦m⟧ ⟶ E₂⟦-n⟧) ≃ₗ[k] (E₁ ⟶ E₂⟦-(n + m)⟧) :=
    (shiftFunctor D (-m)).homLinearEquiv k (E₁⟦m⟧) (E₂⟦-n⟧) ≪≫ₗ
      linearEquiv_hom_congr k (shiftShiftNeg E₁ m)
        ((shiftFunctorAdd' D (-n) (-m) (-(n + m)) (by omega)).symm.app E₂)
  rw [extDistance_eq_sum_finset, extDistance_eq_sum_finset, Finset.mul_sum]
  refine Finset.sum_bij (fun n _ ↦ n + m)
    (fun n hn ↦ (finite_extSupport k E₁ E₂).mem_toFinset.mpr fun h ↦
      ((finite_extSupport k (E₁⟦m⟧) E₂).mem_toFinset.mp hn)
        ((heq n).toEquiv.subsingleton_congr.mpr h))
    (fun _ _ _ _ h ↦ by omega)
    (fun r hr ↦ ⟨r - m, (finite_extSupport k (E₁⟦m⟧) E₂).mem_toFinset.mpr fun h ↦
      ((finite_extSupport k E₁ E₂).mem_toFinset.mp hr)
        (by simpa using (heq (r - m)).toEquiv.subsingleton_congr.mp h), by omega⟩)
    fun n _ ↦ by
      rw [(heq n).finrank_eq,
        show (n : ℝ) * t = -(m : ℝ) * t + ((n + m : ℤ) : ℝ) * t by push_cast; ring, Real.exp_add]
      ring

/-- Shifting the second argument adds `m` to `extTopShift` on nonempty support. -/
theorem extTopShift_shift_right [IsGradHomFinite k D] {E₁ E₂ : D}
    (hne : (extSupport E₁ E₂).Nonempty) (m : ℤ) :
    extTopShift E₁ (E₂⟦m⟧) = extTopShift E₁ E₂ + m := by
  have hf := finite_extSupport k E₁ E₂; have hf' := finite_extSupport k E₁ (E₂⟦m⟧)
  refine le_antisymm (extTopShift_le_of_forall hf' (extSupport_shift_right E₁ E₂ m ▸ hne.image _)
    fun r hr ↦ by obtain ⟨n, hn, rfl⟩ := (extSupport_shift_right E₁ E₂ m ▸ hr)
                  exact add_le_add_left (le_extTopShift_of_mem hf hn) m)
    (le_extTopShift_of_mem hf' (extSupport_shift_right E₁ E₂ m ▸
      ⟨_, extTopShift_mem_extSupport hf hne, rfl⟩))

/-- Shifting the second argument adds `m` to `extBotShift` on nonempty support. -/
theorem extBotShift_shift_right [IsGradHomFinite k D] {E₁ E₂ : D}
    (hne : (extSupport E₁ E₂).Nonempty) (m : ℤ) :
    extBotShift E₁ (E₂⟦m⟧) = extBotShift E₁ E₂ + m := by
  have hf := finite_extSupport k E₁ E₂; have hf' := finite_extSupport k E₁ (E₂⟦m⟧)
  refine le_antisymm (extBotShift_le_of_mem hf' (extSupport_shift_right E₁ E₂ m ▸
      ⟨_, extBotShift_mem_extSupport hf hne, rfl⟩))
    (le_extBotShift_of_forall hf' (extSupport_shift_right E₁ E₂ m ▸ hne.image _) fun r hr ↦ by
      obtain ⟨n, hn, rfl⟩ := (extSupport_shift_right E₁ E₂ m ▸ hr)
      exact add_le_add_left (extBotShift_le_of_mem hf hn) m)

/-- **Log-convexity of Ext-distance**: on nonempty support, `t ↦ Real.log (extDistance k E₁ E₂ t)`
is convex on `Set.univ`. -/
theorem convexOn_log_extDistance [IsGradHomFinite k D] {E₁ E₂ : D}
    (hne : (extSupport E₁ E₂).Nonempty) :
    ConvexOn ℝ Set.univ (fun t ↦ Real.log (extDistance k E₁ E₂ t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpos (t : ℝ) : 0 < extDistance k E₁ E₂ t := (extDistance_pos_iff E₁ E₂ t).mpr hne
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  let s := (finite_extSupport k E₁ E₂).toFinset
  let d (n : ℤ) : ℝ := Module.finrank k (E₁ ⟶ E₂⟦-n⟧)
  have hpq : (1 / a).HolderConjugate (1 / b) := Real.holderConjugate_iff.mpr
    ⟨by rw [one_div, one_lt_inv₀ ha_pos]; linarith, by simp [hab]⟩
  have h := Real.inner_le_Lp_mul_Lq s (fun n ↦ (d n * Real.exp (n * x)) ^ a)
    (fun n ↦ (d n * Real.exp (n * y)) ^ b) hpq
  have hmul : ∑ n ∈ s, (d n * Real.exp (n * x)) ^ a * (d n * Real.exp (n * y)) ^ b =
      extDistance k E₁ E₂ (a * x + b * y) := by
    rw [extDistance_eq_sum_finset]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd : 0 ≤ d n := Nat.cast_nonneg _
    rw [Real.mul_rpow hd (Real.exp_pos _).le, Real.mul_rpow hd (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add' hd (by linarith),
      hab, Real.rpow_one, ← Real.exp_add]; congr 2; ring
  have hpow (c z : ℝ) (hc0 : c ≠ 0) :
      (∑ n ∈ s, |(d n * Real.exp (n * z)) ^ c| ^ (1 / c)) ^ (1 / (1 / c)) =
        extDistance k E₁ E₂ z ^ c := by
    rw [one_div_one_div, extDistance_eq_sum_finset]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hnn : 0 ≤ d n * Real.exp (n * z) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    rw [abs_of_nonneg (Real.rpow_nonneg hnn c), ← Real.rpow_mul hnn, mul_one_div_cancel hc0,
      Real.rpow_one]
  rw [hmul, hpow a x ha_pos.ne', hpow b y hb_pos.ne'] at h
  exact (Real.log_le_log (hpos _) h).trans_eq (by
    rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) a).ne' (Real.rpow_pos_of_pos (hpos y) b).ne',
      Real.log_rpow (hpos x), Real.log_rpow (hpos y), smul_eq_mul, smul_eq_mul])

private lemma exp_mem_le_extDistance [IsGradHomFinite k D] {E₁ E₂ : D} {n : ℤ}
    (hn : n ∈ extSupport E₁ E₂) (t : ℝ) : Real.exp ((n : ℝ) * t) ≤ extDistance k E₁ E₂ t := by
  have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) E₁ E₂ (-n)
  have _ := not_subsingleton_iff_nontrivial.mp hn
  have h1 : (1 : ℝ) ≤ Module.finrank k (E₁ ⟶ E₂⟦-n⟧) := by
    exact_mod_cast Module.finrank_pos (R := k) (M := E₁ ⟶ E₂⟦-n⟧)
  have hle : Real.exp ((n : ℝ) * t) ≤
      (Module.finrank k (E₁ ⟶ E₂⟦-n⟧) : ℝ) * Real.exp ((n : ℝ) * t) := by
    simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((n : ℝ) * t)).le
  rw [extDistance_eq_sum_finset]
  exact hle.trans (Finset.single_le_sum
    (f := fun m : ℤ ↦ (Module.finrank k (E₁ ⟶ E₂⟦-m⟧) : ℝ) * Real.exp ((m : ℝ) * t))
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    ((finite_extSupport k E₁ E₂).mem_toFinset.mpr hn))

/-- Lower bound $e^{\varepsilon^+(E_1, E_2) t} \le \varepsilon_t(E_1, E_2)$. -/
theorem exp_extTopShift_mul_le_extDistance [IsGradHomFinite k D] {E₁ E₂ : D}
    (hne : (extSupport E₁ E₂).Nonempty) (t : ℝ) :
    Real.exp ((extTopShift E₁ E₂ : ℝ) * t) ≤ extDistance k E₁ E₂ t :=
  exp_mem_le_extDistance (extTopShift_mem_extSupport (finite_extSupport k E₁ E₂) hne) t

/-- Upper bound $\varepsilon_t(E_1, E_2) \le \varepsilon_0(E_1, E_2) e^{\varepsilon^+(E_1, E_2) t}$
for `t ≥ 0`. -/
theorem extDistance_le_extDistance_zero_mul_exp_extTopShift [IsGradHomFinite k D]
    (E₁ E₂ : D) {t : ℝ} (ht : 0 ≤ t) :
    extDistance k E₁ E₂ t ≤ extDistance k E₁ E₂ 0 * Real.exp ((extTopShift E₁ E₂ : ℝ) * t) := by
  rw [extDistance_eq_sum_finset, extDistance_eq_sum_finset, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hle : (n : ℝ) ≤ extTopShift E₁ E₂ := by
    exact_mod_cast le_extTopShift_of_mem (finite_extSupport k E₁ E₂)
      ((finite_extSupport k E₁ E₂).mem_toFinset.mp hn)
  simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle ht))
    (Nat.cast_nonneg _)

/-- Lower bound $e^{\varepsilon^-(E_1, E_2) t} \le \varepsilon_t(E_1, E_2)$. -/
theorem exp_extBotShift_mul_le_extDistance [IsGradHomFinite k D] {E₁ E₂ : D}
    (hne : (extSupport E₁ E₂).Nonempty) (t : ℝ) :
    Real.exp ((extBotShift E₁ E₂ : ℝ) * t) ≤ extDistance k E₁ E₂ t :=
  exp_mem_le_extDistance (extBotShift_mem_extSupport (finite_extSupport k E₁ E₂) hne) t

/-- Upper bound $\varepsilon_t(E_1, E_2) \le \varepsilon_0(E_1, E_2) e^{\varepsilon^-(E_1, E_2) t}$
for `t ≤ 0`. -/
theorem extDistance_le_extDistance_zero_mul_exp_extBotShift [IsGradHomFinite k D]
    (E₁ E₂ : D) {t : ℝ} (ht : t ≤ 0) :
    extDistance k E₁ E₂ t ≤ extDistance k E₁ E₂ 0 * Real.exp ((extBotShift E₁ E₂ : ℝ) * t) := by
  rw [extDistance_eq_sum_finset, extDistance_eq_sum_finset, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hle : (extBotShift E₁ E₂ : ℝ) ≤ n := by
    exact_mod_cast extBotShift_le_of_mem (finite_extSupport k E₁ E₂)
      ((finite_extSupport k E₁ E₂).mem_toFinset.mp hn)
  simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hle ht))
    (Nat.cast_nonneg _)

/-! ### Serre duality symmetry of Ext-distance -/

private noncomputable def serre_hom_shift_linearEquiv (S : SerreFunctor k D)
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k]
    (E₁ E₂ : D) (n : ℤ) : Module.Dual k (E₂ ⟶ E₁⟦n⟧) ≃ₗ[k] (E₁ ⟶ (S.functor.obj E₂)⟦-n⟧) :=
  S.homEquiv E₂ (E₁⟦n⟧) ≪≫ₗ (shiftFunctor D (-n)).homLinearEquiv k _ _ ≪≫ₗ
    linearEquiv_hom_congr k (shiftShiftNeg E₁ n) (Iso.refl _)

/-- Serre duality negates the Ext support:
`extSupport E₁ (S.functor.obj E₂) = Neg.neg '' extSupport E₂ E₁`. -/
theorem extSupport_serreFunctor_right (S : SerreFunctor k D)
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k] (E₁ E₂ : D) :
    extSupport E₁ (S.functor.obj E₂) = Neg.neg '' extSupport E₂ E₁ := by
  ext n; simp only [mem_extSupport_iff, Set.mem_image]
  refine ⟨fun hn ↦ ⟨-n, fun hs ↦ hn ((serre_hom_shift_linearEquiv S E₁ E₂ n).toEquiv
    |>.subsingleton_congr.mp ((Module.subsingleton_dual_iff k).mpr (by simpa using hs))),
    neg_neg n⟩, fun ⟨m, hm, hmn⟩ ↦ hmn ▸ fun hs ↦ hm ((Module.subsingleton_dual_iff k).mp
      ((serre_hom_shift_linearEquiv S E₁ E₂ (-m)).toEquiv.subsingleton_congr.mpr hs))⟩

/-- **Serre duality symmetry of Ext-distance**:
$\varepsilon_t(E_1, S(E_2)) = \varepsilon_{-t}(E_2, E_1)$. -/
theorem extDistance_serreFunctor_right (S : SerreFunctor k D)
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k]
    [IsGradHomFinite k D] (E₁ E₂ : D) (t : ℝ) :
    extDistance k E₁ (S.functor.obj E₂) t = extDistance k E₂ E₁ (-t) := by
  rw [extDistance_eq_sum_finset, extDistance_eq_sum_finset]
  refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨-m, (finite_extSupport k E₁ _).mem_toFinset.mpr
      (extSupport_serreFunctor_right S E₁ E₂ ▸
        ⟨m, (finite_extSupport k E₂ E₁).mem_toFinset.mp hm, rfl⟩), neg_neg m⟩) fun n _ ↦ ?_
  · have hn' := (finite_extSupport k E₁ (S.functor.obj E₂)).mem_toFinset.mp hn
    rw [extSupport_serreFunctor_right S E₁ E₂] at hn'; obtain ⟨m, hm, rfl⟩ := hn'
    simpa using (finite_extSupport k E₂ E₁).mem_toFinset.mpr hm
  · have _ := S.finiteDimensional_hom E₂ (E₁⟦n⟧)
    rw [← (serre_hom_shift_linearEquiv S E₁ E₂ n).finrank_eq, Subspace.dual_finrank_eq, neg_neg]
    simp

/-- **Serre duality on upper Ext-distance**:
$\varepsilon^+(E_1, S(E_2)) = -\varepsilon^-(E_2, E_1)$. -/
theorem extTopShift_serreFunctor_right (S : SerreFunctor k D)
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k]
    [IsGradHomFinite k D] {E₁ E₂ : D} (hne : (extSupport E₂ E₁).Nonempty) :
    extTopShift E₁ (S.functor.obj E₂) = - extBotShift E₂ E₁ := by
  have hf2 := finite_extSupport k E₂ E₁; have hf1 := finite_extSupport k E₁ (S.functor.obj E₂)
  have hs := extSupport_serreFunctor_right S E₁ E₂
  refine le_antisymm (extTopShift_le_of_forall hf1 (hs ▸ hne.image _) fun n hn ↦ by
      obtain ⟨m, hm, rfl⟩ := hs ▸ hn; exact neg_le_neg (extBotShift_le_of_mem hf2 hm))
    (le_extTopShift_of_mem hf1 (hs ▸ ⟨_, extBotShift_mem_extSupport hf2 hne, rfl⟩))

/-- **Serre duality on lower Ext-distance**:
$\varepsilon^-(E_1, S(E_2)) = -\varepsilon^+(E_2, E_1)$. -/
theorem extBotShift_serreFunctor_right (S : SerreFunctor k D)
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k]
    [IsGradHomFinite k D] {E₁ E₂ : D} (hne : (extSupport E₂ E₁).Nonempty) :
    extBotShift E₁ (S.functor.obj E₂) = - extTopShift E₂ E₁ := by
  have hf2 := finite_extSupport k E₂ E₁; have hf1 := finite_extSupport k E₁ (S.functor.obj E₂)
  have hs := extSupport_serreFunctor_right S E₁ E₂
  refine le_antisymm (extBotShift_le_of_mem hf1 (hs ▸ ⟨_, extTopShift_mem_extSupport hf2 hne, rfl⟩))
    (le_extBotShift_of_forall hf1 (hs ▸ hne.image _) fun n hn ↦ by
      obtain ⟨m, hm, rfl⟩ := hs ▸ hn; exact neg_le_neg (le_extTopShift_of_mem hf2 hm))

end ExtDistanceTheory

section ExtDistanceTriangulated

variable {k : Type u_k} [Field k]
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear k D]

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
private lemma extDistance_eq_sum_of_subset {E₁ W : D} {s : Finset ℤ}
    (hs : extSupport E₁ W ⊆ s) (t : ℝ) : extDistance k E₁ W t =
    ∑ n ∈ s, (Module.finrank k (E₁ ⟶ W⟦-n⟧) : ℝ) * Real.exp ((n : ℝ) * t) :=
  tsum_eq_sum fun n hn ↦ by
    have : Subsingleton (E₁ ⟶ W⟦-n⟧) := not_not.mp fun h ↦ hn (hs h)
    simp [Module.finrank_zero_of_subsingleton]

/-- Triangle subadditivity of `extDistance`: for distinguished $X \to Y \to Z \to X[1]$,
$\varepsilon_t(E_1, Y) \le \varepsilon_t(E_1, X) + \varepsilon_t(E_1, Z)$. -/
theorem extDistance_triangle_le [IsGradHomFinite k D] (E₁ : D) {X Y Z : D}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang D) (t : ℝ) :
    extDistance k E₁ Y t ≤ extDistance k E₁ X t + extDistance k E₁ Z t := by
  have hS := ((finite_extSupport k E₁ X).union (finite_extSupport k E₁ Y)).union
    (finite_extSupport k E₁ Z)
  rw [extDistance_eq_sum_of_subset (fun n h ↦ hS.mem_toFinset.mpr (Or.inl (Or.inr h))) t,
    extDistance_eq_sum_of_subset (fun n h ↦ hS.mem_toFinset.mpr (Or.inl (Or.inl h))) t,
    extDistance_eq_sum_of_subset (fun n h ↦ hS.mem_toFinset.mpr (Or.inr h)) t,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  let Tn := (Triangle.mk u v w)⟦-n⟧
  have hTn : Tn ∈ distTriang D := Triangle.shift_distinguished _ hT (-n)
  have _ : FiniteDimensional k (E₁ ⟶ Tn.obj₁) :=
    IsGradHomFinite.finiteDimensional_hom_shift (k := k) E₁ X (-n)
  have _ : FiniteDimensional k (E₁ ⟶ Tn.obj₂) :=
    IsGradHomFinite.finiteDimensional_hom_shift (k := k) E₁ Y (-n)
  have _ : FiniteDimensional k (E₁ ⟶ Tn.obj₃) :=
    IsGradHomFinite.finiteDimensional_hom_shift (k := k) E₁ Z (-n)
  let f₁ : (E₁ ⟶ Tn.obj₁) →ₗ[k] (E₁ ⟶ Tn.obj₂) := Linear.rightComp k E₁ Tn.mor₁
  let f₂ : (E₁ ⟶ Tn.obj₂) →ₗ[k] (E₁ ⟶ Tn.obj₃) := Linear.rightComp k E₁ Tn.mor₂
  have hk : Module.finrank k (LinearMap.ker f₂) ≤ Module.finrank k (LinearMap.range f₁) :=
    Submodule.finrank_mono fun g hg ↦ let ⟨h, hh⟩ := Triangle.coyoneda_exact₂ Tn hTn g hg
      ⟨h, hh.symm⟩
  have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker f₂)
  have hrn1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker f₁)
  rw [f₂.quotKerEquivRange.finrank_eq] at hrn; rw [f₁.quotKerEquivRange.finrank_eq] at hrn1
  have hr2 := Submodule.finrank_le (LinearMap.range f₂)
  have hdim : Module.finrank k (E₁ ⟶ Y⟦-n⟧) ≤
      Module.finrank k (E₁ ⟶ X⟦-n⟧) + Module.finrank k (E₁ ⟶ Z⟦-n⟧) := by
    change Module.finrank k (E₁ ⟶ Tn.obj₂) ≤
      Module.finrank k (E₁ ⟶ Tn.obj₁) + Module.finrank k (E₁ ⟶ Tn.obj₃); omega
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) (Real.exp_pos _).le

/-- Direct-summand monotonicity: $\varepsilon_t(E_1, X) \le \varepsilon_t(E_1, X \oplus Y)$. -/
theorem extDistance_le_biprod_left [IsGradHomFinite k D] (E₁ X Y : D) (t : ℝ) :
    extDistance k E₁ X t ≤ extDistance k E₁ (X ⊞ Y) t := by
  have hS := (finite_extSupport k E₁ X).union (finite_extSupport k E₁ (X ⊞ Y))
  rw [extDistance_eq_sum_of_subset (fun n h ↦ hS.mem_toFinset.mpr (Or.inl h)) t,
    extDistance_eq_sum_of_subset (fun n h ↦ hS.mem_toFinset.mpr (Or.inr h)) t]
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_)
    (Real.exp_pos _).le
  have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) E₁ X (-n)
  have _ := IsGradHomFinite.finiteDimensional_hom_shift (k := k) E₁ (X ⊞ Y) (-n)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := Linear.rightComp k E₁ ((biprod.inl : X ⟶ X ⊞ Y)⟦-n⟧')) fun g₁ g₂ hg ↦ ?_
  simpa [Category.assoc, ← Functor.map_comp] using
    congrArg (· ≫ (biprod.fst : X ⊞ Y ⟶ X)⟦-n⟧') hg

/-- Complexity upper bound on Ext-distance (for `complexity E₂ E₃ t < ⊤`):
$\varepsilon_t(E_1, E_3) \le \varepsilon_t(E_1, E_2) \cdot \delta_t(E_2, E_3)$. -/
theorem extDistance_comp_le_mul_complexity [IsGradHomFinite k D] {E₁ E₂ E₃ : D} {t : ℝ}
    (h23 : complexity E₂ E₃ t < ⊤) : ENNReal.ofReal (extDistance k E₁ E₃ t) ≤
      ENNReal.ofReal (extDistance k E₁ E₂ t) * complexity E₂ E₃ t := by
  by_cases h3 : IsZero E₃
  · simp [extDistance_of_isZero_right E₁ h3]
  · obtain ⟨T0⟩ := (complexity_lt_top_iff E₂ E₃ t).mp h23
    have : Nonempty (ExtensionTower E₂ E₃) := ⟨T0⟩
    rw [complexity_of_not_isZero E₂ h3,
      ENNReal.mul_iInf (fun h ↦ (ENNReal.ofReal_ne_top h).elim)]
    refine le_iInf fun T ↦ ?_
    have htower : ∀ (j : ℕ) (hj : j ≤ T.shifts.length),
        ENNReal.ofReal (extDistance k E₁ (T.obj ⟨j, Nat.lt_succ_of_le hj⟩) t) ≤
          ENNReal.ofReal (extDistance k E₁ E₂ t) *
            ((T.shifts.take j).map fun n : ℤ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * t))).sum := by
      intro j; induction j with
      | zero => intro _; simp [extDistance_of_isZero_right E₁ T.isZero_zero]
      | succ j ih =>
        intro hj
        refine ((ENNReal.ofReal_le_ofReal (extDistance_triangle_le E₁ (T.distTriang_step ⟨j, hj⟩)
          t)).trans_eq (ENNReal.ofReal_add (extDistance_nonneg k _ _ _)
            (extDistance_nonneg k _ _ _))).trans ?_
        rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, mul_add]
        refine add_le_add (ih (Nat.le_of_succ_le hj)) (le_of_eq ?_)
        have hidx : T.shifts[(⟨j, hj⟩ : Fin T.shifts.length)] = T.shifts[j] := rfl
        rw [hidx, extDistance_shift_right (k := k) E₁ E₂ T.shifts[j] t,
          ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
    have hlast := htower T.shifts.length le_rfl
    rw [List.take_length, ← ExtensionTower.weight_def] at hlast
    exact (ENNReal.ofReal_le_ofReal ((extDistance_congr k (Iso.refl E₁) e t).symm ▸
      extDistance_le_biprod_left E₁ E₃ F t)).trans hlast

end ExtDistanceTriangulated

/-! ### Concrete `[Nontrivial]` witnesses on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` -/

section BoundedDerivedRatWitness

attribute [local instance] HasDerivedCategory.standard

/-- Canonical nonzero generator $\mathbb{Q}[0]$ in `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
noncomputable abbrev boundedDerivedRatLine : DerivedCategory.Bounded (FGModuleCat.{0} ℚ) :=
  (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ)

/-- `boundedDerivedRatLine` is not zero. -/
theorem not_isZero_boundedDerivedRatLine : ¬ IsZero boundedDerivedRatLine := fun hZ ↦
  have hQ : IsZero (FGModuleCat.of ℚ ℚ) := IsZero.of_full_of_faithful_of_isZero
    (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0) _
    (DerivedCategory.Bounded.ι.map_isZero hZ)
  one_ne_zero ((FGModuleCat.isZero_iff_subsingleton.mp hQ).elim (1 : ℚ) 0)

/-- `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` is `Nontrivial`. -/
theorem nontrivial_boundedDerivedRat :
    Nontrivial (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  ⟨⟨0, boundedDerivedRatLine, fun h ↦ not_isZero_boundedDerivedRatLine (h ▸ Limits.isZero_zero _)⟩⟩

private lemma boundedDerivedRat_line_hom_zero {n : ℤ} (hn : n ≠ 0)
    (f : boundedDerivedRatLine ⟶ boundedDerivedRatLine⟦n⟧) : f = 0 := by
  apply DerivedCategory.Bounded.ι.map_injective; rw [Functor.map_zero]
  let e : DerivedCategory.Bounded.ι.obj (boundedDerivedRatLine⟦n⟧) ≅
      (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) (-n)).obj (FGModuleCat.of ℚ ℚ) :=
    (DerivedCategory.Bounded.ι.commShiftIso n).app boundedDerivedRatLine ≪≫
      ((DerivedCategory.singleFunctors (FGModuleCat.{0} ℚ)).shiftIso n (-n) 0
        (by omega)).app (FGModuleCat.of ℚ ℚ)
  rw [← cancel_mono e.hom, zero_comp]
  let g : (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ) ⟶
      (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) (-n)).obj (FGModuleCat.of ℚ ℚ) :=
    DerivedCategory.Bounded.ι.map f ≫ e.hom
  change g = 0
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact (DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).zero_of_isLE_of_isGE g
      0 (-n) (by omega) inferInstance inferInstance
  · have _ : Projective (FGModuleCat.of ℚ ℚ) := FGModuleCat.projective ℚ _
    exact DerivedCategory.singleFunctor_hom_eq_zero_of_projective (by omega) g

private noncomputable def boundedDerivedRatLine_endEquiv :
    (boundedDerivedRatLine ⟶ boundedDerivedRatLine) ≃ₗ[ℚ] ℚ :=
  DerivedCategory.Bounded.ι.homLinearEquiv (R := ℚ) _ _ ≪≫ₗ
    ((DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).homLinearEquiv (R := ℚ) _ _).symm ≪≫ₗ
    { toFun := fun f ↦ f.hom.hom (1 : ℚ)
      invFun := fun q ↦ FGModuleCat.ofHom (LinearMap.lsmul ℚ ℚ q)
      left_inv := fun f ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        simpa [mul_comm] using (f.hom.hom.map_smul x (1 : ℚ)).symm
      right_inv := fun q ↦ by simp [FGModuleCat.hom_hom_ofHom]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma exists_tower_fgRat (V : FGModuleCat.{0} ℚ) :
    Nonempty (ExtensionTower boundedDerivedRatLine
      ((TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj V)) := by
  let S := TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  suffices hpow : ∀ d : ℕ,
      Nonempty (ExtensionTower boundedDerivedRatLine (S.obj (FGModuleCat.of ℚ (Fin d → ℚ)))) by
    obtain ⟨T⟩ := hpow (Module.finrank ℚ V)
    let eV : V ≅ FGModuleCat.of ℚ (Fin (Module.finrank ℚ V) → ℚ) :=
      F.preimageIso (X := V) (Y := FGModuleCat.of ℚ (Fin (Module.finrank ℚ V) → ℚ))
        (Module.finBasis ℚ V).equivFun.toModuleIso
    exact ⟨T.congr (Iso.refl _) (S.mapIso eV.symm)⟩
  intro d; induction d with
  | zero => exact ⟨ExtensionTower.ofIsZero _ (S.map_isZero
      (FGModuleCat.isZero_iff_subsingleton.mpr inferInstance))⟩
  | succ d ih =>
    obtain ⟨Td⟩ := ih
    let eeq : (Fin (d + 1) → ℚ) ≃ₗ[ℚ] ((Fin d → ℚ) × ℚ) :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last d))
        invFun := fun p i ↦ if h : i.val < d then p.1 ⟨i.val, h⟩ else p.2
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases h : i.val < d
          · simp [h]
          · obtain rfl : i = Fin.last d := Fin.ext (by have := i.isLt; simp; omega); simp
        right_inv := fun ⟨g, q⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt]) (by simp)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eV : FGModuleCat.of ℚ (Fin (d + 1) → ℚ) ≅
        FGModuleCat.of ℚ (Fin d → ℚ) ⊞ FGModuleCat.of ℚ ℚ :=
      F.preimageIso (X := FGModuleCat.of ℚ (Fin (d + 1) → ℚ))
        (Y := FGModuleCat.of ℚ ((Fin d → ℚ) × ℚ)) eeq.toModuleIso ≪≫
        (FGModuleCat.biprodIsoProd (FGModuleCat.of ℚ (Fin d → ℚ)) (FGModuleCat.of ℚ ℚ)).symm
    obtain ⟨Tb, _⟩ := ExtensionTower.exists_biprod Td (ExtensionTower.self boundedDerivedRatLine)
    exact ⟨Tb.congr (Iso.refl _) ((additiveMapBiprodIso S _ _).symm ≪≫ S.mapIso eV.symm)⟩

/-- $\mathbb{Q}[0]$ is a split generator of `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
theorem isSplitGenerator_boundedDerivedRatLine : IsSplitGenerator boundedDerivedRatLine := by
  let C := FGModuleCat.{0} ℚ
  let P : ObjectProperty (DerivedCategory.Bounded C) :=
    fun E ↦ Nonempty (ExtensionTower boundedDerivedRatLine E)
  have _ : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨T⟩ ↦ ⟨T.congr (Iso.refl _) e⟩⟩
  have _ : P.ContainsZero :=
    ⟨0, Limits.isZero_zero _, ⟨ExtensionTower.ofIsZero _ (Limits.isZero_zero _)⟩⟩
  have _ : P.IsStableUnderShift ℤ := ⟨fun n ↦ ⟨fun E ⟨T⟩ ↦ ⟨T.shiftRight n⟩⟩⟩
  have _ : P.IsTriangulatedClosed₂ := .mk' fun T hT ⟨T₁⟩ ⟨T₃⟩ ↦
    let ⟨T₂, _⟩ := ExtensionTower.exists_of_triangle hT T₁ T₃; ⟨T₂⟩
  have _ : P.IsTriangulated := {}
  intro Y
  obtain ⟨K, hK⟩ := TauCeti.HomotopyCategory.Bounded.quotient_obj_surjective
    ((TauCeti.DerivedCategory.Bounded.Qh C).objPreimage Y)
  have hQhK : P ((TauCeti.DerivedCategory.Bounded.Qh C).obj
      ((TauCeti.HomotopyCategory.Bounded.quotient C).obj K)) :=
    TauCeti.HomotopyCategory.Bounded.prop_quotient_obj
      (P.inverseImage (TauCeti.DerivedCategory.Bounded.Qh C)) K fun m ↦
      P.prop_of_iso ((TauCeti.DerivedCategory.Bounded.singleFunctorCompQhIso C 0).app
        (K.obj.X m)).symm (exists_tower_fgRat (K.obj.X m))
  rw [hK] at hQhK
  exact P.prop_of_iso ((TauCeti.DerivedCategory.Bounded.Qh C).objObjPreimageIso Y) hQhK

/-- Zero is not a split generator of `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
theorem not_isSplitGenerator_zero_boundedDerivedRat :
    ¬ IsSplitGenerator (0 : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) := fun hG ↦
  let ⟨T⟩ := hG boundedDerivedRatLine
  not_isZero_of_extensionTower T not_isZero_boundedDerivedRatLine (Limits.isZero_zero _)

private lemma boundedDerivedRat_line_hom_fd_fin
    (Y : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :
    (∀ n : ℤ, FiniteDimensional ℚ (boundedDerivedRatLine ⟶ Y⟦n⟧)) ∧
    ({n : ℤ | ¬ Subsingleton (boundedDerivedRatLine ⟶ Y⟦n⟧)}).Finite := by
  have hline : (∀ n : ℤ, FiniteDimensional ℚ (boundedDerivedRatLine ⟶ boundedDerivedRatLine⟦n⟧)) ∧
      ({n : ℤ | ¬ Subsingleton (boundedDerivedRatLine ⟶ boundedDerivedRatLine⟦n⟧)}).Finite :=
    ⟨fun n ↦ by
      by_cases hn : n = 0
      · subst hn; exact (linearEquiv_hom_congr ℚ (Iso.refl _) ((shiftFunctorZero _ ℤ).app _) ≪≫ₗ
          boundedDerivedRatLine_endEquiv).symm.finiteDimensional
      · have : Subsingleton (boundedDerivedRatLine ⟶ boundedDerivedRatLine⟦n⟧) := ⟨fun f g ↦ by
          rw [boundedDerivedRat_line_hom_zero hn f, boundedDerivedRat_line_hom_zero hn g]⟩
        infer_instance,
     (Set.finite_singleton (0 : ℤ)).subset fun n hn ↦ by_contra fun h0 ↦ hn ⟨fun f g ↦ by
       rw [boundedDerivedRat_line_hom_zero h0 f, boundedDerivedRat_line_hom_zero h0 g]⟩⟩
  obtain ⟨T⟩ := isSplitGenerator_boundedDerivedRatLine Y
  have hstep : ∀ (k : ℕ) (hk : k < T.shifts.length + 1),
      (∀ n : ℤ, FiniteDimensional ℚ (boundedDerivedRatLine ⟶ (T.obj ⟨k, hk⟩)⟦n⟧)) ∧
      ({n : ℤ | ¬ Subsingleton (boundedDerivedRatLine ⟶ (T.obj ⟨k, hk⟩)⟦n⟧)}).Finite := by
    intro k; induction k with
    | zero =>
      intro hk; have hs (n : ℤ) : Subsingleton (boundedDerivedRatLine ⟶ (T.obj ⟨0, hk⟩)⟦n⟧) :=
        ⟨fun f g ↦ ((shiftFunctor _ n).map_isZero T.isZero_zero).eq_of_tgt f g⟩
      exact ⟨fun n ↦ by have := hs n; infer_instance, Set.finite_empty.subset fun n h ↦ h (hs n)⟩
    | succ k ih =>
      intro hk; obtain ⟨hfd1, hfin1⟩ := ih (by omega); let m := T.shifts[k]'(by omega)
      have hfd3 (n : ℤ) :
          FiniteDimensional ℚ (boundedDerivedRatLine ⟶ (boundedDerivedRatLine⟦m⟧)⟦n⟧) :=
        have _ := hline.1 (m + n)
        (linearEquiv_hom_congr ℚ (Iso.refl _)
          ((shiftFunctorAdd _ m n).app boundedDerivedRatLine)).finiteDimensional
      have hfin3 : ({n : ℤ | ¬ Subsingleton
            (boundedDerivedRatLine ⟶ (boundedDerivedRatLine⟦m⟧)⟦n⟧)}).Finite :=
        (hline.2.preimage (add_right_injective m).injOn).subset fun n hn hs ↦ hn <|
          ((Iso.refl _).homCongr ((shiftFunctorAdd _ m n).symm.app _)).subsingleton_congr.mpr hs
      refine ⟨fun n ↦ ?_, (hfin1.union hfin3).subset fun n hn ↦ ?_⟩
      · let Tn := (Triangle.mk (T.stepMor ⟨k, by omega⟩) (T.coneMor ⟨k, by omega⟩)
          (T.connMor ⟨k, by omega⟩))⟦n⟧
        have hTn : Tn ∈ distTriang _ := Triangle.shift_distinguished _
          (T.distTriang_step ⟨k, by omega⟩) n
        have _ : FiniteDimensional ℚ (boundedDerivedRatLine ⟶ Tn.obj₁) := hfd1 n
        have _ : FiniteDimensional ℚ (boundedDerivedRatLine ⟶ Tn.obj₃) := hfd3 n
        let f₁ : (boundedDerivedRatLine ⟶ Tn.obj₁) →ₗ[ℚ] (boundedDerivedRatLine ⟶ Tn.obj₂) :=
          Linear.rightComp ℚ boundedDerivedRatLine Tn.mor₁
        let f₂ : (boundedDerivedRatLine ⟶ Tn.obj₂) →ₗ[ℚ] (boundedDerivedRatLine ⟶ Tn.obj₃) :=
          Linear.rightComp ℚ boundedDerivedRatLine Tn.mor₂
        have hker : FiniteDimensional ℚ (LinearMap.ker f₂) :=
          Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f₁) fun g hg ↦
            let ⟨h, hh⟩ := Triangle.coyoneda_exact₂ Tn hTn g hg; ⟨h, hh.symm⟩
        have hquot : FiniteDimensional ℚ ((boundedDerivedRatLine ⟶ Tn.obj₂) ⧸ LinearMap.ker f₂) :=
          f₂.quotKerEquivRange.symm.finiteDimensional
        exact @Module.Finite.of_submodule_quotient _ _ _ _ _ (LinearMap.ker f₂) hker hquot
      · by_contra hnor
        let Tn := (Triangle.mk (T.stepMor ⟨k, by omega⟩) (T.coneMor ⟨k, by omega⟩)
          (T.connMor ⟨k, by omega⟩))⟦n⟧
        have hTn : Tn ∈ distTriang _ := Triangle.shift_distinguished _
          (T.distTriang_step ⟨k, by omega⟩) n
        have h1 : Subsingleton (boundedDerivedRatLine ⟶ Tn.obj₁) :=
          not_not.mp fun h ↦ hnor (Or.inl h)
        have h3 : Subsingleton (boundedDerivedRatLine ⟶ Tn.obj₃) :=
          not_not.mp fun h ↦ hnor (Or.inr h)
        refine hn ⟨fun f g ↦ sub_eq_zero.mp ?_⟩
        obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ Tn hTn (f - g) (h3.elim _ 0)
        rw [hh, h1.elim h 0, zero_comp]
        rfl
  obtain ⟨hfdA, hfinA⟩ := hstep T.shifts.length (Nat.lt_succ_self _)
  obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
  refine ⟨fun n ↦ ?_, hfinA.subset fun n hn hs ↦ hn ⟨fun g₁ g₂ ↦ ?_⟩⟩
  · have _ : FiniteDimensional ℚ (boundedDerivedRatLine ⟶ (T.obj (Fin.last T.shifts.length))⟦n⟧) :=
      hfdA n
    exact FiniteDimensional.of_injective
      (Linear.rightComp ℚ boundedDerivedRatLine (((biprod.inl : Y ⟶ Y ⊞ F) ≫ e.inv)⟦n⟧'))
      (fun g₁ g₂ hg ↦ by
        simpa [Category.assoc, ← Functor.map_comp] using
          congrArg (· ≫ (e.hom ≫ biprod.fst)⟦n⟧') hg)
  · simpa [Category.assoc, ← Functor.map_comp] using congrArg (· ≫ (e.hom ≫ biprod.fst)⟦n⟧')
      (hs.elim (g₁ ≫ ((biprod.inl : Y ⟶ Y ⊞ F) ≫ e.inv)⟦n⟧')
        (g₂ ≫ ((biprod.inl : Y ⟶ Y ⊞ F) ≫ e.inv)⟦n⟧'))

/-- `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` is graded `ℚ`-Hom-finite. -/
theorem isGradHomFinite_boundedDerivedRat :
    IsGradHomFinite ℚ (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) := by
  have hall : ∀ X Y : DerivedCategory.Bounded (FGModuleCat.{0} ℚ),
      (∀ n : ℤ, FiniteDimensional ℚ (X ⟶ Y⟦n⟧)) ∧
      ({n : ℤ | ¬ Subsingleton (X ⟶ Y⟦n⟧)}).Finite := fun X Y ↦ by
    obtain ⟨T⟩ := isSplitGenerator_boundedDerivedRatLine X
    have hstep : ∀ (k : ℕ) (hk : k < T.shifts.length + 1),
        (∀ n : ℤ, FiniteDimensional ℚ (T.obj ⟨k, hk⟩ ⟶ Y⟦n⟧)) ∧
        ({n : ℤ | ¬ Subsingleton (T.obj ⟨k, hk⟩ ⟶ Y⟦n⟧)}).Finite := by
      intro k; induction k with
      | zero =>
        intro hk; have hs (n : ℤ) : Subsingleton (T.obj ⟨0, hk⟩ ⟶ Y⟦n⟧) :=
          ⟨fun f g ↦ T.isZero_zero.eq_of_src f g⟩
        exact ⟨fun n ↦ by have := hs n; infer_instance, Set.finite_empty.subset fun n h ↦ h (hs n)⟩
      | succ k ih =>
        intro hk; obtain ⟨hfd1, hfin1⟩ := ih (by omega); let m := T.shifts[k]'(by omega)
        have heq (n : ℤ) : (boundedDerivedRatLine⟦m⟧ ⟶ Y⟦n⟧) ≃ₗ[ℚ]
            (boundedDerivedRatLine ⟶ Y⟦n - m⟧) :=
          (shiftFunctor _ (-m)).homLinearEquiv ℚ _ _ ≪≫ₗ
            linearEquiv_hom_congr ℚ (shiftShiftNeg _ m)
              ((shiftFunctorAdd' _ n (-m) (n - m) (by omega)).symm.app Y)
        obtain ⟨hfdL, hfinL⟩ := boundedDerivedRat_line_hom_fd_fin Y
        have hfd3 (n : ℤ) : FiniteDimensional ℚ (boundedDerivedRatLine⟦m⟧ ⟶ Y⟦n⟧) :=
          have _ := hfdL (n - m); (heq n).symm.finiteDimensional
        have hfin3 : ({n : ℤ | ¬ Subsingleton (boundedDerivedRatLine⟦m⟧ ⟶ Y⟦n⟧)}).Finite :=
          (hfinL.preimage (sub_left_injective).injOn).subset fun n hn hs ↦
            hn ((heq n).toEquiv.subsingleton_congr.mpr hs)
        refine ⟨fun n ↦ ?_, (hfin1.union hfin3).subset fun n hn ↦ ?_⟩
        · have hTr := T.distTriang_step ⟨k, by omega⟩
          have _ := hfd1 n; have _ := hfd3 n
          let f₁ : (boundedDerivedRatLine⟦m⟧ ⟶ Y⟦n⟧) →ₗ[ℚ] (T.obj ⟨k + 1, hk⟩ ⟶ Y⟦n⟧) :=
            Linear.leftComp ℚ (Y⟦n⟧) (T.coneMor ⟨k, by omega⟩)
          let f₂ : (T.obj ⟨k + 1, hk⟩ ⟶ Y⟦n⟧) →ₗ[ℚ] (T.obj ⟨k, by omega⟩ ⟶ Y⟦n⟧) :=
            Linear.leftComp ℚ (Y⟦n⟧) (T.stepMor ⟨k, by omega⟩)
          have hker : FiniteDimensional ℚ (LinearMap.ker f₂) :=
            Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f₁) fun g hg ↦
              let ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ hTr g hg; ⟨h, hh.symm⟩
          have hquot : FiniteDimensional ℚ ((T.obj ⟨k + 1, hk⟩ ⟶ Y⟦n⟧) ⧸ LinearMap.ker f₂) :=
            f₂.quotKerEquivRange.symm.finiteDimensional
          exact @Module.Finite.of_submodule_quotient _ _ _ _ _ (LinearMap.ker f₂) hker hquot
        · by_contra hnor
          have h1 : Subsingleton (T.obj ⟨k, by omega⟩ ⟶ Y⟦n⟧) :=
            not_not.mp fun h ↦ hnor (Or.inl h)
          have h3 : Subsingleton (boundedDerivedRatLine⟦m⟧ ⟶ Y⟦n⟧) :=
            not_not.mp fun h ↦ hnor (Or.inr h)
          refine hn ⟨fun f g ↦ sub_eq_zero.mp ?_⟩
          obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ (T.distTriang_step ⟨k, by omega⟩) (f - g)
            (h1.elim _ 0)
          rw [hh, h3.elim h 0, comp_zero]
    obtain ⟨hfdA, hfinA⟩ := hstep T.shifts.length (Nat.lt_succ_self _)
    obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
    refine ⟨fun n ↦ ?_, hfinA.subset fun n hn hs ↦ hn ⟨fun g₁ g₂ ↦ ?_⟩⟩
    · have _ : FiniteDimensional ℚ (T.obj (Fin.last T.shifts.length) ⟶ Y⟦n⟧) := hfdA n
      exact FiniteDimensional.of_injective
        (Linear.leftComp ℚ (Y⟦n⟧) (e.hom ≫ (biprod.fst : X ⊞ F ⟶ X)))
        (fun g₁ g₂ hg ↦ by simpa using congrArg ((biprod.inl ≫ e.inv) ≫ ·) hg)
    · simpa using congrArg ((biprod.inl ≫ e.inv) ≫ ·)
        (hs.elim (e.hom ≫ biprod.fst ≫ g₁) (e.hom ≫ biprod.fst ≫ g₂))
  exact ⟨fun X Y ↦ (hall X Y).1, fun X Y ↦ (hall X Y).2⟩

/-- `extSupport` of `boundedDerivedRatLine` with itself is `{0}`. -/
theorem extSupport_boundedDerivedRatLine :
    extSupport boundedDerivedRatLine boundedDerivedRatLine = {0} := by
  ext n; simp only [mem_extSupport_iff, Set.mem_singleton_iff]
  refine ⟨fun hns ↦ by_contra fun hn ↦ hns ⟨fun f g ↦ by
      rw [boundedDerivedRat_line_hom_zero (neg_ne_zero.mpr hn) f,
        boundedDerivedRat_line_hom_zero (neg_ne_zero.mpr hn) g]⟩,
    fun hn ↦ hn ▸ fun hs ↦ ?_⟩
  let e : boundedDerivedRatLine⟦-(0 : ℤ)⟧ ≅ boundedDerivedRatLine :=
    eqToIso (by simp) ≪≫ (shiftFunctorZero _ ℤ).app boundedDerivedRatLine
  exact not_isZero_boundedDerivedRatLine ((IsZero.iff_id_eq_zero _).mpr <| by
    simpa [hs.elim e.inv 0] using e.inv_hom_id.symm)

/-- The Ext-distance of `boundedDerivedRatLine` with itself is identically `1`. -/
theorem extDistance_boundedDerivedRatLine (t : ℝ) :
    extDistance ℚ boundedDerivedRatLine boundedDerivedRatLine t = 1 := by
  have _ := isGradHomFinite_boundedDerivedRat
  rw [extDistance_eq_sum_finset]
  have hs : (finite_extSupport ℚ boundedDerivedRatLine boundedDerivedRatLine).toFinset = {0} := by
    ext n; simp [extSupport_boundedDerivedRatLine]
  rw [hs, Finset.sum_singleton]
  have hfr : Module.finrank ℚ (boundedDerivedRatLine ⟶ boundedDerivedRatLine⟦(0 : ℤ)⟧) = 1 :=
    (linearEquiv_hom_congr ℚ (Iso.refl boundedDerivedRatLine)
        ((shiftFunctorZero _ ℤ).app boundedDerivedRatLine) ≪≫ₗ
      boundedDerivedRatLine_endEquiv).finrank_eq.trans (Module.finrank_self ℚ)
  simp [hfr]

/-- Self-complexity of `boundedDerivedRatLine` is identically `1` for every `t : ℝ`. -/
theorem complexity_boundedDerivedRatLine_self (t : ℝ) :
    complexity boundedDerivedRatLine boundedDerivedRatLine t = 1 := by
  have _ := isGradHomFinite_boundedDerivedRat
  refine le_antisymm (complexity_self_le_one _ _) ?_
  have hle := extDistance_comp_le_mul_complexity (k := ℚ) (E₁ := boundedDerivedRatLine)
    (t := t) ((complexity_lt_top_iff _ _ t).mpr ⟨ExtensionTower.self boundedDerivedRatLine⟩)
  simpa [extDistance_boundedDerivedRatLine] using hle

end BoundedDerivedRatWitness

end CategoryTheory.Triangulated
