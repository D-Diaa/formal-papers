/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated

import PaperLib.Algebra.Homology.SplitComplex
import PaperLib.CategoryTheory.Triangulated.TriangleFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Higher Cluster-Tilting Subcategories, $d\mathbb{Z}$-Periodicity, and Keller–Reiten Resolutions

This module develops Iyama's theory of $d$-rigid, $d$-cluster-tilting, and
$d\mathbb{Z}$-cluster-tilting object properties ($d \in \mathbb{N}$) in categories with zero
morphisms and a $\mathbb{Z}$-shift and in pretriangulated categories, establishing their categorical
closure properties, $d$-shift periodicity under $d\mathbb{Z}$-cluster-tilting, Keller–Reiten
$(d - 1)$-step resolution towers directly from right shifted-orthogonality, and alternating-sum
presentations in the triangulated Grothendieck group `TauCeti.TriangulatedK0`. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.ObjectProperty.IsHigherRigid`: $d$-rigidity typeclass requiring
  $\mathrm{Hom}_{\mathcal{C}}(X, Y[i]) = 0$ for all $X, Y \in \mathcal{P}$ and $1 \le i < d$.
- `PaperLib.CategoryTheory.ObjectProperty.IsClusterTilting`: $d$-cluster-tilting typeclass
  combining functorial finiteness (`IsFunctoriallyFinite`) with the left and right
  shifted-orthogonality characterizations of membership in $\mathcal{P}$:
  $\mathrm{Hom}_{\mathcal{C}}(X, Q[i]) = 0$ and $\mathrm{Hom}_{\mathcal{C}}(Q, X[i]) = 0$
  for all $Q \in \mathcal{P}$ and $1 \le i < d$.
- `PaperLib.CategoryTheory.ObjectProperty.IsDZClusterTilting`: $d\mathbb{Z}$-cluster-tilting
  typeclass extending `IsClusterTilting` with $d$-shift stability `IsStableUnderShiftBy (d : ℤ)`.
- `PaperLib.CategoryTheory.ObjectProperty.ResolutionTower`: bundled $\mathcal{P}$-resolution tower
  of length $m$ for an object $X$, carrying syzygy objects $Y_0, \dots, Y_m$, $\mathcal{P}$-terms
  $P_0, \dots, P_m$, and distinguished step triangles $Y_{k+1} \to P_k \to Y_k \to Y_{k+1}[1]$.
- `PaperLib.CategoryTheory.ObjectProperty.kellerReitenTower`: Keller–Reiten $(d - 1)$-step
  $\mathcal{P}$-resolution tower for an arbitrary object when $2 \le d$.
- `PaperLib.CategoryTheory.ObjectProperty.divCohomologyProp`: object property on
  `HomotopyCategory A (ComplexShape.up ℤ)` consisting of complexes whose cohomology is concentrated
  in degrees divisible by $d$ ($H^n(X) = 0$ whenever $d \nmid n$).

## Main results

- `PaperLib.CategoryTheory.ObjectProperty.isHigherRigid_of_isClusterTilting`,
  `PaperLib.CategoryTheory.ObjectProperty.isStableUnderRetracts_of_isClusterTilting`,
  `PaperLib.CategoryTheory.ObjectProperty.isClosedUnderLimitsOfShape_of_isClusterTilting`,
  `PaperLib.CategoryTheory.ObjectProperty.isClosedUnderColimitsOfShape_of_isClusterTilting`,
  `PaperLib.CategoryTheory.ObjectProperty.prop_biprod_iff_of_isClusterTilting`: rigidity and
  closure of $d$-cluster-tilting object properties under zero objects, retracts, limits, colimits,
  and biproducts.
- `PaperLib.CategoryTheory.ObjectProperty.prop_shift_natCast_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.prop_shift_neg_natCast_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.prop_shift_mul_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.prop_iff_pos_shift_hom_eq_zero`:
  $d$-shift periodicity $X[k d] \in \mathcal{P} \iff X \in \mathcal{P}$ ($k \in \mathbb{Z}$) and
  characterization of $d\mathbb{Z}$-cluster-tilting via $\mathrm{Hom}(Q[i], X) = 0$.
- `PaperLib.CategoryTheory.ObjectProperty.nonempty_resolutionTower`,
  `PaperLib.CategoryTheory.ObjectProperty.exists_distTriang_of_isClusterTilting_two`,
  `PaperLib.CategoryTheory.ObjectProperty.ResolutionTower.triangulatedK0_of_eq`,
  `PaperLib.CategoryTheory.ObjectProperty.triangulatedK0_closure_eq_top`: existence of
  $(d - 1)$-step resolution towers, the alternating-sum formula $[X] = \sum_{k=0}^m (-1)^k [P_k]$
  $K_0^{\triangle}(\mathcal{C})$, and generation of $K_0^{\triangle}(\mathcal{C})$ by
  $\{[Q] \mid Q \in \mathcal{P}\}$.
- `PaperLib.CategoryTheory.ObjectProperty.isDZClusterTilting_divCohomologyProp_of_split`,
  `PaperLib.CategoryTheory.ObjectProperty.instIsDZClusterTiltingDivCohomologyPropModuleCat`,
  `PaperLib.CategoryTheory.ObjectProperty.not_isClusterTilting_top_homotopy`,
  `PaperLib.CategoryTheory.ObjectProperty.exists_kellerReitenTower_homotopy`: positive, negative,
  resolution-tower, and Grothendieck-group witnesses on
  `HomotopyCategory (ModuleCat.{v} k) (ComplexShape.up ℤ)` over an arbitrary field `k` and `2 ≤ d`.

## References

- Dieter Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  Cambridge University Press (1988), doi:10.1017/cbo9780511629228.
- Osamu Iyama, *Higher-dimensional Auslander–Reiten theory on maximal orthogonal subcategories*,
  Adv. Math. **210** (2007), 22–50, doi:10.1016/j.aim.2006.06.002.
- Bernhard Keller and Idun Reiten, *Cluster-tilted algebras are Gorenstein and stably Calabi–Yau*,
  Adv. Math. **211** (2007), 123–151, doi:10.1016/j.aim.2006.07.013.
- Steffen Koenig and Bin Zhu, *From triangulated categories to abelian categories: cluster tilting
  in a general framework*, Math. Z. **258** (2008), 143–160, doi:10.1007/s00209-007-0165-9.
- Jean-Louis Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239**
  (1996), Société Mathématique de France.
- Charles A. Weibel, *The K-book: an introduction to algebraic K-theory*, Grad. Stud. Math.
  **145**, American Mathematical Society (2013), ISBN 978-0-8218-9132-2.
-/

public section

namespace PaperLib.CategoryTheory.ObjectProperty

universe w v v' u u'

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  _root_.CategoryTheory.Pretriangulated _root_.CategoryTheory.ObjectProperty ZeroObject
  _root_.HomologicalComplex TauCeti

section DefinitionsAndClosure

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasShift C ℤ]

/-- Given an object property `P` on a category `C` with zero morphisms and a `ℤ`-shift, and a
natural number `d`, `IsHigherRigid P d` ($d$-rigidity) asserts that for all `X, Y` satisfying `P`
and every `1 ≤ i < d`, every morphism `f : X ⟶ Y⟦(i : ℤ)⟧` vanishes. -/
class IsHigherRigid (P : ObjectProperty C) (d : ℕ) : Prop where
  /-- Vanishing of shifted morphisms `X ⟶ Y⟦(i : ℤ)⟧` for `X, Y ∈ P` and `1 ≤ i < d`. -/
  hom_shift_eq_zero :
    ∀ ⦃X Y : C⦄, P X → P Y →
      ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : X ⟶ Y⟦(i : ℤ)⟧, f = 0

/-- Unfolding characterization of `IsHigherRigid P d` as vanishing of shifted morphisms
`X ⟶ Y⟦(i : ℤ)⟧` for `X, Y` in `P` and `1 ≤ i < d`. -/
@[grind =]
lemma isHigherRigid_iff (P : ObjectProperty C) (d : ℕ) :
    IsHigherRigid P d ↔
      ∀ ⦃X Y : C⦄, P X → P Y →
        ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : X ⟶ Y⟦(i : ℤ)⟧, f = 0 :=
  ⟨fun h ↦ h.hom_shift_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Under `IsHigherRigid P d`, any shifted morphism `X ⟶ Y⟦(i : ℤ)⟧` between objects of `P`
in the range `1 ≤ i < d` vanishes. -/
lemma IsHigherRigid.eq_zero {P : ObjectProperty C} {d : ℕ} (hP : IsHigherRigid P d)
    {X Y : C} (hX : P X) (hY : P Y) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i < d)
    (f : X ⟶ Y⟦(i : ℤ)⟧) : f = 0 :=
  hP.hom_shift_eq_zero hX hY i hi₁ hi₂ f

/-- Every object property is vacuously `d`-rigid for `d ≤ 1`. -/
lemma isHigherRigid_of_le_one (P : ObjectProperty C) {d : ℕ} (hd : d ≤ 1) :
    IsHigherRigid P d :=
  ⟨fun _ _ _ _ _ hi₁ hi₂ _ ↦ absurd hi₂ (by omega)⟩

/-- An object property `P` on a category `C` with zero morphisms and a `ℤ`-shift is
`d`-cluster-tilting (`d : ℕ`) if `P` is functorially finite and membership `P X` is characterized
both by vanishing of all morphisms `X ⟶ Q⟦(i : ℤ)⟧` (`Q ∈ P`, `1 ≤ i < d`) and by
vanishing of all morphisms `Q ⟶ X⟦(i : ℤ)⟧` (`Q ∈ P`, `1 ≤ i < d`). -/
class IsClusterTilting (P : ObjectProperty C) (d : ℕ) : Prop
    extends IsFunctoriallyFinite P where
  /-- Left shifted-orthogonality characterization of membership in `P`:
  `P X ↔ ∀ Q ∈ P, ∀ 1 ≤ i < d, Hom(X, Q[i]) = 0`. -/
  mem_iff_hom_shift_eq_zero :
    ∀ X : C, P X ↔
      ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : X ⟶ Q⟦(i : ℤ)⟧, f = 0
  /-- Right shifted-orthogonality characterization of membership in `P`:
  `P X ↔ ∀ Q ∈ P, ∀ 1 ≤ i < d, Hom(Q, X[i]) = 0`. -/
  mem_iff_shift_hom_eq_zero :
    ∀ X : C, P X ↔
      ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : Q ⟶ X⟦(i : ℤ)⟧, f = 0

/-- Characterization of `IsClusterTilting P d` in terms of `IsFunctoriallyFinite P` and the two
shifted-orthogonality biconditionals. -/
@[grind =]
lemma isClusterTilting_iff (P : ObjectProperty C) (d : ℕ) :
    IsClusterTilting P d ↔
      IsFunctoriallyFinite P ∧
        (∀ X : C, P X ↔
          ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : X ⟶ Q⟦(i : ℤ)⟧, f = 0) ∧
        (∀ X : C, P X ↔
          ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : Q ⟶ X⟦(i : ℤ)⟧, f = 0) :=
  ⟨fun h ↦ ⟨h.toIsFunctoriallyFinite,
      h.mem_iff_hom_shift_eq_zero, h.mem_iff_shift_hom_eq_zero⟩,
    fun ⟨_, h₁, h₂⟩ ↦
      { mem_iff_hom_shift_eq_zero := h₁, mem_iff_shift_hom_eq_zero := h₂ }⟩

/-- Left shifted-orthogonality characterization of membership in a `d`-cluster-tilting object
property `P`: `P X ↔ ∀ Q ∈ P, ∀ 1 ≤ i < d, Hom(X, Q[i]) = 0`. -/
lemma prop_iff_hom_shift_eq_zero (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d] (X : C) :
    P X ↔
      ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : X ⟶ Q⟦(i : ℤ)⟧, f = 0 :=
  IsClusterTilting.mem_iff_hom_shift_eq_zero (d := d) X

/-- Right shifted-orthogonality characterization of membership in a `d`-cluster-tilting object
property `P`: `P X ↔ ∀ Q ∈ P, ∀ 1 ≤ i < d, Hom(Q, X[i]) = 0`. -/
lemma prop_iff_shift_hom_eq_zero (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d] (X : C) :
    P X ↔
      ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : Q ⟶ X⟦(i : ℤ)⟧, f = 0 :=
  IsClusterTilting.mem_iff_shift_hom_eq_zero (d := d) X

private lemma hom_shift_eq_zero_iff (U V : C) (a b c : ℤ) (hab : b + a = c) :
    (∀ f : U⟦a⟧ ⟶ V⟦c⟧, f = 0) ↔ ∀ g : U ⟶ V⟦b⟧, g = 0 := by
  refine ⟨fun h g ↦ ?_, fun h f ↦ ?_⟩
  · have hg : g⟦a⟧' ≫ (shiftFunctorAdd' C b a c hab).inv.app V = 0 := h _
    have hg' : g⟦a⟧' = 0 := by simpa using hg =≫ (shiftFunctorAdd' C b a c hab).hom.app V
    exact (Functor.map_eq_zero_iff (shiftFunctor C a)).mp hg'
  · let φ : U⟦a⟧ ⟶ (V⟦b⟧)⟦a⟧ := f ≫ (shiftFunctorAdd' C b a c hab).hom.app V
    let g : U ⟶ V⟦b⟧ := (shiftFunctor C a).preimage φ
    have hf : φ = 0 := by
      rw [← (shiftFunctor C a).map_preimage φ]; change g⟦a⟧' = 0; rw [h g, Functor.map_zero]
    simpa [φ] using hf =≫ (shiftFunctorAdd' C b a c hab).inv.app V

/-- Negative-shift form of right orthogonality for a `d`-cluster-tilting object property `P`:
`P X ↔ ∀ Q ∈ P, ∀ 1 ≤ i < d, Hom(Q[-i], X) = 0`. -/
lemma prop_iff_neg_shift_hom_eq_zero (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d]
    (X : C) :
    P X ↔
      ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : Q⟦-(i : ℤ)⟧ ⟶ X, f = 0 := by
  rw [prop_iff_shift_hom_eq_zero P d X]
  refine forall₅_congr fun Q _ i _ _ ↦ ?_
  have hshift := hom_shift_eq_zero_iff Q X (-(i : ℤ)) (i : ℤ) 0 (add_neg_cancel _)
  let e := (shiftFunctorZero C ℤ).app X
  refine ⟨fun h f ↦ ?_, fun h g ↦ ?_⟩
  · have hf0 : f ≫ e.inv = 0 := hshift.mpr h _
    simpa [e] using hf0 =≫ e.hom
  · exact hshift.mp (fun f ↦ by simpa [e] using h (f ≫ e.hom) =≫ e.inv) g

/-- For `d ≤ 1`, any `d`-cluster-tilting object property equals `⊤` because the shift index
range `1 ≤ i < d` is empty. -/
theorem eq_top_of_isClusterTilting_of_le_one (P : ObjectProperty C) {d : ℕ}
    [IsClusterTilting P d] (hd : d ≤ 1) : P = ⊤ := by
  ext X
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true, prop_iff_hom_shift_eq_zero P d X]
  exact fun _ _ _ hi₁ hi₂ _ ↦ absurd hi₂ (by omega)

/-- For `d ≤ 1`, the top object property `⊤` on `C` is `d`-cluster-tilting. -/
theorem isClusterTilting_top_of_le_one {d : ℕ} (hd : d ≤ 1) :
    IsClusterTilting (⊤ : ObjectProperty C) d where
  mem_iff_hom_shift_eq_zero _ :=
    ⟨fun _ _ _ _ hi₁ hi₂ _ ↦ absurd hi₂ (by omega), fun _ ↦ trivial⟩
  mem_iff_shift_hom_eq_zero _ :=
    ⟨fun _ _ _ _ hi₁ hi₂ _ ↦ absurd hi₂ (by omega), fun _ ↦ trivial⟩

/-- For `d ≤ 1`, an object property `P` is `d`-cluster-tilting if and only if `P = ⊤`. -/
theorem isClusterTilting_iff_eq_top_of_le_one (P : ObjectProperty C) {d : ℕ} (hd : d ≤ 1) :
    IsClusterTilting P d ↔ P = ⊤ :=
  ⟨fun _ ↦ eq_top_of_isClusterTilting_of_le_one P hd,
    fun h ↦ h ▸ isClusterTilting_top_of_le_one hd⟩

/-- Every `d`-cluster-tilting object property is `d`-rigid. -/
theorem isHigherRigid_of_isClusterTilting (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d] :
    IsHigherRigid P d where
  hom_shift_eq_zero X _ hX hY i hi₁ hi₂ f :=
    (prop_iff_hom_shift_eq_zero P d X).mp hX hY i hi₁ hi₂ f

/-- Every zero object belongs to any `d`-cluster-tilting object property `P`. -/
theorem prop_of_isZero_of_isClusterTilting (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d]
    {X : C} (hX : IsZero X) : P X :=
  (prop_iff_hom_shift_eq_zero P d X).mpr fun _ _ _ _ _ f ↦ hX.eq_of_src f 0

/-- A `d`-cluster-tilting object property in a category with a zero object contains zero. -/
theorem containsZero_of_isClusterTilting [HasZeroObject C] (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d] : P.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, prop_of_isZero_of_isClusterTilting P d (isZero_zero C)⟩

/-- Every `d`-cluster-tilting object property is closed under retracts. -/
theorem isStableUnderRetracts_of_isClusterTilting (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d] : P.IsStableUnderRetracts where
  of_retract {X _} r hY := (prop_iff_hom_shift_eq_zero P d X).mpr fun _ hQ _ hi₁ hi₂ f ↦ by
    rw [← id_comp f, ← r.retract, assoc,
      (isHigherRigid_of_isClusterTilting P d).eq_zero hY hQ hi₁ hi₂ (r.r ≫ f), comp_zero]

/-- Every `d`-cluster-tilting object property is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_of_isClusterTilting (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d] : P.IsClosedUnderIsomorphisms := by
  have := isStableUnderRetracts_of_isClusterTilting P d; infer_instance

/-- Every `d`-cluster-tilting object property is closed under existing limits of any shape `J`. -/
theorem isClosedUnderLimitsOfShape_of_isClusterTilting (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d] (J : Type u') [Category.{v'} J] :
    P.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le X := by
    rintro ⟨hX⟩
    rw [prop_iff_neg_shift_hom_eq_zero P d X]
    intro _ hQ i hi₁ hi₂ f
    refine hX.isLimit.hom_ext fun j ↦ ?_
    rw [zero_comp]
    exact (prop_iff_neg_shift_hom_eq_zero P d (hX.diag.obj j)).mp
      (hX.prop_diag_obj j) hQ i hi₁ hi₂ (f ≫ hX.π.app j)

/-- Every `d`-cluster-tilting object property is closed under existing colimits of any shape `J`. -/
theorem isClosedUnderColimitsOfShape_of_isClusterTilting (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d] (J : Type u') [Category.{v'} J] :
    P.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le X := by
    rintro ⟨hX⟩
    rw [prop_iff_hom_shift_eq_zero P d X]
    intro _ hQ i hi₁ hi₂ f
    refine hX.isColimit.hom_ext fun j ↦ ?_
    rw [comp_zero]
    exact (prop_iff_hom_shift_eq_zero P d (hX.diag.obj j)).mp
      (hX.prop_diag_obj j) hQ i hi₁ hi₂ (hX.ι.app j ≫ f)

/-- Every `d`-cluster-tilting object property is closed under finite products. -/
theorem isClosedUnderFiniteProducts_of_isClusterTilting (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d] : P.IsClosedUnderFiniteProducts :=
  IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape.{0} fun J _ ↦
    isClosedUnderLimitsOfShape_of_isClusterTilting P d (Discrete J)

/-- Every `d`-cluster-tilting object property is closed under finite coproducts. -/
theorem isClosedUnderFiniteCoproducts_of_isClusterTilting (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d] : P.IsClosedUnderFiniteCoproducts :=
  IsClosedUnderFiniteCoproducts.of_isClosedUnderColimitsOfShape.{0} fun J _ ↦
    isClosedUnderColimitsOfShape_of_isClusterTilting P d (Discrete J)

/-- A binary biproduct `X ⊞ Y` belongs to a `d`-cluster-tilting object property `P` if and only if
both `X` and `Y` belong to `P`. -/
theorem prop_biprod_iff_of_isClusterTilting (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d]
    {X Y : C} [HasBinaryBiproduct X Y] : P (X ⊞ Y) ↔ P X ∧ P Y := by
  have := isStableUnderRetracts_of_isClusterTilting P d
  have : P.IsClosedUnderBinaryProducts :=
    isClosedUnderLimitsOfShape_of_isClusterTilting P d (Discrete WalkingPair)
  exact ⟨fun h ↦ ⟨IsStableUnderRetracts.of_biprod_left P h,
      IsStableUnderRetracts.of_biprod_right P h⟩,
    fun ⟨hX, hY⟩ ↦ P.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hX hY⟩

/-- A finite indexed biproduct `⨁ F` belongs to a `d`-cluster-tilting object property `P` if and
only if every summand `F j` belongs to `P`. -/
theorem prop_biproduct_iff_of_isClusterTilting (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d] {J : Type u'} [Finite J] {F : J → C} [HasBiproduct F] :
    P (⨁ F) ↔ ∀ j, P (F j) := by
  have := isStableUnderRetracts_of_isClusterTilting P d
  have := isClosedUnderFiniteProducts_of_isClusterTilting P d
  exact ⟨IsStableUnderRetracts.of_biproduct P F,
    fun hF ↦ P.prop_of_isLimit_fan (biproduct.isLimit F) hF⟩

end DefinitionsAndClosure

section DZClusterTiltingAndPeriodicity

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasShift C ℤ]

/-- An object property `P` on a category `C` with zero morphisms and a `ℤ`-shift is
`dℤ`-cluster-tilting (`d : ℕ`) if it is `d`-cluster-tilting and stable under the `d`-fold shift
`(-)[d]`. -/
class IsDZClusterTilting (P : ObjectProperty C) (d : ℕ) : Prop
    extends IsClusterTilting P d, P.IsStableUnderShiftBy (d : ℤ)

/-- Characterization of `IsDZClusterTilting P d` as `IsClusterTilting P d` together with
`P.IsStableUnderShiftBy (d : ℤ)`. -/
@[grind =]
lemma isDZClusterTilting_iff (P : ObjectProperty C) (d : ℕ) :
    IsDZClusterTilting P d ↔ IsClusterTilting P d ∧ P.IsStableUnderShiftBy (d : ℤ) :=
  ⟨fun h ↦ ⟨h.toIsClusterTilting, h.toIsStableUnderShiftBy⟩,
    fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- Positive `d`-shift invariance: for a `dℤ`-cluster-tilting object property `P` and any `X : C`,
`P (X⟦(d : ℤ)⟧) ↔ P X`. -/
theorem prop_shift_natCast_iff (P : ObjectProperty C) (d : ℕ)
    [IsDZClusterTilting P d] (X : C) : P (X⟦(d : ℤ)⟧) ↔ P X := by
  have hrig : IsHigherRigid P d := isHigherRigid_of_isClusterTilting P d
  refine ⟨fun hXd ↦ (prop_iff_hom_shift_eq_zero P d X).mpr fun Q hQ i hi₁ hi₂ f ↦ ?_,
    fun hX ↦ P.le_shift (d : ℤ) X hX⟩
  let e : (Q⟦(i : ℤ)⟧)⟦(d : ℤ)⟧ ≅ (Q⟦(d : ℤ)⟧)⟦(i : ℤ)⟧ :=
    ((shiftFunctorAdd' C (i : ℤ) (d : ℤ) ((i : ℤ) + (d : ℤ)) rfl).app Q).symm ≪≫
      (shiftFunctorAdd' C (d : ℤ) (i : ℤ) ((i : ℤ) + (d : ℤ)) (add_comm _ _)).app Q
  have hfd : f⟦(d : ℤ)⟧' ≫ e.hom = 0 :=
    hrig.eq_zero hXd (P.le_shift (d : ℤ) Q hQ) hi₁ hi₂ _
  exact (Functor.map_eq_zero_iff (shiftFunctor C (d : ℤ))).mp (by simpa using hfd =≫ e.inv)

/-- Negative `d`-shift invariance: for a `dℤ`-cluster-tilting object property `P` and any `X : C`,
`P (X⟦-(d : ℤ)⟧) ↔ P X`. -/
theorem prop_shift_neg_natCast_iff (P : ObjectProperty C) (d : ℕ)
    [IsDZClusterTilting P d] (X : C) : P (X⟦-(d : ℤ)⟧) ↔ P X := by
  have := isClosedUnderIsomorphisms_of_isClusterTilting P d
  rw [← prop_shift_natCast_iff P d (X⟦-(d : ℤ)⟧)]
  exact P.prop_iff_of_iso
    (((shiftFunctorAdd' C (-(d : ℤ)) (d : ℤ) 0 (neg_add_cancel _)).app X).symm ≪≫
      (shiftFunctorZero C ℤ).app X)

/-- A `dℤ`-cluster-tilting object property is stable under the negative shift `-(d : ℤ)`. -/
instance instIsStableUnderShiftByNegNatCastOfIsDZClusterTilting (P : ObjectProperty C) (d : ℕ)
    [IsDZClusterTilting P d] : P.IsStableUnderShiftBy (-(d : ℤ)) where
  le_shift X hX := (prop_shift_neg_natCast_iff P d X).mpr hX

/-- $d$-shift periodicity: for a `dℤ`-cluster-tilting object property `P`, every `X : C`, and every
integer `k : ℤ`, `P (X⟦k * (d : ℤ)⟧) ↔ P X`. -/
theorem prop_shift_mul_iff (P : ObjectProperty C) (d : ℕ)
    [IsDZClusterTilting P d] (X : C) (k : ℤ) : P (X⟦k * (d : ℤ)⟧) ↔ P X := by
  have := isClosedUnderIsomorphisms_of_isClusterTilting P d
  induction k using Int.induction_on with
  | zero =>
    rw [zero_mul]; exact P.prop_iff_of_iso ((shiftFunctorZero C ℤ).app X)
  | succ n ih =>
    exact (P.prop_iff_of_iso ((shiftFunctorAdd' C ((n : ℤ) * (d : ℤ)) (d : ℤ)
      (((n : ℤ) + 1) * (d : ℤ)) (by ring)).app X)).trans
      ((prop_shift_natCast_iff P d (X⟦(n : ℤ) * (d : ℤ)⟧)).trans ih)
  | pred n ih =>
    exact (P.prop_iff_of_iso ((shiftFunctorAdd' C (-(n : ℤ) * (d : ℤ)) (-(d : ℤ))
      ((-(n : ℤ) - 1) * (d : ℤ)) (by ring)).app X)).trans
      ((prop_shift_neg_natCast_iff P d (X⟦-(n : ℤ) * (d : ℤ)⟧)).trans ih)

/-- Commuted $d$-shift periodicity: for a `dℤ`-cluster-tilting object property `P`, every `X : C`,
and every integer `k : ℤ`, `P (X⟦(d : ℤ) * k⟧) ↔ P X`. -/
theorem prop_shift_mul_right_iff (P : ObjectProperty C) (d : ℕ)
    [IsDZClusterTilting P d] (X : C) (k : ℤ) : P (X⟦(d : ℤ) * k⟧) ↔ P X := by
  rw [mul_comm]; exact prop_shift_mul_iff P d X k

private lemma shift_hom_eq_zero_iff_hom_neg_add_shift (U V : C) (d i : ℕ) (hi : i < d) :
    (∀ f : U⟦(i : ℤ)⟧ ⟶ V, f = 0) ↔
      ∀ g : U ⟶ (V⟦-(d : ℤ)⟧)⟦((d - i : ℕ) : ℤ)⟧, g = 0 := by
  have h1 := hom_shift_eq_zero_iff U V (i : ℤ) (-(d : ℤ) + ((d - i : ℕ) : ℤ)) 0 (by omega)
  let e0 : V⟦(0 : ℤ)⟧ ≅ V := (shiftFunctorZero C ℤ).app V
  let e1 : (V⟦-(d : ℤ)⟧)⟦((d - i : ℕ) : ℤ)⟧ ≅ V⟦-(d : ℤ) + ((d - i : ℕ) : ℤ)⟧ :=
    ((shiftFunctorAdd' C (-(d : ℤ)) ((d - i : ℕ) : ℤ)
      (-(d : ℤ) + ((d - i : ℕ) : ℤ)) rfl).app V).symm
  refine ⟨fun h g ↦ ?_, fun h f ↦ ?_⟩
  · have h0 : ∀ g' : U ⟶ V⟦-(d : ℤ) + ((d - i : ℕ) : ℤ)⟧, g' = 0 :=
      h1.mp fun f ↦ by simpa [e0] using h (f ≫ e0.hom) =≫ e0.inv
    simpa [e1] using h0 (g ≫ e1.hom) =≫ e1.inv
  · have hf0 : f ≫ e0.inv = 0 :=
      h1.mpr (fun g' ↦ by simpa [e1] using h (g' ≫ e1.inv) =≫ e1.hom) _
    simpa [e0] using hf0 =≫ e0.hom

/-- Positive-shift orthogonality characterization of membership in a `dℤ`-cluster-tilting object
property `P`: `P X ↔ ∀ Q ∈ P, ∀ 1 ≤ i < d, Hom(Q[i], X) = 0`. -/
theorem prop_iff_pos_shift_hom_eq_zero (P : ObjectProperty C) (d : ℕ)
    [IsDZClusterTilting P d] (X : C) :
    P X ↔
      ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : Q⟦(i : ℤ)⟧ ⟶ X, f = 0 := by
  rw [← prop_shift_neg_natCast_iff P d X, prop_iff_shift_hom_eq_zero P d (X⟦-(d : ℤ)⟧)]
  refine ⟨fun h Q hQ i hi₁ hi₂ f ↦ ?_, fun h Q hQ j hj₁ hj₂ g ↦ ?_⟩
  · exact (shift_hom_eq_zero_iff_hom_neg_add_shift Q X d i hi₂).mpr
      (h hQ (d - i) (by omega) (by omega)) f
  · have hdj : d - (d - j) = j := by omega
    have hshift := (shift_hom_eq_zero_iff_hom_neg_add_shift Q X d (d - j) (by omega)).mp
      (h hQ (d - j) (by omega) (by omega))
    rw [hdj] at hshift
    exact hshift g

/-- A `d`-cluster-tilting object property `P` whose membership is also characterized by
`∀ Q ∈ P, 1 ≤ i < d → Hom(Q[i], X) = 0` is `dℤ`-cluster-tilting. -/
theorem isDZClusterTilting_of_mem_iff_pos_shift_hom_eq_zero (P : ObjectProperty C) (d : ℕ)
    [IsClusterTilting P d]
    (h : ∀ X : C, P X ↔
      ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i < d → ∀ f : Q⟦(i : ℤ)⟧ ⟶ X, f = 0) :
    IsDZClusterTilting P d := by
  refine { le_shift := fun X hX ↦ (h (X⟦(d : ℤ)⟧)).mpr fun Q hQ i hi₁ hi₂ f ↦ ?_ }
  have hQ' : ∀ g : Q ⟶ X⟦((d - i : ℕ) : ℤ)⟧, g = 0 :=
    (prop_iff_shift_hom_eq_zero P d X).mp hX hQ (d - i) (by omega) (by omega)
  exact (hom_shift_eq_zero_iff Q X (i : ℤ) ((d - i : ℕ) : ℤ) (d : ℤ) (by omega)).mpr hQ' f

/-- For `d ≤ 1`, the top object property `⊤` on `C` is `dℤ`-cluster-tilting. -/
theorem isDZClusterTilting_top_of_le_one {d : ℕ} (hd : d ≤ 1) :
    IsDZClusterTilting (⊤ : ObjectProperty C) d where
  toIsClusterTilting := isClusterTilting_top_of_le_one hd
  le_shift _ _ := trivial

/-- For `d ≤ 1`, an object property `P` is `dℤ`-cluster-tilting if and only if `P = ⊤`. -/
theorem isDZClusterTilting_iff_eq_top_of_le_one (P : ObjectProperty C) {d : ℕ} (hd : d ≤ 1) :
    IsDZClusterTilting P d ↔ P = ⊤ :=
  ⟨fun _ ↦ eq_top_of_isClusterTilting_of_le_one P hd,
    fun h ↦ h ▸ isDZClusterTilting_top_of_le_one hd⟩

end DZClusterTiltingAndPeriodicity

section ResolutionTowerDefs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Given an object property `P` on a pretriangulated category `C`, an object `X : C`, and a length
`m : ℕ`, a `P`-resolution tower `ResolutionTower P X m` for `X` consists of syzygy objects
`Y 0, …, Y m` and `P`-terms `term 0, …, term m` in `C` with `Y 0 = X`,
`Y (Fin.last m) = term (Fin.last m)`, `P (term k)` for all `k`, and distinguished triangles
`Y (k + 1) ⟶ term k ⟶ Y k ⟶ (Y (k + 1))⟦1⟧` for all `0 ≤ k < m`. -/
structure ResolutionTower (P : ObjectProperty C) (X : C) (m : ℕ) where
  /-- The intermediate syzygy objects $Y_0, \dots, Y_m$ of the resolution tower. -/
  Y : Fin (m + 1) → C
  /-- The $\mathcal{P}$-approximating terms $P_0, \dots, P_m$ of the resolution tower. -/
  term : Fin (m + 1) → C
  /-- The first morphisms $Y_{k+1} \to P_k$ of the tower step triangles ($0 \le k < m$). -/
  u : ∀ k : Fin m, Y k.succ ⟶ term k.castSucc
  /-- The second morphisms $P_k \to Y_k$ of the tower step triangles ($0 \le k < m$). -/
  v : ∀ k : Fin m, term k.castSucc ⟶ Y k.castSucc
  /-- The connecting morphisms $Y_k \to Y_{k+1}[1]$ of the tower step triangles ($0 \le k < m$). -/
  w : ∀ k : Fin m, Y k.castSucc ⟶ (Y k.succ)⟦(1 : ℤ)⟧
  /-- Every object `term k` ($0 \le k \le m$) belongs to `P`. -/
  term_prop : ∀ k : Fin (m + 1), P (term k)
  /-- The initial syzygy object of the tower equals `X` ($Y_0 = X$). -/
  zero_eq : Y 0 = X
  /-- The terminal syzygy coincides with the terminal $\mathcal{P}$-term ($Y_m = P_m$). -/
  last_eq : Y (Fin.last m) = term (Fin.last m)
  /-- For every $0 \le k < m$, $Y_{k+1} \to P_k \to Y_k \to Y_{k+1}[1]$ is distinguished. -/
  distTriang_step : ∀ k : Fin m, Triangle.mk (u k) (v k) (w k) ∈ distTriang C

/-- Extensionality for `ResolutionTower` by equality of the core data `Y`, `term`, `u`, `v`, `w`. -/
@[ext]
lemma ResolutionTower.ext {P : ObjectProperty C} {X : C} {m : ℕ}
    {T₁ T₂ : ResolutionTower P X m} (hY : T₁.Y = T₂.Y) (hterm : T₁.term = T₂.term)
    (hu : HEq T₁.u T₂.u) (hv : HEq T₁.v T₂.v) (hw : HEq T₁.w T₂.w) : T₁ = T₂ := by
  cases T₁; cases T₂; subst hY hterm; cases hu; cases hv; cases hw; rfl

/-- The tail of a `P`-resolution tower of length `m + 1` for `X` is a `P`-resolution tower of
length `m` for `T.Y 1`, obtained by shifting all indices by `Fin.succ`. -/
@[expose]
def ResolutionTower.tail {P : ObjectProperty C} {X : C} {m : ℕ}
    (T : ResolutionTower P X (m + 1)) : ResolutionTower P (T.Y 1) m where
  Y j := T.Y j.succ
  term j := T.term j.succ
  u k := T.u k.succ
  v k := T.v k.succ
  w k := T.w k.succ
  term_prop j := T.term_prop j.succ
  zero_eq := rfl
  last_eq := T.last_eq
  distTriang_step k := T.distTriang_step k.succ

/-- The `j`-th syzygy object of `T.tail` is `T.Y j.succ`. -/
@[simp, grind =]
lemma ResolutionTower.tail_Y {P : ObjectProperty C} {X : C} {m : ℕ}
    (T : ResolutionTower P X (m + 1)) (j : Fin (m + 1)) : T.tail.Y j = T.Y j.succ := rfl

/-- The `j`-th `P`-term of `T.tail` is `T.term j.succ`. -/
@[simp, grind =]
lemma ResolutionTower.tail_term {P : ObjectProperty C} {X : C} {m : ℕ}
    (T : ResolutionTower P X (m + 1)) (j : Fin (m + 1)) : T.tail.term j = T.term j.succ := rfl

/-- The `k`-th first triangle morphism of `T.tail` is `T.u k.succ`. -/
@[simp, grind =]
lemma ResolutionTower.tail_u {P : ObjectProperty C} {X : C} {m : ℕ}
    (T : ResolutionTower P X (m + 1)) (k : Fin m) : T.tail.u k = T.u k.succ := rfl

/-- The `k`-th second triangle morphism of `T.tail` is `T.v k.succ`. -/
@[simp, grind =]
lemma ResolutionTower.tail_v {P : ObjectProperty C} {X : C} {m : ℕ}
    (T : ResolutionTower P X (m + 1)) (k : Fin m) : T.tail.v k = T.v k.succ := rfl

/-- The `k`-th connecting triangle morphism of `T.tail` is `T.w k.succ`. -/
@[simp, grind =]
lemma ResolutionTower.tail_w {P : ObjectProperty C} {X : C} {m : ℕ}
    (T : ResolutionTower P X (m + 1)) (k : Fin m) : T.tail.w k = T.w k.succ := rfl

end ResolutionTowerDefs

section KellerReitenResolutions

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma step_hom_shift_one_eq_zero {P : ObjectProperty C} {d : ℕ} (hP : IsHigherRigid P d)
    (hd : 2 ≤ d) {Y' P₀ Y : C} {u : Y' ⟶ P₀} {g : P₀ ⟶ Y} {w : Y ⟶ Y'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u g w ∈ distTriang C) (hg : IsRightApproximation P g)
    {Q : C} (hQ : P Q) (φ : Q ⟶ Y'⟦(1 : ℤ)⟧) : φ = 0 := by
  have hrot : (Triangle.mk u g w).rotate ∈ distTriang C := rot_of_distTriang _ hT
  have hcomp : φ ≫ (Triangle.mk u g w).rotate.mor₃ = 0 := by
    change φ ≫ (-u⟦(1 : ℤ)⟧') = 0
    exact hP.eq_zero hQ hg.prop (le_refl 1) (by omega) _
  obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₃ _ hrot φ hcomp
  let ψ' : Q ⟶ Y := ψ
  have hψw : φ = ψ' ≫ w := hψ
  have hgw : g ≫ w = 0 := comp_distTriang_mor_zero₂₃ _ hT
  rw [hψw, ← hg.lift_comp hQ ψ', assoc, hgw, comp_zero]

private lemma step_hom_shift_succ_eq_zero {P : ObjectProperty C} {d : ℕ} (hP : IsHigherRigid P d)
    {Y' P₀ Y : C} {u : Y' ⟶ P₀} {g : P₀ ⟶ Y} {w : Y ⟶ Y'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u g w ∈ distTriang C) (hP₀ : P P₀) {i : ℕ} (hi : i + 1 < d)
    (hY : ∀ ⦃Q : C⦄, P Q → ∀ ψ : Q ⟶ Y⟦(i : ℤ)⟧, ψ = 0)
    {Q : C} (hQ : P Q) (φ : Q ⟶ Y'⟦((i + 1 : ℕ) : ℤ)⟧) : φ = 0 := by
  have hrot : (Triangle.mk u g w).rotate ∈ distTriang C := rot_of_distTriang _ hT
  let Ts : Triangle C := (Triangle.shiftFunctor C (i : ℤ)).obj (Triangle.mk u g w).rotate
  have hTs : Ts ∈ distTriang C := Triangle.shift_distinguished _ hrot (i : ℤ)
  let eY' : Y'⟦((i + 1 : ℕ) : ℤ)⟧ ≅ Ts.obj₃ :=
    (shiftFunctorAdd' C 1 (i : ℤ) ((i + 1 : ℕ) : ℤ) (by omega)).app Y'
  let eP₀ : Ts.obj₁⟦(1 : ℤ)⟧ ≅ P₀⟦((i + 1 : ℕ) : ℤ)⟧ :=
    ((shiftFunctorAdd' C (i : ℤ) 1 ((i + 1 : ℕ) : ℤ) (by omega)).app P₀).symm
  have hcomp : (φ ≫ eY'.hom) ≫ Ts.mor₃ = 0 := by
    have hz : ((φ ≫ eY'.hom) ≫ Ts.mor₃) ≫ eP₀.hom = 0 :=
      hP.eq_zero hQ hP₀ (by omega) hi _
    simpa using hz =≫ eP₀.inv
  obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₃ Ts hTs (φ ≫ eY'.hom) hcomp
  have hψ0 : ψ = 0 := hY hQ ψ
  have hφ' : φ ≫ eY'.hom = 0 := by rw [hψ, hψ0, zero_comp]
  simpa using hφ' =≫ eY'.inv

private noncomputable def krStepObj (P : ObjectProperty C) [IsContravariantlyFinite P] (Y : C) :
    C := (distinguished_cocone_triangle₁ (rightApproximationMor P Y)).choose

private noncomputable def krStepMor₁ (P : ObjectProperty C) [IsContravariantlyFinite P] (Y : C) :
    krStepObj P Y ⟶ rightApproximationObj P Y :=
  (distinguished_cocone_triangle₁ (rightApproximationMor P Y)).choose_spec.choose

private noncomputable def krStepMor₃ (P : ObjectProperty C) [IsContravariantlyFinite P] (Y : C) :
    Y ⟶ (krStepObj P Y)⟦(1 : ℤ)⟧ :=
  (distinguished_cocone_triangle₁ (rightApproximationMor P Y)).choose_spec.choose_spec.choose

private lemma krStep_distinguished (P : ObjectProperty C) [IsContravariantlyFinite P] (Y : C) :
    Triangle.mk (krStepMor₁ P Y) (rightApproximationMor P Y) (krStepMor₃ P Y) ∈
      distTriang C :=
  (distinguished_cocone_triangle₁ (rightApproximationMor P Y)).choose_spec.choose_spec.choose_spec

private noncomputable def krIterObj (P : ObjectProperty C) [IsContravariantlyFinite P]
    (X : C) : ℕ → C
  | 0 => X
  | k + 1 => krStepObj P (krIterObj P X k)

private lemma krIterObj_hom_shift_eq_zero (P : ObjectProperty C) {d : ℕ} [IsClusterTilting P d]
    (hd : 2 ≤ d) (X : C) :
    ∀ k : ℕ, k < d → ∀ ⦃Q : C⦄, P Q → ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ∀ f : Q ⟶ (krIterObj P X k)⟦(i : ℤ)⟧, f = 0
  | 0, _, _, _, _, hi₁, hi₂, _ => absurd hi₂ (by omega)
  | k + 1, hk, _, hQ, i, hi₁, hi₂, f => by
    have hrig : IsHigherRigid P d := isHigherRigid_of_isClusterTilting P d
    obtain rfl | hi' := eq_or_lt_of_le hi₁
    · exact step_hom_shift_one_eq_zero hrig hd (krStep_distinguished P (krIterObj P X k))
        (isRightApproximation_rightApproximationMor P _) hQ f
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
      exact step_hom_shift_succ_eq_zero hrig (krStep_distinguished P (krIterObj P X k))
        (prop_rightApproximationObj P _) (by omega)
        (fun _ hQ' ψ ↦ krIterObj_hom_shift_eq_zero P hd X k (by omega) hQ' j (by omega)
          (by omega) ψ) hQ f

private lemma prop_krIterObj_sub_one (P : ObjectProperty C) {d : ℕ} [IsClusterTilting P d]
    (hd : 2 ≤ d) (X : C) : P (krIterObj P X (d - 1)) :=
  (prop_iff_shift_hom_eq_zero P d _).mpr fun _ hQ i hi₁ hi₂ f ↦
    krIterObj_hom_shift_eq_zero P hd X (d - 1) (by omega) hQ i hi₁ (by omega) f

/-- Keller–Reiten's `(d - 1)`-step `P`-resolution tower for an arbitrary object `X : C` when `P`
is `d`-cluster-tilting with `2 ≤ d`. -/
noncomputable def kellerReitenTower (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d]
    (hd : 2 ≤ d) (X : C) : ResolutionTower P X (d - 1) where
  Y j := krIterObj P X j.val
  term j := if (j.val : ℕ) < d - 1 then rightApproximationObj P (krIterObj P X j.val)
    else krIterObj P X (d - 1)
  u k := eqToHom (by simp [krIterObj]) ≫ krStepMor₁ P (krIterObj P X k.val) ≫
    eqToHom (by simp [Fin.val_castSucc, k.isLt])
  v k := eqToHom (by simp [Fin.val_castSucc, k.isLt]) ≫
    rightApproximationMor P (krIterObj P X k.val)
  w k := krStepMor₃ P (krIterObj P X k.val) ≫ eqToHom (by simp [krIterObj])
  term_prop j := by
    by_cases hj : (j.val : ℕ) < d - 1
    · simpa [hj] using prop_rightApproximationObj P (krIterObj P X j.val)
    · simpa [hj] using prop_krIterObj_sub_one P hd X
  zero_eq := rfl
  last_eq := by simp
  distTriang_step k := by
    refine isomorphic_distinguished _ (krStep_distinguished P (krIterObj P X k.val)) _ ?_
    refine Triangle.isoMk _ _ (eqToIso (by simp [krIterObj]))
      (eqToIso (by simp [Fin.val_castSucc, k.isLt])) (Iso.refl _) ?_ ?_ ?_
    · simp
    · simp
    · simp [eqToHom_map]

/-- The initial syzygy object of `kellerReitenTower P d hd X` is `X`. -/
@[simp, grind =]
lemma kellerReitenTower_Y_zero (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d]
    (hd : 2 ≤ d) (X : C) : (kellerReitenTower P d hd X).Y 0 = X :=
  (kellerReitenTower P d hd X).zero_eq

/-- For each `k : Fin (d - 1)`, the `k.castSucc`-th term of `kellerReitenTower P d hd X` is the
chosen right `P`-approximation object of the `k.castSucc`-th syzygy object. -/
@[simp, grind =]
lemma kellerReitenTower_term_castSucc (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d]
    (hd : 2 ≤ d) (X : C) (k : Fin (d - 1)) :
    (kellerReitenTower P d hd X).term k.castSucc =
      rightApproximationObj P ((kellerReitenTower P d hd X).Y k.castSucc) := by
  simp [kellerReitenTower, Fin.val_castSucc, k.isLt]

/-- The terminal `P`-term of `kellerReitenTower P d hd X` equals its terminal syzygy object. -/
@[simp, grind =]
lemma kellerReitenTower_term_last (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d]
    (hd : 2 ≤ d) (X : C) :
    (kellerReitenTower P d hd X).term (Fin.last (d - 1)) =
      (kellerReitenTower P d hd X).Y (Fin.last (d - 1)) := by
  simp [kellerReitenTower]

/-- Every object `X : C` of a pretriangulated category admits a `P`-resolution tower of length
`d - 1` whenever `P` is `d`-cluster-tilting with `2 ≤ d`. -/
theorem nonempty_resolutionTower (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d]
    (hd : 2 ≤ d) (X : C) : Nonempty (ResolutionTower P X (d - 1)) :=
  ⟨kellerReitenTower P d hd X⟩

/-- Special case `d = 2` of Keller–Reiten's resolution theorem: for a `2`-cluster-tilting
object property `P`, every object `X : C` fits into a distinguished triangle
`P₁ ⟶ P₀ ⟶ X ⟶ P₁⟦1⟧` with `P P₀` and `P P₁`. -/
theorem exists_distTriang_of_isClusterTilting_two (P : ObjectProperty C) [IsClusterTilting P 2]
    (X : C) :
    ∃ (P₁ P₀ : C) (u : P₁ ⟶ P₀) (v : P₀ ⟶ X) (w : X ⟶ P₁⟦(1 : ℤ)⟧),
      P P₀ ∧ P P₁ ∧ Triangle.mk u v w ∈ distTriang C := by
  let T : ResolutionTower P X 1 := kellerReitenTower P 2 (le_refl 2) X
  have h1 : T.Y 1 = T.term 1 := T.last_eq
  have h0 : T.Y 0 = X := T.zero_eq
  refine ⟨T.term 1, T.term 0, eqToHom h1.symm ≫ T.u 0, T.v 0 ≫ eqToHom h0,
    eqToHom h0.symm ≫ T.w 0 ≫ (eqToHom h1)⟦(1 : ℤ)⟧', T.term_prop 0, T.term_prop 1, ?_⟩
  refine isomorphic_distinguished _ (T.distTriang_step 0) _ ?_
  refine Triangle.isoMk _ _ (eqToIso h1.symm) (Iso.refl _) (eqToIso h0.symm) ?_ ?_ ?_
  · simp
  · simp
  · simp [eqToHom_map]

/-- Grothendieck group alternating-sum identity: for an essentially small pretriangulated category
`C`, any object property `P`, any object `X : C`, and any `P`-resolution tower `T` of length `m`
for `X`, the class of `X` in `TriangulatedK0 C` equals the alternating sum
`∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • TriangulatedK0.of (T.term k)`. -/
theorem ResolutionTower.triangulatedK0_of_eq [EssentiallySmall.{w} C]
    {P : ObjectProperty C} {X : C} {m : ℕ} (T : ResolutionTower P X m) :
    TriangulatedK0.of X =
      ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • TriangulatedK0.of (T.term k) := by
  induction m generalizing X with
  | zero =>
    have hX : X = T.term 0 := T.zero_eq.symm.trans T.last_eq
    simp [hX]
  | succ m ih =>
    have hdt := TriangulatedK0.of_eq_add_of_distTriang (T.distTriang_step 0)
    have h0 : T.Y 0 = X := T.zero_eq
    have hX : TriangulatedK0.of X = TriangulatedK0.of (T.term 0) - TriangulatedK0.of (T.Y 1) := by
      change TriangulatedK0.of X = TriangulatedK0.of (T.term (Fin.castSucc 0)) -
        TriangulatedK0.of (T.Y (Fin.succ 0))
      rw [hdt, show T.Y (Fin.castSucc 0) = X from h0, add_sub_cancel_left]
    rw [hX, ih T.tail, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      Fin.sum_univ_succ (f := fun k : Fin (m + 2) ↦
        (-1 : ℤ) ^ (k : ℕ) • TriangulatedK0.of (T.term k))]
    simp only [Fin.val_zero, pow_zero, one_zsmul, ResolutionTower.tail_term, Fin.val_succ,
      pow_add, pow_one, mul_neg, mul_one, neg_zsmul]

/-- When `P` is a `d`-cluster-tilting object property with `2 ≤ d` on an essentially small
pretriangulated category `C`, the additive subgroup of `TriangulatedK0 C` generated by the classes
`{[Q] | P Q}` equals `⊤ : AddSubgroup (TriangulatedK0 C)`. -/
theorem triangulatedK0_closure_eq_top [EssentiallySmall.{w} C]
    (P : ObjectProperty C) (d : ℕ) [IsClusterTilting P d] (hd : 2 ≤ d) :
    AddSubgroup.closure {x : TriangulatedK0 C | ∃ Q : C, P Q ∧ TriangulatedK0.of Q = x} =
      ⊤ := by
  rw [eq_top_iff, ← TriangulatedK0.closure_range_of, AddSubgroup.closure_le]
  rintro x ⟨X, rfl⟩
  let T := kellerReitenTower P d hd X
  rw [T.triangulatedK0_of_eq]
  refine sum_mem fun k _ ↦ zsmul_mem (AddSubgroup.subset_closure ?_) _
  exact ⟨T.term k, T.term_prop k, rfl⟩

end KellerReitenResolutions

section Witnesses

/-- For `2 ≤ d`, the top object property `⊤` on a category with zero morphisms and a `ℤ`-shift
is `d`-rigid if and only if every object of `C` is a zero object. -/
theorem isHigherRigid_top_iff_forall_isZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasShift C ℤ] {d : ℕ} (hd : 2 ≤ d) :
    IsHigherRigid (⊤ : ObjectProperty C) d ↔ ∀ X : C, IsZero X := by
  refine ⟨fun hrig X ↦ ?_,
    fun hzero ↦ { hom_shift_eq_zero := fun X _ _ _ _ _ _ f ↦ (hzero X).eq_of_src f 0 }⟩
  rw [IsZero.iff_id_eq_zero]
  have hid : (𝟙 X)⟦(1 : ℤ)⟧' = 0 :=
    hrig.eq_zero (X := X⟦(1 : ℤ)⟧) (Y := X) trivial trivial (le_refl 1) (by omega)
      ((𝟙 X)⟦(1 : ℤ)⟧')
  exact (Functor.map_eq_zero_iff (shiftFunctor C (1 : ℤ))).mp hid

/-- For `2 ≤ d`, the top object property `⊤` on a category with zero morphisms and a `ℤ`-shift
is `d`-cluster-tilting if and only if every object of `C` is a zero object. -/
theorem isClusterTilting_top_iff_forall_isZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasShift C ℤ] {d : ℕ} (hd : 2 ≤ d) :
    IsClusterTilting (⊤ : ObjectProperty C) d ↔ ∀ X : C, IsZero X :=
  ⟨fun _ ↦ (isHigherRigid_top_iff_forall_isZero hd).mp
      (isHigherRigid_of_isClusterTilting (⊤ : ObjectProperty C) d),
    fun hzero ↦
      { mem_iff_hom_shift_eq_zero := fun X ↦
          ⟨fun _ _ _ _ _ _ f ↦ (hzero X).eq_of_src f 0, fun _ ↦ trivial⟩
        mem_iff_shift_hom_eq_zero := fun X ↦
          ⟨fun _ _ _ _ _ _ f ↦ (hzero (X⟦(_ : ℤ)⟧)).eq_of_tgt f 0, fun _ ↦ trivial⟩ }⟩

/-- For `2 ≤ d`, the top object property `⊤` on a category with zero morphisms and a `ℤ`-shift
is `dℤ`-cluster-tilting if and only if every object of `C` is a zero object. -/
theorem isDZClusterTilting_top_iff_forall_isZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasShift C ℤ] {d : ℕ} (hd : 2 ≤ d) :
    IsDZClusterTilting (⊤ : ObjectProperty C) d ↔ ∀ X : C, IsZero X :=
  ⟨fun h ↦ (isClusterTilting_top_iff_forall_isZero hd).mp h.toIsClusterTilting,
    fun hzero ↦
      { toIsClusterTilting := (isClusterTilting_top_iff_forall_isZero hd).mpr hzero
        le_shift := fun _ _ ↦ trivial }⟩

/-- Given an abelian category `A` and `d : ℕ`, `divCohomologyProp A d` is the object property
on `HomotopyCategory A (ComplexShape.up ℤ)` of complexes whose cohomology is concentrated in degrees
divisible by `(d : ℤ)` ($H^n(X) = 0$ whenever `(d : ℤ) ∤ n`). -/
@[expose]
noncomputable def divCohomologyProp (A : Type u) [Category.{v} A] [Abelian A] (d : ℕ) :
    ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
  fun X ↦ ∀ n : ℤ, ¬ ((d : ℤ) ∣ n) →
    IsZero ((HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n).obj X)

/-- Membership characterization of `divCohomologyProp A d`: a complex `X` satisfies
`divCohomologyProp A d` if and only if its cohomology vanishes in every degree `n : ℤ` not
divisible by `(d : ℤ)`. -/
@[grind =]
lemma divCohomologyProp_iff (A : Type u) [Category.{v} A] [Abelian A] (d : ℕ)
    (X : HomotopyCategory A (ComplexShape.up ℤ)) :
    divCohomologyProp A d X ↔ ∀ n : ℤ, ¬ ((d : ℤ) ∣ n) →
      IsZero ((HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n).obj X) :=
  Iff.rfl

private abbrev cZ : ComplexShape ℤ := ComplexShape.up ℤ

/-- `divCohomologyProp A d` is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsDivCohomologyProp
    (A : Type u) [Category.{v} A] [Abelian A] (d : ℕ) :
    (divCohomologyProp A d).IsClosedUnderIsomorphisms where
  of_iso e hX n hn := (hX n hn).of_iso
    ((HomotopyCategory.homologyFunctor A cZ n).mapIso e.symm)

private lemma exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero
    {A : Type*} [Category* A] [Abelian A]
    (hsplit : ∀ K : CochainComplex A ℤ,
      ∃ L : CochainComplex A ℤ, (∀ i j : ℤ, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L))
    (X : HomotopyCategory A cZ) :
    ∃ E : ℤ → A, Nonempty (X ≅ (HomotopyCategory.quotient A cZ).obj (graded cZ E)) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨L, hL, ⟨e⟩⟩ := hsplit K
  refine ⟨L.X, ⟨HomotopyCategory.isoOfHomotopyEquiv e ≪≫
    (HomotopyCategory.quotient A cZ).mapIso (Hom.isoOfComponents (fun _ ↦ Iso.refl _) ?_)⟩⟩
  intro _ _ _; simp [hL]

private lemma quotient_map_graded_eq_zero_iff {A : Type*} [Category* A] [Abelian A]
    {E F : ℤ → A} (φ : graded cZ E ⟶ graded cZ F) :
    (HomotopyCategory.quotient A cZ).map φ = 0 ↔ φ = 0 := by
  rw [HomotopyCategory.quotient_map_eq_zero_iff]
  refine ⟨fun ⟨h⟩ ↦ HomologicalComplex.Hom.ext (funext fun i ↦ ?_),
    fun hφ ↦ ⟨by rw [hφ]⟩⟩
  have hc := h.comm i
  rw [dNext_eq _ (show cZ.Rel i (i + 1) by simp),
    prevD_eq _ (show cZ.Rel (i - 1) i by simp)] at hc
  simpa using hc

private lemma divCohomologyProp_graded_iff {A : Type*} [Category* A] [Abelian A]
    (d : ℕ) (E : ℤ → A) :
    divCohomologyProp A d ((HomotopyCategory.quotient A cZ).obj (graded cZ E)) ↔
      ∀ n : ℤ, ¬ ((d : ℤ) ∣ n) → IsZero (E n) := by
  rw [divCohomologyProp_iff]
  refine forall₂_congr fun n _ ↦ ?_
  have e : (HomotopyCategory.homologyFunctor A cZ n).obj
      ((HomotopyCategory.quotient A cZ).obj (graded cZ E)) ≅ E n :=
    (HomotopyCategory.homologyFunctorFactors A cZ n).app (graded cZ E) ≪≫
      ((graded cZ E).XIsoHomologyOfDEqZero n rfl rfl).symm
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

private noncomputable def gradedShiftIso {A : Type*} [Category* A] [Abelian A]
    (E : ℤ → A) (i : ℤ) :
    ((HomotopyCategory.quotient A cZ).obj (graded cZ E))⟦i⟧ ≅
      (HomotopyCategory.quotient A cZ).obj (graded cZ (fun n ↦ E (n + i))) :=
  (((HomotopyCategory.quotient A cZ).commShiftIso i).app (graded cZ E)).symm ≪≫
    (HomotopyCategory.quotient A cZ).mapIso
      (Hom.isoOfComponents (fun n ↦ Iso.refl (E (n + i))) (fun _ _ _ ↦ by cat_disch))

private lemma divCohomologyProp_graded_dvd {A : Type*} [Category* A] [Abelian A]
    (d : ℕ) (E : ℤ → A) :
    divCohomologyProp A d
      ((HomotopyCategory.quotient A cZ).obj
        (graded cZ (fun n ↦ if (d : ℤ) ∣ n then E n else 0))) := by
  rw [divCohomologyProp_graded_iff]
  intro n hn
  simpa [hn] using Limits.isZero_zero A

/-- `divCohomologyProp A d` is stable under the `d`-fold shift `(d : ℤ)` for any abelian category
`A` where every cochain complex is split (homotopy equivalent to a zero-differential complex). -/
theorem isStableUnderShiftBy_divCohomologyProp_of_split
    {A : Type*} [Category* A] [Abelian A]
    (hsplit : ∀ K : CochainComplex A ℤ,
      ∃ L : CochainComplex A ℤ, (∀ i j : ℤ, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L))
    (d : ℕ) :
    (divCohomologyProp A d).IsStableUnderShiftBy (d : ℤ) where
  le_shift X hX := by
    obtain ⟨E, ⟨eX⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit X
    have hE := (divCohomologyProp_graded_iff d E).mp
      ((divCohomologyProp A d).prop_of_iso eX hX)
    let eS := (shiftFunctor (HomotopyCategory A cZ) (d : ℤ)).mapIso eX ≪≫
      gradedShiftIso E (d : ℤ)
    refine (divCohomologyProp A d).prop_of_iso eS.symm ?_
    rw [divCohomologyProp_graded_iff]
    intro n hn
    exact hE (n + (d : ℤ)) (fun hdiv ↦ hn ((Int.dvd_add_left (dvd_refl _)).mp hdiv))

/-- When every cochain complex in `A` is split, `divCohomologyProp A d` is contravariantly
finite. -/
theorem isContravariantlyFinite_divCohomologyProp_of_split
    {A : Type*} [Category* A] [Abelian A]
    (hsplit : ∀ K : CochainComplex A ℤ,
      ∃ L : CochainComplex A ℤ, (∀ i j : ℤ, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L))
    (d : ℕ) :
    IsContravariantlyFinite (divCohomologyProp A d) where
  exists_rightApproximation X := by
    classical
    obtain ⟨E, ⟨eX⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit X
    let quot := HomotopyCategory.quotient A cZ
    let E₀ : ℤ → A := fun n ↦ if (d : ℤ) ∣ n then E n else 0
    let ι : graded cZ E₀ ⟶ graded cZ E :=
      { f n := if h : (d : ℤ) ∣ n then eqToHom (by simp [E₀, h]) else 0
        comm' _ _ _ := by simp }
    refine ⟨quot.obj (graded cZ E₀), quot.map ι ≫ eX.inv,
      divCohomologyProp_graded_dvd d E, fun A' hA' g ↦ ?_⟩
    obtain ⟨F, ⟨eA⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit A'
    have hF : ∀ n : ℤ, ¬ ((d : ℤ) ∣ n) → IsZero (F n) :=
      (divCohomologyProp_graded_iff d F).mp ((divCohomologyProp A d).prop_of_iso eA hA')
    obtain ⟨φ, hφ⟩ := quot.map_surjective (eA.inv ≫ g ≫ eX.hom)
    let ψ : graded cZ F ⟶ graded cZ E₀ :=
      { f n := if h : (d : ℤ) ∣ n then φ.f n ≫ eqToHom (by simp [E₀, h]) else 0
        comm' _ _ _ := by simp }
    have hψι : ψ ≫ ι = φ := HomologicalComplex.Hom.ext <| funext fun n ↦ by
      change ψ.f n ≫ ι.f n = φ.f n
      by_cases hn : (d : ℤ) ∣ n
      · simp [ψ, ι, hn]
      · simpa [ψ, ι, hn] using ((hF n hn).eq_of_src (φ.f n) 0).symm
    refine ⟨eA.hom ≫ quot.map ψ, ?_⟩
    rw [assoc, ← assoc (quot.map ψ), ← quot.map_comp, hψι, hφ]; simp

/-- When every cochain complex in `A` is split, `divCohomologyProp A d` is covariantly finite. -/
theorem isCovariantlyFinite_divCohomologyProp_of_split
    {A : Type*} [Category* A] [Abelian A]
    (hsplit : ∀ K : CochainComplex A ℤ,
      ∃ L : CochainComplex A ℤ, (∀ i j : ℤ, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L))
    (d : ℕ) :
    IsCovariantlyFinite (divCohomologyProp A d) where
  exists_leftApproximation X := by
    classical
    obtain ⟨E, ⟨eX⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit X
    let quot := HomotopyCategory.quotient A cZ
    let E₀ : ℤ → A := fun n ↦ if (d : ℤ) ∣ n then E n else 0
    let π : graded cZ E ⟶ graded cZ E₀ :=
      { f n := if h : (d : ℤ) ∣ n then eqToHom (by simp [E₀, h]) else 0
        comm' _ _ _ := by simp }
    refine ⟨quot.obj (graded cZ E₀), eX.hom ≫ quot.map π,
      divCohomologyProp_graded_dvd d E, fun B' hB' g ↦ ?_⟩
    obtain ⟨F, ⟨eB⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit B'
    have hF : ∀ n : ℤ, ¬ ((d : ℤ) ∣ n) → IsZero (F n) :=
      (divCohomologyProp_graded_iff d F).mp ((divCohomologyProp A d).prop_of_iso eB hB')
    obtain ⟨φ, hφ⟩ := quot.map_surjective (eX.inv ≫ g ≫ eB.hom)
    let ψ : graded cZ E₀ ⟶ graded cZ F :=
      { f n := if h : (d : ℤ) ∣ n then eqToHom (by simp [E₀, h]) ≫ φ.f n else 0
        comm' _ _ _ := by simp }
    have hπψ : π ≫ ψ = φ := HomologicalComplex.Hom.ext <| funext fun n ↦ by
      change π.f n ≫ ψ.f n = φ.f n
      by_cases hn : (d : ℤ) ∣ n
      · simp [π, ψ, hn]
      · simpa [π, ψ, hn] using ((hF n hn).eq_of_tgt (φ.f n) 0).symm
    refine ⟨quot.map ψ ≫ eB.inv, ?_⟩
    rw [assoc, ← assoc (quot.map π), ← quot.map_comp, hπψ, hφ]; simp

/-- When every cochain complex in `A` is split, `divCohomologyProp A d` is functorially
finite. -/
theorem isFunctoriallyFinite_divCohomologyProp_of_split
    {A : Type*} [Category* A] [Abelian A]
    (hsplit : ∀ K : CochainComplex A ℤ,
      ∃ L : CochainComplex A ℤ, (∀ i j : ℤ, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L))
    (d : ℕ) :
    IsFunctoriallyFinite (divCohomologyProp A d) :=
  let _ := isContravariantlyFinite_divCohomologyProp_of_split hsplit d
  let _ := isCovariantlyFinite_divCohomologyProp_of_split hsplit d
  {}

private lemma graded_hom_shift_eq_zero_of_dvd {A : Type*} [Category* A] [Abelian A]
    {d i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i < d) {E F : ℤ → A}
    (hE : ∀ n : ℤ, ¬ ((d : ℤ) ∣ n) → IsZero (E n))
    (hF : ∀ n : ℤ, ¬ ((d : ℤ) ∣ n) → IsZero (F n))
    (φ : graded cZ E ⟶ graded cZ (fun n ↦ F (n + (i : ℤ)))) : φ = 0 :=
  HomologicalComplex.Hom.ext <| funext fun n ↦ by
    by_cases hn : (d : ℤ) ∣ n
    · refine (hF (n + (i : ℤ)) fun hdiv ↦ ?_).eq_of_tgt (φ.f n) 0
      have hdi : (d : ℤ) ∣ (i : ℤ) := (Int.dvd_add_right hn).mp hdiv
      have hle := Int.le_of_dvd (by omega) hdi
      omega
    · exact (hE n hn).eq_of_src (φ.f n) 0

private lemma divCohomologyProp_graded_ite_dvd {A : Type*} [Category* A] [Abelian A]
    (d : ℕ) (m : ℤ) (hm : (d : ℤ) ∣ m) (M : A) :
    divCohomologyProp A d
      ((HomotopyCategory.quotient A cZ).obj (graded cZ (fun n ↦ if n = m then M else 0))) := by
  rw [divCohomologyProp_graded_iff]
  intro n hn
  have hne : n ≠ m := fun h ↦ hn (h ▸ hm)
  simpa [hne] using Limits.isZero_zero A

/-- When every cochain complex in `A` is split and `1 ≤ d`, `divCohomologyProp A d` is a
`d`-cluster-tilting object property on `HomotopyCategory A (ComplexShape.up ℤ)`. -/
theorem isClusterTilting_divCohomologyProp_of_split
    {A : Type*} [Category* A] [Abelian A]
    (hsplit : ∀ K : CochainComplex A ℤ,
      ∃ L : CochainComplex A ℤ, (∀ i j : ℤ, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L))
    {d : ℕ} (hd : 1 ≤ d) :
    IsClusterTilting (divCohomologyProp A d) d := by
  classical
  let _ := isFunctoriallyFinite_divCohomologyProp_of_split hsplit d
  let quot := HomotopyCategory.quotient A cZ
  refine
    { mem_iff_hom_shift_eq_zero := fun X ↦ ?_
      mem_iff_shift_hom_eq_zero := fun X ↦ ?_ }
  · obtain ⟨E, ⟨eX⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit X
    refine ⟨fun hX Q hQ i hi₁ hi₂ f ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨F, ⟨eQ⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit Q
      have hE := (divCohomologyProp_graded_iff d E).mp
        ((divCohomologyProp A d).prop_of_iso eX hX)
      have hF := (divCohomologyProp_graded_iff d F).mp
        ((divCohomologyProp A d).prop_of_iso eQ hQ)
      let eQS := (shiftFunctor (HomotopyCategory A cZ) (i : ℤ)).mapIso eQ ≪≫
        gradedShiftIso F (i : ℤ)
      obtain ⟨φ, hφ⟩ := quot.map_surjective (eX.inv ≫ f ≫ eQS.hom)
      have hf0 : eX.inv ≫ f ≫ eQS.hom = 0 := by
        rw [← hφ, graded_hom_shift_eq_zero_of_dvd hi₁ hi₂ hE hF φ, quot.map_zero]
      simpa using eX.hom ≫= hf0 =≫ eQS.inv
    · apply (divCohomologyProp A d).prop_of_iso eX.symm
      rw [divCohomologyProp_graded_iff]
      intro m hm
      rw [IsZero.iff_id_eq_zero]
      let r : ℤ := m % (d : ℤ)
      have hr0 : 0 < r := by
        have hr_nn : 0 ≤ r := Int.emod_nonneg m (by omega)
        have hr_ne : r ≠ 0 := fun hr ↦ hm (Int.dvd_of_emod_eq_zero hr)
        omega
      have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos m (by omega)
      let i : ℕ := Int.toNat ((d : ℤ) - r)
      have hi1 : 1 ≤ i := by omega
      have hi2 : i < d := by omega
      have hidvd : (d : ℤ) ∣ m + (i : ℤ) := by
        have hi_eq : (i : ℤ) = (d : ℤ) - r := Int.toNat_of_nonneg (by omega)
        have hdiv := Int.mul_ediv_add_emod m (d : ℤ)
        refine ⟨m / (d : ℤ) + 1, ?_⟩
        change (d : ℤ) * (m / (d : ℤ)) + r = m at hdiv
        linarith
      let F : ℤ → A := fun n ↦ if n = m + (i : ℤ) then E m else 0
      have hPF : divCohomologyProp A d (quot.obj (graded cZ F)) :=
        divCohomologyProp_graded_ite_dvd d (m + (i : ℤ)) hidvd (E m)
      let eSF := gradedShiftIso F (i : ℤ)
      have heq : (graded cZ E).X m = (graded cZ (fun n ↦ F (n + (i : ℤ)))).X m := by
        change E m = F (m + (i : ℤ)); simp [F]
      let φ : graded cZ E ⟶ graded cZ (fun n ↦ F (n + (i : ℤ))) :=
        { f n := if hn : n = m then eqToHom (hn ▸ heq) else 0, comm' _ _ _ := by simp }
      have hzero := h hPF i hi1 hi2 (eX.hom ≫ quot.map φ ≫ eSF.inv)
      have hφ0 := (quotient_map_graded_eq_zero_iff φ).mp
        (by simpa using eX.inv ≫= hzero =≫ eSF.hom)
      have hm0 : eqToHom heq = 0 := by simpa [φ] using HomologicalComplex.congr_hom hφ0 m
      simpa using hm0 =≫ eqToHom heq.symm
  · obtain ⟨E, ⟨eX⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit X
    refine ⟨fun hX Q hQ i hi₁ hi₂ f ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨F, ⟨eQ⟩⟩ := exists_graded_iso_of_exists_homotopyEquiv_d_eq_zero hsplit Q
      have hE := (divCohomologyProp_graded_iff d E).mp
        ((divCohomologyProp A d).prop_of_iso eX hX)
      have hF := (divCohomologyProp_graded_iff d F).mp
        ((divCohomologyProp A d).prop_of_iso eQ hQ)
      let eXS := (shiftFunctor (HomotopyCategory A cZ) (i : ℤ)).mapIso eX ≪≫
        gradedShiftIso E (i : ℤ)
      obtain ⟨φ, hφ⟩ := quot.map_surjective (eQ.inv ≫ f ≫ eXS.hom)
      have hf0 : eQ.inv ≫ f ≫ eXS.hom = 0 := by
        rw [← hφ, graded_hom_shift_eq_zero_of_dvd hi₁ hi₂ hF hE φ, quot.map_zero]
      simpa using eQ.hom ≫= hf0 =≫ eXS.inv
    · apply (divCohomologyProp A d).prop_of_iso eX.symm
      rw [divCohomologyProp_graded_iff]
      intro m hm
      rw [IsZero.iff_id_eq_zero]
      let r : ℤ := m % (d : ℤ)
      have hr0 : 0 < r := by
        have hr_nn : 0 ≤ r := Int.emod_nonneg m (by omega)
        have hr_ne : r ≠ 0 := fun hr ↦ hm (Int.dvd_of_emod_eq_zero hr)
        omega
      have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos m (by omega)
      let i : ℕ := Int.toNat r
      have hi1 : 1 ≤ i := by omega
      have hi2 : i < d := by omega
      have hn0dvd : (d : ℤ) ∣ m - (i : ℤ) := by
        have hi_eq : (i : ℤ) = r := Int.toNat_of_nonneg (by omega)
        have hdiv := Int.mul_ediv_add_emod m (d : ℤ)
        refine ⟨m / (d : ℤ), ?_⟩
        change (d : ℤ) * (m / (d : ℤ)) + r = m at hdiv
        linarith
      let F : ℤ → A := fun n ↦ if n = m - (i : ℤ) then E m else 0
      have hPF : divCohomologyProp A d (quot.obj (graded cZ F)) :=
        divCohomologyProp_graded_ite_dvd d (m - (i : ℤ)) hn0dvd (E m)
      let eSE := gradedShiftIso E (i : ℤ)
      have heq : (graded cZ F).X (m - (i : ℤ)) =
          (graded cZ (fun n ↦ E (n + (i : ℤ)))).X (m - (i : ℤ)) := by
        change F (m - (i : ℤ)) = E (m - (i : ℤ) + (i : ℤ))
        simp [F, sub_add_cancel]
      let φ : graded cZ F ⟶ graded cZ (fun n ↦ E (n + (i : ℤ))) :=
        { f n := if hn : n = m - (i : ℤ) then eqToHom (hn ▸ heq) else 0
          comm' _ _ _ := by simp }
      have hzero := h hPF i hi1 hi2 (quot.map φ ≫ eSE.inv ≫ (shiftFunctor _ (i : ℤ)).map eX.inv)
      have hφ0 := (quotient_map_graded_eq_zero_iff φ).mp
        (by simpa using hzero =≫ (shiftFunctor _ (i : ℤ)).map eX.hom ≫ eSE.hom)
      have hm0 : eqToHom heq = 0 := by
        simpa [φ] using HomologicalComplex.congr_hom hφ0 (m - (i : ℤ))
      have hm1 : 𝟙 (E (m - (i : ℤ) + (i : ℤ))) = 0 := by
        simpa [F] using eqToHom heq.symm ≫= hm0
      simpa using eqToHom (congrArg E (sub_add_cancel m (i : ℤ)).symm) ≫=
        hm1 =≫ eqToHom (congrArg E (sub_add_cancel m (i : ℤ)))

/-- When every cochain complex in `A` is split and `1 ≤ d`, `divCohomologyProp A d` is a
`dℤ`-cluster-tilting object property on `HomotopyCategory A (ComplexShape.up ℤ)`. -/
theorem isDZClusterTilting_divCohomologyProp_of_split
    {A : Type*} [Category* A] [Abelian A]
    (hsplit : ∀ K : CochainComplex A ℤ,
      ∃ L : CochainComplex A ℤ, (∀ i j : ℤ, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L))
    {d : ℕ} (hd : 1 ≤ d) :
    IsDZClusterTilting (divCohomologyProp A d) d where
  toIsClusterTilting := isClusterTilting_divCohomologyProp_of_split hsplit hd
  toIsStableUnderShiftBy := isStableUnderShiftBy_divCohomologyProp_of_split hsplit d

private lemma exists_homotopyEquiv_d_eq_zero_moduleCat_field (k : Type u) [Field k]
    (K : CochainComplex (ModuleCat.{v} k) ℤ) :
    ∃ L : CochainComplex (ModuleCat.{v} k) ℤ,
      (∀ i j : ℤ, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L) := by
  have : ∀ i : ℤ, IsSemisimpleModule k (K.X i) := fun _ ↦ IsSemisimpleRing.isSemisimpleModule
  exact PaperLib.HomologicalComplex.isSplitComplex_iff_exists_homotopyEquiv_d_eq_zero.mp
    (PaperLib.HomologicalComplex.isSplitComplex_of_isSemisimpleModule K)

/-- Over an arbitrary field `k`, `divCohomologyProp (ModuleCat.{v} k) d` is contravariantly
finite. -/
scoped instance instIsContravariantlyFiniteDivCohomologyPropModuleCat
    (k : Type u) [Field k] (d : ℕ) :
    IsContravariantlyFinite (divCohomologyProp (ModuleCat.{v} k) d) :=
  isContravariantlyFinite_divCohomologyProp_of_split
    (exists_homotopyEquiv_d_eq_zero_moduleCat_field k) d

/-- Over an arbitrary field `k`, `divCohomologyProp (ModuleCat.{v} k) d` is covariantly finite. -/
scoped instance instIsCovariantlyFiniteDivCohomologyPropModuleCat
    (k : Type u) [Field k] (d : ℕ) :
    IsCovariantlyFinite (divCohomologyProp (ModuleCat.{v} k) d) :=
  isCovariantlyFinite_divCohomologyProp_of_split
    (exists_homotopyEquiv_d_eq_zero_moduleCat_field k) d

/-- Over an arbitrary field `k`, `divCohomologyProp (ModuleCat.{v} k) d` is functorially
finite. -/
scoped instance instIsFunctoriallyFiniteDivCohomologyPropModuleCat
    (k : Type u) [Field k] (d : ℕ) :
    IsFunctoriallyFinite (divCohomologyProp (ModuleCat.{v} k) d) where

/-- Over an arbitrary field `k` and for `[NeZero d]`, `divCohomologyProp (ModuleCat.{v} k) d`
is a `d`-cluster-tilting object property on `HomotopyCategory (ModuleCat.{v} k) (.up ℤ)`. -/
scoped instance instIsClusterTiltingDivCohomologyPropModuleCat
    (k : Type u) [Field k] (d : ℕ) [NeZero d] :
    IsClusterTilting (divCohomologyProp (ModuleCat.{v} k) d) d :=
  isClusterTilting_divCohomologyProp_of_split (exists_homotopyEquiv_d_eq_zero_moduleCat_field k)
    (Nat.pos_of_ne_zero (NeZero.ne d))

/-- Over an arbitrary field `k` and for `[NeZero d]`, `divCohomologyProp (ModuleCat.{v} k) d`
is a `dℤ`-cluster-tilting object property on `HomotopyCategory (ModuleCat.{v} k) (.up ℤ)`. -/
scoped instance instIsDZClusterTiltingDivCohomologyPropModuleCat
    (k : Type u) [Field k] (d : ℕ) [NeZero d] :
    IsDZClusterTilting (divCohomologyProp (ModuleCat.{v} k) d) d :=
  isDZClusterTilting_divCohomologyProp_of_split (exists_homotopyEquiv_d_eq_zero_moduleCat_field k)
    (Nat.pos_of_ne_zero (NeZero.ne d))

/-- Over an arbitrary field `k` and for `[NeZero d]`, `divCohomologyProp (ModuleCat.{v} k) d`
is `d`-rigid on `HomotopyCategory (ModuleCat.{v} k) (.up ℤ)`. -/
scoped instance instIsHigherRigidDivCohomologyPropModuleCat
    (k : Type u) [Field k] (d : ℕ) [NeZero d] :
    IsHigherRigid (divCohomologyProp (ModuleCat.{v} k) d) d :=
  isHigherRigid_of_isClusterTilting (divCohomologyProp (ModuleCat.{v} k) d) d

private lemma not_isZero_single_field (k : Type u) [Field k] (n : ℤ) :
    ¬ IsZero ((HomotopyCategory.singleFunctor (ModuleCat.{max u v} k) n).obj
      (ModuleCat.of k (ULift.{v} k))) :=
  fun h ↦ not_subsingleton (ULift.{v} k) <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    (HomotopyCategory.isZero_singleFunctor_obj_iff n (ModuleCat.of k (ULift.{v} k))).mp h

private lemma isZero_homology_single_of_ne (k : Type u) [Field k] {i j : ℤ} (hij : i ≠ j)
    (M : ModuleCat.{max u v} k) :
    IsZero ((HomotopyCategory.homologyFunctor (ModuleCat.{max u v} k) cZ i).obj
      ((HomotopyCategory.singleFunctor (ModuleCat.{max u v} k) j).obj M)) := by
  rw [← HomotopyCategory.quotient_obj_singleFunctors_obj]
  have hiso := (HomotopyCategory.homologyFunctorFactors (ModuleCat.{max u v} k) cZ i).app
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} k) j).obj M)
  exact (HomologicalComplex.isZero_single_obj_homology cZ j M i hij).of_iso hiso

private lemma not_divCohomologyProp_single_one (k : Type u) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    ¬ divCohomologyProp (ModuleCat.{max u v} k) d
        ((HomotopyCategory.singleFunctor (ModuleCat.{max u v} k) 1).obj
          (ModuleCat.of k (ULift.{v} k))) := by
  intro h
  have h1 : IsZero ((HomotopyCategory.homologyFunctor (ModuleCat.{max u v} k) cZ 1).obj
      ((HomotopyCategory.quotient (ModuleCat.{max u v} k) cZ).obj
        ((CochainComplex.singleFunctor (ModuleCat.{max u v} k) 1).obj
          (ModuleCat.of k (ULift.{v} k))))) := by
    rw [HomotopyCategory.quotient_obj_singleFunctors_obj]
    refine h 1 fun hdvd ↦ ?_
    have hle := Int.le_of_dvd one_pos hdvd
    omega
  have hiso := (HomotopyCategory.homologyFunctorFactors (ModuleCat.{max u v} k) cZ 1).app
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} k) 1).obj (ModuleCat.of k (ULift.{v} k)))
  have hCo := h1.of_iso hiso.symm
  exact not_subsingleton (ULift.{v} k) <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    hCo.of_iso
      (HomologicalComplex.singleObjHomologySelfIso cZ 1 (ModuleCat.of k (ULift.{v} k))).symm

/-- Negative witness for `IsHigherRigid`: over any field `k` and `2 ≤ d`, on
`HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ)`, the top object property `⊤` is not
`d`-rigid. -/
theorem not_isHigherRigid_top_homotopy (k : Type u) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsHigherRigid (⊤ : ObjectProperty (HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ))) d :=
  fun h ↦ not_isZero_single_field k 0 ((isHigherRigid_top_iff_forall_isZero hd).mp h _)

/-- Negative witness for `IsClusterTilting`: over any field `k` and `2 ≤ d`, on
`HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ)`, the top object property `⊤` is not
`d`-cluster-tilting. -/
theorem not_isClusterTilting_top_homotopy (k : Type u) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsClusterTilting
      (⊤ : ObjectProperty (HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ))) d :=
  fun h ↦ not_isZero_single_field k 0 ((isClusterTilting_top_iff_forall_isZero hd).mp h _)

/-- Non-vacuity and non-tautology witness for `divCohomologyProp (ModuleCat.{max u v} k) d`: over
any field `k` and `2 ≤ d`, the degree-`0` single complex `k[0]` is a non-zero object satisfying
`divCohomologyProp`, whereas the degree-`1` single complex `k[-1]` lies outside
`divCohomologyProp`. -/
theorem exists_mem_not_isZero_and_exists_not_mem_divCohomologyProp
    (k : Type u) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    (∃ X : HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ),
        divCohomologyProp (ModuleCat.{max u v} k) d X ∧ ¬ IsZero X) ∧
      ∃ Y : HomotopyCategory (ModuleCat.{max u v} k) (.up ℤ),
        ¬ divCohomologyProp (ModuleCat.{max u v} k) d Y :=
  ⟨⟨(HomotopyCategory.singleFunctor (ModuleCat.{max u v} k) 0).obj
        (ModuleCat.of k (ULift.{v} k)),
      fun _ hn ↦ isZero_homology_single_of_ne k
        (fun h0 ↦ by rw [h0] at hn; exact hn (dvd_zero _)) _,
      not_isZero_single_field k 0⟩,
    ⟨(HomotopyCategory.singleFunctor (ModuleCat.{max u v} k) 1).obj
        (ModuleCat.of k (ULift.{v} k)),
      not_divCohomologyProp_single_one k hd⟩⟩

/-- Active `d`-cluster-tilting resolution and Grothendieck-group witness on the nontrivial
pretriangulated homotopy category `HomotopyCategory (ModuleCat.{max u v} k) (ComplexShape.up ℤ)`
over an arbitrary field `k` and `2 ≤ d`: the non-zero complex `k[-1]` lies outside
`divCohomologyProp (ModuleCat.{max u v} k) d` and admits no `0`-step resolution tower, whereas its
Keller–Reiten `(d - 1)`-step resolution tower expresses its `TriangulatedK0` class as the
alternating sum `∑ j : Fin (d - 1 + 1), (-1 : ℤ) ^ (j : ℕ) • [term j]` with every `term j` in
`divCohomologyProp` and `AddSubgroup.closure {[Q] | divCohomologyProp Q} = ⊤`. -/
theorem exists_kellerReitenTower_homotopy (k : Type u) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    let _ : NeZero d := ⟨by omega⟩
    let P := divCohomologyProp (ModuleCat.{max u v} k) d
    ∃ X : HomotopyCategory (ModuleCat.{max u v} k) (ComplexShape.up ℤ),
      ¬ IsZero X ∧ ¬ P X ∧
      IsEmpty (ResolutionTower P X 0) ∧
      (let T := kellerReitenTower P d hd X
       (∀ j : Fin (d - 1 + 1), P (T.term j)) ∧
       (TriangulatedK0.of.{max u v + 1} X :
         TriangulatedK0.{max u v + 1}
           (HomotopyCategory (ModuleCat.{max u v} k) (ComplexShape.up ℤ))) =
         ∑ j : Fin (d - 1 + 1), (-1 : ℤ) ^ (j : ℕ) •
           TriangulatedK0.of.{max u v + 1} (T.term j)) ∧
      AddSubgroup.closure
        {x : TriangulatedK0.{max u v + 1}
            (HomotopyCategory (ModuleCat.{max u v} k) (ComplexShape.up ℤ)) |
          ∃ Q, P Q ∧ TriangulatedK0.of.{max u v + 1} Q = x} = ⊤ := by
  let _ : NeZero d := ⟨by omega⟩
  let P := divCohomologyProp (ModuleCat.{max u v} k) d
  let X : HomotopyCategory (ModuleCat.{max u v} k) cZ :=
    (HomotopyCategory.singleFunctor (ModuleCat.{max u v} k) 1).obj
      (ModuleCat.of k (ULift.{v} k))
  have hempty : IsEmpty (ResolutionTower P X 0) :=
    ⟨fun T₀ ↦ not_divCohomologyProp_single_one k hd
      (Eq.ndrec (motive := P) (T₀.term_prop 0) (T₀.zero_eq.symm.trans T₀.last_eq).symm)⟩
  refine ⟨X, not_isZero_single_field k 1, not_divCohomologyProp_single_one k hd, hempty, ?_,
    triangulatedK0_closure_eq_top.{max u v + 1} P d hd⟩
  dsimp only
  set T := kellerReitenTower P d hd X
  exact ⟨T.term_prop, T.triangulatedK0_of_eq.{max u v + 1}⟩

private structure TriCycleObj where
  val : Fin 3
  deriving DecidableEq

private structure TriCycleHom (a b : TriCycleObj) where
  nz : Bool
  valid : nz = true → b.val = a.val ∨ b.val = a.val + 1

private lemma triCycleHom_ext {a b : TriCycleObj} {f g : TriCycleHom a b} (h : f.nz = g.nz) :
    f = g := by
  cases f; cases g; simp only at h; subst h; rfl

private noncomputable local instance instCategoryTriCycleObj : Category.{0} TriCycleObj where
  Hom := TriCycleHom
  id a := ⟨true, fun _ ↦ Or.inl rfl⟩
  comp {a b c} f g :=
    { nz := f.nz && g.nz && (decide (a = b) || decide (b = c))
      valid := fun h ↦ by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨hf, hg⟩, rfl | rfl⟩
        · exact g.valid hg
        · exact f.valid hf }
  id_comp f := by
    apply triCycleHom_ext
    change (true && f.nz && (decide (_ = _) || decide (_ = _))) = f.nz
    simp
  comp_id f := by
    apply triCycleHom_ext
    change (f.nz && true && (decide (_ = _) || decide (_ = _))) = f.nz
    simp
  assoc {a b c d} f g h := by
    apply triCycleHom_ext
    change ((f.nz && g.nz && (decide (a = b) || decide (b = c))) && h.nz &&
        (decide (a = c) || decide (c = d))) =
      (f.nz && (g.nz && h.nz && (decide (b = c) || decide (c = d))) &&
        (decide (a = b) || decide (b = d)))
    cases hf : f.nz <;> cases hg : g.nz <;> cases hh : h.nz <;>
      simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true]
    · by_cases hab : a = b
      · subst hab; simp
      · by_cases hbc : b = c
        · subst hbc; simp [hab]
        · by_cases hcd : c = d
          · subst hcd; simp [hab, hbc]
          · simp [hab, hbc, hcd]

private noncomputable local instance instHasZeroMorphismsTriCycleObj :
    HasZeroMorphisms TriCycleObj where
  zero _ _ := ⟨false, fun h ↦ absurd h Bool.false_ne_true⟩
  comp_zero := fun {a b} f c ↦ by
    apply triCycleHom_ext
    change (f.nz && false && (decide (a = b) || decide (b = c))) = false
    simp
  zero_comp := fun a {b c} f ↦ by
    apply triCycleHom_ext
    change (false && f.nz && (decide (a = b) || decide (b = c))) = false
    simp

private lemma triCycleHom_zero_nz (a b : TriCycleObj) : (0 : a ⟶ b).nz = false := rfl

private lemma triCycleHom_comp_nz {a b c : TriCycleObj} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).nz = (f.nz && g.nz && (decide (a = b) || decide (b = c))) := rfl

private lemma triCycleHom_eqToHom_nz {a b : TriCycleObj} (h : a = b) :
    (eqToHom h : a ⟶ b).nz = true := by
  subst h; rfl

private def triCycleShiftVal (n : ℤ) : Fin 3 :=
  ⟨(n % 3).toNat, by omega⟩

private lemma triCycleShiftVal_zero : triCycleShiftVal 0 = 0 := rfl

private lemma triCycleShiftVal_add (n m : ℤ) :
    triCycleShiftVal (n + m) = triCycleShiftVal n + triCycleShiftVal m := by
  ext
  simp only [triCycleShiftVal, Fin.val_add]
  have hmod : (n + m) % 3 = (n % 3 + m % 3) % 3 := Int.add_emod n m 3
  omega

private def triCycleShiftObj (n : ℤ) (a : TriCycleObj) : TriCycleObj :=
  ⟨a.val - triCycleShiftVal n⟩

private lemma triCycleShiftObj_zero (a : TriCycleObj) : triCycleShiftObj 0 a = a := by
  cases a; simp [triCycleShiftObj, triCycleShiftVal_zero]

private lemma triCycleShiftObj_add (n m : ℤ) (a : TriCycleObj) :
    triCycleShiftObj (n + m) a = triCycleShiftObj m (triCycleShiftObj n a) := by
  cases a; simp [triCycleShiftObj, triCycleShiftVal_add, sub_sub]

private lemma triCycleShiftObj_inj (n : ℤ) {a b : TriCycleObj} :
    triCycleShiftObj n a = triCycleShiftObj n b ↔ a = b := by
  cases a; cases b; simp only [triCycleShiftObj, TriCycleObj.mk.injEq, sub_left_inj]

private lemma triCycleHom_eqToIso_hom_nz {a b : TriCycleObj} (h : a = b) :
    (eqToIso h).hom.nz = true := by subst h; rfl

private lemma triCycleHom_eqToIso_inv_nz {a b : TriCycleObj} (h : a = b) :
    (eqToIso h).inv.nz = true := by subst h; rfl

private noncomputable def triCycleShiftFunctor (n : ℤ) : TriCycleObj ⥤ TriCycleObj where
  obj := triCycleShiftObj n
  map {a b} f := ⟨f.nz, fun h ↦ by
    rcases f.valid h with h1 | h2
    · left; simp [triCycleShiftObj, h1]
    · right; simp [triCycleShiftObj, h2]; abel⟩
  map_id _ := by apply triCycleHom_ext; rfl
  map_comp {a b c} f g := by
    apply triCycleHom_ext; simp [triCycleHom_comp_nz, triCycleShiftObj_inj]

private noncomputable local instance instHasShiftTriCycleObj : HasShift TriCycleObj ℤ :=
  hasShiftMk TriCycleObj ℤ
    { F := triCycleShiftFunctor
      zero := NatIso.ofComponents (fun a ↦ eqToIso (triCycleShiftObj_zero a))
        (fun {a b} f ↦ by
          apply triCycleHom_ext
          simp [triCycleHom_comp_nz, triCycleShiftFunctor, triCycleHom_eqToHom_nz,
            triCycleShiftObj_zero])
      add := fun n m ↦ NatIso.ofComponents (fun a ↦ eqToIso (triCycleShiftObj_add n m a))
        (fun {a b} f ↦ by
          apply triCycleHom_ext
          simp [triCycleHom_comp_nz, triCycleShiftFunctor, triCycleHom_eqToHom_nz,
            triCycleShiftObj_add])
      assoc_hom_app := fun m₁ m₂ m₃ a ↦ by
        apply triCycleHom_ext
        simp only [NatIso.ofComponents_hom_app, Functor.comp_obj, triCycleShiftFunctor,
          triCycleHom_comp_nz, triCycleHom_eqToIso_hom_nz, triCycleShiftObj_add, add_assoc,
          decide_true, Bool.or_self, Bool.and_true]
        exact (triCycleHom_eqToHom_nz _).symm
      zero_add_hom_app := fun n a ↦ by
        apply triCycleHom_ext
        simp only [NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Functor.id_obj,
          Functor.comp_obj, triCycleShiftFunctor, triCycleHom_comp_nz,
          triCycleHom_eqToIso_hom_nz, triCycleHom_eqToIso_inv_nz, triCycleShiftObj_zero,
          zero_add, decide_true, Bool.or_self, Bool.and_true]
        exact (triCycleHom_eqToHom_nz _).symm
      add_zero_hom_app := fun n a ↦ by
        apply triCycleHom_ext
        simp only [NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Functor.id_obj,
          Functor.comp_obj, triCycleShiftFunctor, triCycleHom_comp_nz,
          triCycleHom_eqToIso_hom_nz, triCycleHom_eqToIso_inv_nz, triCycleShiftObj_zero,
          add_zero, decide_true, Bool.or_self, Bool.and_true]
        exact (triCycleHom_eqToHom_nz _).symm }

private lemma triCycle_cases (X : TriCycleObj) : X = ⟨0⟩ ∨ X = ⟨1⟩ ∨ X = ⟨2⟩ := by
  rcases X with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- Separation witness between `IsClusterTilting` and `IsDZClusterTilting`: there exists a category
`C` with zero morphisms and a `ℤ`-shift and a `2`-cluster-tilting object property `P` on `C`
which is not `2ℤ`-cluster-tilting (specifically, `P` is not invariant under `(-)[2]`). -/
theorem exists_isClusterTilting_not_isDZClusterTilting :
    ∃ (C : Type) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (_ : HasShift C ℤ)
      (P : ObjectProperty C), IsClusterTilting P 2 ∧ ¬ IsDZClusterTilting P 2 := by
  let P : ObjectProperty TriCycleObj := fun a ↦ a.val = 0
  have hs0 : ((⟨0⟩ : TriCycleObj)⟦((1 : ℕ) : ℤ)⟧) = ⟨2⟩ := by
    apply congrArg TriCycleObj.mk; apply Fin.ext; rfl
  have hs1 : ((⟨1⟩ : TriCycleObj)⟦((1 : ℕ) : ℤ)⟧) = ⟨0⟩ := by
    apply congrArg TriCycleObj.mk; apply Fin.ext; rfl
  have hs2 : ((⟨2⟩ : TriCycleObj)⟦((1 : ℕ) : ℤ)⟧) = ⟨1⟩ := by
    apply congrArg TriCycleObj.mk; apply Fin.ext; rfl
  refine ⟨TriCycleObj, inferInstance, inferInstance, inferInstance, P, ?_, ?_⟩
  · refine
      { exists_rightApproximation := fun X ↦ by
          rcases triCycle_cases X with rfl | rfl | rfl
          · refine ⟨⟨0⟩, 𝟙 (⟨0⟩ : TriCycleObj), rfl, fun {A'} hA' g ↦ ?_⟩
            obtain rfl : A' = ⟨0⟩ := by cases A'; simpa [P] using hA'
            refine ⟨g, ?_⟩; simp
          · refine ⟨⟨0⟩, ⟨true, fun _ ↦ Or.inr rfl⟩, rfl, fun {A'} hA' g ↦ ?_⟩
            obtain rfl : A' = ⟨0⟩ := by cases A'; simpa [P] using hA'
            exact ⟨⟨g.nz, fun _ ↦ Or.inl rfl⟩, triCycleHom_ext (by simp [triCycleHom_comp_nz])⟩
          · refine ⟨⟨0⟩, 0, rfl, fun {A'} hA' g ↦ ?_⟩
            obtain rfl : A' = ⟨0⟩ := by cases A'; simpa [P] using hA'
            refine ⟨0, triCycleHom_ext ?_⟩
            have hgf : g.nz = false := by
              by_contra h
              have hv := g.valid (Bool.eq_true_of_not_eq_false h)
              revert hv; decide
            simp [triCycleHom_zero_nz, hgf]
        exists_leftApproximation := fun X ↦ by
          rcases triCycle_cases X with rfl | rfl | rfl
          · refine ⟨⟨0⟩, 𝟙 (⟨0⟩ : TriCycleObj), rfl, fun {B'} hB' g ↦ ?_⟩
            obtain rfl : B' = ⟨0⟩ := by cases B'; simpa [P] using hB'
            refine ⟨g, ?_⟩; simp
          · refine ⟨⟨0⟩, 0, rfl, fun {B'} hB' g ↦ ?_⟩
            obtain rfl : B' = ⟨0⟩ := by cases B'; simpa [P] using hB'
            refine ⟨0, triCycleHom_ext ?_⟩
            have hgf : g.nz = false := by
              by_contra h
              have hv := g.valid (Bool.eq_true_of_not_eq_false h)
              revert hv; decide
            simp [triCycleHom_zero_nz, hgf]
          · refine ⟨⟨0⟩, ⟨true, fun _ ↦ Or.inr rfl⟩, rfl, fun {B'} hB' g ↦ ?_⟩
            obtain rfl : B' = ⟨0⟩ := by cases B'; simpa [P] using hB'
            exact ⟨⟨g.nz, fun _ ↦ Or.inl rfl⟩, triCycleHom_ext (by simp [triCycleHom_comp_nz])⟩
        mem_iff_hom_shift_eq_zero := fun X ↦ by
          rcases triCycle_cases X with rfl | rfl | rfl
          · refine ⟨fun _ Q hQ i hi₁ hi₂ f ↦ ?_, fun _ ↦ rfl⟩
            obtain rfl : i = 1 := by omega
            obtain rfl : Q = ⟨0⟩ := by cases Q; simpa [P] using hQ
            apply triCycleHom_ext
            by_contra hfn
            have hv := f.valid (Bool.eq_true_of_not_eq_false hfn)
            rw [hs0] at hv; revert hv; decide
          · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ ?_⟩
            have hbad := h (Q := ⟨0⟩) rfl 1 (le_refl 1) (by omega)
              ⟨true, fun _ ↦ by rw [hs0]; exact Or.inr rfl⟩
            exact absurd (congrArg TriCycleHom.nz hbad) (by simp [triCycleHom_zero_nz])
          · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ ?_⟩
            have hbad := h (Q := ⟨0⟩) rfl 1 (le_refl 1) (by omega)
              ⟨true, fun _ ↦ by rw [hs0]; exact Or.inl rfl⟩
            exact absurd (congrArg TriCycleHom.nz hbad) (by simp [triCycleHom_zero_nz])
        mem_iff_shift_hom_eq_zero := fun X ↦ by
          rcases triCycle_cases X with rfl | rfl | rfl
          · refine ⟨fun _ Q hQ i hi₁ hi₂ f ↦ ?_, fun _ ↦ rfl⟩
            obtain rfl : i = 1 := by omega
            obtain rfl : Q = ⟨0⟩ := by cases Q; simpa [P] using hQ
            apply triCycleHom_ext
            by_contra hfn
            have hv := f.valid (Bool.eq_true_of_not_eq_false hfn)
            rw [hs0] at hv; revert hv; decide
          · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ ?_⟩
            have hbad := h (Q := ⟨0⟩) rfl 1 (le_refl 1) (by omega)
              ⟨true, fun _ ↦ by rw [hs1]; exact Or.inl rfl⟩
            exact absurd (congrArg TriCycleHom.nz hbad) (by simp [triCycleHom_zero_nz])
          · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ ?_⟩
            have hbad := h (Q := ⟨0⟩) rfl 1 (le_refl 1) (by omega)
              ⟨true, fun _ ↦ by rw [hs2]; exact Or.inr rfl⟩
            exact absurd (congrArg TriCycleHom.nz hbad) (by simp [triCycleHom_zero_nz]) }
  · intro hdz
    have hshift : P ((⟨0⟩ : TriCycleObj)⟦(2 : ℤ)⟧) :=
      hdz.toIsStableUnderShiftBy.le_shift ⟨0⟩ rfl
    have hval : triCycleShiftVal (2 : ℤ) = 2 := by apply Fin.ext; rfl
    change ((0 : Fin 3) - triCycleShiftVal (2 : ℤ)) = 0 at hshift
    rw [hval] at hshift
    exact absurd hshift (by decide)

end Witnesses

end PaperLib.CategoryTheory.ObjectProperty
