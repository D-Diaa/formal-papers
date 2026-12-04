/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Condensed.Light.Functors

import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.Condensed.Light.Small
import Mathlib.Topology.Category.LightProfinite.AsLimit
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Light Profinite Towers, Cantor Surjections, and Cartesian-Closed Internal Hom

This module develops three interconnected foundational ingredients for light condensed sets and
metrizable topology, proved unconditionally under standard Lean axioms:

1. **Sequential inverse towers of finite discrete sets**: packaging a countable inverse system of
   finite discrete types with its compact, Hausdorff, totally disconnected, second-countable, and
   metrizable inverse limit, presenting every `LightProfinite` object as a limit of a surjective
   tower, deducing metrizability of every light profinite space, and proving projection
   surjectivity.
2. **Cantor surjections onto light profinite and compact metrizable spaces**: constructing a
   continuous quotient map from the Cantor space `ℕ → Bool` onto every nonempty light profinite
   space via fiberwise surjections, pairing binary expansion onto `[0, 1]` with the Hilbert cube
   map, and deriving the Hausdorff–Alexandroff quotient theorem for nonempty compact metrizable
   spaces.
3. **Cartesian-closed internal Hom on `LightCondSet` and Yoneda recovery on metrizable spaces**:
   transporting the monoidal closed structure from sheaves on a small model of `LightProfinite`
   without declaring orphan global instances, establishing the product–Hom adjunction and
   `S`-section formula, and identifying sections between metrizable spaces with `C(X × S, Y)`.

## Main definitions

* `PaperLib.Condensed.StoneanLightKakutani.LightProfiniteTower`: sequential inverse system of
  finite types.
* `PaperLib.Condensed.StoneanLightKakutani.LightProfiniteTower.Limit`,
  `PaperLib.Condensed.StoneanLightKakutani.LightProfiniteTower.toLightProfinite`,
  `PaperLib.Condensed.StoneanLightKakutani.LightProfiniteTower.proj`: inverse limit space, light
  profinite object, and stage projections.
* `PaperLib.Condensed.StoneanLightKakutani.LightProfiniteTower.ofLightProfinite`,
  `PaperLib.Condensed.StoneanLightKakutani.LightProfiniteTower.ofLightProfiniteIso`: canonical
  surjective tower of a light profinite space and isomorphism with its inverse limit.
* `PaperLib.Condensed.StoneanLightKakutani.cantorTower`,
  `PaperLib.Condensed.StoneanLightKakutani.cantorTowerLimitHomeomorph`,
  `PaperLib.Condensed.StoneanLightKakutani.emptyTower`: canonical Cantor tower and empty tower
  examples.
* `PaperLib.Condensed.StoneanLightKakutani.binaryExpansion`,
  `PaperLib.Condensed.StoneanLightKakutani.cantorToHilbertCube`: continuous binary expansion map
  onto `[0, 1]` and coordinatewise product map onto the Hilbert cube `[0, 1]^ℕ`.
* `PaperLib.Condensed.StoneanLightKakutani.lightCondInternalHomFunctor`,
  `PaperLib.Condensed.StoneanLightKakutani.lightCondInternalHom`,
  `PaperLib.Condensed.LightCondensed.lightCondensedCartesianClosedAdjunction`,
  `PaperLib.Condensed.StoneanLightKakutani.lightCondInternalHomSectionsEquiv`: cartesian-closed
  internal Hom on `LightCondSet`, its product–Hom adjunction, and `S`-section representation.
* `PaperLib.Condensed.StoneanLightKakutani.metrizableYonedaHomEquiv`,
  `PaperLib.Condensed.StoneanLightKakutani.lightCondInternalHomMetrizableSectionsEquiv`,
  `PaperLib.Condensed.StoneanLightKakutani.lightCondInternalHomMetrizablePUnitEquiv`: Yoneda
  recovery and internal Hom sections between metrizable topological spaces.

## Main results

* `LightProfiniteTower.surjective_proj_of_surjective_transition`,
  `LightProfiniteTower.nonempty_limit_of_surjective_transition`:
  surjectivity of stage projections and nonemptiness under surjective transition maps.
* `PaperLib.Condensed.StoneanLightKakutani.lightProfinite_metrizable`: every light profinite space
  is metrizable.
* `PaperLib.Condensed.StoneanLightKakutani.cantorSpace_surjects_lightProfinite`: every nonempty
  light profinite space is a continuous quotient of `ℕ → Bool`.
* `PaperLib.Condensed.StoneanLightKakutani.binaryExpansion_surjective`,
  `PaperLib.Condensed.StoneanLightKakutani.cantorToHilbertCube_surjective`: surjectivity of the
  binary expansion and Hilbert cube maps.
* `PaperLib.Condensed.StoneanLightKakutani.cantorSpace_surjects_compactMetrizable`,
  `PaperLib.Condensed.StoneanLightKakutani.cantorSpace_surjects_unitInterval`,
  `PaperLib.Condensed.StoneanLightKakutani.not_exists_continuous_surjection_cantor_nat`:
  Hausdorff–Alexandroff Cantor quotient theorem onto nonempty compact metrizable spaces, `[0, 1]`
  witness, and sharpness counterexample showing compactness cannot be dropped.

## References

* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019),
  Lectures I–II, https://www.math.uni-bonn.de/people/scholze/Condensed.pdf.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Heldermann Verlag, Berlin,
  Ch. 2, Ch. 4, ISBN 3-88538-006-4, MR1039321.
* [S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*][MM92] (1992), Springer,
  Ch. I, Ch. III.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications,
  Ch. 6, ISBN 048680903X, Zbl 1348.18001.

## Tags

light profinite, inverse tower, Cantor space, Hausdorff–Alexandroff, light condensed set,
internal hom
-/

public section

universe u

open CategoryTheory Limits Topology TopologicalSpace

namespace PaperLib.Condensed.StoneanLightKakutani

/-!
## Section 1: Sequential Inverse Towers of Finite Discrete Sets
-/

/-- A sequential inverse system of finite discrete sets indexed by `ℕ`, with transition maps
`level (n + 1) → level n`. -/
structure LightProfiniteTower : Type (u + 1) where
  /-- The finite type at stage `n`. -/
  level : ℕ → Type u
  /-- Each stage is finite. -/
  [fintypeLevel : ∀ n, Fintype (level n)]
  /-- The transition map from stage `n + 1` to stage `n`. -/
  transition : ∀ n, level (n + 1) → level n

attribute [instance] LightProfiniteTower.fintypeLevel

namespace LightProfiniteTower

/-- The subtype of compatible threads in the product `∀ n, T.level n`. -/
@[expose] def limitType (T : LightProfiniteTower.{u}) : Type u :=
  { x : ∀ n, T.level n // ∀ n, T.transition n (x (n + 1)) = x n }

/-- The unapplied defining equation of `LightProfiniteTower.limitType`. -/
theorem limitType_def (T : LightProfiniteTower.{u}) :
    T.limitType = { x : ∀ n, T.level n // ∀ n, T.transition n (x (n + 1)) = x n } :=
  rfl

/-- The inverse limit of a sequential finite tower `T`, wrapped as a dedicated structure so that
its canonical topological instances are non-orphan. -/
@[ext]
structure Limit (T : LightProfiniteTower.{u}) : Type u where
  /-- The coordinate of a limit point at each stage `n`. -/
  coord : ∀ n, T.level n
  /-- Compatibility of coordinates with the transition maps. -/
  compat : ∀ n, T.transition n (coord (n + 1)) = coord n

/-- Extensionality equivalence for `LightProfiniteTower.Limit`. -/
theorem limit_ext_iff {T : LightProfiniteTower.{u}} {x y : T.Limit} :
    x = y ↔ ∀ n, x.coord n = y.coord n :=
  ⟨fun h n ↦ congrArg (fun z ↦ z.coord n) h, fun h ↦ Limit.ext (funext h)⟩

/-- The canonical equivalence between `T.Limit` and the subtype `T.limitType`. -/
@[expose] def limitEquivLimitType (T : LightProfiniteTower.{u}) : T.Limit ≃ T.limitType where
  toFun x := ⟨x.coord, x.compat⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem limitEquivLimitType_apply_val (T : LightProfiniteTower.{u}) (x : T.Limit) :
    (T.limitEquivLimitType x).1 = x.coord :=
  rfl

@[simp]
theorem limitEquivLimitType_symm_coord (T : LightProfiniteTower.{u}) (y : T.limitType) :
    (T.limitEquivLimitType.symm y).coord = y.1 :=
  rfl

/-- The canonical inverse-limit topology on `T.Limit`, induced by `Limit.coord` into the product
of the discrete spaces `T.level n`. -/
instance Limit.instTopologicalSpace (T : LightProfiniteTower.{u}) :
    TopologicalSpace T.Limit :=
  TopologicalSpace.induced Limit.coord (@Pi.topologicalSpace ℕ T.level (fun _ ↦ ⊥))

private theorem Limit.isInducing_coord (T : LightProfiniteTower.{u}) :
    @IsInducing T.Limit (∀ n, T.level n) _ (@Pi.topologicalSpace ℕ T.level (fun _ ↦ ⊥))
      Limit.coord :=
  @IsInducing.mk T.Limit (∀ n, T.level n) _ (@Pi.topologicalSpace ℕ T.level (fun _ ↦ ⊥))
    Limit.coord rfl

private theorem Limit.injective_coord (T : LightProfiniteTower.{u}) :
    Function.Injective (Limit.coord (T := T)) :=
  fun _ _ h ↦ Limit.ext h

private theorem Limit.isEmbedding_coord (T : LightProfiniteTower.{u}) :
    @IsEmbedding T.Limit (∀ n, T.level n) _ (@Pi.topologicalSpace ℕ T.level (fun _ ↦ ⊥))
      Limit.coord :=
  @IsEmbedding.mk T.Limit (∀ n, T.level n) _ (@Pi.topologicalSpace ℕ T.level (fun _ ↦ ⊥))
    Limit.coord (Limit.isInducing_coord T) (Limit.injective_coord T)

private theorem Limit.range_coord (T : LightProfiniteTower.{u}) :
    Set.range (Limit.coord (T := T)) =
      ⋂ n : ℕ, { x : ∀ k, T.level k | T.transition n (x (n + 1)) = x n } := by
  ext x
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl⟩ n
    exact y.compat n
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem Limit.isClosed_range_coord (T : LightProfiniteTower.{u}) :
    @IsClosed (∀ n, T.level n) (@Pi.topologicalSpace ℕ T.level (fun _ ↦ ⊥))
      (Set.range (Limit.coord (T := T))) := by
  let _ : ∀ n, TopologicalSpace (T.level n) := fun _ ↦ ⊥
  have _ : ∀ n, DiscreteTopology (T.level n) := fun _ ↦ ⟨rfl⟩
  rw [Limit.range_coord T]
  refine isClosed_iInter fun n ↦ ?_
  have h1 : Continuous (fun x : ∀ k, T.level k ↦ T.transition n (x (n + 1))) :=
    continuous_of_discreteTopology.comp (continuous_apply (n + 1))
  have h2 : Continuous (fun x : ∀ k, T.level k ↦ x n) := continuous_apply n
  exact isClosed_eq h1 h2

private theorem Limit.isClosedEmbedding_coord (T : LightProfiniteTower.{u}) :
    @IsClosedEmbedding T.Limit (∀ n, T.level n) _ (@Pi.topologicalSpace ℕ T.level (fun _ ↦ ⊥))
      Limit.coord :=
  @IsClosedEmbedding.mk T.Limit (∀ n, T.level n) _ (@Pi.topologicalSpace ℕ T.level (fun _ ↦ ⊥))
    Limit.coord (Limit.isEmbedding_coord T) (Limit.isClosed_range_coord T)

instance Limit.instCompactSpace (T : LightProfiniteTower.{u}) : CompactSpace T.Limit := by
  let _ : ∀ n, TopologicalSpace (T.level n) := fun _ ↦ ⊥
  have _ : ∀ n, DiscreteTopology (T.level n) := fun _ ↦ ⟨rfl⟩
  have hc : IsClosedEmbedding (Limit.coord (T := T)) := Limit.isClosedEmbedding_coord T
  rw [← isCompact_univ_iff, hc.isCompact_iff]
  simpa only [Set.image_univ] using hc.isClosed_range.isCompact

instance Limit.instT2Space (T : LightProfiniteTower.{u}) : T2Space T.Limit := by
  let _ : ∀ n, TopologicalSpace (T.level n) := fun _ ↦ ⊥
  have _ : ∀ n, DiscreteTopology (T.level n) := fun _ ↦ ⟨rfl⟩
  exact (Limit.isEmbedding_coord T).t2Space

instance Limit.instTotallyDisconnectedSpace (T : LightProfiniteTower.{u}) :
    TotallyDisconnectedSpace T.Limit := by
  let _ : ∀ n, TopologicalSpace (T.level n) := fun _ ↦ ⊥
  have _ : ∀ n, DiscreteTopology (T.level n) := fun _ ↦ ⟨rfl⟩
  have he : IsEmbedding (Limit.coord (T := T)) := Limit.isEmbedding_coord T
  refine ⟨fun s _ hs x hx y hy ↦ he.injective <|
    TotallyDisconnectedSpace.isTotallyDisconnected_univ (Limit.coord '' s)
      (Set.subset_univ _) (hs.image _ he.continuous.continuousOn)
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩⟩

instance Limit.instSecondCountableTopology (T : LightProfiniteTower.{u}) :
    SecondCountableTopology T.Limit := by
  let _ : ∀ n, TopologicalSpace (T.level n) := fun _ ↦ ⊥
  have _ : ∀ n, DiscreteTopology (T.level n) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ n, SecondCountableTopology (T.level n) := fun _ ↦ inferInstance
  exact (Limit.isInducing_coord T).secondCountableTopology

instance Limit.instMetrizableSpace (T : LightProfiniteTower.{u}) :
    MetrizableSpace T.Limit :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable T.Limit

/-- View the inverse limit of a sequential finite tower as an object of `LightProfinite`. -/
@[expose] def toLightProfinite (T : LightProfiniteTower.{u}) : LightProfinite.{u} :=
  LightProfinite.of T.Limit

/-- The projection from the inverse limit `T.Limit` to stage `n`. -/
@[expose] def proj (T : LightProfiniteTower.{u}) (n : ℕ) : T.Limit → T.level n :=
  fun x ↦ x.coord n

/-- Unapplied defining equation of `LightProfiniteTower.proj`. -/
theorem proj_def (T : LightProfiniteTower.{u}) (n : ℕ) :
    T.proj n = fun x ↦ x.coord n :=
  rfl

@[simp]
theorem proj_apply (T : LightProfiniteTower.{u}) (n : ℕ) (x : T.Limit) :
    T.proj n x = x.coord n :=
  rfl

/-- Every stage projection `T.Limit → T.level n` is continuous for the discrete topology on
`T.level n`. -/
theorem continuous_proj (T : LightProfiniteTower.{u}) (n : ℕ) :
    @Continuous T.Limit (T.level n) _ ⊥ (T.proj n) := by
  let _ : ∀ k, TopologicalSpace (T.level k) := fun _ ↦ ⊥
  exact (continuous_apply n).comp (Limit.isInducing_coord T).continuous

/-- Transition maps commute with the stage projections on `T.Limit`. -/
theorem transition_comp_proj (T : LightProfiniteTower.{u}) (n : ℕ) (x : T.Limit) :
    T.transition n (T.proj (n + 1) x) = T.proj n x :=
  x.compat n

/-- Helper for composing consecutive transition maps from stage `m` down to stage `n ≤ m`. -/
private def iterTransition (T : LightProfiniteTower.{u}) :
    ∀ {n m : ℕ}, n ≤ m → T.level m → T.level n
  | n, m, h, x =>
    if hEq : n = m then
      hEq ▸ x
    else
      match m, h, hEq, x with
      | 0, h, hEq, _ => absurd (Nat.le_zero.mp h) hEq
      | k + 1, h, hEq, x =>
        iterTransition T (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)) (T.transition k x)

private theorem iterTransition_refl (T : LightProfiniteTower.{u}) (n : ℕ) (x : T.level n) :
    iterTransition T (le_refl n) x = x := by
  rw [iterTransition]
  simp

private theorem iterTransition_succ (T : LightProfiniteTower.{u}) {n k : ℕ} (h : n ≤ k)
    (x : T.level (k + 1)) :
    iterTransition T (Nat.le_succ_of_le h) x = iterTransition T h (T.transition k x) := by
  rw [iterTransition]
  have hne : n ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [hne]

private theorem transition_iterTransition (T : LightProfiniteTower.{u}) {k m : ℕ}
    (hk : k + 1 ≤ m) (a : T.level m) :
    T.transition k (iterTransition T hk a) = iterTransition T (Nat.le_of_succ_le hk) a := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases hkr : k + 1 ≤ r
    · rw [iterTransition_succ T hkr, iterTransition_succ T (Nat.le_of_succ_le hkr)]
      exact ih hkr (T.transition r a)
    · have hEq : k = r := by omega
      subst hEq
      rw [iterTransition_refl, iterTransition_succ T (le_refl k), iterTransition_refl]

/-- Helper lifting an element `a : T.level n` upward to any stage `k ≥ n` when transitions are
surjective. -/
private noncomputable def liftUpTo (T : LightProfiniteTower.{u})
    (h : ∀ k, Function.Surjective (T.transition k)) {n : ℕ} (a : T.level n) :
    ∀ (k : ℕ), n ≤ k → T.level k
  | k, hk =>
    if hEq : n = k then
      hEq ▸ a
    else
      match k, hk, hEq with
      | 0, hk, hEq => absurd (Nat.le_zero.mp hk) hEq
      | m + 1, hk, hEq =>
        (h m (liftUpTo T h a m (Nat.le_of_lt_succ (lt_of_le_of_ne hk hEq)))).choose

private theorem liftUpTo_refl (T : LightProfiniteTower.{u})
    (h : ∀ k, Function.Surjective (T.transition k)) {n : ℕ} (a : T.level n) :
    liftUpTo T h a n (le_refl n) = a := by
  rw [liftUpTo]
  simp

private theorem transition_liftUpTo_succ (T : LightProfiniteTower.{u})
    (h : ∀ k, Function.Surjective (T.transition k)) {n m : ℕ} (hm : n ≤ m) (a : T.level n) :
    T.transition m (liftUpTo T h a (m + 1) (Nat.le_succ_of_le hm)) =
      liftUpTo T h a m hm := by
  rw [liftUpTo]
  have hne : n ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hm)
  simp only [hne, ↓reduceDIte]
  exact (h m (liftUpTo T h a m hm)).choose_spec

/-- If every transition map in `T` is surjective, then every stage projection
`T.Limit → T.level n` is surjective. -/
theorem surjective_proj_of_surjective_transition (T : LightProfiniteTower.{u})
    (h : ∀ k, Function.Surjective (T.transition k)) (n : ℕ) :
    Function.Surjective (T.proj n) := by
  intro a
  let coord : ∀ k, T.level k := fun k ↦
    if hk : k ≤ n then
      iterTransition T hk a
    else
      liftUpTo T h a k (Nat.le_of_not_ge hk)
  have hcoord_le : ∀ {k : ℕ} (hk : k ≤ n), coord k = iterTransition T hk a := fun hk ↦ by
    simp [coord, hk]
  have hcoord_ge : ∀ {k : ℕ} (hk : n ≤ k), coord k = liftUpTo T h a k hk := by
    intro k hk
    by_cases hkn : k ≤ n
    · have heq : k = n := le_antisymm hkn hk
      subst heq
      simp [coord, iterTransition_refl, liftUpTo_refl]
    · simp [coord, hkn]
  have hcompat : ∀ k, T.transition k (coord (k + 1)) = coord k := by
    intro k
    by_cases hk : k + 1 ≤ n
    · rw [hcoord_le hk, hcoord_le (Nat.le_of_succ_le hk)]
      exact transition_iterTransition T hk a
    · have hge : n ≤ k := by omega
      rw [hcoord_ge (Nat.le_succ_of_le hge), hcoord_ge hge]
      exact transition_liftUpTo_succ T h hge a
  refine ⟨⟨coord, hcompat⟩, ?_⟩
  simp [proj, coord, iterTransition_refl]

/-- If every transition map is surjective and stage `0` is nonempty, then `T.Limit` is nonempty. -/
theorem nonempty_limit_of_surjective_transition (T : LightProfiniteTower.{u})
    (h : ∀ k, Function.Surjective (T.transition k)) (h0 : Nonempty (T.level 0)) :
    Nonempty T.Limit := by
  obtain ⟨a⟩ := h0
  obtain ⟨x, _⟩ := T.surjective_proj_of_surjective_transition h 0 a
  exact ⟨x⟩

/-- The sequential finite tower associated to a light profinite space `S` via `S.component` and
`S.transitionMap`. -/
noncomputable def ofLightProfinite (S : LightProfinite.{u}) : LightProfiniteTower.{u} where
  level n := S.component n
  fintypeLevel n :=
    have _ : Finite (S.component n) :=
      inferInstanceAs (Finite (FintypeCat.toLightProfinite.obj (S.fintypeDiagram.obj ⟨n⟩)))
    Fintype.ofFinite (S.component n)
  transition n := S.transitionMap n

/-- All transition maps of `ofLightProfinite S` are surjective. -/
theorem ofLightProfinite_surjective_transition (S : LightProfinite.{u}) (n : ℕ) :
    Function.Surjective ((ofLightProfinite S).transition n) :=
  S.surjective_transitionMap n

private theorem component_discreteTopology (S : LightProfinite.{u}) (n : ℕ) :
    DiscreteTopology (S.component n) := by
  have _ : Finite (S.component n) :=
    inferInstanceAs (Finite (FintypeCat.toLightProfinite.obj (S.fintypeDiagram.obj ⟨n⟩)))
  exact Finite.instDiscreteTopology

private theorem continuous_to_component {Z : Type*} [TopologicalSpace Z]
    (S : LightProfinite.{u}) (n : ℕ) {f : Z → S.component n}
    (hf : @Continuous Z (S.component n) _ ⊥ f) : Continuous f := by
  have hbot : (inferInstance : TopologicalSpace (S.component n)) = ⊥ :=
    (component_discreteTopology S n).eq_bot
  convert hf

private theorem continuous_bot_of_component {Z : Type*} [TopologicalSpace Z]
    (S : LightProfinite.{u}) (n : ℕ) {f : Z → S.component n}
    (hf : Continuous f) : @Continuous Z (S.component n) _ ⊥ f := by
  have hbot : (inferInstance : TopologicalSpace (S.component n)) = ⊥ :=
    (component_discreteTopology S n).eq_bot
  convert hf
  exact hbot.symm

private theorem ofLightProfinite_compat_le (S : LightProfinite.{u})
    (x : (ofLightProfinite S).Limit) {n m : ℕ} (h : n ≤ m) :
    S.transitionMapLE h (x.coord m) = x.coord n := by
  induction m, h using Nat.le_induction with
  | base =>
    change (S.diagram.map (𝟙 (Opposite.op n))) (x.coord n) = x.coord n
    rw [S.diagram.map_id]
    rfl
  | succ k hk ih =>
    have hcomp : S.transitionMapLE (Nat.le_succ_of_le hk) =
        S.transitionMap k ≫ S.transitionMapLE hk := by
      simp only [LightProfinite.transitionMapLE, LightProfinite.transitionMap, ← S.diagram.map_comp]
      rfl
    rw [hcomp]
    exact (congrArg (S.transitionMapLE hk) (x.compat k)).trans ih

/-- The cone over `S.diagram` with cone point `(ofLightProfinite S).toLightProfinite`. -/
private noncomputable def ofLightProfiniteCone (S : LightProfinite.{u}) :
    Cone S.diagram where
  pt := (ofLightProfinite S).toLightProfinite
  π :=
    { app := fun n ↦
        let f : C((ofLightProfinite S).toLightProfinite, S.component n.unop) :=
          ⟨(ofLightProfinite S).proj n.unop,
            continuous_to_component S n.unop ((ofLightProfinite S).continuous_proj n.unop)⟩
        (ConcreteCategory.ofHom f : (ofLightProfinite S).toLightProfinite ⟶ S.component n.unop)
      naturality := fun m n f ↦ by
        ext x
        have hle : n.unop ≤ m.unop := leOfHom f.unop
        have hf : f = (homOfLE hle).op := Subsingleton.elim _ _
        rw [hf]
        exact (ofLightProfinite_compat_le S x hle).symm }

/-- Proof that `ofLightProfiniteCone S` is a limit cone for `S.diagram`. -/
private noncomputable def ofLightProfiniteIsLimit (S : LightProfinite.{u}) :
    IsLimit (ofLightProfiniteCone S) where
  lift c :=
    ConcreteCategory.ofHom
      (⟨fun y ↦
          ⟨fun n ↦ c.π.app ⟨n⟩ y,
            fun n ↦ by
              have hw := c.w (homOfLE (Nat.le_succ n)).op
              exact congrFun
                (congrArg (fun g : c.pt ⟶ S.component n ↦ (g : c.pt → S.component n)) hw) y⟩,
        by
          let _ : ∀ n, TopologicalSpace ((ofLightProfinite S).level n) := fun _ ↦ ⊥
          change Continuous (fun y : c.pt ↦
            (⟨fun n ↦ c.π.app ⟨n⟩ y, _⟩ : (ofLightProfinite S).Limit))
          rw [(Limit.isInducing_coord (ofLightProfinite S)).continuous_iff]
          exact continuous_pi fun n ↦
            continuous_bot_of_component S n (c.π.app ⟨n⟩).hom.hom.continuous⟩ :
        C(c.pt, (ofLightProfinite S).toLightProfinite))
  fac c n := by
    ext y
    rfl
  uniq c m hm := by
    ext y
    refine Limit.ext (funext fun n ↦ ?_)
    have h := congrFun
      (congrArg (fun g : c.pt ⟶ S.component n ↦ (g : c.pt → S.component n)) (hm ⟨n⟩)) y
    exact h

/-- The canonical isomorphism `(ofLightProfinite S).toLightProfinite ≅ S` in `LightProfinite`. -/
noncomputable def ofLightProfiniteIso (S : LightProfinite.{u}) :
    (ofLightProfinite S).toLightProfinite ≅ S :=
  (ofLightProfiniteIsLimit S).conePointUniqueUpToIso S.asLimit

end LightProfiniteTower

/-- Every light profinite space is metrizable, via its canonical isomorphism with the inverse
limit of its sequential finite tower `ofLightProfinite S`. -/
theorem lightProfinite_metrizable (S : LightProfinite.{u}) : MetrizableSpace S := by
  let e := LightProfiniteTower.ofLightProfiniteIso S
  have hcont : Continuous e.inv := e.inv.hom.hom.continuous
  have hinj : Function.Injective e.inv := by
    intro x y h
    have hcomp := congrArg (fun z ↦ e.hom z) h
    have hid := congrArg (fun g : S ⟶ S ↦ (g : S → S)) e.inv_hom_id
    have hx : e.hom (e.inv x) = x := congrFun hid x
    have hy : e.hom (e.inv y) = y := congrFun hid y
    exact hx.symm.trans (hcomp.trans hy)
  exact (hcont.isClosedEmbedding hinj).isEmbedding.metrizableSpace

/-- The Cantor tower of finite binary prefixes `Fin n → Bool`, with restriction transitions. -/
@[expose] def cantorTower : LightProfiniteTower.{0} where
  level n := Fin n → Bool
  fintypeLevel _ := inferInstance
  transition _ f i := f i.castSucc

/-- The inverse limit of `cantorTower` is canonically homeomorphic to the Cantor space
`ℕ → Bool`. -/
def cantorTowerLimitHomeomorph : cantorTower.Limit ≃ₜ (ℕ → Bool) where
  toFun x n := x.coord (n + 1) (Fin.last n)
  invFun b :=
    { coord := fun n i ↦ b i.1
      compat := fun _ ↦ rfl }
  left_inv x := by
    refine LightProfiniteTower.Limit.ext (funext fun n ↦ funext fun i ↦ ?_)
    have hstep : ∀ (d k : ℕ) (j : Fin k),
        x.coord (k + d) ⟨j.1, by omega⟩ = x.coord k j := by
      intro d
      induction d with
      | zero =>
        intro k j
        rfl
      | succ d ih =>
        intro k j
        have hcomp := congrFun (x.compat (k + d)) ⟨j.1, by omega⟩
        change x.coord (k + d + 1) ⟨j.1, by omega⟩ = x.coord (k + d) ⟨j.1, by omega⟩ at hcomp
        exact hcomp.trans (ih k j)
    have hlast := hstep (n - (i.1 + 1)) (i.1 + 1) (Fin.last i.1)
    have hEq : i.1 + 1 + (n - (i.1 + 1)) = n := by omega
    have hcast : ∀ {a b : ℕ} (hab : a = b) (j : Fin a),
        x.coord a j = x.coord b (Fin.cast hab j) := by
      rintro a _ rfl j
      rfl
    have hval := hcast hEq ⟨(Fin.last i.1).1, by omega⟩
    have hfin : Fin.cast hEq ⟨(Fin.last i.1).1, by omega⟩ = i := by
      ext
      simp [Fin.last]
    rw [hfin] at hval
    exact hlast.symm.trans hval
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_pi fun n ↦ ?_
    let _ : TopologicalSpace (cantorTower.level (n + 1)) := ⊥
    have _ : DiscreteTopology (cantorTower.level (n + 1)) := ⟨rfl⟩
    have hproj : Continuous (cantorTower.proj (n + 1)) := cantorTower.continuous_proj (n + 1)
    let ev : cantorTower.level (n + 1) → Bool := fun f ↦ f (Fin.last n)
    have hev : Continuous ev := continuous_of_discreteTopology
    exact hev.comp hproj
  continuous_invFun := by
    let _ : ∀ n, TopologicalSpace (cantorTower.level n) := fun _ ↦ ⊥
    rw [(LightProfiniteTower.Limit.isInducing_coord cantorTower).continuous_iff]
    refine continuous_pi fun n ↦ ?_
    change @Continuous (ℕ → Bool) (Fin n → Bool) _ ⊥ (fun b i ↦ b i.1)
    have hcont : Continuous (fun (b : ℕ → Bool) (i : Fin n) ↦ b i.1) :=
      continuous_pi fun i ↦ continuous_apply i.1
    have hdisc : DiscreteTopology (Fin n → Bool) := inferInstance
    have hbot : (inferInstance : TopologicalSpace (Fin n → Bool)) = ⊥ := hdisc.eq_bot
    convert hcont
    exact hbot.symm

/-- The empty sequential finite tower with empty finite levels `PEmpty`. -/
@[expose] def emptyTower : LightProfiniteTower.{0} where
  level _ := PEmpty
  fintypeLevel _ := inferInstance
  transition _ x := x

/-- The inverse limit of `emptyTower` is empty. -/
theorem isEmpty_emptyTower_limit : IsEmpty emptyTower.Limit :=
  ⟨fun x ↦ PEmpty.elim (x.coord 0)⟩

/-!
## Section 2: Cantor Surjections onto Light Profinite and Compact Metrizable Spaces
-/

/-- Given a nonempty finite type `α` and a finite type `β` with `|α| ≤ |β|`, there exists a
surjection `β → α`. -/
private theorem exists_surjective_of_card_le {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] (hcard : Fintype.card α ≤ Fintype.card β) :
    ∃ f : β → α, Function.Surjective f := by
  let eα := Fintype.equivFin α
  let eβ := Fintype.equivFin β
  let a0 : α := Classical.arbitrary α
  refine ⟨fun b ↦ if h : (eβ b).1 < Fintype.card α then eα.symm ⟨(eβ b).1, h⟩ else a0, ?_⟩
  intro a
  have hlt : (eα a).1 < Fintype.card β := lt_of_lt_of_le (eα a).2 hcard
  refine ⟨eβ.symm ⟨(eα a).1, hlt⟩, ?_⟩
  simp [(eα a).2]

/-- A product of finite cubes `∀ n, Fin (k n) → Bool` with `k n ≥ 1` is homeomorphic to
`ℕ → Bool`. -/
private noncomputable def cantorHomeomorphPiCube (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n) :
    (ℕ → Bool) ≃ₜ (∀ n, Fin (k n) → Bool) := by
  have _ : Infinite (Σ n : ℕ, Fin (k n)) :=
    Infinite.of_injective (fun n ↦ ⟨n, ⟨0, hk n⟩⟩) (fun _ _ h ↦ congrArg Sigma.fst h)
  have _ : Denumerable (Σ n : ℕ, Fin (k n)) :=
    Classical.choice (nonempty_denumerable (Σ n : ℕ, Fin (k n)))
  let e : ℕ ≃ (Σ n : ℕ, Fin (k n)) := (Denumerable.eqv (Σ n : ℕ, Fin (k n))).symm
  exact
    { toFun := fun b n i ↦ b (e.symm ⟨n, i⟩)
      invFun := fun f m ↦ f (e m).1 (e m).2
      left_inv := fun b ↦ funext fun m ↦ by simp
      right_inv := fun f ↦ funext fun n ↦ funext fun i ↦ by
        dsimp only
        generalize hp : e (e.symm ⟨n, i⟩) = p
        rw [Equiv.apply_symm_apply] at hp
        subst hp
        rfl
      continuous_toFun :=
        continuous_pi fun n ↦ continuous_pi fun i ↦ continuous_apply (e.symm ⟨n, i⟩)
      continuous_invFun :=
        continuous_pi fun m ↦ (continuous_apply (e m).2).comp (continuous_apply (e m).1) }

/-- Every nonempty light profinite space is a continuous quotient of the Cantor space `ℕ → Bool`. -/
theorem cantorSpace_surjects_lightProfinite (S : LightProfinite.{u}) :
    IsEmpty S ∨ ∃ q : C(ℕ → Bool, S), Function.Surjective q ∧ Topology.IsQuotientMap q := by
  classical
  by_cases hE : IsEmpty S
  · exact Or.inl hE
  · right
    -- Step 1: Set up the surjective canonical tower `T` and fiberwise surjections from cubes.
    have _ : Nonempty S := not_isEmpty_iff.mp hE
    let T := LightProfiniteTower.ofLightProfinite S
    have hT : ∀ n, Function.Surjective (T.transition n) :=
      LightProfiniteTower.ofLightProfinite_surjective_transition S
    have _ : Nonempty (T.level 0) := ⟨S.proj 0 (Classical.arbitrary S)⟩
    let k : ℕ → ℕ := fun n ↦ Fintype.card (T.level n) + 1
    have hk_pos : ∀ n, 1 ≤ k n := fun n ↦ Nat.succ_le_succ (Nat.zero_le _)
    have hcard_le : ∀ n, Fintype.card (T.level n) ≤ Fintype.card (Fin (k n) → Bool) := by
      intro n
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact le_of_lt (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
    obtain ⟨f0, hf0⟩ := exists_surjective_of_card_le (α := T.level 0)
      (β := Fin (k 0) → Bool) (hcard_le 0)
    have hfib : ∀ (n : ℕ) (x : T.level n),
        ∃ g : (Fin (k (n + 1)) → Bool) → { y : T.level (n + 1) // T.transition n y = x },
          Function.Surjective g := by
      intro n x
      obtain ⟨y0, hy0⟩ := hT n x
      have _ : Nonempty { y : T.level (n + 1) // T.transition n y = x } := ⟨⟨y0, hy0⟩⟩
      refine exists_surjective_of_card_le ?_
      exact le_trans (Fintype.card_subtype_le _) (hcard_le (n + 1))
    let φ : ∀ (n : ℕ) (x : T.level n),
        (Fin (k (n + 1)) → Bool) → { y : T.level (n + 1) // T.transition n y = x } :=
      fun n x ↦ (hfib n x).choose
    have hφ : ∀ n x, Function.Surjective (φ n x) := fun n x ↦ (hfib n x).choose_spec
    -- Step 2: Assemble the compatible continuous surjection `Φ` onto `T.Limit`.
    let step : ∀ n, (∀ m, Fin (k m) → Bool) → T.level n :=
      Nat.rec (fun b ↦ f0 (b 0)) (fun n prev b ↦ (φ n (prev b) (b (n + 1))).1)
    have hcompat : ∀ (b : ∀ m, Fin (k m) → Bool) (n : ℕ),
        T.transition n (step (n + 1) b) = step n b :=
      fun b n ↦ (φ n (step n b) (b (n + 1))).2
    let Φ : (∀ m, Fin (k m) → Bool) → T.Limit := fun b ↦ ⟨fun n ↦ step n b, hcompat b⟩
    have hstep_cont : ∀ n, @Continuous (∀ m, Fin (k m) → Bool) (T.level n) _ ⊥ (step n) := by
      intro n
      induction n with
      | zero =>
        let _ : TopologicalSpace (T.level 0) := ⊥
        have h0c : Continuous f0 := continuous_of_discreteTopology
        exact h0c.comp (continuous_apply 0)
      | succ n ih =>
        let _ : TopologicalSpace (T.level n) := ⊥
        let _ : TopologicalSpace (T.level (n + 1)) := ⊥
        have _ : DiscreteTopology (T.level n) := ⟨rfl⟩
        have hpair : Continuous (fun b : ∀ m, Fin (k m) → Bool ↦ (step n b, b (n + 1))) :=
          ih.prodMk (continuous_apply (n + 1))
        let g : T.level n × (Fin (k (n + 1)) → Bool) → T.level (n + 1) :=
          fun p ↦ (φ n p.1 p.2).1
        have hg : Continuous g := continuous_of_discreteTopology
        exact hg.comp hpair
    have hΦ_cont : Continuous Φ := by
      let _ : ∀ n, TopologicalSpace (T.level n) := fun _ ↦ ⊥
      rw [(LightProfiniteTower.Limit.isInducing_coord T).continuous_iff]
      exact continuous_pi hstep_cont
    have hΦ_surj : Function.Surjective Φ := by
      intro y
      let b0 : Fin (k 0) → Bool := (hf0 (y.coord 0)).choose
      have hb0 : f0 b0 = y.coord 0 := (hf0 (y.coord 0)).choose_spec
      let b : ∀ m, Fin (k m) → Bool
        | 0 => b0
        | n + 1 => (hφ n (y.coord n) ⟨y.coord (n + 1), y.compat n⟩).choose
      have hbn : ∀ n, step n b = y.coord n := by
        intro n
        induction n with
        | zero => exact hb0
        | succ n ih =>
          change (φ n (step n b) (b (n + 1))).1 = y.coord (n + 1)
          rw [ih]
          exact congrArg Subtype.val (hφ n (y.coord n) ⟨y.coord (n + 1), y.compat n⟩).choose_spec
      exact ⟨b, LightProfiniteTower.Limit.ext (funext hbn)⟩
    -- Step 3: Transport along `cantorHomeomorphPiCube` and `ofLightProfiniteIso S`.
    let iso : T.toLightProfinite ≅ S := LightProfiniteTower.ofLightProfiniteIso S
    let eCantor := cantorHomeomorphPiCube k hk_pos
    let q : C(ℕ → Bool, S) :=
      ⟨fun c ↦ iso.hom (Φ (eCantor c)),
        iso.hom.hom.hom.continuous.comp (hΦ_cont.comp eCantor.continuous)⟩
    have hq_surj : Function.Surjective q := by
      intro s
      obtain ⟨b, hb⟩ := hΦ_surj (iso.inv s)
      refine ⟨eCantor.symm b, ?_⟩
      change iso.hom (Φ (eCantor (eCantor.symm b))) = s
      rw [eCantor.apply_symm_apply, hb]
      exact congrFun (congrArg (fun g : S ⟶ S ↦ (g : S → S)) iso.inv_hom_id) s
    exact ⟨q, hq_surj, q.continuous.isClosedMap.isQuotientMap q.continuous hq_surj⟩

/-- Each term `if b n then 2⁻¹ ^ (n + 1) else 0` agrees with the base-2 `Real.ofDigitsTerm` under
`finTwoEquiv.symm`. -/
private theorem binaryTerm_eq_ofDigitsTerm (b : ℕ → Bool) (n : ℕ) :
    (if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0) =
      Real.ofDigitsTerm (fun k ↦ finTwoEquiv.symm (b k)) n := by
  simp only [Real.ofDigitsTerm]
  cases h : b n with
  | false =>
    simp [finTwoEquiv]
  | true =>
    simp [finTwoEquiv, inv_pow]

/-- The binary expansion of a sequence of bits agrees with `Real.fromBinary`. -/
private theorem binarySum_eq_fromBinary (b : ℕ → Bool) :
    (∑' n : ℕ, if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0) = (Real.fromBinary b : ℝ) := by
  change (∑' n : ℕ, if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0) =
    Real.ofDigits (fun k ↦ finTwoEquiv.symm (b k))
  rw [Real.ofDigits]
  exact tsum_congr (binaryTerm_eq_ofDigitsTerm b)

/-- The continuous binary expansion map `ℕ → Bool → [0, 1]` sending `b` to
`∑' n, if b n then 2⁻¹ ^ (n + 1) else 0`. -/
noncomputable def binaryExpansion : C(ℕ → Bool, Set.Icc (0 : ℝ) 1) where
  toFun b :=
    ⟨∑' n : ℕ, if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0, by
      rw [binarySum_eq_fromBinary b]
      exact (Real.fromBinary b).2⟩
  continuous_toFun := by
    have heq : (fun b : ℕ → Bool ↦
        (⟨∑' n : ℕ, if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0, by
          rw [binarySum_eq_fromBinary b]
          exact (Real.fromBinary b).2⟩ : Set.Icc (0 : ℝ) 1)) = Real.fromBinary := by
      funext b
      exact Subtype.ext (binarySum_eq_fromBinary b)
    rw [heq]
    exact Real.fromBinary_continuous

/-- Evaluation formula for `binaryExpansion`. -/
theorem binaryExpansion_apply (b : ℕ → Bool) :
    (binaryExpansion b : ℝ) = ∑' n : ℕ, if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by
  rfl

/-- The binary expansion map `ℕ → Bool → [0, 1]` is surjective. -/
theorem binaryExpansion_surjective : Function.Surjective binaryExpansion := by
  intro x
  obtain ⟨b, hb⟩ := Real.fromBinary_surjective x
  refine ⟨b, ?_⟩
  exact Subtype.ext ((binarySum_eq_fromBinary b).trans (congrArg Subtype.val hb))

/-- The continuous surjection from the Cantor space `ℕ → Bool` onto the Hilbert cube
`ℕ → Set.Icc (0 : ℝ) 1` obtained by applying `binaryExpansion` coordinatewise via
`cantorSpaceHomeomorphNatToCantorSpace`. -/
noncomputable def cantorToHilbertCube : C(ℕ → Bool, ℕ → Set.Icc (0 : ℝ) 1) where
  toFun b n := binaryExpansion (cantorSpaceHomeomorphNatToCantorSpace b n)
  continuous_toFun :=
    continuous_pi fun n ↦
      binaryExpansion.continuous.comp
        ((continuous_apply n).comp cantorSpaceHomeomorphNatToCantorSpace.continuous)

/-- `cantorToHilbertCube` is surjective onto `ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem cantorToHilbertCube_surjective : Function.Surjective cantorToHilbertCube := by
  intro x
  have hsurj : Function.Surjective (Pi.map fun (_ : ℕ) ↦ (binaryExpansion : (ℕ → Bool) → _)) :=
    Function.Surjective.piMap fun _ ↦ binaryExpansion_surjective
  obtain ⟨y, hy⟩ := hsurj x
  refine ⟨cantorSpaceHomeomorphNatToCantorSpace.symm y, ?_⟩
  funext n
  simpa [cantorToHilbertCube] using congrFun hy n

/-- **Hausdorff–Alexandroff theorem**: every nonempty compact metrizable space is a continuous
quotient of the Cantor space `ℕ → Bool`. -/
theorem cantorSpace_surjects_compactMetrizable (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [MetrizableSpace K] [Nonempty K] :
    ∃ q : C(ℕ → Bool, K), Function.Surjective q ∧ Topology.IsQuotientMap q := by
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨f, hf_cont, hf_surj⟩ := exists_nat_bool_continuous_surjective_of_compact K
  exact ⟨⟨f, hf_cont⟩, hf_surj, hf_cont.isClosedMap.isQuotientMap hf_cont hf_surj⟩

/-- Positive witness: the unit interval `[0, 1]` is a continuous quotient of `ℕ → Bool`. -/
theorem cantorSpace_surjects_unitInterval :
    ∃ q : C(ℕ → Bool, Set.Icc (0 : ℝ) 1), Function.Surjective q ∧ Topology.IsQuotientMap q :=
  cantorSpace_surjects_compactMetrizable (Set.Icc (0 : ℝ) 1)

/-- Negative sharpness witness: compactness cannot be dropped, since `ℕ → Bool` does not admit a
continuous surjection onto discrete `ℕ`. -/
theorem not_exists_continuous_surjection_cantor_nat :
    ¬ ∃ q : C(ℕ → Bool, ℕ), Function.Surjective q := by
  rintro ⟨q, hq⟩
  have hcomp : IsCompact (Set.univ : Set ℕ) := by
    rw [← hq.range_eq]
    exact isCompact_range q.continuous
  have hfin : (Set.univ : Set ℕ).Finite := hcomp.finite_of_discrete
  exact Set.infinite_univ hfin

/-!
## Section 3: Cartesian-Closed Internal Hom on `LightCondSet` and Yoneda Recovery
-/

/-- Private construction of the `MonoidalClosed` structure on `LightCondSet.{u}` via the small
sheaf model, kept private so no orphan global instance is exported on `LightCondSet`. -/
@[instance_reducible]
private noncomputable def lightCondSetMonoidalClosed : MonoidalClosed LightCondSet.{u} := by
  let e := LightCondensed.equivSmall.{u} (Type u)
  let _ : HasSheafify
      ((equivSmallModel.{u} LightProfinite.{u}).inverse.inducedTopology
        (coherentTopology LightProfinite.{u})) (Type u) := inferInstance
  let _ : MonoidalClosed ((SmallModel.{u} LightProfinite.{u})ᵒᵖ ⥤ Type u) :=
    FunctorToTypes.monoidalClosed.{u}
  let inst : MonoidalClosed
      (Sheaf ((equivSmallModel.{u} LightProfinite.{u}).inverse.inducedTopology
        (coherentTopology LightProfinite.{u})) (Type u)) :=
    cartesianClosedOfReflective' (sheafToPresheaf _ (Type u))
      { obj := fun F ↦
          ⟨F.obj, (Presheaf.isSheaf_of_iso_iff F.2.choose_spec.some).1 F.2.choose.property⟩
        map := fun f ↦ ⟨f.hom⟩ }
      (Iso.refl _)
  exact @cartesianClosedOfEquiv _ _ _ _ _ _ e.symm inst

/-- The internal Hom functor `lightCondInternalHomFunctor X : LightCondSet.{u} ⥤ LightCondSet.{u}`
right adjoint to `Limits.prod.functor.obj X`. -/
noncomputable def lightCondInternalHomFunctor (X : LightCondSet.{u}) :
    LightCondSet.{u} ⥤ LightCondSet.{u} :=
  let _ : MonoidalClosed LightCondSet.{u} := lightCondSetMonoidalClosed.{u}
  ihom X

/-- The internal Hom object `lightCondInternalHom X Y : LightCondSet.{u}` in light condensed
sets. -/
@[expose] noncomputable def lightCondInternalHom (X Y : LightCondSet.{u}) : LightCondSet.{u} :=
  (lightCondInternalHomFunctor X).obj Y

/-- Defining identity relating `lightCondInternalHom` and `lightCondInternalHomFunctor`. -/
theorem lightCondInternalHom_def (X Y : LightCondSet.{u}) :
    lightCondInternalHom X Y = (lightCondInternalHomFunctor X).obj Y :=
  rfl

end PaperLib.Condensed.StoneanLightKakutani

namespace PaperLib.Condensed.LightCondensed

/-- The cartesian-closed product–Hom adjunction
`(Limits.prod.functor.obj X) ⊣ lightCondInternalHomFunctor X` on `LightCondSet.{u}`. -/
noncomputable def lightCondensedCartesianClosedAdjunction (X : LightCondSet.{u}) :
    (Limits.prod.functor.obj X) ⊣
      PaperLib.Condensed.StoneanLightKakutani.lightCondInternalHomFunctor X :=
  let _ : MonoidalClosed LightCondSet.{u} :=
    PaperLib.Condensed.StoneanLightKakutani.lightCondSetMonoidalClosed.{u}
  (ihom.adjunction X).ofNatIsoLeft (CartesianMonoidalCategory.tensorLeftIsoProd X)

end PaperLib.Condensed.LightCondensed

namespace PaperLib.Condensed.StoneanLightKakutani

/-- Explicit formula for the `S`-valued sections of the internal Hom `lightCondInternalHom X Y`:
they are naturally equivalent to morphisms `X ⨯ S.toCondensed ⟶ Y`. -/
noncomputable def lightCondInternalHomSectionsEquiv (X Y : LightCondSet.{u})
    (S : LightProfinite.{u}) :
    (lightCondInternalHom X Y).obj.obj ⟨S⟩ ≃ (X ⨯ S.toCondensed ⟶ Y) :=
  ((coherentTopology LightProfinite.{u}).yonedaEquiv
    (X := S) (F := lightCondInternalHom X Y)).symm.trans
    (((PaperLib.Condensed.LightCondensed.lightCondensedCartesianClosedAdjunction X).homEquiv
      S.toCondensed Y).symm)

/-- Yoneda recovery for maps out of a metrizable space: continuous maps `C(X, Y)` correspond
bijectively to morphisms `topCatToLightCondSet.obj ↧X ⟶ topCatToLightCondSet.obj ↧Y` for any
metrizable `X` and arbitrary topological space `Y`. -/
noncomputable def metrizableYonedaHomEquiv (X Y : Type 0) [TopologicalSpace X]
    [MetrizableSpace X] [TopologicalSpace Y] :
    C(X, Y) ≃ (topCatToLightCondSet.obj ↧X ⟶ topCatToLightCondSet.obj ↧Y) := by
  have _ : SequentialSpace (TopCat.of X) := inferInstanceAs (SequentialSpace X)
  let hIso : lightCondSetToTopCat.obj (topCatToLightCondSet.obj (TopCat.of X)) ≅ TopCat.of X :=
    TopCat.isoOfHomeo (LightCondSet.sequentialAdjunctionHomeo (TopCat.of X))
  let e1 : C(X, Y) ≃ (TopCat.of X ⟶ TopCat.of Y) :=
    { toFun := TopCat.ofHom
      invFun := fun f ↦ f.hom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : (TopCat.of X ⟶ TopCat.of Y) ≃
      (lightCondSetToTopCat.obj (topCatToLightCondSet.obj (TopCat.of X)) ⟶ TopCat.of Y) :=
    hIso.symm.homCongr (Iso.refl (TopCat.of Y))
  let e3 : (lightCondSetToTopCat.obj (topCatToLightCondSet.obj (TopCat.of X)) ⟶ TopCat.of Y) ≃
      (topCatToLightCondSet.obj (TopCat.of X) ⟶ topCatToLightCondSet.obj (TopCat.of Y)) :=
    LightCondSet.topCatAdjunction.homEquiv (topCatToLightCondSet.obj (TopCat.of X)) (TopCat.of Y)
  exact (e1.trans e2).trans e3

/-- For any metrizable space `X`, arbitrary topological space `Y`, and light profinite space `S`,
the `S`-valued sections of the internal Hom between `topCatToLightCondSet.obj ↧X` and
`topCatToLightCondSet.obj ↧Y` are naturally equivalent to continuous maps `C(X × S, Y)`. -/
noncomputable def lightCondInternalHomMetrizableSectionsEquiv (X Y : Type 0)
    [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y] (S : LightProfinite.{0}) :
    (lightCondInternalHom (topCatToLightCondSet.obj ↧X)
      (topCatToLightCondSet.obj ↧Y)).obj.obj ⟨S⟩ ≃ C(X × S, Y) := by
  have _ : MetrizableSpace S := lightProfinite_metrizable S
  have _ : MetrizableSpace (X × S) := inferInstance
  have _ : topCatToLightCondSet.{0}.IsRightAdjoint :=
    LightCondSet.topCatAdjunction.isRightAdjoint
  let isoS : S.toCondensed ≅ topCatToLightCondSet.obj (TopCat.of S) :=
    lightProfiniteToLightCondSetIsoTopCatToLightCondSet.app S
  let isoProd1 : topCatToLightCondSet.obj (TopCat.of X) ⨯ S.toCondensed ≅
      topCatToLightCondSet.obj (TopCat.of X) ⨯ topCatToLightCondSet.obj (TopCat.of S) :=
    Limits.prod.mapIso (Iso.refl _) isoS
  let isoProd2 : topCatToLightCondSet.obj (TopCat.of X) ⨯ topCatToLightCondSet.obj (TopCat.of S) ≅
      topCatToLightCondSet.obj (TopCat.of X ⨯ TopCat.of S) :=
    (Limits.PreservesLimitPair.iso topCatToLightCondSet (TopCat.of X) (TopCat.of S)).symm
  let isoProd3 : topCatToLightCondSet.obj (TopCat.of X ⨯ TopCat.of S) ≅
      topCatToLightCondSet.obj (TopCat.of (X × S)) :=
    topCatToLightCondSet.mapIso (TopCat.prodIsoProd (TopCat.of X) (TopCat.of S))
  let isoTotal : topCatToLightCondSet.obj (TopCat.of X) ⨯ S.toCondensed ≅
      topCatToLightCondSet.obj (TopCat.of (X × S)) :=
    (isoProd1.trans isoProd2).trans isoProd3
  exact
    (lightCondInternalHomSectionsEquiv
      (topCatToLightCondSet.obj (TopCat.of X))
      (topCatToLightCondSet.obj (TopCat.of Y)) S).trans
      ((isoTotal.homCongr (Iso.refl _)).trans (metrizableYonedaHomEquiv (X × S) Y).symm)

/-- Point evaluation (`S = LightProfinite.of PUnit`) of the internal Hom between a metrizable
space `X` and an arbitrary topological space `Y` recovers the space of continuous maps `C(X, Y)`. -/
noncomputable def lightCondInternalHomMetrizablePUnitEquiv (X Y : Type 0)
    [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y] :
    (lightCondInternalHom (topCatToLightCondSet.obj ↧X)
      (topCatToLightCondSet.obj ↧Y)).obj.obj ⟨LightProfinite.of PUnit⟩ ≃ C(X, Y) :=
  let eProd : X × LightProfinite.of PUnit ≃ₜ X :=
    Homeomorph.prodPUnit X
  (lightCondInternalHomMetrizableSectionsEquiv X Y (LightProfinite.of PUnit)).trans
    { toFun := fun f ↦ f.comp ⟨eProd.symm, eProd.symm.continuous⟩
      invFun := fun g ↦ g.comp ⟨eProd, eProd.continuous⟩
      left_inv := fun f ↦ by
        ext ⟨x, u⟩
        cases u
        rfl
      right_inv := fun g ↦ by
        ext x
        rfl }

end PaperLib.Condensed.StoneanLightKakutani
