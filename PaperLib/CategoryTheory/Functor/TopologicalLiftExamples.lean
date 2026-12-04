/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Functor.TopologicalLift
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Topology.Order

/-!
# Concrete Fibered Functor Instantiations and Separating Counterexamples

Building on `PaperLib.CategoryTheory.Functor.TopologicalLift`, this module constructs the
canonical power-set and topological-space models of fibered concrete functors over `Type u` and
establishes six non-degenerate counterexamples separating all fibered lift hypotheses. All results
are proved unconditionally under standard Lean axioms.

1. **Concrete models over `Type u`**:
   - `PaperLib.CategoryTheory.PreimageLift`: contravariant subset-preimage continuity
     `f ⁻¹' t ⊆ s` on `Set X`, aligned with subset inclusion `⊆`, admitting explicit final lifts
     `PaperLib.CategoryTheory.preimageFinalLiftSet` and all initial and single-morphism final lifts.
   - `PaperLib.CategoryTheory.TopologicalLift` and `PaperLib.CategoryTheory.TopologicalDualLift`:
     topological continuity `@Continuous X Y tX tY f` on `TopologicalSpace X` and its `OrderDual`,
     admitting initial lifts `⨅ i, TopologicalSpace.induced (f i) (s_i i)` and final lifts
     `⨆ i, TopologicalSpace.coinduced (φ i) (s_i i)`.
2. **Separating counterexamples on `ℕ` / `ULift.{u} ℕ`**:
   - *Composition without identity lifting*: `PaperLib.CategoryTheory.StrictPreimageLift`
     (`f ⁻¹' t ⊂ s`).
   - *Non-antisymmetric fibers*: `PaperLib.CategoryTheory.BoundedWeightLift` on `X → ℕ`.
   - *Non-aligned fiber order*: `PaperLib.CategoryTheory.TopologicalLift` under the coarse-to-fine
     lattice order `≤` on `TopologicalSpace X`.
   - *Source and sink lifts that are neither initial nor final*: discrete domain topology along
     `n ↦ n / 2` and indiscrete codomain topology along `n ↦ n + 1`.
   - *Amnestic fibered functor without initial, final, or single-morphism final lifts*:
     `PaperLib.CategoryTheory.ProperNonemptyLift` on `PaperLib.CategoryTheory.ProperNonemptySet`.
   - *Single-morphism final lifts without general indexed final lifts*:
     `PaperLib.CategoryTheory.FiniteSubsetLift` on `PaperLib.CategoryTheory.FiniteSubset`.

## Main definitions

- `PaperLib.CategoryTheory.PreimageLift`, `PaperLib.CategoryTheory.preimageFinalLiftSet`:
  subset-preimage fibered concrete functor over `Type u` and its explicit final lift set.
- `PaperLib.CategoryTheory.TopologicalLift`, `PaperLib.CategoryTheory.TopologicalDualLift`:
  topological-space fibered concrete functors over `Type u` with primal and dual fiber orders.
- `PaperLib.CategoryTheory.StrictPreimageLift`, `PaperLib.CategoryTheory.BoundedWeightLift`,
  `PaperLib.CategoryTheory.ProperNonemptySet`, `PaperLib.CategoryTheory.ProperNonemptyLift`,
  `PaperLib.CategoryTheory.natZeroProperSet`, `PaperLib.CategoryTheory.FiniteSubset`,
  `PaperLib.CategoryTheory.FiniteSubsetLift`: concrete separating models over `Type u`.

## Main results

- `PaperLib.CategoryTheory.isFiberedFunctor_preimageLift`,
  `PaperLib.CategoryTheory.isAlignedFiberOrder_preimageLift`,
  `PaperLib.CategoryTheory.isAntisymmetricFiber_preimageLift`,
  `PaperLib.CategoryTheory.isFinalFiberLift_preimageFinalLiftSet`,
  `PaperLib.CategoryTheory.hasFinalFiberLifts_preimageLift`,
  `PaperLib.CategoryTheory.hasSingleFinalFiberLifts_preimageLift`,
  `PaperLib.CategoryTheory.hasInitialFiberLifts_preimageLift`: fibered, alignment, and
  universal lifting properties of `PaperLib.CategoryTheory.PreimageLift`.
- `PaperLib.CategoryTheory.isFiberedFunctor_topologicalLift`,
  `PaperLib.CategoryTheory.fiberCatLe_topologicalLift_iff`,
  `PaperLib.CategoryTheory.isAntisymmetricFiber_topologicalLift`,
  `PaperLib.CategoryTheory.isFiberedFunctor_topologicalDualLift`,
  `PaperLib.CategoryTheory.isAlignedFiberOrder_topologicalDualLift`,
  `PaperLib.CategoryTheory.isInitialFiberLift_iInf_induced`,
  `PaperLib.CategoryTheory.isFinalFiberLift_iSup_coinduced`,
  `PaperLib.CategoryTheory.hasInitialFiberLifts_topologicalLift`,
  `PaperLib.CategoryTheory.hasFinalFiberLifts_topologicalLift`,
  `PaperLib.CategoryTheory.hasSingleFinalFiberLifts_topologicalLift`: fibered, order, and
  induced/coinduced universal lift properties of `PaperLib.CategoryTheory.TopologicalLift` and
  `PaperLib.CategoryTheory.TopologicalDualLift`.
- `PaperLib.CategoryTheory.not_isFiberedFunctor_strictPreimageLift`,
  `PaperLib.CategoryTheory.not_isAntisymmetricFiber_boundedWeightLift`,
  `PaperLib.CategoryTheory.not_isAlignedFiberOrder_topologicalLift`,
  `PaperLib.CategoryTheory.not_isInitialFiberLift_divTwo_bot`,
  `PaperLib.CategoryTheory.not_isFinalFiberLift_succ_top`,
  `PaperLib.CategoryTheory.not_hasInitialFiberLifts_properNonemptyLift`,
  `PaperLib.CategoryTheory.not_hasFinalFiberLifts_properNonemptyLift`,
  `PaperLib.CategoryTheory.not_hasSingleFinalFiberLifts_properNonemptyLift`,
  `PaperLib.CategoryTheory.hasSingleFinalFiberLifts_finiteSubsetLift`,
  `PaperLib.CategoryTheory.not_hasFinalFiberLifts_finiteSubsetLift`: separating counterexamples
  for identity lifting, amnesticity, fiber order alignment, universal lifting, and indexed vs.
  single-morphism final lifts.

## References

* [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966), Hermann,
  Paris; Addison-Wesley Publishing Co., Reading, MA, Chapter I, Sections 2-3, MR205210.
* [B. Ahrens and P. L. Lumsdaine, *Displayed Categories*][ahrens2017] (2019), Logical Methods in
  Computer Science 15(1), doi:10.23638/lmcs-15(1:20)2019.

## Tags

fibered functor, topological functor, initial lift, final lift, counterexample
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

/- Explicit universe variables `w'` and `u` match `Sort w'`-indexed sources/sinks and `Type u`
base objects. -/
universe w' u

section ConcreteFiberedInstances

/-- Concrete subset-preimage continuity relation over `Type u` with fiber `Set X`, where a map
`f : X → Y` lifts continuously from `(X, s)` to `(Y, t)` when `f ⁻¹' t ⊆ s`. -/
def PreimageLift {X Y : Type u} (f : X ⟶ Y) (s : Set X) (t : Set Y) : Prop :=
  f ⁻¹' t ⊆ s

/-- Evaluates the concrete subset-preimage continuity relation. -/
@[simp, grind =]
lemma preimageLift_iff {X Y : Type u} (f : X ⟶ Y) (s : Set X) (t : Set Y) :
    PreimageLift f s t ↔ f ⁻¹' t ⊆ s :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.PreimageLift` defines a fibered concrete functor over `Type u` with
fibers `Set X`. -/
theorem isFiberedFunctor_preimageLift :
    IsFiberedFunctor (C := Type u) (Fiber := Set) PreimageLift :=
  (isFiberedFunctor_iff _).mpr ⟨fun _ _ _ hx ↦ hx, fun hφ hψ _ hx ↦ hφ (hψ hx)⟩

/-- Scoped `Fact` instance witnessing that `PaperLib.CategoryTheory.PreimageLift` is a fibered
concrete functor. -/
scoped instance instFactIsFiberedFunctorPreimageLift :
    Fact (IsFiberedFunctor (C := Type u) (Fiber := Set) PreimageLift) :=
  ⟨isFiberedFunctor_preimageLift⟩

/-- The subset inclusion order on `Set X` is aligned with the fineness order of
`PaperLib.CategoryTheory.PreimageLift`. -/
theorem isAlignedFiberOrder_preimageLift :
    IsAlignedFiberOrder (C := Type u) (Fiber := Set) PreimageLift :=
  (isAlignedFiberOrder_iff _).mpr fun _ _ ↦ Iff.rfl

/-- `PaperLib.CategoryTheory.PreimageLift` has antisymmetric fibers over `Type u`. -/
theorem isAntisymmetricFiber_preimageLift :
    IsAntisymmetricFiber (C := Type u) (Fiber := Set) PreimageLift :=
  isAlignedFiberOrder_preimageLift.isAntisymmetricFiber

/-- Explicit final lift of a sink `(φ i : (X_i i, s_i i) → X)` under
`PaperLib.CategoryTheory.PreimageLift`. -/
@[expose]
def preimageFinalLiftSet {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (φ : ∀ i : I, X_i i ⟶ X) (s_i : ∀ i : I, Set (X_i i)) : Set X :=
  { x : X | ∀ (i : I) (y : X_i i), φ i y = x → y ∈ s_i i }

/-- Membership in `PaperLib.CategoryTheory.preimageFinalLiftSet` holds iff every preimage point
along each sink leg `φ i` belongs to `s_i i`. -/
@[grind =]
lemma mem_preimageFinalLiftSet {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (φ : ∀ i : I, X_i i ⟶ X) (s_i : ∀ i : I, Set (X_i i)) (x : X) :
    x ∈ preimageFinalLiftSet φ s_i ↔ ∀ (i : I) (y : X_i i), φ i y = x → y ∈ s_i i :=
  Iff.rfl

/-- For any sink `(φ i : (X_i i, s_i i) → X)`, `PaperLib.CategoryTheory.preimageFinalLiftSet` is
the final lift under `PaperLib.CategoryTheory.PreimageLift`. -/
theorem isFinalFiberLift_preimageFinalLiftSet {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (φ : ∀ i : I, X_i i ⟶ X) (s_i : ∀ i : I, Set (X_i i)) :
    IsFinalFiberLift (C := Type u) (Fiber := Set) PreimageLift φ s_i
      (preimageFinalLiftSet φ s_i) := by
  refine (isFinalFiberLift_iff _ _ _ _).mpr
    ⟨fun i y hy ↦ hy i y rfl, fun _ _ _ hψ _ hx i y hy ↦ ?_⟩
  subst hy
  exact hψ i hx

/-- `PaperLib.CategoryTheory.PreimageLift` admits final lifts for all sinks. -/
theorem hasFinalFiberLifts_preimageLift :
    HasFinalFiberLifts.{w'} (C := Type u) (Fiber := Set) PreimageLift :=
  (hasFinalFiberLifts_iff _).mpr fun _ φ s_i ↦
    ⟨preimageFinalLiftSet φ s_i, isFinalFiberLift_preimageFinalLiftSet φ s_i⟩

/-- `PaperLib.CategoryTheory.PreimageLift` admits single-morphism final lifts. -/
theorem hasSingleFinalFiberLifts_preimageLift :
    HasSingleFinalFiberLifts (C := Type u) (Fiber := Set) PreimageLift :=
  hasFinalFiberLifts_preimageLift.{0, u}.hasSingleFinalFiberLifts

/-- `PaperLib.CategoryTheory.PreimageLift` admits initial lifts for all sources. -/
theorem hasInitialFiberLifts_preimageLift :
    HasInitialFiberLifts.{w'} (C := Type u) (Fiber := Set) PreimageLift :=
  hasInitialFiberLifts_of_hasFinalFiberLifts hasFinalFiberLifts_preimageLift

/-- Topological continuity relation over `Type u` with fiber `TopologicalSpace X`, where a map
`f : X → Y` lifts continuously from `(X, tX)` to `(Y, tY)` when `f` is topologically continuous
from `tX` to `tY`. -/
def TopologicalLift {X Y : Type u} (f : X ⟶ Y)
    (tX : TopologicalSpace X) (tY : TopologicalSpace Y) : Prop :=
  @Continuous X Y tX tY f

/-- Evaluates the topological continuity relation. -/
@[simp, grind =]
lemma topologicalLift_iff {X Y : Type u} (f : X ⟶ Y)
    (tX : TopologicalSpace X) (tY : TopologicalSpace Y) :
    TopologicalLift f tX tY ↔ @Continuous X Y tX tY f :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.TopologicalLift` defines a fibered concrete functor over `Type u`
with fibers `TopologicalSpace X`. -/
theorem isFiberedFunctor_topologicalLift :
    IsFiberedFunctor (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift :=
  (isFiberedFunctor_iff _).mpr ⟨fun X tX ↦ @continuous_id X tX,
    fun {X Y Z φ ψ tX tY tZ} hφ hψ ↦ @Continuous.comp X Y Z tX tY tZ φ ψ hψ hφ⟩

/-- Scoped `Fact` instance witnessing that `PaperLib.CategoryTheory.TopologicalLift` is a fibered
concrete functor. -/
scoped instance instFactIsFiberedFunctorTopologicalLift :
    Fact (IsFiberedFunctor (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift) :=
  ⟨isFiberedFunctor_topologicalLift⟩

/-- The categorical fiber order of `PaperLib.CategoryTheory.TopologicalLift` coincides with the
lattice order on `TopologicalSpace X` (`t₁ ≤ t₂ ↔ @Continuous X X t₁ t₂ (𝟙 X)`). -/
theorem fiberCatLe_topologicalLift_iff {X : Type u} (t₁ t₂ : TopologicalSpace X) :
    FiberCatLe (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift t₁ t₂ ↔ t₁ ≤ t₂ := by
  rw [fiberCatLe_iff, topologicalLift_iff, @continuous_iff_coinduced_le X X (𝟙 X) t₁ t₂]
  exact (@coinduced_id X t₁).symm ▸ Iff.rfl

/-- `PaperLib.CategoryTheory.TopologicalLift` has antisymmetric fibers over `Type u`. -/
theorem isAntisymmetricFiber_topologicalLift :
    IsAntisymmetricFiber (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift :=
  (isAntisymmetricFiber_iff _).mpr fun {_ t₁ t₂} h₁ h₂ ↦
    le_antisymm ((fiberCatLe_topologicalLift_iff t₁ t₂).mp h₁)
      ((fiberCatLe_topologicalLift_iff t₂ t₁).mp h₂)

/-- Topological continuity relation on the `OrderDual` fiber `(TopologicalSpace X)ᵒᵈ` (ordered by
open-set inclusion). -/
def TopologicalDualLift {X Y : Type u} (f : X ⟶ Y)
    (tX : (TopologicalSpace X)ᵒᵈ) (tY : (TopologicalSpace Y)ᵒᵈ) : Prop :=
  @Continuous X Y (OrderDual.ofDual tX) (OrderDual.ofDual tY) f

/-- Evaluates the topological continuity relation on dual orders. -/
@[simp, grind =]
lemma topologicalDualLift_iff {X Y : Type u} (f : X ⟶ Y)
    (tX : (TopologicalSpace X)ᵒᵈ) (tY : (TopologicalSpace Y)ᵒᵈ) :
    TopologicalDualLift f tX tY ↔
      @Continuous X Y (OrderDual.ofDual tX) (OrderDual.ofDual tY) f :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.TopologicalDualLift` defines a fibered concrete functor over `Type u`
with `OrderDual` topological fibers. -/
theorem isFiberedFunctor_topologicalDualLift :
    IsFiberedFunctor (C := Type u) (Fiber := fun X ↦ (TopologicalSpace X)ᵒᵈ)
      @TopologicalDualLift :=
  (isFiberedFunctor_iff _).mpr ⟨fun X tX ↦ @continuous_id X (OrderDual.ofDual tX),
    fun {X Y Z φ ψ tX tY tZ} hφ hψ ↦
      @Continuous.comp X Y Z (OrderDual.ofDual tX) (OrderDual.ofDual tY) (OrderDual.ofDual tZ)
        φ ψ hψ hφ⟩

/-- On the `OrderDual` fiber `(TopologicalSpace X)ᵒᵈ`, the lattice order is aligned with the
fineness order of `PaperLib.CategoryTheory.TopologicalDualLift`. -/
theorem isAlignedFiberOrder_topologicalDualLift :
    IsAlignedFiberOrder (C := Type u) (Fiber := fun X ↦ (TopologicalSpace X)ᵒᵈ)
      @TopologicalDualLift :=
  (isAlignedFiberOrder_iff _).mpr fun {_} t₁ t₂ ↦
    (fiberCatLe_topologicalLift_iff (OrderDual.ofDual t₂) (OrderDual.ofDual t₁)).symm

/-- For any source `(f i : X → (X_i i, s_i i))` of topological spaces, the infimum
`⨅ i : I, TopologicalSpace.induced (f i) (s_i i)` of induced topologies is the initial lift under
`PaperLib.CategoryTheory.TopologicalLift`. -/
theorem isInitialFiberLift_iInf_induced {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (f : ∀ i : I, X ⟶ X_i i) (s_i : ∀ i : I, TopologicalSpace (X_i i)) :
    IsInitialFiberLift (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift f s_i
      (⨅ i : I, TopologicalSpace.induced (f i) (s_i i)) := by
  refine (isInitialFiberLift_iff _ _ _ _).mpr ⟨fun i ↦ ?_, fun Y tY g hg ↦ ?_⟩
  · rw [topologicalLift_iff, @continuous_iff_le_induced X (X_i i) (f i) _ (s_i i)]
    exact iInf_le (fun j ↦ TopologicalSpace.induced (f j) (s_i j)) i
  · rw [topologicalLift_iff, @continuous_iInf_rng Y X g I tY]
    intro i
    rw [@continuous_iff_le_induced Y X g tY, induced_compose]
    exact (@continuous_iff_le_induced Y (X_i i) (g ≫ f i) tY (s_i i)).mp (hg i)

/-- For any sink `(φ i : (X_i i, s_i i) → X)` of topological spaces, the supremum
`⨆ i : I, TopologicalSpace.coinduced (φ i) (s_i i)` of coinduced topologies is the final lift under
`PaperLib.CategoryTheory.TopologicalLift`. -/
theorem isFinalFiberLift_iSup_coinduced {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (φ : ∀ i : I, X_i i ⟶ X) (s_i : ∀ i : I, TopologicalSpace (X_i i)) :
    IsFinalFiberLift (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift φ s_i
      (⨆ i : I, TopologicalSpace.coinduced (φ i) (s_i i)) := by
  refine (isFinalFiberLift_iff _ _ _ _).mpr ⟨fun i ↦ ?_, fun Y tY ψ hψ ↦ ?_⟩
  · rw [topologicalLift_iff, @continuous_iff_coinduced_le (X_i i) X (φ i) (s_i i)]
    exact le_iSup (fun j ↦ TopologicalSpace.coinduced (φ j) (s_i j)) i
  · rw [topologicalLift_iff, @continuous_iSup_dom X Y ψ I _ tY]
    intro i
    rw [@continuous_iff_coinduced_le X Y ψ _ tY, coinduced_compose]
    exact (@continuous_iff_coinduced_le (X_i i) Y (φ i ≫ ψ) (s_i i) tY).mp (hψ i)

/-- `PaperLib.CategoryTheory.TopologicalLift` admits initial lifts for all sources. -/
theorem hasInitialFiberLifts_topologicalLift :
    HasInitialFiberLifts.{w'} (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift :=
  (hasInitialFiberLifts_iff _).mpr fun _ f s_i ↦
    ⟨⨅ i, TopologicalSpace.induced (f i) (s_i i), isInitialFiberLift_iInf_induced f s_i⟩

/-- `PaperLib.CategoryTheory.TopologicalLift` admits final lifts for all sinks. -/
theorem hasFinalFiberLifts_topologicalLift :
    HasFinalFiberLifts.{w'} (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift := by
  rw [hasFinalFiberLifts_iff]
  exact fun _ φ s_i ↦
    ⟨⨆ i, TopologicalSpace.coinduced (φ i) (s_i i), isFinalFiberLift_iSup_coinduced φ s_i⟩

/-- `PaperLib.CategoryTheory.TopologicalLift` admits single-morphism final lifts. -/
theorem hasSingleFinalFiberLifts_topologicalLift :
    HasSingleFinalFiberLifts (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift :=
  hasFinalFiberLifts_topologicalLift.{0, u}.hasSingleFinalFiberLifts

end ConcreteFiberedInstances

section SeparatingCounterexamples

/-- Strict subset-preimage relation over `Type u` with fiber `Set X`, holding when
`f ⁻¹' t ⊂ s`. -/
def StrictPreimageLift {X Y : Type u} (f : X ⟶ Y) (s : Set X) (t : Set Y) : Prop :=
  f ⁻¹' t ⊂ s

/-- Evaluates the strict subset-preimage continuity relation. -/
@[simp, grind =]
lemma strictPreimageLift_iff {X Y : Type u} (f : X ⟶ Y) (s : Set X) (t : Set Y) :
    StrictPreimageLift f s t ↔ f ⁻¹' t ⊂ s :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.StrictPreimageLift` is closed under morphism composition. -/
theorem StrictPreimageLift.comp {X Y Z : Type u} {f : X ⟶ Y} {g : Y ⟶ Z}
    {s : Set X} {t : Set Y} {w : Set Z}
    (hf : StrictPreimageLift f s t) (hg : StrictPreimageLift g t w) :
    StrictPreimageLift (f ≫ g) s w :=
  ⟨fun _ hx ↦ hf.1 (hg.1 hx), fun hSub ↦ hf.2 fun _ hx ↦ hg.1 (hSub hx)⟩

/-- On `ℕ`, the successor map lifts strictly from `{0, 1}` to `{1}` under
`PaperLib.CategoryTheory.StrictPreimageLift`. -/
theorem strictPreimageLift_succ :
    StrictPreimageLift (TypeCat.ofHom Nat.succ) ({0, 1} : Set ℕ) ({1} : Set ℕ) := by
  refine ⟨fun n hn ↦ ?_, fun hSub ↦ ?_⟩
  · rw [Nat.succ.inj (Set.mem_singleton_iff.mp hn)]
    exact Set.mem_insert 0 {1}
  · have hMem : (1 : ℕ) ∈ Nat.succ ⁻¹' ({1} : Set ℕ) :=
      hSub (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
    exact Nat.one_ne_zero (Nat.succ.inj (Set.mem_singleton_iff.mp hMem))

/-- `PaperLib.CategoryTheory.StrictPreimageLift` is not a fibered concrete functor over `Type u`
because identity morphisms do not lift on `{0, 1} ⊆ ULift.{u} ℕ`. -/
theorem not_isFiberedFunctor_strictPreimageLift :
    ¬ IsFiberedFunctor (C := Type u) (Fiber := Set) StrictPreimageLift := by
  intro h
  exact (lt_irrefl ({ULift.up 0, ULift.up 1} : Set (ULift.{u} ℕ)))
    (h.id (ULift.{u} ℕ) {ULift.up 0, ULift.up 1})

/-- Bounded-difference weight relation over `Type u` with fiber `X → ℕ`, holding when there
exists `C : ℕ` with `wY (f x) ≤ wX x + C` and `wX x ≤ wY (f x) + C` for all `x : X`. -/
def BoundedWeightLift {X Y : Type u} (f : X ⟶ Y) (wX : X → ℕ) (wY : Y → ℕ) : Prop :=
  ∃ C : ℕ, ∀ x : X, wY (f x) ≤ wX x + C ∧ wX x ≤ wY (f x) + C

/-- Evaluates the bounded-difference weight continuity relation. -/
@[grind =]
lemma boundedWeightLift_iff {X Y : Type u} (f : X ⟶ Y) (wX : X → ℕ) (wY : Y → ℕ) :
    BoundedWeightLift f wX wY ↔
      ∃ C : ℕ, ∀ x : X, wY (f x) ≤ wX x + C ∧ wX x ≤ wY (f x) + C :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.BoundedWeightLift` defines a fibered concrete functor over `Type u`.
-/
theorem isFiberedFunctor_boundedWeightLift :
    IsFiberedFunctor (C := Type u) (Fiber := fun X ↦ X → ℕ) BoundedWeightLift := by
  refine (isFiberedFunctor_iff _).mpr
    ⟨fun _ _ ↦ ⟨0, fun _ ↦ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩, ?_⟩
  rintro X Y Z f g w₁ w₂ w₃ ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨C₁ + C₂, fun x ↦ ?_⟩
  have hx₁ := h₁ x
  have hx₂ : w₃ ((f ≫ g) x) ≤ w₂ (f x) + C₂ ∧ w₂ (f x) ≤ w₃ ((f ≫ g) x) + C₂ := h₂ (f x)
  exact ⟨by omega, by omega⟩

/-- `PaperLib.CategoryTheory.BoundedWeightLift` fails on `𝟙 ℕ` between the zero weight and
`fun n ↦ n`. -/
theorem not_boundedWeightLift_id_zero_id :
    ¬ BoundedWeightLift (𝟙 ℕ) (fun _ ↦ 0) (fun n ↦ n) := by
  rintro ⟨C, hC⟩
  have hBound : C + 1 ≤ 0 + C := (hC (C + 1)).1
  rw [Nat.zero_add] at hBound
  exact Nat.not_succ_le_self C hBound

/-- `PaperLib.CategoryTheory.BoundedWeightLift` does not have antisymmetric fibers over `Type u`,
witnessed on `ULift.{u} ℕ` by `w₁ x = x.down` and `w₂ x = x.down + 1`. -/
theorem not_isAntisymmetricFiber_boundedWeightLift :
    ¬ IsAntisymmetricFiber (C := Type u) (Fiber := fun X ↦ X → ℕ) BoundedWeightLift := by
  intro hAnti
  let w₁ : ULift.{u} ℕ → ℕ := fun x ↦ x.down
  let w₂ : ULift.{u} ℕ → ℕ := fun x ↦ x.down + 1
  have h₁₂ : FiberCatLe (C := Type u) (Fiber := fun X ↦ X → ℕ) BoundedWeightLift w₁ w₂ :=
    (fiberCatLe_iff _ _ _).mpr
      ⟨1, fun _ ↦ ⟨Nat.le_refl _, Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)⟩⟩
  have h₂₁ : FiberCatLe (C := Type u) (Fiber := fun X ↦ X → ℕ) BoundedWeightLift w₂ w₁ :=
    (fiberCatLe_iff _ _ _).mpr
      ⟨1, fun _ ↦ ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_succ _), Nat.le_refl _⟩⟩
  have hEq : w₁ (ULift.up 0) = w₂ (ULift.up 0) :=
    congrFun (hAnti.eq_of_fiberCatLe h₁₂ h₂₁) (ULift.up 0)
  exact Nat.zero_ne_one hEq

/-- On `ULift.{u} ℕ`, the identity morphism is not continuous from the indiscrete topology `⊤` to
the discrete topology `⊥`. -/
theorem not_continuous_id_top_bot_ulift_nat :
    ¬ @Continuous (ULift.{u} ℕ) (ULift.{u} ℕ) ⊤ ⊥ (𝟙 (ULift.{u} ℕ)) := by
  intro h
  have hOpen : @IsOpen (ULift.{u} ℕ) ⊤ {ULift.up 0} :=
    @Continuous.isOpen_preimage (ULift.{u} ℕ) (ULift.{u} ℕ) ⊤ ⊥ (𝟙 (ULift.{u} ℕ)) h
      {ULift.up 0} trivial
  rw [@TopologicalSpace.isOpen_top_iff (ULift.{u} ℕ)] at hOpen
  rcases hOpen with hEmpty | hUniv
  · exact Set.notMem_empty (ULift.up 0) (hEmpty ▸ Set.mem_singleton (ULift.up 0))
  · have hMem : ULift.up 1 ∈ ({ULift.up 0} : Set (ULift.{u} ℕ)) := hUniv ▸ Set.mem_univ _
    exact Nat.one_ne_zero (ULift.up.inj (Set.mem_singleton_iff.mp hMem))

/-- Equipped with the coarse-to-fine lattice order `≤` on `TopologicalSpace X` (rather than its
`OrderDual`), `PaperLib.CategoryTheory.TopologicalLift` does not have aligned fiber order. -/
theorem not_isAlignedFiberOrder_topologicalLift :
    ¬ IsAlignedFiberOrder (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift := by
  intro hOrd
  exact not_continuous_id_top_bot_ulift_nat
    ((hOrd.le_iff (L := ULift.{u} ℕ) ⊥ ⊤).mp bot_le)

/-- Under `PaperLib.CategoryTheory.TopologicalLift`, the discrete topology `⊥` on `ULift.{u} ℕ`
is a source lift of the indexed floor-halving source `q x = ULift.up (x.down / 2)`. -/
theorem isSourceFiberLift_divTwo_bot :
    IsSourceFiberLift (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift
      (I := ULift.{w'} ℕ) (X := ULift.{u} ℕ) (X_i := fun _ ↦ ULift.{u} ℕ)
      (fun _ ↦ TypeCat.ofHom (fun x : ULift.{u} ℕ ↦ ULift.up (x.down / 2)))
      (fun _ ↦ (⊥ : TopologicalSpace (ULift.{u} ℕ))) ⊥ :=
  (isSourceFiberLift_iff _ _ _ _).mpr fun _ ↦
    @Continuous.mk (ULift.{u} ℕ) (ULift.{u} ℕ) ⊥ ⊥ _ fun _ _ ↦ trivial

/-- Under `PaperLib.CategoryTheory.TopologicalLift`, the discrete topology `⊥` on `ULift.{u} ℕ`
is not an initial lift of the non-injective source `q x = ULift.up (x.down / 2)` into
`(ULift.{u} ℕ, ⊥)`. -/
theorem not_isInitialFiberLift_divTwo_bot :
    ¬ IsInitialFiberLift (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift
      (I := ULift.{w'} ℕ) (X := ULift.{u} ℕ) (X_i := fun _ ↦ ULift.{u} ℕ)
      (fun _ ↦ TypeCat.ofHom (fun x : ULift.{u} ℕ ↦ ULift.up (x.down / 2)))
      (fun _ ↦ (⊥ : TopologicalSpace (ULift.{u} ℕ))) ⊥ := by
  intro hInit
  let q : ULift.{u} ℕ → ULift.{u} ℕ := fun x ↦ ULift.up (x.down / 2)
  let tInd : TopologicalSpace (ULift.{u} ℕ) := TopologicalSpace.induced q ⊥
  have hCont : @Continuous (ULift.{u} ℕ) (ULift.{u} ℕ) tInd ⊥ (𝟙 (ULift.{u} ℕ)) :=
    hInit.isContinuousLift_of_comp tInd (𝟙 (ULift.{u} ℕ)) fun _ ↦
      (@continuous_iff_le_induced (ULift.{u} ℕ) (ULift.{u} ℕ) q tInd ⊥).mpr le_rfl
  obtain ⟨U, _, hU⟩ :=
    @Continuous.isOpen_preimage (ULift.{u} ℕ) (ULift.{u} ℕ) tInd ⊥ (𝟙 (ULift.{u} ℕ)) hCont
      {ULift.up 0} trivial
  have hPre : q ⁻¹' U = {ULift.up 0} := hU
  have h0q : ULift.up 0 ∈ q ⁻¹' U := hPre.symm ▸ Set.mem_singleton (ULift.up 0)
  have h0 : ULift.up 0 ∈ U := h0q
  have h1 : ULift.up 1 ∈ ({ULift.up 0} : Set (ULift.{u} ℕ)) := hPre ▸ h0
  exact Nat.one_ne_zero (ULift.up.inj (Set.mem_singleton_iff.mp h1))

/-- Under `PaperLib.CategoryTheory.TopologicalLift`, the indiscrete topology `⊤` on `ULift.{u} ℕ`
is a sink lift of the indexed successor sink `σ x = ULift.up (x.down + 1)` from
`(ULift.{u} ℕ, ⊥)`. -/
theorem isSinkFiberLift_succ_top :
    IsSinkFiberLift (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift
      (I := ULift.{w'} ℕ) (L := ULift.{u} ℕ) (L_i := fun _ ↦ ULift.{u} ℕ)
      (fun _ ↦ TypeCat.ofHom (fun x : ULift.{u} ℕ ↦ ULift.up (x.down + 1)))
      (fun _ ↦ (⊥ : TopologicalSpace (ULift.{u} ℕ))) ⊤ :=
  (isSinkFiberLift_iff _ _ _ _).mpr fun _ ↦
    @Continuous.mk (ULift.{u} ℕ) (ULift.{u} ℕ) ⊥ ⊤ _ fun _ _ ↦ trivial

/-- Under `PaperLib.CategoryTheory.TopologicalLift`, the indiscrete topology `⊤` on `ULift.{u} ℕ`
is not a final lift of the successor sink `σ x = ULift.up (x.down + 1)` from
`(ULift.{u} ℕ, ⊥)`. -/
theorem not_isFinalFiberLift_succ_top :
    ¬ IsFinalFiberLift (C := Type u) (Fiber := TopologicalSpace) @TopologicalLift
      (I := ULift.{w'} ℕ) (L := ULift.{u} ℕ) (L_i := fun _ ↦ ULift.{u} ℕ)
      (fun _ ↦ TypeCat.ofHom (fun x : ULift.{u} ℕ ↦ ULift.up (x.down + 1)))
      (fun _ ↦ (⊥ : TopologicalSpace (ULift.{u} ℕ))) ⊤ := by
  intro hFinal
  exact not_continuous_id_top_bot_ulift_nat
    (hFinal.isContinuousLift_of_comp ⊥ (𝟙 (ULift.{u} ℕ)) fun _ ↦
      @Continuous.mk (ULift.{u} ℕ) (ULift.{u} ℕ) ⊥ ⊥ _ fun _ _ ↦ trivial)

/-- The fiber of nonempty proper subsets of a type `X`. -/
@[expose]
def ProperNonemptySet (X : Type u) : Type u :=
  { s : Set X // s.Nonempty ∧ s ≠ Set.univ }

/-- Forward-inclusion continuity relation on `PaperLib.CategoryTheory.ProperNonemptySet`, holding
when `s.val ⊆ f ⁻¹' t.val`. -/
def ProperNonemptyLift {X Y : Type u} (f : X ⟶ Y)
    (s : ProperNonemptySet X) (t : ProperNonemptySet Y) : Prop :=
  s.val ⊆ f ⁻¹' t.val

/-- Evaluates the proper nonempty subset continuity relation. -/
@[simp, grind =]
lemma properNonemptyLift_iff {X Y : Type u} (f : X ⟶ Y)
    (s : ProperNonemptySet X) (t : ProperNonemptySet Y) :
    ProperNonemptyLift f s t ↔ s.val ⊆ f ⁻¹' t.val :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.ProperNonemptyLift` defines a fibered concrete functor over `Type u`.
-/
theorem isFiberedFunctor_properNonemptyLift :
    IsFiberedFunctor (C := Type u) (Fiber := ProperNonemptySet) ProperNonemptyLift :=
  (isFiberedFunctor_iff _).mpr ⟨fun _ _ _ hx ↦ hx, fun hf hg _ hx ↦ hg (hf hx)⟩

/-- `PaperLib.CategoryTheory.ProperNonemptyLift` has antisymmetric fibers over `Type u`. -/
theorem isAntisymmetricFiber_properNonemptyLift :
    IsAntisymmetricFiber (C := Type u) (Fiber := ProperNonemptySet) ProperNonemptyLift := by
  rw [isAntisymmetricFiber_iff]
  intro L s s' h₁ h₂
  rw [fiberCatLe_iff, properNonemptyLift_iff] at h₁ h₂
  exact Subtype.ext (Set.Subset.antisymm h₁ h₂)

/-- The singleton `{ULift.up 0}` as a nonempty proper subset of `ULift.{u} ℕ`. -/
@[expose]
def natZeroProperSet : ProperNonemptySet (ULift.{u} ℕ) :=
  ⟨{ULift.up 0}, ⟨ULift.up 0, Set.mem_singleton _⟩, fun hUniv ↦ by
    have hMem : ULift.up 1 ∈ ({ULift.up 0} : Set (ULift.{u} ℕ)) := hUniv ▸ Set.mem_univ _
    exact Nat.one_ne_zero (ULift.up.inj (Set.mem_singleton_iff.mp hMem))⟩

/-- Evaluates the underlying set of `PaperLib.CategoryTheory.natZeroProperSet`. -/
@[simp, grind =]
lemma natZeroProperSet_val : (natZeroProperSet.{u}).val = {ULift.up 0} :=
  rfl

/-- `PaperLib.CategoryTheory.ProperNonemptyLift` does not admit initial lifts for
`Type w'`-indexed sources, witnessed by the translation family `τ_k(n) = n + k` into
`(ULift.{u} ℕ, {ULift.up 0})`. -/
theorem not_hasInitialFiberLifts_properNonemptyLift :
    ¬ HasInitialFiberLifts.{w' + 1} (C := Type u) (Fiber := ProperNonemptySet)
      ProperNonemptyLift := by
  intro hInit
  obtain ⟨⟨s, ⟨x₀, hx₀⟩, _⟩, hs⟩ := hInit.exists_isInitialFiberLift
    (I := ULift.{w'} ℕ) (X := ULift.{u} ℕ) (fun _ ↦ ULift.{u} ℕ)
    (fun k ↦ TypeCat.ofHom (fun x : ULift.{u} ℕ ↦ ULift.up (x.down + k.down)))
    (fun _ ↦ natZeroProperSet.{u})
  have h1 : ULift.up (x₀.down + 1) ∈ ({ULift.up 0} : Set (ULift.{u} ℕ)) :=
    hs.isContinuousLift_leg (ULift.up 1) hx₀
  exact Nat.succ_ne_zero x₀.down (ULift.up.inj (Set.mem_singleton_iff.mp h1))

/-- `PaperLib.CategoryTheory.ProperNonemptyLift` does not admit final lifts for `Type w'`-indexed
sinks, witnessed by the translation family `τ_k(n) = n + k` out of
`(ULift.{u} ℕ, {ULift.up 0})`. -/
theorem not_hasFinalFiberLifts_properNonemptyLift :
    ¬ HasFinalFiberLifts.{w' + 1} (C := Type u) (Fiber := ProperNonemptySet)
      ProperNonemptyLift := by
  intro hFinal
  obtain ⟨⟨s, _, hNeUniv⟩, hs⟩ := hFinal.exists_isFinalFiberLift
    (I := ULift.{w'} ℕ) (L := ULift.{u} ℕ) (fun _ ↦ ULift.{u} ℕ)
    (fun k ↦ TypeCat.ofHom (fun x : ULift.{u} ℕ ↦ ULift.up (x.down + k.down)))
    (fun _ ↦ natZeroProperSet.{u})
  refine hNeUniv (Set.eq_univ_of_forall fun y ↦ ?_)
  have hk : ULift.up (0 + y.down) ∈ s :=
    hs.isContinuousLift_leg (ULift.up y.down) (Set.mem_singleton (ULift.up 0))
  rwa [Nat.zero_add] at hk

/-- `PaperLib.CategoryTheory.ProperNonemptyLift` does not admit single-morphism final lifts,
witnessed by the truncated predecessor map `x ↦ ULift.up x.down.pred` out of
`{ x : ULift.{u} ℕ | x.down ≠ 0 }`. -/
theorem not_hasSingleFinalFiberLifts_properNonemptyLift :
    ¬ HasSingleFinalFiberLifts (C := Type u) (Fiber := ProperNonemptySet)
      ProperNonemptyLift := by
  intro hSingle
  let sPos : ProperNonemptySet (ULift.{u} ℕ) :=
    ⟨{ x : ULift.{u} ℕ | x.down ≠ 0 }, ⟨ULift.up 1, Nat.one_ne_zero⟩, fun hUniv ↦ by
      have h0 : ULift.up 0 ∈ { x : ULift.{u} ℕ | x.down ≠ 0 } :=
        hUniv.symm ▸ Set.mem_univ (ULift.up 0)
      exact h0 rfl⟩
  obtain ⟨⟨s, _, hNeUniv⟩, hs₁, _⟩ :=
    hSingle.exists_lift (TypeCat.ofHom (fun x : ULift.{u} ℕ ↦ ULift.up x.down.pred)) sPos
  refine hNeUniv (Set.eq_univ_of_forall fun y ↦ ?_)
  exact @hs₁ (ULift.up (y.down + 1)) (Nat.succ_ne_zero y.down)

/-- The fiber of finite subsets of `X`. -/
abbrev FiniteSubset (X : Type u) : Type u :=
  { s : Set X // s.Finite }

/-- Continuity relation on `PaperLib.CategoryTheory.FiniteSubset` holding when
`s.val ⊆ f ⁻¹' t.val`. -/
def FiniteSubsetLift {X Y : Type u} (f : X ⟶ Y)
    (s : FiniteSubset X) (t : FiniteSubset Y) : Prop :=
  s.val ⊆ f ⁻¹' t.val

/-- Evaluates the finite subset continuity relation. -/
@[simp, grind =]
lemma finiteSubsetLift_iff {X Y : Type u} (f : X ⟶ Y)
    (s : FiniteSubset X) (t : FiniteSubset Y) :
    FiniteSubsetLift f s t ↔ s.val ⊆ f ⁻¹' t.val :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.FiniteSubsetLift` defines a fibered concrete functor over `Type u`.
-/
theorem isFiberedFunctor_finiteSubsetLift :
    IsFiberedFunctor (C := Type u) (Fiber := FiniteSubset) FiniteSubsetLift :=
  (isFiberedFunctor_iff _).mpr ⟨fun _ _ _ hx ↦ hx, fun hf hg _ hx ↦ hg (hf hx)⟩

/-- `PaperLib.CategoryTheory.FiniteSubsetLift` admits single-morphism final lifts via finite
direct images `φ '' b.val`. -/
theorem hasSingleFinalFiberLifts_finiteSubsetLift :
    HasSingleFinalFiberLifts (C := Type u) (Fiber := FiniteSubset) FiniteSubsetLift := by
  refine (hasSingleFinalFiberLifts_iff _).mpr fun φ b ↦ ?_
  refine ⟨⟨φ '' b.val, b.property.image φ⟩, Set.subset_preimage_image φ b.val, ?_⟩
  rintro L' s' ψ hψ _ ⟨x, hx, rfl⟩
  exact hψ hx

/-- `PaperLib.CategoryTheory.FiniteSubsetLift` does not admit final lifts for `Type w'`-indexed
sinks, witnessed by the translation family `τ_k(n) = n + k` out of
`(ULift.{u} ℕ, {ULift.up 0})`. -/
theorem not_hasFinalFiberLifts_finiteSubsetLift :
    ¬ HasFinalFiberLifts.{w' + 1} (C := Type u) (Fiber := FiniteSubset) FiniteSubsetLift := by
  intro hFinal
  obtain ⟨⟨s, hsFin⟩, hs⟩ := hFinal.exists_isFinalFiberLift
    (I := ULift.{w'} ℕ) (L := ULift.{u} ℕ) (fun _ ↦ ULift.{u} ℕ)
    (fun k ↦ TypeCat.ofHom (fun x : ULift.{u} ℕ ↦ ULift.up (x.down + k.down)))
    (fun _ ↦ ⟨{ULift.up 0}, Set.finite_singleton (ULift.up 0)⟩)
  have hUniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    have hk : ULift.up (0 + y.down) ∈ s :=
      hs.isContinuousLift_leg (ULift.up y.down) (Set.mem_singleton (ULift.up 0))
    rwa [Nat.zero_add] at hk
  have hInf : (Set.univ : Set (ULift.{u} ℕ)).Infinite :=
    Set.infinite_of_injective_forall_mem (fun m n h ↦ ULift.up.inj h) (fun _ ↦ Set.mem_univ _)
  exact hInf (hUniv ▸ hsFin)

end SeparatingCounterexamples

end PaperLib.CategoryTheory
