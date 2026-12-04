/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.UniformSpace.FuzzyTopology.Basic

import Mathlib.Tactic.Linarith

/-!
# Chang Fuzzy Topological Spaces, Kuratowski Closure, Fuzzy Grills, and Fuzzy Primals

This module develops Chang's category of unit-interval fuzzy topological spaces on a universe `Y`
over `FuzzySet.LFuzzySet unitInterval Y`, Pu and Liu's $q$-neighborhood calculus, the Kuratowski
fuzzy closure correspondence, canonical discrete and indiscrete examples, and the De Morgan duality
between Azad's fuzzy grills and fuzzy primals:

1. **Chang fuzzy topological spaces, closed sets, neighborhoods, and bases**
   (`PaperLib.FuzzyTopology.FuzzyTopologicalSpace`):
   - `PaperLib.FuzzyTopology.FuzzyTopologicalSpace`: open fuzzy set axioms (`⊥`, `⊤`, finite meets,
     arbitrary joins), derived join closure (`isOpen_sup`, `isOpen_iSup`), and closed fuzzy sets
     `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsClosed` via standard complementation.
   - `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsNeighborhood`,
     `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsQNeighborhood`,
     `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsOpenQNeighborhood`, and
     `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsFuzzyBase`: neighborhoods, Pu–Liu
     $q$-neighborhoods, open $q$-neighborhoods (closed under `⊤`, finite meets, and upward grade
     monotonicity), and fuzzy bases.
2. **Fuzzy interior, fuzzy closure, and Kuratowski correspondence**
   (`PaperLib.FuzzyTopology.FuzzyTopologicalSpace.interior`,
   `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.closure`,
   `PaperLib.FuzzyTopology.IsKuratowskiFuzzyClosureOp`,
   `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.ofKuratowski`):
   - Interior and closure API (`interior_le`, `isOpen_interior`, `interior_eq_iff_isOpen`,
     `interior_mono`, `interior_interior`, `interior_bot`, `interior_top`, `interior_inf`,
     `mem_interior_iff_isNeighborhood`, `le_closure`, `isClosed_closure`,
     `closure_eq_iff_isClosed`, `closure_closure`, `closure_bot`, `closure_top`, `closure_sup`,
     `closure_mono`), $q$-neighborhood closure characterizations
     (`mem_closure_iff_forall_isOpenQNeighborhood`, `mem_closure_iff_forall_isQNeighborhood`), and
     interior–closure De Morgan duality (`closure_compl`, `interior_compl`).
   - Kuratowski fuzzy closure operators `PaperLib.FuzzyTopology.IsKuratowskiFuzzyClosureOp`,
     monotonicity, closure instantiation `isKuratowskiFuzzyClosureOp_closure`, induced topology
     `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.ofKuratowski`, and uniqueness
     (`closure_ofKuratowski_eq`, `ofKuratowski_closure`, `eq_ofKuratowski_of_closure_eq`).
   - Canonical discrete and indiscrete Chang fuzzy topologies
     (`PaperLib.FuzzyTopology.FuzzyTopologicalSpace.discrete`,
     `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.indiscrete`).
3. **Azad's fuzzy grills and fuzzy primals** (`PaperLib.FuzzyTopology.FuzzyGrill`,
   `PaperLib.FuzzyTopology.FuzzyPrimal`):
   - `SetLike` structures `PaperLib.FuzzyTopology.FuzzyGrill` and
     `PaperLib.FuzzyTopology.FuzzyPrimal`, `PartialOrder` and `SemilatticeSup` on `FuzzyPrimal`
     (`P₁ ⊔ P₂` via set union), contrapositive characterizations (`FuzzyPrimal.notMem_of_le`,
     `FuzzyPrimal.inf_notMem`, `FuzzyPrimal.notMem_iff`), De Morgan duality equivalence
     `PaperLib.FuzzyTopology.fuzzyGrillEquivFuzzyPrimal : FuzzyGrill Y ≃ FuzzyPrimal Y`, canonical
     constructions (`FuzzyPrimal.trivial`, `FuzzyPrimal.ofPoint`, `FuzzyPrimal.ofCoordLe`), and
     non-closure under binary intersection on nontrivial universes
     (`FuzzyPrimal.exists_inter_not_fuzzyPrimal`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.FuzzyTopology.FuzzyTopologicalSpace`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsClosed`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsNeighborhood`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsQNeighborhood`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsOpenQNeighborhood`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.IsFuzzyBase`: Chang fuzzy topological spaces,
  closed fuzzy sets, neighborhoods, $q$-neighborhoods, and fuzzy bases.
- `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.interior`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.closure`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.mem_closure_iff_forall_isOpenQNeighborhood`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.mem_closure_iff_forall_isQNeighborhood`: fuzzy
  interior, fuzzy closure, and Pu–Liu $q$-neighborhood closure characterizations.
- `PaperLib.FuzzyTopology.IsKuratowskiFuzzyClosureOp`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.ofKuratowski`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.closure_ofKuratowski_eq`: Kuratowski fuzzy closure
  correspondence.
- `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.discrete`,
  `PaperLib.FuzzyTopology.FuzzyTopologicalSpace.indiscrete`: discrete and indiscrete Chang fuzzy
  topologies.
- `PaperLib.FuzzyTopology.FuzzyGrill`, `PaperLib.FuzzyTopology.FuzzyPrimal`,
  `PaperLib.FuzzyTopology.fuzzyGrillEquivFuzzyPrimal`, `PaperLib.FuzzyTopology.FuzzyPrimal.trivial`,
  `PaperLib.FuzzyTopology.FuzzyPrimal.ofPoint`, `PaperLib.FuzzyTopology.FuzzyPrimal.ofCoordLe`,
  `PaperLib.FuzzyTopology.FuzzyPrimal.exists_inter_not_fuzzyPrimal`: Azad's fuzzy grills, fuzzy
  primals, De Morgan duality, and intersection counterexample.

## References

- C. L. Chang, *Fuzzy topological spaces*, J. Math. Anal. Appl. 24 (1968), 182–190,
  DOI `10.1016/0022-247x(68)90057-7`.
- P.-M. Pu and Y.-M. Liu, *Fuzzy topology. I. Neighborhood structure of a fuzzy point and
  Moore-Smith convergence*, J. Math. Anal. Appl. 76 (1980), 571–599,
  DOI `10.1016/0022-247x(80)90048-7`.
- K. K. Azad, *Fuzzy grills and a characterization of fuzzy proximity*, J. Math. Anal. Appl. 79
  (1981), 13–17, DOI `10.1016/0022-247x(81)90003-2`.
- Y.-M. Liu and M.-K. Luo, *Fuzzy Topology*, World Scientific, River Edge, NJ, 1997,
  ISBN `978-981-02-2894-1`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`.

## Tags

fuzzy topology, Chang fuzzy topological space, Kuratowski closure, q-neighborhood, fuzzy grill,
fuzzy primal
-/

public section

namespace PaperLib.FuzzyTopology

open _root_.FuzzySet

/-! ### Chang Fuzzy Topological Spaces, Closed Sets, Neighborhoods, and Bases -/

/-- A Chang fuzzy topological space on a universe `Y`, consisting of a family `opens` of
unit-interval fuzzy sets containing `⊥` and `⊤` and closed under binary meets and arbitrary
suprema. -/
@[ext]
structure FuzzyTopologicalSpace (Y : Type*) where
  /-- The family of open unit-interval fuzzy sets of the space. -/
  opens : Set (LFuzzySet unitInterval Y)
  /-- The bottom fuzzy set `⊥` is open. -/
  bot_mem_opens : ⊥ ∈ opens
  /-- The top fuzzy set `⊤` is open. -/
  top_mem_opens : ⊤ ∈ opens
  /-- Binary meets of open fuzzy sets are open. -/
  inf_mem_opens : ∀ ⦃μ ν⦄, μ ∈ opens → ν ∈ opens → μ ⊓ ν ∈ opens
  /-- Arbitrary suprema of open fuzzy sets are open. -/
  sSup_mem_opens : ∀ ⦃S : Set (LFuzzySet unitInterval Y)⦄,
    (∀ μ ∈ S, μ ∈ opens) → sSup S ∈ opens

namespace FuzzyTopologicalSpace

variable {Y : Type*}

/-- Predicate asserting that a unit-interval fuzzy set `μ` is open in `T`. -/
@[expose] def IsOpen (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) : Prop :=
  μ ∈ T.opens

/-- The bottom fuzzy set `⊥` is open in `T`. -/
theorem isOpen_bot (T : FuzzyTopologicalSpace Y) : T.IsOpen ⊥ :=
  T.bot_mem_opens

/-- The top fuzzy set `⊤` is open in `T`. -/
theorem isOpen_top (T : FuzzyTopologicalSpace Y) : T.IsOpen ⊤ :=
  T.top_mem_opens

/-- Binary meets of open fuzzy sets are open in `T`. -/
theorem isOpen_inf (T : FuzzyTopologicalSpace Y)
    {μ ν : LFuzzySet unitInterval Y} (hμ : T.IsOpen μ) (hν : T.IsOpen ν) :
    T.IsOpen (μ ⊓ ν) :=
  T.inf_mem_opens hμ hν

/-- Arbitrary suprema of open fuzzy sets are open in `T`. -/
theorem isOpen_sSup (T : FuzzyTopologicalSpace Y)
    {S : Set (LFuzzySet unitInterval Y)} (h : ∀ μ ∈ S, T.IsOpen μ) :
    T.IsOpen (sSup S) :=
  T.sSup_mem_opens h

/-- Binary joins of open fuzzy sets are open. -/
theorem isOpen_sup (T : FuzzyTopologicalSpace Y)
    {μ ν : LFuzzySet unitInterval Y} (hμ : T.IsOpen μ) (hν : T.IsOpen ν) :
    T.IsOpen (μ ⊔ ν) := by
  rw [← sSup_pair]
  refine T.isOpen_sSup ?_
  rintro η (rfl | rfl) <;> assumption

/-- Arbitrary indexed suprema of open fuzzy sets are open. -/
theorem isOpen_iSup (T : FuzzyTopologicalSpace Y) {ι : Sort*}
    {μ : ι → LFuzzySet unitInterval Y} (h : ∀ i, T.IsOpen (μ i)) :
    T.IsOpen (⨆ i, μ i) := by
  rw [iSup]
  refine T.isOpen_sSup ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- A unit-interval fuzzy set `μ` is closed in `T` if its standard complement
`PaperLib.FuzzySet.LFuzzySet.compl μ` is open in `T`. -/
@[expose] def IsClosed (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) : Prop :=
  T.IsOpen (PaperLib.FuzzySet.LFuzzySet.compl μ)

/-- Definitional unfolding of `FuzzyTopologicalSpace.IsClosed`. -/
lemma isClosed_def (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    T.IsClosed μ = T.IsOpen (PaperLib.FuzzySet.LFuzzySet.compl μ) := rfl

/-- Characterization of closed fuzzy sets via openness of the complement. -/
@[grind =] lemma isClosed_iff (T : FuzzyTopologicalSpace Y)
    {μ : LFuzzySet unitInterval Y} :
    T.IsClosed μ ↔ T.IsOpen (PaperLib.FuzzySet.LFuzzySet.compl μ) := Iff.rfl

/-- A complement `PaperLib.FuzzySet.LFuzzySet.compl μ` is closed in `T` if and only if `μ` is open
in `T`. -/
theorem isClosed_compl_iff (T : FuzzyTopologicalSpace Y)
    {μ : LFuzzySet unitInterval Y} :
    T.IsClosed (PaperLib.FuzzySet.LFuzzySet.compl μ) ↔ T.IsOpen μ := by
  rw [isClosed_iff, PaperLib.FuzzySet.LFuzzySet.compl_compl]

/-- A complement `PaperLib.FuzzySet.LFuzzySet.compl μ` is open in `T` if and only if `μ` is closed
in `T`. -/
theorem isOpen_compl_iff (T : FuzzyTopologicalSpace Y)
    {μ : LFuzzySet unitInterval Y} :
    T.IsOpen (PaperLib.FuzzySet.LFuzzySet.compl μ) ↔ T.IsClosed μ := Iff.rfl

/-- The bottom fuzzy set `⊥` is closed in `T`. -/
theorem isClosed_bot (T : FuzzyTopologicalSpace Y) : T.IsClosed ⊥ := by
  rw [isClosed_iff, PaperLib.FuzzySet.LFuzzySet.compl_bot]
  exact T.isOpen_top

/-- The top fuzzy set `⊤` is closed in `T`. -/
theorem isClosed_top (T : FuzzyTopologicalSpace Y) : T.IsClosed ⊤ := by
  rw [isClosed_iff, PaperLib.FuzzySet.LFuzzySet.compl_top]
  exact T.isOpen_bot

/-- Binary joins of closed fuzzy sets are closed in `T`. -/
theorem isClosed_sup (T : FuzzyTopologicalSpace Y)
    {μ ν : LFuzzySet unitInterval Y} (hμ : T.IsClosed μ) (hν : T.IsClosed ν) :
    T.IsClosed (μ ⊔ ν) := by
  rw [isClosed_iff, PaperLib.FuzzySet.LFuzzySet.compl_sup]
  exact T.isOpen_inf hμ hν

/-- Arbitrary set infima of closed fuzzy sets are closed in `T`. -/
theorem isClosed_sInf (T : FuzzyTopologicalSpace Y)
    {S : Set (LFuzzySet unitInterval Y)} (h : ∀ μ ∈ S, T.IsClosed μ) :
    T.IsClosed (sInf S) := by
  rw [isClosed_iff, PaperLib.FuzzySet.LFuzzySet.compl_sInf]
  refine T.isOpen_sSup ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact h μ hμ

/-- Arbitrary indexed infima of closed fuzzy sets are closed in `T`. -/
theorem isClosed_iInf (T : FuzzyTopologicalSpace Y) {ι : Sort*}
    {μ : ι → LFuzzySet unitInterval Y} (h : ∀ i, T.IsClosed (μ i)) :
    T.IsClosed (⨅ i, μ i) := by
  rw [isClosed_iff, PaperLib.FuzzySet.LFuzzySet.compl_iInf]
  exact T.isOpen_iSup h

/-- Binary meets of closed fuzzy sets are closed in `T`. -/
theorem isClosed_inf (T : FuzzyTopologicalSpace Y)
    {μ ν : LFuzzySet unitInterval Y} (hμ : T.IsClosed μ) (hν : T.IsClosed ν) :
    T.IsClosed (μ ⊓ ν) := by
  rw [isClosed_iff, PaperLib.FuzzySet.LFuzzySet.compl_inf]
  exact T.isOpen_sup hμ hν

/-- A unit-interval fuzzy set `η` is a fuzzy neighborhood of a fuzzy point `p` in `T` if there
exists an open fuzzy set `μ` with `p ∈ μ` and `μ ≤ η`. -/
@[expose] def IsNeighborhood (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    (η : LFuzzySet unitInterval Y) : Prop :=
  ∃ μ, T.IsOpen μ ∧ p ∈ μ ∧ μ ≤ η

/-- Definitional unfolding of `FuzzyTopologicalSpace.IsNeighborhood`. -/
lemma isNeighborhood_def (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    (η : LFuzzySet unitInterval Y) :
    T.IsNeighborhood p η = ∃ μ, T.IsOpen μ ∧ p ∈ μ ∧ μ ≤ η := rfl

/-- Characterization of fuzzy neighborhoods. -/
lemma isNeighborhood_iff (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    {η : LFuzzySet unitInterval Y} :
    T.IsNeighborhood p η ↔ ∃ μ, T.IsOpen μ ∧ p ∈ μ ∧ μ ≤ η := Iff.rfl

/-- A unit-interval fuzzy set `η` is a fuzzy $q$-neighborhood of a fuzzy point `p` in `T` if
there exists an open fuzzy set `μ` with `p.QuasiCoincident μ` and `μ ≤ η`. -/
@[expose] def IsQNeighborhood (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    (η : LFuzzySet unitInterval Y) : Prop :=
  ∃ μ, T.IsOpen μ ∧ p.QuasiCoincident μ ∧ μ ≤ η

/-- Definitional unfolding of `FuzzyTopologicalSpace.IsQNeighborhood`. -/
lemma isQNeighborhood_def (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    (η : LFuzzySet unitInterval Y) :
    T.IsQNeighborhood p η = ∃ μ, T.IsOpen μ ∧ p.QuasiCoincident μ ∧ μ ≤ η := rfl

/-- Characterization of fuzzy $q$-neighborhoods. -/
lemma isQNeighborhood_iff (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    {η : LFuzzySet unitInterval Y} :
    T.IsQNeighborhood p η ↔ ∃ μ, T.IsOpen μ ∧ p.QuasiCoincident μ ∧ μ ≤ η := Iff.rfl

/-- A unit-interval fuzzy set `μ` is an open $q$-neighborhood of a fuzzy point `p` in `T` if
`μ` is open in `T` and quasi-coincident with `p`. -/
@[expose] def IsOpenQNeighborhood (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    (μ : LFuzzySet unitInterval Y) : Prop :=
  T.IsOpen μ ∧ p.QuasiCoincident μ

/-- Definitional unfolding of `FuzzyTopologicalSpace.IsOpenQNeighborhood`. -/
lemma isOpenQNeighborhood_def (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    (μ : LFuzzySet unitInterval Y) :
    T.IsOpenQNeighborhood p μ = (T.IsOpen μ ∧ p.QuasiCoincident μ) := rfl

/-- Characterization of open $q$-neighborhoods. -/
@[simp, grind =] lemma isOpenQNeighborhood_iff (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    {μ : LFuzzySet unitInterval Y} :
    T.IsOpenQNeighborhood p μ ↔ T.IsOpen μ ∧ p.QuasiCoincident μ := Iff.rfl

/-- The top fuzzy set `⊤` is an open $q$-neighborhood of every fuzzy point. -/
theorem IsOpenQNeighborhood.top (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y) :
    T.IsOpenQNeighborhood p ⊤ :=
  ⟨T.isOpen_top, p.quasiCoincident_top⟩

/-- Binary meets of open $q$-neighborhoods of `p` are open $q$-neighborhoods of `p`. -/
theorem IsOpenQNeighborhood.inf {T : FuzzyTopologicalSpace Y} {p : FuzzyPoint Y}
    {μ ν : LFuzzySet unitInterval Y}
    (hμ : T.IsOpenQNeighborhood p μ) (hν : T.IsOpenQNeighborhood p ν) :
    T.IsOpenQNeighborhood p (μ ⊓ ν) :=
  ⟨T.isOpen_inf hμ.1 hν.1, FuzzyPoint.quasiCoincident_inf_iff.mpr ⟨hμ.2, hν.2⟩⟩

/-- Open $q$-neighborhood membership is preserved when increasing the fuzzy point's grade at
fixed support. -/
theorem IsOpenQNeighborhood.mono_val {T : FuzzyTopologicalSpace Y}
    {p q : FuzzyPoint Y} {μ : LFuzzySet unitInterval Y}
    (hsup : p.support = q.support) (hval : p.val ≤ q.val)
    (hp : T.IsOpenQNeighborhood p μ) : T.IsOpenQNeighborhood q μ :=
  ⟨hp.1, FuzzyPoint.quasiCoincident_mono_val hsup hval hp.2⟩

/-- Alias for `FuzzyTopologicalSpace.IsOpenQNeighborhood.mono_val`. -/
theorem IsOpenQNeighborhood.antitone_val {T : FuzzyTopologicalSpace Y}
    {p q : FuzzyPoint Y} {μ : LFuzzySet unitInterval Y}
    (hsup : p.support = q.support) (hval : p.val ≤ q.val)
    (hp : T.IsOpenQNeighborhood p μ) : T.IsOpenQNeighborhood q μ :=
  IsOpenQNeighborhood.mono_val hsup hval hp

/-- A subfamily `B` of open fuzzy sets is a fuzzy base for `T` if every open $q$-neighborhood
`μ` of any fuzzy point `p` contains a member `β ∈ B` quasi-coincident with `p`. -/
@[expose] def IsFuzzyBase (T : FuzzyTopologicalSpace Y)
    (B : Set (LFuzzySet unitInterval Y)) : Prop :=
  (∀ β ∈ B, T.IsOpen β) ∧
    ∀ (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y),
      T.IsOpenQNeighborhood p μ → ∃ β ∈ B, p.QuasiCoincident β ∧ β ≤ μ

/-- Definitional unfolding of `FuzzyTopologicalSpace.IsFuzzyBase`. -/
lemma isFuzzyBase_def (T : FuzzyTopologicalSpace Y)
    (B : Set (LFuzzySet unitInterval Y)) :
    T.IsFuzzyBase B = ((∀ β ∈ B, T.IsOpen β) ∧
      ∀ (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y),
        T.IsOpenQNeighborhood p μ → ∃ β ∈ B, p.QuasiCoincident β ∧ β ≤ μ) := rfl

/-- Characterization of fuzzy bases via open $q$-neighborhoods. -/
lemma isFuzzyBase_iff (T : FuzzyTopologicalSpace Y)
    {B : Set (LFuzzySet unitInterval Y)} :
    T.IsFuzzyBase B ↔ (∀ β ∈ B, T.IsOpen β) ∧
      ∀ (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y),
        T.IsOpenQNeighborhood p μ → ∃ β ∈ B, p.QuasiCoincident β ∧ β ≤ μ := Iff.rfl

/-- Equivalent characterization of fuzzy bases: `B` consists of open fuzzy sets and every open
fuzzy set `μ` equals `sSup {β ∈ B | β ≤ μ}`. -/
theorem isFuzzyBase_iff_eq_sSup (T : FuzzyTopologicalSpace Y)
    {B : Set (LFuzzySet unitInterval Y)} :
    T.IsFuzzyBase B ↔
      (∀ β ∈ B, T.IsOpen β) ∧ ∀ μ, T.IsOpen μ → μ = sSup {β ∈ B | β ≤ μ} := by
  refine ⟨fun ⟨hB, hq⟩ ↦ ⟨hB, fun μ hμ ↦ le_antisymm ?_ (sSup_le fun _ h ↦ h.2)⟩,
    fun ⟨hB, hsup⟩ ↦ ⟨hB, fun p μ ⟨hμ, hp⟩ ↦ ?_⟩⟩
  · by_contra hle
    rw [_root_.FuzzySet.LFuzzySet.le_iff] at hle
    push Not at hle
    obtain ⟨y, hy⟩ := hle
    set s := (sSup {β ∈ B | β ≤ μ}) y
    have hs1 : (s : ℝ) < 1 := lt_of_lt_of_le hy (μ y).2.2
    let p := FuzzyPoint.mk' y (1 - s) (sub_pos.mpr hs1) (sub_le_self _ s.2.1)
    have hpμ : p.QuasiCoincident μ := by
      rw [FuzzyPoint.quasiCoincident_iff, FuzzyPoint.mk'_support, FuzzyPoint.coe_mk'_val]
      have hyR : (s : ℝ) < μ y := hy
      linarith
    obtain ⟨β, hβB, hpβ, hβμ⟩ := hq p μ ⟨hμ, hpμ⟩
    have hβs : (β y : ℝ) ≤ s :=
      (le_sSup ⟨hβB, hβμ⟩ : β ≤ sSup {β' ∈ B | β' ≤ μ}) y
    rw [FuzzyPoint.quasiCoincident_iff, FuzzyPoint.mk'_support, FuzzyPoint.coe_mk'_val] at hpβ
    linarith
  · have hμeq : μ = sSup {β ∈ B | β ≤ μ} := hsup μ hμ
    rw [FuzzyPoint.quasiCoincident_iff] at hp
    have hlt : unitInterval.symm p.val < (sSup {β ∈ B | β ≤ μ}) p.support := by
      rw [← hμeq, ← Subtype.coe_lt_coe, unitInterval.coe_symm_eq]
      linarith
    rw [_root_.FuzzySet.LFuzzySet.sSup_apply, lt_sSup_iff] at hlt
    obtain ⟨_, ⟨β, ⟨hβB, hβμ⟩, rfl⟩, hβlt⟩ := hlt
    refine ⟨β, hβB, ?_, hβμ⟩
    rw [← Subtype.coe_lt_coe, unitInterval.coe_symm_eq] at hβlt
    rw [FuzzyPoint.quasiCoincident_iff]
    linarith

/-! ### Fuzzy Interior and Fuzzy Closure -/

/-- The fuzzy interior `T.interior μ` of a unit-interval fuzzy set `μ`, defined as the supremum
of all open fuzzy sets contained in `μ`. -/
@[expose] noncomputable def interior (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    LFuzzySet unitInterval Y :=
  sSup {η | T.IsOpen η ∧ η ≤ μ}

/-- Definitional unfolding of `FuzzyTopologicalSpace.interior`. -/
lemma interior_def (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    T.interior μ = sSup {η | T.IsOpen η ∧ η ≤ μ} := rfl

/-- The fuzzy closure `T.closure μ` of a unit-interval fuzzy set `μ`, defined as the infimum of
all closed fuzzy sets containing `μ`. -/
@[expose] noncomputable def closure (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    LFuzzySet unitInterval Y :=
  sInf {ν | T.IsClosed ν ∧ μ ≤ ν}

/-- Definitional unfolding of `FuzzyTopologicalSpace.closure`. -/
lemma closure_def (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    T.closure μ = sInf {ν | T.IsClosed ν ∧ μ ≤ ν} := rfl

/-- The fuzzy interior of `μ` is contained in `μ`. -/
theorem interior_le (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    T.interior μ ≤ μ :=
  sSup_le fun _ h ↦ h.2

/-- The fuzzy interior of any fuzzy set is open in `T`. -/
theorem isOpen_interior (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    T.IsOpen (T.interior μ) :=
  T.isOpen_sSup fun _ h ↦ h.1

/-- Any open fuzzy set contained in `μ` is contained in `T.interior μ`. -/
theorem le_interior {T : FuzzyTopologicalSpace Y} {η μ : LFuzzySet unitInterval Y}
    (hη : T.IsOpen η) (hle : η ≤ μ) : η ≤ T.interior μ :=
  le_sSup ⟨hη, hle⟩

/-- A fuzzy set `μ` is open in `T` if and only if `T.interior μ = μ`. -/
theorem interior_eq_iff_isOpen (T : FuzzyTopologicalSpace Y)
    {μ : LFuzzySet unitInterval Y} :
    T.interior μ = μ ↔ T.IsOpen μ :=
  ⟨fun h ↦ h ▸ T.isOpen_interior μ,
    fun h ↦ le_antisymm (T.interior_le μ) (le_sSup ⟨h, le_rfl⟩)⟩

/-- Fuzzy interior is monotone with respect to pointwise inclusion. -/
theorem interior_mono (T : FuzzyTopologicalSpace Y)
    {μ ν : LFuzzySet unitInterval Y} (h : μ ≤ ν) :
    T.interior μ ≤ T.interior ν :=
  sSup_le fun _ ⟨hη, hle⟩ ↦ le_sSup ⟨hη, hle.trans h⟩

/-- Fuzzy interior is idempotent: `T.interior (T.interior μ) = T.interior μ`. -/
@[simp] theorem interior_interior (T : FuzzyTopologicalSpace Y)
    (μ : LFuzzySet unitInterval Y) :
    T.interior (T.interior μ) = T.interior μ :=
  (T.interior_eq_iff_isOpen).mpr (T.isOpen_interior μ)

/-- The fuzzy interior of `⊥` is `⊥`. -/
@[simp] theorem interior_bot (T : FuzzyTopologicalSpace Y) : T.interior ⊥ = ⊥ :=
  (T.interior_eq_iff_isOpen).mpr T.isOpen_bot

/-- The fuzzy interior of `⊤` is `⊤`. -/
@[simp] theorem interior_top (T : FuzzyTopologicalSpace Y) : T.interior ⊤ = ⊤ :=
  (T.interior_eq_iff_isOpen).mpr T.isOpen_top

/-- Fuzzy interior distributes over binary meets. -/
theorem interior_inf (T : FuzzyTopologicalSpace Y)
    (μ ν : LFuzzySet unitInterval Y) :
    T.interior (μ ⊓ ν) = T.interior μ ⊓ T.interior ν :=
  le_antisymm
    (le_inf (T.interior_mono inf_le_left) (T.interior_mono inf_le_right))
    (le_sSup ⟨T.isOpen_inf (T.isOpen_interior μ) (T.isOpen_interior ν),
      le_inf (inf_le_left.trans (T.interior_le μ)) (inf_le_right.trans (T.interior_le ν))⟩)

/-- A fuzzy point `p` belongs to `T.interior η` if and only if `η` is a fuzzy neighborhood of
`p` in `T`. -/
theorem mem_interior_iff_isNeighborhood (T : FuzzyTopologicalSpace Y) (p : FuzzyPoint Y)
    (η : LFuzzySet unitInterval Y) :
    p ∈ T.interior η ↔ T.IsNeighborhood p η :=
  ⟨fun hp ↦ ⟨T.interior η, T.isOpen_interior η, hp, T.interior_le η⟩,
    fun ⟨_, hμ, hp, hle⟩ ↦ FuzzyPoint.mem_of_le hp (le_sSup ⟨hμ, hle⟩)⟩

/-- Every fuzzy set `μ` is contained in its fuzzy closure `T.closure μ`. -/
theorem le_closure (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    μ ≤ T.closure μ :=
  le_sInf fun _ h ↦ h.2

/-- The fuzzy closure of any fuzzy set is closed in `T`. -/
theorem isClosed_closure (T : FuzzyTopologicalSpace Y) (μ : LFuzzySet unitInterval Y) :
    T.IsClosed (T.closure μ) :=
  T.isClosed_sInf fun _ h ↦ h.1

/-- Any closed fuzzy set containing `μ` contains `T.closure μ`. -/
theorem closure_le {T : FuzzyTopologicalSpace Y} {μ ν : LFuzzySet unitInterval Y}
    (hν : T.IsClosed ν) (hle : μ ≤ ν) : T.closure μ ≤ ν :=
  sInf_le ⟨hν, hle⟩

/-- A fuzzy set `μ` is closed in `T` if and only if `T.closure μ = μ`. -/
theorem closure_eq_iff_isClosed (T : FuzzyTopologicalSpace Y)
    {μ : LFuzzySet unitInterval Y} :
    T.closure μ = μ ↔ T.IsClosed μ :=
  ⟨fun h ↦ h ▸ T.isClosed_closure μ,
    fun h ↦ le_antisymm (sInf_le ⟨h, le_rfl⟩) (T.le_closure μ)⟩

/-- Fuzzy closure is idempotent: `T.closure (T.closure μ) = T.closure μ`. -/
@[simp] theorem closure_closure (T : FuzzyTopologicalSpace Y)
    (μ : LFuzzySet unitInterval Y) :
    T.closure (T.closure μ) = T.closure μ :=
  (T.closure_eq_iff_isClosed).mpr (T.isClosed_closure μ)

/-- The fuzzy closure of `⊥` is `⊥`. -/
@[simp] theorem closure_bot (T : FuzzyTopologicalSpace Y) : T.closure ⊥ = ⊥ :=
  (T.closure_eq_iff_isClosed).mpr T.isClosed_bot

/-- The fuzzy closure of `⊤` is `⊤`. -/
@[simp] theorem closure_top (T : FuzzyTopologicalSpace Y) : T.closure ⊤ = ⊤ :=
  (T.closure_eq_iff_isClosed).mpr T.isClosed_top

/-- Fuzzy closure is monotone with respect to pointwise inclusion. -/
theorem closure_mono (T : FuzzyTopologicalSpace Y)
    {μ ν : LFuzzySet unitInterval Y} (h : μ ≤ ν) :
    T.closure μ ≤ T.closure ν :=
  le_sInf fun _ ⟨hκ, hle⟩ ↦ sInf_le ⟨hκ, h.trans hle⟩

/-- Fuzzy closure distributes over binary joins. -/
theorem closure_sup (T : FuzzyTopologicalSpace Y)
    (μ ν : LFuzzySet unitInterval Y) :
    T.closure (μ ⊔ ν) = T.closure μ ⊔ T.closure ν :=
  le_antisymm
    (sInf_le ⟨T.isClosed_sup (T.isClosed_closure μ) (T.isClosed_closure ν),
      sup_le ((T.le_closure μ).trans le_sup_left) ((T.le_closure ν).trans le_sup_right)⟩)
    (sup_le (T.closure_mono le_sup_left) (T.closure_mono le_sup_right))

/-- Pu–Liu characterization of fuzzy closure: a fuzzy point `p` belongs to `T.closure μ` if and
only if every open $q$-neighborhood of `p` is quasi-coincident with `μ`. -/
theorem mem_closure_iff_forall_isOpenQNeighborhood (T : FuzzyTopologicalSpace Y)
    (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y) :
    p ∈ T.closure μ ↔
      ∀ η, T.IsOpenQNeighborhood p η → PaperLib.FuzzySet.LFuzzySet.QuasiCoincident η μ := by
  refine ⟨fun hp η ⟨hη, hpη⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnq
    have hnq' : ¬ PaperLib.FuzzySet.LFuzzySet.QuasiCoincident μ
        (PaperLib.FuzzySet.LFuzzySet.compl (PaperLib.FuzzySet.LFuzzySet.compl η)) := by
      rwa [PaperLib.FuzzySet.LFuzzySet.compl_compl,
        PaperLib.FuzzySet.LFuzzySet.quasiCoincident_symm]
    rw [← PaperLib.FuzzySet.LFuzzySet.le_iff_not_quasiCoincident_compl] at hnq'
    have hcl : T.closure μ ≤ PaperLib.FuzzySet.LFuzzySet.compl η :=
      sInf_le ⟨(T.isClosed_compl_iff).mpr hη, hnq'⟩
    exact (FuzzyPoint.quasiCoincident_iff_not_mem_compl.mp hpη) (FuzzyPoint.mem_of_le hp hcl)
  · rw [FuzzyPoint.mem_iff, closure_def, _root_.FuzzySet.LFuzzySet.sInf_apply]
    refine le_sInf ?_
    rintro _ ⟨ν, ⟨hν, hμν⟩, rfl⟩
    rw [← FuzzyPoint.mem_iff, FuzzyPoint.mem_iff_not_quasiCoincident_compl]
    intro hpν
    have hq : PaperLib.FuzzySet.LFuzzySet.QuasiCoincident
        (PaperLib.FuzzySet.LFuzzySet.compl ν) μ :=
      h (PaperLib.FuzzySet.LFuzzySet.compl ν) ⟨hν, hpν⟩
    rw [PaperLib.FuzzySet.LFuzzySet.quasiCoincident_symm] at hq
    exact (PaperLib.FuzzySet.LFuzzySet.le_iff_not_quasiCoincident_compl.mp hμν) hq

/-- A fuzzy point `p` belongs to `T.closure μ` if and only if every fuzzy $q$-neighborhood of
`p` is quasi-coincident with `μ`. -/
theorem mem_closure_iff_forall_isQNeighborhood (T : FuzzyTopologicalSpace Y)
    (p : FuzzyPoint Y) (μ : LFuzzySet unitInterval Y) :
    p ∈ T.closure μ ↔
      ∀ η, T.IsQNeighborhood p η → PaperLib.FuzzySet.LFuzzySet.QuasiCoincident η μ := by
  rw [T.mem_closure_iff_forall_isOpenQNeighborhood p μ]
  refine ⟨fun h η ⟨ν, hν, hpν, hle⟩ ↦ (h ν ⟨hν, hpν⟩).mono hle le_rfl,
    fun h η hη ↦ h η ⟨η, hη.1, hη.2, le_rfl⟩⟩

/-- Interior–closure De Morgan duality: the closure of the complement equals the complement of
the interior. -/
theorem closure_compl (T : FuzzyTopologicalSpace Y)
    (μ : LFuzzySet unitInterval Y) :
    T.closure (PaperLib.FuzzySet.LFuzzySet.compl μ) =
      PaperLib.FuzzySet.LFuzzySet.compl (T.interior μ) := by
  rw [closure_def, interior_def, PaperLib.FuzzySet.LFuzzySet.compl_sSup]
  congr 1
  ext ν
  refine ⟨fun ⟨hν, hle⟩ ↦
      ⟨PaperLib.FuzzySet.LFuzzySet.compl ν, ⟨hν, ?_⟩,
        PaperLib.FuzzySet.LFuzzySet.compl_compl ν⟩,
    fun ⟨η, ⟨hη, hle⟩, hEq⟩ ↦ hEq ▸ ⟨(T.isClosed_compl_iff).mpr hη,
      PaperLib.FuzzySet.LFuzzySet.compl_antitone hle⟩⟩
  rw [← PaperLib.FuzzySet.LFuzzySet.compl_compl μ]
  exact PaperLib.FuzzySet.LFuzzySet.compl_antitone hle

/-- Closure–interior De Morgan duality: the interior of the complement equals the complement of
the closure. -/
theorem interior_compl (T : FuzzyTopologicalSpace Y)
    (μ : LFuzzySet unitInterval Y) :
    T.interior (PaperLib.FuzzySet.LFuzzySet.compl μ) =
      PaperLib.FuzzySet.LFuzzySet.compl (T.closure μ) := by
  have h := T.closure_compl (PaperLib.FuzzySet.LFuzzySet.compl μ)
  rw [PaperLib.FuzzySet.LFuzzySet.compl_compl] at h
  rw [h, PaperLib.FuzzySet.LFuzzySet.compl_compl]

end FuzzyTopologicalSpace

/-! ### Kuratowski Fuzzy Closure Operators -/

section Kuratowski

variable {Y : Type*}

/-- A Kuratowski fuzzy closure operator on `Y` is a self-map `c` of unit-interval fuzzy sets
preserving `⊥`, extensive (`μ ≤ c μ`), preserving binary joins (`c (μ ⊔ ν) = c μ ⊔ c ν`),
and idempotent (`c (c μ) = c μ`). -/
@[expose] def IsKuratowskiFuzzyClosureOp
    (c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y) : Prop :=
  c ⊥ = ⊥ ∧ (∀ μ, μ ≤ c μ) ∧ (∀ μ ν, c (μ ⊔ ν) = c μ ⊔ c ν) ∧ (∀ μ, c (c μ) = c μ)

/-- Definitional unfolding of `IsKuratowskiFuzzyClosureOp`. -/
lemma isKuratowskiFuzzyClosureOp_def
    (c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y) :
    IsKuratowskiFuzzyClosureOp c =
      (c ⊥ = ⊥ ∧ (∀ μ, μ ≤ c μ) ∧ (∀ μ ν, c (μ ⊔ ν) = c μ ⊔ c ν) ∧ (∀ μ, c (c μ) = c μ)) :=
  rfl

/-- Characterization of Kuratowski fuzzy closure operators. -/
lemma isKuratowskiFuzzyClosureOp_iff
    {c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y} :
    IsKuratowskiFuzzyClosureOp c ↔
      c ⊥ = ⊥ ∧ (∀ μ, μ ≤ c μ) ∧ (∀ μ ν, c (μ ⊔ ν) = c μ ⊔ c ν) ∧ (∀ μ, c (c μ) = c μ) :=
  Iff.rfl

/-- Every Kuratowski fuzzy closure operator is monotone. -/
theorem IsKuratowskiFuzzyClosureOp.mono
    {c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y}
    (hc : IsKuratowskiFuzzyClosureOp c) : Monotone c := by
  intro μ ν h
  calc c μ ≤ c μ ⊔ c ν := le_sup_left
    _ = c (μ ⊔ ν) := (hc.2.2.1 μ ν).symm
    _ = c ν := by rw [sup_eq_right.mpr h]

/-- The fuzzy closure operator `T.closure` of any Chang fuzzy topological space `T` is a
Kuratowski fuzzy closure operator. -/
theorem isKuratowskiFuzzyClosureOp_closure (T : FuzzyTopologicalSpace Y) :
    IsKuratowskiFuzzyClosureOp T.closure :=
  ⟨T.closure_bot, T.le_closure, T.closure_sup, T.closure_closure⟩

end Kuratowski

namespace FuzzyTopologicalSpace

variable {Y : Type*}

/-- Construct the Chang fuzzy topological space induced by a Kuratowski fuzzy closure operator
`c`, declaring `μ` open when
`c (PaperLib.FuzzySet.LFuzzySet.compl μ) = PaperLib.FuzzySet.LFuzzySet.compl μ`. -/
def ofKuratowski
    (c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y)
    (hc : IsKuratowskiFuzzyClosureOp c) : FuzzyTopologicalSpace Y where
  opens := {μ | c (PaperLib.FuzzySet.LFuzzySet.compl μ) = PaperLib.FuzzySet.LFuzzySet.compl μ}
  bot_mem_opens := by
    change c (PaperLib.FuzzySet.LFuzzySet.compl ⊥) = PaperLib.FuzzySet.LFuzzySet.compl ⊥
    rw [PaperLib.FuzzySet.LFuzzySet.compl_bot]
    exact le_antisymm le_top (hc.2.1 ⊤)
  top_mem_opens := by
    change c (PaperLib.FuzzySet.LFuzzySet.compl ⊤) = PaperLib.FuzzySet.LFuzzySet.compl ⊤
    rw [PaperLib.FuzzySet.LFuzzySet.compl_top]
    exact hc.1
  inf_mem_opens := by
    intro μ ν hμ hν
    change c (PaperLib.FuzzySet.LFuzzySet.compl (μ ⊓ ν)) =
      PaperLib.FuzzySet.LFuzzySet.compl (μ ⊓ ν)
    rw [PaperLib.FuzzySet.LFuzzySet.compl_inf, hc.2.2.1, hμ, hν]
  sSup_mem_opens := by
    intro S hS
    change c (PaperLib.FuzzySet.LFuzzySet.compl (sSup S)) =
      PaperLib.FuzzySet.LFuzzySet.compl (sSup S)
    rw [PaperLib.FuzzySet.LFuzzySet.compl_sSup]
    refine le_antisymm (le_sInf ?_) (hc.2.1 _)
    rintro _ ⟨μ, hμ, rfl⟩
    have hle : sInf (PaperLib.FuzzySet.LFuzzySet.compl '' S) ≤
        PaperLib.FuzzySet.LFuzzySet.compl μ :=
      sInf_le ⟨μ, hμ, rfl⟩
    exact (hc.mono hle).trans (hS μ hμ).le

/-- Openness in `ofKuratowski c hc` is characterized by
`c (PaperLib.FuzzySet.LFuzzySet.compl μ) = PaperLib.FuzzySet.LFuzzySet.compl μ`. -/
@[simp, grind =] theorem isOpen_ofKuratowski_iff
    (c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y)
    (hc : IsKuratowskiFuzzyClosureOp c) (μ : LFuzzySet unitInterval Y) :
    (ofKuratowski c hc).IsOpen μ ↔
      c (PaperLib.FuzzySet.LFuzzySet.compl μ) = PaperLib.FuzzySet.LFuzzySet.compl μ := Iff.rfl

/-- Closedness in `ofKuratowski c hc` is characterized by `c μ = μ`. -/
@[grind =] theorem isClosed_ofKuratowski_iff
    (c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y)
    (hc : IsKuratowskiFuzzyClosureOp c) (μ : LFuzzySet unitInterval Y) :
    (ofKuratowski c hc).IsClosed μ ↔ c μ = μ := by
  rw [isClosed_iff, isOpen_ofKuratowski_iff, PaperLib.FuzzySet.LFuzzySet.compl_compl]

/-- The fuzzy closure operator of `ofKuratowski c hc` coincides with `c`. -/
theorem closure_ofKuratowski_eq
    (c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y)
    (hc : IsKuratowskiFuzzyClosureOp c) (μ : LFuzzySet unitInterval Y) :
    (ofKuratowski c hc).closure μ = c μ :=
  le_antisymm
    (sInf_le ⟨(isClosed_ofKuratowski_iff c hc (c μ)).mpr (hc.2.2.2 μ), hc.2.1 μ⟩)
    (le_sInf fun ν ⟨hν, hle⟩ ↦
      (hc.mono hle).trans ((isClosed_ofKuratowski_iff c hc ν).mp hν).le)

/-- Recovering a Chang fuzzy topological space `T` from `T.closure` via `ofKuratowski`. -/
@[simp] theorem ofKuratowski_closure (T : FuzzyTopologicalSpace Y) :
    ofKuratowski T.closure (isKuratowskiFuzzyClosureOp_closure T) = T := by
  ext μ
  change (ofKuratowski T.closure (isKuratowskiFuzzyClosureOp_closure T)).IsOpen μ ↔ T.IsOpen μ
  rw [isOpen_ofKuratowski_iff, T.closure_eq_iff_isClosed, T.isClosed_compl_iff]

/-- Uniqueness in the Kuratowski fuzzy closure correspondence: any Chang fuzzy topological space
whose closure operator equals `c` coincides with `ofKuratowski c hc`. -/
theorem eq_ofKuratowski_of_closure_eq (T : FuzzyTopologicalSpace Y)
    (c : LFuzzySet unitInterval Y → LFuzzySet unitInterval Y)
    (hc : IsKuratowskiFuzzyClosureOp c) (h : T.closure = c) :
    T = ofKuratowski c hc := by
  ext μ
  change T.IsOpen μ ↔ (ofKuratowski c hc).IsOpen μ
  rw [isOpen_ofKuratowski_iff, ← h, T.closure_eq_iff_isClosed, T.isClosed_compl_iff]

/-! ### Discrete and Indiscrete Chang Fuzzy Topological Spaces -/

/-- The discrete Chang fuzzy topological space on `Y`, in which every unit-interval fuzzy set is
open. -/
@[expose] def discrete (Y : Type*) : FuzzyTopologicalSpace Y where
  opens := Set.univ
  bot_mem_opens := trivial
  top_mem_opens := trivial
  inf_mem_opens _ _ _ _ := trivial
  sSup_mem_opens _ _ := trivial

/-- Every unit-interval fuzzy set is open in the discrete Chang fuzzy topology. -/
@[simp] theorem isOpen_discrete (μ : LFuzzySet unitInterval Y) :
    (discrete Y).IsOpen μ := trivial

/-- Every unit-interval fuzzy set is closed in the discrete Chang fuzzy topology. -/
theorem isClosed_discrete (μ : LFuzzySet unitInterval Y) :
    (discrete Y).IsClosed μ := trivial

/-- In the discrete Chang fuzzy topology, every fuzzy set equals its own closure. -/
@[simp] theorem closure_discrete (μ : LFuzzySet unitInterval Y) :
    (discrete Y).closure μ = μ :=
  ((discrete Y).closure_eq_iff_isClosed).mpr trivial

/-- The indiscrete Chang fuzzy topological space on `Y`, whose only open fuzzy sets are `⊥` and
`⊤`. -/
def indiscrete (Y : Type*) : FuzzyTopologicalSpace Y where
  opens := {μ | μ = ⊥ ∨ μ = ⊤}
  bot_mem_opens := Or.inl rfl
  top_mem_opens := Or.inr rfl
  inf_mem_opens := by
    rintro μ ν (rfl | rfl) (rfl | rfl)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (inf_bot_eq _)
    · exact Or.inr (top_inf_eq _)
  sSup_mem_opens := by
    intro S hS
    by_cases htop : (⊤ : LFuzzySet unitInterval Y) ∈ S
    · exact Or.inr (top_le_iff.mp (le_sSup htop))
    · refine Or.inl (le_bot_iff.mp (sSup_le fun μ hμ ↦ ?_))
      rcases hS μ hμ with rfl | rfl
      · exact le_rfl
      · exact False.elim (htop hμ)

/-- Inhabited instance on `FuzzyTopologicalSpace Y` witnessed by `indiscrete Y`. -/
instance instInhabited (Y : Type*) : Inhabited (FuzzyTopologicalSpace Y) :=
  ⟨indiscrete Y⟩

/-- Characterization of open fuzzy sets in the indiscrete Chang fuzzy topology. -/
theorem isOpen_indiscrete_iff (μ : LFuzzySet unitInterval Y) :
    (indiscrete Y).IsOpen μ ↔ μ = ⊥ ∨ μ = ⊤ := Iff.rfl

/-- Characterization of closed fuzzy sets in the indiscrete Chang fuzzy topology. -/
theorem isClosed_indiscrete_iff (μ : LFuzzySet unitInterval Y) :
    (indiscrete Y).IsClosed μ ↔ μ = ⊥ ∨ μ = ⊤ := by
  rw [isClosed_iff, isOpen_indiscrete_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · exact Or.inr (by
        rw [← PaperLib.FuzzySet.LFuzzySet.compl_compl μ, h,
          PaperLib.FuzzySet.LFuzzySet.compl_bot])
    · exact Or.inl (by
        rw [← PaperLib.FuzzySet.LFuzzySet.compl_compl μ, h,
          PaperLib.FuzzySet.LFuzzySet.compl_top])
  · rcases h with rfl | rfl
    · exact Or.inr PaperLib.FuzzySet.LFuzzySet.compl_bot
    · exact Or.inl PaperLib.FuzzySet.LFuzzySet.compl_top

/-- In the indiscrete Chang fuzzy topology, `⊤` is the unique open $q$-neighborhood of any
fuzzy point `p`. -/
theorem isOpenQNeighborhood_indiscrete_iff (p : FuzzyPoint Y)
    (μ : LFuzzySet unitInterval Y) :
    (indiscrete Y).IsOpenQNeighborhood p μ ↔ μ = ⊤ := by
  rw [isOpenQNeighborhood_iff]
  refine ⟨fun ⟨hopen, hq⟩ ↦ ?_, ?_⟩
  · rcases hopen with rfl | rfl
    · exact False.elim (p.not_quasiCoincident_bot hq)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, p.quasiCoincident_top⟩

/-- In the indiscrete Chang fuzzy topology, the closure of `⊥` is `⊥` and the closure of every
nonzero fuzzy set is `⊤`. -/
theorem closure_indiscrete (μ : LFuzzySet unitInterval Y) :
    (indiscrete Y).closure μ = by classical exact if μ = ⊥ then ⊥ else ⊤ := by
  classical
  split_ifs with hμ
  · subst hμ
    exact (indiscrete Y).closure_bot
  · refine PaperLib.FuzzySet.LFuzzySet.ext_fuzzyPoint fun p ↦ ?_
    simp only [FuzzyPoint.mem_top, iff_true]
    rw [(indiscrete Y).mem_closure_iff_forall_isOpenQNeighborhood]
    rintro η hη
    rw [isOpenQNeighborhood_indiscrete_iff] at hη
    subst hη
    have hne : ∃ y, μ y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hμ (_root_.FuzzySet.LFuzzySet.ext (funext hall))
    obtain ⟨y, hy⟩ := hne
    have hypos : (0 : ℝ) < μ y := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hy)
    rw [PaperLib.FuzzySet.LFuzzySet.quasiCoincident_iff]
    refine ⟨y, ?_⟩
    rw [_root_.FuzzySet.LFuzzySet.top_apply, Set.Icc.coe_top]
    linarith

/-- In the indiscrete Chang fuzzy topology, every nonzero fuzzy set has closure `⊤`. -/
theorem closure_indiscrete_of_ne_bot {μ : LFuzzySet unitInterval Y} (hμ : μ ≠ ⊥) :
    (indiscrete Y).closure μ = ⊤ := by
  classical
  rw [closure_indiscrete]
  split_ifs with h
  · exact False.elim (hμ h)
  · rfl

end FuzzyTopologicalSpace

/-! ### Azad's Fuzzy Grills and Fuzzy Primals -/

/-- Azad's fuzzy grill on a universe `Y`: a family of unit-interval fuzzy sets excluding `⊥`,
upward closed under pointwise inclusion, and prime with respect to binary joins. -/
@[ext]
structure FuzzyGrill (Y : Type*) where
  /-- The underlying collection of unit-interval fuzzy sets belonging to the grill. -/
  carrier : Set (LFuzzySet unitInterval Y)
  /-- The bottom fuzzy set `⊥` does not belong to a fuzzy grill. -/
  bot_notMem : (⊥ : LFuzzySet unitInterval Y) ∉ carrier
  /-- Upward closure: if `μ` belongs to the grill and `μ ≤ ν`, then `ν` belongs to the grill. -/
  mem_of_le : ∀ ⦃μ ν : LFuzzySet unitInterval Y⦄, μ ∈ carrier → μ ≤ ν → ν ∈ carrier
  /-- Join-primeness: if `μ ⊔ ν` belongs to the grill, then `μ` or `ν` belongs to the grill. -/
  mem_or_mem_of_sup_mem :
    ∀ ⦃μ ν : LFuzzySet unitInterval Y⦄, μ ⊔ ν ∈ carrier → μ ∈ carrier ∨ ν ∈ carrier

namespace FuzzyGrill

variable {Y : Type*}

/-- `SetLike` instance viewing a `FuzzyGrill Y` as a set of unit-interval fuzzy sets on `Y`. -/
instance instSetLike : SetLike (FuzzyGrill Y) (LFuzzySet unitInterval Y) where
  coe G := G.carrier
  coe_injective G₁ G₂ h := by
    cases G₁
    cases G₂
    congr

/-- Membership in the coerced carrier set of a `FuzzyGrill` coincides with grill membership. -/
@[grind =] lemma mem_coe {G : FuzzyGrill Y} {μ : LFuzzySet unitInterval Y} :
    μ ∈ (G : Set (LFuzzySet unitInterval Y)) ↔ μ ∈ G := Iff.rfl

/-- Extensionality for `FuzzyGrill` via membership. -/
@[ext] theorem ext' {G₁ G₂ : FuzzyGrill Y} (h : ∀ μ, μ ∈ G₁ ↔ μ ∈ G₂) : G₁ = G₂ :=
  SetLike.ext h

end FuzzyGrill

/-- Fuzzy primal on a universe `Y` (De Morgan dual of Azad's fuzzy grill): a family of
unit-interval fuzzy sets excluding `⊤`, downward closed (hereditary) under pointwise inclusion,
and prime with respect to binary meets. -/
@[ext]
structure FuzzyPrimal (Y : Type*) where
  /-- The underlying collection of unit-interval fuzzy sets belonging to the primal. -/
  carrier : Set (LFuzzySet unitInterval Y)
  /-- The top fuzzy set `⊤` does not belong to a fuzzy primal. -/
  top_notMem : (⊤ : LFuzzySet unitInterval Y) ∉ carrier
  /-- Downward closure (hereditary property): if `ν` belongs to the primal and `μ ≤ ν`, then
  `μ` belongs to the primal. -/
  mem_of_le : ∀ ⦃μ ν : LFuzzySet unitInterval Y⦄, ν ∈ carrier → μ ≤ ν → μ ∈ carrier
  /-- Meet-primeness: if `μ ⊓ ν` belongs to the primal, then `μ` or `ν` belongs to the primal. -/
  mem_or_mem_of_inf_mem :
    ∀ ⦃μ ν : LFuzzySet unitInterval Y⦄, μ ⊓ ν ∈ carrier → μ ∈ carrier ∨ ν ∈ carrier

namespace FuzzyPrimal

variable {Y : Type*}

/-- `SetLike` instance viewing a `FuzzyPrimal Y` as a set of unit-interval fuzzy sets on `Y`. -/
instance instSetLike : SetLike (FuzzyPrimal Y) (LFuzzySet unitInterval Y) where
  coe P := P.carrier
  coe_injective P₁ P₂ h := by
    cases P₁
    cases P₂
    congr

/-- Membership in the coerced carrier set of a `FuzzyPrimal` coincides with primal membership. -/
@[grind =] lemma mem_coe {P : FuzzyPrimal Y} {μ : LFuzzySet unitInterval Y} :
    μ ∈ (P : Set (LFuzzySet unitInterval Y)) ↔ μ ∈ P := Iff.rfl

/-- Extensionality for `FuzzyPrimal` via membership. -/
@[ext] theorem ext' {P₁ P₂ : FuzzyPrimal Y} (h : ∀ μ, μ ∈ P₁ ↔ μ ∈ P₂) : P₁ = P₂ :=
  SetLike.ext h

/-- Partial order on `FuzzyPrimal Y` given by inclusion of carriers. -/
instance instPartialOrder : PartialOrder (FuzzyPrimal Y) where
  le P₁ P₂ := (P₁ : Set (LFuzzySet unitInterval Y)) ⊆ P₂
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := SetLike.coe_injective (Set.Subset.antisymm h₁₂ h₂₁)

/-- Binary join `P₁ ⊔ P₂` of two fuzzy primals on `Y`, given by set-theoretic union. -/
instance instSemilatticeSup : SemilatticeSup (FuzzyPrimal Y) where
  sup P₁ P₂ :=
    { carrier := (P₁ : Set (LFuzzySet unitInterval Y)) ∪ P₂
      top_notMem := by
        rintro (h | h)
        · exact P₁.top_notMem h
        · exact P₂.top_notMem h
      mem_of_le := by
        rintro μ ν (h | h) hle
        · exact Or.inl (P₁.mem_of_le h hle)
        · exact Or.inr (P₂.mem_of_le h hle)
      mem_or_mem_of_inf_mem := by
        rintro μ ν (h | h)
        · exact (P₁.mem_or_mem_of_inf_mem h).imp Or.inl Or.inl
        · exact (P₂.mem_or_mem_of_inf_mem h).imp Or.inr Or.inr }
  le_sup_left _ _ _ h := Or.inl h
  le_sup_right _ _ _ h := Or.inr h
  sup_le _ _ _ h₁ h₂ _ h := h.elim (fun hx ↦ h₁ hx) (fun hx ↦ h₂ hx)

/-- Coercion of `P₁ ⊔ P₂` to `Set` equals the union of the carriers of `P₁` and `P₂`. -/
@[simp] lemma coe_sup (P₁ P₂ : FuzzyPrimal Y) :
    ((P₁ ⊔ P₂ : FuzzyPrimal Y) : Set (LFuzzySet unitInterval Y)) =
      (P₁ : Set (LFuzzySet unitInterval Y)) ∪ P₂ := rfl

/-- Membership in the binary join `P₁ ⊔ P₂` of two fuzzy primals. -/
@[simp, grind =] theorem mem_sup_iff (P₁ P₂ : FuzzyPrimal Y)
    (μ : LFuzzySet unitInterval Y) :
    μ ∈ P₁ ⊔ P₂ ↔ μ ∈ P₁ ∨ μ ∈ P₂ := Iff.rfl

/-- Contrapositive of downward closure: if `μ ∉ P` and `μ ≤ ν`, then `ν ∉ P`. -/
theorem notMem_of_le {P : FuzzyPrimal Y} {μ ν : LFuzzySet unitInterval Y}
    (hμ : μ ∉ P) (hle : μ ≤ ν) : ν ∉ P :=
  fun hν ↦ hμ (P.mem_of_le hν hle)

/-- Contrapositive of meet-primeness: if `μ ∉ P` and `ν ∉ P`, then `μ ⊓ ν ∉ P`. -/
theorem inf_notMem {P : FuzzyPrimal Y} {μ ν : LFuzzySet unitInterval Y}
    (hμ : μ ∉ P) (hν : ν ∉ P) : μ ⊓ ν ∉ P :=
  fun h ↦ (P.mem_or_mem_of_inf_mem h).elim hμ hν

/-- Contrapositive characterization of fuzzy primals: a collection `S` of unit-interval fuzzy
sets is the carrier of a fuzzy primal if and only if `⊤ ∉ S`, `Sᶜ` is upward closed, and `Sᶜ` is
closed under binary meets. -/
theorem notMem_iff (S : Set (LFuzzySet unitInterval Y)) :
    (∃ P : FuzzyPrimal Y, (P : Set (LFuzzySet unitInterval Y)) = S) ↔
      (⊤ : LFuzzySet unitInterval Y) ∉ S ∧
      (∀ ⦃μ ν : LFuzzySet unitInterval Y⦄, μ ∉ S → μ ≤ ν → ν ∉ S) ∧
      (∀ ⦃μ ν : LFuzzySet unitInterval Y⦄, μ ∉ S → ν ∉ S → μ ⊓ ν ∉ S) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨P.top_notMem, fun _ _ hμ hle ↦ P.notMem_of_le hμ hle,
      fun _ _ hμ hν ↦ P.inf_notMem hμ hν⟩
  · rintro ⟨htop, hup, hinf⟩
    refine ⟨⟨S, htop, fun μ ν hν hle ↦ ?_, fun μ ν h ↦ ?_⟩, rfl⟩
    · by_contra hμ
      exact (hup hμ hle) hν
    · by_contra hnot
      rw [not_or] at hnot
      exact (hinf hnot.1 hnot.2) h

/-- The fuzzy primal dual to a fuzzy grill `G`, consisting of all `μ` with
`PaperLib.FuzzySet.LFuzzySet.compl μ ∈ G`. -/
def ofGrill (G : FuzzyGrill Y) : FuzzyPrimal Y where
  carrier := {μ | PaperLib.FuzzySet.LFuzzySet.compl μ ∈ G}
  top_notMem h := by
    rw [Set.mem_ofPred_eq, PaperLib.FuzzySet.LFuzzySet.compl_top] at h
    exact G.bot_notMem h
  mem_of_le _ _ hν hle := G.mem_of_le hν (PaperLib.FuzzySet.LFuzzySet.compl_antitone hle)
  mem_or_mem_of_inf_mem _ _ h := by
    rw [Set.mem_ofPred_eq, PaperLib.FuzzySet.LFuzzySet.compl_inf] at h
    exact G.mem_or_mem_of_sup_mem h

/-- Membership characterization for `FuzzyPrimal.ofGrill`. -/
@[simp, grind =] theorem mem_ofGrill_iff (G : FuzzyGrill Y)
    (μ : LFuzzySet unitInterval Y) :
    μ ∈ ofGrill G ↔ PaperLib.FuzzySet.LFuzzySet.compl μ ∈ G := Iff.rfl

end FuzzyPrimal

namespace FuzzyGrill

variable {Y : Type*}

/-- The fuzzy grill dual to a fuzzy primal `P`, consisting of all `μ` with
`PaperLib.FuzzySet.LFuzzySet.compl μ ∈ P`. -/
def ofPrimal (P : FuzzyPrimal Y) : FuzzyGrill Y where
  carrier := {μ | PaperLib.FuzzySet.LFuzzySet.compl μ ∈ P}
  bot_notMem h := by
    rw [Set.mem_ofPred_eq, PaperLib.FuzzySet.LFuzzySet.compl_bot] at h
    exact P.top_notMem h
  mem_of_le _ _ hμ hle := P.mem_of_le hμ (PaperLib.FuzzySet.LFuzzySet.compl_antitone hle)
  mem_or_mem_of_sup_mem _ _ h := by
    rw [Set.mem_ofPred_eq, PaperLib.FuzzySet.LFuzzySet.compl_sup] at h
    exact P.mem_or_mem_of_inf_mem h

/-- Membership characterization for `FuzzyGrill.ofPrimal`. -/
@[simp, grind =] theorem mem_ofPrimal_iff (P : FuzzyPrimal Y)
    (μ : LFuzzySet unitInterval Y) :
    μ ∈ ofPrimal P ↔ PaperLib.FuzzySet.LFuzzySet.compl μ ∈ P := Iff.rfl

end FuzzyGrill

/-- De Morgan duality equivalence between Azad's fuzzy grills and fuzzy primals on `Y`. -/
def fuzzyGrillEquivFuzzyPrimal (Y : Type*) : FuzzyGrill Y ≃ FuzzyPrimal Y where
  toFun := FuzzyPrimal.ofGrill
  invFun := FuzzyGrill.ofPrimal
  left_inv G := by
    ext μ
    simp only [FuzzyGrill.mem_ofPrimal_iff, FuzzyPrimal.mem_ofGrill_iff,
      PaperLib.FuzzySet.LFuzzySet.compl_compl]
  right_inv P := by
    ext μ
    simp only [FuzzyPrimal.mem_ofGrill_iff, FuzzyGrill.mem_ofPrimal_iff,
      PaperLib.FuzzySet.LFuzzySet.compl_compl]

/-- Evaluation of `fuzzyGrillEquivFuzzyPrimal` on a fuzzy grill. -/
@[simp] theorem fuzzyGrillEquivFuzzyPrimal_apply {Y : Type*} (G : FuzzyGrill Y) :
    fuzzyGrillEquivFuzzyPrimal Y G = FuzzyPrimal.ofGrill G := by rfl

/-- Evaluation of `(fuzzyGrillEquivFuzzyPrimal Y).symm` on a fuzzy primal. -/
@[simp] theorem fuzzyGrillEquivFuzzyPrimal_symm_apply {Y : Type*} (P : FuzzyPrimal Y) :
    (fuzzyGrillEquivFuzzyPrimal Y).symm P = FuzzyGrill.ofPrimal P := by rfl

namespace FuzzyPrimal

variable {Y : Type*}

/-- The trivial (empty) fuzzy primal on `Y`. -/
@[expose] def trivial (Y : Type*) : FuzzyPrimal Y where
  carrier := ∅
  top_notMem := Set.notMem_empty _
  mem_of_le _ _ h _ := False.elim (Set.notMem_empty _ h)
  mem_or_mem_of_inf_mem _ _ h := False.elim (Set.notMem_empty _ h)

/-- No unit-interval fuzzy set belongs to `FuzzyPrimal.trivial Y`. -/
@[simp] theorem notMem_trivial (μ : LFuzzySet unitInterval Y) :
    μ ∉ trivial Y :=
  Set.notMem_empty _

/-- Inhabited instance on `FuzzyPrimal Y` witnessed by `trivial Y`. -/
instance instInhabited (Y : Type*) : Inhabited (FuzzyPrimal Y) :=
  ⟨trivial Y⟩

/-- The fuzzy primal of unit-interval fuzzy sets not containing a fuzzy point `p`. -/
@[expose] def ofPoint (p : FuzzyPoint Y) : FuzzyPrimal Y where
  carrier := {μ | ¬ p ∈ μ}
  top_notMem h := h p.mem_top
  mem_of_le _ _ hν hle hμ := hν (FuzzyPoint.mem_of_le hμ hle)
  mem_or_mem_of_inf_mem _ _ h := not_and_or.mp (fun ⟨hμ, hν⟩ ↦
    h (FuzzyPoint.mem_inf_iff.mpr ⟨hμ, hν⟩))

/-- Membership characterization for `FuzzyPrimal.ofPoint`. -/
@[simp, grind =] theorem mem_ofPoint_iff (p : FuzzyPoint Y)
    (μ : LFuzzySet unitInterval Y) :
    μ ∈ ofPoint p ↔ ¬ p ∈ μ := Iff.rfl

/-- The fuzzy primal of unit-interval fuzzy sets bounded above at `y : Y` by a threshold
`r : unitInterval` with `r < 1`. -/
def ofCoordLe (y : Y) (r : unitInterval) (hr : r < 1) : FuzzyPrimal Y where
  carrier := {μ | μ y ≤ r}
  top_notMem h := by
    rw [Set.mem_ofPred_eq, _root_.FuzzySet.LFuzzySet.top_apply] at h
    exact not_le_of_gt hr h
  mem_of_le _ _ hν hle := (hle y).trans hν
  mem_or_mem_of_inf_mem _ _ h := by
    rw [Set.mem_ofPred_eq, _root_.FuzzySet.LFuzzySet.inf_apply, min_le_iff] at h
    exact h

/-- Membership characterization for `FuzzyPrimal.ofCoordLe`. -/
@[simp, grind =] theorem mem_ofCoordLe_iff (y : Y) (r : unitInterval) (hr : r < 1)
    (μ : LFuzzySet unitInterval Y) :
    μ ∈ ofCoordLe y r hr ↔ μ y ≤ r := Iff.rfl

/-- Whenever `Y` contains at least two distinct points, there exist nonempty fuzzy primals `P₁`
and `P₂` on `Y` whose intersection `(P₁ : Set _) ∩ P₂` is not the carrier of any fuzzy primal on
`Y`. -/
theorem exists_inter_not_fuzzyPrimal (Y : Type*) [Nontrivial Y] :
    ∃ P₁ P₂ : FuzzyPrimal Y,
      (P₁ : Set (LFuzzySet unitInterval Y)).Nonempty ∧
      (P₂ : Set (LFuzzySet unitInterval Y)).Nonempty ∧
      ¬ ∃ Q : FuzzyPrimal Y, (Q : Set (LFuzzySet unitInterval Y)) =
        (P₁ : Set (LFuzzySet unitInterval Y)) ∩ P₂ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  let P₁ := ofCoordLe a 0 zero_lt_one
  let P₂ := ofCoordLe b 0 zero_lt_one
  refine ⟨P₁, P₂, ⟨⊥, ?_⟩, ⟨⊥, ?_⟩, ?_⟩
  · change (⊥ : LFuzzySet unitInterval Y) ∈ P₁
    rw [mem_ofCoordLe_iff, _root_.FuzzySet.LFuzzySet.bot_apply]
    exact le_rfl
  · change (⊥ : LFuzzySet unitInterval Y) ∈ P₂
    rw [mem_ofCoordLe_iff, _root_.FuzzySet.LFuzzySet.bot_apply]
    exact le_rfl
  · rintro ⟨Q, hQ⟩
    let κ := PaperLib.FuzzySet.LFuzzySet.crisp ({a} : Set Y)
    let μ := PaperLib.FuzzySet.LFuzzySet.crisp ({b} : Set Y)
    have hinf₁ : κ ⊓ μ ∈ P₁ := by
      rw [mem_ofCoordLe_iff, _root_.FuzzySet.LFuzzySet.inf_apply,
        PaperLib.FuzzySet.LFuzzySet.crisp_apply, PaperLib.FuzzySet.LFuzzySet.crisp_apply]
      simp [hab]
    have hinf₂ : κ ⊓ μ ∈ P₂ := by
      rw [mem_ofCoordLe_iff, _root_.FuzzySet.LFuzzySet.inf_apply,
        PaperLib.FuzzySet.LFuzzySet.crisp_apply, PaperLib.FuzzySet.LFuzzySet.crisp_apply]
      simp [hab.symm]
    have hinfQ : κ ⊓ μ ∈ Q := by
      rw [← mem_coe, hQ]
      exact ⟨hinf₁, hinf₂⟩
    rcases Q.mem_or_mem_of_inf_mem hinfQ with hκQ | hμQ
    · have hκ₁ : κ ∈ P₁ := by
        have hmem : κ ∈ (P₁ : Set (LFuzzySet unitInterval Y)) ∩ P₂ := hQ ▸ hκQ
        exact hmem.1
      rw [mem_ofCoordLe_iff, PaperLib.FuzzySet.LFuzzySet.crisp_apply] at hκ₁
      simp at hκ₁
    · have hμ₂ : μ ∈ P₂ := by
        have hmem : μ ∈ (P₁ : Set (LFuzzySet unitInterval Y)) ∩ P₂ := hQ ▸ hμQ
        exact hmem.2
      rw [mem_ofCoordLe_iff, PaperLib.FuzzySet.LFuzzySet.crisp_apply] at hμ₂
      simp at hμ₂

end FuzzyPrimal

end PaperLib.FuzzyTopology
