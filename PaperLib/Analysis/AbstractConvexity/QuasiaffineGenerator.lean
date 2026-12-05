/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AbstractConvexity.Defs
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Quasiaffine Supremal Generators of Lower Semicontinuous Quasiconvex Functions

Formalization of the Dutta–Rubinov theorem on quasiaffine supremal generators of lower
semicontinuous quasiconvex functions on real locally convex topological vector spaces, together
with the sharp boundedness-below threshold and counterexample on `EuclideanSpace ℝ (Fin 2)`:

1. **Lower semicontinuous quasiaffine and quasiconvex sets**:
   `Convex.SubtypeQuasiconvex`, `Convex.SubtypeQuasiconcave`, `Convex.SubtypeQuasilinear`, global
   and subtype-domain function families `Convex.lscQuasiconvexSet`, `Convex.lscQuasiaffineSet`,
   `Convex.bddBelowLscQuasiconvexSet`, `Convex.bddBelowLscQuasiaffineSet`,
   `Convex.lscQuasiconvexOnSet`, `Convex.lscQuasiaffineOnSet`,
   `Convex.bddBelowLscQuasiconvexOnSet`, `Convex.bddBelowLscQuasiaffineOnSet`, domain-restriction
   bridges, and `IsVerticallyClosed` invariance for real-valued quasiaffine families.
2. **Hahn–Banach threshold step minorants and extended-real Dutta–Rubinov theorem**:
   `Convex.linearThresholdStep`, lower semicontinuity and quasilinearity of two-valued continuous
   linear half-space steps, Hahn–Banach separation minorant construction
   (`Convex.exists_lscQuasiaffineOn_le_eq`), and unconditional `EReal` supremal generation on any
   convex domain `D : Set E` (`Convex.isERealSupremalGenerator_lscQuasiaffineOnSet`) and globally
   (`Convex.isERealSupremalGenerator_lscQuasiaffineSet`), plus the real-to-`EReal` specialization.
3. **Bounded-below real-valued Dutta–Rubinov theorem and compact-domain corollary**:
   `Convex.isDirectAbstractConvex_bddBelowLscQuasiaffineOnSet`,
   `Convex.isSupremalGenerator_bddBelowLscQuasiaffineOnSet`,
   `Convex.isSupremalGenerator_bddBelowLscQuasiaffineSet`,
   `Convex.isSupremalGenerator_lscQuasiaffineOnSet_of_isCompact`, and finite-dimensional
   specializations to `EuclideanSpace ℝ (Fin n)`.
4. **Unbounded-below sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`**:
   `Convex.unboundedQuasiconvexWitness`, proving it is lower semicontinuous and quasiconvex with
   value `0` at `!₂[1, 0]`, yet every real-valued quasiaffine minorant takes value at most `-1` at
   `!₂[1, 0]`, refuting real-valued quasiaffine generation without a lower bound.

## Main declarations

* `Convex.SubtypeQuasiconvex`, `Convex.SubtypeQuasiconcave`, `Convex.SubtypeQuasilinear`,
  `Convex.lscQuasiconvexSet`, `Convex.lscQuasiaffineSet`, `Convex.bddBelowLscQuasiconvexSet`,
  `Convex.bddBelowLscQuasiaffineSet`, `Convex.lscQuasiconvexOnSet`, `Convex.lscQuasiaffineOnSet`,
  `Convex.bddBelowLscQuasiconvexOnSet`, `Convex.bddBelowLscQuasiaffineOnSet`,
  `Convex.isVerticallyClosed_lscQuasiaffineSet`, `Convex.isVerticallyClosed_lscQuasiaffineOnSet`.
* `Convex.linearThresholdStep`, `Convex.lowerSemicontinuous_linearThresholdStep`,
  `Convex.quasilinearOn_linearThresholdStep`, `Convex.exists_lscQuasiaffineOn_le_eq`.
* `Convex.isERealSupremalGenerator_lscQuasiaffineOnSet`,
  `Convex.isERealSupremalGenerator_lscQuasiaffineSet`,
  `Convex.isERealAbstractConvex_lscQuasiaffineSet_coe`.
* `Convex.isDirectAbstractConvex_bddBelowLscQuasiaffineOnSet`,
  `Convex.isSupremalGenerator_bddBelowLscQuasiaffineOnSet`,
  `Convex.isSupremalGenerator_bddBelowLscQuasiaffineSet`,
  `Convex.isRealAbstractConvex_lscQuasiaffineSet_of_bddBelow`,
  `Convex.isSupremalGenerator_lscQuasiaffineOnSet_of_isCompact`,
  `Convex.isSupremalGenerator_lscQuasiaffineOnSet_euclidean_of_isCompact`.
* `Convex.unboundedQuasiconvexWitness`, `Convex.lowerSemicontinuous_unboundedQuasiconvexWitness`,
  `Convex.quasiconvexOn_unboundedQuasiconvexWitness`,
  `Convex.quasilinearOn_le_unboundedQuasiconvexWitness_apply_le_neg_one`,
  `Convex.not_isRealAbstractConvex_lscQuasiaffineSet_witness`,
  `Convex.not_isSupremalGenerator_lscQuasiaffineSet_euclidean_two`.
-/

@[expose] public section

open Set

namespace Convex

/-! ### 1. Lower Semicontinuous Quasiconvex and Quasiaffine Function Families -/

section Families

variable {E β : Type*}

/-- A function `q : D → β` on a subset `D : Set E` is quasiconvex on `D` if all its sublevel sets
`{x : E | ∃ hx : x ∈ D, q ⟨x, hx⟩ ≤ r}` are convex in `E`. -/
def SubtypeQuasiconvex [AddCommMonoid E] [SMul ℝ E] [LE β] (D : Set E) (q : D → β) : Prop :=
  ∀ r : β, Convex ℝ {x : E | ∃ hx : x ∈ D, q ⟨x, hx⟩ ≤ r}

/-- A function `q : D → β` on a subset `D : Set E` is quasiconcave on `D` if all its superlevel
sets `{x : E | ∃ hx : x ∈ D, r ≤ q ⟨x, hx⟩}` are convex in `E`. -/
def SubtypeQuasiconcave [AddCommMonoid E] [SMul ℝ E] [LE β] (D : Set E) (q : D → β) : Prop :=
  ∀ r : β, Convex ℝ {x : E | ∃ hx : x ∈ D, r ≤ q ⟨x, hx⟩}

/-- A function `q : D → β` on a subset `D : Set E` is quasiaffine (quasilinear) on `D` if it is
both quasiconvex and quasiconcave on `D`. -/
def SubtypeQuasilinear [AddCommMonoid E] [SMul ℝ E] [LE β] (D : Set E) (q : D → β) : Prop :=
  SubtypeQuasiconvex D q ∧ SubtypeQuasiconcave D q

theorem subtypeQuasiconvex_def [AddCommMonoid E] [SMul ℝ E] [LE β] (D : Set E) (q : D → β) :
    SubtypeQuasiconvex D q ↔ ∀ r : β, Convex ℝ {x : E | ∃ hx : x ∈ D, q ⟨x, hx⟩ ≤ r} := Iff.rfl

theorem subtypeQuasiconcave_def [AddCommMonoid E] [SMul ℝ E] [LE β] (D : Set E) (q : D → β) :
    SubtypeQuasiconcave D q ↔ ∀ r : β, Convex ℝ {x : E | ∃ hx : x ∈ D, r ≤ q ⟨x, hx⟩} := Iff.rfl

theorem subtypeQuasilinear_def [AddCommMonoid E] [SMul ℝ E] [LE β] (D : Set E) (q : D → β) :
    SubtypeQuasilinear D q ↔ SubtypeQuasiconvex D q ∧ SubtypeQuasiconcave D q := Iff.rfl

@[simp, grind =]
theorem subtypeQuasiconvex_domRestrict_iff [AddCommMonoid E] [SMul ℝ E] [LE β]
    {D : Set E} {f : E → β} :
    SubtypeQuasiconvex D (D.domRestrict f) ↔ QuasiconvexOn ℝ D f := by
  simp only [SubtypeQuasiconvex, QuasiconvexOn, domRestrict_apply]
  refine forall_congr' fun r ↦ ?_
  convert Iff.rfl using 2
  ext x
  simp

@[simp, grind =]
theorem subtypeQuasiconcave_domRestrict_iff [AddCommMonoid E] [SMul ℝ E] [LE β]
    {D : Set E} {f : E → β} :
    SubtypeQuasiconcave D (D.domRestrict f) ↔ QuasiconcaveOn ℝ D f := by
  simp only [SubtypeQuasiconcave, QuasiconcaveOn, domRestrict_apply]
  refine forall_congr' fun r ↦ ?_
  convert Iff.rfl using 2
  ext x
  simp

@[simp, grind =]
theorem subtypeQuasilinear_domRestrict_iff [AddCommMonoid E] [SMul ℝ E] [LE β]
    {D : Set E} {f : E → β} :
    SubtypeQuasilinear D (D.domRestrict f) ↔ QuasilinearOn ℝ D f := by
  simp [SubtypeQuasilinear, QuasilinearOn]

/-- Every subtype quasilinear function is subtype quasiconvex. -/
theorem SubtypeQuasilinear.subtypeQuasiconvex [AddCommMonoid E] [SMul ℝ E] [LE β]
    {D : Set E} {q : D → β} (hq : SubtypeQuasilinear D q) : SubtypeQuasiconvex D q := hq.1

section SetFamilies

/-- The family of global lower semicontinuous quasiconvex functions `E → β`. -/
def lscQuasiconvexSet (E β : Type*) [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]
    [Preorder β] : Set (E → β) :=
  {f | LowerSemicontinuous f ∧ QuasiconvexOn ℝ Set.univ f}

/-- The family of global lower semicontinuous quasiaffine functions `E → β`. -/
def lscQuasiaffineSet (E β : Type*) [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]
    [Preorder β] : Set (E → β) :=
  {q | LowerSemicontinuous q ∧ QuasilinearOn ℝ Set.univ q}

/-- The family of bounded-below global lower semicontinuous quasiconvex functions `E → ℝ`. -/
def bddBelowLscQuasiconvexSet (E : Type*) [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E] :
    Set (E → ℝ) :=
  {f | BddBelow (Set.range f) ∧ LowerSemicontinuous f ∧ QuasiconvexOn ℝ Set.univ f}

/-- The family of bounded-below global lower semicontinuous quasiaffine functions `E → ℝ`. -/
def bddBelowLscQuasiaffineSet (E : Type*) [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E] :
    Set (E → ℝ) :=
  {q | BddBelow (Set.range q) ∧ LowerSemicontinuous q ∧ QuasilinearOn ℝ Set.univ q}

/-- The family of lower semicontinuous quasiconvex functions on a domain `D : Set E`. -/
def lscQuasiconvexOnSet (D : Set E) (β : Type*) [TopologicalSpace E] [AddCommMonoid E]
    [SMul ℝ E] [Preorder β] : Set (D → β) :=
  {f | LowerSemicontinuous f ∧ SubtypeQuasiconvex D f}

/-- The family of lower semicontinuous quasiaffine functions on a domain `D : Set E`. -/
def lscQuasiaffineOnSet (D : Set E) (β : Type*) [TopologicalSpace E] [AddCommMonoid E]
    [SMul ℝ E] [Preorder β] : Set (D → β) :=
  {q | LowerSemicontinuous q ∧ SubtypeQuasilinear D q}

/-- The family of bounded-below lower semicontinuous quasiconvex functions on `D : Set E`. -/
def bddBelowLscQuasiconvexOnSet (D : Set E) [TopologicalSpace E] [AddCommMonoid E]
    [SMul ℝ E] : Set (D → ℝ) :=
  {f | BddBelow (Set.range f) ∧ LowerSemicontinuous f ∧ SubtypeQuasiconvex D f}

/-- The family of bounded-below lower semicontinuous quasiaffine functions on `D : Set E`. -/
def bddBelowLscQuasiaffineOnSet (D : Set E) [TopologicalSpace E] [AddCommMonoid E]
    [SMul ℝ E] : Set (D → ℝ) :=
  {q | BddBelow (Set.range q) ∧ LowerSemicontinuous q ∧ SubtypeQuasilinear D q}

variable [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E] [Preorder β]

@[simp, grind =] theorem mem_lscQuasiconvexSet_iff {f : E → β} :
    f ∈ lscQuasiconvexSet E β ↔ LowerSemicontinuous f ∧ QuasiconvexOn ℝ Set.univ f := Iff.rfl

@[simp, grind =] theorem mem_lscQuasiaffineSet_iff {q : E → β} :
    q ∈ lscQuasiaffineSet E β ↔ LowerSemicontinuous q ∧ QuasilinearOn ℝ Set.univ q := Iff.rfl

@[simp, grind =] theorem mem_bddBelowLscQuasiconvexSet_iff {f : E → ℝ} :
    f ∈ bddBelowLscQuasiconvexSet E ↔
      BddBelow (Set.range f) ∧ LowerSemicontinuous f ∧ QuasiconvexOn ℝ Set.univ f := Iff.rfl

@[simp, grind =] theorem mem_bddBelowLscQuasiaffineSet_iff {q : E → ℝ} :
    q ∈ bddBelowLscQuasiaffineSet E ↔
      BddBelow (Set.range q) ∧ LowerSemicontinuous q ∧ QuasilinearOn ℝ Set.univ q := Iff.rfl

@[simp, grind =] theorem mem_lscQuasiconvexOnSet_iff {D : Set E} {f : D → β} :
    f ∈ lscQuasiconvexOnSet D β ↔ LowerSemicontinuous f ∧ SubtypeQuasiconvex D f := Iff.rfl

@[simp, grind =] theorem mem_lscQuasiaffineOnSet_iff {D : Set E} {q : D → β} :
    q ∈ lscQuasiaffineOnSet D β ↔ LowerSemicontinuous q ∧ SubtypeQuasilinear D q := Iff.rfl

@[simp, grind =] theorem mem_bddBelowLscQuasiconvexOnSet_iff {D : Set E} {f : D → ℝ} :
    f ∈ bddBelowLscQuasiconvexOnSet D ↔
      BddBelow (Set.range f) ∧ LowerSemicontinuous f ∧ SubtypeQuasiconvex D f := Iff.rfl

@[simp, grind =] theorem mem_bddBelowLscQuasiaffineOnSet_iff {D : Set E} {q : D → ℝ} :
    q ∈ bddBelowLscQuasiaffineOnSet D ↔
      BddBelow (Set.range q) ∧ LowerSemicontinuous q ∧ SubtypeQuasilinear D q := Iff.rfl

/-- Every lower semicontinuous quasiaffine function is lower semicontinuous quasiconvex. -/
theorem lscQuasiaffineSet_subset_lscQuasiconvexSet :
    lscQuasiaffineSet E β ⊆ lscQuasiconvexSet E β :=
  fun _ hq ↦ ⟨hq.1, hq.2.1⟩

/-- Every bounded-below lower semicontinuous quasiaffine function is bounded-below lower
semicontinuous quasiconvex. -/
theorem bddBelowLscQuasiaffineSet_subset :
    bddBelowLscQuasiaffineSet E ⊆ bddBelowLscQuasiconvexSet E :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1⟩

/-- On any domain `D`, lower semicontinuous quasiaffine functions are lower semicontinuous
quasiconvex. -/
theorem lscQuasiaffineOnSet_subset_lscQuasiconvexOnSet (D : Set E) :
    lscQuasiaffineOnSet D β ⊆ lscQuasiconvexOnSet D β :=
  fun _ hq ↦ ⟨hq.1, hq.2.1⟩

/-- On any domain `D`, bounded-below lower semicontinuous quasiaffine functions are bounded-below
lower semicontinuous quasiconvex. -/
theorem bddBelowLscQuasiaffineOnSet_subset (D : Set E) :
    bddBelowLscQuasiaffineOnSet D ⊆ bddBelowLscQuasiconvexOnSet D :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1⟩

/-- Every bounded-below lower semicontinuous quasiaffine function is lower semicontinuous
quasiaffine. -/
theorem bddBelowLscQuasiaffineSet_subset_lscQuasiaffineSet :
    bddBelowLscQuasiaffineSet E ⊆ lscQuasiaffineSet E ℝ :=
  fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩

/-- On any domain `D`, bounded-below lower semicontinuous quasiaffine functions belong to
`lscQuasiaffineOnSet D ℝ`. -/
theorem bddBelowLscQuasiaffineOnSet_subset_lscQuasiaffineOnSet (D : Set E) :
    bddBelowLscQuasiaffineOnSet D ⊆ lscQuasiaffineOnSet D ℝ :=
  fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩

/-- Restriction to `D` preserves membership in `lscQuasiconvexOnSet`. -/
theorem domRestrict_mem_lscQuasiconvexOnSet_iff {D : Set E} {f : E → β} :
    D.domRestrict f ∈ lscQuasiconvexOnSet D β ↔
      LowerSemicontinuousOn f D ∧ QuasiconvexOn ℝ D f := by
  simp [lowerSemicontinuous_restrict_iff]

/-- Restriction to `D` preserves membership in `lscQuasiaffineOnSet`. -/
theorem domRestrict_mem_lscQuasiaffineOnSet_iff {D : Set E} {q : E → β} :
    D.domRestrict q ∈ lscQuasiaffineOnSet D β ↔
      LowerSemicontinuousOn q D ∧ QuasilinearOn ℝ D q := by
  simp [lowerSemicontinuous_restrict_iff]

end SetFamilies

section VerticalClosureInvariance

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Adding a constant to a `SubtypeQuasiconvex D q` function preserves `SubtypeQuasiconvex`. -/
theorem SubtypeQuasiconvex.add_const {D : Set E} {q : D → ℝ}
    (hq : SubtypeQuasiconvex D q) (c : ℝ) : SubtypeQuasiconvex D (fun x ↦ q x + c) := by
  intro r
  convert hq (r - c) using 2 with x
  simp [le_sub_iff_add_le]

/-- Adding a constant to a `SubtypeQuasiconcave D q` function preserves `SubtypeQuasiconcave`. -/
theorem SubtypeQuasiconcave.add_const {D : Set E} {q : D → ℝ}
    (hq : SubtypeQuasiconcave D q) (c : ℝ) : SubtypeQuasiconcave D (fun x ↦ q x + c) := by
  intro r
  convert hq (r - c) using 2 with x
  simp

variable [TopologicalSpace E]

/-- The family of global real-valued lower semicontinuous quasiaffine functions is vertically
closed. -/
theorem isVerticallyClosed_lscQuasiaffineSet : IsVerticallyClosed (lscQuasiaffineSet E ℝ) := by
  rw [isVerticallyClosed_iff]
  rintro q ⟨hlsc, hql⟩ c
  refine ⟨hlsc.add lowerSemicontinuous_const, hql.monotone_comp fun _ _ h ↦ add_le_add_left h c⟩

/-- The family of bounded-below global real-valued lower semicontinuous quasiaffine functions is
vertically closed. -/
theorem isVerticallyClosed_bddBelowLscQuasiaffineSet :
    IsVerticallyClosed (bddBelowLscQuasiaffineSet E) := by
  rw [isVerticallyClosed_iff]
  rintro q ⟨⟨m, hm⟩, hlsc, hql⟩ c
  refine ⟨⟨m + c, ?_⟩, hlsc.add lowerSemicontinuous_const,
    hql.monotone_comp fun _ _ h ↦ add_le_add_left h c⟩
  rintro _ ⟨x, rfl⟩
  exact add_le_add_left (hm ⟨x, rfl⟩) c

/-- The family of real-valued lower semicontinuous quasiaffine functions on `D : Set E` is
vertically closed. -/
theorem isVerticallyClosed_lscQuasiaffineOnSet (D : Set E) :
    IsVerticallyClosed (lscQuasiaffineOnSet D ℝ) := by
  rw [isVerticallyClosed_iff]
  rintro q ⟨hlsc, hqx, hqc⟩ c
  exact ⟨hlsc.add lowerSemicontinuous_const, hqx.add_const c, hqc.add_const c⟩

/-- The family of bounded-below real-valued lower semicontinuous quasiaffine functions on
`D : Set E` is vertically closed. -/
theorem isVerticallyClosed_bddBelowLscQuasiaffineOnSet (D : Set E) :
    IsVerticallyClosed (bddBelowLscQuasiaffineOnSet D) := by
  rw [isVerticallyClosed_iff]
  rintro q ⟨⟨m, hm⟩, hlsc, hqx, hqc⟩ c
  refine ⟨⟨m + c, ?_⟩, hlsc.add lowerSemicontinuous_const, hqx.add_const c, hqc.add_const c⟩
  rintro _ ⟨x, rfl⟩
  exact add_le_add_left (hm ⟨x, rfl⟩) c

end VerticalClosureInvariance

end Families

/-! ### 2. Hahn–Banach Threshold Step Minorants and `EReal` Dutta–Rubinov Theorem -/

section HahnBanachStep

variable {E β : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Two-valued threshold step function `x ↦ if γ < ℓ x then α else m` associated with a
continuous linear functional `ℓ : E →L[ℝ] ℝ` and threshold `γ : ℝ`. -/
noncomputable def linearThresholdStep (ℓ : E →L[ℝ] ℝ) (γ : ℝ) (m α : β) (x : E) : β :=
  have := Classical.propDecidable (γ < ℓ x)
  if γ < ℓ x then α else m

theorem linearThresholdStep_def (ℓ : E →L[ℝ] ℝ) (γ : ℝ) (m α : β) (x : E) :
    linearThresholdStep ℓ γ m α x =
      (have := Classical.propDecidable (γ < ℓ x); if γ < ℓ x then α else m) := rfl

@[simp, grind =]
theorem linearThresholdStep_of_lt {ℓ : E →L[ℝ] ℝ} {γ : ℝ} {m α : β} {x : E} (h : γ < ℓ x) :
    linearThresholdStep ℓ γ m α x = α := by
  simp [linearThresholdStep_def, h]

@[simp, grind =]
theorem linearThresholdStep_of_le {ℓ : E →L[ℝ] ℝ} {γ : ℝ} {m α : β} {x : E} (h : ℓ x ≤ γ) :
    linearThresholdStep ℓ γ m α x = m := by
  simp [linearThresholdStep_def, not_lt.mpr h]

/-- Every two-valued threshold step function with `m ≤ α` is lower semicontinuous. -/
theorem lowerSemicontinuous_linearThresholdStep [LinearOrder β] {m α : β} (hmα : m ≤ α)
    (ℓ : E →L[ℝ] ℝ) (γ : ℝ) : LowerSemicontinuous (linearThresholdStep ℓ γ m α) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rcases lt_or_ge y m with hym | hmy
  · have hpre : linearThresholdStep ℓ γ m α ⁻¹' Ioi y = Set.univ := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      rcases lt_or_ge γ (ℓ x) with h | h
      · rw [linearThresholdStep_of_lt h]; exact hym.trans_le hmα
      · rw [linearThresholdStep_of_le h]; exact hym
    rw [hpre]
    exact isOpen_univ
  · rcases lt_or_ge y α with hyα | hαy
    · have hpre : linearThresholdStep ℓ γ m α ⁻¹' Ioi y = ℓ ⁻¹' Ioi γ := by
        ext x
        simp only [mem_preimage, mem_Ioi]
        rcases lt_or_ge γ (ℓ x) with h | h
        · rw [linearThresholdStep_of_lt h]; exact iff_of_true hyα h
        · rw [linearThresholdStep_of_le h]; exact iff_of_false (not_lt.mpr hmy) (not_lt.mpr h)
      rw [hpre]
      exact isOpen_Ioi.preimage ℓ.continuous
    · have hpre : linearThresholdStep ℓ γ m α ⁻¹' Ioi y = ∅ := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
        rcases lt_or_ge γ (ℓ x) with h | h
        · rw [linearThresholdStep_of_lt h]; exact hαy
        · rw [linearThresholdStep_of_le h]; exact hmα.trans hαy
      rw [hpre]
      exact isOpen_empty

private theorem convex_halfSpace_le_clm (ℓ : E →L[ℝ] ℝ) (γ : ℝ) : Convex ℝ {x : E | ℓ x ≤ γ} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  have h1 : a * ℓ x ≤ a * γ := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * ℓ y ≤ b * γ := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * γ + b * γ = γ := by rw [← add_mul, hab, one_mul]
  linarith

private theorem convex_halfSpace_gt_clm (ℓ : E →L[ℝ] ℝ) (γ : ℝ) : Convex ℝ {x : E | γ < ℓ x} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  have h3 : a * γ + b * γ = γ := by rw [← add_mul, hab, one_mul]
  have hsum : a * γ + b * γ < a * ℓ x + b * ℓ y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · have h1 : a * γ < a * ℓ x := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * γ ≤ b * ℓ y := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  linarith

/-- Every two-valued threshold step function with `m ≤ α` is quasiconvex on any convex set `D`. -/
theorem quasiconvexOn_linearThresholdStep [LinearOrder β] {D : Set E} (hD : Convex ℝ D)
    {m α : β} (hmα : m ≤ α) (ℓ : E →L[ℝ] ℝ) (γ : ℝ) :
    QuasiconvexOn ℝ D (linearThresholdStep ℓ γ m α) := by
  intro r
  rcases le_or_gt α r with hαr | hrα
  · have hsub : {x ∈ D | linearThresholdStep ℓ γ m α x ≤ r} = D := by
      ext x; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      rcases lt_or_ge γ (ℓ x) with h | h
      · rw [linearThresholdStep_of_lt h]; exact hαr
      · rw [linearThresholdStep_of_le h]; exact hmα.trans hαr
    rw [hsub]; exact hD
  · rcases le_or_gt m r with hmr | hrm
    · have hsub : {x ∈ D | linearThresholdStep ℓ γ m α x ≤ r} = D ∩ {x : E | ℓ x ≤ γ} := by
        ext x; simp only [mem_ofPred_eq, mem_inter_iff]
        refine and_congr_right fun _ ↦ ?_
        rcases lt_or_ge γ (ℓ x) with h | h
        · rw [linearThresholdStep_of_lt h]; exact iff_of_false (not_le.mpr hrα) (not_le.mpr h)
        · rw [linearThresholdStep_of_le h]; exact iff_of_true hmr h
      rw [hsub]; exact hD.inter (convex_halfSpace_le_clm ℓ γ)
    · have hsub : {x ∈ D | linearThresholdStep ℓ γ m α x ≤ r} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro _
        rcases lt_or_ge γ (ℓ x) with h | h
        · rw [linearThresholdStep_of_lt h]; exact hrm.trans_le hmα
        · rw [linearThresholdStep_of_le h]; exact hrm
      rw [hsub]; exact convex_empty

/-- Every two-valued threshold step function with `m ≤ α` is quasiconcave on any convex set `D`. -/
theorem quasiconcaveOn_linearThresholdStep [LinearOrder β] {D : Set E} (hD : Convex ℝ D)
    {m α : β} (hmα : m ≤ α) (ℓ : E →L[ℝ] ℝ) (γ : ℝ) :
    QuasiconcaveOn ℝ D (linearThresholdStep ℓ γ m α) := by
  intro r
  rcases le_or_gt r m with hrm | hmr
  · have hsup : {x ∈ D | r ≤ linearThresholdStep ℓ γ m α x} = D := by
      ext x; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      rcases lt_or_ge γ (ℓ x) with h | h
      · rw [linearThresholdStep_of_lt h]; exact hrm.trans hmα
      · rw [linearThresholdStep_of_le h]; exact hrm
    rw [hsup]; exact hD
  · rcases le_or_gt r α with hrα | hαr
    · have hsup : {x ∈ D | r ≤ linearThresholdStep ℓ γ m α x} = D ∩ {x : E | γ < ℓ x} := by
        ext x; simp only [mem_ofPred_eq, mem_inter_iff]
        refine and_congr_right fun _ ↦ ?_
        rcases lt_or_ge γ (ℓ x) with h | h
        · rw [linearThresholdStep_of_lt h]; exact iff_of_true hrα h
        · rw [linearThresholdStep_of_le h]; exact iff_of_false (not_le.mpr hmr) (not_lt.mpr h)
      rw [hsup]; exact hD.inter (convex_halfSpace_gt_clm ℓ γ)
    · have hsup : {x ∈ D | r ≤ linearThresholdStep ℓ γ m α x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro _
        rcases lt_or_ge γ (ℓ x) with h | h
        · rw [linearThresholdStep_of_lt h]; exact hαr
        · rw [linearThresholdStep_of_le h]; exact hmα.trans_lt hαr
      rw [hsup]; exact convex_empty

/-- Every two-valued threshold step function with `m ≤ α` is quasiaffine on any convex set `D`. -/
theorem quasilinearOn_linearThresholdStep [LinearOrder β] {D : Set E} (hD : Convex ℝ D)
    {m α : β} (hmα : m ≤ α) (ℓ : E →L[ℝ] ℝ) (γ : ℝ) :
    QuasilinearOn ℝ D (linearThresholdStep ℓ γ m α) :=
  ⟨quasiconvexOn_linearThresholdStep hD hmα ℓ γ, quasiconcaveOn_linearThresholdStep hD hmα ℓ γ⟩

section Separation

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Hahn–Banach step-minorant separation: for any lower semicontinuous subtype-quasiconvex
function `f : D → β` on a convex set `D : Set E`, global lower bound `m ≤ f` on `D`, point
`x₀ : D`, and value `α` with `m ≤ α < f x₀`, there exists a lower semicontinuous quasiaffine
two-step function `q ∈ lscQuasiaffineOnSet D β` taking values in `{m, α}`, minorizing `f`
everywhere on `D`, and attaining `q x₀ = α`. -/
theorem exists_lscQuasiaffineOn_le_eq [LinearOrder β] {D : Set E} (hD : Convex ℝ D)
    {f : D → β} (hf_lsc : LowerSemicontinuous f) (hf_qc : SubtypeQuasiconvex D f)
    {m α : β} (hmα : m ≤ α) (hm : ∀ x : D, m ≤ f x) {x₀ : D} (hα : α < f x₀) :
    ∃ (ℓ : E →L[ℝ] ℝ) (γ : ℝ),
      D.domRestrict (linearThresholdStep ℓ γ m α) ∈ lscQuasiaffineOnSet D β ∧
      D.domRestrict (linearThresholdStep ℓ γ m α) ≤ f ∧
      D.domRestrict (linearThresholdStep ℓ γ m α) x₀ = α := by
  let S : Set E := {x : E | ∃ hx : x ∈ D, f ⟨x, hx⟩ ≤ α}
  have hS_conv : Convex ℝ (closure S) := (hf_qc α).closure
  have hx₀_notMem : x₀.1 ∉ closure S := by
    have hnhds : ∀ᶠ y : D in nhds x₀, α < f y := hf_lsc x₀ α hα
    rw [nhds_subtype, Filter.eventually_comap] at hnhds
    rcases hnhds.exists_mem with ⟨U, hU, hU_sub⟩
    intro hx₀_cl
    rcases mem_closure_iff_nhds.mp hx₀_cl U hU with ⟨y, hyU, hyD, hyS⟩
    exact absurd hyS (not_le.mpr (hU_sub y hyU ⟨y, hyD⟩ rfl))
  obtain ⟨ℓ, γ, hγ_lt, hx₀_gt⟩ :=
    geometric_hahn_banach_closed_point hS_conv isClosed_closure hx₀_notMem
  refine ⟨ℓ, γ, ?_, fun x ↦ ?_, ?_⟩
  · rw [domRestrict_mem_lscQuasiaffineOnSet_iff]
    exact ⟨(lowerSemicontinuous_linearThresholdStep hmα ℓ γ).lowerSemicontinuousOn D,
      quasilinearOn_linearThresholdStep hD hmα ℓ γ⟩
  · rw [domRestrict_apply]
    rcases lt_or_ge γ (ℓ x.1) with hlt | hle
    · rw [linearThresholdStep_of_lt hlt]
      by_contra hfx
      have hxS : x.1 ∈ S := ⟨x.2, (not_le.mp hfx).le⟩
      exact absurd (hγ_lt x.1 (subset_closure hxS)) (not_lt.mpr hlt.le)
    · rw [linearThresholdStep_of_le hle]
      exact hm x
  · rw [domRestrict_apply, linearThresholdStep_of_lt hx₀_gt]

private theorem ereal_le_of_forall_coe_lt {v z : EReal}
    (h : ∀ r : ℝ, (r : EReal) < v → (r : EReal) ≤ z) : v ≤ z := by
  cases hv : v using EReal.rec with
  | bot => exact bot_le
  | top =>
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    rcases EReal.exists_rat_btwn_of_lt hy with ⟨r, hyr, hr_top⟩
    exact hyr.le.trans (h r (hv ▸ hr_top))
  | coe a =>
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    rcases EReal.exists_rat_btwn_of_lt hy with ⟨r, hyr, hra⟩
    exact hyr.le.trans (h r (hv ▸ hra))

/-- **Dutta–Rubinov Theorem (extended-real subtype form)**: on any convex subset `D : Set E` of a
real locally convex topological vector space, the lower semicontinuous quasiaffine functions
`D → EReal` form an extended-real supremal generator of the lower semicontinuous quasiconvex
functions `D → EReal`. -/
theorem isERealSupremalGenerator_lscQuasiaffineOnSet {D : Set E} (hD : Convex ℝ D) :
    IsERealSupremalGenerator (lscQuasiaffineOnSet D EReal) (lscQuasiconvexOnSet D EReal) := by
  refine ⟨lscQuasiaffineOnSet_subset_lscQuasiconvexOnSet D, fun f hf ↦ ?_⟩
  rw [← erealEnvelope_abstractSupp_eq_iff]
  refine le_antisymm (erealEnvelope_abstractSupp_le _ f) fun x₀ ↦
    ereal_le_of_forall_coe_lt fun r hr ↦ ?_
  obtain ⟨ℓ, γ, hq_mem, hq_le, hq_eq⟩ :=
    exists_lscQuasiaffineOn_le_eq hD hf.1 hf.2 (m := ⊥) (α := (r : EReal)) bot_le
      (fun _ ↦ bot_le) hr
  rw [← hq_eq]
  exact le_erealEnvelope_apply (U := abstractSupp (lscQuasiaffineOnSet D EReal) f)
    ⟨hq_mem, hq_le⟩ x₀

/-- **Dutta–Rubinov Theorem (global extended-real form)**: on any real locally convex topological
vector space `E`, the global lower semicontinuous quasiaffine functions `E → EReal` form an
extended-real supremal generator of all lower semicontinuous quasiconvex functions `E → EReal`. -/
theorem isERealSupremalGenerator_lscQuasiaffineSet :
    IsERealSupremalGenerator (lscQuasiaffineSet E EReal) (lscQuasiconvexSet E EReal) := by
  refine ⟨lscQuasiaffineSet_subset_lscQuasiconvexSet, fun f hf ↦ ?_⟩
  rw [← erealEnvelope_abstractSupp_eq_iff]
  refine le_antisymm (erealEnvelope_abstractSupp_le _ f) fun x₀ ↦
    ereal_le_of_forall_coe_lt fun r hr ↦ ?_
  have hf_on : (Set.univ : Set E).domRestrict f ∈ lscQuasiconvexOnSet Set.univ EReal :=
    domRestrict_mem_lscQuasiconvexOnSet_iff.mpr
      ⟨lowerSemicontinuousOn_univ_iff.mpr hf.1, hf.2⟩
  obtain ⟨ℓ, γ, _, hq_le, hq_eq⟩ :=
    exists_lscQuasiaffineOn_le_eq convex_univ hf_on.1 hf_on.2 (m := ⊥) (α := (r : EReal))
      bot_le (fun _ ↦ bot_le) (x₀ := ⟨x₀, trivial⟩) hr
  let q : E → EReal := linearThresholdStep ℓ γ ⊥ (r : EReal)
  have hq_mem : q ∈ lscQuasiaffineSet E EReal :=
    ⟨lowerSemicontinuous_linearThresholdStep bot_le ℓ γ,
      quasilinearOn_linearThresholdStep convex_univ bot_le ℓ γ⟩
  have hq_le' : q ≤ f := fun x ↦ hq_le ⟨x, trivial⟩
  have hq_eq' : q x₀ = (r : EReal) := hq_eq
  rw [← hq_eq']
  exact le_erealEnvelope_apply (U := abstractSupp (lscQuasiaffineSet E EReal) f)
    ⟨hq_mem, hq_le'⟩ x₀

/-- Extended-real specialization for real-valued lower semicontinuous quasiconvex functions
coerced into `EReal`: every `f : E → ℝ` with `LowerSemicontinuous f` and
`QuasiconvexOn ℝ Set.univ f` is extended-real abstract convex with respect to
`lscQuasiaffineSet E EReal`. -/
theorem isERealAbstractConvex_lscQuasiaffineSet_coe {f : E → ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_qc : QuasiconvexOn ℝ Set.univ f) :
    IsERealAbstractConvex (lscQuasiaffineSet E EReal) (fun x ↦ (f x : EReal)) := by
  refine isERealSupremalGenerator_lscQuasiaffineSet.2 ⟨?_, ?_⟩
  · exact continuous_coe_real_ereal.comp_lowerSemicontinuous hf_lsc EReal.coe_strictMono.monotone
  · exact QuasiconvexOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone hf_qc

end Separation

end HahnBanachStep

/-! ### 3. Bounded-Below Real-Valued Dutta–Rubinov Theorem & Compact Domains -/

section BoundedBelow

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Bounded-Below Real-Valued Dutta–Rubinov Theorem (direct subtype form)**: on any convex
set `D : Set E`, every bounded-below lower semicontinuous subtype-quasiconvex function `f : D → ℝ`
is directly abstract convex with respect to `bddBelowLscQuasiaffineOnSet D`. -/
theorem isDirectAbstractConvex_bddBelowLscQuasiaffineOnSet {D : Set E} (hD : Convex ℝ D)
    {f : D → ℝ} (hf : f ∈ bddBelowLscQuasiconvexOnSet D) :
    IsDirectAbstractConvex (bddBelowLscQuasiaffineOnSet D) f := by
  rcases hf with ⟨⟨m₀, hm₀⟩, hf_lsc, hf_qc⟩
  refine ⟨abstractSupp (bddBelowLscQuasiaffineOnSet D) f, abstractSupp_subset _ _, fun x₀ ↦ ?_⟩
  refine ⟨fun _ ⟨q, hq, hqx⟩ ↦ hqx ▸ hq.2 x₀, fun b hb ↦ ?_⟩
  by_contra! hbf
  let m : ℝ := min m₀ b
  let α : ℝ := (b + f x₀) / 2
  have hα_def : α = (b + f x₀) / 2 := rfl
  have hmα : m ≤ α := (min_le_right m₀ b).trans (by linarith [hα_def])
  have hmf : ∀ x : D, m ≤ f x := fun x ↦ (min_le_left m₀ b).trans (hm₀ ⟨x, rfl⟩)
  have hαf : α < f x₀ := by linarith [hα_def]
  obtain ⟨ℓ, γ, hq_mem, hq_le, hq_eq⟩ :=
    exists_lscQuasiaffineOn_le_eq hD hf_lsc hf_qc hmα hmf hαf
  let q : D → ℝ := D.domRestrict (linearThresholdStep ℓ γ m α)
  have hq_bdd : BddBelow (Set.range q) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only [q]
    rw [domRestrict_apply]
    rcases lt_or_ge γ (ℓ x.1) with hlt | hle
    · rw [linearThresholdStep_of_lt hlt]; exact hmα
    · rw [linearThresholdStep_of_le hle]
  have hq_supp : q ∈ abstractSupp (bddBelowLscQuasiaffineOnSet D) f :=
    ⟨⟨hq_bdd, hq_mem.1, hq_mem.2⟩, hq_le⟩
  have hqb : α ≤ b := hq_eq ▸ hb ⟨q, hq_supp, rfl⟩
  linarith [hα_def]

/-- **Bounded-Below Real-Valued Dutta–Rubinov Theorem (subtype supremal generator)**: on any
convex set `D : Set E`, the bounded-below lower semicontinuous quasiaffine functions on `D` form
a supremal generator of all bounded-below lower semicontinuous quasiconvex functions on `D`. -/
theorem isSupremalGenerator_bddBelowLscQuasiaffineOnSet {D : Set E} (hD : Convex ℝ D) :
    IsSupremalGenerator (bddBelowLscQuasiaffineOnSet D) (bddBelowLscQuasiconvexOnSet D) :=
  ⟨bddBelowLscQuasiaffineOnSet_subset D,
    fun _ hf ↦ (isDirectAbstractConvex_bddBelowLscQuasiaffineOnSet hD hf).isRealAbstractConvex⟩

/-- On any convex set `D : Set E`, every real-valued function `f : E → ℝ` that is lower
semicontinuous on `D`, quasiconvex on `D`, and bounded below on `D` is directly abstract convex
with respect to `lscQuasiaffineOnSet D ℝ` upon restriction to `D`. -/
theorem isDirectAbstractConvex_lscQuasiaffineOnSet_domRestrict {D : Set E} (hD : Convex ℝ D)
    {f : E → ℝ} (hf_lsc : LowerSemicontinuousOn f D) (hf_qc : QuasiconvexOn ℝ D f)
    (hf_bdd : BddBelow (f '' D)) :
    IsDirectAbstractConvex (lscQuasiaffineOnSet D ℝ) (D.domRestrict f) := by
  have hbdd : BddBelow (Set.range (D.domRestrict f)) := by
    simpa [Set.range_domRestrict] using hf_bdd
  have hf_mem : D.domRestrict f ∈ bddBelowLscQuasiconvexOnSet D :=
    ⟨hbdd, domRestrict_mem_lscQuasiconvexOnSet_iff.mpr ⟨hf_lsc, hf_qc⟩⟩
  exact (isDirectAbstractConvex_bddBelowLscQuasiaffineOnSet hD hf_mem).mono
    (bddBelowLscQuasiaffineOnSet_subset_lscQuasiaffineOnSet D)

/-- **Bounded-Below Real-Valued Dutta–Rubinov Theorem (global supremal generator)**: on any real
locally convex topological vector space `E`, bounded-below lower semicontinuous quasiaffine
functions form a supremal generator of bounded-below lower semicontinuous quasiconvex functions. -/
theorem isSupremalGenerator_bddBelowLscQuasiaffineSet :
    IsSupremalGenerator (bddBelowLscQuasiaffineSet E) (bddBelowLscQuasiconvexSet E) := by
  refine ⟨bddBelowLscQuasiaffineSet_subset, fun f hf ↦ ?_⟩
  rcases hf with ⟨⟨m₀, hm₀⟩, hf_lsc, hf_qc⟩
  refine IsDirectAbstractConvex.isRealAbstractConvex
    ⟨abstractSupp (bddBelowLscQuasiaffineSet E) f, abstractSupp_subset _ _, fun x₀ ↦ ?_⟩
  refine ⟨fun _ ⟨q, hq, hqx⟩ ↦ hqx ▸ hq.2 x₀, fun b hb ↦ ?_⟩
  by_contra! hbf
  let m : ℝ := min m₀ b
  let α : ℝ := (b + f x₀) / 2
  have hα_def : α = (b + f x₀) / 2 := rfl
  have hmα : m ≤ α := (min_le_right m₀ b).trans (by linarith [hα_def])
  have hmf : ∀ x : (Set.univ : Set E), m ≤ (Set.univ : Set E).domRestrict f x :=
    fun x ↦ (min_le_left m₀ b).trans (hm₀ ⟨x.1, rfl⟩)
  have hf_on : (Set.univ : Set E).domRestrict f ∈ lscQuasiconvexOnSet Set.univ ℝ :=
    domRestrict_mem_lscQuasiconvexOnSet_iff.mpr
      ⟨lowerSemicontinuousOn_univ_iff.mpr hf_lsc, hf_qc⟩
  have hα_lt : α < (Set.univ : Set E).domRestrict f ⟨x₀, trivial⟩ := by
    rw [domRestrict_apply]; linarith [hα_def]
  obtain ⟨ℓ, γ, _, hq_le, hq_eq⟩ :=
    exists_lscQuasiaffineOn_le_eq convex_univ hf_on.1 hf_on.2 hmα hmf hα_lt
  let q : E → ℝ := linearThresholdStep ℓ γ m α
  have hq_bdd : BddBelow (Set.range q) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only [q]
    rcases lt_or_ge γ (ℓ x) with hlt | hle
    · rw [linearThresholdStep_of_lt hlt]; exact hmα
    · rw [linearThresholdStep_of_le hle]
  have hq_mem : q ∈ bddBelowLscQuasiaffineSet E :=
    ⟨hq_bdd, lowerSemicontinuous_linearThresholdStep hmα ℓ γ,
      quasilinearOn_linearThresholdStep convex_univ hmα ℓ γ⟩
  have hq_supp : q ∈ abstractSupp (bddBelowLscQuasiaffineSet E) f :=
    ⟨hq_mem, fun x ↦ hq_le ⟨x, trivial⟩⟩
  have hqb : α ≤ b := hq_eq ▸ hb ⟨q, hq_supp, rfl⟩
  linarith [hα_def]

/-- Every bounded-below global lower semicontinuous quasiconvex function `f : E → ℝ` is
abstract convex (and directly abstract convex) with respect to `lscQuasiaffineSet E ℝ`. -/
theorem isRealAbstractConvex_lscQuasiaffineSet_of_bddBelow {f : E → ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_qc : QuasiconvexOn ℝ Set.univ f)
    (hf_bdd : BddBelow (Set.range f)) :
    IsRealAbstractConvex (lscQuasiaffineSet E ℝ) f :=
  (isSupremalGenerator_bddBelowLscQuasiaffineSet.2 ⟨hf_bdd, hf_lsc, hf_qc⟩).mono
    bddBelowLscQuasiaffineSet_subset_lscQuasiaffineSet

/-- **Compact-Domain Real-Valued Dutta–Rubinov Theorem**: on any compact convex subset
`D : Set E` of a real locally convex topological vector space, every lower semicontinuous
quasiconvex function `D → ℝ` is automatically bounded below, so `lscQuasiaffineOnSet D ℝ` is a
supremal generator of `lscQuasiconvexOnSet D ℝ`. -/
theorem isSupremalGenerator_lscQuasiaffineOnSet_of_isCompact {D : Set E}
    (hD_conv : Convex ℝ D) (hD_comp : IsCompact D) :
    IsSupremalGenerator (lscQuasiaffineOnSet D ℝ) (lscQuasiconvexOnSet D ℝ) := by
  refine ⟨lscQuasiaffineOnSet_subset_lscQuasiconvexOnSet D, fun f hf ↦ ?_⟩
  have hcomp : IsCompact (Set.univ : Set D) := isCompact_iff_isCompact_univ.mp hD_comp
  have hbdd : BddBelow (Set.range f) := by
    simpa [Set.image_univ] using hf.1.lowerSemicontinuousOn _ |>.bddBelow_of_isCompact hcomp
  exact (isDirectAbstractConvex_bddBelowLscQuasiaffineOnSet hD_conv
    ⟨hbdd, hf.1, hf.2⟩).isRealAbstractConvex.mono
    (bddBelowLscQuasiaffineOnSet_subset_lscQuasiaffineOnSet D)

/-- Euclidean specialization of the compact-domain real-valued Dutta–Rubinov theorem on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isSupremalGenerator_lscQuasiaffineOnSet_euclidean_of_isCompact (n : ℕ)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_conv : Convex ℝ D) (hD_comp : IsCompact D) :
    IsSupremalGenerator (lscQuasiaffineOnSet D ℝ) (lscQuasiconvexOnSet D ℝ) :=
  isSupremalGenerator_lscQuasiaffineOnSet_of_isCompact hD_conv hD_comp

/-- Euclidean specialization of the global extended-real Dutta–Rubinov theorem on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isERealSupremalGenerator_lscQuasiaffineSet_euclidean (n : ℕ) :
    IsERealSupremalGenerator
      (lscQuasiaffineSet (EuclideanSpace ℝ (Fin n)) EReal)
      (lscQuasiconvexSet (EuclideanSpace ℝ (Fin n)) EReal) :=
  isERealSupremalGenerator_lscQuasiaffineSet

end BoundedBelow

/-! ### 4. Sharpness Counterexample on `EuclideanSpace ℝ (Fin 2)` -/

section Counterexample

/-- Explicit unbounded-below lower semicontinuous quasiconvex witness on
`EuclideanSpace ℝ (Fin 2)`: `0` on the open right half-plane `{z | 0 < z 0}`, `-1` on
`{z | z 0 ≤ 0 ∧ z 1 < 2}`, and `-z 1` on `{z | z 0 ≤ 0 ∧ 2 ≤ z 1}`. -/
noncomputable def unboundedQuasiconvexWitness (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  have := Classical.propDecidable (0 < z 0)
  have := Classical.propDecidable (z 1 < 2)
  if 0 < z 0 then 0 else if z 1 < 2 then -1 else -z 1

theorem unboundedQuasiconvexWitness_def (z : EuclideanSpace ℝ (Fin 2)) :
    unboundedQuasiconvexWitness z =
      (have := Classical.propDecidable (0 < z 0);
       have := Classical.propDecidable (z 1 < 2);
       if 0 < z 0 then 0 else if z 1 < 2 then -1 else -z 1) := rfl

@[simp, grind =]
theorem unboundedQuasiconvexWitness_of_pos {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 < z 0) :
    unboundedQuasiconvexWitness z = 0 := by
  simp [unboundedQuasiconvexWitness_def, hz]

/-- Evaluation of `unboundedQuasiconvexWitness` on the strip `{z | z 0 ≤ 0 ∧ z 1 < 2}`. -/
theorem unboundedQuasiconvexWitness_of_nonpos_lt {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : z 0 ≤ 0) (hz1 : z 1 < 2) : unboundedQuasiconvexWitness z = -1 := by
  simp [unboundedQuasiconvexWitness_def, not_lt.mpr hz0, hz1]

/-- Evaluation of `unboundedQuasiconvexWitness` on the quadrant `{z | z 0 ≤ 0 ∧ 2 ≤ z 1}`. -/
theorem unboundedQuasiconvexWitness_of_nonpos_ge {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : z 0 ≤ 0) (hz1 : 2 ≤ z 1) : unboundedQuasiconvexWitness z = -z 1 := by
  simp [unboundedQuasiconvexWitness_def, not_lt.mpr hz0, not_lt.mpr hz1]

/-- On the closed left half-plane `{z | z 0 ≤ 0}`, `unboundedQuasiconvexWitness` is at most
`-1`. -/
theorem unboundedQuasiconvexWitness_le_neg_one {z : EuclideanSpace ℝ (Fin 2)} (hz0 : z 0 ≤ 0) :
    unboundedQuasiconvexWitness z ≤ -1 := by
  rcases lt_or_ge (z 1) 2 with hz1 | hz1
  · rw [unboundedQuasiconvexWitness_of_nonpos_lt hz0 hz1]
  · rw [unboundedQuasiconvexWitness_of_nonpos_ge hz0 hz1]; linarith

private theorem preimage_Iic_unboundedQuasiconvexWitness (r : ℝ) :
    IsClosed {z : EuclideanSpace ℝ (Fin 2) | unboundedQuasiconvexWitness z ≤ r} ∧
      Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | unboundedQuasiconvexWitness z ≤ r} := by
  have hcl0 : IsClosed {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ 0} :=
    isClosed_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hcv0 : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ 0} :=
    convex_halfSpace_le_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0
  have hcl1 : ∀ c : ℝ, IsClosed {z : EuclideanSpace ℝ (Fin 2) | c ≤ z 1} := fun c ↦
    isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hcv1 : ∀ c : ℝ, Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | c ≤ z 1} := fun c ↦ by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have h1 : a * c ≤ a * x 1 := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * c ≤ b * y 1 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  rcases le_or_gt 0 r with hr0 | hr0
  · have heq : {z : EuclideanSpace ℝ (Fin 2) | unboundedQuasiconvexWitness z ≤ r} = Set.univ := by
      ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
      rcases lt_or_ge 0 (z 0) with hz0 | hz0
      · rw [unboundedQuasiconvexWitness_of_pos hz0]; exact hr0
      · exact (unboundedQuasiconvexWitness_le_neg_one hz0).trans (by linarith)
    rw [heq]; exact ⟨isClosed_univ, convex_univ⟩
  · rcases le_or_gt (-1) r with hr1 | hr1
    · have heq : {z : EuclideanSpace ℝ (Fin 2) | unboundedQuasiconvexWitness z ≤ r} =
          {z | z 0 ≤ 0} := by
        ext z; simp only [mem_ofPred_eq]
        refine ⟨fun hz ↦ ?_, fun hz0 ↦ (unboundedQuasiconvexWitness_le_neg_one hz0).trans hr1⟩
        by_contra! hz0
        rw [unboundedQuasiconvexWitness_of_pos hz0] at hz
        exact absurd hz (not_le.mpr hr0)
      rw [heq]; exact ⟨hcl0, hcv0⟩
    · rcases lt_or_ge (-2) r with hr2 | hr2
      · have heq : {z : EuclideanSpace ℝ (Fin 2) | unboundedQuasiconvexWitness z ≤ r} =
            {z | z 0 ≤ 0} ∩ {z | 2 ≤ z 1} := by
          ext z; simp only [mem_ofPred_eq, mem_inter_iff]
          constructor
          · intro hz
            have hz0 : z 0 ≤ 0 := by
              by_contra! hpos
              rw [unboundedQuasiconvexWitness_of_pos hpos] at hz
              linarith
            refine ⟨hz0, ?_⟩
            by_contra! hz1
            rw [unboundedQuasiconvexWitness_of_nonpos_lt hz0 hz1] at hz
            linarith
          · rintro ⟨hz0, hz1⟩
            rw [unboundedQuasiconvexWitness_of_nonpos_ge hz0 hz1]; linarith
        rw [heq]; exact ⟨hcl0.inter (hcl1 2), hcv0.inter (hcv1 2)⟩
      · have heq : {z : EuclideanSpace ℝ (Fin 2) | unboundedQuasiconvexWitness z ≤ r} =
            {z | z 0 ≤ 0} ∩ {z | -r ≤ z 1} := by
          ext z; simp only [mem_ofPred_eq, mem_inter_iff]
          constructor
          · intro hz
            have hz0 : z 0 ≤ 0 := by
              by_contra! hpos
              rw [unboundedQuasiconvexWitness_of_pos hpos] at hz
              linarith
            have hz1 : 2 ≤ z 1 := by
              by_contra! hlt
              rw [unboundedQuasiconvexWitness_of_nonpos_lt hz0 hlt] at hz
              linarith
            rw [unboundedQuasiconvexWitness_of_nonpos_ge hz0 hz1] at hz
            exact ⟨hz0, by linarith⟩
          · rintro ⟨hz0, hz1⟩
            have hz1' : 2 ≤ z 1 := by linarith
            rw [unboundedQuasiconvexWitness_of_nonpos_ge hz0 hz1']; linarith
        rw [heq]; exact ⟨hcl0.inter (hcl1 (-r)), hcv0.inter (hcv1 (-r))⟩

/-- `unboundedQuasiconvexWitness` is lower semicontinuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lowerSemicontinuous_unboundedQuasiconvexWitness :
    LowerSemicontinuous unboundedQuasiconvexWitness :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr
    fun r ↦ (preimage_Iic_unboundedQuasiconvexWitness r).1

/-- `unboundedQuasiconvexWitness` is quasiconvex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem quasiconvexOn_unboundedQuasiconvexWitness :
    QuasiconvexOn ℝ Set.univ unboundedQuasiconvexWitness := fun r ↦ by
  simpa using (preimage_Iic_unboundedQuasiconvexWitness r).2

/-- Every real-valued quasiaffine minorant `q ≤ unboundedQuasiconvexWitness` (even without assuming
lower semicontinuity of `q`) satisfies `q !₂[1, 0] ≤ -1` (strictly below `0`). -/
theorem quasilinearOn_le_unboundedQuasiconvexWitness_apply_le_neg_one
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : QuasilinearOn ℝ Set.univ q)
    (hle : q ≤ unboundedQuasiconvexWitness) : q !₂[1, 0] ≤ -1 := by
  by_contra! hgt
  let c : ℝ := (q !₂[1, 0] - 1) / 2
  have hc_def : c = (q !₂[1, 0] - 1) / 2 := rfl
  have hc_gt : -1 < c := by linarith [hc_def]
  have hc_lt : c < q !₂[1, 0] := by linarith [hc_def]
  have hstep1 : ∀ y : ℝ, c < q !₂[2, y] := by
    intro y
    by_contra! hq2
    have hq0 : q !₂[0, -y] ≤ c := by
      have hw0 : unboundedQuasiconvexWitness !₂[0, -y] ≤ -1 :=
        unboundedQuasiconvexWitness_le_neg_one (by simp)
      exact (hle !₂[0, -y]).trans (hw0.trans hc_gt.le)
    have hcomb : (1 / 2 : ℝ) • !₂[2, y] + (1 / 2 : ℝ) • !₂[0, -y] = !₂[1, 0] := by
      ext i; fin_cases i <;> simp
    have hq1 := (hq.1 c) ⟨trivial, hq2⟩ ⟨trivial, hq0⟩
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [hcomb] at hq1
    linarith [hq1.2]
  let β : ℝ := q !₂[-1, 0]
  have hβ_le : β ≤ -1 := by
    have hw : unboundedQuasiconvexWitness !₂[-1, 0] ≤ -1 :=
      unboundedQuasiconvexWitness_le_neg_one (by simp)
    exact (hle !₂[-1, 0]).trans hw
  let Y : ℝ := max 2 (-β + 1)
  have hY2 : 2 ≤ Y := le_max_left _ _
  have hYβ : -β + 1 ≤ Y := le_max_right _ _
  have hqY_lt : q !₂[0, Y] < β := by
    have hwY : unboundedQuasiconvexWitness !₂[0, Y] = -Y :=
      unboundedQuasiconvexWitness_of_nonpos_ge (by simp) (by simpa using hY2)
    have h1 := (hle !₂[0, Y]).trans_eq hwY
    linarith
  have hq3Y : β ≤ q !₂[2, 3 * Y] := (hβ_le.trans hc_gt.le).trans (hstep1 (3 * Y)).le
  have hcomb2 : (2 / 3 : ℝ) • !₂[-1, 0] + (1 / 3 : ℝ) • !₂[2, 3 * Y] = !₂[0, Y] := by
    ext i; fin_cases i
    · simp; norm_num
    · simp
  have hq_conc := (hq.2 β) ⟨trivial, le_rfl⟩ ⟨trivial, hq3Y⟩
    (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  rw [hcomb2] at hq_conc
  linarith [hq_conc.2]

/-- `unboundedQuasiconvexWitness` is not abstract convex with respect to real-valued lower
semicontinuous quasiaffine functions on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isRealAbstractConvex_lscQuasiaffineSet_witness :
    ¬ IsRealAbstractConvex (lscQuasiaffineSet (EuclideanSpace ℝ (Fin 2)) ℝ)
        unboundedQuasiconvexWitness := by
  intro habs
  rw [isRealAbstractConvex_iff_forall_isLUB_abstractSupp,
    isVerticallyClosed_lscQuasiaffineSet.verticalClosure_eq] at habs
  have hlub := habs !₂[1, 0]
  have hub : (-1 : ℝ) ∈ upperBounds
      ((fun u : EuclideanSpace ℝ (Fin 2) → ℝ ↦ u !₂[1, 0]) ''
        abstractSupp (lscQuasiaffineSet (EuclideanSpace ℝ (Fin 2)) ℝ)
          unboundedQuasiconvexWitness) := by
    rintro _ ⟨q, ⟨hq_mem, hq_le⟩, rfl⟩
    exact quasilinearOn_le_unboundedQuasiconvexWitness_apply_le_neg_one hq_mem.2 hq_le
  have hle : unboundedQuasiconvexWitness !₂[1, 0] ≤ -1 := hlub.2 hub
  have h0 : unboundedQuasiconvexWitness !₂[1, 0] = 0 :=
    unboundedQuasiconvexWitness_of_pos (by simp)
  linarith

/-- Without a boundedness-below hypothesis, the real-valued lower semicontinuous quasiaffine
functions do not form a supremal generator of all real-valued lower semicontinuous quasiconvex
functions on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isSupremalGenerator_lscQuasiaffineSet_euclidean_two :
    ¬ IsSupremalGenerator (lscQuasiaffineSet (EuclideanSpace ℝ (Fin 2)) ℝ)
        (lscQuasiconvexSet (EuclideanSpace ℝ (Fin 2)) ℝ) := fun hgen ↦
  not_isRealAbstractConvex_lscQuasiaffineSet_witness
    (hgen.2 ⟨lowerSemicontinuous_unboundedQuasiconvexWitness,
      quasiconvexOn_unboundedQuasiconvexWitness⟩)

end Counterexample

end Convex
