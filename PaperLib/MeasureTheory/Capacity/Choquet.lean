/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.SupClosed
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Choquet Capacities and Choquet's Capacitability Theorem

This module develops Choquet's difference inequality for monotone submodular functions,
alternating capacities of order two on compact subsets (`TopologicalSpace.Compacts X`),
extended-real and real-valued inner and outer capacities, and Choquet's capacitability theorem,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.IsRightContinuousOnCompacts`,
  `PaperLib.MeasureTheory.IsAlternatingCapacityOfOrderTwo`: right-continuity on compact sets and
  Choquet's alternating capacities of order two on `TopologicalSpace.Compacts X`.
- `PaperLib.MeasureTheory.innerCapacityE`, `PaperLib.MeasureTheory.outerCapacityE`,
  `PaperLib.MeasureTheory.innerCapacity`, `PaperLib.MeasureTheory.outerCapacity`:
  extended-real and real-valued inner and outer capacities.
- `PaperLib.MeasureTheory.diracCapacity`, `PaperLib.MeasureTheory.hitsIooCapacity`:
  concrete alternating and non-right-continuous monotone submodular capacities on `ℝ`.

## Main results

In `PaperLib.IsSubmodular`:
- `finsetSup'_sub_le_sum_sub`, `finsetSup_sub_le_sum_sub`, `biUnion_sub_le_sum_sub`:
  Choquet's difference inequality on lattices and set families.

In `PaperLib.MeasureTheory`:
- `submodular_biUnion_sub_le_sum_sub`: Choquet's difference inequality on lattice families of sets.
- `exists_compacts_sup_eq_of_subset_union`:
  compact splitting for open binary covers in normal Hausdorff spaces.
- `tendsto_of_antitone_compacts`, `iInf_of_antitone_compacts`:
  downward continuity along decreasing sequences of compact sets.

In `PaperLib.MeasureTheory.IsAlternatingCapacityOfOrderTwo`:
- `innerCapacityE_union_add_inter_le_of_isOpen`, `isSubmodular_outerCapacityE`,
  `isSubmodular_outerCapacity`, `outerCapacityE_iUnion_of_monotone`,
  `outerCapacity_iUnion_of_monotone`:
  submodularity and monotone upward continuity of outer capacities.
- `innerCapacityE_eq_outerCapacityE_of_analyticSet`,
  `innerCapacity_eq_outerCapacity_of_analyticSet`,
  `innerCapacity_eq_outerCapacity_of_measurableSet`,
  `isSubmodular_outerCapacity_of_compactSpace`,
  `innerCapacity_eq_outerCapacity_of_analyticSet_of_compactSpace`,
  `innerCapacity_eq_outerCapacity_of_measurableSet_of_compactSpace`:
  Choquet's capacitability theorem for analytic sets and Borel sets in Polish and compact spaces.

## References

- G. Choquet, *Theory of capacities*, Ann. Inst. Fourier (Grenoble) **5** (1953–1954), 131–295,
  `doi:10.5802/aif.53`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, `doi:10.1007/978-1-4612-4190-4`, ISBN 0-387-94374-9.
- D. Denneberg, *Non-Additive Measure and Integral*, Kluwer Academic Publishers, Dordrecht, 1994,
  `doi:10.1007/978-94-017-2434-0`.

## Tags

Choquet capacity, alternating capacity, submodular function, capacitability, analytic set
-/

public section

open Filter Set Topology
open _root_.MeasureTheory

namespace PaperLib

/-! ### Choquet's Difference Inequality -/

namespace IsSubmodular

section LatticeDiff

variable {L G ι : Type*} [Lattice L] [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]

private lemma one_step_sub_le {φ : L → G} (hmono : Monotone φ)
    (hsub : TauCeti.IsSubmodular φ) {a b c : L} (hab : a ≤ b) :
    φ (b ⊔ c) - φ (a ⊔ c) ≤ φ b - φ a := by
  have hs := hsub.apply b (a ⊔ c)
  rw [← sup_assoc, sup_eq_left.mpr hab] at hs
  have hsum : φ (b ⊔ c) + φ a ≤ φ b + φ (a ⊔ c) :=
    (add_le_add_right (hmono (le_inf hab le_sup_left)) (φ (b ⊔ c))).trans hs
  calc φ (b ⊔ c) - φ (a ⊔ c) = (φ (b ⊔ c) + φ a) - (φ a + φ (a ⊔ c)) := by abel
    _ ≤ (φ b + φ (a ⊔ c)) - (φ a + φ (a ⊔ c)) := sub_le_sub_right hsum _
    _ = φ b - φ a := by abel

private lemma two_sub_le_sum_sub {φ : L → G} (hmono : Monotone φ)
    (hsub : TauCeti.IsSubmodular φ) {a₁ b₁ a₂ b₂ : L} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    φ (b₁ ⊔ b₂) - φ (a₁ ⊔ a₂) ≤ (φ b₁ - φ a₁) + (φ b₂ - φ a₂) := by
  have s1 := one_step_sub_le hmono hsub (c := a₂) h₁
  have s2 : φ (b₁ ⊔ b₂) - φ (b₁ ⊔ a₂) ≤ φ b₂ - φ a₂ := by
    simpa only [sup_comm b₁] using one_step_sub_le hmono hsub (c := b₁) h₂
  calc φ (b₁ ⊔ b₂) - φ (a₁ ⊔ a₂)
      = (φ (b₁ ⊔ b₂) - φ (b₁ ⊔ a₂)) + (φ (b₁ ⊔ a₂) - φ (a₁ ⊔ a₂)) := by abel
    _ ≤ (φ b₂ - φ a₂) + (φ b₁ - φ a₁) := add_le_add s2 s1
    _ = (φ b₁ - φ a₁) + (φ b₂ - φ a₂) := add_comm _ _

/-- **Choquet's difference inequality** on a lattice: for a monotone submodular `φ`, the increase
from `s.sup' hs a` to `s.sup' hs b` is at most `∑ i ∈ s, (φ (b i) - φ (a i))`. -/
theorem finsetSup'_sub_le_sum_sub {φ : L → G} (hmono : Monotone φ)
    (hsub : TauCeti.IsSubmodular φ) {s : Finset ι} (hs : s.Nonempty) (a b : ι → L)
    (hab : ∀ i ∈ s, a i ≤ b i) :
    φ (s.sup' hs b) - φ (s.sup' hs a) ≤ ∑ i ∈ s, (φ (b i) - φ (a i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons j t hj ht ih =>
    have hab_t : ∀ i ∈ t, a i ≤ b i := fun i hi ↦ hab i (Finset.mem_cons_of_mem hi)
    have hle_t : t.sup' ht a ≤ t.sup' ht b :=
      Finset.sup'_le ht a fun i hi ↦ (hab_t i hi).trans (Finset.le_sup' b hi)
    rw [Finset.sup'_cons, Finset.sup'_cons, Finset.sum_cons]
    exact (two_sub_le_sum_sub hmono hsub (hab j (Finset.mem_cons_self j t)) hle_t).trans
      (add_le_add le_rfl (ih hab_t))

/-- **Choquet's difference inequality** on a lattice with bottom element. -/
theorem finsetSup_sub_le_sum_sub [OrderBot L] {φ : L → G} (hmono : Monotone φ)
    (hsub : TauCeti.IsSubmodular φ) (s : Finset ι) (a b : ι → L) (hab : ∀ i ∈ s, a i ≤ b i) :
    φ (s.sup b) - φ (s.sup a) ≤ ∑ i ∈ s, (φ (b i) - φ (a i)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · simpa only [Finset.sup'_eq_sup] using finsetSup'_sub_le_sum_sub hmono hsub hs a b hab

/-- **Choquet's difference inequality** for globally monotone submodular set functions. -/
theorem biUnion_sub_le_sum_sub {α : Type*} {φ : Set α → G} (hmono : Monotone φ)
    (hsub : TauCeti.IsSubmodular φ) (s : Finset ι) (A B : ι → Set α)
    (hAB : ∀ i ∈ s, A i ⊆ B i) :
    φ (⋃ i ∈ s, B i) - φ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, (φ (B i) - φ (A i)) := by
  simpa only [Finset.sup_set_eq_biUnion] using finsetSup_sub_le_sum_sub hmono hsub s A B hAB

end LatticeDiff

end IsSubmodular

namespace MeasureTheory

/-- **Choquet's difference inequality** on a lattice family `ℱ ⊆ Set α` closed under binary
unions, binary intersections, and containing `∅`. -/
theorem submodular_biUnion_sub_le_sum_sub {α ι : Type*} {ℱ : Set (Set α)}
    (hsup : SupClosed ℱ) (hinf : InfClosed ℱ) (hempty : ∅ ∈ ℱ) {φ : Set α → ℝ}
    (hmono : ∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → A ⊆ B → φ A ≤ φ B)
    (hsub : ∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → φ (A ∪ B) + φ (A ∩ B) ≤ φ A + φ B)
    (s : Finset ι) (A B : ι → Set α) (hAB : ∀ i ∈ s, A i ∈ ℱ ∧ B i ∈ ℱ ∧ A i ⊆ B i) :
    φ (⋃ i ∈ s, B i) - φ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, (φ (B i) - φ (A i)) := by
  -- Step 1: Equip `{S : Set α // S ∈ ℱ}` with the induced bounded-below lattice structure.
  let L := {S : Set α // S ∈ ℱ}
  let instLat : Lattice L :=
    { sup := fun X Y ↦ ⟨X.1 ∪ Y.1, hsup X.2 Y.2⟩
      inf := fun X Y ↦ ⟨X.1 ∩ Y.1, hinf X.2 Y.2⟩
      le := fun X Y ↦ X.1 ⊆ Y.1
      le_refl := fun _ ↦ Subset.rfl
      le_trans := fun _ _ _ ↦ Subset.trans
      le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (Subset.antisymm h₁ h₂)
      le_sup_left := fun _ _ ↦ subset_union_left
      le_sup_right := fun _ _ ↦ subset_union_right
      sup_le := fun _ _ _ ↦ union_subset
      inf_le_left := fun _ _ ↦ inter_subset_left
      inf_le_right := fun _ _ ↦ inter_subset_right
      le_inf := fun _ _ _ ↦ subset_inter }
  let instBot : OrderBot L := { bot := ⟨∅, hempty⟩, bot_le := fun _ ↦ empty_subset _ }
  let φL : L → ℝ := fun X ↦ φ X.1
  have hmonoL : Monotone φL := fun X Y hXY ↦ hmono X.2 Y.2 hXY
  have hsubL : TauCeti.IsSubmodular φL := (TauCeti.isSubmodular_def φL).2 fun X Y ↦ hsub X.2 Y.2
  -- Step 2: Apply the lattice difference inequality to truncated sequences `aL`, `bL` in `L`.
  classical
  let aL : ι → L := fun i ↦ if hi : i ∈ s then ⟨A i, (hAB i hi).1⟩ else ⊥
  let bL : ι → L := fun i ↦ if hi : i ∈ s then ⟨B i, (hAB i hi).2.1⟩ else ⊥
  have habL : ∀ i ∈ s, aL i ≤ bL i := fun i hi ↦ by
    change (aL i).1 ⊆ (bL i).1; simp [aL, bL, hi, (hAB i hi).2.2]
  have hineq := IsSubmodular.finsetSup_sub_le_sum_sub hmonoL hsubL s aL bL habL
  have hcoe_sup : ∀ (t : Finset ι) (f : ι → L), (t.sup f).1 = ⋃ i ∈ t, (f i).1 := by
    intro t f; induction t using Finset.cons_induction with
    | empty => ext x; simp [Finset.sup_empty, show (⊥ : L).1 = ∅ from rfl]
    | cons j t hj ih =>
      rw [Finset.sup_cons]; change (f j).1 ∪ (t.sup f).1 = _; rw [ih]; ext x; simp
  have hA_eq : (s.sup aL).1 = ⋃ i ∈ s, A i :=
    (hcoe_sup s aL).trans (iUnion₂_congr fun i hi ↦ by simp [aL, hi])
  have hB_eq : (s.sup bL).1 = ⋃ i ∈ s, B i :=
    (hcoe_sup s bL).trans (iUnion₂_congr fun i hi ↦ by simp [bL, hi])
  have hsum_eq : ∑ i ∈ s, (φL (bL i) - φL (aL i)) = ∑ i ∈ s, (φ (B i) - φ (A i)) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [φL, aL, bL, hi]
  simpa only [φL, hA_eq, hB_eq, hsum_eq] using hineq

/-! ### Alternating Capacities of Order Two and Inner/Outer Capacities -/

/-- A function `φ : Compacts X → ℝ` is *right-continuous on compacts* if for every compact `K` and
`ε > 0`, there is an open neighborhood `U ⊇ K` such that `φ K' < φ K + ε` for all `K' ⊆ U`. -/
@[expose] def IsRightContinuousOnCompacts {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) : Prop :=
  ∀ (K : TopologicalSpace.Compacts X) {ε : ℝ}, 0 < ε → ∃ U : Set X, IsOpen U ∧
    (K : Set X) ⊆ U ∧ ∀ K' : TopologicalSpace.Compacts X, (K' : Set X) ⊆ U → φ K' < φ K + ε

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsRightContinuousOnCompacts`. -/
theorem isRightContinuousOnCompacts_def {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) : IsRightContinuousOnCompacts φ ↔
      ∀ (K : TopologicalSpace.Compacts X) {ε : ℝ}, 0 < ε → ∃ U : Set X, IsOpen U ∧
        (K : Set X) ⊆ U ∧ ∀ K' : TopologicalSpace.Compacts X, (K' : Set X) ⊆ U → φ K' < φ K + ε :=
  Iff.rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsRightContinuousOnCompacts`. -/
theorem isRightContinuousOnCompacts_iff {X : Type*} [TopologicalSpace X]
    {φ : TopologicalSpace.Compacts X → ℝ} : IsRightContinuousOnCompacts φ ↔
      ∀ (K : TopologicalSpace.Compacts X) {ε : ℝ}, 0 < ε → ∃ U : Set X, IsOpen U ∧
        (K : Set X) ⊆ U ∧ ∀ K' : TopologicalSpace.Compacts X, (K' : Set X) ⊆ U → φ K' < φ K + ε :=
  Iff.rfl

/-- A function `φ : Compacts X → ℝ` on a Hausdorff space is an *alternating capacity of order two*
if it is monotone, submodular on `Compacts X`, and right-continuous on compact sets. -/
@[expose] def IsAlternatingCapacityOfOrderTwo {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : TopologicalSpace.Compacts X → ℝ) : Prop :=
  Monotone φ ∧ TauCeti.IsSubmodular φ ∧ IsRightContinuousOnCompacts φ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsAlternatingCapacityOfOrderTwo`. -/
theorem isAlternatingCapacityOfOrderTwo_def {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : TopologicalSpace.Compacts X → ℝ) : IsAlternatingCapacityOfOrderTwo φ ↔
      Monotone φ ∧ TauCeti.IsSubmodular φ ∧ IsRightContinuousOnCompacts φ := Iff.rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsAlternatingCapacityOfOrderTwo`. -/
theorem isAlternatingCapacityOfOrderTwo_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : TopologicalSpace.Compacts X → ℝ} : IsAlternatingCapacityOfOrderTwo φ ↔
      Monotone φ ∧ TauCeti.IsSubmodular φ ∧ IsRightContinuousOnCompacts φ := Iff.rfl

namespace IsAlternatingCapacityOfOrderTwo
variable {X : Type*} [TopologicalSpace X] [T2Space X] {φ : TopologicalSpace.Compacts X → ℝ}
/-- Monotonicity extracted from `PaperLib.MeasureTheory.IsAlternatingCapacityOfOrderTwo`. -/
theorem monotone (hφ : IsAlternatingCapacityOfOrderTwo φ) : Monotone φ := hφ.1

/-- Submodularity extracted from `PaperLib.MeasureTheory.IsAlternatingCapacityOfOrderTwo`. -/
theorem isSubmodular (hφ : IsAlternatingCapacityOfOrderTwo φ) : TauCeti.IsSubmodular φ := hφ.2.1

/-- Right-continuity on compacts extracted from `IsAlternatingCapacityOfOrderTwo`. -/
theorem isRightContinuousOnCompacts (hφ : IsAlternatingCapacityOfOrderTwo φ) :
    IsRightContinuousOnCompacts φ := hφ.2.2
end IsAlternatingCapacityOfOrderTwo

/-- Extended-real inner capacity of a set `S : Set X`. -/
@[expose] noncomputable def innerCapacityE {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) : EReal :=
  ⨆ (K : TopologicalSpace.Compacts X) (_ : (K : Set X) ⊆ S), (φ K : EReal)

/-- Definitional unfolding of `PaperLib.MeasureTheory.innerCapacityE`. -/
theorem innerCapacityE_def {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) : innerCapacityE φ S =
      ⨆ (K : TopologicalSpace.Compacts X) (_ : (K : Set X) ⊆ S), (φ K : EReal) := rfl

/-- Extended-real outer capacity of a set `S : Set X`. -/
@[expose] noncomputable def outerCapacityE {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) : EReal :=
  ⨅ (U : Set X) (_ : IsOpen U) (_ : S ⊆ U), innerCapacityE φ U

/-- Definitional unfolding of `PaperLib.MeasureTheory.outerCapacityE`. -/
theorem outerCapacityE_def {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) :
    outerCapacityE φ S = ⨅ (U : Set X) (_ : IsOpen U) (_ : S ⊆ U), innerCapacityE φ U := rfl

/-- Real-valued inner capacity of a set `S : Set X`. Well-behaved when `φ` is bounded above. -/
@[expose] noncomputable def innerCapacity {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) : ℝ :=
  sSup (φ '' {K : TopologicalSpace.Compacts X | (K : Set X) ⊆ S})

/-- Definitional unfolding of `PaperLib.MeasureTheory.innerCapacity`. -/
theorem innerCapacity_def {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) :
    innerCapacity φ S = sSup (φ '' {K : TopologicalSpace.Compacts X | (K : Set X) ⊆ S}) := rfl

/-- Real-valued outer capacity of a set `S : Set X`. Well-behaved when `φ` is bounded above. -/
@[expose] noncomputable def outerCapacity {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) : ℝ :=
  sInf (innerCapacity φ '' {U : Set X | IsOpen U ∧ S ⊆ U})

/-- Definitional unfolding of `PaperLib.MeasureTheory.outerCapacity`. -/
theorem outerCapacity_def {X : Type*} [TopologicalSpace X]
    (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) :
    outerCapacity φ S = sInf (innerCapacity φ '' {U : Set X | IsOpen U ∧ S ⊆ U}) := rfl

section CapacityAPI

variable {X : Type*} [TopologicalSpace X] {φ : TopologicalSpace.Compacts X → ℝ}

private lemma ereal_le_of_forall_pos_le_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((b + ε : ℝ) : EReal)) : a ≤ (b : EReal) :=
  EReal.le_of_forall_lt_iff_le.1 fun z hz ↦
    (h (z - b) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hz))).trans_eq (by rw [add_sub_cancel])

private lemma coe_sSup_eq_iSup {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddAbove A) :
    ((sSup A : ℝ) : EReal) = ⨆ x ∈ A, (x : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 (le_csSup hbdd hx))
  rcases hne with ⟨x₀, hx₀⟩; rcases hbdd with ⟨b, hb⟩
  have h_le : (⨆ x ∈ A, (x : EReal)) ≤ (b : EReal) :=
    iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 (hb hx)
  have hM_bot : (⨆ x ∈ A, (x : EReal)) ≠ ⊥ :=
    ((EReal.bot_lt_coe x₀).trans_le (le_biSup (fun y : ℝ ↦ (y : EReal)) hx₀)).ne'
  lift (⨆ x ∈ A, (x : EReal)) to ℝ using ⟨(h_le.trans_lt (EReal.coe_lt_top b)).ne, hM_bot⟩ with M hM
  exact EReal.coe_le_coe_iff.2 (csSup_le ⟨x₀, hx₀⟩ fun x hx ↦
    EReal.coe_le_coe_iff.1 (hM ▸ le_biSup (fun y : ℝ ↦ (y : EReal)) hx))

private lemma coe_sInf_eq_iInf {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddBelow A) :
    ((sInf A : ℝ) : EReal) = ⨅ x ∈ A, (x : EReal) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.2 (csInf_le hbdd hx)) ?_
  rcases hne with ⟨x₀, hx₀⟩; rcases hbdd with ⟨b, hb⟩
  have h_le : (b : EReal) ≤ ⨅ x ∈ A, (x : EReal) :=
    le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.2 (hb hx)
  have hm_top : (⨅ x ∈ A, (x : EReal)) ≠ ⊤ :=
    ((biInf_le (fun y : ℝ ↦ (y : EReal)) hx₀).trans_lt (EReal.coe_lt_top x₀)).ne
  lift (⨅ x ∈ A, (x : EReal)) to ℝ using
    ⟨hm_top, ((EReal.bot_lt_coe b).trans_le h_le).ne'⟩ with m hm
  exact EReal.coe_le_coe_iff.2 (le_csInf ⟨x₀, hx₀⟩ fun x hx ↦
    EReal.coe_le_coe_iff.1 (hm ▸ biInf_le (fun y : ℝ ↦ (y : EReal)) hx))

/-- Every compact subset `K ⊆ S` bounds `innerCapacityE φ S` from below. -/
theorem le_innerCapacityE {S : Set X} {K : TopologicalSpace.Compacts X} (hK : (K : Set X) ⊆ S) :
    (φ K : EReal) ≤ innerCapacityE φ S :=
  le_iSup₂ (f := fun (K' : TopologicalSpace.Compacts X) (_ : (K' : Set X) ⊆ S) ↦ (φ K' : EReal))
    K hK

/-- Characterization of upper bounds on `innerCapacityE φ S`. -/
theorem innerCapacityE_le_iff {S : Set X} {a : EReal} : innerCapacityE φ S ≤ a ↔
    ∀ K : TopologicalSpace.Compacts X, (K : Set X) ⊆ S → (φ K : EReal) ≤ a := iSup₂_le_iff

private lemma innerCapacityE_ne_bot (S : Set X) : innerCapacityE φ S ≠ ⊥ :=
  (EReal.bot_lt_coe (φ ⊥) |>.trans_le (le_innerCapacityE (S := S) (by simp))).ne'

/-- Every open superset `U ⊇ S` bounds `outerCapacityE φ S` from above via `innerCapacityE φ U`. -/
theorem outerCapacityE_le {S U : Set X} (hU : IsOpen U) (hSU : S ⊆ U) :
    outerCapacityE φ S ≤ innerCapacityE φ U := iInf₂_le_of_le U hU (iInf_le _ hSU)

/-- Characterization of lower bounds on `outerCapacityE φ S`. -/
theorem le_outerCapacityE_iff {S : Set X} {a : EReal} :
    a ≤ outerCapacityE φ S ↔ ∀ U : Set X, IsOpen U → S ⊆ U → a ≤ innerCapacityE φ U :=
  ⟨fun h _ hU hSU ↦ h.trans (outerCapacityE_le hU hSU),
    fun h ↦ le_iInf₂ fun U hU ↦ le_iInf fun hSU ↦ h U hU hSU⟩

private lemma outerCapacityE_ne_bot (S : Set X) : outerCapacityE φ S ≠ ⊥ :=
  (EReal.bot_lt_coe (φ ⊥) |>.trans_le
    (le_outerCapacityE_iff.2 fun _ _ _ ↦ le_innerCapacityE (by simp))).ne'

/-- Monotonicity of `PaperLib.MeasureTheory.innerCapacityE`. -/
theorem monotone_innerCapacityE (φ : TopologicalSpace.Compacts X → ℝ) :
    Monotone (innerCapacityE φ) := fun _ _ hST ↦
  innerCapacityE_le_iff.2 fun _ hK ↦ le_innerCapacityE (hK.trans hST)

/-- Monotonicity of `PaperLib.MeasureTheory.outerCapacityE`. -/
theorem monotone_outerCapacityE (φ : TopologicalSpace.Compacts X → ℝ) :
    Monotone (outerCapacityE φ) := fun _ _ hST ↦
  le_outerCapacityE_iff.2 fun _ hU hTU ↦ outerCapacityE_le hU (hST.trans hTU)

/-- Extended-real inner capacity is always at most outer capacity. -/
theorem innerCapacityE_le_outerCapacityE (φ : TopologicalSpace.Compacts X → ℝ) (S : Set X) :
    innerCapacityE φ S ≤ outerCapacityE φ S :=
  le_outerCapacityE_iff.2 fun _ _ hSU ↦ monotone_innerCapacityE φ hSU

/-- On open sets, extended-real outer capacity coincides with inner capacity. -/
@[simp]
theorem outerCapacityE_of_isOpen (φ : TopologicalSpace.Compacts X → ℝ) {U : Set X}
    (hU : IsOpen U) : outerCapacityE φ U = innerCapacityE φ U :=
  le_antisymm (outerCapacityE_le hU Subset.rfl) (innerCapacityE_le_outerCapacityE φ U)

/-- For a monotone capacity, extended-real inner capacity on a compact set agrees with `φ`. -/
theorem innerCapacityE_coe_compacts (hmono : Monotone φ) (K : TopologicalSpace.Compacts X) :
    innerCapacityE φ (K : Set X) = (φ K : EReal) :=
  le_antisymm (innerCapacityE_le_iff.2 fun _ hK' ↦ EReal.coe_le_coe_iff.2 (hmono hK'))
    (le_innerCapacityE Subset.rfl)

/-- For a monotone capacity, extended-real inner capacity of `∅` equals `φ ⊥`. -/
@[simp]
theorem innerCapacityE_empty (hmono : Monotone φ) :
    innerCapacityE φ (∅ : Set X) = (φ ⊥ : EReal) := by
  simpa only [TopologicalSpace.Compacts.coe_bot] using innerCapacityE_coe_compacts hmono ⊥

/-- For a monotone right-continuous capacity, extended-real outer capacity on a compact set
agrees with `φ`. -/
theorem outerCapacityE_coe_compacts (hmono : Monotone φ) (hrc : IsRightContinuousOnCompacts φ)
    (K : TopologicalSpace.Compacts X) : outerCapacityE φ (K : Set X) = (φ K : EReal) := by
  refine le_antisymm ?_ ((innerCapacityE_coe_compacts hmono K).symm.trans_le
    (innerCapacityE_le_outerCapacityE φ K))
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨U, hU, hKU, hbound⟩ := hrc K hε
  refine (outerCapacityE_le hU hKU).trans (innerCapacityE_le_iff.2 fun K' hK' ↦ ?_)
  exact_mod_cast (hbound K' hK').le

/-- For a monotone capacity, the extended-real outer capacity of `∅` equals `φ ⊥`. -/
theorem outerCapacityE_empty (hmono : Monotone φ) :
    outerCapacityE φ (∅ : Set X) = (φ ⊥ : EReal) := by
  rw [outerCapacityE_of_isOpen φ isOpen_empty, innerCapacityE_empty hmono]

/-- On a compact space, every monotone function on `Compacts X` is bounded above by `φ ⊤`. -/
theorem bddAbove_range_of_monotone_compactSpace [CompactSpace X] (hmono : Monotone φ) :
    BddAbove (Set.range φ) := ⟨φ ⊤, by rintro _ ⟨K, rfl⟩; exact hmono le_top⟩

private lemma bddAbove_inner_image (hbdd : BddAbove (Set.range φ)) (S : Set X) :
    BddAbove (φ '' {K : TopologicalSpace.Compacts X | (K : Set X) ⊆ S}) :=
  hbdd.mono (image_subset_range _ _)

private lemma nonempty_inner_image (S : Set X) :
    (φ '' {K : TopologicalSpace.Compacts X | (K : Set X) ⊆ S}).Nonempty :=
  ⟨φ ⊥, ⊥, by simp, rfl⟩

/-- When `φ` is bounded above, `innerCapacityE` is the coercion of `innerCapacity`. -/
theorem innerCapacityE_eq_coe_innerCapacity (hbdd : BddAbove (Set.range φ)) (S : Set X) :
    innerCapacityE φ S = (innerCapacity φ S : EReal) := by
  rw [innerCapacityE_def, innerCapacity_def,
    coe_sSup_eq_iSup (nonempty_inner_image S) (bddAbove_inner_image hbdd S)]
  exact le_antisymm (iSup₂_le fun K hK ↦ le_biSup (fun y : ℝ ↦ (y : EReal)) ⟨K, hK, rfl⟩)
    (iSup₂_le fun _ ⟨K, hK, hx⟩ ↦ hx ▸ le_iSup₂ (f := fun K _ ↦ (φ K : EReal)) K hK)

/-- When `φ` is bounded above, every compact `K ⊆ S` satisfies `φ K ≤ innerCapacity φ S`. -/
theorem le_innerCapacity (hbdd : BddAbove (Set.range φ)) {S : Set X}
    {K : TopologicalSpace.Compacts X} (hK : (K : Set X) ⊆ S) : φ K ≤ innerCapacity φ S :=
  EReal.coe_le_coe_iff.1 <|
    (le_innerCapacityE hK).trans_eq (innerCapacityE_eq_coe_innerCapacity hbdd S)

private lemma bddBelow_outer_image (hbdd : BddAbove (Set.range φ)) (S : Set X) :
    BddBelow (innerCapacity φ '' {U : Set X | IsOpen U ∧ S ⊆ U}) :=
  ⟨φ ⊥, by rintro _ ⟨_, _, rfl⟩; exact le_innerCapacity hbdd (by simp)⟩

private lemma nonempty_outer_image (S : Set X) :
    (innerCapacity φ '' {U : Set X | IsOpen U ∧ S ⊆ U}).Nonempty :=
  ⟨innerCapacity φ univ, univ, ⟨isOpen_univ, subset_univ _⟩, rfl⟩

/-- When `φ` is bounded above, `outerCapacityE` is the coercion of `outerCapacity`. -/
theorem outerCapacityE_eq_coe_outerCapacity (hbdd : BddAbove (Set.range φ)) (S : Set X) :
    outerCapacityE φ S = (outerCapacity φ S : EReal) := by
  rw [outerCapacityE_def, outerCapacity_def,
    coe_sInf_eq_iInf (nonempty_outer_image S) (bddBelow_outer_image hbdd S)]
  refine le_antisymm (le_iInf₂ fun y ⟨U, ⟨hU, hSU⟩, hy⟩ ↦ ?_)
    (le_iInf₂ fun U hU ↦ le_iInf fun hSU ↦ ?_)
  · rw [← hy, ← innerCapacityE_eq_coe_innerCapacity hbdd U]; exact outerCapacityE_le hU hSU
  · rw [innerCapacityE_eq_coe_innerCapacity hbdd U]
    exact biInf_le (fun y : ℝ ↦ (y : EReal)) ⟨U, ⟨hU, hSU⟩, rfl⟩

/-- When `φ` is bounded above, open supersets `U ⊇ S` bound `outerCapacity φ S`. -/
theorem outerCapacity_le (hbdd : BddAbove (Set.range φ)) {S U : Set X}
    (hU : IsOpen U) (hSU : S ⊆ U) : outerCapacity φ S ≤ innerCapacity φ U :=
  EReal.coe_le_coe_iff.1 <| by
    rw [← outerCapacityE_eq_coe_outerCapacity hbdd S, ← innerCapacityE_eq_coe_innerCapacity hbdd U]
    exact outerCapacityE_le hU hSU

/-- Monotonicity of `PaperLib.MeasureTheory.innerCapacity` when `φ` is bounded above. -/
theorem monotone_innerCapacity (hbdd : BddAbove (Set.range φ)) :
    Monotone (innerCapacity φ) := fun S T hST ↦ EReal.coe_le_coe_iff.1 <| by
  rw [← innerCapacityE_eq_coe_innerCapacity hbdd S, ← innerCapacityE_eq_coe_innerCapacity hbdd T]
  exact monotone_innerCapacityE φ hST

/-- Monotonicity of `PaperLib.MeasureTheory.outerCapacity` when `φ` is bounded above. -/
theorem monotone_outerCapacity (hbdd : BddAbove (Set.range φ)) :
    Monotone (outerCapacity φ) := fun S T hST ↦ EReal.coe_le_coe_iff.1 <| by
  rw [← outerCapacityE_eq_coe_outerCapacity hbdd S, ← outerCapacityE_eq_coe_outerCapacity hbdd T]
  exact monotone_outerCapacityE φ hST

/-- When `φ` is bounded above, real-valued inner capacity is at most outer capacity. -/
theorem innerCapacity_le_outerCapacity (hbdd : BddAbove (Set.range φ)) (S : Set X) :
    innerCapacity φ S ≤ outerCapacity φ S := EReal.coe_le_coe_iff.1 <| by
  rw [← innerCapacityE_eq_coe_innerCapacity hbdd S, ← outerCapacityE_eq_coe_outerCapacity hbdd S]
  exact innerCapacityE_le_outerCapacityE φ S

/-- When `φ` is bounded above, real-valued outer capacity on open sets equals inner capacity. -/
@[simp]
theorem outerCapacity_of_isOpen (hbdd : BddAbove (Set.range φ)) {U : Set X} (hU : IsOpen U) :
    outerCapacity φ U = innerCapacity φ U := EReal.coe_injective <| by
  rw [← outerCapacityE_eq_coe_outerCapacity hbdd U, ← innerCapacityE_eq_coe_innerCapacity hbdd U,
    outerCapacityE_of_isOpen φ hU]

/-- For a monotone capacity, real-valued inner capacity on a compact set agrees with `φ`. -/
theorem innerCapacity_coe_compacts (hmono : Monotone φ) (K : TopologicalSpace.Compacts X) :
    innerCapacity φ (K : Set X) = φ K :=
  le_antisymm
    (csSup_le (nonempty_inner_image (K : Set X)) <| by rintro _ ⟨K', hK', rfl⟩; exact hmono hK')
    (le_csSup ⟨φ K, by rintro _ ⟨K', hK', rfl⟩; exact hmono hK'⟩ ⟨K, Subset.rfl, rfl⟩)

/-- For a monotone right-continuous bounded-above capacity, real-valued outer capacity on a compact
set agrees with `φ`. -/
theorem outerCapacity_coe_compacts (hbdd : BddAbove (Set.range φ)) (hmono : Monotone φ)
    (hrc : IsRightContinuousOnCompacts φ) (K : TopologicalSpace.Compacts X) :
    outerCapacity φ (K : Set X) = φ K := EReal.coe_injective <| by
  rw [← outerCapacityE_eq_coe_outerCapacity hbdd K, outerCapacityE_coe_compacts hmono hrc K]

end CapacityAPI

/-! ### Positive and Non-Right-Continuous Examples on `ℝ` -/

/-- The Dirac capacity concentrated at `0 : ℝ`. -/
@[expose] noncomputable def diracCapacity (K : TopologicalSpace.Compacts ℝ) : ℝ := by
  classical
  exact if (0 : ℝ) ∈ (K : Set ℝ) then 1 else 0

/-- Definitional formula for `PaperLib.MeasureTheory.diracCapacity`. -/
theorem diracCapacity_def (K : TopologicalSpace.Compacts ℝ) :
    diracCapacity K = @ite ℝ ((0 : ℝ) ∈ (K : Set ℝ)) (Classical.propDecidable _) 1 0 := rfl

/-- `PaperLib.MeasureTheory.diracCapacity` equals `1` on compact sets containing `0`. -/
theorem diracCapacity_of_mem {K : TopologicalSpace.Compacts ℝ} (h : (0 : ℝ) ∈ (K : Set ℝ)) :
    diracCapacity K = 1 := by
  classical
  dsimp only [diracCapacity]
  exact ite_eq_left h

/-- `PaperLib.MeasureTheory.diracCapacity` equals `0` on compact sets not containing `0`. -/
theorem diracCapacity_of_notMem {K : TopologicalSpace.Compacts ℝ} (h : (0 : ℝ) ∉ (K : Set ℝ)) :
    diracCapacity K = 0 := by
  classical
  dsimp only [diracCapacity]
  exact ite_eq_right h

/-- `PaperLib.MeasureTheory.diracCapacity` vanishes on `⊥`. -/
@[simp]
theorem diracCapacity_bot : diracCapacity ⊥ = 0 :=
  diracCapacity_of_notMem (by simp)

/-- `PaperLib.MeasureTheory.diracCapacity` is an alternating capacity of order two on `ℝ`. -/
theorem diracCapacity_isAlternatingCapacityOfOrderTwo :
    IsAlternatingCapacityOfOrderTwo diracCapacity := by
  classical
  refine ⟨fun A B hAB ↦ ?_, (TauCeti.isSubmodular_def _).2 fun A B ↦ ?_, fun K ε hε ↦ ?_⟩
  · dsimp only [diracCapacity]
    by_cases hA : (0 : ℝ) ∈ (A : Set ℝ) <;> by_cases hB : (0 : ℝ) ∈ (B : Set ℝ)
    · simp [hA, hB]
    · exact absurd (hAB hA) hB
    · simp [hA, hB]
    · simp [hA, hB]
  · dsimp only [diracCapacity]
    simp only [TopologicalSpace.Compacts.coe_sup, TopologicalSpace.Compacts.coe_inf,
      mem_union, mem_inter_iff]
    by_cases hA : (0 : ℝ) ∈ (A : Set ℝ) <;> by_cases hB : (0 : ℝ) ∈ (B : Set ℝ) <;> simp_all
  · dsimp only [diracCapacity]
    by_cases h0 : (0 : ℝ) ∈ (K : Set ℝ)
    · refine ⟨univ, isOpen_univ, subset_univ _, fun K' _ ↦ ?_⟩; split_ifs <;> linarith
    · refine ⟨({0} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl, fun x hx h0x ↦ h0 (h0x ▸ hx),
        fun K' hK' ↦ ?_⟩
      have h0' : (0 : ℝ) ∉ (K' : Set ℝ) := fun hmem ↦ hK' hmem rfl
      simp [h0, h0', hε]

/-- Existence of a nontrivial alternating capacity of order two on `ℝ`. -/
theorem exists_isAlternatingCapacityOfOrderTwo :
    ∃ φ : TopologicalSpace.Compacts ℝ → ℝ, IsAlternatingCapacityOfOrderTwo φ ∧ φ ⊥ ≠ φ {0} :=
  ⟨diracCapacity, diracCapacity_isAlternatingCapacityOfOrderTwo, by
    rw [diracCapacity_bot, diracCapacity_of_mem (by simp)]
    norm_num⟩

/-- A monotone submodular capacity on `ℝ` taking value `1` on compact sets meeting `(0, 1)` and
`0` otherwise. It fails right-continuity on compacts and fails capacitability on `{0}`. -/
@[expose] noncomputable def hitsIooCapacity (K : TopologicalSpace.Compacts ℝ) : ℝ := by
  classical
  exact if ((K : Set ℝ) ∩ Ioo 0 1).Nonempty then 1 else 0

/-- Definitional formula for `PaperLib.MeasureTheory.hitsIooCapacity`. -/
theorem hitsIooCapacity_def (K : TopologicalSpace.Compacts ℝ) :
    hitsIooCapacity K =
      @ite ℝ (((K : Set ℝ) ∩ Ioo 0 1).Nonempty) (Classical.propDecidable _) 1 0 := rfl

/-- `PaperLib.MeasureTheory.hitsIooCapacity` equals `1` when `K` meets `(0, 1)`. -/
theorem hitsIooCapacity_eq_one {K : TopologicalSpace.Compacts ℝ}
    (h : ((K : Set ℝ) ∩ Ioo 0 1).Nonempty) : hitsIooCapacity K = 1 := by
  classical
  dsimp only [hitsIooCapacity]; exact ite_eq_left_iff.2 fun h' ↦ absurd h h'

/-- `PaperLib.MeasureTheory.hitsIooCapacity` equals `0` when `K` is disjoint from `(0, 1)`. -/
theorem hitsIooCapacity_eq_zero {K : TopologicalSpace.Compacts ℝ}
    (h : ¬ ((K : Set ℝ) ∩ Ioo 0 1).Nonempty) : hitsIooCapacity K = 0 := by
  classical
  dsimp only [hitsIooCapacity]; exact ite_eq_right_iff.2 fun h' ↦ absurd h' h

/-- `PaperLib.MeasureTheory.hitsIooCapacity` is monotone. -/
theorem hitsIooCapacity_monotone : Monotone hitsIooCapacity := by
  intro A B hAB
  by_cases hA : ((A : Set ℝ) ∩ Ioo 0 1).Nonempty
  · rw [hitsIooCapacity_eq_one hA, hitsIooCapacity_eq_one (hA.mono (inter_subset_inter_left _ hAB))]
  · rw [hitsIooCapacity_eq_zero hA]
    by_cases hB : ((B : Set ℝ) ∩ Ioo 0 1).Nonempty
    · rw [hitsIooCapacity_eq_one hB]; norm_num
    · rw [hitsIooCapacity_eq_zero hB]

/-- `PaperLib.MeasureTheory.hitsIooCapacity` is submodular on `Compacts ℝ`. -/
theorem hitsIooCapacity_isSubmodular : TauCeti.IsSubmodular hitsIooCapacity := by
  rw [TauCeti.isSubmodular_def]; intro A B
  have hsup : ((↑(A ⊔ B) : Set ℝ) ∩ Ioo 0 1).Nonempty ↔
      ((A : Set ℝ) ∩ Ioo 0 1).Nonempty ∨ ((B : Set ℝ) ∩ Ioo 0 1).Nonempty :=
    ⟨fun ⟨x, hx, hxI⟩ ↦ by
        rcases (TopologicalSpace.Compacts.coe_sup A B ▸ hx : x ∈ (A : Set ℝ) ∪ B) with h | h
        · exact Or.inl ⟨x, h, hxI⟩
        · exact Or.inr ⟨x, h, hxI⟩,
      fun h ↦ by
        rcases h with ⟨x, h, hxI⟩ | ⟨x, h, hxI⟩
        · exact ⟨x, TopologicalSpace.Compacts.coe_sup A B ▸ Or.inl h, hxI⟩
        · exact ⟨x, TopologicalSpace.Compacts.coe_sup A B ▸ Or.inr h, hxI⟩⟩
  by_cases hA : ((A : Set ℝ) ∩ Ioo 0 1).Nonempty <;> by_cases hB : ((B : Set ℝ) ∩ Ioo 0 1).Nonempty
  · rw [hitsIooCapacity_eq_one (hsup.2 (Or.inl hA)), hitsIooCapacity_eq_one hA,
      hitsIooCapacity_eq_one hB]
    by_cases hI : ((↑(A ⊓ B) : Set ℝ) ∩ Ioo 0 1).Nonempty
    · rw [hitsIooCapacity_eq_one hI]
    · rw [hitsIooCapacity_eq_zero hI]; norm_num
  · rw [hitsIooCapacity_eq_one (hsup.2 (Or.inl hA)), hitsIooCapacity_eq_one hA,
      hitsIooCapacity_eq_zero hB,
      hitsIooCapacity_eq_zero fun h ↦ hB (h.mono (inter_subset_inter_left _ inf_le_right))]
  · rw [hitsIooCapacity_eq_one (hsup.2 (Or.inr hB)), hitsIooCapacity_eq_zero hA,
      hitsIooCapacity_eq_one hB,
      hitsIooCapacity_eq_zero fun h ↦ hA (h.mono (inter_subset_inter_left _ inf_le_left))]
    norm_num
  · rw [hitsIooCapacity_eq_zero (mt hsup.1 (not_or.2 ⟨hA, hB⟩)), hitsIooCapacity_eq_zero hA,
      hitsIooCapacity_eq_zero hB,
      hitsIooCapacity_eq_zero fun h ↦ hA (h.mono (inter_subset_inter_left _ inf_le_left))]

private lemma exists_mem_Ioo_of_mem_open {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) :
    ∃ x ∈ U, x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  refine ⟨min (δ / 2) (1 / 2), hball ?_,
    ⟨lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩⟩
  change dist (min (δ / 2) (1 / 2)) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

/-- `PaperLib.MeasureTheory.hitsIooCapacity` vanishes on `{0}`. -/
theorem hitsIooCapacity_singleton_zero : hitsIooCapacity {0} = 0 :=
  hitsIooCapacity_eq_zero <| by
    rintro ⟨y, hy0, hyI⟩
    have hy : y = 0 := by simpa using hy0
    linarith [hyI.1]

/-- `PaperLib.MeasureTheory.hitsIooCapacity` is not right-continuous on compacts (failing at
`{0}`). -/
theorem not_isRightContinuousOnCompacts_hitsIooCapacity :
    ¬ IsRightContinuousOnCompacts hitsIooCapacity := by
  intro hrc
  obtain ⟨U, hU, h0U, hbound⟩ := hrc {0} (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨x, hxU, hxI⟩ := exists_mem_Ioo_of_mem_open hU (h0U rfl)
  have hlt := hbound {x} (by simpa using hxU)
  rw [hitsIooCapacity_singleton_zero,
    hitsIooCapacity_eq_one (K := {x}) ⟨x, by simp, hxI⟩] at hlt
  linarith

/-- `{0}` is not capacitable for `PaperLib.MeasureTheory.hitsIooCapacity`: its inner capacity is
`0`, while its outer capacity is `1`. -/
theorem innerCapacity_hitsIooCapacity_singleton_zero_ne_outerCapacity :
    innerCapacity hitsIooCapacity ({0} : Set ℝ) ≠ outerCapacity hitsIooCapacity ({0} : Set ℝ) := by
  classical
  have hbdd : BddAbove (Set.range hitsIooCapacity) := ⟨1, by
    rintro _ ⟨K, rfl⟩; dsimp only [hitsIooCapacity]; split_ifs <;> norm_num⟩
  have hinner : innerCapacity hitsIooCapacity ({0} : Set ℝ) = 0 := by
    simpa using (innerCapacity_coe_compacts hitsIooCapacity_monotone {0}).trans
      hitsIooCapacity_singleton_zero
  have houter : outerCapacity hitsIooCapacity ({0} : Set ℝ) = 1 := by
    refine le_antisymm ?_ (le_csInf (nonempty_outer_image _) ?_)
    · refine (outerCapacity_le hbdd isOpen_univ (subset_univ _)).trans
        (csSup_le (nonempty_inner_image _) ?_)
      rintro _ ⟨K, _, rfl⟩; dsimp only [hitsIooCapacity]; split_ifs <;> norm_num
    · rintro _ ⟨U, ⟨hU, h0U⟩, rfl⟩
      obtain ⟨x, hxU, hxI⟩ := exists_mem_Ioo_of_mem_open hU (h0U rfl)
      exact (hitsIooCapacity_eq_one (K := {x}) ⟨x, by simp, hxI⟩) ▸
        le_innerCapacity hbdd (K := {x}) (by simpa using hxU)
  linarith

/-! ### Compact Splitting, Submodularity, Continuity, and Choquet's Theorem -/

/-- In a normal Hausdorff space, any compact subset of a union `U₁ ∪ U₂` of two open sets splits
as a union `K₁ ⊔ K₂` of compact subsets `K₁ ⊆ U₁` and `K₂ ⊆ U₂`. -/
theorem exists_compacts_sup_eq_of_subset_union {X : Type*} [TopologicalSpace X] [T2Space X]
    [NormalSpace X] (K : TopologicalSpace.Compacts X) {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hK : (K : Set X) ⊆ U₁ ∪ U₂) :
    ∃ K₁ K₂ : TopologicalSpace.Compacts X,
      (K₁ : Set X) ⊆ U₁ ∧ (K₂ : Set X) ⊆ U₂ ∧ K = K₁ ⊔ K₂ := by
  have hKc := K.isCompact.isClosed
  have hdisj : Disjoint ((K : Set X) \ U₂) ((K : Set X) \ U₁) := by
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases hK hx₁.1 with h | h; exacts [hx₂.2 h, hx₁.2 h]
  obtain ⟨V₁, V₂, hV₁, hV₂, hFV₁, hFV₂, hVdisj⟩ := normal_separation
    (hKc.inter hU₂.isClosed_compl) (hKc.inter hU₁.isClosed_compl) hdisj
  refine ⟨⟨(K : Set X) \ V₂, K.isCompact.diff hV₂⟩, ⟨(K : Set X) \ V₁, K.isCompact.diff hV₁⟩,
    fun x hx ↦ by_contra fun hxU₁ ↦ hx.2 (hFV₂ ⟨hx.1, hxU₁⟩),
    fun x hx ↦ by_contra fun hxU₂ ↦ hx.2 (hFV₁ ⟨hx.1, hxU₂⟩), ?_⟩
  ext x; simp only [TopologicalSpace.Compacts.coe_sup, TopologicalSpace.Compacts.coe_mk, mem_union,
    Set.mem_sdiff]
  refine ⟨fun hxK ↦ ?_, by rintro (⟨hxK, _⟩ | ⟨hxK, _⟩) <;> exact hxK⟩
  by_cases hxV₂ : x ∈ V₂
  · exact Or.inr ⟨hxK, fun hxV₁ ↦ Set.disjoint_left.1 hVdisj hxV₁ hxV₂⟩
  · exact Or.inl ⟨hxK, hxV₂⟩

namespace IsAlternatingCapacityOfOrderTwo

section NormalT2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
  {φ : TopologicalSpace.Compacts X → ℝ}

private lemma ereal_iSup₂_add_iSup₂_le {ι κ : Type*} {p : ι → Prop} {q : κ → Prop}
    (f : ι → ℝ) (g : κ → ℝ) (hne_f : ∃ i, p i) (hne_g : ∃ j, q j) (c : EReal)
    (h : ∀ i, p i → ∀ j, q j → (f i : EReal) + (g j : EReal) ≤ c) :
    (⨆ (i) (_ : p i), (f i : EReal)) + (⨆ (j) (_ : q j), (g j : EReal)) ≤ c := by
  rcases hne_f with ⟨i₀, hi₀⟩; rcases hne_g with ⟨j₀, hj₀⟩
  have ha : (⨆ (i) (_ : p i), (f i : EReal)) ≠ ⊥ :=
    (EReal.bot_lt_coe (f i₀) |>.trans_le (le_iSup₂ (f := fun i _ ↦ (f i : EReal)) i₀ hi₀)).ne'
  have hb : (⨆ (j) (_ : q j), (g j : EReal)) ≠ ⊥ :=
    (EReal.bot_lt_coe (g j₀) |>.trans_le (le_iSup₂ (f := fun j _ ↦ (g j : EReal)) j₀ hj₀)).ne'
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact le_top
  have hc_bot : c ≠ ⊥ :=
    ((EReal.bot_lt_coe (f i₀ + g j₀)).trans_le (by exact_mod_cast h i₀ hi₀ j₀ hj₀)).ne'
  lift c to ℝ using ⟨hc_top, hc_bot⟩
  have hreal : ∀ i, p i → ∀ j, q j → f i + g j ≤ c := fun i hi j hj ↦
    EReal.coe_le_coe_iff.1 (by exact_mod_cast h i hi j hj)
  have ha_le : (⨆ (i) (_ : p i), (f i : EReal)) ≤ ((c - g j₀ : ℝ) : EReal) :=
    iSup₂_le fun i hi ↦ EReal.coe_le_coe_iff.2 (by linarith [hreal i hi j₀ hj₀])
  have hb_le : (⨆ (j) (_ : q j), (g j : EReal)) ≤ ((c - f i₀ : ℝ) : EReal) :=
    iSup₂_le fun j hj ↦ EReal.coe_le_coe_iff.2 (by linarith [hreal i₀ hi₀ j hj])
  lift (⨆ (i) (_ : p i), (f i : EReal)) to ℝ using
    ⟨(ha_le.trans_lt (EReal.coe_lt_top _)).ne, ha⟩ with a ha_eq
  lift (⨆ (j) (_ : q j), (g j : EReal)) to ℝ using
    ⟨(hb_le.trans_lt (EReal.coe_lt_top _)).ne, hb⟩ with b hb_eq
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have ha_real : ∀ j, q j → a ≤ c - g j := fun j hj ↦ EReal.coe_le_coe_iff.1 <|
    ha_eq ▸ iSup₂_le fun i hi ↦ EReal.coe_le_coe_iff.2 (by linarith [hreal i hi j hj])
  have hb_real : b ≤ c - a := EReal.coe_le_coe_iff.1 <|
    hb_eq ▸ iSup₂_le fun j hj ↦ EReal.coe_le_coe_iff.2 (by linarith [ha_real j hj])
  linarith

/-- On open sets in a normal Hausdorff space, the inner capacity induced by an alternating
capacity of order two satisfies the submodular inequality. -/
theorem innerCapacityE_union_add_inter_le_of_isOpen (hφ : IsAlternatingCapacityOfOrderTwo φ)
    {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) :
    innerCapacityE φ (U₁ ∪ U₂) + innerCapacityE φ (U₁ ∩ U₂) ≤
      innerCapacityE φ U₁ + innerCapacityE φ U₂ := by
  refine ereal_iSup₂_add_iSup₂_le φ φ ⟨⊥, by simp⟩ ⟨⊥, by simp⟩ _ fun K hK L hL ↦ ?_
  obtain ⟨K₁, K₂, hK₁, hK₂, rfl⟩ := exists_compacts_sup_eq_of_subset_union K hU₁ hU₂ hK
  have h1 : φ (K₁ ⊔ K₂) ≤ φ ((K₁ ⊔ L) ⊔ (K₂ ⊔ L)) :=
    hφ.monotone (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
  have h2 : φ L ≤ φ ((K₁ ⊔ L) ⊓ (K₂ ⊔ L)) := hφ.monotone (le_inf le_sup_right le_sup_right)
  have hle : ((φ (K₁ ⊔ K₂) : EReal) + (φ L : EReal)) ≤
      (φ (K₁ ⊔ L) : EReal) + (φ (K₂ ⊔ L) : EReal) := by
    exact_mod_cast (add_le_add h1 h2).trans (hφ.isSubmodular.apply (K₁ ⊔ L) (K₂ ⊔ L))
  exact hle.trans (add_le_add (le_innerCapacityE (union_subset hK₁ (hL.trans inter_subset_left)))
    (le_innerCapacityE (union_subset hK₂ (hL.trans inter_subset_right))))

/-- In a normal Hausdorff space, `outerCapacityE φ` is submodular on `Set X`. -/
theorem isSubmodular_outerCapacityE (hφ : IsAlternatingCapacityOfOrderTwo φ) :
    TauCeti.IsSubmodular (outerCapacityE φ) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  by_cases htop : outerCapacityE φ A = ⊤ ∨ outerCapacityE φ B = ⊤
  · rcases htop with hA | hB
    · rw [hA, EReal.top_add_of_ne_bot (outerCapacityE_ne_bot B)]; exact le_top
    · rw [hB, EReal.add_top_of_ne_bot (outerCapacityE_ne_bot A)]; exact le_top
  push Not at htop
  lift (outerCapacityE φ A) to ℝ using ⟨htop.1, outerCapacityE_ne_bot A⟩ with a ha
  lift (outerCapacityE φ B) to ℝ using ⟨htop.2, outerCapacityE_ne_bot B⟩ with b hb
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex : ∀ {S : Set X} {s : ℝ}, outerCapacityE φ S = (s : EReal) →
      ∃ U, IsOpen U ∧ S ⊆ U ∧ innerCapacityE φ U < (s + ε / 2 : ℝ) := fun hs ↦ by
    by_contra! h; have hle := le_outerCapacityE_iff.2 h
    rw [hs, EReal.coe_le_coe_iff] at hle; linarith
  obtain ⟨U₁, hU₁, hAU₁, hbU₁⟩ := hex ha.symm
  obtain ⟨U₂, hU₂, hBU₂, hbU₂⟩ := hex hb.symm
  calc outerCapacityE φ (A ∪ B) + outerCapacityE φ (A ∩ B)
      ≤ innerCapacityE φ (U₁ ∪ U₂) + innerCapacityE φ (U₁ ∩ U₂) :=
        add_le_add (outerCapacityE_le (hU₁.union hU₂) (union_subset_union hAU₁ hBU₂))
          (outerCapacityE_le (hU₁.inter hU₂) (inter_subset_inter hAU₁ hBU₂))
    _ ≤ innerCapacityE φ U₁ + innerCapacityE φ U₂ :=
        hφ.innerCapacityE_union_add_inter_le_of_isOpen hU₁ hU₂
    _ ≤ ((a + ε / 2 : ℝ) : EReal) + ((b + ε / 2 : ℝ) : EReal) := add_le_add hbU₁.le hbU₂.le
    _ = ((a + b + ε : ℝ) : EReal) := by norm_cast; ring

/-- In a normal Hausdorff space, for a bounded-above alternating capacity of order two,
`outerCapacity φ` is submodular on `Set X`. -/
theorem isSubmodular_outerCapacity (hφ : IsAlternatingCapacityOfOrderTwo φ)
    (hbdd : BddAbove (Set.range φ)) : TauCeti.IsSubmodular (outerCapacity φ) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add]
  simpa only [← outerCapacityE_eq_coe_outerCapacity hbdd] using
    hφ.isSubmodular_outerCapacityE.apply A B

/-- **Upward continuity of outer capacity**: in a normal Hausdorff space, for any increasing
sequence `A : ℕ → Set X`, `outerCapacityE φ (⋃ n, A n) = ⨆ n, outerCapacityE φ (A n)`. -/
theorem outerCapacityE_iUnion_of_monotone (hφ : IsAlternatingCapacityOfOrderTwo φ)
    {A : ℕ → Set X} (hA : Monotone A) :
    outerCapacityE φ (⋃ n, A n) = ⨆ n, outerCapacityE φ (A n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ monotone_outerCapacityE φ (subset_iUnion A n))
  -- Step 1: Reduce to the case where `M := ⨆ n, outerCapacityE φ (A n)` is finite.
  rcases eq_or_ne (⨆ n, outerCapacityE φ (A n)) ⊤ with hM_top | hM_top
  · rw [hM_top]; exact le_top
  have hM_bot : (⨆ n, outerCapacityE φ (A n)) ≠ ⊥ :=
    (bot_lt_iff_ne_bot.2 (outerCapacityE_ne_bot (A 0)) |>.trans_le
      (le_iSup (fun n ↦ outerCapacityE φ (A n)) 0)).ne'
  lift (⨆ n, outerCapacityE φ (A n)) to ℝ using ⟨hM_top, hM_bot⟩ with M hM
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Step 2: Choose open `U n ⊇ A n` within `ε / 2 ^ (n + 1)` and bound `V n := ⋃ k ≤ n, U k`.
  have hA_fin : ∀ n, ∃ r : ℝ, outerCapacityE φ (A n) = (r : EReal) := fun n ↦
    ⟨(outerCapacityE φ (A n)).toReal, (EReal.coe_toReal
      ((le_iSup (fun m ↦ outerCapacityE φ (A m)) n).trans_lt (hM ▸ EReal.coe_lt_top M)).ne
      (outerCapacityE_ne_bot (A n))).symm⟩
  choose r hr using hA_fin
  have hU_ex : ∀ n : ℕ, ∃ U : Set X,
      IsOpen U ∧ A n ⊆ U ∧ innerCapacityE φ U < ((r n + ε / 2 ^ (n + 1) : ℝ) : EReal) := by
    intro n; by_contra! h
    have hle := le_outerCapacityE_iff.2 h; rw [hr n, EReal.coe_le_coe_iff] at hle
    linarith [div_pos hε (by positivity : (0 : ℝ) < 2 ^ (n + 1))]
  choose U hU_open hAU hU_cap using hU_ex
  let V : ℕ → Set X := fun n ↦ ⋃ k ∈ Finset.range (n + 1), U k
  have hV_open : ∀ n, IsOpen (V n) := fun n ↦ isOpen_biUnion fun k _ ↦ hU_open k
  have hV_mono : Monotone V := fun m n hmn ↦
    biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hV_bound : ∀ n, innerCapacityE φ (V n) ≤
      ((r n + ∑ k ∈ Finset.range (n + 1), ε / 2 ^ (k + 1) : ℝ) : EReal) := by
    intro n; induction n with
    | zero => simpa [V] using (hU_cap 0).le
    | succ n ih =>
      have hV_eq : V (n + 1) = V n ∪ U (n + 1) := by
        simp only [V, Finset.range_add_one, Finset.mem_insert, iUnion_iUnion_eq_or_left, union_comm]
      have hAn_sub : A n ⊆ V n ∩ U (n + 1) := subset_inter
        ((hAU n).trans (subset_biUnion_of_mem (Finset.mem_range.2 (Nat.lt_succ_self n))))
        ((hA (Nat.le_succ n)).trans (hAU (n + 1)))
      have hsub := hφ.innerCapacityE_union_add_inter_le_of_isOpen (hV_open n) (hU_open (n + 1))
      rw [← hV_eq] at hsub
      have hcap_inter_ge : (r n : EReal) ≤ innerCapacityE φ (V n ∩ U (n + 1)) :=
        (hr n).symm.trans_le (outerCapacityE_le ((hV_open n).inter (hU_open (n + 1))) hAn_sub)
      have hVn_fin : innerCapacityE φ (V n) ≠ ⊤ := (ih.trans_lt (EReal.coe_lt_top _)).ne
      have hUn_fin : innerCapacityE φ (U (n + 1)) ≠ ⊤ :=
        ((hU_cap (n + 1)).trans (EReal.coe_lt_top _)).ne
      have hsum_lt : innerCapacityE φ (V (n + 1)) + innerCapacityE φ (V n ∩ U (n + 1)) < ⊤ :=
        hsub.trans_lt (EReal.add_lt_top hVn_fin hUn_fin)
      have hVsucc_fin : innerCapacityE φ (V (n + 1)) ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.top_add_of_ne_bot (innerCapacityE_ne_bot _)] at hsum_lt; exact hsum_lt.false
      have hinter_fin : innerCapacityE φ (V n ∩ U (n + 1)) ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.add_top_of_ne_bot (innerCapacityE_ne_bot _)] at hsum_lt; exact hsum_lt.false
      lift (innerCapacityE φ (V (n + 1))) to ℝ using ⟨hVsucc_fin, innerCapacityE_ne_bot _⟩ with x hx
      lift (innerCapacityE φ (V n ∩ U (n + 1))) to ℝ using
        ⟨hinter_fin, innerCapacityE_ne_bot _⟩ with y hy
      lift (innerCapacityE φ (V n)) to ℝ using ⟨hVn_fin, innerCapacityE_ne_bot _⟩ with z hz
      lift (innerCapacityE φ (U (n + 1))) to ℝ using ⟨hUn_fin, innerCapacityE_ne_bot _⟩ with w hw
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      rw [EReal.coe_le_coe_iff] at ih hcap_inter_ge
      rw [EReal.coe_le_coe_iff, Finset.sum_range_succ]
      have hw_le : w ≤ r (n + 1) + ε / 2 ^ (n + 2) :=
        EReal.coe_le_coe_iff.1 (hw ▸ (hU_cap (n + 1)).le)
      linarith
  -- Step 3: Sum the geometric error and pass to `⋃ n, V n` via compactness of `K`.
  have hsum_le : ∀ n, ∑ k ∈ Finset.range (n + 1), ε / 2 ^ (k + 1) ≤ ε := fun n ↦
    calc ∑ k ∈ Finset.range (n + 1), ε / 2 ^ (k + 1)
        = (ε / 2) * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ, div_eq_mul_inv, one_div, inv_pow]; ring
      _ ≤ (ε / 2) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (half_pos hε).le
      _ = ε := by ring
  have hV_M : ∀ n, innerCapacityE φ (V n) ≤ ((M + ε : ℝ) : EReal) := fun n ↦ by
    have hrn : r n ≤ M := EReal.coe_le_coe_iff.1
      ((hr n).symm.trans_le ((le_iSup (fun m ↦ outerCapacityE φ (A m)) n).trans_eq hM.symm))
    exact (hV_bound n).trans (EReal.coe_le_coe_iff.2 (by linarith [hsum_le n]))
  refine (outerCapacityE_le (isOpen_iUnion hV_open) (iUnion_mono fun n ↦
    (hAU n).trans (subset_biUnion_of_mem (Finset.mem_range.2 (Nat.lt_succ_self n))))).trans
    (innerCapacityE_le_iff.2 fun K hK ↦ ?_)
  obtain ⟨t, ht⟩ := K.isCompact.elim_finite_subcover V hV_open hK
  obtain ⟨N, hN⟩ := t.bddAbove
  exact (le_innerCapacityE (ht.trans (iUnion₂_subset fun n hn ↦ hV_mono (hN hn)))).trans (hV_M N)

/-- Real-valued upward continuity of outer capacity for bounded-above alternating capacities. -/
theorem outerCapacity_iUnion_of_monotone (hφ : IsAlternatingCapacityOfOrderTwo φ)
    (hbdd : BddAbove (Set.range φ)) {A : ℕ → Set X} (hA : Monotone A) :
    outerCapacity φ (⋃ n, A n) = ⨆ n, outerCapacity φ (A n) := by
  apply EReal.coe_injective
  rw [← outerCapacityE_eq_coe_outerCapacity hbdd, hφ.outerCapacityE_iUnion_of_monotone hA]
  have hbdd_out : BddAbove (Set.range fun n ↦ outerCapacity φ (A n)) :=
    ⟨outerCapacity φ univ, by rintro _ ⟨n, rfl⟩; exact monotone_outerCapacity hbdd (subset_univ _)⟩
  change (⨆ n, outerCapacityE φ (A n)) =
    ((sSup (Set.range fun n ↦ outerCapacity φ (A n)) : ℝ) : EReal)
  rw [coe_sSup_eq_iSup (Set.range_nonempty _) hbdd_out]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup₂_le fun _ ⟨n, hn⟩ ↦ ?_)
  · rw [outerCapacityE_eq_coe_outerCapacity hbdd (A n)]
    exact le_biSup (fun y : ℝ ↦ (y : EReal)) ⟨n, rfl⟩
  · rw [← hn, ← outerCapacityE_eq_coe_outerCapacity hbdd (A n)]
    exact le_iSup (fun m ↦ outerCapacityE φ (A m)) n

end NormalT2

end IsAlternatingCapacityOfOrderTwo

section DownwardContinuity

variable {X : Type*} [TopologicalSpace X] [T2Space X] {φ : TopologicalSpace.Compacts X → ℝ}

/-- Downward continuity of a monotone right-continuous capacity along decreasing sequences of
compact sets: `φ (K n) → φ K_inf` where `K_inf` is the intersection `⋂ n, K n`. -/
theorem tendsto_of_antitone_compacts (hmono : Monotone φ) (hrc : IsRightContinuousOnCompacts φ)
    {K : ℕ → TopologicalSpace.Compacts X} (hK : Antitone K) :
    Tendsto (fun n ↦ φ (K n)) atTop
      (𝓝 (φ ⟨⋂ n, (K n : Set X), (K 0).isCompact.of_isClosed_subset
        (isClosed_iInter fun n ↦ (K n).isCompact.isClosed) (iInter_subset _ 0)⟩)) := by
  let Kinf : TopologicalSpace.Compacts X := ⟨⋂ n, (K n : Set X), (K 0).isCompact.of_isClosed_subset
    (isClosed_iInter fun n ↦ (K n).isCompact.isClosed) (iInter_subset _ 0)⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨U, hU, hKinfU, hbound⟩ := hrc Kinf hε
  have hclosed : ∀ n, IsClosed ((K n : Set X) \ U) := fun n ↦
    (K n).isCompact.isClosed.inter hU.isClosed_compl
  have hinter_empty : (⋂ n, (K n : Set X) \ U) = ∅ := by
    ext x; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : ∀ n, x ∈ (K n : Set X)
    · exact ⟨0, fun hx0 ↦ hx0.2 (hKinfU (mem_iInter.2 hx))⟩
    · push Not at hx; rcases hx with ⟨n, hn⟩; exact ⟨n, fun hkn ↦ hn hkn.1⟩
  obtain ⟨N, hN⟩ : ∃ N, (K N : Set X) \ U = ∅ := by
    by_contra! hne
    have hne_i := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (K n : Set X) \ U) (fun n ↦ sdiff_subset_sdiff_left (hK (Nat.le_succ n))) hne
      ((K 0).isCompact.of_isClosed_subset (hclosed 0) sdiff_subset) hclosed
    rw [hinter_empty] at hne_i; exact not_nonempty_empty hne_i
  refine ⟨N, fun n hn ↦ ?_⟩
  have hKnU : (K n : Set X) ⊆ U := (SetLike.coe_subset_coe.2 (hK hn)).trans (sdiff_eq_empty.1 hN)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono (iInter_subset _ n)))]
  linarith [hbound (K n) hKnU]

/-- Extended-real infimum formula along a decreasing sequence of compact sets. -/
theorem iInf_of_antitone_compacts (hmono : Monotone φ) (hrc : IsRightContinuousOnCompacts φ)
    {K : ℕ → TopologicalSpace.Compacts X} (hK : Antitone K) :
    (⨅ n, (φ (K n) : EReal)) =
      (φ ⟨⋂ n, (K n : Set X), (K 0).isCompact.of_isClosed_subset
        (isClosed_iInter fun n ↦ (K n).isCompact.isClosed) (iInter_subset _ 0)⟩ : EReal) := by
  let Kinf : TopologicalSpace.Compacts X := ⟨⋂ n, (K n : Set X), (K 0).isCompact.of_isClosed_subset
    (isClosed_iInter fun n ↦ (K n).isCompact.isClosed) (iInter_subset _ 0)⟩
  refine le_antisymm ?_ (le_iInf fun n ↦ EReal.coe_le_coe_iff.2 (hmono (iInter_subset _ n)))
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (tendsto_of_antitone_compacts hmono hrc hK) ε hε
  refine (iInf_le _ n).trans ?_
  have hdist := hn n le_rfl; rw [Real.dist_eq] at hdist
  exact_mod_cast (by linarith [(abs_lt.1 hdist).2] : φ (K n) ≤ φ Kinf + ε)

end DownwardContinuity

namespace IsAlternatingCapacityOfOrderTwo

section Capacitability

private lemma isCompact_Iic_natNat (N : ℕ → ℕ) : IsCompact (Set.Iic N : Set (ℕ → ℕ)) := by
  have heq : (Set.Iic N : Set (ℕ → ℕ)) = Set.univ.pi (fun j ↦ Set.Iic (N j)) := by
    ext β; simp [Set.Iic, Pi.le_def]
  rw [heq]; exact isCompact_univ_pi fun j ↦ (Set.finite_Iic (N j)).isCompact

private lemma exists_nat_box_subset_of_isCompact_Iic {X : Type*} [TopologicalSpace X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) (N : ℕ → ℕ) {U : Set X} (hU : IsOpen U)
    (hK : f '' Set.Iic N ⊆ U) :
    ∃ k : ℕ, f '' {β : ℕ → ℕ | ∀ j < k, β j ≤ N j} ⊆ U := by
  have hcov : (Set.Iic N : Set (ℕ → ℕ)) ⊆ f ⁻¹' U := image_subset_iff.1 hK
  have hloc : ∀ β ∈ (Set.Iic N : Set (ℕ → ℕ)), ∃ m : ℕ, PiNat.cylinder β m ⊆ f ⁻¹' U := by
    intro β hβ
    obtain ⟨v, ⟨y, m, rfl⟩, hβv, hvU⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ ↦ ℕ)).exists_subset_of_mem_open (hcov hβ)
        (hU.preimage hf)
    rw [← (PiNat.mem_cylinder_iff_eq).1 hβv] at hvU; exact ⟨m, hvU⟩
  choose m hm using fun β : Set.Iic N ↦ hloc β.1 β.2
  obtain ⟨t, ht⟩ := (isCompact_Iic_natNat N).elim_finite_subcover
    (fun β ↦ PiNat.cylinder β.1 (m β))
    (fun β ↦ PiNat.isOpen_cylinder (fun _ ↦ ℕ) β.1 (m β))
    (fun β hβ ↦ mem_iUnion.2 ⟨⟨β, hβ⟩, PiNat.self_mem_cylinder β (m ⟨β, hβ⟩)⟩)
  refine ⟨t.sup m, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  let γ' : ℕ → ℕ := fun j ↦ if j < t.sup m then γ j else 0
  have hγ' : γ' ∈ (Set.Iic N : Set (ℕ → ℕ)) := fun j ↦ by
    dsimp [γ']; split_ifs with hj; exacts [hγ j hj, Nat.zero_le _]
  obtain ⟨β, hβt, hγ'β⟩ := mem_iUnion₂.1 (ht hγ')
  exact hm β fun j hj ↦ (by simp [γ', hj.trans_le (Finset.le_sup hβt)] : γ j = γ' j).trans
    (hγ'β j hj)

/-- **Choquet's Capacitability Theorem** for analytic sets: in a normal Hausdorff space, every
analytic set has equal extended-real inner and outer capacities for any alternating capacity of
order two. -/
theorem innerCapacityE_eq_outerCapacityE_of_analyticSet {X : Type*} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] {φ : TopologicalSpace.Compacts X → ℝ}
    (hφ : IsAlternatingCapacityOfOrderTwo φ) {S : Set X} (hS : AnalyticSet S) :
    innerCapacityE φ S = outerCapacityE φ S := by
  refine le_antisymm (innerCapacityE_le_outerCapacityE φ S) ?_
  -- Step 1: Express a nonempty analytic set `S` as `Set.range f` for continuous `f : (ℕ → ℕ) → X`.
  rcases analyticSet_iff_exists_polishSpace_range.1 hS with ⟨β, _, _, g, hg, rfl⟩
  rcases isEmpty_or_nonempty β with hβ | hβ
  · rw [range_eq_empty]; simp [hφ.monotone]
  obtain ⟨π, hπ, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f : (ℕ → ℕ) → X := g ∘ π
  have hf : Continuous f := hg.comp hπ
  rw [← hsurj.range_comp g]
  by_contra! hlt
  have hne_top : innerCapacityE φ (Set.range f) ≠ ⊤ := (hlt.trans_le le_top).ne
  lift (innerCapacityE φ (Set.range f)) to ℝ using ⟨hne_top, innerCapacityE_ne_bot _⟩ with r hr
  obtain ⟨a, hra, ha_out⟩ : ∃ a : ℝ, r < a ∧ (a : EReal) < outerCapacityE φ (Set.range f) := by
    rcases eq_or_ne (outerCapacityE φ (Set.range f)) ⊤ with htop | hntop
    · exact ⟨r + 1, by linarith, htop ▸ EReal.coe_lt_top _⟩
    · lift (outerCapacityE φ (Set.range f)) to ℝ using ⟨hntop, outerCapacityE_ne_bot _⟩ with u hu
      have hru : r < u := EReal.coe_lt_coe_iff.1 (by rw [hr, hu]; exact hlt)
      exact ⟨(r + u) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  -- Step 2: Recursively construct bounding coordinates `N : ℕ → ℕ` preserving `a < φ*`.
  let box : ℕ → (ℕ → ℕ) → Set (ℕ → ℕ) := fun k g ↦ {β : ℕ → ℕ | ∀ j < k, β j ≤ g j}
  have hstep : ∀ (k : ℕ) (g : ℕ → ℕ), (a : EReal) < outerCapacityE φ (f '' box k g) →
      ∃ m : ℕ, (a : EReal) < outerCapacityE φ (f '' box (k + 1) (Function.update g k m)) := by
    intro k g hl
    have hmono_m : Monotone (fun m : ℕ ↦ f '' box (k + 1) (Function.update g k m)) := by
      intro m₁ m₂ hm; refine image_mono fun β hβ j hj ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hjk
      · simpa [Function.update_of_ne hj'.ne] using hβ j (Nat.lt_succ_of_lt hj')
      · subst hjk; exact (hβ j (Nat.lt_succ_self j)).trans (by simpa using hm)
    have hunion : f '' box k g = ⋃ m : ℕ, f '' box (k + 1) (Function.update g k m) := by
      rw [← image_iUnion]; congr 1; ext β; simp only [box, Set.mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hβ ↦ ⟨β k, fun j hj ↦ ?_⟩, fun ⟨m, hm⟩ j hj ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hjk
        · simpa [Function.update_of_ne hj'.ne] using hβ j hj'
        · subst hjk; simp
      · simpa [Function.update_of_ne hj.ne] using hm j (Nat.lt_succ_of_lt hj)
    rw [hunion, hφ.outerCapacityE_iUnion_of_monotone hmono_m] at hl
    by_contra! hnot; exact hl.not_ge (iSup_le hnot)
  classical
  let seq : ∀ k : ℕ, { g : ℕ → ℕ // (a : EReal) < outerCapacityE φ (f '' box k g) } :=
    Nat.rec ⟨fun _ ↦ 0, by simpa [box] using ha_out⟩ fun k ih ↦
      ⟨Function.update ih.1 k (Classical.choose (hstep k ih.1 ih.2)),
        Classical.choose_spec (hstep k ih.1 ih.2)⟩
  have hseq_ge : ∀ n k, k ≤ n → ∀ j < k, (seq n).1 j = (seq k).1 j := by
    intro n k hk j hj; induction hk with
    | refl => rfl
    | @step m hm ih => exact (Function.update_of_ne (hj.trans_le hm).ne _ _).trans ih
  let N : ℕ → ℕ := fun j ↦ (seq (j + 1)).1 j
  have hbox_eq : ∀ k, box k (seq k).1 = {β : ℕ → ℕ | ∀ j < k, β j ≤ N j} := fun k ↦ by
    ext β; simp only [box, Set.mem_ofPred_eq]
    exact ⟨fun hβ j hj ↦ by simpa [N, hseq_ge k (j + 1) hj j (Nat.lt_succ_self j)] using hβ j hj,
      fun hβ j hj ↦ by simpa [N, hseq_ge k (j + 1) hj j (Nat.lt_succ_self j)] using hβ j hj⟩
  -- Step 3: Take compact `K = f '' Set.Iic N ⊆ S` and contradict `φ* K = φ K ≤ φ_* S < a`.
  let K : TopologicalSpace.Compacts X := ⟨f '' Set.Iic N, (isCompact_Iic_natNat N).image hf⟩
  have ha_le_K : (a : EReal) ≤ outerCapacityE φ (K : Set X) := by
    refine le_outerCapacityE_iff.2 fun U hU hKU ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_box_subset_of_isCompact_Iic hf N hU hKU
    have hbox_lt : (a : EReal) < outerCapacityE φ (f '' {β : ℕ → ℕ | ∀ j < k, β j ≤ N j}) := by
      rw [← hbox_eq k]; exact (seq k).2
    exact (hbox_lt.le.trans (monotone_outerCapacityE φ hk)).trans_eq (outerCapacityE_of_isOpen φ hU)
  rw [outerCapacityE_coe_compacts hφ.monotone hφ.isRightContinuousOnCompacts K] at ha_le_K
  exact hra.not_ge (EReal.coe_le_coe_iff.1 (ha_le_K.trans
    (hr ▸ le_innerCapacityE (image_subset_range _ _))))

/-- Real-valued **Choquet's Capacitability Theorem** for analytic sets when `φ` is bounded above. -/
theorem innerCapacity_eq_outerCapacity_of_analyticSet {X : Type*} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] {φ : TopologicalSpace.Compacts X → ℝ}
    (hφ : IsAlternatingCapacityOfOrderTwo φ) (hbdd : BddAbove (Set.range φ))
    {S : Set X} (hS : AnalyticSet S) : innerCapacity φ S = outerCapacity φ S :=
  EReal.coe_injective <| by
    rw [← innerCapacityE_eq_coe_innerCapacity hbdd S, ← outerCapacityE_eq_coe_outerCapacity hbdd S]
    exact hφ.innerCapacityE_eq_outerCapacityE_of_analyticSet hS

/-- **Choquet's Capacitability Theorem** for Borel measurable sets in a Polish space when `φ` is
bounded above. -/
theorem innerCapacity_eq_outerCapacity_of_measurableSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {φ : TopologicalSpace.Compacts X → ℝ}
    (hφ : IsAlternatingCapacityOfOrderTwo φ) (hbdd : BddAbove (Set.range φ))
    {S : Set X} (hS : MeasurableSet S) : innerCapacity φ S = outerCapacity φ S :=
  hφ.innerCapacity_eq_outerCapacity_of_analyticSet hbdd hS.analyticSet

section CompactSpace

/-- On a compact Hausdorff space, `outerCapacity φ` is automatically submodular without an
explicit boundedness hypothesis. -/
theorem isSubmodular_outerCapacity_of_compactSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {φ : TopologicalSpace.Compacts X → ℝ}
    (hφ : IsAlternatingCapacityOfOrderTwo φ) : TauCeti.IsSubmodular (outerCapacity φ) :=
  hφ.isSubmodular_outerCapacity (bddAbove_range_of_monotone_compactSpace hφ.monotone)

/-- On a compact Hausdorff space, every analytic set has equal real-valued inner and outer
capacities for any alternating capacity of order two. -/
theorem innerCapacity_eq_outerCapacity_of_analyticSet_of_compactSpace
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {φ : TopologicalSpace.Compacts X → ℝ}
    (hφ : IsAlternatingCapacityOfOrderTwo φ) {S : Set X} (hS : AnalyticSet S) :
    innerCapacity φ S = outerCapacity φ S :=
  hφ.innerCapacity_eq_outerCapacity_of_analyticSet
    (bddAbove_range_of_monotone_compactSpace hφ.monotone) hS

/-- On a compact Polish space equipped with its Borel `σ`-algebra, every Borel measurable set has
equal real-valued inner and outer capacities for any alternating capacity of order two. -/
theorem innerCapacity_eq_outerCapacity_of_measurableSet_of_compactSpace {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : TopologicalSpace.Compacts X → ℝ} (hφ : IsAlternatingCapacityOfOrderTwo φ)
    {S : Set X} (hS : MeasurableSet S) : innerCapacity φ S = outerCapacity φ S :=
  hφ.innerCapacity_eq_outerCapacity_of_measurableSet
    (bddAbove_range_of_monotone_compactSpace hφ.monotone) hS

end CompactSpace

end Capacitability

end IsAlternatingCapacityOfOrderTwo

end MeasureTheory

end PaperLib
