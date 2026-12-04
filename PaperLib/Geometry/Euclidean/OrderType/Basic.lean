/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Higher-Dimensional Erdős–Szekeres Order-Type Numbers, Exact Evaluations, and Sharpness

This module develops the theory (under standard Lean axioms) of the base-$2$ exponential tower
`PaperLib.EuclideanSpace.expTower`
and the higher-dimensional Erdős–Szekeres order-type Ramsey number
`PaperLib.EuclideanSpace.orderTypeNumber` ($\mathrm{OT}_d(n)$) on `EuclideanSpace ℝ (Fin d)`:

1. **Base-$2$ exponential towers**:
   `PaperLib.EuclideanSpace.expTower`, strict monotonicity
   `PaperLib.EuclideanSpace.expTower_strictMono`, height monotonicity, and unit-step growth
   `PaperLib.EuclideanSpace.expTower_add_one_ge_add_one`.
2. **Hypergraph Ramsey finiteness of $\mathrm{OT}_d(n)$**:
   `PaperLib.EuclideanSpace.HasOrderTypeHomogeneousSubset`,
   `PaperLib.EuclideanSpace.orderTypeNumber`, unconditional finiteness and upper bound
   `PaperLib.EuclideanSpace.orderTypeNumber_le_hypergraphRamsey₂` via two-color $(d + 1)$-uniform
   hypergraph Ramsey numbers (`Finset.hypergraphRamsey₂ (d + 1) n n`), monotonicity in $n$, and the
   moment-curve lower bound `PaperLib.EuclideanSpace.le_orderTypeNumber`.
3. **Exact evaluations and hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   exact evaluations `PaperLib.EuclideanSpace.orderTypeNumber_zero`,
   `PaperLib.EuclideanSpace.orderTypeNumber_eq_self_of_le`,
   `PaperLib.EuclideanSpace.orderTypeNumber_one`,
   `PaperLib.EuclideanSpace.orderTypeNumber_one_eq_expTower`, and degenerate dimension-$0$ values
   (`0`, `1`, `2`), together with counterexamples (under standard Lean axioms) refuting the tower
   lower bound at $d = 0$
   (`PaperLib.EuclideanSpace.not_exists_pos_eventually_expTower_le_orderTypeNumber_zero`) and
   refuting omission of the threshold $N_0$ at $n = 0$ ($d \ge 2$) and at $n = 1$ ($d \ge 3$).

## Main declarations

* `PaperLib.EuclideanSpace.expTower`, `PaperLib.EuclideanSpace.expTower_strictMono`,
  `PaperLib.EuclideanSpace.expTower_add_one_ge_add_one`
* `PaperLib.EuclideanSpace.HasOrderTypeHomogeneousSubset`,
  `PaperLib.EuclideanSpace.orderTypeNumber`,
  `PaperLib.EuclideanSpace.hasOrderTypeHomogeneousSubset_hypergraphRamsey₂`,
  `PaperLib.EuclideanSpace.hasOrderTypeHomogeneousSubset_orderTypeNumber`,
  `PaperLib.EuclideanSpace.hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le`,
  `PaperLib.EuclideanSpace.orderTypeNumber_le_hypergraphRamsey₂`,
  `PaperLib.EuclideanSpace.orderTypeNumber_mono_right`,
  `PaperLib.EuclideanSpace.le_orderTypeNumber`
* `PaperLib.EuclideanSpace.orderTypeNumber_zero`,
  `PaperLib.EuclideanSpace.orderTypeNumber_eq_self_of_le`,
  `PaperLib.EuclideanSpace.orderTypeNumber_one`,
  `PaperLib.EuclideanSpace.orderTypeNumber_one_eq_expTower`,
  `PaperLib.EuclideanSpace.orderTypeNumber_zero_dim_one`,
  `PaperLib.EuclideanSpace.orderTypeNumber_zero_dim_of_two_le`,
  `PaperLib.EuclideanSpace.orderTypeNumber_zero_dim_le_two`,
  `PaperLib.EuclideanSpace.not_exists_pos_eventually_expTower_le_orderTypeNumber_zero`,
  `PaperLib.EuclideanSpace.not_forall_nat_expTower_le_orderTypeNumber`,
  `PaperLib.EuclideanSpace.not_forall_one_le_expTower_le_orderTypeNumber`
-/

public section

namespace PaperLib.EuclideanSpace

open Finset

section TowerAndOrderTypeNumber

private lemma lt_two_rpow_self (x : ℝ) : x < (2 : ℝ) ^ x := by
  by_cases hx : 0 ≤ x
  · have hfloor : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hnat : (⌊x⌋₊ + 1 : ℕ) ≤ 2 ^ ⌊x⌋₊ := Nat.lt_two_pow_self
    have hcast : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (⌊x⌋₊ : ℕ) := by exact_mod_cast hnat
    have hrpow : (2 : ℝ) ^ (⌊x⌋₊ : ℕ) ≤ (2 : ℝ) ^ x := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hx)
    exact lt_of_lt_of_le hfloor (hcast.trans hrpow)
  · exact lt_trans (lt_of_not_ge hx) (Real.rpow_pos_of_pos (by norm_num) x)

/-- Base-$2$ exponential tower $\mathrm{twr}_d(\alpha)$ on `ℝ`, defined by
`expTower 0 α = α`, `expTower 1 α = α`, and `expTower (d + 2) α = 2 ^ expTower (d + 1) α`. -/
@[expose] noncomputable def expTower : ℕ → ℝ → ℝ
  | 0, α => α
  | 1, α => α
  | d + 2, α => (2 : ℝ) ^ expTower (d + 1) α

/-- At height `0`, `expTower 0 α = α`. -/
@[simp, grind =]
lemma expTower_zero (α : ℝ) : expTower 0 α = α := rfl

/-- At height `1`, `expTower 1 α = α`. -/
@[simp, grind =]
lemma expTower_one (α : ℝ) : expTower 1 α = α := rfl

/-- At height `2`, `expTower 2 α = 2 ^ α`. -/
lemma expTower_two (α : ℝ) : expTower 2 α = (2 : ℝ) ^ α := rfl

/-- Recursion at height `d + 2`: `expTower (d + 2) α = 2 ^ expTower (d + 1) α`. -/
@[simp, grind =]
lemma expTower_add_two (d : ℕ) (α : ℝ) :
    expTower (d + 2) α = (2 : ℝ) ^ expTower (d + 1) α := rfl

/-- For `d ≥ 1`, `expTower (d + 1) α = 2 ^ expTower d α`. -/
lemma expTower_succ {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    expTower (d + 1) α = (2 : ℝ) ^ expTower d α := by
  rcases d with _ | k
  · omega
  · rfl

/-- For `d ≥ 2`, `expTower d α` is strictly positive for all `α : ℝ`. -/
lemma expTower_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    0 < expTower d α := by
  rcases d with _ | _ | k
  · omega
  · omega
  · rw [expTower_add_two]
    exact Real.rpow_pos_of_pos (by norm_num) _

/-- If `α > 0`, then `expTower d α > 0` for every `d : ℕ`. -/
lemma expTower_pos {d : ℕ} {α : ℝ} (hα : 0 < α) : 0 < expTower d α := by
  rcases d with _ | _ | d
  · exact hα
  · exact hα
  · exact expTower_pos_of_two_le (by omega) α

/-- If `0 ≤ α`, then `0 ≤ expTower d α` for every `d : ℕ`. -/
lemma expTower_nonneg {d : ℕ} {α : ℝ} (hα : 0 ≤ α) : 0 ≤ expTower d α := by
  rcases d with _ | _ | d
  · exact hα
  · exact hα
  · exact (expTower_pos_of_two_le (by omega) α).le

/-- For `d ≥ 1`, `expTower d α < expTower (d + 1) α`. -/
lemma expTower_lt_succ {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    expTower d α < expTower (d + 1) α := by
  rw [expTower_succ hd]
  exact lt_two_rpow_self (expTower d α)

/-- For every `d : ℕ`, `expTower d α ≤ expTower (d + 1) α`. -/
lemma expTower_le_succ (d : ℕ) (α : ℝ) :
    expTower d α ≤ expTower (d + 1) α := by
  rcases d with _ | d
  · exact le_rfl
  · exact (expTower_lt_succ (Nat.succ_pos d) α).le

/-- For every `d : ℕ` and `α : ℝ`, `α ≤ expTower d α`. -/
lemma self_le_expTower (d : ℕ) (α : ℝ) : α ≤ expTower d α := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact ih.trans (expTower_le_succ d α)

/-- `expTower d α` is monotone in the height `d`. -/
lemma expTower_mono_left {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (α : ℝ) :
    expTower d₁ α ≤ expTower d₂ α :=
  (monotone_nat_of_le_succ fun d ↦ expTower_le_succ d α) hd

/-- For every `d : ℕ`, `expTower d` is strictly increasing on `ℝ`. -/
theorem expTower_strictMono (d : ℕ) : StrictMono (expTower d) := by
  induction d with
  | zero => exact fun _ _ h ↦ h
  | succ d ih =>
    rcases d with _ | d
    · exact fun _ _ h ↦ h
    · intro α₁ α₂ hα
      rw [expTower_add_two, expTower_add_two]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (ih hα)

/-- For every `d : ℕ`, `expTower d` is monotone on `ℝ`. -/
lemma expTower_mono (d : ℕ) : Monotone (expTower d) :=
  (expTower_strictMono d).monotone

/-- Unit-step growth of `expTower`: for `d ≥ 1` and `α ≥ 0`,
`expTower d α + 1 ≤ expTower d (α + 1)`. -/
theorem expTower_add_one_ge_add_one {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 ≤ α) :
    expTower d α + 1 ≤ expTower d (α + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ 1 + k := by omega
    have hstep := ih hk1
    have hnonneg : 0 ≤ expTower (1 + k) α := expTower_nonneg hα
    have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ expTower (1 + k) α :=
      Real.one_le_rpow (by norm_num) hnonneg
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, expTower_succ hk1, expTower_succ hk1]
    calc (2 : ℝ) ^ expTower (1 + k) α + 1
        ≤ (2 : ℝ) ^ expTower (1 + k) α + (2 : ℝ) ^ expTower (1 + k) α := by linarith
      _ = (2 : ℝ) ^ (expTower (1 + k) α + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
          ring
      _ ≤ (2 : ℝ) ^ expTower (1 + k) (α + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep

/-- Predicate $\mathcal{H}_{d, n}(N)$ asserting that every finite set of at least `N` points in
general position in `EuclideanSpace ℝ (Fin d)` contains an `n`-element order-type homogeneous
subset. -/
@[expose] def HasOrderTypeHomogeneousSubset (d n N : ℕ) : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin d)), IsInGeneralPositionSet X → N ≤ X.card →
    ∃ Y ⊆ X, Y.card = n ∧ IsOrderTypeHomogeneousSet Y

/-- Definitional characterization of `PaperLib.EuclideanSpace.HasOrderTypeHomogeneousSubset`. -/
@[grind =]
lemma hasOrderTypeHomogeneousSubset_iff {d n N : ℕ} :
    HasOrderTypeHomogeneousSubset d n N ↔
      ∀ X : Finset (EuclideanSpace ℝ (Fin d)), IsInGeneralPositionSet X → N ≤ X.card →
        ∃ Y ⊆ X, Y.card = n ∧ IsOrderTypeHomogeneousSet Y :=
  Iff.rfl

/-- Upward monotonicity of `HasOrderTypeHomogeneousSubset d n N` in `N`. -/
lemma HasOrderTypeHomogeneousSubset.mono_right {d n N₁ N₂ : ℕ}
    (h : HasOrderTypeHomogeneousSubset d n N₁) (hN : N₁ ≤ N₂) :
    HasOrderTypeHomogeneousSubset d n N₂ :=
  fun X hX hcard ↦ h X hX (hN.trans hcard)

/-- Downward monotonicity of `HasOrderTypeHomogeneousSubset d n N` in `n`. -/
lemma HasOrderTypeHomogeneousSubset.mono_left {d n₁ n₂ N : ℕ} (hn : n₁ ≤ n₂)
    (h : HasOrderTypeHomogeneousSubset d n₂ N) :
    HasOrderTypeHomogeneousSubset d n₁ N := by
  intro X hX hcard
  obtain ⟨Y, hYX, hYcard, hYoth⟩ := h X hX hcard
  obtain ⟨Z, hZY, hZcard, hZoth⟩ := hYoth.exists_subset_card_eq (hYcard ▸ hn)
  exact ⟨Z, hZY.trans hYX, hZcard, hZoth⟩

/-- **Higher-Dimensional Erdős–Szekeres Finiteness Theorem**: for every `d, n : ℕ`, any
general-position set in `EuclideanSpace ℝ (Fin d)` of size at least
`Finset.hypergraphRamsey₂ (d + 1) n n` contains an `n`-element order-type homogeneous subset. -/
theorem hasOrderTypeHomogeneousSubset_hypergraphRamsey₂ (d n : ℕ) :
    HasOrderTypeHomogeneousSubset d n (Finset.hypergraphRamsey₂ (d + 1) n n) := by
  classical
  intro X hX hcard
  let e : Fin X.card ≃ X := X.equivFin.symm
  let x : Fin X.card → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i : EuclideanSpace ℝ (Fin d))
  have hx : EuclideanSpace.InGeneralPosition x :=
    (isInGeneralPositionSet_iff_inGeneralPosition X e).mp hX
  have hram : Finset.IsHypergraphRamsey₂ (d + 1) (Fin X.card) n n :=
    Finset.hypergraphRamsey₂_le_iff.mp hcard
  let c : {E : Finset (Fin X.card) // E.card = d + 1} → Fin 2 :=
    fun E ↦ if 0 < orientationDet (x ∘ E.1.orderEmbOfFin E.2) then 1 else 0
  have hextract : ∀ (b : Fin 2) (S : Finset (Fin X.card)), S.card = n →
      Finset.IsUniformMono (d + 1) c b S →
      ∃ Y ⊆ X, Y.card = n ∧ IsOrderTypeHomogeneousSet Y := by
    intro b S hScard hmono
    let g : Fin n ↪o Fin X.card := S.orderEmbOfFin hScard
    have hg_oth : IsOrderTypeHomogeneous (x ∘ g) := by
      have hcolor : ∀ f : Fin (d + 1) ↪o Fin n,
          (if 0 < orientationDet ((x ∘ g) ∘ f) then (1 : Fin 2) else 0) = b := by
        intro f
        let E : Finset (Fin X.card) := Finset.univ.map (f.trans g).toEmbedding
        have hEcard : E.card = d + 1 := by simp [E]
        have hES : E ⊆ S := by
          intro j hj
          rcases Finset.mem_map.mp hj with ⟨i, -, rfl⟩
          exact Finset.orderEmbOfFin_mem S hScard (f i)
        have huniq : f.trans g = E.orderEmbOfFin hEcard :=
          Finset.orderEmbOfFin_unique' hEcard fun i ↦
            Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hcE : c ⟨E, hEcard⟩ = b := Finset.isUniformMono_iff.mp hmono E hEcard hES
        have hcomp : (x ∘ g) ∘ f = x ∘ E.orderEmbOfFin hEcard := by
          rw [← huniq]
          rfl
        simpa [c, hcomp] using hcE
      fin_cases b
      · refine isOrderTypeHomogeneous_iff.mpr (Or.inr (isNegativelyOriented_iff.mpr fun f ↦ ?_))
        have hf0 := hcolor f
        split_ifs at hf0 with hpos
        · exact absurd hf0 (by decide)
        · exact lt_of_le_of_ne (not_lt.mp hpos)
            (InGeneralPosition.orientationDet_ne_zero hx (f.trans g))
      · refine isOrderTypeHomogeneous_iff.mpr (Or.inl (isPositivelyOriented_iff.mpr fun f ↦ ?_))
        have hf1 := hcolor f
        split_ifs at hf1 with hpos
        · exact hpos
        · exact absurd hf1 (by decide)
    have hinj : Function.Injective (x ∘ g) :=
      (Subtype.val_injective.comp e.injective).comp g.injective
    refine ⟨Finset.univ.image (x ∘ g), ?_, ?_, hg_oth.isOrderTypeHomogeneousSet_univ_image hinj⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, -, rfl⟩
      exact (e (g i)).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rcases Finset.isHypergraphRamsey₂_iff.mp hram c with ⟨S, hScard, hS⟩ | ⟨T, hTcard, hT⟩
  · exact hextract 0 S hScard hS
  · exact hextract 1 T hTcard hT

/-- Non-vacuity of the defining threshold set of `orderTypeNumber d n`. -/
lemma exists_hasOrderTypeHomogeneousSubset (d n : ℕ) :
    ∃ N : ℕ, HasOrderTypeHomogeneousSubset d n N :=
  ⟨Finset.hypergraphRamsey₂ (d + 1) n n, hasOrderTypeHomogeneousSubset_hypergraphRamsey₂ d n⟩

/-- The higher-dimensional Erdős–Szekeres order-type number $\mathrm{OT}_d(n)$, defined as the
smallest `N : ℕ` such that every finite set of at least `N` points in general position in
`EuclideanSpace ℝ (Fin d)` contains an `n`-element order-type homogeneous subset. -/
noncomputable def orderTypeNumber (d n : ℕ) : ℕ :=
  sInf {N : ℕ | HasOrderTypeHomogeneousSubset d n N}

/-- Definitional unfolding of `PaperLib.EuclideanSpace.orderTypeNumber`. -/
lemma orderTypeNumber_def (d n : ℕ) :
    orderTypeNumber d n = sInf {N : ℕ | HasOrderTypeHomogeneousSubset d n N} := by
  rfl

/-- Attainment of `HasOrderTypeHomogeneousSubset` at `orderTypeNumber d n`. -/
theorem hasOrderTypeHomogeneousSubset_orderTypeNumber (d n : ℕ) :
    HasOrderTypeHomogeneousSubset d n (orderTypeNumber d n) := by
  exact Nat.sInf_mem (s := {N : ℕ | HasOrderTypeHomogeneousSubset d n N})
    (exists_hasOrderTypeHomogeneousSubset d n)

/-- Threshold characterization: `HasOrderTypeHomogeneousSubset d n N ↔ orderTypeNumber d n ≤ N`. -/
theorem hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le {d n N : ℕ} :
    HasOrderTypeHomogeneousSubset d n N ↔ orderTypeNumber d n ≤ N := by
  exact ⟨fun h ↦ Nat.sInf_le h, (hasOrderTypeHomogeneousSubset_orderTypeNumber d n).mono_right⟩

/-- Hypergraph Ramsey upper bound:
`orderTypeNumber d n ≤ Finset.hypergraphRamsey₂ (d + 1) n n`. -/
theorem orderTypeNumber_le_hypergraphRamsey₂ (d n : ℕ) :
    orderTypeNumber d n ≤ Finset.hypergraphRamsey₂ (d + 1) n n :=
  hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp
    (hasOrderTypeHomogeneousSubset_hypergraphRamsey₂ d n)

/-- Monotonicity of `orderTypeNumber d n` in `n`. -/
theorem orderTypeNumber_mono_right (d : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    orderTypeNumber d n₁ ≤ orderTypeNumber d n₂ :=
  hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp
    ((hasOrderTypeHomogeneousSubset_orderTypeNumber d n₂).mono_left hn)

/-- In positive dimension `d ≥ 1`, `n ≤ orderTypeNumber d n`. -/
theorem le_orderTypeNumber {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n ≤ orderTypeNumber d n := by
  set N := orderTypeNumber d n
  have hmc_card : (momentCurveFinset d N).card = N := card_momentCurveFinset hd N
  obtain ⟨Y, hY, hYcard, -⟩ := hasOrderTypeHomogeneousSubset_orderTypeNumber d n
    (momentCurveFinset d N) (isInGeneralPositionSet_momentCurveFinset d N) hmc_card.ge
  calc n = Y.card := hYcard.symm
    _ ≤ (momentCurveFinset d N).card := Finset.card_le_card hY
    _ = N := hmc_card

end TowerAndOrderTypeNumber


section ExactEvaluationsAndSharpness

/-- For every `d : ℕ`, `orderTypeNumber d 0 = 0`. -/
@[simp, grind =]
theorem orderTypeNumber_zero (d : ℕ) :
    orderTypeNumber d 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp ?_)
  intro X _ _
  exact ⟨∅, Finset.empty_subset X, Finset.card_empty,
    isOrderTypeHomogeneousSet_of_card_le (by simp)⟩

/-- For `d ≥ 1` and `n ≤ d + 1`, `orderTypeNumber d n = n`. -/
theorem orderTypeNumber_eq_self_of_le {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ d + 1) :
    orderTypeNumber d n = n := by
  refine le_antisymm (hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp ?_)
    (le_orderTypeNumber hd n)
  intro X hX hcard
  obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨Y, hYX, hYcard, (hX.subset hYX).isOrderTypeHomogeneousSet_of_card_le_succ (hYcard ▸ hn)⟩

/-- Exact evaluation in dimension `d = 1`: `orderTypeNumber 1 n = n` for all `n : ℕ`. -/
@[simp, grind =]
theorem orderTypeNumber_one (n : ℕ) :
    orderTypeNumber 1 n = n := by
  refine le_antisymm (hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp ?_)
    (le_orderTypeNumber le_rfl n)
  intro X _ hcard
  obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨Y, hYX, hYcard, isOrderTypeHomogeneousSet_fin_one Y⟩

/-- Base case `d = 1` of the tower bound: `(orderTypeNumber 1 n : ℝ) = expTower 1 (n : ℝ)`. -/
theorem orderTypeNumber_one_eq_expTower (n : ℕ) :
    (orderTypeNumber 1 n : ℝ) = expTower 1 (n : ℝ) := by
  simp

private lemma card_le_one_finset_zero (X : Finset (EuclideanSpace ℝ (Fin 0))) :
    X.card ≤ 1 := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (EuclideanSpace.equiv (Fin 0) ℝ).toEquiv.subsingleton
  exact Finset.card_le_one.mpr fun a _ b _ ↦ hsub.elim a b

/-- In degenerate dimension `d = 0`, `orderTypeNumber 0 1 = 1`. -/
@[simp, grind =]
theorem orderTypeNumber_zero_dim_one :
    orderTypeNumber 0 1 = 1 := by
  apply le_antisymm
  · refine hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp fun X _ hcard ↦ ?_
    have hX1 : X.card = 1 := le_antisymm (card_le_one_finset_zero X) hcard
    refine ⟨X, Finset.Subset.refl X, hX1, isOrderTypeHomogeneousSet_iff.mpr
      ⟨X.equivFin.symm, isOrderTypeHomogeneous_iff.mpr
        (Or.inl (isPositivelyOriented_iff.mpr fun f ↦ ?_))⟩⟩
    simp
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hhas := hasOrderTypeHomogeneousSubset_orderTypeNumber 0 1
    rw [h0] at hhas
    have hemp_gp : IsInGeneralPositionSet (∅ : Finset (EuclideanSpace ℝ (Fin 0))) :=
      isInGeneralPositionSet_iff.mpr fun _ _ _ ↦ by
        have : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
          (EuclideanSpace.equiv (Fin 0) ℝ).toEquiv.subsingleton
        exact affineIndependent_of_subsingleton ℝ _
    obtain ⟨Y, hY, hYcard, -⟩ := hhas ∅ hemp_gp (Nat.zero_le _)
    rw [Finset.subset_empty.mp hY] at hYcard
    exact Nat.zero_ne_one hYcard

/-- In degenerate dimension `d = 0`, for all `n ≥ 2`, `orderTypeNumber 0 n = 2`. -/
theorem orderTypeNumber_zero_dim_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    orderTypeNumber 0 n = 2 := by
  apply le_antisymm
  · refine hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp fun X _ hcard ↦ ?_
    exact absurd (hcard.trans (card_le_one_finset_zero X)) (by omega)
  · by_contra! hlt
    have hhas : HasOrderTypeHomogeneousSubset 0 n 1 :=
      (hasOrderTypeHomogeneousSubset_orderTypeNumber 0 n).mono_right (by omega)
    let X : Finset (EuclideanSpace ℝ (Fin 0)) := {0}
    have hXgp : IsInGeneralPositionSet X :=
      isInGeneralPositionSet_iff.mpr fun s _ _ ↦ by
        have : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
          (EuclideanSpace.equiv (Fin 0) ℝ).toEquiv.subsingleton
        exact affineIndependent_of_subsingleton ℝ _
    obtain ⟨Y, hYX, hYcard, -⟩ := hhas X hXgp (by simp [X])
    have hle : Y.card ≤ 1 := (Finset.card_le_card hYX).trans (by simp [X])
    omega

/-- In degenerate dimension `d = 0`, `orderTypeNumber 0 n ≤ 2` for every `n : ℕ`. -/
theorem orderTypeNumber_zero_dim_le_two (n : ℕ) :
    orderTypeNumber 0 n ≤ 2 := by
  refine hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp fun X _ hcard ↦ ?_
  exact absurd (hcard.trans (card_le_one_finset_zero X)) (by omega)

/-- **Sharpness of `1 ≤ d`**: at `d = 0`, there do not exist `c > 0` and `N₀ : ℕ` such that
`expTower 0 (c * n) ≤ orderTypeNumber 0 n` for all `n ≥ N₀`. -/
theorem not_exists_pos_eventually_expTower_le_orderTypeNumber_zero :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
        expTower 0 (c * (n : ℝ)) ≤ (orderTypeNumber 0 n : ℝ) := by
  rintro ⟨c, hc, N₀, hN₀⟩
  let n : ℕ := max N₀ (⌊3 / c⌋₊ + 1)
  have hn_ge : N₀ ≤ n := le_max_left _ _
  have hn_gt : 3 / c < (n : ℝ) := by
    calc 3 / c < (⌊3 / c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (3 / c)
      _ = ((⌊3 / c⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hcn : 3 < c * (n : ℝ) := by
    have := (div_lt_iff₀ hc).mp hn_gt
    linarith
  have hle : c * (n : ℝ) ≤ (orderTypeNumber 0 n : ℝ) := by
    simpa using hN₀ n hn_ge
  have h2 : (orderTypeNumber 0 n : ℝ) ≤ 2 := by
    exact_mod_cast orderTypeNumber_zero_dim_le_two n
  linarith

/-- **Sharpness of `N₀` at `n = 0`**: for every `d ≥ 2` and `c : ℝ`, the bound
`expTower d (c * n) ≤ orderTypeNumber d n` fails at `n = 0`. -/
theorem not_forall_nat_expTower_le_orderTypeNumber {d : ℕ} (hd : 2 ≤ d) (c : ℝ) :
    ¬ ∀ n : ℕ, expTower d (c * (n : ℝ)) ≤ (orderTypeNumber d n : ℝ) := by
  intro h
  have h0 := h 0
  have hpos : 0 < expTower d 0 := expTower_pos_of_two_le hd 0
  simp only [Nat.cast_zero, mul_zero, orderTypeNumber_zero] at h0
  linarith

/-- **Sharpness of `N₀ > 1` for `d ≥ 3`**: for every `d ≥ 3` and `c > 0`, the bound
`expTower d (c * n) ≤ orderTypeNumber d n` fails even at `n = 1`. -/
theorem not_forall_one_le_expTower_le_orderTypeNumber {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ n : ℕ, 1 ≤ n → expTower d (c * (n : ℝ)) ≤ (orderTypeNumber d n : ℝ) := by
  intro h
  have h1 := h 1 le_rfl
  rw [Nat.cast_one, mul_one, orderTypeNumber_eq_self_of_le (by omega) (by omega), Nat.cast_one]
    at h1
  have hc2 : (1 : ℝ) < (2 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc
  have htwr3 : (2 : ℝ) < expTower 3 c := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, expTower_add_two, expTower_two]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < (2 : ℝ) ^ ((2 : ℝ) ^ c) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc2
  have hle : expTower 3 c ≤ expTower d c := expTower_mono_left hd c
  linarith

end ExactEvaluationsAndSharpness

end PaperLib.EuclideanSpace
