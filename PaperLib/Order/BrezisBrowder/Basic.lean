module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Brézis–Browder Order Principle

This module formalizes the Brézis–Browder order principle for monotone real-valued functionals on
preorders in which monotone sequences (or `S`-bounded monotone sequences) admit upper bounds,
together with global-range, antitone bounded-below, order-dual, and partial-order maximal-element
corollaries, as well as concrete positive and hypothesis-sharpness witnesses.

## Main declarations

- `Order.exists_le_and_forall_le_eq_of_monotone_of_chain_bddAbove`: the sharp Brézis–Browder
  order principle for monotone `S : α → ℝ` assuming every `S`-bounded monotone sequence in `α`
  has an upper bound and `BddAbove (S '' Set.Ici x₀)`.
- `Order.exists_le_and_forall_le_eq_of_monotone_bddAbove`: the Brézis–Browder order principle
  assuming every monotone sequence `u : ℕ → α` has an upper bound and `BddAbove (S '' Set.Ici x₀)`.
- `Order.exists_le_and_forall_le_eq_of_monotone_bddAbove_range`: global `BddAbove (Set.range S)`
  corollary.
- `Order.exists_le_and_forall_le_eq_of_antitone_of_chain_bddBelow`,
  `Order.exists_le_and_forall_le_eq_of_antitone_bddBelow`,
  `Order.exists_le_and_forall_le_eq_of_antitone_bddBelow_range`: antitone and bounded-below dual
  stabilization principles along upward moves `x₀ ≤ m`.
- `Order.exists_le_and_forall_le_eq_of_monotone_bddBelow_Iic`: downward order-dual stabilization
  principle for `Monotone S` and `BddBelow (S '' Set.Iic x₀)`.
- `Order.exists_le_and_isMax_of_strictMono_bddAbove`,
  `Order.exists_le_and_isMax_of_strictMono_bddAbove_range`,
  `Order.exists_le_and_isMax_of_strictAnti_bddBelow`,
  `Order.exists_le_and_isMin_of_strictMono_bddBelow_Iic`: maximal and minimal element corollaries on
  partial orders via strict monotonicity or strict antitonicity.
- `Order.nontrivial_Iic_one`, `Order.exists_le_and_isMax_Iic_one`: nontrivial positive witness on
  `Set.Iic (1 : ℝ)` with `Subtype.val`.
- `Order.nat_cast_chain_bddAbove_bounded`, `Order.not_bddAbove_nat_cast_Ici`,
  `Order.not_exists_le_and_forall_le_eq_nat_cast`: sharpness witness on `(ℕ, ≤)` with `Nat.cast`
  showing necessity of `BddAbove`.
- `Order.nontrivial_Ico_zero_one`, `Order.bddAbove_Ico_zero_one`,
  `Order.not_chain_bdd_Ico_zero_one`, `Order.not_exists_le_and_forall_le_eq_Ico_zero_one`,
  `Order.not_exists_le_and_isMax_Ico_zero_one`: sharpness witness on `Set.Ico (0 : ℝ) 1` with
  `Subtype.val` showing necessity of chain upper-boundedness.
- `Order.exists_le_and_forall_le_eq_not_isMax_const_Iic_one`: witness showing that weak
  monotonicity of `S` does not force a stabilizing point to be maximal.
-/

@[expose] public section

open Set

namespace Order

/-! ### Main Stabilization Principle and Duals -/

section Preorder

variable {α : Type*} [Preorder α]

/-- **Brézis–Browder order principle** (sharp `S`-bounded chain form): on a preorder `α`, if
`S : α → ℝ` is monotone, every monotone sequence `u : ℕ → α` along which `S ∘ u` is bounded above
admits an upper bound in `α`, and `S` is bounded above on `Set.Ici x₀`, then there exists `m` with
`x₀ ≤ m` such that `S` is constant on `Set.Ici m`. -/
theorem exists_le_and_forall_le_eq_of_monotone_of_chain_bddAbove
    {S : α → ℝ} (hS : Monotone S)
    (hchain : ∀ u : ℕ → α, Monotone u → BddAbove (Set.range (S ∘ u)) →
      ∃ z : α, ∀ n : ℕ, u n ≤ z)
    {x₀ : α} (hbdd : BddAbove (S '' Set.Ici x₀)) :
    ∃ m : α, x₀ ≤ m ∧ ∀ y : α, m ≤ y → S m = S y := by
  classical
  let φ : α → ℝ := fun x ↦ sSup (S '' Set.Ici x)
  have hne : ∀ x : α, (S '' Set.Ici x).Nonempty := fun x ↦ ⟨S x, x, le_rfl, rfl⟩
  have hbdd_of : ∀ {x : α}, x₀ ≤ x → BddAbove (S '' Set.Ici x) := fun hx ↦
    hbdd.mono (image_mono (Ici_subset_Ici.mpr hx))
  have hle_φ : ∀ {x : α}, x₀ ≤ x → S x ≤ φ x := fun {x} hx ↦
    le_csSup (hbdd_of hx) ⟨x, le_rfl, rfl⟩
  have hstep : ∀ x : {x : α // x₀ ≤ x},
      ∃ x' : {x : α // x₀ ≤ x}, x.1 ≤ x'.1 ∧ S x.1 + φ x.1 ≤ 2 * S x'.1 := by
    intro x
    rcases (hle_φ x.2).eq_or_lt with h_eq | h_lt
    · exact ⟨x, le_rfl, by linarith⟩
    · have hmid : (S x.1 + φ x.1) / 2 < φ x.1 := by linarith
      obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup (hne x.1) hmid
      exact ⟨⟨y, x.2.trans hy⟩, hy, by linarith⟩
  choose next hnext_le hnext_val using hstep
  let u : ℕ → {x : α // x₀ ≤ x} := fun n ↦ Nat.rec ⟨x₀, le_rfl⟩ (fun _ prev ↦ next prev) n
  have hu_mono : Monotone (fun n ↦ (u n).1) :=
    monotone_nat_of_le_succ fun n ↦ hnext_le (u n)
  have hu_bdd : BddAbove (Set.range (S ∘ fun n ↦ (u n).1)) := by
    refine hbdd.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨(u n).1, (u n).2, rfl⟩
  obtain ⟨m, hm⟩ := hchain (fun n ↦ (u n).1) hu_mono hu_bdd
  have hx₀m : x₀ ≤ m := by
    simpa [u] using hm 0
  refine ⟨m, hx₀m, fun y hmy ↦ le_antisymm (hS hmy) ?_⟩
  have hgap : ∀ n : ℕ, φ (u n).1 - S (u n).1 ≤ (φ x₀ - S x₀) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hφ_mono : φ (u (n + 1)).1 ≤ φ (u n).1 :=
        csSup_le (hne (u (n + 1)).1) fun r hr ↦
          le_csSup (hbdd_of (u n).2) (image_mono (Ici_subset_Ici.mpr (hnext_le (u n))) hr)
      have hval : S (u n).1 + φ (u n).1 ≤ 2 * S (u (n + 1)).1 := hnext_val (u n)
      have hhalf : φ (u (n + 1)).1 - S (u (n + 1)).1 ≤ (φ (u n).1 - S (u n).1) / 2 := by
        linarith
      calc φ (u (n + 1)).1 - S (u (n + 1)).1
          ≤ (φ (u n).1 - S (u n).1) / 2 := hhalf
        _ ≤ ((φ x₀ - S x₀) / (2 : ℝ) ^ n) / 2 := by linarith
        _ = (φ x₀ - S x₀) / (2 : ℝ) ^ (n + 1) := by ring
  by_contra! hlt
  have hpos : 0 < S y - S m := sub_pos.mpr hlt
  have hbound_n : ∀ n : ℕ, S y - S m ≤ (φ x₀ - S x₀) / (2 : ℝ) ^ n := by
    intro n
    have hun_le_m : (u n).1 ≤ m := hm n
    have hun_le_y : (u n).1 ≤ y := hun_le_m.trans hmy
    have hSy_le : S y ≤ φ (u n).1 := le_csSup (hbdd_of (u n).2) ⟨y, hun_le_y, rfl⟩
    have hSun_le : S (u n).1 ≤ S m := hS hun_le_m
    linarith [hgap n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((φ x₀ - S x₀) / (S y - S m))
  have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlt_pow : (φ x₀ - S x₀) / (S y - S m) < (2 : ℝ) ^ n := hn.trans hpow
  have hcontra : (φ x₀ - S x₀) / (2 : ℝ) ^ n < S y - S m := by
    rw [div_lt_iff₀ h2n_pos]
    rw [div_lt_iff₀ hpos] at hlt_pow
    linarith
  linarith [hbound_n n]

/-- **Brézis–Browder order principle**: on a preorder `α`, if `S : α → ℝ` is monotone, every
monotone sequence `u : ℕ → α` has an upper bound in `α`, and `S` is bounded above on `Set.Ici x₀`,
then there exists `m` with `x₀ ≤ m` such that `S m = S y` for every `y ≥ m`. -/
theorem exists_le_and_forall_le_eq_of_monotone_bddAbove
    {S : α → ℝ} (hS : Monotone S)
    (hchain : ∀ u : ℕ → α, Monotone u → ∃ z : α, ∀ n : ℕ, u n ≤ z)
    {x₀ : α} (hbdd : BddAbove (S '' Set.Ici x₀)) :
    ∃ m : α, x₀ ≤ m ∧ ∀ y : α, m ≤ y → S m = S y :=
  exists_le_and_forall_le_eq_of_monotone_of_chain_bddAbove hS (fun u hu _ ↦ hchain u hu) hbdd

/-- Global-range corollary of the Brézis–Browder order principle: if `S : α → ℝ` is monotone with
`BddAbove (Set.range S)` and every monotone sequence in `α` has an upper bound, then above any
`x₀ : α` there exists `m ≥ x₀` on whose upper cone `S` is constant. -/
theorem exists_le_and_forall_le_eq_of_monotone_bddAbove_range
    {S : α → ℝ} (hS : Monotone S)
    (hchain : ∀ u : ℕ → α, Monotone u → ∃ z : α, ∀ n : ℕ, u n ≤ z)
    (hbdd : BddAbove (Set.range S)) (x₀ : α) :
    ∃ m : α, x₀ ≤ m ∧ ∀ y : α, m ≤ y → S m = S y :=
  exists_le_and_forall_le_eq_of_monotone_bddAbove hS hchain
    (hbdd.mono (image_subset_range S (Set.Ici x₀)))

/-- Sharp antitone bounded-below dual of the Brézis–Browder order principle: if `S : α → ℝ` is
antitone, every monotone sequence `u : ℕ → α` along which `S ∘ u` is bounded below admits an upper
bound in `α`, and `BddBelow (S '' Set.Ici x₀)`, then there exists `m ≥ x₀` such that `S` is
constant on `Set.Ici m`. -/
theorem exists_le_and_forall_le_eq_of_antitone_of_chain_bddBelow
    {S : α → ℝ} (hS : Antitone S)
    (hchain : ∀ u : ℕ → α, Monotone u → BddBelow (Set.range (S ∘ u)) →
      ∃ z : α, ∀ n : ℕ, u n ≤ z)
    {x₀ : α} (hbdd : BddBelow (S '' Set.Ici x₀)) :
    ∃ m : α, x₀ ≤ m ∧ ∀ y : α, m ≤ y → S m = S y := by
  have hS_neg : Monotone (fun x ↦ -S x) := fun _ _ h ↦ neg_le_neg (hS h)
  have hchain_neg : ∀ u : ℕ → α, Monotone u →
      BddAbove (Set.range ((fun x ↦ -S x) ∘ u)) → ∃ z : α, ∀ n : ℕ, u n ≤ z := by
    intro u hu ⟨c, hc⟩
    refine hchain u hu ⟨-c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle : -S (u n) ≤ c := hc ⟨n, rfl⟩
    change -c ≤ S (u n)
    linarith
  have hbdd_neg : BddAbove ((fun x ↦ -S x) '' Set.Ici x₀) := by
    obtain ⟨c, hc⟩ := hbdd
    refine ⟨-c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (hc ⟨y, hy, rfl⟩)
  obtain ⟨m, hx₀m, hm⟩ :=
    exists_le_and_forall_le_eq_of_monotone_of_chain_bddAbove hS_neg hchain_neg hbdd_neg
  exact ⟨m, hx₀m, fun y hmy ↦ neg_inj.mp (hm y hmy)⟩

/-- Antitone bounded-below dual of the Brézis–Browder order principle: if `S : α → ℝ` is antitone,
every monotone sequence in `α` has an upper bound, and `BddBelow (S '' Set.Ici x₀)`, then there
exists `m ≥ x₀` such that `S m = S y` for all `y ≥ m`. -/
theorem exists_le_and_forall_le_eq_of_antitone_bddBelow
    {S : α → ℝ} (hS : Antitone S)
    (hchain : ∀ u : ℕ → α, Monotone u → ∃ z : α, ∀ n : ℕ, u n ≤ z)
    {x₀ : α} (hbdd : BddBelow (S '' Set.Ici x₀)) :
    ∃ m : α, x₀ ≤ m ∧ ∀ y : α, m ≤ y → S m = S y :=
  exists_le_and_forall_le_eq_of_antitone_of_chain_bddBelow hS (fun u hu _ ↦ hchain u hu) hbdd

/-- Global-range antitone bounded-below corollary of the Brézis–Browder order principle. -/
theorem exists_le_and_forall_le_eq_of_antitone_bddBelow_range
    {S : α → ℝ} (hS : Antitone S)
    (hchain : ∀ u : ℕ → α, Monotone u → ∃ z : α, ∀ n : ℕ, u n ≤ z)
    (hbdd : BddBelow (Set.range S)) (x₀ : α) :
    ∃ m : α, x₀ ≤ m ∧ ∀ y : α, m ≤ y → S m = S y :=
  exists_le_and_forall_le_eq_of_antitone_bddBelow hS hchain
    (hbdd.mono (image_subset_range S (Set.Ici x₀)))

/-- Downward order-dual Brézis–Browder principle: if `S : α → ℝ` is monotone, every antitone
sequence `u : ℕ → α` has a lower bound in `α`, and `BddBelow (S '' Set.Iic x₀)`, then there
exists `m ≤ x₀` such that `S m = S y` for all `y ≤ m`. -/
theorem exists_le_and_forall_le_eq_of_monotone_bddBelow_Iic
    {S : α → ℝ} (hS : Monotone S)
    (hchain : ∀ u : ℕ → α, Antitone u → ∃ z : α, ∀ n : ℕ, z ≤ u n)
    {x₀ : α} (hbdd : BddBelow (S '' Set.Iic x₀)) :
    ∃ m : α, m ≤ x₀ ∧ ∀ y : α, y ≤ m → S m = S y := by
  let S' : αᵒᵈ → ℝ := S ∘ OrderDual.ofDual
  have hS' : Antitone S' := fun _ _ h ↦ hS h
  have hchain' : ∀ u : ℕ → αᵒᵈ, Monotone u → ∃ z : αᵒᵈ, ∀ n : ℕ, u n ≤ z := by
    intro u hu
    obtain ⟨z, hz⟩ := hchain (OrderDual.ofDual ∘ u) fun _ _ h ↦ hu h
    exact ⟨OrderDual.toDual z, hz⟩
  have hbdd' : BddBelow (S' '' Set.Ici (OrderDual.toDual x₀)) := by
    obtain ⟨c, hc⟩ := hbdd
    refine ⟨c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hc ⟨OrderDual.ofDual y, hy, rfl⟩
  obtain ⟨m, hx₀m, hm⟩ := exists_le_and_forall_le_eq_of_antitone_bddBelow hS' hchain' hbdd'
  exact ⟨OrderDual.ofDual m, hx₀m, fun y hmy ↦ hm (OrderDual.toDual y) hmy⟩

end Preorder

/-! ### Maximal and Minimal Elements in Partial Orders -/

section PartialOrder

variable {α : Type*} [PartialOrder α]

/-- Maximal-element corollary on partial orders: if `S : α → ℝ` is strictly monotone, every
monotone sequence `u : ℕ → α` has an upper bound in `α`, and `BddAbove (S '' Set.Ici x₀)`, then
there exists a maximal element `m` of `α` with `x₀ ≤ m`. -/
theorem exists_le_and_isMax_of_strictMono_bddAbove
    {S : α → ℝ} (hS : StrictMono S)
    (hchain : ∀ u : ℕ → α, Monotone u → ∃ z : α, ∀ n : ℕ, u n ≤ z)
    {x₀ : α} (hbdd : BddAbove (S '' Set.Ici x₀)) :
    ∃ m : α, x₀ ≤ m ∧ IsMax m := by
  obtain ⟨m, hx₀m, hm⟩ :=
    exists_le_and_forall_le_eq_of_monotone_bddAbove hS.monotone hchain hbdd
  refine ⟨m, hx₀m, fun y hmy ↦ ?_⟩
  by_contra hnot
  have hlt : m < y := lt_of_le_not_ge hmy hnot
  exact (hS hlt).ne (hm y hmy)

/-- Global-range maximal-element corollary for strictly monotone `S : α → ℝ` on a partial
order `α`. -/
theorem exists_le_and_isMax_of_strictMono_bddAbove_range
    {S : α → ℝ} (hS : StrictMono S)
    (hchain : ∀ u : ℕ → α, Monotone u → ∃ z : α, ∀ n : ℕ, u n ≤ z)
    (hbdd : BddAbove (Set.range S)) (x₀ : α) :
    ∃ m : α, x₀ ≤ m ∧ IsMax m :=
  exists_le_and_isMax_of_strictMono_bddAbove hS hchain
    (hbdd.mono (image_subset_range S (Set.Ici x₀)))

/-- Maximal-element corollary for strictly antitone `S : α → ℝ` bounded below on `Set.Ici x₀` in a
partial order `α`. -/
theorem exists_le_and_isMax_of_strictAnti_bddBelow
    {S : α → ℝ} (hS : StrictAnti S)
    (hchain : ∀ u : ℕ → α, Monotone u → ∃ z : α, ∀ n : ℕ, u n ≤ z)
    {x₀ : α} (hbdd : BddBelow (S '' Set.Ici x₀)) :
    ∃ m : α, x₀ ≤ m ∧ IsMax m := by
  obtain ⟨m, hx₀m, hm⟩ :=
    exists_le_and_forall_le_eq_of_antitone_bddBelow hS.antitone hchain hbdd
  refine ⟨m, hx₀m, fun y hmy ↦ ?_⟩
  by_contra hnot
  have hlt : m < y := lt_of_le_not_ge hmy hnot
  exact (hS hlt).ne' (hm y hmy)

/-- Minimal-element corollary on partial orders: if `S : α → ℝ` is strictly monotone, every
antitone sequence in `α` has a lower bound, and `BddBelow (S '' Set.Iic x₀)`, then there exists a
minimal element `m` of `α` with `m ≤ x₀`. -/
theorem exists_le_and_isMin_of_strictMono_bddBelow_Iic
    {S : α → ℝ} (hS : StrictMono S)
    (hchain : ∀ u : ℕ → α, Antitone u → ∃ z : α, ∀ n : ℕ, z ≤ u n)
    {x₀ : α} (hbdd : BddBelow (S '' Set.Iic x₀)) :
    ∃ m : α, m ≤ x₀ ∧ IsMin m := by
  obtain ⟨m, hmx₀, hm⟩ :=
    exists_le_and_forall_le_eq_of_monotone_bddBelow_Iic hS.monotone hchain hbdd
  refine ⟨m, hmx₀, fun y hym ↦ ?_⟩
  by_contra hnot
  have hlt : y < m := lt_of_le_not_ge hym hnot
  exact (hS hlt).ne' (hm y hym)

end PartialOrder

/-! ### Positive Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Nontriviality of the closed ray `Set.Iic (1 : ℝ)`. -/
theorem nontrivial_Iic_one : Nontrivial (Set.Iic (1 : ℝ)) :=
  ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by simp⟩⟩

/-- Positive witness: `Set.Iic (1 : ℝ)` with `Subtype.val` satisfies all hypotheses of the
strict-monotone Brézis–Browder maximal-element corollary, yielding a maximal element above any
`x₀ : Set.Iic (1 : ℝ)`. -/
theorem exists_le_and_isMax_Iic_one (x₀ : Set.Iic (1 : ℝ)) :
    ∃ m : Set.Iic (1 : ℝ), x₀ ≤ m ∧ IsMax m := by
  refine exists_le_and_isMax_of_strictMono_bddAbove (S := Subtype.val)
    (fun _ _ h ↦ h) ?_ ?_
  · intro u _
    exact ⟨⟨1, le_rfl⟩, fun n ↦ (u n).2⟩
  · refine ⟨1, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact y.2

/-- On `(ℕ, ≤)` with `S := (Nat.cast : ℕ → ℝ)`, every monotone sequence along which `S ∘ u` is
bounded above admits an upper bound in `ℕ`. -/
theorem nat_cast_chain_bddAbove_bounded :
    ∀ u : ℕ → ℕ, Monotone u → BddAbove (Set.range ((Nat.cast : ℕ → ℝ) ∘ u)) →
      ∃ z : ℕ, ∀ n : ℕ, u n ≤ z := by
  intro u _ ⟨c, hc⟩
  obtain ⟨z, hz⟩ := exists_nat_ge c
  refine ⟨z, fun n ↦ ?_⟩
  have hle : (u n : ℝ) ≤ c := hc ⟨n, rfl⟩
  exact_mod_cast hle.trans hz

/-- On `(ℕ, ≤)` with `S := (Nat.cast : ℕ → ℝ)`, upper boundedness of `S '' Set.Ici x₀` fails for
every `x₀ : ℕ`. -/
theorem not_bddAbove_nat_cast_Ici (x₀ : ℕ) :
    ¬ BddAbove ((Nat.cast : ℕ → ℝ) '' Set.Ici x₀) := by
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := exists_nat_gt c
  have hle : ((x₀ + k : ℕ) : ℝ) ≤ c := hc ⟨x₀ + k, Nat.le_add_right x₀ k, rfl⟩
  have hlt : c < ((x₀ + k : ℕ) : ℝ) := hk.trans_le (by exact_mod_cast Nat.le_add_left k x₀)
  linarith

/-- Sharpness witness for dropping `BddAbove`: on `(ℕ, ≤)` with `S := (Nat.cast : ℕ → ℝ)`, the
Brézis–Browder conclusion fails at every starting point `x₀ : ℕ`. -/
theorem not_exists_le_and_forall_le_eq_nat_cast (x₀ : ℕ) :
    ¬ ∃ m : ℕ, x₀ ≤ m ∧ ∀ y : ℕ, m ≤ y → (m : ℝ) = (y : ℝ) := by
  rintro ⟨m, _, hm⟩
  have h := hm (m + 1) (Nat.le_succ m)
  norm_num at h

/-- Nontriviality of the half-open interval `Set.Ico (0 : ℝ) 1`. -/
theorem nontrivial_Ico_zero_one : Nontrivial (Set.Ico (0 : ℝ) 1) :=
  ⟨⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, by norm_num⟩⟩

/-- On `Set.Ico (0 : ℝ) 1`, `Subtype.val` is bounded above on every `Set.Ici x₀`. -/
theorem bddAbove_Ico_zero_one (x₀ : Set.Ico (0 : ℝ) 1) :
    BddAbove ((Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) '' Set.Ici x₀) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact y.2.2.le

/-- On `Set.Ico (0 : ℝ) 1`, the monotone sequence `u n = 1 - 1 / (n + 2)` admits no upper bound in
`Set.Ico (0 : ℝ) 1`, showing failure of the chain upper-bound hypothesis. -/
theorem not_chain_bdd_Ico_zero_one :
    ¬ ∀ u : ℕ → Set.Ico (0 : ℝ) 1, Monotone u → ∃ z : Set.Ico (0 : ℝ) 1, ∀ n : ℕ, u n ≤ z := by
  intro hchain
  let u : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 2), by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩⟩
  have hu_mono : Monotone u := by
    intro m n hmn
    change (1 - 1 / ((m : ℝ) + 2) : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)
    have hmn_real : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by
      gcongr
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le hm_pos hmn_real
    linarith
  obtain ⟨z, hz⟩ := hchain u hu_mono
  have hz_pos : 0 < 1 - z.1 := sub_pos.mpr z.2.2
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - z.1))
  have h2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn' : 1 / (1 - z.1) < (n : ℝ) + 2 := hn.trans (by linarith)
  have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 - z.1 := by
    rw [div_lt_iff₀ h2_pos]
    rw [div_lt_iff₀ hz_pos] at hn'
    linarith
  have hle : 1 - 1 / ((n : ℝ) + 2) ≤ z.1 := hz n
  linarith

/-- Sharpness witness for dropping `hchain`: on `Set.Ico (0 : ℝ) 1` with `S := Subtype.val`, the
Brézis–Browder stabilization conclusion fails at every `x₀`. -/
theorem not_exists_le_and_forall_le_eq_Ico_zero_one (x₀ : Set.Ico (0 : ℝ) 1) :
    ¬ ∃ m : Set.Ico (0 : ℝ) 1, x₀ ≤ m ∧
      ∀ y : Set.Ico (0 : ℝ) 1, m ≤ y → (m : ℝ) = (y : ℝ) := by
  rintro ⟨m, _, hm⟩
  let y : Set.Ico (0 : ℝ) 1 := ⟨(m.1 + 1) / 2, by
    have hm0 : 0 ≤ m.1 := m.2.1
    have hm1 : m.1 < 1 := m.2.2
    exact ⟨by linarith, by linarith⟩⟩
  have hmy : m ≤ y := by
    change m.1 ≤ (m.1 + 1) / 2
    linarith [m.2.2]
  have heq := hm y hmy
  change m.1 = (m.1 + 1) / 2 at heq
  linarith [m.2.2]

/-- Sharpness witness for dropping `hchain` in the maximal-element corollary: `Set.Ico (0 : ℝ) 1`
has no maximal element above any `x₀`. -/
theorem not_exists_le_and_isMax_Ico_zero_one (x₀ : Set.Ico (0 : ℝ) 1) :
    ¬ ∃ m : Set.Ico (0 : ℝ) 1, x₀ ≤ m ∧ IsMax m := by
  rintro ⟨m, _, hm⟩
  let y : Set.Ico (0 : ℝ) 1 := ⟨(m.1 + 1) / 2, ⟨by linarith [m.2.1], by linarith [m.2.2]⟩⟩
  have hmy : m ≤ y := by
    change m.1 ≤ (m.1 + 1) / 2
    linarith [m.2.2]
  have hym : y ≤ m := hm hmy
  change (m.1 + 1) / 2 ≤ m.1 at hym
  linarith [m.2.2]

/-- Sharpness witness for strict monotonicity in the maximal-element corollary: for the constant
monotone functional `fun _ ↦ (0 : ℝ)` on `Set.Iic (1 : ℝ)`, the element `0` stabilizes the
functional on its upper cone without being maximal. -/
theorem exists_le_and_forall_le_eq_not_isMax_const_Iic_one :
    ∃ m : Set.Iic (1 : ℝ),
      (⟨0, by norm_num⟩ : Set.Iic (1 : ℝ)) ≤ m ∧
      (∀ y : Set.Iic (1 : ℝ), m ≤ y →
        (fun _ : Set.Iic (1 : ℝ) ↦ (0 : ℝ)) m = (fun _ : Set.Iic (1 : ℝ) ↦ (0 : ℝ)) y) ∧
      ¬ IsMax m := by
  refine ⟨⟨0, by norm_num⟩, le_rfl, fun _ _ ↦ rfl, fun hmax ↦ ?_⟩
  have hle : (⟨1, le_rfl⟩ : Set.Iic (1 : ℝ)) ≤ ⟨0, by norm_num⟩ :=
    hmax (show (0 : ℝ) ≤ 1 by norm_num)
  change (1 : ℝ) ≤ 0 at hle
  linarith

end Witnesses

end Order
