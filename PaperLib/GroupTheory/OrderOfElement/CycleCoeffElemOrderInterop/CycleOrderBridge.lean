/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Permutation.BoxMovePolyaCycleInterop.PolyaWeightBridge
public import TauCeti.GroupTheory.Perm.Cycle.Coeff

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Cycle Coefficients, Monodromy, Partition-LCM Orders, and Torsion Coloring Weights

This module relates permutation cycle coefficients and monodromy (`Equiv.Perm.cycleCoeff`,
`Equiv.Perm.monodromy` from `TauCeti.GroupTheory.Perm.Cycle.Coeff`), cycle-type partitions and
element orders (`Equiv.Perm.lcm_parts_partition`, `Equiv.Perm.fullCycleType_eq_sum_subtypePerm`),
domain-action stabilizers (`MulAction.stabilizer Gᵈᵐᵃ φ`), and Pólya coloring weights
(`MulAction.coloringWeight`, `MulAction.smul_eq_self_iff_sameCycle` from
`PaperLib.Combinatorics.Permutation.BoxMovePolyaCycleInterop.PolyaWeightBridge`).

## Main results

* **Cycle coefficients, monodromy, and element orders**: `minimalPeriod_dvd_orderOf`,
  `minimalPeriod_dvd_lcm_parts_partition`, `orderOf_toPerm_dvd_orderOf`,
  `orderOf_toPerm_eq_orderOf_of_faithfulSMul`, `lcm_parts_partition_toPerm_dvd_orderOf`,
  `lcm_parts_partition_toPerm_eq_orderOf_of_faithfulSMul`, `minimalPeriod_toPerm_dvd_orderOf`,
  `orderOf_toPerm_dvd_card`, `lcm_parts_partition_toPerm_dvd_card`, `cycleCoeff_add`,
  `cycleCoeff_minimalPeriod_add`, `cycleCoeff_add_minimalPeriod`, `cycleCoeff_mul_minimalPeriod`,
  `cycleCoeff_eq_monodromy_pow_mul_mod`, `cycleCoeff_eq_monodromy_pow_of_minimalPeriod_dvd`,
  `cycleCoeff_monodromy_orderOf_dvd`, `cycleCoeff_orderOf_eq_monodromy_pow`,
  `cycleCoeff_lcm_parts_partition`, `cycleCoeff_eq_one_of_monodromy_eq_one`,
  `cycleCoeff_orderOf_eq_one_of_monodromy_eq_one`, `prod_cycleCoeff_eq_prod_pow`,
  `prod_cycleCoeff_coloringWeight_eq_pow`.
* **Fixed colorings, stabilizers, and fiber cycle types**: `cycleCoeff_eq_pow_of_smul_eq_self`,
  `monodromy_eq_pow_of_smul_eq_self`, `prod_monodromy_sameCycleQuotient_eq_coloringWeight`,
  `coloringWeight_eq_prod_sameCycleQuotient_of_smul_eq_self`, `orderOf_domMulAct_eq`,
  `mem_stabilizer_domMulAct_iff_sameCycle`, `apply_toPerm_eq_of_mem_stabilizer`,
  `pow_mem_stabilizer_domMulAct_iff`, `pow_orderOf_toPerm_mem_stabilizer`,
  `pow_lcm_parts_partition_mem_stabilizer`, `pow_orderOf_group_mem_stabilizer`,
  `stabilizer_domMulAct_eq_bot_of_injective`, `orderOf_stabilizer_lcm_dvd`,
  `card_stabilizer_domMulAct_perm_eq`, `fullCycleType_eq_sum_subtypePerm_of_mem_stabilizer`,
  `orderOf_toPerm_eq_lcm_subtypePerm_of_mem_stabilizer`.
* **Torsion coloring weights and monodromy triviality**:
  `coloringWeight_pow_eq_one_of_forall_pow_eq_one`, `coloringWeight_pow_orderOf_eq_one_simp`,
  `coloringWeight_apply_pow_orderOf_eq_one`, `coloringWeight_pow_orderOf_group_eq_one`,
  `coloringWeight_pow_card_eq_one`, `coloringWeight_pow_lcm_parts_partition_eq_one`,
  `coloringWeight_eq_one_of_monodromy_eq_one`,
  `coloringWeight_eq_one_of_smul_eq_self_of_pow_minimalPeriod`.
* **Identity cycle entropy**: `cycleEntropy_perm_one_pos`.

## References

* G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische Verbindungen*,
  Acta Math. 68 (1937), 145–254, DOI: 10.1007/bf02546665.
* H. Wielandt, *Finite Permutation Groups*, Academic Press (1964), ISBN: 978-0-12-749650-4.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, Springer (2001), DOI: 10.1007/978-1-4757-6804-6.
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

open Combinatorics.PartitionBoxPolyaInterop Finset MulAction

/-! ### 1. Cycle coefficients, monodromy, minimal periods, and partition-lcm orders -/

section CycleCoefficientsAndOrders

/-- The minimal period of any point under a permutation divides the order of the permutation. -/
theorem minimalPeriod_dvd_orderOf {α : Type*} (π : Equiv.Perm α) (x : α) :
    Function.minimalPeriod π x ∣ orderOf π := by
  refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
  change (π ^ orderOf π) x = x
  rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

/-- The minimal period of any point under a permutation divides the least common multiple of the
parts of its cycle partition. -/
theorem minimalPeriod_dvd_lcm_parts_partition {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) :
    Function.minimalPeriod π x ∣ π.partition.parts.lcm := by
  rw [Equiv.Perm.lcm_parts_partition]
  exact minimalPeriod_dvd_orderOf π x

/-- For a group action of `G` on `α`, the order of `toPerm g` divides the order of `g`. -/
theorem orderOf_toPerm_dvd_orderOf {G α : Type*} [Group G] [MulAction G α] (g : G) :
    orderOf (toPerm g : Equiv.Perm α) ∣ orderOf g :=
  orderOf_map_dvd (toPermHom G α) g

/-- For a faithful group action of `G` on `α`, `orderOf (toPerm g)` equals `orderOf g`. -/
theorem orderOf_toPerm_eq_orderOf_of_faithfulSMul {G α : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] (g : G) :
    orderOf (toPerm g : Equiv.Perm α) = orderOf g := by
  refine orderOf_injective (toPermHom G α) (fun g₁ g₂ h ↦ ?_) g
  refine FaithfulSMul.eq_of_smul_eq_smul (α := α) fun a ↦ ?_
  exact Equiv.Perm.congr_fun h a

/-- The least common multiple of the cycle-partition parts of `toPerm g` divides `orderOf g`. -/
theorem lcm_parts_partition_toPerm_dvd_orderOf {G α : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] (g : G) :
    (toPerm g : Equiv.Perm α).partition.parts.lcm ∣ orderOf g := by
  rw [Equiv.Perm.lcm_parts_partition]
  exact orderOf_toPerm_dvd_orderOf g

/-- For a faithful action on a finite type, the least common multiple of the cycle-partition parts
of `toPerm g` equals `orderOf g`. -/
theorem lcm_parts_partition_toPerm_eq_orderOf_of_faithfulSMul {G α : Type*} [Group G]
    [MulAction G α] [Fintype α] [DecidableEq α] [FaithfulSMul G α] (g : G) :
    (toPerm g : Equiv.Perm α).partition.parts.lcm = orderOf g := by
  rw [Equiv.Perm.lcm_parts_partition]
  exact orderOf_toPerm_eq_orderOf_of_faithfulSMul g

/-- The minimal period of any point under `toPerm g` divides `orderOf g`. -/
theorem minimalPeriod_toPerm_dvd_orderOf {G α : Type*} [Group G] [MulAction G α]
    (g : G) (x : α) :
    Function.minimalPeriod (toPerm g : Equiv.Perm α) x ∣ orderOf g :=
  (minimalPeriod_dvd_orderOf (toPerm g : Equiv.Perm α) x).trans (orderOf_toPerm_dvd_orderOf g)

/-- For a finite group `G`, the order of `toPerm g : Equiv.Perm α` divides `Fintype.card G`. -/
theorem orderOf_toPerm_dvd_card {G α : Type*} [Group G] [MulAction G α] [Fintype G] (g : G) :
    orderOf (toPerm g : Equiv.Perm α) ∣ Fintype.card G :=
  (orderOf_toPerm_dvd_orderOf g).trans
    ((Monoid.order_dvd_exponent g).trans Group.exponent_dvd_card)

/-- For a finite group `G` acting on a finite type `α`, the cycle-partition lcm of `toPerm g`
divides `Fintype.card G`. -/
theorem lcm_parts_partition_toPerm_dvd_card {G α : Type*} [Group G] [MulAction G α] [Fintype G]
    [Fintype α] [DecidableEq α] (g : G) :
    (toPerm g : Equiv.Perm α).partition.parts.lcm ∣ Fintype.card G := by
  rw [Equiv.Perm.lcm_parts_partition]
  exact orderOf_toPerm_dvd_card g

/-- Additivity law for permutation cycle coefficients along shifted iterates. -/
theorem cycleCoeff_add {α M : Type*} [CommMonoid M] (π : Equiv.Perm α) (s : α → M) (x : α)
    (a b : ℕ) :
    π.cycleCoeff s x (a + b) = π.cycleCoeff s x a * π.cycleCoeff s ((π ^ a) x) b := by
  simp only [Equiv.Perm.cycleCoeff_def, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.add_comm a k, pow_add, Equiv.Perm.mul_apply]

/-- Prepending one full cycle period multiplies the cycle coefficient on the left by the
monodromy of `x`. -/
theorem cycleCoeff_minimalPeriod_add {α M : Type*} [CommMonoid M] (π : Equiv.Perm α) (s : α → M)
    (x : α) (r : ℕ) :
    π.cycleCoeff s x (Function.minimalPeriod π x + r) =
      π.monodromy s x * π.cycleCoeff s x r := by
  rw [cycleCoeff_add, Equiv.Perm.monodromy_def]
  have hfix : (π ^ Function.minimalPeriod π x) x = x := by
    simpa only [Equiv.Perm.coe_pow] using Function.iterate_minimalPeriod (f := π) (x := x)
  rw [hfix]

/-- Appending one full cycle period multiplies the cycle coefficient on the right by the monodromy
of `x`. -/
theorem cycleCoeff_add_minimalPeriod {α M : Type*} [CommMonoid M] (π : Equiv.Perm α) (s : α → M)
    (x : α) (r : ℕ) :
    π.cycleCoeff s x (r + Function.minimalPeriod π x) =
      π.cycleCoeff s x r * π.monodromy s x := by
  rw [Nat.add_comm, cycleCoeff_minimalPeriod_add, mul_comm]

/-- A cycle coefficient at `q * Function.minimalPeriod π x` equals `π.monodromy s x ^ q`. -/
theorem cycleCoeff_mul_minimalPeriod {α M : Type*} [CommMonoid M] (π : Equiv.Perm α) (s : α → M)
    (x : α) (q : ℕ) :
    π.cycleCoeff s x (q * Function.minimalPeriod π x) = π.monodromy s x ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, cycleCoeff_add_minimalPeriod, ih, pow_succ]

/-- Euclidean-division decomposition of a cycle coefficient by the minimal period of `x`. -/
theorem cycleCoeff_eq_monodromy_pow_mul_mod {α M : Type*} [CommMonoid M] (π : Equiv.Perm α)
    (s : α → M) (x : α) (r : ℕ) :
    π.cycleCoeff s x r =
      π.monodromy s x ^ (r / Function.minimalPeriod π x) *
        π.cycleCoeff s x (r % Function.minimalPeriod π x) := by
  conv_lhs => rw [← Nat.div_add_mod r (Function.minimalPeriod π x), Nat.mul_comm]
  rw [cycleCoeff_add, cycleCoeff_mul_minimalPeriod]
  have hfix : (π ^ (r / Function.minimalPeriod π x * Function.minimalPeriod π x)) x = x := by
    have hp : (π ^ Function.minimalPeriod π x) x = x := by
      simpa only [Equiv.Perm.coe_pow] using Function.iterate_minimalPeriod (f := π) (x := x)
    rw [Nat.mul_comm, pow_mul]
    exact Function.IsFixedPt.perm_pow hp (r / Function.minimalPeriod π x)
  rw [hfix]

/-- Whenever `Function.minimalPeriod π x ∣ k`, the cycle coefficient at step `k` is the
`(k / Function.minimalPeriod π x)`-th power of the monodromy. -/
theorem cycleCoeff_eq_monodromy_pow_of_minimalPeriod_dvd {α M : Type*} [CommMonoid M]
    (π : Equiv.Perm α) (s : α → M) (x : α) {k : ℕ}
    (hk : Function.minimalPeriod π x ∣ k) :
    π.cycleCoeff s x k = π.monodromy s x ^ (k / Function.minimalPeriod π x) := by
  rw [cycleCoeff_eq_monodromy_pow_mul_mod, Nat.mod_eq_zero_of_dvd hk,
    Equiv.Perm.cycleCoeff_zero, mul_one]

/-- Whenever `orderOf π ∣ k`, the cycle coefficient at step `k` equals
`π.monodromy s x ^ (k / Function.minimalPeriod π x)`. -/
theorem cycleCoeff_monodromy_orderOf_dvd {α M : Type*} [CommMonoid M]
    (π : Equiv.Perm α) (s : α → M) (x : α) {k : ℕ} (hk : orderOf π ∣ k) :
    π.cycleCoeff s x k = π.monodromy s x ^ (k / Function.minimalPeriod π x) :=
  cycleCoeff_eq_monodromy_pow_of_minimalPeriod_dvd π s x
    ((minimalPeriod_dvd_orderOf π x).trans hk)

/-- At `k = orderOf π`, the cycle coefficient equals
`π.monodromy s x ^ (orderOf π / Function.minimalPeriod π x)`. -/
theorem cycleCoeff_orderOf_eq_monodromy_pow {α M : Type*} [CommMonoid M]
    (π : Equiv.Perm α) (s : α → M) (x : α) :
    π.cycleCoeff s x (orderOf π) =
      π.monodromy s x ^ (orderOf π / Function.minimalPeriod π x) :=
  cycleCoeff_eq_monodromy_pow_of_minimalPeriod_dvd π s x (minimalPeriod_dvd_orderOf π x)

/-- At `k = π.partition.parts.lcm`, the cycle coefficient equals
`π.monodromy s x ^ (π.partition.parts.lcm / Function.minimalPeriod π x)`. -/
theorem cycleCoeff_lcm_parts_partition {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (π : Equiv.Perm α) (s : α → M) (x : α) :
    π.cycleCoeff s x π.partition.parts.lcm =
      π.monodromy s x ^ (π.partition.parts.lcm / Function.minimalPeriod π x) := by
  rw [Equiv.Perm.lcm_parts_partition]
  exact cycleCoeff_orderOf_eq_monodromy_pow π s x

/-- If the monodromy at `x` is `1`, then every cycle coefficient at a multiple of
`Function.minimalPeriod π x` is `1`. -/
theorem cycleCoeff_eq_one_of_monodromy_eq_one {α M : Type*} [CommMonoid M] (π : Equiv.Perm α)
    (s : α → M) (x : α) {k : ℕ} (hk : Function.minimalPeriod π x ∣ k)
    (hm : π.monodromy s x = 1) :
    π.cycleCoeff s x k = 1 := by
  rw [cycleCoeff_eq_monodromy_pow_of_minimalPeriod_dvd π s x hk, hm, one_pow]

/-- If the monodromy at `x` is `1`, then the cycle coefficient at `orderOf π` is `1`. -/
theorem cycleCoeff_orderOf_eq_one_of_monodromy_eq_one {α M : Type*} [CommMonoid M]
    (π : Equiv.Perm α) (s : α → M) (x : α) (hm : π.monodromy s x = 1) :
    π.cycleCoeff s x (orderOf π) = 1 :=
  cycleCoeff_eq_one_of_monodromy_eq_one π s x (minimalPeriod_dvd_orderOf π x) hm

/-- The product of `r`-th cycle coefficients over all points of `α` equals `(∏ x, s x) ^ r`. -/
theorem prod_cycleCoeff_eq_prod_pow {α M : Type*} [Fintype α] [CommMonoid M] (π : Equiv.Perm α)
    (s : α → M) (r : ℕ) :
    ∏ x : α, π.cycleCoeff s x r = (∏ x : α, s x) ^ r := by
  calc
    ∏ x : α, π.cycleCoeff s x r
        = ∏ x : α, ∏ k ∈ Finset.range r, s ((π ^ k) x) := by
          simp_rw [Equiv.Perm.cycleCoeff_def]
    _ = ∏ k ∈ Finset.range r, ∏ x : α, s ((π ^ k) x) := Finset.prod_comm
    _ = ∏ _k ∈ Finset.range r, ∏ x : α, s x :=
        Finset.prod_congr rfl fun k _ ↦ Fintype.prod_equiv (π ^ k) _ _ fun _ ↦ rfl
    _ = (∏ x : α, s x) ^ r := by simp

/-- The product of `r`-th cycle coefficients of `w ∘ φ` under `toPerm g` equals
`MulAction.coloringWeight w φ ^ r`. -/
theorem prod_cycleCoeff_coloringWeight_eq_pow {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [CommMonoid S] (g : G) (w : C → S) (φ : α → C) (r : ℕ) :
    ∏ x : α, (toPerm g : Equiv.Perm α).cycleCoeff (w ∘ φ) x r =
      (MulAction.coloringWeight w φ) ^ r := by
  rw [prod_cycleCoeff_eq_prod_pow, MulAction.coloringWeight_apply]
  rfl

end CycleCoefficientsAndOrders

/-! ### 2. Fixed colorings, monodromy, coloring weights, and stabilizers -/

section FixedColoringsAndStabilizers

/-- For a coloring `φ` fixed by `DomMulAct.mk g`, the `r`-th cycle coefficient at `x` simplifies
to `w (φ x) ^ r`. -/
theorem cycleCoeff_eq_pow_of_smul_eq_self {G α C S : Type*} [Group G] [MulAction G α]
    [CommMonoid S] {g : G} {w : C → S} {φ : α → C} (hφ : DomMulAct.mk g • φ = φ)
    (x : α) (r : ℕ) :
    (toPerm g : Equiv.Perm α).cycleCoeff (w ∘ φ) x r = w (φ x) ^ r := by
  have hsc := (MulAction.smul_eq_self_iff_sameCycle g φ).mp hφ
  rw [Equiv.Perm.cycleCoeff_def]
  have hcongr :
      ∏ k ∈ Finset.range r, (w ∘ φ) (((toPerm g : Equiv.Perm α) ^ k) x) =
        ∏ _k ∈ Finset.range r, w (φ x) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hsame : (toPerm g : Equiv.Perm α).SameCycle (((toPerm g : Equiv.Perm α) ^ k) x) x :=
      Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl _ x)
    simp only [Function.comp_apply, hsc _ x hsame]
  rw [hcongr, Finset.prod_const, Finset.card_range]

/-- For a coloring `φ` fixed by `DomMulAct.mk g`, the monodromy at `x` equals
`w (φ x) ^ Function.minimalPeriod (toPerm g : Equiv.Perm α) x`. -/
theorem monodromy_eq_pow_of_smul_eq_self {G α C S : Type*} [Group G] [MulAction G α]
    [CommMonoid S] {g : G} {w : C → S} {φ : α → C} (hφ : DomMulAct.mk g • φ = φ) (x : α) :
    (toPerm g : Equiv.Perm α).monodromy (w ∘ φ) x =
      w (φ x) ^ Function.minimalPeriod (toPerm g : Equiv.Perm α) x := by
  rw [Equiv.Perm.monodromy_def]
  exact cycleCoeff_eq_pow_of_smul_eq_self hφ x _

/-- The product of cycle monodromies over the `SameCycle` quotient equals the Pólya coloring
weight `MulAction.coloringWeight w φ` for every coloring `φ`. -/
theorem prod_monodromy_sameCycleQuotient_eq_coloringWeight {G α C S : Type*} [Group G]
    [MulAction G α] [Fintype α] [CommMonoid S] (g : G) (w : C → S) (φ : α → C)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)))] :
    ∏ q : Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)),
        (toPerm g : Equiv.Perm α).monodromy (w ∘ φ) q.out =
      MulAction.coloringWeight w φ := by
  simp_rw [Equiv.Perm.monodromy_def, Equiv.Perm.cycleCoeff_def]
  rw [Equiv.Perm.prod_quotient_sameCycle_prod_range (σ := (toPerm g : Equiv.Perm α)) (w ∘ φ),
    MulAction.coloringWeight_apply]
  rfl

/-- For a coloring `φ` fixed by `DomMulAct.mk g`, `MulAction.coloringWeight w φ` factors over the
cycle quotient as `∏ q, w (φ q.out) ^ minimalPeriod (toPerm g) q.out`. -/
theorem coloringWeight_eq_prod_sameCycleQuotient_of_smul_eq_self {G α C S : Type*} [Group G]
    [MulAction G α] [Fintype α] [CommMonoid S] {g : G} (w : C → S) {φ : α → C}
    (hφ : DomMulAct.mk g • φ = φ)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)))] :
    MulAction.coloringWeight w φ =
      ∏ q : Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)),
        w (φ q.out) ^ Function.minimalPeriod (toPerm g : Equiv.Perm α) q.out := by
  rw [← prod_monodromy_sameCycleQuotient_eq_coloringWeight g w φ]
  exact Finset.prod_congr rfl fun q _ ↦ monodromy_eq_pow_of_smul_eq_self hφ q.out

/-- Passing to `DomMulAct` preserves element order. -/
theorem orderOf_domMulAct_eq {G : Type*} [Monoid G] (g : G) :
    orderOf (DomMulAct.mk g : Gᵈᵐᵃ) = orderOf g := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  rw [← DomMulAct.mk_pow, ← DomMulAct.mk_one, DomMulAct.mk.apply_eq_iff_eq]

/-- Membership in the `Gᵈᵐᵃ`-stabilizer of `φ` is equivalent to constancy of `φ` on every cycle
of `toPerm g`. -/
theorem mem_stabilizer_domMulAct_iff_sameCycle {G α C : Type*} [Group G] [MulAction G α]
    (g : G) (φ : α → C) :
    DomMulAct.mk g ∈ MulAction.stabilizer Gᵈᵐᵃ φ ↔
      ∀ x y : α, (toPerm g : Equiv.Perm α).SameCycle x y → φ x = φ y := by
  rw [MulAction.mem_stabilizer_iff, MulAction.smul_eq_self_iff_sameCycle]

/-- A stabilizing group element preserves the coloring `φ` under `toPerm g`. -/
theorem apply_toPerm_eq_of_mem_stabilizer {G α C : Type*} [Group G] [MulAction G α] {g : G}
    {φ : α → C} (hg : DomMulAct.mk g ∈ MulAction.stabilizer Gᵈᵐᵃ φ) (x : α) :
    φ ((toPerm g : Equiv.Perm α) x) = φ x := by
  have hx := congrFun (MulAction.mem_stabilizer_iff.mp hg) x
  simpa only [DomMulAct.smul_apply, DomMulAct.mk.symm_apply_apply, ← toPerm_apply] using hx

/-- A power `(DomMulAct.mk g) ^ k` stabilizes `φ` if and only if `(toPerm g) ^ k` preserves `φ`
pointwise. -/
theorem pow_mem_stabilizer_domMulAct_iff {G α C : Type*} [Group G] [MulAction G α] (g : G)
    (φ : α → C) (k : ℕ) :
    (DomMulAct.mk g) ^ k ∈ MulAction.stabilizer Gᵈᵐᵃ φ ↔
      ∀ x : α, φ (((toPerm g : Equiv.Perm α) ^ k) x) = φ x := by
  rw [MulAction.mem_stabilizer_iff, ← DomMulAct.mk_pow]
  have hpow : (toPerm (g ^ k) : Equiv.Perm α) = (toPerm g : Equiv.Perm α) ^ k := by
    rw [← coe_toPermHom, map_pow, coe_toPermHom]
  constructor
  · intro h x
    have hx := congrFun h x
    simpa only [DomMulAct.smul_apply, DomMulAct.mk.symm_apply_apply,
      ← toPerm_apply, hpow] using hx
  · intro h
    funext x
    simpa only [DomMulAct.smul_apply, DomMulAct.mk.symm_apply_apply,
      ← toPerm_apply, hpow] using h x

/-- Raising `DomMulAct.mk g` to the order of `toPerm g` always stabilizes every coloring `φ`. -/
theorem pow_orderOf_toPerm_mem_stabilizer {G α C : Type*} [Group G] [MulAction G α] (g : G)
    (φ : α → C) :
    (DomMulAct.mk g) ^ orderOf (toPerm g : Equiv.Perm α) ∈ MulAction.stabilizer Gᵈᵐᵃ φ := by
  rw [pow_mem_stabilizer_domMulAct_iff]
  intro x
  rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

/-- Raising `DomMulAct.mk g` to `(toPerm g).partition.parts.lcm` stabilizes every coloring `φ`. -/
theorem pow_lcm_parts_partition_mem_stabilizer {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] (g : G) (φ : α → C) :
    (DomMulAct.mk g) ^ (toPerm g : Equiv.Perm α).partition.parts.lcm ∈
      MulAction.stabilizer Gᵈᵐᵃ φ := by
  rw [Equiv.Perm.lcm_parts_partition]
  exact pow_orderOf_toPerm_mem_stabilizer g φ

/-- Raising `DomMulAct.mk g` to `orderOf g` stabilizes every coloring `φ`. -/
theorem pow_orderOf_group_mem_stabilizer {G α C : Type*} [Group G] [MulAction G α] (g : G)
    (φ : α → C) :
    (DomMulAct.mk g) ^ orderOf g ∈ MulAction.stabilizer Gᵈᵐᵃ φ := by
  rw [pow_mem_stabilizer_domMulAct_iff]
  intro x
  have hpow :
      ((toPerm g : Equiv.Perm α) ^ orderOf g) x = (toPerm (g ^ orderOf g) : Equiv.Perm α) x := by
    rw [← coe_toPermHom, ← map_pow, coe_toPermHom]
  rw [hpow, pow_orderOf_eq_one, toPerm_one, Equiv.Perm.coe_one, id_eq]

/-- When `G` acts faithfully on `α` and `φ : α → C` is injective, the domain-action stabilizer of
`φ` is trivial. -/
theorem stabilizer_domMulAct_eq_bot_of_injective {G α C : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] {φ : α → C} (hφ : Function.Injective φ) :
    MulAction.stabilizer Gᵈᵐᵃ φ = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Subgroup.mem_bot]
  have hsmul : c • φ = φ := MulAction.mem_stabilizer_iff.mp hc
  have hfix : DomMulAct.mk.symm c = 1 := by
    refine FaithfulSMul.eq_of_smul_eq_smul (α := α) fun x ↦ ?_
    have hx : (c • φ) x = φ x := congrFun hsmul x
    rw [DomMulAct.smul_apply] at hx
    simpa only [one_smul] using hφ hx
  simpa using congrArg DomMulAct.mk hfix

/-- For any element `s` of the stabilizer of `φ`, the partition-lcm order of its induced
permutation divides `orderOf s`. -/
theorem orderOf_stabilizer_lcm_dvd {G α C : Type*} [Group G] [MulAction G α] [Fintype α]
    [DecidableEq α] {φ : α → C} (s : MulAction.stabilizer Gᵈᵐᵃ φ) :
    (toPerm (DomMulAct.mk.symm (s : Gᵈᵐᵃ)) : Equiv.Perm α).partition.parts.lcm ∣ orderOf s := by
  rw [Equiv.Perm.lcm_parts_partition]
  refine (orderOf_toPerm_dvd_orderOf (DomMulAct.mk.symm (s : Gᵈᵐᵃ) : G)).trans ?_
  have hord :
      orderOf (DomMulAct.mk.symm (s : Gᵈᵐᵃ) : G) = orderOf (s : Gᵈᵐᵃ) := by
    have hs := orderOf_domMulAct_eq (DomMulAct.mk.symm (s : Gᵈᵐᵃ) : G)
    simpa only [DomMulAct.mk.apply_symm_apply] using hs.symm
  rw [hord, Subgroup.orderOf_coe]

/-- For the full symmetric group action on `α`, the stabilizer of a coloring `φ : α → C` has
cardinality equal to the product of the factorials of the color-fiber cardinalities. -/
theorem card_stabilizer_domMulAct_perm_eq {α C : Type*} [Fintype α] [Fintype C] [DecidableEq C]
    (φ : α → C) [Fintype (MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ φ)] :
    Fintype.card (MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ φ) =
      ∏ c : C, Nat.factorial (Fintype.card {x : α // φ x = c}) := by
  classical
  let _ : Fintype (MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ φ)ᵐᵒᵖ :=
    Fintype.ofEquiv _ MulOpposite.opEquiv
  let _ : Fintype (∀ c : C, Equiv.Perm {x : α // φ x = c}) := inferInstance
  have hcard1 :
      Fintype.card (MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ φ) =
        Fintype.card (MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ φ)ᵐᵒᵖ :=
    Fintype.card_congr MulOpposite.opEquiv
  have hcard2 :
      Fintype.card (MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ φ)ᵐᵒᵖ =
        Fintype.card (∀ c : C, Equiv.Perm {x : α // φ x = c}) :=
    Fintype.card_congr (DomMulAct.stabilizerMulEquiv φ).toEquiv
  rw [hcard1, hcard2, Fintype.card_pi]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  convert Fintype.card_perm

/-- When `DomMulAct.mk g` stabilizes `φ : α → C`, the full cycle type of `toPerm g` decomposes
as the sum of full cycle types on the color fibers `{x : α // φ x = c}`. -/
theorem fullCycleType_eq_sum_subtypePerm_of_mem_stabilizer {G α C : Type*} [Group G]
    [MulAction G α] [Fintype α] [DecidableEq α] [Fintype C] [DecidableEq C] {g : G}
    {φ : α → C} (hg : DomMulAct.mk g ∈ MulAction.stabilizer Gᵈᵐᵃ φ) :
    (toPerm g : Equiv.Perm α).fullCycleType =
      ∑ c : C, ((toPerm g : Equiv.Perm α).subtypePerm (p := fun x ↦ φ x = c)
        fun x ↦ by rw [apply_toPerm_eq_of_mem_stabilizer hg x]).fullCycleType := by
  convert Equiv.Perm.fullCycleType_eq_sum_subtypePerm (toPerm g : Equiv.Perm α) φ
    (apply_toPerm_eq_of_mem_stabilizer hg)

private theorem multiset_sum_lcm_eq_finset_lcm {ι : Type*} (s : Finset ι)
    (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).lcm = s.lcm fun i ↦ (f i).lcm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.lcm_add, lcm_eq_nat_lcm, Finset.lcm_insert, ih]
    rfl

/-- When `DomMulAct.mk g` stabilizes `φ : α → C`, the order of `toPerm g` equals the least
common multiple of the orders of its restrictions to the color fibers `{x : α // φ x = c}`. -/
theorem orderOf_toPerm_eq_lcm_subtypePerm_of_mem_stabilizer {G α C : Type*} [Group G]
    [MulAction G α] [Finite α] [Fintype C] {g : G} {φ : α → C}
    (hg : DomMulAct.mk g ∈ MulAction.stabilizer Gᵈᵐᵃ φ) :
    orderOf (toPerm g : Equiv.Perm α) =
      Finset.univ.lcm fun c : C ↦
        orderOf ((toPerm g : Equiv.Perm α).subtypePerm (p := fun x ↦ φ x = c)
          fun x ↦ by rw [apply_toPerm_eq_of_mem_stabilizer hg x]) := by
  classical
  let _ := Fintype.ofFinite α
  have hlcm := congrArg Multiset.lcm (fullCycleType_eq_sum_subtypePerm_of_mem_stabilizer hg)
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.lcm_parts_partition,
    multiset_sum_lcm_eq_finset_lcm] at hlcm
  refine hlcm.trans (Finset.lcm_congr rfl fun c _ ↦ ?_)
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.lcm_parts_partition]

end FixedColoringsAndStabilizers

/-! ### 3. Torsion coloring-weight `@[simp]` and monodromy-triviality API -/

section TorsionColoringWeight

/-- If every color weight satisfies `w c ^ k = 1`, then `(MulAction.coloringWeight w) ^ k = 1`
as a function `(α → C) → S`. -/
theorem coloringWeight_pow_eq_one_of_forall_pow_eq_one {α C S : Type*} [Fintype α]
    [CommMonoid S] (k : ℕ) (w : C → S) (hw : ∀ c : C, w c ^ k = 1) :
    (MulAction.coloringWeight w : (α → C) → S) ^ k = 1 := by
  ext φ
  simp only [Pi.pow_apply, Pi.one_apply, MulAction.coloringWeight_apply]
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun x _ ↦ hw (φ x)

/-- When all color weights are `orderOf (toPerm g)`-th roots of unity in `S`, raising the unapplied
coloring-weight function `MulAction.coloringWeight w` to `orderOf (toPerm g)` gives `1`. -/
@[simp]
theorem coloringWeight_pow_orderOf_eq_one_simp {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [CommMonoid S] (g : G) (w : C → S)
    (hw : ∀ c : C, w c ^ orderOf (toPerm g : Equiv.Perm α) = 1) :
    (MulAction.coloringWeight w : (α → C) → S) ^ orderOf (toPerm g : Equiv.Perm α) = 1 :=
  coloringWeight_pow_eq_one_of_forall_pow_eq_one (orderOf (toPerm g : Equiv.Perm α)) w hw

/-- Pointwise evaluation of `coloringWeight_pow_orderOf_eq_one_simp` at any coloring `φ`. -/
theorem coloringWeight_apply_pow_orderOf_eq_one {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [CommMonoid S] (g : G) (w : C → S)
    (hw : ∀ c : C, w c ^ orderOf (toPerm g : Equiv.Perm α) = 1) (φ : α → C) :
    MulAction.coloringWeight w φ ^ orderOf (toPerm g : Equiv.Perm α) = 1 :=
  congr_fun (coloringWeight_pow_orderOf_eq_one_simp g w hw) φ

/-- If every color weight satisfies `w c ^ orderOf (toPerm g) = 1`, then
`(MulAction.coloringWeight w) ^ orderOf g = 1`. -/
theorem coloringWeight_pow_orderOf_group_eq_one {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [CommMonoid S] (g : G) (w : C → S)
    (hw : ∀ c : C, w c ^ orderOf (toPerm g : Equiv.Perm α) = 1) :
    (MulAction.coloringWeight w : (α → C) → S) ^ orderOf g = 1 := by
  obtain ⟨m, hm⟩ := orderOf_toPerm_dvd_orderOf (α := α) g
  rw [hm, pow_mul, coloringWeight_pow_orderOf_eq_one_simp g w hw, one_pow]

/-- If `G` is finite and every color weight satisfies `w c ^ orderOf (toPerm g) = 1`, then
`(MulAction.coloringWeight w) ^ Fintype.card G = 1`. -/
theorem coloringWeight_pow_card_eq_one {G α C S : Type*} [Group G] [MulAction G α] [Fintype G]
    [Fintype α] [CommMonoid S] (g : G) (w : C → S)
    (hw : ∀ c : C, w c ^ orderOf (toPerm g : Equiv.Perm α) = 1) :
    (MulAction.coloringWeight w : (α → C) → S) ^ Fintype.card G = 1 := by
  obtain ⟨m, hm⟩ := orderOf_toPerm_dvd_card (α := α) g
  rw [hm, pow_mul, coloringWeight_pow_orderOf_eq_one_simp g w hw, one_pow]

/-- If every color weight has order dividing `(toPerm g).partition.parts.lcm`, then
`(MulAction.coloringWeight w) ^ (toPerm g).partition.parts.lcm = 1`. -/
theorem coloringWeight_pow_lcm_parts_partition_eq_one {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [CommMonoid S] (g : G) (w : C → S)
    (hw : ∀ c : C, w c ^ (toPerm g : Equiv.Perm α).partition.parts.lcm = 1) :
    (MulAction.coloringWeight w : (α → C) → S) ^
        (toPerm g : Equiv.Perm α).partition.parts.lcm = 1 := by
  rw [Equiv.Perm.lcm_parts_partition] at hw ⊢
  exact coloringWeight_pow_orderOf_eq_one_simp g w hw

/-- If every cycle monodromy of `w ∘ φ` under `toPerm g` equals `1`, then
`MulAction.coloringWeight w φ = 1`. -/
theorem coloringWeight_eq_one_of_monodromy_eq_one {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [CommMonoid S] (g : G) (w : C → S) (φ : α → C)
    (hm : ∀ x : α, (toPerm g : Equiv.Perm α).monodromy (w ∘ φ) x = 1) :
    MulAction.coloringWeight w φ = 1 := by
  classical
  let _ := Fintype.ofFinite
    (Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)))
  rw [← prod_monodromy_sameCycleQuotient_eq_coloringWeight g w φ]
  exact Finset.prod_eq_one fun q _ ↦ hm q.out

/-- For a coloring `φ` fixed by `DomMulAct.mk g` whose color weights satisfy
`w (φ x) ^ minimalPeriod (toPerm g) x = 1` on every cycle, the coloring weight is `1`. -/
theorem coloringWeight_eq_one_of_smul_eq_self_of_pow_minimalPeriod {G α C S : Type*} [Group G]
    [MulAction G α] [Fintype α] [CommMonoid S] {g : G} {w : C → S} {φ : α → C}
    (hφ : DomMulAct.mk g • φ = φ)
    (hw : ∀ x : α, w (φ x) ^ Function.minimalPeriod (toPerm g : Equiv.Perm α) x = 1) :
    MulAction.coloringWeight w φ = 1 := by
  refine coloringWeight_eq_one_of_monodromy_eq_one g w φ fun x ↦ ?_
  rw [monodromy_eq_pow_of_smul_eq_self hφ x, hw x]

end TorsionColoringWeight

/-! ### 4. Concrete verification of all five partitions of `4` and sharpness witnesses -/

section SymFourAndSharpnessWitnesses

private theorem toPerm_fin_eq_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (toPerm σ : Equiv.Perm (Fin n)) = σ :=
  Equiv.ext fun _ ↦ rfl

private theorem isBoxMove_four_of_parts {ν μ : (4 : ℕ).Partition} {a b : ℕ} (hba : b < a)
    (heq : μ.parts + {a, b + 1} = ν.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0)) :
    ν.IsBoxMove μ :=
  Nat.Partition.isBoxMove_iff.mpr ⟨a, b, hba, heq⟩

private theorem list_sort_four_cases (L : List ℕ) (hpair : L.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = 4) :
    L = [4] ∨ L = [3, 1] ∨ L = [2, 2] ∨ L = [2, 1, 1] ∨ L = [1, 1, 1, 1] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, L'⟩⟩⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; left; subst hsum; rfl
  · have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hab : b ≤ a := (List.pairwise_cons.mp hpair).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; left; rfl
    · right; right; left; rfl
  · have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hab : b ≤ a := (List.pairwise_cons.mp hpair).1 b (by simp)
    have hbc : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : a = 2 ∧ b = 1 ∧ c = 1) with ⟨rfl, rfl, rfl⟩
    right; right; right; left; rfl
  · have ⟨ha, hb, hc, hd⟩ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d :=
      ⟨hpos a (by simp), hpos b (by simp), hpos c (by simp), hpos d (by simp)⟩
    have hab : b ≤ a := (List.pairwise_cons.mp hpair).1 b (by simp)
    have hbc : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 c (by simp)
    have hcd : d ≤ c := (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2).1 d (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) with ⟨rfl, rfl, rfl, rfl⟩
    right; right; right; right; rfl
  · have ⟨ha, hb, hc, hd, he⟩ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e :=
      ⟨hpos a (by simp), hpos b (by simp), hpos c (by simp),
       hpos d (by simp), hpos e (by simp)⟩
    simp only [List.sum_cons] at hsum
    omega

private theorem sum_fixedBy_fin4_fin2_eval (σ : Equiv.Perm (Fin 4)) (s : Multiset ℕ)
    (hs : σ.partition.parts = s) :
    ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ),
        coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 =
      (s.map fun k : ℕ ↦ 1 + (2 : ℝ) ^ k).prod := by
  rw [sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum, toPerm_fin_eq_self,
    partitionColoringWeightSum_def, hs]
  congr 1
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  simp [Fin.sum_univ_two]

/-- On any finite carrier with at least two elements, the identity permutation has strictly
positive cycle entropy. -/
theorem cycleEntropy_perm_one_pos {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 < Fintype.card α) :
    0 < cycleEntropy (1 : Equiv.Perm α).partition := by
  have hone : (1 : Equiv.Perm α).partition = TauCeti.Nat.Partition.ones (Fintype.card α) :=
    Nat.Partition.ext (by rw [Equiv.Perm.parts_partition_one, TauCeti.Nat.Partition.ones_parts])
  rw [hone, cycleEntropy_ones]
  exact Real.log_pos (by exact_mod_cast hα)

/- Concrete verification of all five cycle partitions of `4` via `σ₁ = 1` `(1,1,1,1)`,
`σ₂ = swap 0 1` `(2,1,1)`, `σ₃ = swap 0 1 * swap 2 3` `(2,2)`, `σ₄ = swap 0 1 * swap 1 2`
`(3,1)`, and `σ₅ = finRotate 4` `(4)`: cardinality `5`, pairwise distinctness and exhaustion of
`(4 : ℕ).Partition`, the 4-step box-move chain, `orderOf` / `parts.lcm` values `1, 2, 2, 3, 4`,
fixed-coloring counts `16, 8, 4, 4, 2`, Pólya weight sums `81, 45, 25, 27, 17` for `w = ![1, 2]`,
strict normalized majorization monotonicity (`81/16 < 45/8 < 25/4 < 27/4 < 17/2`) with
unnormalized jump `25 < 27`, strict cycle-entropy decrease across all four steps, plus instances
of `cycleCoeff_monodromy_orderOf_dvd` on `σ₄` and `coloringWeight_pow_orderOf_eq_one_simp` on
`σ₅` with complex fourth roots of unity `w = ![1, Complex.I]`. -/
example :
    let σ₁ : Equiv.Perm (Fin 4) := 1
    let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let σ₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let σ₄ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    let σ₅ : Equiv.Perm (Fin 4) := finRotate 4
    let w : Fin 2 → ℝ := ![1, 2]
    let wℂ : Fin 2 → ℂ := ![1, Complex.I]
    Fintype.card (4 : ℕ).Partition = 5 ∧
      [σ₁.partition, σ₂.partition, σ₃.partition, σ₄.partition, σ₅.partition].Nodup ∧
      (∀ μ : (4 : ℕ).Partition,
        μ = σ₁.partition ∨ μ = σ₂.partition ∨ μ = σ₃.partition ∨
          μ = σ₄.partition ∨ μ = σ₅.partition) ∧
      σ₁.partition.IsBoxMove σ₂.partition ∧
      σ₂.partition.IsBoxMove σ₃.partition ∧
      σ₃.partition.IsBoxMove σ₄.partition ∧
      σ₄.partition.IsBoxMove σ₅.partition ∧
      orderOf σ₁ = 1 ∧ σ₁.partition.parts.lcm = 1 ∧
      orderOf σ₂ = 2 ∧ σ₂.partition.parts.lcm = 2 ∧
      orderOf σ₃ = 2 ∧ σ₃.partition.parts.lcm = 2 ∧
      orderOf σ₄ = 3 ∧ σ₄.partition.parts.lcm = 3 ∧
      orderOf σ₅ = 4 ∧ σ₅.partition.parts.lcm = 4 ∧
      Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₁)) = 16 ∧
      Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₂)) = 8 ∧
      Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃)) = 4 ∧
      Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄)) = 4 ∧
      Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₅)) = 2 ∧
      ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₁), coloringWeight w φ.1 = 81 ∧
      ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₂), coloringWeight w φ.1 = 45 ∧
      ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃), coloringWeight w φ.1 = 25 ∧
      ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄), coloringWeight w φ.1 = 27 ∧
      ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₅), coloringWeight w φ.1 = 17 ∧
      (∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₁), coloringWeight w φ.1) /
          (Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₁)) : ℝ) <
        (∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₂), coloringWeight w φ.1) /
          (Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₂)) : ℝ) ∧
      (∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₂), coloringWeight w φ.1) /
          (Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₂)) : ℝ) <
        (∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃), coloringWeight w φ.1) /
          (Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃)) : ℝ) ∧
      (∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃), coloringWeight w φ.1) /
          (Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃)) : ℝ) <
        (∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄), coloringWeight w φ.1) /
          (Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄)) : ℝ) ∧
      (∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄), coloringWeight w φ.1) /
          (Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄)) : ℝ) <
        (∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₅), coloringWeight w φ.1) /
          (Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₅)) : ℝ) ∧
      ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃), coloringWeight w φ.1 <
        ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄), coloringWeight w φ.1 ∧
      cycleEntropy σ₅.partition < cycleEntropy σ₄.partition ∧
      cycleEntropy σ₄.partition < cycleEntropy σ₃.partition ∧
      cycleEntropy σ₃.partition < cycleEntropy σ₂.partition ∧
      cycleEntropy σ₂.partition < cycleEntropy σ₁.partition ∧
      σ₄.cycleCoeff (![1, 2, 3, 5] : Fin 4 → ℤ) 0 6 =
        σ₄.monodromy (![1, 2, 3, 5] : Fin 4 → ℤ) 0 ^ (6 / Function.minimalPeriod σ₄ 0) ∧
      (MulAction.coloringWeight wℂ : (Fin 4 → Fin 2) → ℂ) ^
          orderOf (toPerm σ₅ : Equiv.Perm (Fin 4)) = 1 := by
  dsimp only
  let σ₁ : Equiv.Perm (Fin 4) := 1
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let σ₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let σ₄ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let σ₅ : Equiv.Perm (Fin 4) := finRotate 4
  let w : Fin 2 → ℝ := ![1, 2]
  let wℂ : Fin 2 → ℂ := ![1, Complex.I]
  have hp1 : σ₁.partition.parts = {1, 1, 1, 1} := by
    rw [show σ₁ = 1 from rfl, Equiv.Perm.parts_partition_one]; rfl
  have hp2 : σ₂.partition.parts = {2, 1, 1} := by
    rw [show σ₂ = Equiv.swap 0 1 from rfl,
      Equiv.Perm.parts_partition_swap (by decide : (0 : Fin 4) ≠ 1)]
    rfl
  have hct3 : σ₃.cycleType = {2, 2} := by
    refine Equiv.Perm.cycleType_swap_mul_swap_of_nodup ?_
    decide
  have hp3 : σ₃.partition.parts = {2, 2} := by
    rw [Equiv.Perm.parts_partition, hct3]
    have hsup3 : σ₃.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hct3]; simp
    simp [hsup3]
  have h3cyc : σ₄.IsThreeCycle := by
    rw [show σ₄ = Equiv.swap 1 0 * Equiv.swap 1 2 by simp [σ₄, Equiv.swap_comm]]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hp4 : σ₄.partition.parts = {3, 1} := by
    rw [Equiv.Perm.parts_partition, h3cyc.cycleType, h3cyc.card_support]
    simp [Multiset.insert_eq_cons]
  have hp5 : σ₅.partition.parts = {4} := by
    rw [Equiv.Perm.parts_partition_eq_cycleType (support_finRotate_of_le (by decide)),
      cycleType_finRotate_of_le (by decide)]
  have hexhaust : ∀ μ : (4 : ℕ).Partition,
      μ = σ₁.partition ∨ μ = σ₂.partition ∨ μ = σ₃.partition ∨
        μ = σ₄.partition ∨ μ = σ₅.partition := by
    intro μ
    have hcases := list_sort_four_cases (μ.parts.sort (· ≥ ·)) (Multiset.pairwise_sort _ _)
      (fun x hx ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)) μ.sum_sort_parts
    rcases hcases with hL | hL | hL | hL | hL
    · right; right; right; right
      exact Nat.Partition.ext (by rw [← Multiset.sort_eq μ.parts (· ≥ ·), hL, hp5]; rfl)
    · right; right; right; left
      exact Nat.Partition.ext (by rw [← Multiset.sort_eq μ.parts (· ≥ ·), hL, hp4]; rfl)
    · right; right; left
      exact Nat.Partition.ext (by rw [← Multiset.sort_eq μ.parts (· ≥ ·), hL, hp3]; rfl)
    · right; left
      exact Nat.Partition.ext (by rw [← Multiset.sort_eq μ.parts (· ≥ ·), hL, hp2]; rfl)
    · left
      exact Nat.Partition.ext (by rw [← Multiset.sort_eq μ.parts (· ≥ ·), hL, hp1]; rfl)
  have hnodup : [σ₁.partition, σ₂.partition, σ₃.partition, σ₄.partition, σ₅.partition].Nodup := by
    have hne : ∀ {p q : (4 : ℕ).Partition}, p.parts ≠ q.parts → p ≠ q :=
      fun hpq heq ↦ hpq (congrArg Nat.Partition.parts heq)
    have h12 : σ₁.partition ≠ σ₂.partition := hne (by rw [hp1, hp2]; decide)
    have h13 : σ₁.partition ≠ σ₃.partition := hne (by rw [hp1, hp3]; decide)
    have h14 : σ₁.partition ≠ σ₄.partition := hne (by rw [hp1, hp4]; decide)
    have h15 : σ₁.partition ≠ σ₅.partition := hne (by rw [hp1, hp5]; decide)
    have h23 : σ₂.partition ≠ σ₃.partition := hne (by rw [hp2, hp3]; decide)
    have h24 : σ₂.partition ≠ σ₄.partition := hne (by rw [hp2, hp4]; decide)
    have h25 : σ₂.partition ≠ σ₅.partition := hne (by rw [hp2, hp5]; decide)
    have h34 : σ₃.partition ≠ σ₄.partition := hne (by rw [hp3, hp4]; decide)
    have h35 : σ₃.partition ≠ σ₅.partition := hne (by rw [hp3, hp5]; decide)
    have h45 : σ₄.partition ≠ σ₅.partition := hne (by rw [hp4, hp5]; decide)
    simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hcardPart : Fintype.card (4 : ℕ).Partition = 5 := by
    classical
    let L : List (4 : ℕ).Partition :=
      [σ₁.partition, σ₂.partition, σ₃.partition, σ₄.partition, σ₅.partition]
    have hLnodup : L.Nodup := hnodup
    have huniv : (Finset.univ : Finset (4 : ℕ).Partition) = L.toFinset := by
      ext μ
      simp only [Finset.mem_univ, true_iff, List.mem_toFinset]
      rcases hexhaust μ with rfl | rfl | rfl | rfl | rfl
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.head _))))
    rw [Fintype.card, huniv, List.toFinset_card_of_nodup hLnodup]
    decide
  have hm12 : σ₁.partition.IsBoxMove σ₂.partition :=
    isBoxMove_four_of_parts (a := 1) (b := 0) Nat.one_pos (by
      rw [hp1, hp2, show ({1 + 1, 0} : Multiset ℕ).filter (· ≠ 0) = {2} from by decide]
      decide)
  have hm23 : σ₂.partition.IsBoxMove σ₃.partition :=
    isBoxMove_four_of_parts (a := 1) (b := 0) Nat.one_pos (by
      rw [hp2, hp3, show ({1 + 1, 0} : Multiset ℕ).filter (· ≠ 0) = {2} from by decide]
      decide)
  have hm34 : σ₃.partition.IsBoxMove σ₄.partition :=
    isBoxMove_four_of_parts (a := 2) (b := 1) (by decide) (by
      rw [hp3, hp4, show ({2 + 1, 1} : Multiset ℕ).filter (· ≠ 0) = {3, 1} from by decide]
      decide)
  have hm45 : σ₄.partition.IsBoxMove σ₅.partition :=
    isBoxMove_four_of_parts (a := 3) (b := 0) (by decide) (by
      rw [hp4, hp5, show ({3 + 1, 0} : Multiset ℕ).filter (· ≠ 0) = {4} from by decide]
      decide)
  have hlcm1 : σ₁.partition.parts.lcm = 1 := by rw [hp1]; decide
  have hlcm2 : σ₂.partition.parts.lcm = 2 := by rw [hp2]; decide
  have hlcm3 : σ₃.partition.parts.lcm = 2 := by rw [hp3]; decide
  have hlcm4 : σ₄.partition.parts.lcm = 3 := by rw [hp4]; decide
  have hlcm5 : σ₅.partition.parts.lcm = 4 := by rw [hp5]; decide
  have hord1 : orderOf σ₁ = 1 := by rw [← Equiv.Perm.lcm_parts_partition, hlcm1]
  have hord2 : orderOf σ₂ = 2 := by rw [← Equiv.Perm.lcm_parts_partition, hlcm2]
  have hord3 : orderOf σ₃ = 2 := by rw [← Equiv.Perm.lcm_parts_partition, hlcm3]
  have hord4 : orderOf σ₄ = 3 := by rw [← Equiv.Perm.lcm_parts_partition, hlcm4]
  have hord5 : orderOf σ₅ = 4 := by rw [← Equiv.Perm.lcm_parts_partition, hlcm5]
  have hc1 : σ₁.partition.parts.card = 4 := by rw [hp1]; decide
  have hc2 : σ₂.partition.parts.card = 3 := by rw [hp2]; decide
  have hc3 : σ₃.partition.parts.card = 2 := by rw [hp3]; decide
  have hc4 : σ₄.partition.parts.card = 2 := by rw [hp4]; decide
  have hc5 : σ₅.partition.parts.card = 1 := by rw [hp5]; decide
  have hfix1 : Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₁)) = 16 := by
    rw [fixedBy_cyclePartition_card, toPerm_fin_eq_self, hc1]; norm_num
  have hfix2 : Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₂)) = 8 := by
    rw [fixedBy_cyclePartition_card, toPerm_fin_eq_self, hc2]; norm_num
  have hfix3 : Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃)) = 4 := by
    rw [fixedBy_cyclePartition_card, toPerm_fin_eq_self, hc3]; norm_num
  have hfix4 : Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄)) = 4 := by
    rw [fixedBy_cyclePartition_card, toPerm_fin_eq_self, hc4]; norm_num
  have hfix5 : Fintype.card (fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₅)) = 2 := by
    rw [fixedBy_cyclePartition_card, toPerm_fin_eq_self, hc5]; norm_num
  have hsum1 : ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₁), coloringWeight w φ.1 = 81 := by
    rw [sum_fixedBy_fin4_fin2_eval σ₁ {1, 1, 1, 1} hp1]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    ring
  have hsum2 : ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₂), coloringWeight w φ.1 = 45 := by
    rw [sum_fixedBy_fin4_fin2_eval σ₂ {2, 1, 1} hp2]; norm_num
  have hsum3 : ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₃), coloringWeight w φ.1 = 25 := by
    rw [sum_fixedBy_fin4_fin2_eval σ₃ {2, 2} hp3]; norm_num
  have hsum4 : ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₄), coloringWeight w φ.1 = 27 := by
    rw [sum_fixedBy_fin4_fin2_eval σ₄ {3, 1} hp4]; norm_num
  have hsum5 : ∑ φ : fixedBy (Fin 4 → Fin 2) (DomMulAct.mk σ₅), coloringWeight w φ.1 = 17 := by
    rw [sum_fixedBy_fin4_fin2_eval σ₅ {4} hp5]; norm_num
  have hcoeff4 :
      σ₄.cycleCoeff (![1, 2, 3, 5] : Fin 4 → ℤ) 0 6 =
        σ₄.monodromy (![1, 2, 3, 5] : Fin 4 → ℤ) 0 ^ (6 / Function.minimalPeriod σ₄ 0) :=
    cycleCoeff_monodromy_orderOf_dvd σ₄ (![1, 2, 3, 5] : Fin 4 → ℤ) 0
      (by rw [hord4]; decide)
  have htors5 :
      (MulAction.coloringWeight wℂ : (Fin 4 → Fin 2) → ℂ) ^
          orderOf (toPerm σ₅ : Equiv.Perm (Fin 4)) = 1 := by
    refine coloringWeight_pow_orderOf_eq_one_simp σ₅ wℂ fun c ↦ ?_
    rw [toPerm_fin_eq_self, hord5]
    fin_cases c
    · simp [wℂ]
    · simp [wℂ, Complex.I_pow_four]
  refine ⟨hcardPart, hnodup, hexhaust, hm12, hm23, hm34, hm45,
    hord1, hlcm1, hord2, hlcm2, hord3, hlcm3, hord4, hlcm4, hord5, hlcm5,
    hfix1, hfix2, hfix3, hfix4, hfix5, hsum1, hsum2, hsum3, hsum4, hsum5,
    ?_, ?_, ?_, ?_, ?_,
    isBoxMove_cycleEntropy_lt hm45, isBoxMove_cycleEntropy_lt hm34,
    isBoxMove_cycleEntropy_lt hm23, isBoxMove_cycleEntropy_lt hm12,
    hcoeff4, htors5⟩
  · rw [hsum1, hsum2, hfix1, hfix2]; norm_num
  · rw [hsum2, hsum3, hfix2, hfix3]; norm_num
  · rw [hsum3, hsum4, hfix3, hfix4]; norm_num
  · rw [hsum4, hsum5, hfix4, hfix5]; norm_num
  · rw [hsum3, hsum4]
    have hpos25 : (0 : ℝ) < 25 := by positivity
    linarith [hpos25]

/- Sharpness witness for `monodromy_eq_pow_of_smul_eq_self`: on `Fin 3` with `finRotate 3` and
non-constant coloring `φ = ![0, 1, 0]` weighted by `w = ![1, 2]`, `DomMulAct.mk (finRotate 3)`
does not fix `φ` and the cycle monodromy at `0` (`2`) differs from `w (φ 0) ^ 3` (`1`). -/
example :
    let g : Equiv.Perm (Fin 3) := finRotate 3
    let φ : Fin 3 → Fin 2 := ![0, 1, 0]
    let w : Fin 2 → ℕ := ![1, 2]
    DomMulAct.mk g • φ ≠ φ ∧
      (toPerm g : Equiv.Perm (Fin 3)).monodromy (w ∘ φ) 0 ≠ w (φ 0) ^ 3 := by
  dsimp only
  let g : Equiv.Perm (Fin 3) := finRotate 3
  let φ : Fin 3 → Fin 2 := ![0, 1, 0]
  let w : Fin 2 → ℕ := ![1, 2]
  have hne : DomMulAct.mk g • φ ≠ φ := by
    intro h
    have h0 := congrFun h 0
    simp only [DomMulAct.smul_apply, DomMulAct.mk.symm_apply_apply, Equiv.Perm.smul_def] at h0
    revert h0; decide
  have hper : Function.minimalPeriod (toPerm g : Equiv.Perm (Fin 3)) 0 = 3 := by
    rw [toPerm_fin_eq_self]
    have hp3 : Function.IsPeriodicPt (g : Fin 3 → Fin 3) 3 0 := by decide
    have hle : Function.minimalPeriod g 0 ≤ 3 := hp3.minimalPeriod_le (by decide)
    have hpos : 0 < Function.minimalPeriod g 0 := hp3.minimalPeriod_pos (by decide)
    have hne1 : Function.minimalPeriod g 0 ≠ 1 := by
      intro h1
      have hfix : g 0 = 0 := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
      revert hfix; decide
    have hne2 : Function.minimalPeriod g 0 ≠ 2 := by
      intro h2
      have hp2 := Function.isPeriodicPt_minimalPeriod (g : Fin 3 → Fin 3) 0
      rw [h2] at hp2
      change g (g 0) = 0 at hp2
      revert hp2; decide
    omega
  have hmon : (toPerm g : Equiv.Perm (Fin 3)).monodromy (w ∘ φ) 0 = 2 := by
    rw [Equiv.Perm.monodromy_def, hper, Equiv.Perm.cycleCoeff_def, toPerm_fin_eq_self]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    have hg0 : (g ^ 0) 0 = 0 := rfl
    have hg1 : (g ^ 1) 0 = 1 := by decide
    have hg2 : (g ^ 2) 0 = 2 := by decide
    simp only [Function.comp_apply, hg0, hg1, hg2]
    decide
  refine ⟨hne, ?_⟩
  rw [hmon]
  decide

/- Sharpness witness for the torsion hypothesis in `coloringWeight_pow_orderOf_eq_one_simp`: on
`σ₄ = Equiv.swap 0 1 * Equiv.swap 1 2` (of order `3`) with `w = ![1, (-1 : ℤ)]` and
`φ = ![1, 0, 0, 0]`, `(MulAction.coloringWeight w φ) ^ orderOf (toPerm σ₄) = -1 ≠ 1`. -/
example :
    let σ₄ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    let w : Fin 2 → ℤ := ![1, (-1 : ℤ)]
    let φ : Fin 4 → Fin 2 := ![1, 0, 0, 0]
    orderOf (toPerm σ₄ : Equiv.Perm (Fin 4)) = 3 ∧
      ¬ (∀ c : Fin 2, w c ^ orderOf (toPerm σ₄ : Equiv.Perm (Fin 4)) = 1) ∧
      MulAction.coloringWeight w φ ^ orderOf (toPerm σ₄ : Equiv.Perm (Fin 4)) = -1 ∧
      MulAction.coloringWeight w φ ^ orderOf (toPerm σ₄ : Equiv.Perm (Fin 4)) ≠ 1 := by
  dsimp only
  let σ₄ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let w : Fin 2 → ℤ := ![1, (-1 : ℤ)]
  let φ : Fin 4 → Fin 2 := ![1, 0, 0, 0]
  have h3cyc : σ₄.IsThreeCycle := by
    rw [show σ₄ = Equiv.swap 1 0 * Equiv.swap 1 2 by simp [σ₄, Equiv.swap_comm]]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hord : orderOf (toPerm σ₄ : Equiv.Perm (Fin 4)) = 3 := by
    rw [toPerm_fin_eq_self]
    exact h3cyc.orderOf
  have hcw : MulAction.coloringWeight w φ = -1 := by
    rw [MulAction.coloringWeight_apply, Fin.prod_univ_four]
    simp [φ, w]
  refine ⟨hord, fun hw ↦ ?_, ?_, ?_⟩
  · have h1 := hw 1
    rw [hord] at h1
    norm_num [w] at h1
  · rw [hord, hcw]
    norm_num
  · rw [hord, hcw]
    norm_num

end SymFourAndSharpnessWitnesses

end PaperLib.GroupTheory.OrderOfElement
