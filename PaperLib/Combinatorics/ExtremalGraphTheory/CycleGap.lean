module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Spacing and Cycle-Suborder Path-Gap Helpers

This module provides self-contained combinatorial and graph-theoretic building blocks under
standard Lean axioms for proving component-circumference lower bounds around a longest cycle:

1. **Cyclic and linear spacing bounds (`card_add_card_le_half_of_zmod_spacing`,
   `card_add_card_le_half_of_range_spacing`)**: the disjoint-pair packing bound
   `2 * (#N + #Z) ≤ t` (and its interval variant) when `N` has spacing `≥ 2`, `N` and `Z`
   avoid distances `1, 2`, and `Z` avoids distance `3`.
2. **Cycle-suborder weighted path-gap (`cycle_suborder_weighted_gap`,
   `cycle_order_ge_of_cycle_suborder`)**: if a finite set of `m` vertices outside a longest
   cycle `C` satisfies `2 * m ≥ t + 1`, adjacent path lengths `≥ t - 1`, all distinct path
   lengths `≥ (t - 3) / 2`, and each vertex has at least `d ≥ 2` neighbors on `C`, then
   `(t + 1) * d ≤ C.length`.
3. **Cycle vertex indexing and arc extraction (`cycleVert`, `exists_cycle_arc_path`,
   `cycle_forward_gap_ge_of_external_path`)**: basic cycle arc and replacement-gap lemmas.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Cyclic and linear spacing bounds -/

section SpacingBounds

/-- **Cyclic spacing bound**: if `t ≥ 4` and `N, Z ⊆ ZMod t` avoid distances `1` inside `N`,
distances `1, 2` between `N` and `Z`, and distance `3` inside `Z`, then
`2 * (#N + #Z) ≤ t`. -/
theorem card_add_card_le_half_of_zmod_spacing {t : ℕ} (ht : 4 ≤ t) (N Z : Finset (ZMod t))
    (hNN : ∀ p ∈ N, p + 1 ∉ N)
    (hNZ1 : ∀ p ∈ N, p + 1 ∉ Z) (hNZ2 : ∀ p ∈ N, p + 2 ∉ Z)
    (hZN1 : ∀ q ∈ Z, q + 1 ∉ N) (hZN2 : ∀ q ∈ Z, q + 2 ∉ N)
    (hZZ3 : ∀ q ∈ Z, q + 3 ∉ Z) :
    2 * (N.card + Z.card) ≤ t := by
  have : NeZero t := ⟨by omega⟩
  let N1 : Finset (ZMod t) := N.image (· + 1)
  let Zm1 : Finset (ZMod t) := Z.image (· - 1)
  let Zp2 : Finset (ZMod t) := Z.image (· + 2)
  have hcard_N1 : N1.card = N.card :=
    Finset.card_image_of_injective N (fun _ _ h ↦ add_right_cancel h)
  have hcard_Zm1 : Zm1.card = Z.card :=
    Finset.card_image_of_injective Z (fun _ _ h ↦ sub_left_inj.mp h)
  have hcard_Zp2 : Zp2.card = Z.card :=
    Finset.card_image_of_injective Z (fun _ _ h ↦ add_right_cancel h)
  have hdisj_N_N1 : Disjoint N N1 := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    exact hNN p hp hx
  have hdisj_N_Zm1 : Disjoint N Zm1 := by
    rw [Finset.disjoint_left]
    intro x hx hxm
    rcases Finset.mem_image.mp hxm with ⟨q, hq, rfl⟩
    have hqeq : (q - 1) + 1 = q := sub_add_cancel q 1
    rw [← hqeq] at hq
    exact hNZ1 (q - 1) hx hq
  have hdisj_N_Zp2 : Disjoint N Zp2 := by
    rw [Finset.disjoint_left]
    intro x hx hxp
    rcases Finset.mem_image.mp hxp with ⟨q, hq, rfl⟩
    exact hZN2 q hq hx
  have hdisj_N1_Zm1 : Disjoint N1 Zm1 := by
    rw [Finset.disjoint_left]
    intro x hx1 hxm
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hxm with ⟨q, hq, heq⟩
    have hqeq : p + 2 = q := by
      have : (q - 1) + 1 = (p + 1) + 1 := congrArg (· + 1) heq
      rw [sub_add_cancel, add_assoc] at this
      norm_num at this
      exact this.symm
    exact hNZ2 p hp (hqeq ▸ hq)
  have hdisj_N1_Zp2 : Disjoint N1 Zp2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hxp
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hxp with ⟨q, hq, heq⟩
    have hpeq : q + 1 = p := by
      have : q + 1 + 1 = p + 1 := by
        calc q + 1 + 1 = q + 2 := by ring
          _ = p + 1 := heq
      exact add_right_cancel this
    exact hZN1 q hq (hpeq ▸ hp)
  have hdisj_Zm1_Zp2 : Disjoint Zm1 Zp2 := by
    rw [Finset.disjoint_left]
    intro x hxm hxp
    rcases Finset.mem_image.mp hxm with ⟨q1, hq1, rfl⟩
    rcases Finset.mem_image.mp hxp with ⟨q2, hq2, heq⟩
    have hqeq : q2 + 3 = q1 := by
      have : (q2 + 2) + 1 = (q1 - 1) + 1 := congrArg (· + 1) heq
      rw [sub_add_cancel] at this
      calc q2 + 3 = q2 + 2 + 1 := by ring
        _ = q1 := this
    exact hZZ3 q2 hq2 (hqeq ▸ hq1)
  have hcard_union : ((N ∪ N1) ∪ (Zm1 ∪ Zp2)).card = 2 * (N.card + Z.card) := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj_N_N1,
      Finset.card_union_of_disjoint hdisj_Zm1_Zp2, hcard_N1, hcard_Zm1, hcard_Zp2]
    · omega
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj_N_Zm1, hdisj_N_Zp2⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_N1_Zm1, hdisj_N1_Zp2⟩⟩
  have hle : ((N ∪ N1) ∪ (Zm1 ∪ Zp2)).card ≤ Fintype.card (ZMod t) := Finset.card_le_univ _
  rw [hcard_union, ZMod.card] at hle
  exact hle

/-- **Linear spacing bound**: if `N ⊆ [a, b]` and `Z ⊆ [a + 1, b - 1]` (in `ℕ`) avoid
distance `1` inside `N`, distances `1, 2` between `N` and `Z`, and distance `3` inside `Z`,
then `2 * (#N + #Z) ≤ (b - a) + 2` (for `a ≤ b`). -/
theorem card_add_card_le_half_of_range_spacing {a b : ℕ} (N Z : Finset ℕ)
    (hNsub : ∀ p ∈ N, a ≤ p ∧ p ≤ b)
    (hZsub : ∀ q ∈ Z, a + 1 ≤ q ∧ q + 1 ≤ b)
    (hNN : ∀ p ∈ N, p + 1 ∉ N)
    (hNZ1 : ∀ p ∈ N, p + 1 ∉ Z) (hNZ2 : ∀ p ∈ N, p + 2 ∉ Z)
    (hZN1 : ∀ q ∈ Z, q + 1 ∉ N) (hZN2 : ∀ q ∈ Z, q + 2 ∉ N)
    (hZZ3 : ∀ q ∈ Z, q + 3 ∉ Z) :
    2 * (N.card + Z.card) ≤ b + 2 - a := by
  let N1 : Finset ℕ := N.image (· + 1)
  let Zm1 : Finset ℕ := Z.image (· - 1)
  let Zp2 : Finset ℕ := Z.image (· + 2)
  have hcard_N1 : N1.card = N.card :=
    Finset.card_image_of_injective N (fun _ _ h ↦ by omega)
  have hcard_Zm1 : Zm1.card = Z.card := by
    refine Finset.card_image_of_injOn (fun x hx y hy hxy ↦ ?_)
    have hx1 := (hZsub x hx).1
    have hy1 := (hZsub y hy).1
    omega
  have hcard_Zp2 : Zp2.card = Z.card :=
    Finset.card_image_of_injective Z (fun _ _ h ↦ by omega)
  have hdisj_N_N1 : Disjoint N N1 := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    exact hNN p hp hx
  have hdisj_N_Zm1 : Disjoint N Zm1 := by
    rw [Finset.disjoint_left]
    intro x hx hxm
    rcases Finset.mem_image.mp hxm with ⟨q, hq, rfl⟩
    have hq1 := (hZsub q hq).1
    have hqeq : q - 1 + 1 = q := by omega
    rw [← hqeq] at hq
    exact hNZ1 (q - 1) hx hq
  have hdisj_N_Zp2 : Disjoint N Zp2 := by
    rw [Finset.disjoint_left]
    intro x hx hxp
    rcases Finset.mem_image.mp hxp with ⟨q, hq, rfl⟩
    exact hZN2 q hq hx
  have hdisj_N1_Zm1 : Disjoint N1 Zm1 := by
    rw [Finset.disjoint_left]
    intro x hx1 hxm
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hxm with ⟨q, hq, heq⟩
    have hq1 := (hZsub q hq).1
    have hqeq : p + 2 = q := by omega
    exact hNZ2 p hp (hqeq ▸ hq)
  have hdisj_N1_Zp2 : Disjoint N1 Zp2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hxp
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hxp with ⟨q, hq, heq⟩
    have hpeq : q + 1 = p := by omega
    exact hZN1 q hq (hpeq ▸ hp)
  have hdisj_Zm1_Zp2 : Disjoint Zm1 Zp2 := by
    rw [Finset.disjoint_left]
    intro x hxm hxp
    rcases Finset.mem_image.mp hxm with ⟨q1, hq1, rfl⟩
    rcases Finset.mem_image.mp hxp with ⟨q2, hq2, heq⟩
    have hq1_pos := (hZsub q1 hq1).1
    have hqeq : q2 + 3 = q1 := by omega
    exact hZZ3 q2 hq2 (hqeq ▸ hq1)
  have hsub : (N ∪ N1) ∪ (Zm1 ∪ Zp2) ⊆ Finset.Icc a (b + 1) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_Icc] at hx ⊢
    rcases hx with (hx | hx) | (hx | hx)
    · have := hNsub x hx; omega
    · rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      have := hNsub p hp; omega
    · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      have := hZsub q hq; omega
    · rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      have := hZsub q hq; omega
  have hcard_union : ((N ∪ N1) ∪ (Zm1 ∪ Zp2)).card = 2 * (N.card + Z.card) := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj_N_N1,
      Finset.card_union_of_disjoint hdisj_Zm1_Zp2, hcard_N1, hcard_Zm1, hcard_Zp2]
    · omega
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj_N_Zm1, hdisj_N_Zp2⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_N1_Zm1, hdisj_N1_Zp2⟩⟩
  have hle := Finset.card_le_card hsub
  rw [hcard_union, Nat.card_Icc] at hle
  exact hle

end SpacingBounds

/-! ### 2. Cycle-suborder weighted path-gap lemma -/

section CycleSuborder

/-- **Cycle-Suborder Lemma**: if `2 ≤ m`, `t + 1 ≤ 2 * m`, and `p : Fin m → Fin m → ℕ`
satisfies `t - 1 ≤ p i (i + 1 mod m)` for all `i` and `t - 3 ≤ 2 * p i j` for all `i ≠ j`,
then for any nonempty `A, B ⊆ Fin m`, either `(t + 1) * (#A + #B) ≤ 4 * m` (when `A = B` is a
singleton), or there exist distinct `i ∈ A, j ∈ B` with
`(t + 1) * (#A + #B) ≤ 2 * m * (2 + p i j)`. -/
theorem cycle_suborder_weighted_gap {t m : ℕ} (hm : 2 ≤ m) (h2m : t + 1 ≤ 2 * m)
    (p : Fin m → Fin m → ℕ)
    (hadj : ∀ i : Fin m, t - 1 ≤ p i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hall : ∀ i j : Fin m, i ≠ j → t - 3 ≤ 2 * p i j)
    (A B : Finset (Fin m)) (hA : A.Nonempty) (hB : B.Nonempty) :
    (t + 1) * (A.card + B.card) ≤ 2 * m * 2 ∨
      ∃ i ∈ A, ∃ j ∈ B, i ≠ j ∧ (t + 1) * (A.card + B.card) ≤ 2 * m * (2 + p i j) := by
  by_cases hstep : ∃ i ∈ A, (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ B
  · rcases hstep with ⟨i, hiA, hjB⟩
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [j] at hval
      have hi_lt := i.isLt
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hAB : A.card + B.card ≤ 2 * m := by
      have h1 : A.card ≤ m := by simpa using Finset.card_le_univ A
      have h2 : B.card ≤ m := by simpa using Finset.card_le_univ B
      omega
    have hp : t - 1 ≤ p i j := hadj i
    refine Or.inr ⟨i, hiA, j, hjB, hij, ?_⟩
    have h2p : t + 1 ≤ 2 + p i j := by omega
    calc (t + 1) * (A.card + B.card)
        ≤ (t + 1) * (2 * m) := Nat.mul_le_mul_left _ hAB
      _ = 2 * m * (t + 1) := by ring
      _ ≤ 2 * m * (2 + p i j) := Nat.mul_le_mul_left _ h2p
  · push Not at hstep
    let shift : Fin m → Fin m := fun j ↦
      ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro x y hxy
      have hval := congrArg Fin.val hxy
      dsimp [shift] at hval
      have hx := x.isLt
      have hy := y.isLt
      apply Fin.ext
      by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
      · omega
      · have h1 : (x.val + m - 1) % m = m - 1 := by
          rw [hx0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have h2 : (y.val + m - 1) % m = y.val - 1 := by
          have : y.val + m - 1 = (y.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (x.val + m - 1) % m = x.val - 1 := by
          have : x.val + m - 1 = (x.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (y.val + m - 1) % m = m - 1 := by
          rw [hy0, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (x.val + m - 1) % m = x.val - 1 := by
          have : x.val + m - 1 = (x.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (y.val + m - 1) % m = y.val - 1 := by
          have : y.val + m - 1 = (y.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hdisj : Disjoint A (B.image shift) := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      rcases Finset.mem_image.mp hiB with ⟨j, hjB, hji⟩
      have hjeq : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
        apply Fin.ext
        dsimp only
        have hval := congrArg Fin.val hji
        dsimp [shift] at hval
        have hj := j.isLt
        by_cases hj0 : j.val = 0
        · have h1 : (j.val + m - 1) % m = m - 1 := by
            rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [← hval, h1]
          have h2 : m - 1 + 1 = m := by omega
          rw [h2, Nat.mod_self, hj0]
        · have h1 : (j.val + m - 1) % m = j.val - 1 := by
            have h' : j.val + m - 1 = (j.val - 1) + m := by omega
            rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [← hval, h1]
          have h2 : j.val - 1 + 1 = j.val := by omega
          rw [h2, Nat.mod_eq_of_lt hj]
      exact hstep i hiA (hjeq ▸ hjB)
    have hAB_le_m : A.card + B.card ≤ m := by
      have hu : (A ∪ B.image shift).card ≤ m := by
        simpa using Finset.card_le_univ (A ∪ B.image shift)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective B hshift_inj] at hu
      exact hu
    by_cases hdiff : ∃ i ∈ A, ∃ j ∈ B, i ≠ j
    · rcases hdiff with ⟨i, hiA, j, hjB, hij⟩
      refine Or.inr ⟨i, hiA, j, hjB, hij, ?_⟩
      have hp := hall i j hij
      have h4 : t + 1 ≤ 2 * (2 + p i j) := by omega
      calc (t + 1) * (A.card + B.card)
          ≤ (t + 1) * m := Nat.mul_le_mul_left _ hAB_le_m
        _ ≤ 2 * (2 + p i j) * m := Nat.mul_le_mul_right m h4
        _ = 2 * m * (2 + p i j) := by ring
    · push Not at hdiff
      rcases hA with ⟨a, ha⟩
      rcases hB with ⟨b, hb⟩
      have hA1 : A.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
        (hdiff x hx b hb).trans (hdiff y hy b hb).symm
      have hB1 : B.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
        (hdiff a ha x hx).symm.trans (hdiff a ha y hy)
      refine Or.inl ?_
      calc (t + 1) * (A.card + B.card)
          ≤ (t + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (2 * m) * 2 := Nat.mul_le_mul_right 2 h2m

end CycleSuborder

/-! ### 3. Cycle arcs and longest-cycle weighted path-gap lower bound -/

section CycleArcsAndGap

variable {V : Type*} {G : SimpleGraph V}

/-- Vertices of a simple cycle walk `c` indexed by `Fin c.length` (the `k`-th vertex of `c`). -/
def cycleVert {v₀ : V} (c : G.Walk v₀ v₀) (k : Fin c.length) : V :=
  c.getVert k.val

lemma cycleVert_injective {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) :
    Function.Injective (cycleVert c) := by
  intro i j hij
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen : c.support.length = c.length + 1 := Walk.length_support c
  have hget : ∀ k : Fin c.length,
      c.getVert k.val = c.support[k.val]'(by have := k.isLt; omega) := fun k ↦
    Walk.getVert_eq_support_getElem c (Nat.le_of_lt k.isLt)
  have hget' : ∀ k : Fin c.length,
      c.support[k.val]'(by have := k.isLt; omega) =
        c.support.dropLast[k.val]'(by rw [List.length_dropLast, hlen]; have := k.isLt; omega) :=
    fun k ↦ by rw [List.getElem_dropLast]
  have hdl_nd : c.support.dropLast.Nodup := by
    have hlast : c.support.getLast (Walk.support_ne_nil c) = v₀ := Walk.getLast_support c
    have hcons : c.support = v₀ :: c.support.tail := by
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons _ _ => rfl
    have hsnoc : c.support = c.support.dropLast ++ [v₀] := by
      have := List.dropLast_append_getLast (Walk.support_ne_nil c)
      rw [hlast] at this
      exact this.symm
    have hperm : c.support.dropLast.Perm c.support.tail := by
      have h1 : (v₀ :: c.support.tail).Perm (c.support.dropLast ++ [v₀]) := by
        rw [← hcons, ← hsnoc]
      have h2 : (c.support.dropLast ++ [v₀]).Perm (v₀ :: c.support.dropLast) :=
        List.perm_append_singleton v₀ c.support.dropLast
      exact ((h1.trans h2).cons_inv).symm
    exact hperm.nodup_iff.mpr hnd
  have hi_lt : i.val < c.support.dropLast.length := by
    rw [List.length_dropLast, hlen]; have := i.isLt; omega
  have hj_lt : j.val < c.support.dropLast.length := by
    rw [List.length_dropLast, hlen]; have := j.isLt; omega
  have heq_elem : c.support.dropLast[i.val]'hi_lt = c.support.dropLast[j.val]'hj_lt := by
    rw [← hget' i, ← hget' j, ← hget i, ← hget j]; exact hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hdl_nd).mp heq_elem)

lemma cycleVert_mem_support {v₀ : V} (c : G.Walk v₀ v₀) (k : Fin c.length) :
    cycleVert c k ∈ c.support :=
  Walk.getVert_mem_support c k.val

lemma exists_cycleVert_eq {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) {x : V}
    (hx : x ∈ c.support) : ∃ k : Fin c.length, cycleVert c k = x := by
  obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  by_cases hlt : i < c.length
  · exact ⟨⟨i, hlt⟩, rfl⟩
  · have hi_eq : i = c.length := by omega
    subst hi_eq
    have hpos : 0 < c.length := by have := hc.three_le_length; omega
    refine ⟨⟨0, hpos⟩, ?_⟩
    simp [cycleVert, Walk.getVert_zero, Walk.getVert_length]

lemma cycleVert_adj_next {v₀ : V} {c : G.Walk v₀ v₀} (k : Fin c.length) :
    G.Adj (cycleVert c k)
      (cycleVert c ⟨(k.val + 1) % c.length, Nat.mod_lt _ (by have := k.isLt; omega)⟩) := by
  have hk := k.isLt
  have hadj := Walk.adj_getVert_succ c hk
  by_cases hlast : k.val + 1 = c.length
  · have hmod : (k.val + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
    simpa [cycleVert, hmod, hlast, Walk.getVert_zero, Walk.getVert_length] using hadj
  · have hmod : (k.val + 1) % c.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [cycleVert, hmod] using hadj

/-- Build a simple path along a cycle `c` from index `i` forward by `len` steps
(`len < c.length`), using only vertices at cyclic indices `i, i+1, ..., i+len` (mod `c.length`). -/
lemma exists_cycle_arc_path {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    (i : Fin c.length) (len : ℕ) (hlen : len < c.length) :
    ∃ p : G.Walk (cycleVert c i)
        (cycleVert c ⟨(i.val + len) % c.length, Nat.mod_lt _ (by omega)⟩),
      p.IsPath ∧ p.length = len ∧
      (∀ z ∈ p.support, ∃ s : ℕ, s ≤ len ∧
        z = cycleVert c ⟨(i.val + s) % c.length, Nat.mod_lt _ (by omega)⟩) := by
  have hpos : 0 < c.length := by omega
  induction len with
  | zero =>
    have hmod0 : (⟨(i.val + 0) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    let p0 : G.Walk (cycleVert c i)
        (cycleVert c ⟨(i.val + 0) % c.length, Nat.mod_lt _ hpos⟩) :=
      Walk.nil.copy rfl (congrArg (cycleVert c) hmod0.symm)
    refine ⟨p0, by simp [p0], by simp [p0], fun z hz ↦ ?_⟩
    have hzeq : z = cycleVert c i := by simpa [p0] using hz
    exact ⟨0, le_rfl, by rw [hmod0]; exact hzeq⟩
  | succ k ih =>
    obtain ⟨p, hp, hplen, hpsupp⟩ := ih (by omega)
    let j : Fin c.length := ⟨(i.val + k) % c.length, Nat.mod_lt _ hpos⟩
    let j' : Fin c.length := ⟨(i.val + (k + 1)) % c.length, Nat.mod_lt _ hpos⟩
    have hj'_eq : j' = ⟨(j.val + 1) % c.length, Nat.mod_lt _ hpos⟩ := by
      apply Fin.ext
      dsimp [j, j']
      rw [Nat.mod_add_mod, add_assoc]
    have hadj : G.Adj (cycleVert c j) (cycleVert c j') := by
      rw [hj'_eq]; exact cycleVert_adj_next j
    have hj'_notMem : cycleVert c j' ∉ p.support := by
      intro hmem
      obtain ⟨s, hs, hseq⟩ := hpsupp _ hmem
      have hinj := cycleVert_injective hc hseq
      have hval := congrArg Fin.val hinj
      dsimp [j'] at hval
      have h1 : (i.val + s + (k + 1 - s)) ≡ (i.val + s + 0) [MOD c.length] := by
        change (i.val + s + (k + 1 - s)) % c.length = (i.val + s + 0) % c.length
        have hsum : i.val + s + (k + 1 - s) = i.val + (k + 1) := by omega
        rw [hsum, add_zero]
        exact hval
      have h0 : (k + 1 - s) % c.length = 0 := by
        have hcan := Nat.ModEq.add_left_cancel' (i.val + s) h1
        simpa [Nat.ModEq] using hcan
      rw [Nat.mod_eq_of_lt (by omega)] at h0
      omega
    refine ⟨p.concat hadj, ?_, by rw [Walk.length_concat, hplen], ?_⟩
    · rw [Walk.concat_eq_append, Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hp.support_nodup, by simp, fun z hz w hw hzw ↦ ?_⟩
      subst hzw
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hw
      exact hj'_notMem (hw ▸ hz)
    · intro z hz
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · obtain ⟨s, hs, hseq⟩ := hpsupp z hz
        exact ⟨s, by omega, hseq⟩
      · exact ⟨k + 1, le_rfl, rfl⟩

/-- **Cycle-replacement gap bound**: if `c` is a longest simple cycle in `G`, `i ≠ j` are two
distinct cyclic indices on `c`, and `P` is a simple path in `G` between two vertices `u, v`
outside `c.support` with `u ~ cycleVert c i`, `v ~ cycleVert c j`, and `P.support` disjoint
from `c.support`, then the forward cyclic distance `d = (j - i) mod c.length` satisfies
`2 + P.length ≤ d`. -/
lemma cycle_forward_gap_ge_of_external_path {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    (hmax : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length)
    {i j : Fin c.length} (hij : i ≠ j)
    {u v : V} (hu : G.Adj (cycleVert c i) u) (hv : G.Adj v (cycleVert c j))
    (P : G.Walk u v) (hP : P.IsPath)
    (hdisj : ∀ z ∈ P.support, z ∉ c.support) :
    2 + P.length ≤ (j.val + c.length - i.val) % c.length := by
  have hpos : 0 < c.length := by have := hc.three_le_length; omega
  set d := (j.val + c.length - i.val) % c.length
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    apply hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hle : i.val ≤ j.val
    · have : (j.val + c.length - i.val) % c.length = j.val - i.val := by
        have h' : j.val + c.length - i.val = (j.val - i.val) + c.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (j.val + c.length - i.val) % c.length = j.val + c.length - i.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
  have hd_lt : d < c.length := Nat.mod_lt _ hpos
  let rem := c.length - d
  have hrem_pos : 0 < rem := by omega
  have hrem_lt : rem < c.length := by omega
  have hj_add_rem : (j.val + rem) % c.length = i.val := by
    have hi := i.isLt
    have hj := j.isLt
    by_cases hle : i.val ≤ j.val
    · have hd_eq : d = j.val - i.val := by
        have h' : j.val + c.length - i.val = (j.val - i.val) + c.length := by omega
        dsimp [d]; rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h' : j.val + rem = i.val + c.length := by omega
      rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hd_eq : d = j.val + c.length - i.val := by
        dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
      have h' : j.val + rem = i.val := by omega
      rw [h', Nat.mod_eq_of_lt hi]
  obtain ⟨arc, harc_path, harc_len, harc_supp⟩ := exists_cycle_arc_path hc j rem hrem_lt
  let arc' : G.Walk (cycleVert c j) (cycleVert c i) :=
    arc.copy rfl (by congr 1; exact Fin.ext hj_add_rem)
  have harc'_path : arc'.IsPath := by simpa [arc'] using harc_path
  have harc'_len : arc'.length = rem := by simpa [arc'] using harc_len
  have harc'_supp : ∀ z ∈ arc'.support, z ∈ c.support := by
    intro z hz
    have hz' : z ∈ arc.support := by simpa [arc'] using hz
    obtain ⟨s, _, rfl⟩ := harc_supp z hz'
    exact cycleVert_mem_support c _
  let bridge : G.Walk (cycleVert c i) (cycleVert c j) := Walk.cons hu (P.concat hv)
  have hbridge_path : bridge.IsPath := by
    have hPconcat : (P.concat hv).IsPath := by
      rw [Walk.concat_eq_append, Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hP.support_nodup, by simp, fun z hz w hw hzw ↦ ?_⟩
      subst hzw
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hw
      exact hdisj z hz (hw ▸ cycleVert_mem_support c j)
    refine Walk.IsPath.cons hPconcat fun hmem ↦ ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | heq
    · exact hdisj _ hmem (cycleVert_mem_support c i)
    · exact hij (cycleVert_injective hc heq)
  have hbridge_len : bridge.length = P.length + 2 := by
    simp [bridge, Walk.length_concat]
  have hbridge_inter : ∀ z ∈ bridge.support, z ∈ arc'.support →
      z = cycleVert c i ∨ z = cycleVert c j := by
    intro z hzb hza
    have hzc : z ∈ c.support := harc'_supp z hza
    dsimp only [bridge] at hzb
    rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.mem_singleton] at hzb
    rcases hzb with rfl | hzb
    · exact Or.inl rfl
    · rcases hzb with hzP | rfl
      · exact (hdisj z hzP hzc).elim
      · exact Or.inr rfl
  let cyc : G.Walk (cycleVert c i) (cycleVert c i) := bridge.append arc'
  have hcyc_len : cyc.length = P.length + 2 + rem := by
    rw [Walk.length_append, hbridge_len, harc'_len]
  have hcyc_isCycle : cyc.IsCycle := by
    have htrail : cyc.IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
      refine ⟨hbridge_path.isTrail.edges_nodup, harc'_path.isTrail.edges_nodup,
        fun e heb e' hea heq ↦ ?_⟩
      subst heq
      induction e using Sym2.ind with
      | _ a b =>
        have ha := hbridge_inter a (Walk.fst_mem_support_of_mem_edges bridge heb)
          (Walk.fst_mem_support_of_mem_edges arc' hea)
        have hb := hbridge_inter b (Walk.snd_mem_support_of_mem_edges bridge heb)
          (Walk.snd_mem_support_of_mem_edges arc' hea)
        have hab : a ≠ b := (Walk.adj_of_mem_edges bridge heb).ne
        have hs : s(a, b) = s(cycleVert c i, cycleVert c j) := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab rfl).elim
        rw [hs] at heb
        simp only [bridge, Walk.edges_cons, List.mem_cons] at heb
        rcases heb with h1 | h2
        · rcases Sym2.eq_iff.mp h1 with ⟨_, hju⟩ | ⟨_, hji⟩
          · exact hdisj u P.start_mem_support (hju ▸ cycleVert_mem_support c j)
          · exact hij (cycleVert_injective hc hji.symm)
        · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at h2
          rcases h2 with h2P | h2v
          · exact hdisj _ (Walk.fst_mem_support_of_mem_edges P h2P) (cycleVert_mem_support c i)
          · rcases Sym2.eq_iff.mp h2v with ⟨hvi, _⟩ | ⟨hji, _⟩
            · exact hdisj v P.end_mem_support (hvi ▸ cycleVert_mem_support c i)
            · exact hij (cycleVert_injective hc hji)
    have hne : cyc ≠ Walk.nil := fun hnil ↦ by
      have : cyc.length = 0 := by rw [hnil]; rfl
      omega
    have hsupp_nd : cyc.support.tail.Nodup := by
      have hb_eq : bridge.support = cycleVert c i :: bridge.support.tail := rfl
      have ha_eq : arc'.support = cycleVert c j :: arc'.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil arc')).symm
        rwa [Walk.head_support] at h
      have htail : cyc.support.tail = bridge.support.tail ++ arc'.support.tail := by
        conv_lhs => rw [Walk.support_append, hb_eq, List.cons_append, List.tail_cons]
      rw [htail, List.nodup_append]
      refine ⟨hbridge_path.support_nodup.tail, harc'_path.support_nodup.tail,
        fun z hzb w hwa hzw ↦ ?_⟩
      subst hzw
      have hz_both := hbridge_inter z (List.mem_of_mem_tail hzb) (List.mem_of_mem_tail hwa)
      rcases hz_both with rfl | rfl
      · have hnd := hbridge_path.support_nodup
        rw [hb_eq, List.nodup_cons] at hnd
        exact hnd.1 hzb
      · have hnd := harc'_path.support_nodup
        rw [ha_eq, List.nodup_cons] at hnd
        exact hnd.1 hwa
    exact ⟨⟨htrail, hne⟩, hsupp_nd⟩
  have hle := hmax _ cyc hcyc_isCycle
  omega

/-- **Weighted Path-Gap Lower Bound on a Longest Cycle**:
If `c` is a longest simple cycle in a finite simple graph `G`, `ψ : Fin m ↪ V` (`2 ≤ m`,
`t + 1 ≤ 2 * m`) is a family of `m` vertices outside `c.support` where every `ψ i` has at
least `d ≥ 2` neighbors on `c`, and every pair `(i, j)` has a path in `G - c.support` of
length `p i j` satisfying the Cycle-Suborder conditions `t - 1 ≤ p i (i + 1 mod m)` and
`t - 3 ≤ 2 * p i j` (`i ≠ j`), then `(t + 1) * d ≤ c.length`. -/
theorem cycle_order_ge_of_cycle_suborder [DecidableRel G.Adj]
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    (hmax : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length)
    {t m d : ℕ} (hm : 2 ≤ m) (h2m : t + 1 ≤ 2 * m) (hd : 2 ≤ d)
    (ψ : Fin m ↪ V)
    (hdegC : ∀ i : Fin m,
      d ≤ (Finset.univ.filter fun k : Fin c.length ↦ G.Adj (ψ i) (cycleVert c k)).card)
    (p : Fin m → Fin m → ℕ)
    (hpath : ∀ i j : Fin m, ∃ P : G.Walk (ψ i) (ψ j),
      P.IsPath ∧ p i j ≤ P.length ∧ ∀ z ∈ P.support, z ∉ c.support)
    (hadj : ∀ i : Fin m, t - 1 ≤ p i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hall : ∀ i j : Fin m, i ≠ j → t - 3 ≤ 2 * p i j) :
    (t + 1) * d ≤ c.length := by
  classical
  let X : Finset (Fin c.length) :=
    Finset.univ.filter fun k : Fin c.length ↦ ∃ i : Fin m, G.Adj (ψ i) (cycleVert c k)
  have hX_ge2 : 2 ≤ X.card := by
    have h0sub : (Finset.univ.filter fun k : Fin c.length ↦
        G.Adj (ψ ⟨0, by omega⟩) (cycleVert c k)) ⊆ X := by
      intro k hk
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨⟨0, by omega⟩, hk⟩
    exact hd.trans ((hdegC ⟨0, by omega⟩).trans (Finset.card_le_card h0sub))
  -- Sort the indices of X in strictly increasing order: `xs : List (Fin c.length)`
  let xs : List (Fin c.length) := X.sort (· ≤ ·)
  have hxs_len : xs.length = X.card := Finset.length_sort _
  have hxs_sorted : xs.Pairwise (· < ·) :=
    ((Finset.pairwise_sort X (· ≤ ·)).and (Finset.sort_nodup X (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hxs_mem : ∀ k : Fin c.length, k ∈ xs ↔ k ∈ X := fun k ↦ Finset.mem_sort _
  have hxs_pos : 2 ≤ xs.length := hxs_len ▸ hX_ge2
  let kLen := xs.length
  let idx : Fin kLen → Fin c.length := fun r ↦ xs[r.val]
  have hidx_strict : StrictMono idx := fun a b hab ↦
    List.pairwise_iff_getElem.mp hxs_sorted a.val b.val a.isLt b.isLt hab
  have hidx_mem : ∀ r : Fin kLen, idx r ∈ X := fun r ↦ (hxs_mem _).mp (List.getElem_mem r.isLt)
  let A : Fin kLen → Finset (Fin m) := fun r ↦
    Finset.univ.filter fun i : Fin m ↦ G.Adj (ψ i) (cycleVert c (idx r))
  have hA_nonempty : ∀ r : Fin kLen, (A r).Nonempty := by
    intro r
    have hr := hidx_mem r
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨i, hi⟩
    exact ⟨i, by simp [A, hi]⟩
  let nextR : Fin kLen → Fin kLen := fun r ↦ ⟨(r.val + 1) % kLen, Nat.mod_lt _ (by omega)⟩
  let arcLen : Fin kLen → ℕ := fun r ↦
    ((idx (nextR r)).val + c.length - (idx r).val) % c.length
  have harc_bound : ∀ r : Fin kLen,
      (t + 1) * ((A r).card + (A (nextR r)).card) ≤ 2 * m * arcLen r := by
    intro r
    have hr_ne : idx r ≠ idx (nextR r) := by
      intro heq
      have hre : r = nextR r := hidx_strict.injective heq
      have hval := congrArg Fin.val hre
      dsimp [nextR] at hval
      by_cases hlast : r.val + 1 = kLen
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hgap := cycle_suborder_weighted_gap hm h2m p hadj hall (A r) (A (nextR r))
      (hA_nonempty r) (hA_nonempty (nextR r))
    rcases hgap with htriv | ⟨i, hi, j, hj, _, hle⟩
    · rcases hA_nonempty r with ⟨i, hi⟩
      have hi_adj : G.Adj (cycleVert c (idx r)) (ψ i) :=
        ((Finset.mem_filter.mp hi).2).symm
      rcases hA_nonempty (nextR r) with ⟨j, hj⟩
      have hj_adj : G.Adj (ψ j) (cycleVert c (idx (nextR r))) := (Finset.mem_filter.mp hj).2
      obtain ⟨P, hP, _, hPout⟩ := hpath i j
      have harc2 : 2 ≤ arcLen r := by
        have := cycle_forward_gap_ge_of_external_path hc hmax hr_ne hi_adj hj_adj P hP hPout
        dsimp only [arcLen]
        omega
      exact htriv.trans (Nat.mul_le_mul_left (2 * m) harc2)
    · have hi_adj : G.Adj (cycleVert c (idx r)) (ψ i) :=
        ((Finset.mem_filter.mp hi).2).symm
      have hj_adj : G.Adj (ψ j) (cycleVert c (idx (nextR r))) := (Finset.mem_filter.mp hj).2
      obtain ⟨P, hP, hPlen, hPout⟩ := hpath i j
      have harcp : 2 + p i j ≤ arcLen r := by
        have := cycle_forward_gap_ge_of_external_path hc hmax hr_ne hi_adj hj_adj P hP hPout
        dsimp only [arcLen]
        omega
      exact hle.trans (Nat.mul_le_mul_left (2 * m) harcp)
  have hsum_arc : ∑ r : Fin kLen, arcLen r = c.length := by
    have hstep_val : ∀ r : Fin kLen,
        arcLen r = if hlt : r.val + 1 < kLen then (idx ⟨r.val + 1, hlt⟩).val - (idx r).val
                   else (idx ⟨0, by omega⟩).val + c.length - (idx r).val := by
      intro r
      split_ifs with hlt
      · have hnr : nextR r = ⟨r.val + 1, hlt⟩ := by
          apply Fin.ext; dsimp [nextR]; exact Nat.mod_eq_of_lt hlt
        have hlt_idx : (idx r).val < (idx ⟨r.val + 1, hlt⟩).val :=
          hidx_strict (by change r.val < r.val + 1; omega)
        have hlt_c := (idx ⟨r.val + 1, hlt⟩).isLt
        dsimp [arcLen]; rw [hnr]
        have h' : (idx ⟨r.val + 1, hlt⟩).val + c.length - (idx r).val =
            ((idx ⟨r.val + 1, hlt⟩).val - (idx r).val) + c.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hlast : r.val + 1 = kLen := by omega
        have hnr : nextR r = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp [nextR]; rw [hlast, Nat.mod_self]
        have h0lt : (idx ⟨0, by omega⟩).val < (idx r).val :=
          hidx_strict (by change 0 < r.val; omega)
        have hr_lt := (idx r).isLt
        dsimp [arcLen]; rw [hnr]
        exact Nat.mod_eq_of_lt (by omega)
    have htelesc : ∀ s : ℕ, (hs : s < kLen) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin kLen ↦ r.val < s), arcLen r =
          (idx ⟨s, hs⟩).val - (idx ⟨0, by omega⟩).val := by
      intro s
      induction s with
      | zero =>
        intro hs
        have hemp : Finset.univ.filter (fun r : Fin kLen ↦ r.val < 0) = ∅ := by
          ext r; simp
        rw [hemp, Finset.sum_empty, Nat.sub_self]
      | succ s ih =>
        intro hs
        let rs : Fin kLen := ⟨s, by omega⟩
        have hfilt : Finset.univ.filter (fun r : Fin kLen ↦ r.val < s + 1) =
            insert rs (Finset.univ.filter (fun r : Fin kLen ↦ r.val < s)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rs]
          omega
        have hnotmem : rs ∉ Finset.univ.filter (fun r : Fin kLen ↦ r.val < s) := by
          simp [rs]
        rw [hfilt, Finset.sum_insert hnotmem, ih (by omega)]
        have hval_rs := hstep_val rs
        have hlt_rs : rs.val + 1 < kLen := hs
        simp only [hlt_rs, ↓reduceDIte] at hval_rs
        have hrs_eq : idx rs = idx ⟨s, by omega⟩ := rfl
        have hrs1_eq : idx ⟨rs.val + 1, hlt_rs⟩ = idx ⟨s + 1, hs⟩ := rfl
        have h0le : (idx ⟨0, by omega⟩).val ≤ (idx ⟨s, by omega⟩).val :=
          hidx_strict.monotone (by change 0 ≤ s; omega)
        have hrsle : (idx ⟨s, by omega⟩).val ≤ (idx ⟨s + 1, hs⟩).val :=
          hidx_strict.monotone (by change s ≤ s + 1; omega)
        rw [hval_rs, hrs_eq, hrs1_eq]
        omega
    let rlast : Fin kLen := ⟨kLen - 1, by omega⟩
    have huniv : (Finset.univ : Finset (Fin kLen)) =
        insert rlast (Finset.univ.filter (fun r : Fin kLen ↦ r.val < kLen - 1)) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, rlast, true_iff]
      have := r.isLt; omega
    have hnotmem : rlast ∉ Finset.univ.filter (fun r : Fin kLen ↦ r.val < kLen - 1) := by
      simp [rlast]
    rw [huniv, Finset.sum_insert hnotmem, htelesc (kLen - 1) (by omega)]
    have hval_last := hstep_val rlast
    have hnotlt : ¬ (rlast.val + 1 < kLen) := by dsimp [rlast]; omega
    simp only [hnotlt, ↓reduceDIte] at hval_last
    have h0le : (idx ⟨0, by omega⟩).val ≤ (idx rlast).val :=
      hidx_strict.monotone (by change 0 ≤ rlast.val; omega)
    have hlast_lt := (idx rlast).isLt
    have hr_eq : idx ⟨kLen - 1, by omega⟩ = idx rlast := rfl
    rw [hval_last, hr_eq]
    omega
  have hsum_A : m * d ≤ ∑ r : Fin kLen, (A r).card := by
    have hswap : ∑ r : Fin kLen, (A r).card =
        ∑ i : Fin m,
          (Finset.univ.filter fun r : Fin kLen ↦ G.Adj (ψ i) (cycleVert c (idx r))).card := by
      simp only [A, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hle_each : ∀ i : Fin m,
        d ≤ (Finset.univ.filter fun r : Fin kLen ↦ G.Adj (ψ i) (cycleVert c (idx r))).card := by
      intro i
      refine (hdegC i).trans ?_
      have hcard_eq :
          (Finset.univ.filter fun k : Fin c.length ↦ G.Adj (ψ i) (cycleVert c k)).card =
          (Finset.univ.filter fun r : Fin kLen ↦ G.Adj (ψ i) (cycleVert c (idx r))).card := by
        refine Finset.card_bij (fun k hk ↦ ⟨xs.idxOf k, ?_⟩) ?_ ?_ ?_
        · have hkX : k ∈ X := by
            simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact ⟨i, hk⟩
          exact List.idxOf_lt_length_iff.mpr ((hxs_mem k).mpr hkX)
        · intro k hk
          have hkX : k ∈ X := by
            simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact ⟨i, hk⟩
          have hmem_xs : k ∈ xs := (hxs_mem k).mpr hkX
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk ⊢
          rwa [List.getElem_idxOf]
        · intro k1 hk1 k2 hk2 heq
          have hk1X : k1 ∈ X := by
            simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 ⊢; exact ⟨i, hk1⟩
          have hk2X : k2 ∈ X := by
            simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hk2 ⊢; exact ⟨i, hk2⟩
          have hval := congrArg Fin.val heq
          have h1 : xs[xs.idxOf k1]'(List.idxOf_lt_length_iff.mpr ((hxs_mem k1).mpr hk1X)) = k1 :=
            List.getElem_idxOf _
          have h2 : xs[xs.idxOf k2]'(List.idxOf_lt_length_iff.mpr ((hxs_mem k2).mpr hk2X)) = k2 :=
            List.getElem_idxOf _
          rw [← h1, ← h2]
          congr 1
        · intro r hr
          refine ⟨idx r, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
          · apply Fin.ext
            have hnd : xs.Nodup := hxs_sorted.imp (fun h ↦ ne_of_lt h)
            have hlt : xs.idxOf (idx r) < xs.length :=
              List.idxOf_lt_length_iff.mpr (List.getElem_mem r.isLt)
            have heq : xs[xs.idxOf (idx r)]'hlt = xs[r.val]'r.isLt := List.getElem_idxOf hlt
            exact (List.Nodup.getElem_inj_iff hnd).mp heq
      exact hcard_eq.le
    calc m * d = ∑ _i : Fin m, d := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hle_each i
  have hnext_bij : Function.Bijective nextR := by
    have hinj : Function.Injective nextR := by
      intro a b hab
      have hval := congrArg Fin.val hab
      dsimp [nextR] at hval
      apply Fin.ext
      by_cases ha : a.val + 1 = kLen <;> by_cases hb : b.val + 1 = kLen
      · omega
      · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [hb, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    exact Finite.injective_iff_bijective.mp hinj
  have hsum_next : ∑ r : Fin kLen, (A (nextR r)).card = ∑ r : Fin kLen, (A r).card :=
    Fintype.sum_bijective nextR hnext_bij _ _ (fun _ ↦ rfl)
  have htot : 2 * (t + 1) * (m * d) ≤ 2 * m * c.length := by
    calc 2 * (t + 1) * (m * d)
        ≤ 2 * (t + 1) * ∑ r : Fin kLen, (A r).card :=
          Nat.mul_le_mul_left _ hsum_A
      _ = (t + 1) * (∑ r : Fin kLen, (A r).card + ∑ r : Fin kLen, (A (nextR r)).card) := by
          rw [hsum_next]; ring
      _ = ∑ r : Fin kLen, (t + 1) * ((A r).card + (A (nextR r)).card) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ r : Fin kLen, 2 * m * arcLen r :=
          Finset.sum_le_sum fun r _ ↦ harc_bound r
      _ = 2 * m * ∑ r : Fin kLen, arcLen r := by rw [← Finset.mul_sum]
      _ = 2 * m * c.length := by rw [hsum_arc]
  have htot' : 2 * m * ((t + 1) * d) ≤ 2 * m * c.length := by
    calc 2 * m * ((t + 1) * d) = 2 * (t + 1) * (m * d) := by ring
      _ ≤ 2 * m * c.length := htot
  exact Nat.le_of_mul_le_mul_left htot' (by omega)

end CycleArcsAndGap

end PaperLib.SimpleGraph
