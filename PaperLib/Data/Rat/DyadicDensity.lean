/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Rat.DyadicUnit
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Topological Density and Dyadic Convexity of Unit Dyadic Rationals

This module establishes the topological closure and subspace density in `ℝ` of the open and
half-open dyadic unit rational sets `Rat.dyadicUnitOpen` and `Rat.dyadicUnitIoc`, together with
their closure under midpoints and dyadic-weighted convex combinations and the midpoint algebra on
`Rat.dyadicUnitOpen`, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.dyadicUnitMidpoint`: the commutative idempotent midpoint operation
  `(x, y) ↦ (x + y) / 2` on the subtype `Rat.dyadicUnitOpen`.

## Main results

- `PaperLib.closure_dyadicUnitOpen_real_eq_Icc`, `PaperLib.closure_dyadicUnitIoc_real_eq_Icc`:
  the closures in `ℝ` of the images of `Rat.dyadicUnitOpen` and `Rat.dyadicUnitIoc` equal
  `Set.Icc (0 : ℝ) 1`.
- `PaperLib.dyadicUnitOpen_denseIn_realIoo`, `PaperLib.dyadicUnitIoc_denseIn_realIoc`,
  `PaperLib.dyadicUnitOpen_denseIn_realIoc`: subspace density in `(0, 1)` and `(0, 1]`.
- `PaperLib.dyadicUnitOpen_midpoint_mem`, `PaperLib.dyadicUnitOpen_dyadicConvex_mem`,
  `PaperLib.dyadicUnitIoc_dyadicConvex_mem`: midpoint and dyadic convex-combination closure of
  `Rat.dyadicUnitOpen` and `Rat.dyadicUnitIoc`.

## References

- G. H. Hardy and E. M. Wright (2008), *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, ISBN `978-0-19-921986-5`.
- Walter Rudin (1976), *Principles of Mathematical Analysis*, 3rd ed., International Series in Pure
  and Applied Mathematics, McGraw-Hill, ISBN `978-0-07-054235-8`.
-/

public section

namespace PaperLib

/-! ### Topological closure and subspace density in `ℝ` -/

/-- Every rational in `Rat.dyadicUnitOpen` embeds into `Set.Ioo (0 : ℝ) 1`. -/
theorem dyadicUnitOpen_real_subset_Ioo :
    ((↑) : ℚ → ℝ) '' Rat.dyadicUnitOpen ⊆ Set.Ioo (0 : ℝ) 1 := by
  rintro x ⟨q, hq, rfl⟩
  exact ⟨by exact_mod_cast Rat.pos_of_mem_dyadicUnitOpen hq,
    by exact_mod_cast Rat.lt_one_of_mem_dyadicUnitOpen hq⟩

/-- Every rational in `Rat.dyadicUnitIoc` embeds into `Set.Ioc (0 : ℝ) 1`. -/
theorem dyadicUnitIoc_real_subset_Ioc :
    ((↑) : ℚ → ℝ) '' Rat.dyadicUnitIoc ⊆ Set.Ioc (0 : ℝ) 1 := by
  rintro x ⟨q, hq, rfl⟩
  exact ⟨by exact_mod_cast Rat.pos_of_mem_dyadicUnitIoc hq,
    by exact_mod_cast Rat.le_one_of_mem_dyadicUnitIoc hq⟩

/-- The real image of `Rat.dyadicUnitOpen` is contained in the real image of `Rat.dyadicUnitIoc`. -/
theorem dyadicUnitOpen_real_subset_dyadicUnitIoc_real :
    ((↑) : ℚ → ℝ) '' Rat.dyadicUnitOpen ⊆ ((↑) : ℚ → ℝ) '' Rat.dyadicUnitIoc :=
  Set.image_mono Rat.dyadicUnitOpen_subset_dyadicUnitIoc

/-- Every point of `Set.Icc (0 : ℝ) 1` can be approximated arbitrarily closely by elements of
`Rat.dyadicUnitOpen`. -/
theorem exists_mem_dyadicUnitOpen_abs_sub_lt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ Rat.dyadicUnitOpen, |(q : ℝ) - x| < ε := by
  have hab : max 0 (x - ε) < min 1 (x + ε) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx.2, hε]⟩, ⟨by linarith [hx.1, hε], by linarith⟩⟩
  obtain ⟨q, hq, hqa, hqb⟩ :=
    Rat.exists_mem_dyadicUnitOpen_btwn (le_max_left 0 _) hab (min_le_left 1 _)
  exact ⟨q, hq, abs_lt.mpr ⟨by linarith [le_max_right (0 : ℝ) (x - ε)],
    by linarith [min_le_right (1 : ℝ) (x + ε)]⟩⟩

/-- The closure of the real image of `Rat.dyadicUnitOpen` equals `Set.Icc (0 : ℝ) 1`. -/
theorem closure_dyadicUnitOpen_real_eq_Icc :
    closure (((↑) : ℚ → ℝ) '' Rat.dyadicUnitOpen) = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr
    (dyadicUnitOpen_real_subset_Ioo.trans Set.Ioo_subset_Icc_self)) fun x hx ↦ ?_
  refine Real.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨q, hq, hlt⟩ := exists_mem_dyadicUnitOpen_abs_sub_lt hx hε
  exact ⟨(q : ℝ), ⟨q, hq, rfl⟩, hlt⟩

/-- The closure of the real image of `Rat.dyadicUnitIoc` equals `Set.Icc (0 : ℝ) 1`. -/
theorem closure_dyadicUnitIoc_real_eq_Icc :
    closure (((↑) : ℚ → ℝ) '' Rat.dyadicUnitIoc) = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr
    (dyadicUnitIoc_real_subset_Ioc.trans Set.Ioc_subset_Icc_self)) ?_
  rw [← closure_dyadicUnitOpen_real_eq_Icc]
  exact closure_mono dyadicUnitOpen_real_subset_dyadicUnitIoc_real

private lemma dense_ratSet_in_interval {S : Set ℚ} {I : Set ℝ}
    (hsub : ((↑) : ℚ → ℝ) '' S ⊆ I) (hI : I ⊆ Set.Icc (0 : ℝ) 1)
    (hclos : closure (((↑) : ℚ → ℝ) '' S) = Set.Icc (0 : ℝ) 1) :
    Dense {x : I | ∃ q ∈ S, (q : ℝ) = x} := by
  rw [Subtype.dense_iff]
  intro x hx
  have himg : ((↑) : ℚ → ℝ) '' S ⊆
      ((↑) : I → ℝ) '' {y : I | ∃ q ∈ S, (q : ℝ) = y} := by
    rintro r ⟨q, hq, rfl⟩
    exact ⟨⟨(q : ℝ), hsub ⟨q, hq, rfl⟩⟩, ⟨q, hq, rfl⟩, rfl⟩
  exact closure_mono himg (hclos.symm ▸ hI hx)

/-- `Rat.dyadicUnitOpen` is dense in the subtype `Set.Ioo (0 : ℝ) 1`. -/
theorem dyadicUnitOpen_denseIn_realIoo :
    Dense {x : Set.Ioo (0 : ℝ) 1 | ∃ q ∈ Rat.dyadicUnitOpen, (q : ℝ) = x} :=
  dense_ratSet_in_interval dyadicUnitOpen_real_subset_Ioo Set.Ioo_subset_Icc_self
    closure_dyadicUnitOpen_real_eq_Icc

/-- `Rat.dyadicUnitIoc` is dense in the subtype `Set.Ioc (0 : ℝ) 1`. -/
theorem dyadicUnitIoc_denseIn_realIoc :
    Dense {x : Set.Ioc (0 : ℝ) 1 | ∃ q ∈ Rat.dyadicUnitIoc, (q : ℝ) = x} :=
  dense_ratSet_in_interval dyadicUnitIoc_real_subset_Ioc Set.Ioc_subset_Icc_self
    closure_dyadicUnitIoc_real_eq_Icc

/-- `Rat.dyadicUnitOpen` is also dense in the half-open subtype `Set.Ioc (0 : ℝ) 1`. -/
theorem dyadicUnitOpen_denseIn_realIoc :
    Dense {x : Set.Ioc (0 : ℝ) 1 | ∃ q ∈ Rat.dyadicUnitOpen, (q : ℝ) = x} :=
  dense_ratSet_in_interval (dyadicUnitOpen_real_subset_Ioo.trans Set.Ioo_subset_Ioc_self)
    Set.Ioc_subset_Icc_self closure_dyadicUnitOpen_real_eq_Icc

/-! ### Midpoint and dyadic convexity closure -/

/-- `Rat.dyadicUnitOpen` is closed under taking midpoints. -/
theorem dyadicUnitOpen_midpoint_mem {q r : ℚ}
    (hq : q ∈ Rat.dyadicUnitOpen) (hr : r ∈ Rat.dyadicUnitOpen) :
    (q + r) / 2 ∈ Rat.dyadicUnitOpen := by
  rw [show (q + r) / 2 = q / 2 + r / 2 by ring]
  exact Rat.add_mem_dyadicUnitOpen (Rat.div_two_mem_dyadicUnitOpen hq)
    (Rat.div_two_mem_dyadicUnitOpen hr)
    (by linarith [Rat.lt_one_of_mem_dyadicUnitOpen hq, Rat.lt_one_of_mem_dyadicUnitOpen hr])

/-- `Rat.dyadicUnitIoc` is closed under taking midpoints. -/
theorem dyadicUnitIoc_midpoint_mem {q r : ℚ}
    (hq : q ∈ Rat.dyadicUnitIoc) (hr : r ∈ Rat.dyadicUnitIoc) :
    (q + r) / 2 ∈ Rat.dyadicUnitIoc := by
  have hhalf : (1 : ℚ) / 2 ∈ Rat.dyadicUnitOpen := by
    simpa using Rat.one_div_two_pow_mem_dyadicUnitOpen (n := 1) Nat.one_pos
  rcases Rat.mem_dyadicUnitIoc.mp hq with hqo | rfl <;>
    rcases Rat.mem_dyadicUnitIoc.mp hr with hro | rfl
  · exact Rat.mem_dyadicUnitIoc_of_mem_dyadicUnitOpen
      (dyadicUnitOpen_midpoint_mem hqo hro)
  · rw [show (q + 1) / 2 = q / 2 + 1 / 2 by ring]
    exact Rat.mem_dyadicUnitIoc_of_mem_dyadicUnitOpen (Rat.add_mem_dyadicUnitOpen
      (Rat.div_two_mem_dyadicUnitOpen hqo) hhalf
        (by linarith [Rat.lt_one_of_mem_dyadicUnitOpen hqo]))
  · rw [show (1 + r) / 2 = 1 / 2 + r / 2 by ring]
    exact Rat.mem_dyadicUnitIoc_of_mem_dyadicUnitOpen (Rat.add_mem_dyadicUnitOpen
      hhalf (Rat.div_two_mem_dyadicUnitOpen hro)
        (by linarith [Rat.lt_one_of_mem_dyadicUnitOpen hro]))
  · rw [show ((1 : ℚ) + 1) / 2 = 1 by norm_num]; exact Rat.one_mem_dyadicUnitIoc

/-- `Rat.dyadicUnitOpen` is closed under dyadic convex combinations with weights in
`Rat.dyadicUnitOpen`. -/
theorem dyadicUnitOpen_dyadicConvex_mem {q r w : ℚ}
    (hq : q ∈ Rat.dyadicUnitOpen) (hr : r ∈ Rat.dyadicUnitOpen) (hw : w ∈ Rat.dyadicUnitOpen) :
    (1 - w) * q + w * r ∈ Rat.dyadicUnitOpen := by
  have h1w := Rat.one_sub_mem_dyadicUnitOpen hw
  refine Rat.add_mem_dyadicUnitOpen
    (Rat.mul_mem_dyadicUnitOpen h1w hq) (Rat.mul_mem_dyadicUnitOpen hw hr) ?_
  nlinarith [Rat.pos_of_mem_dyadicUnitOpen hw, Rat.pos_of_mem_dyadicUnitOpen h1w,
    Rat.lt_one_of_mem_dyadicUnitOpen hq, Rat.lt_one_of_mem_dyadicUnitOpen hr]

/-- `Rat.dyadicUnitOpen` is closed under dyadic convex combinations with weights in
`Rat.dyadicUnitIoc`. -/
theorem dyadicUnitOpen_dyadicConvex_mem_of_mem_dyadicUnitIoc {q r w : ℚ}
    (hq : q ∈ Rat.dyadicUnitOpen) (hr : r ∈ Rat.dyadicUnitOpen) (hw : w ∈ Rat.dyadicUnitIoc) :
    (1 - w) * q + w * r ∈ Rat.dyadicUnitOpen := by
  rcases Rat.mem_dyadicUnitIoc.mp hw with hwo | rfl
  · exact dyadicUnitOpen_dyadicConvex_mem hq hr hwo
  · simpa using hr

/-- `Rat.dyadicUnitIoc` is closed under dyadic convex combinations with weights in
`Rat.dyadicUnitIoc`. -/
theorem dyadicUnitIoc_dyadicConvex_mem {q r w : ℚ}
    (hq : q ∈ Rat.dyadicUnitIoc) (hr : r ∈ Rat.dyadicUnitIoc) (hw : w ∈ Rat.dyadicUnitIoc) :
    (1 - w) * q + w * r ∈ Rat.dyadicUnitIoc := by
  rcases Rat.mem_dyadicUnitIoc.mp hw with hwo | rfl
  · have h1w := Rat.one_sub_mem_dyadicUnitOpen hwo
    rcases Rat.mem_dyadicUnitIoc.mp hq with hqo | rfl <;>
      rcases Rat.mem_dyadicUnitIoc.mp hr with hro | rfl
    · exact Rat.mem_dyadicUnitIoc_of_mem_dyadicUnitOpen
        (dyadicUnitOpen_dyadicConvex_mem hqo hro hwo)
    · exact Rat.mem_dyadicUnitIoc_of_mem_dyadicUnitOpen (Rat.add_mem_dyadicUnitOpen
        (Rat.mul_mem_dyadicUnitOpen h1w hqo) (by simpa using hwo)
        (by nlinarith [Rat.pos_of_mem_dyadicUnitOpen h1w, Rat.lt_one_of_mem_dyadicUnitOpen hqo]))
    · exact Rat.mem_dyadicUnitIoc_of_mem_dyadicUnitOpen (Rat.add_mem_dyadicUnitOpen
        (by simpa using h1w) (Rat.mul_mem_dyadicUnitOpen hwo hro)
        (by nlinarith [Rat.pos_of_mem_dyadicUnitOpen hwo, Rat.lt_one_of_mem_dyadicUnitOpen hro]))
    · rw [show (1 - w) * (1 : ℚ) + w * (1 : ℚ) = 1 by ring]; exact Rat.one_mem_dyadicUnitIoc
  · simpa using hr

/-- Midpoint binary operation on the subtype `Rat.dyadicUnitOpen`. -/
def dyadicUnitMidpoint (x y : Rat.dyadicUnitOpen) : Rat.dyadicUnitOpen :=
  ⟨((x : ℚ) + (y : ℚ)) / 2, dyadicUnitOpen_midpoint_mem x.2 y.2⟩

/-- Underlying rational value of `dyadicUnitMidpoint`. -/
@[simp, grind =]
theorem val_dyadicUnitMidpoint (x y : Rat.dyadicUnitOpen) :
    ((dyadicUnitMidpoint x y : Rat.dyadicUnitOpen) : ℚ) = ((x : ℚ) + (y : ℚ)) / 2 := by rfl

/-- Commutativity of `dyadicUnitMidpoint`. -/
theorem dyadicUnitMidpoint_comm (x y : Rat.dyadicUnitOpen) :
    dyadicUnitMidpoint x y = dyadicUnitMidpoint y x := by ext; simp [add_comm]

/-- Idempotence of `dyadicUnitMidpoint`. -/
@[simp, grind =]
theorem dyadicUnitMidpoint_self (x : Rat.dyadicUnitOpen) :
    dyadicUnitMidpoint x x = x := by ext; simp

end PaperLib
end
