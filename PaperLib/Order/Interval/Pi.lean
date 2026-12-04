/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Interval.Set.ProjIcc

import TauCeti.Order.Interval.Set.Pi

/-!
# Coordinate Hyperplane Splits and Clamping Projections in Product Orders

Coordinate hyperplane cuts and degenerate slice faces of Cartesian boxes `Set.Icc` in product
orders, together with the coordinatewise clamping projection `Set.projIccPi` onto a nonempty
product box `[a, b]`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Set.projIccPi`: coordinatewise clamping projection from `∀ i, π i` onto `Set.Icc a b`.

## Main results

- **Coordinate hyperplane cuts and box covers**:
  `Set.Icc_update_left_eq_inter`, `Set.Icc_update_right_eq_inter`,
  `Set.Icc_update_left_subset`, `Set.Icc_update_right_subset`,
  `Set.Icc_update_right_inter_update_left`, `Set.disjoint_Icc_inter_lt_update_left`,
  `Set.Icc_update_left_right_eq_slice`, `Set.Icc_update_right_union_update_left`,
  `Set.Icc_inter_lt_union_update_left`.
- **Product-box clamping properties**:
  `Set.projIccPi_def`, `Set.coe_projIccPi_apply`, `Set.projIccPi_left`, `Set.projIccPi_right`,
  `Set.projIccPi_of_mem`, `Set.projIccPi_val`, `Set.projIccPi_surjective`,
  `Set.monotone_projIccPi`, `Set.projIccPi_comp_coe_projIccPi`, `Set.coe_projIccPi_update`.
- **Non-vacuity witness**: `Set.projIccPi_fin_two_int_nonvacuous` on `Fin 2 → ℤ`.

## References

- S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), Cambridge University Press,
  doi:10.1017/cbo9780511804441.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces* (2017), Springer, doi:10.1007/978-3-319-48311-5.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order* (2nd ed., 2002),
  Cambridge University Press, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.

## Tags

product order, Cartesian box, interval projection, hyperplane cut, retraction
-/

public section

namespace Set

section BoxSplitPreorder

variable {ι : Type*} {π : ι → Type*} [DecidableEq ι] [∀ i, Preorder (π i)]

/-- Updating the lower endpoint of a Cartesian box `Set.Icc a b` at coordinate `i` to `s ≥ a i`
cuts out the half-space `{x | s ≤ x i}` inside `Set.Icc a b`. -/
theorem Icc_update_left_eq_inter {a b : ∀ i, π i} {i : ι} {s : π i} (has : a i ≤ s) :
    Icc (Function.update a i s) b = Icc a b ∩ {x | s ≤ x i} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_Icc_update_left hx.1 hx.2⟩
  obtain ⟨hsx, hrest⟩ := update_le_iff.1 hx.1
  refine ⟨⟨fun j ↦ ?_, hx.2⟩, hsx⟩
  rcases eq_or_ne j i with rfl | hji
  · exact has.trans hsx
  · exact hrest j hji

/-- Updating the upper endpoint of a Cartesian box `Set.Icc a b` at coordinate `i` to `s ≤ b i`
cuts out the half-space `{x | x i ≤ s}` inside `Set.Icc a b`. -/
theorem Icc_update_right_eq_inter {a b : ∀ i, π i} {i : ι} {s : π i} (hsb : s ≤ b i) :
    Icc a (Function.update b i s) = Icc a b ∩ {x | x i ≤ s} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_Icc_update_right hx.1 hx.2⟩
  obtain ⟨hxs, hrest⟩ := le_update_iff.1 hx.2
  refine ⟨⟨hx.1, fun j ↦ ?_⟩, hxs⟩
  rcases eq_or_ne j i with rfl | hji
  · exact hxs.trans hsb
  · exact hrest j hji

/-- Raising the `i`-th lower endpoint of `Set.Icc a b` to `s ≥ a i` yields a subbox of
`Set.Icc a b`. -/
theorem Icc_update_left_subset {a b : ∀ i, π i} {i : ι} {s : π i} (has : a i ≤ s) :
    Icc (Function.update a i s) b ⊆ Icc a b :=
  Icc_update_left_eq_inter has ▸ inter_subset_left

/-- Lowering the `i`-th upper endpoint of `Set.Icc a b` to `s ≤ b i` yields a subbox of
`Set.Icc a b`. -/
theorem Icc_update_right_subset {a b : ∀ i, π i} {i : ι} {s : π i} (hsb : s ≤ b i) :
    Icc a (Function.update b i s) ⊆ Icc a b :=
  Icc_update_right_eq_inter hsb ▸ inter_subset_left

/-- For `s ∈ Set.Icc (a i) (b i)`, the intersection of the lower and upper cut subboxes along
coordinate `i` equals the doubly updated subbox
`Set.Icc (Function.update a i s) (Function.update b i s)`. -/
theorem Icc_update_right_inter_update_left {a b : ∀ i, π i} {i : ι} {s : π i}
    (hs : s ∈ Icc (a i) (b i)) :
    Icc a (Function.update b i s) ∩ Icc (Function.update a i s) b =
      Icc (Function.update a i s) (Function.update b i s) := by
  ext x
  rw [Icc_update_right_eq_inter hs.2, Icc_update_left_eq_inter hs.1]
  refine ⟨fun ⟨⟨hxab, hxs⟩, _, hsx⟩ ↦ ⟨update_le_iff.2 ⟨hsx, fun j _ ↦ hxab.1 j⟩,
    le_update_iff.2 ⟨hxs, fun j _ ↦ hxab.2 j⟩⟩, fun hx ↦ ?_⟩
  obtain ⟨hsx, hlow⟩ := update_le_iff.1 hx.1
  obtain ⟨hxs, hup⟩ := le_update_iff.1 hx.2
  have hmem : x ∈ Icc a b := ⟨fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · exact hs.1.trans hsx
    · exact hlow j hji, fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · exact hxs.trans hs.2
    · exact hup j hji⟩
  exact ⟨⟨hmem, hxs⟩, hmem, hsx⟩

/-- The strict lower cut `{x ∈ Set.Icc a b | x i < s}` and the upper subbox
`Set.Icc (Function.update a i s) b` are disjoint. -/
theorem disjoint_Icc_inter_lt_update_left {a b : ∀ i, π i} {i : ι} {s : π i} :
    Disjoint {x ∈ Icc a b | x i < s} (Icc (Function.update a i s) b) :=
  disjoint_left.2 fun _ hx₁ hx₂ ↦ hx₁.2.not_ge (update_le_iff.1 hx₂.1).1

/-- When coordinate `π i` is partially ordered inside a product of preorders, for
`s ∈ Set.Icc (a i) (b i)` the doubly updated box
`Set.Icc (Function.update a i s) (Function.update b i s)` is the coordinate slice
`{x ∈ Set.Icc a b | x i = s}`. -/
theorem Icc_update_left_right_eq_slice {a b : ∀ j, π j} {i : ι} [Std.IsPartialOrder (π i)]
    {s : π i} (hs : s ∈ Icc (a i) (b i)) :
    Icc (Function.update a i s) (Function.update b i s) = {x ∈ Icc a b | x i = s} := by
  rw [← Icc_update_right_inter_update_left hs, Icc_update_right_eq_inter hs.2,
    Icc_update_left_eq_inter hs.1]
  ext x
  exact ⟨fun ⟨⟨hx, hxs⟩, _, hsx⟩ ↦ ⟨hx, Std.le_antisymm hxs hsx⟩,
    fun ⟨hx, hxs⟩ ↦ ⟨⟨hx, hxs ▸ le_rfl⟩, hx, hxs ▸ le_rfl⟩⟩

/-- When coordinate `π i` is linearly ordered inside a product of preorders, cutting `Set.Icc a b`
at any `s ∈ Set.Icc (a i) (b i)` covers the entire box `Set.Icc a b`. -/
theorem Icc_update_right_union_update_left {a b : ∀ j, π j} {i : ι} [Std.IsLinearOrder (π i)]
    {s : π i} (hs : s ∈ Icc (a i) (b i)) :
    Icc a (Function.update b i s) ∪ Icc (Function.update a i s) b = Icc a b := by
  refine Subset.antisymm (union_subset (Icc_update_right_subset hs.2) (Icc_update_left_subset hs.1))
    fun x hx ↦ ?_
  rcases Std.le_total (a := x i) (b := s) with hxs | hsx
  · exact Or.inl (mem_Icc_update_right hx hxs)
  · exact Or.inr (mem_Icc_update_left hx hsx)

/-- When coordinate `π i` is linearly ordered inside a product of preorders, the strict lower cut
`{x ∈ Set.Icc a b | x i < s}` and the closed upper subbox `Set.Icc (Function.update a i s) b`
cover `Set.Icc a b` whenever `a i ≤ s`. -/
theorem Icc_inter_lt_union_update_left {a b : ∀ j, π j} {i : ι} [Std.IsLinearOrder (π i)]
    {s : π i} (has : a i ≤ s) :
    {x ∈ Icc a b | x i < s} ∪ Icc (Function.update a i s) b = Icc a b := by
  refine Subset.antisymm (union_subset (fun _ hx ↦ hx.1) (Icc_update_left_subset has))
    fun x hx ↦ ?_
  by_cases hsx : s ≤ x i
  · exact Or.inr (mem_Icc_update_left hx hsx)
  · exact Or.inl ⟨hx, lt_of_le_not_ge ((Std.le_total (a := x i) (b := s)).resolve_right hsx) hsx⟩

end BoxSplitPreorder

section ProjIccPi

variable {ι : Type*} {π : ι → Type*} [∀ i, LinearOrder (π i)]

/-- Coordinatewise clamping projection of a product space `∀ i, π i` onto the closed box
`Set.Icc a b` (`a ≤ b`). -/
@[expose] def projIccPi (a b : ∀ i, π i) (h : a ≤ b) (x : ∀ i, π i) : Icc a b :=
  ⟨fun i ↦ projIcc (a i) (b i) (h i) (x i),
    fun i ↦ (projIcc (a i) (b i) (h i) (x i)).2.1,
    fun i ↦ (projIcc (a i) (b i) (h i) (x i)).2.2⟩

/-- Explicit subtype constructor formula for `Set.projIccPi`. -/
theorem projIccPi_def (a b : ∀ i, π i) (h : a ≤ b) (x : ∀ i, π i) :
    projIccPi a b h x =
      ⟨fun i ↦ projIcc (a i) (b i) (h i) (x i),
        fun i ↦ (projIcc (a i) (b i) (h i) (x i)).2.1,
        fun i ↦ (projIcc (a i) (b i) (h i) (x i)).2.2⟩ :=
  rfl

/-- Evaluating `Set.projIccPi a b h x` at coordinate `i` yields `Set.projIcc (a i) (b i) (h i)
(x i)`. -/
@[simp, grind =]
theorem coe_projIccPi_apply (a b : ∀ i, π i) (h : a ≤ b) (x : ∀ i, π i) (i : ι) :
    (projIccPi a b h x : ∀ i, π i) i = projIcc (a i) (b i) (h i) (x i) :=
  rfl

/-- `Set.projIccPi a b h` sends the lower corner `a` to `a`. -/
@[simp]
theorem projIccPi_left {a b : ∀ i, π i} (h : a ≤ b) :
    projIccPi a b h a = ⟨a, left_mem_Icc.2 h⟩ :=
  Subtype.ext <| funext fun i ↦ congrArg Subtype.val (projIcc_left (h i))

/-- `Set.projIccPi a b h` sends the upper corner `b` to `b`. -/
@[simp]
theorem projIccPi_right {a b : ∀ i, π i} (h : a ≤ b) :
    projIccPi a b h b = ⟨b, right_mem_Icc.2 h⟩ :=
  Subtype.ext <| funext fun i ↦ congrArg Subtype.val (projIcc_right (h i))

/-- `Set.projIccPi a b h` fixes every vector `x ∈ Set.Icc a b`. -/
theorem projIccPi_of_mem {a b : ∀ i, π i} (h : a ≤ b) {x : ∀ i, π i} (hx : x ∈ Icc a b) :
    projIccPi a b h x = ⟨x, hx⟩ :=
  Subtype.ext <| funext fun i ↦ congrArg Subtype.val (projIcc_of_mem (h i) ⟨hx.1 i, hx.2 i⟩)

/-- `Set.projIccPi a b h` is a retraction onto the subtype `Set.Icc a b`. -/
@[simp]
theorem projIccPi_val {a b : ∀ i, π i} (h : a ≤ b) (x : Icc a b) :
    projIccPi a b h x = x :=
  projIccPi_of_mem h x.2

/-- `Set.projIccPi a b h` is surjective onto `Set.Icc a b`. -/
theorem projIccPi_surjective {a b : ∀ i, π i} (h : a ≤ b) :
    Function.Surjective (projIccPi a b h) :=
  fun x ↦ ⟨x, projIccPi_val h x⟩

/-- `Set.projIccPi a b h` is monotone with respect to the coordinatewise order. -/
theorem monotone_projIccPi {a b : ∀ i, π i} (h : a ≤ b) :
    Monotone (projIccPi a b h) :=
  fun _ _ hxy i ↦ monotone_projIcc (h i) (hxy i)

/-- Projecting coordinatewise first onto `Set.Icc a₁ b₁` and then onto a nested subbox
`Set.Icc a₂ b₂` (`a₁ ≤ a₂` and `b₂ ≤ b₁`) equals projecting directly onto `Set.Icc a₂ b₂`. -/
@[simp]
theorem projIccPi_comp_coe_projIccPi {a₁ b₁ a₂ b₂ : ∀ i, π i} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) (x : ∀ i, π i) :
    projIccPi a₂ b₂ h₂ (projIccPi a₁ b₁ h₁ x) = projIccPi a₂ b₂ h₂ x := by
  ext i
  simp only [coe_projIccPi_apply]
  rcases le_total (b₂ i) (x i) with hbx | hxb
  · have hb' : b₂ i ≤ (projIcc (a₁ i) (b₁ i) (h₁ i) (x i) : π i) :=
      (le_min (hb i) hbx).trans (le_max_right (a₁ i) (min (b₁ i) (x i)))
    rw [projIcc_of_right_le (h₂ i) hb', projIcc_of_right_le (h₂ i) hbx]
  · rcases le_total (x i) (a₂ i) with hxa | hax
    · have ha' : (projIcc (a₁ i) (b₁ i) (h₁ i) (x i) : π i) ≤ a₂ i :=
        max_le (ha i) ((min_le_right (b₁ i) (x i)).trans hxa)
      rw [projIcc_of_le_left (h₂ i) ha', projIcc_of_le_left (h₂ i) hxa]
    · rw [projIcc_of_mem (h₁ i) ⟨(ha i).trans hax, hxb.trans (hb i)⟩]

/-- `Set.projIccPi a b h` commutes with single-coordinate updates `Function.update`. -/
theorem coe_projIccPi_update [DecidableEq ι] {a b : ∀ i, π i} (h : a ≤ b) (x : ∀ i, π i)
    (i : ι) (s : π i) :
    (projIccPi a b h (Function.update x i s) : ∀ j, π j) =
      Function.update (projIccPi a b h x : ∀ j, π j) i (projIcc (a i) (b i) (h i) s) := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp only [coe_projIccPi_apply, Function.update_self]
  · simp only [coe_projIccPi_apply, Function.update_of_ne hji]

end ProjIccPi

/-- Concrete witness on `Fin 2 → ℤ` verifying proper coordinate hyperplane cuts and exterior
clamping vs. interior fixed points for `Set.projIccPi`. -/
theorem projIccPi_fin_two_int_nonvacuous :
    Nontrivial (Fin 2 → ℤ) ∧
      ∃ (a b : Fin 2 → ℤ) (h : a ≤ b) (s : ℤ) (x z : Fin 2 → ℤ),
        s ∈ Icc (a 0) (b 0) ∧
          a ∈ Icc a (Function.update b 0 s) ∧
          a ∉ Icc (Function.update a 0 s) b ∧
          b ∈ Icc (Function.update a 0 s) b ∧
          b ∉ Icc a (Function.update b 0 s) ∧
          x ∉ Icc a b ∧
          (projIccPi a b h x : Fin 2 → ℤ) ∈ Icc a b ∧
          (projIccPi a b h x : Fin 2 → ℤ) ≠ x ∧
          z ∈ Icc a b ∧
          (projIccPi a b h z : Fin 2 → ℤ) = z := by
  have h04 : (0 : ℤ) ≤ 4 := by decide
  have h02 : (0 : ℤ) ≤ 2 := by decide
  have h24 : (2 : ℤ) ≤ 4 := by decide
  have hm30 : (-3 : ℤ) ≤ 0 := by decide
  have hab : (fun _ : Fin 2 ↦ (0 : ℤ)) ≤ fun _ ↦ 4 := fun _ ↦ h04
  have hne : (fun _ : Fin 2 ↦ (0 : ℤ)) ≠ fun _ ↦ 4 := fun h ↦
    absurd (congrFun h 0) (by decide)
  have hzb : (fun _ : Fin 2 ↦ (2 : ℤ)) ∈ Icc (fun _ ↦ 0) (fun _ ↦ 4) :=
    ⟨fun _ ↦ h02, fun _ ↦ h24⟩
  refine ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 4, hne⟩⟩, fun _ ↦ 0, fun _ ↦ 4, hab, 2,
    Function.update (fun _ ↦ (2 : ℤ)) 0 (-3), fun _ ↦ 2, ⟨h02, h24⟩, ?_, ?_, ?_, ?_, ?_,
    (projIccPi _ _ hab _).2, ?_, hzb, congrArg Subtype.val (projIccPi_of_mem hab hzb)⟩
  · exact mem_Icc_update_right (left_mem_Icc.2 hab) h02
  · intro ha_mem
    exact absurd (update_le_iff.1 ha_mem.1).1 (by decide)
  · exact mem_Icc_update_left (right_mem_Icc.2 hab) h24
  · intro hb_mem
    exact absurd (le_update_iff.1 hb_mem.2).1 (by decide)
  · intro hx_mem
    have h0m3 : (0 : ℤ) ≤ -3 := by simpa only [Function.update_self] using hx_mem.1 0
    exact absurd h0m3 (by decide)
  · intro hpx
    have h0 := congrFun hpx 0
    have hclamp :
        (projIccPi (fun _ : Fin 2 ↦ (0 : ℤ)) (fun _ ↦ 4) hab
          (Function.update (fun _ ↦ (2 : ℤ)) 0 (-3)) : Fin 2 → ℤ) 0 = 0 := by
      simp only [coe_projIccPi_apply, Function.update_self]
      exact congrArg Subtype.val (projIcc_of_le_left h04 hm30)
    rw [hclamp, Function.update_self] at h0
    exact absurd h0 (by decide)

end Set
