/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

import Mathlib.Tactic.Ring

/-!
# Unstable Steinberg Perfectness, Centrality of Symbols, and Field Steinberg Relations

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
unstable perfectness, symbol centrality, bimultiplicativity, and field Steinberg relations for the
rank-`N` Steinberg group `PureSteinberg N R` and elementary subgroup `elemSubgroup N R`, following
J. Milnor (*Introduction to Algebraic K-Theory*, §5 and §9):

1. **Unstable Perfectness (`3 ≤ N`)**: `pureSteinberg_commutator_top` and
   `elemSubgroup_commutator_top`.
2. **Kernel Membership and Rank-`4` Centrality**: `pureSymElem_mem_ker` (`3 ≤ N`) and
   `pureSymElem_mem_center` (`4 ≤ N`).
3. **Multiplicative Torus Defect, Bimultiplicativity, and Steinberg Relation (`4 ≤ N`)**:
   `pureSymElem_eq_defect`, `pureSymElem_mul_left`, `pureSymElem_mul_right`, and
   `pureSymElem_one_sub`.
-/

public noncomputable section

open scoped commutatorElement
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCentralSymbol

universe u

/-! ### 1. Defining Relations and Generator Induction on `PureSteinberg N R` -/

private theorem weylSteinberg_eq {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (u : Rˣ) :
    weylSteinberg N R hij u =
      steinbergGenOf N R hij (u : R) *
        steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R)) *
        steinbergGenOf N R hij (u : R) :=
  rfl

private theorem diagSteinberg_eq {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (u : Rˣ) :
    diagSteinberg N R hij u =
      weylSteinberg N R hij u * (weylSteinberg N R hij 1)⁻¹ :=
  rfl

private theorem pureSymElem_eq {N : ℕ} (hN : 3 ≤ N) (R : Type u) [CommRing R] (u w : Rˣ)
    {h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩}
    {h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩} :
    pureSymElem hN R u w =
      ⁅diagSteinberg N R h01 u, diagSteinberg N R h02 w⁆ :=
  rfl

private theorem steinbergGenOf_add {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r s : R) :
    steinbergGenOf N R hij r * steinbergGenOf N R hij s = steinbergGenOf N R hij (r + s) := by
  have hmem :
      FreeGroup.of (SteinbergGen.mk i j hij r) * FreeGroup.of (SteinbergGen.mk i j hij s) *
        (FreeGroup.of (SteinbergGen.mk i j hij (r + s)))⁻¹ ∈ steinbergRels N R :=
    Or.inl (Or.inl ⟨i, j, hij, r, s, rfl⟩)
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  rw [map_mul] at heq
  exact heq

private theorem steinbergGenOf_zero {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) :
    steinbergGenOf N R hij 0 = 1 := by
  apply mul_left_cancel (a := steinbergGenOf N R hij 0)
  rw [steinbergGenOf_add, add_zero, mul_one]

private theorem steinbergGenOf_inv {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r : R) :
    (steinbergGenOf N R hij r)⁻¹ = steinbergGenOf N R hij (-r) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [steinbergGenOf_add, add_neg_cancel, steinbergGenOf_zero]

private theorem commute_steinbergGenOf {N : ℕ} {R : Type u} [CommRing R] {i j k l : Fin N}
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : R) :
    Commute (steinbergGenOf N R hij r) (steinbergGenOf N R hkl s) := by
  have hmem :
      ⁅FreeGroup.of (SteinbergGen.mk i j hij r),
        FreeGroup.of (SteinbergGen.mk k l hkl s)⁆ ∈ steinbergRels N R :=
    Or.inl (Or.inr ⟨i, j, k, l, hij, hkl, hjk, hil, r, s, rfl⟩)
  have heq := PresentedGroup.one_of_mem hmem
  rw [map_commutatorElement] at heq
  exact commutatorElement_eq_one_iff_commute.mp heq

private theorem commutator_steinbergGenOf {N : ℕ} {R : Type u} [CommRing R] {i j k : Fin N}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    ⁅steinbergGenOf N R hij r, steinbergGenOf N R hjk s⁆ =
      steinbergGenOf N R hik (r * s) := by
  have hmem :
      ⁅FreeGroup.of (SteinbergGen.mk i j hij r), FreeGroup.of (SteinbergGen.mk j k hjk s)⁆ *
        (FreeGroup.of (SteinbergGen.mk i k hik (r * s)))⁻¹ ∈ steinbergRels N R :=
    Or.inr ⟨i, j, k, hij, hjk, hik, r, s, rfl⟩
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  rw [map_commutatorElement] at heq
  exact heq

private theorem subgroup_eq_top_of_gen {N : ℕ} {R : Type u} [CommRing R]
    (H : Subgroup (PureSteinberg N R))
    (hgen : ∀ {i j : Fin N} (hij : i ≠ j) (r : R), steinbergGenOf N R hij r ∈ H) :
    H = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  refine PresentedGroup.generated_by (steinbergRels N R) H (fun g ↦ ?_) x
  have hg : PresentedGroup.of g = steinbergGenOf N R g.neIdx g.val := by
    cases g
    rfl
  rw [hg]
  exact hgen g.neIdx g.val

/-! ### 2. Clause 1: Perfectness of `PureSteinberg N R` and `elemSubgroup N R` (`3 ≤ N`) -/

private theorem exists_commutator_steinbergGenOf {N : ℕ} (hN : 3 ≤ N) {R : Type u} [CommRing R]
    {i j : Fin N} (hij : i ≠ j) (r : R) :
    ∃ (l : Fin N) (hil : i ≠ l) (hlj : l ≠ j),
      steinbergGenOf N R hij r =
        ⁅steinbergGenOf N R hil r, steinbergGenOf N R hlj 1⁆ := by
  have ⟨l, hil, hlj⟩ : ∃ l : Fin N, i ≠ l ∧ l ≠ j := by
    by_cases hi0 : i.1 = 0
    · by_cases hj1 : j.1 = 1
      · exact ⟨⟨2, by omega⟩, Fin.ne_of_val_ne (show i.1 ≠ 2 by omega),
          Fin.ne_of_val_ne (show 2 ≠ j.1 by omega)⟩
      · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (show i.1 ≠ 1 by omega),
          Fin.ne_of_val_ne (show 1 ≠ j.1 by omega)⟩
    · by_cases hj0 : j.1 = 0
      · by_cases hi1 : i.1 = 1
        · exact ⟨⟨2, by omega⟩, Fin.ne_of_val_ne (show i.1 ≠ 2 by omega),
            Fin.ne_of_val_ne (show 2 ≠ j.1 by omega)⟩
        · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (show i.1 ≠ 1 by omega),
            Fin.ne_of_val_ne (show 1 ≠ j.1 by omega)⟩
      · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (show i.1 ≠ 0 by omega),
          Fin.ne_of_val_ne (show 0 ≠ j.1 by omega)⟩
  refine ⟨l, hil, hlj, ?_⟩
  have hrel := commutator_steinbergGenOf (R := R) hil hlj hij r 1
  rw [mul_one] at hrel
  exact hrel.symm

/-- Unstable Steinberg perfectness `commutator (PureSteinberg N R) = ⊤` for `3 ≤ N`
(`\label{thm:gs-scs-perfect}`). -/
theorem pureSteinberg_commutator_top (R : Type u) [CommRing R] {N : ℕ} (hN : 3 ≤ N) :
    commutator (PureSteinberg N R) = ⊤ := by
  refine subgroup_eq_top_of_gen (commutator (PureSteinberg N R)) fun {i j} hij r ↦ ?_
  obtain ⟨l, hil, hlj, hrel⟩ := exists_commutator_steinbergGenOf hN hij r
  rw [hrel]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Elementary matrix subgroup perfectness `commutator (elemSubgroup N R) = ⊤` for `3 ≤ N`
(`\label{thm:gs-scs-perfect}`). -/
theorem elemSubgroup_commutator_top (R : Type u) [CommRing R] {N : ℕ} (hN : 3 ≤ N) :
    commutator (elemSubgroup N R) = ⊤ := by
  let π : PureSteinberg N R →* elemSubgroup N R := (steinbergToSpecial N R).rangeRestrict
  have htop : (⊤ : Subgroup (PureSteinberg N R)).map π = ⊤ :=
    Subgroup.map_top_of_surjective π (steinbergToSpecial N R).rangeRestrict_surjective
  calc
    commutator (elemSubgroup N R) =
        ⁅(⊤ : Subgroup (PureSteinberg N R)).map π, (⊤ : Subgroup (PureSteinberg N R)).map π⁆ := by
      rw [htop]
      rfl
    _ = (commutator (PureSteinberg N R)).map π := (Subgroup.map_commutator ⊤ ⊤ π).symm
    _ = ⊤ := by rw [pureSteinberg_commutator_top R hN, htop]

/-! ### 3. Weyl and Diagonal Conjugation on Off-Diagonal and Same-Root Generators -/

private theorem weylSteinberg_inv {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (u : Rˣ) :
    (weylSteinberg N R hij u)⁻¹ = weylSteinberg N R hij (-u) := by
  have h_inv_u : (-u)⁻¹ = -u⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
  have hneg_inv : (((-u)⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) := congrArg Units.val h_inv_u
  refine inv_eq_of_mul_eq_one_right ?_
  rw [weylSteinberg_eq, weylSteinberg_eq, hneg_inv, neg_neg, Units.val_neg]
  have hmid : steinbergGenOf N R hij (u : R) * steinbergGenOf N R hij (-(u : R)) = 1 := by
    rw [steinbergGenOf_add, add_neg_cancel, steinbergGenOf_zero]
  have hopp : steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R)) *
      steinbergGenOf N R hij.symm ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [steinbergGenOf_add, neg_add_cancel, steinbergGenOf_zero]
  calc
    steinbergGenOf N R hij (u : R) * steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R)) *
        steinbergGenOf N R hij (u : R) *
        (steinbergGenOf N R hij (-(u : R)) * steinbergGenOf N R hij.symm ((u⁻¹ : Rˣ) : R) *
          steinbergGenOf N R hij (-(u : R))) =
      steinbergGenOf N R hij (u : R) *
        (steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R)) *
          (steinbergGenOf N R hij (u : R) * steinbergGenOf N R hij (-(u : R))) *
          steinbergGenOf N R hij.symm ((u⁻¹ : Rˣ) : R)) *
        steinbergGenOf N R hij (-(u : R)) := by
      group
    _ = 1 := by
      rw [hmid, mul_one, hopp, mul_one, hmid]

private theorem diagSteinberg_one {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j) :
    diagSteinberg N R hij 1 = 1 := by
  rw [diagSteinberg_eq, mul_inv_cancel]

private theorem diagSteinberg_eq_mul_neg_one {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) (u : Rˣ) :
    diagSteinberg N R hij u = weylSteinberg N R hij u * weylSteinberg N R hij (-1) := by
  rw [diagSteinberg_eq, weylSteinberg_inv]

private theorem diagSteinberg_conj_expand {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) (u : Rˣ) (x : PureSteinberg N R) :
    diagSteinberg N R hij u * x * (diagSteinberg N R hij u)⁻¹ =
      weylSteinberg N R hij u *
        (weylSteinberg N R hij (-1) * x * (weylSteinberg N R hij (-1))⁻¹) *
        (weylSteinberg N R hij u)⁻¹ := by
  rw [diagSteinberg_eq_mul_neg_one]
  group

private theorem weyl_conj_disjoint {N : ℕ} {R : Type u} [CommRing R] {i j k l : Fin N}
    (hij : i ≠ j) (hkl : k ≠ l) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (u : Rˣ) (r : R) :
    weylSteinberg N R hij u * steinbergGenOf N R hkl r * (weylSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hkl r := by
  have hc₁ := commute_steinbergGenOf hij hkl hkj.symm hli.symm (u : R) r
  have hc₂ := commute_steinbergGenOf hij.symm hkl hki.symm hlj.symm (-((u⁻¹ : Rˣ) : R)) r
  have hcomm : Commute (weylSteinberg N R hij u) (steinbergGenOf N R hkl r) := by
    rw [weylSteinberg_eq]
    exact (hc₁.mul_left hc₂).mul_left hc₁
  rw [hcomm.eq, mul_inv_cancel_right]

private theorem weyl_conj_right_left {N : ℕ} {R : Type u} [CommRing R] {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (u : Rˣ) (r : R) :
    weylSteinberg N R hij u * steinbergGenOf N R hjl r * (weylSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hil ((u : R) * r) := by
  set x := steinbergGenOf N R hij (u : R)
  set y := steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R))
  set z := steinbergGenOf N R hjl r
  set t := steinbergGenOf N R hil ((u : R) * r)
  have hconj : ∀ a b : PureSteinberg N R, a * b * a⁻¹ = ⁅a, b⁆ * b := fun a b ↦ by
    rw [commutatorElement_def]
    group
  have hxz : x * z * x⁻¹ = t * z := by
    rw [hconj, commutator_steinbergGenOf hij hjl hil]
  have hyt : y * t * y⁻¹ = z⁻¹ * t := by
    have hmul : (-((u⁻¹ : Rˣ) : R)) * ((u : R) * r) = -r := by
      rw [← mul_assoc, neg_mul, Units.inv_mul, neg_one_mul]
    rw [hconj, commutator_steinbergGenOf hij.symm hil hjl, hmul, ← steinbergGenOf_inv]
  have hyz := commute_steinbergGenOf hij.symm hjl hij hjl (-((u⁻¹ : Rˣ) : R)) r
  have htz := commute_steinbergGenOf hil hjl hjl.symm hil ((u : R) * r) r
  have hxt := commute_steinbergGenOf hij hil hij.symm hil (u : R) ((u : R) * r)
  rw [weylSteinberg_eq]
  calc
    (x * y * x) * z * (x * y * x)⁻¹ = x * (y * (x * z * x⁻¹) * y⁻¹) * x⁻¹ := by group
    _ = x * ((y * t * y⁻¹) * (y * z * y⁻¹)) * x⁻¹ := by
      rw [hxz]
      group
    _ = x * t * x⁻¹ := by
      rw [hyt, hyz.eq, mul_inv_cancel_right, mul_assoc z⁻¹, htz.eq, inv_mul_cancel_left]
    _ = t := by rw [hxt.eq, mul_inv_cancel_right]

private theorem weyl_conj_left_left {N : ℕ} {R : Type u} [CommRing R] {i j l : Fin N}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (u : Rˣ) (r : R) :
    weylSteinberg N R hij u * steinbergGenOf N R hil r * (weylSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hjl (-((u⁻¹ : Rˣ) : R) * r) := by
  have hback := weyl_conj_right_left hij hjl hil (-u) (-((u⁻¹ : Rˣ) : R) * r)
  have hmul : ((-u : Rˣ) : R) * (-((u⁻¹ : Rˣ) : R) * r) = r := by
    rw [Units.val_neg, ← mul_assoc, neg_mul_neg, Units.mul_inv, one_mul]
  rw [hmul, ← weylSteinberg_inv hij u, inv_inv] at hback
  rw [← hback]
  group

private theorem weyl_conj_right_right {N : ℕ} {R : Type u} [CommRing R] {i j k : Fin N}
    (hij : i ≠ j) (hkj : k ≠ j) (hki : k ≠ i) (u : Rˣ) (r : R) :
    weylSteinberg N R hij u * steinbergGenOf N R hkj r * (weylSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hki (r * ((u⁻¹ : Rˣ) : R)) := by
  set x := steinbergGenOf N R hij (u : R)
  set y := steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R))
  set z := steinbergGenOf N R hkj r
  set t := steinbergGenOf N R hki (r * ((u⁻¹ : Rˣ) : R))
  have hconj : ∀ a b : PureSteinberg N R, a * b * a⁻¹ = ⁅b, a⁆⁻¹ * b := fun a b ↦ by
    rw [← commutatorElement_inv, commutatorElement_def]
    group
  have hxz := commute_steinbergGenOf hij hkj hkj.symm hij (u : R) r
  have hyz : y * z * y⁻¹ = t * z := by
    rw [hconj, commutator_steinbergGenOf hkj hij.symm hki, steinbergGenOf_inv, mul_neg, neg_neg]
  have hxt : x * t * x⁻¹ = z⁻¹ * t := by
    have hmul : (r * ((u⁻¹ : Rˣ) : R)) * (u : R) = r := by rw [mul_assoc, Units.inv_mul, mul_one]
    rw [hconj, commutator_steinbergGenOf hki hij hkj, hmul]
  have htz := commute_steinbergGenOf hki hkj hki.symm hkj (r * ((u⁻¹ : Rˣ) : R)) r
  rw [weylSteinberg_eq]
  calc
    (x * y * x) * z * (x * y * x)⁻¹ = x * (y * (x * z * x⁻¹) * y⁻¹) * x⁻¹ := by group
    _ = x * (t * z) * x⁻¹ := by rw [hxz.eq, mul_inv_cancel_right, hyz]
    _ = (x * t * x⁻¹) * (x * z * x⁻¹) := by group
    _ = (z⁻¹ * t) * z := by rw [hxt, hxz.eq, mul_inv_cancel_right]
    _ = t := by rw [mul_assoc, htz.eq, inv_mul_cancel_left]

private theorem weyl_conj_left_right {N : ℕ} {R : Type u} [CommRing R] {i j k : Fin N}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (u : Rˣ) (r : R) :
    weylSteinberg N R hij u * steinbergGenOf N R hki r * (weylSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hkj (-(r * (u : R))) := by
  have h_inv_u : (-u)⁻¹ = -u⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
  have hneg_inv : (((-u)⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) := congrArg Units.val h_inv_u
  have hback := weyl_conj_right_right hij hkj hki (-u) (-(r * (u : R)))
  have hmul : -(r * (u : R)) * (((-u)⁻¹ : Rˣ) : R) = r := by
    rw [hneg_inv, neg_mul_neg, mul_assoc, Units.mul_inv, mul_one]
  rw [hmul, ← weylSteinberg_inv hij u, inv_inv] at hback
  rw [← hback]
  group

private theorem weyl_conj_same {N : ℕ} (hN : 3 ≤ N) {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) (u : Rˣ) (r : R) :
    weylSteinberg N R hij u * steinbergGenOf N R hij r * (weylSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R) * r * ((u⁻¹ : Rˣ) : R)) := by
  obtain ⟨m, him, hmj, hsplit⟩ := exists_commutator_steinbergGenOf hN hij r
  have hjm : j ≠ m := hmj.symm
  have hcomm_conj : ∀ a b g : PureSteinberg N R, g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
    intro a b g
    rw [commutatorElement_def, commutatorElement_def]
    group
  rw [hsplit, hcomm_conj, weyl_conj_left_left hij him hjm u r,
    weyl_conj_right_right hij hmj him.symm u 1, one_mul,
    commutator_steinbergGenOf hjm him.symm hij.symm]

private theorem weyl_conj_opp {N : ℕ} (hN : 3 ≤ N) {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) (u : Rˣ) (r : R) :
    weylSteinberg N R hij u * steinbergGenOf N R hij.symm r * (weylSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hij (-(u : R) * r * (u : R)) := by
  have h_inv_u : (-u)⁻¹ = -u⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
  have hneg_inv : (((-u)⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) := congrArg Units.val h_inv_u
  have hback := weyl_conj_same hN hij (-u) (-(u : R) * r * (u : R))
  have hmul : -(((-u)⁻¹ : Rˣ) : R) * (-(u : R) * r * (u : R)) * (((-u)⁻¹ : Rˣ) : R) = r := by
    rw [hneg_inv, neg_neg]
    calc
      ((u⁻¹ : Rˣ) : R) * (-(u : R) * r * (u : R)) * -((u⁻¹ : Rˣ) : R) =
        ((((u⁻¹ : Rˣ) : R) * (u : R)) * r) * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by ring
      _ = r := by rw [Units.inv_mul, one_mul, Units.mul_inv, mul_one]
  rw [hmul, ← weylSteinberg_inv hij u, inv_inv] at hback
  rw [← hback]
  group

private theorem weyl_eq_opp {N : ℕ} (hN : 3 ≤ N) {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) (u : Rˣ) :
    weylSteinberg N R hij u = weylSteinberg N R hij.symm (-u⁻¹) := by
  have hneg_inv : -(((-u⁻¹)⁻¹ : Rˣ) : R) = (u : R) := by
    have h : (-u⁻¹)⁻¹ = -u := inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, inv_mul_cancel])
    rw [h, Units.val_neg, neg_neg]
  have hconj := weyl_conj_same hN hij u (u : R)
  rw [neg_mul, Units.inv_mul, neg_one_mul] at hconj
  have hshift := mul_inv_eq_iff_eq_mul.mp hconj
  apply mul_right_cancel (b := steinbergGenOf N R hij (u : R))
  rw [hshift, weylSteinberg_eq hij u, weylSteinberg_eq hij.symm (-u⁻¹), Units.val_neg, hneg_inv]
  group

private theorem weyl_conj_weyl_same {N : ℕ} (hN : 3 ≤ N) {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) (u v : Rˣ) :
    weylSteinberg N R hij u * weylSteinberg N R hij v * (weylSteinberg N R hij u)⁻¹ =
      weylSteinberg N R hij (u * v⁻¹ * u) := by
  let t : Rˣ := -u⁻¹ * v * u⁻¹
  have h3 : ∀ g a b c : PureSteinberg N R,
      g * (a * b * c) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) := by
    intro g a b c
    group
  have ht_val : (t : R) = -((u⁻¹ : Rˣ) : R) * (v : R) * ((u⁻¹ : Rˣ) : R) := by
    simp [t, mul_assoc]
  have ht_inv : -t⁻¹ = u * v⁻¹ * u := by
    have h : t⁻¹ = -(u * v⁻¹ * u) := inv_eq_of_mul_eq_one_right (by
      dsimp only [t]
      rw [neg_mul, neg_mul, neg_mul_neg]
      group)
    rw [h, neg_neg]
  have ht_inv_val : -((t⁻¹ : Rˣ) : R) = -(u : R) * (-((v⁻¹ : Rˣ) : R)) * (u : R) := by
    have h1 := congrArg Units.val ht_inv
    simp only [Units.val_neg, Units.val_mul] at h1
    rw [h1]
    ring
  rw [weylSteinberg_eq hij v, h3, weyl_conj_same hN, weyl_conj_opp hN, ← ht_val, ← ht_inv_val,
    ← weylSteinberg_eq hij.symm t, weyl_eq_opp hN hij.symm t, ht_inv]

private theorem weyl_neg_mul_one {N : ℕ} (hN : 3 ≤ N) {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) (v : Rˣ) :
    weylSteinberg N R hij (-v) * weylSteinberg N R hij 1 = (diagSteinberg N R hij v⁻¹)⁻¹ := by
  have hinv_neg : (-v⁻¹)⁻¹ = -v :=
    inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, inv_mul_cancel])
  have hconj := weyl_conj_weyl_same hN hij 1 (-v⁻¹)
  rw [one_mul, mul_one, hinv_neg] at hconj
  rw [diagSteinberg_eq_mul_neg_one, mul_inv_rev, weylSteinberg_inv, weylSteinberg_inv, neg_neg,
    (mul_inv_eq_iff_eq_mul.mp hconj).symm]

private theorem diag_conj_disjoint {N : ℕ} {R : Type u} [CommRing R] {i j k l : Fin N}
    (hij : i ≠ j) (hkl : k ≠ l) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (u : Rˣ) (r : R) :
    diagSteinberg N R hij u * steinbergGenOf N R hkl r * (diagSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hkl r := by
  rw [diagSteinberg_conj_expand, weyl_conj_disjoint hij hkl hki hkj hli hlj (-1) r,
    weyl_conj_disjoint hij hkl hki hkj hli hlj u r]

private theorem diag_conj_left_left {N : ℕ} {R : Type u} [CommRing R] {i j l : Fin N}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (u : Rˣ) (r : R) :
    diagSteinberg N R hij u * steinbergGenOf N R hil r * (diagSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hil ((u : R) * r) := by
  have hneg1 : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := inv_eq_of_mul_eq_one_right (Units.ext (by simp))
  rw [diagSteinberg_conj_expand, weyl_conj_left_left hij hil hjl (-1) r,
    weyl_conj_right_left hij hjl hil u, hneg1]
  exact congrArg (steinbergGenOf N R hil) (by simp)

private theorem diag_conj_right_left {N : ℕ} {R : Type u} [CommRing R] {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (u : Rˣ) (r : R) :
    diagSteinberg N R hij u * steinbergGenOf N R hjl r * (diagSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hjl (((u⁻¹ : Rˣ) : R) * r) := by
  rw [diagSteinberg_conj_expand, weyl_conj_right_left hij hjl hil (-1) r,
    weyl_conj_left_left hij hil hjl u]
  exact congrArg (steinbergGenOf N R hjl) (by simp)

private theorem diag_conj_left_right {N : ℕ} {R : Type u} [CommRing R] {i j k : Fin N}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (u : Rˣ) (r : R) :
    diagSteinberg N R hij u * steinbergGenOf N R hki r * (diagSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hki (r * ((u⁻¹ : Rˣ) : R)) := by
  rw [diagSteinberg_conj_expand, weyl_conj_left_right hij hki hkj (-1) r,
    weyl_conj_right_right hij hkj hki u]
  exact congrArg (steinbergGenOf N R hki) (by simp)

private theorem diag_conj_right_right {N : ℕ} {R : Type u} [CommRing R] {i j k : Fin N}
    (hij : i ≠ j) (hkj : k ≠ j) (hki : k ≠ i) (u : Rˣ) (r : R) :
    diagSteinberg N R hij u * steinbergGenOf N R hkj r * (diagSteinberg N R hij u)⁻¹ =
      steinbergGenOf N R hkj (r * (u : R)) := by
  have hneg1 : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := inv_eq_of_mul_eq_one_right (Units.ext (by simp))
  rw [diagSteinberg_conj_expand, weyl_conj_right_right hij hkj hki (-1) r,
    weyl_conj_left_right hij hki hkj u, hneg1]
  exact congrArg (steinbergGenOf N R hkj) (by simp)

private theorem exists_diag_conj_unit {N : ℕ} {R : Type u} [CommRing R] {i j k l : Fin N}
    (hij : i ≠ j) (hkl : k ≠ l) (hne : ¬((k = i ∧ l = j) ∨ (k = j ∧ l = i))) (u : Rˣ) :
    ∃ c : Rˣ, ∀ r : R,
      diagSteinberg N R hij u * steinbergGenOf N R hkl r * (diagSteinberg N R hij u)⁻¹ =
        steinbergGenOf N R hkl ((c : R) * r) := by
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne l j with rfl | hlj
    · exact False.elim (hne (Or.inl ⟨rfl, rfl⟩))
    · exact ⟨u, fun r ↦ diag_conj_left_left hij hkl (Ne.symm hlj) u r⟩
  · rcases eq_or_ne k j with rfl | hkj
    · rcases eq_or_ne l i with rfl | hli
      · exact False.elim (hne (Or.inr ⟨rfl, rfl⟩))
      · exact ⟨u⁻¹, fun r ↦ diag_conj_right_left hij hkl (Ne.symm hli) u r⟩
    · rcases eq_or_ne l i with rfl | hli
      · exact ⟨u⁻¹, fun r ↦ (diag_conj_left_right hij hki hkj u r).trans
          (congrArg (steinbergGenOf N R hkl) (mul_comm r _))⟩
      · rcases eq_or_ne l j with rfl | hlj
        · exact ⟨u, fun r ↦ (diag_conj_right_right hij hkj hki u r).trans
            (congrArg (steinbergGenOf N R hkl) (mul_comm r _))⟩
        · exact ⟨1, fun r ↦ (diag_conj_disjoint hij hkl hki hkj hli hlj u r).trans
            (congrArg (steinbergGenOf N R hkl) (by simp))⟩

/-! ### 4. Clause 2: Kernel Membership and Rank-`4` Centrality of `pureSymElem` -/

private theorem transvection_mul_apply {N : ℕ} {R : Type u} [CommRing R] (i j : Fin N) (r : R)
    (M : Matrix (Fin N) (Fin N) R) (a b : Fin N) :
    (Matrix.transvection i j r * M) a b = M a b + if a = i then r * M j b else 0 := by
  dsimp only [Matrix.transvection]
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rcases eq_or_ne a i with rfl | hai
    · simp
    · simp [hai, hai.symm]
  · intro m _ hmj
    have hjm : j ≠ m := hmj.symm
    simp [hjm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem weylMatrix_mul_apply {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (u : Rˣ) (M : Matrix (Fin N) (Fin N) R) (a b : Fin N) :
    ((steinbergToSpecial N R (weylSteinberg N R hij u)).1 * M) a b =
      if a = i then (u : R) * M j b
      else if a = j then -((u⁻¹ : Rˣ) : R) * M i b
      else M a b := by
  have hW : (steinbergToSpecial N R (weylSteinberg N R hij u)).1 =
      Matrix.transvection i j (u : R) * Matrix.transvection j i (-((u⁻¹ : Rˣ) : R)) *
        Matrix.transvection i j (u : R) := by
    rw [weylSteinberg_eq, map_mul, map_mul]
    change (steinbergToSpecial N R _).1 * (steinbergToSpecial N R _).1 *
        (steinbergToSpecial N R _).1 = _
    rw [steinbergToSpecial_gen, steinbergToSpecial_gen]
  rw [hW, mul_assoc, mul_assoc, transvection_mul_apply]
  rcases eq_or_ne a i with rfl | hai
  · simp only [↓reduceIte, transvection_mul_apply, hij.symm, hij, add_zero]
    calc
      (M a b + (u : R) * M j b) +
          (u : R) * (M j b + -((u⁻¹ : Rˣ) : R) * (M a b + (u : R) * M j b)) =
        (1 - (u : R) * ((u⁻¹ : Rˣ) : R)) * (M a b + (u : R) * M j b) + (u : R) * M j b := by ring
      _ = (u : R) * M j b := by rw [Units.mul_inv, sub_self, zero_mul, zero_add]
  · rcases eq_or_ne a j with rfl | haj
    · simp only [hai, ↓reduceIte, transvection_mul_apply, add_zero]
      calc
        M a b + -((u⁻¹ : Rˣ) : R) * (M i b + (u : R) * M a b) =
          (1 - ((u⁻¹ : Rˣ) : R) * (u : R)) * M a b + -((u⁻¹ : Rˣ) : R) * M i b := by ring
        _ = -((u⁻¹ : Rˣ) : R) * M i b := by rw [Units.inv_mul, sub_self, zero_mul, zero_add]
    · simp [hai, haj]

private theorem steinbergToSpecial_diag {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N}
    (hij : i ≠ j) (u : Rˣ) :
    (steinbergToSpecial N R (diagSteinberg N R hij u)).1 =
      Matrix.diagonal
        (fun a ↦ if a = i then (u : R) else if a = j then ((u⁻¹ : Rˣ) : R) else 1) := by
  have hneg1 : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) :=
    inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, one_mul])
  ext a b
  have hprod : (steinbergToSpecial N R (diagSteinberg N R hij u)).1 =
      (steinbergToSpecial N R (weylSteinberg N R hij u)).1 *
        ((steinbergToSpecial N R (weylSteinberg N R hij (-1))).1 * 1) := by
    rw [mul_one, diagSteinberg_eq_mul_neg_one, map_mul]
    rfl
  rw [hprod, weylMatrix_mul_apply hij u]
  rcases eq_or_ne a i with rfl | hai
  · simp only [↓reduceIte, weylMatrix_mul_apply hij (-1), hij.symm, hneg1, Units.val_neg,
      Units.val_one, neg_neg, one_mul]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  · rcases eq_or_ne a j with rfl | haj
    · simp only [hai, ↓reduceIte, weylMatrix_mul_apply hij (-1), Units.val_neg, Units.val_one]
      by_cases hab : a = b
      · subst hab
        simp [hai]
      · simp [hab]
    · simp only [hai, haj, ↓reduceIte, weylMatrix_mul_apply hij (-1)]
      by_cases hab : a = b
      · subst hab
        simp [hai, haj]
      · simp [hab]

/-- Every unstable Steinberg symbol `pureSymElem hN R u w` (`3 ≤ N`) lies in `PureTameKer N R`
(`\label{thm:gs-scs-central}`). -/
theorem pureSymElem_mem_ker {N : ℕ} (hN : 3 ≤ N) (R : Type u) [CommRing R] (u w : Rˣ) :
    pureSymElem hN R u w ∈ PureTameKer N R := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by norm_num)
  have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (by norm_num)
  rw [mem_pureTameKer, pureSymElem_eq hN R u w (h01 := h01) (h02 := h02), map_commutatorElement]
  apply commutatorElement_eq_one_iff_commute.mpr
  change steinbergToSpecial N R (diagSteinberg N R h01 u) *
      steinbergToSpecial N R (diagSteinberg N R h02 w) =
    steinbergToSpecial N R (diagSteinberg N R h02 w) *
      steinbergToSpecial N R (diagSteinberg N R h01 u)
  apply Subtype.ext
  change (steinbergToSpecial N R (diagSteinberg N R h01 u)).1 *
      (steinbergToSpecial N R (diagSteinberg N R h02 w)).1 =
    (steinbergToSpecial N R (diagSteinberg N R h02 w)).1 *
      (steinbergToSpecial N R (diagSteinberg N R h01 u)).1
  rw [steinbergToSpecial_diag h01 u, steinbergToSpecial_diag h02 w,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun a ↦ mul_comm _ _)

private theorem commute_commutator_diag_of_off {N : ℕ} {R : Type u} [CommRing R]
    {i j i' j' k l : Fin N} (hij : i ≠ j) (hi'j' : i' ≠ j') (hkl : k ≠ l)
    (hne₁ : ¬((k = i ∧ l = j) ∨ (k = j ∧ l = i)))
    (hne₂ : ¬((k = i' ∧ l = j') ∨ (k = j' ∧ l = i'))) (u w : Rˣ) (r : R) :
    Commute ⁅diagSteinberg N R hij u, diagSteinberg N R hi'j' w⁆ (steinbergGenOf N R hkl r) := by
  set h₁ := diagSteinberg N R hij u
  set h₂ := diagSteinberg N R hi'j' w
  obtain ⟨c₁, hc₁⟩ := exists_diag_conj_unit hij hkl hne₁ u
  obtain ⟨c₂, hc₂⟩ := exists_diag_conj_unit hi'j' hkl hne₂ w
  have hc₁_inv : ∀ s : R,
      h₁⁻¹ * steinbergGenOf N R hkl s * h₁ = steinbergGenOf N R hkl (((c₁⁻¹ : Rˣ) : R) * s) :=
    fun s ↦ by
      have h := hc₁ (((c₁⁻¹ : Rˣ) : R) * s)
      rw [← mul_assoc, Units.mul_inv, one_mul] at h
      calc
        h₁⁻¹ * steinbergGenOf N R hkl s * h₁ =
            h₁⁻¹ * (h₁ * steinbergGenOf N R hkl (((c₁⁻¹ : Rˣ) : R) * s) * h₁⁻¹) * h₁ := by
          rw [h]
        _ = steinbergGenOf N R hkl (((c₁⁻¹ : Rˣ) : R) * s) := by group
  have hc₂_inv : ∀ s : R,
      h₂⁻¹ * steinbergGenOf N R hkl s * h₂ = steinbergGenOf N R hkl (((c₂⁻¹ : Rˣ) : R) * s) :=
    fun s ↦ by
      have h := hc₂ (((c₂⁻¹ : Rˣ) : R) * s)
      rw [← mul_assoc, Units.mul_inv, one_mul] at h
      calc
        h₂⁻¹ * steinbergGenOf N R hkl s * h₂ =
            h₂⁻¹ * (h₂ * steinbergGenOf N R hkl (((c₂⁻¹ : Rˣ) : R) * s) * h₂⁻¹) * h₂ := by
          rw [h]
        _ = steinbergGenOf N R hkl (((c₂⁻¹ : Rˣ) : R) * s) := by group
  have hconj : ⁅h₁, h₂⁆ * steinbergGenOf N R hkl r * ⁅h₁, h₂⁆⁻¹ =
      h₁ * (h₂ * (h₁⁻¹ * (h₂⁻¹ * steinbergGenOf N R hkl r * h₂) * h₁) * h₂⁻¹) * h₁⁻¹ := by
    rw [commutatorElement_def]
    group
  have hscalar : (c₁ : R) * ((c₂ : R) * (((c₁⁻¹ : Rˣ) : R) * (((c₂⁻¹ : Rˣ) : R) * r))) = r := by
    calc
      (c₁ : R) * ((c₂ : R) * (((c₁⁻¹ : Rˣ) : R) * (((c₂⁻¹ : Rˣ) : R) * r))) =
          ((c₁ : R) * ((c₁⁻¹ : Rˣ) : R)) * ((c₂ : R) * ((c₂⁻¹ : Rˣ) : R)) * r := by ring
      _ = r := by rw [Units.mul_inv, Units.mul_inv, one_mul, one_mul]
  rw [hc₂_inv, hc₁_inv, hc₂, hc₁, hscalar] at hconj
  exact mul_inv_eq_iff_eq_mul.mp hconj

/-- For `4 ≤ N`, every unstable Steinberg symbol `pureSymElem (by omega) R u w` belongs to
`Subgroup.center (PureSteinberg N R)` (`\label{thm:gs-scs-central}`). -/
theorem pureSymElem_mem_center (R : Type u) [CommRing R] {N : ℕ} (hN : 4 ≤ N)
    (u w : Rˣ) :
    pureSymElem (by omega : 3 ≤ N) R u w ∈ Subgroup.center (PureSteinberg N R) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  let i3 : Fin N := ⟨3, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by norm_num)
  have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (by norm_num)
  let s := pureSymElem (by omega : 3 ≤ N) R u w
  have hs_eq : s = ⁅diagSteinberg N R h01 u, diagSteinberg N R h02 w⁆ :=
    pureSymElem_eq (by omega : 3 ≤ N) R u w
  have hi3_ne0 : i3 ≠ i0 := Fin.ne_of_val_ne (by norm_num)
  have hi3_ne1 : i3 ≠ i1 := Fin.ne_of_val_ne (by norm_num)
  have hi3_ne2 : i3 ≠ i2 := Fin.ne_of_val_ne (by norm_num)
  have hcomm_left3 : ∀ {m : Fin N} (hm : i3 ≠ m) (r : R),
      Commute s (steinbergGenOf N R hm r) := fun {m} hm r ↦ by
    rw [hs_eq]
    refine commute_commutator_diag_of_off h01 h02 hm ?_ ?_ u w r
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hi3_ne0 h1
      · exact hi3_ne1 h1
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hi3_ne0 h1
      · exact hi3_ne2 h1
  have hcomm_right3 : ∀ {m : Fin N} (hm : m ≠ i3) (r : R),
      Commute s (steinbergGenOf N R hm r) := fun {m} hm r ↦ by
    rw [hs_eq]
    refine commute_commutator_diag_of_off h01 h02 hm ?_ ?_ u w r
    · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact hi3_ne1 h2
      · exact hi3_ne0 h2
    · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact hi3_ne2 h2
      · exact hi3_ne0 h2
  let Z : Subgroup (PureSteinberg N R) :=
    { carrier := {g | Commute s g}
      one_mem' := Commute.one_right s
      mul_mem' := fun ha hb ↦ ha.mul_right hb
      inv_mem' := fun ha ↦ ha.inv_right }
  have hZ_top : Z = ⊤ := by
    refine subgroup_eq_top_of_gen Z fun {k l} hkl r ↦ ?_
    rcases eq_or_ne k i3 with rfl | hk3
    · exact hcomm_left3 hkl r
    · rcases eq_or_ne l i3 with rfl | hl3
      · exact hcomm_right3 hkl r
      · have hsplit := commutator_steinbergGenOf (R := R) hk3 hl3.symm hkl r 1
        rw [mul_one] at hsplit
        have ha : steinbergGenOf N R hk3 r ∈ Z := hcomm_right3 hk3 r
        have hb : steinbergGenOf N R hl3.symm 1 ∈ Z := hcomm_left3 hl3.symm 1
        rw [← hsplit, commutatorElement_def]
        exact Z.mul_mem (Z.mul_mem (Z.mul_mem ha hb) (Z.inv_mem ha)) (Z.inv_mem hb)
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ Z := hZ_top ▸ Subgroup.mem_top g
  exact hg.eq.symm

/-! ### 5. Clause 3: Multiplicative Defect, Bimultiplicativity, and Field Steinberg Relation -/

private theorem diag_conj_weyl_left {N : ℕ} {R : Type u} [CommRing R] {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v : Rˣ) :
    diagSteinberg N R hik u * weylSteinberg N R hij v * (diagSteinberg N R hik u)⁻¹ =
      weylSteinberg N R hij (u * v) := by
  have h3 : ∀ g a b c : PureSteinberg N R,
      g * (a * b * c) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) := by
    intro g a b c
    group
  have hinv_mul : -((v⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) = -(((u * v)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, Units.val_mul, neg_mul]
  rw [weylSteinberg_eq hij v, h3, diag_conj_left_left hik hij hjk.symm u (v : R),
    diag_conj_left_right hik hij.symm hjk u (-((v⁻¹ : Rˣ) : R)), hinv_mul]
  rfl

private theorem commutator_diagSteinberg_left {N : ℕ} {R : Type u} [CommRing R] {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u w : Rˣ) :
    ⁅diagSteinberg N R hij u, diagSteinberg N R hik w⁆ =
      diagSteinberg N R hij u * diagSteinberg N R hij w * (diagSteinberg N R hij (u * w))⁻¹ := by
  have hconj_diag : diagSteinberg N R hik w * diagSteinberg N R hij u *
      (diagSteinberg N R hik w)⁻¹ =
      diagSteinberg N R hij (w * u) * (diagSteinberg N R hij w)⁻¹ := by
    have hmul : diagSteinberg N R hik w * diagSteinberg N R hij u *
        (diagSteinberg N R hik w)⁻¹ =
        (diagSteinberg N R hik w * weylSteinberg N R hij u * (diagSteinberg N R hik w)⁻¹) *
          (diagSteinberg N R hik w * weylSteinberg N R hij (-1) *
            (diagSteinberg N R hik w)⁻¹) := by
      rw [diagSteinberg_eq_mul_neg_one hij u]
      group
    have hw_inv : (weylSteinberg N R hij w * weylSteinberg N R hij (-1))⁻¹ =
        weylSteinberg N R hij 1 * weylSteinberg N R hij (-w) := by
      rw [mul_inv_rev, weylSteinberg_inv, weylSteinberg_inv, neg_neg]
    rw [hmul, diag_conj_weyl_left hij hik hjk w u, diag_conj_weyl_left hij hik hjk w (-1),
      mul_neg, mul_one, diagSteinberg_eq_mul_neg_one, diagSteinberg_eq_mul_neg_one, hw_inv,
      mul_assoc (weylSteinberg N R hij (w * u)), ← mul_assoc (weylSteinberg N R hij (-1)),
      ← weylSteinberg_inv hij 1, inv_mul_cancel, one_mul]
  have hconj_inv : diagSteinberg N R hik w * (diagSteinberg N R hij u)⁻¹ *
      (diagSteinberg N R hik w)⁻¹ =
      diagSteinberg N R hij w * (diagSteinberg N R hij (u * w))⁻¹ := by
    calc
      diagSteinberg N R hik w * (diagSteinberg N R hij u)⁻¹ * (diagSteinberg N R hik w)⁻¹ =
          (diagSteinberg N R hik w * diagSteinberg N R hij u *
            (diagSteinberg N R hik w)⁻¹)⁻¹ := by group
      _ = diagSteinberg N R hij w * (diagSteinberg N R hij (u * w))⁻¹ := by
        rw [hconj_diag, mul_comm w u]
        group
  calc
    ⁅diagSteinberg N R hij u, diagSteinberg N R hik w⁆ =
      diagSteinberg N R hij u *
        (diagSteinberg N R hik w * (diagSteinberg N R hij u)⁻¹ *
          (diagSteinberg N R hik w)⁻¹) := by
      rw [commutatorElement_def]
      group
    _ = diagSteinberg N R hij u * diagSteinberg N R hij w *
          (diagSteinberg N R hij (u * w))⁻¹ := by
      rw [hconj_inv]
      group

/-- Milnor's multiplicative defect presentation `pureSymElem hN R u w = h_{01}(u) * h_{01}(w) *
h_{01}(u * w)⁻¹` for `3 ≤ N` (`\label{lem:gs-scs-defect}`). -/
theorem pureSymElem_eq_defect {N : ℕ} (hN : 3 ≤ N) (R : Type u) [CommRing R] (u w : Rˣ)
    (h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩) :
    pureSymElem hN R u w =
      diagSteinberg N R h01 u * diagSteinberg N R h01 w *
        (diagSteinberg N R h01 (u * w))⁻¹ := by
  have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
  have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
  rw [pureSymElem_eq hN R u w (h01 := h01) (h02 := h02)]
  exact commutator_diagSteinberg_left h01 h02 h12 u w

/-- Left multiplicativity of `pureSymElem` in `PureSteinberg N R` for `4 ≤ N`
(`\label{thm:gs-scs-relations}`). -/
theorem pureSymElem_mul_left (R : Type u) [CommRing R] {N : ℕ} (hN : 4 ≤ N)
    (a₁ a₂ b : Rˣ) :
    pureSymElem (by omega : 3 ≤ N) R (a₁ * a₂) b =
      pureSymElem (by omega : 3 ≤ N) R a₁ b * pureSymElem (by omega : 3 ≤ N) R a₂ b := by
  have hN3 : 3 ≤ N := by omega
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
  have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
  set x := diagSteinberg N R h01 a₁
  set y := diagSteinberg N R h01 a₂
  set p := diagSteinberg N R h01 (a₁ * a₂)
  set z := diagSteinberg N R h02 b
  set c := pureSymElem hN3 R a₁ a₂
  have hc_cent : ∀ g : PureSteinberg N R, g * c = c * g :=
    Subgroup.mem_center_iff.mp (pureSymElem_mem_center R hN a₁ a₂)
  have hs₂_cent : ∀ g : PureSteinberg N R,
      g * pureSymElem hN3 R a₂ b = pureSymElem hN3 R a₂ b * g :=
    Subgroup.mem_center_iff.mp (pureSymElem_mem_center R hN a₂ b)
  have hxy : x * y = c * p := by
    have hd := pureSymElem_eq_defect hN3 R a₁ a₂ h01
    change c = x * y * p⁻¹ at hd
    rw [hd]
    group
  have hwayA : ⁅x * y, z⁆ = pureSymElem hN3 R (a₁ * a₂) b := by
    rw [hxy, pureSymElem_eq hN3 R (a₁ * a₂) b (h01 := h01) (h02 := h02),
      commutatorElement_def, commutatorElement_def]
    calc
      (c * p) * z * (c * p)⁻¹ * z⁻¹ = c * (p * z * p⁻¹) * c⁻¹ * z⁻¹ := by group
      _ = p * z * p⁻¹ * z⁻¹ := by rw [← hc_cent (p * z * p⁻¹), mul_inv_cancel_right]
  have hwayB : ⁅x * y, z⁆ = pureSymElem hN3 R a₁ b * pureSymElem hN3 R a₂ b := by
    have hsplit : ⁅x * y, z⁆ = (x * ⁅y, z⁆ * x⁻¹) * ⁅x, z⁆ := by
      rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
      group
    rw [hsplit, ← pureSymElem_eq hN3 R a₂ b (h01 := h01) (h02 := h02),
      ← pureSymElem_eq hN3 R a₁ b (h01 := h01) (h02 := h02),
      hs₂_cent x, mul_inv_cancel_right, ← hs₂_cent (pureSymElem hN3 R a₁ b)]
  exact hwayA.symm.trans hwayB

/-- Right multiplicativity of `pureSymElem` in `PureSteinberg N R` for `4 ≤ N`
(`\label{thm:gs-scs-relations}`). -/
theorem pureSymElem_mul_right (R : Type u) [CommRing R] {N : ℕ} (hN : 4 ≤ N)
    (a b₁ b₂ : Rˣ) :
    pureSymElem (by omega : 3 ≤ N) R a (b₁ * b₂) =
      pureSymElem (by omega : 3 ≤ N) R a b₁ * pureSymElem (by omega : 3 ≤ N) R a b₂ := by
  have hN3 : 3 ≤ N := by omega
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
  have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
  have h21 : (⟨2, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
  set x := diagSteinberg N R h01 a
  set y := diagSteinberg N R h02 b₁
  set z := diagSteinberg N R h02 b₂
  set q := diagSteinberg N R h02 (b₁ * b₂)
  set c := (pureSymElem hN3 R b₂ b₁)⁻¹
  have hc_mem : c ∈ Subgroup.center (PureSteinberg N R) :=
    (Subgroup.center (PureSteinberg N R)).inv_mem (pureSymElem_mem_center R hN b₂ b₁)
  have hc_cent : ∀ g : PureSteinberg N R, g * c = c * g := Subgroup.mem_center_iff.mp hc_mem
  have hs₂_cent : ∀ g : PureSteinberg N R,
      g * pureSymElem hN3 R a b₂ = pureSymElem hN3 R a b₂ * g :=
    Subgroup.mem_center_iff.mp (pureSymElem_mem_center R hN a b₂)
  have hyz : y * z = c * q := by
    have hd := commutator_diagSteinberg_left h02 h01 h21 b₁ b₂
    have hinv : ⁅y, diagSteinberg N R h01 b₂⁆ = c := by
      dsimp only [c]
      rw [pureSymElem_eq hN3 R b₂ b₁ (h01 := h01) (h02 := h02), commutatorElement_inv]
    change ⁅y, diagSteinberg N R h01 b₂⁆ = y * z * q⁻¹ at hd
    rw [hinv] at hd
    rw [hd]
    group
  have hwayA : ⁅x, y * z⁆ = pureSymElem hN3 R a (b₁ * b₂) := by
    rw [hyz, pureSymElem_eq hN3 R a (b₁ * b₂) (h01 := h01) (h02 := h02),
      commutatorElement_def, commutatorElement_def]
    calc
      x * (c * q) * x⁻¹ * (c * q)⁻¹ = (x * c) * q * x⁻¹ * q⁻¹ * c⁻¹ := by group
      _ = c * (x * q * x⁻¹ * q⁻¹) * c⁻¹ := by
        rw [hc_cent x]
        group
      _ = x * q * x⁻¹ * q⁻¹ := by rw [← hc_cent (x * q * x⁻¹ * q⁻¹), mul_inv_cancel_right]
  have hwayB : ⁅x, y * z⁆ = pureSymElem hN3 R a b₁ * pureSymElem hN3 R a b₂ := by
    have hsplit : ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
      rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
      group
    rw [hsplit, ← pureSymElem_eq hN3 R a b₁ (h01 := h01) (h02 := h02),
      ← pureSymElem_eq hN3 R a b₂ (h01 := h01) (h02 := h02),
      hs₂_cent y, mul_inv_cancel_right]
  exact hwayA.symm.trans hwayB

private theorem pureSymElem_inv_left_of_add_eq_one {N : ℕ} (hN : 3 ≤ N) {R : Type u} [CommRing R]
    {u v : Rˣ} (huv : (u : R) + (v : R) = 1) :
    pureSymElem hN R v⁻¹ u = 1 := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hij : i0 ≠ i1 := Fin.ne_of_val_ne (by norm_num)
  let hji : i1 ≠ i0 := hij.symm
  let X : PureSteinberg N R :=
    steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R) * steinbergGenOf N R hij (u : R) *
      steinbergGenOf N R hji (-1 : R) * steinbergGenOf N R hij (-((u : R) * ((v⁻¹ : Rˣ) : R)))
  have hgen_weyl_neg : ∀ w : Rˣ,
      steinbergGenOf N R hji ((w⁻¹ : Rˣ) : R) * steinbergGenOf N R hij (-(w : R)) =
        steinbergGenOf N R hij (w : R) * weylSteinberg N R hij (-w) := fun w ↦ by
    have h_inv_w : (-w)⁻¹ = -w⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
    have hneg_inv : (((-w)⁻¹ : Rˣ) : R) = -((w⁻¹ : Rˣ) : R) := congrArg Units.val h_inv_w
    rw [weylSteinberg_eq hij (-w), Units.val_neg, hneg_inv, neg_neg,
      ← mul_assoc (steinbergGenOf N R hij (w : R)),
      ← mul_assoc (steinbergGenOf N R hij (w : R)),
      steinbergGenOf_add, add_neg_cancel, steinbergGenOf_zero, one_mul]
  have hred1 : X = (diagSteinberg N R hij v⁻¹)⁻¹ := by
    have h10 : steinbergGenOf N R hji (-1 : R) =
        steinbergGenOf N R hij (-1 : R) * weylSteinberg N R hij 1 *
          steinbergGenOf N R hij (-1 : R) := by
      rw [weylSteinberg_eq hij 1]
      simp only [Units.val_one, inv_one]
      have hc1 : steinbergGenOf N R hij (-1 : R) * steinbergGenOf N R hij (1 : R) = 1 := by
        rw [steinbergGenOf_add, neg_add_cancel, steinbergGenOf_zero]
      have hc2 : steinbergGenOf N R hij (1 : R) * steinbergGenOf N R hij (-1 : R) = 1 := by
        rw [steinbergGenOf_add, add_neg_cancel, steinbergGenOf_zero]
      calc
        steinbergGenOf N R hji (-1 : R) =
            (steinbergGenOf N R hij (-1 : R) * steinbergGenOf N R hij (1 : R)) *
              steinbergGenOf N R hji (-1 : R) *
              (steinbergGenOf N R hij (1 : R) * steinbergGenOf N R hij (-1 : R)) := by
          rw [hc1, hc2, one_mul, mul_one]
        _ = steinbergGenOf N R hij (-1 : R) *
              (steinbergGenOf N R hij (1 : R) * steinbergGenOf N R hji (-1 : R) *
                steinbergGenOf N R hij (1 : R)) *
              steinbergGenOf N R hij (-1 : R) := by group
    have hu_sub : (u : R) + (-1 : R) = -(v : R) := by
      rw [← huv]
      ring
    have hv_sub : (-1 : R) + -((u : R) * ((v⁻¹ : Rˣ) : R)) = -((v⁻¹ : Rˣ) : R) := by
      calc
        (-1 : R) + -((u : R) * ((v⁻¹ : Rˣ) : R)) =
            -((v : R) * ((v⁻¹ : Rˣ) : R) + (u : R) * ((v⁻¹ : Rˣ) : R)) := by
          rw [Units.mul_inv v]
          ring
        _ = -((v⁻¹ : Rˣ) : R) := by rw [← add_mul, add_comm, huv, one_mul]
    have hmove1 : weylSteinberg N R hij 1 * steinbergGenOf N R hij (-((v⁻¹ : Rˣ) : R)) =
        steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R) * weylSteinberg N R hij 1 := by
      have hc := weyl_conj_same hN hij 1 (-((v⁻¹ : Rˣ) : R))
      simp only [inv_one, Units.val_one, neg_one_mul, mul_one, neg_neg] at hc
      exact mul_inv_eq_iff_eq_mul.mp hc
    have hmove2 : weylSteinberg N R hij (-v) * steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R) =
        steinbergGenOf N R hij (-(v : R)) * weylSteinberg N R hij (-v) := by
      have hc := weyl_conj_opp hN hij (-v) ((v⁻¹ : Rˣ) : R)
      rw [Units.val_neg, neg_neg, Units.mul_inv, one_mul] at hc
      exact mul_inv_eq_iff_eq_mul.mp hc
    calc
      X = (steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R) *
            (steinbergGenOf N R hij (u : R) * steinbergGenOf N R hij (-1 : R))) *
          (weylSteinberg N R hij 1 *
            (steinbergGenOf N R hij (-1 : R) *
              steinbergGenOf N R hij (-((u : R) * ((v⁻¹ : Rˣ) : R))))) := by
        dsimp only [X]
        rw [h10]
        group
      _ = steinbergGenOf N R hij (v : R) *
            (weylSteinberg N R hij (-v) * steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R)) *
          weylSteinberg N R hij 1 := by
        rw [steinbergGenOf_add, hu_sub, steinbergGenOf_add, hv_sub, hgen_weyl_neg v, hmove1]
        group
      _ = (steinbergGenOf N R hij (v : R) * steinbergGenOf N R hij (-(v : R))) *
            weylSteinberg N R hij (-v) * weylSteinberg N R hij 1 := by
        rw [hmove2]
        group
      _ = (diagSteinberg N R hij v⁻¹)⁻¹ := by
        rw [steinbergGenOf_add, add_neg_cancel, steinbergGenOf_zero, one_mul,
          weyl_neg_mul_one hN hij v]
  have hred2 : X = diagSteinberg N R hij u * (diagSteinberg N R hij (u * v⁻¹))⁻¹ := by
    have h01 : steinbergGenOf N R hij (u : R) =
        weylSteinberg N R hij u * steinbergGenOf N R hij (-(u : R)) *
          steinbergGenOf N R hji ((u⁻¹ : Rˣ) : R) := by
      rw [weylSteinberg_eq hij u]
      have hc1 : steinbergGenOf N R hij (u : R) * steinbergGenOf N R hij (-(u : R)) = 1 := by
        rw [steinbergGenOf_add, add_neg_cancel, steinbergGenOf_zero]
      have hc2 : steinbergGenOf N R hji (-((u⁻¹ : Rˣ) : R)) *
          steinbergGenOf N R hji ((u⁻¹ : Rˣ) : R) = 1 := by
        rw [steinbergGenOf_add, neg_add_cancel, steinbergGenOf_zero]
      calc
        steinbergGenOf N R hij (u : R) = steinbergGenOf N R hij (u : R) *
            (steinbergGenOf N R hji (-((u⁻¹ : Rˣ) : R)) *
              (steinbergGenOf N R hij (u : R) * steinbergGenOf N R hij (-(u : R))) *
              steinbergGenOf N R hji ((u⁻¹ : Rˣ) : R)) := by
          rw [hc1, mul_one, hc2, mul_one]
        _ = steinbergGenOf N R hij (u : R) * steinbergGenOf N R hji (-((u⁻¹ : Rˣ) : R)) *
            steinbergGenOf N R hij (u : R) * steinbergGenOf N R hij (-(u : R)) *
            steinbergGenOf N R hji ((u⁻¹ : Rˣ) : R) := by group
    have hu_inv_sub : ((u⁻¹ : Rˣ) : R) + (-1 : R) = (((u * v⁻¹)⁻¹ : Rˣ) : R) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      calc
        ((u⁻¹ : Rˣ) : R) + (-1 : R) = ((u⁻¹ : Rˣ) : R) * 1 - ((u⁻¹ : Rˣ) : R) * (u : R) := by
          rw [Units.inv_mul u, mul_one]
          ring
        _ = (v : R) * ((u⁻¹ : Rˣ) : R) := by
          rw [← huv]
          ring
    have hu_sq : -(u : R) + (u : R) * ((v⁻¹ : Rˣ) : R) =
        (u : R) * (u : R) * ((v⁻¹ : Rˣ) : R) := by
      calc
        -(u : R) + (u : R) * ((v⁻¹ : Rˣ) : R) =
            -(u : R) * ((v : R) * ((v⁻¹ : Rˣ) : R)) + (u : R) * 1 * ((v⁻¹ : Rˣ) : R) := by
          rw [Units.mul_inv v, mul_one, mul_one]
        _ = (u : R) * (u : R) * ((v⁻¹ : Rˣ) : R) := by
          rw [← huv]
          ring
    have hmove : weylSteinberg N R hij u *
        steinbergGenOf N R hij ((u : R) * (u : R) * ((v⁻¹ : Rˣ) : R)) =
        steinbergGenOf N R hji (-((v⁻¹ : Rˣ) : R)) * weylSteinberg N R hij u := by
      have hc := weyl_conj_same hN hij u ((u : R) * (u : R) * ((v⁻¹ : Rˣ) : R))
      have hmul : -((u⁻¹ : Rˣ) : R) * ((u : R) * (u : R) * ((v⁻¹ : Rˣ) : R)) *
          ((u⁻¹ : Rˣ) : R) = -((v⁻¹ : Rˣ) : R) := by
        calc
          -((u⁻¹ : Rˣ) : R) * ((u : R) * (u : R) * ((v⁻¹ : Rˣ) : R)) * ((u⁻¹ : Rˣ) : R) =
              -((((u⁻¹ : Rˣ) : R) * (u : R)) * ((u : R) * ((u⁻¹ : Rˣ) : R)) *
                ((v⁻¹ : Rˣ) : R)) := by ring
          _ = -((v⁻¹ : Rˣ) : R) := by rw [Units.inv_mul, Units.mul_inv, one_mul, one_mul]
      rw [hmul] at hc
      exact mul_inv_eq_iff_eq_mul.mp hc
    have hw_diag : weylSteinberg N R hij u * weylSteinberg N R hij (-(u * v⁻¹)) =
        diagSteinberg N R hij u * (diagSteinberg N R hij (u * v⁻¹))⁻¹ := by
      rw [diagSteinberg_eq_mul_neg_one hij u, diagSteinberg_eq_mul_neg_one hij (u * v⁻¹),
        mul_inv_rev, weylSteinberg_inv, weylSteinberg_inv, neg_neg,
        mul_assoc (weylSteinberg N R hij u), ← mul_assoc (weylSteinberg N R hij (-1)),
        ← weylSteinberg_inv hij 1, inv_mul_cancel, one_mul]
    calc
      X = steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R) * weylSteinberg N R hij u *
            steinbergGenOf N R hij (-(u : R)) *
            (steinbergGenOf N R hji ((u⁻¹ : Rˣ) : R) * steinbergGenOf N R hji (-1 : R)) *
            steinbergGenOf N R hij (-((u : R) * ((v⁻¹ : Rˣ) : R))) := by
        dsimp only [X]
        rw [h01]
        group
      _ = steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R) * weylSteinberg N R hij u *
            steinbergGenOf N R hij (-(u : R)) *
            (steinbergGenOf N R hji (((u * v⁻¹)⁻¹ : Rˣ) : R) *
              steinbergGenOf N R hij (-((u * v⁻¹ : Rˣ) : R))) := by
        rw [steinbergGenOf_add, hu_inv_sub, Units.val_mul]
        group
      _ = steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R) * weylSteinberg N R hij u *
            (steinbergGenOf N R hij (-(u : R)) *
              steinbergGenOf N R hij ((u : R) * ((v⁻¹ : Rˣ) : R))) *
            weylSteinberg N R hij (-(u * v⁻¹)) := by
        rw [hgen_weyl_neg (u * v⁻¹), Units.val_mul]
        group
      _ = (steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R) *
            steinbergGenOf N R hji (-((v⁻¹ : Rˣ) : R))) *
            weylSteinberg N R hij u * weylSteinberg N R hij (-(u * v⁻¹)) := by
        rw [steinbergGenOf_add, hu_sq,
          mul_assoc (steinbergGenOf N R hji ((v⁻¹ : Rˣ) : R)), hmove]
        group
      _ = diagSteinberg N R hij u * (diagSteinberg N R hij (u * v⁻¹))⁻¹ := by
        rw [steinbergGenOf_add, add_neg_cancel, steinbergGenOf_zero, one_mul, hw_diag]
  have heq : (diagSteinberg N R hij v⁻¹)⁻¹ =
      diagSteinberg N R hij u * (diagSteinberg N R hij (v⁻¹ * u))⁻¹ :=
    mul_comm v⁻¹ u ▸ hred1.symm.trans hred2
  rw [pureSymElem_eq_defect hN R v⁻¹ u hij, mul_assoc, ← heq, mul_inv_cancel]

/-- Steinberg relation `pureSymElem (by omega) K a (1 - a) = 1` in `PureSteinberg N K` (`4 ≤ N`)
over any field `K` (`\label{thm:gs-scs-relations}`). -/
theorem pureSymElem_one_sub (K : Type u) [Field K] {N : ℕ} (hN : 4 ≤ N) (a : Kˣ)
    (ha : (1 : K) - (a : K) ≠ 0) :
    pureSymElem (by omega : 3 ≤ N) K a (Units.mk0 ((1 : K) - (a : K)) ha) = 1 := by
  have hN3 : 3 ≤ N := by omega
  let b : Kˣ := Units.mk0 ((1 : K) - (a : K)) ha
  have hba : (b : K) + (a : K) = 1 := sub_add_cancel 1 (a : K)
  have hinv := pureSymElem_inv_left_of_add_eq_one hN3 hba
  have hone : pureSymElem hN3 K 1 b = 1 := by
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
    have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
    rw [pureSymElem_eq hN3 K 1 b (h01 := h01) (h02 := h02), diagSteinberg_one,
      commutatorElement_def]
    group
  have hmul := pureSymElem_mul_left K hN a a⁻¹ b
  rw [mul_inv_cancel, hone, hinv, mul_one] at hmul
  exact hmul.symm


/-! ### 6. Closed Ground Realization over `ℤ` and `ℚ` -/

/-- Closed `0`-binder ground witness over `ℤ` and `ℚ` exercising `pureSteinberg_commutator_top`,
`elemSubgroup_commutator_top`, `pureSymElem_mem_ker`, `pureSymElem_mem_center`, and
`pureSymElem_one_sub` (`\label{prop:gs-scs-ground}`). -/
theorem ground_steinberg_central_symbol :
    commutator (PureSteinberg 3 ℤ) = ⊤ ∧
      commutator (elemSubgroup 3 ℤ) = ⊤ ∧
      pureSymElem (by norm_num : 3 ≤ 4) ℤ 1 1 ∈ PureTameKer 4 ℤ ∧
      pureSymElem (by norm_num : 3 ≤ 4) ℤ 1 1 ∈ Subgroup.center (PureSteinberg 4 ℤ) ∧
      pureSymElem (by norm_num : 3 ≤ 4) ℚ (-1)
        (Units.mk0 ((1 : ℚ) - ((-1 : ℚˣ) : ℚ)) (by push_cast; norm_num)) = 1 :=
  ⟨pureSteinberg_commutator_top ℤ (by norm_num : 3 ≤ 3),
   elemSubgroup_commutator_top ℤ (by norm_num : 3 ≤ 3),
   pureSymElem_mem_ker (by norm_num : 3 ≤ 4) ℤ 1 1,
   pureSymElem_mem_center ℤ (by norm_num : 4 ≤ 4) 1 1,
   pureSymElem_one_sub ℚ (by norm_num : 4 ≤ 4) (-1) (by push_cast; norm_num)⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCentralSymbol

end
