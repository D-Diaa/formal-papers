/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.Symmetric.JucysMurphy
public import Mathlib.Basic.Complex.Basic

import PaperLib.RepresentationTheory.Weingarten.MonotoneFactorization
import Mathlib.Tactic.Ring

/-!
# Hyperoctahedral Pair-Coset Factorization and Pairing Join Loops

This module develops the combinatorial and group-algebraic foundations of the hyperoctahedral
pair subgroup $B_d \le S_{2d}$ stabilizing the base pairing $\{\{2r, 2r+1\} \mid r < d\}$:

1. **Hyperoctahedral pair subgroup and idempotent**: defines `PaperLib.Finpartition.basePairPerm d`,
   `PaperLib.Finpartition.pairSubgroup d`, its order `2 ^ d * d!`, and its averaging idempotent
   `PaperLib.Finpartition.pairIdem d` in $\mathbb{C}[S_{2d}]$.
2. **Jucys–Murphy shift and Zinn-Justin–Matsumoto factorization**: proves the odd-to-even
   Jucys–Murphy shift `jucysMurphy_odd_mul_pairIdem` and the factorization
   `pairOrthoSum d z = evenPairJMProd d z * pairIdem d` of the coset-component weighted sum.
3. **Hyperoctahedral Gelfand pair commutativity**: proves that every double coset $B_d \sigma B_d$
   is closed under inversion and deduces that the Hecke algebra $e_d \mathbb{C}[S_{2d}] e_d$ is
   commutative (`PaperLib.Finpartition.pairIdem_hecke_comm`).

## Main declarations

* `PaperLib.Finpartition.basePairPerm`, `PaperLib.Finpartition.pairSubgroup`,
  `PaperLib.Finpartition.card_pairSubgroup`, `PaperLib.Finpartition.pairIdem`,
  `PaperLib.Finpartition.pairIdem_mul_self`: base involution, centralizer pair subgroup, order
  formula, and group-algebra idempotent.
* `PaperLib.Finpartition.jucysMurphy_odd_mul_pairIdem`, `PaperLib.Finpartition.evenPairJMProd`:
  Jucys–Murphy shift and even Jucys–Murphy product.
* `PaperLib.Finpartition.pairCosetLoop`, `PaperLib.Finpartition.pairCosetCompSetoid`,
  `PaperLib.Finpartition.pairCosetCompCount`, `PaperLib.Finpartition.pairOrthoSum`,
  `PaperLib.Finpartition.pairOrthoSum_eq_evenPairJMProd_mul_pairIdem`: coset-loop components and
  Zinn-Justin–Matsumoto factorization.
* `PaperLib.Finpartition.pairIdem_hecke_comm`: commutativity of the hyperoctahedral Hecke algebra
  $e_d \mathbb{C}[S_{2d}] e_d$.
-/

public section

open Finset TauCeti
open scoped BigOperators MonoidAlgebra

namespace PaperLib.Finpartition

/-! ### 1. Base pairing involution, pair subgroup, and idempotent -/

section PairSubgroupAndIdempotent

private def pairIdxEquiv (d : ℕ) : Fin d × Bool ≃ Fin (2 * d) where
  toFun p := if p.2 then ⟨2 * p.1.1 + 1, by omega⟩ else ⟨2 * p.1.1, by omega⟩
  invFun x := (⟨x.1 / 2, by omega⟩, decide (x.1 % 2 = 1))
  left_inv := fun ⟨_, b⟩ ↦ by cases b <;> ext <;> simp; omega
  right_inv x := by ext; have := x.2; dsimp only; split_ifs <;> simp_all <;> omega

/-- Base fixed-point-free pairing involution on `Fin (2 * d)` swapping `2r ↔ 2r + 1`. -/
def basePairPerm (d : ℕ) : Equiv.Perm (Fin (2 * d)) :=
  (pairIdxEquiv d).permCongr (Equiv.prodCongrRight fun _ ↦ Equiv.swap false true)

private lemma basePairPerm_pairIdxEquiv (d : ℕ) (r : Fin d) (b : Bool) :
    basePairPerm d (pairIdxEquiv d (r, b)) = pairIdxEquiv d (r, !b) := by
  simp only [basePairPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.prodCongrRight_apply]
  cases b <;> rfl

/-- `Finpartition.basePairPerm` maps `2r` to `2r + 1`. -/
@[simp]
theorem basePairPerm_two_mul (d : ℕ) (r : Fin d) :
    basePairPerm d ⟨2 * r.1, by omega⟩ = ⟨2 * r.1 + 1, by omega⟩ := by
  simpa [pairIdxEquiv] using basePairPerm_pairIdxEquiv d r false

/-- `Finpartition.basePairPerm` maps `2r + 1` to `2r`. -/
@[simp]
theorem basePairPerm_two_mul_add_one (d : ℕ) (r : Fin d) :
    basePairPerm d ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * r.1, by omega⟩ := by
  simpa [pairIdxEquiv] using basePairPerm_pairIdxEquiv d r true

/-- `Finpartition.basePairPerm` is an involution pointwise. -/
@[simp]
theorem basePairPerm_apply_apply (d : ℕ) (x : Fin (2 * d)) :
    basePairPerm d (basePairPerm d x) = x := by
  obtain ⟨⟨r, b⟩, rfl⟩ := (pairIdxEquiv d).surjective x
  simp [basePairPerm_pairIdxEquiv]

/-- `Finpartition.basePairPerm` squares to `1`. -/
@[simp]
theorem basePairPerm_mul_self (d : ℕ) : basePairPerm d * basePairPerm d = 1 := by
  ext x; exact congrArg Fin.val (basePairPerm_apply_apply d x)

/-- `Finpartition.basePairPerm` is self-inverse. -/
@[simp]
theorem basePairPerm_inv (d : ℕ) : (basePairPerm d)⁻¹ = basePairPerm d :=
  inv_eq_of_mul_eq_one_right (basePairPerm_mul_self d)

/-- `Finpartition.basePairPerm` has no fixed points. -/
theorem basePairPerm_ne_self (d : ℕ) (x : Fin (2 * d)) : basePairPerm d x ≠ x := by
  obtain ⟨⟨r, b⟩, rfl⟩ := (pairIdxEquiv d).surjective x
  rw [basePairPerm_pairIdxEquiv]
  intro h
  have h' := congrArg Prod.snd ((pairIdxEquiv d).injective h)
  cases b <;> simp at h'

/-- The hyperoctahedral pair subgroup `B_d ≤ S_{2d}` centralizing `Finpartition.basePairPerm d`. -/
def pairSubgroup (d : ℕ) : Subgroup (Equiv.Perm (Fin (2 * d))) where
  carrier := {ζ | basePairPerm d * ζ = ζ * basePairPerm d}
  mul_mem' {a b} ha hb := by
    change basePairPerm d * (a * b) = a * b * basePairPerm d
    rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change basePairPerm d * a⁻¹ = a⁻¹ * basePairPerm d
    have h1 : a⁻¹ * (basePairPerm d * a) * a⁻¹ = a⁻¹ * (a * basePairPerm d) * a⁻¹ := by rw [ha]
    simpa [mul_assoc] using h1.symm

/-- Membership criterion for `Finpartition.pairSubgroup d`. -/
theorem mem_pairSubgroup_iff {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))} :
    ζ ∈ pairSubgroup d ↔ basePairPerm d * ζ = ζ * basePairPerm d := Iff.rfl

/-- Pointwise membership criterion for `Finpartition.pairSubgroup d`. -/
theorem mem_pairSubgroup_iff_apply {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))} :
    ζ ∈ pairSubgroup d ↔ ∀ x, basePairPerm d (ζ x) = ζ (basePairPerm d x) := by
  rw [mem_pairSubgroup_iff, Equiv.Perm.ext_iff]; rfl

/-- Membership in `Finpartition.pairSubgroup d` is decidable. -/
instance instDecidablePredMemPairSubgroup (d : ℕ) : DecidablePred (· ∈ pairSubgroup d) :=
  fun ζ ↦ decidable_of_iff (basePairPerm d * ζ = ζ * basePairPerm d) mem_pairSubgroup_iff.symm

/-- Canonical embedding `S_{2d} →* S_{2(d + 1)}` fixing the last two indices `2d` and `2d + 1`. -/
def embedPairPermTwo (d : ℕ) :
    Equiv.Perm (Fin (2 * d)) →* Equiv.Perm (Fin (2 * (d + 1))) :=
  (Equiv.Perm.finCastSuccHom (2 * d + 1)).comp (Equiv.Perm.finCastSuccHom (2 * d))

/-- Definitional formula for `Finpartition.embedPairPermTwo`. -/
theorem embedPairPermTwo_def (d : ℕ) :
    embedPairPermTwo d =
      (Equiv.Perm.finCastSuccHom (2 * d + 1)).comp (Equiv.Perm.finCastSuccHom (2 * d)) := by rfl

/-- `Finpartition.embedPairPermTwo` is injective. -/
theorem embedPairPermTwo_injective (d : ℕ) : Function.Injective (embedPairPermTwo d) :=
  (Equiv.Perm.finCastSuccHom_injective (2 * d + 1)).comp
    (Equiv.Perm.finCastSuccHom_injective (2 * d))

/-- Action of `Finpartition.embedPairPermTwo` on indices `< 2d`. -/
theorem embedPairPermTwo_apply_lt {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) (x : Fin (2 * d)) :
    embedPairPermTwo d π₀ ⟨x.1, by omega⟩ = ⟨(π₀ x).1, by omega⟩ := by
  rw [show (⟨x.1, by omega⟩ : Fin (2 * (d + 1))) = x.castSucc.castSucc from Fin.ext rfl,
    embedPairPermTwo_def, MonoidHom.comp_apply, Equiv.Perm.finCastSuccHom_apply_castSucc,
    Equiv.Perm.finCastSuccHom_apply_castSucc]; rfl

/-- `Finpartition.embedPairPermTwo` fixes `2d`. -/
theorem embedPairPermTwo_apply_u0 {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) :
    embedPairPermTwo d π₀ ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ := by
  rw [show (⟨2 * d, by omega⟩ : Fin (2 * (d + 1))) = (Fin.last (2 * d)).castSucc from Fin.ext rfl,
    embedPairPermTwo_def, MonoidHom.comp_apply, Equiv.Perm.finCastSuccHom_apply_castSucc,
    Equiv.Perm.finCastSuccHom_apply_last]

/-- `Finpartition.embedPairPermTwo` fixes `2d + 1`. -/
theorem embedPairPermTwo_apply_u1 {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) :
    embedPairPermTwo d π₀ ⟨2 * d + 1, by omega⟩ = ⟨2 * d + 1, by omega⟩ := by
  rw [show (⟨2 * d + 1, by omega⟩ : Fin (2 * (d + 1))) = Fin.last (2 * d + 1) from Fin.ext rfl,
    embedPairPermTwo_def, MonoidHom.comp_apply, Equiv.Perm.finCastSuccHom_apply_last]

private lemma basePairPerm_succ_lt {d : ℕ} (x : Fin (2 * d)) :
    basePairPerm (d + 1) ⟨x.1, by omega⟩ = ⟨(basePairPerm d x).1, by omega⟩ := by
  obtain ⟨⟨r, b⟩, rfl⟩ := (pairIdxEquiv d).surjective x
  cases b
  · simpa [pairIdxEquiv] using basePairPerm_two_mul (d + 1) r.castSucc
  · simpa [pairIdxEquiv] using basePairPerm_two_mul_add_one (d + 1) r.castSucc

private lemma basePairPerm_succ_mul_embedPairPermTwo {d : ℕ} (g : Equiv.Perm (Fin (2 * d))) :
    basePairPerm (d + 1) * embedPairPermTwo d g =
      embedPairPermTwo d (basePairPerm d * g * basePairPerm d) * basePairPerm (d + 1) := by
  ext x; simp only [Equiv.Perm.mul_apply]
  by_cases hx : x.1 < 2 * d
  · let x₀ : Fin (2 * d) := ⟨x.1, hx⟩
    rw [show x = ⟨x₀.1, by omega⟩ from Fin.ext rfl, embedPairPermTwo_apply_lt,
      basePairPerm_succ_lt, basePairPerm_succ_lt, embedPairPermTwo_apply_lt]
    simp [basePairPerm_apply_apply]
  · by_cases hx0 : x.1 = 2 * d
    · rw [show x = ⟨2 * (Fin.last d).1, by omega⟩ from Fin.ext (by simp [hx0]),
        basePairPerm_two_mul (d + 1) (Fin.last d)]; simp only [Fin.val_last]
      rw [embedPairPermTwo_apply_u1, embedPairPermTwo_apply_u0,
        show basePairPerm (d + 1) ⟨2 * d, by omega⟩ = ⟨2 * d + 1, by omega⟩ from
          basePairPerm_two_mul (d + 1) (Fin.last d)]
    · rw [show x = ⟨2 * (Fin.last d).1 + 1, by omega⟩ from
          Fin.ext (by have := x.2; simp; omega),
        basePairPerm_two_mul_add_one (d + 1) (Fin.last d)]; simp only [Fin.val_last]
      rw [embedPairPermTwo_apply_u0, embedPairPermTwo_apply_u1,
        show basePairPerm (d + 1) ⟨2 * d + 1, by omega⟩ = ⟨2 * d, by omega⟩ from
          basePairPerm_two_mul_add_one (d + 1) (Fin.last d)]

/-- `Finpartition.embedPairPermTwo` maps `pairSubgroup d` into `pairSubgroup (d + 1)`. -/
theorem embedPairPermTwo_mem_pairSubgroup {d : ℕ} {ζ₀ : Equiv.Perm (Fin (2 * d))}
    (hζ₀ : ζ₀ ∈ pairSubgroup d) :
    embedPairPermTwo d ζ₀ ∈ pairSubgroup (d + 1) := by
  rw [mem_pairSubgroup_iff] at hζ₀ ⊢
  rw [basePairPerm_succ_mul_embedPairPermTwo, hζ₀, mul_assoc, basePairPerm_mul_self, mul_one]

private lemma swap_two_mul_mem_pairSubgroup {d : ℕ} (r : Fin d) :
    Equiv.swap (⟨2 * r.1, by omega⟩ : Fin (2 * d)) ⟨2 * r.1 + 1, by omega⟩ ∈ pairSubgroup d := by
  rw [mem_pairSubgroup_iff_apply]
  intro x
  set a0 : Fin (2 * d) := ⟨2 * r.1, by omega⟩
  set a1 : Fin (2 * d) := ⟨2 * r.1 + 1, by omega⟩
  have h0 : basePairPerm d a0 = a1 := basePairPerm_two_mul d r
  have h1 : basePairPerm d a1 = a0 := basePairPerm_two_mul_add_one d r
  by_cases hx0 : x = a0
  · subst hx0; simp [h0, h1]
  · by_cases hx1 : x = a1
    · subst hx1; simp [h0, h1]
    · have hbx0 : basePairPerm d x ≠ a0 := fun h ↦ hx1 (by
        have h' := congrArg (basePairPerm d) h
        simpa [h0, basePairPerm_apply_apply] using h')
      have hbx1 : basePairPerm d x ≠ a1 := fun h ↦ hx0 (by
        have h' := congrArg (basePairPerm d) h
        simpa [h1, basePairPerm_apply_apply] using h')
      rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hbx0 hbx1]

private lemma swap_pair_mem_pairSubgroup {d : ℕ} (r s : Fin d) :
    Equiv.swap (⟨2 * r.1, by omega⟩ : Fin (2 * d)) ⟨2 * s.1, by omega⟩ *
      Equiv.swap (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * d)) ⟨2 * s.1 + 1, by omega⟩ ∈
      pairSubgroup d := by
  set r0 : Fin (2 * d) := ⟨2 * r.1, by omega⟩
  set r1 : Fin (2 * d) := ⟨2 * r.1 + 1, by omega⟩
  set s0 : Fin (2 * d) := ⟨2 * s.1, by omega⟩
  set s1 : Fin (2 * d) := ⟨2 * s.1 + 1, by omega⟩
  have hdisj : Equiv.Perm.Disjoint (Equiv.swap r0 s0) (Equiv.swap r1 s1) := by
    by_cases hrs : r = s
    · subst hrs; intro x; left; simp [r0, s0]
    · rw [Equiv.Perm.disjoint_iff_disjoint_support,
        Equiv.Perm.support_swap (Fin.ne_of_val_ne (by dsimp [r0, s0]; omega)),
        Equiv.Perm.support_swap (Fin.ne_of_val_ne (by dsimp [r1, s1]; omega))]
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, r0, r1, s0, s1]
      omega
  have hc1 : basePairPerm d * Equiv.swap r0 s0 = Equiv.swap r1 s1 * basePairPerm d := by
    rw [Equiv.mul_swap_eq_swap_mul]; simp [r0, r1, s0, s1]
  have hc2 : basePairPerm d * Equiv.swap r1 s1 = Equiv.swap r0 s0 * basePairPerm d := by
    rw [Equiv.mul_swap_eq_swap_mul]; simp [r0, r1, s0, s1]
  rw [mem_pairSubgroup_iff, ← mul_assoc, hc1, mul_assoc, hc2, ← mul_assoc, hdisj.commute.eq]

private def rightCosetRep (d : ℕ) (p : Fin (d + 1) × Bool) :
    Equiv.Perm (Fin (2 * (d + 1))) :=
  let u0 : Fin (2 * (d + 1)) := ⟨2 * d, by omega⟩
  let u1 : Fin (2 * (d + 1)) := ⟨2 * d + 1, by omega⟩
  (if p.2 then 1 else Equiv.swap u0 u1) *
    (Equiv.swap ⟨2 * p.1.1, by omega⟩ u0 * Equiv.swap ⟨2 * p.1.1 + 1, by omega⟩ u1)

private lemma rightCosetRep_mem (d : ℕ) (p : Fin (d + 1) × Bool) :
    rightCosetRep d p ∈ pairSubgroup (d + 1) := by
  dsimp only [rightCosetRep]; refine mul_mem ?_ ?_
  · split_ifs
    · exact one_mem _
    · simpa using swap_two_mul_mem_pairSubgroup (Fin.last d)
  · simpa using swap_pair_mem_pairSubgroup p.1 (Fin.last d)

private lemma rightCosetRep_inv_u1 (d : ℕ) (p : Fin (d + 1) × Bool) :
    (rightCosetRep d p)⁻¹ ⟨2 * d + 1, by omega⟩ = pairIdxEquiv (d + 1) p := by
  refine (rightCosetRep d p).symm_apply_eq.mpr (Eq.symm ?_)
  rcases p with ⟨r, b⟩
  set u0 : Fin (2 * (d + 1)) := ⟨2 * d, by omega⟩
  set u1 : Fin (2 * (d + 1)) := ⟨2 * d + 1, by omega⟩
  have hu01 : u0 ≠ u1 := by simp [u0, u1, Fin.ext_iff]
  by_cases hr : r.1 = d
  · have hr0 : (⟨2 * r.1, by omega⟩ : Fin (2 * (d + 1))) = u0 := Fin.ext (by simp [u0, hr])
    have hr1 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * (d + 1))) = u1 := Fin.ext (by simp [u1, hr])
    cases b <;> simp [rightCosetRep, pairIdxEquiv, u0, u1, hr0, hr1]
  · have hne1 : (⟨2 * r.1, by omega⟩ : Fin (2 * (d + 1))) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hne2 : (⟨2 * r.1, by omega⟩ : Fin (2 * (d + 1))) ≠ u1 := by
      simp [u1, Fin.ext_iff]; have := r.2; omega
    cases b
    · simp only [rightCosetRep, pairIdxEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
        Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · simp only [rightCosetRep, pairIdxEquiv, Equiv.coe_fn_mk, ↓reduceIte, one_mul,
        Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne2.symm hu01.symm]

private lemma exists_embedPairPermTwo_of_fix {d : ℕ} {η : Equiv.Perm (Fin (2 * (d + 1)))}
    (hη : η ∈ pairSubgroup (d + 1)) (hu1 : η ⟨2 * d + 1, by omega⟩ = ⟨2 * d + 1, by omega⟩) :
    ∃ ζ₀ : pairSubgroup d, embedPairPermTwo d ζ₀.1 = η := by
  have hu0 : η ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ := by
    have h := mem_pairSubgroup_iff_apply.mp hη ⟨2 * d + 1, by omega⟩
    have hb1 : basePairPerm (d + 1) ⟨2 * d + 1, by omega⟩ = ⟨2 * d, by omega⟩ :=
      basePairPerm_two_mul_add_one (d + 1) (Fin.last d)
    rw [hu1, hb1] at h; exact h.symm
  have h1 : η ∈ Equiv.Perm.finLastStabilizer (2 * d + 1) :=
    Equiv.Perm.mem_finLastStabilizer_iff.mpr hu1
  set g1 : Equiv.Perm (Fin (2 * d + 1)) :=
    (Equiv.Perm.finCastSuccRangeEquiv (2 * d + 1)).symm ⟨η, h1⟩
  have hg1 : Equiv.Perm.finCastSuccHom (2 * d + 1) g1 = η :=
    Equiv.Perm.finCastSuccHom_finCastSuccRangeEquiv_symm ⟨η, h1⟩
  have h2 : g1 ∈ Equiv.Perm.finLastStabilizer (2 * d) := by
    rw [Equiv.Perm.mem_finLastStabilizer_iff]
    apply Fin.castSucc_injective (2 * d + 1)
    rw [← Equiv.Perm.finCastSuccHom_apply_castSucc, hg1]
    exact hu0
  set ζ₀ : Equiv.Perm (Fin (2 * d)) :=
    (Equiv.Perm.finCastSuccRangeEquiv (2 * d)).symm ⟨g1, h2⟩
  have hζ₀_eq : embedPairPermTwo d ζ₀ = η := by
    rw [embedPairPermTwo_def, MonoidHom.comp_apply,
      Equiv.Perm.finCastSuccHom_finCastSuccRangeEquiv_symm, hg1]
  refine ⟨⟨ζ₀, ?_⟩, hζ₀_eq⟩
  rw [mem_pairSubgroup_iff_apply]
  intro x
  have h := mem_pairSubgroup_iff_apply.mp hη ⟨x.1, by omega⟩
  rw [← hζ₀_eq, embedPairPermTwo_apply_lt, basePairPerm_succ_lt, basePairPerm_succ_lt,
    embedPairPermTwo_apply_lt] at h
  exact Fin.ext (congrArg (Fin.val (n := 2 * (d + 1))) h)

private noncomputable def pairSubgroupStepEquiv (d : ℕ) :
    pairSubgroup d × (Fin (d + 1) × Bool) ≃ pairSubgroup (d + 1) := by
  let f : pairSubgroup d × (Fin (d + 1) × Bool) → pairSubgroup (d + 1) :=
    fun ⟨ζ₀, p⟩ ↦ ⟨embedPairPermTwo d ζ₀.1 * rightCosetRep d p,
      mul_mem (embedPairPermTwo_mem_pairSubgroup ζ₀.2) (rightCosetRep_mem d p)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨ζ₁, p₁⟩ ⟨ζ₂, p₂⟩ h
    have hval : embedPairPermTwo d ζ₁.1 * rightCosetRep d p₁ =
        embedPairPermTwo d ζ₂.1 * rightCosetRep d p₂ := congrArg Subtype.val h
    have hinv := congrArg (fun g : Equiv.Perm (Fin (2 * (d + 1))) ↦
      g⁻¹ ⟨2 * d + 1, by omega⟩) hval
    simp only [mul_inv_rev, Equiv.Perm.mul_apply, ← map_inv (embedPairPermTwo d),
      embedPairPermTwo_apply_u1, rightCosetRep_inv_u1] at hinv
    have hp : p₁ = p₂ := (pairIdxEquiv (d + 1)).injective hinv; subst hp
    rw [Subtype.ext (embedPairPermTwo_injective d (mul_right_cancel hval))]
  · intro ζ
    set p := (pairIdxEquiv (d + 1)).symm (ζ.1⁻¹ ⟨2 * d + 1, by omega⟩)
    set η := ζ.1 * (rightCosetRep d p)⁻¹
    have hη_mem : η ∈ pairSubgroup (d + 1) := mul_mem ζ.2 (inv_mem (rightCosetRep_mem d p))
    have hη_u1 : η ⟨2 * d + 1, by omega⟩ = ⟨2 * d + 1, by omega⟩ := by
      change ζ.1 ((rightCosetRep d p)⁻¹ ⟨2 * d + 1, by omega⟩) = _
      rw [rightCosetRep_inv_u1, (pairIdxEquiv (d + 1)).apply_symm_apply]; simp
    obtain ⟨ζ₀, hζ₀⟩ := exists_embedPairPermTwo_of_fix hη_mem hη_u1
    refine ⟨(ζ₀, p), Subtype.ext ?_⟩
    change embedPairPermTwo d ζ₀.1 * rightCosetRep d p = ζ.1
    rw [hζ₀]; simp [η, mul_assoc]

/-- The order of `Finpartition.pairSubgroup d` is `2 ^ d * d!`. -/
theorem card_pairSubgroup (d : ℕ) : Fintype.card (pairSubgroup d) = 2 ^ d * d.factorial := by
  induction d with
  | zero =>
    have : Unique (pairSubgroup 0) :=
      { default := 1
        uniq := fun ⟨ζ, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ x.elim0) }
    simp
  | succ d ih =>
    rw [← Fintype.card_congr (pairSubgroupStepEquiv d), Fintype.card_prod, Fintype.card_prod,
      ih, Fintype.card_fin, Fintype.card_bool, Nat.pow_succ, Nat.factorial_succ]
    ring

private lemma two_pow_mul_factorial_ne_zero (d : ℕ) : ((2 ^ d * d.factorial : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) d.factorial_pos).ne'

/-- Averaging idempotent `|B_d|⁻¹ ∑_{ζ ∈ B_d} ζ` in `ℂ[S_{2d}]`. -/
noncomputable def pairIdem (d : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) • ∑ ζ : pairSubgroup d, MonoidAlgebra.single ζ.1 1

/-- Definitional formula for `Finpartition.pairIdem`. -/
theorem pairIdem_def (d : ℕ) :
    pairIdem d =
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
        ∑ ζ : pairSubgroup d, MonoidAlgebra.single ζ.1 1 := by rfl

/-- Coefficient of `π` in `Finpartition.pairIdem d`. -/
@[simp]
theorem coeff_pairIdem (d : ℕ) (π : Equiv.Perm (Fin (2 * d))) :
    (pairIdem d).coeff π =
      if π ∈ pairSubgroup d then ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ else 0 := by
  rw [pairIdem_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hπ : π ∈ pairSubgroup d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hπ h, Finset.sum_eq_single ⟨π, hπ⟩]
    · simp
    · intro ζ _ hne
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h ↦ hne (Subtype.ext h.symm))]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hπ, Finset.sum_eq_zero, mul_zero]
    intro ζ _; simp [MonoidAlgebra.coeff_single, show π ≠ ζ.1 from fun h ↦ hπ (h ▸ ζ.2)]

/-- Left invariance of `Finpartition.pairIdem d` under `pairSubgroup d`. -/
theorem single_mul_pairIdem {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ pairSubgroup d) :
    MonoidAlgebra.single ζ 1 * pairIdem d = pairIdem d := by
  rw [pairIdem_def, Algebra.mul_smul_comm]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft (⟨ζ, hζ⟩ : pairSubgroup d)) (fun _ ↦ by simp) fun η _ ↦ ?_
  simp [MonoidAlgebra.single_mul_single]

/-- Right invariance of `Finpartition.pairIdem d` under `pairSubgroup d`. -/
theorem pairIdem_mul_single {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ pairSubgroup d) :
    pairIdem d * MonoidAlgebra.single ζ 1 = pairIdem d := by
  rw [pairIdem_def, Algebra.smul_mul_assoc]; congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_equiv (Equiv.mulRight (⟨ζ, hζ⟩ : pairSubgroup d)) (fun _ ↦ by simp) fun η _ ↦ ?_
  simp [MonoidAlgebra.single_mul_single]

/-- `Finpartition.pairIdem d` is idempotent. -/
@[simp]
theorem pairIdem_mul_self (d : ℕ) : pairIdem d * pairIdem d = pairIdem d := by
  nth_rw 1 [pairIdem_def]
  rw [Algebra.smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ ζ : pairSubgroup d, MonoidAlgebra.single ζ.1 1 * pairIdem d = pairIdem d :=
    fun ζ ↦ single_mul_pairIdem ζ.2
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_pairSubgroup,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (two_pow_mul_factorial_ne_zero d),
    one_smul]

end PairSubgroupAndIdempotent

/-! ### 2. Jucys–Murphy odd-to-even shift and Zinn-Justin–Matsumoto factorization -/

section JMShiftAndZinnJustin

private lemma basePairPerm_lt_two_mul {d : ℕ} {r : Fin d} {i : Fin (2 * d)}
    (hi : i < ⟨2 * r.1, by omega⟩) :
    basePairPerm d i < ⟨2 * r.1, by omega⟩ := by
  obtain ⟨⟨s, b⟩, rfl⟩ := (pairIdxEquiv d).surjective i
  rw [basePairPerm_pairIdxEquiv]
  rw [Fin.lt_def] at hi ⊢
  cases b <;> simp only [pairIdxEquiv, Equiv.coe_fn_mk, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> omega

private lemma swap_pair_odd_even_mem {d : ℕ} (r : Fin d) {i : Fin (2 * d)}
    (hi : i < ⟨2 * r.1, by omega⟩) :
    Equiv.swap (basePairPerm d i) ⟨2 * r.1, by omega⟩ *
      Equiv.swap i ⟨2 * r.1 + 1, by omega⟩ ∈ pairSubgroup d := by
  set a0 : Fin (2 * d) := ⟨2 * r.1, by omega⟩
  set a1 : Fin (2 * d) := ⟨2 * r.1 + 1, by omega⟩
  set i' : Fin (2 * d) := basePairPerm d i
  have hi' : i' < a0 := basePairPerm_lt_two_mul hi
  have ha01 : a0 < a1 := by simp [a0, a1, Fin.lt_def]
  have hdisj : Equiv.Perm.Disjoint (Equiv.swap i' a0) (Equiv.swap i a1) := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support,
      Equiv.Perm.support_swap hi'.ne, Equiv.Perm.support_swap (hi.trans ha01).ne]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨not_or.mpr ⟨basePairPerm_ne_self d i, (hi'.trans ha01).ne⟩,
      not_or.mpr ⟨hi.ne', ha01.ne⟩⟩
  have hc1 : basePairPerm d * Equiv.swap i' a0 = Equiv.swap i a1 * basePairPerm d := by
    rw [Equiv.mul_swap_eq_swap_mul]; simp [i', a0, a1]
  have hc2 : basePairPerm d * Equiv.swap i a1 = Equiv.swap i' a0 * basePairPerm d := by
    rw [Equiv.mul_swap_eq_swap_mul]; simp [i', a0, a1]
  rw [mem_pairSubgroup_iff, ← mul_assoc, hc1, mul_assoc, hc2, ← mul_assoc, hdisj.commute.eq]

/-- Odd-to-even Jucys–Murphy shift on `Finpartition.pairIdem d`:
`J_{2r+1} * pairIdem d = (1 + J_{2r}) * pairIdem d`. -/
theorem jucysMurphy_odd_mul_pairIdem (d : ℕ) (r : Fin d) :
    Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1 + 1, by omega⟩ * pairIdem d =
      (1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩) * pairIdem d := by
  set a0 : Fin (2 * d) := ⟨2 * r.1, by omega⟩
  set a1 : Fin (2 * d) := ⟨2 * r.1 + 1, by omega⟩
  have hfilt : Finset.univ.filter (· < a1) = insert a0 (Finset.univ.filter (· < a0)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, a0, a1]; omega
  rw [Equiv.Perm.jucysMurphy_def ℂ a1, hfilt, Finset.sum_insert (by simp), add_mul, add_mul,
    one_mul, single_mul_pairIdem (swap_two_mul_mem_pairSubgroup r)]
  congr 1
  rw [Equiv.Perm.jucysMurphy_def ℂ a0, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_bij (fun i _ ↦ basePairPerm d i)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, basePairPerm_lt_two_mul (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ (basePairPerm d).injective h)
    (fun j hj ↦ ⟨basePairPerm d j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, basePairPerm_lt_two_mul (Finset.mem_filter.mp hj).2⟩,
      basePairPerm_apply_apply d j⟩)
    (fun i hi ↦ ?_)
  have hmul : MonoidAlgebra.single (Equiv.swap i a1) (1 : ℂ) =
      MonoidAlgebra.single (Equiv.swap (basePairPerm d i) a0) 1 *
        MonoidAlgebra.single (Equiv.swap (basePairPerm d i) a0 * Equiv.swap i a1) 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul]; congr 1; simp [← mul_assoc]
  rw [hmul, mul_assoc, single_mul_pairIdem (swap_pair_odd_even_mem r (Finset.mem_filter.mp hi).2)]

/-- Product of even Jucys–Murphy factors `∏_{r < d} (w + J_{2r})` in `ℂ[S_{2d}]`. -/
noncomputable def evenPairJMProd (d : ℕ) (w : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  ((List.finRange d).map fun r : Fin d ↦
    w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod

/-- Definitional formula for `Finpartition.evenPairJMProd`. -/
theorem evenPairJMProd_def (d : ℕ) (w : ℂ) :
    evenPairJMProd d w =
      ((List.finRange d).map fun r : Fin d ↦
        w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod := by rfl

/-- Coset-loop permutation `(σ * basePairPerm d * σ⁻¹) * basePairPerm d`. -/
def pairCosetLoop {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) : Equiv.Perm (Fin (2 * d)) :=
  (σ * basePairPerm d * σ⁻¹) * basePairPerm d

/-- Definitional formula for `Finpartition.pairCosetLoop`. -/
theorem pairCosetLoop_def {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    pairCosetLoop σ = (σ * basePairPerm d * σ⁻¹) * basePairPerm d := by rfl

private lemma basePairPerm_conj_pairCosetLoop {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    basePairPerm d * pairCosetLoop σ * basePairPerm d = (pairCosetLoop σ)⁻¹ := by
  simp only [pairCosetLoop_def, mul_inv_rev, basePairPerm_inv, mul_assoc, basePairPerm_mul_self,
    mul_one, inv_inv]

/-- Conjugation of `pairCosetLoop σ ^ n` by `basePairPerm d` inverts the exponent. -/
theorem basePairPerm_zpow_pairCosetLoop {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) (n : ℤ)
    (x : Fin (2 * d)) :
    basePairPerm d (((pairCosetLoop σ) ^ n) x) = ((pairCosetLoop σ) ^ (-n)) (basePairPerm d x) := by
  have h1 : basePairPerm d * (pairCosetLoop σ) ^ n * (basePairPerm d)⁻¹ =
      ((pairCosetLoop σ)⁻¹) ^ n := by
    rw [← conj_zpow, basePairPerm_inv, basePairPerm_conj_pairCosetLoop]
  have h2 := congrArg (fun g : Equiv.Perm (Fin (2 * d)) ↦ g (basePairPerm d x)) h1
  simpa [Equiv.Perm.mul_apply, basePairPerm_inv, basePairPerm_apply_apply, inv_zpow, zpow_neg]
    using h2

private lemma conj_basePairPerm_mul_self {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    (σ * basePairPerm d * σ⁻¹) * (σ * basePairPerm d * σ⁻¹) = 1 := by
  calc
    (σ * basePairPerm d * σ⁻¹) * (σ * basePairPerm d * σ⁻¹)
      = σ * (basePairPerm d * ((σ⁻¹ * σ) * basePairPerm d)) * σ⁻¹ := by simp only [mul_assoc]
    _ = 1 := by simp

/-- No element `x` lies in the same `pairCosetLoop σ`-cycle as `basePairPerm d x`. -/
theorem not_sameCycle_basePairPerm {d : ℕ} (σ : Equiv.Perm (Fin (2 * d)))
    (x : Fin (2 * d)) :
    ¬ (pairCosetLoop σ).SameCycle x (basePairPerm d x) := by
  rintro ⟨n, hn⟩
  set w := pairCosetLoop σ
  set u := σ * basePairPerm d * σ⁻¹
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hfix : basePairPerm d ((w ^ k) x) = (w ^ k) x := by
      rw [basePairPerm_zpow_pairCosetLoop, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; ring
    exact basePairPerm_ne_self d _ hfix
  · have hu_mul : u * w = basePairPerm d := by
      dsimp only [w]
      rw [pairCosetLoop_def, ← mul_assoc, conj_basePairPerm_mul_self, one_mul]
    have hfix : u ((w ^ (k + 1)) x) = (w ^ (k + 1)) x := by
      have h1 : u ((w ^ (k + 1)) x) = basePairPerm d ((w ^ k) x) := by
        rw [add_comm k 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        change (u * w) ((w ^ k) x) = _
        rw [hu_mul]
      rw [h1, basePairPerm_zpow_pairCosetLoop, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; ring
    have hfix' : basePairPerm d (σ⁻¹ ((w ^ (k + 1)) x)) = σ⁻¹ ((w ^ (k + 1)) x) := by
      apply σ.injective
      simpa [u, Equiv.Perm.mul_apply] using hfix
    exact basePairPerm_ne_self d _ hfix'

/-- Equivalence relation on `Fin (2 * d)` generated by `basePairPerm d` and `pairCosetLoop σ`. -/
def pairCosetCompSetoid {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) : Setoid (Fin (2 * d)) where
  r x y := (pairCosetLoop σ).SameCycle x y ∨ (pairCosetLoop σ).SameCycle x (basePairPerm d y)
  iseqv :=
    { refl := fun x ↦ Or.inl (Equiv.Perm.SameCycle.refl _ _)
      symm := fun {x y} h ↦ by
        rcases h with h | h
        · exact Or.inl h.symm
        · refine Or.inr ?_
          obtain ⟨n, hn⟩ := h
          refine ⟨n, ?_⟩
          have h1 := congrArg (basePairPerm d) hn
          rw [basePairPerm_zpow_pairCosetLoop, basePairPerm_apply_apply] at h1
          have h2 := congrArg ((pairCosetLoop σ) ^ n) h1
          have hcancel : ((pairCosetLoop σ) ^ n) (((pairCosetLoop σ) ^ (-n)) (basePairPerm d x)) =
              basePairPerm d x := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one,
              id_eq]
          rw [hcancel] at h2
          exact h2.symm
      trans := fun {x y z} hxy hyz ↦ by
        rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
        · exact Or.inl (hxy.trans hyz)
        · exact Or.inr (hxy.trans hyz)
        · refine Or.inr ?_
          obtain ⟨m, hm⟩ := hxy; obtain ⟨n, hn⟩ := hyz
          refine ⟨m - n, ?_⟩
          have h1 := congrArg (basePairPerm d) hn
          rw [basePairPerm_zpow_pairCosetLoop] at h1
          rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, hm, h1]
        · refine Or.inl ?_
          obtain ⟨m, hm⟩ := hxy; obtain ⟨n, hn⟩ := hyz
          refine ⟨m - n, ?_⟩
          have h1 := congrArg (basePairPerm d) hn
          rw [basePairPerm_zpow_pairCosetLoop, basePairPerm_apply_apply] at h1
          rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, hm, h1] }

/-- Equivalence relation defining `Finpartition.pairCosetCompSetoid`. -/
theorem pairCosetCompSetoid_iff {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) (x y : Fin (2 * d)) :
    (pairCosetCompSetoid σ).r x y ↔
      (pairCosetLoop σ).SameCycle x y ∨ (pairCosetLoop σ).SameCycle x (basePairPerm d y) := by rfl

private lemma orbitCount_pairCosetLoop_eq_two_mul_card_quotient {d : ℕ}
    (σ : Equiv.Perm (Fin (2 * d))) :
    TauCeti.orbitCount (pairCosetLoop σ) = 2 * Nat.card (Quotient (pairCosetCompSetoid σ)) := by
  classical
  rw [TauCeti.orbitCount_def]
  let S₁ := Equiv.Perm.SameCycle.setoid (pairCosetLoop σ)
  let S₂ := pairCosetCompSetoid σ
  let e : Quotient S₂ × Bool ≃ Quotient S₁ :=
    { toFun := fun ⟨C, b⟩ ↦
        if b then Quotient.mk S₁ (basePairPerm d (Quotient.out C))
        else Quotient.mk S₁ (Quotient.out C)
      invFun := Quotient.lift (s := S₁) (fun x ↦
          let C := Quotient.mk S₂ x
          (C, !decide ((pairCosetLoop σ).SameCycle (Quotient.out C) x))) (by
        intro x y hxy
        have hxy' : (pairCosetLoop σ).SameCycle x y := hxy
        have hC : Quotient.mk S₂ x = Quotient.mk S₂ y := Quotient.sound (s := S₂) (Or.inl hxy')
        refine Prod.ext hC ?_
        dsimp only; rw [hC]; congr 1
        exact decide_eq_decide.mpr ⟨fun h ↦ h.trans hxy', fun h ↦ h.trans hxy'.symm⟩)
      left_inv := fun ⟨C, b⟩ ↦ by
        have hC0 : Quotient.mk S₂ (Quotient.out C) = C := Quotient.out_eq C
        have hC1 : Quotient.mk S₂ (basePairPerm d (Quotient.out C)) = C :=
          (Quotient.sound (s := S₂) (Or.inr (Equiv.Perm.SameCycle.refl _ _))).trans hC0
        cases b
        · simp [hC0, Equiv.Perm.SameCycle.refl]
        · simp [hC1, not_sameCycle_basePairPerm]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | _ x =>
          set C := Quotient.mk S₂ x
          have hrel : S₂.r (Quotient.out C) x := Quotient.exact (Quotient.out_eq C)
          change (if !decide ((pairCosetLoop σ).SameCycle (Quotient.out C) x) then
              Quotient.mk S₁ (basePairPerm d (Quotient.out C))
            else Quotient.mk S₁ (Quotient.out C)) = Quotient.mk S₁ x
          by_cases hsc : (pairCosetLoop σ).SameCycle (Quotient.out C) x
          · simp only [hsc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact Quotient.sound (s := S₁) hsc
          · simp only [hsc, decide_false, Bool.not_false, ↓reduceIte]
            rcases hrel with h | h
            · exact absurd h hsc
            · exact Quotient.sound (s := S₁) (by
                obtain ⟨n, hn⟩ := h
                refine ⟨-n, ?_⟩
                have h1 := congrArg (basePairPerm d) hn
                rw [basePairPerm_zpow_pairCosetLoop, basePairPerm_apply_apply] at h1
                exact h1) }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    mul_comm]

/-- Number of alternating pair-coset loop components of `σ : Equiv.Perm (Fin (2 * d))`. -/
noncomputable def pairCosetCompCount {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) : ℕ :=
  TauCeti.orbitCount (pairCosetLoop σ) / 2

private lemma two_mul_pairCosetCompCount {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    2 * pairCosetCompCount σ = TauCeti.orbitCount (pairCosetLoop σ) := by
  rw [pairCosetCompCount, orbitCount_pairCosetLoop_eq_two_mul_card_quotient]; omega

/-- `Finpartition.pairCosetCompCount σ` equals the number of equivalence classes of
`Finpartition.pairCosetCompSetoid σ`. -/
theorem pairCosetCompCount_eq_card_quotient {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    pairCosetCompCount σ = Nat.card (Quotient (pairCosetCompSetoid σ)) := by
  have h1 := two_mul_pairCosetCompCount σ
  rw [orbitCount_pairCosetLoop_eq_two_mul_card_quotient] at h1; omega

/-- `Finpartition.pairCosetCompCount` is bounded above by `d`. -/
theorem pairCosetCompCount_le {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    pairCosetCompCount σ ≤ d := by
  have h1 := two_mul_pairCosetCompCount σ
  have h2 := (pairCosetLoop σ).orbitCount_fin_le
  omega

/-- The identity permutation has `d` pair-coset components. -/
@[simp]
theorem pairCosetCompCount_one (d : ℕ) :
    pairCosetCompCount (1 : Equiv.Perm (Fin (2 * d))) = d := by
  have hloop : pairCosetLoop (1 : Equiv.Perm (Fin (2 * d))) = 1 := by
    simp [pairCosetLoop_def]
  have h1 := two_mul_pairCosetCompCount (1 : Equiv.Perm (Fin (2 * d)))
  rw [hloop, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  omega

/-- Inversion preserves `Finpartition.pairCosetCompCount`. -/
@[simp]
theorem pairCosetCompCount_inv {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    pairCosetCompCount σ⁻¹ = pairCosetCompCount σ := by
  have hconj : pairCosetLoop σ⁻¹ = σ⁻¹ * (pairCosetLoop σ)⁻¹ * σ := by
    simp [pairCosetLoop_def, mul_assoc]
  have h1 := two_mul_pairCosetCompCount σ⁻¹
  have h2 := two_mul_pairCosetCompCount σ
  have h3 : TauCeti.orbitCount (σ⁻¹ * (pairCosetLoop σ)⁻¹ * σ) =
      TauCeti.orbitCount (pairCosetLoop σ)⁻¹ := by
    simpa [mul_assoc] using TauCeti.orbitCount_conj σ⁻¹ (pairCosetLoop σ)⁻¹
  rw [hconj, h3, Equiv.Perm.orbitCount_inv, ← h2] at h1
  omega

/-- Bi-invariance of `Finpartition.pairCosetCompCount` under `Finpartition.pairSubgroup d`. -/
theorem pairCosetCompCount_mul_mem {d : ℕ} {ζ₁ ζ₂ : Equiv.Perm (Fin (2 * d))}
    (hζ₁ : ζ₁ ∈ pairSubgroup d) (hζ₂ : ζ₂ ∈ pairSubgroup d) (π : Equiv.Perm (Fin (2 * d))) :
    pairCosetCompCount (ζ₁ * π * ζ₂) = pairCosetCompCount π := by
  have h1 : pairCosetLoop (ζ₁ * π * ζ₂) = ζ₁ * pairCosetLoop π * ζ₁⁻¹ := by
    have hz1 : ζ₁⁻¹ * basePairPerm d = basePairPerm d * ζ₁⁻¹ :=
      (mem_pairSubgroup_iff.mp (inv_mem hζ₁)).symm
    have hz2 : ζ₂ * basePairPerm d * ζ₂⁻¹ = basePairPerm d := by
      rw [← mem_pairSubgroup_iff.mp hζ₂, mul_assoc, mul_inv_cancel, mul_one]
    simp only [pairCosetLoop_def, mul_inv_rev]
    calc
      ζ₁ * π * ζ₂ * basePairPerm d * (ζ₂⁻¹ * (π⁻¹ * ζ₁⁻¹)) * basePairPerm d
        = ζ₁ * π * (ζ₂ * basePairPerm d * ζ₂⁻¹) * π⁻¹ * (ζ₁⁻¹ * basePairPerm d) := by
            simp only [mul_assoc]
      _ = ζ₁ * π * basePairPerm d * π⁻¹ * (basePairPerm d * ζ₁⁻¹) := by rw [hz2, hz1]
      _ = ζ₁ * (π * basePairPerm d * π⁻¹ * basePairPerm d) * ζ₁⁻¹ := by simp only [mul_assoc]
  have h2 := two_mul_pairCosetCompCount (ζ₁ * π * ζ₂)
  rw [h1, TauCeti.orbitCount_conj, ← two_mul_pairCosetCompCount π] at h2
  omega

private lemma orbitCount_finCastSuccHom {n : ℕ} (g : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (Equiv.Perm.finCastSuccHom n g) = TauCeti.orbitCount g + 1 := by
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition,
    Equiv.Perm.orbitCount_eq_card_parts_partition, Equiv.Perm.parts_partition_finCastSuccHom,
    Multiset.card_cons]

private lemma orbitCount_embedPairPermTwo {d : ℕ} (w : Equiv.Perm (Fin (2 * d))) :
    TauCeti.orbitCount (embedPairPermTwo d w) = TauCeti.orbitCount w + 2 := by
  rw [embedPairPermTwo_def, MonoidHom.comp_apply, orbitCount_finCastSuccHom,
    orbitCount_finCastSuccHom]

private lemma pairCosetLoop_embedPairPermTwo {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) :
    pairCosetLoop (embedPairPermTwo d π₀) = embedPairPermTwo d (pairCosetLoop π₀) := by
  rw [pairCosetLoop_def, pairCosetLoop_def, ← map_inv (embedPairPermTwo d),
    mul_assoc (embedPairPermTwo d π₀), basePairPerm_succ_mul_embedPairPermTwo, ← mul_assoc,
    ← map_mul, mul_assoc _ (basePairPerm (d + 1)), basePairPerm_mul_self, mul_one]
  simp [mul_assoc]

private lemma pairCosetCompCount_embedPairPermTwo {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) :
    pairCosetCompCount (embedPairPermTwo d π₀) = pairCosetCompCount π₀ + 1 := by
  have h1 := two_mul_pairCosetCompCount (embedPairPermTwo d π₀)
  rw [pairCosetLoop_embedPairPermTwo, orbitCount_embedPairPermTwo,
    ← two_mul_pairCosetCompCount] at h1
  omega

private lemma pairCosetLoop_swap_mul {d : ℕ} (a b : Fin (2 * d)) (σ : Equiv.Perm (Fin (2 * d))) :
    pairCosetLoop (Equiv.swap a b * σ) =
      Equiv.swap a b *
        (Equiv.swap ((σ * basePairPerm d * σ⁻¹) a) ((σ * basePairPerm d * σ⁻¹) b) *
          pairCosetLoop σ) := by
  set b0 := basePairPerm d
  set u := σ * b0 * σ⁻¹
  have hu_inv : u⁻¹ = u := by simp [u, b0, mul_assoc]
  have hu_sq : u * u = 1 := conj_basePairPerm_mul_self σ
  have hc : u * Equiv.swap a b * u = Equiv.swap (u a) (u b) := by
    have hc' : u * Equiv.swap a b * u⁻¹ = Equiv.swap (u a) (u b) := by
      rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
    rwa [hu_inv] at hc'
  rw [pairCosetLoop_def, pairCosetLoop_def]
  calc
    (Equiv.swap a b * σ) * b0 * (Equiv.swap a b * σ)⁻¹ * b0
      = Equiv.swap a b * (u * Equiv.swap a b * 1) * b0 := by simp [u, mul_assoc]
    _ = Equiv.swap a b * (u * Equiv.swap a b * u) * (u * b0) := by
          rw [← hu_sq]; simp only [mul_assoc]
    _ = Equiv.swap a b * (Equiv.swap (u a) (u b) * (u * b0)) := by rw [hc, mul_assoc]

private lemma pairCosetCompCount_swap_embedPairPermTwo {d : ℕ} (i : Fin (2 * d))
    (π₀ : Equiv.Perm (Fin (2 * d))) :
    pairCosetCompCount
      (Equiv.swap ⟨i.1, by omega⟩ ⟨2 * d, by omega⟩ * embedPairPermTwo d π₀) =
        pairCosetCompCount π₀ := by
  set i' : Fin (2 * (d + 1)) := ⟨i.1, by omega⟩
  set u0 : Fin (2 * (d + 1)) := ⟨2 * d, by omega⟩
  set u1 : Fin (2 * (d + 1)) := ⟨2 * d + 1, by omega⟩
  set σ : Equiv.Perm (Fin (2 * (d + 1))) := embedPairPermTwo d π₀
  set b0 := basePairPerm (d + 1)
  set j' : Fin (2 * (d + 1)) := ⟨(π₀ (basePairPerm d (π₀⁻¹ i))).1, by omega⟩
  have hσ_b_i : (σ * b0 * σ⁻¹) i' = j' := by
    simp only [σ, b0, i', j', Equiv.Perm.mul_apply, ← map_inv (embedPairPermTwo d)]
    rw [embedPairPermTwo_apply_lt, basePairPerm_succ_lt, embedPairPermTwo_apply_lt]
  have hσ_b_u0 : (σ * b0 * σ⁻¹) u0 = u1 := by
    simp only [σ, Equiv.Perm.mul_apply, ← map_inv (embedPairPermTwo d)]
    rw [embedPairPermTwo_apply_u0, show b0 u0 = u1 from basePairPerm_two_mul (d + 1) (Fin.last d),
      embedPairPermTwo_apply_u1]
  have hloop_eq : pairCosetLoop (Equiv.swap i' u0 * σ) =
      Equiv.swap i' u0 * (Equiv.swap j' u1 * pairCosetLoop σ) := by
    rw [pairCosetLoop_swap_mul, hσ_b_i, hσ_b_u0]
  set w := pairCosetLoop σ
  have hw_eq : w = embedPairPermTwo d (pairCosetLoop π₀) := pairCosetLoop_embedPairPermTwo π₀
  have hw_u1 : w u1 = u1 := by rw [hw_eq]; exact embedPairPermTwo_apply_u1 _
  have hw_u0 : w u0 = u0 := by rw [hw_eq]; exact embedPairPermTwo_apply_u0 _
  have hj_ne_u1 : j' ≠ u1 := by simp [j', u1, Fin.ext_iff]; omega
  have hj_ne_u0 : j' ≠ u0 := by simp [j', u0, Fin.ext_iff]; omega
  have hi_ne_u0 : i' ≠ u0 := by simp [i', u0, Fin.ext_iff]; omega
  have hu1_ne_u0 : u1 ≠ u0 := by simp [u1, u0, Fin.ext_iff]
  have horb1 : TauCeti.orbitCount (Equiv.swap j' u1 * w) = TauCeti.orbitCount w - 1 := by
    rw [w.orbitCount_swap_mul_ite hj_ne_u1,
      ite_eq_right_iff.mpr fun h ↦ absurd (h.eq_of_right hw_u1) hj_ne_u1]
  have hw1_u0 : (Equiv.swap j' u1 * w) u0 = u0 := by
    rw [Equiv.Perm.mul_apply, hw_u0, Equiv.swap_apply_of_ne_of_ne hj_ne_u0.symm hu1_ne_u0.symm]
  have horb2 : TauCeti.orbitCount (Equiv.swap i' u0 * (Equiv.swap j' u1 * w)) =
      TauCeti.orbitCount (Equiv.swap j' u1 * w) - 1 := by
    rw [(Equiv.swap j' u1 * w).orbitCount_swap_mul_ite hi_ne_u0,
      ite_eq_right_iff.mpr fun h ↦ absurd (h.eq_of_right hw1_u0) hi_ne_u0]
  have hc_lhs := two_mul_pairCosetCompCount (Equiv.swap i' u0 * σ)
  have hc_w : TauCeti.orbitCount w = 2 * pairCosetCompCount π₀ + 2 := by
    rw [hw_eq, orbitCount_embedPairPermTwo, ← two_mul_pairCosetCompCount]
  rw [hloop_eq, horb2, horb1, hc_w] at hc_lhs; omega

/-- Pushforward of `Equiv.Perm.jucysMurphy` along `Finpartition.embedPairPermTwo`. -/
theorem mapDomainAlgHom_embedPairPermTwo_jucysMurphy {d : ℕ} (k : Fin (2 * d)) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d) (Equiv.Perm.jucysMurphy ℂ k) =
      Equiv.Perm.jucysMurphy ℂ ⟨k.1, by omega⟩ := by
  rw [show (⟨k.1, by omega⟩ : Fin (2 * (d + 1))) = k.castSucc.castSucc from Fin.ext rfl,
    embedPairPermTwo_def, MonoidAlgebra.mapDomainAlgHom_comp, AlgHom.comp_apply,
    Equiv.Perm.finCastSuccHom_def (2 * d), mapDomainAlgHom_finSumPerm_jucysMurphy,
    Equiv.Perm.finCastSuccHom_def (2 * d + 1), mapDomainAlgHom_finSumPerm_jucysMurphy]

/-- Inductive step for `Finpartition.evenPairJMProd`. -/
theorem evenPairJMProd_succ (d : ℕ) (w : ℂ) :
    evenPairJMProd (d + 1) w =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d) (evenPairJMProd d w) *
        (w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) := by
  have hmap_list (L : List (Fin d)) :
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d)
        ((L.map fun r : Fin d ↦ w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod) =
      ((L.map Fin.castSucc).map fun r : Fin (d + 1) ↦
        w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod := by
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, map_add, map_smul, map_one,
        mapDomainAlgHom_embedPairPermTwo_jucysMurphy, Fin.val_castSucc]
  rw [evenPairJMProd_def (d + 1) w, List.finRange_succ_last, List.map_append, List.prod_append,
    evenPairJMProd_def d w, hmap_list]; simp

private lemma commute_mapDomain_embedPairPermTwo_jucysMurphy_two_mul (d : ℕ)
    (x : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) (w : ℂ) :
    Commute (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d) x)
      (w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) := by
  have hjm : Commute (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d) x)
      (Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) := by
    induction x using MonoidAlgebra.induction_on with
    | of π₀ =>
      rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply]
      refine commute_of_jucysMurphy_of_le_imp ℂ fun m hm ↦ ?_
      rw [Fin.le_def] at hm; dsimp only at hm
      by_cases hm0 : m.1 = 2 * d
      · rw [show m = ⟨2 * d, by omega⟩ from Fin.ext hm0, embedPairPermTwo_apply_u0]
      · rw [show m = ⟨2 * d + 1, by omega⟩ from Fin.ext (by have := m.2; dsimp; omega),
          embedPairPermTwo_apply_u1]
    | add a b iha ihb => rw [map_add]; exact iha.add_left ihb
    | smul c a iha => rw [map_smul]; exact iha.smul_left c
  have hc_one : Commute (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d) x) (w • 1) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_right w _
  exact hc_one.add_right hjm

private lemma pairIdem_succ (d : ℕ) :
    pairIdem (d + 1) =
      (((2 * (d + 1) : ℕ) : ℂ)⁻¹) •
        (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d) (pairIdem d) *
          ∑ p : Fin (d + 1) × Bool, MonoidAlgebra.single (rightCosetRep d p) 1) := by
  rw [pairIdem_def, ← Equiv.sum_comp (pairSubgroupStepEquiv d), Fintype.sum_prod_type,
    pairIdem_def, map_smul, map_sum, Algebra.smul_mul_assoc, smul_smul, Finset.sum_mul]
  have hsc : (((2 ^ (d + 1) * (d + 1).factorial : ℕ) : ℂ)⁻¹) =
      (((2 * (d + 1) : ℕ) : ℂ)⁻¹) * (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) := by
    rw [← mul_inv]; congr 1; push_cast [Nat.pow_succ, Nat.factorial_succ]; ring
  rw [hsc]; congr 1; refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  change MonoidAlgebra.single (embedPairPermTwo d ζ₀.1 * rightCosetRep d p) 1 = _
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.single_mul_single, one_mul]

private def stepSwap (d : ℕ) : Option (Fin (2 * d)) → Equiv.Perm (Fin (2 * (d + 1)))
  | none => 1
  | some i => Equiv.swap ⟨i.1, by omega⟩ ⟨2 * d, by omega⟩

private noncomputable def permStepEquiv (d : ℕ) :
    Option (Fin (2 * d)) × Equiv.Perm (Fin (2 * d)) × (Fin (d + 1) × Bool) ≃
      Equiv.Perm (Fin (2 * (d + 1))) := by
  let f : Option (Fin (2 * d)) × Equiv.Perm (Fin (2 * d)) × (Fin (d + 1) × Bool) →
      Equiv.Perm (Fin (2 * (d + 1))) :=
    fun ⟨t, π₀, p⟩ ↦ stepSwap d t * embedPairPermTwo d π₀ * rightCosetRep d p
  have hinj : Function.Injective f := by
    rintro ⟨t₁, π₁, p₁⟩ ⟨t₂, π₂, p₂⟩ h
    change stepSwap d t₁ * embedPairPermTwo d π₁ * rightCosetRep d p₁ =
      stepSwap d t₂ * embedPairPermTwo d π₂ * rightCosetRep d p₂ at h
    have hfix (t : Option (Fin (2 * d))) (π₀ : Equiv.Perm (Fin (2 * d))) :
        (stepSwap d t * embedPairPermTwo d π₀)⁻¹ ⟨2 * d + 1, by omega⟩ = ⟨2 * d + 1, by omega⟩ := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, embedPairPermTwo_apply_u1]
      cases t with
      | none => rfl
      | some i =>
        dsimp only [stepSwap]
        exact (Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by have := i.2; dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))).symm
    have hinv : (rightCosetRep d p₁)⁻¹
        ((stepSwap d t₁ * embedPairPermTwo d π₁)⁻¹ ⟨2 * d + 1, by omega⟩) =
      (rightCosetRep d p₂)⁻¹
        ((stepSwap d t₂ * embedPairPermTwo d π₂)⁻¹ ⟨2 * d + 1, by omega⟩) :=
      congrArg (fun g : Equiv.Perm (Fin (2 * (d + 1))) ↦ g⁻¹ ⟨2 * d + 1, by omega⟩) h
    rw [hfix t₁ π₁, hfix t₂ π₂, rightCosetRep_inv_u1, rightCosetRep_inv_u1] at hinv
    have hp : p₁ = p₂ := (pairIdxEquiv (d + 1)).injective hinv; subst hp
    have hmid := mul_right_cancel h
    have hu0 := congrArg (fun g : Equiv.Perm (Fin (2 * (d + 1))) ↦ g ⟨2 * d, by omega⟩) hmid
    simp only [Equiv.Perm.mul_apply, embedPairPermTwo_apply_u0] at hu0
    have ht : t₁ = t₂ := by
      cases t₁ <;> cases t₂
      · rfl
      · simp only [stepSwap, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_right, Fin.ext_iff] at hu0
        omega
      · simp only [stepSwap, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_right, Fin.ext_iff] at hu0
        omega
      · simp only [stepSwap, Equiv.swap_apply_right, Fin.ext_iff] at hu0
        exact congrArg some (Fin.ext hu0)
    subst ht; rw [embedPairPermTwo_injective d (mul_left_cancel hmid)]
  have hcard :
      Fintype.card (Option (Fin (2 * d)) × Equiv.Perm (Fin (2 * d)) × (Fin (d + 1) × Bool)) =
        Fintype.card (Equiv.Perm (Fin (2 * (d + 1)))) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_option,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_bool, show 2 * (d + 1) = (2 * d + 1) + 1 by omega,
      Nat.factorial_succ (2 * d + 1), Nat.factorial_succ (2 * d)]; ring
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma stepFactor_eq_sum_option (d : ℕ) (w : ℂ) :
    (w • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * (d + 1))))) +
      Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) =
      ∑ t : Option (Fin (2 * d)),
        (match t with | none => w | some _ => 1) • MonoidAlgebra.single (stepSwap d t) 1 := by
  rw [Fintype.sum_option, stepSwap]; congr 1
  rw [Equiv.Perm.jucysMurphy_def]
  let emb : Fin (2 * d) ↪ Fin (2 * (d + 1)) :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hfilt : (Finset.univ.filter fun x : Fin (2 * (d + 1)) ↦ x < ⟨2 * d, by omega⟩) =
      (Finset.univ : Finset (Fin (2 * d))).map emb := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2⟩
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_smul]; rfl

/-- Orthogonal coset-loop weighted sum `|B_d|⁻¹ ∑_{π ∈ S_{2d}} z ^ (pairCosetCompCount π) • π`. -/
noncomputable def pairOrthoSum (d : ℕ) (z : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin (2 * d)), z ^ pairCosetCompCount π • MonoidAlgebra.single π 1

/-- Definitional formula for `Finpartition.pairOrthoSum`. -/
theorem pairOrthoSum_def (d : ℕ) (z : ℂ) :
    pairOrthoSum d z =
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
        ∑ π : Equiv.Perm (Fin (2 * d)),
          z ^ pairCosetCompCount π • MonoidAlgebra.single π 1 := by rfl

/-- **Zinn-Justin–Matsumoto factorization**:
`pairOrthoSum d z = evenPairJMProd d z * pairIdem d`. -/
theorem pairOrthoSum_eq_evenPairJMProd_mul_pairIdem (d : ℕ) (z : ℂ) :
    pairOrthoSum d z = evenPairJMProd d z * pairIdem d := by
  induction d with
  | zero =>
    refine MonoidAlgebra.ext (Finsupp.ext fun π ↦ ?_)
    have hπ : π = 1 := Equiv.ext fun x ↦ x.elim0
    subst hπ
    rw [evenPairJMProd_def, List.finRange_zero, List.map_nil, List.prod_nil, one_mul,
      coeff_pairIdem]
    simp [pairOrthoSum_def]
  | succ d ih =>
    have hc := commute_mapDomain_embedPairPermTwo_jucysMurphy_two_mul d (evenPairJMProd d z) z
    have hstep : evenPairJMProd (d + 1) z * pairIdem (d + 1) =
        (((2 * (d + 1) : ℕ) : ℂ)⁻¹) •
          ((z • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) *
            MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d) (pairOrthoSum d z) *
            ∑ p : Fin (d + 1) × Bool, MonoidAlgebra.single (rightCosetRep d p) 1) := by
      rw [pairIdem_succ, evenPairJMProd_succ, Algebra.mul_smul_comm]; congr 1
      rw [hc.eq, ih, map_mul]; simp only [mul_assoc]
    rw [hstep]
    have hmap : MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d) (pairOrthoSum d z) =
        (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
          ∑ π₀ : Equiv.Perm (Fin (2 * d)),
            MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPairPermTwo d)
              (z ^ pairCosetCompCount π₀ • MonoidAlgebra.single π₀ 1) := by
      simp [pairOrthoSum_def, map_smul, map_sum]
    rw [hmap, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, stepFactor_eq_sum_option]
    have hsc : (((2 * (d + 1) : ℕ) : ℂ)⁻¹) * (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) =
        (((2 ^ (d + 1) * (d + 1).factorial : ℕ) : ℂ)⁻¹) := by
      rw [← mul_inv]; congr 1; push_cast [Nat.pow_succ, Nat.factorial_succ]; ring
    rw [hsc, pairOrthoSum_def]; congr 1
    rw [← Equiv.sum_comp (permStepEquiv d), Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun π₀ _ ↦ ?_
    have hκ_right (g : Equiv.Perm (Fin (2 * (d + 1)))) :
        pairCosetCompCount (g * rightCosetRep d p) = pairCosetCompCount g := by
      simpa using pairCosetCompCount_mul_mem (one_mem _) (rightCosetRep_mem d p) g
    change z ^ pairCosetCompCount (stepSwap d t * embedPairPermTwo d π₀ * rightCosetRep d p) •
        MonoidAlgebra.single (stepSwap d t * embedPairPermTwo d π₀ * rightCosetRep d p) 1 = _
    rw [hκ_right]
    cases t with
    | none =>
      simp only [stepSwap, one_mul, pairCosetCompCount_embedPairPermTwo, pow_succ, map_smul,
        MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        MonoidAlgebra.single_mul_single, mul_one]
    | some i =>
      simp only [stepSwap, pairCosetCompCount_swap_embedPairPermTwo, map_smul,
        MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        MonoidAlgebra.single_mul_single, mul_one]

end JMShiftAndZinnJustin

/-! ### Section 3: Hyperoctahedral Hecke Algebra Commutativity -/

section HeckeCommutativity

private lemma exists_inv_eq_pairSubgroup_mul_self {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    ∃ ζ ∈ pairSubgroup d, σ⁻¹ = ζ * σ * ζ := by
  classical
  set b := basePairPerm d
  set u := σ * b * σ⁻¹
  set w := pairCosetLoop σ
  set S := pairCosetCompSetoid σ
  have hneg_wd (x₀ : Fin (2 * d)) {n₁ n₂ : ℤ} (h : (w ^ n₁) x₀ = (w ^ n₂) x₀) :
      (w ^ (-n₁)) x₀ = (w ^ (-n₂)) x₀ := by
    have h1 := congrArg (w ^ (-n₁ - n₂)) h
    have he1 : -n₁ - n₂ + n₁ = -n₂ := by ring
    have he2 : -n₁ - n₂ + n₂ = -n₁ := by ring
    simp only [← Equiv.Perm.mul_apply, ← zpow_add, he1, he2] at h1
    exact h1.symm
  have hspec (z : Fin (2 * d)) :
      let x₀ := Quotient.out (Quotient.mk S z)
      (∃ n : ℤ, (w ^ n) x₀ = z) ∨ (∃ n : ℤ, (w ^ n) x₀ = b z) :=
    (pairCosetCompSetoid_iff σ _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk S z)))
  let f (z : Fin (2 * d)) : Fin (2 * d) :=
    let x₀ := Quotient.out (Quotient.mk S z)
    if h : ∃ n : ℤ, (w ^ n) x₀ = z then (w ^ (-(Classical.choose h))) x₀
    else b ((w ^ (-(Classical.choose ((hspec z).resolve_left h)) - 1)) x₀)
  have hf_case1 (C : Quotient S) (n : ℤ) :
      f ((w ^ n) (Quotient.out C)) = (w ^ (-n)) (Quotient.out C) := by
    set x₀ := Quotient.out C
    have hC : Quotient.mk S ((w ^ n) x₀) = C :=
      (Quotient.sound (s := S) ((pairCosetCompSetoid_iff σ _ _).mpr (Or.inl ⟨-n, by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one,
          id_eq]⟩))).trans (Quotient.out_eq C)
    dsimp only [f]
    split_ifs with hex
    · set m := Classical.choose hex
      have hch : (w ^ m) x₀ = (w ^ n) x₀ := by
        have h' : (w ^ m) (Quotient.out (Quotient.mk S ((w ^ n) x₀))) = (w ^ n) x₀ :=
          Classical.choose_spec hex
        rwa [hC] at h'
      rw [hC]; exact hneg_wd x₀ hch
    · exact absurd ⟨n, by rw [hC]⟩ hex
  have hf_case2 (C : Quotient S) (n : ℤ) :
      f (b ((w ^ n) (Quotient.out C))) = b ((w ^ (-n - 1)) (Quotient.out C)) := by
    set x₀ := Quotient.out C
    have hC : Quotient.mk S (b ((w ^ n) x₀)) = C :=
      (Quotient.sound (s := S) ((pairCosetCompSetoid_iff σ _ _).mpr (Or.inr ⟨n, by
        have h1 := basePairPerm_zpow_pairCosetLoop σ (-n) ((w ^ n) x₀)
        rw [neg_neg] at h1; rw [← h1]; congr 1
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Equiv.Perm.coe_one, id_eq]⟩))).trans (Quotient.out_eq C)
    have hnot : ¬ ∃ m : ℤ, (w ^ m) (Quotient.out (Quotient.mk S (b ((w ^ n) x₀)))) =
        b ((w ^ n) x₀) := by
      rw [hC]; rintro ⟨m, hm⟩
      apply not_sameCycle_basePairPerm σ ((w ^ n) x₀)
      refine ⟨m - n, ?_⟩
      have hexp : m - n + n = m := by ring
      rw [← Equiv.Perm.mul_apply, ← zpow_add, hexp]; exact hm
    dsimp only [f]; split_ifs
    set m := Classical.choose ((hspec (b ((w ^ n) x₀))).resolve_left hnot)
    have hch : (w ^ m) x₀ = (w ^ n) x₀ := by
      have h' : (w ^ m) (Quotient.out (Quotient.mk S (b ((w ^ n) x₀)))) = b (b ((w ^ n) x₀)) :=
        Classical.choose_spec ((hspec (b ((w ^ n) x₀))).resolve_left hnot)
      rwa [hC, basePairPerm_apply_apply] at h'
    rw [hC, sub_eq_add_neg, sub_eq_add_neg, add_comm (-m), add_comm (-n), zpow_add, zpow_add,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hneg_wd x₀ hch]
  have hf_inv (z : Fin (2 * d)) : f (f z) = z := by
    set C := Quotient.mk S z
    rcases hspec z with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [← hn, hf_case1 C n, hf_case1 C (-n), neg_neg]
    · have hz : z = b ((w ^ n) (Quotient.out C)) := by rw [hn, basePairPerm_apply_apply]
      have hexp : -(-n - 1) - 1 = n := by ring
      rw [hz, hf_case2 C n, hf_case2 C (-n - 1), hexp]
  let η : Equiv.Perm (Fin (2 * d)) := ⟨f, f, hf_inv, hf_inv⟩
  have hη_sq : η * η = 1 := Equiv.ext hf_inv
  have hη_conj : η * b * η = u := by
    refine Equiv.ext fun z ↦ ?_
    change f (b (f z)) = u z
    set C := Quotient.mk S z
    rcases hspec z with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [← hn, hf_case1 C n, hf_case2 C (-n)]
      have hu2 : u * u = 1 := by
        calc (σ * b * σ⁻¹) * (σ * b * σ⁻¹) = σ * (b * ((σ⁻¹ * σ) * b)) * σ⁻¹ := by
              simp only [mul_assoc]
          _ = 1 := by simp [b]
      have huw : u * w = b := by
        dsimp only [w]; rw [pairCosetLoop_def, ← mul_assoc, hu2, one_mul]
      have h1 : (w ^ n) (Quotient.out C) = w ((w ^ (n - 1)) (Quotient.out C)) := by
        nth_rw 1 [show n = 1 + (n - 1) by ring]; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      have hexp : - -n - 1 = n - 1 := by ring
      rw [h1]
      change b ((w ^ (- -n - 1)) (Quotient.out C)) = (u * w) ((w ^ (n - 1)) (Quotient.out C))
      rw [huw, hexp]
    · have hz : z = b ((w ^ n) (Quotient.out C)) := by rw [hn, basePairPerm_apply_apply]
      rw [hz, hf_case2 C n, basePairPerm_apply_apply, hf_case1 C (-n - 1)]
      have h1 : u (b ((w ^ n) (Quotient.out C))) = w ((w ^ n) (Quotient.out C)) := by
        dsimp only [w]; rw [pairCosetLoop_def]; rfl
      rw [h1, show -(-n - 1) = 1 + n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  refine ⟨σ⁻¹ * η, ?_, ?_⟩
  · rw [mem_pairSubgroup_iff]
    have h1 : (σ⁻¹ * η) * b * (σ⁻¹ * η)⁻¹ = b := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hη_sq, inv_inv]
      calc σ⁻¹ * η * b * (η * σ) = σ⁻¹ * (η * b * η) * σ := by simp only [mul_assoc]
        _ = σ⁻¹ * u * σ := by rw [hη_conj]
        _ = b := by simp [u, mul_assoc]
    simpa [mul_assoc] using (congrArg (fun g ↦ g * (σ⁻¹ * η)) h1).symm
  · calc σ⁻¹ = σ⁻¹ * (η * η) := by rw [hη_sq, mul_one]
      _ = σ⁻¹ * η * σ * (σ⁻¹ * η) := by simp [mul_assoc]

private noncomputable def invAlgMap (G : Type*) [Group G] :
    MonoidAlgebra ℂ G →ₗ[ℂ] MonoidAlgebra ℂ G :=
  (MonoidAlgebra.basis G ℂ).constr ℂ fun g ↦ MonoidAlgebra.single g⁻¹ 1

private lemma invAlgMap_single {G : Type*} [Group G] (g : G) (c : ℂ) :
    invAlgMap G (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ c := by
  have h1 : MonoidAlgebra.single g c = c • MonoidAlgebra.basis G ℂ g := by
    simp [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single]
  rw [h1, map_smul, invAlgMap, Module.Basis.constr_basis, MonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]

private lemma invAlgMap_mul {G : Type*} [Group G] (a b : MonoidAlgebra ℂ G) :
    invAlgMap G (a * b) = invAlgMap G b * invAlgMap G a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h => simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, invAlgMap_single]
    | add _ _ ih1 ih2 => rw [mul_add, map_add, map_add, add_mul, ih1, ih2]
    | smul _ _ ih => rw [mul_smul_comm, map_smul, map_smul, smul_mul_assoc, ih]
  | add _ _ ih1 ih2 => rw [add_mul, map_add, map_add, mul_add, ih1, ih2]
  | smul _ _ ih => rw [smul_mul_assoc, map_smul, map_smul, mul_smul_comm, ih]

private lemma invAlgMap_pairIdem (d : ℕ) :
    invAlgMap (Equiv.Perm (Fin (2 * d))) (pairIdem d) = pairIdem d := by
  rw [pairIdem_def, map_smul, map_sum]; congr 1; simp_rw [invAlgMap_single]
  exact Finset.sum_equiv (Equiv.inv (pairSubgroup d)) (fun _ ↦ by simp) fun _ _ ↦ rfl

private lemma invAlgMap_pairIdem_mul_pairIdem (d : ℕ)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) :
    invAlgMap _ (pairIdem d * a * pairIdem d) = pairIdem d * a * pairIdem d := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, invAlgMap_mul, invAlgMap_mul, invAlgMap_pairIdem, invAlgMap_single]
    obtain ⟨ζ, hζ, hinv⟩ := exists_inv_eq_pairSubgroup_mul_self σ
    rw [mul_assoc, hinv, show MonoidAlgebra.single (ζ * σ * ζ) (1 : ℂ) =
      MonoidAlgebra.single ζ 1 * MonoidAlgebra.single σ 1 * MonoidAlgebra.single ζ 1 by
      simp [MonoidAlgebra.single_mul_single]]
    calc pairIdem d * (MonoidAlgebra.single ζ 1 * MonoidAlgebra.single σ 1 *
          MonoidAlgebra.single ζ 1 * pairIdem d)
        = (pairIdem d * MonoidAlgebra.single ζ 1) * MonoidAlgebra.single σ 1 *
            (MonoidAlgebra.single ζ 1 * pairIdem d) := by simp only [mul_assoc]
      _ = pairIdem d * (MonoidAlgebra.single σ 1 * pairIdem d) := by
            rw [pairIdem_mul_single hζ, single_mul_pairIdem hζ, mul_assoc]
  | add _ _ ih1 ih2 => simp only [mul_add, add_mul, map_add, ih1, ih2]
  | smul _ _ ih => simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, ih]

/-- **Hyperoctahedral Hecke algebra commutativity** (Gelfand pair $(S_{2d}, B_d)$):
for all $a, b \in \mathbb{C}[S_{2d}]$, the compressed elements $e_d a e_d$ and $e_d b e_d$
commute in $\mathbb{C}[S_{2d}]$. -/
theorem pairIdem_hecke_comm (d : ℕ) (a b : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) :
    (pairIdem d * a * pairIdem d) * (pairIdem d * b * pairIdem d) =
      (pairIdem d * b * pairIdem d) * (pairIdem d * a * pairIdem d) := by
  have h1 : (pairIdem d * a * pairIdem d) * (pairIdem d * b * pairIdem d) =
      pairIdem d * (a * pairIdem d * b) * pairIdem d := by
    calc (pairIdem d * a * pairIdem d) * (pairIdem d * b * pairIdem d)
        = pairIdem d * a * (pairIdem d * pairIdem d) * b * pairIdem d := by simp only [mul_assoc]
      _ = pairIdem d * (a * pairIdem d * b) * pairIdem d := by
            rw [pairIdem_mul_self]; simp only [mul_assoc]
  rw [h1, ← invAlgMap_pairIdem_mul_pairIdem d (a * pairIdem d * b), ← h1, invAlgMap_mul,
    invAlgMap_pairIdem_mul_pairIdem, invAlgMap_pairIdem_mul_pairIdem]

end HeckeCommutativity

end PaperLib.Finpartition
