/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Sequenceable.Basic
public import PaperLib.GroupTheory.Sequenceable.ZModPerm

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Rotational Additive Orthomorphisms and Four-Point Splice Lemmas

This module develops the rotational additive orthomorphism framework and four-point permutation
rewiring principles used to construct R-sequencings on finite abelian groups:

1. **Rotational additive orthomorphisms (`IsAddOrtho`,
   `IsAddRotationalOrtho`)**: permutations `φ` of a finite additive commutative group
   `G` fixing `0`, acting as a single full cycle on `G \ {0}`, and having bijective forward
   differences `x ↦ φ x - x`. On nontrivial finite additive commutative groups this is equivalent to
   `IsAddRSequenceable G`.
2. **Algebraic closure operations**: inversion `φ⁻¹`, negation-conjugation `negConjPerm`,
   translation-conjugation `transConjPerm`, constant-post-addition `addConstPerm`, and isomorphism
   transport along `G₁ ≃+ G₂`.
3. **Four-point splice predicates (`HasEvenFourSplice`,
   `HasOddFourSplice`)** and four-point permutation rewiring theorems preserving
   difference bijectivity and merging disjoint cycles via `Equiv.Perm.SameCycle`.
-/

public section

namespace PaperLib.FriedlanderGordonMiller

open Equiv.Perm (SameCycle)

section RewireDefs

variable {α : Type*} [DecidableEq α]

/-- Double-transposition permutation `(p₀ p₃)(p₁ p₂)` used in even-order four-point splices. -/
@[expose]
def doubleSwapPerm (p₀ p₁ p₂ p₃ : α) : Equiv.Perm α :=
  Equiv.swap p₀ p₃ * Equiv.swap p₁ p₂

/-- Four-cycle permutation `(p₀ p₁ p₂ p₃)` sending `p₀ ↦ p₁ ↦ p₂ ↦ p₃ ↦ p₀`. -/
@[expose]
def fourCyclePerm (p₀ p₁ p₂ p₃ : α) : Equiv.Perm α :=
  Equiv.swap p₀ p₁ * Equiv.swap p₁ p₂ * Equiv.swap p₂ p₃

@[simp]
theorem doubleSwapPerm_apply_outside {p₀ p₁ p₂ p₃ x : α}
    (h₀ : x ≠ p₀) (h₁ : x ≠ p₁) (h₂ : x ≠ p₂) (h₃ : x ≠ p₃) :
    doubleSwapPerm p₀ p₁ p₂ p₃ x = x := by
  simp [doubleSwapPerm, Equiv.swap_apply_of_ne_of_ne, h₀, h₁, h₂, h₃]

theorem doubleSwapPerm_apply_zero {p₀ p₁ p₂ p₃ : α}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) :
    doubleSwapPerm p₀ p₁ p₂ p₃ p₀ = p₃ := by
  simp [doubleSwapPerm, Equiv.swap_apply_of_ne_of_ne h01 h02]

theorem doubleSwapPerm_apply_three {p₀ p₁ p₂ p₃ : α}
    (h31 : p₃ ≠ p₁) (h32 : p₃ ≠ p₂) :
    doubleSwapPerm p₀ p₁ p₂ p₃ p₃ = p₀ := by
  simp [doubleSwapPerm, Equiv.swap_apply_of_ne_of_ne h31 h32]

theorem doubleSwapPerm_apply_one {p₀ p₁ p₂ p₃ : α}
    (h20 : p₂ ≠ p₀) (h23 : p₂ ≠ p₃) :
    doubleSwapPerm p₀ p₁ p₂ p₃ p₁ = p₂ := by
  simp [doubleSwapPerm, Equiv.swap_apply_of_ne_of_ne h20 h23]

theorem doubleSwapPerm_apply_two {p₀ p₁ p₂ p₃ : α}
    (h10 : p₁ ≠ p₀) (h13 : p₁ ≠ p₃) :
    doubleSwapPerm p₀ p₁ p₂ p₃ p₂ = p₁ := by
  simp [doubleSwapPerm, Equiv.swap_apply_of_ne_of_ne h10 h13]

@[simp]
theorem fourCyclePerm_apply_outside {p₀ p₁ p₂ p₃ x : α}
    (h₀ : x ≠ p₀) (h₁ : x ≠ p₁) (h₂ : x ≠ p₂) (h₃ : x ≠ p₃) :
    fourCyclePerm p₀ p₁ p₂ p₃ x = x := by
  simp [fourCyclePerm, Equiv.swap_apply_of_ne_of_ne, h₀, h₁, h₂, h₃]

theorem fourCyclePerm_apply_zero {p₀ p₁ p₂ p₃ : α}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃) :
    fourCyclePerm p₀ p₁ p₂ p₃ p₀ = p₁ := by
  simp [fourCyclePerm, Equiv.swap_apply_of_ne_of_ne h02 h03,
    Equiv.swap_apply_of_ne_of_ne h01 h02]

theorem fourCyclePerm_apply_one {p₀ p₁ p₂ p₃ : α}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h20 : p₂ ≠ p₀) :
    fourCyclePerm p₀ p₁ p₂ p₃ p₁ = p₂ := by
  simp [fourCyclePerm, Equiv.swap_apply_of_ne_of_ne h12 h13,
    Equiv.swap_apply_of_ne_of_ne h20 h12.symm]

theorem fourCyclePerm_apply_two {p₀ p₁ p₂ p₃ : α}
    (h23 : p₂ ≠ p₃) (h30 : p₃ ≠ p₀) (h31 : p₃ ≠ p₁) :
    fourCyclePerm p₀ p₁ p₂ p₃ p₂ = p₃ := by
  simp [fourCyclePerm, Equiv.swap_apply_of_ne_of_ne h31 h23.symm,
    Equiv.swap_apply_of_ne_of_ne h30 h31]

theorem fourCyclePerm_apply_three {p₀ p₁ p₂ p₃ : α} :
    fourCyclePerm p₀ p₁ p₂ p₃ p₃ = p₀ := by
  simp [fourCyclePerm]

end RewireDefs

section CycleMerging

variable {α : Type*}

/-- Iterating a rewired permutation `Φ` along an orbit segment whose steps avoid every modified
point agrees with iterating the base permutation `Φ₀`. -/
theorem pow_apply_eq_of_untouched {Φ Φ₀ : Equiv.Perm α} (S : Set α)
    (heq : ∀ x, x ∉ S → Φ x = Φ₀ x) :
    ∀ (r : ℕ) (z : α), (∀ j < r, (Φ₀ ^ j) z ∉ S) → (Φ ^ r) z = (Φ₀ ^ r) z
  | 0, _, _ => rfl
  | r + 1, z, havoid => by
    have ih : (Φ ^ r) z = (Φ₀ ^ r) z :=
      pow_apply_eq_of_untouched S heq r z fun j hj ↦ havoid j (Nat.lt_succ_of_lt hj)
    rw [pow_succ', Equiv.Perm.mul_apply, ih, heq ((Φ₀ ^ r) z) (havoid r (Nat.lt_succ_self r)),
      ← Equiv.Perm.mul_apply, ← pow_succ']

/-- An untouched orbit segment under `Φ₀` stays inside a single `SameCycle` class of `Φ`. -/
theorem sameCycle_of_untouched {Φ Φ₀ : Equiv.Perm α} (S : Set α)
    (heq : ∀ x, x ∉ S → Φ x = Φ₀ x) {r : ℕ} {z : α}
    (havoid : ∀ j < r, (Φ₀ ^ j) z ∉ S) :
    Φ.SameCycle z ((Φ₀ ^ r) z) :=
  ⟨(r : ℤ), by simpa using pow_apply_eq_of_untouched S heq r z havoid⟩

private theorem sameCycle_step (Φ : Equiv.Perm α) (x : α) : Φ.SameCycle x (Φ x) :=
  ⟨1, by simp⟩

/-- If the `Φ₀`-orbit of `p` meets `S` only at `p`, then every `y` in the `Φ₀`-orbit of `p`
satisfies `Φ.SameCycle (Φ₀ p) y`. -/
theorem sameCycle_orbit_of_unique_hit [Finite α] {Φ Φ₀ : Equiv.Perm α} (S : Set α)
    (heq : ∀ x, x ∉ S → Φ x = Φ₀ x) {p y : α}
    (huniq : ∀ z, Φ₀.SameCycle p z → z ∈ S → z = p)
    (horb : Φ₀.SameCycle p y) :
    Φ.SameCycle (Φ₀ p) y := by
  have hex : ∃ r : ℕ, (Φ₀ ^ r) (Φ₀ p) = y :=
    ((sameCycle_step Φ₀ p).symm.trans horb).exists_nat_pow_eq
  classical
  let r := Nat.find hex
  have hr : (Φ₀ ^ r) (Φ₀ p) = y := Nat.find_spec hex
  have havoid : ∀ j < r, (Φ₀ ^ j) (Φ₀ p) ∉ S := by
    intro j hj hmem
    have hsc_j : Φ₀.SameCycle p ((Φ₀ ^ j) (Φ₀ p)) :=
      (sameCycle_step Φ₀ p).trans ⟨(j : ℤ), by simp⟩
    have heq_p : (Φ₀ ^ j) (Φ₀ p) = p := huniq _ hsc_j hmem
    have hstep_p : (Φ₀ ^ (j + 1)) (Φ₀ p) = Φ₀ p := by
      rw [pow_succ', Equiv.Perm.mul_apply, heq_p]
    have hy_eq : (Φ₀ ^ (r - (j + 1))) (Φ₀ p) = y := by
      have hsplit : r = (r - (j + 1)) + (j + 1) := by omega
      rw [hsplit, pow_add, Equiv.Perm.mul_apply, hstep_p] at hr
      exact hr
    exact Nat.find_min hex (by omega : r - (j + 1) < r) hy_eq
  rw [← hr]
  exact sameCycle_of_untouched S heq havoid

/-- If the `Φ₀`-orbit of `p` meets `S` only at two distinct points `p` and `q`, then `Φ₀ p` reaches
`q` under `Φ`, `Φ₀ q` reaches `p` under `Φ`, and every `y` in the `Φ₀`-orbit of `p` satisfies
`Φ.SameCycle (Φ₀ p) y ∨ Φ.SameCycle (Φ₀ q) y`. -/
theorem sameCycle_orbit_of_two_hits [Finite α] {Φ Φ₀ : Equiv.Perm α} (S : Set α)
    (heq : ∀ x, x ∉ S → Φ x = Φ₀ x) {p q : α} (hpq : p ≠ q)
    (horb_pq : Φ₀.SameCycle p q)
    (htwo : ∀ z, Φ₀.SameCycle p z → z ∈ S → z = p ∨ z = q) :
    Φ.SameCycle (Φ₀ p) q ∧ Φ.SameCycle (Φ₀ q) p ∧
      ∀ y, Φ₀.SameCycle p y → Φ.SameCycle (Φ₀ p) y ∨ Φ.SameCycle (Φ₀ q) y := by
  classical
  have h_arc : ∀ a b : α, a ≠ b → Φ₀.SameCycle a b →
      (∀ z, Φ₀.SameCycle a z → z ∈ S → z = a ∨ z = b) → Φ.SameCycle (Φ₀ a) b := by
    intro a b _ hsc_ab hhit
    have hex : ∃ r : ℕ, (Φ₀ ^ r) (Φ₀ a) = b :=
      ((sameCycle_step Φ₀ a).symm.trans hsc_ab).exists_nat_pow_eq
    let r := Nat.find hex
    have hr : (Φ₀ ^ r) (Φ₀ a) = b := Nat.find_spec hex
    have havoid : ∀ j < r, (Φ₀ ^ j) (Φ₀ a) ∉ S := by
      intro j hj hmem
      have hsc_j : Φ₀.SameCycle a ((Φ₀ ^ j) (Φ₀ a)) :=
        (sameCycle_step Φ₀ a).trans ⟨(j : ℤ), by simp⟩
      rcases hhit _ hsc_j hmem with h_eq_a | h_eq_b
      · have hstep_a : (Φ₀ ^ (j + 1)) (Φ₀ a) = Φ₀ a := by
          rw [pow_succ', Equiv.Perm.mul_apply, h_eq_a]
        have hb_eq : (Φ₀ ^ (r - (j + 1))) (Φ₀ a) = b := by
          have hsplit : r = (r - (j + 1)) + (j + 1) := by omega
          rw [hsplit, pow_add, Equiv.Perm.mul_apply, hstep_a] at hr
          exact hr
        exact Nat.find_min hex (by omega : r - (j + 1) < r) hb_eq
      · exact Nat.find_min hex hj h_eq_b
    rw [← hr]
    exact sameCycle_of_untouched S heq havoid
  have hp_to_q : Φ.SameCycle (Φ₀ p) q := h_arc p q hpq horb_pq htwo
  have hq_to_p : Φ.SameCycle (Φ₀ q) p := h_arc q p hpq.symm horb_pq.symm fun z hsc hmem ↦ by
    rcases htwo z (horb_pq.trans hsc) hmem with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨hp_to_q, hq_to_p, fun y horb_y ↦ ?_⟩
  have hex_y : ∃ r : ℕ, ((Φ₀ ^ r) (Φ₀ p) = y ∨ (Φ₀ ^ r) (Φ₀ q) = y) := by
    obtain ⟨r, hr⟩ := ((sameCycle_step Φ₀ p).symm.trans horb_y).exists_nat_pow_eq
    exact ⟨r, Or.inl hr⟩
  let r := Nat.find hex_y
  have hr : (Φ₀ ^ r) (Φ₀ p) = y ∨ (Φ₀ ^ r) (Φ₀ q) = y := Nat.find_spec hex_y
  rcases hr with hrp | hrq
  · left
    have havoid : ∀ j < r, (Φ₀ ^ j) (Φ₀ p) ∉ S := by
      intro j hj hmem
      have hsc_j : Φ₀.SameCycle p ((Φ₀ ^ j) (Φ₀ p)) :=
        (sameCycle_step Φ₀ p).trans ⟨(j : ℤ), by simp⟩
      rcases htwo _ hsc_j hmem with h_eq_p | h_eq_q
      · have hstep_p : (Φ₀ ^ (j + 1)) (Φ₀ p) = Φ₀ p := by
          rw [pow_succ', Equiv.Perm.mul_apply, h_eq_p]
        have hy' : (Φ₀ ^ (r - (j + 1))) (Φ₀ p) = y := by
          have hsplit : r = (r - (j + 1)) + (j + 1) := by omega
          rw [hsplit, pow_add, Equiv.Perm.mul_apply, hstep_p] at hrp
          exact hrp
        exact Nat.find_min hex_y (by omega : r - (j + 1) < r) (Or.inl hy')
      · have hstep_q : (Φ₀ ^ (j + 1)) (Φ₀ p) = Φ₀ q := by
          rw [pow_succ', Equiv.Perm.mul_apply, h_eq_q]
        have hy' : (Φ₀ ^ (r - (j + 1))) (Φ₀ q) = y := by
          have hsplit : r = (r - (j + 1)) + (j + 1) := by omega
          rw [hsplit, pow_add, Equiv.Perm.mul_apply, hstep_q] at hrp
          exact hrp
        exact Nat.find_min hex_y (by omega : r - (j + 1) < r) (Or.inr hy')
    rw [← hrp]
    exact sameCycle_of_untouched S heq havoid
  · right
    have havoid : ∀ j < r, (Φ₀ ^ j) (Φ₀ q) ∉ S := by
      intro j hj hmem
      have hsc_j : Φ₀.SameCycle p ((Φ₀ ^ j) (Φ₀ q)) :=
        horb_pq.trans ((sameCycle_step Φ₀ q).trans ⟨(j : ℤ), by simp⟩)
      rcases htwo _ hsc_j hmem with h_eq_p | h_eq_q
      · have hstep_p : (Φ₀ ^ (j + 1)) (Φ₀ q) = Φ₀ p := by
          rw [pow_succ', Equiv.Perm.mul_apply, h_eq_p]
        have hy' : (Φ₀ ^ (r - (j + 1))) (Φ₀ p) = y := by
          have hsplit : r = (r - (j + 1)) + (j + 1) := by omega
          rw [hsplit, pow_add, Equiv.Perm.mul_apply, hstep_p] at hrq
          exact hrq
        exact Nat.find_min hex_y (by omega : r - (j + 1) < r) (Or.inl hy')
      · have hstep_q : (Φ₀ ^ (j + 1)) (Φ₀ q) = Φ₀ q := by
          rw [pow_succ', Equiv.Perm.mul_apply, h_eq_q]
        have hy' : (Φ₀ ^ (r - (j + 1))) (Φ₀ q) = y := by
          have hsplit : r = (r - (j + 1)) + (j + 1) := by omega
          rw [hsplit, pow_add, Equiv.Perm.mul_apply, hstep_q] at hrq
          exact hrq
        exact Nat.find_min hex_y (by omega : r - (j + 1) < r) (Or.inr hy')
    rw [← hrq]
    exact sameCycle_of_untouched S heq havoid

/-- **Double-Transposition Three-Orbit Merge**: if `α \ {z₀}` decomposes into three disjoint
`Φ₀`-orbits represented by `p₀`, `p₁`, and `p₂`, and `p₃` (`≠ p₁, p₂`) lies in `α \ {z₀}` outside
the `Φ₀`-orbit of `p₀`, then `Φ := Φ₀ * doubleSwapPerm p₀ p₁ p₂ p₃` acts as a single cycle on
`α \ {z₀}`. -/
theorem pow_eq_of_doubleSwap_three_orbits [Finite α] [DecidableEq α] {Φ₀ : Equiv.Perm α}
    {z₀ p₀ p₁ p₂ p₃ : α}
    (hp₃_z : p₃ ≠ z₀)
    (h01 : ¬ Φ₀.SameCycle p₀ p₁) (h02 : ¬ Φ₀.SameCycle p₀ p₂)
    (h03 : ¬ Φ₀.SameCycle p₀ p₃) (h12 : ¬ Φ₀.SameCycle p₁ p₂)
    (hp3_ne1 : p₃ ≠ p₁) (hp3_ne2 : p₃ ≠ p₂)
    (hcover : ∀ x, x ≠ z₀ → Φ₀.SameCycle p₀ x ∨ Φ₀.SameCycle p₁ x ∨ Φ₀.SameCycle p₂ x) :
    let Φ := Φ₀ * doubleSwapPerm p₀ p₁ p₂ p₃
    ∀ x y, x ≠ z₀ → y ≠ z₀ → ∃ k : ℕ, (Φ ^ k) x = y := by
  intro Φ
  have hp0_ne1 : p₀ ≠ p₁ := fun h ↦ h01 (h ▸ SameCycle.refl Φ₀ p₀)
  have hp0_ne2 : p₀ ≠ p₂ := fun h ↦ h02 (h ▸ SameCycle.refl Φ₀ p₀)
  have hp0_ne3 : p₀ ≠ p₃ := fun h ↦ h03 (h ▸ SameCycle.refl Φ₀ p₀)
  let S : Set α := {p₀, p₁, p₂, p₃}
  have heq : ∀ x, x ∉ S → Φ x = Φ₀ x := by
    intro x hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    simp [Φ, doubleSwapPerm_apply_outside hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
  have hΦ_p0 : Φ p₀ = Φ₀ p₃ := by
    simp [Φ, doubleSwapPerm_apply_zero hp0_ne1 hp0_ne2]
  have hΦ_p1 : Φ p₁ = Φ₀ p₂ := by
    simp [Φ, doubleSwapPerm_apply_one hp0_ne2.symm hp3_ne2.symm]
  have hΦ_p2 : Φ p₂ = Φ₀ p₁ := by
    simp [Φ, doubleSwapPerm_apply_two hp0_ne1.symm hp3_ne1.symm]
  have huniq0 : ∀ z, Φ₀.SameCycle p₀ z → z ∈ S → z = p₀ := by
    intro z hsc hmem
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (h01 hsc)
    · exact False.elim (h02 hsc)
    · exact False.elim (h03 hsc)
  have horb0_p0 : Φ.SameCycle (Φ₀ p₀) p₀ :=
    sameCycle_orbit_of_unique_hit S heq huniq0 (SameCycle.refl Φ₀ p₀)
  have hall : ∀ y, y ≠ z₀ → Φ.SameCycle p₀ y := by
    rcases hcover p₃ hp₃_z with h03' | h13 | h23
    · exact False.elim (h03 h03')
    · have huniq2 : ∀ z, Φ₀.SameCycle p₂ z → z ∈ S → z = p₂ := by
        intro z hsc hmem
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact False.elim (h02 hsc.symm)
        · exact False.elim (h12 hsc.symm)
        · rfl
        · exact False.elim (h12 (h13.trans hsc.symm))
      have horb2_p2 : Φ.SameCycle (Φ₀ p₂) p₂ :=
        sameCycle_orbit_of_unique_hit S heq huniq2 (SameCycle.refl Φ₀ p₂)
      have htwo1 : ∀ z, Φ₀.SameCycle p₁ z → z ∈ S → z = p₁ ∨ z = p₃ := by
        intro z hsc hmem
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact False.elim (h01 hsc.symm)
        · exact Or.inl rfl
        · exact False.elim (h12 hsc)
        · exact Or.inr rfl
      obtain ⟨_, h3_to_1, horb1⟩ :=
        sameCycle_orbit_of_two_hits S heq hp3_ne1.symm h13 htwo1
      have hp0_w3 : Φ.SameCycle p₀ (Φ₀ p₃) := hΦ_p0 ▸ sameCycle_step Φ p₀
      have hp0_p1 : Φ.SameCycle p₀ p₁ := hp0_w3.trans h3_to_1
      have hp0_w2 : Φ.SameCycle p₀ (Φ₀ p₂) :=
        hp0_p1.trans (hΦ_p1 ▸ sameCycle_step Φ p₁)
      have hp0_p2 : Φ.SameCycle p₀ p₂ := hp0_w2.trans horb2_p2
      have hp0_w1 : Φ.SameCycle p₀ (Φ₀ p₁) :=
        hp0_p2.trans (hΦ_p2 ▸ sameCycle_step Φ p₂)
      have hp0_w0 : Φ.SameCycle p₀ (Φ₀ p₀) := horb0_p0.symm
      intro y hy
      rcases hcover y hy with hy0 | hy1 | hy2
      · exact hp0_w0.trans (sameCycle_orbit_of_unique_hit S heq huniq0 hy0)
      · rcases horb1 y hy1 with hy1a | hy1b
        · exact hp0_w1.trans hy1a
        · exact hp0_w3.trans hy1b
      · exact hp0_w2.trans (sameCycle_orbit_of_unique_hit S heq huniq2 hy2)
    · have huniq1 : ∀ z, Φ₀.SameCycle p₁ z → z ∈ S → z = p₁ := by
        intro z hsc hmem
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact False.elim (h01 hsc.symm)
        · rfl
        · exact False.elim (h12 hsc)
        · exact False.elim (h12 (hsc.trans h23.symm))
      have horb1_p1 : Φ.SameCycle (Φ₀ p₁) p₁ :=
        sameCycle_orbit_of_unique_hit S heq huniq1 (SameCycle.refl Φ₀ p₁)
      have htwo2 : ∀ z, Φ₀.SameCycle p₂ z → z ∈ S → z = p₂ ∨ z = p₃ := by
        intro z hsc hmem
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact False.elim (h02 hsc.symm)
        · exact False.elim (h12 hsc.symm)
        · exact Or.inl rfl
        · exact Or.inr rfl
      obtain ⟨_, h3_to_2, horb2⟩ :=
        sameCycle_orbit_of_two_hits S heq hp3_ne2.symm h23 htwo2
      have hp0_w3 : Φ.SameCycle p₀ (Φ₀ p₃) := hΦ_p0 ▸ sameCycle_step Φ p₀
      have hp0_p2 : Φ.SameCycle p₀ p₂ := hp0_w3.trans h3_to_2
      have hp0_w1 : Φ.SameCycle p₀ (Φ₀ p₁) :=
        hp0_p2.trans (hΦ_p2 ▸ sameCycle_step Φ p₂)
      have hp0_p1 : Φ.SameCycle p₀ p₁ := hp0_w1.trans horb1_p1
      have hp0_w2 : Φ.SameCycle p₀ (Φ₀ p₂) :=
        hp0_p1.trans (hΦ_p1 ▸ sameCycle_step Φ p₁)
      have hp0_w0 : Φ.SameCycle p₀ (Φ₀ p₀) := horb0_p0.symm
      intro y hy
      rcases hcover y hy with hy0 | hy1 | hy2
      · exact hp0_w0.trans (sameCycle_orbit_of_unique_hit S heq huniq0 hy0)
      · exact hp0_w1.trans (sameCycle_orbit_of_unique_hit S heq huniq1 hy1)
      · rcases horb2 y hy2 with hy2a | hy2b
        · exact hp0_w2.trans hy2a
        · exact hp0_w3.trans hy2b
  intro x y hx hy
  exact ((hall x hx).symm.trans (hall y hy)).exists_nat_pow_eq

/-- **Four-Cycle Two-Orbit Merge**: if `α \ {z₀}` decomposes into two disjoint `Φ₀`-orbits — the
orbit of `p₀` and an `L`-cycle `(p₁, Φ₀ p₁, …, (Φ₀ ^ (L - 1)) p₁)` containing `p₂ = (Φ₀ ^ i₂) p₁`
and `p₃ = (Φ₀ ^ i₃) p₁` at indices `0 < i₂ < i₃ < L` — then `Φ := Φ₀ * fourCyclePerm p₀ p₁ p₂ p₃`
acts as a single cycle on `α \ {z₀}`. -/
theorem pow_eq_of_fourCycle_two_orbits [Finite α] [DecidableEq α] {Φ₀ : Equiv.Perm α}
    {z₀ p₀ p₁ : α} {i₂ i₃ L : ℕ}
    (hi₂ : 0 < i₂) (hi₂₃ : i₂ < i₃) (hi₃L : i₃ < L)
    (hL_pow : (Φ₀ ^ L) p₁ = p₁)
    (hL_inj : ∀ a b : ℕ, a < L → b < L → (Φ₀ ^ a) p₁ = (Φ₀ ^ b) p₁ → a = b)
    (h01 : ¬ Φ₀.SameCycle p₀ p₁)
    (hcover : ∀ x, x ≠ z₀ → Φ₀.SameCycle p₀ x ∨ ∃ j < L, (Φ₀ ^ j) p₁ = x) :
    let p₂ := (Φ₀ ^ i₂) p₁
    let p₃ := (Φ₀ ^ i₃) p₁
    let Φ := Φ₀ * fourCyclePerm p₀ p₁ p₂ p₃
    ∀ x y, x ≠ z₀ → y ≠ z₀ → ∃ k : ℕ, (Φ ^ k) x = y := by
  intro p₂ p₃ Φ
  have horb12 : Φ₀.SameCycle p₁ p₂ := ⟨(i₂ : ℤ), by simp [p₂]⟩
  have horb13 : Φ₀.SameCycle p₁ p₃ := ⟨(i₃ : ℤ), by simp [p₃]⟩
  have hp0_ne1 : p₀ ≠ p₁ := fun h ↦ h01 (h ▸ SameCycle.refl Φ₀ p₀)
  have hp0_ne2 : p₀ ≠ p₂ := fun h ↦ h01 (h ▸ horb12.symm)
  have hp0_ne3 : p₀ ≠ p₃ := fun h ↦ h01 (h ▸ horb13.symm)
  have hp1_ne2 : p₁ ≠ p₂ := fun h ↦ by
    have h0 : 0 = i₂ := hL_inj 0 i₂ (by omega) (by omega) (by simpa [p₂] using h)
    omega
  have hp1_ne3 : p₁ ≠ p₃ := fun h ↦ by
    have h0 : 0 = i₃ := hL_inj 0 i₃ (by omega) (by omega) (by simpa [p₃] using h)
    omega
  have hp2_ne3 : p₂ ≠ p₃ := fun h ↦ by
    have heq_i : i₂ = i₃ := hL_inj i₂ i₃ (by omega) (by omega) h
    omega
  let S : Set α := {p₀, p₁, p₂, p₃}
  have heq : ∀ x, x ∉ S → Φ x = Φ₀ x := by
    intro x hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    simp [Φ, fourCyclePerm_apply_outside hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
  have hΦ_p0 : Φ p₀ = Φ₀ p₁ := by
    simp [Φ, fourCyclePerm_apply_zero hp0_ne1 hp0_ne2 hp0_ne3]
  have hΦ_p1 : Φ p₁ = Φ₀ p₂ := by
    simp [Φ, fourCyclePerm_apply_one hp1_ne2 hp1_ne3 hp0_ne2.symm]
  have hΦ_p2 : Φ p₂ = Φ₀ p₃ := by
    simp [Φ, fourCyclePerm_apply_two hp2_ne3 hp0_ne3.symm hp1_ne3.symm]
  have huniq0 : ∀ z, Φ₀.SameCycle p₀ z → z ∈ S → z = p₀ := by
    intro z hsc hmem
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (h01 hsc)
    · exact False.elim (h01 (hsc.trans horb12.symm))
    · exact False.elim (h01 (hsc.trans horb13.symm))
  have horb0_p0 : Φ.SameCycle (Φ₀ p₀) p₀ :=
    sameCycle_orbit_of_unique_hit S heq huniq0 (SameCycle.refl Φ₀ p₀)
  have h_not_S : ∀ k : ℕ, k < L → k ≠ 0 → k ≠ i₂ → k ≠ i₃ → (Φ₀ ^ k) p₁ ∉ S := by
    intro k hkL hk0 hk2 hk3 hmem
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with heq0 | heq1 | heq2 | heq3
    · exact h01 ⟨-(k : ℤ), by simp [← heq0]⟩
    · exact hk0 (hL_inj k 0 hkL (by omega) (by simpa using heq1))
    · exact hk2 (hL_inj k i₂ hkL (by omega) heq2)
    · exact hk3 (hL_inj k i₃ hkL (by omega) heq3)
  have harc1 : ∀ t : ℕ, t < i₂ → Φ.SameCycle (Φ₀ p₁) ((Φ₀ ^ (1 + t)) p₁) := by
    intro t ht
    have hshift : (Φ₀ ^ (1 + t)) p₁ = (Φ₀ ^ t) (Φ₀ p₁) := by
      rw [Nat.add_comm 1 t, pow_add, pow_one, Equiv.Perm.mul_apply]
    rw [hshift]
    refine sameCycle_of_untouched S heq fun u hu ↦ ?_
    have hshift_u : (Φ₀ ^ u) (Φ₀ p₁) = (Φ₀ ^ (1 + u)) p₁ := by
      rw [Nat.add_comm 1 u, pow_add, pow_one, Equiv.Perm.mul_apply]
    rw [hshift_u]
    exact h_not_S (1 + u) (by omega) (by omega) (by omega) (by omega)
  have harc2 : ∀ t : ℕ, t < i₃ - i₂ → Φ.SameCycle (Φ₀ p₂) ((Φ₀ ^ (i₂ + 1 + t)) p₁) := by
    intro t ht
    have hshift : (Φ₀ ^ (i₂ + 1 + t)) p₁ = (Φ₀ ^ t) (Φ₀ p₂) := by
      dsimp only [p₂]
      have heq_e : i₂ + 1 + t = t + (1 + i₂) := by omega
      rw [heq_e, pow_add, Equiv.Perm.mul_apply, pow_add Φ₀ 1 i₂, pow_one, Equiv.Perm.mul_apply]
    rw [hshift]
    refine sameCycle_of_untouched S heq fun u hu ↦ ?_
    have hshift_u : (Φ₀ ^ u) (Φ₀ p₂) = (Φ₀ ^ (i₂ + 1 + u)) p₁ := by
      dsimp only [p₂]
      have heq_e : i₂ + 1 + u = u + (1 + i₂) := by omega
      rw [heq_e, pow_add, Equiv.Perm.mul_apply, pow_add Φ₀ 1 i₂, pow_one, Equiv.Perm.mul_apply]
    rw [hshift_u]
    exact h_not_S (i₂ + 1 + u) (by omega) (by omega) (by omega) (by omega)
  have harc3 : ∀ t : ℕ, t < L - i₃ → Φ.SameCycle (Φ₀ p₃) ((Φ₀ ^ (i₃ + 1 + t)) p₁) := by
    intro t ht
    have hshift : (Φ₀ ^ (i₃ + 1 + t)) p₁ = (Φ₀ ^ t) (Φ₀ p₃) := by
      dsimp only [p₃]
      have heq_e : i₃ + 1 + t = t + (1 + i₃) := by omega
      rw [heq_e, pow_add, Equiv.Perm.mul_apply, pow_add Φ₀ 1 i₃, pow_one, Equiv.Perm.mul_apply]
    rw [hshift]
    refine sameCycle_of_untouched S heq fun u hu ↦ ?_
    have hshift_u : (Φ₀ ^ u) (Φ₀ p₃) = (Φ₀ ^ (i₃ + 1 + u)) p₁ := by
      dsimp only [p₃]
      have heq_e : i₃ + 1 + u = u + (1 + i₃) := by omega
      rw [heq_e, pow_add, Equiv.Perm.mul_apply, pow_add Φ₀ 1 i₃, pow_one, Equiv.Perm.mul_apply]
    rw [hshift_u]
    exact h_not_S (i₃ + 1 + u) (by omega) (by omega) (by omega) (by omega)
  have hw1_p2 : Φ.SameCycle (Φ₀ p₁) p₂ := by
    have h := harc1 (i₂ - 1) (by omega)
    have heq_i : 1 + (i₂ - 1) = i₂ := by omega
    rwa [heq_i] at h
  have hw3_p1 : Φ.SameCycle (Φ₀ p₃) p₁ := by
    have h := harc3 (L - i₃ - 1) (by omega)
    have heq_i : i₃ + 1 + (L - i₃ - 1) = L := by omega
    rwa [heq_i, hL_pow] at h
  have hp0_w1 : Φ.SameCycle p₀ (Φ₀ p₁) := hΦ_p0 ▸ sameCycle_step Φ p₀
  have hp0_p2 : Φ.SameCycle p₀ p₂ := hp0_w1.trans hw1_p2
  have hp0_w3 : Φ.SameCycle p₀ (Φ₀ p₃) := hp0_p2.trans (hΦ_p2 ▸ sameCycle_step Φ p₂)
  have hp0_p1 : Φ.SameCycle p₀ p₁ := hp0_w3.trans hw3_p1
  have hp0_w2 : Φ.SameCycle p₀ (Φ₀ p₂) := hp0_p1.trans (hΦ_p1 ▸ sameCycle_step Φ p₁)
  have hp0_w0 : Φ.SameCycle p₀ (Φ₀ p₀) := horb0_p0.symm
  have hall : ∀ y, y ≠ z₀ → Φ.SameCycle p₀ y := by
    intro y hy
    rcases hcover y hy with hy0 | ⟨j, hjL, rfl⟩
    · exact hp0_w0.trans (sameCycle_orbit_of_unique_hit S heq huniq0 hy0)
    · by_cases hj0 : j = 0
      · subst hj0
        simpa using hp0_p1
      · by_cases hj2 : j ≤ i₂
        · have h := harc1 (j - 1) (by omega)
          have heq_j : 1 + (j - 1) = j := by omega
          rw [heq_j] at h
          exact hp0_w1.trans h
        · by_cases hj3 : j ≤ i₃
          · have h := harc2 (j - (i₂ + 1)) (by omega)
            have heq_j : i₂ + 1 + (j - (i₂ + 1)) = j := by omega
            rw [heq_j] at h
            exact hp0_w2.trans h
          · have h := harc3 (j - (i₃ + 1)) (by omega)
            have heq_j : i₃ + 1 + (j - (i₃ + 1)) = j := by omega
            rw [heq_j] at h
            exact hp0_w3.trans h
  intro x y hx hy
  exact ((hall x hx).symm.trans (hall y hy)).exists_nat_pow_eq

end CycleMerging


section OrthoDefs

variable {G : Type*} [AddCommGroup G]

/-- A permutation `φ` of an additive commutative group `G` is an *additive orthomorphism* if its
forward-difference map `x ↦ φ x - x` is bijective. -/
@[expose]
def IsAddOrtho (φ : Equiv.Perm G) : Prop :=
  Function.Bijective (fun x : G ↦ φ x - x)

@[simp]
theorem isAddOrtho_iff {φ : Equiv.Perm G} :
    IsAddOrtho φ ↔ Function.Bijective (fun x : G ↦ φ x - x) :=
  Iff.rfl

/-- On a finite additive commutative group, `IsAddOrtho φ` is equivalent to injectivity of
`x ↦ φ x - x`. -/
theorem isAddOrtho_iff_injective [Finite G] {φ : Equiv.Perm G} :
    IsAddOrtho φ ↔ Function.Injective (fun x : G ↦ φ x - x) := by
  cases nonempty_fintype G
  exact (Fintype.bijective_iff_injective_and_card _).trans (and_iff_left rfl)

/-- On a finite additive commutative group, `IsAddOrtho φ` is equivalent to surjectivity of
`x ↦ φ x - x`. -/
theorem isAddOrtho_iff_surjective [Finite G] {φ : Equiv.Perm G} :
    IsAddOrtho φ ↔ Function.Surjective (fun x : G ↦ φ x - x) := by
  cases nonempty_fintype G
  exact (Fintype.bijective_iff_surjective_and_card _).trans (and_iff_left rfl)

/-- A permutation `φ` of an additive commutative group `G` is a *rotational additive
orthomorphism* if `φ 0 = 0`, `IsAddOrtho φ`, and `φ` acts transitively on `G \ {0}` via nonnegative
powers. -/
@[expose]
def IsAddRotationalOrtho (φ : Equiv.Perm G) : Prop :=
  φ 0 = 0 ∧ IsAddOrtho φ ∧ ∀ x y : G, x ≠ 0 → y ≠ 0 → ∃ k : ℕ, (φ ^ k) x = y

theorem isAddRotationalOrtho_iff {φ : Equiv.Perm G} :
    IsAddRotationalOrtho φ ↔
      φ 0 = 0 ∧ IsAddOrtho φ ∧ ∀ x y : G, x ≠ 0 → y ≠ 0 → ∃ k : ℕ, (φ ^ k) x = y :=
  Iff.rfl

/-- A rotational orthomorphism maps nonzero elements to nonzero elements. -/
theorem IsAddRotationalOrtho.apply_ne_zero {φ : Equiv.Perm G}
    (hφ : IsAddRotationalOrtho φ) {x : G} (hx : x ≠ 0) : φ x ≠ 0 := by
  intro h0
  exact hx (φ.injective (h0.trans hφ.1.symm))

/-- A rotational orthomorphism has no nonzero fixed points. -/
theorem IsAddRotationalOrtho.apply_ne_self {φ : Equiv.Perm G}
    (hφ : IsAddRotationalOrtho φ) {x : G} (hx : x ≠ 0) : φ x ≠ x := by
  intro hfix
  have hdiff : φ x - x = φ 0 - 0 := by rw [hfix, hφ.1, sub_self, sub_self]
  exact hx (hφ.2.1.1 hdiff)

/-- Conjugating a permutation by negation `x ↦ -x` on `H`. -/
@[expose]
def negConjPerm (H : Type*) [AddCommGroup H] (φ : Equiv.Perm H) : Equiv.Perm H :=
  (Equiv.neg H).permCongr φ

@[simp]
theorem negConjPerm_apply (φ : Equiv.Perm G) (x : G) :
    negConjPerm G φ x = -φ (-x) :=
  rfl

/-- Conjugating a permutation by right translation `y ↦ y + c` (`y ↦ φ (y - c) + c`). -/
@[expose]
def transConjPerm (c : G) (φ : Equiv.Perm G) : Equiv.Perm G :=
  (Equiv.addRight c).permCongr φ

@[simp]
theorem transConjPerm_apply (c : G) (φ : Equiv.Perm G) (y : G) :
    transConjPerm c φ y = φ (y - c) + c := by
  simp [transConjPerm, Equiv.addRight, sub_eq_add_neg]

/-- Post-composing a permutation with addition of a constant `b : G` (`x ↦ φ x + b`). -/
@[expose]
def addConstPerm (b : G) (φ : Equiv.Perm G) : Equiv.Perm G :=
  Equiv.addRight b * φ

@[simp]
theorem addConstPerm_apply (b : G) (φ : Equiv.Perm G) (x : G) :
    addConstPerm b φ x = φ x + b :=
  rfl

/-- The inverse of an additive orthomorphism on an abelian group is an additive orthomorphism. -/
theorem IsAddOrtho.inv {φ : Equiv.Perm G} (hφ : IsAddOrtho φ) : IsAddOrtho φ⁻¹ := by
  refine ⟨fun x y hxy ↦ ?_, fun d ↦ ?_⟩
  · dsimp only at hxy
    have hneg : φ (φ⁻¹ x) - φ⁻¹ x = φ (φ⁻¹ y) - φ⁻¹ y := by
      have hx : φ (φ⁻¹ x) - φ⁻¹ x = -(φ⁻¹ x - x) := by
        rw [Equiv.Perm.inv_def, φ.apply_symm_apply]
        abel
      have hy : φ (φ⁻¹ y) - φ⁻¹ y = -(φ⁻¹ y - y) := by
        rw [Equiv.Perm.inv_def, φ.apply_symm_apply]
        abel
      rw [hx, hy, hxy]
    exact φ⁻¹.injective (hφ.1 hneg)
  · obtain ⟨z, hz⟩ := hφ.2 (-d)
    dsimp only at hz ⊢
    refine ⟨φ z, ?_⟩
    have hsub : φ⁻¹ (φ z) - φ z = -(φ z - z) := by
      rw [Equiv.Perm.inv_def, φ.symm_apply_apply]
      abel
    rw [hsub, hz, neg_neg]

omit [AddCommGroup G] in
private theorem perm_pow_inv_pow_apply (φ : Equiv.Perm G) :
    ∀ (k : ℕ) (x : G), (φ ^ k) ((φ⁻¹ ^ k) x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ', pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      perm_pow_inv_pow_apply φ k (φ⁻¹ x), Equiv.Perm.inv_def, φ.apply_symm_apply]

/-- The inverse of a rotational additive orthomorphism is a rotational additive orthomorphism. -/
theorem IsAddRotationalOrtho.inv {φ : Equiv.Perm G}
    (hφ : IsAddRotationalOrtho φ) : IsAddRotationalOrtho φ⁻¹ := by
  refine ⟨?_, hφ.2.1.inv, fun x y hx hy ↦ ?_⟩
  · exact φ.injective (by rw [Equiv.Perm.inv_def, φ.apply_symm_apply, hφ.1])
  · obtain ⟨k, hk⟩ := hφ.2.2 y x hy hx
    refine ⟨k, ?_⟩
    apply (φ ^ k).injective
    rw [perm_pow_inv_pow_apply, hk]

/-- Conjugating an additive orthomorphism by negation preserves `IsAddOrtho`. -/
theorem IsAddOrtho.negConj {φ : Equiv.Perm G} (hφ : IsAddOrtho φ) :
    IsAddOrtho (negConjPerm G φ) := by
  refine ⟨fun x y hxy ↦ ?_, fun d ↦ ?_⟩
  · dsimp only at hxy
    simp only [negConjPerm_apply] at hxy
    have h1 : -(φ (-x) - (-x)) = -(φ (-y) - (-y)) := by
      calc
        -(φ (-x) - (-x)) = -φ (-x) - x := by abel
        _ = -φ (-y) - y := hxy
        _ = -(φ (-y) - (-y)) := by abel
    exact neg_injective (hφ.1 (neg_injective h1))
  · obtain ⟨z, hz⟩ := hφ.2 (-d)
    dsimp only at hz ⊢
    refine ⟨-z, ?_⟩
    simp only [negConjPerm_apply, neg_neg]
    calc
      -φ z - (-z) = -(φ z - z) := by abel
      _ = -(-d) := by rw [hz]
      _ = d := neg_neg d

/-- Conjugating a rotational orthomorphism by negation preserves `IsAddRotationalOrtho`. -/
theorem IsAddRotationalOrtho.negConj {φ : Equiv.Perm G}
    (hφ : IsAddRotationalOrtho φ) : IsAddRotationalOrtho (negConjPerm G φ) := by
  refine ⟨by simp [hφ.1], hφ.2.1.negConj, fun x y hx hy ↦ ?_⟩
  obtain ⟨k, hk⟩ := hφ.2.2 (-x) (-y) (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hy)
  refine ⟨k, ?_⟩
  have hpow : negConjPerm G φ ^ k = (Equiv.neg G).permCongr (φ ^ k) := by
    simp [negConjPerm]
  rw [hpow, Equiv.permCongr_apply]
  simpa using congrArg Neg.neg hk

/-- Conjugating an additive orthomorphism by right translation preserves `IsAddOrtho`. -/
theorem IsAddOrtho.transConj (c : G) {φ : Equiv.Perm G} (hφ : IsAddOrtho φ) :
    IsAddOrtho (transConjPerm c φ) := by
  refine ⟨fun x y hxy ↦ ?_, fun d ↦ ?_⟩
  · dsimp only at hxy
    simp only [transConjPerm_apply] at hxy
    have h1 : φ (x - c) - (x - c) = φ (y - c) - (y - c) := by
      calc
        φ (x - c) - (x - c) = φ (x - c) + c - x := by abel
        _ = φ (y - c) + c - y := hxy
        _ = φ (y - c) - (y - c) := by abel
    exact sub_left_injective (hφ.1 h1)
  · obtain ⟨z, hz⟩ := hφ.2 d
    dsimp only at hz ⊢
    refine ⟨z + c, ?_⟩
    simp only [transConjPerm_apply, add_sub_cancel_right]
    calc
      φ z + c - (z + c) = φ z - z := by abel
      _ = d := hz

/-- Iterating `transConjPerm c φ` shifts the basepoint of `φ ^ k` by `c`. -/
theorem transConjPerm_pow_apply (c : G) (φ : Equiv.Perm G) (k : ℕ) (y : G) :
    ((transConjPerm c φ) ^ k) y = (φ ^ k) (y - c) + c := by
  have hpow : transConjPerm c φ ^ k = (Equiv.addRight c).permCongr (φ ^ k) :=
    (map_pow (Equiv.permCongrHom (Equiv.addRight c)) φ k).symm
  rw [hpow, Equiv.permCongr_apply]
  simp [Equiv.addRight, sub_eq_add_neg]

/-- Post-adding a constant `b : G` to an additive orthomorphism preserves `IsAddOrtho`. -/
theorem IsAddOrtho.addConst (b : G) {φ : Equiv.Perm G} (hφ : IsAddOrtho φ) :
    IsAddOrtho (addConstPerm b φ) := by
  refine ⟨fun x y hxy ↦ ?_, fun d ↦ ?_⟩
  · dsimp only at hxy
    simp only [addConstPerm_apply] at hxy
    have h1 : φ x - x = φ y - y := by
      calc
        φ x - x = (φ x + b - x) - b := by abel
        _ = (φ y + b - y) - b := by rw [hxy]
        _ = φ y - y := by abel
    exact hφ.1 h1
  · obtain ⟨z, hz⟩ := hφ.2 (d - b)
    dsimp only at hz ⊢
    refine ⟨z, ?_⟩
    simp only [addConstPerm_apply]
    calc
      φ z + b - z = (φ z - z) + b := by abel
      _ = (d - b) + b := by rw [hz]
      _ = d := sub_add_cancel d b

private theorem permCongr_addEquiv_apply {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    (φ : Equiv.Perm G) (x : H) :
    (e.toEquiv.permCongr φ) x = e (φ (e.symm x)) :=
  rfl

/-- Transporting `IsAddOrtho` along an additive group isomorphism `e : G ≃+ H`. -/
theorem IsAddOrtho.map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {φ : Equiv.Perm G} (hφ : IsAddOrtho φ) :
    IsAddOrtho (e.toEquiv.permCongr φ) := by
  refine ⟨fun x y hxy ↦ ?_, fun d ↦ ?_⟩
  · dsimp only at hxy
    rw [permCongr_addEquiv_apply, permCongr_addEquiv_apply] at hxy
    have hmap : e (φ (e.symm x) - e.symm x) = e (φ (e.symm y) - e.symm y) := by
      rw [map_sub, map_sub, e.apply_symm_apply, e.apply_symm_apply]
      exact hxy
    exact e.symm.injective (hφ.1 (e.injective hmap))
  · obtain ⟨z, hz⟩ := hφ.2 (e.symm d)
    dsimp only at hz ⊢
    refine ⟨e z, ?_⟩
    rw [permCongr_addEquiv_apply, e.symm_apply_apply, ← map_sub, hz, e.apply_symm_apply]

/-- Transporting `IsAddRotationalOrtho` along an additive group isomorphism `e : G ≃+ H`. -/
theorem IsAddRotationalOrtho.map_addEquiv {H : Type*} [AddCommGroup H]
    (e : G ≃+ H) {φ : Equiv.Perm G} (hφ : IsAddRotationalOrtho φ) :
    IsAddRotationalOrtho (e.toEquiv.permCongr φ) := by
  refine ⟨?_, hφ.2.1.map_addEquiv e, fun x y hx hy ↦ ?_⟩
  · rw [permCongr_addEquiv_apply, map_zero, hφ.1, map_zero]
  · have hx' : e.symm x ≠ 0 := fun h0 ↦ hx (by rw [← e.apply_symm_apply x, h0, map_zero])
    have hy' : e.symm y ≠ 0 := fun h0 ↦ hy (by rw [← e.apply_symm_apply y, h0, map_zero])
    obtain ⟨k, hk⟩ := hφ.2.2 (e.symm x) (e.symm y) hx' hy'
    refine ⟨k, ?_⟩
    have hpow : e.toEquiv.permCongr φ ^ k = e.toEquiv.permCongr (φ ^ k) :=
      (map_pow (Equiv.permCongrHom e.toEquiv) φ k).symm
    rw [hpow, permCongr_addEquiv_apply, hk, e.apply_symm_apply]

/-- **Four-Point Difference Preservation**: if `Φ` agrees with an additive orthomorphism `Φ₀`
outside a four-tuple `P : Fin 4 → G`, and the four differences `Φ (P i) - P i` are a permutation `π`
of the four differences `Φ₀ (P j) - P j`, then `IsAddOrtho Φ`. -/
theorem isAddOrtho_of_four_perm [Finite G] {Φ Φ₀ : Equiv.Perm G} (hΦ₀ : IsAddOrtho Φ₀)
    (P : Fin 4 → G) (heq : ∀ x, (∀ i : Fin 4, x ≠ P i) → Φ x = Φ₀ x)
    (π : Equiv.Perm (Fin 4)) (hdiff : ∀ i : Fin 4, Φ (P i) - P i = Φ₀ (P (π i)) - P (π i)) :
    IsAddOrtho Φ := by
  rw [isAddOrtho_iff_surjective]
  intro d
  obtain ⟨x₀, hx₀⟩ := hΦ₀.2 d
  dsimp only at hx₀
  classical
  by_cases hmem : ∃ j : Fin 4, x₀ = P j
  · obtain ⟨j, rfl⟩ := hmem
    refine ⟨P (π⁻¹ j), ?_⟩
    dsimp only
    rw [hdiff (π⁻¹ j), Equiv.Perm.inv_def, π.apply_symm_apply]
    exact hx₀
  · push Not at hmem
    refine ⟨x₀, ?_⟩
    dsimp only
    rw [heq x₀ hmem]
    exact hx₀

end OrthoDefs

section RSequenceableBridge

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Every nontrivial finite additive commutative group admitting a rotational orthomorphism is
additively R-sequenceable. -/
theorem IsAddRotationalOrtho.isAddRSequenceable [Nontrivial G] {φ : Equiv.Perm G}
    (hφ : IsAddRotationalOrtho φ) : IsAddRSequenceable G := by
  cases nonempty_fintype G
  classical
  let S := {x : G // x ≠ 0}
  have hmem : ∀ x : G, φ x ≠ 0 ↔ x ≠ 0 := by
    intro x
    exact ⟨fun h h0 ↦ h (h0 ▸ hφ.1), hφ.apply_ne_zero⟩
  let P : Equiv.Perm S := φ.subtypePerm hmem
  have hP_pow : ∀ (k : ℕ) (x : S), ((P ^ k) x).1 = (φ ^ k) x.1 := by
    intro k x
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact congrArg φ (ih x)
  have hfull : P.IsFullCycle := by
    rw [Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq]
    intro x y
    obtain ⟨k, hk⟩ := hφ.2.2 x.1 y.1 x.2 y.2
    exact ⟨k, Subtype.ext (by rw [hP_pow, hk])⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : G)
  let s₀ : S := ⟨x₀, hx₀⟩
  let m := Fintype.card S
  have hm_card : m + 1 = Fintype.card G := by
    have hcardS : Fintype.card S = Fintype.card G - 1 := by
      simp [S]
    have hpos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    omega
  let g : Fin m → G := fun i ↦ ((P ^ (i : ℕ)) s₀).1
  have hg_inj : Function.Injective g := by
    intro i j hij
    exact hfull.injective_pow_apply s₀ (Subtype.ext hij)
  have hg_ne : ∀ i : Fin m, g i ≠ 0 := fun i ↦ ((P ^ (i : ℕ)) s₀).2
  have hdiff_eq : ∀ i : Fin m, addRConsecutiveDiff g i = φ (g i) - g i := by
    intro i
    rw [addRConsecutiveDiff_apply, add_comm, ← sub_eq_add_neg]
    congr 1
    by_cases hlt : i.1 + 1 < m
    · have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simp only [g, hmod, hP_pow, pow_succ', Equiv.Perm.mul_apply]
    · have heq : i.1 + 1 = m := by omega
      have hwrap : (P ^ m) s₀ = s₀ := hfull.pow_card_apply s₀
      have hstep : φ (g i) = ((P ^ (i.1 + 1)) s₀).1 := by
        rw [hP_pow, pow_succ', Equiv.Perm.mul_apply]
        exact congrArg φ (hP_pow i.1 s₀)
      rw [hstep, heq, hwrap]
      simp [g, Nat.mod_self]
  have hdiff_inj : Function.Injective (addRConsecutiveDiff g) := by
    intro i j hij
    rw [hdiff_eq i, hdiff_eq j] at hij
    exact hg_inj (hφ.2.1.1 hij)
  have hdiff_ne : ∀ i : Fin m, addRConsecutiveDiff g i ≠ 0 := by
    intro i
    rw [hdiff_eq i, sub_ne_zero]
    exact hφ.apply_ne_self (hg_ne i)
  exact ⟨m, g, (isAddRSequencing_iff_of_card_eq hm_card g).mpr ⟨hg_inj, hg_ne, hdiff_inj, hdiff_ne⟩⟩

/-- Every nontrivial finite additively R-sequenceable commutative group admits a rotational
additive orthomorphism. -/
theorem IsAddRSequenceable.exists_isAddRotationalOrtho [Nontrivial G]
    (hG : IsAddRSequenceable G) : ∃ φ : Equiv.Perm G, IsAddRotationalOrtho φ := by
  cases nonempty_fintype G
  classical
  obtain ⟨m, g, hg⟩ := hG
  have hm_card : m + 1 = Fintype.card G := hg.card_eq
  have hcardG : 2 ≤ Fintype.card G := Fintype.one_lt_card
  have hm_pos : 0 < m := by omega
  have _ : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let S := {x : G // x ≠ 0}
  have hcardS : Fintype.card S = m := by
    have h1 : Fintype.card S = Fintype.card G - 1 := by
      simp [S]
    omega
  let gS : Fin m → S := fun i ↦ ⟨g i, hg.ne_zero i⟩
  have hgS_inj : Function.Injective gS := fun i j h ↦ hg.injective (congrArg Subtype.val h)
  have hgS_bij : Function.Bijective gS :=
    (Fintype.bijective_iff_injective_and_card gS).mpr ⟨hgS_inj, by rw [Fintype.card_fin, hcardS]⟩
  let eFinS : Fin m ≃ S := Equiv.ofBijective gS hgS_bij
  let eZModFin : ZMod m ≃ Fin m :=
    { toFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      invFun := fun i ↦ (i.1 : ZMod m)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2) }
  let eZModS : ZMod m ≃ S := eZModFin.trans eFinS
  let P : Equiv.Perm S := eZModS.permCongr (Equiv.addRight (1 : ZMod m))
  have hfull : P.IsFullCycle :=
    (Equiv.Perm.isFullCycle_addRight_one_zmod m).permCongr eZModS
  let eSplit : G ≃ {x : G // x = 0} ⊕ S := (Equiv.sumCompl (fun x : G ↦ x = 0)).symm
  let φ : Equiv.Perm G := eSplit.symm.permCongr ((Equiv.refl _).sumCongr P)
  have hφ0 : φ 0 = 0 := by
    simp [φ, eSplit, Equiv.sumCompl]
  have hφ_on_S : ∀ s : S, φ s.1 = (P s).1 := by
    intro s
    have hs : ¬ (s.1 = 0) := s.2
    simp [φ, eSplit, Equiv.sumCompl, hs]
  have hP_pow : ∀ (k : ℕ) (s : S), (φ ^ k) s.1 = ((P ^ k) s).1 := by
    intro k s
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hφ_on_S]
  have hφ_g : ∀ i : Fin m,
      φ (g i) = g ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
    intro i
    have hs : g i = (eFinS i).1 := rfl
    rw [hs, hφ_on_S (eFinS i)]
    have hP_app : P (eFinS i) = eFinS (eZModFin (eZModFin.symm i + 1)) := by
      simp [P, eZModS, Equiv.permCongr_apply, Equiv.addRight]
    rw [hP_app]
    have hfin : eZModFin (eZModFin.symm i + 1) =
        ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
      ext
      change ((i.1 : ZMod m) + 1).val = (i.1 + 1) % m
      rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
    rw [hfin]
    rfl
  have hortho : IsAddOrtho φ := by
    rw [isAddOrtho_iff_surjective]
    intro d
    by_cases hd : d = 0
    · refine ⟨0, ?_⟩
      dsimp only
      rw [hd, hφ0, sub_self]
    · have hmem : d ∈ Set.range (addRConsecutiveDiff g) := by
        rw [hg.range_addRConsecutiveDiff_eq]
        exact hd
      obtain ⟨i, hi⟩ := hmem
      refine ⟨g i, ?_⟩
      dsimp only
      rw [hφ_g i, sub_eq_add_neg, add_comm]
      exact hi
  refine ⟨φ, hφ0, hortho, fun x y hx hy ↦ ?_⟩
  obtain ⟨k, hk⟩ := (Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mp hfull)
    ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨k, ?_⟩
  rw [hP_pow k ⟨x, hx⟩, hk]

end RSequenceableBridge

section FourSplicePredicates

variable {G : Type*} [AddCommGroup G]

/-- Even-order four-point double-swap splice witness (`q₁ = φ q₂`, `q₃ = q₂ - q₁`,
`φ q₃ = φ q₁ - q₁`, with `0, q₁, q₂, q₃` pairwise distinct). -/
@[expose]
def HasEvenFourSplice (φ : Equiv.Perm G) : Prop :=
  ∃ q₂ : G,
    q₂ ≠ 0 ∧
    φ q₂ ≠ 0 ∧
    q₂ - φ q₂ ≠ 0 ∧
    q₂ - φ q₂ ≠ φ q₂ ∧
    φ (q₂ - φ q₂) = φ (φ q₂) - φ q₂

theorem hasEvenFourSplice_iff {φ : Equiv.Perm G} :
    HasEvenFourSplice φ ↔
      ∃ q₂ : G,
        q₂ ≠ 0 ∧
        φ q₂ ≠ 0 ∧
        q₂ - φ q₂ ≠ 0 ∧
        q₂ - φ q₂ ≠ φ q₂ ∧
        φ (q₂ - φ q₂) = φ (φ q₂) - φ q₂ :=
  Iff.rfl

/-- Odd-order four-cycle splice witness (`q₁ = φ q₂`, `q₃ = q₂ - q₁`, `φ q₁ = φ q₃ - q₃`, with
`0, q₁, q₂, q₃` pairwise distinct). -/
@[expose]
def HasOddFourSplice (φ : Equiv.Perm G) : Prop :=
  ∃ q₂ : G,
    q₂ ≠ 0 ∧
    φ q₂ ≠ 0 ∧
    q₂ - φ q₂ ≠ 0 ∧
    q₂ - φ q₂ ≠ φ q₂ ∧
    φ (φ q₂) = φ (q₂ - φ q₂) - (q₂ - φ q₂)

theorem hasOddFourSplice_iff {φ : Equiv.Perm G} :
    HasOddFourSplice φ ↔
      ∃ q₂ : G,
        q₂ ≠ 0 ∧
        φ q₂ ≠ 0 ∧
        q₂ - φ q₂ ≠ 0 ∧
        q₂ - φ q₂ ≠ φ q₂ ∧
        φ (φ q₂) = φ (q₂ - φ q₂) - (q₂ - φ q₂) :=
  Iff.rfl

/-- Transporting `HasEvenFourSplice` along an additive group isomorphism `e : G ≃+ H`. -/
theorem HasEvenFourSplice.map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {φ : Equiv.Perm G} (h : HasEvenFourSplice φ) :
    HasEvenFourSplice (e.toEquiv.permCongr φ) := by
  obtain ⟨q₂, hq₂0, hq₁0, hq₃0, hq₃1, heq⟩ := h
  let φ' := e.toEquiv.permCongr φ
  have h1 : φ' (e q₂) = e (φ q₂) := by
    change e (φ (e.symm (e q₂))) = e (φ q₂)
    rw [e.symm_apply_apply]
  have h2 : φ' (φ' (e q₂)) = e (φ (φ q₂)) := by
    rw [h1]
    change e (φ (e.symm (e (φ q₂)))) = e (φ (φ q₂))
    rw [e.symm_apply_apply]
  have hsub : e q₂ - φ' (e q₂) = e (q₂ - φ q₂) := by
    rw [h1, ← map_sub]
  have h3 : φ' (e q₂ - φ' (e q₂)) = e (φ (q₂ - φ q₂)) := by
    rw [hsub]
    change e (φ (e.symm (e (q₂ - φ q₂)))) = e (φ (q₂ - φ q₂))
    rw [e.symm_apply_apply]
  refine ⟨e q₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h0 ↦ hq₂0 (e.injective (h0.trans (map_zero e).symm))
  · rw [h1]
    exact fun h0 ↦ hq₁0 (e.injective (h0.trans (map_zero e).symm))
  · rw [hsub]
    exact fun h0 ↦ hq₃0 (e.injective (h0.trans (map_zero e).symm))
  · rw [hsub, h1]
    exact fun h0 ↦ hq₃1 (e.injective h0)
  · rw [h3, h2, h1, ← map_sub]
    exact congrArg e heq

/-- Transporting `HasOddFourSplice` along an additive group isomorphism `e : G ≃+ H`. -/
theorem HasOddFourSplice.map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {φ : Equiv.Perm G} (h : HasOddFourSplice φ) :
    HasOddFourSplice (e.toEquiv.permCongr φ) := by
  obtain ⟨q₂, hq₂0, hq₁0, hq₃0, hq₃1, heq⟩ := h
  let φ' := e.toEquiv.permCongr φ
  have h1 : φ' (e q₂) = e (φ q₂) := by
    change e (φ (e.symm (e q₂))) = e (φ q₂)
    rw [e.symm_apply_apply]
  have h2 : φ' (φ' (e q₂)) = e (φ (φ q₂)) := by
    rw [h1]
    change e (φ (e.symm (e (φ q₂)))) = e (φ (φ q₂))
    rw [e.symm_apply_apply]
  have hsub : e q₂ - φ' (e q₂) = e (q₂ - φ q₂) := by
    rw [h1, ← map_sub]
  have h3 : φ' (e q₂ - φ' (e q₂)) = e (φ (q₂ - φ q₂)) := by
    rw [hsub]
    change e (φ (e.symm (e (q₂ - φ q₂)))) = e (φ (q₂ - φ q₂))
    rw [e.symm_apply_apply]
  refine ⟨e q₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h0 ↦ hq₂0 (e.injective (h0.trans (map_zero e).symm))
  · rw [h1]
    exact fun h0 ↦ hq₁0 (e.injective (h0.trans (map_zero e).symm))
  · rw [hsub]
    exact fun h0 ↦ hq₃0 (e.injective (h0.trans (map_zero e).symm))
  · rw [hsub, h1]
    exact fun h0 ↦ hq₃1 (e.injective h0)
  · rw [h2, h3, hsub, ← map_sub]
    exact congrArg e heq

end FourSplicePredicates

end PaperLib.FriedlanderGordonMiller
