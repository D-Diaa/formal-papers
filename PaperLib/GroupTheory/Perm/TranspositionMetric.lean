/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Transposition Cayley Metric and Geodesic Intervals

This module develops the transposition Cayley metric `PaperLib.Equiv.Perm.transpositionDist` on
the symmetric group `Equiv.Perm α`, its associated geodesic intervals
`PaperLib.Equiv.Perm.transpositionInterval`, Biane's moved-point bound with involution equality
characterization, and Biane's cycle-preservation theorem along minimal transposition
factorizations, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Equiv.Perm.transpositionDist`: transposition Cayley distance
  `Nat.card α - TauCeti.orbitCount (σ * τ⁻¹)` on `Equiv.Perm α`.
- `PaperLib.Equiv.Perm.transpositionInterval`: metric geodesic interval `[σ, τ]` for
  `PaperLib.Equiv.Perm.transpositionDist`.

## Main results

- `PaperLib.Equiv.Perm.transpositionDist_self`,
  `PaperLib.Equiv.Perm.transpositionDist_comm`,
  `PaperLib.Equiv.Perm.transpositionDist_mul_left`,
  `PaperLib.Equiv.Perm.transpositionDist_mul_right`,
  `PaperLib.Equiv.Perm.transpositionDist_inv`,
  `PaperLib.Equiv.Perm.transpositionDist_permCongr`,
  `PaperLib.Equiv.Perm.transpositionDist_eq_zero_iff`,
  `PaperLib.Equiv.Perm.transpositionDist_triangle`: metric axioms, bi-invariance, and conjugation
  invariance of `transpositionDist`.
- `PaperLib.Equiv.Perm.isLeast_transpositionDist`,
  `PaperLib.Equiv.Perm.transpositionDist_isSwap_one`,
  `PaperLib.Equiv.Perm.transpositionDist_swap_mul_self`: characterization of `transpositionDist` as
  the minimum length of a transposition factorization.
- `PaperLib.Equiv.Perm.transpositionDist_one_eq_card_support_sub_card_cycleType`,
  `PaperLib.Equiv.Perm.card_support_le_two_mul_transpositionDist_one`,
  `PaperLib.Equiv.Perm.card_support_eq_two_mul_transpositionDist_one_iff_sq_eq_one`: cycle-type
  support formula and Biane's moved-point bound with involution equality characterization.
- `PaperLib.Equiv.Perm.sameCycle_of_mem_transpositionInterval_one`: Biane's geodesic
  cycle-preservation theorem for permutations in `[1, σ]`.

## References

* P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph
  Series **11**, Institute of Mathematical Statistics, 1988, doi:10.1214/lnms/1215467407.
* P. Biane, "Representations of symmetric groups and free probability", *Advances in Mathematics*
  **138** (1998), no. 1, 126–181, doi:10.1006/aima.1998.1745.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer, 2001,
  doi:10.1007/978-1-4757-6804-6.
* A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, London Mathematical
  Society Lecture Note Series **335**, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511735127.
* B. Collins and I. Nechita, "Random Quantum Channels I: Graphical Calculus and the Bell State
  Phenomenon", *Communications in Mathematical Physics* **297** (2010), no. 2, 345–370,
  doi:10.1007/s00220-010-1012-0.
-/

public section

noncomputable section

open TauCeti

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section TranspositionDist

variable {α β : Type*}

/-- The transposition Cayley distance on `Equiv.Perm α`, defined as `Nat.card α` minus the number
of cycles (including fixed points) of `σ * τ⁻¹`. On a finite type, this equals the minimum number
of transpositions whose product transforms `τ` into `σ`. -/
@[expose]
def transpositionDist (σ τ : Perm α) : ℕ :=
  Nat.card α - orbitCount (σ * τ⁻¹)

/-- Definitional unfolding of `PaperLib.Equiv.Perm.transpositionDist`. -/
theorem transpositionDist_def (σ τ : Perm α) :
    transpositionDist σ τ = Nat.card α - orbitCount (σ * τ⁻¹) := by rfl

/-- The transposition distance from a permutation to itself is zero. -/
@[simp]
theorem transpositionDist_self (σ : Perm α) : transpositionDist σ σ = 0 := by
  simp [transpositionDist]

/-- The transposition distance from `σ` to `1` equals `Nat.card α - orbitCount σ`. -/
@[simp]
theorem transpositionDist_one_right (σ : Perm α) :
    transpositionDist σ 1 = Nat.card α - orbitCount σ := by
  simp [transpositionDist]

/-- The transposition distance from `1` to `σ` equals `Nat.card α - orbitCount σ`. -/
@[simp]
theorem transpositionDist_one_left (σ : Perm α) :
    transpositionDist 1 σ = Nat.card α - orbitCount σ := by
  simp [transpositionDist]

/-- The transposition distance on `Equiv.Perm α` is bounded above by `Nat.card α`. -/
theorem transpositionDist_le_card (σ τ : Perm α) :
    transpositionDist σ τ ≤ Nat.card α := by
  rw [transpositionDist_def]
  exact Nat.sub_le _ _

/-- Symmetry of the transposition Cayley distance. -/
theorem transpositionDist_comm (σ τ : Perm α) :
    transpositionDist σ τ = transpositionDist τ σ := by
  rw [transpositionDist_def, transpositionDist_def, ← Equiv.Perm.orbitCount_inv (σ * τ⁻¹)]
  simp [mul_inv_rev]

/-- Right-multiplication invariance of the transposition Cayley distance. -/
@[simp]
theorem transpositionDist_mul_right (σ τ ρ : Perm α) :
    transpositionDist (σ * ρ) (τ * ρ) = transpositionDist σ τ := by
  have h : σ * ρ * (τ * ρ)⁻¹ = σ * τ⁻¹ := by group
  rw [transpositionDist_def, transpositionDist_def, h]

/-- Left-multiplication invariance of the transposition Cayley distance. -/
@[simp]
theorem transpositionDist_mul_left (ρ σ τ : Perm α) :
    transpositionDist (ρ * σ) (ρ * τ) = transpositionDist σ τ := by
  have h : ρ * σ * (ρ * τ)⁻¹ = ρ * (σ * τ⁻¹) * ρ⁻¹ := by group
  rw [transpositionDist_def, transpositionDist_def, h, orbitCount_conj]

/-- Inversion invariance of the transposition Cayley distance. -/
@[simp]
theorem transpositionDist_inv (σ τ : Perm α) :
    transpositionDist σ⁻¹ τ⁻¹ = transpositionDist σ τ := by
  have horb : orbitCount (σ⁻¹ * (τ⁻¹)⁻¹) = orbitCount (σ * τ⁻¹) := by
    rw [inv_inv, orbitCount_mul_comm, ← Equiv.Perm.orbitCount_inv (τ * σ⁻¹), mul_inv_rev, inv_inv]
  rw [transpositionDist_def, transpositionDist_def, horb]

/-- Reduction of `transpositionDist σ τ` to `transpositionDist (σ * τ⁻¹) 1`. -/
theorem transpositionDist_eq_transpositionDist_one (σ τ : Perm α) :
    transpositionDist σ τ = transpositionDist (σ * τ⁻¹) 1 := by
  simp [transpositionDist]

/-- Reduction of `transpositionDist σ τ` to `transpositionDist (σ⁻¹ * τ) 1`. -/
theorem transpositionDist_eq_transpositionDist_inv_mul_one (σ τ : Perm α) :
    transpositionDist σ τ = transpositionDist (σ⁻¹ * τ) 1 := by
  have h := transpositionDist_mul_left σ⁻¹ σ τ
  simpa [transpositionDist_comm] using h.symm

/-- Conjugation by an equivalence `e : α ≃ β` preserves `transpositionDist`. -/
@[simp]
theorem transpositionDist_permCongr (e : α ≃ β) (σ τ : Perm α) :
    transpositionDist (e.permCongr σ) (e.permCongr τ) = transpositionDist σ τ := by
  have h : e.permCongr σ * (e.permCongr τ)⁻¹ = e.permCongr (σ * τ⁻¹) := by
    ext y
    simp [Equiv.permCongr_def]
  rw [transpositionDist_def, transpositionDist_def, h, Equiv.orbitCount_permCongr,
    Nat.card_congr e]

section Finite

variable [Finite α]

/-- On a finite type, `orbitCount σ + transpositionDist σ 1 = Nat.card α`. -/
theorem orbitCount_add_transpositionDist_one (σ : Perm α) :
    orbitCount σ + transpositionDist σ 1 = Nat.card α := by
  have hle := σ.orbitCount_le_card
  rw [transpositionDist_one_right]
  omega

/-- On a finite type, `orbitCount (σ * τ⁻¹) + transpositionDist σ τ = Nat.card α`. -/
theorem orbitCount_mul_inv_add_transpositionDist (σ τ : Perm α) :
    orbitCount (σ * τ⁻¹) + transpositionDist σ τ = Nat.card α :=
  orbitCount_add_transpositionDist_one (σ * τ⁻¹)

/-- Two permutations on a finite type have zero transposition distance if and only if they are
equal. -/
@[simp]
theorem transpositionDist_eq_zero_iff {σ τ : Perm α} :
    transpositionDist σ τ = 0 ↔ σ = τ := by
  constructor
  · intro h
    by_contra hne
    have hne1 : σ * τ⁻¹ ≠ 1 := fun h1 ↦ hne (mul_inv_eq_one.mp h1)
    have hlt := orbitCount_lt_card_of_ne_one hne1
    rw [transpositionDist_def] at h
    omega
  · rintro rfl
    exact transpositionDist_self σ

/-- Two permutations on a finite type have strictly positive transposition distance if and only if
they are distinct. -/
theorem transpositionDist_pos_iff {σ τ : Perm α} :
    0 < transpositionDist σ τ ↔ σ ≠ τ := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, transpositionDist_eq_zero_iff]

/-- The triangle inequality for the transposition Cayley distance on `Equiv.Perm α`. -/
theorem transpositionDist_triangle (σ ρ τ : Perm α) :
    transpositionDist σ τ ≤ transpositionDist σ ρ + transpositionDist ρ τ := by
  have h := (σ * τ⁻¹).orbitCount_mul_add_orbitCount_le_orbitCount_add_card (τ * ρ⁻¹)
  have hmul : σ * τ⁻¹ * (τ * ρ⁻¹) = σ * ρ⁻¹ := by group
  have hinv : orbitCount (τ * ρ⁻¹) = orbitCount (ρ * τ⁻¹) := by
    rw [← Equiv.Perm.orbitCount_inv (ρ * τ⁻¹), mul_inv_rev, inv_inv]
  rw [hmul, hinv] at h
  have h1 := orbitCount_mul_inv_add_transpositionDist σ ρ
  have h2 := orbitCount_mul_inv_add_transpositionDist ρ τ
  have h3 := orbitCount_mul_inv_add_transpositionDist σ τ
  omega

/-- The transposition distance `transpositionDist σ τ` is the minimum length of a list of
transpositions whose product is `σ * τ⁻¹`. -/
theorem isLeast_transpositionDist [DecidableEq α] (σ τ : Perm α) :
    IsLeast {m : ℕ | ∃ L : List (Perm α), (∀ g ∈ L, g.IsSwap) ∧ L.prod = σ * τ⁻¹ ∧ L.length = m}
      (transpositionDist σ τ) :=
  (σ * τ⁻¹).isLeast_card_sub_orbitCount

/-- Every transposition has distance `1` from the identity permutation. -/
theorem transpositionDist_isSwap_one [DecidableEq α] {σ : Perm α} (hσ : σ.IsSwap) :
    transpositionDist σ 1 = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := hσ
  have horb := orbitCount_swap_add_one (α := α) hab
  rw [transpositionDist_one_right]
  omega

/-- Left-multiplying `σ` by a transposition `Equiv.swap a b` (`a ≠ b`) moves `σ` by distance
`1`. -/
theorem transpositionDist_swap_mul_self [DecidableEq α] (a b : α) (hab : a ≠ b) (σ : Perm α) :
    transpositionDist (Equiv.swap a b * σ) σ = 1 := by
  rw [show transpositionDist (Equiv.swap a b * σ) σ = transpositionDist (Equiv.swap a b) 1 by
    simpa using transpositionDist_mul_right (Equiv.swap a b) 1 σ]
  exact transpositionDist_isSwap_one ⟨a, b, hab, rfl⟩

end Finite

section FintypeSupport

variable [Fintype α] [DecidableEq α]

/-- On a `Fintype`, the transposition distance from `σ` to `1` equals the number of moved points
minus the number of nontrivial disjoint cycles of `σ`. -/
theorem transpositionDist_one_eq_card_support_sub_card_cycleType (σ : Perm α) :
    transpositionDist σ 1 = σ.support.card - σ.cycleType.card := by
  have horb : orbitCount σ = σ.cycleType.card + (Fintype.card α - σ.support.card) := by
    rw [σ.orbitCount_eq_card_parts_partition, σ.parts_partition, Multiset.card_add,
      Multiset.card_replicate]
  have hsupp : σ.support.card ≤ Fintype.card α := Finset.card_le_univ _
  have hcyc : 2 * σ.cycleType.card ≤ σ.support.card := by
    rw [← σ.sum_cycleType]
    simpa [mul_comm] using Multiset.card_nsmul_le_sum (fun _ hc ↦ σ.two_le_of_mem_cycleType hc)
  rw [transpositionDist_one_right, Nat.card_eq_fintype_card, horb]
  omega

/-- Biane's moved-point bound: every permutation `σ` moves at most twice as many points as its
transposition distance to the identity. -/
theorem card_support_le_two_mul_transpositionDist_one (σ : Perm α) :
    σ.support.card ≤ 2 * transpositionDist σ 1 := by
  have hcyc : 2 * σ.cycleType.card ≤ σ.support.card := by
    rw [← σ.sum_cycleType]
    simpa [mul_comm] using Multiset.card_nsmul_le_sum (fun _ hc ↦ σ.two_le_of_mem_cycleType hc)
  rw [transpositionDist_one_eq_card_support_sub_card_cycleType]
  omega

private lemma sum_eq_two_mul_card_iff_forall_eq_two {m : Multiset ℕ}
    (h2 : ∀ x ∈ m, 2 ≤ x) : m.sum = 2 * m.card ↔ ∀ x ∈ m, x = 2 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 2 ≤ a := h2 a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 2 ≤ x := fun x hx ↦ h2 x (Multiset.mem_cons_of_mem hx)
    have hle : 2 * s.card ≤ s.sum := by
      simpa [mul_comm] using Multiset.card_nsmul_le_sum hs
    simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.mem_cons, forall_eq_or_imp]
    constructor
    · intro hsum
      have ha_eq : a = 2 := by omega
      have hs_eq : s.sum = 2 * s.card := by omega
      exact ⟨ha_eq, (ih hs).mp hs_eq⟩
    · rintro ⟨rfl, hs_all⟩
      have hs_eq : s.sum = 2 * s.card := (ih hs).mpr hs_all
      omega

/-- Equality holds in Biane's moved-point bound `σ.support.card ≤ 2 * transpositionDist σ 1` if
and only if `σ` is an involution (`σ ^ 2 = 1`). -/
theorem card_support_eq_two_mul_transpositionDist_one_iff_sq_eq_one (σ : Perm α) :
    σ.support.card = 2 * transpositionDist σ 1 ↔ σ ^ 2 = 1 := by
  have h2 : ∀ c ∈ σ.cycleType, 2 ≤ c := fun _ hc ↦ σ.two_le_of_mem_cycleType hc
  have hle : 2 * σ.cycleType.card ≤ σ.support.card := by
    rw [← σ.sum_cycleType]
    simpa [mul_comm] using Multiset.card_nsmul_le_sum h2
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [transpositionDist_one_eq_card_support_sub_card_cycleType, σ.pow_prime_eq_one_iff (p := 2),
    ← sum_eq_two_mul_card_iff_forall_eq_two h2, σ.sum_cycleType]
  omega

end FintypeSupport

end TranspositionDist

/-! ### Transposition Geodesic Intervals and Cycle Preservation -/

section TranspositionInterval

variable {α : Type*}

/-- The transposition geodesic interval `[σ, τ]` in `Equiv.Perm α`, consisting of all permutations
`π` that saturate the triangle inequality between `σ` and `τ`. -/
@[expose]
def transpositionInterval (σ τ : Perm α) : Set (Perm α) :=
  {π : Perm α | transpositionDist σ π + transpositionDist π τ = transpositionDist σ τ}

/-- Definitional unfolding of `PaperLib.Equiv.Perm.transpositionInterval`. -/
theorem transpositionInterval_def (σ τ : Perm α) :
    transpositionInterval σ τ =
      {π : Perm α | transpositionDist σ π + transpositionDist π τ = transpositionDist σ τ} := by
  rfl

/-- Membership characterization for the transposition geodesic interval `[σ, τ]`. -/
@[simp, grind =]
theorem mem_transpositionInterval_iff {σ τ π : Perm α} :
    π ∈ transpositionInterval σ τ ↔
      transpositionDist σ π + transpositionDist π τ = transpositionDist σ τ := by rfl

/-- The left endpoint `σ` belongs to `[σ, τ]`. -/
theorem left_mem_transpositionInterval (σ τ : Perm α) :
    σ ∈ transpositionInterval σ τ := by
  simp [transpositionInterval]

/-- The right endpoint `τ` belongs to `[σ, τ]`. -/
theorem right_mem_transpositionInterval (σ τ : Perm α) :
    τ ∈ transpositionInterval σ τ := by
  simp [transpositionInterval]

/-- Symmetry of transposition geodesic intervals: `[σ, τ] = [τ, σ]`. -/
theorem transpositionInterval_comm (σ τ : Perm α) :
    transpositionInterval σ τ = transpositionInterval τ σ := by
  ext π
  simp [transpositionDist_comm, add_comm]

/-- Left multiplication translates transposition geodesic intervals. -/
theorem mem_transpositionInterval_mul_left_iff (ρ σ τ π : Perm α) :
    ρ * π ∈ transpositionInterval (ρ * σ) (ρ * τ) ↔ π ∈ transpositionInterval σ τ := by
  simp

/-- Right multiplication translates transposition geodesic intervals. -/
theorem mem_transpositionInterval_mul_right_iff (ρ σ τ π : Perm α) :
    π * ρ ∈ transpositionInterval (σ * ρ) (τ * ρ) ↔ π ∈ transpositionInterval σ τ := by
  simp

section Finite

variable [Finite α]

/-- On a finite type, the degenerate geodesic interval `[σ, σ]` is `{σ}`. -/
@[simp]
theorem transpositionInterval_self (σ : Perm α) :
    transpositionInterval σ σ = {σ} := by
  ext π
  simp only [mem_transpositionInterval_iff, transpositionDist_self, Nat.add_eq_zero_iff,
    transpositionDist_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

private lemma sameCycle_of_mem_transpositionInterval_one_aux :
    ∀ k : ℕ, ∀ {σ β : Perm α}, transpositionDist 1 β = k →
      β ∈ transpositionInterval 1 σ → ∀ x : α, σ.SameCycle x (β x)
  | 0, σ, β, hk, _, x => by
    have hβ : β = 1 := (transpositionDist_eq_zero_iff.mp hk).symm
    subst hβ
    exact SameCycle.rfl
  | k + 1, σ, β, hk, hβ, x => by
    classical
    have hne : β ≠ 1 := by
      intro h1
      rw [h1, transpositionDist_self] at hk
      omega
    have hex : ∃ a : α, β a ≠ a := by
      by_contra! hall
      apply hne
      ext z
      exact hall z
    obtain ⟨a, ha⟩ := hex
    set b := β a
    have hab : a ≠ b := ha.symm
    set β' := Equiv.swap a b * β
    have hsc_ab : β.SameCycle a b := ⟨1, by simp [b]⟩
    have horb_β' : orbitCount β' = orbitCount β + 1 :=
      orbitCount_swap_mul_of_sameCycle hab hsc_ab
    have horb_β := orbitCount_add_transpositionDist_one β
    rw [transpositionDist_comm β 1, hk] at horb_β
    have hk' : transpositionDist 1 β' = k := by
      rw [transpositionDist_one_left, horb_β']
      omega
    have htri1 : transpositionDist 1 σ ≤ transpositionDist 1 β' + transpositionDist β' σ :=
      transpositionDist_triangle 1 β' σ
    have htri2 : transpositionDist β' σ ≤ transpositionDist β' β + transpositionDist β σ :=
      transpositionDist_triangle β' β σ
    have hd_step : transpositionDist β' β = 1 := by
      simpa [β'] using transpositionDist_swap_mul_self a b hab β
    have hgeo : transpositionDist 1 β + transpositionDist β σ = transpositionDist 1 σ :=
      mem_transpositionInterval_iff.mp hβ
    have hd_β'σ : transpositionDist β' σ = transpositionDist β σ + 1 := by omega
    have hβ'_mem : β' ∈ transpositionInterval 1 σ := by
      rw [mem_transpositionInterval_iff, hk', hd_β'σ]
      omega
    have ih : ∀ y : α, σ.SameCycle y (β' y) :=
      sameCycle_of_mem_transpositionInterval_one_aux k hk' hβ'_mem
    have hnot_sc : ¬ (β * σ⁻¹).SameCycle a b := by
      intro hsc
      have hinc : orbitCount (Equiv.swap a b * (β * σ⁻¹)) = orbitCount (β * σ⁻¹) + 1 :=
        orbitCount_swap_mul_of_sameCycle hab hsc
      have heq_mul : Equiv.swap a b * (β * σ⁻¹) = β' * σ⁻¹ := (mul_assoc _ _ _).symm
      rw [heq_mul] at hinc
      have hsum1 := orbitCount_mul_inv_add_transpositionDist β σ
      have hsum2 := orbitCount_mul_inv_add_transpositionDist β' σ
      omega
    have hper : b ∈ Function.periodicPts ((β * σ⁻¹ : Perm α) : α → α) := by
      cases nonempty_fintype α
      exact (β * σ⁻¹).injective.mem_periodicPts b
    have hsc_prod : (β' * σ⁻¹).SameCycle a b := by
      simpa [β', mul_assoc] using
        sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hper hnot_sc
    have hall_prod : ∀ y : α, σ.SameCycle y ((β' * σ⁻¹) y) := by
      intro y
      have h1 : σ.SameCycle y (σ⁻¹ y) := ⟨-1, by simp⟩
      have h2 : σ.SameCycle (σ⁻¹ y) (β' (σ⁻¹ y)) := ih (σ⁻¹ y)
      exact h1.trans h2
    have hσ_ab : σ.SameCycle a b :=
      SameCycle.of_forall_sameCycle_apply hall_prod hsc_prod
    have hβ_eq : β = Equiv.swap a b * β' := by
      simp [β', ← mul_assoc]
    rw [hβ_eq, Perm.mul_apply]
    by_cases hxa : β' x = a
    · rw [hxa, Equiv.swap_apply_left]
      exact (ih x).trans (hxa ▸ hσ_ab)
    · by_cases hxb : β' x = b
      · rw [hxb, Equiv.swap_apply_right]
        exact (ih x).trans (hxb ▸ hσ_ab.symm)
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        exact ih x

/-- **Biane's geodesic cycle-preservation theorem**: every permutation `β` lying on the
transposition geodesic interval `[1, σ]` preserves each cycle of `σ`. -/
theorem sameCycle_of_mem_transpositionInterval_one {σ β : Perm α}
    (hβ : β ∈ transpositionInterval 1 σ) (x : α) : σ.SameCycle x (β x) :=
  sameCycle_of_mem_transpositionInterval_one_aux (transpositionDist 1 β) rfl hβ x

end Finite

end TranspositionInterval

end PaperLib.Equiv.Perm
