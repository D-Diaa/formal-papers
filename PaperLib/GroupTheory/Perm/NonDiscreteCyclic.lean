/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Topology.Algebra.Group.Perm

import PaperLib.GroupTheory.Subgroup.TopologicalClosure
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Non-Discrete Cyclic Subgroups in Symmetric Groups of Discrete Spaces

This module characterizes non-discrete cyclic subgroups of symmetric groups on discrete spaces
and constructs canonical discrete and non-discrete permutation witnesses:

1. **Orbit characterization (`Equiv.Perm`)**: on a discrete space `α`, the cyclic subgroup
   `Subgroup.zpowers γ` of `Equiv.Perm α` is non-discrete in the pointwise-convergence topology if
   and only if every `Subgroup.zpowers γ`-orbit in `α` is finite and the orbit cardinalities are
   unbounded (`Equiv.Perm.not_discreteTopology_zpowers_iff`), and this property is invariant under
   conjugation along a bijection `α ≃ β` (`Equiv.Perm.discreteTopology_zpowers_permCongr_iff`).
2. **Diagonal products and disjoint sums (`Equiv.Perm`)**: if `ϕ : Equiv.Perm α` and
   `ψ : Equiv.Perm β` both generate non-discrete cyclic subgroups on discrete spaces `α` and `β`,
   then `(ϕ, ψ)` generates a non-discrete cyclic subgroup of `Equiv.Perm α × Equiv.Perm β`
   (`Equiv.Perm.not_discreteTopology_zpowers_prodMk`), and `Equiv.sumCongr ϕ ψ` generates a
   non-discrete cyclic subgroup of `Equiv.Perm (α ⊕ β)`
   (`Equiv.Perm.not_discreteTopology_zpowers_sumCongr`).
3. **Concrete witnesses (`Equiv.Perm`)**: the unit integer translation `Equiv.addRight (1 : ℤ)`
   generates a discrete cyclic subgroup of `Equiv.Perm ℤ`, whereas the increasing-block permutation
   `Equiv.Perm.increasingBlockPerm` on `Σ n : ℕ, Fin (n + 1)` and its transports
   `Equiv.Perm.natIncreasingBlockPerm` on `ℕ` and `Equiv.Perm.intIncreasingBlockPerm` on `ℤ`
   generate non-discrete cyclic subgroups.

## Main declarations

- `Equiv.Perm.finite_and_card_orbit_zpowers_le_of_pow_apply_eq`,
  `Equiv.Perm.pow_card_orbit_zpowers_apply`,
  `Equiv.Perm.not_discreteTopology_zpowers_iff`,
  `Equiv.Perm.discreteTopology_zpowers_permCongr_iff`,
  `Equiv.Perm.not_discreteTopology_zpowers_prodMk`,
  `Equiv.Perm.not_discreteTopology_zpowers_sumCongr`.
- `Equiv.Perm.discreteTopology_zpowers_addRight_one`,
  `Equiv.Perm.increasingBlockPerm`, `Equiv.Perm.increasingBlockPerm_def`,
  `Equiv.Perm.increasingBlockPerm_apply`, `Equiv.Perm.orbit_zpowers_increasingBlockPerm`,
  `Equiv.Perm.card_orbit_zpowers_increasingBlockPerm`,
  `Equiv.Perm.not_discreteTopology_zpowers_increasingBlockPerm`,
  `Equiv.Perm.sigmaFinSuccEquivNat`, `Equiv.Perm.sigmaFinSuccEquivInt`,
  `Equiv.Perm.natIncreasingBlockPerm`, `Equiv.Perm.natIncreasingBlockPerm_def`,
  `Equiv.Perm.intIncreasingBlockPerm`, `Equiv.Perm.intIncreasingBlockPerm_def`,
  `Equiv.Perm.not_discreteTopology_zpowers_natIncreasingBlockPerm`,
  `Equiv.Perm.not_discreteTopology_zpowers_intIncreasingBlockPerm`.
-/

public section

open Filter Topology

namespace Equiv.Perm

section NonDiscreteCyclicOrbits

private lemma zpow_apply_eq_of_apply_eq {α : Type*} (σ : Equiv.Perm α) {a : α} (ha : σ a = a) :
    ∀ k : ℤ, (σ ^ k) a = a := by
  intro k
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, mul_apply, ih, ha]
  | pred k ih =>
    have hainv : σ⁻¹ a = a := σ.injective (by simpa using ha.symm)
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, mul_apply, ih, hainv]

/-- If a positive power `γ ^ m` (`0 < m`) fixes `a : α`, then the `Subgroup.zpowers γ`-orbit of
`a` is finite and has cardinality at most `m`. -/
theorem finite_and_card_orbit_zpowers_le_of_pow_apply_eq {α : Type*} (γ : Equiv.Perm α) {a : α}
    {m : ℕ} (hm : 0 < m) (hfix : (γ ^ m) a = a) :
    (MulAction.orbit (Subgroup.zpowers γ) a).Finite ∧
      Nat.card (MulAction.orbit (Subgroup.zpowers γ) a) ≤ m := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hfixZ : (γ ^ (m : ℤ)) a = a := by simpa only [zpow_natCast] using hfix
  have hmod : ∀ k : ℤ, (γ ^ k) a = (γ ^ (k % (m : ℤ))) a := by
    intro k
    conv_lhs => rw [← Int.emod_add_mul_ediv k (m : ℤ)]
    rw [zpow_add, mul_apply, zpow_mul]
    rw [zpow_apply_eq_of_apply_eq (γ ^ (m : ℤ)) hfixZ (k / (m : ℤ))]
  let f : Fin m → MulAction.orbit (Subgroup.zpowers γ) a := fun i ↦
    ⟨(γ ^ (i.1 : ℤ)) a, ⟨⟨γ ^ (i.1 : ℤ), Subgroup.zpow_mem_zpowers γ i.1⟩, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨b, ⟨⟨g, hg⟩, rfl⟩⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    let r : ℕ := (k % (m : ℤ)).toNat
    have hr_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hmZ.ne'
    have hr_lt : r < m := by
      have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hmZ
      omega
    refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
    change (γ ^ (r : ℤ)) a = (γ ^ k) a
    rw [Int.toNat_of_nonneg hr_nonneg, ← hmod k]
  have _ : Finite ↥(MulAction.orbit (Subgroup.zpowers γ) a) := Finite.of_surjective f hsurj
  refine ⟨_root_.Set.toFinite _, ?_⟩
  calc
    Nat.card (MulAction.orbit (Subgroup.zpowers γ) a) ≤ Nat.card (Fin m) :=
      Nat.card_le_card_of_surjective f hsurj
    _ = m := Nat.card_fin m

/-- If the `Subgroup.zpowers γ`-orbit of `a : α` is finite of cardinality `d`, then `(γ ^ d) a = a`.
-/
theorem pow_card_orbit_zpowers_apply {α : Type*} (γ : Equiv.Perm α) {a : α}
    (hfin : (MulAction.orbit (Subgroup.zpowers γ) a).Finite) :
    (γ ^ Nat.card (MulAction.orbit (Subgroup.zpowers γ) a)) a = a := by
  let G₀ := Subgroup.zpowers γ
  let S : Subgroup G₀ := MulAction.stabilizer G₀ a
  have hnorm : S.Normal := ⟨fun x hx y ↦ by
    have hyx : y * x = x * y := by
      obtain ⟨kx, hkx⟩ := Subgroup.mem_zpowers_iff.mp x.2
      obtain ⟨ky, hky⟩ := Subgroup.mem_zpowers_iff.mp y.2
      exact Subtype.ext (by simp [← hkx, ← hky, ← zpow_add, add_comm])
    rwa [hyx, mul_inv_cancel_right]⟩
  let g₀ : G₀ := ⟨γ, Subgroup.mem_zpowers γ⟩
  have hpow : g₀ ^ S.index ∈ S := S.pow_index_mem g₀
  have hidx : S.index = Nat.card (MulAction.orbit G₀ a) :=
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G₀ a).symm
  have _ : Finite ↥(MulAction.orbit G₀ a) := hfin.to_subtype
  rw [hidx] at hpow
  exact hpow

/-- **Orbit characterization of non-discrete cyclic permutation subgroups**: on a discrete space
`α`, the cyclic subgroup `Subgroup.zpowers γ` of `Equiv.Perm α` is non-discrete if and only if
every `Subgroup.zpowers γ`-orbit in `α` is finite and the orbit cardinalities are unbounded. -/
theorem not_discreteTopology_zpowers_iff {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (γ : Equiv.Perm α) :
    ¬ DiscreteTopology ↥(Subgroup.zpowers γ) ↔
      (∀ a : α, (MulAction.orbit (Subgroup.zpowers γ) a).Finite) ∧
        ∀ m : ℕ, ∃ a : α, m < Nat.card (MulAction.orbit (Subgroup.zpowers γ) a) := by
  constructor
  · intro hnd
    have hnd' := (Subgroup.not_discreteTopology_iff (Subgroup.zpowers γ)).mp hnd
    have horb_fin : ∀ a : α, (MulAction.orbit (Subgroup.zpowers γ) a).Finite := by
      intro a
      have hopen :
          IsOpen (fixingSubgroup (Equiv.Perm α) ({a} : _root_.Set α) : _root_.Set (Equiv.Perm α)) :=
        isOpen_fixingSubgroup (_root_.Set.finite_singleton a)
      obtain ⟨g, hg_mem, hg_fix, hg_ne⟩ := hnd' _ (hopen.mem_nhds (one_mem _))
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
      have hk0 : k ≠ 0 := by rintro rfl; exact hg_ne (zpow_zero γ)
      have hga : (γ ^ k) a = a :=
        (mem_fixingSubgroup_iff _).mp hg_fix a (_root_.Set.mem_singleton a)
      have hn_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      have hna : (γ ^ k.natAbs) a = a := by
        rcases Int.natAbs_eq k with hk | hk
        · have hcast : (γ ^ (k.natAbs : ℤ)) a = a := by rw [← hk]; exact hga
          simpa only [zpow_natCast] using hcast
        · have hneg : (γ ^ (-(k.natAbs : ℤ))) a = a := by rw [← hk]; exact hga
          have hinv := zpow_apply_eq_of_apply_eq (γ ^ (-(k.natAbs : ℤ))) hneg (-1)
          rw [← zpow_mul, neg_mul_neg, mul_one] at hinv
          simpa only [zpow_natCast] using hinv
      exact (finite_and_card_orbit_zpowers_le_of_pow_apply_eq γ hn_pos hna).1
    refine ⟨horb_fin, ?_⟩
    by_contra! hbdd
    obtain ⟨M, hM⟩ := hbdd
    let N : ℕ := M.factorial
    have hN_pos : 0 < N := Nat.factorial_pos M
    have hγN : γ ^ N = 1 := by
      ext a
      have hfin_a := horb_fin a
      have _ : Finite ↥(MulAction.orbit (Subgroup.zpowers γ) a) := hfin_a.to_subtype
      have _ : Nonempty ↥(MulAction.orbit (Subgroup.zpowers γ) a) :=
        ⟨⟨a, MulAction.mem_orbit_self a⟩⟩
      let d := Nat.card (MulAction.orbit (Subgroup.zpowers γ) a)
      obtain ⟨q, hq⟩ := Nat.dvd_factorial Nat.card_pos (hM a)
      have hd_fix : (γ ^ d) a = a := pow_card_orbit_zpowers_apply γ hfin_a
      change (γ ^ N) a = a
      have hNq : N = d * q := hq
      rw [hNq, pow_mul]
      exact zpow_apply_eq_of_apply_eq (γ ^ d) hd_fix (q : ℤ)
    have hfin_zpow : Finite ↥(Subgroup.zpowers γ) := by
      have hN_int : γ ^ (N : ℤ) = 1 := by simpa only [zpow_natCast] using hγN
      let f : Fin N → Subgroup.zpowers γ := fun i ↦ ⟨γ ^ (i.1 : ℤ), Subgroup.zpow_mem_zpowers γ _⟩
      refine Finite.of_surjective f ?_
      rintro ⟨g, hg⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hN_posZ : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN_pos
      let r : ℕ := (k % (N : ℤ)).toNat
      have hr_lt : r < N := by
        have := Int.emod_lt_of_pos k hN_posZ
        have := Int.emod_nonneg k hN_posZ.ne'
        omega
      refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
      change γ ^ (r : ℤ) = γ ^ k
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k hN_posZ.ne')]
      conv_rhs =>
        rw [← Int.emod_add_mul_ediv k (N : ℤ), zpow_add, zpow_mul, hN_int, one_zpow, mul_one]
    exact hnd Finite.instDiscreteTopology
  · rintro ⟨horb_fin, hunb⟩
    classical
    rw [Subgroup.not_discreteTopology_iff]
    intro U hU
    rcases hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hU with ⟨s, hs_fin, hsU⟩
    let F : Finset α := hs_fin.toFinset
    let c : α → ℕ := fun a ↦ Nat.card (MulAction.orbit (Subgroup.zpowers γ) a)
    let m : ℕ := ∏ a ∈ F, c a
    have hcard_pos : ∀ a : α, 0 < c a := by
      intro a
      have _ : Finite ↥(MulAction.orbit (Subgroup.zpowers γ) a) := (horb_fin a).to_subtype
      have _ : Nonempty ↥(MulAction.orbit (Subgroup.zpowers γ) a) :=
        ⟨⟨a, MulAction.mem_orbit_self a⟩⟩
      exact Nat.card_pos
    have hm_pos : 0 < m := Finset.prod_pos fun a _ ↦ hcard_pos a
    have hm_fix : γ ^ m ∈ fixingSubgroup (Equiv.Perm α) s := by
      rw [mem_fixingSubgroup_iff]
      intro a ha
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem c (hs_fin.mem_toFinset.mpr ha)
      have hd_fix := pow_card_orbit_zpowers_apply γ (horb_fin a)
      change (γ ^ m) a = a
      have hm_eq : m = c a * q := hq
      rw [hm_eq, pow_mul]
      exact zpow_apply_eq_of_apply_eq _ hd_fix (q : ℤ)
    obtain ⟨b, hb⟩ := hunb m
    have hne : γ ^ m ≠ 1 := by
      intro h1
      have hbfix : (γ ^ m) b = b := by rw [h1, one_apply]
      have hle := (finite_and_card_orbit_zpowers_le_of_pow_apply_eq γ hm_pos hbfix).2
      omega
    exact ⟨γ ^ m, Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) m, hsU hm_fix, hne⟩

private lemma orbit_zpowers_eq_image {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (ι : α → β) (hι : ∀ (k : ℤ) (a : α), (τ ^ k) (ι a) = ι ((σ ^ k) a)) (a : α) :
    MulAction.orbit (Subgroup.zpowers τ) (ι a) = ι '' MulAction.orbit (Subgroup.zpowers σ) a := by
  ext b; constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨(σ ^ k) a, ⟨⟨σ ^ k, Subgroup.zpow_mem_zpowers σ k⟩, rfl⟩, (hι k a).symm⟩
  · rintro ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨⟨τ ^ k, Subgroup.zpow_mem_zpowers τ k⟩, hι k a⟩

/-- Conjugating a permutation along a bijection `e : α ≃ β` between discrete spaces preserves
discreteness of the generated cyclic subgroup. -/
theorem discreteTopology_zpowers_permCongr_iff {α β : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β]
    (e : α ≃ β) (γ : Equiv.Perm α) :
    DiscreteTopology ↥(Subgroup.zpowers (e.permCongr γ)) ↔
      DiscreteTopology ↥(Subgroup.zpowers γ) := by
  rw [← not_iff_not, not_discreteTopology_zpowers_iff, not_discreteTopology_zpowers_iff]
  have horb_img : ∀ a : α,
      MulAction.orbit (Subgroup.zpowers (e.permCongr γ)) (e a) =
        e '' MulAction.orbit (Subgroup.zpowers γ) a :=
    orbit_zpowers_eq_image γ (e.permCongr γ) e fun k a ↦ by
      have hz : (e.permCongr γ) ^ k = e.permCongr (γ ^ k) := (map_zpow e.permCongrHom γ k).symm
      rw [hz]; simp
  have hcard : ∀ a : α,
      Nat.card (MulAction.orbit (Subgroup.zpowers (e.permCongr γ)) (e a)) =
        Nat.card (MulAction.orbit (Subgroup.zpowers γ) a) := fun a ↦ by
    rw [horb_img a]; exact Nat.card_image_of_injective e.injective _
  refine and_congr ⟨fun h a ↦ ?_, fun h b ↦ ?_⟩ ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · exact (e.image_eq_preimage_symm _ ▸ (horb_img a ▸ h (e a))).of_preimage e.symm.surjective
  · obtain ⟨a, rfl⟩ := e.surjective b; rw [horb_img a]; exact (h a).image e
  · obtain ⟨b, hb⟩ := h m; obtain ⟨a, rfl⟩ := e.surjective b; exact ⟨a, by rwa [hcard a] at hb⟩
  · obtain ⟨a, ha⟩ := h m; exact ⟨e a, by rwa [hcard a]⟩

/-- **Non-discreteness of diagonal cyclic subgroups in product symmetric groups**: if `ϕ` on `α`
and `ψ` on `β` generate non-discrete cyclic subgroups of `Equiv.Perm α` and `Equiv.Perm β`
(for discrete `α` and `β`), then `(ϕ, ψ)` generates a non-discrete cyclic subgroup of
`Equiv.Perm α × Equiv.Perm β`. -/
theorem not_discreteTopology_zpowers_prodMk {α β : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β]
    {ϕ : Equiv.Perm α} {ψ : Equiv.Perm β}
    (hϕ : ¬ DiscreteTopology ↥(Subgroup.zpowers ϕ))
    (hψ : ¬ DiscreteTopology ↥(Subgroup.zpowers ψ)) :
    ¬ DiscreteTopology ↥(Subgroup.zpowers (ϕ, ψ)) := by
  classical
  obtain ⟨hϕ_fin, hϕ_unb⟩ := (not_discreteTopology_zpowers_iff ϕ).mp hϕ
  obtain ⟨hψ_fin, -⟩ := (not_discreteTopology_zpowers_iff ψ).mp hψ
  rw [Subgroup.not_discreteTopology_iff]
  intro W hW
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  rcases hW with ⟨U, hU, V, hV, hUV⟩
  rcases hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hU with ⟨s, hs_fin, hsU⟩
  rcases hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hV with ⟨t, ht_fin, htV⟩
  let cϕ : α → ℕ := fun a ↦ Nat.card (MulAction.orbit (Subgroup.zpowers ϕ) a)
  let cψ : β → ℕ := fun b ↦ Nat.card (MulAction.orbit (Subgroup.zpowers ψ) b)
  let m₁ : ℕ := ∏ a ∈ hs_fin.toFinset, cϕ a
  let m₂ : ℕ := ∏ b ∈ ht_fin.toFinset, cψ b
  let m : ℕ := m₁ * m₂
  have hm₁_pos : 0 < m₁ := Finset.prod_pos fun a _ ↦ by
    have _ : Finite ↥(MulAction.orbit (Subgroup.zpowers ϕ) a) := (hϕ_fin a).to_subtype
    have _ : Nonempty ↥(MulAction.orbit (Subgroup.zpowers ϕ) a) :=
      ⟨⟨a, MulAction.mem_orbit_self a⟩⟩
    exact Nat.card_pos
  have hm₂_pos : 0 < m₂ := Finset.prod_pos fun b _ ↦ by
    have _ : Finite ↥(MulAction.orbit (Subgroup.zpowers ψ) b) := (hψ_fin b).to_subtype
    have _ : Nonempty ↥(MulAction.orbit (Subgroup.zpowers ψ) b) :=
      ⟨⟨b, MulAction.mem_orbit_self b⟩⟩
    exact Nat.card_pos
  have hm_pos : 0 < m := Nat.mul_pos hm₁_pos hm₂_pos
  have hϕ_fix : ϕ ^ m ∈ fixingSubgroup (Equiv.Perm α) s := by
    rw [mem_fixingSubgroup_iff]
    intro a ha
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem cϕ (hs_fin.mem_toFinset.mpr ha)
    have hd_fix := pow_card_orbit_zpowers_apply ϕ (hϕ_fin a)
    change (ϕ ^ m) a = a
    have hm₁_eq : m₁ = cϕ a * q := hq
    have hm_eq : m = cϕ a * (q * m₂) := by change m₁ * m₂ = _; rw [hm₁_eq, mul_assoc]
    rw [hm_eq, pow_mul]
    exact zpow_apply_eq_of_apply_eq _ hd_fix ((q * m₂ : ℕ) : ℤ)
  have hψ_fix : ψ ^ m ∈ fixingSubgroup (Equiv.Perm β) t := by
    rw [mem_fixingSubgroup_iff]
    intro b hb
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem cψ (ht_fin.mem_toFinset.mpr hb)
    have hd_fix := pow_card_orbit_zpowers_apply ψ (hψ_fin b)
    change (ψ ^ m) b = b
    have hm₂_eq : m₂ = cψ b * q := hq
    have hm_eq : m = cψ b * (m₁ * q) := by change m₁ * m₂ = _; rw [hm₂_eq]; ring
    rw [hm_eq, pow_mul]
    exact zpow_apply_eq_of_apply_eq _ hd_fix ((m₁ * q : ℕ) : ℤ)
  obtain ⟨a₀, ha₀⟩ := hϕ_unb m
  have hne : (ϕ, ψ) ^ m ≠ 1 := by
    intro h1
    have h1_fst : ϕ ^ m = 1 := congrArg Prod.fst h1
    have hfix₀ : (ϕ ^ m) a₀ = a₀ := by rw [h1_fst, one_apply]
    have hle := (finite_and_card_orbit_zpowers_le_of_pow_apply_eq ϕ hm_pos hfix₀).2
    omega
  exact ⟨(ϕ, ψ) ^ m, Subgroup.pow_mem _ (Subgroup.mem_zpowers (ϕ, ψ)) m,
    hUV ⟨hsU hϕ_fix, htV hψ_fix⟩, hne⟩

/-- Disjoint-sum counterpart of `Equiv.Perm.not_discreteTopology_zpowers_prodMk`: if `ϕ` on `α`
and `ψ` on `β` generate non-discrete cyclic subgroups, then
`Equiv.sumCongr ϕ ψ : Equiv.Perm (α ⊕ β)` also generates a non-discrete cyclic subgroup. -/
theorem not_discreteTopology_zpowers_sumCongr {α β : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β]
    {ϕ : Equiv.Perm α} {ψ : Equiv.Perm β}
    (hϕ : ¬ DiscreteTopology ↥(Subgroup.zpowers ϕ))
    (hψ : ¬ DiscreteTopology ↥(Subgroup.zpowers ψ)) :
    ¬ DiscreteTopology ↥(Subgroup.zpowers (Equiv.sumCongr ϕ ψ)) := by
  obtain ⟨hϕ_fin, hϕ_unb⟩ := (not_discreteTopology_zpowers_iff ϕ).mp hϕ
  obtain ⟨hψ_fin, -⟩ := (not_discreteTopology_zpowers_iff ψ).mp hψ
  rw [not_discreteTopology_zpowers_iff]
  let sumHom : Equiv.Perm α × Equiv.Perm β →* Equiv.Perm (α ⊕ β) :=
    { toFun := fun p ↦ Equiv.sumCongr p.1 p.2
      map_one' := by ext x; cases x <;> rfl
      map_mul' := fun p q ↦ by ext x; cases x <;> rfl }
  have hsum_zpow : ∀ k : ℤ, (Equiv.sumCongr ϕ ψ) ^ k = Equiv.sumCongr (ϕ ^ k) (ψ ^ k) :=
    fun k ↦ (map_zpow sumHom (ϕ, ψ) k).symm
  have horb_inl : ∀ a : α,
      MulAction.orbit (Subgroup.zpowers (Equiv.sumCongr ϕ ψ)) (Sum.inl a : α ⊕ β) =
        Sum.inl '' MulAction.orbit (Subgroup.zpowers ϕ) a :=
    orbit_zpowers_eq_image ϕ (Equiv.sumCongr ϕ ψ) Sum.inl fun k a ↦ by rw [hsum_zpow k]; rfl
  have horb_inr : ∀ b : β,
      MulAction.orbit (Subgroup.zpowers (Equiv.sumCongr ϕ ψ)) (Sum.inr b : α ⊕ β) =
        Sum.inr '' MulAction.orbit (Subgroup.zpowers ψ) b :=
    orbit_zpowers_eq_image ψ (Equiv.sumCongr ϕ ψ) Sum.inr fun k b ↦ by rw [hsum_zpow k]; rfl
  refine ⟨fun x ↦ ?_, fun m ↦ ?_⟩
  · cases x with
    | inl a => rw [horb_inl a]; exact (hϕ_fin a).image Sum.inl
    | inr b => rw [horb_inr b]; exact (hψ_fin b).image Sum.inr
  · obtain ⟨a, ha⟩ := hϕ_unb m
    have hcard_a :
        Nat.card (MulAction.orbit (Subgroup.zpowers (Equiv.sumCongr ϕ ψ)) (Sum.inl a : α ⊕ β)) =
          Nat.card (MulAction.orbit (Subgroup.zpowers ϕ) a) := by
      rw [horb_inl a]; exact Nat.card_image_of_injective Sum.inl_injective _
    exact ⟨(Sum.inl a : α ⊕ β), by rwa [hcard_a]⟩

end NonDiscreteCyclicOrbits

section ConcreteWitnesses

/-- The cyclic subgroup generated by the unit integer shift `Equiv.addRight (1 : ℤ)` is discrete
in `Equiv.Perm ℤ`, because its orbit of `0` is all of `ℤ` (infinite). -/
theorem discreteTopology_zpowers_addRight_one :
    DiscreteTopology ↥(Subgroup.zpowers (Equiv.addRight (1 : ℤ))) := by
  by_contra hnd
  obtain ⟨horb_fin, -⟩ := (not_discreteTopology_zpowers_iff (Equiv.addRight (1 : ℤ))).mp hnd
  have hinv_one : (Equiv.addRight (1 : ℤ))⁻¹ = Equiv.addRight (-1 : ℤ) := by
    ext x
    apply (Equiv.addRight (1 : ℤ)).injective
    have lhs_eq : (Equiv.addRight (1 : ℤ)) ((Equiv.addRight (1 : ℤ))⁻¹ x) = x :=
      (Equiv.addRight (1 : ℤ)).apply_symm_apply x
    rw [lhs_eq]
    change x = (x + -1) + 1
    omega
  have hzpow : ∀ k : ℤ, ((Equiv.addRight (1 : ℤ)) ^ k) 0 = k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, mul_apply, ih]
      change (k : ℤ) + 1 = 1 + k
      omega
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, mul_apply, ih, hinv_one]
      change -(k : ℤ) + -1 = -1 + -k
      omega
  have huniv :
      MulAction.orbit (Subgroup.zpowers (Equiv.addRight (1 : ℤ))) (0 : ℤ) = _root_.Set.univ := by
    ext z
    simp only [_root_.Set.mem_univ, iff_true, MulAction.mem_orbit_iff, Subtype.exists]
    exact ⟨(Equiv.addRight (1 : ℤ)) ^ z, Subgroup.zpow_mem_zpowers _ z, hzpow z⟩
  have hfin_univ : (_root_.Set.univ : _root_.Set ℤ).Finite := huniv ▸ horb_fin 0
  exact _root_.Set.infinite_univ hfin_univ

/-- The canonical permutation of `Σ n : ℕ, Fin (n + 1)` that rotates each finite block
`Fin (n + 1)` cyclically by one step (`⟨n, k⟩ ↦ ⟨n, finRotate (n + 1) k⟩`). -/
@[expose] def increasingBlockPerm : Equiv.Perm (Σ n : ℕ, Fin (n + 1)) :=
  Equiv.sigmaCongrRight fun n ↦ finRotate (n + 1)

/-- Definitional formula for `Equiv.Perm.increasingBlockPerm`. -/
theorem increasingBlockPerm_def :
    increasingBlockPerm = Equiv.sigmaCongrRight fun n ↦ finRotate (n + 1) :=
  rfl

/-- Pointwise evaluation of `Equiv.Perm.increasingBlockPerm` on `⟨n, k⟩`. -/
@[simp, grind =]
theorem increasingBlockPerm_apply (n : ℕ) (k : Fin (n + 1)) :
    increasingBlockPerm ⟨n, k⟩ = ⟨n, finRotate (n + 1) k⟩ :=
  rfl

private lemma increasingBlockPerm_zpow_apply (z : ℤ) (n : ℕ) (k : Fin (n + 1)) :
    (increasingBlockPerm ^ z) ⟨n, k⟩ = ⟨n, (finRotate (n + 1) ^ z) k⟩ := by
  let blockHom : (∀ m : ℕ, Equiv.Perm (Fin (m + 1))) →* Equiv.Perm (Σ m : ℕ, Fin (m + 1)) :=
    { toFun := Equiv.sigmaCongrRight
      map_one' := by ext ⟨m, j⟩ <;> rfl
      map_mul' := fun f g ↦ by ext ⟨m, j⟩ <;> rfl }
  have hz := (map_zpow blockHom (fun m ↦ finRotate (m + 1)) z).symm
  exact DFunLike.congr_fun hz ⟨n, k⟩

private lemma finRotate_pow_zero (n : ℕ) (m : ℕ) :
    (finRotate (n + 1) ^ m) 0 = ⟨m % (n + 1), Nat.mod_lt m (Nat.succ_pos n)⟩ := by
  induction m with
  | zero =>
    ext
    simp
  | succ m ih =>
    rw [pow_succ', mul_apply, ih, finRotate_apply]
    ext
    simp [Fin.val_add, Nat.add_mod]

/-- The `Subgroup.zpowers increasingBlockPerm`-orbit of `⟨n, k⟩` is the entire `n`-th block
`_root_.Set.range (Sigma.mk n)`. -/
@[simp]
theorem orbit_zpowers_increasingBlockPerm (n : ℕ) (k : Fin (n + 1)) :
    MulAction.orbit (Subgroup.zpowers increasingBlockPerm)
      (⟨n, k⟩ : Σ m : ℕ, Fin (m + 1)) = _root_.Set.range (Sigma.mk n) := by
  ext ⟨m, j⟩; constructor
  · rintro ⟨⟨g, hg⟩, heq⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change (increasingBlockPerm ^ z) ⟨n, k⟩ = ⟨m, j⟩ at heq
    rw [increasingBlockPerm_zpow_apply] at heq
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp heq
    exact ⟨j, rfl⟩
  · rintro ⟨j', hEq⟩
    obtain ⟨rfl, heq_j⟩ := Sigma.mk.inj_iff.mp hEq
    cases heq_j
    let z : ℤ := (j'.1 : ℤ) - (k.1 : ℤ)
    refine ⟨⟨increasingBlockPerm ^ z, Subgroup.zpow_mem_zpowers _ z⟩, ?_⟩
    change (increasingBlockPerm ^ z) ⟨n, k⟩ = ⟨n, j'⟩
    rw [increasingBlockPerm_zpow_apply]
    congr 1
    have hk : (finRotate (n + 1) ^ (k.1 : ℤ)) 0 = k := by
      rw [zpow_natCast, finRotate_pow_zero]; ext; exact Nat.mod_eq_of_lt k.2
    have hj : (finRotate (n + 1) ^ (j'.1 : ℤ)) 0 = j' := by
      rw [zpow_natCast, finRotate_pow_zero]; ext; exact Nat.mod_eq_of_lt j'.2
    calc
      (finRotate (n + 1) ^ z) k
          = (finRotate (n + 1) ^ z) ((finRotate (n + 1) ^ (k.1 : ℤ)) 0) := by rw [hk]
      _ = (finRotate (n + 1) ^ (z + (k.1 : ℤ))) 0 := by rw [← mul_apply, ← zpow_add]
      _ = (finRotate (n + 1) ^ (j'.1 : ℤ)) 0 := by rw [sub_add_cancel]
      _ = j' := hj

/-- The `Subgroup.zpowers increasingBlockPerm`-orbit of `⟨n, k⟩` has cardinality `n + 1`. -/
theorem card_orbit_zpowers_increasingBlockPerm (n : ℕ) (k : Fin (n + 1)) :
    Nat.card (MulAction.orbit (Subgroup.zpowers increasingBlockPerm)
      (⟨n, k⟩ : Σ m : ℕ, Fin (m + 1))) = n + 1 := by
  rw [orbit_zpowers_increasingBlockPerm, Nat.card_range_of_injective sigma_mk_injective,
    Nat.card_fin]

/-- `Equiv.Perm.increasingBlockPerm` generates a non-discrete cyclic subgroup of
`Equiv.Perm (Σ n : ℕ, Fin (n + 1))`. -/
theorem not_discreteTopology_zpowers_increasingBlockPerm :
    ¬ DiscreteTopology ↥(Subgroup.zpowers increasingBlockPerm) := by
  rw [not_discreteTopology_zpowers_iff]
  refine ⟨fun ⟨n, k⟩ ↦ ?_, fun m ↦ ⟨⟨m, 0⟩, ?_⟩⟩
  · rw [orbit_zpowers_increasingBlockPerm]; exact _root_.Set.finite_range (Sigma.mk n)
  · rw [card_orbit_zpowers_increasingBlockPerm]; omega

/-- Explicit bijection `(Σ n : ℕ, Fin (n + 1)) ≃ ℕ` constructed via `Denumerable`. -/
@[expose] def sigmaFinSuccEquivNat : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ :=
  let _ : Infinite (Σ n : ℕ, Fin (n + 1)) :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨n, 0⟩ : Σ m : ℕ, Fin (m + 1))) fun _ _ h ↦
      (Sigma.mk.inj_iff.mp h).1
  let _ : Denumerable (Σ n : ℕ, Fin (n + 1)) :=
    Denumerable.ofEncodableOfInfinite (Σ n : ℕ, Fin (n + 1))
  Denumerable.eqv (Σ n : ℕ, Fin (n + 1))

/-- Explicit bijection `(Σ n : ℕ, Fin (n + 1)) ≃ ℤ` obtained by composing
`Equiv.Perm.sigmaFinSuccEquivNat` with `(Denumerable.eqv ℤ).symm`. -/
@[expose] def sigmaFinSuccEquivInt : (Σ n : ℕ, Fin (n + 1)) ≃ ℤ :=
  sigmaFinSuccEquivNat.trans (Denumerable.eqv ℤ).symm

/-- Transport of `Equiv.Perm.increasingBlockPerm` to `Equiv.Perm ℕ`. -/
@[expose] def natIncreasingBlockPerm : Equiv.Perm ℕ :=
  sigmaFinSuccEquivNat.permCongr increasingBlockPerm

/-- Definitional formula for `Equiv.Perm.natIncreasingBlockPerm`. -/
theorem natIncreasingBlockPerm_def :
    natIncreasingBlockPerm = sigmaFinSuccEquivNat.permCongr increasingBlockPerm := rfl

/-- Transport of `Equiv.Perm.increasingBlockPerm` to `Equiv.Perm ℤ`. -/
@[expose] def intIncreasingBlockPerm : Equiv.Perm ℤ :=
  sigmaFinSuccEquivInt.permCongr increasingBlockPerm

/-- Definitional formula for `Equiv.Perm.intIncreasingBlockPerm`. -/
theorem intIncreasingBlockPerm_def :
    intIncreasingBlockPerm = sigmaFinSuccEquivInt.permCongr increasingBlockPerm := rfl

/-- `Equiv.Perm.natIncreasingBlockPerm` generates a non-discrete cyclic subgroup of
`Equiv.Perm ℕ`. -/
theorem not_discreteTopology_zpowers_natIncreasingBlockPerm :
    ¬ DiscreteTopology ↥(Subgroup.zpowers natIncreasingBlockPerm) :=
  (discreteTopology_zpowers_permCongr_iff _ _).not.mpr
    not_discreteTopology_zpowers_increasingBlockPerm

/-- `Equiv.Perm.intIncreasingBlockPerm` generates a non-discrete cyclic subgroup of
`Equiv.Perm ℤ`. -/
theorem not_discreteTopology_zpowers_intIncreasingBlockPerm :
    ¬ DiscreteTopology ↥(Subgroup.zpowers intIncreasingBlockPerm) :=
  (discreteTopology_zpowers_permCongr_iff _ _).not.mpr
    not_discreteTopology_zpowers_increasingBlockPerm

end ConcreteWitnesses

end Equiv.Perm
