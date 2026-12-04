/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic

/-!
# Fiberwise Supremum Aggregation of Logarithmic Prime-Depth Sums

Given two finite families of arithmetic eigenpackets of cardinalities `N₁` and `N₂` bounded by a
common dimension bound `B_dim`, where each index `r` carries a natural-number weight `wᵢ r`, a
finite prime support `sᵢ r : Finset Nat.Primes`, and a prime-indexed congruence-depth profile
`dᵢ r : Nat.Primes → ℕ`, this module constructs the combined fiberwise prime support
`aggPrimeSupport` and congruence-depth supremum `aggDepthSup` at each weight `j` and establishes:

* fiberwise support membership, pointwise supremum domination, and vanishing outside the support
  (`aggPrimeSupport_mem_and_le_aggDepthSup`);
* the necessary and sufficient pigeonhole attainment characterization equating membership in
  `aggPrimeSupport` with existence of a supporting index attaining `aggDepthSup`
  (`mem_aggPrimeSupport_iff_exists_attaining`);
* a sharp fiber-multiplicity domination inequality bounding weighted logarithmic prime-depth sums
  by the fiber cardinalities `# {r | wᵢ r = j}` (`sum_weighted_log_le_sum_fiber_card_mul`);
* uniform `(B_dim : ℝ)` domination across odd weights in `Ico 1 r_hc` and primes coprime to
  `2 * N_lvl`, together with fiberwise attainment;
* closed evaluation at the primes `3` and `5` (`aggSupport_and_depth_three_five_eval`),
  optimality of the `(B_dim : ℝ)` factor on constant-weight families
  (`sum_const_odd_weight_eq_dim_mul`), and necessity of the unramified prime filter
  (`sum_unfiltered_pos_of_dvd_two_mul_level`).
-/

public section

open Finset Complex
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EigenpacketSupAgg

/-- Combined prime support at weight `j` across two finite index families `(w₁, s₁)` and
`(w₂, s₂)`, formed as the union of the fiberwise finite unions over `{r | w₁ r = j}` and
`{r | w₂ r = j}`. -/
@[expose] def aggPrimeSupport {N₁ N₂ : ℕ}
    (w₁ : Fin N₁ → ℕ) (s₁ : Fin N₁ → Finset Nat.Primes)
    (w₂ : Fin N₂ → ℕ) (s₂ : Fin N₂ → Finset Nat.Primes) (j : ℕ) :
    Finset Nat.Primes :=
  ((Finset.univ.filter (fun r : Fin N₁ ↦ w₁ r = j)).biUnion s₁) ∪
    ((Finset.univ.filter (fun r : Fin N₂ ↦ w₂ r = j)).biUnion s₂)

/-- Combined congruence-depth supremum at weight `j` and prime `ℓ` across two finite index
families `(w₁, s₁, d₁)` and `(w₂, s₂, d₂)`, defined as the maximum of the fiberwise suprema over
supporting indices `{r | w₁ r = j ∧ ℓ ∈ s₁ r}` and `{r | w₂ r = j ∧ ℓ ∈ s₂ r}`. -/
@[expose] def aggDepthSup {N₁ N₂ : ℕ}
    (w₁ : Fin N₁ → ℕ) (s₁ : Fin N₁ → Finset Nat.Primes) (d₁ : Fin N₁ → Nat.Primes → ℕ)
    (w₂ : Fin N₂ → ℕ) (s₂ : Fin N₂ → Finset Nat.Primes) (d₂ : Fin N₂ → Nat.Primes → ℕ)
    (j : ℕ) (ℓ : Nat.Primes) : ℕ :=
  max
    ((Finset.univ.filter (fun r : Fin N₁ ↦ w₁ r = j ∧ ℓ ∈ s₁ r)).sup (fun r ↦ d₁ r ℓ))
    ((Finset.univ.filter (fun r : Fin N₂ ↦ w₂ r = j ∧ ℓ ∈ s₂ r)).sup (fun r ↦ d₂ r ℓ))

private theorem finset_exists_mem_eq_sup_nat {α : Type*} {s : Finset α}
    (hs : s.Nonempty) (f : α → ℕ) :
    ∃ x ∈ s, s.sup f = f x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, Finset.sup_singleton⟩
  | cons a t hat _ht ih =>
    rw [Finset.sup_cons]
    obtain ⟨b, hb, hsup⟩ := ih
    rw [hsup]
    rcases le_total (f a) (f b) with hab | hba
    · exact ⟨b, Finset.mem_cons_of_mem hb, sup_eq_right.mpr hab⟩
    · exact ⟨a, Finset.mem_cons_self a t, sup_eq_left.mpr hba⟩

private theorem prime_log_nonneg (ℓ : Nat.Primes) :
    0 ≤ Real.log (ℓ.1 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (ℓ.1 : ℝ) := by
    exact_mod_cast ℓ.2.one_le
  exact Real.log_nonneg h1

private theorem prime_log_mul_nat_nonneg (ℓ : Nat.Primes) (m : ℕ) :
    0 ≤ Real.log (ℓ.1 : ℝ) * (m : ℝ) :=
  mul_nonneg (prime_log_nonneg ℓ) (Nat.cast_nonneg m)

private theorem sum_ite_mem_eq_sum_fiber {N : ℕ} (J : Finset ℕ) (w : Fin N → ℕ)
    (g : Fin N → ℝ) :
    (∑ r : Fin N, if w r ∈ J then g r else 0) =
      ∑ j ∈ J, ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ w r = j), g r := by
  rw [← Finset.sum_filter]
  have hmaps : ∀ r ∈ Finset.univ.filter (fun r : Fin N ↦ w r ∈ J), w r ∈ J := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl ?_
  intro j hj
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hj, h⟩⟩

private theorem sum_fiber_card_le_dim {N B_dim : ℕ} (hN : N ≤ B_dim)
    (J : Finset ℕ) (w : Fin N → ℕ) :
    (∑ j ∈ J, ((Finset.univ.filter (fun r : Fin N ↦ w r = j)).card : ℝ)) ≤ (B_dim : ℝ) := by
  have hident := sum_ite_mem_eq_sum_fiber J w (fun _ ↦ (1 : ℝ))
  have hsum_eq :
      (∑ j ∈ J, ((Finset.univ.filter (fun r : Fin N ↦ w r = j)).card : ℝ)) =
        ∑ r : Fin N, if w r ∈ J then (1 : ℝ) else 0 := by
    rw [hident]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    simp
  rw [hsum_eq]
  have hle_N : (∑ r : Fin N, if w r ∈ J then (1 : ℝ) else 0) ≤ (N : ℝ) := by
    calc
      (∑ r : Fin N, if w r ∈ J then (1 : ℝ) else 0) ≤ ∑ _r : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro r _hr
        split_ifs
        · exact le_rfl
        · exact zero_le_one
      _ = (N : ℝ) := by simp
  have hN_real : (N : ℝ) ≤ (B_dim : ℝ) := by
    exact_mod_cast hN
  exact hle_N.trans hN_real

private theorem single_family_fiber_card_dom {N N_lvl : ℕ} (J : Finset ℕ)
    (w : Fin N → ℕ) (s : Fin N → Finset Nat.Primes) (d : Fin N → Nat.Primes → ℕ)
    (aggS : ℕ → Finset Nat.Primes) (aggD : ℕ → Nat.Primes → ℕ)
    (hsub : ∀ r : Fin N, s r ⊆ aggS (w r))
    (hle : ∀ (r : Fin N) (ℓ : Nat.Primes), ℓ ∈ s r → d r ℓ ≤ aggD (w r) ℓ) :
    (∑ r : Fin N,
        if w r ∈ J then
          ∑ ℓ ∈ (s r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (d r ℓ : ℝ)
        else 0) ≤
      ∑ j ∈ J,
        ((Finset.univ.filter (fun r : Fin N ↦ w r = j)).card : ℝ) *
          ∑ ℓ ∈ (aggS j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggD j ℓ : ℝ) := by
  rw [sum_ite_mem_eq_sum_fiber]
  refine Finset.sum_le_sum ?_
  intro j _hj
  have hterm :
      ∀ r ∈ Finset.univ.filter (fun r : Fin N ↦ w r = j),
        (∑ ℓ ∈ (s r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (d r ℓ : ℝ)) ≤
          ∑ ℓ ∈ (aggS j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggD j ℓ : ℝ) := by
    intro r hr
    have hw : w r = j := (Finset.mem_filter.mp hr).2
    have hfilt_sub :
        (s r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)) ⊆
          (aggS j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)) := by
      rw [← hw]
      exact Finset.filter_subset_filter _ (hsub r)
    calc
      (∑ ℓ ∈ (s r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
          Real.log (ℓ.1 : ℝ) * (d r ℓ : ℝ)) ≤
          ∑ ℓ ∈ (s r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggD j ℓ : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro ℓ hℓ
        have hℓs : ℓ ∈ s r := (Finset.mem_filter.mp hℓ).1
        have hd_le : (d r ℓ : ℝ) ≤ (aggD j ℓ : ℝ) := by
          rw [← hw]
          exact_mod_cast hle r ℓ hℓs
        exact mul_le_mul_of_nonneg_left hd_le (prime_log_nonneg ℓ)
      _ ≤ ∑ ℓ ∈ (aggS j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggD j ℓ : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub ?_
        intro ℓ _hℓ _hnot
        exact prime_log_mul_nat_nonneg ℓ (aggD j ℓ)
  calc
    (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ w r = j),
        ∑ ℓ ∈ (s r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
          Real.log (ℓ.1 : ℝ) * (d r ℓ : ℝ)) ≤
        ∑ _r ∈ Finset.univ.filter (fun r : Fin N ↦ w r = j),
          ∑ ℓ ∈ (aggS j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggD j ℓ : ℝ) :=
      Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (fun r : Fin N ↦ w r = j)).card : ℝ) *
          ∑ ℓ ∈ (aggS j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggD j ℓ : ℝ) := by
      simp

private theorem fiber_card_sum_le_dim_mul_sum {N B_dim : ℕ} (hN : N ≤ B_dim)
    (J : Finset ℕ) (w : Fin N → ℕ) (F : ℕ → ℝ) (hF : ∀ j ∈ J, 0 ≤ F j) :
    (∑ j ∈ J, ((Finset.univ.filter (fun r : Fin N ↦ w r = j)).card : ℝ) * F j) ≤
      (B_dim : ℝ) * ∑ j ∈ J, F j := by
  have hsum_nonneg : 0 ≤ ∑ j ∈ J, F j := Finset.sum_nonneg hF
  calc
    (∑ j ∈ J, ((Finset.univ.filter (fun r : Fin N ↦ w r = j)).card : ℝ) * F j) ≤
        ∑ j ∈ J,
          ((Finset.univ.filter (fun r : Fin N ↦ w r = j)).card : ℝ) * (∑ j' ∈ J, F j') := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj_le : F j ≤ ∑ j' ∈ J, F j' :=
        Finset.single_le_sum (fun j' hj' ↦ hF j' hj') hj
      exact mul_le_mul_of_nonneg_left hj_le (Nat.cast_nonneg _)
    _ = (∑ j ∈ J, ((Finset.univ.filter (fun r : Fin N ↦ w r = j)).card : ℝ)) *
          ∑ j ∈ J, F j := by
      rw [← Finset.sum_mul]
    _ ≤ (B_dim : ℝ) * ∑ j ∈ J, F j :=
      mul_le_mul_of_nonneg_right (sum_fiber_card_le_dim hN J w) hsum_nonneg

/-- Membership in `aggPrimeSupport`, pointwise domination of both families' congruence depths by
`aggDepthSup`, and vanishing of `aggDepthSup` outside `aggPrimeSupport`. -/
theorem aggPrimeSupport_mem_and_le_aggDepthSup {N₁ N₂ : ℕ}
    (w₁ : Fin N₁ → ℕ) (s₁ : Fin N₁ → Finset Nat.Primes) (d₁ : Fin N₁ → Nat.Primes → ℕ)
    (w₂ : Fin N₂ → ℕ) (s₂ : Fin N₂ → Finset Nat.Primes) (d₂ : Fin N₂ → Nat.Primes → ℕ)
    (j : ℕ) (ℓ : Nat.Primes) :
    (ℓ ∈ aggPrimeSupport w₁ s₁ w₂ s₂ j ↔
      (∃ r : Fin N₁, w₁ r = j ∧ ℓ ∈ s₁ r) ∨ (∃ r : Fin N₂, w₂ r = j ∧ ℓ ∈ s₂ r)) ∧
    (∀ r : Fin N₁, w₁ r = j → ℓ ∈ s₁ r →
      d₁ r ℓ ≤ aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ) ∧
    (∀ r : Fin N₂, w₂ r = j → ℓ ∈ s₂ r →
      d₂ r ℓ ≤ aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ) ∧
    (ℓ ∉ aggPrimeSupport w₁ s₁ w₂ s₂ j →
      aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ = 0) := by
  have hmem :
      ℓ ∈ aggPrimeSupport w₁ s₁ w₂ s₂ j ↔
        (∃ r : Fin N₁, w₁ r = j ∧ ℓ ∈ s₁ r) ∨ (∃ r : Fin N₂, w₂ r = j ∧ ℓ ∈ s₂ r) := by
    simp [aggPrimeSupport, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro r hw hℓ
    have hr : r ∈ Finset.univ.filter (fun r' : Fin N₁ ↦ w₁ r' = j ∧ ℓ ∈ s₁ r') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hw, hℓ⟩
    exact (Finset.le_sup (f := fun r' ↦ d₁ r' ℓ) hr).trans (le_max_left _ _)
  · intro r hw hℓ
    have hr : r ∈ Finset.univ.filter (fun r' : Fin N₂ ↦ w₂ r' = j ∧ ℓ ∈ s₂ r') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hw, hℓ⟩
    exact (Finset.le_sup (f := fun r' ↦ d₂ r' ℓ) hr).trans (le_max_right _ _)
  · intro hnot
    have hnot' : ¬ ((∃ r : Fin N₁, w₁ r = j ∧ ℓ ∈ s₁ r) ∨
        (∃ r : Fin N₂, w₂ r = j ∧ ℓ ∈ s₂ r)) :=
      fun hor ↦ hnot (hmem.mpr hor)
    have he₁ : Finset.univ.filter (fun r : Fin N₁ ↦ w₁ r = j ∧ ℓ ∈ s₁ r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _hr hpair
      exact hnot' (Or.inl ⟨r, hpair⟩)
    have he₂ : Finset.univ.filter (fun r : Fin N₂ ↦ w₂ r = j ∧ ℓ ∈ s₂ r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _hr hpair
      exact hnot' (Or.inr ⟨r, hpair⟩)
    simp [aggDepthSup, he₁, he₂]

/-- Exact fiberwise attainment equivalence: a prime `ℓ` lies in `aggPrimeSupport w₁ s₁ w₂ s₂ j`
if and only if some index in the first or second family at weight `j` supports `ℓ` and attains
`aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ`. -/
theorem mem_aggPrimeSupport_iff_exists_attaining {N₁ N₂ : ℕ}
    (w₁ : Fin N₁ → ℕ) (s₁ : Fin N₁ → Finset Nat.Primes) (d₁ : Fin N₁ → Nat.Primes → ℕ)
    (w₂ : Fin N₂ → ℕ) (s₂ : Fin N₂ → Finset Nat.Primes) (d₂ : Fin N₂ → Nat.Primes → ℕ)
    (j : ℕ) (ℓ : Nat.Primes) :
    ℓ ∈ aggPrimeSupport w₁ s₁ w₂ s₂ j ↔
      (∃ r : Fin N₁, w₁ r = j ∧ ℓ ∈ s₁ r ∧
          d₁ r ℓ = aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ) ∨
        (∃ r : Fin N₂, w₂ r = j ∧ ℓ ∈ s₂ r ∧
          d₂ r ℓ = aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ) := by
  obtain ⟨hmem, hle₁, hle₂, _hzero⟩ :=
    aggPrimeSupport_mem_and_le_aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ
  constructor
  · intro hℓ
    set F₁ : Finset (Fin N₁) := Finset.univ.filter (fun r : Fin N₁ ↦ w₁ r = j ∧ ℓ ∈ s₁ r)
    set F₂ : Finset (Fin N₂) := Finset.univ.filter (fun r : Fin N₂ ↦ w₂ r = j ∧ ℓ ∈ s₂ r)
    set M₁ : ℕ := F₁.sup (fun r ↦ d₁ r ℓ)
    set M₂ : ℕ := F₂.sup (fun r ↦ d₂ r ℓ)
    have hD : aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ = max M₁ M₂ := rfl
    rcases Nat.eq_zero_or_pos (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ) with h0 | hpos
    · rcases hmem.mp hℓ with ⟨r, hw, hs⟩ | ⟨r, hw, hs⟩
      · have hd0 : d₁ r ℓ = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hle₁ r hw hs)
        exact Or.inl ⟨r, hw, hs, hd0.trans h0.symm⟩
      · have hd0 : d₂ r ℓ = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hle₂ r hw hs)
        exact Or.inr ⟨r, hw, hs, hd0.trans h0.symm⟩
    · rcases le_total M₂ M₁ with h21 | h12
      · have hmax : aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ = M₁ := by
          rw [hD, max_eq_left h21]
        have hM₁_pos : 0 < M₁ := hmax ▸ hpos
        have hF₁_ne : F₁.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hM₁_zero : M₁ = 0 := by simp [M₁, hemp]
          omega
        obtain ⟨r, hr, hr_eq⟩ := finset_exists_mem_eq_sup_nat hF₁_ne (fun r ↦ d₁ r ℓ)
        obtain ⟨_hu, hw, hs⟩ := Finset.mem_filter.mp hr
        exact Or.inl ⟨r, hw, hs, hr_eq.symm.trans hmax.symm⟩
      · have hmax : aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ = M₂ := by
          rw [hD, max_eq_right h12]
        have hM₂_pos : 0 < M₂ := hmax ▸ hpos
        have hF₂_ne : F₂.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hM₂_zero : M₂ = 0 := by simp [M₂, hemp]
          omega
        obtain ⟨r, hr, hr_eq⟩ := finset_exists_mem_eq_sup_nat hF₂_ne (fun r ↦ d₂ r ℓ)
        obtain ⟨_hu, hw, hs⟩ := Finset.mem_filter.mp hr
        exact Or.inr ⟨r, hw, hs, hr_eq.symm.trans hmax.symm⟩
  · intro hatt
    rcases hatt with ⟨r, hw, hs, _hd⟩ | ⟨r, hw, hs, _hd⟩
    · exact hmem.mpr (Or.inl ⟨r, hw, hs⟩)
    · exact hmem.mpr (Or.inr ⟨r, hw, hs⟩)

/-- Sharp fiber-multiplicity log-prime domination: over any finite weight set `J` and level
parameter `N_lvl`, each family's weighted logarithmic congruence-depth sum is bounded above by the
sum over `j ∈ J` of the fiber cardinality `# {r | wᵢ r = j}` times the aggregated logarithmic
supremum sum at weight `j`. -/
theorem sum_weighted_log_le_sum_fiber_card_mul
    {N₁ N₂ N_lvl : ℕ} (J : Finset ℕ)
    (w₁ : Fin N₁ → ℕ) (s₁ : Fin N₁ → Finset Nat.Primes) (d₁ : Fin N₁ → Nat.Primes → ℕ)
    (w₂ : Fin N₂ → ℕ) (s₂ : Fin N₂ → Finset Nat.Primes) (d₂ : Fin N₂ → Nat.Primes → ℕ) :
    ((∑ r : Fin N₁,
        if w₁ r ∈ J then
          ∑ ℓ ∈ (s₁ r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (d₁ r ℓ : ℝ)
        else 0) ≤
      ∑ j ∈ J,
        ((Finset.univ.filter (fun r : Fin N₁ ↦ w₁ r = j)).card : ℝ) *
          ∑ ℓ ∈ (aggPrimeSupport w₁ s₁ w₂ s₂ j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ : ℝ)) ∧
    ((∑ r : Fin N₂,
        if w₂ r ∈ J then
          ∑ ℓ ∈ (s₂ r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (d₂ r ℓ : ℝ)
        else 0) ≤
      ∑ j ∈ J,
        ((Finset.univ.filter (fun r : Fin N₂ ↦ w₂ r = j)).card : ℝ) *
          ∑ ℓ ∈ (aggPrimeSupport w₁ s₁ w₂ s₂ j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ : ℝ)) := by
  have hsub₁ : ∀ r : Fin N₁, s₁ r ⊆ aggPrimeSupport w₁ s₁ w₂ s₂ (w₁ r) := by
    intro r ℓ hℓ
    exact (aggPrimeSupport_mem_and_le_aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ (w₁ r) ℓ).1.mpr
      (Or.inl ⟨r, rfl, hℓ⟩)
  have hle₁ : ∀ (r : Fin N₁) (ℓ : Nat.Primes), ℓ ∈ s₁ r →
      d₁ r ℓ ≤ aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ (w₁ r) ℓ := by
    intro r ℓ hℓ
    exact (aggPrimeSupport_mem_and_le_aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ (w₁ r) ℓ).2.1 r rfl hℓ
  have hsub₂ : ∀ r : Fin N₂, s₂ r ⊆ aggPrimeSupport w₁ s₁ w₂ s₂ (w₂ r) := by
    intro r ℓ hℓ
    exact (aggPrimeSupport_mem_and_le_aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ (w₂ r) ℓ).1.mpr
      (Or.inr ⟨r, rfl, hℓ⟩)
  have hle₂ : ∀ (r : Fin N₂) (ℓ : Nat.Primes), ℓ ∈ s₂ r →
      d₂ r ℓ ≤ aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ (w₂ r) ℓ := by
    intro r ℓ hℓ
    exact (aggPrimeSupport_mem_and_le_aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ (w₂ r) ℓ).2.2.1 r rfl hℓ
  exact ⟨single_family_fiber_card_dom J w₁ s₁ d₁
      (aggPrimeSupport w₁ s₁ w₂ s₂) (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂) hsub₁ hle₁,
    single_family_fiber_card_dom J w₂ s₂ d₂
      (aggPrimeSupport w₁ s₁ w₂ s₂) (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂) hsub₂ hle₂⟩

/-- Uniform dimension-bounded supremum aggregation and fiberwise maximizer attainment across two
bounded-cardinality eigenpacket families restricted to odd weights in `Finset.Ico 1 r_hc` and
primes not dividing `2 * N_lvl`. -/
theorem weighted_log_prime_sum_le_dim_mul_sup
    {N₁ N₂ B_dim N_lvl r_hc : ℕ} (hN₁ : N₁ ≤ B_dim) (hN₂ : N₂ ≤ B_dim)
    (w₁ : Fin N₁ → ℕ) (s₁ : Fin N₁ → Finset Nat.Primes) (d₁ : Fin N₁ → Nat.Primes → ℕ)
    (w₂ : Fin N₂ → ℕ) (s₂ : Fin N₂ → Finset Nat.Primes) (d₂ : Fin N₂ → Nat.Primes → ℕ) :
    let aggS : ℕ → Finset Nat.Primes := fun j ↦
      ((Finset.univ.filter (fun r : Fin N₁ ↦ w₁ r = j)).biUnion s₁) ∪
        ((Finset.univ.filter (fun r : Fin N₂ ↦ w₂ r = j)).biUnion s₂)
    let aggD : ℕ → Nat.Primes → ℕ := fun j ℓ ↦
      max
        ((Finset.univ.filter (fun r : Fin N₁ ↦ w₁ r = j ∧ ℓ ∈ s₁ r)).sup (fun r ↦ d₁ r ℓ))
        ((Finset.univ.filter (fun r : Fin N₂ ↦ w₂ r = j ∧ ℓ ∈ s₂ r)).sup (fun r ↦ d₂ r ℓ))
    ((∑ r : Fin N₁,
        if w₁ r ∈ (Finset.Ico 1 r_hc).filter Odd then
          ∑ ℓ ∈ (s₁ r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (d₁ r ℓ : ℝ)
        else 0) ≤
      (B_dim : ℝ) *
        ∑ j ∈ (Finset.Ico 1 r_hc).filter Odd,
          ∑ ℓ ∈ (aggS j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggD j ℓ : ℝ)) ∧
    ((∑ r : Fin N₂,
        if w₂ r ∈ (Finset.Ico 1 r_hc).filter Odd then
          ∑ ℓ ∈ (s₂ r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (d₂ r ℓ : ℝ)
        else 0) ≤
      (B_dim : ℝ) *
        ∑ j ∈ (Finset.Ico 1 r_hc).filter Odd,
          ∑ ℓ ∈ (aggS j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggD j ℓ : ℝ)) ∧
    (∀ (j : ℕ) (ℓ : Nat.Primes), ℓ ∈ aggS j →
      aggD j ℓ = 0 ∨
        (∃ r : Fin N₁, w₁ r = j ∧ ℓ ∈ s₁ r ∧ d₁ r ℓ = aggD j ℓ) ∨
        (∃ r : Fin N₂, w₂ r = j ∧ ℓ ∈ s₂ r ∧ d₂ r ℓ = aggD j ℓ)) := by
  intro aggS aggD
  have hS_eq : aggS = aggPrimeSupport w₁ s₁ w₂ s₂ := rfl
  have hD_eq : aggD = aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ := rfl
  set J : Finset ℕ := (Finset.Ico 1 r_hc).filter Odd
  set F : ℕ → ℝ := fun j ↦
    ∑ ℓ ∈ (aggPrimeSupport w₁ s₁ w₂ s₂ j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
      Real.log (ℓ.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ : ℝ)
  have hF_nonneg : ∀ j ∈ J, 0 ≤ F j := by
    intro j _hj
    exact Finset.sum_nonneg (fun ℓ _hℓ ↦ prime_log_mul_nat_nonneg ℓ _)
  obtain ⟨hdom₁, hdom₂⟩ :=
    sum_weighted_log_le_sum_fiber_card_mul (N_lvl := N_lvl) J w₁ s₁ d₁ w₂ s₂ d₂
  refine ⟨?_, ?_, ?_⟩
  · exact hdom₁.trans (fiber_card_sum_le_dim_mul_sum hN₁ J w₁ F hF_nonneg)
  · exact hdom₂.trans (fiber_card_sum_le_dim_mul_sum hN₂ J w₂ F hF_nonneg)
  · intro j ℓ hℓ
    rw [hS_eq] at hℓ
    rw [hD_eq]
    exact Or.inr
      ((mem_aggPrimeSupport_iff_exists_attaining w₁ s₁ d₁ w₂ s₂ d₂ j ℓ).mp hℓ)

/-- Closed evaluation of `aggPrimeSupport` and `aggDepthSup` at weight `1` for an explicit pair
of families supported on the odd primes `3` and `5`, illustrating cross-family supremum selection
and exclusion of off-weight indices. -/
theorem aggSupport_and_depth_three_five_eval :
    let p₃ : Nat.Primes := ⟨3, by norm_num⟩
    let p₅ : Nat.Primes := ⟨5, by norm_num⟩
    let w₁ : Fin 2 → ℕ := fun r ↦ if r.1 = 0 then 1 else 3
    let s₁ : Fin 2 → Finset Nat.Primes := fun r ↦ if r.1 = 0 then {p₃, p₅} else {p₅}
    let d₁ : Fin 2 → Nat.Primes → ℕ := fun r ℓ ↦
      if r.1 = 0 then (if ℓ = p₃ then 2 else 4) else 9
    let w₂ : Fin 1 → ℕ := fun _ ↦ 1
    let s₂ : Fin 1 → Finset Nat.Primes := fun _ ↦ {p₃}
    let d₂ : Fin 1 → Nat.Primes → ℕ := fun _ _ ↦ 5
    aggPrimeSupport w₁ s₁ w₂ s₂ 1 = {p₃, p₅} ∧
      aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ 1 p₃ = 5 ∧
      aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ 1 p₅ = 4 := by
  intro p₃ p₅ w₁ s₁ d₁ w₂ s₂ d₂
  have hp35 : p₃ ≠ p₅ := by
    intro h
    have hv : (3 : ℕ) = 5 := congrArg Subtype.val h
    omega
  have hfib₁ : Finset.univ.filter (fun r : Fin 2 ↦ w₁ r = 1) = {(0 : Fin 2)} := by
    ext r
    fin_cases r
    · simp [w₁]
    · simp [w₁]
  have hfib₂ : Finset.univ.filter (fun r : Fin 1 ↦ w₂ r = 1) = {(0 : Fin 1)} := by
    ext r
    fin_cases r
    simp [w₂]
  have hsup : aggPrimeSupport w₁ s₁ w₂ s₂ 1 = {p₃, p₅} := by
    have hs10 : s₁ 0 = {p₃, p₅} := rfl
    have hs20 : s₂ 0 = {p₃} := rfl
    rw [aggPrimeSupport, hfib₁, hfib₂, Finset.singleton_biUnion, Finset.singleton_biUnion,
      hs10, hs20]
    ext ℓ
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hF1_3 :
      Finset.univ.filter (fun r : Fin 2 ↦ w₁ r = 1 ∧ p₃ ∈ s₁ r) = {(0 : Fin 2)} := by
    ext r
    fin_cases r
    · simp [w₁, s₁]
    · simp [w₁]
  have hF2_3 :
      Finset.univ.filter (fun r : Fin 1 ↦ w₂ r = 1 ∧ p₃ ∈ s₂ r) = {(0 : Fin 1)} := by
    ext r
    fin_cases r
    simp [w₂, s₂]
  have hF1_5 :
      Finset.univ.filter (fun r : Fin 2 ↦ w₁ r = 1 ∧ p₅ ∈ s₁ r) = {(0 : Fin 2)} := by
    ext r
    fin_cases r
    · simp [w₁, s₁]
    · simp [w₁]
  have hF2_5 :
      Finset.univ.filter (fun r : Fin 1 ↦ w₂ r = 1 ∧ p₅ ∈ s₂ r) = ∅ := by
    ext r
    fin_cases r
    simp [w₂, s₂, hp35.symm]
  refine ⟨hsup, ?_, ?_⟩
  · rw [aggDepthSup, hF1_3, hF2_3]
    simp [d₁, d₂]
  · rw [aggDepthSup, hF1_5, hF2_5]
    simp [d₁, hp35.symm]

private theorem mem_odd_Ico_one_of_three_le {r_hc : ℕ} (hr : 3 ≤ r_hc) :
    (1 : ℕ) ∈ (Finset.Ico 1 r_hc).filter Odd := by
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨le_rfl, by omega⟩, ⟨0, rfl⟩⟩

private theorem const_one_agg_at_one {B_dim N₂ : ℕ} (hB : 1 ≤ B_dim)
    (S : Finset Nat.Primes) (D : Nat.Primes → ℕ) (w₂ : Fin N₂ → ℕ) :
    aggPrimeSupport (fun _ : Fin B_dim ↦ 1) (fun _ ↦ S) w₂ (fun _ ↦ ∅) 1 = S ∧
      ∀ ℓ ∈ S,
        aggDepthSup (fun _ : Fin B_dim ↦ 1) (fun _ ↦ S) (fun _ ↦ D)
          w₂ (fun _ ↦ ∅) (fun _ _ ↦ 0) 1 ℓ = D ℓ := by
  let r₀ : Fin B_dim := ⟨0, hB⟩
  have hsup :
      aggPrimeSupport (fun _ : Fin B_dim ↦ 1) (fun _ ↦ S) w₂ (fun _ ↦ ∅) 1 = S := by
    ext ℓ
    rw [(aggPrimeSupport_mem_and_le_aggDepthSup (fun _ : Fin B_dim ↦ 1) (fun _ ↦ S)
      (fun _ ↦ D) w₂ (fun _ ↦ ∅) (fun _ _ ↦ 0) 1 ℓ).1]
    constructor
    · rintro (⟨_r, _hw, hℓ⟩ | ⟨_r, _hw, hℓ⟩)
      · exact hℓ
      · exact absurd hℓ (Finset.notMem_empty ℓ)
    · intro hℓ
      exact Or.inl ⟨r₀, rfl, hℓ⟩
  refine ⟨hsup, ?_⟩
  intro ℓ hℓ
  have hle :
      D ℓ ≤ aggDepthSup (fun _ : Fin B_dim ↦ 1) (fun _ ↦ S) (fun _ ↦ D)
        w₂ (fun _ ↦ ∅) (fun _ _ ↦ 0) 1 ℓ :=
    (aggPrimeSupport_mem_and_le_aggDepthSup (fun _ : Fin B_dim ↦ 1) (fun _ ↦ S)
      (fun _ ↦ D) w₂ (fun _ ↦ ∅) (fun _ _ ↦ 0) 1 ℓ).2.1 r₀ rfl hℓ
  have hge :
      aggDepthSup (fun _ : Fin B_dim ↦ 1) (fun _ ↦ S) (fun _ ↦ D)
        w₂ (fun _ ↦ ∅) (fun _ _ ↦ 0) 1 ℓ ≤ D ℓ := by
    rw [aggDepthSup, max_le_iff]
    exact ⟨Finset.sup_le (fun _ _ ↦ le_rfl), Finset.sup_le (fun _ _ ↦ Nat.zero_le _)⟩
  exact le_antisymm hge hle

/-- Optimality of the dimension multiplier `(B_dim : ℝ)`: when `1 ≤ B_dim`, `3 ≤ r_hc`, all
`B_dim` members of the first family have constant weight `1`, support `S`, and depth profile `D`,
and the second family has empty supports, the domination inequality holds with exact equality. -/
theorem sum_const_odd_weight_eq_dim_mul
    {B_dim N₂ N_lvl r_hc : ℕ} (hB : 1 ≤ B_dim) (hr : 3 ≤ r_hc)
    (S : Finset Nat.Primes) (D : Nat.Primes → ℕ) (w₂ : Fin N₂ → ℕ) :
    let w₁ : Fin B_dim → ℕ := fun _ ↦ 1
    let s₁ : Fin B_dim → Finset Nat.Primes := fun _ ↦ S
    let d₁ : Fin B_dim → Nat.Primes → ℕ := fun _ ↦ D
    let s₂ : Fin N₂ → Finset Nat.Primes := fun _ ↦ ∅
    let d₂ : Fin N₂ → Nat.Primes → ℕ := fun _ _ ↦ 0
    (∑ r : Fin B_dim,
        if w₁ r ∈ (Finset.Ico 1 r_hc).filter Odd then
          ∑ ℓ ∈ (s₁ r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (d₁ r ℓ : ℝ)
        else 0) =
      (B_dim : ℝ) *
        ∑ j ∈ (Finset.Ico 1 r_hc).filter Odd,
          ∑ ℓ ∈ (aggPrimeSupport w₁ s₁ w₂ s₂ j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ : ℝ) := by
  intro w₁ s₁ d₁ s₂ d₂
  have h1mem : (1 : ℕ) ∈ (Finset.Ico 1 r_hc).filter Odd :=
    mem_odd_Ico_one_of_three_le hr
  obtain ⟨hS1, hD1⟩ := const_one_agg_at_one hB S D w₂
  have hlhs :
      (∑ r : Fin B_dim,
          if w₁ r ∈ (Finset.Ico 1 r_hc).filter Odd then
            ∑ ℓ ∈ (s₁ r).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
              Real.log (ℓ.1 : ℝ) * (d₁ r ℓ : ℝ)
          else 0) =
        (B_dim : ℝ) *
          ∑ ℓ ∈ S.filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (D ℓ : ℝ) := by
    simp [w₁, s₁, d₁, h1mem]
  have hrhs_sum :
      (∑ j ∈ (Finset.Ico 1 r_hc).filter Odd,
          ∑ ℓ ∈ (aggPrimeSupport w₁ s₁ w₂ s₂ j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ : ℝ)) =
        ∑ ℓ ∈ S.filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
          Real.log (ℓ.1 : ℝ) * (D ℓ : ℝ) := by
    rw [Finset.sum_eq_single 1]
    · rw [show aggPrimeSupport w₁ s₁ w₂ s₂ 1 = S from hS1]
      refine Finset.sum_congr rfl ?_
      intro ℓ hℓ
      have hℓS : ℓ ∈ S := (Finset.mem_filter.mp hℓ).1
      rw [show aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ 1 ℓ = D ℓ from hD1 ℓ hℓS]
    · intro j _hj hj1
      have hemp : aggPrimeSupport w₁ s₁ w₂ s₂ j = ∅ := by
        ext ℓ
        rw [(aggPrimeSupport_mem_and_le_aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ).1]
        simp [w₁, s₂, hj1.symm]
      simp [hemp]
    · intro hnot
      exact absurd h1mem hnot
  rw [hlhs, hrhs_sum]

/-- Sharpness of the ramified-prime filter `¬ (p.1 ∣ 2 * N_lvl)`: if a prime `q` divides
`2 * N_lvl`, then on the constant-weight family supported on `{q}` with unit depth, the filtered
aggregated bound vanishes while the unfiltered family sum equals `(B_dim : ℝ) * Real.log q > 0`. -/
theorem sum_unfiltered_pos_of_dvd_two_mul_level
    {B_dim N₂ N_lvl r_hc : ℕ} (hB : 1 ≤ B_dim) (hr : 3 ≤ r_hc)
    (q : Nat.Primes) (hq : q.1 ∣ 2 * N_lvl) (w₂ : Fin N₂ → ℕ) :
    let w₁ : Fin B_dim → ℕ := fun _ ↦ 1
    let s₁ : Fin B_dim → Finset Nat.Primes := fun _ ↦ {q}
    let d₁ : Fin B_dim → Nat.Primes → ℕ := fun _ _ ↦ 1
    let s₂ : Fin N₂ → Finset Nat.Primes := fun _ ↦ ∅
    let d₂ : Fin N₂ → Nat.Primes → ℕ := fun _ _ ↦ 0
    ((B_dim : ℝ) *
        ∑ j ∈ (Finset.Ico 1 r_hc).filter Odd,
          ∑ ℓ ∈ (aggPrimeSupport w₁ s₁ w₂ s₂ j).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)),
            Real.log (ℓ.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j ℓ : ℝ) = 0) ∧
      ((∑ r : Fin B_dim,
          if w₁ r ∈ (Finset.Ico 1 r_hc).filter Odd then
            ∑ ℓ ∈ s₁ r, Real.log (ℓ.1 : ℝ) * (d₁ r ℓ : ℝ)
          else 0) = (B_dim : ℝ) * Real.log (q.1 : ℝ)) ∧
      (0 < (B_dim : ℝ) * Real.log (q.1 : ℝ)) := by
  intro w₁ s₁ d₁ s₂ d₂
  have h1mem : (1 : ℕ) ∈ (Finset.Ico 1 r_hc).filter Odd :=
    mem_odd_Ico_one_of_three_le hr
  have heq := sum_const_odd_weight_eq_dim_mul (N_lvl := N_lvl) hB hr {q} (fun _ ↦ 1) w₂
  have hfilt_empty :
      ({q} : Finset Nat.Primes).filter (fun p ↦ ¬ (p.1 ∣ 2 * N_lvl)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact not_not.mpr hq
  refine ⟨?_, ?_, ?_⟩
  · rw [← heq]
    simp [hfilt_empty]
  · simp [w₁, s₁, d₁, h1mem]
  · have hB_pos : (0 : ℝ) < (B_dim : ℝ) := by
      exact_mod_cast hB
    have hq_gt : (1 : ℝ) < (q.1 : ℝ) := by
      exact_mod_cast q.2.one_lt
    exact mul_pos hB_pos (Real.log_pos hq_gt)

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EigenpacketSupAgg
