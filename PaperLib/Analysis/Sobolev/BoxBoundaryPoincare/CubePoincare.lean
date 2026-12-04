/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

/-!
# Axis-Aligned Sub-Boxes and Discrete Cube $L^p$ Poincaré Inequalities

This module develops power-mean and one-dimensional telescoping bounds together with the
axis-aligned sub-box geometry `subBox d N free base` on `Fin d → ℤ`, culminating in the double-sum
and explicit-mean $L^p$ Poincaré inequalities (`1 ≤ p < ∞`) on arbitrary axis-aligned sub-boxes and
on the full discrete cube `boxVerts m N = {0, ..., N}^m`.

## Main definitions

* `PaperLib.DiscreteBox.subBox`, `PaperLib.DiscreteBox.subBoxEdges`: axis-aligned sub-box obtained
  by letting coordinates in `free : Finset (Fin d)` range over `{0, ..., N}` and fixing
  coordinates outside `free` to `base`.

## Main results

* `PaperLib.DiscreteBox.rpow_sum_le_card_mul_sum_rpow`: discrete Jensen power-mean bound for
  finite sums (`1 ≤ p`).
* `PaperLib.DiscreteBox.sum_abs_sub_mean_rpow_le`: $L^p$ deviation from the finite-set mean
  bounded by the averaged double sum.
* `PaperLib.DiscreteBox.oneDim_telescoping_rpow`: one-dimensional segment telescoping bound in
  $L^p$ over `{0, ..., N}`.
* `PaperLib.DiscreteBox.sum_subBox_update_coord`,
  `PaperLib.DiscreteBox.sum_forward_edges_le_subBoxEdges`: coordinate-line multiplicity and
  forward-edge embedding inequalities on `subBox`.
* `PaperLib.DiscreteBox.subBox_doubleSum_poincare`: double-sum $L^p$ Poincaré inequality on
  `subBox d N free base`.
* `PaperLib.DiscreteBox.boxVerts_doubleSum_poincare`, `PaperLib.DiscreteBox.boxVerts_poincare_mean`:
  double-sum and explicit-mean $L^p$ Poincaré inequalities on the full discrete cube `boxVerts m N`.

## References

* Persi Diaconis and Daniel Stroock, *Geometric Bounds for Eigenvalues of Markov Chains*,
  The Annals of Applied Probability (1991), DOI `10.1214/aoap/1177005980`.
* Bogdan Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics
  (2018), DOI `10.4171/188`.
-/

public section

open scoped BigOperators

namespace PaperLib.DiscreteBox

/-! ### Power-mean and one-dimensional telescoping helpers -/

section Helpers

/-- Discrete Jensen power-mean bound: for `1 ≤ p` and nonnegative values `f i` on `s`,
`(∑ i ∈ s, f i) ^ p ≤ s.card ^ (p - 1) * ∑ i ∈ s, f i ^ p`. -/
lemma rpow_sum_le_card_mul_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, f i ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hs : s.Nonempty
  · have hcpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hw : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcpos.le
    have hw1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcpos.ne']
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow s (fun _ ↦ (s.card : ℝ)⁻¹) f hw hw1 hf hp
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
    rw [← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hcpos.le) hsum_nonneg,
      ← Finset.mul_sum] at hj
    have hcp : 0 < (s.card : ℝ) ^ p := Real.rpow_pos_of_pos hcpos p
    have hmul := mul_le_mul_of_nonneg_left hj hcp.le
    have hleft : (s.card : ℝ) ^ p * (((s.card : ℝ)⁻¹) ^ p * (∑ i ∈ s, f i) ^ p) =
        (∑ i ∈ s, f i) ^ p := by
      rw [← mul_assoc, ← Real.mul_rpow hcpos.le (inv_nonneg.mpr hcpos.le),
        mul_inv_cancel₀ hcpos.ne', Real.one_rpow, one_mul]
    have hright : (s.card : ℝ) ^ p * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ^ p) =
        (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, f i ^ p := by
      rw [← mul_assoc, ← Real.rpow_neg_one (s.card : ℝ), ← Real.rpow_add hcpos, sub_eq_add_neg]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [Real.zero_rpow hp0.ne']

/-- Deviation of `u` from its arithmetic mean on a nonempty finite set `s`, bounded by the
averaged double sum (`1 ≤ p`). -/
lemma sum_abs_sub_mean_rpow_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) (u : α → ℝ) :
    ∑ x ∈ s, |u x - (s.card : ℝ)⁻¹ * ∑ y ∈ s, u y| ^ p ≤
      (s.card : ℝ)⁻¹ * ∑ x ∈ s, ∑ y ∈ s, |u x - u y| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hdiff : u x - (s.card : ℝ)⁻¹ * ∑ y ∈ s, u y =
      (s.card : ℝ)⁻¹ * ∑ y ∈ s, (u x - u y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
  have habs : |u x - (s.card : ℝ)⁻¹ * ∑ y ∈ s, u y| ≤
      (s.card : ℝ)⁻¹ * ∑ y ∈ s, |u x - u y| := by
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hcpos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcpos.le)
  have h1 : |u x - (s.card : ℝ)⁻¹ * ∑ y ∈ s, u y| ^ p ≤
      ((s.card : ℝ)⁻¹ * ∑ y ∈ s, |u x - u y|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
  have h2 : ((s.card : ℝ)⁻¹ * ∑ y ∈ s, |u x - u y|) ^ p =
      ((s.card : ℝ)⁻¹) ^ p * (∑ y ∈ s, |u x - u y|) ^ p :=
    Real.mul_rpow (inv_nonneg.mpr hcpos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h3 : ((s.card : ℝ)⁻¹) ^ p * (∑ y ∈ s, |u x - u y|) ^ p ≤
      ((s.card : ℝ)⁻¹) ^ p * ((s.card : ℝ) ^ (p - 1) * ∑ y ∈ s, |u x - u y| ^ p) :=
    mul_le_mul_of_nonneg_left
      (rpow_sum_le_card_mul_sum_rpow s (fun _ _ ↦ abs_nonneg _) hp)
      (Real.rpow_nonneg (inv_nonneg.mpr hcpos.le) p)
  have h4 : ((s.card : ℝ)⁻¹) ^ p * ((s.card : ℝ) ^ (p - 1) * ∑ y ∈ s, |u x - u y| ^ p) =
      (s.card : ℝ)⁻¹ * ∑ y ∈ s, |u x - u y| ^ p := by
    rw [← mul_assoc, Real.inv_rpow hcpos.le, ← Real.rpow_neg hcpos.le, ← Real.rpow_add hcpos]
    have hneg : -p + (p - 1) = (-1 : ℝ) := by ring
    rw [hneg, Real.rpow_neg_one]
  exact h1.trans (h2.trans_le (h3.trans_eq h4))

private lemma sum_Ico_telescope (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f (t + 1) - f t) = f b - f a := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico a (a + ↑(k + 1)) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : (a + (k : ℤ)) ∉ Finset.Ico a (a + (k : ℤ)) := by simp
    have hstep : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by omega
    rw [hsplit, Finset.sum_insert hnot, ih (by omega), hstep]
    ring

private lemma oneDim_telescoping_abs {N : ℕ} (f : ℤ → ℝ) {a b : ℤ}
    (ha0 : 0 ≤ a) (haN : a ≤ (N : ℤ)) (hb0 : 0 ≤ b) (hbN : b ≤ (N : ℤ)) :
    |f b - f a| ≤ ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), |f (t + 1) - f t| := by
  suffices h : ∀ u v : ℤ, 0 ≤ u → u ≤ v → v ≤ (N : ℤ) →
      |f v - f u| ≤ ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), |f (t + 1) - f t| by
    rcases le_total a b with hab | hba
    · exact h a b ha0 hab hbN
    · rw [abs_sub_comm]
      exact h b a hb0 hba haN
  intro u v hu0 huv hvN
  rw [← sum_Ico_telescope f huv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
  intro t ht
  simp only [Finset.mem_Ico] at ht ⊢
  omega

/-- One-dimensional $L^p$ telescoping inequality on `{0, ..., N}` (`1 ≤ p`). -/
lemma oneDim_telescoping_rpow {N : ℕ} (f : ℤ → ℝ) {a b : ℤ}
    (ha0 : 0 ≤ a) (haN : a ≤ (N : ℤ)) (hb0 : 0 ≤ b) (hbN : b ≤ (N : ℤ))
    {p : ℝ} (hp : 1 ≤ p) :
    |f b - f a| ^ p ≤
      (N : ℝ) ^ (p - 1) * ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), |f (t + 1) - f t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcard : (Finset.Ico (0 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Ico]; omega
  calc
    |f b - f a| ^ p
      ≤ (∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), |f (t + 1) - f t|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (oneDim_telescoping_abs f ha0 haN hb0 hbN) hp0.le
    _ ≤ ((Finset.Ico (0 : ℤ) (N : ℤ)).card : ℝ) ^ (p - 1) *
          ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), |f (t + 1) - f t| ^ p :=
        rpow_sum_le_card_mul_sum_rpow _ (fun _ _ ↦ abs_nonneg _) hp
    _ = (N : ℝ) ^ (p - 1) * ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), |f (t + 1) - f t| ^ p := by
        rw [hcard]

end Helpers

/-! ### Axis-aligned sub-boxes and Cube Poincaré inequality -/

section SubBoxPoincare

/-- Axis-aligned sub-box of `ℤ^d` whose coordinates in `free` range over `{0, ..., N}` and
whose coordinates outside `free` are fixed to `base`. -/
@[expose] def subBox (d N : ℕ) (free : Finset (Fin d)) (base : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k : Fin d ↦
    if k ∈ free then Finset.Icc (0 : ℤ) (N : ℤ) else {base k}

lemma subBox_def (d N : ℕ) (free : Finset (Fin d)) (base : Fin d → ℤ) :
    subBox d N free base =
      Fintype.piFinset fun k : Fin d ↦
        if k ∈ free then Finset.Icc (0 : ℤ) (N : ℤ) else {base k} :=
  rfl

/-- Oriented nearest-neighbor edges inside `subBox d N free base`. -/
@[expose] def subBoxEdges (d N : ℕ) (free : Finset (Fin d)) (base : Fin d → ℤ) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (subBox d N free base ×ˢ subBox d N free base).filter fun e ↦ IsLatticeEdge e.1 e.2

lemma subBoxEdges_def (d N : ℕ) (free : Finset (Fin d)) (base : Fin d → ℤ) :
    subBoxEdges d N free base =
      (subBox d N free base ×ˢ subBox d N free base).filter fun e ↦ IsLatticeEdge e.1 e.2 :=
  rfl

@[simp]
lemma mem_subBox {d N : ℕ} {free : Finset (Fin d)} {base x : Fin d → ℤ} :
    x ∈ subBox d N free base ↔
      (∀ k ∈ free, 0 ≤ x k ∧ x k ≤ (N : ℤ)) ∧ (∀ k ∉ free, x k = base k) := by
  rw [subBox_def, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simpa [hk] using h k
    · simpa [hk] using h k
  · rintro ⟨hfree, hfix⟩ k
    by_cases hk : k ∈ free
    · simp [hk, hfree k hk]
    · simp [hk, hfix k hk]

@[simp]
lemma mem_subBoxEdges {d N : ℕ} {free : Finset (Fin d)} {base : Fin d → ℤ}
    {e : (Fin d → ℤ) × (Fin d → ℤ)} :
    e ∈ subBoxEdges d N free base ↔
      e.1 ∈ subBox d N free base ∧ e.2 ∈ subBox d N free base ∧ IsLatticeEdge e.1 e.2 := by
  simp [subBoxEdges_def, and_assoc]

@[simp]
lemma card_subBox (d N : ℕ) (free : Finset (Fin d)) (base : Fin d → ℤ) :
    (subBox d N free base).card = (N + 1) ^ free.card := by
  rw [subBox_def, Fintype.card_piFinset]
  have hIcc : (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by rw [Int.card_Icc]; omega
  rw [← Finset.prod_subset (Finset.subset_univ free)]
  · have hcongr : ∀ k ∈ free,
        (if k ∈ free then Finset.Icc (0 : ℤ) (N : ℤ) else {base k}).card = N + 1 :=
      fun k hk ↦ by simp [hk, hIcc]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  · intro k _ hk
    simp [hk]

lemma subBox_univ (d N : ℕ) (base : Fin d → ℤ) :
    subBox d N Finset.univ base = boxVerts d N := by
  ext x
  simp

lemma subBoxEdges_univ (d N : ℕ) (base : Fin d → ℤ) :
    subBoxEdges d N Finset.univ base = boxEdges d N := by
  ext e
  simp [subBox_univ]

lemma subBox_erase_eq_boxFace (d N : ℕ) (i : Fin d) (top : Bool) :
    subBox d N (Finset.univ.erase i) (fun _ ↦ if top then (N : ℤ) else 0) =
      boxFace d N i top := by
  ext x
  simp only [mem_subBox, Finset.mem_erase, Finset.mem_univ, and_true, not_ne_iff,
    mem_boxFace, mem_boxVerts]
  constructor
  · rintro ⟨hfree, hfix⟩
    have hxi : x i = if top then (N : ℤ) else 0 := hfix i rfl
    refine ⟨fun k ↦ ?_, hxi⟩
    by_cases hki : k = i
    · subst hki; rw [hxi]; cases top <;> simp
    · exact hfree k hki
  · rintro ⟨hv, hxi⟩
    exact ⟨fun k _ ↦ hv k, fun k hk ↦ by subst hk; exact hxi⟩

lemma update_mem_subBox {d N : ℕ} {free : Finset (Fin d)} {base x : Fin d → ℤ}
    (hx : x ∈ subBox d N free base) {k : Fin d} (hk : k ∈ free) {t : ℤ}
    (ht0 : 0 ≤ t) (htN : t ≤ (N : ℤ)) :
    Function.update x k t ∈ subBox d N free base := by
  rw [mem_subBox] at hx ⊢
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjk : j = k
    · subst hjk; simp [ht0, htN]
    · simp [Function.update_of_ne hjk, hx.1 j hj]
  · have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp [Function.update_of_ne hjk, hx.2 j hj]

lemma update_add_one_eq_add_single {d : ℕ} (x : Fin d → ℤ) (k : Fin d) :
    Function.update x k (x k + 1) = x + Pi.single k (1 : ℤ) := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Function.update_of_ne hjk, Pi.single_eq_of_ne hjk]

/-- Averaging `g (Function.update x k t)` over `x ∈ subBox d N free base` and `t ∈ [0, N)` hits
each `w ∈ subBox` with `w k < N` exactly `N + 1` times. -/
lemma sum_subBox_update_coord {d N : ℕ} {free : Finset (Fin d)} {base : Fin d → ℤ}
    {k : Fin d} (hk : k ∈ free) (g : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ subBox d N free base, ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), g (Function.update x k t) =
      ((N : ℝ) + 1) *
        ∑ w ∈ (subBox d N free base).filter (fun w ↦ w k < (N : ℤ)), g w := by
  have hIcc : (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by rw [Int.card_Icc]; omega
  rw [Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      ∑ x ∈ subBox d N free base, g (Function.update x k t) =
        ((N : ℝ) + 1) *
          ∑ w ∈ (subBox d N free base).filter (fun w ↦ w k = t), g w := by
    intro t ht
    obtain ⟨ht0, htN⟩ := Finset.mem_Ico.mp ht
    have hpart : ∑ x ∈ subBox d N free base, g (Function.update x k t) =
        ∑ s ∈ Finset.Icc (0 : ℤ) (N : ℤ),
          ∑ x ∈ (subBox d N free base).filter (fun x ↦ x k = s), g (Function.update x k t) := by
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (0 : ℤ) (N : ℤ) : Set ℤ)
          (fun s ↦ (subBox d N free base).filter (fun x ↦ x k = s)) := by
        intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.sum_biUnion hdisj]
      congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun hx ↦ ⟨x k, (mem_subBox.mp hx).1 k hk, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    rw [hpart]
    have hconst : ∀ s ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        ∑ x ∈ (subBox d N free base).filter (fun x ↦ x k = s), g (Function.update x k t) =
          ∑ w ∈ (subBox d N free base).filter (fun w ↦ w k = t), g w := by
      intro s hs
      obtain ⟨hs0, hsN⟩ := Finset.mem_Icc.mp hs
      refine Finset.sum_bij (fun x _ ↦ Function.update x k t) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        exact Finset.mem_filter.mpr
          ⟨update_mem_subBox (Finset.mem_filter.mp hx).1 hk ht0 (by omega), by simp⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        ext j
        by_cases hjk : j = k
        · subst hjk
          exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
        · have := congr_fun heq j
          simpa [Function.update_of_ne hjk] using this
      · intro w hw
        refine ⟨Function.update w k s, ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨update_mem_subBox (Finset.mem_filter.mp hw).1 hk hs0 hsN, by simp⟩
        · ext j
          by_cases hjk : j = k
          · subst hjk; simp [(Finset.mem_filter.mp hw).2]
          · simp [Function.update_of_ne hjk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hIcc, nsmul_eq_mul]
    push_cast; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  have hdisj2 : Set.PairwiseDisjoint (Finset.Ico (0 : ℤ) (N : ℤ) : Set ℤ)
      (fun t ↦ (subBox d N free base).filter (fun w ↦ w k = t)) := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Finset.sum_biUnion hdisj2]
  congr 1
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun ⟨_, ⟨_, htN⟩, hw, hEq⟩ ↦ ⟨hw, hEq ▸ htN⟩,
    fun ⟨hw, hlt⟩ ↦ ⟨w k, ⟨((mem_subBox.mp hw).1 k hk).1, hlt⟩, hw, rfl⟩⟩

/-- Every forward axis-aligned edge `(w, w + e_k)` (`k ∈ free`, `w k < N`) embeds injectively
into `subBoxEdges d N free base`. -/
lemma sum_forward_edges_le_subBoxEdges {d N : ℕ} {free : Finset (Fin d)}
    {base : Fin d → ℤ} {p : ℝ} (u : (Fin d → ℤ) → ℝ) :
    ∑ k ∈ free, ∑ w ∈ (subBox d N free base).filter (fun w ↦ w k < (N : ℤ)),
        |edgeDiff u (w, w + Pi.single k (1 : ℤ))| ^ p ≤
      ∑ e ∈ subBoxEdges d N free base, |edgeDiff u e| ^ p := by
  let S : Finset (Σ _ : Fin d, Fin d → ℤ) :=
    free.sigma fun k ↦ (subBox d N free base).filter fun w ↦ w k < (N : ℤ)
  let emb : (Σ _ : Fin d, Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ) :=
    fun s ↦ (s.2, s.2 + Pi.single s.1 (1 : ℤ))
  have hinj : Function.Injective emb := by
    rintro ⟨k₁, w₁⟩ ⟨k₂, w₂⟩ heq
    have hw : w₁ = w₂ := (Prod.mk.inj heq).1
    subst hw
    have h2 : w₁ + (Pi.single k₁ (1 : ℤ) : Fin d → ℤ) =
        w₁ + (Pi.single k₂ (1 : ℤ) : Fin d → ℤ) := (Prod.mk.inj heq).2
    have hsing : (Pi.single k₁ (1 : ℤ) : Fin d → ℤ) = Pi.single k₂ (1 : ℤ) := add_left_cancel h2
    have hk : k₁ = k₂ := by
      by_contra hne
      have := congr_fun hsing k₁
      simp [Pi.single_eq_of_ne hne] at this
    subst hk; rfl
  have hsub : S.image emb ⊆ subBoxEdges d N free base := by
    intro e he
    obtain ⟨⟨k, w⟩, hkw, rfl⟩ := Finset.mem_image.mp he
    have hk : k ∈ free := (Finset.mem_sigma.mp hkw).1
    obtain ⟨hw, hlt⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hkw).2
    dsimp only at hw hlt
    refine mem_subBoxEdges.mpr ⟨hw, ?_, isLatticeEdge_add_single w k⟩
    dsimp only [emb]
    rw [← update_add_one_eq_add_single]
    exact update_mem_subBox hw hk (by have := (mem_subBox.mp hw).1 k hk; omega) (by omega)
  have hsum_sig : ∑ k ∈ free, ∑ w ∈ (subBox d N free base).filter (fun w ↦ w k < (N : ℤ)),
        |edgeDiff u (w, w + Pi.single k (1 : ℤ))| ^ p =
      ∑ s ∈ S, |edgeDiff u (emb s)| ^ p := by
    rw [Finset.sum_sigma]
  have himg : ∑ e ∈ S.image emb, |edgeDiff u e| ^ p = ∑ s ∈ S, |edgeDiff u (emb s)| ^ p :=
    Finset.sum_image (f := fun e ↦ |edgeDiff u e| ^ p) fun a _ b _ h ↦ hinj h
  rw [hsum_sig, ← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

private def interpPath {d : ℕ} (x y : Fin d → ℤ) (m : ℕ) : Fin d → ℤ :=
  fun i ↦ if i.val < m then y i else x i

private lemma interpPath_step {d : ℕ} (x y : Fin d → ℤ) (k : Fin d) :
    interpPath x y (k.val + 1) = Function.update (interpPath x y k.val) k (y k) := by
  ext i
  by_cases hik : i = k
  · subst hik; simp [interpPath]
  · simp only [interpPath, Function.update_of_ne hik]
    have hiff : i.val < k.val + 1 ↔ i.val < k.val := by
      have : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
      omega
    simp [hiff]

private lemma sum_interpPath_telescope {d N : ℕ} {free : Finset (Fin d)} {base : Fin d → ℤ}
    {x y : Fin d → ℤ} (hx : x ∈ subBox d N free base) (hy : y ∈ subBox d N free base)
    (u : (Fin d → ℤ) → ℝ) :
    u y - u x = ∑ k ∈ free, (u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)) := by
  have hall : u y - u x =
      ∑ k : Fin d, (u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)) := by
    have htele : ∀ m : ℕ,
        ∑ i ∈ Finset.range m, (u (interpPath x y (i + 1)) - u (interpPath x y i)) =
          u (interpPath x y m) - u (interpPath x y 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hd := htele d
    have h0 : interpPath x y 0 = x := by ext i; simp [interpPath]
    have h1 : interpPath x y d = y := by ext i; simp [interpPath, i.isLt]
    rw [h0, h1] at hd
    rw [← hd, Fin.sum_univ_eq_sum_range (fun i ↦ u (interpPath x y (i + 1)) - u (interpPath x y i))]
  rw [hall, Finset.sum_subset (Finset.subset_univ free)]
  intro k _ hkn
  have hxy : x k = y k := ((mem_subBox.mp hx).2 k hkn).trans ((mem_subBox.mp hy).2 k hkn).symm
  have heq : interpPath x y (k.val + 1) = interpPath x y k.val := by
    rw [interpPath_step, ← hxy]
    ext i
    by_cases hik : i = k
    · subst hik; simp [interpPath]
    · simp [Function.update_of_ne hik]
  rw [heq, sub_self]

private lemma subBox_coord_step_bound {d N : ℕ} {free : Finset (Fin d)} {base : Fin d → ℤ}
    {k : Fin d} (hk : k ∈ free) {p : ℝ} (hp : 1 ≤ p) (u : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
        |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p ≤
      ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((subBox d N free base).card : ℝ) *
        ∑ w ∈ (subBox d N free base).filter (fun w ↦ w k < (N : ℤ)),
          |edgeDiff u (w, w + Pi.single k (1 : ℤ))| ^ p := by
  let swap : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ) :=
    fun e ↦ (fun i ↦ if i.val < k.val then e.2 i else e.1 i,
             fun i ↦ if i.val < k.val then e.1 i else e.2 i)
  have hswap_inv : ∀ e, swap (swap e) = e := by
    intro ⟨x, y⟩; ext i <;> by_cases h : i.val < k.val <;> simp [swap, h]
  have hswap_mem : ∀ e ∈ subBox d N free base ×ˢ subBox d N free base,
      swap e ∈ subBox d N free base ×ˢ subBox d N free base := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    dsimp only at hx hy
    rw [Finset.mem_product]
    constructor <;> rw [mem_subBox]
    · refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases h : j.val < k.val
        · simpa [swap, h] using (mem_subBox.mp hy).1 j hj
        · simpa [swap, h] using (mem_subBox.mp hx).1 j hj
      · by_cases h : j.val < k.val
        · simpa [swap, h] using (mem_subBox.mp hy).2 j hj
        · simpa [swap, h] using (mem_subBox.mp hx).2 j hj
    · refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases h : j.val < k.val
        · simpa [swap, h] using (mem_subBox.mp hx).1 j hj
        · simpa [swap, h] using (mem_subBox.mp hy).1 j hj
      · by_cases h : j.val < k.val
        · simpa [swap, h] using (mem_subBox.mp hx).2 j hj
        · simpa [swap, h] using (mem_subBox.mp hy).2 j hj
  have hbij : ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
        |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p =
      ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
        |u (Function.update x k (y k)) - u x| ^ p := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun e _ ↦ swap e) hswap_mem ?_ ?_ ?_
    · intro e₁ _ e₂ _ h; have := congr_arg swap h; simpa [hswap_inv] using this
    · intro e he; exact ⟨swap e, hswap_mem e he, hswap_inv e⟩
    · intro ⟨x, y⟩ _
      dsimp only
      rw [interpPath_step]
      have h1' : (swap (x, y)).1 = interpPath x y k.val := rfl
      have h2' : (swap (x, y)).2 k = y k := by simp [swap]
      rw [h1', h2']
  rw [hbij]
  have h1d : ∀ x ∈ subBox d N free base, ∀ y ∈ subBox d N free base,
      |u (Function.update x k (y k)) - u x| ^ p ≤
        (N : ℝ) ^ (p - 1) * ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          |edgeDiff u
            (Function.update x k t, Function.update x k t + Pi.single k (1 : ℤ))| ^ p := by
    intro x hx y hy
    obtain ⟨hx0, hxN⟩ := (mem_subBox.mp hx).1 k hk
    obtain ⟨hy0, hyN⟩ := (mem_subBox.mp hy).1 k hk
    have hupd : u (Function.update x k (x k)) = u x := by simp
    rw [← hupd]
    refine (oneDim_telescoping_rpow
      (fun t ↦ u (Function.update x k t)) hx0 hxN hy0 hyN hp).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have : Function.update x k t + Pi.single k (1 : ℤ) = Function.update x k (t + 1) := by
      rw [← update_add_one_eq_add_single]; simp [Function.update_idem]
    rw [edgeDiff_pair, this]
  have hle1 : ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
        |u (Function.update x k (y k)) - u x| ^ p ≤
      ∑ x ∈ subBox d N free base, ∑ _y ∈ subBox d N free base, (N : ℝ) ^ (p - 1) *
        ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          |edgeDiff u
            (Function.update x k t, Function.update x k t + Pi.single k (1 : ℤ))| ^ p := by
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    exact h1d x hx y hy
  have hle2 : ∑ x ∈ subBox d N free base, ∑ _y ∈ subBox d N free base, (N : ℝ) ^ (p - 1) *
        ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          |edgeDiff u
            (Function.update x k t, Function.update x k t + Pi.single k (1 : ℤ))| ^ p =
      ((subBox d N free base).card : ℝ) * (N : ℝ) ^ (p - 1) *
        ∑ x ∈ subBox d N free base, ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          |edgeDiff u
            (Function.update x k t, Function.update x k t + Pi.single k (1 : ℤ))| ^ p := by
    have hinner : ∀ x : Fin d → ℤ,
        (∑ _y ∈ subBox d N free base, (N : ℝ) ^ (p - 1) *
          ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
            |edgeDiff u
              (Function.update x k t, Function.update x k t + Pi.single k (1 : ℤ))| ^ p) =
        (((subBox d N free base).card : ℝ) * (N : ℝ) ^ (p - 1)) *
          ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
            |edgeDiff u
              (Function.update x k t, Function.update x k t + Pi.single k (1 : ℤ))| ^ p := by
      intro x
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x, ← Finset.mul_sum]
  refine (hle1.trans_eq hle2).trans_eq ?_
  have hup := sum_subBox_update_coord (d := d) (N := N) (base := base) hk
    (fun w ↦ |edgeDiff u (w, w + Pi.single k (1 : ℤ))| ^ p)
  rw [hup]
  ring

/-- Double-sum $L^p$ Poincaré inequality on any axis-aligned sub-box `subBox d N free base`,
holding for all `d, N : ℕ`, `free : Finset (Fin d)`, `base : Fin d → ℤ`, and `1 ≤ p`. -/
theorem subBox_doubleSum_poincare {d N : ℕ} {free : Finset (Fin d)} {base : Fin d → ℤ}
    {p : ℝ} (hp : 1 ≤ p) (u : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base, |u x - u y| ^ p ≤
      (free.card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
        ((subBox d N free base).card : ℝ) *
        ∑ e ∈ subBoxEdges d N free base, |edgeDiff u e| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hstep : ∀ x ∈ subBox d N free base, ∀ y ∈ subBox d N free base,
      |u x - u y| ^ p ≤ (free.card : ℝ) ^ (p - 1) *
        ∑ k ∈ free, |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p := by
    intro x hx y hy
    rw [abs_sub_comm, sum_interpPath_telescope hx hy u]
    exact (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hp0.le).trans
      (rpow_sum_le_card_mul_sum_rpow free (fun _ _ ↦ abs_nonneg _) hp)
  have hcomm : ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
        ∑ k ∈ free, |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p =
      ∑ k ∈ free, ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
        |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p := by
    have hinner : ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
          ∑ k ∈ free, |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p =
        ∑ x ∈ subBox d N free base, ∑ k ∈ free, ∑ y ∈ subBox d N free base,
          |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    exact hinner.trans Finset.sum_comm
  have h1a : ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base, |u x - u y| ^ p ≤
      ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base, (free.card : ℝ) ^ (p - 1) *
        ∑ k ∈ free, |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p := by
    apply Finset.sum_le_sum; intro x hx
    apply Finset.sum_le_sum; intro y hy
    exact hstep x hx y hy
  have h1b : ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base, (free.card : ℝ) ^ (p - 1) *
        ∑ k ∈ free, |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p =
      (free.card : ℝ) ^ (p - 1) * ∑ k ∈ free,
        ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
          |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p := by
    have hc1 : ∀ x : Fin d → ℤ,
        (∑ y ∈ subBox d N free base, (free.card : ℝ) ^ (p - 1) *
          ∑ k ∈ free, |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p) =
        (free.card : ℝ) ^ (p - 1) * ∑ y ∈ subBox d N free base,
          ∑ k ∈ free, |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p :=
      fun _ ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun x _ ↦ hc1 x, ← Finset.mul_sum, hcomm]
  have h1 := h1a.trans_eq h1b
  have h2a : ∑ k ∈ free, ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
        |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p ≤
      ∑ k ∈ free, (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((subBox d N free base).card : ℝ) *
        ∑ w ∈ (subBox d N free base).filter (fun w ↦ w k < (N : ℤ)),
          |edgeDiff u (w, w + Pi.single k (1 : ℤ))| ^ p) := by
    apply Finset.sum_le_sum
    intro k hk
    exact subBox_coord_step_bound hk hp u
  have h2 : ∑ k ∈ free, ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base,
        |u (interpPath x y (k.val + 1)) - u (interpPath x y k.val)| ^ p ≤
      ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((subBox d N free base).card : ℝ) *
        ∑ e ∈ subBoxEdges d N free base, |edgeDiff u e| ^ p := by
    rw [← Finset.mul_sum] at h2a
    exact h2a.trans (mul_le_mul_of_nonneg_left (sum_forward_edges_le_subBoxEdges u) (by positivity))
  calc
    ∑ x ∈ subBox d N free base, ∑ y ∈ subBox d N free base, |u x - u y| ^ p
      ≤ (free.card : ℝ) ^ (p - 1) * (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
          ((subBox d N free base).card : ℝ) *
          ∑ e ∈ subBoxEdges d N free base, |edgeDiff u e| ^ p) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = (free.card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
          ((subBox d N free base).card : ℝ) *
          ∑ e ∈ subBoxEdges d N free base, |edgeDiff u e| ^ p := by ring

/-- Double-sum $L^p$ Poincaré inequality on the full discrete cube `boxVerts m N`. -/
theorem boxVerts_doubleSum_poincare {m N : ℕ} {p : ℝ} (hp : 1 ≤ p) (u : (Fin m → ℤ) → ℝ) :
    ∑ x ∈ boxVerts m N, ∑ y ∈ boxVerts m N, |u x - u y| ^ p ≤
      (m : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxVerts m N).card : ℝ) *
        ∑ e ∈ boxEdges m N, |edgeDiff u e| ^ p := by
  have h := subBox_doubleSum_poincare (d := m) (N := N) (free := Finset.univ)
    (base := 0) hp u
  simpa [subBox_univ, subBoxEdges_univ] using h

/-- Explicit-mean $L^p$ Poincaré inequality on the discrete cube `boxVerts m N` (`1 ≤ N`, `1 ≤ p`),
with constant `(2 * m ^ (p - 1)) ^ (1 / p)` independent of `N`. -/
theorem boxVerts_poincare_mean {m N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    (u : (Fin m → ℤ) → ℝ) :
    let μ : ℝ := ((boxVerts m N).card : ℝ)⁻¹ * ∑ x ∈ boxVerts m N, u x
    (1 / (N : ℝ)) * finLpNorm (boxVerts m N) p (fun x ↦ u x - μ) ≤
      (2 * (m : ℝ) ^ (p - 1)) ^ (1 / p) * finLpNorm (boxEdges m N) p (edgeDiff u) := by
  intro μ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcardpos : (0 : ℝ) < ((boxVerts m N).card : ℝ) :=
    Nat.cast_pos.mpr (boxVerts_nonempty m N).card_pos
  have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith
  have hE : 0 ≤ ∑ e ∈ boxEdges m N, |edgeDiff u e| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hNp : ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) ≤ 2 * (N : ℝ) ^ p := by
    calc
      ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1)
        ≤ (2 * (N : ℝ)) * (N : ℝ) ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hN1 (Real.rpow_nonneg hNpos.le _)
      _ = 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (p - 1)) := by rw [Real.rpow_one]; ring
      _ = 2 * (N : ℝ) ^ p := by rw [← Real.rpow_add hNpos]; ring_nf
  have hpow : ∑ x ∈ boxVerts m N, |u x - μ| ^ p ≤
      (2 * (m : ℝ) ^ (p - 1)) * (N : ℝ) ^ p * ∑ e ∈ boxEdges m N, |edgeDiff u e| ^ p := by
    have hmean := sum_abs_sub_mean_rpow_le (boxVerts m N) (boxVerts_nonempty m N) hp u
    have hds := boxVerts_doubleSum_poincare (m := m) (N := N) hp u
    have hdiv : ((boxVerts m N).card : ℝ)⁻¹ *
        ((m : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxVerts m N).card : ℝ) *
          ∑ e ∈ boxEdges m N, |edgeDiff u e| ^ p) =
        (m : ℝ) ^ (p - 1) * (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1)) *
          ∑ e ∈ boxEdges m N, |edgeDiff u e| ^ p := by
      field_simp [hcardpos.ne']
    calc
      ∑ x ∈ boxVerts m N, |u x - μ| ^ p
        ≤ ((boxVerts m N).card : ℝ)⁻¹ *
            ∑ x ∈ boxVerts m N, ∑ y ∈ boxVerts m N, |u x - u y| ^ p := hmean
      _ ≤ (m : ℝ) ^ (p - 1) * (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1)) *
            ∑ e ∈ boxEdges m N, |edgeDiff u e| ^ p := by
          rw [← hdiv]
          exact mul_le_mul_of_nonneg_left hds (inv_nonneg.mpr hcardpos.le)
      _ ≤ (m : ℝ) ^ (p - 1) * (2 * (N : ℝ) ^ p) *
            ∑ e ∈ boxEdges m N, |edgeDiff u e| ^ p := by
          gcongr
      _ = (2 * (m : ℝ) ^ (p - 1)) * (N : ℝ) ^ p * ∑ e ∈ boxEdges m N, |edgeDiff u e| ^ p := by
          ring
  have hnorm : finLpNorm (boxVerts m N) p (fun x ↦ u x - μ) ≤
      (2 * (m : ℝ) ^ (p - 1)) ^ (1 / p) * (N : ℝ) * finLpNorm (boxEdges m N) p (edgeDiff u) := by
    have hbase1 : 0 ≤ ∑ x ∈ boxVerts m N, |u x - μ| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hconst : 0 ≤ 2 * (m : ℝ) ^ (p - 1) := by positivity
    have hr := Real.rpow_le_rpow hbase1 hpow (one_div_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (mul_nonneg hconst (Real.rpow_nonneg hNpos.le p)) hE,
      Real.mul_rpow hconst (Real.rpow_nonneg hNpos.le p),
      ← Real.rpow_mul hNpos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
    simpa only [finLpNorm_def, Real.norm_eq_abs] using hr
  calc
    (1 / (N : ℝ)) * finLpNorm (boxVerts m N) p (fun x ↦ u x - μ)
      ≤ (1 / (N : ℝ)) * ((2 * (m : ℝ) ^ (p - 1)) ^ (1 / p) * (N : ℝ) *
          finLpNorm (boxEdges m N) p (edgeDiff u)) :=
        mul_le_mul_of_nonneg_left hnorm (one_div_nonneg.mpr hNpos.le)
    _ = (2 * (m : ℝ) ^ (p - 1)) ^ (1 / p) * finLpNorm (boxEdges m N) p (edgeDiff u) := by
        field_simp [hNpos.ne']

end SubBoxPoincare

end PaperLib.DiscreteBox
