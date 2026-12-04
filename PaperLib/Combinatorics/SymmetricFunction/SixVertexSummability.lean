/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.SixVertexAlgebra
public import PaperLib.Combinatorics.SymmetricFunction.SixVertexDecay
public import PaperLib.Combinatorics.SymmetricFunction.SixVertexRational
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Absolute Summability of Six-Vertex Cauchy Series

This module proves absolute summability for products of six-vertex and dotted six-vertex
partition functions over `ℂ` via strip-potential bounds (`split_triple_summable_of_tail`),
including both single-string series (`Combinatorics.sixVertexFI_FDotI_summable_of_tail`,
`Combinatorics.sixVertexF_GDot_summable_of_tail`) and two-variable product series
(`Combinatorics.sixVertex_singleC_multiDDot_prod_summable_of_tail`,
`Combinatorics.sixVertex_multiC_multiDDot_prod_summable_of_tail`) used in Fubini-type operator
exchange arguments.

All declarations depend only on standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Combinatorics

open VertexModel

/-! ### 1. Strip-potential summability for four-block partition function products -/

section StripSummability

private theorem prod4_le_prod4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha1 : 0 ≤ a₁) (hb1 : a₁ ≤ b₁) (ha2 : 0 ≤ a₂) (hb2 : a₂ ≤ b₂)
    (ha3 : 0 ≤ a₃) (hb3 : a₃ ≤ b₃) (ha4 : 0 ≤ a₄) (hb4 : a₄ ≤ b₄) :
    a₁ * a₂ * a₃ * a₄ ≤ b₁ * b₂ * b₃ * b₄ :=
  mul_le_mul (mul_le_mul (mul_le_mul hb1 hb2 ha2 (le_trans ha1 hb1))
      hb3 ha3 (mul_nonneg (le_trans ha1 hb1) (le_trans ha2 hb2)))
    hb4 ha4 (mul_nonneg (mul_nonneg (le_trans ha1 hb1) (le_trans ha2 hb2)) (le_trans ha3 hb3))

private theorem colTower_conserving_eq {K : Type*} [Semiring K] {w : VertexWeights 2 K}
    (hc : w.IsConserving) {M : ℕ} {a b : Fin M → Fin 2} {x : Fin M → K} {z₀ : K} {i k : Fin 2}
    (hne : colTowerWeight w a b x z₀ i k ≠ 0) :
    (i : ℕ) + ∑ r, (a r : ℕ) = (k : ℕ) + ∑ r, (b r : ℕ) := by
  by_contra h; exact hne (colTowerWeight_eq_zero_of_ne hc a b x z₀ h)

private theorem colTowerWeight_potential_eq {K : Type*} [Field K]
    {w : VertexWeights 2 K} (hc : w.IsConserving) :
    ∀ {N : ℕ} (a b : Fin N → Fin 2) (x : Fin N → K) (z₀ : K) (i k : Fin 2),
      colTowerWeight w a b x z₀ i k ≠ 0 →
      ∃ vsum : ℕ,
        (∑ r : Fin N, (N - r.1) * (a r : ℕ)) + max N 1 * (i : ℕ) =
          (∑ r : Fin N, (N - r.1) * (b r : ℕ)) + (k : ℕ) + vsum ∧
        (vsum = 0 → i = 0 → k = 0 → a = b) := by
  intro N; induction N with
  | zero =>
    intro a b x z₀ i k hne; rw [colTowerWeight_zero] at hne
    have hik : i = k := by by_contra h; exact hne (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
    exact ⟨0, by simp [hik], fun _ _ _ ↦ Subsingleton.elim a b⟩
  | succ N ih =>
    intro a b x z₀ i k hne; rw [colTowerWeight_succ] at hne
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hcons := hc.add_eq_of_ne_zero (left_ne_zero_of_mul hu)
    obtain ⟨vsum', heq', hzero'⟩ := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ u k
      (right_ne_zero_of_mul hu)
    have hsum : ∀ c : Fin (N + 1) → Fin 2, ∑ r, (N + 1 - r.1) * (c r : ℕ) =
        (N + 1) * (c 0 : ℕ) + ∑ r, (N - r.1) * ((c ∘ Fin.succ) r : ℕ) := fun c ↦ by
      rw [Fin.sum_univ_succ]; simp [Nat.succ_sub_succ_eq_sub]
    cases N with
    | zero =>
      refine ⟨vsum', ?_, fun hv hi hk ↦ ?_⟩
      · rw [hsum a, hsum b]; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          zero_add, one_mul, max_self, Nat.max_eq_right (Nat.zero_le 1)] at heq' ⊢; omega
      · subst hi hk; simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, max_eq_right,
          Nat.zero_le, one_mul, Fin.val_zero, add_zero] at heq'
        have hu0 : u = 0 := Fin.ext (by omega)
        rw [hu0] at hcons; simp only [Fin.val_zero, zero_add] at hcons
        funext r; rw [Fin.eq_zero r]; exact Fin.ext (by omega)
    | succ N =>
      refine ⟨(u : ℕ) + vsum', ?_, fun hv hi hk ↦ ?_⟩
      · rw [Nat.max_eq_left (by omega), hsum a, hsum b]; rw [Nat.max_eq_left (by omega)] at heq'
        have hmul : (N + 2) * (i : ℕ) + (N + 2) * (a 0 : ℕ) =
            (N + 2) * (u : ℕ) + (N + 2) * (b 0 : ℕ) := by rw [← Nat.mul_add, ← Nat.mul_add, hcons]
        have : (N + 2) * (u : ℕ) = (N + 1) * (u : ℕ) + (u : ℕ) := by ring
        linarith
      · subst hi hk; have hu0 : u = 0 := Fin.ext (by omega)
        exact funext (Fin.cases (Fin.ext (by omega))
          fun r ↦ congr_fun (hzero' (by omega) hu0 rfl) r)

private noncomputable def splitPotential {N₁ N₂ M₁ M₂ : ℕ}
    (u₁ : Fin N₁ → Fin 2) (u₂ : Fin N₂ → Fin 2)
    (v₁ : Fin M₁ → Fin 2) (v₂ : Fin M₂ → Fin 2) : ℕ :=
  ((N₁ + N₂) * (N₁ + N₂) + (M₁ + M₂) * (M₁ + M₂) + 1) *
      ((∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ))) +
    ((∑ r, (N₁ + N₂ - r.1) * (u₁ r : ℕ)) + (∑ r, (N₂ - r.1) * (u₂ r : ℕ)) +
      ((∑ s, (s.1 + 1) * (1 - (v₁ s : ℕ))) + (∑ s, (M₁ + s.1 + 1) * (1 - (v₂ s : ℕ)))))

private theorem splitPotential_lt_of_step {N₁ N₂ M₁ M₂ : ℕ} {q : ℂ}
    {x₁ : Fin N₁ → ℂ} {x₂ : Fin N₂ → ℂ} {y₁' : Fin M₁ → ℂ} {y₂' : Fin M₂ → ℂ} {z₀ : ℂ}
    {u₁ u₁' : Fin N₁ → Fin 2} {u₂ u₂' : Fin N₂ → Fin 2}
    {v₁ v₁' : Fin M₁ → Fin 2} {v₂ v₂' : Fin M₂ → Fin 2} {u₀ s₀ v₀ : Fin 2}
    (h1 : colTowerWeight (sixVertexWeights q) u₁ u₁' x₁ z₀ 0 u₀ ≠ 0)
    (h2 : colTowerWeight (sixVertexWeights q) u₂ u₂' x₂ z₀ u₀ s₀ ≠ 0)
    (h3 : colTowerWeight (sixVertexDotWeights q) v₁ v₁' y₁' z₀ s₀ v₀ ≠ 0)
    (h4 : colTowerWeight (sixVertexDotWeights q) v₂ v₂' y₂' z₀ v₀ 0 ≠ 0)
    (hne : ¬(s₀ = 0 ∧ u₁' = u₁ ∧ u₂' = u₂ ∧ v₁' = v₁ ∧ v₂' = v₂)) :
    splitPotential u₁' u₂' v₁' v₂' < splitPotential u₁ u₂ v₁ v₂ := by
  have hc := sixVertexWeights_isConserving q; have hcd := sixVertexDotWeights_isConserving q
  have hcon1 : (∑ r, (u₁ r : ℕ)) = (u₀ : ℕ) + ∑ r, (u₁' r : ℕ) := by
    simpa only [Fin.val_zero, zero_add] using colTower_conserving_eq hc h1
  have hcon2 := colTower_conserving_eq hc h2
  have hcon3 := colTower_conserving_eq hcd h3
  have hcon4 : (v₀ : ℕ) + ∑ s, (v₂ s : ℕ) = ∑ s, (v₂' s : ℕ) := by
    simpa only [Fin.val_zero, zero_add] using colTower_conserving_eq hcd h4
  have hle1 : ∀ {K' : ℕ} (B : ℕ) (f g : Fin K' → ℕ),
      (∀ i, f i ≤ B ∧ g i ≤ 1) → ∑ i, f i * g i ≤ K' * B := fun {K'} B f g hfg ↦ by
    calc ∑ i, f i * g i ≤ ∑ _i, B := Finset.sum_le_sum fun i _ ↦
          le_trans (Nat.mul_le_mul_left _ (hfg i).2) (by rw [mul_one]; exact (hfg i).1)
      _ = K' * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm]
  have hphi_bound : ∀ (a₁ : Fin N₁ → Fin 2) (a₂ : Fin N₂ → Fin 2)
      (b₁ : Fin M₁ → Fin 2) (b₂ : Fin M₂ → Fin 2),
      (∑ r, (N₁ + N₂ - r.1) * (a₁ r : ℕ)) + (∑ r, (N₂ - r.1) * (a₂ r : ℕ)) +
        ((∑ s, (s.1 + 1) * (1 - (b₁ s : ℕ))) + (∑ s, (M₁ + s.1 + 1) * (1 - (b₂ s : ℕ)))) ≤
      (N₁ + N₂) * (N₁ + N₂) + (M₁ + M₂) * (M₁ + M₂) := fun a₁ a₂ b₁ b₂ ↦ by
    have := hle1 (N₁ + N₂) (fun r ↦ N₁ + N₂ - r.1) (fun r ↦ a₁ r) fun r ↦ ⟨by omega, by omega⟩
    have := hle1 (N₁ + N₂) (fun r ↦ N₂ - r.1) (fun r ↦ a₂ r) fun r ↦ ⟨by omega, by omega⟩
    have := hle1 (M₁ + M₂) (fun s ↦ s.1 + 1) (fun s ↦ 1 - (b₁ s : ℕ)) fun s ↦ ⟨by omega, by omega⟩
    have := hle1 (M₁ + M₂) (fun s ↦ M₁ + s.1 + 1) (fun s ↦ 1 - (b₂ s : ℕ))
      fun s ↦ ⟨by omega, by omega⟩
    nlinarith
  by_cases hs0 : s₀ = 0
  · subst hs0
    obtain ⟨vs1, heq1, hz1⟩ := colTowerWeight_potential_eq hc u₁ u₁' x₁ z₀ 0 u₀ h1
    obtain ⟨vs2, heq2, hz2⟩ := colTowerWeight_potential_eq hc u₂ u₂' x₂ z₀ u₀ 0 h2
    obtain ⟨vs3, heq3, hz3⟩ := colTowerWeight_potential_eq hcd v₁ v₁' y₁' z₀ 0 v₀ h3
    obtain ⟨vs4, heq4, hz4⟩ := colTowerWeight_potential_eq hcd v₂ v₂' y₂' z₀ v₀ 0 h4
    have hu_shift : ∀ a : Fin N₁ → Fin 2, ∑ r, (N₁ + N₂ - r.1) * (a r : ℕ) =
        (∑ r, (N₁ - r.1) * (a r : ℕ)) + N₂ * (∑ r, (a r : ℕ)) := fun a ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Nat.sub_add_comm (Nat.le_of_lt r.2)]; ring
    have hu_eq : (∑ r, (u₁' r : ℕ)) + (∑ r, (u₂' r : ℕ)) =
        (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ)) := by simp only [Fin.val_zero] at hcon2; omega
    have hu_sum_ge : (∑ r, (N₁ + N₂ - r.1) * (u₁' r : ℕ)) + (∑ r, (N₂ - r.1) * (u₂' r : ℕ)) +
        ((u₀ : ℕ) + vs1 + vs2) =
        (∑ r, (N₁ + N₂ - r.1) * (u₁ r : ℕ)) + (∑ r, (N₂ - r.1) * (u₂ r : ℕ)) := by
      rw [hu_shift u₁, hu_shift u₁', hcon1]
      cases N₂ with
      | zero =>
        rw [colTowerWeight_zero] at h2
        have hu0 : u₀ = 0 := by
          by_contra hne0; exact h2 (ite_eq_right_iff.mpr fun h' ↦ absurd h' hne0)
        subst hu0; simp only [Fin.val_zero, mul_zero, add_zero, Finset.univ_eq_empty,
          Finset.sum_empty, zero_add] at heq1 heq2 ⊢; omega
      | succ N₂ =>
        rw [Nat.max_eq_left (by omega)] at heq2
        simp only [Fin.val_zero, mul_zero, add_zero] at heq1 heq2; linarith
    have hv_rel : ∀ {K' : ℕ} (c : ℕ) (a : Fin K' → Fin 2),
        (∑ s : Fin K', (c + s.1 + 1) * (1 - (a s : ℕ))) + (c + K' + 1) * (∑ s : Fin K', (a s : ℕ)) =
          (∑ s : Fin K', (c + s.1 + 1)) + ∑ s : Fin K', (K' - s.1) * (a s : ℕ) := fun {K'} c a ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : s.1 ≤ K' := Nat.le_of_lt s.2; have ha : (a s : ℕ) ≤ 1 := by omega
      calc (c + s.1 + 1) * (1 - (a s : ℕ)) + (c + K' + 1) * (a s : ℕ)
          = (c + s.1 + 1) * (1 - (a s : ℕ) + (a s : ℕ)) + (K' - s.1) * (a s : ℕ) := by
            rw [show c + K' + 1 = (K' - s.1) + (c + s.1 + 1) from by omega]; ring
        _ = (c + s.1 + 1) + (K' - s.1) * (a s : ℕ) := by
            rw [show 1 - (a s : ℕ) + (a s : ℕ) = 1 from by omega, mul_one]
    have hv_sum_ge : (∑ s, (s.1 + 1) * (1 - (v₁' s : ℕ))) +
        (∑ s, (M₁ + s.1 + 1) * (1 - (v₂' s : ℕ))) + ((v₀ : ℕ) + vs3 + vs4) =
        (∑ s, (s.1 + 1) * (1 - (v₁ s : ℕ))) + (∑ s, (M₁ + s.1 + 1) * (1 - (v₂ s : ℕ))) := by
      have hv1 := hv_rel 0 v₁; have hv1' := hv_rel 0 v₁'
      have hv2 := hv_rel M₁ v₂; have hv2' := hv_rel M₁ v₂'
      simp only [zero_add] at hv1 hv1'; simp only [Fin.val_zero, zero_add] at hcon3
      cases M₂ with
      | zero =>
        rw [colTowerWeight_zero] at h4
        have hv0 : v₀ = 0 := by
          by_contra hne0; exact h4 (ite_eq_right_iff.mpr fun h' ↦ absurd h' hne0)
        subst hv0; simp only [Fin.val_zero, zero_add] at hcon3
        have : (M₁ + 1) * ∑ s, (v₁ s : ℕ) = (M₁ + 1) * ∑ s, (v₁' s : ℕ) :=
          congrArg ((M₁ + 1) * ·) hcon3
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero,
          Fin.val_zero, zero_add] at hv2 hv2' heq3 heq4 ⊢; linarith
      | succ M₂ =>
        rw [Nat.max_eq_left (by omega)] at heq4
        have : (M₁ + 1) * ∑ s, (v₁ s : ℕ) =
            (M₁ + 1) * (v₀ : ℕ) + (M₁ + 1) * ∑ s, (v₁' s : ℕ) := by rw [← Nat.mul_add, hcon3]
        have : (M₁ + (M₂ + 1) + 1) * (v₀ : ℕ) + (M₁ + (M₂ + 1) + 1) * ∑ s, (v₂ s : ℕ) =
            (M₁ + (M₂ + 1) + 1) * ∑ s, (v₂' s : ℕ) := by rw [← Nat.mul_add, hcon4]
        have : (M₁ + 1) * (v₀ : ℕ) = M₁ * (v₀ : ℕ) + (v₀ : ℕ) := by ring
        have : (M₁ + (M₂ + 1) + 1) * (v₀ : ℕ) =
            M₁ * (v₀ : ℕ) + (M₂ + 1) * (v₀ : ℕ) + (v₀ : ℕ) := by ring
        simp only [Fin.val_zero, mul_zero, add_zero] at heq3 heq4; linarith
    have hstrict : 0 < (u₀ : ℕ) + vs1 + vs2 + ((v₀ : ℕ) + vs3 + vs4) := by
      by_contra h0
      exact hne ⟨rfl, (hz1 (by omega) rfl (Fin.ext (by omega))).symm,
        (hz2 (by omega) (Fin.ext (by omega)) rfl).symm,
        (hz3 (by omega) rfl (Fin.ext (by omega))).symm,
        (hz4 (by omega) (Fin.ext (by omega)) rfl).symm⟩
    dsimp [splitPotential]; rw [hu_eq]; linarith
  · have hs1 : (s₀ : ℕ) = 1 := by
      have := s₀.2; have : (s₀ : ℕ) ≠ 0 := fun h ↦ hs0 (Fin.ext h); omega
    have hu_lt : (∑ r, (u₁' r : ℕ)) + (∑ r, (u₂' r : ℕ)) + 1 ≤
        (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ)) := by omega
    have hb' := hphi_bound u₁' u₂' v₁' v₂'
    dsimp [splitPotential]
    set C : ℕ := (N₁ + N₂) * (N₁ + N₂) + (M₁ + M₂) * (M₁ + M₂) + 1
    have hmul : C * ((∑ r, (u₁' r : ℕ)) + (∑ r, (u₂' r : ℕ)) + 1) ≤
        C * ((∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ))) := Nat.mul_le_mul_left C hu_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega

private theorem multiRowFinOp_zero_eq {d M : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights d K) (b : Fin d) (a : Fin M → Fin d) (x : Fin M → K)
    (z : Fin 0 → K) (bot top : Fin 0 → Fin d) :
    w.multiRowFinOp 0 b a x z bot top = if a = fun _ ↦ b then 1 else 0 := by
  induction M with
  | zero =>
    rw [VertexWeights.multiRowFinOp_zero, Matrix.one_apply]
    simp [Subsingleton.elim bot top, Subsingleton.elim a (fun _ ↦ b)]
  | succ M ih =>
    have hbot : bot = default := Subsingleton.elim _ _
    rw [hbot] at ih ⊢
    rw [VertexWeights.multiRowFinOp_succ, Matrix.mul_apply, Fintype.sum_unique,
      VertexWeights.rowOp_apply, VertexWeights.rowWeight_zero, ih (a ∘ Fin.succ)]
    by_cases h1 : a 0 = b <;> by_cases h2 : a ∘ Fin.succ = fun _ ↦ b
    · have ha : a = fun _ ↦ b := funext (Fin.cases h1 fun r ↦ congr_fun h2 r)
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ha).elim, mul_one]
    · have ha : a ≠ fun _ ↦ b := fun h ↦ h2 (funext fun r ↦ congr_fun h r.succ)
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (ha h).elim, mul_zero]
    · have ha : a ≠ fun _ ↦ b := fun h ↦ h1 (congr_fun h 0)
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
        ite_eq_right_iff.mpr fun h ↦ (ha h).elim, zero_mul]
    · have ha : a ≠ fun _ ↦ b := fun h ↦ h1 (congr_fun h 0)
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (ha h).elim, zero_mul]

private def tailTripleEquiv (d : ℕ) :
    (Fin 2 × Fin 2 × Fin 2) × ((Fin d → Fin 2) × (Fin d → Fin 2) × (Fin d → Fin 2)) ≃
      (Fin (d + 1) → Fin 2) × (Fin (d + 1) → Fin 2) × (Fin (d + 1) → Fin 2) :=
  ⟨fun p ↦ (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2.1 p.2.2.1, Fin.cons p.1.2.2 p.2.2.2),
   fun a ↦ ((a.1 0, a.2.1 0, a.2.2 0), (a.1 ∘ Fin.succ, a.2.1 ∘ Fin.succ, a.2.2 ∘ Fin.succ)),
   fun _ ↦ Prod.ext (Prod.ext rfl (Prod.ext rfl rfl))
     (Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))),
   fun _ ↦ Prod.ext (funext (Fin.cases rfl fun _ ↦ rfl))
     (Prod.ext (funext (Fin.cases rfl fun _ ↦ rfl)) (funext (Fin.cases rfl fun _ ↦ rfl)))⟩

private theorem sum_tailTripleEquiv (d : ℕ)
    (g : (Fin (d + 1) → Fin 2) → (Fin (d + 1) → Fin 2) → (Fin (d + 1) → Fin 2) → ℝ) :
    (∑ a₁, ∑ a₂, ∑ a₃, g a₁ a₂ a₃) =
      ∑ b : Fin 2 × Fin 2 × Fin 2,
        ∑ a : (Fin d → Fin 2) × (Fin d → Fin 2) × (Fin d → Fin 2),
          g (Fin.cons b.1 a.1) (Fin.cons b.2.1 a.2.1) (Fin.cons b.2.2 a.2.2) := by
  have hL : (∑ a₁, ∑ a₂, ∑ a₃, g a₁ a₂ a₃) =
      ∑ y : (Fin (d + 1) → Fin 2) × (Fin (d + 1) → Fin 2) × (Fin (d + 1) → Fin 2),
        g y.1 y.2.1 y.2.2 := by
    rw [Fintype.sum_prod_type (fun y : (Fin (d + 1) → Fin 2) ×
        ((Fin (d + 1) → Fin 2) × (Fin (d + 1) → Fin 2)) ↦ g y.1 y.2.1 y.2.2)]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    exact (Fintype.sum_prod_type (fun y : (Fin (d + 1) → Fin 2) × (Fin (d + 1) → Fin 2) ↦
      g a₁ y.1 y.2)).symm
  have hR : (∑ b : Fin 2 × Fin 2 × Fin 2,
        ∑ a : (Fin d → Fin 2) × (Fin d → Fin 2) × (Fin d → Fin 2),
          g (Fin.cons b.1 a.1) (Fin.cons b.2.1 a.2.1) (Fin.cons b.2.2 a.2.2)) =
      ∑ t : (Fin 2 × Fin 2 × Fin 2) ×
        ((Fin d → Fin 2) × (Fin d → Fin 2) × (Fin d → Fin 2)),
          g (Fin.cons t.1.1 t.2.1) (Fin.cons t.1.2.1 t.2.2.1) (Fin.cons t.1.2.2 t.2.2.2) :=
    (Fintype.sum_prod_type (fun t : (Fin 2 × Fin 2 × Fin 2) ×
        ((Fin d → Fin 2) × (Fin d → Fin 2) × (Fin d → Fin 2)) ↦
          g (Fin.cons t.1.1 t.2.1) (Fin.cons t.1.2.1 t.2.2.1) (Fin.cons t.1.2.2 t.2.2.2))).symm
  rw [hL, hR]
  exact (Fintype.sum_equiv (tailTripleEquiv d) _ _ (fun _ ↦ rfl)).symm

private theorem fin2_inv_sum {K' : ℕ} (v : Fin K' → Fin 2) :
    ∑ s, (1 - (v s : ℕ)) + ∑ s, (v s : ℕ) = K' := by
  rw [← Finset.sum_add_distrib]
  calc ∑ s, (1 - (v s : ℕ) + (v s : ℕ)) = ∑ _s, 1 :=
        Finset.sum_congr rfl fun s _ ↦ by have := (v s).2; omega
    _ = K' := by simp

private noncomputable def splitTailNormSum {N₁ N₂ M₁ M₂ : ℕ} (q : ℂ)
    (x₁ : Fin N₁ → ℂ) (x₂ : Fin N₂ → ℂ) (y₁' : Fin M₁ → ℂ) (y₂' : Fin M₂ → ℂ)
    (z : ℕ → ℂ) (m d : ℕ)
    (u₁ : Fin N₁ → Fin 2) (u₂ : Fin N₂ → Fin 2)
    (v₁ : Fin M₁ → Fin 2) (v₂ : Fin M₂ → Fin 2) : ℝ :=
  ∑ a₁ : Fin d → Fin 2, ∑ a₂ : Fin d → Fin 2, ∑ a₃ : Fin d → Fin 2,
    ‖(sixVertexWeights q).multiRowFinOp d 0 u₁ x₁ (fun k ↦ z (m + k.1)) (fun _ ↦ 0) a₁‖ *
    ‖(sixVertexWeights q).multiRowFinOp d 0 u₂ x₂ (fun k ↦ z (m + k.1)) a₁ a₂‖ *
    ‖(sixVertexDotWeights q).multiRowFinOp d 1 v₁ y₁' (fun k ↦ z (m + k.1)) a₂ a₃‖ *
    ‖(sixVertexDotWeights q).multiRowFinOp d 1 v₂ y₂' (fun k ↦ z (m + k.1)) a₃ (fun _ ↦ 0)‖

private theorem splitTailNormSum_zero_le {N₁ N₂ M₁ M₂ : ℕ} (q : ℂ)
    (x₁ : Fin N₁ → ℂ) (x₂ : Fin N₂ → ℂ) (y₁' : Fin M₁ → ℂ) (y₂' : Fin M₂ → ℂ)
    (z : ℕ → ℂ) (m : ℕ) (u₁ : Fin N₁ → Fin 2) (u₂ : Fin N₂ → Fin 2)
    (v₁ : Fin M₁ → Fin 2) (v₂ : Fin M₂ → Fin 2) :
    splitTailNormSum q x₁ x₂ y₁' y₂' z m 0 u₁ u₂ v₁ v₂ ≤ 1 := by
  dsimp [splitTailNormSum]; simp only [Fintype.sum_unique, multiRowFinOp_zero_eq]
  have h1 : ∀ {K' : ℕ} (a b : Fin K' → Fin 2), ‖if a = b then (1 : ℂ) else 0‖ ≤ (1 : ℝ) :=
    fun a b ↦ by split_ifs <;> simp
  exact le_trans (prod4_le_prod4 (norm_nonneg _) (h1 _ _) (norm_nonneg _) (h1 _ _)
    (norm_nonneg _) (h1 _ _) (norm_nonneg _) (h1 _ _)) (by norm_num)

private theorem colTower_row0_zero {K' : ℕ} (q : ℂ) (x : Fin K' → ℂ) (z₀ : ℂ)
    (c : Fin K' → Fin 2) (k : Fin 2) :
    colTowerWeight (sixVertexWeights q) (fun _ ↦ 0) c x z₀ 0 k =
      if k = 0 ∧ c = fun _ ↦ 0 then 1 else 0 := by
  by_cases hkc : k = 0 ∧ c = fun _ ↦ 0
  · rcases hkc with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte,
      colTowerWeight_diag_bot_top_zero (n := 1) (sixVertexWeights_isConserving q),
      sixVertexWeights_0000, Finset.prod_const_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkc]
    refine colTowerWeight_eq_zero_of_ne (sixVertexWeights_isConserving q) _ c _ _ ?_
    simp only [Fin.val_zero, Finset.sum_const_zero, add_zero]
    intro h0; apply hkc; refine ⟨Fin.ext (by omega), funext fun r ↦ Fin.ext ?_⟩
    exact Finset.sum_eq_zero_iff.mp (by omega : ∑ r', (c r' : ℕ) = 0) r (Finset.mem_univ r)

private theorem colTower_row0_one {K' : ℕ} (q : ℂ) (y' : Fin K' → ℂ) (z₀ : ℂ)
    (c : Fin K' → Fin 2) (i : Fin 2) :
    colTowerWeight (sixVertexDotWeights q) (fun _ ↦ 1) c y' z₀ i 0 =
      if i = 0 ∧ c = fun _ ↦ 1 then 1 else 0 := by
  by_cases hic : i = 0 ∧ c = fun _ ↦ 1
  · rcases hic with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte,
      colTowerWeight_diag_bot_top_zero (n := 1) (sixVertexDotWeights_isConserving q),
      sixVertexDotWeights_0101, Finset.prod_const_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hic]
    refine colTowerWeight_eq_zero_of_ne (sixVertexDotWeights_isConserving q) _ c _ _ ?_
    have hle : ∑ s : Fin K', (c s : ℕ) ≤ ∑ _s : Fin K', 1 :=
      Finset.sum_le_sum fun s _ ↦ by have := (c s).2; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Fin.val_zero, Fin.val_one, zero_add] at hle ⊢
    intro h1; apply hic; refine ⟨Fin.ext (by omega), funext fun s ↦ Fin.ext ?_⟩
    by_contra hs1
    have hlt : ∑ s' : Fin K', (c s' : ℕ) < ∑ _s' : Fin K', 1 :=
      Finset.sum_lt_sum (fun s' _ ↦ by omega) ⟨s, Finset.mem_univ s, by have := (c s).2; omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega

private theorem splitTailNormSum_pot_zero {N₁ N₂ M₁ M₂ : ℕ} (q : ℂ)
    (x₁ : Fin N₁ → ℂ) (x₂ : Fin N₂ → ℂ) (y₁' : Fin M₁ → ℂ) (y₂' : Fin M₂ → ℂ)
    (z : ℕ → ℂ) (m d : ℕ) :
    splitTailNormSum q x₁ x₂ y₁' y₂' z m d
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  induction d generalizing m with
  | zero =>
    dsimp [splitTailNormSum]
    simp only [Fintype.sum_unique, multiRowFinOp_zero_eq, ↓reduceIte, norm_one, mul_one]
  | succ d ih =>
    let e := tailTripleEquiv d
    have hz : ((fun k : Fin (d + 1) ↦ z (m + k.1)) ∘ Fin.succ) = fun k : Fin d ↦ z (m + 1 + k.1) :=
      funext fun k ↦ congrArg z (by simp only [Fin.val_succ]; omega)
    have hcomp : ∀ x₀ (x' : Fin d → Fin 2), (Fin.cons x₀ x' ∘ Fin.succ) = x' :=
      fun _ _ ↦ funext fun _ ↦ rfl
    have hf1 : ∀ b₀ a₁', (sixVertexWeights q).multiRowFinOp (d + 1) 0 (fun _ ↦ 0) x₁
        (fun k ↦ z (m + k.1)) (fun _ ↦ 0) (Fin.cons b₀ a₁') =
        if b₀ = 0 then (sixVertexWeights q).multiRowFinOp d 0 (fun _ ↦ 0) x₁
          (fun k ↦ z (m + 1 + k.1)) (fun _ ↦ 0) a₁' else 0 := fun b₀ a₁' ↦ by
      rw [multiRowFinOp_col_succ]
      simp only [Fin.val_zero, add_zero, Fin.cons_zero, hcomp, colTower_row0_zero, hz,
        show ((fun _ : Fin (d + 1) ↦ (0 : Fin 2)) ∘ Fin.succ) = fun _ ↦ 0 from rfl]
      by_cases hb : b₀ = 0
      · subst hb
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, true_and, ite_mul, one_mul,
          zero_mul]
      · simp [hb]
    have hf2 : ∀ s₀ a₁' a₂', (sixVertexWeights q).multiRowFinOp (d + 1) 0 (fun _ ↦ 0) x₂
        (fun k ↦ z (m + k.1)) (Fin.cons 0 a₁') (Fin.cons s₀ a₂') =
        if s₀ = 0 then (sixVertexWeights q).multiRowFinOp d 0 (fun _ ↦ 0) x₂
          (fun k ↦ z (m + 1 + k.1)) a₁' a₂' else 0 := fun s₀ a₁' a₂' ↦ by
      rw [multiRowFinOp_col_succ]
      simp only [Fin.val_zero, add_zero, Fin.cons_zero, hcomp, colTower_row0_zero, hz]
      by_cases hs : s₀ = 0
      · subst hs
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, true_and, ite_mul, one_mul,
          zero_mul]
      · simp [hs]
    have hf4 : ∀ v₀ a₃', (sixVertexDotWeights q).multiRowFinOp (d + 1) 1 (fun _ ↦ 1) y₂'
        (fun k ↦ z (m + k.1)) (Fin.cons v₀ a₃') (fun _ ↦ 0) =
        if v₀ = 0 then (sixVertexDotWeights q).multiRowFinOp d 1 (fun _ ↦ 1) y₂'
          (fun k ↦ z (m + 1 + k.1)) a₃' (fun _ ↦ 0) else 0 := fun v₀ a₃' ↦ by
      rw [multiRowFinOp_col_succ]
      simp only [Fin.val_zero, add_zero, Fin.cons_zero, hcomp, colTower_row0_one, hz,
        show ((fun _ : Fin (d + 1) ↦ (0 : Fin 2)) ∘ Fin.succ) = fun _ ↦ 0 from rfl]
      by_cases hv : v₀ = 0
      · subst hv
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, true_and, ite_mul, one_mul,
          zero_mul]
      · simp [hv]
    have hf3 : ∀ a₂' a₃', (sixVertexDotWeights q).multiRowFinOp (d + 1) 1 (fun _ ↦ 1) y₁'
        (fun k ↦ z (m + k.1)) (Fin.cons 0 a₂') (Fin.cons 0 a₃') =
        (sixVertexDotWeights q).multiRowFinOp d 1 (fun _ ↦ 1) y₁'
          (fun k ↦ z (m + 1 + k.1)) a₂' a₃' := fun a₂' a₃' ↦ by
      rw [multiRowFinOp_col_succ]
      simp only [Fin.val_zero, add_zero, Fin.cons_zero, hcomp, colTower_row0_one, hz,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, true_and, ite_mul, one_mul, zero_mul]
    dsimp only [splitTailNormSum]
    rw [sum_tailTripleEquiv d]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two, hf1, hf2, hf4, hf3]
    simp only [↓reduceIte, one_ne_zero, norm_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact ih (m + 1)

private theorem splitTailNormSum_succ_le {N₁ N₂ M₁ M₂ : ℕ} (q : ℂ)
    (x₁ : Fin N₁ → ℂ) (x₂ : Fin N₂ → ℂ) (y₁' : Fin M₁ → ℂ) (y₂' : Fin M₂ → ℂ)
    (z : ℕ → ℂ) (m d : ℕ)
    (u₁ : Fin N₁ → Fin 2) (u₂ : Fin N₂ → Fin 2)
    (v₁ : Fin M₁ → Fin 2) (v₂ : Fin M₂ → Fin 2) :
    splitTailNormSum q x₁ x₂ y₁' y₂' z m (d + 1) u₁ u₂ v₁ v₂ ≤
      ∑ t : (Fin 2 × Fin 2 × Fin 2) × (Fin N₁ → Fin 2) × (Fin N₂ → Fin 2) ×
          (Fin M₁ → Fin 2) × (Fin M₂ → Fin 2),
        ‖colTowerWeight (sixVertexWeights q) u₁ t.2.1 x₁ (z m) 0 t.1.1‖ *
        ‖colTowerWeight (sixVertexWeights q) u₂ t.2.2.1 x₂ (z m) t.1.1 t.1.2.1‖ *
        ‖colTowerWeight (sixVertexDotWeights q) v₁ t.2.2.2.1 y₁' (z m) t.1.2.1 t.1.2.2‖ *
        ‖colTowerWeight (sixVertexDotWeights q) v₂ t.2.2.2.2 y₂' (z m) t.1.2.2 0‖ *
        splitTailNormSum q x₁ x₂ y₁' y₂' z (m + 1) d t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  let B := Fin 2 × Fin 2 × Fin 2
  let A := (Fin d → Fin 2) × (Fin d → Fin 2) × (Fin d → Fin 2)
  let U := (Fin N₁ → Fin 2) × (Fin N₂ → Fin 2) × (Fin M₁ → Fin 2) × (Fin M₂ → Fin 2)
  let e := tailTripleEquiv d
  have hz : ((fun k : Fin (d + 1) ↦ z (m + k.1)) ∘ Fin.succ) = fun k : Fin d ↦ z (m + 1 + k.1) :=
    funext fun k ↦ congrArg z (by simp only [Fin.val_succ]; omega)
  have hcomp : ∀ x₀ (x' : Fin d → Fin 2), (Fin.cons x₀ x' ∘ Fin.succ) = x' :=
    fun _ _ ↦ funext fun _ ↦ rfl
  have hstep_bd : ∀ {K' : ℕ} (w : VertexWeights 2 ℂ) (b : Fin 2) (u : Fin K' → Fin 2)
      (x : Fin K' → ℂ) (bot top : Fin (d + 1) → Fin 2),
      ‖w.multiRowFinOp (d + 1) b u x (fun k ↦ z (m + k.1)) bot top‖ ≤
        ∑ u' : Fin K' → Fin 2, ‖colTowerWeight w u u' x (z m) (bot 0) (top 0)‖ *
          ‖w.multiRowFinOp d b u' x (fun k ↦ z (m + 1 + k.1))
            (bot ∘ Fin.succ) (top ∘ Fin.succ)‖ := fun {K'} w b u x bot top ↦ by
    rw [multiRowFinOp_col_succ]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u' _ ↦ ?_)
    simp only [Fin.val_zero, add_zero, hz, norm_mul]; rfl
  let W : B → U → ℝ := fun b u ↦
    ‖colTowerWeight (sixVertexWeights q) u₁ u.1 x₁ (z m) 0 b.1‖ *
    ‖colTowerWeight (sixVertexWeights q) u₂ u.2.1 x₂ (z m) b.1 b.2.1‖ *
    ‖colTowerWeight (sixVertexDotWeights q) v₁ u.2.2.1 y₁' (z m) b.2.1 b.2.2‖ *
    ‖colTowerWeight (sixVertexDotWeights q) v₂ u.2.2.2 y₂' (z m) b.2.2 0‖
  let H : A → U → ℝ := fun a u ↦
    ‖(sixVertexWeights q).multiRowFinOp d 0 u.1 x₁ (fun k ↦ z (m + 1 + k.1)) (fun _ ↦ 0) a.1‖ *
    ‖(sixVertexWeights q).multiRowFinOp d 0 u.2.1 x₂ (fun k ↦ z (m + 1 + k.1)) a.1 a.2.1‖ *
    ‖(sixVertexDotWeights q).multiRowFinOp d 1 u.2.2.1 y₁'
      (fun k ↦ z (m + 1 + k.1)) a.2.1 a.2.2‖ *
    ‖(sixVertexDotWeights q).multiRowFinOp d 1 u.2.2.2 y₂'
      (fun k ↦ z (m + 1 + k.1)) a.2.2 (fun _ ↦ 0)‖
  have hterm : ∀ b : B, ∀ a : A,
      ‖(sixVertexWeights q).multiRowFinOp (d + 1) 0 u₁ x₁
          (fun k ↦ z (m + k.1)) (fun _ ↦ 0) (Fin.cons b.1 a.1)‖ *
      ‖(sixVertexWeights q).multiRowFinOp (d + 1) 0 u₂ x₂
          (fun k ↦ z (m + k.1)) (Fin.cons b.1 a.1) (Fin.cons b.2.1 a.2.1)‖ *
      ‖(sixVertexDotWeights q).multiRowFinOp (d + 1) 1 v₁ y₁'
          (fun k ↦ z (m + k.1)) (Fin.cons b.2.1 a.2.1) (Fin.cons b.2.2 a.2.2)‖ *
      ‖(sixVertexDotWeights q).multiRowFinOp (d + 1) 1 v₂ y₂'
          (fun k ↦ z (m + k.1)) (Fin.cons b.2.2 a.2.2) (fun _ ↦ 0)‖ ≤
      ∑ u : U, W b u * H a u := fun b a ↦ by
    have h1 := hstep_bd (sixVertexWeights q) 0 u₁ x₁ (fun _ ↦ 0) (Fin.cons b.1 a.1)
    have h2 := hstep_bd (sixVertexWeights q) 0 u₂ x₂ (Fin.cons b.1 a.1) (Fin.cons b.2.1 a.2.1)
    have h3 := hstep_bd (sixVertexDotWeights q) 1 v₁ y₁' (Fin.cons b.2.1 a.2.1)
      (Fin.cons b.2.2 a.2.2)
    have h4 := hstep_bd (sixVertexDotWeights q) 1 v₂ y₂' (Fin.cons b.2.2 a.2.2) (fun _ ↦ 0)
    simp only [Fin.cons_zero, hcomp, show ((fun _ : Fin (d + 1) ↦ (0 : Fin 2)) ∘ Fin.succ) =
      fun _ ↦ 0 from rfl] at h1 h2 h3 h4
    calc _ ≤ (∑ u₁', _) * (∑ u₂', _) * (∑ v₁', _) * (∑ v₂', _) :=
          prod4_le_prod4 (norm_nonneg _) h1 (norm_nonneg _) h2 (norm_nonneg _) h3 (norm_nonneg _) h4
      _ = ∑ u₁', ∑ u₂', ∑ v₁', ∑ v₂', W b (u₁', u₂', v₁', v₂') * H a (u₁', u₂', v₁', v₂') := by
          rw [Finset.sum_mul_sum]
          have h12 : ∀ (f12 : (Fin N₁ → Fin 2) → (Fin N₂ → Fin 2) → ℝ)
              (f3 : (Fin M₁ → Fin 2) → ℝ),
              (∑ x₁, ∑ x₂, f12 x₁ x₂) * (∑ x₃, f3 x₃) =
                ∑ x₁, ∑ x₂, ∑ x₃, f12 x₁ x₂ * f3 x₃ := fun f12 f3 ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            exact Finset.mul_sum _ _ _
          rw [h12]
          have h123 : ∀ (f123 : (Fin N₁ → Fin 2) → (Fin N₂ → Fin 2) → (Fin M₁ → Fin 2) → ℝ)
              (f4 : (Fin M₂ → Fin 2) → ℝ),
              (∑ x₁, ∑ x₂, ∑ x₃, f123 x₁ x₂ x₃) * (∑ x₄, f4 x₄) =
                ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, f123 x₁ x₂ x₃ * f4 x₄ := fun f123 f4 ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
            exact Finset.mul_sum _ _ _
          rw [h123]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          dsimp [W, H]; ring
      _ = ∑ u : U, W b u * H a u := by simp only [← Fintype.sum_prod_type']; rfl
  have hlhs : splitTailNormSum q x₁ x₂ y₁' y₂' z m (d + 1) u₁ u₂ v₁ v₂ = ∑ b : B, ∑ a : A,
      ‖(sixVertexWeights q).multiRowFinOp (d + 1) 0 u₁ x₁
          (fun k ↦ z (m + k.1)) (fun _ ↦ 0) (Fin.cons b.1 a.1)‖ *
      ‖(sixVertexWeights q).multiRowFinOp (d + 1) 0 u₂ x₂
          (fun k ↦ z (m + k.1)) (Fin.cons b.1 a.1) (Fin.cons b.2.1 a.2.1)‖ *
      ‖(sixVertexDotWeights q).multiRowFinOp (d + 1) 1 v₁ y₁'
          (fun k ↦ z (m + k.1)) (Fin.cons b.2.1 a.2.1) (Fin.cons b.2.2 a.2.2)‖ *
      ‖(sixVertexDotWeights q).multiRowFinOp (d + 1) 1 v₂ y₂'
          (fun k ↦ z (m + k.1)) (Fin.cons b.2.2 a.2.2) (fun _ ↦ 0)‖ := by
    dsimp only [splitTailNormSum]
    exact sum_tailTripleEquiv d _
  calc splitTailNormSum q x₁ x₂ y₁' y₂' z m (d + 1) u₁ u₂ v₁ v₂
      ≤ ∑ b : B, ∑ a : A, ∑ u : U, W b u * H a u := by
        rw [hlhs]; exact Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ hterm b a
    _ = ∑ b : B, ∑ u : U, W b u * splitTailNormSum q x₁ x₂ y₁' y₂' z (m + 1) d
          u.1 u.2.1 u.2.2.1 u.2.2.2 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
        dsimp only [splitTailNormSum, H]; simp only [← Fintype.sum_prod_type']; rfl
    _ = ∑ t : B × U, W t.1 t.2 * splitTailNormSum q x₁ x₂ y₁' y₂' z (m + 1) d
          t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by rw [← Fintype.sum_prod_type']

private theorem exists_splitTailNormSum_bound {N₁ N₂ M₁ M₂ : ℕ} (q : ℂ)
    (x₁ : Fin N₁ → ℂ) (x₂ : Fin N₂ → ℂ) (y₁ : Fin M₁ → ℂ) (y₂ : Fin M₂ → ℂ) (z : ℕ → ℂ)
    (hx₁_ne : ∀ r k, x₁ r - q * z k ≠ 0) (hx₂_ne : ∀ r k, x₂ r - q * z k ≠ 0)
    (hy₁ : ∀ s, y₁ s ≠ 0) (hy₂ : ∀ s, y₂ s ≠ 0)
    (hy₁z : ∀ s k, 1 - y₁ s * z k ≠ 0) (hy₂z : ∀ s k, 1 - y₂ s * z k ≠ 0)
    (hxy₁₁ : ∀ r s, 1 - x₁ r * y₁ s ≠ 0) (hxy₁₂ : ∀ r s, 1 - x₁ r * y₂ s ≠ 0)
    (hxy₂₁ : ∀ r s, 1 - x₂ r * y₁ s ≠ 0) (hxy₂₂ : ∀ r s, 1 - x₂ r * y₂ s ≠ 0)
    (K₀ : ℕ) (ε : ℝ) (hε1 : ε < 1)
    (hε₁₁ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₁ r) (y₁ s) (z k)‖ < ε)
    (hε₁₂ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₁ r) (y₂ s) (z k)‖ < ε)
    (hε₂₁ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₂ r) (y₁ s) (z k)‖ < ε)
    (hε₂₂ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₂ r) (y₂ s) (z k)‖ < ε)
    (hNpos : 0 < N₁ + N₂) (hMpos : 0 < M₁ + M₂) :
    ∃ C : ℕ → ℝ, (∀ p, 1 ≤ C p) ∧
      ∀ (p d m : ℕ), K₀ ≤ m →
        ∀ (u₁ : Fin N₁ → Fin 2) (u₂ : Fin N₂ → Fin 2)
          (v₁ : Fin M₁ → Fin 2) (v₂ : Fin M₂ → Fin 2),
          (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ)) =
            (∑ s, (1 - (v₁ s : ℕ))) + (∑ s, (1 - (v₂ s : ℕ))) →
          splitPotential u₁ u₂ v₁ v₂ ≤ p →
          splitTailNormSum q x₁ x₂ (fun s ↦ (y₁ s)⁻¹) (fun s ↦ (y₂ s)⁻¹) z m d u₁ u₂ v₁ v₂ ≤
            C p := by
  classical
  obtain ⟨Kcol, hKcol0, hKcol⟩ := exists_split_colTower_bound_of_tail q x₁ x₂ y₁ y₂ z
    hx₁_ne hx₂_ne hy₁ hy₂ hy₁z hy₂z hxy₁₁ hxy₁₂ hxy₂₁ hxy₂₂ K₀ ε hε1
    hε₁₁ hε₁₂ hε₂₁ hε₂₂ hNpos hMpos
  have hε0 : 0 ≤ ε := by
    rcases Nat.eq_zero_or_pos N₁ with hN1 | hN1 <;> rcases Nat.eq_zero_or_pos M₁ with hM1 | hM1
    · exact le_trans (norm_nonneg _) (le_of_lt (hε₂₂ ⟨0, by omega⟩ ⟨0, by omega⟩ K₀ le_rfl))
    · exact le_trans (norm_nonneg _) (le_of_lt (hε₂₁ ⟨0, by omega⟩ ⟨0, hM1⟩ K₀ le_rfl))
    · exact le_trans (norm_nonneg _) (le_of_lt (hε₁₂ ⟨0, hN1⟩ ⟨0, by omega⟩ K₀ le_rfl))
    · exact le_trans (norm_nonneg _) (le_of_lt (hε₁₁ ⟨0, hN1⟩ ⟨0, hM1⟩ K₀ le_rfl))
  let Btup := (Fin 2 × Fin 2 × Fin 2) × (Fin N₁ → Fin 2) × (Fin N₂ → Fin 2) ×
    (Fin M₁ → Fin 2) × (Fin M₂ → Fin 2)
  let Mcard : ℕ := Fintype.card Btup
  let C : ℕ → ℝ := Nat.rec 1 fun _ cp ↦ max 1 (Kcol * (Mcard : ℝ) * cp / (1 - ε))
  have hC1 : ∀ p, 1 ≤ C p := fun p ↦ by
    induction p with | zero => exact le_rfl | succ _ _ => exact le_max_left _ _
  have hzero_of_sum : ∀ {u₁ : Fin N₁ → Fin 2} {u₂ : Fin N₂ → Fin 2}
      {v₁ : Fin M₁ → Fin 2} {v₂ : Fin M₂ → Fin 2},
      (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ)) =
        (∑ s, (1 - (v₁ s : ℕ))) + (∑ s, (1 - (v₂ s : ℕ))) →
      (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ)) = 0 →
      u₁ = (fun _ ↦ 0) ∧ u₂ = (fun _ ↦ 0) ∧ v₁ = (fun _ ↦ 1) ∧ v₂ = (fun _ ↦ 1) := by
    intro u₁ u₂ v₁ v₂ hbal hsu
    refine ⟨funext fun r ↦ Fin.ext (Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hsu).1 r
        (Finset.mem_univ r)),
      funext fun r ↦ Fin.ext (Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hsu).2 r
        (Finset.mem_univ r)),
      funext fun s ↦ Fin.ext ?_, funext fun s ↦ Fin.ext ?_⟩
    · have hv0 : (∑ s', (1 - (v₁ s' : ℕ))) + (∑ s', (1 - (v₂ s' : ℕ))) = 0 := by omega
      have h0 : 1 - (v₁ s : ℕ) = 0 :=
        Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hv0).1 s (Finset.mem_univ s)
      have := (v₁ s).2; omega
    · have hv0 : (∑ s', (1 - (v₁ s' : ℕ))) + (∑ s', (1 - (v₂ s' : ℕ))) = 0 := by omega
      have h0 : 1 - (v₂ s : ℕ) = 0 :=
        Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hv0).2 s (Finset.mem_univ s)
      have := (v₂ s).2; omega
  refine ⟨C, hC1, fun p ↦ ?_⟩
  induction p using Nat.strong_induction_on with
  | _ p ihp =>
    intro d; induction d with
    | zero =>
      intro m _ u₁ u₂ v₁ v₂ _ _
      exact le_trans (splitTailNormSum_zero_le _ _ _ _ _ _ _ _ _ _ _) (hC1 p)
    | succ d ihd =>
      intro m hm u₁ u₂ v₁ v₂ hbal hpot
      by_cases hpot0 : splitPotential u₁ u₂ v₁ v₂ = 0
      · have hprod0 : ((N₁ + N₂) * (N₁ + N₂) + (M₁ + M₂) * (M₁ + M₂) + 1) *
            ((∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ))) = 0 := by
          dsimp [splitPotential] at hpot0; omega
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hzero_of_sum hbal
          ((Nat.mul_eq_zero.mp hprod0).resolve_left (Nat.succ_ne_zero _))
        rw [splitTailNormSum_pot_zero]; exact hC1 p
      · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
        · exfalso; omega
        obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos)
        have hsU_pos : 1 ≤ (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ)) := by
          by_contra hlt; obtain ⟨hu1, hu2, hv1, hv2⟩ := hzero_of_sum hbal (by omega)
          exact hpot0 (by simp [splitPotential, hu1, hu2, hv1, hv2])
        let diag : Btup := ((0, 0, 0), u₁, u₂, v₁, v₂)
        let f : Btup → ℝ := fun t ↦
          ‖colTowerWeight (sixVertexWeights q) u₁ t.2.1 x₁ (z m) 0 t.1.1‖ *
          ‖colTowerWeight (sixVertexWeights q) u₂ t.2.2.1 x₂ (z m) t.1.1 t.1.2.1‖ *
          ‖colTowerWeight (sixVertexDotWeights q) v₁ t.2.2.2.1 (fun s ↦ (y₁ s)⁻¹)
              (z m) t.1.2.1 t.1.2.2‖ *
          ‖colTowerWeight (sixVertexDotWeights q) v₂ t.2.2.2.2 (fun s ↦ (y₂ s)⁻¹)
              (z m) t.1.2.2 0‖ *
          splitTailNormSum q x₁ x₂ (fun s ↦ (y₁ s)⁻¹) (fun s ↦ (y₂ s)⁻¹) z (m + 1) d
            t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
        have hnn : ∀ u₁' u₂' v₁' v₂', 0 ≤ splitTailNormSum q x₁ x₂ (fun s ↦ (y₁ s)⁻¹)
            (fun s ↦ (y₂ s)⁻¹) z (m + 1) d u₁' u₂' v₁' v₂' := fun _ _ _ _ ↦ by
          dsimp [splitTailNormSum]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity
        have hdiag_le : f diag ≤ ε * C (p' + 1) := by
          have hcol := split_diagonal_tower_norm_le hε₁₁ hε₁₂ hε₂₁ hε₂₂ hy₁ hy₂ hy₁z hy₂z
            hm u₁ u₂ v₁ v₂ hbal
          have hpow : ε ^ ((∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ))) ≤ ε :=
            le_trans (pow_le_pow_of_le_one hε0 (le_of_lt hε1) hsU_pos) (pow_one ε).le
          have htail := ihd (m + 1) (Nat.le_succ_of_le hm) u₁ u₂ v₁ v₂ hbal hpot
          calc f diag = ‖colTowerWeight (sixVertexWeights q) u₁ u₁ x₁ (z m) 0 0 *
                colTowerWeight (sixVertexWeights q) u₂ u₂ x₂ (z m) 0 0 *
                colTowerWeight (sixVertexDotWeights q) v₁ v₁ (fun s ↦ (y₁ s)⁻¹) (z m) 0 0 *
                colTowerWeight (sixVertexDotWeights q) v₂ v₂ (fun s ↦ (y₂ s)⁻¹) (z m) 0 0‖ *
                splitTailNormSum q x₁ x₂ (fun s ↦ (y₁ s)⁻¹) (fun s ↦ (y₂ s)⁻¹)
                  z (m + 1) d u₁ u₂ v₁ v₂ := by dsimp [f, diag]; simp only [norm_mul]
            _ ≤ ε * C (p' + 1) := mul_le_mul (le_trans hcol hpow) htail (hnn _ _ _ _) hε0
        have hother_le : ∀ t ∈ Finset.univ.erase diag, f t ≤ Kcol * C p' := fun t ht ↦ by
          have hne := (Finset.mem_erase.mp ht).1
          by_cases hft : f t = 0
          · rw [hft]; exact mul_nonneg hKcol0 (le_trans zero_le_one (hC1 p'))
          · have h1 : colTowerWeight (sixVertexWeights q) u₁ t.2.1 x₁ (z m) 0 t.1.1 ≠ 0 :=
              fun h ↦ hft (by dsimp [f]; simp [h])
            have h2 : colTowerWeight (sixVertexWeights q) u₂ t.2.2.1 x₂ (z m) t.1.1 t.1.2.1 ≠
                0 := fun h ↦ hft (by dsimp [f]; simp [h])
            have h3 : colTowerWeight (sixVertexDotWeights q) v₁ t.2.2.2.1 (fun s ↦ (y₁ s)⁻¹)
                (z m) t.1.2.1 t.1.2.2 ≠ 0 := fun h ↦ hft (by dsimp [f]; simp [h])
            have h4 : colTowerWeight (sixVertexDotWeights q) v₂ t.2.2.2.2 (fun s ↦ (y₂ s)⁻¹)
                (z m) t.1.2.2 0 ≠ 0 := fun h ↦ hft (by dsimp [f]; simp [h])
            have hc := sixVertexWeights_isConserving q
            have hcd := sixVertexDotWeights_isConserving q
            have hc1 : ∑ r, (u₁ r : ℕ) = (t.1.1 : ℕ) + ∑ r, (t.2.1 r : ℕ) := by
              simpa only [Fin.val_zero, zero_add] using colTower_conserving_eq hc h1
            have hc2 := colTower_conserving_eq hc h2
            have hc3 := colTower_conserving_eq hcd h3
            have hc4 : (t.1.2.2 : ℕ) + ∑ s, (v₂ s : ℕ) = ∑ s, (t.2.2.2.2 s : ℕ) := by
              simpa only [Fin.val_zero, zero_add] using colTower_conserving_eq hcd h4
            have hstep_ne : ¬(t.1.2.1 = 0 ∧ t.2.1 = u₁ ∧ t.2.2.1 = u₂ ∧
                t.2.2.2.1 = v₁ ∧ t.2.2.2.2 = v₂) := by
              rcases t with ⟨⟨a, b, c⟩, e1, e2, e3, e4⟩
              rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
              dsimp only at hc1 hc4
              have ha0 : a = 0 := Fin.ext (by omega)
              have hc0 : c = 0 := Fin.ext (by omega)
              subst ha0 hc0
              exact hne rfl
            have hpot' : splitPotential t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ≤ p' :=
              Nat.lt_succ_iff.mp (lt_of_lt_of_le (splitPotential_lt_of_step h1 h2 h3 h4 hstep_ne)
                hpot)
            have hbal' : (∑ r, (t.2.1 r : ℕ)) + (∑ r, (t.2.2.1 r : ℕ)) =
                (∑ s, (1 - (t.2.2.2.1 s : ℕ))) + (∑ s, (1 - (t.2.2.2.2 s : ℕ))) := by
              have := fin2_inv_sum v₁; have := fin2_inv_sum v₂
              have := fin2_inv_sum t.2.2.2.1; have := fin2_inv_sum t.2.2.2.2; omega
            exact mul_le_mul (hKcol m hm u₁ t.2.1 u₂ t.2.2.1 v₁ t.2.2.2.1 v₂ t.2.2.2.2
                0 t.1.1 t.1.2.1 t.1.2.2 0 hbal)
              (ihp p' (Nat.lt_succ_self p') d (m + 1) (Nat.le_succ_of_le hm)
                t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 hbal' hpot')
              (hnn _ _ _ _) hKcol0
        have hstep_sum := le_trans (splitTailNormSum_succ_le q x₁ x₂ (fun s ↦ (y₁ s)⁻¹)
          (fun s ↦ (y₂ s)⁻¹) z m d u₁ u₂ v₁ v₂)
          (le_of_eq (Finset.add_sum_erase Finset.univ f (Finset.mem_univ diag)).symm)
        have hother_sum : ∑ t ∈ Finset.univ.erase diag, f t ≤ (Mcard : ℝ) * (Kcol * C p') :=
          calc ∑ t ∈ Finset.univ.erase diag, f t
              ≤ ∑ _t ∈ Finset.univ.erase diag, Kcol * C p' := Finset.sum_le_sum hother_le
            _ = ((Finset.univ.erase diag).card : ℝ) * (Kcol * C p') := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Mcard : ℝ) * (Kcol * C p') := mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_univ _))
                (mul_nonneg hKcol0 (le_trans zero_le_one (hC1 p')))
        have hdiv_le : Kcol * (Mcard : ℝ) * C p' ≤ (1 - ε) * C (p' + 1) :=
          (div_le_iff₀' (sub_pos.mpr hε1)).mp (le_max_right _ _)
        calc splitTailNormSum q x₁ x₂ (fun s ↦ (y₁ s)⁻¹) (fun s ↦ (y₂ s)⁻¹) z m (d + 1)
              u₁ u₂ v₁ v₂
            ≤ f diag + ∑ t ∈ Finset.univ.erase diag, f t := hstep_sum
          _ ≤ ε * C (p' + 1) + (Mcard : ℝ) * (Kcol * C p') := add_le_add hdiag_le hother_sum
          _ ≤ C (p' + 1) := by linarith [hdiv_le]

private theorem multiRowPartitionFn_conserving {N : ℕ} {w : VertexWeights 2 ℂ}
    (hc : w.IsConserving) (a : Fin N → Fin 2) (x : Fin N → ℂ) (z : ℕ → ℂ)
    {bot top : BoundedString 1} (hne : w.multiRowPartitionFn a x z bot top ≠ 0) :
    (∑ r : Fin N, (a r : ℕ)) + bot.weight = top.weight := by
  induction N generalizing bot with
  | zero =>
    rw [VertexWeights.multiRowPartitionFn_zero] at hne
    have hbt : bot = top := by by_contra h; exact hne (ite_eq_right fun h' ↦ (h h').elim)
    subst hbt; simp
  | succ N ih =>
    rw [VertexWeights.multiRowPartitionFn_succ hc] at hne
    obtain ⟨U, _, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : bot.weight + (a 0 : ℕ) = U.1.weight + 0 := by
      by_contra h
      exact left_ne_zero_of_mul hU (VertexWeights.infRowElem_eq_zero_of_weight_ne hc _ _ _ _ h)
    have h2 := ih (a ∘ Fin.succ) (x ∘ Fin.succ) (right_ne_zero_of_mul hU)
    rw [Fin.sum_univ_succ]; simp only [Function.comp_apply] at h2; omega

private theorem multiRowDualPartitionFn_conserving {N : ℕ} {w : VertexWeights 2 ℂ}
    (hc : w.IsConserving) (a : Fin N → Fin 2) (x : Fin N → ℂ) (z : ℕ → ℂ)
    {bot top : BoundedString 1} (hne : w.multiRowDualPartitionFn a x z bot top ≠ 0) :
    (∑ r : Fin N, (a r : ℕ)) + bot.weight = N + top.weight := by
  induction N generalizing top with
  | zero =>
    rw [VertexWeights.multiRowDualPartitionFn_zero] at hne
    have hbt : bot = top := by by_contra h; exact hne (ite_eq_right fun h' ↦ (h h').elim)
    subst hbt; simp
  | succ N ih =>
    rw [VertexWeights.multiRowDualPartitionFn_succ hc] at hne
    obtain ⟨U, _, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : U.1.weight + (a 0 : ℕ) = top.weight + 1 := by
      by_contra h
      exact right_ne_zero_of_mul hU
        (VertexWeights.infRowElem_eq_zero_of_weight_ne hc _ _ _ _ (by simpa using h))
    have h2 := ih (a ∘ Fin.succ) (x ∘ Fin.succ) (left_ne_zero_of_mul hU)
    rw [Fin.sum_univ_succ]; simp only [Function.comp_apply] at h2; omega

private theorem split_triple_summable_of_tail {N₁ N₂ M₁ M₂ : ℕ} (q : ℂ)
    (I₁ : Fin N₁ → Fin 2) (I₂ : Fin N₂ → Fin 2) (J₁ : Fin M₁ → Fin 2) (J₂ : Fin M₂ → Fin 2)
    (x₁ : Fin N₁ → ℂ) (x₂ : Fin N₂ → ℂ) (y₁ : Fin M₁ → ℂ) (y₂ : Fin M₂ → ℂ) (z : ℕ → ℂ)
    (bot₀ top₀ : BoundedString 1)
    (hx₁_ne : ∀ r k, x₁ r - q * z k ≠ 0) (hx₂_ne : ∀ r k, x₂ r - q * z k ≠ 0)
    (hy₁ : ∀ s, y₁ s ≠ 0) (hy₂ : ∀ s, y₂ s ≠ 0)
    (hy₁z : ∀ s k, 1 - y₁ s * z k ≠ 0) (hy₂z : ∀ s k, 1 - y₂ s * z k ≠ 0)
    (hxy₁₁ : ∀ r s, 1 - x₁ r * y₁ s ≠ 0) (hxy₁₂ : ∀ r s, 1 - x₁ r * y₂ s ≠ 0)
    (hxy₂₁ : ∀ r s, 1 - x₂ r * y₁ s ≠ 0) (hxy₂₂ : ∀ r s, 1 - x₂ r * y₂ s ≠ 0)
    (K₀ : ℕ) (ε : ℝ) (hε1 : ε < 1)
    (hε₁₁ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₁ r) (y₁ s) (z k)‖ < ε)
    (hε₁₂ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₁ r) (y₂ s) (z k)‖ < ε)
    (hε₂₁ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₂ r) (y₁ s) (z k)‖ < ε)
    (hε₂₂ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₂ r) (y₂ s) (z k)‖ < ε)
    (hNpos : 0 < N₁ + N₂) (hMpos : 0 < M₁ + M₂) :
    Summable fun p : BoundedString 1 × BoundedString 1 × BoundedString 1 ↦
      (sixVertexWeights q).multiRowPartitionFn I₁ x₁ z bot₀ p.1 *
      (sixVertexWeights q).multiRowPartitionFn I₂ x₂ z p.1 p.2.1 *
      (sixVertexDotWeights q).multiRowDualPartitionFn J₁ (fun s ↦ (y₁ s)⁻¹) z p.2.1 p.2.2 *
      (sixVertexDotWeights q).multiRowDualPartitionFn J₂ (fun s ↦ (y₂ s)⁻¹) z p.2.2 top₀ := by
  by_cases hbal : (∑ r, (I₁ r : ℕ)) + (∑ r, (I₂ r : ℕ)) + bot₀.weight =
      (∑ s, (1 - (J₁ s : ℕ))) + (∑ s, (1 - (J₂ s : ℕ))) + top₀.weight
  swap
  · have hzero : (fun p : BoundedString 1 × BoundedString 1 × BoundedString 1 ↦
        (sixVertexWeights q).multiRowPartitionFn I₁ x₁ z bot₀ p.1 *
        (sixVertexWeights q).multiRowPartitionFn I₂ x₂ z p.1 p.2.1 *
        (sixVertexDotWeights q).multiRowDualPartitionFn J₁ (fun s ↦ (y₁ s)⁻¹) z p.2.1 p.2.2 *
        (sixVertexDotWeights q).multiRowDualPartitionFn J₂ (fun s ↦ (y₂ s)⁻¹) z p.2.2 top₀) =
        0 := by
      funext p
      by_contra hp
      have hp1 : (sixVertexWeights q).multiRowPartitionFn I₁ x₁ z bot₀ p.1 ≠ 0 :=
        fun h ↦ hp (by simp [h])
      have hp2 : (sixVertexWeights q).multiRowPartitionFn I₂ x₂ z p.1 p.2.1 ≠ 0 :=
        fun h ↦ hp (by simp [h])
      have hp3 : (sixVertexDotWeights q).multiRowDualPartitionFn J₁
          (fun s ↦ (y₁ s)⁻¹) z p.2.1 p.2.2 ≠ 0 := fun h ↦ hp (by simp [h])
      have hp4 : (sixVertexDotWeights q).multiRowDualPartitionFn J₂
          (fun s ↦ (y₂ s)⁻¹) z p.2.2 top₀ ≠ 0 := fun h ↦ hp (by simp [h])
      have hc1 := multiRowPartitionFn_conserving (sixVertexWeights_isConserving q) I₁ x₁ z hp1
      have hc2 := multiRowPartitionFn_conserving (sixVertexWeights_isConserving q) I₂ x₂ z hp2
      have hc3 := multiRowDualPartitionFn_conserving (sixVertexDotWeights_isConserving q)
        J₁ (fun s ↦ (y₁ s)⁻¹) z hp3
      have hc4 := multiRowDualPartitionFn_conserving (sixVertexDotWeights_isConserving q)
        J₂ (fun s ↦ (y₂ s)⁻¹) z hp4
      have := fin2_inv_sum J₁; have := fin2_inv_sum J₂
      exact hbal (by omega)
    rw [hzero]
    exact summable_zero
  let y₁r := y₁ ∘ Fin.rev; let y₂r := y₂ ∘ Fin.rev
  obtain ⟨C, hC1, hC⟩ := exists_splitTailNormSum_bound q x₁ x₂ y₁r y₂r z hx₁_ne hx₂_ne
    (fun s ↦ hy₁ (Fin.rev s)) (fun s ↦ hy₂ (Fin.rev s)) (fun s k ↦ hy₁z (Fin.rev s) k)
    (fun s k ↦ hy₂z (Fin.rev s) k) (fun r s ↦ hxy₁₁ r (Fin.rev s))
    (fun r s ↦ hxy₁₂ r (Fin.rev s)) (fun r s ↦ hxy₂₁ r (Fin.rev s))
    (fun r s ↦ hxy₂₂ r (Fin.rev s)) K₀ ε hε1 (fun r s ↦ hε₁₁ r (Fin.rev s))
    (fun r s ↦ hε₁₂ r (Fin.rev s)) (fun r s ↦ hε₂₁ r (Fin.rev s))
    (fun r s ↦ hε₂₂ r (Fin.rev s)) hNpos hMpos
  let m : ℕ := max (max bot₀.supportBound top₀.supportBound) K₀
  have hbot_m : bot₀.supportBound ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have htop_m : top₀.supportBound ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_m : K₀ ≤ m := le_max_right _ _
  let prefFn (p₀ : Fin m → Fin 2) (k : ℕ) : Fin 2 := if h : k < m then p₀ ⟨k, h⟩ else 0
  let Ptup := (Fin m → Fin 2) × (Fin m → Fin 2) × (Fin m → Fin 2)
  let Utup := (Fin N₁ → Fin 2) × (Fin N₂ → Fin 2) × (Fin M₁ → Fin 2) × (Fin M₂ → Fin 2)
  let W : Ptup → Utup → ℝ := fun p u ↦
    ‖colStripWeight (sixVertexWeights q) m 0 I₁ u.1 x₁ z (strFn bot₀) (prefFn p.1)‖ *
    ‖colStripWeight (sixVertexWeights q) m 0 I₂ u.2.1 x₂ z (prefFn p.1) (prefFn p.2.1)‖ *
    ‖colStripWeight (sixVertexDotWeights q) m 0 (J₁ ∘ Fin.rev) u.2.2.1 (fun s ↦ (y₁r s)⁻¹) z
        (prefFn p.2.1) (prefFn p.2.2)‖ *
    ‖colStripWeight (sixVertexDotWeights q) m 0 (J₂ ∘ Fin.rev) u.2.2.2 (fun s ↦ (y₂r s)⁻¹) z
        (prefFn p.2.2) (strFn top₀)‖
  let F : BoundedString 1 × BoundedString 1 × BoundedString 1 → ℂ := fun p ↦
    (sixVertexWeights q).multiRowPartitionFn I₁ x₁ z bot₀ p.1 *
    (sixVertexWeights q).multiRowPartitionFn I₂ x₂ z p.1 p.2.1 *
    (sixVertexDotWeights q).multiRowDualPartitionFn J₁ (fun s ↦ (y₁ s)⁻¹) z p.2.1 p.2.2 *
    (sixVertexDotWeights q).multiRowDualPartitionFn J₂ (fun s ↦ (y₂ s)⁻¹) z p.2.2 top₀
  let Bfinal : ℝ := ∑ u : Utup, ∑ p : Ptup, W p u * C (splitPotential u.1 u.2.1 u.2.2.1 u.2.2.2)
  refine Summable.of_norm (summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := Bfinal) fun s ↦ ?_)
  let d : ℕ := s.sup fun p ↦ max p.1.supportBound (max p.2.1.supportBound p.2.2.supportBound)
  let S_sub := { S : BoundedString 1 // S.supportBound ≤ m + d }; classical
  let U₁ : Finset (BoundedString 1) := Finset.univ.image (Subtype.val : S_sub → BoundedString 1)
  have hsub : s ⊆ U₁ ×ˢ (U₁ ×ˢ U₁) := fun p hp ↦ by
    have hsup : max p.1.supportBound (max p.2.1.supportBound p.2.2.supportBound) ≤ d :=
      Finset.le_sup (f := fun q : BoundedString 1 × BoundedString 1 × BoundedString 1 ↦
        max q.1.supportBound (max q.2.1.supportBound q.2.2.supportBound)) hp
    have hmem : ∀ S : BoundedString 1, S.supportBound ≤ d → S ∈ U₁ := fun S hS ↦
      Finset.mem_image.mpr ⟨⟨S, le_trans hS (Nat.le_add_left d m)⟩, Finset.mem_univ _, rfl⟩
    exact Finset.mem_product.mpr ⟨hmem p.1 (le_trans (le_max_left _ _) hsup),
      Finset.mem_product.mpr ⟨hmem p.2.1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        hsup)), hmem p.2.2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsup))⟩⟩
  have hs_le : ∑ p ∈ s, ‖F p‖ ≤
      ∑ p : S_sub × S_sub × S_sub, ‖F (p.1.1, p.2.1.1, p.2.2.1)‖ :=
    calc ∑ p ∈ s, ‖F p‖ ≤ ∑ p ∈ U₁ ×ˢ (U₁ ×ˢ U₁), ‖F p‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ a ∈ U₁, ∑ b ∈ U₁, ∑ c ∈ U₁, ‖F (a, b, c)‖ := by simp only [Finset.sum_product]
      _ = ∑ p : S_sub × S_sub × S_sub, ‖F (p.1.1, p.2.1.1, p.2.2.1)‖ := by
          have hrhs : (∑ p : S_sub × S_sub × S_sub, ‖F (p.1.1, p.2.1.1, p.2.2.1)‖) =
              ∑ a : S_sub, ∑ b : S_sub, ∑ c : S_sub, ‖F (a.1, b.1, c.1)‖ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Fintype.sum_prod_type]
          rw [hrhs]
          dsimp only [U₁]
          rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)
  let splitEquiv : (Fin (m + d) → Fin 2) ≃ (Fin m → Fin 2) × (Fin d → Fin 2) :=
    ⟨fun f ↦ (f ∘ Fin.castAdd d, f ∘ Fin.natAdd m), fun p ↦ Fin.append p.1 p.2,
     fun f ↦ funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)),
     fun p ↦ Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))⟩
  let Qtup := (Fin d → Fin 2) × (Fin d → Fin 2) × (Fin d → Fin 2)
  let e3 : Ptup × Qtup ≃
      (Fin (m + d) → Fin 2) × (Fin (m + d) → Fin 2) × (Fin (m + d) → Fin 2) :=
    ⟨fun p ↦ (Fin.append p.1.1 p.2.1, Fin.append p.1.2.1 p.2.2.1, Fin.append p.1.2.2 p.2.2.2),
     fun a ↦ (((splitEquiv a.1).1, (splitEquiv a.2.1).1, (splitEquiv a.2.2).1),
       ((splitEquiv a.1).2, (splitEquiv a.2.1).2, (splitEquiv a.2.2).2)),
     fun _ ↦ Prod.ext (Prod.ext (funext (Fin.append_left _ _)) (Prod.ext
         (funext (Fin.append_left _ _)) (funext (Fin.append_left _ _))))
       (Prod.ext (funext (Fin.append_right _ _)) (Prod.ext
         (funext (Fin.append_right _ _)) (funext (Fin.append_right _ _)))),
     fun a ↦ Prod.ext (splitEquiv.left_inv a.1)
       (Prod.ext (splitEquiv.left_inv a.2.1) (splitEquiv.left_inv a.2.2))⟩
  let heqv : (S_sub × S_sub × S_sub) ≃
      (Fin (m + d) → Fin 2) × (Fin (m + d) → Fin 2) × (Fin (m + d) → Fin 2) :=
    Equiv.prodCongr (BoundedString.equivFinBounded 1 (m + d)) (Equiv.prodCongr
      (BoundedString.equivFinBounded 1 (m + d)) (BoundedString.equivFinBounded 1 (m + d)))
  let midNorm : (Fin (m + d) → Fin 2) × (Fin (m + d) → Fin 2) × (Fin (m + d) → Fin 2) → ℝ :=
    fun r' ↦
      ‖(sixVertexWeights q).multiRowFinOp (m + d) 0 I₁ x₁ (fun k ↦ z k)
          (bot₀.toFin (m + d)) r'.1‖ *
      ‖(sixVertexWeights q).multiRowFinOp (m + d) 0 I₂ x₂ (fun k ↦ z k) r'.1 r'.2.1‖ *
      ‖(sixVertexDotWeights q).multiRowFinOp (m + d) 1 (J₁ ∘ Fin.rev) (fun s ↦ (y₁r s)⁻¹)
          (fun k ↦ z k) r'.2.1 r'.2.2‖ *
      ‖(sixVertexDotWeights q).multiRowFinOp (m + d) 1 (J₂ ∘ Fin.rev) (fun s ↦ (y₂r s)⁻¹)
          (fun k ↦ z k) r'.2.2 (top₀.toFin (m + d))‖
  have hterm : ∀ p : S_sub × S_sub × S_sub, ‖F (p.1.1, p.2.1.1, p.2.2.1)‖ = midNorm (heqv p) :=
    fun p ↦ by
      have hp1 : (heqv p).1 = p.1.1.toFin (m + d) :=
        BoundedString.equivFinBounded_apply 1 (m + d) p.1
      have hp2 : (heqv p).2.1 = p.2.1.1.toFin (m + d) :=
        BoundedString.equivFinBounded_apply 1 (m + d) p.2.1
      have hp3 : (heqv p).2.2 = p.2.2.1.toFin (m + d) :=
        BoundedString.equivFinBounded_apply 1 (m + d) p.2.2
      dsimp only [F, midNorm]
      rw [hp1, hp2, hp3,
        VertexWeights.multiRowPartitionFn_eq_finite (sixVertexWeights_isConserving q) I₁ x₁ z
          (fun r k ↦ sixVertexWeights_0000 q (x₁ r) (z k))
          (max_le (le_trans hbot_m (Nat.le_add_right m d)) p.1.2),
        VertexWeights.multiRowPartitionFn_eq_finite (sixVertexWeights_isConserving q) I₂ x₂ z
          (fun r k ↦ sixVertexWeights_0000 q (x₂ r) (z k)) (max_le p.1.2 p.2.1.2),
        VertexWeights.multiRowDualPartitionFn_eq_finite (sixVertexDotWeights_isConserving q) J₁
          (fun s ↦ (y₁ s)⁻¹) z (fun s k ↦ sixVertexDotWeights_0101 q (y₁ s)⁻¹ (z k))
          (max_le p.2.1.2 p.2.2.2),
        VertexWeights.multiRowDualPartitionFn_eq_finite (sixVertexDotWeights_isConserving q) J₂
          (fun s ↦ (y₂ s)⁻¹) z (fun s k ↦ sixVertexDotWeights_0101 q (y₂ s)⁻¹ (z k))
          (max_le p.2.2.2 (le_trans htop_m (Nat.le_add_right m d)))]
      have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
      simp only [norm_mul, h1]
      rfl
  have hsum_fin : (∑ p : S_sub × S_sub × S_sub, ‖F (p.1.1, p.2.1.1, p.2.2.1)‖) =
      ∑ p : Ptup, ∑ q' : Qtup, midNorm (e3 (p, q')) := by
    simp_rw [hterm]
    rw [Fintype.sum_equiv heqv _ _ (fun _ ↦ rfl), (Fintype.sum_equiv e3 _ _ (fun _ ↦ rfl)).symm]
    exact Fintype.sum_prod_type' (fun p q' ↦ midNorm (e3 (p, q')))
  let extFn (p₀ : Fin m → Fin 2) (q₀ : Fin d → Fin 2) (k : ℕ) : Fin 2 :=
    if h₁ : k < m then p₀ ⟨k, h₁⟩ else if h₂ : k - m < d then q₀ ⟨k - m, h₂⟩ else 0
  have hext_fin : ∀ p₀ q₀, Fin.append p₀ q₀ = fun k : Fin (m + d) ↦ extFn p₀ q₀ k.1 := by
    intro p₀ q₀; funext k; dsimp [extFn]
    by_cases hk : k.1 < m
    · rw [dite_eq_left hk]
      conv_lhs => rw [show k = Fin.castAdd d ⟨k.1, hk⟩ from Fin.ext rfl, Fin.append_left]
    · rw [dite_eq_right hk, dite_eq_left (by omega : k.1 - m < d)]
      conv_lhs => rw [show k = Fin.natAdd m ⟨k.1 - m, by omega⟩ from Fin.ext (by simp; omega),
        Fin.append_right]
  have hext_pref : ∀ p₀ q₀ j, j < m → extFn p₀ q₀ j = prefFn p₀ j := fun p₀ q₀ j hj ↦ by
    simp [extFn, prefFn, hj]
  have hext_tail : ∀ p₀ q₀ (k : Fin d), extFn p₀ q₀ (m + k.1) = q₀ k := fun p₀ q₀ k ↦ by
    simp [extFn, show ¬ m + k.1 < m by omega]
  have htoFin_bot : bot₀.toFin (m + d) = fun k : Fin (m + d) ↦ strFn bot₀ k.1 :=
    funext fun k ↦ Fin.ext (by rw [strFn_def]; exact BoundedString.toFin_apply_val (m + d) bot₀ k)
  have htoFin_top : top₀.toFin (m + d) = fun k : Fin (m + d) ↦ strFn top₀ k.1 :=
    funext fun k ↦ Fin.ext (by rw [strFn_def]; exact BoundedString.toFin_apply_val (m + d) top₀ k)
  let H : Qtup → Utup → ℝ := fun q' u ↦
    ‖(sixVertexWeights q).multiRowFinOp d 0 u.1 x₁ (fun k ↦ z (m + k.1)) (fun _ ↦ 0) q'.1‖ *
    ‖(sixVertexWeights q).multiRowFinOp d 0 u.2.1 x₂ (fun k ↦ z (m + k.1)) q'.1 q'.2.1‖ *
    ‖(sixVertexDotWeights q).multiRowFinOp d 1 u.2.2.1 (fun s ↦ (y₁r s)⁻¹)
        (fun k ↦ z (m + k.1)) q'.2.1 q'.2.2‖ *
    ‖(sixVertexDotWeights q).multiRowFinOp d 1 u.2.2.2 (fun s ↦ (y₂r s)⁻¹)
        (fun k ↦ z (m + k.1)) q'.2.2 (fun _ ↦ 0)‖
  have hblock : ∀ {K' : ℕ} (w : VertexWeights 2 ℂ) (b : Fin 2) (I' : Fin K' → Fin 2)
      (x' : Fin K' → ℂ) (b0 t0 : ℕ → Fin 2) (bf tf : Fin (m + d) → Fin 2)
      (bt tt : Fin d → Fin 2) (bp tp : ℕ → Fin 2),
      (∀ j < m, b0 j = bp j ∧ t0 j = tp j) →
      (∀ k : Fin d, b0 (m + k.1) = bt k ∧ t0 (m + k.1) = tt k) →
      bf = (fun k : Fin (m + d) ↦ b0 k.1) → tf = (fun k : Fin (m + d) ↦ t0 k.1) →
      ‖w.multiRowFinOp (m + d) b I' x' (fun k ↦ z k) bf tf‖ ≤
        ∑ u' : Fin K' → Fin 2, ‖colStripWeight w m 0 I' u' x' z bp tp‖ *
          ‖w.multiRowFinOp d b u' x' (fun k ↦ z (m + k.1)) bt tt‖ :=
    fun {K'} w b I' x' b0 t0 bf tf bt tt bp tp hp ht hbf htf ↦ by
      rw [hbf, htf, multiRowFinOp_add_split]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u' _ ↦ ?_)
      rw [norm_mul, colStripWeight_congr _ m 0 I' u' x' z (by simpa only [zero_add] using hp),
        show (fun k : Fin d ↦ b0 (m + k.1)) = bt from funext fun k ↦ (ht k).1,
        show (fun k : Fin d ↦ t0 (m + k.1)) = tt from funext fun k ↦ (ht k).2]
  have hq_le : ∀ p : Ptup, ∀ q' : Qtup, midNorm (e3 (p, q')) ≤ ∑ u : Utup, W p u * H q' u := by
    intro p q'
    calc midNorm (e3 (p, q'))
        ≤ (∑ u₁, _) * (∑ u₂, _) * (∑ v₁, _) * (∑ v₂, _) := prod4_le_prod4 (norm_nonneg _)
          (hblock (sixVertexWeights q) 0 I₁ x₁ (strFn bot₀) (extFn p.1 q'.1) _ _ (fun _ ↦ 0) q'.1
            (strFn bot₀) (prefFn p.1) (fun j hj ↦ ⟨rfl, hext_pref p.1 q'.1 j hj⟩)
            (fun k ↦ ⟨strFn_eq_zero_of_supportBound_le hbot_m k.1, hext_tail p.1 q'.1 k⟩)
            htoFin_bot (hext_fin p.1 q'.1))
          (norm_nonneg _) (hblock (sixVertexWeights q) 0 I₂ x₂ (extFn p.1 q'.1)
            (extFn p.2.1 q'.2.1) _ _ q'.1 q'.2.1 (prefFn p.1) (prefFn p.2.1)
            (fun j hj ↦ ⟨hext_pref p.1 q'.1 j hj, hext_pref p.2.1 q'.2.1 j hj⟩)
            (fun k ↦ ⟨hext_tail p.1 q'.1 k, hext_tail p.2.1 q'.2.1 k⟩)
            (hext_fin p.1 q'.1) (hext_fin p.2.1 q'.2.1))
          (norm_nonneg _) (hblock (sixVertexDotWeights q) 1 (J₁ ∘ Fin.rev) (fun s ↦ (y₁r s)⁻¹)
            (extFn p.2.1 q'.2.1) (extFn p.2.2 q'.2.2) _ _ q'.2.1 q'.2.2 (prefFn p.2.1)
            (prefFn p.2.2) (fun j hj ↦ ⟨hext_pref p.2.1 q'.2.1 j hj, hext_pref p.2.2 q'.2.2 j hj⟩)
            (fun k ↦ ⟨hext_tail p.2.1 q'.2.1 k, hext_tail p.2.2 q'.2.2 k⟩)
            (hext_fin p.2.1 q'.2.1) (hext_fin p.2.2 q'.2.2))
          (norm_nonneg _) (hblock (sixVertexDotWeights q) 1 (J₂ ∘ Fin.rev) (fun s ↦ (y₂r s)⁻¹)
            (extFn p.2.2 q'.2.2) (strFn top₀) _ _ q'.2.2 (fun _ ↦ 0) (prefFn p.2.2) (strFn top₀)
            (fun j hj ↦ ⟨hext_pref p.2.2 q'.2.2 j hj, rfl⟩)
            (fun k ↦ ⟨hext_tail p.2.2 q'.2.2 k, strFn_eq_zero_of_supportBound_le htop_m k.1⟩)
            (hext_fin p.2.2 q'.2.2) htoFin_top)
      _ = ∑ u₁, ∑ u₂, ∑ v₁, ∑ v₂, W p (u₁, u₂, v₁, v₂) * H q' (u₁, u₂, v₁, v₂) := by
          rw [Finset.sum_mul_sum]
          have h12 : ∀ (f12 : (Fin N₁ → Fin 2) → (Fin N₂ → Fin 2) → ℝ)
              (f3 : (Fin M₁ → Fin 2) → ℝ),
              (∑ x₁, ∑ x₂, f12 x₁ x₂) * (∑ x₃, f3 x₃) =
                ∑ x₁, ∑ x₂, ∑ x₃, f12 x₁ x₂ * f3 x₃ := fun f12 f3 ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            exact Finset.mul_sum _ _ _
          rw [h12]
          have h123 : ∀ (f123 : (Fin N₁ → Fin 2) → (Fin N₂ → Fin 2) → (Fin M₁ → Fin 2) → ℝ)
              (f4 : (Fin M₂ → Fin 2) → ℝ),
              (∑ x₁, ∑ x₂, ∑ x₃, f123 x₁ x₂ x₃) * (∑ x₄, f4 x₄) =
                ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, f123 x₁ x₂ x₃ * f4 x₄ := fun f123 f4 ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
            exact Finset.mul_sum _ _ _
          rw [h123]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          dsimp only [W, H]; ring
      _ = ∑ u : Utup, W p u * H q' u := by simp only [← Fintype.sum_prod_type']; rfl
  have hprod_bound : ∀ p : Ptup, ∀ u : Utup, W p u * splitTailNormSum q x₁ x₂ (fun s ↦ (y₁r s)⁻¹)
      (fun s ↦ (y₂r s)⁻¹) z m d u.1 u.2.1 u.2.2.1 u.2.2.2 ≤
      W p u * C (splitPotential u.1 u.2.1 u.2.2.1 u.2.2.2) := fun p u ↦ by
    by_cases hW : W p u = 0
    · simp [hW]
    · have h1 := colStripWeight_conserving (sixVertexWeights_isConserving q) m 0 I₁ u.1 x₁ z
        (strFn bot₀) (prefFn p.1) (fun h ↦ hW (by dsimp [W]; simp [h]))
      have h2 := colStripWeight_conserving (sixVertexWeights_isConserving q) m 0 I₂ u.2.1 x₂ z
        (prefFn p.1) (prefFn p.2.1) (fun h ↦ hW (by dsimp [W]; simp [h]))
      have h3 := colStripWeight_conserving (sixVertexDotWeights_isConserving q) m 0
        (J₁ ∘ Fin.rev) u.2.2.1 (fun s ↦ (y₁r s)⁻¹) z (prefFn p.2.1) (prefFn p.2.2)
        (fun h ↦ hW (by dsimp [W]; simp [h]))
      have h4 := colStripWeight_conserving (sixVertexDotWeights_isConserving q) m 0
        (J₂ ∘ Fin.rev) u.2.2.2 (fun s ↦ (y₂r s)⁻¹) z (prefFn p.2.2) (strFn top₀)
        (fun h ↦ hW (by dsimp [W]; simp [h]))
      simp only [zero_add] at h1 h2 h3 h4
      have hw_bot : ∑ k ∈ Finset.range m, (strFn bot₀ k : ℕ) = bot₀.weight := by
        rw [BoundedString.weight_eq_sum_range hbot_m]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [strFn_def]
      have hw_top : ∑ k ∈ Finset.range m, (strFn top₀ k : ℕ) = top₀.weight := by
        rw [BoundedString.weight_eq_sum_range htop_m]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [strFn_def]
      have hj1 : ∑ s, ((J₁ ∘ Fin.rev) s : ℕ) = ∑ s, (J₁ s : ℕ) :=
        Equiv.sum_comp Fin.revPerm (fun s ↦ (J₁ s : ℕ))
      have hj2 : ∑ s, ((J₂ ∘ Fin.rev) s : ℕ) = ∑ s, (J₂ s : ℕ) :=
        Equiv.sum_comp Fin.revPerm (fun s ↦ (J₂ s : ℕ))
      have := fin2_inv_sum J₁; have := fin2_inv_sum J₂
      have := fin2_inv_sum u.2.2.1; have := fin2_inv_sum u.2.2.2
      have hbal_cut : (∑ r, (u.1 r : ℕ)) + (∑ r, (u.2.1 r : ℕ)) =
          (∑ s, (1 - (u.2.2.1 s : ℕ))) + (∑ s, (1 - (u.2.2.2 s : ℕ))) := by
        rw [hw_bot] at h1; rw [hw_top] at h4; rw [hj1] at h3; rw [hj2] at h4; omega
      exact mul_le_mul_of_nonneg_left (hC (splitPotential u.1 u.2.1 u.2.2.1 u.2.2.2) d m hK_m
        u.1 u.2.1 u.2.2.1 u.2.2.2 hbal_cut le_rfl) (by positivity)
  calc ∑ p ∈ s, ‖F p‖ ≤ ∑ p : Ptup, ∑ q', midNorm (e3 (p, q')) := le_trans hs_le (le_of_eq hsum_fin)
    _ ≤ ∑ p : Ptup, ∑ q', ∑ u : Utup, W p u * H q' u :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q' _ ↦ hq_le p q'
    _ = ∑ p : Ptup, ∑ u : Utup, W p u * splitTailNormSum q x₁ x₂ (fun s ↦ (y₁r s)⁻¹)
          (fun s ↦ (y₂r s)⁻¹) z m d u.1 u.2.1 u.2.2.1 u.2.2.2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
        dsimp only [splitTailNormSum, H]; simp only [← Fintype.sum_prod_type']; rfl
    _ ≤ ∑ p : Ptup, ∑ u : Utup, W p u * C (splitPotential u.1 u.2.1 u.2.2.1 u.2.2.2) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun u _ ↦ hprod_bound p u
    _ = Bfinal := Finset.sum_comm

end StripSummability

/-! ### 2. Summability of six-vertex Cauchy series -/

section Summability

private theorem multiRowPartitionFn_fin0 {n : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights (n + 1) K) (I : Fin 0 → Fin (n + 1)) (x : Fin 0 → K) (z : ℕ → K)
    (bot top : BoundedString n) :
    w.multiRowPartitionFn I x z bot top = if bot = top then 1 else 0 :=
  VertexWeights.multiRowPartitionFn_zero w I x z bot top

private theorem multiRowDualPartitionFn_fin0 {n : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights (n + 1) K) (J : Fin 0 → Fin (n + 1)) (y : Fin 0 → K) (z : ℕ → K)
    (bot top : BoundedString n) :
    w.multiRowDualPartitionFn J y z bot top = if bot = top then 1 else 0 :=
  VertexWeights.multiRowDualPartitionFn_zero w J y z bot top

private theorem multiRowPartitionFn_fin1 {n : ℕ} {K : Type*} [CommSemiring K]
    {w : VertexWeights (n + 1) K} (hc : w.IsConserving) (I : Fin 1 → Fin (n + 1))
    (x : Fin 1 → K) (z : ℕ → K) (bot top : BoundedString n) :
    w.multiRowPartitionFn I x z bot top = w.infRowElem (I 0) 0 (x 0) z bot top := by
  rw [VertexWeights.multiRowPartitionFn_succ hc]
  simp only [multiRowPartitionFn_fin0, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨top, le_rfl⟩]
  · simp
  · intro U _ hne
    have hU : U.1 ≠ top := fun h ↦ hne (Subtype.ext h)
    simp [hU]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem multiRowDualPartitionFn_fin1 {n : ℕ} {K : Type*} [CommSemiring K]
    {w : VertexWeights (n + 1) K} (hc : w.IsConserving) (J : Fin 1 → Fin (n + 1))
    (y : Fin 1 → K) (z : ℕ → K) (bot top : BoundedString n) :
    w.multiRowDualPartitionFn J y z bot top =
      w.infRowElem (J 0) (Fin.last n) (y 0) z bot top := by
  rw [VertexWeights.multiRowDualPartitionFn_succ hc]
  simp only [multiRowDualPartitionFn_fin0, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨bot, le_rfl⟩]
  · simp
  · intro U _ hne
    have hU : bot ≠ U.1 := fun h ↦ hne (Subtype.ext h.symm)
    simp [hU]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Absolute summability over `S : BoundedString 1` of
`sixVertexFI q I x z S * sixVertexFDotI q J (fun s ↦ (y s)⁻¹) z S` under tail geometric decay
of `sixVertexCauchyConvAt` from column `K₀` onward. -/
theorem sixVertexFI_FDotI_summable_of_tail {N M : ℕ} (q : ℂ)
    (I : Fin N → Fin 2) (J : Fin M → Fin 2) (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    Summable fun S : BoundedString 1 ↦
      sixVertexFI q I x z S * sixVertexFDotI q J (fun s ↦ (y s)⁻¹) z S := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine summable_of_ne_finset_zero (s := {0}) fun S hS ↦ ?_
    have hS0 : S ≠ 0 := Finset.notMem_singleton.mp hS
    rw [sixVertexFI_def, multiRowPartitionFn_fin0, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hS0),
      zero_mul]
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · refine summable_of_ne_finset_zero (s := {0}) fun S hS ↦ ?_
      have hS0 : S ≠ 0 := Finset.notMem_singleton.mp hS
      rw [sixVertexFDotI_def, multiRowDualPartitionFn_fin0,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hS0), mul_zero]
    · obtain ⟨K₀, ε, hε1, hε⟩ := htail
      have h3 := split_triple_summable_of_tail q I (Fin.elim0 : Fin 0 → Fin 2)
        (fun s ↦ 1 - J s) (Fin.elim0 : Fin 0 → Fin 2) x (Fin.elim0 : Fin 0 → ℂ) y
        (Fin.elim0 : Fin 0 → ℂ) z 0 0 hx (fun r _ ↦ Fin.elim0 r) hy (fun s ↦ Fin.elim0 s) hyz
        (fun s _ ↦ Fin.elim0 s) hxy (fun _ s ↦ Fin.elim0 s) (fun r _ ↦ Fin.elim0 r)
        (fun r _ ↦ Fin.elim0 r) K₀ ε hε1 hε (fun _ s _ _ ↦ Fin.elim0 s)
        (fun r _ _ _ ↦ Fin.elim0 r) (fun r _ _ _ ↦ Fin.elim0 r)
        (Nat.add_pos_left hN 0) (Nat.add_pos_left hM 0)
      have hinj : Function.Injective (fun S : BoundedString 1 ↦ (S, S, (0 : BoundedString 1))) :=
        fun S₁ S₂ h ↦ (Prod.mk.inj h).1
      refine (h3.comp_injective hinj).congr fun S ↦ ?_
      dsimp only [Function.comp_apply]
      simp only [sixVertexFI_def, sixVertexFDotI_def, multiRowPartitionFn_fin0,
        multiRowDualPartitionFn_fin0, ↓reduceIte, mul_one]

/-- Absolute summability over `S : BoundedString 1` of
`sixVertexFI q I x z S * sixVertexFDotI q J (fun s ↦ (y s)⁻¹) z S` under all-column geometric
decay of `sixVertexCauchyConvAt`. -/
theorem sixVertexFI_FDotI_summable {N M : ℕ} (q : ℂ)
    (I : Fin N → Fin 2) (J : Fin M → Fin 2) (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    Summable fun S : BoundedString 1 ↦
      sixVertexFI q I x z S * sixVertexFDotI q J (fun s ↦ (y s)⁻¹) z S :=
  let ⟨ε, hε1, hε⟩ := hbound
  sixVertexFI_FDotI_summable_of_tail q I J x y z hx hy hyz hxy ⟨0, ε, hε1, fun r s k _ ↦ hε r s k⟩

/-- Absolute summability over `S : BoundedString 1` of
`sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S` under tail geometric decay
of `sixVertexCauchyConvAt` from column `K₀` onward. -/
theorem sixVertexF_GDot_summable_of_tail {N M : ℕ} (q : ℂ)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    Summable fun S : BoundedString 1 ↦
      sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine summable_of_ne_finset_zero (s := {0}) fun S hS ↦ ?_
    have hS0 : S ≠ 0 := Finset.notMem_singleton.mp hS
    rw [sixVertexF_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hS0), zero_mul]
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · refine summable_of_ne_finset_zero
        (s := {BoundedString.constPrefix 1 N 1 (le_refl 1)}) fun S hS ↦ ?_
      have hS0 : S ≠ BoundedString.constPrefix 1 N 1 (le_refl 1) :=
        Finset.notMem_singleton.mp hS
      rw [sixVertexGDot_def, multiRowDualPartitionFn_fin0,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hS0), mul_zero]
    · obtain ⟨K₀, ε, hε1, hε⟩ := htail
      let top₀ : BoundedString 1 := BoundedString.constPrefix 1 N 1 (le_refl 1)
      have h3 := split_triple_summable_of_tail q (fun _ : Fin N ↦ 1) (Fin.elim0 : Fin 0 → Fin 2)
        (fun _ : Fin M ↦ 1) (Fin.elim0 : Fin 0 → Fin 2) x (Fin.elim0 : Fin 0 → ℂ) y
        (Fin.elim0 : Fin 0 → ℂ) z 0 top₀ hx (fun r _ ↦ Fin.elim0 r) hy (fun s ↦ Fin.elim0 s) hyz
        (fun s _ ↦ Fin.elim0 s) hxy (fun _ s ↦ Fin.elim0 s) (fun r _ ↦ Fin.elim0 r)
        (fun r _ ↦ Fin.elim0 r) K₀ ε hε1 hε (fun _ s _ _ ↦ Fin.elim0 s)
        (fun r _ _ _ ↦ Fin.elim0 r) (fun r _ _ _ ↦ Fin.elim0 r)
        (Nat.add_pos_left hN 0) (Nat.add_pos_left hM 0)
      have hinj : Function.Injective (fun S : BoundedString 1 ↦ (S, S, top₀)) :=
        fun S₁ S₂ h ↦ (Prod.mk.inj h).1
      refine (h3.comp_injective hinj).congr fun S ↦ ?_
      dsimp only [Function.comp_apply]
      simp only [sixVertexF_eq_multiRowPartitionFn, sixVertexGDot_def, multiRowPartitionFn_fin0,
        multiRowDualPartitionFn_fin0, ↓reduceIte, mul_one]
      rfl

/-- Absolute summability over `S : BoundedString 1` of
`sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S` under all-column geometric
decay of `sixVertexCauchyConvAt`. -/
theorem sixVertexF_GDot_summable {N M : ℕ} (q : ℂ)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    Summable fun S : BoundedString 1 ↦
      sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S :=
  let ⟨ε, hε1, hε⟩ := hbound
  sixVertexF_GDot_summable_of_tail q x y z hx hy hyz hxy ⟨0, ε, hε1, fun r s k _ ↦ hε r s k⟩

/-- Joint `BoundedString 1 × BoundedString 1` summability used to interchange iterated infinite
sums when commuting a single creation row operator past `M` dotted dual row operators. -/
theorem sixVertex_singleC_multiDDot_prod_summable_of_tail {M : ℕ} (q : ℂ) (x₀ y₀ : ℂ)
    (y : Fin M → ℂ) (z : ℕ → ℂ) (bot₀ top₀ : BoundedString 1)
    (hx : ∀ k : ℕ, x₀ - q * z k ≠ 0)
    (hy₀ : y₀ ≠ 0) (hy : ∀ s : Fin M, y s ≠ 0)
    (hy₀z : ∀ k : ℕ, 1 - y₀ * z k ≠ 0) (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hxy₀ : 1 - x₀ * y₀ ≠ 0) (hxy : ∀ s : Fin M, 1 - x₀ * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      (∀ k : ℕ, K₀ ≤ k → ‖sixVertexCauchyConvAt q x₀ y₀ (z k)‖ < ε) ∧
      ∀ (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q x₀ (y s) (z k)‖ < ε) :
    Summable fun p : BoundedString 1 × BoundedString 1 ↦
      (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ p.1 *
      (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
        (fun s ↦ (y s)⁻¹) z p.1 p.2 *
      (sixVertexDotWeights q).infRowElem 1 1 y₀⁻¹ z p.2 top₀ := by
  obtain ⟨K₀, ε, hε1, hε₀, hε⟩ := htail
  have h3 := split_triple_summable_of_tail q (fun _ : Fin 1 ↦ 1) (Fin.elim0 : Fin 0 → Fin 2)
    (fun _ : Fin M ↦ 1) (fun _ : Fin 1 ↦ 1) (fun _ ↦ x₀) (Fin.elim0 : Fin 0 → ℂ)
    y (fun _ ↦ y₀) z bot₀ top₀ (fun _ k ↦ hx k) (fun r _ ↦ Fin.elim0 r)
    hy (fun _ ↦ hy₀) hyz (fun _ k ↦ hy₀z k)
    (fun _ s ↦ hxy s) (fun _ _ ↦ hxy₀) (fun r _ ↦ Fin.elim0 r)
    (fun r _ ↦ Fin.elim0 r) K₀ ε hε1 (fun _ s k hk ↦ hε s k hk)
    (fun _ _ k hk ↦ hε₀ k hk) (fun r _ _ _ ↦ Fin.elim0 r) (fun r _ _ _ ↦ Fin.elim0 r)
    (by decide) (by omega)
  have hinj : Function.Injective (fun p : BoundedString 1 × BoundedString 1 ↦ (p.1, p.1, p.2)) :=
    fun p₁ p₂ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
  refine (h3.comp_injective hinj).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [multiRowPartitionFn_fin1 (sixVertexWeights_isConserving q),
    multiRowPartitionFn_fin0,
    multiRowDualPartitionFn_fin1 (sixVertexDotWeights_isConserving q)]
  simp only [↓reduceIte, mul_one]
  rfl

/-- Joint `BoundedString 1 × BoundedString 1` summability used to interchange iterated infinite
sums when commuting `N + 1` creation row operators past `M > 0` dotted dual row operators. -/
theorem sixVertex_multiC_multiDDot_prod_summable_of_tail {N M : ℕ} (hM : 0 < M) (q : ℂ)
    (x₀ : ℂ) (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ) (bot₀ top₀ : BoundedString 1)
    (hx₀ : ∀ k : ℕ, x₀ - q * z k ≠ 0) (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hxy₀ : ∀ s : Fin M, 1 - x₀ * y s ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      (∀ (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q x₀ (y s) (z k)‖ < ε) ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    Summable fun p : BoundedString 1 × BoundedString 1 ↦
      (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ p.1 *
      (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1) x z p.1 p.2 *
      (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
        (fun s ↦ (y s)⁻¹) z p.2 top₀ := by
  obtain ⟨K₀, ε, hε1, hε₀, hε⟩ := htail
  have h3 := split_triple_summable_of_tail q (fun _ : Fin 1 ↦ 1) (fun _ : Fin N ↦ 1)
    (fun _ : Fin M ↦ 1) (Fin.elim0 : Fin 0 → Fin 2) (fun _ ↦ x₀) x y
    (Fin.elim0 : Fin 0 → ℂ) z bot₀ top₀ (fun _ k ↦ hx₀ k) hx hy
    (fun s ↦ Fin.elim0 s) hyz (fun s _ ↦ Fin.elim0 s) (fun _ s ↦ hxy₀ s)
    (fun _ s ↦ Fin.elim0 s) hxy (fun _ s ↦ Fin.elim0 s)
    K₀ ε hε1 (fun _ s k hk ↦ hε₀ s k hk) (fun _ s _ _ ↦ Fin.elim0 s)
    hε (fun _ s _ _ ↦ Fin.elim0 s) (by omega) (Nat.add_pos_left hM 0)
  have hinj : Function.Injective (fun p : BoundedString 1 × BoundedString 1 ↦ (p.1, p.2, top₀)) :=
    fun p₁ p₂ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  refine (h3.comp_injective hinj).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [multiRowPartitionFn_fin1 (sixVertexWeights_isConserving q),
    multiRowDualPartitionFn_fin0]
  simp only [↓reduceIte, mul_one]

end Summability

end Combinatorics
