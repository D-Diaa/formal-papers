/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Grid/Cylinder Box-Product Hamiltonicity and Abelian Cayley Edge-Hamiltonicity

This module proves Cartesian product Hamiltonicity for grids $P_m \square P_k$ and prisms/cylinders
$C_k \square P_m$, and proves that every edge of every connected Cayley graph on a finite abelian
group of order at least $3$ lies in a Hamiltonian cycle:

1. `SimpleGraph.isHamiltonian_boxProd_pathGraph`: $(P_m \square P_k)$ is Hamiltonian whenever
   $m \ge 2$, $k \ge 2$, and $\mathrm{Even}\,m \lor \mathrm{Even}\,k$.
2. `SimpleGraph.isHamiltonian_boxProd_cycleGraph_pathGraph`: $(C_k \square P_m)$ is Hamiltonian
   whenever $k \ge 3$ and $m \ge 1$.
3. `SimpleGraph.addCayley_exists_isHamiltonianCycle_mem_edges` and
   `SimpleGraph.mulCayley_exists_isHamiltonianCycle_mem_edges`: in every connected Cayley graph of a
   finite abelian group of order at least $3$, every edge lies in a Hamiltonian cycle.
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### Cartesian Product Hamiltonicity ($P_m \square P_k$ and $C_k \square P_m$) -/

section GridHamiltonicity

private def gridRow (m q : ℕ) : ℕ :=
  if Even m then q else m - 1 - q

private def gridCol (k q r : ℕ) : ℕ :=
  if Even q then 1 + r else k - 1 - r

private lemma gridRow_lt {m q : ℕ} (hq : q < m) : gridRow m q < m := by
  dsimp [gridRow]; split_ifs <;> omega

private lemma gridCol_lt {k q r : ℕ} (hk : 3 ≤ k) (hr : r < k - 1) : gridCol k q r < k := by
  dsimp [gridCol]; split_ifs <;> omega

private lemma gridCol_pos {k q r : ℕ} (hk : 3 ≤ k) (hr : r < k - 1) : 0 < gridCol k q r := by
  dsimp [gridCol]; split_ifs <;> omega

private def snakeTour (m k : ℕ) (hk : 3 ≤ k) (i : Fin (m * k)) : Fin m × Fin k :=
  if hi : i.1 < m then
    (⟨m - 1 - gridRow m i.1, by have := gridRow_lt hi; omega⟩, ⟨0, by omega⟩)
  else
    let p := i.1 - m
    let q := p / (k - 1)
    let r := p % (k - 1)
    have hkp : 0 < k - 1 := by omega
    have hp : p < m * (k - 1) := by
      have hi2 : i.1 < m * k := i.2
      have hmul : m * k = m * (k - 1) + m := by
        rw [Nat.mul_sub_left_distrib, mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right m (by omega))]
      omega
    have hq : q < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : r < k - 1 := Nat.mod_lt p hkp
    (⟨gridRow m q, gridRow_lt hq⟩, ⟨gridCol k q r, gridCol_lt hk hr⟩)

private lemma snakeTour_injective (m k : ℕ) (hk : 3 ≤ k) :
    Function.Injective (snakeTour m k hk) := by
  intro i₁ i₂ heq
  dsimp only [snakeTour] at heq
  split_ifs at heq with h₁ h₂
  · have hrow : m - 1 - gridRow m i₁.1 = m - 1 - gridRow m i₂.1 :=
      congrArg (fun p ↦ p.1.1) heq
    have := gridRow_lt h₁; have := gridRow_lt h₂
    dsimp only [gridRow] at hrow
    apply Fin.ext; split_ifs at hrow <;> omega
  · exfalso
    have hkp : 0 < k - 1 := by omega
    have hr₂ : (i₂.1 - m) % (k - 1) < k - 1 := Nat.mod_lt _ hkp
    have hcol : 0 = gridCol k ((i₂.1 - m) / (k - 1)) ((i₂.1 - m) % (k - 1)) :=
      congrArg (fun p ↦ p.2.1) heq
    have := gridCol_pos hk (q := (i₂.1 - m) / (k - 1)) hr₂
    omega
  · exfalso
    have hkp : 0 < k - 1 := by omega
    have hr₁ : (i₁.1 - m) % (k - 1) < k - 1 := Nat.mod_lt _ hkp
    have hcol : gridCol k ((i₁.1 - m) / (k - 1)) ((i₁.1 - m) % (k - 1)) = 0 :=
      congrArg (fun p ↦ p.2.1) heq
    have := gridCol_pos hk (q := (i₁.1 - m) / (k - 1)) hr₁
    omega
  · have hrow : gridRow m ((i₁.1 - m) / (k - 1)) = gridRow m ((i₂.1 - m) / (k - 1)) :=
      congrArg (fun p ↦ p.1.1) heq
    have hcol : gridCol k ((i₁.1 - m) / (k - 1)) ((i₁.1 - m) % (k - 1)) =
        gridCol k ((i₂.1 - m) / (k - 1)) ((i₂.1 - m) % (k - 1)) :=
      congrArg (fun p ↦ p.2.1) heq
    have hkp : 0 < k - 1 := by omega
    have hmul : m * k = m * (k - 1) + m := by
      rw [Nat.mul_sub_left_distrib, mul_one,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_right m (by omega))]
    have hp₁ : i₁.1 - m < (k - 1) * m := by
      have := i₁.2; have := Nat.mul_comm m (k - 1); omega
    have hp₂ : i₂.1 - m < (k - 1) * m := by
      have := i₂.2; have := Nat.mul_comm m (k - 1); omega
    have hq₁ : (i₁.1 - m) / (k - 1) < m := Nat.div_lt_of_lt_mul hp₁
    have hq₂ : (i₂.1 - m) / (k - 1) < m := Nat.div_lt_of_lt_mul hp₂
    have hqeq : (i₁.1 - m) / (k - 1) = (i₂.1 - m) / (k - 1) := by
      dsimp only [gridRow] at hrow; split_ifs at hrow <;> omega
    rw [hqeq] at hcol
    have hr₁ : (i₁.1 - m) % (k - 1) < k - 1 := Nat.mod_lt _ hkp
    have hr₂ : (i₂.1 - m) % (k - 1) < k - 1 := Nat.mod_lt _ hkp
    have hreq : (i₁.1 - m) % (k - 1) = (i₂.1 - m) % (k - 1) := by
      dsimp only [gridCol] at hcol; split_ifs at hcol <;> omega
    have hpeq : i₁.1 - m = i₂.1 - m := by
      rw [← Nat.div_add_mod (i₁.1 - m) (k - 1), ← Nat.div_add_mod (i₂.1 - m) (k - 1), hqeq, hreq]
    apply Fin.ext; omega

private noncomputable def snakeTourEquiv (m k : ℕ) (hk : 3 ≤ k) :
    Fin (m * k) ≃ Fin m × Fin k :=
  Equiv.ofBijective (snakeTour m k hk)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨snakeTour_injective m k hk, by simp⟩)

private lemma snake_div_mod_lt {p d : ℕ} (hr : p % d + 1 < d) :
    (p + 1) / d = p / d ∧ (p + 1) % d = p % d + 1 := by
  have hd : 0 < d := by omega
  have h0 := Nat.div_add_mod p d
  have h1 : p + 1 = d * (p / d) + (p % d + 1) := by omega
  refine ⟨by conv_lhs => rw [h1]; rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero],
    by conv_lhs => rw [h1]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private lemma snake_div_mod_eq {p d : ℕ} (hd : 0 < d) (hr : p % d + 1 = d) :
    (p + 1) / d = p / d + 1 ∧ (p + 1) % d = 0 := by
  have h0 := Nat.div_add_mod p d
  have h1 : p + 1 = d * (p / d + 1) + 0 := by rw [Nat.mul_add, mul_one]; omega
  refine ⟨by conv_lhs => rw [h1]; simp [hd], by conv_lhs => rw [h1]; simp⟩

private lemma isHamiltonian_of_equiv_fin {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : ℕ} [NeZero N] (hN : Fintype.card V = N) (h3 : 3 ≤ N)
    (e : Fin N ≃ V) (hadj : ∀ i : Fin N, G.Adj (e i) (e (i + 1))) :
    G.IsHamiltonian := by
  subst hN
  rw [isHamiltonian_iff_cycleGraph_isContained h3]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h3
  have hm' : Fintype.card V = (m + 1) + 2 := by omega
  let e' : Fin ((m + 1) + 2) ≃ V := (finCongr hm').symm.trans e
  have hadj' : ∀ i : Fin ((m + 1) + 2), G.Adj (e' i) (e' (i + 1)) := fun i ↦ by
    have h1 : (finCongr hm').symm (i + 1) = (finCongr hm').symm i + 1 := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < (m + 1) + 2), hm']
    change G.Adj (e ((finCongr hm').symm i)) (e ((finCongr hm').symm (i + 1)))
    rw [h1]; exact hadj _
  let f : cycleGraph ((m + 1) + 2) →g G :=
    ⟨e', fun {u v} huv ↦ by
      rw [cycleGraph_adj] at huv
      rcases huv with huv | hvu
      · rw [sub_eq_iff_eq_add'.mp huv]; exact (hadj' v).symm
      · rw [sub_eq_iff_eq_add'.mp hvu]; exact hadj' u⟩
  exact hm' ▸ ⟨⟨f, e'.injective⟩⟩

/-- Adjacency of consecutive vertices along `snakeTour m k hk`:
- for `Even m`, consecutive vertices are adjacent in `(pathGraph m) □ (pathGraph k)` (no modular
  wraparound on column `k`);
- for all `m ≥ 2`, consecutive vertices are adjacent in `(pathGraph m) □ (cycleGraph k)`. -/
private lemma snakeTour_step_props (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k)
    [NeZero (m * k)] (i : Fin (m * k)) :
    let a := snakeTour m k hk i
    let b := snakeTour m k hk (i + 1)
    ((a.1.1 + 1 = b.1.1 ∨ b.1.1 + 1 = a.1.1) ∧ a.2 = b.2) ∨
      (a.1 = b.1 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1 ∨
        (¬ Even m ∧ a.2.1 = k - 1 ∧ b.2.1 = 0))) := by
  have hmk : 6 ≤ m * k := Nat.mul_le_mul hm hk
  have h1lt : 1 < m * k := by omega
  have hsucc : (i + 1).1 = (i.1 + 1) % (m * k) := by
    simp [Fin.val_add, Nat.mod_eq_of_lt h1lt]
  have hlt_eq : ∀ {j : Fin (m * k)} (hj : j.1 < m),
      (snakeTour m k hk j).1.1 = m - 1 - gridRow m j.1 ∧ (snakeTour m k hk j).2.1 = 0 :=
    fun hj ↦ by simp [snakeTour, hj]
  have hge_eq : ∀ {j : Fin (m * k)} (hj : ¬ j.1 < m),
      (snakeTour m k hk j).1.1 = gridRow m ((j.1 - m) / (k - 1)) ∧
        (snakeTour m k hk j).2.1 = gridCol k ((j.1 - m) / (k - 1)) ((j.1 - m) % (k - 1)) :=
    fun hj ↦ by simp [snakeTour, hj]
  by_cases hi_last : i.1 + 1 = m * k
  · have h2m : 2 * m ≤ m * k := by rw [mul_comm 2 m]; exact Nat.mul_le_mul_left m (by omega)
    have hi_m : ¬ i.1 < m := by omega
    have h0_val : (i + 1).1 = 0 := by rw [hsucc, hi_last, Nat.mod_self]
    have h0_m : (i + 1).1 < m := by rw [h0_val]; omega
    have hkp : 0 < k - 1 := by omega
    have hp_eq : i.1 - m = (k - 1) * (m - 1) + (k - 2) := by
      zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ m by omega, show m ≤ i.1 by omega]
      have hiZ : (i.1 : ℤ) + 1 = (m : ℤ) * (k : ℤ) := by exact_mod_cast hi_last
      have hident :
          ((k : ℤ) - 1) * ((m : ℤ) - 1) + ((k : ℤ) - 2) = (m : ℤ) * (k : ℤ) - 1 - (m : ℤ) := by
        ring
      linarith
    have hq_eq : (i.1 - m) / (k - 1) = m - 1 := by
      rw [hp_eq, Nat.mul_add_div hkp, Nat.div_eq_of_lt (by omega : k - 2 < k - 1), add_zero]
    have hr_eq : (i.1 - m) % (k - 1) = k - 2 := by
      rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - 2 < k - 1)]
    obtain ⟨hr1, hc1⟩ := hge_eq hi_m
    obtain ⟨hr2, hc2⟩ := hlt_eq h0_m
    rw [hq_eq] at hr1 hc1; rw [hr_eq] at hc1; rw [h0_val] at hr2
    right
    refine ⟨Fin.ext (by rw [hr1, hr2]; dsimp [gridRow]; split_ifs <;> omega), ?_⟩
    rw [hc1, hc2]
    by_cases hev : Even m
    · have hnot : ¬ Even (m - 1) := by rw [Nat.even_sub (by omega : 1 ≤ m)]; simp [hev]
      right; left
      simp [gridCol, hnot]; omega
    · have hev1 : Even (m - 1) := by rw [Nat.even_sub (by omega : 1 ≤ m)]; simp [hev]
      right; right
      refine ⟨hev, ?_, rfl⟩
      simp [gridCol, hev1]; omega
  · have hval : (i + 1).1 = i.1 + 1 := by rw [hsucc, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : i.1 + 1 < m
    · have hi_m : i.1 < m := by omega
      have hsucc_m : (i + 1).1 < m := by rw [hval]; exact h1
      obtain ⟨hr1, hc1⟩ := hlt_eq hi_m
      obtain ⟨hr2, hc2⟩ := hlt_eq hsucc_m
      rw [hval] at hr2
      left
      exact ⟨by rw [hr1, hr2]; dsimp [gridRow]; split_ifs <;> omega, Fin.ext (hc1.trans hc2.symm)⟩
    · by_cases h2 : i.1 + 1 = m
      · have hi_m : i.1 < m := by omega
        have hsucc_m : ¬ (i + 1).1 < m := by rw [hval, h2]; omega
        obtain ⟨hr1, hc1⟩ := hlt_eq hi_m
        obtain ⟨hr2, hc2⟩ := hge_eq hsucc_m
        rw [hval, h2, Nat.sub_self, Nat.zero_div] at hr2 hc2
        rw [Nat.zero_mod] at hc2
        right
        refine ⟨Fin.ext (by rw [hr1, hr2]; dsimp [gridRow]; split_ifs <;> omega), ?_⟩
        left; rw [hc1, hc2]; simp [gridCol]
      · have hi_m : ¬ i.1 < m := by omega
        have hsucc_m : ¬ (i + 1).1 < m := by rw [hval]; omega
        have hkp : 0 < k - 1 := by omega
        have hp_succ : (i + 1).1 - m = (i.1 - m) + 1 := by rw [hval]; omega
        obtain ⟨hr1, hc1⟩ := hge_eq hi_m
        obtain ⟨hr2, hc2⟩ := hge_eq hsucc_m
        rw [hp_succ] at hr2 hc2
        by_cases hmod : (i.1 - m) % (k - 1) + 1 < k - 1
        · obtain ⟨hq_eq, hr_eq⟩ := snake_div_mod_lt hmod
          rw [hq_eq] at hr2 hc2; rw [hr_eq] at hc2
          right
          refine ⟨Fin.ext (hr1.trans hr2.symm), ?_⟩
          rw [hc1, hc2]; dsimp [gridCol]
          by_cases hevq : Even ((i.1 - m) / (k - 1))
          · left; simp [hevq]; omega
          · right; left; simp [hevq]; omega
        · have hr_eq_d : (i.1 - m) % (k - 1) + 1 = k - 1 := by
            have := Nat.mod_lt (i.1 - m) hkp; omega
          obtain ⟨hq_eq, hr_eq⟩ := snake_div_mod_eq hkp hr_eq_d
          rw [hq_eq] at hr2 hc2; rw [hr_eq] at hc2
          left
          have hp_lt : (i.1 - m) + 1 < (k - 1) * m := by
            zify [show 1 ≤ k by omega, show m ≤ i.1 by omega]
            have : (i.1 : ℤ) + 1 < (m : ℤ) * (k : ℤ) :=
              by exact_mod_cast (show i.1 + 1 < m * k by omega)
            linarith
          have hq1_lt : (i.1 - m) / (k - 1) + 1 < m := by
            rw [← hq_eq]; exact Nat.div_lt_of_lt_mul hp_lt
          refine ⟨by rw [hr1, hr2]; dsimp [gridRow]; split_ifs <;> omega,
            Fin.ext (by
              rw [hc1, hc2]; dsimp [gridCol]; simp only [Nat.even_add_one]; split_ifs <;> omega)⟩

/-- **Cartesian Product of Paths ($P_m \square P_k$)**: `(pathGraph m) □ (pathGraph k)` is
Hamiltonian whenever `2 ≤ m`, `2 ≤ k`, and `Even m ∨ Even k`. -/
theorem isHamiltonian_boxProd_pathGraph {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (heven : Even m ∨ Even k) : ((pathGraph m) □ (pathGraph k)).IsHamiltonian := by
  -- Helper when `Even m`:
  have aux : ∀ {a b : ℕ}, 2 ≤ a → 2 ≤ b → Even a →
      ((pathGraph a) □ (pathGraph b)).IsHamiltonian := by
    intro a b ha hb heva
    by_cases hb2 : b = 2
    · subst hb2
      let tour2 : Fin (2 * a) → Fin a × Fin 2 := fun i ↦
        if hi : i.1 < a then (⟨i.1, hi⟩, 0) else (⟨2 * a - 1 - i.1, by omega⟩, 1)
      have hinj : Function.Injective tour2 := by
        intro i₁ i₂ heq; dsimp [tour2] at heq
        split_ifs at heq with h₁ h₂
        · exact Fin.ext (congrArg (fun p ↦ p.1.1) heq)
        · have h2 := congrArg Prod.snd heq; dsimp at h2; exact absurd h2 (by decide)
        · have h2 := congrArg Prod.snd heq; dsimp at h2; exact absurd h2 (by decide)
        · have h1 : 2 * a - 1 - i₁.1 = 2 * a - 1 - i₂.1 := congrArg (fun p ↦ p.1.1) heq
          have := i₁.2; have := i₂.2; apply Fin.ext; omega
      let e2 : Fin (2 * a) ≃ Fin a × Fin 2 :=
        Equiv.ofBijective tour2 ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨hinj, by simp [mul_comm]⟩)
      have _ : NeZero (2 * a) := ⟨by omega⟩
      have htour2_lt : ∀ (j : Fin (2 * a)) (hj : j.1 < a), tour2 j = (⟨j.1, hj⟩, 0) :=
        fun j hj ↦ dite_eq_left hj
      have htour2_ge : ∀ (j : Fin (2 * a)) (hj : ¬ j.1 < a),
          tour2 j = (⟨2 * a - 1 - j.1, by omega⟩, 1) :=
        fun j hj ↦ dite_eq_right hj
      refine isHamiltonian_of_equiv_fin (by simp [mul_comm]) (by omega) e2 fun i ↦ ?_
      have hsucc : (i + 1).1 = (i.1 + 1) % (2 * a) := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * a)]
      change ((pathGraph a) □ (pathGraph 2)).Adj (tour2 i) (tour2 (i + 1))
      by_cases hlast : i.1 + 1 = 2 * a
      · have hi_a : ¬ i.1 < a := by omega
        have h0 : (i + 1).1 = 0 := by rw [hsucc, hlast, Nat.mod_self]
        have h0_a : (i + 1).1 < a := by omega
        rw [htour2_ge i hi_a, htour2_lt (i + 1) h0_a, boxProd_adj, pathGraph_adj, pathGraph_adj]
        right
        exact ⟨Or.inr rfl, Fin.ext (by dsimp; rw [h0]; omega)⟩
      · have hval : (i + 1).1 = i.1 + 1 := by rw [hsucc, Nat.mod_eq_of_lt (by omega)]
        by_cases hlt : i.1 + 1 < a
        · have h1 : i.1 < a := by omega
          have h2 : (i + 1).1 < a := by omega
          rw [htour2_lt i h1, htour2_lt (i + 1) h2, boxProd_adj, pathGraph_adj]
          exact Or.inl ⟨Or.inl (by dsimp; omega), rfl⟩
        · by_cases heq_a : i.1 + 1 = a
          · have h1 : i.1 < a := by omega
            have h2 : ¬ (i + 1).1 < a := by omega
            rw [htour2_lt i h1, htour2_ge (i + 1) h2, boxProd_adj, pathGraph_adj, pathGraph_adj]
            exact Or.inr ⟨Or.inl rfl, Fin.ext (by dsimp; omega)⟩
          · have h1 : ¬ i.1 < a := by omega
            have h2 : ¬ (i + 1).1 < a := by omega
            rw [htour2_ge i h1, htour2_ge (i + 1) h2, boxProd_adj, pathGraph_adj]
            exact Or.inl ⟨Or.inr (by dsimp; omega), rfl⟩
    · have hb3 : 3 ≤ b := by omega
      have _ : NeZero (a * b) := ⟨by have := Nat.mul_le_mul ha hb3; omega⟩
      refine isHamiltonian_of_equiv_fin (by simp) (by have := Nat.mul_le_mul ha hb3; omega)
        (snakeTourEquiv a b hb3) fun i ↦ ?_
      change ((pathGraph a) □ (pathGraph b)).Adj (snakeTour a b hb3 i) (snakeTour a b hb3 (i + 1))
      rw [boxProd_adj, pathGraph_adj, pathGraph_adj]
      rcases snakeTour_step_props a b ha hb3 i with ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩
      · exact Or.inl ⟨hrow, hcol⟩
      · refine Or.inr ⟨?_, hrow⟩
        rcases hcol with h | h | ⟨hneva, _, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hneva heva)
  rcases heven with hevm | hevk
  · exact aux hm hk hevm
  · exact (Iso.isHamiltonian_iff (boxProdComm (pathGraph k) (pathGraph m))).mp (aux hk hm hevk)

/-- **Cartesian Product of Cycle and Path ($C_k \square P_m$)**: `(cycleGraph k) □ (pathGraph m)`
is Hamiltonian whenever `3 ≤ k` and `1 ≤ m`. -/
theorem isHamiltonian_boxProd_cycleGraph_pathGraph {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    ((cycleGraph k) □ (pathGraph m)).IsHamiltonian := by
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n + 3 = k := ⟨k - 3, by omega⟩
    subst hn
    -- `(cycleGraph (n + 3)) □ (pathGraph 1) ≃g cycleGraph (n + 3)`!
    let iso : cycleGraph (n + 3) ≃g (cycleGraph (n + 3)) □ (pathGraph 1) :=
      { toFun := fun x ↦ (x, 0)
        invFun := fun p ↦ p.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y)
        map_rel_iff' := by
          intro a b
          simp [boxProd_adj] }
    have hC : (cycleGraph (n + 3)).IsHamiltonian := fun _ ↦
      ⟨0, cycleGraph.cycle n, Walk.IsHamiltonianCycle.cycleGraph_cycle n⟩
    exact (Iso.isHamiltonian_iff iso).mp hC
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n + 3 = k := ⟨k - 3, by omega⟩
    subst hn
    suffices ((pathGraph m) □ (cycleGraph (n + 3))).IsHamiltonian from
      (Iso.isHamiltonian_iff (boxProdComm (pathGraph m) (cycleGraph (n + 3)))).mp this
    have _ : NeZero (m * (n + 3)) := ⟨by have := Nat.mul_le_mul hm2 hk; omega⟩
    refine isHamiltonian_of_equiv_fin (by simp) (by have := Nat.mul_le_mul hm2 hk; omega)
      (snakeTourEquiv m (n + 3) hk) fun i ↦ ?_
    change ((pathGraph m) □ (cycleGraph (n + 3))).Adj
      (snakeTour m (n + 3) hk i) (snakeTour m (n + 3) hk (i + 1))
    rw [boxProd_adj, pathGraph_adj]
    rcases snakeTour_step_props m (n + 3) hm2 hk i with ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩
    · exact Or.inl ⟨hrow, hcol⟩
    · refine Or.inr ⟨?_, hrow⟩
      rw [cycleGraph_adj]
      have h1lt : 1 < n + 3 := by omega
      rcases hcol with h | h | ⟨_, ha, hb⟩
      · right
        have hba : (snakeTour m (n + 3) hk (i + 1)).2 =
            (snakeTour m (n + 3) hk i).2 + 1 := Fin.ext (by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt, h,
            Nat.mod_eq_of_lt (Fin.is_lt _)])
        rw [hba]; exact add_sub_cancel_left _ 1
      · left
        have hab : (snakeTour m (n + 3) hk i).2 =
            (snakeTour m (n + 3) hk (i + 1)).2 + 1 := Fin.ext (by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt, h,
            Nat.mod_eq_of_lt (Fin.is_lt _)])
        rw [hab]; exact add_sub_cancel_left _ 1
      · right
        have hba : (snakeTour m (n + 3) hk (i + 1)).2 =
            (snakeTour m (n + 3) hk i).2 + 1 := Fin.ext (by
          simp [Fin.val_add, Nat.mod_eq_of_lt h1lt, ha, hb])
        rw [hba]; exact add_sub_cancel_left _ 1

end GridHamiltonicity

/-! ### Edge-Hamiltonicity of Connected Finite Abelian Cayley Graphs -/

section AbelianCayleyEdgeHamiltonian

/-- Build an explicit `G.Walk (e 0) (e 0)` satisfying `IsHamiltonianCycle` and containing every
consecutive edge `s(e i, e (i + 1))` from a cyclic tour `e : Fin N ≃ V` (`3 ≤ N`). -/
private lemma exists_isHamiltonianCycle_of_equiv_fin {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : ℕ} [NeZero N] (hN : Fintype.card V = N) (h3 : 3 ≤ N)
    (e : Fin N ≃ V) (hadj : ∀ i : Fin N, G.Adj (e i) (e (i + 1))) :
    ∃ (u : V) (C : G.Walk u u), C.IsHamiltonianCycle ∧
      ∀ i : Fin N, s(e i, e (i + 1)) ∈ C.edges := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n + 3 = N := ⟨N - 3, by omega⟩
  subst hn
  let f : cycleGraph (n + 3) →g G :=
    ⟨e, fun {u v} huv ↦ by
      rw [cycleGraph_adj] at huv
      rcases huv with huv | hvu
      · rw [sub_eq_iff_eq_add'.mp huv]; exact (hadj v).symm
      · rw [sub_eq_iff_eq_add'.mp hvu]; exact hadj u⟩
  let C₀ : (cycleGraph (n + 3)).Walk 0 0 := cycleGraph.cycle n
  have hC₀ : C₀.IsHamiltonianCycle := Walk.IsHamiltonianCycle.cycleGraph_cycle n
  let C : G.Walk (e 0) (e 0) := C₀.map f
  have hC_cyc : C.IsCycle := hC₀.isCycle.map e.injective
  have hC_len : C.length = Fintype.card V := by
    rw [Walk.length_map, hC₀.length_eq, Fintype.card_fin, hN]
  have hC_ham : C.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hC_cyc, hC_len⟩
  refine ⟨e 0, C, hC_ham, fun i ↦ ?_⟩
  have hi_adj : (cycleGraph (n + 3)).Adj i (i + 1) := by
    rw [cycleGraph_adj]; right; exact add_sub_cancel_left i 1
  have hall_edges : ∀ d ∈ (cycleGraph (n + 3)).edgeFinset, d ∈ C₀.edges := by
    have hsub : C₀.edges.toFinset ⊆ (cycleGraph (n + 3)).edgeFinset := by
      intro d hd
      exact Set.mem_toFinset.mpr (C₀.edges_subset_edgeSet (List.mem_toFinset.mp hd))
    have hcard_C₀ : C₀.edges.toFinset.card = n + 3 := by
      rw [List.toFinset_card_of_nodup hC₀.isCycle.edges_nodup, Walk.length_edges,
        hC₀.length_eq, Fintype.card_fin]
    have hcard_all : (cycleGraph (n + 3)).edgeFinset.card ≤ n + 3 := by
      have hsum := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
      have hdeg2 : ∀ v : Fin (n + 3), (cycleGraph (n + 3)).degree v = 2 := fun _ ↦
        cycleGraph_degree_three_le
      rw [Finset.sum_congr rfl fun v _ ↦ hdeg2 v, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro d hd
    exact List.mem_toFinset.mp (heq ▸ hd)
  have hmem₀ : s(i, i + 1) ∈ C₀.edges :=
    hall_edges s(i, i + 1)
      (Set.mem_toFinset.mpr ((cycleGraph (n + 3)).mem_edgeSet.mpr hi_adj))
  rw [Walk.edges_map, List.mem_map]
  exact ⟨s(i, i + 1), hmem₀, rfl⟩

/-- Shrink a symmetric generating finset `T` disjoint from `{s₀, -s₀}` to a minimal `T₀ ⊆ T` such
that `{s₀, -s₀} ∪ T₀` still generates `A`. -/
private lemma shrink_symm_rel_pair {A : Type*} [AddCommGroup A] [DecidableEq A] (s₀ : A) :
    ∀ (n : ℕ) (T : Finset A), T.card = n → (0 : A) ∉ T → s₀ ∉ T → -s₀ ∉ T →
      (∀ x ∈ T, -x ∈ T) → AddSubgroup.closure (({s₀, -s₀} ∪ T : Finset A) : Set A) = ⊤ →
      ∃ T₀ : Finset A, T₀ ⊆ T ∧ (0 : A) ∉ T₀ ∧ s₀ ∉ T₀ ∧ -s₀ ∉ T₀ ∧ (∀ x ∈ T₀, -x ∈ T₀) ∧
        AddSubgroup.closure (({s₀, -s₀} ∪ T₀ : Finset A) : Set A) = ⊤ ∧
        ∀ t ∈ T₀,
          AddSubgroup.closure (({s₀, -s₀} ∪ ((T₀.erase t).erase (-t)) : Finset A) : Set A) ≠ ⊤
  | n, T, hcard, h0, hs₀, hns₀, hsymm, hgen => by
    classical
    by_cases hmin : ∀ t ∈ T,
        AddSubgroup.closure (({s₀, -s₀} ∪ ((T.erase t).erase (-t)) : Finset A) : Set A) ≠ ⊤
    · exact ⟨T, Finset.Subset.rfl, h0, hs₀, hns₀, hsymm, hgen, hmin⟩
    · push Not at hmin
      obtain ⟨t, htT, htgen⟩ := hmin
      let T' : Finset A := (T.erase t).erase (-t)
      have hsub : T' ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hlt : T'.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨hsub, fun h ↦ ?_⟩
        exact Finset.notMem_erase t _ (Finset.mem_of_mem_erase (h htT))
      have hsymm' : ∀ x ∈ T', -x ∈ T' := by
        intro x hx
        have hxt : x ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hxnt : x ≠ -t := Finset.ne_of_mem_erase hx
        refine Finset.mem_erase.mpr ⟨fun h ↦ hxt (neg_injective (by simpa using h)), ?_⟩
        refine Finset.mem_erase.mpr ⟨fun h ↦ hxnt ?_, hsymm x (hsub hx)⟩
        calc
          x = -(-x) := (neg_neg x).symm
          _ = -t := by rw [h]
      obtain ⟨T₀, hT₀sub, hT₀0, hT₀s, hT₀ns, hT₀symm, hT₀gen, hT₀min⟩ :=
        shrink_symm_rel_pair s₀ T'.card T' rfl (fun h ↦ h0 (hsub h)) (fun h ↦ hs₀ (hsub h))
          (fun h ↦ hns₀ (hsub h)) hsymm' htgen
      exact ⟨T₀, hT₀sub.trans hsub, hT₀0, hT₀s, hT₀ns, hT₀symm, hT₀gen, hT₀min⟩
  termination_by n => n

/-- Core inductive proof that every generator `s₀ ∈ S` of a finite abelian group `A` of order
`N ≥ 3` traverses an edge `s(0, s₀)` of some Hamiltonian cycle of `addCayley S`. -/
private lemma addCayley_finset_edge_in_hamiltonianCycle :
    ∀ (N : ℕ), 3 ≤ N →
      ∀ (A : Type _) [AddCommGroup A] [Fintype A] [DecidableEq A],
        Fintype.card A = N →
        ∀ (S : Finset A) (s₀ : A), (0 : A) ∉ S → s₀ ∈ S → (∀ x ∈ S, -x ∈ S) →
          AddSubgroup.closure (S : Set A) = ⊤ →
          ∃ (u : A) (C : (addCayley (S : Set A)).Walk u u),
            C.IsHamiltonianCycle ∧ s(0, s₀) ∈ C.edges := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N IH =>
    intro hN A _ _ _ hcardA S_init s₀ h0_init hs₀_init hsymm_init hgen_init
    classical
    have hs₀_ne0 : s₀ ≠ 0 := fun h ↦ h0_init (h ▸ hs₀_init)
    let T_init : Finset A := (S_init.erase s₀).erase (-s₀)
    have hT_sub : T_init ⊆ S_init := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hT_symm : ∀ x ∈ T_init, -x ∈ T_init := by
      intro x hx
      have hxs : x ≠ s₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hxns : x ≠ -s₀ := Finset.ne_of_mem_erase hx
      refine Finset.mem_erase.mpr ⟨fun h ↦ hxs (neg_injective (by simpa using h)), ?_⟩
      refine Finset.mem_erase.mpr ⟨fun h ↦ hxns ?_, hsymm_init x (hT_sub hx)⟩
      calc
        x = -(-x) := (neg_neg x).symm
        _ = -s₀ := by rw [h]
    have hunion_init : ({s₀, -s₀} ∪ T_init : Finset A) = S_init := by
      ext x
      simp only [T_init, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase]
      by_cases hxs : x = s₀
      · subst hxs; simp [hs₀_init]
      · by_cases hxns : x = -s₀
        · subst hxns; simp [hsymm_init s₀ hs₀_init]
        · simp [hxs, hxns]
    obtain ⟨T, hT₀_sub, hT0, hTs₀, hTns₀, hTsymm, hTgen, hTmin⟩ :=
      shrink_symm_rel_pair s₀ T_init.card T_init rfl (fun h ↦ h0_init (hT_sub h))
        (fun h ↦ Finset.notMem_erase s₀ _ (Finset.mem_of_mem_erase h))
        (Finset.notMem_erase (-s₀) _) hT_symm (hunion_init.symm ▸ hgen_init)
    let S : Finset A := {s₀, -s₀} ∪ T
    have hS_sub_init : S ⊆ S_init := by
      rw [← hunion_init]
      exact Finset.union_subset_union Finset.Subset.rfl hT₀_sub
    suffices ∃ (u : A) (C : (addCayley (S : Set A)).Walk u u),
        C.IsHamiltonianCycle ∧ s(0, s₀) ∈ C.edges by
      obtain ⟨u, C, hC, heC⟩ := this
      have hle : addCayley (S : Set A) ≤ addCayley (S_init : Set A) :=
        addCayley_mono (Finset.coe_subset.mpr hS_sub_init)
      refine ⟨u, C.mapLe hle, ?_, ?_⟩
      · exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
          ⟨hC.isCycle.map (f := Hom.ofLE hle) Function.injective_id,
            by rw [Walk.length_mapLe, hC.length_eq]⟩
      · simpa [Walk.mapLe] using heC
    have hs₀S : s₀ ∈ S := Finset.mem_union_left _ (by simp)
    have h0S : (0 : A) ∉ S := by
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨hs₀_ne0.symm, fun h ↦ hs₀_ne0 (neg_eq_zero.mp h.symm)⟩, hT0⟩
    have hadj_s₀ : ∀ a : A, (addCayley (S : Set A)).Adj a (a + s₀) := fun a ↦
      (addCayley_adj _ _ _).mpr ⟨fun h ↦ hs₀_ne0 (by simpa using h.symm),
        Or.inl (by simpa using hs₀S)⟩
    -- Case 1: `T = ∅` -> `A` is cyclic generated by `s₀`, so `i ↦ i • s₀` is a Hamilton cycle
    -- whose edge `0 → 1` IS `s(0, s₀)`!
    by_cases hT_emp : T = ∅
    · have hgen_s₀ : AddSubgroup.zmultiples s₀ = ⊤ := by
        rw [eq_top_iff, ← hTgen, hT_emp, Finset.union_empty, AddSubgroup.closure_le]
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with hxs | hxns
        · rw [hxs]; exact AddSubgroup.mem_zmultiples s₀
        · rw [hxns]; exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples s₀)
      have hord : addOrderOf s₀ = N := by
        rw [← Fintype.card_zmultiples (x := s₀), ← Nat.card_eq_fintype_card, hgen_s₀]
        exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).trans
          ((Nat.card_eq_fintype_card (α := A)).trans hcardA)
      have hfin_s₀ : IsOfFinAddOrder s₀ := addOrderOf_pos_iff.mp (by omega)
      have _ : NeZero N := ⟨by omega⟩
      let cyc : Fin N → A := fun i ↦ i.1 • s₀
      have hcyc_inj : Function.Injective cyc := by
        intro i₁ i₂ heq
        have hmod := hfin_s₀.nsmul_inj_mod.mp heq
        rw [hord, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
        exact Fin.ext hmod
      let e1 : Fin N ≃ A :=
        Equiv.ofBijective cyc ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨hcyc_inj, by simp [hcardA]⟩)
      have he1_adj : ∀ i : Fin N, (addCayley (S : Set A)).Adj (e1 i) (e1 (i + 1)) := fun i ↦ by
        change (addCayley (S : Set A)).Adj (i.1 • s₀) ((i + 1).1 • s₀)
        by_cases hi : i.1 + 1 < N
        · have hval : (i + 1).1 = i.1 + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hi]
          rw [hval, add_nsmul, one_nsmul]; exact hadj_s₀ _
        · have hi_eq : i.1 + 1 = N := by omega
          have hval : (i + 1).1 = 0 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N), hi_eq]
          rw [hval, zero_nsmul]
          have hstep : i.1 • s₀ + s₀ = 0 := by
            calc
              i.1 • s₀ + s₀ = (i.1 + 1) • s₀ := by rw [add_nsmul, one_nsmul]
              _ = addOrderOf s₀ • s₀ := by rw [hi_eq, hord]
              _ = 0 := addOrderOf_nsmul_eq_zero s₀
          simpa [hstep] using hadj_s₀ (i.1 • s₀)
      obtain ⟨u, C, hC, hall⟩ := exists_isHamiltonianCycle_of_equiv_fin hcardA hN e1 he1_adj
      refine ⟨u, C, hC, ?_⟩
      have h01 : s(e1 0, e1 (0 + 1)) = s(0, s₀) := by
        have h1 : (0 + 1 : Fin N).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N)]
        change s((0 : ℕ) • s₀, (0 + 1 : Fin N).1 • s₀) = s(0, s₀)
        rw [h1, zero_nsmul, one_nsmul]
      have hmem0 := hall 0
      rwa [h01] at hmem0
    · -- Case 2: `T` is nonempty! Pick `t ∈ T` and let `S' = {s₀, -s₀} ∪ ((T.erase t).erase (-t))`,
      -- `K = AddSubgroup.closure S' ≠ ⊤` (`m = K.index ≥ 2`, `s₀ ∈ K` so `k = |K| ≥ 2`)!
      obtain ⟨t, htT⟩ := Finset.nonempty_iff_ne_empty.mpr hT_emp
      let T' : Finset A := (T.erase t).erase (-t)
      let S' : Finset A := {s₀, -s₀} ∪ T'
      let K : AddSubgroup A := AddSubgroup.closure (S' : Set A)
      have hK_ne : K ≠ ⊤ := hTmin t htT
      have htS : t ∈ S := Finset.mem_union_right _ htT
      have ht0 : t ≠ 0 := fun h ↦ hT0 (h ▸ htT)
      have hadj_t : ∀ a : A, (addCayley (S : Set A)).Adj a (a + t) := fun a ↦
        (addCayley_adj _ _ _).mpr ⟨fun h ↦ ht0 (by simpa using h.symm),
          Or.inl (by simpa using htS)⟩
      have hS'_sub : S' ⊆ S :=
        Finset.union_subset_union Finset.Subset.rfl
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have hs₀_S' : s₀ ∈ S' := Finset.mem_union_left _ (by simp)
      have hs₀_K : s₀ ∈ K := AddSubgroup.subset_closure hs₀_S'
      let m : ℕ := K.index
      let k : ℕ := Nat.card K
      have hfinQ : Finite (A ⧸ K) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
      have hm_ge : 2 ≤ m := AddSubgroup.one_lt_index_of_ne_top hK_ne
      have hkm : k * m = N := by
        rw [← hcardA, ← Nat.card_eq_fintype_card]; exact AddSubgroup.card_mul_index K
      have hk_ge2 : 2 ≤ k := by
        rw [show k = Fintype.card K from Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff.mpr
          ⟨0, ⟨s₀, hs₀_K⟩, fun h ↦ hs₀_ne0 (congrArg Subtype.val h).symm⟩
      have hk_lt : k < N := by nlinarith
      -- Quotient `A ⧸ K` is cyclic of order `m` generated by `q = QuotientAddGroup.mk t`
      let q : A ⧸ K := QuotientAddGroup.mk t
      have hq_gen : AddSubgroup.zmultiples q = ⊤ := by
        let Q : AddSubgroup A :=
          AddSubgroup.comap (QuotientAddGroup.mk' K) (AddSubgroup.zmultiples q)
        have hSQ : (S : Set A) ⊆ Q := by
          intro x hx
          change QuotientAddGroup.mk' K x ∈ AddSubgroup.zmultiples q
          by_cases hxt : x = t
          · subst hxt; exact AddSubgroup.mem_zmultiples q
          · by_cases hxnt : x = -t
            · subst hxnt; rw [map_neg]; exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples q)
            · have hxS' : x ∈ S' := by
                simp only [S, S', T', Finset.mem_coe, Finset.mem_union, Finset.mem_erase] at hx ⊢
                rcases hx with h | h
                · exact Or.inl h
                · exact Or.inr ⟨hxnt, hxt, h⟩
              rw [QuotientAddGroup.mk'_apply,
                (QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.subset_closure hxS')]
              exact AddSubgroup.zero_mem _
        have htopQ : Q = ⊤ := eq_top_iff.mpr (hTgen ▸ (AddSubgroup.closure_le Q).mpr hSQ)
        rw [eq_top_iff]; intro y _
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
        have haQ : a ∈ Q := htopQ ▸ AddSubgroup.mem_top a
        exact haQ
      have hord_q : addOrderOf q = m := by
        let _ : Fintype (A ⧸ K) := Fintype.ofFinite (A ⧸ K)
        rw [← Fintype.card_zmultiples (x := q), ← Nat.card_eq_fintype_card, hq_gen]
        exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
      have hq_fin : IsOfFinAddOrder q := addOrderOf_pos_iff.mp (by omega)
      let φ : Fin m × K → A := fun p ↦ p.1.1 • t + p.2.1
      have hφ_inj : Function.Injective φ := by
        intro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ heq
        have hmk_eq := congrArg (QuotientAddGroup.mk' K) heq
        simp only [φ, map_add, map_nsmul, QuotientAddGroup.mk'_apply,
          (QuotientAddGroup.eq_zero_iff x₁.1).mpr x₁.2,
          (QuotientAddGroup.eq_zero_iff x₂.1).mpr x₂.2, add_zero] at hmk_eq
        have hmod := hq_fin.nsmul_inj_mod.mp hmk_eq
        rw [hord_q, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
        obtain rfl : j₁ = j₂ := Fin.ext hmod
        exact Prod.ext rfl (Subtype.ext (add_left_cancel heq))
      have hK_card : Fintype.card K = k := (Nat.card_eq_fintype_card (α := K)).symm
      let φEquiv : Fin m × K ≃ A :=
        Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨hφ_inj, by simp [hK_card, mul_comm m k, hkm, hcardA]⟩)
      -- Subcase 2a: `k = 2` (`K = {0, s₀}`)! Use `tour2` whose wrap step `2m - 1 → 0` traverses
      -- `s(s₀, 0) = s(0, s₀)`!
      by_cases hk_eq2 : k = 2
      · let v2 : Fin 2 → K := fun j ↦ if j = 0 then 0 else ⟨s₀, hs₀_K⟩
        have hv2_inj : Function.Injective v2 := by
          intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂
          · rfl
          · exact absurd (congrArg Subtype.val h) hs₀_ne0.symm
          · exact absurd (congrArg Subtype.val h) hs₀_ne0
          · rfl
        let v2Equiv : Fin 2 ≃ K :=
          Equiv.ofBijective v2 ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨hv2_inj, by simp [hK_card, hk_eq2]⟩)
        let tour2 : Fin (2 * m) → Fin m × Fin 2 := fun i ↦
          if hi : i.1 < m then (⟨i.1, hi⟩, 0) else (⟨2 * m - 1 - i.1, by omega⟩, 1)
        have htour2_inj : Function.Injective tour2 := by
          intro i₁ i₂ heq; dsimp [tour2] at heq; split_ifs at heq with h₁ h₂
          · exact Fin.ext (congrArg (fun p ↦ p.1.1) heq)
          · have h2 := congrArg Prod.snd heq; dsimp at h2; exact absurd h2 (by decide)
          · have h2 := congrArg Prod.snd heq; dsimp at h2; exact absurd h2 (by decide)
          · have h1 : 2 * m - 1 - i₁.1 = 2 * m - 1 - i₂.1 := congrArg (fun p ↦ p.1.1) heq
            have := i₁.2; have := i₂.2; apply Fin.ext; omega
        let tour2Equiv : Fin (2 * m) ≃ Fin m × Fin 2 :=
          Equiv.ofBijective tour2 ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨htour2_inj, by simp [mul_comm]⟩)
        let e2 : Fin (2 * m) ≃ A :=
          tour2Equiv.trans ((Equiv.prodCongr (Equiv.refl (Fin m)) v2Equiv).trans φEquiv)
        have _ : NeZero (2 * m) := ⟨by omega⟩
        have hN2 : N = 2 * m := by rw [← hkm, hk_eq2]
        have he2_lt : ∀ j : Fin (2 * m), j.1 < m → e2 j = j.1 • t := fun j hj ↦ by
          change φ ((tour2 j).1, v2 ((tour2 j).2)) = j.1 • t
          simp [φ, tour2, hj, v2]
        have he2_ge : ∀ j : Fin (2 * m), ¬ j.1 < m → e2 j = (2 * m - 1 - j.1) • t + s₀ :=
          fun j hj ↦ by
            change φ ((tour2 j).1, v2 ((tour2 j).2)) = _
            simp [φ, tour2, hj, v2]
        have he2_adj : ∀ i : Fin (2 * m), (addCayley (S : Set A)).Adj (e2 i) (e2 (i + 1)) := by
          intro i
          have hsucc : (i + 1).1 = (i.1 + 1) % (2 * m) := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
          by_cases hlast : i.1 + 1 = 2 * m
          · have hi_m : ¬ i.1 < m := by omega
            have h0_val : (i + 1).1 = 0 := by rw [hsucc, hlast, Nat.mod_self]
            have h0_m : (i + 1).1 < m := by omega
            rw [he2_ge i hi_m, he2_lt (i + 1) h0_m, h0_val, show 2 * m - 1 - i.1 = 0 by omega,
              zero_nsmul, zero_add]
            simpa using (hadj_s₀ 0).symm
          · have hval : (i + 1).1 = i.1 + 1 := by rw [hsucc, Nat.mod_eq_of_lt (by omega)]
            by_cases hltm : i.1 + 1 < m
            · rw [he2_lt i (by omega), he2_lt (i + 1) (by omega), hval, add_nsmul, one_nsmul]
              exact hadj_t _
            · by_cases heqm : i.1 + 1 = m
              · rw [he2_lt i (by omega), he2_ge (i + 1) (by omega),
                  show 2 * m - 1 - (i + 1).1 = i.1 by omega]
                exact hadj_s₀ _
              · rw [he2_ge i (by omega), he2_ge (i + 1) (by omega),
                  show 2 * m - 1 - i.1 = (2 * m - 1 - (i + 1).1) + 1 by omega,
                  add_nsmul, one_nsmul, add_right_comm _ t s₀]
                exact (hadj_t _).symm
        obtain ⟨u, C, hC, hall⟩ :=
          exists_isHamiltonianCycle_of_equiv_fin (hcardA.trans hN2) (hN2 ▸ hN) e2 he2_adj
        refine ⟨u, C, hC, ?_⟩
        let i_last : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
        have h_next : i_last + 1 = 0 := by
          apply Fin.ext
          simp [i_last, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
            show 2 * m - 1 + 1 = 2 * m by omega]
        have he_last : e2 i_last = s₀ := by
          rw [he2_ge i_last (by simp [i_last]; omega)]
          simp [i_last]
        have he_zero : e2 0 = 0 := by
          rw [he2_lt 0 (by simp; omega)]
          simp
        have hedge := hall i_last
        rw [h_next, he_last, he_zero, Sym2.eq_swap] at hedge
        exact hedge
      · -- Subcase 2b: `3 ≤ k < N`! By strong induction on `K`, find a Hamiltonian cycle `CK` on
        -- `K` traversing `s(0, ⟨s₀, hs₀_K⟩)`, turn it into `vK : Fin k ≃ K` with `{vK 0, vK 1} =
        -- {0, ⟨s₀, hs₀_K⟩}`, lift via `snakeTourEquiv m k hk3` (whose step `m - 1 → m` uses `(r₀,
        -- vK 0) → (r₀, vK 1)`!), and translate by `-(r₀ • t)`!
        have hk3 : 3 ≤ k := by omega
        let S_K : Finset K := S'.subtype (· ∈ K)
        have hS_K_0 : (0 : K) ∉ S_K := fun h ↦ h0S (hS'_sub (Finset.mem_subtype.mp h))
        have hs₀_SK : (⟨s₀, hs₀_K⟩ : K) ∈ S_K := Finset.mem_subtype.mpr hs₀_S'
        have hS'_symm : ∀ x ∈ S', -x ∈ S' := by
          intro x hx
          simp only [S', T', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase] at hx ⊢
          rcases hx with (hxs | hxns) | ⟨hxnt, hxt, hxT⟩
          · rw [hxs]; exact Or.inl (Or.inr rfl)
          · rw [hxns, neg_neg]; exact Or.inl (Or.inl rfl)
          · refine Or.inr ⟨fun h ↦ hxt (neg_injective (by simpa using h)),
              fun h ↦ hxnt (by rw [← neg_neg x, h]),
              hTsymm x hxT⟩
        have hS_K_symm : ∀ x ∈ S_K, -x ∈ S_K := fun x hx ↦
          Finset.mem_subtype.mpr (hS'_symm x.1 (Finset.mem_subtype.mp hx))
        have hS_K_gen : AddSubgroup.closure (S_K : Set K) = ⊤ := by
          rw [eq_top_iff]; intro x _
          have hle : AddSubgroup.closure (S' : Set A) ≤
              (AddSubgroup.closure (S_K : Set K)).map K.subtype := by
            rw [AddSubgroup.closure_le]; intro y hy
            exact ⟨⟨y, AddSubgroup.subset_closure hy⟩,
              AddSubgroup.subset_closure (by simpa [S_K] using hy), rfl⟩
          obtain ⟨z, hz, hzx⟩ := hle x.2
          exact (Subtype.ext hzx) ▸ hz
        obtain ⟨uK, CK, hCK_ham, he_CK⟩ :=
          IH k hk_lt hk3 K hK_card S_K ⟨s₀, hs₀_K⟩ hS_K_0 hs₀_SK hS_K_symm hS_K_gen
        -- Rotate `CK` to `0 : K`; since `s(0, ⟨s₀, hs₀_K⟩) ∈ CK.edges`, either step `0 → 1` or
        -- step `k - 1 → 0` of `CK_rot = CK.rotate 0` is `⟨s₀, hs₀_K⟩`; reversing `CK_rot` if
        -- needed makes `CK'.getVert 0 = 0` and `CK'.getVert 1 = ⟨s₀, hs₀_K⟩`!!
        have h0_mem : (0 : K) ∈ CK.support := hCK_ham.mem_support 0
        let CK₀ := CK.rotate 0 h0_mem
        have hCK₀_ham : CK₀.IsHamiltonianCycle := hCK_ham.rotate h0_mem
        have he_CK₀ : s((0 : K), ⟨s₀, hs₀_K⟩) ∈ CK₀.edges :=
          (CK.rotate_edges 0 h0_mem).mem_iff.mpr he_CK
        -- Check if the FIRST edge of `CK₀` is `s(0, ⟨s₀, hs₀_K⟩)`; if not, since `0` has degree `2`
        -- in the simple cycle `CK₀`, `s(0, ⟨s₀, hs₀_K⟩)` MUST be the LAST edge of `CK₀`, i.e., the
        -- FIRST edge of `CK₀.reverse`!
        let CK₁ : (addCayley (S_K : Set K)).Walk 0 0 :=
          if CK₀.getVert 1 = ⟨s₀, hs₀_K⟩ then CK₀ else CK₀.reverse
        have hCK₁_ham : CK₁.IsHamiltonianCycle := by
          dsimp [CK₁]; split_ifs; exacts [hCK₀_ham, hCK₀_ham.reverse]
        have hCK₁_v1 : CK₁.getVert 1 = ⟨s₀, hs₀_K⟩ := by
          dsimp [CK₁]
          split_ifs with h1
          · exact h1
          · -- Show `s(0, ⟨s₀, hs₀_K⟩)` is the last edge of `CK₀`!
            -- Any edge `e ∈ CK₀.edges` incident to `0` must be either the first edge (when `0` is
            -- at index `0`) or the last edge (when `0` is at index `k`), because `CK₀.tail` has
            -- `0` ONLY at its end!
            cases hCK₀_eq : CK₀ with
            | nil => exact False.elim (hCK₀_ham.isCycle.not_nil (hCK₀_eq ▸ Walk.Nil.nil))
            | @cons _ w _ hadj_first rest =>
              rw [hCK₀_eq, Walk.edges_cons, List.mem_cons] at he_CK₀
              rcases he_CK₀ with hfirst | hrest
              · exfalso
                apply h1
                rw [hCK₀_eq, Walk.getVert_cons_succ, Walk.getVert_zero]
                rcases Sym2.eq_iff.mp hfirst with ⟨_, hw⟩ | ⟨_, hs0_eq⟩
                · exact hw.symm
                · exact False.elim (hs₀_ne0 (congrArg Subtype.val hs0_eq))
              · have hnd_rest : rest.support.Nodup := by
                  have hnd := hCK₀_ham.isCycle.support_nodup
                  simpa [hCK₀_eq] using hnd
                have hlast_edge : ∀ {a b : K} (q : (addCayley (S_K : Set K)).Walk a b),
                    b = 0 → q.support.Nodup → s((0 : K), ⟨s₀, hs₀_K⟩) ∈ q.edges →
                    q.reverse.getVert 1 = ⟨s₀, hs₀_K⟩ := by
                  intro a b q
                  induction q with
                  | nil => simp
                  | @cons x y z hxy q' ih =>
                    intro hbz hnd_q hmem_q
                    rw [Walk.edges_cons, List.mem_cons] at hmem_q
                    have hx_ne0 : x ≠ 0 := by
                      rw [Walk.support_cons, List.nodup_cons] at hnd_q
                      exact fun hx0 ↦ hnd_q.1 (hx0 ▸ hbz ▸ q'.end_mem_support)
                    rcases hmem_q with hhead | htail
                    · rcases Sym2.eq_iff.mp hhead with ⟨h0x, _⟩ | ⟨h0y, hsx⟩
                      · exact False.elim (hx_ne0 h0x.symm)
                      · cases q' with
                        | nil =>
                          simp [← hsx]
                        | @cons _ w' _ _ q'' =>
                          rw [Walk.support_cons, Walk.support_cons, List.nodup_cons,
                            List.nodup_cons] at hnd_q
                          have hyz : z = y := hbz.trans h0y
                          exact False.elim (hnd_q.2.1 (hyz ▸ q''.end_mem_support))
                    · rw [Walk.support_cons, List.nodup_cons] at hnd_q
                      have hih := ih hbz hnd_q.2 htail
                      have hq'_pos : 1 ≤ q'.reverse.length := by
                        rw [Walk.length_reverse]
                        cases q' with
                        | nil => simp at htail
                        | cons _ _ => simp
                      rw [Walk.reverse_cons, Walk.getVert_append', ite_eq_left hq'_pos]
                      exact hih
                have hrest_pos : 1 ≤ rest.reverse.length := by
                  rw [Walk.length_reverse]
                  have hlen0 : CK₀.length = k := hCK₀_ham.length_eq.trans hK_card
                  rw [hCK₀_eq, Walk.length_cons] at hlen0
                  omega
                rw [Walk.reverse_cons, Walk.getVert_append', ite_eq_left hrest_pos]
                exact hlast_edge rest rfl hnd_rest hrest
        -- Extract `vK : Fin k ≃ K` from `CK₁.dropLast : Walk 0 (CK₁.getVert (k - 1))`!
        have hpK : CK₁.dropLast.IsHamiltonian := hCK₁_ham.isHamiltonian_dropLast
        have hlen_supp : CK₁.dropLast.support.length = k := hpK.length_support.trans hK_card
        let vK : Fin k ≃ K := (finCongr hlen_supp.symm).trans hpK.getVertEquiv
        have _ : NeZero k := ⟨by omega⟩
        have hvK_val : ∀ j : Fin k, vK j = CK₁.getVert j.1 := by
          intro j
          change CK₁.dropLast.getVert j.1 = CK₁.getVert j.1
          have hlen_CK₁ : CK₁.length = k := hCK₁_ham.length_eq.trans hK_card
          -- `CK₁ = CK₁.dropLast.concat ...` or prove `dropLast.getVert n = getVert n` for `n < k`:
          have hlt_len : j.1 < CK₁.length := hlen_CK₁.symm ▸ j.2
          -- General helper: for any non-nil walk `W`, `W.dropLast.getVert n = W.getVert n` when
          -- `n < W.length`!
          have hdrop_get : ∀ {x y : K} (W : (addCayley (S_K : Set K)).Walk x y) (n : ℕ),
              n < W.length → W.dropLast.getVert n = W.getVert n := by
            intro x y W
            induction W with
            | nil => intro n hn; simp at hn
            | @cons a b c hab W' ih =>
              intro n hn
              cases W' with
              | nil =>
                have hn0 : n = 0 := by
                  rw [Walk.length_cons, Walk.length_nil] at hn
                  omega
                subst hn0; rfl
              | @cons _ d _ hbd W'' =>
                cases n with
                | zero => rfl
                | succ n' =>
                  change
                    (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbd W'').dropLast).getVert
                    (n' + 1) = _
                  rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ]
                  exact ih n' (by rw [Walk.length_cons] at hn; omega)
          exact hdrop_get CK₁ j.1 hlt_len
        have hvK_0 : vK 0 = 0 := by rw [hvK_val 0, Fin.val_zero, Walk.getVert_zero]
        have hvK_1 : vK ⟨1, by omega⟩ = ⟨s₀, hs₀_K⟩ := by rw [hvK_val]; exact hCK₁_v1
        have hvK_adj : ∀ c : Fin k,
            (addCayley (S_K : Set K)).Adj (vK c) (vK (c + 1)) := by
          intro c
          have hlen_CK₁ : CK₁.length = k := hCK₁_ham.length_eq.trans hK_card
          rw [hvK_val c, hvK_val (c + 1)]
          by_cases hc_last : c.1 + 1 = k
          · have hnext0 : (c + 1).1 = 0 := by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k), hc_last]
            rw [hnext0, Walk.getVert_zero]
            have hadj_last :
                (addCayley (S_K : Set K)).Adj (CK₁.getVert c.1) (CK₁.getVert CK₁.length) := by
              have hidx : CK₁.length = c.1 + 1 := by omega
              rw [hidx]
              exact CK₁.adj_getVert_succ (by omega)
            simpa only [Walk.getVert_length] using hadj_last
          · have hnext : (c + 1).1 = c.1 + 1 := by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
                Nat.mod_eq_of_lt (by omega : c.1 + 1 < k)]
            rw [hnext]
            exact CK₁.adj_getVert_succ (by omega)
        -- Lift `vK` along `snakeTourEquiv m k hk3`!
        let e3_raw : Fin (m * k) ≃ A :=
          (snakeTourEquiv m k hk3).trans ((Equiv.prodCongr (Equiv.refl (Fin m)) vK).trans φEquiv)
        have _ : NeZero (m * k) := ⟨by have := Nat.mul_le_mul hm_ge hk3; omega⟩
        have hmk3 : 3 ≤ m * k := by have := Nat.mul_le_mul hm_ge hk3; omega
        have he3_adj : ∀ i : Fin (m * k),
            (addCayley (S : Set A)).Adj (e3_raw i) (e3_raw (i + 1)) := by
          intro i
          change (addCayley (S : Set A)).Adj
            ((snakeTour m k hk3 i).1.1 • t + (vK (snakeTour m k hk3 i).2).1)
            ((snakeTour m k hk3 (i + 1)).1.1 • t + (vK (snakeTour m k hk3 (i + 1)).2).1)
          have hK_to_A : ∀ {c₁ c₂ : Fin k},
              (addCayley (S_K : Set K)).Adj (vK c₁) (vK c₂) →
              ∀ r : ℕ, (addCayley (S : Set A)).Adj (r • t + (vK c₁).1) (r • t + (vK c₂).1) := by
            intro c₁ c₂ hadjK r
            rw [addCayley_adj] at hadjK
            rw [← addCayleyAddLeftIso_apply (S : Set A) (r • t),
              ← addCayleyAddLeftIso_apply (S : Set A) (r • t),
              (addCayleyAddLeftIso (S : Set A) _).map_rel_iff, addCayley_adj]
            refine ⟨fun h ↦ hadjK.1 (Subtype.ext h), ?_⟩
            rcases hadjK.2 with hmem | hmem
            · exact Or.inl (hS'_sub (Finset.mem_subtype.mp hmem))
            · exact Or.inr (hS'_sub (Finset.mem_subtype.mp hmem))
          rcases snakeTour_step_props m k hm_ge hk3 i with ⟨(hrow | hrow), hcol⟩ | ⟨hrow, hcol⟩
          · rw [hcol, ← hrow, add_nsmul, one_nsmul, add_right_comm _ t]; exact hadj_t _
          · rw [hcol, ← hrow, add_nsmul, one_nsmul, add_right_comm _ t]; exact (hadj_t _).symm
          · rw [hrow]
            have h1k : 1 < k := by omega
            rcases hcol with h | h | ⟨_, ha, hb⟩
            · have hc : (snakeTour m k hk3 i).2 + 1 = (snakeTour m k hk3 (i + 1)).2 := Fin.ext (by
                rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1k, h,
                  Nat.mod_eq_of_lt (Fin.is_lt _)])
              rw [← hc]; exact hK_to_A (hvK_adj _) _
            · have hc : (snakeTour m k hk3 (i + 1)).2 + 1 = (snakeTour m k hk3 i).2 := Fin.ext (by
                rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1k, h,
                  Nat.mod_eq_of_lt (Fin.is_lt _)])
              rw [← hc]; exact (hK_to_A (hvK_adj _) _).symm
            · have hc : (snakeTour m k hk3 i).2 + 1 = (snakeTour m k hk3 (i + 1)).2 :=
                Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt h1k, ha, hb,
                  show k - 1 + 1 = k by omega])
              rw [← hc]; exact hK_to_A (hvK_adj _) _
        -- At `i₀ = ⟨m - 1, ...⟩`, `snakeTour` steps from `(r₀, 0)` to `(r₀, 1)`, so `e3_raw` steps
        -- from `r₀ • t + 0` to `r₀ • t + s₀`! Translating by `-(r₀ • t)` gives `s(0, s₀)`!
        obtain ⟨u_raw, C_raw, hC_raw, hall_raw⟩ :=
          exists_isHamiltonianCycle_of_equiv_fin (hcardA.trans (by rw [mul_comm, hkm])) hmk3
            e3_raw he3_adj
        have hm_lt_mk : m < m * k := lt_mul_of_one_lt_right (by omega) (by omega)
        let i₀ : Fin (m * k) := ⟨m - 1, by omega⟩
        have hi₀_next : i₀ + 1 = ⟨m, hm_lt_mk⟩ := by
          apply Fin.ext
          have h1lt : 1 < m * k := by omega
          have hsum_lt : m - 1 + 1 < m * k := by omega
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt]
          change (m - 1 + 1) % (m * k) = m
          rw [Nat.mod_eq_of_lt hsum_lt]
          omega
        have hi₀_lt : i₀.1 < m := by change m - 1 < m; omega
        have hm_not_lt : ¬ (⟨m, hm_lt_mk⟩ : Fin (m * k)).1 < m := by simp
        let r₀ : ℕ := (snakeTour m k hk3 i₀).1.1
        have hr₀_eq : (snakeTour m k hk3 (i₀ + 1)).1.1 = r₀ := by
          rw [hi₀_next]
          dsimp only [r₀, snakeTour]
          rw [dite_eq_right hm_not_lt, dite_eq_left hi₀_lt]
          change gridRow m ((m - m) / (k - 1)) = m - 1 - gridRow m (m - 1)
          rw [Nat.sub_self, Nat.zero_div]
          dsimp [gridRow]
          split_ifs <;> omega
        have hc₀_eq : (snakeTour m k hk3 i₀).2 = 0 := by
          apply Fin.ext
          dsimp [snakeTour]
          rw [dite_eq_left hi₀_lt]
          rfl
        have hc₁_eq : (snakeTour m k hk3 (i₀ + 1)).2 = ⟨1, by omega⟩ := by
          apply Fin.ext
          rw [hi₀_next]
          dsimp only [snakeTour]
          rw [dite_eq_right hm_not_lt]
          change gridCol k ((m - m) / (k - 1)) ((m - m) % (k - 1)) = 1
          rw [Nat.sub_self, Nat.zero_div, Nat.zero_mod]
          simp [gridCol]
        have he_i₀ : e3_raw i₀ = r₀ • t := by
          change (snakeTour m k hk3 i₀).1.1 • t + (vK (snakeTour m k hk3 i₀).2).1 = r₀ • t
          rw [hc₀_eq, hvK_0]; simp [r₀]
        have he_i₁ : e3_raw (i₀ + 1) = r₀ • t + s₀ := by
          change (snakeTour m k hk3 (i₀ + 1)).1.1 • t +
            (vK (snakeTour m k hk3 (i₀ + 1)).2).1 = r₀ • t + s₀
          rw [hr₀_eq, hc₁_eq, hvK_1]
        have hedge_raw : s(r₀ • t, r₀ • t + s₀) ∈ C_raw.edges := by
          simpa [he_i₀, he_i₁] using hall_raw i₀
        let shiftIso := addCayleyAddLeftIso (S : Set A) (-(r₀ • t))
        refine ⟨shiftIso u_raw, C_raw.map shiftIso.toHom, hC_raw.map shiftIso.bijective, ?_⟩
        rw [Walk.edges_map, List.mem_map]
        refine ⟨s(r₀ • t, r₀ • t + s₀), hedge_raw, ?_⟩
        change s(-(r₀ • t) + r₀ • t, -(r₀ • t) + (r₀ • t + s₀)) = s(0, s₀)
        simp

/-- **Abelian Cayley Edge-Hamiltonicity (Additive)**: in every connected Cayley graph
`SimpleGraph.addCayley S` on a finite abelian group `A` of order at least `3`, every edge lies in a
Hamiltonian cycle. -/
theorem addCayley_exists_isHamiltonianCycle_mem_edges {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] {S : Set A} (hconn : (addCayley S).Connected) (hcard : 3 ≤ Fintype.card A)
    {e : Sym2 A} (he : e ∈ (addCayley S).edgeSet) :
    ∃ (u : A) (C : (addCayley S).Walk u u), C.IsHamiltonianCycle ∧ e ∈ C.edges := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    have hab : (addCayley S).Adj a b := (addCayley S).mem_edgeSet.mp he
    -- Translate by `-a` so the edge becomes `s(0, b - a)`!
    let s₀ : A := -a + b
    have hs₀_ne0 : s₀ ≠ 0 := fun h ↦ hab.ne (by
      have := eq_of_neg_add_eq_zero h
      exact this)
    let SymS : Finset A :=
      Finset.univ.filter fun x : A ↦ x ≠ 0 ∧ (x ∈ S ∨ -x ∈ S)
    have hGraphEq : addCayley (SymS : Set A) = addCayley S := by
      ext x y
      simp only [addCayley_adj, Finset.mem_coe, SymS, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩⟩
        · exact ⟨hne, Or.inl h1⟩
        · exact ⟨hne, Or.inr (by simpa [neg_add_rev] using h1)⟩
        · exact ⟨hne, Or.inr h2⟩
        · exact ⟨hne, Or.inl (by simpa [neg_add_rev] using h2)⟩
      · rintro ⟨hne, h1 | h2⟩
        · exact ⟨hne, Or.inl ⟨fun h0 ↦ hne (eq_of_neg_add_eq_zero h0), Or.inl h1⟩⟩
        · exact ⟨hne, Or.inr ⟨fun h0 ↦ hne (eq_of_neg_add_eq_zero h0).symm, Or.inl h2⟩⟩
    have hs₀_mem : s₀ ∈ SymS := by
      rw [addCayley_adj] at hab
      simp only [SymS, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hs₀_ne0, ?_⟩
      rcases hab.2 with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ?_
        have hneg : -s₀ = -b + a := by simp [s₀, add_comm]
        rwa [hneg]
    have h0_not : (0 : A) ∉ SymS := by simp [SymS]
    have hSym_symm : ∀ x ∈ SymS, -x ∈ SymS := by
      intro x hx
      simp only [SymS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨neg_ne_zero.mpr hx.1, by simpa [or_comm] using hx.2⟩
    have hgen : AddSubgroup.closure (SymS : Set A) = ⊤ := by
      have hconn' : (addCayley (SymS : Set A)).Connected := hGraphEq.symm ▸ hconn
      have := (connected_addCayley_iff_closure_eq_top (s := (SymS : Set A))).mp hconn'
      simpa [h0_not] using this
    obtain ⟨u₀, C₀, hC₀, he₀⟩ :=
      addCayley_finset_edge_in_hamiltonianCycle (Fintype.card A) hcard A rfl SymS s₀ h0_not
        hs₀_mem hSym_symm hgen
    -- Transfer along `hGraphEq` and translate by `+a`!
    let C₁ : (addCayley S).Walk u₀ u₀ :=
      C₀.transfer (addCayley S) (fun e he ↦ hGraphEq ▸ C₀.edges_subset_edgeSet he)
    have hC₁ : C₁.IsHamiltonianCycle := (Walk.isHamiltonianCycle_transfer _).mpr hC₀
    have he₁ : s(0, s₀) ∈ C₁.edges := by simpa [C₁] using he₀
    let shiftA := addCayleyAddLeftIso S a
    refine ⟨shiftA u₀, C₁.map shiftA.toHom, hC₁.map shiftA.bijective, ?_⟩
    rw [Walk.edges_map, List.mem_map]
    refine ⟨s(0, s₀), he₁, ?_⟩
    change s(a + 0, a + (-a + b)) = s(a, b)
    simp

/-- **Unconditional Abelian Cayley Edge-Hamiltonicity (Multiplicative)**: in every connected Cayley
graph `SimpleGraph.mulCayley S` on a finite commutative group `G` of order at least `3`, every edge
lies in a Hamiltonian cycle. -/
theorem mulCayley_exists_isHamiltonianCycle_mem_edges {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {S : Set G} (hconn : (mulCayley S).Connected) (hcard : 3 ≤ Fintype.card G)
    {e : Sym2 G} (he : e ∈ (mulCayley S).edgeSet) :
    ∃ (u : G) (C : (mulCayley S).Walk u u), C.IsHamiltonianCycle ∧ e ∈ C.edges := by
  let _ : Fintype (Additive G) := Fintype.ofEquiv G Additive.ofMul
  let S_add : Set (Additive G) := Additive.ofMul '' S
  let iso : mulCayley S ≃g addCayley S_add :=
    { toEquiv := Additive.ofMul
      map_rel_iff' := by
        intro x y
        simp only [addCayley_adj, mulCayley_adj, Additive.ofMul.injective.ne_iff]
        refine and_congr_right fun _ ↦ ?_
        have hmem : ∀ z : G, Additive.ofMul z ∈ S_add ↔ z ∈ S := fun z ↦
          ⟨fun ⟨w, hw, hzw⟩ ↦ Additive.ofMul.injective hzw ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
        exact or_congr (hmem (x⁻¹ * y)) (hmem (y⁻¹ * x)) }
  have hconn_add : (addCayley S_add).Connected := iso.symm.connected_iff.mpr hconn
  have hcard_add : 3 ≤ Fintype.card (Additive G) :=
    (Fintype.card_congr (Additive.ofMul (α := G))) ▸ hcard
  have he_add : Sym2.map iso e ∈ (addCayley S_add).edgeSet := by
    induction e using Sym2.ind with
    | _ a b =>
      exact (addCayley S_add).mem_edgeSet.mpr
        (iso.map_rel_iff.mpr ((mulCayley S).mem_edgeSet.mp he))
  obtain ⟨u, C, hC, heC⟩ :=
    addCayley_exists_isHamiltonianCycle_mem_edges hconn_add hcard_add he_add
  refine ⟨iso.symm u, C.map iso.symm.toHom, hC.map iso.symm.bijective, ?_⟩
  rw [Walk.edges_map, List.mem_map]
  refine ⟨Sym2.map iso e, heC, ?_⟩
  induction e using Sym2.ind with
  | _ a b => simp [iso]

end AbelianCayleyEdgeHamiltonian

end SimpleGraph
