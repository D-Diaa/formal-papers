module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DyadicKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Dyadic Discrepancy Splitting for Separated Blaschke Sequences

This module proves the purely elementary, integral-free dyadic discrepancy splitting theorem
(`Complex.exists_discrepancy_split_of_separated`) needed for Hoffman's splitting theorem:

Given any Blaschke sequence $z : \iota \to \mathbb{D}$ that is $\varepsilon$-separated in the
pseudo-hyperbolic metric ($\varepsilon \in (0, 1/2]$), there exists a partition
$\iota = A_1 \sqcup A_2$ and a constant $C \ge 0$ such that for every $w \in \mathbb{D}$,
$$
  \left|\sum_{j \in A_1} \bigl(1 - \rho_{\mathrm{ph}}(w, z_j)^2\bigr)
      - \sum_{j \in A_2} \bigl(1 - \rho_{\mathrm{ph}}(w, z_j)^2\bigr)\right| \le C.
$$
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

section GreedyTreeSigns

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

/-- Greedy sign selection on a finite set of bounded nonnegative weights. -/
private lemma exists_greedy_signs {α : Type*} (B : Finset α)
    (q : α → ℝ) {R S₀ : ℝ} (hS₀ : |S₀| ≤ R)
    (hq : ∀ j ∈ B, 0 ≤ q j ∧ q j ≤ R) :
    ∃ σ : α → Bool, |S₀ + ∑ j ∈ B, boolSign (σ j) * q j| ≤ R := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ true, by simpa using hS₀⟩
  | @insert a B' ha ih =>
    obtain ⟨σ', hσ'⟩ := ih (fun j hj ↦ hq j (Finset.mem_insert_of_mem hj))
    set T : ℝ := S₀ + ∑ j ∈ B', boolSign (σ' j) * q j
    have haq := hq a (Finset.mem_insert_self a B')
    let b : Bool := decide (T < 0)
    let σ : α → Bool := fun j ↦ if j = a then b else σ' j
    refine ⟨σ, ?_⟩
    have hsum : ∑ j ∈ insert a B', boolSign (σ j) * q j =
        boolSign b * q a + ∑ j ∈ B', boolSign (σ' j) * q j := by
      rw [Finset.sum_insert ha]
      congr 1
      · simp [σ]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
        simp [σ, hja]
    rw [hsum, show S₀ + (boolSign b * q a + ∑ j ∈ B', boolSign (σ' j) * q j) =
      T + boolSign b * q a by dsimp only [T]; ring]
    rw [abs_le] at hσ' ⊢
    by_cases hT : T < 0
    · have hb : boolSign b = 1 := by simp [b, hT, boolSign]
      rw [hb, one_mul]
      constructor <;> linarith
    · have hb : boolSign b = -1 := by simp [b, hT, boolSign]
      rw [hb, neg_one_mul]
      constructor <;> linarith

private lemma sum_range_two_mul (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Algebraic summation by parts on the finite dyadic tree of depth `M ≥ 1`. -/
private lemma dyadic_tree_summation_by_parts (M : ℕ) (hM : 1 ≤ M)
    (Φ Δ w : ℕ → ℕ → ℝ)
    (hrel_top : ∀ k < 2 ^ M, w M k = Δ M k)
    (hrel_mid : ∀ m, 1 ≤ m → m < M → ∀ k < 2 ^ m,
      w m k = Δ m k - Δ (m + 1) (2 * k) - Δ (m + 1) (2 * k + 1)) :
    ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), Φ m k * w m k =
      (∑ k ∈ Finset.range 2, Φ 1 k * Δ 1 k) +
        ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m),
          (Φ m k - Φ (m - 1) (k / 2)) * Δ m k := by
  have hregrp : ∀ m : ℕ,
      ∑ k ∈ Finset.range (2 ^ (m + 1)), Φ m (k / 2) * Δ (m + 1) k =
        ∑ k ∈ Finset.range (2 ^ m),
          Φ m k * (Δ (m + 1) (2 * k) + Δ (m + 1) (2 * k + 1)) := by
    intro m
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [hpow, sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]; ring
  have hmid_sum : ∀ m ∈ Finset.Icc 1 (M - 1),
      ∑ k ∈ Finset.range (2 ^ m), Φ m k * w m k =
        (∑ k ∈ Finset.range (2 ^ m), Φ m k * Δ m k) -
          ∑ k ∈ Finset.range (2 ^ (m + 1)), Φ m (k / 2) * Δ (m + 1) k := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_lt : m < M := by have := (Finset.mem_Icc.mp hm).2; omega
    rw [hregrp m, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hrel_mid m hm1 hm_lt k (Finset.mem_range.mp hk)]; ring
  have htop_sum : ∑ k ∈ Finset.range (2 ^ M), Φ M k * w M k =
      ∑ k ∈ Finset.range (2 ^ M), Φ M k * Δ M k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hrel_top k (Finset.mem_range.mp hk)]
  have hsplit_lhs : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), Φ m k * w m k =
      (∑ m ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.range (2 ^ m), Φ m k * w m k) +
        ∑ k ∈ Finset.range (2 ^ M), Φ M k * w M k := by
    have hIcc : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hsplit_rhs_pos : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), Φ m k * Δ m k =
      (∑ k ∈ Finset.range 2, Φ 1 k * Δ 1 k) +
        ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m), Φ m k * Δ m k := by
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one]
  have hshift_neg : ∑ m ∈ Finset.Icc 2 M,
        ∑ k ∈ Finset.range (2 ^ m), Φ (m - 1) (k / 2) * Δ m k =
      ∑ m ∈ Finset.Icc 1 (M - 1),
        ∑ k ∈ Finset.range (2 ^ (m + 1)), Φ m (k / 2) * Δ (m + 1) k := by
    refine Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega), by omega⟩)
      (fun m hm ↦ by
        have h2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hsub : m - 1 + 1 = m := by omega
        rw [hsub])
  have hlhs_expand : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), Φ m k * w m k =
      (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), Φ m k * Δ m k) -
        ∑ m ∈ Finset.Icc 1 (M - 1),
          ∑ k ∈ Finset.range (2 ^ (m + 1)), Φ m (k / 2) * Δ (m + 1) k := by
    rw [hsplit_lhs, Finset.sum_congr rfl hmid_sum, Finset.sum_sub_distrib, htop_sum]
    have hIcc : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hrhs_expand : ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m),
        (Φ m k - Φ (m - 1) (k / 2)) * Δ m k =
      (∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m), Φ m k * Δ m k) -
        ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m), Φ (m - 1) (k / 2) * Δ m k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs_expand, hsplit_rhs_pos, hrhs_expand, hshift_neg]
  ring

/-- Bottom-up greedy sign construction on a finite dyadic tree of depth `M ≥ 1`, recursing on
`d = M - m`. -/
private noncomputable def dyadicTreeBuild {α : Type*} (boxFin : ℕ → ℕ → Finset α)
    (q : α → ℝ) (hq : ∀ m k, ∀ j ∈ boxFin m k, 0 ≤ q j ∧ q j ≤ 2 * (1 / 2 : ℝ) ^ m)
    (M : ℕ) (hM : 1 ≤ M) :
    (d : ℕ) →
      { p : (ℕ → ℕ → α → Bool) × (ℕ → ℕ → ℝ) //
        (∀ m, M - d ≤ m → m ≤ M → ∀ k < 2 ^ m, |p.2 m k| ≤ 2 * (1 / 2 : ℝ) ^ m) ∧
        (∀ k < 2 ^ M, p.2 M k = ∑ j ∈ boxFin M k, boolSign (p.1 M k j) * q j) ∧
        (∀ m, M - d ≤ m → m < M → ∀ k < 2 ^ m,
          p.2 m k = (∑ j ∈ boxFin m k, boolSign (p.1 m k j) * q j) +
            p.2 (m + 1) (2 * k) + p.2 (m + 1) (2 * k + 1)) }
  | 0 =>
    let pick : ∀ k, { σ : α → Bool // |∑ j ∈ boxFin M k, boolSign (σ j) * q j| ≤
        2 * (1 / 2 : ℝ) ^ M } := fun k ↦
      let hex := exists_greedy_signs (boxFin M k) q (R := 2 * (1 / 2 : ℝ) ^ M) (S₀ := 0)
        (by rw [abs_zero]; positivity) (hq M k)
      ⟨Classical.choose hex, by simpa using Classical.choose_spec hex⟩
    ⟨(fun _ k ↦ (pick k).1, fun _ k ↦ ∑ j ∈ boxFin M k, boolSign ((pick k).1 j) * q j),
      ⟨fun m hm1 hm2 k _ ↦ by
        have heq : m = M := by omega
        rw [heq]; exact (pick k).2,
       fun _ _ ↦ rfl,
       fun m hm1 hm2 ↦ by omega⟩⟩
  | d + 1 =>
    let prev := dyadicTreeBuild boxFin q hq M hM d
    let m₀ : ℕ := M - (d + 1)
    have hm₀_lt : m₀ < M := by dsimp only [m₀]; omega
    let S₀ : ℕ → ℝ := fun k ↦
      if k < 2 ^ m₀ then prev.1.2 (m₀ + 1) (2 * k) + prev.1.2 (m₀ + 1) (2 * k + 1) else 0
    let pick : ∀ k, { σ : α → Bool //
        |S₀ k + ∑ j ∈ boxFin m₀ k, boolSign (σ j) * q j| ≤ 2 * (1 / 2 : ℝ) ^ m₀ } := fun k ↦
      have hS₀ : |S₀ k| ≤ 2 * (1 / 2 : ℝ) ^ m₀ := by
        dsimp only [S₀]
        split_ifs with hcond
        · have h2k : 2 * k < 2 ^ (m₀ + 1) := by rw [pow_succ]; omega
          have h2k1 : 2 * k + 1 < 2 ^ (m₀ + 1) := by rw [pow_succ]; omega
          have hb1 := prev.2.1 (m₀ + 1) (by omega) (by omega) (2 * k) h2k
          have hb2 := prev.2.1 (m₀ + 1) (by omega) (by omega) (2 * k + 1) h2k1
          have hpow : (1 / 2 : ℝ) ^ (m₀ + 1) = (1 / 2) * (1 / 2 : ℝ) ^ m₀ := by
            rw [pow_succ]; ring
          calc |prev.1.2 (m₀ + 1) (2 * k) + prev.1.2 (m₀ + 1) (2 * k + 1)|
              ≤ |prev.1.2 (m₀ + 1) (2 * k)| + |prev.1.2 (m₀ + 1) (2 * k + 1)| :=
                abs_add_le _ _
            _ ≤ 2 * (1 / 2 : ℝ) ^ (m₀ + 1) + 2 * (1 / 2 : ℝ) ^ (m₀ + 1) := add_le_add hb1 hb2
            _ = 2 * (1 / 2 : ℝ) ^ m₀ := by rw [hpow]; ring
        · rw [abs_zero]; positivity
      let hex := exists_greedy_signs (boxFin m₀ k) q (R := 2 * (1 / 2 : ℝ) ^ m₀) (S₀ := S₀ k)
        hS₀ (hq m₀ k)
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
    ⟨(fun m k ↦ if m = m₀ then (pick k).1 else prev.1.1 m k,
      fun m k ↦ if m = m₀ then S₀ k + ∑ j ∈ boxFin m₀ k, boolSign ((pick k).1 j) * q j
        else prev.1.2 m k),
      ⟨fun m hm1 hm2 k hk ↦ by
        by_cases hmeq : m = m₀
        · rw [hmeq]; simp only [↓reduceIte]; exact (pick k).2
        · simp only [hmeq, ↓reduceIte]
          exact prev.2.1 m (by omega) hm2 k hk,
       fun k hk ↦ by
        have hMne : M ≠ m₀ := by omega
        simp only [hMne, ↓reduceIte]
        exact prev.2.2.1 k hk,
       fun m hm1 hm2 k hk ↦ by
        by_cases hmeq : m = m₀
        · have hne1 : m₀ + 1 ≠ m₀ := Nat.succ_ne_self m₀
          have hk' : k < 2 ^ m₀ := hmeq ▸ hk
          rw [hmeq]
          simp only [S₀, hk', hne1, ↓reduceIte]
          ring
        · have hne1 : m + 1 ≠ m₀ := by omega
          simp only [hmeq, hne1, ↓reduceIte]
          exact prev.2.2.2 m (by omega) hm2 k hk⟩⟩

end GreedyTreeSigns

section BoxMultiplicityAndFiniteSigns

private lemma floor_min_close {N : ℕ} (hN : (0 : ℝ) < (N : ℝ)) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hmin : min N (Nat.floor ((N : ℝ) * x)) = min N (Nat.floor ((N : ℝ) * y))) :
    |x - y| ≤ 1 / (N : ℝ) := by
  have hfx : Nat.floor ((N : ℝ) * x) ≤ N := Nat.floor_le_of_le (by nlinarith)
  have hfy : Nat.floor ((N : ℝ) * y) ≤ N := Nat.floor_le_of_le (by nlinarith)
  rw [min_eq_right hfx, min_eq_right hfy] at hmin
  have hxlo : (Nat.floor ((N : ℝ) * x) : ℝ) ≤ (N : ℝ) * x := Nat.floor_le (by positivity)
  have hxhi : (N : ℝ) * x < (Nat.floor ((N : ℝ) * x) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hylo : (Nat.floor ((N : ℝ) * y) : ℝ) ≤ (N : ℝ) * y := Nat.floor_le (by positivity)
  have hyhi : (N : ℝ) * y < (Nat.floor ((N : ℝ) * y) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hmin] at hxlo hxhi
  rw [abs_le]
  constructor
  · rw [show -(1 / (N : ℝ)) = (-1) / (N : ℝ) by ring, div_le_iff₀ hN]
    linarith
  · rw [le_div_iff₀ hN]
    linarith

/-- Uniform multiplicity bound for points of an $\varepsilon$-separated sequence inside any single
dyadic box `(m, k)`. -/
private lemma box_multiplicity_bound {ι : Type*} {z : ι → ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hz : ∀ j, z j ∈ ball (0 : ℂ) 1)
    (hsep : ∀ i j : ι, i ≠ j → ε ≤ TauCeti.pseudoHyperbolicExpr (z i) (z j))
    (m k : ℕ) :
    let ι₁ := {j : ι // 1 / 2 ≤ ‖z j‖}
    let boxM : ι₁ → ℕ := fun j ↦ dyadicLevel (1 - ‖z j.1‖)
    let boxK : ι₁ → ℕ := fun j ↦ Nat.floor (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j))
    let N_grid : ℕ := Nat.ceil (16 / ε) + 1
    let K_mult : ℕ := (N_grid + 1) * (N_grid + 1)
    ({j : ι₁ | boxM j = m ∧ boxK j = k}).Finite ∧
      ∀ s : Finset ι₁, (∀ j ∈ s, boxM j = m ∧ boxK j = k) → s.card ≤ K_mult := by
  classical
  intro ι₁ boxM boxK N_grid K_mult
  have hN_grid_gt : 16 / ε < (N_grid : ℝ) := by
    dsimp only [N_grid]; push_cast
    linarith [Nat.le_ceil (16 / ε)]
  have hN_grid_pos : (0 : ℝ) < (N_grid : ℝ) := lt_trans (by positivity) hN_grid_gt
  have hboxM : ∀ j : ι₁, 1 ≤ boxM j ∧ (1 / 2 : ℝ) ^ (boxM j + 1) < 1 - ‖z j.1‖ ∧
      1 - ‖z j.1‖ ≤ (1 / 2 : ℝ) ^ (boxM j) := fun j ↦
    dyadicLevel_spec (sub_pos.mpr (mem_ball_zero_iff.mp (hz j.1))) (by linarith [j.2])
  have hboxK_bounds : ∀ j : ι₁,
      (boxK j : ℝ) * (1 / 2 : ℝ) ^ (boxM j) ≤ unitAngle (z j.1) ∧
        unitAngle (z j.1) < ((boxK j : ℝ) + 1) * (1 / 2 : ℝ) ^ (boxM j) := fun j ↦ by
    have h2ms : (2 : ℝ) ^ (boxM j) * (1 / 2 : ℝ) ^ (boxM j) = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    have hs_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (boxM j) := by positivity
    have hlo := Nat.floor_le (show 0 ≤ unitAngle (z j.1) * (2 : ℝ) ^ (boxM j) by
      have := (unitAngle_mem_Ico (z j.1)).1; positivity)
    have hhi := Nat.lt_floor_add_one (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j))
    constructor
    · calc (boxK j : ℝ) * (1 / 2 : ℝ) ^ (boxM j)
          ≤ (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j)) * (1 / 2 : ℝ) ^ (boxM j) :=
            mul_le_mul_of_nonneg_right hlo hs_pos.le
        _ = unitAngle (z j.1) * ((2 : ℝ) ^ (boxM j) * (1 / 2 : ℝ) ^ (boxM j)) := by ring
        _ = unitAngle (z j.1) := by rw [h2ms, mul_one]
    · calc unitAngle (z j.1)
          = (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j)) * (1 / 2 : ℝ) ^ (boxM j) := by
            rw [mul_assoc, h2ms, mul_one]
        _ < ((boxK j : ℝ) + 1) * (1 / 2 : ℝ) ^ (boxM j) := mul_lt_mul_of_pos_right hhi hs_pos
  set S : Set ι₁ := {j : ι₁ | boxM j = m ∧ boxK j = k}
  let gridMap : S → Fin (N_grid + 1) × Fin (N_grid + 1) := fun j ↦
    (⟨min N_grid (Nat.floor ((N_grid : ℝ) * ((1 - ‖z j.1.1‖) * (2 : ℝ) ^ m))),
        Nat.lt_succ_of_le (min_le_left _ _)⟩,
     ⟨min N_grid (Nat.floor ((N_grid : ℝ) * (unitAngle (z j.1.1) * (2 : ℝ) ^ m - (k : ℝ)))),
        Nat.lt_succ_of_le (min_le_left _ _)⟩)
  have hinj : Function.Injective gridMap := by
    intro a b hab
    by_contra hne
    have hne_idx : a.1.1 ≠ b.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    have haM : boxM a.1 = m := a.2.1
    have haK : boxK a.1 = k := a.2.2
    have hbM : boxM b.1 = m := b.2.1
    have hbK : boxK b.1 = k := b.2.2
    set s : ℝ := (1 / 2 : ℝ) ^ m
    have hs_pos : 0 < s := by positivity
    have h2ms : (2 : ℝ) ^ m * s = 1 := by
      dsimp only [s]; rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    have h1a := hboxM a.1; rw [haM] at h1a
    have h1b := hboxM b.1; rw [hbM] at h1b
    have h2a := hboxK_bounds a.1; rw [haM, haK] at h2a
    have h2b := hboxK_bounds b.1; rw [hbM, hbK] at h2b
    have hpair := Prod.mk.inj hab
    have hfst : min N_grid (Nat.floor ((N_grid : ℝ) * ((1 - ‖z a.1.1‖) * (2 : ℝ) ^ m))) =
        min N_grid (Nat.floor ((N_grid : ℝ) * ((1 - ‖z b.1.1‖) * (2 : ℝ) ^ m))) :=
      congrArg Fin.val hpair.1
    have hsnd :
        min N_grid (Nat.floor ((N_grid : ℝ) * (unitAngle (z a.1.1) * (2 : ℝ) ^ m - (k : ℝ)))) =
        min N_grid (Nat.floor ((N_grid : ℝ) * (unitAngle (z b.1.1) * (2 : ℝ) ^ m - (k : ℝ)))) :=
      congrArg Fin.val hpair.2
    have hrad_close : |(1 - ‖z a.1.1‖) * (2 : ℝ) ^ m - (1 - ‖z b.1.1‖) * (2 : ℝ) ^ m| ≤
        1 / (N_grid : ℝ) := by
      refine floor_min_close hN_grid_pos
        (mul_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp (hz a.1.1)).le) (by positivity)) ?_
        (mul_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp (hz b.1.1)).le) (by positivity)) ?_ hfst
      · calc (1 - ‖z a.1.1‖) * (2 : ℝ) ^ m ≤ s * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right h1a.2.2 (by positivity)
          _ = 1 := by rw [mul_comm, h2ms]
      · calc (1 - ‖z b.1.1‖) * (2 : ℝ) ^ m ≤ s * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right h1b.2.2 (by positivity)
          _ = 1 := by rw [mul_comm, h2ms]
    have hang_close : |(unitAngle (z a.1.1) * (2 : ℝ) ^ m - (k : ℝ)) -
        (unitAngle (z b.1.1) * (2 : ℝ) ^ m - (k : ℝ))| ≤ 1 / (N_grid : ℝ) := by
      refine floor_min_close hN_grid_pos ?_ ?_ ?_ ?_ hsnd
      · have := mul_le_mul_of_nonneg_right h2a.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        rw [mul_assoc, mul_comm s, h2ms, mul_one] at this; linarith
      · have := mul_le_mul_of_nonneg_right h2a.2.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        rw [mul_assoc, mul_comm s, h2ms, mul_one] at this; linarith
      · have := mul_le_mul_of_nonneg_right h2b.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        rw [mul_assoc, mul_comm s, h2ms, mul_one] at this; linarith
      · have := mul_le_mul_of_nonneg_right h2b.2.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        rw [mul_assoc, mul_comm s, h2ms, mul_one] at this; linarith
    have hrad_s : |‖z a.1.1‖ - ‖z b.1.1‖| ≤ s / (N_grid : ℝ) := by
      have h1 : |‖z a.1.1‖ - ‖z b.1.1‖| =
          |(1 - ‖z a.1.1‖) * (2 : ℝ) ^ m - (1 - ‖z b.1.1‖) * (2 : ℝ) ^ m| * s := by
        rw [show (1 - ‖z a.1.1‖) * (2 : ℝ) ^ m - (1 - ‖z b.1.1‖) * (2 : ℝ) ^ m =
          -(‖z a.1.1‖ - ‖z b.1.1‖) * (2 : ℝ) ^ m by ring, abs_mul, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), mul_assoc, h2ms, mul_one]
      calc |‖z a.1.1‖ - ‖z b.1.1‖|
          = |(1 - ‖z a.1.1‖) * (2 : ℝ) ^ m - (1 - ‖z b.1.1‖) * (2 : ℝ) ^ m| * s := h1
        _ ≤ (1 / (N_grid : ℝ)) * s := mul_le_mul_of_nonneg_right hrad_close hs_pos.le
        _ = s / (N_grid : ℝ) := by ring
    have hang_s : |unitAngle (z a.1.1) - unitAngle (z b.1.1)| ≤ s / (N_grid : ℝ) := by
      have h1 : |unitAngle (z a.1.1) - unitAngle (z b.1.1)| =
          |(unitAngle (z a.1.1) * (2 : ℝ) ^ m - (k : ℝ)) -
            (unitAngle (z b.1.1) * (2 : ℝ) ^ m - (k : ℝ))| * s := by
        rw [show (unitAngle (z a.1.1) * (2 : ℝ) ^ m - (k : ℝ)) -
          (unitAngle (z b.1.1) * (2 : ℝ) ^ m - (k : ℝ)) =
          (unitAngle (z a.1.1) - unitAngle (z b.1.1)) * (2 : ℝ) ^ m by ring, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), mul_assoc, h2ms, mul_one]
      calc |unitAngle (z a.1.1) - unitAngle (z b.1.1)|
          = |(unitAngle (z a.1.1) * (2 : ℝ) ^ m - (k : ℝ)) -
              (unitAngle (z b.1.1) * (2 : ℝ) ^ m - (k : ℝ))| * s := h1
        _ ≤ (1 / (N_grid : ℝ)) * s := mul_le_mul_of_nonneg_right hang_close hs_pos.le
        _ = s / (N_grid : ℝ) := by ring
    have hdist_lt : ‖z a.1.1 - z b.1.1‖ < (ε / 2) * s := by
      have hpol : ‖z a.1.1 - z b.1.1‖ ≤
          |‖z a.1.1‖ - ‖z b.1.1‖| + 2 * Real.pi * |unitAngle (z a.1.1) - unitAngle (z b.1.1)| := by
        conv_lhs => rw [eq_neg_norm_mul_exp_unitAngle (z a.1.1),
          eq_neg_norm_mul_exp_unitAngle (z b.1.1)]
        exact dk_norm_polar_sub_le (norm_nonneg _) (mem_ball_zero_iff.mp (hz b.1.1)).le
      have hinv_lt : 1 / (N_grid : ℝ) < ε / 16 := by
        rw [div_lt_div_iff₀ hN_grid_pos (by norm_num)]
        have := (div_lt_iff₀ hε0).mp hN_grid_gt
        linarith
      calc ‖z a.1.1 - z b.1.1‖
          ≤ s / (N_grid : ℝ) + 2 * Real.pi * (s / (N_grid : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_left hang_s (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        _ ≤ 8 * (s / (N_grid : ℝ)) := by nlinarith [Real.pi_lt_d2, div_pos hs_pos hN_grid_pos]
        _ = 8 * (1 / (N_grid : ℝ)) * s := by ring
        _ < 8 * (ε / 16) * s := by nlinarith
        _ = (ε / 2) * s := by ring
    have hdist_ge : (ε / 2) * s ≤ ‖z a.1.1 - z b.1.1‖ := by
      have hρ := hsep a.1.1 b.1.1 hne_idx
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] at hρ
      have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp (hz a.1.1)).le (mem_ball_zero_iff.mp (hz b.1.1))
      have hden_ge : (1 / 2) * s ≤ ‖1 - starRingEnd ℂ (z b.1.1) * z a.1.1‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z b.1.1) * z a.1.1)
        rw [norm_one, norm_mul, norm_conj] at htri
        have hhalf : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) * s := by rw [pow_succ]; ring
        have ha1 : ‖z a.1.1‖ < 1 := mem_ball_zero_iff.mp (hz a.1.1)
        have hb1 : ‖z b.1.1‖ < 1 := mem_ball_zero_iff.mp (hz b.1.1)
        nlinarith [h1a.2.1, norm_nonneg (z a.1.1), norm_nonneg (z b.1.1)]
      have hmul := (le_div_iff₀ hden_pos).mp hρ
      nlinarith
    linarith
  have hS_fin : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective gridMap hinj)
  refine ⟨hS_fin, fun t ht ↦ ?_⟩
  have hcard_le : t.card ≤ (Finset.univ : Finset (Fin (N_grid + 1) × Fin (N_grid + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ if h : j ∈ S then gridMap ⟨j, h⟩ else (0, 0))
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro a ha b hb heq
    have haS : a ∈ S := ht a ha
    have hbS : b ∈ S := ht b hb
    simp only [haS, hbS, ↓reduceDIte] at heq
    exact congrArg Subtype.val (hinj heq)
  simpa [K_mult] using hcard_le

/-- Finite-depth discrepancy bound for the greedy tree sign assignment at cutoff `M ≥ 1`. -/
private lemma exists_finite_trunc_signs {ι : Type*} [DecidableEq ι] {z : ι → ℂ}
    (hz : ∀ j, z j ∈ ball (0 : ℂ) 1) (K_mult : ℕ)
    (boxFin : ℕ → ℕ → Finset {j : ι // 1 / 2 ≤ ‖z j‖})
    (hmem_boxFin : ∀ m k (j : {j : ι // 1 / 2 ≤ ‖z j‖}),
      j ∈ boxFin m k ↔
        dyadicLevel (1 - ‖z j.1‖) = m ∧
        Nat.floor (unitAngle (z j.1) * (2 : ℝ) ^ (dyadicLevel (1 - ‖z j.1‖))) = k)
    (hboxFin_card : ∀ m k, (boxFin m k).card ≤ K_mult)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ σ : {j : ι // 1 / 2 ≤ ‖z j‖} → Bool,
      ∀ w ∈ ball (0 : ℂ) 1,
        |∑ j ∈ (Finset.Icc 1 M).biUnion
            (fun m ↦ (Finset.range (2 ^ m)).biUnion fun k ↦ boxFin m k),
            boolSign (σ j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)| ≤
          8 + (2000 + 7776 * (K_mult : ℝ)) * 648 := by
  let ι₁ := {j : ι // 1 / 2 ≤ ‖z j‖}
  let boxM : ι₁ → ℕ := fun j ↦ dyadicLevel (1 - ‖z j.1‖)
  let boxK : ι₁ → ℕ := fun j ↦ Nat.floor (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j))
  let q : ι₁ → ℝ := fun j ↦ 1 - ‖z j.1‖ ^ 2
  have hboxM : ∀ j : ι₁, 1 ≤ boxM j ∧ (1 / 2 : ℝ) ^ (boxM j + 1) < 1 - ‖z j.1‖ ∧
      1 - ‖z j.1‖ ≤ (1 / 2 : ℝ) ^ (boxM j) := fun j ↦
    dyadicLevel_spec (sub_pos.mpr (mem_ball_zero_iff.mp (hz j.1))) (by linarith [j.2])
  have hboxK_bounds : ∀ j : ι₁,
      (boxK j : ℝ) * (1 / 2 : ℝ) ^ (boxM j) ≤ unitAngle (z j.1) ∧
        unitAngle (z j.1) < ((boxK j : ℝ) + 1) * (1 / 2 : ℝ) ^ (boxM j) := fun j ↦ by
    have h2ms : (2 : ℝ) ^ (boxM j) * (1 / 2 : ℝ) ^ (boxM j) = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    have hs_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (boxM j) := by positivity
    have hlo := Nat.floor_le (show 0 ≤ unitAngle (z j.1) * (2 : ℝ) ^ (boxM j) by
      have := (unitAngle_mem_Ico (z j.1)).1; positivity)
    have hhi := Nat.lt_floor_add_one (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j))
    constructor
    · calc (boxK j : ℝ) * (1 / 2 : ℝ) ^ (boxM j)
          ≤ (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j)) * (1 / 2 : ℝ) ^ (boxM j) :=
            mul_le_mul_of_nonneg_right hlo hs_pos.le
        _ = unitAngle (z j.1) * ((2 : ℝ) ^ (boxM j) * (1 / 2 : ℝ) ^ (boxM j)) := by ring
        _ = unitAngle (z j.1) := by rw [h2ms, mul_one]
    · calc unitAngle (z j.1)
          = (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j)) * (1 / 2 : ℝ) ^ (boxM j) := by
            rw [mul_assoc, h2ms, mul_one]
        _ < ((boxK j : ℝ) + 1) * (1 / 2 : ℝ) ^ (boxM j) := mul_lt_mul_of_pos_right hhi hs_pos
  have hq : ∀ m k, ∀ j ∈ boxFin m k, 0 ≤ q j ∧ q j ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m k j hj
    have hm_eq : boxM j = m := ((hmem_boxFin m k j).mp hj).1
    have h1 := hboxM j; rw [hm_eq] at h1
    have hz1 : ‖z j.1‖ < 1 := mem_ball_zero_iff.mp (hz j.1)
    exact ⟨(TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le,
      by dsimp only [q]; nlinarith [norm_nonneg (z j.1)]⟩
  let res := dyadicTreeBuild boxFin q hq M hM (M - 1)
  let σ : ι₁ → Bool := fun j ↦ res.1.1 (boxM j) (boxK j) j
  let Δ : ℕ → ℕ → ℝ := res.1.2
  let wbox : ℕ → ℕ → ℝ := fun m k ↦ ∑ j ∈ boxFin m k, boolSign (σ j) * q j
  have hwbox_eq : ∀ m k, wbox m k = ∑ j ∈ boxFin m k, boolSign (res.1.1 m k j) * q j := by
    intro m k
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := (hmem_boxFin m k j).mp hj
    dsimp only [σ, boxM, boxK]
    rw [hjk.2, hjk.1]
  refine ⟨σ, fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  let truncSet : Finset ι₁ :=
    (Finset.Icc 1 M).biUnion fun m ↦ (Finset.range (2 ^ m)).biUnion fun k ↦ boxFin m k
  have htrunc_sum : ∀ f : ι₁ → ℝ,
      ∑ j ∈ truncSet, f j =
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ boxFin m k, f j := by
    intro f
    dsimp only [truncSet]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ ?_
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hne (((hmem_boxFin m k₁ j).mp hj1).2.symm.trans ((hmem_boxFin m k₂ j).mp hj2).2)
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_biUnion.mp hj1 with ⟨k₁, _, h1⟩
      rcases Finset.mem_biUnion.mp hj2 with ⟨k₂, _, h2⟩
      exact hne (((hmem_boxFin m₁ k₁ j).mp h1).1.symm.trans ((hmem_boxFin m₂ k₂ j).mp h2).1)
  let mainSum : ℝ :=
    ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), dyadicKernel w m k * wbox m k
  have herr_le : |(∑ j ∈ truncSet,
          boolSign (σ j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) - mainSum| ≤
        7776 * (K_mult : ℝ) * 648 := by
    rw [htrunc_sum]
    have hdiff_eq : (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m),
          ∑ j ∈ boxFin m k, boolSign (σ j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) -
          mainSum =
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ boxFin m k,
          boolSign (σ j) * ((1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2) -
            dyadicKernel w m k * q j) := by
      dsimp only [mainSum, wbox]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff_eq]
    have hstep1 : |∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ boxFin m k,
          boolSign (σ j) * ((1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2) -
            dyadicKernel w m k * q j)| ≤
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ boxFin m k,
          |boolSign (σ j) * ((1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2) -
            dyadicKernel w m k * q j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
          Finset.abs_sum_le_sum_abs _ _))
    have hstep2 : ∀ m ∈ Finset.Icc 1 M, ∀ k ∈ Finset.range (2 ^ m),
        ∑ j ∈ boxFin m k,
            |boolSign (σ j) * ((1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2) -
              dyadicKernel w m k * q j)| ≤
          (K_mult : ℝ) * (7776 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
            ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3)) := by
      intro m hm k _
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpt : ∀ j ∈ boxFin m k,
          |boolSign (σ j) * ((1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2) -
            dyadicKernel w m k * q j)| ≤
          7776 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
            ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) := fun j hj ↦ by
        rw [abs_mul, abs_boolSign, one_mul]
        have hjk := (hmem_boxFin m k j).mp hj
        have h1 := hboxM j; rw [show boxM j = m from hjk.1] at h1
        have h2 := hboxK_bounds j; rw [show boxM j = m from hjk.1, show boxK j = k from hjk.2] at h2
        exact point_to_center_error hw1 (mem_ball_zero_iff.mp (hz j.1)) hm1
          h1.2.1 h1.2.2 h2.1 h2.2
      calc ∑ j ∈ boxFin m k,
              |boolSign (σ j) * ((1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2) -
                dyadicKernel w m k * q j)|
          ≤ ∑ _j ∈ boxFin m k, 7776 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
              ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) := Finset.sum_le_sum hpt
        _ = ((boxFin m k).card : ℝ) * (7776 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
              ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_mult : ℝ) * (7776 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
              ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hboxFin_card m k)) (by positivity)
    have hstep3 : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m),
          (K_mult : ℝ) * (7776 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
            ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3)) =
        7776 * (K_mult : ℝ) * ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m),
          ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
            ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact hstep1.trans ((Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum (hstep2 m hm)).trans
      (hstep3.le.trans (mul_le_mul_of_nonneg_left (total_dyadic_sum_le hw1 M) (by positivity))))
  have hmain_le : |mainSum| ≤ 8 + 2000 * 648 := by
    have hsbp := dyadic_tree_summation_by_parts M hM (dyadicKernel w) Δ wbox
      (fun k hk ↦ by rw [hwbox_eq]; exact (res.2.2.1 k hk).symm)
      (fun m hm1 hm2 k hk ↦ by
        have h1 := res.2.2.2 m (by omega) hm2 k hk
        rw [hwbox_eq]; linarith)
    dsimp only [mainSum]
    rw [hsbp]
    have htop1 : |∑ k ∈ Finset.range 2, dyadicKernel w 1 k * Δ 1 k| ≤ 8 := by
      calc |∑ k ∈ Finset.range 2, dyadicKernel w 1 k * Δ 1 k|
          ≤ ∑ k ∈ Finset.range 2, |dyadicKernel w 1 k * Δ 1 k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range 2, (4 : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : k < 2 ^ 1 := by simpa using Finset.mem_range.mp hk
            rw [abs_mul]
            have hΔ1 : |Δ 1 k| ≤ 1 := by
              have := res.2.1 1 (by omega) hM k hk2; norm_num at this; exact this
            have hΦ1 : |dyadicKernel w 1 k| ≤ 4 := abs_dyadicKernel_one_le hw1 k
            nlinarith [abs_nonneg (dyadicKernel w 1 k), abs_nonneg (Δ 1 k)]
        _ = 8 := by norm_num
    have hmid : |∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m),
            (dyadicKernel w m k - dyadicKernel w (m - 1) (k / 2)) * Δ m k| ≤ 2000 * 648 := by
      have hm_step1 : |∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m),
            (dyadicKernel w m k - dyadicKernel w (m - 1) (k / 2)) * Δ m k| ≤
          ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m),
            |(dyadicKernel w m k - dyadicKernel w (m - 1) (k / 2)) * Δ m k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
          Finset.abs_sum_le_sum_abs _ _)
      have hm_step2 : ∀ m ∈ Finset.Icc 2 M, ∀ k ∈ Finset.range (2 ^ m),
          |(dyadicKernel w m k - dyadicKernel w (m - 1) (k / 2)) * Δ m k| ≤
            2000 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
              ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) := by
        intro m hm k hk
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
        rw [abs_mul]
        have hkd := kernel_parent_diff_le hw1 hm2 (k := k)
        have hΔm := res.2.1 m (by omega) hmM k (Finset.mem_range.mp hk)
        calc |dyadicKernel w m k - dyadicKernel w (m - 1) (k / 2)| * |Δ m k|
            ≤ (1000 * ((1 - ‖w‖) * (1 / 2 : ℝ) ^ m /
                ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3)) * (2 * (1 / 2 : ℝ) ^ m) :=
              mul_le_mul hkd hΔm (abs_nonneg _) (by positivity)
          _ = 2000 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
                ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) := by ring
      have hm_step3 : ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m),
            2000 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
              ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) ≤
          2000 * ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m),
            ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
              ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) := by
        have hsub : ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.range (2 ^ m),
              2000 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
                ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) ≤
            ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (2 ^ m),
              2000 * ((1 - ‖w‖) * ((1 / 2 : ℝ) ^ m) ^ 2 /
                ‖1 - starRingEnd ℂ w * dkCenter m k‖ ^ 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
            fun m _ _ ↦ Finset.sum_nonneg fun k _ ↦ by positivity
        refine hsub.trans_eq ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
      exact hm_step1.trans ((Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum (hm_step2 m hm)).trans
        (hm_step3.trans (mul_le_mul_of_nonneg_left (total_dyadic_sum_le hw1 M) (by norm_num))))
    exact (abs_add_le _ _).trans (add_le_add htop1 hmid)
  have htri : |∑ j ∈ truncSet, boolSign (σ j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)| ≤
      |(∑ j ∈ truncSet,
          boolSign (σ j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) - mainSum| +
        |mainSum| := by
    have h1 := abs_add_le ((∑ j ∈ truncSet,
        boolSign (σ j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) - mainSum) mainSum
    rwa [sub_add_cancel] at h1
  linarith

end BoxMultiplicityAndFiniteSigns

section MainDiscrepancyTheorem

/-- **Dyadic Discrepancy Splitting Theorem**: every $\varepsilon$-separated Blaschke sequence
($0 < \varepsilon \le 1/2$) can be partitioned into two disjoint subsets $A_1, A_2$ whose
hyperbolic kernels $\sum_{j \in A_i} (1 - \rho_{\mathrm{ph}}(w, z_j)^2)$ differ by at most a
uniform constant $C$ over all $w \in B(0, 1)$. -/
theorem exists_discrepancy_split_of_separated {ι : Type*}
    {z : ι → ℂ} {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2)
    (hz : IsBlaschkeSeq z)
    (hsep : ∀ i j : ι, i ≠ j → ε ≤ TauCeti.pseudoHyperbolicExpr (z i) (z j)) :
    ∃ (A₁ A₂ : Set ι) (C : ℝ), A₁ ∪ A₂ = Set.univ ∧ Disjoint A₁ A₂ ∧ 0 ≤ C ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        |(∑' j : A₁, (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)) -
          (∑' j : A₂, (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2))| ≤ C := by
  classical
  -- Step 1: Split into finite core `F₀ = {j | ‖z j‖ < 1/2}` and shell `ι₁ = {j | 1/2 ≤ ‖z j‖}`.
  let core : Set ι := {j : ι | ‖z j‖ < 1 / 2}
  have hcore_fin : core.Finite := by
    have hsub : core ⊆ {j : ι | 1 / 2 ≤ 1 - ‖z j‖} := fun j hj ↦ by
      have hlt : ‖z j‖ < 1 / 2 := hj
      change 1 / 2 ≤ 1 - ‖z j‖
      linarith
    refine Set.Finite.subset ?_ hsub
    have hlim : Tendsto (fun j : ι ↦ 1 - ‖z j‖) cofinite (𝓝 0) :=
      hz.2.tendsto_cofinite_zero
    have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun j hj ↦ not_lt.mpr hj
  let F₀ : Finset ι := hcore_fin.toFinset
  let ι₁ : Type _ := {j : ι // 1 / 2 ≤ ‖z j‖}
  let boxM : ι₁ → ℕ := fun j ↦ dyadicLevel (1 - ‖z j.1‖)
  let boxK : ι₁ → ℕ := fun j ↦ Nat.floor (unitAngle (z j.1) * (2 : ℝ) ^ (boxM j))
  have hboxM : ∀ j : ι₁, 1 ≤ boxM j ∧ (1 / 2 : ℝ) ^ (boxM j + 1) < 1 - ‖z j.1‖ ∧
      1 - ‖z j.1‖ ≤ (1 / 2 : ℝ) ^ (boxM j) := fun j ↦
    dyadicLevel_spec (sub_pos.mpr (mem_ball_zero_iff.mp (hz.1 j.1))) (by linarith [j.2])
  have hboxK_lt : ∀ j : ι₁, boxK j < 2 ^ (boxM j) := fun j ↦ by
    refine (Nat.floor_lt (by have := (unitAngle_mem_Ico (z j.1)).1; positivity)).mpr ?_
    have hlt := (unitAngle_mem_Ico (z j.1)).2
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (boxM j) := by positivity
    simpa using mul_lt_mul_of_pos_right hlt h2
  let N_grid : ℕ := Nat.ceil (16 / ε) + 1
  let K_mult : ℕ := (N_grid + 1) * (N_grid + 1)
  have hbox_fin : ∀ m k : ℕ, ({j : ι₁ | boxM j = m ∧ boxK j = k}).Finite ∧
      ∀ s : Finset ι₁, (∀ j ∈ s, boxM j = m ∧ boxK j = k) → s.card ≤ K_mult :=
    fun m k ↦ box_multiplicity_bound hε0 hz.1 hsep m k
  let boxFin : ℕ → ℕ → Finset ι₁ := fun m k ↦ (hbox_fin m k).1.toFinset
  have hmem_boxFin : ∀ m k (j : ι₁), j ∈ boxFin m k ↔ boxM j = m ∧ boxK j = k :=
    fun m k j ↦ (hbox_fin m k).1.mem_toFinset
  have hboxFin_card : ∀ m k, (boxFin m k).card ≤ K_mult :=
    fun m k ↦ (hbox_fin m k).2 (boxFin m k) (fun j hj ↦ (hmem_boxFin m k j).mp hj)
  let C₁ : ℝ := 8 + (2000 + 7776 * (K_mult : ℝ)) * 648
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let truncSet : ℕ → Finset ι₁ := fun M ↦
    (Finset.Icc 1 M).biUnion fun m ↦ (Finset.range (2 ^ m)).biUnion fun k ↦ boxFin m k
  have hmem_trunc : ∀ M (j : ι₁), j ∈ truncSet M ↔ boxM j ≤ M := by
    intro M j
    simp only [truncSet, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range, hmem_boxFin]
    constructor
    · rintro ⟨m, ⟨_, hmM⟩, k, _, rfl, _⟩; exact hmM
    · intro hle; exact ⟨boxM j, ⟨(hboxM j).1, hle⟩, boxK j, hboxK_lt j, rfl, rfl⟩
  have hfinite_signs : ∀ M : ℕ, 1 ≤ M → ∃ σ : ι₁ → Bool,
      ∀ w ∈ ball (0 : ℂ) 1,
        |∑ j ∈ truncSet M, boolSign (σ j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)| ≤
          C₁ :=
    fun M hM ↦ exists_finite_trunc_signs hz.1 K_mult boxFin hmem_boxFin hboxFin_card M hM
  -- Step 2: Pass from `M → ∞` to `ι₁` via Tychonoff compactness on `ι₁ → Bool`.
  let σSeq : ℕ → ι₁ → Bool := fun M ↦ Classical.choose (hfinite_signs (max M 1) (le_max_right _ _))
  have hσSeq : ∀ M (w : ℂ), w ∈ ball (0 : ℂ) 1 →
      |∑ j ∈ truncSet (max M 1),
        boolSign (σSeq M j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)| ≤ C₁ :=
    fun M w hw ↦ Classical.choose_spec (hfinite_signs (max M 1) (le_max_right _ _)) w hw
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨σLim, _, hσLim⟩ := isCompact_univ.ultrafilter_le_nhds (U.map σSeq) (by simp)
  have hlim_σLim : ∀ w ∈ ball (0 : ℂ) 1,
      |∑' j : ι₁, boolSign (σLim j) * (1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2)| ≤ C₁ := by
    intro w hw
    set a : ι₁ → ℝ := fun j ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z j.1) ^ 2
    have ha_nn : ∀ j : ι₁, 0 ≤ a j := fun j ↦ by
      have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hw) (mem_ball_zero_iff.mp (hz.1 j.1))
      have hnn := TauCeti.pseudoHyperbolicExpr_nonneg w (z j.1)
      dsimp only [a]; nlinarith
    have ha_sum : Summable a := (summable_one_sub_pseudoHyperbolicExpr_sq hz hw).subtype _
    have hsign_sum : Summable (fun j : ι₁ ↦ boolSign (σLim j) * a j) :=
      Summable.of_norm_bounded (g := a) ha_sum fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_boolSign, one_mul, abs_of_nonneg (ha_nn j)]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨S₀, hS₀⟩ := (ha_sum.hasSum.eventually
      (Ioo_mem_nhds (by linarith : (∑' j, a j) - η / 2 < ∑' j, a j)
        (by linarith : ∑' j, a j < (∑' j, a j) + η / 2))).exists
    let M₀ : ℕ := S₀.sup boxM + 1
    have hev_M : ∀ᶠ M in (U : Filter ℕ), M₀ ≤ M ∧ ∀ j ∈ S₀, σSeq M j = σLim j := by
      refine Filter.Eventually.and (hU_le (Filter.eventually_ge_atTop M₀)) ?_
      rw [Filter.eventually_all_finset]
      intro j _
      have htj : Tendsto (fun M ↦ σSeq M j) (U : Filter ℕ) (𝓝 (σLim j)) :=
        (tendsto_pi_nhds.mp hσLim) j
      exact htj.eventually (isOpen_discrete {σLim j} |>.mem_nhds rfl)
    obtain ⟨M, hMM₀, hagree⟩ := hev_M.exists
    have hS₀_sub : S₀ ⊆ truncSet (max M 1) := fun j hj ↦
      (hmem_trunc (max M 1) j).mpr ((Finset.le_sup hj).trans (by omega))
    have htail_compl : (∑' j : (↑(S₀ : Set ι₁)ᶜ : Type _), a j.1) ≤ η / 2 := by
      have hadd := ha_sum.sum_add_tsum_compl (s := S₀)
      linarith [hS₀.1]
    have hdiff1 : |(∑' j : ι₁, boolSign (σLim j) * a j) - ∑ j ∈ S₀, boolSign (σLim j) * a j| ≤
        η / 2 := by
      have hadd := hsign_sum.sum_add_tsum_compl (s := S₀)
      rw [show (∑' j : ι₁, boolSign (σLim j) * a j) - ∑ j ∈ S₀, boolSign (σLim j) * a j =
        ∑' j : (↑(S₀ : Set ι₁)ᶜ : Type _), boolSign (σLim j.1) * a j.1 by linarith]
      have h1 : |∑' j : (↑(S₀ : Set ι₁)ᶜ : Type _), boolSign (σLim j.1) * a j.1| ≤
          ∑' j : (↑(S₀ : Set ι₁)ᶜ : Type _), ‖boolSign (σLim j.1) * a j.1‖ := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsign_sum.subtype _).norm
      have h2 : (∑' j : (↑(S₀ : Set ι₁)ᶜ : Type _), ‖boolSign (σLim j.1) * a j.1‖) =
          ∑' j : (↑(S₀ : Set ι₁)ᶜ : Type _), a j.1 := by
        congr 1; ext j
        rw [Real.norm_eq_abs, abs_mul, abs_boolSign, one_mul, abs_of_nonneg (ha_nn j.1)]
      linarith
    have hdiff2 : |(∑ j ∈ truncSet (max M 1), boolSign (σSeq M j) * a j) -
        ∑ j ∈ S₀, boolSign (σLim j) * a j| ≤ η / 2 := by
      have heq_S₀ : ∑ j ∈ S₀, boolSign (σLim j) * a j = ∑ j ∈ S₀, boolSign (σSeq M j) * a j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hagree j hj]
      rw [heq_S₀, ← Finset.sum_sdiff hS₀_sub, add_sub_cancel_right]
      calc |∑ j ∈ truncSet (max M 1) \ S₀, boolSign (σSeq M j) * a j|
          ≤ ∑ j ∈ truncSet (max M 1) \ S₀, |boolSign (σSeq M j) * a j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ truncSet (max M 1) \ S₀, a j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_boolSign, one_mul, abs_of_nonneg (ha_nn j)]
        _ ≤ (∑' j : ι₁, a j) - ∑ j ∈ S₀, a j := by
            have hle := ha_sum.sum_le_tsum (truncSet (max M 1)) (fun j _ ↦ ha_nn j)
            rw [← Finset.sum_sdiff hS₀_sub] at hle; linarith
        _ ≤ η / 2 := by linarith [hS₀.1]
    have hM_bd := hσSeq M w hw
    have htri1 := abs_sub_le (∑' j : ι₁, boolSign (σLim j) * a j)
      (∑ j ∈ S₀, boolSign (σLim j) * a j) (∑ j ∈ truncSet (max M 1), boolSign (σSeq M j) * a j)
    rw [abs_sub_comm (∑ j ∈ S₀, boolSign (σLim j) * a j)] at htri1
    have htri2 := abs_sub_abs_le_abs_sub (∑' j : ι₁, boolSign (σLim j) * a j)
      (∑ j ∈ truncSet (max M 1), boolSign (σSeq M j) * a j)
    linarith
  -- Step 3: Build `A₁` and `A₂` by putting the finite core `F₀` into `A₁`.
  let A₁ : Set ι := {j : ι | ‖z j‖ < 1 / 2 ∨ ∃ h : 1 / 2 ≤ ‖z j‖, σLim ⟨j, h⟩ = true}
  let A₂ : Set ι := A₁ᶜ
  refine ⟨A₁, A₂, C₁ + (F₀.card : ℝ), Set.union_compl_self A₁, disjoint_compl_right,
    by positivity, fun w hw ↦ ?_⟩
  set g : ι → ℝ := fun j ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z j) ^ 2
  have hg_sum : Summable g := summable_one_sub_pseudoHyperbolicExpr_sq hz hw
  have hg_le1 : ∀ j : ι, g j ≤ 1 := fun j ↦ by
    dsimp only [g]; nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w (z j)]
  have hg_nn : ∀ j : ι, 0 ≤ g j := fun j ↦ by
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hw) (mem_ball_zero_iff.mp (hz.1 j))
    dsimp only [g]; nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w (z j)]
  have hA₁_decomp : (∑' j : A₁, g j.1) =
      (∑ j ∈ F₀, g j) + (∑' j : {j : ι₁ // σLim j = true}, g j.1.1) := by
    have hsplit := (hg_sum.subtype (· ∈ A₁)).tsum_subtype_add_tsum_subtype_compl
      (s := {x : A₁ | x.1 ∈ core})
    change (∑' x : ↑{x : A₁ | x.1 ∈ core}, g x.1.1) +
        (∑' x : ↑({x : A₁ | x.1 ∈ core}ᶜ : Set A₁), g x.1.1) = ∑' j : A₁, g j.1 at hsplit
    rw [← hsplit]
    congr 1
    · let e₁ : F₀ ≃ ({x : A₁ | x.1 ∈ core} : Set A₁) :=
        { toFun := fun j ↦ ⟨⟨j.1, Or.inl (hcore_fin.mem_toFinset.mp j.2)⟩,
            hcore_fin.mem_toFinset.mp j.2⟩
          invFun := fun x ↦ ⟨x.1.1, hcore_fin.mem_toFinset.mpr x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← e₁.tsum_eq, tsum_fintype]
      exact Finset.sum_coe_sort F₀ g
    · let e₂ : {j : ι₁ // σLim j = true} ≃ (({x : A₁ | x.1 ∈ core}ᶜ : Set A₁)) :=
        { toFun := fun j ↦ ⟨⟨j.1.1, Or.inr ⟨j.1.2, j.2⟩⟩, fun hmem ↦ by
            have hlt : ‖z j.1.1‖ < 1 / 2 := hmem; linarith [j.1.2]⟩
          invFun := fun x ↦ ⟨⟨x.1.1, not_lt.mp x.2⟩, by
            rcases x.1.2 with hlt | ⟨hge, htr⟩
            · exact absurd hlt x.2
            · exact htr⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (e₂.tsum_eq (fun x ↦ g x.1.1)).symm
  have hA₂_eq : (∑' j : A₂, g j.1) = ∑' j : {j : ι₁ // σLim j = false}, g j.1.1 := by
    let e : {j : ι₁ // σLim j = false} ≃ A₂ :=
      { toFun := fun j ↦ ⟨j.1.1, by
          rintro (hlt | ⟨hge, htr⟩)
          · linarith [j.1.2]
          · have h1 := j.2; rw [htr] at h1; exact Bool.noConfusion h1⟩
        invFun := fun j ↦ ⟨⟨j.1, not_lt.mp fun hlt ↦ j.2 (Or.inl hlt)⟩, by
          cases hσ : σLim ⟨j.1, not_lt.mp fun hlt ↦ j.2 (Or.inl hlt)⟩
          · rfl
          · exfalso; exact j.2 (Or.inr ⟨_, hσ⟩)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (e.tsum_eq (fun j ↦ g j.1)).symm
  have hsign_diff : (∑' j : ι₁, boolSign (σLim j) * g j.1) =
      (∑' j : {j : ι₁ // σLim j = true}, g j.1.1) -
      (∑' j : {j : ι₁ // σLim j = false}, g j.1.1) := by
    have hsum1 : Summable (fun j : ι₁ ↦ boolSign (σLim j) * g j.1) :=
      Summable.of_norm_bounded (g := fun j : ι₁ ↦ g j.1) (hg_sum.subtype _) fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_boolSign, one_mul, abs_of_nonneg (hg_nn j.1)]
    have hcompl := hsum1.tsum_subtype_add_tsum_subtype_compl (s := {j : ι₁ | σLim j = true})
    have htr : (∑' j : {j : ι₁ // σLim j = true}, boolSign (σLim j.1) * g j.1.1) =
        ∑' j : {j : ι₁ // σLim j = true}, g j.1.1 := by
      congr 1; ext j; simp [boolSign, j.2]
    have hfl : (∑' j : ({j : ι₁ | σLim j = true}ᶜ : Set ι₁), boolSign (σLim j.1) * g j.1.1) =
        -(∑' j : {j : ι₁ // σLim j = false}, g j.1.1) := by
      let e : {j : ι₁ // σLim j = false} ≃ ({j : ι₁ | σLim j = true}ᶜ : Set ι₁) :=
        { toFun := fun j ↦ ⟨j.1, by simp [j.2]⟩
          invFun := fun j ↦ ⟨j.1, by
            cases h : σLim j.1
            · rfl
            · exact absurd h j.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← e.tsum_eq, ← tsum_neg]
      congr 1; ext j; simp [e, boolSign, j.2]
    change (∑' j : {j : ι₁ // σLim j = true}, boolSign (σLim j.1) * g j.1.1) +
        (∑' j : ({j : ι₁ | σLim j = true}ᶜ : Set ι₁), boolSign (σLim j.1) * g j.1.1) =
        ∑' j : ι₁, boolSign (σLim j) * g j.1 at hcompl
    rw [htr, hfl] at hcompl
    linarith
  have hcore_le : |∑ j ∈ F₀, g j| ≤ (F₀.card : ℝ) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hg_nn j)]
    calc ∑ j ∈ F₀, g j ≤ ∑ _j ∈ F₀, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hg_le1 j
      _ = (F₀.card : ℝ) := by simp
  rw [hA₁_decomp, hA₂_eq]
  have heq : (∑ j ∈ F₀, g j) + (∑' j : {j : ι₁ // σLim j = true}, g j.1.1) -
      (∑' j : {j : ι₁ // σLim j = false}, g j.1.1) =
      (∑ j ∈ F₀, g j) + (∑' j : ι₁, boolSign (σLim j) * g j.1) := by linarith
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith [hlim_σLim w hw])

end MainDiscrepancyTheorem

end Complex
