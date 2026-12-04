/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphDesign
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Fintype.Prod

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.OrderedGraph.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Grid Edge Counts, Design Divisibility, and Kotzig's Torus Decomposition

Edge-count formulas and necessary divisibility parameters for toroidal ($C_n \square C_n$) and
ordinary ($P_n \square P_n$) grid designs of complete graphs, together with a constructive proof of
Kotzig's theorem (1973): for every $n \ge 3$, the toroidal grid $C_n \square C_n$ decomposes into
two edge-disjoint spanning Hamiltonian cycles $C_{n^2}$, and the $4$-dimensional torus
$(C_n \square C_n) \square (C_n \square C_n)$ decomposes into two edge-disjoint spanning copies
of $C_{n^2} \square C_{n^2}$.

## Main declarations

* `SimpleGraph.card_edgeFinset_torusGrid`, `SimpleGraph.card_edgeFinset_ordinaryGrid`: exact edge
  counts $2n^2$ for `cycleGraph n □ cycleGraph n` ($n \ge 3$) and $2n(n - 1)$ for
  `pathGraph n □ pathGraph n`.
* `SimpleGraph.hasGraphDesign_torusGrid_params`,
  `SimpleGraph.hasGraphDesign_ordinaryGrid_params`: necessary parameter identities and modular
  congruences for $k$-part toroidal and ordinary grid designs of $K_{n^2}$.
* `SimpleGraph.kotzigCycleGraph`, `SimpleGraph.kotzigCycleGraphIso`,
  `SimpleGraph.kotzigCycleGraph_le`, `SimpleGraph.hasGraphDesign_torus_cycleGraph`: explicit
  constructive decomposition of `cycleGraph n □ cycleGraph n` ($n \ge 3$) into $2$ edge-disjoint
  spanning copies of `cycleGraph (n * n)`.
* `SimpleGraph.hasGraphDesign_fourTorus_twoTorus`: decomposition of the $4$-torus
  `(cycleGraph n □ cycleGraph n) □ (cycleGraph n □ cycleGraph n)` ($n \ge 3$) into $2$
  edge-disjoint spanning copies of `cycleGraph (n * n) □ cycleGraph (n * n)`.
* `SimpleGraph.hasGraphDesign_torus_three_cycleGraph_nine`,
  `SimpleGraph.not_hasGraphDesign_torus_two_cycleGraph_four`: non-vacuity ($n = 3$) and
  edge-count sharpness ($n = 2$) witnesses for Kotzig's decomposition.
-/

public section

namespace SimpleGraph

/-! ### 1. Grid Edge Counts and Necessary Design Parameters -/

/-- For $n \ge 3$, the toroidal grid `cycleGraph n □ cycleGraph n` has $2n^2$ edges. -/
theorem card_edgeFinset_torusGrid {n : ℕ} (hn : 3 ≤ n)
    [Fintype (cycleGraph n □ cycleGraph n).edgeSet] :
    (cycleGraph n □ cycleGraph n).edgeFinset.card = 2 * n ^ 2 := by
  rw [card_edgeFinset_boxProd, card_edgeFinset_cycleGraph hn, Fintype.card_fin]
  ring

/-- The ordinary grid `pathGraph n □ pathGraph n` has $2n(n - 1)$ edges. -/
theorem card_edgeFinset_ordinaryGrid (n : ℕ)
    [Fintype (pathGraph n □ pathGraph n).edgeSet] :
    (pathGraph n □ pathGraph n).edgeFinset.card = 2 * n * (n - 1) := by
  rw [card_edgeFinset_boxProd, card_edgeFinset_pathGraph, Fintype.card_fin]
  ring

/-- Necessary parameter conditions for a toroidal grid design of $K_{n^2}$: if $n \ge 3$ and
$K_{n^2}$ admits a $k$-part `(cycleGraph n □ cycleGraph n)`-design, then $4k = n^2 - 1$ and $n$ is
odd. -/
theorem hasGraphDesign_torusGrid_params {n k : ℕ} (hn : 3 ≤ n)
    (h : HasGraphDesign (⊤ : SimpleGraph (Fin (n ^ 2))) (cycleGraph n □ cycleGraph n) k) :
    4 * k = n ^ 2 - 1 ∧ Odd n := by
  classical
  have hcard := h.card_mul_edgeFinset_eq
  rw [card_edgeFinset_torusGrid hn, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin] at hcard
  have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
  have hchoose : 2 * (n ^ 2).choose 2 = n ^ 2 * (n ^ 2 - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ n ^ 2 * (n ^ 2 - 1) := Nat.even_mul_pred_self (n ^ 2) |>.two_dvd
    omega
  have hmul : n ^ 2 * (4 * k) = n ^ 2 * (n ^ 2 - 1) := by
    calc
      n ^ 2 * (4 * k) = 2 * (k * (2 * n ^ 2)) := by ring
      _ = 2 * (n ^ 2).choose 2 := by rw [hcard]
      _ = n ^ 2 * (n ^ 2 - 1) := hchoose
  have hn2_pos : 0 < n ^ 2 := by omega
  have hk : 4 * k = n ^ 2 - 1 := Nat.eq_of_mul_eq_mul_left hn2_pos hmul
  have hodd : Odd n := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · have h4 : (m + m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    · exact hodd
  exact ⟨hk, hodd⟩

/-- Necessary parameter conditions for an ordinary grid design of $K_{n^2}$: if $n \ge 2$ and
$K_{n^2}$ admits a $k$-part `(pathGraph n □ pathGraph n)`-design, then $4k = n(n + 1)$ and
$n \equiv 0$ or $3 \pmod{4}$. -/
theorem hasGraphDesign_ordinaryGrid_params {n k : ℕ} (hn : 2 ≤ n)
    (h : HasGraphDesign (⊤ : SimpleGraph (Fin (n ^ 2))) (pathGraph n □ pathGraph n) k) :
    4 * k = n * (n + 1) ∧ (n % 4 = 0 ∨ n % 4 = 3) := by
  classical
  have hcard := h.card_mul_edgeFinset_eq
  rw [card_edgeFinset_ordinaryGrid n, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin] at hcard
  have hchoose : 2 * (n ^ 2).choose 2 = n ^ 2 * (n ^ 2 - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ n ^ 2 * (n ^ 2 - 1) := Nat.even_mul_pred_self (n ^ 2) |>.two_dvd
    omega
  have hsq_sub : n ^ 2 - 1 = (n - 1) * (n + 1) := by
    zify [show 1 ≤ n from by omega, show 1 ≤ n ^ 2 from Nat.one_le_pow 2 n (by omega)]
    ring
  have hmul : (n * (n - 1)) * (4 * k) = (n * (n - 1)) * (n * (n + 1)) := by
    calc
      (n * (n - 1)) * (4 * k) = 2 * (k * (2 * n * (n - 1))) := by ring
      _ = 2 * (n ^ 2).choose 2 := by rw [hcard]
      _ = n ^ 2 * (n ^ 2 - 1) := hchoose
      _ = n ^ 2 * ((n - 1) * (n + 1)) := by rw [hsq_sub]
      _ = (n * (n - 1)) * (n * (n + 1)) := by ring
  have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hk : 4 * k = n * (n + 1) := Nat.eq_of_mul_eq_mul_left hpos hmul
  have hmod : n % 4 = 0 ∨ n % 4 = 3 := by
    have h4 : (n * (n + 1)) % 4 = 0 := by omega
    have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have hr_lt : n % 4 < 4 := Nat.mod_lt n (by omega)
    interval_cases hr : n % 4
    · exact Or.inl rfl
    · exfalso
      have hn1 : n = 4 * (n / 4) + 1 := by omega
      have hprod : (4 * (n / 4) + 1) * (4 * (n / 4) + 1 + 1) =
          4 * (4 * (n / 4) ^ 2 + 3 * (n / 4)) + 2 := by ring
      rw [hn1, hprod] at hk
      omega
    · exfalso
      have hn2 : n = 4 * (n / 4) + 2 := by omega
      have hprod : (4 * (n / 4) + 2) * (4 * (n / 4) + 2 + 1) =
          4 * (4 * (n / 4) ^ 2 + 5 * (n / 4) + 1) + 2 := by ring
      rw [hn2, hprod] at hk
      omega
    · exact Or.inr rfl
  exact ⟨hk, hmod⟩

/-! ### 2. Kotzig's Hamiltonian Cycle Decomposition of $C_n \square C_n$ -/

section Kotzig

private def kotzigTour₀ (n : ℕ) [NeZero n] (t : Fin (n * n)) : Fin n × Fin n :=
  let q : Fin n := ⟨t.val / n, Nat.div_lt_of_lt_mul t.isLt⟩
  let r : Fin n := ⟨t.val % n, Nat.mod_lt t.val (NeZero.pos n)⟩
  if r = 0 then (q, -q) else (q + 1, r - 1 - q)

private def kotzigTour₀Inv (n : ℕ) [NeZero n] (p : Fin n × Fin n) : Fin (n * n) :=
  let r : Fin n := p.1 + p.2
  let q : Fin n := if r = 0 then p.1 else p.1 - 1
  ⟨q.val * n + r.val, by
    have hq : q.val + 1 ≤ n := q.isLt
    have hr : r.val < n := r.isLt
    have h1 : q.val * n + n ≤ n * n := by
      calc
        q.val * n + n = (q.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hq
    omega⟩

private def kotzigEquiv₀ (n : ℕ) [NeZero n] : Fin (n * n) ≃ Fin n × Fin n where
  toFun := kotzigTour₀ n
  invFun := kotzigTour₀Inv n
  left_inv t := by
    have hn : 0 < n := NeZero.pos n
    let q : Fin n := ⟨t.val / n, Nat.div_lt_of_lt_mul t.isLt⟩
    let r : Fin n := ⟨t.val % n, Nat.mod_lt t.val hn⟩
    apply Fin.ext
    by_cases hr : r = 0
    · have hr0 : t.val % n = 0 := congrArg Fin.val hr
      have htour : kotzigTour₀ n t = (q, -q) := by
        change (if r = 0 then (q, -q) else (q + 1, r - 1 - q)) = (q, -q)
        simp only [hr, ↓reduceIte]
      rw [htour]
      dsimp only [kotzigTour₀Inv]
      simp only [add_neg_cancel, ↓reduceIte, Fin.val_zero]
      change (t.val / n) * n + 0 = t.val
      rw [← hr0, Nat.mul_comm, Nat.div_add_mod]
    · have htour : kotzigTour₀ n t = (q + 1, r - 1 - q) := by
        change (if r = 0 then (q, -q) else (q + 1, r - 1 - q)) = (q + 1, r - 1 - q)
        simp only [hr, ↓reduceIte]
      have hsum : (q + 1) + (r - 1 - q) = r := by abel
      rw [htour]
      dsimp only [kotzigTour₀Inv]
      simp only [hsum, hr, ↓reduceIte, add_sub_cancel_right]
      change (t.val / n) * n + t.val % n = t.val
      rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv p := by
    have hn : 0 < n := NeZero.pos n
    let r : Fin n := p.1 + p.2
    let q : Fin n := if r = 0 then p.1 else p.1 - 1
    have hdiv : (q.val * n + r.val) / n = q.val := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (q.val * n + r.val) % n = r.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    dsimp only [kotzigTour₀, kotzigTour₀Inv]
    have hq_fin : (⟨(q.val * n + r.val) / n,
        Nat.div_lt_of_lt_mul (kotzigTour₀Inv n p).isLt⟩ : Fin n) = q := Fin.ext hdiv
    have hr_fin : (⟨(q.val * n + r.val) % n,
        Nat.mod_lt (q.val * n + r.val) hn⟩ : Fin n) = r := Fin.ext hmod
    change (if (⟨(q.val * n + r.val) % n, _⟩ : Fin n) = 0 then _ else _) = p
    rw [hq_fin, hr_fin]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, q]
      apply Prod.ext
      · rfl
      · exact neg_eq_iff_add_eq_zero.mpr hr0
    · simp only [hr0, ↓reduceIte, q]
      apply Prod.ext
      · exact sub_add_cancel p.1 1
      · change (p.1 + p.2) - 1 - (p.1 - 1) = p.2
        abel

private def kotzigEquiv₁ (n : ℕ) [NeZero n] : Fin (n * n) ≃ Fin n × Fin n :=
  (kotzigEquiv₀ n).trans (Equiv.prodComm (Fin n) (Fin n))

private def step₀ (n : ℕ) [NeZero n] (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.1 + p.2 = 0 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

private def step₁ (n : ℕ) [NeZero n] (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.1 + p.2 = 0 then (p.1, p.2 + 1) else (p.1 + 1, p.2)

private lemma step₀_swap {n : ℕ} [NeZero n] (p : Fin n × Fin n) :
    (step₀ n p).swap = step₁ n p.swap := by
  dsimp only [step₀, step₁, Prod.swap]
  rw [add_comm p.2 p.1]
  split_ifs <;> rfl

private lemma fin_one_ne_zero {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (1 : Fin n) ≠ 0 := by
  intro h
  have hval : (1 : Fin n).val = (0 : Fin n).val := congrArg Fin.val h
  rw [Fin.val_one_of_two_le (by omega), Fin.val_zero] at hval
  omega

private lemma fin_two_ne_zero {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (2 : Fin n) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro h
  have hval : (2 : Fin (m + 3)).val = (0 : Fin (m + 3)).val := congrArg Fin.val h
  rw [Fin.val_two, Fin.val_zero] at hval
  omega

private lemma kotzigEquiv₀_add_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (t : Fin (n * n)) :
    kotzigEquiv₀ n (t + 1) = step₀ n (kotzigEquiv₀ n t) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hnn : 2 ≤ n * n := by nlinarith
  have hone : (1 : Fin (n * n)).val = 1 := Fin.val_one_of_two_le hnn
  have hone_n : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
  let q : ℕ := t.val / n
  let r : ℕ := t.val % n
  have hq_lt : q < n := Nat.div_lt_of_lt_mul t.isLt
  have hr_lt : r < n := Nat.mod_lt t.val hn_pos
  have ht_eq : t.val = q * n + r := by
    have hdm := Nat.div_add_mod t.val n
    dsimp only [q, r]
    linarith [Nat.mul_comm n (t.val / n)]
  let qf : Fin n := ⟨q, hq_lt⟩
  let rf : Fin n := ⟨r, hr_lt⟩
  change kotzigTour₀ n (t + 1) = step₀ n (kotzigTour₀ n t)
  by_cases hlast : t.val + 1 = n * n
  · have hnn_expand : (n - 1) * n + (n - 1) + 1 = n * n := by
      calc
        (n - 1) * n + (n - 1) + 1 = (n - 1) * n + (n - 1 + 1) := by ring
        _ = (n - 1) * n + n := by rw [show n - 1 + 1 = n by omega]
        _ = (n - 1 + 1) * n := by ring
        _ = n * n := by rw [show n - 1 + 1 = n by omega]
    have ht_max : t.val = (n - 1) * n + (n - 1) := by omega
    have hq_eq : q = n - 1 := by
      dsimp only [q]
      rw [ht_max, mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt (by omega : n - 1 < n),
        add_zero]
    have hr_eq : r = n - 1 := by
      dsimp only [r]
      rw [ht_max, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have ht1 : t + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, hone, hlast, Nat.mod_self, Fin.val_zero]
    rw [ht1]
    have h0 : kotzigTour₀ n 0 = (0, 0) := by
      simp [kotzigTour₀]
    rw [h0]
    have hrf_ne : rf ≠ 0 := by
      intro h
      have hv : rf.val = 0 := congrArg Fin.val h
      change r = 0 at hv
      omega
    have hq_succ : qf + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, hone_n]
      change (q + 1) % n = 0
      rw [hq_eq, show n - 1 + 1 = n by omega, Nat.mod_self]
    have hneg1 : (-1 : Fin n).val = n - 1 := by
      simp only [Fin.val_neg, fin_one_ne_zero hn, ↓reduceIte, hone_n]
    have hrf_neg : rf = -1 := Fin.ext (hr_eq.trans hneg1.symm)
    have hqf_neg : qf = -1 := Fin.ext (hq_eq.trans hneg1.symm)
    have hrf_val : rf - 1 - qf = -1 := by
      rw [hrf_neg, hqf_neg]
      abel
    have hneg1_ne : (-1 : Fin n) ≠ 0 := neg_ne_zero.mpr (fin_one_ne_zero hn)
    change (0, 0) = step₀ n (if rf = 0 then (qf, -qf) else (qf + 1, rf - 1 - qf))
    simp only [hrf_ne, ↓reduceIte, step₀, hq_succ, hrf_val, zero_add, hneg1_ne, neg_add_cancel]
  · have ht1_lt : t.val + 1 < n * n := by
      have := t.isLt
      omega
    have ht1_val : (t + 1).val = t.val + 1 := by
      rw [Fin.val_add, hone, Nat.mod_eq_of_lt ht1_lt]
    by_cases hr0 : r = 0
    · have hrf0 : rf = 0 := Fin.ext hr0
      have hdiv1 : (t + 1).val / n = q := by
        rw [ht1_val, ht_eq, hr0, add_zero, mul_comm, Nat.mul_add_div hn_pos,
          Nat.div_eq_of_lt (by omega : 1 < n), add_zero]
      have hmod1 : (t + 1).val % n = 1 := by
        rw [ht1_val, ht_eq, hr0, add_zero, mul_comm, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hqf1 : (⟨(t + 1).val / n, Nat.div_lt_of_lt_mul (t + 1).isLt⟩ : Fin n) = qf :=
        Fin.ext hdiv1
      have hrf1 : (⟨(t + 1).val % n, Nat.mod_lt (t + 1).val hn_pos⟩ : Fin n) = 1 :=
        Fin.ext (hmod1.trans hone_n.symm)
      have htour : kotzigTour₀ n t = (qf, -qf) := by
        change (if rf = 0 then (qf, -qf) else (qf + 1, rf - 1 - qf)) = (qf, -qf)
        simp only [hrf0, ↓reduceIte]
      rw [htour]
      dsimp only [kotzigTour₀]
      rw [hqf1, hrf1]
      simp only [fin_one_ne_zero hn, ↓reduceIte, step₀, add_neg_cancel, sub_self, zero_sub]
    · by_cases hrmax : r + 1 = n
      · have hrf_ne : rf ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
        have hdiv1 : (t + 1).val / n = q + 1 := by
          have : t.val + 1 = (q + 1) * n := by
            calc
              t.val + 1 = q * n + r + 1 := by rw [ht_eq]
              _ = q * n + n := by rw [add_assoc, hrmax]
              _ = (q + 1) * n := by ring
          rw [ht1_val, this, Nat.mul_div_cancel _ hn_pos]
        have hmod1 : (t + 1).val % n = 0 := by
          have : t.val + 1 = (q + 1) * n := by
            calc
              t.val + 1 = q * n + r + 1 := by rw [ht_eq]
              _ = q * n + n := by rw [add_assoc, hrmax]
              _ = (q + 1) * n := by ring
          rw [ht1_val, this, Nat.mul_mod_left]
        have hq1_lt : q + 1 < n := by
          by_contra! hge
          have hqn : q = n - 1 := by omega
          have hlast' : t.val + 1 = n * n := by
            calc
              t.val + 1 = q * n + (r + 1) := by rw [ht_eq, add_assoc]
              _ = (n - 1) * n + n := by rw [hqn, hrmax]
              _ = (n - 1 + 1) * n := by ring
              _ = n * n := by rw [show n - 1 + 1 = n by omega]
          exact hlast hlast'
        have hqf1 : (⟨(t + 1).val / n, Nat.div_lt_of_lt_mul (t + 1).isLt⟩ : Fin n) = qf + 1 := by
          apply Fin.ext
          change (t + 1).val / n = (q + (1 : Fin n).val) % n
          rw [hdiv1, hone_n, Nat.mod_eq_of_lt hq1_lt]
        have hrf1 : (⟨(t + 1).val % n, Nat.mod_lt (t + 1).val hn_pos⟩ : Fin n) = 0 :=
          Fin.ext hmod1
        have hsum : (qf + 1) + (rf - 1 - qf) = rf := by abel
        have hneg1 : (-1 : Fin n).val = n - 1 := by
          simp only [Fin.val_neg, fin_one_ne_zero hn, ↓reduceIte, hone_n]
        have hr_eq : r = n - 1 := by
          dsimp only [r] at hrmax ⊢
          omega
        have hrf_neg : rf = -1 := Fin.ext (hr_eq.trans hneg1.symm)
        have hneg1_ne : (-1 : Fin n) ≠ 0 := neg_ne_zero.mpr (fin_one_ne_zero hn)
        have htour : kotzigTour₀ n t = (qf + 1, rf - 1 - qf) := by
          change (if rf = 0 then (qf, -qf) else (qf + 1, rf - 1 - qf)) = (qf + 1, rf - 1 - qf)
          simp only [hrf_ne, ↓reduceIte]
        rw [htour]
        dsimp only [kotzigTour₀, step₀]
        rw [hqf1, hrf1, hsum]
        simp only [hrf_neg, hneg1_ne, ↓reduceIte]
        apply Prod.ext
        · rfl
        · abel
      · have hrf_ne : rf ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
        have hr1_lt : r + 1 < n := by omega
        have hdiv1 : (t + 1).val / n = q := by
          rw [ht1_val, ht_eq, add_assoc, mul_comm, Nat.mul_add_div hn_pos,
            Nat.div_eq_of_lt hr1_lt, add_zero]
        have hmod1 : (t + 1).val % n = r + 1 := by
          rw [ht1_val, ht_eq, add_assoc, mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hr1_lt]
        have hqf1 : (⟨(t + 1).val / n, Nat.div_lt_of_lt_mul (t + 1).isLt⟩ : Fin n) = qf :=
          Fin.ext hdiv1
        have hrf1 : (⟨(t + 1).val % n, Nat.mod_lt (t + 1).val hn_pos⟩ : Fin n) = rf + 1 := by
          apply Fin.ext
          change (t + 1).val % n = (r + (1 : Fin n).val) % n
          rw [hmod1, hone_n, Nat.mod_eq_of_lt hr1_lt]
        have hrf1_ne : rf + 1 ≠ 0 := by
          intro h
          have hv : (rf + 1).val = 0 := congrArg Fin.val h
          rw [Fin.val_add, hone_n, Nat.mod_eq_of_lt hr1_lt] at hv
          omega
        have hsum : (qf + 1) + (rf - 1 - qf) = rf := by abel
        have htour : kotzigTour₀ n t = (qf + 1, rf - 1 - qf) := by
          change (if rf = 0 then (qf, -qf) else (qf + 1, rf - 1 - qf)) = (qf + 1, rf - 1 - qf)
          simp only [hrf_ne, ↓reduceIte]
        rw [htour]
        dsimp only [kotzigTour₀, step₀]
        rw [hqf1, hrf1, hsum]
        simp only [hrf1_ne, hrf_ne, ↓reduceIte]
        apply Prod.ext
        · rfl
        · abel

private lemma kotzigEquiv₁_add_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (t : Fin (n * n)) :
    kotzigEquiv₁ n (t + 1) = step₁ n (kotzigEquiv₁ n t) := by
  change (kotzigEquiv₀ n (t + 1)).swap = step₁ n (kotzigEquiv₀ n t).swap
  rw [kotzigEquiv₀_add_one hn t, step₀_swap]

/-- The two explicit Kotzig Hamiltonian cycles decomposing `cycleGraph n □ cycleGraph n`
for $n \ge 3$. -/
def kotzigCycleGraph (n : ℕ) [NeZero n] (r : Fin 2) : SimpleGraph (Fin n × Fin n) :=
  match r with
  | 0 => (cycleGraph (n * n)).comap (kotzigEquiv₀ n).symm
  | 1 => (cycleGraph (n * n)).comap (kotzigEquiv₁ n).symm

private lemma kotzigCycleGraph_zero_adj {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {p q : Fin n × Fin n} :
    (kotzigCycleGraph n 0).Adj p q ↔ q = step₀ n p ∨ p = step₀ n q := by
  have hnn : 3 ≤ n * n := by nlinarith
  change (cycleGraph (n * n)).Adj ((kotzigEquiv₀ n).symm p) ((kotzigEquiv₀ n).symm q) ↔
    q = step₀ n p ∨ p = step₀ n q
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
    · left
      have h' := congrArg (kotzigEquiv₀ n) h1
      rw [(kotzigEquiv₀ n).apply_symm_apply, kotzigEquiv₀_add_one hn,
        (kotzigEquiv₀ n).apply_symm_apply] at h'
      exact h'
    · right
      have h' := congrArg (kotzigEquiv₀ n) h1
      rw [(kotzigEquiv₀ n).apply_symm_apply, kotzigEquiv₀_add_one hn,
        (kotzigEquiv₀ n).apply_symm_apply] at h'
      exact h'
  · rintro (rfl | rfl)
    · have h1 : (kotzigEquiv₀ n).symm (step₀ n p) = (kotzigEquiv₀ n).symm p + 1 := by
        apply (kotzigEquiv₀ n).injective
        rw [(kotzigEquiv₀ n).apply_symm_apply, kotzigEquiv₀_add_one hn,
          (kotzigEquiv₀ n).apply_symm_apply]
      rw [h1]
      exact TauCeti.cycleGraph_adj_add_one hnn _
    · have h1 : (kotzigEquiv₀ n).symm (step₀ n q) = (kotzigEquiv₀ n).symm q + 1 := by
        apply (kotzigEquiv₀ n).injective
        rw [(kotzigEquiv₀ n).apply_symm_apply, kotzigEquiv₀_add_one hn,
          (kotzigEquiv₀ n).apply_symm_apply]
      rw [h1]
      exact (TauCeti.cycleGraph_adj_add_one hnn _).symm

private lemma kotzigCycleGraph_one_adj {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {p q : Fin n × Fin n} :
    (kotzigCycleGraph n 1).Adj p q ↔ q = step₁ n p ∨ p = step₁ n q := by
  have hnn : 3 ≤ n * n := by nlinarith
  change (cycleGraph (n * n)).Adj ((kotzigEquiv₁ n).symm p) ((kotzigEquiv₁ n).symm q) ↔
    q = step₁ n p ∨ p = step₁ n q
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
    · left
      have h' := congrArg (kotzigEquiv₁ n) h1
      rw [(kotzigEquiv₁ n).apply_symm_apply, kotzigEquiv₁_add_one hn,
        (kotzigEquiv₁ n).apply_symm_apply] at h'
      exact h'
    · right
      have h' := congrArg (kotzigEquiv₁ n) h1
      rw [(kotzigEquiv₁ n).apply_symm_apply, kotzigEquiv₁_add_one hn,
        (kotzigEquiv₁ n).apply_symm_apply] at h'
      exact h'
  · rintro (rfl | rfl)
    · have h1 : (kotzigEquiv₁ n).symm (step₁ n p) = (kotzigEquiv₁ n).symm p + 1 := by
        apply (kotzigEquiv₁ n).injective
        rw [(kotzigEquiv₁ n).apply_symm_apply, kotzigEquiv₁_add_one hn,
          (kotzigEquiv₁ n).apply_symm_apply]
      rw [h1]
      exact TauCeti.cycleGraph_adj_add_one hnn _
    · have h1 : (kotzigEquiv₁ n).symm (step₁ n q) = (kotzigEquiv₁ n).symm q + 1 := by
        apply (kotzigEquiv₁ n).injective
        rw [(kotzigEquiv₁ n).apply_symm_apply, kotzigEquiv₁_add_one hn,
          (kotzigEquiv₁ n).apply_symm_apply]
      rw [h1]
      exact (TauCeti.cycleGraph_adj_add_one hnn _).symm

private lemma step₀_le_torus {n : ℕ} (hn : 3 ≤ n) [NeZero n] (p : Fin n × Fin n) :
    (cycleGraph n □ cycleGraph n).Adj p (step₀ n p) := by
  dsimp only [step₀]
  split_ifs
  · exact boxProd_adj.mpr (Or.inl ⟨TauCeti.cycleGraph_adj_add_one hn p.1, rfl⟩)
  · exact boxProd_adj.mpr (Or.inr ⟨TauCeti.cycleGraph_adj_add_one hn p.2, rfl⟩)

private lemma step₁_le_torus {n : ℕ} (hn : 3 ≤ n) [NeZero n] (p : Fin n × Fin n) :
    (cycleGraph n □ cycleGraph n).Adj p (step₁ n p) := by
  dsimp only [step₁]
  split_ifs
  · exact boxProd_adj.mpr (Or.inr ⟨TauCeti.cycleGraph_adj_add_one hn p.2, rfl⟩)
  · exact boxProd_adj.mpr (Or.inl ⟨TauCeti.cycleGraph_adj_add_one hn p.1, rfl⟩)

/-- Each Kotzig cycle `kotzigCycleGraph n r` is a subgraph of `cycleGraph n □ cycleGraph n`
for $n \ge 3$. -/
theorem kotzigCycleGraph_le {n : ℕ} (hn : 3 ≤ n) [NeZero n] (r : Fin 2) :
    kotzigCycleGraph n r ≤ cycleGraph n □ cycleGraph n := by
  intro p q hpq
  fin_cases r
  · change (kotzigCycleGraph n 0).Adj p q at hpq
    rw [kotzigCycleGraph_zero_adj hn] at hpq
    rcases hpq with rfl | rfl
    · exact step₀_le_torus hn p
    · exact (step₀_le_torus hn q).symm
  · change (kotzigCycleGraph n 1).Adj p q at hpq
    rw [kotzigCycleGraph_one_adj hn] at hpq
    rcases hpq with rfl | rfl
    · exact step₁_le_torus hn p
    · exact (step₁_le_torus hn q).symm

/-- Each Kotzig cycle `kotzigCycleGraph n r` is isomorphic to `cycleGraph (n * n)`. -/
def kotzigCycleGraphIso (n : ℕ) [NeZero n] (r : Fin 2) :
    kotzigCycleGraph n r ≃g cycleGraph (n * n) :=
  match r with
  | 0 => { toEquiv := (kotzigEquiv₀ n).symm, map_rel_iff' := Iff.rfl }
  | 1 => { toEquiv := (kotzigEquiv₁ n).symm, map_rel_iff' := Iff.rfl }

private lemma step₀_ne_step₁ {n : ℕ} (hn : 3 ≤ n) [NeZero n] (p : Fin n × Fin n) :
    step₀ n p ≠ step₁ n p := by
  dsimp only [step₀, step₁]
  intro h
  split_ifs at h
  · have hx : p.1 + 1 = p.1 := congrArg Prod.fst h
    exact fin_one_ne_zero hn (add_left_cancel (hx.trans (add_zero p.1).symm))
  · have hy : p.2 + 1 = p.2 := congrArg Prod.snd h
    exact fin_one_ne_zero hn (add_left_cancel (hy.trans (add_zero p.2).symm))

private lemma step₁_step₀_ne {n : ℕ} (hn : 3 ≤ n) [NeZero n] (p : Fin n × Fin n) :
    step₁ n (step₀ n p) ≠ p := by
  intro h
  by_cases hp : p.1 + p.2 = 0
  · have h0 : step₀ n p = (p.1 + 1, p.2) := by simp [step₀, hp]
    have hsum : (step₀ n p).1 + (step₀ n p).2 ≠ 0 := by
      rw [h0]
      dsimp only
      rw [add_right_comm, hp, zero_add]
      exact fin_one_ne_zero hn
    have h1 : step₁ n (step₀ n p) = ((step₀ n p).1 + 1, (step₀ n p).2) := by
      simp [step₁, hsum]
    rw [h1, h0] at h
    have hx : p.1 + 1 + 1 = p.1 := congrArg Prod.fst h
    have h2 : (2 : Fin n) = 0 := by
      apply add_left_cancel (a := p.1)
      have h12 : (1 : Fin n) + 1 = 2 := by
        apply Fin.ext
        rw [Fin.val_add]
        have ho : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        rw [ho, Fin.val_two, Nat.mod_eq_of_lt (by omega)]
      rw [add_assoc, h12] at hx
      exact hx.trans (add_zero p.1).symm
    exact fin_two_ne_zero hn h2
  · have h0 : step₀ n p = (p.1, p.2 + 1) := by simp [step₀, hp]
    by_cases hsum : (step₀ n p).1 + (step₀ n p).2 = 0
    · have h1 : step₁ n (step₀ n p) = ((step₀ n p).1, (step₀ n p).2 + 1) := by
        simp [step₁, hsum]
      rw [h1, h0] at h
      have hy : p.2 + 1 + 1 = p.2 := congrArg Prod.snd h
      have h2 : (2 : Fin n) = 0 := by
        apply add_left_cancel (a := p.2)
        have h12 : (1 : Fin n) + 1 = 2 := by
          apply Fin.ext
          rw [Fin.val_add]
          have ho : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
          rw [ho, Fin.val_two, Nat.mod_eq_of_lt (by omega)]
        rw [add_assoc, h12] at hy
        exact hy.trans (add_zero p.2).symm
      exact fin_two_ne_zero hn h2
    · have h1 : step₁ n (step₀ n p) = ((step₀ n p).1 + 1, (step₀ n p).2) := by
        simp [step₁, hsum]
      rw [h1, h0] at h
      have hx : p.1 + 1 = p.1 := congrArg Prod.fst h
      exact fin_one_ne_zero hn (add_left_cancel (hx.trans (add_zero p.1).symm))

private lemma step₀_step₁_ne {n : ℕ} (hn : 3 ≤ n) [NeZero n] (p : Fin n × Fin n) :
    step₀ n (step₁ n p) ≠ p := by
  intro h
  have h1 : (step₁ n p).swap = step₀ n p.swap :=
    (congrArg Prod.swap (step₀_swap p.swap)).symm
  have hswap := congrArg Prod.swap h
  rw [step₀_swap, h1] at hswap
  exact step₁_step₀_ne hn p.swap hswap

private lemma kotzigCycleGraph_disjoint {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {p q : Fin n × Fin n} :
    ¬ ((kotzigCycleGraph n 0).Adj p q ∧ (kotzigCycleGraph n 1).Adj p q) := by
  rintro ⟨h0, h1⟩
  rw [kotzigCycleGraph_zero_adj hn] at h0
  rw [kotzigCycleGraph_one_adj hn] at h1
  rcases h0 with rfl | rfl
  · rcases h1 with h1 | h1
    · exact step₀_ne_step₁ hn p h1
    · exact step₁_step₀_ne hn p h1.symm
  · rcases h1 with h1 | h1
    · exact step₁_step₀_ne hn q h1.symm
    · exact step₀_ne_step₁ hn q h1

private lemma kotzigCycleGraph_cover {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {p q : Fin n × Fin n} (hpq : (cycleGraph n □ cycleGraph n).Adj p q) :
    ∃ r : Fin 2, (kotzigCycleGraph n r).Adj p q := by
  rcases boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h1 with hq1 | hp1
    · have hq : q = (p.1 + 1, p.2) := Prod.ext hq1 h2.symm
      by_cases hsum : p.1 + p.2 = 0
      · refine ⟨0, (kotzigCycleGraph_zero_adj hn).mpr (Or.inl ?_)⟩
        rw [hq]
        simp [step₀, hsum]
      · refine ⟨1, (kotzigCycleGraph_one_adj hn).mpr (Or.inl ?_)⟩
        rw [hq]
        simp [step₁, hsum]
    · have hp : p = (q.1 + 1, q.2) := Prod.ext hp1 h2
      by_cases hsum : q.1 + q.2 = 0
      · refine ⟨0, (kotzigCycleGraph_zero_adj hn).mpr (Or.inr ?_)⟩
        rw [hp]
        simp [step₀, hsum]
      · refine ⟨1, (kotzigCycleGraph_one_adj hn).mpr (Or.inr ?_)⟩
        rw [hp]
        simp [step₁, hsum]
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h2 with hq2 | hp2
    · have hq : q = (p.1, p.2 + 1) := Prod.ext h1.symm hq2
      by_cases hsum : p.1 + p.2 = 0
      · refine ⟨1, (kotzigCycleGraph_one_adj hn).mpr (Or.inl ?_)⟩
        rw [hq]
        simp [step₁, hsum]
      · refine ⟨0, (kotzigCycleGraph_zero_adj hn).mpr (Or.inl ?_)⟩
        rw [hq]
        simp [step₀, hsum]
    · have hp : p = (q.1, q.2 + 1) := Prod.ext h1 hp2
      by_cases hsum : q.1 + q.2 = 0
      · refine ⟨1, (kotzigCycleGraph_one_adj hn).mpr (Or.inr ?_)⟩
        rw [hp]
        simp [step₁, hsum]
      · refine ⟨0, (kotzigCycleGraph_zero_adj hn).mpr (Or.inr ?_)⟩
        rw [hp]
        simp [step₀, hsum]

private lemma kotzigCycleGraph_isGraphDesign {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    IsGraphDesign (cycleGraph n □ cycleGraph n) (cycleGraph (n * n))
      (fun r : Fin 2 ↦
        (cycleGraph n □ cycleGraph n).toSubgraph (kotzigCycleGraph n r)
          (kotzigCycleGraph_le hn r)) := by
  refine ⟨fun r ↦ ?_, fun i j hij ↦ ?_, fun p q hpq ↦ kotzigCycleGraph_cover hn hpq⟩
  · exact ⟨((toSubgraph (kotzigCycleGraph n r) (kotzigCycleGraph_le hn r)
      |>.spanningCoeEquivCoeOfSpanning
        (toSubgraph.isSpanning _ (kotzigCycleGraph_le hn r))).symm).trans
      (kotzigCycleGraphIso n r)⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ p q =>
    have hi : (kotzigCycleGraph n i).Adj p q := he1
    have hj : (kotzigCycleGraph n j).Adj p q := he2
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact kotzigCycleGraph_disjoint hn ⟨hi, hj⟩
    · exact kotzigCycleGraph_disjoint hn ⟨hj, hi⟩
    · exact hij rfl

/-- **Kotzig's theorem (1973)**: for every $n \ge 3$, the toroidal grid
`cycleGraph n □ cycleGraph n` admits a $2$-part `cycleGraph (n * n)`-design (decomposes into two
edge-disjoint spanning Hamiltonian cycles). -/
theorem hasGraphDesign_torus_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    HasGraphDesign (cycleGraph n □ cycleGraph n) (cycleGraph (n * n)) 2 := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨_, kotzigCycleGraph_isGraphDesign hn⟩

/-- For every $n \ge 3$, the $4$-dimensional torus
`(cycleGraph n □ cycleGraph n) □ (cycleGraph n □ cycleGraph n)` decomposes into $2$ edge-disjoint
spanning copies of `cycleGraph (n * n) □ cycleGraph (n * n)`. -/
theorem hasGraphDesign_fourTorus_twoTorus {n : ℕ} (hn : 3 ≤ n) :
    HasGraphDesign ((cycleGraph n □ cycleGraph n) □ (cycleGraph n □ cycleGraph n))
      (cycleGraph (n * n) □ cycleGraph (n * n)) 2 := by
  have : NeZero n := ⟨by omega⟩
  exact HasGraphDesign.boxProd_of_spanning
    (kotzigCycleGraph_isGraphDesign hn)
    (fun r ↦ toSubgraph.isSpanning _ (kotzigCycleGraph_le hn r))
    (kotzigCycleGraph_isGraphDesign hn)
    (fun r ↦ toSubgraph.isSpanning _ (kotzigCycleGraph_le hn r))

end Kotzig

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: $C_3 \square C_3$ decomposes into $2$ edge-disjoint copies of $C_9$. -/
theorem hasGraphDesign_torus_three_cycleGraph_nine :
    HasGraphDesign (cycleGraph 3 □ cycleGraph 3) (cycleGraph 9) 2 :=
  hasGraphDesign_torus_cycleGraph (by decide)

/-- Sharpness counterexample: $C_2 \square C_2$ ($4$ edges) admits no $2$-part $C_4$-design
($8$ edges), showing the lower bound $n \ge 3$ in `hasGraphDesign_torus_cycleGraph` is tight. -/
theorem not_hasGraphDesign_torus_two_cycleGraph_four :
    ¬ HasGraphDesign (cycleGraph 2 □ cycleGraph 2) (cycleGraph 4) 2 := by
  classical
  intro h
  have hcard := h.card_mul_edgeFinset_eq
  have hc2 : (cycleGraph 2).edgeFinset.card = 1 := by decide
  have hc4 : (cycleGraph 4).edgeFinset.card = 4 := card_edgeFinset_cycleGraph (by decide)
  have hgrid : (cycleGraph 2 □ cycleGraph 2).edgeFinset.card = 4 := by
    rw [card_edgeFinset_boxProd, hc2, Fintype.card_fin]
  rw [hc4, hgrid] at hcard
  omega

end SimpleGraph
