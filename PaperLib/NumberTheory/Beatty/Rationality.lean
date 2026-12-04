module

public import PaperLib.NumberTheory.Beatty.Inhomogeneous

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Graham's Rationality Theorem for Inhomogeneous Beatty Partitions

This module proves Graham's (1973) rationality theorem: in any partition of $\mathbb{N}$ into
$k \ge 3$ inhomogeneous Beatty sequences $n \mapsto \lfloor \alpha_i n + \beta_i \rfloor$ with
pairwise distinct positive slopes $\alpha_i > 0$, every slope $\alpha_i$ is rational. Combining
Kronecker's torus approximation theorem with the fractional-part membership characterization and
fractional-part sum invariant of Beatty partitions reduces any putative irrational reciprocal
slope to a $\mathbb{Q}$-rank-$1$ system with nonzero integer coefficients summing to zero, whose
point-by-point jump cancellations and finite root-of-unity sums force a contradiction modulo a
common denominator. We also construct the $k = 3$ golden-ratio counterexample with repeated slopes
$\alpha = (\varphi, 2\varphi^2, 2\varphi^2)$, showing that pairwise distinctness of the slopes is
indispensable at $k = 3$.

## Main declarations

* `Beatty.not_irrational_of_partitionsNat`, `Beatty.exists_rat_of_partitionsNat`: Graham's
  rationality theorem for partitions of $\mathbb{N}$ into $k \ge 3$ inhomogeneous Beatty sequences
  with pairwise distinct positive slopes under standard Lean axioms.
* `Beatty.not_irrational_of_strictMono_partitionsNat`,
  `Beatty.exists_rat_of_strictMono_partitionsNat`: specialization to strictly increasing positive
  slopes $0 < \alpha_0 < \dots < \alpha_{k - 1}$ for $k \ge 3$.
* `Beatty.exists_irrational_partitionsNat_three_noninjective`: $k = 3$ irrational Beatty partition
  of $\mathbb{N}$ with non-distinct positive slopes $\alpha = (\varphi, 2\varphi^2, 2\varphi^2)$,
  demonstrating sharpness of the injectivity hypothesis `Function.Injective α`.
-/

public section

namespace Beatty

section GrahamRationality

/-!
### Kronecker approximation by arbitrarily large natural multipliers
-/

private lemma exists_nat_mul_approx_int {d : ℕ} (w : Fin d → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, 1 ≤ R ∧ ∃ p : Fin d → ℤ, ∀ r, |(R : ℝ) * w r - (p r : ℝ)| < η := by
  let B : ℕ := ⌈1 / η⌉₊ + 1
  have hBpos : 0 < B := Nat.succ_pos _
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hBpos
  have hinvB : 1 / (B : ℝ) < η := by
    have hlt : 1 / η < (B : ℝ) := by
      have hle : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [B]; push_cast; linarith
    rw [div_lt_iff₀ hBR]
    linarith [(div_lt_iff₀ hη).1 hlt]
  let cell : Fin (B ^ d + 1) → (Fin d → Fin B) := fun t r ↦
    ⟨⌊Int.fract ((t : ℝ) * w r) * (B : ℝ)⌋₊, by
      have h1 : Int.fract ((t : ℝ) * w r) < 1 := Int.fract_lt_one _
      have h0 : 0 ≤ Int.fract ((t : ℝ) * w r) := Int.fract_nonneg _
      have hmul : Int.fract ((t : ℝ) * w r) * (B : ℝ) < (B : ℝ) := by nlinarith
      have hfl : (⌊Int.fract ((t : ℝ) * w r) * (B : ℝ)⌋₊ : ℝ) ≤
          Int.fract ((t : ℝ) * w r) * (B : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast hfl.trans_lt hmul⟩
  have hcard : Fintype.card (Fin d → Fin B) < Fintype.card (Fin (B ^ d + 1)) := by simp
  obtain ⟨t₁, t₂, hne, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  have hwlog : ∃ a b : Fin (B ^ d + 1), a < b ∧ cell a = cell b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t₁, t₂, hlt, hcell⟩
    · exact ⟨t₂, t₁, hgt, hcell.symm⟩
  obtain ⟨a, b, hab, hab_eq⟩ := hwlog
  refine ⟨(b : ℕ) - (a : ℕ), by omega,
    fun r ↦ ⌊((b : ℕ) : ℝ) * w r⌋ - ⌊((a : ℕ) : ℝ) * w r⌋, fun r ↦ ?_⟩
  have hr := congrArg (fun f ↦ (f r).val) hab_eq
  dsimp [cell] at hr
  let fa := Int.fract (((a : ℕ) : ℝ) * w r)
  let fb := Int.fract (((b : ℕ) : ℝ) * w r)
  have hfa0 : 0 ≤ fa := Int.fract_nonneg _
  have hfb0 : 0 ≤ fb := Int.fract_nonneg _
  let c : ℕ := ⌊fa * (B : ℝ)⌋₊
  have ha1 : (c : ℝ) ≤ fa * (B : ℝ) := Nat.floor_le (by positivity)
  have ha2 : fa * (B : ℝ) < (c : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb1 : (c : ℝ) ≤ fb * (B : ℝ) := by
    rw [show c = ⌊fb * (B : ℝ)⌋₊ from hr]; exact Nat.floor_le (by positivity)
  have hb2 : fb * (B : ℝ) < (c : ℝ) + 1 := by
    rw [show c = ⌊fb * (B : ℝ)⌋₊ from hr]; exact Nat.lt_floor_add_one _
  have hdiffB : |fb - fa| * (B : ℝ) < 1 := by
    rw [← abs_of_pos hBR, ← abs_mul, sub_mul, abs_lt]; constructor <;> linarith
  have hdiff : |fb - fa| < 1 / (B : ℝ) := (lt_div_iff₀ hBR).2 hdiffB
  have hcast : (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) * w r -
      ((⌊((b : ℕ) : ℝ) * w r⌋ - ⌊((a : ℕ) : ℝ) * w r⌋ : ℤ) : ℝ) = fb - fa := by
    rw [Nat.cast_sub hab.le]; dsimp [fa, fb]; rw [Int.fract, Int.fract]; push_cast; ring
  rw [hcast]
  exact hdiff.trans hinvB

private lemma kronecker_nat_approx {d : ℕ} {ν : Fin d → ℝ}
    (hlin : ∀ (c : Fin d → ℤ) (c₀ : ℤ),
      (∑ r : Fin d, (c r : ℝ) * ν r) + (c₀ : ℝ) = 0 → c = 0 ∧ c₀ = 0)
    (y : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) (B₀ : ℕ) :
    ∃ M : ℕ, B₀ ≤ M ∧ ∀ r : Fin d, ∃ z : ℤ, |(M : ℝ) * ν r - y r - (z : ℝ)| < ε := by
  let ν' : Fin (d + 1) → ℝ := Fin.snoc ν 1
  let y' : Fin (d + 1) → ℝ := Fin.snoc y 0
  have hnonres : ∀ k : Fin (d + 1) → ℤ, ∑ i : Fin (d + 1), (k i : ℝ) * ν' i = 0 → k = 0 := by
    intro k hk
    rw [Fin.sum_univ_castSucc] at hk
    simp only [ν', Fin.snoc_castSucc, Fin.snoc_last, mul_one] at hk
    obtain ⟨hc, hc₀⟩ := hlin (fun r ↦ k r.castSucc) (k (Fin.last d)) hk
    ext i
    exact Fin.lastCases hc₀ (fun r ↦ congrFun hc r) i
  have hd : DenseRange (fun t : ℝ ↦ fun i : Fin (d + 1) ↦ ((0 + ν' i * t : ℝ) : UnitAddCircle)) :=
    (TauCeti.AddCircle.denseRange_coe_add_mul_iff (p := (1 : ℝ)) one_ne_zero 0 ν').2 hnonres
  let V : ℝ := 1 + ∑ r : Fin d, |ν r|
  have hV : 0 < V := by
    have : 0 ≤ ∑ r : Fin d, |ν r| := Finset.sum_nonneg fun r _ ↦ abs_nonneg _
    dsimp [V]; linarith
  let δ : ℝ := ε / (4 * V)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨t, ht⟩ := Metric.denseRange_iff.1 hd (fun i ↦ (y' i : UnitAddCircle)) δ hδ0
  let z' : Fin (d + 1) → ℤ := fun i ↦ round (ν' i * t - y' i)
  have hz' : ∀ i : Fin (d + 1), |ν' i * t - y' i - (z' i : ℝ)| < δ := by
    intro i
    have hdist : dist (y' i : UnitAddCircle) ((0 + ν' i * t : ℝ) : UnitAddCircle) < δ :=
      (dist_pi_lt_iff hδ0).1 ht i
    rw [dist_comm, dist_eq_norm, zero_add] at hdist
    have hsub : ((ν' i * t : ℝ) : UnitAddCircle) - (y' i : UnitAddCircle) =
        ((ν' i * t - y' i : ℝ) : UnitAddCircle) := rfl
    rw [hsub, UnitAddCircle.norm_eq] at hdist
    exact hdist
  let m₀ : ℤ := z' (Fin.last d)
  let η : ℝ := t - (m₀ : ℝ)
  have hη : |η| < δ := by
    have hlast := hz' (Fin.last d)
    simpa [ν', y', z', m₀, η] using hlast
  have hm₀_approx : ∀ r : Fin d, |(m₀ : ℝ) * ν r - y r - (z' r.castSucc : ℝ)| < ε / 2 := by
    intro r
    have hcast := hz' r.castSucc
    simp only [ν', y', Fin.snoc_castSucc] at hcast
    have hdecomp : (m₀ : ℝ) * ν r - y r - (z' r.castSucc : ℝ) =
        (ν r * t - y r - (z' r.castSucc : ℝ)) - ν r * η := by dsimp [η]; ring
    have hleV : 1 + |ν r| ≤ V := by
      have hsingle : |ν r| ≤ ∑ j : Fin d, |ν j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (ν j)) (Finset.mem_univ r)
      dsimp [V]; linarith
    rw [hdecomp]
    calc |(ν r * t - y r - (z' r.castSucc : ℝ)) - ν r * η|
        ≤ |ν r * t - y r - (z' r.castSucc : ℝ)| + |ν r * η| := abs_sub _ _
      _ = |ν r * t - y r - (z' r.castSucc : ℝ)| + |ν r| * |η| := by rw [abs_mul]
      _ < δ + |ν r| * δ := by
        have : |ν r| * |η| ≤ |ν r| * δ := mul_le_mul_of_nonneg_left hη.le (abs_nonneg _)
        linarith
      _ = (1 + |ν r|) * δ := by ring
      _ ≤ V * δ := mul_le_mul_of_nonneg_right hleV hδ0.le
      _ = ε / 4 := by dsimp [δ]; field_simp [hV.ne']
      _ < ε / 2 := by linarith
  let K : ℕ := m₀.natAbs + B₀ + 1
  have hKpos : 0 < (K : ℝ) := by dsimp [K]; positivity
  obtain ⟨R, hR, p, hp⟩ :=
    exists_nat_mul_approx_int ν (by positivity : 0 < ε / (2 * (K : ℝ)))
  have hB₀_le : (B₀ : ℤ) ≤ m₀ + (K : ℤ) * (R : ℤ) := by
    have hKR : (K : ℤ) ≤ (K : ℤ) * (R : ℤ) := by
      have hR1 : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
      have hK0 : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
      nlinarith
    have hKm : -m₀ + (B₀ : ℤ) ≤ (K : ℤ) := by dsimp [K]; omega
    omega
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (a := m₀ + (K : ℤ) * (R : ℤ))
    (le_trans (Nat.cast_nonneg B₀) hB₀_le)
  have hBM : B₀ ≤ M := by
    have : (B₀ : ℤ) ≤ (M : ℤ) := hM ▸ hB₀_le
    exact_mod_cast this
  refine ⟨M, hBM, fun r ↦ ⟨z' r.castSucc + (K : ℤ) * p r, ?_⟩⟩
  have hMR : (M : ℝ) = (m₀ : ℝ) + (K : ℝ) * (R : ℝ) := by
    have : ((M : ℤ) : ℝ) = ((m₀ + (K : ℤ) * (R : ℤ) : ℤ) : ℝ) := by rw [← hM]
    push_cast at this; exact this
  have hsplit : (M : ℝ) * ν r - y r - ((z' r.castSucc + (K : ℤ) * p r : ℤ) : ℝ) =
      ((m₀ : ℝ) * ν r - y r - (z' r.castSucc : ℝ)) +
        (K : ℝ) * ((R : ℝ) * ν r - (p r : ℝ)) := by
    rw [hMR]; push_cast; ring
  rw [hsplit]
  calc |((m₀ : ℝ) * ν r - y r - (z' r.castSucc : ℝ)) + (K : ℝ) * ((R : ℝ) * ν r - (p r : ℝ))|
      ≤ |(m₀ : ℝ) * ν r - y r - (z' r.castSucc : ℝ)| +
          |(K : ℝ) * ((R : ℝ) * ν r - (p r : ℝ))| := abs_add_le _ _
    _ = |(m₀ : ℝ) * ν r - y r - (z' r.castSucc : ℝ)| +
          (K : ℝ) * |(R : ℝ) * ν r - (p r : ℝ)| := by
        rw [abs_mul, abs_of_pos hKpos]
    _ < ε / 2 + (K : ℝ) * (ε / (2 * (K : ℝ))) :=
        add_lt_add (hm₀_approx r) (mul_lt_mul_of_pos_left (hp r) hKpos)
    _ = ε := by field_simp [hKpos.ne']; ring

private lemma kronecker_nat_approx_one {ν : ℝ} (hν : Irrational ν) (y : ℝ) {ε : ℝ}
    (hε : 0 < ε) (B₀ : ℕ) :
    ∃ M : ℕ, B₀ ≤ M ∧ ∃ z : ℤ, |(M : ℝ) * ν - y - (z : ℝ)| < ε := by
  have hlin : ∀ (c : Fin 1 → ℤ) (c₀ : ℤ),
      (∑ r : Fin 1, (c r : ℝ) * (fun _ ↦ ν) r) + (c₀ : ℝ) = 0 → c = 0 ∧ c₀ = 0 := by
    intro c c₀ hsum
    rw [Fin.sum_univ_one] at hsum
    by_cases hc : c 0 = 0
    · simp only [hc, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at hsum
      exact ⟨funext fun r ↦ Fin.fin_one_eq_zero r ▸ hc, hsum⟩
    · have hcR : (c 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hc
      let q : ℚ := (-c₀ : ℚ) / (c 0 : ℚ)
      have hrat : (q : ℝ) = ν := by
        dsimp [q]; push_cast; field_simp [hcR]; linarith
      exact False.elim (hν ⟨q, hrat⟩)
  obtain ⟨M, hBM, hM⟩ := kronecker_nat_approx hlin (fun _ ↦ y) hε B₀
  exact ⟨M, hBM, hM 0⟩

/-!
### Fractional-part perturbation and jump calculus
-/

private lemma fract_lt_of_approx_half {γ u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {w : ℝ} {z : ℤ}
    (h : |w - (γ - u / 2) - (z : ℝ)| < u / 4) :
    Int.fract (γ - w) < u := by
  let r : ℝ := (γ - w) + (z : ℝ)
  have hr_eq : r = u / 2 - (w - (γ - u / 2) - (z : ℝ)) := by dsimp [r]; ring
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hr0 : 0 ≤ r := by rw [hr_eq]; linarith
  have hru : r < u := by rw [hr_eq]; linarith
  have hshift : γ - w = r + ((-z : ℤ) : ℝ) := by dsimp [r]; push_cast; ring
  rw [hshift, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hr0, hru.trans hu1⟩]
  exact hru

private lemma fract_sub_eq_of_abs_lt {y e : ℝ} (hy : Int.fract y ≠ 0)
    (he : |e| < min (Int.fract y) (1 - Int.fract y)) :
    Int.fract (y - e) ≠ 0 ∧ Int.fract (y - e) = Int.fract y - e := by
  let f : ℝ := Int.fract y
  have hf0 : 0 < f := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hy)
  have hf1 : f < 1 := Int.fract_lt_one y
  obtain ⟨he1, he2⟩ := abs_lt.1 he
  have hmin1 : min f (1 - f) ≤ f := min_le_left _ _
  have hmin2 : min f (1 - f) ≤ 1 - f := min_le_right _ _
  have hlo : 0 < f - e := by linarith
  have hhi : f - e < 1 := by linarith
  have hdecomp : y - e = (f - e) + (⌊y⌋ : ℝ) := by dsimp [f]; rw [Int.fract]; ring
  rw [hdecomp, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hlo.le, hhi⟩]
  exact ⟨hlo.ne', rfl⟩

private lemma fract_jump_step {y : ℝ} {a : ℤ} (ha : a ≠ 0) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : |(a : ℝ)| * δ ≤
      if Int.fract y = 0 then 1 / 2 else min (Int.fract y) (1 - Int.fract y) / 2) :
    Int.fract (y - (a : ℝ) * (δ / 2)) ≠ 0 ∧
      Int.fract (y + (a : ℝ) * (δ / 2)) ≠ 0 ∧
      Int.fract (y - (a : ℝ) * (δ / 2)) - Int.fract (y + (a : ℝ) * (δ / 2)) =
        (if Int.fract y = 0 then (if 0 < a then (1 : ℝ) else -1) else 0) - (a : ℝ) * δ := by
  by_cases hfy : Int.fract y = 0
  · simp only [hfy, ↓reduceIte] at hδ ⊢
    have hy_int : y = (⌊y⌋ : ℝ) := by
      have := Int.fract_add_floor y
      rw [hfy, zero_add] at this
      exact this.symm
    rcases lt_trichotomy 0 a with ha_pos | rfl | ha_neg
    · simp only [ha_pos, ↓reduceIte]
      have haR : 0 < (a : ℝ) := Int.cast_pos.2 ha_pos
      let η : ℝ := (a : ℝ) * (δ / 2)
      have hη0 : 0 < η := by dsimp [η]; positivity
      have hη_le : η ≤ 1 / 4 := by
        rw [abs_of_pos haR] at hδ; dsimp [η]; linarith
      have hp : y - (a : ℝ) * (δ / 2) = (1 - η) + ((⌊y⌋ - 1 : ℤ) : ℝ) := by
        conv_lhs => rw [hy_int]
        dsimp [η]; push_cast; ring
      have hm : y + (a : ℝ) * (δ / 2) = η + (⌊y⌋ : ℝ) := by
        conv_lhs => rw [hy_int]
        dsimp [η]; ring
      have hfp : Int.fract (y - (a : ℝ) * (δ / 2)) = 1 - η := by
        rw [hp, Int.fract_add_intCast]
        exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
      have hfm : Int.fract (y + (a : ℝ) * (δ / 2)) = η := by
        rw [hm, Int.fract_add_intCast]
        exact Int.fract_eq_self.2 ⟨hη0.le, by linarith⟩
      rw [hfp, hfm]
      exact ⟨by linarith, by linarith, by dsimp [η]; ring⟩
    · exact False.elim (ha rfl)
    · have hnot_pos : ¬ (0 < a) := by omega
      simp only [hnot_pos, ↓reduceIte]
      have haR : (a : ℝ) < 0 := Int.cast_lt_zero.2 ha_neg
      let η : ℝ := -(a : ℝ) * (δ / 2)
      have hη0 : 0 < η := by dsimp [η]; nlinarith
      have hη_le : η ≤ 1 / 4 := by
        rw [abs_of_neg haR] at hδ; dsimp [η]; linarith
      have hp : y - (a : ℝ) * (δ / 2) = η + (⌊y⌋ : ℝ) := by
        conv_lhs => rw [hy_int]
        dsimp [η]; ring
      have hm : y + (a : ℝ) * (δ / 2) = (1 - η) + ((⌊y⌋ - 1 : ℤ) : ℝ) := by
        conv_lhs => rw [hy_int]
        dsimp [η]; push_cast; ring
      have hfp : Int.fract (y - (a : ℝ) * (δ / 2)) = η := by
        rw [hp, Int.fract_add_intCast]
        exact Int.fract_eq_self.2 ⟨hη0.le, by linarith⟩
      have hfm : Int.fract (y + (a : ℝ) * (δ / 2)) = 1 - η := by
        rw [hm, Int.fract_add_intCast]
        exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
      rw [hfp, hfm]
      exact ⟨by linarith, by linarith, by dsimp [η]; ring⟩
  · simp only [hfy, ↓reduceIte] at hδ ⊢
    have hmin_pos : 0 < min (Int.fract y) (1 - Int.fract y) :=
      lt_min (lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hfy))
        (sub_pos.2 (Int.fract_lt_one y))
    have habs_p : |(a : ℝ) * (δ / 2)| < min (Int.fract y) (1 - Int.fract y) := by
      rw [abs_mul, abs_of_pos (half_pos hδ0)]; linarith
    have habs_m : |-((a : ℝ) * (δ / 2))| < min (Int.fract y) (1 - Int.fract y) := by
      rwa [abs_neg]
    obtain ⟨hp_ne, hp_eq⟩ := fract_sub_eq_of_abs_lt hfy habs_p
    obtain ⟨hm_ne, hm_eq⟩ := fract_sub_eq_of_abs_lt hfy habs_m
    have hadd : y + (a : ℝ) * (δ / 2) = y - -((a : ℝ) * (δ / 2)) := by ring
    rw [hadd] at *
    exact ⟨hp_ne, hm_ne, by rw [hp_eq, hm_eq]; ring⟩

/-!
### Additive character on `ℝ / ℤ` and finite root-of-unity geometric sums
-/

private noncomputable def charExp (y : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))

private lemma charExp_add (y₁ y₂ : ℝ) : charExp (y₁ + y₂) = charExp y₁ * charExp y₂ := by
  simp only [charExp, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma charExp_intCast (z : ℤ) : charExp (z : ℝ) = 1 := by
  rw [charExp]
  have : 2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) : ℂ) =
      (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma charExp_add_intCast (y : ℝ) (z : ℤ) : charExp (y + (z : ℝ)) = charExp y := by
  rw [charExp_add, charExp_intCast, mul_one]

private lemma charExp_nat_mul (n : ℕ) (y : ℝ) : charExp ((n : ℝ) * y) = (charExp y) ^ n := by
  induction n with
  | zero => simp [charExp]
  | succ n ih =>
    have : ((n + 1 : ℕ) : ℝ) * y = (n : ℝ) * y + y := by push_cast; ring
    rw [this, charExp_add, ih, pow_succ]

private lemma charExp_eq_one_iff (y : ℝ) : charExp y = 1 ↔ ∃ z : ℤ, y = (z : ℝ) := by
  rw [charExp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
        Complex.I_ne_zero
    have hEq : (y : ℂ) = ((z : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hz]
      push_cast
      ring
    exact Complex.ofReal_injective hEq
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; ring⟩

private lemma sum_charExp_div_eq_zero {A : ℕ} (hA : 1 ≤ A) {num : ℤ}
    (hndvd : ¬ ((A : ℤ) ∣ num)) :
    ∑ r ∈ Finset.range A, charExp ((r : ℝ) * ((num : ℝ) / (A : ℝ))) = 0 := by
  let ζ : ℂ := charExp ((num : ℝ) / (A : ℝ))
  have hterm : ∀ r : ℕ, charExp ((r : ℝ) * ((num : ℝ) / (A : ℝ))) = ζ ^ r :=
    fun r ↦ charExp_nat_mul r _
  simp_rw [hterm]
  have hAR : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    obtain ⟨z, hz⟩ := (charExp_eq_one_iff _).1 h1
    have hmul : (num : ℝ) = (A : ℝ) * (z : ℝ) := by
      have h := congrArg (· * (A : ℝ)) hz
      field_simp [hAR] at h
      linarith
    have hmulZ : num = (A : ℤ) * z := by exact_mod_cast hmul
    exact hndvd ⟨z, hmulZ⟩
  have hζ_pow : ζ ^ A = 1 := by
    dsimp [ζ]
    rw [← charExp_nat_mul]
    have : (A : ℝ) * ((num : ℝ) / (A : ℝ)) = (num : ℝ) := by field_simp [hAR]
    rw [this]
    exact charExp_intCast num
  rw [geom_sum_eq hζ_ne A, hζ_pow, sub_self, zero_div]

/-!
### Jump-set parametrization in `[0, 1)` for a nonzero integer frequency
-/

private def intSgn (a : ℤ) : ℤ :=
  if 0 < a then 1 else -1

private lemma intSgn_mul_natAbs (a : ℤ) : intSgn a * (a.natAbs : ℤ) = a := by
  dsimp [intSgn]
  rcases lt_trichotomy 0 a with hpos | rfl | hneg
  · simp [hpos, Int.natAbs_of_nonneg hpos.le]
  · simp
  · have hnp : ¬ (0 < a) := by omega
    have habs : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos hneg.le
    simp [hnp, habs]

private lemma intSgn_sq (a : ℤ) : intSgn a * intSgn a = 1 := by
  dsimp [intSgn]; split_ifs <;> norm_num

private lemma intSgn_cast_sq (a : ℤ) : (intSgn a : ℝ) * (intSgn a : ℝ) = 1 := by
  exact_mod_cast intSgn_sq a

private lemma intSgn_ne_zero (a : ℤ) : intSgn a ≠ 0 := by
  dsimp [intSgn]; split_ifs <;> norm_num

private noncomputable def jumpPoint (w : ℝ) (a : ℤ) (r : Fin a.natAbs) : ℝ :=
  (Int.fract ((intSgn a : ℝ) * w) + (r : ℝ)) / (a.natAbs : ℝ)

private lemma jumpPoint_mem_Ico (w : ℝ) {a : ℤ} (ha : a ≠ 0) (r : Fin a.natAbs) :
    jumpPoint w a r ∈ Set.Ico (0 : ℝ) 1 := by
  let A : ℕ := a.natAbs
  have hA : 1 ≤ A := Int.natAbs_pos.2 ha
  have hAR : 0 < (A : ℝ) := by exact_mod_cast hA
  let φ : ℝ := Int.fract ((intSgn a : ℝ) * w)
  have hφ0 : 0 ≤ φ := Int.fract_nonneg _
  have hφ1 : φ < 1 := Int.fract_lt_one _
  have hr_lt : (r : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast r.isLt
  refine ⟨div_nonneg (by positivity) hAR.le, (div_lt_one hAR).2 (by linarith)⟩

private lemma jumpPoint_injective (w : ℝ) {a : ℤ} (ha : a ≠ 0) :
    Function.Injective (jumpPoint w a) := by
  intro r₁ r₂ hEq
  have hAR : (a.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 ha
  dsimp [jumpPoint] at hEq
  rw [div_left_inj₀ hAR] at hEq
  have hrR : ((r₁ : ℕ) : ℝ) = ((r₂ : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hrR)

private lemma fract_sub_mul_eq_zero_iff_mem_image_jumpPoint (w : ℝ) {a : ℤ} (ha : a ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    Int.fract (w - (a : ℝ) * t) = 0 ↔
      t ∈ (Finset.univ : Finset (Fin a.natAbs)).image (jumpPoint w a) := by
  let s : ℤ := intSgn a
  let A : ℕ := a.natAbs
  have hA : 1 ≤ A := Int.natAbs_pos.2 ha
  have hAR : 0 < (A : ℝ) := by exact_mod_cast hA
  have hsa : (s : ℝ) * (A : ℝ) = (a : ℝ) := by
    have hZ := congrArg (Int.cast (R := ℝ)) (intSgn_mul_natAbs a)
    rw [Int.cast_mul, Int.cast_natCast] at hZ
    exact hZ
  have hss : (s : ℝ) * (s : ℝ) = 1 := intSgn_cast_sq a
  let φ : ℝ := Int.fract ((s : ℝ) * w)
  constructor
  · intro hfr
    have hw_int : w - (a : ℝ) * t = (⌊w - (a : ℝ) * t⌋ : ℝ) := by
      have := Int.fract_add_floor (w - (a : ℝ) * t)
      rw [hfr, zero_add] at this
      exact this.symm
    let z : ℤ := ⌊w - (a : ℝ) * t⌋
    have hAt : (A : ℝ) * t = φ + ((⌊(s : ℝ) * w⌋ - s * z : ℤ) : ℝ) := by
      have hmul_s : (s : ℝ) * (w - (a : ℝ) * t) = (s : ℝ) * (z : ℝ) :=
        congrArg ((s : ℝ) * ·) hw_int
      have hsw : (s : ℝ) * w = φ + (⌊(s : ℝ) * w⌋ : ℝ) := (Int.fract_add_floor _).symm
      have halg : (s : ℝ) * (w - (a : ℝ) * t) = (s : ℝ) * w - (A : ℝ) * t := by
        rw [← hsa, mul_sub, ← mul_assoc, ← mul_assoc, hss, one_mul]
      rw [halg, hsw] at hmul_s
      push_cast
      linarith
    let nZ : ℤ := ⌊(s : ℝ) * w⌋ - s * z
    have hφ0 : 0 ≤ φ := Int.fract_nonneg _
    have hφ1 : φ < 1 := Int.fract_lt_one _
    have ht0 : 0 ≤ (A : ℝ) * t := mul_nonneg hAR.le ht.1
    have ht1 : (A : ℝ) * t < (A : ℝ) := by nlinarith [ht.2]
    have hn_loR : (-1 : ℝ) < (nZ : ℝ) := by dsimp [nZ]; linarith
    have hn_hiR : (nZ : ℝ) < (A : ℝ) := by dsimp [nZ]; linarith
    have hn_lo : (-1 : ℤ) < nZ := by exact_mod_cast hn_loR
    have hn_hi : nZ < (A : ℤ) := by exact_mod_cast hn_hiR
    obtain ⟨rNat, hrNat⟩ := Int.eq_ofNat_of_zero_le (a := nZ) (by omega)
    have hr_lt : rNat < A := by omega
    refine Finset.mem_image.2 ⟨⟨rNat, hr_lt⟩, Finset.mem_univ _, ?_⟩
    change (φ + (rNat : ℝ)) / (A : ℝ) = t
    have hnR : (nZ : ℝ) = (rNat : ℝ) := by exact_mod_cast hrNat
    rw [← hnR]
    field_simp [hAR.ne']
    linarith
  · intro hmem
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hmem
    have hmul : (a : ℝ) * jumpPoint w a r = (s : ℝ) * (φ + (r : ℝ)) := by
      rw [← hsa, jumpPoint]
      change (s : ℝ) * (A : ℝ) * ((φ + (r : ℝ)) / (A : ℝ)) = _
      field_simp [hAR.ne']
    have hval : w - (a : ℝ) * jumpPoint w a r =
        ((s * (⌊(s : ℝ) * w⌋ - ((r : ℕ) : ℤ)) : ℤ) : ℝ) := by
      have hw_eq : w = (s : ℝ) * (φ + (⌊(s : ℝ) * w⌋ : ℝ)) := by
        calc w = ((s : ℝ) * (s : ℝ)) * w := by rw [hss, one_mul]
          _ = (s : ℝ) * ((s : ℝ) * w) := by ring
          _ = (s : ℝ) * (φ + (⌊(s : ℝ) * w⌋ : ℝ)) := by rw [Int.fract_add_floor]
      conv_lhs => rw [hmul, hw_eq]
      push_cast; ring
    rw [hval, Int.fract_intCast]

/-!
### Graham's rationality theorem (`3 ≤ k`)
-/

/-- **Graham's rationality theorem (irrationality exclusion form)**: in any partition of
$\mathbb{N}$ into $k \ge 3$ inhomogeneous Beatty sequences with pairwise distinct positive slopes
$\alpha_i > 0$, no slope $\alpha_i$ is irrational. -/
theorem not_irrational_of_partitionsNat {k : ℕ} (hk : 3 ≤ k) {α β : Fin k → ℝ}
    (hinj : Function.Injective α) (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i₀ : Fin k) :
    ¬ Irrational (α i₀) := by
  classical
  intro hirr0
  have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have hk2 : 2 ≤ k := by omega
  let x : Fin k → ℝ := fun i ↦ (α i)⁻¹
  let γ : Fin k → ℝ := fun i ↦ β i / α i
  have hα1 : ∀ i, 1 < α i := one_lt_of_partitionsNat hk2 hpos hP
  have hx_pos : ∀ i, 0 < x i := fun i ↦ inv_pos.2 (hpos i)
  have hx_lt_one : ∀ i, x i < 1 := fun i ↦ inv_lt_one_of_one_lt₀ (hα1 i)
  have hx_inj : Function.Injective x := fun i j h ↦ hinj (inv_injective h)
  have hx_irr0 : Irrational (x i₀) := irrational_inv_iff.2 hirr0
  have hx_sum : ∑ i : Fin k, x i = 1 := sum_inv_eq_one_of_partitionsNat hk2 hpos hP
  have hx_add_lt_one : ∀ {i j : Fin k}, i ≠ j → x i + x j < 1 := by
    intro i j hij
    have hcard_lt : ({i, j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      have hle2 : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨l, _, hl_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl_not
    push Not at hl_not
    have hsub_sum : ∑ r ∈ ({i, j, l} : Finset (Fin k)), x r ≤ ∑ r : Fin k, x r :=
      Finset.sum_le_univ_sum_of_nonneg fun r ↦ (hx_pos r).le
    rw [Finset.sum_insert (by simp [hij, hl_not.1.symm]),
      Finset.sum_insert (by simp [hl_not.2.symm]), Finset.sum_singleton, hx_sum] at hsub_sum
    linarith [hx_pos l]
  have hmem_iff : ∀ (i : Fin k) {N : ℕ}, 1 ≤ N →
      ((N : ℤ) ∈ Set.range (inhomogSeq (α i) (β i)) ↔ Int.fract (γ i - (N : ℝ) * x i) < x i) := by
    intro i N hN
    simpa [γ, x, div_eq_mul_inv] using mem_range_inhomogSeq_iff_fract_lt hk2 hpos hP i hN
  -- Step 2: every `x j` lies in `ℚ + ℚ · x i₀`.
  have hrat_comb : ∀ j : Fin k, ∃ q₀ q₁ : ℚ, x j = (q₀ : ℝ) + (q₁ : ℝ) * x i₀ := by
    intro j
    by_cases hj : j = i₀
    · subst hj; exact ⟨0, 1, by simp⟩
    · by_contra hno
      push Not at hno
      let ν₂ : Fin 2 → ℝ := ![x i₀, x j]
      have hlin₂ : ∀ (c : Fin 2 → ℤ) (c₀ : ℤ),
          (∑ r : Fin 2, (c r : ℝ) * ν₂ r) + (c₀ : ℝ) = 0 → c = 0 ∧ c₀ = 0 := by
        intro c c₀ hsum
        rw [Fin.sum_univ_two] at hsum
        simp only [ν₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
        by_cases hc1 : c 1 = 0
        · simp only [hc1, Int.cast_zero, zero_mul, add_zero] at hsum
          by_cases hc0 : c 0 = 0
          · simp only [hc0, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at hsum
            refine ⟨funext fun r ↦ ?_, hsum⟩
            fin_cases r <;> assumption
          · have hc0R : (c 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hc0
            let q : ℚ := (-c₀ : ℚ) / (c 0 : ℚ)
            have hrat : (q : ℝ) = x i₀ := by
              dsimp [q]; push_cast; field_simp [hc0R]; linarith
            exact False.elim (hx_irr0 ⟨q, hrat⟩)
        · have hc1R : (c 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hc1
          let q₀' : ℚ := (-c₀ : ℚ) / (c 1 : ℚ)
          let q₁' : ℚ := (-(c 0) : ℚ) / (c 1 : ℚ)
          refine False.elim (hno q₀' q₁' ?_)
          dsimp [q₀', q₁']; push_cast; field_simp [hc1R]; linarith
      let ε₂ : ℝ := min (x i₀ / 4) (x j / 4)
      have hε₂ : 0 < ε₂ := lt_min (by linarith [hx_pos i₀]) (by linarith [hx_pos j])
      obtain ⟨N, hN1, hNapprox⟩ :=
        kronecker_nat_approx hlin₂ ![γ i₀ - x i₀ / 2, γ j - x j / 2] hε₂ 1
      obtain ⟨z₀, hz₀⟩ := hNapprox 0
      obtain ⟨z₁, hz₁⟩ := hNapprox 1
      simp only [ν₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hz₀ hz₁
      have hf₀ : Int.fract (γ i₀ - (N : ℝ) * x i₀) < x i₀ :=
        fract_lt_of_approx_half (hx_pos i₀) (hx_lt_one i₀)
          (hz₀.trans_le (min_le_left _ _))
      have hf₁ : Int.fract (γ j - (N : ℝ) * x j) < x j :=
        fract_lt_of_approx_half (hx_pos j) (hx_lt_one j)
          (hz₁.trans_le (min_le_right _ _))
      exact Set.disjoint_left.1 (hP.pairwise_disjoint hj)
        ((hmem_iff j hN1).2 hf₁) ((hmem_iff i₀ hN1).2 hf₀)
  -- Step 3: clear denominators over a common positive denominator `Q`; show `∑ a j = 0`, `a j ≠ 0`
  let q₀ : Fin k → ℚ := fun j ↦ Classical.choose (hrat_comb j)
  let q₁ : Fin k → ℚ := fun j ↦ Classical.choose (Classical.choose_spec (hrat_comb j))
  have hq_eq : ∀ j : Fin k, x j = (q₀ j : ℝ) + (q₁ j : ℝ) * x i₀ :=
    fun j ↦ Classical.choose_spec (Classical.choose_spec (hrat_comb j))
  let Q : ℕ := ∏ j : Fin k, (q₀ j).den * (q₁ j).den
  have hQ_pos : 1 ≤ Q := Finset.prod_pos fun j _ ↦ Nat.mul_pos (q₀ j).pos (q₁ j).pos
  have hQR_pos : 0 < (Q : ℝ) := by exact_mod_cast hQ_pos
  let θ : ℝ := x i₀ / (Q : ℝ)
  have hθ_irr : Irrational θ := by
    rintro ⟨r, hr⟩
    refine hx_irr0 ⟨(Q : ℚ) * r, ?_⟩
    have : (Q : ℝ) * θ = x i₀ := by dsimp [θ]; field_simp [hQR_pos.ne']
    rw [← this, ← hr]
    push_cast; rfl
  let b : Fin k → ℤ := fun j ↦ (q₀ j).num * ((Q / (q₀ j).den : ℕ) : ℤ)
  let a : Fin k → ℤ := fun j ↦ (q₁ j).num * ((Q / (q₁ j).den : ℕ) : ℤ)
  have hxb_eq : ∀ j : Fin k, x j = (b j : ℝ) / (Q : ℝ) + (a j : ℝ) * θ := by
    intro j
    have hmem : (q₀ j).den * (q₁ j).den ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hd₀ : (q₀ j).den ∣ Q := dvd_trans (dvd_mul_right _ _) hmem
    have hd₁ : (q₁ j).den ∣ Q := dvd_trans (dvd_mul_left _ _) hmem
    let u₀ : ℕ := Q / (q₀ j).den
    let u₁ : ℕ := Q / (q₁ j).den
    have hQ₀ : ((q₀ j).den : ℝ) * (u₀ : ℝ) = (Q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd₀
    have hQ₁ : ((q₁ j).den : ℝ) * (u₁ : ℝ) = (Q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd₁
    have hden₀ : ((q₀ j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (q₀ j).den_nz
    have hden₁ : ((q₁ j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (q₁ j).den_nz
    have hu₀ : (u₀ : ℝ) ≠ 0 := right_ne_zero_of_mul (hQ₀.trans_ne hQR_pos.ne')
    have hu₁ : (u₁ : ℝ) ≠ 0 := right_ne_zero_of_mul (hQ₁.trans_ne hQR_pos.ne')
    have hbR : (b j : ℝ) / (Q : ℝ) = (q₀ j : ℝ) := by
      change (((q₀ j).num * (u₀ : ℤ) : ℤ) : ℝ) / (Q : ℝ) = (q₀ j : ℝ)
      rw [Rat.cast_def, ← hQ₀]
      push_cast; field_simp [hden₀, hu₀]
    have haR : (a j : ℝ) * θ = (q₁ j : ℝ) * x i₀ := by
      change (((q₁ j).num * (u₁ : ℤ) : ℤ) : ℝ) * (x i₀ / (Q : ℝ)) = (q₁ j : ℝ) * x i₀
      rw [Rat.cast_def, ← hQ₁]
      push_cast; field_simp [hden₁, hu₁]
    rw [hbR, haR, ← hq_eq j]
  have ha_sum_R : ∑ j : Fin k, (a j : ℝ) = 0 := by
    have hsum_x : (∑ j : Fin k, (b j : ℝ)) / (Q : ℝ) + (∑ j : Fin k, (a j : ℝ)) * θ = 1 := by
      have h1 : ∑ j : Fin k, x j =
          ∑ j : Fin k, ((b j : ℝ) / (Q : ℝ) + (a j : ℝ) * θ) :=
        Finset.sum_congr rfl fun j _ ↦ hxb_eq j
      rw [hx_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul] at h1
      exact h1.symm
    by_contra hne
    let q : ℚ := ((Q : ℚ) - ∑ j : Fin k, (b j : ℚ)) / ((Q : ℚ) * ∑ j : Fin k, (a j : ℚ))
    have hθ_rat : (q : ℝ) = θ := by
      have hsum_mul : (∑ j : Fin k, (b j : ℝ)) + (Q : ℝ) * ((∑ j : Fin k, (a j : ℝ)) * θ) =
          (Q : ℝ) := by
        field_simp [hQR_pos.ne'] at hsum_x
        linarith
      dsimp [q]
      push_cast
      field_simp [hQR_pos.ne', hne]
      linarith
    exact hθ_irr ⟨q, hθ_rat⟩
  have ha_ne_zero : ∀ j : Fin k, a j ≠ 0 := by
    intro j hj0
    have hji₀ : j ≠ i₀ := by
      rintro rfl
      have h0 : x j = (b j : ℝ) / (Q : ℝ) := by
        rw [hxb_eq j, hj0, Int.cast_zero, zero_mul, add_zero]
      let q : ℚ := (b j : ℚ) / (Q : ℚ)
      exact hx_irr0 ⟨q, by dsimp [q]; push_cast; exact h0.symm⟩
    have hxj : x j = (b j : ℝ) / (Q : ℝ) := by
      rw [hxb_eq j, hj0, Int.cast_zero, zero_mul, add_zero]
    let z₁ : ℤ := inhomogSeq (α j) (β j) 1
    have hz₁_pos : 1 ≤ z₁ := by
      dsimp [z₁]
      rw [inhomogSeq_def]
      exact Int.le_floor.2 (by push_cast; linarith [hα1 j, hP.beta_nonneg j])
    obtain ⟨N₀, hN₀⟩ := Int.eq_ofNat_of_zero_le (a := z₁) (by omega)
    have hN₀_pos : 1 ≤ N₀ := by omega
    have hN₀_mem : (N₀ : ℤ) ∈ Set.range (inhomogSeq (α j) (β j)) := ⟨1, hN₀⟩
    have hf_j0 : Int.fract (γ j - (N₀ : ℝ) * x j) < x j := (hmem_iff j hN₀_pos).1 hN₀_mem
    have hQx_irr : Irrational ((Q : ℝ) * x i₀) := by
      rintro ⟨r, hr⟩
      let q : ℚ := r / (Q : ℚ)
      exact hx_irr0 ⟨q, by dsimp [q]; push_cast; field_simp [hQR_pos.ne']; linarith⟩
    obtain ⟨M, hM1, zM, hzM⟩ := kronecker_nat_approx_one hQx_irr
      ((γ i₀ - (N₀ : ℝ) * x i₀) - x i₀ / 2) (by linarith [hx_pos i₀] : 0 < x i₀ / 4) 1
    let N : ℕ := Q * M + N₀
    have hN_pos : 1 ≤ N := by dsimp [N]; omega
    have hf_i₀ : Int.fract (γ i₀ - (N : ℝ) * x i₀) < x i₀ := by
      have heq : γ i₀ - (N : ℝ) * x i₀ =
          (γ i₀ - (N₀ : ℝ) * x i₀) - (M : ℝ) * ((Q : ℝ) * x i₀) := by
        dsimp [N]; push_cast; ring
      rw [heq]
      exact fract_lt_of_approx_half (hx_pos i₀) (hx_lt_one i₀) hzM
    have hf_j : Int.fract (γ j - (N : ℝ) * x j) < x j := by
      have hshift : γ j - (N : ℝ) * x j =
          (γ j - (N₀ : ℝ) * x j) + ((-((M : ℤ) * b j) : ℤ) : ℝ) := by
        dsimp [N]; rw [hxj]; push_cast; field_simp [hQR_pos.ne']; ring
      rw [hshift, Int.fract_add_intCast]
      exact hf_j0
    exact Set.disjoint_left.1 (hP.pairwise_disjoint hji₀)
      ((hmem_iff j hN_pos).2 hf_j) ((hmem_iff i₀ hN_pos).2 hf_i₀)
  -- Step 4a & 4b: point-by-point jump cancellation on `[0, 1)` for every `m : ℕ`
  let w : ℕ → Fin k → ℝ := fun m j ↦ γ j - ((m : ℝ) * (b j : ℝ)) / (Q : ℝ)
  let u : ℕ → Fin k → ℝ → ℝ := fun m j t ↦ w m j - (a j : ℝ) * t
  let s : Fin k → ℤ := fun j ↦ intSgn (a j)
  have hsum_fract_u : ∀ (m : ℕ) (t : ℝ), (∀ j : Fin k, Int.fract (u m j t) ≠ 0) →
      ∑ j : Fin k, Int.fract (u m j t) = ∑ j : Fin k, γ j := by
    intro m t hne
    let ρ : Fin k → ℝ := fun j ↦
      min (Int.fract (u m j t)) (1 - Int.fract (u m j t)) / (2 * |(a j : ℝ)|)
    have hρ_pos : ∀ j : Fin k, 0 < ρ j := fun j ↦ by
      have hf0 : 0 < Int.fract (u m j t) :=
        lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (hne j))
      have hf1 : 0 < 1 - Int.fract (u m j t) := sub_pos.2 (Int.fract_lt_one _)
      have haR : 0 < |(a j : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (ha_ne_zero j))
      exact div_pos (lt_min hf0 hf1) (by positivity)
    let η : ℝ := Finset.inf' Finset.univ hne_univ ρ
    have hη_pos : 0 < η := (Finset.lt_inf'_iff _).2 fun j _ ↦ hρ_pos j
    let B₀ : ℕ := (∑ j : Fin k, ⌈β j⌉₊) + 1
    obtain ⟨M, hBM, z, hz⟩ := kronecker_nat_approx_one hx_irr0 (t - (m : ℝ) * θ) hη_pos B₀
    let N : ℕ := Q * M + m
    let ε_M : ℝ := (M : ℝ) * x i₀ - (t - (m : ℝ) * θ) - (z : ℝ)
    have hβ_le_N : ∀ j : Fin k, β j ≤ (N : ℝ) := by
      intro j
      have h1 : β j ≤ (⌈β j⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈β j⌉₊ ≤ ∑ l : Fin k, ⌈β l⌉₊ :=
        Finset.single_le_sum (f := fun l : Fin k ↦ ⌈β l⌉₊)
          (fun l _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have h3 : B₀ ≤ N := by
        dsimp [N]
        calc B₀ = 1 * B₀ + 0 := by ring
          _ ≤ Q * M + m := Nat.add_le_add (Nat.mul_le_mul hQ_pos hBM) (Nat.zero_le m)
      have h2R : (⌈β j⌉₊ : ℝ) ≤ (N : ℝ) := by
        have : ⌈β j⌉₊ ≤ N := by dsimp [B₀] at h3; omega
        exact_mod_cast this
      linarith
    have hsum_N : ∑ j : Fin k, Int.fract (γ j - (N : ℝ) * x j) = ∑ j : Fin k, γ j := by
      have h := sum_fract_sub_div_eq_of_partitionsNat hk2 hpos hP (M := (N : ℤ))
        (Nat.cast_nonneg N) (by simpa using hβ_le_N)
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
      congr 1
      dsimp [γ, x]
      push_cast
      simp only [div_eq_mul_inv]
      ring
    have hterm_eq : ∀ j : Fin k,
        Int.fract (γ j - (N : ℝ) * x j) = Int.fract (u m j t) - (a j : ℝ) * ε_M := by
      intro j
      have hQθ : (Q : ℝ) * θ = x i₀ := by dsimp [θ]; field_simp [hQR_pos.ne']
      have hshift : γ j - (N : ℝ) * x j =
          (u m j t - (a j : ℝ) * ε_M) + ((-((M : ℤ) * b j + a j * z) : ℤ) : ℝ) := by
        dsimp [N, u, w, ε_M]
        rw [hxb_eq j, ← hQθ]
        push_cast; field_simp [hQR_pos.ne']; ring
      have habs_e : |(a j : ℝ) * ε_M| <
          min (Int.fract (u m j t)) (1 - Int.fract (u m j t)) := by
        have haR : 0 < |(a j : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (ha_ne_zero j))
        have hη_le : η ≤ ρ j := Finset.inf'_le _ (Finset.mem_univ j)
        rw [abs_mul]
        calc |(a j : ℝ)| * |ε_M| < |(a j : ℝ)| * η := mul_lt_mul_of_pos_left hz haR
          _ ≤ |(a j : ℝ)| * ρ j := mul_le_mul_of_nonneg_left hη_le haR.le
          _ = min (Int.fract (u m j t)) (1 - Int.fract (u m j t)) / 2 := by
            dsimp [ρ]; field_simp [haR.ne']
          _ < min (Int.fract (u m j t)) (1 - Int.fract (u m j t)) :=
            half_lt_self (lt_min (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (hne j)))
              (sub_pos.2 (Int.fract_lt_one _)))
      rw [hshift, Int.fract_add_intCast, (fract_sub_eq_of_abs_lt (hne j) habs_e).2]
    rw [← hsum_N]
    calc ∑ j : Fin k, Int.fract (u m j t)
        = (∑ j : Fin k, Int.fract (u m j t)) - (∑ j : Fin k, (a j : ℝ)) * ε_M := by
          rw [ha_sum_R, zero_mul, sub_zero]
      _ = ∑ j : Fin k, (Int.fract (u m j t) - (a j : ℝ) * ε_M) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ j : Fin k, Int.fract (γ j - (N : ℝ) * x j) :=
          Finset.sum_congr rfl fun j _ ↦ (hterm_eq j).symm
  have hsum_jump : ∀ (m : ℕ) (t₀ : ℝ),
      ∑ j : Fin k, (if Int.fract (u m j t₀) = 0 then (s j : ℝ) else 0) = 0 := by
    intro m t₀
    let bound : Fin k → ℝ := fun j ↦
      (if Int.fract (u m j t₀) = 0 then (1 : ℝ) / 2
        else min (Int.fract (u m j t₀)) (1 - Int.fract (u m j t₀)) / 2) / |(a j : ℝ)|
    have hbound_pos : ∀ j : Fin k, 0 < bound j := fun j ↦ by
      have haR : 0 < |(a j : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (ha_ne_zero j))
      dsimp [bound]
      split_ifs with h0
      · positivity
      · have hf0 : 0 < Int.fract (u m j t₀) :=
          lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
        have hf1 : 0 < 1 - Int.fract (u m j t₀) := sub_pos.2 (Int.fract_lt_one _)
        exact div_pos (half_pos (lt_min hf0 hf1)) haR
    let δ : ℝ := Finset.inf' Finset.univ hne_univ bound
    have hδ0 : 0 < δ := (Finset.lt_inf'_iff _).2 fun j _ ↦ hbound_pos j
    have hstep : ∀ j : Fin k,
        Int.fract (u m j (t₀ + δ / 2)) ≠ 0 ∧
          Int.fract (u m j (t₀ - δ / 2)) ≠ 0 ∧
          Int.fract (u m j (t₀ + δ / 2)) - Int.fract (u m j (t₀ - δ / 2)) =
            (if Int.fract (u m j t₀) = 0 then (s j : ℝ) else 0) - (a j : ℝ) * δ := by
      intro j
      have haR : 0 < |(a j : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (ha_ne_zero j))
      have hle : δ ≤ bound j := Finset.inf'_le _ (Finset.mem_univ j)
      have hmul_le : |(a j : ℝ)| * δ ≤
          if Int.fract (u m j t₀) = 0 then 1 / 2
          else min (Int.fract (u m j t₀)) (1 - Int.fract (u m j t₀)) / 2 := by
        have := mul_le_mul_of_nonneg_left hle haR.le
        dsimp [bound] at this
        rwa [mul_div_cancel₀ _ haR.ne'] at this
      have hp_eq : u m j (t₀ + δ / 2) = u m j t₀ - (a j : ℝ) * (δ / 2) := by dsimp [u]; ring
      have hm_eq : u m j (t₀ - δ / 2) = u m j t₀ + (a j : ℝ) * (δ / 2) := by dsimp [u]; ring
      have hs_ite : (s j : ℝ) = if 0 < a j then (1 : ℝ) else -1 := by
        dsimp [s, intSgn]; split_ifs <;> norm_num
      rw [hp_eq, hm_eq, hs_ite]
      exact fract_jump_step (ha_ne_zero j) hδ0 hmul_le
    have hsum_p := hsum_fract_u m (t₀ + δ / 2) fun j ↦ (hstep j).1
    have hsum_m := hsum_fract_u m (t₀ - δ / 2) fun j ↦ (hstep j).2.1
    have hdiff_zero : ∑ j : Fin k,
        (Int.fract (u m j (t₀ + δ / 2)) - Int.fract (u m j (t₀ - δ / 2))) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_p, hsum_m, sub_self]
    have hdiff_eval : ∑ j : Fin k,
        (Int.fract (u m j (t₀ + δ / 2)) - Int.fract (u m j (t₀ - δ / 2))) =
        ∑ j : Fin k, (if Int.fract (u m j t₀) = 0 then (s j : ℝ) else 0) := by
      calc ∑ j : Fin k, (Int.fract (u m j (t₀ + δ / 2)) - Int.fract (u m j (t₀ - δ / 2)))
          = ∑ j : Fin k,
              ((if Int.fract (u m j t₀) = 0 then (s j : ℝ) else 0) - (a j : ℝ) * δ) :=
            Finset.sum_congr rfl fun j _ ↦ (hstep j).2.2
        _ = (∑ j : Fin k, (if Int.fract (u m j t₀) = 0 then (s j : ℝ) else 0)) -
              (∑ j : Fin k, (a j : ℝ)) * δ := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = ∑ j : Fin k, (if Int.fract (u m j t₀) = 0 then (s j : ℝ) else 0) := by
            rw [ha_sum_R, zero_mul, sub_zero]
    exact hdiff_eval.symm.trans hdiff_zero
  -- Step 4c & 4d: finite root-of-unity sum at `B_min = min_j |a j|` and orthogonality mod `Q`
  let A : Fin k → ℕ := fun j ↦ (a j).natAbs
  let B_min : ℕ := Finset.inf' Finset.univ hne_univ A
  obtain ⟨j₀, -, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hne_univ A
  have hB_pos : 1 ≤ B_min := by
    dsimp [B_min]; rw [hj₀_eq]; exact Int.natAbs_pos.2 (ha_ne_zero j₀)
  have hBR_ne : (B_min : ℝ) ≠ 0 := by exact_mod_cast (by omega : B_min ≠ 0)
  have hBC_ne : (B_min : ℂ) ≠ 0 := by exact_mod_cast (by omega : B_min ≠ 0)
  let M_min : Finset (Fin k) := Finset.univ.filter fun j ↦ A j = B_min
  let c : Fin k → ℂ := fun j ↦ (s j : ℂ) * charExp ((s j : ℝ) * γ j)
  have hm_rel : ∀ m : ℕ,
      ∑ j ∈ M_min, c j * charExp (-(((s j * b j : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))) = 0 := by
    intro m
    let S_j : Fin k → Finset ℝ := fun j ↦
      (Finset.univ : Finset (Fin (A j))).image (jumpPoint (w m j) (a j))
    let S : Finset ℝ := Finset.univ.biUnion S_j
    have hS_Ico : ∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) 1 := by
      intro t ht
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ht
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hj
      exact jumpPoint_mem_Ico (w m j) (ha_ne_zero j) r
    have hzero_S : ∑ t ∈ S, charExp ((B_min : ℝ) * t) *
        (∑ j : Fin k, (if t ∈ S_j j then (s j : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hmem_eq : ∀ j : Fin k,
          (if t ∈ S_j j then (s j : ℂ) else 0) =
            (((if Int.fract (u m j t) = 0 then (s j : ℝ) else 0) : ℝ) : ℂ) := by
        intro j
        have hiff := fract_sub_mul_eq_zero_iff_mem_image_jumpPoint (w m j) (ha_ne_zero j)
          (hS_Ico t ht)
        change (if t ∈ S_j j then (s j : ℂ) else 0) = _
        by_cases hfr : Int.fract (u m j t) = 0
        · have ht_mem : t ∈ S_j j := hiff.1 hfr
          simp [hfr, ht_mem]
        · have ht_nmem : t ∉ S_j j := fun hm_in ↦ hfr (hiff.2 hm_in)
          simp [hfr, ht_nmem]
      simp_rw [hmem_eq, ← Complex.ofReal_sum, hsum_jump m t, Complex.ofReal_zero, mul_zero]
    have hswap : ∑ t ∈ S, charExp ((B_min : ℝ) * t) *
          (∑ j : Fin k, (if t ∈ S_j j then (s j : ℂ) else 0)) =
        ∑ j : Fin k, (s j : ℂ) *
          ∑ r : Fin (A j), charExp ((B_min : ℝ) * jumpPoint (w m j) (a j) r) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : S_j j ⊆ S := Finset.subset_biUnion_of_mem S_j (Finset.mem_univ j)
      have hfilter : (∑ t ∈ S, if t ∈ S_j j then charExp ((B_min : ℝ) * t) * (s j : ℂ) else 0) =
          ∑ t ∈ S_j j, charExp ((B_min : ℝ) * t) * (s j : ℂ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
      rw [hfilter,
        Finset.sum_image fun r₁ _ r₂ _ h ↦ jumpPoint_injective (w m j) (ha_ne_zero j) h]
      simp_rw [mul_comm _ (s j : ℂ), ← Finset.mul_sum]
      rfl
    rw [hswap] at hzero_S
    have hinner : ∀ j : Fin k,
        (s j : ℂ) * ∑ r : Fin (A j), charExp ((B_min : ℝ) * jumpPoint (w m j) (a j) r) =
          if A j = B_min then
            (B_min : ℂ) * (c j * charExp (-(((s j * b j : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))))
          else 0 := by
      intro j
      have hAj_le : B_min ≤ A j := Finset.inf'_le A (Finset.mem_univ j)
      rcases eq_or_lt_of_le hAj_le with hEq | hLt
      · simp only [hEq.symm, ↓reduceIte]
        have hterm : ∀ r : Fin (A j),
            charExp ((B_min : ℝ) * jumpPoint (w m j) (a j) r) =
              charExp ((s j : ℝ) * γ j) *
                charExp (-(((s j * b j : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))) := by
          intro r
          have h1 : (B_min : ℝ) * jumpPoint (w m j) (a j) r =
              (s j : ℝ) * w m j + ((((r : ℕ) : ℤ) - ⌊(s j : ℝ) * w m j⌋ : ℤ) : ℝ) := by
            have hEqR : (B_min : ℝ) = (A j : ℝ) := by exact_mod_cast hEq
            have hAjR_ne : (A j : ℝ) ≠ 0 := hEqR ▸ hBR_ne
            dsimp [jumpPoint]
            change (B_min : ℝ) * ((Int.fract ((s j : ℝ) * w m j) + (r : ℝ)) / (A j : ℝ)) = _
            rw [hEqR, mul_div_cancel₀ _ hAjR_ne, Int.fract]
            push_cast; ring
          have h2 : (s j : ℝ) * w m j =
              (s j : ℝ) * γ j + (-(((s j * b j : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))) := by
            dsimp [w]; push_cast; ring
          rw [h1, charExp_add_intCast, h2, charExp_add]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hEq]
        dsimp [c]
        simp only [nsmul_eq_mul]
        ring
      · have hne_min : A j ≠ B_min := hLt.ne'
        simp only [hne_min, ↓reduceIte]
        have hAj_pos : 1 ≤ A j := Int.natAbs_pos.2 (ha_ne_zero j)
        have hAjR_ne : (A j : ℝ) ≠ 0 := by exact_mod_cast (by omega : A j ≠ 0)
        let φj : ℝ := Int.fract ((s j : ℝ) * w m j)
        have hsplit : ∀ r : Fin (A j),
            charExp ((B_min : ℝ) * jumpPoint (w m j) (a j) r) =
              charExp ((B_min : ℝ) * φj / (A j : ℝ)) *
                charExp ((r : ℝ) * (((B_min : ℤ) : ℝ) / (A j : ℝ))) := by
          intro r
          have : (B_min : ℝ) * jumpPoint (w m j) (a j) r =
              (B_min : ℝ) * φj / (A j : ℝ) + (r : ℝ) * (((B_min : ℤ) : ℝ) / (A j : ℝ)) := by
            dsimp [jumpPoint, φj, s, A]
            push_cast; ring
          rw [this, charExp_add]
        simp_rw [hsplit, ← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range
            (fun r : ℕ ↦ charExp ((r : ℝ) * (((B_min : ℤ) : ℝ) / (A j : ℝ)))) (A j)]
        have hndvd : ¬ ((A j : ℤ) ∣ (B_min : ℤ)) := by
          rintro ⟨d, hd⟩
          have hd_pos : 1 ≤ d := by
            have : (0 : ℤ) < (A j : ℤ) * d := by omega
            have hAjZ : (0 : ℤ) < (A j : ℤ) := by omega
            nlinarith
          have : (A j : ℤ) ≤ (A j : ℤ) * d := by nlinarith
          omega
        rw [sum_charExp_div_eq_zero hAj_pos hndvd, mul_zero, mul_zero]
    simp_rw [hinner] at hzero_S
    rw [← Finset.sum_filter] at hzero_S
    change ∑ j ∈ M_min,
        (B_min : ℂ) * (c j * charExp (-(((s j * b j : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ)))) =
      0 at hzero_S
    rw [← Finset.mul_sum] at hzero_S
    exact (mul_eq_zero.1 hzero_S).resolve_left hBC_ne
  -- Step 4e: isolate `j₀ ∈ M_min` by discrete Fourier orthogonality modulo `Q`
  have hj₀_mem : j₀ ∈ M_min := Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀_eq.symm⟩
  have hortho : ∑ m ∈ Finset.range Q,
      charExp (((s j₀ * b j₀ : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ)) *
        (∑ j ∈ M_min, c j * charExp (-(((s j * b j : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ)))) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [hm_rel m, mul_zero]
  simp_rw [Finset.mul_sum] at hortho
  rw [Finset.sum_comm] at hortho
  have hm_sum : ∀ j ∈ M_min,
      (∑ m ∈ Finset.range Q,
        charExp (((s j₀ * b j₀ : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ)) *
          (c j * charExp (-(((s j * b j : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))))) =
        if j = j₀ then (Q : ℂ) * c j₀ else 0 := by
    intro j hj_mem
    have hrew : ∀ m : ℕ,
        charExp (((s j₀ * b j₀ : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ)) *
            (c j * charExp (-(((s j * b j : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ)))) =
          c j * charExp ((m : ℝ) * (((s j₀ * b j₀ - s j * b j : ℤ) : ℝ) / (Q : ℝ))) := by
      intro m
      rw [mul_left_comm _ (c j), ← charExp_add]
      congr 2
      push_cast; ring
    simp_rw [hrew, ← Finset.mul_sum]
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      simp [charExp]
      ring
    · simp only [hjj₀, ↓reduceIte]
      have hndvd : ¬ ((Q : ℤ) ∣ (s j₀ * b j₀ - s j * b j)) := by
        rintro ⟨d, hd⟩
        have hAj : A j = B_min := (Finset.mem_filter.1 hj_mem).2
        have hAj₀ : A j₀ = B_min := hj₀_eq.symm
        have haj_eq : a j = s j * (B_min : ℤ) := by
          have := intSgn_mul_natAbs (a j)
          simpa [s, A, hAj] using this.symm
        have haj₀_eq : a j₀ = s j₀ * (B_min : ℤ) := by
          have := intSgn_mul_natAbs (a j₀)
          simpa [s, A, hAj₀] using this.symm
        have hsj₀_sq : s j₀ * s j₀ = 1 := intSgn_sq (a j₀)
        by_cases hs_eq : s j = s j₀
        · have ha_eq : a j = a j₀ := by rw [haj_eq, haj₀_eq, hs_eq]
          have hb_diff : b j₀ - b j = (Q : ℤ) * (s j₀ * d) := by
            calc b j₀ - b j = (s j₀ * s j₀) * (b j₀ - b j) := by rw [hsj₀_sq, one_mul]
              _ = s j₀ * (s j₀ * b j₀ - s j * b j) := by rw [hs_eq]; ring
              _ = s j₀ * ((Q : ℤ) * d) := by rw [hd]
              _ = (Q : ℤ) * (s j₀ * d) := by ring
          have hx_diff : x j₀ - x j = ((s j₀ * d : ℤ) : ℝ) := by
            rw [hxb_eq j₀, hxb_eq j, ha_eq]
            have hbR : (b j₀ : ℝ) - (b j : ℝ) = (Q : ℝ) * ((s j₀ * d : ℤ) : ℝ) := by
              exact_mod_cast hb_diff
            field_simp [hQR_pos.ne']
            linarith
          have hlo : (-1 : ℝ) < ((s j₀ * d : ℤ) : ℝ) := by
            linarith [hx_pos j₀, hx_lt_one j, hx_diff]
          have hhi : ((s j₀ * d : ℤ) : ℝ) < 1 := by
            linarith [hx_lt_one j₀, hx_pos j, hx_diff]
          have hloZ : (-1 : ℤ) < s j₀ * d := by exact_mod_cast hlo
          have hhiZ : s j₀ * d < 1 := by exact_mod_cast hhi
          have hzeroZ : s j₀ * d = 0 := by omega
          have hxeq : x j₀ = x j := by rw [hzeroZ, Int.cast_zero] at hx_diff; linarith
          exact hjj₀ (hx_inj hxeq).symm
        · have hs_neg : s j = -s j₀ := by
            dsimp [s, intSgn] at hs_eq ⊢
            split_ifs at hs_eq ⊢ <;> omega
          have ha_add : (a j₀ : ℝ) + (a j : ℝ) = 0 := by
            have : a j₀ + a j = 0 := by rw [haj₀_eq, haj_eq, hs_neg]; ring
            exact_mod_cast this
          have hb_sum : b j₀ + b j = (Q : ℤ) * (s j₀ * d) := by
            calc b j₀ + b j = (s j₀ * s j₀) * (b j₀ + b j) := by rw [hsj₀_sq, one_mul]
              _ = s j₀ * (s j₀ * b j₀ - s j * b j) := by rw [hs_neg]; ring
              _ = s j₀ * ((Q : ℤ) * d) := by rw [hd]
              _ = (Q : ℤ) * (s j₀ * d) := by ring
          have hx_sum2 : x j₀ + x j = ((s j₀ * d : ℤ) : ℝ) := by
            rw [hxb_eq j₀, hxb_eq j]
            have hbR : (b j₀ : ℝ) + (b j : ℝ) = (Q : ℝ) * ((s j₀ * d : ℤ) : ℝ) := by
              exact_mod_cast hb_sum
            have hθ0 : (a j₀ : ℝ) * θ + (a j : ℝ) * θ = 0 := by
              rw [← add_mul, ha_add, zero_mul]
            have hb_div : (b j₀ : ℝ) / (Q : ℝ) + (b j : ℝ) / (Q : ℝ) =
                ((s j₀ * d : ℤ) : ℝ) := by
              rw [← add_div, hbR, mul_div_cancel_left₀ _ hQR_pos.ne']
            linarith
          have hlo : (0 : ℝ) < ((s j₀ * d : ℤ) : ℝ) := by
            linarith [hx_pos j₀, hx_pos j, hx_sum2]
          have hhi : ((s j₀ * d : ℤ) : ℝ) < 1 := by
            linarith [hx_add_lt_one (Ne.symm hjj₀), hx_sum2]
          have hloZ : (0 : ℤ) < s j₀ * d := by exact_mod_cast hlo
          have hhiZ : s j₀ * d < 1 := by exact_mod_cast hhi
          omega
      rw [sum_charExp_div_eq_zero hQ_pos hndvd, mul_zero]
  rw [Finset.sum_congr rfl hm_sum, Finset.sum_ite_eq' M_min j₀,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj₀_mem))] at hortho
  have hQC_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hsC_ne : (s j₀ : ℂ) ≠ 0 := Int.cast_ne_zero.2 (intSgn_ne_zero (a j₀))
  have hc_ne : c j₀ ≠ 0 := mul_ne_zero hsC_ne (Complex.exp_ne_zero _)
  exact mul_ne_zero hQC_ne hc_ne hortho

/-- **Graham's rationality theorem**: in any partition of $\mathbb{N}$ into $k \ge 3$
inhomogeneous Beatty sequences with pairwise distinct positive slopes $\alpha_i > 0$, every slope
$\alpha_i$ is rational. -/
theorem exists_rat_of_partitionsNat {k : ℕ} (hk : 3 ≤ k) {α β : Fin k → ℝ}
    (hinj : Function.Injective α) (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) :
    ∀ i : Fin k, ∃ q : ℚ, (q : ℝ) = α i := by
  intro i
  by_contra hno
  exact not_irrational_of_partitionsNat hk hinj hpos hP i (by simpa [Irrational] using hno)

/-- Specialization of `not_irrational_of_partitionsNat` to strictly increasing positive slopes
$0 < \alpha_0 < \dots < \alpha_{k - 1}$ for $k \ge 3$. -/
theorem not_irrational_of_strictMono_partitionsNat {k : ℕ} (hk : 3 ≤ k) {α β : Fin k → ℝ}
    (hmono : StrictMono α) (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) :
    ¬ Irrational (α i) :=
  not_irrational_of_partitionsNat hk hmono.injective hpos hP i

/-- **Graham's rationality theorem for strictly increasing slopes**: if $(\alpha, \beta)$
partitions $\mathbb{N}$ into $k \ge 3$ inhomogeneous Beatty sequences with
$0 < \alpha_0 < \dots < \alpha_{k - 1}$, then every slope $\alpha_i$ is rational. -/
theorem exists_rat_of_strictMono_partitionsNat {k : ℕ} (hk : 3 ≤ k) {α β : Fin k → ℝ}
    (hmono : StrictMono α) (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) :
    ∀ i : Fin k, ∃ q : ℚ, (q : ℝ) = α i :=
  exists_rat_of_partitionsNat hk hmono.injective hpos hP

end GrahamRationality

section SharpnessThree

private lemma inhomogSeq_mul_add_sub_one_eq_natSeq {r : ℝ} (hr : 1 ≤ r) (c d n : ℕ) :
    inhomogSeq ((c : ℝ) * r) ((d : ℝ) * r - 1) n = (natSeq r (c * n + d) : ℤ) - 1 := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hprod0 : 0 ≤ ((c * n + d : ℕ) : ℝ) * r := by positivity
  have hcast : (c : ℝ) * r * (n : ℝ) + ((d : ℝ) * r - 1) =
      ((c * n + d : ℕ) : ℝ) * r + ((-1 : ℤ) : ℝ) := by push_cast; ring
  rw [inhomogSeq_def, hcast, Int.floor_add_intCast, natSeq_def, Int.natCast_floor_eq_floor hprod0]
  push_cast; ring

/-- **Sharpness of distinct slopes at $k = 3$**: the triple of positive irrational slopes
$\alpha = (\varphi, 2\varphi^2, 2\varphi^2)$ with intercepts
$\beta = (\varphi - 1, \varphi^2 - 1, 2\varphi^2 - 1)$ partitions $\mathbb{N}$ while failing
`Function.Injective α`, showing that pairwise distinctness of slopes cannot be omitted in Graham's
rationality theorem at $k = 3$. -/
theorem exists_irrational_partitionsNat_three_noninjective :
    ∃ α β : Fin 3 → ℝ,
      ¬ Function.Injective α ∧ (∀ i, 0 < α i) ∧ PartitionsNat α β ∧ ∀ i, Irrational (α i) := by
  let φ : ℝ := Real.goldenRatio
  let α : Fin 3 → ℝ := ![φ, 2 * φ ^ 2, 2 * φ ^ 2]
  let β : Fin 3 → ℝ := ![φ - 1, φ ^ 2 - 1, 2 * φ ^ 2 - 1]
  have hα0 : fraenkelAlpha 1 = φ := fraenkelAlpha_one
  have hα1 : fraenkelBeta 1 = φ ^ 2 := fraenkelBeta_one
  have hφ_gt : 1 < φ := hα0 ▸ one_lt_fraenkelAlpha 1
  have hφ2_gt : 1 < φ ^ 2 := hα1 ▸ one_lt_fraenkelBeta 1
  have hrs : φ.HolderConjugate (φ ^ 2) := by simpa [hα0, hα1] using holderConjugate_fraenkel 1
  have hirr0 : Irrational φ := hα0 ▸ irrational_fraenkelAlpha le_rfl
  have hirr1 : Irrational (φ ^ 2) := hα1 ▸ irrational_fraenkelBeta le_rfl
  have hirr2 : Irrational (2 * φ ^ 2) := by
    simpa [mul_comm] using hirr1.mul_ratCast (q := 2) (by norm_num)
  have hseq0 : ∀ n, inhomogSeq (α 0) (β 0) n = (natSeq φ (n + 1) : ℤ) - 1 := fun n ↦ by
    simpa [α, β] using inhomogSeq_mul_add_sub_one_eq_natSeq hφ_gt.le 1 1 n
  have hseq1 : ∀ n, inhomogSeq (α 1) (β 1) n = (natSeq (φ ^ 2) (2 * n + 1) : ℤ) - 1 := fun n ↦ by
    simpa [α, β] using inhomogSeq_mul_add_sub_one_eq_natSeq hφ2_gt.le 2 1 n
  have hseq2 : ∀ n, inhomogSeq (α 2) (β 2) n = (natSeq (φ ^ 2) (2 * n + 2) : ℤ) - 1 := fun n ↦ by
    simpa [α, β] using inhomogSeq_mul_add_sub_one_eq_natSeq hφ2_gt.le 2 2 n
  refine ⟨α, β, ?_, ?_, ?_, ?_⟩
  · intro hinj
    have h12 : α 1 = α 2 := rfl
    exact absurd (hinj h12) (by decide)
  · intro i
    fin_cases i <;> dsimp [α] <;> linarith
  · refine partitionsNat_of_existsUnique ?_ ?_
    · intro i n
      fin_cases i
      · change 0 ≤ inhomogSeq (α 0) (β 0) n
        rw [hseq0 n]
        have := natSeq_pos hφ_gt.le (Nat.add_one_pos n); omega
      · change 0 ≤ inhomogSeq (α 1) (β 1) n
        rw [hseq1 n]
        have := natSeq_pos hφ2_gt.le (by omega : 0 < 2 * n + 1); omega
      · change 0 ≤ inhomogSeq (α 2) (β 2) n
        rw [hseq2 n]
        have := natSeq_pos hφ2_gt.le (by omega : 0 < 2 * n + 2); omega
    · intro m
      obtain ⟨idx, ⟨hidx_pos, hor⟩, huniq⟩ :=
        existsUnique_natSeq_pos hrs hirr0 (Nat.succ_pos m)
      rcases hor with h0 | h1
      · refine ⟨(0, idx - 1), ?_, ?_⟩
        · dsimp only
          rw [hseq0 (idx - 1), Nat.sub_add_cancel hidx_pos, h0]; omega
        · rintro ⟨i', n'⟩ hi'
          fin_cases i'
          · change inhomogSeq (α 0) (β 0) n' = (m : ℤ) at hi'
            rw [hseq0 n'] at hi'
            have hnat : natSeq φ (n' + 1) = m + 1 := by omega
            have hidx_eq : n' + 1 = idx := huniq (n' + 1) ⟨Nat.add_one_pos n', Or.inl hnat⟩
            exact Prod.ext rfl (by omega)
          · change inhomogSeq (α 1) (β 1) n' = (m : ℤ) at hi'
            rw [hseq1 n'] at hi'
            have hnat : natSeq (φ ^ 2) (2 * n' + 1) = m + 1 := by omega
            exact False.elim (Set.disjoint_left.1 (disjoint_natSeq_pos hrs hirr0)
              ⟨idx, hidx_pos, h0⟩ ⟨2 * n' + 1, (by omega : 0 < 2 * n' + 1), hnat⟩)
          · change inhomogSeq (α 2) (β 2) n' = (m : ℤ) at hi'
            rw [hseq2 n'] at hi'
            have hnat : natSeq (φ ^ 2) (2 * n' + 2) = m + 1 := by omega
            exact False.elim (Set.disjoint_left.1 (disjoint_natSeq_pos hrs hirr0)
              ⟨idx, hidx_pos, h0⟩ ⟨2 * n' + 2, (by omega : 0 < 2 * n' + 2), hnat⟩)
      · rcases Nat.even_or_odd' idx with ⟨q, rfl | rfl⟩
        · have hq_pos : 1 ≤ q := by omega
          refine ⟨(2, q - 1), ?_, ?_⟩
          · dsimp only
            rw [hseq2 (q - 1), show 2 * (q - 1) + 2 = 2 * q by omega, h1]; omega
          · rintro ⟨i', n'⟩ hi'
            fin_cases i'
            · change inhomogSeq (α 0) (β 0) n' = (m : ℤ) at hi'
              rw [hseq0 n'] at hi'
              have hnat : natSeq φ (n' + 1) = m + 1 := by omega
              exact False.elim (Set.disjoint_left.1 (disjoint_natSeq_pos hrs hirr0)
                ⟨n' + 1, Nat.add_one_pos n', hnat⟩ ⟨2 * q, hidx_pos, h1⟩)
            · change inhomogSeq (α 1) (β 1) n' = (m : ℤ) at hi'
              rw [hseq1 n'] at hi'
              have hnat : natSeq (φ ^ 2) (2 * n' + 1) = m + 1 := by omega
              have hidx_eq : 2 * n' + 1 = 2 * q :=
                huniq (2 * n' + 1) ⟨by omega, Or.inr hnat⟩
              omega
            · change inhomogSeq (α 2) (β 2) n' = (m : ℤ) at hi'
              rw [hseq2 n'] at hi'
              have hnat : natSeq (φ ^ 2) (2 * n' + 2) = m + 1 := by omega
              have hidx_eq : 2 * n' + 2 = 2 * q :=
                huniq (2 * n' + 2) ⟨by omega, Or.inr hnat⟩
              exact Prod.ext rfl (by omega)
        · refine ⟨(1, q), ?_, ?_⟩
          · dsimp only
            rw [hseq1 q, h1]; omega
          · rintro ⟨i', n'⟩ hi'
            fin_cases i'
            · change inhomogSeq (α 0) (β 0) n' = (m : ℤ) at hi'
              rw [hseq0 n'] at hi'
              have hnat : natSeq φ (n' + 1) = m + 1 := by omega
              exact False.elim (Set.disjoint_left.1 (disjoint_natSeq_pos hrs hirr0)
                ⟨n' + 1, Nat.add_one_pos n', hnat⟩ ⟨2 * q + 1, hidx_pos, h1⟩)
            · change inhomogSeq (α 1) (β 1) n' = (m : ℤ) at hi'
              rw [hseq1 n'] at hi'
              have hnat : natSeq (φ ^ 2) (2 * n' + 1) = m + 1 := by omega
              have hidx_eq : 2 * n' + 1 = 2 * q + 1 :=
                huniq (2 * n' + 1) ⟨by omega, Or.inr hnat⟩
              exact Prod.ext rfl (by omega)
            · change inhomogSeq (α 2) (β 2) n' = (m : ℤ) at hi'
              rw [hseq2 n'] at hi'
              have hnat : natSeq (φ ^ 2) (2 * n' + 2) = m + 1 := by omega
              have hidx_eq : 2 * n' + 2 = 2 * q + 1 :=
                huniq (2 * n' + 2) ⟨by omega, Or.inr hnat⟩
              omega
  · intro i
    fin_cases i
    · exact hirr0
    · exact hirr2
    · exact hirr2

end SharpnessThree

end Beatty
