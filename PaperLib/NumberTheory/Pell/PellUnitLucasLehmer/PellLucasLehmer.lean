/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.QuadraticOrder.NormOne
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Fundamental Pell Units, Negative Pell Dichotomy, and the Lucas–Lehmer Test

This module develops four interconnected foundations in elementary and algebraic number theory
under standard Lean axioms:

1. **Dirichlet's Approximation Theorem and Pell Existence**: A self-contained pigeonhole proof
   of Dirichlet's approximation theorem, the bounded-norm estimate for quadratic irrational
   approximants to `√d`, infinite bounded-norm pigeonholing modulo `k`, and the existence of
   nontrivial positive solutions to Pell's equation `x² - d y² = 1` for nonsquare `d > 0`.
2. **Fundamental Pell Solution and Cyclic Group Isomorphism**: Existence and uniqueness of the
   fundamental solution `ε₁` generating all positive solutions by positive powers and all
   solutions up to sign, the exact group isomorphism `Pell.Solution₁ d ≃* ℤˣ × Multiplicative ℤ`,
   and its embedding into `TauCeti.QuadraticOrder.normOneUnits`.
3. **Negative Pell Equation `x² - d y² = -1`**: Modular obstructions modulo `4` and at primes
   `p ≡ 3 (mod 4)` dividing `d`, the fundamental-solution square dichotomy showing solvability is
   equivalent to `ε₁ = z₀²` for a positive norm-`-1` element `z₀ ∈ ℤ√d`, and the complete
   parametrization of positive solutions by odd powers `z₀^(2m + 1)`.
4. **Two-Way Lucas–Lehmer Primality Theorem via `(ℤ/qℤ)[√3]`**: The ring isomorphism
   `QuadraticAlgebra (ZMod q) 3 0 ≃+* LucasLehmer.X q`, norm and unit properties of `2 + √3`,
   closed-form trace formula, multiplicative order `2^p`, the two-way primality criterion for
   odd-prime Mersenne numbers `2^p - 1`, and concrete non-degenerate witnesses.
-/

public section

namespace NumberTheory.PlunneckePellKubilius

open scoped Int

/-! ## Section 1: Dirichlet Approximation, Bounded-Norm Pigeonholing, and Pell Existence -/

/-- **Dirichlet's Approximation Theorem**: for every real number `α` and every positive integer
`N ≥ 1`, there exist integers `p` and `1 ≤ q ≤ N` such that `|q * α - p| < 1 / N`. -/
theorem dirichlet_simultaneous_approx (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - p| < 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((k : ℕ) * α)), by
      rw [Nat.floor_lt (mul_nonneg hN_pos.le (Int.fract_nonneg _))]
      calc
        (N : ℝ) * Int.fract ((k : ℕ) * α) < (N : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_pos
        _ = (N : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
    simp
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  suffices hstep :
      ∀ a b : Fin (N + 1), a.1 < b.1 → bucket a = bucket b →
        ∃ p : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - p| < 1 / (N : ℝ) by
    rcases hlt_or with h | h
    · exact hstep i j h hbij
    · exact hstep j i h hbij.symm
  intro a b hab hEq
  have hfl :
      Nat.floor ((N : ℝ) * Int.fract ((a : ℕ) * α)) =
        Nat.floor ((N : ℝ) * Int.fract ((b : ℕ) * α)) :=
    congrArg Fin.val hEq
  set m : ℕ := Nat.floor ((N : ℝ) * Int.fract ((a : ℕ) * α))
  have ha_ge : (m : ℝ) ≤ (N : ℝ) * Int.fract ((a : ℕ) * α) :=
    Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
  have ha_lt : (N : ℝ) * Int.fract ((a : ℕ) * α) < (m : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb_ge : (m : ℝ) ≤ (N : ℝ) * Int.fract ((b : ℕ) * α) := by
    rw [hfl]
    exact Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
  have hb_lt : (N : ℝ) * Int.fract ((b : ℕ) * α) < (m : ℝ) + 1 := by
    rw [hfl]
    exact Nat.lt_floor_add_one _
  have hdiff_lt :
      |(N : ℝ) * (Int.fract ((b : ℕ) * α) - Int.fract ((a : ℕ) * α))| < 1 := by
    rw [mul_sub, abs_lt]
    constructor <;> linarith
  have hfract_lt :
      |Int.fract ((b : ℕ) * α) - Int.fract ((a : ℕ) * α)| < 1 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hN_pos] at hdiff_lt
    rw [lt_div_iff₀ hN_pos, mul_comm]
    exact hdiff_lt
  refine ⟨⌊(b : ℕ) * α⌋ - ⌊(a : ℕ) * α⌋, b.1 - a.1, by omega, by omega, ?_⟩
  have hq_cast : ((b.1 - a.1 : ℕ) : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) :=
    Nat.cast_sub hab.le
  have hident :
      ((b.1 - a.1 : ℕ) : ℝ) * α - ((⌊(b : ℕ) * α⌋ - ⌊(a : ℕ) * α⌋ : ℤ) : ℝ) =
        Int.fract ((b : ℕ) * α) - Int.fract ((a : ℕ) * α) := by
    rw [hq_cast, Int.cast_sub, Int.fract, Int.fract]
    ring
  rw [hident]
  exact hfract_lt

/-- Corollary of Dirichlet's approximation theorem with error bound `1 / q`. -/
theorem dirichlet_approx_inv_q (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - p| < 1 / (q : ℝ) := by
  obtain ⟨p, q, hq1, hqN, hlt⟩ := dirichlet_simultaneous_approx α hN
  refine ⟨p, q, hq1, hqN, hlt.trans_le ?_⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
  have hqN_real : (q : ℝ) ≤ N := by exact_mod_cast hqN
  exact one_div_le_one_div_of_le hq_pos hqN_real

/-- For an irrational number `α`, there are infinitely many integer pairs `(p, q)` with `q ≥ 1`
and `|q * α - p| < 1 / q`. -/
theorem dirichlet_infinitely_many_approx {α : ℝ} (hα : Irrational α) :
    {pq : ℤ × ℕ | 1 ≤ pq.2 ∧ |(pq.2 : ℝ) * α - pq.1| < 1 / (pq.2 : ℝ)}.Infinite := by
  set S : Set (ℤ × ℕ) :=
    {pq : ℤ × ℕ | 1 ≤ pq.2 ∧ |(pq.2 : ℝ) * α - pq.1| < 1 / (pq.2 : ℝ)}
  by_contra hfin
  have hSfin : S.Finite := Set.not_infinite.mp hfin
  let F : Finset (ℤ × ℕ) := hSfin.toFinset
  have hpos_val : ∀ pq ∈ F, (0 : ℝ) < |(pq.2 : ℝ) * α - pq.1| := by
    intro pq hpq
    have hmem : pq ∈ S := (Set.Finite.mem_toFinset hSfin).mp hpq
    refine abs_pos.mpr ?_
    intro hzero
    have hq_ne : (pq.2 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hmem.1))
    have hrat : α = ((pq.1 : ℚ) / (pq.2 : ℚ) : ℚ) := by
      push_cast
      field_simp [hq_ne]
      linarith
    exact hα ⟨(pq.1 : ℚ) / (pq.2 : ℚ), hrat.symm⟩
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ pq ∈ F, ε ≤ |(pq.2 : ℝ) * α - pq.1| := by
    by_cases hne : F.Nonempty
    · obtain ⟨m, hmF, hmmin⟩ :=
        F.exists_min_image (fun pq => |(pq.2 : ℝ) * α - pq.1|) hne
      exact ⟨|(m.2 : ℝ) * α - m.1|, hpos_val m hmF, hmmin⟩
    · refine ⟨1, zero_lt_one, ?_⟩
      intro pq hpq
      exact False.elim (hne ⟨pq, hpq⟩)
  obtain ⟨ε, hεpos, hεle⟩ := hex_eps
  set N : ℕ := Nat.floor (1 / ε) + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_gt : 1 / ε < (N : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / ε)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hinv_lt : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hεpos] at hN_gt
    linarith
  obtain ⟨p, q, hq1, hqN, hlt⟩ := dirichlet_simultaneous_approx α hN1
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
  have hqN_real : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hmemS : (p, q) ∈ S :=
    ⟨hq1, hlt.trans_le (one_div_le_one_div_of_le hq_pos hqN_real)⟩
  have hmemF : (p, q) ∈ F := (Set.Finite.mem_toFinset hSfin).mpr hmemS
  have hle : ε ≤ |(q : ℝ) * α - p| := hεle (p, q) hmemF
  linarith

/-- Every rational approximation `|q * √d - p| < 1 / q` with `q ≥ 1` and `d > 0` yields a
bounded Pell norm `|p² - d q²| ≤ 2 √d + 1`. -/
theorem pell_dirichlet_boundedNorm_le {d : ℤ} (hd : 0 < d) {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (happrox : |(q : ℝ) * Real.sqrt d - p| < 1 / (q : ℝ)) :
    |(p : ℝ) ^ 2 - (d : ℝ) * (q : ℝ) ^ 2| ≤ 2 * Real.sqrt d + 1 := by
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hdiff : |(p : ℝ) - (q : ℝ) * Real.sqrt d| < 1 / (q : ℝ) := by
    rwa [abs_sub_comm]
  have hfac :
      (p : ℝ) ^ 2 - (d : ℝ) * (q : ℝ) ^ 2 =
        ((p : ℝ) - (q : ℝ) * Real.sqrt d) * ((p : ℝ) + (q : ℝ) * Real.sqrt d) := by
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_nonneg
    calc
      (p : ℝ) ^ 2 - (d : ℝ) * (q : ℝ) ^ 2
          = (p : ℝ) ^ 2 - Real.sqrt (d : ℝ) ^ 2 * (q : ℝ) ^ 2 := by rw [hsq]
      _ = ((p : ℝ) - (q : ℝ) * Real.sqrt d) * ((p : ℝ) + (q : ℝ) * Real.sqrt d) := by ring
  have hsum :
      |(p : ℝ) + (q : ℝ) * Real.sqrt d| ≤ 1 / (q : ℝ) + 2 * (q : ℝ) * Real.sqrt d := by
    have htri :
        |(p : ℝ) + (q : ℝ) * Real.sqrt d| ≤
          |(p : ℝ) - (q : ℝ) * Real.sqrt d| + |2 * (q : ℝ) * Real.sqrt d| := by
      have hrew :
          (p : ℝ) + (q : ℝ) * Real.sqrt d =
            ((p : ℝ) - (q : ℝ) * Real.sqrt d) + 2 * (q : ℝ) * Real.sqrt d := by ring
      rw [hrew]
      exact abs_add_le _ _
    have hpos_term : 0 ≤ 2 * (q : ℝ) * Real.sqrt d := by positivity
    rw [abs_of_nonneg hpos_term] at htri
    linarith
  have hprod :
      |(p : ℝ) - (q : ℝ) * Real.sqrt d| * |(p : ℝ) + (q : ℝ) * Real.sqrt d| ≤
        (1 / (q : ℝ)) * (1 / (q : ℝ) + 2 * (q : ℝ) * Real.sqrt d) :=
    mul_le_mul hdiff.le hsum (abs_nonneg _) (by positivity)
  have hinv_sq : 1 / (q : ℝ) * (1 / (q : ℝ)) ≤ 1 := by
    have hinv_le : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq_ge1 hq_pos.le
    calc
      1 / (q : ℝ) * (1 / (q : ℝ)) ≤ 1 * 1 :=
        mul_le_mul hinv_le hinv_le (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hsimpl :
      (1 / (q : ℝ)) * (1 / (q : ℝ) + 2 * (q : ℝ) * Real.sqrt d) =
        1 / (q : ℝ) * (1 / (q : ℝ)) + 2 * Real.sqrt d := by
    field_simp [hq_pos.ne']
  rw [hfac, abs_mul]
  linarith

private lemma irrational_sqrt_int_of_pos_not_isSquare {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Irrational (Real.sqrt d) := by
  lift d to ℕ using hd.le
  have hns_nat : ¬ IsSquare d := by
    rintro ⟨r, rfl⟩
    exact hns ⟨r, by push_cast; rfl⟩
  rw [Int.cast_natCast]
  exact irrational_sqrt_natCast_iff.mpr hns_nat

private lemma exists_infinite_fiber_of_mapsTo {α β : Type*} {A : Set α} {B : Set β}
    {f : α → β} (hA : A.Infinite) (hmaps : Set.MapsTo f A B) (hB : B.Finite) :
    ∃ y ∈ B, (A ∩ f ⁻¹' {y}).Infinite := by
  have : Infinite A := Set.infinite_coe_iff.mpr hA
  have : Finite B := Set.finite_coe_iff.mpr hB
  let g : A → B := fun x => ⟨f x.1, hmaps x.2⟩
  obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber g
  refine ⟨y.1, y.2, ?_⟩
  have hset_inf : (g ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy_inf
  have himg : (Subtype.val '' (g ⁻¹' {y})).Infinite :=
    hset_inf.image Subtype.val_injective.injOn
  refine himg.mono ?_
  rintro _ ⟨⟨x, hxA⟩, hgx, rfl⟩
  exact ⟨hxA, congrArg Subtype.val hgx⟩

/-- Infinite bounded-norm pigeonhole step: for nonsquare `d > 0`, there exists a nonzero integer
`k` with `|k| ≤ 2 √d + 1` attained by infinitely many pairs `(p, q) ∈ ℤ × ℕ` with `q ≥ 1`. -/
theorem pell_exists_infinitely_many_boundedNorm {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    ∃ k : ℤ, k ≠ 0 ∧ |(k : ℝ)| ≤ 2 * Real.sqrt d + 1 ∧
      {pq : ℤ × ℕ | 1 ≤ pq.2 ∧ pq.1 ^ 2 - d * (pq.2 : ℤ) ^ 2 = k}.Infinite := by
  have hirr : Irrational (Real.sqrt d) := irrational_sqrt_int_of_pos_not_isSquare hd hns
  have hinf := dirichlet_infinitely_many_approx hirr
  set A : Set (ℤ × ℕ) :=
    {pq : ℤ × ℕ | 1 ≤ pq.2 ∧ |(pq.2 : ℝ) * Real.sqrt d - pq.1| < 1 / (pq.2 : ℝ)}
  set B : ℤ := ⌊2 * Real.sqrt d + 1⌋
  let f : ℤ × ℕ → ℤ := fun pq => pq.1 ^ 2 - d * (pq.2 : ℤ) ^ 2
  have hmaps : Set.MapsTo f A (Finset.Icc (-B) B : Set ℤ) := by
    intro pq hpq
    have hbd := pell_dirichlet_boundedNorm_le hd hpq.1 hpq.2
    have hnorm_real :
        ((f pq : ℤ) : ℝ) = (pq.1 : ℝ) ^ 2 - (d : ℝ) * (pq.2 : ℝ) ^ 2 := by
      simp [f]
    have habs_le : |(f pq : ℝ)| ≤ 2 * Real.sqrt d + 1 := by
      rw [hnorm_real]
      exact hbd
    have hle_B : f pq ≤ B :=
      Int.le_floor.mpr ((le_abs_self _).trans habs_le)
    have hge_negB : -B ≤ f pq := by
      have h1 : -f pq ≤ B :=
        Int.le_floor.mpr (by rw [Int.cast_neg]; exact (neg_le_abs _).trans habs_le)
      omega
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hge_negB, hle_B⟩)
  have hfin_cod : (Finset.Icc (-B) B : Set ℤ).Finite := Finset.finite_toSet _
  obtain ⟨k, _, hfib⟩ := exists_infinite_fiber_of_mapsTo hinf hmaps hfin_cod
  obtain ⟨pq₀, hpq₀A, hpq₀k⟩ := hfib.nonempty
  have hk_eq : pq₀.1 ^ 2 - d * (pq₀.2 : ℤ) ^ 2 = k := hpq₀k
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0] at hk_eq
    have hsq : pq₀.1 ^ 2 = d * (pq₀.2 : ℤ) ^ 2 := by linarith
    have hq_ne : (pq₀.2 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hpq₀A.1))
    have hsq_real : (pq₀.1 : ℝ) ^ 2 = (d : ℝ) * (pq₀.2 : ℝ) ^ 2 := by exact_mod_cast hsq
    have hrat_sq : ((pq₀.1 : ℝ) / (pq₀.2 : ℝ)) ^ 2 = Real.sqrt (d : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by exact_mod_cast hd.le), div_pow, hsq_real]
      field_simp [hq_ne]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrat_sq with hpos | hneg
    · exact hirr ⟨(pq₀.1 : ℚ) / (pq₀.2 : ℚ), by push_cast; exact hpos⟩
    · exact hirr ⟨-(pq₀.1 : ℚ) / (pq₀.2 : ℚ), by push_cast; rw [neg_div, hneg, neg_neg]⟩
  have hk_bd : |(k : ℝ)| ≤ 2 * Real.sqrt d + 1 := by
    have hcast : (k : ℝ) = (pq₀.1 : ℝ) ^ 2 - (d : ℝ) * (pq₀.2 : ℝ) ^ 2 := by
      exact_mod_cast hk_eq.symm
    rw [hcast]
    exact pell_dirichlet_boundedNorm_le hd hpq₀A.1 hpq₀A.2
  refine ⟨k, hk_ne, hk_bd, hfib.mono ?_⟩
  intro pq hpq
  exact ⟨hpq.1.1, hpq.2⟩

/-- From two distinct solutions `(p₁, q₁)` and `(p₂, q₂)` of `p² - d q² = k` (`k ≠ 0`, `q₁ ≥ 1`)
that are congruent modulo `k`, the normalized quotient `(p₁ + q₁ √d)(p₂ - q₂ √d) / k` produces a
nontrivial solution to Pell's equation `x² - d y² = 1` with `y ≠ 0`. -/
theorem pell_of_two_distinct_same_norm_mod {d k p₁ p₂ : ℤ} {q₁ q₂ : ℕ} (hk : k ≠ 0)
    (hq₁ : 1 ≤ q₁)
    (h₁ : p₁ ^ 2 - d * (q₁ : ℤ) ^ 2 = k) (h₂ : p₂ ^ 2 - d * (q₂ : ℤ) ^ 2 = k)
    (hp : p₁ ≡ p₂ [ZMOD k]) (hq : (q₁ : ℤ) ≡ (q₂ : ℤ) [ZMOD k]) (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 1 ∧ y ≠ 0 := by
  have hmod_x : p₁ * p₂ - d * (q₁ : ℤ) * (q₂ : ℤ) ≡ 0 [ZMOD k] := by
    have hmul1 : p₁ * p₂ ≡ p₁ * p₁ [ZMOD k] := hp.symm.mul_left p₁
    have hmul2 : d * (q₁ : ℤ) * (q₂ : ℤ) ≡ d * (q₁ : ℤ) * (q₁ : ℤ) [ZMOD k] :=
      hq.symm.mul_left (d * (q₁ : ℤ))
    have hsub := hmul1.sub hmul2
    have hrew : p₁ * p₁ - d * (q₁ : ℤ) * (q₁ : ℤ) = k := by
      rw [← sq, mul_assoc, ← sq]
      exact h₁
    rw [hrew] at hsub
    exact hsub.trans (Int.modEq_zero_iff_dvd.mpr (dvd_refl k))
  have hmod_y : (q₁ : ℤ) * p₂ - p₁ * (q₂ : ℤ) ≡ 0 [ZMOD k] := by
    have hmul1 : (q₁ : ℤ) * p₂ ≡ (q₁ : ℤ) * p₁ [ZMOD k] := hp.symm.mul_left (q₁ : ℤ)
    have hmul2 : p₁ * (q₂ : ℤ) ≡ p₁ * (q₁ : ℤ) [ZMOD k] := hq.symm.mul_left p₁
    have hsub := hmul1.sub hmul2
    have hzero : (q₁ : ℤ) * p₁ - p₁ * (q₁ : ℤ) = 0 := by ring
    rwa [hzero] at hsub
  obtain ⟨x, hx⟩ := Int.modEq_zero_iff_dvd.mp hmod_x
  obtain ⟨y, hy⟩ := Int.modEq_zero_iff_dvd.mp hmod_y
  have hnorm_id :
      (p₁ * p₂ - d * (q₁ : ℤ) * (q₂ : ℤ)) ^ 2 - d * ((q₁ : ℤ) * p₂ - p₁ * (q₂ : ℤ)) ^ 2 =
        (p₁ ^ 2 - d * (q₁ : ℤ) ^ 2) * (p₂ ^ 2 - d * (q₂ : ℤ) ^ 2) := by
    ring
  rw [hx, hy, h₁, h₂] at hnorm_id
  have hk2_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hpell : x ^ 2 - d * y ^ 2 = 1 := by
    apply mul_left_cancel₀ hk2_ne
    calc
      k ^ 2 * (x ^ 2 - d * y ^ 2) = (k * x) ^ 2 - d * (k * y) ^ 2 := by ring
      _ = k * k := hnorm_id
      _ = k ^ 2 * 1 := by ring
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hcross : (q₁ : ℤ) * p₂ = p₁ * (q₂ : ℤ) := by
      have : (q₁ : ℤ) * p₂ - p₁ * (q₂ : ℤ) = 0 := by rw [hy, hy0, mul_zero]
      linarith
    have hq_sq : k * (q₁ : ℤ) ^ 2 = k * (q₂ : ℤ) ^ 2 := by
      calc
        k * (q₁ : ℤ) ^ 2 = (p₂ ^ 2 - d * (q₂ : ℤ) ^ 2) * (q₁ : ℤ) ^ 2 := by rw [h₂]
        _ = ((q₁ : ℤ) * p₂) ^ 2 - d * ((q₁ : ℤ) * (q₂ : ℤ)) ^ 2 := by ring
        _ = (p₁ * (q₂ : ℤ)) ^ 2 - d * ((q₁ : ℤ) * (q₂ : ℤ)) ^ 2 := by rw [hcross]
        _ = (p₁ ^ 2 - d * (q₁ : ℤ) ^ 2) * (q₂ : ℤ) ^ 2 := by ring
        _ = k * (q₂ : ℤ) ^ 2 := by rw [h₁]
    have hq_sq_eq : (q₁ : ℤ) ^ 2 = (q₂ : ℤ) ^ 2 := mul_left_cancel₀ hk hq_sq
    have hq_eq_int : (q₁ : ℤ) = (q₂ : ℤ) :=
      (sq_eq_sq₀ (Nat.cast_nonneg q₁) (Nat.cast_nonneg q₂)).mp hq_sq_eq
    have hq_eq : q₁ = q₂ := Int.ofNat.inj hq_eq_int
    have hq₁_ne : (q₁ : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hq₁))
    have hp_eq : p₂ = p₁ := by
      rw [← hq_eq_int] at hcross
      apply mul_left_cancel₀ hq₁_ne
      linarith
    exact hne (Prod.ext hp_eq.symm hq_eq)
  exact ⟨x, y, hpell, hy_ne⟩

/-- Bounded-norm pigeonhole proof of the existence of a nontrivial solution to Pell's equation
`x² - d y² = 1` with `y ≠ 0` for nonsquare `d > 0`. -/
theorem pellEquation_exists_nonzero_y_of_pigeonhole {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 1 ∧ y ≠ 0 := by
  obtain ⟨k, hk_ne, _, hinf⟩ := pell_exists_infinitely_many_boundedNorm hd hns
  let m : ℕ := k.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hk_ne
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let g : ℤ × ℕ → ZMod m × ZMod m := fun pq => ((pq.1 : ZMod m), ((pq.2 : ℤ) : ZMod m))
  have hmaps :
      Set.MapsTo g {pq : ℤ × ℕ | 1 ≤ pq.2 ∧ pq.1 ^ 2 - d * (pq.2 : ℤ) ^ 2 = k} Set.univ :=
    fun _ _ => Set.mem_univ _
  obtain ⟨r, _, hfib⟩ := exists_infinite_fiber_of_mapsTo hinf hmaps Set.finite_univ
  obtain ⟨pq₁, hpq₁⟩ := hfib.nonempty
  obtain ⟨pq₂, hpq₂, hnotmem⟩ := hfib.exists_notMem_finset {pq₁}
  have hne : pq₁ ≠ pq₂ := fun h => hnotmem (Finset.mem_singleton.mpr h.symm)
  have hp_zmod : (pq₁.1 : ZMod m) = (pq₂.1 : ZMod m) := by
    have h1 : g pq₁ = r := hpq₁.2
    have h2 : g pq₂ = r := hpq₂.2
    exact congrArg Prod.fst (h1.trans h2.symm)
  have hq_zmod : ((pq₁.2 : ℤ) : ZMod m) = ((pq₂.2 : ℤ) : ZMod m) := by
    have h1 : g pq₁ = r := hpq₁.2
    have h2 : g pq₂ = r := hpq₂.2
    exact congrArg Prod.snd (h1.trans h2.symm)
  have hp_mod : pq₁.1 ≡ pq₂.1 [ZMOD k] := by
    rw [Int.modEq_iff_dvd, ← Int.natAbs_dvd]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub pq₁.1 pq₂.1 m).mp hp_zmod
  have hq_mod : (pq₁.2 : ℤ) ≡ (pq₂.2 : ℤ) [ZMOD k] := by
    rw [Int.modEq_iff_dvd, ← Int.natAbs_dvd]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (pq₁.2 : ℤ) (pq₂.2 : ℤ) m).mp hq_zmod
  exact pell_of_two_distinct_same_norm_mod hk_ne hpq₁.1.1
    hpq₁.1.2 hpq₂.1.2 hp_mod hq_mod hne

/-- Equivalence between existence of a positive nontrivial solution `u : Pell.Solution₁ d` with
`1 < u.x ∧ 0 < u.y` and existence of an integer solution with `y ≠ 0`. -/
theorem pellEquation_exists_nontrivial_iff_exists_nonzero_y {d : ℤ} (hd : 0 < d) :
    (∃ u : Pell.Solution₁ d, 1 < u.x ∧ 0 < u.y) ↔
      (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 1 ∧ y ≠ 0) := by
  constructor
  · rintro ⟨u, hux, huy⟩
    exact ⟨u.x, u.y, u.prop, huy.ne'⟩
  · rintro ⟨x, y, hxy, hy⟩
    have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have hx2 : 1 < x ^ 2 := by nlinarith
    have hax : 1 < |x| := by
      have : (1 : ℤ) ^ 2 < |x| ^ 2 := by simpa [sq_abs] using hx2
      nlinarith [abs_nonneg x]
    have hay : 0 < |y| := abs_pos.mpr hy
    have hprop : |x| ^ 2 - d * |y| ^ 2 = 1 := by simpa [sq_abs] using hxy
    exact ⟨Pell.Solution₁.mk |x| |y| hprop, hax, hay⟩

/-- Existence of a positive nontrivial Pell solution `u : Pell.Solution₁ d` (`1 < u.x ∧ 0 < u.y`)
for every positive nonsquare integer `d`. -/
theorem pellEquation_exists_nontrivial {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    ∃ u : Pell.Solution₁ d, 1 < u.x ∧ 0 < u.y :=
  Pell.Solution₁.exists_pos_of_not_isSquare hd hns

/-! ## Section 2: Fundamental Pell Solution and Exact Cyclic Group Isomorphism -/

private lemma pell_sign_mul_compat {d : ℤ} (s₁ s₂ : ℤˣ) :
    (if s₁ * s₂ = 1 then (1 : Pell.Solution₁ d) else -1) =
      (if s₁ = 1 then (1 : Pell.Solution₁ d) else -1) *
        (if s₂ = 1 then (1 : Pell.Solution₁ d) else -1) := by
  rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
    simp

/-- Existence and uniqueness of the fundamental Pell solution `ε₁` generating all positive
solutions by positive integer powers and all solutions uniquely as `± ε₁^n`. -/
theorem pellEquation_exists_fundamental_allPowers {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    ∃! ε₁ : Pell.Solution₁ d,
      1 < ε₁.x ∧ 0 < ε₁.y ∧ 1 < (ε₁.x : ℝ) + (ε₁.y : ℝ) * Real.sqrt d ∧
      (∀ u : Pell.Solution₁ d, 0 < u.x → 0 < u.y → ∃! k : ℕ, 1 ≤ k ∧ u = ε₁ ^ k) ∧
      (∀ u : Pell.Solution₁ d, ∃! p : ℤˣ × ℤ,
        u = (if p.1 = 1 then 1 else -1) * ε₁ ^ p.2) := by
  obtain ⟨ε₁, hfund⟩ := Pell.IsFundamental.exists_of_not_isSquare hd hns
  have hε_real : 1 < (ε₁.x : ℝ) + (ε₁.y : ℝ) * Real.sqrt d := by
    have hx : (1 : ℝ) < (ε₁.x : ℝ) := by exact_mod_cast hfund.1
    have hy : (0 : ℝ) ≤ (ε₁.y : ℝ) * Real.sqrt d := by
      exact mul_nonneg (by exact_mod_cast hfund.2.1.le) (Real.sqrt_nonneg _)
    linarith
  have hpos_gen :
      ∀ u : Pell.Solution₁ d, 0 < u.x → 0 < u.y → ∃! k : ℕ, 1 ≤ k ∧ u = ε₁ ^ k := by
    intro u hux huy
    obtain ⟨k, rfl⟩ := hfund.eq_pow_of_nonneg hux huy.le
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => simp at huy
      | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
    refine ⟨k, ⟨hk1, rfl⟩, ?_⟩
    rintro k' ⟨_, hk'⟩
    have hzeq : ε₁ ^ (k' : ℤ) = ε₁ ^ (k : ℤ) := by
      simpa [zpow_natCast] using hk'.symm
    have hy_eq : (ε₁ ^ (k' : ℤ)).y = (ε₁ ^ (k : ℤ)).y := congrArg Pell.Solution₁.y hzeq
    have hz_inj : (k' : ℤ) = (k : ℤ) := hfund.y_strictMono.injective hy_eq
    exact Int.ofNat.inj hz_inj
  have hall_gen :
      ∀ u : Pell.Solution₁ d, ∃! p : ℤˣ × ℤ,
        u = (if p.1 = 1 then 1 else -1) * ε₁ ^ p.2 := by
    intro u
    obtain ⟨n, hn | hn⟩ := hfund.eq_zpow_or_neg_zpow u
    · refine ⟨(1, n), by simp [hn], ?_⟩
      rintro ⟨s, m⟩ hsm
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp only [↓reduceIte, one_mul] at hsm
        have hEq : ε₁ ^ n = ε₁ ^ m := hn.symm.trans hsm
        have hm : m = n := (hfund.y_strictMono.injective (congrArg Pell.Solution₁.y hEq)).symm
        exact Prod.ext rfl hm
      · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
        simp only [hne1, ↓reduceIte, neg_mul, one_mul] at hsm
        exact False.elim (hfund.zpow_ne_neg_zpow (hn.symm.trans hsm))
    · refine ⟨(-1, n), ?_, ?_⟩
      · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
        simp [hne1, hn]
      · rintro ⟨s, m⟩ hsm
        rcases Int.units_eq_one_or s with rfl | rfl
        · simp only [↓reduceIte, one_mul] at hsm
          exact False.elim (hfund.zpow_ne_neg_zpow (hsm.symm.trans hn))
        · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
          simp only [hne1, ↓reduceIte, neg_mul, one_mul] at hsm
          have hEq : ε₁ ^ n = ε₁ ^ m := neg_inj.mp (hn.symm.trans hsm)
          have hm : m = n := (hfund.y_strictMono.injective (congrArg Pell.Solution₁.y hEq)).symm
          exact Prod.ext rfl hm
  refine ⟨ε₁, ⟨hfund.1, hfund.2.1, hε_real, hpos_gen, hall_gen⟩, ?_⟩
  rintro ε' ⟨h1, h2, _, _, hall'⟩
  have hfund' : Pell.IsFundamental ε' := by
    rw [← Pell.pos_generator_iff_fundamental]
    refine ⟨h1, h2, fun u => ?_⟩
    obtain ⟨⟨s, n⟩, hu, _⟩ := hall' u
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨n, Or.inl (by simpa using hu)⟩
    · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      exact ⟨n, Or.inr (by simpa [hne1] using hu)⟩
  exact hfund'.subsingleton hfund

/-- Canonical choice of the fundamental Pell solution for a positive nonsquare integer `d`. -/
noncomputable def fundamentalPellSolution {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Pell.Solution₁ d :=
  (Pell.IsFundamental.exists_of_not_isSquare hd hns).choose

/-- `fundamentalPellSolution hd hns` is indeed the fundamental Pell solution. -/
theorem fundamentalPellSolution_isFundamental {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Pell.IsFundamental (fundamentalPellSolution hd hns) :=
  (Pell.IsFundamental.exists_of_not_isSquare hd hns).choose_spec

/-- Any fundamental Pell solution equals `fundamentalPellSolution hd hns`. -/
theorem fundamentalPellSolution_eq_of_isFundamental {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    {ε₁ : Pell.Solution₁ d} (hfund : Pell.IsFundamental ε₁) :
    ε₁ = fundamentalPellSolution hd hns :=
  hfund.subsingleton (fundamentalPellSolution_isFundamental hd hns)

private noncomputable def signProdZToPellHom {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    ℤˣ × Multiplicative ℤ →* Pell.Solution₁ d where
  toFun p :=
    (if p.1 = 1 then (1 : Pell.Solution₁ d) else -1) *
      (fundamentalPellSolution hd hns) ^ (Multiplicative.toAdd p.2)
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, pell_sign_mul_compat]
    ac_rfl

private lemma signProdZToPellHom_bijective {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Function.Bijective (signProdZToPellHom hd hns) := by
  have hfund := fundamentalPellSolution_isFundamental hd hns
  constructor
  · rintro ⟨s₁, n₁⟩ ⟨s₂, n₂⟩ hEq
    change (if s₁ = 1 then (1 : Pell.Solution₁ d) else -1) *
        (fundamentalPellSolution hd hns) ^ (Multiplicative.toAdd n₁) =
      (if s₂ = 1 then (1 : Pell.Solution₁ d) else -1) *
        (fundamentalPellSolution hd hns) ^ (Multiplicative.toAdd n₂) at hEq
    rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or s₂ with rfl | rfl
    · simp only [↓reduceIte, one_mul] at hEq
      have hn : Multiplicative.toAdd n₁ = Multiplicative.toAdd n₂ :=
        hfund.y_strictMono.injective (congrArg Pell.Solution₁.y hEq)
      exact Prod.ext rfl (Multiplicative.toAdd.injective hn)
    · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [↓reduceIte, hne1, one_mul, neg_mul] at hEq
      exact False.elim (hfund.zpow_ne_neg_zpow hEq)
    · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [↓reduceIte, hne1, one_mul, neg_mul] at hEq
      exact False.elim (hfund.zpow_ne_neg_zpow hEq.symm)
    · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [hne1, ↓reduceIte, neg_mul, one_mul] at hEq
      have hEq' := neg_inj.mp hEq
      have hn : Multiplicative.toAdd n₁ = Multiplicative.toAdd n₂ :=
        hfund.y_strictMono.injective (congrArg Pell.Solution₁.y hEq')
      exact Prod.ext rfl (Multiplicative.toAdd.injective hn)
  · intro u
    obtain ⟨n, hn | hn⟩ := hfund.eq_zpow_or_neg_zpow u
    · refine ⟨(1, Multiplicative.ofAdd n), ?_⟩
      change (if (1 : ℤˣ) = 1 then (1 : Pell.Solution₁ d) else -1) *
        (fundamentalPellSolution hd hns) ^ n = u
      simp [hn]
    · refine ⟨(-1, Multiplicative.ofAdd n), ?_⟩
      have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      change (if (-1 : ℤˣ) = 1 then (1 : Pell.Solution₁ d) else -1) *
        (fundamentalPellSolution hd hns) ^ n = u
      simp [hne1, hn]

/-- Exact cyclic group isomorphism `Pell.Solution₁ d ≃* ℤˣ × Multiplicative ℤ` for every
positive nonsquare integer `d`. -/
noncomputable def pellSolutionGroupEquivSignProdZ {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Pell.Solution₁ d ≃* ℤˣ × Multiplicative ℤ :=
  (MulEquiv.ofBijective (signProdZToPellHom hd hns) (signProdZToPellHom_bijective hd hns)).symm

@[simp, grind =]
theorem pellSolutionGroupEquivSignProdZ_symm_apply {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (s : ℤˣ) (n : Multiplicative ℤ) :
    (pellSolutionGroupEquivSignProdZ hd hns).symm (s, n) =
      (if s = 1 then (1 : Pell.Solution₁ d) else -1) *
        (fundamentalPellSolution hd hns) ^ (Multiplicative.toAdd n) := by
  rfl

@[simp, grind =]
theorem pellSolutionGroupEquivSignProdZ_fundamental {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    pellSolutionGroupEquivSignProdZ hd hns (fundamentalPellSolution hd hns) =
      (1, Multiplicative.ofAdd 1) := by
  apply (pellSolutionGroupEquivSignProdZ hd hns).symm.injective
  simp

@[simp, grind =]
theorem pellSolutionGroupEquivSignProdZ_neg_one {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    pellSolutionGroupEquivSignProdZ hd hns (-1) = (-1, 1) := by
  apply (pellSolutionGroupEquivSignProdZ hd hns).symm.injective
  have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
  simp [hne1]

/-- Under `pellSolutionGroupEquivSignProdZ`, integer powers `ε₁^n` map to `(1, ofAdd n)`. -/
theorem pellSolutionGroupEquivSignProdZ_zpow {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) (n : ℤ) :
    pellSolutionGroupEquivSignProdZ hd hns ((fundamentalPellSolution hd hns) ^ n) =
      (1, Multiplicative.ofAdd n) := by
  apply (pellSolutionGroupEquivSignProdZ hd hns).symm.injective
  simp

/-- Under `pellSolutionGroupEquivSignProdZ`, negated powers `-ε₁^n` map to `(-1, ofAdd n)`. -/
theorem pellSolutionGroupEquivSignProdZ_neg_zpow {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (n : ℤ) :
    pellSolutionGroupEquivSignProdZ hd hns (-((fundamentalPellSolution hd hns) ^ n)) =
      (-1, Multiplicative.ofAdd n) := by
  apply (pellSolutionGroupEquivSignProdZ hd hns).symm.injective
  have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
  simp [hne1]

/-- The canonical homomorphism from Pell solutions to norm-one units of the quadratic order of
discriminant `d` is injective. -/
theorem pellSolution_to_normOneUnits_injective {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    Function.Injective (TauCeti.QuadraticOrder.pellToNormOneUnits d hd) :=
  TauCeti.QuadraticOrder.pellToNormOneUnits_injective d hd

/-- Embedding of `ℤˣ × Multiplicative ℤ` into `TauCeti.QuadraticOrder.normOneUnits d hd`
obtained by composing the Pell group isomorphism with `pellToNormOneUnits`. -/
noncomputable def signProdZToNormOneUnits {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d)
    (hd : d % 4 = 0 ∨ d % 4 = 1) :
    ℤˣ × Multiplicative ℤ →* TauCeti.QuadraticOrder.normOneUnits d hd :=
  (TauCeti.QuadraticOrder.pellToNormOneUnits d hd).comp
    (pellSolutionGroupEquivSignProdZ hpos hns).symm.toMonoidHom

@[simp, grind =]
theorem signProdZToNormOneUnits_apply {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d)
    (hd : d % 4 = 0 ∨ d % 4 = 1) (p : ℤˣ × Multiplicative ℤ) :
    signProdZToNormOneUnits hpos hns hd p =
      TauCeti.QuadraticOrder.pellToNormOneUnits d hd
        ((pellSolutionGroupEquivSignProdZ hpos hns).symm p) := by
  rfl

/-- The homomorphism `signProdZToNormOneUnits` is injective. -/
theorem signProdZToNormOneUnits_injective {d : ℤ} (hpos : 0 < d) (hns : ¬ IsSquare d)
    (hd : d % 4 = 0 ∨ d % 4 = 1) :
    Function.Injective (signProdZToNormOneUnits hpos hns hd) :=
  (pellSolution_to_normOneUnits_injective hd).comp
    (pellSolutionGroupEquivSignProdZ hpos hns).symm.injective

/-! ## Section 3: Solvability Dichotomy for the Negative Pell Equation `x² - d y² = -1` -/

/-- Modulo `4` obstruction: if `d ≡ 3 (mod 4)`, then `x² - d y² = -1` has no integer solution. -/
theorem negativePell_not_solvable_of_mod_four {d : ℤ} (hd : d % 4 = 3) :
    ¬ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩
  have hmod : (x ^ 2 - d * y ^ 2) % 4 = (-1 : ℤ) % 4 := congrArg (· % 4) hxy
  have hx : x ^ 2 % 4 = x % 2 := Int.sq_emod_four x
  have hy : y ^ 2 % 4 = y % 2 := Int.sq_emod_four y
  have hmul : (d * y ^ 2) % 4 = ((d % 4) * (y ^ 2 % 4)) % 4 := Int.mul_emod d (y ^ 2) 4
  have hsub : (x ^ 2 - d * y ^ 2) % 4 = (x ^ 2 % 4 - (d * y ^ 2) % 4) % 4 :=
    Int.sub_emod (x ^ 2) (d * y ^ 2) 4
  rw [hsub, hmul, hd, hx, hy] at hmod
  rcases Int.emod_two_eq_zero_or_one x with hx2 | hx2 <;>
    rcases Int.emod_two_eq_zero_or_one y with hy2 | hy2 <;>
    rw [hx2, hy2] at hmod <;> omega

/-- Divisibility by `4` obstruction: if `4 ∣ d`, then `x² - d y² = -1` has no integer solution. -/
theorem negativePell_not_solvable_of_four_dvd {d : ℤ} (hd : 4 ∣ d) :
    ¬ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩
  obtain ⟨k, rfl⟩ := hd
  have hmod : (x ^ 2 - 4 * k * y ^ 2) % 4 = (-1 : ℤ) % 4 := congrArg (· % 4) hxy
  have hrew : x ^ 2 - 4 * k * y ^ 2 = x ^ 2 + 4 * (-(k * y ^ 2)) := by ring
  rw [hrew, Int.add_mul_emod_self_left, Int.sq_emod_four] at hmod
  omega

/-- Prime-factor obstruction: if a prime `p ≡ 3 (mod 4)` divides `d`, then `x² - d y² = -1` has
no integer solution. -/
theorem negativePell_not_solvable_of_prime_mod_four_dvd {d : ℤ} {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) (hd : (p : ℤ) ∣ d) :
    ¬ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hd
  have hcast : ((x ^ 2 - (p : ℤ) * k * y ^ 2 : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) :=
    congrArg (Int.cast : ℤ → ZMod p) hxy
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, sub_zero, Int.cast_neg, Int.cast_one] at hcast
  have hsq : IsSquare (-1 : ZMod p) := ⟨(x : ZMod p), by rw [← sq]; exact hcast.symm⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4

private noncomputable def zsqrtdRealEmb {d : ℤ} (hd : 0 < d) : ℤ√d →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt d, Real.mul_self_sqrt (by exact_mod_cast hd.le)⟩

private lemma zsqrtdRealEmb_apply {d : ℤ} (hd : 0 < d) (z : ℤ√d) :
    zsqrtdRealEmb hd z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt d :=
  rfl

private lemma zsqrtdRealEmb_injective {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Function.Injective (zsqrtdRealEmb hd) := by
  apply Zsqrtd.lift_injective
  intro n h
  exact hns ⟨n, h⟩

private lemma zsqrtdRealEmb_mul_star {d : ℤ} (hd : 0 < d) (z : ℤ√d) :
    zsqrtdRealEmb hd z * zsqrtdRealEmb hd (star z) = (z.norm : ℝ) := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]

private lemma zsqrtd_pos_iff_one_lt_realEmb_of_norm_neg_one {d : ℤ} (hd : 0 < d) {z : ℤ√d}
    (hnorm : z.norm = -1) :
    (0 < z.re ∧ 0 < z.im) ↔ 1 < zsqrtdRealEmb hd z := by
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  constructor
  · rintro ⟨hre, him⟩
    rw [zsqrtdRealEmb_apply]
    have hre1 : (1 : ℝ) ≤ (z.re : ℝ) := by exact_mod_cast hre
    have him1 : (1 : ℝ) ≤ (z.im : ℝ) := by exact_mod_cast him
    have hprod : 0 < (z.im : ℝ) * Real.sqrt d := mul_pos (by linarith) hsqrt_pos
    linarith
  · intro hgt
    have hprod : zsqrtdRealEmb hd z * zsqrtdRealEmb hd (star z) = -1 := by
      rw [zsqrtdRealEmb_mul_star, hnorm, Int.cast_neg, Int.cast_one]
    have hstar_lt : zsqrtdRealEmb hd (star z) < 0 := by nlinarith
    have hstar_gt : -1 < zsqrtdRealEmb hd (star z) := by nlinarith
    have hsum :
        zsqrtdRealEmb hd z + zsqrtdRealEmb hd (star z) = 2 * (z.re : ℝ) := by
      rw [zsqrtdRealEmb_apply, zsqrtdRealEmb_apply, Zsqrtd.re_star, Zsqrtd.im_star]
      push_cast
      ring
    have hdiff :
        zsqrtdRealEmb hd z - zsqrtdRealEmb hd (star z) = 2 * (z.im : ℝ) * Real.sqrt d := by
      rw [zsqrtdRealEmb_apply, zsqrtdRealEmb_apply, Zsqrtd.re_star, Zsqrtd.im_star]
      push_cast
      ring
    have hre_pos : (0 : ℝ) < (z.re : ℝ) := by linarith
    have him_mul_pos : 0 < (z.im : ℝ) * Real.sqrt d := by linarith
    have him_pos : (0 : ℝ) < (z.im : ℝ) := pos_of_mul_pos_left him_mul_pos hsqrt_pos.le
    exact ⟨by exact_mod_cast hre_pos, by exact_mod_cast him_pos⟩

private lemma zsqrtd_im_lt_iff_realEmb_lt_of_norm_neg_one {d : ℤ} (hd : 0 < d) {z₁ z₂ : ℤ√d}
    (h1re : 0 < z₁.re) (h1im : 0 < z₁.im) (h1n : z₁.norm = -1)
    (h2re : 0 < z₂.re) (h2im : 0 < z₂.im) (h2n : z₂.norm = -1) :
    z₁.im < z₂.im ↔ zsqrtdRealEmb hd z₁ < zsqrtdRealEmb hd z₂ := by
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hmono : ∀ a b : ℤ√d, 0 < a.re → 0 < a.im → a.norm = -1 →
      0 < b.re → 0 < b.im → b.norm = -1 → a.im ≤ b.im →
      zsqrtdRealEmb hd a ≤ zsqrtdRealEmb hd b := by
    intro a b hare haim han hbre hbim hbn hab
    have ha_eq : a.re ^ 2 = d * a.im ^ 2 - 1 := by
      rw [Zsqrtd.norm_def] at han
      nlinarith
    have hb_eq : b.re ^ 2 = d * b.im ^ 2 - 1 := by
      rw [Zsqrtd.norm_def] at hbn
      nlinarith
    have him2 : a.im ^ 2 ≤ b.im ^ 2 := by nlinarith
    have hdim2 : d * a.im ^ 2 ≤ d * b.im ^ 2 := mul_le_mul_of_nonneg_left him2 hd.le
    have hre_le : a.re ≤ b.re := by nlinarith
    rw [zsqrtdRealEmb_apply, zsqrtdRealEmb_apply]
    have hre_r : (a.re : ℝ) ≤ (b.re : ℝ) := by exact_mod_cast hre_le
    have him_r : (a.im : ℝ) ≤ (b.im : ℝ) := by exact_mod_cast hab
    nlinarith
  constructor
  · intro him
    have ha_eq : z₁.re ^ 2 = d * z₁.im ^ 2 - 1 := by
      rw [Zsqrtd.norm_def] at h1n; nlinarith
    have hb_eq : z₂.re ^ 2 = d * z₂.im ^ 2 - 1 := by
      rw [Zsqrtd.norm_def] at h2n; nlinarith
    have him2 : z₁.im ^ 2 < z₂.im ^ 2 := by nlinarith
    have hdim2 : d * z₁.im ^ 2 < d * z₂.im ^ 2 := mul_lt_mul_of_pos_left him2 hd
    have hre_lt : z₁.re < z₂.re := by nlinarith
    rw [zsqrtdRealEmb_apply, zsqrtdRealEmb_apply]
    have hre_r : (z₁.re : ℝ) < (z₂.re : ℝ) := by exact_mod_cast hre_lt
    have him_r : (z₁.im : ℝ) < (z₂.im : ℝ) := by exact_mod_cast him
    nlinarith
  · intro hlt
    by_contra hle
    push Not at hle
    have hge := hmono z₂ z₁ h2re h2im h2n h1re h1im h1n hle
    linarith

private lemma zsqrtd_coe_pell_pow {d : ℤ} (u : Pell.Solution₁ d) (k : ℕ) :
    ((u ^ k : Pell.Solution₁ d) : ℤ√d) = (u : ℤ√d) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((u ^ k * u : Pell.Solution₁ d) : ℤ√d) = (u : ℤ√d) ^ k * (u : ℤ√d)
    rw [← ih]
    rfl

private lemma zsqrtdRealEmb_pell_zpow {d : ℤ} (hd : 0 < d) (u : Pell.Solution₁ d) (n : ℤ) :
    zsqrtdRealEmb hd ((u ^ n : Pell.Solution₁ d) : ℤ√d) =
      (zsqrtdRealEmb hd (u : ℤ√d)) ^ n := by
  have hu_norm : (u : ℤ√d).norm = 1 := by
    rw [Zsqrtd.norm_def]
    have hp := u.prop
    change u.x ^ 2 - d * u.y ^ 2 = 1 at hp
    change (u : ℤ√d).re * (u : ℤ√d).re - d * (u : ℤ√d).im * (u : ℤ√d).im = 1
    have hx : (u : ℤ√d).re = u.x := rfl
    have hy : (u : ℤ√d).im = u.y := rfl
    rw [hx, hy]
    nlinarith
  have hu_inv : zsqrtdRealEmb hd ((u⁻¹ : Pell.Solution₁ d) : ℤ√d) =
      (zsqrtdRealEmb hd (u : ℤ√d))⁻¹ := by
    have h1 :
        zsqrtdRealEmb hd (u : ℤ√d) * zsqrtdRealEmb hd ((u⁻¹ : Pell.Solution₁ d) : ℤ√d) = 1 := by
      have hstar : ((u⁻¹ : Pell.Solution₁ d) : ℤ√d) = star (u : ℤ√d) := rfl
      rw [hstar, zsqrtdRealEmb_mul_star, hu_norm, Int.cast_one]
    exact eq_inv_of_mul_eq_one_right h1
  cases n with
  | ofNat k =>
    have h1 : (u ^ Int.ofNat k : Pell.Solution₁ d) = u ^ k := zpow_natCast u k
    have h2 : (zsqrtdRealEmb hd (u : ℤ√d)) ^ Int.ofNat k = (zsqrtdRealEmb hd (u : ℤ√d)) ^ k :=
      zpow_natCast _ k
    rw [h1, h2, zsqrtd_coe_pell_pow, map_pow]
  | negSucc k =>
    have h1 : (u ^ Int.negSucc k : Pell.Solution₁ d) = (u⁻¹) ^ (k + 1) := by
      rw [zpow_negSucc, inv_pow]
    have h2 :
        (zsqrtdRealEmb hd (u : ℤ√d)) ^ Int.negSucc k =
          ((zsqrtdRealEmb hd (u : ℤ√d))⁻¹) ^ (k + 1) := by
      rw [zpow_negSucc, inv_pow]
    rw [h1, h2, zsqrtd_coe_pell_pow, map_pow, hu_inv]

/-- **Negative Pell Square Dichotomy**: for nonsquare `d > 0` and fundamental Pell solution `ε₁`,
the negative Pell equation `x² - d y² = -1` is solvable in integers if and only if `ε₁` is the
square of a positive norm-`-1` element `z₀ ∈ ℤ√d`. -/
theorem negativePell_solvable_iff_fundamental_isSquare {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    {ε₁ : Pell.Solution₁ d} (hfund : Pell.IsFundamental ε₁) :
    (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ↔
      ∃ z₀ : ℤ√d, 0 < z₀.re ∧ 0 < z₀.im ∧ z₀.norm = -1 ∧ z₀ ^ 2 = (ε₁ : ℤ√d) := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0] at hxy
      nlinarith [sq_nonneg x]
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0] at hxy
      have hd1 : d * y ^ 2 = 1 := by linarith
      have hd_eq : d = 1 := by
        have hy2 : 1 ≤ y ^ 2 := sq_pos_of_ne_zero hy_ne
        nlinarith
      exact hns ⟨1, by omega⟩
    have hex_nat : ∃ n : ℕ, 0 < n ∧ ∃ a : ℤ, 0 < a ∧ a ^ 2 - d * (n : ℤ) ^ 2 = -1 := by
      refine ⟨y.natAbs, Int.natAbs_pos.mpr hy_ne, |x|, abs_pos.mpr hx_ne, ?_⟩
      have hy_sq : ((y.natAbs : ℤ) ^ 2) = y ^ 2 := Int.natAbs_sq y
      rw [sq_abs, hy_sq]
      exact hxy
    classical
    let n₀ : ℕ := Nat.find hex_nat
    have hn₀_spec := Nat.find_spec hex_nat
    obtain ⟨x₀, hx₀_pos, hnorm₀⟩ := hn₀_spec.2
    let z₀ : ℤ√d := ⟨x₀, (n₀ : ℤ)⟩
    have hz₀_re : 0 < z₀.re := hx₀_pos
    have hz₀_im : 0 < z₀.im := Nat.cast_pos.mpr hn₀_spec.1
    have hz₀_norm : z₀.norm = -1 := by
      rw [Zsqrtd.norm_def]
      change x₀ * x₀ - d * (n₀ : ℤ) * (n₀ : ℤ) = -1
      nlinarith
    have hz₀_min : ∀ w : ℤ√d, 0 < w.re → 0 < w.im → w.norm = -1 → z₀.im ≤ w.im := by
      intro w hwre hwim hwn
      have hwn' : w.re ^ 2 - d * ((w.im.toNat : ℤ)) ^ 2 = -1 := by
        have hwcast : (w.im.toNat : ℤ) = w.im := Int.toNat_of_nonneg hwim.le
        rw [hwcast]
        rw [Zsqrtd.norm_def] at hwn
        nlinarith
      have hw_pos_nat : 0 < w.im.toNat := by omega
      have hle_nat : n₀ ≤ w.im.toNat :=
        Nat.find_min' hex_nat ⟨hw_pos_nat, w.re, hwre, hwn'⟩
      change (n₀ : ℤ) ≤ w.im
      omega
    have hε_gt1 : 1 < zsqrtdRealEmb hd (ε₁ : ℤ√d) := by
      rw [zsqrtdRealEmb_apply]
      have hx : (1 : ℝ) < ((ε₁ : ℤ√d).re : ℝ) := by exact_mod_cast hfund.1
      have hy : (0 : ℝ) ≤ ((ε₁ : ℤ√d).im : ℝ) * Real.sqrt d :=
        mul_nonneg (by exact_mod_cast hfund.2.1.le) (Real.sqrt_nonneg _)
      linarith
    have hz₀_gt1 : 1 < zsqrtdRealEmb hd z₀ :=
      (zsqrtd_pos_iff_one_lt_realEmb_of_norm_neg_one hd hz₀_norm).mp ⟨hz₀_re, hz₀_im⟩
    have hε_norm : (ε₁ : ℤ√d).norm = 1 := by
      rw [Zsqrtd.norm_def]
      have hp := ε₁.prop
      change ε₁.x ^ 2 - d * ε₁.y ^ 2 = 1 at hp
      have hx : (ε₁ : ℤ√d).re = ε₁.x := rfl
      have hy : (ε₁ : ℤ√d).im = ε₁.y := rfl
      rw [hx, hy]
      nlinarith
    have hz₀_lt_ε : zsqrtdRealEmb hd z₀ < zsqrtdRealEmb hd (ε₁ : ℤ√d) := by
      by_contra hnot
      push Not at hnot
      rcases lt_or_eq_of_le hnot with hlt | heq
      · let w : ℤ√d := z₀ * star (ε₁ : ℤ√d)
        have hw_norm : w.norm = -1 := by
          simp [w, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hz₀_norm, hε_norm]
        have hε_star : zsqrtdRealEmb hd (star (ε₁ : ℤ√d)) = (zsqrtdRealEmb hd (ε₁ : ℤ√d))⁻¹ := by
          have h1 : zsqrtdRealEmb hd (ε₁ : ℤ√d) * zsqrtdRealEmb hd (star (ε₁ : ℤ√d)) = 1 := by
            rw [zsqrtdRealEmb_mul_star, hε_norm, Int.cast_one]
          exact eq_inv_of_mul_eq_one_right h1
        have hw_emb : zsqrtdRealEmb hd w = zsqrtdRealEmb hd z₀ / zsqrtdRealEmb hd (ε₁ : ℤ√d) := by
          rw [map_mul, hε_star, div_eq_mul_inv]
        have hw_gt1 : 1 < zsqrtdRealEmb hd w := by
          rw [hw_emb, one_lt_div (by linarith)]
          exact hlt
        have hw_lt : zsqrtdRealEmb hd w < zsqrtdRealEmb hd z₀ := by
          rw [hw_emb, div_lt_iff₀ (by linarith)]
          nlinarith
        have ⟨hwre, hwim⟩ :=
          (zsqrtd_pos_iff_one_lt_realEmb_of_norm_neg_one hd hw_norm).mpr hw_gt1
        have him_lt : w.im < z₀.im :=
          (zsqrtd_im_lt_iff_realEmb_lt_of_norm_neg_one hd hwre hwim hw_norm hz₀_re hz₀_im
            hz₀_norm).mpr hw_lt
        exact (not_le.mpr him_lt) (hz₀_min w hwre hwim hw_norm)
      · have hEqz : (ε₁ : ℤ√d) = z₀ := zsqrtdRealEmb_injective hd hns heq
        have : (ε₁ : ℤ√d).norm = z₀.norm := congrArg Zsqrtd.norm hEqz
        omega
    have hsq_le_ε : zsqrtdRealEmb hd (z₀ ^ 2) ≤ zsqrtdRealEmb hd (ε₁ : ℤ√d) := by
      by_contra hnot
      push Not at hnot
      let w : ℤ√d := -((ε₁ : ℤ√d) * star z₀)
      have hw_norm : w.norm = -1 := by
        simp [w, Zsqrtd.norm_neg, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hz₀_norm, hε_norm]
      have hz_star : zsqrtdRealEmb hd (star z₀) = -(zsqrtdRealEmb hd z₀)⁻¹ := by
        have h1 : zsqrtdRealEmb hd z₀ * zsqrtdRealEmb hd (star z₀) = -1 := by
          rw [zsqrtdRealEmb_mul_star, hz₀_norm, Int.cast_neg, Int.cast_one]
        have hpos : zsqrtdRealEmb hd z₀ ≠ 0 := by linarith
        field_simp [hpos]
        linarith
      have hw_emb : zsqrtdRealEmb hd w = zsqrtdRealEmb hd (ε₁ : ℤ√d) / zsqrtdRealEmb hd z₀ := by
        rw [map_neg, map_mul, hz_star]
        field_simp [show zsqrtdRealEmb hd z₀ ≠ 0 by linarith]
      have hw_gt1 : 1 < zsqrtdRealEmb hd w := by
        rw [hw_emb, one_lt_div (by linarith)]
        exact hz₀_lt_ε
      have hw_lt : zsqrtdRealEmb hd w < zsqrtdRealEmb hd z₀ := by
        rw [hw_emb, div_lt_iff₀ (by linarith)]
        rw [map_pow] at hnot
        nlinarith
      have ⟨hwre, hwim⟩ :=
        (zsqrtd_pos_iff_one_lt_realEmb_of_norm_neg_one hd hw_norm).mpr hw_gt1
      have him_lt : w.im < z₀.im :=
        (zsqrtd_im_lt_iff_realEmb_lt_of_norm_neg_one hd hwre hwim hw_norm hz₀_re hz₀_im
          hz₀_norm).mpr hw_lt
      exact (not_le.mpr him_lt) (hz₀_min w hwre hwim hw_norm)
    have hsq_prop : (z₀ ^ 2).re ^ 2 - d * (z₀ ^ 2).im ^ 2 = 1 := by
      have hn2 : (z₀ ^ 2).norm = 1 := by
        rw [sq, Zsqrtd.norm_mul, hz₀_norm]
        norm_num
      rw [Zsqrtd.norm_def] at hn2
      nlinarith
    let u : Pell.Solution₁ d := Pell.Solution₁.mk (z₀ ^ 2).re (z₀ ^ 2).im hsq_prop
    have hu_coe : (u : ℤ√d) = z₀ ^ 2 := by
      apply Zsqrtd.ext <;> rfl
    have hux : 0 < u.x := by
      change 0 < (z₀ ^ 2).re
      rw [sq, Zsqrtd.re_mul]
      nlinarith
    have huy : 0 < u.y := by
      change 0 < (z₀ ^ 2).im
      rw [sq, Zsqrtd.im_mul]
      nlinarith
    obtain ⟨k, hk⟩ := hfund.eq_pow_of_nonneg hux huy.le
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => simp [hk] at huy
      | succ k' => exact Nat.succ_le_succ (Nat.zero_le _)
    have hε_le_sq : zsqrtdRealEmb hd (ε₁ : ℤ√d) ≤ zsqrtdRealEmb hd (z₀ ^ 2) := by
      rw [← hu_coe, hk, zsqrtd_coe_pell_pow, map_pow]
      calc
        zsqrtdRealEmb hd (ε₁ : ℤ√d) = (zsqrtdRealEmb hd (ε₁ : ℤ√d)) ^ 1 := (pow_one _).symm
        _ ≤ (zsqrtdRealEmb hd (ε₁ : ℤ√d)) ^ k :=
          pow_le_pow_right₀ hε_gt1.le hk1
    have hEq_emb : zsqrtdRealEmb hd (z₀ ^ 2) = zsqrtdRealEmb hd (ε₁ : ℤ√d) :=
      le_antisymm hsq_le_ε hε_le_sq
    exact ⟨z₀, hz₀_re, hz₀_im, hz₀_norm, zsqrtdRealEmb_injective hd hns hEq_emb⟩
  · rintro ⟨z₀, _, _, hnorm, _⟩
    rw [Zsqrtd.norm_def] at hnorm
    exact ⟨z₀.re, z₀.im, by nlinarith⟩

/-- When the negative Pell equation is solvable with fundamental square root `z₀` of `ε₁`,
the positive solutions `z ∈ ℤ√d` of `z.norm = -1` are precisely the odd powers `z₀^(2m + 1)`. -/
theorem negativePell_allPositive_eq_oddPowers {d : ℤ} (hd : 0 < d)
    {ε₁ : Pell.Solution₁ d} (hfund : Pell.IsFundamental ε₁)
    {z₀ : ℤ√d} (hz₀_re : 0 < z₀.re) (hz₀_im : 0 < z₀.im) (hz₀_norm : z₀.norm = -1)
    (hz₀_sq : z₀ ^ 2 = (ε₁ : ℤ√d)) (z : ℤ√d) :
    (0 < z.re ∧ 0 < z.im ∧ z.norm = -1) ↔ ∃ m : ℕ, z = z₀ ^ (2 * m + 1) := by
  have hz₀_gt1 : 1 < zsqrtdRealEmb hd z₀ :=
    (zsqrtd_pos_iff_one_lt_realEmb_of_norm_neg_one hd hz₀_norm).mp ⟨hz₀_re, hz₀_im⟩
  have hε_emb : zsqrtdRealEmb hd (ε₁ : ℤ√d) = (zsqrtdRealEmb hd z₀) ^ 2 := by
    rw [← hz₀_sq, map_pow]
  constructor
  · rintro ⟨hzre, hzim, hznorm⟩
    have hz_gt1 : 1 < zsqrtdRealEmb hd z :=
      (zsqrtd_pos_iff_one_lt_realEmb_of_norm_neg_one hd hznorm).mp ⟨hzre, hzim⟩
    let w : ℤ√d := -(z * star z₀)
    have hw_norm : w.norm = 1 := by
      simp [w, Zsqrtd.norm_neg, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hznorm, hz₀_norm]
    have hw_prop : w.re ^ 2 - d * w.im ^ 2 = 1 := by
      rw [Zsqrtd.norm_def] at hw_norm
      nlinarith
    let u : Pell.Solution₁ d := Pell.Solution₁.mk w.re w.im hw_prop
    have hu_coe : (u : ℤ√d) = w := by apply Zsqrtd.ext <;> rfl
    have hw_mul : w * z₀ = z := by
      have hstar_mul : star z₀ * z₀ = (-1 : ℤ√d) := by
        rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj, hz₀_norm, Int.cast_neg, Int.cast_one]
      calc
        w * z₀ = -(z * (star z₀ * z₀)) := by simp [w, mul_assoc]
        _ = -(z * (-1 : ℤ√d)) := by rw [hstar_mul]
        _ = z := by ring
    have hz_star : zsqrtdRealEmb hd (star z₀) = -(zsqrtdRealEmb hd z₀)⁻¹ := by
      have h1 : zsqrtdRealEmb hd z₀ * zsqrtdRealEmb hd (star z₀) = -1 := by
        rw [zsqrtdRealEmb_mul_star, hz₀_norm, Int.cast_neg, Int.cast_one]
      have hpos : zsqrtdRealEmb hd z₀ ≠ 0 := by linarith
      field_simp [hpos]
      linarith
    have hw_emb_pos : 0 < zsqrtdRealEmb hd w := by
      have hw_emb : zsqrtdRealEmb hd w = zsqrtdRealEmb hd z / zsqrtdRealEmb hd z₀ := by
        rw [map_neg, map_mul, hz_star]
        field_simp [show zsqrtdRealEmb hd z₀ ≠ 0 by linarith]
      rw [hw_emb]
      exact div_pos (by linarith) (by linarith)
    obtain ⟨n, hn | hn⟩ := hfund.eq_zpow_or_neg_zpow u
    · have hn_nonneg : 0 ≤ n := by
        by_contra hlt
        push Not at hlt
        have hn_le : n ≤ -1 := by omega
        have hε_gt1 : 1 < zsqrtdRealEmb hd (ε₁ : ℤ√d) := by
          rw [hε_emb]
          nlinarith
        have hpow_le :
            (zsqrtdRealEmb hd (ε₁ : ℤ√d)) ^ n ≤ (zsqrtdRealEmb hd (ε₁ : ℤ√d)) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ hε_gt1.le hn_le
        have hw_eq : zsqrtdRealEmb hd w = (zsqrtdRealEmb hd (ε₁ : ℤ√d)) ^ n := by
          rw [← hu_coe, hn, zsqrtdRealEmb_pell_zpow]
        have hz_eq : zsqrtdRealEmb hd z = zsqrtdRealEmb hd w * zsqrtdRealEmb hd z₀ := by
          rw [← hw_mul, map_mul]
        have hε_inv :
            (zsqrtdRealEmb hd (ε₁ : ℤ√d)) ^ (-1 : ℤ) * zsqrtdRealEmb hd z₀ =
              (zsqrtdRealEmb hd z₀)⁻¹ := by
          rw [zpow_neg_one, hε_emb]
          field_simp [show zsqrtdRealEmb hd z₀ ≠ 0 by linarith]
        have hinv_lt1 : (zsqrtdRealEmb hd z₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz₀_gt1
        have hz_le : zsqrtdRealEmb hd z ≤ (zsqrtdRealEmb hd z₀)⁻¹ := by
          rw [hz_eq, hw_eq, ← hε_inv]
          exact mul_le_mul_of_nonneg_right hpow_le (by linarith)
        linarith
      lift n to ℕ using hn_nonneg
      refine ⟨n, ?_⟩
      have hu_eq : w = (ε₁ : ℤ√d) ^ n := by
        rw [← hu_coe, hn, zpow_natCast, zsqrtd_coe_pell_pow]
      calc
        z = w * z₀ := hw_mul.symm
        _ = (ε₁ : ℤ√d) ^ n * z₀ := by rw [hu_eq]
        _ = (z₀ ^ 2) ^ n * z₀ := by rw [← hz₀_sq]
        _ = z₀ ^ (2 * n + 1) := by rw [← pow_mul, pow_succ]
    · exfalso
      have hneg_emb : zsqrtdRealEmb hd w = -((zsqrtdRealEmb hd (ε₁ : ℤ√d)) ^ n) := by
        have hcoe_neg :
            ((-ε₁ ^ n : Pell.Solution₁ d) : ℤ√d) = -((ε₁ ^ n : Pell.Solution₁ d) : ℤ√d) :=
          rfl
        rw [← hu_coe, hn, hcoe_neg, map_neg, zsqrtdRealEmb_pell_zpow]
      have hpow_pos : 0 < (zsqrtdRealEmb hd (ε₁ : ℤ√d)) ^ n := by
        rw [hε_emb]
        exact zpow_pos (by positivity) n
      linarith
  · rintro ⟨m, rfl⟩
    have hnorm_odd : (z₀ ^ (2 * m + 1)).norm = -1 := by
      have hhom : (z₀ ^ (2 * m + 1)).norm = z₀.norm ^ (2 * m + 1) :=
        Zsqrtd.normMonoidHom.map_pow z₀ (2 * m + 1)
      rw [hhom, hz₀_norm, pow_succ, pow_mul]
      norm_num
    have hemb_gt1 : 1 < zsqrtdRealEmb hd (z₀ ^ (2 * m + 1)) := by
      rw [map_pow]
      exact one_lt_pow₀ hz₀_gt1 (Nat.succ_ne_zero (2 * m))
    have ⟨hre, him⟩ :=
      (zsqrtd_pos_iff_one_lt_realEmb_of_norm_neg_one hd hnorm_odd).mpr hemb_gt1
    exact ⟨hre, him, hnorm_odd⟩

/-- Uniqueness of the odd-power exponent in `negativePell_allPositive_eq_oddPowers`. -/
theorem negativePell_allPositive_unique_oddPower {d : ℤ} (hd : 0 < d)
    {ε₁ : Pell.Solution₁ d} (hfund : Pell.IsFundamental ε₁)
    {z₀ : ℤ√d} (hz₀_re : 0 < z₀.re) (hz₀_im : 0 < z₀.im) (hz₀_norm : z₀.norm = -1)
    (hz₀_sq : z₀ ^ 2 = (ε₁ : ℤ√d)) {z : ℤ√d} (hz_re : 0 < z.re) (hz_im : 0 < z.im)
    (hz_norm : z.norm = -1) :
    ∃! m : ℕ, z = z₀ ^ (2 * m + 1) := by
  obtain ⟨m, rfl⟩ :=
    (negativePell_allPositive_eq_oddPowers hd hfund hz₀_re hz₀_im hz₀_norm hz₀_sq z).mp
      ⟨hz_re, hz_im, hz_norm⟩
  refine ⟨m, rfl, ?_⟩
  intro m' hm'
  have hz₀_gt1 : 1 < zsqrtdRealEmb hd z₀ :=
    (zsqrtd_pos_iff_one_lt_realEmb_of_norm_neg_one hd hz₀_norm).mp ⟨hz₀_re, hz₀_im⟩
  have hemb :
      (zsqrtdRealEmb hd z₀) ^ (2 * m + 1) = (zsqrtdRealEmb hd z₀) ^ (2 * m' + 1) := by
    rw [← map_pow, ← map_pow, hm']
  have hexp : 2 * m + 1 = 2 * m' + 1 :=
    (pow_right_strictMono₀ hz₀_gt1).injective hemb
  omega

/-! ## Section 4: Complete Two-Way Lucas–Lehmer Primality Theorem via `(ℤ/qℤ)[√3]` -/

/-- The Lucas–Lehmer integer sequence `s₀ = 4`, `s_{n+1} = s_n² - 2`. -/
abbrev lucasLehmerSeq : ℕ → ℤ := LucasLehmer.s

theorem lucasLehmerSeq_zero : lucasLehmerSeq 0 = 4 :=
  rfl

theorem lucasLehmerSeq_succ (n : ℕ) : lucasLehmerSeq (n + 1) = lucasLehmerSeq n ^ 2 - 2 :=
  rfl

/-- Canonical ring isomorphism identifying `QuadraticAlgebra (ZMod q) 3 0` (i.e. `(ℤ/qℤ)[√3]`)
with Mathlib's `LucasLehmer.X q`. -/
def quadraticModRingEquivLucasLehmerX (q : ℕ) :
    QuadraticAlgebra (ZMod q) 3 0 ≃+* LucasLehmer.X q where
  toFun z := (z.re, z.im)
  invFun x := ⟨x.1, x.2⟩
  left_inv z := by
    cases z
    rfl
  right_inv x := by
    apply LucasLehmer.X.ext <;> rfl
  map_mul' z w := by
    let x : LucasLehmer.X q := (z.re, z.im)
    let y : LucasLehmer.X q := (w.re, w.im)
    apply LucasLehmer.X.ext
    · change (z * w).re = (x * y).1
      rw [LucasLehmer.X.mul_fst, QuadraticAlgebra.re_mul]
    · change (z * w).im = (x * y).2
      rw [LucasLehmer.X.mul_snd, QuadraticAlgebra.im_mul]
      dsimp only [x, y]
      ring
  map_add' z w := by
    apply LucasLehmer.X.ext <;> rfl

@[simp, grind =]
theorem quadraticModRingEquivLucasLehmerX_apply_fst (q : ℕ) (z : QuadraticAlgebra (ZMod q) 3 0) :
    (quadraticModRingEquivLucasLehmerX q z).1 = z.re := by
  rfl

@[simp, grind =]
theorem quadraticModRingEquivLucasLehmerX_apply_snd (q : ℕ) (z : QuadraticAlgebra (ZMod q) 3 0) :
    (quadraticModRingEquivLucasLehmerX q z).2 = z.im := by
  rfl

@[simp, grind =]
theorem quadraticModRingEquivLucasLehmerX_symm_apply_re (q : ℕ) (x : LucasLehmer.X q) :
    ((quadraticModRingEquivLucasLehmerX q).symm x).re = x.1 := by
  rfl

@[simp, grind =]
theorem quadraticModRingEquivLucasLehmerX_symm_apply_im (q : ℕ) (x : LucasLehmer.X q) :
    ((quadraticModRingEquivLucasLehmerX q).symm x).im = x.2 := by
  rfl

/-- Explicit norm formula `N(a + b √3) = a² - 3 b²` in `QuadraticAlgebra (ZMod q) 3 0`. -/
theorem quadraticMod_norm_eq (q : ℕ) (z : QuadraticAlgebra (ZMod q) 3 0) :
    z.norm = z.re ^ 2 - 3 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- The element `2 + √3` is a unit in `QuadraticAlgebra (ZMod q) 3 0` with inverse `2 - √3`,
and maps under `quadraticModRingEquivLucasLehmerX q` to `LucasLehmer.X.ω`. -/
theorem lucasLehmer_omega_isUnit (q : ℕ) :
    IsUnit (LucasLehmer.X.ω : LucasLehmer.X q) ∧
      (LucasLehmer.X.ω : LucasLehmer.X q) * LucasLehmer.X.ωb = 1 ∧
      quadraticModRingEquivLucasLehmerX q ⟨2, 1⟩ = LucasLehmer.X.ω ∧
      quadraticModRingEquivLucasLehmerX q ⟨2, -1⟩ = LucasLehmer.X.ωb := by
  refine ⟨⟨⟨LucasLehmer.X.ω, LucasLehmer.X.ωb, LucasLehmer.X.ω_mul_ωb,
      LucasLehmer.X.ωb_mul_ω⟩, rfl⟩,
    LucasLehmer.X.ω_mul_ωb, ?_, ?_⟩
  · apply LucasLehmer.X.ext <;> rfl
  · apply LucasLehmer.X.ext <;> rfl

/-- Closed-form trace formula for the Lucas–Lehmer sequence in `LucasLehmer.X q`:
`s_k = ω^(2^k) + ω̄^(2^k)`. -/
theorem lucasLehmerSeq_closed_form_X (q k : ℕ) :
    (lucasLehmerSeq k : LucasLehmer.X q) =
      (LucasLehmer.X.ω : LucasLehmer.X q) ^ 2 ^ k +
        (LucasLehmer.X.ωb : LucasLehmer.X q) ^ 2 ^ k :=
  LucasLehmer.X.closed_form k

private lemma lucasLehmerResidue_eq_zero_iff_dvd {p : ℕ} (hp : 2 ≤ p) :
    LucasLehmer.lucasLehmerResidue p = 0 ↔ ((2 ^ p - 1 : ℤ) ∣ lucasLehmerSeq (p - 2)) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hsub : p' + 2 - 2 = p' := Nat.add_sub_cancel p' 2
  have hcast : ((2 ^ (p' + 2) - 1 : ℕ) : ℤ) = (2 ^ (p' + 2) - 1 : ℤ) := by
    have h1 : 1 ≤ 2 ^ (p' + 2) := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]
    simp
  rw [LucasLehmer.lucasLehmerResidue, hsub, LucasLehmer.sZMod_eq_s,
    ZMod.intCast_zmod_eq_zero_iff_dvd, hcast]

/-- If `2 ≤ p` and `2^p - 1 ∣ lucasLehmerSeq (p - 2)`, then the unit `ω = 2 + √3` in
`LucasLehmer.X (q p)` has exact multiplicative order `2^p`. -/
theorem lucasLehmer_omega_order_eq_two_pow {p : ℕ} (hp : 2 ≤ p)
    (hdvd : (2 ^ p - 1 : ℤ) ∣ lucasLehmerSeq (p - 2)) :
    orderOf (LucasLehmer.ωUnit p) = 2 ^ p := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hres : LucasLehmer.lucasLehmerResidue (p' + 2) = 0 :=
    (lucasLehmerResidue_eq_zero_iff_dvd (by omega)).mpr hdvd
  exact LucasLehmer.order_ω p' hres

/-- **Complete Two-Way Lucas–Lehmer Primality Theorem**: for every odd prime `p`, the Mersenne
number `2^p - 1` is prime if and only if `2^p - 1` divides `lucasLehmerSeq (p - 2)`. -/
theorem lucasLehmer_mersennePrime_iff {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    (2 ^ p - 1).Prime ↔ ((2 ^ p - 1 : ℤ) ∣ lucasLehmerSeq (p - 2)) := by
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hmers : mersenne p = 2 ^ p - 1 := rfl
  rw [← hmers, ← lucasLehmerResidue_eq_zero_iff_dvd (by omega)]
  exact ⟨lucas_lehmer_necessity p hp3, lucas_lehmer_sufficiency p (by omega)⟩

/-! ## Section 5: Concrete Non-Degenerate Witnesses -/

/-- Witness for `d = 2`: `ε₁ = (3, 2)` is the fundamental Pell solution, equals `(1 + √2)²`, and
the negative Pell equation `x² - 2 y² = -1` is solvable. -/
theorem pell_d2_negative_witness :
    ∃ ε₁ : Pell.Solution₁ 2, Pell.IsFundamental ε₁ ∧ ε₁.x = 3 ∧ ε₁.y = 2 ∧
      (⟨1, 1⟩ : ℤ√2) ^ 2 = (ε₁ : ℤ√2) ∧ (⟨1, 1⟩ : ℤ√2).norm = -1 ∧
      (∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = -1) := by
  let ε₁ : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)
  have hfund : Pell.IsFundamental ε₁ := by
    refine ⟨by norm_num [ε₁], by norm_num [ε₁], ?_⟩
    intro b hb
    have hbp := b.prop
    have hbx_ne2 : b.x ≠ 2 := by
      intro hx2
      rw [hx2] at hbp
      omega
    change (3 : ℤ) ≤ b.x
    omega
  refine ⟨ε₁, hfund, rfl, rfl, ?_, ?_, ⟨1, 1, by norm_num⟩⟩
  · apply Zsqrtd.ext <;> decide
  · decide

/-- Witness for `d = 3`: `ε₁ = (2, 1)` is the fundamental Pell solution, and the negative Pell
equation `x² - 3 y² = -1` has no integer solution. -/
theorem pell_d3_negative_obstruction_witness :
    ∃ ε₁ : Pell.Solution₁ 3, Pell.IsFundamental ε₁ ∧ ε₁.x = 2 ∧ ε₁.y = 1 ∧
      ¬ (∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = -1) := by
  let ε₁ : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by norm_num)
  have hfund : Pell.IsFundamental ε₁ := by
    refine ⟨by norm_num [ε₁], by norm_num [ε₁], ?_⟩
    intro b hb
    change (2 : ℤ) ≤ b.x
    omega
  exact ⟨ε₁, hfund, rfl, rfl, negativePell_not_solvable_of_mod_four (by norm_num)⟩

/-- Witness for `d = 5`: `ε₁ = (9, 4)` is the fundamental Pell solution, equals `(2 + √5)²`, and
the negative Pell equation `x² - 5 y² = -1` is solvable. -/
theorem pell_d5_negative_witness :
    ∃ ε₁ : Pell.Solution₁ 5, Pell.IsFundamental ε₁ ∧ ε₁.x = 9 ∧ ε₁.y = 4 ∧
      (⟨2, 1⟩ : ℤ√5) ^ 2 = (ε₁ : ℤ√5) ∧ (⟨2, 1⟩ : ℤ√5).norm = -1 ∧
      (∃ x y : ℤ, x ^ 2 - 5 * y ^ 2 = -1) := by
  let ε₁ : Pell.Solution₁ 5 := Pell.Solution₁.mk 9 4 (by norm_num)
  have hfund : Pell.IsFundamental ε₁ := by
    refine ⟨by norm_num [ε₁], by norm_num [ε₁], ?_⟩
    intro b hb
    have hbp := b.prop
    have hy4 : b.y ^ 2 % 4 = b.y % 2 := Int.sq_emod_four b.y
    by_contra hlt
    push Not at hlt
    have hcases :
        b.x = 2 ∨ b.x = 3 ∨ b.x = 4 ∨ b.x = 5 ∨ b.x = 6 ∨ b.x = 7 ∨ b.x = 8 := by
      change b.x < 9 at hlt
      omega
    rcases hcases with hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at hbp <;> omega
  refine ⟨ε₁, hfund, rfl, rfl, ?_, ?_, ⟨2, 1, by norm_num⟩⟩
  · apply Zsqrtd.ext <;> decide
  · decide

/-- Witness for `d = 7`: `ε₁ = (8, 3)` is the fundamental Pell solution, and the negative Pell
equation `x² - 7 y² = -1` has no integer solution. -/
theorem pell_d7_negative_obstruction_witness :
    ∃ ε₁ : Pell.Solution₁ 7, Pell.IsFundamental ε₁ ∧ ε₁.x = 8 ∧ ε₁.y = 3 ∧
      ¬ (∃ x y : ℤ, x ^ 2 - 7 * y ^ 2 = -1) := by
  let ε₁ : Pell.Solution₁ 7 := Pell.Solution₁.mk 8 3 (by norm_num)
  have hfund : Pell.IsFundamental ε₁ := by
    refine ⟨by norm_num [ε₁], by norm_num [ε₁], ?_⟩
    intro b hb
    have hbp := b.prop
    by_contra hlt
    push Not at hlt
    have hcases : b.x = 2 ∨ b.x = 3 ∨ b.x = 4 ∨ b.x = 5 ∨ b.x = 6 ∨ b.x = 7 := by
      change b.x < 8 at hlt
      omega
    rcases hcases with hx | hx | hx | hx | hx | hx
    · rw [hx] at hbp; omega
    · rw [hx] at hbp; omega
    · rw [hx] at hbp; omega
    · rw [hx] at hbp; omega
    · rw [hx] at hbp
      have hy5 : b.y ^ 2 = 5 := by omega
      have htrich : b.y ≤ -3 ∨ b.y = -2 ∨ b.y = -1 ∨ b.y = 0 ∨ b.y = 1 ∨ b.y = 2 ∨ 3 ≤ b.y := by
        omega
      rcases htrich with h | h | h | h | h | h | h <;> nlinarith
    · rw [hx] at hbp; omega
  exact ⟨ε₁, hfund, rfl, rfl, negativePell_not_solvable_of_mod_four (by norm_num)⟩

/-- Concrete Mersenne prime, composite, and boundary witnesses for the Lucas–Lehmer test:
`M₃ = 7`, `M₅ = 31`, `M₇ = 127` are prime and satisfy the divisibility criterion, `M₁₁ = 2047`
is composite (`23 * 89`) and fails the criterion, while the even boundary `p = 2` gives prime
`M₂ = 3` with `3 ∤ s₀ = 4`. -/
theorem lucasLehmer_mersenne_primes_and_composite_witness :
    ((2 ^ 3 - 1).Prime ∧ ((2 ^ 3 - 1 : ℤ) ∣ lucasLehmerSeq 1)) ∧
    ((2 ^ 5 - 1).Prime ∧ ((2 ^ 5 - 1 : ℤ) ∣ lucasLehmerSeq 3)) ∧
    ((2 ^ 7 - 1).Prime ∧ ((2 ^ 7 - 1 : ℤ) ∣ lucasLehmerSeq 5)) ∧
    (¬ (2 ^ 11 - 1).Prime ∧ 2 ^ 11 - 1 = 23 * 89 ∧
      ¬ ((2 ^ 11 - 1 : ℤ) ∣ lucasLehmerSeq 9)) ∧
    ((2 ^ 2 - 1).Prime ∧ ¬ ((2 ^ 2 - 1 : ℤ) ∣ lucasLehmerSeq 0)) := by
  have h3d : (2 ^ 3 - 1 : ℤ) ∣ lucasLehmerSeq 1 := by
    norm_num [lucasLehmerSeq_succ, lucasLehmerSeq_zero]
  have h5d : (2 ^ 5 - 1 : ℤ) ∣ lucasLehmerSeq 3 := by
    norm_num [lucasLehmerSeq_succ, lucasLehmerSeq_zero]
  have h7d : (2 ^ 7 - 1 : ℤ) ∣ lucasLehmerSeq 5 := by
    norm_num [lucasLehmerSeq_succ, lucasLehmerSeq_zero]
  have h11_not_prime : ¬ (2 ^ 11 - 1).Prime := by
    have hfac : 2 ^ 11 - 1 = 23 * 89 := by norm_num
    rw [hfac]
    exact Nat.not_prime_mul (by decide) (by decide)
  have h11_not_dvd : ¬ ((2 ^ 11 - 1 : ℤ) ∣ lucasLehmerSeq 9) := by
    intro hdvd
    exact h11_not_prime
      ((lucasLehmer_mersennePrime_iff (by decide : Nat.Prime 11) (by decide)).mpr hdvd)
  have h2_not_dvd : ¬ ((2 ^ 2 - 1 : ℤ) ∣ lucasLehmerSeq 0) := by
    norm_num [lucasLehmerSeq_zero]
  refine ⟨⟨(lucasLehmer_mersennePrime_iff (by decide : Nat.Prime 3) (by decide)).mpr h3d, h3d⟩,
    ⟨(lucasLehmer_mersennePrime_iff (by decide : Nat.Prime 5) (by decide)).mpr h5d, h5d⟩,
    ⟨(lucasLehmer_mersennePrime_iff (by decide : Nat.Prime 7) (by decide)).mpr h7d, h7d⟩,
    ⟨h11_not_prime, by norm_num, h11_not_dvd⟩,
    ⟨by decide, h2_not_dvd⟩⟩

end NumberTheory.PlunneckePellKubilius
