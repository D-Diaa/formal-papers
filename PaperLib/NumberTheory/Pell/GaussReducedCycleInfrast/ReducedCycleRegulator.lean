/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Pell.GaussReducedCycleInfrast.GaloisCyclePeriods

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reduced Quadratic Irrational Cycles, Negative Pell Criterion, and Schur's Period Bound

Establishes Galois's characterization of purely periodic continued fractions, the negative Pell
odd-period criterion, Shanks infrastructure regulator additivity along the principal cycle of `√d`,
and an elementary proof of Schur's upper bound `ℓ(√d) ≤ √d (2 + log d) ≤ 2 √d log(4 d)` together
with the regulator-distance sandwich for every positive nonsquare integer `d` (including
non-squarefree `d`), accompanied by concrete cycle checks for `d = 2, 3, 7, 12`. All results
are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.Pell.galoisTheorem_purelyPeriodic_iff_reducedQuad`: Galois's theorem
  characterizing pure periodicity of a real quadratic irrational via `1 < α` and `-1 < α' < 0`.
* `PaperLib.NumberTheory.Pell.negativePellSolvable_iff_oddCFPeriod`: solvability of
  `x ^ 2 - d * y ^ 2 = -1` iff `sqrtCFPeriod d` is odd.
* `PaperLib.NumberTheory.Pell.shanksDistance_sqrt_add_floor_regulator_additivity`: Shanks
  infrastructure regulator additivity and half-regulator parity law along the cycle of `√d + ⌊√d⌋`.
* `PaperLib.NumberTheory.Pell.sqrtCFPeriod_le_sqrt_mul_two_add_log`: elementary Schur period bound
  `sqrtCFPeriod d ≤ √d * (2 + log d)` for arbitrary positive nonsquare `d`.
* `PaperLib.NumberTheory.Pell.pellFundamentalUnit_cfPeriod_schurBound`: Schur period bound
  `2 * √d * log (4 * d)` and regulator-distance sandwich.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), 2nd ed., Graduate Texts in Mathematics 84, Springer-Verlag, New York, Ch. 17, §17.5,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford
  University Press, Ch. X, ISBN 978-0-19-921986-5.
* [H. S. Wall, *Analytic Theory of Continued Fractions*][wall2018analytic] (2018), Dover
  Publications, ISBN 9780486830445.
-/

public section

namespace PaperLib.NumberTheory.Pell

/-! ### Section 1: Galois's Theorem, Negative Pell Criterion, and Shanks Regulator Additivity -/

/-- **Galois's theorem**: a real quadratic irrational `α` has a purely periodic regular continued
fraction if and only if `1 < α` and `-1 < hα.conj < 0`. -/
theorem galoisTheorem_purelyPeriodic_iff_reducedQuad {α : ℝ}
    (hα : Real.IsQuadraticIrrational α) :
    Real.IsPurelyPeriodic α ↔ 1 < α ∧ -1 < hα.conj ∧ hα.conj < 0 :=
  Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo hα

private lemma two_le_of_pos_not_isSquare {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) : 2 ≤ d := by
  by_contra hlt; have hd1 : d = 1 := by omega
  rw [hd1] at hns; exact hns ⟨1, (one_mul 1).symm⟩

/-- **Negative Pell odd-period criterion**: for nonsquare `d > 0`, `x ^ 2 - d * y ^ 2 = -1` has an
integer solution if and only if `sqrtCFPeriod d` is odd. -/
theorem negativePellSolvable_iff_oddCFPeriod {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ↔ Odd (sqrtCFPeriod d) := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hy0 : y ≠ 0 := fun hyz ↦ by rw [hyz] at hxy; nlinarith [sq_nonneg x]
    have hx0 : x ≠ 0 := fun hxz ↦ by
      rw [hxz] at hxy; have hd2 := two_le_of_pos_not_isSquare hd hns
      nlinarith [sq_nonneg y, show (1 : ℤ) ≤ y ^ 2 by nlinarith]
    have hsol_abs : ((x.natAbs : ℤ) ^ 2 - d * (y.natAbs : ℤ) ^ 2 = 1 ∨
        (x.natAbs : ℤ) ^ 2 - d * (y.natAbs : ℤ) ^ 2 = -1) := by
      right; rwa [Int.natAbs_sq, Int.natAbs_sq]
    obtain ⟨k, hk, hx_eq, hy_eq⟩ := (signedPell_pos_iff_convergent_period_multiple hd hns
      (by omega : (0 : ℤ) < (x.natAbs : ℤ)) (by omega : (0 : ℤ) < (y.natAbs : ℤ))).mp hsol_abs
    have hpow := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns hk
    rw [← hx_eq, ← hy_eq, Int.natAbs_sq, Int.natAbs_sq, hxy] at hpow
    have hodd_kL : Odd (k * sqrtCFPeriod d) := by
      by_contra hne; rw [(Nat.not_odd_iff_even.mp hne).neg_one_pow] at hpow; omega
    exact (Nat.odd_mul.mp hodd_kL).2
  · intro hodd
    have hpow := convergent_sqrt_sq_sub_eq_neg_one_pow hd hns (k := 1) le_rfl
    rw [one_mul, hodd.neg_one_pow] at hpow; exact ⟨_, _, hpow⟩

/-- **Shanks distance regulator additivity** along the reduced cycle of `ω = √d + ⌊√d⌋`:
Shanks distance is additive across cycle steps and linear in period multiples, equals the
fundamental Pell regulator `log ε₁` when `sqrtCFPeriod d` is even, and equals `(1 / 2) log ε₁`
(so two periods give `log ε₁`) when `sqrtCFPeriod d` is odd. -/
theorem shanksDistance_sqrt_add_floor_regulator_additivity {d : ℤ} (hd : 0 < d)
    (hns : ¬ IsSquare d) :
    let ω := Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)
    let L := sqrtCFPeriod d
    let R := Real.log (pellRealVal d (fundamentalPellSolution hd hns))
    (∀ m n : ℕ, shanksDistance ω (m + n) =
        shanksDistance ω m + shanksDistance (Dynamics.cfIter ω m) n) ∧
      (∀ m : ℕ, shanksDistance ω (m * L) = (m : ℝ) * shanksDistance ω L) ∧
      (Even L → shanksDistance ω L = R) ∧
      (Odd L → 2 * shanksDistance ω L = R ∧ shanksDistance ω (2 * L) = R) := by
  intro ω L R; have hper := isPurelyPeriodicWith_sqrt_add_floor hd hns
  have hpu := periodUnit_sqrt_add_floor_eq hd hns
  have hsh := shanksDistance_period_eq_log_periodUnit hper
  refine ⟨fun m n ↦ shanksDistance_add_cycleStep hper.irrational hper.irrational.ne_zero m n,
    fun m ↦ shanksDistance_mul_period hper m, fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · have hfe := fundamentalPellSolution_eq_convergent_evenPeriod hd hns hev
    rw [hsh, hpu]; dsimp only [R]; rw [pellRealVal_def, hfe.1, hfe.2]; push_cast; rfl
  · have hfo := negativePell_fundamentalConvergent_of_oddCFPeriod hd hns hodd
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
    have hval : pellRealVal d (fundamentalPellSolution hd hns) = Real.periodUnit ω L ^ 2 := by
      rw [pellRealVal_def, hfo.2.1, hfo.2.2, hpu]
      push_cast; linear_combination -(Dynamics.convDen (Real.sqrt d) (L - 1) : ℝ) ^ 2 * hsq
    have h2 : 2 * shanksDistance ω L = R := by
      dsimp only [R]; rw [hval, Real.log_pow, hsh]; push_cast; ring
    have h2L := shanksDistance_mul_period hper 2
    rw [Nat.cast_ofNat] at h2L; exact ⟨h2, h2L.trans h2⟩

/-! ### Section 2: Cycle Halving and Primitive Root Counting `rhoPrim` -/

private lemma one_lt_sqrt_int {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    (1 : ℝ) < Real.sqrt (d : ℝ) := by
  have := two_le_of_pos_not_isSquare hd hns
  rw [Real.lt_sqrt zero_le_one]; exact_mod_cast (by omega : 1 < d)

private lemma isPurelyPeriodicWith_cfIter_local {α : ℝ} {N : ℕ}
    (hp : Real.IsPurelyPeriodicWith α N) (k : ℕ) :
    Real.IsPurelyPeriodicWith (Dynamics.cfIter α k) N := by
  rw [Real.isPurelyPeriodicWith_def]
  refine ⟨Dynamics.irrational_cfIter hp.irrational k, hp.period_pos, fun n ↦ ?_⟩
  rw [← Dynamics.cfPartQuot_add, ← Dynamics.cfPartQuot_add, ← add_assoc, hp.period_eq]

private lemma gcd_triple_dvd {g : ℕ} {X Y Z : ℤ}
    (hX : (g : ℤ) ∣ X) (hY : (g : ℤ) ∣ Y) (hZ : (g : ℤ) ∣ Z) :
    g ∣ Int.gcd (Int.gcd X Y) Z := Int.dvd_gcd (Int.ofNat_dvd.mpr (Int.dvd_gcd hX hY)) hZ

private noncomputable def sqrtCyclePQ (d : ℤ) : ℕ → ℤ × ℤ
  | 0 => (⌊Real.sqrt (d : ℝ)⌋, 1)
  | k + 1 =>
    let pq := sqrtCyclePQ d k
    let P' := Dynamics.cfPartQuot (Real.sqrt d + (⌊Real.sqrt (d : ℝ)⌋ : ℝ)) k * pq.2 - pq.1
    (P', (d - P' ^ 2) / pq.2)

private noncomputable def sqrtCycleP (d : ℤ) (k : ℕ) : ℤ := (sqrtCyclePQ d k).1

private noncomputable def sqrtCycleQ (d : ℤ) (k : ℕ) : ℤ := (sqrtCyclePQ d k).2

private noncomputable def sqrtCycleQPred (d : ℤ) : ℕ → ℤ
  | 0 => d - ⌊Real.sqrt (d : ℝ)⌋ ^ 2
  | k + 1 => sqrtCycleQ d k

private lemma sqrtCycle_invariants {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    let ω := Real.sqrt d + (⌊Real.sqrt (d : ℝ)⌋ : ℝ); let N : ℤ := ⌊Real.sqrt (d : ℝ)⌋
    ∀ k : ℕ, 0 < sqrtCycleQ d k ∧ sqrtCycleQ d k ∣ d - sqrtCycleP d k ^ 2 ∧
      Dynamics.cfIter ω k = ((sqrtCycleP d k : ℝ) + Real.sqrt d) / (sqrtCycleQ d k : ℝ) ∧
      sqrtCycleQ d k * sqrtCycleQPred d k = d - sqrtCycleP d k ^ 2 ∧
      (0 < sqrtCycleP d k ∧ sqrtCycleP d k ≤ N) ∧
      (Real.sqrt d - (sqrtCycleP d k : ℝ) < (sqrtCycleQ d k : ℝ) ∧
        (sqrtCycleQ d k : ℝ) < Real.sqrt d + (sqrtCycleP d k : ℝ)) ∧
      Int.gcd (Int.gcd (sqrtCycleQ d k) (2 * sqrtCycleP d k)) (sqrtCycleQPred d k) = 1 := by
  intro ω N k; have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  have hN_pos : (1 : ℤ) ≤ N := Int.le_floor.mpr (by exact_mod_cast (one_lt_sqrt_int hd hns).le)
  have hN_lt : Real.sqrt (d : ℝ) < (N : ℝ) + 1 := Int.lt_floor_add_one _
  have hω_per := isPurelyPeriodicWith_sqrt_add_floor hd hns; induction k with
  | zero =>
    refine ⟨by change (0 : ℤ) < 1; omega, by change (1 : ℤ) ∣ _; exact one_dvd _,
      by change Dynamics.cfIter ω 0 = ((N : ℝ) + Real.sqrt d) / ((1 : ℤ) : ℝ)
         rw [Dynamics.cfIter_zero]; dsimp only [ω]; push_cast; ring,
      by change (1 : ℤ) * (d - N ^ 2) = d - N ^ 2; ring, ⟨by change 0 < N; omega, le_rfl⟩,
      by change Real.sqrt d - (N : ℝ) < ((1 : ℤ) : ℝ) ∧ ((1 : ℤ) : ℝ) < Real.sqrt d + (N : ℝ)
         push_cast; exact ⟨by linarith, by linarith [one_lt_sqrt_int hd hns]⟩,
      by change Int.gcd (Int.gcd 1 (2 * N)) _ = 1; simp [Int.gcd]⟩
  | succ k ih =>
    obtain ⟨hQk, _, hiter, hmul, ⟨_, hPk_le⟩, ⟨hQ_lo, _⟩, hgcd⟩ := ih
    set P := sqrtCycleP d k; set Q := sqrtCycleQ d k; set Qp := sqrtCycleQPred d k
    set a := Dynamics.cfPartQuot ω k; set P' := a * Q - P
    have hdvd_next : d - P' ^ 2 = Q * (Qp + 2 * a * P - a ^ 2 * Q) := by
      dsimp only [P']; linear_combination -hmul
    have hQ'_val : sqrtCycleQ d (k + 1) = Qp + 2 * a * P - a ^ 2 * Q := by
      change (d - P' ^ 2) / Q = _; rw [hdvd_next, Int.mul_ediv_cancel_left _ (by omega)]
    have hmul' : sqrtCycleQ d (k + 1) * sqrtCycleQPred d (k + 1) =
      d - sqrtCycleP d (k + 1) ^ 2 := by
      change sqrtCycleQ d (k + 1) * Q = d - P' ^ 2; rw [hQ'_val]; linear_combination -hdvd_next
    have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQk
    have hfr_pos : 0 < Int.fract (Dynamics.cfIter ω k) :=
      lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ (Dynamics.irrational_cfIter hω_per.irrational k)
        ⟨(⌊Dynamics.cfIter ω k⌋ : ℚ), by
          push_cast; linarith [Int.floor_add_fract (Dynamics.cfIter ω k)]⟩
    have hfr_eq : Int.fract (Dynamics.cfIter ω k) = (Real.sqrt d - (P' : ℝ)) / (Q : ℝ) := by
      rw [Int.fract, ← Dynamics.cfPartQuot_def, hiter]; dsimp only [P']; push_cast
      field_simp [hQ_posR.ne']; ring
    have hP'_lt_sqrt : (P' : ℝ) < Real.sqrt (d : ℝ) := by
      have h1 := mul_pos (hfr_eq ▸ hfr_pos) hQ_posR
      rw [div_mul_cancel₀ _ hQ_posR.ne'] at h1; linarith
    have hneg_lt_P' : -Real.sqrt (d : ℝ) < (P' : ℝ) := by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hω_per.one_le_cfPartQuot k
      have : (P : ℝ) ≤ Real.sqrt (d : ℝ) :=
        (show (P : ℝ) ≤ (N : ℝ) by exact_mod_cast hPk_le).trans (Int.floor_le _)
      have : (P' : ℝ) = (a : ℝ) * (Q : ℝ) - (P : ℝ) := by dsimp only [P']; push_cast; ring
      nlinarith
    have hQ'_pos : 0 < sqrtCycleQ d (k + 1) := by
      have : 0 < d - P' ^ 2 := by
        exact_mod_cast (by nlinarith [hsq] : (0 : ℝ) < (d : ℝ) - (P' : ℝ) ^ 2)
      have : sqrtCycleQ d (k + 1) * Q = d - P' ^ 2 := hmul'; nlinarith
    have hQ'_posR : (0 : ℝ) < (sqrtCycleQ d (k + 1) : ℝ) := by exact_mod_cast hQ'_pos
    have hiter' : Dynamics.cfIter ω (k + 1) =
        ((sqrtCycleP d (k + 1) : ℝ) + Real.sqrt d) / (sqrtCycleQ d (k + 1) : ℝ) := by
      rw [Dynamics.cfIter_succ, hfr_eq, inv_div]; change _ = ((P' : ℝ) + Real.sqrt d) / _
      have hprodR : (sqrtCycleQ d (k + 1) : ℝ) * (Q : ℝ) = (d : ℝ) - (P' : ℝ) ^ 2 := by
        exact_mod_cast (hmul' : sqrtCycleQ d (k + 1) * Q = d - P' ^ 2)
      field_simp [show Real.sqrt d - (P' : ℝ) ≠ 0 by linarith, hQ'_posR.ne']
      linear_combination hprodR - hsq
    have hξ'_per := isPurelyPeriodicWith_cfIter_local hω_per (k + 1)
    have hξ'_qi := Real.IsPurelyPeriodic.isQuadraticIrrational ⟨sqrtCFPeriod d, hξ'_per⟩
    have hξ'_red :=
      (Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo hξ'_qi).mp ⟨sqrtCFPeriod d, hξ'_per⟩
    have hpoly : ((sqrtCycleQ d (k + 1) : ℤ) : ℝ) * Dynamics.cfIter ω (k + 1) ^ 2 +
        ((-2 * sqrtCycleP d (k + 1) : ℤ) : ℝ) * Dynamics.cfIter ω (k + 1) +
        ((-sqrtCycleQPred d (k + 1) : ℤ) : ℝ) = 0 := by
      have hmulR : (sqrtCycleQ d (k + 1) : ℝ) * (sqrtCycleQPred d (k + 1) : ℝ) =
          (d : ℝ) - (sqrtCycleP d (k + 1) : ℝ) ^ 2 := by exact_mod_cast hmul'
      rw [hiter']; push_cast; field_simp [hQ'_posR.ne']; linear_combination hsq - hmulR
    have hconj' : hξ'_qi.conj =
        ((sqrtCycleP d (k + 1) : ℝ) - Real.sqrt d) / (sqrtCycleQ d (k + 1) : ℝ) := by
      rw [hξ'_qi.conj_eq_neg_div_sub (by omega) hpoly, hiter']; push_cast
      field_simp [hQ'_posR.ne']; ring
    have hQ'_hi : (sqrtCycleQ d (k + 1) : ℝ) < Real.sqrt d + (sqrtCycleP d (k + 1) : ℝ) := by
      have h1 := hξ'_red.1; rw [hiter', one_lt_div hQ'_posR] at h1; linarith
    have hQ'_lo : Real.sqrt d - (sqrtCycleP d (k + 1) : ℝ) < (sqrtCycleQ d (k + 1) : ℝ) := by
      have h1 := hξ'_red.2.1; rw [hconj', lt_div_iff₀ hQ'_posR] at h1; linarith
    have hgcd' : Int.gcd (Int.gcd (sqrtCycleQ d (k + 1)) (2 * sqrtCycleP d (k + 1)))
        (sqrtCycleQPred d (k + 1)) = 1 := by
      have hg1 := Int.gcd_dvd_left (Int.gcd (sqrtCycleQ d (k + 1)) (2 * sqrtCycleP d (k + 1)) : ℤ)
        (sqrtCycleQPred d (k + 1))
      have hg_Q : ((Int.gcd (Int.gcd (sqrtCycleQ d (k + 1)) (2 * sqrtCycleP d (k + 1)))
          (sqrtCycleQPred d (k + 1)) : ℕ) : ℤ) ∣ Q := Int.gcd_dvd_right _ _
      have hg_2P : ((Int.gcd (Int.gcd (sqrtCycleQ d (k + 1)) (2 * sqrtCycleP d (k + 1)))
          (sqrtCycleQPred d (k + 1)) : ℕ) : ℤ) ∣ 2 * P := by
        rw [show 2 * P = 2 * a * Q - 2 * P' by dsimp only [P']; ring]
        exact dvd_sub (dvd_mul_of_dvd_right hg_Q _) (hg1.trans (Int.gcd_dvd_right _ _))
      have hg_Qp : ((Int.gcd (Int.gcd (sqrtCycleQ d (k + 1)) (2 * sqrtCycleP d (k + 1)))
          (sqrtCycleQPred d (k + 1)) : ℕ) : ℤ) ∣ Qp := by
        rw [show Qp = sqrtCycleQ d (k + 1) - a * (2 * P) + a ^ 2 * Q by rw [hQ'_val]; ring]
        exact dvd_add (dvd_sub (hg1.trans (Int.gcd_dvd_left _ _))
          (dvd_mul_of_dvd_right hg_2P _)) (dvd_mul_of_dvd_right hg_Q _)
      have hdv := gcd_triple_dvd hg_Q hg_2P hg_Qp; rw [hgcd] at hdv; exact Nat.eq_one_of_dvd_one hdv
    exact ⟨hQ'_pos, ⟨sqrtCycleQPred d (k + 1), hmul'.symm⟩, hiter', hmul',
      ⟨by exact_mod_cast (by linarith : (0 : ℝ) < (sqrtCycleP d (k + 1) : ℝ)),
        Int.le_floor.mpr hP'_lt_sqrt.le⟩, ⟨hQ'_lo, hQ'_hi⟩, hgcd'⟩

private lemma sqrtCycle_inj_fin {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Function.Injective (fun k : Fin (sqrtCFPeriod d) ↦ (sqrtCycleP d k.1, sqrtCycleQ d k.1)) := by
  set ω := Real.sqrt d + (⌊Real.sqrt (d : ℝ)⌋ : ℝ); set L := sqrtCFPeriod d
  intro i j hij; have hinv := sqrtCycle_invariants hd hns
  have hω_per := isPurelyPeriodicWith_sqrt_add_floor hd hns
  have hiter_eq : Dynamics.cfIter ω i.1 = Dynamics.cfIter ω j.1 := by
    have h1 : sqrtCycleP d i.1 = sqrtCycleP d j.1 := congrArg Prod.fst hij
    have h2 : sqrtCycleQ d i.1 = sqrtCycleQ d j.1 := congrArg Prod.snd hij
    rw [(hinv i.1).2.2.1, (hinv j.1).2.2.1, h1, h2]
  have hlt_absurd : ∀ a b : Fin L, a.1 < b.1 →
      Dynamics.cfIter ω a.1 = Dynamics.cfIter ω b.1 → False := fun a b hab heq ↦ by
    have hperM : Real.IsPurelyPeriodicWith ω (b.1 - a.1) := by
      rw [Real.isPurelyPeriodicWith_def]; refine ⟨hω_per.irrational, by omega, fun n ↦ ?_⟩
      have hshift : ∀ r, Dynamics.cfPartQuot ω (a.1 + r) = Dynamics.cfPartQuot ω (b.1 + r) :=
        fun r ↦ by rw [Dynamics.cfPartQuot_add, Dynamics.cfPartQuot_add, heq]
      rw [(hω_per.period_eq (n + (b.1 - a.1))).symm,
        show n + (b.1 - a.1) + L = b.1 + (n + L - a.1) by omega, ← hshift,
        show a.1 + (n + L - a.1) = n + L by omega, hω_per.period_eq]
    have := (isPrimitivePeriod_sqrt_add_floor hd hns).2 (b.1 - a.1) hperM; omega
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact (hlt_absurd i j hlt hiter_eq).elim
  · exact Fin.ext heq
  · exact (hlt_absurd j i hgt hiter_eq.symm).elim

private lemma primCond_shift (d Q P t : ℤ) (hQ : Q ≠ 0) (hdvd : Q ∣ d - P ^ 2) :
    let P' := P + t * Q
    Q ∣ d - P' ^ 2 ∧
      (Int.gcd (Int.gcd Q (2 * P)) ((d - P ^ 2) / Q) = 1 ↔
        Int.gcd (Int.gcd Q (2 * P')) ((d - P' ^ 2) / Q) = 1) := by
  intro P'; obtain ⟨C, hC⟩ := hdvd
  have hC' : d - P' ^ 2 = Q * (C - t * (2 * P) - t ^ 2 * Q) := by
    dsimp only [P']; linear_combination hC
  refine ⟨⟨_, hC'⟩, ?_⟩
  rw [hC, hC', Int.mul_ediv_cancel_left _ hQ, Int.mul_ediv_cancel_left _ hQ]
  have hdir : ∀ (P₁ P₂ C₁ C₂ s : ℤ), P₂ = P₁ + s * Q → C₂ = C₁ - s * (2 * P₁) - s ^ 2 * Q →
      Int.gcd (Int.gcd Q (2 * P₂)) C₂ = 1 → Int.gcd (Int.gcd Q (2 * P₁)) C₁ = 1 :=
    fun P₁ P₂ C₁ C₂ s hP hC12 hgcd2 ↦ by
      have hg1 := Int.gcd_dvd_left (Int.gcd Q (2 * P₁) : ℤ) C₁
      have hg_Q := hg1.trans (Int.gcd_dvd_left _ _); have hg_2P₁ :=
        hg1.trans (Int.gcd_dvd_right _ _)
      exact Nat.eq_one_of_dvd_one (hgcd2 ▸ gcd_triple_dvd hg_Q
        (by rw [hP, mul_add, ← mul_assoc]; exact dvd_add hg_2P₁ (dvd_mul_of_dvd_right hg_Q _))
        (by rw [hC12]; exact dvd_sub (dvd_sub (Int.gcd_dvd_right _ _)
          (dvd_mul_of_dvd_right hg_2P₁ _)) (dvd_mul_of_dvd_right hg_Q _)))
  exact ⟨hdir P' P _ C (-t) (by dsimp only [P']; ring) (by dsimp only [P']; ring),
    hdir P P' C _ t rfl rfl⟩

private noncomputable def rhoPrimSet (d : ℤ) (Q : ℕ) : Finset (Fin Q) :=
  Finset.univ.filter fun r : Fin Q ↦ (Q : ℤ) ∣ d - (r.1 : ℤ) ^ 2 ∧
    Int.gcd (Int.gcd (Q : ℤ) (2 * (r.1 : ℤ))) ((d - (r.1 : ℤ) ^ 2) / (Q : ℤ)) = 1

private noncomputable def rhoPrim (d : ℤ) (Q : ℕ) : ℕ := (rhoPrimSet d Q).card

private lemma card_Ioc_prim_le_rhoPrim (d : ℤ) (N Q : ℕ) (hQ : 1 ≤ Q) :
    ((Finset.Ioc ((N : ℤ) - (Q : ℤ)) (N : ℤ)).filter fun P ↦ (Q : ℤ) ∣ d - P ^ 2 ∧
      Int.gcd (Int.gcd (Q : ℤ) (2 * P)) ((d - P ^ 2) / (Q : ℤ)) = 1).card ≤ rhoPrim d Q := by
  have hQ0 : (0 : ℤ) < (Q : ℤ) := by omega
  let f : ℤ → Fin Q := fun P ↦ ⟨(P % (Q : ℤ)).toNat, by
    have := Int.emod_lt_of_pos P hQ0; have := Int.emod_nonneg P hQ0.ne'; omega⟩
  refine Finset.card_le_card_of_injOn f (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hP; rw [Finset.mem_coe, rhoPrimSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg P hQ0.ne'),
      show P % (Q : ℤ) = P + (-(P / (Q : ℤ))) * (Q : ℤ) by
        linarith [Int.emod_add_mul_ediv P (Q : ℤ)]]
    have hs := primCond_shift d (Q : ℤ) P (-(P / (Q : ℤ))) hQ0.ne' hP.2.1
    exact ⟨hs.1, hs.2.mp hP.2.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hP₁ hP₂
    have hmod : P₁ % (Q : ℤ) = P₂ % (Q : ℤ) := by
      have h1 : (P₁ % (Q : ℤ)).toNat = (P₂ % (Q : ℤ)).toNat := congrArg Fin.val heq
      have := Int.emod_nonneg P₁ hQ0.ne'; have := Int.emod_nonneg P₂ hQ0.ne'; omega
    have hq1 := Int.emod_add_mul_ediv P₁ (Q : ℤ); have hq2 := Int.emod_add_mul_ediv P₂ (Q : ℤ)
    have hk0 : P₁ / (Q : ℤ) = P₂ / (Q : ℤ) := by nlinarith
    nlinarith

private lemma sqrtCFPeriod_le_two_mul_sum_rhoPrim {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    sqrtCFPeriod d ≤ 2 * ∑ Q ∈ Finset.Icc 1 ⌊Real.sqrt (d : ℝ)⌋₊, rhoPrim d Q := by
  set L := sqrtCFPeriod d; set N : ℕ := ⌊Real.sqrt (d : ℝ)⌋₊
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  have hN_cast : (N : ℤ) = ⌊Real.sqrt (d : ℝ)⌋ := Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)
  have hNleR : (N : ℝ) ≤ Real.sqrt (d : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hinv := sqrtCycle_invariants hd hns; have hinj := sqrtCycle_inj_fin hd hns
  have hP_lt_sqrt : ∀ k, (sqrtCycleP d k : ℝ) < Real.sqrt (d : ℝ) := fun k ↦
    lt_of_le_of_ne ((show (sqrtCycleP d k : ℝ) ≤ (N : ℝ) by
        rw [← Int.cast_natCast, hN_cast]; exact_mod_cast (hinv k).2.2.2.2.1.2).trans hNleR)
      fun he ↦ (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hns
        ⟨(sqrtCycleP d k : ℚ), by exact_mod_cast he⟩
  have hQp_pos : ∀ k, 0 < sqrtCycleQPred d k := fun k ↦ by
    obtain ⟨hQk, _, _, hmul, ⟨hPk, _⟩, _, _⟩ := hinv k
    have : (0 : ℝ) < (sqrtCycleP d k : ℝ) := by exact_mod_cast hPk
    have : 0 < d - sqrtCycleP d k ^ 2 := by
      exact_mod_cast (by nlinarith [hsq, hP_lt_sqrt k] : (0 : ℝ) < (d : ℝ) - (sqrtCycleP d k : ℝ)^2)
    nlinarith
  let S₁ := Finset.univ.filter fun k : Fin L ↦ sqrtCycleQ d k.1 ≤ (N : ℤ)
  let S₂ := Finset.univ.filter fun k : Fin L ↦ (N : ℤ) < sqrtCycleQ d k.1
  have hsplit : L = S₁.card + S₂.card := by
    have hun : S₁ ∪ S₂ = Finset.univ := by
      ext k; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact le_or_gt _ _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      not_lt.mpr h1 h2), hun, Finset.card_univ, Fintype.card_fin]
  let T : ℕ → Finset ℤ := fun Q ↦ (Finset.Ioc ((N : ℤ) - (Q : ℤ)) (N : ℤ)).filter fun P ↦
    (Q : ℤ) ∣ d - P ^ 2 ∧ Int.gcd (Int.gcd (Q : ℤ) (2 * P)) ((d - P ^ 2) / (Q : ℤ)) = 1
  set U := (Finset.Icc 1 N).sigma T
  have hU_card : U.card ≤ ∑ Q ∈ Finset.Icc 1 N, rhoPrim d Q := by
    rw [Finset.card_sigma]
    exact Finset.sum_le_sum fun Q hQ ↦ card_Ioc_prim_le_rhoPrim d N Q (Finset.mem_Icc.mp hQ).1
  have hS₁ : S₁.card ≤ U.card := by
    refine Finset.card_le_card_of_injOn (fun k : Fin L ↦ (⟨(sqrtCycleQ d k.1).toNat,
      sqrtCycleP d k.1⟩ : Σ _ : ℕ, ℤ)) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hk
      obtain ⟨hQpos, hQdvd, _, hmul, ⟨_, hPle⟩, ⟨hQlo, _⟩, hgcd⟩ := hinv k.1
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]; dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Ioc, Int.toNat_of_nonneg hQpos.le,
        show (d - sqrtCycleP d k.1 ^ 2) / sqrtCycleQ d k.1 = sqrtCycleQPred d k.1 by
          rw [← hmul, Int.mul_ediv_cancel_left _ (by omega)]]
      have hlo : (N : ℤ) - sqrtCycleQ d k.1 < sqrtCycleP d k.1 := by
        exact_mod_cast (by push_cast; linarith :
          ((N : ℤ) : ℝ) - (sqrtCycleQ d k.1 : ℝ) < (sqrtCycleP d k.1 : ℝ))
      exact ⟨⟨hlo, by rw [hN_cast]; exact hPle⟩, hQdvd, hgcd⟩
    · have h1 : (sqrtCycleQ d k₁.1).toNat = (sqrtCycleQ d k₂.1).toNat := congrArg Sigma.fst heq
      have h2 : sqrtCycleP d k₁.1 = sqrtCycleP d k₂.1 := by simpa using congrArg Sigma.snd heq
      have := (hinv k₁.1).1; have := (hinv k₂.1).1
      exact hinj (Prod.ext h2 (show sqrtCycleQ d k₁.1 = sqrtCycleQ d k₂.1 by omega))
  have hS₂ : S₂.card ≤ U.card := by
    refine Finset.card_le_card_of_injOn (fun k : Fin L ↦ (⟨(sqrtCycleQPred d k.1).toNat,
      sqrtCycleP d k.1⟩ : Σ _ : ℕ, ℤ)) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hk
      obtain ⟨hQpos, _, _, hmul, ⟨hPpos, hPle⟩, ⟨_, hQhi⟩, hgcd⟩ := hinv k.1
      have hQp := hQp_pos k.1; have hQ_gt : Real.sqrt (d : ℝ) < (sqrtCycleQ d k.1 : ℝ) := by
        have : (N : ℝ) + 1 ≤ (sqrtCycleQ d k.1 : ℝ) := by
          exact_mod_cast (by omega : (N : ℤ) + 1 ≤ sqrtCycleQ d k.1)
        have : Real.sqrt (d : ℝ) < (N : ℝ) + 1 := by
          rw [← Int.cast_natCast, hN_cast]; exact Int.lt_floor_add_one _
        linarith
      have hmulR : (sqrtCycleQ d k.1 : ℝ) * (sqrtCycleQPred d k.1 : ℝ) =
          (d : ℝ) - (sqrtCycleP d k.1 : ℝ) ^ 2 := by exact_mod_cast hmul
      have hQp_le_N : sqrtCycleQPred d k.1 ≤ (N : ℤ) := by
        have : (0 : ℝ) < (sqrtCycleP d k.1 : ℝ) := by exact_mod_cast hPpos
        have hQp_lt : (sqrtCycleQPred d k.1 : ℝ) < Real.sqrt (d : ℝ) := by
          nlinarith [hsq, Real.sqrt_pos.mpr (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd)]
        rw [hN_cast]; exact Int.le_floor.mpr hQp_lt.le
      have hQp_lo : Real.sqrt (d : ℝ) - (sqrtCycleP d k.1 : ℝ) < (sqrtCycleQPred d k.1 : ℝ) := by
        have : (sqrtCycleQ d k.1 : ℝ) * (sqrtCycleQPred d k.1 : ℝ) =
            (Real.sqrt d - (sqrtCycleP d k.1 : ℝ)) * (Real.sqrt d + (sqrtCycleP d k.1 : ℝ)) := by
          linear_combination hmulR - hsq
        have : (0 : ℝ) < (sqrtCycleQ d k.1 : ℝ) := by exact_mod_cast hQpos
        nlinarith [hP_lt_sqrt k.1]
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]; dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Ioc, Int.toNat_of_nonneg hQp.le,
        show (d - sqrtCycleP d k.1 ^ 2) / sqrtCycleQPred d k.1 = sqrtCycleQ d k.1 by
          rw [← hmul, mul_comm, Int.mul_ediv_cancel_left _ (by omega)]]
      have hlo : (N : ℤ) - sqrtCycleQPred d k.1 < sqrtCycleP d k.1 := by
        exact_mod_cast (by push_cast; linarith :
          ((N : ℤ) : ℝ) - (sqrtCycleQPred d k.1 : ℝ) < (sqrtCycleP d k.1 : ℝ))
      have hgcd_sym :
          Int.gcd (Int.gcd (sqrtCycleQPred d k.1) (2 * sqrtCycleP d k.1)) (sqrtCycleQ d k.1) = 1 :=
        Nat.eq_one_of_dvd_one (hgcd ▸ gcd_triple_dvd (Int.gcd_dvd_right _ _)
          ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _))
          ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)))
      exact ⟨⟨hlo, by rw [hN_cast]; exact hPle⟩, ⟨sqrtCycleQ d k.1, by linarith⟩, hgcd_sym⟩
    · have h1 : (sqrtCycleQPred d k₁.1).toNat = (sqrtCycleQPred d k₂.1).toNat :=
        congrArg Sigma.fst heq
      have h2 : sqrtCycleP d k₁.1 = sqrtCycleP d k₂.1 := by simpa using congrArg Sigma.snd heq
      have := hQp_pos k₁.1; have := hQp_pos k₂.1
      have hQp_eq : sqrtCycleQPred d k₁.1 = sqrtCycleQPred d k₂.1 := by omega
      have hm1 := (hinv k₁.1).2.2.2.1; have hm2 := (hinv k₂.1).2.2.2.1; rw [h2, hQp_eq] at hm1
      exact hinj (Prod.ext h2 (Int.eq_of_mul_eq_mul_right (by omega) (hm1.trans hm2.symm)))
  omega

/-! ### Section 3: Multiplicativity and Prime-Power Bounds on `rhoPrim` -/

private lemma rhoPrim_one (d : ℤ) : rhoPrim d 1 = 1 := by
  simp only [rhoPrim, rhoPrimSet, Nat.cast_one, one_dvd, Int.ediv_one, Int.gcd, Int.natAbs_one,
    Nat.gcd_one_left, true_and, Finset.filter_true, Finset.card_univ, Fintype.card_fin]

private lemma gcd_triple_eq_one_iff (X Y Z : ℤ) :
    Int.gcd (Int.gcd X Y) Z = 1 ↔
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z) := by
  constructor
  · intro h1 p hp ⟨hX, hY, hZ⟩
    have hd : p ∣ Int.gcd (Int.gcd X Y) Z := gcd_triple_dvd hX hY hZ
    rw [h1] at hd; exact hp.not_dvd_one hd
  · intro hall; by_contra hg1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
    have hpZ : (p : ℤ) ∣ (Int.gcd (Int.gcd X Y) Z : ℤ) := Int.ofNat_dvd.mpr hpg
    exact hall p hp ⟨hpZ.trans ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)),
      hpZ.trans ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)),
      hpZ.trans (Int.gcd_dvd_right _ _)⟩

private lemma gcd_mul_coprime_eq_one {Q₁ Q₂ : ℕ} (hcop : Nat.Coprime Q₁ Q₂) (A C : ℤ) :
    Int.gcd (Int.gcd ((Q₁ * Q₂ : ℕ) : ℤ) A) C = 1 ↔
      Int.gcd (Int.gcd (Q₁ : ℤ) A) ((Q₂ : ℤ) * C) = 1 ∧
        Int.gcd (Int.gcd (Q₂ : ℤ) A) ((Q₁ : ℤ) * C) = 1 := by
  rw [gcd_triple_eq_one_iff, gcd_triple_eq_one_iff, gcd_triple_eq_one_iff]; constructor
  · intro hall
    refine ⟨fun p hp ⟨h1, hA, h2C⟩ ↦ ?_, fun p hp ⟨h2, hA, h1C⟩ ↦ ?_⟩
    · have hnd : ¬ ((p : ℤ) ∣ (Q₂ : ℤ)) := fun h2 ↦
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp h1) (Int.ofNat_dvd.mp h2))
      exact hall p hp ⟨by push_cast; exact dvd_mul_of_dvd_left h1 _, hA,
        ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2C).resolve_left hnd⟩
    · have hnd : ¬ ((p : ℤ) ∣ (Q₁ : ℤ)) := fun h1 ↦
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp h1) (Int.ofNat_dvd.mp h2))
      exact hall p hp ⟨by push_cast; exact dvd_mul_of_dvd_right h2 _, hA,
        ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h1C).resolve_left hnd⟩
  · intro ⟨h1, h2⟩ p hp ⟨hQ12, hA, hC⟩; push_cast at hQ12
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hQ12 with hQ1 | hQ2
    · exact h1 p hp ⟨hQ1, hA, dvd_mul_of_dvd_right hC _⟩
    · exact h2 p hp ⟨hQ2, hA, dvd_mul_of_dvd_right hC _⟩

private lemma natMod_shift_int (a m : ℕ) :
    ((a % m : ℕ) : ℤ) = (a : ℤ) + (-(a / m : ℕ) : ℤ) * (m : ℤ) := by
  have : (a : ℤ) = (m : ℤ) * (a / m : ℕ) + (a % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod a m).symm
  linarith

private lemma rhoPrim_mul_coprime (d : ℤ) {Q₁ Q₂ : ℕ} (hcop : Nat.Coprime Q₁ Q₂) :
    rhoPrim d (Q₁ * Q₂) = rhoPrim d Q₁ * rhoPrim d Q₂ := by
  rcases Nat.eq_zero_or_pos Q₁ with rfl | hQ₁; · simp [rhoPrim, rhoPrimSet]
  rcases Nat.eq_zero_or_pos Q₂ with rfl | hQ₂; · simp [rhoPrim, rhoPrimSet]
  dsimp only [rhoPrim, rhoPrimSet]; rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ ↦ (⟨r.1 % Q₁, Nat.mod_lt _ hQ₁⟩, ⟨r.1 % Q₂, Nat.mod_lt _ hQ₂⟩))
    (fun r hr ↦ ?_) (fun r₁ _ r₂ _ heq ↦ ?_) (fun ⟨a, b⟩ hab ↦ ?_)
  · rw [Finset.mem_filter] at hr; obtain ⟨_, ⟨C, hC⟩, hgcd⟩ := hr
    have hd12 : (d - (r.1 : ℤ) ^ 2) / ((Q₁ * Q₂ : ℕ) : ℤ) = C := by
      rw [hC, Int.mul_ediv_cancel_left _ (by positivity)]
    rw [hd12, gcd_mul_coprime_eq_one hcop] at hgcd
    have hC1 : d - (r.1 : ℤ) ^ 2 = (Q₁ : ℤ) * ((Q₂ : ℤ) * C) := by push_cast at hC; linarith
    have hC2 : d - (r.1 : ℤ) ^ 2 = (Q₂ : ℤ) * ((Q₁ : ℤ) * C) := by push_cast at hC; linarith
    have hs1 := primCond_shift d (Q₁ : ℤ) (r.1 : ℤ) (-(r.1 / Q₁ : ℕ) : ℤ) (by positivity) ⟨_, hC1⟩
    have hs2 := primCond_shift d (Q₂ : ℤ) (r.1 : ℤ) (-(r.1 / Q₂ : ℕ) : ℤ) (by positivity) ⟨_, hC2⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
    · rw [natMod_shift_int]; exact ⟨hs1.1, hs1.2.mp (by
        rw [hC1, Int.mul_ediv_cancel_left _ (by positivity)]; exact hgcd.1)⟩
    · rw [natMod_shift_int]; exact ⟨hs2.1, hs2.2.mp (by
        rw [hC2, Int.mul_ediv_cancel_left _ (by positivity)]; exact hgcd.2)⟩
  · have hm1 : r₁.1 ≡ r₂.1 [MOD Q₁] := congrArg (fun p : Fin Q₁ × Fin Q₂ ↦ p.1.1) heq
    have hm2 : r₁.1 ≡ r₂.1 [MOD Q₂] := congrArg (fun p : Fin Q₁ × Fin Q₂ ↦ p.2.1) heq
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
    exact Fin.ext (by rw [← Nat.mod_eq_of_lt r₁.2, ← Nat.mod_eq_of_lt r₂.2]; exact hm)
  · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hab
    obtain ⟨⟨_, hdvd1, hgcd1⟩, ⟨_, hdvd2, hgcd2⟩⟩ := hab
    let cr := Nat.chineseRemainder hcop a.1 b.1
    have hlt := Nat.chineseRemainder_lt_mul hcop a.1 b.1 hQ₁.ne' hQ₂.ne'
    have hm1 : cr.1 % Q₁ = a.1 := by rw [cr.2.1, Nat.mod_eq_of_lt a.2]
    have hm2 : cr.1 % Q₂ = b.1 := by rw [cr.2.2, Nat.mod_eq_of_lt b.2]
    have hcr1 : (cr.1 : ℤ) = (a.1 : ℤ) + ((cr.1 / Q₁ : ℕ) : ℤ) * (Q₁ : ℤ) := by
      have := natMod_shift_int cr.1 Q₁; rw [hm1] at this; linarith
    have hcr2 : (cr.1 : ℤ) = (b.1 : ℤ) + ((cr.1 / Q₂ : ℕ) : ℤ) * (Q₂ : ℤ) := by
      have := natMod_shift_int cr.1 Q₂; rw [hm2] at this; linarith
    have hs1 := primCond_shift d (Q₁ : ℤ) (a.1 : ℤ) ((cr.1 / Q₁ : ℕ) : ℤ) (by positivity) hdvd1
    have hs2 := primCond_shift d (Q₂ : ℤ) (b.1 : ℤ) ((cr.1 / Q₂ : ℕ) : ℤ) (by positivity) hdvd2
    obtain ⟨C, hC⟩ : ((Q₁ * Q₂ : ℕ) : ℤ) ∣ d - (cr.1 : ℤ) ^ 2 := by
      push_cast
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop.gcd_eq_one)).mul_dvd
        (hcr1 ▸ hs1.1) (hcr2 ▸ hs2.1)
    have hC1 : d - (cr.1 : ℤ) ^ 2 = (Q₁ : ℤ) * ((Q₂ : ℤ) * C) := by push_cast at hC; linarith
    have hC2 : d - (cr.1 : ℤ) ^ 2 = (Q₂ : ℤ) * ((Q₁ : ℤ) * C) := by push_cast at hC; linarith
    refine ⟨⟨cr.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C, hC⟩, ?_⟩,
      Prod.ext (Fin.ext hm1) (Fin.ext hm2)⟩
    rw [hC, Int.mul_ediv_cancel_left _ (by positivity), gcd_mul_coprime_eq_one hcop]
    exact ⟨by rw [← Int.mul_ediv_cancel_left ((Q₂ : ℤ) * C) (by positivity : (Q₁ : ℤ) ≠ 0), ← hC1,
        hcr1]; exact hs1.2.mp hgcd1,
      by rw [← Int.mul_ediv_cancel_left ((Q₁ : ℤ) * C) (by positivity : (Q₂ : ℤ) ≠ 0), ← hC2,
        hcr2]; exact hs2.2.mp hgcd2⟩

private def boundPP (d : ℤ) (p e : ℕ) : ℕ :=
  if e = 0 then 1 else if p = 2 then 2 ^ (e / 2) else if ¬ ((p : ℤ) ∣ d) then 2
  else if e = 1 then 1 else if Even e then p ^ (e / 2) else 2 * p ^ (e / 2)

private lemma isCoprime_prime_pow_of_not_dvd {p e : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ ((p : ℤ) ∣ x)) : IsCoprime ((p ^ e : ℕ) : ℤ) x := by
  rw [Int.isCoprime_iff_gcd_eq_one]; by_contra hg
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (Int.ofNat_dvd.mp ((Int.ofNat_dvd.mpr hqg).trans (Int.gcd_dvd_left _ _))))
  exact hx (hqp ▸ (Int.ofNat_dvd.mpr hqg).trans (Int.gcd_dvd_right _ _))

private lemma mod_eq_or_neg_mod_eq {M a b : ℕ} (hM : 0 < M)
    (hdvd : (M : ℤ) ∣ (a : ℤ) - (b : ℤ) ∨ (M : ℤ) ∣ (a : ℤ) + (b : ℤ)) :
    a % M = b % M ∨ a % M = (M - b % M) % M := by
  rcases hdvd with hsub | hadd
  · left; exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)
  · right
    have hnat : M ∣ a + b := by exact_mod_cast hadd
    have hd : M ∣ a % M + b % M := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, Nat.mod_mod]
      rwa [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at hnat
    rcases Nat.eq_zero_or_pos (b % M) with hz | hpos
    · rw [hz, Nat.sub_zero, Nat.mod_self]; rw [hz, add_zero] at hd
      exact Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt a hM)
    · obtain ⟨c, hc⟩ := hd; have := Nat.mod_lt a hM; have := Nat.mod_lt b hM
      have hc1 : c = 1 := by
        rcases (by omega : c = 0 ∨ c = 1 ∨ 2 ≤ c) with rfl | rfl | hc2
        · omega
        · rfl
        · nlinarith
      subst hc1; rw [mul_one] at hc; rw [Nat.mod_eq_of_lt (by omega : M - b % M < M)]; omega

private lemma gcd_two_pow_eq_one_iff {k : ℕ} (hk : 1 ≤ k) (m C : ℤ) :
    Int.gcd (Int.gcd ((2 ^ k : ℕ) : ℤ) (2 * m)) C = 1 ↔ ¬ ((2 : ℤ) ∣ C) := by
  rw [gcd_triple_eq_one_iff]
  have h2dvd : (2 : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 2 (by omega)
  refine ⟨fun h h2C ↦ h 2 Nat.prime_two ⟨h2dvd, dvd_mul_right 2 m, h2C⟩,
    fun hnd p hp ⟨hp2k, _, hpC⟩ ↦ ?_⟩
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp hp2k))
  rw [hp2] at hpC; exact hnd hpC

private lemma rhoPrim_prime_pow_dvd_reduction {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) {d : ℤ}
    (hpd : (p : ℤ) ∣ d) :
    (¬ ((p ^ 2 : ℕ) : ℤ) ∣ d → rhoPrim d (p ^ e) = 0) ∧
    (∀ d' : ℤ, d = ((p ^ 2 : ℕ) : ℤ) * d' → rhoPrim d (p ^ e) ≤ p * rhoPrim d' (p ^ (e - 2))) := by
  have hpr_of : ∀ r ∈ rhoPrimSet d (p ^ e), p ∣ r.1 := fun r hr ↦ by
    rw [rhoPrimSet, Finset.mem_filter] at hr; have hp_sub : (p : ℤ) ∣ d - (r.1 : ℤ) ^ 2 :=
      (show (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega)).trans hr.2.1
    exact Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
      (by simpa using dvd_sub hpd hp_sub))
  refine ⟨fun hnd ↦ ?_, fun d' hd' ↦ ?_⟩
  · rw [rhoPrim, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr; obtain ⟨k, hk⟩ := hpr_of r hr; rw [rhoPrimSet, Finset.mem_filter] at hr
    have hp2_sub : ((p ^ 2 : ℕ) : ℤ) ∣ d - (r.1 : ℤ) ^ 2 :=
      (show ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) by
        exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 ≤ e)).trans hr.2.1
    have hp2_r : ((p ^ 2 : ℕ) : ℤ) ∣ (r.1 : ℤ) ^ 2 := ⟨(k : ℤ) ^ 2, by rw [hk]; push_cast; ring⟩
    exact hnd (by simpa using dvd_add hp2_sub hp2_r)
  · subst hd'
    have hp2_ne : ((p ^ 2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos 2).ne'
    have hpe_ne : ((p ^ e : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos e).ne'
    have hpe2_ne : ((p ^ (e - 2) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos (e - 2)).ne'
    have hpowp : p ^ e = p ^ 2 * p ^ (e - 2) := by
      conv_lhs => rw [show e = 2 + (e - 2) by omega, pow_add]
    let g : Fin (p ^ e) → Fin p × Fin (p ^ (e - 2)) := fun r ↦
      (⟨(r.1 / p) / p ^ (e - 2), by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), Nat.div_lt_iff_lt_mul hp.pos,
          show p * p ^ (e - 2) * p = p ^ e by rw [hpowp]; ring]; exact r.2⟩,
       ⟨(r.1 / p) % p ^ (e - 2), Nat.mod_lt _ (pow_pos hp.pos _)⟩)
    calc rhoPrim (((p ^ 2 : ℕ) : ℤ) * d') (p ^ e)
        ≤ ((Finset.univ : Finset (Fin p)) ×ˢ rhoPrimSet d' (p ^ (e - 2))).card := by
          refine Finset.card_le_card_of_injOn g (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
          · rw [Finset.mem_coe] at hr; have hpr := hpr_of r hr
            rw [rhoPrimSet, Finset.mem_filter] at hr
            set r' := r.1 / p; have hr_eq : r.1 = p * r' := (Nat.mul_div_cancel' hpr).symm
            obtain ⟨C, hC⟩ := hr.2.1
            have hC' : d' - (r' : ℤ) ^ 2 = ((p ^ (e - 2) : ℕ) : ℤ) * C := by
              have hrZ : (r.1 : ℤ) = (p : ℤ) * (r' : ℤ) := by exact_mod_cast hr_eq
              have hpZ : ((p ^ e : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) * ((p ^ (e - 2) : ℕ) : ℤ) := by
                exact_mod_cast hpowp
              have hp2Z : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; ring
              rw [hrZ, hpZ] at hC
              exact mul_left_cancel₀ hp2_ne (by rw [hp2Z] at hC ⊢; linear_combination hC)
            have hp_ndvd_C : ¬ ((p : ℤ) ∣ C) := fun hpC ↦
              (gcd_triple_eq_one_iff _ _ _).mp
                ((show (((p ^ 2 : ℕ) : ℤ) * d' - (r.1 : ℤ) ^ 2) / ((p ^ e : ℕ) : ℤ) = C by
                  rw [hC, Int.mul_ediv_cancel_left _ hpe_ne]) ▸ hr.2.2) p hp
                ⟨by exact_mod_cast dvd_pow_self p (by omega),
                  dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpr) 2, hpC⟩
            have hgcd' : Int.gcd (Int.gcd ((p ^ (e - 2) : ℕ) : ℤ) (2 * (r' : ℤ)))
                ((d' - (r' : ℤ) ^ 2) / ((p ^ (e - 2) : ℕ) : ℤ)) = 1 := by
              rw [hC', Int.mul_ediv_cancel_left _ hpe2_ne, gcd_triple_eq_one_iff]
              intro q hq ⟨hqpe, _, hqC⟩; exact hp_ndvd_C (((Nat.prime_dvd_prime_iff_eq hq hp).mp
                (hq.dvd_of_dvd_pow (Int.ofNat_dvd.mp hqpe))) ▸ hqC)
            have hs := primCond_shift d' ((p ^ (e - 2) : ℕ) : ℤ) (r' : ℤ)
              (-(r' / p ^ (e - 2) : ℕ) : ℤ) hpe2_ne ⟨C, hC'⟩
            rw [Finset.mem_coe, Finset.mem_product, rhoPrimSet]
            refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            dsimp only [g]; rw [natMod_shift_int]; exact ⟨hs.1, hs.2.mp hgcd'⟩
          · have h1 := hpr_of r₁ (Finset.mem_coe.mp hr₁); have h2 :=
            hpr_of r₂ (Finset.mem_coe.mp hr₂)
            have hq : (r₁.1 / p) / p ^ (e - 2) = (r₂.1 / p) / p ^ (e - 2) :=
              congrArg (fun x ↦ x.1.1) heq
            have hm : (r₁.1 / p) % p ^ (e - 2) = (r₂.1 / p) % p ^ (e - 2) :=
              congrArg (fun x ↦ x.2.1) heq
            have hdiv_eq : r₁.1 / p = r₂.1 / p := by
              rw [← Nat.div_add_mod (r₁.1 / p) (p ^ (e - 2)),
                ← Nat.div_add_mod (r₂.1 / p) (p ^ (e - 2)), hq, hm]
            exact Fin.ext (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv_eq])
      _ = p * rhoPrim d' (p ^ (e - 2)) := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, rhoPrim]

private lemma rhoPrim_two_pow_le :
    ∀ e : ℕ, 1 ≤ e → ∀ d : ℤ, rhoPrim d (2 ^ e) ≤ 2 ^ (e / 2) := by
  intro e; induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he d; rcases (by omega : e = 1 ∨ e = 2 ∨ 3 ≤ e) with rfl | rfl | he3
    · simp only [Nat.pow_one, Nat.reduceDiv, Nat.pow_zero, rhoPrim, rhoPrimSet]
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_; rw [Finset.mem_filter] at ha hb
      have hsub : (2 : ℤ) ∣ (b.1 : ℤ) ^ 2 - (a.1 : ℤ) ^ 2 := by simpa using dvd_sub ha.2.1 hb.2.1
      fin_cases a <;> fin_cases b <;> first | rfl | (dsimp only at hsub; omega)
    · simp only [show (2 : ℕ) / 2 = 1 by norm_num, Nat.pow_one, rhoPrim]
      have hsub4 : ∀ (t : Finset (Fin 4)), t.card ≤ 2 →
          (∀ r : Fin 4, (4 : ℤ) ∣ d - (r.1 : ℤ) ^ 2 → r ∈ t) →
          (rhoPrimSet d 4).card ≤ 2 := fun t ht hall ↦
        (Finset.card_le_card fun r hr ↦
          hall r (by exact_mod_cast (Finset.mem_filter.mp hr).2.1)).trans ht
      by_cases hpar : d % 2 = 0
      · exact hsub4 {0, 2} (by decide) fun r h4 ↦ by
          fin_cases r <;> first | decide | (dsimp only at h4; omega)
      · exact hsub4 {1, 3} (by decide) fun r h4 ↦ by
          fin_cases r <;> first | decide | (dsimp only at h4; omega)
    · by_cases h2d : (2 : ℤ) ∣ d
      · have hred := rhoPrim_prime_pow_dvd_reduction Nat.prime_two he3 h2d
        by_cases h4d : ((2 ^ 2 : ℕ) : ℤ) ∣ d
        · obtain ⟨d', rfl⟩ := h4d
          calc rhoPrim (((2 ^ 2 : ℕ) : ℤ) * d') (2 ^ e)
              ≤ 2 * rhoPrim d' (2 ^ (e - 2)) := hred.2 d' rfl
            _ ≤ 2 * 2 ^ ((e - 2) / 2) := Nat.mul_le_mul_left 2 (ih (e - 2) (by omega) (by omega) d')
            _ = 2 ^ (e / 2) := by rw [show e / 2 = (e - 2) / 2 + 1 by omega, pow_succ, mul_comm]
        · rw [hred.1 h4d]; exact Nat.zero_le _
      · rw [rhoPrim]
        refine le_trans ?_
          ((pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ e / 2)))
        rcases (rhoPrimSet d (2 ^ e)).eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
        · rw [hemp, Finset.card_empty]; omega
        have hhalf_pos : 0 < 2 ^ (e - 1) := by positivity
        have hpow_eq : 2 ^ e = 2 * 2 ^ (e - 1) := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
        have h2e_eq : ((2 ^ e : ℕ) : ℤ) = 2 * ((2 ^ (e - 1) : ℕ) : ℤ) := by exact_mod_cast hpow_eq
        have hodd_of : ∀ r ∈ rhoPrimSet d (2 ^ e), r.1 % 2 = 1 := fun r hr ↦ by
          rw [rhoPrimSet, Finset.mem_filter] at hr; have h2sub : (2 : ℤ) ∣ d - (r.1 : ℤ) ^ 2 :=
            (show (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) by exact_mod_cast dvd_pow_self 2 (by omega)).trans
              hr.2.1
          by_contra hne
          exact h2d (by simpa using dvd_add h2sub (dvd_pow (by omega : (2 : ℤ) ∣ (r.1 : ℤ))
            two_ne_zero))
        have hflip : ∀ x y : Fin (2 ^ e), x ∈ rhoPrimSet d (2 ^ e) → y ∈ rhoPrimSet d (2 ^ e) →
            y.1 = x.1 + 2 ^ (e - 1) → False := fun x y hx hy hxy ↦ by
            have hx_odd := hodd_of x hx; rw [rhoPrimSet, Finset.mem_filter] at hx hy
            obtain ⟨Cx, hCx⟩ := hx.2.1; have hCy : d - (y.1 : ℤ) ^ 2 = ((2 ^ e : ℕ) : ℤ) *
                (Cx - (x.1 : ℤ) - ((2 ^ (e - 2) : ℕ) : ℤ)) := by
              have hp2 : ((2 ^ (e - 1) : ℕ) : ℤ) ^ 2 =
                  ((2 ^ e : ℕ) : ℤ) * ((2 ^ (e - 2) : ℕ) : ℤ) := by
                have : 2 ^ (e - 1) * 2 ^ (e - 1) = 2 ^ e * 2 ^ (e - 2) := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
                exact_mod_cast (by simpa [sq] using this)
              rw [show (y.1 : ℤ) = (x.1 : ℤ) + ((2 ^ (e - 1) : ℕ) : ℤ) by exact_mod_cast hxy]
              linear_combination hCx + (x.1 : ℤ) * h2e_eq - hp2
            have hCx_odd := (gcd_two_pow_eq_one_iff (by omega : 1 ≤ e) _ _).mp
              (by rw [hCx, Int.mul_ediv_cancel_left _ (by positivity)] at hx; exact hx.2.2)
            have hCy_odd := (gcd_two_pow_eq_one_iff (by omega : 1 ≤ e) _ _).mp
              (by rw [hCy, Int.mul_ediv_cancel_left _ (by positivity)] at hy; exact hy.2.2)
            have : (2 : ℤ) ∣ ((2 ^ (e - 2) : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 2 (by omega)
            omega
        have hdiv_odd : ∀ A B : ℤ, ((2 ^ e : ℕ) : ℤ) ∣ A * B → (2 : ℤ) ∣ A → ¬ ((4 : ℤ) ∣ A) →
            ((2 ^ (e - 1) : ℕ) : ℤ) ∣ B := fun A B hAB ⟨u, hu⟩ hn4 ↦ by
          have hu_odd : ¬ ((2 : ℤ) ∣ u) := fun ⟨v, hv⟩ ↦ hn4 ⟨v, by linarith⟩
          rw [h2e_eq, hu] at hAB
          exact (isCoprime_prime_pow_of_not_dvd Nat.prime_two hu_odd).dvd_of_dvd_mul_left
            ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp (by convert hAB using 1; ring))
        refine (Finset.card_le_card_of_injOn (fun r : Fin (2 ^ e) ↦ r.1 % 2 ^ (e - 1))
          (t := {r₀.1 % 2 ^ (e - 1), (2 ^ (e - 1) - r₀.1 % 2 ^ (e - 1)) % 2 ^ (e - 1)})
          (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)).trans Finset.card_le_two
        · rw [Finset.mem_coe] at hr; have hr_odd := hodd_of r hr; have hr0_odd := hodd_of r₀ hr₀
          rw [rhoPrimSet, Finset.mem_filter] at hr hr₀
          rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          have h2e_dvd : ((2 ^ e : ℕ) : ℤ) ∣
              ((r.1 : ℤ) - (r₀.1 : ℤ)) * ((r.1 : ℤ) + (r₀.1 : ℤ)) := by
            convert dvd_sub hr₀.2.1 hr.2.1 using 1; ring
          have hnot4 : ¬ ((4 : ℤ) ∣ (r.1 : ℤ) - (r₀.1 : ℤ)) ∨
              ¬ ((4 : ℤ) ∣ (r.1 : ℤ) + (r₀.1 : ℤ)) := by
            by_contra hboth; push Not at hboth
            have : (4 : ℤ) ∣ 2 * (r.1 : ℤ) := by convert dvd_add hboth.1 hboth.2 using 1; ring
            omega
          refine mod_eq_or_neg_mod_eq hhalf_pos (hnot4.elim
            (fun h1 ↦ Or.inr (hdiv_odd _ _ h2e_dvd (by omega) h1))
            (fun h2 ↦ Or.inl (hdiv_odd _ _
              (mul_comm ((r.1 : ℤ) - (r₀.1 : ℤ)) _ ▸ h2e_dvd) (by omega) h2)))
        · dsimp only at heq; by_contra hne
          have hval : r₁.1 ≠ r₂.1 := fun h ↦ hne (Fin.ext h)
          have hq1 : r₁.1 / 2 ^ (e - 1) < 2 := by
            rw [Nat.div_lt_iff_lt_mul hhalf_pos, ← hpow_eq]; exact r₁.2
          have hq2 : r₂.1 / 2 ^ (e - 1) < 2 := by
            rw [Nat.div_lt_iff_lt_mul hhalf_pos, ← hpow_eq]; exact r₂.2
          have h1 := Nat.div_add_mod r₁.1 (2 ^ (e - 1)); have h2 := Nat.div_add_mod r₂.1 (2 ^ (e-1))
          have hlt2 : ∀ n : ℕ, n < 2 → n = 0 ∨ n = 1 := fun _ _ ↦ by omega
          have hcases : r₁.1 = r₂.1 + 2 ^ (e - 1) ∨ r₂.1 = r₁.1 + 2 ^ (e - 1) := by
            rcases hlt2 _ hq1 with hq1' | hq1' <;> rcases hlt2 _ hq2 with hq2' | hq2' <;>
              simp only [hq1', hq2', mul_zero, mul_one, zero_add] at h1 h2 <;> omega
          exact hcases.elim (fun h ↦ hflip r₂ r₁ (Finset.mem_coe.mp hr₂) (Finset.mem_coe.mp hr₁) h)
            (fun h ↦ hflip r₁ r₂ (Finset.mem_coe.mp hr₁) (Finset.mem_coe.mp hr₂) h)

private lemma rhoPrim_odd_prime_pow_not_dvd_le (d : ℤ) {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnd : ¬ ((p : ℤ) ∣ d)) (he : 1 ≤ e) : rhoPrim d (p ^ e) ≤ 2 := by
  rw [rhoPrim]; rcases (rhoPrimSet d (p ^ e)).eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
  · rw [hemp, Finset.card_empty]; omega
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  refine (Finset.card_le_card (t := {r₀, ⟨(p ^ e - r₀.1) % p ^ e, Nat.mod_lt _ hpe_pos⟩})
    fun r hr ↦ ?_).trans Finset.card_le_two
  rw [rhoPrimSet, Finset.mem_filter] at hr hr₀; rw [Finset.mem_insert, Finset.mem_singleton]
  have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ ((r.1 : ℤ) - (r₀.1 : ℤ)) * ((r.1 : ℤ) + (r₀.1 : ℤ)) := by
    convert dvd_sub hr₀.2.1 hr.2.1 using 1; ring
  have hp_ndvd_r₀ : ¬ ((p : ℤ) ∣ (r₀.1 : ℤ)) := fun hpr ↦
    hnd (by simpa using dvd_add ((show (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) by
      exact_mod_cast dvd_pow_self p (by omega)).trans hr₀.2.1) (dvd_pow hpr two_ne_zero))
  have hor : ¬ ((p : ℤ) ∣ (r.1 : ℤ) - (r₀.1 : ℤ)) ∨ ¬ ((p : ℤ) ∣ (r.1 : ℤ) + (r₀.1 : ℤ)) := by
    by_contra hboth; push Not at hboth
    have h2r : (p : ℤ) ∣ 2 * (r₀.1 : ℤ) := by convert dvd_sub hboth.2 hboth.1 using 1; ring
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2r with h2 | hr0
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp h2))
    · exact hp_ndvd_r₀ hr0
  have hmod := mod_eq_or_neg_mod_eq hpe_pos (hor.elim
    (fun h1 ↦ Or.inr ((isCoprime_prime_pow_of_not_dvd hp h1).dvd_of_dvd_mul_left hpe_dvd))
    (fun h2 ↦ Or.inl ((isCoprime_prime_pow_of_not_dvd hp h2).dvd_of_dvd_mul_right hpe_dvd)))
  rw [Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt r₀.2] at hmod; exact hmod.imp Fin.ext Fin.ext

private lemma rhoPrim_odd_prime_pow_dvd_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ e : ℕ, 1 ≤ e → ∀ d : ℤ, ((p : ℤ) ∣ d) → rhoPrim d (p ^ e) ≤ boundPP d p e := by
  intro e; induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he d hpd; have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rcases (by omega : e = 1 ∨ e = 2 ∨ 3 ≤ e) with rfl | rfl | he3
    · rw [show boundPP d p 1 = 1 by simp [boundPP, hp2, hpd], rhoPrim, rhoPrimSet]
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_; rw [Finset.mem_filter] at ha hb
      have hpr : ∀ r : Fin (p ^ 1), ((p ^ 1 : ℕ) : ℤ) ∣ d - (r.1 : ℤ) ^ 2 → r.1 = 0 := fun r hr ↦ by
        have h1 : (p : ℤ) ∣ (r.1 : ℤ) ^ 2 := by
          convert dvd_sub hpd (by simpa using hr) using 1; ring
        exact Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp
          ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h1)) (by simpa using r.2)
      exact Fin.ext ((hpr a ha.2.1).trans (hpr b hb.2.1).symm)
    · rw [show boundPP d p 2 = p by simp [boundPP, hp2, hpd], rhoPrim, rhoPrimSet]
      have hpr : ∀ r : Fin (p ^ 2), ((p ^ 2 : ℕ) : ℤ) ∣ d - (r.1 : ℤ) ^ 2 → p ∣ r.1 := fun r hr ↦
        Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
          (by simpa using dvd_sub hpd ((show (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) by
            exact_mod_cast dvd_pow_self p two_ne_zero).trans hr)))
      let f : Fin (p ^ 2) → Fin p := fun r ↦ ⟨r.1 / p, by
        rw [Nat.div_lt_iff_lt_mul hp.pos, ← sq]; exact r.2⟩
      refine (Finset.card_le_card_of_injOn f (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) fun a ha b hb heq ↦ ?_).trans (by simp)
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have hf : a.1 / p = b.1 / p := congrArg Fin.val heq
      exact Fin.ext (by rw [← Nat.mul_div_cancel' (hpr a ha.2.1),
        ← Nat.mul_div_cancel' (hpr b hb.2.1), hf])
    · have hred := rhoPrim_prime_pow_dvd_reduction hp he3 hpd
      by_cases hp2d : ((p ^ 2 : ℕ) : ℤ) ∣ d
      · obtain ⟨d', rfl⟩ := hp2d
        have hS'_le : rhoPrim d' (p ^ (e - 2)) ≤ boundPP d' p (e - 2) := by
          by_cases hpd' : (p : ℤ) ∣ d'
          · exact ih (e - 2) (by omega) (by omega) d' hpd'
          · rw [show boundPP d' p (e - 2) = 2 by simp [boundPP, show e - 2 ≠ 0 by omega, hp2, hpd']]
            exact rhoPrim_odd_prime_pow_not_dvd_le d' hp hp2 hpd' (by omega)
        refine ((hred.2 d' rfl).trans (Nat.mul_le_mul_left p hS'_le)).trans ?_
        have hdiv : e / 2 = (e - 2) / 2 + 1 := by omega
        have hev_iff : Even e ↔ Even (e - 2) :=
          ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
        by_cases hpd' : (p : ℤ) ∣ d'
        · rcases (by omega : e = 3 ∨ 4 ≤ e) with rfl | he4
          · have hpd_pow : (p : ℤ) ∣ (p : ℤ) ^ 2 * d' := by simpa using hpd
            rw [show boundPP d' p (3 - 2) = 1 by simp [boundPP, hp2, hpd'],
              show boundPP (((p ^ 2 : ℕ) : ℤ) * d') p 3 = 2 * p by
                simp [boundPP, hp2, hpd_pow, show ¬ Even (3 : ℕ) by decide]]; omega
          · by_cases hev : Even e
            · simp only [boundPP, show e ≠ 0 by omega, show e ≠ 1 by omega, show e - 2 ≠ 0 by omega,
                show e - 2 ≠ 1 by omega, hp2, hpd, hpd', not_true_eq_false, ↓reduceIte, hev,
                hev_iff.mp hev]; rw [hdiv, pow_succ, mul_comm]
            · simp only [boundPP, show e ≠ 0 by omega, show e ≠ 1 by omega, show e - 2 ≠ 0 by omega,
                show e - 2 ≠ 1 by omega, hp2, hpd, hpd', not_true_eq_false, ↓reduceIte, hev,
                mt hev_iff.mpr hev]; rw [hdiv, pow_succ]; ring_nf; exact le_rfl
        · rw [show boundPP d' p (e - 2) = 2 by simp [boundPP, show e - 2 ≠ 0 by omega, hp2, hpd']]
          by_cases hev : Even e
          · simp only [boundPP, show e ≠ 0 by omega, show e ≠ 1 by omega, hp2, hpd,
              not_true_eq_false, ↓reduceIte, hev]
            have hge2 : 2 ≤ e / 2 := by obtain ⟨k, hk⟩ := hev; omega
            exact (Nat.mul_le_mul_left p (by omega : 2 ≤ p)).trans
              ((sq p).symm.trans_le (Nat.pow_le_pow_right hp.pos hge2))
          · simp only [boundPP, show e ≠ 0 by omega, show e ≠ 1 by omega, hp2, hpd,
              not_true_eq_false, ↓reduceIte, hev]
            exact (show p * 2 = 2 * p ^ 1 by ring).trans_le
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos (by omega)))
      · rw [hred.1 hp2d]; exact Nat.zero_le _

private lemma rhoPrim_prime_pow_le (d : ℤ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    rhoPrim d (p ^ e) ≤ boundPP d p e := by
  by_cases hp2 : p = 2
  · subst hp2; rw [show boundPP d 2 e = 2 ^ (e / 2) by simp [boundPP, show e ≠ 0 by omega]]
    exact rhoPrim_two_pow_le e he d
  · by_cases hpd : (p : ℤ) ∣ d
    · exact rhoPrim_odd_prime_pow_dvd_le hp hp2 e he d hpd
    · rw [show boundPP d p e = 2 by simp [boundPP, show e ≠ 0 by omega, hp2, hpd]]
      exact rhoPrim_odd_prime_pow_not_dvd_le d hp hp2 hpd he

/-! ### Section 4: Exact Convolution `B = 1 * h`, Collapsing Map `φ`, and Harmonic Bound -/

private def hPP (d : ℤ) (p e : ℕ) : ℕ :=
  if e = 0 then 1 else if p = 2 then (if Even e then 2 ^ (e / 2 - 1) else 0)
  else if ¬ ((p : ℤ) ∣ d) then (if e = 1 then 1 else 0)
  else if e = 1 then 0 else if e = 2 then p - 1 else if e = 3 then p
  else if Even e then p ^ (e / 2) - 2 * p ^ (e / 2 - 1) else p ^ (e / 2)

private lemma sum_hPP_eq_boundPP (d : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), hPP d p j = boundPP d p e := by
  induction e with
  | zero => simp [hPP, boundPP]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]; by_cases hp2 : p = 2
    · subst hp2; rcases Nat.eq_zero_or_pos e with rfl | hpos; · simp [boundPP, hPP]
      by_cases hev : Even e
      · have hne : ¬ Even (e + 1) := by obtain ⟨k, rfl⟩ := hev; intro ⟨m, hm⟩; omega
        simp [boundPP, hPP, show e ≠ 0 by omega, hne,
          show (e + 1) / 2 = e / 2 by obtain ⟨k, rfl⟩ := hev; omega]
      · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
        simp only [boundPP, hPP, show 2 * k + 1 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte,
          show Even (2 * k + 1 + 1) from ⟨k + 1, by omega⟩, show (2 * k + 1) / 2 = k by omega,
          show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.add_sub_cancel]; rw [pow_succ]; ring
    · by_cases hpd : (p : ℤ) ∣ d
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ 3 ≤ e) with rfl | rfl | rfl | he3
        · simp [boundPP, hPP, hp2, hpd]
        · simp [boundPP, hPP, hp2, hpd]; omega
        · simp [boundPP, hPP, hp2, hpd, show ¬ Even 3 by decide]; ring
        · by_cases hev : Even e
          · have hne : ¬ Even (e + 1) := by obtain ⟨k, rfl⟩ := hev; intro ⟨m, hm⟩; omega
            simp only [boundPP, hPP, show e ≠ 0 by omega, show e ≠ 1 by omega,
              show e + 1 ≠ 0 by omega, show e + 1 ≠ 1 by omega, show e + 1 ≠ 2 by omega,
              show e + 1 ≠ 3 by omega, hp2, hpd, not_true_eq_false, ↓reduceIte, hev, hne,
              show (e + 1) / 2 = e / 2 by obtain ⟨k, rfl⟩ := hev; omega]; ring
          · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
            simp only [boundPP, hPP, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 1 by omega,
              show 2 * k + 1 + 1 ≠ 0 by omega, show 2 * k + 1 + 1 ≠ 1 by omega,
              show 2 * k + 1 + 1 ≠ 2 by omega, show 2 * k + 1 + 1 ≠ 3 by omega, hp2, hpd,
              not_true_eq_false, ↓reduceIte, hev, show Even (2 * k + 1 + 1) from ⟨k + 1, by omega⟩,
              show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
              Nat.add_sub_cancel]
            have : 2 * p ^ k ≤ p ^ (k + 1) := by
              rw [pow_succ, mul_comm (p ^ k)]; exact Nat.mul_le_mul_right (p ^ k) (by omega)
            omega
      · rcases Nat.eq_zero_or_pos e with rfl | hpos
        · simp [boundPP, hPP, hp2, hpd]
        · simp [boundPP, hPP, hp2, hpd, show e ≠ 0 by omega]

private def multOf (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, f p (n.factorization p)

private def bMult (d : ℤ) (Q : ℕ) : ℕ := multOf (boundPP d) Q

private def hMult (d : ℤ) (a : ℕ) : ℕ := multOf (hPP d) a

private lemma multOf_mul_coprime (f : ℕ → ℕ → ℕ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    multOf f (a * b) = multOf f a * multOf f b := by
  by_cases ha : a = 0; · simp [multOf, ha]
  by_cases hb : b = 0; · simp [multOf, hb]
  simp only [multOf, mul_eq_zero, ha, hb, or_self, ↓reduceIte]
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ ?_ <;>
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  · rw [Nat.factorization_eq_zero_of_not_dvd fun h ↦ Finset.disjoint_left.mp
      hcop.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h,
        hb⟩), add_zero]
  · rw [Nat.factorization_eq_zero_of_not_dvd fun h ↦ Finset.disjoint_right.mp
      hcop.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h,
        ha⟩), zero_add]

private lemma multOf_prime_pow (f : ℕ → ℕ → ℕ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    multOf f (p ^ e) = f p e := by
  simp only [multOf, pow_eq_zero_iff (by omega : e ≠ 0), hp.ne_zero, ↓reduceIte,
    Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors, Finset.prod_singleton,
    Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

private lemma rhoPrim_le_bMult (d : ℤ) : ∀ Q : ℕ, 1 ≤ Q → rhoPrim d Q ≤ bMult d Q := by
  intro Q; induction Q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _; rw [bMult, multOf_prime_pow _ hp he]; exact rhoPrim_prime_pow_le d hp he
  | zero => intro h; omega
  | one => intro _; rw [rhoPrim_one]; simp [bMult, multOf]
  | coprime a b ha hb hcop iha ihb =>
    intro _; rw [rhoPrim_mul_coprime d hcop, bMult, multOf_mul_coprime _ hcop]
    exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

private lemma bMult_eq_sum_divisors_hMult (d : ℤ) :
    ∀ Q : ℕ, 1 ≤ Q → bMult d Q = ∑ a ∈ Q.divisors, hMult d a := by
  intro Q; induction Q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _; rw [bMult, multOf_prime_pow _ hp he, Nat.divisors_prime_pow hp e, Finset.sum_map,
      ← sum_hPP_eq_boundPP d hp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hMult, multOf, hPP]
    · simp [hMult, multOf_prime_pow _ hp hj]
  | zero => intro h; omega
  | one => intro _; simp [bMult, hMult, multOf]
  | coprime a b ha hb hcop iha ihb =>
    intro _
    rw [bMult, multOf_mul_coprime _ hcop, ← bMult, ← bMult, iha (by omega), ihb (by omega),
      Finset.sum_mul_sum, ← Finset.sum_product']
    have hbij : (a.divisors ×ˢ b.divisors).image (fun x : ℕ × ℕ ↦ x.1 * x.2) =
      (a * b).divisors := by
      ext m; simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors, Prod.exists]
      exact ⟨fun ⟨x, y, ⟨⟨hxa, _⟩, ⟨hyb, _⟩⟩, hm⟩ ↦ ⟨hm ▸ mul_dvd_mul hxa hyb, by positivity⟩,
        fun ⟨hm, _⟩ ↦ ⟨Nat.gcd m a, Nat.gcd m b,
          ⟨⟨Nat.gcd_dvd_right m a, by omega⟩, ⟨Nat.gcd_dvd_right m b, by omega⟩⟩,
          by rw [← hcop.gcd_mul m, Nat.gcd_eq_left hm]⟩⟩
    rw [← hbij, Finset.sum_image]
    · refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
      exact (multOf_mul_coprime (hPP d) ((hcop.coprime_dvd_left hxy.1.1).coprime_dvd_right
        hxy.2.1)).symm
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h₁ h₂
      dsimp only at heq; have hx : x₁ = x₂ := Nat.dvd_antisymm
        (((hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1).dvd_of_dvd_mul_right ⟨y₁, by
          linarith⟩) (((hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1).dvd_of_dvd_mul_right
          ⟨y₂, by linarith⟩)
      have hx0 : x₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at h₁; omega
      rw [hx] at heq; exact Prod.ext hx (mul_left_cancel₀ (hx ▸ hx0) heq)

private def phiExp (d : ℤ) (p e : ℕ) : ℕ :=
  if e ≤ 1 then e else if p = 2 ∨ ((p : ℤ) ∣ d) then e / 2 else e

private def phiMap (d : ℤ) (a : ℕ) : ℕ :=
  if a = 0 then 0 else ∏ p ∈ a.primeFactors, p ^ phiExp d p (a.factorization p)

private def preExp (d : ℤ) (p m : ℕ) : Finset ℕ :=
  if p = 2 ∨ ((p : ℤ) ∣ d) then (if m = 1 then {1, 2, 3} else {2 * m, 2 * m + 1}) else {m}

private lemma mem_preExp_of_phiExp_eq {d : ℤ} {p e m : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m)
    (h : phiExp d p e = m) : e ∈ preExp d p m := by
  dsimp only [phiExp] at h; dsimp only [preExp]; by_cases hpd : p = 2 ∨ ((p : ℤ) ∣ d)
  · simp only [hpd, ↓reduceIte] at h ⊢
    by_cases hm1 : m = 1
    · subst hm1; simp only [↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton]; split_ifs at h <;> omega
    · simp only [hm1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; split_ifs at h <;> omega
  · simp only [hpd, ↓reduceIte] at h ⊢; split_ifs at h <;> simp [h]

private lemma phiMap_pos_and_le (d : ℤ) {a : ℕ} (ha : 1 ≤ a) :
    1 ≤ phiMap d a ∧ phiMap d a ≤ a := by
  have ha0 : a ≠ 0 := by omega
  simp only [phiMap, ha0, ↓reduceIte]
  refine ⟨Finset.one_le_prod fun p hp ↦ one_le_pow₀ (Nat.mem_primeFactors.mp hp).1.pos, ?_⟩
  calc ∏ p ∈ a.primeFactors, p ^ phiExp d p (a.factorization p)
      ≤ ∏ p ∈ a.primeFactors, p ^ (a.factorization p) :=
        Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos
          (by dsimp only [phiExp]; split_ifs <;> omega)
    _ = a := by simpa [Finsupp.prod,
      Nat.support_factorization] using Nat.prod_factorization_pow_eq_self ha0

private lemma factorization_phiMap (d : ℤ) {a : ℕ} (ha : 1 ≤ a) :
    (phiMap d a).primeFactors = a.primeFactors ∧
      ∀ p ∈ a.primeFactors, (phiMap d a).factorization p = phiExp d p (a.factorization p) := by
  have ha0 : a ≠ 0 := by omega
  let f : ℕ →₀ ℕ := Finsupp.onFinset a.primeFactors
    (fun p ↦ if p ∈ a.primeFactors then phiExp d p (a.factorization p) else 0)
    (fun p hp ↦ by by_contra h; simp [h] at hp)
  have hf_supp : f.support = a.primeFactors := by
    ext p; simp only [Finsupp.mem_support_iff, f, Finsupp.onFinset_apply]
    refine ⟨fun h ↦ by by_contra hnp; simp [hnp] at h, fun hp ↦ ?_⟩
    simp only [hp, ↓reduceIte]; have : 1 ≤ a.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    dsimp only [phiExp]; split_ifs <;> omega
  have hfact : (phiMap d a).factorization = f := by
    rw [show phiMap d a = f.prod (· ^ ·) by
      simp only [phiMap, ha0, ↓reduceIte, Finsupp.prod, hf_supp]
      exact Finset.prod_congr rfl fun p hp ↦ by simp only [f, Finsupp.onFinset_apply, hp,
        ↓reduceIte]]
    exact Nat.factorization_prod_pow_eq_self fun p hp ↦ (Nat.mem_primeFactors.mp (hf_supp ▸ hp)).1
  exact ⟨by rw [← Nat.support_factorization, hfact, hf_supp],
    fun p hp ↦ by rw [hfact]; simp only [f, Finsupp.onFinset_apply, hp, ↓reduceIte]⟩

private lemma sum_preExp_hPP_le (d : ℤ) {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ∑ e ∈ preExp d p m, (hPP d p e : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p : ℝ) ^ m) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  by_cases hp2 : p = 2
  · subst hp2
    rw [show preExp d 2 m = if m = 1 then {1, 2, 3} else {2 * m, 2 * m + 1} by simp [preExp]]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [↓reduceIte, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton, hPP,
        show ¬ Even 1 by decide, show Even 2 from even_two, show ¬ Even 3 by decide]; norm_num
    · have hev := even_two_mul m; have hodd : ¬ Even (2 * m + 1) := by intro ⟨k, hk⟩; omega
      simp only [hm1, ↓reduceIte, Finset.sum_insert (by simp : 2 * m ∉ ({2 * m + 1} : Finset ℕ)),
        Finset.sum_singleton, hPP, show 2 * m ≠ 0 by omega, show 2 * m + 1 ≠ 0 by omega, hev, hodd,
        show (2 * m) / 2 = m by omega, Nat.cast_zero, zero_div, add_zero]
      have hdiv : ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 : ℝ) ^ (2 * m)) = 1 / ((2 : ℝ) ^ (m + 1)) := by
        push_cast; rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (m + 1) by
          rw [← pow_add]; congr 1; omega]
        field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [show ((2 : ℕ) : ℝ) =
        2 by norm_num, hdiv, one_div_le_one_div (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  · by_cases hpd : (p : ℤ) ∣ d
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      rw [show preExp d p m = if m = 1 then {1, 2, 3} else {2 * m, 2 * m + 1} by simp [preExp, hpd]]
      by_cases hm1 : m = 1
      · subst hm1
        simp only [↓reduceIte, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton, hPP,
          hp2, hpd, not_true_eq_false, Nat.reduceEqDiff, Nat.cast_zero, zero_div, zero_add]
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; field_simp [hp_pos.ne']; ring_nf; rfl
      · have hev := even_two_mul m; have hodd : ¬ Even (2 * m + 1) := by intro ⟨k, hk⟩; omega
        simp only [hm1, ↓reduceIte, Finset.sum_insert (by simp : 2 * m ∉ ({2 * m + 1} : Finset ℕ)),
          Finset.sum_singleton, hPP, hp2, hpd, not_true_eq_false, show 2 * m ≠ 0 by omega,
          show 2 * m ≠ 1 by omega, show 2 * m ≠ 2 by omega, show 2 * m ≠ 3 by omega,
          show 2 * m + 1 ≠ 0 by omega, show 2 * m + 1 ≠ 1 by omega, show 2 * m + 1 ≠ 2 by omega,
          show 2 * m + 1 ≠ 3 by omega, hev, hodd, show (2 * m) / 2 = m by omega,
          show (2 * m + 1) / 2 = m by omega]
        have hsub_le : 2 * p ^ (m - 1) ≤ p ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
          exact Nat.mul_le_mul_right _ (by omega)
        rw [Nat.cast_sub hsub_le]; push_cast
        have hpm : (p : ℝ) ^ m = (p : ℝ) * (p : ℝ) ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
        have hp2m : (p : ℝ) ^ (2 * m) = (p : ℝ) ^ m * (p : ℝ) ^ m := by rw [← pow_add, two_mul]
        rw [show (p : ℝ) ^ m / (p : ℝ) ^ (2 * m + 1) = (p : ℝ) ^ (m - 1) / (p : ℝ) ^ (2 * m) by
          rw [pow_succ, hpm]; field_simp [hp_pos.ne'], ← add_div, hp2m]
        calc ((p : ℝ) ^ m - 2 * (p : ℝ) ^ (m - 1) + (p : ℝ) ^ (m - 1)) / ((p : ℝ) ^ m * (p : ℝ) ^ m)
            ≤ (p : ℝ) ^ m / ((p : ℝ) ^ m * (p : ℝ) ^ m) := div_le_div_of_nonneg_right
              (by linarith [show (0 : ℝ) ≤ (p : ℝ) ^ (m - 1) by positivity]) (by positivity)
          _ = 1 / (p : ℝ) ^ m := by field_simp [pow_ne_zero m hp_pos.ne']
    · rw [show preExp d p m = {m} by simp [preExp, hp2, hpd], Finset.sum_singleton]
      simp only [hPP, show m ≠ 0 by omega, hp2, hpd, not_false_eq_true, ↓reduceIte]
      split_ifs <;> simp

private lemma sum_fiber_phiMap_le (d : ℤ) (N n : ℕ) (hn : 1 ≤ n) :
    ∑ a ∈ (Finset.Icc 1 N).filter (fun a ↦ phiMap d a = n), (hMult d a : ℝ) / (a : ℝ) ≤
      1 / (n : ℝ) := by
  set F := (Finset.Icc 1 N).filter (fun a ↦ phiMap d a = n)
  set P := n.primeFactors; set Box := P.pi fun p ↦ preExp d p (n.factorization p)
  have hn0 : n ≠ 0 := by omega
  let emb : ℕ → (∀ p ∈ P, ℕ) := fun a p _ ↦ a.factorization p
  have hemb_mem : ∀ a ∈ F, emb a ∈ Box := fun a ha ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨hpf, hfac⟩ := factorization_phiMap d ha.1.1; rw [ha.2] at hpf hfac
    rw [Finset.mem_pi]; intro p hp; have hpa : p ∈ a.primeFactors := hpf ▸ hp
    exact mem_preExp_of_phiExp_eq
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
      (hfac p hpa).symm
  have hemb_inj : Set.InjOn emb (F : Set ℕ) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    have h1 := (factorization_phiMap d ha₁.1.1).1; rw [ha₁.2] at h1
    have h2 := (factorization_phiMap d ha₂.1.1).1; rw [ha₂.2] at h2
    rw [← Nat.prod_factorization_pow_eq_self (by omega : a₁ ≠ 0),
      ← Nat.prod_factorization_pow_eq_self (by omega : a₂ ≠ 0), Finsupp.prod, Finsupp.prod,
      Nat.support_factorization, Nat.support_factorization, ← h1, ← h2]
    exact Finset.prod_congr rfl fun p hp ↦ by
      have hf : a₁.factorization p = a₂.factorization p := congrFun (congrFun heq p) hp; rw [hf]
  have hterm : ∀ a ∈ F, (hMult d a : ℝ) / (a : ℝ) =
      ∏ x ∈ P.attach, (hPP d x.1 (emb a x.1 x.2) : ℝ) / ((x.1 : ℝ) ^ (emb a x.1 x.2)) :=
    fun a ha ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at ha; have ha0 : a ≠ 0 := by omega
      have hpf : a.primeFactors = P := by
        have := (factorization_phiMap d ha.1.1).1; rw [ha.2] at this; exact this.symm
      have hnum : (hMult d a : ℝ) = ∏ p ∈ P, (hPP d p (a.factorization p) : ℝ) := by
        simp only [hMult, multOf, ha0, ↓reduceIte, hpf, Nat.cast_prod]
      have hden : (a : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (a.factorization p)) := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha0, Finsupp.prod,
          Nat.support_factorization, hpf]
        push_cast; rfl
      rw [hnum, hden, ← Finset.prod_div_distrib, ← Finset.prod_attach P]
  calc ∑ a ∈ F, (hMult d a : ℝ) / (a : ℝ)
      = ∑ f ∈ F.image emb, ∏ x ∈ P.attach,
        (hPP d x.1 (f x.1 x.2) : ℝ) / ((x.1 : ℝ) ^ (f x.1 x.2)) := by
        rw [Finset.sum_image hemb_inj]; exact Finset.sum_congr rfl hterm
    _ ≤ ∑ f ∈ Box, ∏ x ∈ P.attach, (hPP d x.1 (f x.1 x.2) : ℝ) / ((x.1 : ℝ) ^ (f x.1 x.2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hemb_mem)
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    _ = ∏ p ∈ P, ∑ e ∈ preExp d p (n.factorization p), (hPP d p e : ℝ) / ((p : ℝ) ^ e) :=
        (Finset.prod_sum P _ fun p e ↦ (hPP d p e : ℝ) / ((p : ℝ) ^ e)).symm
    _ ≤ ∏ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ (n.factorization p)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦
          sum_preExp_hPP_le d (Nat.mem_primeFactors.mp hp).1
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
    _ = 1 / (n : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]; congr 1
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod,
          Nat.support_factorization]
        push_cast; rfl

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hpos; · simp
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hN_pos hN1_pos)
    rw [Real.log_div hN_pos.ne' hN1_pos.ne',
      show (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -(1 / ((N + 1 : ℕ) : ℝ)) by
        push_cast; field_simp [hN1_pos.ne']; ring] at hl
    linarith [ih hpos]

/-! ### Section 5: Schur Period Bound and Regulator-Distance Sandwich -/

/-- **Sharper elementary Schur period bound**: for every positive nonsquare integer `d`
(including non-squarefree `d`), `sqrtCFPeriod d ≤ √d * (2 + log d)`. -/
theorem sqrtCFPeriod_le_sqrt_mul_two_add_log {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    (sqrtCFPeriod d : ℝ) ≤ Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ)) := by
  set N : ℕ := ⌊Real.sqrt (d : ℝ)⌋₊
  have hN_pos : 1 ≤ N := Nat.le_floor (by exact_mod_cast (one_lt_sqrt_int hd hns).le)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt (d : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hL_le : sqrtCFPeriod d ≤ 2 * ∑ Q ∈ Finset.Icc 1 N, ∑ a ∈ Q.divisors, hMult d a :=
    (sqrtCFPeriod_le_two_mul_sum_rhoPrim hd hns).trans (Nat.mul_le_mul_left 2
      (Finset.sum_le_sum fun Q hQ ↦ (rhoPrim_le_bMult d Q (Finset.mem_Icc.mp hQ).1).trans
        (le_of_eq (bMult_eq_sum_divisors_hMult d Q (Finset.mem_Icc.mp hQ).1))))
  have hswap : ∑ Q ∈ Finset.Icc 1 N, ∑ a ∈ Q.divisors, hMult d a =
      ∑ a ∈ Finset.Icc 1 N, hMult d a * (N / a) := by
    have h1 : ∑ Q ∈ Finset.Icc 1 N, ∑ a ∈ Q.divisors, hMult d a =
        ∑ Q ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 N, if a ∣ Q then hMult d a else 0 :=
      Finset.sum_congr rfl fun Q hQ ↦ by
        rw [Finset.mem_Icc] at hQ; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext a; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨h, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),
          (Nat.le_of_dvd (by omega) h).trans hQ.2⟩, h⟩, fun ⟨_, h⟩ ↦ ⟨h, by omega⟩⟩
    rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1; have hcard : ((Finset.Icc 1 N).filter (a ∣ ·)).card = (Finset.Icc 1 (N / a)).card :=
      Finset.card_bij (fun Q _ ↦ Q / a)
        (fun Q hQ ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hQ
                       exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hQ.2)
                         (by omega), Nat.div_le_div_right hQ.1.2⟩)
        (fun Q₁ h₁ Q₂ h₂ heq ↦ by rw [Finset.mem_filter] at h₁ h₂
                                  rw [← Nat.mul_div_cancel' h₁.2, ← Nat.mul_div_cancel' h₂.2, heq])
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk
                       exact ⟨a * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                         ⟨Nat.mul_pos (by omega) (by omega), (Nat.mul_le_mul_left a hk.2).trans
                           (Nat.mul_div_le N a)⟩, dvd_mul_right a k⟩,
                         Nat.mul_div_cancel_left k (by omega)⟩)
    rw [hcard]; simp [Nat.card_Icc]
  have hsum_real : (∑ a ∈ Finset.Icc 1 N, (hMult d a * (N / a) : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
    have hdiv_le : ∑ a ∈ Finset.Icc 1 N, ((hMult d a * (N / a) : ℕ) : ℝ) ≤
        (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (hMult d a : ℝ) / (a : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha ↦ ?_
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      push_cast; have hq : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) :=
        (le_div_iff₀ haR).mpr (by exact_mod_cast Nat.div_mul_le_self N a)
      linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) (hMult d a)),
        show (hMult d a : ℝ) * ((N : ℝ) / (a : ℝ)) = (N : ℝ) * ((hMult d a : ℝ) / (a : ℝ)) by ring]
    have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := Finset.Icc 1 N)
      (g := phiMap d) (f := fun a ↦ (hMult d a : ℝ) / (a : ℝ)) fun a ha ↦ by
        rw [Finset.mem_Icc] at ha ⊢; exact ⟨(phiMap_pos_and_le d ha.1).1,
          (phiMap_pos_and_le d ha.1).2.trans ha.2⟩).symm
    calc (∑ a ∈ Finset.Icc 1 N, (hMult d a * (N / a) : ℕ) : ℝ)
        = ∑ a ∈ Finset.Icc 1 N, ((hMult d a * (N / a) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (hMult d a : ℝ) / (a : ℝ) := hdiv_le
      _ ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
          rw [hpart]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦
            sum_fiber_phiMap_le d N n (Finset.mem_Icc.mp hn).1) hN_posR.le
  have hL_real : (sqrtCFPeriod d : ℝ) ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    have h1 : (sqrtCFPeriod d : ℝ) ≤ 2 * (∑ a ∈ Finset.Icc 1 N, (hMult d a * (N / a) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← hswap]; exact_mod_cast hL_le
    linarith [h1.trans (mul_le_mul_of_nonneg_left hsum_real (by norm_num)),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N hN_pos)
        hN_posR.le) (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog_N : Real.log (N : ℝ) ≤ (1 / 2) * Real.log (d : ℝ) := by
    have := Real.log_le_log hN_posR hN_le_sqrt
    rw [Real.log_sqrt (by exact_mod_cast hd.le)] at this; linarith
  have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN_pos)]
  calc (sqrtCFPeriod d : ℝ) ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := hL_real
    _ ≤ 2 * Real.sqrt (d : ℝ) * (1 + (1 / 2) * Real.log (d : ℝ)) := by nlinarith
    _ = Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ)) := by ring

/-- **Schur period bound and regulator-distance sandwich**: for every positive nonsquare integer `d`
(including non-squarefree `d`), letting `ω = √d + ⌊√d⌋`, `L = sqrtCFPeriod d`, and
`ε₁ = pellRealVal d (fundamentalPellSolution hd hns)`:
1. `L ≤ 2 * √d * log(4 * d)` (Schur's bound),
2. `(L / 2) * log 2 ≤ shanksDistance ω L`,
3. `shanksDistance ω L ≤ log ε₁`, and
4. `log ε₁ ≤ 2 * L * log(2 * √d + 1)`. -/
theorem pellFundamentalUnit_cfPeriod_schurBound {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    (sqrtCFPeriod d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) * Real.log (4 * (d : ℝ)) ∧
      ((sqrtCFPeriod d : ℝ) / 2) * Real.log 2 ≤
        shanksDistance (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) (sqrtCFPeriod d) ∧
      shanksDistance (Real.sqrt d + (⌊Real.sqrt d⌋ : ℝ)) (sqrtCFPeriod d) ≤
        Real.log (pellRealVal d (fundamentalPellSolution hd hns)) ∧
      Real.log (pellRealVal d (fundamentalPellSolution hd hns)) ≤
        2 * (sqrtCFPeriod d : ℝ) * Real.log (2 * Real.sqrt (d : ℝ) + 1) := by
  set ω := Real.sqrt d + (⌊Real.sqrt (d : ℝ)⌋ : ℝ)
  set L := sqrtCFPeriod d; set f := fundamentalPellSolution hd hns
  have hd2 := two_le_of_pos_not_isSquare hd hns; have hd_posR : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_posR
  have hper := isPurelyPeriodicWith_sqrt_add_floor hd hns
  have hadd := shanksDistance_sqrt_add_floor_regulator_additivity hd hns
  have hschur : (L : ℝ) ≤ 2 * Real.sqrt (d : ℝ) * Real.log (4 * (d : ℝ)) := by
    have hlog4d : Real.log (4 * (d : ℝ)) = 2 * Real.log 2 + Real.log (d : ℝ) := by
      rw [Real.log_mul (by norm_num) hd_posR.ne', show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.log_pow]; push_cast; ring
    have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have : 2 + Real.log (d : ℝ) ≤ 2 * Real.log (4 * (d : ℝ)) := by
      rw [hlog4d]; linarith [Real.log_two_gt_d9]
    nlinarith [sqrtCFPeriod_le_sqrt_mul_two_add_log hd hns]
  have hlow : ((L : ℝ) / 2) * Real.log 2 ≤ shanksDistance ω L := by
    have hξ1 : ∀ k, 1 < Dynamics.cfIter ω k :=
      fun k ↦ (isPurelyPeriodicWith_cfIter_local hper k).one_lt
    have hpair : ∀ k, (2 : ℝ) ≤ Dynamics.cfIter ω k * Dynamics.cfIter ω (k + 1) := fun k ↦ by
      have ha1 : (1 : ℝ) ≤ (Dynamics.cfPartQuot ω k : ℝ) := by
        exact_mod_cast hper.one_le_cfPartQuot k
      have hfr_pos : 0 < Int.fract (Dynamics.cfIter ω k) :=
        lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ (Dynamics.irrational_cfIter hper.irrational k)
          ⟨(⌊Dynamics.cfIter ω k⌋ : ℚ),
            by push_cast; linarith [Int.floor_add_fract (Dynamics.cfIter ω k)]⟩
      have hmul : (Dynamics.cfIter ω k - (Dynamics.cfPartQuot ω k : ℝ)) *
          Dynamics.cfIter ω (k + 1) = 1 := by
        rw [show Dynamics.cfIter ω k - (Dynamics.cfPartQuot ω k : ℝ) =
          Int.fract (Dynamics.cfIter ω k) by rw [Int.fract, Dynamics.cfPartQuot_def],
          Dynamics.cfIter_succ, mul_inv_cancel₀ hfr_pos.ne']
      nlinarith [hξ1 (k + 1)]
    have hshift : ∏ k ∈ Finset.range L, Dynamics.cfIter ω (k + 1) =
        ∏ k ∈ Finset.range L, Dynamics.cfIter ω k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (sqrtCFPeriod_pos hd hns); change L = m + 1 at hm
      rw [hm, Finset.prod_range_succ, Finset.prod_range_succ', Dynamics.cfIter_zero, ← hm,
        hper.cfIter_eq_self, mul_comm]
    set P := ∏ k ∈ Finset.range L, Dynamics.cfIter ω k; have hP_sq : (2 : ℝ) ^ L ≤ P ^ 2 := by
      calc (2 : ℝ) ^ L = ∏ _k ∈ Finset.range L, (2 : ℝ) := by simp
        _ ≤ ∏ k ∈ Finset.range L, (Dynamics.cfIter ω k * Dynamics.cfIter ω (k + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun k _ ↦ hpair k)
        _ = P ^ 2 := by rw [Finset.prod_mul_distrib, hshift, sq]
    have hlog_sq := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L) hP_sq
    rw [Real.log_pow, Real.log_pow, ← shanksDistance_def] at hlog_sq; push_cast at hlog_sq; linarith
  have hsh_nn := shanksDistance_nonneg hper.irrational hper.one_lt.le L
  have hsh_le_R : shanksDistance ω L ≤ Real.log (pellRealVal d f) :=
    (Nat.even_or_odd L).elim (fun h ↦ le_of_eq (hadd.2.2.1 h))
      fun h ↦ by linarith [(hadd.2.2.2 h).1]
  have hR_le_2sh : Real.log (pellRealVal d f) ≤ 2 * shanksDistance ω L :=
    (Nat.even_or_odd L).elim (fun h ↦ by linarith [hadd.2.2.1 h])
      fun h ↦ le_of_eq (hadd.2.2.2 h).1.symm
  have hup : Real.log (pellRealVal d f) ≤ 2 * (L : ℝ) * Real.log (2 * Real.sqrt (d : ℝ) + 1) := by
    have hinv := sqrtCycle_invariants hd hns
    have hξ_le : ∀ k, Dynamics.cfIter ω k ≤ 2 * Real.sqrt (d : ℝ) + 1 := fun k ↦ by
      obtain ⟨hQk, _, hiter, _, ⟨_, hPle⟩, _, _⟩ := hinv k
      have hP_le : (sqrtCycleP d k : ℝ) ≤ Real.sqrt (d : ℝ) :=
        (show (sqrtCycleP d k : ℝ) ≤ (⌊Real.sqrt (d : ℝ)⌋ : ℝ) by exact_mod_cast hPle).trans
          (Int.floor_le _)
      rw [hiter]; exact (div_le_div_of_nonneg_left (by linarith) zero_lt_one
        (by exact_mod_cast (by omega : 1 ≤ sqrtCycleQ d k))).trans (by linarith)
    have hprod_pos : 0 < ∏ k ∈ Finset.range L, Dynamics.cfIter ω k :=
      Finset.prod_pos fun k _ ↦ zero_lt_one.trans (isPurelyPeriodicWith_cfIter_local hper k).one_lt
    have hprod_le : ∏ k ∈ Finset.range L, Dynamics.cfIter ω k ≤ (2 * Real.sqrt (d : ℝ) + 1) ^ L :=
      by simpa using Finset.prod_le_prod₀ (s := Finset.range L) (fun k _ ↦
        (zero_lt_one.trans (isPurelyPeriodicWith_cfIter_local hper k).one_lt).le) fun k _ ↦ hξ_le k
    have hsh_up : shanksDistance ω L ≤ (L : ℝ) * Real.log (2 * Real.sqrt (d : ℝ) + 1) := by
      rw [shanksDistance_def, ← Real.log_pow]; exact Real.log_le_log hprod_pos hprod_le
    linarith
  exact ⟨hschur, hlow, hsh_le_R, hup⟩

/-! ### Section 6: Concrete Non-Vacuity Witnesses (`d = 2, 3, 7, 12`) -/

private lemma cfIter_one_eq_of_mul {x y : ℝ} {a : ℤ} (h1 : (a : ℝ) ≤ x) (h2 : x < (a : ℝ) + 1)
    (hmul : (x - (a : ℝ)) * y = 1) : Dynamics.cfIter x 1 = y ∧ Dynamics.cfPartQuot x 0 = a := by
  have hfl : ⌊x⌋ = a := Int.floor_eq_iff.mpr ⟨h1, h2⟩
  exact ⟨by rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, Int.fract, hfl,
    inv_eq_of_mul_eq_one_right hmul], by rw [Dynamics.cfPartQuot_zero, hfl]⟩

private lemma sqrt_witness_setup {d n : ℤ} (h0 : 0 < d) (hn : 0 ≤ n) (h1 : n ^ 2 < d)
    (h2 : d < (n + 1) ^ 2) :
    ¬ IsSquare d ∧ Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) ∧ (n : ℝ) < Real.sqrt (d : ℝ) ∧
      Real.sqrt (d : ℝ) < (n : ℝ) + 1 ∧ ⌊Real.sqrt (d : ℝ)⌋ = n ∧
      Real.sqrt (d : ℝ) + (⌊Real.sqrt (d : ℝ)⌋ : ℝ) = Real.sqrt (d : ℝ) + (n : ℝ) := by
  have hns : ¬ IsSquare d := by
    rintro ⟨k, hk⟩; rcases le_or_gt 0 k with hk0 | hk0
    · rcases le_or_gt k n with _ | _ <;> nlinarith
    · rcases le_or_gt (-k) n with _ | _ <;> nlinarith
  have hlo : (n : ℝ) < Real.sqrt (d : ℝ) := by
    rw [Real.lt_sqrt (by exact_mod_cast hn)]; exact_mod_cast h1
  have hhi : Real.sqrt (d : ℝ) < (n : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by exact_mod_cast (by omega : 0 < n + 1))]; exact_mod_cast h2
  have hfl : ⌊Real.sqrt (d : ℝ)⌋ = n := Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩
  exact ⟨hns, Real.sq_sqrt (by exact_mod_cast h0.le), hlo, hhi, hfl, by rw [hfl]⟩

private lemma sqrtCFPeriod_eq_two_of {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) {y : ℝ}
    (hs1 : Dynamics.cfIter (Real.sqrt d + (⌊Real.sqrt (d : ℝ)⌋ : ℝ)) 1 = y)
    (hne : y ≠ Real.sqrt d + (⌊Real.sqrt (d : ℝ)⌋ : ℝ))
    (hs2 : Dynamics.cfIter y 1 = Real.sqrt d + (⌊Real.sqrt (d : ℝ)⌋ : ℝ)) : sqrtCFPeriod d = 2 := by
  set ω := Real.sqrt d + (⌊Real.sqrt (d : ℝ)⌋ : ℝ); have h2 : Dynamics.cfIter ω 2 = ω := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Dynamics.cfIter_add, hs1]; exact hs2
  have hper2 : Real.IsPurelyPeriodicWith ω 2 :=
    (Real.isPurelyPeriodicWith_iff_cfIter_eq (isPurelyPeriodicWith_sqrt_add_floor hd hns).irrational
      (by decide : 1 ≤ 2)).mpr h2
  have : sqrtCFPeriod d ≠ 1 := fun h ↦
    hne ((h ▸ (isPurelyPeriodicWith_sqrt_add_floor hd hns).cfIter_eq_self).symm.trans hs1).symm
  have := (isPrimitivePeriod_sqrt_add_floor hd hns).2 2 hper2; have := sqrtCFPeriod_pos hd hns
  omega

/-- Non-vacuity witness at `d = 2`: `sqrtCFPeriod 2 = 1` (odd), negative Pell is solvable, and
`2 * shanksDistance (√2 + 1) 1 = log ε₁`. -/
private theorem pell_d2_cycle_witness :
    ∃ (hd : (0 : ℤ) < 2) (hns : ¬ IsSquare (2 : ℤ)),
      sqrtCFPeriod 2 = 1 ∧ Odd (sqrtCFPeriod 2) ∧ (∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = -1) ∧
        2 * shanksDistance (Real.sqrt 2 + (⌊Real.sqrt (2 : ℝ)⌋ : ℝ)) 1 =
          Real.log (pellRealVal 2 (fundamentalPellSolution hd hns)) := by
  have hd : (0 : ℤ) < 2 := (by norm_num); obtain ⟨hns, hsq, h1, h2, _, hω⟩ :=
    sqrt_witness_setup hd (n := 1) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hsq h1 h2
  have hs1 : Dynamics.cfIter (Real.sqrt ((2 : ℤ) : ℝ) + (⌊Real.sqrt ((2 : ℤ) : ℝ)⌋ : ℝ)) 1 =
      Real.sqrt ((2 : ℤ) : ℝ) + (⌊Real.sqrt ((2 : ℤ) : ℝ)⌋ : ℝ) := (cfIter_one_eq_of_mul (a := 2)
    (by rw [hω]; push_cast; linarith) (by rw [hω]; push_cast; linarith)
    (by rw [hω]; push_cast; linear_combination hsq)).1
  have hirr := (isPurelyPeriodicWith_sqrt_add_floor hd hns).irrational
  have hL1 : sqrtCFPeriod 2 = 1 := le_antisymm ((isPrimitivePeriod_sqrt_add_floor hd hns).2 1
    ((Real.isPurelyPeriodicWith_iff_cfIter_eq hirr le_rfl).mpr hs1)) (sqrtCFPeriod_pos hd hns)
  have hodd : Odd (sqrtCFPeriod 2) := hL1 ▸ odd_one
  refine ⟨hd, hns, hL1, hodd, (negativePellSolvable_iff_oddCFPeriod hd hns).mpr hodd, ?_⟩
  simpa [hL1] using ((shanksDistance_sqrt_add_floor_regulator_additivity hd hns).2.2.2 hodd).1

/-- Non-vacuity witness at `d = 3`: `sqrtCFPeriod 3 = 2` (even), negative Pell is unsolvable, and
`shanksDistance (√3 + 1) 2 = log ε₁`. -/
private theorem pell_d3_cycle_witness :
    ∃ (hd : (0 : ℤ) < 3) (hns : ¬ IsSquare (3 : ℤ)),
      sqrtCFPeriod 3 = 2 ∧ Even (sqrtCFPeriod 3) ∧ ¬ (∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = -1) ∧
        shanksDistance (Real.sqrt 3 + (⌊Real.sqrt (3 : ℝ)⌋ : ℝ)) 2 =
          Real.log (pellRealVal 3 (fundamentalPellSolution hd hns)) := by
  have hd : (0 : ℤ) < 3 := (by norm_num); obtain ⟨hns, hsq, h1, h2, _, hω⟩ :=
    sqrt_witness_setup hd (n := 1) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hsq h1 h2
  have hL2 : sqrtCFPeriod 3 = 2 := sqrtCFPeriod_eq_two_of hd hns (y := (Real.sqrt 3 + 1) / 2)
    (cfIter_one_eq_of_mul (a := 2) (by rw [hω]; push_cast; linarith)
      (by rw [hω]; push_cast; linarith) (by rw [hω]; push_cast; linear_combination (1/2 : ℝ)*hsq)).1
    (by rw [hω]; push_cast; linarith)
    (cfIter_one_eq_of_mul (a := 1) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [hω]; push_cast; linear_combination (1 / 2 : ℝ) * hsq)).1
  exact ⟨hd, hns, hL2, hL2 ▸ even_two,
    fun h ↦ absurd (hL2 ▸ (negativePellSolvable_iff_oddCFPeriod hd hns).mp h) (by decide), by
      simpa [hL2] using
        (shanksDistance_sqrt_add_floor_regulator_additivity hd hns).2.2.1 (hL2 ▸ even_two)⟩

/-- Non-vacuity witness at `d = 7`: palindromic continued fraction `[2; 1, 1, 1, 4]`
of period `4`. -/
private theorem pell_d7_palindromic_witness :
    sqrtCFPeriod 7 = 4 ∧
      IsPalindromicSqrtPeriod (fun n ↦ (Dynamics.cfPartQuotNat (Real.sqrt 7) n : ℤ)) 4 ∧
      Dynamics.cfPartQuot (Real.sqrt 7) 0 = 2 ∧ Dynamics.cfPartQuot (Real.sqrt 7) 1 = 1 ∧
      Dynamics.cfPartQuot (Real.sqrt 7) 2 = 1 ∧ Dynamics.cfPartQuot (Real.sqrt 7) 3 = 1 ∧
      Dynamics.cfPartQuot (Real.sqrt 7) 4 = 4 := by
  have hd : (0 : ℤ) < 7 := (by norm_num); obtain ⟨hns, hsq, h2, h3, hfl, hω⟩ :=
    sqrt_witness_setup hd (n := 2) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hsq h2 h3 hfl; set ω : ℝ := Real.sqrt ((7 : ℤ) : ℝ) + (⌊Real.sqrt ((7 : ℤ) : ℝ)⌋ : ℝ)
  have hs1 := cfIter_one_eq_of_mul (x := ω) (y := (Real.sqrt 7 + 2) / 3) (a := 4)
    (by rw [hω]; push_cast; linarith) (by rw [hω]; push_cast; linarith)
    (by rw [hω]; push_cast; linear_combination (1 / 3 : ℝ) * hsq)
  have hs2 := cfIter_one_eq_of_mul (x := (Real.sqrt 7 + 2) / 3) (y := (Real.sqrt 7 + 1) / 2)
    (a := 1) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linear_combination (1 / 6 : ℝ) * hsq)
  have hs3 := cfIter_one_eq_of_mul (x := (Real.sqrt 7 + 1) / 2) (y := (Real.sqrt 7 + 1) / 3)
    (a := 1) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linear_combination (1 / 6 : ℝ) * hsq)
  have hs4 := cfIter_one_eq_of_mul (x := (Real.sqrt 7 + 1) / 3) (y := ω) (a := 1)
    (by push_cast; linarith) (by push_cast; linarith)
    (by rw [hω]; push_cast; linear_combination (1 / 3 : ℝ) * hsq)
  have hi2 : Dynamics.cfIter ω 2 = (Real.sqrt 7 + 1) / 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Dynamics.cfIter_add, hs1.1]; exact hs2.1
  have hi3 : Dynamics.cfIter ω 3 = (Real.sqrt 7 + 1) / 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Dynamics.cfIter_add, hi2]; exact hs3.1
  have hi4 : Dynamics.cfIter ω 4 = ω := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Dynamics.cfIter_add, hi3]; exact hs4.1
  have hirr := (isPurelyPeriodicWith_sqrt_add_floor hd hns).irrational
  have hle4 := (isPrimitivePeriod_sqrt_add_floor hd hns).2 4
    ((Real.isPurelyPeriodicWith_iff_cfIter_eq hirr (by decide : 1 ≤ 4)).mpr hi4)
  have hself : Dynamics.cfIter ω (sqrtCFPeriod 7) = ω :=
    (isPurelyPeriodicWith_sqrt_add_floor hd hns).cfIter_eq_self
  have hL4 : sqrtCFPeriod 7 = 4 := by
    have := sqrtCFPeriod_pos hd hns
    rcases (by omega : sqrtCFPeriod 7 = 1 ∨ sqrtCFPeriod 7 = 2 ∨ sqrtCFPeriod 7 = 3 ∨
        sqrtCFPeriod 7 = 4) with h | h | h | h
    · rw [h, hs1.1, hω] at hself; push_cast at hself; linarith
    · rw [h, hi2, hω] at hself; push_cast at hself; linarith
    · rw [h, hi3, hω] at hself; push_cast at hself; linarith
    · exact h
  have hsh : ∀ k, Dynamics.cfPartQuot (Real.sqrt 7) (k + 1) = Dynamics.cfPartQuot ω (k + 1) :=
    fun k ↦ by
      rw [Dynamics.cfPartQuot_def, Dynamics.cfPartQuot_def,
        Dynamics.cfIter_succ_eq_cfIter_inv_fract, Dynamics.cfIter_succ_eq_cfIter_inv_fract]
      dsimp only [ω]; push_cast; rw [Int.fract_add_intCast]
  refine ⟨hL4, by simpa [hL4] using sqrt_cfPeriod_palindromic hd hns,
    by rw [Dynamics.cfPartQuot_zero]; exact hfl,
    by rw [hsh 0, Dynamics.cfPartQuot_def, hs1.1, ← Dynamics.cfPartQuot_zero]; exact hs2.2,
    by rw [hsh 1, Dynamics.cfPartQuot_def, hi2, ← Dynamics.cfPartQuot_zero]; exact hs3.2,
    by rw [hsh 2, Dynamics.cfPartQuot_def, hi3, ← Dynamics.cfPartQuot_zero]; exact hs4.2,
    by rw [hsh 3, Dynamics.cfPartQuot_def, hi4, ← Dynamics.cfPartQuot_zero]; exact hs1.2⟩

/-- Non-vacuity witness at non-squarefree `d = 12 = 4 * 3`: `sqrtCFPeriod 12 = 2` (even), negative
Pell is unsolvable, and Schur's period bound holds. -/
private theorem pell_d12_nonsquarefree_witness :
    sqrtCFPeriod 12 = 2 ∧ Even (sqrtCFPeriod 12) ∧ ¬ (∃ x y : ℤ, x ^ 2 - 12 * y ^ 2 = -1) ∧
      (sqrtCFPeriod 12 : ℝ) ≤ 2 * Real.sqrt (12 : ℝ) * Real.log (4 * (12 : ℝ)) := by
  have hd : (0 : ℤ) < 12 := (by norm_num); obtain ⟨hns, hsq, h3, h4, _, hω⟩ :=
    sqrt_witness_setup hd (n := 3) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hsq h3 h4
  have hL2 : sqrtCFPeriod 12 = 2 := sqrtCFPeriod_eq_two_of hd hns (y := (Real.sqrt 12 + 3) / 3)
    (cfIter_one_eq_of_mul (a := 6) (by rw [hω]; push_cast; linarith)
      (by rw [hω]; push_cast; linarith) (by rw [hω]; push_cast; linear_combination (1/3 : ℝ)*hsq)).1
    (by rw [hω]; push_cast; linarith)
    (cfIter_one_eq_of_mul (a := 2) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [hω]; push_cast; linear_combination (1 / 3 : ℝ) * hsq)).1
  exact ⟨hL2, hL2 ▸ even_two,
    fun h ↦ absurd (hL2 ▸ (negativePellSolvable_iff_oddCFPeriod hd hns).mp h) (by decide),
    by simpa using (pellFundamentalUnit_cfPeriod_schurBound hd hns).1⟩

end PaperLib.NumberTheory.Pell

end
