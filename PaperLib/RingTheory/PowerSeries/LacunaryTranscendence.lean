/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Mahler's Gap Rigidity Theorem for Strongly Lacunary Power Series

This module formalizes Mahler's gap rigidity theorem for strongly lacunary formal power series
and its analytic counterpart on the open unit disc (`Metric.ball (0 : ℂ) 1`), following
K. Mahler, *Lectures on Transcendental Numbers* (1976), Chapter II.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.PowerSeries.HasStrongGaps`: a formal power series `F = ∑ aₖ Xᵏ` has strong gaps if
  there exist index sequences `0 < sₙ < uₙ ≤ sₙ₊₁` with `a_{sₙ} ≠ 0`, `a_{uₙ} ≠ 0`, `aₖ = 0` for
  `sₙ < k < uₙ`, and `uₙ / sₙ → ∞`.
* `PaperLib.PowerSeries.IsTranscendentalOnBall`: a complex function `f : ℂ → ℂ` is analytic on the
  open unit disc `Metric.ball 0 1` and satisfies no nontrivial polynomial identity over `ℂ[z]`
  (equivalently, over `ℂ(z)` away from the poles of the rational coefficients).

## Main results

* `PaperLib.PowerSeries.HasStrongGaps.ne_zero`,
  `PaperLib.PowerSeries.HasStrongGaps.map_of_injective`,
  `PaperLib.PowerSeries.HasStrongGaps.map`, and `PaperLib.PowerSeries.HasStrongGaps.C_mul`:
  basic non-vanishing, embedding, and scaling stability of strong gaps.
* `PaperLib.PowerSeries.HasStrongGaps.derivative` and
  `PaperLib.PowerSeries.HasStrongGaps.iterate_derivative`: over a field of characteristic zero,
  formal differentiation preserves strong gaps.
* `PaperLib.PowerSeries.not_aeval_polynomial_eq_zero_of_hasStrongGaps`: over any field `K`, a
  strongly lacunary power series `F : PowerSeries K` satisfies `P(F) ≠ 0` for every nonzero
  bivariate polynomial `P : Polynomial (Polynomial K)`.
* `PaperLib.PowerSeries.transcendental_ratFunc_of_hasStrongGaps`: over any field `K`, a strongly
  lacunary power series `F : PowerSeries K` is transcendental over `RatFunc K` inside
  `LaurentSeries K`.
* `PaperLib.PowerSeries.IsTranscendentalOnBall.analyticOn`,
  `PaperLib.PowerSeries.IsTranscendentalOnBall.analyticOnNhd`,
  `PaperLib.PowerSeries.IsTranscendentalOnBall.not_forall_polynomial_eval_eq_zero`,
  `PaperLib.PowerSeries.IsTranscendentalOnBall.ne_zero`, and
  `PaperLib.PowerSeries.isTranscendentalOnBall_iff_ratFunc`: projection API and equivalence
  between polynomial `ℂ[z][Y]` and rational-function `ℂ(z)[Y]` transcendence on `Metric.ball 0 1`.
* `PaperLib.PowerSeries.isTranscendentalOnBall_of_hasStrongGaps`: if `F : PowerSeries ℂ`
  converges on the open unit disc (`PowerSeries.OnOpenDisc 1 F`) and has strong gaps, then the
  analytic function `z ↦ PowerSeries.evalAt F z` is transcendental on `Metric.ball 0 1`.

## References

* K. Mahler, *Lectures on Transcendental Numbers*, Lecture Notes in Mathematics **546**,
  Springer-Verlag, Berlin, 1976, `doi:10.1007/bfb0081107`.
* K. Nishioka, *Mahler Functions and Transcendence*, Lecture Notes in Mathematics **1631**,
  Springer-Verlag, Berlin, 1996, `doi:10.1007/bfb0093672`.
* R. Remmert, *Theory of Complex Functions*, Graduate Texts in Mathematics **122**,
  Springer-Verlag, New York, 1991, `doi:10.1007/978-1-4612-0939-3`.

## Tags

formal power series, lacunary series, Mahler theorem, transcendence, open disc
-/

public section

open Filter
open scoped Topology LaurentSeries RatFunc

namespace PaperLib.PowerSeries

section FormalLacunary

/-- A formal power series `F = ∑_{k ≥ 0} a_k X^k` has *strong gaps* if there exist sequences of
positive integers `(s_n)` and `(u_n)` with `0 < s_n < u_n ≤ s_{n+1}` such that `a_{s_n} ≠ 0`,
`a_{u_n} ≠ 0`, `a_k = 0` for all `s_n < k < u_n`, and `u_n / s_n → ∞` as `n → ∞`. -/
@[expose]
def HasStrongGaps {K : Type*} [Semiring K] (F : _root_.PowerSeries K) : Prop :=
  ∃ s u : ℕ → ℕ,
    (∀ n, 0 < s n ∧ s n < u n ∧ u n ≤ s (n + 1)) ∧
    (∀ n, _root_.PowerSeries.coeff (s n) F ≠ 0 ∧ _root_.PowerSeries.coeff (u n) F ≠ 0) ∧
    (∀ n k, s n < k → k < u n → _root_.PowerSeries.coeff k F = 0) ∧
    Tendsto (fun n ↦ (u n : ℝ) / (s n : ℝ)) atTop atTop

/-- Definitional unfolding of `PaperLib.PowerSeries.HasStrongGaps`. -/
theorem hasStrongGaps_def {K : Type*} [Semiring K] (F : _root_.PowerSeries K) :
    HasStrongGaps F ↔
      ∃ s u : ℕ → ℕ,
        (∀ n, 0 < s n ∧ s n < u n ∧ u n ≤ s (n + 1)) ∧
        (∀ n, _root_.PowerSeries.coeff (s n) F ≠ 0 ∧ _root_.PowerSeries.coeff (u n) F ≠ 0) ∧
        (∀ n k, s n < k → k < u n → _root_.PowerSeries.coeff k F = 0) ∧
        Tendsto (fun n ↦ (u n : ℝ) / (s n : ℝ)) atTop atTop :=
  Iff.rfl

/-- Over a ring with no zero divisors, `a_{s_n} ≠ 0 ∧ a_{u_n} ≠ 0` is equivalent to
`a_{s_n} * a_{u_n} ≠ 0`. -/
theorem hasStrongGaps_iff_mul_ne_zero {K : Type*} [Semiring K] [NoZeroDivisors K]
    (F : _root_.PowerSeries K) :
    HasStrongGaps F ↔
      ∃ s u : ℕ → ℕ,
        (∀ n, 0 < s n ∧ s n < u n ∧ u n ≤ s (n + 1)) ∧
        (∀ n, _root_.PowerSeries.coeff (s n) F * _root_.PowerSeries.coeff (u n) F ≠ 0) ∧
        (∀ n k, s n < k → k < u n → _root_.PowerSeries.coeff k F = 0) ∧
        Tendsto (fun n ↦ (u n : ℝ) / (s n : ℝ)) atTop atTop := by
  simp only [hasStrongGaps_def, mul_ne_zero_iff]

/-- Every strongly lacunary formal power series is nonzero. -/
theorem HasStrongGaps.ne_zero {K : Type*} [Semiring K] {F : _root_.PowerSeries K}
    (hF : HasStrongGaps F) : F ≠ 0 := by
  obtain ⟨s, _, _, hne, _, _⟩ := hF
  intro hF0
  exact (hne 0).1 (by simp [hF0])

/-- Injective ring homomorphisms preserve strong gaps of formal power series. -/
theorem HasStrongGaps.map_of_injective {K L : Type*} [Semiring K] [Semiring L]
    {φ : K →+* L} (hφ : Function.Injective φ) {F : _root_.PowerSeries K}
    (hF : HasStrongGaps F) : HasStrongGaps (F.map φ) := by
  obtain ⟨s, u, hsu, hne, hzero, hlim⟩ := hF
  refine ⟨s, u, hsu, fun n ↦ ?_, fun n k hk1 hk2 ↦ ?_, hlim⟩
  · simp only [_root_.PowerSeries.coeff_map, ne_eq, map_eq_zero_iff φ hφ]
    exact hne n
  · simp [_root_.PowerSeries.coeff_map, hzero n k hk1 hk2]

/-- Ring homomorphisms out of a field into a nontrivial semiring preserve strong gaps. -/
theorem HasStrongGaps.map {K L : Type*} [Field K] [Semiring L] [Nontrivial L]
    (φ : K →+* L) {F : _root_.PowerSeries K} (hF : HasStrongGaps F) :
    HasStrongGaps (F.map φ) :=
  hF.map_of_injective φ.injective

/-- Left multiplication by a nonzero constant preserves strong gaps over a semiring without
zero divisors. -/
theorem HasStrongGaps.C_mul {K : Type*} [Semiring K] [NoZeroDivisors K]
    {c : K} (hc : c ≠ 0) {F : _root_.PowerSeries K} (hF : HasStrongGaps F) :
    HasStrongGaps (_root_.PowerSeries.C c * F) := by
  obtain ⟨s, u, hsu, hne, hzero, hlim⟩ := hF
  refine ⟨s, u, hsu, fun n ↦ ?_, fun n k hk1 hk2 ↦ ?_, hlim⟩
  · simp only [_root_.PowerSeries.coeff_C_mul]
    exact ⟨mul_ne_zero hc (hne n).1, mul_ne_zero hc (hne n).2⟩
  · simp [_root_.PowerSeries.coeff_C_mul, hzero n k hk1 hk2]

/-- Lower gap endpoints grow at least as fast as `n + 1`. -/
private lemma add_one_le_of_step {s u : ℕ → ℕ}
    (hsu : ∀ n, 0 < s n ∧ s n < u n ∧ u n ≤ s (n + 1)) (n : ℕ) :
    n + 1 ≤ s n := by
  induction n with
  | zero => exact (hsu 0).1
  | succ n ih =>
    have hstep : s n + 1 ≤ s (n + 1) := (hsu n).2.1.trans_le (hsu n).2.2
    omega

/-- Differentiating a strongly lacunary power series over a field of characteristic zero
preserves strong gaps. -/
theorem HasStrongGaps.derivative {K : Type*} [Field K] [CharZero K]
    {F : _root_.PowerSeries K} (hF : HasStrongGaps F) :
    HasStrongGaps (_root_.PowerSeries.derivative F) := by
  obtain ⟨s, u, hsu, hne, hzero, hlim⟩ := hF
  -- Step 1: Shift the gap witnesses to `s (n + 1) - 1` and `u (n + 1) - 1`.
  refine ⟨fun n ↦ s (n + 1) - 1, fun n ↦ u (n + 1) - 1, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    have hs_ge : 2 ≤ s (n + 1) := by
      have hmin := add_one_le_of_step hsu (n + 1)
      omega
    have hlt : s (n + 1) < u (n + 1) := (hsu (n + 1)).2.1
    have hle : u (n + 1) ≤ s (n + 1 + 1) := (hsu (n + 1)).2.2
    refine ⟨by omega, by omega, by omega⟩
  · -- Step 2: Check nonzero endpoint coefficients in characteristic zero.
    intro n
    dsimp only
    have hs_pos := (hsu (n + 1)).1
    have hu_pos := hs_pos.trans (hsu (n + 1)).2.1
    have hs_eq : s (n + 1) - 1 + 1 = s (n + 1) := Nat.sub_add_cancel hs_pos
    have hu_eq : u (n + 1) - 1 + 1 = u (n + 1) := Nat.sub_add_cancel hu_pos
    rw [_root_.PowerSeries.coeff_derivative, hs_eq, _root_.PowerSeries.coeff_derivative, hu_eq,
      ← Nat.cast_add_one, hs_eq, ← Nat.cast_add_one, hu_eq]
    exact ⟨mul_ne_zero (hne (n + 1)).1 (Nat.cast_ne_zero.mpr hs_pos.ne'),
      mul_ne_zero (hne (n + 1)).2 (Nat.cast_ne_zero.mpr hu_pos.ne')⟩
  · -- Step 3: Check vanishing coefficients inside the shifted gaps.
    intro n k hk1 hk2
    dsimp only at hk1 hk2
    have hzero_k := hzero (n + 1) (k + 1) (by omega) (by omega)
    simp [_root_.PowerSeries.coeff_derivative, hzero_k]
  · -- Step 4: Bound `(u (n + 1) - 1) / (s (n + 1) - 1) ≥ u (n + 1) / s (n + 1)`.
    have hlim_shift :
        Tendsto (fun n ↦ (u (n + 1) : ℝ) / (s (n + 1) : ℝ)) atTop atTop :=
      hlim.comp (tendsto_add_atTop_nat 1)
    refine tendsto_atTop_mono (fun n ↦ ?_) hlim_shift
    dsimp only
    have hs_pos := (hsu (n + 1)).1
    have hu_gt := (hsu (n + 1)).2.1
    have hs_cast : ((s (n + 1) - 1 : ℕ) : ℝ) = (s (n + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub hs_pos, Nat.cast_one]
    have hu_cast : ((u (n + 1) - 1 : ℕ) : ℝ) = (u (n + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub (hs_pos.trans hu_gt), Nat.cast_one]
    rw [hs_cast, hu_cast]
    have hs_ge2 : (2 : ℝ) ≤ (s (n + 1) : ℝ) := by
      have hmin := add_one_le_of_step hsu (n + 1)
      exact_mod_cast (by omega : 2 ≤ s (n + 1))
    have hu_ge : (s (n + 1) : ℝ) ≤ (u (n + 1) : ℝ) := by exact_mod_cast hu_gt.le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Iterated formal derivatives of a strongly lacunary power series over a field of
characteristic zero remain strongly lacunary. -/
theorem HasStrongGaps.iterate_derivative {K : Type*} [Field K] [CharZero K]
    {F : _root_.PowerSeries K} (hF : HasStrongGaps F) (m : ℕ) :
    HasStrongGaps ((_root_.PowerSeries.derivative)^[m] F) := by
  induction m generalizing F with
  | zero => simpa using hF
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih hF.derivative

private lemma natDegree_trunc_eq {K : Type*} [Semiring K] {F : _root_.PowerSeries K} {N : ℕ}
    (hN : _root_.PowerSeries.coeff N F ≠ 0) :
    (_root_.PowerSeries.trunc (N + 1) F).natDegree = N := by
  refine le_antisymm (Nat.lt_succ_iff.mp (_root_.PowerSeries.natDegree_trunc_lt F N)) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [_root_.PowerSeries.coeff_trunc]
  simp [hN]

private lemma X_pow_dvd_sub_trunc {K : Type*} [Ring K] {F : _root_.PowerSeries K} {s u : ℕ}
    (hzero : ∀ k, s < k → k < u → _root_.PowerSeries.coeff k F = 0) :
    (_root_.PowerSeries.X : _root_.PowerSeries K) ^ u ∣
      F - (_root_.PowerSeries.trunc (s + 1) F : _root_.PowerSeries K) := by
  rw [_root_.PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, Polynomial.coeff_coe, _root_.PowerSeries.coeff_trunc]
  split_ifs with hms
  · exact sub_self _
  · rw [sub_zero]
    exact hzero m (by omega) hm

private lemma natDegree_eval_le {K : Type*} [CommRing K]
    (P : Polynomial (Polynomial K)) (Q : Polynomial K) :
    (P.eval Q).natDegree ≤
      ((Finset.range (P.natDegree + 1)).sup fun j ↦ (P.coeff j).natDegree) +
        P.natDegree * Q.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  change (Finset.range (P.natDegree + 1)).sup (fun i ↦ (P.coeff i * Q ^ i).natDegree) ≤ _
  rw [Finset.sup_le_iff]
  intro j hj
  have hjd : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsup : (P.coeff j).natDegree ≤
      (Finset.range (P.natDegree + 1)).sup fun i ↦ (P.coeff i).natDegree :=
    Finset.le_sup (f := fun i ↦ (P.coeff i).natDegree) hj
  have hpow : (Q ^ j).natDegree ≤ P.natDegree * Q.natDegree :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_right _ hjd)
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hsup hpow)

private lemma eval_map_coeToPowerSeries_coe {K : Type*} [CommRing K]
    (P : Polynomial (Polynomial K)) (Q : Polynomial K) :
    (P.map Polynomial.coeToPowerSeries.ringHom).eval (Q : _root_.PowerSeries K) =
      ((P.eval Q : Polynomial K) : _root_.PowerSeries K) := by
  rw [Polynomial.eval_map, ← Polynomial.coeToPowerSeries.ringHom_apply (φ := Q)]
  exact (Polynomial.hom_eval₂ P (RingHom.id (Polynomial K))
    Polynomial.coeToPowerSeries.ringHom Q).symm

/-- **Mahler's Gap Rigidity Theorem (formal power series form).**
Over any field `K`, a strongly lacunary formal power series `F : PowerSeries K` satisfies
`P(F) ≠ 0` for every nonzero bivariate polynomial `P : Polynomial (Polynomial K)`. -/
theorem not_aeval_polynomial_eq_zero_of_hasStrongGaps {K : Type*} [Field K]
    {F : _root_.PowerSeries K} (hF : HasStrongGaps F)
    {P : Polynomial (Polynomial K)} (hP : P ≠ 0) :
    Polynomial.aeval F (P.map Polynomial.coeToPowerSeries.ringHom) ≠ 0 := by
  classical
  intro haeval
  obtain ⟨s, u, hsu, hne, hzero, hlim⟩ := hF
  -- Step 1: Truncation polynomials `T n = PowerSeries.trunc (s n + 1) F` are pairwise distinct.
  let d := P.natDegree
  let B := (Finset.range (d + 1)).sup fun j ↦ (P.coeff j).natDegree
  let T : ℕ → Polynomial K := fun n ↦ _root_.PowerSeries.trunc (s n + 1) F
  have hdegT : ∀ n, (T n).natDegree = s n := fun n ↦ natDegree_trunc_eq (hne n).1
  have hs_strict : StrictMono s :=
    strictMono_nat_of_lt_succ fun n ↦ (hsu n).2.1.trans_le (hsu n).2.2
  have hT_inj : Function.Injective T := fun m n hmn ↦
    hs_strict.injective (by rw [← hdegT m, hmn, hdegT n])
  -- Step 2: Large gap indices force `P.eval (T n) = 0` via `X ^ u n ∣ P.eval (T n)`.
  have h_eval_zero : ∀ n, B + d * s n < u n → P.eval (T n) = 0 := by
    intro n hbound
    have hdvd1 : (_root_.PowerSeries.X : _root_.PowerSeries K) ^ u n ∣
        F - (T n : _root_.PowerSeries K) :=
      X_pow_dvd_sub_trunc (hzero n)
    have hdvd2 : F - (T n : _root_.PowerSeries K) ∣
        (P.map Polynomial.coeToPowerSeries.ringHom).eval F -
          (P.map Polynomial.coeToPowerSeries.ringHom).eval (T n : _root_.PowerSeries K) :=
      Polynomial.sub_dvd_eval_sub _ _ _
    have haeval' : (P.map Polynomial.coeToPowerSeries.ringHom).eval F = 0 := by
      simpa [Polynomial.aeval_def] using haeval
    have hdvd3 : (_root_.PowerSeries.X : _root_.PowerSeries K) ^ u n ∣
        ((P.eval (T n) : Polynomial K) : _root_.PowerSeries K) := by
      have hdvd := hdvd1.trans hdvd2
      rw [haeval', zero_sub, eval_map_coeToPowerSeries_coe, dvd_neg] at hdvd
      exact hdvd
    rw [_root_.PowerSeries.X_pow_dvd_iff] at hdvd3
    by_contra hPT_ne
    have hdeg_le : (P.eval (T n)).natDegree ≤ B + d * s n := by
      simpa [d, B, hdegT n] using natDegree_eval_le P (T n)
    have hlt_u : (P.eval (T n)).natDegree < u n := hdeg_le.trans_lt hbound
    have hlead := hdvd3 (P.eval (T n)).natDegree hlt_u
    rw [Polynomial.coeff_coe] at hlead
    exact Polynomial.leadingCoeff_ne_zero.mpr hPT_ne hlead
  -- Step 3: Find `d + 1` distinct roots of `P` in `K[X]`, contradicting `P.natDegree = d`.
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop ((B : ℝ) + d))
  have h_large : ∀ n ≥ N₀, B + d * s n < u n := by
    intro n hn
    have hratio : (B : ℝ) + d < (u n : ℝ) / (s n : ℝ) := hN₀ n hn
    have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr (hsu n).1
    rw [lt_div_iff₀ hs_pos] at hratio
    have hs_ge1 : (1 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast (hsu n).1
    have hB_le : (B : ℝ) ≤ (B : ℝ) * (s n : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg B) hs_ge1
    have hreal : ((B + d * s n : ℕ) : ℝ) < (u n : ℝ) := by
      push_cast
      nlinarith
    exact Nat.cast_lt.mp hreal
  let rootsImg : Finset (Polynomial K) := (Finset.Icc N₀ (N₀ + d)).image T
  have hcard : rootsImg.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hT_inj, Nat.card_Icc]
    omega
  have hsub : rootsImg ⊆ P.roots.toFinset := by
    intro Q hQ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
    rcases Finset.mem_image.mp hQ with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    exact h_eval_zero n (h_large n hn.1)
  have hle_deg := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

private noncomputable def ratFuncCommonDenom {K : Type*} [Field K]
    (Q : Polynomial (RatFunc K)) : Polynomial K :=
  ∏ i ∈ Q.support, (Q.coeff i).denom

private lemma ratFuncCommonDenom_ne_zero {K : Type*} [Field K]
    (Q : Polynomial (RatFunc K)) : ratFuncCommonDenom Q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (Q.coeff i)

private noncomputable def clearRatFuncDenoms {K : Type*} [Field K]
    (Q : Polynomial (RatFunc K)) : Polynomial (Polynomial K) :=
  ∑ j ∈ Q.support, Polynomial.monomial j
    ((Q.coeff j).num * ∏ i ∈ Q.support.erase j, (Q.coeff i).denom)

private lemma coeff_clearRatFuncDenoms {K : Type*} [Field K]
    (Q : Polynomial (RatFunc K)) {j : ℕ} (hj : j ∈ Q.support) :
    (clearRatFuncDenoms Q).coeff j =
      (Q.coeff j).num * ∏ i ∈ Q.support.erase j, (Q.coeff i).denom := by
  classical
  rw [clearRatFuncDenoms, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    exact fun h ↦ absurd h hbj
  · intro hmem
    exact absurd hj hmem

private lemma support_clearRatFuncDenoms_subset {K : Type*} [Field K]
    (Q : Polynomial (RatFunc K)) :
    (clearRatFuncDenoms Q).support ⊆ Q.support := by
  classical
  intro j hj
  by_contra hnot
  have h0 : (clearRatFuncDenoms Q).coeff j = 0 := by
    rw [clearRatFuncDenoms, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp [Polynomial.coeff_monomial, show b ≠ j from fun h ↦ hnot (h ▸ hb)]
  exact Polynomial.mem_support_iff.mp hj h0

private lemma clearRatFuncDenoms_ne_zero {K : Type*} [Field K]
    {Q : Polynomial (RatFunc K)} (hQ : Q ≠ 0) :
    clearRatFuncDenoms Q ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hQ
  intro hP0
  have hcoeff0 : (clearRatFuncDenoms Q).coeff j₀ = 0 := by rw [hP0, Polynomial.coeff_zero]
  rw [coeff_clearRatFuncDenoms Q hj₀, mul_eq_zero] at hcoeff0
  rcases hcoeff0 with hnum | hprod
  · exact RatFunc.num_ne_zero (Polynomial.mem_support_iff.mp hj₀) hnum
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact RatFunc.denom_ne_zero (Q.coeff i) hi

private lemma ratFunc_coe_coeff_clearRatFuncDenoms {K : Type*} [Field K]
    (Q : Polynomial (RatFunc K)) {j : ℕ} (hj : j ∈ Q.support) :
    (((clearRatFuncDenoms Q).coeff j : Polynomial K) : RatFunc K) =
      Q.coeff j * (ratFuncCommonDenom Q : RatFunc K) := by
  rw [coeff_clearRatFuncDenoms Q hj, RatFunc.coePolynomial, map_mul, map_prod]
  have hnum : algebraMap (Polynomial K) (RatFunc K) (Q.coeff j).num =
      Q.coeff j * algebraMap (Polynomial K) (RatFunc K) (Q.coeff j).denom := by
    nth_rw 2 [← RatFunc.num_div_denom (Q.coeff j)]
    have hden_ne : algebraMap (Polynomial K) (RatFunc K) (Q.coeff j).denom ≠ 0 :=
      fun h ↦ RatFunc.denom_ne_zero (Q.coeff j)
        (RatFunc.algebraMap_injective K (by simpa using h))
    rw [div_mul_cancel₀ _ hden_ne]
  rw [hnum, mul_assoc]
  congr 1
  rw [← map_prod, ← map_mul,
    Finset.mul_prod_erase Q.support (fun i ↦ (Q.coeff i).denom) hj]
  rfl

/-- **Mahler's Gap Rigidity Theorem (transcendence over `RatFunc K`).**
Over any field `K`, a strongly lacunary formal power series `F : PowerSeries K` is transcendental
over the rational function field `RatFunc K` inside `LaurentSeries K`. -/
theorem transcendental_ratFunc_of_hasStrongGaps {K : Type*} [Field K]
    {F : _root_.PowerSeries K} (hF : HasStrongGaps F) :
    Transcendental (RatFunc K) (F : LaurentSeries K) := by
  rw [transcendental_iff]
  intro Q hQ_eval
  by_contra hQ_ne
  -- Step 1: Clear rational-function denominators to form `P ∈ K[X][Y]`.
  let P : Polynomial (Polynomial K) := clearRatFuncDenoms Q
  have hP_ne : P ≠ 0 := clearRatFuncDenoms_ne_zero hQ_ne
  -- Step 2: Embed `P(F) = D * Q(F) = 0` in `K⸨X⸩` and pull back to `K⟦X⟧`.
  have hP_aeval : Polynomial.aeval F (P.map Polynomial.coeToPowerSeries.ringHom) = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    let d : LaurentSeries K := ((ratFuncCommonDenom Q : Polynomial K) : _root_.PowerSeries K)
    have h_coe_eq :
        ((Polynomial.aeval F (P.map Polynomial.coeToPowerSeries.ringHom) :
          _root_.PowerSeries K) : LaurentSeries K) =
        Polynomial.aeval (F : LaurentSeries K) Q * d := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum,
        Polynomial.support_map_of_injective _ (Polynomial.coe_injective K)]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
      rw [Finset.sum_subset (support_clearRatFuncDenoms_subset Q) (fun j _ hj_not ↦ by
        have hP0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hj_not
        simp [hP0])]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Polynomial.coeff_map, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply]
      have hcoeff_laurent :
          (((P.coeff j : Polynomial K) : _root_.PowerSeries K) : LaurentSeries K) =
            ((Q.coeff j : RatFunc K) : LaurentSeries K) * d := by
        have h1 : (((P.coeff j : Polynomial K) : _root_.PowerSeries K) : LaurentSeries K) =
            ((P.coeff j : Polynomial K) : RatFunc K) := RatFunc.coe_coe (P.coeff j)
        have h2 : (((ratFuncCommonDenom Q : Polynomial K) : _root_.PowerSeries K) :
            LaurentSeries K) =
            ((ratFuncCommonDenom Q : Polynomial K) : RatFunc K) :=
          RatFunc.coe_coe (ratFuncCommonDenom Q)
        rw [h1, ratFunc_coe_coeff_clearRatFuncDenoms Q hj]
        change algebraMap (RatFunc K) (LaurentSeries K)
            (Q.coeff j * (ratFuncCommonDenom Q : RatFunc K)) =
          algebraMap (RatFunc K) (LaurentSeries K) (Q.coeff j) * d
        rw [map_mul]
        congr 1
        exact h2.symm
      rw [show (algebraMap (_root_.PowerSeries K) (_root_.PowerSeries K)) = RingHom.id _ from rfl,
        RingHom.id_apply, hcoeff_laurent]
      ring
    rw [h_coe_eq, hQ_eval, zero_mul, _root_.PowerSeries.coe_zero]
  exact not_aeval_polynomial_eq_zero_of_hasStrongGaps hF hP_ne hP_aeval

end FormalLacunary

section AnalyticLacunary

/-- A complex-valued function `f : ℂ → ℂ` is *transcendental on the open unit disc*
`Metric.ball 0 1` if it is analytic on `Metric.ball 0 1` and satisfies no nontrivial polynomial
identity `P(z, f(z)) = 0` on `Metric.ball 0 1` with `0 ≠ P ∈ ℂ[z][Y]`. -/
@[expose]
def IsTranscendentalOnBall (f : ℂ → ℂ) : Prop :=
  AnalyticOn ℂ f (Metric.ball 0 1) ∧
    ∀ P : Polynomial (Polynomial ℂ), P ≠ 0 →
      ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (P.map (Polynomial.evalRingHom z)).eval (f z) = 0

/-- Definitional unfolding of `PaperLib.PowerSeries.IsTranscendentalOnBall`. -/
theorem isTranscendentalOnBall_def (f : ℂ → ℂ) :
    IsTranscendentalOnBall f ↔
      AnalyticOn ℂ f (Metric.ball 0 1) ∧
        ∀ P : Polynomial (Polynomial ℂ), P ≠ 0 →
          ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
            (P.map (Polynomial.evalRingHom z)).eval (f z) = 0 :=
  Iff.rfl

/-- A function transcendental on `Metric.ball 0 1` is analytic on `Metric.ball 0 1`. -/
theorem IsTranscendentalOnBall.analyticOn {f : ℂ → ℂ} (hf : IsTranscendentalOnBall f) :
    AnalyticOn ℂ f (Metric.ball 0 1) :=
  hf.1

/-- A function transcendental on `Metric.ball 0 1` is complex analytic in a neighborhood of
every point of `Metric.ball 0 1`. -/
theorem IsTranscendentalOnBall.analyticOnNhd {f : ℂ → ℂ} (hf : IsTranscendentalOnBall f) :
    AnalyticOnNhd ℂ f (Metric.ball 0 1) :=
  Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf.1

/-- A function transcendental on `Metric.ball 0 1` satisfies no nontrivial polynomial identity
over `ℂ[z]` on `Metric.ball 0 1`. -/
theorem IsTranscendentalOnBall.not_forall_polynomial_eval_eq_zero {f : ℂ → ℂ}
    (hf : IsTranscendentalOnBall f) {P : Polynomial (Polynomial ℂ)} (hP : P ≠ 0) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (P.map (Polynomial.evalRingHom z)).eval (f z) = 0 :=
  hf.2 P hP

/-- Every function transcendental on `Metric.ball 0 1` is nonzero. -/
theorem IsTranscendentalOnBall.ne_zero {f : ℂ → ℂ} (hf : IsTranscendentalOnBall f) :
    f ≠ 0 := by
  intro hf0
  refine hf.not_forall_polynomial_eval_eq_zero (P := Polynomial.X) Polynomial.X_ne_zero
    fun z _ ↦ ?_
  simp [hf0]

/-- Analytic transcendence on `Metric.ball 0 1` implies that `f` satisfies no nontrivial
polynomial relation `∑_j Q_j(z) f(z)^j = 0` with rational function coefficients `Q ∈ ℂ(z)[Y]`
away from the finitely many poles of the denominators of `Q`. -/
theorem IsTranscendentalOnBall.not_forall_ratFunc_eval_eq_zero {f : ℂ → ℂ}
    (hf : IsTranscendentalOnBall f) {Q : Polynomial (RatFunc ℂ)} (hQ : Q ≠ 0) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (∀ j ∈ Q.support, (Q.coeff j).denom.eval z ≠ 0) →
      (Q.sum fun j a ↦ RatFunc.eval (RingHom.id ℂ) z a * f z ^ j) = 0 := by
  intro hall
  -- Step 1: Clear denominators of `Q` to obtain `P ∈ ℂ[z][Y]` vanishing off the roots of `D`.
  let D : Polynomial ℂ := ratFuncCommonDenom Q
  have hD_ne : D ≠ 0 := ratFuncCommonDenom_ne_zero Q
  let P : Polynomial (Polynomial ℂ) := clearRatFuncDenoms Q
  have hP_ne : P ≠ 0 := clearRatFuncDenoms_ne_zero hQ
  have h_vanish_off_D : ∀ w ∈ Metric.ball (0 : ℂ) 1, D.eval w ≠ 0 →
      (P.map (Polynomial.evalRingHom w)).eval (f w) = 0 := by
    intro w hw hDw
    have hdenoms : ∀ j ∈ Q.support, (Q.coeff j).denom.eval w ≠ 0 := by
      intro j hj h0
      apply hDw
      dsimp only [D, ratFuncCommonDenom]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hj h0
    have hQ_eq := hall w hw hdenoms
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum]
    rw [Finset.sum_subset (support_clearRatFuncDenoms_subset Q) (fun j _ hj_not ↦ by
      have hP0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hj_not
      simp [hP0])]
    rw [Polynomial.sum] at hQ_eq
    calc
      ∑ j ∈ Q.support, (Polynomial.evalRingHom w (P.coeff j)) * f w ^ j
        = ∑ j ∈ Q.support,
            ((Q.coeff j).num.eval w *
              ∏ i ∈ Q.support.erase j, (Q.coeff i).denom.eval w) * f w ^ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [P, coeff_clearRatFuncDenoms Q hj, Polynomial.eval_prod]
      _ = (∑ j ∈ Q.support, RatFunc.eval (RingHom.id ℂ) w (Q.coeff j) * f w ^ j) *
            D.eval w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]
          have hDj := hdenoms j hj
          have hD_prod : D.eval w =
              (Q.coeff j).denom.eval w * ∏ i ∈ Q.support.erase j, (Q.coeff i).denom.eval w := by
            dsimp only [D, ratFuncCommonDenom]
            rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Q.support _ hj]
          rw [hD_prod]
          field_simp [hDj]
      _ = 0 := by rw [hQ_eq, zero_mul]
  -- Step 2: Extend vanishing across the finite root set of `D` by continuity on `Metric.ball 0 1`.
  refine hf.2 P hP_ne fun z hz ↦ ?_
  let g : ℂ → ℂ := fun w ↦ (P.map (Polynomial.evalRingHom w)).eval (f w)
  have hg_cont : ContinuousAt g z := by
    have hf_cont : ContinuousAt f z :=
      hf.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
    have h_eq : g = fun w ↦ ∑ j ∈ P.support, (P.coeff j).eval w * f w ^ j := by
      ext w
      simp [g, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum]
    rw [h_eq]
    induction P.support using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a s ha ih =>
      have hterm : ContinuousAt (fun w ↦ (P.coeff a).eval w * f w ^ a) z :=
        ((P.coeff a).continuous.continuousAt).mul (hf_cont.pow a)
      simp only [Finset.sum_insert ha]
      exact ContinuousAt.add hterm ih
  let seq : ℕ → ℂ := fun n ↦ z + (((((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
  have hseq_lim : Tendsto seq atTop (𝓝 z) := by
    have hinv_real : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hinv_c : Tendsto (fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hinv_real
    simpa [seq] using tendsto_const_nhds.add hinv_c
  have hseq_ball : ∀ᶠ n in atTop, seq n ∈ Metric.ball (0 : ℂ) 1 :=
    hseq_lim.eventually (Metric.isOpen_ball.mem_nhds hz)
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have hc_eq : (((((m + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) :=
      add_left_cancel hmn
    have hr_eq : (((m + 1 : ℕ) : ℝ))⁻¹ = (((n + 1 : ℕ) : ℝ))⁻¹ :=
      Complex.ofReal_injective hc_eq
    have hnat_eq : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := inv_injective hr_eq
    exact Nat.succ_injective (Nat.cast_injective hnat_eq)
  have hroots_fin : Set.Finite {w : ℂ | D.eval w = 0} := by
    refine (D.roots.toFinset.finite_toSet).subset fun w hw ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hD_ne, Polynomial.IsRoot]
    exact hw
  have hseq_not_root : ∀ᶠ n in atTop, D.eval (seq n) ≠ 0 := by
    rw [← Nat.cofinite_eq_atTop]
    exact hseq_inj.tendsto_cofinite hroots_fin.compl_mem_cofinite
  have hg_ev : ∀ᶠ n in atTop, g (seq n) = 0 := by
    filter_upwards [hseq_ball, hseq_not_root] with n hn_ball hn_D
    exact h_vanish_off_D (seq n) hn_ball hn_D
  exact tendsto_nhds_unique (hg_cont.tendsto.comp hseq_lim)
    (tendsto_const_nhds.congr' (hg_ev.mono fun _ hn ↦ hn.symm))

/-- If `f` satisfies no nontrivial polynomial relation over `ℂ(z)` away from the poles of the
denominators, then `f` is transcendental on `Metric.ball 0 1`. -/
theorem isTranscendentalOnBall_of_not_forall_ratFunc_eval_eq_zero {f : ℂ → ℂ}
    (hanal : AnalyticOn ℂ f (Metric.ball 0 1))
    (hnot : ∀ Q : Polynomial (RatFunc ℂ), Q ≠ 0 →
      ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (∀ j ∈ Q.support, (Q.coeff j).denom.eval z ≠ 0) →
        (Q.sum fun j a ↦ RatFunc.eval (RingHom.id ℂ) z a * f z ^ j) = 0) :
    IsTranscendentalOnBall f := by
  refine ⟨hanal, fun P hP hall ↦ ?_⟩
  let Q : Polynomial (RatFunc ℂ) := P.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hP <|
    Polynomial.map_injective _ (RatFunc.algebraMap_injective ℂ) (by simpa [Q] using hQ0)
  refine hnot Q hQ_ne fun z hz _ ↦ ?_
  have hz_eq := hall z hz
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum] at hz_eq
  rw [Polynomial.sum, Polynomial.support_map_of_injective _ (RatFunc.algebraMap_injective ℂ)]
  refine Eq.trans ?_ hz_eq
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Q, RatFunc.eval_algebraMap]

/-- Equivalence between the polynomial `ℂ[z][Y]` and rational-function `ℂ(z)[Y]` formulations
of analytic transcendence on `Metric.ball 0 1`. -/
theorem isTranscendentalOnBall_iff_ratFunc (f : ℂ → ℂ) :
    IsTranscendentalOnBall f ↔
      AnalyticOn ℂ f (Metric.ball 0 1) ∧
        ∀ Q : Polynomial (RatFunc ℂ), Q ≠ 0 →
          ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
            (∀ j ∈ Q.support, (Q.coeff j).denom.eval z ≠ 0) →
            (Q.sum fun j a ↦ RatFunc.eval (RingHom.id ℂ) z a * f z ^ j) = 0 :=
  ⟨fun h ↦ ⟨h.1, fun _ hQ ↦ h.not_forall_ratFunc_eval_eq_zero hQ⟩,
    fun h ↦ isTranscendentalOnBall_of_not_forall_ratFunc_eval_eq_zero h.1 h.2⟩

/-- A complex power series on the open unit disc has `HasFPowerSeriesOnBall` at `0` of
radius `1`. -/
private lemma hasFPowerSeriesOnBall_evalAt_one {F : _root_.PowerSeries ℂ}
    (hF : _root_.PowerSeries.OnOpenDisc 1 F) :
    HasFPowerSeriesOnBall (fun z ↦ _root_.PowerSeries.evalAt F z)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ _root_.PowerSeries.coeff n F) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ _root_.PowerSeries.coeff n F
  have hrad : (1 : ENNReal) ≤ p.radius := by
    by_contra! hlt
    obtain ⟨r₀, hr₀_nonneg, hr₀_gt, hr₀_lt1⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hr₀_real : r₀ < 1 := by
      rw [← ENNReal.ofReal_one] at hr₀_lt1
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hr₀_lt1
    have hsum : Summable fun n ↦ ‖_root_.PowerSeries.coeff n F‖ * r₀ ^ n :=
      hF.summable_norm_coeff_mul_pow (by rwa [abs_of_nonneg hr₀_nonneg])
    obtain ⟨C, hC⟩ := hsum.tendsto_atTop_zero.bddAbove_range
    let rNN : NNReal := ⟨r₀, hr₀_nonneg⟩
    have hle_nn : ENNReal.ofNNReal rNN ≤ p.radius := by
      refine FormalMultilinearSeries.le_radius_of_bound p (max C 0) fun n ↦ ?_
      have hn : ‖_root_.PowerSeries.coeff n F‖ * r₀ ^ n ≤ C := hC ⟨n, rfl⟩
      have hcast : (rNN : ℝ) = r₀ := rfl
      rw [FormalMultilinearSeries.ofScalars_norm, hcast]
      exact hn.trans (le_max_left C 0)
    have hle_real : ENNReal.ofReal r₀ ≤ p.radius :=
      (ENNReal.ofReal_eq_coe_nnreal hr₀_nonneg).trans_le hle_nn
    exact hr₀_gt.not_ge hle_real
  have hp_pos : 0 < p.radius := lt_of_lt_of_le zero_lt_one hrad
  have hball := (p.hasFPowerSeriesOnBall hp_pos).mono zero_lt_one hrad
  have hfun : p.sum = fun z ↦ _root_.PowerSeries.evalAt F z := by
    ext z
    exact (_root_.PowerSeries.evalAt_eq_ofScalarsSum F z).symm
  rwa [hfun] at hball

/-- Identity principle on the open unit disc for `PowerSeries.evalAt`: if `G : PowerSeries ℂ`
converges on the open unit disc and `PowerSeries.evalAt G z = 0` for all `z ∈ Metric.ball 0 1`,
then `G = 0`. -/
private lemma eq_zero_of_onOpenDisc_of_evalAt_eq_zero_on_ball {G : _root_.PowerSeries ℂ}
    (hG : _root_.PowerSeries.OnOpenDisc 1 G)
    (hzero : ∀ z ∈ Metric.ball (0 : ℂ) 1, _root_.PowerSeries.evalAt G z = 0) :
    G = 0 := by
  have hfps := hasFPowerSeriesOnBall_evalAt_one hG
  have hat : HasFPowerSeriesAt (fun z : ℂ ↦ _root_.PowerSeries.evalAt G z)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ _root_.PowerSeries.coeff n G) (0 : ℂ) :=
    hfps.hasFPowerSeriesAt
  have hanal : AnalyticAt ℂ (fun z : ℂ ↦ _root_.PowerSeries.evalAt G z) (0 : ℂ) := ⟨_, hat⟩
  have heq_series :
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ _root_.PowerSeries.coeff n G) =
        FormalMultilinearSeries.ofScalars ℂ
          (fun n ↦ iteratedDeriv n (fun z : ℂ ↦ _root_.PowerSeries.evalAt G z) 0 / n.factorial) :=
    hat.eq_formalMultilinearSeries hanal.hasFPowerSeriesAt
  have hcoeff_eq := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ heq_series
  have hev : (fun z : ℂ ↦ _root_.PowerSeries.evalAt G z) =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact hzero z hz
  ext n
  have hn := congrFun hcoeff_eq n
  rw [(hev.iteratedDeriv n).eq_of_nhds, iteratedDeriv_const_zero, zero_div] at hn
  simpa using hn

private lemma evalAt_pow {F : _root_.PowerSeries ℂ}
    (hF : _root_.PowerSeries.OnOpenDisc 1 F) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    _root_.PowerSeries.evalAt (F ^ j) z = (_root_.PowerSeries.evalAt F z) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, (hF.pow j).evalAt_mul hF hz, ih]

private lemma onOpenDisc_aeval_polynomial {F : _root_.PowerSeries ℂ}
    (hF : _root_.PowerSeries.OnOpenDisc 1 F) (P : Polynomial (Polynomial ℂ)) :
    _root_.PowerSeries.OnOpenDisc 1
      (Polynomial.aeval F (P.map Polynomial.coeToPowerSeries.ringHom)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum]
  exact _root_.PowerSeries.OnOpenDisc.sum fun j _ ↦
    (_root_.PowerSeries.onOpenDisc_coe (P.coeff j)).mul (hF.pow j)

private lemma evalAt_aeval_polynomial {F : _root_.PowerSeries ℂ}
    (hF : _root_.PowerSeries.OnOpenDisc 1 F) (P : Polynomial (Polynomial ℂ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    _root_.PowerSeries.evalAt
        (Polynomial.aeval F (P.map Polynomial.coeToPowerSeries.ringHom)) z =
      (P.map (Polynomial.evalRingHom z)).eval (_root_.PowerSeries.evalAt F z) := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have haeval_eq :
      Polynomial.aeval F (P.map Polynomial.coeToPowerSeries.ringHom) =
        ∑ j ∈ P.support, (P.coeff j : _root_.PowerSeries ℂ) * F ^ j := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum,
      Polynomial.support_map_of_injective _ (Polynomial.coe_injective ℂ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply]
    rfl
  rw [haeval_eq, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum]
  rw [_root_.PowerSeries.OnOpenDisc.evalAt_sum _
    (fun j _ ↦ (_root_.PowerSeries.onOpenDisc_coe (P.coeff j)).mul (hF.pow j)) hz_norm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(_root_.PowerSeries.onOpenDisc_coe (P.coeff j)).evalAt_mul (hF.pow j) hz_norm,
    _root_.PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval, Polynomial.coe_evalRingHom,
    evalAt_pow hF hz_norm j]

/-- **Mahler's Gap Rigidity Theorem (analytic form on `Metric.ball 0 1`).**
If `F : PowerSeries ℂ` converges on the open unit disc (`PowerSeries.OnOpenDisc 1 F`) and has
strong gaps (`PaperLib.PowerSeries.HasStrongGaps F`), then the analytic function
`z ↦ PowerSeries.evalAt F z` is transcendental on `Metric.ball 0 1`. -/
theorem isTranscendentalOnBall_of_hasStrongGaps {F : _root_.PowerSeries ℂ}
    (hF_disc : _root_.PowerSeries.OnOpenDisc 1 F) (hF_gaps : HasStrongGaps F) :
    IsTranscendentalOnBall (fun z ↦ _root_.PowerSeries.evalAt F z) := by
  refine ⟨?_, ?_⟩
  · have hfps := hasFPowerSeriesOnBall_evalAt_one hF_disc
    have hset : Metric.ball (0 : ℂ) 1 = Metric.eball (0 : ℂ) 1 := by
      ext z
      rw [Metric.mem_ball, Metric.mem_eball, edist_dist, dist_zero_right,
        ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    rw [hset]
    exact hfps.analyticOnNhd.analyticOn
  · intro P hP hall
    let G : _root_.PowerSeries ℂ :=
      Polynomial.aeval F (P.map Polynomial.coeToPowerSeries.ringHom)
    have hG_disc : _root_.PowerSeries.OnOpenDisc 1 G := onOpenDisc_aeval_polynomial hF_disc P
    have hG_zero : G = 0 := by
      refine eq_zero_of_onOpenDisc_of_evalAt_eq_zero_on_ball hG_disc fun z hz ↦ ?_
      rw [evalAt_aeval_polynomial hF_disc P hz]
      exact hall z hz
    exact not_aeval_polynomial_eq_zero_of_hasStrongGaps hF_gaps hP hG_zero

end AnalyticLacunary

end PaperLib.PowerSeries

section NonVacuityExamples

open PaperLib.PowerSeries

-- Non-vacuity sanity check: `∑_{n ≥ 1} X^{n!}` has strong gaps, converges on the open unit disc,
-- and evaluates to a function transcendental on `Metric.ball (0 : ℂ) 1`.
example :
    let F : _root_.PowerSeries ℂ :=
      _root_.PowerSeries.mk fun k ↦ if ∃ n ≤ k, k = (n + 1).factorial then (1 : ℂ) else 0
    HasStrongGaps F ∧
      _root_.PowerSeries.OnOpenDisc 1 F ∧
      IsTranscendentalOnBall (fun z ↦ _root_.PowerSeries.evalAt F z) := by
  intro F
  have hfac_strict : StrictMono fun n : ℕ ↦ (n + 1).factorial := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change (n + 1).factorial < (n + 2).factorial
    rw [Nat.factorial_succ (n + 1)]
    have hpos : 0 < (n + 1).factorial := Nat.factorial_pos (n + 1)
    nlinarith
  have hgaps : HasStrongGaps F := by
    refine ⟨fun n ↦ (n + 1).factorial, fun n ↦ (n + 2).factorial, ?_, ?_, ?_, ?_⟩
    · intro n
      exact ⟨Nat.factorial_pos (n + 1), hfac_strict (Nat.lt_succ_self n), le_rfl⟩
    · intro n
      simp only [F, _root_.PowerSeries.coeff_mk]
      have h1 : ∃ m ≤ (n + 1).factorial, (n + 1).factorial = (m + 1).factorial :=
        ⟨n, Nat.le_trans (Nat.le_succ n) (Nat.self_le_factorial (n + 1)), rfl⟩
      have h2 : ∃ m ≤ (n + 2).factorial, (n + 2).factorial = (m + 1).factorial :=
        ⟨n + 1, Nat.le_trans (Nat.le_succ (n + 1)) (Nat.self_le_factorial (n + 2)), rfl⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
      exact ⟨one_ne_zero, one_ne_zero⟩
    · intro n k hk1 hk2
      dsimp only at hk1 hk2
      simp only [F, _root_.PowerSeries.coeff_mk]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨m, _, rfl⟩
      rcases lt_trichotomy m n with hm | rfl | hm
      · exact absurd (hfac_strict hm) (not_lt.mpr hk1.le)
      · exact absurd rfl hk1.ne
      · have hle : (n + 2).factorial ≤ (m + 1).factorial := hfac_strict.monotone (by omega)
        omega
    · have hratio : (fun n : ℕ ↦ ((n + 2).factorial : ℝ) / ((n + 1).factorial : ℝ)) =
          fun n : ℕ ↦ (n : ℝ) + 2 := by
        ext n
        rw [Nat.factorial_succ (n + 1)]
        push_cast
        have hpos : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
        ring
      rw [hratio]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdisc : _root_.PowerSeries.OnOpenDisc 1 F := by
    refine _root_.PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only [F, _root_.PowerSeries.coeff_mk]
    split_ifs <;> norm_num
  exact ⟨hgaps, hdisc, isTranscendentalOnBall_of_hasStrongGaps hdisc hgaps⟩

end NonVacuityExamples
