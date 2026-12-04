/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicGamma

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dwork Splitting Function and the Gross–Koblitz Gauss-Sum Formula

Textbook proofs of the Dwork splitting function, the Gross–Koblitz Gauss-sum formula via
Boyarsky's universal identity, and Stickelberger's congruence and $p$-adic norm formula for
Gauss sums at an odd prime $p$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Teichmüller Character & Rational Argument**: embedding of the Teichmüller character
   $\omega_p : (\mathbb{Z}/p\mathbb{Z}) \to K$ (`gkTeichChar`, `gkTeichChar_apply`) and the
   $p$-adic integer $b / (p - 1) \in \mathbb{Z}_p$ (`gkDivPred`, `gkDivPred_mul`).
2. **Dwork Splitting Function & Additive Character**: $\theta_\pi(z) = \sum_{n = 0}^\infty a_n
   \pi^n z^n$ (`gkDworkExp`, `gkDworkExp_eq`), primitive $p$-th root $\zeta_\pi = \theta_\pi(1)$
   (`gkDworkZeta`), additive character $\psi_\pi : \mathbb{Z}/p\mathbb{Z} \to K^\times$
   (`gkDworkAddChar`, `gkDworkAddChar_apply`), and splitting identity
   $\theta_\pi(\omega_p(a)) = \zeta_\pi^a$ (`gkDworkExp_props`).
3. **Gross–Koblitz Formula & Stickelberger Congruence**:
   $g(\omega_p^{-b}, \psi_\pi) = -\pi^b \Gamma_p(b / (p - 1))$ for all $0 \le b \le p - 2$
   (`gkGrossKoblitz`), together with $\|g(\omega_p^{-b}, \psi_\pi)\| = \|\pi\|^b$ and
   $b!\, g(\omega_p^{-b}, \psi_\pi) / \pi^b \equiv -1 \pmod{p}$
   (`gkStickelberger_congr_and_norm`).

## References

* B. H. Gross and N. Koblitz, *Gauss sums and the $p$-adic $\Gamma$-function*, Ann. of Math.
  **109** (1979), 569–581.
* M. Boyarsky, *$p$-adic gamma functions and Dwork cohomology*, Trans. Amer. Math. Soc. **257**
  (1980), 359–369.
* L. Stickelberger, *Ueber eine Verallgemeinerung der Kreistheilung*, Math. Ann. **37** (1890),
  321–367.
* Y. Morita, *A $p$-adic analogue of the $\Gamma$-function*, J. Fac. Sci. Univ. Tokyo **22**
  (1975), 255–266.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 14.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 0. Local Formal ODE, Norm, and Character Helpers -/

section Helpers

private lemma ultra_sub_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma gk_norm_ratCast (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q : ℚ) : ‖(q : K)‖ = ‖(q : ℚ_[p])‖ := by
  have _ : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  rw [show (q : K) = algebraMap ℚ_[p] K (q : ℚ_[p]) by simp, norm_algebraMap']

private lemma gk_norm_padicInt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (x : ℤ_[p]) :
    ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ = ‖x‖ := by
  rw [norm_algebraMap', PadicInt.norm_coe]

private lemma gk_norm_pi {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {π : K} (hπ : π ^ (p - 1) = -(p : K)) :
    ‖π‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpow :
      ‖π‖ ^ (p - 1) = ((p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ))) ^ (p - 1) := by
    rw [← norm_pow, hπ, norm_neg, show (p : K) = ((p : ℚ) : K) by simp, gk_norm_ratCast p,
      Rat.cast_natCast, Padic.norm_p, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp1.ne'), Real.rpow_neg_one]
  exact (pow_left_inj₀ (norm_nonneg π) (Real.rpow_nonneg (by positivity) _) hp1.ne').mp hpow

private lemma gk_dworkTerm_norm_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] {π : K} (hπ : π ^ (p - 1) = -(p : K)) (n : ℕ) :
    ‖(gkDworkCoeff p n : K) * π ^ n‖ ≤
      (p : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) * (n : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [norm_mul, norm_pow, gk_norm_ratCast p, gk_norm_pi hπ, ← Real.rpow_natCast,
    ← Real.rpow_mul hp0.le]
  refine (mul_le_mul_of_nonneg_right (gkDworkCoeff_norm_le hp2 n)
    (Real.rpow_nonneg hp0.le _)).trans_eq ?_
  rw [← Real.rpow_add hp0]; congr 1
  have h1 : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := hp.two_le; omega)]; push_cast; ring
  have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le]; push_cast; ring
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by rw [← h2]; exact_mod_cast hp1.ne'
  simp only [Nat.cast_mul, Nat.cast_pow, h1, h2]; field_simp [hp_ne, hp1_ne]; ring

private def gkPsXDeriv {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (n : R) * PowerSeries.coeff n F

private lemma gkPsXDeriv_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    gkPsXDeriv (F * G) = gkPsXDeriv F * G + F * gkPsXDeriv G := by
  ext n; simp only [gkPsXDeriv, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [mem_antidiagonal] at hx; rw [← hx]; push_cast; ring

private lemma gkPsXDeriv_pow {R : Type*} [CommRing R] (F : PowerSeries R) (m : ℕ) :
    gkPsXDeriv (F ^ m) = PowerSeries.C (m : R) * (F ^ (m - 1) * gkPsXDeriv F) := by
  induction m with
  | zero => ext n; rcases n with _ | k <;> simp [gkPsXDeriv]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, gkPsXDeriv_mul, ih, Nat.add_sub_cancel,
        show PowerSeries.C (k : R) * (F ^ (k - 1) * gkPsXDeriv F) * F =
          PowerSeries.C (k : R) * (F ^ k * gkPsXDeriv F) by
          rw [mul_assoc, mul_right_comm (F ^ (k - 1)), ← pow_succ, Nat.sub_add_cancel hk],
        Nat.cast_succ, map_add, map_one]; ring

private lemma gkPsXDeriv_ode_unique {R : Type*} [Field R] [CharZero R] (U A B : PowerSeries R)
    (h0 : PowerSeries.coeff 0 A = PowerSeries.coeff 0 B)
    (hU0 : PowerSeries.coeff 0 U = 0)
    (hA : gkPsXDeriv A = U * A) (hB : gkPsXDeriv B = U * B) : A = B := by
  ext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact h0
    · have hcA := congrArg (PowerSeries.coeff n) hA
      have hcB := congrArg (PowerSeries.coeff n) hB
      simp only [gkPsXDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcA hcB
      have hsum : ∑ x ∈ antidiagonal n, PowerSeries.coeff x.1 U * PowerSeries.coeff x.2 A =
          ∑ x ∈ antidiagonal n, PowerSeries.coeff x.1 U * PowerSeries.coeff x.2 B :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [mem_antidiagonal] at hx
          rcases Nat.eq_zero_or_pos x.1 with h1 | h1
          · rw [h1, hU0, zero_mul, zero_mul]
          · rw [ih x.2 (by omega)]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne') (hcA.trans (hsum.trans hcB.symm))

private lemma gk_ultra_cauchy_mul {K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {f g : ℕ → K} (hf : Summable f) (hg : Summable g) :
    Summable (fun n : ℕ ↦ ∑ x ∈ antidiagonal n, f x.1 * g x.2) ∧
      (∑' n : ℕ, ∑ x ∈ antidiagonal n, f x.1 * g x.2) = (∑' i, f i) * (∑' j, g j) := by
  have hf0 := tendsto_zero_iff_norm_tendsto_zero.mp
    (Nat.cofinite_eq_atTop ▸ hf.tendsto_cofinite_zero)
  have hg0 := tendsto_zero_iff_norm_tendsto_zero.mp
    (Nat.cofinite_eq_atTop ▸ hg.tendsto_cofinite_zero)
  have hbd : ∀ {u : ℕ → K}, Tendsto (fun i ↦ ‖u i‖) atTop (𝓝 0) →
      ∃ B > 0, ∀ i, ‖u i‖ ≤ B := fun {u} hu ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) 1 zero_lt_one
    refine ⟨1 + ∑ i ∈ range N, ‖u i‖, by positivity, fun i ↦ ?_⟩
    by_cases hi : i < N
    · exact le_add_of_nonneg_of_le zero_le_one
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (mem_range.mpr hi))
    · have := hN i (by omega)
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      linarith [Finset.sum_nonneg (s := range N) fun j _ ↦ norm_nonneg (u j)]
  obtain ⟨Bf, hBf, hfle⟩ := hbd hf0; obtain ⟨Bg, hBg, hgle⟩ := hbd hg0
  have hpair_small : ∀ ε > 0, ∃ N : ℕ, ∀ i j : ℕ, N ≤ i + j → ‖f i * g j‖ < ε := fun ε hε ↦ by
    obtain ⟨Nf, hNf⟩ := (Metric.tendsto_atTop.mp hf0) (ε / Bg) (div_pos hε hBg)
    obtain ⟨Ng, hNg⟩ := (Metric.tendsto_atTop.mp hg0) (ε / Bf) (div_pos hε hBf)
    refine ⟨Nf + Ng, fun i j hij ↦ ?_⟩; rw [norm_mul]
    by_cases hi : Nf ≤ i
    · have h1 := hNf i hi
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact (mul_le_mul_of_nonneg_left (hgle j) (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right h1 hBg).trans_eq (div_mul_cancel₀ ε hBg.ne'))
    · have h1 := hNg j (by omega)
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact (mul_le_mul_of_nonneg_right (hfle i) (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left h1 hBf).trans_eq (mul_div_cancel₀ ε hBf.ne'))
  have hsum : Summable (fun n : ℕ ↦ ∑ x ∈ antidiagonal n, f x.1 * g x.2) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
    intro ε hε; obtain ⟨N, hN⟩ := hpair_small (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx ↦
      (hN x.1 x.2 (by rw [mem_antidiagonal] at hx; omega)).le).trans_lt (half_lt_self hε)
  refine ⟨hsum, tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ?_⟩
  have hdiff0 : Tendsto (fun N ↦ (∑ n ∈ range N, ∑ x ∈ antidiagonal n, f x.1 * g x.2) -
      (∑ i ∈ range N, f i) * (∑ j ∈ range N, g j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε; obtain ⟨N₀, hN₀⟩ := hpair_small (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hsplit : (∑ i ∈ range N, f i) * (∑ j ∈ range N, g j) =
        (∑ n ∈ range N, ∑ x ∈ antidiagonal n, f x.1 * g x.2) +
        ∑ q ∈ (range N ×ˢ range N).filter (fun q ↦ N ≤ q.1 + q.2), f q.1 * g q.2 := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product',
        ← Finset.sum_filter_add_sum_filter_not (range N ×ˢ range N) (fun q ↦ q.1 + q.2 < N)]
      congr 1
      · symm; rw [Finset.sum_sigma']
        exact Finset.sum_bij (fun p _ ↦ p.2)
          (fun p hp ↦ by
            simp only [mem_sigma, mem_range, mem_antidiagonal] at hp
            exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
              mem_range.mpr (by omega)⟩, by omega⟩)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            simp only [mem_sigma, mem_antidiagonal] at hp₁ hp₂
            exact Sigma.ext (by rw [← hp₁.2, ← hp₂.2, h]) (heq_of_eq h))
          (fun q hq ↦ by
            simp only [mem_filter, mem_product, mem_range] at hq
            exact ⟨⟨q.1 + q.2, q⟩,
              mem_sigma.mpr ⟨mem_range.mpr hq.2, mem_antidiagonal.mpr rfl⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      · exact Finset.sum_congr (by ext q; simp only [mem_filter, not_lt]) fun _ _ ↦ rfl
    rw [hsplit, sub_add_cancel_left, norm_neg]
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq ↦
      (hN₀ q.1 q.2 (le_trans hN (mem_filter.mp hq).2)).le).trans_lt (half_lt_self hε)
  simpa using hdiff0.add (hf.hasSum.tendsto_sum_nat.mul hg.hasSum.tendsto_sum_nat)

private lemma gk_teich_pow_pred {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p}
    (ha : a ≠ 0) : klTeichmuller p (a.val : ℤ_[p]) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have h1 := ((klTeichmuller_props hp2).1 (a.val : ℤ_[p])).1
  have hnz : klTeichmuller p (a.val : ℤ_[p]) ≠ 0 := by
    rw [ne_eq, (klTeichmuller_props hp2).2.2.2.1, PadicInt.norm_natCast_lt_one_iff]
    intro hd
    exact ha (by rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff a.val p).mpr hd])
  exact mul_left_cancel₀ hnz (by rw [← pow_succ', Nat.sub_add_cancel hp.one_le, h1, mul_one])

private lemma gk_teich_toZMod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    PadicInt.toZMod (klTeichmuller p (a.val : ℤ_[p])) = a := by
  have hp : p.Prime := Fact.out
  have hmem : klTeichmuller p (a.val : ℤ_[p]) - (a.val : ℤ_[p]) ∈
      RingHom.ker PadicInt.toZMod := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd]
    exact ((klTeichmuller_props hp2).1 _).2.trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hmem
  exact hmem

private lemma gk_trace_exp_le {p b k i : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hki : k < i) :
    (((i - k : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) +
      -(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) * ((p * i + b - k : ℕ) : ℝ) ≤
    -(((p ^ 2 - 3 * p + 1 : ℕ) : ℝ) / ((p * (p - 1) : ℕ) : ℝ)) * (i : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 : ((i - k : ℕ) : ℝ) = (i : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hki.le]
  have h2 : ((p * i + b - k : ℕ) : ℝ) = (p : ℝ) * (i : ℝ) + (b : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by nlinarith [hp.one_lt] : k ≤ p * i + b), Nat.cast_add, Nat.cast_mul]
  have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le]; push_cast; ring
  have h4 : ((p ^ 2 - 3 * p + 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by nlinarith : 3 * p ≤ p ^ 2)]; push_cast; ring
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by rw [← h3]; exact_mod_cast hp1
  have hident : ((i : ℝ) - (k : ℝ)) / ((p : ℝ) - 1) +
      -(((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((p : ℝ) * (i : ℝ) + (b : ℝ) - (k : ℝ)) =
      -(((p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) * ((p : ℝ) - 1))) * (i : ℝ) -
      ((2 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) * (k : ℝ) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (b : ℝ) := by field_simp [hp_ne, hp1_pos.ne']; ring
  simp only [Nat.cast_pow, Nat.cast_mul, h1, h2, h3, h4]; rw [hident]
  have h1' : 0 ≤ (2 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) * (k : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg k)
  linarith [show 0 ≤ ((p : ℝ) - 1) / (p : ℝ) ^ 2 * (b : ℝ) by positivity]

/-- Teichmüller multiplicative character $\omega_p : (\mathbb{Z}/p\mathbb{Z}) \to K$ obtained by
embedding `klTeichmullerDirichlet` into a $\mathbb{Q}_p$-algebra $K$. -/
def gkTeichChar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (K : Type*) [CommRing K]
    [Algebra ℚ_[p] K] : MulChar (ZMod p) K :=
  (klTeichmullerDirichlet p hp2).ringHomComp ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom)

/-- Evaluation of `gkTeichChar` on $a \in \mathbb{Z}/p\mathbb{Z}$. -/
@[simp] theorem gkTeichChar_apply (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (K : Type*)
    [CommRing K] [Algebra ℚ_[p] K] (a : ZMod p) :
    gkTeichChar p hp2 K a = algebraMap ℚ_[p] K (klTeichmuller p (a.val : ℤ_[p]) : ℚ_[p]) := by
  unfold gkTeichChar; simp [klTeichmullerDirichlet_apply]

/-- The $p$-adic integer $b / (p - 1) \in \mathbb{Z}_p$ appearing in the Gross–Koblitz formula. -/
def gkDivPred (p b : ℕ) [Fact p.Prime] : ℤ_[p] :=
  have hp : p.Prime := Fact.out
  have h1 : ‖((p - 1 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos one_pos)))
  (b : ℤ_[p]) * ((PadicInt.isUnit_iff.mpr h1).unit⁻¹ : ℤ_[p]ˣ)

/-- Characterization $(p - 1) \cdot \mathrm{gkDivPred}(p, b) = b$ in $\mathbb{Z}_p$. -/
theorem gkDivPred_mul (p b : ℕ) [Fact p.Prime] :
    ((p - 1 : ℕ) : ℤ_[p]) * gkDivPred p b = (b : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  have h1 : ‖((p - 1 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos one_pos)))
  unfold gkDivPred
  change ((PadicInt.isUnit_iff.mpr h1).unit : ℤ_[p]) *
    ((b : ℤ_[p]) * ((PadicInt.isUnit_iff.mpr h1).unit⁻¹ : ℤ_[p]ˣ)) = (b : ℤ_[p])
  rw [mul_left_comm, ← Units.val_mul]; simp

end Helpers

/-! ### 1. Dwork Splitting Function and Additive Character -/

section DworkSplitting

/-- **Dwork Splitting Function** $\theta_\pi(z) = \sum_{n = 0}^\infty a_n \pi^n z^n$ in a
complete ultrametric normed field $K / \mathbb{Q}_p$ containing $\pi$ with $\pi^{p - 1} = -p$. -/
def gkDworkExp (p : ℕ) {K : Type*} [NormedField K] (π z : K) : K :=
  ∑' n : ℕ, (gkDworkCoeff p n : K) * π ^ n * z ^ n

/-- Unfolding formula for `gkDworkExp`. -/
theorem gkDworkExp_eq (p : ℕ) {K : Type*} [NormedField K] (π z : K) :
    gkDworkExp p π z = ∑' n : ℕ, (gkDworkCoeff p n : K) * π ^ n * z ^ n := by
  unfold gkDworkExp; rfl

/-- The Dwork primitive $p$-th root of unity $\zeta_\pi = \theta_\pi(1) \in K$. -/
def gkDworkZeta (p : ℕ) {K : Type*} [NormedField K] (π : K) : K :=
  gkDworkExp p π 1

private lemma gk_dwork_summable {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K] {π : K}
    (hπ : π ^ (p - 1) = -(p : K)) (z : K) (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ (gkDworkCoeff p n : K) * π ^ n * z ^ n := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hrate : (p : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
      (neg_lt_zero.mpr (div_pos (by exact_mod_cast hp1) (by exact_mod_cast pow_pos hp.pos 2)))
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _) hrate)
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; exact gk_dworkTerm_norm_le hp2 hπ n

private lemma gk_dwork_prod_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K] {π : K}
    (hπ : π ^ (p - 1) = -(p : K)) (a : ℕ) :
    gkDworkExp p π (algebraMap ℚ_[p] K (klTeichmuller p (a : ℤ_[p]) : ℚ_[p])) *
      gkDworkExp p π (-1) ^ a = 1 := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have _ : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  have hpi_p : π ^ p = -(p : K) * π := by
    rw [show π ^ p = π ^ (p - 1 + 1) by congr 1; omega, pow_succ, hπ]
  have hA_ode : ∀ w : K, w ^ p = w →
      let F : PowerSeries K := PowerSeries.mk fun n ↦ (gkDworkCoeff p n : K) * π ^ n * w ^ n
      gkPsXDeriv F = (PowerSeries.C (π * w) * PowerSeries.X -
        PowerSeries.C ((p : K) * π * w) * PowerSeries.X ^ p) * F := by
    intro w hw F
    ext n; rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [F, gkPsXDeriv, PowerSeries.coeff_mul, hp.ne_zero.symm]
    · rw [sub_mul, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      simp only [F, gkPsXDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
      have hrec := congrArg (Rat.cast (K := K)) (gkDworkCoeff_succ p (n - 1))
      rw [show n - 1 + 1 = n by omega, Rat.cast_mul, Rat.cast_natCast, Rat.cast_add] at hrec
      have h1 : ∑ x ∈ antidiagonal n, PowerSeries.coeff x.1 PowerSeries.X *
          ((gkDworkCoeff p x.2 : K) * π ^ x.2 * w ^ x.2) =
          (gkDworkCoeff p (n - 1) : K) * π ^ (n - 1) * w ^ (n - 1) := by
        rw [Finset.sum_eq_single (1, n - 1) (fun x hx hne ↦ by
            rw [mem_antidiagonal] at hx; rw [PowerSeries.coeff_X,
              ite_eq_right fun h ↦ hne (Prod.ext h (by omega)), zero_mul])
            (fun h ↦ absurd (mem_antidiagonal.mpr (by omega)) h),
          PowerSeries.coeff_X, ite_eq_left rfl, one_mul]
      have h2 : ∑ x ∈ antidiagonal n, PowerSeries.coeff x.1 (PowerSeries.X ^ p) *
          ((gkDworkCoeff p x.2 : K) * π ^ x.2 * w ^ x.2) =
          if p ≤ n then (gkDworkCoeff p (n - p) : K) * π ^ (n - p) * w ^ (n - p) else 0 := by
        by_cases hpn : p ≤ n
        · rw [ite_eq_left hpn, Finset.sum_eq_single (p, n - p) (fun x hx hne ↦ by
              rw [mem_antidiagonal] at hx; rw [PowerSeries.coeff_X_pow,
                ite_eq_right fun h ↦ hne (Prod.ext h (by omega)), zero_mul])
              (fun h ↦ absurd (mem_antidiagonal.mpr (by omega)) h),
            PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul]
        · rw [ite_eq_right hpn]
          exact Finset.sum_eq_zero fun x hx ↦ by
            rw [mem_antidiagonal] at hx; rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega),
              zero_mul]
      simp_rw [mul_assoc (π * w), mul_assoc ((p : K) * π * w), ← Finset.mul_sum]; rw [h1, h2]
      have hpi1 : π ^ n = π * π ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hnpos]; rw [pow_succ']
      have hw1 : w ^ n = w * w ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hnpos]; rw [pow_succ']
      rw [show (n : K) * ((gkDworkCoeff p n : K) * π ^ n * w ^ n) =
          ((n : K) * (gkDworkCoeff p n : K)) * (π ^ n * w ^ n) by ring, hrec]
      split_ifs with hpn
      · have hpip : π ^ n = -(p : K) * π * π ^ (n - p) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpn]
          rw [pow_add, hpi_p]; ring
        have hwp : w ^ n = w * w ^ (n - p) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpn]
          rw [pow_add, hw]; ring
        rw [add_mul, hpi1, hw1]; conv_lhs => rhs; rw [← hpi1, ← hw1, hpip, hwp]
        ring
      · rw [Rat.cast_zero, add_zero, mul_zero, sub_zero, hpi1, hw1]; ring
  set ωz : ℤ_[p] := klTeichmuller p (a : ℤ_[p])
  set ω : K := algebraMap ℚ_[p] K (ωz : ℚ_[p])
  set β : K := π * (ω - (a : K))
  have hωp : ω ^ p = ω := by
    rw [← map_pow, ← PadicInt.coe_pow, ((klTeichmuller_props hp2).1 (a : ℤ_[p])).1]
  have hneg1p : (-1 : K) ^ p = -1 := (hp.odd_of_ne_two hp2).neg_one_pow
  have hβ_le : ‖β‖ ≤ (p : ℝ) ^ (-((p : ℝ) / ((p - 1 : ℕ) : ℝ))) := by
    rw [norm_mul, gk_norm_pi hπ,
      show ω - (a : K) = algebraMap ℚ_[p] K ((ωz - (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) by
        simp only [ω, map_sub, map_natCast, PadicInt.coe_sub, PadicInt.coe_natCast],
      gk_norm_padicInt]
    calc (p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) * ‖ωz - (a : ℤ_[p])‖
        ≤ (p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left ((klTeichmuller_props hp2).1 (a : ℤ_[p])).2
            (Real.rpow_nonneg hp0.le _)
      _ = (p : ℝ) ^ (-((p : ℝ) / ((p - 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hp0]; congr 1
          have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub hp.one_le]; push_cast; ring
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by rw [← h2]; exact_mod_cast hp1.ne'
          rw [h2]; field_simp [hp1_ne]; ring
  let Fω : PowerSeries K := PowerSeries.mk fun n ↦ (gkDworkCoeff p n : K) * π ^ n * ω ^ n
  let Fm : PowerSeries K := PowerSeries.mk fun n ↦ (gkDworkCoeff p n : K) * π ^ n * (-1) ^ n
  let P : PowerSeries K := PowerSeries.X - PowerSeries.X ^ p
  let G : PowerSeries K := PowerSeries.mk fun n ↦
    ∑ k ∈ range (n + 1), β ^ k / (k.factorial : K) * PowerSeries.coeff n (P ^ k)
  have hP0 : PowerSeries.coeff 0 P = 0 := by simp [P, hp.ne_zero]
  have hP_pow_zero : ∀ k m, m < k → PowerSeries.coeff m (P ^ k) = 0 := by
    intro k; induction k with
    | zero => intro m hm; omega
    | succ r ih =>
      intro m hm; rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.2 with h2 | h2
      · rw [h2, hP0, mul_zero]
      · rw [ih x.1 (by omega), zero_mul]
  have hXP : gkPsXDeriv P = PowerSeries.X - PowerSeries.C (p : K) * PowerSeries.X ^ p := by
    ext n; simp only [gkPsXDeriv, P, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
    by_cases h1 : n = 1
    · subst h1; simp [hp.one_lt.ne]
    · by_cases hpp : n = p
      · subst hpp; simp [hp.one_lt.ne']
      · simp [h1, hpp]
  have hG_ode : gkPsXDeriv G = (PowerSeries.C β * gkPsXDeriv P) * G := by
    ext n; rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [gkPsXDeriv, PowerSeries.coeff_mul]
    · rw [PowerSeries.coeff_mul]
      simp only [gkPsXDeriv, G, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
      have hL : (n : K) * ∑ k ∈ range (n + 1),
            β ^ k / (k.factorial : K) * PowerSeries.coeff n (P ^ k) =
          ∑ k ∈ Ico 1 (n + 1),
            β ^ k / (k.factorial : K) * PowerSeries.coeff n (gkPsXDeriv (P ^ k)) := by
        rw [Finset.mul_sum, show range (n + 1) = insert 0 (Ico 1 (n + 1)) by
            ext k; simp only [mem_range, mem_insert, mem_Ico]; omega,
          Finset.sum_insert (by simp), pow_zero, pow_zero, PowerSeries.coeff_one,
          ite_eq_right hnpos.ne', mul_zero, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [gkPsXDeriv, PowerSeries.coeff_mk]; ring
      rw [hL]
      have hshift : ∑ k ∈ Ico 1 (n + 1),
            β ^ k / (k.factorial : K) * PowerSeries.coeff n (gkPsXDeriv (P ^ k)) =
          ∑ m ∈ range n,
            β * (β ^ m / (m.factorial : K)) * PowerSeries.coeff n (gkPsXDeriv P * P ^ m) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by simp only [mem_Ico, mem_range] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [mem_Ico] at hk₁ hk₂; omega)
          (fun m hm ↦ ⟨m + 1, by simp only [mem_range, mem_Ico] at hm ⊢; omega,
            Nat.add_sub_cancel m 1⟩) fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
        have hfac : k.factorial = k * (k - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1]
          rw [Nat.factorial_succ, Nat.sub_add_cancel hk1]
        have hβk : β ^ k = β * β ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1]; rw [pow_succ']
        rw [gkPsXDeriv_pow, PowerSeries.coeff_C_mul, mul_comm (P ^ (k - 1)), hfac, Nat.cast_mul,
          hβk]
        field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))]
      rw [hshift]; simp_rw [PowerSeries.coeff_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.1 with h1 | h1
      · rw [h1]; simp [gkPsXDeriv]
      · rw [show ∑ m ∈ range n, β * (β ^ m / (m.factorial : K)) *
              (PowerSeries.coeff x.1 (gkPsXDeriv P) * PowerSeries.coeff x.2 (P ^ m)) =
            (β * PowerSeries.coeff x.1 (gkPsXDeriv P)) *
              ∑ m ∈ range n, β ^ m / (m.factorial : K) * PowerSeries.coeff x.2 (P ^ m) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
        simp only [gkPsXDeriv, PowerSeries.coeff_mk]; rw [← Finset.mul_sum]; congr 1
        refine (Finset.sum_subset (s₁ := range (x.2 + 1)) (s₂ := range n)
          (fun m hm ↦ mem_range.mpr (by have := mem_range.mp hm; omega)) fun m _ hm ↦ ?_).symm
        rw [hP_pow_zero m x.2 (by have := mt mem_range.mpr hm; omega), mul_zero]
  have hFG : Fω * Fm ^ a = G := by
    refine gkPsXDeriv_ode_unique (PowerSeries.C β * gkPsXDeriv P) (Fω * Fm ^ a) G
      (by simp [Fω, Fm, G, PowerSeries.coeff_zero_eq_constantCoeff]) (by simp [gkPsXDeriv]) ?_
      hG_ode
    rw [gkPsXDeriv_mul, hA_ode ω hωp, gkPsXDeriv_pow, hA_ode (-1) hneg1p]
    have hP1 : PowerSeries.C (π * ω) * PowerSeries.X -
        PowerSeries.C ((p : K) * π * ω) * PowerSeries.X ^ p =
        PowerSeries.C (π * ω) * gkPsXDeriv P := by
      rw [hXP, mul_sub, ← mul_assoc, ← map_mul]; congr 2; ring
    have hP2 : PowerSeries.C (π * (-1)) * PowerSeries.X -
        PowerSeries.C ((p : K) * π * (-1)) * PowerSeries.X ^ p =
        PowerSeries.C (-π) * gkPsXDeriv P := by
      rw [hXP, mul_sub, ← mul_assoc, ← map_mul]; congr 2 <;> ring
    rw [hP1, hP2]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [Fω, β]
    · have hFm : Fm ^ (a - 1) * Fm = Fm ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
      have hβC : PowerSeries.C β =
          PowerSeries.C (π * ω) + PowerSeries.C (a : K) * PowerSeries.C (-π) := by
        rw [← map_mul, ← map_add]; congr 1; dsimp only [β]; ring
      rw [hβC]; linear_combination
        (PowerSeries.C (a : K) * PowerSeries.C (-π) * gkPsXDeriv P * Fω) * hFm
  have hLHS_eval : (∑' n : ℕ, PowerSeries.coeff n (Fω * Fm ^ a)) =
      gkDworkExp p π ω * gkDworkExp p π (-1) ^ a := by
    have hpow_eval : ∀ m : ℕ, Summable (fun n ↦ PowerSeries.coeff n (Fm ^ m)) ∧
        (∑' n : ℕ, PowerSeries.coeff n (Fm ^ m)) = gkDworkExp p π (-1) ^ m := by
      intro m; induction m with
      | zero =>
        refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
          simp only [mem_singleton] at hn; simp [pow_zero, PowerSeries.coeff_one, hn], ?_⟩
        rw [tsum_eq_single 0 (fun n hn ↦ by simp [pow_zero, PowerSeries.coeff_one, hn])]; simp
      | succ r ih =>
        have h := gk_ultra_cauchy_mul ih.1 (gk_dwork_summable hp2 hπ (-1) (by simp))
        have heq : (fun n ↦ PowerSeries.coeff n (Fm ^ (r + 1))) =
            fun n ↦ ∑ x ∈ antidiagonal n, PowerSeries.coeff x.1 (Fm ^ r) *
              ((gkDworkCoeff p x.2 : K) * π ^ x.2 * (-1) ^ x.2) := by
          ext n; simp [pow_succ, PowerSeries.coeff_mul, Fm]
        refine ⟨heq ▸ h.1, ?_⟩; rw [heq, h.2, ih.2, pow_succ, ← gkDworkExp_eq]
    have h := gk_ultra_cauchy_mul (gk_dwork_summable hp2 hπ ω (by
      rw [gk_norm_padicInt]; exact PadicInt.norm_le_one ωz)) (hpow_eval a).1
    have heq : (fun n ↦ PowerSeries.coeff n (Fω * Fm ^ a)) =
        fun n ↦ ∑ x ∈ antidiagonal n, ((gkDworkCoeff p x.1 : K) * π ^ x.1 * ω ^ x.1) *
          PowerSeries.coeff x.2 (Fm ^ a) := by
      ext n; simp [PowerSeries.coeff_mul, Fω]
    rw [heq, h.2, (hpow_eval a).2, ← gkDworkExp_eq]
  have hRHS_eval : (∑' n : ℕ, PowerSeries.coeff n G) = 1 := by
    let Pz : ℤ[X] := Polynomial.X - Polynomial.X ^ p
    have hP_int : ∀ k n, PowerSeries.coeff n (P ^ k) = (((Pz ^ k).coeff n : ℤ) : K) := fun k n ↦ by
      rw [show P ^ k = Polynomial.coeToPowerSeries.ringHom ((Pz ^ k).map (Int.castRingHom K)) by
          rw [Polynomial.map_pow, map_pow]; congr 1; simp [P, Pz],
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.coeff_map,
        Int.coe_castRingHom]
    have hP_deg_le : ∀ k, (Pz ^ k).natDegree ≤ p * k := fun k ↦
      Polynomial.natDegree_pow_le.trans (by
        have h1 : Pz.natDegree ≤ p := (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_le.trans hp.one_le) (Polynomial.natDegree_X_pow_le p))
        simpa [mul_comm] using Nat.mul_le_mul_left k h1)
    have hP_deg : ∀ k n, p * k < n → PowerSeries.coeff n (P ^ k) = 0 := fun k n hn ↦ by
      rw [hP_int, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg_le k) hn),
        Int.cast_zero]
    have hcoeff_le : ∀ k : ℕ, ‖β ^ k / (k.factorial : K)‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := fun k ↦ by
      rw [norm_div, norm_pow, show (k.factorial : K) = ((k.factorial : ℚ) : K) by simp,
        gk_norm_ratCast p, Rat.cast_natCast,
        Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
        Padic.valuation_natCast, zpow_neg, zpow_natCast, div_inv_eq_mul,
        ← Real.rpow_natCast (p : ℝ) (multiplicity p k.factorial)]
      have hleg : (multiplicity p k.factorial : ℝ) ≤ (k : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hp1)]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have h1 := (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hk.ne').le
          rw [mul_comm] at h1; exact_mod_cast h1
      calc ‖β‖ ^ k * (p : ℝ) ^ (multiplicity p k.factorial : ℝ)
          ≤ ((p : ℝ) ^ (-((p : ℝ) / ((p - 1 : ℕ) : ℝ)))) ^ k *
            (p : ℝ) ^ ((k : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hβ_le k)
                (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) hleg)
                (Real.rpow_nonneg hp0.le _) (by positivity)
        _ = (p : ℝ) ^ (-(k : ℤ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0,
                ← Real.rpow_intCast]; congr 1
              have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
                rw [Nat.cast_sub hp.one_le]; push_cast; ring
              have hp1_ne : (p : ℝ) - 1 ≠ 0 := by rw [← h2]; exact_mod_cast hp1.ne'
              rw [h2]; push_cast; field_simp [hp1_ne]; ring
    let T : ℕ → ℕ → K := fun n k ↦ β ^ k / (k.factorial : K) * PowerSeries.coeff n (P ^ k)
    have hT_sum : Summable (Function.uncurry T) := by
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
      refine Filter.mem_cofinite.mpr
        (((Set.finite_lt_nat (p * N + 1)).prod (Set.finite_lt_nat N)).subset ?_)
      rintro ⟨n, k⟩ hnk
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (norm_nonneg _), not_lt, Function.uncurry] at hnk
      have hnz : T n k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnk; linarith
      have hle_pk : n ≤ p * k := by
        by_contra hgt; exact hnz (by simp [T, hP_deg k n (by omega)])
      have hk_lt : k < N := by
        by_contra hge
        have hnorm : ‖T n k‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
          dsimp only [T]; rw [norm_mul, hP_int]
          exact (mul_le_of_le_one_right (norm_nonneg _) (by
            rw [show (((Pz ^ k).coeff n : ℤ) : K) =
              algebraMap ℚ_[p] K ((((Pz ^ k).coeff n : ℤ) : ℤ_[p]) : ℚ_[p]) by simp,
              gk_norm_padicInt]; exact PadicInt.norm_le_one _)).trans (hcoeff_le k)
        linarith [(hnorm.trans (zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le)
          (by omega : -(k : ℤ) ≤ -(N : ℤ)))).trans_lt hN]
      exact ⟨lt_of_le_of_lt hle_pk (lt_trans (Nat.mul_lt_mul_of_pos_left hk_lt hp.pos)
        (Nat.lt_succ_self _)), hk_lt⟩
    have hG_eq_T : ∀ n, PowerSeries.coeff n G = ∑' k, T n k := fun n ↦ by
      simp only [G, PowerSeries.coeff_mk]
      rw [tsum_eq_sum (s := range (n + 1)) fun k hk ↦ by
        simp only [mem_range, not_lt] at hk; simp [T, hP_pow_zero k n (by omega)]]
    simp_rw [hG_eq_T]
    rw [← Summable.tsum_comm hT_sum, tsum_eq_single 0 (fun k hk ↦ ?_)]
    · rw [tsum_eq_single 0 (fun n hn ↦ by simp [T, pow_zero, PowerSeries.coeff_one, hn])]; simp [T]
    · rw [tsum_eq_sum (s := range (p * k + 1)) fun n hn ↦ by
          simp only [mem_range, not_lt] at hn; simp [T, hP_deg k n (by omega)],
        ← Finset.mul_sum]
      have heval : ∑ n ∈ range (p * k + 1), PowerSeries.coeff n (P ^ k) = 0 := by
        simp_rw [hP_int, ← Int.cast_sum]
        rw [show ∑ n ∈ range (p * k + 1), (Pz ^ k).coeff n = (Pz ^ k).eval 1 by
            rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hP_deg_le k) (Nat.lt_succ_self _))]
            simp,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow,
          Polynomial.eval_X, one_pow, sub_self, zero_pow hk, Int.cast_zero]
      rw [heval, mul_zero]
  rw [← hLHS_eval, hFG, hRHS_eval]

/-- **Dwork Splitting Function Properties**: for an odd prime $p$, complete ultrametric
$K / \mathbb{Q}_p$, and $\pi \in K$ with $\pi^{p - 1} = -p$:
1. $\theta_\pi(z)$ converges for every $\|z\| \le 1$;
2. $\theta_\pi(\omega_p(a)) = \zeta_\pi^a$ for every $a \in \mathbb{N}$;
3. $\zeta_\pi^p = 1$, $\|\zeta_\pi - 1\| = \|\pi\|$, and `IsPrimitiveRoot (gkDworkZeta p π) p`. -/
theorem gkDworkExp_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K] {π : K}
    (hπ : π ^ (p - 1) = -(p : K)) :
    (∀ z : K, ‖z‖ ≤ 1 →
      Summable fun n : ℕ ↦ (gkDworkCoeff p n : K) * π ^ n * z ^ n) ∧
    (∀ a : ℕ, gkDworkExp p π (algebraMap ℚ_[p] K (klTeichmuller p (a : ℤ_[p]) : ℚ_[p])) =
      gkDworkZeta p π ^ a) ∧
    gkDworkZeta p π ^ p = 1 ∧
    ‖gkDworkZeta p π - 1‖ = ‖π‖ ∧
    IsPrimitiveRoot (gkDworkZeta p π) p := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have _ : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  have hsum : ∀ z : K, ‖z‖ ≤ 1 →
      Summable fun n : ℕ ↦ (gkDworkCoeff p n : K) * π ^ n * z ^ n :=
    fun z hz ↦ gk_dwork_summable hp2 hπ z hz
  have hinv : gkDworkZeta p π * gkDworkExp p π (-1) = 1 := by
    have h1 := gk_dwork_prod_one hp2 hπ 1
    rw [Nat.cast_one, (klTeichmuller_props hp2).2.2.1.2.1, PadicInt.coe_one, map_one, pow_one] at h1
    exact h1
  have hsplit : ∀ a : ℕ,
      gkDworkExp p π (algebraMap ℚ_[p] K (klTeichmuller p (a : ℤ_[p]) : ℚ_[p])) =
        gkDworkZeta p π ^ a := fun a ↦ by
    have ha := gk_dwork_prod_one hp2 hπ a
    have h1 : gkDworkExp p π (-1) ^ a * gkDworkZeta p π ^ a = 1 := by
      rw [← mul_pow, mul_comm, hinv, one_pow]
    linear_combination gkDworkZeta p π ^ a * ha -
      gkDworkExp p π (algebraMap ℚ_[p] K (klTeichmuller p (a : ℤ_[p]) : ℚ_[p])) * h1
  have hzp : gkDworkZeta p π ^ p = 1 := by
    rw [← hsplit p, show klTeichmuller p (p : ℤ_[p]) = 0 from
      ((klTeichmuller_props hp2).2.2.2.1 (p : ℤ_[p])).mpr (by
        rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)),
      PadicInt.coe_zero, map_zero, gkDworkExp_eq,
      tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, mul_zero])]
    simp
  have hnorm_sub : ‖gkDworkZeta p π - 1‖ = ‖π‖ := by
    have hs1 := hsum 1 (by simp)
    have hts : gkDworkZeta p π - 1 =
        π + ∑' n : ℕ, (gkDworkCoeff p (n + 2) : K) * π ^ (n + 2) := by
      unfold gkDworkZeta gkDworkExp
      have h1 := hs1.tsum_eq_zero_add
      have h2 := ((summable_nat_add_iff 1).mpr hs1).tsum_eq_zero_add
      simp only [one_pow, mul_one, gkDworkCoeff_zero, Rat.cast_one, pow_zero] at h1 h2 ⊢
      have ha1 : gkDworkCoeff p 1 = 1 := by simpa [hp.one_lt.not_ge] using gkDworkCoeff_succ p 0
      rw [h1, h2, ha1, Rat.cast_one, pow_one, one_mul, add_sub_cancel_left]
    have htail_lt : ‖∑' n : ℕ, (gkDworkCoeff p (n + 2) : K) * π ^ (n + 2)‖ < ‖π‖ := by
      have hpi_pos : 0 < ‖π‖ := by
        rw [gk_norm_pi hπ]; exact Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
      have hterm_lt :
          ∀ n : ℕ, ‖(gkDworkCoeff p (n + 2) : K) * π ^ (n + 2)‖ < ‖π‖ := by
        intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
        · have ha2 : gkDworkCoeff p 2 = 1 / 2 := by
            have h1 : gkDworkCoeff p 1 = 1 := by
              simpa [hp.one_lt.not_ge] using gkDworkCoeff_succ p 0
            have h2 := gkDworkCoeff_succ p 1
            rw [ite_eq_right (by have := hp.two_le; omega : ¬p ≤ 2), h1, add_zero] at h2
            norm_num at h2 ⊢; linarith
          rw [zero_add, ha2, show ((1 / 2 : ℚ) : K) = (2 : K)⁻¹ by norm_num, norm_mul, norm_inv,
            show (2 : K) = algebraMap ℚ_[p] K (((2 : ℕ) : ℤ_[p]) : ℚ_[p]) by
              rw [PadicInt.coe_natCast, map_natCast, Nat.cast_ofNat],
            gk_norm_padicInt, PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr
              (fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))),
            inv_one, one_mul, norm_pow, sq]
          have hlt1 : ‖π‖ < 1 := by
            rw [gk_norm_pi hπ]
            exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
              (div_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hp1))
          nlinarith
        · refine (gk_dworkTerm_norm_le hp2 hπ (n + 2)).trans_lt ?_
          rw [gk_norm_pi hπ]
          refine Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.one_lt) ?_
          have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub hp.one_le]; push_cast; ring
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
          have hn3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 2)
          rw [neg_mul, neg_div, neg_lt_neg_iff, div_lt_iff₀ (by exact_mod_cast hp1),
            div_mul_eq_mul_div, div_mul_eq_mul_div,
            lt_div_iff₀ (by exact_mod_cast pow_pos hp.pos 2)]
          simp only [Nat.cast_pow, h2]
          nlinarith [mul_le_mul_of_nonneg_left hn3 (sq_nonneg ((p : ℝ) - 1)),
            mul_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ)) (by linarith : (0 : ℝ) ≤ (p : ℝ) - 3)]
      have hts_sum : Summable fun n : ℕ ↦ (gkDworkCoeff p (n + 2) : K) * π ^ (n + 2) := by
        simpa [one_pow, mul_one, add_assoc] using (summable_nat_add_iff 2).mpr hs1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp
        (Nat.cofinite_eq_atTop ▸ hts_sum.tendsto_cofinite_zero)) (‖π‖ / 2) (half_pos hpi_pos)
      set B := max (‖π‖ / 2)
        (Finset.sup' (range (N + 1)) ⟨0, mem_range.mpr (Nat.succ_pos N)⟩
          fun m ↦ ‖(gkDworkCoeff p (m + 2) : K) * π ^ (m + 2)‖)
      refine (show ‖∑' n : ℕ, (gkDworkCoeff p (n + 2) : K) * π ^ (n + 2)‖ ≤ B from
        le_of_tendsto hts_sum.hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun k ↦
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
            (le_trans (by positivity) (le_max_left _ _)) fun m _ ↦ by
              by_cases hm : m < N + 1
              · exact le_trans (Finset.le_sup' (fun m ↦
                  ‖(gkDworkCoeff p (m + 2) : K) * π ^ (m + 2)‖) (mem_range.mpr hm))
                  (le_max_right _ _)
              · have := hN m (by omega)
                simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
                exact le_trans this.le (le_max_left _ _))).trans_lt
        (max_lt (half_lt_self hpi_pos) ((Finset.sup'_lt_iff _).mpr fun m _ ↦ hterm_lt m))
    rw [hts, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail_lt.ne',
      max_eq_left htail_lt.le]
  have hprim : IsPrimitiveRoot (gkDworkZeta p π) p := by
    have hne1 : gkDworkZeta p π ≠ 1 := fun h1 ↦ by
      rw [h1, sub_self, norm_zero] at hnorm_sub
      exact (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) _).ne'
        (gk_norm_pi hπ ▸ hnorm_sub).symm
    refine IsPrimitiveRoot.iff_orderOf.mpr ?_
    exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hzp)).resolve_left
      fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
  exact ⟨hsum, hsplit, hzp, hnorm_sub, hprim⟩

/-- The Dwork additive character $\psi_\pi : \mathbb{Z}/p\mathbb{Z} \to K^\times$ sending
$a \mapsto \zeta_\pi^a$. -/
def gkDworkAddChar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K] (π : K)
    (hπ : π ^ (p - 1) = -(p : K)) : AddChar (ZMod p) K :=
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  AddChar.zmodChar p (gkDworkExp_props hp2 hπ).2.2.1

/-- Evaluation of `gkDworkAddChar` at $a \in \mathbb{Z}/p\mathbb{Z}$ via the splitting function
$\psi_\pi(a) = \theta_\pi(\omega_p(a)) = \zeta_\pi^{a.\mathrm{val}}$. -/
theorem gkDworkAddChar_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K] {π : K}
    (hπ : π ^ (p - 1) = -(p : K)) (a : ZMod p) :
    gkDworkAddChar p hp2 π hπ a =
      gkDworkExp p π (gkTeichChar p hp2 K a) ∧
    gkDworkAddChar p hp2 π hπ a = gkDworkZeta p π ^ a.val ∧
    (gkDworkAddChar p hp2 π hπ).IsPrimitive := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hval : gkDworkAddChar p hp2 π hπ a = gkDworkZeta p π ^ a.val := by
    unfold gkDworkAddChar; rw [AddChar.zmodChar_apply]
  refine ⟨?_, hval, ?_⟩
  · rw [hval, gkTeichChar_apply, (gkDworkExp_props hp2 hπ).2.1 a.val]
  · unfold gkDworkAddChar
    exact AddChar.zmodChar_primitive_of_primitive_root p (gkDworkExp_props hp2 hπ).2.2.2.2

end DworkSplitting

/-! ### 2. The Gross–Koblitz Gauss-Sum Formula -/

section GrossKoblitz

/-- **The Gross–Koblitz Formula**: for an odd prime $p$, a complete ultrametric normed field
$K / \mathbb{Q}_p$ containing $\pi$ with $\pi^{p - 1} = -p$, and any integer $0 \le b \le p - 2$,
$$\mathrm{gaussSum}\bigl(\omega_p^{-b},\, \psi_\pi\bigr)
  = -\pi^b \cdot \Gamma_p\!\left(\frac{b}{p - 1}\right).$$ -/
theorem gkGrossKoblitz {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K] {π : K}
    (hπ : π ^ (p - 1) = -(p : K)) (b : ℕ) (hb : b ≤ p - 2) :
    gaussSum ((gkTeichChar p hp2 K)⁻¹ ^ b) (gkDworkAddChar p hp2 π hπ) =
      -π ^ b * algebraMap ℚ_[p] K (gkPadicGamma p (gkDivPred p b) : ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have _ : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  have hpi_ne : π ≠ 0 := by
    intro h0; rw [h0, zero_pow hp1.ne'] at hπ
    exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hπ.symm
  have hpi_p : π ^ p = -(p : K) * π := by
    rw [show π ^ p = π ^ (p - 1 + 1) by congr 1; omega, pow_succ, hπ]
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · simp only [pow_zero, gkDivPred, Nat.cast_zero, zero_mul, gkPadicGamma_zero hp2,
      PadicInt.coe_one, map_one, mul_one]
    have hψ_ne : gkDworkAddChar p hp2 π hπ ≠ 1 := fun h1 ↦ by
      have h1' := congrArg (fun ψ : AddChar (ZMod p) K ↦ ψ (1 : ZMod p)) h1
      have _ : Fact (1 < p) := ⟨hp.one_lt⟩
      rw [(gkDworkAddChar_apply hp2 hπ 1).2.1, ZMod.val_one, pow_one, one_apply] at h1'
      exact (gkDworkExp_props hp2 hπ).2.2.2.2.ne_one hp.one_lt h1'
    have hsum0 : ∑ x : ZMod p, gkDworkAddChar p hp2 π hπ x = 0 :=
      AddChar.sum_eq_zero_of_ne_one hψ_ne
    have hg : gaussSum (1 : MulChar (ZMod p) K) (gkDworkAddChar p hp2 π hπ) =
        (∑ x : ZMod p, gkDworkAddChar p hp2 π hπ x) - gkDworkAddChar p hp2 π hπ 0 := by
      rw [gaussSum, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)),
        MulChar.map_zero, zero_mul, zero_add]
      have her : ∑ x ∈ Finset.univ.erase (0 : ZMod p),
          (1 : MulChar (ZMod p) K) x * gkDworkAddChar p hp2 π hπ x =
          ∑ x ∈ Finset.univ.erase (0 : ZMod p), gkDworkAddChar p hp2 π hπ x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [MulChar.one_apply (Ne.isUnit (mem_erase.mp hx).1), one_mul]
      rw [her, eq_sub_iff_add_eq, add_comm, Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    rw [hg, hsum0, zero_sub, AddChar.map_zero_eq_one]
  · set az : ℤ_[p] := gkDivPred p b
    set a : K := algebraMap ℚ_[p] K (az : ℚ_[p])
    have ha_eq : ((p - 1 : ℕ) : K) * a = (b : K) := by
      simpa [a, az] using congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K (z : ℚ_[p]))
        (gkDivPred_mul p b)
    have ha_norm : ‖a‖ ≤ 1 := by rw [gk_norm_padicInt]; exact PadicInt.norm_le_one az
    let A : ℕ → ℕ → K := fun i j ↦
      if j ≤ p * i + b then (gkDworkCoeff p (p * i + b - j) : K) * π ^ (p * i + b - j) else 0
    have hA_diag_sum : Summable (fun i : ℕ ↦ A i i) := by
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
      rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
      have hrate : (p : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) *
          ((p - 1 : ℕ) : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by
          rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos (div_pos (by exact_mod_cast hp1)
            (by exact_mod_cast pow_pos hp.pos 2)) (by exact_mod_cast hp1)))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _) hrate)
      simp only [A, ite_eq_left (by nlinarith [hp.one_lt] : i ≤ p * i + b)]
      refine (gk_dworkTerm_norm_le hp2 hπ (p * i + b - i)).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) ?_
      have hcast : (((p - 1 : ℕ) : ℝ) * (i : ℝ)) ≤ ((p * i + b - i : ℕ) : ℝ) := by
        exact_mod_cast (show (p - 1) * i ≤ p * i + b - i by rw [Nat.sub_mul, one_mul]; omega)
      nlinarith [show (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) by positivity]
    have hω_pow_K : ∀ x : ZMod p, x ≠ 0 → (gkTeichChar p hp2 K x) ^ (p - 1) = 1 := by
      intro x hx
      rw [gkTeichChar_apply, ← map_pow, ← PadicInt.coe_pow, gk_teich_pow_pred hp2 hx,
        PadicInt.coe_one, map_one]
    have hgauss_trace : gaussSum ((gkTeichChar p hp2 K)⁻¹ ^ b) (gkDworkAddChar p hp2 π hπ) =
        ((p - 1 : ℕ) : K) * ∑' i : ℕ, A i i := by
      have horth : ∀ n : ℕ, ∑ x : ZMod p,
          ((gkTeichChar p hp2 K)⁻¹ ^ b) x * (gkTeichChar p hp2 K x) ^ n =
          if (p - 1) ∣ (n + p - 1 - b) then ((p - 1 : ℕ) : K) else 0 := by
        intro n
        have hne_exp : n + (p - 1) - b ≠ 0 := by omega
        have hrew : ∑ x : ZMod p, ((gkTeichChar p hp2 K)⁻¹ ^ b) x *
              (gkTeichChar p hp2 K x) ^ n =
            ∑ x : ZMod p, (gkTeichChar p hp2 K ^ (n + (p - 1) - b)) x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x = 0
          · subst hx
            rw [MulChar.pow_apply' _ hbpos.ne', MulChar.pow_apply' _ hne_exp,
              MulChar.map_zero, MulChar.map_zero, zero_pow hbpos.ne', zero_pow hne_exp, zero_mul]
          · have hinv : (gkTeichChar p hp2 K)⁻¹ x * gkTeichChar p hp2 K x = 1 := by
              rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Ne.isUnit hx)]
            have hω_ne : gkTeichChar p hp2 K x ≠ 0 := fun h0 ↦ by
              rw [h0, mul_zero] at hinv; exact zero_ne_one hinv
            rw [MulChar.pow_apply' _ hbpos.ne', MulChar.pow_apply' _ hne_exp,
              eq_inv_of_mul_eq_one_left hinv, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero b hω_ne),
              ← pow_add, show b + (n + (p - 1) - b) = n + (p - 1) by omega, pow_add,
              hω_pow_K x hx, mul_one]
        rw [hrew]
        by_cases hd : (p - 1) ∣ (n + p - 1 - b)
        · rw [ite_eq_left hd]; obtain ⟨q, hq⟩ := hd
          have htriv : gkTeichChar p hp2 K ^ (n + (p - 1) - b) = 1 := by
            ext x
            rw [MulChar.pow_apply_coe, show n + (p - 1) - b = (p - 1) * q by omega, pow_mul,
              hω_pow_K (x : ZMod p) x.ne_zero, one_pow, MulChar.one_apply x.isUnit]
          rw [htriv, MulChar.sum_one_eq_card_units, ZMod.card_units]
        · rw [ite_eq_right hd]
          refine MulChar.sum_eq_zero_of_ne_one fun htriv ↦ hd ?_
          obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
          have hord : orderOf g = p - 1 := by
            rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
              ZMod.card_units]
          have h1 := congrArg (fun χ : MulChar (ZMod p) K ↦ χ (g : ZMod p)) htriv
          rw [MulChar.pow_apply_coe, MulChar.one_apply g.isUnit, gkTeichChar_apply] at h1
          have h1_z : klTeichmuller p ((g : ZMod p).val : ℤ_[p]) ^ (n + (p - 1) - b) = 1 := by
            apply Subtype.val_injective; apply (algebraMap ℚ_[p] K).injective
            simpa [map_pow, PadicInt.coe_pow] using h1
          have hgp : g ^ (n + (p - 1) - b) = 1 := Units.ext (by
            have := congrArg PadicInt.toZMod h1_z
            rw [map_pow, map_one, gk_teich_toZMod hp2] at this; simpa using this)
          have := orderOf_dvd_of_pow_eq_one hgp; rw [hord] at this
          simpa [show n + p - 1 - b = n + (p - 1) - b by omega] using this
      rw [gaussSum]
      have hterm_sum : ∀ x : ZMod p,
          ((gkTeichChar p hp2 K)⁻¹ ^ b) x * gkDworkAddChar p hp2 π hπ x =
          ∑' n : ℕ, ((gkTeichChar p hp2 K)⁻¹ ^ b) x *
            ((gkDworkCoeff p n : K) * π ^ n * (gkTeichChar p hp2 K x) ^ n) := fun x ↦ by
        rw [(gkDworkAddChar_apply hp2 hπ x).1, gkDworkExp_eq, tsum_mul_left]
      simp_rw [hterm_sum]
      have hsum_x : ∀ x : ZMod p, Summable fun n : ℕ ↦ ((gkTeichChar p hp2 K)⁻¹ ^ b) x *
          ((gkDworkCoeff p n : K) * π ^ n * (gkTeichChar p hp2 K x) ^ n) := fun x ↦
        ((gkDworkExp_props hp2 hπ).1 (gkTeichChar p hp2 K x) (by
          rw [gkTeichChar_apply, gk_norm_padicInt]; exact PadicInt.norm_le_one _)).mul_left _
      rw [← Summable.tsum_finsetSum (fun x _ ↦ hsum_x x)]
      have hrew_n : ∀ n : ℕ,
          (∑ x : ZMod p, ((gkTeichChar p hp2 K)⁻¹ ^ b) x *
            ((gkDworkCoeff p n : K) * π ^ n * (gkTeichChar p hp2 K x) ^ n)) =
          if (p - 1) ∣ (n + p - 1 - b) then
            ((p - 1 : ℕ) : K) * ((gkDworkCoeff p n : K) * π ^ n) else 0 := fun n ↦ by
        have h1 : ∑ x : ZMod p, ((gkTeichChar p hp2 K)⁻¹ ^ b) x *
              ((gkDworkCoeff p n : K) * π ^ n * (gkTeichChar p hp2 K x) ^ n) =
            (∑ x : ZMod p, ((gkTeichChar p hp2 K)⁻¹ ^ b) x * (gkTeichChar p hp2 K x) ^ n) *
              ((gkDworkCoeff p n : K) * π ^ n) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, horth n]; split_ifs <;> simp
      simp_rw [hrew_n]
      rw [← tsum_mul_left]
      refine tsum_eq_tsum_of_ne_zero_bij (fun i ↦ (p - 1) * (i : ℕ) + b)
        (fun i₁ i₂ h ↦ Subtype.ext (Nat.eq_of_mul_eq_mul_left hp1 (by
          dsimp only at h; omega))) ?_ ?_
      · intro n hn; simp only [Function.mem_support, ne_eq] at hn
        have hd : (p - 1) ∣ (n + p - 1 - b) := by
          by_contra hnd; exact hn (by rw [ite_eq_right hnd])
        by_cases hbn : b ≤ n
        · have hd' : (p - 1) ∣ (n - b) := by
            rw [show n + p - 1 - b = (n - b) + (p - 1) by omega] at hd
            exact (Nat.dvd_add_left dvd_rfl).mp hd
          obtain ⟨i, hi⟩ := hd'
          have hi_eq : (p - 1) * i + b = n := by omega
          have hsub : p * i + b - i = n := by
            rw [← hi_eq, Nat.sub_mul, one_mul]
            have : i ≤ p * i := Nat.le_mul_of_pos_left i hp.pos; omega
          have hi_mem : i ∈ Function.support (fun i : ℕ ↦ ((p - 1 : ℕ) : K) * A i i) := by
            simp only [Function.mem_support, ne_eq, A,
              ite_eq_left (by nlinarith [hp.one_lt] : i ≤ p * i + b), hsub]
            simpa [ite_eq_left hd] using hn
          exact ⟨⟨i, hi_mem⟩, hi_eq⟩
        · exfalso; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      · intro i
        have hsub : p * (i : ℕ) + b - (i : ℕ) = (p - 1) * (i : ℕ) + b := by
          rw [Nat.sub_mul, one_mul]
          have : (i : ℕ) ≤ p * (i : ℕ) := Nat.le_mul_of_pos_left _ hp.pos; omega
        have hd : (p - 1) ∣ ((p - 1) * (i : ℕ) + b + p - 1 - b) :=
          ⟨(i : ℕ) + 1, by rw [mul_add, mul_one]; omega⟩
        simp only [A, ite_eq_left (by nlinarith [hp.one_lt] : (i : ℕ) ≤ p * (i : ℕ) + b), hsub,
          ite_eq_left hd]
    let w : ℕ → K := fun i ↦
      (-1 : K) ^ i * π⁻¹ ^ i * algebraMap ℚ_[p] K (gkRisingFac (az : ℚ_[p]) i)
    let h : ℕ → ℕ → K := fun k i ↦
      if k < i then
        (-1 : K) ^ (i - 1 - k) * π⁻¹ ^ (i - k) * ∏ t ∈ Ico (k + 1) i, ((t : K) + a)
      else 0
    let AD : ℕ → ℕ → K := fun i k ↦ A i k * ((k : K) + a) + A i (k + 1) * π
    let DA : ℕ → ℕ → K := fun i k ↦
      ((i : K) + a) * A i k + if 1 ≤ i then π * A (i - 1) k else 0
    have hintertwine : ∀ i k, (p : K) * DA i k = AD i k := by
      intro i k; dsimp only [DA, AD, A]
      by_cases hk : k ≤ p * i + b
      · have hmul_sub : ((p * i + b - k : ℕ) : K) * (gkDworkCoeff p (p * i + b - k) : K) *
            π ^ (p * i + b - k) =
            (if 1 ≤ p * i + b - k then (gkDworkCoeff p (p * i + b - k - 1) : K) *
              π ^ (p * i + b - k - 1) * π else 0) +
            (if p ≤ p * i + b - k then -(p : K) * π *
              ((gkDworkCoeff p (p * i + b - k - p) : K) * π ^ (p * i + b - k - p)) else 0) := by
          rcases Nat.eq_zero_or_pos (p * i + b - k) with h0 | hpos
          · rw [h0]; simp [hp.ne_zero]
          · have hrec := congrArg (Rat.cast (K := K)) (gkDworkCoeff_succ p (p * i + b - k - 1))
            rw [show p * i + b - k - 1 + 1 = p * i + b - k by omega, Rat.cast_mul,
              Rat.cast_natCast, Rat.cast_add] at hrec
            rw [hrec, add_mul, ite_eq_left (by omega : 1 ≤ p * i + b - k)]
            have hpi1 : π ^ (p * i + b - k) = π ^ (p * i + b - k - 1) * π := by
              conv_lhs => rw [← Nat.sub_add_cancel hpos]; rw [pow_succ]
            by_cases hpn : p ≤ p * i + b - k
            · rw [ite_eq_left hpn, ite_eq_left hpn]
              have hpip : π ^ (p * i + b - k) = -(p : K) * π * π ^ (p * i + b - k - p) := by
                conv_lhs => rw [← Nat.sub_add_cancel hpn]
                rw [pow_add, hpi_p]; ring
              rw [hpi1]; conv_lhs => rhs; rw [← hpi1, hpip]
              ring
            · rw [ite_eq_right hpn, ite_eq_right hpn, Rat.cast_zero, zero_mul, hpi1]; ring
        have hlin : (p : K) * ((i : K) + a) - ((k : K) + a) = ((p * i + b - k : ℕ) : K) := by
          rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_mul]
          have : ((p - 1 : ℕ) : K) = (p : K) - 1 := by
            rw [Nat.cast_sub hp.one_le]; push_cast; ring
          rw [this] at ha_eq; linear_combination ha_eq
        have h1 : (p : K) * (if 1 ≤ i then π * (if k ≤ p * (i - 1) + b then
            (gkDworkCoeff p (p * (i - 1) + b - k) : K) * π ^ (p * (i - 1) + b - k) else 0)
            else 0) =
            -(if p ≤ p * i + b - k then -(p : K) * π *
              ((gkDworkCoeff p (p * i + b - k - p) : K) * π ^ (p * i + b - k - p)) else 0) := by
          by_cases hpn : p ≤ p * i + b - k
          · have hi1 : 1 ≤ i := by by_contra h0; push Not at h0; interval_cases i; omega
            have hpmul : p * (i - 1) + p = p * i := by
              rw [← mul_add_one, Nat.sub_add_cancel hi1]
            rw [ite_eq_left hi1, ite_eq_left (by omega : k ≤ p * (i - 1) + b),
              ite_eq_left hpn, show p * (i - 1) + b - k = p * i + b - k - p by omega]; ring
          · rw [ite_eq_right hpn, neg_zero]
            by_cases hi1 : 1 ≤ i
            · have hpmul : p * (i - 1) + p = p * i := by
                rw [← mul_add_one, Nat.sub_add_cancel hi1]
              rw [ite_eq_left hi1, ite_eq_right (by omega : ¬k ≤ p * (i - 1) + b), mul_zero,
                mul_zero]
            · rw [ite_eq_right hi1, mul_zero]
        have h2 : (if k + 1 ≤ p * i + b then
            (gkDworkCoeff p (p * i + b - (k + 1)) : K) * π ^ (p * i + b - (k + 1)) else 0) * π =
            (if 1 ≤ p * i + b - k then (gkDworkCoeff p (p * i + b - k - 1) : K) *
              π ^ (p * i + b - k - 1) * π else 0) := by
          by_cases hk1 : k + 1 ≤ p * i + b
          · rw [ite_eq_left hk1, ite_eq_left (by omega : 1 ≤ p * i + b - k),
              show p * i + b - (k + 1) = p * i + b - k - 1 by omega]
          · rw [ite_eq_right hk1, ite_eq_right (by omega : ¬1 ≤ p * i + b - k), zero_mul]
        rw [ite_eq_left hk, mul_add, ← mul_assoc, h1, h2]
        linear_combination
          hlin * ((gkDworkCoeff p (p * i + b - k) : K) * π ^ (p * i + b - k)) + hmul_sub
      · rw [ite_eq_right hk, ite_eq_right (by omega : ¬k + 1 ≤ p * i + b)]
        have h3 : (if 1 ≤ i then π * (if k ≤ p * (i - 1) + b then
            (gkDworkCoeff p (p * (i - 1) + b - k) : K) * π ^ (p * (i - 1) + b - k) else 0)
            else 0) = 0 := by
          split_ifs with hi1 hk'
          · exfalso; have : p * (i - 1) + p = p * i := by
              rw [← mul_add_one, Nat.sub_add_cancel hi1]
            omega
          · simp
          · rfl
        rw [h3]; simp
    have hnorm_h : ∀ k i, k < i →
        ‖h k i‖ ≤ (p : ℝ) ^ (((i - k : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
      intro k i hki; simp only [h, ite_eq_left hki, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, norm_inv, gk_norm_pi hπ, norm_prod]
      have hprod_le : ∀ s : Finset ℕ, ∏ t ∈ s, ‖(t : K) + a‖ ≤ 1 := by
        classical
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert t s hts ih =>
          rw [Finset.prod_insert hts]
          have ht : ‖(t : K) + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            (by rw [show (t : K) = algebraMap ℚ_[p] K ((t : ℤ_[p]) : ℚ_[p]) by simp,
                gk_norm_padicInt]; exact PadicInt.norm_le_one _) ha_norm)
          exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) ht).trans ih
      refine (mul_le_of_le_one_right (by positivity) (hprod_le _)).trans_eq ?_
      rw [← Real.rpow_neg hp0.le, neg_div, neg_neg, ← Real.rpow_natCast,
        ← Real.rpow_mul hp0.le, one_div, inv_mul_eq_div]
    have hnorm_AD : ∀ i k, k < i →
        ‖AD i k‖ ≤ (p : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) *
          ((p * i + b - k : ℕ) : ℝ)) := by
      intro i k hki; dsimp only [AD]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        have hka : ‖(k : K) + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (by rw [show (k : K) = algebraMap ℚ_[p] K ((k : ℤ_[p]) : ℚ_[p]) by simp,
            gk_norm_padicInt]; exact PadicInt.norm_le_one _) ha_norm)
        refine (mul_le_of_le_one_right (norm_nonneg _) hka).trans ?_
        simp only [A, ite_eq_left (by nlinarith [hp.one_lt] : k ≤ p * i + b)]
        exact gk_dworkTerm_norm_le hp2 hπ _
      · rw [norm_mul, gk_norm_pi hπ]
        simp only [A, ite_eq_left (by nlinarith [hp.one_lt] : k + 1 ≤ p * i + b)]
        refine (mul_le_mul_of_nonneg_right (gk_dworkTerm_norm_le hp2 hπ _)
          (Real.rpow_nonneg hp0.le _)).trans ?_
        rw [← Real.rpow_add hp0]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) ?_
        have h2i : 2 * i ≤ p * i := Nat.mul_le_mul_right i hp.two_le
        have hsub : ((p * i + b - (k + 1) : ℕ) : ℝ) = ((p * i + b - k : ℕ) : ℝ) - 1 := by
          rw [show p * i + b - (k + 1) = (p * i + b - k) - 1 by omega,
            Nat.cast_sub (by omega : 1 ≤ p * i + b - k), Nat.cast_one]
        rw [hsub]
        have hdiff : ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤ 1 / ((p - 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast pow_pos hp.pos 2) (by exact_mod_cast hp1)]
          exact_mod_cast (show (p - 1) * (p - 1) ≤ 1 * p ^ 2 by
            rw [one_mul, sq]; exact Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le p 1))
        rw [neg_div]; linarith
    have hT_bound : ∀ k i, k < i → ‖h k i * AD i k‖ ≤
        (p : ℝ) ^ (-(((p ^ 2 - 3 * p + 1 : ℕ) : ℝ) /
          ((p * (p - 1) : ℕ) : ℝ)) * (i : ℝ)) := by
      intro k i hki; rw [norm_mul]
      refine (mul_le_mul (hnorm_h k i hki) (hnorm_AD i k hki) (norm_nonneg _)
        (Real.rpow_nonneg hp0.le _)).trans ?_
      rw [← Real.rpow_add hp0]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
        (gk_trace_exp_le hp2 hki)
    have hT_sum : Summable (Function.uncurry fun k i : ℕ ↦ h k i * AD i k) := by
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
      have hpos_num : 0 < p ^ 2 - 3 * p + 1 := by
        nlinarith [show 3 ≤ p by have := hp.two_le; omega]
      have hr_lt : (p : ℝ) ^ (-(((p ^ 2 - 3 * p + 1 : ℕ) : ℝ) /
          ((p * (p - 1) : ℕ) : ℝ))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
          (neg_lt_zero.mpr (div_pos (by exact_mod_cast hpos_num)
            (by exact_mod_cast Nat.mul_pos hp.pos hp1)))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_nonneg hp0.le _) hr_lt)) ε hε
      refine Filter.mem_cofinite.mpr (((Set.finite_lt_nat N).prod (Set.finite_lt_nat N)).subset ?_)
      rintro ⟨k, i⟩ hki
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (norm_nonneg _), not_lt, Function.uncurry] at hki
      have hlt : k < i := by
        by_contra hge; simp only [h, ite_eq_right hge, zero_mul, norm_zero] at hki; linarith
      have hi_lt : i < N := by
        by_contra hi_ge
        have h1 := hN i (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hp0.le _) i),
          ← Real.rpow_natCast, ← Real.rpow_mul hp0.le] at h1
        exact absurd ((hT_bound k i hlt).trans_lt h1) (not_lt.mpr hki)
      exact ⟨lt_trans hlt hi_lt, hi_lt⟩
    have hrow : ∀ k : ℕ, (∑' i : ℕ, h k i * AD i k) = (p : K) * A k k := by
      intro k
      have hpart : ∀ N : ℕ, k + 2 ≤ N →
          (∑ i ∈ range N, h k i * DA i k) = A k k + h k (N - 1) * (((N - 1 : ℕ) : K) + a) *
            A (N - 1) k := by
        intro N hN; obtain ⟨m, rfl⟩ : ∃ m, N = k + 2 + m := ⟨N - (k + 2), by omega⟩
        induction m with
        | zero =>
          rw [add_zero, Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
            simp only [mem_range] at hi; simp [h, show ¬k < i by omega]), zero_add,
            show k + 2 - 1 = k + 1 by omega]
          simp only [h, ite_eq_left (Nat.lt_succ_self k), Nat.add_sub_cancel_left,
            Nat.sub_self, pow_zero, pow_one, Ico_self, prod_empty, mul_one, one_mul, DA,
            ite_eq_left (Nat.succ_le_succ (Nat.zero_le k)), Nat.add_sub_cancel]
          rw [mul_add, ← mul_assoc π⁻¹ π, inv_mul_cancel₀ hpi_ne, one_mul]; ring
        | succ r ih =>
          rw [show k + 2 + (r + 1) = (k + 2 + r) + 1 by omega, Finset.sum_range_succ,
            ih (by omega), show k + 2 + r - 1 = k + 1 + r by omega,
            show k + 2 + r + 1 - 1 = k + 2 + r by omega]
          have hstep : h k (k + 2 + r) =
              -π⁻¹ * (((k + 1 + r : ℕ) : K) + a) * h k (k + 1 + r) := by
            simp only [h, ite_eq_left (by omega : k < k + 2 + r),
              ite_eq_left (by omega : k < k + 1 + r)]
            rw [show Ico (k + 1) (k + 2 + r) = insert (k + 1 + r) (Ico (k + 1) (k + 1 + r)) by
                ext t; simp only [mem_Ico, mem_insert]; omega,
              Finset.prod_insert (by simp),
              show k + 2 + r - 1 - k = (k + 1 + r - 1 - k) + 1 by omega,
              show k + 2 + r - k = (k + 1 + r - k) + 1 by omega, pow_succ, pow_succ]; ring
          have hnew : h k (k + 2 + r) * DA (k + 2 + r) k =
              h k (k + 2 + r) * (((k + 2 + r : ℕ) : K) + a) * A (k + 2 + r) k -
              h k (k + 1 + r) * (((k + 1 + r : ℕ) : K) + a) * A (k + 1 + r) k := by
            simp only [DA, ite_eq_left (by omega : 1 ≤ k + 2 + r),
              show k + 2 + r - 1 = k + 1 + r by omega]
            rw [mul_add, ← mul_assoc (h k (k + 2 + r)),
              show h k (k + 2 + r) * (π * A (k + 1 + r) k) =
                -(h k (k + 1 + r) * (((k + 1 + r : ℕ) : K) + a) * A (k + 1 + r) k) by
                rw [hstep, show (-π⁻¹ * (((k + 1 + r : ℕ) : K) + a) * h k (k + 1 + r)) *
                    (π * A (k + 1 + r) k) = -((π⁻¹ * π) * (h k (k + 1 + r) *
                    (((k + 1 + r : ℕ) : K) + a) * A (k + 1 + r) k)) by ring,
                  inv_mul_cancel₀ hpi_ne, one_mul]]; ring
          rw [hnew]; ring
      have htail0 : Tendsto (fun N : ℕ ↦ h k (N - 1) * (((N - 1 : ℕ) : K) + a) * A (N - 1) k)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hr_lt : (p : ℝ) ^ (-(((p ^ 2 - 3 * p + 1 : ℕ) : ℝ) /
            ((p * (p - 1) : ℕ) : ℝ))) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
            (neg_lt_zero.mpr (div_pos
              (by exact_mod_cast (by nlinarith [show 3 ≤ p by have := hp.two_le; omega] :
                0 < p ^ 2 - 3 * p + 1))
              (by exact_mod_cast Nat.mul_pos hp.pos hp1)))
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _) hr_lt).comp
            (tendsto_sub_atTop_nat 1))
        filter_upwards [Filter.eventually_ge_atTop (k + 2)] with N hN
        have hlt : k < N - 1 := by omega
        rw [norm_mul, norm_mul]
        have hna : ‖(((N - 1 : ℕ) : K) + a)‖ ≤ 1 :=
          (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            (by rw [show ((N - 1 : ℕ) : K) =
                algebraMap ℚ_[p] K (((N - 1 : ℕ) : ℤ_[p]) : ℚ_[p]) by simp, gk_norm_padicInt]
                exact PadicInt.norm_le_one _) ha_norm)
        have hA_le : ‖A (N - 1) k‖ ≤
            (p : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) *
              ((p * (N - 1) + b - k : ℕ) : ℝ)) := by
          simp only [A, ite_eq_left (by nlinarith [hp.one_lt] : k ≤ p * (N - 1) + b)]
          exact gk_dworkTerm_norm_le hp2 hπ _
        calc ‖h k (N - 1)‖ * ‖((N - 1 : ℕ) : K) + a‖ * ‖A (N - 1) k‖
            ≤ ‖h k (N - 1)‖ * ‖A (N - 1) k‖ :=
              mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hna)
                (norm_nonneg _)
          _ ≤ (p : ℝ) ^ (((N - 1 - k : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) *
              (p : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) *
                ((p * (N - 1) + b - k : ℕ) : ℝ)) :=
              mul_le_mul (hnorm_h k (N - 1) hlt) hA_le (norm_nonneg _)
                (Real.rpow_nonneg hp0.le _)
          _ ≤ ((p : ℝ) ^ (-(((p ^ 2 - 3 * p + 1 : ℕ) : ℝ) /
                ((p * (p - 1) : ℕ) : ℝ)))) ^ (N - 1) := by
              rw [← Real.rpow_add hp0, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
                (gk_trace_exp_le hp2 hlt)
      have hDA_sum : Summable (fun i : ℕ ↦ h k i * DA i k) :=
        ((hT_sum.comp_injective (i := fun i : ℕ ↦ (k, i))
          (fun _ _ heq ↦ (Prod.mk.inj heq).2)).mul_left (p : K)⁻¹).congr fun i ↦ by
            simp only [Function.comp_apply, Function.uncurry]
            rw [← hintertwine i k]; field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
      have hts_DA : (∑' i : ℕ, h k i * DA i k) = A k k := by
        refine tendsto_nhds_unique hDA_sum.hasSum.tendsto_sum_nat ?_
        simpa using ((tendsto_const_nhds (x := A k k)).add htail0).congr'
          (by filter_upwards [Filter.eventually_ge_atTop (k + 2)] with N hN
              exact (hpart N hN).symm)
      rw [← hts_DA, ← tsum_mul_left]
      exact tsum_congr fun i ↦ by rw [← hintertwine i k]; ring
    have hrf_all : ∀ m : ℕ, algebraMap ℚ_[p] K (gkRisingFac (az : ℚ_[p]) (m + 1)) =
        a * ∏ t ∈ Ico 1 (m + 1), ((t : K) + a) := fun m ↦ by
      induction m with
      | zero => simp [a, gkRisingFac_succ, gkRisingFac_zero]
      | succ u ih =>
        rw [gkRisingFac_succ, map_mul, map_add, map_natCast, ih,
          show Ico 1 (u + 2) = insert (u + 1) (Ico 1 (u + 1)) by
            ext t; simp only [mem_Ico, mem_insert]; omega,
          Finset.prod_insert (by simp)]; ring
    have hcol : ∀ i : ℕ, (∑' k : ℕ, h k i * AD i k) = A i i - w i * A i 0 := by
      intro i
      rw [tsum_eq_sum (s := range i) fun k hk ↦ by
        simp only [mem_range, not_lt] at hk; simp [h, show ¬k < i by omega]]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp [w, gkRisingFac_zero]
      · have htele : ∀ k ∈ range i, h k i * AD i k =
            (if k + 1 = i then A i i
              else -(h (k + 1) i * (((k + 1 : ℕ) : K) + a)) * A i (k + 1)) +
            h k i * ((k : K) + a) * A i k := fun k hk ↦ by
          have hki : k < i := mem_range.mp hk
          dsimp only [AD]; rw [mul_add]
          rw [show h k i * (A i k * ((k : K) + a)) = h k i * ((k : K) + a) * A i k by ring,
            add_comm]; congr 1
          by_cases hlast : k + 1 = i
          · rw [ite_eq_left hlast, ← hlast]
            simp only [h, ite_eq_left (Nat.lt_succ_self k), Nat.add_sub_cancel,
              Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, pow_one, Ico_self, prod_empty,
              mul_one, one_mul]
            rw [show π⁻¹ * (A (k + 1) (k + 1) * π) = (π⁻¹ * π) * A (k + 1) (k + 1) by ring,
              inv_mul_cancel₀ hpi_ne, one_mul]
          · rw [ite_eq_right hlast]
            have hk1i : k + 1 < i := by omega
            have hstep : h k i = -π⁻¹ * (((k + 1 : ℕ) : K) + a) * h (k + 1) i := by
              simp only [h, ite_eq_left hki, ite_eq_left hk1i]
              rw [show Ico (k + 1) i = insert (k + 1) (Ico (k + 2) i) by
                  ext t; simp only [mem_Ico, mem_insert]; omega,
                Finset.prod_insert (by simp),
                show i - 1 - k = (i - 1 - (k + 1)) + 1 by omega,
                show i - k = (i - (k + 1)) + 1 by omega, pow_succ, pow_succ]; ring
            rw [hstep, show (-π⁻¹ * (((k + 1 : ℕ) : K) + a) * h (k + 1) i) * (A i (k + 1) * π) =
                -((π⁻¹ * π) * (h (k + 1) i * (((k + 1 : ℕ) : K) + a) * A i (k + 1))) by ring,
              inv_mul_cancel₀ hpi_ne, one_mul]; ring
        rw [Finset.sum_congr rfl htele]
        let g : ℕ → K := fun k ↦ if k = i then A i i else -(h k i * ((k : K) + a) * A i k)
        have hrew_g : ∀ k ∈ range i,
            (if k + 1 = i then A i i
              else -(h (k + 1) i * (((k + 1 : ℕ) : K) + a)) * A i (k + 1)) +
              h k i * ((k : K) + a) * A i k = g (k + 1) - g k := fun k hk ↦ by
          simp only [g, ite_eq_right (mem_range.mp hk).ne]; split_ifs <;> ring
        rw [Finset.sum_congr rfl hrew_g, Finset.sum_range_sub g i]
        simp only [g, ite_eq_left rfl, ite_eq_right hipos.ne, Nat.cast_zero, sub_neg_eq_add]
        have hw_eq : h 0 i * ((0 : K) + a) = -w i := by
          simp only [h, w, ite_eq_left hipos, Nat.sub_zero, zero_add]
          rw [show i = (i - 1) + 1 by omega, hrf_all (i - 1),
            show (i - 1) + 1 = i by omega, show (-1 : K) ^ i = -((-1 : K) ^ (i - 1)) by
              conv_lhs => rw [← Nat.sub_add_cancel hipos]; rw [pow_succ]; ring]; ring
        rw [show h 0 i * ((0 : K) + a) * A i 0 = -w i * A i 0 by rw [hw_eq]]; ring
    have hwA_eq : ∀ i : ℕ, w i * A i 0 =
        π ^ b * algebraMap ℚ_[p] K ((gkDworkCoeff p (p * i + b) : ℚ_[p]) * (p : ℚ_[p]) ^ i *
          gkRisingFac (az : ℚ_[p]) i) := fun i ↦ by
      simp only [w, A, ite_eq_left (Nat.zero_le _), Nat.sub_zero, map_mul, map_pow, map_natCast,
        show algebraMap ℚ_[p] K (gkDworkCoeff p (p * i + b) : ℚ_[p]) =
          (gkDworkCoeff p (p * i + b) : K) by simp]
      have hpow : (-1 : K) ^ i * π⁻¹ ^ i * π ^ (p * i + b) = π ^ b * (p : K) ^ i := by
        rw [pow_add, show π ^ (p * i) = π ^ i * (π ^ (p - 1)) ^ i by
            rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hp.one_le, pow_mul],
          hπ, show (-1 : K) ^ i * π⁻¹ ^ i * (π ^ i * (-(p : K)) ^ i * π ^ b) =
            (π⁻¹ * π) ^ i * ((-1 : K) * -(p : K)) ^ i * π ^ b by
            rw [mul_pow, mul_pow]; ring,
          inv_mul_cancel₀ hpi_ne, one_pow, one_mul, neg_mul_neg, one_mul, mul_comm]
      linear_combination ((gkDworkCoeff p (p * i + b) : K) *
        algebraMap ℚ_[p] K (gkRisingFac (az : ℚ_[p]) i)) * hpow
    have hboy_sum :
        Summable (fun i : ℕ ↦ (gkDworkCoeff p (p * i + b) : ℚ_[p]) * (p : ℚ_[p]) ^ i *
          gkRisingFac (az : ℚ_[p]) i) ∧
        (∑' i : ℕ, (gkDworkCoeff p (p * i + b) : ℚ_[p]) * (p : ℚ_[p]) ^ i *
          gkRisingFac (az : ℚ_[p]) i) = (gkPadicGamma p az : ℚ_[p]) := by
      have hB := (gkBoyarsky_identity hp2).2 (p - b) (by omega) (az - 1)
      have hBsum := (gkBoyarsky_identity hp2).1 (p - b) (az - 1)
      have harg : ((p - b : ℕ) : ℤ_[p]) + (p : ℤ_[p]) * (az - 1) = az := by
        have h1 : ((p - 1 : ℕ) : ℤ_[p]) * az = (b : ℤ_[p]) := gkDivPred_mul p b
        rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h1
        rw [Nat.cast_sub (by omega : b ≤ p)]; linear_combination h1
      have hne : (p : ℚ_[p]) * ((az - 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        refine mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) ?_
        rw [PadicInt.coe_sub, PadicInt.coe_one, sub_ne_zero]
        intro heq
        have h1 : az = 1 := Subtype.val_injective (by simpa using heq)
        have h2 := gkDivPred_mul p b; rw [show gkDivPred p b = az from rfl, h1, mul_one] at h2
        have h3 : (p - 1 : ℕ) = b := Nat.cast_injective (by exact_mod_cast h2)
        omega
      rw [ite_eq_right (by omega : p - b ≠ 0), harg, hBsum.tsum_eq_zero_add,
        mul_zero, ite_eq_right (by omega : ¬p - b ≤ 0), zero_add] at hB
      have hterm : ∀ i : ℕ, (if p - b ≤ p * (i + 1) then
          (gkDworkCoeff p (p * (i + 1) - (p - b)) : ℚ_[p]) * (p : ℚ_[p]) ^ (i + 1) *
            gkRisingFac ((az - 1 : ℤ_[p]) : ℚ_[p]) (i + 1) else 0) =
          ((p : ℚ_[p]) * ((az - 1 : ℤ_[p]) : ℚ_[p])) *
            ((gkDworkCoeff p (p * i + b) : ℚ_[p]) * (p : ℚ_[p]) ^ i *
              gkRisingFac (az : ℚ_[p]) i) := fun i ↦ by
        rw [ite_eq_left (by rw [mul_add, mul_one]; omega),
          show p * (i + 1) - (p - b) = p * i + b by rw [mul_add, mul_one]; omega,
          pow_succ, gkRisingFac_shift, PadicInt.coe_sub, PadicInt.coe_one, sub_add_cancel]; ring
      have hsum1 : Summable (fun i : ℕ ↦ ((p : ℚ_[p]) * ((az - 1 : ℤ_[p]) : ℚ_[p])) *
          ((gkDworkCoeff p (p * i + b) : ℚ_[p]) * (p : ℚ_[p]) ^ i *
            gkRisingFac (az : ℚ_[p]) i)) :=
        ((summable_nat_add_iff 1).mpr hBsum).congr hterm
      have hsum2 : Summable (fun i : ℕ ↦
          (gkDworkCoeff p (p * i + b) : ℚ_[p]) * (p : ℚ_[p]) ^ i *
            gkRisingFac (az : ℚ_[p]) i) :=
        (hsum1.mul_left ((p : ℚ_[p]) * ((az - 1 : ℤ_[p]) : ℚ_[p]))⁻¹).congr fun i ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      refine ⟨hsum2, mul_left_cancel₀ hne ?_⟩
      rw [← tsum_mul_left]; exact (tsum_congr fun i ↦ (hterm i).symm).trans hB
    have hwA_sum : Summable (fun i : ℕ ↦ w i * A i 0) :=
      ((hboy_sum.1.map (algebraMap ℚ_[p] K)
        (continuous_algebraMap ℚ_[p] K)).mul_left (π ^ b)).congr fun i ↦
          (hwA_eq i).symm
    have hcomm := Summable.tsum_comm hT_sum
    simp_rw [hrow, hcol] at hcomm
    rw [tsum_mul_left, hA_diag_sum.tsum_sub hwA_sum] at hcomm
    have htr : ((p - 1 : ℕ) : K) * ∑' i : ℕ, A i i = -∑' i : ℕ, w i * A i 0 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]; linear_combination -hcomm
    rw [hgauss_trace, htr]; simp_rw [hwA_eq]
    have hmap :=
      (hboy_sum.1.hasSum.map (algebraMap ℚ_[p] K) (continuous_algebraMap ℚ_[p] K)).tsum_eq
    dsimp only [Function.comp_apply] at hmap
    rw [tsum_mul_left, hmap, hboy_sum.2]; ring

end GrossKoblitz

/-! ### 3. Stickelberger Congruence and $p$-Adic Norm of Gauss Sums -/

section StickelbergerCongruence

/-- **Stickelberger Congruence and $p$-Adic Valuation of Gauss Sums**: for an odd prime $p$,
complete ultrametric $K / \mathbb{Q}_p$ with $\pi^{p - 1} = -p$, and $0 \le b \le p - 2$:
1. $\|g(\omega_p^{-b}, \psi_\pi)\| = \|\pi\|^b = p^{-b / (p - 1)}$;
2. $\|b!\, g(\omega_p^{-b}, \psi_\pi) / \pi^b + 1\| \le p^{-1}$ (i.e.,
   $g(\omega_p^{-b}, \psi_\pi) / \pi^b \equiv -1/b! \pmod{p}$). -/
theorem gkStickelberger_congr_and_norm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K] {π : K}
    (hπ : π ^ (p - 1) = -(p : K)) (b : ℕ) (hb : b ≤ p - 2) :
    ‖gaussSum ((gkTeichChar p hp2 K)⁻¹ ^ b) (gkDworkAddChar p hp2 π hπ)‖ = ‖π‖ ^ b ∧
    ‖(b.factorial : K) *
      (gaussSum ((gkTeichChar p hp2 K)⁻¹ ^ b) (gkDworkAddChar p hp2 π hπ) / π ^ b) + 1‖ ≤
      (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have _ : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  have hpi_ne : π ≠ 0 := by
    intro h0; rw [h0, zero_pow hp1.ne'] at hπ
    exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hπ.symm
  rw [gkGrossKoblitz hp2 hπ b hb]
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_neg, norm_pow, gk_norm_padicInt, (gkPadicGamma_props hp2).2.1, mul_one]
  · rw [show -π ^ b * algebraMap ℚ_[p] K (gkPadicGamma p (gkDivPred p b) : ℚ_[p]) / π ^ b =
        -algebraMap ℚ_[p] K (gkPadicGamma p (gkDivPred p b) : ℚ_[p]) by
        field_simp [pow_ne_zero b hpi_ne],
      show (b.factorial : K) *
          (-algebraMap ℚ_[p] K (gkPadicGamma p (gkDivPred p b) : ℚ_[p])) + 1 =
        algebraMap ℚ_[p] K
          ((1 - (b.factorial : ℤ_[p]) * gkPadicGamma p (gkDivPred p b) : ℤ_[p]) : ℚ_[p]) by
        simp; ring,
      gk_norm_padicInt]
    have hmod_arg : ‖gkDivPred p b - ((p - b : ℕ) : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      have hmul : ((p - 1 : ℕ) : ℤ_[p]) * (gkDivPred p b - ((p - b : ℕ) : ℤ_[p])) =
          (p : ℤ_[p]) * (((b + 1 : ℕ) : ℤ_[p]) - (p : ℤ_[p])) := by
        rw [mul_sub, gkDivPred_mul, Nat.cast_sub hp.one_le, Nat.cast_sub (by omega : b ≤ p)]
        push_cast; ring
      have h1 : ‖((p - 1 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp1 (Nat.sub_lt hp.pos one_pos)))
      have hn := congrArg norm hmul
      rw [norm_mul, h1, one_mul, norm_mul, PadicInt.norm_p] at hn
      rw [hn]; exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
        (PadicInt.norm_le_one _)
    have hgamma_diff :
        ‖gkPadicGamma p (gkDivPred p b) - gkPadicGamma p ((p - b : ℕ) : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ :=
      ((gkPadicGamma_props hp2).2.2.1 _ _).trans hmod_arg
    have hgamma_nat :
        ‖(b.factorial : ℤ_[p]) * gkPadicGamma p ((p - b : ℕ) : ℤ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [show (p : ℝ)⁻¹ = (p : ℝ) ^ (-(1 : ℕ) : ℤ) by simp,
        PadicInt.norm_le_pow_iff_mem_span_pow, pow_one,
        ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
        map_one, map_mul, map_natCast, (gkPadicGamma_props hp2).1 (p - b), gkGammaNat_eq]
      have hprod_eq : ∏ j ∈ (Ico 1 (p - b)).filter (fun j ↦ ¬p ∣ j), (j : ℤ_[p]) =
          ((p - b - 1).factorial : ℤ_[p]) := by
        rw [show (Ico 1 (p - b)).filter (fun j ↦ ¬p ∣ j) = Ico 1 (p - b) from
          Finset.filter_true_of_mem fun j hj ↦ Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hj).1
            (lt_of_lt_of_le (mem_Ico.mp hj).2 (Nat.sub_le p b))]
        have hfac : ∀ m : ℕ,
            ∏ j ∈ Ico 1 (m + 1), (j : ℤ_[p]) = (m.factorial : ℤ_[p]) := by
          intro m; induction m with
          | zero => simp
          | succ k ih =>
            rw [show Ico 1 (k + 2) = insert (k + 1) (Ico 1 (k + 1)) by
              ext j; simp only [mem_Ico, mem_insert]; omega,
              Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
        simpa [show p - b - 1 + 1 = p - b by omega] using hfac (p - b - 1)
      rw [hprod_eq, map_mul, map_pow, map_neg, map_one, map_natCast, sub_eq_zero]
      have hwil : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
      have hsplit : ∀ k : ℕ, k ≤ p - 1 →
          ((k.factorial : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (p - k) *
            (((p - k - 1).factorial : ℕ) : ZMod p)) = 1 := fun k hk ↦ by
        induction k with
        | zero =>
          simp only [Nat.factorial_zero, Nat.cast_one, Nat.sub_zero,
            (hp.odd_of_ne_two hp2).neg_one_pow, hwil, mul_neg, mul_one, neg_neg]
        | succ r ih =>
          have h1 : (((p - r - 1).factorial : ℕ) : ZMod p) = ((p - (r + 1) : ℕ) : ZMod p) *
              (((p - (r + 1) - 1).factorial : ℕ) : ZMod p) := by
            rw [show p - r - 1 = (p - (r + 1) - 1) + 1 by omega, Nat.factorial_succ,
              show p - (r + 1) - 1 + 1 = p - (r + 1) by omega, Nat.cast_mul]
          have h2 : (((p - (r + 1) : ℕ) : ZMod p)) = -((r + 1 : ℕ) : ZMod p) := by
            rw [Nat.cast_sub (by omega : r + 1 ≤ p), ZMod.natCast_self, zero_sub]
          have h3 : (-1 : ZMod p) ^ (p - r) = -((-1 : ZMod p) ^ (p - (r + 1))) := by
            rw [show p - r = (p - (r + 1)) + 1 by omega, pow_succ]; ring
          calc (((r + 1).factorial : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (p - (r + 1)) *
                (((p - (r + 1) - 1).factorial : ℕ) : ZMod p))
              = ((r.factorial : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (p - r) *
                  (((p - r - 1).factorial : ℕ) : ZMod p)) := by
                rw [h1, h2, h3, Nat.factorial_succ, Nat.cast_mul]; ring
            _ = 1 := ih (by omega)
      exact hsplit b (by omega)
    rw [show (1 : ℤ_[p]) - (b.factorial : ℤ_[p]) * gkPadicGamma p (gkDivPred p b) =
        -((b.factorial : ℤ_[p]) * (gkPadicGamma p (gkDivPred p b) -
          gkPadicGamma p ((p - b : ℕ) : ℤ_[p]))) -
        ((b.factorial : ℤ_[p]) * gkPadicGamma p ((p - b : ℕ) : ℤ_[p]) - 1) by ring]
    refine (ultra_sub_le _ _).trans (max_le ?_ hgamma_nat)
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hgamma_diff

end StickelbergerCongruence

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
