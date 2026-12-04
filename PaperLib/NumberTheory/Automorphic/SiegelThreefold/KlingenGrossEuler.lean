/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicInterp
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicLfunc
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicGamma

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Morita's $\Gamma_p'(0)$ and Diamond's $p$-Adic Euler Constant Formula

Textbook proofs of the second-order $p$-adic Taylor expansion of `klPadicPow`, analytic
differentiability of `klSeriesEval`, quadratic approximation of $\log_p(1 + x)$, Morita's
$p$-adic Gamma derivative $\Gamma_p'(0)$ via Boyarsky's series and log-sum limit, and Diamond's
$p$-adic Euler constant formula
$\lim_{s \to 1} (\zeta_p(s) - (1 - 1/p)/(s - 1)) = -\Gamma_p'(0)$, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ultrametric Taylor & Logarithm Tools**: second-order Mahler remainder for `klPadicPow`
   (`gkPadicPow_taylor_second`), open-disk differentiability of `klSeriesEval`
   (`gkSeriesEval_hasDeriv`), quadratic approximation $\|\log_p(1 + x) - x\|_p \le \|x\|_p^2$
   (`gkPadicLog_approx`), and logarithm of unit products (`gkPadicLog_prod_units`).
2. **$\Gamma_p'(0)$ and Diamond's $p$-Adic Euler Constant**: Boyarsky series
   $\Gamma_p'(0) = \sum_{m = 0}^\infty a_{p(m + 1)} p^m m!$ (`gkPadicGammaDerivZero`,
   `gkPadicGammaDerivZero_eq`), log-sum limit
   $\lim_{k \to \infty} p^{-k} \sum_{1 \le j < p^k,\, p \nmid j} \log_p(j) = \Gamma_p'(0)$,
   and $\lim_{s \to 1} (\zeta_p(s) - (1 - 1/p)/(s - 1)) = -\Gamma_p'(0)$
   (`gkPadicGamma_deriv_zero_and_euler`).

## References

* Y. Morita, *A $p$-adic analogue of the $\Gamma$-function*, J. Fac. Sci. Univ. Tokyo **22**
  (1975), 255--266.
* M. Boyarsky, *$p$-adic gamma functions and Dwork cohomology*, Trans. Amer. Math. Soc. **257**
  (1980), 359--369.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 5, 14.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Ultrametric Taylor, Power-Series Derivative, and Logarithm Estimates -/

section UltrametricTaylor

private lemma ultra_sub_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)


private lemma kgk_ultra_tsum_tendsto {α E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    [CompleteSpace E] {l : Filter α} (f : ℕ → α → E) (g : ℕ → E) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hb_anti : Antitone b)
    (hfb : ∀ᶠ x in l, ∀ k, ‖f k x‖ ≤ b k) (hgb : ∀ k, ‖g k‖ ≤ b k)
    (hlim : ∀ k, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun x ↦ ∑' k, f k x) l (𝓝 (∑' k, g k)) := by
  have hsg : Summable g := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hgb hb
  have hfin :
      ∀ N : ℕ, Tendsto (fun x ↦ ∑ k ∈ range N, f k x) l (𝓝 (∑ k ∈ range N, g k)) :=
    fun N ↦ by
      induction N with
      | zero => simpa using tendsto_const_nhds
      | succ m ih =>
        simpa [Finset.sum_range_succ] using ih.add (hlim m)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hb) ε hε
  have hbN : b N < ε := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg (g N)).trans (hgb N))] at h
  filter_upwards [hfb, Metric.tendsto_nhds.mp (hfin N) ε hε] with x hfx hx
  have hsfx : Summable (fun k ↦ f k x) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
      rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hfx k) hb
  rw [dist_eq_norm] at hx ⊢
  rw [← hsfx.sum_add_tsum_nat_add N, ← hsg.sum_add_tsum_nat_add N,
    show (∑ k ∈ range N, f k x + ∑' k, f (k + N) x) -
        (∑ k ∈ range N, g k + ∑' k, g (k + N)) =
      (∑ k ∈ range N, f k x - ∑ k ∈ range N, g k) +
      ((∑' k, f (k + N) x) - ∑' k, g (k + N)) by abel]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx
    ((ultra_sub_le _ _).trans_lt (max_lt ?_ ?_)))
  · exact (IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦
      (hfx (k + N)).trans (hb_anti (Nat.le_add_left N k))).trans_lt hbN
  · exact (IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦
      (hgb (k + N)).trans (hb_anti (Nat.le_add_left N k))).trans_lt hbN


private def kgkMahlerRem {p : ℕ} [Fact p.Prime] : ℕ → ℤ_[p] → ℤ_[p]
  | 0, _ => 0
  | m + 1, s => (s - ((m + 1 : ℕ) : ℤ_[p])) * kgkMahlerRem m s +
      (-1 : ℤ_[p]) ^ m * (m.factorial : ℤ_[p])

private lemma kgkMahlerRem_cont {p : ℕ} [Fact p.Prime] (m : ℕ) :
    Continuous (kgkMahlerRem (p := p) m) := by
  induction m with
  | zero => exact continuous_const
  | succ k ih => exact ((continuous_id.sub continuous_const).mul ih).add continuous_const

private lemma kgk_mahler_decomp {p : ℕ} [Fact p.Prime] (m : ℕ) (s : ℤ_[p]) :
    (((m + 1).factorial : ℕ) : ℤ_[p]) * mahler (m + 1) s =
      s * ((-1 : ℤ_[p]) ^ m * (m.factorial : ℤ_[p]) + s * kgkMahlerRem m s) := by
  have hprod : ∀ k : ℕ, (k.factorial : ℤ_[p]) * mahler k s =
      ∏ j ∈ range k, (s - (j : ℤ_[p])) := fun k ↦
    congrFun ((continuous_const.mul (mahler k).continuous).ext_on PadicInt.denseRange_natCast
      (show Continuous (fun x : ℤ_[p] ↦ ∏ j ∈ range k, (x - (j : ℤ_[p]))) by fun_prop) (by
        rintro _ ⟨n, rfl⟩
        simp only [Pi.mul_apply, mahler_natCast_eq]
        have hnat : ∀ r : ℕ, (r.factorial : ℤ_[p]) * (n.choose r : ℤ_[p]) =
            ∏ j ∈ range r, ((n : ℤ_[p]) - (j : ℤ_[p])) := fun r ↦ by
          induction r with
          | zero => simp
          | succ u ih =>
            rw [Finset.prod_range_succ, ← ih]
            by_cases hun : u ≤ n
            · have hdesc : (u + 1) * n.choose (u + 1) = (n - u) * n.choose u := by
                rcases Nat.eq_zero_or_pos n with rfl | _
                · have : u = 0 := by omega
                  subst this; simp
                · have h1 := Nat.choose_succ_right_eq n u
                  linarith
              have hcast : ((u + 1 : ℕ) : ℤ_[p]) * (n.choose (u + 1) : ℤ_[p]) =
                  ((n : ℤ_[p]) - (u : ℤ_[p])) * (n.choose u : ℤ_[p]) := by
                have := congrArg (Nat.cast (R := ℤ_[p])) hdesc
                simpa [Nat.cast_sub hun] using this
              rw [Nat.factorial_succ, Nat.cast_mul]
              linear_combination (u.factorial : ℤ_[p]) * hcast
            · have h0 : n.choose (u + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have h0' : n.choose u = 0 := Nat.choose_eq_zero_of_lt (by omega)
              rw [h0, h0']; simp
        exact hnat k)) s
  have hQ : ∀ r : ℕ, ∏ j ∈ Ico 1 (r + 1), (s - (j : ℤ_[p])) =
      (-1 : ℤ_[p]) ^ r * (r.factorial : ℤ_[p]) + s * kgkMahlerRem r s := fun r ↦ by
    induction r with
    | zero => simp [kgkMahlerRem]
    | succ u ih =>
      rw [show Ico 1 (u + 2) = insert (u + 1) (Ico 1 (u + 1)) by
          ext j; simp only [mem_Ico, mem_insert]; omega,
        Finset.prod_insert (by simp), ih, kgkMahlerRem, pow_succ, Nat.factorial_succ,
        Nat.cast_mul]; ring
  rw [hprod (m + 1), show range (m + 1) = insert 0 (Ico 1 (m + 1)) by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; omega,
    Finset.prod_insert (by simp), Nat.cast_zero, sub_zero, hQ m]

/-- **Second-Order $p$-Adic Taylor Expansion of `klPadicPow`**: for an odd prime $p$ and
$u \in 1 + p\mathbb{Z}_p$, $\|u^h - 1 - h \log_p(u)\|_p \le \|h\|_p^2 p^{-1}$ for all
$h \in \mathbb{Z}_p$, and $\lim_{h \to 0} (u^h - 1 - h \log_p(u)) / h^2$ exists. -/
theorem gkPadicPow_taylor_second {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ_[p]}
    (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹) :
    (∀ h : ℤ_[p], ‖((klPadicPow p u h - 1 : ℤ_[p]) : ℚ_[p]) -
        (h : ℚ_[p]) * klPadicLogUnit p u‖ ≤ ‖h‖ ^ 2 * (p : ℝ)⁻¹) ∧
    ∃ C₂ : ℚ_[p], Tendsto (fun h : ℤ_[p] ↦
        (((klPadicPow p u h - 1 : ℤ_[p]) : ℚ_[p]) - (h : ℚ_[p]) * klPadicLogUnit p u) /
          (h : ℚ_[p]) ^ 2) (𝓝[≠] (0 : ℤ_[p])) (𝓝 C₂) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hfac_bd : ∀ m : ℕ, ‖((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1) /
      (((m + 1).factorial : ℕ) : ℚ_[p])‖ ≤
      ((p : ℝ) ^ (-(1 - 1 / ((p - 1 : ℕ) : ℝ)))) ^ (m + 1) := fun m ↦ by
    rw [norm_div, norm_pow, PadicInt.norm_coe,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))),
      Padic.valuation_natCast, zpow_neg, zpow_natCast, div_inv_eq_mul,
      ← Real.rpow_natCast (p : ℝ) (multiplicity p (m + 1).factorial)]
    have hleg : (multiplicity p (m + 1).factorial : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp1)]
      have h1 := (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero m)).le
      rw [mul_comm] at h1; exact_mod_cast h1
    calc ‖u - 1‖ ^ (m + 1) * (p : ℝ) ^ (multiplicity p (m + 1).factorial : ℝ)
        ≤ (p : ℝ)⁻¹ ^ (m + 1) *
            (p : ℝ) ^ (((m + 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _)
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) hleg)
            (Real.rpow_nonneg hp0.le _) (by positivity)
      _ = ((p : ℝ) ^ (-(1 - 1 / ((p - 1 : ℕ) : ℝ)))) ^ (m + 1) := by
          rw [← Real.rpow_neg_one (p : ℝ),
            ← Real.rpow_natCast ((p : ℝ) ^ (-1 : ℝ)) (m + 1),
            ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0, ← Real.rpow_natCast _ (m + 1),
            ← Real.rpow_mul hp0.le]
          congr 1; ring
  have hrate_lt : (p : ℝ) ^ (-(1 - 1 / ((p - 1 : ℕ) : ℝ))) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) ?_
    have h2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      have := hp.two_le; exact_mod_cast (by omega : 2 ≤ p - 1)
    have hdiv : 1 / ((p - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2
    linarith
  let R : ℕ → ℤ_[p] → ℚ_[p] := fun m h ↦
    ((kgkMahlerRem m h : ℤ_[p]) : ℚ_[p]) / (((m + 1).factorial : ℕ) : ℚ_[p]) *
      ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1)
  have hR_bd :
      ∀ m h, ‖R m h‖ ≤ ((p : ℝ) ^ (-(1 - 1 / ((p - 1 : ℕ) : ℝ)))) ^ (m + 1) :=
    fun m h ↦ by
      dsimp only [R]
      rw [show ((kgkMahlerRem m h : ℤ_[p]) : ℚ_[p]) / (((m + 1).factorial : ℕ) : ℚ_[p]) *
            ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1) =
          ((kgkMahlerRem m h : ℤ_[p]) : ℚ_[p]) *
            (((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1) /
              (((m + 1).factorial : ℕ) : ℚ_[p])) by ring,
        norm_mul, PadicInt.norm_coe]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hfac_bd m)
  have hexact : ∀ h : ℤ_[p], ((klPadicPow p u h - 1 : ℤ_[p]) : ℚ_[p]) -
      (h : ℚ_[p]) * klPadicLogUnit p u = (h : ℚ_[p]) ^ 2 * ∑' m : ℕ, R m h := fun h ↦ by
    have hu_lt : ‖u - 1‖ < 1 :=
      hu.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    have hsp : Summable (fun k : ℕ ↦ ((mahler k h * (u - 1) ^ k : ℤ_[p]) : ℚ_[p])) :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
        rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [PadicInt.norm_coe, norm_mul, norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (PadicInt.norm_le_one _))
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hu_lt)
    have hspz : Summable (fun k : ℕ ↦ mahler k h * (u - 1) ^ k) :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
        rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (PadicInt.norm_le_one _))
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hu_lt)
    have hpow_coe : ((klPadicPow p u h - 1 : ℤ_[p]) : ℚ_[p]) =
        ∑' m : ℕ,
          ((mahler (m + 1) h : ℤ_[p]) : ℚ_[p]) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1) := by
      rw [PadicInt.coe_sub, PadicInt.coe_one, klPadicPow_eq_tsum]
      have hmap := (hspz.hasSum.map PadicInt.Coe.ringHom
        PadicInt.isOpenEmbedding_coe.continuous).tsum_eq
      dsimp only [Function.comp_apply, PadicInt.Coe.ringHom_apply] at hmap
      rw [← hmap, hsp.tsum_eq_zero_add]
      simp only [mahler_apply, Ring.choose_zero_right, pow_zero, mul_one,
        PadicInt.coe_one, add_sub_cancel_left]
      exact tsum_congr fun m ↦ by simp
    have hlog_sum : Summable (fun m : ℕ ↦
        ((-1 : ℚ_[p]) ^ m / ((m + 1 : ℕ) : ℚ_[p])) *
          ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1)) := by
      have hterm : ∀ m : ℕ, ‖((-1 : ℚ_[p]) ^ m / ((m + 1 : ℕ) : ℚ_[p])) *
          ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1)‖ ≤
          ((p : ℝ) ^ (-(1 - 1 / ((p - 1 : ℕ) : ℝ)))) ^ (m + 1) := fun m ↦ by
        rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, PadicInt.norm_coe]
        have hle_fac :
            ‖(((m + 1).factorial : ℕ) : ℚ_[p])‖ ≤ ‖((m + 1 : ℕ) : ℚ_[p])‖ := by
          rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (PadicInt.norm_le_one (m.factorial : ℤ_[p]))
        have h1 : 1 / ‖((m + 1 : ℕ) : ℚ_[p])‖ * ‖u - 1‖ ^ (m + 1) ≤
            ‖((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1) /
              (((m + 1).factorial : ℕ) : ℚ_[p])‖ := by
          rw [norm_div, norm_pow, PadicInt.norm_coe, one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
            (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hle_fac
        exact h1.trans (hfac_bd m)
      exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
        rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hterm
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _) hrate_lt).comp
            (tendsto_add_atTop_nat 1))
    rw [hpow_coe, klPadicLogUnit_eq, ← tsum_mul_left, ← tsum_mul_left]
    have hsp1 : Summable (fun m : ℕ ↦
        ((mahler (m + 1) h : ℤ_[p]) : ℚ_[p]) * ((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (m + 1)) := by
      simpa using (summable_nat_add_iff 1).mpr hsp
    rw [← hsp1.tsum_sub (hlog_sum.mul_left (h : ℚ_[p]))]
    refine tsum_congr fun m ↦ ?_
    have hd := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (kgk_mahler_decomp m h)
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_natCast, PadicInt.coe_pow,
      PadicInt.coe_neg, PadicInt.coe_one] at hd
    have hfac_ne : (((m + 1).factorial : ℕ) : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1_ne : ((m + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hm_eq : ((mahler (m + 1) h : ℤ_[p]) : ℚ_[p]) =
        (h : ℚ_[p]) * ((-1 : ℚ_[p]) ^ m / ((m + 1 : ℕ) : ℚ_[p])) +
        (h : ℚ_[p]) ^ 2 * (((kgkMahlerRem m h : ℤ_[p]) : ℚ_[p]) /
          (((m + 1).factorial : ℕ) : ℚ_[p])) := by
      have hfac_succ : (((m + 1).factorial : ℕ) : ℚ_[p]) =
          ((m + 1 : ℕ) : ℚ_[p]) * (m.factorial : ℚ_[p]) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hfac_ne, hm1_ne]
      linear_combination ((m + 1 : ℕ) : ℚ_[p]) * hd -
        ((-1 : ℚ_[p]) ^ m * (h : ℚ_[p])) * hfac_succ
    dsimp only [R]; rw [hm_eq]; ring
  refine ⟨fun h ↦ ?_, ∑' m : ℕ, R m 0, ?_⟩
  · rw [hexact h, norm_mul, norm_pow, PadicInt.norm_coe]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖h‖)
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [R, kgkMahlerRem]
    · refine (hR_bd m h).trans ?_
      have h2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
      have hp3 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have := hp.two_le; exact_mod_cast (by omega : 2 ≤ p - 1)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) ?_
      have h1 : 1 / ((p - 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp3
      nlinarith
  · have hlim : Tendsto (fun h : ℤ_[p] ↦ ∑' m : ℕ, R m h) (𝓝[≠] (0 : ℤ_[p]))
        (𝓝 (∑' m : ℕ, R m 0)) :=
      kgk_ultra_tsum_tendsto R (fun m ↦ R m 0)
        (fun m ↦ ((p : ℝ) ^ (-(1 - 1 / ((p - 1 : ℕ) : ℝ)))) ^ (m + 1))
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _) hrate_lt).comp
          (tendsto_add_atTop_nat 1))
        (fun a b hab ↦ pow_le_pow_of_le_one (Real.rpow_nonneg hp0.le _) hrate_lt.le
          (Nat.add_le_add_right hab 1))
        (Eventually.of_forall fun h m ↦ hR_bd m h) (fun m ↦ hR_bd m 0) fun m ↦ by
          have hc : Continuous (R m) :=
            ((PadicInt.isOpenEmbedding_coe.continuous.comp (kgkMahlerRem_cont m)).div_const _).mul
              continuous_const
          exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (h : ℚ_[p]) ≠ 0 := by
      intro h0; exact hh (Subtype.val_injective (by simpa using h0))
    rw [hexact h, mul_div_cancel_left₀ _ (pow_ne_zero 2 hh0)]

/-- **Analytic Differentiability of `klSeriesEval`**: every power series
$G \in \mathcal{O}_K\llbracket T \rrbracket$ is differentiable at every $z_0 \in K$ with
$\|z_0\| < 1$. -/
theorem gkSeriesEval_hasDeriv {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (G : PowerSeries (klIntSubring K)) {z₀ : K} (hz₀ : ‖z₀‖ < 1) :
    ∃ D : K, Tendsto (fun z : K ↦ (klSeriesEval G z - klSeriesEval G z₀) / (z - z₀))
      (𝓝[≠] z₀) (𝓝 D) := by
  let r : ℝ := (‖z₀‖ + 1) / 2
  have hr_pos : 0 ≤ r := by dsimp only [r]; linarith [norm_nonneg z₀]
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hz₀_lt_r : ‖z₀‖ < r := by dsimp only [r]; linarith
  let f : ℕ → K → K := fun n z ↦
    ((PowerSeries.coeff (n + 1) G : klIntSubring K) : K) *
      ∑ j ∈ range (n + 1), z ^ j * z₀ ^ (n - j)
  let g : ℕ → K := fun n ↦
    ((PowerSeries.coeff (n + 1) G : klIntSubring K) : K) *
      ∑ j ∈ range (n + 1), z₀ ^ j * z₀ ^ (n - j)
  have hsum_G : ∀ {z : K}, ‖z‖ < 1 →
      Summable (fun k : ℕ ↦ ((PowerSeries.coeff k G : klIntSubring K) : K) * z ^ k) :=
    fun {z} hz ↦ NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
      rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k)
          (mem_klIntSubring.mp (PowerSeries.coeff k G).2))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz)
  have hbd :
      ∀ {z : K}, ‖z‖ ≤ r → ∀ n : ℕ, ‖f n z‖ ≤ r ^ n := fun {z} hzr n ↦ by
    dsimp only [f]; rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (mem_klIntSubring.mp (PowerSeries.coeff (n + 1) G).2)).trans ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr_pos n)
      fun j hj ↦ ?_
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖z‖ ^ j * ‖z₀‖ ^ (n - j) ≤ r ^ j * r ^ (n - j) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzr j)
            (pow_le_pow_left₀ (norm_nonneg _) hz₀_lt_r.le (n - j))
            (pow_nonneg (norm_nonneg _) _) (pow_nonneg hr_pos _)
      _ = r ^ n := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  have hlim :
      Tendsto (fun z : K ↦ ∑' n : ℕ, f n z) (𝓝[≠] z₀) (𝓝 (∑' n : ℕ, g n)) :=
    kgk_ultra_tsum_tendsto f g (fun n ↦ r ^ n)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos hr_lt)
      (fun a b hab ↦ pow_le_pow_of_le_one hr_pos hr_lt.le hab)
      (by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
          hz₀_lt_r)] with z hz n
        exact hbd (show ‖z‖ < r from hz).le n)
      (fun n ↦ hbd hz₀_lt_r.le n) fun n ↦ by
        have hc : Continuous (f n) := by dsimp only [f]; fun_prop
        exact (hc.tendsto z₀).mono_left nhdsWithin_le_nhds
  refine ⟨∑' n : ℕ, g n, hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hz₀_lt_r)]
    with z hz_ne hz_r
  have hzr : ‖z‖ < 1 := (show ‖z‖ < r from hz_r).trans hr_lt
  have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
  rw [klSeriesEval_eq, klSeriesEval_eq, ← (hsum_G hzr).tsum_sub (hsum_G hz₀),
    ((hsum_G hzr).sub (hsum_G hz₀)).tsum_eq_zero_add, pow_zero, pow_zero, sub_self, zero_add,
    ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  have hgeom : z ^ (n + 1) - z₀ ^ (n + 1) =
      (z - z₀) * ∑ j ∈ range (n + 1), z ^ j * z₀ ^ (n - j) := by
    rw [mul_comm]; exact (geom_sum₂_mul z z₀ (n + 1)).symm
  dsimp only [f]; rw [← mul_sub, hgeom, mul_left_comm, mul_div_cancel_left₀ _ hsub_ne]

/-- **Quadratic Approximation of $\log_p(1 + x)$**: for an odd prime $p$ and
$x \in p\mathbb{Z}_p$, $\|\log_p(1 + x) - x\|_p \le \|x\|_p^2$. -/
theorem gkPadicLog_approx {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ℤ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ)⁻¹) :
    ‖klPadicLogUnit p (1 + x) - (x : ℚ_[p])‖ ≤ ‖x‖ ^ 2 := by
  have hp : p.Prime := Fact.out
  have hsum : Summable (fun k : ℕ ↦
      ((-1 : ℚ_[p]) ^ k / ((k + 1 : ℕ) : ℚ_[p])) * ((x : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
    have hbd : ∀ k : ℕ, ‖((-1 : ℚ_[p]) ^ k / ((k + 1 : ℕ) : ℚ_[p])) *
        ((x : ℤ_[p]) : ℚ_[p]) ^ (k + 1)‖ ≤
        (p : ℝ)⁻¹ * (2 / 3 : ℝ) ^ k := fun k ↦ by
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, PadicInt.norm_coe]
      have hdiv : 1 / ‖((k + 1 : ℕ) : ℚ_[p])‖ ≤ (k + 1 : ℝ) := by
        rw [one_div, inv_le_comm₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
          (by positivity),
          Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
          Padic.valuation_natCast, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos (by exact_mod_cast hp.pos) _)
          (by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos k) (pow_multiplicity_dvd p (k + 1)))
      have h2k : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
        have h : ∀ j : ℕ, j + 1 ≤ 2 ^ j := fun j ↦ by
          induction j with | zero => simp | succ m ih => rw [pow_succ']; omega
        exact_mod_cast h k
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
      calc (1 / ‖((k + 1 : ℕ) : ℚ_[p])‖) * ‖x‖ ^ (k + 1)
          ≤ (2 : ℝ) ^ k * (p : ℝ)⁻¹ ^ (k + 1) := by gcongr; exact hdiv.trans h2k
        _ = (p : ℝ)⁻¹ * ((2 : ℝ) * (p : ℝ)⁻¹) ^ k := by rw [pow_succ', mul_pow]; ring
        _ ≤ (p : ℝ)⁻¹ * ((2 : ℝ) * (3 : ℝ)⁻¹) ^ k := by gcongr
        _ = (p : ℝ)⁻¹ * (2 / 3 : ℝ) ^ k := by ring
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by
      simpa using (tendsto_const_nhds (x := (p : ℝ)⁻¹)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)))
  have htail : klPadicLogUnit p (1 + x) - (x : ℚ_[p]) =
      ∑' k : ℕ,
        ((-1 : ℚ_[p]) ^ (k + 1) / ((k + 2 : ℕ) : ℚ_[p])) * (x : ℚ_[p]) ^ (k + 2) := by
    rw [klPadicLogUnit_eq, show (1 + x) - 1 = x by ring, hsum.tsum_eq_zero_add]
    simp only [pow_zero, Nat.zero_add, Nat.cast_one, div_one, pow_one, one_mul, add_sub_cancel_left]
  rw [htail]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦ ?_
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, PadicInt.norm_coe,
    one_div, pow_add,
    show (‖((k + 2 : ℕ) : ℚ_[p])‖)⁻¹ * (‖x‖ ^ k * ‖x‖ ^ 2) =
      ‖x‖ ^ 2 * (‖x‖ ^ k * (‖((k + 2 : ℕ) : ℚ_[p])‖)⁻¹) by ring]
  refine mul_le_of_le_one_right (sq_nonneg ‖x‖) ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, one_mul, inv_le_one₀ (norm_pos_iff.mpr (by norm_num))]
    have h2 : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := by
      rw [← PadicInt.coe_natCast, PadicInt.norm_coe]
      exact PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr fun hd ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
    simpa using h2.ge
  · rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by omega : k + 2 ≠ 0)),
      Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv]
    have hv : multiplicity p (k + 2) ≤ k := by
      by_contra hgt; push Not at hgt
      have hpow : p ^ (k + 1) ≤ k + 2 :=
        (Nat.pow_le_pow_right hp.pos (by omega : k + 1 ≤ multiplicity p (k + 2))).trans
          (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p (k + 2)))
      have h3 : ∀ j : ℕ, 1 ≤ j → j + 2 < 3 ^ (j + 1) := fun j hj ↦ by
        induction j with
        | zero => omega
        | succ r ih =>
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · norm_num
          · have := ih hr; rw [pow_succ]; omega
      have h3p : 3 ^ (k + 1) ≤ p ^ (k + 1) :=
        Nat.pow_le_pow_left (by have := hp.two_le; omega) (k + 1)
      have := h3 k hk; omega
    calc ‖x‖ ^ k * (p : ℝ) ^ multiplicity p (k + 2)
        ≤ (p : ℝ)⁻¹ ^ k * (p : ℝ) ^ k :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k)
            (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hv)
            (by positivity) (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero), one_pow]

/-- For an odd prime $p$, $\log_p(-1) = 0$ and $\log_p$ converts finite products of $p$-adic units
into sums. -/
theorem gkPadicLog_prod_units {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    klPadicLog p hp2 (-1 : ℤ_[p]) = 0 ∧
    ∀ s : Finset ℕ, (∀ j ∈ s, ‖(j : ℤ_[p])‖ = 1) →
      klPadicLog p hp2 (∏ j ∈ s, (j : ℤ_[p])) =
        ∑ j ∈ s, klPadicLog p hp2 (j : ℤ_[p]) := by
  have h1d : klDiamond p hp2 1 = 1 :=
    (klDiamond_props hp2).2.2.2.1 (by simp : ‖(1 : ℤ_[p]) - 1‖ < 1)
  have hneg1 : klPadicLog p hp2 (-1 : ℤ_[p]) = 0 := by
    have h1 : ‖(-1 : ℤ_[p])‖ = 1 := by simp
    have h2 := (klPadicLog_mul_and_continuous hp2).1 h1 h1
    rw [neg_one_mul, neg_neg, klPadicLog_eq, ite_eq_left (by simp),
      h1d, klPadicLogUnit_one] at h2
    exact (mul_eq_zero.mp (by linear_combination -h2 : (2 : ℚ_[p]) * _ = 0)).resolve_left
      (by norm_num)
  refine ⟨hneg1, fun s ↦ ?_⟩
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp [klPadicLog_eq, h1d, klPadicLogUnit_one]
  | insert a s has ih =>
    intro h1
    have ha1 : ‖(a : ℤ_[p])‖ = 1 := h1 a (mem_insert_self a s)
    have hs1 : ‖∏ j ∈ s, (j : ℤ_[p])‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun j hj ↦ h1 j (mem_insert_of_mem hj)
    rw [Finset.prod_insert has, Finset.sum_insert has,
      (klPadicLog_mul_and_continuous hp2).1 ha1 hs1, ih fun j hj ↦ h1 j (mem_insert_of_mem hj)]

/-- Cardinality of coprime residues modulo $p^k$:
$\#\{0 \le j < p^k : p \nmid j\} = (p - 1) p^{k - 1}$ for $k \ge 1$. -/
theorem gkCard_coprime_prime_pow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    ((range (p ^ k)).filter (fun j ↦ ¬p ∣ j)).card = (p - 1) * p ^ (k - 1) := by
  have hp : p.Prime := Fact.out
  have h1 := Finset.card_filter_add_card_filter_not (s := range (p ^ k)) (fun j ↦ p ∣ j)
  have h2 : ((range (p ^ k)).filter (fun j ↦ p ∣ j)).card = p ^ (k - 1) := by
    rw [← Finset.card_range (p ^ (k - 1))]
    refine Finset.card_bij (fun j _ ↦ j / p)
      (fun j hj ↦ by
        simp only [mem_filter, mem_range] at hj ⊢
        rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ, Nat.sub_add_cancel hk]; exact hj.1)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        simp only [mem_filter] at hj₁ hj₂
        rw [← Nat.mul_div_cancel' hj₁.2, ← Nat.mul_div_cancel' hj₂.2, h])
      (fun t ht ↦ ⟨p * t, mem_filter.mpr ⟨mem_range.mpr (by
        calc p * t < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) hp.pos
          _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]),
        dvd_mul_right p t⟩, Nat.mul_div_cancel_left t hp.pos⟩)
  rw [Finset.card_range, h2] at h1
  have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [Nat.sub_mul, one_mul]; omega

end UltrametricTaylor

/-! ### 2. Morita's $\Gamma_p'(0)$ and Diamond's $p$-Adic Euler Constant -/

section PadicGammaDerivAndEuler

/-- **Boyarsky Series Formula for $\Gamma_p'(0)$**:
$$\Gamma_p'(0) = \sum_{m = 0}^\infty a_{p(m + 1)} \, p^m \, m! \in \mathbb{Q}_p.$$ -/
def gkPadicGammaDerivZero (p : ℕ) [Fact p.Prime] : ℚ_[p] :=
  ∑' m : ℕ,
    (gkDworkCoeff p (p * (m + 1)) : ℚ_[p]) * (p : ℚ_[p]) ^ m * (m.factorial : ℚ_[p])

/-- Unfolding formula for `gkPadicGammaDerivZero`. -/
theorem gkPadicGammaDerivZero_eq (p : ℕ) [Fact p.Prime] :
    gkPadicGammaDerivZero p =
      ∑' m : ℕ,
        (gkDworkCoeff p (p * (m + 1)) : ℚ_[p]) * (p : ℚ_[p]) ^ m * (m.factorial : ℚ_[p]) := by
  unfold gkPadicGammaDerivZero; rfl

private lemma kgk_zeta_euler_exists {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ E : ℚ_[p], Tendsto (fun s : ℤ_[p] ↦
      klPadicZeta p hp2 s - (1 - (p : ℚ_[p])⁻¹) / ((s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 E) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hu : ‖klTopoGen p - 1‖ ≤ (p : ℝ)⁻¹ := by rw [klTopoGen_sub_one, PadicInt.norm_p]
  have hu_lt : ‖klTopoGen p - 1‖ < 1 :=
    hu.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  let h1i :
      ∀ x : ZMod (1 * p), ‖(1 : DirichletCharacter ℚ_[p] (1 * p)) x‖ ≤ 1 := fun x ↦ by
    by_cases h : IsUnit x
    · simp [MulChar.one_apply h]
    · simp [MulChar.map_nonunit _ h]
  have hnebot : (𝓝[≠] (1 : ℤ_[p])).NeBot := by
    have ht : Tendsto (fun k : ℕ ↦ (1 : ℤ_[p]) + (p : ℤ_[p]) ^ k) atTop
        (𝓝[≠] (1 : ℤ_[p])) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ add_ne_left.mpr
          (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)))
      have h0 : Tendsto (fun k : ℕ ↦ (p : ℤ_[p]) ^ k) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [norm_pow, PadicInt.norm_p] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
      simpa using tendsto_const_nhds.add h0
    exact ht.neBot
  have hcd : Nat.Coprime (1 + 1 * p) 1 := Nat.coprime_one_right _
  have hcp : Nat.Coprime (1 + 1 * p) p := by simp [Nat.coprime_comm]
  let G := klIwasawaRegSeries p hp2 (d := 1) (1 : DirichletCharacter ℚ_[p] (1 * p)) h1i hcd hcp
  let L : ℚ_[p] := klPadicLogUnit p (klTopoGen p)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hn := (klPadicLogUnit_props hp2).1 hu
    rw [show klPadicLogUnit p (klTopoGen p) = L from rfl, h0, norm_zero, klTopoGen_sub_one,
      PadicInt.norm_p] at hn
    exact (inv_ne_zero (by exact_mod_cast hp.ne_zero)) hn.symm
  have hc_eq : klDiamond p hp2 ((1 + 1 * p : ℕ) : ℤ_[p]) = klTopoGen p := by
    have h1p : ((1 + 1 * p : ℕ) : ℤ_[p]) = klTopoGen p := by
      rw [← sub_eq_zero,
        show ((1 + 1 * p : ℕ) : ℤ_[p]) - klTopoGen p =
          (p : ℤ_[p]) - (klTopoGen p - 1) by push_cast; ring,
        klTopoGen_sub_one, sub_self]
    rw [h1p]; exact (klDiamond_props hp2).2.2.2.1 hu_lt
  have hsm_eval : ∀ s : ℤ_[p],
      klSeriesEval (klSmoothingSeries p hp2 (d := 1) _ h1i (1 + 1 * p))
        ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) =
      1 - (klPadicPow p (klTopoGen p) (1 - s) : ℚ_[p]) := fun s ↦ by
    have h1 := (klIwasawaSeries_eval_and_unit hp2
      (1 : DirichletCharacter ℚ_[p] (1 * p)) h1i hcd hcp).2.1 s
    have hu_c : IsUnit ((1 + 1 * p : ℕ) : ZMod (1 * p)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_mul_iff_right.mpr ⟨hcd, hcp⟩)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1, hc_eq, MulChar.one_apply hu_c, one_mul]
  have hsub_neg :
      Tendsto (fun s : ℤ_[p] ↦ 1 - s) (𝓝[≠] (1 : ℤ_[p])) (𝓝[≠] (0 : ℤ_[p])) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by
        have hc : Continuous (fun s : ℤ_[p] ↦ 1 - s) := continuous_const.sub continuous_id
        simpa using hc.tendsto (1 : ℤ_[p]) :
          Tendsto (fun s : ℤ_[p] ↦ 1 - s) (𝓝 1) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_ne_zero.mpr (Ne.symm hs))
  have hG_at1 : klSeriesEval G (p : ℚ_[p]) = (1 - (p : ℚ_[p])⁻¹) * L := by
    have hres := klPadicZeta_residue_one hp2
    have hG_lim : Tendsto (fun s : ℤ_[p] ↦
        klSeriesEval G ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]))
        (𝓝[≠] (1 : ℤ_[p])) (𝓝 (klSeriesEval G (p : ℚ_[p]))) := by
      have hc : Continuous (fun s : ℤ_[p] ↦
          klSeriesEval G ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])) :=
        (klSeriesEval_props G G).2.2.2.comp_continuous
          (PadicInt.isOpenEmbedding_coe.continuous.comp
            ((klPadicPow_props hp2 hu).1.sub continuous_const)) fun s ↦ by
              change ‖((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])‖ < 1
              rw [PadicInt.norm_coe]
              have := (klPadicPow_props hp2 hu).2.2.2 s 0
              rw [show klPadicPow p (klTopoGen p) 0 = 1 from by
                simpa using (klPadicPow_props hp2 hu).2.1 0, sub_zero] at this
              exact (this.trans (mul_le_of_le_one_right (inv_nonneg.mpr hp0.le)
                (PadicInt.norm_le_one s))).trans_lt
                (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
      have h1 : ((klPadicPow p (klTopoGen p) 1 - 1 : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) := by
        rw [show klPadicPow p (klTopoGen p) 1 = klTopoGen p from by
          simpa using (klPadicPow_props hp2 hu).2.1 1, klTopoGen_sub_one, PadicInt.coe_natCast]
      exact h1 ▸ (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hB_lim : Tendsto (fun s : ℤ_[p] ↦
        klSeriesEval (klSmoothingSeries p hp2 (d := 1) _ h1i (1 + 1 * p))
          ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) /
            ((s - 1 : ℤ_[p]) : ℚ_[p]))
        (𝓝[≠] (1 : ℤ_[p])) (𝓝 L) := by
      refine (((klPadicLogUnit_props hp2).2.1 hu).comp hsub_neg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [hsm_eval s]
      simp only [Function.comp_apply, PadicInt.coe_sub, PadicInt.coe_one]
      rw [show (1 : ℚ_[p]) - (klPadicPow p (klTopoGen p) (1 - s) : ℚ_[p]) =
          -((klPadicPow p (klTopoGen p) (1 - s) : ℚ_[p]) - 1) by ring,
        show (s : ℚ_[p]) - 1 = -(1 - (s : ℚ_[p])) by ring, neg_div_neg_eq]
    have hmul := hres.mul hB_lim
    have heq_f : ∀ᶠ s : ℤ_[p] in 𝓝[≠] (1 : ℤ_[p]),
        (((s - 1 : ℤ_[p]) : ℚ_[p]) * klPadicZeta p hp2 s) *
          (klSeriesEval (klSmoothingSeries p hp2 (d := 1) _ h1i (1 + 1 * p))
            ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) /
              ((s - 1 : ℤ_[p]) : ℚ_[p])) =
        klSeriesEval G ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_ne : ((s - 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h0 ↦
        hs (sub_eq_zero.mp (Subtype.val_injective (by simpa using h0)))
      have hden_ne : klSeriesEval (klSmoothingSeries p hp2 (d := 1) _ h1i (1 + 1 * p))
          ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        intro h0
        rw [hsm_eval s, sub_eq_zero] at h0
        have hpow1 : klPadicPow p (klTopoGen p) (1 - s) = 1 :=
          Subtype.val_injective (by simpa using h0.symm)
        have hlog := congrArg (klPadicLogUnit p) hpow1
        rw [(klPadicLogUnit_props hp2).2.2.2.2 hu, klPadicLogUnit_one] at hlog
        have h1s : (1 : ℤ_[p]) - s = 0 :=
          Subtype.val_injective (by simpa using (mul_eq_zero.mp hlog).resolve_right hL_ne)
        exact hs (sub_eq_zero.mp h1s).symm
      rw [klPadicZeta_eq, klPadicL_eq]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      change (((s - 1 : ℤ_[p]) : ℚ_[p]) * (klSeriesEval G _ / _)) * (_ / _) = _
      field_simp [hs_ne, hden_ne]
    exact tendsto_nhds_unique' hnebot hG_lim (hmul.congr' heq_f)
  obtain ⟨D, hD⟩ := gkSeriesEval_hasDeriv G (z₀ := (p : ℚ_[p]))
    (by rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  obtain ⟨C₂, hC₂⟩ := (gkPadicPow_taylor_second hp2 hu).2
  have hT_deriv : Tendsto (fun s : ℤ_[p] ↦
      (((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) - (p : ℚ_[p])) /
        ((s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 ((klTopoGen p : ℚ_[p]) * L)) := by
    have hsub :
        Tendsto (fun s : ℤ_[p] ↦ s - 1) (𝓝[≠] (1 : ℤ_[p])) (𝓝[≠] (0 : ℤ_[p])) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by
          have hc : Continuous (fun s : ℤ_[p] ↦ s - 1) := continuous_id.sub continuous_const
          simpa using hc.tendsto (1 : ℤ_[p]) :
            Tendsto (fun s : ℤ_[p] ↦ s - 1) (𝓝 1) (𝓝 0)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_ne_zero.mpr hs)
    refine (tendsto_const_nhds.mul (((klPadicLogUnit_props hp2).2.1 hu).comp hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [Function.comp_apply]
    have hs1 : klPadicPow p (klTopoGen p) s =
        klTopoGen p * klPadicPow p (klTopoGen p) (s - 1) := by
      have := (klPadicPow_props hp2 hu).2.2.1 1 (s - 1)
      rw [show (1 : ℤ_[p]) + (s - 1) = s by ring,
        show klPadicPow p (klTopoGen p) 1 = klTopoGen p from by
          simpa using (klPadicPow_props hp2 hu).2.1 1] at this
      exact this
    have hp_eq : (p : ℚ_[p]) = (klTopoGen p : ℚ_[p]) - 1 := by
      rw [← PadicInt.coe_one, ← PadicInt.coe_sub, klTopoGen_sub_one, PadicInt.coe_natCast]
    rw [hs1]
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_one, hp_eq]; ring
  have hG_deriv : Tendsto (fun s : ℤ_[p] ↦
      (klSeriesEval G ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) -
        klSeriesEval G (p : ℚ_[p])) / ((s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 (D * ((klTopoGen p : ℚ_[p]) * L))) := by
    have hT_to : Tendsto (fun s : ℤ_[p] ↦
        ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]))
        (𝓝[≠] (1 : ℤ_[p])) (𝓝[≠] (p : ℚ_[p])) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 :
            ((klPadicPow p (klTopoGen p) 1 - 1 : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) := by
          rw [show klPadicPow p (klTopoGen p) 1 = klTopoGen p from by
            simpa using (klPadicPow_props hp2 hu).2.1 1, klTopoGen_sub_one,
            PadicInt.coe_natCast]
        exact h1 ▸ ((PadicInt.isOpenEmbedding_coe.continuous.comp
          ((klPadicPow_props hp2 hu).1.sub continuous_const)).tendsto 1).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro heq
        have h1 : klPadicPow p (klTopoGen p) s = klTopoGen p := by
          apply Subtype.val_injective
          have hsub_eq :
              (klPadicPow p (klTopoGen p) s : ℚ_[p]) - 1 = (klTopoGen p : ℚ_[p]) - 1 := by
            rw [← PadicInt.coe_one, ← PadicInt.coe_sub, heq, ← PadicInt.coe_natCast,
              ← klTopoGen_sub_one, PadicInt.coe_sub, PadicInt.coe_one]
          linear_combination hsub_eq
        have hlog := congrArg (klPadicLogUnit p) h1
        rw [(klPadicLogUnit_props hp2).2.2.2.2 hu] at hlog
        have h2 : ((s : ℚ_[p]) - 1) * L = 0 := by linear_combination hlog
        exact hs (sub_eq_zero.mp (Subtype.val_injective (by
          simpa using (mul_eq_zero.mp h2).resolve_right hL_ne)))
    refine ((hD.comp hT_to).mul hT_deriv).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hT_to self_mem_nhdsWithin] with s _ hTp
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (sub_ne_zero.mpr hTp)]
  have hB2 : Tendsto (fun s : ℤ_[p] ↦
      ((1 - (klPadicPow p (klTopoGen p) (1 - s) : ℚ_[p])) -
        ((s - 1 : ℤ_[p]) : ℚ_[p]) * L) / ((s - 1 : ℤ_[p]) : ℚ_[p]) ^ 2)
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 (-C₂)) := by
    refine (hC₂.comp hsub_neg).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [Function.comp_apply, PadicInt.coe_sub, PadicInt.coe_one]
    rw [show ((1 : ℚ_[p]) - (s : ℚ_[p])) ^ 2 = ((s : ℚ_[p]) - 1) ^ 2 by ring]; ring
  have hB1 : Tendsto (fun s : ℤ_[p] ↦
      (1 - (klPadicPow p (klTopoGen p) (1 - s) : ℚ_[p])) / ((s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 L) := by
    refine (((klPadicLogUnit_props hp2).2.1 hu).comp hsub_neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [Function.comp_apply, PadicInt.coe_sub, PadicInt.coe_one]
    rw [show (1 : ℚ_[p]) - (s : ℚ_[p]) = -((s : ℚ_[p]) - 1) by ring, div_neg]; ring
  refine ⟨(L * (D * ((klTopoGen p : ℚ_[p]) * L)) -
      ((1 - (p : ℚ_[p])⁻¹) * L) * (-C₂)) / (L * L), ?_⟩
  have hquot_lim := (((tendsto_const_nhds (x := L)).mul hG_deriv).sub
    ((tendsto_const_nhds (x := (1 - (p : ℚ_[p])⁻¹) * L)).mul hB2)).div
    ((tendsto_const_nhds (x := L)).mul hB1) (mul_ne_zero hL_ne hL_ne)
  refine hquot_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_ne : ((s - 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h0 ↦
    hs (sub_eq_zero.mp (Subtype.val_injective (by simpa using h0)))
  have hB_ne : (1 - (klPadicPow p (klTopoGen p) (1 - s) : ℚ_[p])) ≠ 0 := fun h0 ↦ by
    have hpow1 : klPadicPow p (klTopoGen p) (1 - s) = 1 :=
      Subtype.val_injective (by simpa using (sub_eq_zero.mp h0).symm)
    have hlog := congrArg (klPadicLogUnit p) hpow1
    rw [(klPadicLogUnit_props hp2).2.2.2.2 hu, klPadicLogUnit_one] at hlog
    have h1s : (1 : ℤ_[p]) - s = 0 :=
      Subtype.val_injective (by simpa using (mul_eq_zero.mp hlog).resolve_right hL_ne)
    exact hs (sub_eq_zero.mp h1s).symm
  simp only [Pi.div_apply]
  rw [klPadicZeta_eq, klPadicL_eq]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  change _ = klSeriesEval G _ / _ - _
  rw [hsm_eval s, hG_at1]
  field_simp [hs_ne, hL_ne, hB_ne]; ring

/-- **Derivative $\Gamma_p'(0)$, Log-Sum Limit, and Diamond's $p$-Adic Euler Constant**:
for every odd prime $p$:
1. $\lim_{x \to 0} (\Gamma_p(x) - 1) / x = \Gamma_p'(0)$;
2. $\lim_{k \to \infty} p^{-k} \sum_{1 \le j < p^k,\, p \nmid j} \log_p(j) = \Gamma_p'(0)$;
3. $\lim_{s \to 1} \bigl(\zeta_p(s) - (1 - 1/p)/(s - 1)\bigr) = -\Gamma_p'(0)$. -/
theorem gkPadicGamma_deriv_zero_and_euler {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Tendsto (fun x : ℤ_[p] ↦ ((gkPadicGamma p x - 1 : ℤ_[p]) : ℚ_[p]) / (x : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p])) (𝓝 (gkPadicGammaDerivZero p)) ∧
    Tendsto (fun k : ℕ ↦ (p : ℚ_[p])⁻¹ ^ k *
        ∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), klPadicLog p hp2 (j : ℤ_[p]))
      atTop (𝓝 (gkPadicGammaDerivZero p)) ∧
    Tendsto (fun s : ℤ_[p] ↦
        klPadicZeta p hp2 s - (1 - (p : ℚ_[p])⁻¹) / ((s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 (-gkPadicGammaDerivZero p)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  -- Part 1: `(Γ_p(x) - 1)/x → gkPadicGammaDerivZero p` via `gkBoyarsky_identity` at `r = 0`.
  have hderiv :
      Tendsto (fun x : ℤ_[p] ↦ ((gkPadicGamma p x - 1 : ℤ_[p]) : ℚ_[p]) / (x : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p])) (𝓝 (gkPadicGammaDerivZero p)) := by
    set α : ℝ := ((2 * p - 1 : ℕ) : ℝ) / ((p ^ 2 * (p - 1) : ℕ) : ℝ)
    have hβ_pos : 0 < 1 - α * (p : ℝ) := by
      have h1 : α * (p : ℝ) = ((2 * p - 1 : ℕ) : ℝ) / ((p * (p - 1) : ℕ) : ℝ) := by
        simp only [α, sq, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hp1.ne']
      rw [h1, sub_pos, div_lt_one (by exact_mod_cast Nat.mul_pos hp.pos hp1)]
      exact_mod_cast (show 2 * p - 1 < p * (p - 1) by
        have := Nat.mul_le_mul_right (p - 1) hp3; omega)
    have hr_lt : (p : ℝ) ^ (-(1 - α * (p : ℝ))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hβ_pos)
    have hrf_cont : ∀ m : ℕ,
        Continuous (fun y : ℤ_[p] ↦ gkRisingFac ((y : ℚ_[p]) + 1) m) := fun m ↦ by
      induction m with
      | zero => simp only [gkRisingFac_zero]; exact continuous_const
      | succ r ih =>
        simp only [gkRisingFac_succ]
        exact ih.mul ((PadicInt.isOpenEmbedding_coe.continuous.add continuous_const).add
          continuous_const)
    have hrf_one :
        ∀ m : ℕ, gkRisingFac (1 : ℚ_[p]) m = (m.factorial : ℚ_[p]) := fun m ↦ by
      induction m with
      | zero => simp
      | succ r ih =>
        rw [gkRisingFac_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring
    have hrf_le :
        ∀ (m : ℕ) (y : ℤ_[p]), ‖gkRisingFac ((y : ℚ_[p]) + 1) m‖ ≤ 1 := fun m y ↦ by
      induction m with
      | zero => simp
      | succ r ih =>
        rw [gkRisingFac_succ, norm_mul]
        have hy : ‖(y : ℚ_[p]) + 1 + (r : ℚ_[p])‖ ≤ 1 := by
          rw [show (y : ℚ_[p]) + 1 + (r : ℚ_[p]) =
              ((y + 1 + (r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) by simp,
            PadicInt.norm_coe]; exact PadicInt.norm_le_one _
        exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans ih
    let F : ℕ → ℤ_[p] → ℚ_[p] := fun m y ↦
      (gkDworkCoeff p (p * (m + 1)) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
        gkRisingFac ((y : ℚ_[p]) + 1) m
    have hF_bd : ∀ m (y : ℤ_[p]), ‖F m y‖ ≤
        (p : ℝ) ^ (α * (p : ℝ)) * ((p : ℝ) ^ (-(1 - α * (p : ℝ)))) ^ m := fun m y ↦ by
      dsimp only [F]; rw [norm_mul, norm_mul, norm_pow, Padic.norm_p]
      refine (mul_le_of_le_one_right (by positivity) (hrf_le m y)).trans ?_
      refine (mul_le_mul_of_nonneg_right (gkDworkCoeff_norm_le hp2 (p * (m + 1)))
        (by positivity)).trans_eq ?_
      rw [← Real.rpow_neg_one (p : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ (-1 : ℝ)) m,
        ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0, ← Real.rpow_natCast _ m,
        ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      congr 1
      dsimp only [α]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
    have hlim_y : Tendsto (fun y : ℤ_[p] ↦ ∑' m : ℕ, F m y) (𝓝 (0 : ℤ_[p]))
        (𝓝 (gkPadicGammaDerivZero p)) := by
      have hG_eq : (fun m : ℕ ↦ F m 0) = fun m : ℕ ↦
          (gkDworkCoeff p (p * (m + 1)) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
            (m.factorial : ℚ_[p]) := by
        ext m; simp [F, hrf_one]
      have ht_bd : Tendsto
          (fun m : ℕ ↦ (p : ℝ) ^ (α * (p : ℝ)) * ((p : ℝ) ^ (-(1 - α * (p : ℝ)))) ^ m)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (p : ℝ) ^ (α * (p : ℝ)))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _) hr_lt)
      rw [gkPadicGammaDerivZero_eq, ← hG_eq]
      exact kgk_ultra_tsum_tendsto F (fun m ↦ F m 0)
        (fun m ↦ (p : ℝ) ^ (α * (p : ℝ)) * ((p : ℝ) ^ (-(1 - α * (p : ℝ)))) ^ m)
        ht_bd
        (fun a b hab ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (Real.rpow_nonneg hp0.le _) hr_lt.le hab)
          (Real.rpow_nonneg hp0.le _))
        (Eventually.of_forall fun y m ↦ hF_bd m y) (fun m ↦ hF_bd m 0) fun m ↦
          (continuous_const.mul (hrf_cont m)).tendsto 0
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhds_nhds.mp hlim_y ε hε
    have hopen : {x : ℤ_[p] | ‖x‖ < min ((p : ℝ)⁻¹ * δ) 1} ∈ 𝓝 (0 : ℤ_[p]) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by
        simp [lt_min_iff, mul_pos (inv_pos.mpr hp0) hδ])
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with x hx_ne hx_lt
    have hx_bd : ‖x‖ < min ((p : ℝ)⁻¹ * δ) 1 := hx_lt
    obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (hx_bd.trans_le (min_le_right _ _))
    have hy_lt : ‖y‖ < δ := by
      have h1 : ‖(p : ℤ_[p]) * y‖ < (p : ℝ)⁻¹ * δ := hx_bd.trans_le (min_le_left _ _)
      rw [norm_mul, PadicInt.norm_p] at h1
      exact lt_of_mul_lt_mul_left h1 (inv_nonneg.mpr hp0.le)
    have hpy_ne : ((p : ℤ_[p]) * y : ℚ_[p]) ≠ 0 := fun h0 ↦
      hx_ne (Subtype.val_injective (by simpa using h0))
    have hB := (gkBoyarsky_identity hp2).2 0 hp.pos y
    have hBsum := (gkBoyarsky_identity hp2).1 0 y
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hB hBsum
    rw [hBsum.tsum_eq_zero_add] at hB
    simp only [mul_zero, gkDworkCoeff_zero, Rat.cast_one, pow_zero, gkRisingFac_zero, mul_one] at hB
    have hquot : ((gkPadicGamma p ((p : ℤ_[p]) * y) - 1 : ℤ_[p]) : ℚ_[p]) /
        (((p : ℤ_[p]) * y : ℤ_[p]) : ℚ_[p]) = ∑' m : ℕ, F m y := by
      rw [PadicInt.coe_sub, PadicInt.coe_one, ← hB, add_sub_cancel_left]
      have hfact : (fun m : ℕ ↦
          (gkDworkCoeff p (p * (m + 1)) : ℚ_[p]) * (p : ℚ_[p]) ^ (m + 1) *
            gkRisingFac (y : ℚ_[p]) (m + 1)) =
          fun m ↦ (((p : ℤ_[p]) * y : ℤ_[p]) : ℚ_[p]) * F m y := by
        ext m; dsimp only [F]; rw [pow_succ, gkRisingFac_shift, PadicInt.coe_mul,
          PadicInt.coe_natCast]; ring
      rw [hfact, tsum_mul_left, mul_div_cancel_left₀ _ (by simpa using hpy_ne)]
    rw [hquot]; exact hδ_lim (by simpa [dist_eq_norm] using hy_lt)
  -- Part 2: Log-sum limit along `x_k = p^k`.
  have hlog_deriv :
      Tendsto (fun x : ℤ_[p] ↦ klPadicLog p hp2 (gkPadicGamma p x) / (x : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p])) (𝓝 (gkPadicGammaDerivZero p)) := by
    have hdiff0 : Tendsto (fun x : ℤ_[p] ↦
        (klPadicLog p hp2 (gkPadicGamma p x) - ((gkPadicGamma p x - 1 : ℤ_[p]) : ℚ_[p])) /
          (x : ℚ_[p])) (𝓝[≠] (0 : ℤ_[p])) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
      have hopen : {x : ℤ_[p] | ‖x‖ < min (p : ℝ)⁻¹ ε} ∈ 𝓝 (0 : ℤ_[p]) :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds
          (by simp [lt_min_iff, inv_pos.mpr hp0, hε])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with x hx_ne hx_lt
      have hx_bd : ‖x‖ < min (p : ℝ)⁻¹ ε := hx_lt
      have hx_p : ‖gkPadicGamma p x - 1‖ ≤ (p : ℝ)⁻¹ := by
        have h1 := (gkPadicGamma_props hp2).2.2.1 x 0
        rw [gkPadicGamma_zero hp2, sub_zero] at h1
        exact h1.trans (hx_bd.trans_le (min_le_left _ _)).le
      have hgx_1 : ‖gkPadicGamma p x‖ = 1 := (gkPadicGamma_props hp2).2.1 x
      have hdiam : klDiamond p hp2 (gkPadicGamma p x) = gkPadicGamma p x :=
        (klDiamond_props hp2).2.2.2.1
          (hx_p.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), klPadicLog_eq,
        ite_eq_left hgx_1, hdiam, norm_div, PadicInt.norm_coe]
      have hap := gkPadicLog_approx hp2 hx_p
      rw [add_sub_cancel] at hap
      have hgx_le_x : ‖gkPadicGamma p x - 1‖ ≤ ‖x‖ := by
        simpa [gkPadicGamma_zero hp2] using (gkPadicGamma_props hp2).2.2.1 x 0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      calc ‖klPadicLogUnit p (gkPadicGamma p x) -
              ((gkPadicGamma p x - 1 : ℤ_[p]) : ℚ_[p])‖ / ‖x‖
          ≤ ‖gkPadicGamma p x - 1‖ ^ 2 / ‖x‖ := div_le_div_of_nonneg_right hap hx_pos.le
        _ ≤ ‖x‖ ^ 2 / ‖x‖ := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hgx_le_x 2) hx_pos.le
        _ = ‖x‖ := by rw [sq, mul_div_cancel_right₀ _ hx_pos.ne']
        _ < ε := hx_bd.trans_le (min_le_right _ _)
    have := hdiff0.add hderiv
    rw [zero_add] at this
    exact this.congr fun x ↦ by ring
  have hlog_sum_lim : Tendsto (fun k : ℕ ↦ (p : ℚ_[p])⁻¹ ^ k *
      ∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), klPadicLog p hp2 (j : ℤ_[p]))
      atTop (𝓝 (gkPadicGammaDerivZero p)) := by
    have hpk_to0 :
        Tendsto (fun k : ℕ ↦ ((p ^ k : ℕ) : ℤ_[p])) atTop (𝓝[≠] (0 : ℤ_[p])) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Nat.cast_pow, norm_pow, PadicInt.norm_p] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    refine (hlog_deriv.comp hpk_to0).congr fun k ↦ ?_
    simp only [Function.comp_apply, (gkPadicGamma_props hp2).1 (p ^ k), gkGammaNat_eq]
    have hsign1 : ‖(-1 : ℤ_[p]) ^ p ^ k‖ = 1 := by rw [norm_pow]; simp
    have hfilt1 : ∀ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j),
        ‖(j : ℤ_[p])‖ = 1 := fun j hj ↦
      PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2)
    have hprod1 :
        ‖∏ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), (j : ℤ_[p])‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one hfilt1
    have hlog_sign : klPadicLog p hp2 ((-1 : ℤ_[p]) ^ p ^ k) = 0 := by
      rw [(hp.odd_of_ne_two hp2).pow.neg_one_pow, (gkPadicLog_prod_units hp2).1]
    rw [(klPadicLog_mul_and_continuous hp2).1 hsign1 hprod1, hlog_sign, zero_add,
      (gkPadicLog_prod_units hp2).2 _ hfilt1, PadicInt.coe_natCast, Nat.cast_pow,
      div_eq_inv_mul, inv_pow]
  -- Part 3: Diamond's `p`-adic Euler constant.
  have heuler : Tendsto (fun s : ℤ_[p] ↦
      klPadicZeta p hp2 s - (1 - (p : ℚ_[p])⁻¹) / ((s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 (-gkPadicGammaDerivZero p)) := by
    let h1i :
        ∀ x : ZMod (1 * p), ‖(1 : DirichletCharacter ℚ_[p] (1 * p)) x‖ ≤ 1 := fun x ↦ by
      by_cases h : IsUnit x
      · simp [MulChar.one_apply h]
      · simp [MulChar.map_nonunit _ h]
    obtain ⟨E, hE⟩ := kgk_zeta_euler_exists hp2
    -- Step 3b: Evaluate `E = -Γ_p'(0)` along `s_k = 1 - n_k`, `n_k = (p - 1) * p^(2*k)`.
    have hE_eq : E = -gkPadicGammaDerivZero p := by
      let nk : ℕ → ℕ := fun k ↦ (p - 1) * p ^ (2 * k)
      have hs_to1 : Tendsto (fun k : ℕ ↦ (1 : ℤ_[p]) - (nk k : ℤ_[p])) atTop
          (𝓝[≠] (1 : ℤ_[p])) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun k h ↦
            (Nat.cast_ne_zero.mpr (Nat.mul_pos hp1 (pow_pos hp.pos _)).ne') (sub_eq_self.mp h))
        have h0 : Tendsto (fun k : ℕ ↦ (nk k : ℤ_[p])) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
            rw [show (nk k : ℤ_[p]) =
                ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k) by simp [nk],
              norm_mul, norm_pow, PadicInt.norm_p]
            exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _))
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
              (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).comp
              (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2)))
        simpa using tendsto_const_nhds.sub h0
      have hseq_E := hE.comp hs_to1
      have hseq_neg : Tendsto (fun k : ℕ ↦
          klPadicZeta p hp2 (1 - (nk k : ℤ_[p])) -
            (1 - (p : ℚ_[p])⁻¹) / (((1 - (nk k : ℤ_[p])) - 1 : ℤ_[p]) : ℚ_[p]))
          atTop (𝓝 (-gkPadicGammaDerivZero p)) := by
        have hdiff_to0 : Tendsto (fun k : ℕ ↦
            (klPadicZeta p hp2 (1 - (nk k : ℤ_[p])) -
              (1 - (p : ℚ_[p])⁻¹) / (((1 - (nk k : ℤ_[p])) - 1 : ℤ_[p]) : ℚ_[p])) +
            (p : ℚ_[p])⁻¹ ^ k * ∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j),
              klPadicLog p hp2 (j : ℤ_[p])) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            (show Tendsto (fun k : ℕ ↦ (p : ℝ) ^ (3 : ℤ) * ((p : ℝ)⁻¹) ^ k)
                atTop (𝓝 0) by
              simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
                (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))))
          filter_upwards [Filter.eventually_ge_atTop 2] with k hk
          set n := nk k
          have hn_pos : 1 ≤ n := Nat.mul_pos hp1 (pow_pos hp.pos _)
          have hn_ne : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hζ_val : klPadicZeta p hp2 (1 - (n : ℤ_[p])) =
              -(1 - (p : ℚ_[p]) ^ (n - 1)) * ((bernoulli n : ℚ_[p]) / (n : ℚ_[p])) := by
            rw [klPadicZeta_eq]
            have hinterp := (klPadicL_interp_and_iwasawa (K := ℚ_[p]) hp2
              (Nat.coprime_one_left p) (1 : DirichletCharacter ℚ_[p] (1 * p)) h1i).2.1
              (1 : DirichletCharacter ℚ_[p] 1) (by simp) hn_pos (dvd_mul_right _ _)
            have hB :
                klGenBernoulli n (1 : DirichletCharacter ℚ_[p] 1) = (bernoulli n : ℚ_[p]) := by
              simp only [klGenBernoulli_eq, Nat.cast_one, one_pow, one_mul, range_one,
                sum_singleton, Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero, eq_ratCast]
              rw [Subsingleton.elim (0 : ZMod 1) (1 : ZMod 1), map_one, one_mul]
            have hp1_triv : (1 : DirichletCharacter ℚ_[p] 1) (p : ZMod 1) = 1 := by
              rw [Subsingleton.elim (p : ZMod 1) (1 : ZMod 1), map_one]
            rw [hinterp, hB, hp1_triv, one_mul]
          -- Express `ζ_p(1 - n) - (1 - 1/p)/(-n)` via Faulhaber at `p^k`.
          have hsub_1 : (((1 - (n : ℤ_[p])) - 1 : ℤ_[p]) : ℚ_[p]) = -(n : ℚ_[p]) := by
            rw [sub_sub_cancel_left, PadicInt.coe_neg, PadicInt.coe_natCast]
          rw [hζ_val, hsub_1]
          -- Faulhaber remainder identity at `p^m`.
          have hfaul : ∀ m : ℕ, 1 ≤ m →
              (∑ j ∈ range (p ^ m), (j : ℚ) ^ n) / (p : ℚ) ^ m - bernoulli n =
              ∑ r ∈ Ico 1 (n + 1), bernoulli (n - r) * ((n + 1).choose (n - r) : ℚ) *
                ((p : ℚ) ^ m) ^ r / (n + 1 : ℚ) := fun m _ ↦ by
            have hF := sum_range_pow (p ^ m) n
            have hpm0 : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
            have hrhs : ∑ i ∈ range (n + 1), bernoulli i * ((n + 1).choose i : ℚ) *
                ((p ^ m : ℕ) : ℚ) ^ (n + 1 - i) / (n + 1 : ℚ) =
                (p : ℚ) ^ m * bernoulli n + (p : ℚ) ^ m * ∑ r ∈ Ico 1 (n + 1),
                  bernoulli (n - r) * ((n + 1).choose (n - r) : ℚ) *
                    ((p : ℚ) ^ m) ^ r / (n + 1 : ℚ) := by
              rw [Finset.sum_range_succ, Nat.choose_symm_add, Nat.choose_one_right,
                Nat.add_sub_cancel_left, pow_one, Nat.cast_pow,
                show bernoulli n * ((n + 1 : ℕ) : ℚ) * (p : ℚ) ^ m / (n + 1 : ℚ) =
                  (p : ℚ) ^ m * bernoulli n by
                  have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
                  push_cast; field_simp [hn1], add_comm, Finset.mul_sum]
              congr 1
              refine Finset.sum_bij (fun i _ ↦ n - i)
                (fun i hi ↦ by simp only [mem_range, mem_Ico] at hi ⊢; omega)
                (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [mem_range] at hi₁ hi₂; omega)
                (fun r hr ↦ ⟨n - r, by simp only [mem_Ico, mem_range] at hr ⊢; omega,
                  by simp only [mem_Ico] at hr; omega⟩) fun i hi ↦ by
                rw [Nat.sub_sub_self (mem_range.mp hi).le,
                  show n + 1 - i = (n - i) + 1 by have := mem_range.mp hi; omega, pow_succ']; ring
            rw [hrhs] at hF; field_simp [hpm0] at hF ⊢; linear_combination hF
          have hfilt_sum : (∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), (j : ℚ) ^ n) /
              (p : ℚ) ^ k =
              (∑ j ∈ range (p ^ k), (j : ℚ) ^ n) / (p : ℚ) ^ k -
              (p : ℚ) ^ (n - 1) * ((∑ t ∈ range (p ^ (k - 1)), (t : ℚ) ^ n) /
                (p : ℚ) ^ (k - 1)) := by
            have hsplit : ∑ j ∈ range (p ^ k), (j : ℚ) ^ n =
                (∑ j ∈ (range (p ^ k)).filter (fun j ↦ ¬p ∣ j), (j : ℚ) ^ n) +
                ∑ j ∈ (range (p ^ k)).filter (fun j ↦ p ∣ j), (j : ℚ) ^ n := by
              rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            have hf1 : (range (p ^ k)).filter (fun j ↦ ¬p ∣ j) =
                (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j) := by
              ext j; simp only [mem_filter, mem_range, mem_Ico]
              exact ⟨fun ⟨h1, h2⟩ ↦
                  ⟨⟨Nat.pos_of_ne_zero (fun h0 ↦ h2 (h0 ▸ dvd_zero p)), h1⟩, h2⟩,
                fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
            have hf2 : ∑ j ∈ (range (p ^ k)).filter (fun j ↦ p ∣ j), (j : ℚ) ^ n =
                (p : ℚ) ^ n * ∑ t ∈ range (p ^ (k - 1)), (t : ℚ) ^ n := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun j _ ↦ j / p)
                (fun j hj ↦ by
                  simp only [mem_filter, mem_range] at hj ⊢
                  rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ,
                    Nat.sub_add_cancel (by omega : 1 ≤ k)]
                  exact hj.1)
                (fun j₁ hj₁ j₂ hj₂ h ↦ by
                  simp only [mem_filter] at hj₁ hj₂
                  rw [← Nat.mul_div_cancel' hj₁.2, ← Nat.mul_div_cancel' hj₂.2, h])
                (fun t ht ↦ ⟨p * t, mem_filter.mpr ⟨mem_range.mpr (by
                  have := mem_range.mp ht
                  calc p * t < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left this hp.pos
                    _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]),
                  dvd_mul_right p t⟩, Nat.mul_div_cancel_left t hp.pos⟩)
                fun j hj ↦ by
                  have hd := (mem_filter.mp hj).2
                  rw [← mul_pow, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
            rw [hf1, hf2] at hsplit
            have hp0q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hpk10 : (p : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hp0q
            have hpk_eq : (p : ℚ) ^ k = (p : ℚ) * (p : ℚ) ^ (k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
            have hpn_eq : (p : ℚ) ^ n = (p : ℚ) * (p : ℚ) ^ (n - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hn_pos]
            rw [hpn_eq] at hsplit; rw [hpk_eq]
            field_simp [hp0q, hpk10]; linear_combination -hsplit
          have hcard_filt :
              ((Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j)).card = (p - 1) * p ^ (k - 1) := by
            have h3 : (range (p ^ k)).filter (fun j ↦ ¬p ∣ j) =
                (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j) := by
              ext j; simp only [mem_filter, mem_range, mem_Ico]
              exact ⟨fun ⟨a, b⟩ ↦
                  ⟨⟨Nat.pos_of_ne_zero (fun h0 ↦ b (h0 ▸ dvd_zero p)), a⟩, b⟩,
                fun ⟨⟨_, a⟩, b⟩ ↦ ⟨a, b⟩⟩
            rw [← h3]; exact gkCard_coprime_prime_pow (by omega : 1 ≤ k)
          have h1mp : (1 - (p : ℚ_[p])⁻¹) = (p : ℚ_[p])⁻¹ ^ k *
              ∑ _j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), (1 : ℚ_[p]) := by
            rw [Finset.sum_const, hcard_filt, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_pow,
              Nat.cast_sub hp.one_le, Nat.cast_one, inv_pow,
              show (p : ℚ_[p]) ^ k = (p : ℚ_[p]) * (p : ℚ_[p]) ^ (k - 1) by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]]
            have hp0p : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            field_simp [hp0p, pow_ne_zero (k - 1) hp0p]
          -- Split our total error into 3 ultrametric pieces.
          have hrem_bd : ∀ m : ℕ, 1 ≤ m →
              ‖(∑ r ∈ Ico 1 (n + 1), ((bernoulli (n - r) * ((n + 1).choose (n - r) : ℚ) *
                ((p : ℚ) ^ m) ^ r / (n + 1 : ℚ) : ℚ) : ℚ_[p])) / (n : ℚ_[p])‖ ≤
              (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ m := fun m hm ↦ by
            rw [Finset.sum_div]
            refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
              fun r hr ↦ ?_
            have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
            have hrn : r ≤ n := by have := (mem_Ico.mp hr).2; omega
            rcases eq_or_lt_of_le hr1 with rfl | hr2
            · obtain ⟨q, hq⟩ := hp.odd_of_ne_two hp2
              have hnm1 : Odd (n - 1) ∧ 1 < n - 1 := by
                have hne : n = 2 * (q * p ^ (2 * k)) := by
                  dsimp only [n, nk]; rw [show p - 1 = 2 * q by omega]; ring
                have hqp : 3 ≤ q * p ^ (2 * k) := by
                  have h1 : 3 ≤ p ^ (2 * k) := hp3.trans (Nat.le_self_pow (by omega) p)
                  nlinarith
                exact ⟨⟨q * p ^ (2 * k) - 1, by omega⟩, by omega⟩
              rw [bernoulli_eq_zero_of_odd hnm1.1 hnm1.2]
              simp only [zero_mul, pow_one, zero_div, Rat.cast_zero, norm_zero]; positivity
            · have hch : ((n + 1).choose (n - r) : ℚ) / ((n + 1 : ℚ) * (n : ℚ)) =
                  ((n - 1).choose (r - 1) : ℚ) / ((r : ℚ) * (r + 1 : ℚ)) := by
                have h1 : (n + 1).choose (n - r) = (n + 1).choose (r + 1) := by
                  rw [show n - r = (n + 1) - (r + 1) by omega, Nat.choose_symm (by omega)]
                have h2q : ((r + 1 : ℕ) : ℚ) * ((n + 1).choose (r + 1) : ℚ) =
                    ((n + 1 : ℕ) : ℚ) * (n.choose r : ℚ) := by
                  exact_mod_cast (by rw [mul_comm]; exact (Nat.add_one_mul_choose_eq n r).symm)
                have h3q : (r : ℚ) * (n.choose r : ℚ) =
                    (n : ℚ) * ((n - 1).choose (r - 1) : ℚ) := by
                  exact_mod_cast (by
                    rw [mul_comm]
                    simpa [Nat.sub_add_cancel hr1, Nat.sub_add_cancel hn_pos] using
                      (Nat.add_one_mul_choose_eq (n - 1) (r - 1)).symm)
                rw [h1]
                have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
                have hn0 : (n : ℚ) ≠ 0 := by positivity
                have hr0 : (r : ℚ) ≠ 0 := by positivity
                have hr10 : (r + 1 : ℚ) ≠ 0 := by positivity
                field_simp [hn1, hn0, hr0, hr10]; push_cast at h2q h3q ⊢
                linear_combination (r : ℚ) * h2q + (n + 1 : ℚ) * h3q
              have hrew : ((bernoulli (n - r) * ((n + 1).choose (n - r) : ℚ) *
                  ((p : ℚ) ^ m) ^ r / (n + 1 : ℚ) : ℚ) : ℚ_[p]) / (n : ℚ_[p]) =
                  ((bernoulli (n - r) : ℚ_[p]) * (((n - 1).choose (r - 1) : ℕ) : ℚ_[p])) *
                    (((p : ℚ_[p]) ^ m) ^ r / ((r : ℚ_[p]) * ((r : ℚ_[p]) + 1))) := by
                have hq : bernoulli (n - r) * ((n + 1).choose (n - r) : ℚ) *
                    ((p : ℚ) ^ m) ^ r / (n + 1 : ℚ) / (n : ℚ) =
                    (bernoulli (n - r) * ((n - 1).choose (r - 1) : ℚ)) *
                      (((p : ℚ) ^ m) ^ r / ((r : ℚ) * (r + 1 : ℚ))) := by
                  rw [show bernoulli (n - r) * ((n + 1).choose (n - r) : ℚ) *
                      ((p : ℚ) ^ m) ^ r / (n + 1 : ℚ) / (n : ℚ) =
                      bernoulli (n - r) *
                        (((n + 1).choose (n - r) : ℚ) / ((n + 1 : ℚ) * (n : ℚ))) *
                        ((p : ℚ) ^ m) ^ r by
                        have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
                        have hn0 : (n : ℚ) ≠ 0 := by positivity
                        field_simp [hn1, hn0], hch]; ring
                have hq' := congrArg (Rat.cast (K := ℚ_[p])) hq
                simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one,
                  Rat.cast_natCast] using hq'
              rw [hrew, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Padic.norm_p]
              have hv : multiplicity p (r * (r + 1)) ≤ r := by
                by_contra hgt; push Not at hgt
                have hpow : p ^ (r + 1) ≤ r * (r + 1) :=
                  (Nat.pow_le_pow_right hp.pos (by omega)).trans
                    (Nat.le_of_dvd (by positivity) (pow_multiplicity_dvd p (r * (r + 1))))
                have h3r : ∀ j : ℕ, 2 ≤ j → j * (j + 1) < 3 ^ (j + 1) := fun j hj ↦ by
                  induction j with
                  | zero => omega
                  | succ u ih =>
                    rcases lt_or_ge u 2 with hu2 | hu2
                    · interval_cases u <;> norm_num
                    · have := ih hu2; rw [pow_succ]; nlinarith
                have := h3r r hr2
                have h3p : 3 ^ (r + 1) ≤ p ^ (r + 1) := Nat.pow_le_pow_left hp3 (r + 1)
                omega
              have hden : 1 / ‖(r : ℚ_[p]) * ((r : ℚ_[p]) + 1)‖ ≤ (p : ℝ) ^ r := by
                rw [show (r : ℚ_[p]) * ((r : ℚ_[p]) + 1) = ((r * (r + 1) : ℕ) : ℚ_[p]) by
                    push_cast; ring,
                  Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by positivity)),
                  Padic.valuation_natCast, zpow_neg, zpow_natCast, one_div, inv_inv]
                exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hv
              have hinv_pow : ((p : ℝ)⁻¹ ^ m) ^ r * (p : ℝ) ^ r ≤
                  (p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ m := by
                rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg,
                  ← zpow_natCast (p : ℝ) r,
                  ← zpow_add₀ (by exact_mod_cast hp.ne_zero),
                  show (p : ℝ)⁻¹ ^ m = (p : ℝ) ^ (-(m : ℤ)) by simp [zpow_neg],
                  ← zpow_add₀ (by exact_mod_cast hp.ne_zero)]
                refine zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) ?_
                have : 2 * m ≤ m * r := by rw [mul_comm 2 m]; exact Nat.mul_le_mul_left m hr2
                have : r + m ≤ m * r + 2 := by
                  rcases eq_or_lt_of_le hm with rfl | hm2
                  · omega
                  · nlinarith
                omega
              calc ‖(bernoulli (n - r) : ℚ_[p])‖ *
                    ‖(((n - 1).choose (r - 1) : ℕ) : ℚ_[p])‖ *
                    (((p : ℝ)⁻¹ ^ m) ^ r / ‖(r : ℚ_[p]) * ((r : ℚ_[p]) + 1)‖)
                  ≤ (p : ℝ) * 1 * (((p : ℝ)⁻¹ ^ m) ^ r * (p : ℝ) ^ r) := by
                    rw [div_eq_mul_one_div]
                    refine mul_le_mul (mul_le_mul (klBernoulli_norm_le_p p (n - r))
                        (PadicInt.norm_le_one (((n - 1).choose (r - 1) : ℕ) : ℤ_[p]))
                        (norm_nonneg _) hp0.le)
                      (mul_le_mul_of_nonneg_left hden (by positivity))
                      (by positivity) (by positivity)
                _ ≤ (p : ℝ) * ((p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ m) := by
                    rw [mul_one]; exact mul_le_mul_of_nonneg_left hinv_pow hp0.le
                _ = (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ m := by
                    rw [← mul_assoc, ← zpow_one_add₀ (by exact_mod_cast hp.ne_zero)]; norm_num
          have halg : -(1 - (p : ℚ_[p]) ^ (n - 1)) * ((bernoulli n : ℚ_[p]) / (n : ℚ_[p])) -
              (1 - (p : ℚ_[p])⁻¹) / -(n : ℚ_[p]) +
              (p : ℚ_[p])⁻¹ ^ k * ∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j),
                klPadicLog p hp2 (j : ℤ_[p]) =
              ((∑ r ∈ Ico 1 (n + 1), ((bernoulli (n - r) * ((n + 1).choose (n - r) : ℚ) *
                ((p : ℚ) ^ k) ^ r / (n + 1 : ℚ) : ℚ) : ℚ_[p])) / (n : ℚ_[p]) -
              (p : ℚ_[p]) ^ (n - 1) * ((∑ r ∈ Ico 1 (n + 1), ((bernoulli (n - r) *
                ((n + 1).choose (n - r) : ℚ) * ((p : ℚ) ^ (k - 1)) ^ r / (n + 1 : ℚ) : ℚ) :
                  ℚ_[p])) / (n : ℚ_[p]))) +
              (p : ℚ_[p])⁻¹ ^ k * ∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j),
                (klPadicLog p hp2 (j : ℤ_[p]) - ((j : ℚ_[p]) ^ n - 1) / (n : ℚ_[p])) := by
            have hf1 := congrArg (Rat.cast (K := ℚ_[p])) (hfaul k (by omega))
            have hf2 := congrArg (Rat.cast (K := ℚ_[p])) (hfaul (k - 1) (by omega))
            have hfs := congrArg (Rat.cast (K := ℚ_[p])) hfilt_sum
            simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast,
              Rat.cast_mul] at hf1 hf2 hfs ⊢
            have hsum_j :
                (p : ℚ_[p])⁻¹ ^ k * ∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j),
                  (klPadicLog p hp2 (j : ℤ_[p]) - ((j : ℚ_[p]) ^ n - 1) / (n : ℚ_[p])) =
                (p : ℚ_[p])⁻¹ ^ k * ∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j),
                  klPadicLog p hp2 (j : ℤ_[p]) -
                ((∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), (j : ℚ_[p]) ^ n) /
                  (p : ℚ_[p]) ^ k - (1 - (p : ℚ_[p])⁻¹)) / (n : ℚ_[p]) := by
              rw [Finset.sum_sub_distrib, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib,
                show (p : ℚ_[p])⁻¹ ^ k *
                    ((∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), (j : ℚ_[p]) ^ n -
                      ∑ _j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), (1 : ℚ_[p])) /
                        (n : ℚ_[p])) =
                  ((p : ℚ_[p])⁻¹ ^ k *
                      ∑ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), (j : ℚ_[p]) ^ n -
                    (p : ℚ_[p])⁻¹ ^ k *
                      ∑ _j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j), (1 : ℚ_[p])) /
                    (n : ℚ_[p]) by ring,
                ← h1mp]; rw [inv_pow]; ring
            rw [hsum_j, hfs]
            rw [sub_eq_iff_eq_add] at hf1 hf2
            rw [hf1, hf2]; field_simp [hn_ne]; ring
          rw [halg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · refine (ultra_sub_le _ _).trans (max_le (hrem_bd k (by omega)) ?_)
            rw [norm_mul, norm_pow, Padic.norm_p]
            have hpn_le : (p : ℝ)⁻¹ ^ (n - 1) ≤ (p : ℝ)⁻¹ :=
              pow_le_of_le_one (inv_nonneg.mpr hp0.le)
                (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)) (by
                  have h1 : 9 ≤ p ^ (2 * k) := by
                    calc 9 = 3 ^ 2 := by norm_num
                      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
                      _ ≤ p ^ (2 * k) := Nat.pow_le_pow_right hp.pos (by omega)
                  have h2 : 2 ≤ p - 1 := by omega
                  have h3 : 18 ≤ n := by dsimp only [n, nk]; nlinarith
                  omega)
            calc (p : ℝ)⁻¹ ^ (n - 1) * _
                ≤ (p : ℝ)⁻¹ * ((p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ (k - 1)) :=
                  mul_le_mul hpn_le (hrem_bd (k - 1) (by omega)) (norm_nonneg _)
                    (inv_nonneg.mpr hp0.le)
              _ = (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k := by
                  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
          · rw [norm_mul, norm_pow, norm_inv, Padic.norm_p, inv_inv]
            have hterm : ∀ j ∈ (Ico 1 (p ^ k)).filter (fun j ↦ ¬p ∣ j),
                ‖klPadicLog p hp2 (j : ℤ_[p]) - ((j : ℚ_[p]) ^ n - 1) / (n : ℚ_[p])‖ ≤
                (p : ℝ)⁻¹ ^ (2 * k) := fun j hj ↦ by
              have hj1 : ‖(j : ℤ_[p])‖ = 1 :=
                PadicInt.norm_natCast_eq_one_iff.mpr
                  (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2)
              have hdj : ‖klDiamond p hp2 (j : ℤ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ :=
                (klDiamond_props hp2).2.1 hj1
              have hjn : (j : ℤ_[p]) ^ n =
                  klPadicPow p (klDiamond p hp2 (j : ℤ_[p])) (n : ℤ_[p]) := by
                rw [(klPadicPow_props hp2 hdj).2.1]
                conv_lhs => rw [← (klDiamond_props hp2).1 hj1]
                rw [mul_pow]
                have hω : klTeichmuller p (j : ℤ_[p]) ^ (p - 1) = 1 := by
                  have h1 := ((klTeichmuller_props hp2).1 (j : ℤ_[p])).1
                  have hnz : klTeichmuller p (j : ℤ_[p]) ≠ 0 := by
                    rw [ne_eq, (klTeichmuller_props hp2).2.2.2.1]; linarith
                  exact mul_left_cancel₀ hnz (by
                    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, h1, mul_one])
                rw [show n = (p - 1) * p ^ (2 * k) from rfl, pow_mul, hω, one_pow, one_mul]
              let dj : ℤ_[p] := klDiamond p hp2 (j : ℤ_[p])
              rw [klPadicLog_eq, ite_eq_left hj1,
                show (j : ℚ_[p]) ^ n - 1 =
                  ((klPadicPow p dj (n : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) by
                    rw [← hjn, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast,
                      PadicInt.coe_one],
                show klPadicLogUnit p dj -
                    ((klPadicPow p dj (n : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) / (n : ℚ_[p]) =
                  -(((klPadicPow p dj (n : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) -
                    ((n : ℤ_[p]) : ℚ_[p]) * klPadicLogUnit p dj) /
                    (n : ℚ_[p]) by rw [PadicInt.coe_natCast]; field_simp [hn_ne]; ring,
                norm_div, norm_neg]
              have h2 := (gkPadicPow_taylor_second hp2 hdj).1 (n : ℤ_[p])
              have hn_pos' : 0 < ‖(n : ℚ_[p])‖ := norm_pos_iff.mpr hn_ne
              have hn_norm : ‖(n : ℤ_[p])‖ = (p : ℝ)⁻¹ ^ (2 * k) := by
                rw [show (n : ℤ_[p]) =
                    ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k) by simp [n, nk],
                  norm_mul, PadicInt.norm_natCast_eq_one_iff.mpr
                    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp1
                      (Nat.sub_lt hp.pos one_pos))),
                  one_mul, norm_pow, PadicInt.norm_p]
              have hn_eq_norm : ‖(n : ℚ_[p])‖ = ‖(n : ℤ_[p])‖ := by
                rw [← PadicInt.norm_coe, PadicInt.coe_natCast]
              calc _ ≤ (‖(n : ℤ_[p])‖ ^ 2 * (p : ℝ)⁻¹) / ‖(n : ℚ_[p])‖ :=
                    div_le_div_of_nonneg_right h2 hn_pos'.le
                _ = ‖(n : ℤ_[p])‖ * (p : ℝ)⁻¹ := by
                    rw [hn_eq_norm, sq, mul_assoc,
                      mul_div_cancel_left₀ _ (hn_eq_norm ▸ hn_pos'.ne')]
                _ ≤ (p : ℝ)⁻¹ ^ (2 * k) := by
                    rw [hn_norm]; exact mul_le_of_le_one_right (by positivity)
                      (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le))
            have hsum_bd := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
              (by positivity) hterm
            calc (p : ℝ) ^ k * _ ≤ (p : ℝ) ^ k * (p : ℝ)⁻¹ ^ (2 * k) :=
                  mul_le_mul_of_nonneg_left hsum_bd (by positivity)
              _ = (p : ℝ)⁻¹ ^ k := by
                  rw [show 2 * k = k + k by ring, pow_add, ← mul_assoc, ← mul_pow,
                    mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero), one_pow, one_mul]
              _ ≤ (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k :=
                  le_mul_of_one_le_left (by positivity)
                    (one_le_zpow₀ (by exact_mod_cast hp.one_le) (by norm_num))
        have := hdiff_to0.sub hlog_sum_lim
        rw [zero_sub] at this
        exact this.congr fun k ↦ by ring
      exact tendsto_nhds_unique hseq_E hseq_neg
    exact hE_eq ▸ hE
  exact ⟨hderiv, hlog_sum_lim, heuler⟩

end PadicGammaDerivAndEuler

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
