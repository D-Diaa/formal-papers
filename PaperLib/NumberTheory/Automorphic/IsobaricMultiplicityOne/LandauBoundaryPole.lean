/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Landau Positivity, Real-Axis Abscissa Continuation, and Boundary Pole Obstructions

Unconditional complex-analytic and `LSeries` positivity obstructions following Edmund Landau's
classical singularity theorem on nonnegative Dirichlet series and H. Jacquet and J. A. Shalika
(1981), *On Euler products and the classification of automorphic representations I*, Amer. J.
Math. 103, Section 3.5. Under standard Lean axioms, we prove:

1. **Leading-coefficient lower bounds & meromorphic order obstructions at `s = 1`**: for `0 ≤ a`
   in `ComplexOrder` and `x > LSeries.abscissaOfAbsConv a`, `a 1 ≤ LSeries a x` (hence
   `1 ≤ LSeries a x`, `1 ≤ (LSeries a x).re`, and `1 ≤ ‖LSeries a x‖` when `1 ≤ a 1`). Any
   function `F` meromorphic at `1` agreeing with `LSeries a` (`0 < a 1`) on `{1 < s.re}` satisfies
   `meromorphicOrderAt F 1 ≤ 0`, and for any finite product `∏ i ∈ S, L i s` agreeing with
   `LSeries a` on `{1 < s.re}` we have `∑ i ∈ S, meromorphicOrderAt (L i) 1 ≤ 0`, so `|Z| ≤ |P|`
   whenever `P` consists of at-most-simple poles and `Z` consists of zeros at `s = 1`.
2. **Entire / trivial-zero Landau positivity obstruction**: if `0 ≤ a`, `0 < a 1`, and an entire
   function `F` agrees with `LSeries a` on `{1 < s.re}`, then `F` cannot vanish (or have
   nonpositive real part) at any real point `y₀ : ℝ` (such as a trivial zero `y₀ = -2`).
3. **Landau's local real-axis Taylor step, compact-interval continuation, and unitary prime-power
   divergence**: if `0 ≤ a`, `LSeries.abscissaOfAbsConv a ≤ σ₀`, `{σ₀ < s.re}.EqOn F (LSeries a)`,
   and `AnalyticAt ℂ F σ₀`, Taylor expansion at `σ₀ + δ` evaluated at `σ₀ - δ / 2` together with
   Tonelli's theorem pushes absolute convergence to `σ₀ - ε` (`ε > 0`), propagating across any
   compact real interval `[σ_low, 1]`. When a prime-power generating series `∑ k, a (p₀ ^ k) X^k`
   has reciprocal polynomial `P` vanishing at `t₀ ∈ (0, 1]`, `¬ LSeriesSummable a 0` forces a
   singularity on `[0, 1]` (and at `s = 1` when `F` is analytic on `[0, 1)`).
4. **Classical Riemann zeta witness and alternating Dirichlet eta sharpness counterexample**:
   `riemannZeta` with `zetaCoeff` instantiates the hypotheses with `meromorphicOrderAt = -1`, while
   `altEtaCoeff n = (-1)^(n + 1)` and its entire continuation `dirichletEta` satisfy
   `abscissaOfAbsConv = 1` and `dirichletEta (-2) = 0`, proving strict necessity of `0 ≤ a`.

## Main declarations

- `IsobaricMultiplicityOne.LandauPole.one_le_re_LSeries_of_nonneg`,
  `IsobaricMultiplicityOne.LandauPole.not_pos_meromorphicOrderAt_of_LSeries_nonneg`,
  `IsobaricMultiplicityOne.LandauPole.sum_meromorphicOrderAt_nonpos_of_LSeries_nonneg`,
  `IsobaricMultiplicityOne.LandauPole.card_zeros_le_card_simple_poles_of_LSeries_nonneg`
- `IsobaricMultiplicityOne.LandauPole.not_differentiable_and_apply_eq_zero_of_LSeries_nonneg`
- `IsobaricMultiplicityOne.LandauPole.landau_abscissa_step`,
  `IsobaricMultiplicityOne.LandauPole.lseriesSummable_of_analyticOn_Icc`,
  `IsobaricMultiplicityOne.LandauPole.not_analyticAt_one_of_prime_pow_pole`
- `IsobaricMultiplicityOne.LandauPole.riemannZeta_landau_witness`,
  `IsobaricMultiplicityOne.LandauPole.dirichletEta_sharpness_counterexample`
-/

public section

open Complex Filter Set
open scoped ComplexOrder Topology ENNReal NNReal

namespace PaperLib.IsobaricMultiplicityOne.LandauPole

/-! ### Leading-Term Positivity and Meromorphic Order Obstructions at `s = 1` -/

/-- If `a : ℕ → ℂ` has nonnegative real values (`0 ≤ a`) and `x : ℝ` lies strictly to the right
of the abscissa of absolute convergence, then `a 1 ≤ LSeries a x` in `ComplexOrder`. -/
lemma apply_one_le_LSeries_of_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) :
    a 1 ≤ LSeries a x := by
  have hx_re : LSeries.abscissaOfAbsConv a < (x : ℂ).re := by
    simpa only [ofReal_re] using hx
  have hsum : Summable (LSeries.term a x) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re hx_re
  rw [LSeries, hsum.tsum_eq_add_tsum_ite 1]
  have hterm1 : LSeries.term a x 1 = a 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, Nat.cast_one, one_cpow, div_one]
  rw [hterm1]
  refine le_add_of_nonneg_right ?_
  refine tsum_nonneg fun n ↦ ?_
  split_ifs with hn
  · exact le_rfl
  · exact LSeries.term_nonneg (ha n) x

/-- If `0 ≤ a` and `1 ≤ a 1` in `ComplexOrder`, then `1 ≤ LSeries a x` for every real
`x > LSeries.abscissaOfAbsConv a`. -/
lemma one_le_LSeries_of_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) (ha₁ : 1 ≤ a 1) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) :
    1 ≤ LSeries a x :=
  ha₁.trans (apply_one_le_LSeries_of_nonneg ha hx)

/-- If `0 ≤ a` and `1 ≤ a 1` in `ComplexOrder`, then `1 ≤ (LSeries a x).re` for every real
`x > LSeries.abscissaOfAbsConv a`. -/
lemma one_le_re_LSeries_of_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) (ha₁ : 1 ≤ a 1) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) :
    1 ≤ (LSeries a x).re := by
  have hle : (1 : ℂ) ≤ LSeries a x := one_le_LSeries_of_nonneg ha ha₁ hx
  simpa only [one_re] using (Complex.le_def.mp hle).1

/-- If `0 ≤ a` and `1 ≤ a 1` in `ComplexOrder`, then `1 ≤ ‖LSeries a x‖` for every real
`x > LSeries.abscissaOfAbsConv a`. -/
lemma one_le_norm_LSeries_of_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) (ha₁ : 1 ≤ a 1) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) :
    1 ≤ ‖LSeries a x‖ :=
  (one_le_re_LSeries_of_nonneg ha ha₁ hx).trans (Complex.re_le_norm (LSeries a x))

/-- A function `F : ℂ → ℂ` meromorphic at `1` agreeing on `{s | 1 < s.re}` with `LSeries a`
for `0 ≤ a`, `0 < a 1`, and `LSeries.abscissaOfAbsConv a ≤ 1` cannot have positive meromorphic
order at `s = 1`. -/
theorem not_pos_meromorphicOrderAt_of_LSeries_nonneg {a : ℕ → ℂ} {F : ℂ → ℂ}
    (ha : 0 ≤ a) (ha₁ : 0 < a 1) (habsc : LSeries.abscissaOfAbsConv a ≤ 1)
    (_hF : MeromorphicAt F 1) (hEq : {s : ℂ | 1 < s.re}.EqOn F (LSeries a)) :
    ¬ 0 < meromorphicOrderAt F 1 := by
  intro hpos
  have htend₀ : Tendsto F (𝓝[≠] 1) (𝓝 0) :=
    tendsto_zero_of_meromorphicOrderAt_pos hpos
  have hcoe : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mem_compl_singleton_iff]
      exact mod_cast (mem_Ioi.mp hx).ne'
  have htend_re : Tendsto (fun x : ℝ ↦ (F x).re) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hcomp : Tendsto (re ∘ F ∘ fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ).re) :=
      (continuous_re.tendsto 0).comp (htend₀.comp hcoe)
    simpa only [Function.comp_def, zero_re] using hcomp
  have hbound : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), (a 1).re ≤ (F x).re := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : (1 : ℝ) < x := mem_Ioi.mp hx
    have hx_mem : (x : ℂ) ∈ {s : ℂ | 1 < s.re} := by
      simpa only [mem_ofPred_eq, ofReal_re] using hx1
    have hx_absc : LSeries.abscissaOfAbsConv a < x :=
      habsc.trans_lt (mod_cast hx1)
    have hle : a 1 ≤ LSeries a x := apply_one_le_LSeries_of_nonneg ha hx_absc
    rw [hEq hx_mem]
    exact (Complex.le_def.mp hle).1
  have ha1_le : (a 1).re ≤ 0 := ge_of_tendsto htend_re hbound
  have ha1_pos : 0 < (a 1).re := (Complex.pos_iff.mp ha₁).1
  exact not_lt_of_ge ha1_le ha1_pos

/-- A function `F : ℂ → ℂ` meromorphic at `1` agreeing on `{s | 1 < s.re}` with `LSeries a`
for `0 ≤ a`, `0 < a 1`, and `LSeries.abscissaOfAbsConv a ≤ 1` satisfies
`meromorphicOrderAt F 1 ≤ 0`. -/
theorem meromorphicOrderAt_nonpos_of_LSeries_nonneg {a : ℕ → ℂ} {F : ℂ → ℂ}
    (ha : 0 ≤ a) (ha₁ : 0 < a 1) (habsc : LSeries.abscissaOfAbsConv a ≤ 1)
    (hF : MeromorphicAt F 1) (hEq : {s : ℂ | 1 < s.re}.EqOn F (LSeries a)) :
    meromorphicOrderAt F 1 ≤ 0 :=
  not_lt.mp (not_pos_meromorphicOrderAt_of_LSeries_nonneg ha ha₁ habsc hF hEq)

/-- If a finite product `∏ i ∈ S, L i s` of functions meromorphic at `1` agrees with `LSeries a`
(`0 ≤ a`, `0 < a 1`, `LSeries.abscissaOfAbsConv a ≤ 1`) on `{s | 1 < s.re}`, then the sum of their
meromorphic orders at `1` is nonpositive. -/
theorem sum_meromorphicOrderAt_nonpos_of_LSeries_nonneg {ι : Type*} {S : Finset ι}
    {L : ι → ℂ → ℂ} {a : ℕ → ℂ}
    (ha : 0 ≤ a) (ha₁ : 0 < a 1) (habsc : LSeries.abscissaOfAbsConv a ≤ 1)
    (hL : ∀ i ∈ S, MeromorphicAt (L i) 1)
    (hEq : {s : ℂ | 1 < s.re}.EqOn (fun s ↦ ∏ i ∈ S, L i s) (LSeries a)) :
    ∑ i ∈ S, meromorphicOrderAt (L i) 1 ≤ 0 := by
  have hMero : MeromorphicAt (fun s ↦ ∏ i ∈ S, L i s) 1 := by
    have hMero' : MeromorphicAt (∏ i ∈ S, L i) 1 := MeromorphicAt.prod hL
    refine hMero'.congr ?_
    filter_upwards with s
    exact Finset.prod_apply s S L
  rw [← meromorphicOrderAt_fun_prod hL]
  exact meromorphicOrderAt_nonpos_of_LSeries_nonneg ha ha₁ habsc hMero hEq

/-- Pole-zero excess obstruction at `s = 1`: if `∏ i ∈ S, L i s` agrees with `LSeries a`
(`0 ≤ a`, `0 < a 1`, `LSeries.abscissaOfAbsConv a ≤ 1`) on `{s | 1 < s.re}`, `P, Z ⊆ S` are
disjoint subsets where `L i` has at most simple poles on `P` (`-1 ≤ order`), zeros on `Z`
(`1 ≤ order`), and nonnegative order on `S \ (P ∪ Z)`, then `Z.card ≤ P.card`. -/
theorem card_zeros_le_card_simple_poles_of_LSeries_nonneg {ι : Type*} [DecidableEq ι]
    {S P Z : Finset ι} {L : ι → ℂ → ℂ} {a : ℕ → ℂ}
    (ha : 0 ≤ a) (ha₁ : 0 < a 1) (habsc : LSeries.abscissaOfAbsConv a ≤ 1)
    (hL : ∀ i ∈ S, MeromorphicAt (L i) 1)
    (hEq : {s : ℂ | 1 < s.re}.EqOn (fun s ↦ ∏ i ∈ S, L i s) (LSeries a))
    (hPS : P ⊆ S) (hZS : Z ⊆ S) (hdisj : Disjoint P Z)
    (hP : ∀ i ∈ P, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (L i) 1)
    (hZ : ∀ i ∈ Z, (1 : WithTop ℤ) ≤ meromorphicOrderAt (L i) 1)
    (hRest : ∀ i ∈ S \ (P ∪ Z), 0 ≤ meromorphicOrderAt (L i) 1) :
    Z.card ≤ P.card := by
  have hsum_nonpos : ∑ i ∈ S, meromorphicOrderAt (L i) 1 ≤ 0 :=
    sum_meromorphicOrderAt_nonpos_of_LSeries_nonneg ha ha₁ habsc hL hEq
  have hPZ_sub : P ∪ Z ⊆ S := Finset.union_subset hPS hZS
  have hsplit1 :
      ∑ i ∈ S, meromorphicOrderAt (L i) 1 =
        ∑ i ∈ P ∪ Z, meromorphicOrderAt (L i) 1 +
          ∑ i ∈ S \ (P ∪ Z), meromorphicOrderAt (L i) 1 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPZ_sub]
  have hsplit2 :
      ∑ i ∈ P ∪ Z, meromorphicOrderAt (L i) 1 =
        ∑ i ∈ P, meromorphicOrderAt (L i) 1 + ∑ i ∈ Z, meromorphicOrderAt (L i) 1 :=
    Finset.sum_union hdisj
  have hlowP : ((-P.card : ℤ) : WithTop ℤ) ≤ ∑ i ∈ P, meromorphicOrderAt (L i) 1 := by
    have h1 : ∑ _i ∈ P, ((-1 : ℤ) : WithTop ℤ) ≤ ∑ i ∈ P, meromorphicOrderAt (L i) 1 :=
      Finset.sum_le_sum hP
    have h2 : ∑ _i ∈ P, ((-1 : ℤ) : WithTop ℤ) = ((-P.card : ℤ) : WithTop ℤ) := by
      rw [Finset.sum_const, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_neg_one]
    rwa [h2] at h1
  have hlowZ : ((Z.card : ℤ) : WithTop ℤ) ≤ ∑ i ∈ Z, meromorphicOrderAt (L i) 1 := by
    have h1 : ∑ _i ∈ Z, ((1 : ℤ) : WithTop ℤ) ≤ ∑ i ∈ Z, meromorphicOrderAt (L i) 1 :=
      Finset.sum_le_sum hZ
    have h2 : ∑ _i ∈ Z, ((1 : ℤ) : WithTop ℤ) = ((Z.card : ℤ) : WithTop ℤ) := by
      rw [Finset.sum_const, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
    rwa [h2] at h1
  have hlowR : (0 : WithTop ℤ) ≤ ∑ i ∈ S \ (P ∪ Z), meromorphicOrderAt (L i) 1 :=
    Finset.sum_nonneg hRest
  have hcomb :
      ((-P.card + Z.card : ℤ) : WithTop ℤ) ≤ ∑ i ∈ S, meromorphicOrderAt (L i) 1 := by
    rw [hsplit1, hsplit2, WithTop.coe_add]
    have hPZ_le :
        ((-P.card : ℤ) : WithTop ℤ) + ((Z.card : ℤ) : WithTop ℤ) ≤
          ∑ i ∈ P, meromorphicOrderAt (L i) 1 + ∑ i ∈ Z, meromorphicOrderAt (L i) 1 :=
      add_le_add hlowP hlowZ
    simpa only [add_zero] using add_le_add hPZ_le hlowR
  have hle_zero : ((-P.card + Z.card : ℤ) : WithTop ℤ) ≤ (0 : ℤ) :=
    hcomb.trans hsum_nonpos
  have hint : (-P.card + Z.card : ℤ) ≤ 0 := WithTop.coe_le_coe.mp hle_zero
  omega

/-! ### Entire Continuation and Trivial-Zero Landau Positivity Obstruction -/

/-- If `0 ≤ a`, `0 < a 1`, `LSeries.abscissaOfAbsConv a ≤ σ₀`, and an entire function `F` agrees
with `LSeries a` on `{s | σ₀ < s.re}`, then `(F y₀).re ≤ 0` is impossible at every `y₀ : ℝ`. -/
theorem not_differentiable_of_re_nonpos_of_LSeries_nonneg {a : ℕ → ℂ} {F : ℂ → ℂ} {σ₀ y₀ : ℝ}
    (ha : 0 ≤ a) (ha₁ : 0 < a 1) (habsc : LSeries.abscissaOfAbsConv a ≤ σ₀)
    (hEq : {s : ℂ | σ₀ < s.re}.EqOn F (LSeries a)) (hF : Differentiable ℂ F)
    (hy₀ : (F y₀).re ≤ 0) :
    False := by
  have hpos : 0 < F y₀ :=
    LSeries.positive_of_differentiable_of_eqOn ha ha₁ hF habsc hEq y₀
  have hre_pos : 0 < (F y₀).re := (Complex.pos_iff.mp hpos).1
  exact not_lt_of_ge hy₀ hre_pos

/-- Entire / trivial-zero Landau positivity obstruction: if `0 ≤ a`, `0 < a 1`,
`LSeries.abscissaOfAbsConv a ≤ 1`, and `F : ℂ → ℂ` agrees with `LSeries a` on `{s | 1 < s.re}`,
then `F` cannot simultaneously be entire (`Differentiable ℂ F`) and vanish at any real point
`y₀ : ℝ` (such as a trivial Gamma zero `y₀ = -2`). -/
theorem not_differentiable_and_apply_eq_zero_of_LSeries_nonneg {a : ℕ → ℂ} {F : ℂ → ℂ} {y₀ : ℝ}
    (ha : 0 ≤ a) (ha₁ : 0 < a 1) (habsc : LSeries.abscissaOfAbsConv a ≤ 1)
    (hEq : {s : ℂ | 1 < s.re}.EqOn F (LSeries a)) (hF : Differentiable ℂ F)
    (hy₀ : F y₀ = 0) :
    False := by
  have hy₀_re : (F y₀).re ≤ 0 := by
    rw [hy₀, zero_re]
  exact not_differentiable_of_re_nonpos_of_LSeries_nonneg ha ha₁ habsc hEq hF hy₀_re

/-! ### Landau's Local Real-Axis Continuation and Unitary Prime-Power Divergence -/

private lemma logMul_iterate_apply (a : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] a) n = (Complex.log n) ^ k * a n := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ', mul_assoc]

private lemma term_logMul_iterate_eq_ofReal {a : ℕ → ℂ} (ha : 0 ≤ a) (x : ℝ) (k n : ℕ) :
    LSeries.term (LSeries.logMul^[k] a) x n =
      ofReal (if n = 0 then (0 : ℝ) else (Real.log n) ^ k * ‖a n‖ / ((n : ℝ) ^ x)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, ↓reduceIte, ofReal_zero]
  · rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, logMul_iterate_apply]
    have ha_eq_norm : a n = ofReal ‖a n‖ := by
      have hre : a n = ofReal (a n).re := Complex.eq_re_of_ofReal_le (ha n)
      have hnn : 0 ≤ (a n).re := (Complex.le_def.mp (ha n)).1
      calc
        a n = ofReal (a n).re := hre
        _ = ofReal |(a n).re| := by rw [abs_of_nonneg hnn]
        _ = ofReal ‖ofReal (a n).re‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ofReal ‖a n‖ := by rw [← hre]
    nth_rw 1 [ha_eq_norm]
    rw [← Complex.natCast_log, ofReal_div, ofReal_mul, ofReal_pow,
      ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]

private lemma norm_lseries_logMul_iterate_eq_tsum {a : ℕ → ℂ} (ha : 0 ≤ a) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) (k : ℕ) :
    ‖LSeries (LSeries.logMul^[k] a) x‖ =
      ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (Real.log n) ^ k * ‖a n‖ / ((n : ℝ) ^ x)) ∧
      Summable (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else (Real.log n) ^ k * ‖a n‖ / ((n : ℝ) ^ x)) := by
  let b : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (Real.log n) ^ k * ‖a n‖ / ((n : ℝ) ^ x)
  have hb_nonneg : ∀ n, 0 ≤ b n := by
    intro n
    dsimp only [b]
    split_ifs with hn
    · exact le_rfl
    · have _ : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have _ : 0 ≤ (n : ℝ) ^ x := Real.rpow_nonneg (Nat.cast_nonneg n) x
      positivity
  have hx_re : LSeries.abscissaOfAbsConv (LSeries.logMul^[k] a) < (x : ℂ).re := by
    simpa only [LSeries.abscissaOfAbsConv_logPowMul, ofReal_re] using hx
  have hsumC : Summable (LSeries.term (LSeries.logMul^[k] a) x) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re hx_re
  have hterm_eq : LSeries.term (LSeries.logMul^[k] a) x = fun n ↦ (b n : ℂ) := by
    ext n
    exact term_logMul_iterate_eq_ofReal ha x k n
  have hsumR : Summable b := by
    rw [hterm_eq, Complex.summable_ofReal] at hsumC
    exact hsumC
  have hL_eq : LSeries (LSeries.logMul^[k] a) x = ((∑' n, b n : ℝ) : ℂ) := by
    rw [LSeries, hterm_eq, Complex.ofReal_tsum]
  refine ⟨?_, hsumR⟩
  rw [hL_eq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hb_nonneg)]

/-- Internal Landau step requiring agreement only along the real ray `(σ₀, ∞)`. -/
private lemma landau_abscissa_step_of_eqOn_Ioi {a : ℕ → ℂ} {F : ℂ → ℂ} {σ₀ : ℝ}
    (ha : 0 ≤ a) (habsc : LSeries.abscissaOfAbsConv a ≤ σ₀)
    (hEq : ∀ x : ℝ, σ₀ < x → F x = LSeries a x)
    (hF : AnalyticAt ℂ F σ₀) :
    ∃ ε : ℝ, 0 < ε ∧ LSeriesSummable a (σ₀ - ε) := by
  obtain ⟨R, hR_pos, hF_an_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  let δ : ℝ := R / 3
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    linarith
  let x₁ : ℝ := σ₀ + δ
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    linarith
  let y₁ : ℝ := σ₀ - ε
  have hball_sub : Metric.ball (x₁ : ℂ) (2 * δ) ⊆ Metric.ball (σ₀ : ℂ) R := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hdist_x₁ : dist (x₁ : ℂ) (σ₀ : ℂ) = δ := by
      rw [Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [x₁]
      rw [add_sub_cancel_left, abs_of_pos hδ_pos]
    have htri : dist z (σ₀ : ℂ) ≤ dist z (x₁ : ℂ) + dist (x₁ : ℂ) (σ₀ : ℂ) :=
      dist_triangle z (x₁ : ℂ) (σ₀ : ℂ)
    have h3δ : 2 * δ + δ = R := by
      dsimp only [δ]
      ring
    linarith
  have hF_diff_ball : DifferentiableOn ℂ F (Metric.ball (x₁ : ℂ) (2 * δ)) := by
    intro z hz
    exact (hF_an_ball z (hball_sub hz)).differentiableAt.differentiableWithinAt
  have hy₁_mem : (y₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) (2 * δ) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : y₁ - x₁ = -(3 * δ / 2) := by
      dsimp only [y₁, x₁, ε]
      ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    linarith
  have htaylor :
      HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((y₁ : ℂ) - x₁) ^ k • iteratedDeriv k F x₁)
        (F y₁) :=
    Complex.hasSum_taylorSeries_on_ball hF_diff_ball hy₁_mem
  have htaylor_norm :
      Summable (fun k : ℕ ↦
        ‖(k.factorial : ℂ)⁻¹ • ((y₁ : ℂ) - x₁) ^ k • iteratedDeriv k F x₁‖) :=
    summable_norm_iff.mpr htaylor.summable
  have hx₁_gt : σ₀ < x₁ := by
    dsimp only [x₁]
    linarith
  have hx₁_absc : LSeries.abscissaOfAbsConv a < x₁ :=
    habsc.trans_lt (mod_cast hx₁_gt)
  have hx₁_absc_re : LSeries.abscissaOfAbsConv a < (x₁ : ℂ).re := by
    simpa only [ofReal_re] using hx₁_absc
  have hF_an_x₁ : AnalyticAt ℂ F x₁ := by
    refine hF_an_ball x₁ ?_
    rw [Metric.mem_ball, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [x₁, δ]
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have hL_an_x₁ : AnalyticAt ℂ (LSeries a) x₁ :=
    LSeries_analyticOnNhd a x₁ hx₁_absc_re
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₁ : ℂ), F z = LSeries a z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, hx₁_V, hVU⟩ := hU
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open (x₁ : ℂ) hx₁_V
    let x₂ : ℝ := x₁ + r / 2
    have hx₂_mem_V : (x₂ : ℂ) ∈ V := by
      refine hr_ball ?_
      rw [Metric.mem_ball, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [x₂]
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    have hx₂_ne : (x₂ : ℂ) ≠ (x₁ : ℂ) := by
      intro h
      have h' : x₂ = x₁ := Complex.ofReal_injective h
      dsimp only [x₂] at h'
      linarith
    refine ⟨(x₂ : ℂ), hVU ⟨hx₂_mem_V, hx₂_ne⟩, hEq x₂ ?_⟩
    dsimp only [x₂]
    linarith
  have hev : F =ᶠ[𝓝 (x₁ : ℂ)] LSeries a :=
    (hF_an_x₁.frequently_eq_iff_eventually_eq hL_an_x₁).mp hfreq
  let Δ : ℝ := x₁ - y₁
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ, x₁, y₁, ε]
    linarith
  let termR : ℕ → ℕ → ℝ := fun k n ↦
    if n = 0 then 0
    else (k.factorial : ℝ)⁻¹ * Δ ^ k * ((Real.log n) ^ k * ‖a n‖ / ((n : ℝ) ^ x₁))
  have htermR_nonneg : ∀ k n, 0 ≤ termR k n := by
    intro k n
    dsimp only [termR]
    split_ifs with hn
    · exact le_rfl
    · have _ : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have _ : 0 ≤ (n : ℝ) ^ x₁ := Real.rpow_nonneg (Nat.cast_nonneg n) x₁
      positivity
  let termENN : ℕ → ℕ → ℝ≥0∞ := fun k n ↦ ENNReal.ofReal (termR k n)
  have hcoe_nnNorm : ∀ z : ℂ, (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
    intro z
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  have houter_eq : ∀ k : ℕ,
      (‖(k.factorial : ℂ)⁻¹ • ((y₁ : ℂ) - x₁) ^ k • iteratedDeriv k F x₁‖₊ : ℝ≥0∞) =
        ∑' n : ℕ, termENN k n := by
    intro k
    have hderiv_eq : iteratedDeriv k F x₁ = iteratedDeriv k (LSeries a) x₁ :=
      hev.iteratedDeriv_eq k
    obtain ⟨hnormL, hsum_b⟩ := norm_lseries_logMul_iterate_eq_tsum ha hx₁_absc k
    have hnorm_term :
        ‖(k.factorial : ℂ)⁻¹ • ((y₁ : ℂ) - x₁) ^ k • iteratedDeriv k F x₁‖ =
          (k.factorial : ℝ)⁻¹ * Δ ^ k *
            ∑' n : ℕ,
              (if n = 0 then (0 : ℝ) else (Real.log n) ^ k * ‖a n‖ / ((n : ℝ) ^ x₁)) := by
      rw [hderiv_eq, LSeries_iteratedDeriv k hx₁_absc_re, smul_eq_mul, smul_eq_mul,
        norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
        ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← neg_sub x₁ y₁, abs_neg,
        abs_of_pos hΔ_pos, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnormL, mul_assoc]
    have hmul_tsum :
        (k.factorial : ℝ)⁻¹ * Δ ^ k *
            (∑' n : ℕ,
              if n = 0 then (0 : ℝ) else (Real.log n) ^ k * ‖a n‖ / ((n : ℝ) ^ x₁)) =
          ∑' n : ℕ, termR k n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [termR]
      split_ifs with hn
      · ring
      · ring
    have hsum_termR : Summable (termR k) := by
      refine (hsum_b.mul_left ((k.factorial : ℝ)⁻¹ * Δ ^ k)).congr fun n ↦ ?_
      dsimp only [termR]
      split_ifs with hn
      · ring
      · ring
    rw [hcoe_nnNorm, hnorm_term, hmul_tsum]
    exact ENNReal.ofReal_tsum_of_nonneg (htermR_nonneg k) hsum_termR
  have hinner_eq : ∀ n : ℕ,
      ∑' k : ℕ, termENN k n = (‖LSeries.term a y₁ n‖₊ : ℝ≥0∞) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [termENN, termR, ↓reduceIte, ENNReal.ofReal_zero, tsum_zero,
        LSeries.term_zero, nnNorm_zero, ENNReal.coe_zero]
    · have hexp :
          HasSum (fun k : ℕ ↦ (Δ * Real.log n) ^ k / (k.factorial : ℝ))
            (Real.exp (Δ * Real.log n)) := by
        simpa only [Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (Δ * Real.log n)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hexp_rpow : Real.exp (Δ * Real.log n) = (n : ℝ) ^ Δ := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      have htermR_rw : ∀ k : ℕ,
          termR k n =
            (‖a n‖ / ((n : ℝ) ^ x₁)) * ((Δ * Real.log n) ^ k / (k.factorial : ℝ)) := by
        intro k
        dsimp only [termR]
        rw [ite_eq_right hn]
        ring
      have hhasSum_n : HasSum (fun k : ℕ ↦ termR k n) ‖LSeries.term a y₁ n‖ := by
        have h1 :
            HasSum (fun k : ℕ ↦ termR k n) ((‖a n‖ / ((n : ℝ) ^ x₁)) * ((n : ℝ) ^ Δ)) := by
          simpa only [← htermR_rw, hexp_rpow] using hexp.mul_left (‖a n‖ / ((n : ℝ) ^ x₁))
        have h2 : (‖a n‖ / ((n : ℝ) ^ x₁)) * ((n : ℝ) ^ Δ) = ‖LSeries.term a y₁ n‖ := by
          rw [LSeries.norm_term_eq, ite_eq_right hn, ofReal_re]
          have hrpow_eq : (n : ℝ) ^ x₁ = (n : ℝ) ^ y₁ * (n : ℝ) ^ Δ := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            dsimp only [Δ]
            ring
          have hΔ_ne : (n : ℝ) ^ Δ ≠ 0 := (Real.rpow_pos_of_pos hn_pos Δ).ne'
          have hy_ne : (n : ℝ) ^ y₁ ≠ 0 := (Real.rpow_pos_of_pos hn_pos y₁).ne'
          rw [hrpow_eq]
          field_simp
        rwa [h2] at h1
      rw [hcoe_nnNorm, ← hhasSum_n.tsum_eq]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ htermR_nonneg k n) hhasSum_n.summable).symm
  have htotal_ne_top :
      (∑' k : ℕ, (‖(k.factorial : ℂ)⁻¹ • ((y₁ : ℂ) - x₁) ^ k • iteratedDeriv k F x₁‖₊ : ℝ≥0∞)) ≠
        ⊤ := by
    rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    exact htaylor_norm
  have hy₁_ne_top : (∑' n : ℕ, (‖LSeries.term a y₁ n‖₊ : ℝ≥0∞)) ≠ ⊤ := by
    have hcomm :
        (∑' n : ℕ, (‖LSeries.term a y₁ n‖₊ : ℝ≥0∞)) =
          ∑' k : ℕ,
            (‖(k.factorial : ℂ)⁻¹ • ((y₁ : ℂ) - x₁) ^ k • iteratedDeriv k F x₁‖₊ : ℝ≥0∞) := by
      simp_rw [← hinner_eq, houter_eq]
      exact tsum_comm
    rwa [hcomm]
  have hy₁_sum_nn : Summable (fun n : ℕ ↦ ‖LSeries.term a y₁ n‖₊) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hy₁_ne_top
  refine ⟨ε, hε_pos, ?_⟩
  rw [LSeriesSummable, ← ofReal_sub, ← summable_norm_iff]
  exact NNReal.summable_coe.mpr hy₁_sum_nn

/-- **Landau's Local Real-Axis Continuation Lemma**: if `0 ≤ a`, `LSeries.abscissaOfAbsConv a ≤ σ₀`,
`{s | σ₀ < s.re}.EqOn F (LSeries a)`, and `F` is complex analytic at `σ₀`, then there exists
`ε > 0` such that `LSeriesSummable a (σ₀ - ε)`. -/
theorem landau_abscissa_step {a : ℕ → ℂ} {F : ℂ → ℂ} {σ₀ : ℝ}
    (ha : 0 ≤ a) (habsc : LSeries.abscissaOfAbsConv a ≤ σ₀)
    (hEq : {s : ℂ | σ₀ < s.re}.EqOn F (LSeries a))
    (hF : AnalyticAt ℂ F σ₀) :
    ∃ ε : ℝ, 0 < ε ∧ LSeriesSummable a (σ₀ - ε) := by
  refine landau_abscissa_step_of_eqOn_Ioi ha habsc (fun x hx ↦ ?_) hF
  refine hEq ?_
  simpa only [mem_ofPred_eq, ofReal_re] using hx

/-- Under the hypotheses of `landau_abscissa_step`, the abscissa of absolute convergence satisfies
the strict inequality `LSeries.abscissaOfAbsConv a < σ₀`. -/
theorem abscissaOfAbsConv_lt_of_analyticAt {a : ℕ → ℂ} {F : ℂ → ℂ} {σ₀ : ℝ}
    (ha : 0 ≤ a) (habsc : LSeries.abscissaOfAbsConv a ≤ σ₀)
    (hEq : {s : ℂ | σ₀ < s.re}.EqOn F (LSeries a))
    (hF : AnalyticAt ℂ F σ₀) :
    LSeries.abscissaOfAbsConv a < σ₀ := by
  obtain ⟨ε, hε, hsum⟩ := landau_abscissa_step ha habsc hEq hF
  have hle : LSeries.abscissaOfAbsConv a ≤ ((σ₀ - ε : ℝ) : EReal) := by
    have h1 := hsum.abscissaOfAbsConv_le
    rwa [sub_re, ofReal_re, ofReal_re] at h1
  have hlt : ((σ₀ - ε : ℝ) : EReal) < (σ₀ : EReal) := by
    exact mod_cast sub_lt_self σ₀ hε
  exact hle.trans_lt hlt

/-- **Compact Real-Interval Continuation**: if `0 ≤ a`, `LSeries.abscissaOfAbsConv a ≤ 1`,
`{s | 1 < s.re}.EqOn F (LSeries a)`, and `F` is complex analytic at every real point of
`[σ_low, 1]`, then `LSeriesSummable a σ_low`. -/
theorem lseriesSummable_of_analyticOn_Icc {a : ℕ → ℂ} {F : ℂ → ℂ} {σ_low : ℝ}
    (ha : 0 ≤ a) (habsc : LSeries.abscissaOfAbsConv a ≤ 1)
    (hEq : {s : ℂ | 1 < s.re}.EqOn F (LSeries a))
    (hAn : ∀ x ∈ Set.Icc σ_low 1, AnalyticAt ℂ F x) :
    LSeriesSummable a σ_low := by
  rcases lt_or_ge 1 σ_low with hgt | hle
  · refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [ofReal_re]
    exact habsc.trans_lt (mod_cast hgt)
  · let B : Set ℝ := {x : ℝ | σ_low ≤ x ∧ LSeries.abscissaOfAbsConv a ≤ x}
    have hB_nonempty : B.Nonempty := ⟨1, hle, mod_cast habsc⟩
    have hB_bdd : BddBelow B := ⟨σ_low, fun x hx ↦ hx.1⟩
    let σ₀ : ℝ := sInf B
    have hσ₀_low : σ_low ≤ σ₀ := le_csInf hB_nonempty fun x hx ↦ hx.1
    have hσ₀_one : σ₀ ≤ 1 := csInf_le hB_bdd ⟨hle, mod_cast habsc⟩
    have hσ₀_absc : LSeries.abscissaOfAbsConv a ≤ σ₀ := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
      obtain ⟨x, hxB, hxy⟩ := exists_lt_of_csInf_lt hB_nonempty hy
      refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
      rw [ofReal_re]
      exact hxB.2.trans_lt (mod_cast hxy)
    let U : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Ioi σ₀
    have hU_pre : IsPreconnected U :=
      isPreconnected_Ioi.image ((↑) : ℝ → ℂ) continuous_ofReal.continuousOn
    have hF_U : AnalyticOnNhd ℂ F U := by
      rintro z ⟨t, ht, rfl⟩
      rcases le_or_gt t 1 with ht1 | ht1
      · exact hAn t ⟨hσ₀_low.trans (mem_Ioi.mp ht).le, ht1⟩
      · have hopen : IsOpen {s : ℂ | 1 < s.re} :=
          continuous_re.isOpen_preimage _ isOpen_Ioi
        have ht_mem : (t : ℂ) ∈ {s : ℂ | 1 < s.re} := by
          simpa only [mem_ofPred_eq, ofReal_re] using ht1
        have hL_an : AnalyticAt ℂ (LSeries a) t := by
          refine LSeries_analyticOnNhd a t ?_
          change LSeries.abscissaOfAbsConv a < (t : ℂ).re
          rw [ofReal_re]
          exact habsc.trans_lt (mod_cast ht1)
        refine hL_an.congr ?_
        filter_upwards [hopen.mem_nhds ht_mem] with w hw
        exact (hEq hw).symm
    have hL_U : AnalyticOnNhd ℂ (LSeries a) U := by
      rintro z ⟨t, ht, rfl⟩
      refine LSeries_analyticOnNhd a t ?_
      change LSeries.abscissaOfAbsConv a < (t : ℂ).re
      rw [ofReal_re]
      exact hσ₀_absc.trans_lt (mod_cast mem_Ioi.mp ht)
    have h2_mem_U : (2 : ℂ) ∈ U := ⟨2, mem_Ioi.mpr (by linarith), by norm_cast⟩
    have h2_ev : F =ᶠ[𝓝 (2 : ℂ)] LSeries a := by
      have hopen : IsOpen {s : ℂ | 1 < s.re} :=
        continuous_re.isOpen_preimage _ isOpen_Ioi
      have h2_in : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
        simp only [mem_ofPred_eq]
        norm_num
      filter_upwards [hopen.mem_nhds h2_in] with w hw
      exact hEq hw
    have hEq_U : EqOn F (LSeries a) U :=
      hF_U.eqOn_of_preconnected_of_eventuallyEq hL_U hU_pre h2_mem_U h2_ev
    have hEq_ray : ∀ t : ℝ, σ₀ < t → F t = LSeries a t :=
      fun t ht ↦ hEq_U ⟨t, ht, rfl⟩
    have hF_σ₀ : AnalyticAt ℂ F σ₀ := hAn σ₀ ⟨hσ₀_low, hσ₀_one⟩
    obtain ⟨ε, hε_pos, hsum_ε⟩ :=
      landau_abscissa_step_of_eqOn_Ioi ha hσ₀_absc hEq_ray hF_σ₀
    rcases le_or_gt σ_low (σ₀ - ε) with hbad | hgood
    · exfalso
      have hmemB : σ₀ - ε ∈ B := by
        refine ⟨hbad, ?_⟩
        have h1 := hsum_ε.abscissaOfAbsConv_le
        rwa [sub_re, ofReal_re, ofReal_re] at h1
      have hle_inf : σ₀ ≤ σ₀ - ε := csInf_le hB_bdd hmemB
      linarith
    · refine hsum_ε.of_re_le_re ?_
      rw [sub_re, ofReal_re, ofReal_re, ofReal_re]
      exact hgood.le

/-- **Unitary Prime-Power Reciprocal-Polynomial Divergence at `s = 0`**: if `p₀` is prime and the
prime-power generating series `∑ k, a (p₀ ^ k) X^k` satisfies `P(X) * ∑ k, a (p₀ ^ k) X^k = 1`
in `PowerSeries ℂ` for a polynomial `P` with a real root `t₀ ∈ (0, 1]`, then
`¬ LSeriesSummable a 0`. -/
lemma not_lseriesSummable_zero_of_prime_pow_pole {a : ℕ → ℂ} {p₀ : ℕ} {P : Polynomial ℂ}
    {t₀ : ℝ} (hp₀ : p₀.Prime)
    (hPS : (P : PowerSeries ℂ) * PowerSeries.mk (fun k ↦ a (p₀ ^ k)) = 1)
    (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1) (hroot : P.eval (t₀ : ℂ) = 0) :
    ¬ LSeriesSummable a 0 := by
  intro hsum0
  have hinj : Function.Injective (fun k : ℕ ↦ p₀ ^ k) :=
    Nat.pow_right_injective hp₀.two_le
  have hsum_pow_term : Summable (fun k : ℕ ↦ LSeries.term a 0 (p₀ ^ k)) :=
    hsum0.comp_injective hinj
  have hsum_ap : Summable (fun k : ℕ ↦ ‖a (p₀ ^ k)‖) := by
    refine (summable_norm_iff.mpr hsum_pow_term).congr fun k ↦ ?_
    have hp_ne : p₀ ^ k ≠ 0 := pow_ne_zero k hp₀.ne_zero
    rw [LSeries.term_of_ne_zero hp_ne, cpow_zero, div_one]
  let z : ℂ := (t₀ : ℂ)
  have hz_norm : ‖z‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀.1]
    exact ht₀.2
  let f : ℕ → ℂ := fun i ↦ P.coeff i * z ^ i
  let g : ℕ → ℂ := fun j ↦ a (p₀ ^ j) * z ^ j
  have hf_norm : Summable (fun i ↦ ‖f i‖) := by
    refine summable_of_ne_finset_zero (s := P.support) fun i hi ↦ ?_
    dsimp only [f]
    rw [Polynomial.notMem_support_iff.mp hi, zero_mul, norm_zero]
  have hg_norm : Summable (fun j ↦ ‖g j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hsum_ap
    dsimp only [g]
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz_norm)
  have hf_tsum : ∑' i : ℕ, f i = 0 := by
    have hfin : ∑' i : ℕ, f i = ∑ i ∈ P.support, P.coeff i * z ^ i := by
      refine tsum_eq_sum fun i hi ↦ ?_
      dsimp only [f]
      rw [Polynomial.notMem_support_iff.mp hi, zero_mul]
    have hroot_sum : ∑ i ∈ P.support, P.coeff i * z ^ i = 0 := by
      have hr : P.eval z = 0 := hroot
      rwa [Polynomial.eval_eq_sum, Polynomial.sum_def] at hr
    rw [hfin, hroot_sum]
  have hcauchy :
      (∑' i : ℕ, f i) * (∑' j : ℕ, g j) =
        ∑' m : ℕ, ∑ kl ∈ Finset.antidiagonal m, f kl.1 * g kl.2 :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  have hanti : ∀ m : ℕ,
      ∑ kl ∈ Finset.antidiagonal m, f kl.1 * g kl.2 = if m = 0 then (1 : ℂ) else 0 := by
    intro m
    have hcoeff := congr_arg (PowerSeries.coeff m) hPS
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hcoeff
    have hrew :
        ∑ kl ∈ Finset.antidiagonal m, f kl.1 * g kl.2 =
          (∑ kl ∈ Finset.antidiagonal m, P.coeff kl.1 * a (p₀ ^ kl.2)) * z ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      dsimp only [f, g]
      have hsum_idx : kl.1 + kl.2 = m := Finset.mem_antidiagonal.mp hkl
      rw [← hsum_idx, pow_add]
      ring
    have hcoeff' :
        ∑ kl ∈ Finset.antidiagonal m, P.coeff kl.1 * a (p₀ ^ kl.2) =
          if m = 0 then (1 : ℂ) else 0 := by
      simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mk] using hcoeff
    rw [hrew, hcoeff']
    split_ifs with hm
    · rw [hm, pow_zero, mul_one]
    · rw [zero_mul]
  rw [hf_tsum, zero_mul] at hcauchy
  simp_rw [hanti] at hcauchy
  rw [tsum_ite_eq] at hcauchy
  exact zero_ne_one hcauchy

/-- If `0 ≤ a`, `LSeries.abscissaOfAbsConv a ≤ 1`, `{s | 1 < s.re}.EqOn F (LSeries a)`, and at some
prime `p₀` the prime-power series satisfies `P(X) * ∑ k, a (p₀ ^ k) X^k = 1` with `P(t₀) = 0` for
`t₀ ∈ (0, 1]`, then `F` cannot be complex analytic at every real point of `[0, 1]`. -/
theorem not_analyticOn_Icc_zero_one_of_prime_pow_pole {a : ℕ → ℂ} {F : ℂ → ℂ} {p₀ : ℕ}
    {P : Polynomial ℂ} {t₀ : ℝ}
    (ha : 0 ≤ a) (habsc : LSeries.abscissaOfAbsConv a ≤ 1)
    (hEq : {s : ℂ | 1 < s.re}.EqOn F (LSeries a))
    (hp₀ : p₀.Prime)
    (hPS : (P : PowerSeries ℂ) * PowerSeries.mk (fun k ↦ a (p₀ ^ k)) = 1)
    (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1) (hroot : P.eval (t₀ : ℂ) = 0) :
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ F x := by
  intro hAn
  have hsum0 : LSeriesSummable a (0 : ℝ) :=
    lseriesSummable_of_analyticOn_Icc ha habsc hEq hAn
  rw [ofReal_zero] at hsum0
  exact not_lseriesSummable_zero_of_prime_pow_pole hp₀ hPS ht₀ hroot hsum0

/-- **Boundary Singularity at `s = 1` from Unitary Prime-Power Pole**: under the hypotheses of
`not_analyticOn_Icc_zero_one_of_prime_pow_pole`, if `F` is complex analytic at every real point of
`[0, 1)`, then `F` is not complex analytic at `s = 1`. -/
theorem not_analyticAt_one_of_prime_pow_pole {a : ℕ → ℂ} {F : ℂ → ℂ} {p₀ : ℕ}
    {P : Polynomial ℂ} {t₀ : ℝ}
    (ha : 0 ≤ a) (habsc : LSeries.abscissaOfAbsConv a ≤ 1)
    (hEq : {s : ℂ | 1 < s.re}.EqOn F (LSeries a))
    (hIco : ∀ x ∈ Set.Ico (0 : ℝ) 1, AnalyticAt ℂ F x)
    (hp₀ : p₀.Prime)
    (hPS : (P : PowerSeries ℂ) * PowerSeries.mk (fun k ↦ a (p₀ ^ k)) = 1)
    (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1) (hroot : P.eval (t₀ : ℂ) = 0) :
    ¬ AnalyticAt ℂ F 1 := by
  intro hAn1
  refine not_analyticOn_Icc_zero_one_of_prime_pow_pole ha habsc hEq hp₀ hPS ht₀ hroot ?_
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simpa only [ofReal_one] using hAn1
  · exact hIco x ⟨hx.1, hlt⟩

/-! ### Classical Riemann Zeta Witness and Alternating Dirichlet Eta Sharpness -/

/-- Dirichlet coefficient sequence of the Riemann zeta function (`0` at `0`, `1` for `n ≥ 1`). -/
@[expose]
def zetaCoeff (n : ℕ) : ℂ := if n = 0 then 0 else 1

/-- Definitional unfolding of `zetaCoeff`. -/
theorem zetaCoeff_def (n : ℕ) : zetaCoeff n = if n = 0 then 0 else 1 := rfl

/-- `zetaCoeff` vanishes at `0`. -/
@[simp]
theorem zetaCoeff_zero : zetaCoeff 0 = 0 := rfl

/-- `zetaCoeff` takes the value `1` on every positive integer `n + 1`. -/
@[simp]
theorem zetaCoeff_succ (n : ℕ) : zetaCoeff (n + 1) = 1 := rfl

/-- Alternating Dirichlet eta coefficient sequence `a_n = (-1)^(n + 1)`. -/
@[expose]
def altEtaCoeff (n : ℕ) : ℂ := (-1 : ℂ) ^ (n + 1)

/-- Definitional unfolding of `altEtaCoeff`. -/
theorem altEtaCoeff_def (n : ℕ) : altEtaCoeff n = (-1 : ℂ) ^ (n + 1) := rfl

/-- Leading coefficient `altEtaCoeff 1 = 1`. -/
@[simp]
theorem altEtaCoeff_one : altEtaCoeff 1 = 1 := by
  dsimp only [altEtaCoeff]
  norm_num

/-- Entire analytic continuation of the alternating Dirichlet eta function, constructed as the
periodic congruence `L`-function modulo `2` of `0 ↦ -1, 1 ↦ 1`. -/
@[expose]
noncomputable def dirichletEta (s : ℂ) : ℂ :=
  ZMod.LFunction (fun j : ZMod 2 ↦ if j = 0 then -1 else 1) s

/-- Definitional unfolding of `dirichletEta`. -/
theorem dirichletEta_def (s : ℂ) :
    dirichletEta s = ZMod.LFunction (fun j : ZMod 2 ↦ if j = 0 then -1 else 1) s := rfl

/-- `riemannZeta` is meromorphic at `s = 1`. -/
theorem meromorphicAt_riemannZeta_one : MeromorphicAt riemannZeta 1 := by
  have h1 : MeromorphicAt (fun s : ℂ ↦ (s - 1)⁻¹ * riemannZeta₁ s) 1 := by
    refine MeromorphicAt.mul ?_ (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt
    exact (AnalyticAt.sub analyticAt_id analyticAt_const).meromorphicAt.inv
  refine h1.congr ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (riemannZeta_eq_inv_sub_mul hs).symm

/-- `riemannZeta` has a simple pole (`meromorphicOrderAt = -1`) at `s = 1`. -/
theorem meromorphicOrderAt_riemannZeta_one :
    meromorphicOrderAt riemannZeta 1 = -1 := by
  rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl]
  rw [meromorphicOrderAt_eq_int_iff meromorphicAt_riemannZeta_one]
  refine ⟨riemannZeta₁, differentiable_riemannZeta₁.analyticAt 1, ?_, ?_⟩
  · rw [riemannZeta₁_one]
    exact one_ne_zero
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [zpow_neg_one, smul_eq_mul]
    exact riemannZeta_eq_inv_sub_mul hs

/-- Concrete classical witness: `zetaCoeff` and `riemannZeta` satisfy all hypotheses of the
Landau positivity and prime-power pole theorems while failing `AnalyticAt ℂ riemannZeta 1`. -/
private theorem riemannZeta_landau_witness :
    0 ≤ zetaCoeff ∧
      zetaCoeff 1 = 1 ∧
      LSeries.abscissaOfAbsConv zetaCoeff = 1 ∧
      {s : ℂ | 1 < s.re}.EqOn riemannZeta (LSeries zetaCoeff) ∧
      ((1 - Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
          PowerSeries.mk (fun k ↦ zetaCoeff (2 ^ k)) = 1 ∧
      ¬ AnalyticAt ℂ riemannZeta 1 := by
  have hcongr1 : ∀ {n : ℕ}, n ≠ 0 → zetaCoeff n = (1 : ℕ → ℂ) n := by
    intro n hn
    simp only [zetaCoeff, ite_eq_right hn, Pi.one_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only [zetaCoeff]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  · simp only [zetaCoeff, one_ne_zero, ↓reduceIte]
  · rw [LSeries.abscissaOfAbsConv_congr hcongr1, LSeries.abscissaOfAbsConv_one]
  · intro s hs
    rw [LSeries_congr hcongr1 s]
    exact (LSeries_one_eq_riemannZeta hs).symm
  · rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul]
    ext m
    rw [map_sub, PowerSeries.coeff_one]
    rcases m with _ | m
    · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, pow_zero, zetaCoeff,
        ite_eq_right one_ne_zero, sub_zero, ite_eq_left rfl]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        zetaCoeff, zetaCoeff, ite_eq_right (pow_ne_zero _ two_ne_zero),
        ite_eq_right (pow_ne_zero _ two_ne_zero), sub_self, ite_eq_right (Nat.succ_ne_zero m)]
  · intro hAn
    have hnonneg : 0 ≤ meromorphicOrderAt riemannZeta 1 := hAn.meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_riemannZeta_one] at hnonneg
    have hbad : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp hnonneg
    omega

private lemma lseriesSummable_altEtaCoeff_iff {s : ℂ} :
    LSeriesSummable altEtaCoeff s ↔ 1 < s.re := by
  have hnorm_eq : ∀ n : ℕ, ‖LSeries.term altEtaCoeff s n‖ = ‖LSeries.term 1 s n‖ := by
    intro n
    simp only [LSeries.norm_term_eq, altEtaCoeff, norm_pow, norm_neg, norm_one, one_pow,
      Pi.one_apply]
  rw [← LSeriesSummable_one_iff, LSeriesSummable, LSeriesSummable]
  exact (summable_norm_iff.symm.trans (summable_congr hnorm_eq)).trans summable_norm_iff

/-- The abscissa of absolute convergence of `altEtaCoeff` is `1`. -/
theorem abscissaOfAbsConv_altEtaCoeff :
    LSeries.abscissaOfAbsConv altEtaCoeff = 1 := by
  have hset : {x : ℝ | LSeriesSummable altEtaCoeff x} = Set.Ioi 1 := by
    ext x
    simp only [mem_ofPred_eq, lseriesSummable_altEtaCoeff_iff, ofReal_re, mem_Ioi]
  rw [LSeries.abscissaOfAbsConv, hset, EReal.image_coe_Ioi]
  simpa using csInf_Ioo (EReal.coe_lt_top 1)

private lemma altModTwo_natCast (n : ℕ) :
    (if (n : ZMod 2) = 0 then (-1 : ℂ) else 1) = altEtaCoeff n := by
  have htwo0 : (2 : ZMod 2) = 0 := rfl
  dsimp only [altEtaCoeff]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hz : ((k + k : ℕ) : ZMod 2) = 0 := by
      rw [← two_mul, Nat.cast_mul, Nat.cast_two, htwo0, zero_mul]
    rw [hz, ite_eq_left rfl, ← two_mul, pow_add, pow_mul]
    norm_num
  · have hz1 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_two, htwo0, zero_mul, zero_add, Nat.cast_one]
    have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    rw [hz1, ite_eq_right h10, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
    norm_num

private lemma dirichletEta_eq_lseries_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    dirichletEta s = LSeries altEtaCoeff s := by
  rw [dirichletEta, ZMod.LFunction_eq_LSeries _ hs]
  exact LSeries_congr (fun {_} _ ↦ altModTwo_natCast _) s

private lemma zmodTwo_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
  ext x
  refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ x⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  have hcases : x.val = 0 ∨ x.val = 1 := by
    have := ZMod.val_lt x
    omega
  rcases hcases with h0 | h1
  · left
    rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
  · right
    rw [← ZMod.natCast_zmod_val x, h1, Nat.cast_one]

private lemma differentiable_dirichletEta : Differentiable ℂ dirichletEta := by
  refine ZMod.differentiable_LFunction_of_sum_zero ?_
  have h01 : (0 : ZMod 2) ≠ 1 := zero_ne_one
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  rw [zmodTwo_univ, Finset.sum_pair h01, ite_eq_left rfl, ite_eq_right h10]
  ring

/-- Classical Euler-factor relation `dirichletEta s = (1 - 2^(1 - s)) * riemannZeta s` away from
`s = 1`. -/
theorem dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) 1)
      |>.isPreconnected
  have h2_mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [mem_compl_singleton_iff]
    norm_num
  have hAn_lhs : AnalyticOnNhd ℂ dirichletEta ({1}ᶜ : Set ℂ) :=
    fun z _ ↦ differentiable_dirichletEta.analyticAt z
  have hAn_rhs :
      AnalyticOnNhd ℂ (fun z ↦ (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_compl_singleton
    refine DifferentiableWithinAt.mul ?_ (differentiableAt_riemannZeta hz).differentiableWithinAt
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.sub (differentiableAt_const 1) ?_
    exact (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).const_cpow
      (Or.inl two_ne_zero)
  have hev_two :
      dirichletEta =ᶠ[𝓝 (2 : ℂ)] fun z ↦ (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have h2_in : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [mem_ofPred_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2_in] with z hz
    have hsum1 : Summable (LSeries.term 1 z) := LSeriesSummable_one_iff.mpr hz
    have hsum_eta : Summable (LSeries.term altEtaCoeff z) :=
      lseriesSummable_altEtaCoeff_iff.mpr hz
    have hdiff_tsum :
        LSeries 1 z - LSeries altEtaCoeff z =
          ∑' n : ℕ, (LSeries.term 1 z n - LSeries.term altEtaCoeff z n) := by
      rw [LSeries, LSeries, ← hsum1.tsum_sub hsum_eta]
    have hres := Nat.sumByResidueClasses (hsum1.sub hsum_eta) 2
    rw [zmodTwo_univ, Finset.sum_pair (zero_ne_one (α := ZMod 2))] at hres
    have hodd_zero :
        ∑' m : ℕ,
            (LSeries.term 1 z ((1 : ZMod 2).val + 2 * m) -
              LSeries.term altEtaCoeff z ((1 : ZMod 2).val + 2 * m)) = 0 := by
      have hterm0 : ∀ m : ℕ,
          LSeries.term 1 z ((1 : ZMod 2).val + 2 * m) -
            LSeries.term altEtaCoeff z ((1 : ZMod 2).val + 2 * m) = 0 := by
        intro m
        have hval1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
        rw [hval1]
        have hne0 : 1 + 2 * m ≠ 0 := by omega
        rw [LSeries.term_of_ne_zero hne0, LSeries.term_of_ne_zero hne0, Pi.one_apply,
          altEtaCoeff, show 1 + 2 * m + 1 = 2 * (m + 1) by ring, pow_mul]
        norm_num
      simp_rw [hterm0, tsum_zero]
    have heven_eq :
        ∑' m : ℕ,
            (LSeries.term 1 z ((0 : ZMod 2).val + 2 * m) -
              LSeries.term altEtaCoeff z ((0 : ZMod 2).val + 2 * m)) =
          (2 : ℂ) ^ (1 - z) * LSeries 1 z := by
      rw [ZMod.val_zero, LSeries, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [zero_add]
      rcases eq_or_ne m 0 with rfl | hm
      · simp only [mul_zero, LSeries.term_zero, sub_self]
      · have h2m : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
        rw [LSeries.term_of_ne_zero h2m, LSeries.term_of_ne_zero h2m,
          LSeries.term_of_ne_zero hm]
        simp only [Pi.one_apply, altEtaCoeff]
        rw [pow_add, pow_mul]
        have hpow_neg : (-1 : ℂ) ^ 2 = 1 := by norm_num
        rw [hpow_neg, one_pow, one_mul, pow_one]
        have hcpow_mul : ((2 * m : ℕ) : ℂ) ^ z = (2 : ℂ) ^ z * (m : ℂ) ^ z := by
          rw [Nat.cast_mul, Nat.cast_two, ← ofReal_ofNat, ← ofReal_natCast,
            mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg m)]
        have h2_cpow : (2 : ℂ) ^ (1 - z) = 2 / (2 : ℂ) ^ z := by
          rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one, cpow_neg, div_eq_mul_inv]
        have h2z_ne : (2 : ℂ) ^ z ≠ 0 :=
          cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
        have hmz_ne : (m : ℂ) ^ z ≠ 0 :=
          cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hm))
        rw [hcpow_mul, h2_cpow]
        field_simp
        ring
    rw [dirichletEta_eq_lseries_of_one_lt_re hz, ← LSeries_one_eq_riemannZeta hz]
    have hcomb : LSeries 1 z - LSeries altEtaCoeff z = (2 : ℂ) ^ (1 - z) * LSeries 1 z := by
      rw [hdiff_tsum, hres, hodd_zero, add_zero, heven_eq]
    linear_combination -hcomb
  exact hAn_lhs.eqOn_of_preconnected_of_eventuallyEq hAn_rhs hpc h2_mem hev_two hs

/-- Despite `dirichletEta` being analytic at `s = 1`, `altEtaCoeff` fails absolute summability at
`1 - ε` for every `ε > 0`. -/
theorem not_exists_pos_lseriesSummable_altEtaCoeff :
    ¬ ∃ ε : ℝ, 0 < ε ∧ LSeriesSummable altEtaCoeff (1 - ε) := by
  rintro ⟨ε, hε, hsum⟩
  rw [lseriesSummable_altEtaCoeff_iff] at hsum
  have hre : ((1 : ℂ) - (ε : ℂ)).re = 1 - ε := by
    simp only [sub_re, one_re, ofReal_re]
  rw [hre] at hsum
  linarith

/-- **Sharpness Counterexample (`altEtaCoeff` & `dirichletEta`)**: dropping `0 ≤ a` allows a
Dirichlet series with `a 1 = 1` and `abscissaOfAbsConv = 1` to extend to an entire function across
`s = 1` that also vanishes at the real trivial-zero point `y₀ = -2`, demonstrating the necessity of
coefficient nonnegativity in Landau's local continuation and entire positivity theorems. -/
theorem dirichletEta_sharpness_counterexample :
    ¬ 0 ≤ altEtaCoeff ∧
      altEtaCoeff 1 = 1 ∧
      LSeries.abscissaOfAbsConv altEtaCoeff = 1 ∧
      {s : ℂ | 1 < s.re}.EqOn dirichletEta (LSeries altEtaCoeff) ∧
      Differentiable ℂ dirichletEta ∧
      dirichletEta (-2 : ℝ) = 0 := by
  refine ⟨?_, ?_, abscissaOfAbsConv_altEtaCoeff, ?_, differentiable_dirichletEta, ?_⟩
  · intro hnonneg
    have h2 : (0 : ℂ) ≤ altEtaCoeff 2 := hnonneg 2
    have h2_val : altEtaCoeff 2 = -1 := by
      dsimp only [altEtaCoeff]
      norm_num
    rw [h2_val] at h2
    have hre : (0 : ℝ) ≤ (-1 : ℂ).re := (Complex.le_def.mp h2).1
    norm_num at hre
  · dsimp only [altEtaCoeff]
    norm_num
  · intro s hs
    exact dirichletEta_eq_lseries_of_one_lt_re hs
  · have hne1 : ((-2 : ℝ) : ℂ) ≠ 1 := by norm_num
    rw [dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta hne1]
    have hzeta : riemannZeta ((-2 : ℝ) : ℂ) = 0 := by
      simpa using riemannZeta_neg_two_mul_nat_add_one 0
    rw [hzeta, mul_zero]

end PaperLib.IsobaricMultiplicityOne.LandauPole
