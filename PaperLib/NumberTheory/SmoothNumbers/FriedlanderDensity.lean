module

public import PaperLib.NumberTheory.SmoothNumbers.Asymptotics

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Smooth Integers and Friedlander's Density Function

This module defines semi-smooth positive integers
$\{1 \le n \le X : p \mid n \implies z < p \le y\}$ and develops Friedlander's continuous
semi-smooth simplex density $\sigma(u, v)$ (`Friedlander 1976`, Theorem 6(B)):
* finite sets `Nat.semiSmoothUpTo X y z` and counts `Nat.semiSmoothCount X y z` of positive integers
  $n \le X$ whose prime divisors all lie in $(z, y]$, together with inclusion into
  `Nat.smoothUpToReal` and concrete separation witnesses;
* Friedlander's iterated simplex integrals `friedlanderSimplexAux` and continuous density function
  `friedlanderSigma` on $\{(u, v) \in \mathbb{R}^2 : 1 < u < v\}$, nonnegativity, support bounds,
  closed form of the second simplex stage, and joint continuity `continuousOn_friedlanderSigma`;
* Friedlander's Dickman lower bound `exists_dickmanRho_mul_rpow_le_friedlanderSigma`: for every
  fixed $\alpha > 1$, there exist $u_0 > 2$ and $c_0 \ge 1$ such that
  $\rho(u)\, c_0^{-u} \le \sigma(u, \alpha u)$ for all $u \ge u_0$.

## Main declarations

- `Nat.semiSmoothUpTo`, `Nat.semiSmoothCount`: finite set and count of positive integers $n \le X$
  whose prime factors all satisfy $z < p \le y$
- `friedlanderSimplexAux`, `friedlanderSigma`, `continuousOn_friedlanderSigma`: Friedlander's
  semi-smooth simplex density $\sigma(u, v)$ and its continuity on $\{(u, v) : 1 < u < v\}$
- `exists_dickmanRho_mul_rpow_le_friedlanderSigma`: lower bound
  $\rho(u)\, c_0^{-u} \le \sigma(u, \alpha u)$ for $u \ge u_0(\alpha)$
-/

@[expose] public section

open Filter Finset MeasureTheory intervalIntegral
open scoped Topology

/-! ### Semi-Smooth Positive Integer Sets and Counts -/

section SemiSmoothSets

namespace Nat

/-- The finite set of $(y, z)$-semi-smooth positive integers up to $X$, consisting of all
$n \in \{1, \dots, \lfloor X \rfloor_+\}$ whose prime factors satisfy $z < p \le y$. -/
noncomputable def semiSmoothUpTo (X y z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ∀ p ∈ n.primeFactors, z < (p : ℝ) ∧ (p : ℝ) ≤ y)

/-- Explicit definition of `Nat.semiSmoothUpTo`. -/
theorem semiSmoothUpTo_def (X y z : ℝ) :
    semiSmoothUpTo X y z =
      (Finset.Icc 1 ⌊X⌋₊).filter
        (fun (n : ℕ) ↦ ∀ (p : ℕ), p ∈ n.primeFactors → z < (p : ℝ) ∧ (p : ℝ) ≤ y) :=
  rfl

/-- Counting function $\Phi(X, y, z) := |\mathrm{semiSmoothUpTo}(X, y, z)|$ of positive integers
$n \le X$ whose prime divisors all satisfy $z < p \le y$. -/
noncomputable def semiSmoothCount (X y z : ℝ) : ℕ :=
  (semiSmoothUpTo X y z).card

/-- Explicit definition of `Nat.semiSmoothCount`. -/
theorem semiSmoothCount_def (X y z : ℝ) :
    semiSmoothCount X y z = (semiSmoothUpTo X y z).card :=
  rfl

@[simp, grind =]
theorem mem_semiSmoothUpTo {X y z : ℝ} {n : ℕ} :
    n ∈ semiSmoothUpTo X y z ↔
      (1 ≤ n ∧ n ≤ ⌊X⌋₊) ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp [semiSmoothUpTo]

/-- Prime-divisor characterization of `Nat.semiSmoothUpTo X y z`. -/
theorem mem_semiSmoothUpTo_iff_prime_dvd {X y z : ℝ} {n : ℕ} :
    n ∈ semiSmoothUpTo X y z ↔
      1 ≤ n ∧ (n : ℝ) ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  rw [mem_semiSmoothUpTo]
  constructor
  · rintro ⟨⟨hn1, hnX⟩, hp⟩
    have hX0 : 0 ≤ X := by
      by_contra! hlt; rw [Nat.floor_of_nonpos hlt.le] at hnX; omega
    exact ⟨hn1, (Nat.le_floor_iff hX0).mp hnX, fun p hpr hdiv ↦
      hp p (Nat.mem_primeFactors.mpr ⟨hpr, hdiv, by omega⟩)⟩
  · rintro ⟨hn1, hnX, hp⟩
    have hX0 : 0 ≤ X := (Nat.cast_nonneg n).trans hnX
    exact ⟨⟨hn1, (Nat.le_floor_iff hX0).mpr hnX⟩, fun p hpm ↦
      hp p (Nat.prime_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpm)⟩

/-- Every $(y, z)$-semi-smooth integer up to $X$ is $y$-smooth up to $X$. -/
theorem semiSmoothUpTo_subset_smoothUpToReal (X y z : ℝ) :
    semiSmoothUpTo X y z ⊆ smoothUpToReal X y := fun _ hn ↦ by
  rw [mem_semiSmoothUpTo] at hn
  exact mem_smoothUpToReal.mpr ⟨hn.1, fun p hp ↦ (hn.2 p hp).2⟩

/-- For $1 \le X$, `1` belongs to `Nat.semiSmoothUpTo X y z`. -/
theorem one_mem_semiSmoothUpTo {X : ℝ} (hX : 1 ≤ X) (y z : ℝ) :
    1 ∈ semiSmoothUpTo X y z := by
  rw [mem_semiSmoothUpTo]
  exact ⟨⟨le_rfl, (Nat.le_floor_iff (zero_le_one.trans hX)).mpr (by norm_num [hX])⟩, by simp⟩

/-- Concrete non-vacuity witness: `15 = 3 * 5` belongs to `Nat.semiSmoothUpTo 20 5 2`, whereas
`6 = 2 * 3` does not. -/
theorem mem_and_not_mem_semiSmoothUpTo_twenty :
    15 ∈ semiSmoothUpTo 20 5 2 ∧ 6 ∉ semiSmoothUpTo 20 5 2 := by
  rw [mem_semiSmoothUpTo_iff_prime_dvd, mem_semiSmoothUpTo_iff_prime_dvd]
  refine ⟨⟨by omega, by norm_num, fun p hp hdiv ↦ ?_⟩, fun ⟨_, _, h6⟩ ↦ ?_⟩
  · have hle : p ≤ 15 := Nat.le_of_dvd (by omega) hdiv
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p <;>
      first | exact absurd hp (by decide) | exact absurd hdiv (by decide) | norm_num
  · have := (h6 2 Nat.prime_two (by decide)).1; norm_num at this

end Nat

end SemiSmoothSets

/-! ### Friedlander's Iterated Simplex Integrals and Continuous Density `σ(u, v)` -/

section FriedlanderSigma

/-- Iterated simplex kernel $I_k(u, v, s)$ for $k$-prime semi-smooth products:
$I_1(u, v, s) = (1 - s)^{-1} \mathbf{1}_{1 / v < 1 - s \le 1 / u}$, and
$I_{k + 2}(u, v, s) = \int_{1 / v}^{1 / u} t^{-1} I_{k + 1}(u, v, s + t)\,\mathrm{d}t$. -/
noncomputable def friedlanderSimplexAux : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | 1, u, v, s => if 1 / v < 1 - s ∧ 1 - s ≤ 1 / u then 1 / (1 - s) else 0
  | k + 2, u, v, s =>
      ∫ t in (1 / v)..(1 / u), (1 / t) * friedlanderSimplexAux (k + 1) u v (s + t)

@[simp, grind =]
theorem friedlanderSimplexAux_zero (u v s : ℝ) : friedlanderSimplexAux 0 u v s = 0 := rfl

@[simp, grind =]
theorem friedlanderSimplexAux_one (u v s : ℝ) :
    friedlanderSimplexAux 1 u v s =
      if 1 / v < 1 - s ∧ 1 - s ≤ 1 / u then 1 / (1 - s) else 0 := rfl

/-- Recursive integral formula for `friedlanderSimplexAux (k + 2)`. -/
theorem friedlanderSimplexAux_add_two (k : ℕ) (u v s : ℝ) :
    friedlanderSimplexAux (k + 2) u v s =
      ∫ t in (1 / v)..(1 / u), (1 / t) * friedlanderSimplexAux (k + 1) u v (s + t) := rfl

/-- Friedlander's continuous semi-smooth density $\sigma(u, v)$ on $\{(u, v) : 1 < u < v\}$,
defined by $\sigma(u, v) = \frac{1}{v} \sum_{2 \le k \le \lfloor v \rfloor_+} \frac{1}{k!}
I_k(u, v, 0)$ for $1 < u < v$ and $0$ otherwise. -/
noncomputable def friedlanderSigma (u v : ℝ) : ℝ :=
  if 1 < u ∧ u < v then
    (1 / v) * ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, (1 / (k.factorial : ℝ)) * friedlanderSimplexAux k u v 0
  else 0

/-- Explicit definition of `friedlanderSigma`. -/
theorem friedlanderSigma_def (u v : ℝ) :
    friedlanderSigma u v =
      if 1 < u ∧ u < v then
        (1 / v) * ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, (1 / (k.factorial : ℝ)) * friedlanderSimplexAux k u v 0
      else 0 := rfl

/-- Explicit formula for `friedlanderSigma u v` when `1 < u` and `u < v`. -/
theorem friedlanderSigma_of_lt {u v : ℝ} (hu : 1 < u) (huv : u < v) :
    friedlanderSigma u v = (1 / v) *
      ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, (1 / (k.factorial : ℝ)) * friedlanderSimplexAux k u v 0 := by
  simp [friedlanderSigma_def, hu, huv]

/-- `friedlanderSigma u v = 0` outside $\{(u, v) : 1 < u < v\}$. -/
theorem friedlanderSigma_eq_zero_of_not {u v : ℝ} (h : ¬ (1 < u ∧ u < v)) :
    friedlanderSigma u v = 0 := by simp [friedlanderSigma_def, h]

/-- On $1 < u < v$, `friedlanderSimplexAux k u v s` is nonnegative for all $k$ and $s$. -/
theorem friedlanderSimplexAux_nonneg (k : ℕ) {u v : ℝ} (hu : 1 < u) (huv : u < v) (s : ℝ) :
    0 ≤ friedlanderSimplexAux k u v s := by
  have hv0 : 0 < v := (zero_lt_one.trans hu).trans huv
  have huv_inv : 1 / v ≤ 1 / u := one_div_le_one_div_of_le (zero_lt_one.trans hu) huv.le
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      change 0 ≤ friedlanderSimplexAux 1 u v s
      rw [friedlanderSimplexAux_one]
      split_ifs with h
      · exact one_div_nonneg.mpr (le_trans (by positivity) h.1.le)
      · exact le_rfl
    | succ m =>
      rw [friedlanderSimplexAux_add_two]
      refine intervalIntegral.integral_nonneg huv_inv fun t ht ↦
        mul_nonneg (one_div_nonneg.mpr ?_) (ih (s + t))
      exact le_trans (by positivity) ht.1

/-- `friedlanderSigma u v` is nonnegative for all $u, v \in \mathbb{R}$. -/
theorem friedlanderSigma_nonneg (u v : ℝ) : 0 ≤ friedlanderSigma u v := by
  rw [friedlanderSigma_def]
  split_ifs with h
  · have hv0 : 0 < v := (zero_lt_one.trans h.1).trans h.2
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (by positivity) (friedlanderSimplexAux_nonneg k h.1 h.2 0))
  · exact le_rfl

/-- Support vanishing: if $1 - k / v \le s$ and $1 < u < v$, then
`friedlanderSimplexAux k u v s = 0`. -/
theorem friedlanderSimplexAux_eq_zero_of_le (k : ℕ) {u v s : ℝ} (hu : 1 < u) (huv : u < v)
    (hs : 1 - (k : ℝ) / v ≤ s) :
    friedlanderSimplexAux k u v s = 0 := by
  have huv_inv : 1 / v ≤ 1 / u := one_div_le_one_div_of_le (zero_lt_one.trans hu) huv.le
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      push_cast at hs
      change friedlanderSimplexAux 1 u v s = 0
      rw [friedlanderSimplexAux_one]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by linarith)
    | succ m =>
      rw [friedlanderSimplexAux_add_two]
      have hcongr : ∀ t ∈ Set.uIoc (1 / v) (1 / u),
          (1 / t) * friedlanderSimplexAux (m + 1) u v (s + t) = 0 := by
        intro t ht
        rw [Set.uIoc_of_le huv_inv] at ht
        have hs' : 1 - ((m + 1 : ℕ) : ℝ) / v ≤ s + t := by
          push_cast at hs ⊢
          have : 1 - ((m : ℝ) + 1 + 1) / v = 1 - ((m : ℝ) + 1) / v - 1 / v := by ring
          linarith [ht.1]
        rw [ih hs', mul_zero]
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr), intervalIntegral.integral_zero]

private noncomputable def simplexStageTwoFormula (u v s : ℝ) : ℝ :=
  let s' := min s (1 - 2 / v)
  let A := max (1 / v) (1 - s' - 1 / u)
  let B := max A (min (1 / u) (1 - s' - 1 / v))
  (1 / (1 - s')) * (Real.log (B / A) + Real.log ((1 - s' - A) / (1 - s' - B)))

private lemma intervalIntegrable_and_simplex_two {u v s : ℝ} (hu : 1 < u) (huv : u < v) :
    IntervalIntegrable (fun t : ℝ ↦ (1 / t) * friedlanderSimplexAux 1 u v (s + t))
      volume (1 / v) (1 / u) ∧
    friedlanderSimplexAux 2 u v s = simplexStageTwoFormula u v s ∧
    friedlanderSimplexAux 2 u v s =
      if max (1 / v) (1 - s - 1 / u) < min (1 / u) (1 - s - 1 / v) then
        ∫ t in (max (1 / v) (1 - s - 1 / u))..(min (1 / u) (1 - s - 1 / v)),
          1 / (t * (1 - s - t))
      else 0 := by
  have hu0 : 0 < u := zero_lt_one.trans hu; have hv0 : 0 < v := hu0.trans huv
  have huv_lt : 1 / v < 1 / u := one_div_lt_one_div_of_lt hu0 huv
  set A := max (1 / v) (1 - s - 1 / u); set B₀ := min (1 / u) (1 - s - 1 / v)
  by_cases hab : A < B₀
  · have hs_le : s ≤ 1 - 2 / v := by
      have hlt : 1 / v < 1 - s - 1 / v :=
        (le_max_left _ _).trans_lt (hab.trans_le (min_le_right _ _))
      linarith [show 2 / v = 1 / v + 1 / v by ring]
    have hA_pos : 0 < A := (one_div_pos.mpr hv0).trans_le (le_max_left _ _)
    have hB_le : B₀ ≤ 1 / u := min_le_left _ _
    have h1sB_pos : 0 < 1 - s - B₀ := by
      linarith [min_le_right (1 / u) (1 - s - 1 / v), one_div_pos.mpr hv0]
    have h1s_pos : 0 < 1 - s := by linarith
    let g : ℝ → ℝ := fun t ↦ 1 / (t * (1 - s - t))
    have hg_cont : ContinuousOn g (Set.Icc A B₀) :=
      continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun t ht ↦ mul_ne_zero (hA_pos.trans_le ht.1).ne' (by linarith [ht.2])
    have hg_ind : IntegrableOn ((Set.Ioc A B₀).indicator g) (Set.Ioc (1 / v) (1 / u)) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).integrableOn
    let E_bad : Set ℝ := {A, B₀, 1 / u}
    have hfin : E_bad.Finite := by dsimp [E_bad]; simp
    have hae_imp : ∀ᵐ t ∂volume, t ∈ Set.Ioc (1 / v) (1 / u) →
        (Set.Ioc A B₀).indicator g t = (1 / t) * friedlanderSimplexAux 1 u v (s + t) := by
      filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with t hnot ht
      have htA : t ≠ A := fun h ↦ hnot (by simp [E_bad, h])
      have htB : t ≠ B₀ := fun h ↦ hnot (by simp [E_bad, h])
      have ht_lt_u : t < 1 / u := lt_of_le_of_ne ht.2 (fun h ↦ hnot (by simp [E_bad, h]))
      simp only [friedlanderSimplexAux_one, Set.indicator_apply, Set.mem_Ioc, g]
      by_cases hmem : A < t ∧ t ≤ B₀
      · have hc1 : 1 / v < 1 - (s + t) := by
          linarith [(lt_of_le_of_ne hmem.2 htB).trans_le (min_le_right _ _)]
        have hc2 : 1 - (s + t) ≤ 1 / u := by linarith [(le_max_right _ _).trans hmem.1.le]
        rw [ite_eq_left hmem, ite_eq_left ⟨hc1, hc2⟩, ← one_div_mul_one_div]; congr 2; ring
      · have hnot' : ¬ (1 / v < 1 - (s + t) ∧ 1 - (s + t) ≤ 1 / u) := fun ⟨hc1, hc2⟩ ↦
          hmem ⟨lt_of_le_of_ne (max_le ht.1.le (by linarith)) htA.symm,
            (lt_min ht_lt_u (by linarith)).le⟩
        rw [ite_eq_right hmem, ite_eq_right hnot', mul_zero]
    have hae_eq : ((Set.Ioc A B₀).indicator g) =ᵐ[volume.restrict (Set.Ioc (1 / v) (1 / u))]
        fun t : ℝ ↦ (1 / t) * friedlanderSimplexAux 1 u v (s + t) :=
      (ae_restrict_iff' measurableSet_Ioc).mpr hae_imp
    have hinter : Set.Ioc (1 / v) (1 / u) ∩ Set.Ioc A B₀ = Set.Ioc A B₀ :=
      Set.inter_eq_right.mpr fun t ht ↦ ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans hB_le⟩
    have hint_eq : friedlanderSimplexAux 2 u v s = ∫ t in A..B₀, g t := by
      rw [friedlanderSimplexAux_add_two 0 u v s, intervalIntegral.integral_of_le huv_lt.le,
        ← setIntegral_congr_ae measurableSet_Ioc hae_imp,
        setIntegral_indicator measurableSet_Ioc, hinter, ← intervalIntegral.integral_of_le hab.le]
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le huv_lt.le).mpr (hg_ind.congr hae_eq),
      ?_, by rw [ite_eq_left hab]; exact hint_eq⟩
    rw [hint_eq]
    let F : ℝ → ℝ := fun t ↦ (1 / (1 - s)) * (Real.log t - Real.log (1 - s - t))
    have hderiv : ∀ t ∈ Set.uIcc A B₀, HasDerivAt F (g t) t := by
      intro t ht; rw [Set.uIcc_of_le hab.le] at ht
      have ht0 : 0 < t := hA_pos.trans_le ht.1
      have h1st : 0 < 1 - s - t := by linarith [ht.2]
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - s - x)) (-(1 - s - t)⁻¹) t := by
        simpa [neg_div, one_div] using
          ((hasDerivAt_const t (1 - s)).sub (hasDerivAt_id t)).log h1st.ne'
      refine (((Real.hasDerivAt_log ht0.ne').sub hd2).const_mul (1 / (1 - s))).congr_deriv ?_
      dsimp [g]; field_simp [h1s_pos.ne', ht0.ne', h1st.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable_of_Icc hab.le)]
    simp only [simplexStageTwoFormula, min_eq_left hs_le, F]
    have hmaxB : max A B₀ = B₀ := max_eq_right hab.le
    change (1 / (1 - s)) * (Real.log B₀ - Real.log (1 - s - B₀)) -
        (1 / (1 - s)) * (Real.log A - Real.log (1 - s - A)) =
      (1 / (1 - s)) * (Real.log (max A B₀ / A) + Real.log ((1 - s - A) / (1 - s - max A B₀)))
    rw [hmaxB, Real.log_div (hA_pos.trans hab).ne' hA_pos.ne',
      Real.log_div (by linarith : 0 < 1 - s - A).ne' h1sB_pos.ne']; ring
  · have hB_le_A : B₀ ≤ A := le_of_not_gt hab
    have hae_imp : ∀ᵐ t ∂volume, t ∈ Set.Ioc (1 / v) (1 / u) →
        (0 : ℝ) = (1 / t) * friedlanderSimplexAux 1 u v (s + t) := by
      filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_singleton (1 / u)).measure_zero volume)]
        with t htu ht
      have ht_lt_u : t < 1 / u := lt_of_le_of_ne ht.2 fun h ↦ htu (Set.mem_singleton_of_eq h)
      have hnot : ¬ (1 / v < 1 - (s + t) ∧ 1 - (s + t) ≤ 1 / u) := fun ⟨hc1, hc2⟩ ↦ by
        have hA_le : A ≤ t := max_le ht.1.le (by linarith)
        have ht_lt : t < B₀ := lt_min ht_lt_u (by linarith)
        linarith
      simp only [friedlanderSimplexAux_one, ite_eq_right hnot, mul_zero]
    have hae_zero : (0 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc (1 / v) (1 / u))]
        fun t : ℝ ↦ (1 / t) * friedlanderSimplexAux 1 u v (s + t) :=
      (ae_restrict_iff' measurableSet_Ioc).mpr hae_imp
    have hz_eq : friedlanderSimplexAux 2 u v s = 0 := by
      rw [friedlanderSimplexAux_add_two 0 u v s, intervalIntegral.integral_of_le huv_lt.le,
        ← setIntegral_congr_ae measurableSet_Ioc hae_imp, setIntegral_const, smul_zero]
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le huv_lt.le).mpr
      (integrableOn_zero.congr hae_zero), ?_, by rw [ite_eq_right hab]; exact hz_eq⟩
    rw [hz_eq]; symm; simp only [simplexStageTwoFormula]
    set s' := min s (1 - 2 / v)
    set A' := max (1 / v) (1 - s' - 1 / u); set B' := min (1 / u) (1 - s' - 1 / v)
    have hB'_le_A' : B' ≤ A' := by
      by_cases hs : s ≤ 1 - 2 / v
      · dsimp only [A', B', s']; rw [min_eq_left hs]; exact hB_le_A
      · have h1 : 1 - s' - 1 / v = 1 / v := by
          dsimp only [s']; rw [min_eq_right (le_of_not_ge hs)]; ring
        exact (min_le_right _ _).trans (h1.le.trans (le_max_left _ _))
    have hA'_pos : 0 < A' := (one_div_pos.mpr hv0).trans_le (le_max_left _ _)
    have h1s'A_pos : 0 < 1 - s' - A' := by
      have hs'_le : s' ≤ 1 - 2 / v := min_le_right _ _
      have hA'_le : A' ≤ 1 - s' - 1 / v :=
        max_le (by linarith [show 2 / v = 1 / v + 1 / v by ring]) (by linarith)
      linarith [one_div_pos.mpr hv0]
    rw [max_eq_left hB'_le_A', div_self hA'_pos.ne', div_self h1s'A_pos.ne']; simp

private lemma continuousOn_sum {X : Type*} [TopologicalSpace X] {s : Set X} {ι : Type*}
    (t : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def simplexDom : Set (ℝ × ℝ × ℝ) :=
  {p | 1 < p.1 ∧ p.1 < p.2.1}

private lemma isOpen_simplexDom : IsOpen simplexDom :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd))

private lemma continuousOn_friedlanderSimplexAux :
    ∀ k : ℕ, 2 ≤ k →
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ friedlanderSimplexAux k p.1 p.2.1 p.2.2) simplexDom := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction m with
  | zero =>
    have heq : Set.EqOn (fun p : ℝ × ℝ × ℝ ↦ friedlanderSimplexAux 2 p.1 p.2.1 p.2.2)
        (fun p ↦ simplexStageTwoFormula p.1 p.2.1 p.2.2) simplexDom :=
      fun p hp ↦ (intervalIntegrable_and_simplex_two hp.1 hp.2).2.1
    refine ContinuousOn.congr ?_ heq
    let s' : ℝ × ℝ × ℝ → ℝ := fun p ↦ min p.2.2 (1 - 2 / p.2.1)
    let A : ℝ × ℝ × ℝ → ℝ := fun p ↦ max (1 / p.2.1) (1 - s' p - 1 / p.1)
    let B : ℝ × ℝ × ℝ → ℝ := fun p ↦ max (A p) (min (1 / p.1) (1 - s' p - 1 / p.2.1))
    have hu_ne : ∀ p ∈ simplexDom, p.1 ≠ 0 := fun p hp ↦ (zero_lt_one.trans hp.1).ne'
    have hv_ne : ∀ p ∈ simplexDom, p.2.1 ≠ 0 :=
      fun p hp ↦ ((zero_lt_one.trans hp.1).trans hp.2).ne'
    have hcs' : ContinuousOn s' simplexDom :=
      (continuous_snd.comp continuous_snd).continuousOn.inf
        (continuousOn_const.sub (continuousOn_const.div
          (continuous_fst.comp continuous_snd).continuousOn hv_ne))
    have hc1u : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ 1 / p.1) simplexDom :=
      continuousOn_const.div continuous_fst.continuousOn hu_ne
    have hc1v : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ 1 / p.2.1) simplexDom :=
      continuousOn_const.div (continuous_fst.comp continuous_snd).continuousOn hv_ne
    have hcA : ContinuousOn A simplexDom := hc1v.sup ((continuousOn_const.sub hcs').sub hc1u)
    have hcB : ContinuousOn B simplexDom :=
      hcA.sup (hc1u.inf ((continuousOn_const.sub hcs').sub hc1v))
    have hpos : ∀ p ∈ simplexDom, 0 < A p ∧ 0 < B p ∧ 0 < 1 - s' p - B p ∧
        0 < 1 - s' p - A p ∧ 0 < 1 - s' p := by
      intro p hp
      have hv0 : 0 < 1 / p.2.1 := one_div_pos.mpr ((zero_lt_one.trans hp.1).trans hp.2)
      have huv_inv : 1 / p.2.1 < 1 / p.1 := one_div_lt_one_div_of_lt (zero_lt_one.trans hp.1) hp.2
      have hs'_le : s' p ≤ 1 - 2 / p.2.1 := min_le_right _ _
      have hA_ge : 1 / p.2.1 ≤ A p := le_max_left _ _
      have hB_ge : A p ≤ B p := le_max_left _ _
      have hA_le : A p ≤ 1 - s' p - 1 / p.2.1 :=
        max_le (by linarith [show 2 / p.2.1 = 1 / p.2.1 + 1 / p.2.1 by ring]) (by linarith)
      have hB_le : B p ≤ 1 - s' p - 1 / p.2.1 := max_le hA_le (min_le_right _ _)
      exact ⟨hv0.trans_le hA_ge, hv0.trans_le (hA_ge.trans hB_ge), by linarith, by linarith,
        by linarith⟩
    have hc_fac : ContinuousOn (fun p ↦ 1 / (1 - s' p)) simplexDom :=
      continuousOn_const.div (continuousOn_const.sub hcs') fun p hp ↦ (hpos p hp).2.2.2.2.ne'
    have hc_log1 : ContinuousOn (fun p ↦ Real.log (B p / A p)) simplexDom :=
      Real.continuousOn_log.comp (hcB.div hcA fun p hp ↦ (hpos p hp).1.ne')
        fun p hp ↦ (div_pos (hpos p hp).2.1 (hpos p hp).1).ne'
    have hc_log2 : ContinuousOn (fun p ↦ Real.log ((1 - s' p - A p) / (1 - s' p - B p)))
        simplexDom :=
      Real.continuousOn_log.comp (((continuousOn_const.sub hcs').sub hcA).div
        ((continuousOn_const.sub hcs').sub hcB) fun p hp ↦ (hpos p hp).2.2.1.ne')
        fun p hp ↦ (div_pos (hpos p hp).2.2.2.1 (hpos p hp).2.2.1).ne'
    exact hc_fac.mul (hc_log1.add hc_log2)
  | succ m ih =>
    intro p₀ hp₀; refine ContinuousAt.continuousWithinAt ?_
    let d : ℝ × ℝ × ℝ → ℝ := fun p ↦ 1 / p.1 - 1 / p.2.1
    let tMap : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun p θ ↦ d p * θ + 1 / p.2.1
    let F : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun p θ ↦
      d p * ((1 / tMap p θ) * friedlanderSimplexAux (m + 2) p.1 p.2.1 (p.2.2 + tMap p θ))
    have hres : (fun p : ℝ × ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1, F p θ) =ᶠ[𝓝 p₀]
        (fun p : ℝ × ℝ × ℝ ↦ friedlanderSimplexAux (m + 1 + 2) p.1 p.2.1 p.2.2) := by
      filter_upwards [isOpen_simplexDom.mem_nhds hp₀] with p hp
      have hd_ne : d p ≠ 0 :=
        sub_ne_zero.mpr (one_div_lt_one_div_of_lt (zero_lt_one.trans hp.1) hp.2).ne'
      have hcomp := intervalIntegral.integral_comp_mul_add
        (fun t ↦ (1 / t) * friedlanderSimplexAux (m + 2) p.1 p.2.1 (p.2.2 + t))
        hd_ne (1 / p.2.1) (a := 0) (b := 1)
      rw [show d p * 0 + 1 / p.2.1 = 1 / p.2.1 by ring,
        show d p * 1 + 1 / p.2.1 = 1 / p.1 by dsimp [d]; ring] at hcomp
      rw [friedlanderSimplexAux_add_two (m + 1) p.1 p.2.1 p.2.2]
      dsimp only [F, tMap]
      rw [intervalIntegral.integral_const_mul, hcomp, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hd_ne, one_mul]
    refine ContinuousAt.congr ?_ hres
    set δ : ℝ := min (p₀.1 - 1) (p₀.2.1 - p₀.1) / 3
    have hδ_pos : 0 < δ :=
      div_pos (lt_min (by linarith [hp₀.1]) (by linarith [hp₀.2])) (by norm_num)
    let K : Set (ℝ × ℝ × ℝ) := Set.Icc (p₀.1 - δ) (p₀.1 + δ) ×ˢ
      (Set.Icc (p₀.2.1 - δ) (p₀.2.1 + δ) ×ˢ Set.Icc (p₀.2.2 - 1) (p₀.2.2 + 1))
    have hK_nhds : K ∈ 𝓝 p₀ :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
          (Icc_mem_nhds (by linarith) (by linarith)))
    have hK_sub : K ⊆ simplexDom := by
      rintro ⟨u, v, s⟩ ⟨huI, hvI, _⟩
      have h1 : δ ≤ (p₀.1 - 1) / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2 : δ ≤ (p₀.2.1 - p₀.1) / 3 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by dsimp; linarith [huI.1], by dsimp; linarith [huI.2, hvI.1]⟩
    have hF_uncurry : ContinuousOn (Function.uncurry F) (simplexDom ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hcd : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ d q.1)
          (simplexDom ×ˢ Set.Icc (0 : ℝ) 1) :=
        ((continuousOn_const.div continuous_fst.continuousOn
          fun p (hp : p ∈ simplexDom) ↦ (zero_lt_one.trans hp.1).ne').sub
          (continuousOn_const.div (continuous_fst.comp continuous_snd).continuousOn
            fun p (hp : p ∈ simplexDom) ↦ ((zero_lt_one.trans hp.1).trans hp.2).ne')).comp
          continuous_fst.continuousOn fun _ hq ↦ hq.1
      have hct : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ tMap q.1 q.2)
          (simplexDom ×ˢ Set.Icc (0 : ℝ) 1) :=
        (hcd.mul continuous_snd.continuousOn).add
          ((continuousOn_const.div (continuous_fst.comp continuous_snd).continuousOn
            fun p (hp : p ∈ simplexDom) ↦ ((zero_lt_one.trans hp.1).trans hp.2).ne').comp
            continuous_fst.continuousOn fun _ hq ↦ hq.1)
      have ht_pos : ∀ q ∈ simplexDom ×ˢ Set.Icc (0 : ℝ) 1, 0 < tMap q.1 q.2 := by
        rintro ⟨p, θ⟩ ⟨hp, hθ⟩
        have hd_pos : 0 < d p :=
          sub_pos.mpr (one_div_lt_one_div_of_lt (zero_lt_one.trans hp.1) hp.2)
        have hv_pos : 0 < 1 / p.2.1 := one_div_pos.mpr ((zero_lt_one.trans hp.1).trans hp.2)
        dsimp [tMap]; nlinarith [hθ.1]
      have hshift : ContinuousOn
          (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2.1, q.1.2.2 + tMap q.1 q.2))
          (simplexDom ×ˢ Set.Icc (0 : ℝ) 1) :=
        (continuous_fst.comp continuous_fst).continuousOn.prodMk
          (((continuous_fst.comp continuous_snd).comp continuous_fst).continuousOn.prodMk
            (((continuous_snd.comp continuous_snd).comp continuous_fst).continuousOn.add hct))
      exact hcd.mul ((continuousOn_const.div hct fun q hq ↦ (ht_pos q hq).ne').mul
        (ih.comp hshift fun q hq ↦ hq.1))
    obtain ⟨M, hM⟩ := ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      isCompact_Icc).exists_bound_of_continuousOn (hF_uncurry.mono (Set.prod_mono_left hK_sub))
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hK_nhds] with p hp
      rw [Set.uIoc_of_le zero_le_one]
      exact ((hF_uncurry.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ ↦ ⟨hK_sub hp, hθ⟩).intervalIntegrable_of_Icc zero_le_one).1.aestronglyMeasurable
    · filter_upwards [hK_nhds] with p hp; refine ae_of_all _ fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hθ; exact hM (p, θ) ⟨hp, ⟨hθ.1.le, hθ.2⟩⟩
    · refine ae_of_all _ fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hθ
      exact (hF_uncurry.comp (continuousOn_id.prodMk continuousOn_const)
        fun p hp ↦ ⟨hp, ⟨hθ.1.le, hθ.2⟩⟩).continuousAt (isOpen_simplexDom.mem_nhds hp₀)

/-- Interval integrability of $t \mapsto t^{-1} I_k(u, v, s + t)$ on $[1/v, 1/u]$ for $k \ge 1$
and $1 < u < v$. -/
theorem intervalIntegrable_friedlanderSimplexAux (k : ℕ) (hk : 1 ≤ k) {u v s : ℝ}
    (hu : 1 < u) (huv : u < v) :
    IntervalIntegrable (fun t : ℝ ↦ (1 / t) * friedlanderSimplexAux k u v (s + t))
      volume (1 / v) (1 / u) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact (intervalIntegrable_and_simplex_two hu huv).1
  · have huv_le : 1 / v ≤ 1 / u := one_div_le_one_div_of_le (zero_lt_one.trans hu) huv.le
    have hv_pos : 0 < 1 / v := one_div_pos.mpr ((zero_lt_one.trans hu).trans huv)
    exact ((continuousOn_const.div continuousOn_id
      fun t (ht : t ∈ Set.Icc (1 / v) (1 / u)) ↦ (hv_pos.trans_le ht.1).ne').mul
      ((continuousOn_friedlanderSimplexAux k hk2).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk
          (continuousOn_const.add continuousOn_id))) fun _ _ ↦ ⟨hu, huv⟩)).intervalIntegrable_of_Icc
      huv_le

/-- Friedlander's density function `friedlanderSigma` is jointly continuous on
$\{(u, v) \in \mathbb{R}^2 : 1 < u < v\}$. -/
theorem continuousOn_friedlanderSigma :
    ContinuousOn (fun q : ℝ × ℝ ↦ friedlanderSigma q.1 q.2) {q : ℝ × ℝ | 1 < q.1 ∧ q.1 < q.2} := by
  set U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 1 < q.1 ∧ q.1 < q.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  intro q₀ hq₀; refine ContinuousAt.continuousWithinAt ?_
  set N : ℕ := ⌊q₀.2⌋₊ + 2
  have hq₀_lt : q₀.2 < (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one q₀.2]
  have hUN_nhds : U ∩ {q : ℝ × ℝ | q.2 < (N : ℝ)} ∈ 𝓝 q₀ :=
    (hU_open.inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hq₀, hq₀_lt⟩
  let G : ℝ × ℝ → ℝ := fun q ↦
    (1 / q.2) * ∑ k ∈ Finset.Icc 2 N, (1 / (k.factorial : ℝ)) * friedlanderSimplexAux k q.1 q.2 0
  have heq : G =ᶠ[𝓝 q₀] (fun q : ℝ × ℝ ↦ friedlanderSigma q.1 q.2) := by
    filter_upwards [hUN_nhds] with q ⟨hqU, hqN⟩
    have hv0 : 0 < q.2 := (zero_lt_one.trans hqU.1).trans hqU.2
    have hfl_le : ⌊q.2⌋₊ ≤ N := by simpa using Nat.floor_mono ((Nat.floor_le hv0.le).trans hqN.le)
    rw [friedlanderSigma_of_lt hqU.1 hqU.2]
    dsimp only [G]; congr 1; symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le) fun k hk hnot ↦ ?_
    have hv_lt_k : q.2 < (k : ℝ) :=
      (Nat.floor_lt hv0.le).mp (by rw [Finset.mem_Icc] at hk hnot; omega)
    have hs0 : 1 - (k : ℝ) / q.2 ≤ 0 := by linarith [(one_lt_div hv0).mpr hv_lt_k]
    rw [friedlanderSimplexAux_eq_zero_of_le k hqU.1 hqU.2 hs0, mul_zero]
  refine ContinuousAt.congr ?_ heq
  have hcG : ContinuousOn G U := by
    refine (continuousOn_const.div continuous_snd.continuousOn
      fun q (hq : q ∈ U) ↦ ((zero_lt_one.trans hq.1).trans hq.2).ne').mul
      (continuousOn_sum _ fun k hk ↦ continuousOn_const.mul ?_)
    exact (continuousOn_friedlanderSimplexAux k (Finset.mem_Icc.mp hk).1).comp
      (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk continuousOn_const))
      fun q hq ↦ hq
  exact hcG.continuousAt (hU_open.mem_nhds hq₀)

end FriedlanderSigma

/-! ### Friedlander's Dickman Lower Bound `ρ(u) c₀^{-u} ≤ σ(u, α u)` -/

section FriedlanderLowerBound

private lemma integral_ge_of_subinterval_nonneg {f : ℝ → ℝ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hint : IntervalIntegrable f volume a b)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) : ∫ t in c..d, f t ≤ ∫ t in a..b, f t := by
  have hsub (x y : ℝ) (hxy : x ≤ y) (hax : a ≤ x) (hyb : y ≤ b) :
      Set.uIcc x y ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Set.Icc_subset_Icc hax hyb
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (hsub a c hac le_rfl (hcd.trans hdb)))
    (hint.mono_set (hsub c b (hcd.trans hdb) hac le_rfl))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (hsub c d hcd hac hdb))
    (hint.mono_set (hsub d b hdb (hac.trans hcd) le_rfl))
  have hnn1 : 0 ≤ ∫ t in a..c, f t :=
    intervalIntegral.integral_nonneg hac fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (hcd.trans hdb)⟩
  have hnn4 : 0 ≤ ∫ t in d..b, f t :=
    intervalIntegral.integral_nonneg hdb fun t ht ↦ hnn t ⟨(hac.trans hcd).trans ht.1, ht.2⟩
  linarith

private lemma greedy_simplex_lower_bound {α u μ h : ℝ} {m : ℕ}
    (hα : 1 < α) (hu1 : 1 < u) (hh_pos : 0 < h)
    (hmμ : (m : ℝ) * μ = 1 - (1 + 1 / α) / (2 * u))
    (hh_lt_width : h < (1 - 1 / α) / (2 * u))
    (hμ_lo : 1 / (α * u) < μ - h) (hμ_hi : μ + h ≤ 1 / u) :
    ∀ j ≤ m, ∀ s : ℝ, |s - ((m - j : ℕ) : ℝ) * μ| ≤ h →
      u * (u * h) ^ j ≤ friedlanderSimplexAux (j + 1) u (α * u) s := by
  have hα_pos : 0 < α := zero_lt_one.trans hα; have hu0 : 0 < u := zero_lt_one.trans hu1
  have huv : u < α * u := lt_mul_of_one_lt_left hu0 hα
  intro j hj
  induction j with
  | zero =>
    intro s hs; simp only [pow_zero, mul_one, Nat.zero_add]
    rw [friedlanderSimplexAux_one]
    simp only [Nat.sub_zero] at hs; rw [hmμ] at hs; rcases abs_le.mp hs with ⟨hs1, hs2⟩
    have hc1 : 1 / (α * u) < 1 - s := by
      linarith [show 1 / (α * u) = (1 + 1 / α) / (2 * u) - (1 - 1 / α) / (2 * u) by
        field_simp [hα_pos.ne', hu0.ne']; ring]
    have hc2 : 1 - s ≤ 1 / u := by
      linarith [show 1 / u = (1 + 1 / α) / (2 * u) + (1 - 1 / α) / (2 * u) by
        field_simp [hα_pos.ne', hu0.ne']; ring]
    rw [ite_eq_left ⟨hc1, hc2⟩]
    exact (le_one_div hu0 ((one_div_pos.mpr (mul_pos hα_pos hu0)).trans hc1)).mpr hc2
  | succ j ih =>
    intro s hs
    have hcast_sub : ((m - j : ℕ) : ℝ) = ((m - (j + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show m - j = (m - (j + 1)) + 1 by omega)
    set target := ((m - (j + 1) : ℕ) : ℝ) * μ
    rcases abs_le.mp hs with ⟨hs_lo, hs_hi⟩
    set a := if target ≤ s then μ - h else μ
    have ha_lo : 1 / (α * u) ≤ a := by dsimp [a]; split_ifs <;> linarith
    have ha_hi : a + h ≤ 1 / u := by dsimp [a]; split_ifs <;> linarith
    have hint_full := intervalIntegrable_friedlanderSimplexAux (j + 1) (Nat.succ_pos j)
      (s := s) hu1 huv
    have hsub_int := integral_ge_of_subinterval_nonneg ha_lo (by linarith) ha_hi hint_full
      fun t ht ↦ mul_nonneg (one_div_nonneg.mpr (le_trans (by positivity) ht.1))
        (friedlanderSimplexAux_nonneg (j + 1) hu1 huv (s + t))
    have hconst_lo : ∫ t in a..(a + h), u * (u * (u * h) ^ j) ≤
        ∫ t in a..(a + h), (1 / t) * friedlanderSimplexAux (j + 1) u (α * u) (s + t) := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint_full.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc ha_lo ha_hi)) fun t ht ↦ ?_
      have ht_pos : 0 < t := (one_div_pos.mpr (by positivity)).trans_le (ha_lo.trans ht.1)
      refine mul_le_mul ((le_one_div hu0 ht_pos).mpr (ht.2.trans ha_hi)) ?_
        (by positivity) (by positivity)
      apply ih (Nat.le_of_succ_le hj); rw [hcast_sub, add_one_mul, abs_le]
      dsimp [a] at ht; split_ifs at ht <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_lo
    rw [friedlanderSimplexAux_add_two j u (α * u) s]
    exact (by ring : u * (u * h) ^ (j + 1) = (a + h - a) * (u * (u * (u * h) ^ j))).le.trans
      (hconst_lo.trans hsub_int)

/-- **Friedlander's Dickman lower bound**: for every $\alpha > 1$, there exist $u_0 > 2$ and
$c_0 \ge 1$ such that for all $u \ge u_0$,
$$\rho(u)\, c_0^{-u} \le \sigma(u, \alpha u).$$ -/
theorem exists_dickmanRho_mul_rpow_le_friedlanderSigma {α : ℝ} (hα : 1 < α) :
    ∃ u₀ > 2, ∃ c₀ ≥ 1, ∀ u : ℝ, u₀ ≤ u →
      dickmanRho u * c₀ ^ (-u) ≤ friedlanderSigma u (α * u) := by
  obtain ⟨C_ρ, hC_ρ_pos, hρ_ub⟩ := exists_dickmanRho_le_rpow_div_mul_log
  have hα_pos : 0 < α := zero_lt_one.trans hα
  set δ : ℝ := (1 - 1 / α) / 4
  have h1α_pos : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα_pos).mpr hα)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 4 := by dsimp [δ]; linarith [one_div_pos.mpr hα_pos]
  set u₀ : ℝ := max (Real.exp (4 / δ)) (4 / δ + 4)
  have hu₀_gt2 : 2 < u₀ := by
    have : 16 < 4 / δ := (lt_div_iff₀ hδ_pos).mpr (by linarith)
    linarith [le_max_right (Real.exp (4 / δ)) (4 / δ + 4)]
  set Q : ℝ := 2 * α / δ
  have hQ_gt1 : 1 < Q := by dsimp [Q]; rw [one_lt_div hδ_pos]; linarith
  set B_α : ℝ := 3 * Real.log Q + 2 * Real.log α + 7 + Real.log (C_ρ + 1)
  set c₀ : ℝ := Real.exp B_α
  have hc₀_ge1 : 1 ≤ c₀ := Real.one_le_exp (by
    dsimp [B_α]
    linarith [Real.log_pos hQ_gt1, Real.log_pos hα, Real.log_nonneg (by linarith : 1 ≤ C_ρ + 1)])
  refine ⟨u₀, hu₀_gt2, c₀, hc₀_ge1, fun u hu ↦ ?_⟩
  have hu2 : 2 ≤ u := hu₀_gt2.le.trans hu; have hu1 : 1 < u := one_lt_two.trans_le hu2
  have hu0 : 0 < u := zero_lt_one.trans hu1; have huv : u < α * u := lt_mul_of_one_lt_left hu0 hα
  have hlog_ge : 4 / δ ≤ Real.log u := by
    simpa using Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hu)
  have hlog_gt16 : 16 < Real.log u := by
    linarith [(lt_div_iff₀ hδ_pos).mpr (by linarith : 16 * δ < 4)]
  have hlog_pos : 0 < Real.log u := by linarith
  have hδu_ge4 : 4 ≤ δ * u := by
    linarith [(div_lt_iff₀ hδ_pos).mp
      (by linarith [le_max_right (Real.exp (4 / δ)) (4 / δ + 4)] : 4 / δ < u)]
  set m : ℕ := ⌊u + δ * u / Real.log u⌋₊ + 1; set k : ℕ := m + 1
  have hm_gt : u + δ * u / Real.log u < (m : ℝ) := by
    dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ u + δ * u / Real.log u + 1 := by
    dsimp [m]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ u + δ * u / Real.log u)]
  have hm_pos : (0 : ℝ) < m := by linarith [show 0 ≤ δ * u / Real.log u by positivity]
  have hk_Icc : k ∈ Finset.Icc 2 ⌊α * u⌋₊ := by
    have hδ_le_α : 4 * δ < α - 1 := by
      rw [show 4 * δ = (α - 1) / α by dsimp [δ]; field_simp [hα_pos.ne']]
      exact div_lt_self (by linarith) hα
    have hdu_log_le : δ * u / Real.log u ≤ δ * u / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hk_le_αu : (k : ℝ) ≤ α * u := by
      have hkp : (k : ℝ) = (m : ℝ) + 1 := by dsimp [k]; push_cast; rfl
      linarith [mul_lt_mul_of_pos_right hδ_le_α hu0]
    exact Finset.mem_Icc.mpr ⟨by dsimp [k, m]; omega,
      (Nat.le_floor_iff (by positivity)).mpr hk_le_αu⟩
  set μ : ℝ := (1 - (1 + 1 / α) / (2 * u)) / (m : ℝ)
  set h : ℝ := δ / (2 * u * Real.log u)
  have hh_pos : 0 < h := by positivity
  have hmμ : (m : ℝ) * μ = 1 - (1 + 1 / α) / (2 * u) := mul_div_cancel₀ _ hm_pos.ne'
  have hh_lt_width : h < (1 - 1 / α) / (2 * u) := by
    rw [show h = (1 - 1 / α) / (8 * u * Real.log u) by dsimp [h, δ]; ring]
    refine div_lt_div_of_pos_left h1α_pos (by positivity) ?_
    linarith [lt_mul_of_one_lt_right (by positivity : 0 < 8 * u) (by linarith : 1 < Real.log u)]
  have hμ_hi : μ + h ≤ 1 / u := by
    have hnum_lt : 1 - (1 + 1 / α) / (2 * u) ≤ 1 := by
      linarith [show 0 ≤ (1 + 1 / α) / (2 * u) by positivity]
    have hμ_le1 : μ ≤ 1 / (u + δ * u / Real.log u) :=
      (div_le_div_of_nonneg_right hnum_lt hm_pos.le).trans
        (one_div_le_one_div_of_le (by positivity) hm_gt.le)
    set r : ℝ := δ / Real.log u
    have hr_le : r ≤ 1 / 4 := by
      dsimp [r]; rw [div_le_iff₀ hlog_pos]; linarith [(div_le_iff₀ hδ_pos).mp hlog_ge]
    have hr_pos : 0 < r := by positivity
    have h1_inv : 1 / (u + δ * u / Real.log u) ≤ (1 / u) * (1 - (4 / 5) * r) := by
      have heq_d : u + δ * u / Real.log u = u * (1 + r) := by dsimp [r]; ring
      have hquad : 1 ≤ (1 - (4 / 5) * r) * (1 + r) := by
        linarith [mul_nonneg hr_pos.le (by linarith : 0 ≤ 1 - 4 * r),
          show (1 - (4 / 5) * r) * (1 + r) = 1 + (1 / 5) * (r * (1 - 4 * r)) by ring]
      rw [heq_d, one_div_mul_eq_div, div_le_div_iff₀ (mul_pos hu0 (by positivity)) hu0]
      linarith [mul_le_mul_of_nonneg_right hquad hu0.le]
    have hh_eq : h = (1 / u) * ((1 / 2) * r) := by dsimp [h, r]; ring
    linarith [show 0 < (1 / u) * r by positivity]
  have hμ_lo : 1 / (α * u) < μ - h := by
    have hnum_ge : (u - 1) / u ≤ 1 - (1 + 1 / α) / (2 * u) := by
      have : (1 + 1 / α) / (2 * u) ≤ 2 / (2 * u) :=
        div_le_div_of_nonneg_right (by linarith [(div_lt_one hα_pos).mpr hα]) (by positivity)
      linarith [show 2 / (2 * u) = 1 / u by field_simp [hu0.ne'],
        show (u - 1) / u = 1 - 1 / u by field_simp [hu0.ne']]
    have hμ_ge : (u - 1) / (u * (u + δ * u / Real.log u + 1)) ≤ μ := by
      rw [← div_div]
      exact (div_le_div_of_nonneg_left (div_nonneg (by linarith) hu0.le) hm_pos hm_le).trans
        (div_le_div_of_nonneg_right hnum_ge hm_pos.le)
    suffices 1 / α < u * μ - u * h by
      rw [show 1 / (α * u) = (1 / α) / u by ring, div_lt_iff₀ hu0]; linarith
    have huμ_ge : 1 - (2 + δ * u / Real.log u) / u ≤ u * μ := by
      have hden : 0 < u + δ * u / Real.log u + 1 := by positivity
      have h1 : 1 - (2 + δ * u / Real.log u) / (u + δ * u / Real.log u + 1) =
          (u - 1) / (u + δ * u / Real.log u + 1) := by field_simp [hden.ne']; ring
      have h2 : (2 + δ * u / Real.log u) / (u + δ * u / Real.log u + 1) ≤
          (2 + δ * u / Real.log u) / u := div_le_div_of_nonneg_left (by positivity) hu0
            (by linarith [show 0 ≤ δ * u / Real.log u by positivity])
      have h3 : (u - 1) / (u + δ * u / Real.log u + 1) ≤ u * μ := by
        linarith [mul_le_mul_of_nonneg_left hμ_ge hu0.le,
          show u * ((u - 1) / (u * (u + δ * u / Real.log u + 1))) =
            (u - 1) / (u + δ * u / Real.log u + 1) by field_simp [hu0.ne', hden.ne']]
      linarith
    have hsplit : (2 + δ * u / Real.log u) / u = 2 / u + δ / Real.log u := by
      field_simp [hu0.ne', hlog_pos.ne']
    have h2u_le : 2 / u ≤ δ / 2 := by rw [div_le_iff₀ hu0]; linarith
    have hdlog_le : δ / Real.log u ≤ δ / 16 :=
      div_le_div_of_nonneg_left hδ_pos.le (by norm_num) hlog_gt16.le
    have huh_le : u * h ≤ δ / 32 := by
      rw [show u * h = (δ / Real.log u) / 2 by dsimp [h]; field_simp [hu0.ne', hlog_pos.ne']]
      linarith
    linarith [show 1 / α = 1 - 4 * δ by dsimp [δ]; ring]
  have hI_zero : u * (u * h) ^ m ≤ friedlanderSimplexAux k u (α * u) 0 :=
    greedy_simplex_lower_bound hα hu1 hh_pos hmμ hh_lt_width hμ_lo hμ_hi m le_rfl 0
      (by simp [hh_pos.le])
  have hsigma_ge_k :
      (1 / (α * u)) * ((1 / (k.factorial : ℝ)) * friedlanderSimplexAux k u (α * u) 0) ≤
      friedlanderSigma u (α * u) := by
    rw [friedlanderSigma_of_lt hu1 huv]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ mul_nonneg
      (one_div_nonneg.mpr (Nat.cast_nonneg j.factorial))
      (friedlanderSimplexAux_nonneg j hu1 huv 0)) hk_Icc) (by positivity)
  have hk_fac_le : (k.factorial : ℝ) ≤ (α * u) ^ (m + 1) := by
    have hk_le_αu : (k : ℝ) ≤ α * u :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk_Icc).2).trans (Nat.floor_le (by positivity))
    calc (k.factorial : ℝ) ≤ ((k ^ k : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.factorial_le_pow k)
      _ = (k : ℝ) ^ (m + 1) := by dsimp [k]; push_cast; rfl
      _ ≤ (α * u) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_αu _
  have hsigma_pow : (1 / (α ^ 2 * u)) * (1 / (Q * u * Real.log u)) ^ m ≤
      friedlanderSigma u (α * u) := by
    have hfac_inv : 1 / ((α * u) ^ (m + 1)) ≤ 1 / (k.factorial : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos k)) hk_fac_le
    have hbase_eq : (u * h) / (α * u) = 1 / (Q * u * Real.log u) := by
      dsimp [h, Q]; field_simp [hu0.ne', hlog_pos.ne', hα_pos.ne', hδ_pos.ne']
    calc (1 / (α ^ 2 * u)) * (1 / (Q * u * Real.log u)) ^ m
        = (1 / (α * u)) * ((1 / ((α * u) ^ (m + 1))) * (u * (u * h) ^ m)) := by
            rw [← hbase_eq, div_pow, pow_succ]; field_simp [hα_pos.ne', hu0.ne']; ring
      _ ≤ (1 / (α * u)) * ((1 / (k.factorial : ℝ)) * friedlanderSimplexAux k u (α * u) 0) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hfac_inv hI_zero (by positivity) (by positivity)) (by positivity)
      _ ≤ friedlanderSigma u (α * u) := hsigma_ge_k
  have hexp_lo : Real.exp (-u * Real.log (u * Real.log u) -
      (3 * Real.log Q + 2 * Real.log α + 4) * u) ≤
      (1 / (α ^ 2 * u)) * (1 / (Q * u * Real.log u)) ^ m := by
    have hQul_gt1 : 1 < Q * u * Real.log u := by
      rw [mul_assoc]
      exact one_lt_mul_of_lt_of_le hQ_gt1 (one_lt_mul_of_lt_of_le hu1 (by linarith)).le
    have hpow_exp : (1 / (Q * u * Real.log u)) ^ m =
        Real.exp (-(m : ℝ) * Real.log (Q * u * Real.log u)) := by
      rw [one_div, inv_pow, ← Real.exp_log (pow_pos (zero_lt_one.trans hQul_gt1) m),
        ← Real.exp_neg, Real.log_pow]; congr 1; ring
    have hα2u_exp : 1 / (α ^ 2 * u) = Real.exp (-(2 * Real.log α + Real.log u)) := by
      rw [one_div, ← Real.exp_log (by positivity : 0 < α ^ 2 * u), ← Real.exp_neg,
        Real.log_mul (by positivity) hu0.ne', Real.log_pow]; congr 1
    rw [hα2u_exp, hpow_exp, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hlog_prod : Real.log (Q * u * Real.log u) = Real.log Q + Real.log (u * Real.log u) := by
      rw [mul_assoc]; exact Real.log_mul (zero_lt_one.trans hQ_gt1).ne' (mul_pos hu0 hlog_pos).ne'
    have hlog_ul_le : Real.log (u * Real.log u) ≤ 2 * Real.log u := by
      rw [Real.log_mul hu0.ne' hlog_pos.ne']; linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have hlog_le_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
    have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ_gt1
    have hdu_le_u : δ * u / Real.log u ≤ u := by
      rw [div_le_iff₀ hlog_pos]
      exact (by rw [mul_comm δ u]; exact mul_le_mul_of_nonneg_left hδ_lt.le hu0.le :
        δ * u ≤ u * (1 / 4)).trans (mul_le_mul_of_nonneg_left (by linarith) hu0.le)
    have hm_prod_le : (m : ℝ) * Real.log (Q * u * Real.log u) ≤
        u * Real.log (u * Real.log u) + (3 * Real.log Q + 3) * u := by
      have hm_le' : (m : ℝ) * Real.log (Q * u * Real.log u) ≤
          (u + δ * u / Real.log u + 1) * (Real.log Q + Real.log (u * Real.log u)) := by
        rw [← hlog_prod]; exact mul_le_mul_of_nonneg_right hm_le (Real.log_nonneg hQul_gt1.le)
      have hterm2 : (δ * u / Real.log u) * (Real.log Q + Real.log (u * Real.log u)) ≤
          Real.log Q * u + 2 * δ * u := by
        calc (δ * u / Real.log u) * (Real.log Q + Real.log (u * Real.log u))
            ≤ (δ * u / Real.log u) * (Real.log Q + 2 * Real.log u) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (δ * u / Real.log u) * Real.log Q + 2 * δ * u := by field_simp [hlog_pos.ne']
          _ ≤ Real.log Q * u + 2 * δ * u := by
              linarith [mul_le_mul_of_nonneg_right hdu_le_u hlogQ_pos.le]
      have hterm3 : 1 * (Real.log Q + Real.log (u * Real.log u)) ≤ Real.log Q * u + 2 * u := by
        linarith [le_mul_of_one_le_right hlogQ_pos.le hu1.le]
      have hexp_id : (u + δ * u / Real.log u + 1) * (Real.log Q + Real.log (u * Real.log u)) =
          u * Real.log (u * Real.log u) + Real.log Q * u +
            (δ * u / Real.log u) * (Real.log Q + Real.log (u * Real.log u)) +
            1 * (Real.log Q + Real.log (u * Real.log u)) := by ring
      linarith [mul_le_mul_of_nonneg_right hδ_lt.le hu0.le]
    linarith [le_mul_of_one_le_right (Real.log_pos hα).le hu1.le]
  have hρ_exp : dickmanRho u * c₀ ^ (-u) ≤
      Real.exp (-u * Real.log (u * Real.log u) -
        (3 * Real.log Q + 2 * Real.log α + 4) * u) := by
    have hrpow_u : (Real.exp 3 / (u * Real.log u)) ^ u =
        Real.exp (3 * u - u * Real.log (u * Real.log u)) := by
      rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos 3) (by positivity)),
        Real.log_div (Real.exp_pos 3).ne' (by positivity), Real.log_exp]; congr 1; ring
    have hc₀_u : c₀ ^ (-u) = Real.exp (-B_α * u) := by
      dsimp [c₀]; rw [← Real.exp_mul]; congr 1; ring
    have hC_exp : C_ρ ≤ Real.exp (Real.log (C_ρ + 1) * u) :=
      (by linarith : C_ρ ≤ C_ρ + 1).trans <| (Real.exp_log (by positivity)).symm.le.trans <|
        Real.exp_le_exp.mpr (le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hu1.le)
    calc dickmanRho u * c₀ ^ (-u)
        ≤ (C_ρ * (Real.exp 3 / (u * Real.log u)) ^ u) * c₀ ^ (-u) :=
          mul_le_mul_of_nonneg_right (hρ_ub u hu2) (by positivity)
      _ ≤ (Real.exp (Real.log (C_ρ + 1) * u) *
            Real.exp (3 * u - u * Real.log (u * Real.log u))) * Real.exp (-B_α * u) := by
          rw [hrpow_u, hc₀_u]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_exp (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (-u * Real.log (u * Real.log u) -
            (3 * Real.log Q + 2 * Real.log α + 4) * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [B_α]; ring
  exact hρ_exp.trans (hexp_lo.trans hsigma_pow)

end FriedlanderLowerBound
