module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rallis Doubling Zeta Integrals, Orbit Unfolding, and Simple-Pole Transfer

Piatetski-Shapiro--Rallis doubling theory for unitary groups ($m \ge 2$): unramified local factors
and normalizers (`localDoublingNorm`, `unramified_doubling_identity`), global orbit unfolding and
cuspidal boundary vanishing (`boundaryOrbitIntegral_eq_zero`, `doublingIntegral_eq_openOrbit`,
`openOrbit_eq_matrixCoeffZeta`), finite-$S$ doubling and Lapid--Rallis $\gamma$-factors
(`numberField_doubling_div`, `gamma_prod_eq_one_iff_func`), and critical simple-pole transfer at
$s_0 = (n - m)/2$ (`harrisKudlaSweet_pole_transfer`, `thetaLift_nonvanishing_of_pole`), following
Harris--Kudla--Sweet, *J. Reine Angew. Math.* 480 (1996), 39--120, and Lapid--Rallis (2005).
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Automorphic.RallisDoublingPole

open Filter Metric Set
open scoped BigOperators Topology
private lemma eq_inv_mul_of_mul {a b c : ℂ} (ha : a ≠ 0) (h : a * b = c) : b = a⁻¹ * c := by
  rw [← h, inv_mul_cancel_left₀ ha]
private lemma diff_at_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z₀) :
    DifferentiableAt ℂ (fun z => ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : DifferentiableAt ℂ (f a) z₀ := hf a (Finset.mem_insert_self a t)
    have ht : DifferentiableAt ℂ (fun z => ∏ i ∈ t, f i z) z₀ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun z => ∏ i ∈ insert a t, f i z) = fun z => f a z * ∏ i ∈ t, f i z :=
      funext fun _ => Finset.prod_insert hat
    rw [hprod]
    exact ha.mul ht
private lemma cont_at_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z₀) : ContinuousAt (fun z => ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuousAt_const
  | insert a t hat ih =>
    have ha : ContinuousAt (f a) z₀ := hf a (Finset.mem_insert_self a t)
    have ht : ContinuousAt (fun z => ∏ i ∈ t, f i z) z₀ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun z => ∏ i ∈ insert a t, f i z) = fun z => f a z * ∏ i ∈ t, f i z :=
      funext fun _ => Finset.prod_insert hat
    rw [hprod]
    exact ha.mul ht
private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {g : ι → ℂ}
    {l : Filter ℂ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun z => ∑ i ∈ s, f i z) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hat] using ha.add ht
private lemma norm_eq_one_of_sq_one {ε : ℂ} (hε : ε ^ 2 = 1) : ‖ε‖ = 1 := by
  have hsq : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
  have hnonneg : 0 ≤ ‖ε‖ := norm_nonneg ε
  nlinarith
private lemma pow_even_of_sq_one {ε : ℂ} (hε : ε ^ 2 = 1) {k : ℕ} (hk : Even k) : ε ^ k = 1 := by
  rcases hk with ⟨r, rfl⟩
  rw [show r + r = 2 * r by omega, pow_mul, hε, one_pow]
private lemma pow_odd_of_sq_one {ε : ℂ} (hε : ε ^ 2 = 1) {k : ℕ} (hk : ¬ Even k) : ε ^ k = ε := by
  rw [Nat.not_even_iff_odd] at hk
  rcases hk with ⟨r, rfl⟩
  rw [pow_add, pow_one, pow_mul, hε, one_pow, one_mul]
private lemma cpow_neg_norm_eq {q : ℕ} (hq : 2 ≤ q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hcast : (q : ℂ) = ((q : ℝ) : ℂ) := (Complex.ofReal_natCast q).symm
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hqpos (-s), Complex.neg_re]
private lemma rpow_neg_lt_one_of_two_le {q : ℕ} {x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) :
    (q : ℝ) ^ (-x) < 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hx)
/-! ### 1. Unramified Local Euler Factors, Doubling Normalizers, and Gindikin--Karpelevich Zeta -/
/-- Absolute norm $q_v = |\mathcal{O}_F / \mathfrak{p}_v|$ of a finite place $v$ of $F$. -/
def finitePlaceNorm {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : ℕ :=
  Ideal.absNorm v.asIdeal
/-- Every height-one prime of the ring of integers of a number field has residue norm $\ge 2$. -/
theorem two_le_finitePlaceNorm {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    2 ≤ finitePlaceNorm v := by
  unfold finitePlaceNorm
  have hne0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
  omega
/-- Real-cast strict lower bound $1 < q_v$ for every finite place $v$ of a number field $F$. -/
theorem one_lt_cast_finitePlaceNorm {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    (1 : ℝ) < (finitePlaceNorm v : ℝ) := by
  have h2 := two_le_finitePlaceNorm v
  exact_mod_cast (show 1 < finitePlaceNorm v by omega)
/-- Single unramified Euler denominator $1 - \alpha q^{-s}$ for $q \in \mathbb{N}$. -/
def eulerFactorDenom (q : ℕ) (α s : ℂ) : ℂ := 1 - α * (q : ℂ) ^ (-s)
/-- Single unramified local Euler factor $(1 - \alpha q^{-s})^{-1}$. -/
def localEulerFactor (q : ℕ) (α s : ℂ) : ℂ := (eulerFactorDenom q α s)⁻¹
/-- Vanishing Satake parameter $\alpha = 0$ reduces `eulerFactorDenom` to $1$. -/
@[scoped simp] theorem eulerFactorDenom_zero_param (q : ℕ) (s : ℂ) :
    eulerFactorDenom q 0 s = 1 := by simp [eulerFactorDenom]
/-- Vanishing Satake parameter $\alpha = 0$ reduces `localEulerFactor` to $1$. -/
@[scoped simp] theorem localEulerFactor_zero_param (q : ℕ) (s : ℂ) :
    localEulerFactor q 0 s = 1 := by simp [localEulerFactor]
/-- Bound $\|\alpha q^{-s}\| \le q^{-\mathrm{Re}(s)} < 1$ ($q \ge 2$, $\mathrm{Re}(s) > 0$). -/
theorem norm_satake_cpow_lt_one (q : ℕ) (α s : ℂ) (hq : 2 ≤ q) (hs : 0 < s.re) (hα : ‖α‖ ≤ 1) :
    ‖α * (q : ℂ) ^ (-s)‖ ≤ (q : ℝ) ^ (-s.re) ∧ (q : ℝ) ^ (-s.re) < 1 := by
  refine ⟨?_, rpow_neg_lt_one_of_two_le hq hs⟩
  rw [norm_mul, cpow_neg_norm_eq hq s]
  have hpos : 0 ≤ (q : ℝ) ^ (-s.re) := by positivity
  nlinarith
/-- Quantitative positive lower bound $1 - q^{-\mathrm{Re}(s)} \le \|1 - \alpha q^{-s}\|$. -/
theorem norm_eulerFactorDenom_ge {q : ℕ} {α s : ℂ} (hq : 2 ≤ q) (hs : 0 < s.re) (hα : ‖α‖ ≤ 1) :
    1 - (q : ℝ) ^ (-s.re) ≤ ‖eulerFactorDenom q α s‖ := by
  unfold eulerFactorDenom
  have hbd := (norm_satake_cpow_lt_one q α s hq hs hα).1
  have htri : ‖(1 : ℂ)‖ - ‖α * (q : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ) - α * (q : ℂ) ^ (-s)‖ :=
    norm_sub_norm_le 1 (α * (q : ℂ) ^ (-s))
  rw [norm_one] at htri
  linarith
/-- Nonvanishing of `eulerFactorDenom q α s` ($q \ge 2$, $\mathrm{Re}(s) > 0$). -/
theorem eulerFactorDenom_ne_zero {q : ℕ} {α s : ℂ} (hq : 2 ≤ q) (hs : 0 < s.re) (hα : ‖α‖ ≤ 1) :
    eulerFactorDenom q α s ≠ 0 := by
  intro hzero
  have hge := norm_eulerFactorDenom_ge hq hs hα
  have hlt := rpow_neg_lt_one_of_two_le hq hs
  rw [hzero, norm_zero] at hge
  linarith
/-- Nonvanishing of `localEulerFactor q α s` ($q \ge 2$, $\mathrm{Re}(s) > 0$). -/
theorem localEulerFactor_ne_zero {q : ℕ} {α s : ℂ} (hq : 2 ≤ q) (hs : 0 < s.re) (hα : ‖α‖ ≤ 1) :
    localEulerFactor q α s ≠ 0 :=
  inv_ne_zero (eulerFactorDenom_ne_zero hq hs hα)
/-- Multiplicative cancellation between `eulerFactorDenom` and `localEulerFactor`. -/
theorem eulerFactor_mul_denom {q : ℕ} {α s : ℂ} (hq : 2 ≤ q) (hs : 0 < s.re) (hα : ‖α‖ ≤ 1) :
    eulerFactorDenom q α s * localEulerFactor q α s = 1 :=
  mul_inv_cancel₀ (eulerFactorDenom_ne_zero hq hs hα)
/-- Entire complex differentiability of `eulerFactorDenom q α` when $q \ge 2$. -/
theorem differentiable_eulerFactorDenom {q : ℕ} (hq : 2 ≤ q) (α : ℂ) :
    Differentiable ℂ (eulerFactorDenom q α) := by
  intro s
  unfold eulerFactorDenom
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : DifferentiableAt ℂ (fun z : ℂ => (q : ℂ) ^ (-z)) s :=
    differentiable_neg.differentiableAt.const_cpow (Or.inl hqne)
  exact (differentiableAt_const (1 : ℂ)).sub (hcpow.const_mul α)
/-- Holomorphy of `localEulerFactor q α` on $\mathrm{Re}(s) > 0$ ($q \ge 2$, $\|\alpha\| \le 1$). -/
theorem differentiableAt_eulerFactor {q : ℕ} {α s : ℂ} (hq : 2 ≤ q) (hs : 0 < s.re)
    (hα : ‖α‖ ≤ 1) : DifferentiableAt ℂ (localEulerFactor q α) s :=
  ((differentiable_eulerFactorDenom hq α) s).inv (eulerFactorDenom_ne_zero hq hs hα)
/-- Nonvanishing of the unramified local Euler factor at any finite place of a number field $F$. -/
theorem placeEulerFactor_ne_zero {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) {α s : ℂ}
    (hs : 0 < s.re) (hα : ‖α‖ ≤ 1) : localEulerFactor (finitePlaceNorm v) α s ≠ 0 :=
  localEulerFactor_ne_zero (two_le_finitePlaceNorm v) hs hα
/-- Positive integer Tate shift index $m - j \in \{1, \dots, m\}$ for $j \in \mathrm{Fin}\,m$. -/
def tateShiftIndex (m : ℕ) (j : Fin m) : ℕ := m - j.val
/-- Every `tateShiftIndex m j` is strictly positive. -/
@[scoped simp] theorem tateShiftIndex_pos {m : ℕ} (j : Fin m) : 0 < tateShiftIndex m j := by
  unfold tateShiftIndex
  have hj : j.val < m := j.isLt
  omega
/-- Every `tateShiftIndex m j` satisfies $1 \le m - j \le m$. -/
theorem one_le_tateShiftIndex {m : ℕ} (j : Fin m) :
    1 ≤ tateShiftIndex m j ∧ tateShiftIndex m j ≤ m := by
  unfold tateShiftIndex
  have hj : j.val < m := j.isLt
  omega
/-- Single factor $(1 - \varepsilon^{m - j} q^{-(2s + m - j)})^{-1}$ in $d_{m, v}(s)$. -/
def localDoublingTerm (q : ℕ) (ε : ℂ) (m : ℕ) (j : Fin m) (s : ℂ) : ℂ :=
  localEulerFactor q (ε ^ tateShiftIndex m j) (2 * s + (tateShiftIndex m j : ℂ))
/-- Unramified local Rallis doubling normalizing product $d_{m, v}(s)$ of rank $m$. -/
def localDoublingNorm (q : ℕ) (ε : ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin m, localDoublingTerm q ε m j s
/-- Polynomial Euler denominator product inverse to `localDoublingNorm q ε m s`. -/
def localDoublingDenom (q : ℕ) (ε : ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin m, eulerFactorDenom q (ε ^ tateShiftIndex m j) (2 * s + (tateShiftIndex m j : ℂ))
/-- Rank-$0$ base normalization `localDoublingNorm q ε 0 s = 1`. -/
@[scoped simp] theorem localDoublingNorm_zero (q : ℕ) (ε s : ℂ) :
    localDoublingNorm q ε 0 s = 1 := by simp [localDoublingNorm]
/-- Rank-$0$ base normalization `localDoublingDenom q ε 0 s = 1`. -/
@[scoped simp] theorem localDoublingDenom_zero (q : ℕ) (ε s : ℂ) :
    localDoublingDenom q ε 0 s = 1 := by simp [localDoublingDenom]
/-- Exact inverse relation `localDoublingNorm q ε m s = (localDoublingDenom q ε m s)⁻¹`. -/
theorem localDoublingNorm_eq_denom_inv (q : ℕ) (ε : ℂ) (m : ℕ) (s : ℂ) :
    localDoublingNorm q ε m s = (localDoublingDenom q ε m s)⁻¹ := by
  unfold localDoublingNorm localDoublingDenom localDoublingTerm localEulerFactor
  rw [Finset.prod_inv_distrib]
/-- Multiplicative recurrence in $m$ peeling off the top Tate shift of `localDoublingNorm`. -/
theorem localDoublingNorm_succ (q : ℕ) (ε : ℂ) (m : ℕ) (s : ℂ) : localDoublingNorm q ε (m + 1) s =
      localEulerFactor q (ε ^ (m + 1)) (2 * s + ((m + 1 : ℕ) : ℂ)) * localDoublingNorm q ε m s := by
  unfold localDoublingNorm localDoublingTerm
  rw [Fin.prod_univ_succ]
  have hzero : tateShiftIndex (m + 1) 0 = m + 1 := by simp [tateShiftIndex]
  have hsucc : ∀ k : Fin m, tateShiftIndex (m + 1) k.succ = tateShiftIndex m k :=
    fun k => by simp [tateShiftIndex]
  rw [hzero]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by rw [hsucc k]
/-- Untwisted Dedekind subproduct over even Tate shift indices $2 \mid (m - j)$. -/
def evenDoublingNorm (q m : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin m => Even (tateShiftIndex m j)),
    localEulerFactor q 1 (2 * s + (tateShiftIndex m j : ℂ))
/-- Quadratic-character Hecke subproduct over odd Tate shift indices $2 \nmid (m - j)$. -/
def oddDoublingNorm (q : ℕ) (ε : ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ Even (tateShiftIndex m j)),
    localEulerFactor q ε (2 * s + (tateShiftIndex m j : ℂ))
/-- Factorization of $d_{m, v}(s)$ into even-shift Dedekind and odd-shift Hecke factors. -/
theorem localDoublingNorm_even_mul_odd (q : ℕ) {ε : ℂ} (hε : ε ^ 2 = 1) (m : ℕ) (s : ℂ) :
    localDoublingNorm q ε m s = evenDoublingNorm q m s * oddDoublingNorm q ε m s := by
  classical
  unfold localDoublingNorm evenDoublingNorm oddDoublingNorm localDoublingTerm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin m => Even (tateShiftIndex m j))]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [pow_even_of_sq_one hε (Finset.mem_filter.mp hj).2]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [pow_odd_of_sq_one hε (Finset.mem_filter.mp hj).2]
private lemma tate_shift_re_pos {m : ℕ} {s : ℂ} (hs : 0 < 2 * s.re + 1) (j : Fin m) :
    0 < (2 * s + (tateShiftIndex m j : ℂ)).re := by
  have hj : (1 : ℝ) ≤ (tateShiftIndex m j : ℝ) := by exact_mod_cast (one_le_tateShiftIndex j).1
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.natCast_re]
  linarith
/-- Nonvanishing of `localDoublingTerm q ε m j s` on $2\,\mathrm{Re}(s) + 1 > 0$ ($q \ge 2$). -/
theorem localDoublingTerm_ne_zero {q m : ℕ} {ε s : ℂ} (hq : 2 ≤ q) (hε : ε ^ 2 = 1)
    (j : Fin m) (hs : 0 < 2 * s.re + 1) : localDoublingTerm q ε m j s ≠ 0 := by
  unfold localDoublingTerm
  have hnorm : ‖ε ^ tateShiftIndex m j‖ ≤ 1 := by rw [norm_pow, norm_eq_one_of_sq_one hε, one_pow]
  exact localEulerFactor_ne_zero hq (tate_shift_re_pos hs j) hnorm
/-- Nonvanishing of `localDoublingDenom q ε m s` on $2\,\mathrm{Re}(s) + 1 > 0$ ($q \ge 2$). -/
theorem localDoublingDenom_ne_zero {q : ℕ} {ε s : ℂ} (hq : 2 ≤ q) (hε : ε ^ 2 = 1)
    (m : ℕ) (hs : 0 < 2 * s.re + 1) : localDoublingDenom q ε m s ≠ 0 := by
  unfold localDoublingDenom
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  have hnorm : ‖ε ^ tateShiftIndex m j‖ ≤ 1 := by rw [norm_pow, norm_eq_one_of_sq_one hε, one_pow]
  exact eulerFactorDenom_ne_zero hq (tate_shift_re_pos hs j) hnorm
/-- Nonvanishing of `localDoublingNorm q ε m s` on $2\,\mathrm{Re}(s) + 1 > 0$ ($q \ge 2$). -/
theorem localDoublingNorm_ne_zero {q : ℕ} {ε s : ℂ} (hq : 2 ≤ q) (hε : ε ^ 2 = 1)
    (m : ℕ) (hs : 0 < 2 * s.re + 1) : localDoublingNorm q ε m s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => localDoublingTerm_ne_zero hq hε j hs
/-- Nonvanishing of `localDoublingNorm q ε m s` on $\mathrm{Re}(s) \ge 0$ ($q \ge 2$). -/
theorem localDoublingNorm_ne_zero_nonneg {q : ℕ} {ε s : ℂ} (hq : 2 ≤ q) (hε : ε ^ 2 = 1)
    (m : ℕ) (hs : 0 ≤ s.re) : localDoublingNorm q ε m s ≠ 0 :=
  localDoublingNorm_ne_zero hq hε m (by linarith)
/-- Nonvanishing of `localDoublingNorm q ε m s` on $\mathrm{Re}(s) > m/2$ ($m, q \ge 2$). -/
theorem localDoublingNorm_ne_zero_conv {q m : ℕ} {ε s : ℂ} (hq : 2 ≤ q) (hε : ε ^ 2 = 1)
    (hm : 2 ≤ m) (hs : (m : ℝ) / 2 < s.re) : localDoublingNorm q ε m s ≠ 0 := by
  have hm_re : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact localDoublingNorm_ne_zero hq hε m (by linarith)
/-- Exact cancellation `localDoublingDenom * localDoublingNorm = 1` when `localDoublingNorm ≠ 0`. -/
theorem localDoublingDenom_mul_norm {q m : ℕ} {ε s : ℂ} (hd : localDoublingNorm q ε m s ≠ 0) :
    localDoublingDenom q ε m s * localDoublingNorm q ε m s = 1 := by
  rw [localDoublingNorm_eq_denom_inv] at hd ⊢
  have hden : localDoublingDenom q ε m s ≠ 0 := fun h0 => hd (by rw [h0, inv_zero])
  exact mul_inv_cancel₀ hden
/-- Holomorphy of `localDoublingNorm q ε m` on the half-plane $2\,\mathrm{Re}(s) + 1 > 0$. -/
theorem differentiableAt_doublingNorm {q : ℕ} {ε s : ℂ} (hq : 2 ≤ q) (hε : ε ^ 2 = 1)
    (m : ℕ) (hs : 0 < 2 * s.re + 1) : DifferentiableAt ℂ (localDoublingNorm q ε m) s := by
  unfold localDoublingNorm localDoublingTerm
  refine diff_at_finset_prod Finset.univ fun j _ => ?_
  have hnorm : ‖ε ^ tateShiftIndex m j‖ ≤ 1 := by rw [norm_pow, norm_eq_one_of_sq_one hε, one_pow]
  have haff : DifferentiableAt ℂ (fun z : ℂ => 2 * z + (tateShiftIndex m j : ℂ)) s :=
    (differentiableAt_id.const_mul (2 : ℂ)).add (differentiableAt_const _)
  exact DifferentiableAt.comp (g := localEulerFactor q (ε ^ tateShiftIndex m j))
    (f := fun z : ℂ => 2 * z + (tateShiftIndex m j : ℂ)) s
    (differentiableAt_eulerFactor (s := 2 * s + (tateShiftIndex m j : ℂ))
      hq (tate_shift_re_pos hs j) hnorm) haff
/-- Character-twisted Satake tuple $(\chi \alpha_i)_{i=1}^{2m}$ for $\chi \in \mathbb{C}^\times$. -/
def twistedSatakeParams {m : ℕ} (χ : ℂˣ) (α : Fin (2 * m) → ℂ) (i : Fin (2 * m)) : ℂ :=
  (χ : ℂ) * α i
/-- Unitary twist $\|\chi\| = 1$ preserves tempered Satake bounds $\|\chi \alpha_i\| \le 1$. -/
theorem norm_twistedSatakeParams_le {m : ℕ} {χ : ℂˣ} {α : Fin (2 * m) → ℂ}
    (hχ : ‖(χ : ℂ)‖ = 1) (hα : ∀ i : Fin (2 * m), ‖α i‖ ≤ 1) (i : Fin (2 * m)) :
    ‖twistedSatakeParams χ α i‖ ≤ 1 := by
  unfold twistedSatakeParams
  rw [norm_mul, hχ, one_mul]
  exact hα i
/-- Local unramified standard base-change $L$-factor $L_v(s + 1/2)$ of degree $2m$. -/
def localStandardLFactor (q : ℕ) {m : ℕ} (α : Fin (2 * m) → ℂ) (s : ℂ) : ℂ :=
  ∏ i : Fin (2 * m), localEulerFactor q (α i) (s + 1 / 2)
/-- Nonvanishing of `localStandardLFactor q α s` on $\mathrm{Re}(s) > -1/2$ ($q \ge 2$). -/
theorem localStandardLFactor_ne_zero {q m : ℕ} {α : Fin (2 * m) → ℂ} {s : ℂ}
    (hq : 2 ≤ q) (hs : -1 / 2 < s.re) (hα : ∀ i : Fin (2 * m), ‖α i‖ ≤ 1) :
    localStandardLFactor q α s ≠ 0 := by
  unfold localStandardLFactor
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have hre : 0 < (s + 1 / 2).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]
    linarith
  exact localEulerFactor_ne_zero hq hre (hα i)
/-- Holomorphy of `localStandardLFactor q α` on $\mathrm{Re}(s) > -1/2$ ($q \ge 2$). -/
theorem differentiableAt_standardLFactor {q m : ℕ} {α : Fin (2 * m) → ℂ} {s : ℂ}
    (hq : 2 ≤ q) (hs : -1 / 2 < s.re) (hα : ∀ i : Fin (2 * m), ‖α i‖ ≤ 1) :
    DifferentiableAt ℂ (localStandardLFactor q α) s := by
  unfold localStandardLFactor
  refine diff_at_finset_prod Finset.univ fun i _ => ?_
  have hre : 0 < (s + 1 / 2).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]
    linarith
  have hshift : DifferentiableAt ℂ (fun z : ℂ => z + (1 / 2 : ℂ)) s :=
    differentiableAt_id.add (differentiableAt_const _)
  exact DifferentiableAt.comp (g := localEulerFactor q (α i))
    (f := fun z : ℂ => z + (1 / 2 : ℂ)) s
    (differentiableAt_eulerFactor (s := s + (1 / 2 : ℂ)) hq hre (hα i)) hshift
/-- Unramified Rallis--Gindikin--Karpelevich local zeta integral $Z_v^0(s)$. -/
def unramifiedLocalZeta (q : ℕ) (ε : ℂ) {m : ℕ} (α : Fin (2 * m) → ℂ) (s : ℂ) : ℂ :=
  localDoublingDenom q ε m s * localStandardLFactor q α s
/-- Unramified doubling identity $d_{m, v}(s) Z_v^0(s) = L_v(s + 1/2)$ ($d_{m, v}(s) \ne 0$). -/
theorem unramified_doubling_identity {q m : ℕ} {ε s : ℂ} (α : Fin (2 * m) → ℂ)
    (hd : localDoublingNorm q ε m s ≠ 0) :
    localDoublingNorm q ε m s * unramifiedLocalZeta q ε α s = localStandardLFactor q α s := by
  unfold unramifiedLocalZeta
  rw [← mul_assoc, mul_comm (localDoublingNorm q ε m s), localDoublingDenom_mul_norm hd, one_mul]
/-- Divided identity $Z_v^0(s) = d_{m, v}(s)^{-1} L_v(s + 1/2)$ ($d_{m, v}(s) \ne 0$). -/
theorem unramifiedLocalZeta_eq_inv_mul {q m : ℕ} {ε s : ℂ} (α : Fin (2 * m) → ℂ)
    (hd : localDoublingNorm q ε m s ≠ 0) :
    unramifiedLocalZeta q ε α s = (localDoublingNorm q ε m s)⁻¹ * localStandardLFactor q α s :=
  eq_inv_mul_of_mul hd (unramified_doubling_identity α hd)
/-- Nonvanishing of `unramifiedLocalZeta q ε α s` on $\mathrm{Re}(s) > -1/2$ ($q \ge 2$). -/
theorem unramifiedLocalZeta_ne_zero {q m : ℕ} {ε s : ℂ} {α : Fin (2 * m) → ℂ}
    (hq : 2 ≤ q) (hε : ε ^ 2 = 1) (hs : -1 / 2 < s.re) (hα : ∀ i : Fin (2 * m), ‖α i‖ ≤ 1) :
    unramifiedLocalZeta q ε α s ≠ 0 :=
  mul_ne_zero (localDoublingDenom_ne_zero hq hε m (by linarith))
    (localStandardLFactor_ne_zero hq hs hα)
/-! ### 2. Global Orbit Unfolding and Cuspidal Boundary Annihilation on Finite Groups -/
/-- Partial doubling integral over an orbital slice $\Omega \subseteq H \times H$ ($H \le G$). -/
def orbitSliceIntegral {G : Type*} [Group G] (H : Subgroup G) (ι : H → H → G)
    (E φ₁ φ₂ : G → ℂ) (Ω : Finset (H × H)) : ℂ :=
  ∑ p ∈ Ω, E (ι p.1 p.2) * φ₁ (p.1 : G) * starRingEnd ℂ (φ₂ (p.2 : G))
/-- Full group-level Rallis doubling integral over $H \times H$ ($H \le G$). -/
def groupDoublingIntegral {G : Type*} [Group G] (H : Subgroup G) [Fintype H]
    (ι : H → H → G) (E φ₁ φ₂ : G → ℂ) : ℂ :=
  orbitSliceIntegral H ι E φ₁ φ₂ Finset.univ
/-- Expansion of `groupDoublingIntegral` as the sum over all pairs $(g_1, g_2) \in H \times H$. -/
@[scoped simp] theorem groupDoublingIntegral_eq_sum {G : Type*} [Group G]
    (H : Subgroup G) [Fintype H] (ι : H → H → G) (E φ₁ φ₂ : G → ℂ) :
    groupDoublingIntegral H ι E φ₁ φ₂ =
      ∑ p : H × H, E (ι p.1 p.2) * φ₁ (p.1 : G) * starRingEnd ℂ (φ₂ (p.2 : G)) := rfl
/-- Cuspidality of $\varphi : G \to \mathbb{C}$ along a finite unipotent subgroup $U \le G$. -/
def IsRallisCuspidal {G : Type*} [Group G] (U : Subgroup G) [Fintype U] (φ : G → ℂ) : Prop :=
  ∀ g : G, ∑ u : U, φ ((u : G) * g) = 0
/-- Closure of `IsRallisCuspidal U` under complex linear combinations. -/
theorem isRallisCuspidal_linear_comb {G : Type*} [Group G] (U : Subgroup G) [Fintype U]
    {φ ψ : G → ℂ} (c₁ c₂ : ℂ) (hφ : IsRallisCuspidal U φ) (hψ : IsRallisCuspidal U ψ) :
    IsRallisCuspidal U (fun g => c₁ * φ g + c₂ * ψ g) := fun g => by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hφ g, hψ g, mul_zero, add_zero]
/-- Left translation in the first factor of $H \times H$ by $u \in U$ when $U \le H$. -/
def fiberLeftShift {G : Type*} [Group G] {H U : Subgroup G} (hU : U ≤ H)
    (u : U) (p : H × H) : H × H := (⟨(u : G), hU u.2⟩ * p.1, p.2)
/-- Identity action `fiberLeftShift hU 1 p = p`. -/
@[scoped simp] theorem fiberLeftShift_one {G : Type*} [Group G] {H U : Subgroup G} (hU : U ≤ H)
    (p : H × H) : fiberLeftShift hU 1 p = p := by
  cases p
  ext
  · simp [fiberLeftShift]
  · rfl
/-- Associativity of `fiberLeftShift` under multiplication in $U$. -/
theorem fiberLeftShift_mul {G : Type*} [Group G] {H U : Subgroup G} (hU : U ≤ H)
    (u₁ u₂ : U) (p : H × H) :
    fiberLeftShift hU (u₁ * u₂) p = fiberLeftShift hU u₁ (fiberLeftShift hU u₂ p) := by
  cases p
  ext
  · simp [fiberLeftShift, mul_assoc]
  · rfl
/-- Injectivity of `fiberLeftShift hU u` on $H \times H$. -/
theorem fiberLeftShift_injective {G : Type*} [Group G] {H U : Subgroup G} (hU : U ≤ H)
    (u : U) : Function.Injective (fiberLeftShift hU u) := fun p₁ p₂ heq => by
  have h1 := congrArg (fiberLeftShift hU u⁻¹) heq
  rw [← fiberLeftShift_mul, inv_mul_cancel, fiberLeftShift_one,
    ← fiberLeftShift_mul, inv_mul_cancel, fiberLeftShift_one] at h1
  exact h1
/-- Left-$U$-invariance of a slice $\Omega \subseteq H \times H$ and kernel $E \circ \iota$. -/
def IsFiberInvariantSlice {G : Type*} [Group G] {H U : Subgroup G} (hU : U ≤ H)
    (ι : H → H → G) (E : G → ℂ) (Ω : Finset (H × H)) : Prop :=
  (∀ (u : U), ∀ p ∈ Ω, fiberLeftShift hU u p ∈ Ω) ∧ ∀ (u : U), ∀ p ∈ Ω,
      E (ι (fiberLeftShift hU u p).1 (fiberLeftShift hU u p).2) = E (ι p.1 p.2)
private lemma orbit_slice_eq_shifted {G : Type*} [Group G] {H U : Subgroup G}
    (hU : U ≤ H) {ι : H → H → G} {E : G → ℂ} {Ω : Finset (H × H)}
    (hinv : IsFiberInvariantSlice hU ι E Ω) (φ₁ φ₂ : G → ℂ) (u : U) :
    orbitSliceIntegral H ι E φ₁ φ₂ Ω =
      ∑ p ∈ Ω, E (ι p.1 p.2) * φ₁ ((u : G) * (p.1 : G)) * starRingEnd ℂ (φ₂ (p.2 : G)) := by
  unfold orbitSliceIntegral
  symm
  refine Finset.sum_bij (fun p _ => fiberLeftShift hU u p)
    (fun p hp => hinv.1 u p hp) (fun p₁ _ p₂ _ heq => fiberLeftShift_injective hU u heq) ?_ ?_
  · intro q hq
    refine ⟨fiberLeftShift hU u⁻¹ q, hinv.1 u⁻¹ q hq, ?_⟩
    rw [← fiberLeftShift_mul, mul_inv_cancel, fiberLeftShift_one]
  · intro p hp
    rw [hinv.2 u p hp]
    rfl
/-- Boundary orbit vanishing: cuspidality of $\varphi_1$ along $U \le H$ kills the slice sum. -/
theorem boundaryOrbitIntegral_eq_zero {G : Type*} [Group G] {H U : Subgroup G} [Fintype U]
    (hU : U ≤ H) {ι : H → H → G} {E φ₁ φ₂ : G → ℂ} {Ω : Finset (H × H)}
    (hinv : IsFiberInvariantSlice hU ι E Ω) (hcusp : IsRallisCuspidal U φ₁) :
    orbitSliceIntegral H ι E φ₁ φ₂ Ω = 0 := by
  have hsum_u : (Fintype.card U : ℂ) * orbitSliceIntegral H ι E φ₁ φ₂ Ω = ∑ u : U, ∑ p ∈ Ω,
        E (ι p.1 p.2) * φ₁ ((u : G) * (p.1 : G)) * starRingEnd ℂ (φ₂ (p.2 : G)) := by
    trans (∑ _u : U, orbitSliceIntegral H ι E φ₁ φ₂ Ω)
    · simp [Finset.sum_const, nsmul_eq_mul]
    · exact Finset.sum_congr rfl fun u _ => orbit_slice_eq_shifted hU hinv φ₁ φ₂ u
  rw [Finset.sum_comm] at hsum_u
  have hinner : ∑ p ∈ Ω, ∑ u : U,
      E (ι p.1 p.2) * φ₁ ((u : G) * (p.1 : G)) * starRingEnd ℂ (φ₂ (p.2 : G)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hfactor : (∑ u : U,
        E (ι p.1 p.2) * φ₁ ((u : G) * (p.1 : G)) * starRingEnd ℂ (φ₂ (p.2 : G))) =
        E (ι p.1 p.2) * starRingEnd ℂ (φ₂ (p.2 : G)) * ∑ u : U, φ₁ ((u : G) * (p.1 : G)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hfactor, hcusp (p.1 : G), mul_zero]
  rw [hinner] at hsum_u
  exact (mul_eq_zero.mp hsum_u).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
/-- Disjoint stratification of $H \times H$ into $m + 1$ slices $\Omega_0, \dots, \Omega_m$. -/
def IsOrbitStratification {G : Type*} [Group G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    (m : ℕ) (Ω : Fin (m + 1) → Finset (H × H)) : Prop :=
  (Pairwise fun r₁ r₂ : Fin (m + 1) => Disjoint (Ω r₁) (Ω r₂)) ∧
    Finset.univ.biUnion Ω = Finset.univ
/-- Decomposition of `groupDoublingIntegral` across all $m + 1$ double-coset slices. -/
theorem groupDoublingIntegral_orbit_sum {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] {m : ℕ} {Ω : Fin (m + 1) → Finset (H × H)}
    (hstrat : IsOrbitStratification H m Ω) (ι : H → H → G) (E φ₁ φ₂ : G → ℂ) :
    groupDoublingIntegral H ι E φ₁ φ₂ =
      ∑ r : Fin (m + 1), orbitSliceIntegral H ι E φ₁ φ₂ (Ω r) := by
  unfold groupDoublingIntegral orbitSliceIntegral
  rw [← hstrat.2]
  exact Finset.sum_biUnion fun r₁ _ r₂ _ hne => hstrat.1 hne
/-- Global unfolding: cuspidality on all $m$ boundary fibers collapses the sum to $r = m$. -/
theorem doublingIntegral_eq_openOrbit {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] {m : ℕ} {Ω : Fin (m + 1) → Finset (H × H)}
    {U : Fin m → Subgroup G} [∀ r, Fintype (U r)] (hUH : ∀ r : Fin m, U r ≤ H)
    {ι : H → H → G} {E φ₁ φ₂ : G → ℂ} (hstrat : IsOrbitStratification H m Ω)
    (hinv : ∀ r : Fin m, IsFiberInvariantSlice (hUH r) ι E (Ω r.castSucc))
    (hcusp : ∀ r : Fin m, IsRallisCuspidal (U r) φ₁) :
    groupDoublingIntegral H ι E φ₁ φ₂ = orbitSliceIntegral H ι E φ₁ φ₂ (Ω (Fin.last m)) := by
  rw [groupDoublingIntegral_orbit_sum H hstrat ι E φ₁ φ₂, Fin.sum_univ_castSucc]
  have hbdry : ∑ r : Fin m, orbitSliceIntegral H ι E φ₁ φ₂ (Ω r.castSucc) = 0 :=
    Finset.sum_eq_zero fun r _ => boundaryOrbitIntegral_eq_zero (hUH r) (hinv r) (hcusp r)
  rw [hbdry, zero_add]
/-- Hermitian inner product $\langle \psi_1, \psi_2 \rangle_H$ over a finite subgroup $H \le G$. -/
def rallisInnerProd {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (ψ₁ ψ₂ : G → ℂ) : ℂ :=
  ∑ h : H, ψ₁ (h : G) * starRingEnd ℂ (ψ₂ (h : G))
/-- Right-translation matrix coefficient $\langle R(g)\varphi_1, \varphi_2 \rangle_H$. -/
def matrixCoeff {G : Type*} [Group G] (H : Subgroup G) [Fintype H]
    (φ₁ φ₂ : G → ℂ) (g : H) : ℂ := rallisInnerProd H (fun x => φ₁ (x * (g : G))) φ₂
/-- At the identity $g = 1$, `matrixCoeff H φ₁ φ₂ 1` equals `rallisInnerProd H φ₁ φ₂`. -/
@[scoped simp] theorem matrixCoeff_one {G : Type*} [Group G] (H : Subgroup G) [Fintype H]
    (φ₁ φ₂ : G → ℂ) : matrixCoeff H φ₁ φ₂ 1 = rallisInnerProd H φ₁ φ₂ := by
  simp [matrixCoeff, rallisInnerProd]
/-- Rank-one matrix-coefficient zeta integral over a finite subgroup $H \le G$. -/
def matrixCoeffZeta {G : Type*} [Group G] (H : Subgroup G) [Fintype H]
    (f : H → ℂ) (φ₁ φ₂ : G → ℂ) : ℂ := ∑ g : H, f g * matrixCoeff H φ₁ φ₂ g
/-- Open-orbit slice $\{(g_1, g_2) \in H \times H \mid g_2^{-1} g_1 \in S_0\}$. -/
def openDiagSlice {G : Type*} [Group G] [DecidableEq G] (H : Subgroup G) [Fintype H]
    (S₀ : Finset H) : Finset (H × H) :=
  Finset.univ.filter (fun p : H × H => p.2⁻¹ * p.1 ∈ S₀)
/-- Membership in `openDiagSlice H S₀` via the $\triangle H$-invariant $g_2^{-1} g_1$. -/
@[scoped simp] theorem mem_openDiagSlice_iff {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] (S₀ : Finset H) (p : H × H) :
    p ∈ openDiagSlice H S₀ ↔ p.2⁻¹ * p.1 ∈ S₀ := by simp [openDiagSlice]
/-- Open-orbit $\triangle H$-unfolding to `matrixCoeffZeta H f φ₁ φ₂` on $S_0 \subseteq H$. -/
theorem openOrbit_eq_matrixCoeffZeta {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] (S₀ : Finset H) {ι : H → H → G} {E φ₁ φ₂ : G → ℂ} {f : H → ℂ}
    (hker : ∀ (h g : H), g ∈ S₀ → E (ι (h * g) h) = f g) (hsupp : ∀ g : H, g ∉ S₀ → f g = 0) :
    orbitSliceIntegral H ι E φ₁ φ₂ (openDiagSlice H S₀) = matrixCoeffZeta H f φ₁ φ₂ := by
  unfold orbitSliceIntegral matrixCoeffZeta matrixCoeff rallisInnerProd
  have hbij : ∑ p ∈ openDiagSlice H S₀,
        E (ι p.1 p.2) * φ₁ (p.1 : G) * starRingEnd ℂ (φ₂ (p.2 : G)) =
      ∑ q ∈ (Finset.univ : Finset H) ×ˢ S₀,
        f q.2 * (φ₁ ((q.1 : G) * (q.2 : G)) * starRingEnd ℂ (φ₂ (q.1 : G))) := by
    symm
    refine Finset.sum_bij (fun q _ => (q.1 * q.2, q.1))
      (fun q hq => by
        rw [mem_openDiagSlice_iff, inv_mul_cancel_left]
        exact (Finset.mem_product.mp hq).2)
      (fun q₁ _ q₂ _ heq => by
        have h1 : q₁.1 = q₂.1 := congrArg Prod.snd heq
        have h2 : q₁.1 * q₁.2 = q₂.1 * q₂.2 := congrArg Prod.fst heq
        rw [h1] at h2
        exact Prod.ext h1 (mul_left_cancel h2))
      (fun p hp => ⟨(p.2, p.2⁻¹ * p.1),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_openDiagSlice_iff H S₀ p).mp hp⟩,
        Prod.ext (mul_inv_cancel_left p.2 p.1) rfl⟩)
      fun q hq => by
        rw [hker q.1 q.2 (Finset.mem_product.mp hq).2]
        simp [Subgroup.coe_mul, mul_assoc]
  rw [hbij, Finset.sum_product, Finset.sum_comm, show
    (∑ g ∈ S₀, ∑ h : H, f g * (φ₁ ((h : G) * (g : G)) * starRingEnd ℂ (φ₂ (h : G)))) =
      ∑ g ∈ S₀, f g * ∑ h : H, φ₁ ((h : G) * (g : G)) * starRingEnd ℂ (φ₂ (h : G)) from
    Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]]
  exact Finset.sum_subset (Finset.subset_univ S₀) fun g _ hgnot => by rw [hsupp g hgnot, zero_mul]
/-- Full $(m + 1)$-orbit unfolding of `groupDoublingIntegral` to `matrixCoeffZeta H f φ₁ φ₂`. -/
theorem doublingUnfolding_eq_zeta {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] {m : ℕ} {Ω : Fin (m + 1) → Finset (H × H)}
    {U : Fin m → Subgroup G} [∀ r, Fintype (U r)] (hUH : ∀ r : Fin m, U r ≤ H)
    {S₀ : Finset H} {ι : H → H → G} {E φ₁ φ₂ : G → ℂ} {f : H → ℂ}
    (hstrat : IsOrbitStratification H m Ω)
    (hinv : ∀ r : Fin m, IsFiberInvariantSlice (hUH r) ι E (Ω r.castSucc))
    (hcusp : ∀ r : Fin m, IsRallisCuspidal (U r) φ₁) (hopen : Ω (Fin.last m) = openDiagSlice H S₀)
    (hker : ∀ (h g : H), g ∈ S₀ → E (ι (h * g) h) = f g) (hsupp : ∀ g : H, g ∉ S₀ → f g = 0) :
    groupDoublingIntegral H ι E φ₁ φ₂ = matrixCoeffZeta H f φ₁ φ₂ := by
  rw [doublingIntegral_eq_openOrbit H hUH hstrat hinv hcusp, hopen]
  exact openOrbit_eq_matrixCoeffZeta H S₀ hker hsupp
/-! ### 3. Finite-$S$ Eulerian Doubling Identity and Lapid--Rallis Local $\gamma$-Factors -/
/-- Rallis convergence domain: $m \ge 2$, $\mathrm{Re}(s) > m/2$, $s \ne 0$, and $s \ne 1$. -/
def InRallisConvRegion (m : ℕ) (s : ℂ) : Prop := 2 ≤ m ∧ (m : ℝ) / 2 < s.re ∧ s ≠ 0 ∧ s ≠ 1
/-- Every $s$ with $\mathrm{Re}(s) > m/2$ and $m \ge 2$ satisfies `InRallisConvRegion m s`. -/
theorem inRallisConvRegion_of_re_gt {m : ℕ} {s : ℂ} (hm : 2 ≤ m) (hs : (m : ℝ) / 2 < s.re) :
    InRallisConvRegion m s := by
  have hm_re : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hre1 : 1 < s.re := by linarith
  refine ⟨hm, hs, fun h0 => ?_, fun h1 => ?_⟩
  · rw [h0, Complex.zero_re] at hre1
    linarith
  · rw [h1, Complex.one_re] at hre1
    linarith
/-- Truncated $S$-partial doubling normalizer $d_m^{S, T}(s) = \prod_{v \in T} d_{m, v}(s)$. -/
def partialDoublingNorm {V : Type*} (q : V → ℕ) (ε : V → ℂ) (m : ℕ) (T : Finset V) (s : ℂ) : ℂ :=
  ∏ v ∈ T, localDoublingNorm (q v) (ε v) m s
/-- Truncated $S$-partial standard $L$-product $L^{S, T}(s + 1/2)$ over $T$. -/
def partialStandardLFactor {V : Type*} (q : V → ℕ) {m : ℕ}
    (α : V → Fin (2 * m) → ℂ) (T : Finset V) (s : ℂ) : ℂ :=
  ∏ v ∈ T, localStandardLFactor (q v) (α v) s
/-- Eulerian global doubling zeta combining unramified factors on $T$ and ramified on $S$. -/
def eulerianGlobalZeta {V : Type*} (q : V → ℕ) (ε : V → ℂ) {m : ℕ}
    (α : V → Fin (2 * m) → ℂ) (ZRam : V → ℂ → ℂ) (S T : Finset V) (s : ℂ) : ℂ :=
  (∏ v ∈ T, unramifiedLocalZeta (q v) (ε v) (α v) s) * ∏ v ∈ S, ZRam v s
/-- Nonvanishing of `partialDoublingNorm q ε m T s` on $2\,\mathrm{Re}(s) + 1 > 0$. -/
theorem partialDoublingNorm_ne_zero {V : Type*} {q : V → ℕ} {ε : V → ℂ}
    (m : ℕ) (T : Finset V) {s : ℂ} (hq : ∀ v ∈ T, 2 ≤ q v)
    (hε : ∀ v ∈ T, (ε v) ^ 2 = 1) (hs : 0 < 2 * s.re + 1) : partialDoublingNorm q ε m T s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v hv => localDoublingNorm_ne_zero (hq v hv) (hε v hv) m hs
/-- Holomorphy of `partialDoublingNorm q ε m T` on $2\,\mathrm{Re}(s) + 1 > 0$. -/
theorem differentiableAt_partialNorm {V : Type*} {q : V → ℕ} {ε : V → ℂ}
    (m : ℕ) (T : Finset V) {s : ℂ} (hq : ∀ v ∈ T, 2 ≤ q v)
    (hε : ∀ v ∈ T, (ε v) ^ 2 = 1) (hs : 0 < 2 * s.re + 1) :
    DifferentiableAt ℂ (partialDoublingNorm q ε m T) s :=
  diff_at_finset_prod T fun v hv => differentiableAt_doublingNorm (hq v hv) (hε v hv) m hs
/-- Nonvanishing of `partialStandardLFactor q α T s` on $\mathrm{Re}(s) > -1/2$. -/
theorem partialStandardLFactor_ne_zero {V : Type*} {q : V → ℕ} {m : ℕ}
    {α : V → Fin (2 * m) → ℂ} (T : Finset V) {s : ℂ} (hq : ∀ v ∈ T, 2 ≤ q v)
    (hs : -1 / 2 < s.re) (hα : ∀ v ∈ T, ∀ i : Fin (2 * m), ‖α v i‖ ≤ 1) :
    partialStandardLFactor q α T s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v hv => localStandardLFactor_ne_zero (hq v hv) hs (hα v hv)
/-- Eulerian Rallis doubling identity relating $d_m^{S, T}$, $Z^{S, T}$, and $L^{S, T}$. -/
theorem eulerian_rallis_doubling_id {V : Type*} {q : V → ℕ} {ε : V → ℂ} {m : ℕ}
    (α : V → Fin (2 * m) → ℂ) (ZRam : V → ℂ → ℂ) (S T : Finset V) {s : ℂ}
    (hd : partialDoublingNorm q ε m T s ≠ 0) :
    partialDoublingNorm q ε m T s * eulerianGlobalZeta q ε α ZRam S T s =
      partialStandardLFactor q α T s * ∏ v ∈ S, ZRam v s := by
  have hloc : ∀ v ∈ T, localDoublingNorm (q v) (ε v) m s ≠ 0 := Finset.prod_ne_zero_iff.mp hd
  unfold partialDoublingNorm eulerianGlobalZeta partialStandardLFactor
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun v hv => unramified_doubling_identity (α v) (hloc v hv)
/-- Divided Eulerian doubling formula under explicit nonvanishing `partialDoublingNorm ≠ 0`. -/
theorem eulerian_rallis_zeta_div {V : Type*} {q : V → ℕ} {ε : V → ℂ} {m : ℕ}
    (α : V → Fin (2 * m) → ℂ) (ZRam : V → ℂ → ℂ) (S T : Finset V) {s : ℂ}
    (hd : partialDoublingNorm q ε m T s ≠ 0) :
    eulerianGlobalZeta q ε α ZRam S T s = (partialDoublingNorm q ε m T s)⁻¹ *
        (partialStandardLFactor q α T s * ∏ v ∈ S, ZRam v s) :=
  eq_inv_mul_of_mul hd (eulerian_rallis_doubling_id α ZRam S T hd)
/-- Number-field divided doubling identity over disjoint prime sets $S, T$ of $\mathcal{O}_F$. -/
theorem numberField_doubling_div {F : Type*} [Field F] [NumberField F] {m : ℕ}
    {ε : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → ℂ}
    (α : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → Fin (2 * m) → ℂ)
    (ZRam : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → ℂ → ℂ)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (hdisj : Disjoint S T) {s : ℂ} (hconv : InRallisConvRegion m s) (hε : ∀ v ∈ T, (ε v) ^ 2 = 1) :
    (∀ v, v ∈ S → v ∉ T) ∧ partialDoublingNorm finitePlaceNorm ε m T s ≠ 0 ∧
      eulerianGlobalZeta finitePlaceNorm ε α ZRam S T s =
        (partialDoublingNorm finitePlaceNorm ε m T s)⁻¹ *
          (partialStandardLFactor finitePlaceNorm α T s * ∏ v ∈ S, ZRam v s) := by
  have hm_re : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hconv.1
  have hre : 0 < 2 * s.re + 1 := by
    have hgt := hconv.2.1
    linarith
  have hd : partialDoublingNorm finitePlaceNorm ε m T s ≠ 0 :=
    partialDoublingNorm_ne_zero m T (fun v _ => two_le_finitePlaceNorm v) hε hre
  exact ⟨fun v hvS => Finset.disjoint_left.mp hdisj hvS, hd,
    eulerian_rallis_zeta_div α ZRam S T hd⟩
/-- Global meromorphic doubling relation requiring `Finite S` and bad-place `finprod` identity. -/
def IsGlobalDoublingId {S : Type*} (dNorm ZGlob LShift : ℂ → ℂ)
    (ZLocal : S → ℂ → ℂ) (s : ℂ) : Prop :=
  Finite S ∧ dNorm s * ZGlob s = LShift s * ∏ᶠ v : S, ZLocal v s
/-- Divided global doubling identity over `[Fintype S]` under explicit $d_m^S(s) \ne 0$. -/
theorem globalDoubling_div_finprod {S : Type*} [Fintype S] {dNorm ZGlob LShift : ℂ → ℂ}
    {ZLocal : S → ℂ → ℂ} {s : ℂ} (hd : dNorm s ≠ 0)
    (hid : IsGlobalDoublingId dNorm ZGlob LShift ZLocal s) :
    ZGlob s = (dNorm s)⁻¹ * LShift s * ∏ v : S, ZLocal v s := by
  rw [← finprod_eq_prod_of_fintype, mul_assoc]
  exact eq_inv_mul_of_mul hd hid.2
/-- Lapid--Rallis local functional equation $Z_v^\vee(1 - s) = \gamma_v(s + 1/2) Z_v(s)$. -/
def IsLocalFuncEq (Z ZDual γ : ℂ → ℂ) : Prop := ∀ s : ℂ, ZDual (1 - s) = γ (s + 1 / 2) * Z s
/-- Local $\gamma$-factor involutivity $\gamma_v(s + 1/2)\gamma_v(1/2 - s) = \omega_{\pi_v}(-1)$. -/
def HasGammaInvolutivity (γ : ℂ → ℂ) (ωNegOne : ℂ) : Prop :=
  ∀ s : ℂ, γ (s + 1 / 2) * γ (1 / 2 - s) = ωNegOne
/-- Nonvanishing $\gamma_v(s + 1/2) \ne 0$ of an involutive $\gamma$-factor when $\omega \ne 0$. -/
theorem gamma_ne_zero_of_involutive {γ : ℂ → ℂ} {ω : ℂ}
    (hγ : HasGammaInvolutivity γ ω) (hω : ω ≠ 0) (s : ℂ) : γ (s + 1 / 2) ≠ 0 := by
  intro hzero
  have hid := hγ s
  rw [hzero, zero_mul] at hid
  exact hω hid.symm
/-- At the symmetry center $s = 0$ ($w = 1/2$), $\gamma_v(1/2)^2 = \omega_{\pi_v}(-1)$. -/
theorem gamma_half_sq_eq {γ : ℂ → ℂ} {ω : ℂ} (hγ : HasGammaInvolutivity γ ω) :
    γ (1 / 2) ^ 2 = ω := by
  have h0 := hγ 0
  ring_nf at h0 ⊢
  exact h0
/-- Conductor-type exponential $\gamma$-factor $\gamma(w) = \varepsilon \exp(c(w - 1/2))$. -/
def expGammaFactor (ε c w : ℂ) : ℂ := ε * Complex.exp (c * (w - 1 / 2))
/-- Exact involutivity $\gamma(s + 1/2)\gamma(1/2 - s) = \varepsilon^2$ for `expGammaFactor ε c`. -/
theorem hasGammaInvolutivity_expGamma (ε c : ℂ) :
    HasGammaInvolutivity (expGammaFactor ε c) (ε ^ 2) := fun s => by
  unfold expGammaFactor
  have h1 : s + (1 / 2 : ℂ) - 1 / 2 = s := by ring
  have h2 : (1 / 2 : ℂ) - s - 1 / 2 = -s := by ring
  rw [h1, h2]
  calc
    ε * Complex.exp (c * s) * (ε * Complex.exp (c * -s))
      = ε ^ 2 * (Complex.exp (c * s) * Complex.exp (c * -s)) := by ring
    _ = ε ^ 2 * Complex.exp (c * s + c * -s) := by rw [← Complex.exp_add]
    _ = ε ^ 2 * Complex.exp 0 := by ring_nf
    _ = ε ^ 2 := by rw [Complex.exp_zero, mul_one]
/-- Product of Lapid--Rallis local functional equations across a finite type `[Finite S]`. -/
theorem finprod_local_functional_eq {S : Type*} [Finite S]
    {Z ZDual γ : S → ℂ → ℂ} (hfe : ∀ v : S, IsLocalFuncEq (Z v) (ZDual v) (γ v)) (s : ℂ) :
    ∏ᶠ v : S, ZDual v (1 - s) = (∏ᶠ v : S, γ v (s + 1 / 2)) * ∏ᶠ v : S, Z v s := by
  cases nonempty_fintype S
  simp only [finprod_eq_prod_of_fintype]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => hfe v s
/-- Bad-place $\gamma$-involutivity under conservation $\prod_{v \in S} \omega_v = 1$. -/
theorem finprod_gamma_involutive {S : Type*} [Finite S] {γ : S → ℂ → ℂ} {ω : S → ℂ}
    (hγ : ∀ v : S, HasGammaInvolutivity (γ v) (ω v)) (hω : ∏ᶠ v : S, ω v = 1) (s : ℂ) :
    (∏ᶠ v : S, γ v (s + 1 / 2)) * (∏ᶠ v : S, γ v (1 / 2 - s)) = 1 ∧
      ∏ᶠ v : S, γ v (s + 1 / 2) ≠ 0 := by
  cases nonempty_fintype S
  simp only [finprod_eq_prod_of_fintype] at hω ⊢
  have hprod : (∏ v : S, γ v (s + 1 / 2)) * (∏ v : S, γ v (1 / 2 - s)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    trans (∏ v : S, ω v)
    · exact Finset.prod_congr rfl fun v _ => hγ v s
    · exact hω
  refine ⟨hprod, fun hzero => ?_⟩
  rw [hzero, zero_mul] at hprod
  exact zero_ne_one hprod
/-- Equivalence between $\prod_{v \in S} \gamma_v(s + 1/2) = 1$ and global doubling symmetry. -/
theorem gamma_prod_eq_one_iff_func {S : Type*} [Finite S]
    {dNorm dDual ZGlob ZDual LShift LDual : ℂ → ℂ} {ZLocal ZLocalDual γ : S → ℂ → ℂ} {s : ℂ}
    (hid : IsGlobalDoublingId dNorm ZGlob LShift ZLocal s)
    (hdual : IsGlobalDoublingId dDual ZDual LDual ZLocalDual (1 - s))
    (hloc : ∀ v : S, IsLocalFuncEq (ZLocal v) (ZLocalDual v) (γ v))
    (hL : LDual (1 - s) = LShift s) (hLne : LShift s ≠ 0) (hZne : ∀ v : S, ZLocal v s ≠ 0) :
    ∏ᶠ v : S, γ v (s + 1 / 2) = 1 ↔ dDual (1 - s) * ZDual (1 - s) = dNorm s * ZGlob s := by
  have hfe := finprod_local_functional_eq hloc s
  have hprod_ne : ∏ᶠ v : S, ZLocal v s ≠ 0 := by
    cases nonempty_fintype S
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => hZne v
  constructor
  · intro hgam
    rw [hdual.2, hL, hfe, hgam, one_mul, ← hid.2]
  · intro hglob
    rw [hdual.2, hL, hfe, hid.2] at hglob
    have heq : (LShift s * ∏ᶠ v : S, ZLocal v s) * ∏ᶠ v : S, γ v (s + 1 / 2) =
        (LShift s * ∏ᶠ v : S, ZLocal v s) * 1 := by linear_combination hglob
    exact mul_left_cancel₀ (mul_ne_zero hLne hprod_ne) heq
/-- Divided global meromorphic functional equation from $\prod_{v \in S} \gamma_v(s + 1/2) = 1$. -/
theorem global_functional_eq_div {S : Type*} [Finite S]
    {dNorm dDual ZGlob ZDual LShift LDual : ℂ → ℂ} {ZLocal ZLocalDual γ : S → ℂ → ℂ} {s : ℂ}
    (hid : IsGlobalDoublingId dNorm ZGlob LShift ZLocal s)
    (hdual : IsGlobalDoublingId dDual ZDual LDual ZLocalDual (1 - s))
    (hloc : ∀ v : S, IsLocalFuncEq (ZLocal v) (ZLocalDual v) (γ v))
    (hL : LDual (1 - s) = LShift s) (hgam : ∏ᶠ v : S, γ v (s + 1 / 2) = 1)
    (hdDual : dDual (1 - s) ≠ 0) : ZDual (1 - s) = (dDual (1 - s))⁻¹ * (dNorm s * ZGlob s) := by
  have hfe := finprod_local_functional_eq hloc s
  have hsym : dDual (1 - s) * ZDual (1 - s) = dNorm s * ZGlob s := by
    rw [hdual.2, hL, hfe, hgam, one_mul, ← hid.2]
  exact eq_inv_mul_of_mul hdDual hsym
/-! ### 4. Critical Points $s_0 = (n - m)/2$, Simple-Pole Transfer, and Theta Dichotomy -/
/-- Critical Witt-tower evaluation point $s_0 = (n - m)/2 \in \mathbb{C}$ for ranks $m, n$. -/
def criticalWittPoint (m n : ℕ) : ℂ := ((n : ℂ) - (m : ℂ)) / 2
/-- Real part $\mathrm{Re}(s_0) = (n - m)/2$ of `criticalWittPoint m n`. -/
@[scoped simp] theorem criticalWittPoint_re (m n : ℕ) :
    (criticalWittPoint m n).re = ((n : ℝ) - (m : ℝ)) / 2 := by simp [criticalWittPoint, sub_div]
/-- Imaginary part $\mathrm{Im}(s_0) = 0$ of `criticalWittPoint m n`. -/
@[scoped simp] theorem criticalWittPoint_im (m n : ℕ) :
    (criticalWittPoint m n).im = 0 := by simp [criticalWittPoint, sub_div]
/-- Strict positivity $\mathrm{Re}(s_0) > 0$ whenever $m < n$. -/
theorem criticalWittPoint_re_pos {m n : ℕ} (hmn : m < n) : 0 < (criticalWittPoint m n).re := by
  rw [criticalWittPoint_re]
  have hlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  linarith
/-- At $s_0 = (n - m)/2$ ($m < n$), every Tate shift $2 s_0 + m - j$ has real part $\ge 2$. -/
theorem two_le_tateShift_at_critical {m n : ℕ} (hmn : m < n) (j : Fin m) :
    (2 : ℝ) ≤ (2 * criticalWittPoint m n + (tateShiftIndex m j : ℂ)).re := by
  have hj : j.val + 1 ≤ m := j.isLt
  have hn : m + 1 ≤ n := hmn
  unfold tateShiftIndex
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, criticalWittPoint_re, Complex.natCast_re]
  rw [Nat.cast_sub (Nat.le_of_lt j.isLt)]
  have h1 : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
  have h2 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
/-- Automatic nonvanishing of `partialDoublingNorm` at `criticalWittPoint m n` for $m < n$. -/
theorem partialDoublingNorm_ne_crit {V : Type*} {q : V → ℕ} {ε : V → ℂ} {m n : ℕ}
    (T : Finset V) (hq : ∀ v ∈ T, 2 ≤ q v) (hε : ∀ v ∈ T, (ε v) ^ 2 = 1) (hmn : m < n) :
    partialDoublingNorm q ε m T (criticalWittPoint m n) ≠ 0 := by
  have hpos := criticalWittPoint_re_pos hmn
  exact partialDoublingNorm_ne_zero m T hq hε (by linarith)
/-- Punctured open disk $\{s \in \mathbb{C} \mid s \ne s_0 \wedge \|s - s_0\| < \delta\}$. -/
def puncturedBall (s₀ : ℂ) (δ : ℝ) : Set ℂ := {s : ℂ | s ≠ s₀ ∧ ‖s - s₀‖ < δ}
/-- Membership characterization for `puncturedBall s₀ δ`. -/
@[scoped simp] theorem mem_puncturedBall_iff (s₀ : ℂ) (δ : ℝ) (s : ℂ) :
    s ∈ puncturedBall s₀ δ ↔ s ≠ s₀ ∧ ‖s - s₀‖ < δ := Iff.rfl
private lemma punctured_ball_eq_inter (s₀ : ℂ) (δ : ℝ) :
    puncturedBall s₀ δ = Metric.ball s₀ δ ∩ ({s₀}ᶜ : Set ℂ) := by
  ext s
  simp [puncturedBall, Metric.mem_ball, dist_eq_norm, and_comm]
private lemma nhds_within_punctured_eq {s₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    nhdsWithin s₀ (puncturedBall s₀ δ) = nhdsWithin s₀ ({s₀}ᶜ : Set ℂ) := by
  rw [punctured_ball_eq_inter]
  exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ hδ))
private lemma nhds_within_punctured_ne_bot {s₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    (nhdsWithin s₀ (puncturedBall s₀ δ)).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set ℂ) ∈ nhdsWithin s₀ (puncturedBall s₀ δ) := by
    rw [hbot]
    exact Filter.mem_bot
  rcases Metric.mem_nhdsWithin_iff.mp hempty with ⟨r, hr, hsub⟩
  have hmin : 0 < min r δ := lt_min hr hδ
  have hε_pos : 0 < min r δ / 2 := half_pos hmin
  let z : ℂ := s₀ + ((min r δ / 2 : ℝ) : ℂ)
  have hdiff : z - s₀ = ((min r δ / 2 : ℝ) : ℂ) := add_sub_cancel_left s₀ _
  have hnorm : ‖z - s₀‖ = min r δ / 2 := by
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
  have hz_ball : z ∈ Metric.ball s₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm]
    have hle : min r δ ≤ r := min_le_left r δ
    linarith
  have hz_punc : z ∈ puncturedBall s₀ δ := by
    refine ⟨fun heq => ?_, ?_⟩
    · have h0 : ‖z - s₀‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith
    · rw [hnorm]
      have hle : min r δ ≤ δ := min_le_right r δ
      linarith
  exact hsub ⟨hz_ball, hz_punc⟩
/-- Punctured simple-pole condition at $s_0$ on radius $\delta > 0$ with nonzero residue `res`. -/
def HasPuncturedSimplePole (f : ℂ → ℂ) (s₀ : ℂ) (δ : ℝ) (res : ℂ) : Prop := 0 < δ ∧ res ≠ 0 ∧
    Filter.Tendsto (fun s : ℂ => (s - s₀) * f s) (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds res)
/-- Punctured first-order Laurent expansion $(s - s_0)f(s) = \mathrm{res} + (s - s_0)h(s)$. -/
def HasPuncturedLaurent (f h : ℂ → ℂ) (s₀ : ℂ) (δ : ℝ) (res : ℂ) : Prop :=
  0 < δ ∧ res ≠ 0 ∧ ContinuousAt h s₀ ∧
    ∀ s ∈ puncturedBall s₀ δ, (s - s₀) * f s = res + (s - s₀) * h s
/-- Uniqueness of the residue in `HasPuncturedSimplePole` at a critical point $s_0$. -/
theorem puncturedSimplePole_unique {f : ℂ → ℂ} {s₀ : ℂ} {δ₁ δ₂ : ℝ} {res₁ res₂ : ℂ}
    (h₁ : HasPuncturedSimplePole f s₀ δ₁ res₁) (h₂ : HasPuncturedSimplePole f s₀ δ₂ res₂) :
    res₁ = res₂ := by
  have ht₁ := h₁.2.2
  have ht₂ := h₂.2.2
  rw [nhds_within_punctured_eq h₁.1] at ht₁
  rw [nhds_within_punctured_eq h₂.1] at ht₂
  have hne : (nhdsWithin s₀ ({s₀}ᶜ : Set ℂ)).NeBot := by
    rw [← nhds_within_punctured_eq h₁.1]
    exact nhds_within_punctured_ne_bot h₁.1
  exact tendsto_nhds_unique ht₁ ht₂
/-- Every `HasPuncturedLaurent` expansion induces `HasPuncturedSimplePole` with the same residue. -/
theorem puncturedLaurent_to_simplePole {f h : ℂ → ℂ} {s₀ : ℂ} {δ : ℝ} {res : ℂ}
    (hl : HasPuncturedLaurent f h s₀ δ res) : HasPuncturedSimplePole f s₀ δ res := by
  refine ⟨hl.1, hl.2.1, ?_⟩
  have hlim_sub : Filter.Tendsto (fun s : ℂ => s - s₀)
      (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds 0) := by
    have hc : ContinuousAt (fun s : ℂ => s - s₀) s₀ := continuousAt_id.sub continuousAt_const
    simpa [sub_self] using hc.continuousWithinAt.tendsto
  have hlim_h : Filter.Tendsto h (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds (h s₀)) :=
    hl.2.2.1.continuousWithinAt.tendsto
  have hlim_rhs : Filter.Tendsto (fun s : ℂ => res + (s - s₀) * h s)
      (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds res) := by
    simpa using tendsto_const_nhds.add (hlim_sub.mul hlim_h)
  refine hlim_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hl.2.2.2 s hs).symm
/-- Canonical punctured Laurent expansion for $c (s - s_0)^{-1}$ ($c \ne 0$, $\delta > 0$). -/
theorem hasPuncturedLaurent_inv_sub {s₀ c : ℂ} {δ : ℝ} (hδ : 0 < δ) (hc : c ≠ 0) :
    HasPuncturedLaurent (fun s => c * (s - s₀)⁻¹) (fun _ => 0) s₀ δ c := by
  refine ⟨hδ, hc, continuousAt_const, fun s hs => ?_⟩
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs.1
  change (s - s₀) * (c * (s - s₀)⁻¹) = c + (s - s₀) * 0
  rw [mul_zero, add_zero, ← mul_assoc, mul_comm (s - s₀) c, mul_assoc, mul_inv_cancel₀ hsub,
    mul_one]
/-- Punctured congruence invariance of `HasPuncturedSimplePole` on smaller radii. -/
theorem puncturedSimplePole_congr {f₁ f₂ : ℂ → ℂ} {s₀ : ℂ} {δ₁ δ₂ : ℝ} {res : ℂ}
    (hf : HasPuncturedSimplePole f₁ s₀ δ₁ res) (hδ₂ : 0 < δ₂)
    (heq : ∀ s ∈ puncturedBall s₀ (min δ₁ δ₂), f₁ s = f₂ s) :
    HasPuncturedSimplePole f₂ s₀ (min δ₁ δ₂) res := by
  have hmin : 0 < min δ₁ δ₂ := lt_min hf.1 hδ₂
  refine ⟨hmin, hf.2.1, ?_⟩
  have ht₁ := hf.2.2
  rw [nhds_within_punctured_eq hf.1, ← nhds_within_punctured_eq hmin] at ht₁
  refine ht₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [heq s hs]
/-- Product rule for `HasPuncturedLaurent` with a holomorphic nonvanishing factor via `dslope`. -/
theorem puncturedLaurent_mul_holo {f h g : ℂ → ℂ} {s₀ : ℂ} {δ : ℝ} {res : ℂ}
    (hl : HasPuncturedLaurent f h s₀ δ res) (hg : DifferentiableAt ℂ g s₀) (hg0 : g s₀ ≠ 0) :
    HasPuncturedLaurent (fun s => f s * g s)
      (fun s => res * dslope g s₀ s + h s * g s) s₀ δ (res * g s₀) := by
  have hdslope : ContinuousAt (dslope g s₀) s₀ := continuousAt_dslope_same.mpr hg
  have hcont : ContinuousAt (fun s => res * dslope g s₀ s + h s * g s) s₀ :=
    (continuousAt_const.mul hdslope).add (hl.2.2.1.mul hg.continuousAt)
  refine ⟨hl.1, mul_ne_zero hl.2.1 hg0, hcont, fun s hs => ?_⟩
  have hds : (s - s₀) * dslope g s₀ s = g s - g s₀ := sub_smul_dslope g s₀ s
  have hbase : (s - s₀) * f s = res + (s - s₀) * h s := hl.2.2.2 s hs
  change (s - s₀) * (f s * g s) = res * g s₀ + (s - s₀) * (res * dslope g s₀ s + h s * g s)
  calc
    (s - s₀) * (f s * g s) = ((s - s₀) * f s) * g s := by ring
    _ = (res + (s - s₀) * h s) * g s := by rw [hbase]
    _ = res * g s₀ + res * (g s - g s₀) + (s - s₀) * (h s * g s) := by ring
    _ = res * g s₀ + res * ((s - s₀) * dslope g s₀ s) + (s - s₀) * (h s * g s) := by rw [hds]
    _ = res * g s₀ + (s - s₀) * (res * dslope g s₀ s + h s * g s) := by ring
/-- Product rule for `HasPuncturedSimplePole` with a holomorphic nonvanishing factor at $s_0$. -/
theorem puncturedSimplePole_mul_holo {f g : ℂ → ℂ} {s₀ : ℂ} {δ : ℝ} {res : ℂ}
    (hf : HasPuncturedSimplePole f s₀ δ res) (hg : DifferentiableAt ℂ g s₀) (hg0 : g s₀ ≠ 0) :
    HasPuncturedSimplePole (fun s => f s * g s) s₀ δ (res * g s₀) := by
  refine ⟨hf.1, mul_ne_zero hf.2.1 hg0, ?_⟩
  have hlim_g : Filter.Tendsto g (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds (g s₀)) :=
    hg.continuousAt.continuousWithinAt.tendsto
  refine (hf.2.2.mul hlim_g).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  ring
/-- Harris--Kudla--Sweet Prop. 3.2: critical simple-pole transfer at $s_0 = (n - m)/2$. -/
theorem harrisKudlaSweet_pole_transfer {V : Type*} (S : Finset V) {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) {dNorm ZGlob LShift : ℂ → ℂ} {ZLocal : V → ℂ → ℂ} {δ : ℝ} {resL : ℂ}
    (hid : ∀ s ∈ puncturedBall (criticalWittPoint m n) δ,
      dNorm s * ZGlob s = LShift s * ∏ v ∈ S, ZLocal v s)
    (hL : HasPuncturedSimplePole LShift (criticalWittPoint m n) δ resL)
    (hd_diff : DifferentiableAt ℂ dNorm (criticalWittPoint m n))
    (hd_ne : dNorm (criticalWittPoint m n) ≠ 0)
    (hZ_diff : ∀ v ∈ S, DifferentiableAt ℂ (ZLocal v) (criticalWittPoint m n))
    (hZ_ne : ∀ v ∈ S, ZLocal v (criticalWittPoint m n) ≠ 0) :
    0 < (criticalWittPoint m n).re ∧ (2 : ℝ) ≤ (m : ℝ) ∧ ∃ δ₁ > 0, δ₁ ≤ δ ∧
        (∀ s ∈ puncturedBall (criticalWittPoint m n) δ₁, dNorm s ≠ 0) ∧
        HasPuncturedSimplePole ZGlob (criticalWittPoint m n) δ₁
          ((dNorm (criticalWittPoint m n))⁻¹ * resL *
            ∏ v ∈ S, ZLocal v (criticalWittPoint m n)) := by
  let s₀ : ℂ := criticalWittPoint m n
  refine ⟨criticalWittPoint_re_pos hmn, by exact_mod_cast hm, ?_⟩
  rcases Metric.mem_nhds_iff.mp (hd_diff.continuousAt.eventually_ne hd_ne) with ⟨δd, hδd, hball_ne⟩
  let δ₁ : ℝ := min δ δd
  have hpunc_ne : ∀ s ∈ puncturedBall s₀ δ₁, dNorm s ≠ 0 := fun s hs =>
    hball_ne (mem_ball_iff_norm.mpr (lt_of_lt_of_le hs.2 (min_le_right δ δd)))
  have haux_diff : DifferentiableAt ℂ (fun s => (dNorm s)⁻¹ * ∏ v ∈ S, ZLocal v s) s₀ :=
    (hd_diff.inv hd_ne).mul (diff_at_finset_prod S hZ_diff)
  have haux_ne : (dNorm s₀)⁻¹ * (∏ v ∈ S, ZLocal v s₀) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hd_ne) (Finset.prod_ne_zero_iff.mpr hZ_ne)
  have hpole_congr : HasPuncturedSimplePole ZGlob s₀ δ₁
      (resL * ((dNorm s₀)⁻¹ * ∏ v ∈ S, ZLocal v s₀)) := by
    refine puncturedSimplePole_congr (f₂ := ZGlob)
      (puncturedSimplePole_mul_holo hL haux_diff haux_ne) hδd fun s hs => ?_
    have heq := eq_inv_mul_of_mul (hpunc_ne s hs)
      (hid s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left δ δd)⟩)
    linear_combination -heq
  rw [show resL * ((dNorm s₀)⁻¹ * ∏ v ∈ S, ZLocal v s₀) =
    (dNorm s₀)⁻¹ * resL * ∏ v ∈ S, ZLocal v s₀ by ring] at hpole_congr
  exact ⟨δ₁, lt_min hL.1 hδd, min_le_left δ δd, hpunc_ne, hpole_congr⟩
/-- Global theta-lift transform $\Theta(\varphi)(x) = \sum_{g \in H} \Theta(g, x)\varphi(g)$. -/
def globalThetaLift {G X : Type*} [Group G] (H : Subgroup G) [Fintype H]
    (Θ : G → X → ℂ) (φ : G → ℂ) (x : X) : ℂ :=
  ∑ g : H, Θ (g : G) x * φ (g : G)
/-- Siegel--Weil residual kernel factorization into the $X$-pairing of global theta lifts. -/
theorem doublingResidue_eq_thetaPairing {G X : Type*} [Group G] (H : Subgroup G) [Fintype H]
    [Fintype X] (ι : H → H → G) (ERes φ₁ φ₂ : G → ℂ) (Θ₁ Θ₂ : G → X → ℂ) (hsiegel : ∀ g₁ g₂ : H,
      ERes (ι g₁ g₂) = ∑ x : X, Θ₁ (g₁ : G) x * starRingEnd ℂ (Θ₂ (g₂ : G) x)) :
    groupDoublingIntegral H ι ERes φ₁ φ₂ =
      ∑ x : X, globalThetaLift H Θ₁ φ₁ x * starRingEnd ℂ (globalThetaLift H Θ₂ φ₂ x) := by
  unfold groupDoublingIntegral orbitSliceIntegral globalThetaLift
  have hexp : ∑ p : H × H, ERes (ι p.1 p.2) * φ₁ (p.1 : G) * starRingEnd ℂ (φ₂ (p.2 : G)) =
      ∑ g₁ : H, ∑ g₂ : H, ∑ x : X, (Θ₁ (g₁ : G) x * φ₁ (g₁ : G)) *
          (starRingEnd ℂ (Θ₂ (g₂ : G) x) * starRingEnd ℂ (φ₂ (g₂ : G))) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
    rw [hsiegel g₁ g₂, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hexp]
  trans (∑ x : X, ∑ g₁ : H, ∑ g₂ : H, (Θ₁ (g₁ : G) x * φ₁ (g₁ : G)) *
      (starRingEnd ℂ (Θ₂ (g₂ : G) x) * starRingEnd ℂ (φ₂ (g₂ : G))))
  · trans (∑ g₁ : H, ∑ x : X, ∑ g₂ : H, (Θ₁ (g₁ : G) x * φ₁ (g₁ : G)) *
        (starRingEnd ℂ (Θ₂ (g₂ : G) x) * starRingEnd ℂ (φ₂ (g₂ : G))))
    · exact Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum (starRingEnd ℂ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g₂ _ => by rw [map_mul]
/-- Global theta-lift nonvanishing $\Theta_1(\varphi_1) \ne 0$ from a simple pole. -/
theorem thetaLift_nonvanishing_of_pole {G X : Type*} [Group G] (H : Subgroup G) [Fintype H]
    [Fintype X] (ι : H → H → G) {E : ℂ → G → ℂ} {ERes φ₁ φ₂ : G → ℂ}
    {Θ₁ Θ₂ : G → X → ℂ} {s₀ : ℂ} {δ : ℝ} {resZ : ℂ}
    (heis : ∀ g : G, Filter.Tendsto (fun s : ℂ => (s - s₀) * E s g)
      (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds (ERes g))) (hpole : HasPuncturedSimplePole
      (fun s => groupDoublingIntegral H ι (E s) φ₁ φ₂) s₀ δ resZ) (hsiegel : ∀ g₁ g₂ : H,
      ERes (ι g₁ g₂) = ∑ x : X, Θ₁ (g₁ : G) x * starRingEnd ℂ (Θ₂ (g₂ : G) x)) :
    ∃ x : X, globalThetaLift H Θ₁ φ₁ x ≠ 0 := by
  have hlim_int : Filter.Tendsto (fun s : ℂ => (s - s₀) * groupDoublingIntegral H ι (E s) φ₁ φ₂)
      (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds (groupDoublingIntegral H ι ERes φ₁ φ₂)) := by
    have hterm := tendsto_sum_finset (Finset.univ : Finset (H × H))
      (f := fun p s => ((s - s₀) * E s (ι p.1 p.2)) * (φ₁ (p.1 : G) * starRingEnd ℂ (φ₂ (p.2 : G))))
      fun p _ => (heis (ι p.1 p.2)).mul tendsto_const_nhds
    rw [show (∑ p : H × H, ERes (ι p.1 p.2) * (φ₁ (p.1 : G) * starRingEnd ℂ (φ₂ (p.2 : G)))) =
      groupDoublingIntegral H ι ERes φ₁ φ₂ from Finset.sum_congr rfl fun p _ => by ring] at hterm
    refine hterm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    unfold groupDoublingIntegral orbitSliceIntegral
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hne : (nhdsWithin s₀ (puncturedBall s₀ δ)).NeBot := nhds_within_punctured_ne_bot hpole.1
  have heq_res := (doublingResidue_eq_thetaPairing H ι ERes φ₁ φ₂ Θ₁ Θ₂ hsiegel).symm.trans
    (tendsto_nhds_unique hlim_int hpole.2.2)
  by_contra hall
  have hzero : (∑ x : X,
      globalThetaLift H Θ₁ φ₁ x * starRingEnd ℂ (globalThetaLift H Θ₂ φ₂ x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [not_ne_iff.mp fun hx => hall ⟨x, hx⟩, zero_mul]
  exact hpole.2.1 (heq_res.symm.trans hzero)
/-! ### 5. Global Rallis Doubling Envelopes, Ground Producers, and Sharpness Counterexamples -/
/-- Arithmetic and analytic parameters for a rank-$m$ Rallis doubling configuration. -/
structure RallisDoublingEnvelope where
  /-- Source unitary Hermitian rank $m \ge 2$. -/
  unitaryRank : ℕ
  /-- Target Witt-tower Hermitian dimension $n > m$. -/
  targetWittDim : ℕ
  /-- Two representative unramified residue cardinalities $q_{v_1}, q_{v_2} \ge 2$. -/
  unramifiedPrimes : Fin 2 → ℕ
  /-- Local quadratic Frobenius signs $\varepsilon_{v_1}, \varepsilon_{v_2} \in \{\pm 1\}$. -/
  quadSigns : Fin 2 → ℂ
  /-- Base-change Satake parameter tuple $\alpha : \mathrm{Fin}(2m) \to \mathbb{C}$. -/
  satakeParams : Fin (2 * unitaryRank) → ℂ
  /-- Two ramified local zeta factors $Z_{w_1}(s), Z_{w_2}(s)$ on bad places $S$. -/
  ramifiedZeta : Fin 2 → ℂ → ℂ
  /-- Two local Lapid--Rallis $\gamma$-factors $\gamma_{w_1}(w), \gamma_{w_2}(w)$ on $S$. -/
  localGamma : Fin 2 → ℂ → ℂ
  /-- Holomorphic numerator $H_L(s)$ of $L^S(s + \tfrac{1}{2}) = H_L(s)(s - s_0)^{-1}$. -/
  holomorphicLNum : ℂ → ℂ
/-- Critical Witt-tower point $s_0 = (n - m)/2$ of `E : RallisDoublingEnvelope`. -/
def envelopeCritPoint (E : RallisDoublingEnvelope) : ℂ :=
  criticalWittPoint E.unitaryRank E.targetWittDim
/-- Representative unramified normalizing product $d_m^S(s)$ of `E : RallisDoublingEnvelope`. -/
def envelopePartialNorm (E : RallisDoublingEnvelope) (s : ℂ) : ℂ :=
  partialDoublingNorm E.unramifiedPrimes E.quadSigns E.unitaryRank Finset.univ s
/-- Representative unramified standard $L$-product of `E : RallisDoublingEnvelope`. -/
def envelopeUnramifiedL (E : RallisDoublingEnvelope) (s : ℂ) : ℂ :=
  ∏ k : Fin 2, localStandardLFactor (E.unramifiedPrimes k) E.satakeParams s
/-- Meromorphically continued $S$-partial $L$-function $H_L(s)(s - s_0)^{-1}$ on `E`. -/
def envelopePartialL (E : RallisDoublingEnvelope) (s : ℂ) : ℂ :=
  E.holomorphicLNum s * (s - envelopeCritPoint E)⁻¹
/-- Meromorphically continued global doubling zeta function of `E : RallisDoublingEnvelope`. -/
def envelopeGlobalZeta (E : RallisDoublingEnvelope) (s : ℂ) : ℂ :=
  (envelopePartialNorm E s)⁻¹ * (envelopePartialL E s * ∏ k : Fin 2, E.ramifiedZeta k s)
/-- Contragredient ramified factor $Z_{w_k}^\vee(w) = \gamma_{w_k}(3/2 - w) Z_{w_k}(1 - w)$. -/
def envelopeDualRamified (E : RallisDoublingEnvelope) (k : Fin 2) (w : ℂ) : ℂ :=
  E.localGamma k (3 / 2 - w) * E.ramifiedZeta k (1 - w)
/-- Closed-form critical residue $d_m^S(s_0)^{-1} H_L(s_0) \prod_k Z_{w_k}(s_0)$ of `E`. -/
def envelopeResidueFormula (E : RallisDoublingEnvelope) : ℂ :=
  (envelopePartialNorm E (envelopeCritPoint E))⁻¹ * E.holomorphicLNum (envelopeCritPoint E) *
    ∏ k : Fin 2, E.ramifiedZeta k (envelopeCritPoint E)
/-- Tempered unramified condition ($m \ge 2$, $n > m$, $q_k \ge 2$, unit Satake). -/
def IsTemperedUnramifiedPart (E : RallisDoublingEnvelope) : Prop :=
  2 ≤ E.unitaryRank ∧ E.unitaryRank < E.targetWittDim ∧ (∀ k : Fin 2, 2 ≤ E.unramifiedPrimes k) ∧
    (∀ k : Fin 2, (E.quadSigns k) ^ 2 = 1) ∧
    ∀ i : Fin (2 * E.unitaryRank), ‖E.satakeParams i‖ = 1
/-- Holomorphy, critical nonvanishing, and bad-place $\gamma$-conservation for `E`. -/
def IsCriticalResidueReady (E : RallisDoublingEnvelope) : Prop :=
  (∀ k : Fin 2, Differentiable ℂ (E.ramifiedZeta k)) ∧
    (∀ k : Fin 2, E.ramifiedZeta k (envelopeCritPoint E) ≠ 0) ∧
    Differentiable ℂ E.holomorphicLNum ∧
    E.holomorphicLNum (envelopeCritPoint E) ≠ 0 ∧
    ∀ s : ℂ, ∏ k : Fin 2, E.localGamma k (s + 1 / 2) = 1
/-- Full admissibility combining temperedness, residue readiness, and $\gamma$-involutivity. -/
def IsAdmissibleDoublingEnv (E : RallisDoublingEnvelope) : Prop :=
  IsTemperedUnramifiedPart E ∧ IsCriticalResidueReady E ∧
    ∀ k : Fin 2, ∃ ω : ℂ, ω ≠ 0 ∧ HasGammaInvolutivity (E.localGamma k) ω
/-- Nonvanishing of `envelopeUnramifiedL` and `envelopePartialNorm` at `envelopeCritPoint E`. -/
theorem envelopeUnramifiedL_ne_zero (E : RallisDoublingEnvelope)
    (htemp : IsTemperedUnramifiedPart E) : envelopeUnramifiedL E (envelopeCritPoint E) ≠ 0 ∧
      envelopePartialNorm E (envelopeCritPoint E) ≠ 0 := by
  rcases htemp with ⟨_, hmn, hq, hε, hα⟩
  have hs₀_pos : 0 < (envelopeCritPoint E).re := criticalWittPoint_re_pos hmn
  refine ⟨Finset.prod_ne_zero_iff.mpr fun k _ =>
    localStandardLFactor_ne_zero (hq k) (by linarith) fun i => (hα i).le,
    partialDoublingNorm_ne_crit Finset.univ (fun k _ => hq k) (fun k _ => hε k) hmn⟩
/-- Simple-pole expansion for `envelopePartialL E` at `envelopeCritPoint E` ($\delta > 0$). -/
theorem envelopePartialL_hasPole (E : RallisDoublingEnvelope)
    (hready : IsCriticalResidueReady E) {δ : ℝ} (hδ : 0 < δ) :
    HasPuncturedSimplePole (envelopePartialL E) (envelopeCritPoint E) δ
      (E.holomorphicLNum (envelopeCritPoint E)) := by
  let s₀ : ℂ := envelopeCritPoint E
  have hbase : HasPuncturedSimplePole (fun s => (1 : ℂ) * (s - s₀)⁻¹) s₀ δ 1 :=
    puncturedLaurent_to_simplePole (hasPuncturedLaurent_inv_sub hδ one_ne_zero)
  have hraw := puncturedSimplePole_mul_holo hbase (hready.2.2.1 s₀) hready.2.2.2.1
  rw [one_mul] at hraw
  have hcongr := puncturedSimplePole_congr (f₂ := envelopePartialL E) hraw hδ fun s _ => by
    unfold envelopePartialL
    ring
  simpa [min_self] using hcongr
/-- Local functional equation and contragredient bad-place product conservation on `E`. -/
theorem envelope_dualRamified_product (E : RallisDoublingEnvelope)
    (hready : IsCriticalResidueReady E) (s : ℂ) :
    (∀ k : Fin 2, IsLocalFuncEq (E.ramifiedZeta k) (envelopeDualRamified E k) (E.localGamma k)) ∧
      ∏ k : Fin 2, envelopeDualRamified E k (1 - s) = ∏ k : Fin 2, E.ramifiedZeta k s := by
  have hloc : ∀ k : Fin 2,
      IsLocalFuncEq (E.ramifiedZeta k) (envelopeDualRamified E k) (E.localGamma k) := fun k z => by
    unfold envelopeDualRamified
    have harg : (3 / 2 : ℂ) - (1 - z) = z + 1 / 2 := by ring
    have hsub : 1 - (1 - z) = z := by ring
    rw [harg, hsub]
  refine ⟨hloc, ?_⟩
  have hfp := finprod_local_functional_eq hloc s
  simp only [finprod_eq_prod_of_fintype] at hfp
  rw [hfp, hready.2.2.2.2 s, one_mul]
/-- Every admissible `RallisDoublingEnvelope` has a simple pole at `envelopeCritPoint E`. -/
theorem envelope_hasPuncturedSimplePole (E : RallisDoublingEnvelope)
    (hadm : IsAdmissibleDoublingEnv E) :
    envelopeUnramifiedL E (envelopeCritPoint E) ≠ 0 ∧ envelopeResidueFormula E ≠ 0 ∧
      ∃ δ₁ > 0, HasPuncturedSimplePole (envelopeGlobalZeta E)
        (envelopeCritPoint E) δ₁ (envelopeResidueFormula E) := by
  rcases hadm with ⟨htemp, hready, _⟩
  have hne_pair := envelopeUnramifiedL_ne_zero E htemp
  rcases htemp with ⟨hm, hmn, hq, hε, _⟩
  let s₀ : ℂ := envelopeCritPoint E
  have hs₀_pos : 0 < s₀.re := criticalWittPoint_re_pos hmn
  have hd_diff : DifferentiableAt ℂ (envelopePartialNorm E) s₀ :=
    differentiableAt_partialNorm E.unitaryRank Finset.univ
      (fun k _ => hq k) (fun k _ => hε k) (by linarith)
  rcases Metric.mem_nhds_iff.mp (hd_diff.continuousAt.eventually_ne hne_pair.2) with
    ⟨δ, hδ, hball_ne⟩
  have hid : ∀ s ∈ puncturedBall s₀ δ, envelopePartialNorm E s * envelopeGlobalZeta E s =
        envelopePartialL E s * ∏ k : Fin 2, E.ramifiedZeta k s := fun s hs => by
    have hd_s : envelopePartialNorm E s ≠ 0 := by
      apply hball_ne
      rw [Metric.mem_ball, dist_eq_norm]
      exact hs.2
    unfold envelopeGlobalZeta
    rw [← mul_assoc, mul_inv_cancel₀ hd_s, one_mul]
  have hL_pole := envelopePartialL_hasPole E hready hδ
  rcases (harrisKudlaSweet_pole_transfer Finset.univ hm hmn hid hL_pole hd_diff hne_pair.2
      (fun k _ => hready.1 k s₀) (fun k _ => hready.2.1 k)).2.2 with ⟨δ₁, hδ₁, _, _, hpole⟩
  exact ⟨hne_pair.1, hpole.2.1, δ₁, hδ₁, hpole⟩
/-- Distinct fourth-root-of-unity Satake tuple $(1, i, -1, -i)$ for rank $m = 2$. -/
def rankTwoSatake : Fin (2 * 2) → ℂ := ![1, Complex.I, -1, -Complex.I]
/-- Six distinct unit-circle Pythagorean Satake parameters for rank $m = 3$. -/
def rankThreeSatake : Fin (2 * 3) → ℂ := ![1, (3 + 4 * Complex.I) / 5, (-3 + 4 * Complex.I) / 5,
    -1, (-3 - 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]
/-- Closed rank-$2$ ground envelope ($m = 2$, $n = 4$, $s_0 = 1$, $q \in \{3, 5\}$). -/
def rankTwoUnitaryEnvelope : RallisDoublingEnvelope where
  unitaryRank := 2
  targetWittDim := 4
  unramifiedPrimes := ![3, 5]
  quadSigns := ![-1, 1]
  satakeParams := rankTwoSatake
  ramifiedZeta := ![fun s => s + 2, fun s => 2 * s + 3]
  localGamma := ![expGammaFactor Complex.I 2, expGammaFactor (-Complex.I) (-2)]
  holomorphicLNum := fun s => s ^ 2 + 2 * s + 4
/-- Closed rank-$3$ ground envelope ($m = 3$, $n = 6$, $s_0 = 3/2$, $q \in \{5, 7\}$). -/
def rankThreeUnitaryEnvelope : RallisDoublingEnvelope where
  unitaryRank := 3
  targetWittDim := 6
  unramifiedPrimes := ![5, 7]
  quadSigns := ![1, -1]
  satakeParams := rankThreeSatake
  ramifiedZeta := ![fun s => 2 * s + 1, fun s => 2 * s + 5]
  localGamma := ![expGammaFactor Complex.I 3, expGammaFactor (-Complex.I) (-3)]
  holomorphicLNum := fun s => 2 * s ^ 2 + s + 5
private lemma pythagorean_three_four_norm (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 25) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I) / 5‖ = 1 := by
  have hsq : ‖((a : ℂ) + (b : ℂ) * Complex.I) / 5‖ ^ 2 = 1 := by
    rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      Complex.I_im, mul_one]
    linarith
  have hnonneg : 0 ≤ ‖((a : ℂ) + (b : ℂ) * Complex.I) / 5‖ := norm_nonneg _
  nlinarith
private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ k : Fin 2, P k := fun k => by
  fin_cases k
  · exact h0
  · exact h1
private lemma diff_affine (a b : ℂ) : Differentiable ℂ (fun s : ℂ => a * s + b) := by fun_prop
private lemma diff_quad (a b c : ℂ) : Differentiable ℂ (fun s : ℂ => a * s ^ 2 + b * s + c) := by
  fun_prop
private lemma gamma_pair_adm (c : ℂ) : (∀ s : ℂ, ∏ k : Fin 2,
      (![expGammaFactor Complex.I c, expGammaFactor (-Complex.I) (-c)] : Fin 2 → ℂ → ℂ) k
        (s + 1 / 2) = 1) ∧ ∀ k : Fin 2, ∃ ω : ℂ, ω ≠ 0 ∧ HasGammaInvolutivity
      ((![expGammaFactor Complex.I c, expGammaFactor (-Complex.I) (-c)] : Fin 2 → ℂ → ℂ) k) ω := by
  refine ⟨fun s => ?_, fin2_forall
    ⟨-1, by norm_num, by simpa [Complex.I_sq] using hasGammaInvolutivity_expGamma Complex.I c⟩
    ⟨-1, by norm_num, by
      have hsq : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
      simpa [hsq] using hasGammaInvolutivity_expGamma (-Complex.I) (-c)⟩⟩
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  unfold expGammaFactor
  rw [show s + (1 / 2 : ℂ) - 1 / 2 = s by ring]
  calc
    Complex.I * Complex.exp (c * s) * (-Complex.I * Complex.exp (-c * s))
      = -(Complex.I ^ 2) * Complex.exp (c * s + -c * s) := by
          rw [Complex.exp_add]
          ring
    _ = 1 := by
          rw [Complex.I_sq]
          ring_nf
          rw [Complex.exp_zero]
/-- Full admissibility of the closed rank-$2$ producer `rankTwoUnitaryEnvelope`. -/
theorem admissible_rankTwoEnvelope : IsAdmissibleDoublingEnv rankTwoUnitaryEnvelope := by
  have hgam := gamma_pair_adm 2
  refine ⟨⟨by decide, by decide, fin2_forall (by decide) (by decide),
      fin2_forall (by norm_num [rankTwoUnitaryEnvelope]) (by norm_num [rankTwoUnitaryEnvelope]),
      fun i => ?_⟩,
    ⟨fin2_forall (by simp [rankTwoUnitaryEnvelope]) (diff_affine 2 3),
      fin2_forall (by norm_num [rankTwoUnitaryEnvelope, envelopeCritPoint, criticalWittPoint])
        (by norm_num [rankTwoUnitaryEnvelope, envelopeCritPoint, criticalWittPoint]),
      by simpa [rankTwoUnitaryEnvelope] using diff_quad 1 2 4,
      by norm_num [rankTwoUnitaryEnvelope, envelopeCritPoint, criticalWittPoint], hgam.1⟩,
    hgam.2⟩
  fin_cases i
  · simp [rankTwoUnitaryEnvelope, rankTwoSatake]
  · simp [rankTwoUnitaryEnvelope, rankTwoSatake]
  · simp [rankTwoUnitaryEnvelope, rankTwoSatake]
  · simp [rankTwoUnitaryEnvelope, rankTwoSatake]
/-- Full admissibility of the closed rank-$3$ producer `rankThreeUnitaryEnvelope`. -/
theorem admissible_rankThreeEnvelope : IsAdmissibleDoublingEnv rankThreeUnitaryEnvelope := by
  have hgam := gamma_pair_adm 3
  refine ⟨⟨by decide, by decide, fin2_forall (by decide) (by decide),
      fin2_forall (by norm_num [rankThreeUnitaryEnvelope]) (by norm_num [rankThreeUnitaryEnvelope]),
      fun i => ?_⟩,
    ⟨fin2_forall (diff_affine 2 1) (diff_affine 2 5),
      fin2_forall (by norm_num [rankThreeUnitaryEnvelope, envelopeCritPoint, criticalWittPoint])
        (by norm_num [rankThreeUnitaryEnvelope, envelopeCritPoint, criticalWittPoint]),
      by simpa [rankThreeUnitaryEnvelope] using diff_quad 2 1 5,
      by norm_num [rankThreeUnitaryEnvelope, envelopeCritPoint, criticalWittPoint], hgam.1⟩,
    hgam.2⟩
  fin_cases i
  · simp [rankThreeUnitaryEnvelope, rankThreeSatake]
  · simpa [rankThreeUnitaryEnvelope, rankThreeSatake] using
      pythagorean_three_four_norm 3 4 (by norm_num)
  · simpa [rankThreeUnitaryEnvelope, rankThreeSatake] using
      pythagorean_three_four_norm (-3) 4 (by norm_num)
  · simp [rankThreeUnitaryEnvelope, rankThreeSatake]
  · convert pythagorean_three_four_norm (-3) (-4) (by norm_num) using 2
    dsimp [rankThreeUnitaryEnvelope, rankThreeSatake]
    push_cast
    ring
  · convert pythagorean_three_four_norm 3 (-4) (by norm_num) using 2
    dsimp [rankThreeUnitaryEnvelope, rankThreeSatake]
    push_cast
    ring
/-- Ground simple-pole and nonvanishing property for `rankTwoUnitaryEnvelope` at $s_0 = 1$. -/
theorem rankTwoEnvelope_simplePole : envelopeCritPoint rankTwoUnitaryEnvelope = 1 ∧
      rankTwoSatake 0 ≠ rankTwoSatake 1 ∧ envelopeUnramifiedL rankTwoUnitaryEnvelope 1 ≠ 0 ∧
      envelopeResidueFormula rankTwoUnitaryEnvelope ≠ 0 ∧ ∃ δ > 0, HasPuncturedSimplePole
        (envelopeGlobalZeta rankTwoUnitaryEnvelope) 1 δ
        (envelopeResidueFormula rankTwoUnitaryEnvelope) := by
  have hc : envelopeCritPoint rankTwoUnitaryEnvelope = 1 := by
    norm_num [envelopeCritPoint, criticalWittPoint, rankTwoUnitaryEnvelope]
  have hp := hc ▸ envelope_hasPuncturedSimplePole rankTwoUnitaryEnvelope admissible_rankTwoEnvelope
  exact ⟨hc, fun h => by simpa [rankTwoSatake] using congrArg Complex.im h, hp.1, hp.2.1, hp.2.2⟩
/-- Ground simple-pole and nonvanishing property for `rankThreeUnitaryEnvelope` at $s_0 = 3/2$. -/
theorem rankThreeEnvelope_simplePole : envelopeCritPoint rankThreeUnitaryEnvelope = 3 / 2 ∧
      rankThreeSatake 1 ≠ rankThreeSatake 2 ∧
      envelopeUnramifiedL rankThreeUnitaryEnvelope (3 / 2) ≠ 0 ∧
      envelopeResidueFormula rankThreeUnitaryEnvelope ≠ 0 ∧ ∃ δ > 0, HasPuncturedSimplePole
        (envelopeGlobalZeta rankThreeUnitaryEnvelope) (3 / 2) δ
        (envelopeResidueFormula rankThreeUnitaryEnvelope) := by
  have hc : envelopeCritPoint rankThreeUnitaryEnvelope = 3 / 2 := by
    norm_num [envelopeCritPoint, criticalWittPoint, rankThreeUnitaryEnvelope]
  have hp :=
    hc ▸ envelope_hasPuncturedSimplePole rankThreeUnitaryEnvelope admissible_rankThreeEnvelope
  refine ⟨hc, fun h => ?_, hp.1, hp.2.1, hp.2.2⟩
  have hre := congrArg Complex.re h
  norm_num [rankThreeSatake] at hre
/-- Critical-point and prime separation between $m = 2$ and $m = 3$, with dual conservation. -/
theorem rankTwo_ne_rankThree_envelope :
    envelopeCritPoint rankTwoUnitaryEnvelope ≠ envelopeCritPoint rankThreeUnitaryEnvelope ∧
      rankTwoUnitaryEnvelope.unramifiedPrimes 0 ≠ rankThreeUnitaryEnvelope.unramifiedPrimes 0 ∧
      ∏ k : Fin 2, envelopeDualRamified rankTwoUnitaryEnvelope k (1 - 2) =
        ∏ k : Fin 2, rankTwoUnitaryEnvelope.ramifiedZeta k 2 := by
  refine ⟨?_, by decide,
    (envelope_dualRamified_product rankTwoUnitaryEnvelope admissible_rankTwoEnvelope.2.1 2).2⟩
  norm_num [envelopeCritPoint, criticalWittPoint, rankTwoUnitaryEnvelope, rankThreeUnitaryEnvelope]
/-- Local dichotomy obstruction: $Z_{v_0}(s_0) = 0$ cancels the simple pole of $L^S$. -/
theorem not_simplePole_of_ramified_zero {V : Type*} (S : Finset V)
    {v₀ : V} (hv₀ : v₀ ∈ S) {dNorm ZGlob LShift : ℂ → ℂ} {ZLocal : V → ℂ → ℂ}
    {s₀ : ℂ} {δ : ℝ} {resL : ℂ}
    (hid : ∀ s ∈ puncturedBall s₀ δ, dNorm s * ZGlob s = LShift s * ∏ v ∈ S, ZLocal v s)
    (hL : HasPuncturedSimplePole LShift s₀ δ resL)
    (hd_cont : ContinuousAt dNorm s₀) (hd_ne : dNorm s₀ ≠ 0)
    (hZ_cont : ∀ v ∈ S, ContinuousAt (ZLocal v) s₀) (hZ_zero : ZLocal v₀ s₀ = 0) :
    Filter.Tendsto (fun s : ℂ => (s - s₀) * ZGlob s) (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds 0) ∧
      ∀ (δ' : ℝ) (res : ℂ), ¬ HasPuncturedSimplePole ZGlob s₀ δ' res := by
  classical
  have hprod_zero : ∏ v ∈ S, ZLocal v s₀ = 0 := Finset.prod_eq_zero hv₀ hZ_zero
  rcases Metric.mem_nhds_iff.mp (hd_cont.eventually_ne hd_ne) with ⟨δd, hδd, hball_ne⟩
  let δ₁ : ℝ := min δ δd
  have hδ₁ : 0 < δ₁ := lt_min hL.1 hδd
  have hlim_L : Filter.Tendsto (fun s : ℂ => (s - s₀) * LShift s)
      (nhdsWithin s₀ (puncturedBall s₀ δ₁)) (nhds resL) :=
    (nhds_within_punctured_eq hδ₁).symm ▸ (nhds_within_punctured_eq hL.1) ▸ hL.2.2
  have hcont_aux : ContinuousAt (fun s => (dNorm s)⁻¹ * ∏ v ∈ S, ZLocal v s) s₀ :=
    (hd_cont.inv₀ hd_ne).mul (cont_at_finset_prod S hZ_cont)
  have hlim_aux : Filter.Tendsto (fun s => (dNorm s)⁻¹ * ∏ v ∈ S, ZLocal v s)
      (nhdsWithin s₀ (puncturedBall s₀ δ₁)) (nhds 0) := by
    simpa [hprod_zero] using hcont_aux.continuousWithinAt.tendsto
  have hlim_δ₁ : Filter.Tendsto (fun s : ℂ => (s - s₀) * ZGlob s)
      (nhdsWithin s₀ (puncturedBall s₀ δ₁)) (nhds 0) := by
    refine (by simpa using hlim_L.mul hlim_aux : Filter.Tendsto
      (fun s => ((s - s₀) * LShift s) * ((dNorm s)⁻¹ * ∏ v ∈ S, ZLocal v s))
      (nhdsWithin s₀ (puncturedBall s₀ δ₁)) (nhds 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hd_s : dNorm s ≠ 0 :=
      hball_ne (mem_ball_iff_norm.mpr (lt_of_lt_of_le hs.2 (min_le_right δ δd)))
    have heq := eq_inv_mul_of_mul hd_s (hid s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left δ δd)⟩)
    linear_combination -(s - s₀) * heq
  have hlim_δ : Filter.Tendsto (fun s : ℂ => (s - s₀) * ZGlob s)
      (nhdsWithin s₀ (puncturedBall s₀ δ)) (nhds 0) :=
    (nhds_within_punctured_eq hL.1).symm ▸ (nhds_within_punctured_eq hδ₁) ▸ hlim_δ₁
  refine ⟨hlim_δ, fun δ' res hpole => ?_⟩
  have ht₁ := (nhds_within_punctured_eq hL.1) ▸ hlim_δ
  have ht₂ := (nhds_within_punctured_eq hpole.1) ▸ hpole.2.2
  have hne : (nhdsWithin s₀ ({s₀}ᶜ : Set ℂ)).NeBot :=
    (nhds_within_punctured_eq hL.1) ▸ nhds_within_punctured_ne_bot hL.1
  exact hpole.2.1 (tendsto_nhds_unique ht₂ ht₁)
/-- Tempered unramified verification for `rankTwoUnitaryEnvelope`. -/
theorem isTemperedUnramified_rankTwo : IsTemperedUnramifiedPart rankTwoUnitaryEnvelope :=
  admissible_rankTwoEnvelope.1
/-- Critical-residue readiness verification for `rankTwoUnitaryEnvelope`. -/
theorem isCriticalResidueReady_rankTwo : IsCriticalResidueReady rankTwoUnitaryEnvelope :=
  admissible_rankTwoEnvelope.2.1
/-- Closed global doubling relation for `rankTwoUnitaryEnvelope` at $s = 2$. -/
theorem isGlobalDoublingId_rankTwo : IsGlobalDoublingId
    (envelopePartialNorm rankTwoUnitaryEnvelope) (envelopeGlobalZeta rankTwoUnitaryEnvelope)
    (envelopePartialL rankTwoUnitaryEnvelope) rankTwoUnitaryEnvelope.ramifiedZeta 2 := by
  refine ⟨inferInstance, ?_⟩
  rw [finprod_eq_prod_of_fintype]
  have hd : envelopePartialNorm rankTwoUnitaryEnvelope 2 ≠ 0 :=
    partialDoublingNorm_ne_zero 2 Finset.univ (fun k _ => admissible_rankTwoEnvelope.1.2.2.1 k)
      (fun k _ => admissible_rankTwoEnvelope.1.2.2.2.1 k) (by norm_num)
  unfold envelopeGlobalZeta
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
/-- Rank-$2$ obstructed global zeta with first-order ramified zero $Z_{w_0}(s) = 3(s - 1)$. -/
def rankTwoObstructedZeta (s : ℂ) : ℂ := (envelopePartialNorm rankTwoUnitaryEnvelope s)⁻¹ *
    (envelopePartialL rankTwoUnitaryEnvelope s * ((s - 1) * 3 * (2 * s + 3)))
/-- Exact vanishing of `rankTwoObstructedZeta` at $s_0 = 1$. -/
@[scoped simp] theorem rankTwoObstructedZeta_one : rankTwoObstructedZeta 1 = 0 := by
  simp [rankTwoObstructedZeta]
/-- Ground pole-cancellation property: `rankTwoObstructedZeta` has no simple pole at $s_0 = 1$. -/
theorem rankTwoObstruction_cancels_pole :
    (∀ (δ' : ℝ) (res : ℂ), ¬ HasPuncturedSimplePole rankTwoObstructedZeta 1 δ' res) ∧
      ∃ δ > 0, Filter.Tendsto (fun s : ℂ => (s - 1) * rankTwoObstructedZeta s)
        (nhdsWithin 1 (puncturedBall 1 δ)) (nhds 0) := by
  let dfn := envelopePartialNorm rankTwoUnitaryEnvelope
  have hadm := admissible_rankTwoEnvelope
  have hcrit : envelopeCritPoint rankTwoUnitaryEnvelope = 1 := by
    norm_num [envelopeCritPoint, criticalWittPoint, rankTwoUnitaryEnvelope]
  have hd_ne : dfn 1 ≠ 0 := hcrit ▸ (envelopeUnramifiedL_ne_zero rankTwoUnitaryEnvelope hadm.1).2
  have hd_diff : DifferentiableAt ℂ dfn 1 := differentiableAt_partialNorm 2 Finset.univ
      (fun k _ => hadm.1.2.2.1 k) (fun k _ => hadm.1.2.2.2.1 k) (by norm_num)
  rcases Metric.mem_nhds_iff.mp (hd_diff.continuousAt.eventually_ne hd_ne) with ⟨δ, hδ, hball_ne⟩
  let ZLoc : Fin 2 → ℂ → ℂ := ![fun s => (s - 1) * 3, fun s => 2 * s + 3]
  have hid : ∀ s ∈ puncturedBall 1 δ, dfn s * rankTwoObstructedZeta s =
        envelopePartialL rankTwoUnitaryEnvelope s * ∏ k : Fin 2, ZLoc k s := fun s hs => by
    unfold rankTwoObstructedZeta
    rw [Fin.prod_univ_two]
    dsimp [ZLoc]
    rw [← mul_assoc, mul_inv_cancel₀ (hball_ne (mem_ball_iff_norm.mpr hs.2)), one_mul]
  have hL := hcrit ▸ envelopePartialL_hasPole rankTwoUnitaryEnvelope hadm.2.1 hδ
  have hZcont : ∀ k ∈ (Finset.univ : Finset (Fin 2)), ContinuousAt (ZLoc k) 1 := fun k _ =>
    (fin2_forall (P := fun k => ContinuousAt (ZLoc k) 1)
      ((continuous_id.sub continuous_const).mul continuous_const).continuousAt
      (diff_affine 2 3).continuous.continuousAt) k
  have hobs := not_simplePole_of_ramified_zero Finset.univ (Finset.mem_univ (0 : Fin 2))
    hid hL hd_diff.continuousAt hd_ne hZcont (by norm_num [ZLoc])
  exact ⟨hobs.2, δ, hδ, hobs.1⟩
private lemma cuspidal_of_neg_shift {G : Type*} [Group G] {U : Subgroup G} [Fintype U]
    (u₀ : U) {φ : G → ℂ} (hneg : ∀ g : G, φ ((u₀ : G) * g) = -φ g) :
    IsRallisCuspidal U φ := fun g => by
  have hflip := (Equiv.sum_comp (Equiv.mulLeft u₀) (fun u : U => φ ((u : G) * g))).symm
  have hsum : ∑ u : U, φ (((u₀ * u : U) : G) * g) = -(∑ u : U, φ ((u : G) * g)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ => by rw [Subgroup.coe_mul, mul_assoc, hneg ((u : G) * g)]
  have hpair : 2 * ∑ u : U, φ ((u : G) * g) = 0 := by linear_combination hflip.trans hsum
  exact (mul_eq_zero.mp hpair).resolve_left two_ne_zero
/-- Computable `Fintype` instance on the full subgroup `⊤ : Subgroup G` of a finite group `G`. -/
scoped instance instFintypeTopSubgroup {G : Type*} [Group G] [Fintype G] :
    Fintype (⊤ : Subgroup G) := Fintype.ofEquiv G Subgroup.topEquiv.toEquiv.symm
private lemma top_boundary_zero_and_const {G : Type*} [Group G] [Fintype G]
    {U : Subgroup G} [Fintype U] {φ : G → ℂ} (hcusp : IsRallisCuspidal U φ) :
    orbitSliceIntegral (⊤ : Subgroup G) (fun a b => (a : G) * (b : G)⁻¹)
        (fun _ => 1) φ φ Finset.univ = 0 ∧
      orbitSliceIntegral (⊤ : Subgroup G) (fun a b => (a : G) * (b : G)⁻¹)
        (fun _ => 1) (fun _ => 1) (fun _ => 1) Finset.univ =
          ((Fintype.card G * Fintype.card G : ℕ) : ℂ) := by
  have hinv : IsFiberInvariantSlice (le_top : U ≤ ⊤) (fun a b => (a : G) * (b : G)⁻¹)
      (fun _ => 1) Finset.univ := ⟨fun _ _ _ => Finset.mem_univ _, fun _ _ _ => rfl⟩
  refine ⟨boundaryOrbitIntegral_eq_zero le_top hinv hcusp, ?_⟩
  unfold orbitSliceIntegral
  simp [Finset.sum_const]
/-- Cyclic transposition subgroup $\langle (0,\, 1) \rangle \le S_3$. -/
def perm3SwapSubgroup : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
/-- `Fintype` instance on `perm3SwapSubgroup`. -/
scoped instance instFintypePerm3SwapSubgroup : Fintype perm3SwapSubgroup :=
  inferInstanceAs (Fintype (Subgroup.zpowers (Equiv.swap 0 1)))
/-- Alternating sign cusp form $\varphi(\sigma) = \mathrm{sgn}(\sigma) \in \mathbb{C}$ on $S_3$. -/
def perm3SignCusp (σ : Equiv.Perm (Fin 3)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
/-- Standalone cuspidality of `perm3SignCusp` along `perm3SwapSubgroup`. -/
theorem isRallisCuspidal_perm3Sign : IsRallisCuspidal perm3SwapSubgroup perm3SignCusp :=
  cuspidal_of_neg_shift ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩ fun g => by
    unfold perm3SignCusp
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp
/-- Sharpness on $S_3$: `perm3SignCusp` has zero boundary integral while $1$ leaks $36$. -/
theorem perm3Const_boundary_leak :
    orbitSliceIntegral (⊤ : Subgroup (Equiv.Perm (Fin 3))) (fun a b => (a : Equiv.Perm (Fin 3)) *
        (b : Equiv.Perm (Fin 3))⁻¹) (fun _ => 1) perm3SignCusp perm3SignCusp Finset.univ = 0 ∧
      orbitSliceIntegral (⊤ : Subgroup (Equiv.Perm (Fin 3))) (fun a b => (a : Equiv.Perm (Fin 3)) *
        (b : Equiv.Perm (Fin 3))⁻¹) (fun _ => 1) (fun _ => 1) (fun _ => 1) Finset.univ = 36 := by
  have hpair := top_boundary_zero_and_const isRallisCuspidal_perm3Sign
  rw [show Fintype.card (Equiv.Perm (Fin 3)) = 6 by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide] at hpair
  exact ⟨hpair.1, by simpa using hpair.2⟩
/-- Order-$2$ cyclic subgroup $\langle 2 \rangle$ inside `Multiplicative (ZMod 4)`. -/
def zmod4EvenSubgroup : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd 2)
/-- `Fintype` instance on `zmod4EvenSubgroup`. -/
scoped instance instFintypeZmod4EvenSubgroup : Fintype zmod4EvenSubgroup :=
  inferInstanceAs (Fintype (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))))
/-- Primitive order-$4$ character $\chi(x) = i^x$ on `Multiplicative (ZMod 4)`. -/
def zmod4OddChar (x : Multiplicative (ZMod 4)) : ℂ := Complex.I ^ (Multiplicative.toAdd x).val
/-- Parity kernel $E(x) = (-1)^x$ on `Multiplicative (ZMod 4)`, invariant under $+2$. -/
def zmod4ParityKernel (x : Multiplicative (ZMod 4)) : ℂ := (-1 : ℂ) ^ (Multiplicative.toAdd x).val
private lemma zmod4_parity_shift_two (y : ZMod 4) :
    (-1 : ℂ) ^ (2 + y).val = (-1 : ℂ) ^ y.val := by
  fin_cases y
  · exact show (-1 : ℂ) ^ 2 = (-1 : ℂ) ^ 0 by norm_num
  · exact show (-1 : ℂ) ^ 3 = (-1 : ℂ) ^ 1 by norm_num
  · exact show (-1 : ℂ) ^ 0 = (-1 : ℂ) ^ 2 by norm_num
  · exact show (-1 : ℂ) ^ 1 = (-1 : ℂ) ^ 3 by norm_num
/-- Left-`zmod4EvenSubgroup`-invariance of `zmod4ParityKernel` on $\mathbb{Z}/4\mathbb{Z}$. -/
theorem isFiberInvariant_zmod4Top : IsFiberInvariantSlice (le_top : zmod4EvenSubgroup ≤ ⊤)
    (fun a b => (a : Multiplicative (ZMod 4)) * (b : Multiplicative (ZMod 4))⁻¹)
    zmod4ParityKernel Finset.univ := by
  refine ⟨fun _ _ _ => Finset.mem_univ _, fun u p _ => ?_⟩
  rcases Subgroup.mem_zpowers_iff.mp u.2 with ⟨k, hk⟩
  have hsq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
  have hu : (u : Multiplicative (ZMod 4)) = 1 ∨
      (u : Multiplicative (ZMod 4)) = Multiplicative.ofAdd 2 := by
    rw [← hk]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact Or.inl (by rw [zpow_mul, hsq, one_zpow])
    · exact Or.inr (by rw [zpow_add, zpow_one, zpow_mul, hsq, one_zpow, one_mul])
  rcases hu with hu1 | hu2
  · simp [fiberLeftShift, hu1]
  · have hsh : ((fiberLeftShift (le_top : zmod4EvenSubgroup ≤ ⊤) u p).1 :
        Multiplicative (ZMod 4)) *
        ((fiberLeftShift (le_top : zmod4EvenSubgroup ≤ ⊤) u p).2 :
          Multiplicative (ZMod 4))⁻¹ =
        Multiplicative.ofAdd 2 *
          ((p.1 : Multiplicative (ZMod 4)) * (p.2 : Multiplicative (ZMod 4))⁻¹) := by
      simp [fiberLeftShift, hu2, mul_assoc]
    dsimp only
    rw [hsh]
    exact zmod4_parity_shift_two (Multiplicative.toAdd ((p.1 : Multiplicative (ZMod 4)) *
      (p.2 : Multiplicative (ZMod 4))⁻¹))
/-- Diagonal/off-diagonal two-orbit stratification of `⊤ × ⊤` on `Multiplicative (ZMod 4)`. -/
def zmod4DiagStrat : Fin 2 → Finset ((⊤ : Subgroup (Multiplicative (ZMod 4))) ×
    (⊤ : Subgroup (Multiplicative (ZMod 4)))) :=
  ![Finset.univ.filter (fun p => p.1 = p.2), Finset.univ.filter (fun p => p.1 ≠ p.2)]
/-- Verification that `zmod4DiagStrat` forms a disjoint `IsOrbitStratification` for $m = 1$. -/
theorem isOrbitStratification_zmod4 :
    IsOrbitStratification (⊤ : Subgroup (Multiplicative (ZMod 4))) 1 zmod4DiagStrat := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    · fin_cases j
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      · exact False.elim (hij rfl)
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hp : p.1 = p.2
    · exact ⟨0, by simp [zmod4DiagStrat, hp]⟩
    · exact ⟨1, by simp [zmod4DiagStrat, hp]⟩
private lemma zmod4_imag_shift_two (y : ZMod 4) :
    Complex.I ^ (2 + y).val = -(Complex.I ^ y.val) := by
  fin_cases y
  · exact show Complex.I ^ 2 = -(Complex.I ^ 0) by norm_num
  · exact show Complex.I ^ 3 = -(Complex.I ^ 1) by norm_num [pow_three]
  · exact show Complex.I ^ 0 = -(Complex.I ^ 2) by norm_num
  · exact show Complex.I ^ 1 = -(Complex.I ^ 3) by norm_num [pow_three]
/-- Sharpness on $\mathbb{Z}/4\mathbb{Z}$: `zmod4OddChar` vanishes while $1$ leaks $16$. -/
theorem zmod4Const_boundary_leak : IsRallisCuspidal zmod4EvenSubgroup zmod4OddChar ∧
      orbitSliceIntegral (⊤ : Subgroup (Multiplicative (ZMod 4)))
        (fun a b => (a : Multiplicative (ZMod 4)) * (b : Multiplicative (ZMod 4))⁻¹)
        (fun _ => 1) zmod4OddChar zmod4OddChar Finset.univ = 0 ∧
      orbitSliceIntegral (⊤ : Subgroup (Multiplicative (ZMod 4)))
        (fun a b => (a : Multiplicative (ZMod 4)) * (b : Multiplicative (ZMod 4))⁻¹)
        (fun _ => 1) (fun _ => 1) (fun _ => 1) Finset.univ = 16 := by
  have hcusp : IsRallisCuspidal zmod4EvenSubgroup zmod4OddChar :=
    cuspidal_of_neg_shift ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩ fun g =>
      zmod4_imag_shift_two (Multiplicative.toAdd g)
  have hpair := top_boundary_zero_and_const hcusp
  rw [show Fintype.card (Multiplicative (ZMod 4)) = 4 by
    rw [Fintype.card_multiplicative, ZMod.card]] at hpair
  exact ⟨hcusp, hpair.1, by simpa using hpair.2⟩

end NumberTheory.Automorphic.RallisDoublingPole

end
