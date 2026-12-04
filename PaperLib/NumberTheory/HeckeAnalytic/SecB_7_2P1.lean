/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
public import PaperLib.NumberTheory.Hecke.HeckeConductor
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P1.PartialSummation

import PaperLib.NumberTheory.Hecke.EulerLogTail
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P1.LogDerivAsymptotics
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P1.NormOneCharacters
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Euler Products on the 1-Line for Finite Hecke L-Functions (Part 1)

This module assembles the uniform boundary convergence theorems for reciprocal partial Euler
logarithms of finite Hecke $L$-functions $L(s, \chi)$ along compact subsets of the vertical line
$\mathrm{Re}(s) = 1$, for a number field $F$ and a unitary Hecke character $\chi$ of the idele
class group $C_F$.

Two regimes arise according to whether $\chi$ restricts trivially to the norm-one idele class
group $C_F^1$:

1. **Norm-character case ($\chi|_{C_F^1} = 1$)**: $\chi = \|\cdot\|^{-it_0}$ for a unique
   $t_0 \in \mathbb{R}$. For every compact subset $K \subset \mathbb{R} \setminus \{t_0\}$, every
   $\varepsilon > 0$, and all sufficiently large $x \ge x_0$, the truncated Euler-logarithm series
   $$\sum_{\mathfrak{p} \notin S_\chi : N(\mathfrak{p}^m) \ge x}
     \frac{\chi(\mathfrak{p}^m)}{m N(\mathfrak{p})^{ms}}$$
   (interpreted by grouping prime powers by norm $N(\mathfrak{p}^m) = n \ge x$ and summing
   $n \to \infty$, or equivalently summing over $x \le N(\mathfrak{p}^m) \le X$ as $X \to \infty$)
   converges uniformly on $1 + iK$ to
   $$-\frac{g_{M-1}(s)}{\log(M - 1)} + R_x(s)
     - \sum_{n \ge x} g_{n-1}(s)\left(\frac{1}{\log n} - \frac{1}{\log(n - 1)}\right),$$
   where $M = \lceil x \rceil$, $g_n(s) = -(1 - n^{1+it_0-s})/(1 + it_0 - s)$, and $R_x$ is
   continuous on $1 + iK$ with uniform bound $\|R_x\|_{1+iK, u} < 2\varepsilon / \log x$.
2. **Nontrivial-on-$C_F^1$ case ($\chi|_{C_F^1} \ne 1$)**: for every compact subset
   $K \subset \mathbb{R}$, every $\varepsilon > 0$, and all $x \ge x_0$, the Euler-logarithm
   series converges uniformly on $1 + iK$ to a continuous function $R_x$ satisfying
   $\|R_x\|_{1+iK, u} < 2\varepsilon / \log x$.

## Main declarations

* `NumberField.HeckeAnalytic.unitaryHeckeWeight_primePower_eq_primeIdealHeckeCharVal_pow`:
  evaluation of the unitary Hecke weight on prime powers via `primeIdealHeckeCharVal`.
* `NumberField.HeckeAnalytic.weightEulerLogTerm_unitary_eq_sum_unramifiedFiber`:
  regrouping of the norm-$n$ Euler-logarithm coefficient over unramified prime powers of norm `n`.
* `NumberField.HeckeAnalytic.sum_Icc_weightEulerLogTerm_eq_unramifiedPrimePowers`:
  identification of norm-grouped partial sums `⌈x⌉₊ ≤ n ≤ ⌊X⌋₊` with unramified prime-power sums
  over `x ≤ N(𝔭^m) ≤ X`.
* `NumberField.HeckeAnalytic.tendstoUniformlyOn_invLogWeight_mul_heckePoleOscillation_away`:
  uniform decay of `(log N)⁻¹ * g_N(s)` to `0` on `1 + i((-∞, t₀ - A] ∪ [t₀ + A, +∞))`.
* `NumberField.HeckeAnalytic.tendstoUniformlyOn_eulerLog_normPow` and
  `NumberField.HeckeAnalytic.eulerProduct_oneLine_trivialOnNormOne`:
  uniform boundary convergence and asymptotics in the norm-character case `χ|_{C_F¹} = 1`.
* `NumberField.HeckeAnalytic.eulerProduct_oneLine_nontrivialOnNormOne`:
  uniform boundary convergence and asymptotics in the nontrivial-on-`C_F¹` case.
* `NumberField.HeckeAnalytic.witness_eulerProduct_oneLine_trivial_cyclotomic`,
  `NumberField.HeckeAnalytic.witness_eulerProduct_oneLine_trivial_normPow_rat`, and
  `NumberField.HeckeAnalytic.witness_eulerProduct_oneLine_nontrivial_rat`:
  concrete intended-domain witnesses instantiating both regimes on nonempty compact intervals.

## Source correspondence

* Section B.7.2, Subsection B.7.2.1 (Euler products on the 1-line, part 1/2): uniform convergence
  and asymptotic remainder bounds for partial Euler-logarithm sums on compact subsets of
  `Re(s) = 1`.
-/

public section

noncomputable section

namespace NumberField.HeckeAnalytic

open Filter IsDedekindDomain NumberField PaperLib.NumberTheory.Hecke
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

/-! ### 1. Unramified prime-power bridge and norm regrouping -/

section PrimePowerBridge

variable {F : Type*} [Field F] [NumberField F]

/-- On every prime-power ideal `A = 𝔭 ^ m` (`m ≥ 1`), the unitary Hecke weight of a unitary
Hecke character `χ` evaluates to `primeIdealHeckeCharVal χ 𝔭 ^ m`, vanishing when `𝔭` is
ramified and equalling the `m`-th power of the unramified local character value otherwise. -/
theorem unitaryHeckeWeight_primePower_eq_primeIdealHeckeCharVal_pow
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) (A : TauCeti.IdealPrimePower F) :
    (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (A : Ideal (𝓞 F)) =
      primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^ TauCeti.primePowerExponent A := by
  by_cases hmem : TauCeti.primePowerBase A ∈ ramifiedFinitePlaces χ
  · have hdvd : (TauCeti.primePowerBase A).asIdeal ∣ χ.finiteConductor :=
      mem_ramifiedFinitePlaces_iff_dvd.mp hmem
    rw [unitaryHeckeWeight_primePower_eq_zero_of_mem_ramifiedFinitePlaces hχ hmem,
      primeIdealHeckeCharVal_of_dvd hdvd, zero_pow (TauCeti.primePowerExponent_pos A).ne']
  · have hndvd : ¬ (TauCeti.primePowerBase A).asIdeal ∣ χ.finiteConductor :=
      fun hdvd ↦ hmem (mem_ramifiedFinitePlaces_iff_dvd.mpr hdvd)
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer ((TauCeti.primePowerBase A).adicCompletion F)
    rw [unitaryHeckeWeight_primePower_eq_pow_finiteComponent hχ hmem hu,
      primeIdealHeckeCharVal_eq_of_isUniformizer hndvd hu]

private theorem unitaryHeckeWeight_term_eq_unramified
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) (A : TauCeti.IdealPrimePower F) (s : ℂ) :
    (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (A : Ideal (𝓞 F)) /
        ((TauCeti.primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 F)) : ℂ) ^ s) =
      primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^ TauCeti.primePowerExponent A /
        ((TauCeti.primePowerExponent A : ℂ) *
          (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℂ) ^
            ((TauCeti.primePowerExponent A : ℂ) * s)) := by
  rw [unitaryHeckeWeight_primePower_eq_primeIdealHeckeCharVal_pow hχ A,
    TauCeti.absNorm_eq_absNorm_primePowerBase_pow A, Nat.cast_pow,
    Complex.natCast_cpow_natCast_mul]

/-- The `n`-th norm-regrouped Euler-logarithm term of a unitary Hecke character `χ` equals the
sum over unramified prime-power ideals `𝔭 ^ m` of absolute norm `n` of
`primeIdealHeckeCharVal χ 𝔭 ^ m / m`, divided by `n ^ s`. -/
theorem weightEulerLogTerm_unitary_eq_sum_unramifiedFiber
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) (n : ℕ) (s : ℂ)
    [DecidablePred fun A : TauCeti.IdealPrimePower F ↦
      TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ] :
    weightEulerLogTerm (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 n s =
      (∑ A ∈ (primePowerNormFiber F n).filter
          (fun A : TauCeti.IdealPrimePower F ↦
            TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ),
        primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^ TauCeti.primePowerExponent A /
          (TauCeti.primePowerExponent A : ℂ)) / (n : ℂ) ^ s := by
  set w := (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1
  have hbetween := sum_Icc_weightEulerLogTerm_between w (x := (n : ℝ)) (X := (n : ℝ))
    (Nat.cast_nonneg n) le_rfl s
  rw [Nat.ceil_natCast, Nat.floor_natCast, Finset.Icc_self, Finset.sum_singleton] at hbetween
  have hfilt :
      (TauCeti.primePowersLE F (n : ℝ)).filter
          (fun A : TauCeti.IdealPrimePower F ↦
            (n : ℝ) ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ)) =
        primePowerNormFiber F n := by
    ext A
    simp only [Finset.mem_filter, TauCeti.mem_normLE, mem_primePowerNormFiber]
    exact ⟨fun h ↦ by exact_mod_cast le_antisymm h.1 h.2,
      fun h ↦ ⟨by rw [h], by rw [h]⟩⟩
  rw [hbetween, hfilt, Finset.sum_div]
  have hdrop :
      ∑ A ∈ (primePowerNormFiber F n).filter
          (fun A : TauCeti.IdealPrimePower F ↦
            TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ),
        primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^ TauCeti.primePowerExponent A /
          (TauCeti.primePowerExponent A : ℂ) / (n : ℂ) ^ s =
      ∑ A ∈ primePowerNormFiber F n,
        primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^ TauCeti.primePowerExponent A /
          (TauCeti.primePowerExponent A : ℂ) / (n : ℂ) ^ s := by
    refine Finset.sum_filter_of_ne fun A _ hne ↦ ?_
    by_contra hmem
    have hpow0 :
        primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^
          TauCeti.primePowerExponent A = 0 := by
      rw [primeIdealHeckeCharVal_of_dvd (mem_ramifiedFinitePlaces_iff_dvd.mp hmem),
        zero_pow (TauCeti.primePowerExponent_pos A).ne']
    rw [hpow0, zero_div, zero_div] at hne
    exact hne rfl
  rw [hdrop]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [mem_primePowerNormFiber.mp hA,
    unitaryHeckeWeight_primePower_eq_primeIdealHeckeCharVal_pow hχ A, div_div]

/-- For `0 ≤ x ≤ X`, the norm-grouped Euler-logarithm partial sum over `⌈x⌉₊ ≤ n ≤ ⌊X⌋₊` equals
the sum of `primeIdealHeckeCharVal χ 𝔭 ^ m / (m * N(𝔭) ^ (m * s))` over unramified prime-power
ideals `A = 𝔭 ^ m` with `x ≤ N(A) ≤ X`. -/
theorem sum_Icc_weightEulerLogTerm_eq_unramifiedPrimePowers
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (s : ℂ)
    [DecidablePred fun A : TauCeti.IdealPrimePower F ↦
      TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ] :
    ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊X⌋₊,
        weightEulerLogTerm (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 n s =
      ∑ A ∈ ((TauCeti.primePowersLE F X).filter
          (fun A : TauCeti.IdealPrimePower F ↦
            x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ))).filter
          (fun A : TauCeti.IdealPrimePower F ↦
            TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ),
        primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^ TauCeti.primePowerExponent A /
          ((TauCeti.primePowerExponent A : ℂ) *
            (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℂ) ^
              ((TauCeti.primePowerExponent A : ℂ) * s)) := by
  rw [sum_Icc_weightEulerLogTerm_between _ hx hxX s,
    ← sum_primePowersLE_filter_unramified_eq hχ X x s]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  exact unitaryHeckeWeight_term_eq_unramified hχ A s

end PrimePowerBridge

/-! ### 2. Analytic and uniform-norm helpers -/

/-- A sequence of functions continuous on a compact set `S` that converges uniformly to `0` on `S`
is uniformly bounded on `S` for `1 ≤ n`. -/
private theorem exists_nonneg_bound_of_tendstoUniformlyOn
    {S : Set ℂ} (hS : IsCompact S) {f : ℕ → ℂ → ℂ}
    (hcont : ∀ n : ℕ, 1 ≤ n → ContinuousOn (f n) S)
    (hf : TendstoUniformlyOn f (fun _ ↦ 0) Filter.atTop S) :
    ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ s ∈ S, ‖f n s‖ ≤ C := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun _ _ _ hs ↦ hs.elim⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hf) 1 one_pos)
  have hmax : ∀ n : ℕ, 1 ≤ n → ∃ M ≥ 0, ∀ s ∈ S, ‖f n s‖ ≤ M := fun n hn ↦ by
    obtain ⟨s₀, _, hs₀⟩ := hS.exists_isMaxOn hSne (hcont n hn).norm
    exact ⟨‖f n s₀‖, norm_nonneg _, fun s hs ↦ isMaxOn_iff.mp hs₀ s hs⟩
  choose M hM0 hMbdd using hmax
  let C : ℝ := 1 + ∑ k ∈ Finset.Ico 1 N₀, if hk : 1 ≤ k then M k hk else 0
  have hterm_nonneg : ∀ k ∈ Finset.Ico 1 N₀, 0 ≤ if hk : 1 ≤ k then M k hk else 0 := by
    intro k _
    split_ifs with hk
    · exact hM0 k hk
    · exact le_rfl
  have hC0 : 0 ≤ C :=
    add_nonneg zero_le_one (Finset.sum_nonneg hterm_nonneg)
  refine ⟨C, hC0, fun n hn s hs ↦ ?_⟩
  by_cases hlt : n < N₀
  · have hn_mem : n ∈ Finset.Ico 1 N₀ := Finset.mem_Ico.mpr ⟨hn, hlt⟩
    have hle_sum : M n hn ≤ ∑ k ∈ Finset.Ico 1 N₀, if hk : 1 ≤ k then M k hk else 0 := by
      have h1 := Finset.single_le_sum hterm_nonneg hn_mem
      simpa only [hn, ↓reduceDIte] using h1
    exact (hMbdd n hn s hs).trans (hle_sum.trans (le_add_of_nonneg_left zero_le_one))
  · have hge : N₀ ≤ n := Nat.le_of_not_lt hlt
    have hdist : dist (0 : ℂ) (f n s) < 1 := hN₀ n hge s hs
    rw [dist_zero_left] at hdist
    exact hdist.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg hterm_nonneg))

/-- On a compact set `S`, a continuous function bounded pointwise strictly below `B > 0` has
supremum norm strictly below `B`. -/
private theorem sSup_norm_image_lt_of_isCompact {S : Set ℂ} (hS : IsCompact S)
    {g : ℂ → ℂ} (hcont : ContinuousOn g S) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ s ∈ S, ‖g s‖ < B) :
    sSup ((fun s : ℂ ↦ ‖g s‖) '' S) < B := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simpa using hB
  obtain ⟨s₀, hs₀, hmax⟩ := hS.exists_isMaxOn hSne hcont.norm
  have hEq : sSup ((fun s : ℂ ↦ ‖g s‖) '' S) = ‖g s₀‖ := by
    refine IsGreatest.csSup_eq ⟨⟨s₀, hs₀, rfl⟩, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    exact isMaxOn_iff.mp hmax s hs
  rw [hEq]
  exact hbdd s₀ hs₀

/-- Tail assembly specialized to a decomposition with zero pole oscillation (`g = 0`) and
continuous remainders, supplying continuity, uniform convergence of both norm-grouped and
unramified prime-power sums, and the uniform `2 * ε / log x` bound. -/
private theorem eulerLog_tail_of_zero_oscillation
    {F : Type*} [Field F] [NumberField F]
    {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    [DecidablePred fun A : TauCeti.IdealPrimePower F ↦
      TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ]
    {S : Set ℂ} (hS : IsCompact S)
    {L₀ : ℂ → ℂ} {f : ℕ → ℂ → ℂ}
    (hdecomp : ∀ n : ℕ, 1 ≤ n → ∀ s ∈ S,
      weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s =
        L₀ s + f n s)
    (hcont : ∀ n : ℕ, 1 ≤ n → ContinuousOn (f n) S)
    (hf_unif : TendstoUniformlyOn f (fun _ ↦ 0) Filter.atTop S) :
    (∀ {x : ℝ}, 4 ≤ x →
      ContinuousOn (tailRemainder f x) S ∧
      TendstoUniformlyOn
        (fun (N : ℕ) (s : ℂ) ↦
          ∑ n ∈ Finset.Icc ⌈x⌉₊ N,
            weightEulerLogTerm (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 n s)
        (tailRemainder f x) Filter.atTop S ∧
      TendstoUniformlyOn
        (fun (X : ℝ) (s : ℂ) ↦
          ∑ A ∈ ((TauCeti.primePowersLE F X).filter
              (fun A : TauCeti.IdealPrimePower F ↦
                x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ))).filter
              (fun A : TauCeti.IdealPrimePower F ↦
                TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ),
            primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^ TauCeti.primePowerExponent A /
              ((TauCeti.primePowerExponent A : ℂ) *
                (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℂ) ^
                  ((TauCeti.primePowerExponent A : ℂ) * s)))
        (tailRemainder f x) Filter.atTop S) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ x₀ > (1 : ℝ), 4 ≤ x₀ ∧
        ∀ {x : ℝ}, x₀ ≤ x →
          (∀ s ∈ S, ‖tailRemainder f x s‖ < 2 * ε / Real.log x) ∧
          sSup ((fun s : ℂ ↦ ‖tailRemainder f x s‖) '' S) < 2 * ε / Real.log x) := by
  have hbdd := exists_nonneg_bound_of_tendstoUniformlyOn hS hcont hf_unif
  refine ⟨fun {x} hx ↦ ?_, fun {ε} hε ↦ ?_⟩
  · have hcontR : ContinuousOn (tailRemainder f x) S :=
      continuousOn_tailRemainder (by linarith) hcont hbdd
    have htail := tendstoUniformlyOn_weightEulerLogTerm_of_decomp
      (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (S := S) (L₀ := L₀) (g := fun _ _ ↦ 0)
      (f := f) (fun n hn s hs ↦ by rw [add_zero]; exact hdecomp n hn s hs)
      hf_unif ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩ (by linarith)
    have hlim : (fun s : ℂ ↦ tailRemainder (fun _ _ ↦ (0 : ℂ)) x s + tailRemainder f x s) =
        tailRemainder f x := by
      funext s
      rw [tailRemainder_zero, zero_add]
    rw [hlim] at htail
    refine ⟨hcontR, htail.1, ?_⟩
    refine htail.2.congr (.of_forall fun X s _ ↦ ?_)
    dsimp only
    rw [← sum_primePowersLE_filter_unramified_eq hχ X x s]
    exact Finset.sum_congr rfl fun A _ ↦ unitaryHeckeWeight_term_eq_unramified hχ A s
  · obtain ⟨x₀, hx₀4, hx₀⟩ := norm_tailRemainder_lt_two_mul_div_log hf_unif hε
    refine ⟨x₀, lt_of_lt_of_le (by norm_num) hx₀4, hx₀4, fun {x} hx ↦ ?_⟩
    have hx4 : 4 ≤ x := hx₀4.trans hx
    have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx4
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hB : 0 < 2 * ε / Real.log x := by positivity
    exact ⟨fun s hs ↦ hx₀ x hx s hs,
      sSup_norm_image_lt_of_isCompact hS (continuousOn_tailRemainder (by linarith) hcont hbdd) hB
        (fun s hs ↦ hx₀ x hx s hs)⟩

/-- Uniform decay of `(log N)⁻¹ * heckePoleOscillation t₀ N s` to `0` on the subset
`1 + i((-∞, t₀ - A] ∪ [t₀ + A, +∞))` for any `A > 0`. -/
theorem tendstoUniformlyOn_invLogWeight_mul_heckePoleOscillation_away
    (t₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    TendstoUniformlyOn
      (fun (N : ℕ) (s : ℂ) ↦ invLogWeight N * heckePoleOscillation t₀ N s)
      (fun _ ↦ 0) Filter.atTop
      (verticalLineSegment (Set.Iic (t₀ - A) ∪ Set.Ici (t₀ + A))) := by
  let K : Set ℝ := Set.Iic (t₀ - A) ∪ Set.Ici (t₀ + A)
  have hdist : ∀ s ∈ verticalLineSegment K, A ≤ ‖1 + Complex.I * (t₀ : ℂ) - s‖ := by
    intro s hs
    obtain ⟨t, htK, rfl⟩ := mem_verticalLineSegment.mp hs
    have hrew : (1 : ℂ) + Complex.I * (t₀ : ℂ) - ((1 : ℂ) + Complex.I * (t : ℂ)) =
        Complex.I * ((t₀ - t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hrew, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases htK with ht | ht
    · rw [Set.mem_Iic] at ht
      exact le_trans (by linarith) (le_abs_self (t₀ - t))
    · rw [Set.mem_Ici] at ht
      exact le_trans (by linarith) (neg_le_abs (t₀ - t))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbound_tend :
      Filter.Tendsto (fun N : ℕ ↦ ‖invLogWeight N‖ * (2 / A)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_invLogWeight.norm).mul_const (2 / A)
  filter_upwards [(tendsto_order.mp hbound_tend).2 ε hε, Filter.eventually_ge_atTop 1]
    with N hN hN1 s hs
  rw [dist_eq_norm, zero_sub, norm_neg, norm_mul]
  calc ‖invLogWeight N‖ * ‖heckePoleOscillation t₀ N s‖
      ≤ ‖invLogWeight N‖ * (2 / A) :=
        mul_le_mul_of_nonneg_left (norm_heckePoleOscillation_le hA hdist hN1 hs) (norm_nonneg _)
    _ < ε := hN

/-! ### 3. Euler products on the 1-line: norm-character case -/

/-- **Euler products on the 1-line (norm-character case, parameterized by `t₀`).** Let `F` be a
number field and `χ = ‖·‖ ^ (-I * t₀)` a unitary purely imaginary norm character. There exists a
remainder function `R : ℝ → ℂ → ℂ` (depending only on `F`, `χ`, `t₀`) such that for every compact
subset `K ⊂ ℝ` with `t₀ ∉ K`:

1. For every real cutoff `x ≥ 4` (with `M = ⌈x⌉₊`), `R x` is continuous on `1 + iK`, and both the
   norm-grouped Euler-logarithm sums (`n ≥ x`) and the unramified prime-power Euler-logarithm sums
   (`x ≤ N(𝔭^m) ≤ X`) converge uniformly on `1 + iK` to
   `-g_{M-1}(s) / log(M - 1) + R_x(s) - ∑_{n ≥ x} g_{n-1}(s) ((log n)⁻¹ - (log (n - 1))⁻¹)`,
   where `g_n(s) = -(1 - n^(1 + I*t₀ - s)) / (1 + I*t₀ - s)`.
2. For every `ε > 0`, there exists `x₀ > 1` (`4 ≤ x₀`) such that for all `x ≥ x₀`,
   `‖R_x(s)‖ < 2 * ε / log x` for all `s ∈ 1 + iK` and `sSup (‖R_x ·‖ '' (1 + iK)) < 2 * ε / log x`.
-/
theorem tendstoUniformlyOn_eulerLog_normPow
    {F : Type*} [Field F] [NumberField F]
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) {t₀ : ℝ}
    (ht₀ : χ = HeckeCharacter.normPow F (-Complex.I * (t₀ : ℂ)))
    [DecidablePred fun A : TauCeti.IdealPrimePower F ↦
      TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ] :
    ∃ R : ℝ → ℂ → ℂ,
      (∀ {K : Set ℝ}, IsCompact K → t₀ ∉ K →
        (∀ {x : ℝ}, 4 ≤ x →
          ContinuousOn (R x) (verticalLineSegment K) ∧
          TendstoUniformlyOn
            (fun (N : ℕ) (s : ℂ) ↦
              ∑ n ∈ Finset.Icc ⌈x⌉₊ N,
                weightEulerLogTerm (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 n s)
            (fun s : ℂ ↦
              -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) /
                  (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) + R x s -
                ∑' n : ℕ, if x ≤ (n : ℝ) then
                  heckePoleOscillation t₀ (n - 1) s *
                    (((Real.log (n : ℝ) : ℂ))⁻¹ -
                      ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
                else 0)
            Filter.atTop (verticalLineSegment K) ∧
          TendstoUniformlyOn
            (fun (X : ℝ) (s : ℂ) ↦
              ∑ A ∈ ((TauCeti.primePowersLE F X).filter
                  (fun A : TauCeti.IdealPrimePower F ↦
                    x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ))).filter
                  (fun A : TauCeti.IdealPrimePower F ↦
                    TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ),
                primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^
                  TauCeti.primePowerExponent A /
                  ((TauCeti.primePowerExponent A : ℂ) *
                    (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℂ) ^
                      ((TauCeti.primePowerExponent A : ℂ) * s)))
            (fun s : ℂ ↦
              -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) /
                  (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) + R x s -
                ∑' n : ℕ, if x ≤ (n : ℝ) then
                  heckePoleOscillation t₀ (n - 1) s *
                    (((Real.log (n : ℝ) : ℂ))⁻¹ -
                      ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
                else 0)
            Filter.atTop (verticalLineSegment K)) ∧
        (∀ {ε : ℝ}, 0 < ε →
          ∃ x₀ > (1 : ℝ), 4 ≤ x₀ ∧
            ∀ {x : ℝ}, x₀ ≤ x →
              (∀ s ∈ verticalLineSegment K, ‖R x s‖ < 2 * ε / Real.log x) ∧
              sSup ((fun s : ℂ ↦ ‖R x s‖) '' verticalLineSegment K) <
                2 * ε / Real.log x)) := by
  let f : ℕ → ℂ → ℂ := fun n s ↦
    weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s -
      dedekindZetaRegLogDeriv F (s - Complex.I * (t₀ : ℂ)) -
      heckePoleOscillation t₀ n s
  refine ⟨tailRemainder f, fun {K} hK ht₀K ↦ ?_⟩
  let S : Set ℂ := verticalLineSegment K
  have hS : IsCompact S := isCompact_verticalLineSegment hK
  have hcont_f : ∀ n : ℕ, 1 ≤ n → ContinuousOn (f n) S :=
    continuousOn_weightLogDerivPartialSum_sub_heckePoleOscillation hχ ht₀K
  have hf_unif : TendstoUniformlyOn f (fun _ ↦ 0) Filter.atTop S :=
    tendstoUniformlyOn_weightLogDerivPartialSum_sub_heckePoleOscillation hχ ht₀ hK ht₀K
  have hf_bdd := exists_nonneg_bound_of_tendstoUniformlyOn hS hcont_f hf_unif
  obtain ⟨c, hc, hdist⟩ := exists_pos_le_norm_one_add_I_mul_sub hK ht₀K
  have hg_bdd : ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ s ∈ S,
      ‖heckePoleOscillation t₀ n s‖ ≤ C :=
    ⟨2 / c, by positivity, fun _ hn _ hs ↦ norm_heckePoleOscillation_le hc hdist hn hs⟩
  have hdecomp : ∀ n : ℕ, 1 ≤ n → ∀ s ∈ S,
      weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s =
        dedekindZetaRegLogDeriv F (s - Complex.I * (t₀ : ℂ)) +
          heckePoleOscillation t₀ n s + f n s := fun _ _ _ _ ↦ by
    dsimp only [f]
    ring
  refine ⟨fun {x} hx ↦ ?_, fun {ε} hε ↦ ?_⟩
  · have hcontR : ContinuousOn (tailRemainder f x) S :=
      continuousOn_tailRemainder (by linarith) hcont_f hf_bdd
    have htail := tendstoUniformlyOn_weightEulerLogTerm_of_decomp
      (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 hdecomp hf_unif hg_bdd (by linarith)
    have hlim :
        (fun s : ℂ ↦ tailRemainder (heckePoleOscillation t₀) x s + tailRemainder f x s) =
          fun s : ℂ ↦
            -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) /
                (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) + tailRemainder f x s -
              ∑' n : ℕ, if x ≤ (n : ℝ) then
                heckePoleOscillation t₀ (n - 1) s *
                  (((Real.log (n : ℝ) : ℂ))⁻¹ -
                    ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
              else 0 := by
      funext s
      rw [tailRemainder_poleOscillation_eq_real t₀ (by linarith) s]
      ring
    rw [hlim] at htail
    refine ⟨hcontR, htail.1, ?_⟩
    refine htail.2.congr (.of_forall fun X s _ ↦ ?_)
    dsimp only
    rw [← sum_primePowersLE_filter_unramified_eq hχ X x s]
    exact Finset.sum_congr rfl fun A _ ↦ unitaryHeckeWeight_term_eq_unramified hχ A s
  · obtain ⟨x₀, hx₀4, hx₀⟩ := norm_tailRemainder_lt_two_mul_div_log hf_unif hε
    refine ⟨x₀, lt_of_lt_of_le (by norm_num) hx₀4, hx₀4, fun {x} hx ↦ ?_⟩
    have hx4 : 4 ≤ x := hx₀4.trans hx
    have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx4
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hB : 0 < 2 * ε / Real.log x := by positivity
    exact ⟨fun s hs ↦ hx₀ x hx s hs,
      sSup_norm_image_lt_of_isCompact hS
        (continuousOn_tailRemainder (by linarith) hcont_f hf_bdd) hB
        (fun s hs ↦ hx₀ x hx s hs)⟩

/-- **Euler products on the 1-line (norm-character case).** If `χ` is a unitary Hecke character
of a number field `F` that is trivial on the norm-one idele class group `C_F¹`, then there is a
unique `t₀ : ℝ` with `χ = ‖·‖ ^ (-I * t₀)`, and a remainder family `R : ℝ → ℂ → ℂ` satisfying all
uniform Euler-logarithm convergence, continuity, and `2 * ε / log x` sup-norm estimates on every
compact vertical segment `1 + iK` avoiding `1 + I * t₀`. -/
theorem eulerProduct_oneLine_trivialOnNormOne
    {F : Type*} [Field F] [NumberField F]
    {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (htriv : ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1)
    [DecidablePred fun A : TauCeti.IdealPrimePower F ↦
      TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ] :
    ∃ t₀ : ℝ,
      (χ = HeckeCharacter.normPow F (-Complex.I * (t₀ : ℂ)) ∧
        ∀ t₁ : ℝ, χ = HeckeCharacter.normPow F (-Complex.I * (t₁ : ℂ)) → t₁ = t₀) ∧
      ∃ R : ℝ → ℂ → ℂ,
        ∀ {K : Set ℝ}, IsCompact K → t₀ ∉ K →
          (∀ {x : ℝ}, 4 ≤ x →
            ContinuousOn (R x) (verticalLineSegment K) ∧
            TendstoUniformlyOn
              (fun (N : ℕ) (s : ℂ) ↦
                ∑ n ∈ Finset.Icc ⌈x⌉₊ N,
                  weightEulerLogTerm (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 n s)
              (fun s : ℂ ↦
                -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) /
                    (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) + R x s -
                  ∑' n : ℕ, if x ≤ (n : ℝ) then
                    heckePoleOscillation t₀ (n - 1) s *
                      (((Real.log (n : ℝ) : ℂ))⁻¹ -
                        ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
                  else 0)
              Filter.atTop (verticalLineSegment K) ∧
            TendstoUniformlyOn
              (fun (X : ℝ) (s : ℂ) ↦
                ∑ A ∈ ((TauCeti.primePowersLE F X).filter
                    (fun A : TauCeti.IdealPrimePower F ↦
                      x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ))).filter
                    (fun A : TauCeti.IdealPrimePower F ↦
                      TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ),
                  primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^
                    TauCeti.primePowerExponent A /
                    ((TauCeti.primePowerExponent A : ℂ) *
                      (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℂ) ^
                        ((TauCeti.primePowerExponent A : ℂ) * s)))
              (fun s : ℂ ↦
                -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) /
                    (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) + R x s -
                  ∑' n : ℕ, if x ≤ (n : ℝ) then
                    heckePoleOscillation t₀ (n - 1) s *
                      (((Real.log (n : ℝ) : ℂ))⁻¹ -
                        ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
                  else 0)
              Filter.atTop (verticalLineSegment K)) ∧
          (∀ {ε : ℝ}, 0 < ε →
            ∃ x₀ > (1 : ℝ), 4 ≤ x₀ ∧
              ∀ {x : ℝ}, x₀ ≤ x →
                (∀ s ∈ verticalLineSegment K, ‖R x s‖ < 2 * ε / Real.log x) ∧
                sSup ((fun s : ℂ ↦ ‖R x s‖) '' verticalLineSegment K) <
                  2 * ε / Real.log x) := by
  obtain ⟨t₀, ht₀, huniq⟩ := existsUnique_normPow_of_trivialOnNormOne hχ htriv
  obtain ⟨R, hR⟩ := tendstoUniformlyOn_eulerLog_normPow hχ ht₀
  exact ⟨t₀, ⟨ht₀, huniq⟩, R, hR⟩

/-! ### 4. Euler products on the 1-line: nontrivial-on-`C_F¹` case -/

/-- **Euler products on the 1-line (nontrivial-on-`C_F¹` case).** If `χ` is a unitary Hecke
character of a number field `F` that is nontrivial on the norm-one idele class group `C_F¹`, then
there exists a remainder family `R : ℝ → ℂ → ℂ` such that for every compact subset `K ⊂ ℝ`:

1. For every real cutoff `x ≥ 4`, `R x` is continuous on `1 + iK`, and both the norm-grouped
   Euler-logarithm sums (`n ≥ x`) and the unramified prime-power Euler-logarithm sums
   (`x ≤ N(𝔭^m) ≤ X`) converge uniformly on `1 + iK` to `R x`.
2. For every `ε > 0`, there exists `x₀ > 1` (`4 ≤ x₀`) such that for all `x ≥ x₀`,
   `‖R_x(s)‖ < 2 * ε / log x` for all `s ∈ 1 + iK` and `sSup (‖R_x ·‖ '' (1 + iK)) < 2 * ε / log x`.
-/
theorem eulerProduct_oneLine_nontrivialOnNormOne
    {F : Type*} [Field F] [NumberField F]
    {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (hntriv : ¬ ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1)
    [DecidablePred fun A : TauCeti.IdealPrimePower F ↦
      TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ] :
    ∃ R : ℝ → ℂ → ℂ,
      ∀ {K : Set ℝ}, IsCompact K →
        (∀ {x : ℝ}, 4 ≤ x →
          ContinuousOn (R x) (verticalLineSegment K) ∧
          TendstoUniformlyOn
            (fun (N : ℕ) (s : ℂ) ↦
              ∑ n ∈ Finset.Icc ⌈x⌉₊ N,
                weightEulerLogTerm (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 n s)
            (R x) Filter.atTop (verticalLineSegment K) ∧
          TendstoUniformlyOn
            (fun (X : ℝ) (s : ℂ) ↦
              ∑ A ∈ ((TauCeti.primePowersLE F X).filter
                  (fun A : TauCeti.IdealPrimePower F ↦
                    x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ))).filter
                  (fun A : TauCeti.IdealPrimePower F ↦
                    TauCeti.primePowerBase A ∉ ramifiedFinitePlaces χ),
                primeIdealHeckeCharVal χ (TauCeti.primePowerBase A) ^
                  TauCeti.primePowerExponent A /
                  ((TauCeti.primePowerExponent A : ℂ) *
                    (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℂ) ^
                      ((TauCeti.primePowerExponent A : ℂ) * s)))
            (R x) Filter.atTop (verticalLineSegment K)) ∧
        (∀ {ε : ℝ}, 0 < ε →
          ∃ x₀ > (1 : ℝ), 4 ≤ x₀ ∧
            ∀ {x : ℝ}, x₀ ≤ x →
              (∀ s ∈ verticalLineSegment K, ‖R x s‖ < 2 * ε / Real.log x) ∧
              sSup ((fun s : ℂ ↦ ‖R x s‖) '' verticalLineSegment K) <
                2 * ε / Real.log x) := by
  obtain ⟨L₀, _, _, hL₀⟩ :=
    exists_analyticOnNhd_tendstoUniformlyOn_weightLogDerivPartialSum_nontrivial hχ hntriv
  let f : ℕ → ℂ → ℂ := fun n s ↦
    weightLogDerivPartialSum (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 (n : ℝ) s - L₀ s
  refine ⟨tailRemainder f, fun {K} hK ↦ ?_⟩
  obtain ⟨_, hf_unif, hf_cont⟩ := hL₀ hK
  exact eulerLog_tail_of_zero_oscillation hχ (isCompact_verticalLineSegment hK)
    (L₀ := L₀) (f := f) (fun _ _ _ _ ↦ by dsimp only [f]; ring)
    (fun n _ ↦ hf_cont n) hf_unif

/-! ### 5. Intended-domain witnesses -/

/-- Concrete intended-domain witness for the norm-character regime with `t₀ = 0`: the trivial
character `χ = 1` over `CyclotomicField 4 ℚ` on the nonempty compact segment `K = [1, 2]` (which
contains `1 + i` and avoids `0`) with `ε = 1`. -/
theorem witness_eulerProduct_oneLine_trivial_cyclotomic :
    ∃ t₀ : ℝ, t₀ = 0 ∧
      ∃ R : ℝ → ℂ → ℂ,
        ∃ x₀ > (1 : ℝ), 4 ≤ x₀ ∧
          (1 : ℂ) + Complex.I ∈ verticalLineSegment (Set.Icc (1 : ℝ) 2) ∧
          (∀ {x : ℝ}, x₀ ≤ x →
            ContinuousOn (R x) (verticalLineSegment (Set.Icc (1 : ℝ) 2)) ∧
            (∀ s ∈ verticalLineSegment (Set.Icc (1 : ℝ) 2), ‖R x s‖ < 2 / Real.log x) ∧
            TendstoUniformlyOn
              (fun (N : ℕ) (s : ℂ) ↦
                ∑ n ∈ Finset.Icc ⌈x⌉₊ N,
                  weightEulerLogTerm
                    (TauCeti.LFunctions.unitaryHeckeWeight
                      (1 : HeckeCharacter (CyclotomicField 4 ℚ))
                      HeckeCharacter.shift_one).1 n s)
              (fun s : ℂ ↦
                -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) /
                    (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) + R x s -
                  ∑' n : ℕ, if x ≤ (n : ℝ) then
                    heckePoleOscillation t₀ (n - 1) s *
                      (((Real.log (n : ℝ) : ℂ))⁻¹ -
                        ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
                  else 0)
              Filter.atTop (verticalLineSegment (Set.Icc (1 : ℝ) 2))) := by
  classical
  obtain ⟨t₀, ⟨ht₀, huniq⟩, R, hR⟩ := eulerProduct_oneLine_trivialOnNormOne
    (F := CyclotomicField 4 ℚ) (χ := 1) HeckeCharacter.shift_one (fun _ _ ↦ rfl)
  have ht₀_zero : t₀ = 0 := (huniq 0 (by simp)).symm
  have hK : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
  have hnot : t₀ ∉ Set.Icc (1 : ℝ) 2 := by
    rw [ht₀_zero, Set.mem_Icc]
    norm_num
  obtain ⟨hconv, heps⟩ := hR hK hnot
  obtain ⟨x₀, hx₀1, hx₀4, hx₀⟩ := heps (ε := 1) one_pos
  refine ⟨t₀, ht₀_zero, R, x₀, hx₀1, hx₀4,
    mem_verticalLineSegment.mpr ⟨1, by norm_num, by simp⟩, fun {x} hx ↦ ?_⟩
  obtain ⟨hcont, hlim, _⟩ := hconv (hx₀4.trans hx)
  obtain ⟨hbdd, _⟩ := hx₀ hx
  refine ⟨hcont, fun s hs ↦ ?_, hlim⟩
  simpa using hbdd s hs

/-- Concrete intended-domain witness for the norm-character regime with nonzero `t₀ = 3`: the
character `χ = ‖·‖ ^ (-I * 3)` over `ℚ` on the nonempty compact segment `K = [0, 1]` (containing
`1` and avoiding `3`) with `ε = 1`. -/
theorem witness_eulerProduct_oneLine_trivial_normPow_rat :
    ∃ (χ : HeckeCharacter ℚ) (hχ : χ.shift = 0) (t₀ : ℝ), t₀ = 3 ∧
      ∃ R : ℝ → ℂ → ℂ,
        ∃ x₀ > (1 : ℝ), 4 ≤ x₀ ∧
          (1 : ℂ) ∈ verticalLineSegment (Set.Icc (0 : ℝ) 1) ∧
          (∀ {x : ℝ}, x₀ ≤ x →
            ContinuousOn (R x) (verticalLineSegment (Set.Icc (0 : ℝ) 1)) ∧
            (∀ s ∈ verticalLineSegment (Set.Icc (0 : ℝ) 1), ‖R x s‖ < 2 / Real.log x) ∧
            TendstoUniformlyOn
              (fun (N : ℕ) (s : ℂ) ↦
                ∑ n ∈ Finset.Icc ⌈x⌉₊ N,
                  weightEulerLogTerm (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 n s)
              (fun s : ℂ ↦
                -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) /
                    (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) + R x s -
                  ∑' n : ℕ, if x ≤ (n : ℝ) then
                    heckePoleOscillation t₀ (n - 1) s *
                      (((Real.log (n : ℝ) : ℂ))⁻¹ -
                        ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
                  else 0)
              Filter.atTop (verticalLineSegment (Set.Icc (0 : ℝ) 1))) := by
  classical
  let χ : HeckeCharacter ℚ := HeckeCharacter.normPow ℚ (-Complex.I * (3 : ℂ))
  have hχ : χ.shift = 0 := by
    rw [show χ = HeckeCharacter.normPow ℚ (-Complex.I * (3 : ℂ)) from rfl,
      HeckeCharacter.shift_normPow]
    simp
  obtain ⟨t₀, ⟨ht₀, huniq⟩, R, hR⟩ := eulerProduct_oneLine_trivialOnNormOne hχ
    (fun _ hc ↦ normPow_apply_eq_one_of_mem_normOne _ hc)
  have ht₀_three : t₀ = 3 := (huniq 3 rfl).symm
  have hK : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hnot : t₀ ∉ Set.Icc (0 : ℝ) 1 := by
    rw [ht₀_three, Set.mem_Icc]
    norm_num
  obtain ⟨hconv, heps⟩ := hR hK hnot
  obtain ⟨x₀, hx₀1, hx₀4, hx₀⟩ := heps (ε := 1) one_pos
  refine ⟨χ, hχ, t₀, ht₀_three, R, x₀, hx₀1, hx₀4,
    mem_verticalLineSegment.mpr ⟨0, by norm_num, by simp⟩, fun {x} hx ↦ ?_⟩
  obtain ⟨hcont, hlim, _⟩ := hconv (hx₀4.trans hx)
  obtain ⟨hbdd, _⟩ := hx₀ hx
  refine ⟨hcont, fun s hs ↦ ?_, hlim⟩
  simpa using hbdd s hs

/-- Concrete intended-domain witness for the nontrivial-on-`C_ℚ¹` regime: the odd quadratic
Dirichlet character modulo `4` (which has nonempty ramified set `ramifiedFinitePlaces χ`),
evaluated on the nonempty compact segment `K = [-1, 1]` with `ε = 1`. -/
theorem witness_eulerProduct_oneLine_nontrivial_rat :
    ∃ (χ : HeckeCharacter ℚ) (hχ : χ.shift = 0),
      (¬ ∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1) ∧
      (ramifiedFinitePlaces χ).Nonempty ∧
      ∃ R : ℝ → ℂ → ℂ,
        ∃ x₀ > (1 : ℝ), 4 ≤ x₀ ∧
          (1 : ℂ) ∈ verticalLineSegment (Set.Icc (-1 : ℝ) 1) ∧
          (∀ {x : ℝ}, x₀ ≤ x →
            ContinuousOn (R x) (verticalLineSegment (Set.Icc (-1 : ℝ) 1)) ∧
            (∀ s ∈ verticalLineSegment (Set.Icc (-1 : ℝ) 1), ‖R x s‖ < 2 / Real.log x) ∧
            TendstoUniformlyOn
              (fun (N : ℕ) (s : ℂ) ↦
                ∑ n ∈ Finset.Icc ⌈x⌉₊ N,
                  weightEulerLogTerm (TauCeti.LFunctions.unitaryHeckeWeight χ hχ).1 n s)
              (R x) Filter.atTop (verticalLineSegment (Set.Icc (-1 : ℝ) 1))) := by
  classical
  let ψ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hψ_ne_one : ψ ≠ 1 := by
    intro h1
    have hneg : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := ZMod.χ₄_int_three_mod_four (by decide)
    rw [Int.cast_neg, Int.cast_one] at hneg
    have hval : ψ (-1) = -1 := by simp [ψ, hneg]
    have hone : ψ (-1) = 1 := by
      rw [h1]
      exact MulChar.one_apply isUnit_one.neg
    have hcontra : (-1 : ℂ) = 1 := hval.symm.trans hone
    norm_num at hcontra
  let χ : HeckeCharacter ℚ := HeckeCharacter.ofDirichletCharacter 4 (by norm_num) ψ
  have hfin : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofDirichletCharacter ψ
  have hχ : χ.shift = 0 := HeckeCharacter.shift_eq_zero_of_isOfFinOrder hfin
  have hntriv : ¬ ∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1 := by
    intro htriv
    obtain ⟨t₀, ht₀⟩ := (trivialOnNormOne_iff_exists_normPow hχ).mp htriv
    have hs0 : -Complex.I * (t₀ : ℂ) = 0 :=
      HeckeCharacter.isFiniteOrder_normPow_iff.mp (ht₀ ▸ hfin)
    have hχ1 : χ = 1 := by rw [ht₀, hs0, HeckeCharacter.normPow_zero]
    exact hψ_ne_one <| HeckeCharacter.ofDirichletCharacter_injective (n := 4) (hn := by norm_num)
      (by rw [map_one]; exact hχ1)
  have hcond_ne_top : χ.finiteConductor ≠ ⊤ := by
    intro htop
    have hfinpart : (χ.conductor hfin).finitePart = ⊤ := by
      rw [HeckeCharacter.finitePart_conductor hfin, htop]
    have hspan : Ideal.span {(ψ.conductor : 𝓞 ℚ)} = ⊤ := by
      rw [← HeckeCharacter.conductor_ofDirichletCharacter_finitePart_eq_span (hn := by norm_num) ψ,
        hfinpart]
    have hunit : IsUnit (ψ.conductor : 𝓞 ℚ) := Ideal.span_singleton_eq_top.mp hspan
    have hunit_int : IsUnit (ψ.conductor : ℤ) := by
      simpa only [map_natCast] using hunit.map Rat.ringOfIntegersEquiv.toRingHom
    have hnat : ψ.conductor = 1 := by
      rcases Int.isUnit_iff.mp hunit_int with h | h <;> omega
    have htriv_psi : ψ = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hnat
    exact hψ_ne_one htriv_psi
  have hram : (ramifiedFinitePlaces χ).Nonempty := by
    obtain ⟨P, hP_max, hP_le⟩ := Ideal.exists_le_maximal χ.finiteConductor hcond_ne_top
    have hP_ne_bot : P ≠ ⊥ := ne_bot_of_le_ne_bot χ.finiteConductor_ne_bot hP_le
    exact ⟨⟨P, hP_max.isPrime, hP_ne_bot⟩,
      mem_ramifiedFinitePlaces_iff_dvd.mpr (Ideal.dvd_iff_le.mpr hP_le)⟩
  obtain ⟨R, hR⟩ := eulerProduct_oneLine_nontrivialOnNormOne hχ hntriv
  obtain ⟨hconv, heps⟩ := hR isCompact_Icc
  obtain ⟨x₀, hx₀1, hx₀4, hx₀⟩ := heps (ε := 1) one_pos
  refine ⟨χ, hχ, hntriv, hram, R, x₀, hx₀1, hx₀4,
    mem_verticalLineSegment.mpr ⟨0, by norm_num, by simp⟩, fun {x} hx ↦ ?_⟩
  obtain ⟨hcont, hlim, _⟩ := hconv (hx₀4.trans hx)
  obtain ⟨hbdd, _⟩ := hx₀ hx
  refine ⟨hcont, fun s hs ↦ ?_, hlim⟩
  simpa using hbdd s hs

end NumberField.HeckeAnalytic
